import Std

namespace ReaderCheck

def normalized (s : String) : String :=
  String.intercalate " " ((s.splitToList Char.isWhitespace).filter (fun x => !x.isEmpty))

def ensure (condition : Bool) (msg : String) : IO Unit := do
  unless condition do throw (IO.userError msg)

def runLake (args : Array String) (strict := true) : IO String := do
  let label := "lake " ++ String.intercalate " " args.toList
  IO.println ("Checking  " ++ label)
  (← IO.getStdout).flush
  let r ← IO.Process.output {cmd := "lake", args := args}
  let output := r.stdout ++ "\n" ++ r.stderr
  if r.exitCode != 0 || (strict && (output.contains "warning:" || output.contains "error:")) then
    IO.eprintln output
    throw (IO.userError ("Review the output of " ++ label))
  return r.stdout

def imports := ["Approximation", "Heterogeneous", "Limits", "Returns", "Ridge", "RidgeBounds"]
def locked : List (String × String) := [
  ("mathlib", "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"),
  ("plausible", "054b228ce0ac61d767c6e71ba73a24728f191b72"),
  ("LeanSearchClient", "4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9"),
  ("importGraph", "8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0"),
  ("proofwidgets", "2f0f3520daeac2d9310ff25b7a877a0e5cdaa203"),
  ("aesop", "66ff77cf0c4c898799e4b94d14db55f7a02d0c5a"),
  ("Qq", "ff055a2fcc835935e0ae607339b455a5f5896b4b"),
  ("batteries", "b4b25a3886a16daacaf6615c2eea7170a6e8f458"),
  ("Cli", "50810f72af7618bee62fe9800dc26e806c188703")]

def checkRevisions : IO Unit := do
  for (pkg, rev) in locked do
    let r ← IO.Process.output {cmd := "git", args := #["-C", ".lake/packages/" ++ pkg, "rev-parse", "HEAD"]}
    ensure (r.exitCode == 0 && r.stdout.trimAscii.toString == rev) ("Unexpected dependency revision for " ++ pkg)

def checkAxioms (output : String) : IO Unit := do
  let directives ← IO.FS.readFile "Verify.lean"
  let mut seen : List String := []
  let report := normalized output
  for line in directives.splitOn "\n" do
    if line.startsWith "#check " then
      let name := (line.drop 7).toString.trimAscii.toString
      ensure (name.startsWith "ResidualComplexity." && !(seen.contains name)) ("Unexpected declaration " ++ name)
      seen := name :: seen
      let key := "'" ++ name ++ "' depends on axioms: ["
      let empty := "'" ++ name ++ "' does not depend on any axioms"
      match report.splitOn key with
      | [_, tail] =>
        let names := ((tail.splitOn "]").headD "").splitOn ", "
        for ax in names do
          ensure (["propext", "Classical.choice", "Quot.sound"].contains ax) ("Unexpected axiom for " ++ name)
      | [_] => ensure (report.contains empty) ("Missing axiom report for " ++ name)
      | _ => throw (IO.userError ("Repeated name " ++ name))
  ensure (seen.length == 180) "The declaration inventory has changed."
  let expected ← IO.FS.readFile "../evidence/kernel.log"
  ensure (report == normalized expected) "A printed type, declaration, expression hash or axiom list changed."

def verify (skipCache : Bool) : IO Unit := do
  ensure (← System.FilePath.pathExists "lakefile.toml") "Run this from the extracted lean directory."
  ensure (Lean.versionString == "4.36.0") "Use Lean 4.36.0 as specified in lean-toolchain."
  let pins ← IO.FS.readFile "lake-manifest.json"
  ensure (pins.contains "fc4f59e577feb1a4956671bc04ac18aaaf8cd842") "Unexpected Mathlib revision."
  unless skipCache || (← System.FilePath.pathExists ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib") do
    IO.println "Preparing Mathlib. This first step may take several minutes."
    discard <| runLake #["exe", "cache", "get"] false
  discard <| runLake #["build"]
  checkRevisions
  let version ← runLake #["env", "lean", "--version"]
  ensure (version.contains "version 4.36.0,") "Lake selected the wrong Lean version."
  let output ← runLake #["env", "lean", "Verify.lean"]
  checkAxioms output
  for part in imports do
    let stem := "Tests/" ++ part
    let t ← runLake #["env", "lean", stem ++ ".lean"]
    ensure (normalized t == "") ("Unexpected diagnostic in " ++ stem)
  ensure ((← IO.FS.readFile "lake-manifest.json") == pins) "The package manifest changed."
  IO.println "PASS  141 theorems, 21 definitions, 6 import tests. Standard axioms only."
  IO.println "Scope: the formal statements specified in the mathematical supplement."

end ReaderCheck

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] then
    IO.println "lean --run Recheck.lean [--no-cache]   Skip cache download when dependencies are ready."
    return 0
  if args != [] && args != ["--no-cache"] then
    IO.eprintln "Usage: lean --run Recheck.lean [--no-cache]"
    return 2
  try
    ReaderCheck.verify (args == ["--no-cache"])
    return 0
  catch ex =>
    IO.eprintln ("CHECK INCOMPLETE: " ++ ex.toString)
    IO.eprintln "Check README.md for prerequisites and retry from a clean extraction."
    return 1
