# Run the verification

Start from the directory containing this guide, whether cloned or extracted. Extract the full archive including .agents and .github. Use a short path with write access, several GB free and a stable internet connection for the first installation. Check an independently trusted ZIP digest when available. The bundled manifest detects changes after extraction and cannot authenticate itself.

## Commands

| Action | Windows PowerShell | macOS or Linux terminal |
| --- | --- | --- |
| File hashes only | `.\verify.cmd integrity` | `bash verify.sh integrity` |
| Prerequisites and disk space | `.\verify.cmd doctor` | `bash verify.sh doctor` |
| Prepare the toolchain manager | `.\verify.cmd bootstrap` | `bash verify.sh bootstrap` |
| Prepare Lean and packages | `.\verify.cmd setup` | `bash verify.sh setup` |
| Run the proof checks | `.\verify.cmd verify` | `bash verify.sh verify` |

For an ordinary verification, run doctor and then verify. The intermediate setup commands are optional. A preflight, setup or integrity check supplies no proof result.

* On Windows x64 install Git for Windows with Bash, curl and unzip. Open a new PowerShell window. For a custom location use the Bash included with that installation and the Bash commands.
* On macOS install the command line developer tools if Git prompts for them. Both Intel and Apple silicon have bootstrap targets. Use Bash 3.2 or later and shasum or sha256sum.
* On x86-64 or ARM64 Linux use a glibc distribution with Git, Bash, curl, CA certificates, tar, gzip and coreutils. For other architectures supply an existing matching Lean and Lake installation.

The launcher looks for project-local Elan, an existing Elan, then matching Lean and Lake. For a missing installation it downloads the appropriate [Elan 4.4.0 release](https://github.com/leanprover/elan/releases/tag/v4.4.0), checks a platform-specific SHA-256 before extraction, and uses .tools/elan without a profile change or global default. Existing Elan installations manage new toolchains in their own home. Prepare Git and the operating system tools separately. Follow normal permission prompts. The scripts need no credentials.

The first run may pause during toolchain, package or Mathlib cache downloads. Files under lean/.lake can speed up later runs. To force independent compilation of the paper use a new extraction. Preserve working copies with local edits.

## Direct Lean route

If Git and Elan are available, open the extracted root and run

```text
cd lean
lean --run Recheck.lean
```

The runner builds the library, checks package HEAD revisions, imports it, compares all recorded types and axiom lists, then runs the six importing files. Expect exit zero and `PASS  141 theorems, 21 definitions, 6 import tests. Standard axioms only.` The launcher also checks the file manifest before and after this run. It requires this PASS line and prints VERIFIED only after the last file check.

For a fully provisioned offline machine use `lean --run Recheck.lean --no-cache` in lean. This skips the cache request. Lake may still contact package hosts for missing dependencies. If downloads are disallowed, use an offline environment with the exact toolchain and packages already present. No project sources need to be uploaded.

To isolate an error, run the following in lean, checking each exit status.

```text
lean --version
lake build
lake env lean Verify.lean
lake env lean Tests/Approximation.lean
lake env lean Tests/Heterogeneous.lean
lake env lean Tests/Limits.lean
lake env lean Tests/Returns.lean
lake env lean Tests/Ridge.lean
lake env lean Tests/RidgeBounds.lean
```

The version is 4.36.0. Compare the Verify output with [kernel.log](evidence/kernel.log). Silent import tests are normal. Resolve access or cache errors before retrying. Do not update the lock file or edit the comparison log to obtain a pass. For a hash mismatch reacquire an intact copy. If a proof fails, report the exact command, operating system, version and first diagnostic. Run logs from the launcher appear under lean/.lake. Typical failure codes include 2 for usage, 3 for missing tools, 4 for file checks, 5 for installation and 6 for proof checks.

## With an assistant

Open this folder in Codex. After reviewing and trusting the project, ask it to verify the paper. The shortcut is `$verify-paper`. The [skill](.agents/skills/verify-paper/SKILL.md) can also be read directly. If the project skill is unavailable, ask the assistant to follow this file. No Git history or global skill installation is required. Request a separate explanation of a theorem by name, such as `varianceShare_maximum` or `ridge_return_of_trace`.

## Rebuild the reading materials

In a separate working copy, run `python -B reader.py` at the root with Python 3.10 or later, using only its standard library. This regenerates START_HERE.html and THEOREMS.md from the indexed source. In report, run `pdflatex -no-shell-escape -halt-on-error verification.tex` twice with a current TeX Live installation including Latin Modern, AMS packages, microtype, geometry, xcolor, booktabs and hyperref. TeX versions may change PDF bytes. Use the original PDF in the copy you verify. See the [evidence guide](evidence/README.md) for the integrity check.
