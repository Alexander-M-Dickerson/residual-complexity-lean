#!/usr/bin/env bash
# Bash 3.2+ and Git for Windows. Use "doctor" for a read-only check.
set -euo pipefail
die() { printf 'INCOMPLETE  %s\n' "$1" >&2; exit "$2"; }
usage() { printf '%s\n' 'bash verify.sh [doctor|integrity|bootstrap|setup|verify]'; }
[ "$#" -le 1 ] || { usage; exit 2; }
mode=${1:-verify}
case "$mode" in
  -h|--help) usage; exit 0 ;;
  doctor|integrity|bootstrap|setup|verify) ;;
  *) usage; exit 2 ;;
esac
cd -- "$(dirname -- "$0")"
root=$(pwd -P)
pin=leanprover/lean4:v4.36.0
host=$(uname -s)
arch=$(uname -m)
win=0
case "$host" in MSYS*|MINGW*) win=1 ;; esac
printf 'System    %s %s\n' "$host" "$arch"
need() { command -v "$1" >/dev/null 2>&1 || die "Missing $1. See ONBOARDING.md." 3; }
if command -v sha256sum >/dev/null 2>&1; then
  digest=(sha256sum)
else
  need shasum
  digest=(shasum -a 256)
fi
integrity() {
  local f h extra count=0 actual listed=" "
  [ -f MANIFEST.sha256 ] || die 'Extract the complete supplement first.' 4
  while read -r h f extra; do
    [[ "$h" =~ ^[a-f0-9]{64}$ && "$f" =~ ^[a-zA-Z0-9._/-]+$ && "$f" != /* && "$f" != *..* && -z "$extra" ]] ||
      die 'Invalid manifest entry.' 4
    [ -f "$f" ] && [ ! -L "$f" ] || die "Missing file or symbolic link at $f. Extract the whole ZIP, including dotfiles." 4
    [[ "$listed" != *" $f "* ]] || die 'Duplicate manifest entry.' 4
    listed="$listed$f "
    count=$((count + 1))
  done < MANIFEST.sha256
  [ "$count" = 58 ] || die 'Unexpected manifest length. Use the original ZIP.' 4
  if ! actual=$("${digest[@]}" -c MANIFEST.sha256); then
    printf '%s\n' "$actual" | grep -v ': OK$' >&2 || true
    die 'File mismatch. Keep your changes and extract a fresh copy elsewhere.' 4
  fi
  printf 'Matched   %s distributed files\n' "$count"
}
integrity
if [ "$mode" = integrity ]; then
  echo 'INTEGRITY ONLY. No proof checks performed.'
  exit 0
fi
if [ "$host" = Darwin ] && [ "$(command -v git || true)" = /usr/bin/git ]; then
  xcode-select -p >/dev/null 2>&1 || die 'Apple command line tools are missing. See ONBOARDING.md.' 3
fi
need git
git --version || die 'Git failed to start.' 3
# Search an existing installation without changing profiles or global defaults.
local_home="$root/.tools/elan"
native_path() { if [ "$win" = 1 ]; then cygpath -am "$1"; else printf '%s\n' "$1"; fi; }
use_local() {
  ELAN_HOME=$(native_path "$local_home")
  export ELAN_HOME
  export PATH="$local_home/bin:$PATH"
}
if [ -x "$local_home/bin/elan" ] || [ -x "$local_home/bin/elan.exe" ]; then
  use_local
elif ! command -v elan >/dev/null 2>&1; then
  candidate=${ELAN_HOME:-$HOME/.elan}
  if [ "$win" = 1 ]; then candidate=$(cygpath -u "$candidate"); fi
  if [ -x "$candidate/bin/elan" ] || [ -x "$candidate/bin/elan.exe" ]; then
    export PATH="$candidate/bin:$PATH"
  fi
fi
choose_installer() {
  case "$host/$arch" in
    MINGW*/x86_64|MSYS*/x86_64)
      asset=x86_64-pc-windows-msvc.zip
      expected=63f50605424284927799702347e2bdbd99d017b9d80ae083c65ee2189c4caf75 ;;
    Darwin/arm64|Darwin/aarch64)
      asset=aarch64-apple-darwin.tar.gz
      expected=27af24edeace839730e8c9119783f12d5f694327d4771605021ca09db1ab0a87 ;;
    Darwin/x86_64)
      asset=x86_64-apple-darwin.tar.gz
      expected=a5123096d662216ceaf69d68d6bbabb118c024d20d270bf0d639a830dd4ff97e ;;
    Linux/x86_64)
      asset=x86_64-unknown-linux-gnu.tar.gz
      expected=0e8250aa2be86c7af929ade68db617af9edc8b9ccf6eaf5ece228250d0d032e2 ;;
    Linux/aarch64|Linux/arm64)
      asset=aarch64-unknown-linux-gnu.tar.gz
      expected=45cde3006f82f98804c94cf2ca4949d117060a5f3cc8afa62f523759947ee21f ;;
    *) die 'No matching installer. Supply Elan or Lean 4.36.0 with Lake.' 3 ;;
  esac
  need curl
  if [ "$win" = 1 ]; then need unzip; else need tar; need gzip; fi
}
install_elan() {
  local tmp file init
  choose_installer
  mkdir -p .tools
  tmp=$(mktemp -d "$root/.tools/installer.XXXXXXXX")
  file="$tmp/elan-$asset"
  printf 'Fetching  Elan 4.4.0 for %s\n' "$asset"
  curl -q -fsSL --proto '=https' --proto-redir '=https' --retry 2 -o "$file" \
    "https://github.com/leanprover/elan/releases/download/v4.4.0/elan-$asset" ||
    die 'Elan download failed. Check public GitHub access.' 5
  printf '%s  %s\n' "$expected" "$file" | "${digest[@]}" -c - ||
    die 'Installer checksum failed. No installer was run.' 4
  if [ "$win" = 1 ]; then
    unzip -q "$file" -d "$tmp"
    init="$tmp/elan-init.exe"
  else
    tar -xzf "$file" -C "$tmp"
    init="$tmp/elan-init"
  fi
  use_local
  "$init" -y --no-modify-path --default-toolchain none || die 'Elan setup failed.' 5
  need elan
  printf 'Installed Elan under .tools/elan\n'
}
cd "$root"
if command -v elan >/dev/null 2>&1; then
  printf 'Elan      %s\n' "$(command -v elan)"
elif command -v lean >/dev/null 2>&1 && command -v lake >/dev/null 2>&1; then
  printf 'Found     Lean and Lake without Elan. The run will check the version.\n'
else
  choose_installer
  printf 'Elan missing. A compatible installer is available for download (%s).\n' "$asset"
fi
if [ "$mode" = doctor ]; then
  if [ -d lean/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]; then
    echo 'Found     Mathlib build directory'
  else
    echo 'Expected  First run may download several GB of dependencies'
  fi
  if [ -d lean/.lake/build ]; then echo 'Cached paper files present.'; fi
  df -h . || true
  echo 'PREFLIGHT ONLY. No installations, downloads or proof checks performed.'
  exit 0
fi
direct=false
if ! command -v elan >/dev/null 2>&1; then
  if command -v lean >/dev/null 2>&1 && command -v lake >/dev/null 2>&1 &&
     (cd lean && lean --version) | grep -F 'version 4.36.0,' >/dev/null; then
    direct=true
  else
    install_elan
  fi
fi
cd lean
if ! $direct; then elan --version; fi
if [ "$mode" = bootstrap ]; then
  echo 'BOOTSTRAP ONLY. No proof checks performed.'
  exit 0
fi
run_pinned() {
  if $direct; then "$@"; else elan run --install "$pin" "$@"; fi
}
echo 'Preparing Lean 4.36.0 and Lake'
version=$(run_pinned lean --version) || die 'Pinned toolchain unavailable.' 5
printf '%s\n' "$version"
[[ "$version" = *"version 4.36.0,"* ]] || die 'Unexpected Lean version.' 5
run_pinned lake --version || die 'Lake failed to start.' 5
if [ "$mode" = setup ]; then
  if [ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]; then
    run_pinned lake exe cache get || die 'Mathlib cache preparation failed.' 5
  fi
  run_pinned lake env lean --version
  cd "$root"
  integrity
  echo 'SETUP ONLY. Toolchain and package environment checked. No proofs checked.'
  exit 0
fi
if [ -d .lake/build ]; then
  echo 'Build     Existing local outputs may be reused.'
else
  echo 'Build     No pre-existing paper build directory.'
fi
mkdir -p .lake
log=$(mktemp .lake/recheck.XXXXXXXX)
echo "Run log   lean/$log"
if [ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]; then
  echo 'First run downloads the pinned packages and Mathlib cache. Output can pause for several minutes.'
fi
run_pinned lean --run Recheck.lean 2>&1 | tee "$log" || die 'Lean did not complete. Inspect the first failure above.' 6
grep -Fxq 'PASS  141 theorems, 21 definitions, 6 import tests. Standard axioms only.' < <(tr -d '\r' < "$log") ||
  die 'Missing proof confirmation in this run.' 6
cd "$root"
integrity
echo 'VERIFIED  141 theorems in the Residual Complexity supplement under their stated hypotheses.'
