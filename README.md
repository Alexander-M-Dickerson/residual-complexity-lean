# Residual Complexity

**Lean 4 mathematical supplement · [Public version on SSRN](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7771622) · 30 November 2026**

[Read the verification PDF](report/verification.pdf) · [Download the offline reader](START_HERE.html) · [Browse the theorem map](THEOREMS.md) · [Run the proofs](ONBOARDING.md)

Lean checks signal overlap, risk premia including singular covariance, the attainable optimum over fixed low-dimensional models, principal components and several limits in the Internet Appendix. The residual ridge return is conditional on a mixed trace limit and explicit moment hypotheses. The supplement separates that calculation from the strict bounds and the hypotheses for consistent estimation. Empirical results are outside the scope of these proofs.

## Read without installing Lean

Download the ZIP and extract **all** files, including dotfiles. A fresh Git clone works too. Open `START_HERE.html` locally. GitHub shows the HTML source, so download it to use the search and proof viewer. Every statement and proof is embedded. Retain the other files in the extracted folder for PDF and module links.

## Verify from a terminal

Use a short writable directory with several GB free. Install [Git](https://git-scm.com/downloads). Windows x64 needs Git for Windows. macOS and Linux need Bash, curl, tar, gzip and a SHA-256 tool. A first run normally requires public downloads. The launcher can install Elan 4.4.0 in this folder and select Lean 4.36.0. It preserves existing installations and the nine [locked package versions](lean/lake-manifest.json).

Run one command in the folder containing this file.

| Windows PowerShell | macOS or Linux |
| --- | --- |
| `.\verify.cmd verify` | `bash verify.sh verify` |

Wait for exit code zero and the final line

```text
VERIFIED  141 theorems in the Residual Complexity supplement under their stated hypotheses.
```

The [Lean runner](lean/Recheck.lean) checks 141 theorems, 21 definitions, 18 associated helpers and six files with 65 applications and formula tests. Counts include intermediate results. No AI, editor, Python installation or account is needed to run Lean.

## Verify with Codex

Open the complete extracted folder and ask “Verify the paper's mathematics. Set up the prerequisites, run the proofs and explain the assumptions.” The [project skill](.agents/skills/verify-paper/SKILL.md) and [instructions](AGENTS.md) use the same command. If skills are unavailable, ask Codex to follow [ONBOARDING.md](ONBOARDING.md).

## Inspect or troubleshoot

Use `doctor` in place of `verify` to check readiness. For missing files, extract the trusted archive again in a new directory. For a tool or download failure, check Git, disk space and access to the public packages. For a proof or comparison failure, save the run log and isolate the command using the [manual steps](ONBOARDING.md). Only a completed proof run establishes a fresh result.

* [Editable report](report/verification.tex), [HTML template](reader.template.html) and [reader generator](reader.py)
* [Structured index](declarations.json), [CSV index](declarations.csv), [Lean library](lean/ResidualComplexity.lean) and [import tests](lean/Tests)
* [Evidence guide](evidence/README.md), [verification record](evidence/verification.json), [Lean output](evidence/kernel.log), [file hashes](MANIFEST.sha256) and [CI](.github/workflows/verify.yml)

The supplement was prepared with OpenAI Codex. Its formal scope is defined by the hypotheses and conclusions in the Lean files.
