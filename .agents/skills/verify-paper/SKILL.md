---
name: verify-paper
description: Verify the mathematics and Lean proofs in the public SSRN version of Residual Complexity and its Internet Appendix, prepare dependencies and explain the scope of a theorem or the printed result.
---

Locate the root with README.md and verify.sh. Follow ONBOARDING.md. Start with `.\verify.cmd doctor` in Windows PowerShell or `bash verify.sh doctor` on macOS or Linux. A request for a prerequisite check ends there. Explain missing tools and use only authorized installation routes. Preserve sources and evidence intact.

For verification, run `.\verify.cmd verify` or `bash verify.sh verify`. This is the reader's ordinary proof runner. Monitor it through completion. A zero exit, the current PASS line and final VERIFIED line are all required. On failure, identify the command and distinguish installation, file, compilation and comparison errors. Preserve the logs. Never substitute saved evidence for a new check.

Give the reader the formal hypotheses and conclusion. Use THEOREMS.md and declarations.json to find the exact name and range, then read the Lean source. Explain the conditional scope of Proposition 3 and any inputs used. File checks, numerical examples and theorems under additional assumptions each have different scopes.
