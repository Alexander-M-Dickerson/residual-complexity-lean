# Checking Residual Complexity

For requests to verify the paper, start in this directory. Read [ONBOARDING.md](ONBOARDING.md) and use the [project skill](.agents/skills/verify-paper/SKILL.md) if available. No global skill is necessary.

Use the native Windows launcher or Bash entry point documented there. Run doctor before verify. For readiness alone stop after doctor. For a full request, handle permitted setup and run verify, waiting for the actual exit status. Respect the reader's installation and network permissions. Work locally. Preserve dependencies, evidence and user changes.

Report the exit status and the first failing step or the final confirmation. Distinguish a fresh build from reuse of existing outputs. Explain the formal scope using [THEOREMS.md](THEOREMS.md) and [the statement index](declarations.json). In particular, identify the trace limit and conditions for strict bounds in Proposition 3. Do not claim a proof of the entire manuscript.
