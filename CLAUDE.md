# Neuro-Symbolic Prover Protocol (the Penrose Inequality)

## Mandatory Compiler-in-the-Loop Rule
After EVERY edit to any `.lean` file, you MUST run:
`python3 scripts/verify_and_log.py <ModuleName> <FilePath> claude-app`
(For example: `python3 scripts/verify_and_log.py PenroseInequality.Spherical PenroseInequality/Spherical.lean claude-app`)

Do NOT stop until the script prints `[PASS]` with zero errors and zero `sorry` warnings.

## Strict Formalization Rules
1. Keep the `module` keyword at the top and wrap declarations in `@[expose] public section`.
2. NEVER introduce `axiom` or `admit`.
3. Keep every line under 100 characters to pass Mathlib style linters.
4. Decompose hard differential/metric geometry steps into small, reusable helper lemmas.

## RAM Budget (8 GB host)
Run at most two Lean processes at once, and keep numerics scripts under a minute. Never
`import Mathlib`; import specific modules.

## Claims
The general spacetime theorem has been claimed elsewhere but is not proved here. Never describe a special case as
the general theorem, and say which steps are on paper only.
