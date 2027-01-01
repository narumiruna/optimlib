# optimlib guidelines

## Import rules

- Export public modules with `public import` in `Optimlib.lean`.
- Keep `Wanted/`, `OptimlibTest/` and `Examples/` out of the library's import graph.
- Use only `import Optimlib` in public API tests and examples to catch missing exports.

## Comments

- Do not add comments or docstrings to Lean code except for literature citations.

## Repository structure

- `Optimlib/` — Reusable definitions and theorems grouped by mathematical concept.
- `OptimlibTest/` — Public API tests, counterexamples and cross-checks between results.
- `Examples/` — Worked examples from books and papers using the public API.
- `Wanted/` — Open research goals stated with `def_wanted` and `proof_wanted`.
- `docs/` — Guides to source references, theorem assumptions and replay commands.

## Mathematical research

Before research or delegation, search papers and formalizations across
fields by structure and method. Repeat for each new goal or method.
Read original proofs and report:

- Covered: cite the theorem, explain the implication, and stop unless
  explicitly asked to verify, formalize, or give another proof.
- Partial match: cite links and theorem numbers. Compare assumptions,
  conclusions, bounds, and methods. Identify the gap.
- No match: report search limits, not novelty.

Compare improvements under matching assumptions. Distinguish new
results, alternative proofs, and formalizations.

Formalize new results in Lean whenever possible. Add reusable
definitions and theorems to `Optimlib/` as they stabilize.
Written proofs and temporary Lean checks are not substitutes
for committed formalizations.

## Verification

- `lake --wfail build` — Build the library and fail on warnings.
- `lake lint` — Run the built-in linters.
- `lake test` — Run the public API tests.
- For changes that need a release, add or update a [changenote](.changenote/README.md) and run `changenote status`.
