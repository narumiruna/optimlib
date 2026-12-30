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

## Verification

- `lake --wfail build` — Build the library and fail on warnings.
- `lake lint` — Run the built-in linters.
- `lake test` — Run the public API tests.
- For changes that need a release, add or update a [changenote](.changenote/README.md) and run `changenote status`.
