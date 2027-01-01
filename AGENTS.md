# optimlib guidelines

Start by finding and reading relevant definitions and theorems across the repository.

## Repository structure

Choose the directory by purpose, not by the strength of the result.

| Directory | Files at `e7f248ed` | Purpose | Lean CI |
|---|---:|---|:---:|
| `Optimlib/` | 443 | Reusable definitions, lemmas and theorems grouped by mathematical concept | Yes |
| `Examples/` | 23 | Reproductions of published results, applications and demonstrations of alternative proof methods | No |
| `OptimlibTest/` | 307 | Public API tests, counterexamples, boundary cases and cross-checks | Yes |
| `Wanted/` | 0 | Open research goals stated with `def_wanted` and `proof_wanted` | No |
| `docs/` | 12 | Usage instructions only | No |

## Literature review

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

## Formalization

- Formalize new results in Lean. Do not write informal proofs or proof
  sketches anywhere in this repository, including `docs/` and temporary files.
- Add reusable definitions and theorems to `Optimlib/` as they stabilize.
- Temporary Lean checks do not replace committed formalizations.

## Import rules

- Export public modules with `public import` in `Optimlib.lean`.
- Keep `Wanted/`, `OptimlibTest/` and `Examples/` out of the library's import graph.
- Use only `import Optimlib` in public API tests and examples to catch missing exports.

## Comments

- Do not add comments or docstrings to Lean code except for literature citations.

## Verification

- `lake --wfail build` — Build the library and fail on warnings.
- `lake lint` — Run the built-in linters.
- `lake test` — Run the public API tests.
- For changes that need a release, add or update a [changenote](.changenote/README.md) and run `changenote status`.
