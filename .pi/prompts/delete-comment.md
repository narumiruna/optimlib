---
description: Remove Lean comments except literature citations within the specified scope
argument-hint: "<file, directory, or file:start-end> [...]"
---
Scope: ${@:-not specified}

Edit only project `.lean` files in this scope. If the scope is missing or ambiguous, ask for clarification before editing.

- Use a Lean-aware tokenizer to identify line comments, nested block comments, and module and declaration docstrings. Leave copyright and license headers intact.
- Keep existing literature citations in place, including links and page, section, theorem, or equation numbers. If a comment mixes a citation with an explanation, keep only the citation. Do not invent references.
- Delete all other comments. Preserve Lean code, string literals, indentation, and token boundaries. Remove only blank lines left redundant by the deletions.

Review the diff for unintended changes, run the applicable checks in `AGENTS.md`, and report the files changed, citations retained, and check results.
