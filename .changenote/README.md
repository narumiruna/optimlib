# optimlib releases

[Changenote](https://github.com/changenote/changenote) reads the package version
from [`lakefile.toml`](../lakefile.toml). It does not change `lean-toolchain`
or `lake-manifest.json`.

## Add a release note

Include a note for changes that affect library users. Documentation, tests
and internal proof changes that leave the public API unchanged normally need no note.

From the repository root, adapt this example to your change:

```sh
uvx changenote@0.20.0 add fix-projection-bound --package optimlib --bump patch \
  --message "Correct the constant in the projection error bound."
uvx changenote@0.20.0 status
```

The initial release groups all historical changes under one `patch` bump.
For later releases, use `patch` for compatible fixes and `minor` for new API.
For breaking changes, explain how to migrate. Review the proposed version
and commit the generated Markdown note with your change.

## Release on GitHub

On a push to `main`, the [Release workflow](../.github/workflows/release.yml)
uses pending notes to open or update a release PR. Review the changes to
`lakefile.toml` and `CHANGELOG.md` before merging. Merging the release PR
creates the `v<version>` tag and GitHub Release. A manual run on `main`
only manages the PR.

The [GitHub generator](https://github.com/changenote/changenote/blob/v0.20.0/docs/changelogs.md#github-credits)
looks up the merged PRs that changed each note and credits their authors in
`CHANGELOG.md`. For backfilled notes, keep the original implementation PR
link in the note. Check the credits in the release PR, not in `changenote status`.

The workflow uses the `PAT_TOKEN` repository secret if set. The token needs
write access to contents and pull requests. Otherwise, it uses `github.token`.
For this fallback, allow GitHub Actions to create pull requests in the repository
settings. PRs created with the fallback token do not automatically trigger PR CI.
