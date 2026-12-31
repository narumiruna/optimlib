#!/usr/bin/env bash
set -euo pipefail

if [[ ! ${1-} =~ ^(0|[1-9][0-9]*)$ || ! ${2-} =~ ^[1-9][0-9]*$ ]] || (( $# != 2 || $1 >= $2 )); then
  echo 'Usage: bash scripts/test-shard.sh INDEX COUNT (0 <= INDEX < COUNT)' >&2
  exit 1
fi

export LC_ALL=C
shopt -s globstar nullglob
files=(OptimlibTest/**/*.lean)
targets=()
for ((i = $1; i < ${#files[@]}; i += $2)); do
  targets+=("${files[i]}")
done

if (( ${#targets[@]} == 0 )); then
  echo "No tests found for shard $1 of $2" >&2
  exit 1
fi

echo "Testing ${#targets[@]} of ${#files[@]} files (shard $1 of $2)"
lake build "${targets[@]}"
