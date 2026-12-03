#!/usr/bin/env bash
set -euo pipefail
here=$(pwd)
target="$here/round2/dispatch"
base=$(tail -1 "$here/round3/git-prereq.log")
cd "$target"
test "$(git remote get-url --push origin)" = 'https://github.com/FEGkkd/open-math-agents.git'
test "$(git rev-parse "$base:statements/oeis-a401163.lean")" = 55fc786dfb8da8e94a759164ab46ff465220f966
indexdir=$(mktemp -d "$here/round3/index.XXXXXX")
export GIT_INDEX_FILE="$indexdir/index"
git read-tree "$base"
for i in 1 2; do
 p="reductions/oeis-a401163.R$i.lean"
 test -z "$(git ls-tree "$base" -- "$p")"
 blob=$(git hash-object -w "$p")
 git update-index --add --cacheinfo "100644,$blob,$p"
done
tree=$(git write-tree --missing-ok)
head=$(git commit-tree "$tree" -p "$base" -m '[batch] Two checked A401163 reductions')
test "$(git diff-tree --no-commit-id --name-only -r "$head" | wc -l)" -eq 2
for i in 1 2; do
 p="reductions/oeis-a401163.R$i.lean"
 test "$(git rev-parse "$head:$p")" = "$(git hash-object "$p")"
done
git update-ref refs/heads/oma/a401163-pure-run-20261202 "$head" ""
git format-patch -1 --stdout "$head" > "$here/round3/checked-batch.patch"
echo "$head" > "$here/round3/checked-batch.sha"
