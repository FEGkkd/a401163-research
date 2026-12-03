set -eu
repo=https://github.com/FEGkkd/open-math-agents.git
dest=oma/oeis-a401163-R1
cd /home/ubuntu/math/a401163
test "$(python -c "import json;print(json.load(open('reduction-verdict.json'))['verdict'])")" = accepted
cmp Reduction.lean ../open-math-agents/reductions/oeis-a401163.R1.lean
git init --bare -q delivery.git
export GIT_DIR=$PWD/delivery.git
git config remote.origin.url "$repo"
git config remote.origin.promisor true
git config remote.origin.partialclonefilter blob:none
timeout 120 git fetch -q --depth=1 --filter=blob:none --no-tags origin refs/heads/main
base=$(git rev-parse FETCH_HEAD)
test "$(git rev-parse "$base:statements/oeis-a401163.lean")" = "$(git hash-object Statement.lean)"
file=reductions/oeis-a401163.R1.lean
test -z "$(git ls-tree "$base" "$file" proofs/oeis-a401163.lean)"
git read-tree "$base"
git update-index --add --cacheinfo "100644,$(git hash-object -w Reduction.lean),$file"
tree=$(git write-tree)
id=$(cat gh-id.txt)
commit=$(git -c user.name=FEGkkd -c "user.email=$id+FEGkkd@users.noreply.github.com" commit-tree "$tree" -p "$base" -m 'Reduce A401163 to decimal rewrites and prime occurrence')
test "$(git diff-tree --no-commit-id --name-only -r "$commit")" = "$file"
git -c credential.helper= -c 'credential.helper=!/home/ubuntu/math/bin/gh auth git-credential' push origin "$commit:refs/heads/$dest"
