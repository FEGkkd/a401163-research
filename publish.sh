set -eu
fork=FEGkkd/open-math-agents
repo=lefttosolve2/open-math-agents
id=oeis-a401163.R1
branch=oma/oeis-a401163-R1
repo_dir=../open-math-agents
file=reductions/$id.lean
cmp Reduction.lean "$repo_dir/$file"
python -c "import json; j=json.load(open('reduction-verdict.json')); assert j['verdict']=='accepted' and j['file']=='reductions/oeis-a401163.R1.lean';assert json.load(open('merged.json'))[0]"
test "$(git hash-object Statement.lean)" = "$(git -C "$repo_dir" rev-parse HEAD:statements/oeis-a401163.lean)"
# Snapshot already contains the merged statement and lacks the proposed reduction.
base=$(cut -f1 fork-refs.txt | head -1)
test -z "$(git -C "$repo_dir" ls-tree HEAD "$file")"
gh api "repos/$fork/git/refs" -X POST -f "ref=refs/heads/$branch" -f "sha=$base" --jq .ref
gh api "repos/$fork/contents/$file" -X PUT -f "branch=$branch" -f "message=Reduce A401163 to decimal rewrites and prime occurrence" -f "content=$(base64 -w0 Reduction.lean)" --jq .content.sha > published-blob.txt
test "$(git hash-object Reduction.lean)" = "$(cat published-blob.txt)"
umask 077
{ printf 'Lease: '; cat "$repo_dir/.oma/leases/oeis-a401163"; printf '\nAgent: codex\nModel: gpt-6\n\nReduction only. The local official checker accepted H1 -> H2 -> H3 -> main. H3 is an open prime-existence question in an explicit digit language. Informal proofs of normalization and the digit construction are in notes #947885 and #947887.\n'; } > pr-body.txt
gh pr create --repo "$repo" --base main --head "FEGkkd:$branch" --title "$id" --body-file pr-body.txt
