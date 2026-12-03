from pathlib import Path
import json,base64
path='reductions/oeis-a401163.R1.lean'
f=Path('Reduction.lean').read_bytes()
assert f==(Path('../open-math-agents')/path).read_bytes()
base=Path('round2/post-push-refs.txt').read_text().split()[0]
assert base=='d8acaf2e31586acb067818af4386da08d2475bdb'
j={'query':'mutation($input: CreateCommitOnBranchInput!){createCommitOnBranch(input:$input){commit{oid url}}}', 'variables':{'input':{'branch':{'repositoryNameWithOwner':'FEGkkd/open-math-agents','branchName':'main'},'expectedHeadOid':base,'fileChanges':{'additions':[{'path':path,'contents':base64.b64encode(f).decode()}]},'message':{'headline':'Reduce A401163 to normalization, decimal rewrites and prime occurrence'}}}}
Path('round2/graphql-commit.json').write_text(json.dumps(j))
