import subprocess as sp, os
from pathlib import Path
def git(*args, data=None):
    return sp.check_output(['git',*args],input=data)
os.environ['GIT_DIR']=str(Path('delivery.git').resolve())
base=git('rev-parse','FETCH_HEAD').strip().decode()
assert git('rev-parse',base+':statements/oeis-a401163.lean').strip()==git('hash-object','Statement.lean').strip()
p='oeis-a401163.R1.lean'
blob=git('hash-object','-w','Reduction.lean').strip()
def replace(tree,filename,entry,exists):
    rows=git('ls-tree','-z',tree).split(b'\0')[:-1]
    new=[r for r in rows if r.split(b'\t',1)[1]!=filename]
    assert len(rows)-len(new)==int(exists)
    return git('mktree','--missing','-z',data=b'\0'.join(new+[entry+b'\t'+filename])+b'\0').strip()
sub=replace(base+':reductions',p.encode(),b'100644 blob '+blob,False)
top=replace(base,'reductions'.encode(),b'040000 tree '+sub,True)
user_id=Path('gh-id.txt').read_text().strip()
assert user_id.isdigit()
commit=git('-c','user.name=FEGkkd','-c',f'user.email={user_id}+FEGkkd@users.noreply.github.com','commit-tree',top,'-p',base,'-m','Reduce A401163 to decimal rewrites and prime occurrence').strip().decode()
assert git('diff-tree','--no-commit-id','--name-only','-r',commit).strip()==b'reductions/oeis-a401163.R1.lean'
git('-c','credential.helper=','-c','credential.helper=!/home/ubuntu/math/bin/gh auth git-credential','push','origin',commit+':refs/heads/oma/oeis-a401163-R1')
print(commit)
