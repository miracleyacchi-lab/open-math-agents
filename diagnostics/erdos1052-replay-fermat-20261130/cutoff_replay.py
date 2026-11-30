"""Compute the new conditional global cutoff using pinned Fermat-path bounds."""
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.argv=[str(HERE/'fermat_path.py'),'4']
# Run the definitions, not the per-branch reporting loop.
exec(compile((HERE/'fermat_path.py').read_text().split('results=[]')[0],str(HERE/'fermat_path.py'),'exec'))
lo,hi=L,K['new_cutoff']
assert bound(B,front,rows,hi,A,E)<2
while hi-lo>1:
    mid=(hi+lo)//2
    if bound(B,front,rows,mid,A,E)<2:hi=mid
    else:lo=mid
U=bound(B,front,rows,hi,A,E)
assert U<2 and hi==3121399999
assert not any(r>hi for r in remaining)
print(json.dumps({'old_cutoff':K['new_cutoff'],'new_cutoff':hi,'upper':str(U),'gap':str(2-U),'remaining':len(remaining)},indent=2))
