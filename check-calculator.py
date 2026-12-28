import json
import sys
from pathlib import Path
from fractions import Fraction as F
from math import comb as C

def curve(n,k):
    m=n-k
    b=C(n,k)
    def step(e):
        score=[]
        losses=[0,0]+[1-F(C(m,s)+sum(C(e,j)*C(m-j-1,s-j-1) for j in range(1,min(e,s-1)+1)),2**(s-1)*C(m,s)) for s in range(2,m+1)]
        def loss(a):
            return C(n-a,k)*losses[a] if a<=m else 0
        r,a=min((1-(loss(a)+loss(n-a))/b,a) for a in range(1,n//2+1))
        t=C(m,2)-e
        c=1-F(t+int(k==2 and e<m-1),C(n,2))
        assert 0<=c<=r<=1
        return [round(float(r)*100,8),a,round(float(c)*100,8)]
    vals=[step(e) for e in range(m)]
    assert all(a[0]<=b[0] and a[2]<b[2] for a,b in zip(vals,vals[1:]))
    return vals
allcurves={n:{k:curve(n,k)for k in range(2,min(8,n-2)+1)}for n in [6,8,12,20,32,50,100]}
assert allcurves[12][2][-1]==[70.91086648,3,45.45454545]
print('budget triples',sum(len(v)for a in allcurves.values() for v in a.values()))
document=Path(__file__).with_name("sparse.html").read_text(encoding="utf8")
assert 'const rows='+json.dumps(allcurves,separators=(',',':'))+',get=' in document
print("All embedded values match recomputation from rational probabilities.")
