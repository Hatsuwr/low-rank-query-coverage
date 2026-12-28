"""Recompute the offline real-coverage explorer with integer counts and fractions."""
from math import comb as C
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import json
import sys
if not __debug__:raise RuntimeError("Enable Python assertions")

CASES=[(12,2),(42,2),(102,2),(42,14),(42,6),(11,3)]
def score(n,k,e):
    m=n-k; M=C(n,2); t=C(m,2)-e
    pair=F(t,2*M)
    a=max(x for x in range(1+m//2)if x*(m-x)<=e)
    b=m-1-a
    r=e-a*(m-a)
    d=b-a-r
    if (k>=3 and 3*k>=n-2 and (n,k)!=(11,3)) or e>=m*m//4:
        return 1-pair,1-pair,0
    D=min(r*(m-1-r+2*a),d*(m-1-d)) if a>=2 and 4*a>=m-1 else 0
    triple=F(6*C(m,3)-3*e*(m-2)+D,8*C(n,3))
    ceiling=1-max(pair,triple)
    if a>=2 and 4*a>=m-1:
        return ceiling,ceiling,1 if pair>=triple else 2
    if e<=m-1:
        v=star(n,k,e)
        assert v<=ceiling
        return v,v,3
    # Reveal full additional columns first. The remaining edges form a star.
    while e>=m-1:
        e-=m-1;k+=1;m-=1
    floor=star(n,k,e)
    assert floor<=ceiling
    return floor,ceiling,4 if floor<ceiling else 5

@lru_cache(None)
def star(n,k,e):
    m=n-k
    # Count success by whether the hub belongs to the off-line class.
    # j leaves hit among the e possible incident edges save j sign choices.
    def numerator(s):
        if not 2<=s<=m:return 0
        units=C(m-1,s)+sum((1<<j)*C(e,j)*C(m-1-e,s-1-j) for j in range(min(s,e+1)))
        return C(n-s,k)*F((C(m,s)<<(s-1))-units,C(m,s)<<(s-1))
    return 1-max(numerator(s)+numerator(n-s)for s in range(1,n//2+1))/C(n,k)

def generate():
    out={}
    for n,k in CASES:
        rows=[]
        for e in range(1+C(n-k,2)):
            lo,hi,code=score(n,k,e)
            assert 0<lo<=hi<=1
            rows.append([round(100*float(lo),8),round(100*float(hi),8),code])
        assert rows[-1][:2]==[100,100]
        out[str(n)+'-'+str(k)]=rows
    assert score(12,2,9)[0]==F(39937,56320)
    return json.dumps(out,separators=(',',':'))

if __name__=='__main__':
    s=generate()
    html=Path(__file__).with_name('real.html').read_text(encoding='utf8')
    assert 'const series='+s+';' in html
    print('Rational coverage intervals and exact values verified for',sum(map(len,json.loads(s).values())),'budgets.')
