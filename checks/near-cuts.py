"""Enumerates four- and five-vertex graphs for the local obstruction and tests the neighborhood-cut edit count."""
from itertools import combinations
from fractions import Fraction as F
import numpy as np

if not __debug__: raise RuntimeError("Enable assertions")
rng=np.random.default_rng(261227)

def p12():
    def variants(n):
        allE=list(combinations(range(n),2))
        for a in range(1<<len(allE)):
            yield {e for j,e in enumerate(allE) if a>>j&1}
    def typ(e,I):
        sub={x for x in e if x[0] in I and x[1] in I}
        return ''.join(map(str,sorted(sum(i in a for a in sub) for i in I)))
    eq=set();ex=set()
    for E in variants(4):
        lab=typ(E,range(4))
        P=sum(not(set(e)&set(f)) for e,f in combinations(E,2))
        R=0
        for i,j in combinations(range(4),2):
            if (i,j) in E:continue
            u,v=set(range(4))-{i,j}
            def w(u):return int(tuple(sorted((i,u)))in E)-int(tuple(sorted((j,u)))in E)
            R+=w(u)*w(v)
        parts=list(range(4))
        for a,b in E:
            x,y=parts[a],parts[b]
            parts=[x if k==y else k for k in parts]
        c=len(set(parts))
        slack=F(8,7)*(1-F(1,2**(c-1)))-1+F(len(E),3)-F(P+R,6)
        assert slack==0 or slack>=F(1,14)
        (ex if slack else eq).add(lab)
    assert eq=={'0000','1113','1122','2222'} and len(ex)==7
    count=odd=0
    for E in variants(5):
        bad=any(typ(E,I) in ex for I in combinations(range(5),4))
        for I in combinations(range(5),3):
            J=tuple(sorted(set(range(5))-set(I)))
            count+=1
            if sum(e[0] in I and e[1] in I for e in E)%2 and J in E:
                assert bad
                odd+=1
    for m in range(5,8):
        for j in range(200):
            E={e for e in combinations(range(m),2) if rng.integers(2)}
            parity=sum(sum(e[0] in I and e[1] in I for e in E)%2 for I in combinations(range(m),3))
            cuts=[]
            for x in range(m):
                A={v for v in range(m) if tuple(sorted((x,v))) in E}
                cuts.append(sum(((u in A)!=(v in A)) != ((u,v)in E)for u,v in combinations(range(m),2)))
            assert sum(cuts)==3*parity
    print('12  five-vertex graph/split pairs',count,'triggers',odd,'cut identities 600',flush=True)

if __name__=='__main__':
    p12()
