"""Finite checks for the change-point example. Python 3.10+, standard library."""
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache

def merge(x,y):
    best={}
    for a,u in x.items():
        for b,v in y.items():
            best[a+b]=min(best.get(a+b,a+b),u+v)
    return best

lists=states=contracts=0
for n in range(2,9):
    universe=(1<<n)-1
    queries=[(1<<j)-(1<<i) for i,j in combinations(range(n),2)]
    # Pairwise separation for eta at its maximum, using 1-eta >= 3/4.
    assert F(9*(n-1),n*n)>F((n-1)**2,4*n**3)
    @lru_cache(None)
    def adaptive(S,depth):
        z=S.bit_count()
        best={0:0,z:max(z-1,0)}
        if not depth or z<=1:
            return best
        for x in queries:
            L=x&S
            if not L or L==S:
                continue
            for m,f in merge(adaptive(L,depth-1),adaptive(S^L,depth-1)).items():
                best[m]=min(best.get(m,n),f)
        return best
    for e in range(5):
        fixed={}
        for tests in combinations(queries,min(e,len(queries))):
            lists+=1
            cells=[universe]
            for x in tests:
                cells=[R for S in cells for R in (S&x,S&~x) if R]
            costs={0:0}
            for block in cells:
                z=block.bit_count()
                costs=merge(costs,{0:0,z:z-1})
            for m,f in costs.items():
                fixed[m]=min(fixed.get(m,n),f)
        for use_tree in [False,True]:
            s=min(n,2**e if use_tree else max(1,2*e))
            costs=adaptive(universe,e) if use_tree else fixed
            assert costs[s-1]==0 and costs[n]==n-s
            for m,f in costs.items():
                assert m-f<=s and f*(n-s+1)>=(n-s)*max(0,m-s+1)
                assert f>=(n-s)*max(0,m-f-s+1)
                states+=1
            if not use_tree and e:
                patterns=[tuple(int(j<=i<j+e) for j in range(e)) for i in range(s)]
                assert len(set(patterns))==s
                for shift in range(n):
                    for j in range(e):
                        mask=sum((1<<((shift+i)%n))*patterns[min(i,s-1)][j] for i in range(n))
                        assert mask in queries or universe^mask in queries or mask in (0,universe)
            for r in range(4*n+1):
                rho=F(r,4*n)
                for C in (False,True):
                    if C and rho>F(s,n):
                        continue
                    mix=max(F(0),(rho*n-(s-1))/(1 if C else n-s+1))
                    assert 0<=mix<=1
                    failure=mix*F(n-s,n)
                    issue=(1-mix)*F(s-1,n)+mix
                    assert (issue-failure if C else issue)>=rho
                    bound=F(n-s,1 if C else n-s+1)*max(0,rho-F(s-1,n))
                    assert failure==bound
                    contracts+=1
print("N = 2..8, e = 0..4. Fixed lists",lists,"lower envelope points",states,
      "mixture tests",contracts)
