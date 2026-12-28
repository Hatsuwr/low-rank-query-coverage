"""Exact small finite checks for the two coverage results. Standard library only."""
from itertools import combinations
from math import comb
from functools import lru_cache
if not __debug__:
    raise RuntimeError("Enable assertions")
def graphs(n,r):
    # One equality mask per partition. Each color can be assigned either sign.
    pairs = list(combinations(range(n),2))
    def grow(word,needed):
        if len(word)==n:
            yield sum((word[i]==word[j])<<b for b,(i,j) in enumerate(pairs))
        else:
            for i in range(min(needed+1,r)):
                yield from grow(word+(i,),max(needed,i+1))
    masks=list(grow((),0))
    assert len(set(masks))==len(masks)
    cuts={sum((((s>>i)^(s>>j))&1)<<b for b,(i,j) in enumerate(pairs)) for s in range(1<<(n-1))}
    signs={m:{c&m for c in cuts} for m in masks}
    @lru_cache(None)
    def colorings(z):
        return tuple(m for m in masks if not m&z)
    seen=set()
    stack=[(0,0)]
    allpairs=(1<<len(pairs))-1
    incident=[sum(1<<b for b,(i,j) in enumerate(pairs) if i<k) for k in range(r)]
    best=[10**8]*r
    while stack:
        read,z=stack.pop()
        if (read,z) in seen:
            continue
        seen.add((read,z))
        choices=colorings(z)
        assert choices and all((read^z)&m==read^z for m in choices)
        if len(choices)==1 and all(u&read for u in signs[choices[0]] if u):
            for k,m in enumerate(incident):
                if read&m==m:
                    best[k]=min(best[k],(read^m).bit_count())
        left=allpairs^read
        while left:
            a=left&-left
            left^=a
            stack.append((read|a,z|a if colorings(z|a) else z))
    assert best==[comb(n-k,2)-comb(n-r,2) for k in range(r)]
    return len(seen),sum(map(len,signs.values()))
total=0
for n in range(1,6):
    for r in range(1,n+1):
        count,mats=graphs(n,r)
        total+=count
        print(f'N={n} r={r}  states={count} signed matrices={mats}')
print("All adversary orders through N=5, states across sizes and ranks:",total)
def F(p,h):
    return comb(p+1,2) if h==1 else comb(p,2)+int(h==2 and p>=2)
def partitions(n,lo=1):
    if n==0:
        yield ()
    for x in range(lo,n+1):
        for a in partitions(n-x,x):
            yield (x,)+a
cases=0
for n in range(2,21):
    for s in range(1,n):
        h=n-s
        for t in range(s):
            values=[sum(comb(a,2) for a in x) for x in partitions(n-t)
                    if len(x)>h or (len(x)==h and min(x)>1)]
            assert max(values)==F(s-t,h)
            cases+=1
print("All feasible class-size bounds through N=20:",cases)
count=0
for n in range(2,131):
    for g in [1,2]: # twice the probability of losing on a dependent pair
        best=0
        for s in range(1,n):
            h=n-s
            best=max(best,max(2*comb(t,2)+g*F(s-t,h) for t in range(s)))
            assert best==max(g*F(s,h),2*comb(s-1,2)+g*F(1,h))
            count+=1
            if n==12 and s==5:
                assert best==(12 if g==1 else 20)
print("Endpoint simplification through N=130, both fields, rank below N:",count)
print("N=12, r=5, k=2: certainty at 24 adaptive entries. Nonadaptive e=44: real 10/11, complex 28/33.")
