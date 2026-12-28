"""Enumerate all fixed forests, adaptive parity trees and saturation patterns on small instances."""
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations,product
from math import comb
def partitions(n):
    if n==1:
        yield (0,)
        return
    for p in partitions(n-1):
        for j in range(2+max(p)):yield p+(j,)
count=0
for n in range(2,10):
    for e in range(1,n):
        seen=0
        for part in partitions(n):
            if not max(part):continue
            prob=F(sum(comb(part.count(g),e+1) for g in set(part)),comb(n,e+1))
            seen=max(seen,prob)
            count+=1
        assert seen==F(n-e-1,n)
        for q in (2,3,4,5,97):
            assert seen<=1-F(1,q**(n-1-e))
print('all nonconstant partitions, budgets and sizes N=2..9:',count)
def capacity(n,q):
    xs=[(0,)+x for x in product(range(q),repeat=n-1)]
    queries=[]
    for i,j in combinations(range(n),2):
        queries.append([sum(1<<h for h,x in enumerate(xs) if (x[i]-x[j])%q==b)for b in range(q)])
    @lru_cache(None)
    def leaves(S,e):
        if e==0 or S.bit_count()<2:return int(bool(S))
        return max(sum(leaves(S&cell,e-1) for cell in z)for z in queries)
    for e in range(n):
        assert leaves((1<<len(xs))-1,e)==q**e
    print('N',n,'group',q,'references',len(xs),'tree subproblems',leaves.cache_info().currsize)
for q,n in [(2,6),(3,5),(4,4)]:capacity(n,q)
