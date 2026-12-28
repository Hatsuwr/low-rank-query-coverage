"""Exact checks for deterministic trees and nonadaptive simulation."""
from itertools import product,combinations
from math import comb
assert __debug__
trees=0
for n in range(2,8):
    # Every rooted tree can be ordered with all parents earlier than their children.
    for parents in product(*(range(j) for j in range(1,n))):
        part=[0]
        for j in parents:part.append(1-part[j])
        mats=set()
        for rest in product([-1,1],repeat=n-2):
            s=(1,1)+rest
            a=tuple(s[i]*s[j] if part[i]==part[j] else 0 for i in range(n) for j in range(n))
            assert all(not a[i*n+j] for i,j in enumerate(parents,1))
            mats.add(a)
        assert len(mats)==2**(n-2)
        trees+=1
n=5
V=tuple(range(n))
edges=tuple(combinations(V,2))
tests=0
for k,e in [(0,2),(1,1),(2,2),(3,4),(5,1)]:
    def outside(C):return tuple(t for t in edges if set(C).isdisjoint(t))
    b=comb(n-k,2)
    patterns=[(C,D) for C in combinations(V,k) for D in combinations(outside(C),min(e,b))]
    assert len(patterns)==comb(n,k)*comb(b,min(e,b))
    for t in edges:
        assert sum(t in outside(C) and t not in D for C,D in patterns)*len(edges)==len(patterns)*(b-min(e,b))
    for j in range(k+1):
        for col in combinations(V,j):
            for pairs in combinations(edges,min(e,2)):
                C=tuple(sorted(col+tuple(x for x in V if x not in col)[:k-j]))
                P=outside(C)
                R=tuple(t for t in pairs if t in P)
                D=tuple(sorted(R+tuple(x for x in P if x not in R)[:min(b,e)-len(R)]))
                assert patterns.count((C,D))==1
                assert all(t in D or t not in P for t in pairs)
                tests+=1
print('Rooted tree orderings through seven vertices:',trees)
print('Padded transcripts with exactly one retained pattern:',tests)
