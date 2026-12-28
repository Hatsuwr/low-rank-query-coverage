"""Finite checks of mask symmetrization and inversion in the uniform-diagonal problem.
The argument for arbitrary responses and coupling is analytic. No matrix sampling is used.
"""
from itertools import permutations, combinations
from math import comb, ceil
from fractions import Fraction as F

def check():
    masks, counts, joint, conditional = 0, 0, 0, 0
    for n in range(2,8):
        M=comb(n,2)
        edges=list(combinations(range(n),2))
        ix={edge:i for i,edge in enumerate(edges)}
        def apply(t):
            return tuple(ix[tuple(sorted((t[a],t[b])))] for a,b in edges)
        perms=[apply(t) for t in permutations(range(n))]
        for k in range(n+1):
            free=[i for i,(a,b) in enumerate(edges) if a>=k]
            assert len(free)==comb(n-k,2)
            for e in range(len(free)+1):
                # After k full columns, reveal e new pairs in order of their first index.
                # Thus any remaining full pivot columns affordable within e come first.
                unseen=free[e:]
                q=len(unseen)
                assert q==max(0,comb(n-k,2)-e)
                omitted=[0]*M
                for p in perms:
                    for i in unseen:
                        omitted[p[i]]+=1
                assert all(F(x,len(perms))==F(q,M) for x in omitted)
                masks+=1
                for r in range(1,n):
                    req=max(0,comb(n-k,2)-comb(n-r,2))
                    if e>=req:
                        # First r vertices plus one more give the required clique.
                        assert all(a>=r for a,b in [edges[i] for i in unseen])
                        joint+=1
        # Count completions of the random plan with each of two pairs unread.
        # This weights every choice of full vertices and residual q-set equally.
        for L in range(n-1):
            U=comb(n-L,2)
            vertices=list(combinations(range(n),L))
            eligible=[{a for a,V in enumerate(vertices) if i not in V and j not in V}
                      for i,j in edges]
            for q in range(1,min(M-1,U)+1):
                b=F(L,n-2) if L else F(M-q,M-1)
                total=len(vertices)*comb(U,q)
                for i,j in permutations(range(M),2):
                    miss_i=len(eligible[i])*comb(U-1,q-1)
                    both=(len(eligible[i]&eligible[j])*comb(U-2,q-2)
                          if q>=2 else 0)
                    assert F(miss_i,total)==F(q,M)
                    assert F(miss_i-both,miss_i)>=b>0
                    conditional+=1
        for rho in [F(1),F(1,3),F(7,9)]:
            for i in range(2*M+1):
                v=F(i,2*M)
                least=max(0,ceil(M*(1-v/rho)))
                assert least==min(b for b in range(M+1) if rho*F(M-b,M)<=v)
                counts+=1
    print(masks,'mask patterns through n = 7, all permutations')
    print(joint,'feasible pattern/rank combinations with the required clique')
    print(counts,'exact cost inversions')
    print(conditional,'conditional pair bounds through n = 7')
    assert F(comb(5-1,2)-2,comb(5,2))==F(2,5)
    assert F(1,10)<F(1,2*(5-1)-1)
    print('Five-coordinate example, six exposed pairs, risk 2/5')
if __name__=='__main__':
    if not __debug__:
        raise ValueError('Enable assertions.')
    check()
