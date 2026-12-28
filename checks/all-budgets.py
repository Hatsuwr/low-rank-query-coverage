"""Rational controls for Theorem 16. The finite graph checks are small examples."""
from fractions import Fraction as R
from itertools import combinations
from math import comb
assert __debug__

# The test at infinity is approached but never reached at (a,p)=(1,0).
tests=ties=large=0
for h in range(80,161):
    y=R(h,160)
    p=2*y*(1-y)
    b={s:(1-R(1,2**(s-1)))*(y**s+(1-y)**s) for s in range(2,32)}
    ratios=[b[s+1]/b[s] for s in range(2,31)]
    grid={R(j,124) for j in range(1,125)}|{1/z for z in ratios if z>1}
    for a in sorted(grid):
        f={s:a**s*b[s] for s in b}
        if a*y==1:
            assert all(f[s]<f[s+1]<1 for s in range(2,31))
            continue
        stop=next(s for s in range(2,31) if f[s+1]<=f[s])
        value=max(f.values())
        winners=[s for s in f if f[s]==value]
        tie=f[stop]==f[stop+1]
        assert winners==list(range(stop,stop+1+tie))
        assert all(f[s+1]<f[s] for s in range(stop+1,31))
        assert (a*b[6]<=b[5])==(stop<=5)
        assert a>R(30,31) or stop<=5
        assert (a*b[3]<=b[2])==(stop==2)
        if winners[-1]>=6:
            assert p<R(1,2**(winners[-1]-2))
            large+=1
        tests+=1
        ties+=tie
print("Scaled cut profiles",tests,"ties",ties,"active size at least six",large)

total=0
for N in range(5,51):
    for k in range(2,N-1):
        for s in range(2,N+1):
            assert R(comb(N-s,k),comb(N,k))==R(comb(N-k,s),comb(N,s))
            total+=1
print("Column avoidance identities",total)

# Use bit sets to count every connected component of every induced subgraph.
# Ambiguities are stored multiplied by 2^5 for graphs on at most six vertices.
def ambiguity(G,S):
    c=0
    while S:
        c+=1
        U=S&-S
        while U:
            b=U&-U
            S^=b
            U=(U|G[b.bit_length()-1])&S
    return 32-(1<<(6-c))
def graph(m,edges,mask):
    G=[0]*m
    for e,(u,v) in enumerate(edges):
        if (mask>>e)&1:
            G[u]|=1<<v
            G[v]|=1<<u
    return G
def sums(G):
    m=len(G)
    a=[0]*(m+1)
    for S in range(1,(1<<m)):
        a[S.bit_count()]+=ambiguity(G,S)
    return a
def cut(m,j):
    return [0]+[(32-(1<<(6-s)))*(comb(j,s)+comb(m-j,s)) for s in range(1,m+1)]
def slack(G):
    odd=bad=0
    for idx in combinations(range(6),3):
        S=sum(1<<v for v in idx)
        odd+=(sum((G[v]&S).bit_count() for v in idx)//2)%2
    for idx in combinations(range(6),4):
        S=sum(1<<v for v in idx)
        seq=tuple(sorted((G[v]&S).bit_count() for v in idx))
        bad+=seq not in ((0,0,0,0),(1,1,1,3),(1,1,2,2),(2,2,2,2))
    return odd,bad
def splits(a,N):
    return {s: R(sum(a[u] for u in (s,N-s) if u<len(a)),32*comb(N,s))
            for s in range(2,N//2+1)}
zero=compared=0
for m in range(2,7):
    edges=list(combinations(range(m),2))
    cuts={j*(m-j):j for j in range(m//2+1)}
    controls={}
    for e,j in cuts.items():
        H=graph(m,edges,sum(1<<z for z,(u,v) in enumerate(edges) if u<j<=v))
        a=cut(m,j)
        assert sums(H)==a
        for k in (2,3,4,6,7):
            N=m+k
            if N<5:continue
            b=splits(a,N)
            best=max(b.values())
            controls[e,k]=(min(s for s in b if b[s]==best),best)
    for mask in range(1<<len(edges)):
        G=graph(m,edges,mask)
        if m==6:
            odd,bad=slack(G)
            assert 3*odd<=8*bad
            zero+=bad==0
        e=mask.bit_count()
        if e not in cuts:continue
        a=sums(G)
        for k in (2,3,4,6,7):
            if m+k<5:continue
            s,best=controls[e,k]
            # Compare every graph at the same split as its corresponding cut.
            assert splits(a,m+k)[s]>=best
            compared+=1
assert zero==32
print("Six-position graphs",1<<15,"all four-sets tight",zero)
print("Finite cut controls",compared,"graph and column combinations, m from 2 to 6")
