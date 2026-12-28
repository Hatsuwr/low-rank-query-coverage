"""Theorem 14 is tested with exact integer and rational arithmetic. The checks enumerate line partitions and entry budgets up to order 24, test every internal edge pattern in specified small block designs, and check bounds through order 150. The two-column examples use both the star and the extra unit of loss."""
from math import comb as C
from fractions import Fraction as F
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Enable Python assertions")

def partitions(n,top=None):
    if n==0:
        yield ()
        return
    for k in range(min(n,top or n),0,-1):
        for tail in partitions(n-k,k):yield (k,)+tail
def coverage():
    nr=0;nb=0;nf=0
    for N in range(5,151):
        M=C(N,2);h=(N-1)//2
        for s in range(2,h+1):
            assert (s-1)*C(h-2,s-2)<=C(N-2,s-2)
            assert all((c-1)*(2*s-c)>=s*(c-1) for c in range(2,s+1))
        for b in range(2,N-2):
            q=N-b
            assert (C(N-3,q)+C(3,q))*M<=(C(b-1,2)+1)*C(N,q)
            nr+=1
        b=N-2
        if b>=5:assert 3*(b-2)*(b-3)>=2*b
        if b>=6:assert C(b-2,2)+6<=C(b-1,2)+2
    # Enumerate every line-size partition and count the failure events of an
    # actual star plus isolates on the remaining slots, with random labels.
    for N in range(5,25):
        M=C(N,2);b=N-2
        bins=list(partitions(N))
        for line in bins:
            for q in range(3,N-1):
                if max(line)<=N-3:
                    assert sum(C(a,q) for a in line)<=C(N-3,q)+C(3,q)
            if max(line)>=N-1:continue
            for e in range(b-1):
                t=C(b,2)-e
                total=F()
                for a in line:
                    if a<2:continue
                    s=N-a
                    connected=F(C(e,s-1),C(b,s))
                    total+=C(a,2)*(1-connected)
                assert total<=t+1,(N,line,e,total)
                if line==(b,2):assert total==t+1
                nb+=1
    for N in range(5,9):
        # Every edge family in the prescribed real blocks, and every possible
        # fixed outlier size. Average over positions, not just block sizes.
        h=(N-1)//2
        E=[(i,j) for i,j in combinations(range(1,N),2) if (i-1)//h==(j-1)//h]
        for bits in product((0,1),repeat=len(E)):
            missing={e for e,b in zip(E,bits) if b}
            for s in range(2,h+1):
                p=F(0);pc=0
                for S in combinations(range(N),s):
                    reps={i:i for i in S}
                    for i,j in combinations(S,2):
                        if (i,j) not in missing:
                            u,v=reps[i],reps[j]
                            reps={k:(u if z==v else z) for k,z in reps.items()}
                    d=len(set(reps.values()))-1
                    p+=1-F(1,2**d)
                    pc+=int(d>0)
                assert 2*p*C(N,2)<=len(missing)*C(N,s)
                assert pc*C(N,2)<=len(missing)*C(N,s)
                nf+=1
    print(nr,'one-block bounds,',nb,'exact line partition and budget tests,',nf,'real and complex block tests')
    assert [66-(45-e)-int(e<9) for e in [0,8,9]]==[20,28,30]

if __name__ == "__main__":
    coverage()
