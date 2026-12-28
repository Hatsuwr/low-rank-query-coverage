"""The two-line check covers all 1,098 labeled residual graphs of orders two through five. It compares 234,228 partitions with the two-class payoffs, checks both star formulas, verifies small unicyclic and disconnected cases and runs the one-column partition recurrence through 180 residual vertices. The mixture and the real asymptotic are proved in the manuscript."""
import math
import random
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
from math import comb as C, exp, log, sin, cos, sinh, cosh, pi, sqrt

if not __debug__:
    raise RuntimeError("Enable Python assertions")

@lru_cache(None)
def parts(n,m):
    if n==0:return ((),)
    return tuple((i,)+tail for i in range(min(n,m),0,-1) for tail in parts(n-i,i))

def components(m,E):
    adj=[0]*m
    for i,j in E:
        adj[i]|=1<<j
        adj[j]|=1<<i
    S=[0]*(m+1); T=[0]*(m+1)
    for mask in range(1,1<<m):
        a=mask; c=0
        while a:
            c+=1; x=a&-a
            while x:
                k=x&-x
                a^=k
                x=(x^k)|(adj[k.bit_length()-1]&a)
        s=mask.bit_count()
        S[s]+=int(c==1)
        T[s]+=1<<(s-c)
    return S,T

def star(m,e,s):
    if s<2:return F(1)
    return F(C(m,s)+sum(C(e,j)*C(m-j-1,s-j-1) for j in range(1,s)),2**(s-1)*C(m,s))
def total(n,k,P):
    def f(a):
        return C(a,k)*(1-P[n-a]) if a>=k else 0
    loss,a=max((f(n-a)+f(a),-a) for a in range(1,n//2+1))
    return 1-loss/C(n,k),-a

def game():
    graphs=profile=tests=stars=0
    for m in range(2,6):
        allE=list(combinations(range(m),2))
        for e in range(len(allE)+1):
            best={}
            for E in combinations(allE,e):
                graphs+=1
                S,T=components(m,E)
                for real in (0,1):
                    P=[F(1)]+[F(T[s],C(m,s)*2**(s-1)) if real else F(S[s],C(m,s)) for s in range(1,m+1)]
                    assert all(s*(1-P[s-1])>=(s-1)*(1-P[s]) for s in range(3,m+1))
                    if e<m:
                        for s in range(2,m+1):
                            top=star(m,e,s) if real else F(C(e,s-1),C(m,s))
                            assert P[s]<=top
                            if not e or all(0 in a for a in E):assert P[s]==top
                            stars+=1
                    for k in range(max(2,5-m),6):
                        n=m+k
                        value,_=total(n,k,P)
                        f=[C(a,k)*(1-P[n-a]) if a>=k else F(0) for a in range(n+1)]
                        for A in parts(n,n):
                            assert sum(f[a] for a in A)<=C(n,k)*(1-value)
                            tests+=1
                        profile+=1
                        best[k,real]=max(best.get((k,real),0),value)
            for (k,real),v in best.items():
                n=m+k
                if not real:
                    assert v==1-F(C(m,2)-e+int(k==2 and e<m-1),C(n,2))
                elif e<m:
                    assert v==total(n,k,[star(m,e,s) for s in range(m+1)])[0]
    print('12. All labelled residual graphs, orders 2 through 5 =',graphs,'payoff profiles =',profile)
    print('12. Partition comparisons =',tests,'star upper tests =',stars)
    for e in (0,6,9):
        p,a=total(12,2,[star(10,e,s) for s in range(11)])
        print('12. Real N=12 k=2 e=%d, smaller class %d, coverage %s = %.7f'%(e,a,p,p))
def cycles():
    graphs=0
    for m in range(5,7):
        for E in combinations(combinations(range(m),2),m):
            S,_=components(m,E)
            cycle=bool(S[m]) and all(sum(i in pair for pair in E)==2 for i in range(m))
            if not cycle:
                assert S[m-1]<=m-1 and S[m-2]<=C(m-1,2) and S[3]<=C(m-1,2)
            else:
                assert all(S[s]==m for s in range(1,m))
            graphs+=1
    print('12. Labelled m-edge graphs, m=5,6, including disconnected =',graphs)
    for m in range(5,181):
        n=m+1
        odds=F((m-5)*(m-1),2*m*(m-4))
        z=odds/(1+odds)
        P=[F(1) if s<=1 or s==m else z*F(m,C(m,s))+(1-z)*(F(2,m-1) if s==2 else F(s,m)) for s in range(m+1)]
        T=[F(0)]
        for j in range(1,n+1):T.append(min(a*P[n-a]+T[j-a] for a in range(1,j+1)))
        assert T[-1]==4-2*(1-z)/m==(1-z)*F(6*(m-2),m)+z*F(12,m-1)
        if m<=9:
            assert T[-1]==min(sum(a*P[n-a] for a in A) for A in parts(n,n))
            print('12. m =',m,'cycle weight =',z,'minimum N times coverage =',T[-1])
    print('12. Exact partition recursions for m = 5 through 180 passed.')

if __name__ == "__main__":
    game()
    cycles()
