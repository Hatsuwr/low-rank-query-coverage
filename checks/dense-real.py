"""Independent small graphs, exact bounds and design comparisons for real rank two."""
from fractions import Fraction as F
from math import comb as C
from itertools import combinations
if not __debug__:raise RuntimeError("Enable assertions.")

def loss(c):
    return 1-F(1,1<<(c-1)) if c else F(0)

def cut(m,e):
    a=next(x for x in range(m//2,-1,-1) if x*(m-x)<=e)
    b=m-1-a
    r=e-a*(m-a)
    return a,b,r,b-a-r

def best_d(m,e):
    a,b,r,d=cut(m,e)
    return min(r*(m-1-r+2*a),d*(m-1-d))

def design(m,e):
    a,b,r,d=cut(m,e)
    edges=set((i,j) for i in range(a) for j in range(a,m-1))
    if 3*r<=b-a:
        nb=range(a+r)
    else:
        nb=range(a,a+b-d)
    edges.update((j,m-1)for j in nb)
    assert len(edges)==e
    return edges

def components(s,edges):
    lab={i:i for i in s}
    for i,j in edges:
        if i in s and j in s and lab[i]!=lab[j]:
            before,after=lab[i],lab[j]
            lab={x:after if v==before else v for x,v in lab.items()}
    return len(set(lab.values()))

def four():
    uv=list(combinations(range(4),2))
    tab={}
    for mask in range(64):
        edges={x for i,x in enumerate(uv) if mask>>i&1}
        adj=[{u for u in range(4) if tuple(sorted((u,v)))in edges}for v in range(4)]
        R=0
        for u,v in set(uv)-edges:
            w,z={0,1,2,3}-{u,v}
            R+=((w in adj[u])-(w in adj[v]))*((z in adj[u])-(z in adj[v]))
        P=sum(set(x).isdisjoint(y) for x,y in combinations(edges,2))
        slack=42*(F(8,7)*loss(components(range(4),edges))-1+F(len(edges),3)-F(P+R,6))
        typ=''.join(map(str,sorted(map(len,adj))))
        assert slack>=0 and tab.setdefault(typ,slack)==slack
    assert [tab[x] for x in sorted(tab)]==[0,8,3,3,31,0,0,7,0,14,21]
    print("Four-vertex inequality: 64 labeled graphs, 11 slack values.")

def extremum():
    # All graphs, including disconnected ones. The objective is evaluated directly.
    count=0
    for m in [6,7]:
        uv=list(combinations(range(m),2))
        index=dict(zip(uv,range(len(uv))))
        tri=[sum(1<<index[x] for x in combinations(t,2))for t in combinations(range(m),3)]
        for e in range(2*(m-2),m*m//4):
            low=10**9
            for inds in combinations(range(len(uv)),e):
                mask=sum(1<<z for z in inds)
                D=sum((0,1,0,3)[(mask&t).bit_count()]for t in tri)
                low=min(low,D);count+=1
            assert low==best_d(m,e)
    print("Weighted triples: exhaustive graphs =",count)

def small():
    count=0
    for m in range(6,16):
        for e in range(C(m,2)):
            a,b,r,d=cut(m,e)
            if e>=m*m//4 or 4*a<m-1 or a<2:continue
            edges=design(m,e)
            sums=[sum(loss(components(set(s),edges))for s in combinations(range(m),size)) for size in range(m+1)]
            for k in (2,3,4,7):
                N=m+k
                def B(z):return sums[z]/C(N,z) if 2<=z<=m else F(0)
                value=max(B(s)+B(N-s) for s in range(1,N//2+1))
                expected=max(F(C(m,2)-e,2*C(N,2)),F(6*C(m,3)-3*e*(m-2)+best_d(m,e),8*C(N,3)))
                assert value==expected,(m,e,k,value,expected)
                count+=1
    print("Optimal designs, direct averages over all subsets: budgets =",count)

def large():
    count=0
    for m in range(6,129):
        N=m+2
        for a in range((m+2)//4,(m-2)//2+1):
            b=m-1-a
            def U(s):return (loss(s)*(C(a+1,s)+C(b+1,s))+F(C(b,s-1),2))/C(N,s)
            assert C(N,2)*(U(4)+U((N+1)//2))<=F(C(a+1,2)+C(b,2),2)
            count+=1
    w=128
    assert (F(287,320)+F(27,8*w))/(1-F(2,w))*(1+F(15,16)**62)<1
    print("Finite range of the large-split proof: (m,a) comparisons =",count)

def columns():
    count=0
    for N in range(5,111):
        for k in range(2,N-1):
            m=N-k
            def charge(s):return F(s*C(N-s,k),2*C(N-2,k)) if s>=2 else 0
            def emp(s):return loss(s)*F(C(m,s),C(N,s)) if 2<=s<=m else 0
            criterion=k>=3 and 3*k>=N-2 and (N,k)!=(11,3)
            assert (max(emp(s)+emp(N-s)for s in range(1,N//2+1))==F(C(m,2),2*C(N,2)))==criterion
            if criterion:assert max(charge(s)+charge(N-s) for s in range(2,N//2+1))==1
            count+=1
    print("Column threshold: nontrivial order and column choices =",count)

four();extremum();small();large();columns()
