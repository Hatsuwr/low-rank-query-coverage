"""Exact checks for finite real cut budgets. Python 3.10 or later."""
if not __debug__: raise RuntimeError("Enable assertions")
from itertools import combinations, permutations
from math import comb
def pindex(i,j):
    if i>j: i,j=j,i
    return j*(j-1)//2+i
def a(mask,i,j): return 0 if i==j else (mask>>pindex(i,j))&1
def take(mask,idx): return sum(((mask>>k)&1)<<i for i,k in enumerate(idx))
def subidx(n,k):
    return [tuple(pindex(f[i],f[j]) for j in range(k) for i in range(j))
            for f in combinations(range(n),k)]
slack4={"0000":0,"0011":8,"0112":3,"0222":3,"1111":31,"1113":0,
        "1122":0,"1223":7,"2222":0,"2233":14,"3333":21}
f=(0,0,1,1,-1,-1,0,0); h=(0,0,1,-1,1,-1,1,0); k0=(1,1,0,0,0,0,-1,0)
def tab(mask,u,v,w,z): return 4*a(mask,u,z)+2*a(mask,v,z)+a(mask,w,z)
def flag(mask,u,v,w,x,y):
    if a(mask,u,w) or a(mask,v,w): return 0
    p,q=tab(mask,u,v,w,x),tab(mask,u,v,w,y)
    if a(mask,u,v): return 3*f[p]*f[q]+h[p]*h[q]+2*k0[p]*k0[q]
    return 6*f[p]*f[q]
Q4=[]; J4=[]; Q5=[]
for mask in range(64):
    Q4.append(slack4["".join(map(str,sorted(sum(a(mask,u,v) for v in range(4)) for u in range(4))))])
    J4.append(sum(flag(mask,u,v,w,z,z) for u,v,w,z in permutations(range(4))))
p5=list(permutations(range(5)))
for mask in range(1024):
    es=[(u,v) for u,v in combinations(range(5),2) if a(mask,u,v)]
    P=sum(len(set(x+y))==4 for x,y in combinations(es,2))
    seen=set(); c=0
    for v in range(5):
        if v in seen: continue
        c+=1; seen.add(v); todo=[v]
        while todo:
            u=todo.pop()
            for w in range(5):
                if a(mask,u,w) and w not in seen: seen.add(w); todo.append(w)
    R=sum(flag(mask,*p) for p in p5)
    Q5.append(192-192//2**(c-1)-180+45*len(es)-15*P-R)
idx={k:subidx(6,k) for k in (3,4,5)}
Dtab=((0,0),(1,0),(1,0),(0,0),(1,0),(0,0),(0,0),(0,1))
count=0; margins=None; ds=None
for mask in range(32768):
    triples=[Dtab[take(mask,f)] for f in idx[3]]
    O=sum(o for o,t in triples); T=sum(t for o,t in triples); D=O+3*T
    xx=[take(mask,f) for f in idx[4]]
    assert 2*sum(Q4[z] for z in xx)>=3*D
    J=sum(J4[z] for z in xx); Q=sum(Q5[take(mask,f)] for f in idx[5])
    B=3*T-O
    def F(m): return (m-3)*(m-4)*Q-2*(m-3)*J-45*(m-4)*B
    y=[F(43),41*F(43)-1152*D,F(57)-1152*D]
    dd=[F(44)-F(43),F(58)-F(57)]
    assert min(y+dd)>=0
    if D:
        count+=1
        margins=y if margins is None else list(map(min,zip(margins,y)))
        ds=dd if ds is None else list(map(min,zip(ds,dd)))
print('six-vertex graph checks',32768,'noncuts',count,'min margins',margins,'forward',ds)
def C(n,k): return comb(n,k) if 0<=k<=n else 0
def W(N,k,j,s):
    b=N-k-j
    return (sum((2**N-2**(N+1-u))*(C(j,u)+C(b,u)) for u in (s,N-s)),C(N,s))
checks=0
for N in range(6,81):
    for k in range(2,N+1):
        for j in range((N-k)//2+1):
            d=k+j
            if d<4 or 7*d<N or N-k<=1: continue
            a1,b1=W(N,k,j,2); a2,b2=W(N,k,j,3)
            pair_only=(a1*b2>a2*b1 and j>=2)
            if a2*b1>a1*b2:a1,b1=a2,b2
            for s in range(4,N//2+1):
                x,y=W(N,k,j,s); assert x*b1<=a1*y,(N,k,j,s)
                if pair_only: assert x*b1<a1*y
            checks+=1
assert checks==41936
print('d>=N/7 finite checks',checks)
for N in range(29,160+1):
    for k,j in [(2,2),(2,3),(3,2)]:
        if N-k >= (57 if k+j==4 else 43):continue
        x,y=W(N,k,j,5)
        assert any(x*v<u*y for u,v in [W(N,k,j,s) for s in range(2,N//2+1) if s!=5])
print('split-5 predecessor cases pass')

# Additional endpoint checks for the small-d proof of the adjacent-budget bound.
# W returns the loss multiplied by 2**N as an integer numerator and denominator.
locations=0
for N in range(5,256):
    for k,j in ((2,0),(2,1),(3,0)):
        vals=[W(N,k,j,s) for s in range(2,N//2+1)]
        for s,(x,y) in enumerate(vals,2):
            if (1 << (s-1))>N:
                assert any(x*b<a*y for a,b in vals)
        locations+=1
print("small d locations",locations)
