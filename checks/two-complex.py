"""Independent exact check of the two-dimensional complex cycle lemma.
Each vector has Gaussian integer coordinates. Inner products use integer
pairs. We compare centers by cross multiplication, without any square roots.
The second pass checks the two circle identities for the true root.
"""
from itertools import combinations, product
from fractions import Fraction
from functools import lru_cache
from math import comb

def add(x,y):return (x[0]+y[0],x[1]+y[1])
def neg(x):return (-x[0],-x[1])
def conj(x):return (x[0],-x[1])
def dot(x,y):return add(mul(conj(x[0]),y[0]),mul(conj(x[1]),y[1]))
def mul(x,y):return (x[0]*y[0]-x[1]*y[1],x[1]*y[0]+x[0]*y[1])
def sq(x):return x[0]**2+x[1]**2
v=[((1,0),(i,j)) for i,j in product(range(-2,3),repeat=2)]+[((0,0),(1,0))]
I=tuple(range(len(v)))
w=[dot(x,x)[0]for x in v]
G=[[dot(x,y)for y in v]for x in v]
dist=[[1-Fraction(sq(G[a][b]),w[a]*w[b]) for b in I]for a in I]
def proj(i):
    x,y=v[i]
    z=mul(x,conj(y))
    return tuple(Fraction(t,w[i])for t in (sq(x),*z,sq(y)))
P=[proj(i)for i in I]
@lru_cache(None)
def center(a,b,y):
    z=mul(G[a][b],G[b][y])
    diff=add(mul((w[b],0),G[a][y]),neg(z))
    assert sq(diff)==(w[a]*w[b]-sq(G[a][b]))*(w[y]*w[b]-sq(G[b][y]))
    return z
def bad(a,b,x,y):
    return mul((w[x],0),center(a,b,y))==mul((w[b],0),center(a,x,y))
assert len(set(P))==len(I)
tested=double=single=closest=0
for four in combinations(I,4):
    least=min(dist[a][b] for a,b in combinations(four,2))
    for a,b in combinations(four,2):
        x,y=(z for z in four if z not in (a,b))
        tested+=1
        s=bad(a,b,x,y)+bad(a,b,y,x)
        single+=int(s==1)
        closest+=int(dist[a][b]==least)
        if s==2:
            double+=1
            assert all(A+B==X+Y for A,B,X,Y in zip(P[a],P[b],P[x],P[y]))
            assert dist[a][b]>dist[a][x]>=least
assert tested==6*comb(len(I),4) and min(double,single,closest)>0
print('Distinct complex rays:',len(I),'choices of anchor set and pair:',tested)
print('One coincident orientation:',single,'both:',double,'closest anchor choices:',closest)
print('All double coincidences obey midpoint identity, none have closest anchors.')
print('Exact circle identities:',center.cache_info().currsize)
for t in range(2,48):
    for h in range(74):
        m=t+h
        real=(t-1)*m-t*(t-1)//2
        dim=(2*t-1)*m-t*t
        cost=sum(m-j-1 for j in range(t-2))+1+3*(h//2)+2*(h%2)
        assert cost==(dim+1)//2==real+(h+1)//2
print('Entry counts verified for 2 <= t <= 47, 0 <= h <= 73.')
