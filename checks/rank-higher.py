"""Independent small checks for the higher rank arguments. NumPy only."""
import numpy as np
from itertools import combinations,product
rng=np.random.default_rng(262626)
def matrix(m,t,cplx=False):
    a=rng.normal(size=(m,t))
    if cplx:a=a+1j*rng.normal(size=a.shape)
    return a/np.linalg.norm(a,axis=1,keepdims=True)
count=0
for m in range(1,10):
    for t in range(1,m+1):
        for comp in [False,True]:
            Y=matrix(m,t,comp)
            out=[]
            for j in range(m*t):
                for s in ([1,1j] if comp else [1]):
                    U=np.zeros_like(Y);U.flat[j]=s
                    U-=(U*Y.conj()).real.sum(1,keepdims=True)*Y
                    V=U@Y.T.conj();V+=V.T.conj().copy()
                    out.append(np.r_[V.real.ravel(),V.imag.ravel()])
            k=np.linalg.matrix_rank(np.stack(out),tol=1e-9)
            assert k==((2*t-1)*m-t*t if comp else (t-1)*m-t*(t-1)//2)
            count+=1
print('Gram Jacobian dimensions:',count)
N=7
paths=0
for comp,q in [(False,2),(True,3)]:
    for r in (2,3,4):
        Y=matrix(N,r,comp)
        for C in combinations(range(N),r-1):
            I=[a for a in range(N) if a not in C]
            # Projection in row coordinates and the residual normal.
            U=Y[list(C)]
            P=U.conj().T@np.linalg.inv(U@U.conj().T)@U
            base=Y@P
            residual=Y-base
            basegram=Y@Y.conj().T
            assert np.linalg.matrix_rank(residual,1e-8)==1
            for e in [0,1,2]:
                entries=list(zip(I,I[1:]))[:e]
                seen=set()
                for z in product(range(q),repeat=len(I)-1):
                    Z=base+residual
                    roots=np.exp(2j*np.pi*np.array((0,)+z)/q)
                    if not comp:roots=roots.real
                    Z[I]=base[I]+residual[I]*roots[:,None]
                    B=Z@Z.T.conj()
                    assert np.max(abs(B[:,C]-basegram[:,C]))<1e-8
                    if all(abs(B[i,j]-basegram[i,j])<1e-9 for i,j in entries):
                        seen.add(tuple(np.rint(roots.real*10).tolist()+np.rint(roots.imag*10).tolist()))
                assert len(seen)==q**(N-r-e)
                paths+=1
print('Residual phase orbit checks:',paths)
