"""Audit the offline design calculator with Python 3.12+ and Node.js 24.

The finite oracle below counts components directly on all row subsets. The
browser uses sign counts and binomial coefficients instead. Large examples
are checked by a full rational scan using a separate sum over leaf counts.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb as C
from pathlib import Path
import json
import subprocess

if not __debug__:
    raise RuntimeError("Enable Python assertions")
source=Path(__file__).with_name('design.html').read_text(encoding='utf8')
engine=source.split('<script>')[1].split('// End of calculation')[0]
assert 'function finite(' in engine and 'document.' not in engine

def direct(N,k,e,alternative=False,by_split=False):
    m=N-k
    j=max(i for i in range(m//2+1) if i*(m-i)<=e)
    r=e-j*(m-j)
    # Relabel uniformly, as in Theorem 16.
    edges={(i,l) for i in range(j) for l in range(j,m)}
    if alternative:
        edges-={(i,j) for i in range(j)}
        edges.update((j,v) for v in range(j+1,2*j+r+1))
    elif e>=m*m//4:
        edges.update(sorted(set(combinations(range(m),2))-edges)[:r])
    else:edges.update((j,v) for v in range(j+1,j+r+1))
    assert len(edges)==e
    total=[F(0)]*(N+1)
    for s in range(2,m+1):
        for S in combinations(range(m),s):
            label={v:v for v in S}
            for i,l in edges:
                if i in label and l in label:
                    u,v=label[i],label[l]
                    if u!=v:
                        for w in S:
                            if label[w]==v:label[w]=u
            c=len(set(label.values()))
            total[s]+=1-F(1,2**(c-1))
        total[s]/=C(N,s)
    values={s:total[s]+total[N-s] for s in range(1,N//2+1)}
    return values if by_split else max(values.values())

def scan(N,k,e):
    m=N-k
    j=max(i for i in range(m//2+1) if i*(m-i)<=e)
    h=m-j
    r=e-j*h
    def term(s):
        if s>h:return F(0)
        succ=C(j,s)+C(h-1,s)+sum(2**z*C(r,z)*C(h-1-r,s-1-z) for z in range(min(r+1,s)))
        return F(C(j,s)+C(h,s),C(N,s))-F(succ,C(N,s)*2**(s-1))
    return max(term(s)+term(N-s) for s in range(2,N//2+1))

small=[(N,k,e) for N in range(5,13) for k in range(2,N+1) for e in range(1+C(N-k,2))]
large=[(87,2,1385),(1002,2,160000),(102,2,724),(52,5,90),(11,3,0),(100,2,1680)]
limit=[(F(a,12),2*F(i,24)*F(24-i,24)) for a in range(1,13) for i in range(13) if (a,i)!=(12,0)]
limit+=[(F(30,31),F(0)),(F(1),F(2,5)),(F(1),F(3,100)),(F(1),F(1,10**12))]
inputs=[small+large,[[str(a),str(p) if p.denominator<=10**12-1 else '0.000000000001'] for a,p in limit]]
probe="""
const inputs=JSON.parse(require('node:fs').readFileSync(0,'utf8'));
function compact(q){return [String(q.n),String(q.d)]}
const actual=inputs[0].map(t=>{
 const v=finite(...t);
 return [compact(v.loss),compact(v.bound),v.proof,!!v.alt];
});
const limits=inputs[1].map(t=>{
 const v=phase(...t.map(parseFraction));
 return [compact(v.peak),v.winners];
});
console.log(JSON.stringify([actual,limits]));
"""
proc=subprocess.run(['node','-e',engine+probe],input=json.dumps(inputs),text=True,
                    encoding='utf8',capture_output=True,timeout=120)
assert not proc.returncode,proc.stderr
actual,limits=json.loads(proc.stdout)
def val(x):return F(*map(int,x))
for g,(x,y,proof,alt) in zip(small+large,actual,strict=True):
    test=direct(*g) if g in small else scan(*g)
    assert val(x)==test and 0<=val(y)<=test<=1,g
    if proof and not alt:assert val(y)==test
    if alt and g in small:assert direct(*g,alternative=True)==val(y)
    if g in small and g[0]-g[1]<=9:assert proof
    if g[:2]==(11,2) and 9<=g[2]<=11:
        case=g[2]-9
        assert proof=='eleven' and alt==(case>0)
        assert test==[F(177,704),F(1271,5280),F(201,880)][case]
        assert val(y)==[F(177,704),F(127,528),F(5,22)][case]
        assert test-val(y)==[0,F(1,5280),F(1,880)][case]
    if g==(87,2,1385):
        assert 1-test==F(14918,21199) and 1-val(y)==F(300061,423980) and alt
    if g==(1002,2,160000):assert proof=='edit'
for (a,p),(v,w) in zip(limit,limits,strict=True):
    # Expand the power sums by the binomial theorem around x=y=1/2.
    def test(s):
        g=1-F(1,2**(s-1))
        return g*a**s*sum(C(s,j)*(1-2*p)**(j//2) for j in range(0,s+1,2))/2**(s-1)
    f={s:test(s) for s in range(2,52)}
    assert val(v)==max(f.values()) and [s for s in f if f[s]==val(v)]==w
# Check the finite certificate in the eleven-row explanation.
bounds=[F(39,50),F(61,72),F(717,784),F(2493,2560),F(283,288)]
cases=[]
for m,bound in zip(range(5,10),bounds,strict=True):
    ratios=[]
    for k in [2,3]:
        N=m+k
        for e in range(m,m*m//4):
            if (m,k)==(9,2) and e<=11:continue
            H=direct(N,k,e,by_split=True)
            assert H[1]==0 and H[2]==F(C(m,2)-e,2*C(N,2))
            ratios.extend(H[s]/H[2]for s in H if s>=3)
            cases.append(m)
    assert max(ratios)==bound<1
assert [cases.count(m)for m in range(5,10)]==[2,6,10,16,19]
for e in [9,10]:
    def f(d):return d*d-8*(1-F(1,2**max(0,7+d-e)))
    a,b,c=(F(11,2),0,3) if e==9 else (F(19,4),F(17,4),4)
    assert all(f(d)<=1+a*(d-1)+b*(d==6) for d in range(1,7))
    assert all(f(d)<=1+c*(d-1) for d in range(1,e-5))
    assert 9*e-9-a*(2*e-9)-b==F(45 if e==9 else 49,2)
    assert 9*e-f(7)-8-c*(2*e-15)==(F(91,4) if e==9 else F(41,2))
    target=F(135,8) if e==9 else F(47,2)
    assert (504-21*e+target)/1320==(F(177,704) if e==9 else F(127,528))
    for leaves in ([[2]*2+[1]*6] if e==9 else [[3,2,2]+[1]*5,[2]*4+[1]*4]):
        # The universal hub contributes e-8 triangles. Deleting it leaves a forest.
        D=9*e-64-sum(d*d for d in leaves)+6*(e-8)
        assert D+64-f(8)>=target
print("Eleven-row proof and",len(cases),"remaining finite comparisons")
print("Direct row-subset audits",len(small),"full split scans",len(large),"limiting profiles",len(limit))

# Use independent fractions for the sharpened finite test and the bracket.
# Hexadecimal output avoids the interpreter's limit on decimal digits.
def wire(x):
    return [hex(x.numerator), hex(x.denominator)]

def cut_test(N,k,j):
    m=N-k
    def containment(s):
        return F(C(j,s)+C(m-j,s),C(N,s))
    def loss(s):
        u=containment(s)
        return u-u/2**(s-1) if u else u
    def strict(s):
        if s<3 or s>m or 3*j>m:return False
        x=F(j,m)
        if s>=6 and 2*x*(1-x)>F(1,2**(s-2)):return False
        A=1+1/(F(1,2)-x)
        c=1/([8,240,192][s-3]*A) if s<=5 else F(s,800 if s<8 else 50)
        pi=F(1)
        for r in range(1,s):pi*=1-F(r,m)
        E=F(C(s,2),2)*(1-pi*m/(m-1))
        beta=F(C(m,s),C(N,s))
        return 4*beta*(c-E)>pi*m*m*loss(N-s)
    values={}
    for s in range(2,N//2+1):
        values[s]=loss(s)+loss(N-s)
        # Each part contributes [C(N-s,d)+C(s,d)] / C(N,d) before
        # loss factors, decreasing up to the midpoint by Pascal's rule.
        if containment(s)+containment(N-s)<max(values.values()):break
    best=max(values.values())
    winners=[s for s,v in values.items() if v==best]
    method='empty' if j==0 else 'pair' if 2 in winners else 'edit' if any(map(strict,winners)) else ''
    return best,winners,method

# Include both passing and failing edit comparisons, sizes 3 through 8,
# the cutoff and its neighbors, the first interval, and the order cap.
settings=[(25,2,2),(25,2,5),(50,2,2),(64,2,2),(100,2,13),(150,2,2),
          (300,2,2),(600,2,2),(3000,2,10),(13000,2,1000),(15000,2,300),
          (24000,2,200),(30000,2,1000),(32767,2,2),(32768,2,0),
          (32768,2,2),(32769,2,2),(50000,40000,1),(50000,40000,4998),
          (1000000,2,2)]
controls=[]
covered={True:set(),False:set()}
for N,k,j in settings:
    m=N-k
    v,w,method=cut_test(N,k,j)
    if method in ('edit',''):covered[bool(method)].update(w)
    adjacent=None
    assert (j+1)*(m-j-1)>j*(m-j)+1
    if N>=5:
        if N>=32768:assert method
        t,_,cert=cut_test(N,k,j+1)
        if N>=32768:assert cert
        L=1+(N-1).bit_length()
        width=F(L,N)+F(L,N)**2
        assert 0<=v-t<=width
        adjacent=[wire(t),wire(width)]
    controls.append([N,k,j,wire(v),w,method,adjacent])
assert all(set(range(3,9))<=s for s in covered.values())
cut_probe="""
const cases=JSON.parse(require('node:fs').readFileSync(0,'utf8'));
const eq=(q,v)=>q.n*BigInt(v[1])===q.d*BigInt(v[0]);
for(const [N,k,j,peak,winners,method,adjacent] of cases){
 const m=N-k,e=j*(m-j);
 const p=scan(N,m,j,0),start=finite(N,k,e),next=finite(N,k,e+1);
 if(!eq(p.peak,peak)||!eq(start.loss,peak)||p.winners.join()!==winners.join()||
    certificate(N,m,j,p)!==method||!start.exact||!eq(start.bound,peak)||start.interval||!!next.interval!==!!adjacent)
    throw Error("Cut test failed at "+[N,k,j]);
 if(adjacent){
   const I=next.interval;
   if(!start.exact||I.a!==e||I.b!==(j+1)*(m-j-1)||!eq(I.lower,peak)||
      !eq(I.upper,adjacent[0])||!eq(I.width,adjacent[1])||cmp(next.loss,I.lower)>0n||
      cmp(next.bound,I.upper)<0n)throw Error("Bracket test failed at "+[N,k,j]);
 }
}
"""
proc=subprocess.run(['node','-e',engine+cut_probe],input=json.dumps(controls),
                    text=True,encoding='utf8',capture_output=True,timeout=120)
assert not proc.returncode,proc.stderr
print("Cut comparisons",len(controls),"adjacent brackets",sum(bool(t[-1]) for t in controls))
