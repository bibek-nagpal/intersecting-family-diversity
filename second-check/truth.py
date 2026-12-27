# exact-ish test of every SDP constraint on real intersecting families, moments computed from scratch
import numpy as np, itertools, random
from math import comb
import cert_ref as R
from gmpy2 import mpq as Q
def test(n,k,seed,kind):
    rnd=random.Random(seed); m=n-1; h=n//2; T=list(range(k,h+2)); pts=range(n)
    if kind=='rand':
        F=[]
        for s in rnd.sample(list(itertools.combinations(pts,k)),comb(n,k)):
            s=set(s)
            if all(s&g for g in F): F.append(s)
            if len(F)>rnd.choice([5,20,60,10**6]): break
    else:
        X,r=kind; F=[set(s) for s in itertools.combinations(pts,k) if len(set(s)&set(range(X)))>=r]
    i=rnd.randrange(n) if kind=='rand' else rnd.choice([0,n-1]); pm=[p for p in pts if p!=i]
    Fm=[sum(1<<pm.index(p) for p in s) for s in F if i not in s]
    lay={};g={}
    for t in set(T)|{m//2}:
        lay[t]=[sum(1<<p for p in c) for c in itertools.combinations(range(m),t)]
    for t in T: g[t]=np.array([float(any(s&f==f for f in Fm)) for s in lay[t]])
    q=m//2; mid=lay[q]; A=np.array([[bin(a&b).count('1')==q-1 for b in mid] for a in mid],float); ev,V=np.linalg.eigh(A)
    lam={j:(q-j)*(m-q-j)-j for j in range(q+1)}
    comps={}
    for t in T:
        B=np.array([[ (a&b)==(a if q>=t else b) for a in lay[t]] for b in mid],float); B/=B.sum(1,keepdims=True); v=B@g[t]; co=V.T@v
        for j in range(q+1):
            if j<=t and j<=m-t:
                s=float(R.Pr(m,t,j)/R.Pr(m,q,j)); s=s if t<=q else 1/s   # eigenvalue^2
                comps[t,j]=V[:,abs(ev-lam[j])<1e-6]@co[abs(ev-lam[j])<1e-6]/np.sqrt(s)/np.sqrt(len(mid))
    G=[1]+[g[t].mean() for t in T]
    H=[[ (lambda b: g[t][b].mean()-g[t][~b].mean())(np.array([s>>p&1 for s in lay[t]],bool)) for p in range(m)] for t in T]
    dmin=None
    gam=min(np.mean([0]) if False else sum(1 for s in F if p not in s) for p in pts)
    # density d: true minimum over all points, rounded down (cap only valid if unstructured & d>theta)
    d={}
    for t in T[:-1]:
        U=[s for s in itertools.combinations(pts,t) if any(f<=set(s) for f in F)]
        d[t]=Q(min(sum(1 for s in U if p not in s) for p in pts),comb(m,t))
    if kind!='rand' and kind[0]==3: d={}
    if any(t<4 and d[t]>Q(t*(t-1)*(t-2)*(4*n-3*t-7),(n-1)*(n-2)*(n-3)*(n-4)) for t in d): d={t:v for t,v in d.items() if t>=4}
    mm,TT,lev,eqs,ins=R.constraints(n,k,d)
    def val(D):
        x=0
        for key,c in D.items():
            c=float(c)
            if key=='1': x+=c
            elif key[0]=='M': x+=c*G[key[1]]*G[key[2]]
            elif key[0]=='S': x+=c*np.dot(H[key[1]],H[key[2]])
            else: j,a,b=key; x+=c*(comps[T[a],j]@comps[T[b],j])/np.sqrt(float(R.Pr(m,T[a],j)*R.Pr(m,T[b],j)))
        return x
    capn=sum(1 for t in d if t>=4 and 2*t<n and d[t]>Q(t*(t-1)*(t-2)*(4*n-3*t-7),(n-1)*(n-2)*(n-3)*(n-4)))
    return max(abs(val(D)) for D in eqs), min(val(D) for D in ins), len(F),capn
print(test(8,2,0,(3,2)))
for kind in [(3,2),(5,3),(7,4)]: print(10,kind,test(10,4 if kind[0]==7 else 3,1,kind))
for s in range(8): print(s,test(10,3,s,'rand'),test(9,2,s,'rand'))
for s in range(3): print('n=12',s,test(12,4,s,'rand'))
print('n=12',test(12,4,1,(5,3)))
