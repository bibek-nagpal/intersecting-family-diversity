# Second exact checker. Constraint formulas re-derived; only the ORDER of multipliers follows the certificate format.
import json,sys
from gmpy2 import mpq as Q, mpz
import itertools
def Pr(m,t,j):
    r=Q(1)
    for x in range(j): r*=Q(t-x,m-t-x)
    return r
def constraints(n,k,d):
    """returns layers, levels, eqs, ineqs. Each = dict of blocks: ('1'):const, ('M',a,b),('S',a,b),(j,a,b) (a<=b), meaning sum coef*entry
    W_j entries are for components scaled by 1/sqrt(P_tj) (Y_j)."""
    m=n-1; h=n//2; T=list(range(k,h+2)); L=len(T); e=Q(m-1,m)
    exists=lambda t,j: j<=t and j<=m-t
    levels={j:[a for a in range(L) if exists(T[a],j)] for j in range(2,m) }
    levels={j:v for j,v in levels.items() if v}
    def addto(D,key,v):
        if v: D[key]=D.get(key,Q(0))+v
    eqs=[{'1':Q(-1),('M',0,0):Q(1)}]; ins=[]
    for a in range(L):
        for b in range(a,L):
            t,u=T[a],T[b]
            D={} # E[(J g_t) g_u] = E g_t ; level1: cov = t(m-u)(m-1)/m^3 * sum h h
            addto(D,('M',a+1,b+1),Q(1)); addto(D,('S',a,b),e*Q(t*(m-u),m*m))
            for j,v in levels.items():
                if a in v and b in v: addto(D,(j,a,b),Pr(m,t,j))
            addto(D,('M',0,a+1),Q(-1)); eqs.append(D)
            if t+u<=m:
                D={}; addto(D,('M',a+1,b+1),Q(1)); addto(D,('S',a,b),-e*Q(t*u,m*m))
                for j,v in levels.items():
                    if a in v and b in v: addto(D,(j,a,b),(-1)**j*Pr(m,t,j)*Pr(m,u,j))
                eqs.append(D)
    for a in range(L-1):
        t=T[a];N=t+1
        for l in range(N):  # E[(N q - l)(N q-l-1) g_{t+1}]/N^2 >=0, q = 1 - r
            D={}; addto(D,('M',a+1,a+1),Q(1)); addto(D,('S',a,a),e*Q(t*t*(m-t-1),m*m*(t+1)))
            for j,v in levels.items():
                if a in v and exists(t+1,j): addto(D,(j,a,a),Pr(m,t,j)*Q((t+1-j)*(m-t-j),(t+1)*(m-t)))
            # E r^2 -2g+g' - (2l+1)/N (g'-g) + l(l+1)/N^2 g'
            addto(D,('M',0,a+1),Q(-2)+Q(2*l+1,N)); addto(D,('M',0,a+2),Q(1)-Q(2*l+1,N)+Q(l*(l+1),N*N)); ins.append(D)
    # affine forms: (const, {a:coef g}, {a:coef h})
    F=[]
    AV=lambda a:(Q(0),{a:Q(1)},{a:Q(-T[a],m)}); TH=lambda a:(Q(0),{a:Q(1)},{a:Q(m-T[a],m)})
    def comb(c,*terms):
        G={};H={};c=Q(c)
        for s,(x,g,hh) in terms:
            c+=s*x
            for i,v in g.items():G[i]=G.get(i,Q(0))+s*v
            for i,v in hh.items():H[i]=H.get(i,Q(0))+s*v
        return (c,G,H)
    for a,t in enumerate(T):
        if t in d:
            F.append((-d[t],{a:Q(1)},{}))
            theta=Q(t*(t-1)*(t-2)*(4*n-3*t-7),(n-1)*(n-2)*(n-3)*(n-4))
            if 2*t<n and d[t]>theta:
                assert t>=4
                Tt=Q((t-1)*(t-2)*(3*n-2*t-6),(n-2)*(n-3)*(n-4))
                F.append(comb(Tt-d[t]*Q(m,t),(Q(m,t),(Q(0),{a:Q(1)},{})),(-1,TH(a))))
        if a<L-1:
            F.append(comb(0,(1,AV(a+1)),(-1,AV(a)))); F.append(comb(0,(1,TH(a+1)),(-1,TH(a)))); F.append(comb(0,(1,TH(a+1)),(-1,AV(a))))
        F.append(AV(a))
        if m-t in T: F.append(comb(1,(-1,TH(a)),(-1,AV(T.index(m-t)))))
        if m-1-t in T and t<=m-1-t: F.append(comb(1,(-1,AV(a)),(-1,AV(T.index(m-1-t)))))
    for c,g,_ in F:
        D={'1':c}
        for i,v in g.items(): addto(D,('M',0,i+1),v)
        ins.append(D)
    for x in range(len(F)):
        for y in range(x,len(F)):
            c1,g1,h1=F[x];c2,g2,h2=F[y]; D={'1':c1*c2}
            for i,v in g1.items(): addto(D,('M',0,i+1),v*c2)
            for i,v in g2.items(): addto(D,('M',0,i+1),v*c1)
            for i,v in g1.items():
                for l,w in g2.items(): addto(D,('M',min(i,l)+1,max(i,l)+1),v*w)
            for i,v in h1.items():
                for l,w in h2.items(): addto(D,('S',min(i,l),max(i,l)),v*w/m)
            ins.append(D)
    return m,T,levels,eqs,ins
def posdef(A):
    A=[r[:] for r in A];s=len(A)
    for r in range(s):
        if A[r][r]<=0:return False
        for i in range(r+1,s):
            if A[i][r]:
                f=A[i][r]/A[r][r]
                for c in range(i,s): A[i][c]-=f*A[r][c]; A[c][i]=A[i][c]
    return True
def fl(x): 
    a,b=float.fromhex(x).as_integer_ratio(); return Q(a,b)
def run(fn):
    C=json.load(open(fn));n,k=C['n'],C['k'];h=n//2
    known={t:Q(t*(t-1),(n-1)*(n-2)) for t in range(k,h+1)}; final=None
    for st in C['steps']:
        d={int(t):Q(*v) for t,v in st['d'].items()}
        bad=[float(d[t]-known[t]) for t in d if d[t]>known[t]]
        if bad: return n,k,'FAIL: unjustified d at step %d, excess %s'%(C['steps'].index(st),bad),None
        m,T,lev,eqs,ins=constraints(n,k,d)
        y=[fl(v) for v in st['y']];la=[fl(v) for v in st['lam']]
        if len(y)!=len(eqs) or len(la)!=len(ins) or min(la)<0: return n,k,'FAIL: format',None
        Z={};const=Q(0);tg=st['target']
        if tg is not None: Z['M',0,T.index(tg)+1]=Q(1)
        for w,D in itertools.chain(zip(y,eqs),zip(la,ins)):
            if w:
                for key,v in D.items():
                    if key=='1': const+=w*v
                    else: Z[key]=Z.get(key,Q(0))-w*v
        L=len(T); blocks=[('M',list(range(L+1)))]+[('S',list(range(L)))]+[(j,v) for j,v in lev.items()]
        used=0; loss=Q(0)
        for b,idx in blocks:
            A=[[Z.get((b,min(p,q),max(p,q)),Q(0))/(1 if p==q else 2) for q in idx] for p in idx]; used+=sum(1 for p in idx for q in idx if p<=q and (b,p,q) in Z)
            w=[Q(1)]*len(idx) if b in('M','S') else [Pr(m,T[p],b) for p in idx]
            if b=='M': tr=Q(L+1)
            elif b=='S': tr=sum(Q(m-1,m)**-1*Q(m*m,t*(m-t)) for t in T)
            else: tr=Q(len(idx))
            shifted=lambda e:[[A[p][q]+(e*w[p] if p==q else 0) for q in range(len(idx))] for p in range(len(idx))]
            eps=Q(1,10**14)
            if not posdef(shifted(eps)):
                lo=eps
                while not posdef(shifted(eps)):
                    lo=eps; eps*=4
                    if eps>1: return n,k,'FAIL: not psd',None
                while eps-lo>eps/2000:
                    mid=Q(int((lo+eps)/2*2**70)+1,2**70)
                    if mid>=eps: break
                    if posdef(shifted(mid)): eps=mid
                    else: lo=mid
            loss+=eps*tr
        assert used==len(Z)
        v=-const-loss
        if tg is None: 
            if v>0: final=float(v)
            else: return n,k,'FAIL: no positive margin',None
        else: known[tg]=max(known[tg],v)
    json.dump({str(t):[int(v.numerator),int(v.denominator)] for t,v in known.items()},open(f'known_{n}.json','w'))
    if final: return n,k,'INFEASIBLE (valid)',final
    return n,k,'BOUNDS '+' '.join('%d %.9f'%(t,float(v)*(1-1e-8)) for t,v in known.items()),None
if __name__=='__main__':
    bad=0
    for f in sys.argv[1:]:
        try: r=run(f)
        except Exception as e: r=(f,'FAIL: %s %s'%(type(e).__name__,e))
        bad+=any(str(x).startswith('FAIL') for x in r); print(*r,flush=True)
    sys.exit(1 if bad or len(sys.argv)<2 else 0)
