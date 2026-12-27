"""Section-family SDP certificates.  Usage: cert.py n k out.json
G = U(i-bar) lives on m=n-1 points, layers t=k..h+1 (h=floor(n/2)).
Unknown moments (all PSD):
  M : (1,g_t | 1,g_u) level-0 moments, M[0,0]=1, M[0,t]=g_t, M[t,u]=g_t g_u
  S : S[t,u]=sum_j h_j(t)h_j(u)
  Wj: level-j Gram matrices, j>=2
A constraint is (const, {(block,i,u):coef}) meaning const+sum coef*X[i,u] (=0 or >=0), i<=u."""
import sys,json,warnings
from fractions import Fraction as Fr
from collections import defaultdict
import numpy as np
from flint import arb,ctx
warnings.filterwarnings('ignore')
ctx.prec=200
def P(m,l,j):
    r=Fr(1)
    for x in range(j):
        if m-l-x<=0: return None
        r*=Fr(l-x,m-l-x)
    return r
def lev(m,t,j): return min(t,m-t)>=j
class B:
    def __init__(s,m,Ls,num):
        # num: 'f' float or 'a' arb
        s.m=m;s.Ls=Ls;s.L=len(Ls);s.ix={t:i for i,t in enumerate(Ls)}
        s.q=(lambda x: float(x)) if num=='f' else (lambda x: arb(x.numerator)/arb(x.denominator) if isinstance(x,Fr) else arb(x))
        s.sqrt=(lambda x: float(x)**.5) if num=='f' else (lambda x: s.q(x).sqrt())
        s.blocks={'M':s.L+1,'S':s.L};s.off={}
        for j in range(2,m//2+1):
            idx=[i for i,t in enumerate(Ls) if lev(m,t,j)]
            if idx: s.blocks[j]=len(idx);s.off[j]=idx[0]
        s.eq=[];s.ge=[]
        s.z=[Fr(t,m) for t in Ls]
    def sig(s,t,u,j):   # inclusion t->u singular value, t<=u
        num=Fr(1)
        for x in range(j): num*=Fr((t-x)*(s.m-u-x),(u-x)*(s.m-t-x))
        return s.sqrt(num)
    def ip(s,i,u,co):   # sum_j co(j) <g_i,g_u>_j as dict
        d={};lo,hi=min(i,u),max(i,u)
        c=co(0);d[('M',lo+1,hi+1)]=c
        t,t2=s.Ls[lo],s.Ls[hi];e=Fr(1,s.m)
        w=s.q(1-e)*s.sqrt(s.z[lo]*(1-s.z[lo])*s.z[hi]*(1-s.z[hi]))
        d[('S',lo,hi)]=co(1)*w
        for j in s.off:
            if lev(s.m,t,j) and lev(s.m,t2,j):
                d[(j,lo-s.off[j],hi-s.off[j])]=co(j)
        return d
    @staticmethod
    def add(d,e,c=1):
        for k,v in e.items(): d[k]=d[k]+v*c if k in d else v*c
        return d
    def g(s,i,c=1): return {('M',0,i+1):s.q(Fr(c))}
    def base(s):
        m=s.m;L=s.L;q=s.q
        s.eq.append((q(Fr(-1)),{('M',0,0):q(Fr(1))}))
        for i,t in enumerate(s.Ls):
            for u in range(i,L):
                t2=s.Ls[u]
                s.eq.append((q(Fr(0)),s.add(s.ip(i,u,lambda j:s.sig(t,t2,j)),s.g(i,-1))))
                if t+t2<=m: s.eq.append((q(Fr(0)),s.ip(i,u,lambda j:s.sig(t,m-t2,j)*(-1)**j)))
        for i in range(L-1):
            t=s.Ls[i]
            Ig=s.ip(i,i,lambda j:s.sig(t,t+1,j)*s.sig(t,t+1,j))
            for c in range(t+1):
                # (t+1)^2 Er2-(2c+1)(t+1)Er+c(c+1) g' >=0, Er=g'-g, Er2=g'-2g+|Ig|^2 ; divided by (t+1)^2
                a=Fr(2*c+1,t+1);b=Fr(c*(c+1),(t+1)**2)
                d=dict(Ig);s.add(d,s.g(i+1,1-a+b));s.add(d,s.g(i,-2+a));s.ge.append((q(Fr(0)),d))
    # linear forms per point j: (c, {i:coef of g_i}, {i:coef of h_j(i)})
    def forms(s,dl,T):
        F=[];m=s.m;z=s.z
        av=lambda i:(Fr(0),{i:Fr(1)},{i:-z[i]})
        th=lambda i:(Fr(0),{i:Fr(1)},{i:1-z[i]})
        def lin(*ts):
            c=Fr(0);g=defaultdict(Fr);h=defaultdict(Fr)
            for co,(a,b,e) in ts:
                c+=co*a
                for k,v in b.items(): g[k]+=co*v
                for k,v in e.items(): h[k]+=co*v
            return (c,dict(g),dict(h))
        one=(Fr(1),{},{});gg=lambda i:(Fr(0),{i:Fr(1)},{})
        for i,t in enumerate(s.Ls):
            if t in dl:
                F.append(lin((1,gg(i)),(-dl[t],one)))
                if t in T: F.append(lin((T[t]-dl[t]/z[i],one),(1/z[i],gg(i)),(-1,th(i))))
            if i<s.L-1: F+= [lin((1,av(i+1)),(-1,av(i))),lin((1,th(i+1)),(-1,th(i))),lin((1,th(i+1)),(-1,av(i)))]
            F.append(lin((1,av(i))))
            if m-t in s.ix: F.append(lin((1,one),(-1,th(i)),(-1,av(s.ix[m-t]))))
            if m-1-t in s.ix and t<=m-1-t: F.append(lin((1,one),(-1,av(i)),(-1,av(s.ix[m-1-t]))))
        q=s.q
        for f in F:   # average over j
            d={}
            for k,v in f[1].items(): s.add(d,s.g(k,v))
            s.ge.append((q(f[0]),d))
        for x in range(len(F)):
            for y in range(x,len(F)):
                a,b=F[x],F[y];d={}
                # (1/m) sum_j a_j b_j
                C=a[0]*b[0]
                acc=defaultdict(Fr)
                for k,v in a[1].items(): acc[('M',0,k+1)]+=v*b[0]
                for k,v in b[1].items(): acc[('M',0,k+1)]+=v*a[0]
                for k,v in a[1].items():
                    for l,w in b[1].items(): acc[('M',min(k,l)+1,max(k,l)+1)]+=v*w
                for k,v in a[2].items():
                    for l,w in b[2].items(): acc[('S',min(k,l),max(k,l))]+=v*w/m
                s.ge.append((q(C),{k:q(v) for k,v in acc.items()}))
def exact(n,t):
    thr=Fr(t*(t-1)*(t-2)*(4*n-3*t-7),(n-1)*(n-2)*(n-3)*(n-4))
    T=Fr((t-1)*(t-2)*(3*n-2*t-6),(n-2)*(n-3)*(n-4))
    return thr,T
def build(n,k,dl,num):
    m=n-1;s=B(m,list(range(k,n//2+2)),num);s.base()
    T={}
    for t in dl:
        thr,TT=exact(n,t)
        if 2*t<n and dl[t]>thr: T[t]=TT
    s.forms(dl,T);return s
def solve(s,tgt,farkas):
    import cvxpy as cp
    X={b:cp.Variable((N,N),PSD=True) for b,N in s.blocks.items()}
    off={};tot=0
    for b,N in s.blocks.items(): off[b]=tot;tot+=N*N
    import scipy.sparse as sp
    x=cp.hstack([cp.vec(X[b],order='C') for b in s.blocks])
    def mat(cs):
        r,c,v,k=[],[],[],[]
        for i,(c0,d) in enumerate(cs):
            k.append(c0)
            for (b,p,u),w in d.items(): r.append(i);c.append(off[b]+p*s.blocks[b]+u);v.append(w)
        return sp.csr_matrix((v,(r,c)),shape=(len(cs),tot)),np.array(k)
    E,e0=mat(s.eq);G,g0=mat(s.ge)
    nu=cp.Variable()
    c1=E@x+e0==0
    if farkas: c2=G@x+g0+nu>=0;obj=nu
    else: c2=G@x+g0>=0;obj=X['M'][0,s.ix[tgt]+1]
    pr=cp.Problem(cp.Minimize(obj),[c1,c2])
    best=None
    for o in (dict(direct_solve_method='qdldl'),dict(static_regularization_constant=1e-7,direct_solve_method='qdldl'),dict(static_regularization_constant=1e-6)):
        try: pr.solve(solver=cp.CLARABEL,**o)
        except cp.error.SolverError: continue
        if pr.value is not None and np.isfinite(pr.value) and c1.dual_value is not None: return pr.status,pr.value,-c1.dual_value,c2.dual_value
        if pr.status.startswith('infeas'): return pr.status,None,None,None
    return 'fail',None,None,None
def verify(s,tgt,farkas,y,lam):
    """rigorous (ball arithmetic). returns certified lower bound v: obj>=v (obj=g_tgt), or for farkas: 0>=v (v>0 = contradiction)"""
    Z={b:[[arb(0)]*N for _ in range(N)] for b,N in s.blocks.items()};const=arb(0)
    if not farkas: Z['M'][0][s.ix[tgt]+1]+=arb(1)
    for cs,mu in ((s.eq,y),(s.ge,lam)):
        for (c0,d),w in zip(cs,mu):
            w=float(w)
            if cs is s.ge and w<=0: continue
            if w==0: continue
            w=arb(w);const+=w*c0          # obj = sum w*(c0+<A,x>) + <Z,x> - sum w*c0 ;  first sum >=0
            for (b,p,u),v in d.items(): Z[b][p][u]-=w*v
    # objective(x) >= <Z,x> - const ... with <Z,x>=sum_{p<=u}Z[p][u]x[p][u]
    e=Fr(1,s.m);loss=arb(0)
    for b,N in s.blocks.items():
        A=[[None]*N for _ in range(N)]
        for p in range(N):
            for u in range(p,N): A[p][u]=A[u][p]=Z[b][p][u] if p==u else Z[b][p][u]/2
        if b=='M': tr=arb(1+s.L)
        elif b=='S': tr=sum((s.q(1/((1-e)*z*(1-z))) for z in s.z),arb(0))
        else: tr=arb(N)
        ev=min(0,float(np.linalg.eigvalsh(np.array([[float(v.mid()) for v in r] for r in A]))[0]))
        eps=-ev*1.01+1e-12
        while not pd(A,eps): eps*=2
        loss+=arb(eps)*tr
    return float((-const-loss).lower()),float(loss.upper())
def pd(A,eps):
    N=len(A);A=[[A[i][j]+(arb(eps) if i==j else 0) for j in range(N)] for i in range(N)]
    for i in range(N):
        if not (A[i][i]>0): return False
        for r in range(i+1,N):
            f=A[r][i]/A[i][i]
            for c in range(i,N): A[r][c]=A[r][c]-f*A[i][c]
    return True
def run(n,k,out):
    h=n//2;dl={t:Fr(t*(t-1),(n-1)*(n-2)) for t in range(k,h+1)};steps=[]
    for rnd in range(int(sys.argv[4]) if len(sys.argv)>4 else 4):
        for t in [None]+list(range(k+1,h+1)):
            sf=build(n,k,dl,'f');farkas=t is None
            st,v,y,lam=solve(sf,t,farkas)
            if st.startswith('infeas') or (farkas is False and v is None):
                print(n,k,rnd,t,st,flush=True);
                continue
            if y is None or (farkas and v<1e-7): continue
            c,loss=verify(build(n,k,dl,'a'),t,farkas,y,lam)
            print(n,k,rnd,t,st,'num %.7f cert %.7f loss %.1e'%(v,c,loss),flush=True)
            rec=dict(target=t,d={str(a):[b.numerator,b.denominator] for a,b in dl.items()},y=[float(a).hex() for a in y],lam=[float(max(a,0)).hex() for a in lam],bound=c)
            if farkas:
                if c>0:
                    steps.append(rec);json.dump(dict(n=n,k=k,steps=steps),open(out,'w'));print(n,k,'CERTIFIED',flush=True);return True
            elif c>float(dl[t])+1e-6:
                nd=Fr(int(c*10**9)-1,10**9);steps.append(rec);dl[t]=nd;json.dump(dict(n=n,k=k,steps=steps,d={str(a):[b.numerator,b.denominator] for a,b in dl.items()}),open(out,'w'))
    return False
if __name__=="__main__":
    n,k=int(sys.argv[1]),int(sys.argv[2]);print(n,k,run(n,k,sys.argv[3]))
