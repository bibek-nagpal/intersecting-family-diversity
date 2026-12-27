# Second implementation of the recursion (Python, 120-bit ball arithmetic, own parameter search). usage: indep.py n k grid allbases
import sys,time
from fractions import Fraction as Fr
from math import floor,sqrt
from flint import arb,ctx
from scipy.optimize import minimize
ctx.prec=120
n,k,gr,allb=map(int,sys.argv[1:5]);h=n//2
q=lambda x:arb(x.numerator)/arb(x.denominator) if isinstance(x,Fr) else arb(x)
lo=lambda x:float(x.lower())-abs(float(x.lower()))*1e-15
def Pl(m,l,j):
    r=Fr(1)
    for x in range(j): r*=Fr(l-x,m-l-x)
    return r
class Layer:
    def __init__(s,m,t):
        s.m,s.t=m,t;P1,P2,P3=(Pl(m,t,j) for j in(1,2,3));mu=lambda j:j*(m-j+1)
        A=(P2+P3)/(mu(3)-mu(2));B=A*mu(2)+P2;C=P1-(A*mu(1)-B);p=Fr(t,m);e=Fr(1,m);p1=p+e
        s.M=A*(t+1)*(m-t);s.B=B;s.c=C*(1-e)*p*(1-p);s.k=s.c*p1*(1-p1)/((1-e)*p*p);s.g=s.c*m*p1*p1/(p*p)-s.k;s.p=p
        assert s.c>0 and s.k<s.M and s.g>0
        s.f=[float(x) for x in(s.M,s.B,s.c,s.k,s.g)]
    def blocked(s,b0,b1,tau,Hmax):
        "True if no family with density in [b0,b1] at layer t can have density <tau at layer t+1 (largest h_i<=Hmax)"
        m,t=s.m,s.t;y=arb(tau)-arb(b0);S=y*m;H=arb(max(Hmax,0.))
        j=floor(float(S.mid())/float(H.mid())) if Hmax>0 else 0
        psi=(j*H*H+(S-j*H)**2) if Hmax>0 else arb(0)
        mu=(t+1)*y/arb(tau);c=floor(float(mu.mid()));assert 2*c+1<=t+1
        rho=arb(tau)*((2*c+1)*mu-c*(c+1))/(t+1)**2
        B=q(s.B)
        assert B+2*(1-B)*arb(b0)>0 and B+2*(1-B)*arb(b1)>0
        lhs=B*arb(b0)+(1-B)*arb(b0)**2
        return bool(q(s.M)*y-q(s.M-s.k)*rho+q(s.c)*psi+q(s.g)*y*y<lhs)
    def nxt(s,b0,Hf,K):
        M,B,c,k_,g=s.f;t=s.t;lhs=B*b0+(1-B)*b0*b0;H=max(Hf(b0),0)
        def F(x):
            y=x/s.m;bb=b0+y;mu=(t+1)*y/bb;cc=floor(mu);rho=bb*((2*cc+1)*mu-cc*(cc+1))/(t+1)**2
            j=floor(x/H) if H>0 else 0
            return M*y-(M-k_)*rho+(c*(j*H*H+(x-j*H)**2) if H>0 else 0)+g*y*y-lhs
        a,b=0,min(20,(1-b0)*s.m)
        for _ in range(32):
            x=(a+b)/2
            if F(x)<0:a=x
            else:b=x
        dl=1e-8
        while dl<1:
            tau=b0+a/s.m*(1-dl)
            if tau<=b0:break
            cut=[b0+(tau-b0)*(i/K)**3 for i in range(K+1)];cut[-1]=tau
            if all(s.blocked(cut[i],cut[i+1],tau,Hf(cut[i+1])) for i in range(K)):return tau
            dl*=3 if dl<1e-4 else 1.7
        return b0
K=8 if n>150 else 20
D={k:lo(q(Fr(k*(k-1),(n-1)*(n-2))))}
for t in range(k,h):
    X=lambda a,b:Fr(1) # exact counts as fractions of binomials
    L=Layer(n-1,t);den=Fr((n-1)*(n-2)*(n-3)*(n-4))
    thr=Fr(t*(t-1)*(t-2)*(4*n-3*t-7))/den;T=Fr((t-1)*(t-2)*(3*n-2*t-6),(n-2)*(n-3)*(n-4))
    if not arb(D[t])>q(thr):T=Fr(1)
    d=D[t];Tq=q(T);p=q(L.p)
    Hf=lambda x:float(((Tq-x+(arb(x)-d)/p)/(1-p)).upper())*(1+1e-15)
    D[t+1]=max(L.nxt(d,Hf,K),lo(q(Fr((t+1)*t,(n-1)*(n-2)))))
top=[None]*(h+1);E={};alive={}
for t in range(k,h+1):
    E[t]=[D[t]+(t/n-D[t])*i/gr for i in range(gr)]+[t/n*(1+1e-15)];alive[t]=[True]*gr
W={t:Layer(n,t) for t in range(k,h+1)}
LV={t:[Pl(n,t,j) for j in range(0,min(t,26)+1)] for t in range(k,h+1)};LF={t:[float(x) for x in LV[t]] for t in LV}
def fval(b,t,x,a,bt):
    ta,th,tp=x;p,r=LF[b],LF[t];J=range(2,len(p));e=0
    if 1+th*p[1]<=1e-6 or 1+tp*r[1]<=1e-6:return -9,0
    for j in J:
        s=(-1)**j;u,v=1-th*s*p[j],1-tp*s*r[j]
        if u<=1e-6 or v<=1e-6:return -9,0
        e=max(e,p[j]/r[j]*(1-ta*s*r[j])**2/(u*v))
    e=sqrt(e);co=(1-t/n)*(1+ta*r[1]-e*sqrt((1+th*p[1])*(1+tp*r[1])*r[1]/p[1]))
    if co<=1e-6:return -9,0
    w=bt*(1-bt)+tp*bt*bt;u=(1-a)/a+th
    if w<=0 or u<=0:return -9,0
    return (1+(ta-1)*bt-e*sqrt(u*w))/co,e
def rig(b,t,x):
    ta,th,tp=(arb(float(v)) for v in x);p,r=LV[b],LV[t];e=arb(0)
    for j in range(2,len(p)):
        s=(-1)**j;pj,rj=q(p[j]),q(r[j]);u,v=1-th*s*pj,1-tp*s*rj
        if not(u>0 and v>0):return None
        z=(q(p[j]/r[j])*(1-ta*s*rj)**2/(u*v)).upper();e=max(e,z)
    J=len(p)-1;pj,rj=q(p[J]),q(r[J]);u,v=1-abs(th)*pj,1-abs(tp)*rj  # higher levels: monotone
    if not(u>0 and v>0):return None
    e=max(e,(q(p[J]/r[J])*(1+abs(ta)*rj)**2/(u*v)).upper()).sqrt()
    co=(1-q(Fr(t,n)))*(1+ta*q(r[1])-e*((1+th*q(p[1]))*(1+tp*q(r[1]))*q(r[1]/p[1])).sqrt())
    return (ta,th,tp,e,co) if co>0 else None
def gl(Q,a,b0,b1):
    ta,th,tp,e,co=Q;C=(e*((1-arb(a))/a+th).sqrt()).upper()
    f=lambda y:1+(ta-1)*y-C*(y*(1-y)+tp*y*y).sqrt()
    if not(1-(1-tp)*arb(b1)>=0):return -9e9
    # convex in y: split [b0,b1], use tangents at midpoints
    x,z=b0,b1
    df=lambda y:(ta-1)-C*(1-2*(1-tp)*y)/(2*(y*(1-y)+tp*y*y).sqrt())
    for _ in range(14):
        m=(x+z)/2
        if float(df(arb(m)).mid())<0:x=m
        else:z=m
    y=arb((x+z)/2);dy=df(y);v=f(y);w=min(0.,lo(dy*(arb(b0)-y)),lo(dy*(arb(b1)-y)))
    return lo((v+w)/co)
PF={}
if len(sys.argv)>5:
    for l in open(sys.argv[5]):
        if l.startswith('P '):
            _,b_,t_,*x=l.split();PF.setdefault((int(b_),int(t_)),[]).append(tuple(map(float,x)))
def params(b):
    if PF:
        Q={}
        for t in range(b,h+1):
            Q[t]=[(x,r) for x in PF.get((b,t),[]) for r in [rig(b,t,x)] if r]
        return Q
    Q={t:[] for t in range(b,h+1)}
    for fr in(.15,.3,.45,.7):
        a=D[b]+fr*(b/n-D[b]);pr=None
        for t in range(b,h+1):
            bt=a+(h/n-a)*(t-b)/max(1,h-b);R=t/(n-t);best=None
            for x0 in ([pr] if pr is not None else [])+([(1/R/R,8*min(1,1/(9*LF[b][2])),.3),(0,0,0)] if (pr is None or (t-b)%6==0) else []):
                o=minimize(lambda x:-fval(b,t,x,a,bt)[0],x0,method='Nelder-Mead',options=dict(maxiter=160 if t>b else 400,initial_simplex=[x0]+[tuple(x0[i]+(d if i==c else 0) for i in range(3)) for c,d in((0,.15),(1,.8),(2,.15))]))
                if best is None or o.fun<best.fun:best=o
            if best.fun<8:
                pr=tuple(best.x);r=rig(b,t,pr)
                if r:Q[t].append((pr,r))
    return Q
t0=time.time()
for b in (range(h,k-1,-1) if allb else [k]):
    Q=params(b);mx={t:max([E[t][i+1] for i in range(gr) if alive[t][i]],default=-1) for t in range(b,h+1)}
    def G(t,a,y):
        b1=max(y,mx[t]);best=None
        for x,r in Q[t]:
            v=min(fval(b,t,x,a,y+(b1-y)*c/4)[0] for c in range(5))
            if best is None or v>best[0]:best=(v,r)
        return gl(best[1],a,y,b1) if best and best[0]>-8 else -9e9
    for i in range(gr):
        a,a1=E[b][i],E[b][i+1];y=a;dead=False;lam=1-arb(D[b])/a1
        for t in range(b,h):
            d=D[t];z=q(Fr(t,n));n1=max(W[t].nxt(y,lambda x:float(((arb(x)-d)/z).upper())*(1+1e-15),K if n>150 else 12),D[t+1])
            g0,g1=G(t,a,y),G(t+1,a,n1)
            if min(g0,g1)>-1e8:
                num=z*g0+(1-q(Fr(t+1,n)))*g1
                if num>0:n1=max(n1,lo(y+num/((1-q(Fr(1,n)))*lam*n)))
            j=next((c for c in range(gr) if alive[t+1][c] and E[t+1][c+1]>=n1),None)
            if j is None:dead=True;break
            y=max(n1,E[t+1][j])
        if not dead and n%2:
            d=D[h];z=q(Fr(h,n));n1=W[h].nxt(y,lambda x:float(((arb(x)-d)/z).upper())*(1+1e-15),K)
            dead=bool(arb(y)+arb(n1)>1)
        if dead:alive[b][i]=False
print(n,k,'PROVED' if not any(alive[k]) else 'OPEN %d'%sum(alive[k]),'dh %.4f'%D[h],round(time.time()-t0,1),'s')
