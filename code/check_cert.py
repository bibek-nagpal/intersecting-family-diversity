# Exact rational re-verification of certificates (floating point only proposes the shift eps, which is then checked exactly).
# usage: check_cert.py file.json ...   Exit status 0 only if every file is valid.
# Order of the multipliers: 'y' follows the list eq and 'lam' the list ge, in the order in which run() builds them.
import json,sys
from fractions import Fraction as F
from collections import defaultdict
class Invalid(Exception): pass
def need(cond,msg):
    if not cond: raise Invalid(msg)
def run(fn):
    C=json.load(open(fn));n,k=C['n'],C['k'];m=n-1;h=n//2;Ls=list(range(k,h+2));L=len(Ls);z=[F(t,m) for t in Ls]
    def P(t,j):
        r=F(1)
        for x in range(j): r*=F(t-x,m-t-x)
        return r
    ok=lambda t,j:j<=min(t,m-t)
    lv={j:[i for i,t in enumerate(Ls) if ok(t,j)] for j in range(2,m//2+1)};lv={j:v for j,v in lv.items() if v}
    PP={(i,j):P(Ls[i],j) for j in lv for i in lv[j]}
    # coordinates: M (moments of densities), S, and Y_j with W_j[t,u]=sqrt(P_tj P_uj) Y_j[t,u]
    def pair(i,u,kind):  # <., .> for i<=u ; kind: 'in' containment, 'dis' disjointness, 'sq' |I g_i|^2 with u=i
        d={('M',i+1,u+1):F(1)};e=1-F(1,m);p,q,r,s=z[i],1-z[i],z[u],1-z[u]
        d['S',i,u]=e*(p*s if kind=='in' else -p*r if kind=='dis' else p*p*(1-z[i]-F(1,m))/(z[i]+F(1,m)))
        for j in lv:
            if i in lv[j] and u in lv[j]:
                a,b=PP[i,j],PP[u,j];c=a if kind=='in' else (-1)**j*a*b if kind=='dis' else (a*a/P(Ls[i]+1,j) if ok(Ls[i]+1,j) else F(0))
                d[j,lv[j].index(i),lv[j].index(u)]=c
        return d
    known={t:F(t*(t-1),(n-1)*(n-2)) for t in range(k,h+1)};final=False
    for st in C['steps']:
        d={int(a):F(*b) for a,b in st['d'].items()}
        need(all(t in known and d[t]<=known[t] for t in d),'unjustified density bound')
        eq=[];ge=[]
        eq.append((F(-1),{('M',0,0):F(1)}))
        for i in range(L):
            for u in range(i,L):
                x=pair(i,u,'in');x['M',0,i+1]=F(-1);eq.append((F(0),x))
                if Ls[i]+Ls[u]<=m: eq.append((F(0),pair(i,u,'dis')))
        for i in range(L-1):
            T=Ls[i]+1
            for c in range(T):
                x=pair(i,i,'sq');a,b=F(2*c+1,T),F(c*(c+1),T*T);x['M',0,i+2]=1-a+b;x['M',0,i+1]=a-2;ge.append((F(0),x))
        # affine forms in (1,g,h): vectors
        N=1+2*L
        def vec(c=0,g={},hh={}):
            v=[F(0)]*N;v[0]=F(c)
            for a,b in g.items(): v[1+a]+=b
            for a,b in hh.items(): v[1+L+a]+=b
            return v
        av=lambda i:vec(0,{i:F(1)},{i:-z[i]});th=lambda i:vec(0,{i:F(1)},{i:1-z[i]});one=vec(1)
        lc=lambda *t:[sum((c*v[a] for c,v in t),F(0)) for a in range(N)]
        fm=[]
        for i,t in enumerate(Ls):
            if t in d:
                fm.append(lc((1,vec(0,{i:F(1)})),(-d[t],one)))
                thr=F(t*(t-1)*(t-2)*(4*n-3*t-7),(n-1)*(n-2)*(n-3)*(n-4));TT=F((t-1)*(t-2)*(3*n-2*t-6),(n-2)*(n-3)*(n-4))
                if 2*t<n and d[t]>thr: need(t>=4,'t<4');fm.append(lc((TT,one),(1/z[i],vec(-d[t],{i:F(1)})),(-1,th(i))))
            if i<L-1: fm+=[lc((1,av(i+1)),(-1,av(i))),lc((1,th(i+1)),(-1,th(i))),lc((1,th(i+1)),(-1,av(i)))]
            fm.append(av(i))
            if m-t in Ls: fm.append(lc((1,one),(-1,th(i)),(-1,av(Ls.index(m-t)))))
            if m-1-t in Ls and t<=m-1-t: fm.append(lc((1,one),(-1,av(i)),(-1,av(Ls.index(m-1-t)))))
        for f in fm: ge.append((f[0],{('M',0,a):f[a] for a in range(1,L+1) if f[a]}))
        for a in range(len(fm)):
            for b in range(a,len(fm)):
                x=defaultdict(F);p,q=fm[a],fm[b]
                for r in range(L+1):
                    for s in range(L+1):
                        if p[r] and q[s]: x['M',min(r,s),max(r,s)]+=p[r]*q[s]
                for r in range(L):
                    for s in range(L):
                        if p[1+L+r] and q[1+L+s]: x['S',min(r,s),max(r,s)]+=p[1+L+r]*q[1+L+s]/m
                c0=x.pop(('M',0,0),F(0));ge.append((c0,x))
        y=[F(float.fromhex(v)) for v in st['y']];la=[F(float.fromhex(v)) for v in st['lam']]
        need(len(y)==len(eq) and len(la)==len(ge) and min(la)>=0,'multipliers')
        Z=defaultdict(F);const=F(0);tgt=st['target']
        if tgt is not None: Z['M',0,Ls.index(tgt)+1]+=1
        for cs,mu in((eq,y),(ge,la)):
            for (c0,x),w in zip(cs,mu):
                if w:
                    const+=w*c0
                    for a,b in x.items(): Z[a]-=w*b
        loss=F(0);import numpy as np
        for b,size in [('M',L+1),('S',L)]+[(j,len(v)) for j,v in lv.items()]:
            A=[[Z[b,min(r,s),max(r,s)]/(1 if r==s else 2) for s in range(size)] for r in range(size)]
            D2=[F(1)]*size if b in('M','S') else [PP[i,b] for i in lv[b]]
            tr=F(1+L) if b=='M' else sum((1/((1-F(1,m))*x*(1-x)) for x in z),F(0)) if b=='S' else F(size)
            fl=np.array([[float(A[r][s])/float(D2[r]*D2[s])**.5 for s in range(size)] for r in range(size)])
            eps=F(max(0,-float(np.linalg.eigvalsh(fl)[0]))*1.0001+1e-14)
            while True:
                B=[[A[r][s]+(eps*D2[r] if r==s else 0) for s in range(size)] for r in range(size)];good=True
                for r in range(size):
                    if B[r][r]<=0: good=False;break
                    for s in range(r+1,size):
                        f=B[s][r]/B[r][r]
                        for c in range(r,size): B[s][c]-=f*B[r][c]
                if good:break
                eps=eps*F(1003,1000)+F(1,10**13)
                need(eps<1,'dual matrix not positive definite')
            loss+=eps*tr
        v=-const-loss
        if tgt is None:
            need(v>0,'no positive margin');final=True
        else: known[tgt]=max(known[tgt],v)
    if not final:  # bounds only: print them rounded down, as arguments for the recursion
        print(n,k,'BOUNDS',' '.join('%d %.6f'%(t,int(known[t]*10**6)/10**6-1e-6) for t in range(k+1,h+1)),flush=True);return
    print(n,k,'certificate valid, steps',len(C['steps']),'final margin %.2e'%float(v),flush=True)
if __name__=='__main__':
    bad=0
    for f in sys.argv[1:]:
        try: run(f)
        except Exception as e: bad+=1;print(f,'FAILED',type(e).__name__,e,flush=True)
    sys.exit(1 if bad or len(sys.argv)<2 else 0)
