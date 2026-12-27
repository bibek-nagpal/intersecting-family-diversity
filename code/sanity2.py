# recursion inequalities evaluated on explicit families determined by their trace on a core (exact densities)
import sys;sys.argv=['x','60','15','2','0']
src=open('indep.py').read().split("K=8 if n>150")[0];exec(src)
src2=open('indep.py').read();i=src2.index('LV={t');j=src2.index('def gl');
import itertools,random
from math import comb
cores={'ten triples':(6,[(0,1,2),(0,1,3),(0,2,4),(0,3,5),(0,4,5),(1,2,5),(1,3,4),(1,4,5),(2,3,4),(2,3,5)]),
'Fano':(7,[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)]),'2 of 3':(3,[(0,1),(0,2),(1,2)]),'3 of 5':(5,list(itertools.combinations(range(5),3))),
'Hilton-Milner type':(5,[(0,1),(0,2),(0,3),(0,4),(1,2,3,4)]),'4 of 7':(7,list(itertools.combinations(range(7),4))),
'weighted':(6,[(0,1),(0,2,3),(0,2,4),(0,3,4),(0,2,5),(0,3,5),(0,4,5),(1,2,3,4,5)][:0]+[(0,1,2),(0,1,3),(0,2,3),(1,2,3),(0,1,4)])}
bad=0;cnt=0;tight=9
for N,k0 in((24,5),(41,10),(60,15),(61,15),(100,25)):
  n,k,h=N,k0,N//2;exec(src2[i:j])
  for name,(c,core) in cores.items():
    mem=[S for r in range(c+1) for S in itertools.combinations(range(c),r) if any(set(x)<=set(S) for x in core)]
    ms=[set(S) for S in mem]
    if any(not(a&b) for a in ms for b in ms): continue
    cb=lambda a,b:comb(a,b) if 0<=b<=a else 0
    def dens(t): return Fr(sum(cb(n-c,t-len(S)) for S in ms),comb(n,t))
    def av(t,i): # density on sets avoiding i
        if i<c: return Fr(sum(cb(n-c,t-len(S)) for S in ms if i not in S),comb(n-1,t))
        return Fr(sum(cb(n-c-1,t-len(S)) for S in ms),comb(n-1,t))
    pts=list(range(c+1));mult=[1]*c+[n-c]
    for t in range(k,h):
        b,b1=dens(t),dens(t+1);p=Fr(t,n);H=max((b-av(t,i))/p for i in pts)
        L=Layer(n,t);lb=L.nxt(float(b)*(1-1e-13),lambda x:float(H)*(1+1e-13),40);cnt+=1
        if lb>float(b1)*(1+1e-12): bad+=1;print('STEP VIOLATION',n,name,t,lb,float(b1))
        tight=min(tight,float(b1)-lb)
        a=dens(k);ax=[av(k,i) for i in pts];hh=[(b-av(t,i))/p for i in pts]
        Ht=float((1-Fr(1,n))*sum(m*(a-x)*y for m,x,y in zip(mult,ax,hh))/a)
        for _ in range(60):
            R=t/(n-t);x=(random.uniform(-1,2.5)/R/R,random.uniform(-3,10),random.uniform(-1,1.2))
            v=fval(k,t,x,float(a),float(b))[0];r=rig(k,t,x)
            if r and v>-8:
                cnt+=1
                if v>Ht+1e-9: bad+=1;print('CROSS VIOLATION',n,name,t,x,v,Ht)
print('checks',cnt,'violations',bad,'smallest step slack %.2e'%tight)
