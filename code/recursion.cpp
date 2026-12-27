// Rigorous layer recursion.  usage: recursion n k cells mode [t d_t ...]   (mode 1: base layer k only; mode 0: all base layers)
// Every quantity that enters a decision is an interval with outward rounding (nextafter).  Parameters found by
// floating-point search are treated as arbitrary constants; only the inequalities evaluated in intervals matter.
// Exit status: 0 proved, 1 open, 2 or 3 a numerical requirement failed.
#include <bits/stdc++.h>
using namespace std; typedef double D;
static inline D dn(D x){return nextafter(x,-INFINITY);} static inline D up(D x){return nextafter(x,INFINITY);}
struct I{D l,h;I(D a=0):l(a),h(a){}I(D a,D b):l(a),h(b){}};
I operator+(I a,I b){return{dn(a.l+b.l),up(a.h+b.h)};} I operator-(I a,I b){return{dn(a.l-b.h),up(a.h-b.l)};} I operator-(I a){return{-a.h,-a.l};}
I operator*(I a,I b){D p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h;return{dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))};}
I operator/(I a,I b){if(b.l<=0&&b.h>=0){fprintf(stderr,"div0\n");exit(2);}D p=a.l/b.l,q=a.l/b.h,r=a.h/b.l,s=a.h/b.h;return{dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))};}
I isqrt(I a){if(a.l<0){if(a.h<0){fprintf(stderr,"sqrt\n");exit(2);}a.l=0;}return{max(0.,dn(sqrt(a.l))),up(sqrt(a.h))};}
I sq(I a){I r=a*a;if(a.l<=0&&a.h>=0)r.l=0;else r.l=max(r.l,0.);return r;}
I frac(D a,D b){return I(a)/I(b);} // a,b exact integers < 2^53
#define NEED(x) do{if(!(x)){fprintf(stderr,"n=%d requirement failed: %s line %d\n",n,#x,__LINE__);exit(3);}}while(0)
int n,s,h;
struct StepC{I A,B,C,M,c1,kap,p,e,negc;int m,t;};
StepC mkc(int m,int t){StepC c;c.m=m;c.t=t;I P1=frac(t,m-t),P2=P1*frac(t-1,m-t-1),P3=P2*frac(t-2,m-t-2);
 c.A=(P2+P3)/I(m-4);c.B=c.A*I(2.*(m-1))+P2;c.C=P1+c.B-c.A*I(m);c.p=frac(t,m);c.e=frac(1,m);I pp=frac(t+1,m),one(1);
 c.M=c.A*I(t+1.)*I(m-t);c.c1=c.C*(one-c.e)*c.p*(one-c.p);c.kap=c.c1*pp*(one-pp)/((one-c.e)*c.p*c.p);
 // coefficient of (eta s)^2 besides rho: c1*m*pp^2/p^2 - kap
 c.negc=c.c1*I(m)*pp*pp/(c.p*c.p)-c.kap;
 NEED(c.C.l>0);NEED(c.kap.l>=0);NEED(c.kap.h<c.M.l);NEED(c.negc.l>0);NEED(c.B.l>0);NEED(t>=3&&2*t<=m);return c;}
// upper bound for psi(s,H) for all s<=S,H<=HH  (psi nondecreasing in both)
D psiU(D S,D H){if(S<=0||H<=0)return 0;D j=floor(S/H);D best=INFINITY; // psi=min over integers j>=0 of jH^2+(S-jH)^2
 for(D k=max(0.,j-1);k<=j+1;k++){I r=I(k)*sq(I(H))+sq(I(S)-I(k)*I(H));best=min(best,r.h);}return best;}
// verify: no beta in [b0,tau), beta'<tau is possible.  Hfun gives upper bound on H for beta<=x
template<class F> bool ver(const StepC&c,D b0,D tau,F Hfun,int K){
 for(int i=0;i<K;i++){auto cut=[&](int j){D f=1.0*j/K;return j==0?b0:j==K?tau:b0+(tau-b0)*f*f*f;};D x0=cut(i),x1=cut(i+1);
  I X0(x0),X1(x1),one(1);I L0=c.B*X0+(one-c.B)*X0*X0,L1=c.B*X1+(one-c.B)*X1*X1;D lhs=min(L0.l,L1.l);
  // lhs(x)=Bx+(1-B)x^2 is increasing on the cell when its (linear) derivative is positive at both ends
  if((c.B+I(2)*(one-c.B)*X0).l<=0||(c.B+I(2)*(one-c.B)*X1).l<=0)return false;lhs=L0.l;
  D S=((I(tau)-X0)*I(c.m)).h;D H=max(0.,Hfun(x1));I y=I(S)/I(c.m);y.l=max(0.,y.l); // eta*S
  // rho>= tau*phi(mu)/(t+1)^2, mu=(t+1)y/tau, phi= convex interpolation of squares at integers
  I T1(c.t+1.);I mu=T1*y/I(tau);D cc=floor(mu.h);if(2*cc+1>c.t+1)return false; // monotonicity of y-rho(y)
  I phi=I(2*cc+1)*mu-I(cc*(cc+1));I rho=I(tau)*phi/(T1*T1); // supporting line of phi: valid lower bound for any integer cc
  I r=c.M*y-(c.M-c.kap)*rho+c.c1*I(0,psiU(S,H))+c.negc*sq(y);
  if(!(r.h<lhs))return false;}
 return true;}
D sf(const StepC&c,D b,D H,D cap){ // floating solve for proposal
 D M=c.M.l,c1=c.c1.l,k=c.kap.l,g=c.negc.l,B=c.B.l,lhs=B*b+(1-B)*b*b,e=1./c.m;int t=c.t;
 auto f=[&](D x){D y=e*x,bb=b+y,mu=(t+1)*y/bb,cc=floor(mu),rho=bb*((2*cc+1)*mu-cc*(cc+1))/((t+1.)*(t+1.));D j=H>0?floor(x/H):0,ps=H>0?j*H*H+(x-j*H)*(x-j*H):0;return M*y-(M-k)*rho+c1*ps+g*y*y-lhs;};
 D lo=0,hi=min(20.,(cap-b)*c.m*1.0+1e-3);if(hi<=0)return 0;if(f(hi)<0)return hi;for(int i=0;i<30;i++){D q=(lo+hi)/2;(f(q)<0?lo:hi)=q;}return lo;}
template<class F> D step(const StepC&c,D b0,F Hfun,D cap,int K){
 D x=sf(c,b0,max(0.,Hfun(b0)),cap);D g=x/c.m;D del=1e-9;
 for(int i=0;i<45;i++){D tau=b0+g*(1-del)-1e-13;if(tau<=b0)return b0;if(ver(c,b0,tau,Hfun,K))return tau;del=del<1e-5?1e-5:del*(n<200?1.35:1.9);}
 return b0;}
vector<vector<D>> P;vector<vector<I>> PI_;
struct Q{D e;I co;D tau,th,tp;D cof;};
Q build(int b,int t,D tau,D th,D tp){Q q;q.e=0;q.cof=-1;q.tau=tau;q.th=th;q.tp=tp;D z=1.0*t/n;const D*pb=P[b].data(),*pt=P[t].data();
 D w1=1+th*pb[1],v1=1+tp*pt[1];if(w1<=1e-6||v1<=1e-6)return q;D e2=0;
 for(int i=2;i<=min(b,31);i++){D sg=(i&1)?-1:1,sw=(1-th*sg*pb[i]),vw=(1-tp*sg*pt[i]);if(sw<=1e-6||vw<=1e-6)return q;D r=(1-tau*sg*pt[i]);e2=max(e2,pb[i]/pt[i]*r*r/(sw*vw));}
 q.e=sqrt(e2);q.cof=(1-z)*(1+tau*pt[1]-q.e*sqrt(w1*v1/(pb[1]/pt[1])));return q;}
D val(const Q&x,D a,D bl,D bh){if(x.cof<=1e-9)return -1e9;D B=x.tau-1,C=x.e*sqrt((1-a+x.th*a)/a);D k=1-x.tp;
 auto F=[&](D y){return 1+B*y-C*sqrt(max(0.,y-k*y*y));};if(bh-bl<1e-9)return F(bl)/x.cof;
 D l=bl,u=bh;for(int i=0;i<14;i++){D y=(l+u)/2,g=B-C*(1-2*k*y)/(2*sqrt(max(1e-300,y-k*y*y)));(g<0?l:u)=y;}return min(F(l),F(u))/x.cof;}
Q opt(int b,int t,D a,D bt,Q st){D R=1.0*t/(n-t);D x[3]={st.tau,st.th,st.tp},dx[3]={.2/R/R,2,.3};Q bq=build(b,t,x[0],x[1],x[2]);D best=val(bq,a,bt,bt);
 for(int it=0;it<60;it++){bool im=false;for(int c=0;c<3;c++)for(int sg=-1;sg<=1;sg+=2){D y[3]={x[0],x[1],x[2]};y[c]+=sg*dx[c];Q q=build(b,t,y[0],y[1],y[2]);D v=val(q,a,bt,bt);if(v>best+1e-9){best=v;bq=q;x[c]=y[c];im=true;break;}}
  if(!im){for(D&u:dx)u*=.5;if(dx[1]<.02)break;}else for(D&u:dx)u*=1.1;}return bq;}
// rigorous version of build: e rounded up over ALL levels 2..b, co interval; returns false if invalid
bool rig(int b,int t,Q&q){I one(1),ta(q.tau),th(q.th),tp(q.tp);const I*pb=PI_[b].data(),*pt=PI_[t].data();int top=min(b,31);D e2=0;
 for(int i=2;i<=top;i++){I sg((i&1)?-1.:1.);I sw=one-th*sg*pb[i],vw=one-tp*sg*pt[i];if(sw.l<=0||vw.l<=0)return false;I r=one-ta*sg*pt[i];I v=pb[i]/pt[i]*sq(r)/(sw*vw);e2=max(e2,v.h);}
 if(b>31){ // tail: P and sigma decrease in the level (2l<=n)
  I sw=one-I(fabs(q.th))*pb[31],vw=one-I(fabs(q.tp))*pt[31];if(sw.l<=0||vw.l<=0)return false;I r=one+I(fabs(q.tau))*pt[31];I v=pb[31]/pt[31]*sq(r)/(sw*vw);e2=max(e2,v.h);}
 // target weights on levels > b must be nonnegative
 {int i=min(top,b);if((one-I(fabs(q.tp))*pt[i]).l<0)return false;}
 q.e=isqrt(I(e2)).h;I w1=one+th*pb[1],v1=one+tp*pt[1];if(w1.l<=0||v1.l<=0)return false;
 q.co=(one-frac(t,n))*(one+ta*pt[1]-I(q.e)*isqrt(w1*v1/(pb[1]/pt[1])));return q.co.l>0;}
// rigorous lower bound of H_t for density a>=a0 at base and b_t in [bl,bh]
D rval(const Q&x,D a0,D bl,D bh){I one(1),B=I(x.tau)-one,ka=one-I(x.tp);I a(a0);I C=I(x.e)*isqrt((one-a)/a+I(x.th));
 D Bf=x.tau-1,Cf=C.h,k=1-x.tp;D l=bl,u=bh;for(int i=0;i<14;i++){D y=(l+u)/2,g=Bf-Cf*(1-2*k*y)/(2*sqrt(max(1e-300,y-k*y*y)));(g<0?l:u)=y;}
 D ys=(l+u)/2;I y(ys);I r=y-ka*y*y;if(r.l<=0)return -1e9;if((one-ka*I(bh)).l<0)return -1e9; // quadratic y(1-ka y)>=0 on [bl,bh]
I rt=isqrt(r);C.l=C.h; // larger C is conservative
 I F=one+B*y-C*rt,dF=B-C*(one-I(2)*ka*y)/(I(2)*rt);
 I w1=dF*(I(bl)-y),w2=dF*(I(bh)-y);D m=(F+I(min(0.,min(w1.l,w2.l)))).l;
 // y-ka*y^2 is >=0 on [bl,bh] (checked) and its square root is concave there for either sign of ka, so F is convex and the tangent bounds it below
 return (I(m)/x.co).l;}
int main(int c,char**v){n=atoi(v[1]);s=atoi(v[2]);int gr=atoi(v[3]);int mode=atoi(v[4]);h=n/2;map<int,D> giv;for(int i=5;i+1<c;i+=2)giv[atoi(v[i])]=atof(v[i+1]);NEED(s>=4&&n>=4*s);
 I one(1);vector<D>d(h+2);d[s]=(frac((D)s*(s-1),(n-1.)*(n-2))).l;
 for(int t=s;t<h;t++){int m=n-1;D N=n;
  I thr=frac((D)t*(t-1),(N-1)*(N-2))*frac((D)(t-2)*(4*N-3*t-7),(N-3)*(N-4)),T=frac((D)(t-1)*(t-2),(N-2)*(N-3))*frac(3*N-2*t-6,N-4);
  D Lt=frac((D)(t+1)*t,(N-1)*(N-2)).l;
  if(!(d[t]>thr.h)){T=one;}
  StepC cc=mkc(m,t);I p=cc.p;D dt=d[t];
  auto Hf=[&](D x)->D{return ((T-I(dt)+(I(x)-I(dt))*(one/p-one))/(one-p)).h;};
  d[t+1]=max(step(cc,dt,Hf,(t+1.)/n,n<200?80:12),Lt);if(giv.count(t+1))d[t+1]=max(d[t+1],giv[t+1]);}
 P.assign(h+2,{});PI_.assign(h+2,{});for(int l=s;l<=h;l++){int K=min(l,31);P[l].assign(33,0);PI_[l].assign(33,I(0));P[l][0]=1;PI_[l][0]=one;for(int i=1;i<=K;i++){PI_[l][i]=PI_[l][i-1]*frac(l-i+1,n-l-i+1);P[l][i]=PI_[l][i].l;}}
 vector<vector<char>> S(h+1);vector<vector<D>> E(h+1);
 for(int t=s;t<=h;t++){D top=frac(t,n).h;E[t].resize(gr+1);for(int i=0;i<=gr;i++)E[t][i]=d[t]+(top-d[t])*i/gr;E[t][gr]=top;S[t].assign(gr,1);if(d[t]>top){printf("%d %d CONTRADICTION_D\n",n,s);return 0;}}
 vector<StepC> sc(h+1);for(int t=s;t<=h;t++)sc[t]=mkc(n,t);
 D fr[5]={.12,.25,.4,.55,.8};int KK=n<200?80:6;
 for(int b=mode?s:h;b>=s;b--){
  vector<vector<Q>> q(h+1);
  for(int k=0;k<5;k++){D a=d[b]+fr[k]*(1.0*b/n-d[b]);Q pr;pr.cof=-1;
   for(int t=b;t<=h;t++){D R=1.0*t/(n-t);D bt=t==b?a:a+(1.0*h/n-a)*(t-b)/max(1,h-b);Q z;
    if(pr.cof>0&&n>400)z=opt(b,t,a,bt,pr);else{z=opt(b,t,a,bt,Q{0,I(0),1/R/R,8,.3,0});if(pr.cof>0){Q y=opt(b,t,a,bt,pr);if(val(y,a,bt,bt)>val(z,a,bt,bt))z=y;}{Q y=opt(b,t,a,bt,Q{0,I(0),0,0,0,0});if(val(y,a,bt,bt)>val(z,a,bt,bt))z=y;}}
    if(z.cof>0){pr=z;z=build(b,t,z.tau,z.th,z.tp);if(z.cof>0&&rig(b,t,z))q[t].push_back(z);}}}
  vector<D> mx(h+1);for(int t=b;t<=h;t++){int i=gr-1;while(i>=0&&!S[t][i])i--;mx[t]=i<0?-1:E[t][i+1];}
  auto G=[&](int t,D a,D bl)->D{D r=-1e9;D bh=max(bl,mx[t]);const Q*bq=0;D bv=-1e9;for(auto&x:q[t]){D y=val(x,a,bl,bh);if(y>bv){bv=y;bq=&x;}}if(bq)r=rval(*bq,a,bl,bh);return r;};
  for(int i=0;i<gr;i++){if(!S[b][i])continue;D a0=E[b][i],a1=E[b][i+1],bb=a0;bool dead=false;I lam=one-I(d[b])/I(a1);D g0=-1e9;bool have=false;
   for(int t=b;t<h&&!dead;t++){I z=frac(t,n);D dt=d[t];
    auto Hf=[&](D x)->D{return ((I(x)-I(dt))/z).h;};
    D b1=step(sc[t],bb,Hf,(t+1.)/n,KK);
    if(!have)g0=G(t,a0,bb);D b1s=max(b1,d[t+1]);D g1=G(t+1,a0,b1s);
    if(lam.h>0&&g0>-1e8&&g1>-1e8){I num=z*I(g0)+(one-frac(t+1,n))*I(g1);I inc=num/((one-frac(1,n))*I(lam.h)*I(n));if(num.l>0)b1=max(b1,(I(bb)+inc).l);}
    b1=max(b1,d[t+1]);
    // move up to the first cell not yet excluded
    int k=upper_bound(E[t+1].begin(),E[t+1].end(),b1)-E[t+1].begin()-1;if(b1>E[t+1].back()){dead=true;break;}if(k>=gr)k=gr-1;if(k<0)k=0;int k0=k;while(k<gr&&!S[t+1][k])k++;
    if(k>=gr)dead=true;else{D nb=(k==k0)?b1:E[t+1][k];have=(nb==b1s);g0=g1;bb=nb;}}
   if(!dead&&(n&1)){D dt=d[h];I z=frac(h,n);auto Hf=[&](D x)->D{return ((I(x)-I(dt))/z).h;};D b1=step(sc[h],bb,Hf,1.0,KK);if((I(bb)+I(b1)).l>1)dead=true;}
   if(dead)S[b][i]=0;}
 }
 int cnt=0;D f=-1,l=-1;for(int i=0;i<gr;i++)if(S[s][i]){cnt++;if(f<0)f=E[s][i];l=E[s][i+1];}
 printf("%d %d %s alive=%d [%.4f,%.4f] dh=%.4f\n",n,s,cnt?"OPEN":"PROVED",cnt,f,l,d[h]);
 return cnt?1:0;
}
