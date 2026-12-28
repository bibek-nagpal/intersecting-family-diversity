// Second implementation, written from the text of an earlier version of the paper.
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std;
// interval with negated lower end; whole program runs under FE_UPWARD
struct I{double n,h; I():n(0),h(0){} I(double x):n(-x),h(x){} I(double nl,double hi,int):n(nl),h(hi){} double lo()const{return -n;} double hi()const{return h;}};
static inline I operator+(I a,I b){return I(a.n+b.n,a.h+b.h,0);}
static inline I operator-(I a,I b){return I(a.n+b.h,a.h+b.n,0);}
static inline I operator-(I a){return I(a.h,a.n,0);}
static inline I operator*(I a,I b){
  if(a.n<=0&&b.n<=0) return I((a.n)*(-b.n),a.h*b.h,0); // both >=0 : -(lo*lo) up
  double al=-a.n,bl=-b.n;
  double h=max(max(al*bl,al*b.h),max(a.h*bl,a.h*b.h));
  double m=max(max(a.n*bl,a.n*b.h),max((-a.h)*bl,(-a.h)*b.h));
  return I(m,h,0);}
static inline I inv(I b){ if(!(b.n<0)) {fprintf(stderr,"inv nonpos\n");abort();} return I((-1.0)/b.h,1.0/(-b.n),0);}
static inline I operator/(I a,I b){ return a*inv(b);}
static inline I Sqrt(I a){ if(a.n>0){fprintf(stderr,"sqrt neg\n");abort();} double l=-a.n; double s=l>0?nextafter(sqrt(l),0.0):0; return I(-s,sqrt(a.h),0);}
static inline double lo(I a){return a.lo();} static inline double hi(I a){return a.hi();}
static inline double lo(double a){return a;} static inline double hi(double a){return a;}
static inline double Sqrt(double a){return sqrt(a);}
static inline I hull(double a,double b){return I(-a,b,0);}

template<class R> struct Step{ // Lemma 4.2 constants for (m,t)
  bool ok; R p,B,c,M,kap,Q; int m,t;
  void init(int m_,int t_){m=m_;t=t_; R P[4];P[0]=1.0; for(int j=1;j<=3;j++)P[j]=P[j-1]*(R(double(t-j+1))/R(double(m-t-j+1)));
    double mu1=m,mu2=2.0*(m-1),mu3=3.0*(m-2);
    R eta=R(1.0)/R(double(m)); p=R(double(t))/R(double(m)); R pp=R(double(t+1))/R(double(m));
    R A=(P[2]+P[3])/R(mu3-mu2); B=A*R(mu2)+P[2];
    c=(P[1]+B-A*R(mu1))*(R(1.0)-eta)*p*(R(1.0)-p);
    M=A*R(double(t+1))*R(double(m-t));
    kap=c*pp*(R(1.0)-pp)/((R(1.0)-eta)*p*p);
    Q=c*pp*pp/(p*p)*R(double(m))-kap; // coefficient of (beta'-beta)^2
    ok = m>=6&&t>=3&&2*t<=m&&lo(c)>0&&lo(M-kap)>0&&lo(Q)>=0; }
};
// upper bound of RHS over beta in [x0,x1], beta' <= T ; minus lower bound of LHS. <0 => cell infeasible
template<class R> static inline double gap(const Step<R>&S,double x0,double x1,double T,double H){
  R b0(x0),b1(x1); double N=S.t+1;
  R L0=b0*b0+S.B*b0*(R(1.0)-b0), L1=b1*b1+S.B*b1*(R(1.0)-b1); double L=min(lo(L0),lo(L1)); // LHS concave or increasing
  R d=R(T)-b0; // beta'-beta
  // N^2 rho = T phi(N d/T) = (2l+1) N d - l(l+1) T for every integer l is a LOWER bound (chord tangent of convex phi)
  double l=min(floor(N*hi(d)/T),floor((N-1)/2));
  R k1=R((2*l+1)*N), k2=R(l*(l+1));
  R r0=(k1*d-k2*R(T))/R(N*N);
  // rho(beta)>= r0 - (2l+1)/N (beta-x0);  M d - (M-kap) rho  linear bound in beta: slope -M+(M-kap)(2l+1)/N
  R G=S.M*d-(S.M-S.kap)*r0; double sl=hi((S.M-S.kap)*R((2*l+1)/1.0)/R(N)-S.M);
  double g=hi(G); if(sl>0) g=hi(R(g)+R(sl)*(b1-b0));
  R s=R(double(S.m))*d; double q=floor(hi(s)/H); if(!(q<1e6))q=0; 
  R psi=R(q)*R(H)*R(H); R rem=s-R(q)*R(H); psi=psi+rem*rem; // valid for any integer q? Psi=min over q -> yes
  return hi(R(g)+S.c*psi+S.Q*d*d-R(L));
}
template<class R> static inline double Hcap(const R&p,double x0,double x1,double d,double T,bool sec){
  if(!sec) return hi((R(x1)-R(d))/p);
  R v=R(T)+(R(x1)-R(d))/p; return min(hi((v-R(x1))/(R(1.0)-p)),hi((R(1.0)-R(x0))/(R(1.0)-p))); }
struct Pair{Step<double>f;Step<I>r; double T; bool sec; double d;};
// sup T such that no beta in [x0,x1], beta'<T feasible
static double solve(const Pair&P,double x0,double x1){
  if(!P.f.ok||!P.r.ok) return x0;
  double Hf=max(Hcap<double>(P.f.p,x0,x1,P.d,P.T,P.sec),1e-300), Hr=max(Hcap<I>(P.r.p,x0,x1,P.d,P.T,P.sec),1e-300);
  if(P.sec) {/* H increasing in beta: at x1 */ }
  double a=x0,b=x0+0.02+20.0/P.f.m; if(gap<double>(P.f,x0,x1,x0,Hf)>=0) return x0;
  // bisection on increment
  double A=0,Bd=b-a; for(int i=0;i<34;i++){double c=(A+Bd)/2; if(gap<double>(P.f,x0,x1,x0+c,Hf)<0)A=c;else Bd=c;}
  double sh=1e-9; for(int i=0;i<8;i++){ double T=x0+A*(1-sh); if(T<=x0) return x0; if(gap<I>(P.r,x0,x1,T,Hr)<0) return T; sh*=20; }
  return x0; }
// lower bound on beta' given beta>=y (beta'>=beta always)
static double stepmin(const Pair&P,double y,int cells){
  double inc=solve(P,y,y)-y, best=1e9,x=y; int cnt=0;
  while(x<best){ double f=min(1.0,double(cnt+1)/cells); double x1=max(x+max(1e-13,inc*1e-4),y+inc*f*f*f); if(cnt>=cells) x1=x+max(1e-13,inc/cells); double T=solve(P,x,x1); if(T<=x) return y>best?best:min(best,x); best=min(best,T); x=x1; if(++cnt>50*cells) return y;}
  return best; }

static const int JM=48;
struct Lay{int t; vector<I>P; vector<double>Pd; I pnext;};
struct Par{double tau,th,tp;};
struct Ctx{int n,k,h; vector<double>d; vector<Lay>L; vector<Pair>W; };
template<class R> struct Pget; template<> struct Pget<I>{static I g(const Lay&l,int j){return l.P[j];}}; template<> struct Pget<double>{static double g(const Lay&l,int j){return l.Pd[j];}};
static inline double Abs(double x){return fabs(x);} static inline I Abs(I x){double a=max(fabs(x.lo()),fabs(x.hi()));return I(a);} // only upper end used
// lower bound for H_t, a>=a0, b in [b0,b1]. returns -1e9 if parameters inadmissible
template<class R> static double Hlow(const Lay&Ls,const Lay&Lt,int n,int s,int t,Par q,double a0,double b0,double b1){
  double e2=0; int J=min(s,JM); R one(1.0),tau(q.tau),th(q.th),tp(q.tp);
  double thm=max(q.th,0.0), tpm=max(q.tp,0.0); // for tails with either sign: |theta| used below
  (void)thm;(void)tpm;
  auto Ps=[&](int j){return Pget<R>::g(Ls,j);}; auto Pt=[&](int j){return Pget<R>::g(Lt,j);};
  for(int j=2;j<=J;j++){ R ps=Ps(j),pt=Pt(j); double sg=(j&1)?-1.0:1.0;
    R u=one-th*R(sg)*ps, v=one-tp*R(sg)*pt; if(!(lo(u)>1e-9)||!(lo(v)>1e-9)) return -1e9;
    R w=Abs(one-tau*R(sg)*pt); R x=ps/pt*w*w/(u*v); e2=max(e2,hi(x)); }
  if(s>JM){ // tail j>JM: P's decreasing in j, P_s/P_t decreasing in j
    R ps=Ps(JM),pt=Pt(JM); R u=one-R(fabs(q.th))*ps,v=one-R(fabs(q.tp))*pt; if(!(lo(u)>1e-9)||!(lo(v)>1e-9)) return -1e9;
    R w=one+Abs(tau)*pt; e2=max(e2,hi(ps/pt*w*w/(u*v))); }
  else if(t>s){ int j=s+1; if(j<=JM+1){ R v=one-R(fabs(q.tp))*Pt(s); if(!(lo(v)>=0)) return -1e9; } }
  double e=hi(Sqrt(R(e2)));
  if(!(lo(one+th*Ps(1))>1e-9)||!(lo(one+tp*Pt(1))>1e-9)) return -1e9;
  R om=one+tau*Pt(1)-R(e)*Sqrt((one+th*Ps(1))*(one+tp*Pt(1))*Pt(1)/Ps(1));
  om=om*(R(double(n-t))/R(double(n))); if(!(lo(om)>1e-9)) return -1e9;
  R K=(one-R(a0))/R(a0)+th; if(!(lo(K)>0)) return -1e9; R E=R(e)*Sqrt(K);
  // f(b)=1+(tau-1)b-E sqrt(b+(tp-1)b^2) convex; tangent at bs
  double c=q.tp-1, tt=q.tau-1, Ed=hi(E); auto df=[&](double b){return tt-Ed*(1+2*c*b)/(2*sqrt(b+c*b*b));};
  double l=b0,h=b1,bs; if(df(b0)>=0)bs=b0; else if(df(b1)<=0)bs=b1; else {for(int i=0;i<30;i++){double m=(l+h)/2; if(df(m)<0)l=m;else h=m;} bs=(l+h)/2;}
  R b(bs); R rad=b+(tp-one)*b*b; if(!(lo(rad)>0)) return -1e9; R sq=Sqrt(rad);
  R f=one+(tau-one)*b-E*sq; R g=(tau-one)-E*(one+R(2.0)*(tp-one)*b)/(R(2.0)*sq);
  R v0=f+g*(R(b0)-b), v1=f+g*(R(b1)-b); double v=min(lo(v0),lo(v1));
  if(v<=0) return lo(R(v)/R(lo(om))); // negative: divide by the smallest omega
  return lo(R(v)/R(hi(om))); }
static Par opt(const Ctx&C,int s,int t,double a0,double b0,double b1,Par st,int iters){
  auto F=[&](Par q){return Hlow<double>(C.L[s],C.L[t],C.n,s,t,q,a0,b0,b1);};
  double r=C.L[t].Pd[2]; 
  // smooth surrogate when value is not positive: use raw starting grid
  Par best=st; double v=F(st);
  if(iters>=24||v<0) for(double x:{0.,0.3,0.6,0.8,1.0,1.3}) for(double th:{0.,2.,4.,8.}) for(double tp:{0.,.3,.8}){Par q{x/r,th,tp}; double w=F(q); if(w>v){v=w;best=q;}}
  static unsigned long long rs=88172645463325252ULL; auto rnd=[&](){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return double(rs>>11)/9007199254740992.0*2-1;};
  double g=0.2; int fail=0; for(int i=0;i<iters*8&&g>1e-5;i++){ Par q=best; int m=i&3; double a=rnd(),b=rnd(),c=rnd();
    if(m==0||m==3)q.tau*=1+g*a; if(m==1||m==3)q.th=q.th+g*8*b; if(m==2||m==3)q.tp=q.tp+g*1.5*c;
    double w=F(q); if(w>v){v=w;best=q;fail=0;g*=1.3;} else if(++fail>=10){fail=0;g/=2;} }
  return best; }
static double inner(const Ctx&C,int s,int t,double a0,double b0,double b1,double th,double tp,double&tau){
  double r=C.L[t].Pd[2],best=-1e18; auto F=[&](double x){double v=Hlow<double>(C.L[s],C.L[t],C.n,s,t,Par{x/r,th,tp},a0,b0,b1); if(v>best){best=v;tau=x/r;} return v;};
  double c=1; double bv=-1e18; for(double x:{0.02,0.1,0.3,0.6,1.0,1.6,2.6}){double v=F(x); if(v>bv){bv=v;c=x;}}
  double lo=c*.45,hi=c*1.8; const double G=0.6180339887498949; double x1=hi-G*(hi-lo),x2=lo+G*(hi-lo),f1=F(x1),f2=F(x2);
  for(int i=0;i<18;i++){ if(f1>f2){hi=x2;x2=x1;f2=f1;x1=hi-G*(hi-lo);f1=F(x1);} else {lo=x1;x1=x2;f1=f2;x2=lo+G*(hi-lo);f2=F(x2);} }
  return best; }
static Par opt2(const Ctx&C,int s,int t,double a0,double b0,double b1,Par st){
  Par best=st; double v=-1e18,tau=0; auto T=[&](double th,double tp){double w=inner(C,s,t,a0,b0,b1,th,tp,tau); if(w>v){v=w;best=Par{tau,th,tp};return true;}return false;};
  T(st.th,st.tp); T(8,.3); T(3,1); T(0,0);
  double dx=2,dy=.4; for(int i=0;i<14&&dx>.02;i++){ bool im=false; double x=best.th,y=best.tp; const double D[8][2]={{1,0},{-1,0},{0,1},{0,-1},{1,1},{-1,-1},{1,-1},{-1,1}};
    for(auto&d:D) if(T(x+d[0]*dx,y+d[1]*dy)){im=true;break;} if(!im){dx/=2;dy/=2;} }
  return best; }
typedef vector<pair<double,double>> Live;
static double raise(const Live&L,double y){ for(auto&c:L) if(c.second>=y) return max(y,c.first); return 1e9; }

static double CB(int n,int k){if(k<0||k>n)return 0;return exp(lgamma(n+1.)-lgamma(k+1.)-lgamma(n-k+1.));}
int main(){fesetround(FE_UPWARD);long bad=0,chk=0,sec=0;double tight=1e9,tight2=1e9;
 for(int n:{24,40,41,60,61,100})for(int r=2;r<=5;r++){int N=2*r-1;Ctx C;C.n=n;int k=3,h=n/2;C.L.resize(h+2);for(int t=2;t<=h;t++){Lay&l=C.L[t];l.t=t;l.P.assign(JM+2,I(0.));l.Pd.assign(JM+2,0);I x(1.0);l.P[0]=x;l.Pd[0]=1;for(int j=1;j<=min(t,JM);j++){x=x*(I(double(t-j+1))/I(double(n-t-j+1)));l.P[j]=x;l.Pd[j]=x.hi();}}
  // family: at least r of the first N points. densities by exact counting
  auto dens=[&](int m,int sz,int M,int need){double x=0;for(int i=max(0,need);i<=M;i++)x+=CB(M,i)*CB(m-M,sz-i);return x/CB(m,sz);};
  vector<double>b(h+2),d(h+2),H(h+2); // b_t, b_t(bar i) i in core, h_i for core
  for(int t=max(3,r);t<=h;t++){b[t]=dens(n,t,N,r);double in=dens(n-1,t-1,N-1,r-1),out=dens(n-1,t,N-1,r);d[t]=out;H[t]=in-out;}
  for(int t=max(3,r);t<h;t++){ Pair P;P.f.init(n,t);P.r.init(n,t);P.sec=false;P.T=1;P.d=d[t]; if(P.r.ok){double z=stepmin(P,b[t]*(1-1e-12),40);chk++;if(z>b[t+1]*(1+1e-11))bad++;tight=min(tight,(b[t+1]-z)/(b[t+1]-b[t]));}
    P.f.init(n-1,t);P.r.init(n-1,t);P.sec=true;P.d=d[t];double p=double(t)/(n-1);double bj=dens(n-2,t-1,N-2,r-1);P.T=min(1.0,bj*(1+1e-12)); // section avoiding i: family r of N-1; b(j,bar i)=T exactly
    if(P.r.ok){double z=stepmin(P,d[t]*(1-1e-12),40);chk++;sec++;if(z>d[t+1]*(1+1e-11))bad++;tight=min(tight,(d[t+1]-z)/(d[t+1]-d[t]));} }
  for(int s=max(3,r);s<=h;s+=2)for(int t=s;t<=h;t+=2){ // true H_t = (1-1/n) sum (1-b_s(bar i)/a) h_i(t)
    double co=(1-1./n)*N*(1-d[s]/b[s])*H[t]; double cb=0; {/* other points */ double o=dens(n-1,t,N,r),in=dens(n-1,t-1,N,r),os=dens(n-1,s,N,r); cb=(1-1./n)*(n-N)*(1-os/b[s])*(in-o);} double Hs=co+cb;
    Par q=opt2(C,s,t,b[s],b[t],b[t],Par{1/C.L[t].Pd[2],8,.3}); double v=Hlow<I>(C.L[s],C.L[t],n,s,t,q,b[s]*(1-1e-12),b[t]*(1-1e-12),b[t]*(1+1e-12)); chk++; if(v>Hs*(1+1e-9))bad++; if(v>-1e8)tight2=min(tight2,(Hs-v)/Hs);
    if(t<h){double co1=(1-1./n)*N*(1-d[s]/b[s])*H[t+1],o=dens(n-1,t+1,N,r),in=dens(n-1,t,N,r),os=dens(n-1,s,N,r);co1+=(1-1./n)*(n-N)*(1-os/b[s])*(in-o); double z=double(t)/n; chk++; if(z*Hs+(1-z-1./n)*co1>(1-1./n)*(1-d[s]/b[s])*n*(b[t+1]-b[t])*(1+1e-9))bad++; } }
 } printf("checks %ld violations %ld closest step %.4f closest H %.4f\n",chk,bad,tight,tight2);}