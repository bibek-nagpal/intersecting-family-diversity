#define main main2
#include "recursion_v2.cpp"
#undef main
#include <quadmath.h>
int main(){fesetround(FE_UPWARD);long bad=0;unsigned long long r=1234567;auto rn=[&](){r^=r<<13;r^=r>>7;r^=r<<17;return (double(r>>11)/9007199254740992.0-0.4)*pow(10.,double(int(r%9))-4);};
 for(long i=0;i<5000000;i++){double a=rn(),b=rn(),w=fabs(rn())*1e-3,v=fabs(rn())*1e-3;I A=hull(a,a+w),B=hull(b,b+v);__float128 qa=(__float128)a+(__float128)0.5*(A.hi()-a),qb=(__float128)b+(__float128)0.25*(B.hi()-b);
  fesetround(FE_TONEAREST); __float128 s=qa+qb,d=qa-qb,m=qa*qb; auto ck=[&](I X,__float128 x){if(!(X.lo()<=x&&x<=X.hi()))bad++;}; 
  fesetround(FE_UPWARD); I S=A+B,D=A-B,M=A*B; ck(S,s);ck(D,d);ck(M,m); if(B.lo()>0){ck(A/B,qa/qb);ck(Sqrt(B),sqrtq(qb));}
  // point intervals: ends must straddle strictly unless exact
  I p=I(a)*I(b); __float128 pe=(__float128)a*b; ck(p,pe); if(p.lo()==p.hi()&&(__float128)p.lo()!=pe)bad++; }
 printf("interval test violations %ld\n",bad);}
