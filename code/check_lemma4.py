import itertools as I, random, sys
from math import comb as C
# claim: beta a-sets on N-1 points, c<=beta<=c2+d  => (a-1)-sets disjoint from some member >= C(N-1,a-1)-N0+beta  (lex minimises)
def claim(N,a):
    pts=range(2,N+1); full=0; c=C(N-4,a-3);c2=C(N-3,a-2);d=C(N-4,a-2)
    N0=C(N-1,a-1)-C(N-4,a-1)+c; assert N0==3*c2+C(N-3,a-3) and c2==c+d
    small=[sum(1<<x for x in s) for s in I.combinations(pts,a-1)]
    left=set(small)
    for b,s in enumerate(I.combinations(pts,a),1):
        m=sum(1<<x for x in s); left={x for x in left if x&m}
        if c<=b<=c2+d: assert len(left)<=N0-b,(N,a,b)
        if b>c2+d: break
for a in range(3,6):
    for N in range(2*a,2*a+5): claim(N,a)
print('claim ok')
# lemma: maximal cross-intersecting pairs, hill climbing on min(|A|,|B|), look for violation
def test(N,a,rng,it):
    S=[sum(1<<x for x in s) for s in I.combinations(range(N),a)]
    N0=C(N-1,a-1)-C(N-4,a-1)+C(N-4,a-3); c=C(N-4,a-3); hits=0;best=0
    for _ in range(it):
        # seed: star-like / 2-of-3 / random mixtures
        base=rng.choice(['star','23','rand','mix'])
        A=set()
        if base=='star': A={x for x in S if x&1}
        elif base=='23': A={x for x in S if bin(x&7).count('1')>=2}
        elif base=='mix': A={x for x in S if (x&1 and x&14) or (x&14)==14}
        A={x for x in A if rng.random()>rng.choice([0,.02,.1,.3])}|set(rng.sample(S,rng.randint(0,4 if base!='rand' else N0+3)))
        B={y for y in S if all(x&y for x in A)}
        # add/removal closure
        for _ in range(3):
            A={x for x in S if all(x&y for y in B)}
            if B and rng.random()<.5: B=B-set(rng.sample(sorted(B),min(len(B),rng.randint(1,3))))
            A={x for x in S if all(x&y for y in B)}
            B={y for y in S if all(x&y for x in A)}
        m=min(len(A),len(B))
        if m>N0:
            hits+=1
            assert any(sum(not x>>w&1 for x in A)<c and sum(not x>>w&1 for x in B)<c for w in range(N)),(A,B)
        else: best=max(best,m)
    print(N,a,'N0',N0,'pairs above threshold',hits,'best below',best)
r=random.Random(1)
for N,a in[(7,3),(8,3),(9,3),(8,4),(9,4),(10,4)]: test(N,a,r,1500)
