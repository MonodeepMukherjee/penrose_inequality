"""Two equal holes at distance d = h M, K = 0: exact certificate for an explicit enclosing surface.

The surface r = S/(1 - h^2 P_2(cos theta)/2) has area at most 16 pi M^2 (1 - h^4/40) for
h^2 <= 2/5. The area is bounded by a polynomial in t = h^2 with rational coefficients, and the last
inequality is checked in exact rational arithmetic. Needs sympy; about 30 s. The derivation is
in docs/notes/two_equal_holes.md. Not formalized in Lean. Bray (2001) has the inequality itself.
"""
import sys,time
from fractions import Fraction as F
from sympy import ring,QQ,Rational as Ra, Poly, symbols, legendre, sturm
A=sys.argv[1:] or ["2/5", "11", "7"]
T=Ra(A[0]);K=int(A[1]);J=int(A[2]); assert J%2==1
R,t,X=ring('t,X',QQ); q_=lambda a:QQ(a.p,a.q)
z=symbols('z')
def P(k): # P_{2k} in X
    p=Poly(legendre(2*k,z),z); return sum((R(q_(c))*X**(m[0]//2) for m,c in p.terms()),R(0))
y=t*(3*X-1)*QQ(1,4); s=1-y
inv=sum((y**j for j in range(J+1)),R(0))+y**(J+1)*q_(1/(1-T/2))
v=R(0);pw=R(1)
for k in range(K+1):
    v+=pw*P(k); pw=pw*t*s*s
q=(1+T/4)**2; assert q*T<1
W=inv+v+(t*q_(q))**(K+1)*q_(1/(1-q*T))
t0=time.time(); W2=W*W; 
G=W2*W2*(s*s+QQ(9,8)*t**2*X*(1-X))
c={}
for (i,j),a in G.terms(): c[i]=c.get(i,0)+a*QQ(1,2*j+1)
n=max(c); c=[c.get(i,QQ(0))/16 for i in range(n+1)]; c[0]-=1
print('deg',n,'time',time.time()-t0); print('phi0..5',[str(a) for a in c[:6]])
assert c[0]==0 and c[1]==0 and c[2]==QQ(-1,40)
# p(t)=(Phi/t^2+1/40)/t must be <0 on [0,T]: exact monomial interval bound on N cells via Taylor shift-free split pos/neg
p=[F(int(a.numerator),int(a.denominator)) for a in c[3:]]
# round coefficients UP to 2^-120 (t>=0) to keep it fast
B=2**120; p=[F(-((-a.numerator*B)//a.denominator),B) for a in p]
N=400; worst=-9; TT=F(T.p,T.q)
for i in range(N):
    a,b=TT*i/N,TT*(i+1)/N
    val=sum(( (co*b**k if co>0 else co*a**k) for k,co in enumerate(p)),F(0))
    worst=max(worst,val)
print('max over cells of (Phi/t^2+1/40)/t <=',float(worst),'PASS' if worst<0 else 'FAIL')
T_=float(T); print('Phi bound at T',sum(float(a)*T_**k for k,a in enumerate(c)))

sys.exit(0 if worst<0 else 1)
