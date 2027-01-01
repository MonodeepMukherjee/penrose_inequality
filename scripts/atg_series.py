"""Exact area series of the common horizon of Brill-Lindquist holes on a line (arithmetic over Q).

Units: sum of alpha = 1, so M = 2; the centre of mass is at 0 and hole i sits at height z_i.
The least-area surface r = exp(W(x)), x = cos(theta), solves the minimal surface equation as a
formal power series in the size b of the cluster. Every coefficient is a polynomial in x over Q.
At each order one inverts L = 1 - d/dx (1 - x^2) d/dx, and
    L x^k = (k^2 + k + 1) x^k - k (k - 1) x^(k-2),
so only 2 and primes dividing some k^2 + k + 1 can enter the shape R = exp(W) of the surface.
"""
import json
from math import gcd,lcm
from fractions import Fraction as Q
import numpy as np
# polynomial in x over Q: (object array of ints, den) or None
def norm(a,d):
    nz=np.flatnonzero(a)
    if len(nz)==0: return None
    a=a[:nz[-1]+1]; g=d
    for z in a:
        g=gcd(g,int(z))
        if g==1: return (a,d)
    return (a//g,d//g)
def pm(p,q):
    if p is None or q is None: return None
    return (np.convolve(p[0],q[0]),p[1]*q[1])
def psum(ts):
    ts=[t for t in ts if t is not None]
    if not ts: return None
    d=lcm(*[t[1] for t in ts]); n=max(len(t[0]) for t in ts)
    a=np.zeros(n,dtype=object)
    for t in ts: a[:len(t[0])]+=t[0]*(d//t[1])
    return norm(a,d)
def P(cs):
    d=lcm(*[Q(c).denominator for c in cs]); return norm(np.array([int(Q(c)*d) for c in cs],dtype=object),d)
def psc(p,c):
    c=Q(c); return None if p is None or c==0 else norm(p[0]*c.numerator,p[1]*c.denominator)
def coef(p): return [] if p is None else [Q(int(a),p[1]) for a in p[0]]
# series in b: list of polys
def mulc(A,B,n): return psum([pm(A[i],B[n-i]) for i in range(n+1) if A[i] is not None and B[n-i] is not None])
def mul(A,B,M): return [mulc(A,B,n) for n in range(M+1)]
def add(A,B): return [psum([a,b]) for a,b in zip(A,B)]
def sc(A,c): return [psc(a,c) for a in A]
def const(c,M): return [P([c])]+[None]*M
def powser(A,p,M):   # A[0]=const 1: A^p via ODE recurrence
    R=[P([1])]+[None]*M
    for n in range(1,M+1):
        R[n]=psum([psc(pm(A[k],R[n-k]),Q(p)*Q(k,n)-Q(n-k,n)) for k in range(1,n+1)])
    return R
def expser(A,M):
    R=[P([1])]+[None]*M
    for n in range(1,M+1): R[n]=psum([psc(pm(A[k],R[n-k]),Q(k,n)) for k in range(1,n+1)])
    return R
def legendre(n):
    L=[P([1]),P([0,1])]
    for k in range(1,n): L.append(psum([psc(pm(P([0,1]),L[k]),Q(2*k+1,k+1)),psc(L[k-1],Q(-k,k+1))]))
    return L
def ddx(p): return None if p is None or len(p[0])<2 else norm(p[0][1:]*np.arange(1,len(p[0])).astype(object),p[1])
def integ(p): return sum((c/(2*i+1) for i,c in enumerate(coef(p)[0::2])),Q(0))  # (1/2)int
SIN2=P([1,0,-1])
def solveL(f):  # (1 - d/dx(1-x^2)d/dx) w = f
    if f is None: return None
    f=coef(f); w=[Q(0)]*(len(f)+2)
    for k in range(len(f)-1,-1,-1): w[k]=(f[k]+(k+2)*(k+1)*w[k+2])/(k*k+k+1)
    return P(w) if any(w) else None
def setup(mom,M):  # mom[l]= sum a_i z_i^l /b^l
    L=legendre(M); return [psc(L[l],mom[l]) for l in range(M+1)]
def G_parts(W,qP,M):
    e=expser(W,M); h=powser(e,Q(1,2),M); hi=powser(e,Q(-1,2),M); ei=powser(e,-1,M)
    G=list(h); GW=sc(h,Q(1,2)); p=hi
    for l in range(M+1):
        if qP[l] is not None:
            t=[None]*l+[pm(qP[l],p[n]) for n in range(M+1-l)]
            G=add(G,t); GW=add(GW,sc(t,-Q(2*l+1,2)))
        if l<M: p=mul(p,ei,M)
    return G,GW
def solve(mom,MW):
    qP=setup(mom,MW); W=[None]*(MW+1)
    for n in range(1,MW+1):
        G,GW=G_parts(W[:n+1],qP,n)
        Wx=[ddx(w) for w in W[:n+1]]
        Z=[pm(SIN2,z) for z in mul(Wx,Wx,n)]; Z[0]=P([1])
        S=powser(Z,Q(1,2),n); Si=powser(Z,Q(-1,2),n)
        G2=mul(G,G,n); G3=mul(G2,G,n); G4=mul(G2,G2,n)
        a=mulc(mul(G3,GW,n),S,n)
        fl=mulc(mul(G4,Si,n),Wx,n)
        b=ddx(pm(SIN2,fl))
        W[n]=solveL(psc(psum([psc(a,4),psc(b,-1)]),-Q(1,16)))
    return W
def area(mom,W,M):
    W=(W+[None]*(M+1))[:M+1]; qP=setup(mom,M)
    G,_=G_parts(W,qP,M); G2=mul(G,G,M); G4=mul(G2,G2,M)
    Wx=[ddx(w) for w in W]; Z=[pm(SIN2,z) for z in mul(Wx,Wx,M)]; Z[0]=P([1])
    I=mul(G4,powser(Z,Q(1,2),M),M)
    return [integ(p)/16 if p is not None else Q(0) for p in I]


def factor(n, bound=5000):
    f, p = {}, 2
    while n > 1 and p <= bound:
        while n % p == 0:
            n //= p; f[p] = f.get(p, 0) + 1
        p += 1
    assert n == 1, "unfactored part"
    return f


def pade_poles(c, m):
    """Poles of the [m-1/m] Pade approximant, with exact linear algebra."""
    n = m; A = [[c[n - 1 + i - j] if n - 1 + i - j >= 0 else Q(0) for j in range(1, m + 1)]
                + [-c[n - 1 + i]] for i in range(1, m + 1)]
    for i in range(m):
        k = next(k for k in range(i, m) if A[k][i]); A[i], A[k] = A[k], A[i]
        A[i] = [v / A[i][i] for v in A[i]]
        for k in range(m):
            if k != i and A[k][i]:
                t = A[k][i]; A[k] = [u - t * v for u, v in zip(A[k], A[i])]
    return np.roots([float(A[i][m]) for i in range(m - 1, -1, -1)] + [1.0])


if __name__ == "__main__":
    MW = 32                                        # shape to b^32, area to b^64
    mom = [Q(1 - l % 2) for l in range(2 * MW + 2)]  # equal masses at +-b
    W = solve(mom, MW); A = area(mom, W, 2 * MW + 1); R = expser(W, MW)
    shape = {n: factor(int(R[n][1])) for n in range(2, MW + 1, 2)}
    areaf = {n: factor(A[n].denominator) for n in range(4, 2 * MW + 1, 2)}
    assert all(p % 3 != 2 or p == 2 for f in shape.values() for p in f)
    assert A[4] == Q(-2, 35) and A[6] == Q(24, 1715)
    # independent check: the numerical least areas already in the repository
    checks = []
    for t in json.load(open("benchmarks/brill_lindquist.json")):
        b = t["d_over_M"]
        if t["q"] == 1 and t["kind"] == "common" and b <= .4:
            s = float(sum(A[n] * Q(b).limit_denominator(1000)**n for n in range(2 * MW + 1)))
            checks.append(dict(b=b, series=s, numeric=t["ratio"]))
            assert abs(s - t["ratio"]) < 2e-9, checks[-1]
    # critical separation: A'' ~ (beta_c - beta)^(-1/2), so its log-derivative has a pole there
    c = A[0::2]; d2 = [c[n + 2] * (n + 2) * (n + 1) for n in range(len(c) - 2)]
    d3 = [d2[n + 1] * (n + 1) for n in range(len(d2) - 1)]; lg = []
    for n in range(len(d3)):
        lg.append((d3[n] - sum(d2[k] * lg[n - k] for k in range(1, n + 1))) / d2[0])
    crit = {}
    for m in range(9, 15):
        z = [p.real for p in pade_poles(lg, m) if abs(p.imag) < 1e-9 and .3 < p.real < .9]
        crit[m] = [round(float(np.sqrt(v)), 5) for v in z]
    out = dict(area_coefficients={n: str(A[n]) for n in range(0, 2 * MW + 1, 2)},
               shape_denominator_primes=shape, area_denominator_primes=areaf,
               checks_against_numerics=checks, critical_b_from_pade=crit,
               ratio_last=float(A[2 * MW - 2] / A[2 * MW]))
    json.dump(out, open("benchmarks/atg_series.json", "w"), indent=1)
    print("A/16piM^2 = 1", *(f"{'+' if A[n] > 0 else '-'} {abs(A[n])} b^{n}" for n in (4, 6, 8)), "...")
    print("critical b from Pade:", crit)
    print(f"[PASS] {len(checks)} numerical areas matched; shape denominators to b^{MW} contain no "
          "prime = 2 mod 3 except 2")
