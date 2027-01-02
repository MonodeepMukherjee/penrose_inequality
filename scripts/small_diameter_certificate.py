"""Holes within a small coordinate diameter, K = 0: interval-arithmetic certificate.

If all holes lie within diameter 0.38 S = 0.19 M (0.48 S = 0.24 M for two holes), an explicit surface
has area < 16 pi M^2, for any number of holes and any positive masses. The derivation is
in docs/notes/small_clusters.md; this script checks its last, finite inequality with mpmath.iv.
Not formalized in Lean. Bray (2001) has the inequality itself.
"""
import sys
from mpmath import iv, mpf
iv.dps=25
I=iv.mpf
def up(x): return x.b
L=30; K=20
def R(k): return I(2*k+1)/(k*k+k+1)
def margin(delta,v1,v2,two=False):
    """lower bound of min_k coefficient m_k : A <= 64pi - sum_k m_k |H_k|^2"""
    d=I(delta); rho=d*iv.sqrt(1-I(v1))
    mu={l:I(v2)*d**2*rho**(l-2) for l in range(2,L+1)}
    if two:   # n=2, smaller mass fraction a in [v1,v2]
        a1,a2=I(v1),I(v2); rho=d*(1-a1)
        mu={l:a2*(1-a2)*((1-a1)**(l-1)+a2**(l-1))*d**l for l in range(2,L+1)}
    def series(p,W):            # sum_{l>=2} (l+1/2)^p e^{(l+1/2)W} mu_l, geometric tail
        t=[(I(l)+I(1)/2)**p*iv.exp((l+I(1)/2)*W)*mu[l] for l in range(2,L+1)]
        q=rho*iv.exp(W)*(I(L+2)/(L+1))**p
        assert up(q)<0.97
        return I(up(sum(t)+t[-1]*q/(1-q)))
    eta=series(0,I(0))
    # w_l = R(l) H_l, R(l)<=2/(l+1/2)... use R(l)<=1 on the tail
    W=I(up(sum(R(l)*mu[l] for l in range(2,L+1))+mu[L]*rho/(1-rho)))
    assert up(rho)<(iv.exp(-W)).a, "enclosure"
    K1,K2,K3=series(1,W),series(2,W),series(3,W)
    ch=(iv.exp(W/2)+iv.exp(-W/2))/2
    b=W/4+series(1,I(0))
    c=W**2*ch/192+K2/2
    c4=W**2*ch/192+W*K3/6
    beta=b+W*c; E=eta+W*beta
    cw=32*c4+24*(b*b+2*eta*c+2*b*W*c+W*W*c*c)+8*(3*eta*beta**2+W*beta**3)+E*E*beta**2
    cwH=24*eta*beta+2*E*E*beta
    cH=E*E
    cg=(32*W*beta+24*E**2+8*E**3+E**4)/2
    worst=None
    for k in range(2,K+1):
        r=R(k); lam=k*k+k; last=(k==K)     # k=K stands for all k>=K
        tot=I(0)
        for l in range(2,L+1):
            t=(I(5)*(l+1)/7-1)/(I(5)*l/7-1)
            u2=(1-l*r)**2; v2_=(1-(l+1)*r)**2
            if last:
                u2=I(max(up(u2),mpf(1))); v2_=I(max(up(v2_),mpf(1)))
            tot+=mu[l]*(t*u2+v2_/t)/2
        q=rho*(I(L+2)/(L+1))**2
        tot+=4*I(L+1)**2*mu[L]*rho/(1-q)*1   # |u v| and AM-GM form <= 4 l^2
        g=8-24/I(lam+1)
        m=g-8*tot-cH-cwH*R(2)-cw*r*r-cg*(4 if last else lam*r*r)
        if worst is None or m.a<worst[0]: worst=(m.a,k)
    return worst
def cert(delta,N=12):
    return min(margin(delta,I(3*j)/(8*N),I(3*(j+1))/(8*N)) for j in range(N))
def cert2(delta,N=12):
    return min(margin(delta,I(j)/(2*N),I(j+1)/(2*N),True) for j in range(N))
if __name__=="__main__":
    many,two=cert("0.38"),cert2("0.48")
    print("any number, diameter 0.38 S: margin",str(many[0])[:8])
    print("two holes,  diameter 0.48 S: margin",str(two[0])[:8])
    ok=many[0]>0 and two[0]>0
    print("[PASS]" if ok else "[FAIL]")
    sys.exit(0 if ok else 1)
