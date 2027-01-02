> Working note, written and then checked by separate AI agents. Theorem A is in Lean (`FluxConstant`), and so is Theorem B (49/48), by a variant of the proof below (`NearSharp`, `AreaNearSharp`). The cluster bound is on paper.
> Time-symmetric data ($K = 0$), where Bray's theorem (2001) already gives the sharp inequality.
> No claim of novelty. "Area" is the least area enclosing the punctures, not the horizon area.

## Any-distance constant: 1.1453 -> 1.0565 (elementary) -> 49/48 = 1.0208 - PROVED

```text
Data: K=0, psi=1+u, u=sum a_i/r_i, a_i>0, S=sum a_i, M=2S. Any n, any distances. Bray (2001) has the sharp
constant 1 here, so this improves the elementary proofs only; it is not a new case of the Penrose inequality.
The idea is Cauchy-Schwarz with the EXACT energy of u, in place of |grad u| <= sum a_i/r_i^2.

## Lemma 1 (energy identity) PROVED

w>=0 bounded, piecewise continuous, zero for u<a and for u>T (0<a<T). Then  int w(u)|grad u|^2 dx = 4 pi S int w.
Proof. W(u)=int_0^u w is Lipschitz, compactly supported, and equals W(T) near every c_i. For such phi,
int grad phi . (x-c)/|x-c|^3 dx = -4 pi phi(c) (polar coordinates and the FTC on each ray). Take phi=W(u) and
sum with weights -a_i:  int w|grad u|^2 = sum a_i 4 pi W(T).

## Lemma 2 (Cauchy-Schwarz) PROVED

Let N=int w and f=W(u)/N, admissible for C. Since psi^4|grad f| = psi^4 w|grad u|/N,
  C^2 <= N^-2 (int w|grad u|^2)(int psi^8 w(u) dx) = (4 pi S/N) int psi^8 w(u) dx.      (*)

## Theorem A (elementary)  C <= (27 sqrt7/64) 16 pi M^2 = 1.11618 * 16 pi M^2;  mass constant < 1.0565  PROVED

w=(u-1/2)_+ (1+u)^-8, cut at u<=T, T->inf. H(t)=(t-1/2)_+ is convex, u=sum (a_i/S)(S/r_i), so Jensen gives
H(u) <= sum (a_i/S) H(S/r_i) and  int psi^8 w <= int H(S/|x|)dx = 4 pi S^3 int_{1/2}^inf (t-1/2)t^-4 dt = (8/3) pi S^3.
N -> 1/(42 (3/2)^6).  (*): C^2 <= 16 pi^2 S^4 * 7(3/2)^6/(1/2)^2 = (64 pi S^2)^2 * 5103/4096.  QED
(Cut-off a in place of 1/2 gives 7(1+a)^6/a^2, least at a=1/2.)
Uses only Jensen, Cauchy-Schwarz and polar integrals: no coarea, Sard or isoperimetry. Now in Lean.

## Theorem B  C <= (49/48)^2 16 pi M^2 = 1.04211 * 16 pi M^2;  mass constant 49/48 = 1.02083  PROVED

Uses one classical theorem: volume <= that of the ball of equal capacity (Poincare-Faber-Szego).
E_s={u>s} has capacity S/s (u/s is its potential, flux 4 pi S), so |E_s| <= (4 pi/3)(S/s)^3.
w=(1+u)^-8 on [3/4,T], T->inf: N -> 1/(7(7/4)^7), int psi^8 w <= |E_{3/4}| <= (4 pi/3)(4/3)^3 S^3.
(*): C^2 <= 16 pi^2 S^4 * (7/3)(7/4)^7(4/3)^3 = (64 pi S^2)^2 (2401/2304)^2, and 2401/2304=(49/48)^2.  QED
(Cut-off a gives 7(1+a)^7/(3a^3), least at a=3/4.)
Both theorems bound A too. Directly for A: sigma(s)=area{u=s}, V=|E_s|; for a.e. s (Sard, coarea)
sigma^2 <= 4 pi S(-V'), and {u=s} encloses all holes, so A <= (1+s)^4 sigma(s) for a.e. s>=3/4; integrate.

## Limit of the method PROVED

Let S=1 and y=(4 pi/3V)^(1/3). The facts used are y'>=1 (isoperimetric), y>=s, sigma^2 <= 16 pi^2 y'/y^4.
y=s for s<=3/4, then y=const*(1+s)^(7/3), satisfies them all with (1+s)^4 sigma = 64 pi (49/48)^2 for s>=3/4
(more for s<3/4). So they give nothing below 49/48. Also, no function of psi alone reaches 1 (M6, l>=3).

## Cluster decomposition PROVED

Split the holes into clusters of mass shares p_j (sum 1), mutual distance >= D S, D > 4/3. Put
e_j=(1-p_j)/(D-4p_j/3). Let K_j=1 for a single hole, (49/48)^2 otherwise. Then
  A, C <= 16 pi M^2 sum_j K_j p_j^2 (1+e_j)^2.
Proof. v=(cluster potential)/(1+e_j). {v>=3/4} lies within (4/3)p_j S of the cluster, so there the other holes
add at most e_j and psi <= (1+e_j)(1+v). Apply Theorem B to v, of total p_j S/(1+e_j): factor
(1+e_j)^4 (p_j/(1+e_j))^2. Single hole: sphere v=1. For C take the max of the f_j; for A the union of surfaces.
Consequence: if D >= 4/3+(1+sqrt3)/2 = 2.700, then e_j <= (1-p_j)/q with q=(1+sqrt3)/2, 2/q+1/q^2=2, so the sum
is <= max K_j * sum(3p_j^2-2p_j^3) <= max K_j. Clustering never hurts there, and far clusters gain (-> sum K_j p_j^2).
It does not improve the worst case over all configurations: one tight cluster still gets 49/48.

## Checks NUMERICAL (scratch scripts, not kept)

- sympy: both optima, both closed forms, the integrals 1/(42 b^6) and 1/(6a^2).
- Monte Carlo, 60 random configurations, 1-7 holes: energy identity 0.994..1.008 (exact value 1, so noise ~0.8%);
  largest observed/bound: Jensen integral 1.001, volume 1.006, final integrals 1.001. Consistent with <= 1 within noise.
- Two holes, grid: min over level sets of (1+s)^4 sigma/(64 pi) was <= 1.0014 in all 15 cases (grid error ~0.1%, flux
  up to 7% off in single bins). So 49/48 is probably far from what level sets really give.
- Step-by-step ODE integration reproduces the threshold 16*(49/48)^2 (floating-point report, not a certificate).

## Not checked / open

Theorem B is now in Lean, with its own proof of the volume bound (`volume_superlevel_le`). Novelty not
searched. Next: a stability version of Cauchy-Schwarz, which is very lossy when the holes are spread out.
```
