> Working note, written and then checked by separate AI agents. Two independent computer-assisted proofs, on paper: `scripts/two_hole_certificate.py` and `scripts/interval_two_holes.py`. These two proofs are not in Lean. The same result has since been proved in Lean with one explicit ellipsoid: `PenroseInequality/TwoHoles.lean`.
> Time-symmetric data ($K = 0$), where Bray's theorem (2001) already gives the sharp inequality.
> No claim of novelty. "Area" is the least area enclosing the punctures, not the horizon area.

## Two equal holes: explicit enclosing surface with area < 16 pi M^2 at every distance - PROVED (computer-assisted, exact rationals; not Lean)

```text
Setting: K=0, two equal punctures a_1=a_2=1/2 (S=1, M=2, 16 pi M^2 = 64 pi), centres at ±h e_z, d=2h, so h = d/M. Put t=h^2.
Bray (2001) already gives A <= 16 pi M^2 here; this is an elementary explicit competitor at every d.

## Theorem (PROVED; steps 2-3 use an exact rational computation in Python, not kernel-checked)

(a) 0 < d <= sqrt(2/5) M = 0.6324 M: the star-shaped surface  r(θ) = S / (1 - (d/M)^2 P_2(cosθ)/2)  about the midpoint
    encloses both punctures and has area <= 16 pi M^2 (1 - (d/M)^4/40).
(b) d >= 0.61 M: the two spheres of radius 0.35 S (=0.175 M) about the punctures have total area <= 0.99754 * 16 pi M^2.
The ranges overlap, so A < 16 pi M^2 for two equal holes at every d > 0.

## Proof of (a)

1. Let x=cosθ, s=1/r=1-tP_2(x)/2, W=r ψ. Off the punctures (r>h) ψ = 1+Σ_{k>=0} t^k P_{2k}(x) s^{2k+1}, hence
   W = 1/s + Σ t^k s^{2k} P_{2k}(x). Here r>h, i.e. ts^2<1: 0 < 1-T/2 <= s <= 1+T/4 with T=2/5, and T(1+T/4)^2=0.484<1.
   So the surface is a smooth sphere and both punctures are inside it.
2. Area = ∫ψ^4 r sqrt(r^2+r_θ^2) dΩ <= ∫ W^4 (s^2 + s_θ^2/2) dΩ, and s_θ^2/2 = (9/8) t^2 x^2(1-x^2).
   W>0, so replacing W by an upper bound is legitimate:
     1/s <= Σ_{j<=7} y^j + y^8/(1-T/2), y=tP_2/2   (even power, so the remainder is >= 0);
     Σ_{k>11} t^k s^{2k}P_{2k} <= (qt)^12/(1-qT), q=(1+T/4)^2   (|P_{2k}|<=1).
   The integrand is then a polynomial in t and x^2 with rational coefficients. Integrate exactly in x:
     Area/(64 pi) - 1 <= Φ(t),  Φ = -t^2/40 - 3t^3/56 + 793 t^4/26880 + 257 t^5/2640 + ...  (degree 134).
   The t^0 and t^1 coefficients vanish exactly.
3. Certificate: (Φ/t^2 + 1/40)/t <= -0.0145 on [0, 2/5]. Exact fractions, 400 cells, coefficients rounded up to 2^-120,
   positive terms taken at the right end of each cell, negative terms at the left end. Output `PASS`. So Φ <= -t^2/40. QED
   Script: scripts/two_hole_certificate.py. Smaller truncation (7,5) FAILS: its tail is too big.
   Independent quadrature of the true area at h = .1, .2, .4, .6, sqrt(.4) agrees (-.00609 at the end; Φ there is -.00493).

## Proof of (b)

On the sphere |x-c_1|=R, ψ = α+1/(2ρ), α=1+1/(2R), ρ=|x-c_2|. With D=2h>R the sphere means of ρ^-k, k=1..4, are
1/D, atanh(R/D)/(RD), 1/(D(D^2-R^2)), 1/(D^2-R^2)^2, all decreasing in D. For fixed R the area therefore decreases in d, and one
check settles all larger d: R=0.35, h=0.61 gives 0.997533 (exact fractions, series upper bound for atanh;
(scratch script, not kept). R<h, so the spheres are disjoint. The same R at h=0.608 gives 0.999476; at h=0.607 the best radius
gives 1.00045 (NUMERICAL), so the threshold is about 0.6075.

## Is a round sphere about the midpoint enough? No, at no d>0 (PROVED)

ψ is harmonic in r>h and symmetric, so its mean over |x|=R>h is 1+1/R. Jensen: area/(4 pi) >= R^2(1+1/R)^4 >= 16,
strict because ψ is not constant on the sphere. So every enclosing round sphere about the midpoint has area > 16 pi M^2.

## Which l=2 perturbations work (second-order expansion, PROVED by hand)

For r = 1+ηP_2, η = c h^2:  area/(64 pi) - 1 = h^4 (56c^2 - 80c + 24)/80 + O(h^6).
Roots c=3/7 and c=1, so it works to this order iff 3/7 < c < 1. Optimum c=5/7, value -2/35.
The theorem uses c=1/2 (value -1/40): weaker near d=0 but better at larger d.
c=1 is the first-order shape of the level set ψ=2, whose h^4 term is exactly zero.

## Numerics (area/(16 pi M^2); NUMERICAL, 200-point Gauss)

| d/M | 2 spheres | best midpoint sphere | best ellipsoid | theorem's surface (c=1/2) | level set ψ=2 |
|---|---|---|---|---|---|
| 0.20 | 2.6551 | 1.000480 | 0.999910 | 0.999957 | 0.9999934 |
| 0.40 | 1.3357 | 1.007280 | 0.998610 | 0.999159 | 0.999666 |
| 0.60 | 1.0074 | 1.030821 | 0.993609 | 0.995074 | 0.997062 |
| 0.70 | 0.9232 | 1.050143 | 0.989116 | 0.991222 | not run |
An ellipsoid also works on the tested range, slightly better, but 1/r polynomial in t and x is what makes the proof exact.
The level set ψ=2 also stays below 1 at h=.2,.3,.4,.5,.6; no proof attempted.

## Not checked / open

- Not in Lean. The identification (area of a smooth surface) = `weightedPerimeter` is paper only, as Perimeter.lean says itself;
  only ">=" of the surface integral is needed, which is the divergence theorem. For (b) the enclosing set is two disjoint balls.
- Lean route: (b) is the easy half (needs the sphere means). (a) needs a polar divergence theorem plus a degree-134
  polynomial; a lower-degree certificate (split [0,2/5], or several values of c) should be sought first.
- Equal masses only. Unequal masses, three or more holes, and K != 0 are not addressed.
```

## Interval check: two equal holes, explicit surface <= 16 pi M^2 for all 0 < d <= 0.72 M - PROVED (computer-assisted, not Lean)

```text
Files: scripts/interval_two_holes.py (24 s, exit 0; nonzero if a check fails), benchmarks/interval_two_holes.json.

**Statement.** K = 0, psi = 1 + a/|x-c1| + a/|x-c2|, M = 4a, d = |c1-c2|. For every 0 < d <= 0.72 M an explicit
embedded sphere around both punctures has psi^4-area <= 16 pi M^2 (strictly less).

**With M3 (WRITEUP, d >= M/sqrt2 = 0.7071 M, paper proof):** A <= 16 pi M^2 for two EQUAL holes at EVERY
distance d > 0, without Bray's conformal flow. Status: computer-assisted plus paper. Bray (2001) already gives this and
more; only the method is different. Equal masses, two holes only; not the general theorem.

**Setup.** Scale to M = 2, c = d/M, punctures at +-c on the axis. Surface r = R(z) = p0 + p1 z^2 + p2 z^4, z = cos(angle).
Area = 4 pi F(c), F = int_0^1 psi^4 R sqrt(R^2 + (1-z^2) R'^2) dz, and 16 pi M^2 = 64 pi, so the claim is F <= 16.

**Part A, c in [0.05, 0.72], 183 cells in c.** Per cell (midpoint m, half width h): F(c) <= F(m) + h sup|F'|.
F(m): midpoint rule in z (1024 cells) plus interval second-derivative remainder, from Taylor jets. F': interval sum.
Checked too: R > 0 on [0,1], R(1) > c, and that cells join and cover the range.

| d/M range | largest proved area/(16 pi M^2) |
|---|---|
| [0.05, 0.72] | 0.99999991 (at d = 0.05 M) |
| cells meeting [0.3, 0.72] | 0.99973 (near 0.3) |
| last cell, near 0.72 | 0.98444 |

**Part B, c in (0, 0.05].** R = 1 + c^2(-3/8 + 17/16 z^2). By hand:
- F is even in c (R depends on c^2, psi is symmetric), so c^1 and c^3 terms vanish; F(0) = 2^4 = 16.
- c^2 term: the surface moves by O(c^2) from r = 1, which is critical for the area in 1 + 1/r, so no contribution;
  psi changes by c^2 P_2(z)/r^3, whose mean over the sphere is 0. So the c^2 coefficient is 0.
- Taylor with remainder: F(c) = 16 + c^4 F4(t), 0 < t < c. Interval jets: F4 in [-1.519, -0.300] on [0, 0.05]. So F < 16.
- NUMERICAL: F4(0) is about -0.910, i.e. this surface has area/(16 pi M^2) = 1 - 0.0569 (d/M)^4 + ...

**Rounding: rigorous under stated assumptions.** Every + - * / sqrt is IEEE binary64 followed by one outward nextafter;
sums use math.fsum plus one step; no log/exp/trig. Assumes numpy rounds those five to nearest and fsum is correctly
rounded. The coefficients p come from a non-rigorous optimiser; harmless, since any p is allowed.

**Cross-checks.** In the script: r = 1 at c = 0.5 is certified > 16 (F = 16.3252, control rejected); Gauss values lie
in the enclosures; Taylor coefficients at c = 0 enclose (16, 0, 0, 0). Outside it (scratch script, not kept): 40-digit
mpmath quadrature lies inside 3 enclosures, |F'| bounds hold there, 20000 random tests of each interval operation pass.

**Not checked / limits.** Nothing is in Lean: change of variables, Part B hand facts and M3 are on paper, and the code and
numpy are trusted. Unequal masses and N > 2 are not covered. Only upper bounds: the least enclosing area is not computed.

**Possible next step.** Unequal masses: a second parameter (mass ratio), a surface without z -> -z symmetry, and care
as one mass tends to 0. Not attempted.
```
