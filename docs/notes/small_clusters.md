> Working note, written and then checked by separate AI agents. Computer-assisted, `scripts/small_diameter_certificate.py`. Not in Lean. The checker corrected a power of S and one estimate in step 4; the table in step 6 is from before that correction, and the corrected margins are 3.948 (0.25), 0.731 (0.37), 0.148 (0.38) and, for two holes, 4.31 (0.25), 0.341 (0.48).
> Time-symmetric data ($K = 0$), where Bray's theorem (2001) already gives the sharp inequality.
> No claim of novelty. "Area" is the least area enclosing the punctures, not the horizon area.

## Small diameter: sharp A <= 16 pi M^2 for all n and all masses when delta <= 0.19 M - PROVED (computer-assisted: interval arithmetic)

```text
Setting: K=0, psi = 1 + sum a_i/|x-c_i|, S = sum a_i = 1 (scale), M = 2, 16 pi M^2 = 64 pi, delta = max|c_i-c_j|,
origin at the centre of mass sum a_i c_i = 0. Bray (2001) has the inequality in general; this is an elementary proof.

**Theorem.** If delta <= 0.38 S = 0.19 M (any n, any masses), the sphere-like surface below encloses all punctures and has
area < 16 pi M^2 (n>=2). For n = 2, delta <= 0.48 S = 0.24 M suffices. Quantitatively, with C0 = trace-free part of
sum a_i c_i(x)c_i:  **A <= 16 pi M^2 [1 - k |C0|^2/S^6]**, k = 0.0739 for delta <= 0.25 S (k -> 3/35 = 0.0857 as delta -> 0).
Status: reduction below is pencil; the final finite inequality was checked with mpmath.iv (scripts/small_diameter_certificate.py). Not in Lean.

## Proof

1. *Surface.* H_l(w) = sum_i a_i|c_i|^l P_l(w.c_i/|c_i|), so psi = 1 + 1/r + sum_{l>=2} H_l r^{-l-1} (no l=1 term by centring).
   Take r = e^w with  **w = sum_{l>=2} r_l H_l,  r_l = (2l+1)/(l^2+l+1)**. (All l, not only l=2: then the gain is definite in every
   mode, and nothing breaks when the quadrupole vanishes.) With F = 2cosh(w/2) + sum_l e^{-(l+1/2)w} H_l, g = |grad w|^2,
   Area = int_{S^2} F^4 sqrt(1+g) <= int F^4 (1+g/2).
2. *Quadratic part.* Linear term integrates to 0. Mode l gives 8(1+l(l+1))w_l^2 - 32(l+1/2)w_l H_l + 24H_l^2, minimised exactly by
   w_l = r_l H_l, with value **-q_l |H_l|^2, q_l = 8 - 24/(l^2+l+1) >= q_2 = 32/7** (|.| = L^2(S^2)). l=1 would give q=0 (translation).
3. *Cubic part.* Using int H g = -1/2 int w^2 LH + int H w Lw (L=-Laplacian) and (L+1)w = 2 sum(l+1/2)H_l, it is exactly
   **8 sum_l int H_l (H - l w)(H - (l+1) w)**, H = sum H_l. (Checked numerically against a Taylor fit: 0.1992512 both.)
   In mode k the factors are u=1-l r_k, v=1-(l+1)r_k; for l=k=2, |uv| = 24/49. Bound: 8 sum_l mu_l sum_k (t_l u^2+v^2/t_l)/2 |H_k|^2,
   t_l = (5(l+1)/7-1)/(5l/7-1), mu_l = sum a_i|c_i|^l >= sup|H_l|.
4. *Order >= 4.* W = sup|w| <= sum r_l mu_l, eta = sum mu_l, K_p(W) = sum (l+1/2)^p e^{(l+1/2)W} mu_l, ch = cosh(W/2),
   b = W/4+K_1(0), c = W^2 ch/192 + K_2(W)/2, c4 = W^2 ch/192 + W K_3(W)/6, beta = b+Wc, E = eta+W beta. Taylor remainders give
   F-2 = H + e2 + e3, |e2|<=b|w|, |e3|<=c w^2, order>=4 part of F <= c4 w^2, |F-2|<=E. Hence the order>=4 part of the integrand is at most
   w^2[32c4 + 24(b^2+2 eta c+2bWc+W^2c^2) + 8(3 eta beta^2+W beta^3) + E^2 beta^2] + |H||w|[24 eta beta+2E^2 beta] + E^2 H^2
   + (g/2)[32W beta+24E^2+8E^3+E^4], with int |H||w| <= r_2 |H|^2, |w_k| = r_k|H_k|, |grad w_k|^2 = k(k+1) r_k^2|H_k|^2 (< 4|H_k|^2).
   Every error is thus (small) x sum_k|H_k|^2, so no lower bound on the quadrupole is needed.
5. *Moments.* mu_2 <= (3/8) delta^2 (Jung's theorem: variance <= circumradius^2). sum_i a_i|c_j-c_i|^2 = |c_j|^2+mu_2 <= delta^2, so
   |c_j|^2 <= delta^2-mu_2 and with v = mu_2/delta^2 in (0,3/8]: mu_l <= v(1-v)^{(l-2)/2} delta^l.
   n=2, masses a,1-a: mu_l = a(1-a)((1-a)^{l-1}+a^{l-1}) delta^l.
6. *Certificate.* Area <= 64 pi - sum_k m_k|H_k|^2. Interval arithmetic over a cover of v (or a), l<=30 plus geometric tail,
   k<20 plus a uniform bound for k>=20; the enclosure max|c_i| < e^{-W} is asserted. Bounds increase with delta, so the value at delta0
   covers all delta<=delta0. Worst mode is always k=2. Lower bound of min m_k (limit 32/7 = 4.571):

   | delta/S | 0.1 | 0.25 | 0.37 | 0.38 | 0.39 | 0.47 | 0.48 | 0.50 |
   |---|---|---|---|---|---|---|---|---|
   | any n | 4.544 | 3.942 | 0.668 | **0.072** | -0.61 (fails) | fails | fails | fails |
   | n=2 | 4.556 | 4.299 | 3.257 | 3.091 | 2.907 | 1.011 | **0.619** | -1.06 (fails) |

   One cell with no splitting of v already gives m >= 3.81 at 0.25 and 2.80 at 0.30.
7. *Strict, explicit.* |H_2|^2 = (6 pi/5)|C0|^2, so k = m (6 pi/5)/(64 pi) = 3m/160. H=0 would force psi = 1+1/r, i.e. n=1.

## Numerical checks (direct quadrature of the true area; 250 random n=2..6 configurations at delta<=0.37, 120 above)

min (64 pi - Area)/|H|^2: 4.569 (0.1), 4.547 (0.25), 4.500 (0.37), 4.214 (0.6), 3.225 (0.8); all above the certified bounds.
At delta = 1.0 S some samples have Area > 64 pi: FAILED for this surface there. Equal pair: works at 1.0 S (2.07), fails at 1.2 S (-0.61).
Regular tetrahedron (quadrupole 0): 6.15 = q_3, so the octupole supplies the gain.

## Limits and what is open

- The gap 0.19 M < delta and min distance < M/sqrt2 is NOT covered. The obstruction to 0.38 is the crude order>=4 bound, not the surface:
  NUMERICAL, the same surface works to at least 0.8 S in all samples. Keeping the signed quartic (for a pair l,m it contains
  12(l+m+1)^2w^2 - 12(l+m+1)wH + H^2) should raise delta0; not done.
- CONJECTURE (not proved): A = 16 pi M^2[1 - (3/35)|C0|^2/S^6 + higher order]; only the upper bound is proved.
- The area is the classical smooth area; its equality with `weightedPerimeter` in Perimeter.lean is the usual divergence theorem, not
  formalised. mpmath.iv is trusted. The literature was not searched for an earlier version.
- Lean route: needs L^2 orthogonality of spherical harmonics, so it is not a quick formalisation.
```
