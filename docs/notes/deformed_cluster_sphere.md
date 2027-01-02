# The O(η⁴) term of the centred sphere, and an l = 2 deformation (paper notes)

Status: derivation on paper, with numerical checks. Nothing here is formalized in Lean. The
claim that a deformed sphere gives area at most `16 π M²` is **not** proved.

## Setting

Brill–Lindquist punctures `cᵢ` with masses `αᵢ > 0`, `S = ∑ αᵢ = M/2`, centre of mass at `0`
(so `∑ αᵢ cᵢ = 0`), and `hᵢ = |cᵢ|/S ≤ η < 1`. On the sphere `|x| = S`, write `x = S ω`.

## 1. Round sphere: exact expansion

Let `u(x) = 1 + ∑ αᵢ/|x − cᵢ|`. The area ratio of the round sphere of radius `S` is
`A/(16πM²) = (1/64π) ∫ u⁴ dω`. Put `w = u − 2` on the sphere. The mean of `w` is `0`
(mean-value property, since `∑ αᵢ/S = 1`). Then

  `A/(16πM²) = 1 + (1/64π) ∫ (24 w² + 8 w³ + w⁴) dω`.

This was checked numerically to machine precision on 200 random clusters of 3 to 8 holes
(`scripts/` scratch run; the check is not committed).

## 2. Harmonic content of `w`

From the generating function `S/|Sω − c| = ∑_{l≥0} hˡ P_l(ω·ĉ)`, and `∑ αᵢ c_i = 0` killing
the dipole,

  `w = ∑_{l≥2} w_l`,  `w_l = ∑ᵢ (αᵢ/S) hᵢˡ P_l(ω·ĉᵢ)`.

Each `w_l` is a spherical harmonic of degree `l`, and different degrees are orthogonal, so
`∫ w² = ∑_{l≥2} ‖w_l‖²`. Since `‖w_l‖ = O(η^l)`:

* the leading term `∫ w²` is `‖w₂‖² + O(η⁶)`, and `‖w₂‖² = O(η⁴)`;
* the `w³` and `w⁴` terms are `O(η⁶)`.

So the O(η⁴) error of the centred sphere (M8″) is carried **entirely by the l = 2 harmonic**,
with excess `(3/8π) ‖w₂‖²` at leading order. This is the structural fact behind Step 2 of the
task: an l = 2 deformation has a chance to absorb the leading error, and l ≥ 3 harmonics are
`O(η⁶)` and left over.

## 3. Quadratic form of the area functional (derived on paper)

Let the surface be `r = S g(ω)`, `g = 1 + f`. With `u` evaluated at `r`, the area is
`A/S² = ∫ u⁴ g √(g² + |∇f|²) dω`, where `∇` is the unit-sphere gradient.

Write `u = 2 + δ`, with `δ = −f + w₂ + O(f², f w₂, η³)`. The leading `w₂` term comes from the
l = 2 part of `W`, and `W` is evaluated at `g` so it carries a factor `1/g³ ≈ 1 − 3f`. Expanding:

* `u⁴ = 16 − 32f + 32w₂ + 56f² − 144 f w₂ + 24 w₂² + …`;
* `g√(g² + |∇f|²) = 1 + 2f + f² + |∇f|²/2 + …`.

Multiplying and integrating over the sphere (`∫ w₂ = ∫ f w₂`-free terms vanish by orthogonality
where stated):

  `A/S² = 64π + 24 ∫w₂² + 8 ∫(f² + |∇f|²) − 80 ∫ f w₂ + O(η³ f, f², η⁶)`.

Checks:

* the linear terms in `f` cancel (the monopole sphere is stationary);
* the `f²` coefficient `8` matches the second derivative of `(g+1)⁴/g²` at `g = 1`, which is `16`;
* with no deformation, the `w₂²` coefficient `24` reproduces §1.

On the l = 2 sector `∫|∇f|² = 6 ∫f²`, so the quadratic form is `56 ∫f²`. The l = 1 sector has
quadratic coefficient `8(1 + 2) = 24` and no linear coupling at this order, so `f₁ = 0` at leading
order.

**Minimiser.** With `f = t w₂`, the correction to `A/(16πM²)` is
`(1/64π)(24 + 56 t² − 80 t) ∫w₂²`. It is minimised at `t = 5/7`, giving

  `A/(16πM²) = 1 − (1/14π) ∫w₂² + O(η⁶)` for `f = (5/7) w₂`.

So the l = 2 deformation does more than cancel the O(η⁴) excess. It turns the leading coefficient
from `+3/(8π)` to `−1/(14π)`. This is the sign change that Step 2 needs, provided the O(η⁶)
terms do not spoil it.

**Numerical check** (`quad.py`, scratch, three random 4 to 6 hole clusters with `η ≈ 0.25`). The
exact ratio minus 1, and the prediction `(1/64π)(24 + 56t² − 80t)∫w₂²`, agree at `t = 0`, `0.5`,
`5/7` and `1`:

| t | exact − 1 (cluster 1) | predicted (cluster 1) |
|---|---|---|
| 0 | 1.174e−4 | 1.157e−4 |
| 0.5 | −8.11e−6 | −9.64e−6 |
| 5/7 | −2.03e−5 | −2.20e−5 |
| 1 | 2.07e−6 | 0 |

Differences are of order the O(η⁶) remainder, about 2% at `t = 0`, and the ordering of the four
values is right for all three clusters. The O(η⁶) error is not controlled here.

## 4. Numerical evidence

the scratch script `deform.py`, 150 random clusters of 3 to 8 holes, `η ∈ [0.05, 0.5]`, optimised over
l = 1, 2 deformations with `|f| ≤ 0.5`, Powell with 600 evaluations per cluster:

| | max `A/16πM²` | mean `A/16πM²` | clusters above 1 |
|---|---|---|---|
| round centred sphere | 1.0034 | 1.0003 | 150 / 150 |
| with l = 1, 2 deformation | 1.0000 | 1.0000 | 8 / 150 |

The deformation removes almost all of the excess, consistent with §2–3. But 8 clusters stay just
above 1, so this does **not** show the bound `≤ 1`. The sample is small and the optimiser may not
have converged.

## Open

1. Control the O(η⁶) remainder, including the `W` corrections at `g ≠ 1`, so the `−1/(14π)`
   coefficient is a proved bound and not only a leading-order statement.
2. Bound the remaining `O(η⁶)` term from l ≥ 3 uniformly over clusters with `η` up to the
   threshold, to see what threshold (beyond `0.19 M`) the argument reaches.
3. Explain the 8 clusters above 1 in §4. The leading coefficient is negative, so they are either
   larger-η cases where O(η⁶) terms matter or optimiser failures.
4. Run the 5000-cluster comparison that Step 3 asks for, with a converged optimiser.

## 5. Size of the remainder (numerical, 5000 clusters)

With `L = −(1/14π) ∫w₂²` the leading prediction and `r = (R_deformed − 1) − L`:

| η | clusters | mean `R − 1` | mean `L` | rms `r` |
|---|---|---|---|---|
| 0.05–0.15 | 1121 | −6.4e−7 | −6.6e−7 | 4.9e−8 |
| 0.15–0.25 | 1105 | −7.0e−6 | −7.8e−6 | 1.3e−6 |
| 0.25–0.35 | 1121 | −2.8e−5 | −3.6e−5 | 1.2e−5 |
| 0.35–0.50 | 1653 | −7.7e−5 | −1.4e−4 | 1.0e−4 |

For η < 0.35, `|r|` scales as η^6.0 (log–log fit), as the O(η⁶) bound predicts. Above η ≈ 0.35 the
remainder is about as large as the leading term, so the expansion does not control the deformed
ratio there. This is why the sweep finds violations only at large η.

This is a numerical observation, not a bound. Proving that `|r| ≤ C η⁶` with an explicit `C`,
and finding the η at which the remainder exceeds the leading term, is still open.

## 6. Explicit bound on the round-sphere remainder (paper, checked numerically)

Let `η = max |cᵢ| / S` and `ε = η² / (1 − η)`. From `|w_l| ≤ η^l` on the sphere (each `|P_l| ≤ 1`
and `∑ αᵢ/S = 1`), and `∑_{l≥2} η^l = ε`:

* `∫(w² − w₂²) = ∑_{l≥3} ‖w_l‖² ≤ 4π η⁶ / (1 − η²)`;
* `|∫ (8w³ + w⁴)| ≤ 4π (8ε³ + ε⁴)`.

Hence, for the round centred sphere (no deformation),

  `−(8ε³ + ε⁴)/16 ≤ A/(16πM²) − 1 − (3/8π)∫w₂² ≤ (1/16) [24 η⁶/(1 − η²) + 8ε³ + ε⁴]`.

So the remainder after the leading `l = 2` term is `O(η⁶)` with an explicit constant. Checked on
the 5000 clusters of the sweep: no violations, and the largest `|remainder| / bound` is `0.047`.

**Not done.** This bounds the round sphere only. The remainder of the deformed sphere (§5) also
includes the `f w` coupling at `g ≠ 1`, the `f³` and `f w₂²` terms, and the l = 1 part. Those terms
have not been bounded, so the deformed sphere has no explicit `O(η⁶)` bound yet.

## 7. Exact expansion of the deformed integrand (symbolic, checked numerically)

Write `u = U + v` on the deformed sphere `r = S(1+f)`, with `U = 1 + 1/g`, `g = 1 + f`,
`v = u − U` (so `v = W_g / g`, where `W_g` is the sum of the harmonics `l ≥ 2`, and `v = w` when
`f = 0`), and `q = |∇f|²`. The integrand of `A/(16π M²) = (1/64π) ∫ u⁴ g √(g² + q) dω` is, with
`f, v ~ η²` and `q ~ η⁴`, by sympy (`expand_def.py`, scratch):

  `16 + 32 v + 8(f² + 2fv + q + 3v²) + 8(−f³ + f²v − 2fq + 3fv² + 2qv + v³) + O(η⁸)`.

The linear term in `f` is absent (the monopole sphere is stationary), and the leading coefficients
reproduce §3: `8f²`, `−80 f w₂` after `v ≈ w₂(1 − 3f)`, and `24 w₂²`.

**Numerical check.** For 300 random clusters, with the test deformation `f = (5/7) w₂`
(`w₂` the `l = 2` projection of `w`):

* the exact area minus the truncated expansion is at most `1.2e−5`, and scales as `η^7.8` for
  `η < 0.35` (expected `η⁸`);
* the exact area minus the leading value `1 − (1/14π)∫w₂²` scales as `η^6.0`.

**Not done.** An explicit bound would need pointwise estimates for `f`, `v` and `q` on the sphere,
and a bound on `∫(v − w)`, which is `O(η⁴)` because `v` depends on `f`. Those estimates have not
been written or checked, so this section gives the structure of the remainder, not a bound with
a constant.

## 8. Pointwise facts for the deformed sphere (proved on paper, checked numerically)

Notation: `pᵢ = αᵢ/S` (so `∑ pᵢ = 1`), `hᵢ = |cᵢ|/S`, `η = max hᵢ`, `ĉᵢ = cᵢ/|cᵢ|`.

* **Exact `l = 2` part.** For each `l`, `P_l(n·ĉᵢ)` is a degree-`l` spherical harmonic, and the
  degree-`l` part of `w` is `∑ᵢ pᵢ hᵢ^l P_l(n·ĉᵢ)`. Hence
  `w₂ = ∑ᵢ pᵢ hᵢ² P₂(n·ĉᵢ)` exactly.
* **Pointwise bounds.** `|P₂| ≤ 1` gives `|w₂| ≤ ∑ pᵢ hᵢ² ≤ η²`. Since `|∇P₂(n·ĉ)| = 3|n·ĉ| |ĉ − (n·ĉ)n| ≤ 3`,
  `|∇w₂| ≤ 3η²`.
* **The deformation.** For `f = (5/7) w₂`: `|f| ≤ (5/7) η²` and `q = |∇f|² ≤ (15/7)² η⁴`.
* **Exact integral.** `∫w₂² = (4π/5) ∑ᵢⱼ pᵢ pⱼ hᵢ² hⱼ² P₂(ĉᵢ·ĉⱼ)`, and since `P₂ ≤ 1`,
  `∫w₂² ≤ (4π/5) η⁴`.
* **Potential `v`.** With `s = η/g`, `v = ∑ᵢ pᵢ ∑_{l≥2} hᵢ^l g^{−(l+1)} P_l(n·ĉᵢ)`, so
  `|v| ≤ s²/((1 − s) g)` pointwise.
* **Integral of `v`.** Expanding `g^{−(l+1)} = 1 − (l+1) f + O(f²)` and using that `f` is a pure
  `l = 2` harmonic gives `∫v = −3 ∑ᵢ pᵢ hᵢ² ∫ f P₂(n·ĉᵢ) + O(η⁶) = −(15/7) ∫w₂² + O(η⁶)`.
  Checked on 300 clusters: the residual `∫v + (15/7)∫w₂²` scales as `η^6.2`.

Combining with §7, the leading coefficient `−32/7` in `A/(16πM²) = 1 + (1/64π)(−32/7)∫w₂²` is
`200/7 − 480/7 + 80/7 + 24`, from `8∫(f² + q)`, `32∫v`, `16∫fv` and `24∫v²`.

**Still open.** The explicit constant needs bounds for the `O(η⁶)` error in `∫v`, and for the other
integrals `∫fv`, `∫v²` and `∫(f³, f²v, fq, …)`. Each is a product of the bounds above, but the
constants are not yet written out and checked, so no explicit `C η⁶` bound for the deformed sphere
is claimed.

## 9. Explicit bound on the `∫v` remainder (paper, checked numerically)

Let `F₀ = (5/7)η²` and, for an integer `k ≥ 1`,
`M_k(F₀) = max_{|x| ≤ F₀} |(1 + x)^{−k} − 1 + kx| = (1 − F₀)^{−k} − 1 − kF₀`.

For the test deformation `f = (5/7)w₂` we have `|f| ≤ F₀` pointwise (§8), and `v = ∑ᵢ pᵢ ∑_{l≥2} hᵢ^l g^{−(l+1)} P_l(n·ĉᵢ)`.
Write `g^{−k} = 1 − k f + Δ_k` with `|Δ_k| ≤ M_k(F₀)`. Since `∫ P_l = 0` and `∫ f P_l = 0` for
`l ≠ 2`, the `l = 2` term gives exactly `−(15/7) ∫w₂²`, and

  `∫v + (15/7)∫w₂² = ∑ᵢ pᵢ ∑_{l≥2} hᵢ^l ∫ Δ_{l+1} P_l`,

so, using `∑pᵢ = 1`, `|P_l| ≤ 1` and `∫ dω = 4π`:

  **`| ∫v + (15/7)∫w₂² | ≤ 4π ∑_{l≥2} η^l M_{l+1}(F₀)`.**

For small η this is `≤ (4π)(150/49) η⁶ (1 + O(η²))`, about `38.5 η⁶`.

Checked on 386 random clusters with `η < 0.5`: the residual is at most `0.0043`, and the largest
ratio of residual to bound is `0.024`.

**Still missing for the full constant:** explicit bounds for `∫fv`, `∫v²`, the cubic terms of §7,
and the tail of the pointwise expansion. Their structure is the same (products of the bounds in §8
and `M_k`), but they are not yet written out.

## 10. Explicit bounds on the `∫fv` and `∫v²` remainders (paper, checked numerically)

Notation: `w = v|_{f=0} = ∑ᵢ pᵢ ∑_{l≥2} hᵢ^l P_l(n·ĉᵢ)`, `r = v − w`, `ε_w = η²/(1−η)`, and

  `ρ₁ = F₀ ∑_{l≥2} η^l (l+1)(1 − F₀)^{−(l+2)}`, `F₀ = (5/7)η²`.

**Pointwise bound on `r`.** Since `|(1+x)^{−k} − 1| ≤ k|x|(1 − |x|)^{−k−1}`, and `|f| ≤ F₀`,
`|r| ≤ ρ₁`. Also `|w| ≤ ε_w` and `|w₂| ≤ η²`.

**`∫fv`.** With `f = (5/7)w₂` and `∫ w₂ w = ∫ w₂²` (orthogonality of degrees), the exact identity

  `∫fv − (5/7)∫w₂² = (5/7) ∫ w₂ r`,  so  `|∫fv − (5/7)∫w₂²| ≤ (5/7)·4π η² ρ₁`.

For small η this is about `19.2 η⁶`.

**`∫v²`.** `∫v² = ∫w² + 2∫w r + ∫r²`, and `∫w² − ∫w₂² = ∑_{l≥3}‖w_l‖² ∈ [0, 4π η⁶/(1 − η²)]`, so

  `|∫v² − ∫w₂²| ≤ 4π [η⁶/(1 − η²) + 2 ε_w ρ₁ + ρ₁²]`.

For small η this is about `4π (37/7) η⁶ ≈ 66.4 η⁶`.

Checked on 386 random clusters with `η < 0.5`: the largest ratio of the actual error to the bound was
`0.016` for `∫fv` and `0.012` for `∫v²`.

**Still missing:** the cubic terms of §7 and the tail of the pointwise expansion. The `∫f²` and `∫q`
terms are exact (`∫f² = (25/49)∫w₂²`, `∫q = 6∫f²`), so they need no remainder.

## 11. Cubic terms, and the tail (explicit bound for the cubic; tail empirical only)

**Cubic terms.** Let `F₀ = (5/7)η²`, `Q₀ = (15/7)² η⁴`, and `V = s₀² / ((1 − s₀)(1 − F₀))` with
`s₀ = η/(1 − F₀)`. Pointwise, `|f| ≤ F₀`, `q ≤ Q₀` and `|v| ≤ V` (from §8, since `g ≥ 1 − F₀`).
The cubic part of §7 contributes to `A/(16πM²)` at most

  `(1/2) [F₀³ + F₀²V + 2F₀Q₀ + 3F₀V² + 2Q₀V + V³]`,

which for small η is about `9.9 η⁶`. This is rigorous given the pointwise bounds; the four
sup bounds were asserted on every test cluster.

Checked on 390 random clusters with `η < 0.5`: the largest ratio of the actual cubic contribution to
this bound was `0.0071`.

**Tail.** The integrand differs from the polynomial through `t⁶` (§7) by terms of weight `≥ η⁸`. On
300 clusters the error scales as `η^7.8` (§7). **I have not derived an explicit constant for it**, so
the deformed sphere still has no complete `C η⁶` bound. Finishing it needs a Taylor remainder
estimate for `(1 + 1/g + v)⁴ g √(g² + q)` in the variables `(f, v, q)` on the box above.

## 12. Tail (Cauchy estimate), assembled remainder, and an obstruction

**Tail.** Put `s = 1` in the scaled form `F(s) = (1 + 1/g_s + s v)⁴ g_s √(g_s² + s² q)` with
`g_s = 1 + s f`. The tail is `F(1) − P₃(1)`, where `P₃` is the polynomial of §7 in `s`. By Taylor's
theorem `|F(1) − P₃(1)| ≤ sup_{[0,1]} |F⁽⁴⁾| / 4!`, and by Cauchy's estimate on a disk of radius
`ρ = 0.2/η²` centred at each point of `[0, 1]`, `|F⁽⁴⁾| / 4! ≤ M / ρ⁴`, where
`M = sup_{|s| ≤ 1 + ρ} |F(s)|`. The disk stays away from the poles (`|sf| ≤ 1/2`) and the branch
points (`|s² q| < 1/4`) provided `(1 + ρ)² Q₀ < 1/4`. That holds for `η ≲ 0.15`.

So the tail contributes at most `(1/16) M / ρ⁴ = O(η⁸)` to `R`, with a large constant (`M` is of
order 10²). Numerically, on random points in the box, the tail is at most `0.8%` of `M/ρ⁴`.

**Assembled remainder (for the test deformation `f = (5/7)w₂`).** Using §9–11, with
`E_v = ∫v + (15/7)∫w₂²`, `E_fv = ∫fv − (5/7)∫w₂²`, `E_vv = ∫v² − ∫w₂²`:

  `R − 1 + (1/14π)∫w₂² = (1/64π)[32 E_v + 16 E_fv + 24 E_vv] + (cubic) + (tail)`,

with `|E_v| ≤ 38.5 η⁶`, `|E_fv| ≤ 19.2 η⁶`, `|E_vv| ≤ 66.4 η⁶` (small η), cubic `≤ 9.9 η⁶`. So

  **`|R − 1 + (1/14π)∫w₂²| ≤ 25.5 η⁶ + O(η⁸)`** (small η; the tail constant is the crude one above).

This is the explicit form of the bound in §7. It is a theorem on paper, with a numerical check on
the pieces, not a Lean result.

**Obstruction.** The bound gives `R ≤ 1` only when `(1/14π)∫w₂² ≥ 25.5 η⁶ + O(η⁸)`. A configuration
with `w₂ = 0` has no quadrupole to act on, and then the round excess is positive at order `η⁶`
and the l ≤ 2 deformation cannot remove it. A regular tetrahedron of equal masses is such a case:
`∫w₂² ≈ 10⁻³³` (machine zero), and `R_round − 1 ≈ 0.12 η⁶` (`1.2e−7` at `η = 0.1`, `9.0e−5` at
`η = 0.3`). So the l = 1, 2 deformed sphere does **not** give `A ≤ 16πM²` for all clusters within
`η` of the centre of mass, even at small `η`. The l = 2 deformation only removes the O(η⁴) error
where the quadrupole is nonzero. Removing the O(η⁶) error would need l = 3 (octupole) terms, which
are not in this note.

## 13. Does an l = 3 deformation remove the tetrahedron's η⁶ excess? (numerical)

Regular tetrahedron, equal masses, vertices at distance `η S` from the centre of mass. The deformation
is a general polynomial of degree 1 to 3 on the sphere with the mean removed (so it spans `l ≤ 3`),
optimised with BFGS on `R(f)` from several starts, with `|f| ≤ 0.4`:

| η | round `R − 1` | best deformed `R − 1` | `η⁶` |
|---|---|---|---|
| 0.1 | +1.2e−7 | −3.0e−8 | 1.0e−6 |
| 0.2 | +7.7e−6 | −1.8e−6 | 6.4e−5 |
| 0.3 | +9.0e−5 | −2.0e−5 | 7.3e−4 |
| 0.4 | +5.2e−4 | −1.0e−4 | 4.1e−3 |

At `η = 0.3` the optimum has `max|f| = 0.008`, and its energy in degrees `≤ 2` is `2.5e−12` of the
total, so it is purely l = 3.

**What this shows.** For this configuration, adding an l = 3 deformation turns the positive η⁶ excess
into a deficit, so `R ≤ 1` holds. The l ≤ 2 deformation could not do this (§12).

**What it does not show.** One configuration, one local optimiser, and numerical values only. It does
not prove a bound for all clusters, and it does not give the constant. Such a bound would need the
l = 3 analogue of §3 (the quadratic form on l = 3, the coupling to the octupole part of `w`, and the
sign of the result), which is not derived here.

## 14. l ≤ 3 deformation over the 5000-cluster sample (numerical)

`scripts/cluster_l3_sweep.py` optimises the area ratio over all degree 1 to 3 deformations (15
orthonormal functions, `l = 1, 2, 3`), from the round sphere, with batched Newton, the analytic
gradient, the leading-order Hessian and backtracking. Same clusters as the l ≤ 2 sweep.

| | round | l ≤ 2 | l ≤ 3 |
|---|---|---|---|
| clusters with `R > 1` | 5000 (all) | 295 (5.9%) | **0** |
| max `R` | 1.0082 | 1.00047 | 1 − 2.9e−9 |

Converged (`|∇|∞ < 1e−9`) for all clusters, median 5 Newton iterations, `max|f| = 0.11`. The
l ≤ 3 result is never above the l ≤ 2 result, as expected since the l ≤ 3 basis contains l ≤ 2. On
a 48 × 96 grid, 200 clusters agree with the 24 × 48 grid to `7e−15`.

**What this shows.** Over this random sample, with η up to 0.5, an optimised l ≤ 3 deformed sphere
gives `A ≤ 16πM²` for every cluster. The largest margin is tiny (`−2.9e−9`) and occurs at small η,
where the excess itself is O(η⁶).

**What it does not show.** The sample is random, not adversarial; the optimiser is local and started
at the round sphere; and the result is numerical, not a proof. No explicit constant is derived for
the l = 3 case, so this is evidence for the statement, not a theorem.

## 15. Quadratic form for a degree-`l` deformation (derived on paper, checked on the tetrahedron)

Take `w = ∑_{l≥2} w_l` (degree-`l` parts, as in §2), and a deformation `f = ∑_{l≥1} f_l`. From the
expansion of §7, the terms that matter at this order are:

* `8∫f²` and `8∫|∇f|²`. For a degree-`l` harmonic `∫|∇f_l|² = l(l+1)∫f_l²`, so the diagonal
  quadratic term is `Q_l = 8(1 + l(l+1)) ∫f_l² = 8(l² + l + 1) ∫f_l²`;
* the linear coupling. `32 v` and `16 f v` with `v = ∑ pᵢ ∑_l hᵢ^l g^{−(l+1)} P_l`. Expanding
  `g^{−(l+1)} = 1 − (l+1) f + …` gives `−32(l+1) f w_l` from `32 v`, and `16 f w` from `16 f v`. The
  total coefficient of `∫ f w_l` is `c_l = 16 (2l + 1)`.

So, to leading order in `η`,

  `A/(16πM²) − 1 = (1/64π) ∫ [24 w² + ∑_l (8(l² + l + 1) f_l² − 16(2l+1) f_l w_l)] + …`

The terms in `f_l` and `w_m` decouple by degree (harmonics of different `l` are orthogonal), so each
`f_l` is optimised separately. With `f_l = t w_l`, the minimum over `t` is at `t = (2l+1)/(l²+l+1)`,
giving the coefficient

  `24 − 8(2l+1)²/(l² + l + 1) = −8 (l + 2)(l − 1)/(l² + l + 1)`.

Hence the leading correction from a degree-`l` term is

  **`−(l + 2)(l − 1) / (8π (l² + l + 1)) · ∫w_l²`**, with `f_l = (2l+1)/(l²+l+1) · w_l` at the optimum.

**Checks.**

* `l = 2`: `−1/(14π) ∫w₂²`, as in §3 (coupling `80 = 16·5`, `Q₂ = 56`, optimum `f = (5/7)w₂`).
* `l = 1`: coefficient `0`. This is the translation mode, which a deformation can absorb at no cost,
  as it should be.
* `l = 3`: `−(5/(52π)) ∫w₃²`, with coupling `112`, `Q₃ = 104` and optimum `f = (7/13) w₃`.
* **Tetrahedron.** Here `w₂ = 0`, and the round excess is `(24/64π)∫w₃²`, so `∫w₃² ≈ 1.0 η⁶`
  (from `R − 1 = 1.195e−7` at `η = 0.1`). The predicted correction is `−(5/52π)·1.0 η⁶ ≈ −0.0306 η⁶`,
  i.e. `−3.06e−8` at `η = 0.1`. The optimised sweep in §13 gave `−3.01e−8`, a 1.6% difference,
  and `−0.027 η⁶` at `η = 0.3` against the predicted `−0.031 η⁶`.

**Consequence.** Every degree `l ≥ 2` has a negative leading coefficient, and only `l = 1` is neutral.
So a deformation can always lower the leading `η⁶` excess if some `w_l` with `l ≥ 2` is nonzero.
This matches §14 and explains why l ≤ 3 was enough for the sample. It is still leading order only:
the O(η⁸) terms, and the coupling between different `l` at higher order, are not controlled here.

## 16. General higher-order error bound for a degree-`l` deformation

Test deformation: `f = ∑_{l} t_l w_l` with `|t_l| ≤ 1` (for example the leading-order optimum
`t_l = (2l+1)/(l²+l+1)`). Let `ε = η²/(1−η)`, so that `|w_l| ≤ η^l` and `|f| ≤ F₀ := ε`. Define
`Gq = ∑_{l≥2} (l(l+1)/2) η^l` (so `|∇f| ≤ Gq`), `Q₀ = Gq²`, `s₀ = η/(1−F₀)`,
`V = s₀²/((1−s₀)(1−F₀))`, and `ρ = F₀ ∑_{l≥2} η^l (l+1)(1−F₀)^{−(l+2)}`, and
`M_k(F₀) = (1−F₀)^{−k} − 1 − kF₀`. Then, with the exact quadratic model

  `L = (1/64π) [24∫w² + ∑_l (8(l²+l+1) t_l² − 16(2l+1) t_l) ∫w_l²]`,

  **`| R(f) − 1 − L | ≤ (1/64π) [ 32·4π ∑_{l≥2} η^l M_{l+1}(F₀) + 16·4π F₀ ρ + 24·4π (2ε ρ + ρ²) ]`**
  **`+ (1/2) [F₀³ + F₀²V + 2F₀Q₀ + 3F₀V² + 2Q₀V + V³] + (tail)`.**

Where the pieces come from:

* `∫v = −∑_l (l+1)∫f w_l + ∑_l ∫Δ_{l+1} w_l` is exact, with `g^{−k} = 1 − kf + Δ_k`, `|Δ_k| ≤ M_k(F₀)`
  (generalises §9);
* `∫fv` differs from `∫fw` by `∫f r`, with `|r| ≤ ρ` (generalises §10);
* `∫v²` differs from `∫w²` by `2∫wr + ∫r²` (generalises §10);
* the cubic terms are bounded as in §11, with the general `F₀`, `V`, `Q₀`;
* the tail is the Cauchy estimate of §12, valid for `η ≲ 0.15` under the same branch-point condition.

The quadratic model is exact in its `f`-dependence, because `∫f²`, `∫|∇f|²` and `∫f w_l` are
orthogonal sums over the degrees.

**Numerical check.** For 120 random clusters with `η ∈ [0.05, 0.15]`, and the test deformation with
`l = 2, 3` and `t = (5/7, 7/13)`, the non-tail bound holds, with the worst ratio of error to bound
equal to `1e−4`. The margin is very large, so these constants are loose, and the check says little
about their sharpness. The tail is not included in the check.

**Status.** This is a paper bound with explicit constants, the structure is checked numerically for
`l = 2, 3`, and the tail is still the crude Cauchy bound of §12. Nothing here is formalized.

## 17. Tightened constants for §16

Three changes, all still rigorous:

1. **The test coefficients enter.** For `f = ∑_{l∈S} t_l w_l`, use `F₀ = ∑_{l∈S} |t_l| η^l` and
   `Gq = ∑_{l∈S} |t_l| (l(l+1)/2) η^l`, instead of the `l`-free sums `η²/(1−η)` and
   `∑_{l≥2}(l(l+1)/2)η^l`. Here `S` is the set of modes that `f` actually contains.
2. **Cauchy–Schwarz with the addition theorem.** `∫|w_l| ≤ (4π / √(2l+1)) η^l`, from
   `∫ w_l² = (4π/(2l+1)) ∑ᵢⱼ pᵢ pⱼ hᵢ^l hⱼ^l P_l(ĉᵢ·ĉⱼ) ≤ (4π/(2l+1)) η^{2l}`. This replaces
   `4π η^l` in the `∫v` remainder.
3. The `∫fv`, `∫v²`, cubic and tail pieces keep their §16 form, with the new `F₀`, `Gq`.

With `t = (5/7, 7/13)`, the bound is, for small η, about **29 η⁶**, against **70 η⁶** before
(at `η = 0.1`, the average over 60 random clusters).

**Check.** At `η = 0.1`, 60 random clusters, the largest `|error| / η⁶` is `0.0047`, and the largest
ratio of error to the new bound is `1.7e−4`. So the bound is still about 6000 times the actual error.

**Where the slack remains.** Almost all of it is in sup-norm steps: `|Δ_k| ≤ M_k`, `|r| ≤ ρ` and
`|v| ≤ V` are each taken as a pointwise maximum, and the cubic terms multiply these maxima together.
Sharper constants would need `L²` estimates on the products, using the exact norms
`‖w_l‖₂`, which I have not done. I stopped here because further gains are of the same kind as the
ones above, and the remaining gap is not an error in the derivation.

## 18. L² estimates for the cubic terms

With `‖w_l‖₂² ≤ (4π/(2l+1)) η^{2l}` (addition theorem and `|P_l| ≤ 1`), set
`‖f‖₂² ≤ ∑_{l∈S} t_l² (4π/(2l+1)) η^{2l}`, `‖w‖₂² ≤ ∑_{l≥2} (4π/(2l+1)) η^{2l}`, and
`‖v‖₂ ≤ ‖w‖₂ + √(4π) ρ`. Then, with `‖f‖_∞ ≤ F₀` and `q ≤ Gq²`:

* `∫f³ ≤ F₀ ‖f‖₂²`, `∫f²v ≤ F₀ ‖f‖₂ ‖v‖₂`, `∫fv² ≤ F₀ ‖v‖₂²`;
* `∫fq ≤ Gq² √(4π) ‖f‖₂`, `∫qv ≤ Gq² √(4π) ‖v‖₂`, `∫v³ ≤ V ‖v‖₂²`.

The cubic contribution to `R` is `(1/8π) ×` the sum of these, with the multiplicities `1, 1, 2, 3, 2, 1`
from §7. The `∫v`, `∫fv` and `∫v²` pieces are as in §17.

**Result.** At `η = 0.1`, 60 random clusters, `t = (5/7, 7/13)`: the bound is about **20.1 η⁶** (was
28.9 with sup norms, and 70 before §17). The largest `|error| / η⁶` is `0.0047`, and the largest
ratio of error to bound is `2.4e−4`.

**Remaining slack.** The `∫v` remainder still uses the sup bound `M_k(F₀)` on `Δ_k`, and the `∫fv`, `∫v²`
pieces use the sup bound `ρ` on `r`. These are now the dominant terms. Replacing them would need
`L²` bounds on `Δ_k` and `r`, which is the next tightening if it is needed.

## 19. Final L² bounds for the `∫v`, `∫fv` and `∫v²` remainders

* `∫v` remainder. `∫v = −∑(l+1)∫f w_l + ∑_l ∫Δ_{l+1} w_l` exactly. Using the second-order
  Taylor bound `|Δ_k| ≤ (k(k+1)/2) (1 − F₀)^{−(k+2)} f²` and `‖f²‖₂ ≤ F₀ ‖f‖₂`,
  `|∫Δ_{l+1} w_l| ≤ (l+1)(l+2)/2 · (1−F₀)^{−(l+3)} F₀ ‖f‖₂ · ‖w_l‖₂`.
* `∫fv` remainder. `∫fv − ∫fw = ∫f r` with `r = v − w`, and `|∫f r| ≤ ‖f‖₂ ‖r‖₂`, where
  `‖r‖₂ ≤ ∑_{l≥2} (l+1) F₀ (1−F₀)^{−(l+2)} ‖w_l‖₂`.
* `∫v²` remainder. `∫v² − ∫w² = 2∫wr + ∫r²`, so `|·| ≤ 2‖w‖₂‖r‖₂ + ‖r‖₂²`.

Here `‖w_l‖₂ ≤ √(4π/(2l+1)) η^l` and `‖f‖₂ ≤ (∑ t_l² (4π/(2l+1)) η^{2l})^{1/2}`. The cubic terms are
as in §18, with `‖v‖₂ ≤ ‖w‖₂ + ‖r‖₂`. The final bound is

  `(1/64π)[32 E_v + 16 ‖f‖₂‖r‖₂ + 24(2‖w‖₂‖r‖₂ + ‖r‖₂²)] + (1/8π)·[cubic L² terms]`.

**Result.** For `t = (5/7, 7/13)` and the 60 random clusters at `η = 0.1`: the bound is about **8.7 η⁶**
(from 20.1 in §18, and 70 in §16). The actual error is at most `0.0047 η⁶`, so the largest
error-to-bound ratio is `5.5e−4`. The bound was also evaluated at `η = 0.05` (7.7 η⁶) and
`η = 0.15` (10.4 η⁶).

**What is left.** About a 2000-fold gap between the bound and the actual error. The remaining loss
is in the pointwise `V` bound for `|v|`, which the cubic term `∫v³` still uses, and in the crude
`(1−F₀)` factors. Those are the next candidates, but each is a smaller gain than the last, so this
is where the tightening stops.
