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

## 3. Deformed sphere (linearised, on paper)

Let the surface be `r = S(1 + f(ω))` with `f` in span{l=1, l=2}. To first order in `f` and in
`w`, the area integrand `r√(r² + |∇r|²) u⁴` at `r = S(1+f)` gives:

* the monopole part is stationary: the linear-in-`f` terms from `r√(…)` and from
  `u(S(1+f)) ≈ 2 + w − f` cancel at order `w⁰`;
* the linear coupling between `f` and `w` is of order `16 ∫ w f` (with `S²` factored out);
* the quadratic form in `f` is the second variation of the monopole area. Its sign is not
  checked here.

If the quadratic form is positive on l = 2, minimising over `f` gives a reduction of order
`‖w₂‖²`, which is the size of the leading error. The exact constant, and the check that the l = 1
part does not spoil it, are **not derived** in these notes.

## 4. Numerical evidence

`scratch deform.py`, 150 random clusters of 3 to 8 holes, `η ∈ [0.05, 0.5]`, optimised over
l = 1, 2 deformations with `|f| ≤ 0.5`, Powell with 600 evaluations per cluster:

| | max `A/16πM²` | mean `A/16πM²` | clusters above 1 |
|---|---|---|---|
| round centred sphere | 1.0034 | 1.0003 | 150 / 150 |
| with l = 1, 2 deformation | 1.0000 | 1.0000 | 8 / 150 |

The deformation removes almost all of the excess, consistent with §2–3. But 8 clusters stay just
above 1, so this does **not** show the bound `≤ 1`. The sample is small and the optimiser may not
have converged.

## Open

1. Derive the quadratic form and coupling constant explicitly, and check the sign of the second
   variation on l = 2.
2. Bound the remaining `O(η⁶)` term from l ≥ 3 uniformly over clusters with `η` up to the
   threshold, to see what threshold (beyond `0.19 M`) the argument reaches.
3. Run the 5000-cluster comparison that Step 3 asks for, with a converged optimiser.
