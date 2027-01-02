# Three equal holes on a line, 0.25 M to 0.61 M

Status of the case of three equal masses on a line, with centre of mass at the origin and
spacing `d` (in units of M; the holes sit at 0 and ±2·(d/M)·S with S = M/2). Every ratio is
sqrt(A/16πM²), so the target is ≤ 1.

## Two families

**(1) Separate round spheres, one per hole** (centred on each hole, radius chosen by 1-D
minimisation). Certified with `mpmath.iv` (cells uniform in cos θ and φ, 200 × 64 per sphere),
hole positions as intervals over boxes of width 0.005 in d/M:

- boxes cover d/M ∈ [0.390, 0.610]; worst box bound 0.98192 (at 0.400–0.405)
- point bounds: 0.36 → 1.0273, 0.37 → 1.0150, 0.38 → 1.0034 (the family fails below ≈0.385)

**(2) One star-shaped surface about the centre of mass**, r = exp(Σ k_lm Y_lm), real harmonics
with the scipy phase convention. Numerical only (float, SLSQP, the enclosure checked on each
hole direction). Fine-grid values:

| d/M | deg 4 | deg 6 | deg 8 |
|---|---|---|---|
| 0.25 | 0.999227 | 0.999227 | 0.999227 |
| 0.30 | 0.998401 | 0.998401 | 0.998401 |
| 0.35 | 0.997025 | 0.997025 | 0.997025 |
| 0.39 | 0.995364 | 0.995364 | 0.995361 |
| 0.45 | 0.991470 | 0.991468 | 0.991437 |

The family fails above about 0.55 M, so it is only needed for d/M ≤ 0.39.

## What is still open

- **0.25 ≤ d/M ≤ 0.39 has no rigorous bound.** Family (2) is numerical only.
  - Plain interval arithmetic (`python-flint` arb) on the degree-4 integrand: the width shrinks
    only linearly with the cell size, so it would need about 10⁹ cells. Not feasible.
  - A centred (midpoint) form needs second-derivative bounds over each cell, which are not yet
    derived. Estimated error per point ≈ (area)·h²·sup|∇²G|/24; for a margin of ~10⁻³ in the
    squared ratio that needs h ≈ 0.002 rad.
  - A Bernstein or Taylor-model form is the natural next step, but needs rigorous models for
    exp, sqrt, reciprocal and sin θ division, which are not yet built.
- **Polar caps.** Cells were cut at θ = θ₀ in the interval runs; the caps need a separate bound.
- **Union step.** The bound on the least enclosing area from these surfaces is on paper only.
  Lean has none of it. The cut-off for the union is the pointwise maximum of the per-hole
  cut-offs, with energy at most the sum of the energies.
- **Scope.** Three equal collinear holes only; unequal masses, non-collinear positions and other
  hole numbers are not covered.

## Reproduce

Scratch scripts (not committed): `gap3.py` (setup), `gap3c.py` (enclosure-constrained SLSQP),
`gap3fine.py`, `gap3part.py` (partition values), `cert_sep.py` (float sphere bound),
`cert_iv.py` and `cert_box.py` (interval sphere certificates), `cert_single.py` and
`run_deg4.py` (arb single-surface attempt).

## The union step (on paper)

Let Σ_i be a closed surface that encloses hole i, with region Ω_i, and let U = ∪Ω_i. Then:

1. U contains every hole, and ∂U ⊂ ∪_i Σ_i. So the boundary of U is admissible for the least
   enclosing area, and its area is at most Σ_i Area(Σ_i). This is the elementary step; it needs
   only that the boundary of a finite union lies in the union of the boundaries.
2. For the capacity formulation used in the repo (`enclosingCapacity`, an infimum over Lipschitz
   cut-offs f with f = 1 near each hole), take the pointwise maximum f = max_i f_i of per-hole
   cut-offs. Then f = 1 near every hole, and |∇f| ≤ max_i |∇f_i| ≤ Σ_i |∇f_i| almost everywhere,
   so the energy ∫ψ⁴|∇f| is at most Σ_i of the per-hole energies.
3. Per-hole energies: for a cut-off that ramps from 1 to 0 across a thin shell about Σ_i, the
   energy tends to ∫_{Σ_i} ψ⁴ dA as the shell narrows. This limit is the step not yet written
   down; it is needed to turn the sphere areas into energies.

Numerically the sum of the three sphere areas is the quantity certified in the boxes above, so
step 1 gives the bound for 0.39 ≤ d/M ≤ 0.61 once step 3 is in place.

## Step 3: the narrowing-ramp limit (on paper, with a numerical check)

For a sphere Σ of radius R about c, let f_ε = 1 inside |x−c| ≤ R, f_ε = 0 outside |x−c| ≥ R+ε,
and linear in between. Then |∇f_ε| = 1/ε on the shell, and by polar coordinates about c

    ∫ψ⁴|∇f_ε| = (1/ε) ∫_R^{R+ε} ρ² ∫_{S²} ψ⁴(c + ρω) dω dρ.

Since ψ⁴ is continuous near Σ (the holes lie inside Σ, at distance ≥ R from the outside of the
ball), the inner integral tends to R²∫_{S²} ψ⁴(c+Rω) dω as ε → 0, and the average over the shell
tends to the same value. So the energies converge to the sphere term, and the union bound of
the previous section then gives the capacity bound for the maximum cut-off.

Numerical check (d/M = 0.45, sphere about the middle hole, 400 × 200 quadrature): the sphere term
is 54.196621, and the shell energies minus it are +0.288 (ε = 0.04), +0.0763 (0.02), +0.0196
(0.01), +0.00495 (0.005): first-order convergence, as the argument predicts.

Remaining gap in step 3: the continuity of ψ⁴ needs the spheres to stay a positive distance from
the other holes, which the enclosure conditions in the boxes already guarantee; the write-up
should state it explicitly.
