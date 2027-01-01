# Proofs in ordinary mathematics

## M1. Spherical symmetry with K ≠ 0

Let `g = ds² + ρ² dΩ²`, `K = κ ds² + k ρ² dΩ²`, `h = ∂ₛρ`, `p = ρ k`. The constraints are

    16π μ = (2/ρ²)(1 - h² - 2ρ ∂ₛh) + (κ + 2k)² - κ² - 2k²
     8π J = 2(h/ρ)(κ - k) - 2 ∂ₛk

The Misner–Sharp mass `m = (ρ/2)(1 - h² + p²)` then satisfies `∂ₛm = 4πρ²(μh - Jp)`.
The energy condition gives `|J| ≤ μ`; untrapped spheres give `|p| ≤ h`. So `∂ₛm ≥ 0`.
At the horizon `h² = p²`, so `m = ρ/2 = √(A/16π)`. At infinity `m → M` because `ρ p² → 0`.

The decay matters. On the flat slice of Schwarzschild, `h = 1` and `p² = 2m/r`. Then `ρ p² = 2m`
does not tend to 0, and the ADM mass of the flat metric is 0.

## M3. Separated black holes

`ψ = 1 + Σ αᵢ/|x - cᵢ|` and `S = Σ αᵢ`, so `M = 2S`. Suppose all distances are at least `3S`.
On the sphere `|x - cᵢ| = αᵢ`, the i-th term is 1 and each other distance is at least
`3S - αᵢ ≥ 2S`. With `x = αᵢ/S`,

    ψ ≤ 2 + (S - αᵢ)/(2S) = 2(1 + (1 - x)/4),
    area ≤ 4π αᵢ² · 16 (1 + (1 - x)/4)⁴ = 64π S αᵢ · x(1 + (1 - x)/4)⁴.

By AM–GM for the five numbers `x` and four copies of `1 + (1 - x)/4`, whose sum is 5, the last
factor is at most 1. Summing over `i` gives `64π S² = 16π M²`. The spheres are disjoint and
enclose every puncture, so the least enclosing area is no larger.

In this argument the constant 3 is optimal: a distance `κS` replaces 1/4 by `c = 1/(2(κ-1))`,
and the derivative at `x = 1` requires `c ≤ 1/4`. The theorem itself should hold at any distance.

## M5. A barrier for the Jang equation

`v = f'/√(1 + f'²)` solves `∂ₛv = (1 - v²)κ + 2p/ρ - 2hv/ρ`. Where `v = 1`, the right side is
`(2/ρ)(p - h)`, negative on a strictly untrapped sphere. But if `v` first reaches 1 at a sphere
coming from inside, its derivative there is at least 0. So this cannot happen, and likewise for
`v = -1`. Going inwards the sign is the other way round and blow-up is not excluded.

## M6. Second variation (on paper; the algebra of the result is in Lean)

Take `ψ = 1 + S/r + εY(S/r)^(l+1)` and the surface `r = S e^w`, `w = ηY`, with `Y` of mean square 1.
The area is `S² ∫ ψ⁴ e^(2w) √(1 + |∇w|²)`. To second order,

    ψ² e^w = (2cosh(w/2) + εY e^(-(l+1/2)w))² = (2 + w²/4 + εY - (l+1/2)εYw)²,
    area/(4πS²) = 16 + 8η² - 16(2l+1)ηε + 24ε² + 8l(l+1)η².

(The term linear in `εY` averages to 0.) Minimizing over `η` gives
`16 - 8ε²(l-1)(l+2)/(l²+l+1)`. The mass stays `2S`, so the inequality is strict to second order
for `l ≥ 2`, while `l = 1` is a translation.
