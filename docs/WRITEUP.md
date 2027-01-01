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

## M3′. Any distance

Let `u = ψ - 1`, `S = Σ αᵢ`, `M = 2S`. For a Lipschitz `f` with compact support and `f = 1` near the
punctures, almost every level set encloses them, so the coarea formula gives `A ≤ ∫ ψ⁴|∇f|`.

**Test function.** Take `f = F(u)` with `F = 0` for `u ≤ 1/2`, `F = 1` for `u ≥ T`, and
`F'(u) = (3/D)(1 + u)⁻⁴` between, where `D = (3/2)⁻³ - (1 + T)⁻³`. The weight cancels:

    ψ⁴|∇f| ≤ (3/D) |∇u| ≤ (3/D) Σ αᵢ/rᵢ²   where u > 1/2, and 0 elsewhere.

**Kernel.** With `R = 3S` and `λ = 2/(3S)`, let `k(r) = max(0, 1/r² + λ/r - 1/(3S²))`, which vanishes
for `r ≥ R`. Where `u ≥ 1/2`, we have `Σ αᵢ k(rᵢ) ≥ Σ αᵢ/rᵢ² + λu - 1/(3S) ≥ Σ αᵢ/rᵢ²`. Also
`∫ k(|x|) dx = 4π ∫₀^R (1 + λr - r²/(3S²)) dr = 12πS`.

**Conclusion.** `A ≤ (3/D) · 12πS²` for every `T`. Letting `T → ∞`, `D → 8/27` and
`A ≤ (243/2)πS² = (243/128) · 16πM²`. No distance between punctures appears.

**Why it is not sharp.** For one hole this `f` gives `81πS²` against `A = 64πS²`, and the kernel
estimate loses a further factor 3/2. A more concentrated `F` is sharp for one hole, but no function of
`ψ` alone is sharp in general: in the notation of M6, the level set `ψ = 2` is `η = ε`, where the area
changes by `8(l-1)(l-2)ε²`, which is positive for `l ≥ 3`.

## M7. Any distance, K ≠ 0, constant 49/48

**Data.** `ψ = 1 + Σ αᵢ/|x - cᵢ| + (1/4π)∫ρ(y)/|x - y| dy`. For maximal data `g = ψ⁴δ`, `K = ψ⁻²Ā`, the
Hamiltonian constraint is `-Δψ = ρ = |Ā|²ψ⁻⁷/8 + 2πEψ⁵`, so `E ≥ 0` gives `ρ ≥ 0` (on paper). Only
`0 ≤ ρ ≤ B` and `∫ρ < ∞` are used. Let `μ = Σ αᵢδ_{cᵢ} + ρ dx/4π`, of mass `S`. Then `M ≥ 2S`.

**Smoothing.** `u(x) = ∫ dμ(y)/√(|x - y|² + d²)` is `C¹`, tends to 0 at infinity, and
`-Δu = ∫ 3d²(|x - y|² + d²)^(-5/2) dμ(y) ≥ 0` has total integral `4πS`. Where `u < b`, `ψ ≤ (1 + ε)(1 + u)` once `d` is
small. So it is enough to estimate with `1 + u`.

**1. Flux.** For `C¹` `f` with compact support and `f ≤ 1`, integration by parts gives `∫∇f·∇u ≤ 4πS`.

**2. Basic estimate.** Let `f = ∫ₐᵘ g`, with `g ≥ 0` of integral 1 supported in `[a, b]`, and `W²g ≤ C`. By 1 and
Cauchy–Schwarz, with `V(s) = |{u ≥ s}|`,

    (∫ W(u)|∇f|)² ≤ ∫ g(u)|∇u|² · ∫ W(u)²g(u) ≤ 4πS · C · (V(a) - V(b)).

**3. Isoperimetric inequality for functions.** For `0 ≤ f ≤ 1`, `3β|{f = 1}|^(2/3) ≤ ∫|∇f|`, `β³ = 4π/3`. Compare `f` with
its supremum over balls of radius `h`; Brunn–Minkowski bounds the superlevel sets of the supremum
from below, and `h → 0`. No surface area is used.

**4. Sharp volume bound.** With `W = 1`, `g` close to `1/(t - s)` on `[s, t]`, 2 and 3 give

    9β² V(t)^(4/3) (t - s) ≤ 4πS (V(s) - V(t)).

So `V^(-1/3)` grows at rate at least `1/(βS)`, and `V(a) ≤ (4π/3)(S/a)³`, with equality for one hole.

**5. Conclusion.** Take `W = (1 + z)⁴` and `g` close to `(1 + z)⁻⁸/I` on `z ≥ a`, `I = (1 + a)⁻⁷/7`. Then

    A² ≤ 4πS · 7(1 + a)⁷ · (4π/3)(S/a)³.

The best level is `a = 3/4`, and `A ≤ (49/48)² · 64πS² ≤ (49/48)² · 16πM²`.

**Why it is not sharp.** For one hole the same `f` gives `1.0370 · 64πS²` numerically, so most of the loss is
in the choice of `f`, which is a function of `ψ`; see the end of M3′.

## M8. A tight cluster on a line

Scale to `S = 1`, centre of mass 0, heights `|ζᵢ| ≤ 1/40`, `q = Σ aᵢζᵢ²`. The surface is
`r = 1 + (5/7)q P₂(cos θ)`; `5/7` is the optimal shift `(2l + 1)/(l² + l + 1)` of M6 at `l = 2`. The potential at
distance `1 + v` is compared with that at distance 1 up to explicit errors, and the integral of
the term linear in the potential vanishes by the mean value property. What remains is

    (1/2π)·area ≤ 32 + q²(-64/35 + (48/7)l² + 3/2),   |l| ≤ 1/40,

where `3/2` bounds all errors. The bracket is negative, so `area ≤ 64πS² = 16πM²`.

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
