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

`ψ = 1 + Σ αᵢ/|x - cᵢ|` and `S = Σ αᵢ`, so `M = 2S`. Suppose all distances are at least `2S = M`.
On the sphere `|x - cᵢ| = αᵢ`, the i-th term is 1 and each other distance is at least `2S - αᵢ`.
With `x = αᵢ/S`,

    ψ ≤ 2 + (1 - x)/(2 - x),    area ≤ 64π S² · x h(x),    h(x) = x((5 - 3x)/(2(2 - x)))⁴.

It remains to show `Σ xᵢ h(xᵢ) ≤ 1` when `Σ xᵢ = 1`. On `[0, 1/2]`, `h` is increasing and
`h(1/2) < 1`. If all `xᵢ ≤ 1/2`, the sum is at most `h(1/2) < 1`. Otherwise one of them is `1 - y` with
`y < 1/2`, the others contribute at most `y h(y)`, and

    1 - y h(y) - (1 - y) h(1 - y) = y² p(y) / (16 (1 + y)⁴ (2 - y)⁴),
    p(y) = 271 + 152y - 1228y² - 88y³ + 1994y⁴ - 712y⁵ - 1037y⁶ + 810y⁷ - 162y⁸ > 0 on [0, 1/2].

The spheres are disjoint and enclose every puncture, so the least enclosing area is no larger.

With these spheres and this bound for `ψ` the distance `2S` is best possible: at `1.99S` the bound fails
numerically. Other radii do better on paper. The inequality itself should hold at any distance.

## M3′. Any distance

Let `u = ψ - 1`, `S = Σ αᵢ`, `M = 2S`. For a Lipschitz `f` with compact support and `f = 1` near the
punctures, almost every level set encloses them, so the coarea formula gives `A ≤ ∫ ψ⁴|∇f|`
(mollify `f` first; by Sard's theorem almost every level set is then a smooth surface).

In Lean the least area is *defined* as the infimum, over compact neighbourhoods `K` of the punctures, of
`liminf (1/h)∫ψ⁴` over the points outside `K` within `h` of it, as `h → 0`. The inequality `A ≤ ∫ψ⁴|∇f|` is then proved directly: compare `f` with
its supremum over balls of radius `h`, and use Tonelli, Fatou and Rademacher's theorem.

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

where `l = Σ aᵢζᵢ³/q` here, and `3/2` bounds all errors. The bracket is negative, so `area ≤ 64πS² = 16πM²`.

## M9. Energy, momentum and bare mass

Maximal data `(ψ⁴δ, ψ⁻²Ā)` with `ψ = 1 + u` as in M7. The Hamiltonian constraint with `μ ≥ 0` gives
`|Ā|² ≤ 8ρψ⁷`. Without matter current `div Ā = 0` off the punctures, so for `f` with compact support and
`f = 1` near them, `∫ Ā(∇f, e) = -8π⟨P, e⟩`.

Let `N(t) = Σαᵢ + (1/4π)∫_{u > t} ρ`. It decreases from at most `S` to `Σαᵢ`. Fix `0 < a < b` and take
`f = ∫ₐᵘ g` with `g ≥ 0` supported in `[a, b]`, `∫g = 1`.

1. A trace-free symmetric 3×3 matrix satisfies `|Ān|² ≤ (2/3)|Ā|²`. By Cauchy–Schwarz,
   `64π²|P|² ≤ (2/3) · ∫_{a<u<b}|Ā|²ψ⁻⁷ · ∫ g(u)²ψ⁷|∇u|²`.
2. The first integral is at most `32π(N(a) - N(b))`.
3. The flux of `∇u` counts only the mass above level `a`, so the second is at most `4πN(a)∫g²(1+z)⁷dz`.
4. With `g` close to a multiple of `(1+z)⁻⁷`,

       |P|² ((1+a)⁻⁶ - (1+b)⁻⁶) ≤ 8 N(a)(N(a) - N(b)).

5. Cut `[0, t]` into thin bands. Each lowers `N²` by at least `(|P|²/4)·Δ(-(1+z)⁻⁶)` up to a second-order error, so

       4N(t)² + |P|²(1 - (1+t)⁻⁶) ≤ 4S² ≤ M².

As `t → ∞`, `(2Σαᵢ)² + |P|² ≤ M²`. In particular `M > |P|`.

**Area.** In step 5 of M7, bound the flux by `4πN(3/4)` instead of `4πS`. Then
`A² ≤ (49/48)⁴(64π)² S³ N(3/4)`. Since `4N(3/4)² ≤ M² - θ|P|²` with `θ = 1 - (4/7)⁶`,

    (A/16π)⁴ ≤ (49/48)⁸ M⁶ (M² - θ|P|²).

In Lean, `u` is replaced by the smoothed potential of M7. Step 3 then needs that smoothing changes `ρ` little in `L¹`.

## M10. Scalar curvature of either sign

For any trace `τ` of `K`, `ρ = -Δψ = Rψ⁵/8` and `R = 16πμ + |σ|² - (2/3)τ² ≥ -(2/3)τ²`, so `ρ + q ≥ 0` for
`q = τ²ψ⁵/12`. Let `ψ⁺` be `ψ` plus the Newton potential of `q/4π`. Then `ψ ≤ ψ⁺`, and `ψ⁺` is as in M7 with energy
`M + (1/2π)∫q`. The proof of M7 for `ψ⁺` bounds `∫ψ⁴|∇f| ≤ ∫(ψ⁺)⁴|∇f|`.

## M11. Separation 0.61 M, sharp constant

**In Lean:** `brillLindquist_penrose_of_close`. `K = 0`, `S = Σαᵢ = 1`, `k = 61/50`, and all distances are at least `k` (that is `0.61 M`).
Take spheres of radius `rᵢ = αᵢ/(1 + (1 - αᵢ)/k)` around `cᵢ`. As `rᵢ ≤ αᵢ`, they are disjoint. Write `⟨·⟩` for the mean over a sphere.

1. Fix `i`, and put `x = αᵢ`, `B = 1 - x`, `r = rᵢ`, `a = 1 + x/r`, `ρⱼ = |· - cⱼ|`. On the sphere,
   `ψ = Σ_{j≠i} (αⱼ/B)(a + B/ρⱼ)`. By convexity of `t⁴`, `⟨ψ⁴⟩ ≤ maxⱼ ⟨(a + B/ρⱼ)⁴⟩`.
2. For a point at distance `d > r` and `z = r/d`, the means of `ρ⁻¹, ρ⁻², ρ⁻³, ρ⁻⁴` are
   `1/d`, `artanh(z)/(z d²)`, `1/(d³(1 - z²))`, `1/(d⁴(1 - z²)²)`. All decrease in `d`, so take `d = k`.
   Also `artanh(z)/z ≤ 1 + z²/(3(1 - z²))`.
3. So the area of sphere `i` is at most `64π g(x)` with `g` rational. On `(0, 1/2]`: `g(x) ≤ x`, `g(x)/x`
   increases, and `g(x) + g(1 - x) < 1`. Each reduces to a polynomial with positive Bernstein coefficients,
   checked in exact arithmetic by [`sharp_certificates.py`](../scripts/sharp_certificates.py).
4. As in M3: if all `αᵢ ≤ 1/2`, then `Σg(αᵢ) ≤ Σαᵢ = 1`. Otherwise one is `1 - y` with `y < 1/2`, the others
   contribute at most `g(y)`, and `g(y) + g(1 - y) < 1`.

Lean follows steps 1 and 2, with the means computed from Archimedes' formula `∫F(⟨ω,e⟩) = 2π∫₋₁¹F`. For steps 3 and 4 it
bounds `g(x)/x` by a quadratic polynomial, which leaves simpler inequalities.

These radii fail just below `1.215 S` numerically.

## M12. Tight clusters of any shape, sharp constant

**On paper, not in Lean.** `K = 0`, `S = 1`, centre of mass `0`, and `|cᵢ| ≤ δ = 1/8`. This covers every cluster of
diameter at most `S/8 = M/16`, because the centre of mass lies in the convex hull. For unit `θ` let

    h(θ) = Σαᵢ(1/|θ - cᵢ| - 1),    w(θ) = 2∫₀¹ Σαᵢ(1/|θ - tcᵢ| - 1) dt,    surface r = e^{w(θ)}.

1. `h = Σ_{l≥2} h_l` with `h_l = Σαᵢ|cᵢ|ˡ P_l(θ·cᵢ/|cᵢ|)`; degree 1 vanishes by the choice of centre. On degree `l`,
   `w = 2h/(l + 1)`, near the optimal shift of M6. Let `N² = ⟨h²⟩`.
2. `area/4π = ⟨X⁴√(1 + |∇w|²)⟩ ≤ ⟨X⁴(1 + |∇w|²/2)⟩`, where `X = 2cosh(w/2) + Σe^{-(l+1/2)w}h_l`.
3. Expand `X = 2 + h + w²/4 + wg₁ + …` with `g₁ = -Σ(l + 1/2)h_l`. The linear term `32⟨h⟩` is 0. The quadratic part
   `⟨8w² + 8|∇w|² + 32wg₁ + 24h²⟩` has on degree `l` the factor

       -8(l - 1)(l + 3)/(l + 1)² ≤ -40/9.

4. With `⟨w²⟩ ≤ (4/9)N²`, `⟨|∇w|²⟩ ≤ 4N²` and sup bounds for `h, w, g₁` in terms of `δ`, all remaining terms are at most
   `3.947 N²` at `δ = 1/8`. The script above checks this in rational arithmetic.

So `area ≤ 4π(16 - 0.49N²) ≤ 64π = 16πM²`. The surface encloses the punctures because `e^w > δ`.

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
