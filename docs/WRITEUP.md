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

## M3, earlier version: separated black holes

From here on `A` is the least area of a surface enclosing all the punctures. That `A` is at most the
total area of disjoint spheres around them is proved in Lean (see "One area for M3 and M3′").

`ψ = 1 + Σ αᵢ/|x - cᵢ|` and `S = Σ αᵢ`, so `M = 2S`. Suppose all distances are at least `3S`.
On the sphere `|x - cᵢ| = αᵢ`, the i-th term is 1 and each other distance is at least
`3S - αᵢ ≥ 2S`. With `x = αᵢ/S`,

    ψ ≤ 2 + (S - αᵢ)/(2S) = 2(1 + (1 - x)/4),
    area ≤ 4π αᵢ² · 16 (1 + (1 - x)/4)⁴ = 64π S αᵢ · x(1 + (1 - x)/4)⁴.

By AM–GM for the five numbers `x` and four copies of `1 + (1 - x)/4`, whose sum is 5, the last
factor is at most 1. Summing over `i` gives `64π S² = 16π M²`. The spheres are disjoint and
enclose every puncture, so the least enclosing area is no larger.

In this argument the constant 3 is optimal: a distance `κS` replaces 1/4 by `c = 1/(2(κ-1))`,
and the derivative at `x = 1` requires `c ≤ 1/4`. The next section does better. By
Bray's theorem the inequality itself holds at any distance.

## M3. Distance M/√2 is enough

Same notation, but all distances are only assumed to be at least `√2 S = M/√2`. The bound
on the largest value of `ψ` is replaced by a bound on its fourth-power mean.

**Spherical mean.** Let `0 ≤ r < d = |c - c'|`. Over the sphere of radius `r` about `c`,

    mean of |x - c'|⁻⁴ = (d² - r²)⁻².

With `t` the cosine of the angle, this is `½∫₋₁¹ (d² + r² - 2drt)⁻² dt`. In Lean it is a power
series in `st`, where `s = 2dr/(d² + r²)`. The moments `mean(t²ᵏ) = 1/(2k+1)` come from computing
`∫⟨u,x⟩ⁿ e^(-|x|²) dx` in Cartesian and in polar coordinates, and then
`mean (1 - st)⁻² = Σ (2k+1) s²ᵏ/(2k+1) = 1/(1 - s²)`.

**One sphere.** By Jensen's inequality for `t⁴`, with no assumption except `r < dᵢⱼ`,

    area ≤ 4πr² (1 + αᵢ/r + Σ_{j≠i} αⱼ/√(dᵢⱼ² - r²))⁴.

**Radii.** Let `hᵢ = (S - αᵢ)/√(2S² - αᵢ²)` and `rᵢ = αᵢ/(1 + hᵢ) ≤ αᵢ`. As `dᵢⱼ² - rᵢ² ≥ 2S² - αᵢ²`,
the bracket is at most `2(1 + hᵢ)`, so the area is at most `64π αᵢ²(1 + hᵢ)²`.

**Sum.** Put `x = αᵢ/S` and `e = √(2 - x²)`. On `[0, 1]` we have `2/e + (1 - x)/e² ≤ 2`, so

    x²(1 + (1 - x)/e)² = x² + x²(1 - x)(2/e + (1 - x)/e²) ≤ 3x² - 2x³.

For `xᵢ ≥ 0` with sum 1, `1 - Σ(3xᵢ² - 2xᵢ³) = Σ_{i≠j} xᵢxⱼ(1 - xᵢ - xⱼ) ≥ 0`. So the total area is
at most `64πS² = 16πM²`. The balls are disjoint, since `rᵢ + rⱼ ≤ S < √2 S`.

**What limits it.** For this `L⁴` estimate `√2` is optimal. If one mass is `(1 - y)S` with `y` small, the
bound is `1 - 2y + 2y/√(D² - 1) + O(y²)` for distance `DS`, which needs `D ≥ √2`. The spheres themselves
last longer: for two equal holes the best spheres centred at the punctures work down to about `0.607 M` and the
best separate surfaces to about `0.604 M` (numerical, `scripts/closer_holes.py`). Any closer, one
common surface is needed. M8 below reaches `0.61 M` with a better estimate. Closer than that, Lean has
the sharp constant only for two equal holes (below); on paper there are special cases ([AREA_BOUNDS.md](AREA_BOUNDS.md)).

**Common horizons.** Two equal holes closer than about `0.766 M` also have a common horizon around both
(numerical). At `M/√2` its area is about `0.985 · 16πM²`, more than that of the separate spheres, `0.918`. So `A`
is then not the area of that horizon. Neither M3 nor M3′ bounds the horizon area; Bray's theorem does.

## M3′, earlier version: any distance

Let `u = ψ - 1`, `S = Σ αᵢ`, `M = 2S`. For a Lipschitz `f` with compact support and `f = 1` near the
punctures, almost every level set `f = s`, `0 < s < 1`, encloses them, so the coarea formula gives
`A ≤ ∫ ψ⁴|∇f|`. This step is in Lean (`leastEnclosingArea_le_capacity`).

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

## M3′. Constant 1.1453 at any distance

Keep `A ≤ ∫ ψ⁴|∇f|` and `f = F(u)`, with threshold `a = 1/3` and a weight that vanishes there:
`F'(u) = (1 - a²/u²)(1 + u)⁻⁴/N` for `a ≤ u ≤ T`, where `N = N(T)` makes the total rise 1.

**Kernel.** By Cauchy–Schwarz, `u² = (Σ αᵢ/rᵢ)² ≤ S Σ αᵢ/rᵢ²`. Therefore, where `u ≥ a`,

    (1 - a²/u²) Σ αᵢ/rᵢ² ≤ Σ αᵢ/rᵢ² - a²/S = Σ αᵢ(1/rᵢ² - a²/S²) ≤ Σ αᵢ k(rᵢ),

with `k(r) = max(0, 1/r² - a²/S²)`, and
`∫ k(|x|) dx = 4π ∫₀^(S/a) (1 - a²r²/S²) dr = 8πS/(3a) = 8πS`.

**Conclusion.** `A ≤ 8πS²/N(T)` for every `T`. As `T → ∞`,

    N → ∫_{1/3}^∞ (1 - 1/(9u²))(1 + u)⁻⁴ du = (128 log 2 - 75)/144,
    A ≤ 1152πS²/(128 log 2 - 75) = (18/(128 log 2 - 75)) · 16πM².

The square root of this factor is 1.14529. For one hole, every step but the
choice of `F` is an equality as `T → ∞`.

**What limits it.** `a = 1/3` was chosen for the closed form. The best value, `a ≈ 0.361`, gives
1.1442. Suppose one only uses `f = F(u)`, `u = Σ αᵢ/rᵢ`, and `|∇u| ≤ Σ αᵢ/rᵢ²`, and bounds the
integrand by a sum of radial kernels. Then the best `F` solves a linear program, and it gives a
constant between 1.138 and 1.139 (a numerical estimate, `scripts/test_function_lp.py`, not a rigorous
bound). The next section avoids the bound on `|∇u|` and does better.

## M3′, current version: constant 1.0566 at any distance

Keep `f = F(u)`, but use the exact flux of `∇u`. For a bounded weight `w` supported in `[a, T]`, `a > 0`,

    ∫ w(u)|∇u|² dx = 4πS ∫ w.

Indeed `W(u) = ∫₀ᵘ w` is Lipschitz with compact support and constant near each puncture, and
`∫ ∇φ·(x - c)/|x - c|³ dx = -4πφ(c)` for such `φ`. Take `φ = W(u)` and sum with weights `-αᵢ`.

Let `N = ∫ w` and `f = W(u)/N`. By Cauchy–Schwarz,

    C² ≤ N⁻² ∫ w|∇u|² · ∫ ψ⁸ w = (4πS/N) ∫ ψ⁸ w.

Take `w = (u - 1/2)₊ (1 + u)⁻⁸` for `u ≤ T`. By Jensen `(u - 1/2)₊ ≤ Σ (αᵢ/S)(S/rᵢ - 1/2)₊`, so
`∫ ψ⁸ w ≤ 4πS³ ∫_{1/2}^∞ (t - 1/2) t⁻⁴ dt = (8/3)πS³`. As `T → ∞`, `N → 1/(42 (3/2)⁶)`, and

    C² ≤ (64πS²)² · 5103/4096,    C ≤ (27√7/64) · 16πM².

Lean uses `2ab ≤ a² + b²` under the integral in place of Cauchy–Schwarz (`FluxConstant`).

## M11. Constant 49/48 at any distance, source allowed

**Data.** `ψ = 1 + Σ αᵢ/|x - cᵢ| + (1/4π)∫ρ(y)/|x - y| dy`. For maximal data `g = ψ⁴δ`, `K = ψ⁻²Ā`, the
Hamiltonian constraint is `-Δψ = ρ = |Ā|²ψ⁻⁷/8 + 2πEψ⁵`, so `E ≥ 0` gives `ρ ≥ 0` (on paper). Only
`0 ≤ ρ ≤ B` and `∫ρ < ∞` are used. Let `μ = Σ αᵢδ_{cᵢ} + ρ dx/4π`, of mass `S`. Then `M ≥ 2S`. For `ρ = 0`
these are Brill–Lindquist data.

**Smoothing.** `u(x) = ∫ dμ(y)/√(|x - y|² + d²)` is `C¹`, tends to 0 at infinity, and
`-Δu = ∫ 3d²(|x - y|² + d²)^(-5/2) dμ(y) ≥ 0` has total integral `4πS`. Where `u < b`, `ψ ≤ (1 + ε)(1 + u)`
once `d` is small. So it is enough to estimate with `1 + u`.

**1. Flux.** For `C¹` `f` with compact support and `f ≤ 1`, integration by parts gives `∫∇f·∇u ≤ 4πS`.

**2. Basic estimate.** Let `f = ∫ₐᵘ g`, with `g ≥ 0` of integral 1 supported in `[a, b]`, and `W²g ≤ C`. By 1 and
Cauchy–Schwarz, with `V(s) = |{u ≥ s}|`,

    (∫ W(u)|∇f|)² ≤ ∫ g(u)|∇u|² · ∫ W(u)²g(u) ≤ 4πS · C · (V(a) - V(b)).

**3. Isoperimetric inequality for functions.** For `0 ≤ f ≤ 1`, `3β|{f = 1}|^(2/3) ≤ ∫|∇f|`, `β³ = 4π/3`.
Compare `f` with its supremum over balls of radius `h`; Brunn–Minkowski bounds the superlevel sets of
the supremum from below, and `h → 0`. No surface area is used.

**4. Sharp volume bound.** With `W = 1`, `g` close to `1/(t - s)` on `[s, t]`, 2 and 3 give

    9β² V(t)^(4/3) (t - s) ≤ 4πS (V(s) - V(t)).

So `V^(-1/3)` grows at rate at least `1/(βS)`, and `V(a) ≤ (4π/3)(S/a)³`, with equality for one hole.

**5. Conclusion.** Take `W = (1 + z)⁴` and `g` close to `(1 + z)⁻⁸/I` on `z ≥ a`, `I = (1 + a)⁻⁷/7`. Then

    C² ≤ 4πS · 7(1 + a)⁷ · (4π/3)(S/a)³,   C the infimum of ∫ψ⁴|∇f|.

The best level is `a = 3/4`, and `C ≤ (49/48)² · 64πS² ≤ (49/48)² · 16πM²`. By the coarea step below the
least enclosing area is at most `C`. Lean: `NearSharp`, `Punctures`, `AreaNearSharp`.

**Why it is not sharp.** For one hole the same `f` gives `1.0370 · 64πS²` numerically, so most of the loss
is in the choice of `f`, which is a function of `ψ`.

## M12. Energy, momentum and area

Maximal data `(ψ⁴δ, ψ⁻²Ā)` with `ψ = 1 + u` as in M11. The Hamiltonian constraint with energy density `≥ 0` gives
`|Ā|² ≤ 8ρψ⁷`. Without matter current `div Ā = 0` off the punctures, so for `f` with compact support and
`f = 1` near them, `∫ Ā(∇f, e) = -8π⟨P, e⟩`. Lean takes both as hypotheses.

Let `N(t) = Σαᵢ + (1/4π)∫_{u > t} ρ`. It decreases from at most `S` to `Σαᵢ`. Fix `0 < a < b` and take
`f = ∫ₐᵘ g` with `g ≥ 0` supported in `[a, b]`, `∫g = 1`.

1. A trace-free symmetric 3×3 matrix satisfies `|Ān|² ≤ (2/3)|Ā|²`. By Cauchy–Schwarz,
   `64π²|P|² ≤ (2/3) · ∫_{a<u<b}|Ā|²ψ⁻⁷ · ∫ g(u)²ψ⁷|∇u|²`.
2. The first integral is at most `32π(N(a) - N(b))`.
3. The flux of `∇u` counts only the mass above level `a`, so the second is at most `4πN(a) · max g(1+z)⁷`.
4. With `g` close to a multiple of `(1+z)⁻⁷`,

       |P|² ((1+a)⁻⁶ - (1+b)⁻⁶) ≤ 8 N(a)(N(a) - N(b)).

5. Cut `[0, t]` into thin bands. Each lowers `N²` by at least `(|P|²/4)·Δ(-(1+z)⁻⁶)` up to a second-order error, so

       4N(t)² + |P|²(1 - (1+t)⁻⁶) ≤ 4S² ≤ M².

As `t → ∞`, `(2Σαᵢ)² + |P|² ≤ M²`. In particular `M > |P|`.

**Area.** In step 5 of M11, bound the flux by `4πN(3/4)` instead of `4πS`. Then
`C² ≤ (49/48)⁴(64π)² S³ N(3/4)`. Since `4N(3/4)² ≤ M² - θ|P|²` with `θ = 1 - (4/7)⁶`,

    (A/16π)⁴ ≤ (C/16π)⁴ ≤ (49/48)⁸ M⁶ (M² - θ|P|²).

For `|P| ≥ 0.4 M` the right side is at most `M⁸`, because `(49/48)⁸(1 - 0.16θ) < 1`.

In Lean, `u` is replaced by the smoothed potential of M11. Step 3 then needs that smoothing changes `ρ` little in `L¹`
(`Smear`). Lean: `Momentum`, `MomentumArea`, `AreaMomentum`.

## One area for M3 and M3′

Let `C` be the infimum of `∫ ψ⁴|∇f|` over Lipschitz `f` with compact support and `f = 1` near the punctures. In
Lean this is `enclosingCapacity`. It is an explicit, finite number, so M3 and M3′ hold for `A = C`
with no hypothesis about an area.

**Spheres.** `C` is at most the total area of disjoint spheres `|x - cᵢ| = rᵢ`. Let `f` be 1 inside them and
fall linearly to 0 across shells of width `ε`. Then `|∇f| ≤ 1/ε` in the shells and 0 elsewhere, so

    ∫ ψ⁴|∇f| ≤ Σ (1/ε) ∫_{rᵢ}^{rᵢ+ε} area(|x - cᵢ| = s) ds → Σ area(|x - cᵢ| = rᵢ)   as ε → 0.

So the hypothesis of M3′ implies that of M3, and this is proved in Lean.

**The coarea step.** The least enclosing area is at most `C`. Lean proves this for De Giorgi's perimeter,

    P(Ω) = sup { ∫_Ω div X : X is C¹ with compact support, |X| ≤ ψ⁴ almost everywhere },

and `P = inf P(Ω)` over bounded open `Ω` containing the punctures (`enclosingPerimeter`). The full coarea
formula is not needed. Let `m(t) = ∫_{f ≤ t} ψ⁴|∇f|` and `g = min(1, max(0, (f - t)/ε))`. Then `∇g = ∇f/ε` on
the band `t < f ≤ t + ε` and 0 elsewhere, so for every allowed `X`

    ∫ g div X = -∫ ∇g·X ≤ (m(t + ε) - m(t))/ε.

As `ε → 0` this gives `∫_{f>t} div X ≤ m′(t)` wherever `m′(t)` exists, with a right side that does not depend on `X`. So
`P({f > t}) ≤ m′(t)` for almost every `t`. Since `m` is monotone, `∫₀¹ m′ ≤ m(1) - m(0) ≤ ∫ ψ⁴|∇f|`. Each set
`{f > t}` with `0 < t < 1` is open, bounded and contains the punctures, hence `P ≤ C`.

**Still on paper only.** For a set with smooth boundary, `P(Ω)` is the area of the boundary (divergence theorem).
Allowing only smooth sets gives the same infimum, because almost every level set of a smooth function is
smooth (Sard). Both facts are standard.

**Lower bound.** `C ≥ 64παᵢ²` for every puncture, and `C = 64πα² = 16πM²` for one black hole. Both are in Lean.
On the ray `x = cᵢ + sω`, `ψ ≥ 1 + αᵢ/s`, so

    s²ψ⁴ ≥ ((s + αᵢ)²/s)² ≥ (4αᵢ)² = 16αᵢ².

For almost every `ω`, `f` is differentiable at almost every point of the ray (Rademacher), and `f` falls
from 1 to 0 along it, so `∫ |∇f| ds ≥ 1`. In polar coordinates `∫ ψ⁴|∇f| ≥ 4π · 16αᵢ²`. For one hole the
sphere `s = α` has area exactly `64πα²`, so this is an equality.

**Several holes.** Write `dᵢⱼ = |cᵢ - cⱼ|`. At any distances,

    C ≥ 64π Σᵢ Σⱼ αᵢ²αⱼ / (αᵢ + (27/16) dᵢⱼ).

The terms `i = j` give `64π Σαᵢ²`, the separate horizon areas. As the holes merge, the bound tends to
`64πS² = 16πM²`. All of this is in Lean. Put `wᵢ = Σⱼ αᵢ²αⱼ/(αᵢ + (27/16)dᵢⱼ)`. The ray argument gives
`∫ 16wᵢ|x - cᵢ|⁻²|∇f| ≥ 64πwᵢ`, so it is enough that `Σ 16wᵢ/rᵢ² ≤ ψ⁴`, where `rᵢ = |x - cᵢ|`. With `u = Σαᵢ/rᵢ`
and `rⱼ ≤ rᵢ + dᵢⱼ`, each term of `wᵢ/rᵢ²` is at most `max(1, 16u/27)·(αᵢ/rᵢ)(αⱼ/rⱼ)`. Adding them up leaves

    16u² max(1, 16u/27) ≤ (1 + u)⁴,

which is `(1 - u)² ≥ 0` in the first case and `27(1+u)⁴ - 256u³ = (u-3)²(27u²+14u+3) ≥ 0` in the second.
For separated holes the bound is not sharp. Two equal holes at distance `M/√2` get `0.587·16πM²`, while the
best spheres centred at the punctures give the upper bound `0.918·16πM²`.

**The same lower bounds hold for `P`.** Given `Ω`, test with `X = Σ 16wᵢ χᵢ (x - cᵢ)/|x - cᵢ|³`, where the smooth cutoff
`χᵢ` is 0 near `cᵢ`, and is 1 from inside `Ω` until past all of `Ω`. Then `|X| ≤ Σ 16wᵢ/rᵢ² ≤ ψ⁴`, and
`∫_Ω div X = 64π Σwᵢ`. So `P = C = 16πM²` for one black hole. This is in Lean too.

**A larger interaction term.** Lean also has `C ≥ A ≥ 64π Σᵢ (αᵢ² + Σ_{j≠i} 2αᵢ²αⱼ/(αᵢ + αⱼ + dᵢⱼ))`, where `A` is the least
perimeter over measurable sets containing a neighbourhood of each puncture, so `A ≤ P` (`AreaComparison`). Two
equal holes at distance `M/√2` get `0.707·16πM²`. Proof: [notes](notes/lower_bound_with_interaction.md).

## Two equal holes at every distance

Take masses `αᵢ = S/2`, `M = 2S`, distance `d = 2Sa`, and `s = a²`. For `d ≥ M/√2` use M3. Otherwise `a ≤ 5/7`, and one
ellipsoid around both holes has area at most `16πM² = 64πS²`. Its half-axes are `SP` along the line of the holes and
`SB` across it, with `P = 1 + 3s/5`, `B = 1 - 2s/5`. All of this is in Lean.

**From the ellipsoid to the sphere.** Let `L` be the linear map that takes the unit sphere to the ellipsoid. A test
function that falls from 1 to 0 as `|L⁻¹x|` goes from 1 to `1 + ε` shows, as for round spheres, that

    C ≤ ∫_{S²} det L · |L⁻¹ω| · ψ(Lω)⁴ dω.

With `t = ω·e` and `y = at`, the distances to the holes are `S√D(±y)`, and

    D(y) = B² + s - 2Py + (2 + s/5)y²,     det L·|L⁻¹ω| = S²B√(P² - (2 + s/5)y²).

**Polynomial bounds.** Lean proves three facts for `0 ≤ a ≤ 5/7`, `|t| ≤ 1`:

1. `1/√D(y) ≤ T(s, y)`, a polynomial of degree 6 in `y` and 2 in `s`. That is `T ≥ 0` and `T²D ≥ 1`.
2. `B√(P² - (2 + s/5)y²) ≤ Q(s, y²)`, a cubic, in the same way.
3. The mean over the sphere of `Q(1 + U)⁴` is at most 16, where `U` is the even part of `T`. The mean of `t^{2k}` is
   `1/(2k+1)`, so this is a polynomial inequality in `s` alone.

Since `ψ ≤ 1 + U`, the area is at most `S²·4π·16`. The coefficients come from a linear program, but the proof
only uses the inequalities. Each has zeros at `s = 0`, where the surface is the Schwarzschild horizon; a power of the
variable is divided out first.

**The checker.** `PolyCheck.lean` stores a polynomial as integer coefficients, bounds it below on a
square by taking each tail at its worst, and halves the square where that is not enough. Lean proves that a
positive answer implies the inequality, and the kernel runs it (about 40 s, no extra axioms).

## Two holes of comparable mass at every distance

Let the lighter hole have a share `q` of the mass, `3/10 ≤ q ≤ 1/2`, and let `S = M/2`, `d = 2Sa`. For `d ≥ 0.61 M` use
M8. Otherwise `a ≤ 61/100`, and one ellipsoid has area at most `16πM² = 64πS²`. Its centre is the centre of mass, so the holes
lie at `Sb` and `-Sb'` on the axis, `b = 2a(1-q)`, `b' = 2aq`. With `e = bb'` its half-axes are `SP` along the axis
and `SB` across it, `P = 1 + 18e/25`, `B = 1 - 9e/25`. All of this is in Lean.

As for equal holes, the area is the integral over the unit sphere of `S²G(t)ψ⁴`, where `t = ω·e` and

    G = B√(P²(1-t²) + B²t²),     r_β² = B²(1-t²) + (Pt-β)²,     ψ = 1 + q/r_b + (1-q)/r_{-b'}.

Put `a = 61u/100`, `1 - 2q = 2v/5`, with `u, v ∈ [0, 1]`. Lean proves, for all such `u, v` and `|t| ≤ 1`:

1. `1/r_b` and `1/r_{-b'}` are at most explicit polynomials in `(ut, u², v)`, and `G` is at most a polynomial;
2. the mean over the sphere of the resulting bound for `Gψ⁴` is at most 16. This mean is a polynomial in `u, v`.

**The checker.** These are three-variable polynomials of degree up to 52, with too many coefficients to expand
one by one. `PolyCheck3.lean` maps the box to the positive octant by `x = X/(1+X)`, and evaluates the cleared
numerator once at three large powers of two. If the coefficients are known to be small enough, they are
the digits of that one integer, and a single bitwise "and" shows that none is negative. Where that fails, the
box is halved. The sphere mean is read off from the digits in the same way. Lean proves that a positive
answer implies the inequality, and the kernel runs all 11 checks in about 20 s, with no extra axioms.

The polynomials come from a linear program; the proof only uses the inequalities. The share 30% is where this was
done. Below about 26% no ellipsoid works at all distances (numerically).
`TwoUnequalFour.lean` goes down to 20% with egg-shaped surfaces: see [AREA_BOUNDS.md](AREA_BOUNDS.md#4-two-unequal-holes).

## An egg around two holes

Let the lighter hole have a share `q` of the mass, `1/5 ≤ q ≤ 3/10`, and `S = M/2`, distance `dS` with `d ≤ 1.22`. (Further
apart use M8, and for `q ≥ 3/10` the ellipsoid above.) All of this is in Lean.

**The area of a star-shaped surface.** Let `r = S/p(t)` in polar coordinates about a point of the axis, `t` the cosine of the
angle to the axis, `p > 0`. Put `F(x) = |x| p(t)/S`, which is homogeneous of degree one. The test function that falls from 1 to 0
as `F` goes from 1 to `1 + ε` gives, for holes at `Sa` and `-Sb` inside the surface,

    A ≤ S² ∫_{S²} G ψ⁴ dω,   G = √(p² + (1-t²)p'²) / p³,   ψ = 1 + q p/√(1 - 2apt + a²p²) + (1-q) p/√(1 + 2bpt + b²p²).

**The eggs.** `p` is a cubic in `t`. There are two cases, each with its own polynomial coefficients in `d` and `q`.

- `d ≤ 0.8`: the origin is the midpoint of the holes. With `g = (1/2 - q)d`, `v = q(1-q)d²`,
  `p = 1 + gt + g²(1 + t²)/2 + 9v(1 - 3t²)/25 + d³(1 - t - 3t² - 6t³)/100`.
- `0.8 ≤ d ≤ 1.22`: the origin is `3d/5` from the heavier hole, and the coefficients are bilinear in `d` and `q`.

**The inequality.** As above, `G` and the two potentials are bounded by polynomials in `(t, d, q)`, and the mean of the
resulting bound is at most 16. For `d ≤ 0.8` the polynomials agree with the Taylor expansions up to `d³`, because the
inequality is an equality at `d = 0`. `EggBox.lean` states this for any such table of integers; `EggNear.lean` and `EggFar.lean`
hold the two tables, and the kernel checks them with `PolyCheck3` in about 40 s together.

## M8. Distance 0.61 M is enough

Same notation, all distances at least `D S` with `D = 1.22`, so `0.61 M`. All of this section is in Lean.

**What to improve.** The estimate behind M3 replaces the mean of `1/|x - c'|` by its `L⁴` norm. For one dominant
mass that costs a first-order term, and this is why it stops at `M/√2`.

**Exact means.** On the unit sphere the cosine `t` of the angle is uniform on `[-1, 1]` (moments, then
Weierstrass approximation). On the sphere of radius `r` about `p`, let `c'` be at distance `d ≠ r` from `p`, and let
`m < N` be the smaller and the larger of `r` and `d`. Integrating powers of `N² + m² - 2mNt` gives

    mean |x - c'|⁻¹ = 1/N,   mean |x - c'|⁻³ = 1/(N(N² - m²)),   mean |x - c'|⁻⁴ = 1/(N² - m²)².

**Area of a sphere.** Let `ψ = A + Σ bⱼ/|x - cⱼ|` on it, `b = Σ bⱼ`, and suppose `1/N ≤ e` and `1/(N² - m²) ≤ q` for
every `j`. Expand `(A + B)⁴`, use Jensen for `B², B³, B⁴`, and `w² ≤ (e w + w³/e)/2` for the square:

    area ≤ 4πr² [A⁴ + 4A³be + 3A²b²(e² + q) + 4Ab³eq + b⁴q²].

The term linear in `b` is exact when all distances are equal.

**Sum.** Put `x = αᵢ/S` and `rᵢ = αᵢ/(1 + (4/5)(1 - x))`. The bound becomes `64πS² g(x)` with an explicit rational `g`.
Let `h(y) = y²(3.315 - 2.95y + 0.64y²)`. On `[0, 1/2]`,

    g(y) ≤ h(y),   g(1 - y) ≤ 1 - h(y),   h(y)/y is increasing,   h(1/2) = 1/2.

The first two are polynomial inequalities, proved by writing the difference as a combination of
`yᵏ(1/2 - y)ⁿ⁻ᵏ` with nonnegative rational coefficients. If every `xᵢ ≤ 1/2`, then `g(xᵢ) ≤ xᵢ`, and the sum is at most 1.
Otherwise one share is `1 - y` with `y < 1/2`, the others add up to `y`, and the sum is at most `h(y) + 1 - h(y) = 1`.
So the total area is at most `64πS² = 16πM²`. The balls are disjoint, as `rᵢ + rⱼ ≤ S < DS`.

## M8′. One sphere around all the holes

Let every puncture be within `δ` of a point `p`. For `r > δ` the sphere of radius `r` about `p` encloses them
all, and in Lean its area bounds `C` (the same shell argument as above). The area bound of M8, now with the
punctures inside, applies with `A = 1`, `b = S`, `e = 1/r` and `q = 1/(r² - δ²)`.

**Any number of holes.** Take `r² = S² + δ²`. Then `e ≤ 1/S`, `q = 1/S²`, the bracket is at most 16, and

    A ≤ 64π(S² + δ²) = (1 + δ²/S²) · 16πM².

**Two holes at any distance.** If `d ≥ 1.22 S`, M8 gives the constant 1. Otherwise both are within `0.61 S` of
the midpoint, and `r = 1.4 S` gives `√(A/16π) ≤ 1.0773 M`. The constant 49/48 of M11 is better and holds
for any number of holes; this proof only needs spheres. The bound `√(1 + δ²/S²)` beats 49/48 for `δ ≤ 0.10 M`.

**What limits it.** For three or more holes the two cases do not cover everything: two may be close and the
third far away. For two holes the loss is mostly in Jensen's inequality: numerically the best round
spheres have constant at most 1.0137 (`scripts/optimal_surfaces.py`). A sharp proof needs deformed surfaces.

## M8″. The sphere about the centre of mass

Let `p` be the centre of mass, `Σ αᵢ(cᵢ - p) = 0`, and let all punctures be within `ηS` of `p`, `η < 1`. Take the sphere
`x = p + Sω`. Put `xᵢ = αᵢ/S` and

    S/|x - cᵢ| = 1 + (cᵢ - p)·ω/S + vᵢ.

The first-order terms cancel in the sum, so `ψ = 2 + V` with `V = Σ xᵢvᵢ`.

**One puncture.** Let `h = |cᵢ - p|/S ≤ η` and let `t` be the cosine of the angle. Then `vᵢ = (1 + h² - 2ht)^(-1/2) - 1 - ht`.

1. By convexity in `t`, `(1 + h² - 2ht)^(-1/2) ≤ (1 + ht)/(1 - h²)`, hence `vᵢ ≤ h²/(1 - h) ≤ w := η²/(1 - η)`.
2. `t` is uniform on `[-1, 1]`, so `vᵢ` has mean 0.
3. In the same way `mean vᵢ² = log((1 + h)/(1 - h))/(2h) - 1 - h²/3 ≤ h⁴/(5(1 - h²))`, the tail of the series of the logarithm.

**Sum.** `V ≤ w`, and `V ≥ -1` because `ψ ≥ 1`, so `8V + V² ≤ 8w + w²`. With Jensen for `V²`,

    (2 + V)⁴ = 16 + 32V + V²(24 + 8V + V²) ≤ 16 + 32V + (24 + 8w + w²) Σ xᵢvᵢ²,

and taking means

    A ≤ 16πM² · [1 + (24 + 8w + w²)/16 · η⁴/(5(1 - η²))].

If all mutual distances are at most `S/2`, so are the distances to `p`, a convex combination of the punctures. Then `η = 1/2`
works, and `√(A/16π) ≤ 1.0147 M`.

**What limits it.** The mean of `24V²` is never negative and is of order `η⁴` in general, so this sphere has area above
`16πM²`. A deformation of the same order is needed to get below it.

M8, M8′ and M8″ are also in Lean for `C`, and for the least enclosing area `A` (M8 and M8′ also for the perimeter `P`), by the coarea step above.

## M13. A tight cluster on a line

**The surface.** Scale to `S = 1`, centre of mass 0, heights `|ζᵢ| ≤ 1/40`, `q = Σ aᵢζᵢ²`. The surface is
`r = 1 + (5/7)q P₂(cos θ)`; `5/7` is the optimal shift `(2l + 1)/(l² + l + 1)` of M6 at `l = 2`. The potential at
distance `1 + v` is compared with that at distance 1 up to explicit errors, and the integral of
the term linear in the potential vanishes by the mean value property. What remains is

    (1/2π)·area ≤ 32 + q²(-64/35 + (48/7)l² + 3/2),   |l| ≤ 1/40,

where `l = Σ aᵢζᵢ³/q` here, and `3/2` bounds all errors. The bracket is negative, so `area ≤ 64πS² = 16πM²`
(`TightCluster`).

**From the surface to the least area** (`RevolutionSurface`). Let `|x - m| = r(t)`, `t = cos θ`, be a surface of revolution
that encloses the punctures, `r > 0` and `C¹`. Put `N(x) = |x - m|/r(t)` and let `f` be 1 for `N ≤ 1`, 0 for `N ≥ 1 + ε`,
linear in `N` between. `N` is Lipschitz, because `N = |x - m| h(t)` with `h = 1/r` Lipschitz on `[-1, 1]`, and

    |∇N|² = h² + (1 - t²)h'² = (r² + (1 - t²)r'²)/r⁴.

On the ray with cosine `t` the cut-off lives on `r ≤ |x - m| ≤ r(1 + ε)`, of length `rε`. In polar coordinates, as `ε → 0`,

    ∫ψ⁴|∇f| → ∫ r² ψ⁴ · √(r² + (1 - t²)r'²)/r² · r dω = ∫ ψ⁴ r √(r² + (1 - t²)r'²) dω,

the area of the surface. So the capacity `C`, and with it the least enclosing area, is at most that area. The
integral over the sphere is `2π` times the integral over `t ∈ [-1, 1]` (Archimedes). If all mutual distances are
at most `M/80`, each hole is within `M/80` of the centre of mass (`AreaCollinear`).

## M5. A barrier for the Jang equation

`v = f'/√(1 + f'²)` solves `∂ₛv = (1 - v²)κ + 2p/ρ - 2hv/ρ`. Where `v = 1`, the right side is
`(2/ρ)(p - h)`, negative on a strictly untrapped sphere. But if `v` first reaches 1 at a sphere
coming from inside, its derivative there is at least 0. So this cannot happen, and likewise for
`v = -1`. Going inwards the sign is the other way round and blow-up is not excluded.

## M6. Second variation (in Lean, given the integrals of `Y` and `|∇Y|`)

Take `ψ = 1 + S/r + εY(S/r)^(l+1)` and the surface `r = S e^w`, `w = ηY`, with `Y` of mean square 1.
The area is `S² ∫ ψ⁴ e^(2w) √(1 + |∇w|²)`. To second order,

    ψ² e^w = (2cosh(w/2) + εY e^(-(l+1/2)w))² = (2 + w²/4 + εY - (l+1/2)εYw)²,
    area/(4πS²) = 16 + 8η² - 16(2l+1)ηε + 24ε² + 8l(l+1)η².

(The term linear in `εY` averages to 0.) Minimizing over `η` gives
`16 - 8ε²(l-1)(l+2)/(l²+l+1)`. The mass stays `2S`, so the inequality is strict to second order
for `l ≥ 2`, while `l = 1` is a translation.
