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
common surface is needed. No Lean proof here gives the sharp constant at any
distance below `M/√2`; on paper there are two special cases ([AREA_BOUNDS.md](AREA_BOUNDS.md)).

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

## One area for M3 and M3′

Let `C` be the infimum of `∫ ψ⁴|∇f|` over Lipschitz `f` with compact support and `f = 1` near the punctures. In
Lean this is `enclosingCapacity`. It is an explicit, finite number, so M3 and M3′ hold for `A = C`
with no hypothesis about an area.

**Spheres.** `C` is at most the total area of disjoint spheres `|x - cᵢ| = rᵢ`. Let `f` be 1 inside them and
fall linearly to 0 across shells of width `ε`. Then `|∇f| ≤ 1/ε` in the shells and 0 elsewhere, so

    ∫ ψ⁴|∇f| ≤ Σ (1/ε) ∫_{rᵢ}^{rᵢ+ε} area(|x - cᵢ| = s) ds → Σ area(|x - cᵢ| = rᵢ)   as ε → 0.

So the hypothesis of M3′ implies that of M3, and this is proved in Lean.

**The least enclosing area.** `A ≤ C` is also in Lean (`Coarea`). Let `J(t)` be the integral of `ψ⁴|∇f|` over `{f ≤ t}`.
For a field `X` with `|X| ≤ ψ⁴` and compact support, integrate `div X` against the ramp `min(1, (f - t)₊/h)`:

    ∫ ramp · div X = -(1/h) ∫_{t < f ≤ t+h} ∇f·X ≤ (J(t+h) - J(t))/h.

As `h → 0`, the perimeter of `{f > t}` is at most `J'(t)` wherever `J` is differentiable, which is almost everywhere since
`J` is monotone. So `A ≤ J'(t)` for almost every `t` in `(0, 1)`, and `A ≤ ∫₀¹ J' ≤ J(1) - J(0) ≤ ∫ ψ⁴|∇f|`.

**Lower bounds.** See [AREA_BOUNDS.md](AREA_BOUNDS.md): `A ≥ 16π Σ mᵢ²` at any distance, with a further term for the
interaction. For one hole `A = C = 16πM²`.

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
