# The Penrose inequality for multiple black holes, in Lean 4

Machine-checked special cases of

$$M \;\ge\; \sqrt{\frac{A}{16\pi}},$$

where $M$ is the ADM mass and $A$ is the least area of a surface enclosing the black holes. The Lean
kernel is the only judge: no `sorry`, no custom axioms, and every headline theorem is
audited with `#print axioms`.

**This repository does not prove the general spacetime inequality.** See [Status](#status-of-the-problem).

## What is proved

| # | Theorem | Constant | Hypotheses | Lean |
| :-: | :--- | :-: | :--- | :--- |
| M1 | **Spacetime inequality in spherical symmetry**, with $K \ne 0$, and what equality forces | sharp | dominant energy condition, apparent-horizon boundary, no trapped sphere outside, $K$ decays | [`Spherical`](PenroseInequality/Spherical.lean) `penrose`, `rigidity` |
| M2 | Schwarzschild attains equality. A flat Schwarzschild slice has $M = 0$ and $A = 16\pi m^2$, so **the decay of $K$ cannot be dropped** | exact | none | [`Schwarzschild`](PenroseInequality/Schwarzschild.lean) |
| M3 | **Any number of black holes, any positive masses** (Brill–Lindquist data, $K = 0$) | sharp | pairwise coordinate distance at least $M/\sqrt2 \approx 0.71 M$ | [`CloserHoles`](PenroseInequality/CloserHoles.lean) `brillLindquist_penrose_closer` |
| M3′ | **The same at any distance: no separation condition** | $\sqrt{27\sqrt7/64} < 1.0566$ on $M$, **not sharp** | positive masses only | [`FluxConstant`](PenroseInequality/FluxConstant.lean), [`Sandwich`](PenroseInequality/Sandwich.lean) `area_penrose_flux` |
| M3″ | M3 and M3′ **for the least enclosing area itself** (De Giorgi perimeter), coarea step included | as in M3, M3′ | as in M3, M3′ | [`Coarea`](PenroseInequality/Coarea.lean), [`Sandwich`](PenroseInequality/Sandwich.lean) `area_penrose_closer` |
| M3‴ | **Lower bounds**, at any distance: $A \ge 16\pi\sum m_i^2$, and more when holes are close. For two equal holes $A \ge 16\pi M^2\frac{M+d}{M+2d}$ | exact for one hole, and in the limit of large distances | positive masses only | [`LowerBound`](PenroseInequality/LowerBound.lean), [`Sandwich`](PenroseInequality/Sandwich.lean) `interaction_le_area` |
| | **A second, independent proof** of the coarea step and of lower bounds, for the least perimeter over *open* sets. The two definitions are compared in [`AreaComparison`](PenroseInequality/AreaComparison.lean) | as in M3, 1.0566 | as in M3, M3′ | [`Perimeter`](PenroseInequality/Perimeter.lean) `perimeter_penrose_closer`, [`PerimeterLower`](PenroseInequality/PerimeterLower.lean) `enclosingPerimeter_one`, [`CapacityInteraction`](PenroseInequality/CapacityInteraction.lean) |
| **Two equal holes** | **Two equal black holes at any distance**: the least enclosing area satisfies the inequality | **sharp** | two holes, equal masses | [`TwoHoles`](PenroseInequality/TwoHoles.lean) `two_holes_perimeter` |
| M4 | If each of $n$ horizons satisfies the inequality alone, the total area satisfies it with a factor $1/\sqrt n$; arithmetic alone gives no better | $1/\sqrt n$ | none | [`Basic`](PenroseInequality/Basic.lean) |
| M5 | A radial Jang graph with finite slope at one sphere never blows up further out, as long as the spheres there are untrapped. Going inwards, nothing is claimed | – | spherical symmetry | [`Jang`](PenroseInequality/Jang.lean) `jang_abs_lt_one` |
| M6 | Near Schwarzschild, moving the throat lowers its area by $8\varepsilon^2\frac{(l-1)(l+2)}{l^2+l+1}$ (units $4\pi S^2$) | second order | the expansion is in Lean, given the integrals of a spherical harmonic; that other surfaces do no better is not proved | [`SecondVariationExpansion`](PenroseInequality/SecondVariationExpansion.lean) |
| M7 | M1 with **trapped spheres outside**, a **positive mass theorem**, **charge**, a **cosmological constant**, and **every dimension** $n \ge 3$ | sharp | spherical symmetry | [`PositiveMass`](PenroseInequality/PositiveMass.lean), [`Charged`](PenroseInequality/Charged.lean), [`SphericalLambda`](PenroseInequality/SphericalLambda.lean), [`SphericalHigherDim`](PenroseInequality/SphericalHigherDim.lean) |
| M8 | **M3 at a smaller distance**: any number of black holes, any positive masses | sharp | pairwise coordinate distance at least $0.61 M$ | [`CloserStill`](PenroseInequality/CloserStill.lean), [`EnclosingSphere`](PenroseInequality/EnclosingSphere.lean) `area_penrose_separation` |
| M8′ | Any number of black holes, all within $\delta$ of some point | $\sqrt{1 + (2\delta/M)^2}$ on $M$, tends to 1 as they merge | positive masses only | [`EnclosingSphere`](PenroseInequality/EnclosingSphere.lean) `area_penrose_enclosed` |
| M8″ | Any number of black holes, all within $\eta M/2$ of their **centre of mass**, $\eta < 1$. Example: all mutual distances at most $M/4$ | $1 + O(\eta^4)$ on $M$; $1.0147$ in the example | positive masses only | [`CentredSphere`](PenroseInequality/CentredSphere.lean) `area_penrose_centred`, `area_penrose_diameter` |
| M9 | **M8 for $n \ge 3$ equal black holes, at smaller distances** | sharp | equal masses, distance at least $\frac{M}{2n}\sqrt{(1+\sqrt n)^2 + \frac1n}$: $0.466 M$ for three, $0.381 M$ for four | [`EqualHoles`](PenroseInequality/EqualHoles.lean) `area_penrose_equal` |
| M10 | **Two unequal black holes at any distance**, $K = 0$ | sharp | two holes, neither mass parameter more than twice the other | [`TwoUnequal`](PenroseInequality/TwoUnequal.lean) `area_penrose_two_unequal` |
| M10′ | **M10 for more unequal masses**: each hole has at least 30% of the total mass (mass ratio up to 7:3), by a separate proof | **sharp** | two holes, lighter one at least 30% of $M$ | [`UnequalHoles`](PenroseInequality/UnequalHoles.lean) `unequal_holes_area`, `unequal_holes_perimeter` |
| M11 | **Any number of black holes at any distance, a better constant than M3′**; a source term in the conformal factor is allowed, which covers maximal conformally flat puncture data with $K \ne 0$ | $49/48 < 1.0209$ on $M$, **not sharp** | positive masses; source $\rho \ge 0$ bounded and integrable. That $K$ and the energy density give such a $\rho$ is on paper | [`AreaNearSharp`](PenroseInequality/AreaNearSharp.lean) `area_penrose_near_sharp`, `puncture_area_penrose_near_sharp` |
| M12 | **Energy, momentum and area** of maximal conformally flat puncture data with $K \ne 0$ and total momentum $P$: $(2\sum\alpha_i)^2 + \lvert P\rvert^2 \le M^2$, and $\sqrt{A/16\pi} \le \tfrac{49}{48} M^{3/4}(M^2 - \theta\lvert P\rvert^2)^{1/8}$ with $\theta = 1 - (4/7)^6 > 0.965$ | **not sharp**; at most 1 on $M$ if $\lvert P\rvert \ge 0.4 M$ | as M11, $M$ the ADM energy; the constraints enter as two hypotheses (nonnegative energy density, no matter current off the punctures) | [`Momentum`](PenroseInequality/Momentum.lean) `bareMass_momentum_le`, [`AreaMomentum`](PenroseInequality/AreaMomentum.lean) `puncture_area_penrose_momentum` |
| M13 | **Kerr horizon**, area $A = 8\pi M r_+ = 4\pi(r_+^2 + a^2)$ with $r_+ = M + \sqrt{M^2 - a^2}$, $a = J/M$: $M^2 = \frac{A}{16\pi} + \frac{4\pi J^2}{A}$, so $\sqrt{A/16\pi} < M$ exactly when $J \ne 0$. For $A \ge 8\pi\lvert J\rvert$ the bound with the spin term says exactly that $\lvert J\rvert \le M^2$ and $A$ is at most the Kerr area. A boosted Kerr hole obeys the bound of M12 | exact | the two horizon formulas are definitions; that the Kerr metric has them is on paper | [`KerrHorizon`](PenroseInequality/KerrHorizon.lean) `kerr_penrose_equality`, `spin_bound_iff` |
| M14 | **One large black hole with light satellites, closer than in M8**: any number of them, with share $y \le 30\%$ of the mass together | **sharp** | distances at least $\frac M2\bigl(1 + \frac{9}{20}\sqrt y - \frac{3}{25}y\bigr)$: $0.605 M$ for $y = 0.3$, $0.565 M$ for $0.1$, $0.522 M$ for $0.01$ | [`SchwarzschildBarrier`](PenroseInequality/SchwarzschildBarrier.lean) `area_penrose_satellites` |
| M14′ | **Two holes at any distance**, the lighter one with share $y \le 1/8$ | $1 + y/6 \le 49/48$ on $M$, **not sharp** | two holes, positive masses | [`SchwarzschildBarrier`](PenroseInequality/SchwarzschildBarrier.lean) `area_penrose_light_companion` |

Start with [`verify/Headline.lean`](verify/Headline.lean), which restates the main theorems with
every hypothesis visible. [docs/WRITEUP.md](docs/WRITEUP.md) has the proofs in ordinary mathematics.

M3 and M3′ improve earlier results, which are still in the library:
distance at least $\tfrac32 M$ ([`BrillLindquist`](PenroseInequality/BrillLindquist.lean)
`brillLindquist_penrose`), and the constants $1.378$
([`AnyDistance`](PenroseInequality/AnyDistance.lean)) and $1.1453$
([`SharperConstant`](PenroseInequality/SharperConstant.lean)) at any distance.

M8 improves M3, and M11 improves M3′. M8″ improves M11 for holes within $0.26 M$ of their centre of mass, and M8′ for holes
within $0.10 M$ of any point. They hold for the same $A$, with no hypothesis about it.

**[docs/AREA_BOUNDS.md](docs/AREA_BOUNDS.md)** has the latest results in detail, with figures, and the results that are
so far on paper only. [docs/RESULTS.md](docs/RESULTS.md) covers M3, the constant 1.1453, M8, M8′, M8″, M11 and M12.

![Modules and what they prove](docs/figures/proof_map.png)

![Area of enclosing surfaces against distance](docs/figures/separation_thresholds.png)

*Two equal black holes: area of several enclosing surfaces against distance. Dashed vertical lines are
Lean theorems, for any number of holes and any positive masses. Curves are numerics.*

![Kerr area and the bound with spin](docs/figures/kerr_spin_area_landscape.png)

*M13. The Kerr curve is exact. Points are numerics for spinning Bowen–York data.*

![Throats, enclosing surfaces and what is proved for two holes](docs/figures/schwarzschild_throat_enclosure.png)

*M14. Bottom right: the grey region has no sharp bound in Lean.*

### What the formal statements do not cover

- **M13** is about Kerr only. The inequality with the spin term is not proved for general data, and no angular momentum
  is defined from $K$ here: in `puncture_spin_bound_of_momentum`, `J` is any real number.
- **M14** does not close the gap between M8 and M11 for two holes. Two holes with a lighter partner below 30% of the
  mass, closer than the distance in M14, have no sharp bound in Lean. Numerically the bound holds there down to a
  lighter share of about 0.5%; below that, the surface family used in the numerics fails by about $2\cdot10^{-5}$.

- **M12** assumes `|Ā|² ≤ 8ρψ⁷` and the momentum constraint in weak form, which also defines `P`. That puncture
  data satisfy them, and that `P` is the ADM momentum, is on paper. These data have nonnegative scalar curvature, so
  Bray's theorem covers them and gives the bound by $M$ with constant 1. M12 is stronger than that for $\lvert P\rvert \ge 0.4 M$, but
  weaker than the conjectured bound by $\sqrt{M^2 - \lvert P\rvert^2}$.
- **M1** defines $\mu$ and $J$ by the constraint equations written in spherical symmetry. Their
  derivation from a general metric is not formalized, because Mathlib has no scalar curvature.
- **The area `A` in M3, M3′ and M8 to M10** is the least area of a surface enclosing all the punctures. Holes close
  enough to share a common horizon (two equal holes with $d < 0.766 M$, numerically) can have a horizon
  of larger area than `A`. These theorems do not bound that area; Bray's theorem does. The same holds for M14.
- **The definition of `A`** is the least De Giorgi perimeter. That it equals the usual surface area for smooth
  surfaces (divergence theorem), and that smooth surfaces give the same infimum (Sard's theorem), is standard
  but not formalized here.
- **M6** assumes the integrals of a spherical harmonic; that such functions exist is not proved in Lean.
- **M7** concerns symmetric spheres only: "outermost" means outermost among them.
- **Two equal holes** closer than $M/\sqrt2$: one ellipsoid around both has area below $16\pi M^2$. The proof
  ends in polynomial inequalities, which a checker proved correct in Lean settles inside the kernel.
- **Two holes of comparable mass** closer than $0.61 M$: the same, with an ellipsoid about the centre of mass. The
  30% is a limit of this proof, not of the inequality. For a lighter partner than that, M14
  gives the sharp bound down to a distance between $0.5 M$ and $0.61 M$. Below that threshold, the bound is numerical
  (see [AREA_BOUNDS](docs/AREA_BOUNDS.md#numerics)), except for the lightest partners (share below about 0.5%).
- M3 and M8 are special cases of Bray's theorem, which is stronger than M3′, M8′ and M8″ as well. Their value here is
  short, elementary, checked proofs.

## Status of the problem

As of 1 January 2027, from the papers themselves:

| Case | Status |
| :--- | :--- |
| $K = 0$, one horizon component | Proved: Huisken–Ilmanen (2001) |
| $K = 0$, **any number of horizons** | Proved: Bray (2001) |
| $K \ne 0$, non-sharp universal constant | Proved in [Allen–Bryden–Kazaras–Khuri (2025)](https://arxiv.org/abs/2504.10641) |
| $K \ne 0$, "maximally parameterized" data | [Bray–Dolmen–Khuri–Schmidt (October 2026)](https://arxiv.org/abs/2610.20559), preprint |
| $K \ne 0$, general, disconnected horizons allowed | **Claimed** in an [OpenAI manuscript (27 September 2026)](https://github.com/openai/math/blob/main/preprints/The-spacetime-Penrose-inequality-and-enclosing-area-September-27-2026/paper.pdf). We found no independent confirmation |

That manuscript's [Lean companion](https://github.com/openai/math/blob/main/lean/docs/260.md)
covers a different result (replacing hyperboloidal ends), not the spacetime inequality.

$A$ must be the least *enclosing* area. With the area of the apparent horizon itself,
the inequality is false (Ben-Dov 2004).

## Numerics

Each script takes from seconds to about two minutes, and fails if its check fails. More are listed in
[docs/AREA_BOUNDS.md](docs/AREA_BOUNDS.md#numerics).

| Script | Result |
| :--- | :--- |
| [`brill_lindquist_search.py`](scripts/brill_lindquist_search.py) | 52 two-hole configurations: no violation. The ratio $A/16\pi M^2$ tends to 1 as the holes merge |
| [`bowen_york_spin.py`](scripts/bowen_york_spin.py) | One spinning hole, $K \ne 0$, $J/M^2$ up to 0.928: no violation, also with the spin term $4\pi J^2/A$ added |
| [`kerr_schwarzschild_sweep.py`](scripts/kerr_schwarzschild_sweep.py) | One spinning hole by a second solver, and 128 pairs of equal spinning holes ($J/M^2$ up to 0.915): no violation, also with the spin term. The spheres of M14, recomputed. Draws the two figures above |
| [`spherical_adversary.py`](scripts/spherical_adversary.py) | About 20,000 random data sets: no violation under the energy condition, thousands without it |
| [`second_variation.py`](scripts/second_variation.py) | The quadratic form of M6 agrees with the exact area |
| [`two_hole_axisym.py`](scripts/two_hole_axisym.py) | Two equal holes: one common surface has the least area below $d \approx 0.612 M$, and it disappears at $d \approx 0.766 M$ |
| [`sandwich_check.py`](scripts/sandwich_check.py) | 224 configurations of 2 to 8 holes: consistent with both bounds on $A$ |
| [`equal_holes.py`](scripts/equal_holes.py) | The spheres behind the bound for equal holes, 2 to 12 holes at the least allowed distance: area below $16\pi M^2$ every time |
| [`closer_holes.py`](scripts/closer_holes.py) | The spheres of M3 in 3D, 2 to 6 holes at the least allowed distance: area ≤ the proof's bound ≤ $16\pi M^2$ every time. For two equal holes, separate spheres centred at the punctures work down to $d \approx 0.607 M$ |
| [`two_holes.py`](scripts/two_holes.py) | The ellipsoid around two equal holes has area below $16\pi M^2$ up to $d = M/\sqrt2$. Round spheres and confocal ellipsoids around both holes do not |
| [`two_unequal_holes.py`](scripts/two_unequal_holes.py) | The ellipsoid of M10, recomputed from the surface for 400 pairs: area below $16\pi M^2$ every time. For mass ratios above about 7:3 the best ellipsoid fails at middle distances |
| [`unequal_hole_surfaces.py`](scripts/unequal_hole_surfaces.py) | Two unequal holes closer than $0.61 M$: one ellipsoid is enough at every distance if the lighter hole has at least about 26% of the mass, and fails below that. An egg-shaped surface or two spheres worked in all 121 cases |
| [`unequal_holes_certificate.py`](scripts/unequal_holes_certificate.py) | The surface and polynomial tables used in Lean for two holes of comparable mass, recomputed on a grid: every bound holds |
| [`centred_sphere.py`](scripts/centred_sphere.py) | The sphere of M8″ around 4,000 random clusters of 2 to 6 holes: area within the bound proved in Lean |
| [`test_function_lp.py`](scripts/test_function_lp.py) | The integral behind the constant 1.1453 stays below its bound for 54 configurations of 2 to 10 holes. A linear program puts the best constant of this method between 1.138 and 1.139 (an estimate) |
| [`optimal_surfaces.py`](scripts/optimal_surfaces.py) | Non-spherical surfaces (multipole, Cassini, level sets of $\psi$) around 2 to 6 holes, mostly closer than $M/\sqrt2$: in all 429 cases one has area at most $16\pi M^2$, up to rounding. Round spheres need a constant up to 1.0137 for two holes |

These are checks on finite samples, not proofs. The Bowen–York data have $\mathrm{tr}\, K = 0$, so
their scalar curvature is $|K|^2 \ge 0$ and the inequality without the spin term already follows from
Bray's theorem. Only the version with the spin term is a real test there.

## Build

```bash
lake exe cache get
```
```bash
lake build
```
```bash
bash scripts/verify_headline.sh
```

Toolchain: Lean 4.36.0 with Mathlib v4.36.0. Every module build is logged in `benchmarks/results.jsonl`
by `scripts/verify_and_log.py`. The layout and scripts follow
[gromov_filling_area](https://github.com/MonodeepMukherjee/gromov_filling_area).

## Next steps

1. Close the gap between M11 (any distance, constant $49/48$) and M8 (sharp, distance at least
   $0.61 M$). Spheres centred at the punctures stop near $0.6075 M$ for two equal holes, so M8 is close to the
   limit of that method. For two equal holes the sharp bound is in Lean at every distance. On paper it is
   done for clusters within $0.19 M$. M9 goes further for equal masses, and M10′ settles two holes with at least
   30% of the mass each. M14 lowers the distance for very unequal masses to between $0.5 M$ and $0.605 M$. More unequal
   pairs closer than that, and three or more holes, are open for these methods. Numerically, very unequal pairs need an egg-shaped surface, and at some distances two spheres.
2. Put the cluster bound into Lean (M8″ comes within $O(\eta^4)$ of it; the rest needs a
   deformed sphere).
3. State the general conjecture in Lean. This needs scalar curvature, ADM limits and
   enclosing cuts on a manifold.
