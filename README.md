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
| M3′ | **The same at any distance: no separation condition** | $\sqrt{18/(128 \ln 2 - 75)} < 1.1453$ on $M$, **not sharp** | positive masses only | [`SharperConstant`](PenroseInequality/SharperConstant.lean) `brillLindquist_penrose_any_distance_sharper` |
| M3″ | M3 and M3′ **with no hypothesis about an area**, when $A$ is defined as the infimum of $\int \psi^4 \lvert\nabla f\rvert$ over test functions $f$ | as in M3, M3′ | as in M3, M3′ | [`Capacity`](PenroseInequality/Capacity.lean) `capacity_penrose_closer`, `capacity_penrose_any_distance` |
| M3‴ | That $A$ is at least $64\pi\alpha_i^2$ for every hole, so it is positive. For one black hole it is exactly $16\pi M^2$: equality | exact for one hole | positive masses only | [`CapacityLower`](PenroseInequality/CapacityLower.lean) `le_enclosingCapacity`, `enclosingCapacity_one` |
| M3⁗ | For several holes, $A \ge 64\pi\sum_{i,j} \alpha_i^2\alpha_j/(\alpha_i + \tfrac{27}{16}d_{ij}) \ge 64\pi\sum_i\alpha_i^2$, with $d_{ij}$ the distance between holes | tends to $16\pi M^2$ as the holes merge; not sharp when they are apart | positive masses only | [`CapacityInteraction`](PenroseInequality/CapacityInteraction.lean) `interaction_le_enclosingCapacity` |
| **Coarea step** | M3 and M3′ for the **least enclosing perimeter** (De Giorgi, metric $\psi^4\delta$, over bounded open sets containing the holes), with no hypothesis about it. The lower bounds hold too; for one black hole it is exactly $16\pi M^2$ | as in M3, M3′ | as in M3, M3′ | [`Perimeter`](PenroseInequality/Perimeter.lean) `perimeter_penrose_closer`, `perimeter_penrose_any_distance`; [`PerimeterLower`](PenroseInequality/PerimeterLower.lean) `enclosingPerimeter_one` |
| M7 | **M3 at a smaller distance**: any number of black holes, any positive masses | sharp | pairwise coordinate distance at least $0.61 M$ | [`CloserStill`](PenroseInequality/CloserStill.lean) `brillLindquist_penrose_separation` |
| M8 | **Two black holes at any distance** | $1.0773$ on $M$, not sharp | exactly two holes, positive masses | [`EnclosingSphere`](PenroseInequality/EnclosingSphere.lean) `brillLindquist_penrose_two` |
| M8′ | Any number of black holes, all within $\delta$ of some point | $\sqrt{1 + (2\delta/M)^2}$ on $M$, tends to 1 as they merge | positive masses only | [`EnclosingSphere`](PenroseInequality/EnclosingSphere.lean) `brillLindquist_penrose_enclosed` |
| M4 | If each of $n$ horizons satisfies the inequality alone, the total area satisfies it with a factor $1/\sqrt n$; arithmetic alone gives no better | $1/\sqrt n$ | none | [`Basic`](PenroseInequality/Basic.lean) |
| M5 | A radial Jang graph with finite slope at one sphere never blows up further out, as long as the spheres there are untrapped. Going inwards, nothing is claimed | – | spherical symmetry | [`Jang`](PenroseInequality/Jang.lean) `jang_abs_lt_one` |
| M6 | Near Schwarzschild, the least area drops by $8\varepsilon^2\frac{(l-1)(l+2)}{l^2+l+1}$ (units $4\pi S^2$) | second order | the quadratic form is derived on paper and checked numerically; only its algebra is in Lean | [`SecondVariation`](PenroseInequality/SecondVariation.lean) |

Start with [`verify/Headline.lean`](verify/Headline.lean), which restates the main theorems with
every hypothesis visible. [docs/WRITEUP.md](docs/WRITEUP.md) has the proofs in ordinary mathematics.

M3 and M3′ improve two earlier results, which are still in the library with shorter proofs:
distance at least $\tfrac32 M$ ([`BrillLindquist`](PenroseInequality/BrillLindquist.lean)
`brillLindquist_penrose`), and the constant $\sqrt{243/128} < 1.378$ at any distance
([`AnyDistance`](PenroseInequality/AnyDistance.lean) `brillLindquist_penrose_any_distance`).

M7 improves M3, and M8 improves M3′ for two holes only: for three or more holes at arbitrary distances,
1.1453 is still the best constant here. M7 and M8 are stated for the same `A` as M3 and M3′, and also for
the explicit area of M3″ and the least enclosing perimeter of the coarea step
(`perimeter_penrose_separation`, `perimeter_penrose_two`), with no hypothesis about an area.

**[docs/RESULTS.md](docs/RESULTS.md)** has the numbers and all figures for these improvements.

![Area of enclosing surfaces against distance](docs/figures/separation_thresholds.png)

*Two equal black holes: area of several enclosing surfaces against distance. Dashed vertical lines are
Lean theorems, for any number of holes and any positive masses. Curves are numerics.*

### What the formal statements do not cover

- **M1** defines $\mu$ and $J$ by the constraint equations written in spherical symmetry. Their
  derivation from a general metric is not formalized, because Mathlib has no scalar curvature.
- **The area `A` in M3 and M3′** is the least area of a surface enclosing all the punctures. Holes close
  enough to share a common horizon (two equal holes with $d < 0.766 M$, numerically) can have a horizon
  of larger area than `A`. M3 and M3′ do not bound that area; Bray's theorem does.
- **M3** bounds every number `A` that is at most the total area of each family of disjoint spheres
  centred at the punctures. The least enclosing area has this property, but that one-line
  remark is not formalized.
- **M3′** uses a different property of the least enclosing area: `A ≤ ∫ ψ⁴ |∇f|` for Lipschitz `f`
  with compact support that is 1 near the punctures. This follows from the coarea formula, which is
  not in Mathlib. The next two points replace it.
- **M3″** proves in Lean that the property used in M3′ implies the one used in M3. So both hold
  for that infimum.
- **The coarea step** proves in Lean that the least enclosing perimeter is at most that infimum. On paper
  only, and standard: for a smooth surface this perimeter is its area (divergence theorem), and allowing
  only smooth surfaces gives the same infimum (Sard's theorem).
- **M7** and **M8** use the same two properties as M3 and M3′, so the last two points apply to them too.
- M3 and M7 are special cases of Bray's theorem, which is stronger than M3′ and M8 as well. Their value here is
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

Each script takes under a minute and fails if its check fails.

| Script | Result |
| :--- | :--- |
| [`brill_lindquist_search.py`](scripts/brill_lindquist_search.py) | 52 two-hole configurations: no violation. The ratio $A/16\pi M^2$ tends to 1 as the holes merge |
| [`bowen_york_spin.py`](scripts/bowen_york_spin.py) | One spinning hole, $K \ne 0$, $J/M^2$ up to 0.928: no violation, also with the spin term $4\pi J^2/A$ added |
| [`spherical_adversary.py`](scripts/spherical_adversary.py) | About 20,000 random data sets: no violation under the energy condition, thousands without it |
| [`second_variation.py`](scripts/second_variation.py) | The quadratic form of M6 agrees with the exact area |
| [`closer_holes.py`](scripts/closer_holes.py) | The spheres of M3 in 3D, 2 to 6 holes at the least allowed distance: area ≤ the proof's bound ≤ $16\pi M^2$ every time. For two equal holes, separate spheres centred at the punctures work down to $d \approx 0.607 M$ |
| [`test_function_lp.py`](scripts/test_function_lp.py) | The integral behind M3′ stays below its bound for 54 configurations of 2 to 10 holes. A linear program puts the best constant of this method between 1.138 and 1.139 (an estimate) |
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

1. Close the remaining gap: a sharp proof below $0.61 M$, and a constant below 1.1453 for three or more
   holes at any distance. Spheres centred at the punctures stop near $0.6075 M$ for two equal holes, so M7
   is close to the limit of that method. Below it round spheres have too much area (M6 with $\eta = 0$), and
   level sets of $\psi$ do too for some masses. Numerically, a multipole-deformed surface is enough in every
   case tried, and a Cassini oval is for two equal holes. For three or more holes, a proof must also
   handle clusters: one surface around some of the holes and others around the rest.
2. Formalize the expansion behind M6.
3. State the general conjecture in Lean. This needs scalar curvature, ADM limits and
   enclosing cuts on a manifold.
