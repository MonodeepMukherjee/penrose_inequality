# The Penrose inequality for multiple black holes, in Lean 4

Machine-checked special cases of

$$M \;\ge\; \sqrt{\frac{A}{16\pi}},$$

where $M$ is the ADM mass and $A$ is the least area needed to enclose the black holes. For the
multi-hole results below (M3, M3′, M7–M10), $A$ is the least area enclosing all the **punctures**; see
[the caveat](#what-the-formal-statements-do-not-cover). The Lean
kernel is the only judge: no `sorry`, no custom axioms, and every headline theorem is
audited with `#print axioms`.

**This repository does not prove the general spacetime inequality.** See [Status](#status-of-the-problem).

## What is proved

| # | Theorem | Constant | Hypotheses | Lean |
| :-: | :--- | :-: | :--- | :--- |
| M1 | **Spacetime inequality in spherical symmetry**, with $K \ne 0$, and what equality forces | sharp | dominant energy condition, apparent-horizon boundary, no future- or past-trapped sphere outside, $K$ decays | [`Spherical`](PenroseInequality/Spherical.lean) `penrose`, `rigidity` |
| M2 | Schwarzschild attains equality. A flat Schwarzschild slice has $M = 0$ and $A = 16\pi m^2$, so **the decay of $K$ cannot be dropped** | exact | none | [`Schwarzschild`](PenroseInequality/Schwarzschild.lean) |
| M3 | **Any number of black holes, any masses** (Brill–Lindquist data, $K = 0$) | sharp | pairwise coordinate distance at least $0.61M$ | [`CloseSeparated`](PenroseInequality/CloseSeparated.lean) `brillLindquist_penrose_of_close`; shorter proof at distance $M$ in [`Separated`](PenroseInequality/Separated.lean) |
| M3′ | **The same at any distance: no separation condition** | $\sqrt{243/128} < 1.378$ on $M$, **not sharp** | positive masses only | [`AnyDistance`](PenroseInequality/AnyDistance.lean) `brillLindquist_penrose_any_distance` |
| M7 | **Any number of punctures at any distance, with $K \ne 0$ allowed** (maximal conformally flat data) | $49/48 < 1.021$ on $M$, **not sharp** | positive masses; source $\rho = -\Delta\psi \ge 0$ bounded and integrable | [`Punctures`](PenroseInequality/Punctures.lean) `puncture_penrose_near_sharp` |
| M8 | **A tight cluster on a line**: any number of holes, any masses | sharp | on an axis through the centre of mass, within $M/80$ of it | [`TightCluster`](PenroseInequality/TightCluster.lean) `tight_cluster_penrose` |
| M9 | **Energy, momentum and bare mass**: $(2\sum\alpha_i)^2 + \lvert P\rvert^2 \le M^2$, and the area bound $\sqrt{A/16\pi} \le \tfrac{49}{48} M^{3/4}(M^2 - \theta \lvert P\rvert^2)^{1/8}$ with $\theta = 1 - (4/7)^6 > 0.965$ | **not sharp** | as M7, with $\mu \ge 0$ and no matter current off the punctures; any momenta and spins | [`Momentum`](PenroseInequality/Momentum.lean) `bareMass_momentum_le`, [`MomentumArea`](PenroseInequality/MomentumArea.lean) |
| M10 | **Scalar curvature of either sign** (data that are not maximal): $\sqrt{A/16\pi} \le \tfrac{49}{48}\bigl(M + \tfrac1{2\pi}\int q\bigr)$ whenever $\rho + q \ge 0$ | **not sharp**, with a penalty | $q \ge 0$ bounded with bounded support; $q = \tau^2\psi^5/12$ works for $\tau = \mathrm{tr} K$ | [`NonMaximal`](PenroseInequality/NonMaximal.lean) `nonmaximal_penrose` |
| M4 | If each of $n$ horizons satisfies the inequality alone, the total area satisfies it with a factor $1/\sqrt n$; arithmetic alone gives no better | $1/\sqrt n$ | none | [`Basic`](PenroseInequality/Basic.lean) |
| M5 | A radial Jang graph with finite slope at one sphere never blows up further out, as long as the spheres there are untrapped. Going inwards, nothing is claimed | – | spherical symmetry | [`Jang`](PenroseInequality/Jang.lean) `jang_abs_lt_one` |
| M6 | Near Schwarzschild, the least area drops by $8\varepsilon^2\frac{(l-1)(l+2)}{l^2+l+1}$ (units $4\pi S^2$) | second order | the quadratic form is derived on paper and checked numerically; only its algebra is in Lean | [`SecondVariation`](PenroseInequality/SecondVariation.lean) |

**Proved on paper, not in Lean yet** ([write-up](docs/WRITEUP.md), M12), for Brill–Lindquist data with the sharp constant:
any cluster, of any shape, within $M/16$ of its centre of mass.

**No area hypothesis.** For M3, M7, M9 and M10, $A$ is a defined quantity,
[`enclosingArea`](PenroseInequality/EnclosingArea.lean): the infimum of the outer Minkowski content in the metric
$\psi^4\delta$ over compact sets that contain a neighbourhood of every puncture. The coarea inequality it has to
satisfy is proved in Lean, and so is its exact value $16\pi M^2$ for one hole. The final statements are in
[`Unconditional`](PenroseInequality/Unconditional.lean),
[`CloseSeparated`](PenroseInequality/CloseSeparated.lean) and
[`EnclosingPenrose`](PenroseInequality/EnclosingPenrose.lean).

M7 contains M3′ with a better constant. Two of its ingredients are not in Mathlib and may be useful
elsewhere: the three-dimensional Brunn–Minkowski inequality
([`BrunnMinkowski`](PenroseInequality/BrunnMinkowski/Space.lean)) and a sharp isoperimetric inequality for
functions, proved without the coarea formula ([`Isoperimetric`](PenroseInequality/Isoperimetric.lean)).

[![Constants and checks for the 49/48 bound](docs/figures/preview/near_sharp_bound.jpg)](docs/figures/near_sharp_bound.jpg)

Start with [`verify/Headline.lean`](verify/Headline.lean), which restates the main theorems with
every hypothesis visible. [docs/WRITEUP.md](docs/WRITEUP.md) has the proofs in ordinary mathematics.
[docs/ARITHMETIC_TENSOR_GEOMETRY.md](docs/ARITHMETIC_TENSOR_GEOMETRY.md) covers tight clusters and their
multipole tensors.

### What the formal statements do not cover

- **M1** defines $\mu$ and $J$ by the constraint equations written in spherical symmetry. Their
  derivation from a general metric is not formalized, because Mathlib has no scalar curvature.
- **M3, M3′, M7–M10: what `A` is.** `A` is the least area of a surface enclosing all the **punctures**,
  that is, separating the other asymptotic ends from ours. It is at most the least area enclosing the
  outermost minimal surface or apparent horizon, and can be strictly smaller when holes are close.
  These results are therefore weaker than the Penrose inequality for the horizon, even apart
  from the constant.
- **M7**: `M` is the ADM **energy**. For nonzero total momentum this is weaker than a bound by the mass
  $\sqrt{E^2 - |P|^2}$. M9 gains part of the difference: for $|P| > 0.4E$ it is stronger than
  $\sqrt{A/16\pi} \le E$, which is what Bray's theorem gives. It is still weaker than a bound by the mass. That `ρ = |Ā|²ψ⁻⁷/8 + 2πEψ⁵` by the Hamiltonian constraint, and that Bowen–York
  puncture data satisfy the hypotheses, is on paper only. Such data have nonnegative scalar
  curvature, so Bray's theorem applies to them too and is sharp. This is **not** the general
  spacetime inequality with constant 49/48.
- **M9** takes two consequences of the constraints as hypotheses: `|Ā|² ≤ 8ρψ⁷`, and the momentum constraint
  in weak form, which also defines `P`. That they hold for puncture data, and that `P` is the ADM momentum, is on
  paper. A bound by $\sqrt{E^2-|P|^2}$ with a constant below $10^{18}$ is known for general data
  ([Allen–Bryden–Kazaras–Khuri](https://arxiv.org/abs/2504.10641)); here the data are special and the constant is
  explicit and close to 1. We did not find M9 in the literature, but our search was short.
- **M10** is not a Penrose inequality: the right side has an extra term. That `ρ + τ²ψ⁵/12 ≥ 0` follows from the
  constraint when the energy density is nonnegative is on paper. A related theorem with negative scalar
  curvature is in [arXiv:1108.4042](https://arxiv.org/abs/1108.4042).
- **M8**: the area of a surface of revolution is defined by the classical formula, and `A` is at most the area
  of each such surface around the axis that encloses the punctures.
- **`enclosingArea`** is proved equal to the classical area for round balls only. That it agrees with the least area
  of smooth enclosing surfaces in general is on paper. M8 does not use it.
- M3 and M8 are special cases of Bray's theorem, which is stronger than M3′ as well. Their value here is
  short, elementary, checked proofs.

## Gallery

Each preview links to the 7680 × 4320 image.

| | |
| :-: | :-: |
| [![Two holes](docs/figures/preview/two_holes_geodesics.jpg)](docs/figures/two_holes_geodesics.jpg) | [![Ricci tensor](docs/figures/preview/ricci_tensor_field.jpg)](docs/figures/ricci_tensor_field.jpg) |
| Geodesics of the time-symmetric slice of two holes, traced for every pixel. Orange and green are the two other ends. These are paths in space, not light rays in spacetime | Eigenvector field of the Ricci tensor in a plane through two holes; colour is the size of the eigenvalues |

[![Platonic clusters](docs/figures/preview/platonic_clusters.jpg)](docs/figures/platonic_clusters.jpg)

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

Each script takes seconds and fails if its check fails.

| Script | Result |
| :--- | :--- |
| [`brill_lindquist_search.py`](scripts/brill_lindquist_search.py) | 52 two-hole configurations: no violation. The ratio $A/16\pi M^2$ tends to 1 as the holes merge |
| [`bowen_york_spin.py`](scripts/bowen_york_spin.py) | One spinning hole, $K \ne 0$, $J/M^2$ up to 0.928: no violation, also with the spin term $4\pi J^2/A$ added |
| [`spherical_adversary.py`](scripts/spherical_adversary.py) | About 20,000 random data sets: no violation under the energy condition, thousands without it |
| [`second_variation.py`](scripts/second_variation.py) | The quadratic form of M6 agrees with the exact area |
| [`near_sharp.py`](scripts/near_sharp.py) | The flux identity, volume bound and final bound of M7, with $K = 0$, on 60 random clusters of up to 8 holes: no violation beyond sampling error |
| [`boosted_puncture.py`](scripts/boosted_puncture.py) | One boosted puncture, $K \ne 0$, $\lvert P\rvert/E$ up to 0.90: the inequalities of M9 between $E$, $P$ and the bare mass hold |
| [`sharp_certificates.py`](scripts/sharp_certificates.py) | Exact rational certificates for the last steps of M11 and M12, and 200 random configurations: no violation |
| [`atg_clusters.py`](scripts/atg_clusters.py) | Multipole formula for tight clusters against quadrature; 300 random clusters, no violation |
| [`atg_series.py`](scripts/atg_series.py) | Exact rational area series of two merging holes, matched to 6 independent areas |

These are checks on finite samples, not proofs.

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

Figures (8K): `python3 scripts/figures.py`, which needs a C compiler and Matplotlib.

Toolchain: Lean 4.36.0 with Mathlib v4.36.0. Every module build is logged in `benchmarks/results.jsonl`
by `scripts/verify_and_log.py`. The layout and scripts follow
[gromov_filling_area](https://github.com/MonodeepMukherjee/gromov_filling_area).

## Next steps

1. Prove M9 with the mass $\sqrt{E^2-|P|^2}$ and a uniform constant, and bound the area of the horizon instead of the
   area enclosing the punctures.
2. Close the gap between M7 (any distance, constant 49/48) and M3, M8 (sharp, separated or tight). For holes
   close together, round spheres have too much area (M6 with $\eta = 0$). Level sets of $\psi$ have too
   much area for some clusters, such as four equal holes at the vertices of a small tetrahedron (M6 with
   $\eta = \varepsilon$, $l = 3$), though not for all. A sharp proof for every cluster needs other surfaces.
3. Formalize the expansion behind M6.
4. State the general conjecture in Lean. This needs scalar curvature, ADM limits and
   enclosing cuts on a manifold.
