# Bounds for the least enclosing area itself

Results of 2 January 2027. They concern any number of black holes at rest (Brill–Lindquist data) with positive
masses $m_i = 2\alpha_i$, total mass $M = \sum m_i$ and coordinate distances $d_{ij}$, unless a section
says otherwise.

**What this is not.** These data have $K = 0$, where Bray proved the sharp inequality in 2001. Nothing here is a
new case of the Penrose inequality, and the general spacetime inequality is not proved here. We make no
claim of novelty: see [Related work](#related-work).

## What changed

Until now one step was on paper: that the least enclosing area $A$ is at most the infimum $C$ of
$\int \psi^4 \lvert\nabla f\rvert$. It is now proved in Lean. So the theorems hold for $A$ itself, defined as the
infimum of the De Giorgi perimeter in the metric $\psi^4\delta$ over bounded sets that
contain a neighbourhood of every puncture ([`AreaDefinition`](../PenroseInequality/AreaDefinition.lean)).

A second, independent proof of this step was merged at the same time, for the least perimeter over *open* sets
([`Perimeter`](../PenroseInequality/Perimeter.lean), [`PerimeterLower`](../PenroseInequality/PerimeterLower.lean)). The constants 1.0566 and $49/48$ and the lower bounds
hold for both definitions ([`AreaComparison`](../PenroseInequality/AreaComparison.lean)). Theorems listed here are in the namespace `Penrose.Area`.

| Statement | Condition | Lean |
| :--- | :--- | :--- |
| $\sqrt{A/16\pi} \le M$ | all distances at least $M/\sqrt2$ | [`area_penrose_closer`](../PenroseInequality/Sandwich.lean) |
| $\sqrt{A/16\pi} \le M$ | all distances at least $0.61 M$ | [`area_penrose_separation`](../PenroseInequality/EnclosingSphere.lean) |
| $\sqrt{A/16\pi} \le M$ | $n$ equal holes, distances at least $\frac{M}{2n}\sqrt{(1+\sqrt n)^2+\frac1n}$ | [`area_penrose_equal`](../PenroseInequality/EqualHoles.lean) |
| $\sqrt{A/16\pi} \le M$ | two holes at any distance, mass ratio at most 4 | [`area_penrose_two_unequal_four`](../PenroseInequality/TwoUnequalFour.lean) |
| $\sqrt{A/16\pi} \le M$ | two holes at any distance, each with at least 30% of the mass | [`unequal_holes_area`](../PenroseInequality/UnequalHoles.lean) |
| $\sqrt{A/16\pi} \le M$ | two holes at any distance, each with at least 20% of the mass | [`egg_holes_area`](../PenroseInequality/EggHoles.lean) |
| $\sqrt{A/16\pi} \le \sqrt{1 + (2\delta/M)^2}\,M$ | all holes within $\delta$ of a point | [`area_penrose_enclosed`](../PenroseInequality/EnclosingSphere.lean) |
| $\sqrt{A/16\pi} \le M$ | any number of holes on a line, all distances at most $M/80$ | [`area_penrose_collinear_diameter`](../PenroseInequality/AreaCollinear.lean) |
| $\sqrt{A/16\pi} \le 1.0147\,M$ | all mutual distances at most $M/4$ | [`area_penrose_diameter`](../PenroseInequality/CentredSphere.lean) |
| $\sqrt{A/16\pi} \le \tfrac{49}{48}\,M$ | none | [`area_penrose_near_sharp`](../PenroseInequality/AreaNearSharp.lean) |
| $(A/16\pi)^4 \le (\tfrac{49}{48})^8 M^6 (M^2 - \theta\lvert P\rvert^2)$, $\theta = 1 - (4/7)^6$ | momentum $P$, $K \ne 0$, two constraint hypotheses: [RESULTS.md](RESULTS.md#data-with-momentum) | [`puncture_area_penrose_momentum`](../PenroseInequality/AreaMomentum.lean) |
| $\sqrt{A/16\pi} \le 1.0566\,M$ (before: 1.1453), by a shorter proof | none | [`area_penrose_flux`](../PenroseInequality/Sandwich.lean) |
| $A \le (1 + \tfrac{11}{40}(2 - D^2))\,16\pi M^2$ | distances at least $DM/2$, $1 \le D \le \sqrt2$ | [`area_le_nearConstant`](../PenroseInequality/Sandwich.lean) |
| $A \ge 16\pi \sum m_i^2$ | none | [`sum_sq_le_leastEnclosingArea`](../PenroseInequality/LowerBound.lean) |
| $A \ge 16\pi\bigl[\sum m_i^2 + \sum_{i<j} 2 m_i m_j \frac{\mu_{ij}}{\mu_{ij} + d_{ij}}\bigr]$, $\mu_{ij} = \frac{m_i + m_j}{2}$ | none | [`interaction_le_area`](../PenroseInequality/Sandwich.lean) |
| $A \ge 16\pi M^2 \frac{M + d}{M + 2d}$ | two equal holes | [`two_equal_le_area`](../PenroseInequality/Sandwich.lean) |
| $A = 16\pi M^2$ | one hole | [`leastEnclosingArea_single`](../PenroseInequality/Sandwich.lean) |
| $A \to 16\pi \sum m_i^2$ | fixed masses, all distances tend to infinity | [`tendsto_area_far`](../PenroseInequality/Sandwich.lean) |

The bound with $D$ beats $49/48$ only for distances above about $0.68 M$, where the sharp bound from $0.61 M$ is
better still. That one and the bound with $\delta$ are explained in [RESULTS.md](RESULTS.md).

![Two-sided bounds for two equal holes](figures/sandwich_bounds.png)

*Two equal holes at every distance. Straight lines are theorems; the curve is numerical.*

**Which area.** $A$ encloses the punctures. It is at most the area of the outermost horizon and can be smaller, so the
upper bounds do not bound the horizon area. Bray's theorem does.

**What stays on paper here.** For a set with $C^1$ boundary that avoids the punctures, the perimeter equals the
surface integral $\int \psi^4\, d\mathcal H^2$. This is the divergence theorem.

## How the proofs go

### 1. The coarea step: $A \le C$

Let $f$ be a test function: Lipschitz, with compact support, and 1 near the punctures. Each set $\{f > t\}$, $0 < t < 1$,
encloses the punctures. Let $J(t)$ be the integral of $\psi^4\lvert\nabla f\rvert$ over $\{f \le t\}$. It increases
with $t$, so it has a derivative almost everywhere. Testing with a thin ramp in $f$ shows that the perimeter of
$\{f > t\}$ is at most $J'(t)$. And $\int_0^1 J' \le J(1) - J(0)$, so some slice has area at most
$\int \psi^4\lvert\nabla f\rvert$. Only this half of the coarea formula is needed.

![The coarea step](figures/coarea_levels.png)

*Some slice is no larger than the average slice. The areas in this example are numerical.*

### 2. The constant 1.0566 at any distance

Write $u = \psi - 1$ and $S = \sum\alpha_i$. The earlier proof used $\lvert\nabla u\rvert \le \sum \alpha_i/r_i^2$, which
loses a lot between two holes. The new one uses an exact identity instead: for a weight $w$ of bounded
support in $(0, \infty)$,

$$\int w(u)\,\lvert\nabla u\rvert^2 \, dx = 4\pi S \int_0^\infty w .$$

Take $w(u) = (u - \tfrac12)_+ (1 + u)^{-8}$, cut off at a large height. With the Cauchy–Schwarz inequality, and Jensen's for
the convex function $(u - \tfrac12)_+$,

$$C \le \frac{27\sqrt7}{64}\cdot 16\pi M^2, \qquad \sqrt{\tfrac{27\sqrt7}{64}} < 1.0566 .$$

The isoperimetric inequality improves this to $49/48 < 1.0209$, now also in Lean:
[RESULTS.md](RESULTS.md#the-constant-4948-at-any-distance).
Details: [notes](notes/any_distance_constant.md).

### 3. Three or more equal holes

Let all $\alpha_i = a$, so $M = 2na$, and put a sphere of radius $r = a/\sqrt n$ about each puncture. The estimate behind M3 gives

$$\text{area} \le 4\pi r^2\Bigl(1 + \frac ar + \frac{(n-1)a}{\sqrt{d^2 - r^2}}\Bigr)^4 .$$

If $d \ge a\sqrt{(1+\sqrt n)^2 + 1/n}$, the last term is at most $\sqrt n - 1$ and the bracket at most $2\sqrt n$. So each area is at
most $64\pi n a^2$, and the total at most $64\pi n^2a^2 = 16\pi M^2$. The distance needed, rounded up:

| $n$ | 3 | 4 | 10 | 100 |
| :-: | :-: | :-: | :-: | :-: |
| $d/M$ | 0.466 | 0.381 | 0.209 | 0.056 |

For arbitrary masses the sharp bound needs $0.61$. For two equal holes it holds at every distance, so there this adds nothing.

### 4. Two unequal holes

**Mass ratio at most 2.** From $0.61 M$ on, M8 applies. Closer than that, one ellipsoid encloses both holes.
Take $M = 2$, the centre of mass at the origin, the holes at $z_1$ and $-z_2$ on an axis, and $v = z_1z_2$. The half-axes are

$$1 + \tfrac{7}{10}v \ \text{ along the axis}, \qquad 1 - \tfrac{37}{100}v \ \text{ across it.}$$

1. A polynomial in $v$, $z$ and the axis coordinate $t$ bounds the inverse distance from the ellipsoid to a hole, and
   another bounds the area factor.
2. Weighted by the masses, the two distance bounds add up to a polynomial in $t$, $v$ and $z_1 - z_2$.
3. The area is at most the integral of a polynomial over the unit sphere. It is at most $(1 - 0.011v^2)\,16\pi M^2$ at
   the corners where it was evaluated; Lean proves that it is at most $16\pi M^2$.

Each step is a polynomial inequality in up to three variables, checked by Lean's kernel. To be fast enough, the check
evaluates the polynomial once at a very large number and reads its coefficients off as digits
([`PolyPack`](../PenroseInequality/PolyPack.lean), with a proof that this is sound). No axiom is added.

An ellipsoid is not enough for very unequal masses. Once the smaller hole has less than about 30% of the mass, the best
one has area above $16\pi M^2$ at some middle distances (numerically, by up to 0.6%).

**Mass ratio 2 to 4.** Here the surface is $R(d, t)\,\omega$, with $t$ the axis coordinate of the unit vector $\omega$,
$d$ the distance and $R$ a polynomial of degree 5 in $d$ and in $t$. Unlike an ellipsoid it can be wider at one end.

1. [`RadialSurface`](../PenroseInequality/RadialSurface.lean) proves that the least enclosing area is at most
   $\int R\sqrt{R^2 + (1 - t^2)R'^2}\;\psi^4$ over the unit sphere, for any such surface around the punctures. The
   proof is a change of variables in space, so no theory of surface integrals is used.
2. Let $q$ be the mass share of the smaller hole. The range $\frac15 \le q \le \frac13$ is cut into three cells, at
   $\frac{9}{40}$ and $\frac14$. Each has its own $R$, and polynomials in $d$, $q$, $t$ that bound the area element
   and the two inverse distances.
3. [`SurfaceCell`](../PenroseInequality/SurfaceCell.lean) and
   [`SurfaceCellBound`](../PenroseInequality/SurfaceCellBound.lean) prove once that valid data gives the theorem.
   The kernel then checks the data of each cell. A cell with more unequal masses needs new data, no new proof.
4. The integral over the sphere is also done on digits: the coefficient of each power of $t$ is a block of digits of
   one large number ([`PolyMean`](../PenroseInequality/PolyMean.lean)).

For ratios above 4 we expect the same method to work for a while, with polynomials of higher degree. Numerically,
surfaces of this kind exist down to a mass share of about 5%. We have no certificate there, and the limit of a very
small second hole near the horizon of the first needs another idea.

### 5. Lower bounds by a calibration

The field $X = 16\sum \alpha_i^2\,(x - c_i)/\lvert x - c_i\rvert^3$ has no divergence away from the punctures, and
$\lvert X\rvert \le 16u^2 \le (1 + u)^4 = \psi^4$. All its flux, $64\pi\sum\alpha_i^2 = 16\pi\sum m_i^2$, leaves through
every enclosing surface. So no such surface has less area than that. Larger weights still satisfy
$\lvert X\rvert \le \psi^4$ when the distances are used, and give the interaction term.
Details: [notes](notes/lower_bound_with_interaction.md).

![Calibration field](figures/calibration_field.png)

*The field stays below the area density, and all its flux must escape.*

## Spherical symmetry, $K \ne 0$ allowed

These extend M1. All assume spherical symmetry; they are classical mathematics, now checked in Lean.

| Statement | Lean |
| :--- | :--- |
| **Trapped spheres allowed.** If some sphere is weakly trapped, an outermost horizon exists among the symmetric spheres, and it satisfies $\sqrt{A/16\pi} \le M$ | [`exists_penrose`](../PenroseInequality/PositiveMass.lean) |
| **Positive mass.** $M \ge 0$ for data with a regular centre, and $M = 0$ forces $\mu = J = 0$ | [`positive_mass`, `vacuum_of_mass_zero`](../PenroseInequality/PositiveMass.lean) |
| **Charge.** $M \ge \frac{\rho}{2} + \frac{Q^2}{2\rho}$ for a horizon of area radius $\rho$, with equality for Reissner–Nordström | [`penrose_charged`](../PenroseInequality/Charged.lean), [`reissnerNordstrom_equality`](../PenroseInequality/ReissnerNordstrom.lean) |
| **Cosmological constant.** $M \ge \frac{\rho}{2}\bigl(1 - \frac{\Lambda\rho^2}{3}\bigr)$, where $M$ is the limit of $m - \Lambda\rho^3/6$ | [`penrose_lambda`](../PenroseInequality/SphericalLambda.lean) |
| **Dimension $n \ge 3$.** $M \ge \frac12 (A/\omega_{n-1})^{(n-2)/(n-1)}$, sharp | [`penrose`, `penrose_sharp`](../PenroseInequality/SphericalHigherDim.lean) |

For $\Lambda$, equality is attained in Lean for the mass defined as above, in an example where that mass comes from $K$.
For $\Lambda > 0$ the hypotheses keep the area radius bounded.

![Mass is monotone](figures/monotone_mass.png)
![Charged horizons](figures/charged_horizon.png)
![Cosmological constant](figures/lambda_mass.png)
![Dimensions 3 to 8](figures/dimension_constants.png)

## On paper only

Each was written by one AI agent and re-derived by another. None is in Lean, and no person has refereed them. Where $K = 0$, the
sharp bound itself is Bray's.

| Result | Kind of proof |
| :--- | :--- |
| Two equal holes, **any** distance $d > 0$ (**now also in Lean**, by a different proof: [`TwoHoles`](../PenroseInequality/TwoHoles.lean)): an explicit enclosing surface has area below $16\pi M^2$ | two separate computer-assisted proofs: [`two_hole_certificate.py`](../scripts/two_hole_certificate.py) (exact fractions), [`interval_two_holes.py`](../scripts/interval_two_holes.py) (interval arithmetic). [Notes](notes/two_equal_holes.md) |
| Any number of holes within coordinate diameter $0.19 M$ (two holes: $0.24 M$): the same. **In Lean** for holes on a line within $M/80$ of their centre of mass ([`AreaCollinear`](../PenroseInequality/AreaCollinear.lean)) | computer-assisted: [`small_diameter_certificate.py`](../scripts/small_diameter_certificate.py). [Notes](notes/small_clusters.md) |
| $A$ of two clusters together is at least the sum of their separate $A$, if each fits in a ball of radius 0.55 times its own mass parameter. **Open in general** | by hand. [Notes](notes/superadditivity.md) |
| For large distances, $A = 16\pi\bigl[\sum m_i^2 + \sum_{i<j} m_i m_j (m_i + m_j)/d_{ij}\bigr]$ up to second order in $1/d$ | by hand. [Notes](notes/lower_bound_with_interaction.md) |

**Not closed:** three or more holes, or two with a lighter partner below 20% of the mass, that are closer than $0.61 M$ (for $n$ equal holes, than the distance in section 3) but not within $0.19 M$ ($0.24 M$ for two). There
the elementary bounds stay above 1.

**What failed.**
- Adding the best fields of two clusters can exceed $\psi^4$ far away, so this gives no general superadditivity.
- No round sphere about the midpoint of two equal holes has area as small as $16\pi M^2$, at any distance.
- The surface used for small clusters has too much area for some clusters of diameter $0.5 M$.

## Numerics

Checks on finite samples in floating point, not proofs. Each script exits with an error if its check fails.

| Script | Result |
| :--- | :--- |
| [`two_hole_axisym.py`](../scripts/two_hole_axisym.py) | Two equal holes: one common surface takes over at $d \approx 0.6119 M$, where $A \approx 0.9920 \cdot 16\pi M^2$. The common surface disappears at $d \approx 0.7662 M$ |
| [`two_hole_unequal.py`](../scripts/two_hole_unequal.py) | 80 pairs with unequal masses: between the bounds |
| [`sandwich_check.py`](../scripts/sandwich_check.py) | 224 configurations of 2 to 8 holes: a surface with area at most $16\pi M^2$ was found every time, and never one below $16\pi\sum m_i^2$. In one case the first search found only $1.033$; trying every grouping of the holes gave $0.988$ |
| [`surface_cells.py`](../scripts/surface_cells.py) | The surfaces of section 4 for mass ratios 2 to 4, recomputed for 1,200 pairs, and their polynomial bounds at 600,000 random points |
| [`two_unequal_holes.py`](../scripts/two_unequal_holes.py) | The ellipsoid of section 4 for 400 pairs, and its polynomial bounds at 200,000 random points |
| [`equal_holes.py`](../scripts/equal_holes.py) | The spheres of section 3 for 2 to 12 equal holes at the least allowed distance: at most $0.989 \cdot 16\pi M^2$ |
| [`calibration_check.py`](../scripts/calibration_check.py) | $\lvert X\rvert \le \psi^4$ at 9.6 million points |
| [`coarea_check.py`](../scripts/coarea_check.py) | The coarea identity, to 0.04% |
| [`shell_limit.py`](../scripts/shell_limit.py) | Many small holes spread over a shell |
| [`merger_energy.py`](../scripts/merger_energy.py) | Lower and upper bounds on $1 - \sqrt{A/16\pi}/M$ for 153 configurations |
| [`higher_dim_bl.py`](../scripts/higher_dim_bl.py) | Two holes in higher dimensions |
| [`charged_spherical.py`](../scripts/charged_spherical.py), [`lambda_spherical.py`](../scripts/lambda_spherical.py), [`higher_dim_spherical.py`](../scripts/higher_dim_spherical.py) | Random data for the extensions: no violation under the hypotheses, violations without the energy condition |

![Merging](figures/merging_film.png)
![Three dimensions](figures/three_d_horizons.png)
![Five holes](figures/conformal_landscape.png)
![Three masses](figures/mass_simplex.png)
![Spherical mean](figures/sphere_mean_identity.png)

## Maps

![Status of the problem](figures/problem_status_map.png)
![Modules](figures/proof_map.png)

All figures are 7680 × 4320. To redraw one:
```bash
pip install numpy scipy matplotlib pillow && python3 scripts/figures8k/sandwich_bounds.py
```

## Related work

- For separate horizons, the bound $A_i > 16\pi m_i^2$ goes back to Gibbons; see
  [Dain, Weinstein and Yamada (2011)](https://arxiv.org/abs/1012.4190).
- That a least area equals a largest flux is classical (Federer, Strang, Nozawa); see
  [Headrick and Hubeny](https://arxiv.org/abs/1710.09516) for the Riemannian version.
- We did not find the bound for a common surface, or the interaction term, in a limited search. The papers were
  seen only as search excerpts, not read in full, so this says nothing about novelty.

## How this was made

AI agents worked on separate questions: proofs, Lean files, numerics, figures and attempts at refutation. The plan was 100
agents; 79 were started in the first two waves, and many were cut off by a usage limit. The rest of the work was done with at most
four at a time. The Lean results do not depend on trusting any of them: the kernel checks the proofs, and
[`verify/Headline.lean`](../verify/Headline.lean) restates the main statements. The paper results do.

```bash
lake exe cache get && lake build && bash scripts/verify_headline.sh
```
