# Results, January 2027: closer black holes and better constants

Six theorems about Brill–Lindquist data: any number of black holes at rest, with any positive masses.
$M$ is the ADM mass, $A$ is the least area of a surface enclosing all the
punctures (the centres of the holes), and $d$ is the
smallest coordinate distance between two of them.

| Theorem | Before | Now | Lean |
| :--- | :-: | :-: | :--- |
| Sharp inequality $\sqrt{A/16\pi} \le M$ for separated punctures (M3) | $d \ge 1.5 M$ | $d \ge M/\sqrt2 \approx 0.707 M$ | [`brillLindquist_penrose_closer`](../PenroseInequality/CloserHoles.lean) |
| $\sqrt{A/16\pi} \le c\,M$ at every distance (M3′) | $c = 1.378$ | $c = 1.1453$ | [`brillLindquist_penrose_any_distance_sharper`](../PenroseInequality/SharperConstant.lean) |
| Sharp inequality, any number of holes and any masses (M8) | $d \ge 0.707 M$ | $d \ge 0.61 M$ | [`brillLindquist_penrose_separation`](../PenroseInequality/CloserStill.lean) |
| $\sqrt{A/16\pi} \le c\,M$ if all holes lie within $\delta$ of a point (M8′) | $c = 1.0566$ | $c = \sqrt{1 + (2\delta/M)^2}$, smaller than M11 for $\delta \le 0.10 M$ | [`brillLindquist_penrose_enclosed`](../PenroseInequality/EnclosingSphere.lean) |
| The same within $\eta M/2$ of the centre of mass (M8″) | $c = 1.0566$ | $c = 1 + O(\eta^4)$, smaller than M11 for $\eta \le 0.53$; $1.0147$ at $\eta = \tfrac12$ | [`brillLindquist_penrose_centred`](../PenroseInequality/CentredSphere.lean) |
| $\sqrt{A/16\pi} \le c\,M$ at every distance (M11) | $c = 1.0566$ | $c = 49/48 < 1.0209$ | [`area_penrose_near_sharp`](../PenroseInequality/AreaNearSharp.lean) |
| Sharp inequality for two equal holes | $d \ge M/\sqrt2$ | every $d$ | [`two_holes_perimeter`](../PenroseInequality/TwoHoles.lean) |
| Sharp inequality for two holes, each with at least 20% of the mass | $d \ge 0.61 M$ | every $d$ | [`area_penrose_two_unequal_four`](../PenroseInequality/TwoUnequalFour.lean) |
| Sharp inequality for two holes, each with at least 20% of the mass, second proof | $d \ge 0.61 M$ | every $d$ | [`egg_holes_area`](../PenroseInequality/EggHoles.lean) |

Sections 1 and 2 are about the first two, section 3 about M8, M8′ and M8″. The constant 1.1453 has since been
improved to 1.0566 and then to $49/48$ by other arguments: see below.

**What this is not.** These data have $K = 0$, and for $K = 0$ Bray proved the sharp inequality in full
in 2001. So none of these is a new case of the Penrose inequality. What they add is short,
elementary, machine-checked proofs. The general spacetime inequality is not proved here.

**Which area is bounded.** Holes close enough to share a common horizon (two equal holes with
$d < 0.766 M$, numerically) can have a horizon of larger area than $A$. At $d = M/\sqrt2$ it is about
$0.985 \cdot 16\pi M^2$, against $0.918$ for separate spheres. These theorems bound $A$, not that horizon;
Bray's theorem bounds both.

**Update, 2 January 2027.** The constant was improved to 1.0566, and the coarea step, which was on paper, is now in Lean, so
all these theorems hold for the least enclosing area itself. See [AREA_BOUNDS.md](AREA_BOUNDS.md). Proofs: [WRITEUP.md](WRITEUP.md).

## The constant 49/48 at any distance

For any number of holes, any positive masses and any distances, $\sqrt{A/16\pi} \le \tfrac{49}{48} M$ for the least
enclosing area $A$. Write $\psi = 1 + u$ and $S = M/2$. The proof has two parts.

- **Volume.** The set $\{u \ge s\}$ has volume at most $\tfrac{4\pi}{3}(S/s)^3$, with equality for one hole. This uses an
  isoperimetric inequality for functions, proved here from the Brunn–Minkowski inequality.
- **Flux.** As for 1.0566, $\int w(u)\lvert\nabla u\rvert^2 \le 4\pi S\int w$. With $w = (1+u)^{-8}$ on $u \ge \tfrac34$, Cauchy–Schwarz and
  the volume bound give the constant.

**With $K \ne 0$.** The same holds for $\psi = 1 + \sum \alpha_i/\lvert x - c_i\rvert + \tfrac{1}{4\pi}\int \rho(y)/\lvert x-y\rvert\,dy$ with any bounded
integrable $\rho \ge 0$, and $M$ the ADM energy. Maximal conformally flat data with $K \ne 0$ and nonnegative energy density
have this form by the Hamiltonian constraint. That step is **on paper only**. Bray's theorem needs nonnegative scalar
curvature, which maximal data with nonnegative energy density have, so this too is no new case.

**Not sharp.** For one hole the same test function gives 1.0370 in place of 1 for $A/16\pi M^2$, so most of the loss is in
the choice of a function of $\psi$. On 60 random clusters of 1 to 8 holes the integral stayed below 1.0383, and the bound
is $(49/48)^2 = 1.0421$ ([`near_sharp.py`](../scripts/near_sharp.py)). Proof in full: [WRITEUP.md](WRITEUP.md).

## Data with momentum

For maximal conformally flat data $(\psi^4\delta, \psi^{-2}\bar A)$ with any number of punctures, total momentum $P$ and ADM energy $M$ (M12):

$$\Bigl(2\sum\alpha_i\Bigr)^2 + \lvert P\rvert^2 \le M^2, \qquad \sqrt{\frac{A}{16\pi}} \le \frac{49}{48}\, M^{3/4}\bigl(M^2 - \theta\lvert P\rvert^2\bigr)^{1/8}, \quad \theta = 1 - (4/7)^6 > 0.965 .$$

So $\sqrt{A/16\pi} \le M$ as soon as $\lvert P\rvert \ge 0.4 M$.

**Idea.** Between two level sets of $\psi$, the flux of $\bar A$ is bounded by the source $\rho$ there. So momentum forces some of
the mass to lie outside the level $\psi = \tfrac74$, and the flux used for $49/48$ counts only the mass inside.

**Hypotheses.** Lean assumes $\lvert\bar A\rvert^2 \le 8\rho\psi^7$ and $\mathrm{div}\,\bar A = 0$ off the punctures in weak form. That they follow from
the constraint equations, and that $P$ is the ADM momentum, is **on paper only**.

**What this is not.** It is not sharp, and weaker than the conjectured bound by $\sqrt{M^2 - \lvert P\rvert^2}$. The data are special, so it is not the
general spacetime inequality. We make no claim of novelty.

**Check.** For one boosted Bowen–York puncture, solved numerically for six momenta, $((2\alpha)^2 + P^2)/M^2$ is between
0.80 and 0.998, as the first inequality requires ([`boosted_puncture.py`](../scripts/boosted_puncture.py)). The area bound was not
checked numerically.

## Two equal holes at every distance

From $d = M/\sqrt2$ outwards, one sphere around each hole is enough. Closer than that, use one surface
around both: an ellipsoid with half-axes $\tfrac M2(1 + \tfrac35 s)$ along the line of the holes and
$\tfrac M2(1 - \tfrac25 s)$ across it, where $s = (d/M)^2$. Areas are divided by $16\pi M^2$
([`two_holes.py`](../scripts/two_holes.py)):

| $d/M$ | this ellipsoid | best confocal ellipsoid | best round sphere |
| :-: | :-: | :-: | :-: |
| 0.1 | 0.99999 | 1.00000 | 1.00003 |
| 0.2 | 0.99991 | 1.00007 | 1.00048 |
| 0.3 | 0.99957 | 1.00035 | 1.00240 |
| 0.4 | 0.99866 | 1.00109 | 1.00728 |
| 0.5 | 0.99681 | 1.00255 | 1.01652 |
| 0.6 | 0.99369 | 1.00502 | 1.03082 |
| 0.65 | 0.99160 | 1.00669 | 1.03988 |
| 0.7 | 0.98917 | 1.00867 | 1.05014 |
| 0.7071 | 0.98880 | 1.00897 | 1.05170 |

The margin is only about $0.045\,(d/M)^4$, so the proof needs precise bounds: see
[WRITEUP.md](WRITEUP.md). Close holes have a common horizon, which can be larger than the least enclosing area
and is not bounded here.

## Two unequal holes

**Proved in Lean.** If each of two holes has at least 20% of the mass (mass ratio at most 4), then
$\sqrt{A/16\pi} \le M$ at every distance ([`TwoUnequalFour`](../PenroseInequality/TwoUnequalFour.lean), method in
[AREA_BOUNDS.md](AREA_BOUNDS.md#4-two-unequal-holes)). The surface is an ellipsoid up to ratio 2 and egg-shaped beyond. There is a second
proof with ellipsoids for a smaller range: if each hole has at least 30% of the mass, then $\sqrt{A/16\pi} \le M$ at every distance
([`UnequalHoles`](../PenroseInequality/UnequalHoles.lean), proof in the [write-up](WRITEUP.md#two-holes-of-comparable-mass-at-every-distance)).
All of this is a special case of Bray's theorem.

**The following is numerical**, and is why the ellipsoid stops at 30%. Let $q \le \tfrac12$ be the lighter hole's share of the mass. From $d = 0.61 M$
the sharp bound is a theorem (M8). Closer than that, [`unequal_hole_surfaces.py`](../scripts/unequal_hole_surfaces.py) asks
which surfaces have area below $16\pi M^2$.

| $q$ | the best ellipsoid works up to $d/M$ |
| :-: | :-: |
| 0.01 | 0.23 |
| 0.05 | 0.26 |
| 0.1 | 0.30 |
| 0.2 | 0.42 |
| 0.25 | 0.57 |
| 0.3 to 0.5 | 0.61 (the whole range) |

- **Comparable masses.** One ellipsoid is enough at every distance from $q \approx 0.257$. From $q \approx 0.276$ an explicit one
  is: centred at the centre of mass, with half-axes $\tfrac M2(1 + 2.6\,q(1-q)s)$ and $\tfrac M2(1 - 1.5\,q(1-q)s)$, $s = (d/M)^2$.
- **Very unequal masses.** Every ellipsoid is too large at middle distances, by up to about 0.1% at $d = M/2$ and $q = 0.1$.
  An egg-shaped surface (14 Legendre modes) or two separate spheres worked in all 121 cases tried. The hardest have the
  light hole near the heavy one's horizon, $d \approx M/2$: for $q = 0.005$ the margin there is about $10^{-5}$.

### An explicit egg, for a lighter share from 10%

With the origin on the axis, $\tfrac35 d$ from the heavier hole, take the surface $r = 1/p(\cos\theta)$. Here $p$ is a cubic
whose coefficients are polynomials in $d$ and $q$, written out in [`egg_surface.py`](../scripts/egg_surface.py).

- **In Lean:** the least enclosing area is at most the area of such a surface, if the holes are inside. The area is
  the integral over the unit sphere, $t = \cos\theta$, of $\sqrt{p^2 + (1-t^2)p'^2}\;p^{-3}\,\psi^4$. This is
  `IsCoareaFloor.le_axial_star` in [`StarSurface`](../PenroseInequality/StarSurface.lean). `le_star` there covers every surface
  $r = 1/F(\omega)$ for which the homogeneous extension of $F$ is Lipschitz.
- **In Lean, from 20%:** with such eggs, $\sqrt{A/16\pi} \le M$ for two holes at every distance if each has at least 20% of
  the mass ([`EggHoles`](../PenroseInequality/EggHoles.lean), proof in the [write-up](WRITEUP.md#an-egg-around-two-holes)). The eggs used there have
  other coefficients than `egg_surface.py`. This too is a special case of Bray's theorem.
- **Numerical only, 10% to 20%:** for $0.1 \le q \le 0.5$ and $d \le 0.61 M$ the area of the egg in `egg_surface.py` is below
  $16\pi M^2$, by a fraction of at least $0.030\,v^2$ with $v = 4q(1-q)(d/M)^2$, on a grid of 9,801 cases. For $q < 0.2$ the sharp bound is **not
  proved here**. A proof needs polynomial bounds of higher degree: by a linear program, 17 in $t$ at $q = 0.1$ and
  $d = 0.61 M$, against 9 at $q = 0.2$.

## 1. The sharp inequality at distance $M/\sqrt2$

Put one sphere around each hole. If their total area is at most $16\pi M^2$, so is $A$. The earlier
proof used the largest value of the conformal factor on each sphere. The new one bounds its
fourth-power mean, through an exact formula for the mean of $|x - c|^{-4}$, and uses slightly
smaller spheres.

![Area of enclosing surfaces against distance](figures/separation_thresholds.png)

*Two equal holes: area of several enclosing surfaces against distance. The dashed vertical lines are the
theorems, which hold for any number of holes and any positive masses. The curves are numerics.*

Two equal holes, area divided by $16\pi M^2$ (the sharp inequality says at most 1):

| $d/M$ | earlier spheres | new spheres | best centred spheres |
| :-: | :-: | :-: | :-: |
| 0.6 | 1.079 | 1.008 | 1.007 |
| 0.72 | 0.954 | 0.910 | 0.910 |
| 1 | 0.802 | 0.785 | 0.782 |
| 1.5 | 0.689 | 0.690 | 0.681 |
| 2.5 | 0.608 | 0.621 | 0.605 |

The new spheres are chosen for distances near $M/\sqrt2$. Beyond about $1.45 M$ the earlier ones are slightly better.

**How much room is left.** Least $d/M$ at which each argument works for two holes, where $q$ is the
smaller hole's share of the mass:

| $q$ | this proof's estimate | best spheres centred at the punctures | best two separate surfaces |
| :-: | :-: | :-: | :-: |
| 0.01 | 0.705 | 0.509 | 0.504 |
| 0.05 | 0.698 | 0.531 | 0.522 |
| 0.1 | 0.689 | 0.550 | 0.541 |
| 0.2 | 0.674 | 0.577 | 0.570 |
| 0.3 | 0.663 | 0.594 | 0.589 |
| 0.5 | 0.653 | 0.607 | 0.604 |

As $q \to 0$ the first column tends to $1/\sqrt2$, so this estimate cannot go lower for all masses.
Below the last column, one surface around both holes is needed.

**Attempts to break it.** 100 families of 2 to 6 holes in 3D, at exactly the least allowed distance:
in lines, regular shapes, clusters, and with masses differing by more than six orders of magnitude.
The area never exceeded the proof's bound, and the bound never exceeded $16\pi M^2$.

## 2. Every distance, with constant 1.1453

$$\sqrt{\frac{A}{16\pi}} \;\le\; \sqrt{\frac{18}{128\ln 2 - 75}}\; M, \qquad \sqrt{\frac{18}{128\ln 2 - 75}} \approx 1.14529$$

The area is bounded by an integral over space of a test function that depends only on the conformal
factor. The new test function switches on gradually instead of abruptly.

![Constants valid at every distance](figures/any_distance_constant.png)

*Left: constants valid at every distance. Right: the weight of each test function.*

**How far this method can go.** Keep the two estimates in the proof: $|\nabla\psi| \le \sum \alpha_i/r_i^2$, and
then a sum of radial kernels. A linear program finds the best function of $\psi$ for them:

| grid | $c$, discretized | $c$, same function on a fine grid |
| :-: | :-: | :-: |
| 20 × 40 | 1.1288 | 1.1540 |
| 40 × 80 | 1.1366 | 1.1426 |
| 80 × 160 | 1.1378 | 1.1394 |
| 160 × 320 | 1.1383 | 1.1387 |

So the best constant of this method is about 1.138 to 1.139. This is a numerical estimate, not a
rigorous bound. Other estimates do go lower: the exact flux of $\nabla\psi$ gives 1.0566 ([AREA_BOUNDS.md](AREA_BOUNDS.md)),
and with the isoperimetric inequality 49/48.

**Attempts to break it.** The integral was computed for 30 pairs of holes and 24 groups of 3 to 10.
It came within 0.02% of the bound for nearly merged holes, and never exceeded it.

## 3. Below $M/\sqrt2$: sharp to $0.61 M$, and close holes

**Why $M/\sqrt2$ was not the end.** The estimate behind M3 is not exact to first order in a small mass.
Using the exact mean of $1/|x-c|$ over a sphere removes that loss, and the sharp inequality then holds for
distances at least $0.61 M$. Spheres centred at the punctures stop near $0.6075 M$ for two equal holes, so there
is almost nothing left in that method.

**Closer than that,** one sphere around all the holes is used. If all lie within $\delta$ of a point, the
constant is at most $\sqrt{1 + (2\delta/M)^2}$. This is below $49/48$, the constant at any distance, for
$\delta \le 0.10 M$. For two holes both arguments together cover every distance with constant 1.0773. That needs no
flux argument, but $49/48$ is better.

**About the centre of mass.** There the first-order terms of all holes cancel, so the sphere of radius $M/2$ is much
better than about another point. With all holes within $\eta M/2$ of it, and $w = \eta^2/(1 - \eta)$,

$$\frac{A}{16\pi M^2} \;\le\; 1 + \frac{24 + 8w + w^2}{16} \cdot \frac{\eta^4}{5(1 - \eta^2)} .$$

| $\eta$ | 0.2 | 0.34 | 0.4 | 0.5 | 0.6 |
| :-- | :-: | :-: | :-: | :-: | :-: |
| constant on $M$, centre of mass (M8″) | 1.0003 | 1.0024 | 1.0050 | 1.0147 | 1.0398 |
| constant on $M$, any point (M8′) | 1.0199 | 1.0563 | 1.0771 | 1.1181 | 1.1662 |

If all mutual distances are at most $M/4$, then $\eta \le \tfrac12$, and the constant is at most 1.0147. A round sphere
cannot give 1 for close holes; that needs a deformed one. In 4,000 random clusters the excess came within 2% of
the bound ([`centred_sphere.py`](../scripts/centred_sphere.py)).

![Constants for two holes by mass ratio and distance](figures/capacity_constant_landscape.png)

*Left and middle: numerics, the constant of the best round spheres and of the best surface of any kind
tried. Right: the worst case over the mass ratio, with the Lean theorems in orange (before) and green (now).*

**Non-spherical surfaces (numerics).** [`optimal_surfaces.py`](../scripts/optimal_surfaces.py) minimises the area among
multipole deformations, Cassini ovals and level sets of $\psi$. Each area is an upper bound for the least
enclosing area.

![Enclosing surfaces and their areas](figures/optimal_enclosing_surfaces.png)

*Top: the best surface of each kind, in a plane through both holes. Bottom: their areas.*

Area divided by $16\pi M^2$, for two holes:

| masses | $d/M$ | one round sphere | round sphere per hole | level set of $\psi$ | Cassini oval | multipole, one surface | multipole, one per hole |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 1 : 1 | 0.2 | 1.0005 | 2.6551 | 1.0000 | 0.9999 | 0.9999 | 2.5304 |
| 1 : 1 | 0.45 | 1.0113 | 1.2203 | 0.9994 | 0.9977 | 0.9977 | 1.2098 |
| 1 : 1 | 0.58 | 1.0275 | 1.0283 | 0.9975 | 0.9936 | 0.9936 | 1.0239 |
| 1 : 1 | 0.61 | 1.0325 | 0.9975 | 0.9966 | 0.9921 | 0.9921 | 0.9938 |
| 1 : 1 | 0.707 | 1.0517 | 0.9183 | 0.9921 | 0.9848 | 0.9848 | 0.9160 |
| 1 : 4 | 0.2 | 1.0002 | – | 1.0000 | 1.0000 | 1.0000 | 1.7847 |
| 1 : 4 | 0.45 | 1.0063 | 1.1112 | 1.0001 | 1.0002 | 0.9988 | 1.0984 |
| 1 : 4 | 0.58 | 1.0189 | 0.9982 | 0.9999 | 1.0024 | 0.9960 | 0.9938 |
| 1 : 4 | 0.61 | 1.0233 | 0.9802 | 0.9996 | 1.0034 | 0.9948 | 0.9766 |
| 1 : 4 | 0.707 | 1.0413 | 0.9338 | 0.9972 | 1.0080 | 0.9866 | 0.9318 |

For equal masses the best Cassini oval agrees with the best multipole surface to four digits. For unequal masses it
does not, and it can exceed 1: a Cassini oval is symmetric, the holes are not.

Largest constant $\sqrt{\text{area}/16\pi M^2}$ found for each number of holes, from $d = 0.01 M$ to $M/\sqrt2$, with
equal, one dominant and random masses:

| holes | cases | round spheres | all surfaces |
| :-: | :-: | :-: | :-: |
| 2 | 21 | 1.0056 | 1.0000 |
| 3 | 21 | 1.0071 | 1.0000 |
| 4 | 21 | 1.0040 | 1.0000 |
| 5 | 21 | 1.0011 | 1.0000 |
| 6 | 21 | 1.0018 | 1.0000 |

For two holes the finer grid of the figures (324 cases) finds 1.0137 for round spheres, at $d = 0.58 M$ with equal
masses. These are checks on finite samples, not proofs: the "round" column is the largest value found,
not a bound for every configuration.

**No violation.** In all 429 cases some surface has area at most $16\pi M^2$, up to a rounding error below
$10^{-9}$, as Bray's theorem requires. Surfaces around clusters are needed for this. With only one common surface or
one per hole, a configuration of three holes, two close and one further off, had nothing below 1.048.

**Very close holes on a line: sharp.** Let any number of holes, with any positive masses, lie on a line within $M/80$ of their
centre of mass (M13). Then $\sqrt{A/16\pi} \le M$ for the least enclosing area. The round sphere of radius $S = M/2$ is not good
enough here: its area is too large by a multiple of $q^2$, where $q = \sum \alpha_i z_i^2/S^3$ is the quadrupole moment. The
surface $r = S(1 + \tfrac57 q P_2(\cos\theta))$ has area at most $16\pi M^2$.

Two steps are in Lean: the estimate of that area with all error terms, and the fact that $A$ is at most the area of any
enclosing star-shaped surface of revolution ([`RevolutionSurface`](../PenroseInequality/RevolutionSurface.lean)). In 3,602 random clusters
the surface had $1 - \text{area}/16\pi M^2$ between $0.05702\,q^2$ and $0.05715\,q^2$; second-order theory gives $\tfrac{2}{35} q^2 \approx 0.05714\,q^2$. The round sphere was too large in every case
([`collinear_cluster.py`](../scripts/collinear_cluster.py)). $M/80$ is what the error bounds allow, not a real limit. Holes off a line need
another surface. These data have $K = 0$, so Bray's theorem covers them.

**Where the gap is now.**

| | proved here | numerics |
| :--- | :-: | :-: |
| sharp constant, any number of holes | $d \ge 0.61 M$ | every distance tried |
| sharp constant, holes on a line | also if all $d \le M/80$ | every distance tried |
| all holes within $\delta$ of a point | $\min(\tfrac{49}{48}, \sqrt{1 + (2\delta/M)^2})$ | 1 |
| all mutual distances at most $M/4$ | 1.0147 | 1 |
| every distance | $49/48$ | 1 with deformed surfaces, around clusters if needed; for two holes 1.0137 with round spheres |

For two equal holes the sharp constant is proved at every distance (see above). On paper it is also done for holes
within a diameter of $0.19 M$ ([AREA_BOUNDS.md](AREA_BOUNDS.md#on-paper-only)).

## 4. More figures

![Two holes merging](figures/merging_holes.png)

*Two equal holes at four distances, with the least-area enclosing surface found numerically. At
$0.6 M$ one common surface already has less area than two separate ones.*

![Embedding of the Schwarzschild equatorial plane](figures/isometric_embedding.png)

*The equatorial plane of one Schwarzschild black hole, drawn so that lengths are correct. The throat has
area exactly $16\pi M^2$: equality in the Penrose inequality.*

![One spinning hole](figures/spin.png)

*One spinning Bowen–York hole, where $K \ne 0$. Numerics for 11 spins. Here $\mathrm{tr}\, K = 0$, so the
lower curve has to stay below 1 by Bray's theorem; only the upper one, with the spin term, is a real test.*

![Second variation](figures/second_variation.png)

*Near one black hole, the change of area to second order (M6). For $\ell \ge 3$, both the round sphere
and the level set of $\psi$ have too much area.*

All figures are 7680 × 4320. To redraw one:
```bash
pip install matplotlib pillow && python3 scripts/make_figures.py separation_thresholds
```

## 5. How to check

```bash
lake exe cache get && lake build && bash scripts/verify_headline.sh
```
```bash
python3 scripts/closer_holes.py && python3 scripts/test_function_lp.py && python3 scripts/optimal_surfaces.py && python3 scripts/two_holes.py && python3 scripts/centred_sphere.py
```

The first must end with `[PASS]`. It fails if any of them depends on anything
beyond Lean's three standard axioms.
