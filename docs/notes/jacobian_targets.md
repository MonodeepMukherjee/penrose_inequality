# Jacobian targets for the two-unequal-hole bound

Numerical study, run by `scripts/jacobian_targets.py`. It uses the ellipsoid family and area formula
behind `TwoUnequal.lean` (as in `scripts/two_unequal_holes.py`) to decide where the next lemma needs
the most slack. It proves nothing. No Lean file was changed, so `scripts/verify_and_log.py` was not
run for this commit.

![Jacobian targets](../figures/jacobian_targets.png)

High-resolution version: [`docs/figures/jacobian_targets.png`](../figures/jacobian_targets.png)
(7680 × 4320). Raw numbers: [`benchmarks/jacobian_targets.json`](../../benchmarks/jacobian_targets.json).

## Setup

Units $S = M/2 = 1$. Mass share $q \in [1/3, 2/3]$, separation $d \in [0.1, 1.22]$, and
$v = q(1-q)d^2$. The certified ellipsoid has half-axes $A = 1 + 0.7v$ and $B = 1 - 0.37v$.
The area is over $16\pi M^2$, as in the source script.

The quantity the certificate must keep below a constant is the defect

$$F(q,d) = \frac{\text{area}(q,d) - 1}{v^2}.$$

The Jacobian enters in three places:

1. $\nabla F$, by central differences, on an $81 \times 81$ grid.
2. The Jacobian of the raw map $(q,d) \mapsto (\text{area} - 1,\ v)$, with its condition number
   $\kappa = \sigma_1/\sigma_2$.
3. A bounded L-BFGS-B search for the worst point, started from the best grid point.

## Results

| Quantity | Value |
| :--- | :--- |
| Range of $F$ over the box | $[-0.05703,\ -0.02803]$ |
| Least-negative point (refined) | $q = 1/3$, $d = 1.22$ (and $q = 2/3$ by symmetry) |
| $F$ there | $-0.028031$ |
| On the boundary of the box | yes |
| $\nabla F$ there | $(-0.2908,\ 0.0341)$ |
| Steepest point for $\nabla F$ | $q = 2/3$, $d = 1.22$, $\lvert\nabla F\rvert \approx 0.293$ |
| Raw-map condition number, median | about $8.5 \times 10^2$ |
| Raw-map condition number, most extreme | capped at $10^6$, near $d = 0.1$ |

What these say:

- **The bound holds with margin across the whole box.** $F < 0$ everywhere, so the area of this
  ellipsoid is below $16\pi M^2$ in the scanned range. The smallest margin is $0.028$.
- **There is no interior bottleneck.** $\nabla F$ does not vanish at any interior grid point, and
  the worst point lies on the edge $d = 1.22$ of the scanned box. The binding constraint is the box
  itself, not a critical point of $F$.
- **Sensitivity is almost all in the mass share.** At the worst point $\partial_q F \approx -0.29$
  and $\partial_d F \approx 0.03$, so a small change in $q$ moves the bound roughly eight times as
  much as the same change in $d$.
- **$F$ is symmetric under $q \leftrightarrow 1-q$**, as expected from the two holes being
  interchangeable.
- **The conditioning is a coordinate effect.** $\partial v/\partial q = (1-2q)d^2$ vanishes on
  $q = 1/2$, and both components of the raw map vanish as $d \to 0$. So $\kappa$ diverges on the
  symmetry line and at small separation. It says more about the choice of coordinates than about
  the bound, so it is a weaker target than $\nabla F$ and the box-edge result.

## Targets for the Lean work

1. **Extend the lemma past $d = 1.22$.** The margin is smallest there, and the box stops at that
   edge. A proof that covers $d \le 1.22$ only leaves the worst corner of the scanned region
   unexplained beyond it. Check whether $F$ stays negative for $d$ a little above $1.22$.
2. **Spend the effort on the $q$-direction near $q = 1/3$ and $q = 2/3$.** That is where
   $\lvert\nabla F\rvert$ is largest. A split lemma that isolates the mass-share dependence near the
   ends of the range is the natural next step.
3. **Do not chase $\kappa$ near $q = 1/2$ or $d \to 0$.** Those are coordinate degeneracies. A
   reparametrisation in $(v, d)$ or in the mass imbalance would remove them before any lemma is
   designed around them.

## Limits

- **One family.** $F$ is the area of the fixed ellipsoid $A = 1 + 0.7v$, $B = 1 - 0.37v$, not of the
  least enclosing surface. A margin here says nothing about surfaces outside this family.
- **Numerics, not proof.** Every value comes from a 200-point Gauss–Legendre quadrature and finite
  differences with step $10^{-6}$. The Lean proof depends on none of it.
- **Scope.** The two-unequal-hole bound is the certified statement in `TwoUnequal.lean`. The general
  spacetime theorem is not proved here. The steps behind this study are on paper only.

## Reproduce

```
python3 scripts/jacobian_targets.py                          # 8K figure and JSON (about 4 s)
python3 scripts/jacobian_targets.py --out /tmp/preview --dpi 120   # quick preview
```
