# Two holes with mass ratio above 4: first numerical check (not a proof)

Setting as in `scripts/surface_cells.py`: units `S = M/2 = 1`, smaller-hole mass share `q`, surface
`R(d, t) ω` with the polynomial `R` of `CellFifth.lean`. The ratio 4 corresponds to `q = 1/5`,
ratio 5 to `q = 1/6`.

## What the existing certificate covers

`CellFifth.lean` gives valid bounds `F`, `P`, `Q` only for share `q ∈ [0.2000, 0.2252]`.

## What still holds below share 1/5, with the same surface `R`

Checked on a grid of 12 shares and 40 distances `d` in `[0.1, 1.22]`, with 20 to 200 quadrature nodes
in `t`:

| share range | worst `(area − 1)/v²` | holes inside at the poles |
|---|---|---|
| 0.200 to 0.225 | −0.048 | margin 0.32 |
| 0.180 to 0.200 | −0.041 | margin 0.28 |
| 0.167 to 0.180 | −0.032 | margin 0.28 |

So the area inequality itself, with the Fifth-cell surface, still holds numerically at share 1/6
(ratio 5).

## What fails

The inverse-distance bounds do not extend. On a random sample of 400 000 points:

| share range | least gap `F` | least gap `P` | least gap `Q` |
|---|---|---|---|
| 0.200 to 0.225 | −1e−15 | −4e−16 | −6e−16 |
| 0.167 to 0.200 | −1e−15 | **−6.0e−2** | **−4.3e−3** |

A gap is a slack, so a negative value is a violation. `F` still holds, and `P` and `Q` fail.

## Status and next step

This is a numerical finding, not a proof for ratio 5. The surface `R` is not the obstacle. The proof
needs new polynomials `P`, `Q` (and possibly `F`) for share `[1/6, 1/5]`, fitted by linear programming as
in `surface_cells.py`, with a new Lean cell. No Lean was written here.

## Fit attempts for P and Q on share [1/6, 1/5]

* Monomial basis `d^a q^b t^e` with `a ≤ 10`, `b ≤ 3`, `e ≤ 10` (484 unknowns, as in `CellFifth`):
  the LP did not finish within 900 s, and its first round had 11 123 violations with least gap −0.18.
* Chebyshev basis with `a, e ≤ 6`, `b ≤ 3` (196 unknowns), 1500 starting samples, 6 rounds of
  adding violated points: **did not converge**. After round 6, `P` still had 617 violations (least gap
  −1.4e−2), and `Q` had 993 (least gap −5.3e−5).

So no valid `P`, `Q` was found in these attempts. Nothing was saved as a result. The next attempt
would need a larger basis or a staged fit, for example over a narrower share range, and a longer
time budget. `scripts/fit_cell_inverse_distances.py` contains the attempt.

* Larger Chebyshev basis (`a, e ≤ 10`, `b ≤ 3`, 484 unknowns), 3000 starting samples, 20 rounds:
  **did not converge** either. After round 20, `P` had 104 violations (least gap −1.9e−4), and
  `Q` had 4781 violations in its last round (least gap −1.3e−6, oscillating between rounds).
  The cutting-plane loop alternates between adding and dropping violated points, so the LP does not settle.
  Nothing was accepted, and the saved output was deleted.
