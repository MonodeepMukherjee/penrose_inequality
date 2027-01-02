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
