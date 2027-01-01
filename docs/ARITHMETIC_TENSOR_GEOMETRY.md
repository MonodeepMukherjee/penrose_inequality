# Tight clusters and their multipole tensors

A cluster of holes of total `Σ αᵢ = 1` (so `M = 2`), centre of mass 0, is seen from outside through its
multipole tensors. Their squared norms are

    K_l = Σᵢⱼ αᵢαⱼ |cᵢ|^l |cⱼ|^l P_l(cos ∠(cᵢ, cⱼ)) ≥ 0.

Each item says whether it is proved in Lean, on paper, or only computed.

## The area defect

**On paper, checked by quadrature.** Applying M6 in every degree, the least area near the merged
throat satisfies, to leading order as the cluster shrinks,

    1 - A/16πM² = Σ_{l ≥ 2} (l-1)(l+2) / (2(l²+l+1)(2l+1)) · K_l.

Only the first nonzero term is exact to leading order; cubic terms can exceed the later ones.
Every term is nonnegative, so to this order no tight cluster violates the inequality, whatever its shape.
On 300 random clusters of 2 to 7 holes the trial area agrees with the formula (median ratio 0.999) and
none violates the inequality.

**Lean.** For holes on a line within `M/80` of the centre of mass the inequality holds with all error
terms controlled, not just to leading order: `tight_cluster_penrose` (M8 in the [write-up](WRITEUP.md)).

[![Platonic clusters](figures/preview/platonic_clusters.jpg)](figures/platonic_clusters.jpg)

For equal holes at the vertices of a Platonic solid, at distance `δ`, symmetry kills the low tensors:

| Solid | Holes | First degree | Leading defect |
| :-- | :-: | :-: | :-- |
| Tetrahedron | 4 | 3 | `25/819 · δ⁶` |
| Octahedron | 6 | 4 | `1/36 · δ⁸` |
| Cube | 8 | 4 | `1/81 · δ⁸` |
| Icosahedron | 12 | 6 | `44/2795 · δ¹²` |
| Dodecahedron | 20 | 6 | `220/45279 · δ¹²` |

## Arithmetic

- **Lean, `exists_dvd_stability_iff`.** A prime divides some `l² + l + 1` exactly when it is 3 or 1 mod 3. On paper: these
  numbers are the eigenvalues of the stability operator of the Schwarzschild throat (in units of the
  inverse square of its area radius), and the norms of the Eisenstein integers `l - ω`.
- **Computed.** For two equal holes at `±b`, the least-area surface is a power series in `b` over ℚ. To order `b³²` no
  prime that is 2 mod 3, other than 2, divides a denominator of its shape. The area begins

      A/16πM² = 1 - (2/35)b⁴ + (24/1715)b⁶ - (10427/252105)b⁸ + …

  The series matches 6 independent numerical areas in this repository to within `2·10⁻⁹`.
- **Computed, heuristic.** Padé approximants put the nearest singularity on the positive real axis at
  `b ≈ 0.766`. This would be where the common minimal surface disappears, at separation
  `2b ≈ 1.53 = 0.766 M`. The singularities nearest to 0 are not physical: they lie at negative `b²`,
  with `|b| ≈ 0.66`.
- **Lean, `det_hankel`.** For holes on a line, the Hankel matrix of the moments `Σ αᵢzᵢᵏ` has determinant
  `Π αᵢ · Π (zⱼ - zᵢ)²`. On paper: so the number of holes can be read off as the rank
  of a larger Hankel matrix.
- **Lean, `quadrupole_j_ge`.** For a trace-free quadrupole tensor with distinct eigenvalues, the classical
  formula for the `j`-invariant of `y² = det(x - Q)` gives `j ≥ 1728`.

These arithmetic facts describe the clusters. They are not used in the area bounds.

## Reproduce

`scripts/atg_clusters.py`, `scripts/atg_series.py`, and `scripts/figures.py solids`.
