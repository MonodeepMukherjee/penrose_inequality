/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.UnequalHoles

/-!
# Schwarzschild spheres around very unequal black holes

One hole of mass `m` in isotropic coordinates has its throat at `r = m / 2`, with area `16π m²`,
and every other sphere about the puncture is larger (`throat_le`, `throat_eq_iff`).

Let one hole carry the share `1 - y` of the mass and let the others, its satellites, carry `y`
together; `S = ∑ α = M / 2`.

* `capacity_penrose_satellites`: for `y ≤ 3 / 10` the sharp bound `√(A / 16π) ≤ M` holds if all
  distances are at least `S (1 + 9 √y / 20 - 3 y / 25)`. This is less than the distance `1.22 S`
  of `capacity_penrose_separation`, and tends to `S = M / 2` as `y → 0`. The surfaces are
  spheres slightly inside the throats that the holes would have alone.
* `capacity_penrose_satellites_near`: for `y ≤ 1 / 8`, `√(A / 16π) ≤ (1 + y / 6) M` if all the
  satellites are within `S` of the large hole, by one sphere about it that encloses them all, or if
  all distances are at least `S`.
* `capacity_penrose_light_companion`: so for two holes, the lighter with share `y ≤ 1 / 8`, the
  constant is `1 + y / 6` at every distance. It is at most the `49 / 48` of
  `Area.area_penrose_near_sharp`.
* `capacity_penrose_pair`: what is known for two holes with the sharp constant.

Two holes with a lighter share below `3 / 10`, closer than the distance above, are **not** covered
by a sharp bound here. These data have `K = 0`, where Bray's theorem gives the sharp bound at every
distance; it is not proved here.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Metric

/-! ### One hole: the isotropic throat -/

/-- Area of the sphere of isotropic radius `r` about one hole of mass `m`. -/
theorem conformalSphereArea_isotropic (m : ℝ) (c : E3) {r : ℝ} (hr : 0 < r) :
    conformalSphereArea (fun x => 1 + m / 2 / ‖x - c‖) c r
      = 4 * π * (r * (1 + m / (2 * r)) ^ 2) ^ 2 := by
  have h : ∀ ω : sphere (0 : E3) 1, r ^ 2 * (1 + m / 2 / ‖c + r • (ω : E3) - c‖) ^ 4
      = (r * (1 + m / (2 * r)) ^ 2) ^ 2 := fun ω => by
    rw [add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere ω, mul_one, norm_of_nonneg hr.le,
      div_div]
    ring
  simp only [conformalSphereArea, h, integral_const, sphere_measure_univ, smul_eq_mul]

/-- The throat `r = m / 2` has the area `16π m²` of a sphere of Schwarzschild radius `2 m`. -/
theorem throat_area {m : ℝ} (hm : 0 < m) (c : E3) :
    conformalSphereArea (fun x => 1 + m / 2 / ‖x - c‖) c (m / 2) = 4 * π * (2 * m) ^ 2 := by
  rw [conformalSphereArea_isotropic m c (by positivity)]
  field_simp
  ring

/-- The area radius `r (1 + m / 2r)²` exceeds `2 m` by `(r - m / 2)² / r`. -/
theorem isotropic_radius_eq (m : ℝ) {r : ℝ} (hr : 0 < r) :
    r * (1 + m / (2 * r)) ^ 2 = 2 * m + (r - m / 2) ^ 2 / r := by
  field_simp
  ring

/-- **The throat has the least area among the spheres about the puncture.** -/
theorem throat_le {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (c : E3) :
    16 * π * m ^ 2 ≤ conformalSphereArea (fun x => 1 + m / 2 / ‖x - c‖) c r := by
  have h : 0 ≤ (r - m / 2) ^ 2 / r := by positivity
  rw [conformalSphereArea_isotropic m c hr, isotropic_radius_eq m hr]
  calc 16 * π * m ^ 2 = 4 * π * (2 * m) ^ 2 := by ring
    _ ≤ _ := by gcongr; linarith

/-- Only the throat has this area. -/
theorem throat_eq_iff {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (c : E3) :
    conformalSphereArea (fun x => 1 + m / 2 / ‖x - c‖) c r = 16 * π * m ^ 2 ↔ r = m / 2 := by
  constructor
  · intro h
    have h0 : 0 ≤ (r - m / 2) ^ 2 / r := by positivity
    rw [conformalSphereArea_isotropic m c hr, isotropic_radius_eq m hr,
      show 16 * π * m ^ 2 = 4 * π * (2 * m) ^ 2 by ring] at h
    have h1 := mul_left_cancel₀ (by positivity) h
    have h2 := (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h1
    have h3 : (r - m / 2) ^ 2 / r = 0 := by linarith
    have h4 := (div_eq_zero_iff.1 h3).resolve_right hr.ne'
    linarith [pow_eq_zero_iff two_ne_zero |>.1 h4]
  · rintro rfl
    rw [throat_area hm]
    ring

/-! ### One-variable inequalities -/

/-- Least distance, over `S`, for satellites with total mass share `y`. -/
noncomputable def satelliteDistance (y : ℝ) : ℝ := 1 + 9 / 20 * √y - 3 / 25 * y

/-- Bound used for the satellites, where the third and fourth powers of `b` are relaxed. -/
def lightBound (A b e q : ℝ) : ℝ :=
  A ^ 4 + 4 * A ^ 3 * b * e + b ^ 2 * (3 * A ^ 2 * (e ^ 2 + q) + 4 * A * (e * q) + q ^ 2)

/-- Each satellite costs at most its share of the bound for all of them. -/
theorem mul_meanBound_le {A e q x y : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e) (hq : 0 ≤ q) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ 3 / 10) :
    x * meanBound A (1 - x) e q ≤ y * lightBound A (1 - y) e q := by
  have h1 : x * (1 - x) ≤ y * (1 - y) := by nlinarith
  have h2 : x * (1 - x) ^ 2 ≤ y * (1 - y) ^ 2 := by
    have h : y * (1 - y) ^ 2 - x * (1 - x) ^ 2
        = (y - x) * (1 - 2 * (x + y) + (x ^ 2 + x * y + y ^ 2)) := by ring
    have h3 : 0 ≤ 1 - 2 * (x + y) + (x ^ 2 + x * y + y ^ 2) := by
      nlinarith [sq_nonneg (x + y), sq_nonneg (x - y), mul_nonneg hx (hx.trans hxy)]
    have := mul_nonneg (sub_nonneg.2 hxy) h3
    linarith
  have h3 : x * (1 - x) ^ 3 ≤ y * (1 - y) ^ 2 := by
    refine le_trans ?_ h2
    have : 0 ≤ x * (1 - x) ^ 2 := by positivity
    nlinarith
  have h4 : x * (1 - x) ^ 4 ≤ y * (1 - y) ^ 2 := by
    refine le_trans ?_ h3
    have : 0 ≤ x * (1 - x) ^ 3 := mul_nonneg hx (pow_nonneg (by linarith) 3)
    nlinarith
  calc x * meanBound A (1 - x) e q
      = A ^ 4 * x + 4 * A ^ 3 * e * (x * (1 - x))
        + 3 * A ^ 2 * (e ^ 2 + q) * (x * (1 - x) ^ 2)
        + 4 * A * (e * q) * (x * (1 - x) ^ 3) + q ^ 2 * (x * (1 - x) ^ 4) := by
        rw [meanBound]; ring
    _ ≤ A ^ 4 * y + 4 * A ^ 3 * e * (y * (1 - y))
        + 3 * A ^ 2 * (e ^ 2 + q) * (y * (1 - y) ^ 2)
        + 4 * A * (e * q) * (y * (1 - y) ^ 2) + q ^ 2 * (y * (1 - y) ^ 2) := by gcongr
    _ = y * lightBound A (1 - y) e q := by rw [lightBound]; ring

/-- The large hole, `y = s²`. -/
theorem large_area_le {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 11 / 20) :
    ((1 - s ^ 2) / (1 + s ^ 2)) ^ 2 / 16 * meanBound (2 + s ^ 2) (s ^ 2)
      (1 / (1 + 9 / 20 * s - 3 / 25 * s ^ 2))
      (1 / ((1 + 9 / 20 * s - 3 / 25 * s ^ 2) ^ 2 - ((1 - s ^ 2) / (1 + s ^ 2)) ^ 2))
      ≤ 1 - s ^ 4 * (81 / 20 - 2 * s - 7 / 5 * s ^ 2) := by
  have hz : 0 ≤ 11 / 20 - s := by linarith
  have hk : 0 < 1 + 9 / 20 * s - 3 / 25 * s ^ 2 := by nlinarith
  have hX : 0 < 1 + s ^ 2 := by positivity
  have hW : 0 < (1 + 9 / 20 * s - 3 / 25 * s ^ 2) ^ 2 * (1 + s ^ 2) ^ 2 - (1 - s ^ 2) ^ 2 := by
    have h2 : 1 < 1 + 9 / 20 * s - 3 / 25 * s ^ 2 := by nlinarith
    have h3 : 1 - s ^ 2 < (1 + 9 / 20 * s - 3 / 25 * s ^ 2) * (1 + s ^ 2) := by
      nlinarith [pow_pos h0 2]
    have h4 : 0 ≤ 1 - s ^ 2 := by nlinarith
    have := pow_lt_pow_left₀ h3 h4 two_ne_zero
    rw [mul_pow] at this
    linarith
  have hQ : 1 / ((1 + 9 / 20 * s - 3 / 25 * s ^ 2) ^ 2 - ((1 - s ^ 2) / (1 + s ^ 2)) ^ 2)
      = (1 + s ^ 2) ^ 2
        / ((1 + 9 / 20 * s - 3 / 25 * s ^ 2) ^ 2 * (1 + s ^ 2) ^ 2 - (1 - s ^ 2) ^ 2) := by
    rw [div_pow, sub_div' (by positivity), one_div_div]
  rw [hQ]
  have key : 1 - s ^ 4 * (81 / 20 - 2 * s - 7 / 5 * s ^ 2)
      - ((1 - s ^ 2) / (1 + s ^ 2)) ^ 2 / 16 * meanBound (2 + s ^ 2) (s ^ 2)
      (1 / (1 + 9 / 20 * s - 3 / 25 * s ^ 2)) ((1 + s ^ 2) ^ 2
        / ((1 + 9 / 20 * s - 3 / 25 * s ^ 2) ^ 2 * (1 + s ^ 2) ^ 2 - (1 - s ^ 2) ^ 2))
      = s ^ 5 * (
        115964116992000000000000000000000000 / 13109994191499930367061460371 * (11 / 20 -
        s) ^ 27 + 5399393976975360000000000000000000000 / 13109994191499930367061460371 *
        s ^ 1 * (11 / 20 - s) ^ 26 + 102547670531938713600000000000000000000 /
        13109994191499930367061460371 * s ^ 2 * (11 / 20 - s) ^ 25 +
        1144146494082273771520000000000000000000 / 13109994191499930367061460371 * s ^ 3 *
        (11 / 20 - s) ^ 24 + 8696570212287464593162240000000000000000 /
        13109994191499930367061460371 * s ^ 4 * (11 / 20 - s) ^ 23 +
        48736312687299336255465062400000000000000 / 13109994191499930367061460371 * s ^ 5
        * (11 / 20 - s) ^ 22 + 19212413986525637707762237440000000000000 /
        1191817653772720942460132761 * s ^ 6 * (11 / 20 - s) ^ 21 +
        66558267898440071737797876121600000000000 / 1191817653772720942460132761 * s ^ 7 *
        (11 / 20 - s) ^ 20 + 188347123809524532742241548605849600000000 /
        1191817653772720942460132761 * s ^ 8 * (11 / 20 - s) ^ 19 +
        442312613021369693151091184464822272000000 / 1191817653772720942460132761 * s ^ 9
        * (11 / 20 - s) ^ 18 + 871890813176408297603189180482348646400000 /
        1191817653772720942460132761 * s ^ 10 * (11 / 20 - s) ^ 17 +
        15998197787781029856412531350571874254848000 / 13109994191499930367061460371 * s ^
        11 * (11 / 20 - s) ^ 16 + 22707689808585102386661491746291071057920000 /
        13109994191499930367061460371 * s ^ 12 * (11 / 20 - s) ^ 15 +
        27519263616757387986800644696043200101416960 / 13109994191499930367061460371 * s ^
        13 * (11 / 20 - s) ^ 14 + 28518758458016314172200792484452405613690880 /
        13109994191499930367061460371 * s ^ 14 * (11 / 20 - s) ^ 13 +
        126342214031290673565477919023181318704447488 / 65549970957499651835307301855 * s
        ^ 15 * (11 / 20 - s) ^ 12 + 95533535396947761032514149006549200474873856 /
        65549970957499651835307301855 * s ^ 16 * (11 / 20 - s) ^ 11 +
        27924283577073705277024550889596157393222912 / 29795441344318023561503319025 * s ^
        17 * (11 / 20 - s) ^ 10 + 607665550546496671492523614200816049584128 /
        1191817653772720942460132761 * s ^ 18 * (11 / 20 - s) ^ 9 +
        173574827984334488572794698795314565084609376 / 744886033607950589037582975625 * s
        ^ 19 * (11 / 20 - s) ^ 8 + 330254590036969094439985930681719224448225888 /
        3724430168039752945187914878125 * s ^ 20 * (11 / 20 - s) ^ 7 +
        2587905392587014186153710433986004436884078739 / 93110754200993823629697871953125
        * s ^ 21 * (11 / 20 - s) ^ 6 + 1451557989416403113195279178402574783786768096 /
        204843659242186411985335318296875 * s ^ 22 * (11 / 20 - s) ^ 5 +
        37081212436252717823777407196618355222554840832 /
        25605457405273301498166914787109375 * s ^ 23 * (11 / 20 - s) ^ 4 +
        5958605659773351432998561945100055652107452416 /
        25605457405273301498166914787109375 * s ^ 24 * (11 / 20 - s) ^ 3 +
        18169937431310145773134168474669954916220141568 /
        640136435131832537454172869677734375 * s ^ 25 * (11 / 20 - s) ^ 2 +
        1539328726995733948383190724001087141860868096 /
        640136435131832537454172869677734375 * s ^ 26 * (11 / 20 - s) ^ 1 +
        344253072128639320068938918352145258230317056 /
        3200682175659162687270864348388671875 * s ^ 27)
      / (16 * (1 + s ^ 2) ^ 2 * (1 + 9 / 20 * s - 3 / 25 * s ^ 2) ^ 2
        * ((1 + 9 / 20 * s - 3 / 25 * s ^ 2) ^ 2 * (1 + s ^ 2) ^ 2 - (1 - s ^ 2) ^ 2) ^ 2) := by
    rw [meanBound]
    have h2 := hW.ne'
    have h3 := hk.ne'
    have h4 := hX.ne'
    set W := (1 + 9 / 20 * s - 3 / 25 * s ^ 2) ^ 2 * (1 + s ^ 2) ^ 2 - (1 - s ^ 2) ^ 2 with hWd
    set k := 1 + 9 / 20 * s - 3 / 25 * s ^ 2 with hkd
    set X := 1 + s ^ 2 with hXd
    field_simp
    rw [hWd, hkd, hXd]
    ring
  rw [← sub_nonneg, key]
  positivity

/-- The satellites, `y = s²`. -/
theorem light_area_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 11 / 20) :
    1 / (16 * (2 - 7 / 10 * s) ^ 2) * lightBound (1 + (2 - 7 / 10 * s)) (1 - s ^ 2)
      (1 / (1 + 9 / 20 * s - 3 / 25 * s ^ 2)) (26 / 25 / (1 + 9 / 20 * s - 3 / 25 * s ^ 2) ^ 2)
      ≤ 81 / 20 - 2 * s - 7 / 5 * s ^ 2 := by
  have hz : 0 ≤ 11 / 20 - s := by linarith
  have hk : 0 < 1 + 9 / 20 * s - 3 / 25 * s ^ 2 := by nlinarith
  have hw : 0 < 2 - 7 / 10 * s := by linarith
  have key : 81 / 20 - 2 * s - 7 / 5 * s ^ 2
      - 1 / (16 * (2 - 7 / 10 * s) ^ 2) * lightBound (1 + (2 - 7 / 10 * s)) (1 - s ^ 2)
      (1 / (1 + 9 / 20 * s - 3 / 25 * s ^ 2)) (26 / 25 / (1 + 9 / 20 * s - 3 / 25 * s ^ 2) ^ 2)
      = s ^ 0 * (
        6383206400000000 / 3138428376721 * (11 / 20 - s) ^ 12 + 54403891200000000 /
        3138428376721 * s ^ 1 * (11 / 20 - s) ^ 11 + 20986301440000000 / 285311670611 * s
        ^ 2 * (11 / 20 - s) ^ 10 + 64577748469760000 / 285311670611 * s ^ 3 * (11 / 20 -
        s) ^ 9 + 163077193407289600 / 285311670611 * s ^ 4 * (11 / 20 - s) ^ 8 +
        325823190561973120 / 285311670611 * s ^ 5 * (11 / 20 - s) ^ 7 +
        12024967081736381928 / 7132791765275 * s ^ 6 * (11 / 20 - s) ^ 6 +
        12559022078667250454 / 7132791765275 * s ^ 7 * (11 / 20 - s) ^ 5 +
        17988767231808182164273 / 14265583530550000 * s ^ 8 * (11 / 20 - s) ^ 4 +
        13235208261719894258738 / 22289974266484375 * s ^ 9 * (11 / 20 - s) ^ 3 +
        94666680324708814705604 / 557249356662109375 * s ^ 10 * (11 / 20 - s) ^ 2 +
        151977651029251590214784 / 6129742923283203125 * s ^ 11 * (11 / 20 - s) ^ 1 +
        819118205511365798677504 / 766217865410400390625 * s ^ 12)
      / (16 * (2 - 7 / 10 * s) ^ 2 * (1 + 9 / 20 * s - 3 / 25 * s ^ 2) ^ 4) := by
    rw [lightBound]
    have h2 := hk.ne'
    have h3 := hw.ne'
    set k := 1 + 9 / 20 * s - 3 / 25 * s ^ 2 with hkd
    set w := 2 - 7 / 10 * s with hwd
    field_simp
    rw [hkd, hwd]
    ring
  rw [← sub_nonneg, key]
  positivity

/-- One sphere of radius `S (1 + 3 y / 2)` about the large hole, satellites within `S`. -/
theorem shell_area_le {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1 / 8) :
    (1 + 3 / 2 * y) ^ 2 / 16 * meanBound (1 + (1 - y) / (1 + 3 / 2 * y)) y (1 / (1 + 3 / 2 * y))
      (1 / ((1 + 3 / 2 * y) ^ 2 - 1)) ≤ (1 + y / 6) ^ 2 := by
  have hz : 0 ≤ 1 / 8 - y := by linarith
  have hR : 0 < 1 + 3 / 2 * y := by positivity
  have hV : 0 < (1 + 3 / 2 * y) ^ 2 - 1 := by nlinarith
  have key : (1 + y / 6) ^ 2 - (1 + 3 / 2 * y) ^ 2 / 16
      * meanBound (1 + (1 - y) / (1 + 3 / 2 * y)) y (1 / (1 + 3 / 2 * y))
      (1 / ((1 + 3 / 2 * y) ^ 2 - 1))
      = y ^ 3 * (
        393216 / 1 * (1 / 8 - y) ^ 5 + 1916928 / 1 * y ^ 1 * (1 / 8 - y) ^ 4 + 3652224 / 1
        * y ^ 2 * (1 / 8 - y) ^ 3 + 3371928 / 1 * y ^ 3 * (1 / 8 - y) ^ 2 + 5951295 / 4 *
        y ^ 4 * (1 / 8 - y) ^ 1 + 62563119 / 256 * y ^ 5)
      / (16 * (1 + 3 / 2 * y) ^ 2 * ((1 + 3 / 2 * y) ^ 2 - 1) ^ 2) := by
    rw [meanBound]
    have h2 := hV.ne'
    have h3 := hR.ne'
    set V := (1 + 3 / 2 * y) ^ 2 - 1 with hVd
    set R := 1 + 3 / 2 * y with hRd
    field_simp
    rw [hVd, hRd]
    ring
  rw [← sub_nonneg, key]
  positivity

/-- Separate spheres at distance at least `S`. -/
theorem touching_area_le {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1 / 8) :
    ((1 - y) / (1 + y)) ^ 2 / 16 * meanBound (2 + y) y 1 (1 / (1 - ((1 - y) / (1 + y)) ^ 2))
      + y ^ 2 / (16 * (7 / 4) ^ 2) * lightBound (1 + 7 / 4) (1 - y) 1 (26 / 25)
      ≤ (1 + y / 6) ^ 2 := by
  have hz : 0 ≤ 1 / 8 - y := by linarith
  have hQ : 1 / (1 - ((1 - y) / (1 + y)) ^ 2) = (1 + y) ^ 2 / (4 * y) := by
    rw [div_pow, one_sub_div (by positivity), one_div_div]
    congr 1
    ring
  have key : (1 + y / 6) ^ 2 - (((1 - y) / (1 + y)) ^ 2 / 16 * meanBound (2 + y) y 1
      ((1 + y) ^ 2 / (4 * y))
      + y ^ 2 / (16 * (7 / 4) ^ 2) * lightBound (1 + 7 / 4) (1 - y) 1 (26 / 25))
      = y ^ 1 * (
        1835008 / 3 * (1 / 8 - y) ^ 6 + 855082692608 / 275625 * y ^ 1 * (1 / 8 - y) ^ 5 +
        1772688126464 / 275625 * y ^ 2 * (1 / 8 - y) ^ 4 + 638673397568 / 91875 * y ^ 3 *
        (1 / 8 - y) ^ 3 + 1133353388792 / 275625 * y ^ 4 * (1 / 8 - y) ^ 2 + 691058811451
        / 551250 * y ^ 5 * (1 / 8 - y) ^ 1 + 74665597431 / 490000 * y ^ 6)
      / (16 * (1 + y)) := by
    rw [meanBound, lightBound]
    field_simp
    ring
  rw [hQ, ← sub_nonneg, key]
  positivity

/-! ### Spheres about a puncture -/

variable {ι : Type*} [Fintype ι] {α : ι → ℝ} {c : ι → E3}

/-- Area of a sphere about `c i`, when the other punctures have distances from it that are all at
least `k S` or all at most `δ S`. -/
theorem conformalSphereArea_puncture_le (hα : ∀ i, 0 < α i) {i : ι} {S ρ e q : ℝ}
    (hS : ∑ k, α k = S) (hρ : 0 < ρ) (he : 0 < e)
    (h : ∀ j ≠ i, ∃ m N, 0 ≤ m ∧ m < N ∧ RadiusDistance (S * ρ) (dist (c i) (c j)) m N ∧
      1 / N ≤ e / S ∧ 1 / (N ^ 2 - m ^ 2) ≤ q / S ^ 2) :
    conformalSphereArea (brillLindquist α c) (c i) (S * ρ)
      ≤ 64 * π * S ^ 2 * (ρ ^ 2 / 16 * meanBound (1 + α i / S / ρ) (1 - α i / S) e q) := by
  classical
  have hai := hα i
  have hS0 : 0 < S := by rw [← hS]; exact hai.trans_le (le_sum_alpha hα i)
  have hr0 : 0 < S * ρ := by positivity
  have hsum : ∑ j ∈ univ.erase i, α j = S - α i := by
    rw [← hS, ← add_sum_erase univ α (mem_univ i)]
    ring
  have hψ : ∀ ω : sphere (0 : E3) 1, brillLindquist α c (c i + (S * ρ) • (ω : E3))
      = (1 + α i / (S * ρ)) + ∑ j ∈ univ.erase i, α j / ‖c i + (S * ρ) • (ω : E3) - c j‖ :=
    fun ω => by
      rw [brillLindquist, ← add_sum_erase univ _ (mem_univ i), ← add_assoc, add_sub_cancel_left,
        norm_smul, norm_eq_of_mem_sphere ω, mul_one, norm_of_nonneg hr0.le]
  refine (conformalSphereArea_le_meanBound (univ.erase i) (ψ := brillLindquist α c) (p := c i)
    (b := α) (c := c) hr0 (by positivity) (by positivity : 0 < e / S) (fun j _ => (hα j).le) hψ
    fun j hj => h j (ne_of_mem_erase hj)).trans_eq ?_
  rw [hsum, meanBound, meanBound]
  field_simp
  ring

/-- The sharp or nearly sharp bound from one sphere about each puncture. The large hole `i₀` has
share `1 - y`, its sphere has radius `S ρ`, and the satellites have radii `αⱼ / w`. -/
theorem capacity_le_of_satellites (hα : ∀ i, 0 < α i) {i₀ : ι} {S y k w : ℝ}
    (hS : ∑ k, α k = S) (hy : α i₀ = S * (1 - y)) (hy0 : 0 < y) (hy1 : y ≤ 3 / 10) (hk : 1 ≤ k)
    (hw : 8 / 5 ≤ w) (hsep : ∀ i j, i ≠ j → k * S ≤ dist (c i) (c j)) :
    (enclosingCapacity (brillLindquist α c) c).toReal
      ≤ 64 * π * S ^ 2 * (((1 - y) / (1 + y)) ^ 2 / 16 * meanBound (2 + y) y (1 / k)
          (1 / (k ^ 2 - ((1 - y) / (1 + y)) ^ 2))
        + y ^ 2 / (16 * w ^ 2) * lightBound (1 + w) (1 - y) (1 / k) (26 / 25 / k ^ 2)) := by
  classical
  have hS0 : 0 < S := by rw [← hS]; exact (hα i₀).trans_le (le_sum_alpha hα i₀)
  have hk0 : 0 < k := by linarith
  have hw0 : 0 < w := by linarith
  set ρ := (1 - y) / (1 + y) with hρd
  have hρ0 : 0 < ρ := div_pos (by linarith) (by linarith)
  have hρy : ρ ≤ 1 - y := div_le_self (by linarith) (by linarith)
  have hρk : ρ < k := by linarith
  have hsum : ∑ j ∈ univ.erase i₀, α j / S = y := by
    rw [← sum_div, div_eq_iff hS0.ne']
    have := add_sum_erase univ α (mem_univ i₀)
    linarith
  have hx0 : ∀ j, 0 < α j / S := fun j => div_pos (hα j) hS0
  have hxy : ∀ j ≠ i₀, α j / S ≤ y := fun j hj => by
    rw [← hsum]
    exact single_le_sum (f := fun j => α j / S) (fun k _ => (hx0 k).le)
      (mem_erase.2 ⟨hj, mem_univ j⟩)
  -- the radii
  let r : ι → ℝ := fun i => S * if i = i₀ then ρ else α i / S / w
  have hr0 : ∀ i, 0 < r i := fun i => by
    have := hx0 i
    simp only [r]
    split_ifs <;> positivity
  have hrα : ∀ i, r i < α i := fun i => by
    have h1 : α i = S * (α i / S) := by field_simp
    rw [h1]
    refine mul_lt_mul_of_pos_left ?_ hS0
    split_ifs with hi
    · rw [hi, hy, mul_div_cancel_left₀ _ hS0.ne']
      exact div_lt_self (by linarith) (by linarith)
    · exact div_lt_self (hx0 i) (by linarith)
  have hfloor := (isCoareaFloor_capacity (brillLindquist α c) c).isEnclosingAreaFloor r hr0
    fun i j hij => closedBall_disjoint_closedBall ?_
  swap
  · have h1 := hsep i j hij
    have h2 := add_le_sum_of_ne (fun k => (hα k).le) hij
    rw [hS] at h2
    have h3 : 1 * S ≤ k * S := by gcongr
    linarith [hrα i, hrα j]
  refine hfloor.trans ?_
  -- the distances, for a sphere of radius `S t` with `t < k`
  have hfar : ∀ i, ∀ t q : ℝ, 0 < t → t < k → 1 / (k ^ 2 - t ^ 2) ≤ q → ∀ j ≠ i,
      ∃ m N, 0 ≤ m ∧ m < N ∧ RadiusDistance (S * t) (dist (c i) (c j)) m N ∧
        1 / N ≤ 1 / k / S ∧ 1 / (N ^ 2 - m ^ 2) ≤ q / S ^ 2 := by
    intro i t q ht htk hq j hj
    have h1 := hsep i j hj.symm
    have h2 : S * t < k * S := by rw [mul_comm k]; gcongr
    have h3 : 0 < k ^ 2 - t ^ 2 := by nlinarith
    refine ⟨S * t, dist (c i) (c j), by positivity, h2.trans_le h1, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · rw [div_div]
      gcongr
    · calc 1 / (dist (c i) (c j) ^ 2 - (S * t) ^ 2)
          ≤ 1 / (S ^ 2 * (k ^ 2 - t ^ 2)) := by
            have h4 := pow_le_pow_left₀ (by positivity) h1 2
            exact one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = 1 / (k ^ 2 - t ^ 2) / S ^ 2 := by rw [div_div, mul_comm]
        _ ≤ q / S ^ 2 := by gcongr
  rw [← add_sum_erase univ _ (mem_univ i₀), mul_add]
  refine add_le_add ?_ ?_
  · have h1 := conformalSphereArea_puncture_le (c := c) hα hS hρ0 (by positivity : 0 < 1 / k)
      (hfar i₀ ρ _ hρ0 hρk le_rfl)
    have h2 : α i₀ / S = 1 - y := by rw [hy]; field_simp
    have h3 : (1 - y) / ρ = 1 + y := by
      have : 1 - y ≠ 0 := by linarith
      rw [hρd]
      field_simp
    rw [h2, h3, sub_sub_cancel, ← add_assoc, one_add_one_eq_two] at h1
    simpa only [r, ite_true] using h1
  · have hq : 0 ≤ 26 / 25 / k ^ 2 := by positivity
    have hone : ∀ j ∈ univ.erase i₀, conformalSphereArea (brillLindquist α c) (c j) (r j)
        ≤ 64 * π * S ^ 2 * (1 / (16 * w ^ 2)
          * (y * lightBound (1 + w) (1 - y) (1 / k) (26 / 25 / k ^ 2))) * (α j / S) := by
      intro j hj
      have hj' := ne_of_mem_erase hj
      have hx := hx0 j
      have hx1 := hxy j hj'
      set x := α j / S with hxd
      have ht : x / w ≤ 3 / 16 := by rw [div_le_iff₀ hw0]; linarith
      have ht0 : 0 < x / w := by positivity
      have h1 := conformalSphereArea_puncture_le (c := c) hα hS ht0 (by positivity : 0 < 1 / k)
        (hfar j (x / w) (26 / 25 / k ^ 2) ht0 (by linarith) (by
          have h2 : (x / w) ^ 2 ≤ (3 / 16) ^ 2 := pow_le_pow_left₀ ht0.le ht 2
          have h3 : 1 ≤ k ^ 2 := one_le_pow₀ hk
          rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
          linarith))
      have h2 : x / (x / w) = w := by field_simp
      rw [← hxd, h2] at h1
      have h3 := mul_meanBound_le (A := 1 + w) (by positivity) (by positivity : 0 ≤ 1 / k) hq
        hx.le hx1 hy1
      have h4 : r j = S * (x / w) := by simp only [r, hj', ite_false, hxd]
      rw [h4]
      refine h1.trans ?_
      calc 64 * π * S ^ 2 * ((x / w) ^ 2 / 16 * meanBound (1 + w) (1 - x) (1 / k)
            (26 / 25 / k ^ 2))
          = 64 * π * S ^ 2 * (1 / (16 * w ^ 2)
            * (x * meanBound (1 + w) (1 - x) (1 / k) (26 / 25 / k ^ 2))) * x := by
            field_simp
        _ ≤ _ := by gcongr
    refine (sum_le_sum hone).trans_eq ?_
    rw [← mul_sum, hsum]
    ring

/-! ### The sharp bound -/

theorem satelliteDistance_ge_one {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : 1 ≤ satelliteDistance y := by
  have h2 : √y ≤ 1 := sqrt_le_one.2 h1
  have h3 := sq_sqrt h0
  have h4 := sqrt_nonneg y
  rw [satelliteDistance]
  nlinarith

/-- For satellites of share at most `3 / 10` the distance is below `1.211 S`, that is `0.606 M`. -/
theorem satelliteDistance_lt {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 3 / 10) :
    satelliteDistance y < 1211 / 1000 := by
  have h3 := sq_sqrt h0
  have h4 := sqrt_nonneg y
  rw [satelliteDistance]
  have h5 : √y ≤ 5478 / 10000 := by
    rw [sqrt_le_left (by norm_num)]
    norm_num
    linarith
  nlinarith

/-- Share at most `1 / 10`: below `1.131 S`. Share at most `1 / 100`: below `1.044 S`. -/
theorem satelliteDistance_lt_of_small {y : ℝ} (h0 : 0 ≤ y) :
    (y ≤ 1 / 10 → satelliteDistance y < 1131 / 1000) ∧
      (y ≤ 1 / 100 → satelliteDistance y < 1044 / 1000) := by
  have h3 := sq_sqrt h0
  have h4 := sqrt_nonneg y
  rw [satelliteDistance]
  constructor <;> intro h1
  · have h5 : √y ≤ 3163 / 10000 := by
      rw [sqrt_le_left (by norm_num)]
      norm_num
      linarith
    nlinarith
  · have h5 : √y ≤ 1 / 10 := by
      rw [sqrt_le_left (by norm_num)]
      norm_num
      linarith
    nlinarith

/-- **Sharp bound for one large hole with satellites**, any number of them. Their total share `y`
of the mass is at most `3 / 10`, and all distances are at least `S (1 + 9 √y / 20 - 3 y / 25)`. -/
theorem capacity_penrose_satellites (hα : ∀ i, 0 < α i) (i₀ : ι) {y : ℝ}
    (hy : α i₀ = (∑ k, α k) * (1 - y)) (hy1 : y ≤ 3 / 10)
    (hsep : ∀ i j, i ≠ j → satelliteDistance y * ∑ k, α k ≤ dist (c i) (c j)) :
    penroseMass (enclosingCapacity (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i := by
  have hi0 := le_sum_alpha hα i₀
  have hS0 : 0 < ∑ k, α k := (hα i₀).trans_le hi0
  have hy0 : 0 ≤ y := by
    by_contra! h
    nlinarith
  rcases hy0.eq_or_lt with h | h
  · refine capacity_penrose_separation hα fun i j hij => ?_
    exfalso
    rw [← h, sub_zero, mul_one] at hy
    have h2 : ∀ k ≠ i₀, False := fun k hk => by
      have := add_le_sum_of_ne (fun k => (hα k).le) hk
      linarith [hα k]
    by_cases h3 : i = i₀
    · exact h2 j (h3 ▸ hij.symm)
    · exact h2 i h3
  · have hs0 : 0 < √y := sqrt_pos.2 h
    have hs2 : √y ^ 2 = y := sq_sqrt h.le
    have hs1 : √y ≤ 11 / 20 := by
      rw [sqrt_le_left (by norm_num)]
      norm_num
      linarith
    rw [penroseMass_le_iff (by positivity)]
    refine (capacity_le_of_satellites hα rfl hy h hy1 (satelliteDistance_ge_one h.le
      (by linarith)) (w := 2 - 7 / 10 * √y) (by linarith) hsep).trans ?_
    have h1 := large_area_le hs0 hs1
    have h2 := mul_le_mul_of_nonneg_left (light_area_le hs0.le hs1) (sq_nonneg y)
    have h3 : √y ^ 4 = y ^ 2 := by
      rw [← congrArg (· ^ 2) hs2]
      ring
    rw [h3, hs2] at h1
    rw [hs2] at h2
    rw [satelliteDistance]
    calc _ ≤ 64 * π * (∑ k, α k) ^ 2 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← mul_assoc, mul_one_div] at h2
          linarith
      _ = 16 * π * (2 * ∑ k, α k) ^ 2 := by ring

/-! ### The gap: a constant close to `1` -/

/-- **Close satellites.** Their total share `y` is at most `1 / 8`, and either all of them are
within `S = M / 2` of the large hole or all distances are at least `S`. Constant `1 + y / 6`. -/
theorem capacity_penrose_satellites_near (hα : ∀ i, 0 < α i) (i₀ : ι) {y : ℝ}
    (hy : α i₀ = (∑ k, α k) * (1 - y)) (hy1 : y ≤ 1 / 8)
    (hd : (∀ j, dist (c i₀) (c j) ≤ ∑ k, α k) ∨ ∀ i j, i ≠ j → ∑ k, α k ≤ dist (c i) (c j)) :
    penroseMass (enclosingCapacity (brillLindquist α c) c).toReal
      ≤ (1 + y / 6) * (2 * ∑ i, α i) := by
  have hi0 := le_sum_alpha hα i₀
  have hS0 : 0 < ∑ k, α k := (hα i₀).trans_le hi0
  have hy0 : 0 ≤ y := by
    by_contra! h
    nlinarith
  rcases hy0.eq_or_lt with h | h
  · refine (capacity_penrose_satellites (c := c) hα i₀ hy (by linarith) fun i j hij => ?_).trans
      (by rw [← h]; linarith)
    exfalso
    rw [← h, sub_zero, mul_one] at hy
    have h2 : ∀ k ≠ i₀, False := fun k hk => by
      have := add_le_sum_of_ne (fun k => (hα k).le) hk
      linarith [hα k]
    by_cases h3 : i = i₀
    · exact h2 j (h3 ▸ hij.symm)
    · exact h2 i h3
  set S := ∑ k, α k with hS
  refine penroseMass_le_of_area hS0.le (by positivity) ?_
  rcases hd with hd | hd
  · have hR : 0 < 1 + 3 / 2 * y := by positivity
    have hSR : S < S * (1 + 3 / 2 * y) := by nlinarith
    refine ((isCoareaFloor_capacity (brillLindquist α c) c).le_sphere (by positivity)
      fun i => (hd i).trans_lt hSR).trans ?_
    have h1 := conformalSphereArea_puncture_le (c := c) (i := i₀) (ρ := 1 + 3 / 2 * y)
      (e := 1 / (1 + 3 / 2 * y)) (q := 1 / ((1 + 3 / 2 * y) ^ 2 - 1)) hα hS.symm hR
      (by positivity) fun j _ => ?_
    · refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h2 : α i₀ / S = 1 - y := by rw [hy]; field_simp
      rw [h2, sub_sub_cancel]
      exact shell_area_le h hy1
    · refine ⟨dist (c i₀) (c j), S * (1 + 3 / 2 * y), dist_nonneg, (hd j).trans_lt hSR,
        Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩
      · rw [div_div, mul_comm S]
      · have h2 := pow_le_pow_left₀ dist_nonneg (hd j) 2
        have h3 : 0 < (1 + 3 / 2 * y) ^ 2 - 1 := by nlinarith
        rw [div_div, mul_comm _ (S ^ 2)]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · refine (capacity_le_of_satellites hα hS.symm hy h (by linarith) le_rfl (w := 7 / 4)
      (by norm_num) (by simpa only [one_mul] using hd)).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 := touching_area_le h hy1
    simpa only [one_pow, div_one] using h1

/-! ### Two holes -/

theorem forall_ne_fin_two {p : ℝ} {c : Fin 2 → E3} (h : p ≤ dist (c 0) (c 1)) :
    ∀ i j, i ≠ j → p ≤ dist (c i) (c j) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h
  · exact h.trans_eq (dist_comm _ _)
  · exact absurd rfl hij

/-- **A light companion at any distance**: two holes, the lighter one `j` with share
`y ≤ 1 / 8` of the mass. The constant `1 + y / 6` is at most `49 / 48`. -/
theorem capacity_penrose_light_companion {α : Fin 2 → ℝ} {c : Fin 2 → E3} (hα : ∀ i, 0 < α i)
    (j : Fin 2) (hj : α j ≤ 1 / 8 * ∑ k, α k) :
    penroseMass (enclosingCapacity (brillLindquist α c) c).toReal
      ≤ (1 + α j / (∑ k, α k) / 6) * (2 * ∑ i, α i) := by
  have hS0 : 0 < ∑ k, α k := (hα j).trans_le (le_sum_alpha hα j)
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, i ≠ j := exists_ne j
  have hsum : ∑ k, α k = α i + α j := by
    rw [← sum_pair hi]
    congr 1
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    omega
  refine capacity_penrose_satellites_near hα i ?_ ((div_le_iff₀ hS0).2 hj) ?_
  · rw [mul_sub, mul_one, mul_div_cancel₀ _ hS0.ne', hsum]
    ring
  · rcases le_total (dist (c 0) (c 1)) (∑ k, α k) with h | h
    · refine Or.inl fun k => ?_
      rcases eq_or_ne i k with rfl | hik
      · rw [dist_self]
        exact hS0.le
      · fin_cases i <;> fin_cases k
        · exact absurd rfl hik
        · exact h
        · exact (dist_comm _ _).trans_le h
        · exact absurd rfl hik
    · exact Or.inr (forall_ne_fin_two h)

/-- **Two holes, sharp constant.** Either the lighter hole `j` has at least 30% of the mass, at any
distance, or the distance is at least `satelliteDistance (α j / S) S`. -/
theorem capacity_penrose_pair {α : Fin 2 → ℝ} {c : Fin 2 → E3} (hα : ∀ i, 0 < α i)
    (j : Fin 2) (hj : ∀ i, α j ≤ α i)
    (h : 3 / 10 * ∑ k, α k ≤ α j ∨
      satelliteDistance (α j / ∑ k, α k) * ∑ k, α k ≤ dist (c 0) (c 1)) :
    penroseMass (enclosingCapacity (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i := by
  rcases le_total (3 / 10 * ∑ k, α k) (α j) with h1 | h1
  · exact unequal_holes_capacity hα (fun i => h1.trans (hj i)) c
  rcases h with h | h
  · exact unequal_holes_capacity hα (fun i => h.trans (hj i)) c
  have hS0 : 0 < ∑ k, α k := (hα j).trans_le (le_sum_alpha hα j)
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, i ≠ j := exists_ne j
  have hsum : ∑ k, α k = α i + α j := by
    rw [← sum_pair hi]
    congr 1
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    omega
  refine capacity_penrose_satellites hα i ?_ ((div_le_iff₀ hS0).2 h1) (forall_ne_fin_two h)
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hS0.ne', hsum]
  ring

/-! ### The same for the least enclosing area -/

namespace Area

theorem area_penrose_satellites (hα : ∀ i, 0 < α i) (i₀ : ι) {y : ℝ}
    (hy : α i₀ = (∑ k, α k) * (1 - y)) (hy1 : y ≤ 3 / 10)
    (hsep : ∀ i j, i ≠ j → satelliteDistance y * ∑ k, α k ≤ dist (c i) (c j)) :
    penroseMass (leastEnclosingArea (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i :=
  (penroseMass_area_le_capacity hα).trans (capacity_penrose_satellites hα i₀ hy hy1 hsep)

theorem area_penrose_satellites_near (hα : ∀ i, 0 < α i) (i₀ : ι) {y : ℝ}
    (hy : α i₀ = (∑ k, α k) * (1 - y)) (hy1 : y ≤ 1 / 8)
    (hd : (∀ j, dist (c i₀) (c j) ≤ ∑ k, α k) ∨ ∀ i j, i ≠ j → ∑ k, α k ≤ dist (c i) (c j)) :
    penroseMass (leastEnclosingArea (brillLindquist α c) c).toReal
      ≤ (1 + y / 6) * (2 * ∑ i, α i) :=
  (penroseMass_area_le_capacity hα).trans (capacity_penrose_satellites_near hα i₀ hy hy1 hd)

theorem area_penrose_light_companion {α : Fin 2 → ℝ} {c : Fin 2 → E3} (hα : ∀ i, 0 < α i)
    (j : Fin 2) (hj : α j ≤ 1 / 8 * ∑ k, α k) :
    penroseMass (leastEnclosingArea (brillLindquist α c) c).toReal
      ≤ (1 + α j / (∑ k, α k) / 6) * (2 * ∑ i, α i) :=
  (penroseMass_area_le_capacity hα).trans (capacity_penrose_light_companion hα j hj)

theorem area_penrose_pair {α : Fin 2 → ℝ} {c : Fin 2 → E3} (hα : ∀ i, 0 < α i)
    (j : Fin 2) (hj : ∀ i, α j ≤ α i)
    (h : 3 / 10 * ∑ k, α k ≤ α j ∨
      satelliteDistance (α j / ∑ k, α k) * ∑ k, α k ≤ dist (c 0) (c 1)) :
    penroseMass (leastEnclosingArea (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i :=
  (penroseMass_area_le_capacity hα).trans (capacity_penrose_pair hα j hj h)

end Area

end Penrose

end
