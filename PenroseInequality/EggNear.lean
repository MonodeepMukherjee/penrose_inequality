/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.EggBox

/-!
# Eggs around two unequal holes: `d ≤ 0.4 M`, lighter share 20% to 30%

Integer tables for `EggBox`, and the checks, run by the kernel. They were found by linear
programming and a search; the proof does not depend on how they were found.
-/

@[expose] public section

namespace Penrose.EggNear

open PolyCheck3 PolyCheck3.PolyExpr3

/-- The tables. -/
def box : EggBox where
  N := 31250
  M := 50000000
  a := [0, 12500]
  b := [0, 12500]
  q := [6250, 3125]
  c0 := [[31250], [], [2052, -168, 28], [160]]
  c1 := [[], [7500, -2500], [], [-160]]
  c2 := [[], [], [-2556, -1896, 316], [-480]]
  c3 := [[], [], [], [-960]]
  light :=
    [[[50000000], [], [-716800, -268800, 44800], [256000], [-303945, 61665, -8585],
    [-71445, 22705, -10625], [58265, -31450, 12130]], [[], [32000000, -4000000], [],
    [-5309440, 744960, 35840], [206735, -19870, 23450], [43045, 136265, -208685], [-65105,
    77095, 56605]], [[], [], [17510400, -6233600, 505600], [-768000], [-6346895, 2480975,
    -328085], [915030, -1495005, 1026385], [180115, 938865, -798375]], [[], [], [],
    [12984320, -6074880, 532480], [-633475, 564650, -595880], [-7395875, 677910, 3870785],
    [3423315, -1236310, -1778425]], [[], [], [], [], [10615520, -7597835, 1677550],
    [-5446640, 8127470, -2979245], [122015, -4774190, 2604080]], [[], [], [], [], [210015,
    -1623825, 1538770], [10136275, 1952495, -10887560], [-11096395, 7554430, 3296845]],
    [[], [], [], [], [-658905, 3684575, -2655535], [11647690, -20636740, 6630640],
    [-10904805, 22338615, -8840240]], [[], [], [], [], [-356265, 1441770, -1168960],
    [-828065, -4735205, 7131175], [7626575, -8460530, -135720]], [[], [], [], [], [648850,
    -3141230, 2223860], [-7864295, 16445465, -6391515], [11532275, -22592780, 9355670]]]
  heavy :=
    [[[50000000], [], [-716800, -268800, 44800], [256000], [-306210, 77565, -23880],
    [-61740, -46085, 48850], [45170, 28550, -33620]], [[], [-8000000, -4000000], [],
    [-962560, 1175040, -35840], [-206900, 9545, -9145], [501885, -107460, -7210], [-22865,
    -7275, 12315]], [[], [], [-1689600, 166400, 505600], [-768000], [2037805, -355230,
    -110805], [308125, 338820, -355140], [-451585, -199415, 248650]], [[], [], [],
    [1223680, 314880, -532480], [628095, -60950, 53880], [-1426925, -212340, 68325],
    [114070, 26450, 21045]], [[], [], [], [], [-931145, -609310, 247950], [-429315,
    -361445, 469415], [618680, 354675, -260930]], [[], [], [], [], [-11530, 52505,
    -46045], [439240, 455545, -13655], [-51310, -64950, -32860]], [[], [], [], [], [-7020,
    -16430, 25795], [43775, -2890, -125405], [-141030, -62315, -23460]]]
  slope :=
    [[[50000000], [], [-5126400, -422400, 70400], [-512000], [187815, 240995, -67250],
    [76850, -23830, 31215], [23320, -44400, 6285]], [[], [-24000000, 8000000], [],
    [1894400, -1382400, 460800, -51200], [-1340, 35575, -36810], [547410, -303600,
    143205], [-150905, 190465, -123975]], [[], [], [15379200, 1267200, -211200],
    [1536000], [-1002260, 962335, -492085], [48505, -486585, 461940], [-588570, 333980,
    -274470]], [[], [], [], [-2236416, -221184, 995328, -110592], [-732935, 195915,
    61440], [-918545, -133860, 16980], [599570, -220530, 189135]], [[], [], [], [],
    [-416705, 610880, 274740], [680765, 707905, -949275], [523425, -216090, 789690]], [[],
    [], [], [], [-1790, 6765, -13365], [1273835, -229415, 74710], [-485860, -79905,
    94195]], [[], [], [], [], [130465, -59770, -63430], [-569395, 224355, 112035],
    [-109865, -63210, -338005]]]

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem light0_p : checkCube (tight3 (mul (c 1) x) y z box.light)
    (.leaf 44 3 7 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem light0_n : checkCube (tight3 (mul (c (-1)) x) y z box.light)
    (.leaf 44 3 7 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem heavy0_p : checkCube (tight3 (mul (c 1) x) y z box.heavy)
    (.leaf 42 3 7 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem heavy0_n : checkCube (tight3 (mul (c (-1)) x) y z box.heavy)
    (.leaf 42 3 7 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem slope0_p : checkCube (tight3 (mul (c 1) x) y z box.slope)
    (.leaf 43 4 7 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem slope0_n : checkCube (tight3 (mul (c (-1)) x) y z box.slope)
    (.leaf 43 4 7 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem gauge_p : checkCube
    (add (mul (c 10) (box.polE (mul (c 1) x))) (c (-box.N)))
    (.leaf 29 3 4 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem gauge_n : checkCube
    (add (mul (c 10) (box.polE (mul (c (-1)) x))) (c (-box.N)))
    (.leaf 29 3 4 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem light_p : checkCube
    (box.distE box.light box.aE (mul (c 1) x))
    (.a (.leaf 187 9 21 13) (.a (.leaf 209 9 21 13) (.c (.b (.leaf 237 9 21 13) (.leaf 239
    9 21 13)) (.b (.leaf 237 9 21 13) (.c (.leaf 247 9 21 13) (.leaf 247 9 21 13)))))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem light_n : checkCube
    (box.distE box.light box.aE (mul (c (-1)) x))
    (.a (.leaf 187 9 21 13) (.b (.c (.leaf 215 9 21 13) (.leaf 215 9 21 13)) (.a (.leaf
    230 9 21 13) (.leaf 231 9 21 13)))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem heavy_p : checkCube
    (box.distE box.heavy (mul (c (-1)) box.bE) (mul (c 1) x))
    (.leaf 161 9 21 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem heavy_n : checkCube
    (box.distE box.heavy (mul (c (-1)) box.bE) (mul (c (-1)) x))
    (.leaf 161 9 21 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem slope_p : checkCube
    (box.slopeE (mul (c 1) x))
    (.c (.a (.leaf 271 19 31 15) (.leaf 271 19 31 15)) (.leaf 241 19 31 15)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem slope_n : checkCube
    (box.slopeE (mul (c (-1)) x))
    (.a (.leaf 253 19 31 15) (.a (.leaf 283 19 31 15) (.c (.b (.leaf 331 19 31 15) (.leaf
    333 19 31 15)) (.leaf 302 19 31 15)))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem in_p : checkCube (box.insideE box.aE (c 1))
    (.leaf 39 3 5 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem in_n : checkCube (box.insideE box.bE (c (-1)))
    (.leaf 39 3 5 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem mean : checkMean box.densityE (16 * (box.M * (box.N * box.M) ^ 4)) 166966608033225
    288 16 31 20 9 = true := by
  decide +kernel

theorem valid : box.Valid where
  hN := by decide
  hM := by decide
  light0 := ⟨⟨_, light0_p⟩, ⟨_, light0_n⟩⟩
  heavy0 := ⟨⟨_, heavy0_p⟩, ⟨_, heavy0_n⟩⟩
  slope0 := ⟨⟨_, slope0_p⟩, ⟨_, slope0_n⟩⟩
  gauge := ⟨⟨_, gauge_p⟩, ⟨_, gauge_n⟩⟩
  lightD := ⟨⟨_, light_p⟩, ⟨_, light_n⟩⟩
  heavyD := ⟨⟨_, heavy_p⟩, ⟨_, heavy_n⟩⟩
  slopeD := ⟨⟨_, slope_p⟩, ⟨_, slope_n⟩⟩
  insideA := ⟨_, in_p⟩
  insideB := ⟨_, in_n⟩
  mean := ⟨_, _, _, _, _, _, mean, by decide +kernel⟩

end Penrose.EggNear

end
