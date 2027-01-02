/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.EggBox

/-!
# Eggs around two unequal holes: `0.4 M ≤ d ≤ 0.61 M`, lighter share 20% to 30%

Integer tables for `EggBox`, and the checks, run by the kernel. They were found by linear
programming and a search; the proof does not depend on how they were found.
-/

@[expose] public section

namespace Penrose.EggFar

open PolyCheck3 PolyCheck3.PolyExpr3

/-- The tables. -/
def box : EggBox where
  N := 1000
  M := 10000000
  a := [320, 168]
  b := [480, 252]
  q := [200, 100]
  c0 := [[1085, -10], [235, -45]]
  c1 := [[335, -95], [305, -120]]
  c2 := [[-80, -45], [-275, 20]]
  c3 := [[-55, 10], [-245, 95]]
  light :=
    [[[10251150, -79135, -5701], [1394684, -279089, -71308], [-458119, -353593, 386266],
    [-86727, 412253, -335012]], [[5995546, -855811, 16717], [4216725, -760460, -244026],
    [-1207125, -444117, 873452], [-209085, 1142897, -1003100]], [[2308343, -842238,
    23419], [1721655, -3055850, 2354881], [-1743744, 12041063, -10322244], [1150375,
    -8717125, 7541451]], [[1241979, -494958, -89069], [890731, -3446863, 2345053],
    [114604, 10439032, -8593243], [1145308, -12060828, 9159608]], [[795981, -434753,
    -17606], [-309334, 10463019, -10970682], [9048553, -52910289, 48205053], [-7303245,
    37675664, -33682227]], [[210854, -146125, 97288], [-2231476, 8310390, -5322104],
    [8667678, -28717833, 20146033], [-9449022, 34994657, -22665060]], [[207056, -76950,
    -50529], [-32051, -14421048, 15979155], [-5370773, 74432730, -73708923], [4845647,
    -46951119, 48415007]], [[520468, -610815, 109243], [2180246, -6610300, 3688745],
    [-6697647, 18730385, -12856383], [10171743, -26425734, 15484007]], [[293671, -480904,
    185365], [1028370, 4789048, -6844132], [-362226, -33350452, 35096781], [2994784,
    15309228, -21006690]]]
  heavy :=
    [[[9624149, -68002, -1945], [561302, -291865, 11980], [-777502, 243286, -107963],
    [89564, -99448, 100261]], [[-1604844, -582873, -20728], [-907358, -683943, 433295],
    [-37781, 2365781, -2014428], [249227, -1797874, 1657264]], [[-19392, 252822, -40010],
    [-879937, 35964, 631057], [1074524, 2853616, -2932672], [158947, -2859782, 2318560]],
    [[10083, -161187, 44152], [-69976, 1888706, -2098652], [129794, -9021624, 8393289],
    [-859103, 7729612, -6817859]], [[-100301, -61942, 80508], [-620261, 1975494,
    -1663945], [124026, -7979962, 7909726], [-764425, 7624968, -6391365]], [[37179,
    106695, -67618], [342801, -3364002, 3270564], [291608, 11952907, -11846104], [1087133,
    -11060334, 9535451]], [[30259, -37466, -42531], [562996, -1558941, 1023120], [-414380,
    4909610, -4866706], [449124, -4677218, 3974326]], [[-28335, 17179, 24147], [-504865,
    2029618, -1621831], [-106152, -5314769, 5462637], [-452800, 5139826, -4375770]]]
  slope :=
    [[[8891254, -49282, 27122], [-3275314, 251281, 128761], [928623, 390273, -538244],
    [-157774, -397010, 395321]], [[-6097346, 1583522, 13557], [-3313128, 1084587, 98050],
    [1535856, 701874, -1110551], [-182085, -1018743, 875075]], [[3926179, -403273,
    169451], [7166388, -674681, -988579], [-490722, -6232504, 5138099], [-658096, 5002198,
    -3989116]], [[-722074, 57671, 23201], [-1328162, -519453, 1441907], [-5399306,
    1360923, -380466], [1543610, 559774, 177853]], [[-154133, 185931, 52307], [-632250,
    -423302, 810514], [2729514, 4124875, -2642503], [1123562, -6607066, 3507907]],
    [[402332, -387219, 118518], [2566498, 1883299, -4556563], [6745416, -9407335,
    8028670], [-4700406, 6311178, -6245869]], [[-181645, 353023, -152496], [-1392199,
    88567, 2261260], [-5769678, 12882450, -12253029], [1760656, -3565800, 6446065]],
    [[-66395, 181208, -64726], [-633114, -2000352, 3147314], [-3432856, 7570367,
    -6638778], [3251708, -6007758, 5321205]], [[60832, -221660, 82754], [687587, 581114,
    -2061457], [3073215, -11183135, 10293612], [-1864453, 5402303, -6281394]]]

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem light0_p : checkCube (tight3 (mul (c 1) x) y z box.light)
    (.leaf 40 3 4 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem light0_n : checkCube (tight3 (mul (c (-1)) x) y z box.light)
    (.leaf 40 3 4 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem heavy0_p : checkCube (tight3 (mul (c 1) x) y z box.heavy)
    (.leaf 38 3 4 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem heavy0_n : checkCube (tight3 (mul (c (-1)) x) y z box.heavy)
    (.leaf 38 3 4 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem slope0_p : checkCube (tight3 (mul (c 1) x) y z box.slope)
    (.leaf 40 3 4 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem slope0_n : checkCube (tight3 (mul (c (-1)) x) y z box.slope)
    (.leaf 40 3 4 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem gauge_p : checkCube
    (add (mul (c 10) (box.polE (mul (c 1) x))) (c (-box.N)))
    (.leaf 22 2 2 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem gauge_n : checkCube
    (add (mul (c 10) (box.polE (mul (c (-1)) x))) (c (-box.N)))
    (.leaf 22 2 2 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem light_p : checkCube
    (box.distE box.light box.aE (mul (c 1) x))
    (.a (.b (.leaf 161 7 11 11) (.leaf 162 7 11 11)) (.a (.b (.leaf 184 7 11 11) (.c (.b
    (.leaf 201 7 11 11) (.a (.leaf 224 7 11 11) (.b (.leaf 235 7 11 11) (.leaf 235 7 11
    11)))) (.a (.leaf 215 7 11 11) (.leaf 216 7 11 11)))) (.b (.c (.b (.leaf 201 7 11 11)
    (.leaf 202 7 11 11)) (.leaf 193 7 11 11)) (.a (.c (.b (.leaf 225 7 11 11) (.leaf 227 7
    11 11)) (.leaf 218 7 11 11)) (.a (.leaf 235 7 11 11) (.b (.leaf 245 7 11 11) (.b
    (.leaf 256 7 11 11) (.b (.leaf 267 7 11 11) (.c (.leaf 272 7 11 11) (.a (.leaf 297 7
    11 11) (.c (.leaf 303 7 11 11) (.leaf 304 7 11 11)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem light_n : checkCube
    (box.distE box.light box.aE (mul (c (-1)) x))
    (.a (.b (.leaf 161 7 11 11) (.a (.b (.leaf 193 7 11 11) (.leaf 193 7 11 11)) (.leaf
    184 7 11 11))) (.b (.a (.leaf 184 7 11 11) (.leaf 186 7 11 11)) (.a (.c (.leaf 192 7
    11 11) (.leaf 194 7 11 11)) (.a (.leaf 211 7 11 11) (.leaf 213 7 11 11))))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem heavy_p : checkCube
    (box.distE box.heavy (mul (c (-1)) box.bE) (mul (c 1) x))
    (.a (.b (.leaf 157 7 11 11) (.leaf 157 7 11 11)) (.a (.b (.leaf 178 7 11 11) (.leaf
    179 7 11 11)) (.leaf 170 7 11 11))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem heavy_n : checkCube
    (box.distE box.heavy (mul (c (-1)) box.bE) (mul (c (-1)) x))
    (.a (.b (.leaf 157 7 11 11) (.leaf 157 7 11 11)) (.a (.b (.leaf 178 7 11 11) (.leaf
    179 7 11 11)) (.leaf 170 7 11 11))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem slope_p : checkCube
    (box.slopeE (mul (c 1) x))
    (.a (.leaf 203 11 13 13) (.a (.c (.leaf 250 11 13 13) (.leaf 250 11 13 13)) (.c (.a
    (.leaf 286 11 13 13) (.leaf 287 11 13 13)) (.a (.leaf 287 11 13 13) (.leaf 289 11 13
    13))))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem slope_n : checkCube
    (box.slopeE (mul (c (-1)) x))
    (.a (.a (.leaf 236 11 13 13) (.b (.leaf 249 11 13 13) (.leaf 251 11 13 13))) (.a (.b
    (.leaf 250 11 13 13) (.leaf 254 11 13 13)) (.b (.leaf 253 11 13 13) (.leaf 257 11 13
    13)))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem in_p : checkCube (box.insideE box.aE (c 1))
    (.leaf 26 2 3 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem in_n : checkCube (box.insideE box.bE (c (-1)))
    (.leaf 27 2 3 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem mean : checkMean box.densityE (16 * (box.M * (box.N * box.M) ^ 4)) 6845630929362225
    254 15 16 21 8 = true := by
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

end Penrose.EggFar

end
