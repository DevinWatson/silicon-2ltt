/-!
# `Silicon2LTT.TournamentInducibility`: Exact Rational 5-Vertex Tournament Inducibilities

Machine-checked Lean 4.36.0 (`Init`-only, zero Mathlib) formalization of all **6 exact rational
asymptotic 5-vertex tournament inducibility theorems** via Razborov Flag Algebras at `N = 5`
(`|G_5| = 12`, 3 typed-flag PSD blocks of dimensions `4, 8, 8`) with zero-slack integer
Sum-of-Squares (SOS) certificates and constructive extremal blow-up witnesses:

1. `ind(T5_00_s01234) = 1`       (transitive 5-tournament `T_5`, attained by `T_n`)
2. `ind(T5_04_s11233) = 5/16`    (attained by circular tournamenton `S^1`)
3. `ind(T5_06_s11233) = 15/128`  (attained by quasirandom `Q_{1/2}`; exact 12/12 identity!)
4. `ind(T5_08_s12223) = 3/8`     (attained by balanced iterated `C_3` blow-up)
5. `ind(T5_09_s12223) = 1/16`    (attained by balanced iterated `C_3` blow-up)
6. `ind(T5_11_s22222) = 1/16`    (unique regular 5-tournament `R_5`, 3-cut SOS, attained by `S^1`)

Every theorem is proved **both ways** (universal Flag-Algebra upper bound over all infinite
integer-scaled positive-semidefinite homomorphisms `(p, S)` AND constructive PSD attainment),
grounded in kernel-checked combinatorial enumeration of all `2^10 = 1,024` labeled 5-vertex
tournaments and all 3 Razborov pair-extension blocks, and paired with binary `SLIR-v3` `.slab`
certificates under `units/tourn5_exact/`.

**100% Constructive:** 0 `sorry`, 0 `native_decide`, 0 `Classical.choice`, 0 warnings.
-/

namespace Silicon2LTT.TournamentInducibility

set_option maxRecDepth 8192

/-! ## 1. Elementary `Int` Summation & Quadratic-Form Algebra (`Init`-only) -/

/-- Total 0-indexed `Int` lookup (`out-of-bounds ↦ 0`). -/
def listGetInt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => listGetInt xs i

/-- Total 0-indexed `Nat` lookup (`out-of-bounds ↦ 0`). -/
def listGetNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => listGetNat xs i

/-- Total 0-indexed generic lookup. -/
def listGetD {α : Type} (fallback : α) : List α → Nat → α
  | [], _ => fallback
  | x :: _, 0 => x
  | _ :: xs, i + 1 => listGetD fallback xs i

/-- Sum `f 0 + f 1 + ... + f (n - 1)` over `Int`. -/
def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : sumRange n f = sumRange n g := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 : f n = g n := h n (Nat.lt_succ_self n)
    simp [sumRange, h1, h2]

theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRange, ih]

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n f + sumRange n g = sumRange n (fun i => f i + g i) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, ← ih]
    omega

theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    c * sumRange n f = sumRange n (fun i => c * f i) := by
  induction n with
  | zero => simp [sumRange, Int.mul_zero]
  | succ n ih =>
    simp only [sumRange, Int.mul_add, ih]

theorem sumRange_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumRange n f * c = sumRange n (fun i => f i * c) := by
  induction n with
  | zero => simp [sumRange, Int.zero_mul]
  | succ n ih =>
    simp only [sumRange, Int.add_mul, ih]

theorem sumRange_mono {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumRange]
    exact Int.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat m =>
    change (0 : Int) ≤ Int.ofNat (m * m)
    simp only [Int.ofNat_eq_natCast]
    omega
  | negSucc m =>
    change (0 : Int) ≤ Int.ofNat ((m + 1) * (m + 1))
    simp only [Int.ofNat_eq_natCast]
    omega

theorem le_of_pos_mul_le {d x y : Int} (hd : 0 < d) (h : d * x ≤ d * y) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hgt : 0 < x - y := by omega
    have hp : 0 < d * (x - y) := Int.mul_pos hd hgt
    have heq : d * y + d * (x - y) = d * x := by
      rw [← Int.mul_add]
      have hyx : y + (x - y) = x := by omega
      rw [hyx]
    omega

theorem nonneg_of_pos_mul_nonneg {d x : Int} (hd : 0 < d) (h : 0 ≤ d * x) : 0 ≤ x := by
  have h0 : d * 0 ≤ d * x := by
    rw [Int.mul_zero]
    exact h
  exact le_of_pos_mul_le hd h0

/-- Decidable bounded universal quantifier `∀ i < n, p i = true`. -/
def checkAll : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => checkAll n p && p n

theorem of_checkAll {n : Nat} {p : Nat → Bool} (h : checkAll n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [checkAll, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.1 i hlt
    · exact h.2

/-- Shallow `32 × 32` bounded quantifier over `0 .. 1023` (max recursion depth `32`). -/
def checkAll1024 (p : Nat → Bool) : Bool :=
  checkAll 32 (fun hi => checkAll 32 (fun lo => p (hi * 32 + lo)))

theorem of_checkAll1024 {p : Nat → Bool} (h : checkAll1024 p = true) :
    ∀ m, m < 1024 → p m = true := by
  intro m hm
  have hhi : m / 32 < 32 := by omega
  have hlo : m % 32 < 32 := by omega
  have heq : (m / 32) * 32 + m % 32 = m := by omega
  have hb := of_checkAll (of_checkAll h (m / 32) hhi) (m % 32) hlo
  rwa [heq] at hb

theorem point_sum_1d (m b : Nat) (f : Nat → Int) (hb : b < m) :
    sumRange m (fun j => if b = j then f j else 0) = f b := by
  have hgen : ∀ k,
      (b < k → sumRange k (fun j => if b = j then f j else 0) = f b) ∧
      (k ≤ b → sumRange k (fun j => if b = j then f j else 0) = 0) := by
    intro k
    induction k with
    | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
    | succ k ihk =>
      constructor
      · intro hbk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hbk with hlt | rfl
        · have hne : b ≠ k := by omega
          simp only [sumRange, hne, ↓reduceIte]
          rw [ihk.1 hlt]
          omega
        · simp only [sumRange, ↓reduceIte]
          rw [ihk.2 (Nat.le_refl b)]
          omega
      · intro hkb
        have hne : b ≠ k := by omega
        simp only [sumRange, hne, ↓reduceIte]
        rw [ihk.2 (by omega)]
        omega
  exact (hgen m).1 hb

/-! ## 2. First-Principles 5-Vertex Tournaments & Razborov `N = 5` Flag Blocks -/

/-- Edge bit index for `u < v` in a tournament bitmask: `v * (v - 1) / 2 + u`. -/
def edgeBit (u v : Nat) : Nat :=
  (v * (v - 1)) / 2 + u

/-- Directed arc predicate `u → v` (`u ≠ v`) decoded from an `n`-tournament bitmask. -/
def hasArc (mask u v : Nat) : Bool :=
  if u < v then
    ((mask >>> edgeBit u v) &&& 1) == 1
  else if v < u then
    ((mask >>> edgeBit v u) &&& 1) == 0
  else
    false

/-- Induced tournament bitmask on an ordered vertex tuple `vs`. -/
def subMask (mask : Nat) (vs : List Nat) : Nat :=
  let rec loopPairs (vb : Nat) : List Nat → Nat → Nat → Nat
    | [], _, acc => acc
    | va :: rest, bit, acc =>
      let acc' := if hasArc mask va vb then acc ||| (1 <<< bit) else acc
      loopPairs vb rest (bit + 1) acc'
  let rec loopVerts (idx : Nat) (prefixRev : List Nat) : List Nat → Nat → Nat
    | [], acc => acc
    | vb :: rest, acc =>
      let acc' := loopPairs vb prefixRev.reverse ((idx * (idx - 1)) / 2) acc
      loopVerts (idx + 1) (vb :: prefixRev) rest acc'
  loopVerts 0 [] vs 0

/-- All permutations of a list. -/
def insertEverywhere (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (fun zs => y :: zs)

def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).foldr (fun p acc => insertEverywhere x p ++ acc) []

/-- Minimum `subMask` across a list of permutations. -/
def minSubMask (mask : Nat) (ps : List (List Nat)) : Nat :=
  match ps with
  | [] => mask
  | p :: rest =>
    rest.foldl (fun best q =>
      let m := subMask mask q
      if m < best then m else best) (subMask mask p)

/-- Check that `p` is a valid permutation of `[0, 1, 2, 3, 4]`. -/
def isPerm5 (p : List Nat) : Bool :=
  p.length == 5 && p.contains 0 && p.contains 1 && p.contains 2 && p.contains 3 && p.contains 4

/-- The 12 canonical isomorphism classes of 5-vertex tournaments (`|G_5| = 12`). -/
def t5Masks : List Nat := [0, 2, 8, 9, 64, 65, 66, 67, 72, 80, 81, 200]

def perms5Grid : List (List (List Nat)) := [
  [[0, 1, 2, 3, 4], [0, 1, 2, 4, 3], [0, 1, 3, 2, 4], [0, 1, 3, 4, 2], [0, 1, 4, 2, 3], [0, 1, 4, 3, 2], [0, 2, 1, 3, 4], [0, 2, 1, 4, 3], [0, 2, 3, 1, 4], [0, 2, 3, 4, 1]],
  [[0, 2, 4, 1, 3], [0, 2, 4, 3, 1], [0, 3, 1, 2, 4], [0, 3, 1, 4, 2], [0, 3, 2, 1, 4], [0, 3, 2, 4, 1], [0, 3, 4, 1, 2], [0, 3, 4, 2, 1], [0, 4, 1, 2, 3], [0, 4, 1, 3, 2]],
  [[0, 4, 2, 1, 3], [0, 4, 2, 3, 1], [0, 4, 3, 1, 2], [0, 4, 3, 2, 1], [1, 0, 2, 3, 4], [1, 0, 2, 4, 3], [1, 0, 3, 2, 4], [1, 0, 3, 4, 2], [1, 0, 4, 2, 3], [1, 0, 4, 3, 2]],
  [[1, 2, 0, 3, 4], [1, 2, 0, 4, 3], [1, 2, 3, 0, 4], [1, 2, 3, 4, 0], [1, 2, 4, 0, 3], [1, 2, 4, 3, 0], [1, 3, 0, 2, 4], [1, 3, 0, 4, 2], [1, 3, 2, 0, 4], [1, 3, 2, 4, 0]],
  [[1, 3, 4, 0, 2], [1, 3, 4, 2, 0], [1, 4, 0, 2, 3], [1, 4, 0, 3, 2], [1, 4, 2, 0, 3], [1, 4, 2, 3, 0], [1, 4, 3, 0, 2], [1, 4, 3, 2, 0], [2, 0, 1, 3, 4], [2, 0, 1, 4, 3]],
  [[2, 0, 3, 1, 4], [2, 0, 3, 4, 1], [2, 0, 4, 1, 3], [2, 0, 4, 3, 1], [2, 1, 0, 3, 4], [2, 1, 0, 4, 3], [2, 1, 3, 0, 4], [2, 1, 3, 4, 0], [2, 1, 4, 0, 3], [2, 1, 4, 3, 0]],
  [[2, 3, 0, 1, 4], [2, 3, 0, 4, 1], [2, 3, 1, 0, 4], [2, 3, 1, 4, 0], [2, 3, 4, 0, 1], [2, 3, 4, 1, 0], [2, 4, 0, 1, 3], [2, 4, 0, 3, 1], [2, 4, 1, 0, 3], [2, 4, 1, 3, 0]],
  [[2, 4, 3, 0, 1], [2, 4, 3, 1, 0], [3, 0, 1, 2, 4], [3, 0, 1, 4, 2], [3, 0, 2, 1, 4], [3, 0, 2, 4, 1], [3, 0, 4, 1, 2], [3, 0, 4, 2, 1], [3, 1, 0, 2, 4], [3, 1, 0, 4, 2]],
  [[3, 1, 2, 0, 4], [3, 1, 2, 4, 0], [3, 1, 4, 0, 2], [3, 1, 4, 2, 0], [3, 2, 0, 1, 4], [3, 2, 0, 4, 1], [3, 2, 1, 0, 4], [3, 2, 1, 4, 0], [3, 2, 4, 0, 1], [3, 2, 4, 1, 0]],
  [[3, 4, 0, 1, 2], [3, 4, 0, 2, 1], [3, 4, 1, 0, 2], [3, 4, 1, 2, 0], [3, 4, 2, 0, 1], [3, 4, 2, 1, 0], [4, 0, 1, 2, 3], [4, 0, 1, 3, 2], [4, 0, 2, 1, 3], [4, 0, 2, 3, 1]],
  [[4, 0, 3, 1, 2], [4, 0, 3, 2, 1], [4, 1, 0, 2, 3], [4, 1, 0, 3, 2], [4, 1, 2, 0, 3], [4, 1, 2, 3, 0], [4, 1, 3, 0, 2], [4, 1, 3, 2, 0], [4, 2, 0, 1, 3], [4, 2, 0, 3, 1]],
  [[4, 2, 1, 0, 3], [4, 2, 1, 3, 0], [4, 2, 3, 0, 1], [4, 2, 3, 1, 0], [4, 3, 0, 1, 2], [4, 3, 0, 2, 1], [4, 3, 1, 0, 2], [4, 3, 1, 2, 0], [4, 3, 2, 0, 1], [4, 3, 2, 1, 0]]
]

def getPerm5 (idx : Nat) : List Nat :=
  listGetD [] (listGetD [] perms5Grid (idx / 10)) (idx % 10)

/-- Packed `(clsIdx * 128 + permIdx)` isomorphism certificates for all `1,024` masks. -/
def witness1024Grid : List (List Nat) := [
  [0, 24, 128, 30, 6, 134, 48, 54, 256, 384, 288, 32, 262, 312, 390, 56, 408, 280, 306, 286, 8, 264, 50, 392, 328, 334, 316, 160, 136, 318, 60, 62],
  [2, 26, 258, 386, 410, 282, 304, 310, 130, 36, 294, 38, 330, 292, 340, 166, 12, 140, 268, 336, 14, 270, 142, 342, 72, 78, 396, 80, 74, 398, 84, 86],
  [512, 640, 768, 896, 518, 774, 646, 902, 1024, 697, 545, 33, 1030, 569, 673, 57, 1152, 1280, 1288, 849, 520, 1032, 648, 727, 1292, 831, 801, 161, 776, 575, 904, 63],
  [514, 642, 1026, 721, 1154, 1282, 1286, 855, 770, 898, 551, 39, 1294, 825, 807, 167, 524, 780, 1036, 593, 526, 1038, 782, 599, 652, 908, 679, 81, 654, 703, 910, 87],
  [664, 536, 798, 542, 920, 792, 926, 670, 1304, 1176, 1056, 544, 843, 1312, 725, 672, 691, 1048, 563, 1054, 9, 521, 51, 649, 829, 1316, 573, 800, 137, 777, 61, 905],
  [666, 538, 1306, 1178, 715, 1050, 853, 1310, 804, 548, 1062, 550, 587, 1060, 597, 806, 922, 794, 819, 1318, 15, 527, 143, 783, 932, 676, 701, 678, 75, 655, 85, 911],
  [1120, 1126, 1388, 872, 866, 1390, 748, 750, 1408, 1337, 1057, 289, 1368, 1209, 728, 417, 1331, 1417, 1203, 1369, 265, 1033, 393, 729, 1088, 1089, 576, 321, 320, 577, 64, 65],
  [1121, 1127, 1410, 1361, 1355, 1423, 1112, 1113, 1394, 874, 1063, 295, 1227, 1345, 600, 345, 868, 1396, 1344, 1233, 271, 1039, 344, 601, 754, 756, 704, 423, 399, 705, 88, 89],
  [944, 950, 816, 694, 688, 822, 560, 566, 841, 719, 1336, 696, 1328, 1080, 1200, 568, 713, 847, 1074, 1334, 690, 1330, 562, 1202, 585, 591, 1084, 830, 828, 1086, 572, 574],
  [3, 27, 515, 643, 667, 539, 1072, 1078, 131, 37, 771, 899, 805, 549, 1340, 824, 13, 141, 525, 781, 923, 795, 818, 1342, 73, 79, 653, 909, 933, 677, 700, 702],
  [864, 742, 1384, 744, 1122, 1382, 1132, 878, 1362, 722, 1185, 441, 1414, 1081, 1313, 313, 1353, 1106, 1421, 1107, 1123, 1416, 1133, 1367, 1225, 594, 1321, 339, 1395, 1087, 880, 319],
  [259, 387, 1027, 723, 1307, 1179, 1411, 1363, 296, 40, 553, 41, 1064, 552, 1065, 297, 269, 338, 1037, 595, 869, 1320, 1398, 1235, 397, 82, 681, 83, 755, 680, 758, 425],
  [736, 870, 1376, 1128, 738, 1378, 876, 1134, 1100, 1359, 1426, 1129, 1101, 1428, 1365, 1135, 716, 1356, 1075, 1424, 435, 1161, 307, 1289, 588, 1228, 1085, 1397, 333, 1297, 317, 881],
  [411, 283, 1155, 1283, 717, 1051, 1357, 1425, 332, 293, 1296, 875, 589, 1061, 1229, 1399, 16, 272, 528, 1040, 17, 529, 273, 1041, 76, 400, 656, 757, 77, 657, 401, 759],
  [608, 614, 1248, 616, 610, 1250, 620, 622, 1114, 860, 1325, 361, 1115, 1349, 862, 367, 858, 1116, 1347, 1117, 355, 1301, 365, 863, 602, 604, 832, 349, 347, 833, 192, 193],
  [353, 359, 1299, 861, 859, 1323, 1118, 1119, 346, 168, 809, 169, 603, 808, 606, 351, 144, 348, 784, 605, 145, 785, 350, 607, 90, 92, 912, 93, 91, 913, 94, 95],
  [1, 25, 129, 31, 7, 135, 49, 55, 513, 641, 769, 897, 519, 775, 647, 903, 665, 537, 799, 543, 921, 793, 927, 671, 1096, 1102, 1364, 848, 842, 1366, 724, 726],
  [945, 951, 817, 695, 689, 823, 561, 567, 840, 718, 1360, 720, 1098, 1358, 1108, 854, 712, 846, 1352, 1104, 714, 1354, 852, 1110, 584, 590, 1224, 592, 586, 1226, 596, 598],
  [257, 385, 290, 34, 263, 314, 391, 58, 1025, 699, 547, 35, 1031, 571, 675, 59, 1305, 1177, 1058, 546, 867, 1314, 749, 674, 1409, 1339, 1059, 291, 1392, 1211, 752, 419],
  [865, 743, 1338, 698, 1329, 1082, 1201, 570, 1386, 746, 1187, 443, 1415, 1083, 1315, 315, 1124, 1383, 1420, 1105, 1125, 1422, 1389, 1111, 1138, 884, 1319, 337, 1139, 1343, 886, 343],
  [409, 281, 308, 287, 10, 266, 52, 394, 1153, 1281, 1290, 873, 522, 1034, 650, 751, 693, 1049, 565, 1055, 11, 523, 53, 651, 1333, 1419, 1205, 1393, 267, 1035, 395, 753],
  [737, 871, 1076, 1335, 692, 1332, 564, 1204, 1377, 1130, 1427, 1131, 1099, 1418, 1109, 1391, 740, 1380, 1077, 1430, 437, 1163, 309, 1291, 882, 1140, 1341, 1141, 331, 1295, 341, 887],
  [352, 358, 322, 162, 138, 324, 66, 68, 1298, 837, 803, 163, 778, 581, 906, 69, 835, 1322, 579, 802, 139, 779, 67, 907, 1094, 1095, 582, 327, 326, 583, 70, 71],
  [609, 615, 1090, 836, 834, 1092, 578, 580, 1249, 618, 1327, 363, 1371, 1093, 856, 325, 612, 1252, 1091, 1373, 357, 1303, 323, 857, 626, 628, 838, 373, 371, 839, 198, 199],
  [4, 28, 260, 388, 412, 284, 305, 311, 516, 644, 1028, 745, 1156, 1284, 1287, 879, 668, 540, 1308, 1180, 739, 1052, 877, 1311, 1097, 1103, 1412, 1385, 1379, 1429, 1136, 1137],
  [5, 29, 517, 645, 669, 541, 1073, 1079, 261, 389, 1029, 747, 1309, 1181, 1413, 1387, 413, 285, 1157, 1285, 741, 1053, 1381, 1431, 329, 335, 1293, 885, 883, 1317, 1142, 1143],
  [132, 42, 300, 44, 354, 298, 364, 172, 772, 900, 557, 45, 1300, 827, 813, 173, 810, 554, 1068, 556, 611, 1066, 621, 812, 1370, 850, 1069, 301, 1251, 1351, 624, 369],
  [133, 43, 773, 901, 811, 555, 1346, 826, 302, 46, 559, 47, 1070, 558, 1071, 303, 356, 299, 1302, 851, 613, 1067, 1253, 1375, 370, 174, 815, 175, 627, 814, 630, 375],
  [18, 146, 274, 360, 20, 276, 148, 366, 530, 786, 1042, 617, 532, 1044, 788, 623, 924, 796, 821, 1324, 21, 533, 149, 789, 844, 1372, 1350, 1257, 277, 1045, 368, 625],
  [19, 147, 531, 787, 925, 797, 820, 1348, 275, 362, 1043, 619, 845, 1326, 1374, 1259, 22, 278, 534, 1046, 23, 535, 279, 1047, 150, 372, 790, 629, 151, 791, 374, 631],
  [96, 102, 402, 104, 98, 404, 108, 110, 658, 914, 685, 105, 660, 709, 916, 111, 938, 682, 707, 684, 99, 661, 109, 917, 730, 732, 710, 429, 405, 711, 112, 113],
  [97, 103, 659, 915, 939, 683, 706, 708, 403, 106, 687, 107, 731, 686, 734, 431, 100, 406, 662, 733, 101, 663, 407, 735, 114, 116, 918, 117, 115, 919, 118, 119]
]

def getWitness1024 (mask : Nat) : Nat × Nat :=
  let packed := listGetNat (listGetD [] witness1024Grid (mask / 32)) (mask % 32)
  (packed / 128, packed % 128)

def checkMaskClassified (mask : Nat) : Bool :=
  let w := getWitness1024 mask
  decide (w.1 < 12) && isPerm5 (getPerm5 w.2) &&
    decide (subMask mask (getPerm5 w.2) = listGetNat t5Masks w.1)

theorem t5Masks_length : t5Masks.length = 12 := rfl

/-- Kernel-verified `S_5` classification of all `2^10 = 1,024` labeled 5-vertex tournaments:
    every `mask < 1024` maps via a verified permutation `π ∈ S_5` to one of the 12 canonical
    representatives in `t5Masks`. -/
theorem all_1024_tournaments_classified :
    ∀ mask, mask < 1024 →
      let w := getWitness1024 mask
      w.1 < 12 ∧ isPerm5 (getPerm5 w.2) = true ∧
        subMask mask (getPerm5 w.2) = listGetNat t5Masks w.1 := by
  intro mask hmask
  have hb := of_checkAll1024 (p := checkMaskClassified) (by decide) mask hmask
  unfold checkMaskClassified at hb
  simp only [Bool.and_eq_true] at hb
  exact ⟨of_decide_eq_true hb.1.1, hb.1.2, of_decide_eq_true hb.2⟩

/-! ### Razborov `N = 5` Sparse Flag-Algebra Block Tables & Combinatorial Verification -/

/-- Sparse matrix entry `(row, col, count)` in `P_{b, g}`. -/
abbrev SparseEntry := Nat × Nat × Int

def allEntriesLt : List SparseEntry → Nat → Bool
  | [], _ => true
  | e :: rest, m => decide (e.1 < m) && decide (e.2.1 < m) && allEntriesLt rest m

theorem of_allEntriesLt {entries : List SparseEntry} {m : Nat} (h : allEntriesLt entries m = true) :
    ∀ e, e ∈ entries → e.1 < m ∧ e.2.1 < m := by
  induction entries with
  | nil => intro e he; cases he
  | cons _ _ ih =>
    simp only [allEntriesLt, Bool.and_eq_true] at h
    intro e he
    cases he with
    | head => exact ⟨of_decide_eq_true h.1.1, of_decide_eq_true h.1.2⟩
    | tail _ hmem => exact ih h.2 e hmem

def evalSparseQuad : List SparseEntry → (Nat → Int) → Int
  | [], _ => 0
  | e :: rest, w => e.2.2 * (w e.1 * w e.2.1) + evalSparseQuad rest w

def sparseSymCoeff (entries : List SparseEntry) (i j : Nat) : Int :=
  match entries with
  | [] => 0
  | e :: rest =>
    (if e.1 = i ∧ e.2.1 = j then e.2.2 else 0) +
    (if e.2.1 = i ∧ e.1 = j then e.2.2 else 0) +
    sparseSymCoeff rest i j

theorem point_quad_sum (m a b : Nat) (v : Int) (w : Nat → Int) (ha : a < m) (hb : b < m) :
    sumRange m (fun i => sumRange m (fun j =>
      (if a = i ∧ b = j then v else 0) * (w i * w j))) = v * (w a * w b) := by
  have h_inner (i : Nat) :
      sumRange m (fun j => (if a = i ∧ b = j then v else 0) * (w i * w j)) =
        (if a = i then v * (w a * w b) else 0) := by
    by_cases hai : a = i
    · subst hai
      have hrew : sumRange m (fun j => (if a = a ∧ b = j then v else 0) * (w a * w j)) =
          sumRange m (fun j => if b = j then v * (w a * w j) else 0) :=
        sumRange_congr (fun j _ => by by_cases hbj : b = j <;> simp [hbj, Int.zero_mul])
      rw [hrew, point_sum_1d m b (fun j => v * (w a * w j)) hb]
      simp
    · simp only [hai, false_and, ↓reduceIte, Int.zero_mul]
      exact sumRange_zero m
  calc sumRange m (fun i => sumRange m (fun j => (if a = i ∧ b = j then v else 0) * (w i * w j)))
    _ = sumRange m (fun i => if a = i then v * (w a * w b) else 0) :=
        sumRange_congr (fun i _ => h_inner i)
    _ = v * (w a * w b) := point_sum_1d m a (fun _ => v * (w a * w b)) ha

theorem two_mul_evalSparseQuad (entries : List SparseEntry) (m : Nat) (w : Nat → Int)
    (h_in : ∀ e, e ∈ entries → e.1 < m ∧ e.2.1 < m) :
    2 * evalSparseQuad entries w =
      sumRange m (fun i => sumRange m (fun j => sparseSymCoeff entries i j * (w i * w j))) := by
  induction entries with
  | nil =>
    simp only [evalSparseQuad, Int.mul_zero]
    symm
    have hz : ∀ i, i < m → sumRange m (fun j => sparseSymCoeff [] i j * (w i * w j)) = 0 := by
      intro i _
      exact (sumRange_congr (fun j _ => by simp [sparseSymCoeff, Int.zero_mul])).trans (sumRange_zero m)
    exact (sumRange_congr hz).trans (sumRange_zero m)
  | cons e rest ih =>
    have he : e.1 < m ∧ e.2.1 < m := h_in e (.head _)
    have hrest : 2 * evalSparseQuad rest w =
        sumRange m (fun i => sumRange m (fun j => sparseSymCoeff rest i j * (w i * w j))) :=
      ih (fun e' hm' => h_in e' (.tail _ hm'))
    unfold evalSparseQuad
    rw [Int.mul_add, hrest]
    have h_split :
        sumRange m (fun i => sumRange m (fun j => sparseSymCoeff (e :: rest) i j * (w i * w j))) =
        (sumRange m (fun i => sumRange m (fun j =>
          (if e.1 = i ∧ e.2.1 = j then e.2.2 else 0) * (w i * w j))) +
         sumRange m (fun i => sumRange m (fun j =>
          (if e.2.1 = i ∧ e.1 = j then e.2.2 else 0) * (w i * w j)))) +
        sumRange m (fun i => sumRange m (fun j => sparseSymCoeff rest i j * (w i * w j))) := by
      rw [sumRange_add, sumRange_add]
      apply sumRange_congr
      intro i _
      rw [sumRange_add, sumRange_add]
      apply sumRange_congr
      intro j _
      simp only [sparseSymCoeff]
      rw [Int.add_mul, Int.add_mul]
    rw [h_split,
        point_quad_sum m e.1 e.2.1 e.2.2 w he.1 he.2,
        point_quad_sum m e.2.1 e.1 e.2.2 w he.2 he.1,
        Int.mul_comm (w e.2.1) (w e.1)]
    omega

/-- Block 0 (`t = 1, k = 3, tau = 0, m = 4, denom = 30`). -/
def blk0Entries (g : Nat) : List SparseEntry :=
  match g with
  | 0 => [(0, 0, 6), (0, 1, 3), (0, 3, 1), (1, 0, 3), (1, 1, 4), (1, 3, 3), (3, 0, 1), (3, 1, 3), (3, 3, 6)]
  | 1 => [(0, 1, 6), (0, 2, 3), (1, 0, 6), (1, 3, 3), (2, 0, 3), (3, 1, 3), (3, 3, 6)]
  | 2 => [(0, 1, 3), (0, 2, 3), (0, 3, 2), (1, 0, 3), (1, 1, 2), (1, 2, 3), (2, 0, 3), (2, 1, 3), (3, 0, 2), (3, 3, 6)]
  | 3 => [(0, 0, 6), (0, 3, 3), (1, 1, 6), (1, 2, 3), (2, 1, 3), (3, 0, 3), (3, 3, 6)]
  | 4 => [(0, 1, 2), (0, 2, 4), (0, 3, 1), (1, 0, 2), (1, 1, 2), (1, 2, 1), (1, 3, 2), (2, 0, 4), (2, 1, 1), (2, 3, 4), (3, 0, 1), (3, 1, 2), (3, 2, 4)]
  | 5 => [(0, 0, 6), (0, 3, 2), (1, 1, 2), (1, 2, 3), (1, 3, 3), (2, 1, 3), (2, 3, 3), (3, 0, 2), (3, 1, 3), (3, 2, 3)]
  | 6 => [(0, 1, 3), (0, 2, 3), (0, 3, 1), (1, 0, 3), (1, 2, 1), (1, 3, 3), (2, 0, 3), (2, 1, 1), (2, 2, 2), (2, 3, 3), (3, 0, 1), (3, 1, 3), (3, 2, 3)]
  | 7 => [(0, 0, 6), (0, 1, 3), (1, 0, 3), (1, 3, 6), (2, 3, 3), (3, 1, 6), (3, 2, 3)]
  | 8 => [(0, 1, 1), (0, 2, 2), (0, 3, 3), (1, 0, 1), (1, 2, 4), (1, 3, 1), (2, 0, 2), (2, 1, 4), (2, 2, 4), (2, 3, 2), (3, 0, 3), (3, 1, 1), (3, 2, 2)]
  | 9 => [(0, 2, 3), (0, 3, 3), (1, 1, 6), (2, 0, 3), (2, 2, 6), (2, 3, 3), (3, 0, 3), (3, 2, 3)]
  | 10 => [(0, 1, 1), (0, 2, 2), (0, 3, 3), (1, 0, 1), (1, 1, 2), (1, 2, 2), (1, 3, 1), (2, 0, 2), (2, 1, 2), (2, 2, 6), (2, 3, 2), (3, 0, 3), (3, 1, 1), (3, 2, 2)]
  | 11 => [(0, 3, 5), (1, 2, 5), (2, 1, 5), (2, 2, 10), (3, 0, 5)]
  | _ => []

def blk0Quad (g : Nat) (w : Nat → Int) : Int := evalSparseQuad (blk0Entries g) w

/-- Block 1 (`t = 3, k = 4, tau = 0, m = 8, denom = 120`). -/
def blk1Entries (g : Nat) : List SparseEntry :=
  match g with
  | 0 => [(0, 0, 2), (0, 4, 1), (0, 6, 1), (0, 7, 1), (4, 0, 1), (4, 4, 2), (4, 6, 1), (4, 7, 1), (6, 0, 1), (6, 4, 1), (6, 6, 2), (6, 7, 1), (7, 0, 1), (7, 4, 1), (7, 6, 1), (7, 7, 2)]
  | 1 => [(0, 5, 3), (4, 5, 3), (5, 0, 3), (5, 4, 3), (6, 7, 3), (7, 6, 3)]
  | 2 => [(0, 1, 1), (0, 3, 1), (1, 0, 1), (3, 0, 1), (4, 5, 1), (4, 7, 1), (5, 4, 1), (5, 5, 2), (5, 6, 2), (5, 7, 1), (6, 5, 2), (7, 4, 1), (7, 5, 1)]
  | 3 => [(0, 2, 3), (2, 0, 3), (4, 6, 3), (5, 7, 3), (6, 4, 3), (7, 5, 3)]
  | 4 => [(0, 1, 1), (0, 7, 1), (1, 0, 1), (1, 4, 1), (1, 6, 1), (3, 4, 1), (3, 6, 1), (3, 7, 1), (4, 1, 1), (4, 3, 1), (6, 1, 1), (6, 3, 1), (7, 0, 1), (7, 3, 1)]
  | 5 => [(0, 2, 1), (0, 6, 1), (1, 7, 1), (2, 0, 1), (2, 2, 2), (2, 4, 2), (2, 6, 1), (3, 7, 1), (4, 2, 2), (6, 0, 1), (6, 2, 1), (7, 1, 1), (7, 3, 1)]
  | 6 => [(0, 5, 1), (1, 4, 1), (1, 5, 1), (2, 3, 1), (2, 5, 1), (2, 7, 1), (3, 2, 1), (3, 6, 1), (4, 1, 1), (5, 0, 1), (5, 1, 1), (5, 2, 1), (6, 3, 1), (7, 2, 1)]
  | 7 => [(0, 4, 3), (2, 6, 3), (2, 7, 3), (4, 0, 3), (6, 2, 3), (7, 2, 3)]
  | 8 => [(0, 3, 1), (1, 1, 2), (1, 6, 1), (1, 7, 1), (3, 0, 1), (3, 3, 2), (3, 4, 1), (4, 3, 1), (6, 1, 1), (7, 1, 1)]
  | 9 => [(1, 2, 3), (2, 1, 3), (3, 5, 3), (5, 3, 3)]
  | 10 => [(1, 2, 1), (1, 3, 1), (1, 5, 1), (2, 1, 1), (2, 3, 1), (2, 5, 1), (3, 1, 1), (3, 2, 1), (3, 5, 1), (5, 1, 1), (5, 2, 1), (5, 3, 1)]
  | 11 => [(1, 3, 5), (3, 1, 5)]
  | _ => []

def blk1Quad (g : Nat) (w : Nat → Int) : Int := evalSparseQuad (blk1Entries g) w

/-- Block 2 (`t = 3, k = 4, tau = 2, m = 8, denom = 120`). -/
def blk2Entries (g : Nat) : List SparseEntry :=
  match g with
  | 0 => []
  | 1 => [(0, 0, 6)]
  | 2 => [(0, 1, 1), (0, 2, 1), (0, 3, 1), (0, 4, 1), (0, 5, 1), (0, 6, 1), (1, 0, 1), (2, 0, 1), (3, 0, 1), (4, 0, 1), (5, 0, 1), (6, 0, 1)]
  | 3 => [(0, 7, 3), (7, 0, 3)]
  | 4 => [(1, 1, 2), (1, 5, 1), (2, 2, 2), (2, 3, 1), (3, 2, 1), (3, 3, 2), (4, 4, 2), (4, 6, 1), (5, 1, 1), (5, 5, 2), (6, 4, 1), (6, 6, 2)]
  | 5 => [(1, 7, 1), (2, 7, 1), (3, 7, 1), (4, 7, 1), (5, 7, 1), (6, 7, 1), (7, 1, 1), (7, 2, 1), (7, 3, 1), (7, 4, 1), (7, 5, 1), (7, 6, 1)]
  | 6 => [(0, 1, 1), (0, 2, 1), (0, 4, 1), (1, 0, 1), (1, 3, 1), (2, 0, 1), (2, 6, 1), (3, 1, 1), (3, 7, 1), (4, 0, 1), (4, 5, 1), (5, 4, 1), (5, 7, 1), (6, 2, 1), (6, 7, 1), (7, 3, 1), (7, 5, 1), (7, 6, 1)]
  | 7 => [(7, 7, 6)]
  | 8 => [(1, 2, 1), (1, 3, 1), (1, 4, 1), (1, 6, 1), (2, 1, 1), (2, 4, 1), (2, 5, 1), (2, 6, 1), (3, 1, 1), (3, 4, 1), (3, 5, 1), (3, 6, 1), (4, 1, 1), (4, 2, 1), (4, 3, 1), (4, 5, 1), (5, 2, 1), (5, 3, 1), (5, 4, 1), (5, 6, 1), (6, 1, 1), (6, 2, 1), (6, 3, 1), (6, 5, 1)]
  | 9 => [(0, 7, 3), (1, 5, 3), (2, 3, 3), (3, 2, 3), (4, 6, 3), (5, 1, 3), (6, 4, 3), (7, 0, 3)]
  | 10 => [(0, 3, 1), (0, 5, 1), (0, 6, 1), (1, 2, 1), (1, 4, 1), (1, 7, 1), (2, 1, 1), (2, 4, 1), (2, 7, 1), (3, 0, 1), (3, 5, 1), (3, 6, 1), (4, 1, 1), (4, 2, 1), (4, 7, 1), (5, 0, 1), (5, 3, 1), (5, 6, 1), (6, 0, 1), (6, 3, 1), (6, 5, 1), (7, 1, 1), (7, 2, 1), (7, 4, 1)]
  | 11 => [(1, 6, 5), (2, 5, 5), (3, 4, 5), (4, 3, 5), (5, 2, 5), (6, 1, 5)]
  | _ => []

def blk2Quad (g : Nat) (w : Nat → Int) : Int := evalSparseQuad (blk2Entries g) w

/-- Combinatorial first-principles generator of a Razborov typed-flag block at `N = 5`
    directly from ordered root tuples `tp` of size `t` and disjoint `(k - t)`-subsets `s1, s2`. -/
def kTuples5 : Nat → List (List Nat)
  | 0 => [[]]
  | r + 1 =>
    (kTuples5 r).foldr (fun tp acc =>
      ([0, 1, 2, 3, 4].filter (fun v => !(tp.contains v))).map (fun v => tp ++ [v]) ++ acc) []

def combSubsets : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, r + 1 => (combSubsets xs r).map (fun s => x :: s) ++ combSubsets xs (r + 1)

def flagCanon (t k fm : Nat) : Nat :=
  let rps := (perms (List.range (k - t))).map (fun p => List.range t ++ p.map (fun x => x + t))
  minSubMask fm rps

def enumBlockFlags (t k tau : Nat) : List Nat :=
  let eAll := (k * (k - 1)) / 2
  let eT := (t * (t - 1)) / 2
  (List.range (1 <<< (eAll - eT))).foldl (fun acc ext =>
    let fm := tau ||| (ext <<< eT)
    let cm := flagCanon t k fm
    if acc.contains cm then acc else acc ++ [cm]) []

def indexOfNat (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => if x == y then 0 else 1 + indexOfNat x ys

def combSymEntry (t k tau g i j : Nat) : Int :=
  let gm := listGetNat t5Masks g
  let flags := enumBlockFlags t k tau
  let tps := kTuples5 t
  tps.foldl (fun acc tp =>
    if t >= 2 && subMask gm tp != tau then acc
    else
      let rem := [0, 1, 2, 3, 4].filter (fun v => !(tp.contains v))
      (combSubsets rem (k - t)).foldl (fun acc1 s1 =>
        let a := indexOfNat (flagCanon t k (subMask gm (tp ++ s1))) flags
        let rem2 := rem.filter (fun v => !(s1.contains v))
        (combSubsets rem2 (k - t)).foldl (fun acc2 s2 =>
          let b := indexOfNat (flagCanon t k (subMask gm (tp ++ s2))) flags
          let d1 : Int := if a == i && b == j then 1 else 0
          let d2 : Int := if b == i && a == j then 1 else 0
          acc2 + d1 + d2) acc1) acc) 0

/-- Kernel-checked combinatorial soundness: all 3 sparse block tables equal the exact
    ordered-subset Razborov pair-extension counts across all 12 5-vertex tournaments. -/
theorem blocks_match_combinatorial_definition :
    (∀ g, g < 12 → ∀ i, i < 4 → ∀ j, j < 4 →
      sparseSymCoeff (blk0Entries g) i j = combSymEntry 1 3 0 g i j) ∧
    (∀ g, g < 12 → ∀ i, i < 8 → ∀ j, j < 8 →
      sparseSymCoeff (blk1Entries g) i j = combSymEntry 3 4 0 g i j) ∧
    (∀ g, g < 12 → ∀ i, i < 8 → ∀ j, j < 8 →
      sparseSymCoeff (blk2Entries g) i j = combSymEntry 3 4 2 g i j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg i hi j hj
    have hb := of_checkAll (n := 12) (p := fun g =>
      checkAll 4 (fun i => checkAll 4 (fun j =>
        decide (sparseSymCoeff (blk0Entries g) i j = combSymEntry 1 3 0 g i j)))) (by decide) g hg
    exact of_decide_eq_true (of_checkAll (of_checkAll hb i hi) j hj)
  · intro g hg i hi j hj
    have hb := of_checkAll (n := 12) (p := fun g =>
      checkAll 8 (fun i => checkAll 8 (fun j =>
        decide (sparseSymCoeff (blk1Entries g) i j = combSymEntry 3 4 0 g i j)))) (by decide) g hg
    exact of_decide_eq_true (of_checkAll (of_checkAll hb i hi) j hj)
  · intro g hg i hi j hj
    have hb := of_checkAll (n := 12) (p := fun g =>
      checkAll 8 (fun i => checkAll 8 (fun j =>
        decide (sparseSymCoeff (blk2Entries g) i j = combSymEntry 3 4 2 g i j)))) (by decide) g hg
    exact of_decide_eq_true (of_checkAll (of_checkAll hb i hi) j hj)

/-! ## 3. Universal Razborov Flag-Algebra State & Symbolic SOS Engines -/

/-- An integer-scaled positive-semidefinite Razborov `N = 5` tournament Flag-Algebra state `(p, S)`:
    `p` gives nonnegative unnormalized weights on the 12 canonical 5-tournaments summing to `S > 0`,
    satisfying the Cauchy-Schwarz / positive-semidefinite flag-product inequalities on all 3 blocks
    for **every** integer test vector `w : Nat → Int`. -/
structure IsFlagAlgebraState (p : Nat → Int) (S : Int) : Prop where
  pos_S : 0 < S
  nonneg_p : ∀ g, g < 12 → 0 ≤ p g
  sum_eq : sumRange 12 p = S
  psd0 : ∀ w : Nat → Int, 0 ≤ sumRange 12 (fun g => p g * blk0Quad g w)
  psd1 : ∀ w : Nat → Int, 0 ≤ sumRange 12 (fun g => p g * blk1Quad g w)
  psd2 : ∀ w : Nat → Int, 0 ≤ sumRange 12 (fun g => p g * blk2Quad g w)

/-- Rank-1 integer SOS cut `(blkIdx, weight, vec)` for upper-bound proofs. -/
structure DualCut where
  blk : Nat
  weight : Nat
  vec : List Int

def vecGet (v : List Int) (i : Nat) : Int := listGetInt v i

def evalCutAtGraph (lLcm : Int) (c : DualCut) (g : Nat) : Int :=
  match c.blk with
  | 0 => (lLcm / 30) * blk0Quad g (vecGet c.vec)
  | 1 => (lLcm / 120) * blk1Quad g (vecGet c.vec)
  | 2 => (lLcm / 120) * blk2Quad g (vecGet c.vec)
  | _ => 0

theorem dualCut_psd {p : Nat → Int} {S : Int} (hp : IsFlagAlgebraState p S)
    (lLcm : Int) (h0 : 0 ≤ lLcm / 30) (h1 : 0 ≤ lLcm / 120) (h2 : 0 ≤ lLcm / 120)
    (c : DualCut) :
    0 ≤ (c.weight : Int) * sumRange 12 (fun g => p g * evalCutAtGraph lLcm c g) := by
  have hw : (0 : Int) ≤ (c.weight : Int) := by omega
  apply Int.mul_nonneg hw
  unfold evalCutAtGraph
  split
  · have heq : sumRange 12 (fun g => p g * ((lLcm / 30) * blk0Quad g (vecGet c.vec))) =
        (lLcm / 30) * sumRange 12 (fun g => p g * blk0Quad g (vecGet c.vec)) := by
      rw [sumRange_mul_left]
      exact sumRange_congr (fun g _ => by rw [← Int.mul_assoc, Int.mul_comm (p g) (lLcm / 30), Int.mul_assoc])
    rw [heq]
    exact Int.mul_nonneg h0 (hp.psd0 (vecGet c.vec))
  · have heq : sumRange 12 (fun g => p g * ((lLcm / 120) * blk1Quad g (vecGet c.vec))) =
        (lLcm / 120) * sumRange 12 (fun g => p g * blk1Quad g (vecGet c.vec)) := by
      rw [sumRange_mul_left]
      exact sumRange_congr (fun g _ => by rw [← Int.mul_assoc, Int.mul_comm (p g) (lLcm / 120), Int.mul_assoc])
    rw [heq]
    exact Int.mul_nonneg h1 (hp.psd1 (vecGet c.vec))
  · have heq : sumRange 12 (fun g => p g * ((lLcm / 120) * blk2Quad g (vecGet c.vec))) =
        (lLcm / 120) * sumRange 12 (fun g => p g * blk2Quad g (vecGet c.vec)) := by
      rw [sumRange_mul_left]
      exact sumRange_congr (fun g _ => by rw [← Int.mul_assoc, Int.mul_comm (p g) (lLcm / 120), Int.mul_assoc])
    rw [heq]
    exact Int.mul_nonneg h2 (hp.psd2 (vecGet c.vec))
  · have hz : sumRange 12 (fun g => p g * 0) = 0 :=
      (sumRange_congr (fun g _ => by simp [Int.mul_zero])).trans (sumRange_zero 12)
    rw [hz]
    exact Int.le_refl 0

def dualSosSum (lLcm : Int) (cuts : List DualCut) (p : Nat → Int) : Int :=
  match cuts with
  | [] => 0
  | c :: rest =>
    (c.weight : Int) * sumRange 12 (fun g => p g * evalCutAtGraph lLcm c g) +
      dualSosSum lLcm rest p

def dualSosCoeff (lLcm : Int) (cuts : List DualCut) (g : Nat) : Int :=
  match cuts with
  | [] => 0
  | c :: rest => (c.weight : Int) * evalCutAtGraph lLcm c g + dualSosCoeff lLcm rest g

theorem dualSosSum_nonneg {p : Nat → Int} {S : Int} (hp : IsFlagAlgebraState p S)
    (lLcm : Int) (h0 : 0 ≤ lLcm / 30) (h1 : 0 ≤ lLcm / 120) (h2 : 0 ≤ lLcm / 120)
    (cuts : List DualCut) :
    0 ≤ dualSosSum lLcm cuts p := by
  induction cuts with
  | nil => exact Int.le_refl 0
  | cons c rest ih =>
    simp only [dualSosSum]
    exact Int.add_le_add (dualCut_psd hp lLcm h0 h1 h2 c) ih

theorem dualSosSum_eq_sumRange (lLcm : Int) (cuts : List DualCut) (p : Nat → Int) :
    dualSosSum lLcm cuts p = sumRange 12 (fun g => p g * dualSosCoeff lLcm cuts g) := by
  induction cuts with
  | nil =>
    simp only [dualSosSum]
    symm
    exact (sumRange_congr (fun g _ => by simp [dualSosCoeff, Int.mul_zero])).trans (sumRange_zero 12)
  | cons c rest ih =>
    simp only [dualSosSum]
    rw [ih, sumRange_mul_left, sumRange_add]
    exact sumRange_congr (fun g _ => by
      simp only [dualSosCoeff]
      rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (c.weight : Int) (p g), Int.mul_assoc])

theorem indicator12_sum (hIdx : Nat) (hh : hIdx < 12) (p : Nat → Int) :
    sumRange 12 (fun g => p g * (if g = hIdx then (1 : Int) else 0)) = p hIdx := by
  have h1 : sumRange 12 (fun g => p g * (if g = hIdx then (1 : Int) else 0)) =
      sumRange 12 (fun g => if hIdx = g then p g else 0) :=
    sumRange_congr (fun g _ => by
      by_cases h : g = hIdx
      · subst h; simp [Int.mul_one]
      · have h2 : hIdx ≠ g := fun heq => h heq.symm
        simp [h, h2, Int.mul_zero])
  rw [h1]
  exact point_sum_1d 12 hIdx p hh

/-- Master certified Razborov SOS upper-bound engine: once `(by decide)` verifies the 12 exact
    integer inequalities `dAll * 1_{g = hIdx} + dualSosCoeff(g) ≤ (dAll * num) / den`,
    the bound `den * p(hIdx) ≤ num * S` holds universally for **all** `IsFlagAlgebraState p S`. -/
theorem prove_flag_upper_bound
    (hIdx : Nat) (hh : hIdx < 12) (num den dAll lLcm : Int) (cuts : List DualCut)
    (hd : 0 < dAll) (hden : 0 < den)
    (hl0 : 0 ≤ lLcm / 30) (hl1 : 0 ≤ lLcm / 120) (hl2 : 0 ≤ lLcm / 120)
    (hcert : checkAll 12 (fun g =>
      decide (dAll * (if g = hIdx then (1 : Int) else 0) + dualSosCoeff lLcm cuts g ≤ (dAll * num) / den)) = true)
    (hdiv : den * ((dAll * num) / den) = dAll * num) :
    ∀ p S, IsFlagAlgebraState p S → den * p hIdx ≤ num * S := by
  intro p S hp
  have hsos_nn : 0 ≤ dualSosSum lLcm cuts p := dualSosSum_nonneg hp lLcm hl0 hl1 hl2 cuts
  have hpt : ∀ g, g < 12 →
      p g * (den * (dAll * (if g = hIdx then (1 : Int) else 0) + dualSosCoeff lLcm cuts g)) ≤
      p g * (dAll * num) := by
    intro g hg
    have hc := of_decide_eq_true (of_checkAll hcert g hg)
    have hc2 : den * (dAll * (if g = hIdx then (1 : Int) else 0) + dualSosCoeff lLcm cuts g) ≤
        den * ((dAll * num) / den) := Int.mul_le_mul_of_nonneg_left hc (Int.le_of_lt hden)
    rw [hdiv] at hc2
    exact Int.mul_le_mul_of_nonneg_left hc2 (hp.nonneg_p g hg)
  have hsum_le := sumRange_mono hpt
  have hrhs : sumRange 12 (fun g => p g * (dAll * num)) = (dAll * num) * S := by
    rw [← sumRange_mul_right, hp.sum_eq, Int.mul_comm]
  have hlhs : sumRange 12 (fun g =>
      p g * (den * (dAll * (if g = hIdx then (1 : Int) else 0) + dualSosCoeff lLcm cuts g))) =
      dAll * (den * p hIdx) + den * dualSosSum lLcm cuts p := by
    have h1 : sumRange 12 (fun g =>
        p g * (den * (dAll * (if g = hIdx then (1 : Int) else 0) + dualSosCoeff lLcm cuts g))) =
        sumRange 12 (fun g => (den * dAll) * (p g * (if g = hIdx then (1 : Int) else 0))) +
        sumRange 12 (fun g => den * (p g * dualSosCoeff lLcm cuts g)) := by
      rw [sumRange_add]
      exact sumRange_congr (fun g _ => by
        rw [Int.mul_add, Int.mul_add]
        have ha : p g * (den * (dAll * (if g = hIdx then (1 : Int) else 0))) =
            (den * dAll) * (p g * (if g = hIdx then (1 : Int) else 0)) := by
          rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (p g) den, Int.mul_assoc den (p g) dAll,
              Int.mul_comm (p g) dAll, ← Int.mul_assoc, Int.mul_assoc (den * dAll) (p g)]
        have hb : p g * (den * dualSosCoeff lLcm cuts g) =
            den * (p g * dualSosCoeff lLcm cuts g) := by
          rw [← Int.mul_assoc, Int.mul_comm (p g) den, Int.mul_assoc]
        rw [ha, hb])
    rw [h1, ← sumRange_mul_left, indicator12_sum hIdx hh p, ← sumRange_mul_left, ← dualSosSum_eq_sumRange]
    have hc : (den * dAll) * p hIdx = dAll * (den * p hIdx) := by
      rw [Int.mul_comm den dAll, Int.mul_assoc]
    rw [hc]
  rw [hlhs, hrhs] at hsum_le
  have hden_sos : 0 ≤ den * dualSosSum lLcm cuts p := Int.mul_nonneg (Int.le_of_lt hden) hsos_nn
  have hbase : dAll * (den * p hIdx) ≤ dAll * (num * S) := by
    have hmul : (dAll * num) * S = dAll * (num * S) := Int.mul_assoc dAll num S
    omega
  exact le_of_pos_mul_le hd hbase

/-! ### Primal SOS Engine (Proving `IsFlagAlgebraState` for Constructive Blow-Up Limits) -/

def primalDot (m : Nat) (u : List Int) (w : Nat → Int) : Int :=
  sumRange m (fun i => vecGet u i * w i)

def primalSosEval (m : Nat) (cuts : List (Nat × List Int)) (w : Nat → Int) : Int :=
  match cuts with
  | [] => 0
  | c :: rest => (c.1 : Int) * (primalDot m c.2 w * primalDot m c.2 w) + primalSosEval m rest w

def primalSosMat (cuts : List (Nat × List Int)) (i j : Nat) : Int :=
  match cuts with
  | [] => 0
  | c :: rest => (c.1 : Int) * (vecGet c.2 i * vecGet c.2 j) + primalSosMat rest i j

theorem primalSosEval_nonneg (m : Nat) (cuts : List (Nat × List Int)) (w : Nat → Int) :
    0 ≤ primalSosEval m cuts w := by
  induction cuts with
  | nil => exact Int.le_refl 0
  | cons c rest ih =>
    simp only [primalSosEval]
    have hc : (0 : Int) ≤ (c.1 : Int) := by omega
    exact Int.add_le_add (Int.mul_nonneg hc (sq_nonneg _)) ih

theorem primalDot_sq_eq (m : Nat) (u : List Int) (w : Nat → Int) :
    primalDot m u w * primalDot m u w =
      sumRange m (fun i => sumRange m (fun j => (vecGet u i * vecGet u j) * (w i * w j))) := by
  unfold primalDot
  rw [sumRange_mul_right]
  apply sumRange_congr
  intro i _
  rw [sumRange_mul_left]
  apply sumRange_congr
  intro j _
  rw [Int.mul_assoc (vecGet u i) (w i) (vecGet u j * w j),
      ← Int.mul_assoc (w i) (vecGet u j) (w j),
      Int.mul_comm (w i) (vecGet u j),
      Int.mul_assoc (vecGet u j) (w i) (w j),
      ← Int.mul_assoc (vecGet u i) (vecGet u j) (w i * w j)]

theorem primalSosEval_eq_mat (m : Nat) (cuts : List (Nat × List Int)) (w : Nat → Int) :
    primalSosEval m cuts w =
      sumRange m (fun i => sumRange m (fun j => primalSosMat cuts i j * (w i * w j))) := by
  induction cuts with
  | nil =>
    simp only [primalSosEval]
    symm
    have hz : ∀ i, i < m → sumRange m (fun j => primalSosMat [] i j * (w i * w j)) = 0 := by
      intro i _
      exact (sumRange_congr (fun j _ => by simp [primalSosMat, Int.zero_mul])).trans (sumRange_zero m)
    exact (sumRange_congr hz).trans (sumRange_zero m)
  | cons c rest ih =>
    simp only [primalSosEval]
    rw [ih, primalDot_sq_eq, sumRange_mul_left, sumRange_add]
    apply sumRange_congr
    intro i _
    rw [sumRange_mul_left, sumRange_add]
    apply sumRange_congr
    intro j _
    simp only [primalSosMat]
    rw [Int.add_mul, Int.mul_assoc (c.1 : Int) (vecGet c.2 i * vecGet c.2 j) (w i * w j)]

def primalBlockSymMat (entriesFn : Nat → List SparseEntry) (p : Nat → Int) (i j : Nat) : Int :=
  sumRange 12 (fun g => p g * sparseSymCoeff (entriesFn g) i j)

theorem scale_sum_blkQuad_eq_primalMat
    (m : Nat) (entriesFn : Nat → List SparseEntry)
    (h_in : ∀ g, g < 12 → ∀ e, e ∈ entriesFn g → e.1 < m ∧ e.2.1 < m)
    (scale : Int) (p : Nat → Int) (w : Nat → Int) :
    (2 * scale) * sumRange 12 (fun g => p g * evalSparseQuad (entriesFn g) w) =
      sumRange m (fun i => sumRange m (fun j => (scale * primalBlockSymMat entriesFn p i j) * (w i * w j))) := by
  have h1 : (2 * scale) * sumRange 12 (fun g => p g * evalSparseQuad (entriesFn g) w) =
      scale * sumRange 12 (fun g => p g * (2 * evalSparseQuad (entriesFn g) w)) := by
    rw [Int.mul_comm 2 scale, Int.mul_assoc, sumRange_mul_left]
    congr 1
    exact sumRange_congr (fun g _ => by rw [← Int.mul_assoc, Int.mul_comm 2 (p g), Int.mul_assoc])
  rw [h1]
  have hswap : ∀ k, k ≤ 12 →
      sumRange k (fun g => p g * (2 * evalSparseQuad (entriesFn g) w)) =
        sumRange m (fun i => sumRange m (fun j =>
          sumRange k (fun g => p g * sparseSymCoeff (entriesFn g) i j) * (w i * w j))) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [sumRange]
      symm
      have hz : ∀ i, i < m → sumRange m (fun j => (0 : Int) * (w i * w j)) = 0 := by
        intro i _
        exact (sumRange_congr (fun j _ => by simp [Int.zero_mul])).trans (sumRange_zero m)
      exact (sumRange_congr hz).trans (sumRange_zero m)
    | succ k ihk =>
      intro hk
      simp only [sumRange, ihk (by omega), two_mul_evalSparseQuad (entriesFn k) m w (h_in k (by omega))]
      rw [sumRange_mul_left, sumRange_add]
      apply sumRange_congr
      intro i _
      rw [sumRange_mul_left, sumRange_add]
      apply sumRange_congr
      intro j _
      rw [Int.add_mul, Int.mul_assoc]
  rw [hswap 12 (Nat.le_refl 12), sumRange_mul_left]
  apply sumRange_congr
  intro i _
  rw [sumRange_mul_left]
  apply sumRange_congr
  intro j _
  unfold primalBlockSymMat
  rw [Int.mul_assoc]

theorem prove_primal_block_psd
    (m : Nat) (entriesFn : Nat → List SparseEntry)
    (h_in : ∀ g, g < 12 → ∀ e, e ∈ entriesFn g → e.1 < m ∧ e.2.1 < m)
    (p : Nat → Int) (cden : Int) (hcden : 0 < 2 * cden)
    (cuts : List (Nat × List Int))
    (hmat : checkAll m (fun i => checkAll m (fun j =>
      decide (cden * primalBlockSymMat entriesFn p i j = primalSosMat cuts i j))) = true) :
    ∀ w : Nat → Int, 0 ≤ sumRange 12 (fun g => p g * evalSparseQuad (entriesFn g) w) := by
  intro w
  have heq := scale_sum_blkQuad_eq_primalMat m entriesFn h_in cden p w
  have hmat_eq :
      sumRange m (fun i => sumRange m (fun j => (cden * primalBlockSymMat entriesFn p i j) * (w i * w j))) =
      primalSosEval m cuts w := by
    rw [primalSosEval_eq_mat]
    apply sumRange_congr
    intro i hi
    apply sumRange_congr
    intro j hj
    have hij := of_decide_eq_true (of_checkAll (of_checkAll hmat i hi) j hj)
    rw [hij]
  rw [hmat_eq] at heq
  apply nonneg_of_pos_mul_nonneg hcden
  rw [heq]
  exact primalSosEval_nonneg m cuts w

theorem blk0_bounds : ∀ g, g < 12 → ∀ e, e ∈ blk0Entries g → e.1 < 4 ∧ e.2.1 < 4 := by
  intro g hg
  exact of_allEntriesLt (of_checkAll (n := 12) (p := fun g => allEntriesLt (blk0Entries g) 4) (by decide) g hg)

theorem blk1_bounds : ∀ g, g < 12 → ∀ e, e ∈ blk1Entries g → e.1 < 8 ∧ e.2.1 < 8 := by
  intro g hg
  exact of_allEntriesLt (of_checkAll (n := 12) (p := fun g => allEntriesLt (blk1Entries g) 8) (by decide) g hg)

theorem blk2_bounds : ∀ g, g < 12 → ∀ e, e ∈ blk2Entries g → e.1 < 8 ∧ e.2.1 < 8 := by
  intro g hg
  exact of_allEntriesLt (of_checkAll (n := 12) (p := fun g => allEntriesLt (blk2Entries g) 8) (by decide) g hg)

/-! ## 4. Constructive Extremal Blow-Up Tournamentons (`IsFlagAlgebraState`) -/

def pairs5 : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

/-- Combinatorial 32-state hypercube orientation formula for 5 i.i.d. uniform points on `S^1`:
    writing `x_i = a_i + b_i / 2 (mod 1)` with `0 < a_0 < ... < a_4 < 1/2` and `b ∈ {0,1}^5`,
    `i → j` (`i < j`) iff `b_i == b_j`. -/
def s1HypercubeMask (bits : Nat) : Nat :=
  pairs5.foldl (fun acc uv =>
    let bi := (bits >>> uv.1) &&& 1
    let bj := (bits >>> uv.2) &&& 1
    if bi == bj then acc ||| (1 <<< edgeBit uv.1 uv.2) else acc) 0

def countS1Hits (clsIdx : Nat) : Int :=
  sumRange 32 (fun bits => if (getWitness1024 (s1HypercubeMask bits)).1 == clsIdx then 1 else 0)

def countQuasirandomHits (clsIdx : Nat) : Int :=
  sumRange 32 (fun hi =>
    sumRange 32 (fun lo =>
      if (getWitness1024 (hi * 32 + lo)).1 == clsIdx then 1 else 0))

def p_transitive (g : Nat) : Int := vecGet [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] g
def primalCuts_transitive_b0 : List (Nat × List Int) := [(7, [6, 3, 0, 1]), (5, [0, 3, 0, 7]), (60, [0, 1, 0, 0])]
def primalCuts_transitive_b1 : List (Nat × List Int) := [(6, [2, 0, 0, 0, 1, 0, 1, 1]), (2, [0, 0, 0, 0, 3, 0, 1, 1]), (1, [0, 0, 0, 0, 0, 0, 4, 1]), (15, [0, 0, 0, 0, 0, 0, 0, 1])]
def primalCuts_transitive_b2 : List (Nat × List Int) := []

theorem state_transitive : IsFlagAlgebraState p_transitive 1 where
  pos_S := by decide
  nonneg_p := fun g hg => of_decide_eq_true (of_checkAll (n := 12) (p := fun g => decide (0 ≤ p_transitive g)) (by decide) g hg)
  sum_eq := by decide
  psd0 := prove_primal_block_psd 4 blk0Entries blk0_bounds p_transitive 21 (by decide) primalCuts_transitive_b0 (by decide)
  psd1 := prove_primal_block_psd 8 blk1Entries blk1_bounds p_transitive 6 (by decide) primalCuts_transitive_b1 (by decide)
  psd2 := prove_primal_block_psd 8 blk2Entries blk2_bounds p_transitive 1 (by decide) primalCuts_transitive_b2 (by decide)

def p_circularS1 (g : Nat) : Int := vecGet [5, 0, 0, 0, 5, 0, 0, 0, 5, 0, 0, 1] g
def primalCuts_circularS1_b0 : List (Nat × List Int) := [(60, [1, 1, 1, 1])]
def primalCuts_circularS1_b1 : List (Nat × List Int) := [(15, [2, 1, 0, 1, 1, 0, 1, 2]), (5, [0, 3, 0, 1, 1, 0, 3, 0]), (40, [0, 0, 0, 1, 1, 0, 0, 0])]
def primalCuts_circularS1_b2 : List (Nat × List Int) := [(15, [0, 2, 1, 1, 1, 1, 2, 0]), (5, [0, 0, 3, 1, 1, 3, 0, 0]), (40, [0, 0, 0, 1, 1, 0, 0, 0])]

theorem state_circularS1 : IsFlagAlgebraState p_circularS1 16 where
  pos_S := by decide
  nonneg_p := fun g hg => of_decide_eq_true (of_checkAll (n := 12) (p := fun g => decide (0 ≤ p_circularS1 g)) (by decide) g hg)
  sum_eq := by decide
  psd0 := prove_primal_block_psd 4 blk0Entries blk0_bounds p_circularS1 1 (by decide) primalCuts_circularS1_b0 (by decide)
  psd1 := prove_primal_block_psd 8 blk1Entries blk1_bounds p_circularS1 3 (by decide) primalCuts_circularS1_b1 (by decide)
  psd2 := prove_primal_block_psd 8 blk2Entries blk2_bounds p_circularS1 3 (by decide) primalCuts_circularS1_b2 (by decide)

def p_quasirandom (g : Nat) : Int := vecGet [15, 5, 15, 5, 15, 15, 15, 5, 15, 5, 15, 3] g
def primalCuts_quasirandom_b0 : List (Nat × List Int) := [(480, [1, 1, 1, 1])]
def primalCuts_quasirandom_b1 : List (Nat × List Int) := [(60, [1, 1, 1, 1, 1, 1, 1, 1])]
def primalCuts_quasirandom_b2 : List (Nat × List Int) := [(60, [1, 1, 1, 1, 1, 1, 1, 1])]

theorem state_quasirandom : IsFlagAlgebraState p_quasirandom 128 where
  pos_S := by decide
  nonneg_p := fun g hg => of_decide_eq_true (of_checkAll (n := 12) (p := fun g => decide (0 ≤ p_quasirandom g)) (by decide) g hg)
  sum_eq := by decide
  psd0 := prove_primal_block_psd 4 blk0Entries blk0_bounds p_quasirandom 1 (by decide) primalCuts_quasirandom_b0 (by decide)
  psd1 := prove_primal_block_psd 8 blk1Entries blk1_bounds p_quasirandom 1 (by decide) primalCuts_quasirandom_b1 (by decide)
  psd2 := prove_primal_block_psd 8 blk2Entries blk2_bounds p_quasirandom 1 (by decide) primalCuts_quasirandom_b2 (by decide)

def p_iteratedC3 (g : Nat) : Int := vecGet [51, 7, 6, 1, 39, 6, 0, 7, 78, 13, 0, 0] g
def primalCuts_iteratedC3_b0 : List (Nat × List Int) := [(780, [1, 1, 1, 1])]
def primalCuts_iteratedC3_b1 : List (Nat × List Int) := [(374187, [15, 52, 13, 0, 13, 0, 39, 28]), (374187, [28, 0, 0, 52, 39, 13, 13, 15]), (4437, [253, 0, (-13 : Int), 0, (-13 : Int), 0, 13, 240]), (117, [0, 0, 240, 0, 493, (-253 : Int), (-493 : Int), 493]), (7104240, [0, 0, 1, 0, 0, 1, 0, 0])]
def primalCuts_iteratedC3_b2 : List (Nat × List Int) := [(12, [1, 13, 13, 13, 13, 13, 13, 1]), (1080, [1, 0, 0, 0, 0, 0, 0, 1])]

theorem state_iteratedC3 : IsFlagAlgebraState p_iteratedC3 208 where
  pos_S := by decide
  nonneg_p := fun g hg => of_decide_eq_true (of_checkAll (n := 12) (p := fun g => decide (0 ≤ p_iteratedC3 g)) (by decide) g hg)
  sum_eq := by decide
  psd0 := prove_primal_block_psd 4 blk0Entries blk0_bounds p_iteratedC3 1 (by decide) primalCuts_iteratedC3_b0 (by decide)
  psd1 := prove_primal_block_psd 8 blk1Entries blk1_bounds p_iteratedC3 3242954 (by decide) primalCuts_iteratedC3_b1 (by decide)
  psd2 := prove_primal_block_psd 8 blk2Entries blk2_bounds p_iteratedC3 13 (by decide) primalCuts_iteratedC3_b2 (by decide)

/-- Kernel-verified combinatorial match: `2 * p_circularS1` equals the exact 32-state `S^1`
    hypercube induced counts, and `8 * p_quasirandom` equals the exact `1,024`-mask uniform counts. -/
theorem s1_and_quasirandom_models_verified :
    (∀ g, g < 12 → 2 * p_circularS1 g = countS1Hits g) ∧
    (∀ g, g < 12 → 8 * p_quasirandom g = countQuasirandomHits g) := by
  constructor
  · intro g hg
    exact of_decide_eq_true (of_checkAll (n := 12)
      (p := fun g => decide (2 * p_circularS1 g = countS1Hits g)) (by decide) g hg)
  · intro g hg
    exact of_decide_eq_true (of_checkAll (n := 12)
      (p := fun g => decide (8 * p_quasirandom g = countQuasirandomHits g)) (by decide) g hg)

/-! ## 5. All 6 Exact Rational 5-Vertex Tournament Inducibility Theorems (`LB = UB`) -/

/-- Exact rational asymptotic inducibility `ind(H) = num / den`:
    1. Universal upper bound `den * p(hIdx) ≤ num * S` for **all** `IsFlagAlgebraState p S`, and
    2. Constructive attainment `den * p_ext(hIdx) = num * S_ext` by an explicit `IsFlagAlgebraState`. -/
def ExactTournamentInducibility (hIdx : Nat) (num den : Int) : Prop :=
  (∀ p S, IsFlagAlgebraState p S → den * p hIdx ≤ num * S) ∧
  (∃ p S, IsFlagAlgebraState p S ∧ den * p hIdx = num * S)

/-- **Theorem 1 (`T5_00_s01234`):** `ind(T5_00_s01234) = 1` (Transitive 5-tournament `T_5`). -/
theorem ind_T5_00_s01234_exact : ExactTournamentInducibility 0 1 1 := by
  constructor
  · intro p S hp
    have h_le : p 0 ≤ sumRange 12 p := by
      have hsub : sumRange 12 (fun g => if g = 0 then p 0 else 0) ≤ sumRange 12 p := by
        apply sumRange_mono
        intro g hg
        by_cases h0 : g = 0
        · subst h0; simp
        · simp [h0]
          exact hp.nonneg_p g hg
      have heq : sumRange 12 (fun g => if g = 0 then p 0 else 0) = p 0 := by
        have h1 : sumRange 12 (fun g => if g = 0 then p 0 else 0) =
            sumRange 12 (fun g => p g * (if g = 0 then (1 : Int) else 0)) :=
          sumRange_congr (fun g _ => by by_cases h0 : g = 0 <;> simp [h0, Int.mul_one, Int.mul_zero])
        rw [h1, indicator12_sum 0 (by decide) p]
      omega
    rw [hp.sum_eq] at h_le
    omega
  · exact ⟨p_transitive, 1, state_transitive, by decide⟩

def dualCuts_T5_04_s11233 : List DualCut := [
  ⟨0, 9, [1, (-1 : Int), (-1 : Int), 1]⟩,
  ⟨0, 4, [1, (-1 : Int), (-1 : Int), 1]⟩,
  ⟨1, 1, [(-6 : Int), 6, 5, (-6 : Int), 6, (-2 : Int), (-6 : Int), 6]⟩,
  ⟨1, 16, [1, (-1 : Int), 0, 1, (-1 : Int), 1, 1, (-1 : Int)]⟩,
  ⟨1, 16, [(-1 : Int), 1, 0, (-1 : Int), 1, 0, (-1 : Int), 1]⟩,
  ⟨1, 4, [0, 0, 1, 0, 0, 0, 0, 0]⟩,
  ⟨1, 4, [0, 0, 0, 0, 0, 1, 0, 0]⟩,
  ⟨1, 4, [(-1 : Int), 1, 0, (-1 : Int), 1, 0, (-1 : Int), 1]⟩,
  ⟨2, 1, [7, 0, 0, 0, 0, 0, 0, (-5 : Int)]⟩,
  ⟨2, 4, [0, (-1 : Int), (-1 : Int), 1, (-1 : Int), 1, 1, 0]⟩,
  ⟨2, 16, [0, 0, 0, 0, 0, 0, 0, 1]⟩,
  ⟨2, 2, [1, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨2, 4, [0, (-1 : Int), (-1 : Int), 1, (-1 : Int), 1, 1, 0]⟩,
  ⟨2, 2, [0, 0, 0, 0, 0, 0, 0, 1]⟩
]

/-- Exact zero-slack SOS certificate theorem for `T5_04_s11233`: `ind(T5_04_s11233) = 5/16`. -/
theorem ind_T5_04_s11233_exact : ExactTournamentInducibility 4 5 16 := by
  constructor
  · exact prove_flag_upper_bound 4 (by decide) 5 16 3840 240 dualCuts_T5_04_s11233
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ⟨p_circularS1, 16, state_circularS1, by decide⟩

def dualCuts_T5_06_s11233 : List DualCut := [
  ⟨0, 4400, [(-139 : Int), 192, 79, (-132 : Int)]⟩,
  ⟨0, 4400, [(-49 : Int), 0, 66, (-17 : Int)]⟩,
  ⟨0, 22809600, [(-1 : Int), 0, 0, 1]⟩,
  ⟨0, 359221, [0, 1, (-1 : Int), 0]⟩,
  ⟨0, 327071, [(-2 : Int), 1, 0, 1]⟩,
  ⟨0, 8505948, [(-1 : Int), 1, 0, 0]⟩,
  ⟨0, 8205745, [(-1 : Int), 0, 1, 0]⟩,
  ⟨0, 8787879, [(-1 : Int), 0, 0, 1]⟩,
  ⟨1, 4400, [(-112 : Int), 613, 538, (-404 : Int), 4, (-716 : Int), (-51 : Int), 128]⟩,
  ⟨1, 4400, [(-12 : Int), 0, 80, (-26 : Int), 0, (-47 : Int), (-3 : Int), 8]⟩,
  ⟨1, 4400, [(-89 : Int), 0, 0, 67, 0, 24, 2, (-4 : Int)]⟩,
  ⟨1, 15840000, [(-1 : Int), 0, 0, 0, 1, 0, 0, 0]⟩,
  ⟨1, 4400, [(-74 : Int), 0, 0, 0, 0, 77, 2, (-5 : Int)]⟩,
  ⟨1, 15840000, [(-1 : Int), 0, 0, 0, 0, 0, 1, 0]⟩,
  ⟨1, 16372400, [(-1 : Int), 0, 0, 0, 0, 0, 0, 1]⟩,
  ⟨1, 681504, [(-2 : Int), 1, 0, 1, 0, 0, 0, 0]⟩,
  ⟨1, 1009232, [(-2 : Int), 0, 1, 0, 1, 0, 0, 0]⟩,
  ⟨1, 2738160, [0, 0, 1, 0, 0, (-1 : Int), 0, 0]⟩,
  ⟨1, 564400, [0, 0, 0, 0, 1, 0, (-1 : Int), 0]⟩,
  ⟨1, 8329696, [(-1 : Int), 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨1, 5263808, [(-1 : Int), 0, 1, 0, 0, 0, 0, 0]⟩,
  ⟨1, 8329696, [(-1 : Int), 0, 0, 1, 0, 0, 0, 0]⟩,
  ⟨1, 7437568, [(-1 : Int), 0, 0, 0, 1, 0, 0, 0]⟩,
  ⟨1, 6273040, [(-1 : Int), 0, 0, 0, 0, 1, 0, 0]⟩,
  ⟨1, 8446800, [(-1 : Int), 0, 0, 0, 0, 0, 1, 0]⟩,
  ⟨1, 9011200, [(-1 : Int), 0, 0, 0, 0, 0, 0, 1]⟩,
  ⟨2, 4400, [(-377 : Int), 523, 64, (-381 : Int), 64, (-270 : Int), 116, 261]⟩,
  ⟨2, 4400, [(-334 : Int), 0, 519, (-225 : Int), 57, 150, (-398 : Int), 231]⟩,
  ⟨2, 4400, [(-307 : Int), 0, 0, 276, 354, (-132 : Int), (-48 : Int), (-143 : Int)]⟩,
  ⟨2, 4400, [(-119 : Int), 0, 0, 0, 375, (-382 : Int), (-292 : Int), 418]⟩,
  ⟨2, 17600, [(-22 : Int), 0, 0, 0, 0, 57, 26, (-61 : Int)]⟩,
  ⟨2, 39600, [(-9 : Int), 0, 0, 0, 0, 0, 34, (-25 : Int)]⟩,
  ⟨2, 44884400, [(-1 : Int), 0, 0, 0, 0, 0, 0, 1]⟩,
  ⟨2, 4018816, [0, 1, 0, 0, 0, (-1 : Int), 0, 0]⟩,
  ⟨2, 549456, [0, 1, 0, 0, 0, 0, 0, (-1 : Int)]⟩,
  ⟨2, 4442928, [(-1 : Int), 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨2, 9011200, [(-1 : Int), 0, 1, 0, 0, 0, 0, 0]⟩,
  ⟨2, 9011200, [(-1 : Int), 0, 0, 1, 0, 0, 0, 0]⟩,
  ⟨2, 9011200, [(-1 : Int), 0, 0, 0, 1, 0, 0, 0]⟩,
  ⟨2, 4992384, [(-1 : Int), 0, 0, 0, 0, 1, 0, 0]⟩,
  ⟨2, 9011200, [(-1 : Int), 0, 0, 0, 0, 0, 1, 0]⟩,
  ⟨2, 8461744, [(-1 : Int), 0, 0, 0, 0, 0, 0, 1]⟩
]

/-- Exact zero-slack SOS certificate theorem for `T5_06_s11233`: `ind(T5_06_s11233) = 15/128`. -/
theorem ind_T5_06_s11233_exact : ExactTournamentInducibility 6 15 128 := by
  constructor
  · exact prove_flag_upper_bound 6 (by decide) 15 128 553648128000 1920 dualCuts_T5_06_s11233
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ⟨p_quasirandom, 128, state_quasirandom, by decide⟩

def dualCuts_T5_08_s12223 : List DualCut := [
  ⟨0, 9, [(-5 : Int), 6, 4, (-5 : Int)]⟩,
  ⟨0, 225, [1, (-2 : Int), 0, 1]⟩,
  ⟨0, 2, [(-1 : Int), 1, 1, (-1 : Int)]⟩,
  ⟨0, 36, [0, (-1 : Int), 1, 0]⟩,
  ⟨0, 28, [1, (-2 : Int), 0, 1]⟩,
  ⟨2, 1, [0, 35, (-37 : Int), (-37 : Int), 2, 35, 2, 0]⟩,
  ⟨2, 1225, [0, 0, (-1 : Int), (-1 : Int), 1, 0, 1, 0]⟩,
  ⟨2, 10000, [(-1 : Int), 0, 0, 0, 0, 0, 0, 1]⟩,
  ⟨2, 60, [0, 1, (-1 : Int), (-1 : Int), 0, 1, 0, 0]⟩,
  ⟨2, 64, [0, 0, (-1 : Int), (-1 : Int), 1, 0, 1, 0]⟩,
  ⟨2, 64, [(-1 : Int), 0, 0, 0, 0, 0, 0, 1]⟩
]

/-- Exact zero-slack SOS certificate theorem for `T5_08_s12223`: `ind(T5_08_s12223) = 3/8`. -/
theorem ind_T5_08_s12223_exact : ExactTournamentInducibility 8 3 8 := by
  constructor
  · exact prove_flag_upper_bound 8 (by decide) 3 8 30720 120 dualCuts_T5_08_s12223
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ⟨p_iteratedC3, 208, state_iteratedC3, by decide⟩

def dualCuts_T5_09_s12223 : List DualCut := [
  ⟨0, 4, [1, (-1 : Int), (-1 : Int), 1]⟩,
  ⟨0, 1, [1, (-1 : Int), (-1 : Int), 1]⟩,
  ⟨2, 1, [(-4 : Int), (-3 : Int), (-9 : Int), 9, (-3 : Int), 3, 3, 4]⟩,
  ⟨2, 1, [(-3 : Int), (-8 : Int), 0, 0, (-2 : Int), 8, 2, 3]⟩,
  ⟨2, 4, [(-1 : Int), 0, 0, 0, (-4 : Int), 0, 4, 1]⟩,
  ⟨2, 49, [(-1 : Int), 0, 0, 0, 0, 0, 0, 1]⟩,
  ⟨2, 1, [0, 0, (-1 : Int), 1, 0, 0, 0, 0]⟩,
  ⟨2, 4, [0, (-1 : Int), 0, 0, 0, 1, 0, 0]⟩,
  ⟨2, 4, [0, 0, 0, 0, (-1 : Int), 0, 1, 0]⟩,
  ⟨2, 2, [(-1 : Int), 0, 0, 0, 0, 0, 0, 1]⟩
]

/-- Exact zero-slack SOS certificate theorem for `T5_09_s12223`: `ind(T5_09_s12223) = 1/16`. -/
theorem ind_T5_09_s12223_exact : ExactTournamentInducibility 9 1 16 := by
  constructor
  · exact prove_flag_upper_bound 9 (by decide) 1 16 3840 240 dualCuts_T5_09_s12223
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ⟨p_iteratedC3, 208, state_iteratedC3, by decide⟩

def dualCuts_T5_11_s22222 : List DualCut := [
  ⟨1, 15, [1, (-1 : Int), 0, 1, (-1 : Int), 0, 1, (-1 : Int)]⟩,
  ⟨1, 15, [0, 0, 1, 0, 0, (-1 : Int), 0, 0]⟩,
  ⟨2, 1, [3, 5, 5, (-5 : Int), 5, (-5 : Int), (-5 : Int), (-3 : Int)]⟩
]

/-- Exact zero-slack SOS certificate theorem for `T5_11_s22222`: `ind(T5_11_s22222) = 1/16`. -/
theorem ind_T5_11_s22222_exact : ExactTournamentInducibility 11 1 16 := by
  constructor
  · exact prove_flag_upper_bound 11 (by decide) 1 16 1920 240 dualCuts_T5_11_s22222
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ⟨p_circularS1, 16, state_circularS1, by decide⟩

/-- **Quasirandomness-Forcing Identity (`T5_06_s11233`):**
    Unlike inequality-only SOS bounds, `dualCuts_T5_06_s11233` has **zero slack on ALL 12
    5-vertex tournaments simultaneously** (`12/12` sharp): for *every* function `p : Nat → Int`
    with `sumRange 12 p = S`,
    `553648128000 * (128 * p 6) + 128 * dualSosSum 1920 dualCuts_T5_06_s11233 p = (553648128000 * 15) * S`. -/
theorem ind_T5_06_quasirandom_identity (p : Nat → Int) (S : Int) (hsum : sumRange 12 p = S) :
    553648128000 * (128 * p 6) + 128 * dualSosSum 1920 dualCuts_T5_06_s11233 p = (553648128000 * 15) * S := by
  have hcert : ∀ g, g < 12 →
      128 * (553648128000 * (if g = 6 then (1 : Int) else 0) + dualSosCoeff 1920 dualCuts_T5_06_s11233 g) =
      553648128000 * 15 := by
    intro g hg
    exact of_decide_eq_true (of_checkAll (n := 12) (p := fun g =>
      decide (128 * (553648128000 * (if g = 6 then (1 : Int) else 0) +
        dualSosCoeff 1920 dualCuts_T5_06_s11233 g) = 553648128000 * 15)) (by decide) g hg)
  have h1 : sumRange 12 (fun g =>
      p g * (128 * (553648128000 * (if g = 6 then (1 : Int) else 0) +
        dualSosCoeff 1920 dualCuts_T5_06_s11233 g))) =
      sumRange 12 (fun g => p g * (553648128000 * 15)) :=
    sumRange_congr (fun g hg => by rw [hcert g hg])
  have hrhs : sumRange 12 (fun g => p g * (553648128000 * 15)) = (553648128000 * 15) * S := by
    rw [← sumRange_mul_right, hsum, Int.mul_comm]
  have hlhs : sumRange 12 (fun g =>
      p g * (128 * (553648128000 * (if g = 6 then (1 : Int) else 0) +
        dualSosCoeff 1920 dualCuts_T5_06_s11233 g))) =
      553648128000 * (128 * p 6) + 128 * dualSosSum 1920 dualCuts_T5_06_s11233 p := by
    have hsplit : sumRange 12 (fun g =>
        p g * (128 * (553648128000 * (if g = 6 then (1 : Int) else 0) +
          dualSosCoeff 1920 dualCuts_T5_06_s11233 g))) =
        sumRange 12 (fun g => (128 * 553648128000) * (p g * (if g = 6 then (1 : Int) else 0))) +
        sumRange 12 (fun g => 128 * (p g * dualSosCoeff 1920 dualCuts_T5_06_s11233 g)) := by
      rw [sumRange_add]
      exact sumRange_congr (fun g _ => by
        rw [Int.mul_add, Int.mul_add]
        have ha : p g * (128 * (553648128000 * (if g = 6 then (1 : Int) else 0))) =
            (128 * 553648128000) * (p g * (if g = 6 then (1 : Int) else 0)) := by
          rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (p g) 128,
              Int.mul_assoc 128 (p g) 553648128000, Int.mul_comm (p g) 553648128000, ← Int.mul_assoc,
              Int.mul_assoc (128 * 553648128000) (p g)]
        have hb : p g * (128 * dualSosCoeff 1920 dualCuts_T5_06_s11233 g) =
            128 * (p g * dualSosCoeff 1920 dualCuts_T5_06_s11233 g) := by
          rw [← Int.mul_assoc, Int.mul_comm (p g) 128, Int.mul_assoc]
        rw [ha, hb])
    rw [hsplit, ← sumRange_mul_left, indicator12_sum 6 (by decide) p,
        ← sumRange_mul_left, ← dualSosSum_eq_sumRange]
    have hc : (128 * (553648128000 : Int)) * p 6 = 553648128000 * (128 * p 6) := by
      rw [Int.mul_comm (128 : Int) 553648128000, Int.mul_assoc]
    rw [hc]
  rw [← hlhs, h1, hrhs]

/-- **Master Theorem:** Simultaneous machine-checked proof of all 6 exact rational 5-vertex
    tournament asymptotic inducibilities (`1`, `5/16`, `15/128`, `3/8`, `1/16`, `1/16`). -/
theorem all_six_exact_5vertex_tournament_inducibilities :
    ExactTournamentInducibility 0 1 1 ∧
    ExactTournamentInducibility 4 5 16 ∧
    ExactTournamentInducibility 6 15 128 ∧
    ExactTournamentInducibility 8 3 8 ∧
    ExactTournamentInducibility 9 1 16 ∧
    ExactTournamentInducibility 11 1 16 :=
  ⟨ind_T5_00_s01234_exact,
   ind_T5_04_s11233_exact,
   ind_T5_06_s11233_exact,
   ind_T5_08_s12223_exact,
   ind_T5_09_s12223_exact,
   ind_T5_11_s22222_exact⟩

/-- Paired `SLIR-v3` (`caps = 0`, `axiom_mask = 0x0000`) `.slab` certificates under
    `units/tourn5_exact/`: `(filename, bytes, rn_parity_digest)`. -/
def tourn5ExactSlabManifest : List (String × Nat × String) := [
  ("EXACT_N5_T5_00_s01234.slab", 12288, "01177fd102c64e218d45c42b789b2676b6b4d2e2dec10d61e0e2db80e150c6dc"),
  ("EXACT_N5_T5_04_s11233.slab", 16384, "b84d1477a7b7f5489a347d881e53afff4054dba862f9e1008cf6ad5cbb23011e"),
  ("EXACT_N5_T5_06_s11233.slab", 16384, "8dc29ab6e6f64e9a73bc853149f6dbd84dc5fcccea580b9d667d3ce75ba0964c"),
  ("EXACT_N5_T5_08_s12223.slab", 16384, "d46774abd3350da276765c47e22db5577dc4e186cdad03e7b4bd22ea83141c07"),
  ("EXACT_N5_T5_09_s12223.slab", 16384, "7fc28caa411befa6241351bf88e61e2b8e9c786a0cfc00b61000afd0bf9058b4"),
  ("EXACT_N5_T5_11_s22222.slab", 12288, "826b1ef914fc7c71482c9f1ac30e6a42b0c36ef594629f98f1000641b293f20b")
]

theorem tourn5_slab_manifest_count : tourn5ExactSlabManifest.length = 6 := rfl

end Silicon2LTT.TournamentInducibility
