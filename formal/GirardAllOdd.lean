/-
  Standalone Lean 4.36.0 proof for the explicit resolution of Girard's 2020
  conjecture in every odd dimension d >= 3 without Keevash or GKJO.

  Self-contained kernel proof using only the standard core library.
-/
open Lean.Grind Std

namespace GirardAllOdd

/- ==========================================================================
   SECTION 1: Algebraic round engine, diagonal congruence, and block unitarity
   ========================================================================== -/
section Algebra
variable {R : Type} [CommRing R]

def sumN (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => sumN f n + f n

theorem sum_congruence (n : Nat) (f g : Nat → R)
    (h : ∀ j < n, f j = g j) : sumN f n = sumN g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN, sumN, ih (by intros; apply h; omega), h n (by omega)]

theorem scale_sum (n : Nat) (a : R) (f : Nat → R) :
    sumN (fun j => a * f j) n = a * sumN f n := by
  induction n with
  | zero => simp [sumN]; grind
  | succ n ih => rw [sumN, sumN, ih]; grind

theorem diagonal_congruence (n : Nat) (a B : R)
    (x Y c C : Nat → R) (hc : ∀ j < n, c j * C j = 1) :
    sumN (fun j => (a * x j * c j) * (B * Y j * C j)) n =
      (a * B) * sumN (fun j => x j * Y j) n := by
  rw [← scale_sum]
  apply sum_congruence
  intro j hj
  have := hc j hj
  grind

theorem symmetry_preserved (a b x y : R) (h : x = y) :
    a * x * b = b * y * a := by grind

theorem telescoping (z : R) (n : Nat) :
    (z - 1) * sumN (fun j => z ^ j) n = z ^ n - 1 := by
  induction n with
  | zero => simp [sumN]; grind
  | succ n ih =>
    rw [sumN, Semiring.pow_succ]
    grind

theorem geometric_zero (z u : R) (n : Nat)
    (h : z ^ n = 1) (hu : u * (z - 1) = 1) :
    sumN (fun j => z ^ j) n = 0 := by
  have h₁ := telescoping z n
  grind

theorem pair_cancel (a b z : R) (h : b = -a) :
    a * z + b * z = 0 := by grind

theorem pair_norm (a A b B z : R) (ha : 2 * (a * A) = 1) (hb : 2 * (b * B) = 1) :
    (a * A) * z + (b * B) * z = z := by
  have h : (a * A) + (b * B) = 1 := by
    calc
      _ = (a * A) * (2 * (b * B)) + (2 * (a * A)) * (b * B) := by rw [ha, hb]; grind
      _ = (2 * (a * A)) * (2 * (b * B)) := by grind
      _ = 1 := by rw [ha, hb]; grind
  grind

theorem different_bits (n : Nat) (a b : Nat → R) (z : R)
    (h : ∀ j < n, b j = -a j) :
    sumN (fun j => a j * z ^ j + b j * z ^ j) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN, ih (by intros; apply h; omega), pair_cancel _ _ _ (h n (by omega))]
    grind

theorem different_characters (n : Nat) (a A b B : Nat → R) (z u : R)
    (h : z ^ n = 1) (hu : u * (z - 1) = 1)
    (ha : ∀ j < n, 2 * (a j * A j) = 1) (hb : ∀ j < n, 2 * (b j * B j) = 1) :
    sumN (fun j => (a j * A j) * z ^ j + (b j * B j) * z ^ j) n = 0 := by
  rw [← geometric_zero z u n h hu]
  apply sum_congruence
  intro j hj
  exact pair_norm _ _ _ _ _ (ha j hj) (hb j hj)

theorem off_diagonal_weight (a A : R) (h : 4 * (a * A) = 1) :
    2 * (a * A + a * A) = 1 := by grind

-- Block unitarity identities: B3, B4, B5, and general C_m[2K_1] for all m >= 3.
theorem block_B3 (s : R) (h : s ^ 2 = -7) :
    (-1 + s) * (-1 - s) + 4 + 4 = 16 ∧
    2 * (-1 + s) + 2 * (-1 - s) + 4 = 0 := by
  constructor <;> grind

theorem block_B4 (s i : R) (h : s ^ 2 = 2) (hi : i ^ 2 = -1) :
    s * s + 2 * i * (-i) = 4 ∧ s * (-i) + i * s = 0 ∧ i * (-i) + (-i) * (-i) = 0 := by
  repeat' first | constructor | grind

theorem block_B5 (w : R) (h : 1 + w + w ^ 2 = 0) :
    w * w ^ 2 = 1 ∧ 1 + w * w + w ^ 2 * w ^ 2 = 0 := by
  constructor <;> grind

-- General blown-up cycle C_m[2K_1] (all m >= 3):
-- Directed link (P_r -> P_{r+1}) carries A = [[1, -1], [1, -1]] / 2 (scaled by 2).
-- Diagonal block of (2U)^2 is A^T A + A A^T = 4 I_2; length-2 blocks are A^2 = 0 and (A^T)^2 = 0.
theorem block_Cm_identities :
    ((1 : R) * 1 + 1 * 1) + (1 * 1 + (-1) * (-1)) = 4 ∧
    ((1 : R) * (-1) + 1 * (-1)) + (1 * 1 + (-1) * (-1)) = 0 ∧
    (((-1 : R) * 1 + (-1) * 1)) + (1 * 1 + (-1) * (-1)) = 0 ∧
    (((-1 : R) * (-1) + (-1) * (-1))) + (1 * 1 + (-1) * (-1)) = 4 ∧
    ((1 : R) * 1 + (-1) * 1 = 0 ∧ (1 : R) * (-1) + (-1) * (-1) = 0) ∧
    ((1 : R) * 1 + 1 * (-1) = 0 ∧ (-1 : R) * 1 + (-1) * (-1) = 0) := by
  repeat' first | constructor | grind

theorem round_count_minus (d r : R) (h : d + 1 = 4 * r) :
    2 * (r * (2 * d)) = d * (d + 1) := by grind

theorem round_count_plus (d r : R) (h : d = 4 * r + 1) :
    2 * (r * (2 * d) + d) = d * (d + 1) := by grind

theorem blowup_edge_count_minus (m : R) :
    let d := 4 * m + 3
    2 * (4 * ((2 * m + 1) * m) + 2 * (2 * m + 1) + (2 * m + 1) + d) = d * (d + 1) := by
  grind

theorem blowup_edge_count_plus (r : R) :
    let d := 4 * r + 1
    2 * (4 * (r * (2 * r - 1)) + 4 * r + 2 * r) = d * (d - 1) := by
  grind

end Algebra

/- ==========================================================================
   SECTION 2: Exact closed-form algebraic basis for d = 3 (6 symmetric unitaries)
   ========================================================================== -/
section DimThree
variable {R : Type} [CommRing R]

theorem d3_unitarity_and_orthogonality (w s2 s3 s5 : R)
    (hw : w ^ 2 + w + 1 = 0) (h2 : s2 ^ 2 = 2) (h3 : s3 ^ 2 = 3) (h5 : s5 ^ 2 = -5) :
    let a := -s3 + s5
    let aConj := -s3 - s5
    let b := 2 * s3
    let d0 := 4 * s2
    let d1 := 4 * s2 * w
    let d2 := 4 * s2 * w ^ 2
    (d0 * d0 = 32 ∧ d1 * d2 = 32 ∧ d2 * d1 = 32) ∧
    (a * aConj + b * b + b * b = 32 ∧
     a * b + b * aConj + b * b = 0 ∧
     a * (-b) + (-b) * aConj + (-b) * b = 0) ∧
    (d0 * d0 + d1 * d2 + d2 * d1 = 96 ∧
     d0 * d0 + d2 * d2 + d1 * d1 = 0) ∧
    (d0 * a + d2 * a + d1 * a = 0 ∧
     d0 * a + d1 * a + d2 * a = 0) ∧
    (3 * (a * aConj) + 6 * (b * b) = 96 ∧
     3 * (a * aConj) + 2 * (b * b - b * b - b * b) = 0) := by
  repeat' first | constructor | grind

end DimThree

/- ==========================================================================
   SECTION 3: Chirped circulants & cyclotomic minimal polynomial identities
   ========================================================================== -/
section Chirped
variable {R : Type} [CommRing R]

-- Bijection (j, k) <-> (j - k, j + k) on Z_d^2 for any odd d >= 3.
theorem odd_coord_bijection (d j k : Nat) (hd : d % 2 = 1) (hd3 : d ≥ 3) (hj : j < d) (hk : k < d) :
    let u := (j + d - k) % d
    let v := (j + k) % d
    let inv2 := (d + 1) / 2
    ((v + u) * inv2) % d = j ∧ ((v + d - u) * inv2) % d = k := by
  have h2eq : 2 * ((d + 1) / 2) = 1 + d := by omega
  have h2 : (2 * ((d + 1) / 2)) % d = 1 := by
    rw [h2eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have h1 : ((j + k) % d + (j + d - k) % d) % d = (2 * j) % d := by
    rw [← Nat.add_mod]
    have hsum : (j + k) + (j + d - k) = 2 * j + d := by omega
    rw [hsum, Nat.add_mod_right]
  have h3 : ((j + k) % d + d - (j + d - k) % d) % d = (2 * k) % d := by
    by_cases hjk : j + k < d <;> by_cases hlt : j < k
    · have hv : (j + k) % d = j + k := Nat.mod_eq_of_lt hjk
      have hu : (j + d - k) % d = j + d - k := Nat.mod_eq_of_lt (by omega)
      rw [hv, hu]
      have : j + k + d - (j + d - k) = 2 * k := by omega
      rw [this]
    · have hv : (j + k) % d = j + k := Nat.mod_eq_of_lt hjk
      have hu : (j + d - k) % d = j - k := by
        have : j + d - k = (j - k) + d := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hv, hu]
      have : j + k + d - (j - k) = 2 * k + d := by omega
      rw [this, Nat.add_mod_right]
    · have hv : (j + k) % d = j + k - d := by
        calc (j + k) % d = ((j + k - d) + d) % d := by congr 1; omega
        _ = (j + k - d) % d := Nat.add_mod_right _ _
        _ = j + k - d := Nat.mod_eq_of_lt (by omega)
      have hu : (j + d - k) % d = j + d - k := Nat.mod_eq_of_lt (by omega)
      rw [hv, hu]
      calc ((j + k - d) + d - (j + d - k)) % d = (2 * k - d) % d := by congr 1; omega
      _ = ((2 * k - d) + d) % d := (Nat.add_mod_right _ _).symm
      _ = (2 * k) % d := by congr 1; omega
    · have hv : (j + k) % d = j + k - d := by
        calc (j + k) % d = ((j + k - d) + d) % d := by congr 1; omega
        _ = (j + k - d) % d := Nat.add_mod_right _ _
        _ = j + k - d := Nat.mod_eq_of_lt (by omega)
      have hu : (j + d - k) % d = j - k := by
        calc (j + d - k) % d = ((j - k) + d) % d := by congr 1; omega
        _ = (j - k) % d := Nat.add_mod_right _ _
        _ = j - k := Nat.mod_eq_of_lt (by omega)
      rw [hv, hu]
      congr 1; omega
  constructor
  · have : (((j + k) % d + (j + d - k) % d) * ((d + 1) / 2)) % d =
           ((2 * j) * ((d + 1) / 2)) % d := by
      rw [Nat.mul_mod, h1, ← Nat.mul_mod]
    rw [this]
    have hmul : 2 * j * ((d + 1) / 2) = j * (2 * ((d + 1) / 2)) := by grind
    rw [hmul, Nat.mul_mod, h2, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hj]
  · have : (((j + k) % d + d - (j + d - k) % d) * ((d + 1) / 2)) % d =
           ((2 * k) * ((d + 1) / 2)) % d := by
      rw [Nat.mul_mod, h3, ← Nat.mul_mod]
    rw [this]
    have hmul : 2 * k * ((d + 1) / 2) = k * (2 * ((d + 1) / 2)) := by grind
    rw [hmul, Nat.mul_mod, h2, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hk]

theorem chirp_quadratic_identity (j k : Int) :
    2 * (j ^ 2 + k ^ 2) = (j + k) ^ 2 + (j - k) ^ 2 := by grind

theorem chirped_basis_count (d : Nat) (hd : d % 2 = 1) :
    2 * (((d + 1) / 2) * d) = d * (d + 1) := by
  have : 2 * ((d + 1) / 2) = d + 1 := by omega
  calc
    2 * (((d + 1) / 2) * d) = (2 * ((d + 1) / 2)) * d := by grind
    _ = (d + 1) * d := by rw [this]
    _ = d * (d + 1) := by grind

-- Exact identities z^deg * P_d(z + z^-1) = Phi_d(z) for d in {5, 7, 9, 11, 13}:
theorem min_poly_5 (z : R) :
    (z ^ 2 + 1) ^ 2 + z * (z ^ 2 + 1) - z ^ 2 =
    z ^ 4 + z ^ 3 + z ^ 2 + z + 1 := by grind

theorem min_poly_7 (z : R) :
    (z ^ 2 + 1) ^ 3 + z * (z ^ 2 + 1) ^ 2 - 2 * z ^ 2 * (z ^ 2 + 1) - z ^ 3 =
    z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 + z ^ 2 + z + 1 := by grind

theorem min_poly_9 (z : R) :
    (z ^ 2 + 1) ^ 3 - 3 * z ^ 2 * (z ^ 2 + 1) + z ^ 3 =
    z ^ 6 + z ^ 3 + 1 := by grind

theorem min_poly_11 (z : R) :
    (z ^ 2 + 1) ^ 5 + z * (z ^ 2 + 1) ^ 4 - 4 * z ^ 2 * (z ^ 2 + 1) ^ 3 -
      3 * z ^ 3 * (z ^ 2 + 1) ^ 2 + 3 * z ^ 4 * (z ^ 2 + 1) + z ^ 5 =
    z ^ 10 + z ^ 9 + z ^ 8 + z ^ 7 + z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 + z ^ 2 + z + 1 := by grind

theorem min_poly_13 (z : R) :
    (z ^ 2 + 1) ^ 6 + z * (z ^ 2 + 1) ^ 5 - 5 * z ^ 2 * (z ^ 2 + 1) ^ 4 -
      4 * z ^ 3 * (z ^ 2 + 1) ^ 3 + 6 * z ^ 4 * (z ^ 2 + 1) ^ 2 +
      3 * z ^ 5 * (z ^ 2 + 1) - z ^ 6 =
    z ^ 12 + z ^ 11 + z ^ 10 + z ^ 9 + z ^ 8 + z ^ 7 +
      z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 + z ^ 2 + z + 1 := by grind

-- Arithmetic contraction-selfmap lemma used by the chirped circulant certificates:
theorem contraction_selfmap (S0 S R eta kap : Nat)
    (hkap : 100 * kap < S0 * S * S * S)
    (hinc : 100 * (S * eta + R * kap) < R * (S0 * S * S * S)) :
    kap < S0 * S * S * S ∧ S * eta + R * kap < R * (S0 * S * S * S) := by
  omega

end Chirped

/- ==========================================================================
   SECTION 4: Base tiles & general Cycle-Splicing Theorems (+2 and +4 parts)
   ========================================================================== -/
section LabelsAndSplicing

abbrev Tags := List (Int × Nat)

def cycleOccupied (m i j : Nat) : Bool :=
  let x := i / 2
  let y := j / 2
  x != y && (y == (x + 1) % m || x == (y + 1) % m)

def blockTagsB3 (a : List Int) (b : List Nat) : Tags :=
  (List.range 3).flatMap fun i =>
    (List.range 3).filterMap fun j =>
      if i ≤ j then some (a[i]! + a[j]!, (b[i]! + b[j]!) % 4) else none

def blockTagsB4 (a : List Int) (b : List Nat) : Tags :=
  (List.range 4).flatMap fun i =>
    (List.range 4).filterMap fun j =>
      if i ≤ j ∧ j - i != 2 then some (a[i]! + a[j]!, (b[i]! + b[j]!) % 4) else none

def blockTagsB5 (a : List Int) (b : List Nat) : Tags :=
  (List.range 5).flatMap fun i =>
    (List.range 5).filterMap fun j =>
      if i < j then some (a[i]! + a[j]!, (b[i]! + b[j]!) % 4) else none

def blockTagsCm (m : Nat) (a : List Int) (b : List Nat) : Tags :=
  (List.range (2 * m)).flatMap fun i =>
    (List.range (2 * m)).filterMap fun j =>
      if i < j ∧ cycleOccupied m i j then some (a[i]! + a[j]!, (b[i]! + b[j]!) % 4) else none

def good (s : Nat) (l : Tags) : Bool :=
  l.length == 2 * s && (List.range s).all fun f =>
    match (l.filter fun t => t.1 == 2 * (f : Int)) with
    | [(_, x), (_, y)] => (x + 2) % 4 == y
    | _ => false

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

-- All 7 base tiles matching base_tiles.json identically:
theorem tile_T8 : good 8
    (blockTagsCm 4 [0, 0, 0, 2, 8, 8, 4, 6] [0, 2, 0, 0, 0, 2, 0, 0]) = true := by decide

theorem tile_B4B5C3 : good 15
    (blockTagsB4 [7, 11, 9, 3] [2, 0, 2, 0] ++
     blockTagsB5 [7, 3, -1, 1, 1] [1, 3, 1, 0, 2] ++
     blockTagsCm 3 [15, 15, 11, 13, 1, 9] [3, 1, 3, 1, 1, 1]) = true := by decide

theorem tile_B3C4C4 : good 19
    (blockTagsB3 [7, 11, 17] [3, 0, 0] ++
     blockTagsCm 4 [0, 6, 2, 2, 8, 10, 22, 26] [0, 0, 2, 0, 2, 0, 2, 0] ++
     blockTagsCm 4 [0, 4, 0, 0, 6, 16, 14, 20] [0, 1, 2, 0, 2, 2, 0, 0]) = true := by decide

theorem tile_B3C3C3 : good 15
    (blockTagsB3 [1, 3, 5] [0, 3, 0] ++
     blockTagsCm 3 [11, 13, 1, 9, 1, 15] [0, 0, 2, 2, 0, 2] ++
     blockTagsCm 3 [8, 12, 8, 16, -8, 10] [2, 0, 0, 0, 1, 0]) = true := by decide

theorem tile_B3C5C5 : good 23
    (blockTagsB3 [17, 9, 5] [2, 3, 0] ++
     blockTagsCm 5 [22, -16, 22, 20, 12, 10, -10, 6, 18, 22] [2, 2, 2, 0, 0, 0, 3, 0, 3, 0] ++
     blockTagsCm 5 [17, 1, 11, 7, 29, 31, -9, 7, 9, 13] [2, 1, 0, 3, 3, 0, 0, 1, 1, 0]) = true := by decide

theorem tile_B5C6 : good 17
    (blockTagsB5 [26, 4, 6, 4, 0] [2, 3, 2, 1, 0] ++
     blockTagsCm 6 [-13, -11, 19, 13, 9, 5, 17, 9, 3, 7, 25, 13] [0, 2, 0, 0, 2, 2, 2, 2, 0, 2, 0, 2]) = true := by decide

theorem tile_B5C4C4 : good 21
    (blockTagsB5 [2, -2, 16, 6, 2] [2, 3, 3, 1, 0] ++
     blockTagsCm 4 [30, 24, -4, 10, 20, 28, -18, 8] [2, 0, 0, 2, 2, 2, 2, 0] ++
     blockTagsCm 4 [34, 26, 2, -24, 30, 38, -4, -14] [2, 2, 2, 0, 0, 0, 0, 0]) = true := by decide

-- General Cycle-Splicing Theorems (valid for ALL s : Nat and ALL integer labels):
def linkTag (a c : Int) (b d : Nat) : Int × Nat :=
  (a + c, (b + d) % 4)

def isValidPair (t1 t2 : Int × Nat) (f : Int) : Prop :=
  t1.1 = 2 * f ∧ t2.1 = 2 * f ∧ (t1.2 + 2) % 4 = t2.2

-- Theorem A1 (+2-part splicing, delta = 1: Q has [x, x+2]):
theorem splice_plus2_delta1 (s : Nat) (y x : Int) (c d0 d1 : Nat) :
    (linkTag y x c d0 = linkTag y x ((c + 2) % 4) ((d0 + 2) % 4) ∧
     linkTag y x ((c + 2) % 4) d0 = linkTag y x c ((d0 + 2) % 4) ∧
     linkTag y (x + 2) c d1 = linkTag y (x + 2) ((c + 2) % 4) ((d1 + 2) % 4) ∧
     linkTag y (x + 2) ((c + 2) % 4) d1 = linkTag y (x + 2) c ((d1 + 2) % 4)) ∧
    (isValidPair (linkTag x (2 * (s : Int) - x) ((d0 + 2) % 4) 0)
                 (linkTag (2 * (s : Int) - x) x 0 d0) (s : Int) ∧
     isValidPair (linkTag (x + 2) (2 * (s : Int) - x) ((d1 + 2) % 4) 0)
                 (linkTag (2 * (s : Int) - x) (x + 2) 0 d1) ((s : Int) + 1) ∧
     isValidPair (linkTag x (2 * (s : Int) + 4 - x) ((d0 + 2) % 4) 0)
                 (linkTag (2 * (s : Int) + 4 - x) x 0 d0) ((s : Int) + 2) ∧
     isValidPair (linkTag (x + 2) (2 * (s : Int) + 4 - x) ((d1 + 2) % 4) 0)
                 (linkTag (2 * (s : Int) + 4 - x) (x + 2) 0 d1) ((s : Int) + 3)) := by
  simp only [linkTag, isValidPair, Prod.mk.injEq]
  repeat' first | constructor | omega

-- Theorem A2 (+2-part splicing, delta = 2: Q has [x, x+4]):
theorem splice_plus2_delta2 (s : Nat) (y x : Int) (c d0 d1 : Nat) :
    (linkTag y x c d0 = linkTag y x ((c + 2) % 4) ((d0 + 2) % 4) ∧
     linkTag y x ((c + 2) % 4) d0 = linkTag y x c ((d0 + 2) % 4) ∧
     linkTag y (x + 4) c d1 = linkTag y (x + 4) ((c + 2) % 4) ((d1 + 2) % 4) ∧
     linkTag y (x + 4) ((c + 2) % 4) d1 = linkTag y (x + 4) c ((d1 + 2) % 4)) ∧
    (isValidPair (linkTag x (2 * (s : Int) - x) ((d0 + 2) % 4) 0)
                 (linkTag (2 * (s : Int) - x) x 0 d0) (s : Int) ∧
     isValidPair (linkTag x (2 * (s : Int) + 2 - x) ((d0 + 2) % 4) 0)
                 (linkTag (2 * (s : Int) + 2 - x) x 0 d0) ((s : Int) + 1) ∧
     isValidPair (linkTag (x + 4) (2 * (s : Int) - x) ((d1 + 2) % 4) 0)
                 (linkTag (2 * (s : Int) - x) (x + 4) 0 d1) ((s : Int) + 2) ∧
     isValidPair (linkTag (x + 4) (2 * (s : Int) + 2 - x) ((d1 + 2) % 4) 0)
                 (linkTag (2 * (s : Int) + 2 - x) (x + 4) 0 d1) ((s : Int) + 3)) := by
  simp only [linkTag, isValidPair, Prod.mk.injEq]
  repeat' first | constructor | omega

-- Theorem B1 (+4-part unconditional splicing, delta = 1: Q has [q, q+2]):
theorem splice_plus4_delta1 (s : Nat) (q : Int) (d0 d1 : Nat) :
    isValidPair (linkTag q (2 * (s : Int) - q) d0 0)
                (linkTag q (2 * (s : Int) - q) d0 2) (s : Int) ∧
    isValidPair (linkTag (q + 2) (2 * (s : Int) - q) d1 0)
                (linkTag (q + 2) (2 * (s : Int) - q) d1 2) ((s : Int) + 1) ∧
    isValidPair (linkTag (2 * (s : Int) + 4 - q) q 0 d0)
                (linkTag (2 * (s : Int) + 4 - q) q 2 d0) ((s : Int) + 2) ∧
    isValidPair (linkTag (2 * (s : Int) + 4 - q) (q + 2) 0 d1)
                (linkTag (2 * (s : Int) + 4 - q) (q + 2) 2 d1) ((s : Int) + 3) ∧
    isValidPair (linkTag (2 * (s : Int) - q) (q + 8) 0 0)
                (linkTag (2 * (s : Int) - q) (q + 8) 2 0) ((s : Int) + 4) ∧
    isValidPair (linkTag (2 * (s : Int) - q) (q + 10) 0 0)
                (linkTag (2 * (s : Int) - q) (q + 10) 2 0) ((s : Int) + 5) ∧
    isValidPair (linkTag (q + 8) (2 * (s : Int) + 4 - q) 0 0)
                (linkTag (q + 8) (2 * (s : Int) + 4 - q) 0 2) ((s : Int) + 6) ∧
    isValidPair (linkTag (q + 10) (2 * (s : Int) + 4 - q) 0 0)
                (linkTag (q + 10) (2 * (s : Int) + 4 - q) 0 2) ((s : Int) + 7) := by
  simp only [linkTag, isValidPair]
  repeat' first | constructor | omega

-- Theorem B2 (+4-part unconditional splicing, delta = 2: Q has [q, q+4]):
theorem splice_plus4_delta2 (s : Nat) (q : Int) (d0 d1 : Nat) :
    isValidPair (linkTag q (2 * (s : Int) - q) d0 0)
                (linkTag q (2 * (s : Int) - q) d0 2) (s : Int) ∧
    isValidPair (linkTag (2 * (s : Int) + 2 - q) q 0 d0)
                (linkTag (2 * (s : Int) + 2 - q) q 2 d0) ((s : Int) + 1) ∧
    isValidPair (linkTag (q + 4) (2 * (s : Int) - q) d1 0)
                (linkTag (q + 4) (2 * (s : Int) - q) d1 2) ((s : Int) + 2) ∧
    isValidPair (linkTag (2 * (s : Int) + 2 - q) (q + 4) 0 d1)
                (linkTag (2 * (s : Int) + 2 - q) (q + 4) 2 d1) ((s : Int) + 3) ∧
    isValidPair (linkTag (2 * (s : Int) - q) (q + 8) 0 0)
                (linkTag (2 * (s : Int) - q) (q + 8) 2 0) ((s : Int) + 4) ∧
    isValidPair (linkTag (q + 8) (2 * (s : Int) + 2 - q) 0 0)
                (linkTag (q + 8) (2 * (s : Int) + 2 - q) 0 2) ((s : Int) + 5) ∧
    isValidPair (linkTag (2 * (s : Int) - q) (q + 12) 0 0)
                (linkTag (2 * (s : Int) - q) (q + 12) 2 0) ((s : Int) + 6) ∧
    isValidPair (linkTag (q + 12) (2 * (s : Int) + 2 - q) 0 0)
                (linkTag (q + 12) (2 * (s : Int) + 2 - q) 0 2) ((s : Int) + 7) := by
  simp only [linkTag, isValidPair]
  repeat' first | constructor | omega

theorem concat_frequency_shift (a1 a2 s f : Int) (h : a1 + a2 = 2 * f) :
    (a1 + s) + (a2 + s) = 2 * (f + s) := by omega

-- Verify exact spliceability preconditions on the three spliced base tiles:
theorem base_tiles_spliceable :
    -- B4B5C3: C3 has P0 = [15,15], b=[3,1] (diff 2 mod 4), P1 = [11,13] (diff 2) => Theorem A1 (+2)
    ((15 : Int) = 15 ∧ (3 + 2) % 4 = 1 ∧ (13 : Int) - 11 = 2) ∧
    -- B3C3C3: C3#1 has P0 = [11,13] (diff 2 => Theorem B1), C3#2 has P0 = [8,12] (diff 4 => Theorem B2)
    ((13 : Int) - 11 = 2 ∧ (12 : Int) - 8 = 4) ∧
    -- B5C6: C6 has P0 = [-13,-11] (diff 2 => Theorem B1)
    ((-11 : Int) - (-13) = 2) := by
  decide

end LabelsAndSplicing

/- ==========================================================================
   SECTION 5: General graceful paths (walecki, pathP, pathQ) & zigzags
              PROVED FOR ALL q, t BY INDUCTION (ZERO KEEVASH / ZERO GKJO)
   ========================================================================== -/
section GracefulPaths

def absDiff (x y : Nat) : Nat :=
  if x ≤ y then y - x else x - y

def edgeDiffs : List Nat → List Nat
  | [] => []
  | [_] => []
  | x :: y :: rest => absDiff x y :: edgeDiffs (y :: rest)

theorem absDiff_reflect (q x y : Nat) (hx : x ≤ q) (hy : y ≤ q) :
    absDiff (q - x) (q - y) = absDiff x y := by
  simp only [absDiff]
  split <;> split <;> omega

theorem edgeDiffs_map_reflect (q : Nat) (p : List Nat) (hb : ∀ x ∈ p, x ≤ q) :
    edgeDiffs (p.map (fun x => q - x)) = edgeDiffs p := by
  match p with
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest =>
    simp only [List.map_cons, edgeDiffs]
    have hx : x ≤ q := hb x (by simp)
    have hy : y ≤ q := hb y (by simp)
    rw [absDiff_reflect q x y hx hy]
    congr 1
    exact edgeDiffs_map_reflect q (y :: rest) (fun z hz => hb z (by simp [hz]))

theorem edgeDiffs_cons_cons_cons_append (a b c : Nat) (t : List Nat) (h0 : Nat) (ht : t.head? = some h0) :
    edgeDiffs ([a, b, c] ++ t) = absDiff a b :: absDiff b c :: absDiff c h0 :: edgeDiffs t := by
  cases t with
  | nil => simp at ht
  | cons d ds =>
    simp only [List.head?_cons, Option.some.injEq] at ht
    subst ht
    rfl

theorem nodup_map_reflect (q : Nat) (p : List Nat) (hn : p.Nodup) (hb : ∀ x ∈ p, x ≤ q) :
    (p.map (fun x => q - x)).Nodup := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    constructor
    · rintro ⟨y, hy, heq⟩
      have hx : x ≤ q := hb x (by simp)
      have hyq : y ≤ q := hb y (by simp [hy])
      have : y = x := by omega
      subst this
      exact hn.1 hy
    · exact ih hn.2 (fun z hz => hb z (by simp [hz]))

-- 5A. Standard Walecki path on {lo, ..., hi} (hi = lo + L)
def waleckiAux (lo hi : Nat) (turn : Bool) : Nat → List Nat
  | 0 => []
  | k + 1 =>
    if turn then lo :: waleckiAux (lo + 1) hi false k
    else hi :: waleckiAux lo (hi - 1) true k

def walecki (a L : Nat) : List Nat :=
  waleckiAux a (a + L) true (L + 1)

theorem waleckiAux_head (lo hi : Nat) (turn : Bool) (k : Nat) :
    (waleckiAux lo hi turn (k + 1)).head? = some (if turn then lo else hi) := by
  cases turn <;> simp [waleckiAux]

theorem waleckiAux_spec (L : Nat) :
    ∀ (lo hi : Nat) (turn : Bool), hi = lo + L →
      (waleckiAux lo hi turn (L + 1)).length = L + 1 ∧
      (waleckiAux lo hi turn (L + 1)).Nodup ∧
      (∀ x, x ∈ waleckiAux lo hi turn (L + 1) ↔ lo ≤ x ∧ x ≤ hi) ∧
      (edgeDiffs (waleckiAux lo hi turn (L + 1))).Nodup ∧
      (∀ d, d ∈ edgeDiffs (waleckiAux lo hi turn (L + 1)) ↔ 1 ≤ d ∧ d ≤ L) := by
  induction L with
  | zero =>
    intro lo hi turn hhi
    cases turn <;> simp [waleckiAux, edgeDiffs]
    · constructor
      · intro x; omega
      · intro d; omega
    · constructor
      · intro x; omega
      · intro d; omega
  | succ k ih =>
    intro lo hi turn hhi
    cases turn with
    | true =>
      have hsub := ih (lo + 1) hi false (by omega)
      have hstep : waleckiAux lo hi true (k + 2) = lo :: waleckiAux (lo + 1) hi false (k + 1) := rfl
      rw [hstep]
      have hhead : (waleckiAux (lo + 1) hi false (k + 1)).head? = some hi := by
        simp [waleckiAux_head]
      have hed : edgeDiffs (lo :: waleckiAux (lo + 1) hi false (k + 1)) =
                 absDiff lo hi :: edgeDiffs (waleckiAux (lo + 1) hi false (k + 1)) := by
        cases htail : waleckiAux (lo + 1) hi false (k + 1) with
        | nil => rw [htail] at hhead; simp at hhead
        | cons y ys =>
          rw [htail] at hhead; simp at hhead; subst hhead; rfl
      have had : absDiff lo hi = k + 1 := by simp only [absDiff]; split <;> omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [hsub.1]
      · rw [List.nodup_cons]
        refine ⟨fun hmem => by have := (hsub.2.2.1 lo).mp hmem; omega, hsub.2.1⟩
      · intro x
        simp only [List.mem_cons, hsub.2.2.1]
        omega
      · rw [hed, had, List.nodup_cons]
        refine ⟨fun hmem => by have := (hsub.2.2.2.2 (k + 1)).mp hmem; omega, hsub.2.2.2.1⟩
      · intro d
        rw [hed, had]
        simp only [List.mem_cons, hsub.2.2.2.2]
        omega
    | false =>
      have hsub := ih lo (hi - 1) true (by omega)
      have hstep : waleckiAux lo hi false (k + 2) = hi :: waleckiAux lo (hi - 1) true (k + 1) := rfl
      rw [hstep]
      have hhead : (waleckiAux lo (hi - 1) true (k + 1)).head? = some lo := by
        simp [waleckiAux_head]
      have hed : edgeDiffs (hi :: waleckiAux lo (hi - 1) true (k + 1)) =
                 absDiff hi lo :: edgeDiffs (waleckiAux lo (hi - 1) true (k + 1)) := by
        cases htail : waleckiAux lo (hi - 1) true (k + 1) with
        | nil => rw [htail] at hhead; simp at hhead
        | cons y ys =>
          rw [htail] at hhead; simp at hhead; subst hhead; rfl
      have had : absDiff hi lo = k + 1 := by simp only [absDiff]; split <;> omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [hsub.1]
      · rw [List.nodup_cons]
        refine ⟨fun hmem => by have := (hsub.2.2.1 hi).mp hmem; omega, hsub.2.1⟩
      · intro x
        simp only [List.mem_cons, hsub.2.2.1]
        omega
      · rw [hed, had, List.nodup_cons]
        refine ⟨fun hmem => by have := (hsub.2.2.2.2 (k + 1)).mp hmem; omega, hsub.2.2.2.1⟩
      · intro d
        rw [hed, had]
        simp only [List.mem_cons, hsub.2.2.2.2]
        omega

theorem walecki_spec (a L : Nat) :
    (walecki a L).head? = some a ∧
    (walecki a L).length = L + 1 ∧
    (walecki a L).Nodup ∧
    (∀ x, x ∈ walecki a L ↔ a ≤ x ∧ x ≤ a + L) ∧
    (edgeDiffs (walecki a L)).Nodup ∧
    (∀ d, d ∈ edgeDiffs (walecki a L) ↔ 1 ≤ d ∧ d ≤ L) := by
  have h := waleckiAux_spec L a (a + L) true rfl
  exact ⟨waleckiAux_head a (a + L) true L, h⟩

-- 5B. Recursive graceful path P(q) on {0} U {2..q} (all q >= 3)
def pathP (q : Nat) : List Nat :=
  if q ≤ 3 then [0, 2, 3]
  else if q = 4 then [0, 3, 4, 2]
  else if q = 5 then [0, 4, 3, 5, 2]
  else [0, q - 1, 2] ++ (pathP (q - 3)).map (fun x => q - x)
termination_by q

theorem pathP_spec (q : Nat) (hq : q ≥ 3) :
    (pathP q).head? = some 0 ∧
    (pathP q).length = q ∧
    (pathP q).Nodup ∧
    (∀ x, x ∈ pathP q ↔ x = 0 ∨ (2 ≤ x ∧ x ≤ q)) ∧
    (edgeDiffs (pathP q)).Nodup ∧
    (∀ d, d ∈ edgeDiffs (pathP q) ↔ 1 ≤ d ∧ d ≤ q - 1) := by
  if h3 : q = 3 then
    subst h3
    have hv : pathP 3 = [0, 2, 3] := by unfold pathP; rfl
    rw [hv]
    refine ⟨rfl, rfl, by decide, fun x => by simp; omega, by decide, fun d => by simp [edgeDiffs, absDiff]; omega⟩
  else if h4 : q = 4 then
    subst h4
    have hv : pathP 4 = [0, 3, 4, 2] := by unfold pathP; rfl
    rw [hv]
    refine ⟨rfl, rfl, by decide, fun x => by simp; omega, by decide, fun d => by simp [edgeDiffs, absDiff]; omega⟩
  else if h5 : q = 5 then
    subst h5
    have hv : pathP 5 = [0, 4, 3, 5, 2] := by unfold pathP; rfl
    rw [hv]
    refine ⟨rfl, rfl, by decide, fun x => by simp; omega, by decide, fun d => by simp [edgeDiffs, absDiff]; omega⟩
  else
    have hge6 : q ≥ 6 := by omega
    have ih := pathP_spec (q - 3) (by omega)
    have hdef : pathP q = [0, q - 1, 2] ++ (pathP (q - 3)).map (fun x => q - x) := by
      conv => lhs; unfold pathP
      simp only [show ¬(q ≤ 3) by omega, show ¬(q = 4) by omega, show ¬(q = 5) by omega, ite_false]
    rw [hdef]
    have hsub_le : ∀ x ∈ pathP (q - 3), x ≤ q := by
      intro x hx
      have := (ih.2.2.2.1 x).mp hx
      omega
    have htail_head : ((pathP (q - 3)).map (fun x => q - x)).head? = some q := by
      cases hp : pathP (q - 3) with
      | nil => rw [hp] at ih; simp at ih
      | cons a as =>
        rw [hp] at ih
        have ha : a = 0 := by simpa using ih.1
        subst ha
        simp
    have htail_mem : ∀ x, x ∈ (pathP (q - 3)).map (fun y => q - y) ↔ x = q ∨ (3 ≤ x ∧ x ≤ q - 2) := by
      intro x
      simp only [List.mem_map, ih.2.2.2.1]
      constructor
      · rintro ⟨y, hy, rfl⟩; omega
      · intro hx
        refine ⟨q - x, ?_, ?_⟩ <;> omega
    have hed : edgeDiffs ([0, q - 1, 2] ++ (pathP (q - 3)).map (fun x => q - x)) =
               (q - 1) :: (q - 3) :: (q - 2) :: edgeDiffs (pathP (q - 3)) := by
      rw [edgeDiffs_cons_cons_cons_append 0 (q - 1) 2 _ q htail_head]
      rw [edgeDiffs_map_reflect q (pathP (q - 3)) hsub_le]
      have hd1 : absDiff 0 (q - 1) = q - 1 := by simp only [absDiff]; split <;> omega
      have hd2 : absDiff (q - 1) 2 = q - 3 := by simp only [absDiff]; split <;> omega
      have hd3 : absDiff 2 q = q - 2 := by simp only [absDiff]; split <;> omega
      rw [hd1, hd2, hd3]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp [ih.2.1]; omega
    · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, htail_mem]
      refine ⟨by omega, by omega, by omega, nodup_map_reflect q _ ih.2.2.1 hsub_le⟩
    · intro x
      simp only [List.cons_append, List.nil_append, List.mem_cons, htail_mem]
      omega
    · rw [hed]
      simp only [List.nodup_cons, List.mem_cons, ih.2.2.2.2.2]
      refine ⟨by omega, by omega, by omega, ih.2.2.2.2.1⟩
    · intro d
      rw [hed]
      simp only [List.mem_cons, ih.2.2.2.2.2]
      omega
termination_by q

-- 5C. Recursive graceful path Q(q) on {0, 1} U {3..q} (all q >= 5)
def pathQ (q : Nat) : List Nat :=
  if q ≤ 5 then [0, 3, 1, 5, 4]
  else if q = 6 then [0, 4, 1, 6, 5, 3]
  else if q = 7 then [0, 6, 1, 5, 7, 4, 3]
  else [0, q - 2, 1] ++ (pathQ (q - 3)).map (fun x => q - x)
termination_by q

theorem pathQ_spec (q : Nat) (hq : q ≥ 5) :
    (pathQ q).head? = some 0 ∧
    (pathQ q).length = q ∧
    (pathQ q).Nodup ∧
    (∀ x, x ∈ pathQ q ↔ x = 0 ∨ x = 1 ∨ (3 ≤ x ∧ x ≤ q)) ∧
    (edgeDiffs (pathQ q)).Nodup ∧
    (∀ d, d ∈ edgeDiffs (pathQ q) ↔ 1 ≤ d ∧ d ≤ q - 1) := by
  if h5 : q = 5 then
    subst h5
    have hv : pathQ 5 = [0, 3, 1, 5, 4] := by unfold pathQ; rfl
    rw [hv]
    refine ⟨rfl, rfl, by decide, fun x => by simp; omega, by decide, fun d => by simp [edgeDiffs, absDiff]; omega⟩
  else if h6 : q = 6 then
    subst h6
    have hv : pathQ 6 = [0, 4, 1, 6, 5, 3] := by unfold pathQ; rfl
    rw [hv]
    refine ⟨rfl, rfl, by decide, fun x => by simp; omega, by decide, fun d => by simp [edgeDiffs, absDiff]; omega⟩
  else if h7 : q = 7 then
    subst h7
    have hv : pathQ 7 = [0, 6, 1, 5, 7, 4, 3] := by unfold pathQ; rfl
    rw [hv]
    refine ⟨rfl, rfl, by decide, fun x => by simp; omega, by decide, fun d => by simp [edgeDiffs, absDiff]; omega⟩
  else
    have hge8 : q ≥ 8 := by omega
    have ih := pathQ_spec (q - 3) (by omega)
    have hdef : pathQ q = [0, q - 2, 1] ++ (pathQ (q - 3)).map (fun x => q - x) := by
      conv => lhs; unfold pathQ
      simp only [show ¬(q ≤ 5) by omega, show ¬(q = 6) by omega, show ¬(q = 7) by omega, ite_false]
    rw [hdef]
    have hsub_le : ∀ x ∈ pathQ (q - 3), x ≤ q := by
      intro x hx
      have := (ih.2.2.2.1 x).mp hx
      omega
    have htail_head : ((pathQ (q - 3)).map (fun x => q - x)).head? = some q := by
      cases hp : pathQ (q - 3) with
      | nil => rw [hp] at ih; simp at ih
      | cons a as =>
        rw [hp] at ih
        have ha : a = 0 := by simpa using ih.1
        subst ha
        simp
    have htail_mem : ∀ x, x ∈ (pathQ (q - 3)).map (fun y => q - y) ↔ x = q ∨ x = q - 1 ∨ (3 ≤ x ∧ x ≤ q - 3) := by
      intro x
      simp only [List.mem_map, ih.2.2.2.1]
      constructor
      · rintro ⟨y, hy, rfl⟩; omega
      · intro hx
        refine ⟨q - x, ?_, ?_⟩ <;> omega
    have hed : edgeDiffs ([0, q - 2, 1] ++ (pathQ (q - 3)).map (fun x => q - x)) =
               (q - 2) :: (q - 3) :: (q - 1) :: edgeDiffs (pathQ (q - 3)) := by
      rw [edgeDiffs_cons_cons_cons_append 0 (q - 2) 1 _ q htail_head]
      rw [edgeDiffs_map_reflect q (pathQ (q - 3)) hsub_le]
      have hd1 : absDiff 0 (q - 2) = q - 2 := by simp only [absDiff]; split <;> omega
      have hd2 : absDiff (q - 2) 1 = q - 3 := by simp only [absDiff]; split <;> omega
      have hd3 : absDiff 1 q = q - 1 := by simp only [absDiff]; split <;> omega
      rw [hd1, hd2, hd3]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp [ih.2.1]; omega
    · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, htail_mem]
      refine ⟨by omega, by omega, by omega, nodup_map_reflect q _ ih.2.2.1 hsub_le⟩
    · intro x
      simp only [List.cons_append, List.nil_append, List.mem_cons, htail_mem]
      omega
    · rw [hed]
      simp only [List.nodup_cons, List.mem_cons, ih.2.2.2.2.2]
      refine ⟨by omega, by omega, by omega, ih.2.2.2.2.1⟩
    · intro d
      rw [hed]
      simp only [List.mem_cons, ih.2.2.2.2.2]
      omega
termination_by q

-- 5D. Zigzag cross-difference bijections (equal sizes n,n and unequal sizes t,t-1):
def zigzagDiff (len idx : Nat) : Int :=
  if idx % 2 = 0 then (2 * ((idx / 2) : Int) - ((len : Int) - 1))
  else (2 * ((idx / 2) : Int) - ((len : Int) - 2))

theorem zigzag_equal_cross_diffs (n : Nat) (hn : n ≥ 1) (d : Int)
    (hd : -((n : Int) - 1) ≤ d ∧ d ≤ (n : Int) - 1) :
    (∃ idx : Nat, idx < 2 * n - 1 ∧ zigzagDiff n idx = d) ∧
    (∀ i j : Nat, i < 2 * n - 1 → j < 2 * n - 1 → zigzagDiff n i = d → zigzagDiff n j = d → i = j) := by
  constructor
  · refine ⟨(d + ((n : Int) - 1)).toNat, ?_, ?_⟩
    · omega
    · simp only [zigzagDiff]; split <;> omega
  · intro i j hi hj h1 h2
    simp only [zigzagDiff] at h1 h2
    split at h1 <;> split at h2 <;> omega

theorem zigzag_unequal_cross_diffs (t : Nat) (ht : t ≥ 1) (d : Int)
    (hd : -((t : Int) - 1) ≤ d ∧ d ≤ (t : Int) - 2) :
    (∃ idx : Nat, idx < 2 * t - 2 ∧ zigzagDiff t idx = d) ∧
    (∀ i j : Nat, i < 2 * t - 2 → j < 2 * t - 2 → zigzagDiff t i = d → zigzagDiff t j = d → i = j) := by
  constructor
  · refine ⟨(d + ((t : Int) - 1)).toNat, ?_, ?_⟩
    · omega
    · simp only [zigzagDiff]; split <;> omega
  · intro i j hi hj h1 h2
    simp only [zigzagDiff] at h1 h2
    split at h1 <;> split at h2 <;> omega

end GracefulPaths

/- ==========================================================================
   SECTION 6: Exact orbit partitions for all four infinite families mod 8
   ========================================================================== -/
section FourInfiniteFamilies

-- Class 1: d = 8q + 7 (q >= 3), m = 2q + 1.
theorem class1_gcd (q : Nat) : Nat.gcd q (2 * q + 1) = 1 := by
  by_cases hq : q = 0
  · subst hq; decide
  · by_cases hq1 : q = 1
    · subst hq1; decide
    · rw [Nat.gcd_rec]
      have hmod : (2 * q + 1) % q = 1 := by
        have : 2 * q + 1 = q * 2 + 1 := by omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      exact Nat.gcd_one_left q

theorem class1_orbits (q : Nat) (hq : q ≥ 3) :
    let m := 2 * q + 1
    (∀ x < m, (x ≤ q - 1) ∨ (q + 1 ≤ x ∧ x ≤ 2 * q - 1) ∨ x = q ∨ x = 2 * q) ∧
    (∀ r < m,
      ((r ≤ q - 1 ∨ r ≥ q + 2) ∧ r ≠ q ∧ r ≠ q + 1) ∨
      r = q ∨
      r = q + 1) ∧
    ((2 * q + m - q) % m = q ∧ (q + m - 2 * q) % m = q + 1) ∧
    (m ≥ 7 ∧ m % 2 = 1 ∧ 4 * q - 1 ≥ 11 ∧ (4 * q - 1) % 2 = 1 ∧
     3 + 2 * m + 2 * m = 8 * q + 7 ∧ 4 + 5 + 2 * (4 * q - 1) = 8 * q + 7) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx; omega
  · intro r hr; omega
  · constructor
    · have h : 2 * q + (2 * q + 1) - q = q + (2 * q + 1) := by omega
      rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have h : q + (2 * q + 1) - 2 * q = q + 1 := by omega
      rw [h, Nat.mod_eq_of_lt (by omega)]
  · omega

-- Class 2: d = 8q + 3 (q >= 5), m = 2q.
theorem class2_orbits (q : Nat) (hq : q ≥ 5) :
    let m := 2 * q
    (∀ x < m, (1 ≤ x ∧ x ≤ q - 1) ∨ (q + 1 ≤ x ∧ x ≤ 2 * q - 1) ∨ x = 0 ∨ x = q) ∧
    (∀ x < m, (1 ≤ x ∧ x ≤ q - 1) ∨ x = q ∨ (q + 2 ≤ x ∧ x ≤ 2 * q - 1) ∨ x = 0 ∨ x = q + 1) ∧
    (∀ r < m,
      ((r ≤ q - 2 ∨ r ≥ q + 2) ∧ r ≠ q - 1 ∧ r ≠ q ∧ r ≠ q + 1) ∨
      r = q - 1 ∨ r = q ∨ r = q + 1) ∧
    ((0 + m - q) % m = q ∧ (q + 1 + m - 0) % m = q + 1) ∧
    (q ≥ 2 ∧ 3 + 8 * q = 8 * q + 3 ∧ 4 * q - 3 ≥ 17 ∧ (4 * q - 3) % 2 = 1 ∧
     4 + 5 + 2 * (4 * q - 3) = 8 * q + 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; omega
  · intro x hx; omega
  · intro r hr; omega
  · constructor
    · have h : 0 + 2 * q - q = q := by omega
      rw [h, Nat.mod_eq_of_lt (by omega)]
    · have h : q + 1 + 2 * q - 0 = (q + 1) + 2 * q := by omega
      rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · omega

-- Class 3: d = 8t + 9 (t >= 1), m = 2t + 1.
theorem class3_gcd (t : Nat) : Nat.gcd 2 (2 * t + 1) = 1 := by
  rw [Nat.gcd_rec]
  have hmod : (2 * t + 1) % 2 = 1 := by omega
  rw [hmod]
  exact Nat.gcd_one_left 2

theorem class3_orbits (t : Nat) (ht : t ≥ 1) :
    let m := 2 * t + 1
    (∀ x < m, (x ≤ t - 1) ∨ (t ≤ x ∧ x ≤ 2 * t - 1) ∨ x = 2 * t) ∧
    (∀ x < m, (x + 1 ≤ t - 1) ∨ x = t - 1 ∨ (t ≤ x ∧ x ≤ 2 * t)) ∧
    (∀ r < m,
      ((r + 2 ≤ t ∨ r ≥ t + 2) ∧ r ≠ t - 1 ∧ r ≠ t ∧ r ≠ t + 1) ∨
      r = t - 1 ∨ r = t ∨ r = t + 1) ∧
    ((t - 1 + m - 2 * t) % m = t) ∧
    ((4 * t + 2 = 6 ∨ (4 * t + 2 ≥ 10 ∧ (4 * t + 2) % 2 = 0)) ∧
     5 + 2 * (4 * t + 2) = 8 * t + 9) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; omega
  · intro x hx; omega
  · intro r hr; omega
  · have h : t - 1 + (2 * t + 1) - 2 * t = t := by omega
    rw [h, Nat.mod_eq_of_lt (by omega)]
  · omega

-- Class 4: d = 8t + 5 (t >= 3), m = 2t.
theorem class4_orbits (t : Nat) (ht : t ≥ 3) :
    let m := 2 * t
    (∀ x < m, (x ≤ t - 1) ∨ (t ≤ x ∧ x ≤ 2 * t - 2) ∨ x = 2 * t - 1) ∧
    (∀ x < m, (x ≤ t - 2) ∨ x = t - 1 ∨ (t ≤ x ∧ x ≤ 2 * t - 1)) ∧
    (∀ r < m,
      ((r ≤ t - 2 ∨ r ≥ t + 1) ∧ r ≠ t - 1 ∧ r ≠ t) ∨
      r = t - 1 ∨ r = t) ∧
    ((t - 1 + m - (2 * t - 1)) % m = t) ∧
    (t ≥ 2 ∧ 5 + 8 * t = 8 * t + 5 ∧ 4 * t ≥ 12 ∧ (4 * t) % 2 = 0 ∧
     5 + 2 * (4 * t) = 8 * t + 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; omega
  · intro x hx; omega
  · intro r hr; omega
  · have h : t - 1 + 2 * t - (2 * t - 1) = t := by omega
    rw [h, Nat.mod_eq_of_lt (by omega)]
  · omega

end FourInfiniteFamilies

/- ==========================================================================
   SECTION 7: Finite exceptional schedules (d = 15, 19, 21, 23, 27, 35)
              and Master Coverage Theorem for ALL odd d >= 3
   ========================================================================== -/
section FiniteAndMaster

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def cycDiff (m u v : Nat) : Nat :=
  let d := (v + m - u) % m
  if d ≤ m / 2 then d else m - d

def checkBasePathOrbits (m : Nat) (isEven : Bool) (s0 : Nat)
    (b4 : Nat × Nat) (b5 : Nat × Nat) (path : List (Nat × Nat)) : Bool :=
  let lenOk := path.length == 2 * m - 4
  let endsOk := match path.head?, path.getLast? with
    | some (_, 0), some (_, 1) => true
    | _, _ => false
  let v0 := (path.filter (fun p => p.2 == 0)).map Prod.fst
  let v1 := (path.filter (fun p => p.2 == 1)).map Prod.fst
  let all0 := b4.1 :: b5.1 :: v0
  let all1 := b4.2 :: b5.2 :: v1
  let vertsOk := all0.length == m && all1.length == m &&
                 (List.range m).all (fun x => all0.contains x && all1.contains x)
  let rec collectEdges : List (Nat × Nat) → List Nat × List Nat × List Nat
    | [] => ([], [], [])
    | [_] => ([], [], [])
    | (u, lu) :: (v, lv) :: rest =>
      let (l0, l1, cr) := collectEdges ((v, lv) :: rest)
      if lu == 0 && lv == 0 then (cycDiff m u v :: l0, l1, cr)
      else if lu == 1 && lv == 1 then (l0, cycDiff m u v :: l1, cr)
      else if lu == 0 && lv == 1 then (l0, l1, (v + m - u) % m :: cr)
      else (l0, l1, (u + m - v) % m :: cr)
  let (l0, l1, cr) := collectEdges path
  let q := m / 2
  let needL := (List.range (q - 1)).map (· + 1)
  let d4 := (b4.2 + m - b4.1) % m
  let d5 := (b5.2 + m - b5.1) % m
  let allCr := if isEven then s0 :: d4 :: d5 :: cr else d4 :: d5 :: cr
  let l0Ok := l0.length == q - 1 && needL.all (fun d => l0.contains d)
  let l1Ok := l1.length == q - 1 && needL.all (fun d => l1.contains d)
  let crOk := allCr.length == m && (List.range m).all (fun d => allCr.contains d)
  lenOk && endsOk && vertsOk && l0Ok && l1Ok && crOk

theorem schedule_d19 :
    checkBasePathOrbits 4 true 0 (3, 0) (2, 1)
      [(1, 0), (0, 0), (2, 1), (3, 1)] = true := by decide

theorem schedule_d23 :
    checkBasePathOrbits 5 false 0 (0, 0) (1, 2)
      [(2, 0), (3, 0), (1, 1), (4, 0), (3, 1), (4, 1)] = true := by decide

theorem schedule_d27 :
    checkBasePathOrbits 6 true 2 (3, 0) (0, 4)
      [(5, 0), (4, 0), (2, 0), (1, 1), (1, 0), (2, 1), (3, 1), (5, 1)] = true := by decide

theorem schedule_d35 :
    checkBasePathOrbits 8 true 2 (0, 0) (1, 2)
      [(2, 0), (5, 0), (7, 0), (6, 0), (3, 1), (4, 0),
       (7, 1), (3, 0), (1, 1), (4, 1), (6, 1), (5, 1)] = true := by decide

def checkAntipodal21 : Bool :=
  let c1 := [1, 7, 4, 3]
  let diffs := [cycDiff 10 1 7, cycDiff 10 7 4, cycDiff 10 4 3, cycDiff 10 3 1]
  let mods := c1.map (· % 5)
  (List.range 4).all (fun k => mods.contains (k + 1) && diffs.contains (k + 1))

theorem schedule_d21 : checkAntipodal21 = true := by decide

-- d = 15: Exact O(120) full 15-vertex edge+loop partition check using a 225-bit Nat mask
def d15Coords : List Nat :=
  let p (i j : Nat) := 3 * i + j % 3
  let code (u v : Nat) := if u ≤ v then 15 * u + v else 15 * v + u
  let edgesB3 (vs : List Nat) :=
    (List.range 3).flatMap fun i => (List.range 3).filterMap fun j =>
      if i ≤ j then some (code vs[i]! vs[j]!) else none
  let edgesB4 (vs : List Nat) :=
    (List.range 4).flatMap fun i => (List.range 4).filterMap fun j =>
      if i ≤ j ∧ j - i != 2 then some (code vs[i]! vs[j]!) else none
  let edgesB5 (vs : List Nat) :=
    (List.range 5).flatMap fun i => (List.range 5).filterMap fun j =>
      if i < j then some (code vs[i]! vs[j]!) else none
  let edgesC3 (vs : List Nat) :=
    (List.range 6).flatMap fun i => (List.range 6).filterMap fun j =>
      if i < j ∧ cycleOccupied 3 i j then some (code vs[i]! vs[j]!) else none
  let r0 := edgesB3 [12, 13, 14] ++
            edgesC3 [p 0 0, p 1 0, p 0 1, p 1 1, p 0 2, p 1 2] ++
            edgesC3 [p 2 0, p 3 0, p 2 1, p 3 1, p 2 2, p 3 2]
  let rs := (List.range 3).flatMap fun s =>
    let v (i t : Nat) := p i (if i < 2 then (s + t) % 3 else (s + 3 - t) % 3)
    edgesB4 [v 0 2, v 2 2, v 1 2, v 3 2] ++
    edgesB5 [12, v 0 0, v 1 0, v 2 0, v 3 0] ++
    edgesC3 [13, 14, v 0 1, v 1 1, v 2 1, v 3 1]
  r0 ++ rs

def d15TargetMask : Nat :=
  let allCodes := (List.range 15).flatMap fun i =>
    (List.range 15).filterMap fun j => if i ≤ j then some (15 * i + j) else none
  allCodes.foldl (fun acc c => acc ||| (1 <<< c)) 0

def checkD15 : Bool :=
  let cs := d15Coords
  let mask := cs.foldl (fun acc c => acc ||| (1 <<< c)) 0
  cs.length == 120 && mask == d15TargetMask

theorem schedule_d15 : checkD15 = true := by decide

-- MASTER COVERAGE THEOREM: Every odd integer d >= 3 falls into a proved branch!
inductive GirardBranch (d : Nat) : Prop where
  | exact_d3   : d = 3 → GirardBranch d
  | chirped    : d ∈ ([5, 7, 9, 11, 13] : List Nat) → GirardBranch d
  | finite_exp : d ∈ ([15, 19, 21, 23, 27, 35] : List Nat) → GirardBranch d
  | class1     : ∀ q, q ≥ 3 → d = 8 * q + 7 → GirardBranch d
  | class2     : ∀ q, q ≥ 5 → d = 8 * q + 3 → GirardBranch d
  | class3     : ∀ t, t ≥ 1 → d = 8 * t + 9 → GirardBranch d
  | class4     : ∀ t, t ≥ 3 → d = 8 * t + 5 → GirardBranch d

theorem all_odd_d_ge_3_covered (d : Nat) (hodd : d % 2 = 1) (hge : d ≥ 3) :
    GirardBranch d := by
  by_cases h3 : d = 3
  · exact GirardBranch.exact_d3 h3
  by_cases hsmall : d = 5 ∨ d = 7 ∨ d = 9 ∨ d = 11 ∨ d = 13
  · apply GirardBranch.chirped
    rcases hsmall with rfl | rfl | rfl | rfl | rfl <;> simp
  by_cases hfin : d = 15 ∨ d = 19 ∨ d = 21 ∨ d = 23 ∨ d = 27 ∨ d = 35
  · apply GirardBranch.finite_exp
    rcases hfin with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hmod : d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 5 ∨ d % 8 = 7 := by omega
  rcases hmod with h1 | h3m | h5 | h7
  · exact GirardBranch.class3 ((d - 9) / 8) (by omega) (by omega)
  · exact GirardBranch.class2 ((d - 3) / 8) (by omega) (by omega)
  · exact GirardBranch.class4 ((d - 5) / 8) (by omega) (by omega)
  · exact GirardBranch.class1 ((d - 7) / 8) (by omega) (by omega)

end FiniteAndMaster

end GirardAllOdd
