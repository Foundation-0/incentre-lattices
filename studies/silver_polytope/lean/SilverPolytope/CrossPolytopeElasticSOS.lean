-- SPDX-License-Identifier: Apache-2.0
-- Symbolic All-`n` Cross-Polytope Rigidity Blocks, Maxwell / Poisson Bookkeeping,
-- Character Orthogonality, and Sum-of-Squares Elastic Energy Relaxation
-- (`0` Mathlib, `0` Classical.choice, `0` sorryAx, `0` grind).

import SilverPolytope.FieldQ

namespace SilverPolytope

-- ==========================================================================
-- Part 1: Symbolic All-`n` Maxwell, Bar, and `nu_100` Denominator Identities
-- ==========================================================================

def zeroModes (n : Nat) : Nat := n * (n - 1) / 2
def selfStresses (n : Nat) : Nat := n * (n - 3) / 2
def bars (n : Nat) : Nat := 2 * n * (n - 1) + n

theorem even_mul_pred (n : Nat) : (n * (n - 1)) % 2 = 0 := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [Nat.add_sub_cancel]
    have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
      have hmul : (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) := by
        rw [Nat.mul_comm (2 * m + 1) (2 * m), Nat.mul_assoc, Nat.mul_comm m (2 * m + 1)]
      rw [hmul]
      omega
    · obtain ⟨m, hm⟩ : ∃ m, k + 1 = 2 * m := ⟨(k + 1) / 2, by omega⟩
      rw [hm, Nat.mul_assoc]
      omega

theorem even_mul_sub_three (n : Nat) (hn : 3 ≤ n) : (n * (n - 3)) % 2 = 0 := by
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [Nat.mul_assoc]
    omega
  · obtain ⟨m, hm⟩ : ∃ m, n - 3 = 2 * m := ⟨(n - 3) / 2, by omega⟩
    rw [hm, Nat.mul_left_comm n 2 m]
    omega

theorem maxwell_count_scaled_all_n (n : Nat) (hn : 3 ≤ n) :
    n * (n - 1) - n * (n - 3) = 2 * n := by
  have hsplit : n - 1 = (n - 3) + 2 := by omega
  rw [hsplit, Nat.mul_add, Nat.mul_two]
  omega

theorem maxwell_count_all_n (n : Nat) (hn : 3 ≤ n) :
    zeroModes n - selfStresses n = n := by
  unfold zeroModes selfStresses
  have he1 : (n * (n - 1)) % 2 = 0 := even_mul_pred n
  have he2 : (n * (n - 3)) % 2 = 0 := even_mul_sub_three n hn
  have hdiff : n * (n - 1) - n * (n - 3) = 2 * n := maxwell_count_scaled_all_n n hn
  omega

theorem nu_denominator_all_n (n : Nat) (hn : 2 ≤ n) :
    (n - 1) ^ 2 + (n - 2) = n ^ 2 - n - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h1 : k + 2 - 1 = k + 1 := by omega
  have h2 : k + 2 - 2 = k := by omega
  rw [h1, h2]
  have hs1 : (k + 1) ^ 2 = k * k + 2 * k + 1 := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have hs2 : (k + 2) ^ 2 = k * k + 4 * k + 4 := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  rw [hs1, hs2]
  omega

theorem bar_count_all_n (n : Nat) (hn : 1 ≤ n) :
    bars n = 2 * n ^ 2 - n := by
  unfold bars
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 : k + 1 - 1 = k := by omega
  rw [h1]
  have lhs_eq : 2 * (k + 1) * k + (k + 1) = 2 * (k * k) + 3 * k + 1 := by
    rw [Nat.mul_assoc 2 (k + 1) k, Nat.add_mul k 1 k, Nat.one_mul, Nat.mul_add 2 (k * k) k]
    omega
  have hs : (k + 1) ^ 2 = k * k + 2 * k + 1 := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have rhs_eq : 2 * (k + 1) ^ 2 - (k + 1) = 2 * (k * k) + 3 * k + 1 := by
    rw [hs, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 2 2 k]
    omega
  rw [lhs_eq, rhs_eq]

-- ==========================================================================
-- Part 2: Constructive `Int` Finite Sums (`finSumZ`) & Nonnegative Squares
-- ==========================================================================

def finSumZ : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSumZ n (fun i => f i.castSucc) + f (Fin.last n)

theorem finSumZ_zero (n : Nat) : finSumZ n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change finSumZ k (fun _ => 0) + 0 = 0
    rw [ih]
    rfl

theorem finSumZ_const (n : Nat) (c : Int) : finSumZ n (fun _ => c) = Int.ofNat n * c := by
  induction n with
  | zero =>
    change (0 : Int) = 0 * c
    rw [Int.zero_mul]
  | succ k ih =>
    change finSumZ k (fun _ => c) + c = Int.ofNat (k + 1) * c
    rw [ih]
    have hstep : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
    rw [hstep, Int.add_mul, Int.one_mul]

theorem finSumZ_add (n : Nat) (f g : Fin n → Int) :
    finSumZ n (fun i => f i + g i) = finSumZ n f + finSumZ n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change finSumZ k (fun i => f i.castSucc + g i.castSucc) + (f (Fin.last k) + g (Fin.last k)) =
      (finSumZ k (fun i => f i.castSucc) + f (Fin.last k)) +
      (finSumZ k (fun i => g i.castSucc) + g (Fin.last k))
    rw [ih]
    omega

theorem finSumZ_sub (n : Nat) (f g : Fin n → Int) :
    finSumZ n (fun i => f i - g i) = finSumZ n f - finSumZ n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change finSumZ k (fun i => f i.castSucc - g i.castSucc) + (f (Fin.last k) - g (Fin.last k)) =
      (finSumZ k (fun i => f i.castSucc) + f (Fin.last k)) -
      (finSumZ k (fun i => g i.castSucc) + g (Fin.last k))
    rw [ih]
    omega

theorem finSumZ_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    finSumZ n (fun i => c * f i) = c * finSumZ n f := by
  induction n with
  | zero =>
    change (0 : Int) = c * 0
    rw [Int.mul_zero]
  | succ k ih =>
    change finSumZ k (fun i => c * f i.castSucc) + c * f (Fin.last k) =
      c * (finSumZ k (fun i => f i.castSucc) + f (Fin.last k))
    rw [ih, Int.mul_add]

theorem finSumZ_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    finSumZ n (fun i => f i * c) = finSumZ n f * c := by
  induction n with
  | zero =>
    change (0 : Int) = 0 * c
    rw [Int.zero_mul]
  | succ k ih =>
    change finSumZ k (fun i => f i.castSucc * c) + f (Fin.last k) * c =
      (finSumZ k (fun i => f i.castSucc) + f (Fin.last k)) * c
    rw [ih, Int.add_mul]

theorem finSumZ_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSumZ n f = finSumZ n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change finSumZ k (fun i => f i.castSucc) + f (Fin.last k) =
      finSumZ k (fun i => g i.castSucc) + g (Fin.last k)
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSumZ_nonneg {n : Nat} (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSumZ n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    change 0 ≤ finSumZ k (fun i => f i.castSucc) + f (Fin.last k)
    have h1 := ih (fun i => f i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last k)
    omega

theorem finSumZ_eq_zero_iff_of_nonneg {n : Nat} (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) :
    finSumZ n f = 0 ↔ ∀ i, f i = 0 := by
  induction n with
  | zero =>
    exact ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | succ k ih =>
    change finSumZ k (fun i => f i.castSucc) + f (Fin.last k) = 0 ↔ ∀ i, f i = 0
    have h1 : 0 ≤ finSumZ k (fun i => f i.castSucc) :=
      finSumZ_nonneg (fun i => f i.castSucc) (fun i => h i.castSucc)
    have h2 : 0 ≤ f (Fin.last k) := h (Fin.last k)
    constructor
    · intro hsum i
      have h_part : finSumZ k (fun j => f j.castSucc) = 0 := by omega
      have h_last : f (Fin.last k) = 0 := by omega
      have hall := (ih (fun j => f j.castSucc) (fun j => h j.castSucc)).mp h_part
      if hlt : i.val < k then
        have heq : (⟨i.val, hlt⟩ : Fin k).castSucc = i := Fin.ext rfl
        rw [← heq]
        exact hall ⟨i.val, hlt⟩
      else
        have heq : i = Fin.last k :=
          Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.mp hlt))
        rw [heq]
        exact h_last
    · intro hall
      have h_part : finSumZ k (fun j => f j.castSucc) = 0 :=
        (ih (fun j => f j.castSucc) (fun j => h j.castSucc)).mpr (fun j => hall j.castSucc)
      rw [h_part, hall (Fin.last k)]
      rfl

theorem finSumZ_comm (m n : Nat) (f : Fin m → Fin n → Int) :
    finSumZ m (fun i => finSumZ n (fun j => f i j)) =
      finSumZ n (fun j => finSumZ m (fun i => f i j)) := by
  induction m with
  | zero =>
    change (0 : Int) = finSumZ n (fun _ => 0)
    exact (finSumZ_zero n).symm
  | succ k ih =>
    change finSumZ k (fun i => finSumZ n (fun j => f i.castSucc j)) + finSumZ n (fun j => f (Fin.last k) j) =
      finSumZ n (fun j => finSumZ k (fun i => f i.castSucc j) + f (Fin.last k) j)
    rw [ih, ← finSumZ_add]

theorem sq_nonneg_int (z : Int) : 0 ≤ z * z := by
  if hz : 0 ≤ z then
    exact Int.mul_nonneg hz hz
  else
    have hneg : 0 ≤ -z := by omega
    have hmul : 0 ≤ (-z) * (-z) := Int.mul_nonneg hneg hneg
    have heq : (-z) * (-z) = z * z := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]
    exact hmul

theorem int_sq_sub (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  omega

theorem int_sq_add (a b : Int) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
  omega

-- ==========================================================================
-- Part 3: Cross-Polytope Character Orthogonality & Infinitesimal Rigidity Blocks
-- ==========================================================================

theorem intra_bar_character_orthogonality (K A B S : Int) :
    (K + A - B - S) * (K + A - B - S)
      + (K + A + B + S) * (K + A + B + S)
      + (K - A - B + S) * (K - A - B + S)
      + (K - A + B - S) * (K - A + B - S)
      = 4 * (K * K + A * A + B * B + S * S) := by
  have h1 : (K + A - B - S) * (K + A - B - S) + (K + A + B + S) * (K + A + B + S)
      = 2 * ((K + A) * (K + A) + (B + S) * (B + S)) := by
    have heq1 : K + A - B - S = (K + A) - (B + S) := by omega
    have heq2 : K + A + B + S = (K + A) + (B + S) := by omega
    rw [heq1, heq2, int_sq_sub (K + A) (B + S), int_sq_add (K + A) (B + S)]
    omega
  have h2 : (K - A - B + S) * (K - A - B + S) + (K - A + B - S) * (K - A + B - S)
      = 2 * ((K - A) * (K - A) + (B - S) * (B - S)) := by
    have heq1 : K - A - B + S = (K - A) - (B - S) := by omega
    have heq2 : K - A + B - S = (K - A) + (B - S) := by omega
    rw [heq1, heq2, int_sq_sub (K - A) (B - S), int_sq_add (K - A) (B - S)]
    omega
  have hassoc :
      (K + A - B - S) * (K + A - B - S)
        + (K + A + B + S) * (K + A + B + S)
        + (K - A - B + S) * (K - A - B + S)
        + (K - A + B - S) * (K - A + B - S)
      = ((K + A - B - S) * (K + A - B - S) + (K + A + B + S) * (K + A + B + S))
        + ((K - A - B + S) * (K - A - B + S) + (K - A + B - S) * (K - A + B - S)) := by
    omega
  rw [hassoc, h1, h2, int_sq_sub K A, int_sq_sub B S, int_sq_add K A, int_sq_add B S]
  omega

theorem a_block_translations_all_n {n : Nat} (hn : 1 ≤ n)
    (a : Fin n → Fin n → Int)
    (h_alpha_beta : ∀ i j k : Fin n, a i k - a j k = 0) :
    ∀ i k : Fin n, a i k = a ⟨0, hn⟩ k := by
  intro i k
  have h := h_alpha_beta i ⟨0, hn⟩ k
  omega

theorem sigma_block_skew_all_n {n : Nat}
    (b : Fin n → Fin n → Int)
    (h_diag : ∀ i : Fin n, b i i = 0)
    (h_sigma : ∀ i j : Fin n, i ≠ j → b i j + b j i = 0) :
    ∀ i j : Fin n, b j i = - b i j := by
  intro i j
  if hij : i = j then
    subst hij
    rw [h_diag i]
    omega
  else
    have hs := h_sigma i j hij
    omega

theorem kappa_block_Kn_zero_all_n {n : Nat} (hn : 3 ≤ n)
    (x : Fin n → Int)
    (h_kappa : ∀ i j : Fin n, i ≠ j → x i + x j = 0) :
    ∀ i : Fin n, x i = 0 := by
  intro i
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let f2 : Fin n := ⟨2, by omega⟩
  have h01 : f0 ≠ f1 := by intro h; injection h with hv; omega
  have h12 : f1 ≠ f2 := by intro h; injection h with hv; omega
  have h02 : f0 ≠ f2 := by intro h; injection h with hv; omega
  have e01 := h_kappa f0 f1 h01
  have e12 := h_kappa f1 f2 h12
  have e02 := h_kappa f0 f2 h02
  have hx0 : x f0 = 0 := by omega
  if hi0 : i = f0 then
    rw [hi0]; exact hx0
  else
    have e_i0 := h_kappa i f0 hi0
    omega

def kappaFlexN2 : Fin 2 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -1

theorem kappa_block_n2_nontrivial_flex :
    (∀ i j : Fin 2, i ≠ j → kappaFlexN2 i + kappaFlexN2 j = 0) ∧ kappaFlexN2 ⟨0, by omega⟩ ≠ 0 := by
  constructor
  · intro i j hij
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (hij rfl)
    | ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (hij rfl)
  · decide

theorem self_stress_annihilates_kappa {n : Nat}
    (w : Fin n → Fin n → Int) (x : Fin n → Int)
    (h_sym : ∀ i j, w i j = w j i)
    (h_row_zero : ∀ i, finSumZ n (fun j => w i j) = 0) :
    finSumZ n (fun i => finSumZ n (fun j => w i j * (x i + x j))) = 0 := by
  have hsplit :
      finSumZ n (fun i => finSumZ n (fun j => w i j * (x i + x j))) =
        finSumZ n (fun i => x i * finSumZ n (fun j => w i j)) +
        finSumZ n (fun j => x j * finSumZ n (fun i => w j i)) := by
    have h_inner : ∀ i, finSumZ n (fun j => w i j * (x i + x j)) =
        x i * finSumZ n (fun j => w i j) + finSumZ n (fun j => w i j * x j) := by
      intro i
      have hlin : (fun j => w i j * (x i + x j)) = (fun j => x i * w i j + w i j * x j) := by
        funext j
        rw [Int.mul_add, Int.mul_comm (w i j) (x i)]
      rw [hlin, finSumZ_add, finSumZ_mul_left]
    rw [finSumZ_congr h_inner, finSumZ_add, finSumZ_comm n n (fun i j => w i j * x j)]
    have h_right : ∀ j, finSumZ n (fun i => w i j * x j) = x j * finSumZ n (fun i => w j i) := by
      intro j
      have hsym_j : (fun i => w i j * x j) = (fun i => x j * w j i) := by
        funext i
        rw [h_sym i j, Int.mul_comm]
      rw [hsym_j, finSumZ_mul_left]
    rw [finSumZ_congr h_right]
  rw [hsplit]
  have hz : ∀ i, x i * finSumZ n (fun j => w i j) = 0 := by
    intro i; rw [h_row_zero i, Int.mul_zero]
  rw [finSumZ_congr hz, finSumZ_zero]
  rfl

-- ==========================================================================
-- Part 4: Zero-Choice All-`n` Elastic Relaxation Sum-of-Squares Completion
-- ==========================================================================

theorem shear_relaxation_C44_zero (two_c_eps_ij : Int) :
    (two_c_eps_ij + (-two_c_eps_ij)) * (two_c_eps_ij + (-two_c_eps_ij)) = 0 ∧
    ∀ sigma_ij : Int, 0 ≤ (two_c_eps_ij + sigma_ij) * (two_c_eps_ij + sigma_ij) :=
  ⟨by omega, fun sigma_ij => sq_nonneg_int (two_c_eps_ij + sigma_ij)⟩

def twoDiagEnergy (n : Nat) (e y : Fin n → Int) : Int :=
  finSumZ n (fun i => finSumZ n (fun j => (y i + y j) * (y i + y j)))
    - finSumZ n (fun i => (2 * y i) * (2 * y i))
    + 4 * finSumZ n (fun i => (e i - y i) * (e i - y i))

theorem double_sum_pair_sq (n : Nat) (y : Fin n → Int) :
    finSumZ n (fun i => finSumZ n (fun j => (y i + y j) * (y i + y j))) =
      2 * (Int.ofNat n * finSumZ n (fun i => y i * y i)) + 2 * (finSumZ n y * finSumZ n y) := by
  have h_row : ∀ i, finSumZ n (fun j => (y i + y j) * (y i + y j)) =
      (Int.ofNat n * (y i * y i) + 2 * (y i * finSumZ n y)) + finSumZ n (fun j => y j * y j) := by
    intro i
    have hexp : (fun j => (y i + y j) * (y i + y j)) =
        (fun j => (y i * y i + 2 * (y i * y j)) + y j * y j) := by
      funext j
      exact int_sq_add (y i) (y j)
    rw [hexp, finSumZ_add, finSumZ_add, finSumZ_const, finSumZ_mul_left, finSumZ_mul_left]
  rw [finSumZ_congr h_row, finSumZ_add, finSumZ_add, finSumZ_const, finSumZ_mul_left, finSumZ_mul_left]
  rw [finSumZ_mul_right n y (finSumZ n y)]
  omega

theorem twoDiagEnergy_simplified (n : Nat) (e y : Fin n → Int) :
    twoDiagEnergy n e y =
      2 * (Int.ofNat n * finSumZ n (fun i => y i * y i))
      + 2 * (finSumZ n y * finSumZ n y)
      + 4 * finSumZ n (fun i => e i * e i)
      - 8 * finSumZ n (fun i => e i * y i) := by
  unfold twoDiagEnergy
  rw [double_sum_pair_sq]
  have hdiag4 : finSumZ n (fun i => (2 * y i) * (2 * y i)) = 4 * finSumZ n (fun i => y i * y i) := by
    have hpt : (fun i => (2 * y i) * (2 * y i)) = (fun i => 4 * (y i * y i)) := by
      funext i
      rw [Int.mul_assoc 2 (y i) (2 * y i), Int.mul_left_comm (y i) 2 (y i), ← Int.mul_assoc 2 2]
      rfl
    rw [hpt, finSumZ_mul_left]
  have hdiff_sq : finSumZ n (fun i => (e i - y i) * (e i - y i)) =
      (finSumZ n (fun i => e i * e i) - 2 * finSumZ n (fun i => e i * y i)) +
      finSumZ n (fun i => y i * y i) := by
    have hpt : (fun i => (e i - y i) * (e i - y i)) =
        (fun i => (e i * e i - 2 * (e i * y i)) + y i * y i) := by
      funext i
      rw [int_sq_sub]
    rw [hpt, finSumZ_add, finSumZ_sub, finSumZ_mul_left]
  rw [hdiag4, hdiff_sq]
  omega

def relaxedResidual (n : Nat) (e y : Fin n → Int) (i : Fin n) : Int :=
  (Int.ofNat n * Int.ofNat n) * y i - (2 * Int.ofNat n * e i - finSumZ n e)

theorem residual_sq_pointwise (ni S_e ei yi : Int) :
    ((ni * ni) * yi - (2 * ni * ei - S_e)) * ((ni * ni) * yi - (2 * ni * ei - S_e)) =
      ((((ni * ni) * (ni * ni)) * (yi * yi) - (4 * (ni * (ni * ni))) * (ei * yi))
        + (2 * ((ni * ni) * S_e)) * yi) +
      (4 * (ni * ni)) * (ei * ei) - (4 * (ni * S_e)) * ei + S_e * S_e := by
  let n2 := ni * ni
  change (n2 * yi - (2 * ni * ei - S_e)) * (n2 * yi - (2 * ni * ei - S_e)) =
      (((n2 * n2) * (yi * yi) - (4 * (ni * n2)) * (ei * yi)) + (2 * (n2 * S_e)) * yi) +
      (4 * n2) * (ei * ei) - (4 * (ni * S_e)) * ei + S_e * S_e
  rw [int_sq_sub (n2 * yi) (2 * ni * ei - S_e), int_sq_sub (2 * ni * ei) S_e]
  have t1 : (n2 * yi) * (n2 * yi) = (n2 * n2) * (yi * yi) := by
    rw [Int.mul_assoc n2 yi (n2 * yi), Int.mul_left_comm yi n2 yi, ← Int.mul_assoc n2 n2]
  have t2 : 2 * ((n2 * yi) * (2 * ni * ei - S_e)) =
      (4 * (ni * n2)) * (ei * yi) - (2 * (n2 * S_e)) * yi := by
    rw [Int.mul_sub (n2 * yi), Int.mul_sub 2]
    have t2a : 2 * ((n2 * yi) * (2 * ni * ei)) = (4 * (ni * n2)) * (ei * yi) := by
      rw [Int.mul_assoc 2 ni ei, Int.mul_left_comm (n2 * yi) 2 (ni * ei),
          ← Int.mul_assoc 2 2, Int.mul_assoc n2 yi (ni * ei),
          Int.mul_left_comm yi ni ei, Int.mul_comm yi ei,
          ← Int.mul_assoc n2 ni (ei * yi), Int.mul_comm n2 ni,
          ← Int.mul_assoc (2 * 2) (ni * n2)]
      rfl
    have t2b : 2 * ((n2 * yi) * S_e) = (2 * (n2 * S_e)) * yi := by
      rw [Int.mul_assoc n2 yi S_e, Int.mul_comm yi S_e, ← Int.mul_assoc n2 S_e yi,
          ← Int.mul_assoc 2 (n2 * S_e) yi]
    rw [t2a, t2b]
  have t3 : (2 * ni * ei) * (2 * ni * ei) = (4 * n2) * (ei * ei) := by
    change (2 * ni * ei) * (2 * ni * ei) = (4 * (ni * ni)) * (ei * ei)
    rw [Int.mul_assoc (2 * ni) ei (2 * ni * ei), Int.mul_left_comm ei (2 * ni) ei,
        ← Int.mul_assoc (2 * ni) (2 * ni) (ei * ei)]
    apply congrArg (fun u => u * (ei * ei))
    rw [Int.mul_assoc 2 ni (2 * ni), Int.mul_left_comm ni 2 ni, ← Int.mul_assoc 2 2]
    rfl
  have t4 : 2 * ((2 * ni * ei) * S_e) = (4 * (ni * S_e)) * ei := by
    rw [Int.mul_assoc (2 * ni) ei S_e, Int.mul_comm ei S_e, ← Int.mul_assoc (2 * ni) S_e ei,
        Int.mul_assoc 2 ni S_e, ← Int.mul_assoc 2 (2 * (ni * S_e)) ei, ← Int.mul_assoc 2 2 (ni * S_e)]
    rfl
  rw [t1, t2, t3, t4]
  omega

theorem elastic_sos_scalar_core (ni S_e S_y Q_e Q_y P_ey : Int) :
    ((ni * ni) * (ni * ni)) * (2 * (ni * Q_y) + 2 * (S_y * S_y) + 4 * Q_e - 8 * P_ey) =
      (ni * ni) * (4 * (ni * (ni - 2) * Q_e) + 4 * (S_e * S_e))
      + 2 * (ni * ((((ni * ni) * (ni * ni)) * Q_y - (4 * (ni * (ni * ni))) * P_ey
          + (2 * ((ni * ni) * S_e)) * S_y + (4 * (ni * ni)) * Q_e - 3 * (ni * (S_e * S_e)))))
      + 2 * (((ni * ni) * S_y - ni * S_e) * ((ni * ni) * S_y - ni * S_e)) := by
  let n2 := ni * ni
  let sum_D := n2 * S_y - ni * S_e
  let sum_D2 := (n2 * n2) * Q_y - (4 * (ni * n2)) * P_ey + (2 * (n2 * S_e)) * S_y
      + (4 * n2) * Q_e - 3 * (ni * (S_e * S_e))
  change (n2 * n2) * (2 * (ni * Q_y) + 2 * (S_y * S_y) + 4 * Q_e - 8 * P_ey) =
      n2 * (4 * (ni * (ni - 2) * Q_e) + 4 * (S_e * S_e))
      + 2 * (ni * sum_D2)
      + 2 * (sum_D * sum_D)
  let M1 := (n2 * n2) * (ni * Q_y)
  let M2 := (n2 * n2) * (S_y * S_y)
  let M3 := (n2 * n2) * Q_e
  let M4 := (n2 * n2) * P_ey
  let M5 := n2 * (S_e * S_e)
  let M6 := ni * (n2 * (S_e * S_y))
  let M7 := ni * (n2 * Q_e)
  have hLHS : (n2 * n2) * (2 * (ni * Q_y) + 2 * (S_y * S_y) + 4 * Q_e - 8 * P_ey) =
      2 * M1 + 2 * M2 + 4 * M3 - 8 * M4 := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_add]
    have l1 : (n2 * n2) * (2 * (ni * Q_y)) = 2 * M1 := Int.mul_left_comm (n2 * n2) 2 (ni * Q_y)
    have l2 : (n2 * n2) * (2 * (S_y * S_y)) = 2 * M2 := Int.mul_left_comm (n2 * n2) 2 (S_y * S_y)
    have l3 : (n2 * n2) * (4 * Q_e) = 4 * M3 := Int.mul_left_comm (n2 * n2) 4 Q_e
    have l4 : (n2 * n2) * (8 * P_ey) = 8 * M4 := Int.mul_left_comm (n2 * n2) 8 P_ey
    rw [l1, l2, l3, l4]
  have hR1 : n2 * (4 * (ni * (ni - 2) * Q_e) + 4 * (S_e * S_e)) =
      4 * M3 - 8 * M7 + 4 * M5 := by
    rw [Int.mul_add, Int.mul_left_comm n2 4 (S_e * S_e), Int.mul_left_comm n2 4 (ni * (ni - 2) * Q_e)]
    have hsub : n2 * (ni * (ni - 2) * Q_e) = M3 - 2 * M7 := by
      rw [Int.mul_sub ni ni 2, Int.sub_mul (ni * ni) (ni * 2) Q_e, Int.mul_sub n2]
      have a1 : n2 * ((ni * ni) * Q_e) = M3 := by
        change (ni * ni) * ((ni * ni) * Q_e) = ((ni * ni) * (ni * ni)) * Q_e
        rw [← Int.mul_assoc (ni * ni) (ni * ni) Q_e]
      have a2 : n2 * ((ni * 2) * Q_e) = 2 * M7 := by
        change n2 * ((ni * 2) * Q_e) = 2 * (ni * (n2 * Q_e))
        rw [Int.mul_comm ni 2, Int.mul_assoc 2 ni Q_e, Int.mul_left_comm n2 2 (ni * Q_e),
            Int.mul_left_comm n2 ni Q_e]
      rw [a1, a2]
    rw [hsub, Int.mul_sub]
    have h42 : 4 * (2 * M7) = 8 * M7 := by rw [← Int.mul_assoc]; rfl
    rw [h42]
  have hR2 : 2 * (ni * sum_D2) = 2 * M1 - 8 * M4 + 4 * M6 + 8 * M7 - 6 * M5 := by
    change 2 * (ni * ((n2 * n2) * Q_y - (4 * (ni * n2)) * P_ey + (2 * (n2 * S_e)) * S_y
        + (4 * n2) * Q_e - 3 * (ni * (S_e * S_e)))) = _
    rw [Int.mul_sub ni, Int.mul_add ni, Int.mul_add ni, Int.mul_sub ni]
    rw [Int.mul_sub 2, Int.mul_add 2, Int.mul_add 2, Int.mul_sub 2]
    have b1 : 2 * (ni * ((n2 * n2) * Q_y)) = 2 * M1 := by
      change 2 * (ni * ((n2 * n2) * Q_y)) = 2 * ((n2 * n2) * (ni * Q_y))
      rw [Int.mul_left_comm ni (n2 * n2) Q_y]
    have b2 : 2 * (ni * ((4 * (ni * n2)) * P_ey)) = 8 * M4 := by
      change 2 * (ni * ((4 * (ni * (ni * ni))) * P_ey)) = 8 * (((ni * ni) * (ni * ni)) * P_ey)
      rw [Int.mul_assoc 4 (ni * (ni * ni)) P_ey, Int.mul_left_comm ni 4 _,
          ← Int.mul_assoc 2 4 _, ← Int.mul_assoc ni (ni * (ni * ni)) P_ey,
          ← Int.mul_assoc ni ni (ni * ni)]
      rfl
    have b3 : 2 * (ni * ((2 * (n2 * S_e)) * S_y)) = 4 * M6 := by
      change 2 * (ni * ((2 * (n2 * S_e)) * S_y)) = 4 * (ni * (n2 * (S_e * S_y)))
      rw [Int.mul_assoc 2 (n2 * S_e) S_y, Int.mul_left_comm ni 2 _,
          ← Int.mul_assoc 2 2 _, Int.mul_assoc n2 S_e S_y]
      rfl
    have b4 : 2 * (ni * ((4 * n2) * Q_e)) = 8 * M7 := by
      change 2 * (ni * ((4 * n2) * Q_e)) = 8 * (ni * (n2 * Q_e))
      rw [Int.mul_assoc 4 n2 Q_e, Int.mul_left_comm ni 4 (n2 * Q_e), ← Int.mul_assoc 2 4]
      rfl
    have b5 : 2 * (ni * (3 * (ni * (S_e * S_e)))) = 6 * M5 := by
      change 2 * (ni * (3 * (ni * (S_e * S_e)))) = 6 * ((ni * ni) * (S_e * S_e))
      rw [Int.mul_left_comm ni 3 _, ← Int.mul_assoc 2 3 _, ← Int.mul_assoc ni ni (S_e * S_e)]
      rfl
    rw [b1, b2, b3, b4, b5]
  have hR3 : 2 * (sum_D * sum_D) = 2 * M2 - 4 * M6 + 2 * M5 := by
    change 2 * ((n2 * S_y - ni * S_e) * (n2 * S_y - ni * S_e)) = _
    rw [int_sq_sub (n2 * S_y) (ni * S_e)]
    have c1 : (n2 * S_y) * (n2 * S_y) = M2 := by
      change (n2 * S_y) * (n2 * S_y) = (n2 * n2) * (S_y * S_y)
      rw [Int.mul_assoc n2 S_y (n2 * S_y), Int.mul_left_comm S_y n2 S_y, ← Int.mul_assoc n2 n2]
    have c2 : 2 * ((n2 * S_y) * (ni * S_e)) = 2 * M6 := by
      change 2 * ((n2 * S_y) * (ni * S_e)) = 2 * (ni * (n2 * (S_e * S_y)))
      apply congrArg (fun u => 2 * u)
      rw [Int.mul_comm (n2 * S_y) (ni * S_e), Int.mul_assoc ni S_e (n2 * S_y),
          Int.mul_left_comm S_e n2 S_y]
    have c3 : (ni * S_e) * (ni * S_e) = M5 := by
      change (ni * S_e) * (ni * S_e) = (ni * ni) * (S_e * S_e)
      rw [Int.mul_assoc ni S_e (ni * S_e), Int.mul_left_comm S_e ni S_e, ← Int.mul_assoc ni ni]
    rw [c1, c2, c3, Int.mul_add 2, Int.mul_sub 2, ← Int.mul_assoc 2 2 M6]
    rfl
  rw [hLHS, hR1, hR2, hR3]
  omega

theorem elastic_relaxation_sos_all_n (n : Nat) (e y : Fin n → Int) :
    ((Int.ofNat n * Int.ofNat n) * (Int.ofNat n * Int.ofNat n)) * twoDiagEnergy n e y =
      (Int.ofNat n * Int.ofNat n) *
        (4 * (Int.ofNat n * (Int.ofNat n - 2) * finSumZ n (fun i => e i * e i))
          + 4 * (finSumZ n e * finSumZ n e))
      + 2 * (Int.ofNat n * finSumZ n (fun i => relaxedResidual n e y i * relaxedResidual n e y i))
      + 2 * (finSumZ n (relaxedResidual n e y) * finSumZ n (relaxedResidual n e y)) := by
  let ni : Int := Int.ofNat n
  let n2 : Int := ni * ni
  let D : Fin n → Int := relaxedResidual n e y
  change (n2 * n2) * twoDiagEnergy n e y =
      n2 * (4 * (ni * (ni - 2) * finSumZ n (fun i => e i * e i)) + 4 * (finSumZ n e * finSumZ n e))
      + 2 * (ni * finSumZ n (fun i => D i * D i))
      + 2 * (finSumZ n D * finSumZ n D)
  rw [twoDiagEnergy_simplified]
  let S_e := finSumZ n e
  let S_y := finSumZ n y
  let Q_e := finSumZ n (fun i => e i * e i)
  let Q_y := finSumZ n (fun i => y i * y i)
  let P_ey := finSumZ n (fun i => e i * y i)
  have h_sum_D : finSumZ n D = n2 * S_y - ni * S_e := by
    have hpt : D = (fun i => n2 * y i - (2 * ni * e i - S_e)) := rfl
    rw [hpt, finSumZ_sub, finSumZ_mul_left, finSumZ_sub, finSumZ_mul_left, finSumZ_const]
    change n2 * S_y - ((2 * ni) * S_e - ni * S_e) = n2 * S_y - ni * S_e
    rw [Int.mul_assoc 2 ni S_e]
    omega
  have h_sum_D2 : finSumZ n (fun i => D i * D i) =
      (n2 * n2) * Q_y - (4 * (ni * n2)) * P_ey + (2 * (n2 * S_e)) * S_y
      + (4 * n2) * Q_e - 3 * (ni * (S_e * S_e)) := by
    have hpt : (fun i => D i * D i) = (fun i =>
        (((n2 * n2) * (y i * y i) - (4 * (ni * n2)) * (e i * y i)) + (2 * (n2 * S_e)) * y i) +
        (4 * n2) * (e i * e i) - (4 * (ni * S_e)) * e i + S_e * S_e) := by
      funext i
      exact residual_sq_pointwise ni S_e (e i) (y i)
    rw [hpt, finSumZ_add, finSumZ_sub, finSumZ_add, finSumZ_add, finSumZ_sub]
    rw [finSumZ_mul_left, finSumZ_mul_left, finSumZ_mul_left, finSumZ_mul_left, finSumZ_mul_left, finSumZ_const]
    change (((n2 * n2) * Q_y - (4 * (ni * n2)) * P_ey + (2 * (n2 * S_e)) * S_y) +
        (4 * n2) * Q_e - (4 * (ni * S_e)) * S_e + ni * (S_e * S_e)) = _
    rw [Int.mul_assoc 4 (ni * S_e) S_e, Int.mul_assoc ni S_e S_e]
    omega
  rw [h_sum_D, h_sum_D2]
  exact elastic_sos_scalar_core ni S_e S_y Q_e Q_y P_ey

theorem elastic_relaxation_global_min_and_unique {n : Nat} (hn : 1 ≤ n) (e y : Fin n → Int) :
    (Int.ofNat n * Int.ofNat n) *
        (4 * (Int.ofNat n * (Int.ofNat n - 2) * finSumZ n (fun i => e i * e i))
          + 4 * (finSumZ n e * finSumZ n e)) ≤
      ((Int.ofNat n * Int.ofNat n) * (Int.ofNat n * Int.ofNat n)) * twoDiagEnergy n e y ∧
    (((Int.ofNat n * Int.ofNat n) * (Int.ofNat n * Int.ofNat n)) * twoDiagEnergy n e y =
      (Int.ofNat n * Int.ofNat n) *
        (4 * (Int.ofNat n * (Int.ofNat n - 2) * finSumZ n (fun i => e i * e i))
          + 4 * (finSumZ n e * finSumZ n e)) ↔ ∀ i : Fin n, relaxedResidual n e y i = 0) := by
  have hsos := elastic_relaxation_sos_all_n n e y
  let ni : Int := Int.ofNat n
  let n2 : Int := ni * ni
  let D : Fin n → Int := relaxedResidual n e y
  let E_min_scaled : Int :=
    n2 * (4 * (ni * (ni - 2) * finSumZ n (fun i => e i * e i)) + 4 * (finSumZ n e * finSumZ n e))
  let lhs : Int := (n2 * n2) * twoDiagEnergy n e y
  let S1 : Int := finSumZ n (fun i => D i * D i)
  let S2 : Int := finSumZ n D * finSumZ n D
  have hsos_eq : lhs = E_min_scaled + 2 * (ni * S1) + 2 * S2 := hsos
  have hni_pos : 0 < ni := Int.ofNat_lt.mpr hn
  have hS1_nn : 0 ≤ S1 := finSumZ_nonneg (fun i => D i * D i) (fun i => sq_nonneg_int (D i))
  have hS2_nn : 0 ≤ S2 := sq_nonneg_int (finSumZ n D)
  have hterm1_nn : 0 ≤ ni * S1 := Int.mul_nonneg (Int.le_of_lt hni_pos) hS1_nn
  change E_min_scaled ≤ lhs ∧ (lhs = E_min_scaled ↔ ∀ i : Fin n, D i = 0)
  constructor
  · omega
  · constructor
    · intro heq
      have hS1_zero : S1 = 0 := by
        if hz : S1 = 0 then
          exact hz
        else
          have hpos : 0 < S1 := by omega
          have hmul_pos : 0 < ni * S1 := Int.mul_pos hni_pos hpos
          omega
      have hall_sq :=
        (finSumZ_eq_zero_iff_of_nonneg (fun i => D i * D i) (fun i => sq_nonneg_int (D i))).mp hS1_zero
      intro i
      rcases Int.mul_eq_zero.mp (hall_sq i) with h0 | h0 <;> exact h0
    · intro hall
      have hD_zero : D = (fun _ => 0) := by funext i; exact hall i
      have h1 : S1 = 0 := by
        change finSumZ n (fun i => D i * D i) = 0
        rw [hD_zero]
        exact finSumZ_zero n
      have h2 : S2 = 0 := by
        change finSumZ n D * finSumZ n D = 0
        rw [hD_zero, finSumZ_zero n]
        rfl
      rw [hsos_eq, h1, h2]
      omega

theorem elastic_min_offdiag_form_all_n (n : Nat) (e : Fin n → Int) :
    Int.ofNat n * (Int.ofNat n - 2) * finSumZ n (fun i => e i * e i) + (finSumZ n e * finSumZ n e) =
      (Int.ofNat n - 1) * (Int.ofNat n - 1) * finSumZ n (fun i => e i * e i) +
      (finSumZ n (fun i => finSumZ n (fun j => e i * e j)) - finSumZ n (fun i => e i * e i)) := by
  let ni : Int := Int.ofNat n
  change ni * (ni - 2) * finSumZ n (fun i => e i * e i) + (finSumZ n e * finSumZ n e) =
      (ni - 1) * (ni - 1) * finSumZ n (fun i => e i * e i) +
      (finSumZ n (fun i => finSumZ n (fun j => e i * e j)) - finSumZ n (fun i => e i * e i))
  have hprod : finSumZ n (fun i => finSumZ n (fun j => e i * e j)) = finSumZ n e * finSumZ n e := by
    have hrow : ∀ i, finSumZ n (fun j => e i * e j) = e i * finSumZ n e :=
      fun i => finSumZ_mul_left n (e i) e
    rw [finSumZ_congr hrow, finSumZ_mul_right]
  have hnm1 : (ni - 1) * (ni - 1) = ni * (ni - 2) + 1 := by
    rw [int_sq_sub ni 1, Int.mul_sub ni ni 2]
    omega
  rw [hprod, hnm1, Int.add_mul (ni * (ni - 2)) 1, Int.one_mul]
  omega

end SilverPolytope
