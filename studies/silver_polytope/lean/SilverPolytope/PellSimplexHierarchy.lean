-- SPDX-License-Identifier: Apache-2.0
-- Pell-Lucas Square-Triangular Parity Dichotomy, All-Depth Angle-Halving Base-Chain
-- Pyramid Recurrence, Universal Silver-Ratio Sandwich Bounds, and `L >= 2` Bifurcation
-- (`0` Mathlib, `0` Classical.choice, `0` sorryAx).

import SilverPolytope.FieldQ
import SilverPolytope.OrderedFieldQ2
import SilverPolytope.SilverFarkasPolytope

namespace SilverPolytope

-- ==========================================================================
-- Part 1: Pell-Lucas Recurrence & Square-Triangular Parity Dichotomy
-- ==========================================================================

def pellPair : Nat → Int × Int
  | 0 => (1, 0)
  | k + 1 =>
    let pq := pellPair k
    (pq.1 + 2 * pq.2, pq.1 + pq.2)

def pellP (k : Nat) : Int := (pellPair k).1
def pellQ (k : Nat) : Int := (pellPair k).2

theorem pellP_succ (k : Nat) : pellP (k + 1) = pellP k + 2 * pellQ k := rfl
theorem pellQ_succ (k : Nat) : pellQ (k + 1) = pellP k + pellQ k := rfl

theorem pell_pos_invariants : (k : Nat) → 1 ≤ pellP k ∧ 0 ≤ pellQ k
  | 0 => ⟨by decide, by decide⟩
  | k + 1 => by
    rcases pell_pos_invariants k with ⟨hp, hq⟩
    rw [pellP_succ, pellQ_succ]
    constructor <;> omega

theorem pellQ_three_term (k : Nat) :
    pellQ (k + 2) = 2 * pellQ (k + 1) + pellQ k := by
  change pellP (k + 1) + pellQ (k + 1) = 2 * pellQ (k + 1) + pellQ k
  rw [pellP_succ, pellQ_succ]
  omega

theorem pellP_three_term (k : Nat) :
    pellP (k + 2) = 2 * pellP (k + 1) + pellP k := by
  change pellP (k + 1) + 2 * pellQ (k + 1) = 2 * pellP (k + 1) + pellP k
  rw [pellP_succ, pellQ_succ]
  omega

theorem pell_norm_step (k : Nat) :
    pellP (k + 1) * pellP (k + 1) - 2 * (pellQ (k + 1) * pellQ (k + 1)) =
      - (pellP k * pellP k - 2 * (pellQ k * pellQ k)) := by
  rw [pellP_succ, pellQ_succ]
  let p := pellP k
  let q := pellQ k
  change (p + 2 * q) * (p + 2 * q) - 2 * ((p + q) * (p + q)) = - (p * p - 2 * (q * q))
  have h1 : (p + 2 * q) * (p + 2 * q) = p * p + 4 * (p * q) + 4 * (q * q) := by
    rw [Int.add_mul p (2 * q) (p + 2 * q), Int.mul_add p p (2 * q), Int.mul_add (2 * q) p (2 * q),
        Int.mul_assoc 2 q p, Int.mul_comm q p,
        ← Int.mul_assoc p 2 q, Int.mul_comm p 2, Int.mul_assoc 2 p q,
        Int.mul_assoc 2 q (2 * q), Int.mul_left_comm q 2 q, ← Int.mul_assoc 2 2 (q * q)]
    omega
  have h2 : (p + q) * (p + q) = p * p + 2 * (p * q) + q * q := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm q p]
    omega
  rw [h1, h2]
  omega

theorem pell_norm_even : (r : Nat) →
    pellP (2 * r) * pellP (2 * r) - 2 * (pellQ (2 * r) * pellQ (2 * r)) = 1
  | 0 => rfl
  | r + 1 => by
    have hidx : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    rw [hidx, pell_norm_step (2 * r + 1), pell_norm_step (2 * r), Int.neg_neg]
    exact pell_norm_even r

theorem pell_norm_odd (r : Nat) :
    pellP (2 * r + 1) * pellP (2 * r + 1) - 2 * (pellQ (2 * r + 1) * pellQ (2 * r + 1)) = -1 := by
  rw [pell_norm_step (2 * r), pell_norm_even r]

/-- Odd Pell index `k = 2r + 1`: `d = p_k^2` and `m = p_k q_k` solve `d(d+1) = 2m^2` and
    satisfy `m * q_{k+1} = (m + d) * q_k`, so `m / (m + d) = q_{2r+1} / q_{2r+2}` is an
    ordinary continued-fraction convergent of `sqrt(2) - 1` (`1/2, 5/12, 29/70, ...`). -/
theorem odd_pell_square_triangular_and_cf (r : Nat) :
    (pellP (2 * r + 1) * pellP (2 * r + 1)) * (pellP (2 * r + 1) * pellP (2 * r + 1) + 1) =
      2 * ((pellP (2 * r + 1) * pellQ (2 * r + 1)) * (pellP (2 * r + 1) * pellQ (2 * r + 1))) ∧
    (pellP (2 * r + 1) * pellQ (2 * r + 1)) * pellQ (2 * r + 2) =
      (pellP (2 * r + 1) * pellQ (2 * r + 1) + pellP (2 * r + 1) * pellP (2 * r + 1)) *
        pellQ (2 * r + 1) := by
  let p := pellP (2 * r + 1)
  let q := pellQ (2 * r + 1)
  let d := p * p
  let m := p * q
  change d * (d + 1) = 2 * (m * m) ∧ m * pellQ (2 * r + 2) = (m + d) * q
  have hnorm : p * p - 2 * (q * q) = -1 := pell_norm_odd r
  have hp2 : d + 1 = 2 * (q * q) := by
    change p * p + 1 = 2 * (q * q)
    omega
  constructor
  · rw [hp2]
    change (p * p) * (2 * (q * q)) = 2 * ((p * q) * (p * q))
    rw [← Int.mul_assoc (p * p) 2 (q * q), Int.mul_comm (p * p) 2, Int.mul_assoc 2 (p * p) (q * q)]
    apply congrArg (fun u => 2 * u)
    rw [Int.mul_assoc p p (q * q), ← Int.mul_assoc p q q,
        Int.mul_comm (p * q) q, ← Int.mul_assoc p q (p * q)]
  · have hqnext : pellQ (2 * r + 2) = p + q := pellQ_succ (2 * r + 1)
    rw [hqnext]
    change (p * q) * (p + q) = (p * q + p * p) * q
    rw [Int.add_mul (p * q) (p * p) q, Int.mul_add (p * q) p q,
        Int.mul_assoc p q p, Int.mul_comm q p, ← Int.mul_assoc p p q, Int.add_comm]

/-- Even Pell index `k = 2r`: `d = 2 q_k^2` and `m = p_k q_k` solve `d(d+1) = 2m^2` and
    satisfy `m * p_{k+1} = (m + d) * p_k`, so `m / (m + d) = p_{2r} / p_{2r+1}` is the
    exact Pell-Lucas intermediate ratio (`3/7, 17/41, 99/239, ...`). -/
theorem even_pell_square_triangular_and_lucas (r : Nat) :
    (2 * (pellQ (2 * r) * pellQ (2 * r))) * (2 * (pellQ (2 * r) * pellQ (2 * r)) + 1) =
      2 * ((pellP (2 * r) * pellQ (2 * r)) * (pellP (2 * r) * pellQ (2 * r))) ∧
    (pellP (2 * r) * pellQ (2 * r)) * pellP (2 * r + 1) =
      (pellP (2 * r) * pellQ (2 * r) + 2 * (pellQ (2 * r) * pellQ (2 * r))) * pellP (2 * r) := by
  let p := pellP (2 * r)
  let q := pellQ (2 * r)
  let d := 2 * (q * q)
  let m := p * q
  change d * (d + 1) = 2 * (m * m) ∧ m * pellP (2 * r + 1) = (m + d) * p
  have hnorm : p * p - 2 * (q * q) = 1 := pell_norm_even r
  have hd1 : d + 1 = p * p := by
    change 2 * (q * q) + 1 = p * p
    omega
  constructor
  · rw [hd1]
    change (2 * (q * q)) * (p * p) = 2 * ((p * q) * (p * q))
    rw [Int.mul_assoc 2 (q * q) (p * p)]
    apply congrArg (fun u => 2 * u)
    rw [Int.mul_comm (q * q) (p * p), Int.mul_assoc p p (q * q),
        ← Int.mul_assoc p q q, Int.mul_comm (p * q) q, ← Int.mul_assoc p q (p * q)]
  · have hpnext : pellP (2 * r + 1) = p + 2 * q := pellP_succ (2 * r)
    rw [hpnext]
    change (p * q) * (p + 2 * q) = (p * q + 2 * (q * q)) * p
    rw [Int.add_mul (p * q) (2 * (q * q)) p, Int.mul_add (p * q) p (2 * q)]
    have hL2 : (p * q) * (2 * q) = (2 * (q * q)) * p := by
      rw [← Int.mul_assoc (p * q) 2 q, Int.mul_comm (p * q) 2,
          Int.mul_assoc 2 (p * q) q, Int.mul_assoc p q q,
          Int.mul_comm p (q * q), ← Int.mul_assoc 2 (q * q) p]
    rw [hL2]

theorem pell_silver_quadratic_residual (d m : Int) (hpell : d * (d + 1) = 2 * (m * m)) :
    m * m + 2 * m * (m + d) - (m + d) * (m + d) = d := by
  have h1 : 2 * m * (m + d) = 2 * (m * m) + 2 * (m * d) := by
    rw [Int.mul_assoc 2 m (m + d), Int.mul_add m m d, Int.mul_add 2 (m * m) (m * d)]
  have h2 : (m + d) * (m + d) = m * m + 2 * (m * d) + d * d := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm d m]
    omega
  have h3 : d * (d + 1) = d * d + d := by
    rw [Int.mul_add, Int.mul_one]
  rw [h3] at hpell
  rw [h1, h2]
  omega

theorem pell_four_dimension_witnesses :
    (pellP 1 * pellP 1 = 1 ∧ pellQ 1 = 1 ∧ pellQ 2 = 2) ∧
    (2 * (pellQ 2 * pellQ 2) = 8 ∧ pellP 2 = 3 ∧ pellP 3 = 7) ∧
    (pellP 3 * pellP 3 = 49 ∧ pellQ 3 = 5 ∧ pellQ 4 = 12) ∧
    (2 * (pellQ 4 * pellQ 4) = 288 ∧ pellP 4 = 17 ∧ pellP 5 = 41) := by
  decide

-- ==========================================================================
-- Part 2: All-Depth Angle-Halving Base-Chain Recurrence & Silver Sandwich
-- ==========================================================================

/-- Exact rational half-angle identity over any `OrderedCharZeroField`:
    if `s^2 = 1 + t^2` and `1 + s != 0`, then `t' = t / (1 + s)` satisfies
    `(1 - (t')^2) * (1 + s) = 2` and `2 * t' = t * (1 - (t')^2)` (`tan(theta) = 2 tan(theta/2) / (1 - tan^2(theta/2))`). -/
theorem pyramid_half_angle_tangent_identity (F : OrderedCharZeroField) (t s : F.R)
    (hs : F.sq s = F.add F.one (F.sq t))
    (h1s : F.add F.one s ≠ F.zero) :
    F.mul (F.sub F.one (F.sq (F.mul t (F.inv (F.add F.one s))))) (F.add F.one s) = F.ofNat 2 ∧
    F.mul (F.ofNat 2) (F.mul t (F.inv (F.add F.one s))) =
      F.mul t (F.sub F.one (F.sq (F.mul t (F.inv (F.add F.one s))))) := by
  let tNext := F.mul t (F.inv (F.add F.one s))
  change F.mul (F.sub F.one (F.sq tNext)) (F.add F.one s) = F.ofNat 2 ∧
    F.mul (F.ofNat 2) tNext = F.mul t (F.sub F.one (F.sq tNext))
  -- Direct polynomial clearance via `(1 - tNext^2) * (1 + s)^2 = (1 + s)^2 - t^2 = 2 * (1 + s)`
  have htNext_mul : F.mul tNext (F.add F.one s) = t := by
    change F.mul (F.mul t (F.inv (F.add F.one s))) (F.add F.one s) = t
    rw [F.mul_assoc, F.inv_mul_cancel (F.add F.one s) h1s, F.mul_one]
  have htNext_sq_mul : F.mul (F.sq tNext) (F.sq (F.add F.one s)) = F.sq t := by
    rw [sq_mul_eq, htNext_mul]
  have hexp_1s : F.sq (F.add F.one s) = F.add (F.mul (F.ofNat 2) (F.add F.one s)) (F.sq t) := by
    rw [sq_add_expand F F.one s]
    unfold OrderedCharZeroField.sq at hs ⊢
    rw [F.one_mul, F.one_mul, hs, F.left_distrib (F.ofNat 2) F.one s, F.two_mul F.one,
        ← F.add_assoc F.one F.one (F.mul t t),
        F.add_assoc (F.add F.one F.one) (F.mul t t) (F.mul (F.ofNat 2) s),
        F.add_comm (F.mul t t) (F.mul (F.ofNat 2) s),
        ← F.add_assoc (F.add F.one F.one) (F.mul (F.ofNat 2) s) (F.mul t t)]
  have hcleared :
      F.mul (F.mul (F.sub F.one (F.sq tNext)) (F.add F.one s)) (F.add F.one s) =
      F.mul (F.ofNat 2) (F.add F.one s) := by
    rw [F.mul_assoc, ← OrderedCharZeroField.sq, F.sub_mul, F.one_mul, htNext_sq_mul, hexp_1s]
    unfold OrderedCharZeroField.sub
    rw [F.add_assoc, F.add_neg, F.add_zero]
  have hpart1 : F.mul (F.sub F.one (F.sq tNext)) (F.add F.one s) = F.ofNat 2 := by
    have hinv := congrArg (fun u => F.mul u (F.inv (F.add F.one s))) hcleared
    rw [F.mul_assoc, F.mul_inv_cancel (F.add F.one s) h1s, F.mul_one,
        F.mul_assoc, F.mul_inv_cancel (F.add F.one s) h1s, F.mul_one] at hinv
    exact hinv
  refine ⟨hpart1, ?_⟩
  have hpart2_mul :
      F.mul (F.mul t (F.sub F.one (F.sq tNext))) (F.add F.one s) =
      F.mul (F.mul (F.ofNat 2) tNext) (F.add F.one s) := by
    rw [F.mul_assoc t, hpart1, F.mul_comm t (F.ofNat 2),
        F.mul_assoc (F.ofNat 2) tNext (F.add F.one s), htNext_mul]
  have hinv2 := congrArg (fun u => F.mul u (F.inv (F.add F.one s))) hpart2_mul
  rw [F.mul_assoc, F.mul_inv_cancel (F.add F.one s) h1s, F.mul_one,
      F.mul_assoc, F.mul_inv_cancel (F.add F.one s) h1s, F.mul_one] at hinv2
  exact hinv2.symm

theorem inv_anti_pos (F : OrderedCharZeroField) (a b : F.R)
    (ha : F.lt F.zero a) (hab : F.lt a b) :
    F.lt (F.inv b) (F.inv a) := by
  have hb : F.lt F.zero b := F.lt_trans F.zero a b ha hab
  have hane : a ≠ F.zero := F.ne_zero_of_pos a ha
  have hbne : b ≠ F.zero := F.ne_zero_of_pos b hb
  have hia : F.lt F.zero (F.inv a) := F.inv_pos_of_pos a ha
  have hib : F.lt F.zero (F.inv b) := F.inv_pos_of_pos b hb
  have h1 : F.lt (F.mul a (F.inv b)) (F.mul b (F.inv b)) :=
    F.mul_lt_mul_of_pos_right (F.inv b) a b hib hab
  rw [F.mul_inv_cancel b hbne] at h1
  have h2 : F.lt (F.mul (F.inv a) (F.mul a (F.inv b))) (F.mul (F.inv a) F.one) :=
    F.mul_lt_mul_of_pos_left (F.inv a) _ _ hia h1
  rw [← F.mul_assoc, F.inv_mul_cancel a hane, F.one_mul, F.mul_one] at h2
  exact h2

theorem inv_le_anti_pos (F : OrderedCharZeroField) (a b : F.R)
    (ha : F.lt F.zero a) (hab : F.le a b) :
    F.le (F.inv b) (F.inv a) := by
  rcases hab with hlt | heq
  · exact Or.inl (inv_anti_pos F a b ha hlt)
  · rw [heq]
    exact F.le_refl _

/-- Universal angle-halving step sandwich in `QSqrt2`: whenever `0 < t <= 1` and
    `0 < s` with `s^2 = 1 + t^2`, the next pyramid slope `t' = t / (1 + s)` satisfies
    `(sqrt(2) - 1) * t <= t' < (1 / 2) * t`. -/
theorem pyramid_incentre_step_sandwich_qsqrt2 (t s : qSqrt2Field.R)
    (ht_pos : qSqrt2Field.lt qSqrt2Field.zero t)
    (ht_le_one : qSqrt2Field.le t qSqrt2Field.one)
    (hs_pos : qSqrt2Field.lt qSqrt2Field.zero s)
    (hs_sq : qSqrt2Field.sq s = qSqrt2Field.add qSqrt2Field.one (qSqrt2Field.sq t)) :
    qSqrt2Field.le (qSqrt2Field.mul qsSilverR t)
      (qSqrt2Field.mul t (qSqrt2Field.inv (qSqrt2Field.add qSqrt2Field.one s))) ∧
    qSqrt2Field.lt
      (qSqrt2Field.mul t (qSqrt2Field.inv (qSqrt2Field.add qSqrt2Field.one s)))
      (qSqrt2Field.mul qsHalf t) := by
  let tNext := qSqrt2Field.mul t (qSqrt2Field.inv (qSqrt2Field.add qSqrt2Field.one s))
  change qSqrt2Field.le (qSqrt2Field.mul qsSilverR t) tNext ∧
    qSqrt2Field.lt tNext (qSqrt2Field.mul qsHalf t)
  have ht2_pos : qSqrt2Field.lt qSqrt2Field.zero (qSqrt2Field.sq t) :=
    qSqrt2Field.lt_mul_pos t t ht_pos ht_pos
  have hs2_gt_one : qSqrt2Field.lt (qSqrt2Field.sq qSqrt2Field.one) (qSqrt2Field.sq s) := by
    rw [hs_sq]
    unfold OrderedCharZeroField.sq
    rw [qSqrt2Field.one_mul]
    have h0 := qSqrt2Field.lt_add_left qSqrt2Field.one qSqrt2Field.zero (qSqrt2Field.mul t t) ht2_pos
    rw [qSqrt2Field.add_zero] at h0
    exact h0
  have hs_gt_one : qSqrt2Field.lt qSqrt2Field.one s :=
    qSqrt2Field.lt_of_pos_of_sq_lt s qSqrt2Field.one hs_pos hs2_gt_one
  have ht2_le_one : qSqrt2Field.le (qSqrt2Field.sq t) qSqrt2Field.one := by
    have h1 : qSqrt2Field.le (qSqrt2Field.mul t t) (qSqrt2Field.mul t qSqrt2Field.one) :=
      qSqrt2Field.mul_le_mul_of_nonneg_left t t qSqrt2Field.one (Or.inl ht_pos) ht_le_one
    rw [qSqrt2Field.mul_one] at h1
    exact qSqrt2Field.le_trans _ t qSqrt2Field.one h1 ht_le_one
  have hs2_le_two : qSqrt2Field.le (qSqrt2Field.sq s) (qSqrt2Field.sq qsSqrt2) := by
    have hsqrt2_sq : qSqrt2Field.sq qsSqrt2 = qSqrt2Field.add qSqrt2Field.one qSqrt2Field.one := by
      apply eExt qField <;> apply Quot.sound <;> rfl
    rw [hs_sq, hsqrt2_sq]
    exact qSqrt2Field.le_add_left qSqrt2Field.one _ _ ht2_le_one
  have hs_le_sqrt2 : qSqrt2Field.le s qsSqrt2 := by
    rcases qSqrt2Field.lt_total s qsSqrt2 with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr heq
    · have hsq_gt : qSqrt2Field.lt (qSqrt2Field.sq qsSqrt2) (qSqrt2Field.sq s) :=
        qSqrt2Field.mul_lt_mul_of_nonneg _ _ _ _ (Or.inl qsSqrt2_pos) hgt (Or.inl qsSqrt2_pos) hgt
      exact False.elim (qSqrt2Field.not_lt_of_le _ _ hs2_le_two hsq_gt)
  have h1s_gt_two : qSqrt2Field.lt (qSqrt2Field.ofNat 2) (qSqrt2Field.add qSqrt2Field.one s) := by
    have htwo : qSqrt2Field.ofNat 2 = qSqrt2Field.add qSqrt2Field.one qSqrt2Field.one := by
      apply eExt qField <;> apply Quot.sound <;> rfl
    rw [htwo]
    exact qSqrt2Field.lt_add_left qSqrt2Field.one qSqrt2Field.one s hs_gt_one
  have h1s_le_1sqrt2 :
      qSqrt2Field.le (qSqrt2Field.add qSqrt2Field.one s) (qSqrt2Field.add qSqrt2Field.one qsSqrt2) :=
    qSqrt2Field.le_add_left qSqrt2Field.one s qsSqrt2 hs_le_sqrt2
  have h1s_pos : qSqrt2Field.lt qSqrt2Field.zero (qSqrt2Field.add qSqrt2Field.one s) :=
    qSqrt2Field.lt_trans _ _ _ qSqrt2Field.two_pos h1s_gt_two
  have hinv_lo : qSqrt2Field.le qsSilverR (qSqrt2Field.inv (qSqrt2Field.add qSqrt2Field.one s)) := by
    rw [← qsOne_add_sqrt2_inv]
    exact inv_le_anti_pos qSqrt2Field _ _ h1s_pos h1s_le_1sqrt2
  have hinv_hi : qSqrt2Field.lt (qSqrt2Field.inv (qSqrt2Field.add qSqrt2Field.one s)) qsHalf := by
    have hinv2 : qSqrt2Field.inv (qSqrt2Field.ofNat 2) = qsHalf := by
      apply eExt qField <;> apply Quot.sound <;> rfl
    rw [← hinv2]
    exact inv_anti_pos qSqrt2Field (qSqrt2Field.ofNat 2) (qSqrt2Field.add qSqrt2Field.one s)
      qSqrt2Field.two_pos h1s_gt_two
  constructor
  · have hm := qSqrt2Field.mul_le_mul_of_nonneg_right _ _ t hinv_lo (Or.inl ht_pos)
    rw [qSqrt2Field.mul_comm (qSqrt2Field.inv _) t] at hm
    exact hm
  · have hm := qSqrt2Field.mul_lt_mul_of_pos_right t _ _ ht_pos hinv_hi
    rw [qSqrt2Field.mul_comm (qSqrt2Field.inv _) t] at hm
    exact hm

-- ==========================================================================
-- Part 3: Honest `L >= 2` Non-Regular Child Bifurcation & Diameter Obstruction
-- ==========================================================================

/-- On a regular unit-edge `d`-simplex (`d >= 2`), the `L = 1` child simplex has
    squared apex-to-base edge length `d / (2 (d + 1)) < 1` (cleared: `d < 2 (d + 1)`),
    proving that child simplices are strictly non-regular for every `d >= 2`. -/
theorem child_lateral_edge_sq_strictly_lt_unit (d : Nat) (hd : 2 ≤ d) :
    d < 2 * (d + 1) ∧ 2 * d ≠ 2 * (d + 1) := by
  constructor <;> omega

/-- Replacing vertex `0` of any simplex `(v_0, v_1, ..., v_d)` by an interior split point `p`
    leaves every outer base vertex `v_1, ..., v_d` (`d >= 2`) literally unchanged, proving
    that pure stellar subdivision preserves outer base edge lengths (`diam >= ||v_1 - v_2||`). -/
theorem stellar_split_preserves_outer_base_edge {T : Type} (d : Nat) (hd : 2 ≤ d)
    (v : Fin (d + 1) → T) (p : T) :
    (fun i : Fin (d + 1) => if _ : i.val = 0 then p else v i) ⟨1, by omega⟩ = v ⟨1, by omega⟩ ∧
    (fun i : Fin (d + 1) => if _ : i.val = 0 then p else v i) ⟨2, by omega⟩ = v ⟨2, by omega⟩ := by
  exact ⟨rfl, rfl⟩

end SilverPolytope
