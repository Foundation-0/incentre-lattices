-- SPDX-License-Identifier: Apache-2.0
-- Exact Silver-Ratio Algebra, Farkas Convex-Certificate Minimax Duality in `QSqrt2`,
-- `CaB_6` Volume & FCC Window Identities, Chebyshev Polytope Maximin Optimality,
-- and Affine-Bias SAE Dead-Zone Bisector Splitting (`0` Mathlib, `0` Classical.choice, `0` sorryAx).

import SilverPolytope.FieldQ
import SilverPolytope.OrderedFieldQ2

namespace SilverPolytope

-- ==========================================================================
-- Part 1: Universal Two-Branch Farkas Convex-Certificate Minimax Theorem
-- ==========================================================================

theorem farkas_weighted_target (F : OrderedCharZeroField) (w1 w2 vStar : F.R)
    (hw_sum : F.add w1 w2 = F.one) :
    F.add (F.mul w1 vStar) (F.mul w2 vStar) = vStar := by
  rw [← F.right_distrib, hw_sum, F.one_mul]

theorem farkas_two_branch_no_strict_exceed (F : OrderedCharZeroField) (w1 w2 b1 b2 vStar : F.R)
    (hw1 : F.lt F.zero w1) (hw2 : F.lt F.zero w2)
    (hw_sum : F.add w1 w2 = F.one)
    (hconv : F.add (F.mul w1 b1) (F.mul w2 b2) = vStar) :
    ¬ (F.lt vStar b1 ∧ F.lt vStar b2) := by
  intro hboth
  rcases hboth with ⟨hb1, hb2⟩
  have h1 : F.lt (F.mul w1 vStar) (F.mul w1 b1) := F.mul_lt_mul_of_pos_left w1 vStar b1 hw1 hb1
  have h2 : F.lt (F.mul w2 vStar) (F.mul w2 b2) := F.mul_lt_mul_of_pos_left w2 vStar b2 hw2 hb2
  have hsum : F.lt (F.add (F.mul w1 vStar) (F.mul w2 vStar))
      (F.add (F.mul w1 b1) (F.mul w2 b2)) := F.add_lt_add _ _ _ _ h1 h2
  rw [farkas_weighted_target F w1 w2 vStar hw_sum, hconv] at hsum
  exact F.lt_irrefl vStar hsum

theorem farkas_two_branch_min_le (F : OrderedCharZeroField)
    (dec : ∀ a b, Decidable (F.lt a b))
    (w1 w2 b1 b2 vStar : F.R)
    (hw1 : F.lt F.zero w1) (hw2 : F.lt F.zero w2)
    (hw_sum : F.add w1 w2 = F.one)
    (hconv : F.add (F.mul w1 b1) (F.mul w2 b2) = vStar) :
    F.le (F.minVal dec b1 b2) vStar := by
  have hno := farkas_two_branch_no_strict_exceed F w1 w2 b1 b2 vStar hw1 hw2 hw_sum hconv
  unfold OrderedCharZeroField.minVal
  match dec b1 b2 with
  | isTrue hlt =>
    rcases F.lt_total b1 vStar with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exact False.elim (hno ⟨h3, F.lt_trans vStar b1 b2 h3 hlt⟩)
  | isFalse hnlt =>
    rcases F.lt_total b2 vStar with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · rcases F.lt_total b1 b2 with hlt | heq | hgt
      · exact False.elim (hnlt hlt)
      · rw [heq] at hno
        exact False.elim (hno ⟨h3, h3⟩)
      · exact False.elim (hno ⟨F.lt_trans vStar b2 b1 h3 hgt, h3⟩)

theorem farkas_two_branch_unique (F : OrderedCharZeroField) (w1 w2 b1 b2 vStar : F.R)
    (hw1 : F.lt F.zero w1) (hw2 : F.lt F.zero w2)
    (hw_sum : F.add w1 w2 = F.one)
    (hconv : F.add (F.mul w1 b1) (F.mul w2 b2) = vStar) :
    (F.le vStar b1 ∧ F.le vStar b2) ↔ (b1 = vStar ∧ b2 = vStar) := by
  constructor
  · intro hle
    rcases hle with ⟨hle1, hle2⟩
    constructor
    · rcases hle1 with hlt1 | heq1
      · have h1 : F.lt (F.mul w1 vStar) (F.mul w1 b1) :=
          F.mul_lt_mul_of_pos_left w1 vStar b1 hw1 hlt1
        have h2 : F.le (F.mul w2 vStar) (F.mul w2 b2) :=
          F.mul_le_mul_of_nonneg_left w2 vStar b2 (Or.inl hw2) hle2
        have hsum : F.lt (F.add (F.mul w1 vStar) (F.mul w2 vStar))
            (F.add (F.mul w1 b1) (F.mul w2 b2)) :=
          F.lt_of_lt_of_le _ (F.add (F.mul w1 b1) (F.mul w2 vStar)) _
            (F.lt_add_right _ _ _ h1) (F.le_add_left _ _ _ h2)
        rw [farkas_weighted_target F w1 w2 vStar hw_sum, hconv] at hsum
        exact False.elim (F.lt_irrefl vStar hsum)
      · exact heq1.symm
    · rcases hle2 with hlt2 | heq2
      · have h1 : F.le (F.mul w1 vStar) (F.mul w1 b1) :=
          F.mul_le_mul_of_nonneg_left w1 vStar b1 (Or.inl hw1) hle1
        have h2 : F.lt (F.mul w2 vStar) (F.mul w2 b2) :=
          F.mul_lt_mul_of_pos_left w2 vStar b2 hw2 hlt2
        have hsum : F.lt (F.add (F.mul w1 vStar) (F.mul w2 vStar))
            (F.add (F.mul w1 b1) (F.mul w2 b2)) :=
          F.lt_of_le_of_lt _ (F.add (F.mul w1 b1) (F.mul w2 vStar)) _
            (F.le_add_right _ _ _ h1) (F.lt_add_left _ _ _ h2)
        rw [farkas_weighted_target F w1 w2 vStar hw_sum, hconv] at hsum
        exact False.elim (F.lt_irrefl vStar hsum)
      · exact heq2.symm
  · intro heq
    rcases heq with ⟨h1, h2⟩
    rw [h1, h2]
    exact ⟨F.le_refl vStar, F.le_refl vStar⟩

-- ==========================================================================
-- Part 2: Exact Silver-Ratio, `CaB_6` Minimax & Volume Identities in `QSqrt2`
-- ==========================================================================

def qsMk (rnum : Int) (rden : Nat) (hr : 0 < rden)
    (inum : Int) (iden : Nat) (hi : 0 < iden) : QSqrt2 :=
  ⟨QRat.mk rnum rden hr, QRat.mk inum iden hi⟩

def qsSqrt2 : QSqrt2 := qsMk 0 1 (by omega) 1 1 (by omega)
def qsSilverR : QSqrt2 := qsMk (-1) 1 (by omega) 1 1 (by omega)
def qsApexC : QSqrt2 := qsMk 2 1 (by omega) (-1) 1 (by omega)
def qsHalf : QSqrt2 := qsMk 1 2 (by omega) 0 1 (by omega)
def qsHalfStar : QSqrt2 := qsMk (-1) 2 (by omega) 1 2 (by omega)
def qsHeightStar : QSqrt2 := qsMk 1 1 (by omega) (-1) 2 (by omega)

theorem qsSqrt2_pos : qSqrt2Field.lt qSqrt2Field.zero qsSqrt2 := by
  right
  constructor
  · change (0 : Int) * 1 < (1 * 1 + 0 * 1) * 1
    omega
  · change ((0 * 1 + 0 * 1) * (0 * 1 + 0 * 1)) * 1 <
      (2 * ((1 * 1 + 0 * 1) * (1 * 1 + 0 * 1))) * 1
    omega

theorem qsSilverR_pos : qSqrt2Field.lt qSqrt2Field.zero qsSilverR := by
  right
  constructor
  · change (0 : Int) * 1 < (1 * 1 + 0 * 1) * 1
    omega
  · change (((-1) * 1 + 0 * 1) * ((-1) * 1 + 0 * 1)) * 1 <
      (2 * ((1 * 1 + 0 * 1) * (1 * 1 + 0 * 1))) * 1
    omega

theorem qsApexC_pos : qSqrt2Field.lt qSqrt2Field.zero qsApexC := by
  left
  constructor
  · change (0 : Int) * 1 < (2 * 1 + 0 * 1) * 1
    omega
  · change (2 * (((-1) * 1 + 0 * 1) * ((-1) * 1 + 0 * 1))) * 1 <
      ((2 * 1 + 0 * 1) * (2 * 1 + 0 * 1)) * 1
    omega

theorem qsApexC_add_silverR : qSqrt2Field.add qsApexC qsSilverR = qSqrt2Field.one := by
  apply eExt qField <;> apply Quot.sound <;> rfl

theorem qsApexC_mul_sqrt2 :
    qSqrt2Field.mul qsApexC qsSqrt2 = qSqrt2Field.mul (qSqrt2Field.ofNat 2) qsSilverR := by
  apply eExt qField <;> apply Quot.sound <;> rfl

theorem qsSilverR_quadratic :
    qSqrt2Field.add (qSqrt2Field.sq qsSilverR) (qSqrt2Field.mul (qSqrt2Field.ofNat 2) qsSilverR) =
      qSqrt2Field.one := by
  apply eExt qField <;> apply Quot.sound <;> rfl

theorem qsOne_add_sqrt2_inv :
    qSqrt2Field.inv (qSqrt2Field.add qSqrt2Field.one qsSqrt2) = qsSilverR := by
  apply eExt qField <;> apply Quot.sound <;> rfl

theorem qsApexC_div_sqrt2 :
    qSqrt2Field.mul qsApexC (qSqrt2Field.inv qsSqrt2) = qsSilverR := by
  apply eExt qField <;> apply Quot.sound <;> rfl

theorem qsHeightStar_eq_half_apexC :
    qsHeightStar = qSqrt2Field.mul qsHalf qsApexC := by
  apply eExt qField <;> apply Quot.sound <;> rfl

theorem qsSilverR_mul_half :
    qSqrt2Field.mul qsSilverR qsHalf = qsHalfStar := by
  apply eExt qField <;> apply Quot.sound <;> rfl

theorem farkas_branch_cancel (F : OrderedCharZeroField) (c r half x sInv : F.R)
    (hc_div : F.mul c sInv = r) :
    F.add (F.mul c (F.mul (F.sub half x) sInv)) (F.mul r x) = F.mul r half := by
  rw [F.mul_comm (F.sub half x) sInv, ← F.mul_assoc c sInv, hc_div,
      F.mul_sub, F.sub_add_cancel]

def cab6Branch1 (x : QSqrt2) : QSqrt2 :=
  qSqrt2Field.mul (qSqrt2Field.sub qsHalf x) (qSqrt2Field.inv qsSqrt2)

theorem cab6_silver_convex_identity (x : QSqrt2) :
    qSqrt2Field.add (qSqrt2Field.mul qsApexC (cab6Branch1 x))
                    (qSqrt2Field.mul qsSilverR x) = qsHalfStar := by
  unfold cab6Branch1
  exact Eq.trans
    (farkas_branch_cancel qSqrt2Field qsApexC qsSilverR qsHalf x (qSqrt2Field.inv qsSqrt2) qsApexC_div_sqrt2)
    qsSilverR_mul_half

theorem cab6_minimax_upper_bound_qsqrt2 (x : QSqrt2) :
    (¬ (qSqrt2Field.lt qsHalfStar (cab6Branch1 x) ∧ qSqrt2Field.lt qsHalfStar x)) ∧
    qSqrt2Field.le (qSqrt2Field.minVal qsDecLt (cab6Branch1 x) x) qsHalfStar :=
  ⟨farkas_two_branch_no_strict_exceed qSqrt2Field qsApexC qsSilverR (cab6Branch1 x) x qsHalfStar
     qsApexC_pos qsSilverR_pos qsApexC_add_silverR (cab6_silver_convex_identity x),
   farkas_two_branch_min_le qSqrt2Field qsDecLt qsApexC qsSilverR (cab6Branch1 x) x qsHalfStar
     qsApexC_pos qsSilverR_pos qsApexC_add_silverR (cab6_silver_convex_identity x)⟩

theorem cab6_minimax_unique_qsqrt2 (x : QSqrt2) :
    (qSqrt2Field.le qsHalfStar (cab6Branch1 x) ∧ qSqrt2Field.le qsHalfStar x) ↔ x = qsHalfStar := by
  have huniq := farkas_two_branch_unique qSqrt2Field qsApexC qsSilverR (cab6Branch1 x) x qsHalfStar
    qsApexC_pos qsSilverR_pos qsApexC_add_silverR (cab6_silver_convex_identity x)
  constructor
  · intro h
    exact (huniq.mp h).2
  · intro hx
    rw [hx]
    have hb1 : cab6Branch1 qsHalfStar = qsHalfStar := by
      unfold cab6Branch1
      apply eExt qField <;> apply Quot.sound <;> rfl
    rw [hb1]
    exact ⟨qSqrt2Field.le_refl qsHalfStar, qSqrt2Field.le_refl qsHalfStar⟩

theorem cab6_volume_poly_qsqrt2 :
    qSqrt2Field.mul (qsMk 4 3 (by omega) 0 1 (by omega))
      (qSqrt2Field.add (qsMk 1 8 (by omega) 0 1 (by omega))
        (qSqrt2Field.mul (qsMk 6 1 (by omega) 0 1 (by omega))
          (qSqrt2Field.mul (qSqrt2Field.mul qsHalfStar qsHalfStar) qsHalfStar))) =
      qsMk (-41) 6 (by omega) 5 1 (by omega) := by
  apply eExt qField <;> apply Quot.sound <;> rfl

theorem fcc_window_identity_qsqrt2 :
    qSqrt2Field.mul (qsMk (-7) 1 (by omega) 5 1 (by omega))
                    (qsMk 10 1 (by omega) 7 1 (by omega)) = qsSqrt2 := by
  apply eExt qField <;> apply Quot.sound <;> rfl

-- ==========================================================================
-- Part 3: Polytope Chebyshev Incentre Maximin Margin & SAE Dead-Zone Splitting
-- ==========================================================================

def polytopeSlack (F : OrderedCharZeroField) (d : Nat)
    (normals : Fin m → Fin d → F.R) (offsets : Fin m → F.R)
    (x : Fin d → F.R) (k : Fin m) : F.R :=
  F.add (dotProd F d (normals k) x) (offsets k)

theorem weighted_normal_dotProd_zero (F : OrderedCharZeroField) (m d : Nat)
    (w : Fin m → F.R) (normals : Fin m → Fin d → F.R)
    (hbal : ∀ j : Fin d, finSum F m (fun k => F.mul (w k) (normals k j)) = F.zero)
    (x : Fin d → F.R) :
    finSum F m (fun k => F.mul (w k) (dotProd F d (normals k) x)) = F.zero := by
  have hexp : (fun k => F.mul (w k) (dotProd F d (normals k) x)) =
      (fun k => finSum F d (fun j => F.mul (F.mul (w k) (normals k j)) (x j))) := by
    funext k
    unfold dotProd
    rw [← finSum_smul]
    exact finSum_congr F d _ _ (fun j => (F.mul_assoc (w k) (normals k j) (x j)).symm)
  rw [hexp, finSum_swap]
  have hcol : (fun j => finSum F m (fun k => F.mul (F.mul (w k) (normals k j)) (x j))) =
      (fun _ => F.zero) := by
    funext j
    rw [finSum_smul_right, hbal j, F.zero_mul]
  rw [hcol, finSum_zero]

theorem chebyshev_farkas_equilibrium_identity (F : OrderedCharZeroField) (m d : Nat)
    (w : Fin m → F.R) (normals : Fin m → Fin d → F.R) (offsets : Fin m → F.R)
    (pStar : Fin d → F.R) (rStar : F.R)
    (hw_sum : finSum F m w = F.one)
    (hbal : ∀ j : Fin d, finSum F m (fun k => F.mul (w k) (normals k j)) = F.zero)
    (hpStar : ∀ k : Fin m, polytopeSlack F d normals offsets pStar k = rStar)
    (x : Fin d → F.R) :
    finSum F m (fun k => F.mul (w k) (polytopeSlack F d normals offsets x k)) = rStar := by
  have hsplit : ∀ y : Fin d → F.R,
      finSum F m (fun k => F.mul (w k) (polytopeSlack F d normals offsets y k)) =
      finSum F m (fun k => F.mul (w k) (offsets k)) := by
    intro y
    have hpt : (fun k => F.mul (w k) (polytopeSlack F d normals offsets y k)) =
        (fun k => F.add (F.mul (w k) (dotProd F d (normals k) y)) (F.mul (w k) (offsets k))) := by
      funext k
      exact F.left_distrib (w k) _ _
    rw [hpt, finSum_add, weighted_normal_dotProd_zero F m d w normals hbal y, F.zero_add]
  rw [hsplit x, ← hsplit pStar]
  have hconst : (fun k => F.mul (w k) (polytopeSlack F d normals offsets pStar k)) =
      (fun k => F.mul (w k) rStar) := by
    funext k
    rw [hpStar k]
  rw [hconst, finSum_smul_right, hw_sum, F.one_mul]

theorem chebyshev_incentre_maximin_optimality (F : OrderedCharZeroField) (m d : Nat)
    (hm : 0 < m)
    (w : Fin m → F.R) (normals : Fin m → Fin d → F.R) (offsets : Fin m → F.R)
    (pStar : Fin d → F.R) (rStar : F.R)
    (hw_pos : ∀ k : Fin m, F.lt F.zero (w k))
    (hw_sum : finSum F m w = F.one)
    (hbal : ∀ j : Fin d, finSum F m (fun k => F.mul (w k) (normals k j)) = F.zero)
    (hpStar : ∀ k : Fin m, polytopeSlack F d normals offsets pStar k = rStar)
    (x : Fin d → F.R) :
    ¬ (∀ k : Fin m, F.lt rStar (polytopeSlack F d normals offsets x k)) := by
  intro hall
  have hdiff_pos : ∀ k : Fin m,
      F.lt F.zero (F.mul (w k) (F.sub (polytopeSlack F d normals offsets x k) rStar)) :=
    fun k => F.lt_mul_pos (w k) _ (hw_pos k) (F.sub_pos_of_lt _ _ (hall k))
  have hsum_pos : F.lt F.zero
      (finSum F m (fun k => F.mul (w k) (F.sub (polytopeSlack F d normals offsets x k) rStar))) :=
    finSum_pos_of_nonneg_of_pos F m _ (fun k => Or.inl (hdiff_pos k)) ⟨0, hm⟩ (hdiff_pos ⟨0, hm⟩)
  have hsum_zero :
      finSum F m (fun k => F.mul (w k) (F.sub (polytopeSlack F d normals offsets x k) rStar)) =
      F.zero := by
    have hpt : (fun k => F.mul (w k) (F.sub (polytopeSlack F d normals offsets x k) rStar)) =
        (fun k => F.sub (F.mul (w k) (polytopeSlack F d normals offsets x k)) (F.mul (w k) rStar)) := by
      funext k
      exact F.mul_sub (w k) _ _
    rw [hpt, finSum_sub,
        chebyshev_farkas_equilibrium_identity F m d w normals offsets pStar rStar hw_sum hbal hpStar x,
        finSum_smul_right, hw_sum, F.one_mul, F.sub_self]
  rw [hsum_zero] at hsum_pos
  exact F.lt_irrefl F.zero hsum_pos

def reluF (F : OrderedCharZeroField) (dec : ∀ a b, Decidable (F.lt a b)) (x : F.R) : F.R :=
  if _ : F.lt F.zero x then x else F.zero

theorem reluF_of_nonpos (F : OrderedCharZeroField) (dec : ∀ a b, Decidable (F.lt a b))
    (x : F.R) (hx : F.le x F.zero) : reluF F dec x = F.zero := by
  unfold reluF
  match dec F.zero x with
  | isTrue hpos => exact False.elim (F.not_lt_of_le x F.zero hx hpos)
  | isFalse _ => rfl

theorem reluF_of_pos (F : OrderedCharZeroField) (dec : ∀ a b, Decidable (F.lt a b))
    (x : F.R) (hx : F.lt F.zero x) : reluF F dec x = x := by
  unfold reluF
  match dec F.zero x with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn hx)

def saeRecon (F : OrderedCharZeroField) (dec : ∀ a b, Decidable (F.lt a b))
    (d m : Nat) (encW : Fin m → Fin d → F.R) (encB : Fin m → F.R)
    (decD : Fin m → Fin d → F.R) (bDec x : Fin d → F.R) : Fin d → F.R :=
  fun i => F.add (bDec i)
    (finSum F m (fun j =>
      F.mul (reluF F dec (F.add (dotProd F d (encW j) (fun t => F.sub (x t) (bDec t))) (encB j)))
            (decD j i)))

theorem sae_deadzone_antipodal_collapse (F : OrderedCharZeroField)
    (dec : ∀ a b, Decidable (F.lt a b))
    (d m : Nat) (encW : Fin m → Fin d → F.R) (encB : Fin m → F.R)
    (decD : Fin m → Fin d → F.R) (bDec delta : Fin d → F.R)
    (hplus : ∀ j : Fin m, F.le (F.add (dotProd F d (encW j) delta) (encB j)) F.zero)
    (hminus : ∀ j : Fin m, F.le (F.add (dotProd F d (encW j) (fun t => F.neg (delta t))) (encB j)) F.zero) :
    saeRecon F dec d m encW encB decD bDec (fun t => F.add (bDec t) (delta t)) = bDec ∧
    saeRecon F dec d m encW encB decD bDec (fun t => F.sub (bDec t) (delta t)) = bDec := by
  have hdiff_p : (fun t => F.sub (F.add (bDec t) (delta t)) (bDec t)) = delta := by
    funext t
    unfold OrderedCharZeroField.sub
    rw [F.add_comm (bDec t) (delta t), F.add_assoc, F.add_neg, F.add_zero]
  have hdiff_m : (fun t => F.sub (F.sub (bDec t) (delta t)) (bDec t)) = (fun t => F.neg (delta t)) := by
    funext t
    unfold OrderedCharZeroField.sub
    rw [F.add_comm (bDec t) (F.neg (delta t)), F.add_assoc, F.add_neg, F.add_zero]
  constructor
  · funext i
    unfold saeRecon
    rw [hdiff_p]
    have hz : (fun j => F.mul (reluF F dec (F.add (dotProd F d (encW j) delta) (encB j))) (decD j i)) =
        (fun _ => F.zero) := by
      funext j
      rw [reluF_of_nonpos F dec _ (hplus j), F.zero_mul]
    rw [hz, finSum_zero, F.add_zero]
  · funext i
    unfold saeRecon
    rw [hdiff_m]
    have hz : (fun j => F.mul (reluF F dec (F.add (dotProd F d (encW j) (fun t => F.neg (delta t))) (encB j))) (decD j i)) =
        (fun _ => F.zero) := by
      funext j
      rw [reluF_of_nonpos F dec _ (hminus j), F.zero_mul]
    rw [hz, finSum_zero, F.add_zero]

def incentreBisectorPair (F : OrderedCharZeroField) (dec : ∀ a b, Decidable (F.lt a b))
    (d : Nat) (u bDec x : Fin d → F.R) : F.R × F.R :=
  (reluF F dec (dotProd F d u (fun t => F.sub (x t) (bDec t))),
   reluF F dec (F.neg (dotProd F d u (fun t => F.sub (x t) (bDec t)))))

theorem incentre_bisector_splits_deadzone (F : OrderedCharZeroField)
    (dec : ∀ a b, Decidable (F.lt a b))
    (d : Nat) (u bDec delta : Fin d → F.R)
    (hpos : F.lt F.zero (dotProd F d u delta)) :
    incentreBisectorPair F dec d u bDec (fun t => F.add (bDec t) (delta t)) = (dotProd F d u delta, F.zero) ∧
    incentreBisectorPair F dec d u bDec (fun t => F.sub (bDec t) (delta t)) = (F.zero, dotProd F d u delta) ∧
    incentreBisectorPair F dec d u bDec (fun t => F.add (bDec t) (delta t)) ≠
      incentreBisectorPair F dec d u bDec (fun t => F.sub (bDec t) (delta t)) := by
  let xPlus := fun t => F.add (bDec t) (delta t)
  let xMinus := fun t => F.sub (bDec t) (delta t)
  change incentreBisectorPair F dec d u bDec xPlus = (dotProd F d u delta, F.zero) ∧
    incentreBisectorPair F dec d u bDec xMinus = (F.zero, dotProd F d u delta) ∧
    incentreBisectorPair F dec d u bDec xPlus ≠ incentreBisectorPair F dec d u bDec xMinus
  have hdiff_p : (fun t => F.sub (xPlus t) (bDec t)) = delta := by
    funext t
    change F.add (F.add (bDec t) (delta t)) (F.neg (bDec t)) = delta t
    rw [F.add_comm (bDec t) (delta t), F.add_assoc, F.add_neg, F.add_zero]
  have hdiff_m : (fun t => F.sub (xMinus t) (bDec t)) = (fun t => F.neg (delta t)) := by
    funext t
    change F.add (F.add (bDec t) (F.neg (delta t))) (F.neg (bDec t)) = F.neg (delta t)
    rw [F.add_comm (bDec t) (F.neg (delta t)), F.add_assoc, F.add_neg, F.add_zero]
  have hdot_neg : dotProd F d u (fun t => F.neg (delta t)) = F.neg (dotProd F d u delta) := by
    unfold dotProd
    have hpt : (fun i => F.mul (u i) (F.neg (delta i))) =
        (fun i => F.neg (F.mul (u i) (delta i))) := by
      funext i
      exact F.mul_neg (u i) (delta i)
    rw [hpt, finSum_neg]
  have hneg_le : F.le (F.neg (dotProd F d u delta)) F.zero :=
    Or.inl (F.neg_lt_zero_of_pos _ hpos)
  have hp : incentreBisectorPair F dec d u bDec xPlus = (dotProd F d u delta, F.zero) := by
    unfold incentreBisectorPair
    rw [hdiff_p, reluF_of_pos F dec _ hpos, reluF_of_nonpos F dec _ hneg_le]
  have hm : incentreBisectorPair F dec d u bDec xMinus = (F.zero, dotProd F d u delta) := by
    unfold incentreBisectorPair
    rw [hdiff_m, hdot_neg, F.neg_neg, reluF_of_nonpos F dec _ hneg_le, reluF_of_pos F dec _ hpos]
  refine ⟨hp, hm, ?_⟩
  intro heq
  rw [hp, hm] at heq
  have h0 : dotProd F d u delta = F.zero := congrArg Prod.fst heq
  exact F.ne_zero_of_pos _ hpos h0

end SilverPolytope
