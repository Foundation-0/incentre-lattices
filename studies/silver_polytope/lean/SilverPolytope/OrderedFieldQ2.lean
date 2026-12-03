-- SPDX-License-Identifier: Apache-2.0
-- Constructive Irrationality of `sqrt(2)` and Ordered Quadratic Field `ExtSqrt2` / `QSqrt2`
-- (`0` Mathlib, `0` Classical.choice, `0` sorryAx).

import SilverPolytope.FieldQ

namespace SilverPolytope

-- ==========================================================================
-- Part 1: Constructive 2-Adic Fuel Descent Proving `2` Is Nonsquare in `QRat`
-- ==========================================================================

theorem nat_even_of_sq_even (n : Nat) (h : (n * n) % 2 = 0) : n % 2 = 0 := by
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · exact h0
  · obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    have hexp : (2 * m + 1) * (2 * m + 1) = 2 * (2 * (m * m) + 2 * m) + 1 := by
      rw [Nat.add_mul (2 * m) 1 (2 * m + 1), Nat.mul_add (2 * m) (2 * m) 1,
          Nat.one_mul, Nat.mul_one, Nat.mul_assoc 2 m (2 * m), Nat.mul_left_comm m 2 m]
      omega
    rw [hm, hexp] at h
    omega

theorem nat_sq_eq_two_sq_zero_aux :
    (fuel a b : Nat) → a + b ≤ fuel → a * a = 2 * (b * b) → a = 0 ∧ b = 0
  | 0, a, b, hfuel, _ => by constructor <;> omega
  | fuel + 1, 0, b, _, hsq => by
    cases b with
    | zero => exact ⟨rfl, rfl⟩
    | succ m =>
      have hpos : 0 < 2 * ((m + 1) * (m + 1)) := by
        have hm1 : 0 < m + 1 := by omega
        exact Nat.mul_pos (by omega) (Nat.mul_pos hm1 hm1)
      omega
  | fuel + 1, k + 1, b, hfuel, hsq => by
    have heven_sq : ((k + 1) * (k + 1)) % 2 = 0 := by
      rw [hsq]
      omega
    have heven : (k + 1) % 2 = 0 := nat_even_of_sq_even (k + 1) heven_sq
    obtain ⟨a1, ha1⟩ : ∃ a1, k + 1 = 2 * a1 := ⟨(k + 1) / 2, by omega⟩
    have h4 : (2 * a1) * (2 * a1) = 2 * (2 * (a1 * a1)) := by
      rw [Nat.mul_assoc 2 a1 (2 * a1), Nat.mul_left_comm a1 2 a1]
    rw [ha1, h4] at hsq
    have hb_sq : b * b = 2 * (a1 * a1) :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hsq.symm
    have hnext : b + a1 ≤ fuel := by omega
    have ih := nat_sq_eq_two_sq_zero_aux fuel b a1 hnext hb_sq
    constructor <;> omega

theorem nat_sq_eq_two_sq_zero (a b : Nat) (h : a * a = 2 * (b * b)) : a = 0 ∧ b = 0 :=
  nat_sq_eq_two_sq_zero_aux (a + b) a b (Nat.le_refl (a + b)) h

theorem int_sq_eq_natAbs_sq (x : Int) : x * x = Int.ofNat (x.natAbs * x.natAbs) := by
  cases x with
  | ofNat n => rfl
  | negSucc n =>
    change Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1))
    have hns : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
    rw [hns, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rfl

theorem int_eq_zero_of_natAbs_eq_zero (x : Int) (h : x.natAbs = 0) : x = 0 := by
  cases x with
  | ofNat n =>
    change n = 0 at h
    rw [h]
    rfl
  | negSucc n =>
    change n + 1 = 0 at h
    omega

theorem int_sq_eq_two_sq_zero (a b : Int) (h : a * a = 2 * (b * b)) : a = 0 ∧ b = 0 := by
  rw [int_sq_eq_natAbs_sq a, int_sq_eq_natAbs_sq b] at h
  have h2 : (2 : Int) * Int.ofNat (b.natAbs * b.natAbs) = Int.ofNat (2 * (b.natAbs * b.natAbs)) := rfl
  rw [h2] at h
  have hnat : a.natAbs * a.natAbs = 2 * (b.natAbs * b.natAbs) := Int.ofNat.inj h
  rcases nat_sq_eq_two_sq_zero a.natAbs b.natAbs hnat with ⟨ha, hb⟩
  exact ⟨int_eq_zero_of_natAbs_eq_zero a ha, int_eq_zero_of_natAbs_eq_zero b hb⟩

def HasNonSquare2 (F : OrderedCharZeroField) : Prop :=
  ∀ a b : F.R, F.sq a = F.mul (F.ofNat 2) (F.sq b) → a = F.zero ∧ b = F.zero

theorem qField_hasNonSquare2 : HasNonSquare2 qField := by
  intro x y h
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      have h2 : qField.ofNat 2 = QRat.mk 2 1 (by omega) := rfl
      rw [h2] at h
      have heqv := qrat_exact
        (QFrac.mul a a)
        (QFrac.mul ⟨2, 1, by omega⟩ (QFrac.mul b b))
        h
      change (a.num * a.num) * Int.ofNat (1 * (b.den * b.den)) =
        (2 * (b.num * b.num)) * Int.ofNat (a.den * a.den) at heqv
      rw [Nat.one_mul, QFrac.ofNat_mul_eq, QFrac.ofNat_mul_eq] at heqv
      have hsq_int : ∀ u v : Int, (u * u) * (v * v) = (u * v) * (u * v) := by
        intro u v
        rw [Int.mul_assoc u u (v * v), ← Int.mul_assoc u v v,
            Int.mul_comm (u * v) v, ← Int.mul_assoc u v (u * v)]
      have hL : (a.num * a.num) * (Int.ofNat b.den * Int.ofNat b.den) =
          (a.num * Int.ofNat b.den) * (a.num * Int.ofNat b.den) :=
        hsq_int a.num (Int.ofNat b.den)
      have hR : (2 * (b.num * b.num)) * (Int.ofNat a.den * Int.ofNat a.den) =
          2 * ((b.num * Int.ofNat a.den) * (b.num * Int.ofNat a.den)) := by
        rw [Int.mul_assoc 2 (b.num * b.num)]
        exact congrArg (fun u => 2 * u) (hsq_int b.num (Int.ofNat a.den))
      rw [hL, hR] at heqv
      rcases int_sq_eq_two_sq_zero (a.num * Int.ofNat b.den) (b.num * Int.ofNat a.den) heqv with ⟨hu, hv⟩
      have hanum : a.num = 0 := by
        rcases Int.mul_eq_zero.mp hu with h0 | hden0
        · exact h0
        · exact False.elim (QFrac.den_int_ne_zero b hden0)
      have hbnum : b.num = 0 := by
        rcases Int.mul_eq_zero.mp hv with h0 | hden0
        · exact h0
        · exact False.elim (QFrac.den_int_ne_zero a hden0)
      constructor
      · apply Quot.sound
        change a.num * 1 = 0 * Int.ofNat a.den
        rw [hanum]
        omega
      · apply Quot.sound
        change b.num * 1 = 0 * Int.ofNat b.den
        rw [hbnum]
        omega

theorem qRat_sq_ne_two (q : QRat) : qField.sq q ≠ qField.ofNat 2 := by
  intro h
  have h1 : qField.sq q = qField.mul (qField.ofNat 2) (qField.sq qField.one) := by
    unfold OrderedCharZeroField.sq
    rw [qField.mul_one, qField.mul_one]
    exact h
  rcases qField_hasNonSquare2 q qField.one h1 with ⟨_, hone⟩
  exact qField.ne_zero_of_pos qField.one qField.zero_lt_one hone

-- ==========================================================================
-- Part 2: Quadratic Extension `ExtSqrt2 F` (`re + im * sqrt(2)`) & Norm Algebra
-- ==========================================================================

structure ExtSqrt2 (F : OrderedCharZeroField) where
  re : F.R
  im : F.R

def eZero (F : OrderedCharZeroField) : ExtSqrt2 F := ⟨F.zero, F.zero⟩
def eOne (F : OrderedCharZeroField) : ExtSqrt2 F := ⟨F.one, F.zero⟩
def eSqrt2 (F : OrderedCharZeroField) : ExtSqrt2 F := ⟨F.zero, F.one⟩
def eOfF (F : OrderedCharZeroField) (a : F.R) : ExtSqrt2 F := ⟨a, F.zero⟩

def eAdd (F : OrderedCharZeroField) (x y : ExtSqrt2 F) : ExtSqrt2 F :=
  ⟨F.add x.re y.re, F.add x.im y.im⟩

def eNeg (F : OrderedCharZeroField) (x : ExtSqrt2 F) : ExtSqrt2 F :=
  ⟨F.neg x.re, F.neg x.im⟩

def eSub (F : OrderedCharZeroField) (x y : ExtSqrt2 F) : ExtSqrt2 F :=
  eAdd F x (eNeg F y)

def eScaleF (F : OrderedCharZeroField) (c : F.R) (x : ExtSqrt2 F) : ExtSqrt2 F :=
  ⟨F.mul c x.re, F.mul c x.im⟩

def eMul (F : OrderedCharZeroField) (x y : ExtSqrt2 F) : ExtSqrt2 F :=
  ⟨F.add (F.mul x.re y.re) (F.mul (F.ofNat 2) (F.mul x.im y.im)),
   F.add (F.mul x.re y.im) (F.mul x.im y.re)⟩

def eConj (F : OrderedCharZeroField) (x : ExtSqrt2 F) : ExtSqrt2 F :=
  ⟨x.re, F.neg x.im⟩

def eNorm (F : OrderedCharZeroField) (x : ExtSqrt2 F) : F.R :=
  F.sub (F.sq x.re) (F.mul (F.ofNat 2) (F.sq x.im))

def eInv (F : OrderedCharZeroField) (x : ExtSqrt2 F) : ExtSqrt2 F :=
  eScaleF F (F.inv (eNorm F x)) (eConj F x)

theorem eExt (F : OrderedCharZeroField) (x y : ExtSqrt2 F)
    (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x
  cases y
  cases hre
  cases him
  rfl

theorem eAdd_comm (F : OrderedCharZeroField) (x y : ExtSqrt2 F) :
    eAdd F x y = eAdd F y x :=
  eExt F _ _ (F.add_comm x.re y.re) (F.add_comm x.im y.im)

theorem eAdd_assoc (F : OrderedCharZeroField) (x y z : ExtSqrt2 F) :
    eAdd F (eAdd F x y) z = eAdd F x (eAdd F y z) :=
  eExt F _ _ (F.add_assoc x.re y.re z.re) (F.add_assoc x.im y.im z.im)

theorem eZero_add (F : OrderedCharZeroField) (x : ExtSqrt2 F) :
    eAdd F (eZero F) x = x :=
  eExt F _ _ (F.zero_add x.re) (F.zero_add x.im)

theorem eAdd_neg (F : OrderedCharZeroField) (x : ExtSqrt2 F) :
    eAdd F x (eNeg F x) = eZero F :=
  eExt F _ _ (F.add_neg x.re) (F.add_neg x.im)

theorem eMul_comm (F : OrderedCharZeroField) (x y : ExtSqrt2 F) :
    eMul F x y = eMul F y x := by
  apply eExt
  · change F.add (F.mul x.re y.re) (F.mul (F.ofNat 2) (F.mul x.im y.im)) =
           F.add (F.mul y.re x.re) (F.mul (F.ofNat 2) (F.mul y.im x.im))
    rw [F.mul_comm x.re y.re, F.mul_comm x.im y.im]
  · change F.add (F.mul x.re y.im) (F.mul x.im y.re) =
           F.add (F.mul y.re x.im) (F.mul y.im x.re)
    rw [F.mul_comm x.re y.im, F.mul_comm x.im y.re, F.add_comm]

theorem eOne_mul (F : OrderedCharZeroField) (x : ExtSqrt2 F) :
    eMul F (eOne F) x = x := by
  apply eExt
  · change F.add (F.mul F.one x.re) (F.mul (F.ofNat 2) (F.mul F.zero x.im)) = x.re
    rw [F.one_mul, F.zero_mul, F.mul_zero, F.add_zero]
  · change F.add (F.mul F.one x.im) (F.mul F.zero x.re) = x.im
    rw [F.one_mul, F.zero_mul, F.add_zero]

theorem eLeft_distrib (F : OrderedCharZeroField) (x y z : ExtSqrt2 F) :
    eMul F x (eAdd F y z) = eAdd F (eMul F x y) (eMul F x z) := by
  apply eExt
  · change F.add (F.mul x.re (F.add y.re z.re)) (F.mul (F.ofNat 2) (F.mul x.im (F.add y.im z.im))) =
           F.add (F.add (F.mul x.re y.re) (F.mul (F.ofNat 2) (F.mul x.im y.im)))
                 (F.add (F.mul x.re z.re) (F.mul (F.ofNat 2) (F.mul x.im z.im)))
    rw [F.left_distrib, F.left_distrib, F.left_distrib]
    rw [F.add_assoc, ← F.add_assoc (F.mul x.re z.re) (F.mul (F.ofNat 2) (F.mul x.im y.im)),
        F.add_comm (F.mul x.re z.re) (F.mul (F.ofNat 2) (F.mul x.im y.im)),
        F.add_assoc (F.mul (F.ofNat 2) (F.mul x.im y.im)), ← F.add_assoc]
  · change F.add (F.mul x.re (F.add y.im z.im)) (F.mul x.im (F.add y.re z.re)) =
           F.add (F.add (F.mul x.re y.im) (F.mul x.im y.re))
                 (F.add (F.mul x.re z.im) (F.mul x.im z.re))
    rw [F.left_distrib, F.left_distrib]
    rw [F.add_assoc, ← F.add_assoc (F.mul x.re z.im) (F.mul x.im y.re),
        F.add_comm (F.mul x.re z.im) (F.mul x.im y.re),
        F.add_assoc (F.mul x.im y.re), ← F.add_assoc]

theorem eMul_assoc (F : OrderedCharZeroField) (x y z : ExtSqrt2 F) :
    eMul F (eMul F x y) z = eMul F x (eMul F y z) := by
  apply eExt
  · change F.add (F.mul (F.add (F.mul x.re y.re) (F.mul (F.ofNat 2) (F.mul x.im y.im))) z.re)
                 (F.mul (F.ofNat 2) (F.mul (F.add (F.mul x.re y.im) (F.mul x.im y.re)) z.im)) =
           F.add (F.mul x.re (F.add (F.mul y.re z.re) (F.mul (F.ofNat 2) (F.mul y.im z.im))))
                 (F.mul (F.ofNat 2) (F.mul x.im (F.add (F.mul y.re z.im) (F.mul y.im z.re))))
    rw [F.right_distrib, F.right_distrib, F.left_distrib, F.left_distrib,
        F.left_distrib, F.left_distrib]
    have t1 : F.mul (F.mul x.re y.re) z.re = F.mul x.re (F.mul y.re z.re) :=
      F.mul_assoc x.re y.re z.re
    have t2 : F.mul (F.mul (F.ofNat 2) (F.mul x.im y.im)) z.re
            = F.mul (F.ofNat 2) (F.mul x.im (F.mul y.im z.re)) := by
      rw [F.mul_assoc, F.mul_assoc]
    have t3 : F.mul (F.ofNat 2) (F.mul (F.mul x.re y.im) z.im)
            = F.mul x.re (F.mul (F.ofNat 2) (F.mul y.im z.im)) := by
      rw [F.mul_assoc x.re y.im z.im, ← F.mul_assoc (F.ofNat 2) x.re,
          F.mul_comm (F.ofNat 2) x.re, F.mul_assoc]
    have t4 : F.mul (F.ofNat 2) (F.mul (F.mul x.im y.re) z.im)
            = F.mul (F.ofNat 2) (F.mul x.im (F.mul y.re z.im)) := by
      rw [F.mul_assoc x.im y.re z.im]
    rw [t1, t2, t3, t4]
    rw [F.add_assoc, ← F.add_assoc (F.mul (F.ofNat 2) (F.mul x.im (F.mul y.im z.re))),
        F.add_comm (F.mul (F.ofNat 2) (F.mul x.im (F.mul y.im z.re))) (F.mul x.re (F.mul (F.ofNat 2) (F.mul y.im z.im))),
        F.add_assoc (F.mul x.re (F.mul (F.ofNat 2) (F.mul y.im z.im))),
        F.add_comm (F.mul (F.ofNat 2) (F.mul x.im (F.mul y.im z.re))),
        ← F.add_assoc]
  · change F.add (F.mul (F.add (F.mul x.re y.re) (F.mul (F.ofNat 2) (F.mul x.im y.im))) z.im)
                 (F.mul (F.add (F.mul x.re y.im) (F.mul x.im y.re)) z.re) =
           F.add (F.mul x.re (F.add (F.mul y.re z.im) (F.mul y.im z.re)))
                 (F.mul x.im (F.add (F.mul y.re z.re) (F.mul (F.ofNat 2) (F.mul y.im z.im))))
    rw [F.right_distrib, F.right_distrib, F.left_distrib, F.left_distrib]
    have s1 : F.mul (F.mul x.re y.re) z.im = F.mul x.re (F.mul y.re z.im) :=
      F.mul_assoc x.re y.re z.im
    have s2 : F.mul (F.mul (F.ofNat 2) (F.mul x.im y.im)) z.im
            = F.mul x.im (F.mul (F.ofNat 2) (F.mul y.im z.im)) := by
      rw [F.mul_assoc (F.ofNat 2) (F.mul x.im y.im) z.im, F.mul_assoc x.im y.im z.im,
          ← F.mul_assoc (F.ofNat 2) x.im, F.mul_comm (F.ofNat 2) x.im, F.mul_assoc]
    have s3 : F.mul (F.mul x.re y.im) z.re = F.mul x.re (F.mul y.im z.re) :=
      F.mul_assoc x.re y.im z.re
    have s4 : F.mul (F.mul x.im y.re) z.re = F.mul x.im (F.mul y.re z.re) :=
      F.mul_assoc x.im y.re z.re
    rw [s1, s2, s3, s4]
    rw [F.add_assoc, ← F.add_assoc (F.mul x.im (F.mul (F.ofNat 2) (F.mul y.im z.im))),
        F.add_comm (F.mul x.im (F.mul (F.ofNat 2) (F.mul y.im z.im))) (F.mul x.re (F.mul y.im z.re)),
        F.add_assoc (F.mul x.re (F.mul y.im z.re)),
        F.add_comm (F.mul x.im (F.mul (F.ofNat 2) (F.mul y.im z.im))),
        ← F.add_assoc]

theorem eMul_scaleF_right (F : OrderedCharZeroField) (x y : ExtSqrt2 F) (c : F.R) :
    eMul F x (eScaleF F c y) = eScaleF F c (eMul F x y) := by
  apply eExt
  · change F.add (F.mul x.re (F.mul c y.re)) (F.mul (F.ofNat 2) (F.mul x.im (F.mul c y.im))) =
           F.mul c (F.add (F.mul x.re y.re) (F.mul (F.ofNat 2) (F.mul x.im y.im)))
    rw [F.left_distrib]
    have h1 : F.mul x.re (F.mul c y.re) = F.mul c (F.mul x.re y.re) := by
      rw [← F.mul_assoc, F.mul_comm x.re c, F.mul_assoc]
    have h2 : F.mul (F.ofNat 2) (F.mul x.im (F.mul c y.im)) =
        F.mul c (F.mul (F.ofNat 2) (F.mul x.im y.im)) := by
      rw [← F.mul_assoc x.im c y.im, F.mul_comm x.im c, F.mul_assoc c x.im y.im,
          ← F.mul_assoc (F.ofNat 2) c, F.mul_comm (F.ofNat 2) c, F.mul_assoc]
    rw [h1, h2]
  · change F.add (F.mul x.re (F.mul c y.im)) (F.mul x.im (F.mul c y.re)) =
           F.mul c (F.add (F.mul x.re y.im) (F.mul x.im y.re))
    rw [F.left_distrib]
    have h1 : F.mul x.re (F.mul c y.im) = F.mul c (F.mul x.re y.im) := by
      rw [← F.mul_assoc, F.mul_comm x.re c, F.mul_assoc]
    have h2 : F.mul x.im (F.mul c y.re) = F.mul c (F.mul x.im y.re) := by
      rw [← F.mul_assoc, F.mul_comm x.im c, F.mul_assoc]
    rw [h1, h2]

theorem eMul_conj (F : OrderedCharZeroField) (x : ExtSqrt2 F) :
    eMul F x (eConj F x) = eOfF F (eNorm F x) := by
  apply eExt
  · change F.add (F.mul x.re x.re) (F.mul (F.ofNat 2) (F.mul x.im (F.neg x.im))) =
           F.sub (F.sq x.re) (F.mul (F.ofNat 2) (F.sq x.im))
    unfold OrderedCharZeroField.sub OrderedCharZeroField.sq
    rw [F.mul_neg, F.mul_neg]
  · change F.add (F.mul x.re (F.neg x.im)) (F.mul x.im x.re) = F.zero
    rw [F.mul_neg, F.mul_comm x.im x.re, F.neg_add]

theorem eConj_mul (F : OrderedCharZeroField) (x y : ExtSqrt2 F) :
    eConj F (eMul F x y) = eMul F (eConj F x) (eConj F y) := by
  apply eExt
  · change F.add (F.mul x.re y.re) (F.mul (F.ofNat 2) (F.mul x.im y.im)) =
           F.add (F.mul x.re y.re) (F.mul (F.ofNat 2) (F.mul (F.neg x.im) (F.neg y.im)))
    rw [F.neg_mul_neg]
  · change F.neg (F.add (F.mul x.re y.im) (F.mul x.im y.re)) =
           F.add (F.mul x.re (F.neg y.im)) (F.mul (F.neg x.im) y.re)
    rw [F.neg_add_distrib, F.mul_neg, F.neg_mul]

theorem eOfF_mul (F : OrderedCharZeroField) (a b : F.R) :
    eMul F (eOfF F a) (eOfF F b) = eOfF F (F.mul a b) := by
  apply eExt
  · change F.add (F.mul a b) (F.mul (F.ofNat 2) (F.mul F.zero F.zero)) = F.mul a b
    rw [F.zero_mul, F.mul_zero, F.add_zero]
  · change F.add (F.mul a F.zero) (F.mul F.zero b) = F.zero
    rw [F.mul_zero, F.zero_mul, F.add_zero]

theorem eNorm_mul (F : OrderedCharZeroField) (x y : ExtSqrt2 F) :
    eNorm F (eMul F x y) = F.mul (eNorm F x) (eNorm F y) := by
  have hL : eOfF F (eNorm F (eMul F x y)) = eMul F (eMul F x y) (eConj F (eMul F x y)) :=
    (eMul_conj F (eMul F x y)).symm
  have hR : eMul F (eMul F x y) (eConj F (eMul F x y)) =
      eOfF F (F.mul (eNorm F x) (eNorm F y)) := by
    rw [eConj_mul, eMul_assoc F x y (eMul F (eConj F x) (eConj F y)),
        ← eMul_assoc F y (eConj F x) (eConj F y), eMul_comm F y (eConj F x),
        eMul_assoc F (eConj F x) y (eConj F y), eMul_conj F y,
        ← eMul_assoc F x (eConj F x), eMul_conj F x, eOfF_mul]
  have heq : eOfF F (eNorm F (eMul F x y)) = eOfF F (F.mul (eNorm F x) (eNorm F y)) := by
    rw [hL, hR]
  exact congrArg ExtSqrt2.re heq

theorem eNorm_ne_zero (F : OrderedCharZeroField) (hns2 : HasNonSquare2 F)
    (x : ExtSqrt2 F) (hx : x ≠ eZero F) : eNorm F x ≠ F.zero := by
  intro hz
  have hsq : F.sq x.re = F.mul (F.ofNat 2) (F.sq x.im) :=
    F.eq_of_sub_eq_zero _ _ hz
  rcases hns2 x.re x.im hsq with ⟨hre, him⟩
  exact hx (eExt F x (eZero F) hre him)

theorem eMul_inv_cancel (F : OrderedCharZeroField) (hns2 : HasNonSquare2 F)
    (x : ExtSqrt2 F) (hx : x ≠ eZero F) :
    eMul F x (eInv F x) = eOne F := by
  unfold eInv
  rw [eMul_scaleF_right, eMul_conj]
  have hne : eNorm F x ≠ F.zero := eNorm_ne_zero F hns2 x hx
  apply eExt
  · change F.mul (F.inv (eNorm F x)) (eNorm F x) = F.one
    exact F.inv_mul_cancel (eNorm F x) hne
  · change F.mul (F.inv (eNorm F x)) F.zero = F.zero
    exact F.mul_zero _

theorem eSqrt2_sq (F : OrderedCharZeroField) :
    eMul F (eSqrt2 F) (eSqrt2 F) = eOfF F (F.ofNat 2) := by
  apply eExt
  · change F.add (F.mul F.zero F.zero) (F.mul (F.ofNat 2) (F.mul F.one F.one)) = F.ofNat 2
    rw [F.zero_mul, F.one_mul, F.mul_one, F.zero_add]
  · change F.add (F.mul F.zero F.one) (F.mul F.one F.zero) = F.zero
    rw [F.zero_mul, F.mul_zero, F.add_zero]

-- ==========================================================================
-- Part 3: Two-Cone Algebraic Positivity (`eConePlus` / `eConeMinus`) & Order
-- ==========================================================================

def eConePlus (F : OrderedCharZeroField) (x : ExtSqrt2 F) : Prop :=
  F.lt F.zero x.re ∧ F.lt (F.mul (F.ofNat 2) (F.sq x.im)) (F.sq x.re)

def eConeMinus (F : OrderedCharZeroField) (x : ExtSqrt2 F) : Prop :=
  F.lt F.zero x.im ∧ F.lt (F.sq x.re) (F.mul (F.ofNat 2) (F.sq x.im))

def ePos (F : OrderedCharZeroField) (x : ExtSqrt2 F) : Prop :=
  eConePlus F x ∨ eConeMinus F x

def eLt (F : OrderedCharZeroField) (x y : ExtSqrt2 F) : Prop :=
  ePos F (eSub F y x)

theorem ePos_not_zero (F : OrderedCharZeroField) : ¬ ePos F (eZero F) := by
  intro hp
  rcases hp with ⟨hre, _⟩ | ⟨him, _⟩
  · exact F.lt_irrefl F.zero hre
  · exact F.lt_irrefl F.zero him

theorem ePos_not_neg (F : OrderedCharZeroField) (x : ExtSqrt2 F)
    (hx : ePos F x) : ¬ ePos F (eNeg F x) := by
  intro hnx
  rcases hx with ⟨hare, hasq⟩ | ⟨hbim, hbsq⟩
  · rcases hnx with ⟨hnre, _⟩ | ⟨_, hnbsq⟩
    · have hneg : F.lt (F.neg x.re) F.zero := F.neg_lt_zero_of_pos x.re hare
      exact F.lt_irrefl F.zero (F.lt_trans F.zero (F.neg x.re) F.zero hnre hneg)
    · change F.lt (F.sq (F.neg x.re)) (F.mul (F.ofNat 2) (F.sq (F.neg x.im))) at hnbsq
      rw [F.sq_neg, F.sq_neg] at hnbsq
      exact F.lt_irrefl _ (F.lt_trans _ _ _ hasq hnbsq)
  · rcases hnx with ⟨_, hnasq⟩ | ⟨hnim, _⟩
    · change F.lt (F.mul (F.ofNat 2) (F.sq (F.neg x.im))) (F.sq (F.neg x.re)) at hnasq
      rw [F.sq_neg, F.sq_neg] at hnasq
      exact F.lt_irrefl _ (F.lt_trans _ _ _ hbsq hnasq)
    · have hneg : F.lt (F.neg x.im) F.zero := F.neg_lt_zero_of_pos x.im hbim
      exact F.lt_irrefl F.zero (F.lt_trans F.zero (F.neg x.im) F.zero hnim hneg)

theorem ePos_trichotomy (F : OrderedCharZeroField) (hns2 : HasNonSquare2 F)
    (z : ExtSqrt2 F) : ePos F z ∨ z = eZero F ∨ ePos F (eNeg F z) := by
  rcases F.lt_total (F.mul (F.ofNat 2) (F.sq z.im)) (F.sq z.re) with hlt | heq | hgt
  · have h2nn : F.le F.zero (F.mul (F.ofNat 2) (F.sq z.im)) :=
      F.mul_nonneg (F.ofNat 2) (F.sq z.im) (Or.inl F.two_pos) (F.sq_nonneg z.im)
    have ha2pos : F.lt F.zero (F.sq z.re) := F.lt_of_le_of_lt _ _ _ h2nn hlt
    rcases F.lt_total F.zero z.re with hare | ha0 | haneg
    · exact Or.inl (Or.inl ⟨hare, hlt⟩)
    · rw [← ha0] at ha2pos
      unfold OrderedCharZeroField.sq at ha2pos
      rw [F.zero_mul] at ha2pos
      exact False.elim (F.lt_irrefl F.zero ha2pos)
    · right; right; left
      refine ⟨F.neg_pos_of_lt_zero z.re haneg, ?_⟩
      change F.lt (F.mul (F.ofNat 2) (F.sq (F.neg z.im))) (F.sq (F.neg z.re))
      rw [F.sq_neg, F.sq_neg]
      exact hlt
  · rcases hns2 z.re z.im heq.symm with ⟨hre0, him0⟩
    exact Or.inr (Or.inl (eExt F z (eZero F) hre0 him0))
  · have ha2nn : F.le F.zero (F.sq z.re) := F.sq_nonneg z.re
    have h2b2pos : F.lt F.zero (F.mul (F.ofNat 2) (F.sq z.im)) := F.lt_of_le_of_lt _ _ _ ha2nn hgt
    rcases F.lt_total F.zero z.im with hbim | hb0 | hbneg
    · exact Or.inl (Or.inr ⟨hbim, hgt⟩)
    · rw [← hb0] at h2b2pos
      unfold OrderedCharZeroField.sq at h2b2pos
      rw [F.zero_mul, F.mul_zero] at h2b2pos
      exact False.elim (F.lt_irrefl F.zero h2b2pos)
    · right; right; right
      refine ⟨F.neg_pos_of_lt_zero z.im hbneg, ?_⟩
      change F.lt (F.sq (F.neg z.re)) (F.mul (F.ofNat 2) (F.sq (F.neg z.im)))
      rw [F.sq_neg, F.sq_neg]
      exact hgt

theorem sq_mul_eq (F : OrderedCharZeroField) (u v : F.R) :
    F.mul (F.sq u) (F.sq v) = F.sq (F.mul u v) := by
  unfold OrderedCharZeroField.sq
  rw [F.mul_assoc u u (F.mul v v), ← F.mul_assoc u v v,
      F.mul_comm (F.mul u v) v, ← F.mul_assoc u v (F.mul u v)]

theorem sq_add_expand (F : OrderedCharZeroField) (u v : F.R) :
    F.sq (F.add u v) = F.add (F.add (F.sq u) (F.sq v)) (F.mul (F.ofNat 2) (F.mul u v)) := by
  unfold OrderedCharZeroField.sq
  rw [F.left_distrib, F.right_distrib, F.right_distrib, F.mul_comm v u, F.two_mul (F.mul u v)]
  rw [F.add_assoc (F.mul u u) (F.mul u v), F.add_comm (F.mul u v) (F.add (F.mul u v) (F.mul v v)),
      F.add_assoc (F.mul u v) (F.mul v v) (F.mul u v), F.add_comm (F.mul v v) (F.mul u v),
      ← F.add_assoc (F.mul u v) (F.mul u v) (F.mul v v),
      F.add_comm (F.add (F.mul u v) (F.mul u v)) (F.mul v v),
      ← F.add_assoc (F.mul u u) (F.mul v v)]

theorem two_sq_mul_two_sq (F : OrderedCharZeroField) (u v : F.R) :
    F.mul (F.mul (F.ofNat 2) (F.sq u)) (F.mul (F.ofNat 2) (F.sq v)) =
      F.sq (F.mul (F.ofNat 2) (F.mul u v)) := by
  have hmid : F.mul (F.mul (F.ofNat 2) (F.sq u)) (F.mul (F.ofNat 2) (F.sq v)) =
      F.mul (F.sq (F.ofNat 2)) (F.mul (F.sq u) (F.sq v)) := by
    unfold OrderedCharZeroField.sq
    rw [F.mul_assoc (F.ofNat 2) (F.mul u u) (F.mul (F.ofNat 2) (F.mul v v)),
        ← F.mul_assoc (F.mul u u) (F.ofNat 2) (F.mul v v),
        F.mul_comm (F.mul u u) (F.ofNat 2),
        F.mul_assoc (F.ofNat 2) (F.mul u u) (F.mul v v),
        ← F.mul_assoc (F.ofNat 2) (F.ofNat 2)]
  rw [hmid, sq_mul_eq F u v, sq_mul_eq F (F.ofNat 2) (F.mul u v)]

theorem eConePlus_add (F : OrderedCharZeroField) (x y : ExtSqrt2 F)
    (hx : eConePlus F x) (hy : eConePlus F y) : eConePlus F (eAdd F x y) := by
  rcases hx with ⟨ha, hasq⟩
  rcases hy with ⟨hc, hcsq⟩
  constructor
  · exact F.add_pos_of_pos_of_nonneg x.re y.re ha (Or.inl hc)
  · change F.lt (F.mul (F.ofNat 2) (F.sq (F.add x.im y.im))) (F.sq (F.add x.re y.re))
    have h2nn : ∀ u : F.R, F.le F.zero (F.mul (F.ofNat 2) (F.sq u)) :=
      fun u => F.mul_nonneg (F.ofNat 2) (F.sq u) (Or.inl F.two_pos) (F.sq_nonneg u)
    have hprod : F.lt (F.mul (F.mul (F.ofNat 2) (F.sq x.im)) (F.mul (F.ofNat 2) (F.sq y.im)))
        (F.mul (F.sq x.re) (F.sq y.re)) :=
      F.mul_lt_mul_of_nonneg _ _ _ _ (h2nn x.im) hasq (h2nn y.im) hcsq
    have h4bd : F.mul (F.mul (F.ofNat 2) (F.sq x.im)) (F.mul (F.ofNat 2) (F.sq y.im)) =
        F.sq (F.mul (F.ofNat 2) (F.mul x.im y.im)) :=
      two_sq_mul_two_sq F x.im y.im
    rw [h4bd, sq_mul_eq F x.re y.re] at hprod
    have hac_pos : F.lt F.zero (F.mul x.re y.re) := F.lt_mul_pos x.re y.re ha hc
    have hcross : F.lt (F.mul (F.ofNat 2) (F.mul x.im y.im)) (F.mul x.re y.re) :=
      F.lt_of_pos_of_sq_lt (F.mul x.re y.re) (F.mul (F.ofNat 2) (F.mul x.im y.im)) hac_pos hprod
    have h2cross : F.lt (F.mul (F.ofNat 2) (F.mul (F.ofNat 2) (F.mul x.im y.im)))
        (F.mul (F.ofNat 2) (F.mul x.re y.re)) :=
      F.mul_lt_mul_of_pos_left (F.ofNat 2) _ _ F.two_pos hcross
    have hsum1 : F.lt (F.add (F.mul (F.ofNat 2) (F.sq x.im)) (F.mul (F.ofNat 2) (F.sq y.im)))
        (F.add (F.sq x.re) (F.sq y.re)) := F.add_lt_add _ _ _ _ hasq hcsq
    rw [← F.left_distrib (F.ofNat 2) (F.sq x.im) (F.sq y.im)] at hsum1
    rw [sq_add_expand F x.im y.im, F.left_distrib (F.ofNat 2), sq_add_expand F x.re y.re]
    exact F.add_lt_add _ _ _ _ hsum1 h2cross

theorem eConeMinus_add (F : OrderedCharZeroField) (x y : ExtSqrt2 F)
    (hx : eConeMinus F x) (hy : eConeMinus F y) : eConeMinus F (eAdd F x y) := by
  rcases hx with ⟨hb, hbsq⟩
  rcases hy with ⟨hd, hdsq⟩
  constructor
  · exact F.add_pos_of_pos_of_nonneg x.im y.im hb (Or.inl hd)
  · change F.lt (F.sq (F.add x.re y.re)) (F.mul (F.ofNat 2) (F.sq (F.add x.im y.im)))
    have hprod : F.lt (F.mul (F.sq x.re) (F.sq y.re))
        (F.mul (F.mul (F.ofNat 2) (F.sq x.im)) (F.mul (F.ofNat 2) (F.sq y.im))) :=
      F.mul_lt_mul_of_nonneg _ _ _ _ (F.sq_nonneg x.re) hbsq (F.sq_nonneg y.re) hdsq
    have h4bd : F.mul (F.mul (F.ofNat 2) (F.sq x.im)) (F.mul (F.ofNat 2) (F.sq y.im)) =
        F.sq (F.mul (F.ofNat 2) (F.mul x.im y.im)) :=
      two_sq_mul_two_sq F x.im y.im
    rw [sq_mul_eq F x.re y.re, h4bd] at hprod
    have h2bd_pos : F.lt F.zero (F.mul (F.ofNat 2) (F.mul x.im y.im)) :=
      F.lt_mul_pos (F.ofNat 2) (F.mul x.im y.im) F.two_pos (F.lt_mul_pos x.im y.im hb hd)
    have hcross : F.lt (F.mul x.re y.re) (F.mul (F.ofNat 2) (F.mul x.im y.im)) :=
      F.lt_of_pos_of_sq_lt _ _ h2bd_pos hprod
    have h2cross : F.lt (F.mul (F.ofNat 2) (F.mul x.re y.re))
        (F.mul (F.ofNat 2) (F.mul (F.ofNat 2) (F.mul x.im y.im))) :=
      F.mul_lt_mul_of_pos_left (F.ofNat 2) _ _ F.two_pos hcross
    have hsum1 : F.lt (F.add (F.sq x.re) (F.sq y.re))
        (F.add (F.mul (F.ofNat 2) (F.sq x.im)) (F.mul (F.ofNat 2) (F.sq y.im))) :=
      F.add_lt_add _ _ _ _ hbsq hdsq
    rw [← F.left_distrib (F.ofNat 2) (F.sq x.im) (F.sq y.im)] at hsum1
    rw [sq_add_expand F x.re y.re, sq_add_expand F x.im y.im, F.left_distrib (F.ofNat 2)]
    exact F.add_lt_add _ _ _ _ hsum1 h2cross

theorem eAdd_cancel_neg_sum (F : OrderedCharZeroField) (x y : ExtSqrt2 F) :
    eAdd F x (eNeg F (eAdd F x y)) = eNeg F y := by
  apply eExt
  · change F.add x.re (F.neg (F.add x.re y.re)) = F.neg y.re
    rw [F.neg_add_distrib, ← F.add_assoc, F.add_neg, F.zero_add]
  · change F.add x.im (F.neg (F.add x.im y.im)) = F.neg y.im
    rw [F.neg_add_distrib, ← F.add_assoc, F.add_neg, F.zero_add]

theorem eAdd_pos (F : OrderedCharZeroField) (hns2 : HasNonSquare2 F)
    (x y : ExtSqrt2 F) (hx : ePos F x) (hy : ePos F y) :
    ePos F (eAdd F x y) := by
  rcases ePos_trichotomy F hns2 (eAdd F x y) with hpos | hz | hneg
  · exact hpos
  · have hny : y = eNeg F x := by
      apply eExt
      · exact F.neg_unique x.re y.re (congrArg ExtSqrt2.re hz)
      · exact F.neg_unique x.im y.im (congrArg ExtSqrt2.im hz)
    rw [hny] at hy
    exact False.elim (ePos_not_neg F x hx hy)
  · rcases hx with hxp | hxm
    · rcases hy with hyp | hym
      · exact Or.inl (eConePlus_add F x y hxp hyp)
      · rcases hneg with hzp | hzm
        · have hsum : eConePlus F (eAdd F x (eNeg F (eAdd F x y))) :=
            eConePlus_add F x (eNeg F (eAdd F x y)) hxp hzp
          rw [eAdd_cancel_neg_sum F x y] at hsum
          exact False.elim (ePos_not_neg F y (Or.inr hym) (Or.inl hsum))
        · have hsum : eConeMinus F (eAdd F y (eNeg F (eAdd F x y))) :=
            eConeMinus_add F y (eNeg F (eAdd F x y)) hym hzm
          rw [eAdd_comm F x y, eAdd_cancel_neg_sum F y x] at hsum
          exact False.elim (ePos_not_neg F x (Or.inl hxp) (Or.inr hsum))
    · rcases hy with hyp | hym
      · rcases hneg with hzp | hzm
        · have hsum : eConePlus F (eAdd F y (eNeg F (eAdd F x y))) :=
            eConePlus_add F y (eNeg F (eAdd F x y)) hyp hzp
          rw [eAdd_comm F x y, eAdd_cancel_neg_sum F y x] at hsum
          exact False.elim (ePos_not_neg F x (Or.inr hxm) (Or.inl hsum))
        · have hsum : eConeMinus F (eAdd F x (eNeg F (eAdd F x y))) :=
            eConeMinus_add F x (eNeg F (eAdd F x y)) hxm hzm
          rw [eAdd_cancel_neg_sum F x y] at hsum
          exact False.elim (ePos_not_neg F y (Or.inl hyp) (Or.inr hsum))
      · exact Or.inr (eConeMinus_add F x y hxm hym)

theorem eNorm_pos_iff (F : OrderedCharZeroField) (z : ExtSqrt2 F) :
    F.lt F.zero (eNorm F z) ↔ F.lt (F.mul (F.ofNat 2) (F.sq z.im)) (F.sq z.re) :=
  ⟨F.lt_of_sub_pos _ _, F.sub_pos_of_lt _ _⟩

theorem eNorm_neg_iff (F : OrderedCharZeroField) (z : ExtSqrt2 F) :
    F.lt F.zero (F.neg (eNorm F z)) ↔ F.lt (F.sq z.re) (F.mul (F.ofNat 2) (F.sq z.im)) := by
  unfold eNorm
  rw [F.neg_sub]
  exact ⟨F.lt_of_sub_pos _ _, F.sub_pos_of_lt _ _⟩

theorem eMul_pos_plus_minus (F : OrderedCharZeroField) (x y : ExtSqrt2 F)
    (hx : eConePlus F x) (hy : eConeMinus F y) : eConeMinus F (eMul F x y) := by
  rcases hx with ⟨ha, hasq⟩
  rcases hy with ⟨hd, hdsq⟩
  have hnx : F.lt F.zero (eNorm F x) := (eNorm_pos_iff F x).mpr hasq
  have hny : F.lt F.zero (F.neg (eNorm F y)) := (eNorm_neg_iff F y).mpr hdsq
  have hnxy : F.lt F.zero (F.neg (eNorm F (eMul F x y))) := by
    rw [eNorm_mul, ← F.mul_neg]
    exact F.lt_mul_pos (eNorm F x) (F.neg (eNorm F y)) hnx hny
  refine ⟨?_, (eNorm_neg_iff F (eMul F x y)).mp hnxy⟩
  change F.lt F.zero (F.add (F.mul x.re y.im) (F.mul x.im y.re))
  have h2nn : F.le F.zero (F.mul (F.ofNat 2) (F.sq x.im)) :=
    F.mul_nonneg (F.ofNat 2) (F.sq x.im) (Or.inl F.two_pos) (F.sq_nonneg x.im)
  have hprod : F.lt (F.mul (F.mul (F.ofNat 2) (F.sq x.im)) (F.sq y.re))
      (F.mul (F.sq x.re) (F.mul (F.ofNat 2) (F.sq y.im))) :=
    F.mul_lt_mul_of_nonneg _ _ _ _ h2nn hasq (F.sq_nonneg y.re) hdsq
  have hL : F.mul (F.mul (F.ofNat 2) (F.sq x.im)) (F.sq y.re) =
      F.mul (F.ofNat 2) (F.sq (F.mul x.im y.re)) := by
    rw [F.mul_assoc, sq_mul_eq]
  have hR : F.mul (F.sq x.re) (F.mul (F.ofNat 2) (F.sq y.im)) =
      F.mul (F.ofNat 2) (F.sq (F.mul x.re y.im)) := by
    rw [← F.mul_assoc (F.sq x.re) (F.ofNat 2), F.mul_comm (F.sq x.re) (F.ofNat 2),
        F.mul_assoc, sq_mul_eq]
  rw [hL, hR] at hprod
  have hsq_lt : F.lt (F.sq (F.mul x.im y.re)) (F.sq (F.mul x.re y.im)) := by
    have hinv2 : F.lt F.zero (F.inv (F.ofNat 2)) := F.inv_pos_of_pos (F.ofNat 2) F.two_pos
    have h2ne : F.ofNat 2 ≠ F.zero := F.ne_zero_of_pos (F.ofNat 2) F.two_pos
    have hm := F.mul_lt_mul_of_pos_left (F.inv (F.ofNat 2)) _ _ hinv2 hprod
    rw [← F.mul_assoc, F.inv_mul_cancel (F.ofNat 2) h2ne, F.one_mul,
        ← F.mul_assoc, F.inv_mul_cancel (F.ofNat 2) h2ne, F.one_mul] at hm
    exact hm
  exact F.pos_add_of_sq_lt (F.mul x.re y.im) (F.mul x.im y.re) (F.lt_mul_pos x.re y.im ha hd) hsq_lt

theorem eMul_pos (F : OrderedCharZeroField) (x y : ExtSqrt2 F)
    (hx : ePos F x) (hy : ePos F y) : ePos F (eMul F x y) := by
  rcases hx with hxp | hxm
  · rcases hy with hyp | hym
    · left
      rcases hxp with ⟨ha, hasq⟩
      rcases hyp with ⟨hc, hcsq⟩
      have hnx : F.lt F.zero (eNorm F x) := (eNorm_pos_iff F x).mpr hasq
      have hny : F.lt F.zero (eNorm F y) := (eNorm_pos_iff F y).mpr hcsq
      have hnxy : F.lt F.zero (eNorm F (eMul F x y)) := by
        rw [eNorm_mul]
        exact F.lt_mul_pos _ _ hnx hny
      refine ⟨?_, (eNorm_pos_iff F (eMul F x y)).mp hnxy⟩
      change F.lt F.zero (F.add (F.mul x.re y.re) (F.mul (F.ofNat 2) (F.mul x.im y.im)))
      have h2nn : ∀ u : F.R, F.le F.zero (F.mul (F.ofNat 2) (F.sq u)) :=
        fun u => F.mul_nonneg (F.ofNat 2) (F.sq u) (Or.inl F.two_pos) (F.sq_nonneg u)
      have hprod : F.lt (F.mul (F.mul (F.ofNat 2) (F.sq x.im)) (F.mul (F.ofNat 2) (F.sq y.im)))
          (F.mul (F.sq x.re) (F.sq y.re)) :=
        F.mul_lt_mul_of_nonneg _ _ _ _ (h2nn x.im) hasq (h2nn y.im) hcsq
      have h4bd : F.mul (F.mul (F.ofNat 2) (F.sq x.im)) (F.mul (F.ofNat 2) (F.sq y.im)) =
          F.sq (F.mul (F.ofNat 2) (F.mul x.im y.im)) :=
        two_sq_mul_two_sq F x.im y.im
      rw [h4bd, sq_mul_eq F x.re y.re] at hprod
      exact F.pos_add_of_sq_lt _ _ (F.lt_mul_pos x.re y.re ha hc) hprod
    · exact Or.inr (eMul_pos_plus_minus F x y hxp hym)
  · rcases hy with hyp | hym
    · rw [eMul_comm F x y]
      exact Or.inr (eMul_pos_plus_minus F y x hyp hxm)
    · left
      rcases hxm with ⟨hb, hbsq⟩
      rcases hym with ⟨hd, hdsq⟩
      have hnx : F.lt F.zero (F.neg (eNorm F x)) := (eNorm_neg_iff F x).mpr hbsq
      have hny : F.lt F.zero (F.neg (eNorm F y)) := (eNorm_neg_iff F y).mpr hdsq
      have hnxy : F.lt F.zero (eNorm F (eMul F x y)) := by
        rw [eNorm_mul, ← F.neg_mul_neg (eNorm F x) (eNorm F y)]
        exact F.lt_mul_pos _ _ hnx hny
      refine ⟨?_, (eNorm_pos_iff F (eMul F x y)).mp hnxy⟩
      change F.lt F.zero (F.add (F.mul x.re y.re) (F.mul (F.ofNat 2) (F.mul x.im y.im)))
      rw [F.add_comm]
      have hprod : F.lt (F.mul (F.sq x.re) (F.sq y.re))
          (F.mul (F.mul (F.ofNat 2) (F.sq x.im)) (F.mul (F.ofNat 2) (F.sq y.im))) :=
        F.mul_lt_mul_of_nonneg _ _ _ _ (F.sq_nonneg x.re) hbsq (F.sq_nonneg y.re) hdsq
      have h4bd : F.mul (F.mul (F.ofNat 2) (F.sq x.im)) (F.mul (F.ofNat 2) (F.sq y.im)) =
          F.sq (F.mul (F.ofNat 2) (F.mul x.im y.im)) :=
        two_sq_mul_two_sq F x.im y.im
      rw [sq_mul_eq F x.re y.re, h4bd] at hprod
      have h2bd_pos : F.lt F.zero (F.mul (F.ofNat 2) (F.mul x.im y.im)) :=
        F.lt_mul_pos (F.ofNat 2) (F.mul x.im y.im) F.two_pos (F.lt_mul_pos x.im y.im hb hd)
      exact F.pos_add_of_sq_lt _ _ h2bd_pos hprod

def extSqrt2Field (F : OrderedCharZeroField) (hns2 : HasNonSquare2 F) :
    OrderedCharZeroField where
  R := ExtSqrt2 F
  zero := eZero F
  one := eOne F
  add := eAdd F
  neg := eNeg F
  mul := eMul F
  inv := eInv F
  lt := eLt F
  add_comm := eAdd_comm F
  add_assoc := eAdd_assoc F
  zero_add := eZero_add F
  add_neg := eAdd_neg F
  mul_comm := eMul_comm F
  mul_assoc := eMul_assoc F
  one_mul := eOne_mul F
  left_distrib := eLeft_distrib F
  mul_inv_cancel := eMul_inv_cancel F hns2
  zero_lt_one := by
    left
    constructor
    · change F.lt F.zero (F.add F.one (F.neg F.zero))
      rw [F.neg_zero, F.add_zero]
      exact F.zero_lt_one
    · change F.lt (F.mul (F.ofNat 2) (F.sq (F.add F.zero (F.neg F.zero))))
             (F.sq (F.add F.one (F.neg F.zero)))
      rw [F.neg_zero, F.add_zero, F.add_zero]
      unfold OrderedCharZeroField.sq
      rw [F.zero_mul, F.mul_zero, F.one_mul]
      exact F.zero_lt_one
  lt_irrefl := by
    intro x h
    unfold eLt eSub at h
    rw [eAdd_neg] at h
    exact ePos_not_zero F h
  lt_trans := by
    intro x y z hxy hyz
    unfold eLt at hxy hyz ⊢
    have hsum : eAdd F (eSub F z y) (eSub F y x) = eSub F z x := by
      apply eExt
      · change F.add (F.add z.re (F.neg y.re)) (F.add y.re (F.neg x.re)) =
               F.add z.re (F.neg x.re)
        rw [F.add_assoc z.re (F.neg y.re), ← F.add_assoc (F.neg y.re) y.re (F.neg x.re),
            F.neg_add, F.zero_add]
      · change F.add (F.add z.im (F.neg y.im)) (F.add y.im (F.neg x.im)) =
               F.add z.im (F.neg x.im)
        rw [F.add_assoc z.im (F.neg y.im), ← F.add_assoc (F.neg y.im) y.im (F.neg x.im),
            F.neg_add, F.zero_add]
    rw [← hsum]
    exact eAdd_pos F hns2 _ _ hyz hxy
  lt_add_left := by
    intro a b c hbc
    unfold eLt at hbc ⊢
    have heq : eSub F (eAdd F a c) (eAdd F a b) = eSub F c b := by
      apply eExt
      · change F.add (F.add a.re c.re) (F.neg (F.add a.re b.re)) = F.add c.re (F.neg b.re)
        rw [F.neg_add_distrib, F.add_comm a.re c.re, F.add_assoc c.re a.re,
            ← F.add_assoc a.re (F.neg a.re) (F.neg b.re), F.add_neg, F.zero_add]
      · change F.add (F.add a.im c.im) (F.neg (F.add a.im b.im)) = F.add c.im (F.neg b.im)
        rw [F.neg_add_distrib, F.add_comm a.im c.im, F.add_assoc c.im a.im,
            ← F.add_assoc a.im (F.neg a.im) (F.neg b.im), F.add_neg, F.zero_add]
    rw [heq]
    exact hbc
  lt_mul_pos := by
    intro a b ha hb
    unfold eLt at ha hb ⊢
    have hsub0 : ∀ u : ExtSqrt2 F, eSub F u (eZero F) = u := by
      intro u
      apply eExt
      · change F.add u.re (F.neg F.zero) = u.re; rw [F.neg_zero, F.add_zero]
      · change F.add u.im (F.neg F.zero) = u.im; rw [F.neg_zero, F.add_zero]
    rw [hsub0 a] at ha
    rw [hsub0 b] at hb
    rw [hsub0 (eMul F a b)]
    exact eMul_pos F a b ha hb
  lt_total := by
    intro a b
    rcases ePos_trichotomy F hns2 (eSub F b a) with hlt | heq0 | hgt
    · exact Or.inl hlt
    · right; left
      apply eExt
      · exact (F.eq_of_sub_eq_zero b.re a.re (congrArg ExtSqrt2.re heq0)).symm
      · exact (F.eq_of_sub_eq_zero b.im a.im (congrArg ExtSqrt2.im heq0)).symm
    · right; right
      unfold eLt
      have hneg_sub : eNeg F (eSub F b a) = eSub F a b := by
        apply eExt
        · exact F.neg_sub b.re a.re
        · exact F.neg_sub b.im a.im
      rw [← hneg_sub]
      exact hgt

abbrev QSqrt2 : Type := ExtSqrt2 qField

abbrev qSqrt2Field : OrderedCharZeroField :=
  extSqrt2Field qField qField_hasNonSquare2

def qsDecEq (x y : QSqrt2) : Decidable (x = y) :=
  match QRat.decEq x.re y.re, QRat.decEq x.im y.im with
  | isTrue hre, isTrue him => isTrue (eExt qField x y hre him)
  | isFalse hre, _ => isFalse (fun h => hre (congrArg ExtSqrt2.re h))
  | _, isFalse him => isFalse (fun h => him (congrArg ExtSqrt2.im h))

def qsDecPos (z : QSqrt2) : Decidable (ePos qField z) :=
  match QRat.decLt qField.zero z.re,
        QRat.decLt (qField.mul (qField.ofNat 2) (qField.sq z.im)) (qField.sq z.re),
        QRat.decLt qField.zero z.im,
        QRat.decLt (qField.sq z.re) (qField.mul (qField.ofNat 2) (qField.sq z.im)) with
  | isTrue h1, isTrue h2, _, _ => isTrue (Or.inl ⟨h1, h2⟩)
  | _, _, isTrue h3, isTrue h4 => isTrue (Or.inr ⟨h3, h4⟩)
  | isFalse h1, _, isFalse h3, _ =>
    isFalse (fun hp => hp.elim (fun c => h1 c.1) (fun c => h3 c.1))
  | isFalse h1, _, _, isFalse h4 =>
    isFalse (fun hp => hp.elim (fun c => h1 c.1) (fun c => h4 c.2))
  | _, isFalse h2, isFalse h3, _ =>
    isFalse (fun hp => hp.elim (fun c => h2 c.2) (fun c => h3 c.1))
  | _, isFalse h2, _, isFalse h4 =>
    isFalse (fun hp => hp.elim (fun c => h2 c.2) (fun c => h4 c.2))

def qsDecLt (x y : QSqrt2) : Decidable (qSqrt2Field.lt x y) :=
  qsDecPos (eSub qField y x)

end SilverPolytope
