-- SPDX-License-Identifier: Apache-2.0
-- Constructive Ordered Characteristic-0 Field Interface, Quotient Rationals `QRat`,
-- and Finite-Dimensional Sums / Inner-Product Algebra (`0` Mathlib, `0` Classical.choice, `0` sorryAx).

namespace SilverPolytope

structure OrderedCharZeroField where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  lt : R → R → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_lt_one : lt zero one
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_add_left : ∀ a b c, lt b c → lt (add a b) (add a c)
  lt_mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)
  lt_total : ∀ a b, lt a b ∨ a = b ∨ lt b a

def OrderedCharZeroField.sub (F : OrderedCharZeroField) (a b : F.R) : F.R :=
  F.add a (F.neg b)

def OrderedCharZeroField.le (F : OrderedCharZeroField) (a b : F.R) : Prop :=
  F.lt a b ∨ a = b

def OrderedCharZeroField.sq (F : OrderedCharZeroField) (a : F.R) : F.R :=
  F.mul a a

def OrderedCharZeroField.ofNat (F : OrderedCharZeroField) : Nat → F.R
  | 0 => F.zero
  | k + 1 => F.add (F.ofNat k) F.one

def OrderedCharZeroField.pow (F : OrderedCharZeroField) (x : F.R) : Nat → F.R
  | 0 => F.one
  | k + 1 => F.mul (F.pow x k) x

def OrderedCharZeroField.minVal (F : OrderedCharZeroField) (dec : ∀ a b, Decidable (F.lt a b))
    (a b : F.R) : F.R :=
  if _ : F.lt a b then a else b

theorem OrderedCharZeroField.add_zero (F : OrderedCharZeroField) (a : F.R) :
    F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem OrderedCharZeroField.neg_add (F : OrderedCharZeroField) (a : F.R) :
    F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

theorem OrderedCharZeroField.mul_one (F : OrderedCharZeroField) (a : F.R) :
    F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem OrderedCharZeroField.right_distrib (F : OrderedCharZeroField) (a b c : F.R) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem OrderedCharZeroField.add_right_cancel (F : OrderedCharZeroField) (a b c : F.R)
    (h : F.add a c = F.add b c) : a = b := by
  have h1 := congrArg (fun x => F.add x (F.neg c)) h
  rw [F.add_assoc, F.add_neg, F.add_zero, F.add_assoc, F.add_neg, F.add_zero] at h1
  exact h1

theorem OrderedCharZeroField.add_left_cancel (F : OrderedCharZeroField) (a b c : F.R)
    (h : F.add a b = F.add a c) : b = c := by
  rw [F.add_comm a b, F.add_comm a c] at h
  exact F.add_right_cancel b c a h

theorem OrderedCharZeroField.mul_zero (F : OrderedCharZeroField) (a : F.R) :
    F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add F.zero (F.mul a F.zero) := by
    rw [← F.left_distrib, F.zero_add, F.zero_add]
  exact F.add_right_cancel (F.mul a F.zero) F.zero (F.mul a F.zero) h

theorem OrderedCharZeroField.zero_mul (F : OrderedCharZeroField) (a : F.R) :
    F.mul F.zero a = F.zero := by
  rw [F.mul_comm, F.mul_zero]

theorem OrderedCharZeroField.neg_unique (F : OrderedCharZeroField) (a b : F.R)
    (h : F.add a b = F.zero) : b = F.neg a := by
  have h1 : F.add b a = F.add (F.neg a) a := by
    rw [F.add_comm b a, h, F.neg_add]
  exact F.add_right_cancel b (F.neg a) a h1

theorem OrderedCharZeroField.neg_zero (F : OrderedCharZeroField) :
    F.neg F.zero = F.zero :=
  (F.neg_unique F.zero F.zero (F.zero_add F.zero)).symm

theorem OrderedCharZeroField.neg_neg (F : OrderedCharZeroField) (a : F.R) :
    F.neg (F.neg a) = a :=
  (F.neg_unique (F.neg a) a (F.neg_add a)).symm

theorem OrderedCharZeroField.neg_add_distrib (F : OrderedCharZeroField) (a b : F.R) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  have h : F.add (F.add a b) (F.add (F.neg a) (F.neg b)) = F.zero := by
    rw [F.add_assoc, ← F.add_assoc b (F.neg a) (F.neg b), F.add_comm b (F.neg a),
        F.add_assoc (F.neg a) b (F.neg b), F.add_neg, F.add_zero, F.add_neg]
  exact (F.neg_unique (F.add a b) (F.add (F.neg a) (F.neg b)) h).symm

theorem OrderedCharZeroField.neg_mul (F : OrderedCharZeroField) (a b : F.R) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  have h : F.add (F.mul a b) (F.mul (F.neg a) b) = F.zero := by
    rw [← F.right_distrib, F.add_neg, F.zero_mul]
  exact F.neg_unique (F.mul a b) (F.mul (F.neg a) b) h

theorem OrderedCharZeroField.mul_neg (F : OrderedCharZeroField) (a b : F.R) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  rw [F.mul_comm, F.neg_mul, F.mul_comm]

theorem OrderedCharZeroField.neg_mul_neg (F : OrderedCharZeroField) (a b : F.R) :
    F.mul (F.neg a) (F.neg b) = F.mul a b := by
  rw [F.neg_mul, F.mul_neg, F.neg_neg]

theorem OrderedCharZeroField.sq_neg (F : OrderedCharZeroField) (a : F.R) :
    F.sq (F.neg a) = F.sq a :=
  F.neg_mul_neg a a

theorem OrderedCharZeroField.sub_self (F : OrderedCharZeroField) (a : F.R) :
    F.sub a a = F.zero :=
  F.add_neg a

theorem OrderedCharZeroField.eq_of_sub_eq_zero (F : OrderedCharZeroField) (a b : F.R)
    (h : F.sub a b = F.zero) : a = b := by
  have h1 := congrArg (fun x => F.add x b) h
  unfold OrderedCharZeroField.sub at h1
  rw [F.add_assoc, F.neg_add, F.add_zero, F.zero_add] at h1
  exact h1

theorem OrderedCharZeroField.sub_eq_zero_of_eq (F : OrderedCharZeroField) (a b : F.R)
    (h : a = b) : F.sub a b = F.zero := by
  rw [h, F.sub_self]

theorem OrderedCharZeroField.sub_add_cancel (F : OrderedCharZeroField) (a b : F.R) :
    F.add (F.sub a b) b = a := by
  unfold OrderedCharZeroField.sub
  rw [F.add_assoc, F.neg_add, F.add_zero]

theorem OrderedCharZeroField.mul_sub (F : OrderedCharZeroField) (a b c : F.R) :
    F.mul a (F.sub b c) = F.sub (F.mul a b) (F.mul a c) := by
  unfold OrderedCharZeroField.sub
  rw [F.left_distrib, F.mul_neg]

theorem OrderedCharZeroField.sub_mul (F : OrderedCharZeroField) (a b c : F.R) :
    F.mul (F.sub a b) c = F.sub (F.mul a c) (F.mul b c) := by
  unfold OrderedCharZeroField.sub
  rw [F.right_distrib, F.neg_mul]

theorem OrderedCharZeroField.neg_sub (F : OrderedCharZeroField) (a b : F.R) :
    F.neg (F.sub a b) = F.sub b a := by
  unfold OrderedCharZeroField.sub
  rw [F.neg_add_distrib, F.neg_neg, F.add_comm]

theorem OrderedCharZeroField.lt_add_right (F : OrderedCharZeroField) (a b c : F.R)
    (h : F.lt a b) : F.lt (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.lt_add_left c a b h

theorem OrderedCharZeroField.add_lt_add (F : OrderedCharZeroField) (a b c d : F.R)
    (hab : F.lt a b) (hcd : F.lt c d) : F.lt (F.add a c) (F.add b d) :=
  F.lt_trans (F.add a c) (F.add b c) (F.add b d)
    (F.lt_add_right a b c hab) (F.lt_add_left b c d hcd)

theorem OrderedCharZeroField.neg_pos_of_lt_zero (F : OrderedCharZeroField) (a : F.R)
    (h : F.lt a F.zero) : F.lt F.zero (F.neg a) := by
  have h1 := F.lt_add_left (F.neg a) a F.zero h
  rw [F.neg_add, F.add_zero] at h1
  exact h1

theorem OrderedCharZeroField.neg_lt_zero_of_pos (F : OrderedCharZeroField) (a : F.R)
    (h : F.lt F.zero a) : F.lt (F.neg a) F.zero := by
  have h1 := F.lt_add_left (F.neg a) F.zero a h
  rw [F.add_zero, F.neg_add] at h1
  exact h1

theorem OrderedCharZeroField.ne_zero_of_pos (F : OrderedCharZeroField) (a : F.R)
    (h : F.lt F.zero a) : a ≠ F.zero := by
  intro hz
  rw [hz] at h
  exact F.lt_irrefl F.zero h

theorem OrderedCharZeroField.inv_pos_of_pos (F : OrderedCharZeroField) (a : F.R)
    (ha : F.lt F.zero a) : F.lt F.zero (F.inv a) := by
  have hne : a ≠ F.zero := F.ne_zero_of_pos a ha
  rcases F.lt_total F.zero (F.inv a) with hpos | heq | hneg
  · exact hpos
  · have hmul : F.mul a (F.inv a) = F.zero := by rw [← heq, F.mul_zero]
    rw [F.mul_inv_cancel a hne] at hmul
    have hlt := F.zero_lt_one
    rw [hmul] at hlt
    exact False.elim (F.lt_irrefl F.zero hlt)
  · have hnp : F.lt F.zero (F.neg (F.inv a)) := F.neg_pos_of_lt_zero (F.inv a) hneg
    have hprod : F.lt F.zero (F.mul a (F.neg (F.inv a))) := F.lt_mul_pos a (F.neg (F.inv a)) ha hnp
    rw [F.mul_neg, F.mul_inv_cancel a hne] at hprod
    have hneg1 : F.lt (F.neg F.one) F.zero := F.neg_lt_zero_of_pos F.one F.zero_lt_one
    exact False.elim (F.lt_irrefl F.zero (F.lt_trans F.zero (F.neg F.one) F.zero hprod hneg1))

theorem OrderedCharZeroField.le_refl (F : OrderedCharZeroField) (a : F.R) :
    F.le a a :=
  Or.inr rfl

theorem OrderedCharZeroField.le_trans (F : OrderedCharZeroField) (a b c : F.R)
    (hab : F.le a b) (hbc : F.le b c) : F.le a c := by
  rcases hab with h1 | h1
  · rcases hbc with h2 | h2
    · exact Or.inl (F.lt_trans a b c h1 h2)
    · rw [← h2]; exact Or.inl h1
  · rw [h1]; exact hbc

theorem OrderedCharZeroField.lt_of_lt_of_le (F : OrderedCharZeroField) (a b c : F.R)
    (hab : F.lt a b) (hbc : F.le b c) : F.lt a c := by
  rcases hbc with h2 | h2
  · exact F.lt_trans a b c hab h2
  · rw [← h2]; exact hab

theorem OrderedCharZeroField.lt_of_le_of_lt (F : OrderedCharZeroField) (a b c : F.R)
    (hab : F.le a b) (hbc : F.lt b c) : F.lt a c := by
  rcases hab with h1 | h1
  · exact F.lt_trans a b c h1 hbc
  · rw [h1]; exact hbc

theorem OrderedCharZeroField.not_lt_of_le (F : OrderedCharZeroField) (a b : F.R)
    (hab : F.le a b) : ¬ F.lt b a := by
  intro hba
  exact F.lt_irrefl a (F.lt_of_le_of_lt a b a hab hba)

theorem OrderedCharZeroField.le_antisymm (F : OrderedCharZeroField) (a b : F.R)
    (hab : F.le a b) (hba : F.le b a) : a = b := by
  rcases hab with hlt | heq
  · exact False.elim (F.not_lt_of_le b a hba hlt)
  · exact heq

theorem OrderedCharZeroField.le_add_left (F : OrderedCharZeroField) (a b c : F.R)
    (h : F.le b c) : F.le (F.add a b) (F.add a c) := by
  rcases h with hlt | heq
  · exact Or.inl (F.lt_add_left a b c hlt)
  · rw [heq]; exact Or.inr rfl

theorem OrderedCharZeroField.le_add_right (F : OrderedCharZeroField) (a b c : F.R)
    (h : F.le a b) : F.le (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.le_add_left c a b h

theorem OrderedCharZeroField.add_le_add (F : OrderedCharZeroField) (a b c d : F.R)
    (hab : F.le a b) (hcd : F.le c d) : F.le (F.add a c) (F.add b d) :=
  F.le_trans (F.add a c) (F.add b c) (F.add b d)
    (F.le_add_right a b c hab) (F.le_add_left b c d hcd)

theorem OrderedCharZeroField.sq_nonneg (F : OrderedCharZeroField) (a : F.R) :
    F.le F.zero (F.sq a) := by
  unfold OrderedCharZeroField.sq
  rcases F.lt_total F.zero a with hpos | heq | hneg
  · exact Or.inl (F.lt_mul_pos a a hpos hpos)
  · rw [← heq, F.zero_mul]; exact Or.inr rfl
  · have hnp : F.lt F.zero (F.neg a) := F.neg_pos_of_lt_zero a hneg
    have hsq : F.lt F.zero (F.mul (F.neg a) (F.neg a)) := F.lt_mul_pos (F.neg a) (F.neg a) hnp hnp
    rw [F.neg_mul_neg] at hsq
    exact Or.inl hsq

theorem OrderedCharZeroField.sq_pos_of_ne_zero (F : OrderedCharZeroField) (a : F.R)
    (ha : a ≠ F.zero) : F.lt F.zero (F.sq a) := by
  unfold OrderedCharZeroField.sq
  rcases F.lt_total F.zero a with hpos | heq | hneg
  · exact F.lt_mul_pos a a hpos hpos
  · exact False.elim (ha heq.symm)
  · have hnp : F.lt F.zero (F.neg a) := F.neg_pos_of_lt_zero a hneg
    have hsq : F.lt F.zero (F.mul (F.neg a) (F.neg a)) := F.lt_mul_pos (F.neg a) (F.neg a) hnp hnp
    rw [F.neg_mul_neg] at hsq
    exact hsq

theorem OrderedCharZeroField.mul_nonneg (F : OrderedCharZeroField) (a b : F.R)
    (ha : F.le F.zero a) (hb : F.le F.zero b) : F.le F.zero (F.mul a b) := by
  rcases ha with h1 | h1
  · rcases hb with h2 | h2
    · exact Or.inl (F.lt_mul_pos a b h1 h2)
    · rw [← h2, F.mul_zero]; exact Or.inr rfl
  · rw [← h1, F.zero_mul]; exact Or.inr rfl

theorem OrderedCharZeroField.add_nonneg (F : OrderedCharZeroField) (a b : F.R)
    (ha : F.le F.zero a) (hb : F.le F.zero b) : F.le F.zero (F.add a b) := by
  have h := F.add_le_add F.zero a F.zero b ha hb
  rw [F.zero_add] at h
  exact h

theorem OrderedCharZeroField.add_pos_of_pos_of_nonneg (F : OrderedCharZeroField) (a b : F.R)
    (ha : F.lt F.zero a) (hb : F.le F.zero b) : F.lt F.zero (F.add a b) := by
  have h1 : F.le a (F.add a b) := by
    have h0 := F.le_add_left a F.zero b hb
    rw [F.add_zero] at h0
    exact h0
  exact F.lt_of_lt_of_le F.zero a (F.add a b) ha h1

theorem OrderedCharZeroField.sub_pos_of_lt (F : OrderedCharZeroField) (a b : F.R)
    (h : F.lt a b) : F.lt F.zero (F.sub b a) := by
  have h1 := F.lt_add_right a b (F.neg a) h
  rw [F.add_neg] at h1
  exact h1

theorem OrderedCharZeroField.lt_of_sub_pos (F : OrderedCharZeroField) (a b : F.R)
    (h : F.lt F.zero (F.sub b a)) : F.lt a b := by
  have h1 := F.lt_add_right F.zero (F.sub b a) a h
  rw [F.zero_add, F.sub_add_cancel] at h1
  exact h1

theorem OrderedCharZeroField.sub_nonneg_of_le (F : OrderedCharZeroField) (a b : F.R)
    (h : F.le a b) : F.le F.zero (F.sub b a) := by
  have h1 := F.le_add_right a b (F.neg a) h
  rw [F.add_neg] at h1
  exact h1

theorem OrderedCharZeroField.le_of_sub_nonneg (F : OrderedCharZeroField) (a b : F.R)
    (h : F.le F.zero (F.sub b a)) : F.le a b := by
  have h1 := F.le_add_right F.zero (F.sub b a) a h
  rw [F.zero_add, F.sub_add_cancel] at h1
  exact h1

theorem OrderedCharZeroField.mul_le_mul_of_nonneg_left (F : OrderedCharZeroField) (c a b : F.R)
    (hc : F.le F.zero c) (hab : F.le a b) : F.le (F.mul c a) (F.mul c b) := by
  have hsub : F.le F.zero (F.sub b a) := F.sub_nonneg_of_le a b hab
  have hmul : F.le F.zero (F.mul c (F.sub b a)) := F.mul_nonneg c (F.sub b a) hc hsub
  rw [F.mul_sub] at hmul
  exact F.le_of_sub_nonneg (F.mul c a) (F.mul c b) hmul

theorem OrderedCharZeroField.mul_le_mul_of_nonneg_right (F : OrderedCharZeroField) (a b c : F.R)
    (hab : F.le a b) (hc : F.le F.zero c) : F.le (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact F.mul_le_mul_of_nonneg_left c a b hc hab

theorem OrderedCharZeroField.mul_lt_mul_of_pos_left (F : OrderedCharZeroField) (c a b : F.R)
    (hc : F.lt F.zero c) (hab : F.lt a b) : F.lt (F.mul c a) (F.mul c b) := by
  have hsub : F.lt F.zero (F.sub b a) := F.sub_pos_of_lt a b hab
  have hmul : F.lt F.zero (F.mul c (F.sub b a)) := F.lt_mul_pos c (F.sub b a) hc hsub
  rw [F.mul_sub] at hmul
  exact F.lt_of_sub_pos (F.mul c a) (F.mul c b) hmul

theorem OrderedCharZeroField.mul_lt_mul_of_pos_right (F : OrderedCharZeroField) (c a b : F.R)
    (hc : F.lt F.zero c) (hab : F.lt a b) : F.lt (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact F.mul_lt_mul_of_pos_left c a b hc hab

theorem OrderedCharZeroField.mul_lt_mul_of_nonneg (F : OrderedCharZeroField) (a b c d : F.R)
    (ha : F.le F.zero a) (hab : F.lt a b) (hc : F.le F.zero c) (hcd : F.lt c d) :
    F.lt (F.mul a c) (F.mul b d) := by
  have hd : F.lt F.zero d := F.lt_of_le_of_lt F.zero c d hc hcd
  have h1 : F.le (F.mul a c) (F.mul a d) :=
    F.mul_le_mul_of_nonneg_left a c d ha (Or.inl hcd)
  have h2 : F.lt (F.mul a d) (F.mul b d) :=
    F.mul_lt_mul_of_pos_right d a b hd hab
  exact F.lt_of_le_of_lt (F.mul a c) (F.mul a d) (F.mul b d) h1 h2

theorem OrderedCharZeroField.lt_of_pos_of_sq_lt (F : OrderedCharZeroField) (u v : F.R)
    (hu : F.lt F.zero u) (hsq : F.lt (F.sq v) (F.sq u)) : F.lt v u := by
  rcases F.lt_total v u with hlt | heq | hgt
  · exact hlt
  · rw [heq] at hsq
    exact False.elim (F.lt_irrefl (F.sq u) hsq)
  · have hv : F.lt F.zero v := F.lt_trans F.zero u v hu hgt
    have huu : F.lt (F.sq u) (F.sq v) :=
      F.mul_lt_mul_of_nonneg u v u v (Or.inl hu) hgt (Or.inl hu) hgt
    exact False.elim (F.lt_irrefl (F.sq v) (F.lt_trans (F.sq v) (F.sq u) (F.sq v) hsq huu))

theorem OrderedCharZeroField.pos_add_of_sq_lt (F : OrderedCharZeroField) (u v : F.R)
    (hu : F.lt F.zero u) (hsq : F.lt (F.sq v) (F.sq u)) : F.lt F.zero (F.add u v) := by
  have hsqn : F.lt (F.sq (F.neg v)) (F.sq u) := by
    rw [F.sq_neg]
    exact hsq
  have hlt : F.lt (F.neg v) u := F.lt_of_pos_of_sq_lt u (F.neg v) hu hsqn
  have hadd := F.lt_add_right (F.neg v) u v hlt
  rw [F.neg_add] at hadd
  exact hadd

theorem OrderedCharZeroField.two_mul (F : OrderedCharZeroField) (a : F.R) :
    F.mul (F.ofNat 2) a = F.add a a := by
  change F.mul (F.add (F.add F.zero F.one) F.one) a = F.add a a
  rw [F.zero_add, F.right_distrib, F.one_mul]

theorem OrderedCharZeroField.two_pos (F : OrderedCharZeroField) :
    F.lt F.zero (F.ofNat 2) := by
  change F.lt F.zero (F.add (F.add F.zero F.one) F.one)
  rw [F.zero_add]
  exact F.add_pos_of_pos_of_nonneg F.one F.one F.zero_lt_one (Or.inl F.zero_lt_one)

theorem OrderedCharZeroField.ofNat_pos (F : OrderedCharZeroField) :
    (k : Nat) → F.lt F.zero (F.ofNat (k + 1))
  | 0 => by
    change F.lt F.zero (F.add F.zero F.one)
    rw [F.zero_add]
    exact F.zero_lt_one
  | k + 1 => by
    have ih := F.ofNat_pos k
    change F.lt F.zero (F.add (F.ofNat (k + 1)) F.one)
    exact F.add_pos_of_pos_of_nonneg (F.ofNat (k + 1)) F.one ih (Or.inl F.zero_lt_one)

theorem OrderedCharZeroField.ofNat_ne_zero (F : OrderedCharZeroField) (k : Nat) :
    F.ofNat (k + 1) ≠ F.zero :=
  F.ne_zero_of_pos (F.ofNat (k + 1)) (F.ofNat_pos k)

theorem OrderedCharZeroField.inv_mul_cancel (F : OrderedCharZeroField) (a : F.R)
    (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

theorem OrderedCharZeroField.mul_ne_zero (F : OrderedCharZeroField) (a b : F.R)
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  intro h
  have h1 := congrArg (fun t => F.mul (F.inv a) t) h
  rw [F.mul_zero, ← F.mul_assoc, F.inv_mul_cancel a ha, F.one_mul] at h1
  exact hb h1

theorem OrderedCharZeroField.eq_zero_of_mul_eq_zero_left (F : OrderedCharZeroField) (a b : F.R)
    (ha : a ≠ F.zero) (h : F.mul a b = F.zero) : b = F.zero := by
  have h1 := congrArg (fun t => F.mul (F.inv a) t) h
  rw [F.mul_zero, ← F.mul_assoc, F.inv_mul_cancel a ha, F.one_mul] at h1
  exact h1

-- ==========================================================================
-- Constructive Rational Model `QFrac` / `QRat` (`0` Classical.choice)
-- ==========================================================================

structure QFrac where
  num : Int
  den : Nat
  hden : 0 < den

def QFrac.eqv (a b : QFrac) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

theorem QFrac.den_int_pos (a : QFrac) : (0 : Int) < Int.ofNat a.den :=
  Int.ofNat_lt.mpr a.hden

theorem QFrac.den_int_ne_zero (a : QFrac) : Int.ofNat a.den ≠ 0 := by
  have h := QFrac.den_int_pos a
  omega

theorem QFrac.ofNat_mul_eq (m n : Nat) : Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := rfl

theorem QFrac.eqv_refl (a : QFrac) : QFrac.eqv a a := rfl

theorem QFrac.eqv_symm (a b : QFrac) (h : QFrac.eqv a b) : QFrac.eqv b a := h.symm

theorem QFrac.eqv_trans (a b c : QFrac) (hab : QFrac.eqv a b) (hbc : QFrac.eqv b c) :
    QFrac.eqv a c := by
  unfold QFrac.eqv at hab hbc ⊢
  have h1 : (a.num * Int.ofNat c.den) * Int.ofNat b.den =
      (c.num * Int.ofNat a.den) * Int.ofNat b.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat c.den) (Int.ofNat b.den),
        ← Int.mul_assoc, hab, Int.mul_assoc,
        Int.mul_comm (Int.ofNat a.den) (Int.ofNat c.den),
        ← Int.mul_assoc, hbc, Int.mul_assoc,
        Int.mul_comm (Int.ofNat b.den) (Int.ofNat a.den), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right (QFrac.den_int_ne_zero b) h1

def QFrac.zero : QFrac := ⟨0, 1, by omega⟩
def QFrac.one : QFrac := ⟨1, 1, by omega⟩

def QFrac.add (a b : QFrac) : QFrac :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den,
    Nat.mul_pos a.hden b.hden⟩

def QFrac.neg (a : QFrac) : QFrac :=
  ⟨-a.num, a.den, a.hden⟩

def QFrac.mul (a b : QFrac) : QFrac :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def QFrac.inv (a : QFrac) : QFrac :=
  match a.num with
  | Int.ofNat 0 => QFrac.zero
  | Int.ofNat (k + 1) => ⟨Int.ofNat a.den, k + 1, Nat.zero_lt_succ k⟩
  | Int.negSucc k => ⟨-(Int.ofNat a.den), k + 1, Nat.zero_lt_succ k⟩

def QFrac.lt (a b : QFrac) : Prop :=
  a.num * Int.ofNat b.den < b.num * Int.ofNat a.den

theorem QFrac.add_resp_left (a a' b : QFrac) (ha : QFrac.eqv a a') :
    QFrac.eqv (QFrac.add a b) (QFrac.add a' b) := by
  unfold QFrac.eqv at ha ⊢
  unfold QFrac.add
  rw [QFrac.ofNat_mul_eq, QFrac.ofNat_mul_eq, Int.add_mul, Int.add_mul]
  have h1 : a.num * Int.ofNat b.den * (Int.ofNat a'.den * Int.ofNat b.den) =
      a'.num * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat b.den) := by
    rw [← Int.mul_assoc, Int.mul_assoc a.num (Int.ofNat b.den) (Int.ofNat a'.den),
        Int.mul_comm (Int.ofNat b.den) (Int.ofNat a'.den),
        ← Int.mul_assoc a.num (Int.ofNat a'.den) (Int.ofNat b.den), ha,
        Int.mul_assoc a'.num (Int.ofNat a.den) (Int.ofNat b.den),
        Int.mul_comm (Int.ofNat a.den) (Int.ofNat b.den),
        ← Int.mul_assoc a'.num (Int.ofNat b.den) (Int.ofNat a.den), Int.mul_assoc,
        Int.mul_comm (Int.ofNat b.den) (Int.ofNat a.den)]
  have h2 : b.num * Int.ofNat a.den * (Int.ofNat a'.den * Int.ofNat b.den) =
      b.num * Int.ofNat a'.den * (Int.ofNat a.den * Int.ofNat b.den) := by
    rw [← Int.mul_assoc (b.num * Int.ofNat a.den),
        Int.mul_assoc b.num (Int.ofNat a.den) (Int.ofNat a'.den),
        Int.mul_comm (Int.ofNat a.den) (Int.ofNat a'.den),
        ← Int.mul_assoc b.num (Int.ofNat a'.den) (Int.ofNat a.den), Int.mul_assoc]
  rw [h1, h2]

theorem QFrac.add_comm_eqv (a b : QFrac) : QFrac.eqv (QFrac.add a b) (QFrac.add b a) := by
  change (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) * Int.ofNat (b.den * a.den) =
    (b.num * Int.ofNat a.den + a.num * Int.ofNat b.den) * Int.ofNat (a.den * b.den)
  rw [Int.add_comm (a.num * Int.ofNat b.den), Nat.mul_comm a.den b.den]

theorem QFrac.add_resp_right (a b b' : QFrac) (hb : QFrac.eqv b b') :
    QFrac.eqv (QFrac.add a b) (QFrac.add a b') :=
  QFrac.eqv_trans _ _ _ (QFrac.add_comm_eqv a b)
    (QFrac.eqv_trans _ _ _ (QFrac.add_resp_left b b' a hb) (QFrac.add_comm_eqv b' a))

theorem QFrac.neg_resp (a b : QFrac) (hab : QFrac.eqv a b) :
    QFrac.eqv (QFrac.neg a) (QFrac.neg b) := by
  unfold QFrac.eqv at hab ⊢
  unfold QFrac.neg
  rw [Int.neg_mul, Int.neg_mul, hab]

theorem QFrac.mul_resp_left (a a' b : QFrac) (ha : QFrac.eqv a a') :
    QFrac.eqv (QFrac.mul a b) (QFrac.mul a' b) := by
  unfold QFrac.eqv at ha ⊢
  unfold QFrac.mul
  rw [QFrac.ofNat_mul_eq, QFrac.ofNat_mul_eq]
  rw [← Int.mul_assoc (a.num * b.num), Int.mul_assoc a.num b.num (Int.ofNat a'.den),
      Int.mul_comm b.num (Int.ofNat a'.den), ← Int.mul_assoc a.num (Int.ofNat a'.den) b.num,
      ha, Int.mul_assoc a'.num (Int.ofNat a.den) b.num, Int.mul_comm (Int.ofNat a.den) b.num,
      ← Int.mul_assoc a'.num b.num (Int.ofNat a.den), Int.mul_assoc]

theorem QFrac.mul_comm_eqv (a b : QFrac) : QFrac.eqv (QFrac.mul a b) (QFrac.mul b a) := by
  change (a.num * b.num) * Int.ofNat (b.den * a.den) =
    (b.num * a.num) * Int.ofNat (a.den * b.den)
  rw [Int.mul_comm a.num b.num, Nat.mul_comm a.den b.den]

theorem QFrac.mul_resp_right (a b b' : QFrac) (hb : QFrac.eqv b b') :
    QFrac.eqv (QFrac.mul a b) (QFrac.mul a b') :=
  QFrac.eqv_trans _ _ _ (QFrac.mul_comm_eqv a b)
    (QFrac.eqv_trans _ _ _ (QFrac.mul_resp_left b b' a hb) (QFrac.mul_comm_eqv b' a))

theorem QFrac.inv_resp (a b : QFrac) (hab : QFrac.eqv a b) :
    QFrac.eqv (QFrac.inv a) (QFrac.inv b) := by
  unfold QFrac.eqv at hab
  unfold QFrac.inv
  cases ha : a.num with
  | ofNat n =>
    cases n with
    | zero =>
      cases hb : b.num with
      | ofNat m =>
        cases m with
        | zero => exact QFrac.eqv_refl QFrac.zero
        | succ m' =>
          rw [ha, hb] at hab
          have h0 : Int.ofNat 0 * Int.ofNat b.den = 0 := Int.zero_mul _
          rw [h0] at hab
          have hpos : (0 : Int) < Int.ofNat (m' + 1) * Int.ofNat a.den :=
            Int.mul_pos (Int.ofNat_lt.mpr (Nat.zero_lt_succ m')) (QFrac.den_int_pos a)
          rw [← hab] at hpos
          exact False.elim (Int.lt_irrefl 0 hpos)
      | negSucc m' =>
        rw [ha, hb] at hab
        have h0 : Int.ofNat 0 * Int.ofNat b.den = 0 := Int.zero_mul _
        rw [h0] at hab
        have hneg : Int.negSucc m' * Int.ofNat a.den < 0 :=
          Int.mul_neg_of_neg_of_pos (Int.negSucc_lt_zero m') (QFrac.den_int_pos a)
        rw [← hab] at hneg
        exact False.elim (Int.lt_irrefl 0 hneg)
    | succ n' =>
      cases hb : b.num with
      | ofNat m =>
        cases m with
        | zero =>
          rw [ha, hb] at hab
          have h0 : Int.ofNat 0 * Int.ofNat a.den = 0 := Int.zero_mul _
          rw [h0] at hab
          have hpos : (0 : Int) < Int.ofNat (n' + 1) * Int.ofNat b.den :=
            Int.mul_pos (Int.ofNat_lt.mpr (Nat.zero_lt_succ n')) (QFrac.den_int_pos b)
          rw [hab] at hpos
          exact False.elim (Int.lt_irrefl 0 hpos)
        | succ m' =>
          unfold QFrac.eqv
          rw [ha, hb] at hab
          rw [Int.mul_comm (Int.ofNat a.den), Int.mul_comm (Int.ofNat b.den)]
          exact hab.symm
      | negSucc m' =>
        rw [ha, hb] at hab
        have hpos : (0 : Int) < Int.ofNat (n' + 1) * Int.ofNat b.den :=
          Int.mul_pos (Int.ofNat_lt.mpr (Nat.zero_lt_succ n')) (QFrac.den_int_pos b)
        have hneg : Int.negSucc m' * Int.ofNat a.den < 0 :=
          Int.mul_neg_of_neg_of_pos (Int.negSucc_lt_zero m') (QFrac.den_int_pos a)
        rw [hab] at hpos
        exact False.elim (Int.lt_irrefl 0 (Int.lt_trans hpos hneg))
  | negSucc n' =>
    cases hb : b.num with
    | ofNat m =>
      cases m with
      | zero =>
        rw [ha, hb] at hab
        have h0 : Int.ofNat 0 * Int.ofNat a.den = 0 := Int.zero_mul _
        rw [h0] at hab
        have hneg : Int.negSucc n' * Int.ofNat b.den < 0 :=
          Int.mul_neg_of_neg_of_pos (Int.negSucc_lt_zero n') (QFrac.den_int_pos b)
        rw [hab] at hneg
        exact False.elim (Int.lt_irrefl 0 hneg)
      | succ m' =>
        rw [ha, hb] at hab
        have hneg : Int.negSucc n' * Int.ofNat b.den < 0 :=
          Int.mul_neg_of_neg_of_pos (Int.negSucc_lt_zero n') (QFrac.den_int_pos b)
        have hpos : (0 : Int) < Int.ofNat (m' + 1) * Int.ofNat a.den :=
          Int.mul_pos (Int.ofNat_lt.mpr (Nat.zero_lt_succ m')) (QFrac.den_int_pos a)
        rw [hab] at hneg
        exact False.elim (Int.lt_irrefl 0 (Int.lt_trans hpos hneg))
    | negSucc m' =>
      unfold QFrac.eqv
      rw [ha, hb] at hab
      have hns : ∀ k : Nat, Int.negSucc k = -(Int.ofNat (k + 1)) := fun _ => rfl
      rw [hns n', hns m', Int.neg_mul, Int.neg_mul] at hab
      have hpos_eq : Int.ofNat (n' + 1) * Int.ofNat b.den = Int.ofNat (m' + 1) * Int.ofNat a.den :=
        Int.neg_inj.mp hab
      rw [Int.neg_mul, Int.neg_mul, Int.mul_comm (Int.ofNat a.den), Int.mul_comm (Int.ofNat b.den), hpos_eq]

theorem QFrac.lt_resp_left (a a' b : QFrac) (ha : QFrac.eqv a a') (hlt : QFrac.lt a b) :
    QFrac.lt a' b := by
  unfold QFrac.eqv at ha
  unfold QFrac.lt at hlt ⊢
  have h1 : (a.num * Int.ofNat b.den) * Int.ofNat a'.den <
      (b.num * Int.ofNat a.den) * Int.ofNat a'.den :=
    Int.mul_lt_mul_of_pos_right hlt (QFrac.den_int_pos a')
  have hL : (a.num * Int.ofNat b.den) * Int.ofNat a'.den =
      (a'.num * Int.ofNat b.den) * Int.ofNat a.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den) (Int.ofNat a'.den),
        ← Int.mul_assoc, ha, Int.mul_assoc,
        Int.mul_comm (Int.ofNat a.den) (Int.ofNat b.den), ← Int.mul_assoc]
  have hR : (b.num * Int.ofNat a.den) * Int.ofNat a'.den =
      (b.num * Int.ofNat a'.den) * Int.ofNat a.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den) (Int.ofNat a'.den), ← Int.mul_assoc]
  rw [hL, hR] at h1
  exact Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt (QFrac.den_int_pos a))

theorem QFrac.lt_resp_right (a b b' : QFrac) (hb : QFrac.eqv b b') (hlt : QFrac.lt a b) :
    QFrac.lt a b' := by
  unfold QFrac.eqv at hb
  unfold QFrac.lt at hlt ⊢
  have h1 : (a.num * Int.ofNat b.den) * Int.ofNat b'.den <
      (b.num * Int.ofNat a.den) * Int.ofNat b'.den :=
    Int.mul_lt_mul_of_pos_right hlt (QFrac.den_int_pos b')
  have hL : (a.num * Int.ofNat b.den) * Int.ofNat b'.den =
      (a.num * Int.ofNat b'.den) * Int.ofNat b.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den) (Int.ofNat b'.den), ← Int.mul_assoc]
  have hR : (b.num * Int.ofNat a.den) * Int.ofNat b'.den =
      (b'.num * Int.ofNat a.den) * Int.ofNat b.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den) (Int.ofNat b'.den),
        ← Int.mul_assoc, hb, Int.mul_assoc,
        Int.mul_comm (Int.ofNat b.den) (Int.ofNat a.den), ← Int.mul_assoc]
  rw [hL, hR] at h1
  exact Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt (QFrac.den_int_pos b))

abbrev QRat : Type := Quot QFrac.eqv

def QRat.mk (n : Int) (d : Nat) (hd : 0 < d) : QRat :=
  Quot.mk QFrac.eqv ⟨n, d, hd⟩

theorem qrat_exact (a b : QFrac)
    (h : Quot.mk QFrac.eqv a = Quot.mk QFrac.eqv b) : QFrac.eqv a b := by
  let f : QRat → Prop := Quot.lift (fun x => QFrac.eqv a x) (by
    intro x y hxy
    exact propext ⟨fun hax => QFrac.eqv_trans a x y hax hxy,
                   fun hay => QFrac.eqv_trans a y x hay (QFrac.eqv_symm x y hxy)⟩)
  have ha : f (Quot.mk QFrac.eqv a) := QFrac.eqv_refl a
  rw [h] at ha
  exact ha

def QRat.zero : QRat := Quot.mk QFrac.eqv QFrac.zero
def QRat.one : QRat := Quot.mk QFrac.eqv QFrac.one

def QRat.add : QRat → QRat → QRat :=
  Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk QFrac.eqv (QFrac.add a b))
      (fun b b' hb => Quot.sound (QFrac.add_resp_right a b b' hb)))
    (fun a a' ha => funext (fun y => by
      induction y using Quot.ind with
      | _ b => exact Quot.sound (QFrac.add_resp_left a a' b ha)))

def QRat.neg : QRat → QRat :=
  Quot.lift (fun a => Quot.mk QFrac.eqv (QFrac.neg a))
    (fun a a' ha => Quot.sound (QFrac.neg_resp a a' ha))

def QRat.mul : QRat → QRat → QRat :=
  Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk QFrac.eqv (QFrac.mul a b))
      (fun b b' hb => Quot.sound (QFrac.mul_resp_right a b b' hb)))
    (fun a a' ha => funext (fun y => by
      induction y using Quot.ind with
      | _ b => exact Quot.sound (QFrac.mul_resp_left a a' b ha)))

def QRat.inv : QRat → QRat :=
  Quot.lift (fun a => Quot.mk QFrac.eqv (QFrac.inv a))
    (fun a a' ha => Quot.sound (QFrac.inv_resp a a' ha))

def QRat.lt : QRat → QRat → Prop :=
  Quot.lift
    (fun a => Quot.lift (fun b => QFrac.lt a b)
      (fun b b' hb => propext ⟨QFrac.lt_resp_right a b b' hb,
                               QFrac.lt_resp_right a b' b (QFrac.eqv_symm b b' hb)⟩))
    (fun a a' ha => funext (fun y => by
      induction y using Quot.ind with
      | _ b => exact propext ⟨QFrac.lt_resp_left a a' b ha,
                              QFrac.lt_resp_left a' a b (QFrac.eqv_symm a a' ha)⟩))

def QRat.decLt (x y : QRat) : Decidable (QRat.lt x y) :=
  Quot.recOnSubsingleton x (fun a =>
    Quot.recOnSubsingleton y (fun b =>
      inferInstanceAs (Decidable (a.num * Int.ofNat b.den < b.num * Int.ofNat a.den))))

def QRat.decEq (x y : QRat) : Decidable (x = y) :=
  Quot.recOnSubsingleton x (fun a =>
    Quot.recOnSubsingleton y (fun b =>
      if h : a.num * Int.ofNat b.den = b.num * Int.ofNat a.den then
        isTrue (Quot.sound h)
      else
        isFalse (fun heq => h (qrat_exact a b heq))))

def qField : OrderedCharZeroField where
  R := QRat
  zero := QRat.zero
  one := QRat.one
  add := QRat.add
  neg := QRat.neg
  mul := QRat.mul
  inv := QRat.inv
  lt := QRat.lt
  add_comm := by
    intro x y
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b => exact Quot.sound (QFrac.add_comm_eqv a b)
  add_assoc := by
    intro x y z
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        induction z using Quot.ind with
        | _ c =>
          apply Quot.sound
          change ((a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) * Int.ofNat c.den +
            c.num * Int.ofNat (a.den * b.den)) * Int.ofNat (a.den * (b.den * c.den)) =
            (a.num * Int.ofNat (b.den * c.den) +
            (b.num * Int.ofNat c.den + c.num * Int.ofNat b.den) * Int.ofNat a.den) *
            Int.ofNat (a.den * b.den * c.den)
          have hden : Int.ofNat (a.den * (b.den * c.den)) = Int.ofNat (a.den * b.den * c.den) := by
            rw [Nat.mul_assoc]
          rw [hden]
          apply congrArg (fun u => u * Int.ofNat (a.den * b.den * c.den))
          rw [QFrac.ofNat_mul_eq, QFrac.ofNat_mul_eq, Int.add_mul, Int.add_mul,
              Int.mul_assoc a.num, Int.mul_assoc b.num, Int.mul_assoc b.num,
              Int.mul_assoc c.num, Int.add_assoc,
              Int.mul_comm (Int.ofNat c.den) (Int.ofNat a.den),
              Int.mul_comm (Int.ofNat b.den) (Int.ofNat a.den)]
  zero_add := by
    intro x
    induction x using Quot.ind with
    | _ a =>
      apply Quot.sound
      change (0 * Int.ofNat a.den + a.num * 1) * Int.ofNat a.den =
        a.num * Int.ofNat (1 * a.den)
      rw [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]
  add_neg := by
    intro x
    induction x using Quot.ind with
    | _ a =>
      apply Quot.sound
      change (a.num * Int.ofNat a.den + (-a.num) * Int.ofNat a.den) * 1 =
        0 * Int.ofNat (a.den * a.den)
      rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]
  mul_comm := by
    intro x y
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b => exact Quot.sound (QFrac.mul_comm_eqv a b)
  mul_assoc := by
    intro x y z
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        induction z using Quot.ind with
        | _ c =>
          apply Quot.sound
          change (a.num * b.num * c.num) * Int.ofNat (a.den * (b.den * c.den)) =
            (a.num * (b.num * c.num)) * Int.ofNat (a.den * b.den * c.den)
          rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc]
  one_mul := by
    intro x
    induction x using Quot.ind with
    | _ a =>
      apply Quot.sound
      change (1 * a.num) * Int.ofNat a.den = a.num * Int.ofNat (1 * a.den)
      rw [Int.one_mul, Nat.one_mul]
  left_distrib := by
    intro x y z
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        induction z using Quot.ind with
        | _ c =>
          apply Quot.sound
          change (a.num * (b.num * Int.ofNat c.den + c.num * Int.ofNat b.den)) *
            Int.ofNat (a.den * b.den * (a.den * c.den)) =
            (a.num * b.num * Int.ofNat (a.den * c.den) +
            a.num * c.num * Int.ofNat (a.den * b.den)) *
            Int.ofNat (a.den * (b.den * c.den))
          rw [Int.mul_add, QFrac.ofNat_mul_eq, QFrac.ofNat_mul_eq, QFrac.ofNat_mul_eq,
              QFrac.ofNat_mul_eq, QFrac.ofNat_mul_eq, Int.add_mul, Int.add_mul]
          have h1 : a.num * (b.num * Int.ofNat c.den) *
              (Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat c.den)) =
              a.num * b.num * (Int.ofNat a.den * Int.ofNat c.den) *
              (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) := by
            rw [← Int.mul_assoc a.num b.num (Int.ofNat c.den)]
            have ha : Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat c.den) =
                (Int.ofNat a.den * Int.ofNat c.den) * (Int.ofNat a.den * Int.ofNat b.den) :=
              Int.mul_comm _ _
            rw [ha, Int.mul_assoc (a.num * b.num) (Int.ofNat c.den),
                Int.mul_comm (Int.ofNat c.den) (Int.ofNat a.den * Int.ofNat c.den * (Int.ofNat a.den * Int.ofNat b.den)),
                Int.mul_assoc (Int.ofNat a.den * Int.ofNat c.den) (Int.ofNat a.den * Int.ofNat b.den) (Int.ofNat c.den),
                Int.mul_assoc (Int.ofNat a.den) (Int.ofNat b.den) (Int.ofNat c.den),
                ← Int.mul_assoc (a.num * b.num)]
          have h2 : a.num * (c.num * Int.ofNat b.den) *
              (Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat c.den)) =
              a.num * c.num * (Int.ofNat a.den * Int.ofNat b.den) *
              (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) := by
            rw [← Int.mul_assoc a.num c.num (Int.ofNat b.den),
                Int.mul_assoc (a.num * c.num) (Int.ofNat b.den),
                Int.mul_comm (Int.ofNat b.den) (Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat c.den)),
                Int.mul_assoc (Int.ofNat a.den * Int.ofNat b.den) (Int.ofNat a.den * Int.ofNat c.den) (Int.ofNat b.den),
                Int.mul_assoc (Int.ofNat a.den) (Int.ofNat c.den) (Int.ofNat b.den),
                Int.mul_comm (Int.ofNat c.den) (Int.ofNat b.den),
                ← Int.mul_assoc (a.num * c.num)]
          rw [h1, h2]
  mul_inv_cancel := by
    intro x hx
    induction x using Quot.ind with
    | _ a =>
      have hne : a.num ≠ 0 := by
        intro hz
        apply hx
        apply Quot.sound
        change a.num * Int.ofNat 1 = 0 * Int.ofNat a.den
        rw [hz, Int.zero_mul, Int.zero_mul]
      apply Quot.sound
      change QFrac.eqv (QFrac.mul a (QFrac.inv a)) QFrac.one
      cases ha : a.num with
      | ofNat n =>
        cases n with
        | zero => exact False.elim (hne ha)
        | succ n' =>
          have hinv : QFrac.inv a = ⟨Int.ofNat a.den, n' + 1, Nat.zero_lt_succ n'⟩ := by
            unfold QFrac.inv
            rw [ha]
          rw [hinv]
          change (a.num * Int.ofNat a.den) * 1 = 1 * Int.ofNat (a.den * (n' + 1))
          rw [ha, QFrac.ofNat_mul_eq, Int.mul_one, Int.one_mul, Int.mul_comm]
      | negSucc n' =>
        have hinv : QFrac.inv a = ⟨-(Int.ofNat a.den), n' + 1, Nat.zero_lt_succ n'⟩ := by
          unfold QFrac.inv
          rw [ha]
        rw [hinv]
        change (a.num * (-(Int.ofNat a.den))) * 1 = 1 * Int.ofNat (a.den * (n' + 1))
        rw [ha, QFrac.ofNat_mul_eq, Int.mul_one, Int.one_mul]
        have hns : Int.negSucc n' = -(Int.ofNat (n' + 1)) := rfl
        rw [hns, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_comm]
  zero_lt_one := by
    change (0 : Int) * 1 < 1 * 1
    omega
  lt_irrefl := by
    intro x h
    induction x using Quot.ind with
    | _ a =>
      change a.num * Int.ofNat a.den < a.num * Int.ofNat a.den at h
      omega
  lt_trans := by
    intro x y z hxy hyz
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        induction z using Quot.ind with
        | _ c =>
          change a.num * Int.ofNat b.den < b.num * Int.ofNat a.den at hxy
          change b.num * Int.ofNat c.den < c.num * Int.ofNat b.den at hyz
          change a.num * Int.ofNat c.den < c.num * Int.ofNat a.den
          have h1 : (a.num * Int.ofNat b.den) * Int.ofNat c.den <
              (b.num * Int.ofNat a.den) * Int.ofNat c.den :=
            Int.mul_lt_mul_of_pos_right hxy (QFrac.den_int_pos c)
          have h2 : (b.num * Int.ofNat c.den) * Int.ofNat a.den <
              (c.num * Int.ofNat b.den) * Int.ofNat a.den :=
            Int.mul_lt_mul_of_pos_right hyz (QFrac.den_int_pos a)
          have hmid : (b.num * Int.ofNat a.den) * Int.ofNat c.den =
              (b.num * Int.ofNat c.den) * Int.ofNat a.den := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den) (Int.ofNat c.den), ← Int.mul_assoc]
          have h3 : (a.num * Int.ofNat b.den) * Int.ofNat c.den <
              (c.num * Int.ofNat b.den) * Int.ofNat a.den := by
            rw [hmid] at h1
            exact Int.lt_trans h1 h2
          have hL : (a.num * Int.ofNat b.den) * Int.ofNat c.den =
              (a.num * Int.ofNat c.den) * Int.ofNat b.den := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den) (Int.ofNat c.den), ← Int.mul_assoc]
          have hR : (c.num * Int.ofNat b.den) * Int.ofNat a.den =
              (c.num * Int.ofNat a.den) * Int.ofNat b.den := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den) (Int.ofNat a.den), ← Int.mul_assoc]
          rw [hL, hR] at h3
          exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt (QFrac.den_int_pos b))
  lt_add_left := by
    intro x y z hyz
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        induction z using Quot.ind with
        | _ c =>
          change b.num * Int.ofNat c.den < c.num * Int.ofNat b.den at hyz
          change (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) * Int.ofNat (a.den * c.den) <
            (a.num * Int.ofNat c.den + c.num * Int.ofNat a.den) * Int.ofNat (a.den * b.den)
          rw [QFrac.ofNat_mul_eq, QFrac.ofNat_mul_eq, Int.add_mul, Int.add_mul]
          have heq : a.num * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat c.den) =
              a.num * Int.ofNat c.den * (Int.ofNat a.den * Int.ofNat b.den) := by
            rw [Int.mul_assoc a.num, Int.mul_assoc a.num,
                ← Int.mul_assoc (Int.ofNat b.den), Int.mul_comm (Int.ofNat b.den) (Int.ofNat a.den),
                Int.mul_assoc (Int.ofNat a.den) (Int.ofNat b.den) (Int.ofNat c.den),
                Int.mul_comm (Int.ofNat b.den) (Int.ofNat c.den),
                ← Int.mul_assoc (Int.ofNat a.den) (Int.ofNat c.den) (Int.ofNat b.den),
                Int.mul_comm (Int.ofNat a.den) (Int.ofNat c.den),
                Int.mul_assoc (Int.ofNat c.den) (Int.ofNat a.den) (Int.ofNat b.den)]
          have hpos_a2 : (0 : Int) < Int.ofNat a.den * Int.ofNat a.den :=
            Int.mul_pos (QFrac.den_int_pos a) (QFrac.den_int_pos a)
          have hlt2 : (b.num * Int.ofNat c.den) * (Int.ofNat a.den * Int.ofNat a.den) <
              (c.num * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat a.den) :=
            Int.mul_lt_mul_of_pos_right hyz hpos_a2
          have hL : b.num * Int.ofNat a.den * (Int.ofNat a.den * Int.ofNat c.den) =
              (b.num * Int.ofNat c.den) * (Int.ofNat a.den * Int.ofNat a.den) := by
            rw [Int.mul_assoc b.num, ← Int.mul_assoc (Int.ofNat a.den) (Int.ofNat a.den),
                Int.mul_comm (Int.ofNat a.den * Int.ofNat a.den) (Int.ofNat c.den), ← Int.mul_assoc]
          have hR : c.num * Int.ofNat a.den * (Int.ofNat a.den * Int.ofNat b.den) =
              (c.num * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat a.den) := by
            rw [Int.mul_assoc c.num, ← Int.mul_assoc (Int.ofNat a.den) (Int.ofNat a.den),
                Int.mul_comm (Int.ofNat a.den * Int.ofNat a.den) (Int.ofNat b.den), ← Int.mul_assoc]
          rw [heq, hL, hR]
          exact Int.add_lt_add_left hlt2 _
  lt_mul_pos := by
    intro x y hx hy
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        change (0 : Int) * Int.ofNat a.den < a.num * 1 at hx
        change (0 : Int) * Int.ofNat b.den < b.num * 1 at hy
        change (0 : Int) * Int.ofNat (a.den * b.den) < (a.num * b.num) * 1
        rw [Int.zero_mul, Int.mul_one] at hx hy ⊢
        exact Int.mul_pos hx hy
  lt_total := by
    intro x y
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        change a.num * Int.ofNat b.den < b.num * Int.ofNat a.den ∨
          Quot.mk QFrac.eqv a = Quot.mk QFrac.eqv b ∨
          b.num * Int.ofNat a.den < a.num * Int.ofNat b.den
        rcases Int.lt_trichotomy (a.num * Int.ofNat b.den) (b.num * Int.ofNat a.den) with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl (Quot.sound h2))
        · exact Or.inr (Or.inr h3)

def QRat.ofInt (z : Int) : qField.R :=
  Quot.mk QFrac.eqv ⟨z, 1, Nat.zero_lt_one⟩

theorem qField_ofNat_eq (n : Nat) : qField.ofNat n = QRat.mk (Int.ofNat n) 1 (by omega) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change qField.add (qField.ofNat k) qField.one = QRat.mk (Int.ofNat (k + 1)) 1 (by omega)
    rw [ih]
    apply Quot.sound
    change (Int.ofNat k * 1 + 1 * 1) * 1 = Int.ofNat (k + 1) * 1
    have hstep : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
    rw [hstep]
    omega

-- ==========================================================================
-- Constructive Finite Sums & Inner Products
-- ==========================================================================

def finSum (F : OrderedCharZeroField) : (n : Nat) → (Fin n → F.R) → F.R
  | 0, _ => F.zero
  | n + 1, f => F.add (finSum F n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

theorem finSum_congr (F : OrderedCharZeroField) :
    (n : Nat) → (f g : Fin n → F.R) → (∀ i, f i = g i) →
    finSum F n f = finSum F n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    unfold finSum
    have ih := finSum_congr F n (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    rw [ih, h ⟨n, Nat.lt_succ_self n⟩]

theorem finSum_zero (F : OrderedCharZeroField) :
    (n : Nat) → finSum F n (fun _ => F.zero) = F.zero
  | 0 => rfl
  | n + 1 => by
    unfold finSum
    rw [finSum_zero F n, F.zero_add]

theorem finSum_add (F : OrderedCharZeroField) :
    (n : Nat) → (f g : Fin n → F.R) →
    finSum F n (fun i => F.add (f i) (g i)) = F.add (finSum F n f) (finSum F n g)
  | 0, _, _ => (F.zero_add F.zero).symm
  | n + 1, f, g => by
    unfold finSum
    rw [finSum_add F n (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [F.add_assoc, ← F.add_assoc (finSum F n (fun i => g i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩),
        F.add_comm (finSum F n (fun i => g i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩),
        F.add_assoc (f ⟨n, Nat.lt_succ_self n⟩), ← F.add_assoc]

theorem finSum_smul (F : OrderedCharZeroField) (c : F.R) :
    (n : Nat) → (f : Fin n → F.R) →
    finSum F n (fun i => F.mul c (f i)) = F.mul c (finSum F n f)
  | 0, _ => (F.mul_zero c).symm
  | n + 1, f => by
    unfold finSum
    rw [finSum_smul F c n (fun i => f i.castSucc), ← F.left_distrib]

theorem finSum_smul_right (F : OrderedCharZeroField) (c : F.R) (n : Nat) (f : Fin n → F.R) :
    finSum F n (fun i => F.mul (f i) c) = F.mul (finSum F n f) c := by
  have h1 : finSum F n (fun i => F.mul (f i) c) = finSum F n (fun i => F.mul c (f i)) :=
    finSum_congr F n _ _ (fun i => F.mul_comm (f i) c)
  rw [h1, finSum_smul, F.mul_comm]

theorem finSum_neg (F : OrderedCharZeroField) :
    (n : Nat) → (f : Fin n → F.R) →
    finSum F n (fun i => F.neg (f i)) = F.neg (finSum F n f)
  | 0, _ => F.neg_zero.symm
  | n + 1, f => by
    unfold finSum
    rw [finSum_neg F n (fun i => f i.castSucc), ← F.neg_add_distrib]

theorem finSum_sub (F : OrderedCharZeroField) (n : Nat) (f g : Fin n → F.R) :
    finSum F n (fun i => F.sub (f i) (g i)) = F.sub (finSum F n f) (finSum F n g) := by
  unfold OrderedCharZeroField.sub
  rw [finSum_add, finSum_neg]

theorem finSum_const (F : OrderedCharZeroField) (c : F.R) :
    (n : Nat) → finSum F n (fun _ => c) = F.mul (F.ofNat n) c
  | 0 => (F.zero_mul c).symm
  | n + 1 => by
    unfold finSum OrderedCharZeroField.ofNat
    rw [finSum_const F c n, F.right_distrib, F.one_mul]

theorem finSum_nonneg (F : OrderedCharZeroField) :
    (n : Nat) → (f : Fin n → F.R) → (∀ i, F.le F.zero (f i)) →
    F.le F.zero (finSum F n f)
  | 0, _, _ => Or.inr rfl
  | n + 1, f, h => by
    unfold finSum
    exact F.add_nonneg _ _ (finSum_nonneg F n (fun i => f i.castSucc) (fun i => h i.castSucc))
      (h ⟨n, Nat.lt_succ_self n⟩)

theorem finSum_pos_of_nonneg_of_pos (F : OrderedCharZeroField) :
    (n : Nat) → (f : Fin n → F.R) → (∀ i, F.le F.zero (f i)) →
    (k : Fin n) → F.lt F.zero (f k) → F.lt F.zero (finSum F n f)
  | 0, _, _, k, _ => Fin.elim0 k
  | n + 1, f, hnn, k, hpos => by
    unfold finSum
    if hlt : k.val < n then
      have hk : (⟨k.val, hlt⟩ : Fin n).castSucc = k := Fin.ext rfl
      have hpos' : F.lt F.zero (f (⟨k.val, hlt⟩ : Fin n).castSucc) := by rw [hk]; exact hpos
      have ih := finSum_pos_of_nonneg_of_pos F n (fun i => f i.castSucc)
        (fun i => hnn i.castSucc) ⟨k.val, hlt⟩ hpos'
      exact F.add_pos_of_pos_of_nonneg _ _ ih (hnn ⟨n, Nat.lt_succ_self n⟩)
    else
      have hk : k = ⟨n, Nat.lt_succ_self n⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ k.isLt) (Nat.not_lt.mp hlt))
      rw [← hk, F.add_comm]
      exact F.add_pos_of_pos_of_nonneg _ _ hpos
        (finSum_nonneg F n (fun i => f i.castSucc) (fun i => hnn i.castSucc))

theorem finSum_eq_zero_iff_of_nonneg (F : OrderedCharZeroField) :
    (n : Nat) → (f : Fin n → F.R) → (∀ i, F.le F.zero (f i)) →
    (finSum F n f = F.zero ↔ ∀ i, f i = F.zero)
  | 0, _, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, f, hnn => by
    constructor
    · intro hsum i
      rcases F.lt_total F.zero (f i) with hpos | heq | hneg
      · have htot := finSum_pos_of_nonneg_of_pos F (n + 1) f hnn i hpos
        rw [hsum] at htot
        exact False.elim (F.lt_irrefl F.zero htot)
      · exact heq.symm
      · exact False.elim (F.not_lt_of_le F.zero (f i) (hnn i) hneg)
    · intro hall
      have h0 : finSum F (n + 1) f = finSum F (n + 1) (fun _ => F.zero) :=
        finSum_congr F (n + 1) f (fun _ => F.zero) hall
      rw [h0, finSum_zero]

theorem finSum_swap (F : OrderedCharZeroField) :
    (m n : Nat) → (f : Fin m → Fin n → F.R) →
    finSum F m (fun i => finSum F n (fun j => f i j)) =
    finSum F n (fun j => finSum F m (fun i => f i j))
  | 0, n, _ => (finSum_zero F n).symm
  | m + 1, n, f => by
    change F.add (finSum F m (fun i => finSum F n (fun j => f i.castSucc j)))
                 (finSum F n (fun j => f ⟨m, Nat.lt_succ_self m⟩ j)) =
           finSum F n (fun j => F.add (finSum F m (fun i => f i.castSucc j))
                                      (f ⟨m, Nat.lt_succ_self m⟩ j))
    rw [finSum_swap F m n (fun i j => f i.castSucc j), ← finSum_add]

def dotProd (F : OrderedCharZeroField) (d : Nat) (u v : Fin d → F.R) : F.R :=
  finSum F d (fun i => F.mul (u i) (v i))

def sqNorm (F : OrderedCharZeroField) (d : Nat) (u : Fin d → F.R) : F.R :=
  dotProd F d u u

theorem dotProd_comm (F : OrderedCharZeroField) (d : Nat) (u v : Fin d → F.R) :
    dotProd F d u v = dotProd F d v u :=
  finSum_congr F d _ _ (fun i => F.mul_comm (u i) (v i))

theorem dotProd_add_right (F : OrderedCharZeroField) (d : Nat) (u v w : Fin d → F.R) :
    dotProd F d u (fun i => F.add (v i) (w i)) = F.add (dotProd F d u v) (dotProd F d u w) := by
  unfold dotProd
  have h : (fun i => F.mul (u i) (F.add (v i) (w i))) =
      (fun i => F.add (F.mul (u i) (v i)) (F.mul (u i) (w i))) := by
    funext i
    exact F.left_distrib (u i) (v i) (w i)
  rw [h, finSum_add]

theorem dotProd_smul_left (F : OrderedCharZeroField) (d : Nat) (c : F.R) (u v : Fin d → F.R) :
    dotProd F d (fun i => F.mul c (u i)) v = F.mul c (dotProd F d u v) := by
  unfold dotProd
  have h : (fun i => F.mul (F.mul c (u i)) (v i)) = (fun i => F.mul c (F.mul (u i) (v i))) := by
    funext i
    exact F.mul_assoc c (u i) (v i)
  rw [h, finSum_smul]

theorem sqNorm_nonneg (F : OrderedCharZeroField) (d : Nat) (u : Fin d → F.R) :
    F.le F.zero (sqNorm F d u) :=
  finSum_nonneg F d (fun i => F.mul (u i) (u i)) (fun i => F.sq_nonneg (u i))

end SilverPolytope
