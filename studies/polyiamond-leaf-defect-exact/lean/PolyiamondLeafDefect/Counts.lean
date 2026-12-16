import PolyiamondLeafDefect.Chain

namespace Polyiamond

inductive Dir where | h | v | diag
  deriving DecidableEq

def focus (m : Triple) : Dir → Triple
  | .h => m
  | .v => m.flip
  | .diag => m.turn

def count (m : Triple) (i : Dir) := (focus m i).a

theorem focus_total (m : Triple) (i) : (focus m i).total = m.total := by
  cases i with
  | h => rfl
  | v => exact total_flip m
  | diag => exact total_turn m

theorem focus_loss (m : Triple) (i) : (focus m i).loss = m.loss := by
  cases i with
  | h => rfl
  | v => exact loss_flip m
  | diag => exact loss_turn m

def Separate (u v : Triple) : Prop :=
  ∀ i j, i ≠ j → 2 ≤ count u i → 1 ≤ count v j → False

theorem focus_separate {u v} (h : Separate u v) (i : Dir) :
    Separate (focus u i) (focus v i) := by
  intro j k ne
  let perm (t : Dir) := match i,t with
    | .h,r => r
    | .v,.h => Dir.v | .v,.v => Dir.h | .v,.diag => Dir.diag
    | .diag,.h => Dir.diag | .diag,.v => Dir.h | .diag,.diag => Dir.v
  have eq (w : Triple) (t : Dir) : count (focus w i) t = count w (perm t) := by
    cases i <;> cases t <;> rfl
  rw [eq,eq]
  apply h
  intro e
  apply ne
  cases i <;> cases j <;> cases k <;> first | rfl | contradiction

theorem alternatives (m : Triple) : m.total ≤ 3 ∨ ∃ i, 2 ≤ count m i := by
  cases Nat.lt_or_ge m.a 2 with
  | inr h => exact .inr ⟨.h,h⟩
  | inl a =>
    cases Nat.lt_or_ge m.b 2 with
    | inr h => exact .inr ⟨.v,h⟩
    | inl b =>
      cases Nat.lt_or_ge m.c 2 with
      | inr h => exact .inr ⟨.diag,h⟩
      | inl c => exact .inl (plus (plus (Nat.le_of_lt_succ a) (Nat.le_of_lt_succ b))
          (Nat.le_of_lt_succ c))

theorem empty_others {u v} (h : Separate u v) (rep : 2 ≤ u.a) : v.total = v.a := by
  have b : v.b = 0 := Nat.eq_zero_of_not_pos (h .h .v (by decide) rep)
  have c : v.c = 0 := Nat.eq_zero_of_not_pos (h .h .diag (by decide) rep)
  unfold Triple.total; rw [b,c]; rfl

theorem few_others {u v} (h : Separate u v) (pos : 1 ≤ v.a) :
    u.total ≤ u.a+2 := by
  have b : u.b ≤ 1 := Nat.le_of_not_gt (fun g => h .v .h (by decide) g pos)
  have c : u.c ≤ 1 := Nat.le_of_not_gt (fun g => h .diag .h (by decide) g pos)
  unfold Triple.total
  balance (plus b c) pad u.a cancel 0

theorem halve {a b : Nat} (h : a+a ≤ b+b) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inl g => exact False.elim (Nat.not_le_of_lt (Nat.add_lt_add g g) h)
  | inr g => exact g

theorem two_classes {u v : Triple} {D : Nat} (hu : u.loss ≤ D) (hv : v.loss ≤ D) :
    u.a+v.a ≤ D+5 := by
  apply halve
  balance (plus (Nat.le_trans (first_double u) (Nat.add_le_add_right hu 5))
    (Nat.le_trans (first_double v) (Nat.add_le_add_right hv 5))) pad 0 cancel 0

theorem repeated_bound {u v : Triple} {D : Nat} (hu : u.loss ≤ D) (hv : v.loss ≤ D)
    (h : Separate u v) (g : Separate v u) (rep : 2 ≤ u.a) :
    u.total+v.total ≤ D+6 := by
  rw [empty_others h rep]
  cases va : v.a with
  | zero => exact Nat.le_trans (total_bound u) (Nat.add_le_add_right hu 6)
  | succ k =>
    cases k with
    | zero =>
      have t := Nat.le_trans (few_others h (Nat.le_of_eq va.symm))
        (Nat.add_le_add_right (Nat.le_trans (first_bound u) (Nat.add_le_add_right hu 2)) 2)
      exact Nat.le_trans (Nat.succ_le_succ t) (Nat.le_succ _)
    | succ k =>
      have e : 2 ≤ v.a := by rw [va]; exact Nat.add_le_add_right (Nat.zero_le k) 2
      rw [empty_others g e, ← va]
      exact Nat.le_trans (two_classes hu hv) (Nat.le_succ _)

theorem focus_bound {u v : Triple} {D : Nat} (hu : u.loss ≤ D) (hv : v.loss ≤ D)
    (h : Separate u v) (g : Separate v u) (i : Dir) (rep : 2 ≤ count u i) :
    u.total+v.total ≤ D+6 := by
  rw [← focus_total u i,← focus_total v i]
  exact repeated_bound (by rw [focus_loss]; exact hu) (by rw [focus_loss]; exact hv)
    (focus_separate h i) (focus_separate g i) rep

theorem counts_bound {u v : Triple} {D : Nat} (hu : u.loss ≤ D) (hv : v.loss ≤ D)
    (h : Separate u v) (g : Separate v u) : u.total+v.total ≤ D+6 := by
  cases alternatives u with
  | inr rep =>
    obtain ⟨i,r⟩ := rep
    exact focus_bound hu hv h g i r
  | inl a =>
    cases alternatives v with
    | inr rep =>
      obtain ⟨i,r⟩ := rep
      rw [Nat.add_comm]; exact focus_bound hv hu g h i r
    | inl b => exact Nat.le_trans (plus a b) (Nat.le_add_left 6 D)

end Polyiamond
