import PerfectPolycubeCycleObstruction.Graph

namespace Poly

-- In a connected growth order, a unit edge either crosses a fresh level
-- (width gain one) or an old one (gain zero). A level encodes axis and height.
def gain : List Nat → Nat
  | [] => 0
  | x::xs => gain xs + (if xs.any (fun y => x == y) then 0 else 1)

inductive Distinct : List Nat → Prop
  | nil : Distinct []
  | cons {x xs} : (¬ Has x xs) → Distinct xs → Distinct (x::xs)

theorem sameLevel (n : Nat) : (n == n) = true := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem seenLevel {x xs} (h : Has x xs) : xs.any (fun y => x == y) = true := by
  induction xs with
  | nil => exact False.elim h
  | cons a as ih =>
    cases h with
    | inl e =>
      cases e
      change ((x == x) || as.any (fun y => x == y)) = true
      rw [show (x == x) = true from sameLevel x]
      rfl
    | inr k =>
      change ((x == a) || as.any (fun y => x == y)) = true
      rw [ih k]
      cases x == a <;> rfl

theorem widthBound (xs : List Nat) : gain xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    change gain xs + (if xs.any (fun y => x == y) then 0 else 1) ≤ xs.length+1
    cases xs.any (fun y => x == y) with
    | true => exact Nat.le_trans ih (Nat.le_succ _)
    | false => exact Nat.succ_le_succ ih

theorem tightLevels {xs : List Nat} (h : gain xs = xs.length) : Distinct xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    change gain xs + (if xs.any (fun y => x == y) then 0 else 1) = xs.length+1 at h
    cases e : xs.any (fun y => x == y) with
    | false =>
      rw [e] at h
      exact .cons (fun k => Bool.noConfusion (e.symm.trans (seenLevel k)))
        (ih (Nat.succ.inj h))
    | true =>
      rw [e] at h
      have l : gain xs = xs.length+1 := h
      exact False.elim (Nat.not_lt_of_le (widthBound xs) (Nat.le_of_eq l.symm))

-- Project a path to one coordinate, suppressing stationary steps. Each
-- crossing records its lower endpoint, with heights translated to Nat.
inductive Walk : Nat → Nat → List Nat → Prop
  | stop (x) : Walk x x []
  | up {x y xs} : Walk (x+1) y xs → Walk x y (x::xs)
  | down {x y xs} : Walk x y xs → Walk (x+1) y (x::xs)

inductive Rising : Nat → Nat → List Nat → Prop
  | stop (x) : Rising x x []
  | step {x y xs} : Rising (x+1) y xs → Rising x y (x::xs)

inductive Falling : Nat → Nat → List Nat → Prop
  | stop (x) : Falling x x []
  | step {x y xs} : Falling x y xs → Falling (x+1) y (x::xs)

theorem risingLength {x y xs} (h : Rising x y xs) : x + xs.length = y := by
  induction h with
  | stop => rfl
  | step _ ih => rw [List.length_cons, Nat.add_succ, ← Nat.succ_add]; exact ih

theorem fallingLength {x y xs} (h : Falling x y xs) : y + xs.length = x := by
  induction h with
  | stop => rfl
  | step _ ih => exact congrArg Nat.succ ih

theorem noDown {x y xs} (h : Falling (x+1) y xs) (k : ¬ Has x xs) :
    Rising (x+1) y xs := by
  generalize e : x+1 = z at h ⊢
  cases h with
  | stop => exact .stop _
  | step => exact False.elim (k (Or.inl (Nat.succ.inj e)))

theorem noUp {x y xs} (h : Rising x y xs) (k : ¬ Has x xs) : Falling x y xs := by
  cases h with
  | stop => exact .stop _
  | step => exact False.elim (k (Or.inl rfl))

theorem monotonePath {x y xs} (w : Walk x y xs) (d : Distinct xs) :
    Rising x y xs ∨ Falling x y xs := by
  induction w with
  | stop => exact .inl (.stop _)
  | up _ ih =>
    cases d with
    | cons k t =>
      cases ih t with
      | inl a => exact .inl (.step a)
      | inr a => exact .inl (.step (noDown a k))
  | down _ ih =>
    cases d with
    | cons k t =>
      cases ih t with
      | inl a => exact .inr (.step (noUp a k))
      | inr a => exact .inr (.step a)

theorem pathDistance {x y xs} (w : Walk x y xs) (h : gain xs = xs.length) :
    x + xs.length = y ∨ y + xs.length = x := by
  cases monotonePath w (tightLevels h) with
  | inl a => exact .inl (risingLength a)
  | inr a => exact .inr (fallingLength a)

theorem noClosedPath {x xs} (w : Walk x x xs) (d : Distinct xs) : xs.length = 0 := by
  have e : x + xs.length = x := by
    cases monotonePath w d with
    | inl a => exact risingLength a
    | inr a => exact fallingLength a
  cases xs with
  | nil => rfl
  | cons y ys =>
    exact False.elim (Nat.not_lt_of_le (Nat.le_of_eq e)
      (Nat.lt_succ_of_le (Nat.le_add_right x ys.length)))

end Poly
