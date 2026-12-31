import Init

namespace Poly

theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ, Nat.mul_add]

theorem distribute (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c, Nat.mul_comm c]

theorem swapMiddle (a b c : Nat) : a*b*c = a*c*b := by
  rw [assoc, Nat.mul_comm b, assoc]

theorem regroup (a b c d : Nat) : a*b*(c*d) = a*c*(b*d) := by
  rw [← assoc, swapMiddle a b c, assoc]

theorem powers (a b c : Nat) : a^(b+c) = a^b*a^c := by
  induction c with
  | zero => exact (Nat.mul_one _).symm
  | succ c ih => rw [← Nat.add_assoc, Nat.pow_succ, ih, Nat.pow_succ, assoc]

theorem cancelSum {a b c : Nat} (h : a+c ≤ b+c) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inl ht => exact False.elim (Nat.not_lt_of_le h (Nat.add_lt_add_right ht c))
  | inr he => exact he

theorem improvePair {a b : Nat} (h : a ≤ b) : a*(b+2) < (a+1)*(b+1) := by
  rw [Nat.succ_mul, Nat.mul_succ a (b+1)]
  exact Nat.add_lt_add_left (Nat.lt_succ_of_le h) _

def total : List Nat → Nat
  | [] => 0
  | x::xs => x + total xs

def times : List Nat → Nat
  | [] => 1
  | x::xs => x * times xs

def balanced (q : Nat) : List Nat → Prop
  | [] => True
  | x::xs => (x = q ∨ x = q+1) ∧ balanced q xs

-- Compare x (q/(q+1))^x to its value at q by clearing denominators.
def lhs (q x : Nat) := x*q^x*(q+1)^q
def rhs (q x : Nat) := q*q^q*(q+1)^x

theorem leftStep (q x : Nat) :
    lhs q (x+1) = (x+1)*q*(q^x*(q+1)^q) := by
  unfold lhs
  rw [Nat.pow_succ, ← assoc, swapMiddle (x+1), assoc ((x+1)*q)]

theorem rightStep (q x : Nat) : rhs q (x+1) = rhs q x * (q+1) := by
  unfold rhs
  rw [Nat.pow_succ, ← assoc (q*q^q)]

theorem leftScale (q x : Nat) :
    lhs q x * (q+1) = x*(q+1)*(q^x*(q+1)^q) := by
  unfold lhs
  rw [assoc x, swapMiddle]

theorem slope (q x : Nat) : (x+1)*q ≤ x*(q+1) ↔ q ≤ x := by
  rw [Nat.succ_mul, Nat.mul_succ, Nat.add_comm (x*q), Nat.add_comm (x*q)]
  exact ⟨cancelSum, fun h => Nat.add_le_add_right h _⟩

theorem rising {q x : Nat} (h : x ≤ q) : lhs q x*(q+1) ≤ lhs q (x+1) := by
  rw [leftScale, leftStep, Nat.succ_mul, Nat.mul_succ x q]
  exact Nat.mul_le_mul (Nat.add_le_add_left h _) (Nat.le_refl _)

theorem falling {q x : Nat} (h : q ≤ x) : lhs q (x+1) ≤ lhs q x*(q+1) := by
  rw [leftScale, leftStep]
  exact Nat.mul_le_mul ((slope q x).mpr h) (Nat.le_refl _)

theorem belowPeak {q x : Nat} (h : x ≤ q) : lhs q x ≤ rhs q x := by
  obtain ⟨k, e⟩ := Nat.le.dest h
  clear h
  induction k generalizing x with
  | zero => cases e; exact Nat.le_refl _
  | succ k ih =>
    rw [Nat.add_succ, ← Nat.succ_add] at e
    have l : x ≤ q := Nat.le_trans (Nat.le_succ _) (Nat.le.intro e)
    have t := ih e
    rw [rightStep] at t
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans (rising l) t) (Nat.succ_pos _)

theorem abovePeak {q x : Nat} (h : q ≤ x) : lhs q x ≤ rhs q x := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    rw [rightStep]
    exact Nat.le_trans (falling h) (Nat.mul_le_mul ih (Nat.le_refl _))

theorem scalarBound (q x : Nat) : lhs q x ≤ rhs q x := by
  cases Nat.le_total x q with
  | inl h => exact belowPeak h
  | inr h => exact abovePeak h

theorem scalarSharp {q x : Nat} (h : x = q ∨ x = q+1) : lhs q x = rhs q x := by
  cases h with
  | inl e => cases e; rfl
  | inr e =>
    rw [e, rightStep]
    exact Nat.le_antisymm (falling (Nat.le_refl q)) (rising (Nat.le_refl q))

def lower (q : Nat) (xs : List Nat) :=
  times xs * q^(total xs) * ((q+1)^q)^xs.length

def upper (q : Nat) (xs : List Nat) :=
  (q*q^q)^xs.length * (q+1)^(total xs)

theorem lowerCons (q x : Nat) (xs : List Nat) :
    lower q (x::xs) = lhs q x * lower q xs := by
  change x * times xs * q^(x + total xs) * ((q+1)^q)^(xs.length+1) = _
  rw [powers, Nat.pow_succ, Nat.mul_comm (((q+1)^q)^xs.length),
      regroup x, regroup (x*q^x)]
  rfl

theorem upperCons (q x : Nat) (xs : List Nat) :
    upper q (x::xs) = rhs q x * upper q xs := by
  change (q*q^q)^(xs.length+1) * (q+1)^(x+total xs) = _
  rw [Nat.pow_succ, Nat.mul_comm ((q*q^q)^xs.length), powers, regroup]
  rfl

theorem partitionBound (q : Nat) (xs : List Nat) : lower q xs ≤ upper q xs := by
  induction xs with
  | nil => exact Nat.le_refl 1
  | cons x xs ih =>
    rw [lowerCons, upperCons]
    exact Nat.mul_le_mul (scalarBound q x) ih

theorem partitionSharp {q : Nat} {xs : List Nat} (h : balanced q xs) :
    lower q xs = upper q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [lowerCons, upperCons, scalarSharp h.1, ih h.2]

theorem balancePositive {q : Nat} (pos : 0 < q) {xs ys : List Nat}
    (n : xs.length = ys.length) (s : total xs = total ys) (b : balanced q ys) :
    times xs ≤ times ys := by
  have h := partitionBound q xs
  unfold upper at h
  rw [n, s] at h
  have e : lower q xs ≤ lower q ys := Nat.le_trans h (Nat.le_of_eq (partitionSharp b).symm)
  unfold lower at e
  rw [n, s] at e
  exact Nat.le_of_mul_le_mul_right
    (Nat.le_of_mul_le_mul_right e (Nat.pow_pos (Nat.pow_pos (Nat.succ_pos q)))) (Nat.pow_pos pos)

theorem smallSum {xs : List Nat} (h : total xs < xs.length) : times xs = 0 := by
  induction xs with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons x xs ih =>
    change x + total xs < xs.length+1 at h
    change x * times xs = 0
    cases x with
    | zero => exact Nat.zero_mul _
    | succ x =>
      rw [Nat.succ_add] at h
      rw [ih (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_succ_lt_succ h)), Nat.mul_zero]

theorem binarySum {xs : List Nat} (h : balanced 0 xs) :
    total xs < xs.length ∨ (total xs = xs.length ∧ times xs = 1) := by
  induction xs with
  | nil => exact .inr ⟨rfl,rfl⟩
  | cons x xs ih =>
    change x + total xs < xs.length+1 ∨ (x + total xs = xs.length+1 ∧ x * times xs = 1)
    cases h.1 with
    | inl e =>
      rw [e, Nat.zero_add]
      cases ih h.2 with
      | inl l => exact .inl (Nat.lt_succ_of_le (Nat.le_of_lt l))
      | inr r => exact .inl (Nat.lt_succ_of_le (Nat.le_of_eq r.1))
    | inr e =>
      rw [e, Nat.one_add, Nat.one_mul]
      cases ih h.2 with
      | inl l => exact .inl (Nat.succ_lt_succ l)
      | inr r => exact .inr ⟨congrArg Nat.succ r.1,r.2⟩

theorem unitPower (n : Nat) : 1^n = (1 : Nat) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ, Nat.mul_one, ih]

theorem balance {q : Nat} {xs ys : List Nat} (n : xs.length = ys.length)
    (s : total xs = total ys) (b : balanced q ys) : times xs ≤ times ys := by
  cases Nat.eq_zero_or_pos q with
  | inr p => exact balancePositive p n s b
  | inl e =>
    cases e
    cases binarySum b with
    | inl h =>
      have l : total xs < xs.length := by rw [n,s]; exact h
      rw [smallSum l]
      exact Nat.zero_le _
    | inr h =>
      have t : times xs ≤ 1 := by
        have u := partitionBound 1 xs
        unfold lower upper at u
        rw [s, h.1, n, unitPower, Nat.mul_one, show (1+1 : Nat)^1 = 1+1 from rfl] at u
        exact Nat.le_of_mul_le_mul_right u (Nat.pow_pos (Nat.succ_pos 1))
      rw [h.2]
      exact t

end Poly
