import Init

namespace Polyiamond

theorem cancel {a b c : Nat} (h : a+c ≤ b+c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.le_of_succ_le_succ h)

theorem distribute (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c, Nat.mul_comm c]

theorem two : (2 : Nat) = 1+1 := rfl
theorem three : (3 : Nat) = 2+1 := rfl
theorem four : (4 : Nat) = 3+1 := rfl
theorem five : (5 : Nat) = 4+1 := rfl
theorem six : (6 : Nat) = 5+1 := rfl

macro "collectTerms" : tactic =>
  `(tactic| (first | rfl | simp only [six, five, four, three, two, Nat.mul_add,
    distribute, Nat.mul_one, Nat.one_mul, Nat.mul_zero, Nat.zero_mul, Nat.mul_comm,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.zero_add, Nat.add_zero, -eq_self] <;> rfl))

macro "balance " h:term " pad " p:term " cancel " k:term : tactic =>
  `(tactic| (refine cancel (c := $k) (Nat.le_trans (Nat.le_of_eq ?_)
    (Nat.le_trans (Nat.add_le_add_right $h $p) (Nat.le_of_eq ?_))) <;> collectTerms))

theorem plus {a b c d : Nat} (h : a ≤ b) (g : c ≤ d) : a+c ≤ b+d := Nat.add_le_add h g

theorem forward {a b : Nat} (h : a = b) : a ≤ b := Nat.le_of_eq h
theorem backward {a b : Nat} (h : a = b) : b ≤ a := Nat.le_of_eq h.symm

theorem splitSlack {a b : Nat} (h : a ≤ b) : ∃ k, b = a+k := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨k,e⟩ := ih
    exact ⟨k+1, congrArg Nat.succ e⟩

def stair : Nat → Nat
  | 0 => 0
  | n+1 => stair n + n+1

def penalty : Nat → Nat
  | 0 | 1 => 0
  | n+2 => stair n

theorem stair_step (n : Nat) : stair (n+1) = stair n+n+1 := rfl

theorem stair_square (n : Nat) : stair n + stair n = n*n+n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change stair (n+1) + stair (n+1) = (n+1)*(n+1)+(n+1)
    rw [stair_step, show stair n+n+1+(stair n+n+1) = stair n+stair n+n+n+2 by collectTerms, ih]
    collectTerms

theorem penalty_product (n : Nat) :
    penalty n + penalty n = (n-1)*(n-2) := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      change stair n + stair n = (n+1)*n
      rw [stair_square]; collectTerms

theorem penalty_diff (n : Nat) : penalty (n+1) = penalty n + (n-1) := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n => exact Nat.add_assoc _ _ _

theorem stair_linear (n : Nat) : n ≤ stair n := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n => exact Nat.succ_le_succ (Nat.le_add_left _ _)

theorem stair_double (n : Nat) : n+n ≤ stair n+1 := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    change n+1+(n+1) ≤ stair n+n+1+1
    balance (stair_linear n) pad (n+2) cancel 0

theorem penalty_linear (n : Nat) : n ≤ penalty n+2 := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    cases n with
    | zero => exact Nat.succ_le_succ (Nat.zero_le _)
    | succ n => exact Nat.add_le_add_right (stair_linear n) 2

theorem penalty_double (n : Nat) : n+n ≤ penalty n+5 := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    cases n with
    | zero => exact Nat.add_le_add_right (Nat.zero_le 3) 2
    | succ n =>
      change (n+2)+(n+2) ≤ stair n+5
      balance (stair_double n) pad 4 cancel 0

theorem penalty_zero {m : Nat} (h : penalty m ≤ 0) : m ≤ 2 :=
  Nat.le_trans (penalty_linear m) (Nat.add_le_add_right h 2)

-- Contribution of one type to the potential, with k unused opposite sites.
def charge : Nat → Nat → Nat
  | 0, _ => 0
  | m+1, k => stair (m+1) + (m+1)*k

def cornerCost : Nat → Nat → Nat
  | 0, _ => 0
  | 1, r => r
  | _+2, r => r + (r-1)

theorem charge_formula (m k : Nat) : charge m k = stair m + m*k := by
  cases m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ => rfl

theorem charge_increment (m k : Nat) :
    charge (m+1) k = charge m (k+1) + (k+1) := by
  rw [charge_formula, charge_formula, stair_step]; collectTerms

theorem l5_identity (m k : Nat) :
    charge m k = cornerCost m (m+k) + penalty m + (m-2)*k := by
  rw [charge_formula]
  cases m with
  | zero =>
    change 0+0*k = 0+0+0*k
    rfl
  | succ m =>
    cases m with
    | zero =>
      change 1+1*k = (1+k)+0+0*k
      collectTerms
    | succ m =>
      change stair (m+2)+(m+2)*k = (m+2+k + (m+2+k-1)) + stair m + m*k
      rw [show m+2+k = m+1+k+1 by collectTerms, show m+1+k+1-1 = m+1+k by rfl, stair_step, stair_step]
      collectTerms

theorem cost_mono (m : Nat) {a b : Nat} (h : a ≤ b) : cornerCost m a ≤ cornerCost m b := by
  cases m with
  | zero => exact Nat.le_refl _
  | succ m =>
    cases m with
    | zero => exact h
    | succ => exact plus h (Nat.sub_le_sub_right h 1)

theorem type_loss {m k r : Nat} (h : r ≤ m+k) :
    cornerCost m r + penalty m ≤ charge m k := by
  rw [l5_identity]
  exact Nat.le_trans (Nat.add_le_add_right (cost_mono m h) _) (Nat.le_add_right _ _)

end Polyiamond
