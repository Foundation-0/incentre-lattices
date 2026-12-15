/-
  Integer arithmetic over Init. Represent a difference by a pair of naturals
  so that additive laws reduce to rearranging natural sums. Distributivity
  then follows by induction on a nonnegative factor and a sign change.
-/
import Init

namespace AFInt

theorem nat_add_sub_add_right (a b : Nat) : ∀ k : Nat, (a + k) - (b + k) = a - b
  | 0 => rfl
  | k + 1 => by
      rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.succ_sub_succ]
      exact nat_add_sub_add_right a b k

theorem nat_perm4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm b c d]

-- ----------------------------------------------------------------- pair representation
/-- `D a b` is the integer `a - b`. -/
def D (a b : Nat) : Int := Int.subNatNat a b

/-- positive part of the canonical pair. -/
def P : Int → Nat
  | .ofNat n => n
  | .negSucc _ => 0

/-- negative part of the canonical pair. -/
def N : Int → Nat
  | .ofNat _ => 0
  | .negSucc n => n + 1

theorem D_add_k (a b k : Nat) : D (a + k) (b + k) = D a b := by
  unfold D Int.subNatNat
  rw [nat_add_sub_add_right b a k, nat_add_sub_add_right a b k]

theorem D_of_nat (n : Nat) : D n 0 = Int.ofNat n := by
  unfold D Int.subNatNat
  rw [Nat.zero_sub]
  rfl

theorem D_zero_left (n : Nat) : D 0 n = Int.negOfNat n :=
  (Int.negOfNat_eq_subNatNat_zero n).symm

theorem repr (z : Int) : z = D (P z) (N z) := by
  cases z with
  | ofNat n => exact (D_of_nat n).symm
  | negSucc n => rfl

theorem D_eq {a b c d : Nat} (h : a + d = c + b) : D a b = D c d := by
  rw [← D_add_k a b d, h, Nat.add_comm b d, D_add_k]

/-- `a + N (D a b) = P (D a b) + b`. -/
theorem rel (a b : Nat) : a + N (D a b) = P (D a b) + b := by
  cases Nat.le_total b a with
  | inl h =>
      cases Nat.le.dest h with
      | intro k hk =>
          rw [← hk, Nat.add_comm b k]
          have e : D (k + b) b = Int.ofNat k := by
            have := D_add_k k 0 b
            rw [Nat.zero_add] at this
            rw [this, D_of_nat]
          rw [e]
          exact Nat.add_comm (k + b) 0 ▸ rfl
  | inr h =>
      cases Nat.le.dest h with
      | intro k hk =>
          rw [← hk]
          have e : D a (a + k) = D 0 k := by
            have := D_add_k 0 k a
            rw [Nat.zero_add, Nat.add_comm k a] at this
            exact this
          rw [e, D_zero_left]
          cases k with
          | zero => exact (Nat.zero_add (a + 0)).symm
          | succ j => exact (Nat.zero_add (a + (j + 1))).symm

theorem cadd (z w : Int) : z + w = D (P z + P w) (N z + N w) := by
  cases z with
  | ofNat m =>
      cases w with
      | ofNat n => exact (D_of_nat (m + n)).symm
      | negSucc n =>
          show Int.subNatNat m (n + 1) = D (m + 0) (0 + (n + 1))
          rw [Nat.zero_add]; rfl
  | negSucc m =>
      cases w with
      | ofNat n =>
          show Int.subNatNat n (m + 1) = D (0 + n) ((m + 1) + 0)
          rw [Nat.zero_add]; rfl
      | negSucc n =>
          show Int.negSucc (m + n + 1) = D (0 + 0) ((m + 1) + (n + 1))
          rw [Nat.add_succ, Nat.succ_add]; rfl

theorem D_add (a b c d : Nat) : D a b + D c d = D (a + c) (b + d) := by
  rw [cadd]
  apply D_eq
  rw [nat_perm4, ← rel a b, ← rel c d, nat_perm4 a]

theorem cneg (z : Int) : -z = D (N z) (P z) := by
  cases z with
  | ofNat n => exact (D_zero_left n).symm
  | negSucc n => exact (D_of_nat (n + 1)).symm

theorem D_neg (a b : Nat) : -(D a b) = D b a := by
  rw [cneg]
  apply D_eq
  rw [Nat.add_comm, rel a b, Nat.add_comm]

-- ----------------------------------------------------------------- additive group
theorem add_comm (x y : Int) : x + y = y + x := by
  rw [repr x, repr y, D_add, D_add, Nat.add_comm (P x), Nat.add_comm (N x)]

theorem add_assoc (x y z : Int) : x + y + z = x + (y + z) := by
  rw [repr x, repr y, repr z, D_add, D_add, D_add, D_add, Nat.add_assoc, Nat.add_assoc]

theorem zero_add (x : Int) : 0 + x = x := by
  rw [add_comm]; exact Int.add_zero x

theorem add_neg_self (x : Int) : x + -x = 0 := by
  rw [repr x, D_neg, D_add]
  show _ = D 0 0
  apply D_eq
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]

theorem neg_add (x y : Int) : -(x + y) = -x + -y := by
  rw [repr x, repr y, D_add, D_neg, D_neg, D_neg, D_add]

theorem add_left_comm (x y z : Int) : x + (y + z) = y + (x + z) := by
  rw [← add_assoc, add_comm x y, add_assoc]

theorem add_sub_cancel (x y : Int) : x + y - y = x := by
  rw [Int.sub_eq_add_neg, add_assoc, add_neg_self, Int.add_zero]

theorem sub_sub_cancel (x y : Int) : x - (x - y) = y := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, neg_add, Int.neg_neg,
    ← add_assoc, add_neg_self, zero_add]

-- ----------------------------------------------------------------- multiplication
theorem zero_mul (x : Int) : 0 * x = 0 := by
  cases x with
  | ofNat n => show Int.ofNat (0 * n) = 0; rw [Nat.zero_mul]; rfl
  | negSucc n => show Int.negOfNat (0 * (n + 1)) = 0; rw [Nat.zero_mul]; rfl

theorem mul_comm (x y : Int) : x * y = y * x := by
  cases x with
  | ofNat m =>
      cases y with
      | ofNat n => show Int.ofNat (m * n) = Int.ofNat (n * m); rw [Nat.mul_comm]
      | negSucc n =>
          show Int.negOfNat (m * (n + 1)) = Int.negOfNat ((n + 1) * m); rw [Nat.mul_comm]
  | negSucc m =>
      cases y with
      | ofNat n =>
          show Int.negOfNat ((m + 1) * n) = Int.negOfNat (n * (m + 1)); rw [Nat.mul_comm]
      | negSucc n =>
          show Int.ofNat ((m + 1) * (n + 1)) = Int.ofNat ((n + 1) * (m + 1))
          rw [Nat.mul_comm]

theorem succ_mul (n : Nat) (w : Int) :
    Int.ofNat (n + 1) * w = Int.ofNat n * w + w := by
  cases w with
  | ofNat k =>
      show Int.ofNat ((n + 1) * k) = Int.ofNat (n * k + k)
      rw [Nat.succ_mul]
  | negSucc k =>
      show Int.negOfNat ((n + 1) * (k + 1)) =
        Int.negOfNat (n * (k + 1)) + Int.negOfNat (k + 1)
      rw [Int.negOfNat_add, Nat.succ_mul]

theorem neg_negOfNat (k : Nat) : -(Int.negOfNat k) = Int.ofNat k := by
  cases k with
  | zero => rfl
  | succ j => rfl

theorem negSucc_mul (n : Nat) (w : Int) :
    Int.negSucc n * w = -(Int.ofNat (n + 1) * w) := by
  cases w with
  | ofNat k => rfl
  | negSucc k =>
      show Int.ofNat ((n + 1) * (k + 1)) = -(Int.negOfNat ((n + 1) * (k + 1)))
      rw [neg_negOfNat]

theorem ofNat_mul_add (n : Nat) (y z : Int) :
    Int.ofNat n * (y + z) = Int.ofNat n * y + Int.ofNat n * z := by
  induction n with
  | zero =>
      show (0 : Int) * (y + z) = 0 * y + 0 * z
      rw [zero_mul, zero_mul, zero_mul]; rfl
  | succ n ih =>
      rw [succ_mul, succ_mul, succ_mul, ih, add_assoc, add_assoc,
        add_left_comm (Int.ofNat n * z) y z]

theorem mul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  cases x with
  | ofNat n => exact ofNat_mul_add n y z
  | negSucc n =>
      rw [negSucc_mul, negSucc_mul, negSucc_mul, ofNat_mul_add, neg_add]

theorem add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : Int) : -x * y = -(x * y) := by
  have h : -x * y + x * y = 0 := by
    rw [← add_mul, add_comm, add_neg_self, zero_mul]
  have h2 : -x * y = (-x * y + x * y) + -(x * y) := by
    rw [add_assoc, add_neg_self, Int.add_zero]
  rw [h2, h, zero_add]

theorem mul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, mul_add, mul_comm x (-z), neg_mul,
    mul_comm z x]

theorem sub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [mul_comm, mul_sub, mul_comm z x, mul_comm z y]

-- ----------------------------------------------------------------- order
theorem mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n => exact Int.NonNeg.mk (n * n)
  | negSucc n => exact Int.NonNeg.mk ((n + 1) * (n + 1))

theorem nonneg_of_le {x : Int} (h : 0 ≤ x) : Int.NonNeg x := by
  have h' : Int.NonNeg (x - 0) := h
  rw [Int.sub_eq_add_neg, Int.neg_zero, Int.add_zero] at h'
  exact h'

theorem add_nonneg {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  have hx' := nonneg_of_le hx
  have hy' := nonneg_of_le hy
  show Int.NonNeg (x + y - 0)
  rw [Int.sub_eq_add_neg, Int.neg_zero, Int.add_zero]
  cases hx' with
  | mk m =>
      cases hy' with
      | mk n => exact Int.NonNeg.mk (m + n)

/-- `-c * s ≤ 0` for a natural coefficient `c` and `0 ≤ s`. -/
theorem neg_ofNat_mul_nonpos (c : Nat) {s : Int} (hs : 0 ≤ s) :
    -(Int.ofNat c) * s ≤ 0 := by
  have hs' := nonneg_of_le hs
  show Int.NonNeg (0 - -(Int.ofNat c) * s)
  rw [Int.sub_eq_add_neg, zero_add, neg_mul, Int.neg_neg]
  cases hs' with
  | mk n => exact Int.NonNeg.mk (c * n)

/-- atom lookup with default 0 (structural; avoids `List.getD`). -/
def nth : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nth xs n

end AFInt
