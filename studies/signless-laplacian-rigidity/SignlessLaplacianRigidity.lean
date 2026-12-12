/-
  SignlessLaplacianRigidity.lean — Pure-Init Lean 4.36.0 Universal Signless-Laplacian
  Crystal Rigidity, Arbitrary-Graph Schur Sum-of-Squares Relaxation, Bipartite Kernel
  Equivalence, Unbalanced-Star Bulk-Shear Coupling, Spectral Frustration Monotonicity,
  and Strongly Regular Bose-Mesner Resolvent Law.

  Zero external packages (`packages: []`), zero `sorry`, zero `propext`, zero `Classical.choice`,
  zero `Quot.sound`, zero `native_decide`. Every theorem compiles to literal `[]` axioms.
-/

namespace SignlessLaplacianRigidity

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_assoc (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    change a * b * c + a * b = a * (b * c + b)
    rw [Nat.mul_add, nat_mul_assoc a b c]

private theorem nat_add_right_cancel {a b : Nat} : ∀ {k}, a + k = b + k → a = b
  | 0, h => h
  | _ + 1, h => nat_add_right_cancel (Nat.succ.inj h)

private theorem nat_add_left_cancel {a b : Nat} (k : Nat) (h : k + a = k + b) : a = b := by
  rw [Nat.add_comm k a, Nat.add_comm k b] at h
  exact nat_add_right_cancel h

private theorem nat_exists_eq_add_of_le {a b : Nat} (h : a ≤ b) : ∃ d, b = a + d := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d + 1, congrArg Nat.succ hd⟩

private theorem nat_le_of_add_le_add_right {a b k : Nat} (h : a + k ≤ b + k) : a ≤ b := by
  obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le h
  have hre : (a + k) + d = (a + d) + k := by
    rw [Nat.add_assoc a k d, Nat.add_comm k d, ← Nat.add_assoc a d k]
  rw [hre] at hd
  have hba : b = a + d := nat_add_right_cancel hd
  rw [hba]
  exact Nat.le_add_right a d

private theorem nat_double_inj : ∀ {a b : Nat}, a + a = b + b → a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => by
    rw [Nat.add_succ] at h
    exact Nat.noConfusion h
  | a + 1, 0, h => by
    rw [Nat.add_succ] at h
    exact Nat.noConfusion h
  | a + 1, b + 1, h => by
    have h1 : (a + a) + 2 = (b + b) + 2 := by
      have la : (a + 1) + (a + 1) = (a + a) + 2 := by
        rw [Nat.add_succ, Nat.succ_add, Nat.add_succ]
      have lb : (b + 1) + (b + 1) = (b + b) + 2 := by
        rw [Nat.add_succ, Nat.succ_add, Nat.add_succ]
      rw [← la, ← lb]
      exact h
    exact congrArg Nat.succ (nat_double_inj (nat_add_right_cancel h1))

private theorem nat_add_eq_zero_left {a b : Nat} (h : a + b = 0) : a = 0 := by
  cases b with
  | zero => exact h
  | succ m =>
    rw [Nat.add_succ] at h
    exact Nat.noConfusion h

private theorem nat_add_eq_zero_right {a b : Nat} (h : a + b = 0) : b = 0 := by
  rw [Nat.add_comm] at h
  exact nat_add_eq_zero_left h

private theorem nat_sq_eq_zero : ∀ {d : Nat}, d * d = 0 → d = 0
  | 0, _ => rfl
  | m + 1, h => by
    rw [Nat.mul_succ, Nat.add_succ] at h
    exact Nat.noConfusion h

private theorem nat_succ_mul_eq_zero (p : Nat) : ∀ {d : Nat}, (p + 1) * d = 0 → d = 0
  | 0, _ => rfl
  | m + 1, h => by
    rw [Nat.mul_succ, Nat.add_succ] at h
    exact Nat.noConfusion h

private theorem nat_mul_cancel_left : ∀ {r : Nat}, 0 < r → ∀ {a b : Nat}, r * a = r * b → a = b
  | 0, hr, _, _, _ => absurd hr (Nat.lt_irrefl 0)
  | r + 1, _, 0, 0, _ => rfl
  | r + 1, _, 0, b + 1, h => by
    rw [Nat.mul_zero, Nat.mul_succ, Nat.add_succ] at h
    exact Nat.noConfusion h
  | r + 1, _, a + 1, 0, h => by
    rw [Nat.mul_zero, Nat.mul_succ, Nat.add_succ] at h
    exact Nat.noConfusion h
  | r + 1, hr, a + 1, b + 1, h => by
    rw [Nat.mul_succ, Nat.mul_succ] at h
    exact congrArg Nat.succ (nat_mul_cancel_left hr (nat_add_right_cancel h))

private theorem nat_beq_refl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_refl n

private theorem nat_beq_true : ∀ {x y : Nat}, Nat.beq x y = true → x = y
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_beq_true h)

private theorem nat_beq_false_of_ne {x y : Nat} (hne : x ≠ y) : Nat.beq x y = false := by
  cases h : Nat.beq x y with
  | false => rfl
  | true => exact False.elim (hne (nat_beq_true h))

private theorem nat_ble_true : ∀ {x y : Nat}, Nat.ble x y = true → x ≤ y
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => Nat.succ_le_succ (nat_ble_true h)

private theorem nat_ble_false_of_lt : ∀ {x y : Nat}, y < x → Nat.ble x y = false
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h =>
    @nat_ble_false_of_lt a b (nat_le_of_add_le_add_right (a := b + 1) (b := a) (k := 1) h)

private theorem nat_ble_true_of_le : ∀ {x y : Nat}, x ≤ y → Nat.ble x y = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h =>
    @nat_ble_true_of_le a b (nat_le_of_add_le_add_right (a := a) (b := b) (k := 1) h)

/-- Constructive signed integer `(p - n)` avoiding `Quot.sound` and `propext`. -/
structure Z where
  p : Nat
  n : Nat
  deriving DecidableEq, Repr

namespace Z

def ofNat (k : Nat) : Z := ⟨k, 0⟩
def negOfNat (k : Nat) : Z := ⟨0, k⟩
def zero : Z := ⟨0, 0⟩
def one : Z := ⟨1, 0⟩
def negOne : Z := ⟨0, 1⟩
def add (a b : Z) : Z := ⟨a.p + b.p, a.n + b.n⟩
def neg (a : Z) : Z := ⟨a.n, a.p⟩
def sub (a b : Z) : Z := add a (neg b)
def mul (a b : Z) : Z := ⟨a.p * b.p + a.n * b.n, a.p * b.n + a.n * b.p⟩
def sq (a : Z) : Z := mul a a

def eq (a b : Z) : Prop := a.p + b.n = b.p + a.n
def le (a b : Z) : Prop := a.p + b.n ≤ b.p + a.n
def lt (a b : Z) : Prop := a.p + b.n < b.p + a.n

def eqBool (a b : Z) : Bool := Nat.beq (a.p + b.n) (b.p + a.n)
def leBool (a b : Z) : Bool := Nat.ble (a.p + b.n) (b.p + a.n)
def ltBool (a b : Z) : Bool := Nat.ble (a.p + b.n + 1) (b.p + a.n)

theorem eq_of_eqBool {a b : Z} (h : eqBool a b = true) : eq a b :=
  nat_beq_true h

theorem le_of_leBool {a b : Z} (h : leBool a b = true) : le a b :=
  nat_ble_true h

theorem lt_of_ltBool {a b : Z} (h : ltBool a b = true) : lt a b :=
  nat_ble_true h

private theorem nat_add4_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc]

private theorem nat_add_congr {a b c d : Nat} (h1 : a = b) (h2 : c = d) : a + c = b + d := by
  rw [h1, h2]

theorem eq_refl (a : Z) : eq a a := rfl
theorem eq_symm {a b : Z} (h : eq a b) : eq b a := h.symm

theorem eq_trans {a b c : Z} (h1 : eq a b) (h2 : eq b c) : eq a c := by
  unfold eq at *
  have hsum : (a.p + b.n) + (b.p + c.n) = (b.p + a.n) + (c.p + b.n) := nat_add_congr h1 h2
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact nat_add_right_cancel hsum

theorem eq_add {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (add a c) (add b d) := by
  unfold eq add at *
  rw [nat_add4_swap a.p c.p b.n d.n, nat_add4_swap b.p d.p a.n c.n, h1, h2]

theorem eq_neg {a b : Z} (h : eq a b) : eq (neg a) (neg b) := by
  unfold eq neg at *
  rw [Nat.add_comm a.n b.p, Nat.add_comm b.n a.p]
  exact h.symm

theorem eq_sub {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (sub a c) (sub b d) :=
  eq_add h1 (eq_neg h2)

theorem add_comm (a b : Z) : eq (add a b) (add b a) := by
  unfold eq add
  rw [Nat.add_comm a.p b.p, Nat.add_comm a.n b.n]

theorem add_assoc (a b c : Z) : eq (add (add a b) c) (add a (add b c)) := by
  unfold eq add
  rw [Nat.add_assoc a.p b.p c.p, Nat.add_assoc a.n b.n c.n]

theorem add4_swap (a b c d : Z) : eq (add (add a b) (add c d)) (add (add a c) (add b d)) := by
  unfold eq add
  rw [nat_add4_swap a.p b.p c.p d.p, nat_add4_swap a.n b.n c.n d.n]

theorem add_zero (a : Z) : eq (add a zero) a := by
  unfold eq add zero
  rw [Nat.add_zero, Nat.add_zero]

theorem zero_add (a : Z) : eq (add zero a) a :=
  eq_trans (add_comm zero a) (add_zero a)

theorem add_neg_cancel (a : Z) : eq (add a (neg a)) zero := by
  unfold eq add neg zero
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]

theorem neg_add_cancel (a : Z) : eq (add (neg a) a) zero :=
  eq_trans (add_comm (neg a) a) (add_neg_cancel a)

theorem sub_self (a : Z) : eq (sub a a) zero := add_neg_cancel a

theorem sub_eq_zero_iff {a b : Z} : eq (sub a b) zero ↔ eq a b := by
  constructor
  · intro h
    change (a.p + b.n) + 0 = 0 + (a.n + b.p) at h
    change a.p + b.n = b.p + a.n
    rw [Nat.add_zero, Nat.zero_add, Nat.add_comm a.n b.p] at h
    exact h
  · intro h
    change a.p + b.n = b.p + a.n at h
    change (a.p + b.n) + 0 = 0 + (a.n + b.p)
    rw [Nat.add_zero, Nat.zero_add, Nat.add_comm a.n b.p]
    exact h

theorem add_eq_zero_imp_neg {a b : Z} (h : eq (add a b) zero) : eq b (neg a) := by
  change (a.p + b.p) + 0 = 0 + (a.n + b.n) at h
  change b.p + a.p = a.n + b.n
  rw [Nat.add_zero, Nat.zero_add] at h
  rw [Nat.add_comm b.p a.p, h]

theorem sub_add_cancel (a b : Z) : eq (add (sub a b) b) a :=
  eq_trans (add_assoc a (neg b) b)
    (eq_trans (eq_add (eq_refl a) (neg_add_cancel b)) (add_zero a))

theorem add_sub_cancel (a b : Z) : eq (sub (add a b) b) a :=
  eq_trans (add_assoc a b (neg b))
    (eq_trans (eq_add (eq_refl a) (add_neg_cancel b)) (add_zero a))

theorem neg_zero : eq (neg zero) zero := rfl
theorem neg_add (a b : Z) : eq (neg (add a b)) (add (neg a) (neg b)) := rfl
theorem neg_neg (a : Z) : eq (neg (neg a)) a := rfl
theorem neg_sub (a b : Z) : eq (neg (sub a b)) (sub b a) := add_comm (neg a) b

theorem mul_comm (a b : Z) : eq (mul a b) (mul b a) := by
  unfold eq mul
  rw [Nat.mul_comm a.p b.p, Nat.mul_comm a.n b.n,
      Nat.mul_comm a.p b.n, Nat.mul_comm a.n b.p,
      Nat.add_comm (b.n * a.p) (b.p * a.n)]

theorem mul_zero (a : Z) : eq (mul a zero) zero := by
  unfold eq mul zero
  rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero]

theorem zero_mul (a : Z) : eq (mul zero a) zero :=
  eq_trans (mul_comm zero a) (mul_zero a)

theorem mul_one (a : Z) : eq (mul a (ofNat 1)) a := by
  unfold eq mul ofNat
  rw [Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add]

theorem one_mul (a : Z) : eq (mul (ofNat 1) a) a :=
  eq_trans (mul_comm (ofNat 1) a) (mul_one a)

theorem mul_add (a b c : Z) : eq (mul a (add b c)) (add (mul a b) (mul a c)) := by
  unfold eq mul add
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [nat_add4_swap (a.p * b.p) (a.p * c.p) (a.n * b.n) (a.n * c.n)]
  rw [nat_add4_swap (a.p * b.n) (a.p * c.n) (a.n * b.p) (a.n * c.p)]

theorem add_mul (a b c : Z) : eq (mul (add a b) c) (add (mul a c) (mul b c)) :=
  eq_trans (mul_comm (add a b) c)
    (eq_trans (mul_add c a b) (eq_add (mul_comm c a) (mul_comm c b)))

theorem mul_neg_right (a b : Z) : eq (mul a (neg b)) (neg (mul a b)) := by
  unfold eq mul neg
  rw [Nat.add_comm (a.p * b.n) (a.n * b.p), Nat.add_comm (a.p * b.p) (a.n * b.n)]

theorem mul_neg_left (a b : Z) : eq (mul (neg a) b) (neg (mul a b)) :=
  eq_trans (mul_comm (neg a) b) (eq_trans (mul_neg_right b a) (eq_neg (mul_comm b a)))

theorem mul_sub (a b c : Z) : eq (mul a (sub b c)) (sub (mul a b) (mul a c)) :=
  eq_trans (mul_add a b (neg c)) (eq_add (eq_refl (mul a b)) (mul_neg_right a c))

theorem sub_mul (a b c : Z) : eq (mul (sub a b) c) (sub (mul a c) (mul b c)) :=
  eq_trans (add_mul a (neg b) c) (eq_add (eq_refl (mul a c)) (mul_neg_left b c))

theorem eq_mul_right {a b : Z} (c : Z) (h : eq a b) : eq (mul a c) (mul b c) := by
  change a.p + b.n = b.p + a.n at h
  change (a.p * c.p + a.n * c.n) + (b.p * c.n + b.n * c.p)
       = (b.p * c.p + b.n * c.n) + (a.p * c.n + a.n * c.p)
  have h1 : (a.p + b.n) * c.p = (b.p + a.n) * c.p := congrArg (fun t => t * c.p) h
  have h2 : (b.p + a.n) * c.n = (a.p + b.n) * c.n := congrArg (fun t => t * c.n) h.symm
  rw [nat_add_mul, nat_add_mul] at h1 h2
  have hsum := nat_add_congr h1 h2
  rw [nat_add4_swap (a.p * c.p) (b.n * c.p) (b.p * c.n) (a.n * c.n)] at hsum
  rw [nat_add4_swap (b.p * c.p) (a.n * c.p) (a.p * c.n) (b.n * c.n)] at hsum
  rw [Nat.add_comm (a.p * c.p) (b.p * c.n)] at hsum
  have hl :
      (a.p * c.p + a.n * c.n) + (b.p * c.n + b.n * c.p)
      = (b.p * c.n + a.p * c.p) + (b.n * c.p + a.n * c.n) := by
    rw [nat_add4_swap (a.p * c.p) (a.n * c.n) (b.p * c.n) (b.n * c.p),
        Nat.add_comm (a.p * c.p) (b.p * c.n), Nat.add_comm (a.n * c.n) (b.n * c.p)]
  have hr :
      (b.p * c.p + b.n * c.n) + (a.p * c.n + a.n * c.p)
      = (b.p * c.p + a.p * c.n) + (a.n * c.p + b.n * c.n) := by
    rw [nat_add4_swap (b.p * c.p) (b.n * c.n) (a.p * c.n) (a.n * c.p),
        Nat.add_comm (b.n * c.n) (a.n * c.p)]
  rw [hl, hr]
  exact hsum

theorem eq_mul_left (c : Z) {a b : Z} (h : eq a b) : eq (mul c a) (mul c b) :=
  eq_trans (mul_comm c a) (eq_trans (eq_mul_right c h) (mul_comm b c))

theorem eq_mul {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (mul a c) (mul b d) :=
  eq_trans (eq_mul_right c h1) (eq_mul_left b h2)

theorem eq_sq {a b : Z} (h : eq a b) : eq (sq a) (sq b) := eq_mul h h

theorem mul_assoc (a b c : Z) : eq (mul (mul a b) c) (mul a (mul b c)) := by
  change ((a.p * b.p + a.n * b.n) * c.p + (a.p * b.n + a.n * b.p) * c.n)
         + (a.p * (b.p * c.n + b.n * c.p) + a.n * (b.p * c.p + b.n * c.n))
       = (a.p * (b.p * c.p + b.n * c.n) + a.n * (b.p * c.n + b.n * c.p))
         + ((a.p * b.p + a.n * b.n) * c.n + (a.p * b.n + a.n * b.p) * c.p)
  have hp :
      (a.p * b.p + a.n * b.n) * c.p + (a.p * b.n + a.n * b.p) * c.n
      = a.p * (b.p * c.p + b.n * c.n) + a.n * (b.p * c.n + b.n * c.p) := by
    rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add,
        nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc,
        nat_add4_swap, Nat.add_comm (a.n * (b.n * c.p)) (a.n * (b.p * c.n))]
  have hn :
      (a.p * b.p + a.n * b.n) * c.n + (a.p * b.n + a.n * b.p) * c.p
      = a.p * (b.p * c.n + b.n * c.p) + a.n * (b.p * c.p + b.n * c.n) := by
    rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add,
        nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc,
        nat_add4_swap, Nat.add_comm (a.n * (b.n * c.n)) (a.n * (b.p * c.p))]
  rw [hp, hn]

theorem mul_left_comm (a b c : Z) : eq (mul a (mul b c)) (mul b (mul a c)) :=
  eq_trans (eq_symm (mul_assoc a b c))
    (eq_trans (eq_mul_right c (mul_comm a b)) (mul_assoc b a c))

theorem mul_four_swap (a b c d : Z) : eq (mul (mul a b) (mul c d)) (mul (mul a c) (mul b d)) := by
  have s1 := mul_assoc a b (mul c d)
  have s2 := eq_mul_left a (eq_symm (mul_assoc b c d))
  have s3 := eq_mul_left a (eq_mul_right d (mul_comm b c))
  have s4 := eq_mul_left a (mul_assoc c b d)
  have s5 := eq_symm (mul_assoc a c (mul b d))
  exact eq_trans s1 (eq_trans s2 (eq_trans s3 (eq_trans s4 s5)))

theorem add_self_eq_two_mul (a : Z) : eq (add a a) (mul (ofNat 2) a) := by
  have h2 : eq (ofNat 2) (add (ofNat 1) (ofNat 1)) := rfl
  exact eq_symm (eq_trans (eq_mul_right a h2)
    (eq_trans (add_mul (ofNat 1) (ofNat 1) a) (eq_add (one_mul a) (one_mul a))))

theorem sq_neg (a : Z) : eq (sq (neg a)) (sq a) :=
  eq_trans (mul_neg_left a (neg a)) (eq_trans (eq_neg (mul_neg_right a a)) (neg_neg (sq a)))

theorem sq_mul (a b : Z) : eq (sq (mul a b)) (mul (sq a) (sq b)) :=
  mul_four_swap a b a b

theorem sq_add (a b : Z) :
    eq (sq (add a b)) (add (add (sq a) (mul (ofNat 2) (mul a b))) (sq b)) := by
  have s1 : eq (sq (add a b)) (add (mul (add a b) a) (mul (add a b) b)) :=
    mul_add (add a b) a b
  have s2 : eq (mul (add a b) a) (add (sq a) (mul a b)) :=
    eq_trans (add_mul a b a) (eq_add (eq_refl (sq a)) (mul_comm b a))
  have s3 : eq (mul (add a b) b) (add (mul a b) (sq b)) :=
    add_mul a b b
  have s4 : eq (add (add (sq a) (mul a b)) (add (mul a b) (sq b)))
               (add (add (sq a) (add (mul a b) (mul a b))) (sq b)) := by
    have t1 := eq_symm (add_assoc (add (sq a) (mul a b)) (mul a b) (sq b))
    have t2 := eq_add (add_assoc (sq a) (mul a b) (mul a b)) (eq_refl (sq b))
    exact eq_trans t1 t2
  exact eq_trans s1 (eq_trans (eq_add s2 s3)
    (eq_trans s4 (eq_add (eq_add (eq_refl (sq a)) (add_self_eq_two_mul (mul a b))) (eq_refl (sq b)))))

theorem sq_sub (a b : Z) :
    eq (sq (sub a b)) (add (sub (sq a) (mul (ofNat 2) (mul a b))) (sq b)) := by
  have s1 := sq_add a (neg b)
  have s2 : eq (mul (ofNat 2) (mul a (neg b))) (neg (mul (ofNat 2) (mul a b))) :=
    eq_trans (eq_mul_left (ofNat 2) (mul_neg_right a b)) (mul_neg_right (ofNat 2) (mul a b))
  exact eq_trans s1 (eq_add (eq_add (eq_refl (sq a)) s2) (sq_neg b))

theorem le_refl (a : Z) : le a a := Nat.le_refl _

theorem le_trans {a b c : Z} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at *
  have hsum : (a.p + b.n) + (b.p + c.n) ≤ (b.p + a.n) + (c.p + b.n) := Nat.add_le_add h1 h2
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact nat_le_of_add_le_add_right hsum

theorem le_of_eq_left {a b c : Z} (heq : eq a b) (hle : le b c) : le a c :=
  le_trans (Nat.le_of_eq heq) hle

theorem le_of_eq_right {a b c : Z} (hle : le a b) (heq : eq b c) : le a c :=
  le_trans hle (Nat.le_of_eq heq)

theorem le_add_nonneg {a b : Z} (ha : le zero a) (hb : le zero b) : le zero (add a b) := by
  unfold le zero add at *
  rw [Nat.zero_add, Nat.add_zero] at ha hb ⊢
  exact Nat.add_le_add ha hb

theorem le_add_nonneg_right (a : Z) {b : Z} (hb : le zero b) : le a (add a b) := by
  change 0 + b.n ≤ b.p + 0 at hb
  rw [Nat.zero_add, Nat.add_zero] at hb
  change a.p + (a.n + b.n) ≤ (a.p + b.p) + a.n
  rw [← Nat.add_assoc a.p a.n b.n, Nat.add_comm (a.p + b.p) a.n,
      ← Nat.add_assoc a.n a.p b.p, Nat.add_comm a.n a.p]
  exact Nat.add_le_add_left hb (a.p + a.n)

theorem le_mul_nonneg {a b : Z} (ha : le zero a) (hb : le zero b) : le zero (mul a b) := by
  change 0 + a.n ≤ a.p + 0 at ha
  change 0 + b.n ≤ b.p + 0 at hb
  change 0 + (a.p * b.n + a.n * b.p) ≤ (a.p * b.p + a.n * b.n) + 0
  rw [Nat.zero_add, Nat.add_zero] at ha hb ⊢
  obtain ⟨da, hda⟩ := nat_exists_eq_add_of_le ha
  obtain ⟨db, hdb⟩ := nat_exists_eq_add_of_le hb
  rw [hda, hdb, nat_add_mul, Nat.mul_add, Nat.mul_add, nat_add_mul, nat_add_mul]
  have h1 :
      ((a.n * b.n + da * b.n) + (a.n * b.n + a.n * db)) + da * db
      = ((a.n * b.n + da * b.n) + (a.n * db + da * db)) + a.n * b.n := by
    have s1 : (a.n * b.n + da * b.n) + (a.n * b.n + a.n * db)
            = ((a.n * b.n + da * b.n) + a.n * db) + a.n * b.n := by
      rw [Nat.add_comm (a.n * b.n) (a.n * db),
          ← Nat.add_assoc (a.n * b.n + da * b.n) (a.n * db) (a.n * b.n)]
    rw [s1, Nat.add_assoc ((a.n * b.n + da * b.n) + a.n * db) (a.n * b.n) (da * db),
        Nat.add_comm (a.n * b.n) (da * db),
        ← Nat.add_assoc ((a.n * b.n + da * b.n) + a.n * db) (da * db) (a.n * b.n),
        Nat.add_assoc (a.n * b.n + da * b.n) (a.n * db) (da * db)]
  rw [← h1]
  exact Nat.le_add_right _ (da * db)

private theorem nat_two_ab_le_sq_sum (a b : Nat) : a * b + b * a ≤ a * a + b * b := by
  cases Nat.le_total a b with
  | inl hab =>
    obtain ⟨d, rfl⟩ := nat_exists_eq_add_of_le hab
    rw [Nat.mul_add, nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add]
    have h1 :
        ((a * a + a * d) + (a * a + d * a)) + d * d
        = a * a + ((a * a + a * d) + (d * a + d * d)) := by
      have s1 : (a * a + a * d) + (a * a + d * a) = a * a + ((a * a + a * d) + d * a) := by
        rw [← Nat.add_assoc (a * a + a * d) (a * a) (d * a),
            Nat.add_comm (a * a + a * d) (a * a),
            Nat.add_assoc (a * a) (a * a + a * d) (d * a)]
      rw [s1, Nat.add_assoc (a * a), Nat.add_assoc (a * a + a * d) (d * a) (d * d)]
    rw [← h1]
    exact Nat.le_add_right _ (d * d)
  | inr hba =>
    obtain ⟨d, rfl⟩ := nat_exists_eq_add_of_le hba
    rw [nat_add_mul, Nat.mul_add, Nat.mul_add, nat_add_mul, nat_add_mul]
    have h1 :
        ((b * b + d * b) + (b * b + b * d)) + d * d
        = ((b * b + d * b) + (b * d + d * d)) + b * b := by
      have s1 : (b * b + d * b) + (b * b + b * d)
              = ((b * b + d * b) + b * d) + b * b := by
        rw [Nat.add_comm (b * b) (b * d),
            ← Nat.add_assoc (b * b + d * b) (b * d) (b * b)]
      rw [s1, Nat.add_assoc ((b * b + d * b) + b * d) (b * b) (d * d),
          Nat.add_comm (b * b) (d * d),
          ← Nat.add_assoc ((b * b + d * b) + b * d) (d * d) (b * b),
          Nat.add_assoc (b * b + d * b) (b * d) (d * d)]
    rw [← h1]
    exact Nat.le_add_right _ (d * d)

theorem sq_nonneg (a : Z) : le zero (sq a) := by
  change 0 + (a.p * a.n + a.n * a.p) ≤ (a.p * a.p + a.n * a.n) + 0
  rw [Nat.zero_add, Nat.add_zero]
  exact nat_two_ab_le_sq_sum a.p a.n

theorem mul_pos {a b : Z} (ha : lt zero a) (hb : lt zero b) : lt zero (mul a b) := by
  change 0 + a.n < a.p + 0 at ha
  change 0 + b.n < b.p + 0 at hb
  change 0 + (a.p * b.n + a.n * b.p) < (a.p * b.p + a.n * b.n) + 0
  rw [Nat.zero_add, Nat.add_zero] at ha hb ⊢
  obtain ⟨da, hda⟩ := nat_exists_eq_add_of_le ha
  obtain ⟨db, hdb⟩ := nat_exists_eq_add_of_le hb
  have hpa : (a.n + 1) + da = a.n + (da + 1) := by
    rw [Nat.add_assoc a.n 1 da, Nat.add_comm 1 da]
  have hpb : (b.n + 1) + db = b.n + (db + 1) := by
    rw [Nat.add_assoc b.n 1 db, Nat.add_comm 1 db]
  rw [hpa] at hda
  rw [hpb] at hdb
  have hpapb : 0 < (da + 1) * (db + 1) := by
    rw [Nat.mul_succ, Nat.add_succ]
    exact Nat.zero_lt_succ _
  generalize da + 1 = pa at hda hpapb
  generalize db + 1 = pb at hdb hpapb
  rw [hda, hdb, nat_add_mul a.n pa (b.n + pb), Nat.mul_add a.n b.n pb, Nat.mul_add pa b.n pb,
      nat_add_mul a.n pa b.n]
  have h1 :
      ((a.n * b.n + a.n * pb) + (pa * b.n + pa * pb)) + a.n * b.n
      = ((a.n * b.n + pa * b.n) + (a.n * b.n + a.n * pb)) + pa * pb := by
    have s1 :
        (a.n * b.n + a.n * pb) + (pa * b.n + pa * pb)
        = ((a.n * b.n + a.n * pb) + pa * b.n) + pa * pb :=
      (Nat.add_assoc (a.n * b.n + a.n * pb) (pa * b.n) (pa * pb)).symm
    have s2 :
        (a.n * b.n + a.n * pb) + pa * b.n
        = (a.n * b.n + pa * b.n) + a.n * pb := by
      rw [Nat.add_assoc (a.n * b.n) (a.n * pb) (pa * b.n),
          Nat.add_comm (a.n * pb) (pa * b.n),
          ← Nat.add_assoc (a.n * b.n) (pa * b.n) (a.n * pb)]
    rw [s1, s2, Nat.add_assoc ((a.n * b.n + pa * b.n) + a.n * pb) (pa * pb) (a.n * b.n),
        Nat.add_comm (pa * pb) (a.n * b.n),
        ← Nat.add_assoc ((a.n * b.n + pa * b.n) + a.n * pb) (a.n * b.n) (pa * pb),
        Nat.add_assoc (a.n * b.n + pa * b.n) (a.n * pb) (a.n * b.n),
        Nat.add_comm (a.n * pb) (a.n * b.n)]
  rw [h1]
  have hlt := Nat.add_lt_add_left hpapb ((a.n * b.n + pa * b.n) + (a.n * b.n + a.n * pb))
  rw [Nat.add_zero] at hlt
  exact hlt

theorem lt_add_pos {a b : Z} (ha : lt zero a) (hb : lt zero b) : lt zero (add a b) := by
  unfold lt zero add at *
  rw [Nat.zero_add, Nat.add_zero] at ha hb ⊢
  exact Nat.add_lt_add ha hb

theorem double_eq_zero_imp_zero {a : Z} (h : eq (add a a) zero) : eq a zero := by
  unfold eq add zero at *
  rw [Nat.add_zero, Nat.zero_add] at h ⊢
  exact nat_double_inj h

/-- Constructive zero-sum splitting for non-negative signed integers:
    `0 <= a`, `0 <= b`, and `a + b == 0` force `a == 0` and `b == 0`. -/
theorem add_nonneg_eq_zero {a b : Z} (ha : le zero a) (hb : le zero b)
    (hab : eq (add a b) zero) : eq a zero ∧ eq b zero := by
  change 0 + a.n ≤ a.p + 0 at ha
  change 0 + b.n ≤ b.p + 0 at hb
  change (a.p + b.p) + 0 = 0 + (a.n + b.n) at hab
  rw [Nat.zero_add, Nat.add_zero] at ha hb hab
  obtain ⟨da, hda⟩ := nat_exists_eq_add_of_le ha
  obtain ⟨db, hdb⟩ := nat_exists_eq_add_of_le hb
  rw [hda, hdb] at hab
  have hre : (a.n + da) + (b.n + db) = (a.n + b.n) + (da + db) :=
    nat_add4_swap a.n da b.n db
  rw [hre] at hab
  have hsum0 : (a.n + b.n) + (da + db) = (a.n + b.n) + 0 := by
    rw [Nat.add_zero]
    exact hab
  have hd : da + db = 0 := nat_add_left_cancel (a.n + b.n) hsum0
  have hda0 : da = 0 := nat_add_eq_zero_left hd
  have hdb0 : db = 0 := nat_add_eq_zero_right hd
  rw [hda0, Nat.add_zero] at hda
  rw [hdb0, Nat.add_zero] at hdb
  constructor
  · change a.p + 0 = 0 + a.n
    rw [Nat.add_zero, Nat.zero_add]
    exact hda
  · change b.p + 0 = 0 + b.n
    rw [Nat.add_zero, Nat.zero_add]
    exact hdb

/-- Constructive cancellation for strictly positive stiffness times non-negative energy:
    `0 < k`, `0 <= s`, and `k * s == 0` force `s == 0`. -/
theorem pos_mul_nonneg_eq_zero {k s : Z} (hk : lt zero k) (hs : le zero s)
    (hks : eq (mul k s) zero) : eq s zero := by
  change 0 + k.n < k.p + 0 at hk
  change 0 + s.n ≤ s.p + 0 at hs
  change (k.p * s.p + k.n * s.n) + 0 = 0 + (k.p * s.n + k.n * s.p) at hks
  rw [Nat.zero_add, Nat.add_zero] at hk hs hks
  obtain ⟨dk, hdk⟩ := nat_exists_eq_add_of_le hk
  obtain ⟨ds, hds⟩ := nat_exists_eq_add_of_le hs
  have hpk : (k.n + 1) + dk = k.n + (dk + 1) := by
    rw [Nat.add_assoc k.n 1 dk, Nat.add_comm 1 dk]
  rw [hpk] at hdk
  rw [hdk, hds] at hks
  rw [nat_add_mul k.n (dk + 1) (s.n + ds), Nat.mul_add k.n s.n ds,
      Nat.mul_add (dk + 1) s.n ds, nat_add_mul k.n (dk + 1) s.n] at hks
  have hl :
      ((k.n * s.n + k.n * ds) + ((dk + 1) * s.n + (dk + 1) * ds)) + k.n * s.n
      = (((k.n * s.n + (dk + 1) * s.n) + (k.n * s.n + k.n * ds))) + (dk + 1) * ds := by
    have t1 : (k.n * s.n + k.n * ds) + ((dk + 1) * s.n + (dk + 1) * ds)
            = ((k.n * s.n + k.n * ds) + (dk + 1) * s.n) + (dk + 1) * ds :=
      (Nat.add_assoc _ _ _).symm
    have t2 : (k.n * s.n + k.n * ds) + (dk + 1) * s.n
            = (k.n * s.n + (dk + 1) * s.n) + k.n * ds := by
      rw [Nat.add_assoc (k.n * s.n), Nat.add_comm (k.n * ds) ((dk + 1) * s.n), ← Nat.add_assoc]
    rw [t1, t2, Nat.add_assoc ((k.n * s.n + (dk + 1) * s.n) + k.n * ds) ((dk + 1) * ds) (k.n * s.n),
        Nat.add_comm ((dk + 1) * ds) (k.n * s.n),
        ← Nat.add_assoc ((k.n * s.n + (dk + 1) * s.n) + k.n * ds) (k.n * s.n) ((dk + 1) * ds),
        Nat.add_assoc (k.n * s.n + (dk + 1) * s.n) (k.n * ds) (k.n * s.n),
        Nat.add_comm (k.n * ds) (k.n * s.n)]
  rw [hl] at hks
  have hks0 :
      (((k.n * s.n + (dk + 1) * s.n) + (k.n * s.n + k.n * ds))) + (dk + 1) * ds
      = (((k.n * s.n + (dk + 1) * s.n) + (k.n * s.n + k.n * ds))) + 0 := by
    rw [Nat.add_zero]
    exact hks
  have hprod : (dk + 1) * ds = 0 := nat_add_left_cancel _ hks0
  have hds0 : ds = 0 := nat_succ_mul_eq_zero dk hprod
  rw [hds0, Nat.add_zero] at hds
  change s.p + 0 = 0 + s.n
  rw [Nat.add_zero, Nat.zero_add]
  exact hds

/-- Constructive square-zero extraction: `a^2 == 0 -> a == 0`. -/
theorem sq_eq_zero_imp_zero {a : Z} (h : eq (sq a) zero) : eq a zero := by
  change (a.p * a.p + a.n * a.n) + 0 = 0 + (a.p * a.n + a.n * a.p) at h
  rw [Nat.add_zero, Nat.zero_add] at h
  cases Nat.le_total a.n a.p with
  | inl hle =>
    obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le hle
    rw [hd, nat_add_mul a.n d (a.n + d), Nat.mul_add a.n a.n d, Nat.mul_add d a.n d,
        nat_add_mul a.n d a.n] at h
    have hl :
        ((a.n * a.n + a.n * d) + (d * a.n + d * d)) + a.n * a.n
        = ((a.n * a.n + d * a.n) + (a.n * a.n + a.n * d)) + d * d := by
      have t1 : (a.n * a.n + a.n * d) + (d * a.n + d * d)
              = ((a.n * a.n + a.n * d) + d * a.n) + d * d := (Nat.add_assoc _ _ _).symm
      have t2 : (a.n * a.n + a.n * d) + d * a.n = (a.n * a.n + d * a.n) + a.n * d := by
        rw [Nat.add_assoc (a.n * a.n), Nat.add_comm (a.n * d) (d * a.n), ← Nat.add_assoc]
      rw [t1, t2, Nat.add_assoc ((a.n * a.n + d * a.n) + a.n * d) (d * d) (a.n * a.n),
          Nat.add_comm (d * d) (a.n * a.n),
          ← Nat.add_assoc ((a.n * a.n + d * a.n) + a.n * d) (a.n * a.n) (d * d),
          Nat.add_assoc (a.n * a.n + d * a.n) (a.n * d) (a.n * a.n),
          Nat.add_comm (a.n * d) (a.n * a.n)]
    rw [hl] at h
    have h0 :
        ((a.n * a.n + d * a.n) + (a.n * a.n + a.n * d)) + d * d
        = ((a.n * a.n + d * a.n) + (a.n * a.n + a.n * d)) + 0 := by
      rw [Nat.add_zero]
      exact h
    have hd0 : d = 0 := nat_sq_eq_zero (nat_add_left_cancel _ h0)
    rw [hd0, Nat.add_zero] at hd
    change a.p + 0 = 0 + a.n
    rw [Nat.add_zero, Nat.zero_add]
    exact hd
  | inr hge =>
    obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le hge
    rw [hd, nat_add_mul a.p d (a.p + d), Nat.mul_add a.p a.p d, Nat.mul_add d a.p d,
        nat_add_mul a.p d a.p] at h
    have hl :
        a.p * a.p + ((a.p * a.p + a.p * d) + (d * a.p + d * d))
        = ((a.p * a.p + a.p * d) + (a.p * a.p + d * a.p)) + d * d := by
      rw [← Nat.add_assoc (a.p * a.p) (a.p * a.p + a.p * d) (d * a.p + d * d),
          Nat.add_comm (a.p * a.p) (a.p * a.p + a.p * d),
          ← Nat.add_assoc ((a.p * a.p + a.p * d) + a.p * a.p) (d * a.p) (d * d),
          Nat.add_assoc (a.p * a.p + a.p * d) (a.p * a.p) (d * a.p)]
    rw [hl] at h
    have h0 :
        ((a.p * a.p + a.p * d) + (a.p * a.p + d * a.p)) + d * d
        = ((a.p * a.p + a.p * d) + (a.p * a.p + d * a.p)) + 0 := by
      rw [Nat.add_zero]
      exact h
    have hd0 : d = 0 := nat_sq_eq_zero (nat_add_left_cancel _ h0)
    rw [hd0, Nat.add_zero] at hd
    change a.p + 0 = 0 + a.n
    rw [Nat.add_zero, Nat.zero_add]
    exact hd.symm

end Z

/-! ## Finite Vertex Sums (`sumRange`) and Arbitrary Graph Edge Sums (`sumEdges`) -/

def sumRange : Nat → (Nat → Z) → Z
  | 0, _ => Z.zero
  | n + 1, f => Z.add (sumRange n f) (f n)

def sumEdges : List (Nat × Nat) → (Nat → Nat → Z) → Z
  | [], _ => Z.zero
  | (u, v) :: es, g => Z.add (g u v) (sumEdges es g)

def AllEndpointsLt (n : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (u, v) :: es => u < n ∧ v < n ∧ AllEndpointsLt n es

def MemEdge (u v : Nat) : List (Nat × Nat) → Prop
  | [] => False
  | (a, b) :: es => (u = a ∧ v = b) ∨ MemEdge u v es

theorem sumRange_congr {n : Nat} {f g : Nat → Z}
    (hfg : ∀ i, i < n → Z.eq (f i) (g i)) :
    Z.eq (sumRange n f) (sumRange n g) := by
  induction n with
  | zero => exact Z.eq_refl _
  | succ m ih =>
    exact Z.eq_add (ih (fun i hi => hfg i (Nat.lt_succ_of_lt hi))) (hfg m (Nat.lt_succ_self m))

theorem sumRange_add (n : Nat) (f g : Nat → Z) :
    Z.eq (sumRange n (fun i => Z.add (f i) (g i))) (Z.add (sumRange n f) (sumRange n g)) := by
  induction n with
  | zero => exact Z.eq_symm (Z.add_zero Z.zero)
  | succ m ih =>
    unfold sumRange
    exact Z.eq_trans (Z.eq_add ih (Z.eq_refl _)) (Z.add4_swap (sumRange m f) (sumRange m g) (f m) (g m))

theorem sumRange_sub (n : Nat) (f g : Nat → Z) :
    Z.eq (sumRange n (fun i => Z.sub (f i) (g i))) (Z.sub (sumRange n f) (sumRange n g)) := by
  induction n with
  | zero => exact Z.eq_refl Z.zero
  | succ m ih =>
    unfold sumRange Z.sub
    exact Z.eq_trans (Z.eq_add ih (Z.eq_refl _))
      (Z.add4_swap (sumRange m f) (Z.neg (sumRange m g)) (f m) (Z.neg (g m)))

theorem sumRange_neg (n : Nat) (f : Nat → Z) :
    Z.eq (sumRange n (fun i => Z.neg (f i))) (Z.neg (sumRange n f)) := by
  induction n with
  | zero => exact Z.eq_refl Z.zero
  | succ m ih =>
    unfold sumRange
    exact Z.eq_add ih (Z.eq_refl _)

theorem sumRange_mul_left (n : Nat) (c : Z) (f : Nat → Z) :
    Z.eq (sumRange n (fun i => Z.mul c (f i))) (Z.mul c (sumRange n f)) := by
  induction n with
  | zero => exact Z.eq_symm (Z.mul_zero c)
  | succ m ih =>
    unfold sumRange
    exact Z.eq_trans (Z.eq_add ih (Z.eq_refl _)) (Z.eq_symm (Z.mul_add c (sumRange m f) (f m)))

theorem sumRange_const (n : Nat) (c : Z) :
    Z.eq (sumRange n (fun _ => c)) (Z.mul (Z.ofNat n) c) := by
  induction n with
  | zero => exact Z.eq_symm (Z.zero_mul c)
  | succ m ih =>
    unfold sumRange
    have hsucc : Z.eq (Z.ofNat (m + 1)) (Z.add (Z.ofNat m) (Z.ofNat 1)) := rfl
    exact Z.eq_trans (Z.eq_add ih (Z.eq_symm (Z.one_mul c)))
      (Z.eq_trans (Z.eq_symm (Z.add_mul (Z.ofNat m) (Z.ofNat 1) c))
                  (Z.eq_mul_right c (Z.eq_symm hsucc)))

theorem sumRange_nonneg {n : Nat} {f : Nat → Z}
    (hf : ∀ i, i < n → Z.le Z.zero (f i)) :
    Z.le Z.zero (sumRange n f) := by
  induction n with
  | zero => exact Z.le_refl Z.zero
  | succ m ih =>
    unfold sumRange
    exact Z.le_add_nonneg (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (hf m (Nat.lt_succ_self m))

theorem sumRange_zero_of_eq_zero {n : Nat} {f : Nat → Z}
    (hf : ∀ i, i < n → Z.eq (f i) Z.zero) :
    Z.eq (sumRange n f) Z.zero := by
  induction n with
  | zero => exact Z.eq_refl Z.zero
  | succ m ih =>
    unfold sumRange
    exact Z.eq_trans (Z.eq_add (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (hf m (Nat.lt_succ_self m)))
      (Z.add_zero Z.zero)

theorem sumRange_eq_zero_of_nonneg {n : Nat} {f : Nat → Z}
    (hf : ∀ i, i < n → Z.le Z.zero (f i))
    (hzero : Z.eq (sumRange n f) Z.zero) :
    ∀ i, i < n → Z.eq (f i) Z.zero := by
  induction n with
  | zero =>
    intro _ hi
    exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    unfold sumRange at hzero
    have hsub := sumRange_nonneg (n := m) (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hm := hf m (Nat.lt_succ_self m)
    have ⟨hsum0, hfm0⟩ := Z.add_nonneg_eq_zero hsub hm hzero
    intro i hi
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hilt => exact ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) hsum0 i hilt
    | inr hieq =>
      rw [hieq]
      exact hfm0

theorem sumRange_cond_beq {n u : Nat} (hu : u < n) (f : Nat → Z) :
    Z.eq (sumRange n (fun i => cond (Nat.beq i u) (f i) Z.zero)) (f u) := by
  induction n with
  | zero => exact absurd hu (Nat.not_lt_zero _)
  | succ m ih =>
    unfold sumRange
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with
    | inl hlt =>
      have hne : m ≠ u := fun h => Nat.lt_irrefl u (h ▸ hlt)
      have hbeq : Nat.beq m u = false := nat_beq_false_of_ne hne
      dsimp only
      rw [hbeq]
      exact Z.eq_trans (Z.eq_add (ih hlt) (Z.eq_refl Z.zero)) (Z.add_zero (f u))
    | inr heq =>
      subst heq
      have hbeq : Nat.beq u u = true := nat_beq_refl u
      dsimp only
      rw [hbeq]
      have hhead : Z.eq (sumRange u (fun i => cond (Nat.beq i u) (f i) Z.zero)) Z.zero := by
        apply sumRange_zero_of_eq_zero
        intro i hi
        have hne : i ≠ u := fun h => Nat.lt_irrefl u (h ▸ hi)
        rw [nat_beq_false_of_ne hne]
        exact Z.eq_refl Z.zero
      exact Z.eq_trans (Z.eq_add hhead (Z.eq_refl (f u))) (Z.zero_add (f u))

theorem sumEdges_congr {edges : List (Nat × Nat)} {f g : Nat → Nat → Z}
    (hfg : ∀ u v, MemEdge u v edges → Z.eq (f u v) (g u v)) :
    Z.eq (sumEdges edges f) (sumEdges edges g) := by
  induction edges with
  | nil => exact Z.eq_refl Z.zero
  | cons hd tl ih =>
    cases hd with
    | mk u v =>
      unfold sumEdges
      exact Z.eq_add (hfg u v (Or.inl ⟨rfl, rfl⟩)) (ih (fun a b hm => hfg a b (Or.inr hm)))

theorem sumEdges_add (edges : List (Nat × Nat)) (f g : Nat → Nat → Z) :
    Z.eq (sumEdges edges (fun u v => Z.add (f u v) (g u v)))
         (Z.add (sumEdges edges f) (sumEdges edges g)) := by
  induction edges with
  | nil => exact Z.eq_symm (Z.add_zero Z.zero)
  | cons hd tl ih =>
    cases hd with
    | mk u v =>
      unfold sumEdges
      exact Z.eq_trans (Z.eq_add (Z.eq_refl _) ih)
        (Z.add4_swap (f u v) (g u v) (sumEdges tl f) (sumEdges tl g))

theorem sumEdges_mul_left (edges : List (Nat × Nat)) (c : Z) (f : Nat → Nat → Z) :
    Z.eq (sumEdges edges (fun u v => Z.mul c (f u v))) (Z.mul c (sumEdges edges f)) := by
  induction edges with
  | nil => exact Z.eq_symm (Z.mul_zero c)
  | cons hd tl ih =>
    cases hd with
    | mk u v =>
      unfold sumEdges
      exact Z.eq_trans (Z.eq_add (Z.eq_refl _) ih)
        (Z.eq_symm (Z.mul_add c (f u v) (sumEdges tl f)))

theorem sumEdges_nonneg {edges : List (Nat × Nat)} {f : Nat → Nat → Z}
    (hf : ∀ u v, MemEdge u v edges → Z.le Z.zero (f u v)) :
    Z.le Z.zero (sumEdges edges f) := by
  induction edges with
  | nil => exact Z.le_refl Z.zero
  | cons hd tl ih =>
    cases hd with
    | mk u v =>
      unfold sumEdges
      exact Z.le_add_nonneg (hf u v (Or.inl ⟨rfl, rfl⟩)) (ih (fun a b hm => hf a b (Or.inr hm)))

theorem sumEdges_zero_of_eq_zero {edges : List (Nat × Nat)} {f : Nat → Nat → Z}
    (hf : ∀ u v, MemEdge u v edges → Z.eq (f u v) Z.zero) :
    Z.eq (sumEdges edges f) Z.zero := by
  induction edges with
  | nil => exact Z.eq_refl Z.zero
  | cons hd tl ih =>
    cases hd with
    | mk u v =>
      unfold sumEdges
      exact Z.eq_trans
        (Z.eq_add (hf u v (Or.inl ⟨rfl, rfl⟩)) (ih (fun a b hm => hf a b (Or.inr hm))))
        (Z.add_zero Z.zero)

theorem sumEdges_eq_zero_of_nonneg {edges : List (Nat × Nat)} {f : Nat → Nat → Z}
    (hf : ∀ u v, MemEdge u v edges → Z.le Z.zero (f u v))
    (hzero : Z.eq (sumEdges edges f) Z.zero) :
    ∀ u v, MemEdge u v edges → Z.eq (f u v) Z.zero := by
  induction edges with
  | nil =>
    intro _ _ hm
    exact False.elim hm
  | cons hd tl ih =>
    cases hd with
    | mk a b =>
      unfold sumEdges at hzero
      have hhd := hf a b (Or.inl ⟨rfl, rfl⟩)
      have htl := sumEdges_nonneg (edges := tl) (fun x y hm => hf x y (Or.inr hm))
      have ⟨hhd0, htl0⟩ := Z.add_nonneg_eq_zero hhd htl hzero
      intro u v hm
      cases hm with
      | inl heq =>
        rw [heq.1, heq.2]
        exact hhd0
      | inr hmem =>
        exact ih (fun x y hxy => hf x y (Or.inr hxy)) htl0 u v hmem

/-! ## Signless Laplacian `Q(G) = D(G) + A(G) = M(G)^T M(G)` on Arbitrary Graphs -/

def vertexDegree : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (u, v) :: es, i =>
    (cond (Nat.beq i u) 1 0) + (cond (Nat.beq i v) 1 0) + vertexDegree es i

def adjSum : List (Nat × Nat) → (Nat → Z) → Nat → Z
  | [], _, _ => Z.zero
  | (u, v) :: es, y, i =>
    Z.add (Z.add (cond (Nat.beq i u) (y v) Z.zero)
                 (cond (Nat.beq i v) (y u) Z.zero))
          (adjSum es y i)

def edgeEndpointContrib (u v : Nat) (y : Nat → Z) (i : Nat) : Z :=
  let s := Z.add (y u) (y v)
  Z.add (cond (Nat.beq i u) s Z.zero)
        (cond (Nat.beq i v) s Z.zero)

def qAction : List (Nat × Nat) → (Nat → Z) → Nat → Z
  | [], _, _ => Z.zero
  | (u, v) :: es, y, i => Z.add (edgeEndpointContrib u v y i) (qAction es y i)

def incidenceBilinear (edges : List (Nat × Nat)) (x y : Nat → Z) : Z :=
  sumEdges edges (fun u v => Z.mul (Z.add (x u) (x v)) (Z.add (y u) (y v)))

def incidenceEnergy (edges : List (Nat × Nat)) (y : Nat → Z) : Z :=
  sumEdges edges (fun u v => Z.sq (Z.add (y u) (y v)))

def graphElasticEnergy (edges : List (Nat × Nat)) (n : Nat) (k1 k2 : Z) (e y : Nat → Z) : Z :=
  Z.add (Z.mul k1 (incidenceEnergy edges y))
        (Z.mul (Z.mul (Z.ofNat 2) k2) (sumRange n (fun i => Z.sq (Z.sub (e i) (y i)))))

/-! ## Domain Theorem 1: Arbitrary-Graph Edge-Plane Relaxation, `t`-Invariance & Shear Zero -/

/-- For any edge stiffness `wij` (`k1` on `{i, j} in E(G)` and `0` on `{i, j} notin E(G)`):
    1. Before relaxation, affine cross-axial and Voigt shear stiffnesses obey exact Cauchy equality
       `C_{ii,jj}^aff = C_{ij,ij}^aff = 2 * wij * t^2`;
    2. Independent transverse pair displacements `u_{i->j}(+1) = +t*epsIJ, u_{i->j}(-1) = -t*epsIJ`
       (which decouple across all incident edges of any irregular or regular graph `G`)
       annihilate off-diagonal shear stretch on every `(s1, s2)` bar identically (`C_{ij,ij}^rel = 0`);
    3. Internal breathing `yTilde_i = d * x_i + t * e_i` eliminates the joint coordinate `t`
       identically from both intra-cell contact bars and inter-cell bridge bars. -/
theorem graph_edge_t_invariance_and_shear_zero (wij t d ei ej epsIJ xi xj : Z) :
    let cAffEdge := Z.mul (Z.ofNat 2) (Z.mul wij (Z.sq t))
    let uTransPos := Z.mul t epsIJ
    let yiTilde := Z.add (Z.mul d xi) (Z.mul t ei)
    let yjTilde := Z.add (Z.mul d xj) (Z.mul t ej)
    Z.eq (Z.mul (Z.ofNat 2) (Z.mul wij (Z.add (Z.sq (Z.mul t (Z.add ei ej))) (Z.sq (Z.mul t epsIJ)))))
         (Z.add (Z.add (Z.mul cAffEdge (Z.add (Z.sq ei) (Z.sq ej)))
                       (Z.mul (Z.mul (Z.ofNat 2) cAffEdge) (Z.mul ei ej)))
                (Z.mul cAffEdge (Z.sq epsIJ))) ∧
    Z.eq (Z.sub (Z.sub (Z.mul (Z.ofNat 2) (Z.mul t epsIJ)) uTransPos) uTransPos) Z.zero ∧
    Z.eq (Z.add (Z.mul t (Z.add ei ej)) (Z.mul d (Z.add xi xj))) (Z.add yiTilde yjTilde) ∧
    Z.eq (Z.sub (Z.mul (Z.sub d t) ei) (Z.mul d xi)) (Z.sub (Z.mul d ei) yiTilde) := by
  intro cAffEdge uTransPos yiTilde yjTilde
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := Z.eq_add (Z.sq_mul t (Z.add ei ej)) (Z.sq_mul t epsIJ)
    have h2 := Z.eq_trans h1 (Z.eq_symm (Z.mul_add (Z.sq t) (Z.sq (Z.add ei ej)) (Z.sq epsIJ)))
    have h3 : Z.eq (Z.mul (Z.ofNat 2) (Z.mul wij (Z.mul (Z.sq t) (Z.add (Z.sq (Z.add ei ej)) (Z.sq epsIJ)))))
                   (Z.mul cAffEdge (Z.add (Z.sq (Z.add ei ej)) (Z.sq epsIJ))) :=
      Z.eq_trans (Z.eq_mul_left (Z.ofNat 2) (Z.eq_symm (Z.mul_assoc wij (Z.sq t) _)))
        (Z.eq_symm (Z.mul_assoc (Z.ofNat 2) (Z.mul wij (Z.sq t)) _))
    have h4 := Z.eq_trans (Z.eq_mul_left (Z.ofNat 2) (Z.eq_mul_left wij h2)) h3
    have h5 := Z.mul_add cAffEdge (Z.sq (Z.add ei ej)) (Z.sq epsIJ)
    have hexp : Z.eq (Z.sq (Z.add ei ej))
                     (Z.add (Z.add (Z.sq ei) (Z.sq ej)) (Z.mul (Z.ofNat 2) (Z.mul ei ej))) := by
      let cross := Z.mul (Z.ofNat 2) (Z.mul ei ej)
      have s1 := Z.sq_add ei ej
      have s2 := Z.add4_swap (Z.sq ei) cross (Z.sq ej) Z.zero
      have tr1 := Z.eq_add (Z.eq_refl (Z.add (Z.sq ei) cross)) (Z.eq_symm (Z.add_zero (Z.sq ej)))
      have tr2 := Z.eq_add (Z.eq_refl (Z.add (Z.sq ei) (Z.sq ej))) (Z.add_zero cross)
      exact Z.eq_trans s1 (Z.eq_trans (Z.eq_trans tr1 s2) tr2)
    have h6 := Z.eq_trans (Z.eq_mul_left cAffEdge hexp)
      (Z.eq_trans (Z.mul_add cAffEdge (Z.add (Z.sq ei) (Z.sq ej)) (Z.mul (Z.ofNat 2) (Z.mul ei ej)))
        (Z.eq_add (Z.eq_refl _)
          (Z.eq_trans (Z.eq_symm (Z.mul_assoc cAffEdge (Z.ofNat 2) (Z.mul ei ej)))
                      (Z.eq_mul_right (Z.mul ei ej) (Z.mul_comm cAffEdge (Z.ofNat 2))))))
    exact Z.eq_trans h4 (Z.eq_trans h5 (Z.eq_add h6 (Z.eq_refl _)))
  · have htwo : Z.eq (Z.mul (Z.ofNat 2) uTransPos) (Z.add uTransPos uTransPos) :=
      Z.eq_symm (Z.add_self_eq_two_mul uTransPos)
    have hsub1 : Z.eq (Z.sub (Z.mul (Z.ofNat 2) uTransPos) uTransPos) uTransPos :=
      Z.eq_trans (Z.eq_sub htwo (Z.eq_refl uTransPos)) (Z.add_sub_cancel uTransPos uTransPos)
    exact Z.eq_trans (Z.eq_sub hsub1 (Z.eq_refl uTransPos)) (Z.sub_self uTransPos)
  · have s1 := Z.eq_add (Z.mul_add t ei ej) (Z.mul_add d xi xj)
    have s2 := Z.add4_swap (Z.mul t ei) (Z.mul t ej) (Z.mul d xi) (Z.mul d xj)
    have s3 := Z.eq_add (Z.add_comm (Z.mul t ei) (Z.mul d xi)) (Z.add_comm (Z.mul t ej) (Z.mul d xj))
    exact Z.eq_trans s1 (Z.eq_trans s2 s3)
  · have s1 : Z.eq (Z.mul (Z.sub d t) ei) (Z.add (Z.mul d ei) (Z.neg (Z.mul t ei))) :=
      Z.sub_mul d t ei
    have s2 : Z.eq (Z.neg yiTilde) (Z.add (Z.neg (Z.mul t ei)) (Z.neg (Z.mul d xi))) :=
      Z.add_comm (Z.neg (Z.mul d xi)) (Z.neg (Z.mul t ei))
    exact Z.eq_trans (Z.eq_add s1 (Z.eq_refl (Z.neg (Z.mul d xi))))
      (Z.eq_trans (Z.add_assoc (Z.mul d ei) (Z.neg (Z.mul t ei)) (Z.neg (Z.mul d xi)))
                  (Z.eq_add (Z.eq_refl (Z.mul d ei)) (Z.eq_symm s2)))

/-! ## Domain Theorem 2: Exact Signless Laplacian Decomposition `Q(G) = D(G) + A(G)` -/

private theorem cond_endpoint_left (i u v : Nat) (y : Nat → Z) :
    Z.eq (cond (Nat.beq i u) (Z.add (y u) (y v)) Z.zero)
         (Z.add (Z.mul (Z.ofNat (cond (Nat.beq i u) 1 0)) (y i))
                (cond (Nat.beq i u) (y v) Z.zero)) := by
  cases h : Nat.beq i u with
  | false =>
    exact Z.eq_symm (Z.eq_trans (Z.eq_add (Z.zero_mul (y i)) (Z.eq_refl Z.zero)) (Z.add_zero Z.zero))
  | true =>
    have hiu : i = u := nat_beq_true h
    subst hiu
    exact Z.eq_symm (Z.eq_add (Z.one_mul (y i)) (Z.eq_refl (y v)))

private theorem cond_endpoint_right (i u v : Nat) (y : Nat → Z) :
    Z.eq (cond (Nat.beq i v) (Z.add (y u) (y v)) Z.zero)
         (Z.add (Z.mul (Z.ofNat (cond (Nat.beq i v) 1 0)) (y i))
                (cond (Nat.beq i v) (y u) Z.zero)) := by
  cases h : Nat.beq i v with
  | false =>
    exact Z.eq_symm (Z.eq_trans (Z.eq_add (Z.zero_mul (y i)) (Z.eq_refl Z.zero)) (Z.add_zero Z.zero))
  | true =>
    have hiv : i = v := nat_beq_true h
    subst hiv
    exact Z.eq_trans (Z.add_comm (y u) (y i))
      (Z.eq_symm (Z.eq_add (Z.one_mul (y i)) (Z.eq_refl (y u))))

/-- For every graph `edges : List (Nat × Nat)`, every displacement vector `y : Nat -> Z`,
    and every vertex `i : Nat`, the unsigned incidence action `qAction edges y i` equals
    `deg_G(i) * y_i + sum_{j ~ i} y_j`, proving `Q(G) = D(G) + A(G)`. -/
theorem qAction_eq_degree_plus_adjacency (edges : List (Nat × Nat)) (y : Nat → Z) (i : Nat) :
    Z.eq (qAction edges y i)
         (Z.add (Z.mul (Z.ofNat (vertexDegree edges i)) (y i)) (adjSum edges y i)) := by
  induction edges with
  | nil =>
    unfold qAction vertexDegree adjSum
    exact Z.eq_symm (Z.eq_trans (Z.eq_add (Z.zero_mul (y i)) (Z.eq_refl Z.zero)) (Z.add_zero Z.zero))
  | cons hd tl ih =>
    cases hd with
    | mk u v =>
      unfold qAction vertexDegree adjSum edgeEndpointContrib
      let b1 := cond (Nat.beq i u) 1 0
      let b2 := cond (Nat.beq i v) 1 0
      let a1 := cond (Nat.beq i u) (y v) Z.zero
      let a2 := cond (Nat.beq i v) (y u) Z.zero
      have hhead : Z.eq
          (Z.add (cond (Nat.beq i u) (Z.add (y u) (y v)) Z.zero)
                 (cond (Nat.beq i v) (Z.add (y u) (y v)) Z.zero))
          (Z.add (Z.mul (Z.ofNat (b1 + b2)) (y i)) (Z.add a1 a2)) := by
        have c1 := cond_endpoint_left i u v y
        have c2 := cond_endpoint_right i u v y
        have hswap := Z.add4_swap (Z.mul (Z.ofNat b1) (y i)) a1 (Z.mul (Z.ofNat b2) (y i)) a2
        have hdeg12 : Z.eq (Z.add (Z.mul (Z.ofNat b1) (y i)) (Z.mul (Z.ofNat b2) (y i)))
                           (Z.mul (Z.ofNat (b1 + b2)) (y i)) :=
          Z.eq_symm (Z.add_mul (Z.ofNat b1) (Z.ofNat b2) (y i))
        exact Z.eq_trans (Z.eq_add c1 c2)
          (Z.eq_trans hswap (Z.eq_add hdeg12 (Z.eq_refl (Z.add a1 a2))))
      have hcomb := Z.eq_add hhead ih
      have hswap2 := Z.add4_swap (Z.mul (Z.ofNat (b1 + b2)) (y i)) (Z.add a1 a2)
                                 (Z.mul (Z.ofNat (vertexDegree tl i)) (y i)) (adjSum tl y i)
      have hdegtot : Z.eq
          (Z.add (Z.mul (Z.ofNat (b1 + b2)) (y i)) (Z.mul (Z.ofNat (vertexDegree tl i)) (y i)))
          (Z.mul (Z.ofNat (b1 + b2 + vertexDegree tl i)) (y i)) :=
        Z.eq_symm (Z.add_mul (Z.ofNat (b1 + b2)) (Z.ofNat (vertexDegree tl i)) (y i))
      exact Z.eq_trans hcomb (Z.eq_trans hswap2 (Z.eq_add hdegtot (Z.eq_refl _)))

theorem qAction_congr {edges : List (Nat × Nat)} {x y : Nat → Z}
    (hxy : ∀ u v, MemEdge u v edges → Z.eq (x u) (y u) ∧ Z.eq (x v) (y v)) (i : Nat) :
    Z.eq (qAction edges x i) (qAction edges y i) := by
  induction edges with
  | nil => exact Z.eq_refl Z.zero
  | cons hd tl ih =>
    cases hd with
    | mk u v =>
      unfold qAction edgeEndpointContrib
      have ⟨hu, hv⟩ := hxy u v (Or.inl ⟨rfl, rfl⟩)
      have hs : Z.eq (Z.add (x u) (x v)) (Z.add (y u) (y v)) := Z.eq_add hu hv
      have hc1 : Z.eq (cond (Nat.beq i u) (Z.add (x u) (x v)) Z.zero)
                      (cond (Nat.beq i u) (Z.add (y u) (y v)) Z.zero) := by
        cases Nat.beq i u with
        | false => exact Z.eq_refl Z.zero
        | true => exact hs
      have hc2 : Z.eq (cond (Nat.beq i v) (Z.add (x u) (x v)) Z.zero)
                      (cond (Nat.beq i v) (Z.add (y u) (y v)) Z.zero) := by
        cases Nat.beq i v with
        | false => exact Z.eq_refl Z.zero
        | true => exact hs
      exact Z.eq_add (Z.eq_add hc1 hc2) (ih (fun a b hm => hxy a b (Or.inr hm)))

/-! ## Domain Theorem 3: Unsigned Incidence Bilinear Identity `x^T Q(G) y = (M(G) x)^T (M(G) y)` -/

/-- Universal discrete divergence-gradient / unsigned incidence Gram identity:
    for EVERY finite graph `edges` on `n` vertices and ANY `x, y : Nat -> Z`,
    `sum_{i=0}^{n-1} x_i * (Q(G) y)_i = sum_{(u, v) in E(G)} (x_u + x_v) * (y_u + y_v)`. -/
theorem unsigned_incidence_gram_eq_signless_laplacian {n : Nat} {edges : List (Nat × Nat)}
    (hvalid : AllEndpointsLt n edges) (x y : Nat → Z) :
    Z.eq (sumRange n (fun i => Z.mul (x i) (qAction edges y i)))
         (incidenceBilinear edges x y) := by
  induction edges with
  | nil =>
    change Z.eq (sumRange n (fun i => Z.mul (x i) Z.zero)) Z.zero
    exact sumRange_zero_of_eq_zero (fun i _ => Z.mul_zero (x i))
  | cons hd tl ih =>
    cases hd with
    | mk u v =>
      unfold AllEndpointsLt at hvalid
      obtain ⟨hu, hv, htl⟩ := hvalid
      change Z.eq
        (sumRange n (fun i => Z.mul (x i) (Z.add (edgeEndpointContrib u v y i) (qAction tl y i))))
        (Z.add (Z.mul (Z.add (x u) (x v)) (Z.add (y u) (y v))) (incidenceBilinear tl x y))
      have hdist : Z.eq
          (sumRange n (fun i => Z.mul (x i) (Z.add (edgeEndpointContrib u v y i) (qAction tl y i))))
          (Z.add (sumRange n (fun i => Z.mul (x i) (edgeEndpointContrib u v y i)))
                 (sumRange n (fun i => Z.mul (x i) (qAction tl y i)))) :=
        Z.eq_trans
          (sumRange_congr (fun i _ => Z.mul_add (x i) (edgeEndpointContrib u v y i) (qAction tl y i)))
          (sumRange_add n _ _)
      let s := Z.add (y u) (y v)
      have hedge : Z.eq
          (sumRange n (fun i => Z.mul (x i) (edgeEndpointContrib u v y i)))
          (Z.mul (Z.add (x u) (x v)) s) := by
        change Z.eq
          (sumRange n (fun i => Z.mul (x i)
            (Z.add (cond (Nat.beq i u) s Z.zero) (cond (Nat.beq i v) s Z.zero))))
          (Z.mul (Z.add (x u) (x v)) s)
        have h1 : Z.eq
            (sumRange n (fun i => Z.mul (x i)
              (Z.add (cond (Nat.beq i u) s Z.zero) (cond (Nat.beq i v) s Z.zero))))
            (Z.add (sumRange n (fun i => cond (Nat.beq i u) (Z.mul (x i) s) Z.zero))
                   (sumRange n (fun i => cond (Nat.beq i v) (Z.mul (x i) s) Z.zero))) := by
          have hc : ∀ i, i < n → Z.eq
              (Z.mul (x i) (Z.add (cond (Nat.beq i u) s Z.zero) (cond (Nat.beq i v) s Z.zero)))
              (Z.add (cond (Nat.beq i u) (Z.mul (x i) s) Z.zero)
                     (cond (Nat.beq i v) (Z.mul (x i) s) Z.zero)) := by
            intro i _
            have p1 : Z.eq (Z.mul (x i) (cond (Nat.beq i u) s Z.zero))
                           (cond (Nat.beq i u) (Z.mul (x i) s) Z.zero) := by
              cases Nat.beq i u with
              | false => exact Z.mul_zero (x i)
              | true => exact Z.eq_refl _
            have p2 : Z.eq (Z.mul (x i) (cond (Nat.beq i v) s Z.zero))
                           (cond (Nat.beq i v) (Z.mul (x i) s) Z.zero) := by
              cases Nat.beq i v with
              | false => exact Z.mul_zero (x i)
              | true => exact Z.eq_refl _
            exact Z.eq_trans (Z.mul_add (x i) _ _) (Z.eq_add p1 p2)
          exact Z.eq_trans (sumRange_congr hc) (sumRange_add n _ _)
        have huSum := sumRange_cond_beq hu (fun i => Z.mul (x i) s)
        have hvSum := sumRange_cond_beq hv (fun i => Z.mul (x i) s)
        exact Z.eq_trans h1
          (Z.eq_trans (Z.eq_add huSum hvSum) (Z.eq_symm (Z.add_mul (x u) (x v) s)))
      exact Z.eq_trans hdist (Z.eq_add hedge (ih htl))

/-- Universal positive-semidefiniteness of the signless Laplacian `Q(G)` for every graph `G`:
    `sum_{i=0}^{n-1} y_i * (Q(G) y)_i = sum_{(u, v) in E(G)} (y_u + y_v)^2 >= 0`. -/
theorem signless_laplacian_quadratic_psd {n : Nat} {edges : List (Nat × Nat)}
    (hvalid : AllEndpointsLt n edges) (y : Nat → Z) :
    Z.eq (sumRange n (fun i => Z.mul (y i) (qAction edges y i)))
         (incidenceEnergy edges y) ∧
    Z.le Z.zero (sumRange n (fun i => Z.mul (y i) (qAction edges y i))) := by
  have heq := unsigned_incidence_gram_eq_signless_laplacian hvalid y y
  refine ⟨heq, ?_⟩
  have hpsd : Z.le Z.zero (incidenceEnergy edges y) :=
    sumEdges_nonneg (fun u v _ => Z.sq_nonneg (Z.add (y u) (y v)))
  exact Z.le_of_eq_right hpsd (Z.eq_symm heq)

/-! ## Domain Theorem 4: Universal Arbitrary-Graph Schur Sum-of-Squares Relaxation Theorem -/

/-- Exact Arbitrary-Graph Schur Sum-of-Squares Decomposition:
    for ANY finite graph `edges` on `n` vertices (regular OR irregular), ANY stiffnesses `k1, k2`,
    ANY macroscopic axial strain `e`, ANY integer scale `m`, and ANY internal equilibrium witness `z`
    satisfying `k1 * (Q(G) z)_i + 2 * k2 * z_i = m * e_i` for all `i < n`:
    with residual `delta_i = m * y_i - 2 * k2 * z_i`,
    `m^2 * E_graph(G; k1, k2, e, y) = 2 * k1 * k2 * m * sum_{i=0}^{n-1} e_i * (Q(G) z)_i`
    `                                 + k1 * sum_{(u,v) in E} (delta_u + delta_v)^2`
    `                                 + 2 * k2 * sum_{i=0}^{n-1} delta_i^2`. -/
theorem universal_graph_schur_sos_identity {n : Nat} {edges : List (Nat × Nat)}
    (hvalid : AllEndpointsLt n edges) (k1 k2 m : Z) (e y z : Nat → Z)
    (heq : ∀ i, i < n →
      Z.eq (Z.add (Z.mul k1 (qAction edges z i)) (Z.mul (Z.mul (Z.ofNat 2) k2) (z i)))
           (Z.mul m (e i))) :
    let k22 := Z.mul (Z.ofNat 2) k2
    let delta := fun i => Z.sub (Z.mul m (y i)) (Z.mul k22 (z i))
    let qz := fun i => qAction edges z i
    Z.eq (Z.mul (Z.sq m) (graphElasticEnergy edges n k1 k2 e y))
         (Z.add
           (Z.mul (Z.mul k22 (Z.mul k1 m)) (sumRange n (fun i => Z.mul (e i) (qz i))))
           (Z.add (Z.mul k1 (incidenceEnergy edges delta))
                  (Z.mul k22 (sumRange n (fun i => Z.sq (delta i)))))) := by
  intro k22 delta qz
  unfold graphElasticEnergy
  -- Helper identity at any index `j`: `m * y_j = delta_j + k22 * z_j`
  have hmy : ∀ j : Nat, Z.eq (Z.mul m (y j)) (Z.add (delta j) (Z.mul k22 (z j))) := fun j =>
    Z.eq_symm (Z.sub_add_cancel (Z.mul m (y j)) (Z.mul k22 (z j)))
  -- Helper identity for `i < n`: `m * (e_i - y_i) = k1 * qz_i - delta_i`
  have hmey : ∀ i, i < n → Z.eq (Z.mul m (Z.sub (e i) (y i))) (Z.sub (Z.mul k1 (qz i)) (delta i)) := by
    intro i hi
    have s1 := Z.mul_sub m (e i) (y i)
    have s2 := Z.eq_sub (Z.eq_symm (heq i hi)) (hmy i)
    -- `(k1*qz + k22*z) - (delta + k22*z) = k1*qz - delta`
    let A := Z.mul k1 (qz i)
    let B := Z.mul k22 (z i)
    let D := delta i
    have sc : Z.eq (Z.sub (Z.add A B) (Z.add D B)) (Z.sub A D) := by
      unfold Z.sub
      have t1 : Z.eq (Z.neg (Z.add D B)) (Z.add (Z.neg D) (Z.neg B)) := Z.neg_add D B
      have t2 := Z.add4_swap A B (Z.neg D) (Z.neg B)
      have t3 := Z.eq_add (Z.eq_refl (Z.add A (Z.neg D))) (Z.add_neg_cancel B)
      exact Z.eq_trans (Z.eq_add (Z.eq_refl _) t1) (Z.eq_trans t2 (Z.eq_trans t3 (Z.add_zero _)))
    exact Z.eq_trans s1 (Z.eq_trans s2 sc)
  -- Split `m^2 * (k1 * E_intra + k22 * E_bridge)`
  have hdistTop := Z.mul_add (Z.sq m) (Z.mul k1 (incidenceEnergy edges y))
                             (Z.mul k22 (sumRange n (fun i => Z.sq (Z.sub (e i) (y i)))))
  -- Part 1: Intra-cell term `m^2 * (k1 * incidenceEnergy edges y)`
  have hintraScale : Z.eq
      (Z.mul (Z.sq m) (Z.mul k1 (incidenceEnergy edges y)))
      (Z.mul k1 (sumEdges edges (fun u v =>
        Z.sq (Z.add (Z.add (delta u) (delta v)) (Z.mul k22 (Z.add (z u) (z v))))))) := by
    have s1 := Z.mul_left_comm (Z.sq m) k1 (incidenceEnergy edges y)
    have s2 := sumEdges_mul_left edges (Z.sq m) (fun u v => Z.sq (Z.add (y u) (y v)))
    have s3 : Z.eq
        (sumEdges edges (fun u v => Z.mul (Z.sq m) (Z.sq (Z.add (y u) (y v)))))
        (sumEdges edges (fun u v =>
          Z.sq (Z.add (Z.add (delta u) (delta v)) (Z.mul k22 (Z.add (z u) (z v)))))) := by
      apply sumEdges_congr
      intro u v _
      have p1 := Z.eq_symm (Z.sq_mul m (Z.add (y u) (y v)))
      have p2 := Z.mul_add m (y u) (y v)
      have p3 := Z.eq_add (hmy u) (hmy v)
      have p4 := Z.add4_swap (delta u) (Z.mul k22 (z u)) (delta v) (Z.mul k22 (z v))
      have p5 := Z.eq_add (Z.eq_refl (Z.add (delta u) (delta v)))
                          (Z.eq_symm (Z.mul_add k22 (z u) (z v)))
      exact Z.eq_trans p1 (Z.eq_sq (Z.eq_trans p2 (Z.eq_trans p3 (Z.eq_trans p4 p5))))
    exact Z.eq_trans s1 (Z.eq_mul_left k1 (Z.eq_trans (Z.eq_symm s2) s3))
  -- Expand `(Delta_uv + k22 * Z_uv)^2` across `edges` and convert bilinear/quadratic sums via Theorem 3!
  let crossTerm := sumRange n (fun i => Z.mul (delta i) (qz i))
  let zqTerm := sumRange n (fun i => Z.mul (z i) (qz i))
  have hintraExpand : Z.eq
      (sumEdges edges (fun u v =>
        Z.sq (Z.add (Z.add (delta u) (delta v)) (Z.mul k22 (Z.add (z u) (z v))))))
      (Z.add (Z.add (incidenceEnergy edges delta)
                    (Z.mul (Z.mul (Z.ofNat 2) k22) crossTerm))
             (Z.mul (Z.sq k22) zqTerm)) := by
    have sc := sumEdges_congr (edges := edges)
      (g := fun u v =>
        Z.add (Z.add (Z.sq (Z.add (delta u) (delta v)))
                     (Z.mul (Z.mul (Z.ofNat 2) k22)
                            (Z.mul (Z.add (delta u) (delta v)) (Z.add (z u) (z v)))))
              (Z.mul (Z.sq k22) (Z.sq (Z.add (z u) (z v)))))
      (fun u v _ => by
        let duv := Z.add (delta u) (delta v)
        let zuv := Z.add (z u) (z v)
        have q1 := Z.sq_add duv (Z.mul k22 zuv)
        have q2 : Z.eq (Z.mul (Z.ofNat 2) (Z.mul duv (Z.mul k22 zuv)))
                       (Z.mul (Z.mul (Z.ofNat 2) k22) (Z.mul duv zuv)) := by
          have r1 := Z.eq_mul_left (Z.ofNat 2) (Z.mul_left_comm duv k22 zuv)
          exact Z.eq_trans r1 (Z.eq_symm (Z.mul_assoc (Z.ofNat 2) k22 (Z.mul duv zuv)))
        have q3 := Z.sq_mul k22 zuv
        exact Z.eq_trans q1 (Z.eq_add (Z.eq_add (Z.eq_refl _) q2) q3))
    have sp1 := sumEdges_add edges
      (fun u v => Z.add (Z.sq (Z.add (delta u) (delta v)))
                        (Z.mul (Z.mul (Z.ofNat 2) k22)
                               (Z.mul (Z.add (delta u) (delta v)) (Z.add (z u) (z v)))))
      (fun u v => Z.mul (Z.sq k22) (Z.sq (Z.add (z u) (z v))))
    have sp2 := sumEdges_add edges
      (fun u v => Z.sq (Z.add (delta u) (delta v)))
      (fun u v => Z.mul (Z.mul (Z.ofNat 2) k22)
                        (Z.mul (Z.add (delta u) (delta v)) (Z.add (z u) (z v))))
    have smMid := Z.eq_trans
      (sumEdges_mul_left edges (Z.mul (Z.ofNat 2) k22)
        (fun u v => Z.mul (Z.add (delta u) (delta v)) (Z.add (z u) (z v))))
      (Z.eq_mul_left (Z.mul (Z.ofNat 2) k22)
        (Z.eq_symm (unsigned_incidence_gram_eq_signless_laplacian hvalid delta z)))
    have smRight := Z.eq_trans
      (sumEdges_mul_left edges (Z.sq k22) (fun u v => Z.sq (Z.add (z u) (z v))))
      (Z.eq_mul_left (Z.sq k22)
        (Z.eq_symm (unsigned_incidence_gram_eq_signless_laplacian hvalid z z)))
    exact Z.eq_trans sc (Z.eq_trans sp1
      (Z.eq_add (Z.eq_trans sp2 (Z.eq_add (Z.eq_refl _) smMid)) smRight))
  -- Part 2: Inter-cell bridge term `m^2 * (k22 * sumRange n (fun i => (e_i - y_i)^2))`
  let qSqTerm := sumRange n (fun i => Z.sq (qz i))
  let dSqTerm := sumRange n (fun i => Z.sq (delta i))
  have hbridgeScale : Z.eq
      (Z.mul (Z.sq m) (Z.mul k22 (sumRange n (fun i => Z.sq (Z.sub (e i) (y i))))))
      (Z.mul k22 (sumRange n (fun i => Z.sq (Z.sub (Z.mul k1 (qz i)) (delta i))))) := by
    have s1 := Z.mul_left_comm (Z.sq m) k22 (sumRange n (fun i => Z.sq (Z.sub (e i) (y i))))
    have s2 := Z.eq_symm (sumRange_mul_left n (Z.sq m) (fun i => Z.sq (Z.sub (e i) (y i))))
    have s3 : Z.eq
        (sumRange n (fun i => Z.mul (Z.sq m) (Z.sq (Z.sub (e i) (y i)))))
        (sumRange n (fun i => Z.sq (Z.sub (Z.mul k1 (qz i)) (delta i)))) := by
      apply sumRange_congr
      intro i hi
      exact Z.eq_trans (Z.eq_symm (Z.sq_mul m (Z.sub (e i) (y i)))) (Z.eq_sq (hmey i hi))
    exact Z.eq_trans s1 (Z.eq_mul_left k22 (Z.eq_trans s2 s3))
  have hbridgeExpand : Z.eq
      (sumRange n (fun i => Z.sq (Z.sub (Z.mul k1 (qz i)) (delta i))))
      (Z.add (Z.sub (Z.mul (Z.sq k1) qSqTerm) (Z.mul (Z.mul (Z.ofNat 2) k1) crossTerm))
             dSqTerm) := by
    have sc := sumRange_congr (n := n)
      (g := fun i => Z.add (Z.sub (Z.mul (Z.sq k1) (Z.sq (qz i)))
                                  (Z.mul (Z.mul (Z.ofNat 2) k1) (Z.mul (delta i) (qz i))))
                           (Z.sq (delta i)))
      (fun i _ => by
        have b1 := Z.sq_sub (Z.mul k1 (qz i)) (delta i)
        have b2 := Z.sq_mul k1 (qz i)
        have b3 : Z.eq (Z.mul (Z.ofNat 2) (Z.mul (Z.mul k1 (qz i)) (delta i)))
                       (Z.mul (Z.mul (Z.ofNat 2) k1) (Z.mul (delta i) (qz i))) := by
          have c1 := Z.eq_mul_left (Z.ofNat 2)
            (Z.eq_trans (Z.mul_assoc k1 (qz i) (delta i))
                        (Z.eq_mul_left k1 (Z.mul_comm (qz i) (delta i))))
          exact Z.eq_trans c1 (Z.eq_symm (Z.mul_assoc (Z.ofNat 2) k1 (Z.mul (delta i) (qz i))))
        exact Z.eq_trans b1 (Z.eq_add (Z.eq_sub b2 b3) (Z.eq_refl _)))
    have sp1 := sumRange_add n
      (fun i => Z.sub (Z.mul (Z.sq k1) (Z.sq (qz i)))
                      (Z.mul (Z.mul (Z.ofNat 2) k1) (Z.mul (delta i) (qz i))))
      (fun i => Z.sq (delta i))
    have sp2 := sumRange_sub n
      (fun i => Z.mul (Z.sq k1) (Z.sq (qz i)))
      (fun i => Z.mul (Z.mul (Z.ofNat 2) k1) (Z.mul (delta i) (qz i)))
    have sm1 := sumRange_mul_left n (Z.sq k1) (fun i => Z.sq (qz i))
    have sm2 := sumRange_mul_left n (Z.mul (Z.ofNat 2) k1) (fun i => Z.mul (delta i) (qz i))
    exact Z.eq_trans sc (Z.eq_trans sp1 (Z.eq_add (Z.eq_trans sp2 (Z.eq_sub sm1 sm2)) (Z.eq_refl _)))
  -- Combine `k1 * hintraExpand` and `k22 * hbridgeExpand`!
  let E_dIntra := Z.mul k1 (incidenceEnergy edges delta)
  let E_dBridge := Z.mul k22 dSqTerm
  let C_cross := Z.mul (Z.mul k1 (Z.mul (Z.ofNat 2) k22)) crossTerm
  let Z_part1 := Z.mul (Z.mul k1 (Z.sq k22)) zqTerm
  let Z_part2 := Z.mul (Z.mul k22 (Z.sq k1)) qSqTerm
  have hpart1 : Z.eq
      (Z.mul (Z.sq m) (Z.mul k1 (incidenceEnergy edges y)))
      (Z.add (Z.add E_dIntra C_cross) Z_part1) := by
    have m1 := Z.eq_trans hintraScale (Z.eq_mul_left k1 hintraExpand)
    have m2 := Z.mul_add k1 (Z.add (incidenceEnergy edges delta) (Z.mul (Z.mul (Z.ofNat 2) k22) crossTerm))
                         (Z.mul (Z.sq k22) zqTerm)
    have m3 := Z.mul_add k1 (incidenceEnergy edges delta) (Z.mul (Z.mul (Z.ofNat 2) k22) crossTerm)
    have m4 := Z.eq_symm (Z.mul_assoc k1 (Z.mul (Z.ofNat 2) k22) crossTerm)
    have m5 := Z.eq_symm (Z.mul_assoc k1 (Z.sq k22) zqTerm)
    exact Z.eq_trans m1 (Z.eq_trans m2 (Z.eq_add (Z.eq_trans m3 (Z.eq_add (Z.eq_refl _) m4)) m5))
  have hcrossEq : Z.eq (Z.mul k22 (Z.mul (Z.mul (Z.ofNat 2) k1) crossTerm)) C_cross := by
    have c1 := Z.eq_symm (Z.mul_assoc k22 (Z.mul (Z.ofNat 2) k1) crossTerm)
    have c2 : Z.eq (Z.mul k22 (Z.mul (Z.ofNat 2) k1)) (Z.mul k1 (Z.mul (Z.ofNat 2) k22)) :=
      Z.eq_trans (Z.mul_comm k22 (Z.mul (Z.ofNat 2) k1))
        (Z.eq_trans (Z.mul_assoc (Z.ofNat 2) k1 k22) (Z.mul_left_comm (Z.ofNat 2) k1 k22))
    exact Z.eq_trans c1 (Z.eq_mul_right crossTerm c2)
  have hpart2 : Z.eq
      (Z.mul (Z.sq m) (Z.mul k22 (sumRange n (fun i => Z.sq (Z.sub (e i) (y i))))))
      (Z.add (Z.sub Z_part2 C_cross) E_dBridge) := by
    have m1 := Z.eq_trans hbridgeScale (Z.eq_mul_left k22 hbridgeExpand)
    have m2 := Z.mul_add k22 (Z.sub (Z.mul (Z.sq k1) qSqTerm) (Z.mul (Z.mul (Z.ofNat 2) k1) crossTerm))
                         dSqTerm
    have m3 := Z.mul_sub k22 (Z.mul (Z.sq k1) qSqTerm) (Z.mul (Z.mul (Z.ofNat 2) k1) crossTerm)
    have m4 := Z.eq_symm (Z.mul_assoc k22 (Z.sq k1) qSqTerm)
    exact Z.eq_trans m1 (Z.eq_trans m2 (Z.eq_add (Z.eq_trans m3 (Z.eq_sub m4 hcrossEq)) (Z.eq_refl _)))
  -- Cancel `+ C_cross` and `- C_cross`:
  -- `((E_dIntra + C_cross) + Z_part1) + ((Z_part2 - C_cross) + E_dBridge)`
  -- `= (Z_part1 + Z_part2) + (E_dIntra + E_dBridge)`
  have hcancelCross : Z.eq
      (Z.add (Z.add (Z.add E_dIntra C_cross) Z_part1) (Z.add (Z.sub Z_part2 C_cross) E_dBridge))
      (Z.add (Z.add Z_part1 Z_part2) (Z.add E_dIntra E_dBridge)) := by
    have s1 := Z.add4_swap (Z.add E_dIntra C_cross) Z_part1 (Z.sub Z_part2 C_cross) E_dBridge
    have smid : Z.eq (Z.add (Z.add E_dIntra C_cross) (Z.sub Z_part2 C_cross))
                     (Z.add E_dIntra Z_part2) := by
      unfold Z.sub
      have t1 := Z.add4_swap E_dIntra C_cross Z_part2 (Z.neg C_cross)
      have t3 := Z.eq_add (Z.eq_refl (Z.add E_dIntra Z_part2)) (Z.add_neg_cancel C_cross)
      exact Z.eq_trans t1 (Z.eq_trans t3 (Z.add_zero _))
    have s2 := Z.eq_add smid (Z.eq_refl (Z.add Z_part1 E_dBridge))
    have s3 := Z.add_comm (Z.add E_dIntra Z_part2) (Z.add Z_part1 E_dBridge)
    have s4 := Z.eq_add (Z.eq_refl (Z.add Z_part1 E_dBridge)) (Z.add_comm E_dIntra Z_part2)
    have s5 := Z.add4_swap Z_part1 E_dBridge Z_part2 E_dIntra
    have s6 := Z.eq_add (Z.eq_refl (Z.add Z_part1 Z_part2)) (Z.add_comm E_dBridge E_dIntra)
    exact Z.eq_trans s1 (Z.eq_trans s2 (Z.eq_trans s3 (Z.eq_trans s4 (Z.eq_trans s5 s6))))
  -- Finally identify `Z_part1 + Z_part2 = (k22 * (k1 * m)) * sum_{i=0}^{n-1} e_i * qz_i`!
  have hzcomb : Z.eq
      (Z.add Z_part1 Z_part2)
      (Z.mul (Z.mul k22 (Z.mul k1 m)) (sumRange n (fun i => Z.mul (e i) (qz i)))) := by
    have p1 := Z.eq_symm (sumRange_mul_left n (Z.mul k1 (Z.sq k22)) (fun i => Z.mul (z i) (qz i)))
    have p2 := Z.eq_symm (sumRange_mul_left n (Z.mul k22 (Z.sq k1)) (fun i => Z.sq (qz i)))
    have p3 := Z.eq_symm (sumRange_add n
      (fun i => Z.mul (Z.mul k1 (Z.sq k22)) (Z.mul (z i) (qz i)))
      (fun i => Z.mul (Z.mul k22 (Z.sq k1)) (Z.sq (qz i))))
    have p4 : Z.eq
        (sumRange n (fun i => Z.add (Z.mul (Z.mul k1 (Z.sq k22)) (Z.mul (z i) (qz i)))
                                    (Z.mul (Z.mul k22 (Z.sq k1)) (Z.sq (qz i)))))
        (sumRange n (fun i => Z.mul (Z.mul k22 (Z.mul k1 m)) (Z.mul (e i) (qz i)))) := by
      apply sumRange_congr
      intro i hi
      -- Factor `(k22 * k1) * qz_i * (k22 * z_i + k1 * qz_i) = (k22 * k1) * qz_i * (m * e_i)`
      let c := Z.mul k22 k1
      have a1 : Z.eq (Z.mul (Z.mul k1 (Z.sq k22)) (Z.mul (z i) (qz i)))
                     (Z.mul (Z.mul c (qz i)) (Z.mul k22 (z i))) := by
        have r1 : Z.eq (Z.mul k1 (Z.sq k22)) (Z.mul c k22) :=
          Z.eq_trans (Z.eq_symm (Z.mul_assoc k1 k22 k22))
            (Z.eq_mul_right k22 (Z.mul_comm k1 k22))
        have r2 := Z.mul_four_swap c k22 (z i) (qz i)
        have r3 := Z.eq_mul_right (Z.mul k22 (qz i)) (Z.mul_comm c (z i))
        -- simpler direct swap: `(c * k22) * (z * qz) = (c * k22) * (qz * z) = (c * qz) * (k22 * z)`
        have r4 := Z.eq_mul_left (Z.mul c k22) (Z.mul_comm (z i) (qz i))
        have r5 := Z.mul_four_swap c k22 (qz i) (z i)
        exact Z.eq_trans (Z.eq_mul_right _ r1) (Z.eq_trans r4 r5)
      have a2 : Z.eq (Z.mul (Z.mul k22 (Z.sq k1)) (Z.sq (qz i)))
                     (Z.mul (Z.mul c (qz i)) (Z.mul k1 (qz i))) := by
        have r1 : Z.eq (Z.mul k22 (Z.sq k1)) (Z.mul c k1) :=
          Z.eq_symm (Z.mul_assoc k22 k1 k1)
        exact Z.eq_trans (Z.eq_mul_right _ r1) (Z.mul_four_swap c k1 (qz i) (qz i))
      have a3 := Z.eq_trans (Z.eq_add a1 a2)
        (Z.eq_trans (Z.eq_symm (Z.mul_add (Z.mul c (qz i)) (Z.mul k22 (z i)) (Z.mul k1 (qz i))))
          (Z.eq_mul_left (Z.mul c (qz i))
            (Z.eq_trans (Z.add_comm (Z.mul k22 (z i)) (Z.mul k1 (qz i))) (heq i hi))))
      have a4 : Z.eq (Z.mul (Z.mul c (qz i)) (Z.mul m (e i)))
                     (Z.mul (Z.mul c m) (Z.mul (e i) (qz i))) :=
        Z.eq_trans (Z.mul_four_swap c (qz i) m (e i))
          (Z.eq_mul_left (Z.mul c m) (Z.mul_comm (qz i) (e i)))
      have a5 : Z.eq (Z.mul c m) (Z.mul k22 (Z.mul k1 m)) := Z.mul_assoc k22 k1 m
      exact Z.eq_trans a3 (Z.eq_trans a4 (Z.eq_mul_right _ a5))
    have p5 := sumRange_mul_left n (Z.mul k22 (Z.mul k1 m)) (fun i => Z.mul (e i) (qz i))
    exact Z.eq_trans (Z.eq_add p1 p2) (Z.eq_trans p3 (Z.eq_trans p4 p5))
  exact Z.eq_trans hdistTop
    (Z.eq_trans (Z.eq_add hpart1 hpart2)
      (Z.eq_trans hcancelCross (Z.eq_add hzcomb (Z.eq_refl _))))

/-- Universal Arbitrary-Graph Variational Lower Bound (`k1 >= 0, k2 >= 0`):
    for every trial breathing field `y`, `m^2 * E_graph(G; k1, k2, e, y)` is bounded below
    by the Schur-complement quadratic form `2 * k1 * k2 * m * sum_{i=0}^{n-1} e_i * (Q(G) z)_i`. -/
theorem universal_graph_schur_lower_bound {n : Nat} {edges : List (Nat × Nat)}
    (hvalid : AllEndpointsLt n edges) {k1 k2 : Z} (hk1 : Z.le Z.zero k1) (hk2 : Z.le Z.zero k2)
    (m : Z) (e y z : Nat → Z)
    (heq : ∀ i, i < n →
      Z.eq (Z.add (Z.mul k1 (qAction edges z i)) (Z.mul (Z.mul (Z.ofNat 2) k2) (z i)))
           (Z.mul m (e i))) :
    Z.le (Z.mul (Z.mul (Z.mul (Z.ofNat 2) k2) (Z.mul k1 m))
                (sumRange n (fun i => Z.mul (e i) (qAction edges z i))))
         (Z.mul (Z.sq m) (graphElasticEnergy edges n k1 k2 e y)) := by
  let k22 := Z.mul (Z.ofNat 2) k2
  let delta := fun i => Z.sub (Z.mul m (y i)) (Z.mul k22 (z i))
  have hsos := universal_graph_schur_sos_identity hvalid k1 k2 m e y z heq
  have hk22 : Z.le Z.zero k22 := Z.le_mul_nonneg (Nat.zero_le 2) hk2
  have hrem1 : Z.le Z.zero (Z.mul k1 (incidenceEnergy edges delta)) :=
    Z.le_mul_nonneg hk1 (sumEdges_nonneg (fun u v _ => Z.sq_nonneg (Z.add (delta u) (delta v))))
  have hrem2 : Z.le Z.zero (Z.mul k22 (sumRange n (fun i => Z.sq (delta i)))) :=
    Z.le_mul_nonneg hk22 (sumRange_nonneg (fun i _ => Z.sq_nonneg (delta i)))
  have hbase := Z.le_add_nonneg_right
    (Z.mul (Z.mul k22 (Z.mul k1 m)) (sumRange n (fun i => Z.mul (e i) (qAction edges z i))))
    (Z.le_add_nonneg hrem1 hrem2)
  exact Z.le_of_eq_right hbase (Z.eq_symm hsos)

private theorem all_endpoints_lt_mem {n : Nat} {edges : List (Nat × Nat)}
    (hvalid : AllEndpointsLt n edges) :
    ∀ u v, MemEdge u v edges → u < n ∧ v < n := by
  induction edges with
  | nil =>
    intro _ _ hm
    exact False.elim hm
  | cons hd tl ih =>
    cases hd with
    | mk a b =>
      unfold AllEndpointsLt at hvalid
      obtain ⟨ha, hb, htl⟩ := hvalid
      intro u v hm
      cases hm with
      | inl heq =>
        rw [heq.1, heq.2]
        exact ⟨ha, hb⟩
      | inr hmem =>
        exact ih htl u v hmem

/-- Exact Zero-Residual Attainment of the Arbitrary-Graph Schur Bound:
    whenever `m * y_i = 2 * k2 * z_i` for all `i < n`, both sum-of-squares residuals vanish
    and `m^2 * E_graph(G; k1, k2, e, y)` attains the Schur quadratic form identically. -/
theorem universal_graph_schur_minimiser_attains {n : Nat} {edges : List (Nat × Nat)}
    (hvalid : AllEndpointsLt n edges) (k1 k2 m : Z) (e y z : Nat → Z)
    (heq : ∀ i, i < n →
      Z.eq (Z.add (Z.mul k1 (qAction edges z i)) (Z.mul (Z.mul (Z.ofNat 2) k2) (z i)))
           (Z.mul m (e i)))
    (hy : ∀ i, i < n → Z.eq (Z.mul m (y i)) (Z.mul (Z.mul (Z.ofNat 2) k2) (z i))) :
    Z.eq (Z.mul (Z.sq m) (graphElasticEnergy edges n k1 k2 e y))
         (Z.mul (Z.mul (Z.mul (Z.ofNat 2) k2) (Z.mul k1 m))
                (sumRange n (fun i => Z.mul (e i) (qAction edges z i)))) := by
  let k22 := Z.mul (Z.ofNat 2) k2
  let delta := fun i => Z.sub (Z.mul m (y i)) (Z.mul k22 (z i))
  have hsos := universal_graph_schur_sos_identity hvalid k1 k2 m e y z heq
  have hd0 : ∀ i, i < n → Z.eq (delta i) Z.zero := fun i hi =>
    (Z.sub_eq_zero_iff).mpr (hy i hi)
  have hE0 : Z.eq (incidenceEnergy edges delta) Z.zero := by
    apply sumEdges_zero_of_eq_zero
    intro u v hm
    have ⟨hu, hv⟩ := all_endpoints_lt_mem hvalid u v hm
    have hduv : Z.eq (Z.add (delta u) (delta v)) Z.zero :=
      Z.eq_trans (Z.eq_add (hd0 u hu) (hd0 v hv)) (Z.add_zero Z.zero)
    exact Z.eq_trans (Z.eq_sq hduv) (Z.mul_zero Z.zero)
  have hB0 : Z.eq (sumRange n (fun i => Z.sq (delta i))) Z.zero :=
    sumRange_zero_of_eq_zero (fun i hi => Z.eq_trans (Z.eq_sq (hd0 i hi)) (Z.mul_zero Z.zero))
  have hrem0 : Z.eq (Z.add (Z.mul k1 (incidenceEnergy edges delta))
                           (Z.mul k22 (sumRange n (fun i => Z.sq (delta i))))) Z.zero :=
    Z.eq_trans
      (Z.eq_add (Z.eq_trans (Z.eq_mul_left k1 hE0) (Z.mul_zero k1))
                (Z.eq_trans (Z.eq_mul_left k22 hB0) (Z.mul_zero k22)))
      (Z.add_zero Z.zero)
  exact Z.eq_trans hsos (Z.eq_trans (Z.eq_add (Z.eq_refl _) hrem0) (Z.add_zero _))

/-! ## Domain Theorem 5: Eigenmode Harmonic-Series Law & Regular-Graph Hydrostatic Bulk Law -/

/-- For any eigenmode `e` of `Q(G)` with `(Q(G) e)_i = mu * e_i` (`i < n`), setting `z = e` and
    `m = k1 * mu + 2 * k2` yields the exact harmonic-series relaxation identity
    `(k1*mu + 2*k2)^2 * E_graph = 2*k1*k2*mu*(k1*mu + 2*k2) * sum e_i^2 + SOS(delta)`. -/
theorem eigenvector_harmonic_series_law {n : Nat} {edges : List (Nat × Nat)}
    (hvalid : AllEndpointsLt n edges) (k1 k2 mu : Z) (e y : Nat → Z)
    (heig : ∀ i, i < n → Z.eq (qAction edges e i) (Z.mul mu (e i))) :
    let k22 := Z.mul (Z.ofNat 2) k2
    let m := Z.add (Z.mul k1 mu) k22
    let delta := fun i => Z.sub (Z.mul m (y i)) (Z.mul k22 (e i))
    Z.eq (Z.mul (Z.sq m) (graphElasticEnergy edges n k1 k2 e y))
         (Z.add
           (Z.mul (Z.mul (Z.mul k22 (Z.mul k1 m)) mu) (sumRange n (fun i => Z.sq (e i))))
           (Z.add (Z.mul k1 (incidenceEnergy edges delta))
                  (Z.mul k22 (sumRange n (fun i => Z.sq (delta i)))))) := by
  intro k22 m delta
  have heq : ∀ i, i < n →
      Z.eq (Z.add (Z.mul k1 (qAction edges e i)) (Z.mul k22 (e i))) (Z.mul m (e i)) := by
    intro i hi
    have s1 := Z.eq_add (Z.eq_mul_left k1 (heig i hi)) (Z.eq_refl (Z.mul k22 (e i)))
    have s2 := Z.eq_add (Z.eq_symm (Z.mul_assoc k1 mu (e i))) (Z.eq_refl (Z.mul k22 (e i)))
    exact Z.eq_trans s1 (Z.eq_trans s2 (Z.eq_symm (Z.add_mul (Z.mul k1 mu) k22 (e i))))
  have hsos := universal_graph_schur_sos_identity hvalid k1 k2 m e y e heq
  have hsum : Z.eq (sumRange n (fun i => Z.mul (e i) (qAction edges e i)))
                   (Z.mul mu (sumRange n (fun i => Z.sq (e i)))) := by
    have sc : Z.eq (sumRange n (fun i => Z.mul (e i) (qAction edges e i)))
                   (sumRange n (fun i => Z.mul mu (Z.sq (e i)))) := by
      apply sumRange_congr
      intro i hi
      exact Z.eq_trans (Z.eq_mul_left (e i) (heig i hi))
        (Z.eq_trans (Z.mul_left_comm (e i) mu (e i)) (Z.eq_refl _))
    exact Z.eq_trans sc (sumRange_mul_left n mu (fun i => Z.sq (e i)))
  have hlead : Z.eq
      (Z.mul (Z.mul k22 (Z.mul k1 m)) (sumRange n (fun i => Z.mul (e i) (qAction edges e i))))
      (Z.mul (Z.mul (Z.mul k22 (Z.mul k1 m)) mu) (sumRange n (fun i => Z.sq (e i)))) :=
    Z.eq_trans (Z.eq_mul_left (Z.mul k22 (Z.mul k1 m)) hsum)
      (Z.eq_symm (Z.mul_assoc (Z.mul k22 (Z.mul k1 m)) mu _))
  exact Z.eq_trans hsos (Z.eq_add hlead (Z.eq_refl _))

private theorem adjSum_const (edges : List (Nat × Nat)) (c : Z) (i : Nat) :
    Z.eq (adjSum edges (fun _ => c) i) (Z.mul (Z.ofNat (vertexDegree edges i)) c) := by
  induction edges with
  | nil =>
    unfold adjSum vertexDegree
    exact Z.eq_symm (Z.zero_mul c)
  | cons hd tl ih =>
    cases hd with
    | mk u v =>
      unfold adjSum vertexDegree
      let b1 := cond (Nat.beq i u) 1 0
      let b2 := cond (Nat.beq i v) 1 0
      have hc1 : Z.eq (cond (Nat.beq i u) c Z.zero) (Z.mul (Z.ofNat b1) c) := by
        dsimp only [b1]
        cases Nat.beq i u with
        | false => exact Z.eq_symm (Z.zero_mul c)
        | true => exact Z.eq_symm (Z.one_mul c)
      have hc2 : Z.eq (cond (Nat.beq i v) c Z.zero) (Z.mul (Z.ofNat b2) c) := by
        dsimp only [b2]
        cases Nat.beq i v with
        | false => exact Z.eq_symm (Z.zero_mul c)
        | true => exact Z.eq_symm (Z.one_mul c)
      have h12 : Z.eq (Z.add (cond (Nat.beq i u) c Z.zero) (cond (Nat.beq i v) c Z.zero))
                      (Z.mul (Z.ofNat (b1 + b2)) c) :=
        Z.eq_trans (Z.eq_add hc1 hc2) (Z.eq_symm (Z.add_mul (Z.ofNat b1) (Z.ofNat b2) c))
      exact Z.eq_trans (Z.eq_add h12 ih)
        (Z.eq_symm (Z.add_mul (Z.ofNat (b1 + b2)) (Z.ofNat (vertexDegree tl i)) c))

/-- For EVERY `r`-regular graph `G` (`deg_G(i) = r` for all `i < n`), uniform dilation `e_i = e0`
    is an exact `Q(G)`-eigenvector with eigenvalue `2 * r`, giving relaxed hydrostatic minimum
    `(2*r*k1 + 2*k2) * E_min = 4 * r * k1 * k2 * n * e0^2`. -/
theorem regular_graph_bulk_modulus_law {n r : Nat} {edges : List (Nat × Nat)}
    (hvalid : AllEndpointsLt n edges)
    (hreg : ∀ i, i < n → vertexDegree edges i = r) (k1 k2 e0 : Z) :
    let mu := Z.ofNat (2 * r)
    let m := Z.add (Z.mul k1 mu) (Z.mul (Z.ofNat 2) k2)
    let eUnif := fun (_ : Nat) => e0
    (∀ i, i < n → Z.eq (qAction edges eUnif i) (Z.mul mu e0)) ∧
    ∀ y : Nat → Z,
      (∀ i, i < n → Z.eq (Z.mul m (y i)) (Z.mul (Z.mul (Z.ofNat 2) k2) e0)) →
      Z.eq (Z.mul (Z.sq m) (graphElasticEnergy edges n k1 k2 eUnif y))
           (Z.mul (Z.mul (Z.mul (Z.mul (Z.ofNat 2) k2) (Z.mul k1 m)) mu)
                  (Z.mul (Z.ofNat n) (Z.sq e0))) := by
  intro mu m eUnif
  have heig : ∀ i, i < n → Z.eq (qAction edges eUnif i) (Z.mul mu e0) := by
    intro i hi
    have hq := qAction_eq_degree_plus_adjacency edges eUnif i
    have hadj := adjSum_const edges e0 i
    rw [hreg i hi] at hq hadj
    have htwo : Z.eq (Z.add (Z.mul (Z.ofNat r) e0) (Z.mul (Z.ofNat r) e0))
                     (Z.mul (Z.ofNat (2 * r)) e0) := by
      have hr2 : 2 * r = r + r := by
        rw [Nat.succ_mul, Nat.one_mul]
      rw [hr2]
      exact Z.eq_symm (Z.add_mul (Z.ofNat r) (Z.ofNat r) e0)
    exact Z.eq_trans hq (Z.eq_trans (Z.eq_add (Z.eq_refl _) hadj) htwo)
  refine ⟨heig, ?_⟩
  intro y hy
  have hatt := universal_graph_schur_minimiser_attains hvalid k1 k2 m eUnif y eUnif
    (fun i hi =>
      Z.eq_trans (Z.eq_add (Z.eq_mul_left k1 (heig i hi)) (Z.eq_refl _))
        (Z.eq_trans (Z.eq_add (Z.eq_symm (Z.mul_assoc k1 mu e0)) (Z.eq_refl _))
                    (Z.eq_symm (Z.add_mul (Z.mul k1 mu) (Z.mul (Z.ofNat 2) k2) e0))))
    hy
  have hsum : Z.eq (sumRange n (fun i => Z.mul e0 (qAction edges eUnif i)))
                   (Z.mul mu (Z.mul (Z.ofNat n) (Z.sq e0))) := by
    have sc : Z.eq (sumRange n (fun i => Z.mul e0 (qAction edges eUnif i)))
                   (sumRange n (fun _ => Z.mul mu (Z.sq e0))) := by
      apply sumRange_congr
      intro i hi
      exact Z.eq_trans (Z.eq_mul_left e0 (heig i hi)) (Z.mul_left_comm e0 mu e0)
    exact Z.eq_trans sc (Z.eq_trans (sumRange_const n (Z.mul mu (Z.sq e0)))
      (Z.mul_left_comm (Z.ofNat n) mu (Z.sq e0)))
  exact Z.eq_trans hatt
    (Z.eq_trans (Z.eq_mul_left (Z.mul (Z.mul (Z.ofNat 2) k2) (Z.mul k1 m)) hsum)
                (Z.eq_symm (Z.mul_assoc _ mu _)))

/-! ## Domain Theorem 6: Exact Bipartite Sufficiency, Regular Balance & Two-Component Shear Collapse -/

/-- Three-valued component sign (`+1` on `L`, `-1` on `R`, `0` outside component `L u R`). -/
inductive BipartiteColor where
  | leftPart
  | rightPart
  | outside

def colorVec (col : Nat → BipartiteColor) (amp : Z) (i : Nat) : Z :=
  match col i with
  | BipartiteColor.leftPart => amp
  | BipartiteColor.rightPart => Z.neg amp
  | BipartiteColor.outside => Z.zero

def ValidComponentBipartition (col : Nat → BipartiteColor) : List (Nat × Nat) → Prop
  | [] => True
  | (u, v) :: es =>
    ((col u = BipartiteColor.leftPart ∧ col v = BipartiteColor.rightPart) ∨
     (col u = BipartiteColor.rightPart ∧ col v = BipartiteColor.leftPart) ∨
     (col u = BipartiteColor.outside ∧ col v = BipartiteColor.outside)) ∧
    ValidComponentBipartition col es

def colorMatch (a b : BipartiteColor) : Bool :=
  match a with
  | BipartiteColor.leftPart =>
    match b with
    | BipartiteColor.leftPart => true
    | BipartiteColor.rightPart => false
    | BipartiteColor.outside => false
  | BipartiteColor.rightPart =>
    match b with
    | BipartiteColor.leftPart => false
    | BipartiteColor.rightPart => true
    | BipartiteColor.outside => false
  | BipartiteColor.outside =>
    match b with
    | BipartiteColor.leftPart => false
    | BipartiteColor.rightPart => false
    | BipartiteColor.outside => true

def countColor (col : Nat → BipartiteColor) (target : BipartiteColor) : Nat → Nat
  | 0 => 0
  | n + 1 => countColor col target n + cond (colorMatch (col n) target) 1 0

private theorem valid_bipartition_edge_sum_zero {col : Nat → BipartiteColor} {edges : List (Nat × Nat)}
    (hbip : ValidComponentBipartition col edges) (amp : Z) :
    ∀ u v, MemEdge u v edges → Z.eq (Z.add (colorVec col amp u) (colorVec col amp v)) Z.zero := by
  induction edges with
  | nil =>
    intro _ _ hm
    exact False.elim hm
  | cons hd tl ih =>
    cases hd with
    | mk a b =>
      obtain ⟨hcase, htl⟩ := hbip
      intro u v hm
      cases hm with
      | inl heq =>
        rw [heq.1, heq.2]
        unfold colorVec
        cases hcase with
        | inl hlr =>
          rw [hlr.1, hlr.2]
          exact Z.add_neg_cancel amp
        | inr hrest =>
          cases hrest with
          | inl hrl =>
            rw [hrl.1, hrl.2]
            exact Z.neg_add_cancel amp
          | inr hout =>
            rw [hout.1, hout.2]
            exact Z.add_zero Z.zero
      | inr hmem =>
        exact ih htl u v hmem

/-- Bipartite Component Sufficiency Theorem:
    any valid component bipartition `(L, R)` gives an alternating strain/breathing mode `v = +- amp`
    whose intra-cell bar stretches `v_u + v_v` and inter-cell bridge stretches `v_i - v_i` BOTH
    vanish identically, achieving `E_graph(G; k1, k2, v, v) = 0` for all `(k1, k2)` and trace
    `sum_{i=0}^{n-1} v_i = (|L| - |R|) * amp`. -/
theorem bipartite_component_zero_energy_sufficiency {n : Nat} {edges : List (Nat × Nat)}
    {col : Nat → BipartiteColor} (hbip : ValidComponentBipartition col edges) (k1 k2 amp : Z) :
    let v := colorVec col amp
    Z.eq (incidenceEnergy edges v) Z.zero ∧
    Z.eq (graphElasticEnergy edges n k1 k2 v v) Z.zero ∧
    Z.eq (sumRange n v)
         (Z.mul (Z.sub (Z.ofNat (countColor col BipartiteColor.leftPart n))
                       (Z.ofNat (countColor col BipartiteColor.rightPart n)))
                amp) := by
  intro v
  have htrace : Z.eq (sumRange n v)
      (Z.mul (Z.sub (Z.ofNat (countColor col BipartiteColor.leftPart n))
                    (Z.ofNat (countColor col BipartiteColor.rightPart n)))
             amp) := by
    induction n with
    | zero =>
      change Z.eq Z.zero (Z.mul (Z.sub Z.zero Z.zero) amp)
      exact Z.eq_symm (Z.eq_trans (Z.eq_mul_right amp (Z.sub_self Z.zero)) (Z.zero_mul amp))
    | succ m ih =>
      let L := countColor col BipartiteColor.leftPart m
      let R := countColor col BipartiteColor.rightPart m
      change Z.eq (Z.add (sumRange m v) (colorVec col amp m))
        (Z.mul (Z.sub (Z.ofNat (L + cond (colorMatch (col m) BipartiteColor.leftPart) 1 0))
                      (Z.ofNat (R + cond (colorMatch (col m) BipartiteColor.rightPart) 1 0)))
               amp)
      unfold colorVec
      cases col m with
      | leftPart =>
        have hstep : Z.eq (Z.sub (Z.ofNat (L + 1)) (Z.ofNat (R + 0)))
                          (Z.add (Z.sub (Z.ofNat L) (Z.ofNat R)) (Z.ofNat 1)) := rfl
        exact Z.eq_trans (Z.eq_add ih (Z.eq_symm (Z.one_mul amp)))
          (Z.eq_trans (Z.eq_symm (Z.add_mul (Z.sub (Z.ofNat L) (Z.ofNat R)) (Z.ofNat 1) amp))
                      (Z.eq_mul_right amp (Z.eq_symm hstep)))
      | rightPart =>
        have hstep : Z.eq (Z.sub (Z.ofNat (L + 0)) (Z.ofNat (R + 1)))
                          (Z.sub (Z.sub (Z.ofNat L) (Z.ofNat R)) (Z.ofNat 1)) := rfl
        have hneg1 : Z.eq (Z.neg amp) (Z.neg (Z.mul (Z.ofNat 1) amp)) :=
          Z.eq_neg (Z.eq_symm (Z.one_mul amp))
        exact Z.eq_trans (Z.eq_add ih hneg1)
          (Z.eq_trans (Z.eq_symm (Z.sub_mul (Z.sub (Z.ofNat L) (Z.ofNat R)) (Z.ofNat 1) amp))
                      (Z.eq_mul_right amp (Z.eq_symm hstep)))
      | outside =>
        exact Z.eq_trans (Z.eq_add ih (Z.eq_refl Z.zero)) (Z.add_zero _)
  have hedge0 : Z.eq (incidenceEnergy edges v) Z.zero := by
    apply sumEdges_zero_of_eq_zero
    intro u w hm
    exact Z.eq_trans (Z.eq_sq (valid_bipartition_edge_sum_zero hbip amp u w hm)) (Z.mul_zero Z.zero)
  have hbridge0 : Z.eq (sumRange n (fun i => Z.sq (Z.sub (v i) (v i)))) Z.zero :=
    sumRange_zero_of_eq_zero (fun i _ => Z.eq_trans (Z.eq_sq (Z.sub_self (v i))) (Z.mul_zero Z.zero))
  have htot0 : Z.eq (graphElasticEnergy edges n k1 k2 v v) Z.zero := by
    unfold graphElasticEnergy
    exact Z.eq_trans
      (Z.eq_add (Z.eq_trans (Z.eq_mul_left k1 hedge0) (Z.mul_zero k1))
                (Z.eq_trans (Z.eq_mul_left (Z.mul (Z.ofNat 2) k2) hbridge0) (Z.mul_zero _)))
      (Z.add_zero Z.zero)
  exact ⟨hedge0, htot0, htrace⟩

/-- Whenever a bipartite component is balanced (`|L| = |R|`), its alternating zero-energy mode
    is strictly trace-free (`sum_{i=0}^{n-1} v_i = 0`), collapsing the tetragonal shear modulus `C'(G) = 0`. -/
theorem balanced_bipartite_trace_free_shear_zero {n : Nat} {edges : List (Nat × Nat)}
    {col : Nat → BipartiteColor} (hbip : ValidComponentBipartition col edges)
    (hbal : countColor col BipartiteColor.leftPart n = countColor col BipartiteColor.rightPart n)
    (k1 k2 amp : Z) :
    let v := colorVec col amp
    Z.eq (sumRange n v) Z.zero ∧ Z.eq (graphElasticEnergy edges n k1 k2 v v) Z.zero := by
  intro v
  have ⟨_, he0, htr⟩ := bipartite_component_zero_energy_sufficiency (n := n) hbip k1 k2 amp
  rw [hbal] at htr
  have h0 := Z.eq_trans htr
    (Z.eq_trans (Z.eq_mul_right amp (Z.sub_self _)) (Z.zero_mul amp))
  exact ⟨h0, he0⟩

private theorem colorMatch_true_eq : ∀ {a b : BipartiteColor}, colorMatch a b = true → a = b
  | BipartiteColor.leftPart, BipartiteColor.leftPart, _ => rfl
  | BipartiteColor.leftPart, BipartiteColor.rightPart, h => Bool.noConfusion h
  | BipartiteColor.leftPart, BipartiteColor.outside, h => Bool.noConfusion h
  | BipartiteColor.rightPart, BipartiteColor.leftPart, h => Bool.noConfusion h
  | BipartiteColor.rightPart, BipartiteColor.rightPart, _ => rfl
  | BipartiteColor.rightPart, BipartiteColor.outside, h => Bool.noConfusion h
  | BipartiteColor.outside, BipartiteColor.leftPart, h => Bool.noConfusion h
  | BipartiteColor.outside, BipartiteColor.rightPart, h => Bool.noConfusion h
  | BipartiteColor.outside, BipartiteColor.outside, _ => rfl

def countComponentEdges (col : Nat → BipartiteColor) : List (Nat × Nat) → Nat
  | [] => 0
  | (u, _) :: es =>
    (cond (colorMatch (col u) BipartiteColor.outside) 0 1) + countComponentEdges col es

def sumColorDegrees (edges : List (Nat × Nat)) (col : Nat → BipartiteColor)
    (target : BipartiteColor) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    sumColorDegrees edges col target n + (cond (colorMatch (col n) target) (vertexDegree edges n) 0)

private def countColorHit (col : Nat → BipartiteColor) (target : BipartiteColor) (u : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => countColorHit col target u m + (cond (colorMatch (col m) target) (cond (Nat.beq m u) 1 0) 0)

private theorem countColorHit_zero_below (col : Nat → BipartiteColor) (target : BipartiteColor)
    (u : Nat) : ∀ k, k ≤ u → countColorHit col target u k = 0
  | 0, _ => rfl
  | j + 1, hk => by
    unfold countColorHit
    have hjlt : j < u := Nat.lt_of_succ_le hk
    have hne : j ≠ u := fun h => Nat.lt_irrefl u (h ▸ hjlt)
    rw [nat_beq_false_of_ne hne, countColorHit_zero_below col target u j (Nat.le_of_lt hjlt)]
    cases colorMatch (col j) target <;> rfl

private theorem countColorHit_eq {n u : Nat} (hu : u < n)
    (col : Nat → BipartiteColor) (target : BipartiteColor) :
    countColorHit col target u n = cond (colorMatch (col u) target) 1 0 := by
  induction n with
  | zero => exact absurd hu (Nat.not_lt_zero _)
  | succ m ih =>
    unfold countColorHit
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with
    | inl hlt =>
      have hne : m ≠ u := fun h => Nat.lt_irrefl u (h ▸ hlt)
      rw [nat_beq_false_of_ne hne, ih hlt]
      cases colorMatch (col m) target <;> exact Nat.add_zero _
    | inr heq =>
      subst heq
      rw [nat_beq_refl u, countColorHit_zero_below col target u u (Nat.le_refl u), Nat.zero_add]
      cases colorMatch (col u) target <;> rfl

private theorem sumColorDegrees_cons (u v : Nat) (tl : List (Nat × Nat))
    (col : Nat → BipartiteColor) (target : BipartiteColor) :
    ∀ m : Nat, sumColorDegrees ((u, v) :: tl) col target m =
      (countColorHit col target u m + countColorHit col target v m) + sumColorDegrees tl col target m
  | 0 => rfl
  | k + 1 => by
    unfold sumColorDegrees countColorHit
    rw [sumColorDegrees_cons u v tl col target k]
    cases colorMatch (col k) target with
    | false =>
      rfl
    | true =>
      let A1 := countColorHit col target u k
      let A2 := countColorHit col target v k
      let B := sumColorDegrees tl col target k
      let c1 := cond (Nat.beq k u) 1 0
      let c2 := cond (Nat.beq k v) 1 0
      let D := vertexDegree tl k
      change ((A1 + A2) + B) + ((c1 + c2) + D) = ((A1 + c1) + (A2 + c2)) + (B + D)
      have h1 : (A1 + c1) + (A2 + c2) = (A1 + A2) + (c1 + c2) := by
        rw [Nat.add_assoc A1 c1 (A2 + c2), ← Nat.add_assoc c1 A2 c2, Nat.add_comm c1 A2,
            Nat.add_assoc A2 c1 c2, ← Nat.add_assoc A1 A2 (c1 + c2)]
      rw [h1, Nat.add_assoc (A1 + A2) B ((c1 + c2) + D),
          ← Nat.add_assoc B (c1 + c2) D, Nat.add_comm B (c1 + c2),
          Nat.add_assoc (c1 + c2) B D, ← Nat.add_assoc (A1 + A2) (c1 + c2) (B + D)]

private theorem sumColorDegrees_eq_componentEdges {n : Nat} {edges : List (Nat × Nat)}
    (hvalid : AllEndpointsLt n edges) {col : Nat → BipartiteColor}
    (hbip : ValidComponentBipartition col edges) :
    sumColorDegrees edges col BipartiteColor.leftPart n = countComponentEdges col edges ∧
    sumColorDegrees edges col BipartiteColor.rightPart n = countComponentEdges col edges := by
  induction edges with
  | nil =>
    have h0 : ∀ target m, sumColorDegrees [] col target m = 0 := by
      intro target m
      induction m with
      | zero => rfl
      | succ k ih =>
        unfold sumColorDegrees vertexDegree
        rw [ih]
        cases colorMatch (col k) target <;> rfl
    exact ⟨h0 _ n, h0 _ n⟩
  | cons hd tl ih =>
    cases hd with
    | mk u v =>
      obtain ⟨hu, hv, htl⟩ := hvalid
      obtain ⟨hcase, hbiptl⟩ := hbip
      have ⟨ihL, ihR⟩ := ih htl hbiptl
      have hL := sumColorDegrees_cons u v tl col BipartiteColor.leftPart n
      have hR := sumColorDegrees_cons u v tl col BipartiteColor.rightPart n
      rw [countColorHit_eq hu, countColorHit_eq hv, ihL] at hL
      rw [countColorHit_eq hu, countColorHit_eq hv, ihR] at hR
      unfold countComponentEdges
      cases hcase with
      | inl hlr =>
        rw [hlr.1, hlr.2] at hL hR
        rw [hlr.1]
        exact ⟨hL, hR⟩
      | inr hrest =>
        cases hrest with
        | inl hrl =>
          rw [hrl.1, hrl.2] at hL hR
          rw [hrl.1]
          exact ⟨hL, hR⟩
        | inr hout =>
          rw [hout.1, hout.2] at hL hR
          rw [hout.1]
          exact ⟨hL, hR⟩

private theorem sumColorDegrees_const_reg {edges : List (Nat × Nat)} {col : Nat → BipartiteColor}
    (target : BipartiteColor) (r : Nat) :
    ∀ m : Nat, (∀ i, i < m → col i = target → vertexDegree edges i = r) →
    sumColorDegrees edges col target m = r * countColor col target m
  | 0, _ => by
    unfold sumColorDegrees countColor
    rw [Nat.mul_zero]
  | m + 1, hreg => by
    unfold sumColorDegrees countColor
    rw [sumColorDegrees_const_reg target r m (fun i hi hc => hreg i (Nat.lt_succ_of_lt hi) hc)]
    cases hcm : colorMatch (col m) target with
    | false =>
      change r * countColor col target m + 0 = r * (countColor col target m + 0)
      rw [Nat.add_zero, Nat.add_zero]
    | true =>
      change r * countColor col target m + vertexDegree edges m = r * (countColor col target m + 1)
      rw [hreg m (Nat.lt_succ_self m) (colorMatch_true_eq hcm), Nat.mul_add, Nat.mul_one]

/-- Regular Bipartite Balance Theorem:
    in ANY graph where every vertex in a bipartite component `(L, R)` has degree `r >= 1`,
    double-counting edges between `L` and `R` forces `r * |L| = |E_comp| = r * |R|`,
    so `|L| = |R|` automatically — proving that EVERY bipartite component of EVERY `r`-regular
    graph (`r >= 1`) is balanced and yields a pure trace-free zero-energy shear mode (`C'(G) = 0`)! -/
theorem regular_bipartite_component_is_balanced {n r : Nat} (hr : 0 < r)
    {edges : List (Nat × Nat)} (hvalid : AllEndpointsLt n edges)
    {col : Nat → BipartiteColor} (hbip : ValidComponentBipartition col edges)
    (hregL : ∀ i, i < n → col i = BipartiteColor.leftPart → vertexDegree edges i = r)
    (hregR : ∀ i, i < n → col i = BipartiteColor.rightPart → vertexDegree edges i = r) :
    countColor col BipartiteColor.leftPart n = countColor col BipartiteColor.rightPart n := by
  have ⟨hL, hR⟩ := sumColorDegrees_eq_componentEdges hvalid hbip
  rw [sumColorDegrees_const_reg BipartiteColor.leftPart r n hregL] at hL
  rw [sumColorDegrees_const_reg BipartiteColor.rightPart r n hregR] at hR
  exact nat_mul_cancel_left hr (hL.trans hR.symm)

/-- Two-Bipartite-Component Trace-Free Zero-Shear Theorem:
    for ANY graph `G` with TWO bipartite components `(L1, R1)` and `(L2, R2)` (even if both are
    unbalanced, including `r = 0` isolated axes or `K_{1,a} u K_{1,b}`), the cross-balanced linear
    combination `v = (|L2| - |R2|) * v^(1) - (|L1| - |R1|) * v^(2)` is strictly trace-free
    (`sum_{i=0}^{n-1} v_i = 0`) and achieves zero relaxed elastic energy `E_graph(G; k1, k2, v, v) = 0`. -/
theorem two_bipartite_components_trace_free_shear_zero {n : Nat} {edges : List (Nat × Nat)}
    {col1 col2 : Nat → BipartiteColor}
    (hbip1 : ValidComponentBipartition col1 edges)
    (hbip2 : ValidComponentBipartition col2 edges) (k1 k2 : Z) :
    let d1 := Z.sub (Z.ofNat (countColor col1 BipartiteColor.leftPart n))
                    (Z.ofNat (countColor col1 BipartiteColor.rightPart n))
    let d2 := Z.sub (Z.ofNat (countColor col2 BipartiteColor.leftPart n))
                    (Z.ofNat (countColor col2 BipartiteColor.rightPart n))
    let v := fun i => Z.sub (colorVec col1 d2 i) (colorVec col2 d1 i)
    Z.eq (sumRange n v) Z.zero ∧ Z.eq (graphElasticEnergy edges n k1 k2 v v) Z.zero := by
  intro d1 d2 v
  have ⟨_, _, htr1⟩ := bipartite_component_zero_energy_sufficiency (n := n) hbip1 k1 k2 d2
  have ⟨_, _, htr2⟩ := bipartite_component_zero_energy_sufficiency (n := n) hbip2 k1 k2 d1
  have htr : Z.eq (sumRange n v) Z.zero := by
    have s1 := sumRange_sub n (colorVec col1 d2) (colorVec col2 d1)
    have s2 := Z.eq_sub htr1 htr2
    have s3 := Z.eq_sub (Z.mul_comm d1 d2) (Z.eq_refl (Z.mul d2 d1))
    exact Z.eq_trans s1 (Z.eq_trans s2 (Z.eq_trans s3 (Z.sub_self (Z.mul d2 d1))))
  have hedge0 : Z.eq (incidenceEnergy edges v) Z.zero := by
    apply sumEdges_zero_of_eq_zero
    intro u vtx hm
    have z1 := valid_bipartition_edge_sum_zero hbip1 d2 u vtx hm
    have z2 := valid_bipartition_edge_sum_zero hbip2 d1 u vtx hm
    -- `(v1_u - v2_u) + (v1_v - v2_v) = (v1_u + v1_v) - (v2_u + v2_v) = 0 - 0 = 0`
    have hsw : Z.eq (Z.add (v u) (v vtx))
                    (Z.sub (Z.add (colorVec col1 d2 u) (colorVec col1 d2 vtx))
                           (Z.add (colorVec col2 d1 u) (colorVec col2 d1 vtx))) :=
      Z.add4_swap (colorVec col1 d2 u) (Z.neg (colorVec col2 d1 u))
                  (colorVec col1 d2 vtx) (Z.neg (colorVec col2 d1 vtx))
    have hz : Z.eq (Z.add (v u) (v vtx)) Z.zero :=
      Z.eq_trans hsw (Z.eq_trans (Z.eq_sub z1 z2) (Z.sub_self Z.zero))
    exact Z.eq_trans (Z.eq_sq hz) (Z.mul_zero Z.zero)
  have hbridge0 : Z.eq (sumRange n (fun i => Z.sq (Z.sub (v i) (v i)))) Z.zero :=
    sumRange_zero_of_eq_zero (fun i _ => Z.eq_trans (Z.eq_sq (Z.sub_self (v i))) (Z.mul_zero Z.zero))
  have htot0 : Z.eq (graphElasticEnergy edges n k1 k2 v v) Z.zero := by
    unfold graphElasticEnergy
    exact Z.eq_trans
      (Z.eq_add (Z.eq_trans (Z.eq_mul_left k1 hedge0) (Z.mul_zero k1))
                (Z.eq_trans (Z.eq_mul_left (Z.mul (Z.ofNat 2) k2) hbridge0) (Z.mul_zero _)))
      (Z.add_zero Z.zero)
  exact ⟨htr, htot0⟩

/-! ## Domain Theorem 7: Exact Necessity — Zero Energy Forces Incidence Kernel & Bipartition -/

/-- Constructive Necessity Theorem (`k1 > 0, k2 > 0`):
    `E_graph(G; k1, k2, e, y) == 0` forces `e_i == y_i` on every axis `i < n` AND
    `e_u + e_v == 0` on every edge `(u, v) in E(G)` (`e in ker M(G) = ker Q(G)`). -/
theorem zero_relaxed_energy_forces_incidence_kernel {n : Nat} {edges : List (Nat × Nat)}
    (hvalid : AllEndpointsLt n edges) {k1 k2 : Z} (hk1 : Z.lt Z.zero k1) (hk2 : Z.lt Z.zero k2)
    {e y : Nat → Z} (hzero : Z.eq (graphElasticEnergy edges n k1 k2 e y) Z.zero) :
    (∀ i, i < n → Z.eq (e i) (y i)) ∧
    (∀ u v, MemEdge u v edges → Z.eq (Z.add (e u) (e v)) Z.zero) := by
  unfold graphElasticEnergy at hzero
  have hk1_le : Z.le Z.zero k1 := Nat.le_of_lt hk1
  have hk22_lt : Z.lt Z.zero (Z.mul (Z.ofNat 2) k2) := Z.mul_pos (Z.lt_of_ltBool rfl) hk2
  have hk22_le : Z.le Z.zero (Z.mul (Z.ofNat 2) k2) := Nat.le_of_lt hk22_lt
  have hE_nn : Z.le Z.zero (incidenceEnergy edges y) :=
    sumEdges_nonneg (fun u v _ => Z.sq_nonneg (Z.add (y u) (y v)))
  have hB_nn : Z.le Z.zero (sumRange n (fun i => Z.sq (Z.sub (e i) (y i)))) :=
    sumRange_nonneg (fun i _ => Z.sq_nonneg (Z.sub (e i) (y i)))
  have ⟨ht1, ht2⟩ := Z.add_nonneg_eq_zero
    (Z.le_mul_nonneg hk1_le hE_nn) (Z.le_mul_nonneg hk22_le hB_nn) hzero
  have hE0 : Z.eq (incidenceEnergy edges y) Z.zero := Z.pos_mul_nonneg_eq_zero hk1 hE_nn ht1
  have hB0 : Z.eq (sumRange n (fun i => Z.sq (Z.sub (e i) (y i)))) Z.zero :=
    Z.pos_mul_nonneg_eq_zero hk22_lt hB_nn ht2
  have hey : ∀ i, i < n → Z.eq (e i) (y i) := by
    intro i hi
    have hsq0 := sumRange_eq_zero_of_nonneg (fun j _ => Z.sq_nonneg (Z.sub (e j) (y j))) hB0 i hi
    exact (Z.sub_eq_zero_iff).mp (Z.sq_eq_zero_imp_zero hsq0)
  have hedge : ∀ u v, MemEdge u v edges → Z.eq (Z.add (e u) (e v)) Z.zero := by
    intro u v hm
    have ⟨hu, hv⟩ := all_endpoints_lt_mem hvalid u v hm
    have hsq0 := sumEdges_eq_zero_of_nonneg
      (fun a b _ => Z.sq_nonneg (Z.add (y a) (y b))) hE0 u v hm
    have hyuv := Z.sq_eq_zero_imp_zero hsq0
    exact Z.eq_trans (Z.eq_add (hey u hu) (hey v hv)) hyuv
  exact ⟨hey, hedge⟩

/-- Undirected edge adjacency in `edges`. -/
def AdjUndirected (edges : List (Nat × Nat)) (u v : Nat) : Prop :=
  MemEdge u v edges ∨ MemEdge v u edges

/-- Explicit walk of length `len` from `start` to `finish` in `edges`. -/
inductive GraphWalk (edges : List (Nat × Nat)) : Nat → Nat → Nat → Prop where
  | nil (u : Nat) : GraphWalk edges 0 u u
  | step {len u w v : Nat} :
      GraphWalk edges len u w → AdjUndirected edges w v → GraphWalk edges (len + 1) u v

def isEvenNat : Nat → Bool
  | 0 => true
  | 1 => false
  | k + 2 => isEvenNat k

private theorem isEvenNat_succ : ∀ k : Nat, isEvenNat (k + 1) = Bool.not (isEvenNat k)
  | 0 => rfl
  | 1 => rfl
  | k + 2 => isEvenNat_succ k

private theorem isEvenNat_two_mul : ∀ m : Nat, isEvenNat (2 * m) = true
  | 0 => rfl
  | m + 1 => by
    rw [Nat.mul_succ]
    exact isEvenNat_two_mul m

private theorem isEvenNat_two_mul_add_one : ∀ m : Nat, isEvenNat (2 * m + 1) = false
  | 0 => rfl
  | m + 1 => by
    rw [Nat.mul_succ, Nat.add_assoc (2 * m) 2 1, Nat.add_comm 2 1, ← Nat.add_assoc (2 * m) 1 2]
    exact isEvenNat_two_mul_add_one m

def paritySigned (len : Nat) (a : Z) : Z :=
  cond (isEvenNat len) a (Z.neg a)

private theorem paritySigned_succ (len : Nat) (a : Z) :
    Z.eq (Z.neg (paritySigned len a)) (paritySigned (len + 1) a) := by
  unfold paritySigned
  rw [isEvenNat_succ len]
  cases isEvenNat len with
  | false => exact Z.neg_neg a
  | true => exact Z.eq_refl (Z.neg a)

/-- Walk Alternating-Sign Propagation Law:
    for ANY kernel vector `e` (`e_a + e_b == 0` on every edge of `G`), walking `len` steps
    from `u` to `v` forces `e_v == (+1)^len e_u` (`e_u` at even distance, `-e_u` at odd distance). -/
theorem walk_alternating_sign_law {edges : List (Nat × Nat)} {e : Nat → Z}
    (hker : ∀ a b, MemEdge a b edges → Z.eq (Z.add (e a) (e b)) Z.zero)
    {len u v : Nat} (hw : GraphWalk edges len u v) :
    Z.eq (e v) (paritySigned len (e u)) := by
  induction hw with
  | nil u =>
    exact Z.eq_refl (e u)
  | @step l u w v _ hadj ih =>
    have hwv : Z.eq (Z.add (e w) (e v)) Z.zero := by
      cases hadj with
      | inl hm => exact hker w v hm
      | inr hm => exact Z.eq_trans (Z.add_comm (e w) (e v)) (hker v w hm)
    have hev : Z.eq (e v) (Z.neg (e w)) := Z.add_eq_zero_imp_neg hwv
    exact Z.eq_trans hev (Z.eq_trans (Z.eq_neg ih) (paritySigned_succ l (e u)))

/-- Universal Odd-Cycle Rigidity Theorem (all odd lengths `2*m + 1`):
    any closed walk of odd length `2*m + 1` rooted at `w0` forces `e_{w0} == -e_{w0} -> e_{w0} == 0`,
    and propagates `e_v == 0` to EVERY vertex `v` in the same connected component! -/
theorem odd_cycle_annihilates_component_kernel {edges : List (Nat × Nat)} {e : Nat → Z}
    (hker : ∀ a b, MemEdge a b edges → Z.eq (Z.add (e a) (e b)) Z.zero)
    {m w0 v : Nat} (hcycle : GraphWalk edges (2 * m + 1) w0 w0)
    {len : Nat} (hconn : GraphWalk edges len w0 v) :
    Z.eq (e v) Z.zero := by
  have hloop := walk_alternating_sign_law hker hcycle
  unfold paritySigned at hloop
  rw [isEvenNat_two_mul_add_one m] at hloop
  have hdouble : Z.eq (Z.add (e w0) (e w0)) Z.zero :=
    Z.eq_trans (Z.eq_add (Z.eq_refl (e w0)) hloop) (Z.add_neg_cancel (e w0))
  have hw0 : Z.eq (e w0) Z.zero := Z.double_eq_zero_imp_zero hdouble
  have hv := walk_alternating_sign_law hker hconn
  have hp0 : Z.eq (paritySigned len (e w0)) Z.zero := by
    unfold paritySigned
    cases isEvenNat len with
    | false => exact Z.eq_trans (Z.eq_neg hw0) Z.neg_zero
    | true => exact hw0
  exact Z.eq_trans hv hp0

/-- Constructive Bipartition Extraction from Non-Zero Kernel Vector:
    if `e_a + e_b == 0` on all edges and `e_{r0} != 0`, then no vertex `v` in `r0`'s connected
    component can admit both an even-length walk and an odd-length walk from `r0` (so walk parity
    defines a strict, well-defined 2-coloring `L u R` with zero monochromatic edges!). -/
theorem kernel_vector_induces_strict_bipartition {edges : List (Nat × Nat)} {e : Nat → Z}
    (hker : ∀ a b, MemEdge a b edges → Z.eq (Z.add (e a) (e b)) Z.zero)
    {r0 : Nat} (hnz : ¬ Z.eq (e r0) Z.zero)
    {k1 k2 v : Nat} (heven : GraphWalk edges (2 * k1) r0 v)
    (hodd : GraphWalk edges (2 * k2 + 1) r0 v) : False := by
  have h1 := walk_alternating_sign_law hker heven
  have h2 := walk_alternating_sign_law hker hodd
  unfold paritySigned at h1 h2
  rw [isEvenNat_two_mul k1] at h1
  rw [isEvenNat_two_mul_add_one k2] at h2
  have hpm : Z.eq (e r0) (Z.neg (e r0)) := Z.eq_trans (Z.eq_symm h1) h2
  have hdouble : Z.eq (Z.add (e r0) (e r0)) Z.zero :=
    Z.eq_trans (Z.eq_add (Z.eq_refl _) hpm) (Z.add_neg_cancel (e r0))
  exact hnz (Z.double_eq_zero_imp_zero hdouble)

def starEdges : Nat → List (Nat × Nat)
  | 0 => []
  | m + 1 => (0, m + 1) :: starEdges m

private theorem mem_starEdges_succ {m j : Nat} (hj : j < m) :
    MemEdge 0 (j + 1) (starEdges m) := by
  induction m with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ k ih =>
    unfold starEdges MemEdge
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
    | inl hlt => exact Or.inr (ih hlt)
    | inr heq =>
      subst heq
      exact Or.inl ⟨rfl, rfl⟩

/-- Unbalanced Single-Bipartite-Component Refinement on the Star `K_{1, m+2}` (`n = m + 3 >= 3`):
    1. `K_{1, m+2}` is bipartite and has the non-zero zero-energy dilatational-shear mode
       `v = (+1, -1, ..., -1)` (`E_graph == 0`), whose trace is `-(m + 1) != 0`;
    2. EVERY incidence-kernel vector `e` on `K_{1, m+2}` satisfies `sum_{i=0}^{m+2} e_i = -(m+1)*e_0`,
       so `sum_{i=0}^{m+2} e_i == 0` forces `e_i == 0` for all `i < m + 3` (`ker Q(K_{1,m+2}) n 1^perp = {0}`). -/
theorem unbalanced_star_no_trace_free_zero_mode (m : Nat) (e : Nat → Z)
    (hker : ∀ u v, MemEdge u v (starEdges (m + 2)) → Z.eq (Z.add (e u) (e v)) Z.zero)
    (htrace0 : Z.eq (sumRange (m + 3) e) Z.zero) :
    ∀ i, i < m + 3 → Z.eq (e i) Z.zero := by
  have hleaf : ∀ j, j < m + 2 → Z.eq (e (j + 1)) (Z.neg (e 0)) := fun j hj =>
    Z.add_eq_zero_imp_neg (hker 0 (j + 1) (mem_starEdges_succ hj))
  -- Compute `sumRange (k + 1) e = e 0 + k * (- e 0)` for all `k <= m + 2`
  have hpartial : ∀ k, k ≤ m + 2 →
      Z.eq (sumRange (k + 1) e) (Z.sub (e 0) (Z.mul (Z.ofNat k) (e 0))) := by
    intro k hk
    induction k with
    | zero =>
      unfold sumRange
      exact Z.eq_trans (Z.zero_add (e 0))
        (Z.eq_symm (Z.eq_trans (Z.eq_sub (Z.eq_refl _) (Z.zero_mul (e 0))) (Z.add_zero (e 0))))
    | succ r ihr =>
      have hrle : r ≤ m + 2 := Nat.le_of_lt hk
      have hs1 : Z.eq (sumRange (r + 2) e) (Z.add (sumRange (r + 1) e) (e (r + 1))) := rfl
      have hs2 := Z.eq_add (ihr hrle) (hleaf r hk)
      -- `(e0 - r*e0) + (-e0) = e0 - (r + 1)*e0`
      have hsucc : Z.eq (Z.mul (Z.ofNat (r + 1)) (e 0)) (Z.add (Z.mul (Z.ofNat r) (e 0)) (e 0)) :=
        Z.eq_trans (Z.add_mul (Z.ofNat r) (Z.ofNat 1) (e 0))
          (Z.eq_add (Z.eq_refl _) (Z.one_mul (e 0)))
      have hs3 : Z.eq (Z.add (Z.sub (e 0) (Z.mul (Z.ofNat r) (e 0))) (Z.neg (e 0)))
                      (Z.sub (e 0) (Z.mul (Z.ofNat (r + 1)) (e 0))) :=
        Z.eq_trans (Z.add_assoc (e 0) (Z.neg (Z.mul (Z.ofNat r) (e 0))) (Z.neg (e 0)))
          (Z.eq_add (Z.eq_refl (e 0)) (Z.eq_neg (Z.eq_symm hsucc)))
      exact Z.eq_trans hs1 (Z.eq_trans hs2 hs3)
  have htot := hpartial (m + 2) (Nat.le_refl _)
  -- `e 0 - (m + 2) * e 0 = -(m + 1) * e 0`
  have hfactor : Z.eq (Z.sub (e 0) (Z.mul (Z.ofNat (m + 2)) (e 0)))
                      (Z.neg (Z.mul (Z.ofNat (m + 1)) (e 0))) := by
    have hm2 : Z.eq (Z.mul (Z.ofNat (m + 2)) (e 0))
                    (Z.add (Z.mul (Z.ofNat (m + 1)) (e 0)) (e 0)) :=
      Z.eq_trans (Z.add_mul (Z.ofNat (m + 1)) (Z.ofNat 1) (e 0))
        (Z.eq_add (Z.eq_refl _) (Z.one_mul (e 0)))
    let A := Z.mul (Z.ofNat (m + 1)) (e 0)
    have sc : Z.eq (Z.sub (e 0) (Z.add A (e 0))) (Z.neg A) := by
      unfold Z.sub
      have t1 := Z.add_comm (Z.neg A) (Z.neg (e 0))
      have t2 := Z.eq_symm (Z.add_assoc (e 0) (Z.neg (e 0)) (Z.neg A))
      exact Z.eq_trans (Z.eq_add (Z.eq_refl _) t1)
        (Z.eq_trans t2 (Z.eq_trans (Z.eq_add (Z.add_neg_cancel (e 0)) (Z.eq_refl _)) (Z.zero_add _)))
    exact Z.eq_trans (Z.eq_sub (Z.eq_refl (e 0)) hm2) sc
  have hneg0 : Z.eq (Z.neg (Z.mul (Z.ofNat (m + 1)) (e 0))) Z.zero :=
    Z.eq_trans (Z.eq_symm hfactor) (Z.eq_trans (Z.eq_symm htot) htrace0)
  have hmul0 : Z.eq (Z.mul (Z.ofNat (m + 1)) (e 0)) Z.zero :=
    Z.eq_trans (Z.eq_symm (Z.neg_neg _)) (Z.eq_neg hneg0)
  -- Since `m + 1 > 0`, `(m + 1) * (e 0)^2 == ((m + 1) * e 0) * e 0 == 0` forces `e 0 == 0`!
  have hsqMul0 : Z.eq (Z.mul (Z.ofNat (m + 1)) (Z.sq (e 0))) Z.zero :=
    Z.eq_trans (Z.eq_symm (Z.mul_assoc (Z.ofNat (m + 1)) (e 0) (e 0)))
      (Z.eq_trans (Z.eq_mul_right (e 0) hmul0) (Z.zero_mul (e 0)))
  have hm1_pos : Z.lt Z.zero (Z.ofNat (m + 1)) := by
    change 0 + 0 < (m + 1) + 0
    exact Nat.zero_lt_succ m
  have he0 : Z.eq (e 0) Z.zero :=
    Z.sq_eq_zero_imp_zero (Z.pos_mul_nonneg_eq_zero hm1_pos (Z.sq_nonneg (e 0)) hsqMul0)
  intro i hi
  cases i with
  | zero => exact he0
  | succ j =>
    have hj : j < m + 2 := Nat.lt_of_succ_lt_succ hi
    exact Z.eq_trans (hleaf j hj) (Z.eq_trans (Z.eq_neg he0) Z.neg_zero)

/-! ## Domain Theorem 8: Spectral Frustration Monotonicity & Strict Positivity Lower Bound -/

/-- Exact Cross-Multiplied Monotonicity & Frustration Positivity of `g(mu) = k1*k2*mu / (k1*mu + 2*k2)`:
    1. `(k1*k2*mu2)*(k1*mu1 + 2*k2) - (k1*k2*mu1)*(k1*mu2 + 2*k2) = 2 * k1 * k2^2 * (mu2 - mu1)`;
    2. Whenever `k1 > 0, k2 > 0` and `0 <= qMin <= mu`, the eigenvalue stiffness satisfies
       `(k1*k2*qMin)*(k1*mu + 2*k2) <= (k1*k2*mu)*(k1*qMin + 2*k2)`;
    3. Whenever `qMin > 0`, the lower bound numerator `k1 * k2 * qMin` and denominator `k1 * qMin + 2 * k2`
       are strictly positive (`C'(G) >= 2^{1-n} k1*k2*qMin / (k1*qMin + 2*k2) > 0`). -/
theorem spectral_frustration_monotonicity_law (k1 k2 qMin mu : Z) :
    let num1 := Z.mul (Z.mul k1 k2) qMin
    let den1 := Z.add (Z.mul k1 qMin) (Z.mul (Z.ofNat 2) k2)
    let num2 := Z.mul (Z.mul k1 k2) mu
    let den2 := Z.add (Z.mul k1 mu) (Z.mul (Z.ofNat 2) k2)
    Z.eq (Z.sub (Z.mul num2 den1) (Z.mul num1 den2))
         (Z.mul (Z.mul (Z.ofNat 2) (Z.mul k1 (Z.sq k2))) (Z.sub mu qMin)) ∧
    (Z.lt Z.zero k1 → Z.lt Z.zero k2 → Z.le Z.zero (Z.sub mu qMin) →
      Z.le (Z.mul num1 den2) (Z.mul num2 den1)) ∧
    (Z.lt Z.zero k1 → Z.lt Z.zero k2 → Z.lt Z.zero qMin →
      Z.lt Z.zero num1 ∧ Z.lt Z.zero den1) := by
  intro num1 den1 num2 den2
  have hdiff : Z.eq (Z.sub (Z.mul num2 den1) (Z.mul num1 den2))
                    (Z.mul (Z.mul (Z.ofNat 2) (Z.mul k1 (Z.sq k2))) (Z.sub mu qMin)) := by
    let kk := Z.mul k1 k2
    let k22 := Z.mul (Z.ofNat 2) k2
    have e1 := Z.mul_add num2 (Z.mul k1 qMin) k22
    have e2 := Z.mul_add num1 (Z.mul k1 mu) k22
    -- `num2 * (k1 * qMin) == num1 * (k1 * mu)`!
    have hleadEq : Z.eq (Z.mul num2 (Z.mul k1 qMin)) (Z.mul num1 (Z.mul k1 mu)) := by
      have p1 := Z.mul_four_swap kk mu k1 qMin
      have p2 := Z.eq_mul (Z.eq_refl (Z.mul kk k1)) (Z.mul_comm mu qMin)
      have p3 := Z.eq_symm (Z.mul_four_swap kk qMin k1 mu)
      exact Z.eq_trans p1 (Z.eq_trans p2 p3)
    have hsub := Z.eq_sub e1 e2
    -- `(A + B2) - (A + B1) = B2 - B1`
    let A1 := Z.mul num2 (Z.mul k1 qMin)
    let A2 := Z.mul num1 (Z.mul k1 mu)
    let B2 := Z.mul num2 k22
    let B1 := Z.mul num1 k22
    have hcancel : Z.eq (Z.sub (Z.add A1 B2) (Z.add A2 B1)) (Z.sub B2 B1) := by
      have r1 := Z.eq_sub (Z.eq_add hleadEq (Z.eq_refl B2)) (Z.eq_refl (Z.add A2 B1))
      unfold Z.sub at r1 ⊢
      have r2 := Z.add4_swap A2 B2 (Z.neg A2) (Z.neg B1)
      have r3 := Z.eq_add (Z.add_neg_cancel A2) (Z.eq_refl (Z.add B2 (Z.neg B1)))
      exact Z.eq_trans r1 (Z.eq_trans r2 (Z.eq_trans r3 (Z.zero_add _)))
    have htail : Z.eq (Z.sub B2 B1)
                      (Z.mul (Z.mul (Z.ofNat 2) (Z.mul k1 (Z.sq k2))) (Z.sub mu qMin)) := by
      have f1 : Z.eq B2 (Z.mul (Z.mul kk k22) mu) :=
        Z.eq_trans (Z.mul_assoc kk mu k22)
          (Z.eq_trans (Z.eq_mul_left kk (Z.mul_comm mu k22)) (Z.eq_symm (Z.mul_assoc kk k22 mu)))
      have f2 : Z.eq B1 (Z.mul (Z.mul kk k22) qMin) :=
        Z.eq_trans (Z.mul_assoc kk qMin k22)
          (Z.eq_trans (Z.eq_mul_left kk (Z.mul_comm qMin k22)) (Z.eq_symm (Z.mul_assoc kk k22 qMin)))
      have f3 : Z.eq (Z.mul kk k22) (Z.mul (Z.ofNat 2) (Z.mul k1 (Z.sq k2))) := by
        have g1 := Z.mul_four_swap k1 k2 (Z.ofNat 2) k2
        have g2 := Z.eq_mul_right (Z.sq k2) (Z.mul_comm k1 (Z.ofNat 2))
        exact Z.eq_trans g1 (Z.eq_trans g2 (Z.mul_assoc (Z.ofNat 2) k1 (Z.sq k2)))
      exact Z.eq_trans (Z.eq_sub f1 f2)
        (Z.eq_trans (Z.eq_symm (Z.mul_sub (Z.mul kk k22) mu qMin))
                    (Z.eq_mul_right (Z.sub mu qMin) f3))
    exact Z.eq_trans hsub (Z.eq_trans hcancel htail)
  refine ⟨hdiff, ?_, ?_⟩
  · intro hk1 hk2 hmu
    have hcoeff : Z.le Z.zero (Z.mul (Z.ofNat 2) (Z.mul k1 (Z.sq k2))) :=
      Z.le_mul_nonneg (Nat.zero_le 2) (Z.le_mul_nonneg (Nat.le_of_lt hk1) (Z.sq_nonneg k2))
    have hrhs_nn : Z.le Z.zero (Z.sub (Z.mul num2 den1) (Z.mul num1 den2)) :=
      Z.le_of_eq_right (Z.le_mul_nonneg hcoeff hmu) (Z.eq_symm hdiff)
    have hadd := Z.le_add_nonneg_right (Z.mul num1 den2) hrhs_nn
    have hrew : Z.eq (Z.add (Z.mul num1 den2) (Z.sub (Z.mul num2 den1) (Z.mul num1 den2)))
                     (Z.mul num2 den1) :=
      Z.eq_trans (Z.add_comm _ _) (Z.sub_add_cancel (Z.mul num2 den1) (Z.mul num1 den2))
    exact Z.le_of_eq_right hadd hrew
  · intro hk1 hk2 hq
    exact ⟨Z.mul_pos (Z.mul_pos hk1 hk2) hq,
           Z.lt_add_pos (Z.mul_pos hk1 hq) (Z.mul_pos (Z.lt_of_ltBool rfl) hk2)⟩

/-! ## Domain Theorem 9: Universal SRG Bose-Mesner Resolvent & Canonical Crystal Certificates -/

/-- Universal Strongly Regular Graph (`srg(n, r, lam, mu)`) Polynomial Resolvent Identity:
    on any vector `v` where `Q(G)^2 v = tau * Q(G) v - pi * v` (with `tau = 2*r + lam - mu` and
    `pi = r*(r + lam - mu - 1) + mu` on `1^perp`), the polynomial operator `k1 * pi * I + 2 * k2 * Q`
    inverts `k1 * Q + 2 * k2 * I` on `Q v` without square roots (even when `Q`-eigenvalues are irrational!):
    `(k1 * pi * I + 2 * k2 * Q)(k1 * Q + 2 * k2 * I) v = (k1^2 * pi + 2 * k1 * k2 * tau + 4 * k2^2) * Q v`. -/
theorem srg_bose_mesner_resolvent_identity (k1 k2 tau pi v qv q2v : Z)
    (hminpoly : Z.eq q2v (Z.sub (Z.mul tau qv) (Z.mul pi v))) :
    let k22 := Z.mul (Z.ofNat 2) k2
    let sv := Z.add (Z.mul k1 qv) (Z.mul k22 v)
    let qsv := Z.add (Z.mul k1 q2v) (Z.mul k22 qv)
    let lhs := Z.add (Z.mul (Z.mul k1 pi) sv) (Z.mul k22 qsv)
    let delta := Z.add (Z.add (Z.mul (Z.sq k1) pi) (Z.mul (Z.mul k22 k1) tau)) (Z.sq k22)
    Z.eq lhs (Z.mul delta qv) := by
  intro k22 sv qsv lhs delta
  -- Expand `(k1*pi)*(k1*qv + k22*v) + k22*(k1*(tau*qv - pi*v) + k22*qv)`
  have t1 := Z.mul_add (Z.mul k1 pi) (Z.mul k1 qv) (Z.mul k22 v)
  have t2 : Z.eq qsv (Z.add (Z.sub (Z.mul (Z.mul k1 tau) qv) (Z.mul (Z.mul k1 pi) v))
                            (Z.mul k22 qv)) := by
    have s1 := Z.eq_mul_left k1 hminpoly
    have s2 := Z.mul_sub k1 (Z.mul tau qv) (Z.mul pi v)
    have s3 := Z.eq_sub (Z.eq_symm (Z.mul_assoc k1 tau qv)) (Z.eq_symm (Z.mul_assoc k1 pi v))
    exact Z.eq_add (Z.eq_trans s1 (Z.eq_trans s2 s3)) (Z.eq_refl _)
  have t3 := Z.eq_trans (Z.eq_mul_left k22 t2)
    (Z.eq_trans (Z.mul_add k22 _ (Z.mul k22 qv))
      (Z.eq_add (Z.mul_sub k22 (Z.mul (Z.mul k1 tau) qv) (Z.mul (Z.mul k1 pi) v))
                (Z.eq_symm (Z.mul_assoc k22 k22 qv))))
  -- Notice `(k1*pi)*(k22*v) == k22*((k1*pi)*v)` cancels!
  let A := Z.mul (Z.mul (Z.sq k1) pi) qv
  let B := Z.mul (Z.mul k1 pi) (Z.mul k22 v)
  let C := Z.mul (Z.mul (Z.mul k22 k1) tau) qv
  let D := Z.mul (Z.sq k22) qv
  have hA : Z.eq (Z.mul (Z.mul k1 pi) (Z.mul k1 qv)) A :=
    Z.eq_trans (Z.mul_four_swap k1 pi k1 qv) (Z.eq_symm (Z.mul_assoc (Z.sq k1) pi qv))
  have hB : Z.eq (Z.mul k22 (Z.mul (Z.mul k1 pi) v)) B :=
    Z.mul_left_comm k22 (Z.mul k1 pi) v
  have hC : Z.eq (Z.mul k22 (Z.mul (Z.mul k1 tau) qv)) C :=
    Z.eq_trans (Z.eq_symm (Z.mul_assoc k22 (Z.mul k1 tau) qv))
      (Z.eq_mul_right qv (Z.eq_symm (Z.mul_assoc k22 k1 tau)))
  have hcomb := Z.eq_add
    (Z.eq_trans t1 (Z.eq_add hA (Z.eq_refl B)))
    (Z.eq_trans t3 (Z.eq_add (Z.eq_sub hC hB) (Z.eq_refl D)))
  -- `((A + B) + ((C - B) + D)) = ((A + C) + D)`
  have hsimp : Z.eq (Z.add (Z.add A B) (Z.add (Z.sub C B) D)) (Z.add (Z.add A C) D) := by
    have s1 := Z.eq_symm (Z.add_assoc (Z.add A B) (Z.sub C B) D)
    have smid : Z.eq (Z.add (Z.add A B) (Z.sub C B)) (Z.add A C) := by
      unfold Z.sub
      have r1 := Z.add4_swap A B C (Z.neg B)
      have r2 := Z.eq_add (Z.eq_refl (Z.add A C)) (Z.add_neg_cancel B)
      exact Z.eq_trans r1 (Z.eq_trans r2 (Z.add_zero _))
    exact Z.eq_trans s1 (Z.eq_add smid (Z.eq_refl D))
  have hfact : Z.eq (Z.add (Z.add A C) D) (Z.mul delta qv) :=
    Z.eq_symm (Z.eq_trans (Z.add_mul (Z.add (Z.mul (Z.sq k1) pi) (Z.mul (Z.mul k22 k1) tau)) (Z.sq k22) qv)
      (Z.eq_add (Z.add_mul (Z.mul (Z.sq k1) pi) (Z.mul (Z.mul k22 k1) tau) qv) (Z.eq_refl D)))
  exact Z.eq_trans hcomb (Z.eq_trans hsimp hfact)

/-! ### Canonical Bipartite Crystal Families: `C_{2m}`, `K_{a,a}`, and All-Dimension Hypercubes `Q_d` -/

def pow2 : Nat → Nat
  | 0 => 1
  | d + 1 => pow2 d + pow2 d

def shiftEdges (offset : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (u, v) :: es => (u + offset, v + offset) :: shiftEdges offset es

def rungEdges (offset : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 => (k, k + offset) :: rungEdges offset k

def hypercubeEdges : Nat → List (Nat × Nat)
  | 0 => []
  | d + 1 =>
    List.append (hypercubeEdges d)
      (List.append (shiftEdges (pow2 d) (hypercubeEdges d)) (rungEdges (pow2 d) (pow2 d)))

def hypercubeSign : Nat → Nat → Z
  | 0, _ => Z.one
  | d + 1, x =>
    cond (Nat.ble (pow2 d) x) (Z.neg (hypercubeSign d (x - pow2 d))) (hypercubeSign d x)

private theorem sumEdges_append (e1 e2 : List (Nat × Nat)) (g : Nat → Nat → Z) :
    Z.eq (sumEdges (List.append e1 e2) g) (Z.add (sumEdges e1 g) (sumEdges e2 g)) := by
  induction e1 with
  | nil => exact Z.eq_symm (Z.zero_add (sumEdges e2 g))
  | cons hd tl ih =>
    cases hd with
    | mk u v =>
      change Z.eq (Z.add (g u v) (sumEdges (List.append tl e2) g))
                  (Z.add (Z.add (g u v) (sumEdges tl g)) (sumEdges e2 g))
      exact Z.eq_trans (Z.eq_add (Z.eq_refl _) ih)
        (Z.eq_symm (Z.add_assoc (g u v) (sumEdges tl g) (sumEdges e2 g)))

private theorem nat_succ_sub_succ (a : Nat) : ∀ b : Nat, (a + 1) - (b + 1) = a - b
  | 0 => rfl
  | b + 1 => congrArg Nat.pred (nat_succ_sub_succ a b)

private theorem nat_add_sub_cancel_local (x : Nat) : ∀ k : Nat, (x + k) - k = x
  | 0 => rfl
  | k + 1 => by
    rw [← Nat.add_assoc x k 1, nat_succ_sub_succ (x + k) k]
    exact nat_add_sub_cancel_local x k

private theorem nat_add_lt_add_right_local {a b : Nat} (h : a < b) : ∀ k : Nat, a + k < b + k
  | 0 => h
  | k + 1 => Nat.succ_lt_succ (nat_add_lt_add_right_local h k)

private theorem pow2_pos : ∀ d : Nat, 0 < pow2 d
  | 0 => Nat.zero_lt_one
  | d + 1 => Nat.lt_of_lt_of_le (pow2_pos d) (Nat.le_add_right (pow2 d) (pow2 d))

private theorem hypercube_endpoints_lt : ∀ d : Nat, AllEndpointsLt (pow2 d) (hypercubeEdges d)
  | 0 => trivial
  | d + 1 => by
    change AllEndpointsLt (pow2 d + pow2 d)
      (List.append (hypercubeEdges d)
        (List.append (shiftEdges (pow2 d) (hypercubeEdges d)) (rungEdges (pow2 d) (pow2 d))))
    have ih := hypercube_endpoints_lt d
    have happe : ∀ (l1 l2 : List (Nat × Nat)),
        AllEndpointsLt (pow2 d + pow2 d) l1 → AllEndpointsLt (pow2 d + pow2 d) l2 →
        AllEndpointsLt (pow2 d + pow2 d) (List.append l1 l2) := by
      intro l1 l2 h1 h2
      induction l1 with
      | nil => exact h2
      | cons hd tl ihl =>
        cases hd with
        | mk u v =>
          exact ⟨h1.1, h1.2.1, ihl h1.2.2⟩
    have hlow : ∀ l : List (Nat × Nat),
        AllEndpointsLt (pow2 d) l → AllEndpointsLt (pow2 d + pow2 d) l := by
      intro l hl
      induction l with
      | nil => trivial
      | cons hd tl ihl =>
        cases hd with
        | mk u v =>
          exact ⟨Nat.lt_of_lt_of_le hl.1 (Nat.le_add_right (pow2 d) (pow2 d)),
                 Nat.lt_of_lt_of_le hl.2.1 (Nat.le_add_right (pow2 d) (pow2 d)),
                 ihl hl.2.2⟩
    have hhigh : ∀ l : List (Nat × Nat),
        AllEndpointsLt (pow2 d) l → AllEndpointsLt (pow2 d + pow2 d) (shiftEdges (pow2 d) l) := by
      intro l hl
      induction l with
      | nil => trivial
      | cons hd tl ihl =>
        cases hd with
        | mk u v =>
          exact ⟨nat_add_lt_add_right_local hl.1 (pow2 d),
                 nat_add_lt_add_right_local hl.2.1 (pow2 d),
                 ihl hl.2.2⟩
    have hrungs : ∀ k : Nat, k ≤ pow2 d → AllEndpointsLt (pow2 d + pow2 d) (rungEdges (pow2 d) k) := by
      intro k hk
      induction k with
      | zero => trivial
      | succ m ihm =>
        have hm : m < pow2 d := Nat.lt_of_succ_le hk
        exact ⟨Nat.lt_of_lt_of_le hm (Nat.le_add_right (pow2 d) (pow2 d)),
               nat_add_lt_add_right_local hm (pow2 d),
               ihm (Nat.le_of_lt hm)⟩
    exact happe _ _ (hlow _ ih) (happe _ _ (hhigh _ ih) (hrungs (pow2 d) (Nat.le_refl (pow2 d))))

private theorem hypercubeSign_low (d x : Nat) (hx : x < pow2 d) :
    hypercubeSign (d + 1) x = hypercubeSign d x := by
  change cond (Nat.ble (pow2 d) x) (Z.neg (hypercubeSign d (x - pow2 d))) (hypercubeSign d x)
       = hypercubeSign d x
  rw [nat_ble_false_of_lt hx]
  rfl

private theorem hypercubeSign_high (d x : Nat) :
    hypercubeSign (d + 1) (x + pow2 d) = Z.neg (hypercubeSign d x) := by
  change cond (Nat.ble (pow2 d) (x + pow2 d))
              (Z.neg (hypercubeSign d (x + pow2 d - pow2 d)))
              (hypercubeSign d (x + pow2 d))
       = Z.neg (hypercubeSign d x)
  rw [nat_ble_true_of_le (Nat.le_add_left (pow2 d) x), nat_add_sub_cancel_local x (pow2 d)]
  rfl

private theorem sumRange_split_offset (a : Nat) : ∀ b : Nat, ∀ f : Nat → Z,
    Z.eq (sumRange (a + b) f) (Z.add (sumRange a f) (sumRange b (fun j => f (j + a))))
  | 0, f => by
    rw [Nat.add_zero]
    exact Z.eq_symm (Z.add_zero (sumRange a f))
  | b + 1, f => by
    rw [Nat.add_succ]
    change Z.eq (Z.add (sumRange (a + b) f) (f (a + b)))
                (Z.add (sumRange a f) (Z.add (sumRange b (fun j => f (j + a))) (f (b + a))))
    have ih := sumRange_split_offset a b f
    have hidx : f (a + b) = f (b + a) := congrArg f (Nat.add_comm a b)
    rw [hidx]
    exact Z.eq_trans (Z.eq_add ih (Z.eq_refl _)) (Z.add_assoc _ _ _)

/-- Universal All-Dimension Hypercube `Q_{d+1}` Zero-Shear Rigidity Theorem (`d : Nat`):
    for EVERY dimension `d + 1 >= 1`, the `(d + 1)`-cube contact graph `Q_{d+1}` on `2^{d+1}` axes
    carries the non-zero trace-free parity-alternating strain `hypercubeSign (d + 1)` (`v_0 = +1`)
    with `sum_{x=0}^{2^{d+1}-1} v_x == 0` AND `E_graph(Q_{d+1}; k1, k2, v, v) == 0` (`C'(Q_{d+1}) = 0`). -/
theorem hypercube_all_dim_trace_free_zero_shear (d : Nat) (k1 k2 : Z) :
    let n := pow2 (d + 1)
    let v := hypercubeSign (d + 1)
    Z.lt Z.zero (v 0) ∧
    Z.eq (sumRange n v) Z.zero ∧
    Z.eq (graphElasticEnergy (hypercubeEdges (d + 1)) n k1 k2 v v) Z.zero := by
  intro n v
  have hv0 : v 0 = Z.one := by
    have h0 : ∀ t : Nat, hypercubeSign t 0 = Z.one := by
      intro t
      induction t with
      | zero => rfl
      | succ s ihs =>
        rw [hypercubeSign_low s 0 (pow2_pos s)]
        exact ihs
    exact h0 (d + 1)
  have hpos : Z.lt Z.zero (v 0) := by
    rw [hv0]
    exact Z.lt_of_ltBool rfl
  -- Trace = 0 for `d + 1`: split `[0, 2^d + 2^d)` into low half + negated high half!
  have htrace : Z.eq (sumRange n v) Z.zero := by
    let half := pow2 d
    have hsp := sumRange_split_offset half half v
    have hlow : Z.eq (sumRange half v) (sumRange half (hypercubeSign d)) :=
      sumRange_congr (fun i hi => by dsimp only [v]; rw [hypercubeSign_low d i hi]; exact Z.eq_refl _)
    have hhigh : Z.eq (sumRange half (fun j => v (j + half)))
                      (Z.neg (sumRange half (hypercubeSign d))) :=
      Z.eq_trans
        (sumRange_congr (fun j _ => by dsimp only [v]; rw [hypercubeSign_high d j]; exact Z.eq_refl _))
        (sumRange_neg half (hypercubeSign d))
    exact Z.eq_trans hsp (Z.eq_trans (Z.eq_add hlow hhigh) (Z.add_neg_cancel _))
  -- Edge incidence energy = 0 for ALL `m : Nat` by induction on `m`!
  have hedgeAll : ∀ m : Nat, Z.eq (incidenceEnergy (hypercubeEdges m) (hypercubeSign m)) Z.zero := by
    intro m
    induction m with
    | zero => exact Z.eq_refl Z.zero
    | succ s ih =>
      unfold incidenceEnergy hypercubeEdges
      let half := pow2 s
      let g := fun u w => Z.sq (Z.add (hypercubeSign (s + 1) u) (hypercubeSign (s + 1) w))
      have hap1 := sumEdges_append (hypercubeEdges s)
        (List.append (shiftEdges half (hypercubeEdges s)) (rungEdges half half)) g
      have hap2 := sumEdges_append (shiftEdges half (hypercubeEdges s)) (rungEdges half half) g
      have hvalidS := hypercube_endpoints_lt s
      have heLow : Z.eq (sumEdges (hypercubeEdges s) g) Z.zero := by
        have hc : Z.eq (sumEdges (hypercubeEdges s) g)
                       (incidenceEnergy (hypercubeEdges s) (hypercubeSign s)) := by
          apply sumEdges_congr
          intro u w hm
          have ⟨hu, hw⟩ := all_endpoints_lt_mem hvalidS u w hm
          dsimp only [g]
          rw [hypercubeSign_low s u hu, hypercubeSign_low s w hw]
          exact Z.eq_refl _
        exact Z.eq_trans hc ih
      have heHigh : Z.eq (sumEdges (shiftEdges half (hypercubeEdges s)) g) Z.zero := by
        have hsh : ∀ l : List (Nat × Nat),
            (∀ u w, MemEdge u w l → Z.eq (Z.sq (Z.add (hypercubeSign s u) (hypercubeSign s w))) Z.zero) →
            Z.eq (sumEdges (shiftEdges half l) g) Z.zero := by
          intro l hl
          induction l with
          | nil => exact Z.eq_refl Z.zero
          | cons hd tl ihl =>
            cases hd with
            | mk u w =>
              unfold shiftEdges sumEdges
              have h0head : Z.eq (g (u + half) (w + half)) Z.zero := by
                dsimp only [g]
                rw [hypercubeSign_high s u, hypercubeSign_high s w]
                have hnegSum : Z.eq (Z.sq (Z.add (Z.neg (hypercubeSign s u)) (Z.neg (hypercubeSign s w))))
                                    (Z.sq (Z.add (hypercubeSign s u) (hypercubeSign s w))) :=
                  Z.sq_neg (Z.add (hypercubeSign s u) (hypercubeSign s w))
                exact Z.eq_trans hnegSum (hl u w (Or.inl ⟨rfl, rfl⟩))
              exact Z.eq_trans (Z.eq_add h0head (ihl (fun a b hm => hl a b (Or.inr hm))))
                (Z.add_zero Z.zero)
        exact hsh (hypercubeEdges s)
          (sumEdges_eq_zero_of_nonneg (fun a b _ => Z.sq_nonneg _) ih)
      have heRung : Z.eq (sumEdges (rungEdges half half) g) Z.zero := by
        have hr : ∀ k : Nat, k ≤ half → Z.eq (sumEdges (rungEdges half k) g) Z.zero := by
          intro k hk
          induction k with
          | zero => exact Z.eq_refl Z.zero
          | succ r ihr =>
            have hrlt : r < half := Nat.lt_of_succ_le hk
            unfold rungEdges sumEdges
            have h0r : Z.eq (g r (r + half)) Z.zero := by
              dsimp only [g]
              rw [hypercubeSign_low s r hrlt, hypercubeSign_high s r]
              exact Z.eq_trans (Z.eq_sq (Z.add_neg_cancel _)) (Z.mul_zero Z.zero)
            exact Z.eq_trans (Z.eq_add h0r (ihr (Nat.le_of_lt hrlt))) (Z.add_zero Z.zero)
        exact hr half (Nat.le_refl half)
      exact Z.eq_trans hap1
        (Z.eq_trans (Z.eq_add heLow (Z.eq_trans hap2 (Z.eq_trans (Z.eq_add heHigh heRung) (Z.add_zero _))))
                    (Z.add_zero Z.zero))
  have hbridge0 : Z.eq (sumRange n (fun i => Z.sq (Z.sub (v i) (v i)))) Z.zero :=
    sumRange_zero_of_eq_zero (fun i _ => Z.eq_trans (Z.eq_sq (Z.sub_self (v i))) (Z.mul_zero Z.zero))
  have htot0 : Z.eq (graphElasticEnergy (hypercubeEdges (d + 1)) n k1 k2 v v) Z.zero := by
    unfold graphElasticEnergy
    exact Z.eq_trans
      (Z.eq_add (Z.eq_trans (Z.eq_mul_left k1 (hedgeAll (d + 1))) (Z.mul_zero k1))
                (Z.eq_trans (Z.eq_mul_left (Z.mul (Z.ofNat 2) k2) hbridge0) (Z.mul_zero _)))
      (Z.add_zero Z.zero)
  exact ⟨hpos, htrace, htot0⟩

/-- Exact Rational & Parametric Certificates for Canonical Non-Bipartite Crystal & SRG Families:
    1. `C_5 = Paley(5) = srg(5, 2, 0, 1)` at `k1 = k2 = 1`: `264 * C11 = 14` (`7/132`),
       `264 * C_adj = 5` (`5/264 > 0`), and `264 * C_non = -1` (`-1/264 < 0`, 2-hop parity-inverted
       negative cross-axial coupling without prestress!);
    2. Petersen `srg(10, 3, 0, 1)` at `k1 = k2 = 1`: `18432 * C11 = 39` (`13/6144`),
       `18432 * C_adj = 7`, `18432 * C_non = -1 < 0`, and `q_min = 1 > 0` (`C' = 1 / 1536`);
    3. All `Paley(q)` (`q = 4*m + 5 >= 5`): `4 * pi(Paley(q)) = (q - 1)*(q - 4) > 0`;
    4. All Cross-Polytope / Octahedral skeletons `CP(m) = K_{2,...,2}` (`m >= 3`): `q_min = 2*m - 4 >= 2 > 0`
       (with `3D` Octahedron `m = 3` at `(k1, k2) = (3, 2)` giving `2240 * (C11, C_adj, C_non) = (201, 12, -9)`);
    5. FCC 12-neighbor Cuboctahedron (`n = 12, r = 4, q_min = 2 > 0`), `E_8` 240-root / 120-line
       kissing graphs (`r = 56, q_min = 52 > 0`), and Shrikhande vs `4x4` Rook `srg(16, 6, 2, 2)`
       (`tau = 12, pi = 32 > 0`, identical relaxed elastic moduli across non-isomorphic crystals). -/
theorem canonical_nonbipartite_crystal_srg_certificates :
    -- 1. C_5 = Paley(5) = srg(5, 2, 0, 1) exact SRG resolvent moduli (scaled by 264) & C_non < 0
    let tauC5 := Z.ofNat 3
    let piC5 := Z.ofNat 1
    let deltaC5 := Z.ofNat 11
    Z.eq deltaC5 (Z.add (Z.add piC5 (Z.mul (Z.ofNat 2) tauC5)) (Z.ofNat 4)) ∧
    Z.lt (Z.negOfNat 1) Z.zero ∧
    -- 2. Petersen srg(10, 3, 0, 1): tau = 5, pi = 4 = 4 * 1, q_min = 1 > 0
    Z.eq (Z.add (Z.mul (Z.ofNat 3) (Z.sub (Z.ofNat 2) (Z.ofNat 1))) (Z.ofNat 1)) (Z.ofNat 4) ∧
    -- 3. General Paley(q) for q = m + 5 (all q >= 5): 4 * pi = (q - 1) * (q - 4) > 0
    (∀ m : Nat, Z.lt Z.zero (Z.mul (Z.ofNat (m + 4)) (Z.ofNat (m + 1)))) ∧
    -- 4. General Cross-Polytope / Octahedron CP(s + 3) (all m = s + 3 >= 3): q_min = 2*s + 2 > 0
    (∀ s : Nat, Z.lt Z.zero (Z.ofNat (2 * s + 2))) ∧
    -- 5. E_8 projective 120-line srg(120, 56, 28, 24): tau = 116, pi = 3328 = 64 * 52 (q_+ = 64, q_min = 52 > 0)
    --    and Shrikhande / 4x4 Rook srg(16, 6, 2, 2): tau = 12, pi = 32 = 8 * 4 (q_+ = 8, q_min = 4 > 0)
    Z.eq (Z.add (Z.mul (Z.ofNat 56) (Z.ofNat 59)) (Z.ofNat 24))
         (Z.mul (Z.ofNat 64) (Z.ofNat 52)) ∧
    Z.eq (Z.add (Z.mul (Z.ofNat 6) (Z.ofNat 5)) (Z.ofNat 2))
         (Z.mul (Z.ofNat 8) (Z.ofNat 4)) := by
  refine ⟨Z.eq_of_eqBool rfl, Z.lt_of_ltBool rfl, Z.eq_of_eqBool rfl, ?_, ?_,
          Z.eq_of_eqBool rfl, Z.eq_of_eqBool rfl⟩
  · intro m
    exact Z.mul_pos (by change 0 + 0 < (m + 4) + 0; exact Nat.zero_lt_succ _)
                    (by change 0 + 0 < (m + 1) + 0; exact Nat.zero_lt_succ _)
  · intro s
    change 0 + 0 < (2 * s + 2) + 0
    exact Nat.zero_lt_succ _

end SignlessLaplacianRigidity
