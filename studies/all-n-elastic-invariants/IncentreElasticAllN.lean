/-
  IncentreElasticAllN.lean — Pure-Init Lean 4.36.0 All-Dimension Multi-Stiffness
  Schur-Complement Elasticity, Geometric t-Invariance, Cauchy Anomaly & Shear Dichotomy

  Zero external packages (pure `Init`), zero `sorry`, zero `propext`, zero `Classical.choice`,
  zero `Quot.sound`, zero `native_decide`. Every theorem compiles to literal `[]` axioms.
-/

namespace IncentreElasticAllN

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

/-- Constructive signed integer `(p - n)` avoiding `Quot.sound` and `propext`. -/
structure Z where
  p : Nat
  n : Nat
  deriving DecidableEq, Repr

namespace Z

def ofNat (k : Nat) : Z := ⟨k, 0⟩
def negOfNat (k : Nat) : Z := ⟨0, k⟩
def zero : Z := ⟨0, 0⟩
def add (a b : Z) : Z := ⟨a.p + b.p, a.n + b.n⟩
def neg (a : Z) : Z := ⟨a.n, a.p⟩
def sub (a b : Z) : Z := add a (neg b)
def mul (a b : Z) : Z := ⟨a.p * b.p + a.n * b.n, a.p * b.n + a.n * b.p⟩
def sq (a : Z) : Z := mul a a

def eq (a b : Z) : Prop := a.p + b.n = b.p + a.n
def le (a b : Z) : Prop := a.p + b.n ≤ b.p + a.n
def lt (a b : Z) : Prop := a.p + b.n < b.p + a.n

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

theorem sub_self (a : Z) : eq (sub a a) zero := add_neg_cancel a

theorem sub_add_cancel (a b : Z) : eq (add (sub a b) b) a :=
  eq_trans (add_assoc a (neg b) b)
    (eq_trans (eq_add (eq_refl a) (eq_trans (add_comm (neg b) b) (add_neg_cancel b))) (add_zero a))

theorem add_sub_cancel (a b : Z) : eq (sub (add a b) b) a :=
  eq_trans (add_assoc a b (neg b))
    (eq_trans (eq_add (eq_refl a) (add_neg_cancel b)) (add_zero a))

theorem neg_add (a b : Z) : eq (neg (add a b)) (add (neg a) (neg b)) := rfl

theorem neg_neg (a : Z) : eq (neg (neg a)) a := rfl

theorem neg_sub (a b : Z) : eq (neg (sub a b)) (sub b a) :=
  add_comm (neg a) b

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

theorem parallelogram_sq (x y : Z) :
    eq (add (sq (add x y)) (sq (sub x y))) (mul (ofNat 2) (add (sq x) (sq y))) := by
  let xy2 := mul (ofNat 2) (mul x y)
  have h1 := eq_add (sq_add x y) (sq_sub x y)
  have h2 := add4_swap (add (sq x) xy2) (sq y) (sub (sq x) xy2) (sq y)
  have hmid : eq (add (add (sq x) xy2) (sub (sq x) xy2)) (mul (ofNat 2) (sq x)) := by
    have t1 := add4_swap (sq x) xy2 (sq x) (neg xy2)
    have t2 := eq_add (add_self_eq_two_mul (sq x)) (add_neg_cancel xy2)
    exact eq_trans t1 (eq_trans t2 (add_zero _))
  have h3 := eq_add hmid (add_self_eq_two_mul (sq y))
  exact eq_trans h1 (eq_trans h2 (eq_trans h3 (eq_symm (mul_add (ofNat 2) (sq x) (sq y)))))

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

end Z

/-! ## All-Dimension Finite Sums `sumRange` and `sumPairs` -/

def sumRange : Nat → (Nat → Z) → Z
  | 0, _ => Z.zero
  | n + 1, f => Z.add (sumRange n f) (f n)

def sumPairs : Nat → (Nat → Nat → Z) → Z
  | 0, _ => Z.zero
  | n + 1, g => Z.add (sumPairs n g) (sumRange n (fun i => g i n))

theorem sumRange_congr {n : Nat} {f g : Nat → Z}
    (hfg : ∀ i, i < n → Z.eq (f i) (g i)) :
    Z.eq (sumRange n f) (sumRange n g) := by
  induction n with
  | zero => exact Z.eq_refl _
  | succ m ih =>
    have ihm := ih (fun i hi => hfg i (Nat.lt_succ_of_lt hi))
    exact Z.eq_add ihm (hfg m (Nat.lt_succ_self m))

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

/-! ## Theorem 1: Four-Bar Character Orthogonality on `{+1, -1}^2` (Lemma 1 & Equation (*)) -/

/-- Exact 4-bar intra-pair stretch sum over `(s1, s2) in {+1, -1}^2`:
    `delta(+,+)^2 + delta(+,-)^2 + delta(-,+)^2 + delta(-,-)^2 = 4 * (uBase^2 + alpha^2 + beta^2 + uShear^2)`. -/
theorem four_bar_character_orthogonality (uBase alpha beta uShear : Z) :
    let dPP := Z.sub (Z.add uBase alpha) (Z.add beta uShear)
    let dPM := Z.add (Z.add uBase alpha) (Z.add beta uShear)
    let dMP := Z.sub (Z.sub uBase alpha) (Z.sub beta uShear)
    let dMM := Z.add (Z.sub uBase alpha) (Z.sub beta uShear)
    Z.eq
      (Z.add (Z.add (Z.sq dPP) (Z.sq dPM)) (Z.add (Z.sq dMP) (Z.sq dMM)))
      (Z.mul (Z.ofNat 4) (Z.add (Z.add (Z.sq uBase) (Z.sq alpha)) (Z.add (Z.sq beta) (Z.sq uShear)))) := by
  intro dPP dPM dMP dMM
  have p1 : Z.eq (Z.add (Z.sq dPP) (Z.sq dPM))
                 (Z.mul (Z.ofNat 2) (Z.add (Z.sq (Z.add uBase alpha)) (Z.sq (Z.add beta uShear)))) :=
    Z.eq_trans (Z.add_comm (Z.sq dPP) (Z.sq dPM))
      (Z.parallelogram_sq (Z.add uBase alpha) (Z.add beta uShear))
  have p2 : Z.eq (Z.add (Z.sq dMP) (Z.sq dMM))
                 (Z.mul (Z.ofNat 2) (Z.add (Z.sq (Z.sub uBase alpha)) (Z.sq (Z.sub beta uShear)))) :=
    Z.eq_trans (Z.add_comm (Z.sq dMP) (Z.sq dMM))
      (Z.parallelogram_sq (Z.sub uBase alpha) (Z.sub beta uShear))
  have hcomb : Z.eq
      (Z.add (Z.add (Z.sq dPP) (Z.sq dPM)) (Z.add (Z.sq dMP) (Z.sq dMM)))
      (Z.mul (Z.ofNat 2)
        (Z.add (Z.add (Z.sq (Z.add uBase alpha)) (Z.sq (Z.sub uBase alpha)))
               (Z.add (Z.sq (Z.add beta uShear)) (Z.sq (Z.sub beta uShear))))) := by
    have s1 := Z.eq_add p1 p2
    have s2 := Z.eq_symm (Z.mul_add (Z.ofNat 2)
      (Z.add (Z.sq (Z.add uBase alpha)) (Z.sq (Z.add beta uShear)))
      (Z.add (Z.sq (Z.sub uBase alpha)) (Z.sq (Z.sub beta uShear))))
    have s3 := Z.eq_mul_left (Z.ofNat 2)
      (Z.add4_swap (Z.sq (Z.add uBase alpha)) (Z.sq (Z.add beta uShear))
                   (Z.sq (Z.sub uBase alpha)) (Z.sq (Z.sub beta uShear)))
    exact Z.eq_trans s1 (Z.eq_trans s2 s3)
  have q1 := Z.parallelogram_sq uBase alpha
  have q2 := Z.parallelogram_sq beta uShear
  have hinner : Z.eq
      (Z.add (Z.add (Z.sq (Z.add uBase alpha)) (Z.sq (Z.sub uBase alpha)))
             (Z.add (Z.sq (Z.add beta uShear)) (Z.sq (Z.sub beta uShear))))
      (Z.mul (Z.ofNat 2) (Z.add (Z.add (Z.sq uBase) (Z.sq alpha)) (Z.add (Z.sq beta) (Z.sq uShear)))) :=
    Z.eq_trans (Z.eq_add q1 q2)
      (Z.eq_symm (Z.mul_add (Z.ofNat 2) (Z.add (Z.sq uBase) (Z.sq alpha)) (Z.add (Z.sq beta) (Z.sq uShear))))
  have h4 : Z.eq (Z.mul (Z.ofNat 2) (Z.ofNat 2)) (Z.ofNat 4) := rfl
  exact Z.eq_trans hcomb
    (Z.eq_trans (Z.eq_mul_left (Z.ofNat 2) hinner)
      (Z.eq_trans (Z.eq_symm (Z.mul_assoc (Z.ofNat 2) (Z.ofNat 2) _))
                  (Z.eq_mul_right _ h4)))

/-! ## Theorem 2: Unrelaxed Affine Cauchy Central-Force Equality (`C12_aff = C44_aff`) -/

/-- Before internal joint relaxation (`u = 0`), the intra-pair affine energy
    `k1 * ((t*(ei + ej))^2 + (t*gamma)^2)` expands with equal cross-axial coefficient `2*k1*t^2`
    (multiplying `ei * ej`) and Voigt shear modulus `2*k1*t^2` (multiplying `gamma^2 / 2`),
    establishing exact Cauchy equality `C12_aff = C44_aff` for all `k1` and `t`. -/
theorem affine_cauchy_equality (k1 t ei ej gamma : Z) :
    let c12AffCell := Z.mul (Z.ofNat 2) (Z.mul k1 (Z.sq t))
    let c44AffCell := Z.mul (Z.ofNat 2) (Z.mul k1 (Z.sq t))
    Z.eq c12AffCell c44AffCell ∧
    Z.eq
      (Z.mul (Z.ofNat 2) (Z.mul k1 (Z.add (Z.sq (Z.mul t (Z.add ei ej))) (Z.sq (Z.mul t gamma)))))
      (Z.add
        (Z.add (Z.mul c12AffCell (Z.add (Z.sq ei) (Z.sq ej)))
               (Z.mul (Z.mul (Z.ofNat 2) c12AffCell) (Z.mul ei ej)))
        (Z.mul c44AffCell (Z.sq gamma))) := by
  intro c12AffCell c44AffCell
  refine ⟨Z.eq_refl _, ?_⟩
  have htsq : ∀ z : Z, Z.eq (Z.sq (Z.mul t z)) (Z.mul (Z.sq t) (Z.sq z)) := fun z =>
    Z.mul_four_swap t z t z
  have h1 := Z.eq_add (htsq (Z.add ei ej)) (htsq gamma)
  have h2 := Z.eq_trans h1 (Z.eq_symm (Z.mul_add (Z.sq t) (Z.sq (Z.add ei ej)) (Z.sq gamma)))
  have h3 : Z.eq (Z.mul (Z.ofNat 2) (Z.mul k1 (Z.mul (Z.sq t) (Z.add (Z.sq (Z.add ei ej)) (Z.sq gamma)))))
                 (Z.mul c12AffCell (Z.add (Z.sq (Z.add ei ej)) (Z.sq gamma))) :=
    Z.eq_trans (Z.eq_mul_left (Z.ofNat 2) (Z.eq_symm (Z.mul_assoc k1 (Z.sq t) _)))
      (Z.eq_symm (Z.mul_assoc (Z.ofNat 2) (Z.mul k1 (Z.sq t)) _))
  have h4 := Z.eq_trans (Z.eq_mul_left (Z.ofNat 2) (Z.eq_mul_left k1 h2)) h3
  have h5 := Z.mul_add c12AffCell (Z.sq (Z.add ei ej)) (Z.sq gamma)
  have hexp : Z.eq (Z.sq (Z.add ei ej))
                   (Z.add (Z.add (Z.sq ei) (Z.sq ej)) (Z.mul (Z.ofNat 2) (Z.mul ei ej))) := by
    let cross := Z.mul (Z.ofNat 2) (Z.mul ei ej)
    have s1 := Z.sq_add ei ej
    have s2 := Z.add4_swap (Z.sq ei) cross (Z.sq ej) Z.zero
    have tr1 := Z.eq_symm (Z.add_zero (Z.sq ej))
    have tr2 := Z.eq_add (Z.eq_refl (Z.add (Z.sq ei) cross)) tr1
    have tr3 := Z.eq_trans tr2 s2
    have tr4 := Z.eq_add (Z.eq_refl (Z.add (Z.sq ei) (Z.sq ej))) (Z.add_zero cross)
    exact Z.eq_trans s1 (Z.eq_trans tr3 tr4)
  have h6 := Z.eq_trans (Z.eq_mul_left c12AffCell hexp)
    (Z.eq_trans (Z.mul_add c12AffCell (Z.add (Z.sq ei) (Z.sq ej)) (Z.mul (Z.ofNat 2) (Z.mul ei ej)))
      (Z.eq_add (Z.eq_refl _)
        (Z.eq_trans (Z.eq_symm (Z.mul_assoc c12AffCell (Z.ofNat 2) (Z.mul ei ej)))
                    (Z.eq_mul_right (Z.mul ei ej) (Z.mul_comm c12AffCell (Z.ofNat 2))))))
  exact Z.eq_trans h4 (Z.eq_trans h5 (Z.eq_add h6 (Z.eq_refl _)))

/-! ## Theorem 3: Exact Geometric `t`-Invariance & Shear Annihilation Under Relaxation -/

/-- Substituting internal breathing `yTilde_m = d * x_m + t * e_m` and transverse internal shift
    `sigma = -(2 * t * eps_ij)` eliminates `t` identically from BOTH intra-bar and cross-bar
    stretches (even when `k1 != k2`) while annihilating coordinate-plane shear (`C44_rel = 0`). -/
theorem relaxation_eliminates_geometric_t (t d ei ej epsIJ xi xj : Z) :
    let yiTilde := Z.add (Z.mul d xi) (Z.mul t ei)
    let yjTilde := Z.add (Z.mul d xj) (Z.mul t ej)
    let sigmaOpt := Z.neg (Z.mul (Z.ofNat 2) (Z.mul t epsIJ))
    Z.eq (Z.add (Z.mul t (Z.add ei ej)) (Z.mul d (Z.add xi xj))) (Z.add yiTilde yjTilde) ∧
    Z.eq (Z.sub (Z.mul (Z.sub d t) ei) (Z.mul d xi)) (Z.sub (Z.mul d ei) yiTilde) ∧
    Z.eq (Z.add (Z.mul (Z.ofNat 2) (Z.mul t epsIJ)) sigmaOpt) Z.zero := by
  intro yiTilde yjTilde sigmaOpt
  refine ⟨?_, ?_, Z.add_neg_cancel _⟩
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

/-! ## Theorem 4: Universal All-`n` Pair-Sum Quadratic Identity on `K_n` -/

/-- For every dimension `n : Nat` (including `0, 1, 2, ...`) and any `y : Nat -> Z`:
    `sum_{0 <= i < j < n} (y_i + y_j)^2 = (n - 2) * sum_{i=0}^{n-1} y_i^2 + (sum_{i=0}^{n-1} y_i)^2`. -/
theorem pair_sum_squares_all_n (n : Nat) (y : Nat → Z) :
    Z.eq
      (sumPairs n (fun i j => Z.sq (Z.add (y i) (y j))))
      (Z.add (Z.mul (Z.sub (Z.ofNat n) (Z.ofNat 2)) (sumRange n (fun i => Z.sq (y i))))
             (Z.sq (sumRange n y))) := by
  induction n with
  | zero =>
    unfold sumPairs sumRange
    exact Z.eq_symm (Z.eq_trans (Z.eq_add (Z.mul_zero _) (Z.mul_zero Z.zero)) (Z.add_zero Z.zero))
  | succ m ih =>
    unfold sumPairs
    let Qm := sumRange m (fun i => Z.sq (y i))
    let Sm := sumRange m y
    let ym := y m
    have hslice : Z.eq
        (sumRange m (fun i => Z.sq (Z.add (y i) ym)))
        (Z.add (Z.add Qm (Z.mul (Z.mul (Z.ofNat 2) ym) Sm)) (Z.mul (Z.ofNat m) (Z.sq ym))) := by
      have hcongr : Z.eq
          (sumRange m (fun i => Z.sq (Z.add (y i) ym)))
          (sumRange m (fun i => Z.add (Z.add (Z.sq (y i)) (Z.mul (Z.mul (Z.ofNat 2) ym) (y i))) (Z.sq ym))) :=
        sumRange_congr fun i _ =>
          Z.eq_trans (Z.sq_add (y i) ym)
            (Z.eq_add (Z.eq_add (Z.eq_refl _)
              (Z.eq_trans (Z.eq_mul_left (Z.ofNat 2) (Z.mul_comm (y i) ym))
                          (Z.eq_symm (Z.mul_assoc (Z.ofNat 2) ym (y i)))))
              (Z.eq_refl _))
      have hsplit1 := sumRange_add m (fun i => Z.add (Z.sq (y i)) (Z.mul (Z.mul (Z.ofNat 2) ym) (y i)))
                                     (fun _ => Z.sq ym)
      have hsplit2 := sumRange_add m (fun i => Z.sq (y i)) (fun i => Z.mul (Z.mul (Z.ofNat 2) ym) (y i))
      have hlin := sumRange_mul_left m (Z.mul (Z.ofNat 2) ym) y
      have hcst := sumRange_const m (Z.sq ym)
      exact Z.eq_trans hcongr
        (Z.eq_trans hsplit1 (Z.eq_add (Z.eq_trans hsplit2 (Z.eq_add (Z.eq_refl Qm) hlin)) hcst))
    -- Combine IH + hslice and match `(m + 1 - 2) * (Qm + ym^2) + (Sm + ym)^2`
    have hlhs := Z.eq_add ih hslice
    have hnm1 : Z.eq (Z.sub (Z.ofNat (m + 1)) (Z.ofNat 2))
                     (Z.add (Z.sub (Z.ofNat m) (Z.ofNat 2)) (Z.ofNat 1)) := rfl
    have hQm1 : Z.eq (Z.mul (Z.sub (Z.ofNat (m + 1)) (Z.ofNat 2)) (Z.add Qm (Z.sq ym)))
                     (Z.add (Z.add (Z.mul (Z.sub (Z.ofNat m) (Z.ofNat 2)) Qm) Qm)
                            (Z.sub (Z.mul (Z.ofNat m) (Z.sq ym)) (Z.sq ym))) := by
      have d1 := Z.mul_add (Z.sub (Z.ofNat (m + 1)) (Z.ofNat 2)) Qm (Z.sq ym)
      have pA := Z.eq_trans (Z.eq_mul_right Qm hnm1)
        (Z.eq_trans (Z.add_mul (Z.sub (Z.ofNat m) (Z.ofNat 2)) (Z.ofNat 1) Qm)
                    (Z.eq_add (Z.eq_refl _) (Z.one_mul Qm)))
      have hsub1 : Z.eq (Z.sub (Z.ofNat (m + 1)) (Z.ofNat 2)) (Z.sub (Z.ofNat m) (Z.ofNat 1)) := rfl
      have pB := Z.eq_trans (Z.eq_mul_right (Z.sq ym) hsub1)
        (Z.eq_trans (Z.sub_mul (Z.ofNat m) (Z.ofNat 1) (Z.sq ym))
                    (Z.eq_sub (Z.eq_refl _) (Z.one_mul (Z.sq ym))))
      exact Z.eq_trans d1 (Z.eq_add pA pB)
    have hSm1 : Z.eq (Z.sq (Z.add Sm ym))
                     (Z.add (Z.add (Z.sq Sm) (Z.mul (Z.mul (Z.ofNat 2) ym) Sm)) (Z.sq ym)) := by
      have c2 : Z.eq (Z.mul (Z.ofNat 2) (Z.mul Sm ym)) (Z.mul (Z.mul (Z.ofNat 2) ym) Sm) :=
        Z.eq_trans (Z.eq_mul_left (Z.ofNat 2) (Z.mul_comm Sm ym))
          (Z.eq_symm (Z.mul_assoc (Z.ofNat 2) ym Sm))
      exact Z.eq_trans (Z.sq_add Sm ym) (Z.eq_add (Z.eq_add (Z.eq_refl _) c2) (Z.eq_refl _))
    -- Rearrange RHS `(hQm1) + (hSm1)` to match `hlhs`:
    -- `((m-2)*Qm + Sm^2) + ((Qm + 2*ym*Sm) + m*ym^2)`
    have hrhs1 := Z.eq_add hQm1 hSm1
    let A := Z.mul (Z.sub (Z.ofNat m) (Z.ofNat 2)) Qm
    let B := Z.mul (Z.ofNat m) (Z.sq ym)
    let C := Z.sq ym
    let D := Z.sq Sm
    let E := Z.mul (Z.mul (Z.ofNat 2) ym) Sm
    have hrearr : Z.eq
        (Z.add (Z.add (Z.add A Qm) (Z.sub B C)) (Z.add (Z.add D E) C))
        (Z.add (Z.add A D) (Z.add (Z.add Qm E) B)) := by
      have r1 := Z.add4_swap (Z.add A Qm) (Z.sub B C) (Z.add D E) C
      have r2 := Z.eq_add (Z.add4_swap A Qm D E) (Z.sub_add_cancel B C)
      exact Z.eq_trans r1 (Z.eq_trans r2 (Z.add_assoc (Z.add A D) (Z.add Qm E) B))
    exact Z.eq_trans hlhs (Z.eq_symm (Z.eq_trans hrhs1 hrearr))

/-! ## Theorem 5: Master All-`n` Two-Stiffness Sum-of-Squares Schur-Complement Theorem -/

def alphaCoeff (n : Nat) (k1 k2 : Z) : Z :=
  Z.add (Z.mul (Z.sub (Z.ofNat n) (Z.ofNat 2)) k1) (Z.mul (Z.ofNat 2) k2)

def betaCoeff (n : Nat) (k1 k2 : Z) : Z :=
  Z.add (Z.mul (Z.sub (Z.ofNat n) (Z.ofNat 1)) k1) k2

def yStarScaled (n : Nat) (k1 k2 : Z) (e : Nat → Z) (i : Nat) : Z :=
  Z.sub (Z.mul (Z.mul (Z.ofNat 2) k2) (Z.mul (betaCoeff n k1 k2) (e i)))
        (Z.mul (Z.mul k1 k2) (sumRange n e))

def deltaResidual (n : Nat) (k1 k2 : Z) (e y : Nat → Z) (i : Nat) : Z :=
  Z.sub (Z.mul (Z.mul (alphaCoeff n k1 k2) (betaCoeff n k1 k2)) (y i))
        (yStarScaled n k1 k2 e i)

def axialEnergy (n : Nat) (k1 k2 : Z) (e y : Nat → Z) : Z :=
  Z.add (Z.mul k1 (sumPairs n (fun i j => Z.sq (Z.add (y i) (y j)))))
        (Z.mul (Z.ofNat 2) (Z.mul k2 (sumRange n (fun i => Z.sq (Z.sub (e i) (y i))))))

def minEnergyScaled (n : Nat) (k1 k2 : Z) (e : Nat → Z) : Z :=
  let beta := betaCoeff n k1 k2
  let Se := sumRange n e
  Z.add
    (Z.mul (Z.mul (Z.mul (Z.ofNat 2) (Z.sub (Z.ofNat n) (Z.ofNat 2))) (Z.mul k1 k2))
           (Z.mul beta (sumRange n (fun i => Z.sq (e i)))))
    (Z.mul (Z.mul (Z.ofNat 2) (Z.mul k1 (Z.sq k2))) (Z.sq Se))

def hessQuad (n : Nat) (alpha k1 : Z) (v : Nat → Z) : Z :=
  Z.add (Z.mul alpha (sumRange n (fun i => Z.sq (v i))))
        (Z.mul k1 (Z.sq (sumRange n v)))

private def hessBilin (n : Nat) (alpha k1 : Z) (u v : Nat → Z) : Z :=
  Z.add (Z.mul alpha (sumRange n (fun i => Z.mul (u i) (v i))))
        (Z.mul k1 (Z.mul (sumRange n u) (sumRange n v)))

private theorem two_beta_sub_n_k1 (n : Nat) (k1 k2 : Z) :
    Z.eq (Z.sub (Z.mul (Z.ofNat 2) (betaCoeff n k1 k2)) (Z.mul (Z.ofNat n) k1))
         (alphaCoeff n k1 k2) := by
  unfold betaCoeff alphaCoeff
  have h2b : Z.eq (Z.mul (Z.ofNat 2) (Z.add (Z.mul (Z.sub (Z.ofNat n) (Z.ofNat 1)) k1) k2))
                  (Z.add (Z.mul (Z.mul (Z.ofNat 2) (Z.sub (Z.ofNat n) (Z.ofNat 1))) k1)
                         (Z.mul (Z.ofNat 2) k2)) :=
    Z.eq_trans (Z.mul_add (Z.ofNat 2) _ k2)
      (Z.eq_add (Z.eq_symm (Z.mul_assoc (Z.ofNat 2) _ k1)) (Z.eq_refl _))
  have hcoef : Z.eq (Z.sub (Z.mul (Z.ofNat 2) (Z.sub (Z.ofNat n) (Z.ofNat 1))) (Z.ofNat n))
                    (Z.sub (Z.ofNat n) (Z.ofNat 2)) := by
    show 2 * n + 2 = n + ((2 + 0 * n) + n)
    have hz : 2 + 0 * n = 2 := by rw [Nat.zero_mul]
    have h2n : 2 * n = n + n := by
      show (1 + 1) * n = n + n
      rw [nat_add_mul, Nat.one_mul]
    rw [hz]
    exact Eq.trans (congrArg (· + 2) h2n)
      (Eq.trans (Nat.add_assoc n n 2) (congrArg (n + ·) (Nat.add_comm n 2)))
  have hswap : Z.eq
      (Z.sub (Z.add (Z.mul (Z.mul (Z.ofNat 2) (Z.sub (Z.ofNat n) (Z.ofNat 1))) k1)
                    (Z.mul (Z.ofNat 2) k2))
             (Z.mul (Z.ofNat n) k1))
      (Z.add (Z.sub (Z.mul (Z.mul (Z.ofNat 2) (Z.sub (Z.ofNat n) (Z.ofNat 1))) k1)
                    (Z.mul (Z.ofNat n) k1))
             (Z.mul (Z.ofNat 2) k2)) := by
    let X := Z.mul (Z.mul (Z.ofNat 2) (Z.sub (Z.ofNat n) (Z.ofNat 1))) k1
    let Y := Z.mul (Z.ofNat 2) k2
    let W := Z.neg (Z.mul (Z.ofNat n) k1)
    exact Z.eq_trans (Z.add_assoc X Y W)
      (Z.eq_trans (Z.eq_add (Z.eq_refl X) (Z.add_comm Y W))
                  (Z.eq_symm (Z.add_assoc X W Y)))
  exact Z.eq_trans (Z.eq_sub h2b (Z.eq_refl _))
    (Z.eq_trans hswap
      (Z.eq_add (Z.eq_trans (Z.eq_symm (Z.sub_mul _ (Z.ofNat n) k1))
                            (Z.eq_mul_right k1 hcoef))
                (Z.eq_refl _)))

private theorem sum_yStarScaled (n : Nat) (k1 k2 : Z) (e : Nat → Z) :
    Z.eq (sumRange n (yStarScaled n k1 k2 e))
         (Z.mul (Z.mul (alphaCoeff n k1 k2) k2) (sumRange n e)) := by
  let beta := betaCoeff n k1 k2
  let Se := sumRange n e
  have hsub := sumRange_sub n
    (fun i => Z.mul (Z.mul (Z.mul (Z.ofNat 2) k2) beta) (e i))
    (fun _ => Z.mul (Z.mul k1 k2) Se)
  have hcongr : Z.eq (sumRange n (yStarScaled n k1 k2 e))
      (sumRange n (fun i => Z.sub (Z.mul (Z.mul (Z.mul (Z.ofNat 2) k2) beta) (e i))
                                  (Z.mul (Z.mul k1 k2) Se))) :=
    sumRange_congr fun i _ =>
      Z.eq_sub (Z.eq_symm (Z.mul_assoc (Z.mul (Z.ofNat 2) k2) beta (e i))) (Z.eq_refl _)
  have h1 := sumRange_mul_left n (Z.mul (Z.mul (Z.ofNat 2) k2) beta) e
  have h2 := sumRange_const n (Z.mul (Z.mul k1 k2) Se)
  -- `((2*k2)*beta)*Se - n*((k1*k2)*Se) = ((2*beta - n*k1)*k2)*Se = (alpha*k2)*Se`
  have hA : Z.eq (Z.mul (Z.mul (Z.ofNat 2) k2) beta) (Z.mul (Z.mul (Z.ofNat 2) beta) k2) :=
    Z.eq_trans (Z.mul_assoc (Z.ofNat 2) k2 beta)
      (Z.eq_trans (Z.eq_mul_left (Z.ofNat 2) (Z.mul_comm k2 beta))
                  (Z.eq_symm (Z.mul_assoc (Z.ofNat 2) beta k2)))
  have hB : Z.eq (Z.mul (Z.ofNat n) (Z.mul (Z.mul k1 k2) Se))
                 (Z.mul (Z.mul (Z.mul (Z.ofNat n) k1) k2) Se) := by
    have s1 := Z.eq_symm (Z.mul_assoc (Z.ofNat n) (Z.mul k1 k2) Se)
    have s2 := Z.eq_mul_right Se (Z.eq_symm (Z.mul_assoc (Z.ofNat n) k1 k2))
    exact Z.eq_trans s1 s2
  have hdiff : Z.eq
      (Z.sub (Z.mul (Z.mul (Z.mul (Z.ofNat 2) beta) k2) Se)
             (Z.mul (Z.mul (Z.mul (Z.ofNat n) k1) k2) Se))
      (Z.mul (Z.mul (alphaCoeff n k1 k2) k2) Se) :=
    Z.eq_trans (Z.eq_symm (Z.sub_mul _ _ Se))
      (Z.eq_mul_right Se
        (Z.eq_trans (Z.eq_symm (Z.sub_mul (Z.mul (Z.ofNat 2) beta) (Z.mul (Z.ofNat n) k1) k2))
                    (Z.eq_mul_right k2 (two_beta_sub_n_k1 n k1 k2))))
  exact Z.eq_trans hcongr
    (Z.eq_trans hsub
      (Z.eq_trans (Z.eq_sub (Z.eq_trans h1 (Z.eq_mul_right Se hA)) (Z.eq_trans h2 hB)) hdiff))

private theorem hessBilin_yStar_left (n : Nat) (k1 k2 : Z) (e w : Nat → Z) :
    let alpha := alphaCoeff n k1 k2
    let beta := betaCoeff n k1 k2
    Z.eq (hessBilin n alpha k1 (yStarScaled n k1 k2 e) w)
         (Z.mul (Z.mul (Z.mul (Z.ofNat 2) alpha) (Z.mul beta k2))
                (sumRange n (fun i => Z.mul (e i) (w i)))) := by
  intro alpha beta
  unfold hessBilin
  let Se := sumRange n e
  let Sw := sumRange n w
  let yS := yStarScaled n k1 k2 e
  have hSyS := sum_yStarScaled n k1 k2 e
  -- `k1 * (SyS * Sw) = (k1 * ((alpha * k2) * Se)) * Sw = sum_i ((k1 * ((alpha * k2) * Se)) * w_i)`
  have hterm2 : Z.eq (Z.mul k1 (Z.mul (sumRange n yS) Sw))
      (sumRange n (fun i => Z.mul (Z.mul alpha (Z.mul (Z.mul k1 k2) Se)) (w i))) := by
    let C := Z.mul alpha (Z.mul (Z.mul k1 k2) Se)
    have hc : Z.eq (Z.mul k1 (Z.mul (Z.mul alpha k2) Se)) C := by
      have s2 := Z.eq_mul_right Se (Z.eq_trans (Z.mul_comm k1 (Z.mul alpha k2))
        (Z.eq_trans (Z.mul_assoc alpha k2 k1) (Z.eq_mul_left alpha (Z.mul_comm k2 k1))))
      exact Z.eq_trans (Z.eq_symm (Z.mul_assoc k1 (Z.mul alpha k2) Se))
        (Z.eq_trans s2 (Z.mul_assoc alpha (Z.mul k1 k2) Se))
    exact Z.eq_trans (Z.eq_mul_left k1 (Z.eq_mul_right Sw hSyS))
      (Z.eq_trans (Z.eq_symm (Z.mul_assoc k1 (Z.mul (Z.mul alpha k2) Se) Sw))
        (Z.eq_trans (Z.eq_mul_right Sw hc) (Z.eq_symm (sumRange_mul_left n C w))))
  have hterm1 : Z.eq (Z.mul alpha (sumRange n (fun i => Z.mul (yS i) (w i))))
      (sumRange n (fun i => Z.mul (Z.mul alpha (yS i)) (w i))) :=
    Z.eq_trans (Z.eq_symm (sumRange_mul_left n alpha (fun i => Z.mul (yS i) (w i))))
      (sumRange_congr fun i _ => Z.eq_symm (Z.mul_assoc alpha (yS i) (w i)))
  have hpt : ∀ i, i < n →
      Z.eq (Z.add (Z.mul (Z.mul alpha (yS i)) (w i))
                  (Z.mul (Z.mul alpha (Z.mul (Z.mul k1 k2) Se)) (w i)))
           (Z.mul (Z.mul (Z.mul (Z.ofNat 2) alpha) (Z.mul beta k2)) (Z.mul (e i) (w i))) := by
    intro i _
    let K := Z.mul (Z.mul k1 k2) Se
    let M := Z.mul (Z.mul (Z.ofNat 2) k2) (Z.mul beta (e i))
    have hcancel : Z.eq (Z.add (Z.mul alpha (Z.sub M K)) (Z.mul alpha K)) (Z.mul alpha M) :=
      Z.eq_trans (Z.eq_add (Z.mul_sub alpha M K) (Z.eq_refl _)) (Z.sub_add_cancel (Z.mul alpha M) (Z.mul alpha K))
    have hcoeff : Z.eq (Z.mul alpha M)
        (Z.mul (Z.mul (Z.mul (Z.ofNat 2) alpha) (Z.mul beta k2)) (e i)) := by
      -- `alpha * ((2 * k2) * (beta * e_i)) = ((2 * alpha) * (beta * k2)) * e_i`
      have s1 := Z.eq_symm (Z.mul_assoc (Z.mul (Z.ofNat 2) k2) beta (e i))
      have s2 := Z.eq_mul_left alpha s1
      have s3 := Z.eq_symm (Z.mul_assoc alpha (Z.mul (Z.mul (Z.ofNat 2) k2) beta) (e i))
      have s4 : Z.eq (Z.mul alpha (Z.mul (Z.mul (Z.ofNat 2) k2) beta))
                     (Z.mul (Z.mul (Z.ofNat 2) alpha) (Z.mul beta k2)) := by
        have a1 := Z.eq_mul_left alpha (Z.eq_trans (Z.mul_assoc (Z.ofNat 2) k2 beta)
          (Z.eq_mul_left (Z.ofNat 2) (Z.mul_comm k2 beta)))
        have a2 := Z.mul_left_comm alpha (Z.ofNat 2) (Z.mul beta k2)
        have a3 := Z.eq_symm (Z.mul_assoc (Z.ofNat 2) alpha (Z.mul beta k2))
        exact Z.eq_trans a1 (Z.eq_trans a2 a3)
      exact Z.eq_trans s2 (Z.eq_trans s3 (Z.eq_mul_right (e i) s4))
    exact Z.eq_trans (Z.eq_symm (Z.add_mul (Z.mul alpha (yS i)) (Z.mul alpha K) (w i)))
      (Z.eq_trans (Z.eq_mul_right (w i) (Z.eq_trans hcancel hcoeff))
                  (Z.mul_assoc (Z.mul (Z.mul (Z.ofNat 2) alpha) (Z.mul beta k2)) (e i) (w i)))
  exact Z.eq_trans (Z.eq_add hterm1 hterm2)
    (Z.eq_trans (Z.eq_symm (sumRange_add n _ _))
      (Z.eq_trans (sumRange_congr hpt)
                  (sumRange_mul_left n (Z.mul (Z.mul (Z.ofNat 2) alpha) (Z.mul beta k2))
                                    (fun i => Z.mul (e i) (w i)))))

private theorem hessQuad_add (n : Nat) (alpha k1 : Z) (u d : Nat → Z) :
    Z.eq (hessQuad n alpha k1 (fun i => Z.add (u i) (d i)))
         (Z.add (Z.add (hessQuad n alpha k1 u) (Z.mul (Z.ofNat 2) (hessBilin n alpha k1 u d)))
                (hessQuad n alpha k1 d)) := by
  unfold hessQuad hessBilin
  have h1 : Z.eq (sumRange n (fun i => Z.sq (Z.add (u i) (d i))))
      (Z.add (Z.add (sumRange n (fun i => Z.sq (u i)))
                    (Z.mul (Z.ofNat 2) (sumRange n (fun i => Z.mul (u i) (d i)))))
             (sumRange n (fun i => Z.sq (d i)))) := by
    have c1 := sumRange_congr (n := n)
      (f := fun i => Z.sq (Z.add (u i) (d i)))
      (g := fun i => Z.add (Z.add (Z.sq (u i)) (Z.mul (Z.ofNat 2) (Z.mul (u i) (d i)))) (Z.sq (d i)))
      (fun i _ => Z.sq_add (u i) (d i))
    have c2 := sumRange_add n (fun i => Z.add (Z.sq (u i)) (Z.mul (Z.ofNat 2) (Z.mul (u i) (d i))))
                              (fun i => Z.sq (d i))
    have c3 := sumRange_add n (fun i => Z.sq (u i)) (fun i => Z.mul (Z.ofNat 2) (Z.mul (u i) (d i)))
    have c4 := sumRange_mul_left n (Z.ofNat 2) (fun i => Z.mul (u i) (d i))
    exact Z.eq_trans c1 (Z.eq_trans c2 (Z.eq_add (Z.eq_trans c3 (Z.eq_add (Z.eq_refl _) c4)) (Z.eq_refl _)))
  have h2 : Z.eq (Z.sq (sumRange n (fun i => Z.add (u i) (d i))))
      (Z.add (Z.add (Z.sq (sumRange n u))
                    (Z.mul (Z.ofNat 2) (Z.mul (sumRange n u) (sumRange n d))))
             (Z.sq (sumRange n d))) :=
    Z.eq_trans (Z.eq_sq (sumRange_add n u d)) (Z.sq_add (sumRange n u) (sumRange n d))
  let U1 := Z.mul alpha (sumRange n (fun i => Z.sq (u i)))
  let M1 := Z.mul alpha (Z.mul (Z.ofNat 2) (sumRange n (fun i => Z.mul (u i) (d i))))
  let D1 := Z.mul alpha (sumRange n (fun i => Z.sq (d i)))
  let U2 := Z.mul k1 (Z.sq (sumRange n u))
  let M2 := Z.mul k1 (Z.mul (Z.ofNat 2) (Z.mul (sumRange n u) (sumRange n d)))
  let D2 := Z.mul k1 (Z.sq (sumRange n d))
  have dA : Z.eq (Z.mul alpha (sumRange n (fun i => Z.sq (Z.add (u i) (d i)))))
                 (Z.add (Z.add U1 M1) D1) :=
    Z.eq_trans (Z.eq_mul_left alpha h1)
      (Z.eq_trans (Z.mul_add alpha _ _) (Z.eq_add (Z.mul_add alpha _ _) (Z.eq_refl _)))
  have dB : Z.eq (Z.mul k1 (Z.sq (sumRange n (fun i => Z.add (u i) (d i)))))
                 (Z.add (Z.add U2 M2) D2) :=
    Z.eq_trans (Z.eq_mul_left k1 h2)
      (Z.eq_trans (Z.mul_add k1 _ _) (Z.eq_add (Z.mul_add k1 _ _) (Z.eq_refl _)))
  have hmid : Z.eq (Z.add M1 M2)
      (Z.mul (Z.ofNat 2)
        (Z.add (Z.mul alpha (sumRange n (fun i => Z.mul (u i) (d i))))
               (Z.mul k1 (Z.mul (sumRange n u) (sumRange n d))))) :=
    Z.eq_trans (Z.eq_add (Z.mul_left_comm alpha (Z.ofNat 2) _) (Z.mul_left_comm k1 (Z.ofNat 2) _))
      (Z.eq_symm (Z.mul_add (Z.ofNat 2) _ _))
  exact Z.eq_trans (Z.eq_add dA dB)
    (Z.eq_trans (Z.add4_swap (Z.add U1 M1) D1 (Z.add U2 M2) D2)
      (Z.eq_add (Z.eq_trans (Z.add4_swap U1 M1 U2 M2) (Z.eq_add (Z.eq_refl _) hmid)) (Z.eq_refl _)))

/-- **Master All-Dimension Two-Stiffness Schur-Complement Sum-of-Squares Identity:**
    For every dimension `n : Nat`, any bar stiffnesses `k1 k2 : Z`, any axial strain vector `e`,
    and any internal breathing displacement `y`:
    `(alpha*beta)^2 * E_axial(n, k1, k2, e, y) =
       (alpha*beta) * E_minScaled(n, k1, k2, e) + alpha * sum_i delta_i^2 + k1 * (sum_i delta_i)^2`. -/
theorem master_all_n_schur_sos_identity (n : Nat) (k1 k2 : Z) (e y : Nat → Z) :
    let alpha := alphaCoeff n k1 k2
    let beta := betaCoeff n k1 k2
    let ab := Z.mul alpha beta
    Z.eq (Z.mul (Z.sq ab) (axialEnergy n k1 k2 e y))
         (Z.add (Z.mul ab (minEnergyScaled n k1 k2 e))
                (hessQuad n alpha k1 (deltaResidual n k1 k2 e y))) := by
  intro alpha beta ab
  let Qe := sumRange n (fun i => Z.sq (e i))
  let Qy := sumRange n (fun i => Z.sq (y i))
  let Pey := sumRange n (fun i => Z.mul (e i) (y i))
  let Se := sumRange n e
  let Sy := sumRange n y
  let yS := yStarScaled n k1 k2 e
  let del := deltaResidual n k1 k2 e y
  let Y := fun i => Z.mul ab (y i)

  -- Step 1: Rewrite `axialEnergy` via `pair_sum_squares_all_n` into `hessQuad(y) - 4*k2*Pey + 2*k2*Qe`
  have hax : Z.eq (axialEnergy n k1 k2 e y)
      (Z.add (Z.sub (hessQuad n alpha k1 y) (Z.mul (Z.mul (Z.ofNat 4) k2) Pey))
             (Z.mul (Z.mul (Z.ofNat 2) k2) Qe)) := by
    unfold axialEnergy hessQuad
    have hp := Z.eq_mul_left k1 (pair_sum_squares_all_n n y)
    have hp2 : Z.eq (Z.mul k1 (Z.add (Z.mul (Z.sub (Z.ofNat n) (Z.ofNat 2)) Qy) (Z.sq Sy)))
                    (Z.add (Z.mul (Z.mul (Z.sub (Z.ofNat n) (Z.ofNat 2)) k1) Qy) (Z.mul k1 (Z.sq Sy))) :=
      Z.eq_trans (Z.mul_add k1 _ _)
        (Z.eq_add (Z.eq_trans (Z.eq_symm (Z.mul_assoc k1 _ Qy))
                              (Z.eq_mul_right Qy (Z.mul_comm k1 _)))
                  (Z.eq_refl _))
    have hcr : Z.eq (sumRange n (fun i => Z.sq (Z.sub (e i) (y i))))
                    (Z.add (Z.sub Qe (Z.mul (Z.ofNat 2) Pey)) Qy) := by
      have c1 := sumRange_congr (n := n)
        (f := fun i => Z.sq (Z.sub (e i) (y i)))
        (g := fun i => Z.add (Z.sub (Z.sq (e i)) (Z.mul (Z.ofNat 2) (Z.mul (e i) (y i)))) (Z.sq (y i)))
        (fun i _ => Z.sq_sub (e i) (y i))
      have c2 := sumRange_add n (fun i => Z.sub (Z.sq (e i)) (Z.mul (Z.ofNat 2) (Z.mul (e i) (y i))))
                                (fun i => Z.sq (y i))
      have c3 := sumRange_sub n (fun i => Z.sq (e i)) (fun i => Z.mul (Z.ofNat 2) (Z.mul (e i) (y i)))
      have c4 := sumRange_mul_left n (Z.ofNat 2) (fun i => Z.mul (e i) (y i))
      exact Z.eq_trans c1 (Z.eq_trans c2 (Z.eq_add (Z.eq_trans c3 (Z.eq_sub (Z.eq_refl _) c4)) (Z.eq_refl _)))
    let k22 := Z.mul (Z.ofNat 2) k2
    have hcr2 : Z.eq (Z.mul (Z.ofNat 2) (Z.mul k2 (sumRange n (fun i => Z.sq (Z.sub (e i) (y i))))))
                     (Z.add (Z.sub (Z.mul k22 Qe) (Z.mul (Z.mul (Z.ofNat 4) k2) Pey)) (Z.mul k22 Qy)) := by
      have m1 := Z.eq_trans (Z.eq_symm (Z.mul_assoc (Z.ofNat 2) k2 _)) (Z.eq_mul_left k22 hcr)
      have m2 := Z.mul_add k22 (Z.sub Qe (Z.mul (Z.ofNat 2) Pey)) Qy
      have m3 := Z.mul_sub k22 Qe (Z.mul (Z.ofNat 2) Pey)
      have m4 : Z.eq (Z.mul k22 (Z.mul (Z.ofNat 2) Pey)) (Z.mul (Z.mul (Z.ofNat 4) k2) Pey) := by
        have f1 := Z.eq_symm (Z.mul_assoc k22 (Z.ofNat 2) Pey)
        have f2 : Z.eq (Z.mul (Z.mul (Z.ofNat 2) k2) (Z.ofNat 2)) (Z.mul (Z.ofNat 4) k2) := by
          have g1 := Z.mul_comm (Z.mul (Z.ofNat 2) k2) (Z.ofNat 2)
          have g2 := Z.eq_symm (Z.mul_assoc (Z.ofNat 2) (Z.ofNat 2) k2)
          have g3 : Z.eq (Z.mul (Z.ofNat 2) (Z.ofNat 2)) (Z.ofNat 4) := rfl
          exact Z.eq_trans g1 (Z.eq_trans g2 (Z.eq_mul_right k2 g3))
        exact Z.eq_trans f1 (Z.eq_mul_right Pey f2)
      exact Z.eq_trans m1 (Z.eq_trans m2 (Z.eq_add (Z.eq_trans m3 (Z.eq_sub (Z.eq_refl _) m4)) (Z.eq_refl _)))
    -- Combine `(n-2)*k1*Qy + k1*Sy^2 + ((2*k2*Qe - 4*k2*Pey) + 2*k2*Qy)`
    let N1 := Z.mul (Z.mul (Z.sub (Z.ofNat n) (Z.ofNat 2)) k1) Qy
    let N2 := Z.mul k1 (Z.sq Sy)
    let N3 := Z.mul k22 Qe
    let N4 := Z.neg (Z.mul (Z.mul (Z.ofNat 4) k2) Pey)
    let N5 := Z.mul k22 Qy
    have halphaQy : Z.eq (Z.add N1 N5) (Z.mul alpha Qy) :=
      Z.eq_symm (Z.add_mul (Z.mul (Z.sub (Z.ofNat n) (Z.ofNat 2)) k1) k22 Qy)
    have hre : Z.eq (Z.add (Z.add N1 N2) (Z.add (Z.add N3 N4) N5))
                    (Z.add (Z.add (Z.add (Z.mul alpha Qy) N2) N4) N3) := by
      have r1 := Z.eq_add (Z.eq_refl (Z.add N1 N2)) (Z.add_comm (Z.add N3 N4) N5)
      have r2 := Z.add4_swap N1 N2 N5 (Z.add N3 N4)
      have r3 := Z.eq_add halphaQy (Z.add_comm N2 (Z.add N3 N4))
      have r4 := Z.eq_add (Z.eq_refl (Z.mul alpha Qy)) (Z.eq_add (Z.add_comm N3 N4) (Z.eq_refl N2))
      have r5 := Z.eq_add (Z.eq_refl (Z.mul alpha Qy)) (Z.add_assoc N4 N3 N2)
      have r6 := Z.eq_add (Z.eq_refl (Z.mul alpha Qy)) (Z.eq_add (Z.eq_refl N4) (Z.add_comm N3 N2))
      have r7 := Z.eq_add (Z.eq_refl (Z.mul alpha Qy)) (Z.eq_symm (Z.add_assoc N4 N2 N3))
      have r8 := Z.eq_symm (Z.add_assoc (Z.mul alpha Qy) (Z.add N4 N2) N3)
      have r9 := Z.eq_add (Z.eq_trans (Z.eq_add (Z.eq_refl _) (Z.add_comm N4 N2))
                                      (Z.eq_symm (Z.add_assoc (Z.mul alpha Qy) N2 N4)))
                          (Z.eq_refl N3)
      exact Z.eq_trans r1 (Z.eq_trans r2 (Z.eq_trans r3 (Z.eq_trans r4
        (Z.eq_trans r5 (Z.eq_trans r6 (Z.eq_trans r7 (Z.eq_trans r8 r9)))))))
    exact Z.eq_trans (Z.eq_add (Z.eq_trans hp hp2) hcr2) hre

  -- Step 2: Scale `hessQuad n alpha k1 y` by `ab^2`: `ab^2 * hessQuad(y) = hessQuad(Y)`
  have hQscale : Z.eq (Z.mul (Z.sq ab) (hessQuad n alpha k1 y)) (hessQuad n alpha k1 Y) := by
    unfold hessQuad
    have hsqY : ∀ z : Z, Z.eq (Z.mul (Z.sq ab) (Z.sq z)) (Z.sq (Z.mul ab z)) := fun z =>
      Z.mul_four_swap ab ab z z
    have p1 : Z.eq (Z.mul (Z.sq ab) (Z.mul alpha Qy))
                   (Z.mul alpha (sumRange n (fun i => Z.sq (Y i)))) :=
      Z.eq_trans (Z.mul_left_comm (Z.sq ab) alpha Qy)
        (Z.eq_mul_left alpha
          (Z.eq_trans (Z.eq_symm (sumRange_mul_left n (Z.sq ab) (fun i => Z.sq (y i))))
                      (sumRange_congr fun i _ => hsqY (y i))))
    have p2 : Z.eq (Z.mul (Z.sq ab) (Z.mul k1 (Z.sq Sy)))
                   (Z.mul k1 (Z.sq (sumRange n Y))) :=
      Z.eq_trans (Z.mul_left_comm (Z.sq ab) k1 (Z.sq Sy))
        (Z.eq_mul_left k1 (Z.eq_trans (hsqY Sy) (Z.eq_sq (Z.eq_symm (sumRange_mul_left n ab y)))))
    exact Z.eq_trans (Z.mul_add (Z.sq ab) _ _) (Z.eq_add p1 p2)

  -- Step 3: Expand `hessQuad(Y) = hessQuad(yS + del)` via `hessQuad_add` and `hessBilin_yStar_left`
  have hYdecomp : Z.eq (hessQuad n alpha k1 Y) (hessQuad n alpha k1 (fun i => Z.add (yS i) (del i))) := by
    unfold hessQuad
    have hptY : ∀ i, i < n → Z.eq (Y i) (Z.add (yS i) (del i)) := fun i _ =>
      Z.eq_symm (Z.eq_trans (Z.add_comm (yS i) (del i)) (Z.sub_add_cancel (Y i) (yS i)))
    exact Z.eq_add (Z.eq_mul_left alpha (sumRange_congr fun i hi => Z.eq_sq (hptY i hi)))
                   (Z.eq_mul_left k1 (Z.eq_sq (sumRange_congr hptY)))
  let C2abk := Z.mul (Z.mul (Z.ofNat 2) alpha) (Z.mul beta k2)
  have hCeq : Z.eq C2abk (Z.mul (Z.ofNat 2) (Z.mul ab k2)) := by
    have s1 := Z.mul_assoc (Z.ofNat 2) alpha (Z.mul beta k2)
    have s2 := Z.eq_mul_left (Z.ofNat 2) (Z.eq_symm (Z.mul_assoc alpha beta k2))
    exact Z.eq_trans s1 s2
  have hQyS : Z.eq (hessQuad n alpha k1 yS)
                   (Z.mul (Z.mul (Z.ofNat 2) (Z.mul ab k2)) (sumRange n (fun i => Z.mul (e i) (yS i)))) :=
    Z.eq_trans (hessBilin_yStar_left n k1 k2 e yS) (Z.eq_mul_right _ hCeq)
  have hBySdel : Z.eq (Z.mul (Z.ofNat 2) (hessBilin n alpha k1 yS del))
      (Z.sub (Z.mul (Z.sq ab) (Z.mul (Z.mul (Z.ofNat 4) k2) Pey))
             (Z.mul (Z.mul (Z.ofNat 4) (Z.mul ab k2)) (sumRange n (fun i => Z.mul (e i) (yS i))))) := by
    let Pedel := sumRange n (fun i => Z.mul (e i) (del i))
    have b1 : Z.eq (Z.mul (Z.ofNat 2) (hessBilin n alpha k1 yS del))
                   (Z.mul (Z.ofNat 2) (Z.mul (Z.mul (Z.ofNat 2) (Z.mul ab k2)) Pedel)) :=
      Z.eq_mul_left (Z.ofNat 2)
        (Z.eq_trans (hessBilin_yStar_left n k1 k2 e del) (Z.eq_mul_right Pedel hCeq))
    have b2 : Z.eq (Z.mul (Z.ofNat 2) (Z.mul (Z.ofNat 2) (Z.mul ab k2)))
                   (Z.mul (Z.ofNat 4) (Z.mul ab k2)) :=
      Z.eq_symm (Z.mul_assoc (Z.ofNat 2) (Z.ofNat 2) (Z.mul ab k2))
    have b3 : Z.eq (Z.mul (Z.ofNat 2) (Z.mul (Z.mul (Z.ofNat 2) (Z.mul ab k2)) Pedel))
                   (Z.mul (Z.mul (Z.ofNat 4) (Z.mul ab k2)) Pedel) :=
      Z.eq_trans (Z.eq_symm (Z.mul_assoc (Z.ofNat 2) (Z.mul (Z.ofNat 2) (Z.mul ab k2)) Pedel))
                 (Z.eq_mul_right Pedel b2)
    have b4 : Z.eq (sumRange n (fun i => Z.mul (e i) (del i)))
                   (Z.sub (Z.mul ab Pey) (sumRange n (fun i => Z.mul (e i) (yS i)))) := by
      have d1 := sumRange_congr (n := n)
        (f := fun i => Z.mul (e i) (del i))
        (g := fun i => Z.sub (Z.mul ab (Z.mul (e i) (y i))) (Z.mul (e i) (yS i)))
        (fun i _ => Z.eq_trans (Z.mul_sub (e i) (Y i) (yS i))
          (Z.eq_sub (Z.mul_left_comm (e i) ab (y i)) (Z.eq_refl _)))
      exact Z.eq_trans d1 (Z.eq_trans (sumRange_sub n _ _)
        (Z.eq_sub (sumRange_mul_left n ab (fun i => Z.mul (e i) (y i))) (Z.eq_refl _)))
    have b5 : Z.eq (Z.mul (Z.mul (Z.ofNat 4) (Z.mul ab k2)) (Z.mul ab Pey))
                   (Z.mul (Z.sq ab) (Z.mul (Z.mul (Z.ofNat 4) k2) Pey)) := by
      -- `(4 * (ab * k2)) * (ab * Pey) = (ab * ab) * ((4 * k2) * Pey)`
      have x1 := Z.eq_mul_right (Z.mul ab Pey)
        (Z.eq_trans (Z.eq_symm (Z.mul_assoc (Z.ofNat 4) ab k2))
          (Z.eq_trans (Z.eq_mul_right k2 (Z.mul_comm (Z.ofNat 4) ab)) (Z.mul_assoc ab (Z.ofNat 4) k2)))
      have x2 := Z.mul_assoc ab (Z.mul (Z.ofNat 4) k2) (Z.mul ab Pey)
      have x3 := Z.eq_mul_left ab (Z.mul_left_comm (Z.mul (Z.ofNat 4) k2) ab Pey)
      have x4 := Z.eq_symm (Z.mul_assoc ab ab (Z.mul (Z.mul (Z.ofNat 4) k2) Pey))
      exact Z.eq_trans x1 (Z.eq_trans x2 (Z.eq_trans x3 x4))
    exact Z.eq_trans b1 (Z.eq_trans b3
      (Z.eq_trans (Z.eq_mul_left (Z.mul (Z.ofNat 4) (Z.mul ab k2)) b4)
        (Z.eq_trans (Z.mul_sub (Z.mul (Z.ofNat 4) (Z.mul ab k2)) _ _) (Z.eq_sub b5 (Z.eq_refl _)))))

  -- Step 4: Cancel `4 * ab^2 * k2 * Pey` and combine `2 * ab^2 * k2 * Qe - 2 * ab * k2 * sum(e_i * yS_i)`
  let PySe := sumRange n (fun i => Z.mul (e i) (yS i))
  let Tcross := Z.mul (Z.sq ab) (Z.mul (Z.mul (Z.ofNat 4) k2) Pey)
  let K2ab := Z.mul (Z.ofNat 2) (Z.mul ab k2)
  have h4eq22 : Z.eq (Z.mul (Z.ofNat 4) (Z.mul ab k2)) (Z.add K2ab K2ab) := by
    have h22 : Z.eq (Z.ofNat 4) (Z.mul (Z.ofNat 2) (Z.ofNat 2)) := rfl
    exact Z.eq_trans (Z.eq_mul_right (Z.mul ab k2) h22)
      (Z.eq_trans (Z.mul_assoc (Z.ofNat 2) (Z.ofNat 2) (Z.mul ab k2))
                  (Z.eq_symm (Z.add_self_eq_two_mul K2ab)))
  have hQplusB : Z.eq (Z.sub (Z.add (hessQuad n alpha k1 yS) (Z.mul (Z.ofNat 2) (hessBilin n alpha k1 yS del))) Tcross)
                      (Z.neg (Z.mul K2ab PySe)) := by
    have s1 := Z.eq_add hQyS (Z.eq_trans hBySdel (Z.eq_sub (Z.eq_refl Tcross)
      (Z.eq_trans (Z.eq_mul_right PySe h4eq22) (Z.add_mul K2ab K2ab PySe))))
    let P0 := Z.mul K2ab PySe
    -- `P0 + (Tcross - (P0 + P0)) - Tcross = -P0`
    have s2 : Z.eq (Z.sub (Z.add P0 (Z.sub Tcross (Z.add P0 P0))) Tcross) (Z.neg P0) := by
      have a1 : Z.eq (Z.sub Tcross (Z.add P0 P0)) (Z.add Tcross (Z.add (Z.neg P0) (Z.neg P0))) := rfl
      have a3 : Z.eq (Z.add P0 (Z.add Tcross (Z.add (Z.neg P0) (Z.neg P0))))
                     (Z.add (Z.neg P0) Tcross) := by
        let NN := Z.add (Z.neg P0) (Z.neg P0)
        have b1 := Z.eq_symm (Z.add_assoc P0 Tcross NN)
        have b2 := Z.eq_add (Z.add_comm P0 Tcross) (Z.eq_refl NN)
        have b3 := Z.add_assoc Tcross P0 NN
        have b4 := Z.eq_add (Z.eq_refl Tcross)
          (Z.eq_trans (Z.eq_symm (Z.add_assoc P0 (Z.neg P0) (Z.neg P0)))
            (Z.eq_trans (Z.eq_add (Z.add_neg_cancel P0) (Z.eq_refl (Z.neg P0))) (Z.zero_add (Z.neg P0))))
        exact Z.eq_trans b1 (Z.eq_trans b2 (Z.eq_trans b3 (Z.eq_trans b4 (Z.add_comm Tcross (Z.neg P0)))))
      exact Z.eq_trans (Z.eq_sub (Z.eq_trans (Z.eq_add (Z.eq_refl P0) a1) a3) (Z.eq_refl Tcross))
        (Z.add_sub_cancel (Z.neg P0) Tcross)
    exact Z.eq_trans (Z.eq_sub s1 (Z.eq_refl Tcross)) s2

  -- Step 5: Compute `2*ab^2*k2*Qe - 2*ab*k2*PySe = ab * minEnergyScaled`
  have hconst : Z.eq (Z.sub (Z.mul (Z.sq ab) (Z.mul (Z.mul (Z.ofNat 2) k2) Qe)) (Z.mul K2ab PySe))
                     (Z.mul ab (minEnergyScaled n k1 k2 e)) := by
    have p1 : Z.eq (Z.mul (Z.sq ab) (Z.mul (Z.mul (Z.ofNat 2) k2) Qe))
                   (Z.mul K2ab (Z.mul ab Qe)) := by
      -- `(ab * ab) * ((2 * k2) * Qe) = (2 * (ab * k2)) * (ab * Qe)`
      have x1 := Z.mul_assoc ab ab (Z.mul (Z.mul (Z.ofNat 2) k2) Qe)
      have x2 := Z.eq_mul_left ab (Z.eq_symm (Z.mul_assoc ab (Z.mul (Z.ofNat 2) k2) Qe))
      have x3 := Z.eq_mul_left ab (Z.eq_mul_right Qe
        (Z.eq_trans (Z.eq_symm (Z.mul_assoc ab (Z.ofNat 2) k2))
          (Z.eq_trans (Z.eq_mul_right k2 (Z.mul_comm ab (Z.ofNat 2))) (Z.mul_assoc (Z.ofNat 2) ab k2))))
      have x4 := Z.mul_left_comm ab K2ab Qe
      exact Z.eq_trans x1 (Z.eq_trans x2 (Z.eq_trans x3 x4))
    have p2 : Z.eq (Z.sub (Z.mul ab Qe) PySe)
        (Z.add (Z.mul (Z.mul (Z.sub (Z.ofNat n) (Z.ofNat 2)) k1) (Z.mul beta Qe))
               (Z.mul (Z.mul k1 k2) (Z.sq Se))) := by
      -- `ab * Qe - sum(e_i * (2*k2*beta*e_i - k1*k2*Se)) = ((alpha - 2*k2)*beta)*Qe + (k1*k2)*Se^2`
      have q1 : Z.eq PySe
          (Z.sub (Z.mul (Z.mul (Z.mul (Z.ofNat 2) k2) beta) Qe)
                 (Z.mul (Z.mul k1 k2) (Z.sq Se))) := by
        have r1 := sumRange_congr (n := n) (f := fun i => Z.mul (e i) (yS i))
          (g := fun i => Z.sub (Z.mul (Z.mul (Z.mul (Z.ofNat 2) k2) beta) (Z.sq (e i)))
                               (Z.mul (Z.mul (Z.mul k1 k2) Se) (e i)))
          (fun i _ => Z.eq_trans (Z.mul_sub (e i) _ _)
            (Z.eq_sub
              (Z.eq_trans (Z.mul_left_comm (e i) (Z.mul (Z.ofNat 2) k2) (Z.mul beta (e i)))
                (Z.eq_trans (Z.eq_mul_left (Z.mul (Z.ofNat 2) k2) (Z.mul_left_comm (e i) beta (e i)))
                            (Z.eq_symm (Z.mul_assoc (Z.mul (Z.ofNat 2) k2) beta (Z.sq (e i))))))
              (Z.mul_comm (e i) (Z.mul (Z.mul k1 k2) Se))))
        have r2 := sumRange_sub n
          (fun i => Z.mul (Z.mul (Z.mul (Z.ofNat 2) k2) beta) (Z.sq (e i)))
          (fun i => Z.mul (Z.mul (Z.mul k1 k2) Se) (e i))
        have r3 := sumRange_mul_left n (Z.mul (Z.mul (Z.ofNat 2) k2) beta) (fun i => Z.sq (e i))
        have r4 := Z.eq_trans (sumRange_mul_left n (Z.mul (Z.mul k1 k2) Se) e)
                              (Z.mul_assoc (Z.mul k1 k2) Se Se)
        exact Z.eq_trans r1 (Z.eq_trans r2 (Z.eq_sub r3 r4))
      have q2 : Z.eq (Z.sub alpha (Z.mul (Z.ofNat 2) k2))
                     (Z.mul (Z.sub (Z.ofNat n) (Z.ofNat 2)) k1) :=
        Z.add_sub_cancel (Z.mul (Z.sub (Z.ofNat n) (Z.ofNat 2)) k1) (Z.mul (Z.ofNat 2) k2)
      let X := Z.mul ab Qe
      let Y1 := Z.mul (Z.mul (Z.mul (Z.ofNat 2) k2) beta) Qe
      let Y2 := Z.mul (Z.mul k1 k2) (Z.sq Se)
      have q3 : Z.eq (Z.sub X (Z.sub Y1 Y2)) (Z.add (Z.sub X Y1) Y2) := by
        have t1 : Z.eq (Z.neg (Z.sub Y1 Y2)) (Z.add (Z.neg Y1) Y2) :=
          Z.eq_add (Z.eq_refl (Z.neg Y1)) (Z.neg_neg Y2)
        exact Z.eq_trans (Z.eq_add (Z.eq_refl X) t1) (Z.eq_symm (Z.add_assoc X (Z.neg Y1) Y2))
      have q4 : Z.eq (Z.sub X Y1)
                     (Z.mul (Z.mul (Z.sub (Z.ofNat n) (Z.ofNat 2)) k1) (Z.mul beta Qe)) :=
        Z.eq_trans (Z.eq_symm (Z.sub_mul ab (Z.mul (Z.mul (Z.ofNat 2) k2) beta) Qe))
          (Z.eq_trans (Z.eq_mul_right Qe
            (Z.eq_trans (Z.eq_symm (Z.sub_mul alpha (Z.mul (Z.ofNat 2) k2) beta))
                        (Z.eq_mul_right beta q2)))
            (Z.mul_assoc (Z.mul (Z.sub (Z.ofNat n) (Z.ofNat 2)) k1) beta Qe))
      exact Z.eq_trans (Z.eq_sub (Z.eq_refl X) q1) (Z.eq_trans q3 (Z.eq_add q4 (Z.eq_refl Y2)))
    -- Multiply `K2ab = 2 * (ab * k2)` into `p2` to match `ab * minEnergyScaled`
    unfold minEnergyScaled
    have p3 : Z.eq
        (Z.mul K2ab (Z.add (Z.mul (Z.mul (Z.sub (Z.ofNat n) (Z.ofNat 2)) k1) (Z.mul beta Qe))
                           (Z.mul (Z.mul k1 k2) (Z.sq Se))))
        (Z.mul ab
          (Z.add (Z.mul (Z.mul (Z.mul (Z.ofNat 2) (Z.sub (Z.ofNat n) (Z.ofNat 2))) (Z.mul k1 k2))
                        (Z.mul beta Qe))
                 (Z.mul (Z.mul (Z.ofNat 2) (Z.mul k1 (Z.sq k2))) (Z.sq Se)))) := by
      have kswap : Z.eq K2ab (Z.mul ab (Z.mul (Z.ofNat 2) k2)) :=
        Z.eq_trans (Z.mul_left_comm (Z.ofNat 2) ab k2) (Z.eq_refl _)
      have m1 : Z.eq
          (Z.mul (Z.mul (Z.ofNat 2) k2) (Z.mul (Z.mul (Z.sub (Z.ofNat n) (Z.ofNat 2)) k1) (Z.mul beta Qe)))
          (Z.mul (Z.mul (Z.mul (Z.ofNat 2) (Z.sub (Z.ofNat n) (Z.ofNat 2))) (Z.mul k1 k2)) (Z.mul beta Qe)) := by
        let nm2 := Z.sub (Z.ofNat n) (Z.ofNat 2)
        have u1 := Z.eq_symm (Z.mul_assoc (Z.mul (Z.ofNat 2) k2) (Z.mul nm2 k1) (Z.mul beta Qe))
        have u2 : Z.eq (Z.mul (Z.mul (Z.ofNat 2) k2) (Z.mul nm2 k1))
                       (Z.mul (Z.mul (Z.ofNat 2) nm2) (Z.mul k1 k2)) := by
          have v1 := Z.mul_assoc (Z.ofNat 2) k2 (Z.mul nm2 k1)
          have v2 := Z.eq_mul_left (Z.ofNat 2)
            (Z.eq_trans (Z.mul_left_comm k2 nm2 k1) (Z.eq_mul_left nm2 (Z.mul_comm k2 k1)))
          have v3 := Z.eq_symm (Z.mul_assoc (Z.ofNat 2) nm2 (Z.mul k1 k2))
          exact Z.eq_trans v1 (Z.eq_trans v2 v3)
        exact Z.eq_trans u1 (Z.eq_mul_right (Z.mul beta Qe) u2)
      have m2 : Z.eq
          (Z.mul (Z.mul (Z.ofNat 2) k2) (Z.mul (Z.mul k1 k2) (Z.sq Se)))
          (Z.mul (Z.mul (Z.ofNat 2) (Z.mul k1 (Z.sq k2))) (Z.sq Se)) := by
        have u1 := Z.eq_symm (Z.mul_assoc (Z.mul (Z.ofNat 2) k2) (Z.mul k1 k2) (Z.sq Se))
        have u2 : Z.eq (Z.mul (Z.mul (Z.ofNat 2) k2) (Z.mul k1 k2))
                       (Z.mul (Z.ofNat 2) (Z.mul k1 (Z.sq k2))) :=
          Z.eq_trans (Z.mul_assoc (Z.ofNat 2) k2 (Z.mul k1 k2))
            (Z.eq_mul_left (Z.ofNat 2) (Z.mul_left_comm k2 k1 k2))
        exact Z.eq_trans u1 (Z.eq_mul_right (Z.sq Se) u2)
      exact Z.eq_trans (Z.eq_mul_right _ kswap)
        (Z.eq_trans (Z.mul_assoc ab (Z.mul (Z.ofNat 2) k2) _)
          (Z.eq_mul_left ab (Z.eq_trans (Z.mul_add (Z.mul (Z.ofNat 2) k2) _ _) (Z.eq_add m1 m2))))
    exact Z.eq_trans (Z.eq_sub p1 (Z.eq_refl _))
      (Z.eq_trans (Z.eq_symm (Z.mul_sub K2ab (Z.mul ab Qe) PySe))
                  (Z.eq_trans (Z.eq_mul_left K2ab p2) p3))

  -- Final assembly
  let Cqe := Z.mul (Z.sq ab) (Z.mul (Z.mul (Z.ofNat 2) k2) Qe)
  let Qdel := hessQuad n alpha k1 del
  let QB := Z.add (hessQuad n alpha k1 yS) (Z.mul (Z.ofNat 2) (hessBilin n alpha k1 yS del))
  have hL1 : Z.eq (Z.mul (Z.sq ab) (axialEnergy n k1 k2 e y))
                  (Z.add (Z.mul (Z.sq ab) (Z.sub (hessQuad n alpha k1 y) (Z.mul (Z.mul (Z.ofNat 4) k2) Pey))) Cqe) :=
    Z.eq_trans (Z.eq_mul_left (Z.sq ab) hax)
      (Z.mul_add (Z.sq ab) (Z.sub (hessQuad n alpha k1 y) (Z.mul (Z.mul (Z.ofNat 4) k2) Pey))
                 (Z.mul (Z.mul (Z.ofNat 2) k2) Qe))
  have hL2 : Z.eq (Z.add (Z.mul (Z.sq ab) (Z.sub (hessQuad n alpha k1 y) (Z.mul (Z.mul (Z.ofNat 4) k2) Pey))) Cqe)
                  (Z.add (Z.sub (Z.add QB Qdel) Tcross) Cqe) :=
    Z.eq_add
      (Z.eq_trans (Z.mul_sub (Z.sq ab) (hessQuad n alpha k1 y) (Z.mul (Z.mul (Z.ofNat 4) k2) Pey))
        (Z.eq_sub (Z.eq_trans hQscale (Z.eq_trans hYdecomp (hessQuad_add n alpha k1 yS del))) (Z.eq_refl Tcross)))
      (Z.eq_refl Cqe)
  -- `((QyS + 2*B + Qdel) - Tcross) + Cqe = (Cqe - 2*ab*k2*PySe) + Qdel`
  have hreass : Z.eq (Z.add (Z.sub (Z.add QB Qdel) Tcross) Cqe)
                     (Z.add (Z.sub Cqe (Z.mul K2ab PySe)) Qdel) := by
    have r1 : Z.eq (Z.sub (Z.add QB Qdel) Tcross) (Z.add (Z.sub QB Tcross) Qdel) :=
      Z.eq_trans (Z.add_assoc QB Qdel (Z.neg Tcross))
        (Z.eq_trans (Z.eq_add (Z.eq_refl QB) (Z.add_comm Qdel (Z.neg Tcross)))
                    (Z.eq_symm (Z.add_assoc QB (Z.neg Tcross) Qdel)))
    have r2 := Z.eq_add (Z.eq_trans r1 (Z.eq_add hQplusB (Z.eq_refl Qdel))) (Z.eq_refl Cqe)
    have r3 : Z.eq (Z.add (Z.add (Z.neg (Z.mul K2ab PySe)) Qdel) Cqe)
                   (Z.add (Z.sub Cqe (Z.mul K2ab PySe)) Qdel) :=
      Z.eq_trans (Z.add_comm (Z.add (Z.neg (Z.mul K2ab PySe)) Qdel) Cqe)
        (Z.eq_symm (Z.add_assoc Cqe (Z.neg (Z.mul K2ab PySe)) Qdel))
    exact Z.eq_trans r2 r3
  exact Z.eq_trans hL1 (Z.eq_trans hL2 (Z.eq_trans hreass (Z.eq_add hconst (Z.eq_refl Qdel))))

/-- **Master All-`n` Optimality Lower Bound:**
    For every dimension `n >= 2` and non-negative stiffnesses `k1, k2 >= 0`,
    `(alpha*beta) * E_minScaled <= (alpha*beta)^2 * E_axial` for ALL internal displacements `y`. -/
theorem master_all_n_schur_minimum_bound {n : Nat} {k1 k2 : Z} (e y : Nat → Z)
    (hn : 2 ≤ n) (hk1 : Z.le Z.zero k1) (hk2 : Z.le Z.zero k2) :
    let ab := Z.mul (alphaCoeff n k1 k2) (betaCoeff n k1 k2)
    Z.le (Z.mul ab (minEnergyScaled n k1 k2 e))
         (Z.mul (Z.sq ab) (axialEnergy n k1 k2 e y)) := by
  intro ab
  have hnm2 : Z.le Z.zero (Z.sub (Z.ofNat n) (Z.ofNat 2)) := hn
  have halpha : Z.le Z.zero (alphaCoeff n k1 k2) :=
    Z.le_add_nonneg (Z.le_mul_nonneg hnm2 hk1) (Z.le_mul_nonneg (Nat.zero_le 2) hk2)
  let del := deltaResidual n k1 k2 e y
  have hQnonneg : Z.le Z.zero (hessQuad n (alphaCoeff n k1 k2) k1 del) :=
    Z.le_add_nonneg
      (Z.le_mul_nonneg halpha (sumRange_nonneg fun i _ => Z.sq_nonneg (del i)))
      (Z.le_mul_nonneg hk1 (Z.sq_nonneg (sumRange n del)))
  let Emin := Z.mul ab (minEnergyScaled n k1 k2 e)
  have hle : Z.le Emin (Z.add Emin (hessQuad n (alphaCoeff n k1 k2) k1 del)) :=
    Z.le_add_nonneg_right Emin hQnonneg
  exact Z.le_of_eq_right hle (Z.eq_symm (master_all_n_schur_sos_identity n k1 k2 e y))

/-- **Exact Attainment at the Unique Scaled Minimiser:**
    Whenever `(alpha*beta) * y_i == 2*k2*beta*e_i - k1*k2*Se` for all `i < n`,
    `(alpha*beta)^2 * E_axial == (alpha*beta) * E_minScaled` with zero residual. -/
theorem master_all_n_schur_minimiser_attains (n : Nat) (k1 k2 : Z) (e y : Nat → Z)
    (hopt : ∀ i, i < n → Z.eq (Z.mul (Z.mul (alphaCoeff n k1 k2) (betaCoeff n k1 k2)) (y i))
                              (yStarScaled n k1 k2 e i)) :
    let ab := Z.mul (alphaCoeff n k1 k2) (betaCoeff n k1 k2)
    Z.eq (Z.mul (Z.sq ab) (axialEnergy n k1 k2 e y))
         (Z.mul ab (minEnergyScaled n k1 k2 e)) := by
  intro ab
  let del := deltaResidual n k1 k2 e y
  have hdel0 : ∀ i, i < n → Z.eq (del i) Z.zero := fun i hi =>
    Z.eq_trans (Z.eq_sub (hopt i hi) (Z.eq_refl _)) (Z.sub_self _)
  have hsumsq0 : Z.eq (sumRange n (fun i => Z.sq (del i))) Z.zero :=
    sumRange_zero_of_eq_zero fun i hi =>
      Z.eq_trans (Z.eq_sq (hdel0 i hi)) (Z.mul_zero Z.zero)
  have hsum0 : Z.eq (sumRange n del) Z.zero := sumRange_zero_of_eq_zero hdel0
  have hQ0 : Z.eq (hessQuad n (alphaCoeff n k1 k2) k1 del) Z.zero :=
    Z.eq_trans
      (Z.eq_add (Z.eq_trans (Z.eq_mul_left _ hsumsq0) (Z.mul_zero _))
                (Z.eq_trans (Z.eq_mul_left k1 (Z.eq_trans (Z.eq_sq hsum0) (Z.mul_zero Z.zero)))
                            (Z.mul_zero k1)))
      (Z.add_zero Z.zero)
  exact Z.eq_trans (master_all_n_schur_sos_identity n k1 k2 e y)
    (Z.eq_trans (Z.eq_add (Z.eq_refl _) hQ0) (Z.add_zero _))

/-! ## Theorem 6: Two-Stiffness Anisotropy Law, Equal-Spring `(n-1)^2`, and Shear Dichotomy -/

def c11Num (n : Nat) (k1 k2 : Z) : Z :=
  Z.mul (Z.mul (Z.ofNat 4) (Z.mul k1 k2))
        (Z.add (Z.mul (Z.sub (Z.ofNat n) (Z.ofNat 2)) (betaCoeff n k1 k2)) k2)

def c12Num (k1 k2 : Z) : Z :=
  Z.mul (Z.ofNat 4) (Z.mul k1 (Z.sq k2))

def cPrimeNum (n : Nat) (k1 k2 : Z) : Z :=
  Z.mul (Z.mul (Z.ofNat 2) (Z.sub (Z.ofNat n) (Z.ofNat 2)))
        (Z.mul (Z.mul k1 k2) (betaCoeff n k1 k2))

/-- **Master Two-Stiffness Elastic Anisotropy Law:**
    `k2 * C11_num(n, k1, k2) = (n - 1) * (k2 + (n - 2) * k1) * C12_num(k1, k2)`,
    i.e., `C11 / C12 = (n - 1) * (1 + (n - 2) * k1 / k2)`. -/
theorem anisotropy_ratio_two_stiffness_law (n : Nat) (k1 k2 : Z) :
    Z.eq (Z.mul k2 (c11Num n k1 k2))
         (Z.mul (Z.mul (Z.sub (Z.ofNat n) (Z.ofNat 1))
                       (Z.add k2 (Z.mul (Z.sub (Z.ofNat n) (Z.ofNat 2)) k1)))
                (c12Num k1 k2)) := by
  unfold c11Num c12Num betaCoeff
  let nm1 := Z.sub (Z.ofNat n) (Z.ofNat 1)
  let nm2 := Z.sub (Z.ofNat n) (Z.ofNat 2)
  -- Core scalar factorization: `(n-2)*((n-1)*k1 + k2) + k2 = (n-1)*(k2 + (n-2)*k1)`
  have hcore : Z.eq (Z.add (Z.mul nm2 (Z.add (Z.mul nm1 k1) k2)) k2)
                    (Z.mul nm1 (Z.add k2 (Z.mul nm2 k1))) := by
    have l1 := Z.eq_add (Z.mul_add nm2 (Z.mul nm1 k1) k2) (Z.eq_symm (Z.one_mul k2))
    have l2 := Z.eq_trans l1
      (Z.eq_trans (Z.add_assoc (Z.mul nm2 (Z.mul nm1 k1)) (Z.mul nm2 k2) (Z.mul (Z.ofNat 1) k2))
        (Z.eq_add (Z.mul_left_comm nm2 nm1 k1)
                  (Z.eq_symm (Z.add_mul nm2 (Z.ofNat 1) k2))))
    have hnm2p1 : Z.eq (Z.add nm2 (Z.ofNat 1)) nm1 := rfl
    have l3 := Z.eq_trans l2
      (Z.eq_trans (Z.eq_add (Z.eq_refl _) (Z.eq_mul_right k2 hnm2p1))
        (Z.eq_trans (Z.add_comm (Z.mul nm1 (Z.mul nm2 k1)) (Z.mul nm1 k2))
                    (Z.eq_symm (Z.mul_add nm1 k2 (Z.mul nm2 k1)))))
    exact l3
  let F := Z.mul nm1 (Z.add k2 (Z.mul nm2 k1))
  let K4 := Z.mul (Z.ofNat 4) (Z.mul k1 k2)
  have hK : Z.eq (Z.mul k2 K4) (Z.mul (Z.ofNat 4) (Z.mul k1 (Z.sq k2))) := by
    have s1 := Z.mul_left_comm k2 (Z.ofNat 4) (Z.mul k1 k2)
    have s2 := Z.eq_mul_left (Z.ofNat 4)
      (Z.eq_trans (Z.mul_left_comm k2 k1 k2) (Z.eq_refl _))
    exact Z.eq_trans s1 s2
  exact Z.eq_trans (Z.eq_mul_left k2 (Z.eq_mul_left K4 hcore))
    (Z.eq_trans (Z.eq_symm (Z.mul_assoc k2 K4 F))
      (Z.eq_trans (Z.eq_mul_right F hK) (Z.mul_comm _ F)))

/-- **Equal-Spring Recovery (`k1 = k2 = k`):**
    Recovers `C11_num(n, k, k) = (n - 1)^2 * C12_num(k, k)` and the uniaxial Poisson denominator
    `C11_num(n, k, k) + (n - 2) * C12_num(k, k) = (n^2 - n - 1) * C12_num(k, k)`. -/
theorem equal_spring_incentre_invariants (n : Nat) (k : Z) :
    let nm1 := Z.sub (Z.ofNat n) (Z.ofNat 1)
    let nm2 := Z.sub (Z.ofNat n) (Z.ofNat 2)
    let n2_sub_n_sub_1 := Z.sub (Z.sub (Z.sq (Z.ofNat n)) (Z.ofNat n)) (Z.ofNat 1)
    Z.eq (c11Num n k k) (Z.mul (Z.sq nm1) (c12Num k k)) ∧
    Z.eq (Z.add (c11Num n k k) (Z.mul nm2 (c12Num k k)))
         (Z.mul n2_sub_n_sub_1 (c12Num k k)) := by
  intro nm1 nm2 n2_sub_n_sub_1
  have h1 : Z.eq (c11Num n k k) (Z.mul (Z.sq nm1) (c12Num k k)) := by
    unfold c11Num c12Num betaCoeff
    -- `4*k*k * ((n-2)*((n-1)*k + k) + k) = (n-1)^2 * (4*k*k^2)`
    have hb : Z.eq (Z.add (Z.mul nm1 k) k) (Z.mul (Z.ofNat n) k) := by
      have s1 := Z.eq_trans (Z.eq_add (Z.eq_refl _) (Z.eq_symm (Z.one_mul k)))
                            (Z.eq_symm (Z.add_mul nm1 (Z.ofNat 1) k))
      have s2 : Z.eq (Z.add nm1 (Z.ofNat 1)) (Z.ofNat n) := rfl
      exact Z.eq_trans s1 (Z.eq_mul_right k s2)
    have hc : Z.eq (Z.add (Z.mul nm2 (Z.mul (Z.ofNat n) k)) k) (Z.mul (Z.sq nm1) k) := by
      have s1 := Z.eq_trans (Z.eq_add (Z.eq_symm (Z.mul_assoc nm2 (Z.ofNat n) k)) (Z.eq_symm (Z.one_mul k)))
                            (Z.eq_symm (Z.add_mul (Z.mul nm2 (Z.ofNat n)) (Z.ofNat 1) k))
      have s2 : Z.eq (Z.add (Z.mul nm2 (Z.ofNat n)) (Z.ofNat 1)) (Z.sq nm1) := by
        show (n * n + 1) + (n * 1 + 1 * n) = (n * n + 1) + (0 + 2 * n)
        have h1 : n * 1 + 1 * n = n + n :=
          Eq.trans (congrArg (· + 1 * n) (Nat.mul_one n)) (congrArg (n + ·) (Nat.one_mul n))
        have h2 : 0 + 2 * n = n + n := by
          rw [Nat.zero_add]
          show (1 + 1) * n = n + n
          rw [nat_add_mul, Nat.one_mul]
        exact congrArg ((n * n + 1) + ·) (Eq.trans h1 (Eq.symm h2))
      exact Z.eq_trans s1 (Z.eq_mul_right k s2)
    have hd : Z.eq (Z.mul (Z.mul (Z.ofNat 4) (Z.sq k)) (Z.mul (Z.sq nm1) k))
                   (Z.mul (Z.sq nm1) (Z.mul (Z.ofNat 4) (Z.mul k (Z.sq k)))) := by
      have t1 := Z.mul_left_comm (Z.mul (Z.ofNat 4) (Z.sq k)) (Z.sq nm1) k
      have t2 := Z.eq_mul_left (Z.sq nm1)
        (Z.eq_trans (Z.mul_assoc (Z.ofNat 4) (Z.sq k) k)
                    (Z.eq_mul_left (Z.ofNat 4) (Z.mul_comm (Z.sq k) k)))
      exact Z.eq_trans t1 t2
    exact Z.eq_trans (Z.eq_mul_left _ (Z.eq_trans (Z.eq_add (Z.eq_mul_left nm2 hb) (Z.eq_refl k)) hc)) hd
  refine ⟨h1, ?_⟩
  have hpoly : Z.eq (Z.add (Z.sq nm1) nm2) n2_sub_n_sub_1 := by
    show ((n * n + 1) + n) + (((0 + 0 * n) + n) + 1) = (n * n) + ((n * 1 + 1 * n) + 2)
    have hbn : ((0 + 0 * n) + n) + 1 = n + 1 := by
      rw [Nat.zero_mul]
      show (0 + n) + 1 = n + 1
      rw [Nat.zero_add]
    have han : (n * 1 + 1 * n) + 2 = (n + n) + 2 :=
      congrArg (· + 2)
        (Eq.trans (congrArg (· + 1 * n) (Nat.mul_one n)) (congrArg (n + ·) (Nat.one_mul n)))
    rw [hbn, han]
    have step1 : (n * n + 1) + n = (n * n + n) + 1 :=
      Eq.trans (Nat.add_assoc (n * n) 1 n) (congrArg (n * n + ·) (Nat.add_comm 1 n))
    have step2 : ((n * n + n) + 1) + (n + 1) = (n * n + n) + (n + 2) :=
      Eq.trans (Nat.add_assoc (n * n + n) 1 (n + 1))
        (congrArg ((n * n + n) + ·) (Nat.add_comm 1 (n + 1)))
    have step3 : (n * n + n) + (n + 2) = n * n + ((n + n) + 2) :=
      Nat.add_assoc (n * n) n (n + 2)
    exact Eq.trans (congrArg (· + (n + 1)) step1) (Eq.trans step2 step3)
  exact Z.eq_trans (Z.eq_add h1 (Z.eq_refl _))
    (Z.eq_trans (Z.eq_symm (Z.add_mul (Z.sq nm1) nm2 (c12Num k k)))
                (Z.eq_mul_right (c12Num k k) hpoly))

/-- **Theorem 7 — Sharp Dimensional Shear Dichotomy (Resolving Issue #101):**
    `2 * C'_num = C11_num - C12_num` vanishes identically at `n = 2` for ALL `(k1, k2)`
    (full 2D shear vanishing), whereas for every `n >= 3` and `k1 > 0, k2 > 0`,
    `C'_num(n, k1, k2) > 0` strictly (proving rotated `<110>` shear resistance is positive
    above two dimensions while `C44_rel = 0` and `C12_num > 0`, breaking Cauchy's relation). -/
theorem shear_modulus_dimensional_dichotomy (k1 k2 : Z) :
    (∀ n : Nat, Z.eq (Z.mul (Z.ofNat 2) (cPrimeNum n k1 k2)) (Z.sub (c11Num n k1 k2) (c12Num k1 k2))) ∧
    Z.eq (cPrimeNum 2 k1 k2) Z.zero ∧
    (∀ n : Nat, 3 ≤ n → Z.lt Z.zero k1 → Z.lt Z.zero k2 →
      Z.lt Z.zero (cPrimeNum n k1 k2) ∧ Z.lt Z.zero (c12Num k1 k2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold cPrimeNum c11Num c12Num
    let nm2 := Z.sub (Z.ofNat n) (Z.ofNat 2)
    let beta := betaCoeff n k1 k2
    let K4 := Z.mul (Z.ofNat 4) (Z.mul k1 k2)
    have h4k : Z.eq (Z.mul K4 k2) (Z.mul (Z.ofNat 4) (Z.mul k1 (Z.sq k2))) :=
      Z.eq_trans (Z.mul_assoc (Z.ofNat 4) (Z.mul k1 k2) k2)
        (Z.eq_mul_left (Z.ofNat 4) (Z.mul_assoc k1 k2 k2))
    have hr : Z.eq (Z.sub (Z.mul K4 (Z.add (Z.mul nm2 beta) k2)) (Z.mul (Z.ofNat 4) (Z.mul k1 (Z.sq k2))))
                   (Z.mul K4 (Z.mul nm2 beta)) :=
      Z.eq_trans (Z.eq_sub (Z.mul_add K4 (Z.mul nm2 beta) k2) (Z.eq_symm h4k))
        (Z.add_sub_cancel (Z.mul K4 (Z.mul nm2 beta)) (Z.mul K4 k2))
    have hl : Z.eq (Z.mul (Z.ofNat 2) (Z.mul (Z.mul (Z.ofNat 2) nm2) (Z.mul (Z.mul k1 k2) beta)))
                   (Z.mul K4 (Z.mul nm2 beta)) := by
      have s1 := Z.eq_symm (Z.mul_assoc (Z.ofNat 2) (Z.mul (Z.ofNat 2) nm2) (Z.mul (Z.mul k1 k2) beta))
      have s2 : Z.eq (Z.mul (Z.ofNat 2) (Z.mul (Z.ofNat 2) nm2)) (Z.mul (Z.ofNat 4) nm2) :=
        Z.eq_symm (Z.mul_assoc (Z.ofNat 2) (Z.ofNat 2) nm2)
      have s3 := Z.eq_trans (Z.eq_mul_right _ s2)
        (Z.eq_trans (Z.mul_assoc (Z.ofNat 4) nm2 (Z.mul (Z.mul k1 k2) beta))
          (Z.eq_trans (Z.eq_mul_left (Z.ofNat 4) (Z.mul_left_comm nm2 (Z.mul k1 k2) beta))
                      (Z.eq_symm (Z.mul_assoc (Z.ofNat 4) (Z.mul k1 k2) (Z.mul nm2 beta)))))
      exact Z.eq_trans s1 s3
    exact Z.eq_trans hl (Z.eq_symm hr)
  · unfold cPrimeNum
    have h22 : Z.eq (Z.sub (Z.ofNat 2) (Z.ofNat 2)) Z.zero := rfl
    exact Z.eq_trans (Z.eq_mul_right _ (Z.eq_trans (Z.eq_mul_left (Z.ofNat 2) h22) (Z.mul_zero _)))
                     (Z.zero_mul _)
  · intro n hn hk1 hk2
    have h2pos : Z.lt Z.zero (Z.ofNat 2) := Nat.zero_lt_succ 1
    have h4pos : Z.lt Z.zero (Z.ofNat 4) := Nat.zero_lt_succ 3
    have hnm2 : Z.lt Z.zero (Z.sub (Z.ofNat n) (Z.ofNat 2)) := hn
    have hnm1 : Z.lt Z.zero (Z.sub (Z.ofNat n) (Z.ofNat 1)) := Nat.le_trans (Nat.le_succ 2) hn
    have hbeta : Z.lt Z.zero (betaCoeff n k1 k2) :=
      Z.lt_add_pos (Z.mul_pos hnm1 hk1) hk2
    have hcprime : Z.lt Z.zero (cPrimeNum n k1 k2) :=
      Z.mul_pos (Z.mul_pos h2pos hnm2) (Z.mul_pos (Z.mul_pos hk1 hk2) hbeta)
    have hc12 : Z.lt Z.zero (c12Num k1 k2) :=
      Z.mul_pos h4pos (Z.mul_pos hk1 (Z.mul_pos hk2 hk2))
    exact ⟨hcprime, hc12⟩

/-! ## Theorem 8: Constructive `[]`-Axiom `K_n` Unsigned Incidence Kernel Dichotomy -/

/-- For `n >= 3`, vanishing of all `K_n` edge sums `x_i + x_j = 0` (`i < j < n`) forces `x_i = 0`
    for all `i < n` constructively (zero `Classical.choice`, zero `propext`, zero `Quot.sound`). -/
theorem kn_unsigned_incidence_kernel_zero_ge3 {n : Nat} (hn : 3 ≤ n) (x : Nat → Z)
    (hedge : ∀ i j, i < j → j < n → Z.eq (Z.add (x i) (x j)) Z.zero) :
    ∀ i, i < n → Z.eq (x i) Z.zero := by
  have h1n : 1 < n := Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) hn
  have h2n : 2 < n := hn
  have e01 : Z.eq (Z.add (x 0) (x 1)) Z.zero := hedge 0 1 (Nat.zero_lt_succ 0) h1n
  have e02 : Z.eq (Z.add (x 0) (x 2)) Z.zero := hedge 0 2 (Nat.zero_lt_succ 1) h2n
  have e12 : Z.eq (Z.add (x 1) (x 2)) Z.zero := hedge 1 2 (Nat.lt_succ_self 1) h2n
  -- `(x 0 + x 1) + (x 0 + x 2) - (x 1 + x 2) == x 0 + x 0`
  have hdouble : Z.eq (Z.add (x 0) (x 0)) Z.zero := by
    have s1 : Z.eq (Z.sub (Z.add (Z.add (x 0) (x 1)) (Z.add (x 0) (x 2))) (Z.add (x 1) (x 2))) Z.zero :=
      Z.eq_trans (Z.eq_sub (Z.eq_trans (Z.eq_add e01 e02) (Z.add_zero Z.zero)) e12) (Z.sub_self Z.zero)
    have s2 : Z.eq (Z.sub (Z.add (Z.add (x 0) (x 1)) (Z.add (x 0) (x 2))) (Z.add (x 1) (x 2)))
                   (Z.add (x 0) (x 0)) :=
      Z.eq_trans (Z.eq_sub (Z.add4_swap (x 0) (x 1) (x 0) (x 2)) (Z.eq_refl _))
        (Z.add_sub_cancel (Z.add (x 0) (x 0)) (Z.add (x 1) (x 2)))
    exact Z.eq_trans (Z.eq_symm s2) s1
  have hx0 : Z.eq (x 0) Z.zero := Z.double_eq_zero_imp_zero hdouble
  intro i hi
  cases i with
  | zero => exact hx0
  | succ m =>
    have e0m : Z.eq (Z.add (x 0) (x (m + 1))) Z.zero := hedge 0 (m + 1) (Nat.zero_lt_succ m) hi
    exact Z.eq_trans (Z.eq_symm (Z.zero_add (x (m + 1))))
      (Z.eq_trans (Z.eq_add (Z.eq_symm hx0) (Z.eq_refl _)) e0m)

/-- At `n = 2`, the bipartite witness `x = (+1, -1)` satisfies `x_0 + x_1 = 0` while `x_0 > 0`. -/
theorem k2_unsigned_incidence_bipartite_flex :
    let x : Nat → Z := fun i => match i with | 0 => Z.ofNat 1 | _ => Z.negOfNat 1
    (∀ i j, i < j → j < 2 → Z.eq (Z.add (x i) (x j)) Z.zero) ∧ Z.lt Z.zero (x 0) := by
  intro x
  refine ⟨?_, Nat.zero_lt_succ 0⟩
  intro i j hij hj2
  cases j with
  | zero => exact False.elim (Nat.not_lt_zero i hij)
  | succ j0 =>
    cases j0 with
    | zero =>
      cases i with
      | zero => exact rfl
      | succ i0 => exact False.elim (Nat.not_lt_zero i0 (Nat.lt_of_succ_lt_succ hij))
    | succ j1 =>
      exact False.elim (Nat.not_lt_zero j1 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj2)))

end IncentreElasticAllN
