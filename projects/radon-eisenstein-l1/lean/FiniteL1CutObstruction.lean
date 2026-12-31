import AxiomFreeInt

-- Direct indices avoid the modular reduction in the general Fin literal instance.
local instance : OfNat (Fin 4) 0 := ⟨⟨0, by decide⟩⟩
local instance : OfNat (Fin 4) 1 := ⟨⟨1, by decide⟩⟩
local instance : OfNat (Fin 4) 2 := ⟨⟨2, by decide⟩⟩
local instance : OfNat (Fin 4) 3 := ⟨⟨3, by decide⟩⟩

-- Regroup four rows by columns. The same argument works for addition and XOR.
private theorem transpose4 {α : Type} (op : α → α → α)
    (assoc : ∀ x y z, op (op x y) z = op x (op y z))
    (comm : ∀ x y, op x y = op y x) (b : Fin 4 → Fin 4 → α) :
    let sum := fun a b c d => op (op (op a b) c) d
    let row := fun i => sum (b i 0) (b i 1) (b i 2) (b i 3)
    let col := fun j => sum (b 0 j) (b 1 j) (b 2 j) (b 3 j)
    sum (row 0) (row 1) (row 2) (row 3) = sum (col 0) (col 1) (col 2) (col 3) := by
  have swap (a b c d : α) : op (op a b) (op c d) = op (op a c) (op b d) := by
    rw [assoc, ← assoc b, comm b c, assoc c, ← assoc]
  have pair (a b c d e f g h : α) :
      op (op (op (op a b) c) d) (op (op (op e f) g) h) =
      op (op (op (op a e) (op b f)) (op c g)) (op d h) := by
    rw [swap, swap (op a b), swap a]
  dsimp only
  rw [pair (b 0 0), pair _ _ _ _ (b 2 0), pair _ _ _ _ (b 3 0)]

/-- True encodes the sign -1 in F₃*. Multiplication of signs is XOR. -/
def parity4 (f : Fin 4 → Bool) := ((f 0 ^^ f 1) ^^ f 2) ^^ f 3

/-- No sign grid has exactly the prescribed row and column products. -/
theorem sign_grid_unsat (b : Fin 4 → Fin 4 → Bool)
    (rows : ∀ i, parity4 (b i) = (i.val == 0))
    (cols : ∀ j, parity4 (fun i => b i j) = false) : False := by
  have h : parity4 (fun i => parity4 (b i)) =
      parity4 (fun j => parity4 (fun i => b i j)) :=
    transpose4 Bool.xor Bool.xor_assoc Bool.xor_comm b
  dsimp only [parity4] at rows cols h
  rw [rows 0, rows 1, rows 2, rows 3, cols 0, cols 1, cols 2, cols 3] at h
  exact Bool.noConfusion h

def rsum (b : Fin 4 → Fin 4 → Int) (i : Fin 4) : Int :=
  b i 0 + b i 1 + b i 2 + b i 3

def csum (b : Fin 4 → Fin 4 → Int) (j : Fin 4) : Int :=
  b 0 j + b 1 j + b 2 j + b 3 j

/-- Product-of-all-entries is well defined: row-sum total = column-sum total. -/
theorem sum_reindex (b : Fin 4 → Fin 4 → Int) :
    rsum b 0 + rsum b 1 + rsum b 2 + rsum b 3 =
    csum b 0 + csum b 1 + csum b 2 + csum b 3 := by
  exact transpose4 (· + ·) AFInt.add_assoc AFInt.add_comm b

/-- Integer companion with exact row sums (1,0,0,0), col (0,0,0,0). -/
theorem pvsnp_grid_unsat :
    ¬ ∃ b : Fin 4 → Fin 4 → Int,
      rsum b 0 = 1 ∧ rsum b 1 = 0 ∧ rsum b 2 = 0 ∧ rsum b 3 = 0 ∧
      csum b 0 = 0 ∧ csum b 1 = 0 ∧ csum b 2 = 0 ∧ csum b 3 = 0 := by
  rintro ⟨b, h0, h1, h2, h3, g0, g1, g2, g3⟩
  have H := sum_reindex b
  rw [h0, h1, h2, h3, g0, g1, g2, g3] at H
  exact (by decide : (1 : Int) ≠ 0) H

-- ---------------------------------------------------------------- H4 sharp witness
def h0 : List Int := [1, 1, 1, 1]
def h1 : List Int := [1, 1, -1, -1]
def h2 : List Int := [1, -1, 1, -1]
def h3 : List Int := [1, -1, -1, 1]

def dot (x y : List Int) : Int :=
  (x.zip y).foldr (fun p acc => p.1 * p.2 + acc) 0

theorem h4_orthogonal :
    dot h0 h0 = 4 ∧ dot h1 h1 = 4 ∧ dot h2 h2 = 4 ∧ dot h3 h3 = 4 ∧
    dot h0 h1 = 0 ∧ dot h0 h2 = 0 ∧ dot h0 h3 = 0 ∧
    dot h1 h2 = 0 ∧ dot h1 h3 = 0 ∧ dot h2 h3 = 0 := by
  decide

/-- cut delta_s(i,j) = (1 - s_i s_j)/2, exact integer (s_i s_j = +-1). -/
def cut (s : List Int) (i j : Fin 4) : Int :=
  (1 - AFInt.nth s i.val * AFInt.nth s j.val) / 2

def D (i j : Fin 4) : Int := cut h1 i j + cut h2 i j + cut h3 i j

/-- Rank-size cut certificate at n=4, d=3: K = 2(1-delta_ij). -/
theorem cut_certificate :
    D 0 0 = 0 ∧ D 0 1 = 2 ∧ D 0 2 = 2 ∧ D 0 3 = 2 ∧
    D 1 0 = 2 ∧ D 1 1 = 0 ∧ D 1 2 = 2 ∧ D 1 3 = 2 ∧
    D 2 0 = 2 ∧ D 2 1 = 2 ∧ D 2 2 = 0 ∧ D 2 3 = 2 ∧
    D 3 0 = 2 ∧ D 3 1 = 2 ∧ D 3 2 = 2 ∧ D 3 3 = 0 := by
  decide

-- ---------------------------------------------------------------- Schoenberg
theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  exact AFInt.mul_self_nonneg a

/-- Negative-type identity: for sum a = 0, sum_ij a_i a_j d_ij = -2 sum a_i^2. -/
theorem schoenberg_identity (a0 a1 a2 a3 : Int) (h : a0 + a1 + a2 + a3 = 0) :
    2 * (a0*a1 + a0*a2 + a0*a3 + a1*a0 + a1*a2 + a1*a3 +
         a2*a0 + a2*a1 + a2*a3 + a3*a0 + a3*a1 + a3*a2) =
    -2 * (a0*a0 + a1*a1 + a2*a2 + a3*a3) := by
  -- Each off-diagonal row sums to the negative of its diagonal entry.
  have row (x y z w : Int) (hz : x + y + z + w = 0) :
      x*y + x*z + x*w = -(x*x) := by
    have e := congrArg (fun t => x*t) hz
    change x*(x+y+z+w) = x*0 at e
    rw [AFInt.mul_add, AFInt.mul_add, AFInt.mul_add, Int.mul_zero,
      AFInt.add_assoc, AFInt.add_assoc] at e
    rw [AFInt.add_assoc]
    have t := congrArg (fun u => -(x*x) + u) e
    rw [← AFInt.add_assoc, AFInt.add_comm (-(x*x)), AFInt.add_neg_self,
      AFInt.zero_add, Int.add_zero] at t
    exact t
  have r0 := row a0 a1 a2 a3 h
  have r1 := row a1 a0 a2 a3 (by rw [AFInt.add_comm a1]; exact h)
  have r2 := row a2 a0 a1 a3 (by
    rw [AFInt.add_assoc a2, AFInt.add_comm a2]; exact h)
  have r3 := row a3 a0 a1 a2 (by
    rw [AFInt.add_assoc a3 a0, AFInt.add_assoc a3, AFInt.add_comm a3]; exact h)
  have group (x y z w : Int) : x + y + z + w = x + (y + z + w) := by
    rw [AFInt.add_assoc x y, AFInt.add_assoc x]
  rw [group _ (a3*a0), group _ (a2*a0), group _ (a1*a0), r0, r1, r2, r3,
    ← AFInt.neg_add, ← AFInt.neg_add, ← AFInt.neg_add, AFInt.neg_mul,
    AFInt.mul_comm 2, AFInt.neg_mul, AFInt.mul_comm _ 2]

theorem schoenberg_negative_type (a0 a1 a2 a3 : Int) (h : a0 + a1 + a2 + a3 = 0) :
    2 * (a0*a1 + a0*a2 + a0*a3 + a1*a0 + a1*a2 + a1*a3 +
         a2*a0 + a2*a1 + a2*a3 + a3*a0 + a3*a1 + a3*a2) ≤ 0 := by
  rw [schoenberg_identity a0 a1 a2 a3 h]
  have s0 := sq_nonneg a0
  have s1 := sq_nonneg a1
  have s2 := sq_nonneg a2
  have s3 := sq_nonneg a3
  exact AFInt.neg_ofNat_mul_nonpos 2 (AFInt.add_nonneg
    (AFInt.add_nonneg (AFInt.add_nonneg s0 s1) s2) s3)

-- ------------------------------------------------- mod-3 padding route obstruction
/-- The modular-trace hypothesis p ∤ d fails at p=3, d=3:
    residual diagonal Q_ii = 3 ≡ 0 (mod 3), so the mod-p class-separation
    invariant is void.  This blocks that proof route, not Hadamard existence. -/
theorem padding_mod3_blocked : (3 : Int) % 3 = 0 ∧ (4 - 1) % 3 = 0 := by
  decide

/-- Sharp boundary: d+1 = 4 ≡ 0 (mod 4), the valid Hadamard order. -/
theorem hadamard_order4_mod4 : (3 + 1 : Int) % 4 = 0 := by
  decide
