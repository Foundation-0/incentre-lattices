/-
  Exact rational trigonometric / crystallographic invariants of the
  sin-circulant S_ij = sin(|i-j| pi/k), and finite Radon /
  circulant eigenvalue identities, all in cleared integer arithmetic over
  quadratic integer rings Z[sqrt(d)].

  Algebraic characterization of tan(pi/k) (no real trig in Init):
    t3 = tan(pi/3) = sqrt(3):  t3^2 = 3 and triple-angle numerator 3t3 - t3^3 = 0.
    t4 = tan(pi/4) = 1:        t4^2 = 1 and double-angle denominator 1 - t4^2 = 0.
    t6 = 3 tan(pi/6) = sqrt(3): triple-angle denominator 9 - 3 t6^2 = 0.
  Odd-form gap g(k) = (1/2) tan(pi/k):  g^2 = (1-c)/(4(1+c)), c = cos(2pi/k).
    crystallographic invariants  g3^2 = 3/4,  g4^2 = 1/4,  g6^2 = 1/12.

  For the even-k spectral gaps,
  eta_4 = sqrt(2)-1 and eta_6 = 2-sqrt(3). The odd-form values 1/2 and
  sqrt(3)/6 differ. Hence eta_4^2 = 3-2sqrt(2) and eta_6^2 = 7-4sqrt(3) are not
  rational; 1/4 and 1/12 are invariants of the odd-form expression only.
  We prove the exact disequalities and rational-squaring refutation witnesses.
-/
import AxiomFreeInt

/-- Quadratic integer ring Z[sqrt(d)] as a + b sqrt(d). -/
structure Zs where
  d : Int
  a : Int
  b : Int
  deriving DecidableEq

def Zs.add (x y : Zs) : Zs := ⟨x.d, x.a + y.a, x.b + y.b⟩
def Zs.mul (x y : Zs) : Zs :=
  ⟨x.d, x.a * y.a + x.d * x.b * y.b, x.a * y.b + x.b * y.a⟩
def Zs.neg (x : Zs) : Zs := ⟨x.d, -x.a, -x.b⟩
def Zs.sub (x y : Zs) : Zs := x.add y.neg
def Zs.ofInt (d n : Int) : Zs := ⟨d, n, 0⟩
def Zs.smul (n : Int) (x : Zs) : Zs := ⟨x.d, n * x.a, n * x.b⟩

instance : Add Zs := ⟨Zs.add⟩
instance : Mul Zs := ⟨Zs.mul⟩
instance : Neg Zs := ⟨Zs.neg⟩
instance : Sub Zs := ⟨Zs.sub⟩
instance : Zero Zs := ⟨⟨0, 0, 0⟩⟩

def dotL [Add α] [Mul α] [Zero α] (x y : List α) : α :=
  (x.zip y).foldr (fun p acc => p.1 * p.2 + acc) 0
def matVecL [Add α] [Mul α] [Zero α] (M : List (List α)) (v : List α) : List α :=
  M.map (fun row => dotL row v)

-- ---------------------------------------------------- tan algebraic characterization
def t3 : Zs := ⟨3, 0, 1⟩   -- sqrt(3) = tan(pi/3)
def t4 : Zs := ⟨2, 1, 0⟩   -- 1 = tan(pi/4)
def t6 : Zs := ⟨3, 0, 1⟩   -- sqrt(3) = 3 tan(pi/6)

theorem tan3_sq : t3 * t3 = Zs.ofInt 3 3 := by decide
theorem tan3_triple_numerator : t3 * t3 * t3 = Zs.smul 3 t3 := by decide
theorem tan4_sq : t4 * t4 = Zs.ofInt 2 1 := by decide
theorem tan4_double_denominator : Zs.ofInt 2 1 - t4 * t4 = ⟨2, 0, 0⟩ := by decide
theorem tan6_triple_denominator : Zs.smul 3 (t6 * t6) = Zs.ofInt 3 9 := by decide

/-- Odd-form invariants g = t/2:  4 g3^2 = 3, 4 g4^2 = 1, 36 g6^2 = 3. -/
theorem oddform_g3_sq : t3 * t3 = Zs.ofInt 3 3 := by decide
theorem oddform_g4_sq : t4 * t4 = Zs.ofInt 2 1 := by decide
theorem oddform_g6_sq : t6 * t6 = Zs.ofInt 3 3 := by decide

/-- Algebraic heart of g^2 = (1-c)/(4(1+c)): s^2 = 1-c^2 = (1-c)(1+c),
    cleared at c = p/2.  General in p. -/
theorem diff_sq_cleared (p : Int) : (2 - p) * (2 + p) = 4 - p * p := by
  rw [AFInt.sub_mul, AFInt.mul_add, AFInt.mul_add, AFInt.mul_comm p 2]
  rw [Int.sub_eq_add_neg, AFInt.neg_add, ← AFInt.add_assoc,
    AFInt.add_assoc (2 * 2), AFInt.add_neg_self, Int.add_zero]
  rfl

/-- Crystallographic evaluations (1-c)/(4(1+c)) at c = -1/2, 0, 1/2,
    cross-multiplied: 4(2+p)*num = (2-p)*den. -/
theorem cform_neg_half : 4 * (2 + (-1)) * 3 = (2 - (-1)) * 4 := by decide
theorem cform_zero : 4 * (2 + 0) * 1 = (2 - 0) * 4 := by decide
theorem cform_pos_half : 4 * (2 + 1) * 1 = (2 - 1) * 12 := by decide

-- ---------------------------------------------------- true even-k gaps + obstructions
def eta4 : Zs := ⟨2, -1, 1⟩   -- sqrt(2) - 1
def eta6 : Zs := ⟨3, 2, -1⟩   -- 2 - sqrt(3)

theorem eta4_sq : eta4 * eta4 = ⟨2, 3, -2⟩ := by decide
theorem eta6_sq : eta6 * eta6 = ⟨3, 7, -4⟩ := by decide
theorem eta4_sq_irrational : (eta4 * eta4).b ≠ 0 := by decide
theorem eta6_sq_irrational : (eta6 * eta6).b ≠ 0 := by decide
/-- eta_4 != 1/2 (cleared: 2 eta_4 != 1). -/
theorem eta4_ne_half : Zs.smul 2 eta4 ≠ Zs.ofInt 2 1 := by decide
/-- eta_6 != sqrt(3)/6 (cleared: 6 eta_6 != sqrt(3)). -/
theorem eta6_ne_oddform : Zs.smul 6 eta6 ≠ t6 := by decide
/-- Rational-squaring refutation witnesses: sqrt(2)=3/2 => 9=8 (false);
    2-sqrt(3)=sqrt(3)/6 => sqrt(3)=12/7 => 147=144 (false). -/
theorem refute_sqrt2_three_halves : (3 : Int) * 3 ≠ 2 * 4 := by decide
theorem refute_sqrt3_twelve_sevenths : (3 : Int) * 49 ≠ 12 * 12 := by decide
/-- Strict gap witnesses: eta_4 < 1/2 (8<9) and eta_6 < sqrt(3)/6 (144<147). -/
theorem eta4_lt_half_witness : (2 : Int) * 2 * 2 < 3 * 3 := by decide
theorem eta6_lt_oddform_witness : (12 : Int) * 12 < 3 * 49 := by decide

-- ---------------------------------------------------- finite circulant / Radon spectra
/-- k=3: 2S/sqrt(3) = J - I.  Exact eigenvector identities over Int. -/
def A3 : List (List Int) := [[0,1,1],[1,0,1],[1,1,0]]
theorem radon_k3_eig :
    matVecL A3 [1,1,1] = [2,2,2] ∧
    matVecL A3 [1,-1,0] = [-1,1,0] ∧
    matVecL A3 [1,0,-1] = [-1,0,1] := by decide
/-- k=3 cleared eigenvalues 2 lambda: 2sqrt(3), -sqrt(3), -sqrt(3); trace 0;
    eta_3 = -lambda_1 = sqrt(3)/2 (2 eta_3 = t3). -/
theorem radon_k3_spectrum :
    (⟨3,0,2⟩ : Zs) + ⟨3,0,-1⟩ + ⟨3,0,-1⟩ = ⟨3,0,0⟩ ∧
    Zs.neg (⟨3,0,-1⟩ : Zs) = t3 := by
  constructor
  · decide
  · decide

/-- k=4: 2S = circ(0, sqrt2, 2, sqrt2) over Z[sqrt2]. -/
def S4 : List (List Zs) :=
  let z : Zs := ⟨2,0,0⟩
  let s : Zs := ⟨2,0,1⟩; let t : Zs := ⟨2,2,0⟩
  [[z,s,t,s],[s,z,s,t],[t,s,z,s],[s,t,s,z]]
def v40 : List Zs := [⟨2,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩]
def v42 : List Zs := [⟨2,1,0⟩,⟨2,-1,0⟩,⟨2,1,0⟩,⟨2,-1,0⟩]
def v41 : List Zs := [⟨2,1,0⟩,⟨2,0,0⟩,⟨2,-1,0⟩,⟨2,0,0⟩]
theorem radon_k4_eig0 :
    matVecL S4 v40 = [⟨2,2,2⟩,⟨2,2,2⟩,⟨2,2,2⟩,⟨2,2,2⟩] := by decide
theorem radon_k4_eig2 :
    matVecL S4 v42 = [⟨2,2,-2⟩,⟨2,-2,2⟩,⟨2,2,-2⟩,⟨2,-2,2⟩] := by decide
theorem radon_k4_eig1 :
    matVecL S4 v41 = [⟨2,-2,0⟩,⟨2,0,0⟩,⟨2,2,0⟩,⟨2,0,0⟩] := by decide

/-- k=6: 2S = circ(0,1,sqrt3,2,sqrt3,1) over Z[sqrt3]. -/
def S6 : List (List Zs) :=
  let z : Zs := ⟨3,0,0⟩; let o : Zs := ⟨3,1,0⟩
  let s : Zs := ⟨3,0,1⟩; let t : Zs := ⟨3,2,0⟩
  [[z,o,s,t,s,o],[o,z,o,s,t,s],[s,o,z,o,s,t],
   [t,s,o,z,o,s],[s,t,s,o,z,o],[o,s,t,s,o,z]]
def v60 : List Zs := [⟨3,1,0⟩,⟨3,1,0⟩,⟨3,1,0⟩,⟨3,1,0⟩,⟨3,1,0⟩,⟨3,1,0⟩]
def v63 : List Zs := [⟨3,1,0⟩,⟨3,-1,0⟩,⟨3,1,0⟩,⟨3,-1,0⟩,⟨3,1,0⟩,⟨3,-1,0⟩]
theorem radon_k6_eig0 :
    matVecL S6 v60 =
    [⟨3,4,2⟩,⟨3,4,2⟩,⟨3,4,2⟩,⟨3,4,2⟩,⟨3,4,2⟩,⟨3,4,2⟩] := by decide
theorem radon_k6_eig3 :
    matVecL S6 v63 =
    [⟨3,-4,2⟩,⟨3,4,-2⟩,⟨3,-4,2⟩,⟨3,4,-2⟩,⟨3,-4,2⟩,⟨3,4,-2⟩] := by decide
/-- eta_6 = -lambda_3 = 2 - sqrt(3); cleared 2 lambda_3 = -4 + 2 sqrt(3). -/
theorem radon_k6_eta : Zs.smul 2 eta6 = ⟨3,4,-2⟩ := by decide
theorem radon_k4_eta : Zs.smul 2 eta4 = ⟨2,-2,2⟩ := by decide
