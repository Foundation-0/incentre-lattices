/-
  IncentreQuadSimplex.lean
  Standalone pure-Init Lean 4: no imports, no unproved gaps, no axioms at all.
  The core `Int` ring lemmas depend on `propext`, so section 1 rebuilds the
  commutative ring laws of `Int` from `Nat`, and section 2 builds a verified
  reflective polynomial identity checker on top of them.
-/
set_option autoImplicit false
namespace Incentre.QuadSimplex

/-! ## 1. Axiom-free commutative ring laws for `Int` -/

theorem nadd4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d]
theorem nldist (a b c : Nat) : a * (b + c) = a * b + a * c := Nat.left_distrib a b c
theorem nrdist (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, nldist, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nmassoc (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl
  | c+1 => by
    show a * b * c + a * b = a * (b * c + b)
    rw [nldist, nmassoc a b c]

abbrev D (a b : Nat) : Int := Int.subNatNat a b

theorem D_succ (a b : Nat) : D (a+1) (b+1) = D a b := by
  show Int.subNatNat (a+1) (b+1) = Int.subNatNat a b
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
theorem D_cancel (a b : Nat) : ∀ k, D (a+k) (b+k) = D a b
  | 0 => rfl
  | k+1 => (D_succ (a+k) (b+k)).trans (D_cancel a b k)
theorem D_pos (k : Nat) : D k 0 = Int.ofNat k := by
  show Int.subNatNat k 0 = _
  unfold Int.subNatNat
  rw [Nat.zero_sub]; rfl
theorem D_neg (k : Nat) : D 0 (k+1) = Int.negSucc k := rfl
theorem D_cases (a b : Nat) : (∃ k, a = k + b) ∨ (∃ k, b = (k+1) + a) := by
  induction a generalizing b with
  | zero => cases b with
    | zero => exact Or.inl ⟨0, rfl⟩
    | succ b => exact Or.inr ⟨b, rfl⟩
  | succ a ih => cases b with
    | zero => exact Or.inl ⟨a+1, rfl⟩
    | succ b => cases ih b with
      | inl h => exact h.elim fun k hk => Or.inl ⟨k, congrArg Nat.succ hk⟩
      | inr h => exact h.elim fun k hk => Or.inr ⟨k, congrArg Nat.succ hk⟩
theorem D_c0 (k b : Nat) : D (k+b) b = Int.ofNat k := by
  have h := D_cancel k 0 b
  rw [Nat.zero_add] at h; exact h.trans (D_pos k)
theorem D_c1 (k a : Nat) : D a ((k+1)+a) = Int.negSucc k := by
  have h := D_cancel 0 (k+1) a
  rw [Nat.zero_add] at h; exact h
theorem D_rep (x : Int) : ∃ a b, x = D a b := by
  cases x with
  | ofNat k => exact ⟨k, 0, (D_pos k).symm⟩
  | negSucc k => exact ⟨0, k+1, rfl⟩

theorem D_add (a b c d : Nat) : D a b + D c d = D (a+c) (b+d) := by
  cases D_cases a b with
  | inl h => cases h with | intro k h => cases D_cases c d with
    | inl g => cases g with | intro l g =>
      subst h; subst g
      rw [D_c0, D_c0, nadd4, D_c0]; rfl
    | inr g => cases g with | intro l g =>
      subst h; subst g
      rw [D_c0, D_c1, Nat.add_assoc k b c, Nat.add_comm b ((l+1)+c), Nat.add_assoc (l+1) c b,
        Nat.add_comm c b, D_cancel]; rfl
  | inr h => cases h with | intro k h => cases D_cases c d with
    | inl g => cases g with | intro l g =>
      subst h; subst g
      rw [D_c0, D_c1, Nat.add_comm a (l+d), Nat.add_assoc l d a, Nat.add_assoc (k+1) a d,
        Nat.add_comm d a, D_cancel]; rfl
    | inr g => cases g with | intro l g =>
      subst h; subst g
      rw [D_c1, D_c1, nadd4]
      have e : (k+1) + (l+1) = (k+l+1)+1 := by
        rw [Nat.add_assoc k 1, Nat.add_comm 1, ← Nat.add_assoc k (l+1) 1]; rfl
      rw [e, D_c1]; rfl

theorem D_negate (a b : Nat) : -(D a b) = D b a := by
  cases D_cases a b with
  | inl h => cases h with | intro k h =>
    subst h; rw [D_c0]
    cases k with
    | zero => rw [Nat.zero_add]; exact ((D_cancel 0 0 b).symm.trans (by rw [Nat.zero_add]))
    | succ k => rw [D_c1]; rfl
  | inr h => cases h with | intro k h =>
    subst h; rw [D_c1, D_c0]; rfl

theorem D_mul_l (k c d : Nat) : Int.ofNat k * D c d = D (k*c) (k*d) := by
  cases D_cases c d with
  | inl g => cases g with | intro l g =>
    subst g; rw [D_c0, nldist, D_c0]; rfl
  | inr g => cases g with | intro l g =>
    subst g; rw [D_c1, nldist]
    have h := D_cancel 0 (k*(l+1)) (k*c)
    rw [Nat.zero_add] at h; rw [h]
    show Int.negOfNat (k*(l+1)) = _
    cases k*(l+1) with
    | zero => rfl
    | succ m => rfl
theorem D_mul_r (k c d : Nat) : Int.negSucc k * D c d = D ((k+1)*d) ((k+1)*c) := by
  cases D_cases c d with
  | inl g => cases g with | intro l g =>
    subst g; rw [D_c0, nldist]
    have h := D_cancel 0 ((k+1)*l) ((k+1)*d)
    rw [Nat.zero_add] at h; rw [h]
    show Int.negOfNat ((k+1)*l) = _
    cases (k+1)*l with
    | zero => rfl
    | succ m => rfl
  | inr g => cases g with | intro l g =>
    subst g; rw [D_c1, nldist, D_c0]; rfl
theorem D_mul (a b c d : Nat) : D a b * D c d = D (a*c + b*d) (a*d + b*c) := by
  cases D_cases a b with
  | inl h => cases h with | intro k h =>
    subst h
    rw [D_c0, D_mul_l, nrdist, nrdist, Nat.add_assoc, Nat.add_assoc, Nat.add_comm (b*d) (b*c), D_cancel]
  | inr h => cases h with | intro k h =>
    subst h
    rw [D_c1, D_mul_r, nrdist (k+1) a d, nrdist (k+1) a c, Nat.add_comm (a*c), Nat.add_comm (a*d),
      Nat.add_assoc, Nat.add_assoc, Nat.add_comm (a*d) (a*c), D_cancel]

theorem iadd_comm (x y : Int) : x + y = y + x := by
  cases D_rep x with | intro a h => cases h with | intro b h =>
  cases D_rep y with | intro c g => cases g with | intro d g =>
  subst h; subst g; rw [D_add, D_add, Nat.add_comm a, Nat.add_comm b]
theorem iadd_assoc (x y z : Int) : x + y + z = x + (y + z) := by
  cases D_rep x with | intro a h => cases h with | intro b h =>
  cases D_rep y with | intro c g => cases g with | intro d g =>
  cases D_rep z with | intro e i => cases i with | intro f i =>
  subst h; subst g; subst i
  rw [D_add, D_add, D_add, D_add, Nat.add_assoc, Nat.add_assoc]
theorem imul_comm (x y : Int) : x * y = y * x := by
  cases D_rep x with | intro a h => cases h with | intro b h =>
  cases D_rep y with | intro c g => cases g with | intro d g =>
  subst h; subst g
  rw [D_mul, D_mul, Nat.mul_comm a c, Nat.mul_comm b d, Nat.mul_comm a d, Nat.mul_comm b c,
    Nat.add_comm (d*a)]
theorem imul_assoc (x y z : Int) : x * y * z = x * (y * z) := by
  cases D_rep x with | intro a h => cases h with | intro b h =>
  cases D_rep y with | intro c g => cases g with | intro d g =>
  cases D_rep z with | intro e i => cases i with | intro f i =>
  subst h; subst g; subst i
  rw [D_mul, D_mul, D_mul, D_mul]
  have key : ∀ e f : Nat, (a*c+b*d)*e + (a*d+b*c)*f = a*(c*e+d*f) + b*(c*f+d*e) := by
    intro e f
    rw [nrdist, nrdist, nldist, nldist, nadd4, nmassoc, nmassoc, nmassoc,
      nmassoc, Nat.add_comm (b*(d*e))]
  rw [key e f, key f e]
theorem imul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  cases D_rep x with | intro a h => cases h with | intro b h =>
  cases D_rep y with | intro c g => cases g with | intro d g =>
  cases D_rep z with | intro e i => cases i with | intro f i =>
  subst h; subst g; subst i
  rw [D_mul, D_mul, D_add, D_add, D_mul, nldist, nldist, nldist, nldist, nadd4, nadd4 (a*d)]
theorem iadd_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [imul_comm, imul_add, imul_comm z x, imul_comm z y]
theorem iadd_zero (x : Int) : x + 0 = x := by cases x <;> rfl
theorem izero_add (x : Int) : 0 + x = x := (iadd_comm 0 x).trans (iadd_zero x)
theorem imul_zero (x : Int) : x * 0 = 0 := by cases x <;> rfl
theorem izero_mul (x : Int) : 0 * x = 0 := (imul_comm 0 x).trans (imul_zero x)
theorem ione_mul (x : Int) : 1 * x = x := by
  cases D_rep x with | intro a h => cases h with | intro b h =>
  subst h
  have := D_mul_l 1 a b
  rw [Nat.one_mul, Nat.one_mul] at this; exact this
theorem imul_one (x : Int) : x * 1 = x := (imul_comm x 1).trans (ione_mul x)
theorem iadd_neg (x : Int) : x + -x = 0 := by
  cases D_rep x with | intro a h => cases h with | intro b h =>
  subst h
  rw [D_negate, D_add, Nat.add_comm b a]
  have := D_cancel 0 0 (a+b)
  rw [Nat.zero_add] at this; exact this
theorem iadd4 (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [iadd_assoc, iadd_assoc, ← iadd_assoc b c d, iadd_comm b c, iadd_assoc c b d]
theorem ineg_eq (x : Int) : -x = (-1) * x := by
  have h : x + (-1) * x = 0 := by
    have := iadd_mul 1 (-1) x
    rw [ione_mul] at this; exact this.symm.trans (izero_mul x)
  have h2 : -x + (x + (-1)*x) = -x := by rw [h, iadd_zero]
  rw [← iadd_assoc, iadd_comm (-x) x, iadd_neg, izero_add] at h2
  exact h2.symm
theorem eq_of_sub (x y : Int) (h : x + (-1) * y = 0) : x = y := by
  have h2 : (x + (-1)*y) + y = y := by rw [h, izero_add]
  rw [iadd_assoc, ← ineg_eq, iadd_comm (-y) y, iadd_neg, iadd_zero] at h2
  exact h2

/-! ## 2. Verified reflective checker for polynomial identities over `Int` -/

inductive E where
  | v : Nat → E
  | c : Int → E
  | add : E → E → E
  | sub : E → E → E
  | mul : E → E → E
  | neg : E → E
instance : Add E := ⟨E.add⟩
instance : Sub E := ⟨E.sub⟩
instance : Mul E := ⟨E.mul⟩
instance : Neg E := ⟨E.neg⟩
instance (n : Nat) : OfNat E n := ⟨E.c (Int.ofNat n)⟩

def look : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, n+1 => look l n

def E.eval (r : List Int) : E → Int
  | .v n => look r n
  | .c k => k
  | .add a b => a.eval r + b.eval r
  | .sub a b => a.eval r - b.eval r
  | .mul a b => a.eval r * b.eval r
  | .neg a => - a.eval r

inductive P where
  | nil : P
  | cons : Int → List Nat → P → P

def mEv (r : List Int) : List Nat → Int
  | [] => 1
  | x :: m => look r x * mEv r m
def pEv (r : List Int) : P → Int
  | .nil => 0
  | .cons k m p => k * mEv r m + pEv r p

def meq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: a, y :: b => cond (Nat.beq x y) (meq a b) false
  | [], _ :: _ => false
  | _ :: _, [] => false
def insV (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: m => cond (Nat.ble x y) (x :: y :: m) (y :: insV x m)
def mmul : List Nat → List Nat → List Nat
  | [], m => m
  | x :: a, m => insV x (mmul a m)
def ins (k : Int) (m : List Nat) : P → P
  | .nil => .cons k m .nil
  | .cons k' m' p => cond (meq m m') (.cons (k + k') m' p) (.cons k' m' (ins k m p))
def padd : P → P → P
  | .nil, q => q
  | .cons k m p, q => ins k m (padd p q)
def pscale (k : Int) (m : List Nat) : P → P
  | .nil => .nil
  | .cons k' m' p => .cons (k * k') (mmul m m') (pscale k m p)
def pmul : P → P → P
  | .nil, _ => .nil
  | .cons k m p, q => padd (pscale k m q) (pmul p q)
def norm : E → P
  | .v n => .cons 1 [n] .nil
  | .c k => .cons k [] .nil
  | .add a b => padd (norm a) (norm b)
  | .sub a b => padd (norm a) (pscale (-1) [] (norm b))
  | .mul a b => pmul (norm a) (norm b)
  | .neg a => pscale (-1) [] (norm a)
def isZ : P → Bool
  | .nil => true
  | .cons (Int.ofNat 0) _ p => isZ p
  | .cons (Int.ofNat (_+1)) _ _ => false
  | .cons (Int.negSucc _) _ _ => false

theorem meq_eq : ∀ a b, meq a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | x :: a, y :: b, h => by
    change cond (Nat.beq x y) (meq a b) false = true at h
    cases hx : Nat.beq x y with
    | true => rw [hx] at h; rw [Nat.eq_of_beq_eq_true hx, meq_eq a b h]
    | false => rw [hx] at h; exact Bool.noConfusion h
theorem mlc (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← imul_assoc, imul_comm a b, imul_assoc]
theorem insV_ev (r : List Int) (x : Nat) : ∀ m, mEv r (insV x m) = look r x * mEv r m
  | [] => rfl
  | y :: m => by
    show mEv r (cond (Nat.ble x y) (x :: y :: m) (y :: insV x m)) = _
    cases Nat.ble x y with
    | true => rfl
    | false =>
      show look r y * mEv r (insV x m) = look r x * (look r y * mEv r m)
      rw [insV_ev r x m, mlc]
theorem mmul_ev (r : List Int) (b : List Nat) : ∀ a, mEv r (mmul a b) = mEv r a * mEv r b
  | [] => (ione_mul _).symm
  | x :: a => by
    show mEv r (insV x (mmul a b)) = (look r x * mEv r a) * mEv r b
    rw [insV_ev, mmul_ev r b a, imul_assoc]
theorem ins_ev (r : List Int) (k : Int) (m : List Nat) : ∀ p, pEv r (ins k m p) = k * mEv r m + pEv r p
  | .nil => rfl
  | .cons k' m' p => by
    show pEv r (cond (meq m m') (.cons (k + k') m' p) (.cons k' m' (ins k m p))) = _
    cases h : meq m m' with
    | true =>
      show (k + k') * mEv r m' + pEv r p = k * mEv r m + (k' * mEv r m' + pEv r p)
      rw [meq_eq m m' h, iadd_mul, iadd_assoc]
    | false =>
      show k' * mEv r m' + pEv r (ins k m p) = k * mEv r m + (k' * mEv r m' + pEv r p)
      rw [ins_ev r k m p, ← iadd_assoc, ← iadd_assoc, iadd_comm (k' * mEv r m')]
theorem padd_ev (r : List Int) (q : P) : ∀ p, pEv r (padd p q) = pEv r p + pEv r q
  | .nil => (izero_add _).symm
  | .cons k m p => by
    show pEv r (ins k m (padd p q)) = (k * mEv r m + pEv r p) + pEv r q
    rw [ins_ev, padd_ev r q p, iadd_assoc]
theorem pscale_ev (r : List Int) (k : Int) (m : List Nat) :
    ∀ p, pEv r (pscale k m p) = (k * mEv r m) * pEv r p
  | .nil => (imul_zero _).symm
  | .cons k' m' p => by
    show (k * k') * mEv r (mmul m m') + pEv r (pscale k m p)
      = (k * mEv r m) * (k' * mEv r m' + pEv r p)
    rw [mmul_ev, pscale_ev r k m p, imul_add, imul_assoc k k', mlc k' (mEv r m), ← imul_assoc k (mEv r m)]
theorem pmul_ev (r : List Int) (q : P) : ∀ p, pEv r (pmul p q) = pEv r p * pEv r q
  | .nil => (izero_mul _).symm
  | .cons k m p => by
    show pEv r (padd (pscale k m q) (pmul p q)) = (k * mEv r m + pEv r p) * pEv r q
    rw [padd_ev, pscale_ev, pmul_ev r q p, iadd_mul]
theorem neg1_ev (r : List Int) (p : P) : pEv r (pscale (-1) [] p) = - pEv r p := by
  rw [pscale_ev, ineg_eq (pEv r p)]; rfl
theorem norm_ev (r : List Int) : ∀ e, pEv r (norm e) = e.eval r
  | .v n => by
    show 1 * (look r n * 1) + 0 = look r n
    rw [iadd_zero, ione_mul, imul_one]
  | .c k => by
    show k * 1 + 0 = k
    rw [iadd_zero, imul_one]
  | .add a b => by
    show pEv r (padd (norm a) (norm b)) = a.eval r + b.eval r
    rw [padd_ev, norm_ev r a, norm_ev r b]
  | .sub a b => by
    show pEv r (padd (norm a) (pscale (-1) [] (norm b))) = a.eval r + -(b.eval r)
    rw [padd_ev, neg1_ev, norm_ev r a, norm_ev r b]
  | .mul a b => by
    show pEv r (pmul (norm a) (norm b)) = a.eval r * b.eval r
    rw [pmul_ev, norm_ev r a, norm_ev r b]
  | .neg a => by
    show pEv r (pscale (-1) [] (norm a)) = - a.eval r
    rw [neg1_ev, norm_ev r a]
theorem isZ_ev (r : List Int) : ∀ p, isZ p = true → pEv r p = 0
  | .nil, _ => rfl
  | .cons (Int.ofNat 0) m p, h => by
    show 0 * mEv r m + pEv r p = 0
    rw [izero_mul, izero_add]; exact isZ_ev r p h
  | .cons (Int.ofNat (_+1)) _ _, h => Bool.noConfusion h
  | .cons (Int.negSucc _) _ _, h => Bool.noConfusion h
/-- Soundness: a passed normal-form check proves the identity for every integer assignment. -/
theorem ring_id (r : List Int) (a b : E) (h : isZ (norm (a - b)) = true) : a.eval r = b.eval r := by
  apply eq_of_sub
  have := (norm_ev r (a - b)).symm.trans (isZ_ev r _ h)
  rw [← ineg_eq]; exact this
abbrev x0 : E := .v 0
abbrev x1 : E := .v 1
abbrev x2 : E := .v 2
abbrev x3 : E := .v 3
abbrev x4 : E := .v 4
abbrev x5 : E := .v 5
abbrev x6 : E := .v 6
abbrev x7 : E := .v 7
abbrev x8 : E := .v 8
abbrev x9 : E := .v 9
abbrev x10 : E := .v 10
abbrev x11 : E := .v 11
abbrev x12 : E := .v 12
abbrev x13 : E := .v 13
abbrev x14 : E := .v 14

/-! ## 3. Signed area: affine invariance and the diagonal cross-ratio theorem -/

/-- Twice the signed area of a triangle, polymorphic so that it can be reified. -/
def area2 {R : Type} [Sub R] [Mul R] (ax ay bx b_y cx cy : R) : R :=
  (bx - ax) * (cy - ay) - (b_y - ay) * (cx - ax)

theorem area2_affine (p q r s u v ax ay bx b_y cx cy : Int) :
    area2 (p*ax+q*ay+u) (r*ax+s*ay+v) (p*bx+q*b_y+u) (r*bx+s*b_y+v) (p*cx+q*cy+u) (r*cx+s*cy+v)
      = (p*s - q*r) * area2 ax ay bx b_y cx cy :=
  ring_id [p,q,r,s,u,v,ax,ay,bx,b_y,cx,cy]
    (area2 (x0*x6+x1*x7+x4) (x2*x6+x3*x7+x5) (x0*x8+x1*x9+x4) (x2*x8+x3*x9+x5)
      (x0*x10+x1*x11+x4) (x2*x10+x3*x11+x5))
    ((x0*x3 - x1*x2) * area2 x6 x7 x8 x9 x10 x11) (by decide +kernel)

/-- Unconditional defect identity: valid for ANY five points `A B C D P`. -/
theorem quad_defect (ax ay bx b_y cx cy dx dy px py : Int) :
    area2 ax ay bx b_y px py * area2 cx cy dx dy px py
      - area2 bx b_y cx cy px py * area2 dx dy ax ay px py
      = area2 ax ay cx cy px py * area2 bx b_y dx dy px py :=
  ring_id [ax,ay,bx,b_y,cx,cy,dx,dy,px,py]
    (area2 x0 x1 x2 x3 x8 x9 * area2 x4 x5 x6 x7 x8 x9
      - area2 x2 x3 x4 x5 x8 x9 * area2 x6 x7 x0 x1 x8 x9)
    (area2 x0 x1 x4 x5 x8 x9 * area2 x2 x3 x6 x7 x8 x9) (by decide +kernel)

theorem eq_of_sub_zero (x y : Int) (h : x - y = 0) : x = y := by
  apply eq_of_sub; rw [← ineg_eq]; exact h

/-- Cross-ratio theorem. One diagonal through `P` already suffices. -/
theorem quad_cross_ratio (ax ay bx b_y cx cy dx dy px py : Int)
    (h : area2 ax ay cx cy px py = 0 ∨ area2 bx b_y dx dy px py = 0) :
    area2 ax ay bx b_y px py * area2 cx cy dx dy px py
      = area2 bx b_y cx cy px py * area2 dx dy ax ay px py := by
  apply eq_of_sub_zero
  rw [quad_defect]
  cases h with
  | inl h => rw [h, izero_mul]
  | inr h => rw [h, imul_zero]

/-- `quadDen = (C - A) x (D - B)`: the common denominator of the diagonal intersection. -/
def quadDen {R : Type} [Sub R] [Mul R] (ax ay bx b_y cx cy dx dy : R) : R :=
  (cx - ax) * (dy - b_y) - (cy - ay) * (dx - bx)
/-- Homogeneous numerators: `P = (interX / quadDen, interY / quadDen)`. -/
def interX {R : Type} [Add R] [Sub R] [Mul R] (ax ay bx b_y cx cy dx dy : R) : R :=
  quadDen ax ay bx b_y cx cy dx dy * ax + area2 ax ay bx b_y dx dy * (cx - ax)
def interY {R : Type} [Add R] [Sub R] [Mul R] (ax ay bx b_y cx cy dx dy : R) : R :=
  quadDen ax ay bx b_y cx cy dx dy * ay + area2 ax ay bx b_y dx dy * (cy - ay)

/-- Any point `n A + s (C - A)` is collinear with `n A`, `n C`. -/
theorem on_line (n s ax ay cx cy : Int) :
    area2 (n*ax) (n*ay) (n*cx) (n*cy) (n*ax + s*(cx-ax)) (n*ay + s*(cy-ay)) = 0 :=
  ring_id [n,s,ax,ay,cx,cy]
    (area2 (x0*x2) (x0*x3) (x0*x4) (x0*x5) (x0*x2 + x1*(x4-x2)) (x0*x3 + x1*(x5-x3))) 0
    (by decide +kernel)
/-- The same point written from the other diagonal `BD`. -/
theorem interX_eq (ax ay bx b_y cx cy dx dy : Int) :
    interX ax ay bx b_y cx cy dx dy
      = quadDen ax ay bx b_y cx cy dx dy * bx + area2 ax ay bx b_y cx cy * (dx - bx) :=
  ring_id [ax,ay,bx,b_y,cx,cy,dx,dy] (interX x0 x1 x2 x3 x4 x5 x6 x7)
    (quadDen x0 x1 x2 x3 x4 x5 x6 x7 * x2 + area2 x0 x1 x2 x3 x4 x5 * (x6 - x2)) (by decide +kernel)
theorem interY_eq (ax ay bx b_y cx cy dx dy : Int) :
    interY ax ay bx b_y cx cy dx dy
      = quadDen ax ay bx b_y cx cy dx dy * b_y + area2 ax ay bx b_y cx cy * (dy - b_y) :=
  ring_id [ax,ay,bx,b_y,cx,cy,dx,dy] (interY x0 x1 x2 x3 x4 x5 x6 x7)
    (quadDen x0 x1 x2 x3 x4 x5 x6 x7 * x3 + area2 x0 x1 x2 x3 x4 x5 * (x7 - x3)) (by decide +kernel)
/-- The explicit point lies on both diagonals (after clearing `quadDen`). -/
theorem inter_on_diagonals (ax ay bx b_y cx cy dx dy : Int) :
    let n := quadDen ax ay bx b_y cx cy dx dy
    let X := interX ax ay bx b_y cx cy dx dy
    let Y := interY ax ay bx b_y cx cy dx dy
    area2 (n*ax) (n*ay) (n*cx) (n*cy) X Y = 0 ∧ area2 (n*bx) (n*b_y) (n*dx) (n*dy) X Y = 0 := by
  refine ⟨on_line _ _ ax ay cx cy, ?_⟩
  rw [interX_eq, interY_eq]
  exact on_line _ _ bx b_y dx dy

/-- Hypothesis-free form: for ANY four integer points the four diagonal cells satisfy
    the cross-ratio law at the explicit intersection point. -/
theorem quad_cross_ratio_any_four_points (ax ay bx b_y cx cy dx dy : Int) :
    let n := quadDen ax ay bx b_y cx cy dx dy
    let X := interX ax ay bx b_y cx cy dx dy
    let Y := interY ax ay bx b_y cx cy dx dy
    area2 (n*ax) (n*ay) (n*bx) (n*b_y) X Y * area2 (n*cx) (n*cy) (n*dx) (n*dy) X Y
      = area2 (n*bx) (n*b_y) (n*cx) (n*cy) X Y * area2 (n*dx) (n*dy) (n*ax) (n*ay) X Y :=
  quad_cross_ratio _ _ _ _ _ _ _ _ _ _ (Or.inl (inter_on_diagonals ax ay bx b_y cx cy dx dy).1)

/-- Partition of a triangle by ANY point (no interior hypothesis for signed area). -/
theorem triangle_partition (ax ay bx b_y cx cy px py : Int) :
    area2 px py ax ay bx b_y + area2 px py bx b_y cx cy + area2 px py cx cy ax ay
      = area2 ax ay bx b_y cx cy :=
  ring_id [ax,ay,bx,b_y,cx,cy,px,py]
    (area2 x6 x7 x0 x1 x2 x3 + area2 x6 x7 x2 x3 x4 x5 + area2 x6 x7 x4 x5 x0 x1)
    (area2 x0 x1 x2 x3 x4 x5) (by decide +kernel)

/-- Sliding `P` to `(b-a) P + a V` (parameter `t = a/b`), cleared by `b`. -/
theorem triangle_ray_slide (a b ax ay bx b_y cx cy px py : Int) :
    let X := (b-a)*px + a*ax
    let Y := (b-a)*py + a*ay
    area2 X Y (b*bx) (b*b_y) (b*cx) (b*cy)
        = b * ((b-a) * area2 px py bx b_y cx cy + a * area2 ax ay bx b_y cx cy)
    ∧ area2 X Y (b*cx) (b*cy) (b*ax) (b*ay) = b * ((b-a) * area2 px py cx cy ax ay)
    ∧ area2 X Y (b*ax) (b*ay) (b*bx) (b*b_y) = b * ((b-a) * area2 px py ax ay bx b_y) :=
  let X := (x1-x0)*x8 + x0*x2
  let Y := (x1-x0)*x9 + x0*x3
  let r := [a,b,ax,ay,bx,b_y,cx,cy,px,py]
  ⟨ring_id r (area2 X Y (x1*x4) (x1*x5) (x1*x6) (x1*x7))
     (x1 * ((x1-x0) * area2 x8 x9 x4 x5 x6 x7 + x0 * area2 x2 x3 x4 x5 x6 x7)) (by decide +kernel),
   ring_id r (area2 X Y (x1*x6) (x1*x7) (x1*x2) (x1*x3))
     (x1 * ((x1-x0) * area2 x8 x9 x6 x7 x2 x3)) (by decide +kernel),
   ring_id r (area2 X Y (x1*x2) (x1*x3) (x1*x4) (x1*x5))
     (x1 * ((x1-x0) * area2 x8 x9 x2 x3 x4 x5)) (by decide +kernel)⟩

/-- Six times the signed volume of a tetrahedron. -/
def vol6 {R : Type} [Add R] [Sub R] [Mul R] (ax ay az bx b_y bz cx cy cz dx dy dz : R) : R :=
  (bx-ax)*((cy-ay)*(dz-az)-(cz-az)*(dy-ay)) - (b_y-ay)*((cx-ax)*(dz-az)-(cz-az)*(dx-ax))
    + (bz-az)*((cx-ax)*(dy-ay)-(cy-ay)*(dx-ax))

theorem tetra_partition (ax ay az bx b_y bz cx cy cz dx dy dz px py pz : Int) :
    vol6 px py pz bx b_y bz cx cy cz dx dy dz + vol6 ax ay az px py pz cx cy cz dx dy dz
      + vol6 ax ay az bx b_y bz px py pz dx dy dz + vol6 ax ay az bx b_y bz cx cy cz px py pz
      = vol6 ax ay az bx b_y bz cx cy cz dx dy dz :=
  ring_id [ax,ay,az,bx,b_y,bz,cx,cy,cz,dx,dy,dz,px,py,pz]
    (vol6 x12 x13 x14 x3 x4 x5 x6 x7 x8 x9 x10 x11 + vol6 x0 x1 x2 x12 x13 x14 x6 x7 x8 x9 x10 x11
      + vol6 x0 x1 x2 x3 x4 x5 x12 x13 x14 x9 x10 x11 + vol6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x12 x13 x14)
    (vol6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11) (by decide +kernel)

/-! ## 4. Finite sums -/

def sum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => sum n f + f n

theorem sum_congr {f g : Nat → Int} : ∀ n, (∀ i, i < n → f i = g i) → sum n f = sum n g
  | 0, _ => rfl
  | n+1, h => by
    show sum n f + f n = sum n g + g n
    rw [sum_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
theorem sum_add (f g : Nat → Int) : ∀ n, sum n (fun i => f i + g i) = sum n f + sum n g
  | 0 => rfl
  | n+1 => by
    show sum n (fun i => f i + g i) + (f n + g n) = (sum n f + f n) + (sum n g + g n)
    rw [sum_add f g n, iadd4]
theorem sum_mul (a : Int) (f : Nat → Int) : ∀ n, sum n (fun i => a * f i) = a * sum n f
  | 0 => (imul_zero a).symm
  | n+1 => by
    show sum n (fun i => a * f i) + a * f n = a * (sum n f + f n)
    rw [sum_mul a f n, imul_add]
theorem sum_zero : ∀ n, sum n (fun _ => 0) = 0
  | 0 => rfl
  | n+1 => by show sum n (fun _ => 0) + 0 = 0; rw [sum_zero n]; rfl
/-- Kronecker sum. -/
theorem sum_delta (i : Nat) (a : Int) : ∀ n, i < n → sum n (fun j => if j = i then a else 0) = a
  | 0, h => absurd h (Nat.not_lt_zero i)
  | n+1, h => by
    show sum n (fun j => if j = i then a else 0) + (if n = i then a else 0) = a
    cases Nat.decEq n i with
    | isTrue e =>
      subst e
      rw [ite_eq_left rfl, sum_congr (g := fun _ => 0) n (fun j hj => ite_eq_right (Nat.ne_of_lt hj)),
        sum_zero, izero_add]
    | isFalse e =>
      rw [ite_eq_right e, iadd_zero]
      exact sum_delta i a n (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) (fun q => e q.symm))
/-- Replacing the `i`-th summand. -/
theorem sum_repl (f : Nat → Int) (i : Nat) (a : Int) (n : Nat) (h : i < n) :
    sum n (fun j => if j = i then a else f j) = sum n f + (a - f i) := by
  rw [← sum_delta i (a - f i) n h, ← sum_add]
  apply sum_congr; intro j _
  cases Nat.decEq j i with
  | isTrue e =>
    subst e; rw [ite_eq_left rfl, ite_eq_left rfl]
    exact ring_id [a, f j] x0 (x1 + (x0 - x1)) (by decide +kernel)
  | isFalse e => rw [ite_eq_right e, ite_eq_right e, iadd_zero]

/-! ## 5. General `d`: volume forms on `n = d+1` homogeneous rows -/

abbrev Mat := Nat → Nat → Int
def setR (M : Mat) (i : Nat) (u : Nat → Int) : Mat := fun r c => if r = i then u c else M r c
def comb (n : Nat) (w : Nat → Int) (M : Mat) : Nat → Int := fun c => sum n (fun j => w j * M j c)

/-- An alternating multilinear form in `n` rows (every scalar multiple of the determinant). -/
structure VolForm (n : Nat) where
  vol : Mat → Int
  congr : ∀ M N : Mat, (∀ i, i < n → ∀ c, M i c = N i c) → vol M = vol N
  add : ∀ M i u v, i < n → vol (setR M i (fun c => u c + v c)) = vol (setR M i u) + vol (setR M i v)
  smul : ∀ M i a u, i < n → vol (setR M i (fun c => a * u c)) = a * vol (setR M i u)
  alt : ∀ M i j, i < n → j < n → i ≠ j → (∀ c, M i c = M j c) → vol M = 0

theorem setR_congr (M : Mat) (i : Nat) (u v : Nat → Int) (h : ∀ c, u c = v c) (r c : Nat) :
    setR M i u r c = setR M i v r c := by
  show (if r = i then u c else M r c) = (if r = i then v c else M r c)
  rw [h c]
theorem setR_self (M : Mat) (i : Nat) (r c : Nat) : setR M i (M i) r c = M r c := by
  show (if r = i then M i c else M r c) = M r c
  cases Nat.decEq r i with
  | isTrue e => subst e; rw [ite_eq_left rfl]
  | isFalse e => rw [ite_eq_right e]

theorem vol_comb {n : Nat} (V : VolForm n) (M X : Mat) (w : Nat → Int) (i : Nat) (hi : i < n) :
    ∀ m, V.vol (setR M i (comb m w X)) = sum m (fun j => w j * V.vol (setR M i (X j)))
  | 0 => by
    exact (V.smul M i 0 (fun _ => 0) hi).trans (izero_mul _)
  | m+1 => by
    show V.vol (setR M i (fun c => comb m w X c + w m * X m c)) = _ + w m * V.vol (setR M i (X m))
    rw [V.add M i _ _ hi, V.smul M i _ _ hi, vol_comb V M X w i hi m]

/-- Cevian / Cramer law in every dimension: replacing vertex `i` by `P = sum w_j V_j`
    multiplies the volume by exactly `w_i`. -/
theorem simplex_cevian {n : Nat} (V : VolForm n) (M : Mat) (w : Nat → Int) (i : Nat) (hi : i < n) :
    V.vol (setR M i (comb n w M)) = w i * V.vol M := by
  rw [vol_comb V M M w i hi n, ← sum_delta i (w i * V.vol M) n hi]
  apply sum_congr; intro j hj
  cases Nat.decEq j i with
  | isTrue e => subst e; rw [ite_eq_left rfl, V.congr _ _ (fun r _ c => setR_self M j r c)]
  | isFalse e =>
    rw [ite_eq_right e, V.alt (setR M i (M j)) i j hi hj (fun q => e q.symm), imul_zero]
    intro c
    show (if i = i then M j c else M i c) = (if j = i then M j c else M j c)
    rw [ite_eq_left rfl, ite_eq_right e]

theorem simplex_partition {n : Nat} (V : VolForm n) (M : Mat) (w : Nat → Int) :
    sum n (fun i => V.vol (setR M i (comb n w M))) = sum n w * V.vol M := by
  rw [sum_congr n (fun i hi => simplex_cevian V M w i hi), imul_comm, ← sum_mul]
  exact sum_congr n (fun i _ => imul_comm _ _)

/-- Weights after sliding toward vertex `v` with `t = a/b`, cleared by `b * sum w`. -/
def slide (n : Nat) (a b : Int) (v : Nat) (w : Nat → Int) : Nat → Int :=
  fun j => (b - a) * w j + (if j = v then a * sum n w else 0)
theorem slide_sum (n : Nat) (a b : Int) (v : Nat) (w : Nat → Int) (hv : v < n) :
    sum n (slide n a b v w) = b * sum n w := by
  show sum n (fun j => (b - a) * w j + (if j = v then a * sum n w else 0)) = _
  rw [sum_add, sum_mul, sum_delta v _ n hv]
  exact ring_id [a, b, sum n w] ((x1 - x0) * x2 + x0 * x2) (x1 * x2) (by decide +kernel)
/-- Ray sliding: total is conserved (`b * sum w`), cells off the ray scale by `b - a`,
    the cell opposite `v` gets the affine image. -/
theorem simplex_ray_slide {n : Nat} (V : VolForm n) (M : Mat) (w : Nat → Int) (a b : Int)
    (v : Nat) (hv : v < n) :
    let cell := fun i => V.vol (setR M i (comb n (slide n a b v w) M))
    sum n cell = (b * sum n w) * V.vol M
    ∧ cell v = ((b - a) * w v + a * sum n w) * V.vol M
    ∧ ∀ i, i < n → i ≠ v → cell i = (b - a) * V.vol (setR M i (comb n w M)) := by
  refine ⟨?_, ?_, ?_⟩
  · show sum n (fun i => V.vol (setR M i (comb n (slide n a b v w) M))) = _
    rw [simplex_partition, slide_sum n a b v w hv]
  · show V.vol (setR M v (comb n (slide n a b v w) M)) = _
    rw [simplex_cevian V M _ v hv]
    show ((b - a) * w v + (if v = v then a * sum n w else 0)) * V.vol M = _
    rw [ite_eq_left rfl]
  · intro i hi hne
    show V.vol (setR M i (comb n (slide n a b v w) M)) = _
    rw [simplex_cevian V M _ i hi, simplex_cevian V M w i hi]
    show ((b - a) * w i + (if i = v then a * sum n w else 0)) * V.vol M = _
    rw [ite_eq_right hne, iadd_zero, imul_assoc]

/-! ## 6. Fractal `k`-level subdivision -/

def ipow (a : Int) : Nat → Int
  | 0 => 1
  | k+1 => ipow a k * a
theorem ipow_mul (a b : Int) : ∀ k, ipow (a * b) k = ipow a k * ipow b k
  | 0 => rfl
  | k+1 => by
    show ipow (a*b) k * (a*b) = (ipow a k * a) * (ipow b k * b)
    rw [ipow_mul a b k]
    exact ring_id [ipow a k, ipow b k, a, b] (x0*x1*(x2*x3)) ((x0*x2)*(x1*x3)) (by decide +kernel)

def scaleTo (s : Int) (M : Mat) (m : Nat) : Mat := fun r c => if r < m then s * M r c else M r c
theorem vol_scaleTo {n : Nat} (V : VolForm n) (s : Int) (M : Mat) :
    ∀ m, m ≤ n → V.vol (scaleTo s M m) = ipow s m * V.vol M
  | 0, _ => by
    show _ = 1 * _
    rw [ione_mul]
    exact V.congr _ _ (fun i _ c => ite_eq_right (Nat.not_lt_zero i))
  | m+1, h => by
    have e : V.vol (scaleTo s M (m+1)) = V.vol (setR (scaleTo s M m) m (fun c => s * M m c)) := by
      apply V.congr; intro i _ c
      show (if i < m+1 then s * M i c else M i c)
        = (if i = m then s * M m c else (if i < m then s * M i c else M i c))
      cases Nat.decEq i m with
      | isTrue q => subst q; rw [ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self i)]
      | isFalse q =>
        rw [ite_eq_right q]
        cases Nat.decLt i m with
        | isTrue l => rw [ite_eq_left l, ite_eq_left (Nat.lt_succ_of_lt l)]
        | isFalse l =>
          rw [ite_eq_right l, ite_eq_right (fun z => l (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ z) q))]
    have e2 : V.vol (setR (scaleTo s M m) m (M m)) = V.vol (scaleTo s M m) := by
      apply V.congr; intro i _ c
      show (if i = m then M m c else (if i < m then s * M i c else M i c)) = _
      cases Nat.decEq i m with
      | isTrue q => subst q; rw [ite_eq_left rfl]; exact (ite_eq_right (Nat.lt_irrefl i)).symm
      | isFalse q => rw [ite_eq_right q]; rfl
    rw [e, V.smul _ _ _ _ h, e2, vol_scaleTo V s M m (Nat.le_of_lt h)]
    show s * (ipow s m * V.vol M) = ipow s m * s * V.vol M
    rw [← imul_assoc, imul_comm s]
theorem vol_scale {n : Nat} (V : VolForm n) (s : Int) (M : Mat) :
    V.vol (fun r c => s * M r c) = ipow s n * V.vol M := by
  rw [← vol_scaleTo V s M n (Nat.le_refl n)]
  exact V.congr _ _ (fun i hi c => (ite_eq_left hi).symm)

/-- Child `i`: vertex `i` becomes `P`; all rows are put on the common scale `W = sum w`. -/
def child (n : Nat) (w : Nat → Int) (M : Mat) (i : Nat) : Mat :=
  fun r c => if r = i then comb n w M c else sum n w * M r c
/-- The descendant with address `l`. -/
def cell (n : Nat) (w : Nat → Int) (M : Mat) : List Nat → Mat
  | [] => M
  | i :: l => child n w (cell n w M l) i
def wprod (w : Nat → Int) : List Nat → Int
  | [] => 1
  | i :: l => w i * wprod w l
def Valid (n : Nat) : List Nat → Prop
  | [] => True
  | i :: l => i < n ∧ Valid n l

theorem comb_scale (n : Nat) (w : Nat → Int) (s : Int) (M : Mat) (c : Nat) :
    comb n w (fun r c => s * M r c) c = s * comb n w M c := by
  show sum n (fun j => w j * (s * M j c)) = s * sum n (fun j => w j * M j c)
  rw [← sum_mul]; exact sum_congr n (fun j _ => mlc _ _ _)
theorem vol_child {n : Nat} (V : VolForm n) (w : Nat → Int) (M : Mat) (i : Nat) (hi : i < n) :
    sum n w * V.vol (child n w M i) = (w i * ipow (sum n w) n) * V.vol M := by
  have h := simplex_cevian V (fun r c => sum n w * M r c) w i hi
  rw [vol_scale, V.congr _ _ (fun r _ c => setR_congr _ i _ _ (comb_scale n w (sum n w) M) r c),
    V.smul _ _ _ _ hi] at h
  rw [imul_assoc]; exact h

/-- Volume of every level-`k` cell, any dimension, any weights: with `W = sum w` and
    homogeneous scale `W^k`, the normalized volume ratio is `prod w / W^k`. -/
theorem fractal_cell_volume {n : Nat} (V : VolForm n) (w : Nat → Int) (M : Mat) :
    ∀ l, Valid n l → ipow (sum n w) l.length * V.vol (cell n w M l)
      = wprod w l * (ipow (ipow (sum n w) l.length) n * V.vol M)
  | [], _ => by
    have one : ∀ m, ipow 1 m = 1 := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => show ipow 1 m * 1 = 1; rw [ih]; rfl
    show 1 * V.vol M = 1 * (ipow 1 n * V.vol M)
    rw [one n, ione_mul, ione_mul]
  | i :: l, h => by
    show (ipow (sum n w) l.length * sum n w) * V.vol (child n w (cell n w M l) i)
      = (w i * wprod w l) * (ipow (ipow (sum n w) l.length * sum n w) n * V.vol M)
    rw [imul_assoc, vol_child V w _ i h.1, ipow_mul, mlc, fractal_cell_volume V w M l h.2]
    exact ring_id [w i, ipow (sum n w) n, wprod w l, ipow (ipow (sum n w) l.length) n, V.vol M]
      ((x0*x1)*(x2*(x3*x4))) ((x0*x2)*((x3*x1)*x4)) (by decide +kernel)

/-- Sum over all `n^k` addresses of length `k`. -/
def wsum (n : Nat) : Nat → (List Nat → Int) → Int
  | 0, f => f []
  | k+1, f => wsum n k (fun l => sum n (fun i => f (i :: l)))
theorem wsum_congr (n : Nat) : ∀ k (f g : List Nat → Int),
    (∀ l, l.length = k → Valid n l → f l = g l) → wsum n k f = wsum n k g
  | 0, _, _, h => h [] rfl trivial
  | k+1, _, _, h => wsum_congr n k _ _ (fun l hl hv =>
      sum_congr n (fun i hi => h (i :: l) (congrArg Nat.succ hl) ⟨hi, hv⟩))
theorem wsum_mul (n : Nat) (a : Int) : ∀ k (f : List Nat → Int),
    wsum n k (fun l => a * f l) = a * wsum n k f
  | 0, _ => rfl
  | k+1, f => by
    show wsum n k (fun l => sum n (fun i => a * f (i :: l))) = _
    rw [wsum_congr n k _ (fun l => a * sum n (fun i => f (i :: l))) (fun l _ _ => sum_mul a _ n)]
    exact wsum_mul n a k _
/-- One-step eigenvalue relation implies the exact `k`-step power law. -/
theorem transfer_power (n : Nat) (lam : Int) (f : List Nat → Int)
    (h : ∀ l, sum n (fun i => f (i :: l)) = lam * f l) :
    ∀ k, wsum n k f = ipow lam k * f []
  | 0 => (ione_mul _).symm
  | k+1 => by
    show wsum n k (fun l => sum n (fun i => f (i :: l))) = (ipow lam k * lam) * f []
    rw [wsum_congr n k _ (fun l => lam * f l) (fun l _ _ => h l), wsum_mul,
      transfer_power n lam f h k, ← imul_assoc, imul_comm lam]

theorem sum_one : ∀ n, sum n (fun _ => 1) = Int.ofNat n
  | 0 => rfl
  | n+1 => by show sum n (fun _ => 1) + 1 = _; rw [sum_one n]; rfl
/-- There are exactly `n^k = (d+1)^k` cells at level `k`. -/
theorem fractal_cell_count (n k : Nat) : wsum n k (fun _ => 1) = ipow (Int.ofNat n) k := by
  rw [transfer_power n (Int.ofNat n) (fun _ => 1) (fun _ => by rw [sum_one, imul_one]) k, imul_one]

/-- `p`-th moment of the weights: `sum prod^p = (sum w^p)^k`. -/
theorem fractal_weight_moment (n p k : Nat) (w : Nat → Int) :
    wsum n k (fun l => ipow (wprod w l) p) = ipow (sum n (fun i => ipow (w i) p)) k := by
  have one : ipow 1 p = 1 := by
    induction p with
    | zero => rfl
    | succ m ih => show ipow 1 m * 1 = 1; rw [ih]; rfl
  rw [transfer_power n (sum n (fun i => ipow (w i) p)) (fun l => ipow (wprod w l) p) ?_ k]
  · show _ * ipow 1 p = _
    rw [one, imul_one]
  · intro l
    rw [imul_comm, ← sum_mul]
    apply sum_congr; intro i _
    show ipow (w i * wprod w l) p = _
    rw [ipow_mul, imul_comm]

/-- Geometric `p`-th volume moment over all level-`k` cells, any `d`, `p`, `k`, weights. -/
theorem fractal_volume_moment {n : Nat} (V : VolForm n) (p k : Nat) (w : Nat → Int) (M : Mat) :
    wsum n k (fun l => ipow (ipow (sum n w) k * V.vol (cell n w M l)) p)
      = ipow (sum n (fun i => ipow (w i) p)) k * ipow (ipow (ipow (sum n w) k) n * V.vol M) p := by
  rw [← fractal_weight_moment, imul_comm, ← wsum_mul]
  apply wsum_congr; intro l hl hv
  have h := fractal_cell_volume V w M l hv
  rw [hl] at h
  rw [h, ipow_mul, imul_comm]

/-- Barycentric case: every level-`k` cell has the same volume, ratio exactly `1/(d+1)^k`. -/
theorem barycentric_uniform {n : Nat} (V : VolForm n) (M : Mat) (l : List Nat) (h : Valid n l) :
    ipow (Int.ofNat n) l.length * V.vol (cell n (fun _ => 1) M l)
      = ipow (ipow (Int.ofNat n) l.length) n * V.vol M := by
  have e : ∀ l, wprod (fun _ => 1) l = 1 := fun l => by
    induction l with
    | nil => rfl
    | cons i l ih => show 1 * wprod (fun _ => 1) l = 1; rw [ih]; rfl
  have g := fractal_cell_volume V (fun _ => 1) M l h
  rw [sum_one, e, ione_mul] at g; exact g

/-! ## 7. Second moments: inertia conservation and spectral contraction -/

/-- Inertia kernel of a solid simplex (coordinates `a`, `b`): the exact second moment is
    `Vol / ((d+1)(d+2))` times this. -/
def inert (n : Nat) (M : Mat) (a b : Nat) : Int :=
  sum n (fun j => M j a * M j b) + sum n (fun j => M j a) * sum n (fun j => M j b)
/-- `n` times the vertex scatter matrix. -/
def scat (n : Nat) (M : Mat) (a b : Nat) : Int :=
  Int.ofNat n * sum n (fun j => M j a * M j b) - sum n (fun j => M j a) * sum n (fun j => M j b)

theorem child_sum (n : Nat) (w : Nat → Int) (M : Mat) (i a : Nat) (hi : i < n) :
    sum n (fun j => child n w M i j a)
      = sum n w * sum n (fun j => M j a) + (comb n w M a - sum n w * M i a) := by
  rw [← sum_mul]; exact sum_repl (fun j => sum n w * M j a) i (comb n w M a) n hi
theorem child_sum2 (n : Nat) (w : Nat → Int) (M : Mat) (i a b : Nat) (hi : i < n) :
    sum n (fun j => child n w M i j a * child n w M i j b)
      = sum n w * sum n w * sum n (fun j => M j a * M j b)
        + (comb n w M a * comb n w M b - sum n w * sum n w * (M i a * M i b)) := by
  rw [← sum_mul, ← sum_repl (fun j => sum n w * sum n w * (M j a * M j b)) i _ n hi]
  apply sum_congr; intro j _
  show (if j = i then comb n w M a else sum n w * M j a)
    * (if j = i then comb n w M b else sum n w * M j b) = _
  cases Nat.decEq j i with
  | isTrue e => rw [ite_eq_left e, ite_eq_left e, ite_eq_left e]
  | isFalse e =>
    rw [ite_eq_right e, ite_eq_right e, ite_eq_right e]
    exact ring_id [sum n w, M j a, M j b] (x0*x1*(x0*x2)) (x0*x0*(x1*x2)) (by decide +kernel)

theorem sum_lin3 (n : Nat) (A B C : Int) (f g h : Nat → Int) :
    sum n (fun i => A * f i + (B * g i + C * h i)) = A * sum n f + (B * sum n g + C * sum n h) := by
  rw [sum_add, sum_add, sum_mul, sum_mul, sum_mul]

/-- Inertia conservation for ANY weights in ANY dimension: the volume-weighted second
    moments of the `d+1` cells add up exactly to that of the parent. -/
theorem inertia_conservation (n : Nat) (w : Nat → Int) (M : Mat) (a b : Nat) :
    sum n (fun i => w i * inert n (child n w M i) a b)
      = (sum n w * sum n w * sum n w) * inert n M a b := by
  let W := sum n w
  let p := comb n w M a
  let q := comb n w M b
  let X := sum n (fun j => M j a)
  let Y := sum n (fun j => M j b)
  let Q := sum n (fun j => M j a * M j b)
  have step : ∀ i, i < n → w i * inert n (child n w M i) a b
      = (W*W*Q + p*q + (W*X+p)*(W*Y+q)) * w i
        + (-(W*(W*Y+q)) * (w i * M i a) + -(W*(W*X+p)) * (w i * M i b)) := by
    intro i hi
    show w i * (sum n (fun j => child n w M i j a * child n w M i j b)
      + sum n (fun j => child n w M i j a) * sum n (fun j => child n w M i j b)) = _
    rw [child_sum n w M i a hi, child_sum n w M i b hi, child_sum2 n w M i a b hi]
    exact ring_id [W, p, q, X, Y, Q, w i, M i a, M i b]
      (x6 * ((x0*x0*x5 + (x1*x2 - x0*x0*(x7*x8))) + (x0*x3 + (x1 - x0*x7)) * (x0*x4 + (x2 - x0*x8))))
      ((x0*x0*x5 + x1*x2 + (x0*x3+x1)*(x0*x4+x2)) * x6
        + (-(x0*(x0*x4+x2)) * (x6*x7) + -(x0*(x0*x3+x1)) * (x6*x8))) (by decide +kernel)
  rw [sum_congr n step, sum_lin3]
  exact ring_id [W, p, q, X, Y, Q]
    ((x0*x0*x5 + x1*x2 + (x0*x3+x1)*(x0*x4+x2)) * x0
      + (-(x0*(x0*x4+x2)) * x1 + -(x0*(x0*x3+x1)) * x2))
    ((x0*x0*x0) * (x5 + x3*x4)) (by decide +kernel)

/-- Iterated inertia conservation at every level `k`. -/
theorem fractal_inertia (n k : Nat) (w : Nat → Int) (M : Mat) (a b : Nat) :
    wsum n k (fun l => wprod w l * inert n (cell n w M l) a b)
      = ipow (sum n w * sum n w * sum n w) k * inert n M a b := by
  rw [transfer_power n (sum n w * sum n w * sum n w)
    (fun l => wprod w l * inert n (cell n w M l) a b) ?_ k]
  · show _ * (1 * _) = _
    rw [ione_mul]; rfl
  · intro l
    rw [mlc, ← inertia_conservation, ← sum_mul]
    apply sum_congr; intro i _
    show (w i * wprod w l) * _ = _
    rw [imul_comm (w i), imul_assoc]; rfl

theorem comb_one (n : Nat) (M : Mat) (a : Nat) : comb n (fun _ => 1) M a = sum n (fun j => M j a) :=
  sum_congr n (fun _ _ => ione_mul _)

/-- One-step spectral contraction for barycentric subdivision, every `n = d+1`:
    in normalized units the mean scatter is multiplied by `(n^2 - n - 1)/n^2`. -/
theorem scatter_contraction (n : Nat) (M : Mat) (a b : Nat) :
    let N := Int.ofNat n
    sum n (fun i => scat n (child n (fun _ => 1) M i) a b) = (N * (N*N - N - 1)) * scat n M a b := by
  let N := Int.ofNat n
  let X := sum n (fun j => M j a)
  let Y := sum n (fun j => M j b)
  let Q := sum n (fun j => M j a * M j b)
  have step : ∀ i, i < n → scat n (child n (fun _ => 1) M i) a b
      = (N*(N*N*Q + X*Y) - (N*X+X)*(N*Y+Y)) * 1
        + ((-(N*N*N) - N*N) * (M i a * M i b)
          + 1 * ((N*(N*Y+Y)) * M i a + (N*(N*X+X)) * M i b)) := by
    intro i hi
    show N * sum n (fun j => child n (fun _ => 1) M i j a * child n (fun _ => 1) M i j b)
      - sum n (fun j => child n (fun _ => 1) M i j a) * sum n (fun j => child n (fun _ => 1) M i j b) = _
    rw [child_sum n _ M i a hi, child_sum n _ M i b hi, child_sum2 n _ M i a b hi,
      comb_one, comb_one, sum_one]
    exact ring_id [N, X, Y, Q, M i a, M i b]
      (x0 * (x0*x0*x3 + (x1*x2 - x0*x0*(x4*x5))) - (x0*x1 + (x1 - x0*x4)) * (x0*x2 + (x2 - x0*x5)))
      ((x0*(x0*x0*x3 + x1*x2) - (x0*x1+x1)*(x0*x2+x2)) * 1
        + ((-(x0*x0*x0) - x0*x0) * (x4*x5) + 1 * ((x0*(x0*x2+x2)) * x4 + (x0*(x0*x1+x1)) * x5)))
      (by decide +kernel)
  show sum n _ = (N * (N*N - N - 1)) * (N * Q - X * Y)
  rw [sum_congr n step, sum_lin3, sum_one, sum_add, sum_mul, sum_mul]
  exact ring_id [N, X, Y, Q]
    ((x0*(x0*x0*x3 + x1*x2) - (x0*x1+x1)*(x0*x2+x2)) * x0
        + ((-(x0*x0*x0) - x0*x0) * x3 + 1 * ((x0*(x0*x2+x2)) * x1 + (x0*(x0*x1+x1)) * x2)))
    ((x0 * (x0*x0 - x0 - 1)) * (x0*x3 - x1*x2)) (by decide +kernel)

/-- `k`-level spectral contraction law. -/
theorem fractal_scatter_contraction (n k : Nat) (M : Mat) (a b : Nat) :
    let N := Int.ofNat n
    wsum n k (fun l => scat n (cell n (fun _ => 1) M l) a b)
      = ipow (N * (N*N - N - 1)) k * scat n M a b :=
  transfer_power n _ (fun l => scat n (cell n (fun _ => 1) M l) a b)
    (fun l => scatter_contraction n (cell n (fun _ => 1) M l) a b) k

/-! ## 8. The determinant is a `VolForm` for every `n` (so sections 5 to 7 are not vacuous) -/

def sg : Nat → Int
  | 0 => 1
  | k+1 => - sg k
def skip (k r : Nat) : Nat := if r < k then r else r + 1
def minor (M : Mat) (k : Nat) : Mat := fun r c => M (skip k r) (c+1)
/-- Laplace expansion along the first column. -/
def det : Nat → Mat → Int
  | 0, _ => 1
  | n+1, M => sum (n+1) (fun k => sg k * M k 0 * det n (minor M k))

theorem skip_lt {k r : Nat} (h : r < k) : skip k r = r := ite_eq_left h
theorem skip_ge {k r : Nat} (h : ¬ r < k) : skip k r = r + 1 := ite_eq_right h
theorem skip_bound {k r n : Nat} (h : r < n) : skip k r < n + 1 := by
  cases Nat.decLt r k with
  | isTrue g => rw [skip_lt g]; exact Nat.lt_succ_of_lt h
  | isFalse g => rw [skip_ge g]; exact Nat.succ_lt_succ h
theorem skip_ne (k r : Nat) : skip k r ≠ k := by
  cases Nat.decLt r k with
  | isTrue g => rw [skip_lt g]; exact Nat.ne_of_lt g
  | isFalse g => rw [skip_ge g]; exact fun e => g (e ▸ Nat.lt_succ_self r)
theorem skip_inj {k a b : Nat} (h : skip k a = skip k b) : a = b := by
  cases Nat.decLt a k with
  | isTrue g => cases Nat.decLt b k with
    | isTrue g' => rw [skip_lt g, skip_lt g'] at h; exact h
    | isFalse g' =>
      rw [skip_lt g, skip_ge g'] at h
      exact absurd (Nat.lt_trans (h ▸ Nat.lt_succ_self b) g) g'
  | isFalse g => cases Nat.decLt b k with
    | isTrue g' =>
      rw [skip_ge g, skip_lt g'] at h
      exact absurd (Nat.lt_trans (h ▸ Nat.lt_succ_self a) g') g
    | isFalse g' => rw [skip_ge g, skip_ge g'] at h; exact Nat.succ.inj h
theorem skip_surj {k i n : Nat} (hi : i < n+1) (hk : k < n+1) (hne : i ≠ k) :
    ∃ j, j < n ∧ skip k j = i := by
  cases Nat.decLt i k with
  | isTrue g => exact ⟨i, Nat.lt_of_lt_of_le g (Nat.le_of_lt_succ hk), skip_lt g⟩
  | isFalse g =>
    cases i with
    | zero => exact absurd (Nat.lt_of_le_of_ne (Nat.zero_le k) hne) g
    | succ m => exact ⟨m, Nat.lt_of_succ_lt_succ hi, skip_ge (fun q => g (Nat.lt_of_le_of_ne q hne))⟩
theorem skip_adj {k i n : Nat} (hi : i+1 < n+1) (hk : k < n+1) (h0 : k ≠ i) (h1 : k ≠ i+1) :
    ∃ j, j+1 < n ∧ skip k j = i ∧ skip k (j+1) = i+1 := by
  cases Nat.decLt i k with
  | isTrue g =>
    have g2 : i+1 < k := Nat.lt_of_le_of_ne g (fun e => h1 e.symm)
    exact ⟨i, Nat.lt_of_lt_of_le g2 (Nat.le_of_lt_succ hk), skip_lt g, skip_lt g2⟩
  | isFalse g =>
    cases i with
    | zero => exact absurd (Nat.lt_of_le_of_ne (Nat.zero_le k) (fun e => h0 e.symm)) g
    | succ m =>
      exact ⟨m, Nat.lt_of_succ_lt_succ hi,
        skip_ge (fun q => g (Nat.lt_of_le_of_ne q (fun e => h0 e.symm))), skip_ge g⟩

theorem det_congr : ∀ n (M N : Mat), (∀ i, i < n → ∀ c, M i c = N i c) → det n M = det n N
  | 0, _, _, _ => rfl
  | n+1, M, N, h => by
    show sum (n+1) _ = sum (n+1) _
    apply sum_congr; intro k hk
    show sg k * M k 0 * det n (minor M k) = sg k * N k 0 * det n (minor N k)
    rw [h k hk 0, det_congr n (minor M k) (minor N k) (fun r hr c => h _ (skip_bound hr) (c+1))]

theorem setR_eq (M : Mat) (i : Nat) (u : Nat → Int) (c : Nat) : setR M i u i c = u c := ite_eq_left rfl
theorem setR_ne (M : Mat) {i r : Nat} (u : Nat → Int) (h : r ≠ i) (c : Nat) : setR M i u r c = M r c :=
  ite_eq_right h

theorem det_lin : ∀ n (M : Mat) (i : Nat) (a : Int) (u v : Nat → Int), i < n →
    det n (setR M i (fun c => a * u c + v c)) = a * det n (setR M i u) + det n (setR M i v)
  | 0, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n+1, M, i, a, u, v, hi => by
    show sum (n+1) _ = a * sum (n+1) _ + sum (n+1) _
    rw [← sum_mul, ← sum_add]
    apply sum_congr; intro k hk
    show sg k * setR M i _ k 0 * det n (minor (setR M i _) k)
      = a * (sg k * setR M i u k 0 * det n (minor (setR M i u) k))
        + sg k * setR M i v k 0 * det n (minor (setR M i v) k)
    cases Nat.decEq i k with
    | isTrue e =>
      subst e
      have m : ∀ z, det n (minor (setR M i z) i) = det n (minor M i) := fun z =>
        det_congr n _ _ (fun r _ c => setR_ne M z (skip_ne i r) (c+1))
      rw [m, m, m, setR_eq, setR_eq, setR_eq]
      exact ring_id [sg i, a, u 0, v 0, det n (minor M i)]
        (x0*(x1*x2+x3)*x4) (x1*(x0*x2*x4) + x0*x3*x4) (by decide +kernel)
    | isFalse e =>
      cases skip_surj hi hk e with | intro j hj =>
      have m : ∀ z : Nat → Int, det n (minor (setR M i z) k)
          = det n (setR (minor M k) j (fun c => z (c+1))) := fun z =>
        det_congr n _ _ (fun r _ c => by
          show setR M i z (skip k r) (c+1) = _
          cases Nat.decEq r j with
          | isTrue q => subst q; rw [hj.2, setR_eq, setR_eq]
          | isFalse q =>
            rw [setR_ne _ _ q, setR_ne M z (fun s => q (skip_inj (s.trans hj.2.symm)))]; rfl)
      have ne : k ≠ i := fun s => e s.symm
      rw [m, m, m, setR_ne M _ ne, setR_ne M _ ne, setR_ne M _ ne,
        det_lin n (minor M k) j a (fun c => u (c+1)) (fun c => v (c+1)) hj.1]
      exact ring_id [sg k, M k 0, a, det n (setR (minor M k) j (fun c => u (c+1))),
        det n (setR (minor M k) j (fun c => v (c+1)))]
        (x0*x1*(x2*x3+x4)) (x2*(x0*x1*x3) + x0*x1*x4) (by decide +kernel)

theorem det_add (n : Nat) (M : Mat) (i : Nat) (u v : Nat → Int) (h : i < n) :
    det n (setR M i (fun c => u c + v c)) = det n (setR M i u) + det n (setR M i v) := by
  have g := det_lin n M i 1 u v h
  rw [ione_mul] at g
  exact (det_congr n _ _ (fun r _ c => setR_congr M i _ _ (fun c => by rw [ione_mul]) r c)).trans g
theorem self_zero (x : Int) (h : x = x + x) : x = 0 := by
  have g : (x + x) - x = x := ring_id [x] ((x0+x0)-x0) x0 (by decide +kernel)
  rw [← h] at g; exact g.symm.trans (ring_id [x] (x0-x0) 0 (by decide +kernel))
theorem det_smul (n : Nat) (M : Mat) (i : Nat) (a : Int) (u : Nat → Int) (h : i < n) :
    det n (setR M i (fun c => a * u c)) = a * det n (setR M i u) := by
  have z : det n (setR M i (fun _ => 0)) = 0 := self_zero _ (det_add n M i (fun _ => 0) (fun _ => 0) h)
  have g := det_lin n M i a u (fun _ => 0) h
  rw [z, iadd_zero] at g
  exact (det_congr n _ _ (fun r _ c => setR_congr M i _ _ (fun c => (iadd_zero _).symm) r c)).trans g

theorem det_adj : ∀ n (M : Mat) (i : Nat), i+1 < n → (∀ c, M i c = M (i+1) c) → det n M = 0
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n+1, M, i, hi, e => by
    let t := sg i * M i 0 * det n (minor M i)
    have mm : det n (minor M (i+1)) = det n (minor M i) := det_congr n _ _ (fun r _ c => by
      show M (skip (i+1) r) (c+1) = M (skip i r) (c+1)
      cases Nat.decEq r i with
      | isTrue q => subst q; rw [skip_lt (Nat.lt_succ_self r), skip_ge (Nat.lt_irrefl r)]; exact e _
      | isFalse q => cases Nat.decLt r i with
        | isTrue l => rw [skip_lt l, skip_lt (Nat.lt_succ_of_lt l)]
        | isFalse l =>
          rw [skip_ge l, skip_ge (fun z => l (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ z) q))])
    have hs : det (n+1) M
        = sum (n+1) (fun k => (if k = i then t else 0) + (if k = i+1 then -t else 0)) := by
      show sum (n+1) _ = _
      apply sum_congr; intro k hk
      show sg k * M k 0 * det n (minor M k) = _
      cases Nat.decEq k i with
      | isTrue q =>
        subst q
        rw [ite_eq_left rfl, ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self k)), iadd_zero]
      | isFalse q => cases Nat.decEq k (i+1) with
        | isTrue q' =>
          subst q'
          rw [ite_eq_right q, ite_eq_left rfl, izero_add, mm, ← e 0]
          exact ring_id [sg i, M i 0, det n (minor M i)] (-x0*x1*x2) (-(x0*x1*x2)) (by decide +kernel)
        | isFalse q' =>
          rw [ite_eq_right q, ite_eq_right q']
          cases skip_adj hi hk q q' with | intro j hj =>
          rw [det_adj n (minor M k) j hj.1 (fun c => by
            show M (skip k j) (c+1) = M (skip k (j+1)) (c+1)
            rw [hj.2.1, hj.2.2]; exact e _), imul_zero]; rfl
    rw [hs, sum_add, sum_delta i t (n+1) (Nat.lt_of_succ_lt hi), sum_delta (i+1) (-t) (n+1) hi, iadd_neg]

/-- Exchanging two adjacent rows negates the determinant. -/
theorem det_swap (n : Nat) (M : Mat) (j : Nat) (hj : j+1 < n) (u v : Nat → Int) :
    det n (setR (setR M j u) (j+1) v) + det n (setR (setR M j v) (j+1) u) = 0 := by
  have hj0 : j < n := Nat.lt_of_succ_lt hj
  have ne : j ≠ j+1 := Nat.ne_of_lt (Nat.lt_succ_self j)
  have comm : ∀ x y, det n (setR (setR M j x) (j+1) y) = det n (setR (setR M (j+1) y) j x) :=
    fun x y => det_congr n _ _ (fun r _ c => by
      cases Nat.decEq r j with
      | isTrue q => subst q; rw [setR_ne _ _ ne, setR_eq, setR_eq]
      | isFalse q => cases Nat.decEq r (j+1) with
        | isTrue q' => subst q'; rw [setR_eq, setR_ne _ _ q, setR_eq]
        | isFalse q' => rw [setR_ne _ _ q', setR_ne _ _ q, setR_ne _ _ q, setR_ne _ _ q'])
  have diag : ∀ x, det n (setR (setR M j x) (j+1) x) = 0 := fun x =>
    det_adj n _ j hj (fun c => by rw [setR_ne _ _ ne, setR_eq, setR_eq])
  have h := diag (fun c => u c + v c)
  rw [det_add n _ (j+1) u v hj, comm _ u, comm _ v, det_add n _ j u v hj0, det_add n _ j u v hj0,
    ← comm, ← comm, ← comm, ← comm, diag u, diag v, izero_add, iadd_zero, iadd_comm] at h
  exact h

theorem det_alt_gap (n : Nat) : ∀ (g : Nat) (M : Mat) (i : Nat), i+g+1 < n →
    (∀ c, M i c = M (i+g+1) c) → det n M = 0
  | 0, M, i, h, e => det_adj n M i h e
  | g+1, M, i, h, e => by
    have s := det_swap n M (i+g+1) h (M (i+g+1)) (M (i+g+1+1))
    have a1 : i ≠ i+g+1 := Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_add_right i g))
    have a2 : i ≠ i+g+1+1 := Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_le (Nat.le_add_right i g)))
    have a3 : i+g+1 ≠ i+g+1+1 := Nat.ne_of_lt (Nat.lt_succ_self _)
    rw [det_alt_gap n g (setR (setR M (i+g+1) (M (i+g+1+1))) (i+g+1+1) (M (i+g+1))) i
      (Nat.lt_of_succ_lt h) (fun c => by
        rw [setR_ne _ _ a2, setR_ne _ _ a1, setR_ne _ _ a3, setR_eq]; exact e c), iadd_zero] at s
    rw [← s]
    exact det_congr n _ _ (fun r _ c => by
      cases Nat.decEq r (i+g+1+1) with
      | isTrue q => subst q; rw [setR_eq]
      | isFalse q => rw [setR_ne _ _ q, setR_self])

theorem gap_of_lt {i j : Nat} (h : i < j) : ∃ g, j = i+g+1 := by
  induction j with
  | zero => exact absurd h (Nat.not_lt_zero i)
  | succ j ih => cases Nat.decEq i j with
    | isTrue e => exact ⟨0, by rw [e]⟩
    | isFalse e =>
      exact (ih (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) e)).elim fun g hg => ⟨g+1, congrArg Nat.succ hg⟩
theorem det_alt (n : Nat) (M : Mat) (i j : Nat) (hi : i < n) (hj : j < n) (hne : i ≠ j)
    (e : ∀ c, M i c = M j c) : det n M = 0 := by
  cases Nat.lt_or_ge i j with
  | inl h => cases gap_of_lt h with | intro g hg => subst hg; exact det_alt_gap n g M i hj e
  | inr h =>
    cases gap_of_lt (Nat.lt_of_le_of_ne h (fun q => hne q.symm)) with
    | intro g hg => subst hg; exact det_alt_gap n g M j hi (fun c => (e c).symm)

/-- The Laplace determinant, as a volume form in every dimension. -/
def detForm (n : Nat) : VolForm n :=
  ⟨det n, det_congr n, fun M i u v h => det_add n M i u v h, fun M i a u h => det_smul n M i a u h,
   det_alt n⟩

/-- Headline: in every dimension the signed determinant volumes of the cells at a slid center
    add up to the parent determinant (times `sum w`). -/
theorem det_simplex_partition (n : Nat) (M : Mat) (w : Nat → Int) :
    sum n (fun i => det n (setR M i (comb n w M))) = sum n w * det n M :=
  simplex_partition (detForm n) M w
theorem det_barycentric_uniform (n : Nat) (M : Mat) (l : List Nat) (h : Valid n l) :
    ipow (Int.ofNat n) l.length * det n (cell n (fun _ => 1) M l)
      = ipow (ipow (Int.ofNat n) l.length) n * det n M :=
  barycentric_uniform (detForm n) M l h
/-- The homogeneous `3 x 3` determinant is the planar `area2` of section 3. -/
theorem det3_eq_area2 (M : Mat) (h : ∀ i, M i 0 = 1) :
    det 3 M = area2 (M 0 1) (M 0 2) (M 1 1) (M 1 2) (M 2 1) (M 2 2) := by
  show 0 + 1 * M 0 0 * (0 + 1 * M 1 1 * (0 + 1 * M 2 2 * 1) + -1 * M 2 1 * (0 + 1 * M 1 2 * 1))
    + -1 * M 1 0 * (0 + 1 * M 0 1 * (0 + 1 * M 2 2 * 1) + -1 * M 2 1 * (0 + 1 * M 0 2 * 1))
    + 1 * M 2 0 * (0 + 1 * M 0 1 * (0 + 1 * M 1 2 * 1) + -1 * M 1 1 * (0 + 1 * M 0 2 * 1)) = _
  rw [h, h, h]
  exact ring_id [M 0 1, M 0 2, M 1 1, M 1 2, M 2 1, M 2 2]
    (0 + 1 * 1 * (0 + 1 * x2 * (0 + 1 * x5 * 1) + -1 * x4 * (0 + 1 * x3 * 1))
      + -1 * 1 * (0 + 1 * x0 * (0 + 1 * x5 * 1) + -1 * x4 * (0 + 1 * x1 * 1))
      + 1 * 1 * (0 + 1 * x0 * (0 + 1 * x3 * 1) + -1 * x2 * (0 + 1 * x1 * 1)))
    (area2 x0 x1 x2 x3 x4 x5) (by decide +kernel)

/-! ## 9. Diagonal-bisected hypercube: `d!` orthoschemes -/

def mapc (y : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | l :: L => (y :: l) :: mapc y L
def app : List (List Nat) → List (List Nat) → List (List Nat)
  | [], K => K
  | l :: L, K => l :: app L K
def insAll (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: l => (x :: y :: l) :: mapc y (insAll x l)
def insEach (x : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | l :: L => app (insAll x l) (insEach x L)
/-- Orders in which a monotone path along the main diagonal crosses the axes. -/
def orders : Nat → List (List Nat)
  | 0 => [[]]
  | d+1 => insEach d (orders d)
def fact : Nat → Nat
  | 0 => 1
  | d+1 => (d+1) * fact d
def AllLen (d : Nat) : List (List Nat) → Prop
  | [] => True
  | l :: L => l.length = d ∧ AllLen d L

theorem len_mapc (y : Nat) : ∀ L, (mapc y L).length = L.length
  | [] => rfl
  | _ :: L => congrArg Nat.succ (len_mapc y L)
theorem len_app (K : List (List Nat)) : ∀ L, (app L K).length = L.length + K.length
  | [] => (Nat.zero_add _).symm
  | _ :: L => (congrArg Nat.succ (len_app K L)).trans (Nat.succ_add _ _).symm
theorem len_insAll (x : Nat) : ∀ l, (insAll x l).length = l.length + 1
  | [] => rfl
  | y :: l => congrArg Nat.succ ((len_mapc y _).trans (len_insAll x l))
theorem all_mapc (y d : Nat) : ∀ L, AllLen d L → AllLen (d+1) (mapc y L)
  | [], _ => trivial
  | _ :: L, h => ⟨congrArg Nat.succ h.1, all_mapc y d L h.2⟩
theorem all_app (d : Nat) (K : List (List Nat)) (hK : AllLen d K) : ∀ L, AllLen d L → AllLen d (app L K)
  | [], _ => hK
  | _ :: L, h => ⟨h.1, all_app d K hK L h.2⟩
theorem all_insAll (x : Nat) : ∀ l, AllLen (l.length+1) (insAll x l)
  | [] => ⟨rfl, trivial⟩
  | y :: l => ⟨rfl, all_mapc y _ _ (all_insAll x l)⟩
theorem insEach_spec (x d : Nat) : ∀ L, AllLen d L →
    (insEach x L).length = (d+1) * L.length ∧ AllLen (d+1) (insEach x L)
  | [], _ => ⟨rfl, trivial⟩
  | l :: L, h => by
    have ih := insEach_spec x d L h.2
    refine ⟨?_, all_app _ _ ih.2 _ (h.1 ▸ all_insAll x l)⟩
    show (app (insAll x l) (insEach x L)).length = (d+1) * (L.length + 1)
    rw [len_app, len_insAll, ih.1, h.1, nldist, Nat.mul_one, Nat.add_comm]
theorem orders_spec : ∀ d, (orders d).length = fact d ∧ AllLen d (orders d)
  | 0 => ⟨rfl, rfl, trivial⟩
  | d+1 => by
    have ih := orders_spec d
    have s := insEach_spec d d (orders d) ih.2
    exact ⟨s.1.trans (by rw [ih.1]; rfl), s.2⟩
/-- The diagonal bisection of the `d`-cube has exactly `d!` orthoschemes. -/
theorem orthoscheme_count (d : Nat) : (orders d).length = fact d := (orders_spec d).1

/-- Cells of the `d`-cube after `k` further barycentric levels, with both recurrences. -/
def cubeCells (d k : Nat) : Int := Int.ofNat (orders d).length * wsum (d+1) k (fun _ => 1)
theorem cube_cells_closed (d k : Nat) : cubeCells d k = Int.ofNat (fact d) * ipow (Int.ofNat (d+1)) k := by
  show Int.ofNat (orders d).length * _ = _
  rw [orthoscheme_count, fractal_cell_count]
theorem cube_cells_recurrence (d k : Nat) :
    cubeCells d (k+1) = Int.ofNat (d+1) * cubeCells d k
    ∧ cubeCells (d+1) 0 = Int.ofNat (d+1) * cubeCells d 0 := by
  rw [cube_cells_closed, cube_cells_closed, cube_cells_closed, cube_cells_closed]
  constructor
  · show _ * (ipow _ k * _) = _
    rw [← imul_assoc, imul_comm]
  · show Int.ofNat ((d+1) * fact d) * 1 = Int.ofNat (d+1) * (Int.ofNat (fact d) * 1)
    rw [imul_one, imul_one]; rfl

def partialSums (X : Mat) : Mat
  | 0, c => X 0 c
  | r+1, c => partialSums X r c + X (r+1) c
def upTo (X : Mat) (m : Nat) : Mat := fun r c => if r < m+1 then partialSums X r c else X r c
/-- Path (orthoscheme) simplices: summing edge vectors along the path keeps the volume. -/
theorem path_volume {n : Nat} (V : VolForm n) (X : Mat) : V.vol (partialSums X) = V.vol X := by
  have key : ∀ m, V.vol (upTo X m) = V.vol X := fun m => by
    induction m with
    | zero =>
      apply V.congr; intro i _ c
      show (if i < 1 then partialSums X i c else X i c) = X i c
      cases i with
      | zero => rfl
      | succ i => exact ite_eq_right (fun h => Nat.not_lt_zero i (Nat.lt_of_succ_lt_succ h))
    | succ m ih =>
      cases Nat.decLt (m+1) n with
      | isFalse h =>
        rw [← ih]; apply V.congr; intro i hi c
        have a : i < m+1 := Nat.lt_of_lt_of_le hi (Nat.le_of_not_lt h)
        exact (ite_eq_left (Nat.lt_succ_of_lt a)).trans (ite_eq_left a).symm
      | isTrue h =>
        have nn : m ≠ m+1 := Nat.ne_of_lt (Nat.lt_succ_self m)
        have e : V.vol (upTo X (m+1))
            = V.vol (setR (upTo X m) (m+1) (fun c => partialSums X m c + X (m+1) c)) := by
          apply V.congr; intro i _ c
          cases Nat.decEq i (m+1) with
          | isTrue q => subst q; rw [setR_eq]; exact ite_eq_left (Nat.lt_succ_self _)
          | isFalse q =>
            rw [setR_ne _ _ q]
            show (if i < m+1+1 then _ else _) = (if i < m+1 then _ else _)
            cases Nat.decLt i (m+1) with
            | isTrue l => rw [ite_eq_left l, ite_eq_left (Nat.lt_succ_of_lt l)]
            | isFalse l =>
              rw [ite_eq_right l, ite_eq_right (fun z => l (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ z) q))]
        rw [e, V.add _ _ _ _ h,
          V.alt (setR (upTo X m) (m+1) (partialSums X m)) m (m+1) (Nat.lt_of_succ_lt h) h nn (fun c => by
            rw [setR_eq, setR_ne _ _ nn]; exact ite_eq_left (Nat.lt_succ_self m)), izero_add, ← ih]
        apply V.congr; intro i _ c
        cases Nat.decEq i (m+1) with
        | isTrue q => subst q; rw [setR_eq]; exact (ite_eq_right (Nat.lt_irrefl _)).symm
        | isFalse q => rw [setR_ne _ _ q]
  rw [← key n]
  apply V.congr; intro i hi c
  exact (ite_eq_left (Nat.lt_succ_of_lt hi)).symm

/-- Homogeneous base point followed by the unit edge vectors in order `s`. -/
def nth : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, r+1 => nth l r
def edges (s : List Nat) : Mat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 0
  | r+1, c+1 => cond (Nat.beq (nth s r) c) 1 0
def unitVol (d : Nat) (s : List Nat) : Bool :=
  let x := det (d+1) (edges s)
  isZ (.cons (x * x + -1) [] .nil)
def allB (f : List Nat → Bool) : List (List Nat) → Bool
  | [] => true
  | l :: L => cond (f l) (allB f L) false
/-- Kernel computation: for `d <= 4` every one of the `d!` orthoschemes has `|det| = 1`. -/
theorem orthoscheme_unit_volume :
    allB (unitVol 1) (orders 1) = true ∧ allB (unitVol 2) (orders 2) = true
    ∧ allB (unitVol 3) (orders 3) = true ∧ allB (unitVol 4) (orders 4) = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## 10. Axiom audit: any axiom at all makes compilation fail -/

/-- info: 'Incentre.QuadSimplex.ring_id' does not depend on any axioms -/
#guard_msgs in #print axioms ring_id

/-- info: 'Incentre.QuadSimplex.transfer_power' does not depend on any axioms -/
#guard_msgs in #print axioms transfer_power

/-- info: 'Incentre.QuadSimplex.det_alt' does not depend on any axioms -/
#guard_msgs in #print axioms det_alt

/-- info: 'Incentre.QuadSimplex.area2_affine' does not depend on any axioms -/
#guard_msgs in #print axioms area2_affine

/-- info: 'Incentre.QuadSimplex.quad_defect' does not depend on any axioms -/
#guard_msgs in #print axioms quad_defect

/-- info: 'Incentre.QuadSimplex.quad_cross_ratio' does not depend on any axioms -/
#guard_msgs in #print axioms quad_cross_ratio

/-- info: 'Incentre.QuadSimplex.inter_on_diagonals' does not depend on any axioms -/
#guard_msgs in #print axioms inter_on_diagonals

/-- info: 'Incentre.QuadSimplex.quad_cross_ratio_any_four_points' does not depend on any axioms -/
#guard_msgs in #print axioms quad_cross_ratio_any_four_points

/-- info: 'Incentre.QuadSimplex.triangle_partition' does not depend on any axioms -/
#guard_msgs in #print axioms triangle_partition

/-- info: 'Incentre.QuadSimplex.triangle_ray_slide' does not depend on any axioms -/
#guard_msgs in #print axioms triangle_ray_slide

/-- info: 'Incentre.QuadSimplex.tetra_partition' does not depend on any axioms -/
#guard_msgs in #print axioms tetra_partition

/-- info: 'Incentre.QuadSimplex.simplex_cevian' does not depend on any axioms -/
#guard_msgs in #print axioms simplex_cevian

/-- info: 'Incentre.QuadSimplex.simplex_partition' does not depend on any axioms -/
#guard_msgs in #print axioms simplex_partition

/-- info: 'Incentre.QuadSimplex.simplex_ray_slide' does not depend on any axioms -/
#guard_msgs in #print axioms simplex_ray_slide

/-- info: 'Incentre.QuadSimplex.fractal_cell_volume' does not depend on any axioms -/
#guard_msgs in #print axioms fractal_cell_volume

/-- info: 'Incentre.QuadSimplex.fractal_cell_count' does not depend on any axioms -/
#guard_msgs in #print axioms fractal_cell_count

/-- info: 'Incentre.QuadSimplex.fractal_weight_moment' does not depend on any axioms -/
#guard_msgs in #print axioms fractal_weight_moment

/-- info: 'Incentre.QuadSimplex.fractal_volume_moment' does not depend on any axioms -/
#guard_msgs in #print axioms fractal_volume_moment

/-- info: 'Incentre.QuadSimplex.barycentric_uniform' does not depend on any axioms -/
#guard_msgs in #print axioms barycentric_uniform

/-- info: 'Incentre.QuadSimplex.inertia_conservation' does not depend on any axioms -/
#guard_msgs in #print axioms inertia_conservation

/-- info: 'Incentre.QuadSimplex.fractal_inertia' does not depend on any axioms -/
#guard_msgs in #print axioms fractal_inertia

/-- info: 'Incentre.QuadSimplex.scatter_contraction' does not depend on any axioms -/
#guard_msgs in #print axioms scatter_contraction

/-- info: 'Incentre.QuadSimplex.fractal_scatter_contraction' does not depend on any axioms -/
#guard_msgs in #print axioms fractal_scatter_contraction

/-- info: 'Incentre.QuadSimplex.det_simplex_partition' does not depend on any axioms -/
#guard_msgs in #print axioms det_simplex_partition

/-- info: 'Incentre.QuadSimplex.det_barycentric_uniform' does not depend on any axioms -/
#guard_msgs in #print axioms det_barycentric_uniform

/-- info: 'Incentre.QuadSimplex.det3_eq_area2' does not depend on any axioms -/
#guard_msgs in #print axioms det3_eq_area2

/-- info: 'Incentre.QuadSimplex.orthoscheme_count' does not depend on any axioms -/
#guard_msgs in #print axioms orthoscheme_count

/-- info: 'Incentre.QuadSimplex.cube_cells_closed' does not depend on any axioms -/
#guard_msgs in #print axioms cube_cells_closed

/-- info: 'Incentre.QuadSimplex.cube_cells_recurrence' does not depend on any axioms -/
#guard_msgs in #print axioms cube_cells_recurrence

/-- info: 'Incentre.QuadSimplex.path_volume' does not depend on any axioms -/
#guard_msgs in #print axioms path_volume

/-- info: 'Incentre.QuadSimplex.orthoscheme_unit_volume' does not depend on any axioms -/
#guard_msgs in #print axioms orthoscheme_unit_volume

end Incentre.QuadSimplex
