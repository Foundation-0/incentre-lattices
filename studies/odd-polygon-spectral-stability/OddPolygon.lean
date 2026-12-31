import Init

namespace OddPolygon

/-- The fragment of ordered field arithmetic used below. Division is used
only for the mean, half angles and Fourier normalisation. -/
class Scalar (R : Type) extends Add R, Sub R, Mul R, Div R, Neg R, LT R, LE R,
    OfNat R 0 where
  one : R
  unit : ∀ a : R, a*one = a
  comm : ∀ a b : R, a*b = b*a
  doubleCancel : ∀ {a b : R}, a+a = b+b → a = b
  subZero : ∀ a : R, a-0 = a
  subNeg : ∀ a : R, a-(-a) = a+a
  cross : ∀ a b c d : R, (a+b)-(c+d) = (a-c)-(d-b)
  diffR : ∀ a b c : R, a*(b-c) = a*b-a*c
  ltAdd : ∀ a {b : R}, 0 < b → a < a+b
  shuffle : ∀ a b c d : R, (a+b)+(c+d) = (a+c)+(b+d)
  interchange : ∀ a b c d : R, (a*b)*(c*d) = (a*c)*(b*d)
  cancelAdd : ∀ a b : R, a+b-a = b
  zeroAdd : ∀ a : R, 0 + a = a
  zeroMul : ∀ a : R, 0 * a = 0
  mulZero : ∀ a : R, a * 0 = 0
  dist : ∀ a b c : R, a * (b+c) = a*b+a*c
  distR : ∀ a b c : R, (a+b)*c = a*c+b*c
  assoc : ∀ a b c : R, a*(b*c) = a*b*c
  rotate : ∀ a b : R, a*(b*a) = b*(a*a)
  diff : ∀ a b c : R, (a-b)*c = a*c-b*c
  flip : ∀ a b c : R, (-a)*(b-c) = a*(c-b)
  telescope : ∀ a b c : R, (a-b)+(c-a) = c-b
  self : ∀ a : R, a-a = 0
  subSum : ∀ a b c d : R, (a+b)-(c+d) = (a-c)+(b-d)
  posDiff : ∀ {a b : R}, b < a → 0 < a-b
  reverse : ∀ {a b c : R}, a < b → c-b < c-a
  quotientPos : ∀ {a b : R}, 0 < b → 0 < a*b → 0 < a
  quotientUnique : ∀ {a b c : R}, 0 < c → a*c = b*c → a = b
  inverseOrder : ∀ {a b c d : R}, 0 < c → c < d → 0 < b → a*c = b*d → b < a
  negLt : ∀ {a : R}, 0 < -a → a < 0
  sq : ∀ a : R, a = 0 ∨ 0 < a*a
  mulPos : ∀ {a b : R}, 0 < a → 0 < b → 0 < a*b
  addPos : ∀ {a b : R}, 0 < a → 0 < b → 0 < a+b
  addZero : ∀ a : R, a + 0 = a
  ne : ∀ {a : R}, 0 < a → a ≠ 0
  leDiff : ∀ {a b : R}, a-b = 0 ∨ 0 < a-b → b ≤ a
  eqDiff : ∀ {a b : R}, a-b = 0 → a = b
  strictMul : ∀ {a b c : R}, a < b → 0 < c → a*c < b*c

open Scalar
theorem both {A B C : Type} (f : A → B → C) {x y : A} {z w : B} (e : x = y) (h : z = w) : f x z = f y w := by cases e; cases h; rfl
variable {R : Type} [Scalar R]

def total (n : Nat) (f : Nat → R) : R :=
  Nat.rec 0 (fun j a => a + f j) n

theorem scale (n : Nat) (f : Nat → R) (x : R) :
    total n f * x = total n (fun i => f i * x) := by
  induction n with
  | zero => exact zeroMul x
  | succ n ih => exact (distR _ _ _).trans (congrArg (· + f n*x) ih)

theorem fluxSum (n : Nat) (f g : Nat → R)
    (h : ∀ i, i < n → f i = g (i+1) - g i) :
    total n f = g n - g 0 := by
  induction n with
  | zero => exact (self _).symm
  | succ n ih =>
    exact (both (· + ·) (ih fun i hi => h i (Nat.lt_succ_of_lt hi))
      (h n (Nat.lt_succ_self n))).trans (telescope _ _ _)

/-- k = 2m+1. The flux is the Wronskian across edge (j-1,j).
The local law is the difference of the two product-to-sum recurrences.
The two end values differ because sine is antiperiodic. -/
structure TrigTable (R : Type) [Scalar R] where
  m : Nat
  nonempty : 0 < m
  s : Nat → R
  c : R
  cos : Nat → Nat → R
  prevS : Nat → R
  prevCos : Nat → Nat → R
  sineShift : ∀ j, prevS (j+1) = s j
  cosShift : ∀ r j, prevCos r (j+1) = cos r j
  startS : s 0 = 0
  startPrev : prevS 0 = -s 1
  endS : s (2*m+1) = 0
  endPrev : prevS (2*m+1) = s 1
  startCos : ∀ r, cos r 0 = one
  endCos : ∀ r, cos r (2*m+1) = one
  cotHalf : R
  halfTan : R
  sinePos : 0 < s 1
  constant : cos 0 1 = one
  top : c < one
  halfAngle : cotHalf * (one-c) = s 1
  middle : cos m 1 = -c
  tangent : halfTan * (c - (-c)) = s 1
  symmetry : ∀ r j, r+j = 2*m+1 → cos j 1 = cos r 1
  monotone : ∀ i j, 0 < i → i < j → j ≤ m → cos j 1 < cos i 1
  below : ∀ r, 0 < r → r ≤ 2*m → cos r 1 < c
  sineProduct : ∀ j, j < 2*m+1 → s j*c + s j*c = s (j+1) + prevS j
  cosProduct : ∀ r j, r ≤ 2*m → j < 2*m+1 →
    cos r j*cos r 1 + cos r j*cos r 1 = cos r (j+1) + prevCos r j

namespace TrigTable
variable (t : TrigTable R)

def eigen (r : Nat) := total (2*t.m+1) fun j => t.s j * t.cos r j

def flux (r j : Nat) := t.prevS j*t.cos r j - t.s j*t.prevCos r j

theorem localStep (r j : Nat) (hr : r ≤ 2*t.m) (hj : j < 2*t.m+1) :
    (t.s j*t.cos r j + t.s j*t.cos r j)*(t.cos r 1-t.c) =
      t.flux r (j+1) - t.flux r j := by
  unfold flux
  rw [t.sineShift,t.cosShift,diffR,distR,distR]
  have e : ∀ a b c : R, a*b*c + a*b*c = a*(b*c+b*c) := by
    intro a b c
    rw [dist,assoc]
  rw [e, t.cosProduct r j hr hj, comm (t.s j) (t.cos r j), e, t.sineProduct j hj,
    dist, dist, cross, comm (t.cos r j) (t.s (j+1)), comm (t.cos r j) (t.prevS j)]

theorem boundary (r : Nat) : t.flux r (2*t.m+1) - t.flux r 0 = t.s 1+t.s 1 := by
  unfold flux
  rw [t.endPrev,t.endCos,t.endS,t.startPrev,t.startCos,t.startS,
    unit,zeroMul,subZero,unit,zeroMul,subZero,subNeg]

theorem doubleSum (n : Nat) (f : Nat → R) :
    total n f + total n f = total n (fun i => f i + f i) := by
  induction n with
  | zero => exact zeroAdd _
  | succ n ih => exact (shuffle _ _ _ _).trans (congrArg (· + (f n + f n)) ih)

theorem telescoping (r : Nat) (hr : r ≤ 2*t.m) :
    t.eigen r * (t.cos r 1 - t.c) = t.s 1 := by
  apply doubleCancel
  unfold eigen
  rw [← distR, doubleSum, scale]
  exact (fluxSum _ _ (t.flux r) (fun j hj => t.localStep r j hr hj)).trans (t.boundary r)

theorem constantMode : t.eigen 0 = t.cotHalf ∧ 0 < t.eigen 0 := by
  have e := t.telescoping 0 (Nat.zero_le _)
  rw [t.constant] at e
  exact ⟨quotientUnique (posDiff t.top) (e.trans t.halfAngle.symm),
    quotientPos (posDiff t.top) (e.symm ▸ t.sinePos : 0 < t.eigen 0 * (one-t.c))⟩

theorem cost (r : Nat) (a : 0 < r) (b : r ≤ 2*t.m) :
    (-t.eigen r) * (t.c - t.cos r 1) = t.s 1 ∧ 0 < -t.eigen r := by
  have e := (Scalar.flip _ _ _).trans (t.telescoping r b)
  exact ⟨e, quotientPos (posDiff (t.below r a b)) (e.symm ▸ t.sinePos)⟩

theorem negative (r : Nat) (a : 0 < r) (b : r ≤ 2*t.m) :
    t.eigen r < 0 := negLt (t.cost r a b).2

theorem midBound : t.m ≤ 2*t.m := by
  rw [Nat.two_mul]
  exact Nat.le_add_right _ _

theorem extremum : -t.eigen t.m = t.halfTan := by
  have e := (t.cost t.m t.nonempty t.midBound).1
  have h := t.below t.m t.nonempty t.midBound
  rw [t.middle] at e h
  exact quotientUnique (posDiff h) (e.trans t.tangent.symm)

theorem foldMode (r : Nat) (a : 0 < r) (b : r ≤ 2*t.m) :
    t.cos r 1 = t.cos t.m 1 ∨ t.cos t.m 1 < t.cos r 1 := by
  have first : ∀ i, 0 < i → i ≤ t.m →
      t.cos i 1 = t.cos t.m 1 ∨ t.cos t.m 1 < t.cos i 1 := by
    intro i hi h
    cases Nat.lt_or_eq_of_le h with
    | inl l => exact .inr (t.monotone i _ hi l (Nat.le_refl _))
    | inr e => exact .inl (congrArg (fun j => t.cos j 1) e)
  cases Nat.lt_or_ge t.m r with
  | inr h => exact first r a h
  | inl h =>
    obtain ⟨d, hd⟩ := Nat.le.dest b
    have e : r+(d+1) = 2*t.m+1 := congrArg Nat.succ hd
    rw [← t.symmetry _ _ e]
    apply first _ (Nat.zero_lt_succ _)
    cases Nat.lt_or_ge t.m (d+1) with
    | inr l => exact l
    | inl l =>
      have q := Nat.add_le_add h l
      rw [e, Nat.succ_add, Nat.add_succ, ← Nat.two_mul] at q
      exact False.elim (Nat.lt_irrefl _ q)

theorem minimumCost (r : Nat) (a : 0 < r) (b : r ≤ 2*t.m) :
    -t.eigen r = t.halfTan ∨ t.halfTan < -t.eigen r := by
  rw [← t.extremum]
  have h := (t.cost r a b).1.trans (t.cost t.m t.nonempty t.midBound).1.symm
  have p := posDiff (t.below r a b)
  cases t.foldMode r a b with
  | inl e =>
    rw [← e] at h
    exact .inl (quotientUnique p h)
  | inr e => exact .inr (inverseOrder p (Scalar.reverse e)
      (t.cost t.m t.nonempty t.midBound).2 h)

end TrigTable

def mass (t : TrigTable R) (w : Nat → R) := total (2*t.m+1) w

def action (t : TrigTable R) (w : Nat → R) (i : Nat) :=
  mass t fun j => t.s (i-j+(j-i)) * w j

def dot (t : TrigTable R) (w v : Nat → R) := mass t fun i => w i * v i

def centre (t : TrigTable R) (k : R) (w : Nat → R) :=
  fun i => w i - mass t w / k

def variance (t : TrigTable R) (k : R) (w : Nat → R) :=
  dot t (centre t k w) (centre t k w)

def deficit (t : TrigTable R) (k : R) (w : Nat → R) :=
  mass t w * mass t w / k * t.eigen 0 - dot t w (action t w)

/-- Real Fourier coordinates, with cosine at r and sine at k-r.
Synthesis reconstructs the centred vector. The basis consists of
normalised eigenvectors. Symmetry is stated as self-adjointness. -/
structure OddCirculantKernel (R : Type) [Scalar R] extends TrigTable R where
  k : R
  count : k = mass toTrigTable (fun _ => one)
  basis : Nat → Nat → R
  coord : (Nat → R) → Nat → R
  analysis : ∀ w i, i < 2*m → coord w i = dot toTrigTable w (basis i)
  synthesis : ∀ w j, j < 2*m+1 → centre toTrigTable k w j =
    total (2*m) (fun i => basis i j * coord w i)
  projection : ∀ w v, dot toTrigTable (centre toTrigTable k w) (centre toTrigTable k v) =
    dot toTrigTable w (centre toTrigTable k v)
  adjoint : ∀ w v, dot toTrigTable (fun j => -action toTrigTable w j) v =
    dot toTrigTable w (fun j => -action toTrigTable v j)
  eigenbasis : ∀ i j, i < 2*m → j < 2*m+1 →
    -action toTrigTable (basis i) j = -toTrigTable.eigen (i+1)*basis i j
  splitConstant : ∀ w, deficit toTrigTable k w =
    dot toTrigTable (centre toTrigTable k w)
      (centre toTrigTable k (fun j => -action toTrigTable w j))
  uniform : ∀ x i, i < 2*m → coord (fun _ => x) i = 0
  pureMode : ∀ i j, i < 2*m → j < 2*m → i ≠ j → coord (basis i) j = 0
  normal : ∀ i, i < 2*m → variance toTrigTable k (basis i) = one
  meanZero : ∀ i, i < 2*m → mass toTrigTable (basis i) = 0
  onePos : (0:R) < one

theorem totalEq (n : Nat) (f g : Nat → R) (h : ∀ i, i < n → f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih => exact both (· + ·) (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

def Good (a b : R) := a-b = 0 ∨ 0 < a-b

theorem combine {a b c d : R} (x : Good a b) (y : Good c d) :
    Good (a+c) (b+d) ∧ (a+c = b+d ↔ a = b ∧ c = d) := by
  unfold Good at *
  rw [subSum]
  constructor
  · cases x with
    | inl e => rw [e, zeroAdd]; exact y
    | inr p =>
      cases y with
      | inl e => rw [e, addZero]; exact .inr p
      | inr q => exact .inr (addPos p q)
  · constructor
    · intro h
      have z := (subSum a c b d).symm.trans ((congrArg (· - (b+d)) h).trans (self _))
      cases x with
      | inl e => rw [e, zeroAdd] at z; exact ⟨eqDiff e, eqDiff z⟩
      | inr p =>
        cases y with
        | inl e => rw [e, addZero] at z; exact False.elim (ne p z)
        | inr q => exact False.elim (ne (addPos p q) z)
    · exact fun h => both (· + ·) h.1 h.2

theorem modalBound (n : Nat) (a : R) (b x : Nat → R)
    (h : ∀ i, i < n → b i = a ∨ a < b i) :
    Good (total n fun i => b i * (x i*x i)) (a * total n fun i => x i*x i) ∧
    (total n (fun i => b i * (x i*x i)) = a * total n (fun i => x i*x i) ↔
      ∀ i, i < n → a < b i → x i = 0) := by
  induction n with
  | zero =>
    change Good 0 (a*0) ∧ (0 = a*0 ↔ _)
    rw [mulZero]
    exact ⟨.inl (self _), ⟨fun _ i hi => False.elim (Nat.not_lt_zero i hi), fun _ => rfl⟩⟩
  | succ n ih =>
    have prev := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have step : Good (b n*(x n*x n)) (a*(x n*x n)) ∧
        (b n*(x n*x n) = a*(x n*x n) ↔ (a < b n → x n = 0)) := by
      cases sq (x n) with
      | inl e =>
        rw [e, mulZero, mulZero, mulZero]
        exact ⟨.inl (self _), ⟨fun _ _ => rfl, fun _ => rfl⟩⟩
      | inr p =>
        cases h n (Nat.lt_succ_self n) with
        | inl e =>
          rw [e]
          exact ⟨.inl (self _), ⟨fun _ l => False.elim (ne (posDiff l) (self _)), fun _ => rfl⟩⟩
        | inr l =>
          have q := posDiff (strictMul l p)
          exact ⟨.inr q, ⟨fun e => False.elim (ne q
            ((congrArg (· - a*(x n*x n)) e).trans (self _))), fun f => by
              rw [f l, mulZero, mulZero, mulZero]⟩⟩
    change Good (total n _ + _) (a*(total n _ + _)) ∧
      (total n _ + _ = a*(total n _ + _) ↔ _)
    rw [dist]
    have r := combine prev.1 step.1
    refine ⟨r.1, r.2.trans ?_⟩
    constructor
    · intro z i hi
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl l => exact prev.2.mp z.1 i l
      | inr e => cases e; exact step.2.mp z.2
    · intro z
      exact ⟨prev.2.mpr fun i hi => z i (Nat.lt_succ_of_lt hi),
        step.2.mpr (z n (Nat.lt_succ_self n))⟩

theorem leftScale (n : Nat) (f : Nat → R) (x : R) :
    x * total n f = total n (fun i => x*f i) := by
  rw [comm, scale]
  exact totalEq _ _ _ fun _ _ => comm _ _

theorem addTotals (n : Nat) (f g : Nat → R) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => exact (zeroAdd _).symm
  | succ n ih => exact (congrArg (· + (f n+g n)) ih).trans (shuffle _ _ _ _)

theorem swapTotals (n m : Nat) (f : Nat → Nat → R) :
    total n (fun i => total m (f i)) = total m (fun j => total n fun i => f i j) := by
  induction n with
  | zero =>
    have h : total m (fun _ => (0:R)) = 0 := by
      induction m with
      | zero => rfl
      | succ m ih => exact (addZero _).trans ih
    exact h.symm
  | succ n ih =>
    exact (congrArg (· + total m (f n)) ih).trans
      (addTotals m (fun j => total n fun i => f i j) (f n)).symm

namespace OddCirculantKernel
variable (u : OddCirculantKernel R) (w : Nat → R)

theorem orthogonal (v : Nat → R) :
    dot u.toTrigTable (centre u.toTrigTable u.k w) (centre u.toTrigTable u.k v) =
      total (2*u.m) (fun i => u.coord w i * u.coord v i) := by
  rw [u.projection]
  refine Eq.trans (totalEq (2*u.m+1) _ (fun j =>
    total (2*u.m) fun i => w j*u.basis i j*u.coord v i) ?_) ?_
  · intro j hj
    change w j * centre _ _ _ j = _
    rw [u.synthesis v j hj, leftScale]
    exact totalEq _ _ _ fun _ _ => assoc _ _ _
  · rw [swapTotals]
    apply totalEq
    intro i hi
    rw [u.analysis w i hi]
    exact (scale _ _ _).symm

theorem diagonal (i : Nat) (hi : i < 2*u.m) :
    u.coord (fun j => -action u.toTrigTable w j) i = -u.eigen (i+1)*u.coord w i := by
  rw [u.analysis _ i hi, u.adjoint, u.analysis w i hi, comm]
  unfold dot mass
  rw [scale]
  apply totalEq
  intro j hj
  dsimp only
  rw [u.eigenbasis i j hi hj, comm (-u.eigen _), assoc]

theorem parseval :
    variance u.toTrigTable u.k w = total (2*u.m) (fun i => u.coord w i*u.coord w i) ∧
    deficit u.toTrigTable u.k w = total (2*u.m)
      (fun i => -u.eigen (i+1)*(u.coord w i*u.coord w i)) := by
  refine ⟨u.orthogonal w w, (u.splitConstant w).trans ((u.orthogonal _ _).trans ?_)⟩
  apply totalEq
  intro i hi
  rw [u.diagonal w i hi, rotate]

theorem directionalStability :
    u.halfTan * variance u.toTrigTable u.k w ≤ deficit u.toTrigTable u.k w ∧
    (deficit u.toTrigTable u.k w = u.halfTan * variance u.toTrigTable u.k w ↔
      ∀ i, i < 2*u.m → u.halfTan < -u.eigen (i+1) → u.coord w i = 0) := by
  rw [(u.parseval w).1, (u.parseval w).2]
  have h := modalBound (2*u.m) u.halfTan (fun i => -u.eigen (i+1)) (u.coord w)
    (fun i hi => u.minimumCost (i+1) (Nat.zero_lt_succ i) hi)
  exact ⟨leDiff h.1, h.2⟩

theorem balanced (x : R) :
    deficit u.toTrigTable u.k (fun _ => x) =
      u.halfTan * variance u.toTrigTable u.k (fun _ => x) :=
  (u.directionalStability _).2.mpr fun i hi _ => u.uniform x i hi

theorem predStep (n : Nat) (h : 0 < n) : n-1+1 = n := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ _ => rfl

theorem sharpness (a : R) (ha : u.halfTan < a) :
    ∃ v, mass u.toTrigTable v = 0 ∧
      deficit u.toTrigTable u.k v = u.halfTan * variance u.toTrigTable u.k v ∧
      deficit u.toTrigTable u.k v < a * variance u.toTrigTable u.k v := by
  have e := predStep _ u.nonempty
  have b : u.m-1 < 2*u.m := Nat.le_trans (Nat.le_of_eq e) u.midBound
  have z := (u.directionalStability (u.basis (u.m-1))).2.mpr (by
    intro j hj l
    apply u.pureMode _ _ b hj
    intro he
    rw [← he, e, u.extremum] at l
    exact ne (posDiff l) (self _))
  refine ⟨_, u.meanZero _ b, z, ?_⟩
  rw [z, u.normal _ b]
  exact strictMul ha u.onePos
end OddCirculantKernel

namespace Pentagon
/-- Numerators in the basis 1, √5. Denominators are cleared in each identity. -/
structure Q where
  a : Int
  b : Int

instance : BEq Q := ⟨fun x y => decide (x.a = y.a) && decide (x.b = y.b)⟩
instance : Add Q := ⟨fun x y => ⟨x.a+y.a,x.b+y.b⟩⟩
instance : Mul Q := ⟨fun x y => ⟨x.a*y.a+5*x.b*y.b,x.a*y.b+x.b*y.a⟩⟩
def z (a : Int) : Q := ⟨a,0⟩
def rad : Q := ⟨5,2⟩

/-- A + B u where u² = 5 + 2√5. -/
structure K where
  a : Q
  b : Q

instance : Add K := ⟨fun x y => ⟨x.a+y.a,x.b+y.b⟩⟩
instance : Mul K := ⟨fun x y => ⟨x.a*y.a+rad*x.b*y.b,x.a*y.b+x.b*y.a⟩⟩
def int (a : Int) : K := ⟨z a,z 0⟩
def u : K := ⟨z 0,z 1⟩
def twiceEta : K := ⟨z 0,⟨-2,1⟩⟩
def twiceGap := int 2*u + twiceEta
def alpha200 : Q := ⟨15,7⟩

theorem radicals :
    u*u = ⟨rad,z 0⟩ ∧ twiceEta*twiceEta = ⟨⟨5,-2⟩,z 0⟩ ∧
    twiceGap = ⟨z 0,⟨0,1⟩⟩ := ⟨rfl,rfl,rfl⟩

-- 25 α tan θ = cos²(θ/2) u, with 8 cos²(θ/2) = 5 + √5.
theorem areaCoefficient :
    (K.mk alpha200 (z 0))*twiceEta = (K.mk ⟨5,1⟩ (z 0))*u ∧
    alpha200*alpha200 + z (-30)*alpha200 + z (-20) = z 0 ∧
    alpha200.b ≠ 0 := by exact ⟨rfl,rfl,by decide⟩

def quartic (x : K) (b d : Int) := x*x*x*x + int b*x*x + int d

-- Determinant of the columns 1,x,x²,x³ in the tower basis, up to sign.
def powerMinor (x : K) :=
  (x*x).a.b * (x.b.a*(x*x*x).b.b - x.b.b*(x*x*x).b.a)

theorem etaPolynomial :
    quartic twiceEta (-10) 5 = int 0 ∧ powerMinor twiceEta ≠ 0 :=
  ⟨rfl,by decide +kernel⟩

theorem gapPolynomial :
    quartic twiceGap (-50) 125 = int 0 ∧ powerMinor twiceGap ≠ 0 :=
  ⟨rfl,by decide +kernel⟩

/-- Strict sign by squaring only when the coefficients have opposite signs. -/
def positive (x : Q) : Bool :=
  if x.b < 0 then decide (0 < x.a) && decide (5*x.b*x.b < x.a*x.a)
  else if x.a < 0 then decide (x.a*x.a < 5*x.b*x.b)
  else decide (0 < x.a+x.b)

-- 1/3 < η < 3/8 by comparison of the squares of 2η.
theorem separation :
    positive (z 9*(twiceEta*twiceEta).a + z (-4)) = true ∧
    positive (z 9 + z (-16)*(twiceEta*twiceEta).a) = true ∧
    positive twiceEta.b = true := ⟨rfl,rfl,rfl⟩

def indices := [0,1,2,3,4]
def sum5 (f : Nat → Q) := indices.foldr (fun i a => f i + a) (z 0)
def distance (i j : Nat) := i-j+(j-i)

-- 4 cos(2πj/5), 4 S/u and 2 λ/u.
def cosine (j : Nat) : Q :=
  match j%5 with
  | 0 => z 4
  | 1 | 4 => ⟨-1,1⟩
  | _ => ⟨-1,-1⟩

def sine (j : Nat) : Q :=
  match j%5 with
  | 0 => z 0
  | 1 | 4 => ⟨3,-1⟩
  | _ => ⟨-1,1⟩

def lam (r : Nat) : Q :=
  match r with
  | 0 => z 2
  | 1 | 4 => ⟨-3,1⟩
  | _ => ⟨2,-1⟩

theorem order :
    lam 1 = lam 4 ∧ lam 2 = lam 3 ∧ lam 2 + twiceEta.b = z 0 ∧
    positive (lam 2 + z (-1)*lam 1) = true ∧ positive twiceEta.b = true ∧
    lam 0 = z 2 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem spectrum : indices.all (fun r =>
    (sum5 (fun j => sine j*cosine (r*j)) == z 8*lam r) &&
    (lam r*(cosine r + Q.mk (-1) (-1)) == z 2*sine 1) &&
    indices.all (fun i => sum5 (fun j => sine (distance i j)*cosine (r*j)) ==
      z 2*lam r*cosine (r*i))) = true := by decide +kernel

-- 20 times the real orthogonal projector onto the conjugate pair ±r.
def proj (r i j : Nat) := z 2*cosine (r*distance i j)
def product (a b : Nat → Nat → Q) (i j : Nat) := sum5 fun l => a i l*b l j
def matrixCheck (f : Nat → Nat → Bool) := indices.all fun i => indices.all (f i)

theorem projectors : matrixCheck (fun i j =>
    (product (proj 1) (proj 1) i j == z 20*proj 1 i j) &&
    (product (proj 2) (proj 2) i j == z 20*proj 2 i j) &&
    (product (proj 1) (proj 2) i j == z 0)) = true := by decide +kernel

theorem parsevalMatrix : matrixCheck (fun i j =>
    (z 4 + proj 1 i j + proj 2 i j == if i == j then z 20 else z 0) &&
    (z 8 + lam 1*proj 1 i j + lam 2*proj 2 i j ==
      z 10*sine (distance i j))) = true := by decide +kernel

-- 800/u times the slack matrix is (2/u)(λ₂-λ₁) times (20 P₁)ᵀ(20 P₁).
theorem slackGram : matrixCheck (fun i j =>
    z 160 + z (-200)*sine (distance i j) +
      z (-20)*twiceEta.b*((if i == j then z 20 else z 0) + z (-4)) ==
    (lam 2 + z (-1)*lam 1)*product (proj 1) (proj 1) i j) = true := by decide +kernel

theorem equalityVectors :
    sum5 (fun j => cosine (2*j)) = z 0 ∧
    sum5 (fun j => cosine (2*j)*cosine (2*j)) = z 40 ∧
    indices.all (fun i => (sum5 (proj 1 i) == z 0) &&
      (sum5 (fun j => proj 1 i j*cosine (2*j)) == z 0)) = true :=
  ⟨rfl,rfl,by decide +kernel⟩


/-- An ordered scalar realisation of integer pairs. The inequalities below
use units u/800, so the input vector need not admit division by five. -/
structure Realisation (R : Type) [Scalar R] where
  lift : Q → R
  add : ∀ a b, lift (a+b) = lift a + lift b
  mul : ∀ a b, lift (a*b) = lift a * lift b
  zero : lift (z 0) = 0
  pos : ∀ a, positive a = true → 0 < lift a

inductive Index where
  | a | b | c | d | e

def idx : Index → Nat
  | .a => 0
  | .b => 1
  | .c => 2
  | .d => 3
  | .e => 4

def fiveSum (f : Index → R) := f .a + (f .b + (f .c + (f .d + (f .e + 0))))

theorem sumMul (f : Index → R) (x : R) :
    fiveSum f * x = fiveSum (fun i => f i*x) := by
  unfold fiveSum
  rw [distR, distR, distR, distR, distR, zeroMul]

theorem mulSum (f : Index → R) (x : R) :
    x * fiveSum f = fiveSum (fun i => x*f i) := by
  unfold fiveSum
  rw [dist, dist, dist, dist, dist, mulZero]

theorem sumCongr (f g : Index → R) (h : ∀ i, f i = g i) : fiveSum f = fiveSum g := by
  unfold fiveSum
  rw [h, h, h, h, h]

theorem sumDiff (f g : Index → R) :
    fiveSum f - fiveSum g = fiveSum (fun i => f i - g i) := by
  unfold fiveSum
  rw [subSum, subSum, subSum, subSum, subSum, self]

theorem sumPositive (f : Index → R) (h : ∀ i, f i = 0 ∨ 0 < f i) :
    fiveSum f = 0 ∨ 0 < fiveSum f := by
  have step : ∀ {x y : R}, x = 0 ∨ 0 < x → y = 0 ∨ 0 < y → x+y = 0 ∨ 0 < x+y := by
    intro x y hx hy
    cases hx with
    | inl e => rw [e, zeroAdd]; exact hy
    | inr p =>
      cases hy with
      | inl e => rw [e, addZero]; exact .inr p
      | inr q => exact .inr (addPos p q)
  exact step (h _) (step (h _) (step (h _) (step (h _) (step (h _) (.inl rfl)))))

def matrixForm (M : Index → Index → R) (w : Index → R) :=
  fiveSum fun i => fiveSum fun j => M i j * (w i*w j)

theorem formDiff (A B : Index → Index → R) (w : Index → R) :
    matrixForm A w - matrixForm B w = matrixForm (fun i j => A i j - B i j) w := by
  unfold matrixForm
  rw [sumDiff]
  apply sumCongr
  intro i
  rw [sumDiff]
  exact sumCongr _ _ fun j => (diff _ _ _).symm

theorem sumSwap (f : Index → Index → R) :
    fiveSum (fun i => fiveSum (f i)) = fiveSum (fun j => fiveSum fun i => f i j) := by
  have plusSum : ∀ g h : Index → R, fiveSum (fun i => g i+h i) = fiveSum g + fiveSum h := by
    intro g h
    unfold fiveSum
    symm
    rw [shuffle (g .a), shuffle (g .b), shuffle (g .c), shuffle (g .d), shuffle (g .e), zeroAdd]
  have step : ∀ g h : Index → R, fiveSum g + fiveSum h = fiveSum (fun i => g i+h i) :=
    fun g h => (plusSum g h).symm
  have z0 : fiveSum (fun _ => (0:R)) = 0 := by
    unfold fiveSum
    rw [zeroAdd,zeroAdd,zeroAdd,zeroAdd,zeroAdd]
  change fiveSum (f .a) + (fiveSum (f .b) + (fiveSum (f .c) +
    (fiveSum (f .d) + (fiveSum (f .e) + 0)))) = _
  rw [← z0, step, step, step, step, step]
  rfl

def gram (p : Index → Index → R) (i j : Index) :=
  fiveSum fun l => p l i*p l j

def component (p : Index → Index → R) (w : Index → R) (l : Index) :=
  fiveSum fun i => p l i*w i

theorem gramForm (p : Index → Index → R) (w : Index → R) :
    matrixForm (gram p) w = fiveSum (fun l => component p w l * component p w l) := by
  unfold matrixForm gram
  have row : ∀ i : Index,
      fiveSum (fun j => fiveSum (fun l => p l i*p l j) * (w i*w j)) =
      fiveSum (fun l => p l i*w i * component p w l) := by
    intro i
    refine Eq.trans (sumCongr _ (fun j => fiveSum fun l =>
      p l i*w i*(p l j*w j)) ?_) ?_
    · intro j
      rw [sumMul]
      exact sumCongr _ _ fun l => interchange _ _ _ _
    · rw [sumSwap]
      exact sumCongr _ _ fun l => (mulSum _ _).symm
  refine (sumCongr _ _ row).trans ?_
  rw [sumSwap]
  exact sumCongr _ _ fun l => (sumMul _ _).symm

def upper (i j : Index) := z 160 + z (-200)*sine (distance (idx i) (idx j))
def lower (i j : Index) :=
  z 20*twiceEta.b*((if idx i == idx j then z 20 else z 0) + z (-4))
def delta := lam 2 + z (-1)*lam 1

theorem entry (i j : Index) :
    upper i j = lower i j + delta * sum5 (fun l => proj 1 l (idx i)*proj 1 l (idx j)) := by
  cases i <;> cases j <;> rfl

namespace Realisation
variable (h : Realisation R)

def matrix (M : Index → Index → Q) := fun i j => h.lift (M i j)
def P := h.matrix fun i j => proj 1 (idx i) (idx j)

theorem liftSum (f : Nat → Q) :
    h.lift (sum5 f) = fiveSum (fun i => h.lift (f (idx i))) := by
  change h.lift (f 0 + (f 1 + (f 2 + (f 3 + (f 4 + z 0))))) = _
  rw [h.add,h.add,h.add,h.add,h.add,h.zero]
  rfl

theorem coefficients (i j : Index) :
    h.matrix upper i j - h.matrix lower i j = h.lift delta * gram h.P i j := by
  unfold matrix
  rw [entry, h.add, cancelAdd, h.mul, h.liftSum]
  exact congrArg (h.lift delta * ·) (sumCongr _ _ fun _ => h.mul _ _)

theorem slack (w : Index → R) :
    matrixForm (h.matrix upper) w - matrixForm (h.matrix lower) w =
    h.lift delta * fiveSum (fun l => component h.P w l * component h.P w l) := by
  rw [formDiff, ← gramForm]
  unfold matrixForm
  rw [mulSum]
  apply sumCongr
  intro i
  rw [mulSum]
  apply sumCongr
  intro j
  exact (congrArg (· * (w i*w j)) (h.coefficients i j)).trans (assoc _ _ _).symm

theorem pentagonStability (w : Index → R) :
    matrixForm (h.matrix lower) w ≤ matrixForm (h.matrix upper) w := by
  apply leDiff
  rw [h.slack]
  cases sumPositive (fun l => component h.P w l * component h.P w l) (fun i => by
    cases sq (component h.P w i) with
    | inl e => rw [e, mulZero]; exact .inl rfl
    | inr p => exact .inr p) with
  | inl e => exact .inl ((congrArg (h.lift delta * ·) e).trans (mulZero _))
  | inr p => exact .inr (mulPos (h.pos _ rfl) p)


theorem equality (w : Index → R) (v : ∀ i, component h.P w i = 0) :
    matrixForm (h.matrix upper) w = matrixForm (h.matrix lower) w := by
  apply eqDiff
  rw [h.slack]
  have e : fiveSum (fun l => component h.P w l * component h.P w l) = 0 := by
    unfold fiveSum
    dsimp only
    rw [v,v,v,v,v,mulZero,zeroAdd,zeroAdd,zeroAdd,zeroAdd,zeroAdd]
  rw [e,mulZero]

theorem balancedEquality (x : R) :
    matrixForm (h.matrix upper) (fun _ => x) = matrixForm (h.matrix lower) (fun _ => x) := by
  apply h.equality
  intro i
  have row : sum5 (proj 1 (idx i)) = z 0 := by cases i <;> rfl
  exact (sumMul (fun j => h.P i j) x).symm.trans
    ((congrArg (· * x) ((h.liftSum (proj 1 (idx i))).symm.trans
      ((congrArg h.lift row).trans h.zero))).trans (zeroMul _))

def mode (i : Index) := h.lift (cosine (2*idx i))

theorem extremalEquality :
    matrixForm (h.matrix upper) h.mode = matrixForm (h.matrix lower) h.mode := by
  apply h.equality
  intro i
  let f := fun j => proj 1 (idx i) j * cosine (2*j)
  have row : sum5 f = z 0 := by cases i <;> rfl
  exact (sumCongr _ (fun j => h.lift (f (idx j))) (fun _ => (h.mul _ _).symm)).trans
    ((h.liftSum f).symm.trans ((congrArg h.lift row).trans h.zero))

theorem witness :
    fiveSum h.mode = 0 ∧ fiveSum (fun i => h.mode i*h.mode i) = h.lift (z 40) := by
  refine ⟨(h.liftSum (fun j => cosine (2*j))).symm.trans
    ((congrArg h.lift equalityVectors.1).trans h.zero), ?_⟩
  let f := fun j => cosine (2*j)*cosine (2*j)
  exact (sumCongr _ (fun j => h.lift (f (idx j))) (fun _ => (h.mul _ _).symm)).trans
    ((h.liftSum f).symm.trans (congrArg h.lift equalityVectors.2.1))

-- ε is measured in the same units u/800 as the two forms.
theorem counterexample (ε : R) (p : 0 < ε) :
    matrixForm (h.matrix upper) h.mode <
      matrixForm (h.matrix lower) h.mode + ε * fiveSum (fun i => h.mode i*h.mode i) := by
  rw [h.extremalEquality, h.witness.2]
  exact ltAdd _ (mulPos p (h.pos _ rfl))
end Realisation
end Pentagon

namespace Cyclotomic
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
abbrev Poly := List Int

/-- x^d = relation(x), and a bracket for the intended root in millionths. -/
structure Table where
  k : Nat
  relation : Poly
  lower : Int

def plus (a b : Poly) := List.zipWith (· + ·) a b
def times (n : Int) (a : Poly) := a.map (n * ·)
def same (a b : Poly) := (List.zipWith (fun x y => decide (x = y)) a b).all id &&
  decide (a.length = b.length)

namespace Table
variable (t : Table)
def const (n : Int) := n :: t.relation.tail.map (fun _ => (0:Int))
def shift (a : Poly) :=
  plus (0 :: a) (times (a.getLastD 0) t.relation)
def mul (a b : Poly) := a.foldr (fun n q => plus (times n b) (t.shift q)) (t.const 0)

-- The two Chebyshev recurrences give sin(jθ)/sin θ and 2 cos(jθ).
def seq (a b : Poly) (j : Nat) :=
  (Nat.rec (motive := fun _ => Poly × Poly) (a,b) (fun _ v => (v.2, plus (t.shift v.2) (times (-1) v.1))) j).1
def sin (j : Nat) := t.seq (t.const 0) (t.const 1) (j%(2*t.k))
def cos (j : Nat) := t.seq (t.const 2) (t.shift (t.const 1)) (j%(2*t.k))

def sum (f : Nat → Poly) :=
  (List.range t.k).foldr (fun i a => plus (f i) a) (t.const 0)
def twiceEigen (r : Nat) := t.sum fun j => t.mul (t.sin j) (t.cos (2*r*j))

def scale : Int := 1000000
def evalAt (p : Poly) (x : Int) :=
  (p.foldr (fun a v => (v.1*x+a*v.2, v.2*scale)) ((0:Int),(1:Int))).1

-- Lower bound by choosing the endpoint separately for each monomial.
def lowerBound (p : Poly) :=
  (List.range p.length).foldr (fun j a =>
    let b := (p.drop j).headD 0
    let x := if b < 0 then t.lower+1 else t.lower
    a + b*x^j*scale^(p.length-j)) (0:Int)

def bracket :=
  let p := times (-1) t.relation ++ [1]
  decide (evalAt p t.lower ≤ 0) && decide (0 < evalAt p (t.lower+1))

def test :=
  let m := t.k/2
  let x := t.cos 1
  let modes := List.range t.k
  t.bracket && same (t.sin t.k) (t.const 0) &&
  same (t.cos (2*m)) (times (-1) x) &&
  same (t.mul (t.twiceEigen m) x) (t.const (-2)) &&
  modes.all fun r =>
    let y := t.cos (2*r)
    let l := t.twiceEigen r
    same (t.sin r) (t.sin (t.k-r)) &&
    same y (t.cos (2*(t.k-r))) &&
    same (t.mul l (plus y (times (-1) x))) (t.const 4) &&
    same (t.sum fun j => t.cos (2*r*j)) (t.const (if r == 0 then 2*t.k else 0)) &&
    (if r == 0 then decide (0 < t.lowerBound l)
     else decide (t.lowerBound (times (-1) l) > 0) &&
       decide (0 < t.lowerBound (plus x (times (-1) y)))) &&
    (if r < m then decide (0 < t.lowerBound (plus y (times (-1) (t.cos (2*(r+1))))))
     else true)
end Table

theorem three : Table.test ⟨3,[1],1000000⟩ = true := by decide +kernel
theorem five : Table.test ⟨5,[1,1],1618033⟩ = true := by decide +kernel
theorem seven : Table.test ⟨7,[-1,2,1],1801937⟩ = true := by decide +kernel
theorem nine : Table.test ⟨9,[1,3,0],1879385⟩ = true := by decide +kernel
theorem eleven : Table.test ⟨11,[1,-3,-3,4,1],1918985⟩ = true := by decide +kernel

end Cyclotomic
end OddPolygon
