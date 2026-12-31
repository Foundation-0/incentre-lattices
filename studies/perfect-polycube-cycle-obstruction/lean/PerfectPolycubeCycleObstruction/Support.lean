import PerfectPolycubeCycleObstruction.Elimination

namespace Poly

local instance : BEq Int := ⟨fun x y => decide (x = y)⟩

theorem absentPair {α : Type} {xs : List α} {f : α → Bool} {x}
    (h : xs.any f = false) (m : x ∈ xs) : f x = false := by
  induction m with
  | head =>
    change (_ || _) = false at h
    cases e : f x with
    | false => rfl
    | true => rw [e] at h; contradiction
  | tail a _ ih =>
    change (f a || _) = false at h
    cases e : f a with
    | false => rw [e] at h; exact ih h
    | true => rw [e] at h; contradiction

theorem sourceHeight {s active i j p q}
    (src : Source (dep s) active i) (m : Has j active) (neq : (j != i) = true)
    (a : p ∈ edges s j) (b : q ∈ edges s j) : coord p i = coord q i := by
  have h := src j m
  unfold dep at h
  rw [neq] at h
  have t : ((edges s j).any fun u => (edges s j).any fun v =>
    coord u i != coord v i) = false := h
  have u : ((edges s j).any fun v => coord p i != coord v i) = false :=
    absentPair (xs := edges s j) (f := fun u => (edges s j).any fun v => coord u i != coord v i) t a
  have k := absentPair (xs := edges s j) (f := fun v => coord p i != coord v i) u b
  change (!decide (coord p i = coord q i)) = false at k
  apply of_decide_eq_true
  cases e : decide (coord p i = coord q i) with
  | true => rfl
  | false => rw [e] at k; contradiction

theorem sourceSide {s active i j p q}
    (src : Source (dep s) active i) (m : Has j active) (neq : (j != i) = true)
    (a : p ∈ edges s j) (b : q ∈ edges s j) (k : Int) :
    coord p i ≤ k → coord q i ≤ k := by
  rw [sourceHeight src m neq a b]
  exact fun h => h

-- Rational convex combinations are given by natural multiplicities.
-- An inequality L ≤ R on generators extends to the homogeneous cone.
inductive Mix (α : Type) where
  | point (p : α)
  | add (a b : Mix α)
  | scale (n : Nat) (a : Mix α)

def evaluate {α} (f : α → Nat) : Mix α → Nat
  | .point p => f p
  | .add a b => evaluate f a + evaluate f b
  | .scale n a => n * evaluate f a

theorem supportMix {α} {f g : α → Nat} (h : ∀ p, f p ≤ g p) (a : Mix α) :
    evaluate f a ≤ evaluate g a := by
  induction a with
  | point p => exact h p
  | add _ _ i j => exact Nat.add_le_add i j
  | scale n _ i => exact Nat.mul_le_mul_left n i

theorem mixLinear {α} (f g : α → Nat) (a : Mix α) :
    evaluate (fun p => f p + g p) a = evaluate f a + evaluate g a := by
  induction a with
  | point => rfl
  | add x y i j =>
    change evaluate _ x + evaluate _ y = (_ + _) + (_ + _)
    rw [i,j,Nat.add_assoc, Nat.add_left_comm (evaluate g x), ← Nat.add_assoc]
  | scale n x i =>
    change n * evaluate _ x = n * _ + n * _
    rw [i,Nat.mul_add]

-- Integer numerators at a common denominator. A support row is
-- c + b z[j+1] ≤ a z[j], with a,b nonnegative by construction.
abbrev Tail := Nat → Nat
structure Row where
  j : Nat
  a : Nat
  b : Nat
  c : Nat

def Holds (r : Row) (z : Tail) :=
  r.c + r.b * z (r.j+1) ≤ r.a * z r.j

def high (x y : Nat) := if x ≤ y then y else x
def low (x y : Nat) := if x ≤ y then x else y

theorem highLeft (x y : Nat) : x ≤ high x y := by
  unfold high
  split
  · assumption
  · exact Nat.le_refl _

theorem highRight (x y : Nat) : y ≤ high x y := by
  unfold high
  split
  · exact Nat.le_refl _
  · exact Nat.le_of_not_ge (by assumption)

theorem lowLeft (x y : Nat) : low x y ≤ x := by
  unfold low
  split
  · exact Nat.le_refl _
  · exact Nat.le_of_not_ge (by assumption)

theorem lowRight (x y : Nat) : low x y ≤ y := by
  unfold low
  split
  · assumption
  · exact Nat.le_refl _

def supTail (x y : Tail) : Tail := fun j => high (x j) (y j)
def infTail (x y : Tail) : Tail := fun j => low (x j) (y j)

theorem supportSup {r x y} (hx : Holds r x) (hy : Holds r y) : Holds r (supTail x y) := by
  change r.c + r.b * high _ _ ≤ r.a * high _ _
  unfold high
  split
  · exact Nat.le_trans hy (Nat.mul_le_mul_left _ (highRight _ _))
  · exact Nat.le_trans hx (Nat.mul_le_mul_left _ (highLeft _ _))

theorem supportInf {r x y} (hx : Holds r x) (hy : Holds r y) : Holds r (infTail x y) := by
  change r.c + r.b * low _ _ ≤ r.a * low _ _
  unfold low
  split <;> split
  · exact hx
  · exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by assumption)) _) hy
  · exact Nat.le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_of_not_ge (by assumption))) _) hx
  · exact hy

def Feasible (rows : Row → Prop) (x : Tail) := ∀ r, rows r → Holds r x

theorem feasibleSup {rows x y} (hx : Feasible rows x) (hy : Feasible rows y) :
    Feasible rows (supTail x y) := fun r h => supportSup (hx r h) (hy r h)

theorem feasibleInf {rows x y} (hx : Feasible rows x) (hy : Feasible rows y) :
    Feasible rows (infTail x y) := fun r h => supportInf (hx r h) (hy r h)

def Extremes (rows : Row → Prop) (is : List Nat) (l u : Tail) :=
  Feasible rows l ∧ Feasible rows u ∧
    ∀ z, Feasible rows z → ∀ i, Has i is → l i ≤ z i ∧ z i ≤ u i

theorem simultaneous {rows : Row → Prop} (is : List Nat)
    (base : ∃ z, Feasible rows z)
    (opts : ∀ i, ∃ l u, Extremes rows [i] l u) : ∃ l u, Extremes rows is l u := by
  induction is with
  | nil =>
    obtain ⟨z,h⟩ := base
    exact ⟨z,z,h,h,fun _ _ _ k => False.elim k⟩
  | cons i is ih =>
    obtain ⟨l,u,a,b,c⟩ := ih
    obtain ⟨p,q,d,e,f⟩ := opts i
    refine ⟨_,_,feasibleInf a d,feasibleSup b e,?_⟩
    intro z hz j m
    cases m with
    | inl eq =>
      have h := f z hz j (Or.inl eq)
      exact ⟨Nat.le_trans (lowRight _ _) h.1,Nat.le_trans h.2 (highRight _ _)⟩
    | inr t =>
      have h := c z hz j t
      exact ⟨Nat.le_trans (lowLeft _ _) h.1,Nat.le_trans h.2 (highLeft _ _)⟩

def weighted (w x : Tail) : List Nat → Nat
  | [] => 0
  | i::is => w i*x i + weighted w x is

theorem weightedMono {x y : Tail} {is : List Nat} (w : Tail)
    (h : ∀ i, Has i is → x i ≤ y i) : weighted w x is ≤ weighted w y is := by
  induction is with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left (w i) (h i (Or.inl rfl)))
      (ih fun j k => h j (Or.inr k))

theorem fiberExtrema {rows is l u z} (h : Extremes rows is l u) (hz : Feasible rows z)
    (w : Tail) : weighted w l is ≤ weighted w z is ∧ weighted w z is ≤ weighted w u is :=
  ⟨weightedMono w fun i m => (h.2.2 z hz i m).1,
   weightedMono w fun i m => (h.2.2 z hz i m).2⟩

theorem fiberWidth {l u gap : Tail} {is : List Nat} (w : Tail)
    (h : ∀ i, Has i is → l i + gap i = u i) :
    weighted w l is + weighted w gap is = weighted w u is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [weighted, weighted, weighted, Nat.add_assoc, Nat.add_left_comm (weighted w l is),
        ← Nat.add_assoc, ← Nat.mul_add, h i (Or.inl rfl), ih (fun j m => h j (Or.inr m))]

-- The nonnegative deficit along an unbounded ray cannot decrease if
-- each integer secant satisfies this cleared concavity inequality.
theorem rayMonotone (d : Nat → Nat) (a b : Nat)
    (h : ∀ k, k*d a + d (b+k*(b-a)) ≤ (k+1)*d b) : d a ≤ d b := by
  cases Nat.lt_or_ge (d b) (d a) with
  | inr p => exact p
  | inl p =>
    let k := d b + 1
    have l := Nat.le_trans (Nat.le_add_right _ _) (h k)
    have t := Nat.le_trans (Nat.mul_le_mul_left k p) l
    rw [Nat.mul_succ, Nat.succ_mul k] at t
    exact False.elim (Nat.not_lt_of_le t (Nat.add_lt_add_left (Nat.lt_succ_self _) _))

end Poly
