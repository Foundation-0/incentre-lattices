import PerfectPolycubeCycleObstruction.Maximum

namespace Poly

-- A source cut at unit level k partitions the other axes by their edge
-- heights. An unused direction goes to the right by convention.
abbrev Mask := Nat → Bool
def full : Mask := fun _ => true
def inside (m p : Mask) : Mask := fun j => m j && p j
def outside (m p : Mask) : Mask := fun j => m j && !(p j)
def bottom (s : Cells) (i : Nat) :=
  match s with
  | [] => 0
  | p::ps => ps.foldl (fun a q => min a (coord q i)) (coord p i)

def side (s : Cells) (i k : Nat) : Mask := fun j =>
  (edges s j).any fun p => decide (coord p i ≤ bottom s i + Int.ofNat k)

def factors (w : Nat → Nat) (m : Mask) : List Nat → Nat
  | [] => 1
  | i::is => (if m i then w i else 1) * factors w m is

theorem disjointProduct (w : Nat → Nat) (m p : Mask) (xs : List Nat) :
    factors w (inside m p) xs * factors w (outside m p) xs = factors w m xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((if m x && p x then w x else 1) * _) *
      ((if m x && !(p x) then w x else 1) * _) = (if m x then w x else 1) * _
    rw [regroup, ih]
    cases m x <;> cases p x
    · rfl
    · rfl
    · exact congrArg (fun t => t * factors w m xs) (Nat.one_mul _)
    · exact congrArg (fun t => t * factors w m xs) (Nat.mul_one _)

def sumCuts (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => sumCuts f k + f k

theorem sumEqualCuts {f : Nat → Nat} {v : Nat} (h : ∀ k, f k = v) (n : Nat) :
    sumCuts f n = n*v := by
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ n ih =>
    change sumCuts f n + f n = _
    rw [ih, h, Nat.succ_mul]

def clearSource (g : Graph) (x : Nat) (xs : List Nat) :=
  (x::xs).all fun y => !(g y x)

theorem cleared {g xs x} (h : Source g xs x) :
    (xs.all fun y => !(g y x)) = true := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    change (!(g a x) && as.all fun y => !(g y x)) = true
    rw [h a (Or.inl rfl), ih (fun y k => h y (Or.inr k))]
    rfl

theorem validStep {g xs ys x tail} (d : Drop x xs ys) (s : Source g xs x)
    (o : Order g ys tail) : clearSource g x tail = true := by
  apply cleared
  intro y h
  cases h with
  | inl e =>
    cases e
    apply s
    clear s o
    induction d with
    | head => exact Or.inl rfl
    | tail _ _ ih => exact Or.inr ih
  | inr t => exact s y (dropSubset d ((orderCover o).mpr t))

-- Normalized join valuation. Each unit cut contributes the product of the
-- two complementary block measures. Reject an invalid elimination order.
def joinVolume (g : Graph) (w : Nat → Nat) (cut : Nat → Nat → Mask) :
    List Nat → Mask → Nat
  | [], _ => 1
  | i::is, m =>
    if clearSource g i is then
      if m i then sumCuts (fun k =>
        joinVolume g w cut is (inside m (cut i k)) *
        joinVolume g w cut is (outside m (cut i k))) (w i)
      else joinVolume g w cut is m
    else 0

theorem factorOrder {g xs order} (o : Order g xs order)
    (w : Nat → Nat) (cut : Nat → Nat → Mask) (m : Mask) :
    joinVolume g w cut order m = factors w m order := by
  induction o generalizing m with
  | empty => rfl
  | @step xs ys x tail d s o ih =>
    rw [joinVolume, validStep d s o, factors]
    cases e : m x with
    | false => exact (ih m).trans (Nat.one_mul _).symm
    | true =>
      apply sumEqualCuts
      intro k
      rw [ih, ih, disjointProduct]

theorem moveFactor {x xs ys} (d : Drop x xs ys) (w : Nat → Nat) (m : Mask) :
    factors w m xs = (if m x then w x else 1) * factors w m ys := by
  induction d with
  | head => rfl
  | tail y _ ih =>
    rw [factors, ih, factors, ← assoc, Nat.mul_comm (if m y then w y else 1), assoc]

theorem reorderFactors {g xs order} (o : Order g xs order) (w : Nat → Nat) (m : Mask) :
    factors w m order = factors w m xs := by
  induction o with
  | empty => rfl
  | step d _ _ ih => rw [factors, ih, moveFactor d]

theorem projectionProduct {g xs order} (o : Order g xs order)
    (w : Nat → Nat) (cut : Nat → Nat → Mask) (m : Mask) :
    joinVolume g w cut order m = factors w m xs :=
  (factorOrder o w cut m).trans (reorderFactors o w m)

theorem acyclicFactorization {g xs} (a : Acyclic g xs) (w : Nat → Nat)
    (cut : Nat → Nat → Mask) :
    ∃ order, Order g xs order ∧ ∀ m, joinVolume g w cut order m = factors w m xs := by
  obtain ⟨order,o⟩ := topological a
  exact ⟨order,o,projectionProduct o w cut⟩

def excludeAxis (i : Nat) : Mask := fun j => j != i

def projection (s : Cells) := joinVolume (dep s) (width s) (side s)

def cube2 (s : Cells) (order : List Nat) :=
  extrude2 (width s 0) (width s 1) (projection s order full)

def cube3 (s : Cells) (order : List Nat) :=
  extrude3 (width s 0) (width s 1) (width s 2)
    (projection s order (excludeAxis 2)) (projection s order (excludeAxis 0))
    (projection s order (excludeAxis 1)) (projection s order full)

theorem planarFormula {s order} (o : Order (dep s) [0,1] order) :
    cube2 s order = bound2 (width s 0) (width s 1) := by
  unfold cube2 projection
  rw [projectionProduct o]
  change extrude2 _ _ (width s 0 * (width s 1 * 1)) = _
  rw [Nat.mul_one]
  rfl

theorem spatialFormula {s order} (o : Order (dep s) [0,1,2] order) :
    cube3 s order = bound3 (width s 0) (width s 1) (width s 2) := by
  unfold cube3 projection
  rw [projectionProduct o,projectionProduct o,projectionProduct o,projectionProduct o]
  let x := width s 0
  let y := width s 1
  let z := width s 2
  change extrude3 x y z (x*(y*(1*1))) (1*(y*(z*1))) (x*(1*(z*1))) (x*(y*(z*1))) = _
  rw [Nat.mul_one y, Nat.mul_one z, Nat.one_mul, Nat.one_mul, Nat.mul_comm x z, ← assoc x y]
  rfl

theorem planarElimination {s} (h : Acyclic (dep s) [0,1]) :
    ∃ order, Order (dep s) [0,1] order ∧ cube2 s order = bound2 (width s 0) (width s 1) := by
  obtain ⟨order,o⟩ := topological h
  exact ⟨order,o,planarFormula o⟩

theorem spatialElimination {s} (h : Acyclic (dep s) [0,1,2]) :
    ∃ order, Order (dep s) [0,1,2] order ∧
      cube3 s order = bound3 (width s 0) (width s 1) (width s 2) := by
  obtain ⟨order,o⟩ := topological h
  exact ⟨order,o,spatialFormula o⟩

end Poly
