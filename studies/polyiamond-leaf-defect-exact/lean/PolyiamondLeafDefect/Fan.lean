import PolyiamondLeafDefect.Arithmetic

namespace Polyiamond

-- Coordinates in a corner chart are measured from the new apex.
-- For an edge with displacement (-a,b), the outward normal is (b,a).
-- Its old supporting value is H. Both (-1,0) and (0,-1) are inside.
structure Edge where
  a : Nat
  b : Nat
  x : Nat
  y : Nat
  u : Nat
  v : Nat
  atX : b*u+a*(v+1) ≤ b*(x+a)+a*y+b+a
  atY : b*(u+1)+a*v ≤ b*(x+a)+a*y+a+b

def Edge.gain (e : Edge) :=
  e.b*e.u+e.a*e.v - (e.b*(e.x+e.a)+e.a*e.y)

theorem diff_le {a b c : Nat} (h : a ≤ b+c) : a-c ≤ b := by
  have g := Nat.sub_le_sub_right h c
  have f (x y : Nat) : x+y-y = x := by
    induction y with
    | zero => rfl
    | succ y ih => exact (Nat.succ_sub_succ (x+y) y).trans ih
  rw [f] at g
  exact g

theorem min_first {a b : Nat} (h : a ≤ b) : min a b = a := by
  rw [Nat.min_def, ite_eq_left h]

theorem min_second {a b : Nat} (h : b ≤ a) : min a b = b := by
  rw [Nat.min_def]
  by_cases g : a ≤ b
  · rw [ite_eq_left g]; exact Nat.le_antisymm g h
  · rw [ite_eq_right g]

def Edge.allowance (e : Edge) := min e.a e.b

theorem edge_x (e : Edge) : e.gain ≤ e.b := by
  apply diff_le
  balance e.atX pad 0 cancel e.a

theorem edge_y (e : Edge) : e.gain ≤ e.a := by
  apply diff_le
  balance e.atY pad 0 cancel e.b

theorem edge_min (e : Edge) : e.gain ≤ e.allowance := by
  unfold Edge.allowance
  cases Nat.le_total e.a e.b with
  | inl h => rw [min_first h]; exact edge_y e
  | inr h => rw [min_second h]; exact edge_x e

def earned : List Edge → Nat
  | [] => 0
  | e :: es => e.gain + earned es

def allowed : List Edge → Nat
  | [] => 0
  | e :: es => e.allowance + allowed es

theorem fan_bound (es : List Edge) : earned es ≤ allowed es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e _ ih => exact plus (edge_min e) ih

-- The endpoints of a translate of the unit side are (x+1,y),(x,y+1).
-- The apex (u,v) has signed excess u+v-(x+y+1).
def visible (x y u v : Nat) := u+v-(x+y+1)

theorem inner_zero {x y u v : Nat} (h : u+v ≤ x+y+1) :
    visible x y u v = 0 := by
  apply Nat.le_antisymm _ (Nat.zero_le _)
  apply diff_le
  rw [Nat.zero_add]; exact h

theorem side_det (x y : Nat) : (x+1)*(y+1) = x*y+(x+y+1) := by collectTerms

theorem face_det (e : Edge) (ha : e.a = 1) (hb : e.b = 1) :
    e.gain = visible e.x e.y e.u e.v := by
  unfold Edge.gain visible
  rw [ha,hb,Nat.one_mul,Nat.one_mul,Nat.one_mul,Nat.one_mul,
      show e.x+1+e.y = e.x+e.y+1 by collectTerms]

theorem face_credit (e : Edge) (ha : e.a = 1) (hb : e.b = 1) :
    e.allowance = 1 := by unfold Edge.allowance; rw [ha,hb]; rfl

-- Subdivide the support face at the two endpoints of that unit side.
structure Side (e : Edge) where
  dx : e.a = 1
  dy : e.b = 1

def quiet (e : Edge) := e.u+e.v ≤ e.x+e.y+1

theorem face_zero {e : Edge} (s : Side e) (h : quiet e) : e.gain = 0 :=
  (face_det e s.dx s.dy).trans (inner_zero h)

theorem unit_saving {e : Edge} (s : Side e) (h : quiet e) :
    e.gain+1 ≤ e.allowance := by
  rw [face_zero s h, face_credit e s.dx s.dy]; exact Nat.le_refl _

theorem singleton_saving {e : Edge} (s : Side e) (h : quiet e) (es : List Edge) :
    earned (e::es)+1 ≤ allowed (e::es) := by
  change e.gain + earned es + 1 ≤ e.allowance + allowed es
  balance (plus (unit_saving s h) (fan_bound es)) pad 0 cancel 0

-- Along the rising part of the arc min(a,b)=a, then min(a,b)=b.
inductive Arc : List Edge → Nat → Nat → Prop where
  | empty : Arc [] 0 0
  | rise {es x y} (e : Edge) : e.a ≤ e.b → Arc es x y → Arc (e::es) (e.a+x) y
  | fall {es x y} (e : Edge) : e.b ≤ e.a → Arc es x y → Arc (e::es) x (e.b+y)

theorem arc_sum {es x y} (h : Arc es x y) : allowed es = x+y := by
  induction h with
  | empty => rfl
  | rise e he _ ih =>
    change min e.a e.b + _ = _
    rw [min_first he, ih]; collectTerms
  | fall e he _ ih =>
    change min e.a e.b + _ = _
    rw [min_second he, ih]; collectTerms

theorem radius_sum {es : List Edge} {x y X Y a b : Nat} (arc : Arc es x y)
    (hx : X = a+x) (hy : Y = b+y) : allowed es + (a+b) = X+Y := by
  rw [arc_sum arc,hx,hy]; collectTerms

-- Base-point hull growth, in unit triangles.
structure Pieces where
  a : Nat
  b : Nat
  c : Nat
  t : Nat

def Pieces.size (p : Pieces) := p.a+p.b+p.c+p.t
def Pieces.bound (p : Pieces) :=
  p.a*p.b+p.b*p.c+p.c*p.a+(p.a+p.b+p.c)*p.t+stair p.t

def Pieces.rot (p : Pieces) : Pieces := ⟨p.b,p.c,p.a,p.t⟩
def Pieces.segment (p : Pieces) : Pieces := {p with a := p.a+1}
def Pieces.triangle (p : Pieces) : Pieces := {p with t := p.t+1}

theorem rotate_size (p : Pieces) : p.rot.size = p.size := by
  unfold Pieces.size Pieces.rot; dsimp only; collectTerms

theorem rotate_bound (p : Pieces) : p.rot.bound = p.bound := by
  unfold Pieces.bound Pieces.rot; dsimp only; collectTerms

theorem segment_delta (p : Pieces) : p.segment.bound = p.bound+p.b+p.c+p.t := by
  unfold Pieces.bound Pieces.segment; dsimp only; collectTerms

theorem triangle_delta (p : Pieces) : p.triangle.bound = p.bound+p.size+1 := by
  unfold Pieces.bound Pieces.triangle Pieces.size; dsimp only; rw [stair_step]; collectTerms

-- Each horizontal insertion sees a chain with total vertical projection w.

def projection : List Edge → Nat
  | [] => 0
  | e::es => e.b + projection es

theorem strip_bound (es : List Edge) : earned es ≤ projection es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih => exact plus (edge_x e) ih

inductive Assembly : Pieces → Nat → Prop where
  | point : Assembly ⟨0,0,0,0⟩ 0
  | turn {p A} : Assembly p A → Assembly p.rot A
  | line {p A} (es : List Edge) (miss : Nat) :
      Assembly p A → projection es + miss = p.b+p.c+p.t →
      Assembly p.segment (A+earned es)
  | fork {p A x y} (es fs : List Edge) (miss : Nat) (shift : Nat) :
      Assembly p A → Arc fs x y → shift ≤ 1 →
      projection es+x+y+miss = p.size+shift →
      Assembly p.triangle (A+earned es+earned fs)

theorem assembly_bound {p A} (h : Assembly p A) : A ≤ p.bound := by
  induction h with
  | point => exact Nat.le_refl _
  | turn _ ih => rw [rotate_bound]; exact ih
  | line es miss _ he ih =>
    rw [segment_delta]
    have g := Nat.le_trans (strip_bound es) (Nat.le_add_right _ miss)
    rw [he] at g
    balance (plus ih g) pad 0 cancel 0
  | fork es fs miss shift _ arc hs he ih =>
    rw [triangle_delta]
    have f := fan_bound fs
    rw [arc_sum arc] at f
    have g := Nat.le_trans (plus (strip_bound es) f)
      (Nat.le_add_right _ miss)
    rw [← Nat.add_assoc, he] at g
    exact Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ _ _))
      (Nat.le_trans (plus ih (Nat.le_trans g (Nat.add_le_add_left hs _)))
        (Nat.le_of_eq (Nat.add_assoc _ _ _).symm))

end Polyiamond
