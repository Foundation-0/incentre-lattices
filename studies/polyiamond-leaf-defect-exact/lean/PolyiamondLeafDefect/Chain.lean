import PolyiamondLeafDefect.Fan

namespace Polyiamond

structure Triple where
  a : Nat
  b : Nat
  c : Nat

def Triple.total (v : Triple) := v.a+v.b+v.c
def Triple.loss (v : Triple) := penalty v.a+penalty v.b+penalty v.c
def Triple.flip (v : Triple) : Triple := ⟨v.b,v.a,v.c⟩
def Triple.turn (v : Triple) : Triple := ⟨v.c,v.a,v.b⟩

theorem total_flip (v : Triple) : v.flip.total = v.total := by
  change v.b+v.a+v.c = v.a+v.b+v.c; collectTerms

theorem total_turn (v : Triple) : v.turn.total = v.total := by
  change v.c+v.a+v.b = v.a+v.b+v.c; collectTerms

theorem loss_flip (v : Triple) : v.flip.loss = v.loss := by
  unfold Triple.loss Triple.flip; dsimp only; collectTerms

theorem loss_turn (v : Triple) : v.turn.loss = v.loss := by
  unfold Triple.loss Triple.turn; dsimp only; collectTerms

theorem total_bound (v : Triple) : v.total ≤ v.loss+6 := by
  unfold Triple.total Triple.loss
  balance (plus (plus (penalty_linear v.a) (penalty_linear v.b)) (penalty_linear v.c))
    pad 0 cancel 0

theorem first_loss (v : Triple) : penalty v.a ≤ v.loss :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem first_bound (v : Triple) : v.a ≤ v.loss+2 :=
  Nat.le_trans (penalty_linear _) (Nat.add_le_add_right (first_loss v) _)

theorem first_double (v : Triple) : v.a+v.a ≤ v.loss+5 :=
  Nat.le_trans (penalty_double _) (Nat.add_le_add_right (first_loss v) _)

-- Completion to a rhombus. X,Y are the widths of the base-point
-- hull, w its mixed support sum and r the corner radius after adding Δ.
def boxExpansion (X Y : Nat) := 2*X+2*Y+2
def triangleExpansion (w : Nat) := 2*w+1

theorem rhombus_excess {X Y w r : Nat} (h : X+Y = w+r) :
    boxExpansion X Y = triangleExpansion w + cornerCost 2 (r+1) := by
  change 2*X+2*Y+2 = 2*w+1+(r+1+r)
  rw [← Nat.mul_add,h]; collectTerms

-- Repeated types can be completed together. The nonnegative complement
-- is triangulated at the end, before singleton insertion.
def volume : List (Nat × Nat) → Nat
  | [] => 0
  | (a,b)::xs => a*b + volume xs

inductive Corner : Nat → Nat → Nat → Prop where
  | absent (r) : Corner 0 r 0
  | single {x y} (es : List Edge) : Arc es x y → Corner 1 (x+y) (earned es)
  | repeated {X Y w r gain m} (outside : List (Nat × Nat)) :
      X+Y = w+r → gain + volume outside + triangleExpansion w = boxExpansion X Y →
      Corner (m+2) (r+1) gain

theorem corner_bound {m r g} (h : Corner m r g) : g ≤ cornerCost m r := by
  cases h with
  | absent => exact Nat.le_refl _
  | single es arc =>
    have f := fan_bound es
    rw [arc_sum arc] at f; exact f
  | @repeated X Y w r gain m rest eq area =>
    rw [rhombus_excess eq] at area
    change g ≤ cornerCost 2 (r+1)
    balance (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right g (volume rest))
      (triangleExpansion w)) (forward area)) pad 0 cancel (triangleExpansion w)

-- The support gap d is measured on the negative normal. Missing
-- positive supports enter with the opposite sign, so can be dropped.
theorem cost_shift (m r d s : Nat) (h : r ≤ s+d) :
    cornerCost m r ≤ cornerCost m s + 2*d := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ m =>
    cases m with
    | zero =>
      change r ≤ s+2*d
      exact Nat.le_trans h (Nat.add_le_add_left
        (by rw [two,distribute,Nat.one_mul]; exact Nat.le_add_right _ _) _)
    | succ m =>
      change r+(r-1) ≤ s+(s-1)+2*d
      cases s with
      | zero =>
        rw [Nat.zero_add] at h
        change r+(r-1) ≤ 0+0+2*d
        balance (plus h (Nat.le_trans (Nat.sub_le r 1) h)) pad 0 cancel 0
      | succ s =>
        have g := Nat.sub_le_sub_right h 1
        rw [show s.succ+d = s+d+1 by change s+1+d = _; collectTerms] at g
        change r-1 ≤ s+d at g
        change r ≤ s+1+d at h
        change r+(r-1) ≤ s+1+s+2*d
        balance (plus h g) pad 0 cancel 0

structure Axis (m s t : Nat) where
  radius : Nat
  deficit : Nat
  unused : Nat
  other : Nat
  positions : m+unused = s+t+1
  lines : radius+other = s+t+1+deficit

def Axis.price {m s t} (i : Axis m s t) := charge m i.unused

theorem axis_support {m s t} (i : Axis m s t) : i.radius ≤ m+i.unused+i.deficit := by
  rw [i.positions, ← i.lines]; exact Nat.le_add_right _ _

theorem axis_loss {m s t} (i : Axis m s t) :
    cornerCost m i.radius + penalty m ≤ i.price + 2*i.deficit := by
  have g := cost_shift m _ _ _ (axis_support i)
  unfold Axis.price
  balance (plus g (type_loss (m:=m) (k:=i.unused) (Nat.le_refl _))) pad 0
    cancel (cornerCost m (m+i.unused))

structure Frame (m : Triple) where
  p : Pieces
  x : Axis m.a p.a p.t
  y : Axis m.b p.b p.t
  z : Axis m.c p.c p.t
  K : Nat
  w : Nat
  system : Assembly p K
  support : w+x.deficit+y.deficit+z.deficit = p.size

def Frame.psi {m} (f : Frame m) :=
  f.p.bound + triangleExpansion f.p.size + f.x.price + f.y.price + f.z.price

def Frame.base {m} (f : Frame m) := f.K + triangleExpansion f.w

def Frame.W {m} (f : Frame m) := f.base +
  cornerCost m.a f.x.radius + cornerCost m.b f.y.radius + cornerCost m.c f.z.radius

theorem combined {m} (f : Frame m) : f.W + m.loss ≤ f.psi := by
  unfold Frame.W Frame.base Frame.psi Triple.loss triangleExpansion
  have e := congrArg (fun a => 2*a) f.support
  balance (plus (plus (assembly_bound f.system) (forward e))
    (plus (axis_loss f.x) (plus (axis_loss f.y) (axis_loss f.z)))) pad 1
    cancel (2*f.x.deficit+2*f.y.deficit+2*f.z.deficit)

structure Cover {m} (f : Frame m) (area : Nat) where
  a : Nat
  b : Nat
  c : Nat
  first : Corner m.a f.x.radius a
  second : Corner m.b f.y.radius b
  third : Corner m.c f.z.radius c
  sum : area = f.base+a+b+c

theorem middle {m A} {f : Frame m} (h : Cover f A) : A ≤ f.W := by
  rw [h.sum]
  exact plus (plus (Nat.add_le_add_left (corner_bound h.first) _) (corner_bound h.second))
    (corner_bound h.third)

theorem classical_bound {m A} {f : Frame m} (h : Cover f A) :
    A + m.loss ≤ f.psi :=
  Nat.le_trans (Nat.add_le_add_right (middle h) _) (combined f)

theorem potential_bound {m} (f : Frame m) : f.W ≤ f.psi :=
  Nat.le_trans (Nat.le_add_right _ _) (combined f)

theorem equation_one {m A D} {f : Frame m} (h : Cover f A) (gap : f.psi = A+D) :
    m.loss ≤ D := by
  have e := classical_bound h
  rw [gap] at e
  balance e pad 0 cancel A

end Polyiamond
