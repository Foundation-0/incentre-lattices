import PolyiamondLeafDefect.Counts

namespace Polyiamond

-- A common translation puts all six signed coordinates in Nat.
-- Take u = (y,x,C-x-y), d = (C-y,C-x,x+y). In the reflected
-- chart exchange u and d. The zero for a width is C in both charts.
structure Lines where
  up : Triple
  down : Triple

def peak (a b : Nat) := if a ≤ b then b else a

theorem peak_left {a b} (h : b ≤ a) : peak a b = a := by
  unfold peak
  by_cases g : a ≤ b
  · rw [ite_eq_left g]; exact Nat.le_antisymm h g
  · rw [ite_eq_right g]

theorem peak_right {a b} (h : a ≤ b) : peak a b = b := by
  unfold peak; rw [ite_eq_left h]

theorem peak_old (a b) : a ≤ peak a b := by
  cases Nat.le_total a b with
  | inl h => rw [peak_right h]; exact h
  | inr h => rw [peak_left h]; exact Nat.le_refl _

theorem peak_new (a b) : b ≤ peak a b := by
  cases Nat.le_total a b with
  | inl h => rw [peak_right h]; exact Nat.le_refl _
  | inr h => rw [peak_left h]; exact h

theorem peak_max {a b c} (ha : a ≤ c) (hb : b ≤ c) : peak a b ≤ c := by
  cases Nat.le_total a b with
  | inl h => rw [peak_right h]; exact hb
  | inr h => rw [peak_left h]; exact ha

def join3 (x y : Triple) : Triple := ⟨peak x.a y.a, peak x.b y.b, peak x.c y.c⟩
def join (x y : Lines) : Lines := ⟨join3 x.up y.up,join3 x.down y.down⟩
def Lines.reflect (l : Lines) : Lines := ⟨l.down,l.up⟩
def Lines.chart (l : Lines) (i : Dir) : Lines := ⟨focus l.up i,focus l.down i⟩

def Inside (p b : Triple) := p.a ≤ b.a ∧ p.b ≤ b.b ∧ p.c ≤ b.c
def Contains (b p : Lines) := Inside p.up b.up ∧ Inside p.down b.down

theorem reflected_join (x y : Lines) : (join x y).reflect = join x.reflect y.reflect := rfl

theorem chart_join (x y : Lines) (i : Dir) :
    (join x y).chart i = join (x.chart i) (y.chart i) := by cases i <;> rfl

theorem covered_join {x y} (h : Inside y x) : join3 x y = x := by
  unfold join3; rw [peak_left h.1,peak_left h.2.1,peak_left h.2.2]

theorem join_old (x y : Lines) : Contains (join x y) x :=
  ⟨⟨peak_old _ _,peak_old _ _,peak_old _ _⟩,⟨peak_old _ _,peak_old _ _,peak_old _ _⟩⟩

theorem join_new (x y : Lines) : Contains (join x y) y :=
  ⟨⟨peak_new _ _,peak_new _ _,peak_new _ _⟩,⟨peak_new _ _,peak_new _ _,peak_new _ _⟩⟩

-- In the selected chart the two opposite vertices of adjacent
-- triangles differ by (2,-1,-1). The endpoints of the common edge
-- give the other four maxima.
structure Hinge where
  a : Nat
  b : Nat
  c : Nat
  x : Nat
  y : Nat
  z : Nat

def Hinge.parent (p : Hinge) : Lines := ⟨⟨p.a,p.b,p.c⟩,⟨p.x+1,p.y,p.z⟩⟩
def Hinge.child (p : Hinge) : Lines := ⟨⟨p.a+1,p.b,p.c⟩,⟨p.x,p.y,p.z⟩⟩
def liftLine (b : Lines) (a : Nat) : Lines := ⟨⟨peak b.up.a a,b.up.b,b.up.c⟩,b.down⟩

theorem up_shift {b : Lines} {p : Hinge} (h : Contains b p.parent) :
    join b p.child = liftLine b (p.a+1) := by
  have low : Inside p.child.down b.down :=
    ⟨Nat.le_trans (Nat.le_succ _) h.2.1,h.2.2⟩
  unfold join; rw [covered_join low]
  change Lines.mk ⟨peak b.up.a (p.a+1),peak b.up.b p.b,peak b.up.c p.c⟩ _ = _
  rw [peak_left (show p.b ≤ b.up.b from h.1.2.1),peak_left (show p.c ≤ b.up.c from h.1.2.2)]
  rfl

theorem down_shift {b : Lines} {p : Hinge} (h : Contains b.reflect p.parent) :
    join b p.child.reflect = (liftLine b.reflect (p.a+1)).reflect :=
  congrArg Lines.reflect (up_shift h)

theorem unit_shift {a s : Nat} (h : a ≤ s) : peak s (a+1) ≤ s+1 :=
  peak_max (Nat.le_succ _) (Nat.succ_le_succ h)

theorem shift_cases {a s : Nat} (h : a ≤ s) :
    peak s (a+1) = s ∨ peak s (a+1) = s+1 := by
  cases Nat.lt_or_ge a s with
  | inl g => exact .inl (peak_left g)
  | inr g => rw [Nat.le_antisymm h g]; exact .inr (peak_right (Nat.le_succ _))

theorem erase_up {b : Lines} {p : Hinge} (h : Contains b p.parent) :
    (join b p.child).up.a ≤ b.up.a+1 := by
  rw [up_shift h]; exact unit_shift h.1.1

theorem erase_down {b : Lines} {p : Hinge} (h : Contains b.reflect p.parent) :
    (join b p.child.reflect).down.a ≤ b.down.a+1 := by
  rw [down_shift h]; exact unit_shift h.1.1

theorem repeated_shift {b : Lines} {p q : Hinge} (h : Contains b p.parent)
    (other : Contains b q.child) (lowest : p.a ≤ q.a) : join b p.child = b := by
  rw [up_shift h]
  unfold liftLine
  rw [peak_left (Nat.le_trans (Nat.succ_le_succ lowest) other.1.1)]

theorem choose_lower (p q : Hinge) :
    (∀ b, Contains b p.parent → Contains b q.child → join b p.child = b) ∨
    (∀ b, Contains b q.parent → Contains b p.child → join b q.child = b) := by
  cases Nat.le_total p.a q.a with
  | inl g => exact .inl fun _ h t => repeated_shift h t g
  | inr g => exact .inr fun _ h t => repeated_shift h t g

inductive Width : Nat → Nat → Prop where
  | root : Width 0 1
  | parallel {n w} (a : Nat) : Width n w → a ≤ w → Width (n+1) (peak w (a+1))
  | transverse {n w} (a : Nat) : Width n w → a ≤ w → Width n (peak w a)

theorem width_bound {n w} (h : Width n w) : w ≤ n+1 := by
  induction h with
  | root => exact Nat.le_refl _
  | parallel a _ g ih => exact Nat.le_trans (unit_shift g) (Nat.succ_le_succ ih)
  | transverse a _ g ih => rw [peak_left g]; exact ih

-- If the two selected classes are i and j, let k be the third.
-- Use coordinates translated so that a positive and a negative
-- support sum to width + C. The corner origins add up to C.
structure Cross (mu nu : Nat) where
  C : Nat
  I : Nat
  J : Nat
  K : Nat
  L : Nat
  beforeI : Nat
  beforeJ : Nat
  firstOrigin : Nat
  secondOrigin : Nat
  w : Nat
  parent : Nat
  lower : Nat
  higher : Nat
  origins : firstOrigin + secondOrigin = C
  first : mu+beforeI+firstOrigin = J+K
  second : nu+beforeJ+secondOrigin = I+L
  third : K+L = w+C
  old : higher+1 ≤ beforeI
  order : lower ≤ higher
  added : I = peak beforeI (lower+1)
  fixedParent : parent ≤ beforeJ
  other : J = peak beforeJ (parent+1)

theorem cross_fixed {m n} (h : Cross m n) : h.I = h.beforeI :=
  h.added.trans (peak_left (Nat.le_trans (Nat.succ_le_succ h.order) h.old))

theorem cross_step {m n} (h : Cross m n) : h.J ≤ h.beforeJ+1 := by
  rw [h.other]; exact unit_shift h.fixedParent

theorem cross_width {m n} (h : Cross m n) : m+n ≤ h.w+1 := by
  balance (plus (plus (forward h.first) (forward h.second))
    (plus (plus (forward (cross_fixed h)) (cross_step h))
      (plus (forward h.third) (backward h.origins)))) pad 0
    cancel (h.beforeI+h.beforeJ+h.firstOrigin+h.secondOrigin+h.I+h.J+h.K+h.L+h.C)

end Polyiamond
