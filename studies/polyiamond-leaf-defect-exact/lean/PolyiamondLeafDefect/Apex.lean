import PolyiamondLeafDefect.Chain

namespace Polyiamond

-- Selected class is first in the rotated chart. The third index is μ'
-- (the budget left at the selected support after deletion).
inductive Survivor : Nat → Nat → Nat → Nat → Prop where
  | last (r) : Survivor 1 r 0 r
  | raised {r} (es : List Edge) : allowed es = r+1 →
      Survivor 2 (r+1) (earned es) r
  | level {e} (s : Side e) (es : List Edge) : quiet e →
      Survivor 2 (allowed (e::es)) (earned (e::es)) (allowed (e::es))
  | many {n r g z mu} : Corner (n+2) r g → z+mu = r → Survivor (n+3) r g mu

theorem last_budget (r : Nat) : 0+r ≤ cornerCost 1 r := by
  rw [Nat.zero_add]; exact Nat.le_refl _

theorem raised_budget {es : List Edge} {r : Nat} (h : allowed es = r+1) :
    earned es+r ≤ cornerCost 2 (r+1) := by
  have g := fan_bound es
  rw [h] at g
  exact Nat.add_le_add_right g _

theorem level_budget {e : Edge} (s : Side e) (es : List Edge) (h : quiet e) :
    earned (e::es)+allowed (e::es) ≤ cornerCost 2 (allowed (e::es)) := by
  have g := singleton_saving s h es
  have v := Nat.sub_le_sub_right g 1
  change earned (e::es) ≤ allowed (e::es)-1 at v
  change _ ≤ allowed (e::es)+(allowed (e::es)-1)
  balance v pad (allowed (e::es)) cancel 0

theorem survivor_budget {m r g mu} (h : Survivor m r g mu) (small : m ≤ 2) :
    g+mu ≤ cornerCost m r := by
  cases h with
  | last => exact last_budget _
  | raised es e => exact raised_budget e
  | level s es e => exact level_budget s es e
  | many => exact False.elim (Nat.not_succ_le_self 2 (Nat.le_trans
      (Nat.add_le_add_right (Nat.zero_le _) 3) small))

structure Pruning {m} (f : Frame m) (A B mu : Nat) where
  a : Nat
  b : Nat
  c : Nat
  same : Survivor m.a f.x.radius a mu
  second : Corner m.b f.y.radius b
  third : Corner m.c f.z.radius c
  old : B = f.base+a+b+c
  arc : List Edge
  radius : allowed arc = mu
  newArea : A = B + earned arc

theorem apex_lower {m A B mu} {f : Frame m} (p : Pruning f A B mu) :
    A ≤ B+mu := by
  rw [p.newArea]
  exact Nat.add_le_add_left (Nat.le_trans (fan_bound p.arc) (forward p.radius)) _

theorem apex_middle {m A B mu} {f : Frame m} (p : Pruning f A B mu) (small : m.a ≤ 2) :
    B+mu ≤ f.W := by
  rw [p.old]
  unfold Frame.W
  balance (plus (survivor_budget p.same small)
    (plus (corner_bound p.second) (corner_bound p.third))) pad f.base cancel 0

theorem apex_bound {m A B mu D} {f : Frame m} (p : Pruning f A B mu)
    (gap : f.psi = A+D) (small : m.a ≤ 2) :
    A ≤ B+mu ∧ B+mu ≤ A+D := by
  rw [← gap]
  exact ⟨apex_lower p, Nat.le_trans (apex_middle p small) (potential_bound f)⟩

theorem apex_slack {m A B mu D} {f : Frame m} (p : Pruning f A B mu)
    (gap : f.psi = A+D) (small : m.a ≤ 2) : B+mu-A ≤ D := by
  apply diff_le
  rw [Nat.add_comm D A]
  exact (apex_bound p gap small).2

theorem zero_multiplicity {m A} {f : Frame m} (h : Cover f A) (gap : f.psi = A) :
    m.a ≤ 2 :=
  penalty_zero (Nat.le_trans (first_loss m) (equation_one (D:=0) h gap))

theorem apex_sharp {m A B mu} {f : Frame m} (p : Pruning f A B mu)
    (h : Cover f A) (gap : f.psi = A) : B+mu = A := by
  have e := apex_bound (D:=0) p gap (zero_multiplicity h gap)
  exact Nat.le_antisymm e.2 e.1

end Polyiamond
