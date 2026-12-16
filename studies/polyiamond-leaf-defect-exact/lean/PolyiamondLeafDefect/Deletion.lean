import PolyiamondLeafDefect.Support
import PolyiamondLeafDefect.Potential
import PolyiamondLeafDefect.Apex

namespace Polyiamond

-- Two different classes leave the third class k. Their insertion
-- prices are u+1-i and d+1-j, hence sum to k+3.
theorem price_sum {u d i j k x y : Nat} (tree : i+j+k+1 = u+d)
    (a : i+x = u+1) (b : j+y = d+1) : x+y = k+3 := by
  apply Nat.le_antisymm
  · balance (plus (plus (forward a) (forward b)) (backward tree)) pad 0 cancel (i+j+u+d)
  · balance (plus (plus (backward a) (backward b)) (forward tree)) pad 0 cancel (i+j+u+d)

structure Fork (x y : Nat) where
  u : Nat
  d : Nat
  i : Nat
  j : Nat
  k : Nat
  tree : i+j+k+1 = u+d
  left : i+x = u+1
  right : j+y = d+1
  a : List Edge
  b : List Edge
  lines : Cross (allowed a) (allowed b)
  trace : Width k lines.w

theorem fork_gain {x y} (f : Fork x y) : earned f.a+earned f.b+1 ≤ x+y := by
  rw [price_sum f.tree f.left f.right]
  exact Nat.succ_le_succ (Nat.le_trans (plus (fan_bound _) (fan_bound _))
    (Nat.le_trans (cross_width f.lines) (Nat.succ_le_succ (width_bound f.trace))))

-- Record just the reductions needed. In the mixed case prune either
-- the lower repeated apex or the opposite leaf of a distinct class.
inductive Reduction : Nat → Nat → Nat → Prop where
  | stop {u v A P} (f : Frame u) (g : Frame v) :
      Cover f A → Cover g A → f.psi = P → g.psi = P →
      Separate u v → Separate v u → Reduction (u.total+v.total) A P
  | prune {l m n A B C P Q R x y} (f : Fork x y) :
      A = B+earned f.a → A = C+earned f.b → P = Q+x → P = R+y →
      l ≤ m+1 → l ≤ n+1 → Reduction m B Q → Reduction n C R → Reduction l A P

theorem strict_price {x y} (f : Fork x y) : earned f.a < x ∨ earned f.b < y := by
  cases Nat.lt_or_ge (earned f.a) x with
  | inl h => exact .inl h
  | inr h =>
    cases Nat.lt_or_ge (earned f.b) y with
    | inl g => exact .inr g
    | inr g => exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans (fork_gain f) (plus h g)))

theorem lift_leaf {l m B Q a x : Nat} (ih : B+m ≤ Q+6) (h : l ≤ m+1)
    (g : a+1 ≤ x) : B+a+l ≤ Q+x+6 := by
  balance (plus (plus ih h) g) pad 0 cancel (m+1)

theorem leaf_induction {l A P} (r : Reduction l A P) : A+l ≤ P+6 := by
  induction r with
  | @stop u v A P f g a b e t h j =>
    obtain ⟨D,d⟩ := splitSlack (Nat.le_trans (middle a)
      (Nat.le_trans (potential_bound f) (forward e)))
    rw [d,Nat.add_assoc]
    exact Nat.add_le_add_left (counts_bound (equation_one a (e.trans d))
      (equation_one b (t.trans d)) h j) _
  | prune f a b e t h j _ _ ih ig =>
    cases strict_price f with
    | inl s => rw [a,e]; exact lift_leaf ih h s
    | inr s => rw [b,t]; exact lift_leaf ig j s

theorem recover_gap {a b : Nat} (g : a ≤ b) : b-a+a = b := by
  obtain ⟨k,e⟩ := splitSlack g
  rw [e,Nat.add_comm a k]
  have t : k+a-a = k := by
    clear e g
    induction a with
    | zero => rfl
    | succ n ih => exact (Nat.succ_sub_succ (k+n) n).trans ih
  rw [t]

theorem leaf_inequality {l A P} (r : Reduction l A P) : l-6 ≤ P-A := by
  apply diff_le
  have h := leaf_induction r
  cases Nat.le_total A P with
  | inl g =>
    have e := recover_gap g
    balance (plus h (backward e)) pad 0 cancel (A+P)
  | inr g =>
    have t : l ≤ 6 := by balance (Nat.le_trans h (Nat.add_le_add_right g 6)) pad 0 cancel A
    exact Nat.le_trans t (Nat.le_add_left _ _)

theorem triple_size {m} (f : Frame m) (h : 3 ≤ m.a) :
    8 ≤ f.p.opposite + f.p.own m := by
  have a : 3 ≤ f.p.a+f.p.t+1 := Nat.le_trans h
    (Nat.le_trans (Nat.le_add_right _ _) (forward f.x.positions))
  have b : 3 ≤ m.total := Nat.le_trans h (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  unfold Pieces.opposite Pieces.own
  have c := Nat.le_of_succ_le_succ a
  balance (plus (plus c c) (plus b (Nat.zero_le (2*f.p.b+2*f.p.c+f.p.t)))) pad 1 cancel 0

theorem minimal_obstruction {m A B mu D} {f : Frame m} (p : Pruning f A B mu)
    (gap : f.psi = A+D) (bad : D < B+mu-A) : 8 ≤ f.p.opposite + f.p.own m := by
  cases Nat.lt_or_ge 2 m.a with
  | inl h => exact triple_size f h
  | inr h => exact False.elim (Nat.not_le_of_lt bad (apex_slack p gap h))

theorem lemma_three {m A} {f : Frame m} (c : Cover f A)
    (one : m.a = 1) {e : Edge} (side : Side e) (es : List Edge)
    (level : peak (e.x+e.y+1) (e.u+e.v) = e.x+e.y+1)
    (rad : allowed (e::es) = f.x.radius) (gain : c.a = earned (e::es)) :
    A+1 ≤ f.W := by
  have q : quiet e := Nat.le_trans (peak_new _ _) (forward level)
  have a : c.a+1 ≤ cornerCost m.a f.x.radius := by
    rw [gain,← rad,one]
    exact singleton_saving side q es
  rw [c.sum]
  unfold Frame.W
  balance (plus (plus a (corner_bound c.second)) (corner_bound c.third)) pad f.base cancel 0

end Polyiamond
