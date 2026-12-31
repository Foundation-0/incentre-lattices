import PerfectPolycubeCycleObstruction.Examples
import PerfectPolycubeCycleObstruction.Support

namespace Poly

-- Propagate a loss in any one projection through the extrusion formula.
theorem planarLoss {x y a : Nat} (loss : a < x*y) :
    extrude2 x y a < bound2 x y :=
  Nat.add_lt_add_left loss _

theorem cornerLoss {x y z a b c v : Nat}
    (ab : a ≤ x*y) (bc : b ≤ y*z) (ca : c ≤ z*x) (loss : v < x*y*z) :
    extrude3 x y z a b c v < bound3 x y z :=
  Nat.add_lt_add_of_le_of_lt (Nat.add_le_add_left
    (Nat.mul_le_mul_left 3 (Nat.add_le_add (Nat.add_le_add ab bc) ca)) _) loss

theorem shadowLoss {x y z a b c v : Nat}
    (loss : a+b+c < x*y+y*z+z*x) (vol : v ≤ x*y*z) :
    extrude3 x y z a b c v + 3 ≤ bound3 x y z := by
  unfold bound3 extrude3
  rw [Nat.add_right_comm _ v 3, Nat.add_assoc _ (3*(a+b+c)) 3, ← Nat.mul_succ]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 loss) _) vol

-- The other example on p. 55. The x,z projection carries a two-cycle.
def elbow : P := ⟨0,1,0⟩
def bends : Cells := [⟨1,1,0⟩,⟨1,1,1⟩,⟨2,1,1⟩,⟨2,0,1⟩,⟨2,0,2⟩]
def six := elbow::bends

theorem sixTree : tree six = true ∧ tight six ∧ widths six = [2,1,2] :=
  ⟨rfl,rfl,rfl⟩

theorem sixCycle : ¬ Acyclic (dep six) [0,1,2] :=
  cycleTwo (a := 0) (b := 2) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) rfl rfl

theorem sixMeasures : volume elbow bends = 2*1*2 ∧ shadows elbow bends = [2,2,3] :=
  ⟨rfl,rfl⟩

theorem sixDeficit : solid elbow bends + 3 = bound3 2 1 2 := rfl

theorem twoColorObstruction : ¬ Acyclic (dep six) [0,1,2] ∧
    volume elbow bends = 2*1*2 ∧ solid elbow bends + 3 ≤ bound3 2 1 2 :=
  ⟨sixCycle, sixMeasures.1, shadowLoss (a := 2) (b := 2) (c := 3)
    (v := 4) (Nat.le_refl 8) (Nat.le_refl 4)⟩

theorem threeColorObstruction : ¬ Acyclic (dep kurz55) [0,1,2] ∧
    shadows center arms = [4,4,4] ∧ solid center arms < bound3 2 2 2 :=
  ⟨firstCycle, firstShadows, cornerLoss (a := 4) (b := 4) (c := 4) (v := 7)
    (Nat.le_refl 4) (Nat.le_refl 4) (Nat.le_refl 4) (Nat.le_refl 8)⟩

-- A layer through p spans the box in the two transverse directions.
def spans (s : Cells) (i : Nat) (p : P) :=
  let layer := s.filter fun q => decide (coord q i = coord p i)
  [0,1,2].all fun j => i == j || width layer j == width s j

def fullLayer (s : Cells) := [0,1,2].any fun i => s.any (spans s i)

theorem noFullLayer : fullLayer kurz56 = false := rfl

theorem layerCounterexample : Acyclic (dep kurz56) [0,1,2] ∧
    fullLayer kurz56 = false ∧ solid origin chain = cube3 kurz56 [2,0,1] :=
  ⟨secondAcyclic, noFullLayer, secondSharp.trans (spatialFormula secondOrder).symm⟩

theorem planarRepair {s} (h : planarNull s) :
    extrude2 2 2 (area origin zig) + 1 = extrude2 2 2 (area origin s) :=
  alternatingSolid.trans h.2.2.2.2.2.symm

theorem spatialRepair {s} (h : sharpStar s) :
    solid center arms + 1 = solid center s :=
  firstDeficit.trans h.2.2.2.2.2.symm

end Poly
