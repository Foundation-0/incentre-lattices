import PerfectPolycubeCycleObstruction.Maximum

namespace Poly

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def center : P := ⟨1,1,1⟩
def arms : Cells := [⟨0,1,0⟩,⟨2,0,1⟩,⟨1,2,2⟩,⟨0,1,1⟩,⟨1,0,1⟩,⟨1,1,2⟩]
def kurz55 := arms ++ [center]
def origin : P := ⟨0,0,0⟩
def chain : Cells := [⟨0,0,1⟩,⟨0,1,1⟩,⟨0,2,1⟩,⟨0,2,2⟩,⟨1,2,2⟩,⟨2,2,2⟩,⟨2,2,3⟩]
def kurz56 := origin::chain

theorem firstVolume : volume center arms = 7 := rfl
theorem secondVolume : volume origin chain = 12 := rfl
theorem firstSolid : solid center arms = 85 := rfl
theorem secondSolid : solid origin chain = 108 := rfl

def sources (g : Graph) (x : Nat) (xs : List Nat) := xs.all fun y => !(g y x)

theorem sourceCheck {g x xs} (h : sources g x xs = true) : Source g xs x := by
  induction xs with
  | nil => exact fun _ k => False.elim k
  | cons a as ih =>
    change (!(g a x) && sources g x as) = true at h
    cases e : g a x with
    | true => rw [e] at h; contradiction
    | false =>
      rw [e] at h
      intro y k
      cases k with
      | inl u => cases u; exact e
      | inr u => exact ih h y u

theorem orderPair {g : Graph} {x y : Nat} (a : sources g x [x,y] = true)
    (b : sources g y [y] = true) : Order g [x,y] [x,y] :=
  .step (.head _) (sourceCheck a) (.step (.head _) (sourceCheck b) .empty)

theorem firstTree : tree kurz55 = true ∧ tight kurz55 := ⟨rfl,rfl⟩
theorem secondTree : tree kurz56 = true ∧ tight kurz56 := ⟨rfl,rfl⟩

def matrix (s : Cells) := [0,1,2].map fun i => [0,1,2].map (dep s i)

theorem firstArrows : matrix kurz55 =
    [[false,true,false],[false,false,true],[true,false,false]] := rfl

theorem secondArrows : matrix kurz56 =
    [[false,false,false],[false,false,false],[true,true,false]] := rfl

theorem firstCycle : ¬ Acyclic (dep kurz55) [0,1,2] :=
  cycleThree (a := 0) (b := 1) (c := 2) (Or.inl rfl) (Or.inr (Or.inl rfl))
    (Or.inr (Or.inr (Or.inl rfl))) rfl rfl rfl

theorem secondOrder : Order (dep kurz56) [0,1,2] [2,0,1] :=
  .step (.tail 0 (.tail 1 (.head []))) (sourceCheck rfl) (orderPair rfl rfl)

theorem secondAcyclic : Acyclic (dep kurz56) [0,1,2] := orderedAcyclic secondOrder

def shadows (o : P) (s : Cells) :=
  [shadow 0 1 o s,shadow 1 2 o s,shadow 2 0 o s]

theorem firstShadows : shadows center arms = [4,4,4] := rfl
theorem secondShadows : shadows origin chain = [4,6,6] := rfl

def widths (s : Cells) := [width s 0,width s 1,width s 2]
theorem firstWidths : widths kurz55 = [2,2,2] := rfl
theorem secondWidths : widths kurz56 = [2,2,3] := rfl

theorem firstDeficit : solid center arms + 1 = bound3 2 2 2 := by rw [firstSolid]; rfl
theorem firstStrict : solid center arms < bound3 2 2 2 := Nat.le_of_eq firstDeficit
theorem secondSharp : solid origin chain = bound3 2 2 3 := secondSolid

theorem secondMaximum {x y z : Nat} (s : x+y+z = 7) :
    bound3 x y z ≤ solid origin chain := by
  rw [secondSharp]
  exact maximumThree (q := 2) s ⟨.inl rfl,.inl rfl,.inr rfl,True.intro⟩

-- Support, three incidences, and a unit determinant prove each facet
-- certificate has rank three relative to the central cone point.
def vertex : Cells → Nat → P
  | [], _ => center
  | p::_, 0 => p
  | _::ps, n+1 => vertex ps n

def facet (n : P) (h : Int) (a b c : Nat) :=
  let p := vertex arms a
  let q := vertex arms b
  let r := vertex arms c
  support kurz55 n h && decide (dot n p = h) && decide (dot n q = h) &&
    decide (dot n r = h) && (det center p q r).natAbs == 1

theorem facetXY : facet ⟨-1,-1,0⟩ (-1) 0 3 4 = true := rfl
theorem facetXYZ : facet ⟨-1,-1,1⟩ 0 3 4 5 = true := rfl
theorem facetXZ : facet ⟨-1,0,1⟩ 1 2 3 5 = true := rfl
theorem facetY : facet ⟨-1,1,0⟩ 1 0 2 3 = true := rfl
theorem facetX : facet ⟨0,-1,-1⟩ (-1) 0 1 4 = true := rfl
theorem facetYZ : facet ⟨0,-1,1⟩ 1 1 4 5 = true := rfl
theorem facetZ : facet ⟨1,0,1⟩ 3 1 2 5 = true := rfl

def zig : Cells := [⟨1,0,0⟩,⟨1,1,0⟩,⟨2,1,0⟩,⟨2,2,0⟩]
def alternating := origin::zig

theorem alternatingTree : tree alternating = true ∧ tight alternating := ⟨rfl,rfl⟩
theorem alternatingCycle : ¬ Acyclic (dep alternating) [0,1] :=
  cycleTwo (a := 0) (b := 1) (Or.inl rfl) (Or.inr (Or.inl rfl)) rfl rfl
theorem diagonalSupport : support alternating ⟨-1,1,0⟩ 0 = true := rfl
theorem cuttingSupport : support alternating ⟨1,-1,0⟩ 1 = true := rfl
theorem excludedVertex : dot ⟨1,-1,0⟩ ⟨2,0,0⟩ > 1 := by decide
theorem removedSimplex : area ⟨2,0,0⟩ [⟨1,0,0⟩,⟨2,1,0⟩] = 1 := rfl
theorem alternatingArea : area origin zig = 3 := rfl
theorem simplexPartition : area origin zig + area ⟨2,0,0⟩ [⟨1,0,0⟩,⟨2,1,0⟩] =
    area origin [⟨2,0,0⟩,⟨2,2,0⟩] := rfl
theorem alternatingStrict : area origin zig < width alternating 0 * width alternating 1 :=
  Nat.le_refl 4
theorem alternatingSolid : extrude2 2 2 (area origin zig) + 1 = bound2 2 2 := rfl

-- Keep both widths and the number of edges fixed.
def pathX : Cells := [⟨1,0,0⟩,⟨1,1,0⟩,⟨1,2,0⟩,⟨2,2,0⟩]
def pathY : Cells := [⟨0,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩,⟨2,2,0⟩]

def planarNull (s : Cells) :=
  tree (origin::s) = true ∧ tight (origin::s) ∧ widths (origin::s) = [2,2,0] ∧
  Acyclic (dep (origin::s)) [0,1] ∧ area origin s = 2*2 ∧
  extrude2 2 2 (area origin s) = bound2 2 2

theorem deleteYX : planarNull pathX ∧ dep (origin::pathX) 0 1 = true :=
  ⟨⟨rfl,rfl,rfl,orderedAcyclic (orderPair rfl rfl),rfl,rfl⟩,rfl⟩

theorem deleteXY : planarNull pathY ∧ dep (origin::pathY) 1 0 = true :=
  ⟨⟨rfl,rfl,rfl,orderedAcyclic (.step (.tail 0 (.head [])) (sourceCheck rfl)
    (.step (.head _) (sourceCheck rfl) .empty)),rfl,rfl⟩,rfl⟩

def cutZX := arms.set 0 ⟨1,1,0⟩
def cutXY := arms.set 1 ⟨2,1,1⟩
def cutYZ := arms.set 2 ⟨1,2,1⟩

def sharpStar (s : Cells) :=
  let t := s ++ [center]
  tree t = true ∧ tight t ∧ widths t = [2,2,2] ∧ Acyclic (dep t) [0,1,2] ∧
    volume center s = 2*2*2 ∧ solid center s = bound3 2 2 2

theorem removeZX : sharpStar cutZX :=
  ⟨rfl,rfl,rfl,orderedAcyclic (.step (.head _) (sourceCheck rfl) (orderPair rfl rfl)),rfl,rfl⟩

theorem removeXY : sharpStar cutXY :=
  ⟨rfl,rfl,rfl,orderedAcyclic (.step (.tail 0 (.head _)) (sourceCheck rfl)
    (.step (.tail 0 (.head [])) (sourceCheck rfl) (.step (.head _) (sourceCheck rfl) .empty))),
    rfl,rfl⟩

theorem removeYZ : sharpStar cutYZ :=
  ⟨rfl,rfl,rfl,orderedAcyclic (.step (.tail 0 (.tail 1 (.head []))) (sourceCheck rfl)
    (orderPair rfl rfl)),rfl,rfl⟩

theorem remainingZX : matrix (cutZX ++ [center]) =
    [[false,true,false],[false,false,true],[false,false,false]] := rfl
theorem remainingXY : matrix (cutXY ++ [center]) =
    [[false,false,false],[false,false,true],[true,false,false]] := rfl
theorem remainingYZ : matrix (cutYZ ++ [center]) =
    [[false,true,false],[false,false,false],[true,false,false]] := rfl

end Poly
