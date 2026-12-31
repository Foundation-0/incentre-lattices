import PerfectPolycubeCycleObstruction.Graph

namespace Poly

local instance : BEq Int := ⟨fun x y => decide (x = y)⟩

structure P where
  x : Int
  y : Int
  z : Int
deriving BEq

abbrev Cells := List P

def coord (p : P) (i : Nat) := if i == 0 then p.x else if i == 1 then p.y else p.z

def shift (p : P) (i : Nat) : P :=
  if i == 0 then ⟨p.x+1,p.y,p.z⟩ else if i == 1 then ⟨p.x,p.y+1,p.z⟩ else ⟨p.x,p.y,p.z+1⟩

def edges (s : Cells) (i : Nat) := s.filter fun p => s.any fun q => shift p i == q

def dep (s : Cells) : Graph := fun i j =>
  i != j && (edges s i).any fun a => (edges s i).any fun b => coord a j != coord b j

def width (s : Cells) (i : Nat) : Nat :=
  s.foldl (fun m p => s.foldl (fun k q => max k (coord p i - coord q i).toNat) m) 0

def tight (s : Cells) := width s 0 + width s 1 + width s 2 = s.length - 1

def adjacent (p q : P) : Bool :=
  [0,1,2].any fun i => shift p i == q || shift q i == p

-- A leaf deletion certificate. Each vertex has exactly one later neighbour.
def tree : Cells → Bool
  | [] => false
  | [_] => true
  | p::q::ps =>
    !(q::ps).any (fun t => p == t) &&
    ((q::ps).filter (adjacent p)).length == 1 && tree (q::ps)

def sub (p q : P) : P := ⟨p.x-q.x,p.y-q.y,p.z-q.z⟩
def dot (p q : P) := p.x*q.x + p.y*q.y + p.z*q.z
def cross (p q : P) : P :=
  ⟨p.y*q.z-p.z*q.y,p.z*q.x-p.x*q.z,p.x*q.y-p.y*q.x⟩

def det (o a b c : P) := dot (sub a o) (cross (sub b o) (sub c o))

def support (s : Cells) (n : P) (h : Int) := s.all fun p => decide (dot n p ≤ h)

-- Sum once per unordered pair/triple, retaining the prefix before the first index.
def pairSum (f : P → P → Nat) : Cells → Nat
  | [] => 0
  | p::ps => (ps.map (f p)).sum + pairSum f ps

def tripleSum (f : Cells → P → P → P → Nat) (before : Cells) : Cells → Nat
  | [] => 0
  | p::ps => pairSum (f before p) ps + tripleSum f (p::before) ps

def turn (a b c : P) := (cross (sub b a) (sub c a)).z

def segmentScore (s : Cells) (o a b : P) : Nat :=
  let v := turn o a b
  if v == 0 then 0 else
  if s.all (fun p =>
      let t := turn a b p
      if t == 0 then decide (dot (sub p a) (sub p b) ≤ 0)
      else decide (0 < v*t)) then v.natAbs else 0

def area (o : P) (s : Cells) := pairSum (segmentScore s o) s

-- Pull from the first vertex of a supporting polygon. The opposite segment
-- must be exposed within the polygon and contain every collinear point.
def triangleScore (s : Cells) (o : P) (before : Cells) (a b c : P) : Nat :=
  let v := det o a b c
  if v == 0 then 0 else
  let n := cross (sub b a) (sub c a)
  if before.any (fun p => dot n (sub p a) == 0) then 0 else
  if s.all (fun p =>
      let t := dot n (sub p a)
      if t != 0 then decide (v*t < 0) else
      let u := dot n (cross (sub c b) (sub p b))
      if u == 0 then decide (dot (sub p b) (sub p c) ≤ 0)
      else decide (0 < u)) then v.natAbs else 0

def volume (o : P) (s : Cells) := tripleSum (triangleScore s o) [] s

def project (i j : Nat) (p : P) : P := ⟨coord p i,coord p j,0⟩

def shadow (i j : Nat) (o : P) (s : Cells) :=
  let a := project i j o
  area a (((s.map (project i j)).filter fun p => p != a).eraseDups)

def extrude2 (x y a : Nat) := 2 + 2*(x+y) + a
def extrude3 (x y z a b c v : Nat) := 6 + 6*(x+y+z) + 3*(a+b+c) + v

def bound2 (x y : Nat) := extrude2 x y (x*y)
def bound3 (x y z : Nat) := extrude3 x y z (x*y) (y*z) (z*x) (x*y*z)

def solid (o : P) (s : Cells) :=
  extrude3 (width (o::s) 0) (width (o::s) 1) (width (o::s) 2)
    (shadow 0 1 o s) (shadow 1 2 o s) (shadow 2 0 o s) (volume o s)

end Poly
