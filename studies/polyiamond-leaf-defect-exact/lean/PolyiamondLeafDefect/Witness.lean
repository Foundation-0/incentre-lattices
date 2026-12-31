import PolyiamondLeafDefect.Deletion

namespace Polyiamond

-- Translate both coordinates by one to keep the examples in Nat.
abbrev Point := Nat × Nat
abbrev Cell := Nat × Nat × Bool

def vertices (p : Cell) : List Point :=
  let (x,y,d) := p
  [(x+1,y),(x,y+1),if d then (x+1,y+1) else (x,y)]

def link (p q : Cell) : Nat :=
  let (u,d) := if p.2.2 then (q,p) else (p,q)
  if u.2.2 == d.2.2 then 0
  else if u.1 == d.1 && u.2.1 == d.2.1+1 then 1
  else if u.1 == d.1+1 && u.2.1 == d.2.1 then 2
  else if u.1 == d.1 && u.2.1 == d.2.1 then 3
  else 0

def incident (cs : List Cell) (p : Cell) :=
  (cs.map (link p)).filter (· != 0)

-- Each successive tip has just one contact in the remaining tree.
def treeCheck : List Cell → Bool
  | [] => false
  | [_] => true
  | p::q::cs => !(q::cs).contains p && (incident (q::cs) p).length == 1 &&
      treeCheck (q::cs)

def leaves (cs : List Cell) := cs.filter fun p => (incident cs p).length == 1
def ups (cs : List Cell) := cs.filter fun p => !p.2.2
def classes (cs : List Cell) : Triple :=
  let es := (ups cs).flatMap (incident cs)
  ⟨es.count 1,es.count 2,es.count 3⟩

def psi (cs : List Cell) :=
  let u := (ups cs).length
  let d := cs.length-u
  (3*cs.length+2*Q (classes cs)-u*u-d*d)/2

def boundary (h : List Point) := h.zip (h.drop 1 ++ h.take 1)
def det (p q : Point) := p.1*q.2
abbrev leftOf (p q r : Point) :=
  det q p + det r q + det p r ≤ det p q + det q r + det r p

def hullCheck (cs : List Cell) (h : List Point) : Bool :=
  let vs := cs.flatMap vertices
  3 ≤ h.length && h.all (fun p => vs.contains p && h.count p == 1) &&
    (boundary h).all fun (p,q) => vs.all fun r => decide (leftOf p q r)

def area (h : List Point) :=
  let es := boundary h
  (es.map fun (p,q) => det p q).sum - (es.map fun (p,q) => det q p).sum

def defect (cs : List Cell) (h : List Point) := psi cs - area h

-- Extrema of x, y and x+y. The support hexagon need not be the hull.
structure Box where
  x : Nat
  X : Nat
  y : Nat
  Y : Nat
  s : Nat
  S : Nat

def box : List Point → Box
  | [] => ⟨0,0,0,0,0,0⟩
  | (x,y)::ps => ps.foldl (fun b (u,v) =>
      ⟨min b.x u,max b.X u,min b.y v,max b.Y v,min b.s (u+v),max b.S (u+v)⟩)
      ⟨x,x,y,y,x+y,x+y⟩

def clipped (w h t : Nat) := t*t+(t-w-h)*(t-w-h)-(t-w)*(t-w)-(t-h)*(t-h)
def hexArea (b : Box) :=
  let w := b.X-b.x
  let h := b.Y-b.y
  clipped w h (b.S-b.x-b.y) - clipped w h (b.s-b.x-b.y)

def upRadius (b : Box) (i : Nat) :=
  if i == 1 then b.S-b.x-b.Y else if i == 2 then b.S-b.y-b.X else b.s-b.x-b.y

def U (x y : Nat) : Cell := (x,y,false)
def Dn (x y : Nat) : Cell := (x,y,true)

def cut := [Dn 0 1,Dn 1 0,Dn 2 0,Dn 3 0,Dn 3 1,Dn 1 2,
  U 1 2,U 3 1,Dn 2 1,U 2 1,U 1 1,Dn 1 1]
def star := Dn 0 2 :: cut
def rim : List Point := [(0,2),(2,0),(4,0),(4,2),(2,3),(0,3)]
def trimmed : List Point := [(0,2),(2,0),(4,0),(4,2),(2,3),(1,3)]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem equality_tree : treeCheck star = true ∧ star.length = 13 ∧
    ((ups star).map fun p => (incident star p).length) = [3,3,3,3] ∧
    classes star = ⟨4,4,4⟩ ∧ (leaves star).length = 7 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem equality_thirteen : hullCheck star rim = true ∧ area rim = 18 ∧ psi star = 19 ∧
    defect star rim = 1 ∧ defect star rim = (leaves star).length-6 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem cut_strict : treeCheck cut = true ∧ hullCheck cut trimmed = true ∧
    area trimmed = 17 ∧ (leaves cut).length-6 < defect cut trimmed :=
  ⟨rfl,rfl,rfl,by decide⟩

def spine := [U 2 1,U 2 3,Dn 1 1,Dn 1 3,U 1 2,U 1 3,Dn 1 2]
def kurz := U 2 2 :: spine
def moved := U 1 1 :: spine
def rail : List Point := [(1,2),(2,1),(3,1),(3,3),(2,4),(1,4)]
def movedHull : List Point := [(1,1),(3,1),(3,3),(2,4),(1,4)]

theorem kurz_tree : treeCheck kurz = true ∧ kurz.length = 8 ∧
    leaves kurz = [U 2 2,U 2 1,U 2 3] ∧ (leaves kurz).map (incident kurz) = [[2],[2],[2]] :=
  ⟨rfl,rfl,rfl,rfl⟩

def slack (cs : List Cell) (h : List Point) (i : Nat) (rest : List Point) :=
  area rest + upRadius (box (cs.flatMap vertices)) i - area h

theorem kurz_obstruction : hullCheck kurz rail = true ∧ hullCheck spine rail = true ∧
    area rail = 10 ∧ hexArea (box (kurz.flatMap vertices)) = 10 ∧ psi kurz = 11 ∧
    defect kurz rail = 1 ∧ slack spine rail 2 rail = 2 ∧
    defect kurz rail < slack spine rail 2 rail :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide⟩

def restored (p : Cell) (h : List Point) :=
  let cs := moved.erase p
  hullCheck cs h && slack cs movedHull (incident moved p).head! h == 0

theorem move_restores : treeCheck moved = true ∧ hullCheck moved movedHull = true ∧
    area movedHull = 11 ∧ defect moved movedHull = 0 ∧
    leaves moved = [U 1 1,U 2 1,U 2 3] ∧ restored (U 1 1) rail = true ∧
    restored (U 2 1) [(1,1),(2,1),(3,3),(2,4),(1,4)] = true ∧
    restored (U 2 3) [(1,1),(3,1),(2,4),(1,4)] = true :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Polyiamond
