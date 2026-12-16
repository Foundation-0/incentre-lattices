import PolyiamondLeafDefect.Chain

namespace Polyiamond

theorem add_eq {a b c d : Nat} (e : a=b) (h : c=d) : a+c=b+d := by rw [e,h]

def Q (v : Triple) := v.a*v.b+v.b*v.c+v.c*v.a

def Pieces.opposite (p : Pieces) := p.a+p.b+p.c+2*p.t+1
def Pieces.own (p : Pieces) (m : Triple) := p.a+p.b+p.c+p.t+m.total
def Pieces.classes (p : Pieces) (m : Triple) : Triple :=
  ⟨p.b+p.c+p.t+m.a, p.a+p.c+p.t+m.b, p.a+p.b+p.t+m.c⟩

def Potential (u d : Nat) (v : Triple) (P : Nat) : Prop :=
  P+P+u*u+d*d = 3*(u+d)+2*Q v

theorem potential_unique {u d v P R} (hp : Potential u d v P) (hr : Potential u d v R) :
    P = R := by
  have e := hp.trans hr.symm
  have h : P+P = R+R := Nat.le_antisymm (Polyiamond.cancel (Polyiamond.cancel (forward e))) (Polyiamond.cancel (Polyiamond.cancel (backward e)))
  cases Nat.lt_or_ge P R with
  | inl g =>
    exact False.elim (Nat.not_le_of_lt (Nat.add_lt_add g g) (backward h))
  | inr g =>
    cases Nat.lt_or_ge R P with
    | inl j => exact False.elim (Nat.not_le_of_lt (Nat.add_lt_add j j) (forward h))
    | inr j => exact Nat.le_antisymm j g

theorem potential_exchange {u d v P} (h : Potential u d v P) : Potential d u v P := by
  unfold Potential at *
  rw [show P+P+d*d+u*u = P+P+u*u+d*d by collectTerms,h,Nat.add_comm u d]

theorem potential_step {u d v P k} (h : Potential u d v P) (e : u = v.a+k)
    (tree : v.total+1 = u+d) :
    Potential u (d+1) ⟨v.a+1,v.b,v.c⟩ (P+k) := by
  unfold Potential Q at *
  unfold Triple.total at tree
  have r : v.b+v.c+1 = k+d := by
    rw [e] at tree
    apply Nat.le_antisymm
    · balance (forward tree) pad 0 cancel v.a
    · balance (backward tree) pad 0 cancel v.a
  dsimp only
  rw [show P+k+(P+k)+u*u+(d+1)*(d+1) =
      P+P+u*u+d*d+2*(k+d)+1 by collectTerms,h,← r]
  collectTerms

theorem axis_price {m s t} (i : Axis m s t) :
    i.price+i.price+m*m = 2*m*(s+t+1)+m := by
  unfold Axis.price
  rw [charge_formula,← i.positions,show stair m+m*i.unused+(stair m+m*i.unused) =
    stair m+stair m+2*(m*i.unused) by collectTerms,stair_square]
  collectTerms

theorem base_price (p : Pieces) :
    p.bound+p.bound = 2*(p.a*p.b+p.b*p.c+p.c*p.a+(p.a+p.b+p.c)*p.t)+p.t*p.t+p.t := by
  unfold Pieces.bound
  rw [show ∀ x y : Nat, x+y+(x+y) = 2*x+(y+y) from fun _ _ => by collectTerms,stair_square]
  collectTerms

theorem pair_product (a b x : Nat) :
    (b+x)*(a+x) = a*b+(a+b+x)*x := by collectTerms

theorem base_q_aux (a b c t : Nat) :
    (b+c+t)*(a+c+t)+(a+c+t)*(a+b+t)+(a+b+t)*(b+c+t) =
    (a+b+c+t)*(a+b+c+t)+2*((a+b+c+t)*t)+(a*b+b*c+c*a) := by
  let S := a+b+c+t
  have ab : (b+c+t)*(a+c+t) = a*b+S*(c+t) := by
    rw [Nat.add_assoc b c t,Nat.add_assoc a c t,pair_product]
    unfold S; rw [Nat.add_assoc (a+b)]
  have bc : (a+c+t)*(a+b+t) = b*c+S*(a+t) := by
    rw [show a+c+t=c+(a+t) by collectTerms,show a+b+t=b+(a+t) by collectTerms,
      pair_product,show b+c+(a+t) = S by unfold S; collectTerms]
  have ca : (a+b+t)*(b+c+t) = c*a+S*(b+t) := by
    rw [Nat.add_assoc a b t,show b+c+t=c+(b+t) by collectTerms,
      pair_product,show c+a+(b+t) = S by unfold S; collectTerms]
  have total (z : Nat) : a*b+z*(c+t)+(b*c+z*(a+t))+(c*a+z*(b+t)) =
      z*(a+b+c+t)+2*(z*t)+(a*b+b*c+c*a) := by collectTerms
  rw [ab,bc,ca,total]

theorem base_value {S t K q : Nat} (e : K+K+t*t = 2*q+2*(S*t)+t) :
    K+(2*S+1)+(K+(2*S+1))+(S+t+1)*(S+t+1)+S*S =
      3*(S+t+1+S)+2*(S*S+2*(S*t)+q) := by
  rw [show K+(2*S+1)+(K+(2*S+1))+(S+t+1)*(S+t+1)+S*S =
    K+K+t*t+2*(2*S+1)+2*(S*S)+2*(S*t)+2*S+2*t+1 by collectTerms,e]
  collectTerms

theorem base_potential (p : Pieces) :
    Potential p.opposite p.size (p.classes ⟨0,0,0⟩) (p.bound + triangleExpansion p.size) := by
  unfold Potential Q Pieces.classes
  change _ = 3*(p.opposite+p.size)+2*((p.b+p.c+p.t)*(p.a+p.c+p.t)+
    (p.a+p.c+p.t)*(p.a+p.b+p.t)+(p.a+p.b+p.t)*(p.b+p.c+p.t))
  rw [base_q_aux, show p.opposite = p.size+p.t+1 by unfold Pieces.opposite Pieces.size; collectTerms]
  apply base_value
  rw [base_price]; unfold Pieces.size; collectTerms

theorem batch {u d P k m R : Nat} {v : Triple}
    (h : Potential u d v P) (tree : v.total+1 = u+d)
    (cap : u = v.a+k) (e : R+R+m*m = 2*m*k+m) :
    Potential u (d+m) ⟨v.a+m,v.b,v.c⟩ (P+R) := by
  have sum : k+d = v.b+v.c+1 := by
    unfold Triple.total at tree
    rw [cap] at tree
    apply Nat.le_antisymm
    · balance (backward tree) pad 0 cancel v.a
    · balance (forward tree) pad 0 cancel v.a
  unfold Potential Q at *
  dsimp only
  rw [show P+R+(P+R)+u*u+(d+m)*(d+m) = P+P+u*u+d*d+(R+R+m*m)+2*(d*m)
      by collectTerms,h,e,Nat.add_assoc _ (2*m*k+m),show 2*m*k+m+2*(d*m) = 2*m*(k+d)+m by collectTerms,sum]
  collectTerms

theorem rotate_potential {u d P v} (h : Potential u d v P) : Potential u d v.turn P := by
  unfold Potential at *
  rw [h]; unfold Q Triple.turn; dsimp only; collectTerms

theorem incidence (p : Pieces) (m : Triple) :
    (p.classes m).total+1 = p.opposite+p.own m := by
  unfold Pieces.classes Pieces.opposite Pieces.own Triple.total
  dsimp only; collectTerms

theorem extend_first {m a : Nat} {p : Pieces} {b c P : Nat}
    (h : Potential p.opposite (p.own ⟨0,b,c⟩) (p.classes ⟨0,b,c⟩) P)
    (i : Axis m p.a p.t) (e : a = i.price) :
    Potential p.opposite (p.own ⟨m,b,c⟩) (p.classes ⟨m,b,c⟩) (P+a) := by
  rw [e,show p.own ⟨m,b,c⟩ = p.own ⟨0,b,c⟩ + m by
    unfold Pieces.own Triple.total; dsimp only; collectTerms]
  exact batch h (incidence p ⟨0,b,c⟩) (by
    change p.opposite = p.b+p.c+p.t+0+(p.a+p.t+1)
    unfold Pieces.opposite; collectTerms) (axis_price i)

theorem rotate_system {m : Triple} {p : Pieces} {P}
    (h : Potential p.opposite (p.own m) (p.classes m) P) :
    Potential p.rot.opposite (p.rot.own ⟨m.b,m.c,m.a⟩) (p.rot.classes ⟨m.b,m.c,m.a⟩) P := by
  rw [show p.rot.opposite = p.opposite by
        unfold Pieces.opposite Pieces.rot; dsimp only; collectTerms,
      show p.rot.own ⟨m.b,m.c,m.a⟩ = p.own m by
        unfold Pieces.own Pieces.rot Triple.total; dsimp only; collectTerms,
      show p.rot.classes ⟨m.b,m.c,m.a⟩ = (p.classes m).turn.turn by
        unfold Pieces.classes Pieces.rot Triple.turn; dsimp only
        rw [Nat.add_comm p.b p.a,Nat.add_comm p.c p.a]]
  exact rotate_potential (rotate_potential h)

theorem frame_price {m} (f : Frame m) :
    Potential f.p.opposite (f.p.own m) (f.p.classes m) f.psi := by
  have a := extend_first (p:=f.p) (b:=0) (c:=0) (base_potential f.p) f.x rfl
  have b := extend_first (p:=f.p.rot) (b:=0) (c:=m.a) (rotate_system a) f.y rfl
  have c := extend_first (p:=f.p.rot.rot) (b:=m.a) (c:=m.b) (rotate_system b) f.z rfl
  exact rotate_system c

end Polyiamond
