import PerfectPolycubeCycleObstruction.Hull
import PerfectPolycubeCycleObstruction.Balance

namespace Poly

theorem balanceTwo {x y a b q : Nat} (s : x+y = a+b) (h : balanced q [a,b]) :
    x*y ≤ a*b := by
  have t : total [x,y] = total [a,b] := s
  have k := balance (xs := [x,y]) (ys := [a,b]) rfl t h
  change x*(y*1) ≤ a*(b*1) at k
  rw [Nat.mul_one, Nat.mul_one] at k
  exact k

theorem maximumTwo {x y a b q : Nat} (s : x+y = a+b) (h : balanced q [a,b]) :
    bound2 x y ≤ bound2 a b := by
  unfold bound2 extrude2
  rw [s]
  exact Nat.add_le_add_left (balanceTwo s h) _

theorem tripleTotal (x y z : Nat) : total [x,y,z] = x+y+z :=
  (Nat.add_assoc x y z).symm

theorem tripleProduct (x y z : Nat) : times [x,y,z] = x*y*z := by
  change x*(y*(z*1)) = _
  rw [Nat.mul_one, assoc]

theorem balanceThree {x y z a b c q : Nat} (s : x+y+z = a+b+c)
    (h : balanced q [a,b,c]) : x*y*z ≤ a*b*c := by
  have t : total [x,y,z] = total [a,b,c] := by rw [tripleTotal, tripleTotal, s]
  rw [← tripleProduct, ← tripleProduct]
  exact balance rfl t h

theorem shiftSum (x y z : Nat) : (x+3)+(y+3)+(z+3) = x+y+z+9 := by
  rw [Nat.add_assoc x, Nat.add_left_comm 3 y, ← Nat.add_assoc x,
      Nat.add_assoc (x+y), Nat.add_left_comm (3+3), Nat.add_assoc (x+y)]

theorem shiftPart {a q : Nat} (h : a = q ∨ a = q+1) :
    a+3 = q+3 ∨ a+3 = q+3+1 := by
  cases h with
  | inl e => rw [e]; exact .inl rfl
  | inr e => rw [e]; exact .inr rfl

theorem shiftBalance {a b c q : Nat} (h : balanced q [a,b,c]) :
    balanced (q+3) [a+3,b+3,c+3] :=
  ⟨shiftPart h.1,shiftPart h.2.1,shiftPart h.2.2.1,True.intro⟩

theorem shiftPair (x y : Nat) : (x+3)*(y+3) = x*y + 3*(x+y) + 9 := by
  rw [distribute, Nat.mul_add x, Nat.mul_add 3, Nat.mul_comm x 3, Nat.mul_add 3 x,
      Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]

theorem expandShift (x y z : Nat) :
    (x+3)*(y+3)*(z+3) = x*y*z + 3*(x*y+y*z+z*x) + 9*(x+y+z) + 27 := by
  rw [shiftPair, distribute, distribute, Nat.mul_add (x*y), Nat.mul_add (3*(x+y)),
      Nat.mul_add 9, Nat.mul_comm (x*y) 3, assoc 3, distribute x,
      swapMiddle 3 (x+y) 3, Nat.mul_add 9 (x+y), Nat.add_assoc (x*y) (y*z),
      Nat.mul_add 3 (x*y), Nat.mul_comm x z, Nat.add_comm (z*x)]
  repeat rw [Nat.add_assoc]

theorem collectShift (s p v : Nat) :
    6 + 6*s + p + v + (3*s+21) = v + p + 9*s + 27 := by
  rw [Nat.add_comm _ v, Nat.add_comm (6+6*s) p, show 9*s = 6*s + 3*s from distribute 6 3 s,
      Nat.add_comm 6 (6*s)]
  repeat rw [Nat.add_assoc]
  rw [Nat.add_left_comm 6 (3*s)]

theorem shiftBound (x y z : Nat) :
    bound3 x y z + (3*(x+y+z)+21) = (x+3)*(y+3)*(z+3) := by
  rw [expandShift]
  unfold bound3 extrude3
  exact collectShift _ _ _

theorem maximumThree {x y z a b c q : Nat} (s : x+y+z = a+b+c)
    (h : balanced q [a,b,c]) : bound3 x y z ≤ bound3 a b c := by
  have e : (x+3)+(y+3)+(z+3) = (a+3)+(b+3)+(c+3) := by rw [shiftSum,shiftSum,s]
  have k := balanceThree e (shiftBalance h)
  rw [← shiftBound, ← shiftBound, s] at k
  exact cancelSum k

end Poly
