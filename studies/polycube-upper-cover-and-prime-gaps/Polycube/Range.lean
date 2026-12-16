import Polycube.Rows

namespace Polycube

def Floor (n b q : Nat) := b*q ≤ n ∧ n < b*(q+1)

theorem uniqueFloor {n b i j : Nat} (x : Floor n b i) (y : Floor n b j) : i = j :=
  Nat.le_antisymm
    (Nat.le_of_not_lt fun e => Nat.not_lt_of_ge
      (Nat.le_trans (Nat.mul_le_mul_left b e) x.1) y.2)
    (Nat.le_of_not_lt fun e => Nat.not_lt_of_ge
      (Nat.le_trans (Nat.mul_le_mul_left b e) y.1) x.2)

def Window (n l h : Nat) :=
  ∃ e u a b c, Floor n 12 e ∧ n = 8*e+10+u ∧
    l = 6*(e+1)*(e+1)*u+3*n+18 ∧
    Floor (n+8) 3 a ∧ Floor (n+9) 3 b ∧ Floor (n+10) 3 c ∧ h = a*b*c

def Full (n : Nat) := ∃ l h, Window n l h ∧ l ≤ h ∧ Covers n l h

theorem exactRange {n l h : Nat} (f : Full n) (w : Window n l h) : Covers n l h := by
  obtain ⟨L,H,⟨e,u,a,b,c,E,U,r,A,B,C,s⟩,_,cov⟩ := f
  obtain ⟨i,v,x,y,z,I,V,t,X,Y,Z,g⟩ := w
  cases uniqueFloor E I
  cases uniqueFloor A X
  cases uniqueFloor B Y
  cases uniqueFloor C Z
  cases equal (U.symm.trans V)
  rw [t, g, ← r, ← s]
  exact cov

def floorP (n b q : P) :=
  (b *: q ≤: n) && (n +: [1] ≤: b *: (q +: [1]))

theorem floorCert (t : Nat) {n b q : P} (f : floorP n b q = true) :
    Floor (val t n) (val t b) (val t q) := by
  have l := vl t (unpack f).1
  have h := vl t (unpack f).2
  rw [vm] at l
  rw [vp,vm,vp] at h
  exact ⟨l,h⟩

theorem fullRow {n l h : P} (e u a b c : P) (f : Span n l h) (ordered : (l ≤: h) = true)
    (E : floorP n [12] e = true) (U : sameP n ([8] *: e +: [10] +: u) = true)
    (L : sameP l ([6] *: (e +: [1]) *: (e +: [1]) *: u +: [3] *: n +: [18]) = true)
    (A : floorP (n +: [8]) [3] a = true) (B : floorP (n +: [9]) [3] b = true)
    (C : floorP (n +: [10]) [3] c = true) (H : sameP h (a *: b *: c) = true) :
    ∀ t, Full (val t n) := by
  intro t
  have eq := ve t U
  have lo := ve t L
  have hi := ve t H
  have x := floorCert t A
  have y := floorCert t B
  have z := floorCert t C
  rw [vp,vp,vm] at eq
  rw [vp,vp,vm,vm,vm,vm,vp] at lo
  rw [vm,vm] at hi
  rw [vp] at x y z
  exact ⟨_,_,⟨_,_,_,_,_,floorCert t E,eq,lo,x,y,z,hi⟩,vl t ordered,f t⟩

theorem byResidue (k r : Nat) (h : r < 24) : Full (143+r+24*k) := by
  rw [Nat.mul_comm 24]
  cases r
  ·
    exact fullRow [11,2] [45,8] [50,8] [50,8] [51,8] row143 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [12,2] [38,8] [50,8] [51,8] [51,8] row144 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [12,2] [39,8] [51,8] [51,8] [51,8] row145 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [12,2] [40,8] [51,8] [51,8] [52,8] row146 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [12,2] [41,8] [51,8] [52,8] [52,8] row147 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [12,2] [42,8] [52,8] [52,8] [52,8] row148 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [12,2] [43,8] [52,8] [52,8] [53,8] row149 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [12,2] [44,8] [52,8] [53,8] [53,8] row150 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [12,2] [45,8] [53,8] [53,8] [53,8] row151 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [12,2] [46,8] [53,8] [53,8] [54,8] row152 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [12,2] [47,8] [53,8] [54,8] [54,8] row153 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [12,2] [48,8] [54,8] [54,8] [54,8] row154 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [12,2] [49,8] [54,8] [54,8] [55,8] row155 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [13,2] [42,8] [54,8] [55,8] [55,8] row156 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [13,2] [43,8] [55,8] [55,8] [55,8] row157 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [13,2] [44,8] [55,8] [55,8] [56,8] row158 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [13,2] [45,8] [55,8] [56,8] [56,8] row159 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [13,2] [46,8] [56,8] [56,8] [56,8] row160 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [13,2] [47,8] [56,8] [56,8] [57,8] row161 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [13,2] [48,8] [56,8] [57,8] [57,8] row162 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [13,2] [49,8] [57,8] [57,8] [57,8] row163 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [13,2] [50,8] [57,8] [57,8] [58,8] row164 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [13,2] [51,8] [57,8] [58,8] [58,8] row165 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [13,2] [52,8] [58,8] [58,8] [58,8] row166 rfl rfl rfl rfl rfl rfl rfl rfl k
  ·
    exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 24 _) h)

theorem upper_cover {n : Nat} (h : 143 ≤ n) : Full n := by
  obtain ⟨m,rfl⟩ := Nat.le.dest h
  obtain ⟨k,r,e,b⟩ := divide m 24 (by decide)
  rw [e,Nat.add_comm (24*k),← Nat.add_assoc]
  exact byResidue k r b

theorem finite_cover {n l h : Nat} (size : 143 ≤ n ∧ n ≤ 511) (w : Window n l h) :
    Covers n l h := exactRange (upper_cover size.1) w

theorem asymptotic_cover {n l h : Nat} (size : 512 ≤ n) (w : Window n l h) :
    Covers n l h := exactRange (upper_cover (Nat.le_trans (by decide : 143 ≤ 512) size)) w

theorem onset68 : Full 68 :=
  fullRow [5] [18] [25] [25] [26] row68 rfl rfl rfl rfl rfl rfl rfl rfl 0

theorem nonempty {n : Nat} (hn : 143 ≤ n) :
    ∃ l h, Window n l h ∧ HasParameters n l ∧ HasParameters n h := by
  obtain ⟨l,h,w,o,f⟩ := upper_cover hn
  exact ⟨l,h,w,f l (Nat.le_refl _) o,f h o (Nat.le_refl _)⟩

-- Balanced arms, with b the largest. The extra three in b+3 turn
-- floor((n+1)/3) into the width of the top interval.
theorem balanced_top {n : Nat} (hn : 9 ≤ n) :
    ∃ a b c, 2 ≤ a ∧ a ≤ c ∧ c ≤ b ∧ b ≤ a+1 ∧ a+b+c+1 = n ∧
      Floor (n+1) 3 b ∧ ∀ d, d ≤ b+3 → Gap a b c d := by
  obtain ⟨m,rfl⟩ := Nat.le.dest hn
  obtain ⟨q,r,e,h⟩ := divide m 3 (by decide)
  rw [e]
  have make (a b c : Nat) (x : 2 ≤ a) (y : a ≤ c) (z : c ≤ b) (u : b ≤ a+1)
      (v : a+b+c+1 = 9+(3*q+r)) (f : Floor (9+(3*q+r)+1) 3 b) :
      2 ≤ a ∧ a ≤ c ∧ c ≤ b ∧ b ≤ a+1 ∧ a+b+c+1 = 9+(3*q+r) ∧
      Floor (9+(3*q+r)+1) 3 b ∧ ∀ d, d ≤ b+3 → Gap a b c d := by
    have l : 9 ≤ a+b+c+1 := by rw [v]; exact Nat.le_add_right _ _
    exact ⟨x,y,z,u,v,f,fun _ => top_interval x y z u (Nat.le_of_lt_succ l)⟩
  have tripleQ : 3*q = q+q+q := by rw [Nat.succ_mul 2,Nat.succ_mul 1,Nat.one_mul]
  have sz : 2 ≤ q+2 := Nat.le_add_left _ _
  have sz' := Nat.le_trans sz (Nat.le_succ _)
  match r with
  | 0 =>
    refine ⟨_,_,_,make (q+2) (q+3) (q+3) sz (Nat.le_succ _) (Nat.le_refl _)
      (Nat.le_refl _) ?_ ?_⟩
    · rw [tripleQ]
      change q+2+(q+3)+(q+3)+1 = (2+3+3+1)+(q+q+q)
      poly
    · unfold Floor
      rw [Nat.mul_add, Nat.mul_add, Nat.add_comm 9]
      exact ⟨Nat.add_le_add_left (by decide : 9 ≤ 10) _,Nat.add_lt_add_left (by decide : 10 < 12) _⟩
  | 1 =>
    refine ⟨_,_,_,make (q+3) (q+3) (q+3) sz' (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_succ _) ?_ ?_⟩
    · rw [tripleQ]
      change q+3+(q+3)+(q+3)+1 = (3+3+3)+(q+q+q+1)
      poly
    · unfold Floor
      rw [Nat.mul_add, Nat.mul_add, Nat.add_comm 9,Nat.add_assoc]
      exact ⟨Nat.add_le_add_left (by decide : 9 ≤ 11) _,Nat.add_lt_add_left (by decide : 11 < 12) _⟩
  | 2 =>
    refine ⟨_,_,_,make (q+3) (q+4) (q+3) sz' (Nat.le_refl _) (Nat.le_succ _)
      (Nat.le_refl _) ?_ ?_⟩
    · rw [tripleQ]
      change q+3+(q+(3+1))+(q+3)+1 = (3+3+3)+(q+q+q+(1+1))
      poly
    · unfold Floor
      rw [Nat.mul_add, Nat.mul_add, Nat.add_comm 9,Nat.add_assoc]
      exact ⟨Nat.le_refl _,Nat.add_lt_add_left (by decide : 12 < 15) _⟩
  | t+3 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 t) h)

end Polycube
