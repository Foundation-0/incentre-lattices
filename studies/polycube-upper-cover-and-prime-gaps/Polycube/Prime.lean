import Polycube.Core
namespace Polycube

def Prime (p : Nat) := 1 < p ∧ ∀ d, 2 ≤ d → d < p → ¬ Multiple d p

def Exceptional (n : Nat) :=
  ∃ p q r, Prime p ∧ Prime q ∧ Prime r ∧ n+3 = 2*p ∧ n+5 = 4*q ∧ n+4 = 3*r

def Parameters (n : Nat) :=
  (∃ h, 4 ≤ h ∧ n+4 = 4*h) ∨
  (∃ h, 5 ≤ h ∧ n+6 = 4*h) ∨
  (∃ a b, 2 ≤ a ∧ 3 ≤ b ∧ n+3 = 2*(a*b)) ∨
  (∃ a b, 3 ≤ a ∧ 3 ≤ b ∧ n+5 = 2*(a*b)) ∨
  (∃ a b, 3 ≤ a ∧ 3 ≤ b ∧ n+4 = 3*(a*b))

def trial (n lo : Nat) : Nat → Bool
  | 0 => true
  | k+1 =>
    let d := lo+k
    decide (d*(n/d) < n) && decide (n < d*(n/d+1)) && trial n lo k

theorem tested {n lo k : Nat} (h : trial n lo k = true) (d : Nat)
    (l : lo ≤ d) (u : d < lo+k) : ¬ Multiple d n := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_of_ge l u)
  | succ k ih =>
    obtain ⟨a,b⟩ := unpack h
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with
    | inl e =>
      subst d
      exact between (q:=n/(lo+k)) (of_decide_eq_true (unpack a).1)
        (of_decide_eq_true (unpack a).2)
    | inr e => exact ih b e

theorem certify (k : Nat) (z : trial (2+k) 2 k = true) : Prime (2+k) :=
  ⟨Nat.le_add_right _ _,tested z⟩

set_option maxRecDepth 4096
theorem prime61 : Prime 61 := certify 59 rfl
theorem prime31 : Prime 31 := certify 29 rfl
theorem prime41 : Prime 41 := certify 39 rfl
theorem prime421 : Prime 421 := certify 419 rfl
theorem prime211 : Prime 211 := certify 209 rfl
theorem prime281 : Prime 281 := certify 279 rfl

theorem first_exception : Exceptional 119 :=
  ⟨61,31,41,prime61,prime31,prime41,rfl,rfl,rfl⟩
theorem second_exception : Exceptional 839 :=
  ⟨421,211,281,prime421,prime211,prime281,rfl,rfl,rfl⟩

theorem congruence {n : Nat} (hn : 12 ≤ n) (h : Exceptional n) :
    ∃ k, n = 24*k+23 := by
  obtain ⟨p,q,r,_,prime,_,_,eq,er⟩ := h
  have big : 2 < q := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (by decide : 4*3 ≤ 12+5)
      (Nat.le_trans (Nat.add_le_add_right hn 5) (Nat.le_of_eq eq))) (by decide)
  obtain ⟨i,s,e,u⟩ := divide q 2 (by decide)
  have odd : q = 2*i+1 := by
    cases s with
    | zero => exact False.elim (prime.2 2 (by decide) big ⟨i,e⟩)
    | succ s =>
      cases s with
      | zero => exact e
      | succ s => exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ
          (Nat.succ_le_succ (Nat.zero_le s))) u)
  rw [odd,Nat.mul_succ,← assoc] at eq
  have eight : n+1 = 8*i := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj eq)))
  obtain ⟨j,t,f,v⟩ := divide i 3 (by decide)
  rw [f,Nat.mul_add,← assoc] at eight
  have m : Multiple 3 (8*t+3) := by
    apply diff (by decide) (x:=24*j) (y:=n+4) _ ⟨8*j,assoc 3 8 j⟩ ⟨r,er⟩
    rw [← Nat.add_assoc,← eight]
  match t with
  | 0 =>
    cases j with
    | zero => exact Nat.noConfusion eight
    | succ j =>
      rw [Nat.mul_succ, Nat.add_zero] at eight
      exact ⟨j,Nat.succ.inj eight⟩
  | 1 => exact False.elim (between (b:=3) (n:=11) (q:=3) (by decide) (by decide) m)
  | 2 => exact False.elim (between (b:=3) (n:=19) (q:=6) (by decide) (by decide) m)
  | a+3 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 a) v)

theorem noPair {p a b : Nat} (h : Prime p) (x : 2 ≤ a) (y : 2 ≤ b) (e : a*b = p) :
    False := by
  subst p
  have t : a*1 < a*b := Nat.mul_lt_mul_of_pos_left y (Nat.le_trans (by decide : 1 ≤ 2) x)
  rw [Nat.mul_one] at t
  exact h.2 a x t ⟨b,rfl⟩

theorem doublePair {q a b : Nat} (h : Prime q) (x : 3 ≤ a) (y : 3 ≤ b)
    (e : a*b = 2*q) : False := by
  have split {m : Nat} (z : 3 ≤ m) : (∃ i, 2 ≤ i ∧ m = 2*i) ∨ ∃ i, m = 2*i+1 := by
    obtain ⟨i,s,f,u⟩ := divide m 2 (by decide)
    match s with
    | 0 =>
      left
      refine ⟨i, Nat.le_of_not_lt fun bad => ?_,f⟩
      exact Nat.not_lt_of_ge z (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq f)
        (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ bad))) (by decide))
    | 1 => exact .inr ⟨i,f⟩
    | k+2 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 k) u)
  rcases split x with ⟨i,hi,rfl⟩ | ⟨i,rfl⟩
  · rw [assoc] at e
    exact noPair h hi (Nat.le_trans (by decide : 2 ≤ 3) y) (mc (by decide) e)
  rcases split y with ⟨j,hj,rfl⟩ | ⟨j,rfl⟩
  · rw [Nat.mul_comm,assoc] at e
    exact noPair h hj (Nat.le_trans (by decide : 2 ≤ 3) x) (mc (by decide) e)
  have z : (2*i+1)*(2*j+1) = 2*(i*(2*j+1)+j)+1 := by poly
  rw [z] at e
  exact between (b:=2) (q:=i*(2*j+1)+j) (Nat.lt_succ_self _)
    (by rw [Nat.mul_succ 2 (i*(2*j+1)+j)]; exact Nat.lt_succ_self _) ⟨q,e⟩

theorem obstruction {n : Nat} (ex : Exceptional n) : ¬ Parameters n := by
  obtain ⟨p,q,r,Pp,Pq,Pr,u,v,w⟩ := ex
  rintro (⟨i,_,f⟩ | ⟨i,_,f⟩ | ⟨a,b,x,y,f⟩ | ⟨a,b,x,y,f⟩ | ⟨a,b,x,y,f⟩)
  · exact between (b:=4) (q:=i) (n:=4*i+1) (Nat.lt_succ_self _)
      (by rw [Nat.mul_succ]; exact Nat.add_lt_add_left (by decide) _)
      ⟨q,by rw [← f]; exact v⟩
  · exact between (b:=4) (q:=q) (n:=4*q+1) (Nat.lt_succ_self _)
      (by rw [Nat.mul_succ]; exact Nat.add_lt_add_left (by decide) _)
      ⟨i,by rw [← v]; exact f⟩
  · exact noPair Pp x (Nat.le_trans (by decide : 2 ≤ 3) y) (mc (by decide) (f.symm.trans u))
  · exact doublePair Pq x y (mc (by decide : 0 < 2) (f.symm.trans
      (v.trans (assoc 2 2 q))))
  · exact noPair Pr (Nat.le_trans (by decide : 2 ≤ 3) x)
      (Nat.le_trans (by decide : 2 ≤ 3) y) (mc (by decide) (f.symm.trans w))

theorem missing119 : ¬ Parameters 119 := obstruction first_exception
theorem missing839 : ¬ Parameters 839 := obstruction second_exception

-- Volume is encoded by its numerator and positive denominator.
def Excess (n num den m : Nat) := 0 < den ∧ 6*num = (6*n+m)*den

theorem hull119 : Excess 119 365 3 16 ∧ ∀ a b, Excess 119 a b 16 → 3*a = 365*b := by
  refine ⟨⟨by decide,rfl⟩,?_⟩
  intro a b h
  apply mc (by decide : 0 < 2)
  rw [← assoc,← assoc]
  exact h.2

theorem separation143 : Parameters 143 ∧ Excess 143 437 3 16 ∧ 143+4 = 3*(7*7) :=
  ⟨.inr (.inr (.inr (.inr ⟨7,7,by decide,by decide,rfl⟩))),⟨by decide,rfl⟩,rfl⟩

theorem notExceptional143 : ¬ Exceptional 143 := fun ex => obstruction ex separation143.1

-- The surviving residue class before 839. The middle family absorbs
-- the extra factor two into one side of the rectangle.
theorem factors (k : Nat) (h : k < 34) :
    24*k+23 = 119 ∨ Parameters (24*k+23) := by
  cases k
  · exact .inr (.inr (.inr (.inr (.inr (⟨3,3,by decide,by decide,rfl⟩))))) -- 23
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inl ⟨5,5,by decide,by decide,rfl⟩))) -- 47
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inr (.inr (⟨5,5,by decide,by decide,rfl⟩))))) -- 71
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inl ⟨7,7,by decide,by decide,rfl⟩))) -- 95
  rename_i k
  cases k
  · exact .inl rfl
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inr (.inr (⟨7,7,by decide,by decide,rfl⟩))))) -- 143
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inl ⟨5,17,by decide,by decide,rfl⟩))) -- 167
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inr (.inl ⟨2*7,7,by decide,by decide,rfl⟩)))) -- 191
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inr (.inl ⟨2*5,11,by decide,by decide,rfl⟩)))) -- 215
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inl ⟨11,11,by decide,by decide,rfl⟩))) -- 239
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inl ⟨7,19,by decide,by decide,rfl⟩))) -- 263
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inl ⟨5,29,by decide,by decide,rfl⟩))) -- 287
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inr (.inr (⟨3,35,by decide,by decide,rfl⟩))))) -- 311
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inl ⟨13,13,by decide,by decide,rfl⟩))) -- 335
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inr (.inl ⟨2*7,13,by decide,by decide,rfl⟩)))) -- 359
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inr (.inr (⟨3,43,by decide,by decide,rfl⟩))))) -- 383
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inl ⟨5,41,by decide,by decide,rfl⟩))) -- 407
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inl ⟨7,31,by decide,by decide,rfl⟩))) -- 431
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inr (.inl ⟨2*5,23,by decide,by decide,rfl⟩)))) -- 455
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inr (.inl ⟨2*11,11,by decide,by decide,rfl⟩)))) -- 479
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inl ⟨11,23,by decide,by decide,rfl⟩))) -- 503
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inl ⟨5,53,by decide,by decide,rfl⟩))) -- 527
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inr (.inr (⟨5,37,by decide,by decide,rfl⟩))))) -- 551
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inl ⟨17,17,by decide,by decide,rfl⟩))) -- 575
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inl ⟨7,43,by decide,by decide,rfl⟩))) -- 599
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inr (.inr (⟨11,19,by decide,by decide,rfl⟩))))) -- 623
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inl ⟨5,65,by decide,by decide,rfl⟩))) -- 647
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inr (.inl ⟨2*13,13,by decide,by decide,rfl⟩)))) -- 671
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inr (.inl ⟨2*5,35,by decide,by decide,rfl⟩)))) -- 695
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inl ⟨19,19,by decide,by decide,rfl⟩))) -- 719
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inr (.inl ⟨2*11,17,by decide,by decide,rfl⟩)))) -- 743
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inl ⟨5,77,by decide,by decide,rfl⟩))) -- 767
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inr (.inr (⟨5,53,by decide,by decide,rfl⟩))))) -- 791
  rename_i k
  cases k
  · exact .inr (.inr (.inr (.inr (.inl ⟨2*5,41,by decide,by decide,rfl⟩)))) -- 815
  exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 34 _) h)

theorem first_two {n : Nat} (hn : 12 ≤ n) (ex : Exceptional n) :
    n = 119 ∨ 839 ≤ n := by
  obtain ⟨k,rfl⟩ := congruence hn ex
  cases Nat.lt_or_ge k 34 with
  | inl h =>
    cases factors k h with
    | inl e => exact .inl e
    | inr p => exact False.elim (obstruction ex p)
  | inr h => exact .inr (Nat.add_le_add_right (Nat.mul_le_mul_left 24 h) 23)

theorem exceptional_bounds {n : Nat} (hn : 12 ≤ n) (ex : Exceptional n) :
    119 ≤ n ∧ ∃ k, n = 24*k+23 := by
  refine ⟨?_, congruence hn ex⟩
  cases first_two hn ex with
  | inl e => exact Nat.le_of_eq e.symm
  | inr h => exact Nat.le_trans (by decide : 119 ≤ 839) h

end Polycube
