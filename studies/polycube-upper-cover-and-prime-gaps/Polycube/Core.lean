import Init

namespace Polycube

theorem dist (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c, Nat.mul_comm c]

theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ, Nat.mul_add]

theorem swap (a b c : Nat) : a*(b*c) = b*(a*c) := by
  rw [← assoc, Nat.mul_comm a b, assoc]

def Same (a b : Nat) := a = b
macro "poly" : tactic => `(tactic| (
  change Same _ _
  simp only [dist, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero,
    Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
    assoc, Nat.mul_comm, swap] <;> rfl))

theorem cancel {a b c : Nat} (h : a+b ≤ a+c) : b ≤ c :=
  Nat.le_of_not_lt fun e => Nat.not_lt_of_ge h (Nat.add_lt_add_left e a)

theorem equal {a b c : Nat} (h : a+b = a+c) : b = c :=
  Nat.le_antisymm (cancel (Nat.le_of_eq h)) (cancel (Nat.le_of_eq h.symm))

theorem mc {a b c : Nat} (p : 0 < a) (h : a*b = a*c) : b = c :=
  Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h) p)
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h.symm) p)

theorem divide (n b : Nat) (p : 0 < b) : ∃ q r, n = b*q+r ∧ r < b := by
  induction n with
  | zero => exact ⟨0,0,rfl,p⟩
  | succ n ih =>
    obtain ⟨q,r,e,h⟩ := ih
    cases Nat.eq_or_lt_of_le h with
    | inl t => exact ⟨q+1,0, by rw [e, Nat.mul_succ, ← t, Nat.add_zero]; rfl, p⟩
    | inr t => exact ⟨q,r+1, by rw [e]; rfl,t⟩

def Multiple (b n : Nat) := ∃ q, n = b*q

theorem between {b n q : Nat} (l : b*q < n) (u : n < b*(q+1)) : ¬ Multiple b n := by
  rintro ⟨k,rfl⟩
  cases Nat.lt_or_ge q k with
  | inl h => exact Nat.not_lt_of_ge (Nat.mul_le_mul_left b h) u
  | inr h => exact Nat.not_lt_of_ge (Nat.mul_le_mul_left b h) l

theorem diff {b x y z : Nat} (p : 0 < b) (e : x+z = y)
    (h : Multiple b x) (g : Multiple b y) : Multiple b z := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  obtain ⟨d,rfl⟩ := Nat.le.dest (Nat.le_of_mul_le_mul_left (Nat.le.intro e) p)
  rw [Nat.mul_add] at e
  exact ⟨d,equal e⟩

-- Eliminate a pair of outer factors while retaining the common middle.
theorem join {a d m x : Nat} (p : 0 < a) (pm : 0 < m)
    (l : Multiple (m*a) x) (r : Multiple (m*(a+d)) x) :
    Multiple (m*a*(a+d)) (d*x) := by
  obtain ⟨i,ei⟩ := l
  obtain ⟨j,ej⟩ := r
  have e := ei.symm.trans ej
  rw [assoc, assoc] at e
  have f := mc pm e
  rw [dist] at f
  obtain ⟨k,ek⟩ := diff p f.symm ⟨j,rfl⟩ ⟨i,rfl⟩
  exact ⟨k,by rw [ej]; calc
    _ = m*(a+d)*(d*j) := by poly
    _ = _ := by rw [ek]; poly⟩

theorem pair {a x : Nat} (p : 0 < a) (l : Multiple a x) (r : Multiple (a+2) x) :
    Multiple (a*(a+2)) (2*x) := by
  have e := join (m:=1) (d:=2) p (Nat.lt_succ_self 0)
    (by rw [Nat.one_mul]; exact l) (by rw [Nat.one_mul]; exact r)
  rw [Nat.one_mul] at e
  exact e

theorem triple {a x : Nat} (p : 0 < a) (l : Multiple a x)
    (r : Multiple (a+2) x) (s : Multiple (a+4) x) :
    Multiple ((a+2)*a*(a+4)) (4*(2*x)) := by
  have q := Nat.lt_trans p (Nat.lt_succ_self a)
  have u := Nat.lt_trans q (Nat.lt_succ_self _)
  apply join (d:=4) p u
  · rw [Nat.mul_comm]; exact pair p l r
  · exact pair u r s

theorem four_bound {a x : Nat} (p : 0 < a) (px : 0 < x)
    (l : Multiple a x) (r : Multiple (a+2) x) (s : Multiple (a+4) x)
    (t : Multiple (a+6) x) : (a+2)*(a+4)*a*(a+6) ≤ 48*x := by
  have u := Nat.lt_trans p (Nat.lt_succ_self _)
  have v := Nat.lt_trans u (Nat.lt_succ_self _)
  have w := Nat.lt_trans (Nat.lt_trans v (Nat.lt_succ_self _)) (Nat.lt_succ_self _)
  have h := join (m:=(a+2)*(a+4)) (d:=6) p (Nat.mul_pos v w) (x:=4*(2*x))
    (by rw [assoc, Nat.mul_comm (a+4) a, ← assoc]; exact triple p l r s)
    (by rw [Nat.mul_comm (a+2)]; exact triple v r s t)
  rw [← assoc, ← assoc] at h
  obtain ⟨k,e⟩ := h
  change 48*x = _ at e
  cases k with
  | zero => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_eq e) (Nat.mul_pos (by decide) px))
  | succ k =>
    rw [e, Nat.mul_succ]
    exact Nat.le_add_left _ _

def Good (b t : Nat) := ¬ Multiple b (t+1) ∧ ¬ Multiple b (t+2)

theorem evenMiss {a t : Nat} (e : Multiple 2 a) (h : ¬ Good a t) :
    (Multiple 2 (t+1) → Multiple a (t+1)) ∧ (¬ Multiple 2 (t+1) → Multiple a (t+2)) := by
  obtain ⟨k,rfl⟩ := e
  have lift : ∀ {x}, Multiple (2*k) x → Multiple 2 x := by
    rintro x ⟨j,rfl⟩
    exact ⟨k*j,assoc _ _ _⟩
  have alt (x : Nat) : Multiple (2*k) x ∨ ¬ Multiple (2*k) x := by
    cases k with
    | zero =>
      cases x with
      | zero => exact .inl ⟨0,rfl⟩
      | succ x =>
        right
        rintro ⟨i,hi⟩
        rw [Nat.mul_zero,Nat.zero_mul] at hi
        exact Nat.noConfusion hi
    | succ k =>
      obtain ⟨q,r,f,g⟩ := divide x (2*(k+1)) (Nat.mul_pos (by decide) (Nat.succ_pos _))
      cases r with
      | zero => exact .inl ⟨q,f⟩
      | succ r =>
        right
        rw [f]
        exact between (Nat.add_lt_add_left (Nat.succ_pos r) _) (by
          rw [Nat.mul_succ]; exact Nat.add_lt_add_left g _)
  cases alt (t+1) with
  | inl f => exact ⟨fun _ => f, fun g => False.elim (g (lift f))⟩
  | inr f =>
    cases alt (t+2) with
    | inr g => exact False.elim (h ⟨f,g⟩)
    | inl g => exact ⟨fun u => False.elim (between (b:=2) (q:=0) (n:=1)
        (by decide) (by decide) (diff (by decide) rfl u (lift g))),fun _ => g⟩

-- Additive complements avoid truncated subtraction throughout.
def Gap (a b c d : Nat) : Prop :=
  d = 0 ∨
  (∃ x y z u v w : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧
    a = x+u ∧ b = y+v ∧ c = z+w ∧ d = x*y*z ∧ d ≤ u*v*w) ∨
  (∃ k t u w : Nat, a = u+1 ∧ c = w+1 ∧ a*k ≤ u*w ∧ t ≤ b ∧ d = (b+3)*k+(t+3))

def HasParameters (n T : Nat) :=
  ∃ a b c d : Nat, 2 ≤ a ∧ 1 ≤ b ∧ 2 ≤ c ∧ a+b+c+1 = n ∧
    T+d = (b+3)*((a+3)*(c+3)) ∧ Gap a b c d

theorem first_gaps {a b c d : Nat} (ha : 2 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (h : d ≤ b+3) : Gap a b c d := by
  obtain ⟨u,rfl⟩ := Nat.le.dest ha
  obtain ⟨v,rfl⟩ := Nat.le.dest hb
  obtain ⟨w,rfl⟩ := Nat.le.dest hc
  match d with
  | 0 => exact .inl rfl
  | 1 => exact .inr (.inl ⟨1,1,1,1+u,2+v,2+w,by decide,by decide,by decide,
      Nat.le_add_right 1 _,Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_right _ _),
      Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_right _ _),Nat.add_assoc 1 1 u,
      Nat.add_assoc 1 2 v,Nat.add_assoc 1 2 w,rfl,
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_add_right 1 u) (Nat.le_trans
        (by decide : 1 ≤ 2) (Nat.le_add_right 2 v))) (Nat.le_trans
        (by decide : 1 ≤ 2) (Nat.le_add_right 2 w))⟩)
  | 2 => exact .inr (.inl ⟨1,1,2,1+u,2+v,1+w,by decide,by decide,by decide,
      Nat.le_add_right 1 _,Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_right _ _),
      Nat.le_add_right 1 _,Nat.add_assoc 1 1 u,Nat.add_assoc 1 2 v,Nat.add_assoc 2 1 w,rfl,
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_add_right 1 u) (Nat.le_add_right 2 v))
        (Nat.le_add_right 1 w)⟩)
  | t+3 =>
    exact .inr (.inr ⟨0,t,1+u,2+w,by rw [Nat.add_right_comm 1 u 1],
      by rw [Nat.add_right_comm 2 w 1],Nat.zero_le _,by
        rw [Nat.add_comm t, Nat.add_comm (3+v)] at h
        exact cancel h, (Nat.zero_add _).symm⟩)

theorem top_interval {a b c d : Nat} (ha : 2 ≤ a) (ac : a ≤ c) (cb : c ≤ b)
    (bal : b ≤ a+1) (size : 8 ≤ a+b+c) (h : d ≤ b+3) : Gap a b c d := by
  have hc : 3 ≤ c := Nat.le_of_not_lt fun bad =>
    Nat.not_lt_of_ge size (Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.add_le_add (Nat.le_trans ac (Nat.le_of_lt_succ bad))
        (Nat.le_trans bal (Nat.succ_le_succ (Nat.le_trans ac (Nat.le_of_lt_succ bad)))))
        (Nat.le_of_lt_succ bad)) (by decide))
  exact first_gaps ha (Nat.le_trans hc cb) hc h

theorem step_height (a j : Nat) :
    (a+2)*(a+j+4)+(j+1) = (a+3)*(a+j+3) := by
  change (a+2)*(a+j+3+1)+(j+1) = (a+2+1)*(a+j+3)
  rw [Nat.mul_succ,Nat.succ_mul (a+2),Nat.add_assoc]
  exact congrArg _ (by change a+2+(j+1) = a+j+2+1; poly)

theorem stair_block {u j b T : Nat} (sq : u+1+(u+1+j) ≤ (u+1)*(u+1)+1)
    (lo : (b+3)*((u+1+2)*(u+1+j+4)) ≤ T)
    (hi : T ≤ (b+3)*((u+1+3)*(u+1+j+3))) (g : Good (b+3) T) :
    ∃ d, T+d = (b+3)*((u+1+3)*(u+1+j+3)) ∧ Gap (u+1) b (u+1+j) d := by
  obtain ⟨d,e⟩ := Nat.le.dest hi
  refine ⟨d,e,?_⟩
  have bd : d ≤ (b+3)*(j+1) := by
    rw [← step_height, Nat.mul_add] at e
    exact cancel (Nat.le_trans (Nat.add_le_add_right lo d) (Nat.le_of_eq e))
  have cap : (u+1)*j ≤ u*(u+j) := by
    apply cancel (a:=u+1+u+1)
    calc
      _ = (u+1+(u+1+j))+u*j := by poly
      _ ≤ _ := Nat.add_le_add_right sq (u*j)
      _ = _ := by poly
  have make (k t : Nat) (hk : k ≤ j) (ht : t ≤ b) (f : d = (b+3)*k+(t+3)) :
      Gap (u+1) b (u+1+j) d :=
    .inr (.inr ⟨k,t,u,u+j,rfl,Nat.add_right_comm _ _ _,
      Nat.le_trans (Nat.mul_le_mul_left _ hk) cap,ht,f⟩)
  obtain ⟨q,r,f,h⟩ := divide d (b+3) (Nat.succ_pos _)
  have bad (i : Nat) (z : r = i) : Multiple (b+3) (T+i) := by
    rw [z] at f
    apply diff (Nat.succ_pos _) (x:=(b+3)*q) (y:=T+d) _ ⟨q,rfl⟩ ⟨_,e⟩
    rw [f,Nat.add_left_comm]
  rw [f] at bd
  match r with
  | 0 =>
    cases q with
    | zero => exact .inl f
    | succ q =>
      exact make q b (Nat.le_of_lt_succ (Nat.le_of_mul_le_mul_left bd (Nat.succ_pos _)))
        (Nat.le_refl _) (by rw [f,Nat.mul_succ,Nat.add_zero])
  | 1 => exact False.elim (g.1 (bad 1 rfl))
  | 2 => exact False.elim (g.2 (bad 2 rfl))
  | t+3 =>
    have lt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.succ_pos (t+2)) _) bd
    have le : q ≤ j := Nat.le_of_not_lt fun hj =>
      Nat.not_lt_of_ge (Nat.mul_le_mul_left _ hj) lt
    exact make q t le (by have m := Nat.le_of_lt h; rw [Nat.add_comm t, Nat.add_comm b] at m; exact cancel m) f

def Band (n L H B : Nat) :=
  ∀ T, L ≤ T → T ≤ H → (Good B T ∨ H ≤ T+2) → HasParameters n T

theorem fixed_interval {K a b c w : Nat}
    (hb : 3 ≤ b) (hk : 3 ≤ K) (fit : K ≤ a) (ac : a ≤ c)
    (sum : K+w = a+c) (sq : a+c ≤ K*K+1) :
    Band (a+b+c+1) ((b+3)*((K+2)*(w+4))) ((b+3)*((a+3)*(c+3))) (b+3) := by
  intro T lo hi ok
  have ha := Nat.le_trans hk fit
  have two : 2 ≤ a := Nat.le_trans (by decide : 2 ≤ 3) ha
  have one : 1 ≤ b := Nat.le_trans (by decide : 1 ≤ 3) hb
  cases ok with
  | inr h =>
    obtain ⟨d,e⟩ := Nat.le.dest hi
    exact ⟨a,b,c,d,two,one,Nat.le_trans two ac,rfl,e,first_gaps two hb (Nat.le_trans ha ac)
      (Nat.le_trans (cancel (Nat.le_trans (Nat.le_of_eq e) h))
        (Nat.le_trans (by decide : 2 ≤ 3) (Nat.le_add_left _ _)))⟩
  | inl g =>
    clear ha two
    induction a generalizing c with
    | zero => exact False.elim (Nat.not_lt_of_ge fit (Nat.le_trans (by decide : 1 ≤ 3) hk))
    | succ u ih =>
      have ha := Nat.le_trans hk fit
      have two : 2 ≤ u+1 := Nat.le_trans (by decide : 2 ≤ 3) ha
      cases Nat.lt_or_ge T ((b+3)*((u+1+2)*(c+4))) with
      | inl low =>
        have lt : K < u+1 := by
          cases Nat.eq_or_lt_of_le fit with
          | inr t => exact t
          | inl t =>
            rw [t] at sum lo
            rw [equal sum] at lo
            exact False.elim (Nat.not_lt_of_ge lo low)
        have e : u+1+c = u+(c+1) := Nat.succ_add _ _
        rw [e] at sum sq
        have h := ih (Nat.le_of_lt_succ lt) (Nat.le_trans (Nat.le_succ _)
          (Nat.le_trans ac (Nat.le_succ _))) sum sq (Nat.le_of_lt low)
        rw [show u+1+b+c+1 = u+b+(c+1)+1 by poly]
        exact h
      | inr lower =>
        obtain ⟨j,rfl⟩ := Nat.le.dest ac
        obtain ⟨d,e,f⟩ := stair_block (Nat.le_trans sq
          (Nat.succ_le_succ (Nat.mul_le_mul fit fit))) lower hi g
        exact ⟨_,_,_,d,two,one,Nat.le_trans two (Nat.le_add_right _ _),rfl,e,f⟩

def Covers (n l h : Nat) := ∀ T, l ≤ T → T ≤ h → HasParameters n T

def Fits (n l h b : Nat) := ∀ t, l ≤ t → t ≤ h → Good b t → HasParameters n t

theorem evenCover {n l h a : Nat} (p : 0 < a) (even : Multiple 2 a)
    (bound : 48*(h+2) < (a+2)*(a+4)*a*(a+6))
    (f : Fits n l h a) (g : Fits n l h (a+2))
    (i : Fits n l h (a+4)) (j : Fits n l h (a+6)) : Covers n l h := by
  intro T lo hi
  have next {b} (e : Multiple 2 b) : Multiple 2 (b+2) := by
    obtain ⟨q,rfl⟩ := e
    exact ⟨q+1,(Nat.mul_succ _ _).symm⟩
  have go (x : Nat) (px : 0 < x) (ux : x ≤ h+2)
      (hx : (x = T+1 ∧ Multiple 2 (T+1)) ∨ (x = T+2 ∧ ¬ Multiple 2 (T+1))) :
      HasParameters n T := by
    have test {b : Nat} (pb : 0 < b) (e : Multiple 2 b) (k : Fits n l h b) :
        HasParameters n T ∨ Multiple b x := by
      obtain ⟨q,r,eq,rlt⟩ := divide x b pb
      cases r with
      | zero => exact .inr ⟨q,eq⟩
      | succ r =>
        have nm : ¬ Multiple b x := by
          rw [eq]
          exact between (Nat.add_lt_add_left (Nat.succ_pos r) _)
            (by rw [Nat.mul_succ]; exact Nat.add_lt_add_left rlt _)
        have dec (y : Nat) : Multiple b y ∨ ¬ Multiple b y := by
          obtain ⟨v,s,ee,ss⟩ := divide y b pb
          cases s with
          | zero => exact .inl ⟨v,ee⟩
          | succ s =>
            rw [ee]
            exact .inr (between (Nat.add_lt_add_left (Nat.succ_pos s) _)
              (by rw [Nat.mul_succ]; exact Nat.add_lt_add_left ss _))
        left
        apply k T lo hi
        have force (m : ¬ Good b T) : False := by
          have u := evenMiss e m
          rcases hx with ⟨rfl,v⟩ | ⟨rfl,v⟩
          · exact nm (u.1 v)
          · exact nm (u.2 v)
        rcases dec (T+1) with v|v
        · exact False.elim (force fun z => z.1 v)
        rcases dec (T+2) with w|w
        · exact False.elim (force fun z => z.2 w)
        exact ⟨v,w⟩
    rcases test p even f with v|v
    · exact v
    rcases test (Nat.lt_of_lt_of_le p (Nat.le_add_right _ _)) (next even) g with w|w
    · exact w
    rcases test (Nat.lt_of_lt_of_le p (Nat.le_add_right a 4)) (next (next even)) i with y|y
    · exact y
    rcases test (Nat.lt_of_lt_of_le p (Nat.le_add_right a 6)) (next (next (next even))) j with z|z
    · exact z
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (four_bound p px v w y z)
      (Nat.mul_le_mul_left _ ux)) bound)
  obtain ⟨q,r,e,s⟩ := divide (T+1) 2 (by decide)
  cases r with
  | zero => exact go _ (Nat.succ_pos T) (Nat.le_trans (Nat.succ_le_succ hi) (Nat.le_succ _)) (.inl ⟨rfl,q,e⟩)
  | succ r =>
    have m : ¬ Multiple 2 (T+1) := by
      rw [e]
      exact between (Nat.add_lt_add_left (Nat.succ_pos r) _)
        (by rw [Nat.mul_succ]; exact Nat.add_lt_add_left s _)
    exact go _ (Nat.succ_pos (T+1)) (Nat.succ_le_succ (Nat.succ_le_succ hi)) (.inr ⟨rfl,m⟩)

-- The only possible misses in one period are the last two predecessors.
theorem period {n l h b q u v : Nat} (pb : 3 ≤ b) (f : Fits n l h b)
    (low : b*q ≤ l) (high : h = b*(q+1)) (eu : u+1 = h) (ev : v+2 = h)
    (hu : HasParameters n u) (hv : HasParameters n v) : Covers n l h := by
  intro t a c
  cases Nat.eq_or_lt_of_le c with
  | inl e =>
    subst t
    apply f _ a c
    rw [high]
    exact ⟨between (Nat.lt_succ_self _) (by rw [Nat.mul_succ b (q+1)]; exact Nat.add_lt_add_left (Nat.le_trans (by decide : 2 ≤ 3) pb) _),
      between (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)) (by rw [Nat.mul_succ b (q+1)]; exact Nat.add_lt_add_left pb _)⟩
  | inr e =>
    cases Nat.eq_or_lt_of_le e with
    | inl x => exact (Nat.succ.inj (eu.trans x.symm)) ▸ hu
    | inr x =>
      cases Nat.eq_or_lt_of_le x with
      | inl y => exact (Nat.succ.inj (Nat.succ.inj (ev.trans y.symm))) ▸ hv
      | inr y =>
        rw [high] at x y
        exact f t a c ⟨between (Nat.succ_le_succ (Nat.le_trans low a)) x,
          between (Nat.lt_trans (Nat.succ_le_succ (Nat.le_trans low a)) (Nat.lt_succ_self _)) y⟩

-- Polynomials in a nonnegative integer, constant coefficient first.
abbrev P := List Nat
def val (t : Nat) : P → Nat
  | [] => 0
  | a::p => a + t*val t p

def plus : P → P → P
  | [], q => q
  | p, [] => p
  | a::p,b::q => (a+b)::plus p q

def scale (a : Nat) : P → P
  | [] => []
  | b::p => (a*b)::scale a p

def times : P → P → P
  | [], _ => []
  | a::p,q => plus (scale a q) (0::times p q)

def below : P → P → Bool
  | [], _ => true
  | a::p, [] => a == 0 && below p []
  | a::p, b::q => decide (a ≤ b) && below p q

infixl:65 " +: " => plus
infixl:70 " *: " => times
infix:50 " ≤: " => below

theorem vp (t : Nat) (p q : P) : val t (p +: q) = val t p + val t q := by
  induction p generalizing q with
  | nil => exact (Nat.zero_add _).symm
  | cons a p ih =>
    cases q with
    | nil => rfl
    | cons b q =>
      change a+b+t*val t (p +: q) = a+t*val t p+(b+t*val t q)
      rw [ih]; poly

theorem vs (t a : Nat) (p : P) : val t (scale a p) = a*val t p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    change a*b+t*val t (scale a p) = a*(b+t*val t p)
    rw [ih]; poly

theorem vm (t : Nat) (p q : P) : val t (p *: q) = val t p * val t q := by
  induction p with
  | nil => exact (Nat.zero_mul _).symm
  | cons a p ih =>
    rw [times,vp,vs,val,ih,val]; poly

theorem unpack {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> cases h
  exact ⟨rfl,rfl⟩

theorem vl (t : Nat) {p q : P} (h : (p ≤: q) = true) : val t p ≤ val t q := by
  induction p generalizing q with
  | nil => exact Nat.zero_le _
  | cons a p ih =>
    cases q with
    | nil =>
      obtain ⟨u,v⟩ := unpack h
      have z : a = 0 := of_decide_eq_true u
      change a+t*val t p ≤ 0
      rw [z,Nat.zero_add]
      exact Nat.mul_le_mul_left t (ih (q:=[]) v)
    | cons b q =>
      obtain ⟨u,v⟩ := unpack h
      exact Nat.add_le_add (of_decide_eq_true u) (Nat.mul_le_mul_left t (ih v))

def sameP (p q : P) := (p ≤: q) && (q ≤: p)
theorem ve (t : Nat) {p q : P} (h : sameP p q = true) : val t p = val t q :=
  Nat.le_antisymm (vl t (unpack h).1) (vl t (unpack h).2)

structure Strip where
  a : P
  b : P
  c : P
  k : P
  w : P

def Strip.B (s : Strip) := s.b +: [3]
def Strip.L (s : Strip) := s.B *: ((s.k +: [2]) *: (s.w +: [4]))
def Strip.H (s : Strip) := s.B *: ((s.a +: [3]) *: (s.c +: [3]))
def Strip.valid (s : Strip) (n l h : P) :=
  ([3] ≤: s.b) && ([3] ≤: s.k) && (s.k ≤: s.a) && (s.a ≤: s.c) &&
  sameP (s.k +: s.w) (s.a +: s.c) && (s.a +: s.c ≤: s.k *: s.k +: [1]) &&
  sameP (s.a +: s.b +: s.c +: [1]) n && (s.L ≤: l) && (h ≤: s.H)

theorem strip (t : Nat) {s : Strip} {n l h : P} (z : s.valid n l h = true) :
    3 ≤ val t s.B ∧ ∀ T, val t l ≤ T → T ≤ val t h →
      Good (val t s.B) T ∨ val t s.H ≤ T+2 → HasParameters (val t n) T := by
  obtain ⟨z,u⟩ := unpack z
  obtain ⟨z,v⟩ := unpack z
  obtain ⟨z,w⟩ := unpack z
  obtain ⟨z,x⟩ := unpack z
  obtain ⟨z,y⟩ := unpack z
  obtain ⟨z,c⟩ := unpack z
  obtain ⟨z,a⟩ := unpack z
  obtain ⟨b,k⟩ := unpack z
  have he := ve t w
  have hs := ve t y
  have hq := vl t x
  have lo := vl t v
  have hi := vl t u
  rw [vp,vp,vp] at he
  rw [vp,vp] at hs
  rw [vp,vp,vm] at hq
  unfold Strip.L Strip.B at lo
  unfold Strip.H Strip.B at hi
  rw [vm,vm,vp,vp,vp] at lo hi
  unfold Strip.H Strip.B
  rw [vm,vm,vp,vp,vp,← he]
  exact ⟨Nat.le_add_left _ _,fun T l' h' g => fixed_interval (vl t b) (vl t k) (vl t a)
    (vl t c) hs hq T (Nat.le_trans lo l') (Nat.le_trans h' hi) g⟩

theorem fits (t : Nat) {s : Strip} {n l h b : P} (z : s.valid n l h = true)
    (e : sameP s.B b = true) : Fits (val t n) (val t l) (val t h) (val t b) := by
  rw [← ve t e]
  exact fun T a c g => (strip t z).2 T a c (.inl g)

def Span (n l h : P) := ∀ t, Covers (val t n) (val t l) (val t h)

theorem group (n l h d : P) (s u v w : Strip)
    (z : s.valid n l h = true) (y : u.valid n l h = true)
    (x : v.valid n l h = true) (r : w.valid n l h = true)
    (e : sameP s.B ([2] *: d) = true)
    (f : sameP u.B (s.B +: [2]) = true)
    (g : sameP v.B (s.B +: [4]) = true)
    (i : sameP w.B (s.B +: [6]) = true)
    (j : ([48] *: (h +: [2]) +: [1] ≤: u.B *: v.B *: s.B *: w.B) = true) :
    Span n l h := by
  intro t
  have E := ve t e
  rw [vm] at E
  have J := vl t j
  rw [vp,vm,vp,vm,vm,vm,ve t f,ve t g,ve t i,vp,vp,vp] at J
  have U := fits t y f
  have V := fits t x g
  have W := fits t r i
  rw [vp] at U V W
  exact evenCover (Nat.le_trans (by decide : 1 ≤ 3) (strip t z).1) ⟨_,E⟩ J
    (fun T a c m => (strip t z).2 T a c (.inl m)) U V W

def Point (n x : P) := ∀ t, HasParameters (val t n) (val t x)

theorem hit (n x : P) (s : Strip) (q : P) (z : s.valid n x x = true)
    (lo : (s.B *: q ≤: x) = true)
    (hi : (x +: [3] ≤: s.B *: (q +: [1])) = true) : Point n x := by
  intro t
  have a := vl t lo
  have b := vl t hi
  rw [vm] at a
  rw [vp,vm,vp] at b
  exact (strip t z).2 _ (Nat.le_refl _) (Nat.le_refl _) (.inl
    ⟨between (Nat.succ_le_succ a) (Nat.le_trans (Nat.le_succ _) b),
      between (Nat.le_trans (Nat.succ_le_succ a) (Nat.le_succ _)) b⟩)

theorem tip (n x : P) (s : Strip) (z : s.valid n x x = true)
    (e : (s.H ≤: x +: [2]) = true) : Point n x := by
  intro t
  have a := vl t e
  rw [vp] at a
  exact (strip t z).2 _ (Nat.le_refl _) (Nat.le_refl _) (.inr a)

theorem block (n l h q : P) (s : Strip) {u v : P}
    (z : s.valid n l h = true) (a : (s.B *: q ≤: l) = true)
    (b : sameP h (s.B *: (q +: [1])) = true)
    (c : sameP (u +: [1]) h = true) (d : sameP (v +: [2]) h = true)
    (f : Point n u) (g : Point n v) : Span n l h := by
  intro t
  have A := vl t a
  have B := ve t b
  have C := ve t c
  have D := ve t d
  rw [vm] at A
  rw [vm,vp] at B
  rw [vp] at C D
  exact period (strip t z).1 (fun T x y m => (strip t z).2 T x y (.inl m))
    A B C D (f t) (g t)

theorem overlap {n l h a b : P} (x : Span n l a) (y : Span n b h)
    (z : (b ≤: a +: [1]) = true) : Span n l h := by
  intro t T lo hi
  cases Nat.lt_or_ge (val t a) T with
  | inr g => exact x t T lo g
  | inl g =>
    have m := vl t z
    rw [vp] at m
    exact y t T (Nat.le_trans m g) hi
end Polycube
