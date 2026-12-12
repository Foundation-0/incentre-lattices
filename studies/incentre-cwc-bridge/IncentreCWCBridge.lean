namespace BridgeArithmetic

theorem nat_add_left_cancel {a b c : Nat} (h : a + b = a + c) : b = c := by
  induction a with
  | zero =>
      rw [Nat.zero_add, Nat.zero_add] at h
      exact h
  | succ a ih =>
      rw [Nat.succ_add, Nat.succ_add] at h
      exact ih (Nat.succ.inj h)

def posPart : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc _ => 0

def negPart : Int → Nat
  | Int.ofNat _ => 0
  | Int.negSucc n => n.succ

def Rep (x : Int) (p n : Nat) : Prop := posPart x + n = negPart x + p

theorem nat_add_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  have h2 : c + a = c + b := by
    rw [Nat.add_comm c a, Nat.add_comm c b]
    exact h
  exact nat_add_left_cancel h2

theorem nat_succ_ne_zero (n : Nat) : n.succ ≠ 0 := by
  intro h
  exact Nat.noConfusion h

theorem nat_self_eq_succ_add_self_false (k a : Nat) : k ≠ a.succ + k := by
  intro h
  have h2 : k + 0 = k + a.succ := by
    rw [Nat.add_zero]
    rw [Nat.add_comm k a.succ]
    exact h
  have h3 : 0 = a.succ := nat_add_left_cancel h2
  exact nat_succ_ne_zero a h3.symm

theorem nat_succ_add_add (c a n : Nat) : c.succ + (a + n) = (c + a).succ + n := by
  exact (Nat.add_assoc c.succ a n).symm.trans (congrArg (fun z => z + n) (Nat.succ_add c a))


theorem rep_determined {x y : Int} {p n : Nat}
    (hx : Rep x p n) (hy : Rep y p n) : x = y := by
  cases x with
  | ofNat a =>
      cases y with
      | ofNat c =>
          change a + n = 0 + p at hx
          change c + n = 0 + p at hy
          have hx2 : a + n = p := by
            rw [Nat.zero_add] at hx
            exact hx
          have hy2 : c + n = p := by
            rw [Nat.zero_add] at hy
            exact hy
          have hEq : a + n = c + n := hx2.trans hy2.symm
          have ac : a = c := nat_add_right_cancel hEq
          rw [ac]
      | negSucc c =>
          change a + n = 0 + p at hx
          change 0 + n = c.succ + p at hy
          have hx2 : a + n = p := by
            rw [Nat.zero_add] at hx
            exact hx
          have hy2 : n = c.succ + p := by
            rw [Nat.zero_add] at hy
            exact hy
          have hp : p = a + n := hx2.symm
          rw [hp] at hy2
          have hh : n = (c + a).succ + n := by
            exact hy2.trans (nat_succ_add_add c a n)
          exact False.elim (nat_self_eq_succ_add_self_false n (c+a) hh)
  | negSucc a =>
      cases y with
      | ofNat c =>
          change 0 + n = a.succ + p at hx
          change c + n = 0 + p at hy
          have hx2 : n = a.succ + p := by
            rw [Nat.zero_add] at hx
            exact hx
          have hy2 : c + n = p := by
            rw [Nat.zero_add] at hy
            exact hy
          have hp : p = c + n := hy2.symm
          rw [hp] at hx2
          have hh : n = (a + c).succ + n := by
            exact hx2.trans (nat_succ_add_add a c n)
          exact False.elim (nat_self_eq_succ_add_self_false n (a+c) hh)
      | negSucc c =>
          change 0 + n = a.succ + p at hx
          change 0 + n = c.succ + p at hy
          have hx2 : n = a.succ + p := by
            rw [Nat.zero_add] at hx
            exact hx
          have hy2 : n = c.succ + p := by
            rw [Nat.zero_add] at hy
            exact hy
          have hEq : a.succ + p = c.succ + p := hx2.symm.trans hy2
          have ac1 : a.succ = c.succ := nat_add_right_cancel hEq
          have ac : a = c := Nat.succ.inj ac1
          rw [ac]


theorem subNatNat_succ_succ (m n : Nat) :
    Int.subNatNat m.succ n.succ = Int.subNatNat m n := by
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]

theorem subNatNat_zero (m : Nat) : Int.subNatNat m 0 = Int.ofNat m := by
  unfold Int.subNatNat
  rw [Nat.zero_sub, Nat.sub_zero]

theorem subNatNat_zero_succ (n : Nat) : Int.subNatNat 0 n.succ = Int.negSucc n := by
  unfold Int.subNatNat
  rw [Nat.sub_zero]

theorem rep_cancel_succ {z : Int} {p n : Nat}
    (h : Rep z p n) : Rep z p.succ n.succ := by
  unfold Rep at h ⊢
  rw [Nat.add_succ, Nat.add_succ]
  exact congrArg Nat.succ h

theorem rep_subNatNat : ∀ m n : Nat, Rep (Int.subNatNat m n) m n := by
  intro m
  induction m with
  | zero =>
      intro n
      cases n with
      | zero =>
          unfold Rep
          rfl
      | succ n =>
          rw [subNatNat_zero_succ]
          unfold Rep posPart negPart
          rw [Nat.zero_add, Nat.add_zero]
  | succ m ih =>
      intro n
      cases n with
      | zero =>
          rw [subNatNat_zero]
          unfold Rep posPart negPart
          rw [Nat.add_zero, Nat.zero_add]
      | succ n =>
          rw [subNatNat_succ_succ]
          exact rep_cancel_succ (ih n)

theorem rep_ofNat (k : Nat) : Rep (Int.ofNat k) k 0 := by
  change k + 0 = 0 + k
  rw [Nat.add_zero, Nat.zero_add]

theorem rep_negOfNat (k : Nat) : Rep (Int.negOfNat k) 0 k := by
  cases k with
  | zero =>
      rfl
  | succ k =>
      change 0 + k.succ = k.succ + 0
      rw [Nat.zero_add, Nat.add_zero]

theorem rep_add (x y : Int) :
    Rep (x + y) (posPart x + posPart y) (negPart x + negPart y) := by
  cases x with
  | ofNat a =>
      cases y with
      | ofNat c =>
          change Rep (Int.ofNat (a + c)) (a + c) 0
          exact rep_ofNat (a+c)
      | negSucc c =>
          change Rep (Int.subNatNat a c.succ) (a + 0) (0 + c.succ)
          rw [Nat.add_zero, Nat.zero_add]
          exact rep_subNatNat a c.succ
  | negSucc a =>
      cases y with
      | ofNat c =>
          change Rep (Int.subNatNat c a.succ) (0 + c) (a.succ + 0)
          rw [Nat.zero_add, Nat.add_zero]
          exact rep_subNatNat c a.succ
      | negSucc c =>
          change Rep (Int.negSucc (a + c).succ) 0 (a.succ + c.succ)
          change 0 + (a.succ + c.succ) = (a+c).succ.succ + 0
          rw [Nat.zero_add, Nat.add_zero, Nat.succ_add, Nat.add_succ]


theorem rep_of_pair_eq {z : Int} {p n p' n' : Nat}
    (hp : p' = p) (hn : n' = n) (h : Rep z p n) : Rep z p' n' := by
  rw [hp, hn]
  exact h

theorem rep_mul (x y : Int) :
    Rep (x * y)
      (posPart x * posPart y + negPart x * negPart y)
      (posPart x * negPart y + negPart x * posPart y) := by
  cases x with
  | ofNat a =>
      cases y with
      | ofNat c =>
          change Rep (Int.ofNat (a * c))
            (a * c + 0 * 0) (a * 0 + 0 * c)
          exact rep_of_pair_eq
            (by rw [Nat.zero_mul, Nat.add_zero])
            (by rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero])
            (rep_ofNat (a*c))
      | negSucc c =>
          change Rep (Int.negOfNat (a * c.succ))
            (a * 0 + 0 * c.succ) (a * c.succ + 0 * 0)
          exact rep_of_pair_eq
            (by rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero])
            (by rw [Nat.mul_zero, Nat.add_zero])
            (rep_negOfNat (a*c.succ))
  | negSucc a =>
      cases y with
      | ofNat c =>
          change Rep (Int.negOfNat (a.succ * c))
            (0 * c + a.succ * 0) (0 * 0 + a.succ * c)
          exact rep_of_pair_eq
            (by rw [Nat.zero_mul, Nat.mul_zero, Nat.add_zero])
            (by rw [Nat.zero_mul, Nat.zero_add])
            (rep_negOfNat (a.succ*c))
      | negSucc c =>
          change Rep (Int.ofNat (a.succ * c.succ))
            (0 * 0 + a.succ * c.succ) (0 * c.succ + a.succ * 0)
          exact rep_of_pair_eq
            (by rw [Nat.zero_mul, Nat.zero_add])
            (by rw [Nat.zero_mul, Nat.mul_zero, Nat.add_zero])
            (rep_ofNat (a.succ*c.succ))


theorem rep_negSucc (q : Nat) : Rep (Int.negSucc q) 0 q.succ := by
  change 0 + q.succ = q.succ + 0
  rw [Nat.zero_add, Nat.add_zero]

theorem rep_add_common {z : Int} {p n : Nat} (h : Rep z p n) (k : Nat) :
    Rep z (p + k) (n + k) := by
  unfold Rep at h ⊢
  calc posPart z + (n + k) = (posPart z + n) + k := (Nat.add_assoc _ _ _).symm
    _ = (negPart z + p) + k := congrArg (fun q => q + k) h
    _ = negPart z + (p + k) := Nat.add_assoc _ _ _

theorem rep_add_of {x y : Int} {px nx py ny : Nat}
    (hx : Rep x px nx) (hy : Rep y py ny) :
    Rep (x + y) (px + py) (nx + ny) := by
  cases x with
  | ofNat a =>
      have hpx : px = a + nx := by
        change a + nx = 0 + px at hx
        rw [Nat.zero_add] at hx
        exact hx.symm
      cases y with
      | ofNat c =>
          have hpy : py = c + ny := by
            change c + ny = 0 + py at hy
            rw [Nat.zero_add] at hy
            exact hy.symm
          rw [hpx, hpy]
          change Rep (Int.ofNat (a+c)) ((a+nx)+(c+ny)) (nx+ny)
          change (a+c)+(nx+ny) = 0+((a+nx)+(c+ny))
          rw [Nat.zero_add]
          exact Nat.add_add_add_comm a c nx ny
      | negSucc c =>
          have hny : ny = c.succ + py := by
            change 0 + ny = c.succ + py at hy
            rw [Nat.zero_add] at hy
            exact hy
          rw [hpx, hny]
          change Rep (Int.subNatNat a c.succ) ((a+nx)+py) (nx+(c.succ+py))
          have hbase : Rep (Int.subNatNat a c.succ) (a + (nx+py)) (c.succ + (nx+py)) :=
            rep_add_common (rep_subNatNat a c.succ) (nx+py)
          exact rep_of_pair_eq (Nat.add_assoc a nx py) (Nat.add_left_comm nx c.succ py) hbase
  | negSucc a =>
      have hnx : nx = a.succ + px := by
        change 0 + nx = a.succ + px at hx
        rw [Nat.zero_add] at hx
        exact hx
      cases y with
      | ofNat c =>
          have hpy : py = c + ny := by
            change c + ny = 0 + py at hy
            rw [Nat.zero_add] at hy
            exact hy.symm
          rw [hnx, hpy]
          change Rep (Int.subNatNat c a.succ) (px+(c+ny)) ((a.succ+px)+ny)
          have hbase : Rep (Int.subNatNat c a.succ) (c + (px+ny)) (a.succ + (px+ny)) :=
            rep_add_common (rep_subNatNat c a.succ) (px+ny)
          exact rep_of_pair_eq (Nat.add_left_comm px c ny) (Nat.add_assoc a.succ px ny) hbase
      | negSucc c =>
          have hny : ny = c.succ + py := by
            change 0 + ny = c.succ + py at hy
            rw [Nat.zero_add] at hy
            exact hy
          rw [hnx, hny]
          change Rep (Int.negSucc (a+c).succ) (px+py) ((a.succ+px)+(c.succ+py))
          have hsucc : a.succ + c.succ = (a+c).succ.succ := by
            rw [Nat.succ_add, Nat.add_succ]
          have hn0 : Rep (Int.negSucc (a+c).succ) 0 (a.succ+c.succ) := by
            exact rep_of_pair_eq rfl hsucc (rep_negSucc (a+c).succ)
          have hbase : Rep (Int.negSucc (a+c).succ) (0+(px+py)) ((a.succ+c.succ)+(px+py)) :=
            rep_add_common hn0 (px+py)
          exact rep_of_pair_eq (Nat.zero_add (px+py)).symm (Nat.add_add_add_comm a.succ c.succ px py).symm hbase


theorem nat_add_mul2 (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a+b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_ac_wz (ac w u z : Nat) :
    ac + ((w + z) + (u + z)) = ((ac + w) + (u + z)) + z := by
  calc
    ac + ((w + z) + (u + z))
        = ac + (w + (z + (u + z))) := congrArg (fun q => ac + q) (Nat.add_assoc w z (u+z))
    _ = ac + (w + (u + (z + z))) := congrArg (fun q => ac + (w + q)) (Nat.add_left_comm z u z)
    _ = ((ac + w) + (u + z)) + z := by
          rw [← Nat.add_assoc ac w (u+(z+z))]
          rw [← Nat.add_assoc (ac+w) u (z+z)]
          rw [← Nat.add_assoc ((ac+w)+u) z z]
          rw [← Nat.add_assoc (ac+w) u z]

theorem nat_ac_wz_mirror (ac w u z : Nat) :
    ac + ((u + z) + (w + z)) = z + ((ac + w) + (u + z)) := by
  calc
    ac + ((u + z) + (w + z)) = ac + ((w + z) + (u + z)) :=
      congrArg (fun q => ac + q) (Nat.add_comm (u+z) (w+z))
    _ = ((ac + w) + (u + z)) + z := nat_ac_wz ac w u z
    _ = z + ((ac + w) + (u + z)) := Nat.add_comm _ _

theorem nat_mul_rep_pos (a c nx ny : Nat) :
    a*c + ((a+nx)*ny + nx*(c+ny)) = (a+nx)*(c+ny) + nx*ny := by
  rw [nat_add_mul2 a nx ny, Nat.mul_add nx c ny]
  rw [nat_add_mul2 a nx (c+ny), Nat.mul_add a c ny, Nat.mul_add nx c ny]
  exact nat_ac_wz (a*c) (a*ny) (nx*c) (nx*ny)

theorem nat_mul_rep_neg (biga c px ny : Nat) :
    biga*c + (px*(c+ny) + (biga+px)*ny) = px*ny + (biga+px)*(c+ny) := by
  rw [Nat.mul_add px c ny, nat_add_mul2 biga px ny]
  rw [nat_add_mul2 biga px (c+ny), Nat.mul_add biga c ny, Nat.mul_add px c ny]
  exact nat_ac_wz_mirror (biga*c) (biga*ny) (px*c) (px*ny)

theorem rep_mul_of {x y : Int} {px nx py ny : Nat}
    (hx : Rep x px nx) (hy : Rep y py ny) :
    Rep (x * y) (px*py + nx*ny) (px*ny + nx*py) := by
  cases x with
  | ofNat a =>
      have hpx : px = a + nx := by
        change a + nx = 0 + px at hx
        rw [Nat.zero_add] at hx
        exact hx.symm
      cases y with
      | ofNat c =>
          have hpy : py = c + ny := by
            change c + ny = 0 + py at hy
            rw [Nat.zero_add] at hy
            exact hy.symm
          rw [hpx, hpy]
          change Rep (Int.ofNat (a*c)) ((a+nx)*(c+ny)+nx*ny) ((a+nx)*ny+nx*(c+ny))
          have hbase : Rep (Int.ofNat (a*c))
              (a*c + ((a+nx)*ny+nx*(c+ny))) (0 + ((a+nx)*ny+nx*(c+ny))) :=
            rep_add_common (rep_ofNat (a*c)) ((a+nx)*ny+nx*(c+ny))
          exact rep_of_pair_eq (nat_mul_rep_pos a c nx ny).symm
            (Nat.zero_add _).symm hbase
      | negSucc c =>
          have hny : ny = c.succ + py := by
            change 0 + ny = c.succ + py at hy
            rw [Nat.zero_add] at hy
            exact hy
          rw [hpx, hny]
          change Rep (Int.negOfNat (a*c.succ)) ((a+nx)*py+nx*(c.succ+py)) ((a+nx)*(c.succ+py)+nx*py)
          have hbase : Rep (Int.negOfNat (a*c.succ))
              (0 + ((a+nx)*py+nx*(c.succ+py))) (a*c.succ + ((a+nx)*py+nx*(c.succ+py))) :=
            rep_add_common (rep_negOfNat (a*c.succ)) ((a+nx)*py+nx*(c.succ+py))
          exact rep_of_pair_eq (Nat.zero_add _).symm (nat_mul_rep_pos a c.succ nx py).symm hbase
  | negSucc a =>
      have hnx : nx = a.succ + px := by
        change 0 + nx = a.succ + px at hx
        rw [Nat.zero_add] at hx
        exact hx
      cases y with
      | ofNat c =>
          have hpy : py = c + ny := by
            change c + ny = 0 + py at hy
            rw [Nat.zero_add] at hy
            exact hy.symm
          rw [hnx, hpy]
          change Rep (Int.negOfNat (a.succ*c)) (px*(c+ny)+(a.succ+px)*ny) (px*ny+(a.succ+px)*(c+ny))
          have hbase : Rep (Int.negOfNat (a.succ*c))
              (0 + (px*(c+ny)+(a.succ+px)*ny)) (a.succ*c + (px*(c+ny)+(a.succ+px)*ny)) :=
            rep_add_common (rep_negOfNat (a.succ*c)) (px*(c+ny)+(a.succ+px)*ny)
          exact rep_of_pair_eq (Nat.zero_add _).symm (nat_mul_rep_neg a.succ c px ny).symm hbase
      | negSucc c =>
          have hny : ny = c.succ + py := by
            change 0 + ny = c.succ + py at hy
            rw [Nat.zero_add] at hy
            exact hy
          rw [hnx, hny]
          change Rep (Int.ofNat (a.succ*c.succ)) (px*py+(a.succ+px)*(c.succ+py)) (px*(c.succ+py)+(a.succ+px)*py)
          have hbase : Rep (Int.ofNat (a.succ*c.succ))
              (a.succ*c.succ + (px*(c.succ+py)+(a.succ+px)*py)) (0 + (px*(c.succ+py)+(a.succ+px)*py)) :=
            rep_add_common (rep_ofNat (a.succ*c.succ)) (px*(c.succ+py)+(a.succ+px)*py)
          exact rep_of_pair_eq (nat_mul_rep_neg a.succ c.succ px py).symm
            (Nat.zero_add _).symm hbase


theorem rep_self (x : Int) : Rep x (posPart x) (negPart x) := by
  unfold Rep
  exact Nat.add_comm _ _

theorem int_add_comm_af (x y : Int) : x + y = y + x := by
  have hl := rep_add_of (rep_self x) (rep_self y)
  have hr0 := rep_add_of (rep_self y) (rep_self x)
  have hr := rep_of_pair_eq (Nat.add_comm (posPart x) (posPart y))
    (Nat.add_comm (negPart x) (negPart y)) hr0
  exact rep_determined hl hr

theorem int_add_assoc_af (x y z : Int) : (x + y) + z = x + (y + z) := by
  have hx := rep_self x
  have hy := rep_self y
  have hz := rep_self z
  have hl := rep_add_of (rep_add_of hx hy) hz
  have hr0 := rep_add_of hx (rep_add_of hy hz)
  have hr := rep_of_pair_eq (Nat.add_assoc (posPart x) (posPart y) (posPart z))
    (Nat.add_assoc (negPart x) (negPart y) (negPart z)) hr0
  exact rep_determined hl hr

theorem int_mul_comm_af (x y : Int) : x * y = y * x := by
  have hl := rep_mul_of (rep_self x) (rep_self y)
  have hr0 := rep_mul_of (rep_self y) (rep_self x)
  have hp : posPart x * posPart y + negPart x * negPart y =
      posPart y * posPart x + negPart y * negPart x := by
    rw [Nat.mul_comm (posPart x) (posPart y), Nat.mul_comm (negPart x) (negPart y)]
  have hn : posPart x * negPart y + negPart x * posPart y =
      posPart y * negPart x + negPart y * posPart x := by
    calc posPart x * negPart y + negPart x * posPart y
        = negPart x * posPart y + posPart x * negPart y := Nat.add_comm _ _
      _ = posPart y * negPart x + posPart x * negPart y :=
            congrArg (fun q => q + posPart x * negPart y) (Nat.mul_comm (negPart x) (posPart y))
      _ = posPart y * negPart x + negPart y * posPart x :=
            congrArg (fun q => posPart y * negPart x + q) (Nat.mul_comm (posPart x) (negPart y))
  have hr := rep_of_pair_eq hp hn hr0
  exact rep_determined hl hr


theorem nat_mul_assoc2 (a b c : Nat) : a * (b * c) = (a * b) * c := by
  induction c with
  | zero => rfl
  | succ c ih =>
      rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem nat_add4_swap (a b c d : Nat) :
    (a+b)+(c+d) = (a+c)+(d+b) := by
  calc (a+b)+(c+d) = (a+c)+(b+d) := Nat.add_add_add_comm a b c d
    _ = (a+c)+(d+b) := congrArg (fun q => (a+c)+q) (Nat.add_comm b d)

theorem nat_mul_assoc_rep_p (xp xn yp yn zp zn : Nat) :
    xp*(yp*zp+yn*zn)+xn*(yp*zn+yn*zp)
      = (xp*yp+xn*yn)*zp + (xp*yn+xn*yp)*zn := by
  rw [Nat.mul_add xp (yp*zp) (yn*zn), Nat.mul_add xn (yp*zn) (yn*zp)]
  rw [nat_mul_assoc2 xp yp zp, nat_mul_assoc2 xp yn zn,
      nat_mul_assoc2 xn yp zn, nat_mul_assoc2 xn yn zp]
  rw [nat_add_mul2 (xp*yp) (xn*yn) zp, nat_add_mul2 (xp*yn) (xn*yp) zn]
  exact (nat_add4_swap (xp*yp*zp) (xn*yn*zp) (xp*yn*zn) (xn*yp*zn)).symm

theorem nat_mul_assoc_rep_n (xp xn yp yn zp zn : Nat) :
    xp*(yp*zn+yn*zp)+xn*(yp*zp+yn*zn)
      = (xp*yp+xn*yn)*zn + (xp*yn+xn*yp)*zp := by
  rw [Nat.mul_add xp (yp*zn) (yn*zp), Nat.mul_add xn (yp*zp) (yn*zn)]
  rw [nat_mul_assoc2 xp yp zn, nat_mul_assoc2 xp yn zp,
      nat_mul_assoc2 xn yp zp, nat_mul_assoc2 xn yn zn]
  rw [nat_add_mul2 (xp*yp) (xn*yn) zn, nat_add_mul2 (xp*yn) (xn*yp) zp]
  exact (nat_add4_swap (xp*yp*zn) (xn*yn*zn) (xp*yn*zp) (xn*yp*zp)).symm

theorem nat_mul_add_rep_p (xp xn yp yn zp zn : Nat) :
    xp*(yp+zp)+xn*(yn+zn) = (xp*yp+xn*yn)+(xp*zp+xn*zn) := by
  rw [Nat.mul_add xp yp zp, Nat.mul_add xn yn zn]
  exact Nat.add_add_add_comm (xp*yp) (xp*zp) (xn*yn) (xn*zn)

theorem nat_mul_add_rep_n (xp xn yp yn zp zn : Nat) :
    xp*(yn+zn)+xn*(yp+zp) = (xp*yn+xn*yp)+(xp*zn+xn*zp) := by
  rw [Nat.mul_add xp yn zn, Nat.mul_add xn yp zp]
  exact Nat.add_add_add_comm (xp*yn) (xp*zn) (xn*yp) (xn*zp)

theorem int_mul_assoc_af (x y z : Int) : (x * y) * z = x * (y * z) := by
  have hx := rep_self x
  have hy := rep_self y
  have hz := rep_self z
  have hl := rep_mul_of (rep_mul_of hx hy) hz
  have hr0 := rep_mul_of hx (rep_mul_of hy hz)
  have hr := rep_of_pair_eq
    (nat_mul_assoc_rep_p (posPart x) (negPart x) (posPart y) (negPart y) (posPart z) (negPart z)).symm
    (nat_mul_assoc_rep_n (posPart x) (negPart x) (posPart y) (negPart y) (posPart z) (negPart z)).symm
    hr0
  exact rep_determined hl hr

theorem int_mul_add_af (x y z : Int) : x * (y + z) = x * y + x * z := by
  have hx := rep_self x
  have hy := rep_self y
  have hz := rep_self z
  have hl := rep_mul_of hx (rep_add_of hy hz)
  have hr0 := rep_add_of (rep_mul_of hx hy) (rep_mul_of hx hz)
  have hr := rep_of_pair_eq
    (nat_mul_add_rep_p (posPart x) (negPart x) (posPart y) (negPart y) (posPart z) (negPart z))
    (nat_mul_add_rep_n (posPart x) (negPart x) (posPart y) (negPart y) (posPart z) (negPart z))
    hr0
  exact rep_determined hl hr


theorem rep_neg_of {x : Int} {p n : Nat} (hx : Rep x p n) : Rep (-x) n p := by
  cases x with
  | ofNat a =>
      have hp : p = a + n := by
        change a + n = 0 + p at hx
        rw [Nat.zero_add] at hx
        exact hx.symm
      rw [hp]
      change Rep (Int.negOfNat a) n (a+n)
      have hbase : Rep (Int.negOfNat a) (0+n) (a+n) :=
        rep_add_common (rep_negOfNat a) n
      exact rep_of_pair_eq (Nat.zero_add n).symm rfl hbase
  | negSucc a =>
      have hn : n = a.succ + p := by
        change 0 + n = a.succ + p at hx
        rw [Nat.zero_add] at hx
        exact hx
      rw [hn]
      change Rep (Int.ofNat a.succ) (a.succ+p) p
      have hbase : Rep (Int.ofNat a.succ) (a.succ+p) (0+p) :=
        rep_add_common (rep_ofNat a.succ) p
      exact rep_of_pair_eq rfl (Nat.zero_add p).symm hbase

theorem rep_same_eq_zero {z : Int} {k : Nat} (hz : Rep z k k) : z = 0 := by
  have hbase : Rep (Int.ofNat 0) (0+k) (0+k) := rep_add_common (rep_ofNat 0) k
  have h0 : Rep 0 k k := rep_of_pair_eq (Nat.zero_add k).symm (Nat.zero_add k).symm hbase
  exact rep_determined hz h0

theorem int_add_zero_af (x : Int) : x + 0 = x := by
  have h0 := rep_add_of (rep_self x) (rep_self (0:Int))
  have h := rep_of_pair_eq (Nat.add_zero (posPart x)).symm (Nat.add_zero (negPart x)).symm h0
  exact rep_determined h (rep_self x)

theorem int_zero_add_af (x : Int) : 0 + x = x := by
  rw [int_add_comm_af]
  exact int_add_zero_af x

theorem int_mul_one_af (x : Int) : x * 1 = x := by
  have h0 := rep_mul_of (rep_self x) (rep_self (1:Int))
  have hp : posPart x * 1 + negPart x * 0 = posPart x := by
    rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  have hn : posPart x * 0 + negPart x * 1 = negPart x := by
    rw [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
  have h := rep_of_pair_eq hp.symm hn.symm h0
  exact rep_determined h (rep_self x)

theorem int_one_mul_af (x : Int) : 1 * x = x := by
  rw [int_mul_comm_af]
  exact int_mul_one_af x

theorem int_mul_zero_af (x : Int) : x * 0 = 0 := by
  have h0 := rep_mul_of (rep_self x) (rep_self (0:Int))
  have hp : posPart x * 0 + negPart x * 0 = 0 := by
    rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero]
  have hn : posPart x * 0 + negPart x * 0 = 0 := by
    rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero]
  have h := rep_of_pair_eq hp hn h0
  exact rep_determined h (rep_ofNat 0)

theorem int_zero_mul_af (x : Int) : 0 * x = 0 := by
  rw [int_mul_comm_af]
  exact int_mul_zero_af x

theorem int_neg_add_cancel_af (x : Int) : (-x) + x = 0 := by
  have h0 := rep_add_of (rep_neg_of (rep_self x)) (rep_self x)
  have h := rep_of_pair_eq rfl (Nat.add_comm (posPart x) (negPart x)).symm h0
  exact rep_same_eq_zero h

theorem int_add_neg_cancel_af (x : Int) : x + (-x) = 0 := by
  rw [int_add_comm_af]
  exact int_neg_add_cancel_af x

theorem int_add_mul_af (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [int_mul_comm_af (x+y) z, int_mul_add_af z x y, int_mul_comm_af z x, int_mul_comm_af z y]

theorem int_neg_mul_af (x y : Int) : (-x) * y = -(x*y) := by
  have hl0 := rep_mul_of (rep_neg_of (rep_self x)) (rep_self y)
  have hr00 := rep_neg_of (rep_mul_of (rep_self x) (rep_self y))
  have hp : posPart x * negPart y + negPart x * posPart y =
      negPart x * posPart y + posPart x * negPart y := Nat.add_comm _ _
  have hn : posPart x * posPart y + negPart x * negPart y =
      negPart x * negPart y + posPart x * posPart y := Nat.add_comm _ _
  have hl := rep_of_pair_eq hp hn hl0
  exact rep_determined hl hr00

theorem int_mul_neg_af (x y : Int) : x * (-y) = -(x*y) := by
  rw [int_mul_comm_af x (-y), int_neg_mul_af y x, int_mul_comm_af y x]

theorem int_neg_neg_af (x : Int) : -(-x) = x := by
  cases x with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ n => rfl
  | negSucc n => rfl


theorem int_add_left_comm_af (a b c : Int) : a + (b + c) = b + (a + c) := by
  calc a + (b + c) = (a + b) + c := (int_add_assoc_af a b c).symm
    _ = (b + a) + c := congrArg (fun q => q + c) (int_add_comm_af a b)
    _ = b + (a + c) := int_add_assoc_af b a c

theorem int_add_right_comm_af (a b c : Int) : (a + b) + c = (a + c) + b := by
  calc (a + b) + c = a + (b + c) := int_add_assoc_af a b c
    _ = a + (c + b) := congrArg (fun q => a + q) (int_add_comm_af b c)
    _ = (a + c) + b := (int_add_assoc_af a c b).symm

theorem int_add_add_add_comm_af (a b c d : Int) : (a+b)+(c+d) = (a+c)+(b+d) := by
  calc (a+b)+(c+d) = a+(b+(c+d)) := int_add_assoc_af a b (c+d)
    _ = a+(c+(b+d)) := congrArg (fun q => a+q) (int_add_left_comm_af b c d)
    _ = (a+c)+(b+d) := (int_add_assoc_af a c (b+d)).symm

theorem int_mul_left_comm_af (a b c : Int) : a * (b * c) = b * (a * c) := by
  calc a * (b * c) = (a * b) * c := (int_mul_assoc_af a b c).symm
    _ = (b * a) * c := congrArg (fun q => q * c) (int_mul_comm_af a b)
    _ = b * (a * c) := int_mul_assoc_af b a c

theorem int_mul_right_comm_af (a b c : Int) : (a * b) * c = (a * c) * b := by
  calc (a * b) * c = a * (b * c) := int_mul_assoc_af a b c
    _ = a * (c * b) := congrArg (fun q => a * q) (int_mul_comm_af b c)
    _ = (a * c) * b := (int_mul_assoc_af a c b).symm

theorem int_mul_mul_mul_comm_af (a b c d : Int) : (a*b)*(c*d) = (a*c)*(b*d) := by
  calc (a*b)*(c*d) = a*(b*(c*d)) := int_mul_assoc_af a b (c*d)
    _ = a*(c*(b*d)) := congrArg (fun q => a*q) (int_mul_left_comm_af b c d)
    _ = (a*c)*(b*d) := (int_mul_assoc_af a c (b*d)).symm


theorem int_add4_pair_swap (a b c d : Int) : (a+d)+(b+c) = (a+b)+(c+d) := by
  calc (a+d)+(b+c) = (a+b)+(d+c) := int_add_add_add_comm_af a d b c
    _ = (a+b)+(c+d) := congrArg (fun q => (a+b)+q) (int_add_comm_af d c)


theorem int_neg_add_af (x y : Int) : -(x+y) = (-x) + (-y) := by
  have hl := rep_neg_of (rep_add_of (rep_self x) (rep_self y))
  have hr := rep_add_of (rep_neg_of (rep_self x)) (rep_neg_of (rep_self y))
  exact rep_determined hl hr

end BridgeArithmetic

open BridgeArithmetic

structure ZSqrt2 where
  a : Int
  b : Int

namespace ZSqrt2

def zero : ZSqrt2 := ⟨0,0⟩
def one : ZSqrt2 := ⟨1,0⟩
def sqrt2 : ZSqrt2 := ⟨0,1⟩
def ofInt (i : Int) : ZSqrt2 := ⟨i,0⟩
def ofNat (n : Nat) : ZSqrt2 := ofInt (.ofNat n)
def neg (x : ZSqrt2) : ZSqrt2 := ⟨-x.a,-x.b⟩
def add (x y : ZSqrt2) : ZSqrt2 := ⟨x.a+y.a,x.b+y.b⟩
def sub (x y : ZSqrt2) := add x (neg y)
def mul (x y : ZSqrt2) : ZSqrt2 := ⟨x.a*y.a+2*x.b*y.b,x.a*y.b+x.b*y.a⟩
def sq (x : ZSqrt2) := mul x x
def conj (x : ZSqrt2) : ZSqrt2 := ⟨x.a,-x.b⟩
def galoisNorm (x : ZSqrt2) := x.a*x.a-2*x.b*x.b
def Nonneg (x : ZSqrt2) : Prop := (0 ≤ x.a ∧ 0 ≤ x.b) ∨ (0 ≤ x.a ∧ x.b < 0 ∧ 2*x.b*x.b ≤ x.a*x.a) ∨ (x.a < 0 ∧ 0 ≤ x.b ∧ x.a*x.a ≤ 2*x.b*x.b)
def Le (x y : ZSqrt2) := Nonneg (sub y x)

theorem ext {x y : ZSqrt2} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x
  cases y
  cases ha
  cases hb
  rfl

theorem add_comm (x y : ZSqrt2) : add x y = add y x := by
  apply ext
  · exact int_add_comm_af x.a y.a
  · exact int_add_comm_af x.b y.b


theorem mul_comm (x y : ZSqrt2) : mul x y = mul y x := by
  apply ext
  · change x.a*y.a+2*x.b*y.b = y.a*x.a+2*y.b*x.b
    rw [int_mul_comm_af x.a y.a, int_mul_right_comm_af 2 x.b y.b]
  · change x.a*y.b+x.b*y.a = y.a*x.b+y.b*x.a
    rw [int_mul_comm_af x.b y.a, int_add_comm_af, int_mul_comm_af x.a y.b]


theorem mul_add (x y z : ZSqrt2) : mul x (add y z) = add (mul x y) (mul x z) := by
  apply ext
  · change x.a*(y.a+z.a)+2*x.b*(y.b+z.b) =
      (x.a*y.a+2*x.b*y.b)+(x.a*z.a+2*x.b*z.b)
    rw [int_mul_add_af x.a y.a z.a, int_mul_add_af (2*x.b) y.b z.b]
    exact int_add_add_add_comm_af (x.a*y.a) (x.a*z.a) (2*x.b*y.b) (2*x.b*z.b)
  · change x.a*(y.b+z.b)+x.b*(y.a+z.a) =
      (x.a*y.b+x.b*y.a)+(x.a*z.b+x.b*z.a)
    rw [int_mul_add_af x.a y.b z.b, int_mul_add_af x.b y.a z.a]
    exact int_add_add_add_comm_af (x.a*y.b) (x.a*z.b) (x.b*y.a) (x.b*z.a)

theorem mul_assoc (x y z : ZSqrt2) : mul (mul x y) z = mul x (mul y z) := by
  apply ext
  · change (x.a*y.a+2*x.b*y.b)*z.a + 2*(x.a*y.b+x.b*y.a)*z.b =
      x.a*(y.a*z.a+2*y.b*z.b) + 2*x.b*(y.a*z.b+y.b*z.a)
    rw [int_add_mul_af (x.a*y.a) (2*x.b*y.b) z.a]
    rw [int_mul_assoc_af x.a y.a z.a]
    rw [int_mul_assoc_af (2*x.b) y.b z.a]
    rw [int_mul_assoc_af 2 x.b (y.b*z.a)]
    rw [int_mul_assoc_af 2 (x.a*y.b+x.b*y.a) z.b]
    rw [int_add_mul_af (x.a*y.b) (x.b*y.a) z.b]
    rw [int_mul_add_af 2 ((x.a*y.b)*z.b) ((x.b*y.a)*z.b)]
    rw [int_mul_assoc_af x.a y.b z.b]
    rw [int_mul_assoc_af x.b y.a z.b]
    rw [int_mul_add_af x.a (y.a*z.a) (2*y.b*z.b)]
    rw [int_mul_assoc_af 2 y.b z.b]
    rw [int_mul_left_comm_af x.a 2 (y.b*z.b)]
    rw [int_mul_assoc_af 2 x.b (y.a*z.b+y.b*z.a)]
    rw [int_mul_add_af x.b (y.a*z.b) (y.b*z.a)]
    rw [int_mul_add_af 2 (x.b*(y.a*z.b)) (x.b*(y.b*z.a))]
    exact int_add4_pair_swap (x.a*(y.a*z.a)) (2*(x.a*(y.b*z.b))) (2*(x.b*(y.a*z.b))) (2*(x.b*(y.b*z.a)))
  · change (x.a*y.a+2*x.b*y.b)*z.b + (x.a*y.b+x.b*y.a)*z.a =
      x.a*(y.a*z.b+y.b*z.a) + x.b*(y.a*z.a+2*y.b*z.b)
    rw [int_add_mul_af (x.a*y.a) (2*x.b*y.b) z.b]
    rw [int_add_mul_af (x.a*y.b) (x.b*y.a) z.a]
    rw [int_mul_assoc_af x.a y.a z.b]
    rw [int_mul_assoc_af (2*x.b) y.b z.b]
    rw [int_mul_assoc_af 2 x.b (y.b*z.b)]
    rw [int_mul_assoc_af x.a y.b z.a]
    rw [int_mul_assoc_af x.b y.a z.a]
    rw [int_mul_add_af x.a (y.a*z.b) (y.b*z.a)]
    rw [int_mul_add_af x.b (y.a*z.a) (2*y.b*z.b)]
    rw [int_mul_assoc_af 2 y.b z.b]
    rw [int_mul_left_comm_af x.b 2 (y.b*z.b)]
    exact int_add4_pair_swap (x.a*(y.a*z.b)) (x.a*(y.b*z.a)) (x.b*(y.a*z.a)) (2*(x.b*(y.b*z.b)))

theorem add_assoc (x y z : ZSqrt2) : add (add x y) z = add x (add y z) := by
  apply ext
  · exact int_add_assoc_af x.a y.a z.a
  · exact int_add_assoc_af x.b y.b z.b



theorem add_zero (x : ZSqrt2) : add x zero = x := by
  apply ext
  · exact int_add_zero_af x.a
  · exact int_add_zero_af x.b

theorem zero_add (x : ZSqrt2) : add zero x = x := by
  rw [add_comm]
  exact add_zero x

theorem mul_zero (x : ZSqrt2) : mul x zero = zero := by
  apply ext
  · change x.a*0+2*x.b*0 = 0
    rw [int_mul_zero_af x.a, int_mul_zero_af (2*x.b), int_add_zero_af]
  · change x.a*0+x.b*0 = 0
    rw [int_mul_zero_af x.a, int_mul_zero_af x.b, int_add_zero_af]

theorem neg_add (x y : ZSqrt2) : neg (add x y) = add (neg x) (neg y) := by
  apply ext
  · exact int_neg_add_af x.a y.a
  · exact int_neg_add_af x.b y.b

theorem mul_neg (x y : ZSqrt2) : mul x (neg y) = neg (mul x y) := by
  apply ext
  · change x.a*(-y.a)+2*x.b*(-y.b) = -(x.a*y.a+2*x.b*y.b)
    rw [int_mul_neg_af x.a y.a, int_mul_neg_af (2*x.b) y.b, int_neg_add_af]
  · change x.a*(-y.b)+x.b*(-y.a) = -(x.a*y.b+x.b*y.a)
    rw [int_mul_neg_af x.a y.b, int_mul_neg_af x.b y.a, int_neg_add_af]

theorem mul_sub (x y z : ZSqrt2) : mul x (sub y z) = sub (mul x y) (mul x z) := by
  change mul x (add y (neg z)) = add (mul x y) (neg (mul x z))
  rw [mul_add, mul_neg]

theorem sq_mul (x y : ZSqrt2) : sq (mul x y) = mul (sq x) (sq y) := by
  calc sq (mul x y) = mul x (mul y (mul x y)) := mul_assoc x y (mul x y)
    _ = mul x (mul (mul x y) y) := congrArg (fun q => mul x q) (mul_comm y (mul x y))
    _ = mul x (mul x (mul y y)) := congrArg (fun q => mul x q) (mul_assoc x y y)
    _ = mul (mul x x) (mul y y) := (mul_assoc x x (mul y y)).symm

theorem scale_sub_sq (α x y : ZSqrt2) :
    sq (sub (mul α x) (mul α y)) = mul (sq α) (sq (sub x y)) := by
  rw [← mul_sub α x y]
  exact sq_mul α (sub x y)


def silverR : ZSqrt2 := ⟨-1,1⟩
def silverC : ZSqrt2 := ⟨2,-1⟩
def silverPhi : ZSqrt2 := ⟨1,1⟩
theorem silverR_mul_silverPhi : mul silverR silverPhi = one := rfl
theorem silverR_add_silverC : add silverR silverC = one := rfl
theorem sqrt2_mul_silverR : mul sqrt2 silverR = silverC := rfl
theorem silverC_sq_eq_two_silverR_sq : sq silverC = mul (ofNat 2) (sq silverR) := rfl
theorem silverC_add_silverR : add silverC silverR = one := rfl
theorem silverC_eq_sqrt2_mul_silverR : silverC = mul sqrt2 silverR := rfl
theorem silverR_sq : sq silverR = ⟨3,-2⟩ := rfl
theorem silverC_sq : sq silverC = ⟨6,-4⟩ := rfl
theorem silver_shell_value : mul (ofNat 6) (sq silverR) = ⟨18,-12⟩ := rfl
theorem silver_packing_clearance : mul (ofNat 4) (sq silverC) = mul (ofNat 8) (sq silverR) := rfl
theorem silver_shell_nonneg : Nonneg (mul (ofNat 6) (sq silverR)) := by
  unfold Nonneg
  decide

-- The sign of the conjugate norm identifies the dominant coordinate.
-- In the real-dominant cone it is a that must be nonnegative, in the
-- other cone it is b. All magnitude comparisons below are on naturals.
abbrev NN := Int.NonNeg
def mag (a : Int) := a.natAbs * a.natAbs

theorem natSwap (a b c d : Nat) : (a*b)*(c*d) = (a*c)*(b*d) := by
  rw [← nat_mul_assoc2 a b (c*d), nat_mul_assoc2 b c d, Nat.mul_comm b c,
    ← nat_mul_assoc2 c b d, nat_mul_assoc2 a c (b*d)]

theorem magProduct (a b : Int) : mag (a*b) = mag a * mag b := by
  have hn (n : Nat) : (Int.negOfNat n).natAbs = n := by cases n <;> rfl
  have hab : (a*b).natAbs = a.natAbs * b.natAbs := by
    cases a <;> cases b <;> first | rfl | exact hn _
  unfold mag
  rw [hab, natSwap]

theorem absNeg (a : Int) : (-a).natAbs = a.natAbs := by
  cases a with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

theorem magNeg (a : Int) : mag (-a) = mag a := by unfold mag; rw [absNeg]
theorem castSq (a : Int) : a*a = Int.ofNat (mag a) := by cases a <;> rfl
theorem castDoubleSq (a : Int) : 2*a*a = Int.ofNat (2*mag a) := by
  rw [int_mul_assoc_af, castSq]; rfl

theorem zeroLeNN (a : Int) : 0 ≤ a ↔ NN a := by
  change Int.NonNeg (a + 0) ↔ Int.NonNeg a
  rw [int_add_zero_af]

theorem diffOffset (a b : Int) : a + (b + -a) = b := by
  rw [int_add_left_comm_af, int_add_neg_cancel_af, int_add_zero_af]

theorem leIntro {a b : Int} (n : Nat) (h : b = a + Int.ofNat n) : a ≤ b := by
  change Int.NonNeg (b + -a)
  rw [h, int_add_right_comm_af, int_add_neg_cancel_af, int_zero_add_af]
  exact .mk _

theorem offNat {m n : Nat} (h : m ≤ n) : ∃ k, n = m+k := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih => obtain ⟨k,e⟩ := ih; exact ⟨k+1,congrArg Nat.succ e⟩

theorem witnessNN {z : Int} (h : NN z) : ∃ k, z = Int.ofNat k := by
  cases h with | mk k => exact ⟨k,rfl⟩

theorem cmpCast (m n : Nat) : Int.ofNat m ≤ Int.ofNat n ↔ m ≤ n := by
  constructor
  · intro h
    obtain ⟨k,e⟩ := witnessNN h
    have eq := diffOffset (.ofNat m) (.ofNat n)
    change Int.ofNat n + -Int.ofNat m = Int.ofNat k at e
    rw [e] at eq
    exact (Int.ofNat.inj eq) ▸ Nat.le_add_right m k
  · intro h
    obtain ⟨k,e⟩ := offNat h
    exact leIntro k (congrArg Int.ofNat e)

theorem nnSign (a : Int) : NN a ∨ NN (-a) := by
  cases a with
  | ofNat n => exact .inl (.mk _)
  | negSucc n => exact .inr (.mk _)

theorem zeroSign (a : Int) : NN a ∨ a < 0 := by
  cases a with
  | ofNat n => exact .inl (.mk _)
  | negSucc n =>
    apply Or.inr
    apply leIntro n
    change 0 = (-(Int.ofNat (n+1)) + 1) + Int.ofNat n
    rw [int_add_assoc_af, show (1:Int) + Int.ofNat n = Int.ofNat (n+1) from
      congrArg Int.ofNat (Nat.one_add n), int_neg_add_cancel_af]

theorem nnAdd {a b : Int} (ha : NN a) (hb : NN b) : NN (a+b) := by
  cases ha; cases hb; exact .mk _
theorem nnMul {a b : Int} (ha : NN a) (hb : NN b) : NN (a*b) := by
  cases ha; cases hb; exact .mk _
theorem negProd (a b : Int) : (-a)*(-b) = a*b := by
  rw [int_neg_mul_af, int_mul_neg_af, int_neg_neg_af]

theorem ofIntProduct (a b : Int) : mul (ofInt a) (ofInt b) = ofInt (a*b) := by
  apply ext
  · change a*b+2*0*0 = a*b; exact int_add_zero_af _
  · change a*0+0*b = 0; rw [int_mul_zero_af, int_zero_mul_af]; rfl

theorem conjProduct (x y : ZSqrt2) : conj (mul x y) = mul (conj x) (conj y) := by
  apply ext
  · change _ = x.a*y.a+2*(-x.b)*(-y.b)
    rw [int_mul_neg_af 2 x.b, negProd]; rfl
  · change -(x.a*y.b+x.b*y.a) = x.a*(-y.b)+(-x.b)*y.a
    rw [int_neg_add_af, int_mul_neg_af, int_neg_mul_af]

theorem timesConj (x : ZSqrt2) : mul x (conj x) = ofInt (galoisNorm x) := by
  apply ext
  · change x.a*x.a+2*x.b*(-x.b) = _; rw [int_mul_neg_af]; rfl
  · change x.a*(-x.b)+x.b*x.a = 0
    rw [int_mul_neg_af, int_mul_comm_af x.b x.a, int_neg_add_cancel_af]

theorem regroupMul (x y u v : ZSqrt2) :
    mul (mul x y) (mul u v) = mul (mul x u) (mul y v) := by
  rw [mul_assoc, ← mul_assoc y u v, mul_comm y u, mul_assoc u y v, ← mul_assoc]

theorem galoisNorm_mul (x y : ZSqrt2) : galoisNorm (mul x y) = galoisNorm x * galoisNorm y := by
  have eq : ofInt (galoisNorm (mul x y)) = ofInt (galoisNorm x * galoisNorm y) := by
    rw [← timesConj, conjProduct, regroupMul, timesConj, timesConj, ofIntProduct]
  exact congrArg ZSqrt2.a eq

def RealDom (x : ZSqrt2) := NN x.a ∧ 2*mag x.b ≤ mag x.a
def ImagDom (x : ZSqrt2) := NN x.b ∧ mag x.a ≤ 2*mag x.b

theorem cmpReal (x : ZSqrt2) : 2*x.b*x.b ≤ x.a*x.a ↔ 2*mag x.b ≤ mag x.a := by
  rw [castDoubleSq, castSq]; exact cmpCast _ _
theorem cmpImag (x : ZSqrt2) : x.a*x.a ≤ 2*x.b*x.b ↔ mag x.a ≤ 2*mag x.b := by
  rw [castDoubleSq, castSq]; exact cmpCast _ _

theorem dominance (x : ZSqrt2) : Nonneg x ↔ RealDom x ∨ ImagDom x := by
  constructor
  · intro h
    rcases h with h | h | h
    · rcases Nat.le_total (2*mag x.b) (mag x.a) with q | q
      · exact .inl ⟨(zeroLeNN _).1 h.1,q⟩
      · exact .inr ⟨(zeroLeNN _).1 h.2,q⟩
    · exact .inl ⟨(zeroLeNN _).1 h.1,(cmpReal x).1 h.2.2⟩
    · exact .inr ⟨(zeroLeNN _).1 h.2.1,(cmpImag x).1 h.2.2⟩
  · intro h
    rcases h with ⟨ha,q⟩ | ⟨hb,q⟩
    · rcases zeroSign x.b with hb | hb
      · exact .inl ⟨(zeroLeNN _).2 ha,(zeroLeNN _).2 hb⟩
      · exact .inr (.inl ⟨(zeroLeNN _).2 ha,hb,(cmpReal x).2 q⟩)
    · rcases zeroSign x.a with ha | ha
      · exact .inl ⟨(zeroLeNN _).2 ha,(zeroLeNN _).2 hb⟩
      · exact .inr (.inr ⟨ha,(zeroLeNN _).2 hb,(cmpImag x).2 q⟩)

theorem normReal (x : ZSqrt2) : NN (galoisNorm x) ↔ 2*mag x.b ≤ mag x.a :=
  cmpReal x
theorem normImag (x : ZSqrt2) : NN (-(galoisNorm x)) ↔ mag x.a ≤ 2*mag x.b := by
  change NN (-(x.a*x.a + -(2*x.b*x.b))) ↔ _
  rw [int_neg_add_af, int_neg_neg_af, int_add_comm_af]
  exact cmpImag x

theorem reflectSq {m n : Nat} (h : m*m ≤ n*n) : m ≤ n := by
  cases Nat.decLe m n with
  | isTrue le => exact le
  | isFalse gt =>
    have lt := Nat.lt_of_not_ge gt
    have mp := Nat.lt_of_le_of_lt (Nat.zero_le n) lt
    exact False.elim (Nat.not_lt_of_ge h (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left n (Nat.le_of_lt lt)) (Nat.mul_lt_mul_of_pos_right lt mp)))

theorem dominantSum {a b : Int} (ha : NN a) (q : mag b ≤ mag a) : NN (a+b) := by
  obtain ⟨n,rfl⟩ := witnessNN ha
  cases b with
  | ofNat m => exact .mk _
  | negSucc m => exact (cmpCast (m+1) n).2 (reflectSq q)

theorem doubleMag (b d : Int) : mag (2*b*d) = (2*mag b)*(2*mag d) := by
  rw [magProduct, magProduct, natSwap 2 (mag b) 2 (mag d)]
  exact (nat_mul_assoc2 (2*2) (mag b) (mag d)).symm

theorem rr {x y : ZSqrt2} (hx : RealDom x) (hy : RealDom y) : RealDom (mul x y) := by
  constructor
  · apply dominantSum (nnMul hx.1 hy.1)
    rw [doubleMag, magProduct]
    exact Nat.mul_le_mul hx.2 hy.2
  · apply (normReal _).1
    rw [galoisNorm_mul]
    exact nnMul ((normReal _).2 hx.2) ((normReal _).2 hy.2)

theorem ii {x y : ZSqrt2} (hx : ImagDom x) (hy : ImagDom y) : RealDom (mul x y) := by
  constructor
  · change NN (x.a*y.a + 2*x.b*y.b)
    rw [int_add_comm_af]
    apply dominantSum (nnMul (nnMul (.mk 2) hx.1) hy.1)
    change mag (x.a*y.a) ≤ mag (2*x.b*y.b)
    rw [doubleMag, magProduct]
    exact Nat.mul_le_mul hx.2 hy.2
  · apply (normReal _).1
    rw [galoisNorm_mul, ← negProd]
    exact nnMul ((normImag _).2 hx.2) ((normImag _).2 hy.2)

theorem ri {x y : ZSqrt2} (hx : RealDom x) (hy : ImagDom y) : ImagDom (mul x y) := by
  constructor
  · apply dominantSum (nnMul hx.1 hy.1)
    rw [magProduct, magProduct]
    apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
    rw [nat_mul_assoc2 2 (mag x.b) (mag y.a), nat_mul_assoc2 2 (mag x.a) (mag y.b),
      Nat.mul_comm 2 (mag x.a), ← nat_mul_assoc2 (mag x.a) 2 (mag y.b)]
    exact Nat.mul_le_mul hx.2 hy.2
  · apply (normImag _).1
    rw [galoisNorm_mul, ← int_mul_neg_af]
    exact nnMul ((normReal _).2 hx.2) ((normImag _).2 hy.2)

theorem zsqrt2_mul_nonneg (x y : ZSqrt2) (hx : Nonneg x) (hy : Nonneg y) : Nonneg (mul x y) := by
  apply (dominance _).2
  rcases (dominance _).1 hx with hx | hx <;> rcases (dominance _).1 hy with hy | hy
  · exact .inl (rr hx hy)
  · exact .inr (ri hx hy)
  · rw [mul_comm]; exact .inr (ri hy hx)
  · exact .inl (ii hx hy)

theorem signTotal (x : ZSqrt2) : Nonneg x ∨ Nonneg (neg x) := by
  rcases Nat.le_total (2*mag x.b) (mag x.a) with hr | hi
  · rcases nnSign x.a with ha | ha
    · exact .inl ((dominance _).2 (.inl ⟨ha,hr⟩))
    · apply Or.inr ((dominance _).2 (.inl ⟨ha,?_⟩))
      change 2*mag (-x.b) ≤ mag (-x.a)
      rw [magNeg, magNeg]; exact hr
  · rcases nnSign x.b with hb | hb
    · exact .inl ((dominance _).2 (.inr ⟨hb,hi⟩))
    · apply Or.inr ((dominance _).2 (.inr ⟨hb,?_⟩))
      change mag (-x.a) ≤ 2*mag (-x.b)
      rw [magNeg, magNeg]; exact hi

theorem zsqrt2_sq_nonneg (x : ZSqrt2) : Nonneg (sq x) := by
  rcases signTotal x with h | h
  · exact zsqrt2_mul_nonneg x x h h
  · have hh := zsqrt2_mul_nonneg _ _ h h
    have eq : mul (neg x) (neg x) = sq x := by
      rw [mul_neg, mul_comm (neg x) x, mul_neg]
      apply ext <;> exact int_neg_neg_af _
    exact eq ▸ hh

theorem zsqrt2_scale_le_of_le (α : ZSqrt2) (m n : Nat) (h : Le (ofNat m) (ofNat n)) :
    Le (mul (sq α) (ofNat m)) (mul (sq α) (ofNat n)) := by
  unfold Le; rw [← mul_sub]
  exact zsqrt2_mul_nonneg _ _ (zsqrt2_sq_nonneg α) h

theorem ofNat_le_of_le (m n : Nat) (h : m ≤ n) : Le (ofNat m) (ofNat n) := by
  apply Or.inl
  exact ⟨(zeroLeNN _).2 ((cmpCast m n).2 h), by change (0:Int) ≤ 0; decide⟩

theorem sq_eq_zero (x : ZSqrt2) (h : sq x = zero) : x = zero := by
  have ha := congrArg ZSqrt2.a h
  change x.a*x.a + 2*x.b*x.b = 0 at ha
  rw [castSq, castDoubleSq] at ha
  have sum := Int.ofNat.inj ha
  have za := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq sum))
  have zb := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq sum))
  have vanish (a : Int) (eq : mag a = 0) : a = 0 := by
    have hz := reflectSq (m := a.natAbs) (n := 0) (Nat.le_of_eq eq)
    have z := Nat.eq_zero_of_le_zero hz
    cases a with
    | ofNat n => exact congrArg Int.ofNat z
    | negSucc n => exact False.elim (nat_succ_ne_zero n z)
  exact ext (vanish _ za) (vanish _ (Nat.eq_zero_of_le_zero
    (Nat.le_trans (Nat.le_add_left _ (mag x.b)) (Nat.le_of_eq ((Nat.two_mul _).symm.trans zb)))))

end ZSqrt2

def euclidNormSq : List Int → Nat
  | [] => 0
  | x :: xs => x.natAbs * x.natAbs + euclidNormSq xs

def euclidSq : List Int → List Int → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys => (x - y).natAbs * (x - y).natAbs + euclidSq xs ys

def intVecToZ2 : List Int → List ZSqrt2
  | [] => []
  | x :: xs => ZSqrt2.ofInt x :: intVecToZ2 xs


def scaleRingVec (α : ZSqrt2) : List ZSqrt2 → List ZSqrt2
  | [] => []
  | x :: xs => ZSqrt2.mul α x :: scaleRingVec α xs


def scaleVecZ2 (α : ZSqrt2) (v : List Int) := scaleRingVec α (intVecToZ2 v)
def euclidSqZ2 : List ZSqrt2 → List ZSqrt2 → ZSqrt2
  | [], _ => ZSqrt2.zero
  | _ :: _, [] => ZSqrt2.zero
  | x :: xs, y :: ys => ZSqrt2.add (ZSqrt2.sq (ZSqrt2.sub x y)) (euclidSqZ2 xs ys)

def euclidNormSqZ2 : List ZSqrt2 → ZSqrt2
  | [] => ZSqrt2.zero
  | x :: xs => ZSqrt2.add (ZSqrt2.sq x) (euclidNormSqZ2 xs)

def weight : List Bool → Nat
  | [] => 0
  | b :: xs => cond b 1 0 + weight xs

def dotBin : List Bool → List Bool → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys => cond x (cond y 1 0) 0 + dotBin xs ys

def hammingDist : List Bool → List Bool → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys => cond (x == y) 0 1 + hammingDist xs ys

def binToInt : List Bool → List Int
  | [] => []
  | x :: xs => cond x 1 0 :: binToInt xs

def liftSigned : List Bool → List Bool → List Int
  | [], _ => []
  | _ :: _, [] => []
  | x :: xs, s :: ss => cond x (cond s 1 (-1)) 0 :: liftSigned xs ss

def signDiffCount : List Bool → List Bool → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys => cond (x == y) 0 1 + signDiffCount xs ys


theorem binary_euclidSq_eq_hamming (u v : List Bool) :
    euclidSq (binToInt u) (binToInt v) = hammingDist u v := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => rfl
      | cons y ys => rfl
  | cons x xs ih =>
      cases v with
      | nil => rfl
      | cons y ys =>
          rw [binToInt.eq_2, binToInt.eq_2, euclidSq.eq_3, hammingDist.eq_3]
          cases x <;> cases y
          · change 0 + euclidSq (binToInt xs) (binToInt ys) = 0 + hammingDist xs ys
            rw [Nat.zero_add, Nat.zero_add, ih ys]
          · change 1 + euclidSq (binToInt xs) (binToInt ys) = 1 + hammingDist xs ys
            rw [ih ys]
          · change 1 + euclidSq (binToInt xs) (binToInt ys) = 1 + hammingDist xs ys
            rw [ih ys]
          · change 0 + euclidSq (binToInt xs) (binToInt ys) = 0 + hammingDist xs ys
            rw [Nat.zero_add, Nat.zero_add, ih ys]

theorem hamming_overlap_identity (u v : List Bool) (hlen : u.length = v.length) :
    hammingDist u v + 2 * dotBin u v = weight u + weight v := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => rfl
      | cons y ys => cases hlen
  | cons x xs ih =>
      cases v with
      | nil => cases hlen
      | cons y ys =>
          have hlen2 : xs.length = ys.length := Nat.succ.inj hlen
          rw [hammingDist.eq_3, dotBin.eq_3, weight.eq_2, weight.eq_2]
          cases x <;> cases y
          · change (0 + hammingDist xs ys) + 2 * (0 + dotBin xs ys) =
              (0 + weight xs) + (0 + weight ys)
            repeat rw [Nat.zero_add]
            exact ih ys hlen2
          · change (1 + hammingDist xs ys) + 2 * (0 + dotBin xs ys) =
              (0 + weight xs) + (1 + weight ys)
            repeat rw [Nat.zero_add]
            rw [Nat.add_assoc 1 (hammingDist xs ys) (2*dotBin xs ys),
              Nat.add_left_comm (weight xs) 1 (weight ys)]
            exact congrArg (fun q => 1+q) (ih ys hlen2)
          · change (1 + hammingDist xs ys) + 2 * (0 + dotBin xs ys) =
              (1 + weight xs) + (0 + weight ys)
            repeat rw [Nat.zero_add]
            rw [Nat.add_assoc 1 (hammingDist xs ys) (2*dotBin xs ys),
              Nat.add_assoc 1 (weight xs) (weight ys)]
            exact congrArg (fun q => 1+q) (ih ys hlen2)
          · change (0 + hammingDist xs ys) + 2 * (1 + dotBin xs ys) =
              (1 + weight xs) + (1 + weight ys)
            rw [Nat.zero_add, Nat.mul_add]
            change hammingDist xs ys + (2 + 2 * dotBin xs ys) =
              (1 + weight xs) + (1 + weight ys)
            rw [Nat.add_comm 2 (2*dotBin xs ys)]
            rw [← Nat.add_assoc (hammingDist xs ys) (2*dotBin xs ys) 2]
            rw [Nat.add_add_add_comm 1 (weight xs) 1 (weight ys)]
            change (hammingDist xs ys + 2*dotBin xs ys) + 2 =
              (1+1) + (weight xs + weight ys)
            rw [Nat.add_comm (1+1) (weight xs+weight ys)]
            exact congrArg (fun q => q+2) (ih ys hlen2)


theorem euclid_hamming_overlap_aux (u v : List Bool) (hlen : u.length = v.length) :
    euclidSq (binToInt u) (binToInt v) + 2 * dotBin u v = weight u + weight v := by
  rw [binary_euclidSq_eq_hamming]
  exact hamming_overlap_identity u v hlen

/-- Cancel pairs of successors without importing subtraction order lemmas. -/
theorem double_sub_floor (w t d : Nat) (h : w+w ≤ d+(t+t)) : 2*(w-t) ≤ d := by
  induction t generalizing w with
  | zero => rw [Nat.sub_zero, Nat.two_mul]; exact h
  | succ t ih =>
    cases w with
    | zero => rw [Nat.zero_sub]; exact Nat.zero_le _
    | succ w =>
      rw [Nat.succ_sub_succ]
      rw [Nat.succ_add w, Nat.succ_add t] at h
      exact ih w (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))

theorem binary_overlap_distance_floor {x y : List Bool} {w t : Nat}
    (hl : x.length = y.length) (hx : weight x = w) (hy : weight y = w) (ho : dotBin x y ≤ t) :
    2*(w-t) ≤ euclidSq (binToInt x) (binToInt y) := by
  have eq := euclid_hamming_overlap_aux x y hl
  rw [hx, hy, Nat.two_mul] at eq
  apply double_sub_floor
  rw [← eq]
  exact Nat.add_le_add_left (Nat.add_le_add ho ho) _

def silverSupport24 : List Bool := List.replicate 6 true ++ List.replicate 18 false

def silverCrossSupport (d : Nat) : List Bool :=
  List.replicate d true ++ List.replicate (6-d) false ++
    List.replicate (6-d) true ++ List.replicate d false ++ List.replicate 12 false

theorem silver_binary_spectrum :
    euclidSq (binToInt silverSupport24) (binToInt (silverCrossSupport 0)) = 12 ∧
    euclidSq (binToInt silverSupport24) (binToInt (silverCrossSupport 1)) = 10 ∧
    euclidSq (binToInt silverSupport24) (binToInt (silverCrossSupport 2)) = 8 := by
  decide

def silverSigns (k : Nat) : List Bool := List.replicate k false ++ List.replicate (24-k) true

theorem silver_signed_spectrum :
    euclidSq (binToInt silverSupport24) (liftSigned silverSupport24 (silverSigns 2)) = 8 ∧
    euclidSq (binToInt silverSupport24) (liftSigned silverSupport24 (silverSigns 4)) = 16 ∧
    euclidSq (binToInt silverSupport24) (liftSigned silverSupport24 (silverSigns 6)) = 24 := by
  decide


theorem ring_dist_scale (α : ZSqrt2) (u v : List ZSqrt2)
    (hlen : u.length = v.length) :
    euclidSqZ2 (scaleRingVec α u) (scaleRingVec α v) =
      ZSqrt2.mul (ZSqrt2.sq α) (euclidSqZ2 u v) := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil =>
          change ZSqrt2.zero = ZSqrt2.mul (ZSqrt2.sq α) ZSqrt2.zero
          rw [ZSqrt2.mul_zero]
      | cons y ys => cases hlen
  | cons x xs ih =>
      cases v with
      | nil => cases hlen
      | cons y ys =>
          have hlen2 : xs.length = ys.length := Nat.succ.inj hlen
          rw [scaleRingVec.eq_2, scaleRingVec.eq_2, euclidSqZ2.eq_3, euclidSqZ2.eq_3]
          rw [ZSqrt2.mul_add, ← ZSqrt2.scale_sub_sq, ih ys hlen2]

theorem ring_norm_scale (α : ZSqrt2) (v : List ZSqrt2) :
    euclidNormSqZ2 (scaleRingVec α v) =
      ZSqrt2.mul (ZSqrt2.sq α) (euclidNormSqZ2 v) := by
  induction v with
  | nil =>
      change ZSqrt2.zero = ZSqrt2.mul (ZSqrt2.sq α) ZSqrt2.zero
      rw [ZSqrt2.mul_zero]
  | cons x xs ih =>
      rw [scaleRingVec.eq_2, euclidNormSqZ2.eq_2, euclidNormSqZ2.eq_2,
        ZSqrt2.mul_add, ← ZSqrt2.sq_mul, ih]

def zeroZ2Vec : Nat → List ZSqrt2
  | 0 => []
  | n+1 => ZSqrt2.zero :: zeroZ2Vec n

theorem silver_shell_z2_value :
    euclidSqZ2 (scaleVecZ2 ZSqrt2.silverR (binToInt silverSupport24))
      (zeroZ2Vec 24) = ⟨18,-12⟩ := rfl

theorem euclidNormSq_binToInt (v : List Bool) :
    euclidNormSq (binToInt v) = weight v := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
      rw [binToInt.eq_2, euclidNormSq.eq_2, weight.eq_2]
      cases x
      · change 0 + euclidNormSq (binToInt xs) = 0 + weight xs
        rw [Nat.zero_add, Nat.zero_add, ih]
      · change 1 + euclidNormSq (binToInt xs) = 1 + weight xs
        rw [ih]

def signedVec : List Bool → List Int
  | [] => []
  | x :: xs => cond x 1 (-1) :: signedVec xs

theorem signed_same_support_euclidSq (s t : List Bool) (hlen : s.length = t.length) :
    euclidSq (signedVec s) (signedVec t) = 4 * signDiffCount s t := by
  induction s generalizing t with
  | nil =>
      cases t with
      | nil => rfl
      | cons y ys => cases hlen
  | cons x xs ih =>
      cases t with
      | nil => cases hlen
      | cons y ys =>
          have hlen2 : xs.length = ys.length := Nat.succ.inj hlen
          rw [signedVec.eq_2, signedVec.eq_2, euclidSq.eq_3, signDiffCount.eq_3]
          cases x <;> cases y
          · change 0 + euclidSq (signedVec xs) (signedVec ys) =
              4 * (0 + signDiffCount xs ys)
            rw [Nat.zero_add, Nat.zero_add, ih ys hlen2]
          · change 4 + euclidSq (signedVec xs) (signedVec ys) =
              4 * (1 + signDiffCount xs ys)
            rw [Nat.mul_add]
            change 4 + euclidSq (signedVec xs) (signedVec ys) =
              4 + 4 * signDiffCount xs ys
            rw [ih ys hlen2]
          · change 4 + euclidSq (signedVec xs) (signedVec ys) =
              4 * (1 + signDiffCount xs ys)
            rw [Nat.mul_add]
            change 4 + euclidSq (signedVec xs) (signedVec ys) =
              4 + 4 * signDiffCount xs ys
            rw [ih ys hlen2]
          · change 0 + euclidSq (signedVec xs) (signedVec ys) =
              4 * (0 + signDiffCount xs ys)
            rw [Nat.zero_add, Nat.zero_add, ih ys hlen2]

def AllTrue : List Bool → Prop
  | [] => True
  | x :: xs => x = true ∧ AllTrue xs

theorem liftSigned_eq_signedVec_of_allTrue (support signs : List Bool)
    (hlen : support.length = signs.length) (hall : AllTrue support) :
    liftSigned support signs = signedVec signs := by
  induction support generalizing signs with
  | nil =>
      cases signs with
      | nil => rfl
      | cons y ys => cases hlen
  | cons x xs ih =>
      cases signs with
      | nil => cases hlen
      | cons y ys =>
          have hlen2 : xs.length = ys.length := Nat.succ.inj hlen
          obtain ⟨hx,hallxs⟩ := hall
          subst x
          rw [liftSigned.eq_3, signedVec.eq_2, ih ys hlen2 hallxs]
          rfl

theorem z2_ofNat_add (m n : Nat) :
    ZSqrt2.ofNat (m+n) = ZSqrt2.add (ZSqrt2.ofNat m) (ZSqrt2.ofNat n) := rfl

theorem euclidSqZ2_binToInt (u v : List Bool) (hlen : u.length = v.length) :
    euclidSqZ2 (intVecToZ2 (binToInt u)) (intVecToZ2 (binToInt v)) =
      ZSqrt2.ofNat (euclidSq (binToInt u) (binToInt v)) := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => rfl
      | cons y ys => cases hlen
  | cons x xs ih =>
      cases v with
      | nil => cases hlen
      | cons y ys =>
          have hlen2 : xs.length = ys.length := Nat.succ.inj hlen
          rw [binToInt.eq_2, binToInt.eq_2, intVecToZ2.eq_2, intVecToZ2.eq_2,
            euclidSqZ2.eq_3, euclidSq.eq_3]
          cases x <;> cases y
          · change ZSqrt2.add ZSqrt2.zero (euclidSqZ2 (intVecToZ2 (binToInt xs)) (intVecToZ2 (binToInt ys))) =
              ZSqrt2.ofNat (0 + euclidSq (binToInt xs) (binToInt ys))
            rw [Nat.zero_add, ZSqrt2.zero_add, ih ys hlen2]
          · change ZSqrt2.add ZSqrt2.one (euclidSqZ2 (intVecToZ2 (binToInt xs)) (intVecToZ2 (binToInt ys))) =
              ZSqrt2.ofNat (1 + euclidSq (binToInt xs) (binToInt ys))
            rw [z2_ofNat_add, ih ys hlen2]
            rfl
          · change ZSqrt2.add ZSqrt2.one (euclidSqZ2 (intVecToZ2 (binToInt xs)) (intVecToZ2 (binToInt ys))) =
              ZSqrt2.ofNat (1 + euclidSq (binToInt xs) (binToInt ys))
            rw [z2_ofNat_add, ih ys hlen2]
            rfl
          · change ZSqrt2.add ZSqrt2.zero (euclidSqZ2 (intVecToZ2 (binToInt xs)) (intVecToZ2 (binToInt ys))) =
              ZSqrt2.ofNat (0 + euclidSq (binToInt xs) (binToInt ys))
            rw [Nat.zero_add, ZSqrt2.zero_add, ih ys hlen2]



theorem binToInt_length (v : List Bool) : (binToInt v).length = v.length := by
  induction v with
  | nil => rfl
  | cons x xs ih => rw [binToInt.eq_2, List.length_cons, List.length_cons, ih]

theorem intVecToZ2_length (v : List Int) : (intVecToZ2 v).length = v.length := by
  induction v with
  | nil => rfl
  | cons x xs ih => rw [intVecToZ2.eq_2, List.length_cons, List.length_cons, ih]

theorem intVecToZ2_binToInt_length (v : List Bool) :
    (intVecToZ2 (binToInt v)).length = v.length :=
  (intVecToZ2_length _).trans (binToInt_length _)

theorem euclidSqZ2_scaleVec_binToInt (α : ZSqrt2) (u v : List Bool)
    (hlen : u.length = v.length) :
    euclidSqZ2
      (scaleVecZ2 α (binToInt u))
      (scaleVecZ2 α (binToInt v)) =
      ZSqrt2.mul (ZSqrt2.sq α) (ZSqrt2.ofNat (euclidSq (binToInt u) (binToInt v))) := by
  have hzlen : (intVecToZ2 (binToInt u)).length = (intVecToZ2 (binToInt v)).length :=
    (intVecToZ2_binToInt_length u).trans (hlen.trans (intVecToZ2_binToInt_length v).symm)
  unfold scaleVecZ2
  rw [ring_dist_scale α _ _ hzlen, euclidSqZ2_binToInt u v hlen]

theorem silverR_nonoverlap_packing_clearance :
    ZSqrt2.Nonneg
      (ZSqrt2.sub
        (euclidSqZ2
          (scaleVecZ2 ZSqrt2.silverR (binToInt silverSupport24))
          (scaleVecZ2 ZSqrt2.silverR (binToInt (silverCrossSupport 0))))
        (ZSqrt2.mul (ZSqrt2.ofNat 4) (ZSqrt2.sq ZSqrt2.silverC))) := by
  unfold ZSqrt2.Nonneg
  decide

theorem silverR_nonoverlap_le_packing_radius :
    ZSqrt2.Le
      (ZSqrt2.mul (ZSqrt2.ofNat 4) (ZSqrt2.sq ZSqrt2.silverC))
      (euclidSqZ2
        (scaleVecZ2 ZSqrt2.silverR (binToInt silverSupport24))
        (scaleVecZ2 ZSqrt2.silverR (binToInt (silverCrossSupport 0)))) :=
  silverR_nonoverlap_packing_clearance

theorem int_square_cast (z : Int) : z*z = Int.ofNat (z.natAbs*z.natAbs) := by
  cases z <;> rfl

theorem zsqrt2_sq_ofInt (z : Int) :
    ZSqrt2.sq (ZSqrt2.ofInt z) = ZSqrt2.ofNat (z.natAbs*z.natAbs) := by
  apply ZSqrt2.ext
  · change z*z+2*0*0 = Int.ofNat (z.natAbs*z.natAbs)
    rw [int_mul_zero_af (2*0), int_add_zero_af]
    exact int_square_cast z
  · change z*0+0*z = 0
    rw [int_mul_zero_af z, int_zero_mul_af z, int_add_zero_af]

theorem zsqrt2_sub_ofInt (u v : Int) :
    ZSqrt2.sub (ZSqrt2.ofInt u) (ZSqrt2.ofInt v) = ZSqrt2.ofInt (u-v) := by
  apply ZSqrt2.ext
  · rfl
  · rfl

theorem euclidSqZ2_intVec (u v : List Int) (hlen : u.length = v.length) :
    euclidSqZ2 (intVecToZ2 u) (intVecToZ2 v) = ZSqrt2.ofNat (euclidSq u v) := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => rfl
      | cons y ys => cases hlen
  | cons x xs ih =>
      cases v with
      | nil => cases hlen
      | cons y ys =>
          have hlen2 : xs.length = ys.length := Nat.succ.inj hlen
          rw [intVecToZ2.eq_2, intVecToZ2.eq_2, euclidSqZ2.eq_3, euclidSq.eq_3,
            zsqrt2_sub_ofInt x y, zsqrt2_sq_ofInt (x-y), z2_ofNat_add, ih ys hlen2]

theorem euclidNormSqZ2_intVec (v : List Int) :
    euclidNormSqZ2 (intVecToZ2 v) = ZSqrt2.ofNat (euclidNormSq v) := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
      rw [intVecToZ2.eq_2, euclidNormSqZ2.eq_2, euclidNormSq.eq_2,
        zsqrt2_sq_ofInt x, z2_ofNat_add, ih]

theorem euclidSqZ2_scaleVec (α : ZSqrt2) (u v : List Int)
    (hlen : u.length = v.length) :
    euclidSqZ2 (scaleVecZ2 α u) (scaleVecZ2 α v) =
      ZSqrt2.mul (ZSqrt2.sq α) (ZSqrt2.ofNat (euclidSq u v)) := by
  unfold scaleVecZ2
  have hzlen : (intVecToZ2 u).length = (intVecToZ2 v).length :=
    (intVecToZ2_length u).trans (hlen.trans (intVecToZ2_length v).symm)
  rw [ring_dist_scale α _ _ hzlen, euclidSqZ2_intVec u v hlen]

theorem euclidNormSqZ2_scaleVec (α : ZSqrt2) (v : List Int) :
    euclidNormSqZ2 (scaleVecZ2 α v) =
      ZSqrt2.mul (ZSqrt2.sq α) (ZSqrt2.ofNat (euclidNormSq v)) := by
  unfold scaleVecZ2
  rw [ring_norm_scale, euclidNormSqZ2_intVec]

/-- The shell identity and clearance inequality transfer together. The
    hypothesis bounds overlap from above; it does not fix the distance. -/
theorem silver_shell_separation_transfer (α : ZSqrt2) (x y : List Bool) (w t : Nat)
    (hl : x.length = y.length) (hx : weight x = w) (hy : weight y = w) (ho : dotBin x y ≤ t) :
    euclidNormSqZ2 (scaleVecZ2 α (binToInt x)) = ZSqrt2.mul (ZSqrt2.sq α) (ZSqrt2.ofNat w) ∧
    euclidNormSqZ2 (scaleVecZ2 α (binToInt y)) = ZSqrt2.mul (ZSqrt2.sq α) (ZSqrt2.ofNat w) ∧
    ZSqrt2.Le (ZSqrt2.mul (ZSqrt2.sq α) (ZSqrt2.ofNat (2*(w-t))))
      (euclidSqZ2 (scaleVecZ2 α (binToInt x)) (scaleVecZ2 α (binToInt y))) := by
  have len := (binToInt_length x).trans (hl.trans (binToInt_length y).symm)
  rw [euclidNormSqZ2_scaleVec, euclidNormSqZ2_scaleVec, euclidNormSq_binToInt,
    euclidNormSq_binToInt, hx, hy, euclidSqZ2_scaleVec α _ _ len]
  exact ⟨rfl,rfl,ZSqrt2.zsqrt2_scale_le_of_le α _ _
    (ZSqrt2.ofNat_le_of_le _ _ (binary_overlap_distance_floor hl hx hy ho))⟩

theorem silverR_cwc_clearance (x y : List Bool) (hlx : x.length = 24) (hly : y.length = 24)
    (hx : weight x = 6) (hy : weight y = 6) (ho : dotBin x y ≤ 2) :
    euclidNormSqZ2 (scaleVecZ2 ZSqrt2.silverR (binToInt x)) = ⟨18,-12⟩ ∧
    euclidNormSqZ2 (scaleVecZ2 ZSqrt2.silverR (binToInt y)) = ⟨18,-12⟩ ∧
    ZSqrt2.Le (ZSqrt2.mul (ZSqrt2.ofNat 4) (ZSqrt2.sq ZSqrt2.silverC))
      (euclidSqZ2 (scaleVecZ2 ZSqrt2.silverR (binToInt x))
        (scaleVecZ2 ZSqrt2.silverR (binToInt y))) :=
  silver_shell_separation_transfer ZSqrt2.silverR x y 6 2 (hlx.trans hly.symm) hx hy ho

theorem silverR_contact_witness :
    euclidSqZ2 (scaleVecZ2 ZSqrt2.silverR (binToInt silverSupport24))
      (scaleVecZ2 ZSqrt2.silverR (binToInt (silverCrossSupport 2))) = ⟨24,-16⟩ ∧
    ZSqrt2.mul (ZSqrt2.ofNat 4) (ZSqrt2.sq ZSqrt2.silverC) = ⟨24,-16⟩ := ⟨rfl,rfl⟩

/- All point sets in this section use coordinates 0 through 22. The dual
   closes the extension problem for this link, not for an arbitrary link.
   The independent enumeration identifies one cyclic class up to AGL(1,23).
   A bound of 65 for extensions of the non-cyclic links remains open here. -/
namespace CyclicLink

abbrev Block := List Nat

def hasPoint (i : Nat) : Block → Bool
  | [] => false
  | j :: js => if i = j then true else hasPoint i js

def common (x y : Block) := x.filter (fun i => hasPoint i y)

def overlap (x y : Block) := (common x y).length

def cyclicBase : Block := [0, 1, 3, 8, 14]
def shiftBlock (s : Nat) (x : Block) := x.map (fun i => (i+s)%23)
def cyclicC1 := (List.range 23).map (fun s => shiftBlock s cyclicBase)

def allB {α : Type} (f : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => f x && allB f xs

theorem andParts {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

theorem all_of_allB {α : Type} {f : α → Bool} {xs : List α}
    (h : allB f xs = true) {x : α} (hx : x ∈ xs) : f x = true := by
  induction hx with
  | head => exact (andParts h).1
  | tail _ _ ih => exact ih (andParts h).2

theorem allB_of_all {α : Type} {f : α → Bool} (xs : List α)
    (h : ∀ x ∈ xs, f x = true) : allB f xs = true := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    change (f a && allB f l) = true
    rw [h a (.head _), ih (fun x hx => h x (.tail _ hx))]
    rfl

def pairsB {α : Type} (r : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => allB (r x) xs && pairsB r xs

theorem pairwise_of_pairsB {α : Type} {r : α → α → Bool} (xs : List α)
    (h : pairsB r xs = true) : xs.Pairwise (fun a b => r a b = true) := by
  induction xs with
  | nil => exact .nil
  | cons x l ih =>
    exact .cons (fun _ hb => all_of_allB (andParts h).1 hb) (ih (andParts h).2)

def blockOK (k : Nat) (x : Block) :=
  decide (x.length = k) && allB (fun i => decide (i < 23)) x &&
    pairsB (fun a b => decide (a ≠ b)) x

theorem cyclicC1_length : cyclicC1.length = 23 := rfl

theorem cyclicC1_all_weight5 (b : Block) (hb : b ∈ cyclicC1) :
    b.length = 5 ∧ (∀ i ∈ b, i < 23) ∧ b.Nodup := by
  have h := all_of_allB (f := blockOK 5) (xs := cyclicC1) (by decide +kernel) hb
  obtain ⟨h₁,h₂⟩ := andParts h
  obtain ⟨hl,hr⟩ := andParts h₁
  refine ⟨of_decide_eq_true hl, fun _ hi => of_decide_eq_true (all_of_allB hr hi), ?_⟩
  have p := pairwise_of_pairsB b h₂
  exact p.imp (fun hp => of_decide_eq_true hp)

theorem cyclicC1_pairwise_overlap_le1 :
    cyclicC1.Pairwise (fun x y => overlap x y ≤ 1) := by
  have h := pairwise_of_pairsB (r := fun x y => decide (overlap x y ≤ 1))
    cyclicC1 (by decide +kernel)
  exact h.imp (fun hp => of_decide_eq_true hp)

def degreeAt (i : Nat) := (cyclicC1.filter (hasPoint i)).length

def everyBelow (p : Nat → Bool) : Nat → Bool :=
  Nat.rec true (fun n rest => p n && rest)

theorem rangeAll (p : Nat → Bool) (n : Nat)
    (h : everyBelow p n = true) (i : Nat) (hi : i < n) : p i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | eq
    · exact ih (andParts h).2 lt
    · exact eq ▸ (andParts h).1

theorem cyclicC1_uniform_degree5 (u : Nat) (hu : u < 23) : degreeAt u = 5 :=
  of_decide_eq_true (rangeAll (fun i => decide (degreeAt i = 5)) 23 (by decide +kernel) u hu)

def covered (a b : Nat) :=
  cyclicC1.any (fun x => hasPoint a x && hasPoint b x)

theorem cyclicC1_missing_diffs (u d : Nat) (hu : u < 23) (hd : d < 23) :
    covered u ((u+d)%23) = false ↔ d = 4 ∨ d = 19 := by
  apply of_decide_eq_true
  exact rangeAll _ 23 (rangeAll (fun i => everyBelow (fun j =>
    decide (covered i ((i+j)%23) = false ↔ j = 4 ∨ j = 19)) 23)
    23 (by decide +kernel) u hu) d hd

def spokes := (cyclicC1.filter (hasPoint 0)).map (fun x => x.filter (fun i => i != 0))
def offPoint := cyclicC1.filter (fun x => !(hasPoint 0 x))

theorem local_link_d0_18_realizable :
    spokes.length = 5 ∧ offPoint.length = 18 ∧
    allB (fun x => blockOK 4 x && !(hasPoint 0 x)) spokes = true ∧
    allB (fun x => blockOK 5 x && !(hasPoint 0 x)) offPoint = true ∧
    pairsB (fun x y => decide (overlap x y = 0)) spokes = true ∧
    pairsB (fun x y => decide (overlap x y ≤ 1)) offPoint = true ∧
    allB (fun x => allB (fun y => decide (overlap x y ≤ 1)) spokes) offPoint = true := by
  decide +kernel

theorem johnson_deg22_le_88 (m : Nat) (h : 6*m ≤ 24*22) : m ≤ 88 :=
  Nat.le_of_mul_le_mul_left (b := 88) h (by decide)
theorem johnson_deg23_le_92 (m : Nat) (h : 6*m ≤ 24*23) : m ≤ 92 :=
  Nat.le_of_mul_le_mul_left (b := 92) h (by decide)
theorem deg23_split_le_88 (m n : Nat) (hm : m = 23) (hn : n ≤ 65) : m+n ≤ 88 :=
  hm ▸ Nat.add_le_add_left hn 23
theorem deg23_leave_regularity (n₂ e : Nat) (h : n₂ + e = 15) (he : e ≤ 6) :
    23*5 = 115 ∧ 23*10 = 230 ∧ 253-230 = 23 ∧ 22-4*5 = 2 ∧ 6*5 = 30 ∧
    9 ≤ n₂ ∧ n₂ ≤ 15 := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · iterate 6 apply Nat.le_of_succ_le_succ
    change 15 ≤ n₂+6
    rw [← h]
    exact Nat.add_le_add_left he _
  · rw [← h]
    exact Nat.le_add_right _ _

theorem local_counting_barrier : 23*18/6 = 69 ∧ 23*17/6 = 65 ∧ 23+69 = 92 := by decide

structure Triple where
  a : Nat
  b : Nat
  c : Nat

def Triple.proper (t : Triple) :=
  t.a ≠ t.b ∧ t.a ≠ t.c ∧ t.b ≠ t.c
def inside (t : Triple) (x : Block) :=
  (hasPoint t.a x && hasPoint t.b x) && hasPoint t.c x

theorem member_of_has {i : Nat} {x : Block} (h : hasPoint i x = true) : i ∈ x := by
  induction x with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : i = a
    · subst a; exact .head _
    · exact .tail _ (ih ((ite_eq_right e).symm.trans h))

theorem commonMember {i : Nat} {x y : Block} (hx : i ∈ x)
    (hy : hasPoint i y = true) : i ∈ common x y := by
  induction hx with
  | head =>
    unfold common
    rw [List.filter_cons_of_pos (p := fun j => hasPoint j y) hy]
    exact .head _
  | tail a _ ih =>
    unfold common
    cases ht : hasPoint a y with
    | false => rw [List.filter_cons_of_neg (by rw [ht]; decide)]; exact ih
    | true => rw [List.filter_cons_of_pos (p := fun j => hasPoint j y) ht]; exact .tail _ ih

theorem memSplit {i a : Nat} {l : Block} (h : i ∈ a :: l) : i = a ∨ i ∈ l := by
  cases h with
  | head => exact .inl rfl
  | tail _ hx => exact .inr hx

theorem singletonEq {i a : Nat} (h : i ∈ [a]) : i = a := by
  cases memSplit h with
  | inl e => exact e
  | inr e => cases e

theorem twoPlaces {i j k a b : Nat} (hi : i ∈ [a,b]) (hj : j ∈ [a,b])
    (hk : k ∈ [a,b]) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : False := by
  rcases memSplit hi with hi | hi <;> rcases memSplit hj with hj | hj
  · exact hij (hi.trans hj.symm)
  · rcases memSplit hk with hk | hk
    · exact hik (hi.trans hk.symm)
    · exact hjk ((singletonEq hj).trans (singletonEq hk).symm)
  · rcases memSplit hk with hk | hk
    · exact hjk (hj.trans hk.symm)
    · exact hik ((singletonEq hi).trans (singletonEq hk).symm)
  · exact hij ((singletonEq hi).trans (singletonEq hj).symm)

theorem small (t : Triple) (ht : t.proper) (l : Block) (hl : l.length ≤ 2)
    (ha : t.a ∈ l) (hb : t.b ∈ l) (hc : t.c ∈ l) : False := by
  cases l with
  | nil => cases ha
  | cons a l =>
    cases l with
    | nil => exact ht.1 ((singletonEq ha).trans (singletonEq hb).symm)
    | cons b l =>
      cases l with
      | nil => exact twoPlaces ha hb hc ht.1 ht.2.1 ht.2.2
      | cons c l =>
        exact Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hl))

theorem triple_exclusion (t : Triple) (x y : Block) (ht : t.proper)
    (hxy : overlap x y ≤ 2) (hx : inside t x = true) (hy : inside t y = true) : False := by
  obtain ⟨hx',hc⟩ := andParts hx
  obtain ⟨ha,hb⟩ := andParts hx'
  obtain ⟨hy',jc⟩ := andParts hy
  obtain ⟨ja,jb⟩ := andParts hy'
  exact small t ht _ hxy (commonMember (member_of_has ha) ja)
    (commonMember (member_of_has hb) jb) (commonMember (member_of_has hc) jc)

def tally {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + tally f xs

theorem tally_mono {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : tally f l ≤ tally g l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    exact Nat.add_le_add (h a (.head _)) (ih (fun x hx => h x (.tail _ hx)))

theorem tally_zero {α : Type} (l : List α) (f : α → Nat)
    (h : ∀ x ∈ l, f x = 0) : tally f l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change f a + tally f l = 0
    rw [h a (.head _), ih (fun x hx => h x (.tail _ hx))]

theorem tally_const {α : Type} (l : List α) (d : Nat) :
    tally (fun _ => d) l = l.length*d := by
  induction l with
  | nil => exact (Nat.zero_mul _).symm
  | cons a l ih =>
    change d + tally _ l = (l.length+1)*d
    rw [ih, Nat.succ_mul, Nat.add_comm]

theorem tally_plus {α : Type} (l : List α) (f g : α → Nat) :
    tally (fun x => f x + g x) l = tally f l + tally g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (f a + g a) + tally _ l = (f a + tally f l) + (g a + tally g l)
    rw [ih, Nat.add_assoc, ← Nat.add_assoc (g a), Nat.add_comm (g a) (tally f l),
      Nat.add_assoc (tally f l), Nat.add_assoc]

theorem transpose {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    tally (fun x => tally (f x) ys) xs = tally (fun y => tally (fun x => f x y) xs) ys := by
  induction xs with
  | nil => exact (tally_zero ys _ (fun _ _ => rfl)).symm
  | cons a l ih =>
    change tally (f a) ys + tally _ l = tally (fun y => f a y + tally _ l) ys
    rw [ih, tally_plus]

def debit (w : Nat) (t : Triple) (x : Block) := if inside t x then w else 0

theorem capacity (c : List Block) (t : Triple) (w : Nat) (ht : t.proper)
    (hc : c.Pairwise (fun x y => overlap x y ≤ 2)) : tally (debit w t) c ≤ w := by
  induction hc with
  | nil => exact Nat.zero_le _
  | @cons a l ha _ ih =>
    cases e : inside t a with
    | false =>
      change (if inside t a then w else 0) + tally _ l ≤ w
      rw [e, ite_eq_right (by decide), Nat.zero_add]
      exact ih
    | true =>
      have hz : ∀ x ∈ l, debit w t x = 0 := by
        intro x hx
        cases ex : inside t x with
        | true => exact False.elim (triple_exclusion t a x ht (ha x hx) e ex)
        | false => unfold debit; rw [ex]; rfl
      change (if inside t a then w else 0) + tally _ l ≤ w
      rw [e, ite_eq_left rfl, tally_zero l _ hz]
      exact Nat.le_refl _

/-- The ledger may use any type of labels, so cyclic translates can carry
    their weight without a search for the representative. -/
theorem weighted_triple_packing_bound {α : Type} (c : List Block) (rows : List α)
    (tr : α → Triple) (w : α → Nat) (D : Nat)
    (hp : c.Pairwise (fun x y => overlap x y ≤ 2))
    (ht : ∀ r ∈ rows, (tr r).proper)
    (hd : ∀ x ∈ c, D ≤ tally (fun r => debit (w r) (tr r) x) rows) :
    c.length*D ≤ tally w rows := by
  rw [← tally_const]
  apply Nat.le_trans (tally_mono c _ _ hd)
  rw [transpose]
  exact tally_mono rows _ _ (fun r hr => capacity c (tr r) (w r) (ht r hr) hp)

-- Each entry (b,c,w) represents all translates of ({0,b,c},w).
def dual1000 : List (Nat × Nat × Nat) :=
  [(1,4,159),(1,13,51),(1,19,541),(2,4,59),(2,6,110),(2,8,136),
   (2,10,53),(3,7,252),(3,13,15),(3,16,193),(3,19,200),(4,9,50),
   (4,10,109),(4,11,146),(4,12,154),(4,13,95),(4,15,190),(4,18,70),(5,14,25)]

abbrev Row := Triple × Nat
def ledger : List Row := dual1000.flatMap (fun (b,c,w) =>
  (List.range 23).map (fun s => (⟨s,(s+b)%23,(s+c)%23⟩,w)))
-- Ten bits per entry. Digit k in row j is the charge for {0,j,k}.
-- A link triple has sentinel 1000; a payable triple has its dual weight.
-- Both the sentinel witnesses and the ordinary weights are checked below.
def gapTable : Array Nat := #[
  0,0x8740000000003e80cc0000000003e8000000009ffa00000000,
  0x3e80ec00000000000000000fa0000003500088fa06e0003b0000000000,
  0x9f0000032000000c1003e803c0000000003e83f000000000000000000,
  0x1b8fc00046000002f80017c9a2486d0c80032000874000000000000,
  0xfa3e80c800000000001900000fa0001180000000000000000000000,
  0x220001b7e8003e8fa00000000000000000000000000000000000000,
  0x3e800000248000000000000fa000000c10000000000000000000000000,
  0xd4002680000000003e8000be000000000000000000000000000000,
  0x17c19fa00000019003e8003e80000000000000000000000000,
  0xf00000fa0000005f03fe80cc000000000000000000000000000,
  0xfa3e82f800000002680000000000000000000000000000000000000,
  0x330000000000fa0920000000000000000000000000000000000000000,
  0x3e8000c1000001b4000d40000000000000000000000000000000000000,
  0x11832000000000000000000000000000000000000000000000,
  0x3e8223e80000000000000000000000000000000000000000,
  0xc83f3e8000000000000000000000000000000000000000000000,
  0x1b800000000000000000000000000000000000000000000000,
  0x21d0000000000000000000000000000000000000000000000000000000,
  0xec9f00000000000000000000000000000000000000000000000000,
  0xfa00000000000000000000000000000000000000000000000000000,0,0]

def fee (t : Triple) :=
  (gapTable.getD (t.b-t.a) 0 / 2^(10*(t.c-t.a))) % 1024
def payout (t : Triple) := if fee t = 1000 then 0 else fee t

def thirds (a b : Nat) : Block → List Triple
  | [] => []
  | c :: l => ⟨a,b,c⟩ :: thirds a b l
def seconds (a : Nat) : Block → List Triple
  | [] => []
  | b :: l => thirds a b l ++ seconds a l
def triangles : Block → List Triple
  | [] => []
  | a :: l => seconds a l ++ triangles l

def six (s a b c d e : Nat) : Block := [s+0,s+a,s+b,s+c,s+d,s+e]
def price (a b c : Nat) := fee ⟨a,b,c⟩
def four (c d e : Nat) :=
  price 0 c d + price 0 c e + price 0 d e + price c d e
def fifth (b c d e : Nat) :=
  price 0 b c + price 0 b d + price 0 b e + price b c d + price b c e + price b d e
def sixth (a b c d e : Nat) :=
  price 0 a b + price 0 a c + price 0 a d + price 0 a e +
  price a b c + price a b d + price a b e + price a c d + price a c e + price a d e

def lastSlice (s b c d e : Nat) :=
  decide (1000 ≤ s) || everyBelow (fun i => decide (1000 ≤ s + sixth (i+1) b c d e)) (b-1)
def midSlice (s c d e : Nat) :=
  decide (1000 ≤ s) || everyBelow (fun b => lastSlice (s + fifth b c d e) b c d e) c
def slice (e : Nat) := everyBelow (fun d =>
  decide (1000 ≤ price 0 d e) ||
  everyBelow (fun c => midSlice (four c d e) c d e) d) e

theorem slice_certificate : everyBelow slice 23 = true := by decide +kernel

theorem eitherB {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> first | exact .inl rfl | exact .inr h

theorem sliced_bound (i b c d e : Nat) (ha : i+1 < b) (hb : b<c) (hc : c<d)
    (hd : d<e) (he : e<23) : 1000 ≤ four c d e + fifth b c d e + sixth (i+1) b c d e := by
  have h := rangeAll _ e (rangeAll _ 23 slice_certificate e he) d hd
  have ext (h₀ : 1000 ≤ four c d e) : 1000 ≤ four c d e + fifth b c d e + sixth (i+1) b c d e :=
    Nat.le_trans h₀ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  rcases eitherB h with firstHit | rest
  · apply ext
    exact Nat.le_trans (of_decide_eq_true firstHit)
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  rcases eitherB (rangeAll _ d rest c hc) with hit | tail
  · exact ext (of_decide_eq_true hit)
  rcases eitherB (rangeAll _ c tail b hb) with enough | last
  · exact Nat.le_trans (of_decide_eq_true enough) (Nat.le_add_right _ _)
  · have hi : i < b-1 := by
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero _ ha)
      | succ b => exact Nat.lt_of_succ_lt_succ ha
    exact of_decide_eq_true (rangeAll _ _ last i hi)

theorem sub_shift (s i j : Nat) : (s+i)-(s+j) = i-j := by
  induction s with
  | zero => rw [Nat.zero_add, Nat.zero_add]
  | succ s ih => rw [Nat.succ_add, Nat.succ_add, Nat.succ_sub_succ, ih]

theorem price_shift (s i j k : Nat) : price (s+i) (s+j) (s+k) = price i j k := by
  unfold price fee
  change gapTable.getD ((s+j)-(s+i)) 0 / 2^(10*((s+k)-(s+i))) % 1024 = _
  rw [sub_shift, sub_shift]

def allPoints := List.range 23
def SixSet (x : Block) := x.Sublist allPoints ∧ x.length = 6
def Compatible (x : Block) := ∀ b ∈ cyclicC1, overlap x b ≤ 2
def orbitWeightSum (x : Block) := tally payout (triangles x)

theorem offset {a b : Nat} (h : a ≤ b) : ∃ k, b = a+k := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih => obtain ⟨k,ek⟩ := ih; exact ⟨k+1,congrArg Nat.succ ek⟩

theorem pointsSorted : allPoints.Pairwise (· < ·) :=
  (pairwise_of_pairsB (r := fun a b => decide (a<b)) allPoints (by decide)).imp
    (fun h => of_decide_eq_true h)

theorem bases (x : Block) (hx : SixSet x) :
    ∃ s i b c d e, x = six s (i+1) b c d e ∧ i+1<b ∧ b<c ∧ c<d ∧ d<e ∧ e<23 := by
  obtain ⟨sub,len⟩ := hx
  obtain _ | ⟨s,x⟩ := x
  · exact False.elim ((by decide : (0:Nat) ≠ 6) len)
  obtain _ | ⟨a,x⟩ := x
  · exact False.elim ((by decide : (1:Nat) ≠ 6) len)
  obtain _ | ⟨b,x⟩ := x
  · exact False.elim ((by decide : (2:Nat) ≠ 6) len)
  obtain _ | ⟨c,x⟩ := x
  · exact False.elim ((by decide : (3:Nat) ≠ 6) len)
  obtain _ | ⟨d,x⟩ := x
  · exact False.elim ((by decide : (4:Nat) ≠ 6) len)
  obtain _ | ⟨e,x⟩ := x
  · exact False.elim ((by decide : (5:Nat) ≠ 6) len)
  cases x with
  | cons z zs =>
    have impossible := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj
      (Nat.succ.inj (Nat.succ.inj len)))))
    exact nomatch impossible
  | nil =>
    have ord := List.Pairwise.sublist sub pointsSorted
    have he : e<23 := of_decide_eq_true (all_of_allB (xs := allPoints)
      (f := fun i => decide (i<23)) (by decide)
      (sub.subset (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    cases ord with | cons r ord =>
    have sa := r a (.head _)
    obtain ⟨i,ei⟩ := offset sa
    rw [Nat.succ_add, ← Nat.add_succ] at ei
    obtain ⟨j,ej⟩ := offset (Nat.le_of_lt (r b (.tail _ (.head _))))
    obtain ⟨k,ek⟩ := offset (Nat.le_of_lt (r c (.tail _ (.tail _ (.head _)))))
    obtain ⟨l,el⟩ := offset (Nat.le_of_lt (r d (.tail _ (.tail _ (.tail _ (.head _))))))
    obtain ⟨m,em⟩ := offset (Nat.le_of_lt (r e (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    subst a; subst b; subst c; subst d; subst e
    cases ord with | cons ab ord =>
    cases ord with | cons bc ord =>
    cases ord with | cons cd ord =>
    cases ord with | cons de _ =>
    exact ⟨s,i,j,k,l,m,rfl,Nat.lt_of_add_lt_add_left (ab _ (.head _)),
      Nat.lt_of_add_lt_add_left (bc _ (.head _)), Nat.lt_of_add_lt_add_left (cd _ (.head _)),
      Nat.lt_of_add_lt_add_left (de _ (.head _)),Nat.lt_of_le_of_lt (Nat.le_add_left _ _) he⟩

theorem thirdsSub (a b : Nat) {x y : Block} (h : x.Sublist y) :
    (thirds a b x).Sublist (thirds a b y) := by
  induction h with
  | slnil => exact .slnil
  | cons _ _ ih => exact .cons _ ih
  | cons_cons _ _ ih => exact .cons_cons _ ih

theorem secondsSub (a : Nat) {x y : Block} (h : x.Sublist y) :
    (seconds a x).Sublist (seconds a y) := by
  induction h with
  | slnil => exact .slnil
  | cons _ _ ih => exact ih.trans (List.sublist_append_right _ _)
  | cons_cons b hs ih => exact (thirdsSub a b hs).append ih

theorem triSub {x y : Block} (h : x.Sublist y) :
    (triangles x).Sublist (triangles y) := by
  induction h with
  | slnil => exact .slnil
  | cons _ _ ih => exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a hs ih => exact (secondsSub a hs).append ih

theorem tally_sub {α : Type} {xs ys : List α} (h : xs.Sublist ys) (f : α → Nat) :
    tally f xs ≤ tally f ys := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons_cons _ _ ih => exact Nat.add_le_add_left ih _

theorem appCases {α : Type} {a : α} {l r : List α} (h : a ∈ l++r) : a ∈ l ∨ a ∈ r := by
  induction l with
  | nil => exact .inr h
  | cons z l ih =>
    cases h with
    | head => exact .inl (.head _)
    | tail _ h =>
      rcases ih h with hl | hr
      · exact .inl (.tail _ hl)
      · exact .inr hr

theorem thirdMember {a b : Nat} {l : Block} {t : Triple} (h : t ∈ thirds a b l) :
    t.a = a ∧ t.b = b ∧ t.c ∈ l := by
  induction l with
  | nil => cases h
  | cons c l ih =>
    cases h with
    | head => exact ⟨rfl,rfl,.head _⟩
    | tail _ h => obtain ⟨e,f,k⟩ := ih h; exact ⟨e,f,.tail _ k⟩

theorem secondMember {a : Nat} {l : Block} {t : Triple} (h : t ∈ seconds a l) :
    t.a = a ∧ t.b ∈ l ∧ t.c ∈ l := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rcases appCases h with h | h
    · obtain ⟨e,f,k⟩ := thirdMember h
      exact ⟨e,f ▸ .head _,.tail _ k⟩
    · obtain ⟨e,j,k⟩ := ih h; exact ⟨e,.tail _ j,.tail _ k⟩

theorem triMember {l : Block} {t : Triple} (h : t ∈ triangles l) :
    t.a ∈ l ∧ t.b ∈ l ∧ t.c ∈ l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rcases appCases h with h | h
    · obtain ⟨e,j,k⟩ := secondMember h; exact ⟨e ▸ .head _,.tail _ j,.tail _ k⟩
    · obtain ⟨i,j,k⟩ := ih h; exact ⟨.tail _ i,.tail _ j,.tail _ k⟩

theorem has_of_mem {i : Nat} {l : Block} (h : i ∈ l) : hasPoint i l = true := by
  induction h with
  | head => unfold hasPoint; exact ite_eq_left rfl
  | tail _ _ ih => unfold hasPoint; split <;> first | rfl | exact ih

theorem inside_face {l : Block} {t : Triple} (h : t ∈ triangles l) : inside t l = true := by
  obtain ⟨i,j,k⟩ := triMember h
  unfold inside
  rw [has_of_mem i, has_of_mem j, has_of_mem k]
  rfl

def someBlock (t : Triple) : List Block → Bool
  | [] => false
  | x :: xs => inside t x || someBlock t xs

theorem getBlock {t : Triple} {xs : List Block} (h : someBlock t xs = true) :
    ∃ b ∈ xs, inside t b = true := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases eitherB h with hx | hxs
    · exact ⟨x,.head _,hx⟩
    · obtain ⟨b,hm,hb⟩ := ih hxs; exact ⟨b,.tail _ hm,hb⟩

def rowOK (t : Triple) := decide (t.a ≠ t.b ∧ t.a ≠ t.c ∧ t.b ≠ t.c) &&
  (decide (fee t ≠ 1000) || someBlock t cyclicC1)

theorem rows_ok : allB rowOK (triangles allPoints) = true := by decide +kernel

theorem properRow {t : Triple} (h : t ∈ triangles allPoints) : t.proper := by
  unfold Triple.proper
  exact of_decide_eq_true (andParts (all_of_allB rows_ok h)).1

theorem fee_paid {x : Block} (hs : SixSet x) (hc : Compatible x) {t : Triple}
    (h : t ∈ triangles x) : fee t = payout t := by
  have ht := (triSub hs.1).subset h
  rcases eitherB (andParts (all_of_allB rows_ok ht)).2 with good | bad
  · exact (ite_eq_right (of_decide_eq_true good)).symm
  · obtain ⟨b,hb,hit⟩ := getBlock bad
    exact False.elim (triple_exclusion t x b (properRow ht) (hc b hb) (inside_face h) hit)

def order3 (a b c : Nat) : Triple :=
  if a ≤ b then
    if b ≤ c then ⟨a,b,c⟩ else if a ≤ c then ⟨a,c,b⟩ else ⟨c,a,b⟩
  else if a ≤ c then ⟨b,a,c⟩ else if b ≤ c then ⟨b,c,a⟩ else ⟨c,b,a⟩

theorem dual1000_translates :
    allB (fun r : Row => decide (payout (order3 r.1.a r.1.b r.1.c) = r.2)) ledger = true := by
  decide +kernel
theorem dual1000_mass : tally payout (triangles allPoints) = 59984 := by decide +kernel
-- The scan groups charges by the newest point; the ledger uses lexicographic order.
theorem regroup (v0ab v0ac v0ad v0ae v0bc v0bd v0be v0cd v0ce v0de vabc vabd vabe vacd vace vade vbcd vbce vbde vcde : Nat) :
    v0ab + (v0ac + (v0ad + (v0ae + (v0bc + (v0bd + (v0be + (v0cd + (v0ce + (v0de + (vabc + (vabd + (vabe + (vacd + (vace + (vade + (vbcd + (vbce + (vbde + (vcde + 0))))))))))))))))))) =
    (v0cd + v0ce + v0de + vcde) + (v0bc + v0bd + v0be + vbcd + vbce + vbde) +
    (v0ab + v0ac + v0ad + v0ae + vabc + vabd + vabe + vacd + vace + vade) := by
  repeat rw [Nat.add_assoc]
  rw [Nat.add_zero]
  rw [Nat.add_left_comm v0be v0cd, Nat.add_left_comm v0bd v0cd, Nat.add_left_comm v0bc v0cd, Nat.add_left_comm v0ae v0cd]
  rw [Nat.add_left_comm v0ad v0cd, Nat.add_left_comm v0ac v0cd, Nat.add_left_comm v0ab v0cd, Nat.add_left_comm v0be v0ce]
  rw [Nat.add_left_comm v0bd v0ce, Nat.add_left_comm v0bc v0ce, Nat.add_left_comm v0ae v0ce, Nat.add_left_comm v0ad v0ce]
  rw [Nat.add_left_comm v0ac v0ce, Nat.add_left_comm v0ab v0ce, Nat.add_left_comm v0be v0de, Nat.add_left_comm v0bd v0de]
  rw [Nat.add_left_comm v0bc v0de, Nat.add_left_comm v0ae v0de, Nat.add_left_comm v0ad v0de, Nat.add_left_comm v0ac v0de]
  rw [Nat.add_left_comm v0ab v0de, Nat.add_comm vbde vcde, Nat.add_left_comm vbce vcde, Nat.add_left_comm vbcd vcde]
  rw [Nat.add_left_comm vade vcde, Nat.add_left_comm vace vcde, Nat.add_left_comm vacd vcde, Nat.add_left_comm vabe vcde]
  rw [Nat.add_left_comm vabd vcde, Nat.add_left_comm vabc vcde, Nat.add_left_comm v0be vcde, Nat.add_left_comm v0bd vcde]
  rw [Nat.add_left_comm v0bc vcde, Nat.add_left_comm v0ae vcde, Nat.add_left_comm v0ad vcde, Nat.add_left_comm v0ac vcde]
  rw [Nat.add_left_comm v0ab vcde, Nat.add_left_comm v0ae v0bc, Nat.add_left_comm v0ad v0bc, Nat.add_left_comm v0ac v0bc]
  rw [Nat.add_left_comm v0ab v0bc, Nat.add_left_comm v0ae v0bd, Nat.add_left_comm v0ad v0bd, Nat.add_left_comm v0ac v0bd]
  rw [Nat.add_left_comm v0ab v0bd, Nat.add_left_comm v0ae v0be, Nat.add_left_comm v0ad v0be, Nat.add_left_comm v0ac v0be]
  rw [Nat.add_left_comm v0ab v0be, Nat.add_left_comm vade vbcd, Nat.add_left_comm vace vbcd, Nat.add_left_comm vacd vbcd]
  rw [Nat.add_left_comm vabe vbcd, Nat.add_left_comm vabd vbcd, Nat.add_left_comm vabc vbcd, Nat.add_left_comm v0ae vbcd]
  rw [Nat.add_left_comm v0ad vbcd, Nat.add_left_comm v0ac vbcd, Nat.add_left_comm v0ab vbcd, Nat.add_left_comm vade vbce]
  rw [Nat.add_left_comm vace vbce, Nat.add_left_comm vacd vbce, Nat.add_left_comm vabe vbce, Nat.add_left_comm vabd vbce]
  rw [Nat.add_left_comm vabc vbce, Nat.add_left_comm v0ae vbce, Nat.add_left_comm v0ad vbce, Nat.add_left_comm v0ac vbce]
  rw [Nat.add_left_comm v0ab vbce, Nat.add_comm vade vbde, Nat.add_left_comm vace vbde, Nat.add_left_comm vacd vbde]
  rw [Nat.add_left_comm vabe vbde, Nat.add_left_comm vabd vbde, Nat.add_left_comm vabc vbde, Nat.add_left_comm v0ae vbde]
  rw [Nat.add_left_comm v0ad vbde, Nat.add_left_comm v0ac vbde, Nat.add_left_comm v0ab vbde]

theorem six_charge (s a b c d e : Nat) :
    tally fee (triangles (six s a b c d e)) = four c d e + fifth b c d e + sixth a b c d e := by
  change price (s+0) (s+a) (s+b) + (price (s+0) (s+a) (s+c) + (price (s+0) (s+a) (s+d) + (price (s+0) (s+a) (s+e) + (price (s+0) (s+b) (s+c) + (price (s+0) (s+b) (s+d) + (price (s+0) (s+b) (s+e) + (price (s+0) (s+c) (s+d) + (price (s+0) (s+c) (s+e) + (price (s+0) (s+d) (s+e) + (price (s+a) (s+b) (s+c) + (price (s+a) (s+b) (s+d) + (price (s+a) (s+b) (s+e) + (price (s+a) (s+c) (s+d) + (price (s+a) (s+c) (s+e) + (price (s+a) (s+d) (s+e) + (price (s+b) (s+c) (s+d) + (price (s+b) (s+c) (s+e) + (price (s+b) (s+d) (s+e) + (price (s+c) (s+d) (s+e) + 0))))))))))))))))))) = _
  repeat rw [price_shift]
  exact regroup (price 0 a b) (price 0 a c) (price 0 a d) (price 0 a e) (price 0 b c) (price 0 b d) (price 0 b e) (price 0 c d) (price 0 c e) (price 0 d e) (price a b c) (price a b d) (price a b e) (price a c d) (price a c e) (price a d e) (price b c d) (price b c e) (price b d e) (price c d e)
-- In a weight-five link, the blocks through u each consume four other
-- points. A second use of any such point would give intersection at least two.
def unitPay {α : Type} (p : α → Bool) (a : α) := if p a then 1 else 0

theorem atMostOne {α : Type} (p : α → Bool) {l : List α}
    (h : l.Pairwise (fun a b => p a = true → p b = true → False)) :
    tally (unitPay p) l ≤ 1 := by
  induction h with
  | nil => exact Nat.zero_le _
  | @cons a l ha _ ih =>
    change (if p a then 1 else 0) + tally (unitPay p) l ≤ 1
    cases e : p a with
    | false => rw [ite_eq_right (by decide), Nat.zero_add]; exact ih
    | true =>
      have hz (b : _) (hb : b ∈ l) : unitPay p b = 0 := by
        unfold unitPay
        exact ite_eq_right (ha b hb e)
      rw [ite_eq_left rfl, tally_zero l _ hz]
      exact Nat.le_refl _

def incident (u : Nat) (x : Block) := unitPay (hasPoint u) x
def pairHit (u v : Nat) (x : Block) :=
  (decide (u ≠ v) && hasPoint u x) && hasPoint v x
def pairPay (u v : Nat) := unitPay (pairHit u v)

theorem singletonCommon {l : Block} {u v : Nat} (hu : u ∈ l) (hv : v ∈ l)
    (hl : l.length ≤ 1) : u = v := by
  cases l with
  | nil => cases hu
  | cons a l =>
    cases l with
    | nil => exact (singletonEq hu).trans (singletonEq hv).symm
    | cons b l => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hl))

theorem pairLimit (u v : Nat) (c : List Block)
    (h : c.Pairwise (fun x y => overlap x y ≤ 1)) : tally (pairPay u v) c ≤ 1 := by
  apply atMostOne
  apply h.imp
  intro x y hxy ha hb
  obtain ⟨au,ax⟩ := andParts ha
  obtain ⟨bu,bx⟩ := andParts hb
  have un := commonMember (member_of_has (andParts au).2) (andParts bu).2
  have vn := commonMember (member_of_has ax) bx
  exact (of_decide_eq_true (andParts au).1 : u ≠ v) (singletonCommon un vn hxy)

theorem lengthTally {α : Type} (x : List α) : x.length = tally (fun _ => 1) x := by
  rw [tally_const, Nat.mul_one]

theorem incidentCost (x : Block) (u : Nat) (hx : x.Sublist allPoints) (hl : x.length = 5) :
    4 * incident u x ≤ tally (fun v => pairPay u v x) allPoints := by
  cases hu : hasPoint u x with
  | false =>
    unfold incident unitPay
    rw [hu]; exact Nat.zero_le _
  | true =>
    have cost (v : Nat) (hv : v ∈ x) :
        1 ≤ unitPay (fun j => decide (u=j)) v + pairPay u v x := by
      unfold pairPay unitPay pairHit
      rw [hu, has_of_mem hv]
      change 1 ≤ (if decide (u=v) = true then 1 else 0) + _
      by_cases eq : u=v
      · subst v; rw [decide_eq_true rfl]; exact Nat.le_add_right _ _
      · rw [decide_eq_false eq, decide_eq_true eq]; exact Nat.le_refl _
    have a := Nat.le_trans (tally_mono x _ _ cost) (tally_sub hx _)
    rw [← lengthTally, hl, tally_plus] at a
    have unique : tally (unitPay (fun j => decide (u=j))) allPoints ≤ 1 := by
      apply atMostOne
      exact pointsSorted.imp (fun lt ha hb => Nat.ne_of_lt lt
        ((of_decide_eq_true ha).symm.trans (of_decide_eq_true hb)))
    have b := Nat.le_trans a (Nat.add_le_add_right unique _)
    rw [Nat.one_add] at b
    unfold incident unitPay
    rw [hu]
    exact Nat.le_of_succ_le_succ b

theorem tally_scale {α : Type} (k : Nat) (f : α → Nat) (l : List α) :
    k * tally f l = tally (fun a => k * f a) l := by
  induction l with
  | nil => exact Nat.mul_zero _
  | cons a l ih =>
    change k * (f a + tally f l) = k * f a + tally _ l
    rw [Nat.mul_add, ih]

def IsFiveLink (c : List Block) :=
  (∀ x ∈ c, x.Sublist allPoints ∧ x.length = 5) ∧ c.Pairwise (fun x y => overlap x y ≤ 1)

theorem link_point_degree_le_five (u : Nat) (c : List Block) (hc : IsFiveLink c) :
    tally (incident u) c ≤ 5 := by
  have h : 4 * tally (incident u) c ≤ 23 := by
    rw [tally_scale]
    apply Nat.le_trans (tally_mono c _ _ (fun x hx =>
      incidentCost x u (hc.1 x hx).1 (hc.1 x hx).2))
    rw [transpose]
    exact Nat.le_trans (tally_mono allPoints _ _ (fun v _ => pairLimit u v c hc.2)) (by decide)
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_not_ge
  intro ge
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left 4 ge) h) (by decide)

theorem a23_link_upper (c : List Block) (hc : IsFiveLink c) : c.length ≤ 23 := by
  have cost (x : Block) (hx : x ∈ c) : 5 ≤ tally (fun u => incident u x) allPoints := by
    have hl := (hc.1 x hx).2
    rw [← hl, lengthTally]
    apply Nat.le_trans _ (tally_sub (hc.1 x hx).1 _)
    apply tally_mono
    intro u hu
    unfold incident unitPay
    rw [has_of_mem hu]
    exact Nat.le_refl _
  have h := tally_mono c _ _ cost
  rw [tally_const, transpose] at h
  have h' := Nat.le_trans h (tally_mono allPoints _ (fun _ => 5)
    (fun u _ => link_point_degree_le_five u c hc))
  rw [Nat.mul_comm] at h'
  exact Nat.le_of_mul_le_mul_left (b := 23) h' (by decide)

def orderedBlocks (bs : List Block) :=
  bs.map (fun b => allPoints.filter (fun u => hasPoint u b))

theorem filteredSub (p : Nat → Bool) (l : Block) : (l.filter p).Sublist l := by
  induction l with
  | nil => exact .slnil
  | cons a l ih =>
    cases h : p a with
    | false => rw [List.filter_cons_of_neg (by rw [h]; decide)]; exact .cons _ ih
    | true => rw [List.filter_cons_of_pos h]; exact .cons_cons _ ih

theorem orderedSub {x : Block} (bs : List Block) (h : x ∈ orderedBlocks bs) :
    x.Sublist allPoints := by
  induction bs with
  | nil => cases h
  | cons b l ih =>
    cases h with
    | head => exact filteredSub _ _
    | tail _ h => exact ih h

theorem a23_link_attained : ∃ c : List Block, IsFiveLink c ∧ c.length = 23 := by
  refine ⟨orderedBlocks cyclicC1,⟨?_,?_⟩,rfl⟩
  · intro x hx
    exact ⟨orderedSub _ hx,of_decide_eq_true (all_of_allB (xs := orderedBlocks cyclicC1)
      (f := fun x => decide (x.length = 5)) (by decide +kernel) hx)⟩
  · exact (pairwise_of_pairsB (r := fun x y => decide (overlap x y ≤ 1))
      (orderedBlocks cyclicC1) (by decide +kernel)).imp (fun h => of_decide_eq_true h)
def pairFold (f : Nat → Nat → Nat) : Block → Nat
  | [] => 0
  | u :: l => tally (f u) l + pairFold f l
def chooseTwo : Nat → Nat
  | 0 => 0
  | n+1 => n + chooseTwo n
def touch (u v : Nat) (b : Block) := if hasPoint u b then incident v b else 0
def leaveAt (bs : List Block) (u v : Nat) :=
  if u=v then 0 else if tally (touch u v) bs = 0 then 1 else 0
def leaveEdges (bs : List Block) := pairFold (leaveAt bs)
def twoIntersections (x : Block) := tally (fun b => if overlap x b = 2 then 1 else 0)

theorem tally_eq {α : Type} (xs : List α) (f g : α → Nat) (h : ∀ a ∈ xs, f a = g a) :
    tally f xs = tally g xs :=
  Nat.le_antisymm (tally_mono xs f g (fun a ha => Nat.le_of_eq (h a ha)))
    (tally_mono xs g f (fun a ha => Nat.le_of_eq (h a ha).symm))

theorem pairs_eq (l : Block) (f g : Nat → Nat → Nat)
    (h : l.Pairwise (fun a b => f a b = g a b)) : pairFold f l = pairFold g l := by
  induction h with
  | nil => rfl
  | @cons a l ha _ ih =>
    change tally (f a) l + pairFold f l = tally (g a) l + pairFold g l
    rw [tally_eq _ _ _ ha, ih]

theorem pairsPlus (l : Block) (f g : Nat → Nat → Nat) :
    pairFold (fun a b => f a b + g a b) l = pairFold f l + pairFold g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change tally _ l + pairFold _ l = (tally _ l + pairFold _ l) + (tally _ l + pairFold _ l)
    rw [tally_plus, ih, Nat.add_assoc, ← Nat.add_assoc (tally (g a) l),
      Nat.add_comm (tally (g a) l) (pairFold f l), Nat.add_assoc (pairFold f l), Nat.add_assoc]

theorem totalPairs (l : Block) : pairFold (fun _ _ => 1) l = chooseTwo l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congr (congrArg Nat.add (lengthTally l).symm) ih

theorem incidentSum (b l : Block) : tally (fun u => incident u b) l = overlap l b := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    change (if hasPoint u b then 1 else 0) + tally _ l = ((u::l).filter (fun j => hasPoint j b)).length
    cases h : hasPoint u b with
    | true =>
      rw [List.filter_cons_of_pos (p := fun j => hasPoint j b) h, ite_eq_left rfl, Nat.one_add, ih]
      rfl
    | false =>
      rw [List.filter_cons_of_neg (p := fun j => hasPoint j b) (by rw [h]; decide),
        ite_eq_right (by decide), Nat.zero_add, ih]
      rfl

theorem countsTouch (b l : Block) :
    pairFold (fun u v => touch u v b) l = chooseTwo (overlap l b) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    change tally (fun v => if hasPoint u b then incident v b else 0) l + pairFold _ l =
      chooseTwo (((u::l).filter (fun j => hasPoint j b)).length)
    cases h : hasPoint u b with
    | true =>
      rw [List.filter_cons_of_pos (p := fun j => hasPoint j b) h, ih]
      exact congrArg (fun n => n + chooseTwo (overlap l b)) (incidentSum b l)
    | false =>
      rw [List.filter_cons_of_neg (p := fun j => hasPoint j b) (by rw [h]; decide),
        tally_zero l (fun v => if false = true then incident v b else 0) (fun _ _ => rfl),
        Nat.zero_add, ih]
      rfl

theorem link_incidence_identity (x : Block) (bs : List Block) :
    tally (overlap x) bs = tally (fun u => tally (incident u) bs) x := by
  rw [transpose]
  exact tally_eq bs _ _ (fun b _ => (incidentSum b x).symm)

theorem tally_filtered {α : Type} (p : α → Bool) (l : List α) :
    tally (unitPay p) l = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (if p a then 1 else 0) + tally _ l = _
    cases h : p a with
    | true => rw [List.filter_cons_of_pos h, ite_eq_left rfl, Nat.one_add, ih]; rfl
    | false => rw [List.filter_cons_of_neg (by rw [h]; decide), ite_eq_right (by decide), Nat.zero_add, ih]

theorem cyclic_sixset_incidence (x : Block) (hs : SixSet x) : tally (overlap x) cyclicC1 = 30 := by
  rw [link_incidence_identity]
  have eq (u : Nat) (hu : u ∈ x) : tally (incident u) cyclicC1 = 5 := by
    have lt : u < 23 := of_decide_eq_true (all_of_allB (xs := allPoints)
      (f := fun i => decide (i<23)) (by decide) (hs.1.subset hu))
    exact (tally_filtered _ _).trans (cyclicC1_uniform_degree5 u lt)
  rw [tally_eq x _ (fun _ => 5) eq, tally_const, hs.2]

theorem chooseSmall (n : Nat) (hn : n ≤ 2) :
    chooseTwo n = (if n=2 then 1 else 0) := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      have eq := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hn))
      subst n; rfl

theorem foldTranspose (bs : List Block) (x : Block) :
    tally (fun b => pairFold (fun u v => touch u v b) x) bs =
    pairFold (fun u v => tally (touch u v) bs) x := by
  induction x with
  | nil => exact tally_zero bs _ (fun _ _ => rfl)
  | cons a l ih =>
    change tally (fun b => tally _ l + pairFold _ l) bs = tally _ l + pairFold _ l
    rw [tally_plus, ih, transpose]

theorem touchLimit {u v : Nat} (ne : u ≠ v) (bs : List Block)
    (hp : bs.Pairwise (fun x y => overlap x y ≤ 1)) : tally (touch u v) bs ≤ 1 := by
  apply Nat.le_trans _ (pairLimit u v bs hp)
  apply tally_mono
  intro b _
  unfold touch incident pairPay unitPay pairHit
  rw [decide_eq_true ne]
  cases hasPoint u b <;> cases hasPoint v b <;> decide

theorem link_pairs_partition (x : Block) (hs : SixSet x) (bs : List Block)
    (hp : bs.Pairwise (fun a b => overlap a b ≤ 1)) (hc : ∀ b ∈ bs, overlap x b ≤ 2) :
    twoIntersections x bs + leaveEdges bs x = 15 := by
  have n2 : twoIntersections x bs = pairFold (fun u v => tally (touch u v) bs) x := by
    rw [← foldTranspose]
    exact tally_eq bs _ _ (fun b hb => ((countsTouch b x).trans
      (chooseSmall _ (hc b hb))).symm)
  rw [n2]
  unfold leaveEdges
  rw [← pairsPlus]
  have pf := List.Pairwise.sublist hs.1 pointsSorted
  have eq : pairFold (fun u v => tally (touch u v) bs + leaveAt bs u v) x =
      pairFold (fun _ _ => 1) x := by
    apply pairs_eq
    apply pf.imp
    intro a b lt
    have lim := touchLimit (Nat.ne_of_lt lt) bs hp
    unfold leaveAt
    rw [ite_eq_right (Nat.ne_of_lt lt)]
    cases h : tally (touch a b) bs with
    | zero => rfl
    | succ n =>
      rw [h] at lim
      have en := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ lim)
      subst n; rfl
  rw [eq, totalPairs, hs.2]
  rfl

theorem leaveSymm (bs : List Block) (u v : Nat) : leaveAt bs u v = leaveAt bs v u := by
  unfold leaveAt
  by_cases h : u=v
  · subst v; rfl
  · rw [ite_eq_right h, ite_eq_right (show v ≠ u from fun e => h e.symm)]
    have eq : tally (touch u v) bs = tally (touch v u) bs := by
      apply tally_eq
      intro b _
      unfold touch incident unitPay
      cases hasPoint u b <;> cases hasPoint v b <;> rfl
    rw [eq]

theorem doubleEdges (bs : List Block) (x : Block) :
    tally (fun u => tally (leaveAt bs u) x) x = 2 * leaveEdges bs x := by
  induction x with
  | nil => rfl
  | cons a l ih =>
    change (leaveAt bs a a + tally (leaveAt bs a) l) +
      tally (fun u => leaveAt bs u a + tally (leaveAt bs u) l) l =
      2 * (tally (leaveAt bs a) l + leaveEdges bs l)
    rw [show leaveAt bs a a = 0 from ite_eq_left rfl, Nat.zero_add, tally_plus, ih,
      tally_eq l (fun u => leaveAt bs u a) (leaveAt bs a) (fun u _ => leaveSymm bs u a),
      ← Nat.add_assoc, Nat.mul_add, Nat.two_mul (tally (leaveAt bs a) l)]

theorem cyclic_leave_degree_two (u : Nat) (hu : u<23) : tally (leaveAt cyclicC1 u) allPoints = 2 :=
  of_decide_eq_true (rangeAll (fun i => decide (tally (leaveAt cyclicC1 i) allPoints = 2))
    23 (by decide +kernel) u hu)

theorem cyclic_sixset_leave (x : Block) (hs : SixSet x) (hc : Compatible x) :
    twoIntersections x cyclicC1 + leaveEdges cyclicC1 x = 15 ∧
    leaveEdges cyclicC1 x ≤ 6 ∧ 9 ≤ twoIntersections x cyclicC1 ∧ twoIntersections x cyclicC1 ≤ 15 := by
  have eq := link_pairs_partition x hs cyclicC1 cyclicC1_pairwise_overlap_le1 hc
  have tot : 2 * leaveEdges cyclicC1 x ≤ 2*6 := by
    rw [← doubleEdges]
    have h (u : Nat) (hu : u ∈ x) : tally (leaveAt cyclicC1 u) x ≤ 2 := by
      have lt : u < 23 := of_decide_eq_true (all_of_allB (xs := allPoints)
        (f := fun i => decide (i<23)) (by decide) (hs.1.subset hu))
      rw [← cyclic_leave_degree_two u lt]
      exact tally_sub hs.1 _
    have hz := tally_mono x _ (fun _ => 2) h
    rw [tally_const, hs.2] at hz
    exact hz
  have le := Nat.le_of_mul_le_mul_left tot (by decide)
  exact ⟨eq,le,(deg23_leave_regularity _ _ eq le).2.2.2.2.2⟩
theorem cyclic_weight_cover (x : Block) (hx : SixSet x) (hc : Compatible x) :
    1000 ≤ orbitWeightSum x := by
  have floor : 1000 ≤ tally fee (triangles x) := by
    obtain ⟨s,i,b,c,d,e,eq,ha,hb,hc',hd,he⟩ := bases x hx
    rw [eq, six_charge]
    exact sliced_bound i b c d e ha hb hc' hd he
  exact Nat.le_trans floor (tally_mono _ _ _ (fun _ h => Nat.le_of_eq (fee_paid hx hc h)))

theorem goodOrBad (x : Block) (bs : List Block) :
    (∀ b ∈ bs, overlap x b ≤ 2) ∨ ∃ b ∈ bs, 3 ≤ overlap x b := by
  induction bs with
  | nil => exact .inl (fun _ h => nomatch h)
  | cons a l ih =>
    cases Nat.decLe (overlap x a) 2 with
    | isFalse h => exact .inr ⟨a,.head _,Nat.lt_of_not_ge h⟩
    | isTrue h =>
      rcases ih with ok | ⟨b,hm,hb⟩
      · apply Or.inl
        intro b hm
        cases hm with
        | head => exact h
        | tail _ hm => exact ok b hm
      · exact .inr ⟨b,.tail _ hm,hb⟩

theorem cyclic_sixset_dichotomy (x : Block) (hx : SixSet x) :
    (∃ b ∈ cyclicC1, 3 ≤ overlap x b) ∨ 1000 ≤ orbitWeightSum x := by
  rcases goodOrBad x cyclicC1 with ok | bad
  · exact .inr (cyclic_weight_cover x hx ok)
  · exact .inl bad

def IsValidCyclicExtension (c : List Block) :=
  (∀ x ∈ c, SixSet x ∧ Compatible x) ∧ c.Pairwise (fun x y => overlap x y ≤ 2)

theorem cyclicC1_extension_le_59 (c : List Block) (hc : IsValidCyclicExtension c) :
    c.length ≤ 59 := by
  have credit (x : Block) (hx : x ∈ c) :
      1000 ≤ tally (fun t => debit (payout t) t x) (triangles allPoints) := by
    obtain ⟨hs,ok⟩ := hc.1 x hx
    apply Nat.le_trans (cyclic_weight_cover x hs ok)
    apply Nat.le_trans _ (tally_sub (triSub hs.1) _)
    apply tally_mono
    intro t ht
    unfold debit
    rw [inside_face ht, ite_eq_left rfl]
    exact Nat.le_refl _
  have h := weighted_triple_packing_bound c (triangles allPoints) id payout 1000 hc.2
    (fun _ ht => properRow ht) credit
  rw [dual1000_mass, Nat.mul_comm] at h
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_not_ge
  intro ge
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left 1000 ge) h) (by decide)

theorem cyclicC1_total_le_82_le_88 (c : List Block) (hc : IsValidCyclicExtension c) :
    23+c.length ≤ 82 ∧ 23+c.length ≤ 88 := by
  have h := Nat.add_le_add_left (cyclicC1_extension_le_59 c hc) 23
  exact ⟨h,Nat.le_trans h (by decide)⟩

end CyclicLink
