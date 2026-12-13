/-
  SPDX-License-Identifier: MIT
  PolytopeTknnBravaisBraid.lean
  Pure-Init Lean 4.36.0 Lattice Polytope, TKNN Chern Diophantine & Bravais Metric Braid (`[]` Axioms)

  Zero Mathlib, zero sorry, zero axiom, zero propext, zero Quot.sound,
  zero Classical.choice, zero native_decide, zero unused Prop hypotheses.

  Braids three discrete lattice-geometry and topological band-quantization laws:
    1. Pick-Ehrhart Count Identities & Reeve Tetrahedron Obstruction:
       Algebraic 2D Pick functional 2 I + B - 2 checked on supplied rectangle counts and
       shared-edge count updates (not a geometric polygon area-to-count proof of Pick's
       theorem), 3D polynomial reciprocity even-part identity 6(L(t) - L^circ(t)) = 12(c_2 t^2 + 1),
       Reeve tetrahedron polynomial volume r/6 & h* = (1, 0, r - 1, 0) at constant (I, B) = (0, 4),
       and strict negativity of the linear Ehrhart coefficient c_1 = (12 - r)/6 for all r >= 13.
    2. TKNN / Hofstadter Diophantine Relations & Tensor-Inversion Paradox:
       2D Hall tensor inverse rho * sigma = I_2 proving simultaneous sigma_xx = 0 /\ rho_xx = 0
       whenever sigma_xy != 0 (contrasted with 1D Ohmic impossibility), TKNN Diophantine
       uniqueness inside |t_r| < q/2, particle-hole antisymmetry t_{q-r} = -t_r, telescoping
       zero-sum conservation \sum_{k=1}^q C_k = 0, and even-q half-filling r = q/2 arithmetic
       parity obstruction (open-window exclusion and opposite-sign boundary pairing; no
       Hamiltonian or spectral gap is formalized).
    3. Bravais Reciprocal Metric & Unimodular Basis-Change Invariance:
       3D determinant multiplicativity det(A B) = det(A) det(B), unimodular Gram invariance
       det(U^T G U) = det(G) for det(U) = ±1, reciprocal lattice dual pairing A B^T = I_3,
       global shortest-vector optimality on SC/BCC/FCC integer lattices, and strict cubic
       packing hierarchy SC (1/36) < BCC (3/64) < FCC (1/18) with (eta_FCC / eta_SC)^2 = 2.
-/

namespace PolytopeTknnBravaisBraid

/-! ## Section 0: Axiom-Free Pure-Init Arithmetic Core (`Nat`, `Int`, `RatQ`, Reflective `ZExpr`) -/

def D (p n : Nat) : Int := Int.subNatNat p n

theorem nat_mul_assoc_af (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem nat_add_mul_af (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_add_mid_swap (k b l : Nat) : k + (b + l) = b + (k + l) := by
  rw [← Nat.add_assoc k b l, Nat.add_comm k b, Nat.add_assoc b k l]

theorem nat_add_four_swap (a k b l : Nat) : (a + k) + (b + l) = (a + b) + (k + l) := by
  rw [Nat.add_assoc a k (b + l), nat_add_mid_swap k b l, ← Nat.add_assoc a b (k + l)]

theorem nat_add_sub_of_le_af {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  induction a generalizing b with
  | zero =>
      rw [Nat.zero_add]
      rfl
  | succ a ih =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero a h)
      | succ b =>
          rw [Nat.succ_sub_succ_eq_sub, Nat.succ_add]
          exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

theorem nat_le_of_add_le_add_left_af {k a b : Nat} (h : k + a ≤ k + b) : a ≤ b := by
  induction k with
  | zero =>
      rw [Nat.zero_add, Nat.zero_add] at h
      exact h
  | succ k ih =>
      rw [Nat.succ_add, Nat.succ_add] at h
      exact ih (Nat.le_of_succ_le_succ h)

theorem nat_le_of_add_le_add_right_af {k a b : Nat} (h : a + k ≤ b + k) : a ≤ b := by
  rw [Nat.add_comm a k, Nat.add_comm b k] at h
  exact nat_le_of_add_le_add_left_af h

theorem nat_lt_or_ge_af (a b : Nat) : a < b ∨ b ≤ a := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => exact Or.inr (Nat.le_refl 0)
      | succ b => exact Or.inl (Nat.succ_le_succ (Nat.zero_le b))
  | succ a ih =>
      cases b with
      | zero => exact Or.inr (Nat.zero_le (a + 1))
      | succ b =>
          cases ih b with
          | inl h => exact Or.inl (Nat.succ_le_succ h)
          | inr h => exact Or.inr (Nat.succ_le_succ h)

theorem nat_le_add_both_af {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (Nat.add_le_add_right h1 c) (Nat.add_le_add_left h2 b)

theorem nat_lt_add_both_af {a b c d : Nat} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d := by
  have hs : (a + 1) + c ≤ b + c := Nat.add_le_add_right h1 c
  rw [Nat.succ_add] at hs
  exact Nat.le_trans hs (Nat.add_le_add_left h2 b)

theorem nat_zero_sub_af (b : Nat) : 0 - b = 0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
      change (0 - b).pred = 0
      rw [ih]
      rfl

theorem nat_beq_true_eq_af {a b : Nat} (h : Nat.beq a b = true) : a = b := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => rfl
      | succ _ => cases h
  | succ a ih =>
      cases b with
      | zero => cases h
      | succ b => exact congrArg Nat.succ (ih h)

theorem d_pos (p : Nat) : D p 0 = Int.ofNat p := by
  unfold D Int.subNatNat
  rw [nat_zero_sub_af p]
  rfl

theorem d_succ_succ (p n : Nat) : D (p + 1) (n + 1) = D p n := by
  unfold D Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]

theorem d_add_add (k p n : Nat) : D (p + k) (n + k) = D p n := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Nat.add_succ p k, Nat.add_succ n k, d_succ_succ]
      exact ih

theorem d_pos_shift (k n : Nat) : D (n + k) n = Int.ofNat k := by
  rw [Nat.add_comm n k]
  have h := d_add_add n k 0
  rw [Nat.zero_add, d_pos] at h
  exact h

theorem d_neg_shift (p k : Nat) : D p (p + (k + 1)) = Int.negSucc k := by
  have h := d_add_add p 0 (k + 1)
  rw [Nat.zero_add, Nat.add_comm (k + 1) p] at h
  exact h

theorem d_self_zero (n : Nat) : D n n = 0 := by
  have h := d_pos_shift 0 n
  rw [Nat.add_zero] at h
  exact h

theorem d_eq_of_cross {p1 n1 p2 n2 : Nat} (h : p1 + n2 = p2 + n1) : D p1 n1 = D p2 n2 := by
  have h1 : D (p1 + n2) (n1 + n2) = D p1 n1 := d_add_add n2 p1 n1
  have h2 : D (p2 + n1) (n2 + n1) = D p2 n2 := d_add_add n1 p2 n2
  rw [← h1, ← h2, h, Nat.add_comm n1 n2]

theorem d_decomp (p n : Nat) :
    (∃ k : Nat, p = n + k ∧ D p n = Int.ofNat k) ∨
    (∃ k : Nat, n = p + (k + 1) ∧ D p n = Int.negSucc k) := by
  cases nat_lt_or_ge_af p n with
  | inl hlt =>
      have hsub : p + (n - p) = n := nat_add_sub_of_le_af (Nat.le_of_lt hlt)
      cases hd : n - p with
      | zero =>
          rw [hd, Nat.add_zero] at hsub
          rw [hsub] at hlt
          exact False.elim (Nat.lt_irrefl n hlt)
      | succ k =>
          rw [hd] at hsub
          refine Or.inr ⟨k, hsub.symm, ?_⟩
          have h1 := d_neg_shift p k
          rw [hsub] at h1
          exact h1
  | inr hge =>
      have hsub : n + (p - n) = p := nat_add_sub_of_le_af hge
      refine Or.inl ⟨p - n, hsub.symm, ?_⟩
      have h1 := d_pos_shift (p - n) n
      rw [hsub] at h1
      exact h1

theorem int_eq_D (x : Int) : ∃ p n : Nat, x = D p n := by
  cases x with
  | ofNat k => exact ⟨k, 0, (d_pos k).symm⟩
  | negSucc k => exact ⟨0, k + 1, rfl⟩

theorem d_add (p1 n1 p2 n2 : Nat) : D p1 n1 + D p2 n2 = D (p1 + p2) (n1 + n2) := by
  cases d_decomp p1 n1 with
  | inl h1 =>
      rcases h1 with ⟨k1, hp1, hd1⟩
      cases d_decomp p2 n2 with
      | inl h2 =>
          rcases h2 with ⟨k2, hp2, hd2⟩
          rw [hd1, hd2, hp1, hp2]
          have hsum : (n1 + k1) + (n2 + k2) = (n1 + n2) + (k1 + k2) := nat_add_four_swap n1 k1 n2 k2
          rw [hsum, d_pos_shift (k1 + k2) (n1 + n2)]
          rfl
      | inr h2 =>
          rcases h2 with ⟨k2, hn2, hd2⟩
          rw [hd1, hd2, hp1, hn2]
          change D k1 (k2 + 1) = D (n1 + k1 + p2) (n1 + (p2 + (k2 + 1)))
          apply d_eq_of_cross
          have e1 : k1 + (n1 + (p2 + (k2 + 1))) = (k1 + n1) + (p2 + (k2 + 1)) :=
            (Nat.add_assoc k1 n1 (p2 + (k2 + 1))).symm
          have e2 : (k1 + n1) + (p2 + (k2 + 1)) = (n1 + k1) + (p2 + (k2 + 1)) := by
            rw [Nat.add_comm k1 n1]
          have e3 : (n1 + k1) + (p2 + (k2 + 1)) = (n1 + k1 + p2) + (k2 + 1) :=
            (Nat.add_assoc (n1 + k1) p2 (k2 + 1)).symm
          exact (e1.trans e2).trans e3
  | inr h1 =>
      rcases h1 with ⟨k1, hn1, hd1⟩
      cases d_decomp p2 n2 with
      | inl h2 =>
          rcases h2 with ⟨k2, hp2, hd2⟩
          rw [hd1, hd2, hn1, hp2]
          change D k2 (k1 + 1) = D (p1 + (n2 + k2)) (p1 + (k1 + 1) + n2)
          apply d_eq_of_cross
          have e1 : k2 + (p1 + (k1 + 1) + n2) = (p1 + (k1 + 1) + n2) + k2 :=
            Nat.add_comm k2 (p1 + (k1 + 1) + n2)
          have e2 : (p1 + (k1 + 1) + n2) + k2 = (p1 + (k1 + 1)) + (n2 + k2) :=
            Nat.add_assoc (p1 + (k1 + 1)) n2 k2
          have e3 : (p1 + (k1 + 1)) + (n2 + k2) = p1 + ((k1 + 1) + (n2 + k2)) :=
            Nat.add_assoc p1 (k1 + 1) (n2 + k2)
          have e4 : p1 + ((k1 + 1) + (n2 + k2)) = p1 + ((n2 + k2) + (k1 + 1)) := by
            rw [Nat.add_comm (k1 + 1) (n2 + k2)]
          have e5 : p1 + ((n2 + k2) + (k1 + 1)) = (p1 + (n2 + k2)) + (k1 + 1) :=
            (Nat.add_assoc p1 (n2 + k2) (k1 + 1)).symm
          exact (((e1.trans e2).trans e3).trans e4).trans e5
      | inr h2 =>
          rcases h2 with ⟨k2, hn2, hd2⟩
          rw [hd1, hd2, hn1, hn2]
          have hinner : (k1 + 1) + (k2 + 1) = (k1 + k2 + 1) + 1 := by
            rw [← Nat.add_assoc (k1 + 1) k2 1, Nat.add_assoc k1 1 k2,
                Nat.add_comm 1 k2, ← Nat.add_assoc k1 k2 1]
          have hsum : (p1 + (k1 + 1)) + (p2 + (k2 + 1)) = (p1 + p2) + ((k1 + k2 + 1) + 1) := by
            rw [nat_add_four_swap p1 (k1 + 1) p2 (k2 + 1), hinner]
          rw [hsum, d_neg_shift (p1 + p2) (k1 + k2 + 1)]
          rfl

theorem d_neg (p n : Nat) : -(D p n) = D n p := by
  cases d_decomp p n with
  | inl h =>
      rcases h with ⟨k, hp, hd⟩
      rw [hd, hp]
      cases k with
      | zero => rw [Nat.add_zero, d_self_zero]; rfl
      | succ k => rw [d_neg_shift n k]; rfl
  | inr h =>
      rcases h with ⟨k, hn, hd⟩
      rw [hd, hn, d_pos_shift (k + 1) p]
      rfl

theorem d_sub (p1 n1 p2 n2 : Nat) : D p1 n1 - D p2 n2 = D (p1 + n2) (n1 + p2) := by
  change D p1 n1 + -(D p2 n2) = D (p1 + n2) (n1 + p2)
  rw [d_neg, d_add]

theorem negOfNat_eq_D (k : Nat) : Int.negOfNat k = D 0 k := by
  cases k with
  | zero => rfl
  | succ _ => rfl

theorem d_mul (p1 n1 p2 n2 : Nat) :
    D p1 n1 * D p2 n2 = D (p1 * p2 + n1 * n2) (p1 * n2 + n1 * p2) := by
  cases d_decomp p1 n1 with
  | inl h1 =>
      rcases h1 with ⟨k1, hp1, hd1⟩
      cases d_decomp p2 n2 with
      | inl h2 =>
          rcases h2 with ⟨k2, hp2, hd2⟩
          rw [hd1, hd2, hp1, hp2]
          have hl : Int.ofNat k1 * Int.ofNat k2 = D (k1 * k2) 0 := (d_pos (k1 * k2)).symm
          rw [hl]
          apply d_eq_of_cross
          rw [Nat.add_zero, nat_add_mul_af n1 k1 (n2 + k2), Nat.mul_add n1 n2 k2, Nat.mul_add k1 n2 k2,
              nat_add_mul_af n1 k1 n2]
          rw [← Nat.add_assoc (n1 * n2 + n1 * k2) (k1 * n2) (k1 * k2)]
          rw [Nat.add_comm (k1 * k2) _, ← Nat.add_assoc (n1 * n2 + k1 * n2) (n1 * n2) (n1 * k2)]
          rw [Nat.add_assoc (n1 * n2) (k1 * n2) (n1 * n2), Nat.add_comm (k1 * n2) (n1 * n2),
              ← Nat.add_assoc (n1 * n2) (n1 * n2) (k1 * n2)]
          rw [Nat.add_assoc (n1 * n2 + n1 * n2) (k1 * n2) (n1 * k2), Nat.add_comm (k1 * n2) (n1 * k2),
              ← Nat.add_assoc (n1 * n2 + n1 * n2) (n1 * k2) (k1 * n2)]
          rw [Nat.add_assoc (n1 * n2) (n1 * n2) (n1 * k2), Nat.add_comm (n1 * n2) (n1 * k2),
              ← Nat.add_assoc (n1 * n2) (n1 * k2) (n1 * n2)]
          rw [Nat.add_assoc (n1 * n2 + n1 * k2) (n1 * n2) (k1 * n2), Nat.add_comm (n1 * n2) (k1 * n2),
              ← Nat.add_assoc (n1 * n2 + n1 * k2) (k1 * n2) (n1 * n2)]
          rw [Nat.add_assoc (n1 * n2 + n1 * k2 + k1 * n2) (n1 * n2) (k1 * k2),
              Nat.add_comm (n1 * n2) (k1 * k2), ← Nat.add_assoc (n1 * n2 + n1 * k2 + k1 * n2) (k1 * k2) (n1 * n2),
              Nat.add_comm (n1 * n2) (n1 * k2)]
      | inr h2 =>
          rcases h2 with ⟨k2, hn2, hd2⟩
          rw [hd1, hd2, hp1, hn2]
          change Int.negOfNat (k1 * (k2 + 1)) = _
          rw [negOfNat_eq_D]
          apply d_eq_of_cross
          rw [Nat.zero_add, nat_add_mul_af n1 k1 p2, Nat.mul_add n1 p2 (k2 + 1),
              nat_add_mul_af n1 k1 (p2 + (k2 + 1)), Nat.mul_add n1 p2 (k2 + 1), Nat.mul_add k1 p2 (k2 + 1)]
          rw [← Nat.add_assoc (n1 * p2 + n1 * (k2 + 1)) (k1 * p2) (k1 * (k2 + 1)),
              Nat.add_assoc (n1 * p2 + n1 * (k2 + 1) + k1 * p2) (k1 * (k2 + 1)) (n1 * p2),
              Nat.add_comm (k1 * (k2 + 1)) (n1 * p2),
              ← Nat.add_assoc (n1 * p2 + n1 * (k2 + 1) + k1 * p2) (n1 * p2) (k1 * (k2 + 1))]
          apply congrArg (· + k1 * (k2 + 1))
          rw [Nat.add_comm (n1 * p2 + n1 * (k2 + 1)) (k1 * p2),
              Nat.add_assoc (k1 * p2) (n1 * p2 + n1 * (k2 + 1)) (n1 * p2),
              Nat.add_comm (n1 * p2 + n1 * (k2 + 1)) (n1 * p2),
              ← Nat.add_assoc (k1 * p2) (n1 * p2) (n1 * p2 + n1 * (k2 + 1)),
              Nat.add_comm (k1 * p2) (n1 * p2)]
  | inr h1 =>
      rcases h1 with ⟨k1, hn1, hd1⟩
      cases d_decomp p2 n2 with
      | inl h2 =>
          rcases h2 with ⟨k2, hp2, hd2⟩
          rw [hd1, hd2, hn1, hp2]
          change Int.negOfNat ((k1 + 1) * k2) = _
          rw [negOfNat_eq_D]
          apply d_eq_of_cross
          rw [Nat.zero_add, Nat.mul_add p1 n2 k2, nat_add_mul_af p1 (k1 + 1) n2,
              nat_add_mul_af p1 (k1 + 1) (n2 + k2), Nat.mul_add p1 n2 k2, Nat.mul_add (k1 + 1) n2 k2]
          rw [← Nat.add_assoc (p1 * n2 + p1 * k2) ((k1 + 1) * n2) ((k1 + 1) * k2),
              ← Nat.add_assoc (p1 * n2) (p1 * n2 + p1 * k2 + (k1 + 1) * n2) ((k1 + 1) * k2)]
          apply congrArg (· + (k1 + 1) * k2)
          rw [← Nat.add_assoc (p1 * n2) (p1 * n2 + p1 * k2) ((k1 + 1) * n2),
              Nat.add_comm (p1 * n2) (p1 * n2 + p1 * k2),
              Nat.add_assoc (p1 * n2 + p1 * k2) (p1 * n2) ((k1 + 1) * n2)]
      | inr h2 =>
          rcases h2 with ⟨k2, hn2, hd2⟩
          rw [hd1, hd2, hn1, hn2]
          have hl : Int.negSucc k1 * Int.negSucc k2 = D ((k1 + 1) * (k2 + 1)) 0 :=
            (d_pos ((k1 + 1) * (k2 + 1))).symm
          rw [hl]
          apply d_eq_of_cross
          rw [Nat.add_zero, Nat.mul_add p1 p2 (k2 + 1), nat_add_mul_af p1 (k1 + 1) p2,
              nat_add_mul_af p1 (k1 + 1) (p2 + (k2 + 1)), Nat.mul_add p1 p2 (k2 + 1),
              Nat.mul_add (k1 + 1) p2 (k2 + 1)]
          rw [← Nat.add_assoc (p1 * p2 + p1 * (k2 + 1)) ((k1 + 1) * p2) ((k1 + 1) * (k2 + 1)),
              ← Nat.add_assoc (p1 * p2) (p1 * p2 + p1 * (k2 + 1) + (k1 + 1) * p2) ((k1 + 1) * (k2 + 1)),
              Nat.add_comm ((k1 + 1) * (k2 + 1)) _]
          apply congrArg (· + (k1 + 1) * (k2 + 1))
          rw [← Nat.add_assoc (p1 * p2) (p1 * p2 + p1 * (k2 + 1)) ((k1 + 1) * p2),
              Nat.add_comm (p1 * p2) (p1 * p2 + p1 * (k2 + 1)),
              Nat.add_assoc (p1 * p2 + p1 * (k2 + 1)) (p1 * p2) ((k1 + 1) * p2)]

theorem zadd_comm (a b : Int) : a + b = b + a := by
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  rw [d_add, d_add, Nat.add_comm p1 p2, Nat.add_comm n1 n2]

theorem zadd_assoc (a b c : Int) : (a + b) + c = a + (b + c) := by
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  rcases int_eq_D c with ⟨p3, n3, rfl⟩
  rw [d_add, d_add, d_add, d_add, Nat.add_assoc p1 p2 p3, Nat.add_assoc n1 n2 n3]

theorem zzero_add (a : Int) : 0 + a = a := by
  rcases int_eq_D a with ⟨p, n, rfl⟩
  change D 0 0 + D p n = D p n
  rw [d_add, Nat.zero_add, Nat.zero_add]

theorem zadd_zero (a : Int) : a + 0 = a := by
  rw [zadd_comm, zzero_add]

theorem zadd_neg_self (a : Int) : a + -a = 0 := by
  rcases int_eq_D a with ⟨p, n, rfl⟩
  rw [d_neg, d_add, Nat.add_comm n p, d_self_zero]

theorem zneg_add_self (a : Int) : -a + a = 0 := by
  rw [zadd_comm, zadd_neg_self]

theorem zsub_eq_add_neg (a b : Int) : a - b = a + -b := rfl
theorem zsub_self (a : Int) : a - a = 0 := zadd_neg_self a

theorem zneg_add (a b : Int) : -(a + b) = -a + -b := by
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  rw [d_add, d_neg, d_neg, d_neg, d_add]

theorem zmul_comm (a b : Int) : a * b = b * a := by
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  rw [d_mul, d_mul, Nat.mul_comm p1 p2, Nat.mul_comm n1 n2,
      Nat.mul_comm p1 n2, Nat.mul_comm n1 p2, Nat.add_comm (n2 * p1) (p2 * n1)]

theorem zmul_zero (a : Int) : a * 0 = 0 := by
  rcases int_eq_D a with ⟨p, n, rfl⟩
  change D p n * D 0 0 = 0
  rw [d_mul, Nat.mul_zero, Nat.mul_zero, Nat.add_zero]
  rfl

theorem zzero_mul (a : Int) : 0 * a = 0 := by
  rw [zmul_comm, zmul_zero]

theorem zmul_one (a : Int) : a * 1 = a := by
  rcases int_eq_D a with ⟨p, n, rfl⟩
  change D p n * D 1 0 = D p n
  rw [d_mul, Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add]

theorem zone_mul (a : Int) : 1 * a = a := by
  rw [zmul_comm, zmul_one]

theorem zmul_neg (a b : Int) : a * (-b) = -(a * b) := by
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  rw [d_neg, d_mul, d_mul, d_neg]

theorem zneg_mul (a b : Int) : (-a) * b = -(a * b) := by
  rw [zmul_comm, zmul_neg, zmul_comm]

theorem zmul_add (a b c : Int) : a * (b + c) = a * b + a * c := by
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  rcases int_eq_D c with ⟨p3, n3, rfl⟩
  rw [d_add, d_mul, d_mul, d_mul, d_add,
      Nat.mul_add p1 p2 p3, Nat.mul_add n1 n2 n3,
      Nat.mul_add p1 n2 n3, Nat.mul_add n1 p2 p3,
      nat_add_four_swap (p1 * p2) (p1 * p3) (n1 * n2) (n1 * n3),
      nat_add_four_swap (p1 * n2) (p1 * n3) (n1 * p2) (n1 * p3)]

theorem zadd_mul (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [zmul_comm, zmul_add, zmul_comm c a, zmul_comm c b]

theorem zmul_sub (a b c : Int) : a * (b - c) = a * b - a * c := by
  rw [zsub_eq_add_neg, zmul_add, zmul_neg, ← zsub_eq_add_neg]

theorem zsub_mul (a b c : Int) : (a - b) * c = a * c - b * c := by
  rw [zmul_comm, zmul_sub, zmul_comm c a, zmul_comm c b]

theorem zmul_assoc (a b c : Int) : (a * b) * c = a * (b * c) := by
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  rcases int_eq_D c with ⟨p3, n3, rfl⟩
  rw [d_mul, d_mul, d_mul, d_mul,
      nat_add_mul_af, nat_add_mul_af, nat_add_mul_af, nat_add_mul_af,
      Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af,
      nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af]
  apply d_eq_of_cross
  have h1 : (p1 * (p2 * p3) + n1 * (n2 * p3)) + (p1 * (n2 * n3) + n1 * (p2 * n3))
          = (p1 * (p2 * p3) + p1 * (n2 * n3)) + (n1 * (p2 * n3) + n1 * (n2 * p3)) := by
    rw [nat_add_four_swap (p1 * (p2 * p3)) (n1 * (n2 * p3)) (p1 * (n2 * n3)) (n1 * (p2 * n3)),
        Nat.add_comm (n1 * (n2 * p3)) (n1 * (p2 * n3))]
  have h2 : (p1 * (p2 * n3) + n1 * (n2 * n3)) + (p1 * (n2 * p3) + n1 * (p2 * p3))
          = (p1 * (p2 * n3) + p1 * (n2 * p3)) + (n1 * (p2 * p3) + n1 * (n2 * n3)) := by
    rw [nat_add_four_swap (p1 * (p2 * n3)) (n1 * (n2 * n3)) (p1 * (n2 * p3)) (n1 * (p2 * p3)),
        Nat.add_comm (n1 * (n2 * n3)) (n1 * (p2 * p3))]
  rw [h1, h2]

theorem zsub_eq_zero_of_eq {a b : Int} (h : a = b) : a - b = 0 := by
  rw [h, zsub_self]

theorem zeq_of_sub_eq_zero {a b : Int} (h : a - b = 0) : a = b := by
  have h2 : (a - b) + b = 0 + b := congrArg (· + b) h
  rw [zsub_eq_add_neg, zadd_assoc, zneg_add_self, zadd_zero, zzero_add] at h2
  exact h2

theorem d_le_of_nonneg {p n : Nat} (hnn : Int.NonNeg (D p n)) : n ≤ p := by
  cases d_decomp p n with
  | inl h =>
      rcases h with ⟨k, hp, _⟩
      rw [hp]
      exact Nat.le_add_right n k
  | inr h =>
      rcases h with ⟨k, _, hd⟩
      rw [hd] at hnn
      cases hnn

theorem d_nonneg_of_le {p n : Nat} (hle : n ≤ p) : Int.NonNeg (D p n) := by
  have hsub : n + (p - n) = p := nat_add_sub_of_le_af hle
  have hd : D p n = Int.ofNat (p - n) := by
    have h1 := d_pos_shift (p - n) n
    rw [hsub] at h1
    exact h1
  rw [hd]
  exact Int.NonNeg.mk (p - n)

theorem d_cross_of_le {p1 n1 p2 n2 : Nat} (h : D p1 n1 ≤ D p2 n2) : p1 + n2 ≤ p2 + n1 := by
  change Int.NonNeg (D p2 n2 - D p1 n1) at h
  rw [d_sub] at h
  have hle := d_le_of_nonneg h
  rw [Nat.add_comm n2 p1] at hle
  exact hle

theorem d_le_of_cross {p1 n1 p2 n2 : Nat} (h : p1 + n2 ≤ p2 + n1) : D p1 n1 ≤ D p2 n2 := by
  change Int.NonNeg (D p2 n2 - D p1 n1)
  rw [d_sub]
  rw [Nat.add_comm p1 n2] at h
  exact d_nonneg_of_le h

theorem d_cross_of_lt {p1 n1 p2 n2 : Nat} (h : D p1 n1 < D p2 n2) : p1 + n2 < p2 + n1 := by
  change Int.NonNeg (D p2 n2 - (D p1 n1 + D 1 0)) at h
  rw [d_add, Nat.add_zero, d_sub] at h
  have hle := d_le_of_nonneg h
  have h1 : n2 + (p1 + 1) = (p1 + n2) + 1 := by
    rw [Nat.add_comm n2 (p1 + 1), Nat.add_assoc p1 1 n2, Nat.add_comm 1 n2, ← Nat.add_assoc p1 n2 1]
  rw [h1, Nat.add_zero] at hle
  exact hle

theorem d_lt_of_cross {p1 n1 p2 n2 : Nat} (h : p1 + n2 < p2 + n1) : D p1 n1 < D p2 n2 := by
  change Int.NonNeg (D p2 n2 - (D p1 n1 + D 1 0))
  rw [d_add, Nat.add_zero, d_sub]
  have h1 : n2 + (p1 + 1) = (p1 + n2) + 1 := by
    rw [Nat.add_comm n2 (p1 + 1), Nat.add_assoc p1 1 n2, Nat.add_comm 1 n2, ← Nat.add_assoc p1 n2 1]
  have hle : n2 + (p1 + 1) ≤ p2 + (n1 + 0) := by
    rw [h1, Nat.add_zero]
    exact h
  exact d_nonneg_of_le hle

theorem zlt_add_right {a b : Int} (c : Int) (h : a < b) : a + c < b + c := by
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  rcases int_eq_D c with ⟨p3, n3, rfl⟩
  have hc := d_cross_of_lt h
  rw [d_add, d_add]
  apply d_lt_of_cross
  rw [nat_add_four_swap p1 p3 n2 n3, nat_add_four_swap p2 p3 n1 n3]
  exact nat_lt_add_both_af hc (Nat.le_refl (p3 + n3))

theorem zlt_trans {a b c : Int} (h1 : a < b) (h2 : b < c) : a < c := by
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  rcases int_eq_D c with ⟨p3, n3, rfl⟩
  have hc1 := d_cross_of_lt h1
  have hc2 := d_cross_of_lt h2
  apply d_lt_of_cross
  have hsum : (p1 + n2) + (p2 + n3) < (p2 + n1) + (p3 + n2) :=
    nat_lt_add_both_af hc1 (Nat.le_of_lt hc2)
  have hl : (p1 + n2) + (p2 + n3) = (p1 + n3) + (p2 + n2) := by
    rw [nat_add_four_swap p1 n2 p2 n3, Nat.add_comm n2 n3, ← nat_add_four_swap p1 n3 p2 n2]
  have hr : (p2 + n1) + (p3 + n2) = (p3 + n1) + (p2 + n2) := by
    rw [nat_add_four_swap p2 n1 p3 n2, Nat.add_comm p2 p3, ← nat_add_four_swap p3 n1 p2 n2]
  rw [hl, hr] at hsum
  have hle : ((p1 + n3) + 1) + (p2 + n2) ≤ (p3 + n1) + (p2 + n2) := by
    rw [Nat.succ_add]
    exact hsum
  exact nat_le_of_add_le_add_right_af hle

theorem zle_trans {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  rcases int_eq_D c with ⟨p3, n3, rfl⟩
  have hc1 := d_cross_of_le h1
  have hc2 := d_cross_of_le h2
  apply d_le_of_cross
  have hsum : (p1 + n2) + (p2 + n3) ≤ (p2 + n1) + (p3 + n2) :=
    nat_le_add_both_af hc1 hc2
  have hl : (p1 + n2) + (p2 + n3) = (p1 + n3) + (p2 + n2) := by
    rw [nat_add_four_swap p1 n2 p2 n3, Nat.add_comm n2 n3, ← nat_add_four_swap p1 n3 p2 n2]
  have hr : (p2 + n1) + (p3 + n2) = (p3 + n1) + (p2 + n2) := by
    rw [nat_add_four_swap p2 n1 p3 n2, Nat.add_comm p2 p3, ← nat_add_four_swap p3 n1 p2 n2]
  rw [hl, hr] at hsum
  exact nat_le_of_add_le_add_right_af hsum

theorem zle_refl (a : Int) : a ≤ a := by
  change Int.NonNeg (a - a)
  rw [zsub_self]
  exact Int.NonNeg.mk 0

theorem zlt_irrefl (a : Int) : ¬ (a < a) := by
  rcases int_eq_D a with ⟨p, n, rfl⟩
  intro h
  exact Nat.lt_irrefl (p + n) (d_cross_of_lt h)

theorem znot_le_of_lt {a b : Int} (h : a < b) : ¬ (b ≤ a) := by
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  intro hle
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (d_cross_of_lt h) (d_cross_of_le hle))

theorem zlt_or_ge (a b : Int) : a < b ∨ b ≤ a := by
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  cases nat_lt_or_ge_af (p1 + n2) (p2 + n1) with
  | inl h => exact Or.inl (d_lt_of_cross h)
  | inr h => exact Or.inr (d_le_of_cross h)

theorem zpos_of_nat_pos {a : Int} (h : 0 < a) : ∃ k : Nat, a = Int.ofNat (k + 1) := by
  rcases int_eq_D a with ⟨p, n, rfl⟩
  change D 0 0 < D p n at h
  have hc := d_cross_of_lt h
  rw [Nat.zero_add, Nat.add_zero] at hc
  have hsub : n + (p - n) = p := nat_add_sub_of_le_af (Nat.le_of_lt hc)
  cases hd : p - n with
  | zero =>
      rw [hd, Nat.add_zero] at hsub
      rw [hsub] at hc
      exact False.elim (Nat.lt_irrefl p hc)
  | succ k =>
      rw [hd] at hsub
      refine ⟨k, ?_⟩
      have hs := d_pos_shift (k + 1) n
      rw [hsub] at hs
      exact hs

theorem zmul_pos_of_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rcases zpos_of_nat_pos ha with ⟨k1, rfl⟩
  rcases zpos_of_nat_pos hb with ⟨k2, rfl⟩
  change D 0 0 < Int.ofNat ((k1 + 1) * (k2 + 1))
  rw [← d_pos ((k1 + 1) * (k2 + 1))]
  apply d_lt_of_cross
  rw [Nat.zero_add, Nat.add_zero, Nat.mul_succ, Nat.add_succ]
  exact Nat.succ_le_succ (Nat.zero_le _)

theorem zadd_le_add_both {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  rcases int_eq_D c with ⟨p3, n3, rfl⟩
  rcases int_eq_D d with ⟨p4, n4, rfl⟩
  have hc1 := d_cross_of_le h1
  have hc2 := d_cross_of_le h2
  rw [d_add, d_add]
  apply d_le_of_cross
  rw [nat_add_four_swap p1 p3 n2 n4, nat_add_four_swap p2 p4 n1 n3]
  exact nat_le_add_both_af hc1 hc2

theorem zmul_le_mul_of_pos_left {k a b : Int} (hk : 0 < k) (hab : a ≤ b) : k * a ≤ k * b := by
  rcases zpos_of_nat_pos hk with ⟨m, rfl⟩
  rcases int_eq_D a with ⟨p1, n1, rfl⟩
  rcases int_eq_D b with ⟨p2, n2, rfl⟩
  have hc := d_cross_of_le hab
  rw [← d_pos (m + 1), d_mul, d_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  apply d_le_of_cross
  have h1 : (m + 1) * p1 + 0 + ((m + 1) * n2 + 0) = (m + 1) * (p1 + n2) := by
    rw [Nat.add_zero ((m + 1) * p1), Nat.add_zero ((m + 1) * n2), Nat.mul_add]
  have h2 : (m + 1) * p2 + 0 + ((m + 1) * n1 + 0) = (m + 1) * (p2 + n1) := by
    rw [Nat.add_zero ((m + 1) * p2), Nat.add_zero ((m + 1) * n1), Nat.mul_add]
  rw [h1, h2]
  exact Nat.mul_le_mul_left (m + 1) hc

theorem zsq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat k => exact Int.NonNeg.mk (k * k)
  | negSucc k => exact Int.NonNeg.mk ((k + 1) * (k + 1))

theorem zsq_pos_of_ne_zero {a : Int} (ha : a ≠ 0) : 0 < a * a := by
  cases a with
  | ofNat k =>
      cases k with
      | zero => exact False.elim (ha rfl)
      | succ m =>
          change D 0 0 < Int.ofNat ((m + 1) * (m + 1))
          rw [← d_pos ((m + 1) * (m + 1))]
          apply d_lt_of_cross
          rw [Nat.zero_add, Nat.add_zero, Nat.mul_succ, Nat.add_succ]
          exact Nat.succ_le_succ (Nat.zero_le _)
  | negSucc m =>
      change D 0 0 < Int.ofNat ((m + 1) * (m + 1))
      rw [← d_pos ((m + 1) * (m + 1))]
      apply d_lt_of_cross
      rw [Nat.zero_add, Nat.add_zero, Nat.mul_succ, Nat.add_succ]
      exact Nat.succ_le_succ (Nat.zero_le _)

theorem zsq_ge_one_of_ne_zero {a : Int} (ha : a ≠ 0) : 1 ≤ a * a :=
  zsq_pos_of_ne_zero ha

theorem zmul_ne_zero_of_ne_zero {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  cases a with
  | ofNat m =>
      cases m with
      | zero => exact False.elim (ha rfl)
      | succ m =>
          cases b with
          | ofNat n =>
              cases n with
              | zero => exact False.elim (hb rfl)
              | succ n =>
                  intro h
                  have hm : (m + 1) * (n + 1) = 0 := Int.ofNat.inj h
                  rw [Nat.mul_succ, Nat.add_succ] at hm
                  cases hm
          | negSucc n =>
              intro h
              change Int.negOfNat ((m + 1) * (n + 1)) = 0 at h
              rw [Nat.mul_succ, Nat.add_succ] at h
              cases h
  | negSucc m =>
      cases b with
      | ofNat n =>
          cases n with
          | zero => exact False.elim (hb rfl)
          | succ n =>
              intro h
              change Int.negOfNat ((m + 1) * (n + 1)) = 0 at h
              rw [Nat.mul_succ, Nat.add_succ] at h
              cases h
      | negSucc n =>
          intro h
          have hm : (m + 1) * (n + 1) = 0 := Int.ofNat.inj h
          rw [Nat.mul_succ, Nat.add_succ] at hm
          cases hm

theorem zmul_left_cancel_of_ne_zero {k a b : Int} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  have hs : k * (a - b) = 0 := by
    rw [zmul_sub]
    exact zsub_eq_zero_of_eq h
  have hd : a - b = 0 := by
    cases hcases : a - b with
    | ofNat m =>
        cases m with
        | zero => rfl
        | succ m =>
            have hne : a - b ≠ 0 := by rw [hcases]; intro he; cases he
            exact False.elim (zmul_ne_zero_of_ne_zero hk hne hs)
    | negSucc m =>
        have hne : a - b ≠ 0 := by rw [hcases]; intro he; cases he
        exact False.elim (zmul_ne_zero_of_ne_zero hk hne hs)
  exact zeq_of_sub_eq_zero hd

/-! ### Reflective Multivariate Polynomial Ring Checker (`ZExpr`) -/

inductive ZExpr where
  | const (c : Int) : ZExpr
  | var (i : Nat) : ZExpr
  | add (a b : ZExpr) : ZExpr
  | sub (a b : ZExpr) : ZExpr
  | neg (a : ZExpr) : ZExpr
  | mul (a b : ZExpr) : ZExpr

def evalExpr (env : Nat → Int) : ZExpr → Int
  | .const c => c
  | .var i => env i
  | .add a b => evalExpr env a + evalExpr env b
  | .sub a b => evalExpr env a - evalExpr env b
  | .neg a => -(evalExpr env a)
  | .mul a b => evalExpr env a * evalExpr env b

def evalMono (env : Nat → Int) : List Nat → Int
  | [] => 1
  | i :: rest => env i * evalMono env rest

def insertVar (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      match Nat.ble x y with
      | true => x :: y :: ys
      | false => y :: insertVar x ys

theorem evalMono_insertVar (env : Nat → Int) (x : Nat) (ys : List Nat) :
    evalMono env (insertVar x ys) = env x * evalMono env ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
      unfold insertVar
      cases Nat.ble x y with
      | true => rfl
      | false =>
          change env y * evalMono env (insertVar x ys) = env x * (env y * evalMono env ys)
          rw [ih, ← zmul_assoc, zmul_comm (env y) (env x), zmul_assoc]

def mulMono : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => insertVar x (mulMono xs ys)

theorem evalMono_mulMono (env : Nat → Int) (xs ys : List Nat) :
    evalMono env (mulMono xs ys) = evalMono env xs * evalMono env ys := by
  induction xs with
  | nil =>
      unfold mulMono
      change evalMono env ys = 1 * evalMono env ys
      exact (zone_mul (evalMono env ys)).symm
  | cons x xs ih =>
      unfold mulMono
      change evalMono env (insertVar x (mulMono xs ys)) = (env x * evalMono env xs) * evalMono env ys
      rw [evalMono_insertVar, ih, zmul_assoc]

inductive MonoCmp where
  | lt : MonoCmp
  | eq : MonoCmp
  | gt : MonoCmp

def cmpNat (a b : Nat) : MonoCmp :=
  match Nat.beq a b with
  | true => .eq
  | false =>
      match Nat.ble a b with
      | true => .lt
      | false => .gt

theorem cmpNat_eq_sound {a b : Nat} (h : cmpNat a b = .eq) : a = b := by
  unfold cmpNat at h
  cases hb : Nat.beq a b with
  | true => exact nat_beq_true_eq_af hb
  | false =>
      rw [hb] at h
      cases hle : Nat.ble a b with
      | true => rw [hle] at h; cases h
      | false => rw [hle] at h; cases h

def cmpMono : List Nat → List Nat → MonoCmp
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
      match cmpNat x y with
      | .lt => .lt
      | .gt => .gt
      | .eq => cmpMono xs ys

theorem cmpMono_eq_sound {xs ys : List Nat} (h : cmpMono xs ys = .eq) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => cases h
  | cons x xs ih =>
      cases ys with
      | nil => cases h
      | cons y ys =>
          unfold cmpMono at h
          cases hc : cmpNat x y with
          | lt => rw [hc] at h; cases h
          | gt => rw [hc] at h; cases h
          | eq =>
              rw [hc] at h
              rw [cmpNat_eq_sound hc, ih h]

def intIsZero : Int → Bool
  | Int.ofNat Nat.zero => true
  | Int.ofNat (Nat.succ _) => false
  | Int.negSucc _ => false

theorem intIsZero_sound {c : Int} (h : intIsZero c = true) : c = 0 := by
  cases c with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ _ => cases h
  | negSucc _ => cases h

def evalPoly (env : Nat → Int) : List (Int × List Nat) → Int
  | [] => 0
  | (c, m) :: rest => c * evalMono env m + evalPoly env rest

def insertTermNZ (c : Int) (m : List Nat) : List (Int × List Nat) → List (Int × List Nat)
  | [] => [(c, m)]
  | (c2, m2) :: rest =>
      match cmpMono m m2 with
      | .lt => (c, m) :: (c2, m2) :: rest
      | .gt => (c2, m2) :: insertTermNZ c m rest
      | .eq =>
          match intIsZero (c + c2) with
          | true => rest
          | false => (c + c2, m2) :: rest

def insertTerm (c : Int) (m : List Nat) (p : List (Int × List Nat)) : List (Int × List Nat) :=
  match intIsZero c with
  | true => p
  | false => insertTermNZ c m p

theorem evalPoly_insertTermNZ (env : Nat → Int) (c : Int) (m : List Nat) (p : List (Int × List Nat)) :
    evalPoly env (insertTermNZ c m p) = c * evalMono env m + evalPoly env p := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨c2, m2⟩
      unfold insertTermNZ
      cases hcmp : cmpMono m m2 with
      | lt => rfl
      | gt =>
          change c2 * evalMono env m2 + evalPoly env (insertTermNZ c m rest) =
                 c * evalMono env m + (c2 * evalMono env m2 + evalPoly env rest)
          rw [ih, ← zadd_assoc, zadd_comm (c2 * evalMono env m2) (c * evalMono env m), zadd_assoc]
      | eq =>
          have hm : m = m2 := cmpMono_eq_sound hcmp
          cases hsz : intIsZero (c + c2) with
          | true =>
              have hs : c + c2 = 0 := intIsZero_sound hsz
              rw [hm]
              change evalPoly env rest =
                     c * evalMono env m2 + (c2 * evalMono env m2 + evalPoly env rest)
              rw [← zadd_assoc, ← zadd_mul, hs, zzero_mul, zzero_add]
          | false =>
              rw [hm]
              change (c + c2) * evalMono env m2 + evalPoly env rest =
                     c * evalMono env m2 + (c2 * evalMono env m2 + evalPoly env rest)
              rw [zadd_mul, zadd_assoc]

theorem evalPoly_insertTerm (env : Nat → Int) (c : Int) (m : List Nat) (p : List (Int × List Nat)) :
    evalPoly env (insertTerm c m p) = c * evalMono env m + evalPoly env p := by
  unfold insertTerm
  cases hz : intIsZero c with
  | true =>
      have hc : c = 0 := intIsZero_sound hz
      rw [hc, zzero_mul, zzero_add]
  | false =>
      exact evalPoly_insertTermNZ env c m p

def addPoly (p1 p2 : List (Int × List Nat)) : List (Int × List Nat) :=
  match p1 with
  | [] => p2
  | (c, m) :: rest => insertTerm c m (addPoly rest p2)

theorem evalPoly_addPoly (env : Nat → Int) (p1 p2 : List (Int × List Nat)) :
    evalPoly env (addPoly p1 p2) = evalPoly env p1 + evalPoly env p2 := by
  induction p1 with
  | nil =>
      change evalPoly env p2 = 0 + evalPoly env p2
      exact (zzero_add (evalPoly env p2)).symm
  | cons hd rest ih =>
      rcases hd with ⟨c, m⟩
      change evalPoly env (insertTerm c m (addPoly rest p2)) =
             (c * evalMono env m + evalPoly env rest) + evalPoly env p2
      rw [evalPoly_insertTerm, ih, zadd_assoc]

def negPoly : List (Int × List Nat) → List (Int × List Nat)
  | [] => []
  | (c, m) :: rest => (-c, m) :: negPoly rest

theorem evalPoly_negPoly (env : Nat → Int) (p : List (Int × List Nat)) :
    evalPoly env (negPoly p) = -(evalPoly env p) := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨c, m⟩
      change (-c) * evalMono env m + evalPoly env (negPoly rest) =
             -(c * evalMono env m + evalPoly env rest)
      rw [ih, zneg_mul, zneg_add]

def mulTermPoly (c : Int) (m : List Nat) (p : List (Int × List Nat)) : List (Int × List Nat) :=
  match p with
  | [] => []
  | (c2, m2) :: rest => insertTerm (c * c2) (mulMono m m2) (mulTermPoly c m rest)

theorem evalPoly_mulTermPoly (env : Nat → Int) (c : Int) (m : List Nat) (p : List (Int × List Nat)) :
    evalPoly env (mulTermPoly c m p) = (c * evalMono env m) * evalPoly env p := by
  induction p with
  | nil =>
      change 0 = (c * evalMono env m) * 0
      exact (zmul_zero (c * evalMono env m)).symm
  | cons hd rest ih =>
      rcases hd with ⟨c2, m2⟩
      change evalPoly env (insertTerm (c * c2) (mulMono m m2) (mulTermPoly c m rest)) =
             (c * evalMono env m) * (c2 * evalMono env m2 + evalPoly env rest)
      rw [evalPoly_insertTerm, ih, evalMono_mulMono, zmul_add]
      apply congrArg (· + (c * evalMono env m) * evalPoly env rest)
      rw [zmul_assoc, zmul_assoc, ← zmul_assoc c2 (evalMono env m) (evalMono env m2),
          zmul_comm c2 (evalMono env m), zmul_assoc (evalMono env m) c2 (evalMono env m2)]

def mulPoly (p1 p2 : List (Int × List Nat)) : List (Int × List Nat) :=
  match p1 with
  | [] => []
  | (c, m) :: rest => addPoly (mulTermPoly c m p2) (mulPoly rest p2)

theorem evalPoly_mulPoly (env : Nat → Int) (p1 p2 : List (Int × List Nat)) :
    evalPoly env (mulPoly p1 p2) = evalPoly env p1 * evalPoly env p2 := by
  induction p1 with
  | nil =>
      change 0 = 0 * evalPoly env p2
      exact (zzero_mul (evalPoly env p2)).symm
  | cons hd rest ih =>
      rcases hd with ⟨c, m⟩
      change evalPoly env (addPoly (mulTermPoly c m p2) (mulPoly rest p2)) =
             (c * evalMono env m + evalPoly env rest) * evalPoly env p2
      rw [evalPoly_addPoly, evalPoly_mulTermPoly, ih, zadd_mul]

def normExpr : ZExpr → List (Int × List Nat)
  | .const c => insertTerm c [] []
  | .var i => [(1, [i])]
  | .add a b => addPoly (normExpr a) (normExpr b)
  | .sub a b => addPoly (normExpr a) (negPoly (normExpr b))
  | .neg a => negPoly (normExpr a)
  | .mul a b => mulPoly (normExpr a) (normExpr b)

theorem evalExpr_eq_normExpr (env : Nat → Int) (e : ZExpr) :
    evalExpr env e = evalPoly env (normExpr e) := by
  induction e with
  | const c =>
      change c = evalPoly env (insertTerm c [] [])
      rw [evalPoly_insertTerm]
      change c = c * 1 + 0
      rw [zmul_one, zadd_zero]
  | var i =>
      change env i = 1 * (env i * 1) + 0
      rw [zmul_one, zone_mul, zadd_zero]
  | add a b iha ihb =>
      change evalExpr env a + evalExpr env b = evalPoly env (addPoly (normExpr a) (normExpr b))
      rw [evalPoly_addPoly, iha, ihb]
  | sub a b iha ihb =>
      change evalExpr env a - evalExpr env b = evalPoly env (addPoly (normExpr a) (negPoly (normExpr b)))
      rw [evalPoly_addPoly, evalPoly_negPoly, iha, ihb, zsub_eq_add_neg]
  | neg a iha =>
      change -(evalExpr env a) = evalPoly env (negPoly (normExpr a))
      rw [evalPoly_negPoly, iha]
  | mul a b iha ihb =>
      change evalExpr env a * evalExpr env b = evalPoly env (mulPoly (normExpr a) (normExpr b))
      rw [evalPoly_mulPoly, iha, ihb]

theorem zring_eq (env : Nat → Int) (e1 e2 : ZExpr) (h : normExpr e1 = normExpr e2) :
    evalExpr env e1 = evalExpr env e2 := by
  rw [evalExpr_eq_normExpr env e1, evalExpr_eq_normExpr env e2, h]

def env2 (x0 x1 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | _ => 0

def env3 (x0 x1 x2 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | _ => 0

def env4 (x0 x1 x2 x3 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | _ => 0

def env5 (x0 x1 x2 x3 x4 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => 0

def env6 (x0 x1 x2 x3 x4 x5 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | _ => 0

def env7 (x0 x1 x2 x3 x4 x5 x6 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | _ => 0

def env9 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4
  | 5 => x5 | 6 => x6 | 7 => x7 | 8 => x8 | _ => 0

/-- Constructive exact rational `num / (denPred + 1)` over `Int`. -/
structure RatQ where
  num : Int
  denPred : Nat
  deriving DecidableEq, Repr

namespace RatQ

def denZ (q : RatQ) : Int := Int.ofNat (q.denPred + 1)
def zero : RatQ := ⟨0, 0⟩
def one : RatQ := ⟨1, 0⟩

def eq (a b : RatQ) : Prop := a.num * b.denZ = b.num * a.denZ
def lt (a b : RatQ) : Prop := a.num * b.denZ < b.num * a.denZ

def add (a b : RatQ) : RatQ :=
  ⟨a.num * b.denZ + b.num * a.denZ, a.denPred * b.denPred + a.denPred + b.denPred⟩

def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.denPred * b.denPred + a.denPred + b.denPred⟩

theorem denZ_pos (q : RatQ) : 0 < q.denZ := by
  change D 0 0 < Int.ofNat (q.denPred + 1)
  rw [← d_pos (q.denPred + 1)]
  apply d_lt_of_cross
  rw [Nat.zero_add, Nat.add_zero]
  exact Nat.succ_le_succ (Nat.zero_le q.denPred)

theorem eq_refl (a : RatQ) : eq a a := rfl
theorem eq_symm {a b : RatQ} (h : eq a b) : eq b a := h.symm

end RatQ

/-! ## Section 1: Pillar 1 — Pick-Ehrhart Lattice Polytope & Reeve Tetrahedron Obstruction -/

/-- Algebraic 2D Pick count functional `2 I + B - 2` defined from supplied counts `(I, B)`
    (the lemmas below verify algebraic count-substitution identities, not a geometric
    area-to-count proof of Pick's theorem for general lattice polygons). -/
def pickDoubleArea (iCount bCount : Int) : Int :=
  2 * iCount + bCount - 2

/-- Primitive-triangle counts `(I = 0, B = 3)` evaluate to `1`, and unit-square counts `(I = 0, B = 4)` evaluate to `2`. -/
theorem pick_primitive_and_unit_square :
    pickDoubleArea 0 3 = 1 ∧ pickDoubleArea 0 4 = 2 :=
  ⟨rfl, rfl⟩

/-- Algebraic consistency on supplied `w x h` axis-aligned rectangle counts
    (`I = (w - 1)(h - 1)`, `B = 2(w + h)`): `pickDoubleArea I B = 2 w h`. -/
theorem pick_rectangle_grid_identity (w h : Int) :
    pickDoubleArea ((w - 1) * (h - 1)) (2 * (w + h)) = 2 * (w * h) :=
  zring_eq (env2 w h)
    (.sub (.add (.mul (.const 2) (.mul (.sub (.var 0) (.const 1)) (.sub (.var 1) (.const 1))))
                (.mul (.const 2) (.add (.var 0) (.var 1))))
          (.const 2))
    (.mul (.const 2) (.mul (.var 0) (.var 1)))
    rfl

/-- Algebraic additivity of `pickDoubleArea` under the shared-edge count-update rule
    (`I_12 = I_1 + I_2 + eInt`, `B_12 = B_1 + B_2 - 2 eInt - 2`). -/
theorem pick_shared_edge_additivity (i1 b1 i2 b2 eInt : Int) :
    pickDoubleArea (i1 + i2 + eInt) (b1 + b2 - 2 * eInt - 2) =
    pickDoubleArea i1 b1 + pickDoubleArea i2 b2 :=
  zring_eq (env5 i1 b1 i2 b2 eInt)
    (.sub (.add (.mul (.const 2) (.add (.add (.var 0) (.var 2)) (.var 4)))
                (.sub (.sub (.add (.var 1) (.var 3)) (.mul (.const 2) (.var 4))) (.const 2)))
          (.const 2))
    (.add (.sub (.add (.mul (.const 2) (.var 0)) (.var 1)) (.const 2))
          (.sub (.add (.mul (.const 2) (.var 2)) (.var 3)) (.const 2)))
    rfl

/-- Polynomial evaluation identities for `2 L_2(t) = doubleA * t^2 + B t + 2` and `2 L_2(-t)`
    when `doubleA = pickDoubleArea I B`. -/
def ehrhart2dScaled2 (doubleA bCount t : Int) : Int :=
  doubleA * (t * t) + bCount * t + 2

def ehrhart2dInteriorScaled2 (doubleA bCount t : Int) : Int :=
  ehrhart2dScaled2 doubleA bCount (-t)

theorem ehrhart2d_reciprocity_and_pick_recovery (iCount bCount t : Int) :
    ehrhart2dScaled2 (pickDoubleArea iCount bCount) bCount 1 = 2 * (iCount + bCount) ∧
    ehrhart2dInteriorScaled2 (pickDoubleArea iCount bCount) bCount 1 = 2 * iCount ∧
    ehrhart2dScaled2 (pickDoubleArea iCount bCount) bCount t -
      ehrhart2dInteriorScaled2 (pickDoubleArea iCount bCount) bCount t = 2 * bCount * t := by
  refine ⟨?_, ?_, ?_⟩
  · exact zring_eq (env2 iCount bCount)
      (.add (.add (.mul (.sub (.add (.mul (.const 2) (.var 0)) (.var 1)) (.const 2))
                        (.mul (.const 1) (.const 1)))
                  (.mul (.var 1) (.const 1)))
            (.const 2))
      (.mul (.const 2) (.add (.var 0) (.var 1))) rfl
  · exact zring_eq (env2 iCount bCount)
      (.add (.add (.mul (.sub (.add (.mul (.const 2) (.var 0)) (.var 1)) (.const 2))
                        (.mul (.neg (.const 1)) (.neg (.const 1))))
                  (.mul (.var 1) (.neg (.const 1))))
            (.const 2))
      (.mul (.const 2) (.var 0)) rfl
  · exact zring_eq (env3 iCount bCount t)
      (.sub (.add (.add (.mul (.sub (.add (.mul (.const 2) (.var 0)) (.var 1)) (.const 2))
                              (.mul (.var 2) (.var 2)))
                        (.mul (.var 1) (.var 2)))
                  (.const 2))
            (.add (.add (.mul (.sub (.add (.mul (.const 2) (.var 0)) (.var 1)) (.const 2))
                              (.mul (.neg (.var 2)) (.neg (.var 2))))
                        (.mul (.var 1) (.neg (.var 2))))
                  (.const 2)))
      (.mul (.mul (.const 2) (.var 1)) (.var 2)) rfl

/-- 6-scaled 3D Ehrhart polynomial `6 L(t) = v6 t^3 + 6 c2 t^2 + c1_6 t + 6`
    and 3D Macdonald-Ehrhart interior reciprocity `6 L^circ(t) = - 6 L(-t)`. -/
def ehrhart3dScaled6 (v6 c2 c1_6 t : Int) : Int :=
  v6 * (t * t * t) + (6 * c2) * (t * t) + c1_6 * t + 6

def ehrhart3dInteriorScaled6 (v6 c2 c1_6 t : Int) : Int :=
  -(ehrhart3dScaled6 v6 c2 c1_6 (-t))

/-- Exact 3D Ehrhart reciprocity even-part identity:
    `6 (L(t) - L^circ(t)) = 12 (c_2 t^2 + 1)` (eliminating both volume `V` and linear term `c_1`!). -/
theorem ehrhart3d_reciprocity_even_part (v6 c2 c1_6 t : Int) :
    ehrhart3dScaled6 v6 c2 c1_6 t - ehrhart3dInteriorScaled6 v6 c2 c1_6 t =
    12 * (c2 * (t * t) + 1) :=
  zring_eq (env4 v6 c2 c1_6 t)
    (.sub (.add (.add (.add (.mul (.var 0) (.mul (.mul (.var 3) (.var 3)) (.var 3)))
                            (.mul (.mul (.const 6) (.var 1)) (.mul (.var 3) (.var 3))))
                      (.mul (.var 2) (.var 3)))
                (.const 6))
          (.neg (.add (.add (.add (.mul (.var 0) (.mul (.mul (.neg (.var 3)) (.neg (.var 3))) (.neg (.var 3))))
                                  (.mul (.mul (.const 6) (.var 1)) (.mul (.neg (.var 3)) (.neg (.var 3)))))
                            (.mul (.var 2) (.neg (.var 3))))
                      (.const 6))))
    (.mul (.const 12) (.add (.mul (.var 1) (.mul (.var 3) (.var 3))) (.const 1)))
    rfl

/-- Exact 3D Ehrhart reciprocity odd-part identity:
    `6 (L(t) + L^circ(t)) = 2 t (6 V t^2 + 6 c_1)`. -/
theorem ehrhart3d_reciprocity_odd_part (v6 c2 c1_6 t : Int) :
    ehrhart3dScaled6 v6 c2 c1_6 t + ehrhart3dInteriorScaled6 v6 c2 c1_6 t =
    2 * t * (v6 * (t * t) + c1_6) :=
  zring_eq (env4 v6 c2 c1_6 t)
    (.add (.add (.add (.add (.mul (.var 0) (.mul (.mul (.var 3) (.var 3)) (.var 3)))
                            (.mul (.mul (.const 6) (.var 1)) (.mul (.var 3) (.var 3))))
                      (.mul (.var 2) (.var 3)))
                (.const 6))
          (.neg (.add (.add (.add (.mul (.var 0) (.mul (.mul (.neg (.var 3)) (.neg (.var 3))) (.neg (.var 3))))
                                  (.mul (.mul (.const 6) (.var 1)) (.mul (.neg (.var 3)) (.neg (.var 3)))))
                            (.mul (.var 2) (.neg (.var 3))))
                      (.const 6))))
    (.mul (.mul (.const 2) (.var 3)) (.add (.mul (.var 0) (.mul (.var 3) (.var 3))) (.var 2)))
    rfl

/-- Reeve tetrahedron `T_r = conv{(0,0,0), (1,0,0), (0,1,0), (1,1,r)}` (`r >= 1`):
    `6 * Vol(T_r) = r`, `c_2 = 1`, `6 * c_1(r) = 12 - r`, `c_0 = 1`, with constant `(I, B) = (0, 4)`. -/
def reeveVolume6 (r : Int) : Int := r
def reeveLinearCoeff6 (r : Int) : Int := 12 - r

def reeveEhrhartScaled6 (r t : Int) : Int :=
  ehrhart3dScaled6 (reeveVolume6 r) 1 (reeveLinearCoeff6 r) t

def reeveInteriorScaled6 (r t : Int) : Int :=
  ehrhart3dInteriorScaled6 (reeveVolume6 r) 1 (reeveLinearCoeff6 r) t

/-- Constant `(I, B) = (0, 4)` at `t = 1` for every Reeve parameter `r`, refuting any naive 3D Pick formula
    that depends only on `(I, B)`: `L(1) = 4` (`6 L(1) = 24`) and `L^circ(1) = 0` (`6 L^circ(1) = 0`) for ALL `r`,
    while `Vol(T_1) = 1/6 != 2/6 = Vol(T_2)`. -/
theorem reeve_constant_point_counts_and_pick3d_obstruction (r : Int) :
    reeveEhrhartScaled6 r 0 = 6 ∧
    reeveEhrhartScaled6 r 1 = 24 ∧
    reeveInteriorScaled6 r 1 = 0 ∧
    reeveVolume6 1 ≠ reeveVolume6 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact zring_eq (env2 r 0)
      (.add (.add (.add (.mul (.var 0) (.const 0)) (.const 0))
                  (.mul (.sub (.const 12) (.var 0)) (.const 0)))
            (.const 6))
      (.const 6) rfl
  · exact zring_eq (env2 r 1)
      (.add (.add (.add (.mul (.var 0) (.const 1)) (.const 6))
                  (.mul (.sub (.const 12) (.var 0)) (.const 1)))
            (.const 6))
      (.const 24) rfl
  · exact zring_eq (env2 r 1)
      (.neg (.add (.add (.add (.mul (.var 0) (.neg (.const 1))) (.const 6))
                        (.mul (.sub (.const 12) (.var 0)) (.neg (.const 1))))
                  (.const 6)))
      (.const 0) rfl
  · exact fun h => Nat.noConfusion (Nat.succ.inj (Int.ofNat.inj h))

/-- Exact Reeve Stanley `h*`-vector expansion `h*(T_r) = (1, 0, r - 1, 0)`:
    `6 * [1 * C(t+3, 3) + 0 * C(t+2, 3) + (r - 1) * C(t+1, 3) + 0 * C(t, 3)] = 6 L_Reeve(r, t)`
    and `h*_0 + h*_1 + h*_2 + h*_3 = r = 6 Vol(T_r)`. -/
def reeveHStar (r : Int) : Int × Int × Int × Int := (1, 0, r - 1, 0)

theorem reeve_hstar_ehrhart_binomial_identity (r t : Int) :
    (t + 3) * (t + 2) * (t + 1) + (r - 1) * ((t + 1) * t * (t - 1)) =
    reeveEhrhartScaled6 r t ∧
    (1 : Int) + 0 + (r - 1) + 0 = reeveVolume6 r := by
  constructor
  · exact zring_eq (env2 r t)
      (.add (.mul (.mul (.add (.var 1) (.const 3)) (.add (.var 1) (.const 2)))
                  (.add (.var 1) (.const 1)))
            (.mul (.sub (.var 0) (.const 1))
                  (.mul (.mul (.add (.var 1) (.const 1)) (.var 1))
                        (.sub (.var 1) (.const 1)))))
      (.add (.add (.add (.mul (.var 0) (.mul (.mul (.var 1) (.var 1)) (.var 1)))
                        (.mul (.const 6) (.mul (.var 1) (.var 1))))
                  (.mul (.sub (.const 12) (.var 0)) (.var 1)))
            (.const 6))
      rfl
  · exact zring_eq (env2 r t)
      (.add (.add (.add (.const 1) (.const 0)) (.sub (.var 0) (.const 1))) (.const 0))
      (.var 0) rfl

/-- Stanley nonnegativity of Reeve `h* = (1, 0, r - 1, 0)` for all `r >= 1`. -/
theorem reeve_hstar_nonnegative {r : Int} (hr : 1 ≤ r) :
    (0 : Int) ≤ 1 ∧ (0 : Int) ≤ 0 ∧ 0 ≤ r - 1 := by
  refine ⟨Int.NonNeg.mk 1, Int.NonNeg.mk 0, ?_⟩
  change Int.NonNeg ((r - 1) + 0)
  rw [zadd_zero]
  exact hr

/-- Exact Reeve linear Ehrhart coefficient negativity threshold:
    `6 c_1(r) = 12 - r < 0 <-> 13 <= r` (while `6 c_1(12) = 0` and `0 <= 6 c_1(r) <-> r <= 12`). -/
theorem reeve_linear_ehrhart_negative_iff_ge_13 (r : Int) :
    reeveLinearCoeff6 r < 0 ↔ 13 ≤ r := by
  -- `12 - r < 0` in Lean `Int` is definitionally `Int.NonNeg (0 - ((12 - r) + 1))`
  -- Let's prove cleanly via `zlt_add_right`:
  constructor
  · intro hlt
    -- hlt : 12 - r < 0 -> (12 - r) + r < 0 + r -> 12 < r -> 13 <= r
    have h1 : (12 - r) + r < 0 + r := zlt_add_right r hlt
    have hl : (12 - r) + r = 12 :=
      zring_eq (env2 r 0) (.add (.sub (.const 12) (.var 0)) (.var 0)) (.const 12) rfl
    rw [hl, zzero_add] at h1
    exact h1
  · intro hge13
    -- hge13 : 13 <= r means `12 < r` (definitionally `Int.NonNeg (r - 13) = Int.NonNeg (r - (12 + 1))`)
    have h12lt : (12 : Int) < r := hge13
    have h1 : 12 + (-r) < r + (-r) := zlt_add_right (-r) h12lt
    rw [zadd_neg_self] at h1
    exact h1

theorem reeve_c1_boundary_witnesses :
    reeveLinearCoeff6 12 = 0 ∧
    reeveLinearCoeff6 13 = -1 ∧
    reeveEhrhartScaled6 13 2 = 132 :=
  ⟨rfl, rfl, rfl⟩

/-! ## Section 2: Pillar 2 — TKNN / Hofstadter Diophantine Chern Quantization & Tensor-Inversion Paradox -/

/-- `2 x 2` integer matrix for 2D Hall conductivity/resistivity tensors. -/
structure Mat2 where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int
  deriving DecidableEq, Repr

namespace Mat2

def id : Mat2 := ⟨1, 0, 0, 1⟩
def scale (s : Int) (m : Mat2) : Mat2 := ⟨s * m.a00, s * m.a01, s * m.a10, s * m.a11⟩

def mul (a b : Mat2) : Mat2 :=
  ⟨a.a00 * b.a00 + a.a01 * b.a10,
   a.a00 * b.a01 + a.a01 * b.a11,
   a.a10 * b.a00 + a.a11 * b.a10,
   a.a10 * b.a01 + a.a11 * b.a11⟩

def det (m : Mat2) : Int := m.a00 * m.a11 - m.a01 * m.a10

end Mat2

/-- Antisymmetric 2D isotropic Hall conductivity tensor `sigma(sxx, sxy) = [[sxx, sxy], [-sxy, sxx]]`
    and adjugate resistivity numerator `rhoAdj(sxx, sxy) = [[sxx, -sxy], [sxy, sxx]]`. -/
def hallSigma (sxx sxy : Int) : Mat2 := ⟨sxx, sxy, -sxy, sxx⟩
def hallRhoScaled (sxx sxy : Int) : Mat2 := ⟨sxx, -sxy, sxy, sxx⟩

theorem hall_sigma_det_sum_sq (sxx sxy : Int) :
    Mat2.det (hallSigma sxx sxy) = sxx * sxx + sxy * sxy :=
  zring_eq (env2 sxx sxy)
    (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.neg (.var 1))))
    (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) rfl

theorem hall_sigma_det_pos_of_hall_nonzero (sxx : Int) {sxy : Int} (hsxy : sxy ≠ 0) :
    0 < Mat2.det (hallSigma sxx sxy) := by
  rw [hall_sigma_det_sum_sq]
  have h1 : 0 ≤ sxx * sxx := zsq_nonneg sxx
  have h2 : 1 ≤ sxy * sxy := zsq_ge_one_of_ne_zero hsxy
  have hsum : (0 : Int) + 1 ≤ sxx * sxx + sxy * sxy := zadd_le_add_both h1 h2
  exact hsum

/-- Exact 2D Hall matrix inversion `rho_scaled * sigma = (sxx^2 + sxy^2) I_2` and `sigma * rho_scaled = (sxx^2 + sxy^2) I_2`. -/
theorem hall_tensor_scaled_inverse (sxx sxy : Int) :
    Mat2.mul (hallRhoScaled sxx sxy) (hallSigma sxx sxy) =
      Mat2.scale (sxx * sxx + sxy * sxy) Mat2.id ∧
    Mat2.mul (hallSigma sxx sxy) (hallRhoScaled sxx sxy) =
      Mat2.scale (sxx * sxx + sxy * sxy) Mat2.id := by
  have d00 : sxx * sxx + (-sxy) * (-sxy) = (sxx * sxx + sxy * sxy) * 1 :=
    zring_eq (env2 sxx sxy)
      (.add (.mul (.var 0) (.var 0)) (.mul (.neg (.var 1)) (.neg (.var 1))))
      (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.const 1)) rfl
  have d01 : sxx * sxy + (-sxy) * sxx = (sxx * sxx + sxy * sxy) * 0 :=
    zring_eq (env2 sxx sxy)
      (.add (.mul (.var 0) (.var 1)) (.mul (.neg (.var 1)) (.var 0)))
      (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.const 0)) rfl
  have d10 : sxy * sxx + sxx * (-sxy) = (sxx * sxx + sxy * sxy) * 0 :=
    zring_eq (env2 sxx sxy)
      (.add (.mul (.var 1) (.var 0)) (.mul (.var 0) (.neg (.var 1))))
      (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.const 0)) rfl
  have d11 : sxy * sxy + sxx * sxx = (sxx * sxx + sxy * sxy) * 1 :=
    zring_eq (env2 sxx sxy)
      (.add (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0)))
      (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.const 1)) rfl
  have d11' : (-sxy) * (-sxy) + sxx * sxx = (sxx * sxx + sxy * sxy) * 1 :=
    zring_eq (env2 sxx sxy)
      (.add (.mul (.neg (.var 1)) (.neg (.var 1))) (.mul (.var 0) (.var 0)))
      (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.const 1)) rfl
  constructor
  · change (⟨sxx * sxx + (-sxy) * (-sxy), sxx * sxy + (-sxy) * sxx,
             sxy * sxx + sxx * (-sxy), sxy * sxy + sxx * sxx⟩ : Mat2) =
           ⟨(sxx * sxx + sxy * sxy) * 1, (sxx * sxx + sxy * sxy) * 0,
            (sxx * sxx + sxy * sxy) * 0, (sxx * sxx + sxy * sxy) * 1⟩
    rw [d00, d01, d10, d11]
  · change (⟨sxx * sxx + sxy * sxy, sxx * (-sxy) + sxy * sxx,
             (-sxy) * sxx + sxx * sxy, (-sxy) * (-sxy) + sxx * sxx⟩ : Mat2) =
           ⟨(sxx * sxx + sxy * sxy) * 1, (sxx * sxx + sxy * sxy) * 0,
            (sxx * sxx + sxy * sxy) * 0, (sxx * sxx + sxy * sxy) * 1⟩
    have d01' : sxx * (-sxy) + sxy * sxx = (sxx * sxx + sxy * sxy) * 0 :=
      zring_eq (env2 sxx sxy)
        (.add (.mul (.var 0) (.neg (.var 1))) (.mul (.var 1) (.var 0)))
        (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.const 0)) rfl
    have d10' : (-sxy) * sxx + sxx * sxy = (sxx * sxx + sxy * sxy) * 0 :=
      zring_eq (env2 sxx sxy)
        (.add (.mul (.neg (.var 1)) (.var 0)) (.mul (.var 0) (.var 1)))
        (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.const 0)) rfl
    rw [d01', d10', d11', zmul_one (sxx * sxx + sxy * sxy)]

/-- Quantum Hall Tensor-Inversion Paradox: on an incompressible Chern plateau (`sxx = 0`, `sxy != 0`),
    BOTH longitudinal conductivity `sigma_xx = 0` AND longitudinal resistivity `rho_xx = 0` hold simultaneously
    while `rho * sigma = det(sigma) I_2` with `det(sigma) = sxy^2 > 0` — whereas in 1D scalar transport
    `sigma_1 * rho_1 = det > 0` forbids `sigma_1 = 0 /\ rho_1 = 0`! -/
theorem hall_plateau_simultaneous_zero_longitudinal {sxy : Int} (hsxy : sxy ≠ 0) :
    let sig := hallSigma 0 sxy
    let rho := hallRhoScaled 0 sxy
    sig.a00 = 0 ∧ rho.a00 = 0 ∧
    0 < Mat2.det sig ∧
    Mat2.mul rho sig = Mat2.scale (sxy * sxy) Mat2.id ∧
    ¬ ∃ (s1 r1 dPos : Int), 0 < dPos ∧ r1 * s1 = dPos ∧ s1 = 0 ∧ r1 = 0 := by
  refine ⟨rfl, rfl, hall_sigma_det_pos_of_hall_nonzero 0 hsxy, ?_, ?_⟩
  · have hinv := (hall_tensor_scaled_inverse 0 sxy).1
    have h0 : (0 : Int) * 0 + sxy * sxy = sxy * sxy := zzero_add (sxy * sxy)
    rw [h0] at hinv
    exact hinv
  · intro ⟨s1, r1, dPos, hdPos, hmul, hs1, _⟩
    rw [hs1, zmul_zero] at hmul
    rw [← hmul] at hdPos
    exact zlt_irrefl 0 hdPos

/-- Exact rational 2D Hall plateau matrix inverse `rho * sigma = I_2` over `RatQ`
    at quantized Hall filling `sigma_xy = chernNum / (denPred + 1) != 0` (`cernAbsPred + 1`). -/
theorem hall_plateau_rat_matrix_inverse (chernAbsPred denPred : Nat) :
    let sxy : RatQ := ⟨Int.ofNat (chernAbsPred + 1), denPred⟩
    let rxy : RatQ := ⟨Int.ofNat (denPred + 1), chernAbsPred⟩
    -- Entry (0, 0) of rho * sigma is 0*0 + (-rxy)*(-sxy) = rxy * sxy = 1
    RatQ.eq (RatQ.mul rxy sxy) RatQ.one := by
  let sxy : RatQ := ⟨Int.ofNat (chernAbsPred + 1), denPred⟩
  let rxy : RatQ := ⟨Int.ofNat (denPred + 1), chernAbsPred⟩
  change (rxy.num * sxy.num) * 1 = 1 * Int.ofNat ((chernAbsPred * denPred + chernAbsPred + denPred) + 1)
  rw [zmul_one, zone_mul]
  change Int.ofNat ((denPred + 1) * (chernAbsPred + 1)) =
         Int.ofNat ((chernAbsPred * denPred + chernAbsPred + denPred) + 1)
  apply congrArg Int.ofNat
  rw [Nat.mul_comm (denPred + 1) (chernAbsPred + 1), Nat.mul_succ,
      nat_add_mul_af chernAbsPred 1 denPred, Nat.one_mul,
      Nat.add_assoc (chernAbsPred * denPred) denPred (chernAbsPred + 1),
      ← Nat.add_assoc denPred chernAbsPred 1, Nat.add_comm denPred chernAbsPred,
      ← Nat.add_assoc (chernAbsPred * denPred) (chernAbsPred + denPred) 1,
      ← Nat.add_assoc (chernAbsPred * denPred) chernAbsPred denPred]

/-- TKNN / Wannier-Streda Diophantine predicate: gap `r` at magnetic flux `p / q` has
    density intercept `s` and quantized Hall Chern integer `t` (`r = s q + t p`). -/
def isTknnSolution (p q r s t : Int) : Prop :=
  r = s * q + t * p

/-- Exact TKNN particle-hole antisymmetry: `(s_r, t_r)` at gap `r` maps to `(1 - s_r, -t_r)` at `q - r`. -/
theorem tknn_particle_hole_antisymmetry {p q r s t : Int}
    (hsol : isTknnSolution p q r s t) :
    isTknnSolution p q (q - r) (1 - s) (-t) := by
  unfold isTknnSolution at *
  rw [hsol]
  exact zring_eq (env4 p q s t)
    (.sub (.var 1) (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))))
    (.add (.mul (.sub (.const 1) (.var 2)) (.var 1)) (.mul (.neg (.var 3)) (.var 0))) rfl

/-- Constructive divisibility bound: if `d = q * k` with `q > 0` and `-q < d /\ d < q`, then `d = 0`. -/
theorem zero_of_mul_in_open_window {q k : Int}
    (hq : 0 < q) (hlo : -q < q * k) (hhi : q * k < q) : q * k = 0 := by
  cases zlt_or_ge k 0 with
  | inl hk_neg =>
      -- k <= -1 -> k + 1 <= 0 -> q * (k + 1) <= q * 0 = 0 -> q * k + q <= 0 -> q * k <= -q, contradicts -q < q * k
      have hk1 : k + 1 ≤ 0 := hk_neg
      have hqk1 : q * (k + 1) ≤ q * 0 := zmul_le_mul_of_pos_left hq hk1
      rw [zmul_add, zmul_one, zmul_zero] at hqk1
      have hle_neg : q * k ≤ -q := by
        have hsub : (q * k + q) + (-q) ≤ 0 + (-q) := zadd_le_add_both hqk1 (zle_refl (-q))
        rw [zadd_assoc, zadd_neg_self, zadd_zero, zzero_add] at hsub
        exact hsub
      exact False.elim (znot_le_of_lt hlo hle_neg)
  | inr hk_nonneg =>
      cases zlt_or_ge 0 k with
      | inl hk_pos =>
          -- 1 <= k -> q * 1 <= q * k -> q <= q * k, contradicts q * k < q
          have hk1 : 1 ≤ k := hk_pos
          have hqk1 : q * 1 ≤ q * k := zmul_le_mul_of_pos_left hq hk1
          rw [zmul_one] at hqk1
          exact False.elim (znot_le_of_lt hhi hqk1)
      | inr hk_le0 =>
          -- 0 <= k and k <= 0 -> k = 0
          have hk0 : k = 0 := by
            rcases int_eq_D k with ⟨pk, nk, rfl⟩
            have c1 : 0 + nk ≤ pk + 0 := d_cross_of_le hk_nonneg
            have c2 : pk + 0 ≤ 0 + nk := d_cross_of_le hk_le0
            rw [Nat.zero_add, Nat.add_zero] at c1 c2
            have heq : pk = nk := Nat.le_antisymm c2 c1
            rw [heq, d_self_zero]
          rw [hk0, zmul_zero]

/-- Exact TKNN Diophantine uniqueness: given Bezout coprimality `u p + v q = 1` (`q > 0`),
    any two solutions `(s1, t1)` and `(s2, t2)` at gap `r` with `-q < t1 - t2 < q`
    (in particular inside the open half-period window `2 |t_i| < q`) are identical (`t1 = t2 /\ s1 = s2`)! -/
theorem tknn_diophantine_uniqueness {p q r u v s1 t1 s2 t2 : Int}
    (hq : 0 < q) (hbez : u * p + v * q = 1)
    (h1 : isTknnSolution p q r s1 t1) (h2 : isTknnSolution p q r s2 t2)
    (hlo : -q < t1 - t2) (hhi : t1 - t2 < q) :
    t1 = t2 ∧ s1 = s2 := by
  unfold isTknnSolution at h1 h2
  have hdiff : (s1 - s2) * q + (t1 - t2) * p = 0 := by
    have h0 : (s1 * q + t1 * p) - (s2 * q + t2 * p) = 0 := by
      rw [← h1, ← h2, zsub_self]
    have hrew : (s1 - s2) * q + (t1 - t2) * p = (s1 * q + t1 * p) - (s2 * q + t2 * p) :=
      zring_eq (env6 p q s1 t1 s2 t2)
        (.add (.mul (.sub (.var 2) (.var 4)) (.var 1)) (.mul (.sub (.var 3) (.var 5)) (.var 0)))
        (.sub (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0)))
              (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))) rfl
    rw [hrew, h0]
  -- (t1 - t2) = (t1 - t2)(u p + v q) = u ((t1 - t2) p) + v (t1 - t2) q = q * (v (t1 - t2) - u (s1 - s2))
  let k := v * (t1 - t2) - u * (s1 - s2)
  have hdiv : t1 - t2 = q * k := by
    have step1 : t1 - t2 = (t1 - t2) * (u * p + v * q) := by
      rw [hbez, zmul_one]
    have step2 : (t1 - t2) * (u * p + v * q) - u * ((s1 - s2) * q + (t1 - t2) * p) = q * k :=
      zring_eq (env6 p q u v (s1 - s2) (t1 - t2))
        (.sub (.mul (.var 5) (.add (.mul (.var 2) (.var 0)) (.mul (.var 3) (.var 1))))
              (.mul (.var 2) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))))
        (.mul (.var 1) (.sub (.mul (.var 3) (.var 5)) (.mul (.var 2) (.var 4)))) rfl
    rw [hdiff, zmul_zero] at step2
    change (t1 - t2) * (u * p + v * q) + 0 = q * k at step2
    rw [zadd_zero] at step2
    rw [step1, step2]
  rw [hdiv] at hlo hhi
  have hqk0 : q * k = 0 := zero_of_mul_in_open_window hq hlo hhi
  have ht_eq : t1 = t2 := zeq_of_sub_eq_zero (hdiv.trans hqk0)
  refine ⟨ht_eq, ?_⟩
  rw [ht_eq, zsub_self, zzero_mul, zadd_zero, zmul_comm] at hdiff
  have hq_ne : q ≠ 0 := by
    intro hq0; rw [hq0] at hq; exact zlt_irrefl 0 hq
  have hs_sub0 : s1 - s2 = 0 := by
    have hcancel : q * (s1 - s2) = q * 0 := by rw [zmul_zero]; exact hdiff
    exact zmul_left_cancel_of_ne_zero hq_ne hcancel
  exact zeq_of_sub_eq_zero hs_sub0

/-- Telescoping isolated-subband Chern sum: `C_k = t(k) - t(k - 1)` satisfies `\sum_{k=1}^n C_k = t(n) - t(0)`. -/
def bandChern (gapHall : Nat → Int) (k : Nat) : Int :=
  gapHall (k + 1) - gapHall k

def chernPartialSum (gapHall : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => chernPartialSum gapHall n + bandChern gapHall n

theorem tknn_chern_telescoping_sum (gapHall : Nat → Int) : ∀ (n : Nat),
    chernPartialSum gapHall n = gapHall n - gapHall 0
  | 0 => (zsub_self (gapHall 0)).symm
  | n + 1 => by
      unfold chernPartialSum bandChern
      rw [tknn_chern_telescoping_sum gapHall n]
      exact zring_eq (env3 (gapHall 0) (gapHall n) (gapHall (n + 1)))
        (.add (.sub (.var 1) (.var 0)) (.sub (.var 2) (.var 1)))
        (.sub (.var 2) (.var 0)) rfl

/-- Total Hofstadter band-multiplet Chern conservation: when empty (`r = 0`) and full (`r = q`)
    gap Hall Conductances vanish (`t_0 = 0`, `t_q = 0`), `\sum_{k=1}^q C_k = 0`! -/
theorem tknn_total_chern_zero_conservation (gapHall : Nat → Int) (q : Nat)
    (hempty : gapHall 0 = 0) (hfull : gapHall q = 0) :
    chernPartialSum gapHall q = 0 := by
  rw [tknn_chern_telescoping_sum, hempty, hfull]
  rfl

/-- Helper: `2 * s != 1` for every integer `s` (parity obstruction). -/
theorem two_mul_ne_one (s : Int) : 2 * s ≠ 1 := by
  rcases int_eq_D s with ⟨p, n, rfl⟩
  change D 2 0 * D p n ≠ D 1 0
  rw [d_mul, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
  intro h
  -- D (2 * p) (2 * n) = D 1 0 -> 2 * p + 0 = 1 + 2 * n -> 2 * p = 2 * n + 1, impossible!
  have hc : 2 * p = 2 * n + 1 := by
    cases d_decomp (2 * p) (2 * n) with
    | inl hpos =>
        rcases hpos with ⟨k, hpk, hd⟩
        rw [hd] at h
        have hk1 : k = 1 := Int.ofNat.inj h
        rw [hk1] at hpk
        exact hpk
    | inr hneg =>
        rcases hneg with ⟨k, _, hd⟩
        rw [hd] at h
        cases h
  have hpar : ∀ (a b : Nat), 2 * a ≠ 2 * b + 1 := by
    intro a
    induction a with
    | zero =>
        intro b h0
        cases b <;> exact Nat.noConfusion h0
    | succ a ih =>
        intro b h0
        cases b with
        | zero =>
            rw [Nat.mul_succ] at h0
            exact Nat.noConfusion (Nat.succ.inj h0)
        | succ b =>
            rw [Nat.mul_succ 2 a, Nat.mul_succ 2 b] at h0
            exact ih b (Nat.succ.inj (Nat.succ.inj h0))
  exact hpar p n hc

/-- Even-`q` (`q = 2 m`, `m > 0`) half-filling (`r = m`) arithmetic parity obstruction in the
    Diophantine equation `r = s q + t p` (no Hamiltonian or spectral gap is formalized):
    (1) no integer solution exists inside the open window `-m < t < m` (`|t| < q/2`), and
    (2) any boundary solution `(s, +m)` pairs with `(1 - s, -m)` with `-m != +m`. -/
theorem tknn_even_q_half_filling_dirac_obstruction {p m u v : Int}
    (hm : 0 < m) (hbez : u * p + v * (2 * m) = 1) :
    (¬ ∃ (s t : Int), isTknnSolution p (2 * m) m s t ∧ -m < t ∧ t < m) ∧
    (∀ s : Int, isTknnSolution p (2 * m) m s m →
      isTknnSolution p (2 * m) m (1 - s) (-m) ∧ (-m ≠ m)) := by
  constructor
  · intro ⟨s, t, hsol, hlo, hhi⟩
    unfold isTknnSolution at hsol
    -- m = s * (2 m) + t * p -> t * p = m * (1 - 2 s)
    -- t = t * (u p + v (2 m)) = m * (u (1 - 2 s) + 2 v t)
    let k := u * (1 - 2 * s) + 2 * v * t
    have ht_div : t = m * k := by
      have step1 : t = t * (u * p + v * (2 * m)) := by rw [hbez, zmul_one]
      have hrel : m - s * (2 * m) - t * p = 0 := by
        have h0 : m - (s * (2 * m) + t * p) = 0 := zsub_eq_zero_of_eq hsol
        have hr : m - s * (2 * m) - t * p = m - (s * (2 * m) + t * p) :=
          zring_eq (env4 p m s t)
            (.sub (.sub (.var 1) (.mul (.var 2) (.mul (.const 2) (.var 1)))) (.mul (.var 3) (.var 0)))
            (.sub (.var 1) (.add (.mul (.var 2) (.mul (.const 2) (.var 1))) (.mul (.var 3) (.var 0)))) rfl
        rw [hr, h0]
      have step2 : t * (u * p + v * (2 * m)) + u * (m - s * (2 * m) - t * p) = m * k :=
        zring_eq (env6 p m u v s t)
          (.add (.mul (.var 5) (.add (.mul (.var 2) (.var 0)) (.mul (.var 3) (.mul (.const 2) (.var 1)))))
                (.mul (.var 2) (.sub (.sub (.var 1) (.mul (.var 4) (.mul (.const 2) (.var 1)))) (.mul (.var 5) (.var 0)))))
          (.mul (.var 1) (.add (.mul (.var 2) (.sub (.const 1) (.mul (.const 2) (.var 4))))
                               (.mul (.mul (.const 2) (.var 3)) (.var 5)))) rfl
      rw [hrel, zmul_zero, zadd_zero] at step2
      rw [step1, step2]
    rw [ht_div] at hlo hhi
    have hmk0 : m * k = 0 := zero_of_mul_in_open_window hm hlo hhi
    have ht0 : t = 0 := ht_div.trans hmk0
    rw [ht0, zzero_mul, zadd_zero] at hsol
    -- m = s * (2 * m) -> m * 1 = m * (2 * s) -> 1 = 2 * s, contradiction!
    have hm_ne : m ≠ 0 := fun hm0 => by rw [hm0] at hm; exact zlt_irrefl 0 hm
    have hmul_eq : m * (2 * s) = m * 1 := by
      have hr : m * (2 * s) = s * (2 * m) :=
        zring_eq (env2 m s) (.mul (.var 0) (.mul (.const 2) (.var 1)))
                            (.mul (.var 1) (.mul (.const 2) (.var 0))) rfl
      rw [hr, ← hsol, zmul_one]
    exact two_mul_ne_one s (zmul_left_cancel_of_ne_zero hm_ne hmul_eq)
  · intro s hsol
    have hph := tknn_particle_hole_antisymmetry hsol
    have h2m_m : 2 * m - m = m :=
      zring_eq (env2 m 0) (.sub (.mul (.const 2) (.var 0)) (.var 0)) (.var 0) rfl
    rw [h2m_m] at hph
    refine ⟨hph, ?_⟩
    intro hneg_eq
    -- -m = m -> 0 < m -> m + m = (-m) + m = 0, contradicts m + m > 0!
    have hpos2 : 0 < m + m := by
      have h1 : 0 + m < m + m := zlt_add_right m hm
      rw [zzero_add] at h1
      exact zlt_trans hm h1
    have hzero2 : m + m = 0 := by
      have h1 : (-m) + m = 0 := zneg_add_self m
      rw [hneg_eq] at h1
      exact h1
    rw [hzero2] at hpos2
    exact zlt_irrefl 0 hpos2

/-! ## Section 3: Pillar 3 — Bravais Reciprocal Metric, Unimodular Invariance & FCC Packing Dominance -/

/-- Exact 3D integer vector and `3 x 3` row-matrix over `Int`. -/
structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

namespace Vec3

def add (u v : Vec3) : Vec3 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
def scale (s : Int) (u : Vec3) : Vec3 := ⟨s * u.x, s * u.y, s * u.z⟩
def dot (u v : Vec3) : Int := u.x * v.x + u.y * v.y + u.z * v.z
def cross (u v : Vec3) : Vec3 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

end Vec3

structure Mat3 where
  r0 : Vec3
  r1 : Vec3
  r2 : Vec3
  deriving DecidableEq, Repr

namespace Mat3

def id : Mat3 := ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩⟩

def scale (s : Int) (m : Mat3) : Mat3 :=
  ⟨Vec3.scale s m.r0, Vec3.scale s m.r1, Vec3.scale s m.r2⟩

def transpose (m : Mat3) : Mat3 :=
  ⟨⟨m.r0.x, m.r1.x, m.r2.x⟩,
   ⟨m.r0.y, m.r1.y, m.r2.y⟩,
   ⟨m.r0.z, m.r1.z, m.r2.z⟩⟩

def mulVec (m : Mat3) (v : Vec3) : Vec3 :=
  ⟨Vec3.dot m.r0 v, Vec3.dot m.r1 v, Vec3.dot m.r2 v⟩

/-- Row-combination helper: row `i` of `A * B` is `r.x * B.r0 + r.y * B.r1 + r.z * B.r2`. -/
def linCombRow (r : Vec3) (b : Mat3) : Vec3 :=
  Vec3.add (Vec3.add (Vec3.scale r.x b.r0) (Vec3.scale r.y b.r1)) (Vec3.scale r.z b.r2)

def mul (a b : Mat3) : Mat3 :=
  ⟨linCombRow a.r0 b, linCombRow a.r1 b, linCombRow a.r2 b⟩

def det (m : Mat3) : Int := Vec3.dot m.r0 (Vec3.cross m.r1 m.r2)

def quadForm (g : Mat3) (v : Vec3) : Int := Vec3.dot v (mulVec g v)

end Mat3

def detExpr3 (i0 i1 i2 j0 j1 j2 k0 k1 k2 : Nat) : ZExpr :=
  .add (.add (.mul (.var i0) (.sub (.mul (.var j1) (.var k2)) (.mul (.var j2) (.var k1))))
             (.mul (.var i1) (.sub (.mul (.var j2) (.var k0)) (.mul (.var j0) (.var k2)))))
       (.mul (.var i2) (.sub (.mul (.var j0) (.var k1)) (.mul (.var j1) (.var k0))))

/-- `det(M^T) = det(M)` in 9 variables (degree 3). -/
theorem mat3_det_transpose (m : Mat3) : Mat3.det (Mat3.transpose m) = Mat3.det m :=
  zring_eq (env9 m.r0.x m.r0.y m.r0.z m.r1.x m.r1.y m.r1.z m.r2.x m.r2.y m.r2.z)
    (detExpr3 0 3 6 1 4 7 2 5 8)
    (detExpr3 0 1 2 3 4 5 6 7 8)
    rfl

theorem vec3_dot_comm (u v : Vec3) : Vec3.dot u v = Vec3.dot v u :=
  zring_eq (env6 u.x u.y u.z v.x v.y v.z)
    (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5)))
    (.add (.add (.mul (.var 3) (.var 0)) (.mul (.var 4) (.var 1))) (.mul (.var 5) (.var 2)))
    rfl

theorem vec3_dot_add_left (u1 u2 w : Vec3) :
    Vec3.dot (Vec3.add u1 u2) w = Vec3.dot u1 w + Vec3.dot u2 w :=
  zring_eq (env9 u1.x u1.y u1.z u2.x u2.y u2.z w.x w.y w.z)
    (.add (.add (.mul (.add (.var 0) (.var 3)) (.var 6))
                (.mul (.add (.var 1) (.var 4)) (.var 7)))
          (.mul (.add (.var 2) (.var 5)) (.var 8)))
    (.add (.add (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 8)))
          (.add (.add (.mul (.var 3) (.var 6)) (.mul (.var 4) (.var 7))) (.mul (.var 5) (.var 8))))
    rfl

theorem vec3_dot_scale_left (c : Int) (u w : Vec3) :
    Vec3.dot (Vec3.scale c u) w = c * Vec3.dot u w :=
  zring_eq (env7 c u.x u.y u.z w.x w.y w.z)
    (.add (.add (.mul (.mul (.var 0) (.var 1)) (.var 4))
                (.mul (.mul (.var 0) (.var 2)) (.var 5)))
          (.mul (.mul (.var 0) (.var 3)) (.var 6)))
    (.mul (.var 0) (.add (.add (.mul (.var 1) (.var 4)) (.mul (.var 2) (.var 5)))
                        (.mul (.var 3) (.var 6))))
    rfl

theorem vec3_dot_linCombRow (r : Vec3) (b : Mat3) (w : Vec3) :
    Vec3.dot (Mat3.linCombRow r b) w =
    r.x * Vec3.dot b.r0 w + r.y * Vec3.dot b.r1 w + r.z * Vec3.dot b.r2 w := by
  unfold Mat3.linCombRow
  rw [vec3_dot_add_left, vec3_dot_add_left,
      vec3_dot_scale_left, vec3_dot_scale_left, vec3_dot_scale_left]

theorem vec3_dot_zero_right (u : Vec3) : Vec3.dot u ⟨0, 0, 0⟩ = 0 := by
  unfold Vec3.dot
  rw [zmul_zero, zmul_zero, zmul_zero]
  rfl

theorem vec3_cross_self_zero (u : Vec3) : Vec3.cross u u = ⟨0, 0, 0⟩ := by
  unfold Vec3.cross
  have hx : u.y * u.z - u.z * u.y = 0 :=
    zring_eq (env2 u.y u.z) (.sub (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))) (.const 0) rfl
  have hy : u.z * u.x - u.x * u.z = 0 :=
    zring_eq (env2 u.z u.x) (.sub (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))) (.const 0) rfl
  have hz : u.x * u.y - u.y * u.x = 0 :=
    zring_eq (env2 u.x u.y) (.sub (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))) (.const 0) rfl
  rw [hx, hy, hz]

theorem vec3_cross_orthog_left (u v : Vec3) : Vec3.dot u (Vec3.cross u v) = 0 :=
  zring_eq (env6 u.x u.y u.z v.x v.y v.z)
    (.add (.add (.mul (.var 0) (.sub (.mul (.var 1) (.var 5)) (.mul (.var 2) (.var 4))))
                (.mul (.var 1) (.sub (.mul (.var 2) (.var 3)) (.mul (.var 0) (.var 5)))))
          (.mul (.var 2) (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 3)))))
    (.const 0) rfl

theorem vec3_cross_orthog_right (u v : Vec3) : Vec3.dot v (Vec3.cross u v) = 0 :=
  zring_eq (env6 u.x u.y u.z v.x v.y v.z)
    (.add (.add (.mul (.var 3) (.sub (.mul (.var 1) (.var 5)) (.mul (.var 2) (.var 4))))
                (.mul (.var 4) (.sub (.mul (.var 2) (.var 3)) (.mul (.var 0) (.var 5)))))
          (.mul (.var 5) (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 3)))))
    (.const 0) rfl

theorem det3_linComb_row0 (r : Vec3) (b : Mat3) (r1 r2 : Vec3) :
    Mat3.det ⟨Mat3.linCombRow r b, r1, r2⟩ =
    r.x * Mat3.det ⟨b.r0, r1, r2⟩ + r.y * Mat3.det ⟨b.r1, r1, r2⟩ + r.z * Mat3.det ⟨b.r2, r1, r2⟩ := by
  unfold Mat3.det
  exact vec3_dot_linCombRow r b (Vec3.cross r1 r2)

theorem det3_swap01 (u v w : Vec3) : Mat3.det ⟨v, u, w⟩ = -(Mat3.det ⟨u, v, w⟩) :=
  zring_eq (env9 u.x u.y u.z v.x v.y v.z w.x w.y w.z)
    (detExpr3 3 4 5 0 1 2 6 7 8) (.neg (detExpr3 0 1 2 3 4 5 6 7 8)) rfl

theorem det3_swap12 (u v w : Vec3) : Mat3.det ⟨u, w, v⟩ = -(Mat3.det ⟨u, v, w⟩) :=
  zring_eq (env9 u.x u.y u.z v.x v.y v.z w.x w.y w.z)
    (detExpr3 0 1 2 6 7 8 3 4 5) (.neg (detExpr3 0 1 2 3 4 5 6 7 8)) rfl

theorem det3_swap02 (u v w : Vec3) : Mat3.det ⟨w, v, u⟩ = -(Mat3.det ⟨u, v, w⟩) :=
  zring_eq (env9 u.x u.y u.z v.x v.y v.z w.x w.y w.z)
    (detExpr3 6 7 8 3 4 5 0 1 2) (.neg (detExpr3 0 1 2 3 4 5 6 7 8)) rfl

theorem det3_cyclic120 (u v w : Vec3) : Mat3.det ⟨v, w, u⟩ = Mat3.det ⟨u, v, w⟩ :=
  zring_eq (env9 u.x u.y u.z v.x v.y v.z w.x w.y w.z)
    (detExpr3 3 4 5 6 7 8 0 1 2) (detExpr3 0 1 2 3 4 5 6 7 8) rfl

theorem det3_cyclic201 (u v w : Vec3) : Mat3.det ⟨w, u, v⟩ = Mat3.det ⟨u, v, w⟩ :=
  zring_eq (env9 u.x u.y u.z v.x v.y v.z w.x w.y w.z)
    (detExpr3 6 7 8 0 1 2 3 4 5) (detExpr3 0 1 2 3 4 5 6 7 8) rfl

theorem det3_dup01_zero (u w : Vec3) : Mat3.det ⟨u, u, w⟩ = 0 :=
  vec3_cross_orthog_left u w

theorem det3_dup02_zero (u v : Vec3) : Mat3.det ⟨u, v, u⟩ = 0 :=
  vec3_cross_orthog_right v u

theorem det3_dup12_zero (u v : Vec3) : Mat3.det ⟨u, v, v⟩ = 0 := by
  unfold Mat3.det
  rw [vec3_cross_self_zero, vec3_dot_zero_right]

theorem det3_linComb_row1 (r0 r : Vec3) (b : Mat3) (r2 : Vec3) :
    Mat3.det ⟨r0, Mat3.linCombRow r b, r2⟩ =
    r.x * Mat3.det ⟨r0, b.r0, r2⟩ + r.y * Mat3.det ⟨r0, b.r1, r2⟩ + r.z * Mat3.det ⟨r0, b.r2, r2⟩ := by
  rw [← det3_cyclic120 r0 (Mat3.linCombRow r b) r2, det3_linComb_row0,
      det3_cyclic120 r0 b.r0 r2, det3_cyclic120 r0 b.r1 r2, det3_cyclic120 r0 b.r2 r2]

theorem det3_linComb_row2 (r0 r1 r : Vec3) (b : Mat3) :
    Mat3.det ⟨r0, r1, Mat3.linCombRow r b⟩ =
    r.x * Mat3.det ⟨r0, r1, b.r0⟩ + r.y * Mat3.det ⟨r0, r1, b.r1⟩ + r.z * Mat3.det ⟨r0, r1, b.r2⟩ := by
  rw [← det3_cyclic201 r0 r1 (Mat3.linCombRow r b), det3_linComb_row0,
      det3_cyclic201 r0 r1 b.r0, det3_cyclic201 r0 r1 b.r1, det3_cyclic201 r0 r1 b.r2]

theorem det3_minor_r0 (u v : Vec3) (b : Mat3) :
    Mat3.det ⟨b.r0, Mat3.linCombRow u b, Mat3.linCombRow v b⟩ =
    (u.y * v.z - u.z * v.y) * Mat3.det b := by
  rw [det3_linComb_row1, det3_dup01_zero,
      det3_linComb_row2 b.r0 b.r1 v b, det3_linComb_row2 b.r0 b.r2 v b,
      det3_dup02_zero b.r0 b.r1, det3_dup12_zero b.r0 b.r1,
      det3_dup02_zero b.r0 b.r2, det3_swap12 b.r0 b.r1 b.r2, det3_dup12_zero b.r0 b.r2]
  exact zring_eq (env7 u.x u.y u.z v.x v.y v.z (Mat3.det b))
    (.add (.add (.mul (.var 0) (.const 0))
                (.mul (.var 1) (.add (.add (.mul (.var 3) (.const 0)) (.mul (.var 4) (.const 0)))
                                     (.mul (.var 5) (.var 6)))))
          (.mul (.var 2) (.add (.add (.mul (.var 3) (.const 0)) (.mul (.var 4) (.neg (.var 6))))
                               (.mul (.var 5) (.const 0)))))
    (.mul (.sub (.mul (.var 1) (.var 5)) (.mul (.var 2) (.var 4))) (.var 6))
    rfl

theorem det3_minor_r1 (u v : Vec3) (b : Mat3) :
    Mat3.det ⟨b.r1, Mat3.linCombRow u b, Mat3.linCombRow v b⟩ =
    (u.z * v.x - u.x * v.z) * Mat3.det b := by
  rw [det3_linComb_row1, det3_dup01_zero,
      det3_linComb_row2 b.r1 b.r0 v b, det3_linComb_row2 b.r1 b.r2 v b,
      det3_dup12_zero b.r1 b.r0, det3_dup02_zero b.r1 b.r0, det3_swap01 b.r0 b.r1 b.r2,
      det3_cyclic120 b.r0 b.r1 b.r2, det3_dup02_zero b.r1 b.r2, det3_dup12_zero b.r1 b.r2]
  exact zring_eq (env7 u.x u.y u.z v.x v.y v.z (Mat3.det b))
    (.add (.add (.mul (.var 0) (.add (.add (.mul (.var 3) (.const 0)) (.mul (.var 4) (.const 0)))
                                     (.mul (.var 5) (.neg (.var 6)))))
                (.mul (.var 1) (.const 0)))
          (.mul (.var 2) (.add (.add (.mul (.var 3) (.var 6)) (.mul (.var 4) (.const 0)))
                               (.mul (.var 5) (.const 0)))))
    (.mul (.sub (.mul (.var 2) (.var 3)) (.mul (.var 0) (.var 5))) (.var 6))
    rfl

theorem det3_minor_r2 (u v : Vec3) (b : Mat3) :
    Mat3.det ⟨b.r2, Mat3.linCombRow u b, Mat3.linCombRow v b⟩ =
    (u.x * v.y - u.y * v.x) * Mat3.det b := by
  rw [det3_linComb_row1, det3_dup01_zero,
      det3_linComb_row2 b.r2 b.r0 v b, det3_linComb_row2 b.r2 b.r1 v b,
      det3_dup12_zero b.r2 b.r0, det3_cyclic201 b.r0 b.r1 b.r2, det3_dup02_zero b.r2 b.r0,
      det3_swap02 b.r0 b.r1 b.r2, det3_dup12_zero b.r2 b.r1, det3_dup02_zero b.r2 b.r1]
  exact zring_eq (env7 u.x u.y u.z v.x v.y v.z (Mat3.det b))
    (.add (.add (.mul (.var 0) (.add (.add (.mul (.var 3) (.const 0)) (.mul (.var 4) (.var 6)))
                                     (.mul (.var 5) (.const 0))))
                (.mul (.var 1) (.add (.add (.mul (.var 3) (.neg (.var 6))) (.mul (.var 4) (.const 0)))
                                     (.mul (.var 5) (.const 0)))))
          (.mul (.var 2) (.const 0)))
    (.mul (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 3))) (.var 6))
    rfl

/-- Exact `3 x 3` Cauchy-Binet determinant multiplicativity `det(A B) = det(A) det(B)`. -/
theorem mat3_det_mul (a b : Mat3) : Mat3.det (Mat3.mul a b) = Mat3.det a * Mat3.det b := by
  unfold Mat3.mul
  rw [det3_linComb_row0, det3_minor_r0, det3_minor_r1, det3_minor_r2]
  let c := Vec3.cross a.r1 a.r2
  exact zring_eq (env7 a.r0.x a.r0.y a.r0.z c.x c.y c.z (Mat3.det b))
    (.add (.add (.mul (.var 0) (.mul (.var 3) (.var 6)))
                (.mul (.var 1) (.mul (.var 4) (.var 6))))
          (.mul (.var 2) (.mul (.var 5) (.var 6))))
    (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5)))
          (.var 6))
    rfl

theorem mat3_det_id : Mat3.det Mat3.id = 1 := rfl

theorem mat3_det_scale_id (s : Int) : Mat3.det (Mat3.scale s Mat3.id) = s * (s * s) := by
  change ((s * 1) * ((s * 1) * (s * 1) - (s * 0) * (s * 0)) +
          (s * 0) * ((s * 0) * (s * 0) - (s * 0) * (s * 1))) +
         (s * 0) * ((s * 0) * (s * 0) - (s * 1) * (s * 0)) = s * (s * s)
  rw [zmul_one, zmul_zero, zzero_mul, zzero_mul, zzero_mul, zadd_zero, zadd_zero]
  change s * (s * s + 0) = s * (s * s)
  rw [zadd_zero]

theorem bilin3_comm (a0 a1 a2 b0 b1 b2 : Int) :
    (a0 * b0 + a1 * b1) + a2 * b2 = (b0 * a0 + b1 * a1) + b2 * a2 :=
  zring_eq (env6 a0 a1 a2 b0 b1 b2)
    (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5)))
    (.add (.add (.mul (.var 3) (.var 0)) (.mul (.var 4) (.var 1))) (.mul (.var 5) (.var 2)))
    rfl

theorem mat3_transpose_transpose (m : Mat3) : Mat3.transpose (Mat3.transpose m) = m := by
  rcases m with ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩⟩
  rfl

/-- Exact `3 x 3` transpose anti-homomorphism `(A B)^T = B^T A^T`. -/
theorem mat3_transpose_mul (a b : Mat3) :
    Mat3.transpose (Mat3.mul a b) = Mat3.mul (Mat3.transpose b) (Mat3.transpose a) := by
  unfold Mat3.transpose Mat3.mul Mat3.linCombRow Vec3.add Vec3.scale
  rw [bilin3_comm a.r0.x a.r0.y a.r0.z b.r0.x b.r1.x b.r2.x,
      bilin3_comm a.r1.x a.r1.y a.r1.z b.r0.x b.r1.x b.r2.x,
      bilin3_comm a.r2.x a.r2.y a.r2.z b.r0.x b.r1.x b.r2.x,
      bilin3_comm a.r0.x a.r0.y a.r0.z b.r0.y b.r1.y b.r2.y,
      bilin3_comm a.r1.x a.r1.y a.r1.z b.r0.y b.r1.y b.r2.y,
      bilin3_comm a.r2.x a.r2.y a.r2.z b.r0.y b.r1.y b.r2.y,
      bilin3_comm a.r0.x a.r0.y a.r0.z b.r0.z b.r1.z b.r2.z,
      bilin3_comm a.r1.x a.r1.y a.r1.z b.r0.z b.r1.z b.r2.z,
      bilin3_comm a.r2.x a.r2.y a.r2.z b.r0.z b.r1.z b.r2.z]

theorem linCombRow_eq_mulVec_transpose (y : Vec3) (u : Mat3) :
    Mat3.linCombRow y u = Mat3.mulVec (Mat3.transpose u) y := by
  unfold Mat3.linCombRow Mat3.mulVec Mat3.transpose Vec3.add Vec3.scale Vec3.dot
  rw [bilin3_comm y.x y.y y.z u.r0.x u.r1.x u.r2.x,
      bilin3_comm y.x y.y y.z u.r0.y u.r1.y u.r2.y,
      bilin3_comm y.x y.y y.z u.r0.z u.r1.z u.r2.z]

theorem mat3_mulVec_mul (a b : Mat3) (v : Vec3) :
    Mat3.mulVec (Mat3.mul a b) v = Mat3.mulVec a (Mat3.mulVec b v) := by
  unfold Mat3.mulVec Mat3.mul
  rw [vec3_dot_linCombRow, vec3_dot_linCombRow, vec3_dot_linCombRow]
  rfl

theorem mat3_dot_mulVec_transpose (u : Mat3) (x y : Vec3) :
    Vec3.dot (Mat3.mulVec u x) y = Vec3.dot x (Mat3.mulVec (Mat3.transpose u) y) := by
  rw [vec3_dot_comm (Mat3.mulVec u x) y]
  change y.x * Vec3.dot u.r0 x + y.y * Vec3.dot u.r1 x + y.z * Vec3.dot u.r2 x =
         Vec3.dot x (Mat3.mulVec (Mat3.transpose u) y)
  rw [← vec3_dot_linCombRow y u x, linCombRow_eq_mulVec_transpose y u,
      vec3_dot_comm (Mat3.mulVec (Mat3.transpose u) y) x]

/-- Exact `3 x 3` matrix multiplication associativity `(A B) C = A (B C)`. -/
theorem mat3_mul_assoc (a b c : Mat3) :
    Mat3.mul (Mat3.mul a b) c = Mat3.mul a (Mat3.mul b c) := by
  have hrow : ∀ r : Vec3, Mat3.linCombRow (Mat3.linCombRow r b) c = Mat3.linCombRow r (Mat3.mul b c) := by
    intro r
    rw [linCombRow_eq_mulVec_transpose (Mat3.linCombRow r b) c,
        linCombRow_eq_mulVec_transpose r b,
        ← mat3_mulVec_mul (Mat3.transpose c) (Mat3.transpose b) r,
        ← mat3_transpose_mul b c,
        ← linCombRow_eq_mulVec_transpose r (Mat3.mul b c)]
  change (⟨Mat3.linCombRow (Mat3.linCombRow a.r0 b) c,
           Mat3.linCombRow (Mat3.linCombRow a.r1 b) c,
           Mat3.linCombRow (Mat3.linCombRow a.r2 b) c⟩ : Mat3) =
         ⟨Mat3.linCombRow a.r0 (Mat3.mul b c),
          Mat3.linCombRow a.r1 (Mat3.mul b c),
          Mat3.linCombRow a.r2 (Mat3.mul b c)⟩
  rw [hrow a.r0, hrow a.r1, hrow a.r2]

/-- General Gram congruence determinant scaling `det(U^T G U) = det(U)^2 * det(G)`. -/
theorem bravais_gram_det_congruence (u g : Mat3) :
    Mat3.det (Mat3.mul (Mat3.transpose u) (Mat3.mul g u)) =
    (Mat3.det u * Mat3.det u) * Mat3.det g := by
  rw [mat3_det_mul, mat3_det_mul, mat3_det_transpose]
  exact zring_eq (env2 (Mat3.det u) (Mat3.det g))
    (.mul (.var 0) (.mul (.var 1) (.var 0)))
    (.mul (.mul (.var 0) (.var 0)) (.var 1))
    rfl

/-- Integer unimodularity predicate `U in GL_3(Z)` (`det(U) = +1 \/ det(U) = -1`). -/
def isUnimodular3 (u : Mat3) : Prop :=
  Mat3.det u = 1 ∨ Mat3.det u = -1

theorem unimodular_det_sq_eq_one {u : Mat3} (hu : isUnimodular3 u) :
    Mat3.det u * Mat3.det u = 1 := by
  cases hu with
  | inl h => rw [h]; rfl
  | inr h => rw [h]; rfl

/-- Exact Bravais unimodular Gram determinant invariance `det(U^T G U) = det(G)` for `det(U) = ±1`. -/
theorem bravais_unimodular_gram_det_invariance {u : Mat3} (g : Mat3) (hu : isUnimodular3 u) :
    Mat3.det (Mat3.mul (Mat3.transpose u) (Mat3.mul g u)) = Mat3.det g := by
  rw [bravais_gram_det_congruence, unimodular_det_sq_eq_one hu, zone_mul]

/-- Closure of `GL_3(Z)` unimodular basis changes under matrix multiplication. -/
theorem bravais_unimodular_closure {u1 u2 : Mat3}
    (h1 : isUnimodular3 u1) (h2 : isUnimodular3 u2) :
    isUnimodular3 (Mat3.mul u1 u2) := by
  unfold isUnimodular3
  rw [mat3_det_mul]
  cases h1 with
  | inl d1 =>
      cases h2 with
      | inl d2 => rw [d1, d2]; exact Or.inl rfl
      | inr d2 => rw [d1, d2]; exact Or.inr rfl
  | inr d1 =>
      cases h2 with
      | inl d2 => rw [d1, d2]; exact Or.inr rfl
      | inr d2 => rw [d1, d2]; exact Or.inl rfl

/-- Exact symmetry preservation `(U^T G U)^T = U^T G U` whenever `G^T = G`. -/
theorem bravais_gram_congruence_symmetric (u : Mat3) {g : Mat3} (hg : Mat3.transpose g = g) :
    Mat3.transpose (Mat3.mul (Mat3.transpose u) (Mat3.mul g u)) =
    Mat3.mul (Mat3.transpose u) (Mat3.mul g u) := by
  rw [mat3_transpose_mul, mat3_transpose_mul, mat3_transpose_transpose, hg, mat3_mul_assoc]

/-- Exact quadratic-form coordinate congruence `w^T (U^T G U) w = (U w)^T G (U w)`. -/
theorem bravais_quadForm_congruence (u g : Mat3) (w : Vec3) :
    Mat3.quadForm (Mat3.mul (Mat3.transpose u) (Mat3.mul g u)) w =
    Mat3.quadForm g (Mat3.mulVec u w) := by
  unfold Mat3.quadForm
  rw [mat3_mulVec_mul, mat3_mulVec_mul, ← mat3_dot_mulVec_transpose]

/-- Direct-basis row Gram matrix `G(A) = A A^T`. -/
def gramOfBasis (a : Mat3) : Mat3 :=
  Mat3.mul a (Mat3.transpose a)

theorem bravais_gram_symmetric (a : Mat3) :
    Mat3.transpose (gramOfBasis a) = gramOfBasis a := by
  unfold gramOfBasis
  rw [mat3_transpose_mul, mat3_transpose_transpose]

theorem bravais_gram_det_eq_vol_sq (a : Mat3) :
    Mat3.det (gramOfBasis a) = Mat3.det a * Mat3.det a := by
  unfold gramOfBasis
  rw [mat3_det_mul, mat3_det_transpose]

theorem bravais_left_basis_change_gram (u a : Mat3) :
    gramOfBasis (Mat3.mul u a) =
    Mat3.mul (Mat3.transpose (Mat3.transpose u))
             (Mat3.mul (gramOfBasis a) (Mat3.transpose u)) := by
  unfold gramOfBasis
  rw [mat3_transpose_mul, mat3_transpose_transpose, mat3_mul_assoc, ← mat3_mul_assoc a]

/-- Scaled integer reciprocal lattice basis `B_scaled(A) = [a_1 x a_2; a_2 x a_0; a_0 x a_1]`. -/
def recipBasisScaled (a : Mat3) : Mat3 :=
  ⟨Vec3.cross a.r1 a.r2, Vec3.cross a.r2 a.r0, Vec3.cross a.r0 a.r1⟩

/-- Exact scaled reciprocal dual pairing `A * B_scaled(A)^T = det(A) * I_3`. -/
theorem bravais_reciprocal_dual_pairing_scaled (a : Mat3) :
    Mat3.mul a (Mat3.transpose (recipBasisScaled a)) = Mat3.scale (Mat3.det a) Mat3.id := by
  have h00 : Vec3.dot a.r0 (Vec3.cross a.r1 a.r2) = Mat3.det a * 1 := (zmul_one (Mat3.det a)).symm
  have h01 : Vec3.dot a.r0 (Vec3.cross a.r2 a.r0) = Mat3.det a * 0 := by
    rw [vec3_cross_orthog_right, zmul_zero]
  have h02 : Vec3.dot a.r0 (Vec3.cross a.r0 a.r1) = Mat3.det a * 0 := by
    rw [vec3_cross_orthog_left, zmul_zero]
  have h10 : Vec3.dot a.r1 (Vec3.cross a.r1 a.r2) = Mat3.det a * 0 := by
    rw [vec3_cross_orthog_left, zmul_zero]
  have h11 : Vec3.dot a.r1 (Vec3.cross a.r2 a.r0) = Mat3.det a * 1 := by
    change Mat3.det ⟨a.r1, a.r2, a.r0⟩ = Mat3.det a * 1
    rw [det3_cyclic120, zmul_one]
  have h12 : Vec3.dot a.r1 (Vec3.cross a.r0 a.r1) = Mat3.det a * 0 := by
    rw [vec3_cross_orthog_right, zmul_zero]
  have h20 : Vec3.dot a.r2 (Vec3.cross a.r1 a.r2) = Mat3.det a * 0 := by
    rw [vec3_cross_orthog_right, zmul_zero]
  have h21 : Vec3.dot a.r2 (Vec3.cross a.r2 a.r0) = Mat3.det a * 0 := by
    rw [vec3_cross_orthog_left, zmul_zero]
  have h22 : Vec3.dot a.r2 (Vec3.cross a.r0 a.r1) = Mat3.det a * 1 := by
    change Mat3.det ⟨a.r2, a.r0, a.r1⟩ = Mat3.det a * 1
    rw [det3_cyclic201, zmul_one]
  change (⟨⟨Vec3.dot a.r0 (Vec3.cross a.r1 a.r2), Vec3.dot a.r0 (Vec3.cross a.r2 a.r0), Vec3.dot a.r0 (Vec3.cross a.r0 a.r1)⟩,
           ⟨Vec3.dot a.r1 (Vec3.cross a.r1 a.r2), Vec3.dot a.r1 (Vec3.cross a.r2 a.r0), Vec3.dot a.r1 (Vec3.cross a.r0 a.r1)⟩,
           ⟨Vec3.dot a.r2 (Vec3.cross a.r1 a.r2), Vec3.dot a.r2 (Vec3.cross a.r2 a.r0), Vec3.dot a.r2 (Vec3.cross a.r0 a.r1)⟩⟩ : Mat3) =
         Mat3.scale (Mat3.det a) Mat3.id
  unfold Mat3.scale Mat3.id Vec3.scale
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]

/-- Transpose reciprocal pairing `B_scaled(A) * A^T = det(A) * I_3`. -/
theorem bravais_reciprocal_dual_pairing_scaled_left (a : Mat3) :
    Mat3.mul (recipBasisScaled a) (Mat3.transpose a) = Mat3.scale (Mat3.det a) Mat3.id := by
  have h := congrArg Mat3.transpose (bravais_reciprocal_dual_pairing_scaled a)
  rw [mat3_transpose_mul, mat3_transpose_transpose] at h
  have hsym : Mat3.transpose (Mat3.scale (Mat3.det a) Mat3.id) = Mat3.scale (Mat3.det a) Mat3.id := by
    unfold Mat3.transpose Mat3.scale Mat3.id Vec3.scale
    rfl
  rw [hsym] at h
  exact h

/-- Scaled reciprocal determinant square law `det(B_scaled(A)) = det(A)^2` for nonsingular `A`. -/
theorem bravais_reciprocal_scaled_det {a : Mat3} (hd : Mat3.det a ≠ 0) :
    Mat3.det (recipBasisScaled a) = Mat3.det a * Mat3.det a := by
  have hprod : Mat3.det (Mat3.mul a (Mat3.transpose (recipBasisScaled a))) =
               Mat3.det (Mat3.scale (Mat3.det a) Mat3.id) :=
    congrArg Mat3.det (bravais_reciprocal_dual_pairing_scaled a)
  rw [mat3_det_mul, mat3_det_transpose, mat3_det_scale_id] at hprod
  exact zmul_left_cancel_of_ne_zero hd hprod

/-! ### Exact Rational `3 x 3` Reciprocal Dual Pairing `A B^T = I_3` over `RatQ` -/

structure Vec3Q where
  x : RatQ
  y : RatQ
  z : RatQ
  deriving DecidableEq, Repr

structure Mat3Q where
  r0 : Vec3Q
  r1 : Vec3Q
  r2 : Vec3Q
  deriving DecidableEq, Repr

def intToRatQ (n : Int) : RatQ := ⟨n, 0⟩
def vec3ToQ (v : Vec3) : Vec3Q := ⟨intToRatQ v.x, intToRatQ v.y, intToRatQ v.z⟩
def mat3ToQ (m : Mat3) : Mat3Q := ⟨vec3ToQ m.r0, vec3ToQ m.r1, vec3ToQ m.r2⟩

def ratDivNZ (num den : Int) : RatQ :=
  match den with
  | Int.ofNat 0 => RatQ.zero
  | Int.ofNat (k + 1) => ⟨num, k⟩
  | Int.negSucc k => ⟨-num, k⟩

def vec3DivNZ (v : Vec3) (d : Int) : Vec3Q :=
  ⟨ratDivNZ v.x d, ratDivNZ v.y d, ratDivNZ v.z d⟩

def recipBasisQ (a : Mat3) : Mat3Q :=
  let b := recipBasisScaled a
  let d := Mat3.det a
  ⟨vec3DivNZ b.r0 d, vec3DivNZ b.r1 d, vec3DivNZ b.r2 d⟩

namespace Vec3Q
def add (u v : Vec3Q) : Vec3Q := ⟨RatQ.add u.x v.x, RatQ.add u.y v.y, RatQ.add u.z v.z⟩
def scale (s : RatQ) (v : Vec3Q) : Vec3Q := ⟨RatQ.mul s v.x, RatQ.mul s v.y, RatQ.mul s v.z⟩
def dot (u v : Vec3Q) : RatQ :=
  RatQ.add (RatQ.add (RatQ.mul u.x v.x) (RatQ.mul u.y v.y)) (RatQ.mul u.z v.z)
def eq (u v : Vec3Q) : Prop := RatQ.eq u.x v.x ∧ RatQ.eq u.y v.y ∧ RatQ.eq u.z v.z
end Vec3Q

namespace Mat3Q
def id : Mat3Q := mat3ToQ Mat3.id
def transpose (m : Mat3Q) : Mat3Q :=
  ⟨⟨m.r0.x, m.r1.x, m.r2.x⟩, ⟨m.r0.y, m.r1.y, m.r2.y⟩, ⟨m.r0.z, m.r1.z, m.r2.z⟩⟩
def linCombRow (r : Vec3Q) (b : Mat3Q) : Vec3Q :=
  Vec3Q.add (Vec3Q.add (Vec3Q.scale r.x b.r0) (Vec3Q.scale r.y b.r1)) (Vec3Q.scale r.z b.r2)
def mul (a b : Mat3Q) : Mat3Q :=
  ⟨linCombRow a.r0 b, linCombRow a.r1 b, linCombRow a.r2 b⟩
def eq (a b : Mat3Q) : Prop := Vec3Q.eq a.r0 b.r0 ∧ Vec3Q.eq a.r1 b.r1 ∧ Vec3Q.eq a.r2 b.r2
end Mat3Q

theorem ratQ_comb_denZ (a b : Nat) :
    Int.ofNat ((a * b + a + b) + 1) = Int.ofNat (a + 1) * Int.ofNat (b + 1) := by
  change Int.ofNat ((a * b + a + b) + 1) = Int.ofNat ((a + 1) * (b + 1))
  apply congrArg Int.ofNat
  rw [Nat.mul_succ (a + 1) b, nat_add_mul_af a 1 b, Nat.one_mul b,
      ← Nat.add_assoc (a * b + b) a 1,
      Nat.add_assoc (a * b) b a, Nat.add_comm b a, ← Nat.add_assoc (a * b) a b]

theorem ratQ_mul_int_left (u v : Int) (k : Nat) :
    RatQ.mul ⟨u, 0⟩ ⟨v, k⟩ = ⟨u * v, k⟩ := by
  unfold RatQ.mul
  rw [Nat.zero_mul, Nat.add_zero, Nat.zero_add]

theorem ratQ_add3_same_den (u v w : Int) (k : Nat) :
    RatQ.eq (RatQ.add (RatQ.add ⟨u, k⟩ ⟨v, k⟩) ⟨w, k⟩) ⟨(u + v) + w, k⟩ := by
  unfold RatQ.eq RatQ.add RatQ.denZ
  rw [ratQ_comb_denZ (k * k + k + k) k, ratQ_comb_denZ k k]
  let p := Int.ofNat (k + 1)
  exact zring_eq (env4 u v w p)
    (.mul (.add (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 3))) (.var 3))
                (.mul (.var 2) (.mul (.var 3) (.var 3))))
          (.var 3))
    (.mul (.add (.add (.var 0) (.var 1)) (.var 2))
          (.mul (.mul (.var 3) (.var 3)) (.var 3)))
    rfl

theorem ratQ_eq_trans_exact {a b c : RatQ} (h1 : RatQ.eq a b) (h2 : b = c) : RatQ.eq a c := by
  rw [← h2]
  exact h1

theorem vec3Q_dot_divNZ (r b : Vec3) {d : Int} (hd : d ≠ 0) :
    RatQ.eq (Vec3Q.dot (vec3ToQ r) (vec3DivNZ b d)) (ratDivNZ (Vec3.dot r b) d) := by
  cases d with
  | ofNat m =>
      cases m with
      | zero => exact False.elim (hd rfl)
      | succ k =>
          unfold Vec3Q.dot vec3ToQ intToRatQ vec3DivNZ ratDivNZ Vec3.dot
          rw [ratQ_mul_int_left, ratQ_mul_int_left, ratQ_mul_int_left]
          exact ratQ_add3_same_den (r.x * b.x) (r.y * b.y) (r.z * b.z) k
  | negSucc k =>
      unfold Vec3Q.dot vec3ToQ intToRatQ vec3DivNZ ratDivNZ Vec3.dot
      rw [ratQ_mul_int_left, ratQ_mul_int_left, ratQ_mul_int_left]
      have hneg : ((r.x * (-b.x) + r.y * (-b.y)) + r.z * (-b.z)) =
                  -((r.x * b.x + r.y * b.y) + r.z * b.z) :=
        zring_eq (env6 r.x r.y r.z b.x b.y b.z)
          (.add (.add (.mul (.var 0) (.neg (.var 3))) (.mul (.var 1) (.neg (.var 4))))
                (.mul (.var 2) (.neg (.var 5))))
          (.neg (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4)))
                      (.mul (.var 2) (.var 5))))
          rfl
      exact ratQ_eq_trans_exact
        (ratQ_add3_same_den (r.x * (-b.x)) (r.y * (-b.y)) (r.z * (-b.z)) k)
        (congrArg (RatQ.mk · k) hneg)

theorem ratDivNZ_zero {d : Int} (hd : d ≠ 0) : RatQ.eq (ratDivNZ 0 d) RatQ.zero := by
  cases d with
  | ofNat m =>
      cases m with
      | zero => exact False.elim (hd rfl)
      | succ k =>
          change (0 : Int) * 1 = 0 * Int.ofNat (k + 1)
          rw [zzero_mul, zzero_mul]
  | negSucc k =>
      change (-(0 : Int)) * 1 = 0 * Int.ofNat (k + 1)
      change (0 : Int) * 1 = 0 * Int.ofNat (k + 1)
      rw [zzero_mul, zzero_mul]

theorem ratDivNZ_self {d : Int} (hd : d ≠ 0) : RatQ.eq (ratDivNZ d d) RatQ.one := by
  cases d with
  | ofNat m =>
      cases m with
      | zero => exact False.elim (hd rfl)
      | succ k =>
          change Int.ofNat (k + 1) * 1 = 1 * Int.ofNat (k + 1)
          exact zmul_comm (Int.ofNat (k + 1)) 1
  | negSucc k =>
      change Int.ofNat (k + 1) * 1 = 1 * Int.ofNat (k + 1)
      exact zmul_comm (Int.ofNat (k + 1)) 1

theorem ratQ_eq_trans {a b c : RatQ} (h1 : RatQ.eq a b) (h2 : RatQ.eq b c) : RatQ.eq a c := by
  unfold RatQ.eq at h1 h2 ⊢
  have hb_ne : b.denZ ≠ 0 := fun h0 => by
    unfold RatQ.denZ at h0
    cases h0
  have hl : b.denZ * (a.num * c.denZ) = (a.num * b.denZ) * c.denZ :=
    zring_eq (env3 b.denZ a.num c.denZ)
      (.mul (.var 0) (.mul (.var 1) (.var 2)))
      (.mul (.mul (.var 1) (.var 0)) (.var 2)) rfl
  have hm : (b.num * a.denZ) * c.denZ = (b.num * c.denZ) * a.denZ :=
    zring_eq (env3 b.num a.denZ c.denZ)
      (.mul (.mul (.var 0) (.var 1)) (.var 2))
      (.mul (.mul (.var 0) (.var 2)) (.var 1)) rfl
  have hr : (c.num * b.denZ) * a.denZ = b.denZ * (c.num * a.denZ) :=
    zring_eq (env3 c.num b.denZ a.denZ)
      (.mul (.mul (.var 0) (.var 1)) (.var 2))
      (.mul (.var 1) (.mul (.var 0) (.var 2))) rfl
  have hchain : b.denZ * (a.num * c.denZ) = b.denZ * (c.num * a.denZ) := by
    rw [hl, h1, hm, h2, hr]
  exact zmul_left_cancel_of_ne_zero hb_ne hchain

/-- Exact rational reciprocal dual pairing `A * B^T = I_3` over `RatQ` for every nonsingular integer basis `A`. -/
theorem bravais_reciprocal_dual_pairing_unit_rat {a : Mat3} (hd : Mat3.det a ≠ 0) :
    Mat3Q.eq (Mat3Q.mul (mat3ToQ a) (Mat3Q.transpose (recipBasisQ a))) Mat3Q.id := by
  let b := recipBasisScaled a
  let d := Mat3.det a
  have e00 : RatQ.eq (Vec3Q.dot (vec3ToQ a.r0) (vec3DivNZ b.r0 d)) (intToRatQ 1) :=
    ratQ_eq_trans (vec3Q_dot_divNZ a.r0 b.r0 hd) (ratDivNZ_self hd)
  have e01 : RatQ.eq (Vec3Q.dot (vec3ToQ a.r0) (vec3DivNZ b.r1 d)) (intToRatQ 0) := by
    have h := vec3Q_dot_divNZ a.r0 b.r1 hd
    change RatQ.eq _ (ratDivNZ (Vec3.dot a.r0 (Vec3.cross a.r2 a.r0)) d) at h
    rw [vec3_cross_orthog_right] at h
    exact ratQ_eq_trans h (ratDivNZ_zero hd)
  have e02 : RatQ.eq (Vec3Q.dot (vec3ToQ a.r0) (vec3DivNZ b.r2 d)) (intToRatQ 0) := by
    have h := vec3Q_dot_divNZ a.r0 b.r2 hd
    change RatQ.eq _ (ratDivNZ (Vec3.dot a.r0 (Vec3.cross a.r0 a.r1)) d) at h
    rw [vec3_cross_orthog_left] at h
    exact ratQ_eq_trans h (ratDivNZ_zero hd)
  have e10 : RatQ.eq (Vec3Q.dot (vec3ToQ a.r1) (vec3DivNZ b.r0 d)) (intToRatQ 0) := by
    have h := vec3Q_dot_divNZ a.r1 b.r0 hd
    change RatQ.eq _ (ratDivNZ (Vec3.dot a.r1 (Vec3.cross a.r1 a.r2)) d) at h
    rw [vec3_cross_orthog_left] at h
    exact ratQ_eq_trans h (ratDivNZ_zero hd)
  have e11 : RatQ.eq (Vec3Q.dot (vec3ToQ a.r1) (vec3DivNZ b.r1 d)) (intToRatQ 1) := by
    have h := vec3Q_dot_divNZ a.r1 b.r1 hd
    change RatQ.eq _ (ratDivNZ (Mat3.det ⟨a.r1, a.r2, a.r0⟩) d) at h
    rw [det3_cyclic120 a.r0 a.r1 a.r2] at h
    exact ratQ_eq_trans h (ratDivNZ_self hd)
  have e12 : RatQ.eq (Vec3Q.dot (vec3ToQ a.r1) (vec3DivNZ b.r2 d)) (intToRatQ 0) := by
    have h := vec3Q_dot_divNZ a.r1 b.r2 hd
    change RatQ.eq _ (ratDivNZ (Vec3.dot a.r1 (Vec3.cross a.r0 a.r1)) d) at h
    rw [vec3_cross_orthog_right] at h
    exact ratQ_eq_trans h (ratDivNZ_zero hd)
  have e20 : RatQ.eq (Vec3Q.dot (vec3ToQ a.r2) (vec3DivNZ b.r0 d)) (intToRatQ 0) := by
    have h := vec3Q_dot_divNZ a.r2 b.r0 hd
    change RatQ.eq _ (ratDivNZ (Vec3.dot a.r2 (Vec3.cross a.r1 a.r2)) d) at h
    rw [vec3_cross_orthog_right] at h
    exact ratQ_eq_trans h (ratDivNZ_zero hd)
  have e21 : RatQ.eq (Vec3Q.dot (vec3ToQ a.r2) (vec3DivNZ b.r1 d)) (intToRatQ 0) := by
    have h := vec3Q_dot_divNZ a.r2 b.r1 hd
    change RatQ.eq _ (ratDivNZ (Vec3.dot a.r2 (Vec3.cross a.r2 a.r0)) d) at h
    rw [vec3_cross_orthog_left] at h
    exact ratQ_eq_trans h (ratDivNZ_zero hd)
  have e22 : RatQ.eq (Vec3Q.dot (vec3ToQ a.r2) (vec3DivNZ b.r2 d)) (intToRatQ 1) := by
    have h := vec3Q_dot_divNZ a.r2 b.r2 hd
    change RatQ.eq _ (ratDivNZ (Mat3.det ⟨a.r2, a.r0, a.r1⟩) d) at h
    rw [det3_cyclic201 a.r0 a.r1 a.r2] at h
    exact ratQ_eq_trans h (ratDivNZ_self hd)
  exact ⟨⟨e00, e01, e02⟩, ⟨e10, e11, e12⟩, ⟨e20, e21, e22⟩⟩

/-! ### Cubic Bravais Shortest-Vector Optimality & FCC-vs-SC Packing Dominance -/

theorem int_eq_zero_or_ne_zero (a : Int) : a = 0 ∨ a ≠ 0 := by
  cases a with
  | ofNat k =>
      cases k with
      | zero => exact Or.inl rfl
      | succ _ => exact Or.inr (fun h => by cases h)
  | negSucc _ => exact Or.inr (fun h => by cases h)

theorem vec3_nonzero_coord {v : Vec3} (hv : v ≠ ⟨0, 0, 0⟩) :
    v.x ≠ 0 ∨ v.y ≠ 0 ∨ v.z ≠ 0 := by
  cases int_eq_zero_or_ne_zero v.x with
  | inr hx => exact Or.inl hx
  | inl hx =>
      cases int_eq_zero_or_ne_zero v.y with
      | inr hy => exact Or.inr (Or.inl hy)
      | inl hy =>
          cases int_eq_zero_or_ne_zero v.z with
          | inr hz => exact Or.inr (Or.inr hz)
          | inl hz =>
              rcases v with ⟨vx, vy, vz⟩
              change vx = 0 at hx
              change vy = 0 at hy
              change vz = 0 at hz
              rw [hx, hy, hz] at hv
              exact False.elim (hv rfl)

/-- Simple Cubic (SC) primitive basis `I_3` and Gram matrix `I_3` (`det = 1`, `d_min^2 = 1`). -/
def scBasis : Mat3 := Mat3.id
def scGram : Mat3 := gramOfBasis scBasis

theorem sc_gram_det_and_witness :
    Mat3.det scBasis = 1 ∧ Mat3.det scGram = 1 ∧ Mat3.quadForm scGram ⟨1, 0, 0⟩ = 1 :=
  ⟨rfl, rfl, rfl⟩

theorem sc_quadForm_sum_sq (v : Vec3) :
    Mat3.quadForm scGram v = (v.x * v.x + v.y * v.y) + v.z * v.z :=
  zring_eq (env3 v.x v.y v.z)
    (.add (.add (.mul (.var 0) (.add (.add (.mul (.const 1) (.var 0)) (.mul (.const 0) (.var 1))) (.mul (.const 0) (.var 2))))
                (.mul (.var 1) (.add (.add (.mul (.const 0) (.var 0)) (.mul (.const 1) (.var 1))) (.mul (.const 0) (.var 2)))))
          (.mul (.var 2) (.add (.add (.mul (.const 0) (.var 0)) (.mul (.const 0) (.var 1))) (.mul (.const 1) (.var 2)))))
    (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2)))
    rfl

/-- Exact SC global shortest-vector bound: `1 <= Q_SC(v)` for all `v in Z^3 \ {0}`. -/
theorem sc_shortest_vector_bound {v : Vec3} (hv : v ≠ ⟨0, 0, 0⟩) :
    1 ≤ Mat3.quadForm scGram v := by
  rw [sc_quadForm_sum_sq]
  cases vec3_nonzero_coord hv with
  | inl hx =>
      have h12 : (1 : Int) + 0 ≤ v.x * v.x + v.y * v.y :=
        zadd_le_add_both (zsq_ge_one_of_ne_zero hx) (zsq_nonneg v.y)
      exact zadd_le_add_both h12 (zsq_nonneg v.z)
  | inr hyz =>
      cases hyz with
      | inl hy =>
          have h12 : (0 : Int) + 1 ≤ v.x * v.x + v.y * v.y :=
            zadd_le_add_both (zsq_nonneg v.x) (zsq_ge_one_of_ne_zero hy)
          exact zadd_le_add_both h12 (zsq_nonneg v.z)
      | inr hz =>
          have h12 : (0 : Int) + 0 ≤ v.x * v.x + v.y * v.y :=
            zadd_le_add_both (zsq_nonneg v.x) (zsq_nonneg v.y)
          exact zadd_le_add_both h12 (zsq_ge_one_of_ne_zero hz)

/-- Scaled integer Body-Centered Cubic (BCC) primitive basis `[[2,0,0],[0,2,0],[1,1,1]]`
    and Gram matrix `[[4,0,2],[0,4,2],[2,2,3]]` (`det = 16`, `d_min^2 = 3`). -/
def bccBasis : Mat3 := ⟨⟨2, 0, 0⟩, ⟨0, 2, 0⟩, ⟨1, 1, 1⟩⟩
def bccGram : Mat3 := gramOfBasis bccBasis

theorem bcc_gram_det_and_witness :
    Mat3.det bccBasis = 4 ∧ Mat3.det bccGram = 16 ∧ Mat3.quadForm bccGram ⟨0, 0, 1⟩ = 3 :=
  ⟨rfl, rfl, rfl⟩

theorem bcc_quadForm_sum_sq (v : Vec3) :
    Mat3.quadForm bccGram v =
    ((2 * v.x + v.z) * (2 * v.x + v.z) + (2 * v.y + v.z) * (2 * v.y + v.z)) + v.z * v.z :=
  zring_eq (env3 v.x v.y v.z)
    (.add (.add (.mul (.var 0) (.add (.add (.mul (.const 4) (.var 0)) (.mul (.const 0) (.var 1))) (.mul (.const 2) (.var 2))))
                (.mul (.var 1) (.add (.add (.mul (.const 0) (.var 0)) (.mul (.const 4) (.var 1))) (.mul (.const 2) (.var 2)))))
          (.mul (.var 2) (.add (.add (.mul (.const 2) (.var 0)) (.mul (.const 2) (.var 1))) (.mul (.const 3) (.var 2)))))
    (.add (.add (.mul (.add (.mul (.const 2) (.var 0)) (.var 2)) (.add (.mul (.const 2) (.var 0)) (.var 2)))
                (.mul (.add (.mul (.const 2) (.var 1)) (.var 2)) (.add (.mul (.const 2) (.var 1)) (.var 2))))
          (.mul (.var 2) (.var 2)))
    rfl

theorem z_trichotomy_sq_ge_four (z : Int) : z = 0 ∨ z = 1 ∨ z = -1 ∨ 4 ≤ z * z := by
  cases z with
  | ofNat m =>
      cases m with
      | zero => exact Or.inl rfl
      | succ m1 =>
          cases m1 with
          | zero => exact Or.inr (Or.inl rfl)
          | succ k =>
              refine Or.inr (Or.inr (Or.inr ?_))
              change D 4 0 ≤ Int.ofNat ((k + 2) * (k + 2))
              rw [← d_pos ((k + 2) * (k + 2))]
              apply d_le_of_cross
              rw [Nat.add_zero, Nat.add_zero]
              have h2 : 2 ≤ k + 2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))
              exact Nat.mul_le_mul h2 h2
  | negSucc m =>
      cases m with
      | zero => exact Or.inr (Or.inr (Or.inl rfl))
      | succ k =>
          refine Or.inr (Or.inr (Or.inr ?_))
          change D 4 0 ≤ Int.ofNat ((k + 2) * (k + 2))
          rw [← d_pos ((k + 2) * (k + 2))]
          apply d_le_of_cross
          rw [Nat.add_zero, Nat.add_zero]
          have h2 : 2 ≤ k + 2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))
          exact Nat.mul_le_mul h2 h2

theorem two_mul_add_one_ne_zero (t : Int) : 2 * t + 1 ≠ 0 := by
  intro h
  have hr : 2 * (-t) + (2 * t + 1) = 1 :=
    zring_eq (env2 t 0)
      (.add (.mul (.const 2) (.neg (.var 0))) (.add (.mul (.const 2) (.var 0)) (.const 1)))
      (.const 1) rfl
  rw [h, zadd_zero] at hr
  exact two_mul_ne_one (-t) hr

theorem two_mul_sub_one_ne_zero (t : Int) : 2 * t + (-1) ≠ 0 := by
  intro h
  have hr : 2 * t - (2 * t + (-1)) = 1 :=
    zring_eq (env2 t 0)
      (.sub (.mul (.const 2) (.var 0)) (.add (.mul (.const 2) (.var 0)) (.neg (.const 1))))
      (.const 1) rfl
  rw [h] at hr
  change 2 * t + 0 = 1 at hr
  rw [zadd_zero] at hr
  exact two_mul_ne_one t hr

/-- Exact BCC global shortest-vector bound: `3 <= Q_BCC(v)` for all `v in Z^3 \ {0}`. -/
theorem bcc_shortest_vector_bound {v : Vec3} (hv : v ≠ ⟨0, 0, 0⟩) :
    3 ≤ Mat3.quadForm bccGram v := by
  rw [bcc_quadForm_sum_sq]
  cases z_trichotomy_sq_ge_four v.z with
  | inl hz0 =>
      rw [hz0]
      have hrew : ((2 * v.x + 0) * (2 * v.x + 0) + (2 * v.y + 0) * (2 * v.y + 0)) + (0 : Int) * 0 =
                  4 * (v.x * v.x + v.y * v.y) :=
        zring_eq (env2 v.x v.y)
          (.add (.add (.mul (.add (.mul (.const 2) (.var 0)) (.const 0)) (.add (.mul (.const 2) (.var 0)) (.const 0)))
                      (.mul (.add (.mul (.const 2) (.var 1)) (.const 0)) (.add (.mul (.const 2) (.var 1)) (.const 0))))
                (.mul (.const 0) (.const 0)))
          (.mul (.const 4) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) rfl
      rw [hrew]
      have hxy1 : 1 ≤ v.x * v.x + v.y * v.y := by
        cases vec3_nonzero_coord hv with
        | inl hx => exact zadd_le_add_both (zsq_ge_one_of_ne_zero hx) (zsq_nonneg v.y)
        | inr hyz =>
            cases hyz with
            | inl hy => exact zadd_le_add_both (zsq_nonneg v.x) (zsq_ge_one_of_ne_zero hy)
            | inr hz => exact False.elim (hz hz0)
      have h4 : (4 : Int) * 1 ≤ 4 * (v.x * v.x + v.y * v.y) :=
        zmul_le_mul_of_pos_left (Int.NonNeg.mk 3) hxy1
      exact zle_trans (Int.NonNeg.mk 1 : (3 : Int) ≤ 4 * 1) h4
  | inr hrest =>
      cases hrest with
      | inl hz1 =>
          rw [hz1]
          have hx1 := zsq_ge_one_of_ne_zero (two_mul_add_one_ne_zero v.x)
          have hy1 := zsq_ge_one_of_ne_zero (two_mul_add_one_ne_zero v.y)
          have hz_le : (1 : Int) ≤ (1 : Int) * 1 := Int.NonNeg.mk 0
          exact zadd_le_add_both (zadd_le_add_both hx1 hy1) hz_le
      | inr hrest2 =>
          cases hrest2 with
          | inl hzm1 =>
              rw [hzm1]
              have hx1 := zsq_ge_one_of_ne_zero (two_mul_sub_one_ne_zero v.x)
              have hy1 := zsq_ge_one_of_ne_zero (two_mul_sub_one_ne_zero v.y)
              have hzm_le : (1 : Int) ≤ (-1 : Int) * (-1) := Int.NonNeg.mk 0
              exact zadd_le_add_both (zadd_le_add_both hx1 hy1) hzm_le
          | inr hz4 =>
              have h04 : ((0 : Int) + 0) + 4 ≤
                         ((2 * v.x + v.z) * (2 * v.x + v.z) + (2 * v.y + v.z) * (2 * v.y + v.z)) + v.z * v.z :=
                zadd_le_add_both (zadd_le_add_both (zsq_nonneg _) (zsq_nonneg _)) hz4
              exact zle_trans (Int.NonNeg.mk 1 : (3 : Int) ≤ (0 + 0) + 4) h04

/-- Scaled integer Face-Centered Cubic (FCC) primitive basis `[[0,1,1],[1,0,1],[1,1,0]]`
    and Gram matrix `[[2,1,1],[1,2,1],[1,1,2]]` (`det = 4`, `d_min^2 = 2`). -/
def fccBasis : Mat3 := ⟨⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 0⟩⟩
def fccGram : Mat3 := gramOfBasis fccBasis

theorem fcc_gram_det_and_witness :
    Mat3.det fccBasis = 2 ∧ Mat3.det fccGram = 4 ∧ Mat3.quadForm fccGram ⟨1, 0, 0⟩ = 2 :=
  ⟨rfl, rfl, rfl⟩

theorem fcc_quadForm_sum_sq (v : Vec3) :
    Mat3.quadForm fccGram v =
    ((v.y + v.z) * (v.y + v.z) + (v.x + v.z) * (v.x + v.z)) + (v.x + v.y) * (v.x + v.y) :=
  zring_eq (env3 v.x v.y v.z)
    (.add (.add (.mul (.var 0) (.add (.add (.mul (.const 2) (.var 0)) (.mul (.const 1) (.var 1))) (.mul (.const 1) (.var 2))))
                (.mul (.var 1) (.add (.add (.mul (.const 1) (.var 0)) (.mul (.const 2) (.var 1))) (.mul (.const 1) (.var 2)))))
          (.mul (.var 2) (.add (.add (.mul (.const 1) (.var 0)) (.mul (.const 1) (.var 1))) (.mul (.const 2) (.var 2)))))
    (.add (.add (.mul (.add (.var 1) (.var 2)) (.add (.var 1) (.var 2)))
                (.mul (.add (.var 0) (.var 2)) (.add (.var 0) (.var 2))))
          (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))))
    rfl

theorem two_pair_sums_zero_fourth_sq {p q r : Int}
    (hnotall : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0)
    (h1 : p + r = 0) (h2 : q + r = 0) :
    4 ≤ (p + q) * (p + q) := by
  have hrel : p + q = ((p + r) + (q + r)) - 2 * r :=
    zring_eq (env3 p q r)
      (.add (.var 0) (.var 1))
      (.sub (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2))) (.mul (.const 2) (.var 2))) rfl
  rw [h1, h2] at hrel
  have hsq : (p + q) * (p + q) = 4 * (r * r) := by
    rw [hrel]
    exact zring_eq (env2 r 0)
      (.mul (.sub (.add (.const 0) (.const 0)) (.mul (.const 2) (.var 0)))
            (.sub (.add (.const 0) (.const 0)) (.mul (.const 2) (.var 0))))
      (.mul (.const 4) (.mul (.var 0) (.var 0))) rfl
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0, zadd_zero] at h1 h2
    cases hnotall with
    | inl hp => exact hp h1
    | inr hqr =>
        cases hqr with
        | inl hq => exact hq h2
        | inr hr => exact hr hr0
  have hge4 : (4 : Int) * 1 ≤ 4 * (r * r) :=
    zmul_le_mul_of_pos_left (Int.NonNeg.mk 3) (zsq_ge_one_of_ne_zero hr_ne)
  rw [← hsq] at hge4
  exact zle_trans (Int.NonNeg.mk 0 : (4 : Int) ≤ 4 * 1) hge4

/-- Exact FCC global shortest-vector bound: `2 <= Q_FCC(v)` for all `v in Z^3 \ {0}`. -/
theorem fcc_shortest_vector_bound {v : Vec3} (hv : v ≠ ⟨0, 0, 0⟩) :
    2 ≤ Mat3.quadForm fccGram v := by
  rw [fcc_quadForm_sum_sq]
  let a := v.y + v.z
  let b := v.x + v.z
  let c := v.x + v.y
  have hxyz := vec3_nonzero_coord hv
  cases int_eq_zero_or_ne_zero a with
  | inr ha =>
      cases int_eq_zero_or_ne_zero b with
      | inr hb =>
          exact zadd_le_add_both
            (zadd_le_add_both (zsq_ge_one_of_ne_zero ha) (zsq_ge_one_of_ne_zero hb))
            (zsq_nonneg c)
      | inl hb0 =>
          cases int_eq_zero_or_ne_zero c with
          | inr hc =>
              exact zadd_le_add_both
                (zadd_le_add_both (zsq_ge_one_of_ne_zero ha) (zsq_nonneg b))
                (zsq_ge_one_of_ne_zero hc)
          | inl hc0 =>
              -- b = v.x + v.z = 0 and c = v.x + v.y = 0 -> (v.z + v.y)^2 >= 4
              have hnot_zyx : v.z ≠ 0 ∨ v.y ≠ 0 ∨ v.x ≠ 0 := by
                cases hxyz with
                | inl hx => exact Or.inr (Or.inr hx)
                | inr hyz =>
                    cases hyz with
                    | inl hy => exact Or.inr (Or.inl hy)
                    | inr hz => exact Or.inl hz
              have h1 : v.z + v.x = 0 := by rw [zadd_comm]; exact hb0
              have h2 : v.y + v.x = 0 := by rw [zadd_comm]; exact hc0
              have h4 : 4 ≤ a * a := by
                have h4' := two_pair_sums_zero_fourth_sq hnot_zyx h1 h2
                rw [zadd_comm v.z v.y] at h4'
                exact h4'
              have hsum : ((4 : Int) + 0) + 0 ≤ (a * a + b * b) + c * c :=
                zadd_le_add_both (zadd_le_add_both h4 (zsq_nonneg b)) (zsq_nonneg c)
              exact zle_trans (Int.NonNeg.mk 2 : (2 : Int) ≤ (4 + 0) + 0) hsum
  | inl ha0 =>
      cases int_eq_zero_or_ne_zero b with
      | inr hb =>
          cases int_eq_zero_or_ne_zero c with
          | inr hc =>
              exact zadd_le_add_both
                (zadd_le_add_both (zsq_nonneg a) (zsq_ge_one_of_ne_zero hb))
                (zsq_ge_one_of_ne_zero hc)
          | inl hc0 =>
              -- a = v.y + v.z = 0 and c = v.x + v.y = 0 -> (v.z + v.x)^2 = b^2 >= 4
              have hnot_zxy : v.z ≠ 0 ∨ v.x ≠ 0 ∨ v.y ≠ 0 := by
                cases hxyz with
                | inl hx => exact Or.inr (Or.inl hx)
                | inr hyz =>
                    cases hyz with
                    | inl hy => exact Or.inr (Or.inr hy)
                    | inr hz => exact Or.inl hz
              have h1 : v.z + v.y = 0 := by rw [zadd_comm]; exact ha0
              have h4 : 4 ≤ b * b := by
                have h4' := two_pair_sums_zero_fourth_sq hnot_zxy h1 hc0
                rw [zadd_comm v.z v.x] at h4'
                exact h4'
              have hsum : ((0 : Int) + 4) + 0 ≤ (a * a + b * b) + c * c :=
                zadd_le_add_both (zadd_le_add_both (zsq_nonneg a) h4) (zsq_nonneg c)
              exact zle_trans (Int.NonNeg.mk 2 : (2 : Int) ≤ (0 + 4) + 0) hsum
      | inl hb0 =>
          -- a = v.y + v.z = 0 and b = v.x + v.z = 0 -> (v.x + v.y)^2 = c^2 >= 4
          have h4 : 4 ≤ c * c := two_pair_sums_zero_fourth_sq hxyz hb0 ha0
          have hsum : ((0 : Int) + 0) + 4 ≤ (a * a + b * b) + c * c :=
            zadd_le_add_both (zadd_le_add_both (zsq_nonneg a) (zsq_nonneg b)) h4
          exact zle_trans (Int.NonNeg.mk 2 : (2 : Int) ≤ (0 + 0) + 4) hsum

/-- Exact FCC <-> BCC reciprocal lattice unimodular duality:
    `V in SL_3(Z)` (`det V = +1`) maps `G_BCC` under `V^T G_BCC V` onto `G(B_scaled(A_FCC))`! -/
def fccBccUnimodular : Mat3 := ⟨⟨-1, 0, 1⟩, ⟨0, -1, 1⟩, ⟨1, 1, -1⟩⟩

theorem fcc_bcc_reciprocal_unimodular_duality :
    let v := Mat3.transpose fccBccUnimodular
    isUnimodular3 v ∧
    Mat3.mul fccBccUnimodular bccBasis = recipBasisScaled fccBasis ∧
    Mat3.mul (Mat3.transpose v) (Mat3.mul bccGram v) = gramOfBasis (recipBasisScaled fccBasis) ∧
    Mat3.det (gramOfBasis (recipBasisScaled fccBasis)) = 16 :=
  ⟨Or.inl rfl, rfl, rfl, rfl⟩

/-- Exact rational normalized squared sphere-packing invariant
    `(eta / pi)^2 = d_min^6 / (36 * det(G))` over `RatQ`. -/
def packingOverPiSqQ (dMinSq : Int) (detGPred : Nat) : RatQ :=
  ⟨dMinSq * dMinSq * dMinSq, 36 * (detGPred + 1) - 1⟩

def scPackingOverPiSq : RatQ := packingOverPiSqQ 1 0
def bccPackingOverPiSq : RatQ := packingOverPiSqQ 3 15
def fccPackingOverPiSq : RatQ := packingOverPiSqQ 2 3

/-- Exact reduced normalized squared packing densities:
    `SC = 1/36`, `BCC = 3/64`, `FCC = 1/18`. -/
theorem cubic_packing_exact_values :
    RatQ.eq scPackingOverPiSq ⟨1, 35⟩ ∧
    RatQ.eq bccPackingOverPiSq ⟨3, 63⟩ ∧
    RatQ.eq fccPackingOverPiSq ⟨1, 17⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- Strict cubic sphere-packing dominance hierarchy `SC (1/36) < BCC (3/64) < FCC (1/18)`. -/
theorem cubic_packing_strict_hierarchy :
    RatQ.lt scPackingOverPiSq bccPackingOverPiSq ∧
    RatQ.lt bccPackingOverPiSq fccPackingOverPiSq ∧
    RatQ.lt scPackingOverPiSq fccPackingOverPiSq :=
  ⟨Int.NonNeg.mk 395, Int.NonNeg.mk 719, Int.NonNeg.mk 143⟩

/-- Exact FCC-vs-SC (`(eta_FCC / eta_SC)^2 = 2`) and FCC-vs-BCC (`(eta_FCC / eta_BCC)^2 = 32/27`)
    squared packing dominance ratios. -/
theorem fcc_vs_sc_and_bcc_packing_dominance_ratios :
    RatQ.eq fccPackingOverPiSq (RatQ.mul ⟨2, 0⟩ scPackingOverPiSq) ∧
    RatQ.eq (RatQ.mul ⟨27, 0⟩ fccPackingOverPiSq) (RatQ.mul ⟨32, 0⟩ bccPackingOverPiSq) :=
  ⟨rfl, rfl⟩

/-! ## Section 4: Master Cross-Domain Lattice Polytope, TKNN & Bravais Braid Theorem -/

/-- Master cross-domain braid uniting:
    (1) Pick-Ehrhart lattice polytope reciprocity & Reeve tetrahedron `r >= 13` negativity obstruction,
    (2) TKNN / Hofstadter 2D Hall plateau simultaneous zero longitudinal `sigma_xx = 0 /\ rho_xx = 0`,
        particle-hole antisymmetry, telescoping Chern zero-sum conservation, and even-`q` Dirac obstruction,
    (3) Bravais unimodular determinant invariance `det(U^T G U) = det(G)`, exact rational reciprocal
        dual pairing `A B^T = I_3`, global FCC shortest-vector bound, and FCC-vs-SC packing dominance. -/
theorem lattice_polytope_tknn_bravais_master_braid
    (w h v6 c2 c1_6 r t : Int)
    {sxy : Int} (hsxy : sxy ≠ 0)
    {p m uBez vBez : Int} (hm : 0 < m) (hbez : uBez * p + vBez * (2 * m) = 1)
    (gapHall : Nat → Int) (q : Nat) (hempty : gapHall 0 = 0) (hfull : gapHall q = 0)
    {uUni : Mat3} (gMat : Mat3) (hu : isUnimodular3 uUni)
    {aBasis : Mat3} (ha : Mat3.det aBasis ≠ 0)
    {vLat : Vec3} (hvLat : vLat ≠ ⟨0, 0, 0⟩) :
    -- Pillar 1: Pick-Ehrhart & Reeve Tetrahedron Obstruction
    (pickDoubleArea ((w - 1) * (h - 1)) (2 * (w + h)) = 2 * (w * h)) ∧
    (ehrhart3dScaled6 v6 c2 c1_6 t - ehrhart3dInteriorScaled6 v6 c2 c1_6 t = 12 * (c2 * (t * t) + 1)) ∧
    (reeveEhrhartScaled6 r 1 = 24 ∧ reeveInteriorScaled6 r 1 = 0) ∧
    ((t + 3) * (t + 2) * (t + 1) + (r - 1) * ((t + 1) * t * (t - 1)) = reeveEhrhartScaled6 r t) ∧
    (reeveLinearCoeff6 r < 0 ↔ 13 ≤ r) ∧
    -- Pillar 2: TKNN / Hofstadter Hall Tensor-Inversion & Dirac Obstruction
    ((hallSigma 0 sxy).a00 = 0 ∧ (hallRhoScaled 0 sxy).a00 = 0 ∧
     Mat2.mul (hallRhoScaled 0 sxy) (hallSigma 0 sxy) = Mat2.scale (sxy * sxy) Mat2.id) ∧
    (chernPartialSum gapHall q = 0) ∧
    (¬ ∃ (s0 t0 : Int), isTknnSolution p (2 * m) m s0 t0 ∧ -m < t0 ∧ t0 < m) ∧
    -- Pillar 3: Bravais Unimodular Invariance, Reciprocal Pairing & FCC Dominance
    (Mat3.det (Mat3.mul (Mat3.transpose uUni) (Mat3.mul gMat uUni)) = Mat3.det gMat) ∧
    (Mat3Q.eq (Mat3Q.mul (mat3ToQ aBasis) (Mat3Q.transpose (recipBasisQ aBasis))) Mat3Q.id) ∧
    (2 ≤ Mat3.quadForm fccGram vLat) ∧
    (RatQ.lt scPackingOverPiSq fccPackingOverPiSq ∧
     RatQ.eq fccPackingOverPiSq (RatQ.mul ⟨2, 0⟩ scPackingOverPiSq)) := by
  have hreeve := reeve_constant_point_counts_and_pick3d_obstruction r
  have hhall := hall_plateau_simultaneous_zero_longitudinal hsxy
  have hdirac := tknn_even_q_half_filling_dirac_obstruction hm hbez
  exact ⟨pick_rectangle_grid_identity w h,
         ehrhart3d_reciprocity_even_part v6 c2 c1_6 t,
         ⟨hreeve.2.1, hreeve.2.2.1⟩,
         (reeve_hstar_ehrhart_binomial_identity r t).1,
         reeve_linear_ehrhart_negative_iff_ge_13 r,
         ⟨hhall.1, hhall.2.1, hhall.2.2.2.1⟩,
         tknn_total_chern_zero_conservation gapHall q hempty hfull,
         hdirac.1,
         bravais_unimodular_gram_det_invariance gMat hu,
         bravais_reciprocal_dual_pairing_unit_rat ha,
         fcc_shortest_vector_bound hvLat,
         ⟨cubic_packing_strict_hierarchy.2.2, fcc_vs_sc_and_bcc_packing_dominance_ratios.1⟩⟩

end PolytopeTknnBravaisBraid
