/-!
# The unsigned incidence kernel on a complete graph

This is the κ-block in §2(a) of `results/rigidity-nd/PROOF.md`: vertex values
`x i` give edge values `x i + x j` for distinct vertices. The triangle argument
only needs an additive commutative group in which `a + a = 0` implies `a = 0`.
We also instantiate it over the rationals and exhibit the exception at `n = 2`.
This does not formalize the other blocks, a rigidity-matrix rank, or elasticity.

Check: `lean formal/KappaKernel.lean` (core Lean, no Mathlib).
-/

namespace Incentre.Kappa

open Lean.Grind

/-- Vanishing of every edge sum forces every vertex value to vanish, for `n ≥ 3`.
Edges are indexed by distinct ordered vertices; addition is commutative, so
these are the same equations as those for unordered edges in the written proof. -/
theorem kernel_zero {A : Type u} [AddCommGroup A]
    (noTwoTorsion : ∀ a : A, a + a = 0 → a = 0)
    {n : Nat} (hn : 3 ≤ n) (x : Fin n → A)
    (edge : ∀ i j, i ≠ j → x i + x j = 0) : ∀ i, x i = 0 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := fun h => (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val h)
  have hcb : c ≠ b := fun h => (by decide : (2 : Nat) ≠ 1) (congrArg Fin.val h)
  have hac : a ≠ c := fun h => (by decide : (0 : Nat) ≠ 2) (congrArg Fin.val h)
  -- Edges a-b and c-b agree, hence their first endpoints have the same value.
  have heq : x a = x c :=
    (AddCommGroup.add_left_inj (x b)).mp ((edge a b hab).trans (edge c b hcb).symm)
  -- Edge a-c now says that doubling x a gives zero.
  have ha : x a = 0 := noTwoTorsion _ (heq ▸ edge a c hac)
  intro i
  by_cases hi : i = a
  · exact hi ▸ ha
  · simpa only [ha, AddCommMonoid.add_zero] using edge i a hi

/-- Exact-rational specialization of the symbolic result. -/
theorem rat_kernel_zero {n : Nat} (hn : 3 ≤ n) (x : Fin n → Rat)
    (edge : ∀ i j, i ≠ j → x i + x j = 0) : ∀ i, x i = 0 :=
  kernel_zero (fun a h => by
    have heq := Rat.add_right_cancel a (h.trans (Rat.neg_add_cancel a).symm)
    have hnum := congrArg Rat.num heq
    rw [Rat.neg_num] at hnum
    exact Rat.num_eq_zero.mp (by omega)) hn x edge

/-- With just two vertices, values `(1, -1)` satisfy all edges but do not vanish. -/
theorem rat_kernel_nonzero_two :
    ∃ x : Fin 2 → Rat, (∀ i j, i ≠ j → x i + x j = 0) ∧ x 0 ≠ 0 := by
  refine ⟨fun i => if i = 0 then 1 else -1, ?_, by decide⟩
  intro i j hij
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (hij rfl)
  | ⟨0, _⟩, ⟨1, _⟩ => exact Rat.add_neg_cancel 1
  | ⟨1, _⟩, ⟨0, _⟩ => exact Rat.neg_add_cancel 1
  | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (hij rfl)

end Incentre.Kappa

#print axioms Incentre.Kappa.kernel_zero
#print axioms Incentre.Kappa.rat_kernel_zero
#print axioms Incentre.Kappa.rat_kernel_nonzero_two
