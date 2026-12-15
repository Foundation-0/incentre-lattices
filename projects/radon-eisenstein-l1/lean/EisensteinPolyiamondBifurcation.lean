/-
  Universal exact hull-area bifurcation on the Eisenstein / triangular lattice
  Z[omega] in skew integer coords (a,b).

  The proposed "+2m-1" gap is FALSE for the constructed
  families.  The true sharp gap is the constant +1 for all m>=1.  We prove the
  true identity and formally refute 2m-1 (witness m=2).

  Method: hull vertices are affine in m; the shoelace double-area is computed
  symbolically as an integer quadratic coefficient triple (A,B,C) (genuine
  integer computation, closed by `decide`).  Evaluating gives the closed forms
    Y-star(m)  = 3m^2 + 6m + 1 = (n^2+10n+1)/12,   n = 6m+1
    HalfHex(m) = 3m^2 + 6m     = (n^2+10n-11)/12
  Their quadratic and linear terms cancel.
-/
import AxiomFreeInt

/-- affine integer coordinate (slope, const): value at m is slope*m + const. -/
abbrev Aff := Int × Int

structure Quad where
  A : Int
  B : Int
  C : Int
  deriving DecidableEq

def aMul (x y : Aff) : Quad := ⟨x.1 * y.1, x.1 * y.2 + x.2 * y.1, x.2 * y.2⟩
def qAdd (x y : Quad) : Quad := ⟨x.A + y.A, x.B + y.B, x.C + y.C⟩
def qSub (x y : Quad) : Quad := ⟨x.A - y.A, x.B - y.B, x.C - y.C⟩

/-- shoelace cross term x_p * y_q - x_q * y_p at the coefficient level. -/
def crossTerm (p q : Aff × Aff) : Quad := qSub (aMul p.1 q.2) (aMul q.1 p.2)

/-- Y-star(m) hull vertices, affine in m (rho-invariant hexagon). -/
def ys0 : Aff × Aff := ((1, 1), (0, 0))
def ys1 : Aff × Aff := ((1, 0), (0, 1))
def ys2 : Aff × Aff := ((-1, 0), (1, 1))
def ys3 : Aff × Aff := ((-1, 0), (1, 0))
def ys4 : Aff × Aff := ((0, 0), (-1, 0))
def ys5 : Aff × Aff := ((0, 1), (-1, 0))

def yCoeff : Quad :=
  qAdd (crossTerm ys0 ys1)
    (qAdd (crossTerm ys1 ys2)
      (qAdd (crossTerm ys2 ys3)
        (qAdd (crossTerm ys3 ys4)
          (qAdd (crossTerm ys4 ys5) (crossTerm ys5 ys0)))))

/-- HalfHex(m) hull vertices, affine in m. -/
def hs0 : Aff × Aff := ((0, -1), (0, 1))
def hs1 : Aff × Aff := ((0, 0), (0, 0))
def hs2 : Aff × Aff := ((1, 1), (0, 0))
def hs3 : Aff × Aff := ((1, 1), (1, 0))
def hs4 : Aff × Aff := ((0, 1), (2, 0))
def hs5 : Aff × Aff := ((0, 0), (2, 0))

def hCoeff : Quad :=
  qAdd (crossTerm hs0 hs1)
    (qAdd (crossTerm hs1 hs2)
      (qAdd (crossTerm hs2 hs3)
        (qAdd (crossTerm hs3 hs4)
          (qAdd (crossTerm hs4 hs5) (crossTerm hs5 hs0)))))

/-- Symbolic shoelace coefficients (exact integer computation). -/
theorem yCoeff_eq : yCoeff = ⟨3, 6, 1⟩ := by decide
theorem hCoeff_eq : hCoeff = ⟨3, 6, 0⟩ := by decide
theorem gapCoeff_eq : qSub yCoeff hCoeff = ⟨0, 0, 1⟩ := by decide

def evalQ (q : Quad) (m : Int) : Int := q.A * (m * m) + q.B * m + q.C
def areaY (m : Int) : Int := evalQ yCoeff m
def areaH (m : Int) : Int := evalQ hCoeff m

theorem areaY_eq (m : Int) : areaY m = 3 * (m * m) + 6 * m + 1 := by
  rfl
theorem areaH_eq (m : Int) : areaH m = 3 * (m * m) + 6 * m := by
  exact Int.add_zero _

/-- Universal sharp bifurcation: Y-star beats HalfHex by exactly +1. -/
theorem bifurcation_gap (m : Int) (_hm : m ≥ 1) : areaY m - areaH m = 1 := by
  rw [areaY_eq, areaH_eq, Int.sub_eq_add_neg, AFInt.add_comm _ 1,
    AFInt.add_assoc, AFInt.add_neg_self, Int.add_zero]

theorem gap_pos (m : Int) (hm : m ≥ 1) : areaY m - areaH m ≥ 1 := by
  rw [bifurcation_gap m hm]; decide

/-- Formal refutation of the false claim gap = 2m-1 (witness m=2). -/
theorem refute_2m_minus_1 :
    ¬ (∀ m : Int, m ≥ 1 → areaY m - areaH m = 2 * m - 1) := by
  intro h
  have h2 := h 2 (by decide)
  rw [bifurcation_gap 2 (by decide)] at h2
  exact (by decide : (1 : Int) ≠ 2 * 2 - 1) h2

/-- 120-degree rotation about the central up-triangle centroid (Eisenstein
    unit omega action in skew coords): rho(a,b) = (1-a-b, a), rho^3 = id. -/
def rho (p : Int × Int) : Int × Int := (1 - p.1 - p.2, p.1)

theorem rho_cubed (a b : Int) : rho (rho (rho (a, b))) = (a, b) := by
  have step (x y : Int) : 1 - (1 - x - y) - x = y := by
    rw [@Int.sub_eq_add_neg 1 x, @Int.sub_eq_add_neg (1 + -x) y, AFInt.add_assoc,
      ← AFInt.neg_add, ← Int.sub_eq_add_neg, AFInt.sub_sub_cancel,
      AFInt.add_comm, AFInt.add_sub_cancel]
  change (1 - (1 - (1 - a - b) - a) - (1 - a - b), 1 - (1 - a - b) - a) = (a, b)
  rw [step (1 - a - b) a, step a b]
