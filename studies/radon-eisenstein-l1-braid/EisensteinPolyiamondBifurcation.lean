/-
  Universal exact hull-area bifurcation on the Eisenstein / triangular lattice
  Z[omega] in skew integer coordinates (a,b).  No floats.

  The naive linear-gap formula "+2m-1" is false for the constructed families.
  The sharp gap is the constant +1 for all m >= 1.  We prove the true identity
  and formally refute 2m-1 at the witness m = 2.

  Method: hull vertices are affine in m; the shoelace double-area is computed
  symbolically as an integer quadratic coefficient triple (A,B,C), closed by
  `decide`.  Evaluating gives the closed forms
    Y-star(m)  = 3m^2 + 6m + 1 = (n^2+10n+1)/12,   n = 6m+1
    HalfHex(m) = 3m^2 + 6m     = (n^2+10n-11)/12
  and the gap 1 is then linear in the atom (m*m), closed by `omega`.
-/
import Init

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
  simp [areaY, evalQ, yCoeff_eq]
theorem areaH_eq (m : Int) : areaH m = 3 * (m * m) + 6 * m := by
  simp [areaH, evalQ, hCoeff_eq]

/-- Universal sharp bifurcation: Y-star beats HalfHex by exactly +1. -/
theorem bifurcation_gap (m : Int) (_hm : m ≥ 1) : areaY m - areaH m = 1 := by
  rw [areaY_eq, areaH_eq]; omega

theorem gap_pos (m : Int) (hm : m ≥ 1) : areaY m - areaH m ≥ 1 := by
  rw [bifurcation_gap m hm]; omega

/-- Formal refutation of the false earlier linear-gap claim gap = 2m-1 (witness m=2). -/
theorem refute_2m_minus_1 :
    ¬ (∀ m : Int, m ≥ 1 → areaY m - areaH m = 2 * m - 1) := by
  intro h
  have h2 := h 2 (by omega)
  rw [bifurcation_gap 2 (by omega)] at h2
  omega

/-- 120-degree rotation about the central up-triangle centroid (Eisenstein
    unit omega action in skew coords): rho(a,b) = (1-a-b, a), rho^3 = id. -/
def rho (p : Int × Int) : Int × Int := (1 - p.1 - p.2, p.1)

theorem rho_cubed (a b : Int) : rho (rho (rho (a, b))) = (a, b) := by
  ext <;> simp only [rho] <;> omega
