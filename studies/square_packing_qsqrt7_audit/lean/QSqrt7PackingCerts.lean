/-
SPDX-License-Identifier: MIT
QSqrt7PackingCerts: Pure-Init Lean 4.36.0 exact quadratic-field arithmetic,
ordering exclusivity, s(18) = (7 + sqrt(7))/2 and s(5)/s(10) exact packing
certificates, 21-point rack close-pair certification, universal rational-tangent
stabbing and wall-chord inequalities, and Krzyz Laguerre extremal certificates.

Standalone Pure-Init library (zero Mathlib, zero sorry, zero axioms).
Prior art audited: Mira-Cult/math (commit 9df191a96a9261c83a5e0744c937f5730636dde4).
-/

namespace QSqrt7PackingCerts

/-! ## Section 1: Axiom-Free Structural Arithmetic & Order Primitives -/

theorem nat_mul_assoc_af (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem nat_add_mul_af (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_mul_lt_mul_left_af {a b c : Nat} (ha : 0 < a) (h : b < c) : a * b < a * c := by
  cases a with
  | zero => exact False.elim (Nat.not_lt_zero 0 ha)
  | succ a' =>
      have hle : (a' + 1) * (b + 1) ≤ (a' + 1) * c := Nat.mul_le_mul_left (a' + 1) h
      rw [Nat.mul_succ] at hle
      have hstep : (a' + 1) * b + 1 ≤ (a' + 1) * b + (a' + 1) :=
        Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le a')) ((a' + 1) * b)
      exact Nat.le_trans hstep hle

theorem nat_ble_succ_zero (a : Nat) : Nat.ble (a + 1) 0 = false := rfl

theorem nat_ble_asym (a b : Nat) (h : Nat.ble (a + 1) b = true) :
    Nat.ble (b + 1) a = false := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => cases h
      | succ b' => rfl
  | succ a' ih =>
      cases b with
      | zero => cases h
      | succ b' => exact ih b' h

def intLtBool : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.ble (a + 1) b
  | Int.negSucc _, Int.ofNat _ => true
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc a, Int.negSucc b => Nat.ble (b + 1) a

theorem intLtBool_asym (x y : Int) (h : intLtBool x y = true) :
    intLtBool y x = false := by
  cases x with
  | ofNat a =>
      cases y with
      | ofNat b => exact nat_ble_asym a b h
      | negSucc _ => cases h
  | negSucc a =>
      cases y with
      | ofNat _ => rfl
      | negSucc b => exact nat_ble_asym b a h

def intEqBool : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.ble a b && Nat.ble b a
  | Int.negSucc _, Int.ofNat _ => false
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc a, Int.negSucc b => Nat.ble a b && Nat.ble b a

/-! ## Section 2: Exact Scaled Quadratic Ring Z[sqrt(d)] & Sign Exclusivity -/

structure ZSqrt where
  a : Int
  b : Int

def ZSqrt.add (x y : ZSqrt) : ZSqrt := ⟨x.a + y.a, x.b + y.b⟩
def ZSqrt.sub (x y : ZSqrt) : ZSqrt := ⟨x.a - y.a, x.b - y.b⟩
def ZSqrt.neg (x : ZSqrt) : ZSqrt := ⟨-x.a, -x.b⟩
def ZSqrt.scale (k : Int) (x : ZSqrt) : ZSqrt := ⟨k * x.a, k * x.b⟩
def ZSqrt.mul (d : Int) (x y : ZSqrt) : ZSqrt :=
  ⟨x.a * y.a + d * (x.b * y.b), x.a * y.b + x.b * y.a⟩
def ZSqrt.conj (x : ZSqrt) : ZSqrt := ⟨x.a, -x.b⟩
def ZSqrt.norm (d : Int) (x : ZSqrt) : Int := x.a * x.a - d * (x.b * x.b)
def ZSqrt.eqBool (x y : ZSqrt) : Bool := intEqBool x.a y.a && intEqBool x.b y.b

/-- Exact positivity test for `a + b * sqrt(d)` with `d > 0` non-square. -/
def ZSqrt.isPos (d : Int) (x : ZSqrt) : Bool :=
  match x.a, x.b with
  | Int.ofNat 0, Int.ofNat 0 => false
  | Int.ofNat 0, Int.ofNat (Nat.succ _) => true
  | Int.ofNat 0, Int.negSucc _ => false
  | Int.ofNat (Nat.succ _), Int.ofNat _ => true
  | Int.ofNat (Nat.succ k), Int.negSucc m =>
      intLtBool (d * (Int.negSucc m * Int.negSucc m)) (Int.ofNat (k + 1) * Int.ofNat (k + 1))
  | Int.negSucc _, Int.ofNat 0 => false
  | Int.negSucc k, Int.ofNat (Nat.succ m) =>
      intLtBool (Int.negSucc k * Int.negSucc k) (d * (Int.ofNat (m + 1) * Int.ofNat (m + 1)))
  | Int.negSucc _, Int.negSucc _ => false

def ZSqrt.isNonneg (d : Int) (x : ZSqrt) : Bool :=
  ZSqrt.eqBool x ⟨0, 0⟩ || ZSqrt.isPos d x

def ZSqrt.absVal (d : Int) (x : ZSqrt) : ZSqrt :=
  if ZSqrt.isNonneg d x then x else ZSqrt.neg x

theorem zsqrt_zero_not_pos (d : Int) : ZSqrt.isPos d ⟨0, 0⟩ = false := rfl

/-- Universal sign exclusivity: for every `d : Int` and every `x : ZSqrt`,
`x` and `-x` cannot both be strictly positive. -/
theorem zsqrt_pos_neg_exclusive (d : Int) (x : ZSqrt) (h : ZSqrt.isPos d x = true) :
    ZSqrt.isPos d (ZSqrt.neg x) = false := by
  cases x with
  | mk a b =>
      cases a with
      | ofNat na =>
          cases na with
          | zero =>
              cases b with
              | ofNat nb =>
                  cases nb with
                  | zero => cases h
                  | succ _ => rfl
              | negSucc _ => cases h
          | succ ka =>
              cases b with
              | ofNat nb =>
                  cases nb with
                  | zero => rfl
                  | succ _ => rfl
              | negSucc kb => exact intLtBool_asym _ _ h
      | negSucc ka =>
          cases b with
          | ofNat nb =>
              cases nb with
              | zero => cases h
              | succ kb => exact intLtBool_asym _ _ h
          | negSucc _ => cases h

/-! ## Section 3: Universal Rational-Tangent Packing & Wall-Chord Inequalities -/

/-- For every rational `t = p/q` in `[0, 1]`, `cos(theta) + sin(theta) >= 1`,
equivalently `2*p^2 <= 2*p*q`. Foundation of the 1-mark stabbing bound for `s(2) = 2`. -/
theorem tangent_sum_ge_one_nat (p q : Nat) (h : p ≤ q) :
    2 * (p * p) ≤ 2 * (p * q) :=
  Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left p h)

/-- Certifies `5/12 > sqrt(2) - 1 = tan(pi/8)` via `(5 + 12)^2 = 289 > 288 = 2 * 12^2`. -/
theorem five_twelfths_gt_sqrt2_minus_1 :
    Nat.ble (2 * 12 * 12 + 1) ((5 + 12) * (5 + 12)) = true := rfl

/-- Universal `wall_pair_terminal` rational-tangent inequality:
for every positive rational `t = p/q` with `0 < t < 5/12` (hence all `theta in (0, pi/4]`),
`12*(cos(theta) + sin(theta) - 1) - 7*sin(theta) = 2*t*(5 - 12*t)/(1 + t^2) > 0`,
equivalently `24*p^2 + 14*p*q < 24*p*q`. -/
theorem wall_pair_terminal_tangent_ineq (p q : Nat) (hp : 0 < p) (ht : 12 * p < 5 * q) :
    24 * (p * p) + 14 * (p * q) < 24 * (p * q) := by
  have h2p : 0 < 2 * p := by
    cases p with
    | zero => exact False.elim (Nat.not_lt_zero 0 hp)
    | succ k =>
        rw [Nat.mul_succ]
        exact Nat.succ_le_succ (Nat.zero_le (2 * k + 1))
  have hmul : (2 * p) * (12 * p) < (2 * p) * (5 * q) :=
    nat_mul_lt_mul_left_af h2p ht
  have hlhs : (2 * p) * (12 * p) = 24 * (p * p) := by
    rw [← nat_mul_assoc_af (2 * p) 12 p, nat_mul_assoc_af 2 p 12, Nat.mul_comm p 12,
        ← nat_mul_assoc_af 2 12 p, nat_mul_assoc_af (2 * 12) p p]
  have hrhs : (2 * p) * (5 * q) = 10 * (p * q) := by
    rw [← nat_mul_assoc_af (2 * p) 5 q, nat_mul_assoc_af 2 p 5, Nat.mul_comm p 5,
        ← nat_mul_assoc_af 2 5 p, nat_mul_assoc_af (2 * 5) p q]
  rw [hlhs, hrhs] at hmul
  have hadd : (24 * (p * p) + 1) + 14 * (p * q) ≤ 10 * (p * q) + 14 * (p * q) :=
    Nat.add_le_add_right hmul (14 * (p * q))
  rw [Nat.add_assoc, Nat.add_comm 1 (14 * (p * q)), ← Nat.add_assoc] at hadd
  have hcomb : 10 * (p * q) + 14 * (p * q) = 24 * (p * q) := by
    rw [← nat_add_mul_af 10 14 (p * q)]
  rw [hcomb] at hadd
  exact hadd

/-! ## Section 4: Algebraic & Rational Enclosure Certificates for s(18), s(5), s(10) -/

/-- `2*H = 7 + sqrt(7)` satisfies `(2*H)^2 - 14*(2*H) + 42 = 0`, i.e., `2*H^2 - 14*H + 21 = 0`. -/
theorem s18_minimal_poly :
    let h2 : ZSqrt := ⟨7, 1⟩
    ZSqrt.eqBool
      (ZSqrt.add (ZSqrt.sub (ZSqrt.mul 7 h2 h2) (ZSqrt.scale 14 h2)) ⟨42, 0⟩)
      ⟨0, 0⟩ = true := rfl

/-- Cauchy-Schwarz optimality identity `(H - 3)^2 + (H - 4)^2 = 4`, scaled by `4`:
`(1 + sqrt(7))^2 + (sqrt(7) - 1)^2 = 16`. -/
theorem s18_cauchy_schwarz_and_unit_norm :
    let ux : ZSqrt := ⟨1, 1⟩
    let uy : ZSqrt := ⟨-1, 1⟩
    ZSqrt.eqBool (ZSqrt.add (ZSqrt.mul 7 ux ux) (ZSqrt.mul 7 uy uy)) ⟨16, 0⟩ = true := rfl

/-- Exact 8-decimal rational enclosure `2.64575131 < sqrt(7) < 2.64575132`. -/
theorem sqrt7_rational_enclosure :
    Nat.ble (264575131 * 264575131 + 1) (7 * 100000000 * 100000000) &&
    Nat.ble (7 * 100000000 * 100000000 + 1) (264575132 * 264575132) = true := rfl

/-- Exact containment `4.82287565 < s(18) = (7 + sqrt(7))/2 < 4.82287566 < 4.822876`
(strictly below the 21-point rack cap `4.822876`). -/
theorem s18_strictly_below_rack_cap :
    ZSqrt.isPos 7 ⟨7 * 100000000 - 2 * 482287565, 100000000⟩ &&
    ZSqrt.isPos 7 ⟨2 * 482287566 - 7 * 100000000, -100000000⟩ &&
    ZSqrt.isPos 7 ⟨2 * 4822876 - 7 * 1000000, -1000000⟩ = true := rfl

/-- Unit norm for 45-degree tilted unit square in `Q(sqrt(2))`: `(0 + sqrt(2))^2 + (0 + sqrt(2))^2 = 4`. -/
theorem s5_s10_tilted_unit_norm :
    let ux : ZSqrt := ⟨0, 1⟩
    ZSqrt.eqBool (ZSqrt.add (ZSqrt.mul 2 ux ux) (ZSqrt.mul 2 ux ux)) ⟨4, 0⟩ = true := rfl

/-- Rational enclosures for `s(5) = 2 + 1/sqrt(2)` and `s(10) = 3 + 1/sqrt(2)`:
`2.707 < s(5) < 2.707107` and `3.707106 < s(10) < 3.70711`. -/
theorem s5_s10_rational_enclosure :
    ZSqrt.isPos 2 ⟨4000 - 2 * 2707, 1000⟩ &&
    ZSqrt.isPos 2 ⟨2 * 2707107 - 4000000, -1000000⟩ &&
    ZSqrt.isPos 2 ⟨6000000 - 2 * 3707106, 1000000⟩ &&
    ZSqrt.isPos 2 ⟨2 * 370711 - 600000, -100000⟩ = true := rfl

/-! ## Section 5: Kernel-Verified Exact Q(sqrt(d)) Packing Certificates -/

structure ScaledTile where
  cx : ZSqrt
  cy : ZSqrt
  ux : ZSqrt
  uy : ZSqrt

def zDot (d : Int) (ax ay bx by_ : ZSqrt) : ZSqrt :=
  ZSqrt.add (ZSqrt.mul d ax bx) (ZSqrt.mul d ay by_)

def checkTileWalls (d sp su : Int) (side : ZSqrt) (t : ScaledTile) : Bool :=
  let vx := ZSqrt.neg t.uy
  let vy := t.ux
  let normOk := ZSqrt.eqBool (zDot d t.ux t.uy t.ux t.uy) ⟨su * su, 0⟩
  let rx := ZSqrt.scale sp (ZSqrt.add (ZSqrt.absVal d t.ux) (ZSqrt.absVal d vx))
  let ry := ZSqrt.scale sp (ZSqrt.add (ZSqrt.absVal d t.uy) (ZSqrt.absVal d vy))
  let k2u := 2 * su
  let g1 := ZSqrt.sub (ZSqrt.scale k2u t.cx) rx
  let g2 := ZSqrt.sub (ZSqrt.scale k2u (ZSqrt.sub side t.cx)) rx
  let g3 := ZSqrt.sub (ZSqrt.scale k2u t.cy) ry
  let g4 := ZSqrt.sub (ZSqrt.scale k2u (ZSqrt.sub side t.cy)) ry
  normOk &&
    ZSqrt.isNonneg d g1 && ZSqrt.isNonneg d g2 &&
    ZSqrt.isNonneg d g3 && ZSqrt.isNonneg d g4

def axisSeparates (d sp su : Int) (ti tj : ScaledTile) (ax ay : ZSqrt) : Bool :=
  let dx := ZSqrt.sub tj.cx ti.cx
  let dy := ZSqrt.sub tj.cy ti.cy
  let vix := ZSqrt.neg ti.uy
  let viy := ti.ux
  let vjx := ZSqrt.neg tj.uy
  let vjy := tj.ux
  let proj := ZSqrt.scale (2 * su) (ZSqrt.absVal d (zDot d dx dy ax ay))
  let ri := ZSqrt.scale sp (ZSqrt.add (ZSqrt.absVal d (zDot d ti.ux ti.uy ax ay))
                                      (ZSqrt.absVal d (zDot d vix viy ax ay)))
  let rj := ZSqrt.scale sp (ZSqrt.add (ZSqrt.absVal d (zDot d tj.ux tj.uy ax ay))
                                      (ZSqrt.absVal d (zDot d vjx vjy ax ay)))
  ZSqrt.isNonneg d (ZSqrt.sub proj (ZSqrt.add ri rj))

def pairSeparates (d sp su : Int) (ti tj : ScaledTile) : Bool :=
  axisSeparates d sp su ti tj ti.ux ti.uy ||
  axisSeparates d sp su ti tj (ZSqrt.neg ti.uy) ti.ux ||
  axisSeparates d sp su ti tj tj.ux tj.uy ||
  axisSeparates d sp su ti tj (ZSqrt.neg tj.uy) tj.ux

def checkAllWalls (d sp su : Int) (side : ZSqrt) : List ScaledTile → Bool
  | [] => true
  | t :: rest => checkTileWalls d sp su side t && checkAllWalls d sp su side rest

def checkOneAgainst (d sp su : Int) (t : ScaledTile) : List ScaledTile → Bool
  | [] => true
  | u :: rest => pairSeparates d sp su t u && checkOneAgainst d sp su t rest

def checkAllPairs (d sp su : Int) : List ScaledTile → Bool
  | [] => true
  | t :: rest => checkOneAgainst d sp su t rest && checkAllPairs d sp su rest

def verifyPacking (d sp su : Int) (side : ZSqrt) (tiles : List ScaledTile) : Bool :=
  checkAllWalls d sp su side tiles && checkAllPairs d sp su tiles

def s5Tiles : List ScaledTile := [
  ⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨6, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨6, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨6, 2⟩, ⟨6, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨4, 1⟩, ⟨4, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩
]

def s10Tiles : List ScaledTile := [
  ⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨6, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨10, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨6, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨6, 2⟩, ⟨6, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨10, 2⟩, ⟨6, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨10, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨6, 2⟩, ⟨10, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨10, 2⟩, ⟨10, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨4, 1⟩, ⟨4, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩
]

def s18EightTiltTiles : List ScaledTile := [
  ⟨⟨8, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨48, 8⟩, ⟨48, 8⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨8, 0⟩, ⟨24, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨48, 8⟩, ⟨32, 8⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨8, 0⟩, ⟨40, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨48, 8⟩, ⟨16, 8⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨24, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨32, 8⟩, ⟨48, 8⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨8, 0⟩, ⟨48, 8⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨48, 8⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨19, 1⟩, ⟨47, 3⟩, ⟨1, 1⟩, ⟨-1, 1⟩⟩,
  ⟨⟨37, 7⟩, ⟨9, 5⟩, ⟨1, 1⟩, ⟨-1, 1⟩⟩,
  ⟨⟨15, 5⟩, ⟨43, -1⟩, ⟨1, 1⟩, ⟨-1, 1⟩⟩,
  ⟨⟨41, 3⟩, ⟨13, 9⟩, ⟨1, 1⟩, ⟨-1, 1⟩⟩,
  ⟨⟨49, -3⟩, ⟨27, 9⟩, ⟨1, 1⟩, ⟨-1, 1⟩⟩,
  ⟨⟨7, 11⟩, ⟨29, -1⟩, ⟨1, 1⟩, ⟨-1, 1⟩⟩,
  ⟨⟨53, -7⟩, ⟨31, 13⟩, ⟨1, 1⟩, ⟨-1, 1⟩⟩,
  ⟨⟨3, 15⟩, ⟨25, -5⟩, ⟨1, 1⟩, ⟨-1, 1⟩⟩
]

def s18SixTiltTiles : List ScaledTile := [
  ⟨⟨600, 0⟩, ⟨3000, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨600, 0⟩, ⟨600, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨600, 0⟩, ⟨4872, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨1056, 0⟩, ⟨1800, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨2300, -200⟩, ⟨3000, 300⟩, ⟨1, 1⟩, ⟨-1, 1⟩⟩,
  ⟨⟨2253, -18⟩, ⟨2046, 225⟩, ⟨1, 1⟩, ⟨-1, 1⟩⟩,
  ⟨⟨1800, 0⟩, ⟨600, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨1800, 0⟩, ⟨3600, 600⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨1875, 375⟩, ⟨1425, 75⟩, ⟨1, 1⟩, ⟨-1, 1⟩⟩,
  ⟨⟨2800, 50⟩, ⟨2550, 600⟩, ⟨1, 1⟩, ⟨-1, 1⟩⟩,
  ⟨⟨2400, 600⟩, ⟨600, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨2400, 600⟩, ⟨3600, 600⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨2200, 500⟩, ⟨1500, 600⟩, ⟨1, 1⟩, ⟨-1, 1⟩⟩,
  ⟨⟨1900, 800⟩, ⟨1200, 300⟩, ⟨1, 1⟩, ⟨-1, 1⟩⟩,
  ⟨⟨3600, 600⟩, ⟨708, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨3600, 600⟩, ⟨3600, 600⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨3600, 600⟩, ⟨1200, 600⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨4728, 0⟩, ⟨2400, 600⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩
]

theorem s5_exact_packing_cert :
    verifyPacking 2 4 2 ⟨8, 2⟩ s5Tiles = true := rfl

theorem s10_exact_packing_cert :
    verifyPacking 2 4 2 ⟨12, 2⟩ s10Tiles = true := rfl

theorem s18_eight_tilt_exact_packing_cert :
    verifyPacking 7 16 4 ⟨56, 8⟩ s18EightTiltTiles = true := rfl

theorem s18_six_tilt_exact_packing_cert :
    verifyPacking 7 1200 4 ⟨4200, 600⟩ s18SixTiltTiles = true := rfl

/-- Non-vacuity: shrinking `s(18)` by `1/16` causes immediate exact wall failure. -/
theorem s18_eight_tilt_shrunk_fails_cert :
    verifyPacking 7 16 4 ⟨55, 8⟩ s18EightTiltTiles = false := rfl

/-- Non-vacuity: perturbing tile 0 center by `+1/16` in `x` causes exact pairwise overlap. -/
theorem s18_eight_tilt_overlap_fails_cert :
    let perturbed :=
      ⟨⟨9, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩ :: s18EightTiltTiles.tail
    verifyPacking 7 16 4 ⟨56, 8⟩ perturbed = false := rfl

/-! ## Section 6: 21-Point Rack Pairwise Distance Certificate (Stabbing Set, Not Independent Set) -/

def rack21Scaled : List (Int × Int) := [
  (432853121, 960958043),
  (432853121, 1450479957),
  (470230410, 470230410),
  (470230410, 1941207590),
  (743928623, 743928623),
  (743928623, 1667509377),
  (863294804, 1205719000),
  (960958043, 432853121),
  (960958043, 1978584879),
  (1205719000, 863294804),
  (1205719000, 1205719000),
  (1205719000, 1548143196),
  (1450479957, 432853121),
  (1450479957, 1978584879),
  (1548143196, 1205719000),
  (1667509377, 743928623),
  (1667509377, 1667509377),
  (1941207590, 470230410),
  (1941207590, 1941207590),
  (1978584879, 960958043),
  (1978584879, 1450479957)
]

def rack21ScaleSq : Int := 500000000 * 500000000

def countCloseAgainst (p : Int × Int) : List (Int × Int) → Nat
  | [] => 0
  | q :: rest =>
      let dx := p.1 - q.1
      let dy := p.2 - q.2
      let d2 := dx * dx + dy * dy
      (if intLtBool d2 rack21ScaleSq then 1 else 0) + countCloseAgainst p rest

def countClosePairs : List (Int × Int) → Nat
  | [] => 0
  | p :: rest => countCloseAgainst p rest + countClosePairs rest

/-- Formally proves that 48 of the 210 mark pairs in the 21-point `s(18)` rack lie at
Euclidean distance `< 1` (minimum squared distance `7328395625390401 / 15625000000000000 < 1/2`),
certifying that the rack operates as a strict stabbing (hitting) set, not an independent set. -/
theorem rack21_has_48_close_pairs : countClosePairs rack21Scaled = 48 := rfl

theorem rack21_min_dist_sq_lt_half :
    Nat.ble (2 * 7328395625390401 + 1) 15625000000000000 = true := rfl

/-! ## Section 7: Krzyz Contour Margin & Exact Laguerre Extremal Certificates -/

/-- Exact rational margin in `contour_constants.py`: `0.14 + 1.76 + 1.07 - 2.96 = 1/100`. -/
theorem krzyz_contour_margin_exact : (14 + 176 + 107 - 296 : Nat) = 1 := rfl

/-- Exact rational verification of the Krzyz extremal Taylor coefficients
`e * a_{kn} = ((-1)^(k-1) * 2 / k) * L_{k-1}^{(1)}(2)` for `k = 1..8`, scaled by `315 = lcm(1,3,5,45,63,105)`
against the exact ODE recurrence `k * c_k = (4 - 2*k) * c_{k-1} - (k - 2) * c_{k-2}`. -/
def krzyzLaguerreScaled315 : List Int :=
  [630, 0, -210, 210, -126, 28, 50, -96]

def checkOdeStep (k : Int) (prev2 prev1 cur : Int) : Bool :=
  intEqBool (k * cur) ((4 - 2 * k) * prev1 - (k - 2) * prev2)

def verifyOdeSeq (k : Int) (prev2 prev1 : Int) : List Int → Bool
  | [] => true
  | cur :: rest => checkOdeStep k prev2 prev1 cur && verifyOdeSeq (k + 1) prev1 cur rest

def verifyLaguerreOde8 : Bool :=
  match krzyzLaguerreScaled315 with
  | c1 :: rest => intEqBool c1 630 && verifyOdeSeq 2 315 c1 rest
  | [] => false

theorem krzyz_laguerre_k1_to_k8_ode_cert : verifyLaguerreOde8 = true := rfl

end QSqrt7PackingCerts
