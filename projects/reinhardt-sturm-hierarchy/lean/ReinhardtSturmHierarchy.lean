import Init

/- Coefficients in increasing order. A rational input is represented by its
numerator and a common positive denominator. No quotient types are needed. -/
namespace Reinhardt

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

abbrev Poly := List Int

def horner (n d : Int) : Poly → Int × Int
  | [] => (0, 1)
  | a :: p =>
    let h := horner n d p
    (a * h.2 + n * h.1, d * h.2)

def eval (p : Poly) (n d : Int) := (horner n d p).1

def power (d : Int) : Nat → Int
  | 0 => 1
  | k+1 => d * power d k

theorem denominator (n d : Int) (p : Poly) :
    (horner n d p).2 = power d p.length := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    exact congrArg (d * ·) ih

theorem eval_cons (p : Poly) (a n d : Int) :
    eval (a :: p) n d = a * power d p.length + n * eval p n d := by
  exact congrArg (fun x => a * x + n * eval p n d) (denominator n d p)

def changes : List Bool → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a == b then 0 else 1) + changes (b :: rest)

def signs : List Int → List Bool
  | [] => []
  | .ofNat 0 :: xs => signs xs
  | .ofNat (_+1) :: xs => true :: signs xs
  | .negSucc _ :: xs => false :: signs xs

def variations (xs : List Int) := changes (signs xs)

-- At a zero of an interior member, the negative remainder rule makes
-- the outer signs opposite. Either intermediate sign gives one change.
theorem sturmInterior (a b : Bool) (xs : List Bool) :
    changes (a :: b :: (!a) :: xs) = changes (a :: (!a) :: xs) := by
  cases a <;> cases b
  · exact Nat.zero_add _
  · exact congrArg (fun k => 1 + k) (Nat.zero_add _)
  · exact congrArg (fun k => 1 + k) (Nat.zero_add _)
  · exact Nat.zero_add _

theorem sturmHead (a : Bool) (xs : List Bool) :
    changes ((!a) :: a :: xs) = 1 + changes (a :: a :: xs) := by
  cases a <;> exact congrArg (fun k => 1 + k) (Nat.zero_add _).symm

theorem skipZero (xs : List Int) : variations (0 :: xs) = variations xs := rfl

def crosses (p : Poly) (l h d : Nat) : Bool :=
  decide (0 < d) && decide (l < h) &&
  ((decide (eval p l d < 0) && decide (0 < eval p h d)) ||
   (decide (0 < eval p l d) && decide (eval p h d < 0)))

-- A finite sign bracket always refines to adjacent samples (zeros
-- assigned to the nonnegative side). This does not assume real completeness.
theorem refine (s : Nat → Bool) (l k : Nat) (h : s l ≠ s (l+k)) :
    ∃ i, l ≤ i ∧ i < l+k ∧ s i ≠ s (i+1) := by
  induction k with
  | zero => exact False.elim (h rfl)
  | succ k ih =>
    cases decEq (s l) (s (l+k)) with
    | isTrue e =>
      exact ⟨l+k, Nat.le_add_right _ _, Nat.lt_succ_self _, fun t => h (e.trans t)⟩
    | isFalse e =>
      obtain ⟨i, a, b, c⟩ := ih e
      exact ⟨i, a, Nat.lt_succ_of_lt b, c⟩

theorem polynomialRefinement (p : Poly) (l k d : Nat)
    (h : decide (eval p l d < 0) ≠ decide (eval p (Int.ofNat (l+k)) d < 0)) :
    ∃ i : Nat, l ≤ i ∧ i < l+k ∧
      decide (eval p i d < 0) ≠ decide (eval p (Int.ofNat (i+1)) d < 0) :=
  refine (fun i => decide (eval p i d < 0)) l k h

-- Translate to d^deg p((a + b X)/d) by homogeneous Horner steps.
def plus : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: plus p q

def translate (a b d : Int) : Poly → Poly
  | [] => []
  | c :: p =>
    let q := translate a b d p
    plus (c * d^p.length :: q.map (b * ·)) (q.map (a * ·))

-- In translated coordinates retain the signed constant separately.
-- The remaining polynomial is X times a polynomial with natural coefficients.
def posEval (x d : Nat) : List Nat → Nat
  | [] => 0
  | a :: p => a * d^p.length + x * posEval x d p

theorem increasing (p : List Nat) (x y d : Nat) (h : x ≤ y) :
    posEval x d p ≤ posEval y d p := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons a p ih => exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul h ih)

theorem strictTail (p : List Nat) (a x y d : Nat)
    (ha : 0 < a) (hd : 0 < d) (h : x < y) :
    x * posEval x d (a :: p) < y * posEval y d (a :: p) := by
  have hp : 0 < posEval x d (a :: p) :=
    Nat.lt_of_lt_of_le (Nat.mul_pos ha (Nat.pow_pos hd)) (Nat.le_add_right _ _)
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h hp)
    (Nat.mul_le_mul (Nat.le_refl _) (increasing _ _ _ _ (Nat.le_of_lt h)))

-- After translation the derivative has the same positive leading
-- term at X = 0 and all its higher coefficients are nonnegative.
def diffTail (p : List Nat) : List Nat :=
  p.zipWith (fun v i => v * (i+2)) (List.range p.length)

theorem derivativePositive (a : Nat) (p : List Nat) (ha : 0 < a)
    (x d : Nat) (hd : 0 < d) : 0 < posEval x d (a :: diffTail p) :=
  Nat.lt_of_lt_of_le (Nat.mul_pos ha (Nat.pow_pos hd)) (Nat.le_add_right _ _)

def StrictShape (q : Poly) : Prop :=
  ∃ (c : Int) (a : Nat) (p : List Nat), q = c :: Int.ofNat a :: p.map Int.ofNat ∧
    (∀ x d : Nat, 0 < d → 0 < posEval x d (a :: diffTail p)) ∧
    ∀ x y d : Nat, 0 < d → x < y →
      x * posEval x d (a :: p) < y * posEval y d (a :: p)

theorem shape (q : Poly) (c : Int) (a : Nat) (p : List Nat)
    (he : q = c :: Int.ofNat a :: p.map Int.ofNat) (ha : 0 < a) : StrictShape q :=
  ⟨c, a, p, he, derivativePositive a p ha, fun x y d hd h => strictTail p a x y d ha hd h⟩

def r4 : Poly := [512,-64,1]
def r6 : Poly := [1296,-144,1]
def eq8 : Poly := [34359738368,-6442450944,385875968,-10223616,116736,-576,1]
def gen8 : Poly := [
    8563803984117479982232573393172818348276610047246959316838387256655872,
    -36757562971957762256433166768884793509267603912864060192884364027101184,
    66152337375333098717233438245411622983399457619149468736826967974739968,
    -66202009827628255733947076652696118184733299289788671027802646213820416,
    42033580403345828191224614534012438972659544181809655477758966164881408,
    -18953181950142721458054232615448184781228851292920395499757235462995968,
    6790786688361483921080280822642541944806188768497117715297100944637952,
    -2058218618695242650197271615605589498521465900890487961554567777222656,
    519661898036620827612298078628038297122538078160606821748651700781056,
    -105271885062338881752377059792380965744985216725352909959696593453056,
    17022846567049524499840649827179007136206891115523021868856676188160,
    -2300409752638978585592882084275762121478341006958876960731097464832,
    286657343740444279969083463862811708030275860108457118864141975552,
    -36368623222587641069111818667387388732204823767000547849301655552,
    4710488377079952771836133728493511544552402556895090911062523904,
    -576375293461315675942032249195563488574543633050881901599916032,
    62479370348335228971031421065092236129622542636279079783890944,
    -5852634224113275457409744736043691759211050964981756612050944,
    472940328670015419031704476959013624500278043685261018136576,
    -33204170232890601212009526399439211418502869355381160673280,
    2043943451881331447819048584603121094991258075349364244480,
    -111229883050697265095697776791662655429798099484617474048,
    5384698849214794614511096063213254330174249732122083328,
    -232798593505589953724659815997148521459619251942850560,
    9003894302377052774819990635603424836273155562536960,
    -311558095037500866248196651997764943419255015079936,
    9635371582576344208603139477144787322898164482048,
    -265914881136849371015171799699357177396926087168,
    6537352911881897599073318260145551517258088448,
    -142915937585753382520287017253466824236859392,
    2773474766447168322184997293630827538677760,
    -47694399655201711781649368889348291821568,
    725423774155626603530948947333269684224,
    -9738082617441544437635181820812197888,
    115086843866723348026033261837811712,
    -1193816644613689654665612818907136,
    10829446302748698450583070179328,
    -85517739615251895256392663040,
    584574334125421235902873600,
    -3434820210452081718329344,
    17195167136435692371968,
    -72517854035614629888,
    253889810916737024,
    -723588467449856,
    1633674266624,
    -2807592960,
    3446272,
    -2688,
    1]
def r8 : Poly := [33554432,-4194304,81920,-512,1]
def r16 : Poly := [36893488147419103232,-4611686018427387904,94575592174780416,
  -738871813865472,2834678415360,-5905580032,6815744,-4096,1]
def cosine : Poly := [-1,-14,192,-592,192,3680,-4992,-7680,12800,6656,-12288,-2048,4096]

theorem four : 4^2 = 2 * (8 : Nat) ∧ crosses r4 8 10 1 = true ∧
    crosses r4 90 95 10 = true := by decide +kernel

theorem six : 6^2 = 4 * (9 : Nat) ∧ crosses r6 9 10 1 = true := by decide +kernel

-- X = 10 - x, so increasing in X gives strict decrease in x.
theorem fourDecreasing : StrictShape (translate 10 (-1) 1 r4) :=
  shape _ (-28) 44 [1] rfl (by decide)

theorem sixDecreasing : StrictShape (translate 10 (-1) 1 r6) :=
  shape _ (-44) 124 [1] rfl (by decide)

theorem eight :
    crosses r4 9000 9500 1000 = true ∧
    crosses eq8 9500 9600 1000 = true ∧
    crosses gen8 9740 9742 1000 = true ∧
    crosses r8 9743 9750 1000 = true ∧
    (9600 : Nat) < 9740 ∧ (9742 : Nat) < 9743 := by decide +kernel

theorem sixteen :
    crosses cosine 9808 9809 10000 = true ∧
    crosses cosine 98080 98081 100000 = true ∧
    crosses r8 9743 9750 1000 = true ∧
    crosses r16 9831 9840 1000 = true ∧
    (9750 * 100 : Nat) < 512 * (100000 - 98081) ∧
    (512 * (100000 - 98080) : Nat) < 9831 * 100 := by decide +kernel

theorem cosineIncreasing : StrictShape (translate 9808 1 10000 cosine) :=
  shape _ (-11523134471315237165451221622149046698246144)
    1595058242659260081438438147302926096881680384
    [14278556382084999680236623694805554234916864,20943783792442009341288513173494022799360,
     13195933392235478973085894706536120320,4511151880680715576676488958705664,
     936970832684198416938199678976,125093636370247953286168576,10970304224287438929920,
     627984824994365440,22567129186304,461602816,4096] (by decide +kernel) (by decide)


-- Each witness (A,C,u,v) checks A p + C r = (u + v X) q with
-- A,C positive. At a zero of q this forces opposite signs of p and r
-- whenever p is nonzero. The final constant rules out a common zero.
def derivative (p : Poly) : Poly :=
  (p.drop 1).zipWith (fun a i => a * (Int.ofNat (i+1))) (List.range (p.length-1))

def step (p q r : Poly) (w : Int × Int × Int × Int) : Bool :=
  let (a,c,u,v) := w
  decide (0 < a) && decide (0 < c) && decide (r.length < q.length) &&
  decide (plus (p.map (a * ·)) (r.map (c * ·)) =
          plus (q.map (u * ·)) (0 :: q.map (v * ·)))

def checkSteps (p q : Poly) : List (Poly × Int × Int × Int × Int) → Bool
  | [] => decide (q.length = 1) && decide (q ≠ [0])
  | (r,w) :: rest => step p q r w && checkSteps q r rest

def chain16 : List (Poly × Int × Int × Int × Int) := [
  ([151, 1656, -22152, 63552, -27632, -294144, 386304, 409600, -644352, -178176, 306176],
    288, 2, -1, 24),
  ([1319, -25369, 124345, -237712, -678732, 1527216, 1102384, -2503296, -538176, 1234176],
    89401, 1152, 1774, 14352),
  ([-17222, -35589, 984301, -2088604, -587260, 6108864, -4101136, -3945152, 3709632],
    7747347, 89401, -280375, 1921972),
  ([-2130983, 5295156, 30043816, 56030720, -60158080, -194026752, 32058176, 136754176],
    1119903123, 2582449, 233770915, 372586164),
  ([376097443, -850649012, -7739902216, 3795198592, 17226061440, -3708172032, -9339494464],
    4565845862656, 1119903123, -160751964479, 123854410992),
  ([18821330081, -79772683892, -223988803408, 412542772480, 283606354416, -416886376192],
    21295448448019201, 3424384396992, 50708216168083, -311820036543184),
  ([56633864029, -473159558740, 396067931056, 828679288832, -825145140688],
    15429177082252995776, 21295448448019201, 372392256546560637, 345659446250195792),
  ([-18110233276545, 58658267497852, 94364431782068, -145612491567152],
    21980388145694063569, 11592169107628096, 3597904846717945061, 11105106131645736496),
  ([-227336035617071, 2855063673548080, -2878111336334772],
    331296839068654879889459236, 29255896621918798610339, -668776619033834970563495, 1877366247501685166241884),
  ([5529783604297184, -8000652244171843],
    517720304021170442028928518249, 1325187356274619519557836944, 9008849639340165485501637479, 26193060168210722591374413084),
  ([-1],
    64010436332171947703160914016649, 23753146240066445589700914530596821949511417049, -6927038708020072100689441829392, 23026767922023215623398144224796)]

def sturm16 := cosine :: derivative cosine :: chain16.map Prod.fst

def countAt (ps : List Poly) (n d : Int) : Nat :=
  variations (ps.map (fun p => eval p n d))

theorem cosineChain : checkSteps cosine (derivative cosine) chain16 = true := by
  decide +kernel

theorem cosineVariations :
    countAt sturm16 9808 10000 = 2 ∧ countAt sturm16 9809 10000 = 1 ∧
    countAt sturm16 (-1) 1 - countAt sturm16 1 1 = 9 := by decide +kernel

theorem quadraticChains :
    checkSteps r4 (derivative r4) [([512],2,2,-32,1)] = true ∧
    checkSteps r6 (derivative r6) [([3888],2,2,-72,1)] = true ∧
    countAt [r4, derivative r4, [512]] 8 1 = 2 ∧
    countAt [r4, derivative r4, [512]] 10 1 = 1 ∧
    countAt [r6, derivative r6, [3888]] 9 1 = 2 ∧
    countAt [r6, derivative r6, [3888]] 10 1 = 1 := by decide +kernel

def atInfinity (p : Poly) (negative : Bool) : Int :=
  let a := p.getLastD 0
  if negative && (p.length % 2 == 0) then -a else a

theorem totalVariations :
    variations (sturm16.map (fun p => atInfinity p true)) -
    variations (sturm16.map (fun p => atInfinity p false)) = 10 := by decide +kernel

end Reinhardt
