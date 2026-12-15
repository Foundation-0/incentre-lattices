import Init

namespace Poly

abbrev Graph := Nat → Nat → Bool

def Has (x : Nat) : List Nat → Prop
  | [] => False
  | a::as => x = a ∨ Has x as

inductive Drop (x : Nat) : List Nat → List Nat → Prop
  | head (xs) : Drop x (x::xs) xs
  | tail (y) {xs ys} : Drop x xs ys → Drop x (y::xs) (y::ys)

theorem extractAxis {x : Nat} {xs : List Nat} (h : Has x xs) : ∃ ys, Drop x xs ys := by
  induction xs with
  | nil => exact False.elim h
  | cons a as ih =>
    cases h with
    | inl e => cases e; exact ⟨_, .head as⟩
    | inr t =>
      obtain ⟨ys,k⟩ := ih t
      exact ⟨_, .tail a k⟩

theorem dropSize {x xs ys} (h : Drop x xs ys) : xs.length = ys.length+1 := by
  induction h with
  | head => rfl
  | tail _ _ ih => exact congrArg Nat.succ ih

theorem dropSubset {x y xs ys} (h : Drop x xs ys) (k : Has y ys) : Has y xs := by
  induction h with
  | head => exact Or.inr k
  | tail _ _ ih =>
    cases k with
    | inl e => exact Or.inl e
    | inr t => exact Or.inr (ih t)

theorem dropCover {x y xs ys} (h : Drop x xs ys) (k : Has y xs) : y = x ∨ Has y ys := by
  induction h with
  | head => exact k
  | tail _ _ ih =>
    cases k with
    | inl e => exact .inr (Or.inl e)
    | inr t =>
      cases ih t with
      | inl e => exact .inl e
      | inr u => exact .inr (Or.inr u)

def Source (g : Graph) (xs : List Nat) (x : Nat) :=
  ∀ y, Has y xs → g y x = false

def PredOn (g : Graph) (xs : List Nat) (y x : Nat) := Has y xs ∧ g y x = true

-- Constructive well-foundedness of the predecessor relation on active axes.
def Acyclic (g : Graph) (xs : List Nat) :=
  ∀ x, Has x xs → Acc (PredOn g xs) x

theorem incoming (g : Graph) (xs : List Nat) (x : Nat) :
    Source g xs x ∨ ∃ y, PredOn g xs y x := by
  induction xs with
  | nil => exact .inl fun _ h => False.elim h
  | cons a as ih =>
    cases e : g a x with
    | true => exact .inr ⟨a, Or.inl rfl, e⟩
    | false =>
      cases ih with
      | inr h =>
        obtain ⟨y,k,l⟩ := h
        exact .inr ⟨y, Or.inr k, l⟩
      | inl h =>
        apply Or.inl
        intro y k
        cases k with
        | inl t => cases t; exact e
        | inr t => exact h y t

theorem findSource {g xs x} (a : Acc (PredOn g xs) x) (m : Has x xs) :
    ∃ y, Has y xs ∧ Source g xs y := by
  induction a with
  | intro x _ ih =>
    cases incoming g xs x with
    | inl h => exact ⟨x,m,h⟩
    | inr h =>
      obtain ⟨y,k⟩ := h
      exact ih y k k.1

theorem sourceExists {g x xs} (a : Acyclic g (x::xs)) :
    ∃ y, Has y (x::xs) ∧ Source g (x::xs) y :=
  findSource (a x (Or.inl rfl)) (Or.inl rfl)

theorem restrictAcc {g xs ys x} (sub : ∀ y, Has y ys → Has y xs)
    (a : Acc (PredOn g xs) x) : Acc (PredOn g ys) x := by
  induction a with
  | intro _ _ ih => exact .intro _ fun y k => ih y ⟨sub y k.1,k.2⟩

theorem restrictGraph {g xs ys} (sub : ∀ y, Has y ys → Has y xs)
    (a : Acyclic g xs) : Acyclic g ys :=
  fun x h => restrictAcc sub (a x (sub x h))

inductive Order (g : Graph) : List Nat → List Nat → Prop
  | empty : Order g [] []
  | step {xs ys x tail} : Drop x xs ys → Source g xs x → Order g ys tail →
      Order g xs (x::tail)

theorem topological {g xs} (a : Acyclic g xs) : ∃ order, Order g xs order := by
  induction eqn : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => exact ⟨_,.empty⟩
    | cons x xs =>
      obtain ⟨y,m,s⟩ := sourceExists a
      obtain ⟨ys,d⟩ := extractAxis m
      have l : ys.length < n := by rw [← eqn, dropSize d]; exact Nat.lt_succ_self _
      obtain ⟨tail,t⟩ := ih _ l (restrictGraph (fun _ => dropSubset d) a) rfl
      exact ⟨_, .step d s t⟩

theorem orderSize {g xs ys} (o : Order g xs ys) : xs.length = ys.length := by
  induction o with
  | empty => rfl
  | step d _ _ ih => rw [dropSize d, ih]; rfl

theorem orderCover {g xs ys x} (o : Order g xs ys) : Has x xs ↔ Has x ys := by
  induction o with
  | empty => exact Iff.rfl
  | @step xs ys y tail d _ _ ih =>
    constructor
    · intro h
      cases dropCover d h with
      | inl e => exact Or.inl e
      | inr k => exact Or.inr (ih.mp k)
    · intro h
      cases h with
      | inl e =>
        cases e
        clear ih
        apply show ∀ {z us vs}, Drop z us vs → Has z us from by
          intro z us vs t
          induction t with
          | head => exact Or.inl rfl
          | tail _ _ k => exact Or.inr k
        exact d
      | inr k => exact dropSubset d (ih.mpr k)

theorem sourceAcc {g xs x} (s : Source g xs x) : Acc (PredOn g xs) x :=
  .intro x fun y k => False.elim (Bool.noConfusion ((s y k.1).symm.trans k.2))

theorem liftAcc {g xs ys x y} (d : Drop x xs ys) (s : Source g xs x)
    (a : Acc (PredOn g ys) y) : Acc (PredOn g xs) y := by
  induction a with
  | intro z _ ih =>
    apply Acc.intro
    intro u h
    cases dropCover d h.1 with
    | inl e => cases e; exact sourceAcc s
    | inr k => exact ih u ⟨k,h.2⟩

theorem orderedAcyclic {g xs ys} (o : Order g xs ys) : Acyclic g xs := by
  induction o with
  | empty => exact fun _ h => False.elim h
  | step d s _ ih =>
    intro x h
    cases dropCover d h with
    | inl e => cases e; exact sourceAcc s
    | inr k => exact liftAcc d s (ih x k)

theorem cycleTwo {g : Graph} {xs a b} (ma : Has a xs) (mb : Has b xs)
    (ab : g a b = true) (ba : g b a = true) : ¬ Acyclic g xs := by
  intro h
  have k : ∀ x, Acc (PredOn g xs) x → x = a ∨ x = b → False := by
    intro x t
    induction t with
    | intro x _ ih =>
      intro e
      cases e with
      | inl p => cases p; exact ih b ⟨mb,ba⟩ (.inr rfl)
      | inr p => cases p; exact ih a ⟨ma,ab⟩ (.inl rfl)
  exact k a (h a ma) (.inl rfl)

theorem cycleThree {g : Graph} {xs a b c} (ma : Has a xs) (mb : Has b xs)
    (mc : Has c xs) (ab : g a b = true) (bc : g b c = true) (ca : g c a = true) :
    ¬ Acyclic g xs := by
  intro h
  have k : ∀ x, Acc (PredOn g xs) x → x = a ∨ x = b ∨ x = c → False := by
    intro x t
    induction t with
    | intro x _ ih =>
      intro e
      cases e with
      | inl p => cases p; exact ih c ⟨mc,ca⟩ (.inr (.inr rfl))
      | inr p =>
        cases p with
        | inl u => cases u; exact ih a ⟨ma,ab⟩ (.inl rfl)
        | inr u => cases u; exact ih b ⟨mb,bc⟩ (.inr (.inl rfl))
  exact k a (h a ma) (.inl rfl)

end Poly
