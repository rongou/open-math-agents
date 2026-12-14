import Mathlib

/-!
# Is log omega an omnific integer?

Rocky asks whether the surreal natural logarithm of the first infinite ordinal
belongs to the omnific integers.
https://mathoverflow.net/questions/496393

The question refers to Gonshor's definition of log on numbers of the form
omega^b on page 161 and says that omega^b denotes the omega-map. We use the
cut presentation of this logarithm at the first infinite ordinal omega,
with left options the natural numbers and right options the Conway monomials
omega-map(2^(-n)) for natural n.
https://mathoverflow.net/a/414742
The right options use Conway's recursive omega-map and its coinitial
sequence of reciprocal powers of two.
https://arxiv.org/abs/1503.00315 (Section 2.6)

The sentence asking whether log omega belongs to Oz uses Conway's omnific
integers. The predicate uses Conway's cut criterion x = {x - 1 | x + 1}.
The quantification over cut options represents the surreal order, and a pair
of opposite inequalities represents equality of surreal values.
https://arxiv.org/abs/1503.00315 (Section 2.5)

Finite controls checked by Lean reduction and simplification agree with
ordinary rational arithmetic. The cut for one half is strictly between
zero and one. The integer predicate holds for one and fails for one half.

Not stated here: the observations about other logarithm bases and their
factorizations, which motivate the question about the natural logarithm.
-/

namespace OMA.S_mo_496393

inductive PGame : Type 1
  | cut (L R : Type) (left : L → PGame) (right : R → PGame)

def zeroGame : PGame :=
  .cut PEmpty PEmpty PEmpty.elim PEmpty.elim

def oneGame : PGame :=
  .cut Unit PEmpty (fun _ => zeroGame) PEmpty.elim

/-- For x and y, compute the Conway comparisons x ≤ y and y ≤ x together. -/
def compareGames : PGame → (PGame → Prop × Prop)
  | .cut _ _ left right =>
    compareRight (fun i => compareGames (left i)) (fun j => compareGames (right j))
where
  compareRight {L R : Type} (left : L → PGame → Prop × Prop)
      (right : R → PGame → Prop × Prop) : PGame → Prop × Prop
    | y@(.cut A B lower upper) =>
      ( (∀ i : L, ¬ (left i y).2) ∧ ∀ j : B, ¬ (compareRight left right (upper j)).2,
        (∀ i : A, ¬ (compareRight left right (lower i)).1) ∧ ∀ j : R, ¬ (right j y).1 )

def gameLE (x y : PGame) : Prop :=
  (compareGames x y).1

def gameLT (x y : PGame) : Prop :=
  gameLE x y ∧ ¬ gameLE y x

def isNumber : PGame → Prop
  | .cut L R left right =>
    (∀ i j, gameLT (left i) (right j)) ∧
    (∀ i : L, isNumber (left i)) ∧ (∀ j : R, isNumber (right j))

def addGames : PGame → (PGame → PGame)
  | x@(.cut _ _ left right) =>
    addRight x (fun i => addGames (left i)) (fun j => addGames (right j))
where
  addRight {L R : Type} (x : PGame) (left : L → PGame → PGame)
      (right : R → PGame → PGame) : PGame → PGame
    | y@(.cut A B lower upper) =>
      .cut (L ⊕ A) (R ⊕ B)
        (Sum.elim (fun i => left i y) (fun i => addRight x left right (lower i)))
        (Sum.elim (fun j => right j y) (fun j => addRight x left right (upper j)))

def negGame : PGame → PGame
  | .cut L R left right =>
    .cut R L (fun j => negGame (right j)) (fun i => negGame (left i))

def subGames (x y : PGame) : PGame :=
  addGames x (negGame y)

/-- Multiplication by the surreal cut {0 | 1}, specialized from Conway's multiplication rule. -/
def halfGame : PGame → PGame
  | x@(.cut L R left right) =>
    .cut (L ⊕ R) (L ⊕ R)
      (Sum.elim (fun i => halfGame (left i))
        (fun j => subGames (addGames x (halfGame (right j))) (right j)))
      (Sum.elim (fun i => subGames (addGames x (halfGame (left i))) (left i))
        (fun j => halfGame (right j)))

def dyadicScale (x : PGame) : ℕ → PGame
  | 0 => x
  | n + 1 => halfGame (dyadicScale x n)

def natGame : ℕ → PGame
  | 0 => zeroGame
  | n + 1 => addGames (natGame n) oneGame

/-- Conway's omega-map at exponent 2^(-n). The next exponent has cut {0 | 2^(-n)}.
Powers of two suffice for the coinitial sequence of positive reciprocal scalars. -/
def omegaAtDyadic : ℕ → PGame
  | 0 => .cut ℕ PEmpty natGame PEmpty.elim
  | n + 1 => .cut ℕ ℕ natGame (dyadicScale (omegaAtDyadic n))

def logOmega : PGame :=
  .cut ℕ ℕ natGame omegaAtDyadic

def IsOmnificInteger (x : PGame) : Prop :=
  let cut := PGame.cut Unit Unit (fun _ => subGames x oneGame)
    (fun _ => addGames x oneGame)
  isNumber x ∧ gameLE x cut ∧ gameLE cut x

theorem main : IsOmnificInteger logOmega := by
  sorry

end OMA.S_mo_496393
