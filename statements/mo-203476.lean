import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
MathOverflow 203476. Exact reduction from bipartite uniquely restricted
matching in its peeling formulation to hitting all critical sets.

Take any bipartite incidence matrix R, padded by two zero rows and two
zero columns. Turn each side into a clique, leaving cross edges unchanged.
A subset is given by its two parts X,Y. An outside vertex on the first
side sees exactly |X| vertices on its side plus its cross neighbours in Y.
-/
namespace OMA.S_mo_203476

variable {A B : Type}

def one (R : A → B → Prop) (X : Finset A) (b : B) : Prop :=
  ∃ a ∈ X, R a b ∧ ∀ z ∈ X, R z b → z = a

def peel (R : A → B → Prop) (U : Finset A) : Prop :=
  ∀ X ⊆ U, X.Nonempty → ∃ b, one R X b

def padded (R : A → B → Prop) : Prop :=
  ∃ a a' : A, a ≠ a' ∧ (∀ b, ¬ R a b) ∧ (∀ b, ¬ R a' b)

def seesOne (R : A → B → Prop) (X : Finset A) (Y : Finset B) (a : A) : Prop :=
  (X.card = 1 ∧ ∀ b ∈ Y, ¬ R a b) ∨ (X = ∅ ∧ one (flip R) Y a)

def critical (R : A → B → Prop) (X : Finset A) (Y : Finset B) : Prop :=
  (X.Nonempty ∨ Y.Nonempty) ∧ (∀ a ∉ X, ¬ seesOne R X Y a) ∧
  (∀ b ∉ Y, ¬ seesOne (flip R) Y X b)

def cover (R : A → B → Prop) (S : Finset A) (T : Finset B) : Prop :=
  ∀ X Y, critical R X Y → (∃ a ∈ X, a ∈ S) ∨ (∃ b ∈ Y, b ∈ T)

theorem main :
    ∀ (A B : Type) [Fintype A] [Fintype B] (R : A → B → Prop),
    padded R → padded (flip R) → ∀ k : Nat,
    (∃ S T, cover R S T ∧ S.card + T.card + k + 2 ≤ Fintype.card A + Fintype.card B) ↔
    ((∃ U, peel R U ∧ k ≤ U.card) ∨ (∃ W, peel (flip R) W ∧ k ≤ W.card)) := by sorry

end OMA.S_mo_203476
