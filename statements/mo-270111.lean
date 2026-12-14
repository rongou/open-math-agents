import Mathlib

namespace OMA.S_mo_270111

open FirstOrder FirstOrder.Language Cardinal

universe u v w

/-- Categoricity in some uncountable cardinal, with a model of that cardinality. -/
def UncountablyCategorical {L : FirstOrder.Language.{u, v}} (T : L.Theory) : Prop :=
  ∃ κ : Cardinal.{w}, ℵ₀ < κ ∧
    (∃ N : T.ModelType.{u, v, w}, Cardinal.mk N = κ) ∧ κ.Categorical T

section

variable {L : FirstOrder.Language.{u, v}} {C : Type w} [L.Structure C]

/-- A monster bound gives saturation and strong homogeneity for sets smaller than the bound. -/
def IsMonster (L : FirstOrder.Language.{u, v}) (C : Type w) [L.Structure C]
    (κ : Cardinal.{w}) : Prop :=
  ℵ₀ < κ ∧ Cardinal.lift.{w} L.card < Cardinal.lift.{max u v} κ ∧
    (∀ (A : Set C), Cardinal.mk A < κ →
      ∀ p : Set (L[[A]].Formula (Fin 1)),
        (∀ s : Finset (L[[A]].Formula (Fin 1)), ↑s ⊆ p →
          ∃ x : C, ∀ φ ∈ s, φ.Realize (fun _ => x)) →
        ∃ x : C, ∀ φ ∈ p, φ.Realize (fun _ => x)) ∧
    (∀ (A : Set C), Cardinal.mk A < κ → ∀ f : A → C,
      (∀ φ : L.Formula A, φ.Realize Subtype.val ↔ φ.Realize f) →
      ∃ σ : C ≃[L] C, ∀ a : A, σ a.val = f a)

/-- Increasing finite subsequences of the same length have the same type over the base. -/
def IndiscernibleOver (A : Set C) {m : ℕ} (b : ℕ → Fin m → C) : Prop :=
  ∀ (k : ℕ) (i j : Fin k ↪o ℕ) (φ : L[[A]].Formula (Fin k × Fin m)),
    φ.Realize (fun t => b (i t.1) t.2) ↔ φ.Realize (fun t => b (j t.1) t.2)

/-- A definable set divides if some indiscernible sequence of its parameters gives
a finite family of instances with empty intersection. -/
def DividesOver (L : FirstOrder.Language.{u, v}) {C : Type w} [L.Structure C]
    (A : Set C) {n : ℕ} (X : Set (Fin n → C)) : Prop :=
  ∃ (m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)) (b : ℕ → Fin m → C),
    IndiscernibleOver (L := L) A b ∧
    X = {a | φ.Realize (Sum.elim a (b 0))} ∧
    ∃ s : Finset ℕ, ¬ ∃ a : Fin n → C, ∀ i ∈ s, φ.Realize (Sum.elim a (b i))

/-- A definable set forks if it is covered by finitely many dividing definable sets. -/
def ForksOver (L : FirstOrder.Language.{u, v}) {C : Type w} [L.Structure C]
    (A : Set C) {n : ℕ} (X : Set (Fin n → C)) : Prop :=
  ∃ (k : ℕ) (Y : Fin k → Set (Fin n → C)),
    (∀ i, DividesOver L A (Y i)) ∧ ∀ a ∈ X, ∃ i, a ∈ Y i

/-- Every finite tuple from the left set has nonforking type over the base
when parameters from the right set are included. -/
def IndependentOver (L : FirstOrder.Language.{u, v}) {C : Type w} [L.Structure C]
    (A B D : Set C) : Prop :=
  ∀ (n : ℕ) (a : Fin n → C), (∀ i, a i ∈ B) →
    ∀ X : Set (Fin n → C), (A ∪ D).Definable L X → a ∈ X → ¬ ForksOver L A X

/-- Algebraic closure in the ambient structure, in the real sorts. -/
def algebraicClosure (L : FirstOrder.Language.{u, v}) {C : Type w} [L.Structure C]
    (A : Set C) : Set C :=
  {x | ∃ X : Set C, A.Definable₁ L X ∧ X.Finite ∧ x ∈ X}

end

/--
Levon Haykazyan, Least model over a certain configuration.
Source: https://mathoverflow.net/questions/270111

Given elementary submodels M₀ ⊆ M₁, M₂ of a monster of a complete uncountably
categorical theory, if M₁ and M₂ are nonforking-independent over M₀, then the
algebraic closure of their union, with its induced structure, is a model of
the theory.

The sentence beginning *Question* supplies the conventions. Models inside the
monster are elementary substructures, small relative to a common saturation
and strong homogeneity bound above both ℵ₀ and the size of the language.
The independence symbol denotes forking independence. Juxtaposition M₁M₂ denotes set union, and acl uses finite
parameter-definable sets in the real sorts. Being a model means satisfying the
same theory in the induced structure. Uncountable categoricity means existence
and uniqueness up to isomorphism at some uncountable cardinal. The two sorts
in the answer can be represented in Mathlib by unary sort predicates on a
disjoint union, with function graphs restricted to their indicated sorts.

Not stated here: The opening paragraph asks generally about least models in
possibly nonsaturated ambient models. The theorem states the precise question
in the second paragraph.

The author's counterexample uses two independent extensions of an infinite
base model. A sum of vectors from the two extensions belongs to the algebraic
closure, and independent translations of the fibre above that sum give every
point there an infinite orbit over the two models. The algebraic closure
therefore lacks a witness to surjectivity of the projection.
https://mathoverflow.net/a/270239

As a finite check of its fibre construction, in dimensions 3, 4 and 5 over
𝔽₂ I used two planes meeting in a line. I checked that a sum of one vector
from each plane can lie outside both, and that translations on the mixed
fibre preserve the projection and the action and fix both finite
substructures pointwise. The mixed fibre had orbit sizes 8, 16 and 32,
respectively, equal to the full fibre sizes. This checks the translation calculation used in the
infinite example.

I also checked the equal-model case against the conclusion. A finite set
definable over an elementary submodel has all its elements in that submodel
by elementarity with the exact number of solutions. Thus the closure of
M₁ ∪ M₁ has carrier M₁, as required.
-/
theorem main :
    ∀ (L : FirstOrder.Language.{u, v}) (T : L.Theory),
      T.IsComplete → UncountablyCategorical.{u, v, w} T →
      ∀ (C : T.ModelType.{u, v, w}) (κ : Cardinal.{w}), IsMonster L C κ →
        ∀ (M₀ M₁ M₂ : L.ElementarySubstructure C),
          Cardinal.mk M₁ < κ → Cardinal.mk M₂ < κ → M₀ ≤ M₁ → M₀ ≤ M₂ →
          IndependentOver L (M₀ : Set C) (M₁ : Set C) (M₂ : Set C) →
          ∃ S : L.Substructure C,
            (S : Set C) = algebraicClosure L ((M₁ : Set C) ∪ (M₂ : Set C)) ∧ S ⊨ T := by
  sorry

end OMA.S_mo_270111
