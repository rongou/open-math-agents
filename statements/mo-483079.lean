import Mathlib.Data.Fin.VecNotation
import Mathlib.ModelTheory.Semantics

/-!
# A four-quantifier formulation of choice over ZF

Source: https://mathoverflow.net/questions/483079
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The sentence uses the pure membership language with logical equality.
Equivalence over ZF is stated by satisfaction in all first-order
models of the axioms, including separation and replacement with
parameters. Choice is expressed by transversals of disjoint families
of nonempty sets.
-/

namespace OMA.S_mo_483079

open FirstOrder

/-- The pure membership language. -/
def SetLanguage : Language := ⟨fun _ => Empty, fun n => PLift (n = 2)⟩

/-- Membership as interpreted by the model. -/
def mem {M : Type} [SetLanguage.Structure M] (x y : M) : Prop :=
  Language.Structure.RelMap (L := SetLanguage) ⟨rfl⟩ ![x, y]

/-- Satisfaction of ZF with its first-order axiom schemes. -/
structure IsZFModel (M : Type) [SetLanguage.Structure M] : Prop where
  extensionality : ∀ a b : M, (∀ x, mem x a ↔ mem x b) → a = b
  empty : ∃ a : M, ∀ x, ¬ mem x a
  pairing : ∀ a b : M, ∃ c : M, ∀ x, mem x c ↔ x = a ∨ x = b
  union : ∀ a : M, ∃ b : M, ∀ x, mem x b ↔ ∃ y, mem y a ∧ mem x y
  power : ∀ a : M, ∃ b : M, ∀ x, mem x b ↔ ∀ y, mem y x → mem y a
  infinity : ∃ a : M, (∃ e, mem e a ∧ ∀ x, ¬ mem x e) ∧
    ∀ x, mem x a → ∃ y, mem y a ∧ ∀ z, mem z y ↔ mem z x ∨ z = x
  foundation : ∀ a : M, (∃ x, mem x a) →
    ∃ x, mem x a ∧ ∀ y, mem y x → ¬ mem y a
  separation : ∀ (n : ℕ) (φ : SetLanguage.Formula (Fin n ⊕ Unit))
    (p : Fin n → M) (a : M), ∃ b : M, ∀ x : M,
      mem x b ↔ mem x a ∧ φ.Realize (Sum.elim p (fun _ => x))
  replacement : ∀ (n : ℕ) (φ : SetLanguage.Formula (Fin n ⊕ Fin 2))
    (p : Fin n → M) (a : M),
      (∀ x : M, mem x a → ∃! y : M, φ.Realize (Sum.elim p ![x, y])) →
      ∃ b : M, ∀ y : M,
        mem y b ↔ ∃ x : M, mem x a ∧ φ.Realize (Sum.elim p ![x, y])

/-- Every disjoint family of nonempty sets has a transversal. -/
def SatisfiesChoice (M : Type) [SetLanguage.Structure M] : Prop :=
  ∀ a : M, (∀ x, mem x a → ∃ y, mem y x) →
    (∀ x y, mem x a → mem y a → x ≠ y → ∀ z, mem z x → ¬ mem z y) →
    ∃ b : M, ∀ x, mem x a → ∃! y, mem y x ∧ mem y b

/-- Count quantifier occurrences in the primitive formula syntax. -/
def quantifiers {α : Type} : {n : ℕ} → SetLanguage.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => quantifiers φ + quantifiers ψ
  | _, .all φ => quantifiers φ + 1

theorem main :
    ∃ φ : SetLanguage.Sentence, quantifiers φ ≤ 4 ∧
      ∀ (M : Type) [SetLanguage.Structure M], IsZFModel M →
        (φ.Realize M ↔ SatisfiesChoice M) := by
  sorry

end OMA.S_mo_483079
