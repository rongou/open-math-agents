import Mathlib.Data.Finset.Basic

/-!
# Preorder, common refinements, and σ-linkedness of the string-noise forcing poset

Source: https://mathoverflow.net/questions/435381 (question body)

The question defines a forcing notion whose conditions are pairs `(p, Σ)` where `p` is a
finite partial map `ω^{<ω}_{≠∅} ⇀ ω^{<ω}_{≠∅}` and `Σ` is a total map extending `p`,
ordered by `(p, Σ) ≤ (q, Π)` iff `q ⊆ p` and for every nonempty finite string `σ` there
exist (possibly empty) strings `η, θ` with `Σ(σ) = η ++ Π(σ ++ η) ++ θ`. The question
observes that any two conditions with the same stem `p` have a common refinement.

We formalize this forcing poset and prove:
1. The forcing relation `le` is reflexive and transitive (a preorder).
2. Any two conditions `c₁, c₂` with the same stem `c₁.stem = c₂.stem` have a common
   refinement `c` (`le c c₁ ∧ le c c₂`) with the same stem `c.stem = c₁.stem`.
3. Consequently, the forcing poset is σ-linked: there exists a map `f : Cond → ℕ` such
   that any two conditions in the same fiber `f c₁ = f c₂` are compatible.

Conventions: `NonemptyStr` is `{ l : List ℕ // l ≠ [] }`, and a finite partial map is
represented by its finite graph `stem : Finset (NonemptyStr × NonemptyStr)` (single-valued
because `ext` extends it).

Credit: @yhay81

Not stated: whether this forcing notion is equivalent to a version of Hechler forcing.
-/

namespace OMA.S_mo_435381

/-- Nonempty finite strings of natural numbers. -/
abbrev NonemptyStr : Type := { l : List ℕ // l ≠ [] }

/-- A condition `(p, Σ)` in the string-noise forcing poset. -/
structure Cond : Type where
  stem : Finset (NonemptyStr × NonemptyStr)
  ext : NonemptyStr → NonemptyStr
  extends_stem : ∀ a b : NonemptyStr, (a, b) ∈ stem → ext a = b

/-- The forcing order `(p, Σ) ≤ (q, Π)` (`c₁` refines `c₂`). -/
def le (c₁ c₂ : Cond) : Prop :=
  c₂.stem ⊆ c₁.stem ∧
  ∀ σ : NonemptyStr, ∃ η θ : List ℕ,
    (c₁.ext σ).1 = η ++ (c₂.ext ⟨σ.1 ++ η, by simp [σ.2]⟩).1 ++ θ

theorem main :
    (∀ c : Cond, le c c) ∧
    (∀ c₁ c₂ c₃ : Cond, le c₁ c₂ → le c₂ c₃ → le c₁ c₃) ∧
    (∀ c₁ c₂ : Cond, c₁.stem = c₂.stem →
      ∃ c : Cond, c.stem = c₁.stem ∧ le c c₁ ∧ le c c₂) ∧
    (∃ f : Cond → ℕ, ∀ c₁ c₂ : Cond, f c₁ = f c₂ → ∃ c : Cond, le c c₁ ∧ le c c₂) := by
  sorry

end OMA.S_mo_435381
