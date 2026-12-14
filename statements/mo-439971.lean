import Mathlib.Order.Filter.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Countable

/-!
# Mathias Forcing Relative to Any Filter is σ-Centered and ccc

Source: https://mathoverflow.net/questions/439971 (question body).
The question defines Mathias forcing `𝕄(F)` relative to a filter `F` on `ℕ` as pairs `(s, X)`
with `s` a finite subset of `ℕ`, `X ∈ F`, and every element of `X` strictly greater than every
element of `s`, ordered by `(s, X) ≤ (t, Y) ↔ t ⊆ s ∧ X ⊆ Y ∧ (s \ t : Set ℕ) ⊆ Y`, and states
that `𝕄(F)` is σ-centered and hence satisfies the countable chain condition (ccc) regardless of
the choice of filter `F`.

Conventions: a filter on `ℕ` is `F : Filter ℕ`. The condition `min X > max s` is written
`∀ a ∈ s, ∀ b ∈ X, a < b`. A poset is σ-centered if it is covered by a countable family of
centered sets (every finite subset of a piece has a common lower bound), and satisfies the ccc
if every pairwise incompatible subset is countable.

Credit: @yhay81

Not stated here: the main questions comparing Mathias forcing notions for different filters
`F ⊆ G`.
-/

namespace OMA.S_mo_439971

/-- Conditions in Mathias forcing `𝕄(F)` relative to a filter `F` on `ℕ`. -/
structure Mathias (F : Filter ℕ) where
  stem : Finset ℕ
  reservoir : Set ℕ
  mem_filter : reservoir ∈ F
  above : ∀ a ∈ stem, ∀ b ∈ reservoir, a < b

/-- The Mathias forcing order: `(s, X) ≤ (t, Y)` iff `t ⊆ s`, `X ⊆ Y`, and `s \ t ⊆ Y`. -/
def mathiasLe {F : Filter ℕ} (p q : Mathias F) : Prop :=
  q.stem ⊆ p.stem ∧ p.reservoir ⊆ q.reservoir ∧ ∀ a ∈ p.stem, a ∉ q.stem → a ∈ q.reservoir

/-- For any filter `F` on `ℕ`, Mathias forcing `𝕄(F)` is σ-centered and satisfies the
countable chain condition (ccc). -/
theorem main :
    ∀ (F : Filter ℕ),
      (∃ (ι : Type) (_ : Countable ι) (C : ι → Set (Mathias F)),
        (∀ p : Mathias F, ∃ i : ι, p ∈ C i) ∧
        ∀ i : ι, ∀ A : Finset (Mathias F), (∀ p ∈ A, p ∈ C i) →
          ∃ q : Mathias F, ∀ p ∈ A, mathiasLe q p) ∧
      (∀ S : Set (Mathias F),
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ ∃ r : Mathias F, mathiasLe r p ∧ mathiasLe r q) →
          S.Countable) := by
  sorry

end OMA.S_mo_439971
