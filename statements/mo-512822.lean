import Mathlib.Topology.Constructions
import Mathlib.Data.Set.Finite.Basic

/-!
# Continuity of maps on `[ℕ]^∞` induced by initial-segment-preserving maps on `[ℕ]^{<∞}`

Source: https://mathoverflow.net/questions/512822 (question body).

The question considers a map `α : [ℕ]^{<∞} → [ℕ]^{<∞}` that preserves initial segments
(`x ⊑ y → α x ⊑ α y`) and induces a total map `f : [ℕ]^∞ → [ℕ]^∞` by `f(X) = ⋃ {α(x) | x ⊑ X}`,
and notes that `f` is continuous in the standard (Cantor/metric) topology on `[ℕ]^∞`.

This formalization models `[ℕ]^{<∞}` as `Finset ℕ` and `[ℕ]^∞` as
`InfSub := {X : ℕ → Bool // {n : ℕ | X n = true}.Infinite}` with the subtype topology inherited
from the product (Cantor) topology on `ℕ → Bool` (where `Bool` has the discrete topology), and
states that the induced map `f : InfSub → InfSub` is continuous.

Credit: @yhay81

Not stated here: the open question on whether the order quasi-open (OQO) property is upward
absolute for monotone `f`.
-/

namespace OMA.S_mo_512822

/-- Finite subset `x` is an initial segment of finite subset `y` (`x ⊑ y`). -/
def IsInitSeg (x y : Finset ℕ) : Prop :=
  x ⊆ y ∧ ∀ a ∈ x, ∀ b ∈ y, b < a → b ∈ x

/-- Finite subset `x` is an initial segment of `X : ℕ → Bool` (`x ⊑ X`). -/
def IsInitSegOf (x : Finset ℕ) (X : ℕ → Bool) : Prop :=
  (∀ a ∈ x, X a = true) ∧ ∀ a ∈ x, ∀ b : ℕ, X b = true → b < a → b ∈ x

/-- The space `[ℕ]^∞` of infinite subsets of `ℕ`, represented as indicator functions `ℕ → Bool`
with the subtype topology from the product (Cantor) topology on `ℕ → Bool`. -/
abbrev InfSub : Type :=
  {X : ℕ → Bool // {n : ℕ | X n = true}.Infinite}

open scoped Classical in
/-- The union `⋃ {α(x) | x ⊑ X}` represented as an indicator function `ℕ → Bool`. -/
noncomputable def inducedIndicator (α : Finset ℕ → Finset ℕ) (X : ℕ → Bool) : ℕ → Bool :=
  fun n => decide (∃ x : Finset ℕ, IsInitSegOf x X ∧ n ∈ α x)

/-- Any initial-segment-preserving map `α : Finset ℕ → Finset ℕ` whose union
`f(X) = ⋃ {α(x) | x ⊑ X}` is infinite for every `X ∈ [ℕ]^∞` induces a continuous map
`[ℕ]^∞ → [ℕ]^∞`. -/
theorem main :
    ∀ (α : Finset ℕ → Finset ℕ),
      (∀ x y : Finset ℕ, IsInitSeg x y → IsInitSeg (α x) (α y)) →
      ∀ (hinf : ∀ X : InfSub, {n : ℕ | inducedIndicator α X.1 n = true}.Infinite),
        Continuous (fun X : InfSub => (⟨inducedIndicator α X.1, hinf X⟩ : InfSub)) := by
  sorry

end OMA.S_mo_512822
