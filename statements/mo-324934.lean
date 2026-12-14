import Mathlib.Topology.MetricSpace.Polish

/-!
# Implications between countable sets, universal Q-sets, strong Q-sets, and Q-sets

Source: https://mathoverflow.net/questions/324934 (question body).

For a subset `X ⊆ ℝ`, the question defines:
* `X` is a `Q`-set if every subset `A ⊆ X` is of the form `C ∩ X` for a `σ`-compact set `C ⊆ ℝ`;
* `X` is a strong `Q`-set if for every Polish subspace `P ⊆ ℝ` and every `A ⊆ X ∩ P`, there is a
  `σ`-compact set `C ⊆ P` with `C ∩ X = A`;
* `X` is a universal `Q`-set if for every continuous injection `f : P → ℝ` from a Polish space `P`
  and every `A ⊆ f⁻¹(X)`, there is a `σ`-compact set `C ⊆ P` with `C ∩ f⁻¹(X) = A`.

The question states the chain of implications:
`countable → universal Q-set → strong Q-set → Q-set`.

This formalization defines `IsSigmaCompact`, `QSet`, `StrongQSet`, and `UniversalQSet` directly
from these definitions and states all three implications for every `X : Set ℝ`.

Credit: @yhay81

Not stated here: the open questions and cardinal-characteristic inequalities involving `q₀`, `b`,
`p`, and `non(N)`.
-/

namespace OMA.S_mo_324934

/-- A subset `C` of a topological space `P` is `σ`-compact if it is a countable union of compact
subsets. -/
def IsSigmaCompact {P : Type} [TopologicalSpace P] (C : Set P) : Prop :=
  ∃ K : ℕ → Set P, (∀ n, IsCompact (K n)) ∧ C = ⋃ n, K n

/-- A subset `X ⊆ ℝ` is a `Q`-set if every subset of `X` is the intersection of `X` with a
`σ`-compact subset of `ℝ`. -/
def QSet (X : Set ℝ) : Prop :=
  ∀ A ⊆ X, ∃ C : Set ℝ, IsSigmaCompact C ∧ C ∩ X = A

/-- A subset `X ⊆ ℝ` is a strong `Q`-set if for every Polish subspace `P ⊆ ℝ`, every subset of
`Subtype.val ⁻¹' X` is the intersection of `Subtype.val ⁻¹' X` with a `σ`-compact subset of `P`. -/
def StrongQSet (X : Set ℝ) : Prop :=
  ∀ (P : Set ℝ), PolishSpace P →
    ∀ A ⊆ (Subtype.val ⁻¹' X : Set P),
      ∃ C : Set P, IsSigmaCompact C ∧ C ∩ (Subtype.val ⁻¹' X : Set P) = A

/-- A subset `X ⊆ ℝ` is a universal `Q`-set if for every Polish space `P` and every continuous
injection `f : P → ℝ`, every subset of `f ⁻¹' X` is the intersection of `f ⁻¹' X` with a
`σ`-compact subset of `P`. -/
def UniversalQSet (X : Set ℝ) : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [PolishSpace P] (f : P → ℝ),
    Continuous f → Function.Injective f →
    ∀ A ⊆ f ⁻¹' X, ∃ C : Set P, IsSigmaCompact C ∧ C ∩ f ⁻¹' X = A

/-- For every subset `X ⊆ ℝ`: countable implies universal `Q`-set, universal `Q`-set implies
strong `Q`-set, and strong `Q`-set implies `Q`-set. -/
theorem main :
    ∀ X : Set ℝ,
      (X.Countable → UniversalQSet X) ∧
      (UniversalQSet X → StrongQSet X) ∧
      (StrongQSet X → QSet X) := by
  sorry

end OMA.S_mo_324934
