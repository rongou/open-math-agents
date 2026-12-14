import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! # Fine and acyclic sheaves on locales (measurable-set site)
Source: https://mathoverflow.net/questions/76167
Credit: @yhay81

On the site of measurable subsets of a measurable space `(X, Σ)`, every
measurable subset `A ∈ Σ` has a measurable complement `Aᶜ ∈ Σ`. Consequently:
1. (Flasqueness / splitting) For any measurable space `Y`, measurable functions
   `X → Y` correspond bijectively to pairs of measurable functions on `A` and
   `Aᶜ`; in particular, given any basepoint `y₀ : Y`, every measurable function
   `f : A → Y` extends to a measurable function `g : X → Y` agreeing with `f`
   on `A` and equal to `y₀` on `Aᶜ`.
2. (Fineness / measurable partition of unity) Every countable family of
   measurable sets `U : ℕ → Set X` admits a pairwise disjoint measurable
   refinement `V : ℕ → Set X` with `V n ⊆ U n` and `⋃ n, V n = ⋃ n, U n`,
   so every `x ∈ ⋃ n, U n` belongs to a unique `V n` (giving a measurable
   partition of unity subordinate to `{U n}`).
-/
namespace OMA.S_mo_76167

theorem main :
    ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y],
      (∀ (A : Set X), MeasurableSet A →
        ∀ (f₁ : A → Y) (f₂ : (Aᶜ : Set X) → Y),
          Measurable f₁ → Measurable f₂ →
          ∃! g : X → Y, Measurable g ∧
            (∀ x : A, g x.1 = f₁ x) ∧ (∀ x : (Aᶜ : Set X), g x.1 = f₂ x)) ∧
      (∀ (A : Set X), MeasurableSet A → ∀ (y₀ : Y) (f : A → Y),
        Measurable f →
        ∃ g : X → Y, Measurable g ∧ (∀ x : A, g x.1 = f x) ∧ (∀ x ∉ A, g x = y₀)) ∧
      (∀ (U : ℕ → Set X), (∀ n, MeasurableSet (U n)) →
        ∃ V : ℕ → Set X,
          (∀ n, MeasurableSet (V n)) ∧
          (∀ n, V n ⊆ U n) ∧
          Pairwise (Function.onFun Disjoint V) ∧
          (⋃ n, V n) = (⋃ n, U n)) := by
  sorry

end OMA.S_mo_76167
