import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.Tuple.Sort

/-! # Computing sums with linear conditions quickly (sorting & prefix-sum reduction for F(γ₀, 0))
Source: https://mathoverflow.net/questions/437865
Credit: @yhay81

MO 437865 defines `F(γ₀, γ₁) = ∑_{β_n ≤ γ₀ + γ₁ n} f(n)` and notes that the
special case `F(γ₀, 0)` can be answered in `O(1)` time after initial sorting and
prefix sums.

We formalize the two algebraic ingredients behind this reduction:
1. Prefix-sum range identity: for any `f : ℕ → ℂ` and `l ≤ r`,
   `∑ i ∈ Finset.Ico l r, f i = (∑ i ∈ Finset.range r, f i) - (∑ i ∈ Finset.range l, f i)`.
2. Sorting reduction for `F(γ₀, 0)`: for any `N : ℕ`, `f : Fin N → ℂ`, and
   `β : Fin N → ℝ`, there exists a permutation `σ : Equiv.Perm (Fin N)` with
   `Monotone (β ∘ σ)` such that for every threshold `γ₀ : ℝ`, there exists
   `k : ℕ` with `k ≤ N` satisfying
   `(∀ j : Fin N, β (σ j) ≤ γ₀ ↔ (j : ℕ) < k)` and
   `∑ i ∈ Finset.univ.filter (fun i => β i ≤ γ₀), f i = ∑ j ∈ Finset.univ.filter (fun j : Fin N => (j : ℕ) < k), f (σ j)`.
-/
namespace OMA.S_mo_437865

theorem main :
    (∀ (f : ℕ → ℂ) (l r : ℕ), l ≤ r →
      ∑ i ∈ Finset.Ico l r, f i =
        (∑ i ∈ Finset.range r, f i) - (∑ i ∈ Finset.range l, f i)) ∧
    (∀ (N : ℕ) (f : Fin N → ℂ) (β : Fin N → ℝ),
      ∃ σ : Equiv.Perm (Fin N),
        Monotone (β ∘ σ) ∧
        ∀ γ₀ : ℝ, ∃ k : ℕ, k ≤ N ∧
          (∀ j : Fin N, β (σ j) ≤ γ₀ ↔ (j : ℕ) < k) ∧
          ∑ i ∈ Finset.univ.filter (fun i : Fin N => β i ≤ γ₀), f i =
            ∑ j ∈ Finset.univ.filter (fun j : Fin N => (j : ℕ) < k), f (σ j)) := by
  sorry

end OMA.S_mo_437865
