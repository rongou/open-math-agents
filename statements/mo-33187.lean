import Mathlib

/-!
  # Curious proposition in Les schémas de modules de courbes elliptiques
  Source: https://mathoverflow.net/questions/33187

  A closed polygon-type stratum containing a generic point also contains
  every specialization of that point.
-/
namespace OMA.S_mo_33187

theorem main :
    ∀ (S : Type*) [TopologicalSpace S] (η s : S) (fiber : S → ℕ)
      (singular : Set S) (strata : ℕ → Set S),
      η ≠ s →
      s ∈ closure ({η} : Set S) →
      η ∈ singular →
      s ∈ singular →
      (∀ n, IsClosed (strata n)) →
      (∀ n m, n ≠ m → Disjoint (strata n) (strata m)) →
      (∀ x, x ∈ singular ↔ ∃ n, 1 ≤ n ∧ x ∈ strata n) →
      (∀ x n, x ∈ strata n → fiber x = n) →
      fiber η = 1 →
      fiber s = 2 →
      False := by
  sorry

end OMA.S_mo_33187