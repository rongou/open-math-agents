import Mathlib
/-! # Is it possible to characterize the contractible subsets of Euclidean space?
https://mathoverflow.net/questions/432455

A geometric characterization invariant under homeomorphisms: retracts of star-shaped subsets in one more dimension.
-/
namespace OMA.S_mo_432455
abbrev E (n : ℕ) := Fin n → ℝ
theorem main : ∀ (n : ℕ) (S : Set (E n)), ContractibleSpace S ↔
  ∃ (T : Set (ℝ × E n)) (c : ℝ × E n), c ∈ T ∧ StarConvex ℝ c T ∧
    ∃ (i : C(S,T)) (r : C(T,S)), Function.LeftInverse r i := by sorry
end OMA.S_mo_432455
