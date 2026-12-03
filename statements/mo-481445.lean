import Mathlib

/-! Maximally unexpected binary time series
https://mathoverflow.net/questions/481445
-/
namespace OMA.S_mo_481445

theorem main : ∀ p : List Bool → Bool, ∃ s : ℕ → Bool,
    (∀ n, s n = !p (List.ofFn (fun i : Fin n => s i))) ∧
    (Computable p → Computable s) := by sorry

end OMA.S_mo_481445
