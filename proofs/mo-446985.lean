import OMAStatements.S_mo_446985
import Mathlib

namespace OMA.W250

open OMA.S_mo_446985

theorem run_add (ord c : List ℕ) (a b : ℕ) :
    run ord c (a + b) = (run ord c a).bind (fun d => run ord d b) := by
  induction b with
  | zero => simp [run]
  | succ b ih =>
    rw [← Nat.add_assoc, run, ih, Option.bind_assoc]
    rfl

theorem pmm_of_cycle (ord c : List ℕ) (p : ℕ) (hp : 0 < p) (hc : run ord c p = some c)
    (hs : ∀ t, t < p → (run ord c t).isSome) : IsPMM ord c := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < p
    · exact hs t ht
    · have : t = p + (t - p) := by omega
      rw [this, run_add, hc]
      exact ih _ (by omega)

end OMA.W250

theorem OMA.solution : type_of% @OMA.S_mo_446985.main := by
  intro M hM
  simp only [Finset.mem_insert, Finset.mem_singleton] at hM
  rcases hM with rfl | rfl | rfl | rfl
  · refine ⟨[1, 2], [0, 2], List.Perm.refl _, rfl, ?_⟩
    exact OMA.W250.pmm_of_cycle _ _ 2 (by norm_num) (by decide) (by decide)
  · refine ⟨[1, 2, 3, 4], [0, 0, 1, 4], by decide, rfl, ?_⟩
    exact OMA.W250.pmm_of_cycle _ _ 6 (by norm_num) (by decide) (by decide)
  · refine ⟨[1, 4, 3, 2, 6, 5], [0, 2, 2, 0, 6, 1], by decide, rfl, ?_⟩
    exact OMA.W250.pmm_of_cycle _ _ 8 (by norm_num) (by decide) (by decide)
  · refine ⟨[1, 6, 3, 4, 5, 2, 7, 8], [0, 2, 2, 4, 2, 2, 0, 6], by decide, rfl, ?_⟩
    exact OMA.W250.pmm_of_cycle _ _ 12 (by norm_num) (by decide) (by decide)
