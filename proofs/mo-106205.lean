import OMAStatements.S_mo_106205
import Mathlib

namespace OMA.S_mo_106205
open Filter

private def Cstar : Set (Set ℕ) := {A | ∃ f : ℕ → Set ℕ, f 0 = A ∧ ∀ n, phi (f n) (f (n+1))}

private theorem evalPhi (U : Ultrafilter ℕ) (hU : ∀ k : ℕ, ({k} : Set ℕ) ∉ U)
    {A B : Set ℕ} (h : phi A B) : action U A = B := by
  have hle : (U : Filter ℕ) ≤ cofinite := by
    apply le_cofinite_iff_compl_singleton_mem.mpr
    intro k
    exact U.compl_mem_iff_notMem.mpr (hU k)
  ext j
  obtain ⟨N, hN⟩ := h j
  have ht : Set.Ici N ∈ (U : Filter ℕ) := hle (by simp [Filter.mem_cofinite])
  change ({i | Nat.pair i j ∈ A} ∈ (U : Filter ℕ)) ↔ j ∈ B
  by_cases hj : j ∈ B
  · exact iff_of_true (mem_of_superset ht (fun i hi => (hN i hi).mpr hj)) hj
  · refine iff_of_false (fun hm => ?_) hj
    obtain ⟨i, hi, hi'⟩ := Filter.nonempty_of_mem (inter_mem ht hm)
    exact hj ((hN i hi).mp hi')

end OMA.S_mo_106205

open OMA.S_mo_106205 in
theorem OMA.solution : type_of% @OMA.S_mo_106205.main := by
  refine ⟨Cstar, ?_, ?_⟩
  · intro k
    refine ⟨fun n => if n = 0 then {k} else ∅, by simp, ?_⟩
    intro n j
    refine ⟨(Nat.unpair k).1 + 1, ?_⟩
    intro i hi
    simp only [Nat.succ_ne_zero, if_false, Set.mem_empty_iff_false, iff_false]
    split_ifs with h
    · intro he
      change Nat.pair i j = k at he
      subst k
      simp at hi
    · simp
  · intro U hU
    constructor
    · apply Set.Subset.antisymm
      · rintro _ ⟨A, ⟨f, rfl, hf⟩, rfl⟩
        exact ⟨fun n => f (n+1), (evalPhi U hU (hf 0)).symm, fun n => hf (n+1)⟩
      · rintro A ⟨f, rfl, hf⟩
        let P : Set ℕ := {k | (Nat.unpair k).2 ∈ f 0}
        have hP : phi P (f 0) := by
          intro j
          exact ⟨0, fun i _ => by simp [P]⟩
        refine ⟨P, ⟨Nat.rec P (fun n _ => f n), rfl, ?_⟩, evalPhi U hU hP⟩
        intro n
        cases n with
        | zero => exact hP
        | succ n => exact hf n
    · rintro A ⟨f, rfl, hf⟩ B _
      constructor
      · rintro rfl
        rw [evalPhi U hU (hf 0)]
        exact hf 0
      · exact evalPhi U hU
