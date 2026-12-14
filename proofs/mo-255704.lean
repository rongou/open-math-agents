-- Upstream: statements/mo-255704.lean (declaration OMA.S_mo_255704.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_255704
import Mathlib

open OMA.S_mo_255704

theorem OMA.solution : type_of% @OMA.S_mo_255704.main := by
  intro H _ _ p hp
  refine ⟨fun n t v ht hv s => ?_, fun m c a ha s => ?_⟩
  · unfold upAtom
    by_cases hex : ∃ k : Fin n, s ∈ Set.Ico (t k.castSucc) (t k.succ)
    · obtain ⟨k0, hk0⟩ := hex
      rw [Finset.sum_eq_single k0]
      · rw [Set.indicator_of_mem hk0]
        by_contra hlt
        push_neg at hlt
        have h1 : 1 < ‖v k0‖ ^ p := Real.one_lt_rpow hlt (by linarith)
        have h2 : ‖v k0‖ ^ p ≤ ∑ k : Fin n, ‖v k‖ ^ p :=
          Finset.single_le_sum (f := fun k => ‖v k‖ ^ p)
            (fun k _ => Real.rpow_nonneg (norm_nonneg _) p) (Finset.mem_univ k0)
        linarith
      · intro j _ hj
        apply Set.indicator_of_notMem
        rintro ⟨hj1, hj2⟩
        rcases lt_or_gt_of_ne hj with h | h
        · have := ht.monotone (Fin.succ_le_castSucc_iff.2 h)
          linarith [hk0.1]
        · have := ht.monotone (Fin.succ_le_castSucc_iff.2 h)
          linarith [hk0.2]
      · intro h; exact absurd (Finset.mem_univ k0) h
    · rw [Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem (not_exists.1 hex k) _]
      simp
  · calc ‖∑ j : Fin m, c j • a j s‖ ≤ ∑ j : Fin m, ‖c j • a j s‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin m, ‖c j‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (ha j s)
