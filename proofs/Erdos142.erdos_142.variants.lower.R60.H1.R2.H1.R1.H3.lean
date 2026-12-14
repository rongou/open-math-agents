import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1
open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1.H3 := by
  classical
  intro N q _ c
  let fibre := fun j : Fin q => (Icc 1 N).filter (fun n => c n = j)
  obtain ⟨j, _, hj⟩ := univ.exists_max_image (fun j => (fibre j).card)
    ⟨c 1, mem_univ _⟩
  refine ⟨j, fibre j, filter_subset _ _, fun n hn => (mem_filter.mp hn).2, ?_⟩
  have hlt (n : ℕ) (hn : n ∈ fibre j) : n < 4 * N + 1 := by
    have := (mem_Icc.mp (mem_filter.mp hn).1).2
    omega
  rw [card_image_of_injOn]
  · calc
      N = ∑ i : Fin q, (fibre i).card := by
        simpa [fibre, Nat.card_Icc] using
          (sum_card_fiberwise_eq_card_filter (Icc 1 N) univ c).symm
      _ ≤ ∑ _i : Fin q, (fibre j).card := sum_le_sum hj
      _ = q * (fibre j).card := by simp
  · intro a ha b hb hab
    simpa only [ZMod.val_natCast_of_lt (hlt a ha), ZMod.val_natCast_of_lt (hlt b hb)] using
      congrArg ZMod.val hab
