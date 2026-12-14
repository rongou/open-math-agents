import OMAStatements.S_arxiv_2104_11686
import Mathlib

open MeasureTheory Set intervalIntegral Filter OMA.S_arxiv_2104_11686 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11686.main := by
  intro σ hσ hfin p z hp hz
  set F := (hfin z).toFinset with hF
  have memF : ∀ j, j ∈ F ↔ σ j < z := fun j => by simp [F]
  have hL : (∑' j, (max (z - σ j) 0) ^ p) = ∑ j ∈ F, (z - σ j) ^ p := by
    rw [tsum_eq_sum (s := F)]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [max_eq_left (by have := (memF j).1 hj; linarith)]
    · intro j hj
      rw [memF, not_lt] at hj
      rw [max_eq_right (by linarith), Real.zero_rpow hp.ne']
  have hg : IntervalIntegrable (fun t => (z - t) ^ (p - 1)) volume 0 z := by
    have := (intervalIntegral.intervalIntegrable_rpow' (r := p - 1) (by linarith)
      (a := z) (b := 0)).comp_sub_left z
    simpa using this
  have hcount : EqOn (fun t => (z - t) ^ (p - 1) * spectralCount σ t)
      (fun t => ∑ j ∈ F, Set.indicator (Ioi (σ j)) (fun t => (z - t) ^ (p - 1)) t)
      (Set.uIcc 0 z) := by
    intro t ht
    rw [Set.uIcc_of_le hz.le] at ht
    simp only
    unfold spectralCount
    rw [tsum_eq_sum (s := F), Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro j _
      simp only [Set.indicator_apply, Set.mem_Ioi]
      split_ifs <;> ring
    · intro j hj
      rw [memF, not_lt] at hj
      rw [if_neg (by linarith [ht.2])]
  rw [integral_congr hcount, intervalIntegral.integral_finset_sum, hL, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := (memF j).1 hj
    rw [integral_of_le hz.le, setIntegral_indicator measurableSet_Ioi]
    have hI : Ioc 0 z ∩ Ioi (σ j) = Ioc (σ j) z := by
      ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]; constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨lt_of_le_of_lt (hσ j) h1, h2⟩, h1⟩
    have hsub := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (p - 1)) z
      (a := σ j) (b := z)
    simp only [sub_self] at hsub
    rw [hI, ← integral_of_le hj'.le, hsub, integral_rpow (Or.inl (by linarith)),
      show p - 1 + 1 = p by ring, Real.zero_rpow hp.ne', sub_zero]
    field_simp
  · intro j _
    exact hg.mono_fun ((hg.def'.aestronglyMeasurable).indicator measurableSet_Ioi)
      (Eventually.of_forall fun t => norm_indicator_le_norm_self _ _)
