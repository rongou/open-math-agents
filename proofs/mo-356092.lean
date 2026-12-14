import OMAStatements.S_mo_356092

open OMA.S_mo_356092

theorem OMA.solution : type_of% @OMA.S_mo_356092.main := by
  classical
  intro ι s w hw hpos
  refine ⟨?_, ?_⟩
  · intro f B h
    have key : ∃ i ∈ s, 0 < w i ∧ f i ≤ B := by
      by_contra hc
      push_neg at hc
      have hex : ∃ i ∈ s, 0 < w i := by
        by_contra hn
        push_neg at hn
        have : ∑ i ∈ s, w i ≤ 0 := Finset.sum_nonpos hn
        linarith
      obtain ⟨i0, hi0, hwi0⟩ := hex
      have hlt : ∑ i ∈ s, w i * B < ∑ i ∈ s, w i * f i := by
        apply Finset.sum_lt_sum
        · intro i hi
          rcases (hw i hi).lt_or_eq with h1 | h1
          · exact mul_le_mul_of_nonneg_left (le_of_lt (hc i hi h1)) (hw i hi)
          · rw [← h1]; simp
        · exact ⟨i0, hi0, mul_lt_mul_of_pos_left (hc i0 hi0 hwi0) hwi0⟩
      unfold momentRatio at h
      rw [div_le_iff₀ hpos] at h
      rw [← Finset.sum_mul] at hlt
      linarith
    obtain ⟨i, hi, hwi, hfi⟩ := key
    refine ⟨i, hi, hwi, hfi, ?_⟩
    intro hnn
    rw [abs_of_nonneg (hnn i hi)]
    exact hfi
  · rintro ⟨a, ha, b, hb, hab, hwa, hwb⟩ K hK
    set T := ∑ i ∈ s.erase b, w i with hT
    have hTpos : 0 < T := by
      have hle : w a ≤ T := by
        rw [hT]
        exact Finset.single_le_sum (fun i hi => hw i (Finset.mem_of_mem_erase hi))
          (Finset.mem_erase.mpr ⟨hab, ha⟩)
      linarith
    set c := (K + 1) * (1 / w b + 1 / T) with hc
    refine ⟨fun i => if i = b then -(c * T) else c * w b, ?_, ?_⟩
    · unfold momentRatio
      have hsum : ∑ i ∈ s, w i * (if i = b then -(c * T) else c * w b) = 0 := by
        rw [← Finset.add_sum_erase s _ hb, if_pos rfl]
        have : ∑ x ∈ s.erase b, w x * (if x = b then -(c * T) else c * w b)
            = ∑ x ∈ s.erase b, w x * (c * w b) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [if_neg (Finset.ne_of_mem_erase hx)]
        rw [this, ← Finset.sum_mul, ← hT]
        ring
      rw [hsum, zero_div]
    · intro i hi
      have h1 : 0 < 1 / w b := by positivity
      have h2 : 0 < 1 / T := by positivity
      by_cases hib : i = b
      · subst hib
        show K < |(if i = i then -(c * T) else c * w i)|
        rw [if_pos rfl, abs_neg]
        have : c * T = (K + 1) * (T / w i + 1) := by
          rw [hc]; field_simp
        rw [this]
        have h3 : 0 < T / w i := by positivity
        have h4 : 0 < (K + 1) * (T / w i + 1) := by positivity
        rw [abs_of_pos h4]
        nlinarith
      · show K < |(if i = b then -(c * T) else c * w b)|
        rw [if_neg hib]
        have : c * w b = (K + 1) * (1 + w b / T) := by
          rw [hc]; field_simp
        rw [this]
        have h3 : 0 < w b / T := by positivity
        have h4 : 0 < (K + 1) * (1 + w b / T) := by positivity
        rw [abs_of_pos h4]
        nlinarith
