import OMAStatements.S_mo_416702

open OMA.S_mo_416702

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416702.main) := by
  intro h
  let c : ℝ := 1 / 2
  have ha : 0 < sInf (thresholds c) := h c (by norm_num [c]) (by norm_num [c])
  have hb : BddBelow (thresholds c) := by
    refine ⟨0, ?_⟩
    rintro t ⟨m, s, _, _, _, rfl⟩
    unfold threshold
    exact Real.sSup_nonneg (fun _ ht => ht.1)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / sInf (thresholds c))
  have hmR : 0 < (m : ℝ) :=
    (div_pos (by norm_num) ha).trans hm
  have hmN : 0 < m := by exact_mod_cast hmR
  have hmem : threshold (boundary c m (1 : Polynomial ℂ)) ∈ thresholds c :=
    ⟨m, 1, hmN, one_ne_zero, by simp, rfl⟩
  have hbound : threshold (boundary c m (1 : Polynomial ℂ)) ≤ 1 / (m : ℝ) := by
    unfold threshold
    refine csSup_le ⟨0, by simp⟩ ?_
    intro t ht
    have hz := ht.2 (none : ProjectiveLine)
    have hcoeff : boundary c m (1 : Polynomial ℂ) none = (m : ℝ) := by
      simp [boundary, sectionDivisor]
    rw [hcoeff] at hz
    exact (le_div_iff₀ hmR).2 hz
  have hlt : 1 / (m : ℝ) < sInf (thresholds c) :=
    (div_lt_iff₀ hmR).2 (by simpa [mul_comm] using (div_lt_iff₀ ha).1 hm)
  exact (not_lt_of_ge ((csInf_le hb hmem).trans hbound)) hlt
