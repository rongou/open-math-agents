import OMAStatements.S_mo_380869

private lemma tauTerm_eq_second_diff (z : ℂ) (k : ℕ) (hk : 1 ≤ k) :
    OMA.S_mo_380869.tauTerm z k =
      OMA.S_mo_380869.liTerm z (k + 1) +
      OMA.S_mo_380869.liTerm z (k - 1) -
      2 * OMA.S_mo_380869.liTerm z k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  unfold OMA.S_mo_380869.tauTerm OMA.S_mo_380869.sigmaTerm OMA.S_mo_380869.liTerm
  have hsum :
      ∑ j ∈ Finset.Icc 1 (m + 1), (-1 : ℂ) ^ j * (Nat.choose m (j - 1) : ℂ) * z ^ (j + 1) =
        -(z ^ 2) * ∑ i ∈ Finset.range (m + 1), (-z) ^ i * (1 : ℂ) ^ (m - i) * (Nat.choose m i : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun j => j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
      dsimp only at h
      omega
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_range] at hi
      refine ⟨i + 1, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel, one_pow, mul_one, pow_succ]
      ring
  have hbinom := add_pow (-z) (1 : ℂ) m
  have h1 : -z + (1 : ℂ) = 1 - z := by ring
  rw [h1] at hbinom
  simp only [Nat.add_sub_cancel]
  rw [hsum, ← hbinom]
  have hpow : (1 - z) ^ (m + 1 + 1) = (1 - z) ^ m * (1 - z) ^ 2 := by ring
  have hpow1 : (1 - z) ^ (m + 1) = (1 - z) ^ m * (1 - z) := by ring
  rw [hpow, hpow1]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_380869.main := by
  intro ι s z k hk
  simp only [tauTerm_eq_second_diff _ k hk, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.mul_sum]
