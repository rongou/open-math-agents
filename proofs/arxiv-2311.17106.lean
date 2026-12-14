import OMAStatements.S_arxiv_2311_17106

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17106.main := by
  intro e m he hm a b c d hb1 hb2 hd1 hd2
  unfold OMA.S_arxiv_2311_17106.qme OMA.S_arxiv_2311_17106.rme
  have hdiv : (m : ℤ) * (a / (m : ℤ)) + a % (m : ℤ) = a := Int.mul_ediv_add_emod a (m : ℤ)
  constructor
  · rintro ⟨hc, hd⟩
    rw [← hc, ← hd]
    linear_combination -(e : ℤ) * hdiv
  · intro hcop heq
    have hdvd1 : (m : ℤ) ∣ (e : ℤ) * (a - d) := ⟨c - b, by linarith⟩
    have hcopz : IsCoprime (m : ℤ) (e : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
    have hdvd2 : (m : ℤ) ∣ a - d := hcopz.dvd_of_dvd_mul_left hdvd1
    have hmod : a % (m : ℤ) = d := by
      have h1 : (a - d) % (m : ℤ) = 0 := Int.emod_eq_zero_of_dvd hdvd2
      have h2 : a % (m : ℤ) = d % (m : ℤ) := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h1
      rw [h2, Int.emod_eq_of_lt hd1 hd2]
    refine ⟨?_, hmod⟩
    have hmne : (m : ℤ) ≠ 0 := by omega
    have hmul : (m : ℤ) * ((e : ℤ) * (a / (m : ℤ)) + b) = (m : ℤ) * c := by
      rw [hmod] at hdiv
      linear_combination (e : ℤ) * hdiv + heq
    exact mul_left_cancel₀ hmne hmul
