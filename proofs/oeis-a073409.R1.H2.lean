import OMAReductions.R_oeis_a073409_R1

-- Step oeis-a073409.R1.H2: hypothesis H2 of reduction oeis-a073409.R1
-- Credit: @MatEE404

theorem OMA.solution : OMA.R_oeis_a073409_R1.H2 := by
  intro n _ r hr
  obtain ⟨hp, -, hc⟩ := hr
  have h1 : (r : ℤ) ∣ (r : ℤ) ^ 2 := dvd_pow_self _ two_ne_zero
  have h2 : (r : ℤ) ∣ -((bernoulli (2 * n)).den : ℤ) - (r : ℤ) * (bernoulli (2 * n)).num :=
    h1.trans (Int.ModEq.dvd hc)
  have h3 : (r : ℤ) ∣ (r : ℤ) * (bernoulli (2 * n)).num := dvd_mul_right _ _
  have h4 : (r : ℤ) ∣ ((bernoulli (2 * n)).den : ℤ) := by
    have h5 := dvd_add h2 h3
    simp only [sub_add_cancel] at h5
    exact (dvd_neg).mp h5
  have h6 : r ∣ (bernoulli (2 * n)).den := Int.natCast_dvd_natCast.mp h4
  have hmem : r ∈ (bernoulli (2 * n)).den.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, h6, (bernoulli (2 * n)).den_nz⟩
  exact Finset.le_sup (f := id) hmem

