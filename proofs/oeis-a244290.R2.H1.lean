import OMAReductions.R_oeis_a244290_R2

theorem OMA.solution : OMA.R_oeis_a244290_R2.H1 := by
  intro p hp hp4 s hs
  haveI := Fact.mk hp
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  obtain ⟨k, hk⟩ := hs
  have habz : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hab
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdvd : (p : ℤ) ∣ ((a : ℤ) - s * b) * ((a : ℤ) + s * b) :=
    ⟨1 - (b : ℤ) ^ 2 * k, by linear_combination habz - (b : ℤ) ^ 2 * hk⟩
  have aux : ∃ d : ℤ, (a : ℤ) ^ 2 + d ^ 2 = p ∧ (p : ℤ) ∣ (a : ℤ) - s * d := by
    rcases hpi.dvd_or_dvd hdvd with h | h
    · exact ⟨b, habz, h⟩
    · refine ⟨-(b : ℤ), by linear_combination habz, ?_⟩
      have e : (a : ℤ) - s * (-(b : ℤ)) = (a : ℤ) + s * b := by ring
      rw [e]
      exact h
  obtain ⟨d, habd, y0, hy0⟩ := aux
  have hx : (p : ℤ) ∣ s * (a : ℤ) + d :=
    ⟨s * y0 + d * k, by linear_combination s * hy0 + d * hk⟩
  obtain ⟨x0, hx0⟩ := hx
  refine ⟨a, d, y0, x0, habd, ?_, ?_⟩
  · rw [hk, Int.mul_ediv_cancel_left _ hp0]
    apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
    linear_combination (-((a : ℤ) - s * d + (p : ℤ) * y0)) * hy0
      - (s * (a : ℤ) + d + (p : ℤ) * x0) * hx0 + (s ^ 2 + 1) * habd + (p : ℤ) * hk
  · apply mul_left_cancel₀ hp0
    linear_combination (-(a : ℤ)) * hy0 - d * hx0 + habd
