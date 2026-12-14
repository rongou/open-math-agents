import OMAReductions.R_wpc_exponential_closedness_R2

-- Credit: @bigdegenenergy

open MvPolynomial

theorem OMA.solution : OMA.R_wpc_exponential_closedness_R2.H1 := by
  classical
  intro n s J hopen
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) J, mem_vanishingIdeal_iff] at hopen
  push_neg at hopen
  obtain ⟨a, ha, hprod⟩ := hopen
  have hn : ∀ i ∈ s, a i ≠ 0 := by
    simpa [map_prod, Finset.prod_ne_zero_iff] using hprod
  let z : Fin n → ℂ := fun i => if i ∈ s then Complex.log (a i) else a i
  have hlift : (fun i => if i ∈ s then Complex.exp (z i) else z i) = a := by
    funext i
    by_cases hi : i ∈ s
    · simp [z, hi, Complex.exp_log (hn i hi)]
    · simp [z, hi]
  refine ⟨z, ?_⟩
  intro q hq
  rw [hlift]
  exact (mem_zeroLocus_iff.mp ha) q hq
