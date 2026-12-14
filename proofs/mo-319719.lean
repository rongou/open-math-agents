import OMAStatements.S_mo_319719

theorem OMA.solution : type_of% @OMA.S_mo_319719.main := by
  have hmono : StrictMono (fun k : ℕ => ((k : ℚ) + 1) * harmonic k) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have hnn : (0 : ℚ) ≤ harmonic k := by
      unfold harmonic
      exact Finset.sum_nonneg fun i _ => by positivity
    rw [harmonic_succ]
    push_cast
    have hpos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
    have hinv : (0 : ℚ) < ((k : ℚ) + 1)⁻¹ := inv_pos.mpr hpos
    nlinarith
  refine ⟨hmono, fun c n m hn hm => hmono.injective ?_⟩
  have hn0 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hm0 : ((m : ℚ) + 1) ≠ 0 := by positivity
  have h1 : ((n : ℚ) + 1) * harmonic n = c := by rw [hn, mul_div_cancel₀ c hn0]
  have h2 : ((m : ℚ) + 1) * harmonic m = c := by rw [hm, mul_div_cancel₀ c hm0]
  exact h1.trans h2.symm
