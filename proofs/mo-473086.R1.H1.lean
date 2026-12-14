import OMAReductions.R_mo_473086_R1

-- Credit: @bigdegenenergy

open scoped Pointwise

private theorem squares_card_le_sumset {n : ℕ} {A : Finset ℤ}
    (cover : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ a ∈ A, ∃ b ∈ A, a + b = (k : ℤ) ^ 2) :
    n ≤ (A + A).card := by
  let sq : ℕ → ℤ := fun k => (k : ℤ) ^ 2
  have hinj : Function.Injective sq := by
    intro i j hij
    change (i : ℤ) ^ 2 = (j : ℤ) ^ 2 at hij
    have hi : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    have hj : (0 : ℤ) ≤ j := Int.natCast_nonneg j
    have hfactor : ((i : ℤ) - j) * ((i : ℤ) + j) = 0 := by nlinarith
    have heq : (i : ℤ) = j := by
      rcases mul_eq_zero.mp hfactor with h | h <;> omega
    exact_mod_cast heq
  have hsub : (Finset.Icc 1 n).image sq ⊆ A + A := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_add.mpr (cover k hlo hhi)
  simpa [Finset.card_image_of_injective _ hinj, Nat.card_Icc] using Finset.card_le_card hsub

theorem OMA.solution : OMA.R_mo_473086_R1.H1 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) ^ ε⁻¹)
  refine ⟨N, ?_⟩
  intro n hn A hd cover
  have hcut : (2 : ℝ) ^ ε⁻¹ < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hbase : (0 : ℝ) < 2 := by norm_num
  have hnpos : 0 < (n : ℝ) := (Real.rpow_pos_of_pos hbase _).trans hcut
  have hpow : (2 : ℝ) < (n : ℝ) ^ ε := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg hbase.le _) hcut hε
    rwa [← Real.rpow_mul hbase.le, inv_mul_cancel₀ hε.ne', Real.rpow_one] at h
  have hlin : (n : ℝ) ≤ 2 * (A.card : ℝ) := by
    exact_mod_cast (squares_card_le_sumset cover).trans hd
  have hlt := mul_lt_mul_of_pos_left hpow (Real.rpow_pos_of_pos hnpos (1 - ε))
  rw [← Real.rpow_add hnpos, sub_add_cancel, Real.rpow_one] at hlt
  linarith
