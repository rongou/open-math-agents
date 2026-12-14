import OMAStatements.S_arxiv_2402_08262

open OMA.S_arxiv_2402_08262

namespace OMA.P_arxiv_2402_08262

lemma rad (a b c : ℂ) (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) :
    (1 : ENNReal) ≤ (ordinaryHypergeometricSeries ℂ a b c).radius := by
  by_cases ha : ∃ k : ℕ, a = -(k : ℂ)
  · obtain ⟨k, rfl⟩ := ha
    rw [ordinaryHypergeometric_radius_top_of_neg_nat₁]
    exact le_top
  by_cases hb : ∃ k : ℕ, b = -(k : ℂ)
  · obtain ⟨k, rfl⟩ := hb
    rw [ordinaryHypergeometric_radius_top_of_neg_nat₂]
    exact le_top
  push Not at ha hb
  rw [ordinaryHypergeometricSeries_radius_eq_one]
  intro k
  refine ⟨fun h => ha k ?_, fun h => hb k ?_, fun h => hc k ?_⟩ <;> linear_combination h

lemma summ (a b c : ℂ) (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (r : NNReal) (hr : r < 1) :
    Summable fun n : ℕ => ‖(((Nat.factorial n : ℂ)⁻¹ * (ascPochhammer ℂ n).eval a *
      (ascPochhammer ℂ n).eval b * ((ascPochhammer ℂ n).eval c)⁻¹))‖ * (r : ℝ) ^ n := by
  have h1 : (r : ENNReal) < (ordinaryHypergeometricSeries ℂ a b c).radius :=
    lt_of_lt_of_le (by exact_mod_cast hr) (rad a b c hc)
  have := (ordinaryHypergeometricSeries ℂ a b c).summable_norm_mul_pow h1
  simpa [ordinaryHypergeometricSeries, FormalMultilinearSeries.ofScalars_norm] using this

end OMA.P_arxiv_2402_08262

open OMA.P_arxiv_2402_08262 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2402_08262.main := by
  intro a b c z hc hz
  have hc1 : ∀ n : ℕ, c + 1 ≠ -(n : ℂ) := by
    intro n h
    apply hc (n + 1)
    push_cast
    linear_combination h
  set r : NNReal := (‖z‖₊ + 1) / 2 with hrdef
  have hzr : ‖z‖ < (r : ℝ) := by
    simp only [hrdef, NNReal.coe_div, NNReal.coe_add, coe_nnnorm, NNReal.coe_one, NNReal.coe_ofNat]
    linarith
  have hr1 : r < 1 := by
    rw [← NNReal.coe_lt_coe]
    simp only [hrdef, NNReal.coe_div, NNReal.coe_add, coe_nnnorm, NNReal.coe_one, NNReal.coe_ofNat]
    linarith
  simp only [ordinaryHypergeometric_eq_tsum, smul_eq_mul]
  set F : ℕ → ℂ → ℂ := fun n w => (Nat.factorial n : ℂ)⁻¹ * (ascPochhammer ℂ n).eval a *
      (ascPochhammer ℂ n).eval b * ((ascPochhammer ℂ n).eval c)⁻¹ * w ^ n with hF
  have key := Complex.hasSum_deriv_of_summable_norm (F := F) (U := Metric.ball (0 : ℂ) r)
    (summ a b c hc r hr1) (fun n => by fun_prop) Metric.isOpen_ball
    (fun n w hw => by
      rw [mem_ball_zero_iff] at hw
      simp only [hF, norm_mul, norm_pow]
      gcongr) (mem_ball_zero_iff.mpr hzr)
  have key2 := (hasSum_nat_add_iff' 1).mpr key
  have hsum2 : Summable fun n : ℕ => (Nat.factorial n : ℂ)⁻¹ * (ascPochhammer ℂ n).eval (a + 1) *
      (ascPochhammer ℂ n).eval (b + 1) * ((ascPochhammer ℂ n).eval (c + 1))⁻¹ * z ^ n := by
    refine Summable.of_norm_bounded (summ (a + 1) (b + 1) (c + 1) hc1 r hr1) (fun n => ?_)
    rw [norm_mul, norm_pow]
    gcongr
  have key3 := hsum2.hasSum.mul_left (a * b / c)
  have hG : ∀ m : ℕ, deriv (F (m + 1)) z = a * b / c * ((Nat.factorial m : ℂ)⁻¹ *
      (ascPochhammer ℂ m).eval (a + 1) * (ascPochhammer ℂ m).eval (b + 1) *
      ((ascPochhammer ℂ m).eval (c + 1))⁻¹ * z ^ m) := by
    intro m
    have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    simp [hF, ascPochhammer_succ_left, Nat.factorial_succ]
    field_simp
  have key4 : HasSum (fun m : ℕ => deriv (F (m + 1)) z) (a * b / c * ∑' n : ℕ,
      (Nat.factorial n : ℂ)⁻¹ * (ascPochhammer ℂ n).eval (a + 1) *
      (ascPochhammer ℂ n).eval (b + 1) * ((ascPochhammer ℂ n).eval (c + 1))⁻¹ * z ^ n) := by
    simp_rw [hG]
    exact key3
  have h0 : ∑ i ∈ Finset.range 1, deriv (F i) z = 0 := by simp [hF]
  have := key2.unique key4
  rw [h0, sub_zero] at this
  exact this
