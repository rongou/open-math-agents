import OMAStatements.S_arxiv_2109_05647

open OMA.S_arxiv_2109_05647

namespace OMA.P_arxiv_2109_05647

lemma abs_exp_sub_one_le_mul (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  have h1 := Real.add_one_le_exp u
  have h2 := Real.add_one_le_exp (-u)
  have h3 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have he := Real.exp_pos u
  have he' := Real.exp_pos (-u)
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]
    nlinarith
  · rw [abs_of_nonpos h, abs_of_nonpos (by nlinarith)]
    nlinarith

end OMA.P_arxiv_2109_05647

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_05647.main := by
  intro N s hN hs0 hs1
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨c, hc⟩ : ∃ c, c = rieszConstant N s := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = ((N : ℝ) - 2 * s) / 2 := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; linarith
  refine ⟨|c| * (6 * p * Real.exp p) + 1, by positivity, ?_⟩
  intro M t t' hM ht htt' ω ω' hω hω'
  have ht0 : 0 < t := by linarith
  have ha1 : |inner ℝ ω ω'| ≤ 1 := by
    have := abs_real_inner_le_norm ω ω'
    rw [hω, hω'] at this
    simpa using this
  have hxle : Real.exp (t - t') ≤ t ^ (-M) := by
    rw [Real.rpow_def_of_pos ht0]
    apply Real.exp_le_exp.mpr
    have : Real.log t * -M = -(M * Real.log t) := by ring
    linarith
  have htM : t ^ (-M) ≤ 1 / 8 := by
    calc t ^ (-M) ≤ t ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = t⁻¹ := Real.rpow_neg_one t
      _ ≤ 1 / 8 := by rw [inv_eq_one_div, div_le_div_iff₀ ht0 (by norm_num)]; linarith
  have hx0 : 0 < Real.exp (t - t') := Real.exp_pos _
  unfold kernel
  rw [show 2 * (t - t') = (t - t') + (t - t') by ring, Real.exp_add, ← hc, ← hp]
  generalize Real.exp (t - t') = x at hxle hx0 ⊢
  generalize inner ℝ ω ω' = a at ha1 ⊢
  have hx8 : x ≤ 1 / 8 := hxle.trans htM
  obtain ⟨ha1l, ha1u⟩ := abs_le.mp ha1
  have hB1 : |1 + x * x - 2 * x * a - 1| ≤ 3 * x := by
    rw [abs_le]; constructor <;> nlinarith
  generalize hBdef : 1 + x * x - 2 * x * a = B at hB1 ⊢
  obtain ⟨hB1l, hB1u⟩ := abs_le.mp hB1
  have hBh : 1 / 2 ≤ B := by linarith
  have hBpos : 0 < B := by linarith
  have hlog : |Real.log B| ≤ 6 * x := by
    rw [abs_le]; constructor
    · have hk : 1 ≤ B * (1 + 6 * x) := by nlinarith
      have hinv : B⁻¹ ≤ 1 + 6 * x := by
        have hi : 0 < B⁻¹ := inv_pos.mpr hBpos
        calc B⁻¹ = B⁻¹ * 1 := by ring
          _ ≤ B⁻¹ * (B * (1 + 6 * x)) := by gcongr
          _ = 1 + 6 * x := by field_simp
      have := Real.log_le_sub_one_of_pos (inv_pos.mpr hBpos)
      rw [Real.log_inv] at this
      linarith
    · have := Real.log_le_sub_one_of_pos hBpos
      linarith
  rw [Real.rpow_def_of_pos hBpos, div_eq_mul_inv, ← Real.exp_neg]
  have hu : |-(Real.log B * p)| ≤ 6 * p * x := by
    rw [abs_neg, abs_mul, abs_of_pos hp0]
    nlinarith
  have hu1 : |-(Real.log B * p)| ≤ p := by nlinarith
  generalize -(Real.log B * p) = u at hu hu1 ⊢
  have hE := OMA.P_arxiv_2109_05647.abs_exp_sub_one_le_mul u
  have hexp : Real.exp |u| ≤ Real.exp p := Real.exp_le_exp.mpr hu1
  have hE2 : |Real.exp u - 1| ≤ 6 * p * x * Real.exp p := by
    calc |Real.exp u - 1| ≤ |u| * Real.exp |u| := hE
      _ ≤ 6 * p * x * Real.exp p := by gcongr
  rw [show c * Real.exp u - c = c * (Real.exp u - 1) by ring, abs_mul]
  have hcabs := abs_nonneg c
  have hep := Real.exp_pos p
  calc |c| * |Real.exp u - 1| ≤ |c| * (6 * p * x * Real.exp p) := by gcongr
    _ = (|c| * (6 * p * Real.exp p)) * x := by ring
    _ ≤ (|c| * (6 * p * Real.exp p) + 1) * x := by nlinarith
    _ ≤ (|c| * (6 * p * Real.exp p) + 1) * t ^ (-M) := by gcongr
