import OMAStatements.S_mo_252059
import Mathlib.NumberTheory.Niven

namespace OMA.P252059

open Real

private theorem algAngle (q : ℚ) : IsAlgebraic ℚ (Complex.exp (((q : ℝ) * π : ℝ) * Complex.I)) := by
  simpa using (Complex.isIntegral_exp_rat_mul_pi_mul_I q).tower_top (A := ℚ) |>.isAlgebraic

private theorem argAngle {θ : ℝ} (hθ : θ ∈ Set.Ioc (-π) π) :
    Complex.arg (Complex.exp (θ * Complex.I)) = θ := by
  rw [Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I hθ

end OMA.P252059

open Real OMA.P252059 in
theorem OMA.solution : type_of% @OMA.S_mo_252059.main := by
  intro X hX
  rw [Set.ssubset_def, Set.ssubset_def]
  refine ⟨⟨?_, ?_⟩, Set.subset_univ _, ?_⟩
  · rintro _ ⟨q, rfl⟩
    let d := |q| + 1
    have hd : 0 < d := by dsimp [d]; positivity
    have hd1 : 1 ≤ d := by dsimp [d]; linarith [abs_nonneg q]
    have hb : |q / d| < 1 := by
      rw [abs_div, abs_of_pos hd, div_lt_iff₀ hd, one_mul]
      dsimp [d]
      linarith
    have hb' : |(↑(q / d) : ℝ)| < 1 := by exact_mod_cast hb
    have ht : (0 : ℝ) < ↑(1 / d : ℚ) := by exact_mod_cast div_pos one_pos hd
    have ht' : (↑(1 / d : ℚ) : ℝ) ≤ 1 := by exact_mod_cast (div_le_one₀ hd).2 hd1
    rw [hX]
    refine ⟨(↑(q / d) : ℝ) * π, (↑(1 / d : ℚ) : ℝ) * π,
      algAngle (q / d), algAngle (1 / d), ?_, ?_, (mul_pos ht pi_pos).ne', ?_⟩
    · exact ⟨by nlinarith [(abs_lt.mp hb').1, pi_pos], by nlinarith [(abs_lt.mp hb').2, pi_pos]⟩
    · exact ⟨by linarith [mul_pos ht pi_pos, pi_pos], by nlinarith [ht', pi_pos]⟩
    · push_cast
      field_simp [pi_ne_zero, show (d : ℝ) ≠ 0 by exact_mod_cast hd.ne']
  · intro hall
    let θ := arccos (3 / 5)
    have hc : cos θ = 3 / 5 := cos_arccos (by norm_num) (by norm_num)
    have hs : sin θ = 4 / 5 := by
      dsimp [θ]
      rw [sin_arccos, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have ha : IsAlgebraic ℚ (Complex.exp (θ * Complex.I)) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
      have h (r : ℚ) : IsAlgebraic ℚ (r : ℂ) := isAlgebraic_algebraMap r
      push_cast
      simpa [Rat.cast_div] using (h (3 / 5)).add ((h (4 / 5)).mul Complex.isIntegral_rat_I.isAlgebraic)
    have hm : θ / (π / 2) ∈ X := by
      rw [hX]
      refine ⟨θ, π / 2, ha, ?_, ⟨?_, arccos_le_pi _⟩, ⟨?_, ?_⟩, ?_, rfl⟩
      · convert algAngle (1 / 2) using 3 <;> norm_num <;> ring
      · linarith [arccos_nonneg (3 / 5), pi_pos]
      · linarith [pi_pos]
      · linarith [pi_pos]
      · positivity
    obtain ⟨r, hr⟩ := hall hm
    have hθ : θ = (↑(r / 2) : ℝ) * π := by
      push_cast
      have := (eq_div_iff (by positivity : π / 2 ≠ 0)).1 hr
      linarith
    have hn := niven ⟨r / 2, hθ⟩ ⟨3 / 5, by norm_num [hc]⟩
    norm_num [hc] at hn
  · intro h
    have hcount : X.Countable := by
      refine (((Algebraic.countable ℚ ℂ).prod (Algebraic.countable ℚ ℂ)).image
        (fun p : ℂ × ℂ => Complex.arg p.1 / Complex.arg p.2)).mono ?_
      rw [hX]
      rintro _ ⟨θ, φ, ha, hb, hθ, hφ, -, rfl⟩
      exact ⟨(Complex.exp (θ * Complex.I), Complex.exp (φ * Complex.I)), ⟨ha, hb⟩,
        by simp only [argAngle hθ, argAngle hφ]⟩
    exact Cardinal.not_countable_real (hcount.mono h)
