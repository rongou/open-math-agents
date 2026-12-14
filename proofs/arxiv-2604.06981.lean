import OMAStatements.S_arxiv_2604_06981
import Mathlib

/-!
The generators are `y i / ‖y‖ ^ 2` with `‖y‖ ≥ ε > 0`. They are continuous since the denominator
does not vanish; they are bounded by `‖y‖⁻¹`, which tends to zero along the cocompact filter
because the exterior is closed. If all generators agree at `x` and `y`, the vectors
`x / ‖x‖ ^ 2` and `y / ‖y‖ ^ 2` agree; taking norms gives `‖x‖ = ‖y‖` and then `x = y`.
Finally `x ≠ 0`, so some coordinate is nonzero.
-/

open Filter in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_06981.main := by
  intro n ε hε
  have hpos : ∀ y : OMA.S_arxiv_2604_06981.Exterior n ε, 0 < ‖y.val‖ :=
    fun y => lt_of_lt_of_le hε y.2
  have hgen : ∀ (i : Fin n) (y : OMA.S_arxiv_2604_06981.Exterior n ε),
      OMA.S_arxiv_2604_06981.generator i y = y.val i / ‖y.val‖ ^ 2 := fun _ _ => rfl
  refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · show Continuous fun y : OMA.S_arxiv_2604_06981.Exterior n ε => y.val i / ‖y.val‖ ^ 2
    exact Continuous.div ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)
      (continuous_subtype_val.norm.pow 2) (fun y => pow_ne_zero 2 (hpos y).ne')
  · have hnorm : Tendsto (fun y : OMA.S_arxiv_2604_06981.Exterior n ε => ‖y.val‖)
        (cocompact _) atTop :=
      tendsto_norm_cocompact_atTop.comp
        ((Topology.IsClosedEmbedding.subtypeVal
          (isClosed_le continuous_const continuous_norm)).tendsto_cocompact)
    refine squeeze_zero_norm (a := fun y => ‖y.val‖⁻¹) (fun y => ?_)
      (tendsto_inv_atTop_zero.comp hnorm)
    have hp := hpos y
    have h1 : |y.val i| ≤ ‖y.val‖ := by
      have := PiLp.norm_apply_le y.val i
      rwa [Real.norm_eq_abs] at this
    rw [hgen, Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖y.val‖ ^ 2),
      div_le_iff₀ (by positivity)]
    calc |y.val i| ≤ ‖y.val‖ := h1
      _ = ‖y.val‖⁻¹ * ‖y.val‖ ^ 2 := by
        rw [sq, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
  · intro x y hxy
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    apply hxy
    have hx := hpos x
    have hy := hpos y
    have hv : (‖x.val‖ ^ 2)⁻¹ • x.val = (‖y.val‖ ^ 2)⁻¹ • y.val := by
      ext i
      have := h i
      rw [hgen, hgen] at this
      rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, inv_mul_eq_div,
        inv_mul_eq_div]
      exact this
    have hn := congrArg norm hv
    rw [norm_smul, norm_smul, norm_inv, norm_inv, norm_pow, norm_pow, norm_norm, norm_norm] at hn
    have e1 : (‖x.val‖ ^ 2)⁻¹ * ‖x.val‖ = ‖x.val‖⁻¹ := by
      rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hx.ne', mul_one]
    have e2 : (‖y.val‖ ^ 2)⁻¹ * ‖y.val‖ = ‖y.val‖⁻¹ := by
      rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hy.ne', mul_one]
    rw [e1, e2] at hn
    have hxy' : ‖x.val‖ = ‖y.val‖ := inv_injective hn
    apply Subtype.ext
    rw [hxy'] at hv
    exact smul_right_injective _ (inv_ne_zero (pow_ne_zero 2 hy.ne')) hv
  · intro x
    have hx := hpos x
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    have h0 : x.val = 0 := by
      ext i
      have := h i
      rw [hgen, div_eq_zero_iff] at this
      rcases this with h1 | h1
      · exact h1.trans rfl
      · exact absurd h1 (pow_ne_zero 2 hx.ne')
    rw [h0, norm_zero] at hx
    exact lt_irrefl 0 hx
