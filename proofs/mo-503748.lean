import OMAStatements.S_mo_503748
import Mathlib

open Set Metric ODE in
theorem OMA.pl_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Icc tmin tmax} {x₀ x : E} {a r L K : NNReal}
    (hf : IsPicardLindelof f t₀ x₀ a r L K) (hx : x ∈ closedBall x₀ r) :
    ∃ α : ℝ → E, α t₀ = x ∧
      ∀ t ∈ Icc tmin tmax, HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t ∧
        α t ∈ closedBall x₀ a := by
  obtain ⟨α, hα⟩ := FunSpace.exists_isFixedPt_next hf hx
  refine ⟨α.compProj, by rw [FunSpace.compProj_val, ← hα, FunSpace.next_apply₀],
    fun t ht ↦ ⟨?_, α.compProj_mem_closedBall hf.mul_max_le⟩⟩
  apply hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun _ ht' ↦ α.compProj_mem_closedBall hf.mul_max_le)
    x ht |>.congr_of_mem _ ht
  intro t' ht'
  nth_rw 1 [← hα]
  rw [FunSpace.compProj_of_mem ht', FunSpace.next_apply]

open Set Metric in
theorem OMA.solution : type_of% @OMA.S_mo_503748.main := by
  intro l₁ l₂ β₀ β₁ β₂ a b r hl₁ hl₂ hβ₀ hβ₁ hβ₂ hφ har
  set p := -(β₀ - β₁ * a + β₂ * b) with hp_def
  have hp : 0 < p := by linarith
  set u₀ := Real.log p with hu₀_def
  have hu₀ : Real.exp u₀ = p := Real.exp_log hp
  set D := max 0 (β₁ * r - β₀ - β₂ * b) with hD_def
  have hD : β₁ * r - β₀ - β₂ * b ≤ D := le_max_right _ _
  have hD0 : 0 ≤ D := le_max_left _ _
  set ρ := 8 * (D + β₂ + 1) / p + 1 with hρ_def
  have hρm : (ρ - 1) * p = 8 * (D + β₂ + 1) := by
    simp only [hρ_def]; field_simp; ring
  have hρ1 : 1 ≤ ρ := by
    have : 0 ≤ 8 * (D + β₂ + 1) / p := by positivity
    linarith
  have hρ0 : 0 < ρ := by linarith
  have key : β₁ * r ≤ β₀ + β₂ * (b - ρ) + p * Real.exp (ρ / 2) := by
    have e := Real.quadratic_le_exp_of_nonneg (x := ρ / 2) (by linarith)
    have h2 : p * (ρ / 2) ^ 2 / 2 ≤ p * Real.exp (ρ / 2) := by
      have := mul_le_mul_of_nonneg_left e hp.le
      nlinarith
    have h3 : p * ρ ≥ 8 * (D + β₂ + 1) := by nlinarith
    have h4 : p * (ρ / 2) ^ 2 / 2 ≥ (D + β₂ + 1) * ρ := by nlinarith
    nlinarith
  let f₀ : ℝ × ℝ → ℝ × ℝ := fun z =>
    (-l₁ * (β₀ + β₂ * z.2 + Real.exp z.1) * Real.exp (-z.1) + β₂ * l₂ * z.2 * Real.exp (-z.1)
      - β₂ * l₂ * Real.exp z.1, -l₂ * z.2 + l₂ * Real.exp z.1 ^ 2)
  have hf₀ : ContDiff ℝ 1 f₀ := by fun_prop
  set x₀ : ℝ × ℝ := (u₀, b) with hx₀
  obtain ⟨K, hK⟩ := hf₀.contDiffOn.exists_lipschitzOnWith (s := closedBall x₀ ρ) one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ ρ).exists_bound_of_continuousOn
    hf₀.continuous.continuousOn
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB x₀ (mem_closedBall_self hρ0.le))
  set c := β₁ * l₁ with hc_def
  have hc : 0 < c := by positivity
  refine ⟨-(3 * B + 1) / c, ?_, ?_⟩
  · have : 0 < (3 * B + 1) / c := by positivity
    rw [neg_div]; linarith
  intro C hC
  set S := -c * C with hS_def
  have hS : 3 * B + 1 ≤ S := by
    have h1 := mul_le_mul_of_nonneg_left hC hc.le
    have h2 : c * (-(3 * B + 1) / c) = -(3 * B + 1) := by field_simp
    linarith
  set Lr := B + S with hLr
  have hL : 0 < Lr := by linarith
  set ε := ρ / Lr with hε_def
  have hε : 0 < ε := by positivity
  let f : ℝ × ℝ → ℝ × ℝ := fun z => f₀ z + (S, 0)
  have hpl : IsPicardLindelof (fun _ => f) (tmin := 0) (tmax := ε) ⟨0, ⟨le_refl _, hε.le⟩⟩ x₀
      ⟨ρ, hρ0.le⟩ 0 ⟨Lr, hL.le⟩ K := by
    apply IsPicardLindelof.of_time_independent
    · intro z hz
      show ‖f₀ z + (S, 0)‖ ≤ Lr
      calc ‖f₀ z + (S, 0)‖ ≤ ‖f₀ z‖ + ‖((S : ℝ), (0 : ℝ))‖ := norm_add_le _ _
        _ ≤ B + S := by
          gcongr
          · exact hB z hz
          · simp [Prod.norm_def]; rw [abs_of_nonneg (by linarith)]
    · intro z hz w hw
      simpa [f, edist_add_right] using hK hz hw
    · simp only [NNReal.coe_zero, sub_zero, max_eq_left hε.le]
      show Lr * (ρ / Lr) ≤ ρ
      rw [mul_div_cancel₀ _ hL.ne']
  obtain ⟨α, hα0, hα⟩ := OMA.pl_mem hpl (x := x₀) (by simp)
  have hα0' : α 0 = x₀ := hα0
  have hu : ∀ t ∈ Icc 0 ε, HasDerivWithinAt (fun t => (α t).1) (f (α t)).1 (Icc 0 ε) t :=
    fun t ht => by
      have := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hα t ht).1
      exact this
  have hy : ∀ t ∈ Icc 0 ε, HasDerivWithinAt (fun t => (α t).2) (f (α t)).2 (Icc 0 ε) t :=
    fun t ht => by
      have := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hα t ht).1
      exact this
  have hball : ∀ t ∈ Icc 0 ε, dist (α t) x₀ ≤ ρ := fun t ht => (hα t ht).2
  -- lower bound on the speed of u
  have hspeed : ∀ t ∈ Icc 0 ε, S - B ≤ (f (α t)).1 := by
    intro t ht
    have h1 := hB _ (hball t ht)
    have h2 : |(f₀ (α t)).1| ≤ ‖f₀ (α t)‖ := by
      simpa [Real.norm_eq_abs] using norm_fst_le (f₀ (α t))
    have h3 : (f (α t)).1 = (f₀ (α t)).1 + S := by simp [f]
    rw [h3]
    have := neg_abs_le (f₀ (α t)).1
    linarith
  have hmono : MonotoneOn (fun t => (α t).1 - (S - B) * t) (Icc 0 ε) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 ε)
      (f' := fun t => (f (α t)).1 - (S - B))
    · intro t ht
      exact ((hu t ht).sub ((hasDerivAt_id t).const_mul (S - B)).hasDerivWithinAt).continuousWithinAt.congr
        (fun _ _ => rfl) rfl
    · intro t ht
      rw [interior_Icc] at ht
      have h := (hu t (Ioo_subset_Icc_self ht)).sub
        ((hasDerivAt_id t).const_mul (S - B)).hasDerivWithinAt
      have h' := h.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      rw [interior_Icc]
      exact (h'.congr_deriv (by ring)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have := hspeed t (Ioo_subset_Icc_self ht)
      linarith
  have hεmem : ε ∈ Icc 0 ε := ⟨hε.le, le_refl _⟩
  have h0mem : (0 : ℝ) ∈ Icc 0 ε := ⟨le_refl _, hε.le⟩
  have hgain : u₀ + ρ / 2 ≤ (α ε).1 := by
    have h := hmono h0mem hεmem hε.le
    simp only [hα0', hx₀, mul_zero, sub_zero] at h
    have h2 : ρ / 2 ≤ (S - B) * ε := by
      rw [hε_def, ← mul_div_assoc, le_div_iff₀ hL]
      nlinarith
    linarith
  have hyε : b - ρ ≤ (α ε).2 := by
    have h := hball ε hεmem
    rw [Prod.dist_eq, hx₀] at h
    have h2 : dist (α ε).2 b ≤ ρ := le_trans (le_max_right _ _) h
    rw [Real.dist_eq] at h2
    have := neg_abs_le ((α ε).2 - b)
    linarith
  set R₁ : ℝ → ℝ := fun t => (β₀ + β₂ * (α t).2 + Real.exp (α t).1) / β₁ with hR₁
  set R₂ : ℝ → ℝ := fun t => (α t).2 with hR₂
  have hR₁0 : R₁ 0 = a := by
    show (β₀ + β₂ * (α 0).2 + Real.exp (α 0).1) / β₁ = a
    rw [hα0', hx₀]
    simp only [hu₀, hp_def]
    field_simp; ring
  have hR₁ε : r ≤ R₁ ε := by
    show r ≤ (β₀ + β₂ * (α ε).2 + Real.exp (α ε).1) / β₁
    rw [le_div_iff₀ hβ₁]
    have e1 : p * Real.exp (ρ / 2) ≤ Real.exp (α ε).1 := by
      rw [← hu₀, ← Real.exp_add]; exact Real.exp_le_exp.mpr hgain
    nlinarith
  have hR₁d : ∀ t ∈ Icc 0 ε, HasDerivWithinAt R₁
      (-l₁ * R₁ t + l₁ * (β₀ - β₁ * R₁ t + β₂ * R₂ t) * C) (Icc 0 ε) t := by
    intro t ht
    have h := ((((hy t ht).const_mul β₂).const_add β₀).add (hu t ht).exp).div_const β₁
    refine h.congr_deriv ?_
    simp only [hR₁, hR₂, f, f₀, Prod.fst_add, Prod.snd_add, hS_def, hc_def, Real.exp_neg]
    have hE : Real.exp (α t).1 ≠ 0 := (Real.exp_pos _).ne'
    field_simp
    ring
  have hR₂d : ∀ t ∈ Icc 0 ε, HasDerivWithinAt R₂
      (-l₂ * R₂ t + l₂ * (β₀ - β₁ * R₁ t + β₂ * R₂ t) ^ 2) (Icc 0 ε) t := by
    intro t ht
    have h := hy t ht
    refine h.congr_deriv ?_
    simp only [hR₁, hR₂, f, f₀, Prod.snd_add]
    field_simp
    ring
  have hcont : ContinuousOn R₁ (Icc 0 ε) := fun t ht => (hR₁d t ht).continuousWithinAt
  obtain ⟨t, ht, hRt⟩ := intermediate_value_Icc hε.le hcont ⟨hR₁0.symm ▸ har.le, hR₁ε⟩
  have ht0 : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, hR₁0] at hRt; linarith
    · exact h
  have hsub : Icc 0 t ⊆ Icc 0 ε := Icc_subset_Icc (le_refl _) ht.2
  refine ⟨t, ht0, R₁, R₂, hR₁0, ?_, fun s hs => ⟨(hR₁d s (hsub hs)).mono hsub,
    (hR₂d s (hsub hs)).mono hsub⟩, hRt⟩
  simp [hR₂, hα0', hx₀]
