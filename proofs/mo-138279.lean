import OMAStatements.S_mo_138279
import Mathlib

-- Credit: @Oceanswave

namespace OMA.P_mo_138279

private lemma starConvex_wellPointed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (x₀ : s) (hs : StarConvex ℝ x₀.val s) : OMA.S_mo_138279.WellPointed x₀ := by
  classical
  intro Z _ f p hf hp hpf
  have ht : Continuous (fun q : unitInterval × s => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hv : Continuous (fun q : unitInterval × s => q.2.val - x₀.val) :=
    (continuous_subtype_val.comp continuous_snd).sub continuous_const
  have hr : Continuous (fun q : unitInterval × s => ‖q.2.val - x₀.val‖) := hv.norm
  let τ : unitInterval × s → unitInterval := fun q =>
    ⟨max 0 ((q.1 : ℝ) - ‖q.2.val - x₀.val‖),
      ⟨le_max_left _ _,
        max_le zero_le_one (by linarith [q.1.property.2, norm_nonneg (q.2.val - x₀.val)])⟩⟩
  have hτ : Continuous τ :=
    ((continuous_const (y := (0 : ℝ))).max (ht.sub hr)).subtype_mk _
  let coeff : unitInterval × s → ℝ := fun q =>
    max (0 : ℝ) (1 - (q.1 : ℝ) / ‖q.2.val - x₀.val‖)
  have hcoeff0 : ∀ q, 0 ≤ coeff q := fun _ => le_max_left _ _
  have hcoeff1 : ∀ q, coeff q ≤ 1 := fun q =>
    max_le zero_le_one (by linarith [div_nonneg q.1.property.1 (norm_nonneg (q.2.val - x₀.val))])
  let σ_val : unitInterval × s → E := fun q => x₀.val + coeff q • (q.2.val - x₀.val)
  have hσ_mem : ∀ q, σ_val q ∈ s := by
    intro q
    have heq : (1 - coeff q) • x₀.val + coeff q • q.2.val = σ_val q := by
      dsimp only [σ_val]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [← heq]
    exact hs q.2.property (by linarith [hcoeff1 q]) (hcoeff0 q) (by ring)
  have hσ_val_cont : Continuous σ_val := by
    rw [continuous_iff_continuousAt]
    intro q₀
    by_cases hne : ‖q₀.2.val - x₀.val‖ = 0
    · have hv0 : q₀.2.val = x₀.val := sub_eq_zero.mp (norm_eq_zero.mp hne)
      have hval0 : σ_val q₀ = x₀.val := by
        dsimp only [σ_val]
        rw [hv0, sub_self, smul_zero, add_zero]
      rw [ContinuousAt, hval0, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun q : unitInterval × s => ‖q.2.val - x₀.val‖)
        (fun _ => norm_nonneg _) (fun q => ?_) ?_
      · dsimp only [σ_val]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hcoeff0 q)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hcoeff1 q)
      · have hlim : Filter.Tendsto (fun q : unitInterval × s => ‖q.2.val - x₀.val‖)
            (nhds q₀) (nhds 0) := by
          rw [← hne]
          exact hr.continuousAt
        exact hlim
    · have hdiv : ContinuousAt (fun q : unitInterval × s => (q.1 : ℝ) / ‖q.2.val - x₀.val‖) q₀ :=
        ht.continuousAt.div hr.continuousAt hne
      have hsub : ContinuousAt
          (fun q : unitInterval × s => (1 : ℝ) - (q.1 : ℝ) / ‖q.2.val - x₀.val‖) q₀ :=
        (continuousAt_const (y := (1 : ℝ))).sub hdiv
      have hmax : ContinuousAt coeff q₀ :=
        Filter.Tendsto.max (tendsto_const_nhds (x := (0 : ℝ))) hsub
      exact (continuousAt_const (y := x₀.val)).add (hmax.smul hv.continuousAt)
  let σ : unitInterval × s → s := fun q => ⟨σ_val q, hσ_mem q⟩
  have hσ : Continuous σ := hσ_val_cont.subtype_mk _
  let F : unitInterval × s → Z := fun q =>
    if ‖q.2.val - x₀.val‖ ≤ (q.1 : ℝ) then p (τ q) else f (σ q)
  refine ⟨F, ?_, ?_, ?_⟩
  · refine Continuous.if_le (hp.comp hτ) (hf.comp hσ) hr ht ?_
    intro q hq
    have hτ0 : τ q = 0 := by
      apply Subtype.ext
      change max (0 : ℝ) ((q.1 : ℝ) - ‖q.2.val - x₀.val‖) = 0
      rw [hq, sub_self, max_self]
    have hσ0 : σ q = x₀ := by
      apply Subtype.ext
      dsimp only [σ, σ_val, coeff]
      by_cases h0 : ‖q.2.val - x₀.val‖ = 0
      · have hv0 : q.2.val = x₀.val := sub_eq_zero.mp (norm_eq_zero.mp h0)
        rw [hv0, sub_self, smul_zero, add_zero]
      · rw [← hq, div_self h0, sub_self, max_self, zero_smul, add_zero]
    rw [hτ0, hσ0, hpf]
  · intro y
    dsimp only [F]
    by_cases hle : ‖y.val - x₀.val‖ ≤ ((0 : unitInterval) : ℝ)
    · rw [if_pos hle]
      change ‖y.val - x₀.val‖ ≤ 0 at hle
      have h0 : ‖y.val - x₀.val‖ = 0 := le_antisymm hle (norm_nonneg _)
      have hy : y = x₀ := Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp h0))
      rw [hy]
      have hτ0 : τ (0, x₀) = 0 := by
        apply Subtype.ext
        change max (0 : ℝ) (0 - ‖x₀.val - x₀.val‖) = 0
        rw [sub_self, norm_zero, sub_self, max_self]
      rw [hτ0, hpf]
    · rw [if_neg hle]
      have hσy : σ (0, y) = y := by
        apply Subtype.ext
        change x₀.val + max (0 : ℝ) (1 - 0 / ‖y.val - x₀.val‖) • (y.val - x₀.val) = y.val
        rw [zero_div, sub_zero, max_eq_right zero_le_one, one_smul]
        abel
      rw [hσy]
  · intro t
    have hle : ‖x₀.val - x₀.val‖ ≤ (t : ℝ) := by
      rw [sub_self, norm_zero]
      exact t.property.1
    have hτt : τ (t, x₀) = t := by
      apply Subtype.ext
      dsimp only [τ]
      rw [sub_self, norm_zero, sub_zero, max_eq_right t.property.1]
    dsimp only [F]
    rw [if_pos hle, hτt]

end OMA.P_mo_138279

theorem OMA.solution : type_of% @OMA.S_mo_138279.main := by
  intro _ _ _ _ _ _ _ _ e hs Z _ f p hf hp hpf
  obtain ⟨G, hG, hG0, hGb⟩ :=
    OMA.P_mo_138279.starConvex_wellPointed (e OnePoint.infty) hs Z (f ∘ e.symm) p
      (hf.comp e.symm.continuous) hp
      (by dsimp only [Function.comp_apply]; rw [e.symm_apply_apply]; exact hpf)
  refine ⟨fun q => G (q.1, e q.2), ?_, ?_, ?_⟩
  · exact hG.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))
  · intro y
    dsimp only
    rw [hG0 (e y)]
    dsimp only [Function.comp_apply]
    rw [e.symm_apply_apply]
  · intro t
    exact hGb t
