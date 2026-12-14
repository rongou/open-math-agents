import OMAStatements.S_mo_22651
import Mathlib
open Filter Topology Asymptotics OMA.S_mo_22651
theorem OMA.solution : type_of% @OMA.S_mo_22651.main := by
  have hn : ∀ᶠ z in 𝓝 (0 : ℂ), 1 + z ≠ 0 := (isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds (by simp)
  have he : ∀ᶠ z in 𝓝 (0 : ℂ), mob z - z = z^2 * (-1 / (1+z)) := by
    filter_upwards [hn] with z hz
    unfold mob
    field_simp
    <;> ring
  refine ⟨he, ?_⟩
  rintro ⟨f,g,hf,df,dg,hi,hg,ho⟩
  have tg : Tendsto g (𝓝 0) (𝓝 0) := by
    have ht := dg.continuousAt.tendsto
    rw [hg] at ht
    exact ht
  have hb := (dg.differentiableAt (by norm_num)).isBigO_sub
  simp only [hg, sub_zero] at hb
  have hb' := hb.norm_left.norm_right.pow 2
  have hh := (ho.comp_tendsto tg).trans_isBigO hb'
  have hh' : (fun z => mob z - z) =o[𝓝 (0 : ℂ)] (fun z => ‖z‖^2) := hh.congr' (by filter_upwards [hi] with z hz; simp [Function.comp_def,hz]) EventuallyEq.rfl
  have hsmall : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < 1 := (continuous_norm.tendsto 0).eventually_lt_const (by simp)
  have hall := (he.and ((hh'.bound (by norm_num : (0:ℝ) < 1/4)).and (hn.and hsmall))).filter_mono (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 0)
  obtain ⟨z, ⟨hz, hbd, hnz, hs⟩, hne⟩ := (hall.and (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0:ℂ))).exists
  change z ≠ 0 at hne
  rw [hz, norm_mul, norm_pow, norm_div] at hbd
  simp only [norm_neg, norm_one, Real.norm_eq_abs, abs_pow, abs_norm] at hbd
  have hp := norm_pos_iff.mpr hne
  have hq := norm_pos_iff.mpr hnz
  have ht := norm_add_le (1:ℂ) z
  rw [norm_one] at ht
  have hhalf : (1:ℝ)/2 ≤ 1/‖1+z‖ := (le_div_iff₀ hq).mpr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hhalf (sq_nonneg ‖z‖), sq_pos_of_pos hp]
