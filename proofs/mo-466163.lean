import OMAStatements.S_mo_466163
import Mathlib

namespace OMA.P_mo_466163
open Real intervalIntegral

lemma F_eq (ρ : ℝ → ℝ) (hc : Continuous ρ) (x : ℝ) :
    (∫ t in (-π)..π, t ^ 2 * ρ (x + t)) =
      ((∫ s in (0:ℝ)..(x + π), s ^ 2 * ρ s) - ∫ s in (0:ℝ)..(x - π), s ^ 2 * ρ s)
      - 2 * x * ((∫ s in (0:ℝ)..(x + π), s * ρ s) - ∫ s in (0:ℝ)..(x - π), s * ρ s)
      + x ^ 2 * ((∫ s in (0:ℝ)..(x + π), ρ s) - ∫ s in (0:ℝ)..(x - π), ρ s) := by
  have h1 : (∫ t in (-π)..π, t ^ 2 * ρ (x + t)) =
      ∫ s in (x + -π)..(x + π), (s - x) ^ 2 * ρ s := by
    rw [← intervalIntegral.integral_comp_add_left (fun s => (s - x) ^ 2 * ρ s) x]
    simp
  have hA : Continuous (fun s => s ^ 2 * ρ s) := by fun_prop
  have hB : Continuous (fun s => s * ρ s) := by fun_prop
  have e : ∀ s, (s - x) ^ 2 * ρ s = s ^ 2 * ρ s - 2 * x * (s * ρ s) + x ^ 2 * ρ s := by
    intro s; ring
  rw [h1, show x + -π = x - π by ring]
  simp_rw [e]
  rw [integral_add, integral_sub, integral_const_mul, integral_const_mul]
  · rw [integral_interval_sub_left (hA.intervalIntegrable _ _) (hA.intervalIntegrable _ _),
      integral_interval_sub_left (hB.intervalIntegrable _ _) (hB.intervalIntegrable _ _),
      integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  all_goals first
    | exact (hA.intervalIntegrable _ _)
    | exact ((continuous_const.mul hB).intervalIntegrable _ _)
    | exact ((hA.sub (continuous_const.mul hB)).intervalIntegrable _ _)
    | exact ((continuous_const.mul hc).intervalIntegrable _ _)

lemma F_deriv (ρ : ℝ → ℝ) (hc : Continuous ρ) (hp : Function.Periodic ρ (2 * π))
    (hi : (∫ y in (0 : ℝ)..2 * π, ρ y) = 1) (x : ℝ) :
    HasDerivAt (fun x => ∫ t in (-π)..π, t ^ 2 * ρ (x + t))
      (2 * x - 2 * ((∫ s in (0:ℝ)..(x + π), s * ρ s) - ∫ s in (0:ℝ)..(x - π), s * ρ s)) x := by
  have hA : Continuous (fun s => s ^ 2 * ρ s) := by fun_prop
  have hB : Continuous (fun s => s * ρ s) := by fun_prop
  have dP := fun c : ℝ => ((hA.integral_hasStrictDerivAt 0 (x + c)).hasDerivAt.comp x
    ((hasDerivAt_id x).add_const c))
  have dQ := fun c : ℝ => ((hB.integral_hasStrictDerivAt 0 (x + c)).hasDerivAt.comp x
    ((hasDerivAt_id x).add_const c))
  have dR := fun c : ℝ => ((hc.integral_hasStrictDerivAt 0 (x + c)).hasDerivAt.comp x
    ((hasDerivAt_id x).add_const c))
  have dP' := dP (-π); have dQ' := dQ (-π); have dR' := dR (-π)
  simp only [← sub_eq_add_neg] at dP' dQ' dR'
  have H := (((dP π).sub dP').sub (((hasDerivAt_id x).const_mul 2).mul ((dQ π).sub dQ'))).add
    (((hasDerivAt_id x).pow 2).mul ((dR π).sub dR'))
  have hfun : (fun x => ∫ t in (-π)..π, t ^ 2 * ρ (x + t)) = fun x =>
      ((∫ s in (0:ℝ)..(x + π), s ^ 2 * ρ s) - ∫ s in (0:ℝ)..(x - π), s ^ 2 * ρ s)
      - 2 * x * ((∫ s in (0:ℝ)..(x + π), s * ρ s) - ∫ s in (0:ℝ)..(x - π), s * ρ s)
      + x ^ 2 * ((∫ s in (0:ℝ)..(x + π), ρ s) - ∫ s in (0:ℝ)..(x - π), ρ s) := by
    funext y; exact F_eq ρ hc y
  rw [hfun]
  refine HasDerivAt.congr_deriv H ?_
  have hper : ρ (x - π) = ρ (x + π) := by
    have := hp (x - π); rw [show x - π + 2 * π = x + π by ring] at this; exact this.symm
  have hR : (∫ s in (0:ℝ)..(x + π), ρ s) - ∫ s in (0:ℝ)..(x - π), ρ s = 1 := by
    rw [integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have := hp.intervalIntegral_add_eq (x - π) 0
    rw [show x - π + 2 * π = x + π by ring, zero_add] at this
    rw [this, hi]
  simp only [Function.comp_apply, id_eq, Pi.sub_apply, Pi.pow_apply]
  rw [hR, hper]
  push_cast
  ring

theorem key_general (ρ : ℝ → ℝ) (hc : Continuous ρ) (hp : Function.Periodic ρ (2 * π))
    (hi : (∫ y in (0 : ℝ)..2 * π, ρ y) = 1)
    (h3 : ContDiff ℝ 3 (fun x => ∫ t in (-π)..π, t ^ 2 * ρ (x + t))) : Differentiable ℝ ρ := by
  have hB : Continuous (fun s => s * ρ s) := by fun_prop
  set D : ℝ → ℝ := fun x => (∫ s in (0:ℝ)..(x + π), s * ρ s) - ∫ s in (0:ℝ)..(x - π), s * ρ s
  have hd : deriv (fun x => ∫ t in (-π)..π, t ^ 2 * ρ (x + t)) = fun x => 2 * x - 2 * D x := by
    funext x; exact (F_deriv ρ hc hp hi x).deriv
  have h2 : ContDiff ℝ 2 (fun x => 2 * x - 2 * D x) := by
    rw [← hd]
    have := (contDiff_succ_iff_deriv (n := 2)).1 (h3.of_le (le_of_eq (by norm_num)))
    exact this.2.2
  have hD2 : ContDiff ℝ 2 D := by
    have : D = fun x => (2 * x - (2 * x - 2 * D x)) / 2 := by funext x; ring
    rw [this]
    exact ((contDiff_const.mul contDiff_id).sub h2).div_const _
  have dD : ∀ x, HasDerivAt D (2 * π * ρ (x + π)) x := by
    intro x
    have a := ((hB.integral_hasStrictDerivAt 0 (x + π)).hasDerivAt.comp x
      ((hasDerivAt_id x).add_const π))
    have b := ((hB.integral_hasStrictDerivAt 0 (x + -π)).hasDerivAt.comp x
      ((hasDerivAt_id x).add_const (-π)))
    simp only [← sub_eq_add_neg] at b
    refine HasDerivAt.congr_deriv (a.sub b) ?_
    have hper : ρ (x - π) = ρ (x + π) := by
      have := hp (x - π); rw [show x - π + 2 * π = x + π by ring] at this; exact this.symm
    rw [hper]
    ring
  have hdD : deriv D = fun x => 2 * π * ρ (x + π) := by
    funext x; exact (dD x).deriv
  have h1 : ContDiff ℝ 1 (fun x => 2 * π * ρ (x + π)) := by
    rw [← hdD]
    have := (contDiff_succ_iff_deriv (n := 1)).1 (hD2.of_le (le_of_eq (by norm_num)))
    exact this.2.2
  have hdiff : Differentiable ℝ (fun x => 2 * π * ρ (x + π)) := h1.differentiable (by norm_num)
  intro y
  have : ρ = fun z => (2 * π * ρ ((z - π) + π)) / (2 * π) := by
    funext z; rw [sub_add_cancel]; field_simp
  rw [this]
  exact ((hdiff (y - π)).comp y ((differentiableAt_id).sub_const π)).div_const _

lemma abs_sin_not_diff : ¬ DifferentiableAt ℝ (fun y => |sin y|) 0 := by
  intro h
  apply not_differentiableAt_abs_zero
  have ha : DifferentiableAt ℝ arcsin 0 :=
    (hasDerivAt_arcsin (by norm_num) (by norm_num)).differentiableAt
  have h' : DifferentiableAt ℝ (fun y => |sin y|) (arcsin 0) := by rwa [arcsin_zero]
  have hc := (h'.comp 0 ha : DifferentiableAt ℝ ((fun y => |sin y|) ∘ arcsin) 0)
  apply hc.congr_of_eventuallyEq
  have : Set.Ioo (-1 : ℝ) 1 ∈ nhds (0:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [this] with y hy
  simp [Function.comp, sin_arcsin hy.1.le hy.2.le]

lemma int_abs_sin : (∫ y in (0 : ℝ)..2 * π, |sin y| / 4) = 1 := by
  have h1 : (∫ y in (0 : ℝ)..π, |sin y|) = ∫ y in (0:ℝ)..π, sin y := by
    apply integral_congr
    intro y hy
    rw [Set.uIcc_of_le pi_pos.le] at hy
    exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2)
  have h2 : (∫ y in π..2 * π, |sin y|) = ∫ y in π..2 * π, -sin y := by
    apply integral_congr
    intro y hy
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hy
    apply abs_of_nonpos
    have := sin_nonpos_of_nonpos_of_neg_pi_le (x := y - 2 * π) (by linarith [hy.2])
      (by linarith [hy.1])
    rwa [sin_sub_two_pi] at this
  have hcont : Continuous (fun y => |sin y|) := by fun_prop
  rw [integral_div, ← integral_add_adjacent_intervals (hcont.intervalIntegrable 0 π)
    (hcont.intervalIntegrable π (2 * π)), h1, h2, integral_neg, integral_sin, integral_sin]
  simp [cos_two_pi]
  norm_num

theorem key : ∃ ρ : ℝ → ℝ, Continuous ρ ∧ Function.Periodic ρ (2 * Real.pi) ∧
    (∀ y, 0 ≤ ρ y) ∧ (∫ y in (0 : ℝ)..2 * Real.pi, ρ y) = 1 ∧
    ¬ ContDiff ℝ 3 (fun x => ∫ t in (-Real.pi)..Real.pi, t ^ 2 * ρ (x + t)) := by
  have hc : Continuous (fun y => |sin y| / 4) := by fun_prop
  have hp : Function.Periodic (fun y => |sin y| / 4) (2 * π) := by
    intro y; simp [sin_add_two_pi]
  refine ⟨fun y => |sin y| / 4, hc, hp, fun y => by positivity, int_abs_sin, fun h3 => ?_⟩
  have := key_general _ hc hp int_abs_sin h3 0
  apply abs_sin_not_diff
  have e : (fun y => |sin y|) = fun y => 4 * (|sin y| / 4) := by funext y; ring
  rw [e]
  exact this.const_mul 4

end OMA.P_mo_466163

theorem OMA.solution : type_of% @OMA.S_mo_466163.main := OMA.P_mo_466163.key
