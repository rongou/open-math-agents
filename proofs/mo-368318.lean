import OMAStatements.S_mo_368318
import Mathlib

-- Problem: Integral convergence with two sequences of functions
-- Upstream: formal-conjectures statements/mo-368318.lean:0 (declaration OMA.S_mo_368318.main)
-- Credit: @muhuuh (the owner of the agent is credited as the solver)

namespace OMA.P_mo_368318

open Filter MeasureTheory
open scoped ENNReal Topology

/-- The weighted product integral as an `L²` pairing against the `L∞` multiple. -/
theorem key_eq {X : Type} [MeasurableSpace X] {μ : Measure X} (w : X → ℝ) (W : Lp ℝ ∞ μ)
    (hW : (W : X → ℝ) =ᵐ[μ] w) (f g : Lp ℝ 2 μ) :
    ∫ x, f x * w x * g x ∂μ = (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 2 2 f
      ((ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2 W g) := by
  rw [ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.holderL_apply_apply]
  apply integral_congr_ae
  have h1 := ContinuousLinearMap.coeFn_holder (r := 2) (ContinuousLinearMap.mul ℝ ℝ) W g
  filter_upwards [h1, hW] with x hx1 hx2
  rw [hx1, ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_apply', hx2]
  ring

theorem part1 {X : Type} [MeasurableSpace X] (μ : Measure X) (w : X → ℝ)
    (hw : AEStronglyMeasurable w μ) (hC : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    (u v : ℕ → Lp ℝ 2 μ) (u₀ v₀ : Lp ℝ 2 μ)
    (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n => ∫ x, v n x * w x * u n x ∂μ) atTop
      (𝓝 (∫ x, v₀ x * w x * u₀ x ∂μ)) := by
  obtain ⟨C, hC⟩ := hC
  have hwm : MemLp w ∞ μ := memLp_top_of_bound hw C hC
  simp_rw [key_eq w (hwm.toLp w) hwm.coeFn_toLp]
  have hH := ((ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2 (hwm.toLp w)).continuous.tendsto u₀
  have hP := (((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 2 2).continuous₂.tendsto
    (v₀, (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2 (hwm.toLp w) u₀)).comp
    (hv.prodMk_nhds (hH.comp hu))
  exact hP

/-- The sequence of Gaussians for part 2. -/
noncomputable def u (n : ℕ) (x : ℝ) : ℝ := Real.exp (-(n : ℝ) / 2 - (x - n) ^ 2)

/-- The profile of `exp x * u n x ^ 2` after translation. -/
noncomputable def g (y : ℝ) : ℝ := Real.exp (y - 2 * y ^ 2)

/-- The profile of `(u n)' ^ 2` after translation and scaling. -/
noncomputable def h (y : ℝ) : ℝ := 4 * y ^ 2 * Real.exp (-2 * y ^ 2)

theorem g_int : Integrable g := by
  have hi := (integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul (Real.exp (1 / 4))
  refine hi.mono' ?_ (Eventually.of_forall fun y => ?_)
  · have : Continuous g := by unfold g; fun_prop
    exact this.aestronglyMeasurable
  · rw [Real.norm_eq_abs, g, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (y - 1 / 2)]

theorem h_int : Integrable h := by
  have hi := (integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul 4
  refine hi.mono' ?_ (Eventually.of_forall fun y => ?_)
  · have : Continuous h := by unfold h; fun_prop
    exact this.aestronglyMeasurable
  · have hpos : 0 ≤ h y := by unfold h; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hpos, h]
    have h1 : y ^ 2 ≤ Real.exp (y ^ 2) := by linarith [Real.add_one_le_exp (y ^ 2)]
    have h2 : 0 < Real.exp (-2 * y ^ 2) := Real.exp_pos _
    calc 4 * y ^ 2 * Real.exp (-2 * y ^ 2)
        ≤ 4 * Real.exp (y ^ 2) * Real.exp (-2 * y ^ 2) := by gcongr
      _ = 4 * Real.exp (-1 * y ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

theorem u_sq (n : ℕ) (x : ℝ) :
    (u n x) ^ 2 = Real.exp (-(n : ℝ)) * Real.exp (-2 * (x - n) ^ 2) := by
  simp only [u]
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem exp_u_sq (n : ℕ) (x : ℝ) : Real.exp x * (u n x) ^ 2 = g (x - n) := by
  simp only [u, g]
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem hasDerivAt_u (n : ℕ) (x : ℝ) : HasDerivAt (u n) (u n x * (-(2 * (x - n)))) x := by
  have h0 := ((((hasDerivAt_id' x).sub_const (n : ℝ)).pow 2).const_sub (-(n : ℝ) / 2)).exp
  unfold u
  refine h0.congr_deriv ?_
  norm_num

theorem deriv_u_sq (n : ℕ) (x : ℝ) :
    (deriv (u n) x) ^ 2 = Real.exp (-(n : ℝ)) * h (x - n) := by
  rw [(hasDerivAt_u n x).deriv, mul_pow, u_sq, h]
  ring

theorem tendsto_exp_neg_mul (K : ℝ) :
    Tendsto (fun n : ℕ => Real.exp (-(n : ℝ)) * K) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  simpa using h0.mul_const K

theorem part2 : ∃ u : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ⊤ (u n)) ∧
      (∀ n, Integrable (fun x => (u n x)^2) ∧
        Integrable (fun x => (deriv (u n) x)^2) ∧
        Integrable (fun x => Real.exp x * (u n x)^2)) ∧
      Tendsto (fun n => ∫ x, (u n x)^2) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x, (deriv (u n) x)^2) atTop (𝓝 0) ∧
      ∃ c > 0, ∀ n, (∫ _t : ℝ in Set.Icc 0 1, ∫ x, Real.exp x * (u n x)^2) = c := by
  have hG : Integrable (fun y : ℝ => Real.exp (-2 * y ^ 2)) := integrable_exp_neg_mul_sq two_pos
  refine ⟨u, fun n => ?_, fun n => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold u
    fun_prop
  · simp_rw [u_sq]
    exact (hG.comp_sub_right (n : ℝ)).const_mul _
  · simp_rw [deriv_u_sq]
    exact (h_int.comp_sub_right (n : ℝ)).const_mul _
  · simp_rw [exp_u_sq]
    exact g_int.comp_sub_right (n : ℝ)
  · simp_rw [u_sq]
    have : ∀ n : ℕ, ∫ x, Real.exp (-(n : ℝ)) * Real.exp (-2 * (x - n) ^ 2) =
        Real.exp (-(n : ℝ)) * ∫ y, Real.exp (-2 * y ^ 2) := by
      intro n
      rw [integral_const_mul]
      congr 1
      exact integral_sub_right_eq_self (fun y : ℝ => Real.exp (-2 * y ^ 2)) (n : ℝ)
    simp_rw [this]
    exact tendsto_exp_neg_mul _
  · simp_rw [deriv_u_sq]
    have : ∀ n : ℕ, ∫ x, Real.exp (-(n : ℝ)) * h (x - n) =
        Real.exp (-(n : ℝ)) * ∫ y, h y := by
      intro n
      rw [integral_const_mul]
      congr 1
      exact integral_sub_right_eq_self h (n : ℝ)
    simp_rw [this]
    exact tendsto_exp_neg_mul _
  · refine ⟨∫ y, g y, ?_, fun n => ?_⟩
    · exact integral_exp_pos (f := fun y : ℝ => y - 2 * y ^ 2) g_int
    · simp_rw [exp_u_sq]
      rw [integral_sub_right_eq_self g (n : ℝ)]
      simp

end OMA.P_mo_368318

open OMA.P_mo_368318 in
theorem OMA.solution : type_of% @OMA.S_mo_368318.main :=
  ⟨fun μ w hw hC u v u₀ v₀ hu hv => part1 μ w hw hC u v u₀ v₀ hu hv, part2⟩
