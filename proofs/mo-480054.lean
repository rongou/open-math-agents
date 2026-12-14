import OMAStatements.S_mo_480054
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open Set Filter Topology MeasureTheory intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_480054.main := by
  intro L M u ux ut Au V V' hL hM hu_cont hut_cont hux_cont hAu_cont hV_cont hV'_cont
    hut hux hV hV'_bdd hbc hdiss hpde
  let E : ℝ → ℝ := fun s => ∫ x in (0 : ℝ)..L, (u s x) ^ 2
  -- Step 1: Derivative of E(t) via Leibniz rule
  have hE_leibniz : ∀ t : ℝ,
      HasDerivAt E (∫ x in (0 : ℝ)..L, 2 * u t x * ut t x) t := by
    intro t
    let F : ℝ → ℝ → ℝ := fun s x => (u s x) ^ 2
    let F' : ℝ → ℝ → ℝ := fun s x => 2 * u s x * ut s x
    have hF'_cont : Continuous (fun q : ℝ × ℝ => F' q.1 q.2) := by
      unfold F'
      fun_prop
    have hcomp : IsCompact (Icc (t - 1) (t + 1) ×ˢ Icc (0 : ℝ) L) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF'_cont.continuousOn
    have hs : Icc (t - 1) (t + 1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := fun _ => C) (μ := volume) (a := (0 : ℝ)) (b := L)
      hs
      (Filter.Eventually.of_forall fun s =>
        ((hu_cont.comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable)
      (((hu_cont.comp (continuous_const.prodMk continuous_id)).pow 2).intervalIntegrable 0 L)
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x hx s hs' => by
        have hx' : x ∈ Icc (0 : ℝ) L := by
          rw [uIoc_of_le (le_of_lt hL)] at hx
          exact ⟨le_of_lt hx.1, hx.2⟩
        exact hC (s, x) ⟨hs', hx'⟩)
      (continuous_const.intervalIntegrable 0 L)
      (Filter.Eventually.of_forall fun x _ s _ => by
        have hd : HasDerivAt (fun r => (u r x) ^ 2) (((2 : ℕ) : ℝ) * (u s x) ^ (2 - 1) * ut s x) s :=
          (hut s x).pow 2
        simpa [F, F'] using hd)).2
  -- Step 2: Integration by parts for transport term + PDE substitution
  have hE_deriv : ∀ t : ℝ,
      HasDerivAt E
        ((∫ x in (0 : ℝ)..L, V' x * (u t x) ^ 2) -
          2 * (∫ x in (0 : ℝ)..L, u t x * Au t x)) t := by
    intro t
    have hu_t_cont : Continuous (fun x => u t x) :=
      hu_cont.comp (continuous_const.prodMk continuous_id)
    have hibp : (∫ x in (0 : ℝ)..L, V x * (2 * u t x * ux t x)) =
        -(∫ x in (0 : ℝ)..L, V' x * (u t x) ^ 2) := by
      have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (a := (0 : ℝ)) (b := L)
        (u := V) (u' := V')
        (v := fun x => (u t x) ^ 2) (v' := fun x => 2 * u t x * ux t x)
        hV_cont.continuousOn
        (hu_t_cont.pow 2).continuousOn
        (fun x _ => hV x)
        (fun x _ => by
          have hd : HasDerivAt (fun y => (u t y) ^ 2)
              (((2 : ℕ) : ℝ) * (u t x) ^ (2 - 1) * ux t x) x := (hux t x).pow 2
          simpa using hd)
        (hV'_cont.intervalIntegrable 0 L)
        ((by fun_prop : Continuous _).intervalIntegrable 0 L)
      rw [hbc t, sub_self, zero_sub] at h1
      exact h1
    have hsplit : (∫ x in (0 : ℝ)..L, 2 * u t x * ut t x) =
        (∫ x in (0 : ℝ)..L, V' x * (u t x) ^ 2) - 2 * (∫ x in (0 : ℝ)..L, u t x * Au t x) := by
      have hrew : (fun x => 2 * u t x * ut t x) =
          fun x => -(V x * (2 * u t x * ux t x)) + (-2) * (u t x * Au t x) := by
        ext x
        have := hpde t x
        have hut_eq : ut t x = -(V x * ux t x) - Au t x := by linarith
        rw [hut_eq]
        ring
      have hint1 : IntervalIntegrable (fun x => -(V x * (2 * u t x * ux t x))) volume 0 L :=
        (by fun_prop : Continuous _).intervalIntegrable 0 L
      have hint2 : IntervalIntegrable (fun x => (-2 : ℝ) * (u t x * Au t x)) volume 0 L :=
        (by fun_prop : Continuous _).intervalIntegrable 0 L
      rw [hrew, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul, hibp]
      ring
    rw [← hsplit]
    exact hE_leibniz t
  -- Step 3: Differential inequality E'(t) ≤ M E(t)
  have hE_ineq : ∀ t : ℝ, deriv E t ≤ M * E t := by
    intro t
    rw [(hE_deriv t).deriv]
    have hu_t_cont : Continuous (fun x => u t x) :=
      hu_cont.comp (continuous_const.prodMk continuous_id)
    have hV_le : (∫ x in (0 : ℝ)..L, V' x * (u t x) ^ 2) ≤ M * E t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (le_of_lt hL)
        ((hV'_cont.mul (hu_t_cont.pow 2)).intervalIntegrable 0 L)
        ((continuous_const.mul (hu_t_cont.pow 2)).intervalIntegrable 0 L)
        fun x hx => ?_
      have hVx : V' x ≤ M := (abs_le.mp (hV'_bdd x hx)).2
      exact mul_le_mul_of_nonneg_right hVx (sq_nonneg _)
    have hd := hdiss t
    linarith
  refine ⟨fun t => ⟨hE_deriv t, hE_ineq t⟩, ?_⟩
  -- Step 4: Grönwall E(t) ≤ exp(M t) E(0) for t ≥ 0
  intro t ht
  let G : ℝ → ℝ := fun s => Real.exp (-M * s) * E s
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (Real.exp (-M * s) * (deriv E s - M * E s)) s := by
    intro s
    have he : HasDerivAt (fun r => Real.exp (-M * r)) (Real.exp (-M * s) * (-M * 1)) s :=
      ((hasDerivAt_id s).const_mul (-M)).exp
    have hmul := he.mul (hE_deriv s).differentiableAt.hasDerivAt
    have hval : Real.exp (-M * s) * (deriv E s - M * E s) =
        Real.exp (-M * s) * (-M * 1) * E s + Real.exp (-M * s) * deriv E s := by ring
    rw [hval]
    exact hmul
  have hG_anti : Antitone G := by
    apply antitone_of_deriv_nonpos (fun s => (hG_deriv s).differentiableAt)
    intro s
    rw [(hG_deriv s).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
      (sub_nonpos.mpr (hE_ineq s))
  have hGle : Real.exp (-M * t) * E t ≤ E 0 := by
    have := hG_anti ht
    simpa [G] using this
  have hmul := mul_le_mul_of_nonneg_left hGle (le_of_lt (Real.exp_pos (M * t)))
  rw [← mul_assoc, ← Real.exp_add] at hmul
  have hzero : M * t + -M * t = 0 := by ring
  rw [hzero, Real.exp_zero, one_mul] at hmul
  exact hmul
