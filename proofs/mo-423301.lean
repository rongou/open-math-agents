import OMAStatements.S_mo_423301
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
Proof of the classical-to-very-weak Fokker-Planck identity on `[0, R]`:
1. For each `s ∈ [0, t]`, integrate by parts once on the drift term `f * ∂_x(b p)` and twice on
   the diffusion term `(1/2) f * ∂_{xx}(σ² p)`; all boundary terms vanish by `f(0) = 0`,
   `p(s, 0) = 0`, `p(s, R) = 0`, and `q_x(s, R) = 0`.
2. For each `x ∈ [0, R]`, write `f(x) (p(t, x) - ρ(x)) = ∫_0^t f(x) p_t(s, x) ds` via FTC.
3. Swap the `x` and `s` integrals on `[0, R] × [0, t]` via `MeasureTheory.integral_integral_swap`
   (using continuity of `(s, x) ↦ f(x) p_t(s, x)` on the compact rectangle `[0, t] × [0, R]`)
   and substitute step 1.
-/

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_423301.main := by
  intro R t p p_t b σ q_x q_xx bp_x ρ f f' f'' hR ht hf0 hf hf' hf'c hf''c
    hp_t hq_x hq_xx hbp_x hq_xc hq_xxc hbp_xc hp_tc hpde hinit hbdry
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) R) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hspatial : ∀ s ∈ Set.Icc (0 : ℝ) t,
      (∫ x in (0 : ℝ)..R, f x * p_t s x) =
      ∫ x in (0 : ℝ)..R, (b s x * f' x + (σ s x) ^ 2 / 2 * f'' x) * p s x := by
    intro s hs
    have hbp_cont : ContinuousOn (fun x => b s x * p s x) (Set.Icc (0 : ℝ) R) :=
      fun x hx => (hbp_x s hs x hx).continuousAt.continuousWithinAt
    have hq_cont : ContinuousOn (fun x => (σ s x) ^ 2 * p s x) (Set.Icc (0 : ℝ) R) :=
      fun x hx => (hq_x s hs x hx).continuousAt.continuousWithinAt
    have h1 : (∫ x in (0 : ℝ)..R, f x * bp_x s x) =
        -(∫ x in (0 : ℝ)..R, f' x * (b s x * p s x)) := by
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun x hx => hf x (by rwa [Set.uIcc_of_le hR] at hx))
        (fun x hx => hbp_x s hs x (by rwa [Set.uIcc_of_le hR] at hx))
        (by apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hR])
        (by apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hR]; exact hbp_xc s hs)
      rw [hf0, (hbdry s hs).2.1] at hibp
      linarith
    have h2 : (∫ x in (0 : ℝ)..R, f x * q_xx s x) =
        -(∫ x in (0 : ℝ)..R, f' x * q_x s x) := by
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun x hx => hf x (by rwa [Set.uIcc_of_le hR] at hx))
        (fun x hx => hq_xx s hs x (by rwa [Set.uIcc_of_le hR] at hx))
        (by apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hR])
        (by apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hR]; exact hq_xxc s hs)
      rw [hf0, (hbdry s hs).2.2] at hibp
      linarith
    have h3 : (∫ x in (0 : ℝ)..R, f' x * q_x s x) =
        -(∫ x in (0 : ℝ)..R, f'' x * ((σ s x) ^ 2 * p s x)) := by
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun x hx => hf' x (by rwa [Set.uIcc_of_le hR] at hx))
        (fun x hx => hq_x s hs x (by rwa [Set.uIcc_of_le hR] at hx))
        (by apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hR])
        (by apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hR]; exact hq_xc s hs)
      rw [(hbdry s hs).1, (hbdry s hs).2.1] at hibp
      simp only [mul_zero, sub_self, zero_sub] at hibp
      exact hibp
    have hint_qxx : IntervalIntegrable (fun x => (1 / 2 : ℝ) * (f x * q_xx s x)) volume 0 R := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hR]
      exact continuousOn_const.mul (hf_cont.mul (hq_xxc s hs))
    have hint_bpx : IntervalIntegrable (fun x => f x * bp_x s x) volume 0 R := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hR]
      exact hf_cont.mul (hbp_xc s hs)
    have hint_rhs1 : IntervalIntegrable (fun x => b s x * f' x * p s x) volume 0 R := by
      have hEq : (fun x => b s x * f' x * p s x) = fun x => f' x * (b s x * p s x) := by
        ext x; ring
      rw [hEq]
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hR]
      exact hf'c.mul hbp_cont
    have hint_rhs2 : IntervalIntegrable (fun x => (σ s x) ^ 2 / 2 * f'' x * p s x) volume 0 R := by
      have hEq : (fun x => (σ s x) ^ 2 / 2 * f'' x * p s x) =
          fun x => (1 / 2 : ℝ) * (f'' x * ((σ s x) ^ 2 * p s x)) := by
        ext x; ring
      rw [hEq]
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hR]
      exact continuousOn_const.mul (hf''c.mul hq_cont)
    have hlhs_eq : (∫ x in (0 : ℝ)..R, f x * p_t s x) =
        (∫ x in (0 : ℝ)..R, ((1 / 2 : ℝ) * (f x * q_xx s x) - f x * bp_x s x)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hR] at hx
      rw [hpde s hs x hx]
      ring
    rw [hlhs_eq, intervalIntegral.integral_sub hint_qxx hint_bpx,
      intervalIntegral.integral_const_mul, h2, h3, h1]
    have hrhs_eq : (∫ x in (0 : ℝ)..R, (b s x * f' x + (σ s x) ^ 2 / 2 * f'' x) * p s x) =
        (∫ x in (0 : ℝ)..R, (b s x * f' x * p s x + (σ s x) ^ 2 / 2 * f'' x * p s x)) := by
      refine intervalIntegral.integral_congr fun x _ => by ring
    rw [hrhs_eq, intervalIntegral.integral_add hint_rhs1 hint_rhs2]
    have hterm1 : (∫ x in (0 : ℝ)..R, b s x * f' x * p s x) =
        ∫ x in (0 : ℝ)..R, f' x * (b s x * p s x) :=
      intervalIntegral.integral_congr fun x _ => by ring
    have hterm2 : (∫ x in (0 : ℝ)..R, (σ s x) ^ 2 / 2 * f'' x * p s x) =
        (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..R, f'' x * ((σ s x) ^ 2 * p s x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => by ring
    rw [hterm1, hterm2]
    ring
  have hftc : ∀ x ∈ Set.Icc (0 : ℝ) R,
      f x * (p t x - ρ x) = ∫ s in (0 : ℝ)..t, f x * p_t s x := by
    intro x hx
    have hpt_x : ContinuousOn (fun s => p_t s x) (Set.Icc (0 : ℝ) t) := by
      have hcomp := hp_tc.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
        (fun s hs => Set.mk_mem_prod hs hx)
      exact hcomp
    have hint : IntervalIntegrable (fun s => p_t s x) volume 0 t := by
      apply ContinuousOn.intervalIntegrable
      rwa [Set.uIcc_of_le ht]
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hp_t s (by rwa [Set.uIcc_of_le ht] at hs) x hx) hint
    rw [hinit x hx] at hsub
    rw [← hsub, intervalIntegral.integral_const_mul]
  have hstep1 : (∫ x in (0 : ℝ)..R, f x * (p t x - ρ x)) =
      ∫ x in (0 : ℝ)..R, ∫ s in (0 : ℝ)..t, f x * p_t s x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hR] at hx
    exact hftc x hx
  have hint_prod : IntegrableOn (fun z : ℝ × ℝ => f z.2 * p_t z.1 z.2)
      (Set.Ioc (0 : ℝ) t ×ˢ Set.Ioc (0 : ℝ) R) (volume.prod volume) := by
    have hcont_prod : ContinuousOn (fun z : ℝ × ℝ => f z.2 * p_t z.1 z.2)
        (Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) R) := by
      have hf2 : ContinuousOn (fun z : ℝ × ℝ => f z.2)
          (Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) R) :=
        hf_cont.comp continuous_snd.continuousOn (fun z hz => hz.2)
      exact hf2.mul hp_tc
    have hint_icc : IntegrableOn (fun z : ℝ × ℝ => f z.2 * p_t z.1 z.2)
        (Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) R) (volume.prod volume) :=
      hcont_prod.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact hint_icc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hswap : (∫ x in (0 : ℝ)..R, ∫ s in (0 : ℝ)..t, f x * p_t s x) =
      ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..R, f x * p_t s x := by
    simp only [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le ht]
    exact (MeasureTheory.integral_integral_swap
      (by rw [Measure.prod_restrict]; exact hint_prod)).symm
  rw [hstep1, hswap]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le ht] at hs
  exact hspatial s hs
