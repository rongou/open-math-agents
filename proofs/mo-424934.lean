import OMAStatements.S_mo_424934
import Mathlib

-- Problem: Conditions for equivalence of RKHS norm and L^2(P) norm
-- Upstream: formal-conjectures statements/mo-424934.lean:0 (declaration OMA.S_mo_424934.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- T is the adjoint of J (reproducing property), so T J is a compact operator that is bounded
-- below when the norms are equivalent; then the unit ball is compact (Riesz). The converse is
-- the antilipschitz property of injective linear maps on finite-dimensional spaces.

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_424934.main := by
  intro X H _ _ _ _ _ P _ J hJ hinj T hT hcomp
  constructor
  · rintro ⟨C, hC, hb⟩
    have key : ∀ x y : X, RKHS.kernel H x y (1:ℝ)
        = inner ℝ (RKHS.kerFun H x (1:ℝ)) (RKHS.kerFun H y (1:ℝ)) := by
      intro x y
      rw [RKHS.kerFun_inner, RKHS.kerFun_apply]; simp
    have hsym : ∀ x y : X, RKHS.kernel H x y (1:ℝ) = RKHS.kernel H y x (1:ℝ) := by
      intro x y; rw [key, key, real_inner_comm]
    have hadj : ∀ g : Lp ℝ 2 P, T g = (ContinuousLinearMap.adjoint J) g := by
      intro g
      apply RKHS.ext
      intro x
      rw [hT g x]
      have h1 : ((ContinuousLinearMap.adjoint J) g) x
          = inner ℝ (RKHS.kerFun H x (1:ℝ)) ((ContinuousLinearMap.adjoint J) g) := by
        rw [RKHS.kerFun_inner]; simp
      rw [h1, ContinuousLinearMap.adjoint_inner_right, MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hJ (RKHS.kerFun H x 1)] with y hy
      rw [hy, RKHS.kerFun_apply, hsym x y]
      simp [mul_comm]
    have hA : IsCompactOperator (T ∘L J) := hcomp.comp_clm J
    have hlow : ∀ f : H, ‖f‖ ≤ (C^2) * ‖(T ∘L J) f‖ := by
      intro f
      have h1 : ‖J f‖^2 = inner ℝ ((T ∘L J) f) f := by
        rw [ContinuousLinearMap.comp_apply, hadj, ContinuousLinearMap.adjoint_inner_left,
          real_inner_self_eq_norm_sq]
      have h2 : inner ℝ ((T ∘L J) f) f ≤ ‖(T ∘L J) f‖ * ‖f‖ := real_inner_le_norm _ _
      have h3 := hb f
      have h4 : ‖f‖^2 ≤ C^2 * ‖J f‖^2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h3 2
      rcases eq_or_lt_of_le (norm_nonneg f) with h0 | h0
      · rw [← h0]; positivity
      · have h5 : ‖f‖ * ‖f‖ ≤ (C^2 * ‖(T ∘L J) f‖) * ‖f‖ := by nlinarith [sq_nonneg C]
        exact le_of_mul_le_mul_right h5 h0
    have hanti : AntilipschitzWith ⟨C^2, by positivity⟩ (T ∘L J) :=
      ContinuousLinearMap.antilipschitz_of_bound _ hlow
    have hemb := hanti.isClosedEmbedding (T ∘L J).uniformContinuous
    obtain ⟨K, hK, hsub⟩ := hA.image_closedBall_subset_compact 1
    have hball : IsCompact (Metric.closedBall (0:H) 1) :=
      (hemb.isCompact_preimage hK).of_isClosed_subset Metric.isClosed_closedBall
        (fun f hf => hsub ⟨f, hf, rfl⟩)
    exact FiniteDimensional.of_isCompact_closedBall ℝ one_pos hball
  · intro hfd
    obtain ⟨K, hK, hanti⟩ := LinearMap.exists_antilipschitzWith (J : H →ₗ[ℝ] Lp ℝ 2 P)
      (LinearMap.ker_eq_bot.mpr hinj)
    refine ⟨K, by exact_mod_cast hK, fun f => ?_⟩
    have := hanti.le_mul_dist f 0
    simpa [dist_eq_norm] using this
