import OMAStatements.S_mo_409749
import Mathlib

-- Problem: mo-409749
-- Upstream: https://mathoverflow.net/questions/409749
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_409749

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ComplexOrder RealInnerProductSpace

noncomputable def G {E : Type*} [NormedAddCommGroup E] (x : E) : ℂ :=
  Complex.exp (- (‖x‖ : ℂ) ^ 2 / 2)

theorem pd_finite {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) (x : Fin n → E) (z : Fin n → ℂ) :
    0 ≤ ∑ i, ∑ j, star (z i) * G (x j - x i) * z j := by
  classical
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ := stdGaussian E
  let K (i j : Fin n) (a : E) :=
    star (z i) * Complex.exp ((⟪a, x j - x i⟫ : ℂ) * Complex.I) * z j
  have hK (i j : Fin n) : Integrable (K i j) μ := by
    apply Integrable.of_bound (C := ‖z i‖ * ‖z j‖)
    · apply Continuous.aestronglyMeasurable
      dsimp [K]
      fun_prop
    · apply Filter.Eventually.of_forall
      intro a
      simp [K]
  have heq (i j : Fin n) :
      star (z i) * G (x j - x i) * z j = ∫ a, K i j a ∂μ := by
    rw [G, ← charFun_stdGaussian, charFun_apply]
    simp only [K, integral_mul_const, integral_const_mul, μ]
  have hinner (i : Fin n) : (∑ j, ∫ a, K i j a ∂μ) =
      ∫ a, ∑ j, K i j a ∂μ :=
    (integral_finsetSum _ (fun j _ => hK i j)).symm
  simp_rw [heq, hinner]
  rw [← integral_finsetSum (f := fun i a => ∑ j, K i j a)]
  · apply integral_nonneg
    intro a
    let w (i : Fin n) := Complex.exp ((⟪a, x i⟫ : ℂ) * Complex.I) * z i
    have hw (i j : Fin n) : K i j a = star (w i) * w j := by
      dsimp [K, w]
      rw [inner_sub_right, Complex.ofReal_sub, sub_mul, sub_eq_add_neg, Complex.exp_add]
      simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
        Complex.conj_I, mul_neg]
      ring
    simp_rw [hw, ← Finset.mul_sum, ← Finset.sum_mul, ← star_sum]
    exact star_mul_self_nonneg _
  · intro i hi
    exact integrable_finsetSum _ (fun j hj => hK i j)

theorem pd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    OMA.S_mo_409749.IsPositiveDefinite (G : E → ℂ) := by
  intro n x z
  let U := Submodule.span ℝ (Set.range x)
  have : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  let y (i : Fin n) : U := ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩
  exact pd_finite n y z

abbrev H.{u} := lp (fun _ : ULift.{u} ℕ => ℝ) 2

noncomputable def e (n : ℕ) : H.{u} := lp.single 2 (ULift.up n) 1

theorem norm_e (n : ℕ) : ‖e.{u} n‖ = 1 := by
  rw [e, lp.norm_single (by norm_num)]
  simp

theorem weak_null (f : StrongDual ℝ H.{u}) :
    Tendsto (fun n : ℕ => f (e n)) atTop (nhds 0) := by
  let v := (InnerProductSpace.toDual ℝ H).symm f
  have hf (n : ℕ) : f (e n) = v (ULift.up n) := by
    rw [← InnerProductSpace.toDual_symm_apply, e, lp.inner_single_right]
    simp [v]
  simp_rw [hf]
  have hs : Summable (fun n : ℕ => ‖v (ULift.up n)‖ ^ 2) := by
    have h := (lp.memℓp v).summable (by norm_num)
    simpa [Function.comp_def] using h.comp_injective ULift.up_injective
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hs.tendsto_atTop_zero
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using h

theorem no_measure :
    let : MeasurableSpace (StrongDual ℝ H.{u}) := borel _
    ¬ ∃ μ : Measure (StrongDual ℝ H.{u}), ∀ x : H.{u},
        G x = ∫ f : StrongDual ℝ H.{u}, Complex.exp (Complex.I * (f x : ℂ)) ∂μ := by
  dsimp only
  let : MeasurableSpace (StrongDual ℝ H.{u}) := borel _
  let : BorelSpace (StrongDual ℝ H.{u}) := ⟨rfl⟩
  rintro ⟨μ, hμ⟩
  have hzero : (1 : ℂ) = ∫ _ : StrongDual ℝ H.{u}, (1 : ℂ) ∂μ := by
    simpa [G] using hμ 0
  have hmass : μ.real Set.univ = 1 := by
    rw [integral_const] at hzero
    have h := congrArg Complex.re hzero
    simpa [Complex.smul_re] using h.symm
  have : IsFiniteMeasure μ := by
    rw [isFiniteMeasure_iff, lt_top_iff_ne_top]
    intro h
    simp [measureReal_def, h] at hmass
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun f : StrongDual ℝ H.{u} => Complex.exp (Complex.I * (f (e n) : ℂ))) μ := by
    apply Continuous.aestronglyMeasurable
    have hc : Continuous (fun f : StrongDual ℝ H.{u} => f (e n)) :=
      (ContinuousLinearMap.apply ℝ ℝ (e n)).continuous
    fun_prop
  have ht := tendsto_integral_of_dominated_convergence
    (μ := μ) (F := fun n f => Complex.exp (Complex.I * (f (e n) : ℂ)))
    (f := fun _ => (1 : ℂ)) (fun _ => (1 : ℝ)) hmeas (integrable_const 1)
    (fun n => Filter.Eventually.of_forall (fun f => by simp))
    (Filter.Eventually.of_forall (fun f => by
      have h := Complex.continuous_ofReal.continuousAt.tendsto.comp (weak_null f)
      have h' := tendsto_const_nhds.mul h (a := Complex.I)
      have h'' := Complex.continuous_exp.continuousAt.tendsto.comp h'
      simpa [Function.comp_def] using h''))
  rw [← hzero] at ht
  simp_rw [← hμ, G, norm_e, Complex.ofReal_one, one_pow] at ht
  have heq : Complex.exp (-(1 : ℂ) / 2) = 1 :=
    tendsto_nhds_unique tendsto_const_nhds ht
  have hr : Real.exp (-(1 : ℝ) / 2) = 1 := by
    have h : Complex.ofReal (Real.exp (-(1 : ℝ) / 2)) = Complex.ofReal 1 := by
      push_cast
      simpa using heq
    exact Complex.ofReal_injective h
  have hlt : Real.exp (-(1 : ℝ) / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

theorem counterexample.{u} : ¬ (type_of% @OMA.S_mo_409749.main.{u}) := by
  intro h
  have h0 : G (0 : H.{u}) = 1 := by simp [G]
  have hc : Continuous (G : H.{u} → ℂ) := by
    unfold G
    fun_prop
  obtain ⟨μ, _, _, hμ⟩ := h H.{u} G pd h0 hc
  exact no_measure ⟨μ, hμ⟩


end OMA.Aux_mo_409749

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409749.main) := by
  exact OMA.Aux_mo_409749.counterexample
