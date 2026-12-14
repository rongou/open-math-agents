import OMAStatements.S_mo_32213
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

open MeasureTheory OMA.S_mo_32213

private lemma mulL2_coeFn {X : Type} [MeasurableSpace X] {μ : Measure X}
    (g : X → ℂ) (hg : Measurable g) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, ‖g x‖ ≤ M)
    (f : Lp ℂ 2 μ) :
    (mulL2 g hg M hM hb f : X → ℂ) =ᵐ[μ] fun x => g x * f x :=
  MemLp.coeFn_toLp _

private lemma norm_mulL2_le {X : Type} [MeasurableSpace X] {μ : Measure X}
    (g : X → ℂ) (hg : Measurable g) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, ‖g x‖ ≤ M)
    (f : Lp ℂ 2 μ) :
    ‖mulL2 g hg M hM hb f‖ ≤ M * ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  have h1 : eLpNorm (mulL2 g hg M hM hb f) 2 μ ≤ eLpNorm (fun x => (M : ℂ) * f x) 2 μ := by
    refine (eLpNorm_congr_ae (mulL2_coeFn g hg M hM hb f)).le.trans ?_
    refine eLpNorm_mono_ae (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  have h2 : eLpNorm (fun x => (M : ℂ) * f x) 2 μ = ENNReal.ofReal M * eLpNorm f 2 μ := by
    have hsmul : (fun x => (M : ℂ) * f x) = (M : ℂ) • (f : X → ℂ) := rfl
    rw [hsmul, eLpNorm_const_smul]
    congr 1
    rw [enorm_eq_nnnorm, Complex.nnnorm_real, Real.nnnorm_of_nonneg hM,
      ENNReal.ofReal, Real.toNNReal_of_nonneg hM]
  have h3 : eLpNorm (mulL2 g hg M hM hb f) 2 μ ≤ ENNReal.ofReal M * eLpNorm f 2 μ :=
    h1.trans_eq h2
  have hfin : eLpNorm f 2 μ ≠ ⊤ := (Lp.memLp f).eLpNorm_lt_top.ne
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h3
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at hle

theorem OMA.solution : type_of% @OMA.S_mo_32213.main := by
  intro X _ μ H _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg M hM hb f
    change ‖H.starProjection (mulL2 g hg M hM hb f.1)‖ ≤ M * ‖f.1‖
    exact (Submodule.norm_starProjection_apply_le H _).trans (norm_mulL2_le g hg M hM hb f.1)
  · intro f
    apply Subtype.ext
    change H.starProjection (mulL2 (fun _ => 1) measurable_const 1 zero_le_one _ f.1) = f.1
    have hmul : mulL2 (fun _ => 1) measurable_const 1 zero_le_one (fun _ => by simp) f.1 = f.1 := by
      apply Lp.ext
      filter_upwards [mulL2_coeFn (fun _ => 1) measurable_const 1 zero_le_one
        (fun _ => by simp) f.1] with x hx
      simp [hx]
    rw [hmul, Submodule.starProjection_eq_self_iff.mpr f.2]
  · intro g₁ g₂ hg₁ hg₂ M₁ M₂ hM₁ hM₂ hb₁ hb₂ f
    apply Subtype.ext
    change H.starProjection (mulL2 (fun x => g₁ x + g₂ x) _ _ _ _ f.1) =
      H.starProjection (mulL2 g₁ _ _ _ _ f.1) + H.starProjection (mulL2 g₂ _ _ _ _ f.1)
    rw [← map_add]
    congr 1
    apply Lp.ext
    filter_upwards [
      mulL2_coeFn (fun x => g₁ x + g₂ x) (hg₁.add hg₂) (M₁ + M₂) (add_nonneg hM₁ hM₂)
        (fun x => (norm_add_le _ _).trans (add_le_add (hb₁ x) (hb₂ x))) f.1,
      mulL2_coeFn g₁ hg₁ M₁ hM₁ hb₁ f.1,
      mulL2_coeFn g₂ hg₂ M₂ hM₂ hb₂ f.1,
      Lp.coeFn_add (mulL2 g₁ hg₁ M₁ hM₁ hb₁ f.1) (mulL2 g₂ hg₂ M₂ hM₂ hb₂ f.1)]
      with x hx hx₁ hx₂ hadd
    rw [hx, hadd, Pi.add_apply, hx₁, hx₂, add_mul]
  · intro g hg M hM hb f₁ f₂
    change @inner ℂ (Lp ℂ 2 μ) _ (H.starProjection (mulL2 g hg M hM hb f₁.1)) f₂.1 =
      @inner ℂ (Lp ℂ 2 μ) _ f₁.1
        (H.starProjection (mulL2 (fun x => starRingEnd ℂ (g x)) _ _ _ _ f₂.1))
    rw [Submodule.inner_starProjection_left_eq_right H,
      Submodule.starProjection_eq_self_iff.mpr f₂.2,
      ← Submodule.inner_starProjection_left_eq_right H,
      Submodule.starProjection_eq_self_iff.mpr f₁.2,
      L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [
      mulL2_coeFn g hg M hM hb f₁.1,
      mulL2_coeFn (fun x => starRingEnd ℂ (g x)) (Complex.continuous_conj.measurable.comp hg)
        M hM (fun x => by simpa using hb x) f₂.1] with x hx₁ hx₂
    rw [hx₁, hx₂]
    simp only [RCLike.inner_apply, map_mul]
    ring
