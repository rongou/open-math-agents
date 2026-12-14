import OMAStatements.S_mo_441587
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

open MeasureTheory
open OMA.S_mo_441587

private lemma norm_exp_kernel (t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ = 1 := by
  have h : (2 * Real.pi * Complex.I * t : ℂ) = ↑(2 * Real.pi * t) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma integrable_prod_conv {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    Integrable (fun p : ℝ × ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * p.1 * ξ) * (f p.2 * g (p.1 - p.2)))
      (volume.prod volume) := by
  have hfg : Integrable (fun q : ℝ × ℝ => f q.2 * g q.1) (volume.prod volume) := by
    simpa [mul_comm] using hg.mul_prod hf
  have hsub : MeasurePreserving (fun p : ℝ × ℝ => (p.1 - p.2, p.2))
      (volume.prod volume) (volume.prod volume) :=
    measurePreserving_sub_prod volume volume
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
      measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd }
  have hbase : Integrable (fun p : ℝ × ℝ => f p.2 * g (p.1 - p.2)) (volume.prod volume) :=
    (hsub.integrable_comp_emb e.measurableEmbedding).mpr hfg
  have hmeas : Measurable (fun p : ℝ × ℝ => Complex.exp (2 * Real.pi * Complex.I * p.1 * ξ)) := by
    fun_prop
  refine hbase.norm.mono' (hmeas.aestronglyMeasurable.mul hbase.aestronglyMeasurable) ?_
  filter_upwards with p
  have h1 : (2 * Real.pi * Complex.I * p.1 * ξ : ℂ) = 2 * Real.pi * Complex.I * ↑(p.1 * ξ) := by
    push_cast; ring
  rw [norm_mul, h1, norm_exp_kernel, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_441587.main := by
  intro f g hf hg ξ
  unfold fourier conv
  have h1 : (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * x * ξ) * ∫ y : ℝ, f y * g (x - y)) =
      (fun x : ℝ => ∫ y : ℝ, Complex.exp (2 * Real.pi * Complex.I * x * ξ) * (f y * g (x - y))) := by
    ext x
    rw [← integral_const_mul]
  rw [h1, integral_integral_swap (integrable_prod_conv hf hg ξ)]
  have h2 : (fun y : ℝ => ∫ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * x * ξ) * (f y * g (x - y))) =
      (fun y : ℝ => (Complex.exp (2 * Real.pi * Complex.I * y * ξ) * f y) *
        ∫ u : ℝ, Complex.exp (2 * Real.pi * Complex.I * u * ξ) * g u) := by
    ext y
    have hshift :
        (∫ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * x * ξ) * (f y * g (x - y))) =
        (∫ u : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((u : ℂ) + y) * ξ) * (f y * g u)) := by
      have := integral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * x * ξ) * (f y * g (x - y))) y
      simpa [add_sub_cancel_right] using this.symm
    rw [hshift, ← integral_const_mul]
    congr 1; ext u
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((u : ℂ) + y) * ξ) =
        Complex.exp (2 * Real.pi * Complex.I * y * ξ) *
        Complex.exp (2 * Real.pi * Complex.I * u * ξ) := by
      rw [← Complex.exp_add]
      congr 1; ring
    rw [hexp]; ring
  rw [h2, integral_mul_const]
