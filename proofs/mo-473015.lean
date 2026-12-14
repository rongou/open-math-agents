import OMAStatements.S_mo_473015
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory Set

lemma W8_deriv_periodic (g : ℝ → ℝ) (hg : ∀ x, g (x + 1) = g x) (x : ℝ) :
    deriv g (x + 1) = deriv g x := by
  have h1 : (fun t => g (t + 1)) = g := funext hg
  have h2 := deriv_comp_add_const g 1 x
  rw [h1] at h2
  exact h2.symm

lemma W8_ibp (g : ℝ → ℝ) (hg : ∀ x, g (x + 1) = g x) (hd : Differentiable ℝ g)
    (hdd : Differentiable ℝ (fun y => deriv g y))
    (hc : Continuous (fun x => deriv (fun y => deriv g y) x)) (a : ℝ) :
    ∫ x in a..a+1, g x * deriv (fun y => deriv g y) x =
      - ∫ x in a..a+1, deriv g x * deriv g x := by
  have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := a + 1)
    (u := g) (u' := fun y => deriv g y) (v := fun y => deriv g y)
    (v' := fun x => deriv (fun y => deriv g y) x)
    (fun x _ => (hd x).hasDerivAt) (fun x _ => (hdd x).hasDerivAt)
    (hdd.continuous.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  rw [this, hg a, W8_deriv_periodic g hg a]
  ring

lemma W8_fub1 (F : ℝ × ℝ → ℝ) (hF : Continuous F) (a b : ℝ) :
    ∫ z in Ioc a (a+1) ×ˢ Ioc b (b+1), F z = ∫ x in a..a+1, ∫ y in b..b+1, F (x, y) := by
  have hi : IntegrableOn F (Ioc a (a+1) ×ˢ Ioc b (b+1)) ((volume : Measure ℝ).prod volume) :=
    (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [Measure.volume_eq_prod, setIntegral_prod F hi]
  simp only [intervalIntegral.integral_of_le (show a ≤ a + 1 by linarith),
    intervalIntegral.integral_of_le (show b ≤ b + 1 by linarith)]

lemma W8_fub2 (F : ℝ × ℝ → ℝ) (hF : Continuous F) (a b : ℝ) :
    ∫ z in Ioc a (a+1) ×ˢ Ioc b (b+1), F z = ∫ y in b..b+1, ∫ x in a..a+1, F (x, y) := by
  have h := W8_fub1 (fun z => F z.swap) (hF.comp continuous_swap) b a
  have hsw := setIntegral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (Ioc a (a+1)) (Ioc b (b+1)) F
  rw [Measure.volume_eq_prod, ← hsw, ← Measure.volume_eq_prod, h]
  rfl

lemma W8_const (f : ℝ → ℝ → ℝ)
    (hpx : ∀ x y, f (x + 1) y = f x y) (hpy : ∀ x y, f x (y + 1) = f x y)
    (hdx : ∀ y, Differentiable ℝ (fun x => f x y))
    (hdxx : ∀ y, Differentiable ℝ (fun x => deriv (fun t => f t y) x))
    (hdy : ∀ x, Differentiable ℝ (fun y => f x y))
    (hdyy : ∀ x, Differentiable ℝ (fun y => deriv (fun t => f x t) y))
    (hc : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hcx : Continuous (fun p : ℝ × ℝ => deriv (fun t => f t p.2) p.1))
    (hcy : Continuous (fun p : ℝ × ℝ => deriv (fun t => f p.1 t) p.2))
    (hcxx : Continuous (fun p : ℝ × ℝ => deriv (fun x => deriv (fun t => f t p.2) x) p.1))
    (hcyy : Continuous (fun p : ℝ × ℝ => deriv (fun y => deriv (fun t => f p.1 t) y) p.2))
    (hlap : ∀ x y, deriv (fun t => deriv (fun r => f r y) t) x +
        deriv (fun t => deriv (fun r => f x r) t) y = 0)
    (a b : ℝ) : ∀ p ∈ Ioo a (a+1) ×ˢ Ioo b (b+1), deriv (fun t => f t p.2) p.1 = 0 := by
  have hSm : MeasurableSet (Ioc a (a+1) ×ˢ Ioc b (b+1)) := measurableSet_Ioc.prod measurableSet_Ioc
  have hint : ∀ F : ℝ × ℝ → ℝ, Continuous F → IntegrableOn F (Ioc a (a+1) ×ˢ Ioc b (b+1)) :=
    fun F hF => (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hPc : Continuous (fun p : ℝ × ℝ =>
      f p.1 p.2 * deriv (fun x => deriv (fun t => f t p.2) x) p.1) := hc.mul hcxx
  have hQc : Continuous (fun p : ℝ × ℝ =>
      f p.1 p.2 * deriv (fun y => deriv (fun t => f p.1 t) y) p.2) := hc.mul hcyy
  have hXc : Continuous (fun p : ℝ × ℝ =>
      deriv (fun t => f t p.2) p.1 * deriv (fun t => f t p.2) p.1) := hcx.mul hcx
  have hYc : Continuous (fun p : ℝ × ℝ =>
      deriv (fun t => f p.1 t) p.2 * deriv (fun t => f p.1 t) p.2) := hcy.mul hcy
  have hP : ∫ z in Ioc a (a+1) ×ˢ Ioc b (b+1),
      f z.1 z.2 * deriv (fun x => deriv (fun t => f t z.2) x) z.1 =
      - ∫ z in Ioc a (a+1) ×ˢ Ioc b (b+1),
        deriv (fun t => f t z.2) z.1 * deriv (fun t => f t z.2) z.1 := by
    rw [W8_fub2 _ hPc a b, W8_fub2 _ hXc a b, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun y _ => ?_)
    exact W8_ibp (fun t => f t y) (fun x => hpx x y) (hdx y) (hdxx y)
      (hcxx.comp (continuous_id.prodMk continuous_const)) a
  have hQ : ∫ z in Ioc a (a+1) ×ˢ Ioc b (b+1),
      f z.1 z.2 * deriv (fun y => deriv (fun t => f z.1 t) y) z.2 =
      - ∫ z in Ioc a (a+1) ×ˢ Ioc b (b+1),
        deriv (fun t => f z.1 t) z.2 * deriv (fun t => f z.1 t) z.2 := by
    rw [W8_fub1 _ hQc a b, W8_fub1 _ hYc a b, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    exact W8_ibp (fun t => f x t) (fun y => hpy x y) (hdy x) (hdyy x)
      (hcyy.comp (continuous_const.prodMk continuous_id)) b
  have hX0 : ∫ z in Ioc a (a+1) ×ˢ Ioc b (b+1),
      deriv (fun t => f t z.2) z.1 * deriv (fun t => f t z.2) z.1 = 0 := by
    have h1 : 0 ≤ ∫ z in Ioc a (a+1) ×ˢ Ioc b (b+1),
        deriv (fun t => f t z.2) z.1 * deriv (fun t => f t z.2) z.1 :=
      setIntegral_nonneg hSm (fun z _ => mul_self_nonneg _)
    have h2 : 0 ≤ ∫ z in Ioc a (a+1) ×ˢ Ioc b (b+1),
        deriv (fun t => f z.1 t) z.2 * deriv (fun t => f z.1 t) z.2 :=
      setIntegral_nonneg hSm (fun z _ => mul_self_nonneg _)
    have h3 : (∫ z in Ioc a (a+1) ×ˢ Ioc b (b+1),
        f z.1 z.2 * deriv (fun x => deriv (fun t => f t z.2) x) z.1) +
        (∫ z in Ioc a (a+1) ×ˢ Ioc b (b+1),
        f z.1 z.2 * deriv (fun y => deriv (fun t => f z.1 t) y) z.2) = 0 := by
      rw [← integral_add (hint _ hPc) (hint _ hQc)]
      have : ∀ z : ℝ × ℝ, f z.1 z.2 * deriv (fun x => deriv (fun t => f t z.2) x) z.1 +
          f z.1 z.2 * deriv (fun y => deriv (fun t => f z.1 t) y) z.2 = 0 := by
        intro z
        rw [← mul_add, hlap z.1 z.2, mul_zero]
      simp only [this, integral_zero]
    rw [hP, hQ] at h3
    linarith
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall (fun z => mul_self_nonneg _)) (hint _ hXc)).1 hX0
  have hU : IsOpen (Ioo a (a+1) ×ˢ Ioo b (b+1)) := isOpen_Ioo.prod isOpen_Ioo
  have hae2 := ae_restrict_of_ae_restrict_of_subset
    (prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self) hae
  have heq := Measure.eqOn_open_of_ae_eq hae2 hU hXc.continuousOn continuousOn_const
  intro p hp
  have := heq hp
  exact mul_self_eq_zero.1 this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473015.main) := by
  rintro ⟨s₀, u, hpx, hpy, hreg, hlap, hmix⟩
  have key : ∀ s x, u x 0 s = u 0 0 s := by
    intro s
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hreg s
    have hz : ∀ x, deriv (fun t => u t 0 s) x = 0 := by
      intro x
      exact W8_const (fun x y => u x y s) (fun x y => hpx x y s) (fun x y => hpy x y s)
        h1 h2 h3 h4 h5 h6 h7 h8 h9 (fun x y => hlap x y s) (x - 1/2) (-1/2) (x, 0)
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    intro x
    exact is_const_of_deriv_eq_zero (h1 0) hz x 0
  have hfun : (fun x => deriv (fun s => u x 0 s) s₀) = fun _ => deriv (fun s => u 0 0 s) s₀ := by
    funext x
    congr 1
    funext s
    exact key s x
  rw [hfun, deriv_const] at hmix
  exact zero_ne_one hmix
