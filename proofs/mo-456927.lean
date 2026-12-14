import OMAStatements.S_mo_456927
import Mathlib

-- Credit: @pankajarm

namespace OMA.X456
open OMA.S_mo_456927


theorem pd_symm (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ContDiff ℝ 2 f) (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    pd j (pd i f) x = pd i (pd j f) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have key : ∀ a b : Fin 3, pd b (pd a f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) := by
    intro a b
    unfold pd
    rw [fderiv_clm_apply h1 (differentiableAt_const _)]
    simp
  rw [key, key]
  have hs := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  exact hs _ _

theorem clm_zero (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (h : ∀ j : Fin 3, L (EuclideanSpace.single j 1) = 0) :
    L = 0 := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
  intro j
  simpa using h j

theorem const_zero (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (h : ∀ j x, pd j f x = 0) : f = 0 := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hconst := is_const_of_fderiv_eq_zero hd (fun x => clm_zero _ (fun j => h j x))
  have ht := hc.is_zero_at_infty
  funext x
  have : Filter.Tendsto (fun _ : EuclideanSpace ℝ (Fin 3) => f x) (Filter.cocompact _) (nhds 0) := by
    refine ht.congr ?_
    intro y; exact hconst y x
  simpa using tendsto_nhds_unique tendsto_const_nhds this

theorem core (f : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ) (hfs : ∀ i, ContDiff ℝ 2 (f i))
    (hfc : ∀ i, HasCompactSupport (f i))
    (hdiv : ∀ x, ∑ a : Fin 3, pd a (f a) x = 0)
    (sym : ∀ i j, pd j (f i) = pd i (f j)) : ∀ i x, f i x = 0 := by
  have hpd : ∀ i j, ContDiff ℝ 1 (pd j (f i)) := by
    intro i j
    unfold pd
    exact ((hfs i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hpdc : ∀ i j, HasCompactSupport (pd j (f i)) := fun i j =>
    (hfc i).fderiv_apply (𝕜 := ℝ) _
  have lap : ∀ i x, ∑ j, pd j (pd j (f i)) x = 0 := by
    intro i x
    have e1 : ∀ j, pd j (pd j (f i)) x = pd i (pd j (f j)) x := by
      intro j
      rw [sym i j]
      exact pd_symm _ (hfs j) _ _ _
    simp_rw [e1]
    have hdz : (fun y => ∑ j, pd j (f j) y) = fun _ => (0:ℝ) := funext hdiv
    have hz : pd i (fun y => ∑ j, pd j (f j) y) x = 0 := by
      rw [hdz]; simp [pd]
    have hsum : fderiv ℝ (fun y => ∑ j, pd j (f j) y) x = ∑ j, fderiv ℝ (pd j (f j)) x :=
      fderiv_fun_sum (fun j _ => ((hpd j j).differentiable (by simp)) x)
    rw [← hz]
    show _ = fderiv ℝ (fun y => ∑ j, pd j (f j) y) x (EuclideanSpace.single i 1)
    rw [hsum]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    rfl
  have cont : ∀ i j, Continuous (pd j (f i)) := fun i j => (hpd i j).continuous
  have cont2 : ∀ i j, Continuous (pd j (pd j (f i))) := fun i j => by
    unfold pd
    exact ((hpd i j).continuous_fderiv (by simp)).clm_apply continuous_const
  have intg : ∀ g h : EuclideanSpace ℝ (Fin 3) → ℝ, Continuous g → Continuous h → HasCompactSupport g →
      MeasureTheory.Integrable (fun x => g x * h x) := fun g h hg hh hgc =>
    (hg.mul hh).integrable_of_hasCompactSupport (hgc.mul_right (f' := h))
  have ibp : ∀ i j, ∫ x, f i x * pd j (pd j (f i)) x = - ∫ x, pd j (f i) x * pd j (f i) x := by
    intro i j
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (intg _ _ (cont i j) (cont i j) (hpdc i j))
      (intg _ _ (hfs i).continuous (cont2 i j) (hfc i))
      (intg _ _ (hfs i).continuous (cont i j) (hfc i))
      (fun x _ => ((hfs i).differentiable (by simp)) x)
      (fun x _ => ((hpd i j).differentiable (by simp)) x)
  have energy : ∀ i, ∑ j, ∫ x, pd j (f i) x * pd j (f i) x = 0 := by
    intro i
    have : ∀ j, ∫ x, pd j (f i) x * pd j (f i) x = - ∫ x, f i x * pd j (pd j (f i)) x := by
      intro j; rw [ibp]; ring
    simp_rw [this]
    rw [Finset.sum_neg_distrib, ← MeasureTheory.integral_finsetSum _
      (fun j _ => intg _ _ (hfs i).continuous (cont2 i j) (hfc i))]
    simp_rw [← Finset.mul_sum, lap]
    simp
  have zero : ∀ i j x, pd j (f i) x = 0 := by
    intro i j x
    have hnn : ∀ j, 0 ≤ ∫ x, pd j (f i) x * pd j (f i) x := fun j =>
      MeasureTheory.integral_nonneg (fun x => mul_self_nonneg _)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).1 (energy i) j (by simp)
    have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _)
      (intg _ _ (cont i j) (cont i j) (hpdc i j))).1 h0
    have hcont : Continuous (fun x => pd j (f i) x * pd j (f i) x) := (cont i j).mul (cont i j)
    have := congrFun ((hcont.ae_eq_iff_eq MeasureTheory.volume continuous_const).1 hae) x
    exact mul_self_eq_zero.1 this
  intro i x
  exact congrFun (const_zero (f i) ((hfs i).of_le (by norm_num)) (hfc i)
    (fun j y => zero i j y)) x

theorem answer : type_of% @OMA.S_mo_456927.main := by
  intro p u hu hc hdiv hcurl I x
  set J : Fin p → Fin 3 := Fin.tail I with hJ
  have hI : I = Fin.cons (I 0) J := (Fin.cons_self_tail I).symm
  have hcu : ∀ k y, pd (k + 1) (u (Fin.cons (k + 2) J)) y
      = pd (k + 2) (u (Fin.cons (k + 1) J)) y := by
    intro k y
    have := hcurl (Fin.cons k J) y
    simp only [Fin.cons_zero, Fin.update_cons_zero] at this
    linarith
  have sym : ∀ i j, pd j (u (Fin.cons i J)) = pd i (u (Fin.cons j J)) := by
    intro i j; funext y
    have h0 := hcu 0 y
    have h1 := hcu 1 y
    have h2 := hcu 2 y
    simp only [Fin.isValue, Fin.reduceAdd] at h0 h1 h2
    fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]
  have := core (fun a => u (Fin.cons a J)) (fun a => hu _) (fun a => hc _)
    (fun y => hdiv J y) sym (I 0) x
  rw [hI]; exact this

end OMA.X456

theorem OMA.solution : type_of% @OMA.S_mo_456927.main := OMA.X456.answer
