import OMAStatements.S_mo_362481

open OMA.S_mo_362481

namespace OMA.P_mo_362481
open ProbabilityTheory MeasureTheory
open scoped NNReal

lemma absMeas : Measurable (fun x : ℝ => |x|) := continuous_abs.measurable

noncomputable def P (t : ℝ≥0) : Kernel ℝ ℝ :=
  if t = 0 then Kernel.id else Kernel.deterministic (fun x : ℝ => |x|) absMeas

lemma P_markov (t : ℝ≥0) : IsMarkovKernel (P t) := by
  unfold P; split_ifs <;> infer_instance

lemma P_semi (s t : ℝ≥0) : P (s + t) = (P s).comp (P t) := by
  by_cases hs : s = 0
  · subst hs; simp [P]
  by_cases ht : t = 0
  · subst ht; simp [P]
  have hst : s + t ≠ 0 := by
    intro h; exact hs (add_eq_zero.mp h).1
  simp only [P, hs, ht, hst, if_false]
  rw [Kernel.deterministic_comp_deterministic]
  congr 1
  funext x
  simp

lemma not_diff : ¬ Differentiable ℝ (fun x : ℝ => Real.sin |x|) := by
  intro h
  have hd := (h 0).hasDerivAt
  set d := deriv (fun x : ℝ => Real.sin |x|) 0
  have h1 : HasDerivWithinAt (fun x : ℝ => Real.sin |x|) 1 (Set.Ici 0) 0 := by
    have := (Real.hasDerivAt_sin 0).hasDerivWithinAt (s := Set.Ici 0)
    rw [Real.cos_zero] at this
    exact this.congr (fun y hy => by simp [abs_of_nonneg (Set.mem_Ici.mp hy)]) (by simp)
  have h2 : HasDerivWithinAt (fun x : ℝ => Real.sin |x|) (-1) (Set.Iic 0) 0 := by
    have := ((Real.hasDerivAt_sin 0).neg).hasDerivWithinAt (s := Set.Iic 0)
    rw [Real.cos_zero] at this
    exact this.congr (fun y hy => by
      simp [abs_of_nonpos (Set.mem_Iic.mp hy), Real.sin_neg]) (by simp)
  have e1 := (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ hd.hasDerivWithinAt h1
  have e2 := (uniqueDiffWithinAt_Iic (0:ℝ)).eq_deriv _ hd.hasDerivWithinAt h2
  rw [e1] at e2
  norm_num at e2

end OMA.P_mo_362481

open OMA.P_mo_362481 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362481.main) := by
  intro H
  have key := H P P_markov (by simp [P]) P_semi Real.sin ⟨1, fun x => Real.abs_sin_le_one x⟩
    ⟨1, Real.lipschitzWith_sin⟩ Real.differentiable_sin 1 one_pos
  apply not_diff
  convert key using 1
  funext x
  have h1 : (1 : NNReal) ≠ 0 := one_ne_zero
  simp only [P, h1, if_false, ProbabilityTheory.Kernel.deterministic_apply]
  rw [MeasureTheory.integral_dirac]
