import OMAStatements.S_mo_263496

open OMA.S_mo_263496

namespace OMA.P_mo_263496
open MeasureTheory Filter Topology Set

lemma exit_eq : exit (Ioo (-1 : ℝ) 1) (fun t (_ : Unit) => t) () = 1 := by
  unfold exit
  have h : {t : ℝ | 0 < t ∧ t ∉ Ioo (-1 : ℝ) 1} = Ici 1 := by
    ext t
    simp only [mem_setOf_eq, mem_Ioo, mem_Ici, not_and, not_lt]
    constructor
    · rintro ⟨h0, h1⟩
      exact h1 (by linarith)
    · intro h1
      exact ⟨by linarith, fun _ => h1⟩
  rw [h, csInf_Ici]

end OMA.P_mo_263496

open MeasureTheory Filter Topology Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263496.main) := by
  intro h
  have key := h ℝ Unit (Measure.dirac ()) (Ioo (-1) 1) isOpen_Ioo
    (isConnected_Ioo (by norm_num)) 0 (by norm_num) (fun t _ => t)
    (fun t _ => measurable_const) (Filter.Eventually.of_forall (fun _ => rfl))
    (Filter.Eventually.of_forall (fun _ =>
      ⟨fun t _ => continuous_id.continuousWithinAt,
       fun t _ => ⟨t, (continuous_id.tendsto t).mono_left nhdsWithin_le_nhds⟩⟩))
    1 0 (by simp) (by simp)
    (by
      intro n t _ _ u
      rw [integral_dirac]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [exponent, integral_zero_measure, add_zero]
      simp only [Real.inner_apply, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, mul_one]
      ring)
  have hset : {ω : Unit | (∃ s > 0, (fun t (_ : Unit) => t) s ω ∉ Ioo (-1 : ℝ) 1) ∧
      0 < exit (Ioo (-1 : ℝ) 1) (fun t (_ : Unit) => t) ω ∧
      ∃ y ∈ frontier (Ioo (-1 : ℝ) 1),
        Tendsto (fun s => (fun t (_ : Unit) => t) s ω) (𝓝[<] (exit (Ioo (-1 : ℝ) 1) (fun t (_ : Unit) => t) ω)) (𝓝 y)} = univ := by
    ext ω
    cases ω
    simp only [mem_setOf_eq, mem_univ, iff_true]
    rw [OMA.P_mo_263496.exit_eq]
    refine ⟨⟨2, by norm_num, by simp [mem_Ioo]⟩, by norm_num, 1, ?_, ?_⟩
    · rw [frontier_Ioo (by norm_num)]
      simp
    · exact (continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds
  rw [hset, measure_univ] at key
  exact one_ne_zero key
