import OMAStatements.S_mo_472302
import Mathlib

namespace OMA.P472302

open MvPolynomial Set Filter Topology

noncomputable def L : ℝ := Real.log 2

lemma L_pos : 0 < L := Real.log_pos (by norm_num)

noncomputable def pt (z : ℂ) : Fin 2 → ℂ := ![Complex.exp (z * L), 1 / z]

noncomputable def H (p : MvPolynomial (Fin 2) ℚ) (z : ℂ) : ℂ := aeval (pt z) p

lemma analytic_aeval (p : MvPolynomial (Fin 2) ℚ) (f : Fin 2 → ℂ → ℂ) (z : ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) z) :
    AnalyticAt ℂ (fun w => aeval (fun i => f i w) p) z := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    rw [show (fun w => aeval (fun i => f i w) (p + q)) =
      (fun w => aeval (fun i => f i w) p) + (fun w => aeval (fun i => f i w) q) from by
        funext w; simp]
    exact hp.add hq
  | mul_X p i hp =>
    rw [show (fun w => aeval (fun i => f i w) (p * X i)) =
      (fun w => aeval (fun i => f i w) p) * f i from by
        funext w; simp]
    exact hp.mul (hf i)

lemma H_analytic (p : MvPolynomial (Fin 2) ℚ) : AnalyticOnNhd ℂ (H p) {0}ᶜ := by
  intro z hz
  have hz' : z ≠ 0 := hz
  refine analytic_aeval p (fun i w => pt w i) z (fun i => ?_)
  fin_cases i
  · simp only [pt, Fin.zero_eta, Matrix.cons_val_zero]
    exact analyticAt_cexp.comp (analyticAt_id.mul analyticAt_const)
  · simp only [pt, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact analyticAt_const.div analyticAt_id hz'

lemma H_zero_imp (p : MvPolynomial (Fin 2) ℚ) (h : ∀ z : ℂ, z ≠ 0 → H p z = 0) : p = 0 := by
  set pc := MvPolynomial.map (algebraMap ℚ ℂ) p with hpc
  have hev : ∀ x, aeval x p = eval x pc := fun x => by rw [aeval_def, hpc, eval_map]
  suffices hpc0 : pc = 0 by
    apply MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
    rw [← hpc, hpc0, map_zero]
  set S1 : Set ℂ := (fun t : ℝ => Complex.exp (t * L)) '' Ioi 0 with hS1
  have hS1inf : S1.Infinite := by
    apply (Set.Ioi_infinite (0 : ℝ)).image
    intro a _ b _ hab
    simp only at hab
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      Complex.ofReal_inj] at hab
    have := Real.exp_injective hab
    exact mul_right_cancel₀ L_pos.ne' this
  apply funext_set (![S1, univ]) (fun i => by
    fin_cases i
    · exact hS1inf
    · exact Set.infinite_univ)
  intro x hx
  have hx0 : x 0 ∈ S1 := hx 0 trivial
  obtain ⟨t, ht, hxt⟩ := hx0
  simp only [mem_Ioi] at ht
  set w := x 0
  -- the polynomial in Y
  set qw : Polynomial ℂ := aeval ![Polynomial.C w, Polynomial.X] pc with hqw
  have hqev : ∀ y : ℂ, Polynomial.eval y qw = eval ![w, y] pc := by
    intro y
    have := congrArg (fun F => F pc) (MvPolynomial.comp_aeval (R := ℂ)
      (f := ![Polynomial.C w, Polynomial.X]) (Polynomial.aeval y))
    simp only [AlgHom.coe_comp, Function.comp] at this
    rw [← Polynomial.coe_aeval_eq_eval, hqw, this]
    have e : (fun i => Polynomial.aeval y (![Polynomial.C w, Polynomial.X] i)) = ![w, y] := by
      funext i; fin_cases i <;> simp
    rw [e]
    simp
  have hroots : Set.Infinite {y | Polynomial.IsRoot qw y} := by
    let g : ℤ → ℂ := fun k => 1 / ((t : ℂ) + ((2 * Real.pi * k / L : ℝ) : ℂ) * Complex.I)
    have hne : ∀ k : ℤ, ((t : ℂ) + ((2 * Real.pi * k / L : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      intro k hk
      have := congrArg Complex.re hk
      simp at this
      linarith
    apply Set.infinite_of_injective_forall_mem (f := g)
    · intro a b hab
      simp only [g, one_div, inv_inj] at hab
      have := congrArg Complex.im hab
      simp at this
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hL : L ≠ 0 := L_pos.ne'
      have h1 := (div_left_inj' hL).mp this
      have h2 := mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi) h1
      exact_mod_cast h2
    · intro k
      simp only [mem_ofPred_eq, Polynomial.IsRoot, hqev]
      have hk := h _ (hne k)
      rw [H, hev] at hk
      have hpt : (![w, g k] : Fin 2 → ℂ) =
          pt ((t : ℂ) + ((2 * Real.pi * k / L : ℝ) : ℂ) * Complex.I) := by
        funext i
        fin_cases i
        · simp only [pt, Fin.zero_eta, Matrix.cons_val_zero]
          rw [← hxt]
          have e : ((t : ℂ) + ((2 * Real.pi * k / L : ℝ) : ℂ) * Complex.I) * (L : ℂ) =
              (t : ℂ) * L + (k : ℂ) * (2 * Real.pi * Complex.I) := by
            have hL : (L : ℂ) ≠ 0 := by exact_mod_cast L_pos.ne'
            push_cast
            field_simp
          rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        · simp [pt, g]
      rw [hpt]; exact hk
  have hq0 : qw = 0 := Polynomial.eq_zero_of_infinite_isRoot qw hroots
  have := hqev (x 1)
  rw [hq0, Polynomial.eval_zero] at this
  have hx : x = ![w, x 1] := by
    funext i; fin_cases i <;> rfl
  rw [hx]
  exact this.symm

lemma Z_countable (p : MvPolynomial (Fin 2) ℚ) (hp : p ≠ 0) :
    {s : ℝ | 0 < s ∧ aeval ![(2 : ℝ) ^ s, 1 / s] p = 0}.Countable := by
  have hpre : IsPreconnected ({0}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected
  rcases (H_analytic p).eqOn_zero_or_eventually_ne_zero_of_preconnected hpre with h | h
  · exact absurd (H_zero_imp p (fun z hz => h hz)) hp
  · have hd : IsDiscrete ({z | H p z = 0} ∩ {0}ᶜ) := isDiscrete_of_codiscreteWithin h
    have : DiscreteTopology ↥({z | H p z = 0} ∩ {0}ᶜ) := isDiscrete_iff_discreteTopology.mp hd
    have hc : Set.Countable ({z | H p z = 0} ∩ {0}ᶜ) := by
      have := TopologicalSpace.separableSpace_iff_countable.1
        (inferInstance : TopologicalSpace.SeparableSpace ↥({z | H p z = 0} ∩ {0}ᶜ))
      exact Set.countable_coe_iff.mp this
    refine (hc.preimage Complex.ofReal_injective).mono ?_
    rintro s ⟨hs, hz⟩
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff,
      Complex.ofReal_eq_zero]
    refine ⟨?_, hs.ne'⟩
    have hpt : pt (s : ℂ) = (algebraMap ℝ ℂ) ∘ ![(2 : ℝ) ^ s, 1 / s] := by
      funext i
      fin_cases i
      · simp only [pt, Fin.zero_eta, Matrix.cons_val_zero, Function.comp]
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        simp only [Complex.coe_algebraMap, Complex.ofReal_exp, Complex.ofReal_mul, L]
        ring_nf
      · simp [pt]
    rw [H, hpt, MvPolynomial.aeval_algebraMap_apply, hz, map_zero]

instance : Countable (MvPolynomial (Fin 2) ℚ) := by
  refine Function.Injective.countable (f := fun p : MvPolynomial (Fin 2) ℚ =>
    AddMonoidAlgebra.coeff p) ?_
  intro a b hab
  rw [← AddMonoidAlgebra.ofCoeff_coeff a, ← AddMonoidAlgebra.ofCoeff_coeff b]
  exact congrArg _ hab

theorem key : ∃ α β : ℝ, 0 < α ∧ Irrational α ∧ Irrational β ∧
    AlgebraicIndependent ℚ ![α, β] ∧ ∃ q : ℚ, α ^ β = (q : ℝ) := by
  set Bad := ⋃ p : {p : MvPolynomial (Fin 2) ℚ // p ≠ 0},
    {s : ℝ | 0 < s ∧ aeval ![(2 : ℝ) ^ s, 1 / s] p.1 = 0}
  have hBad : Bad.Countable := Set.countable_iUnion (fun p => Z_countable p.1 p.2)
  obtain ⟨s, hs, hsB⟩ : ∃ s ∈ Ioi (0 : ℝ), s ∉ Bad := by
    by_contra hcon
    push Not at hcon
    have hsub : Ioi (0 : ℝ) ⊆ Bad := hcon
    have := (hBad.mono hsub).measure_zero MeasureTheory.volume
    rw [Real.volume_Ioi] at this
    exact ENNReal.top_ne_zero this
  simp only [mem_Ioi] at hs
  have hind : AlgebraicIndependent ℚ ![(2 : ℝ) ^ s, 1 / s] := by
    rw [algebraicIndependent_iff]
    intro p hp
    by_contra hne
    exact hsB (mem_iUnion.mpr ⟨⟨p, hne⟩, hs, hp⟩)
  refine ⟨(2 : ℝ) ^ s, 1 / s, by positivity, ?_, ?_, hind, 2, ?_⟩
  · exact (hind.transcendental 0).irrational
  · exact (hind.transcendental 1).irrational
  · rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hs.ne', Real.rpow_one]
    norm_num

end OMA.P472302

theorem OMA.solution : type_of% @OMA.S_mo_472302.main := OMA.P472302.key
