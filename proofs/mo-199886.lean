import OMAStatements.S_mo_199886
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Set Filter Topology

private lemma continuous_zero_of_cube_integral_zero {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    (hf : Continuous f)
    (hcube : ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < δ₀ →
        (∫ t : Fin m → ℝ in Set.univ.pi (fun _ : Fin m => Icc (0 : ℝ) ε), f t) = 0) :
    f 0 = 0 := by
  -- Helper: f 0 > 0 leads to a contradiction
  have hnot_pos : ∀ g : (Fin m → ℝ) → ℝ, Continuous g →
      (∃ δ₀ : ℝ, 0 < δ₀ ∧
        ∀ ε : ℝ, 0 < ε → ε < δ₀ →
          (∫ t : Fin m → ℝ in Set.univ.pi (fun _ : Fin m => Icc (0 : ℝ) ε), g t) = 0) →
      ¬ (0 < g 0) := by
    intro g hg ⟨δ₀, hδ₀, hgcube⟩ hg0
    have hcont0 : ContinuousAt g 0 := hg.continuousAt
    rw [Metric.continuousAt_iff] at hcont0
    obtain ⟨η, hη, hη_ball⟩ := hcont0 (g 0 / 2) (half_pos hg0)
    set ε : ℝ := min (δ₀ / 2) (η / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hδ₀) (half_pos hη)
    have hε_lt_δ₀ : ε < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
    have hε_lt_η : ε < η := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη)
    set C : Set (Fin m → ℝ) := Set.univ.pi (fun _ : Fin m => Icc (0 : ℝ) ε)
    have hC_compact : IsCompact C := isCompact_univ_pi fun _ => isCompact_Icc
    have hC_meas : MeasurableSet C := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hC_vol : (volume C).toReal = ε ^ m := by
      have hvol : volume C = ∏ _ : Fin m, ENNReal.ofReal ε := by
        simp only [C, MeasureTheory.volume_pi_pi, Real.volume_Icc, sub_zero]
      rw [hvol, ENNReal.toReal_prod]
      simp [ENNReal.toReal_ofReal (le_of_lt hε_pos)]
    have hg_lb : ∀ t ∈ C, g 0 / 2 ≤ g t := by
      intro t ht
      have hdist : dist t 0 < η := by
        rw [dist_pi_lt_iff hη]
        intro i
        have hi : t i ∈ Icc (0 : ℝ) ε := ht i (mem_univ i)
        rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_of_nonneg hi.1]
        exact lt_of_le_of_lt hi.2 hε_lt_η
      have hgd := hη_ball hdist
      rw [Real.dist_eq] at hgd
      linarith [(abs_lt.mp hgd).1]
    have hint_g : IntegrableOn g C volume := hg.continuousOn.integrableOn_compact hC_compact
    have hint_const : IntegrableOn (fun _ : Fin m → ℝ => g 0 / 2) C volume :=
      continuousOn_const.integrableOn_compact hC_compact
    have hineq : (∫ _ in C, (g 0 / 2)) ≤ ∫ t in C, g t :=
      setIntegral_mono_on hint_const hint_g hC_meas hg_lb
    rw [hgcube ε hε_pos hε_lt_δ₀, setIntegral_const, smul_eq_mul, Measure.real_def, hC_vol] at hineq
    have hpos : 0 < ε ^ m * (g 0 / 2) := mul_pos (pow_pos hε_pos m) (half_pos hg0)
    linarith
  rcases lt_trichotomy (f 0) 0 with hneg | heq | hpos
  · exfalso
    apply hnot_pos (fun t => -f t) hf.neg
    · obtain ⟨δ₀, hδ₀, hf_cube⟩ := hcube
      exact ⟨δ₀, hδ₀, fun ε hε hεδ => by rw [integral_neg, hf_cube ε hε hεδ, neg_zero]⟩
    · linarith
  · exact heq
  · exact absurd hpos (hnot_pos f hf hcube)

theorem OMA.solution : type_of% @OMA.S_mo_199886.main := by
  intro n m α x₀ v hcont hcube
  let f : (Fin m → ℝ) → ℝ := fun t => α (x₀ + ∑ i : Fin m, t i • v i) v
  have hf_cont : Continuous f := by
    have hmap : Continuous (fun t : Fin m → ℝ => x₀ + ∑ i : Fin m, t i • v i) := by
      refine continuous_const.add (continuous_finsetSum _ fun i _ => ?_)
      exact (continuous_apply i).smul continuous_const
    exact hcont.comp hmap
  have hf0 : f 0 = 0 := continuous_zero_of_cube_integral_zero hf_cont hcube
  simpa [f] using hf0
