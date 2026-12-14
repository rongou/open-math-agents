import OMAStatements.S_mo_211289
import Mathlib

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology BoundedContinuousFunction

namespace OMA_Helpers

open OMA.S_mo_211289

lemma emp_coe {M : Type} [MeasurableSpace M] (f : M → M) (n : ℕ) (x : M) :
    ((empirical f n x : ProbabilityMeasure M) : Measure M) =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i : Fin (n + 1), Measure.dirac ((f^[i.val]) x) := rfl

lemma emp_integral {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (f : M → M) (n : ℕ) (x : M) (g : M →ᵇ ℝ) :
    ∫ y, g y ∂(empirical f n x : Measure M) =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), g ((f^[i.val]) x) := by
  rw [emp_coe, integral_smul_measure, integral_finsetSum_measure]
  · simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  · intro i _
    exact g.integrable _

lemma emp_cont {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (f : M → M) (hf : Continuous f) (n : ℕ) : Continuous (empirical f n) := by
  rw [continuous_iff_continuousAt]
  intro x0
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have hc : Continuous fun x => ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), g ((f^[i.val]) x) :=
    continuous_const.mul (continuous_finsetSum _ (fun i _ => g.continuous.comp (hf.iterate _)))
  simp only [emp_integral]
  exact hc.tendsto x0

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_211289.main := by
  intro d M D _ _ _ _ _ _ metrization f μ hf hinv hdense hphys hfin
  classical
  have hne : ∀ n x, OMA.S_mo_211289.empirical f n x ≠ μ := by
    intro n x h
    have hm : MeasurableSet (((Finset.range (n+1)).image (fun i => f^[i] x) : Set M)ᶜ) :=
      (Finset.measurableSet _).compl
    have h0 : ((OMA.S_mo_211289.empirical f n x : ProbabilityMeasure M) : Measure M)
        (((Finset.range (n+1)).image (fun i => f^[i] x) : Set M)ᶜ) = 0 := by
      rw [OMA_Helpers.emp_coe, Measure.smul_apply, Measure.finsetSum_apply]
      rw [Finset.sum_eq_zero, smul_zero]
      intro i _
      have hmem : f^[i.val] x ∈ (((Finset.range (n+1)).image (fun i => f^[i] x) : Finset M) : Set M) := by
        simp only [Finset.coe_image, Finset.coe_range]
        exact ⟨i.val, by simp [i.2], rfl⟩
      rw [Measure.dirac_apply' _ hm, Set.indicator_of_notMem (by simpa using hmem)]
    rw [h] at h0
    exact hfin _ (Finset.finite_toSet _) h0
  have key : ∀ (N : ℕ) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (x : M), N < n + 1 ∧ minimalPeriod f x = n + 1 ∧
      dist (metrization (OMA.S_mo_211289.empirical f n x)) (metrization μ) < ε := by
    intro N ε hε
    let B : Set (ProbabilityMeasure M) :=
      ⋃ k : Fin N, (OMA.S_mo_211289.empirical f k) '' {x | f^[k+1] x = x}
    have hBc : IsCompact (metrization '' B) := by
      apply IsCompact.image _ metrization.continuous
      refine isCompact_iUnion (fun k => ?_)
      exact (isClosed_eq (hf.iterate _) continuous_id).isCompact.image (OMA_Helpers.emp_cont f hf k)
    have hCc : IsClosed (metrization '' B) := hBc.isClosed
    have hopen : IsOpen (metrization ⁻¹' (Metric.ball (metrization μ) ε ∩ (metrization '' B)ᶜ)) :=
      (Metric.isOpen_ball.inter hCc.isOpen_compl).preimage metrization.continuous
    have hmemU : μ ∈ metrization ⁻¹' (Metric.ball (metrization μ) ε ∩ (metrization '' B)ᶜ) := by
      refine ⟨Metric.mem_ball_self hε, ?_⟩
      rintro ⟨b, hb, hbμ⟩
      have hb2 : b = μ := metrization.injective hbμ
      rw [hb2] at hb
      simp only [B, mem_iUnion] at hb
      obtain ⟨k, y, _, hy⟩ := hb
      exact hne k y hy
    obtain ⟨ν, hνU, hνP⟩ := mem_closure_iff.1 (hdense μ hinv) _ hopen hmemU
    obtain ⟨n, x, hper, rfl⟩ := hνP
    refine ⟨n, x, ?_, hper, hνU.1⟩
    by_contra hlt
    have hlt' : n + 1 ≤ N := by omega
    apply hνU.2
    refine ⟨OMA.S_mo_211289.empirical f n x, ?_, rfl⟩
    simp only [B, mem_iUnion]
    refine ⟨⟨n, by omega⟩, x, ?_, rfl⟩
    have := iterate_minimalPeriod (f := f) (x := x)
    rwa [hper] at this
  choose nn xx hk hp hd using fun k : ℕ => key k (1 / ((k:ℝ) + 1)) (by positivity)
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℕ → ℝ, ∀ m, γ m =
      if h : ∃ k, nn k + 1 = m then 1 / ((Nat.find h : ℝ) + 1) else 1 / ((m:ℝ) + 1) :=
    ⟨_, fun _ => rfl⟩
  have hγ0 : ∀ m, 0 ≤ γ m := by
    intro m
    rw [hγdef]
    split_ifs <;> positivity
  have hγ : ∀ k, ∃ k0, nn k0 + 1 = nn k + 1 ∧ γ (nn k + 1) = 1 / ((k0:ℝ) + 1) := by
    intro k
    refine ⟨Nat.find (⟨k, rfl⟩ : ∃ j, nn j + 1 = nn k + 1),
      Nat.find_spec (⟨k, rfl⟩ : ∃ j, nn j + 1 = nn k + 1), ?_⟩
    rw [hγdef, dif_pos ⟨k, rfl⟩]
  refine ⟨γ, hγ0, ?_, fun N => ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨(Finset.range (K+1)).sup (fun k => nn k + 1) + K + 1, fun m hm => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hγ0 m), hγdef]
    split_ifs with h
    · have hspec := Nat.find_spec h
      have hKk : K < Nat.find h := by
        by_contra hcon
        have : nn (Nat.find h) + 1 ≤ (Finset.range (K+1)).sup (fun k => nn k + 1) :=
          Finset.le_sup (f := fun k => nn k + 1) (Finset.mem_range.2 (by omega))
        omega
      calc 1 / ((Nat.find h : ℝ) + 1) < 1 / ((K : ℝ) + 1) := by
            apply one_div_lt_one_div_of_lt (by positivity)
            exact_mod_cast Nat.add_lt_add_right hKk 1
        _ < ε := hK
    · calc 1 / ((m : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by
            apply one_div_le_one_div_of_le (by positivity)
            have : K ≤ m := by omega
            exact_mod_cast Nat.add_le_add_right this 1
        _ < ε := hK
  · obtain ⟨k0, hk0, hγk⟩ := hγ N
    refine ⟨nn k0, xx k0, ?_, hp k0, ?_⟩
    · have := hk N
      omega
    · rw [hk0, hγk]
      exact hd k0
