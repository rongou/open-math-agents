import OMAStatements.S_mo_423858
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_423858

private theorem proper_submodule_interior_empty
    {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [ContinuousAdd X] [ContinuousSMul ℝ X]
    (S : Submodule ℝ X) (hproper : (S : Set X) ≠ Set.univ) :
    interior (S : Set X) = ∅ := by
  by_contra hne
  rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨x, hx⟩
  have hxS : x ∈ S := interior_subset hx
  have hU_open : IsOpen ((fun y : X => y + x) ⁻¹' interior (S : Set X)) :=
    isOpen_interior.preimage (continuous_id.add continuous_const)
  have h0U : (0 : X) ∈ (fun y : X => y + x) ⁻¹' interior (S : Set X) := by
    simpa using hx
  apply hproper
  ext v
  simp only [Set.mem_univ, iff_true]
  have hcont : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
  have hpre_open : IsOpen ((fun t : ℝ => t • v) ⁻¹'
      ((fun y : X => y + x) ⁻¹' interior (S : Set X))) :=
    hU_open.preimage hcont
  have h0pre : (0 : ℝ) ∈ (fun t : ℝ => t • v) ⁻¹'
      ((fun y : X => y + x) ⁻¹' interior (S : Set X)) := by
    simpa using h0U
  rcases Metric.isOpen_iff.mp hpre_open 0 h0pre with ⟨ε, hε, hball⟩
  have ht_pos : (0 : ℝ) < ε / 2 := half_pos hε
  have ht_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    linarith
  have htv_int : (ε / 2) • v + x ∈ interior (S : Set X) := hball ht_mem
  have htv_add : (ε / 2) • v + x ∈ S := interior_subset htv_int
  have htv : (ε / 2) • v ∈ S := by
    have := S.sub_mem htv_add hxS
    simpa using this
  have hv : v = (ε / 2)⁻¹ • ((ε / 2) • v) := by
    rw [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
  rw [hv]
  exact S.smul_mem (ε / 2)⁻¹ htv

theorem OMA.solution : type_of% @OMA.S_mo_423858.main := by
  constructor
  · intro X _ _ _ _ _ E hclosed hproper hcover hbaire
    have hopen : ∀ n : ℕ, IsOpen ((E n : Set X)ᶜ) :=
      fun n => (hclosed n).isOpen_compl
    have hdense : ∀ n : ℕ, Dense ((E n : Set X)ᶜ) := by
      intro n
      rw [dense_iff_closure_eq, closure_compl,
        proper_submodule_interior_empty (E n) (hproper n), Set.compl_empty]
    have hI_dense : Dense (⋂ n : ℕ, (E n : Set X)ᶜ) :=
      dense_iInter_of_isOpen_nat hopen hdense
    have hI_empty : (⋂ n : ℕ, (E n : Set X)ᶜ) = ∅ := by
      rw [← Set.compl_iUnion, hcover, Set.compl_univ]
    rw [hI_empty] at hI_dense
    have h0 : (0 : X) ∈ closure (∅ : Set X) := hI_dense 0
    simp at h0
  · intro n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hr_le : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := by
      exact one_div_le_one_div_of_le hn1 (by linarith)
    constructor
    · intro c hc
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hc
      gcongr
    · refine ⟨fun k : ℕ => Real.exp (-((k : ℝ) / ((n : ℝ) + 1))), ?_, ?_⟩
      · show Summable (fun k : ℕ =>
          |Real.exp (-((k : ℝ) / ((n : ℝ) + 1)))| * Real.exp (1 / ((n : ℝ) + 2) * (k : ℝ)))
        set d : ℝ := 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)
        have hd_pos : 0 < d := by
          have : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
            one_div_lt_one_div_of_lt hn1 (by linarith)
          linarith
        have hlt : Real.exp (-d) < 1 := by
          rw [Real.exp_lt_one_iff]
          linarith
        have hgeom : Summable (fun k : ℕ => (Real.exp (-d)) ^ k) :=
          summable_geometric_of_lt_one (Real.exp_nonneg _) hlt
        refine hgeom.congr (fun k => ?_)
        rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add, ← Real.exp_nat_mul]
        congr 1
        dsimp only [d]
        ring
      · intro hsum
        change Summable (fun k : ℕ =>
          |Real.exp (-((k : ℝ) / ((n : ℝ) + 1)))| * Real.exp (1 / ((n : ℝ) + 1) * (k : ℝ))) at hsum
        have h1 : (fun k : ℕ =>
            |Real.exp (-((k : ℝ) / ((n : ℝ) + 1)))| * Real.exp (1 / ((n : ℝ) + 1) * (k : ℝ))) =
            fun _ : ℕ => (1 : ℝ) := by
          funext k
          rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
          have : -((k : ℝ) / ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1) * (k : ℝ) = 0 := by ring
          rw [this, Real.exp_zero]
        rw [h1] at hsum
        have h0 := hsum.tendsto_atTop_zero
        have hc : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) :=
          tendsto_const_nhds
        exact one_ne_zero (tendsto_nhds_unique hc h0)
