import OMAStatements.S_mo_179257
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_179257.main := by
  intro A _ 𝒰 I
  have hI : ∀ f, f ∈ I ↔ Filter.Tendsto (fun n : ℕ => ‖f n‖) (𝒰 : Filter ℕ) (nhds 0) :=
    fun f => Iff.rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hI]; simp
  · intro f hf g hg
    rw [hI] at hf hg ⊢
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => norm_add_le (f n) (g n)) ?_
    simpa using hf.add hg
  · intro f hf
    rw [hI] at hf ⊢
    simpa using hf
  · intro g f hf
    rw [hI] at hf
    constructor
    · rw [hI]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => (norm_mul_le (g n) (f n)).trans
        (mul_le_mul_of_nonneg_right (g.norm_coe_le_norm n) (norm_nonneg _))) ?_
      simpa using hf.const_mul ‖g‖
    · rw [hI]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => (norm_mul_le (f n) (g n)).trans
        (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm n) (norm_nonneg _))) ?_
      simpa using hf.mul_const ‖g‖
  · rw [← closure_subset_iff_isClosed]
    intro f hf
    rw [Metric.mem_closure_iff] at hf
    rw [hI, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨g, hg, hfg⟩ := hf (ε / 2) (by positivity)
    rw [hI] at hg
    have hg' := (Metric.tendsto_nhds.mp hg) (ε / 2) (by positivity)
    filter_upwards [hg'] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn ⊢
    have h1 : ‖f n - g n‖ ≤ dist f g := by
      rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist n
    have h2 := norm_le_norm_add_norm_sub' (f n) (g n)
    linarith
