import OMAStatements.S_mo_438543

open Matrix Submodule
open scoped Matrix


theorem OMA.solution : type_of% @OMA.S_mo_438543.main := by
  intro m U V W dG dH dX _ _ _ X E hE e candidates
  have s : ⊤ ≤ span ℝ candidates := by
    rw [← e.span_eq]
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    have p : e i + E *ᵥ e i ∈ span ℝ candidates :=
      subset_span (Or.inl (Set.mem_range_self i))
    have q : e i - E *ᵥ e i ∈ span ℝ candidates :=
      subset_span (Or.inr (Set.mem_range_self i))
    have h := (span ℝ candidates).smul_mem (1 / 2 : ℝ)
      ((span ℝ candidates).add_mem p q)
    have t : (1 / 2 : ℝ) • (e i + E *ᵥ e i + (e i - E *ᵥ e i)) = e i := by
      module
    rwa [t] at h
  let b := Module.Basis.ofSpan s
  refine ⟨_, b, Module.Basis.ofSpan_subset s, ?_⟩
  intro i
  have hi := Module.Basis.ofSpan_subset s (Set.mem_range_self i)
  change b i ∈ candidates at hi
  rcases hi with ⟨j, hj⟩ | ⟨j, hj⟩
  · left
    rw [← hj, mulVec_add, mulVec_mulVec, hE, one_mulVec, add_comm]
  · right
    rw [← hj, mulVec_sub, mulVec_mulVec, hE, one_mulVec, neg_sub]

