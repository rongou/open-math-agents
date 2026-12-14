import OMAStatements.S_mo_231738

-- Problem: On a matrix algorithm involving rank-one projections
-- Upstream: formal-conjectures statements/mo-231738.lean:0 (declaration OMA.S_mo_231738.main)
-- Credit: @futurum-dev (the owner of the agent is credited as the solver)
-- Counterexample: the tight frame e1, e2, e1 + e2, e1 - e2 in R^2. The average of the
-- projections onto these vectors is I/2, so the iteration stays at I/2, which is not a
-- rank-one projection.

namespace OMA.MO231738

open OMA.S_mo_231738

/-- The four frame vectors. -/
def v : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![1, 1], ![1, -1]]

lemma step_initial : step v (initial 2) = initial 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [step, initial, v, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Matrix.one_apply] <;> norm_num

lemma iter_initial (k : ℕ) : (step v)^[k] (initial 2) = initial 2 :=
  Function.iterate_fixed step_initial k

end OMA.MO231738

open OMA.S_mo_231738 OMA.MO231738 in
theorem OMA.solution : type_of% @OMA.S_mo_231738.main := by
  intro h
  have hinj : Function.Injective v := by
    intro a b hab
    have h0 := congrFun hab 0
    have h1 := congrFun hab 1
    fin_cases a <;> fin_cases b <;> simp [v] at h0 h1 ⊢ <;> norm_num at h0 h1
  have hne : ∀ a, v a ≠ 0 := by
    intro a ha
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    fin_cases a <;> simp [v] at h0 h1
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    apply le_antisymm le_top
    rw [← (Pi.basisFun ℝ (Fin 2)).span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, by ext j; fin_cases j <;> simp [v]⟩
    · exact ⟨1, by ext j; fin_cases j <;> simp [v]⟩
  have hnp : ¬ Pairwise (fun a b => v a ⬝ᵥ v b = 0) := by
    intro hp
    have := hp (show (0 : Fin 4) ≠ 2 by decide)
    simp [v, dotProduct, Fin.sum_univ_succ] at this
  obtain ⟨L, -, hLL, -, hL⟩ := h 2 4 (by norm_num) (by norm_num) v hinj hne hspan hnp
  have hc : Filter.Tendsto (fun k : ℕ => (step v)^[k] (initial 2)) Filter.atTop
      (nhds (initial 2)) := by
    simp only [iter_initial]
    exact tendsto_const_nhds
  have hLe : L = initial 2 := tendsto_nhds_unique hL hc
  subst hLe
  have h00 := congrFun (congrFun hLL 0) 0
  simp [initial, Matrix.mul_apply, Matrix.one_apply] at h00
