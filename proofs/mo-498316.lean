-- Upstream: statements/mo-498316.lean (declaration OMA.S_mo_498316.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_498316
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_498316.main := by
  intro α ι C hcl hfin
  have hB : IsCompact {K : α × α → ℝ | ∀ p, K p ∈ Set.Icc (-1 : ℝ) 1} := by
    have : {K : α × α → ℝ | ∀ p, K p ∈ Set.Icc (-1 : ℝ) 1} =
        Set.pi Set.univ (fun _ : α × α => Set.Icc (-1 : ℝ) 1) := by
      ext K
      simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]

    rw [this]
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨K, hK, hC⟩ := hB.inter_iInter_nonempty C hcl hfin
  exact ⟨K, hK, Set.mem_iInter.mp hC⟩
