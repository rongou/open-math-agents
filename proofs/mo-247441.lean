import OMAStatements.S_mo_247441
import Mathlib

open OMA.S_mo_247441

theorem OMA.solution : type_of% @OMA.S_mo_247441.main := by
  rintro ⟨a, ha⟩
  have h₁ : locus (fun _ => ![1, 0]) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    change ![(1 : ℂ), 0] ∈ (mu x).submodule
    rw [mu, Projectivization.submodule_mk, Submodule.mem_span_singleton]
    use 1
    simp
  have h₂ : locus (fun _ => ![0, 1]) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x
    change ¬ (![(0 : ℂ), 1] ∈ (mu x).submodule)
    rw [mu, Projectivization.submodule_mk, Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    have hcoord := congrFun hc 1
    simp at hcoord
  have a₁ := ha ![1, 0]
  have a₂ := ha ![0, 1]
  rw [h₁] at a₁
  rw [h₂] at a₂
  simp [coeff, Set.empty_ne_univ] at a₁ a₂
  omega
