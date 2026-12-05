import OMAStatements.S_mo_332743
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_332743.main := by
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · intro M
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span ℤ ({x} : Set M) := Submodule.mem_span_singleton_self x
    have hle : Submodule.span ℤ ({x} : Set M) ≤ sSup {N : Submodule ℤ M | N.FG} :=
      le_sSup (Submodule.fg_span_singleton x)
    exact hle hx
  · refine ⟨ModuleCat.of ℤ (ℕ →₀ ℤ), ?_⟩
    intro P hP _ f hf
    rw [ModuleCat.epi_iff_surjective] at hf
    have hfin : Module.Finite ℤ (ℕ →₀ ℤ) := Module.Finite.of_surjective f.hom hf
    exact Module.not_finite_of_infinite_basis (Finsupp.basisSingleOne (R := ℤ) (ι := ℕ)) hfin
