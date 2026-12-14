import OMAStatements.S_mo_339660
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finsupp.Encodable

open OMA.S_mo_339660

theorem OMA.solution : type_of% @OMA.S_mo_339660.main := by
  intro A _ _ hft
  obtain ⟨n, f, hf⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := ℤ) (S := A)).mp hft
  have hcount_poly : Countable (MvPolynomial (Fin n) ℤ) :=
    Function.Surjective.countable (f := (AddMonoidAlgebra.ofCoeff : ((Fin n →₀ ℕ) →₀ ℤ) → MvPolynomial (Fin n) ℤ))
      fun p => ⟨AddMonoidAlgebra.coeff p, rfl⟩
  have hcount_A : Countable A := hf.countable
  have h_real : IsEmpty (ℝ →+* A) := by
    refine ⟨fun φ => not_countable φ.injective.countable⟩
  refine ⟨h_real, ⟨fun φ => h_real.false (φ.comp Complex.ofRealHom)⟩⟩
