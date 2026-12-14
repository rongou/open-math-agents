import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Complex.Basic

/-!
# Existence of eigenvalues over ℂ vs. nonexistence over ℝ

Source: https://mathoverflow.net/questions/373803 (second comment on the question).

In explaining why the real case is harder than the complex case for automorphisms of simple
Lie algebras, the comment notes that over `ℂ` every linear operator on a finite-dimensional
nontrivial vector space has an eigenvalue, whereas over `ℝ` this fails.
We formalize both halves: every `T : Module.End ℂ V` on a finite-dimensional nontrivial
complex vector space `V` has an eigenvalue (`Module.End.HasEigenvalue T μ`), whereas there
exists a linear endomorphism `T : Module.End ℝ (Fin 2 → ℝ)` with no real eigenvalue.

Credit: @yhay81

Not stated: the splitting of `Aut(𝔤) = Inn(𝔤) ⋊ Out(𝔤)` for complex and real simple Lie
algebras.
-/

namespace OMA.S_mo_373803

/-- Every linear endomorphism of a finite-dimensional nontrivial complex vector space has an
eigenvalue, whereas there exists a linear endomorphism of `ℝ²` with no real eigenvalue. -/
theorem main :
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
      (T : Module.End ℂ V), ∃ μ : ℂ, T.HasEigenvalue μ) ∧
    (∃ T : Module.End ℝ (Fin 2 → ℝ), ∀ μ : ℝ, ¬ T.HasEigenvalue μ) := by
  sorry

end OMA.S_mo_373803
