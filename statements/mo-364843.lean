import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Splitting of L ⊗_F K into copies of L indexed by embeddings K →_F L

Source: https://mathoverflow.net/questions/364843 (second comment on the question).

In discussing Weil restriction and base change to `ℚ̄`, the comment states that for a finite
separable extension `K / F` and an algebraically closed extension `L / F` (such as `ℚ̄ / ℚ`),
`Spec(K ⊗_F L) ≅ ∐_{K →_F L} Spec L`, i.e., as `L`-algebras,
`L ⊗[F] K ≃ₐ[L] ((K →ₐ[F] L) → L)`.
Here `F, K, L` are fields with `Algebra F K`, `Algebra F L`, `FiniteDimensional F K`,
`Algebra.IsSeparable F K`, and `IsAlgClosed L`.

Credit: @yhay81

Not stated: the main open question asking whether two smooth proper varieties over `ℚ` with
isomorphic smooth mod-`p` reductions are diffeomorphic over `ℂ`.
-/

open scoped TensorProduct

namespace OMA.S_mo_364843

/-- For a finite separable field extension `K / F` and an algebraically closed extension `L / F`,
the base-change `L`-algebra `L ⊗[F] K` is isomorphic to the product of copies of `L` indexed
by the `F`-algebra embeddings `K →ₐ[F] L`. -/
theorem main :
    ∀ (F K L : Type) [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]
      [FiniteDimensional F K] [Algebra.IsSeparable F K] [IsAlgClosed L],
      Nonempty ((L ⊗[F] K) ≃ₐ[L] ((K →ₐ[F] L) → L)) := by
  sorry

end OMA.S_mo_364843
