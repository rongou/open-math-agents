import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Kaehler.Basic

/-!
# An Azumaya algebra from a vector bundle, and a construction of Belov-Kanel and Kontsevich

Source: https://mathoverflow.net/questions/383817 (comment on the question by hm2020: if
`S = Spec(A)` and `E` is a projective `A`-module, there is always a connection
`∇ : E → E ⊗_A Ω¹_{A/R}` on `E`).
Credit: @yhay81

For a commutative ring `R`, a commutative `R`-algebra `A`, and a projective `A`-module `E`
(with compatible `R`-module structure `[Module R E] [IsScalarTower R A E]`), we state that there
exists an `R`-linear connection `∇ : E →ₗ[R] (E ⊗[A] KaehlerDifferential R A)` satisfying the
Leibniz rule `∇ (a • e) = a • ∇ e + e ⊗ₜ[A] KaehlerDifferential.D R A a` for all `a : A` and
`e : E`.

Not stated here: the non-uniqueness of connections, non-affine schemes, or the main question on
the Brauer class of the Azumaya algebra `A(E, a, a^∨)`.
-/

open scoped TensorProduct

namespace OMA.S_mo_383817

theorem main :
    ∀ (R A E : Type) [CommRing R] [CommRing A] [Algebra R A]
      [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]
      [Module.Projective A E],
      ∃ nabla : E →ₗ[R] (E ⊗[A] KaehlerDifferential R A),
        ∀ (a : A) (e : E),
          nabla (a • e) = a • nabla e + e ⊗ₜ[A] KaehlerDifferential.D R A a := by
  sorry

end OMA.S_mo_383817
