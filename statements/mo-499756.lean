import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Algebra.Tower

/-!
# Base change of fibers for module pullback

Source: https://mathoverflow.net/questions/499756 (comment on the question).
Conventions: Given commutative rings `A, B, K, L` with algebra maps `A → B → L` and `A → K → L`
forming a commutative square (`Algebra A B`, `Algebra B L`, `Algebra A K`, `Algebra K L`,
`IsScalarTower A B L`, `IsScalarTower A K L`) and an `A`-module `E`, base change along `A → B`
followed by `B → L` is `L ⊗[B] (B ⊗[A] E)`, while base change along `A → K` followed by `K → L`
is `L ⊗[K] (K ⊗[A] E)`. In the comment's geometric notation for `f : Spec B → Spec A` with
`f(x) = y`, `K = κ(y)` and `L = κ(x)`, this is the canonical `L`-linear isomorphism
`f*(E)(x) ≅ E(y) ⊗_{κ(y)} κ(x)`.
Credit: @yhay81

Not stated here: finite flat group schemes annihilated by Verschiebung (SGA3 Exposé VIIa
Theorem 7.4) and non-constancy of fiber dimensions.
-/

open scoped TensorProduct

namespace OMA.S_mo_499756

/-- For a commutative square of commutative-ring homomorphisms `A → B → L` and `A → K → L` and an
`A`-module `E`, there is a canonical `L`-linear equivalence
`L ⊗[B] (B ⊗[A] E) ≃ₗ[L] L ⊗[K] (K ⊗[A] E)` sending `l ⊗ₜ (b ⊗ₜ x)` to
`(l * algebraMap B L b) ⊗ₜ (1 ⊗ₜ x)`. -/
theorem main :
    ∀ (A B K L E : Type)
      [CommRing A] [CommRing B] [CommRing K] [CommRing L]
      [Algebra A B] [Algebra B L] [Algebra A K] [Algebra K L] [Algebra A L]
      [IsScalarTower A B L] [IsScalarTower A K L]
      [AddCommGroup E] [Module A E],
      ∃ e : (L ⊗[B] (B ⊗[A] E)) ≃ₗ[L] (L ⊗[K] (K ⊗[A] E)),
        ∀ (l : L) (b : B) (x : E),
          e (l ⊗ₜ[B] (b ⊗ₜ[A] x)) = (l * algebraMap B L b) ⊗ₜ[K] ((1 : K) ⊗ₜ[A] x) := by
  sorry

end OMA.S_mo_499756
