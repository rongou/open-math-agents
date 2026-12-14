import Mathlib

/-!
# Annihilator of the cokernel of two juxtaposed Kronecker blocks

Source: https://mathoverflow.net/questions/172512
Credit: @marcusbuffett

Write the two blocks as the maps `A ⊗ 1` and `1 ⊗ Aᵀ` on the
corresponding free tensor products. The cokernel of their juxtaposition
is the tensor product of the individual cokernels of `A` and `Aᵀ`.
Consequently the two individual annihilators give a lower bound, and
the annihilator is exactly that of `coker A` whenever `coker Aᵀ` has a
free rank-one quotient.
-/

namespace OMA.S_mo_172512

open LinearMap
open scoped TensorProduct

theorem main :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] (m n : ℕ), m ≤ n →
      ∀ A : Matrix (Fin m) (Fin n) R,
      let U := Fin m → R
      let V := Fin n → R
      let f := A.mulVecLin
      let g := A.transpose.mulVecLin
      let B := (f.rTensor V).coprod (g.lTensor U)
      let M := U ⧸ range f
      let N := V ⧸ range g
      let Q := (U ⊗[R] V) ⧸ range B
      Module.annihilator R Q = Module.annihilator R (M ⊗[R] N) ∧
      Module.annihilator R M ⊔ Module.annihilator R N ≤ Module.annihilator R Q ∧
      ((∃ q : N →ₗ[R] R, Function.Surjective q) →
        Module.annihilator R Q = Module.annihilator R M) := by
  sorry

end OMA.S_mo_172512
