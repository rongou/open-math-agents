import Mathlib

/-! Source: https://mathoverflow.net/questions/478879 -/

namespace OMA.S_mo_478879

open scoped TensorProduct

/-- For a commutative algebra over a field, projectivity of the regular
module on both sides need not imply projectivity as a bimodule. The
polynomial algebra provides a counterexample with the two-sided action
through multiplication of the enveloping algebra. -/
theorem main :
    let A := Polynomial ℚ
    letI : Algebra (A ⊗[ℚ] A) A :=
      (Algebra.TensorProduct.lmul' (S := A) ℚ).toRingHom.toAlgebra
    Module.Projective A A ∧ ¬ Module.Projective (A ⊗[ℚ] A) A := by sorry

end OMA.S_mo_478879
