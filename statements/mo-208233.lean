import Mathlib

namespace OMA.S_mo_208233

open Matrix

/-- Embed `Fˣ` into the units of `QuaternionAlgebra F a b c` as central scalars. -/
def centralEmbed (F : Type) [Field F] (a b c : F) : Fˣ →* (QuaternionAlgebra F a b c)ˣ :=
  Units.map (algebraMap F (QuaternionAlgebra F a b c)).toMonoidHom

/-- Structural theorem on symplectic representations of quaternion algebras `B = QuaternionAlgebra F a b c`:
1. For any `n ≥ 1` and any symplectic representation `ρ : Bˣ →* symplecticGroup (Fin n) F`,
   if a central scalar `u ∈ Fˣ` acts by a scalar matrix `lam • 1`, then `lam = 1 ∨ lam = -1`
   (so the central character of any geometrically irreducible symplectic representation has order dividing `2`).
2. For `n = 1`, a matrix `A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) F` lies in
   `symplecticGroup (Fin 1) F` if and only if `A.det = 1`. -/
theorem main :
    ∀ (F : Type) [Field F] (a b c : F),
      (∀ (n : ℕ) (_ : 0 < n) (ρ : (QuaternionAlgebra F a b c)ˣ →* symplecticGroup (Fin n) F)
        (u : Fˣ) (lam : F),
        (ρ (centralEmbed F a b c u) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) = lam • 1 →
        lam = 1 ∨ lam = -1) ∧
      (∀ (A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) F),
        A ∈ symplecticGroup (Fin 1) F ↔ A.det = 1) := by
  sorry

end OMA.S_mo_208233
