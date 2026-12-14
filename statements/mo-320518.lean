import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Condition on a Fontaine Laffaille module which prescribes the image of the associated Galois representation

Source: https://mathoverflow.net/questions/320518 (comment on the question by SashaP: cutting out
the symplectic group `Sp_n` as the stabilizer of a standard alternating form).
Credit: @yhay81

For any commutative ring `R`, `n : ℕ`, and `2n × 2n` matrix `A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R`
preserving the standard symplectic form `J = Matrix.J (Fin n) R` (i.e. `Aᵀ * J * A = J`), we state
that `A` is invertible with explicit two-sided symplectic inverse `B = -J * Aᵀ * J` (`IsUnit A.det`,
`B * A = 1`, `A * B = 1`, `Bᵀ * J * B = J`) and that `Aᵀ` also preserves `J` (`A * J * Aᵀ = J`).

Not stated here: the main question on characterizing Fontaine-Laffaille modules whose associated
p-adic Galois representation factors through a reductive group `G`.
-/

open scoped Matrix

namespace OMA.S_mo_320518

theorem main :
    ∀ (R : Type) [CommRing R] (n : ℕ)
      (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R),
      let J := Matrix.J (Fin n) R
      Aᵀ * J * A = J →
      let B := -J * Aᵀ * J
      IsUnit A.det ∧
      B * A = 1 ∧
      A * B = 1 ∧
      A * J * Aᵀ = J ∧
      Bᵀ * J * B = J := by
  sorry

end OMA.S_mo_320518
