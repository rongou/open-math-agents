import Mathlib

/-! # Representation of the space of lattices in ℝⁿ
Source: https://mathoverflow.net/questions/334719

The matrix moduli description uses bases as columns and does not need a
multiplication on the ambient vector space. Full lattices are the integer
spans of real bases; the following identifies the fibers of this presentation.
-/
namespace OMA.S_mo_334719

abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

def lattice {n : ℕ} (A : Mat n ℝ) : Set (Fin n → ℝ) :=
  Set.range (fun z : Fin n → ℤ => A.mulVec (fun i => (z i : ℝ)))

theorem main : ∀ (n : ℕ) (A B : (Mat n ℝ)ˣ),
    lattice A.val = lattice B.val ↔ ∃ U : (Mat n ℤ)ˣ,
      B.val = A.val * (Int.castRingHom ℝ).mapMatrix U.val := by
  sorry

end OMA.S_mo_334719
