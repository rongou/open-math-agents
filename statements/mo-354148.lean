import Mathlib
/-! # Uniqueness of theta divisor
https://mathoverflow.net/questions/354148

We specialize to the complex abelian surface E², E = ℂ/(ℤ + ℤ√(-2)).
Relative to the product polarization, polarizations are positive Hermitian
endomorphisms, principal precisely when unimodular. Automorphisms act by
Hermitian congruence (translations do not change the polarization).
-/
namespace OMA.S_mo_354148
abbrev R := QuadraticAlgebra ℤ (-2) 0
abbrev M := Matrix (Fin 2) (Fin 2) R
def adj (P : M) : M := fun i j => ⟨(P j i).re, -(P j i).im⟩
/-- Sylvester's criterion and determinant one for a binary principal Hermitian form. -/
def Principal (H : M) : Prop := adj H = H ∧ 0 < (H 0 0).re ∧ H.det = 1
theorem main : ∀ H K : M, Principal H → Principal K → ∃ P : M, IsUnit P.det ∧ adj P * H * P = K := by sorry
end OMA.S_mo_354148
