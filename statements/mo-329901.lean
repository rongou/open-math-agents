import Mathlib

/-! Source: https://mathoverflow.net/questions/329901 -/

namespace OMA.S_mo_329901

open Matrix CongruenceSubgroup ModularGroup
open scoped MatrixGroups

abbrev ZGroup := SL(2, ℤ)

def reduce (M : ℕ) : ZGroup →* SL(2, ZMod M) :=
  SpecialLinearGroup.map (Int.castRingHom (ZMod M))

/-- Enumerate products of at most k generators. Left multiplication by
S and T suffices by the Euclidean algorithm for SL(2,ℤ). -/
def candidates : ℕ → List ZGroup
  | 0 => [1]
  | k + 1 => candidates k ++ (candidates k).map (S * ·) ++ (candidates k).map (T * ·)

/-- If N divides M, the defined quotient is Γ(N) divided by Γ(M).
Enumerate the indicated finite list, retain the words in Γ(N), and keep
one word per distinct reduction modulo M. Equality of reduced words is
exactly equality of cosets. The bound uses the number of possible
four-entry matrices over Z/MZ. -/
theorem main :
    ∀ (N M : ℕ), 0 < M → N ∣ M →
      (∀ g ∈ Gamma N, ∃ w ∈ candidates (M^4),
        w ∈ Gamma N ∧ g⁻¹ * w ∈ Gamma M) ∧
      (∀ g w : ZGroup, reduce M g = reduce M w ↔ g⁻¹ * w ∈ Gamma M) := by sorry

end OMA.S_mo_329901
