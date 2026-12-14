import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Explicitly describing a two-dimensional reducible representation of G_{Q_p}

Source: https://mathoverflow.net/questions/49479 (question body, third paragraph: a
two-dimensional upper-triangular unipotent representation `g ↦ !![1, ψ g; 0, 1]` into `SL(2, R)`
corresponds to an additive character `ψ`).
Credit: @yhay81

For any commutative ring `R`, we state that:
1. There is an injective group homomorphism
   `φ : Multiplicative R →* Matrix.SpecialLinearGroup (Fin 2) R` sending `Multiplicative.ofAdd a`
   to the upper-triangular unipotent matrix `!![1, a; 0, 1]` (so `φ(a + b) = φ(a) * φ(b)` and
   `φ(a)^n = φ(n • a)`).
2. For any group `G` and function `ψ : G → R`, the assignment `g ↦ !![1, ψ g; 0, 1]` defines a
   group homomorphism `G →* Matrix.SpecialLinearGroup (Fin 2) R` if and only if `ψ` is an additive
   character (`ψ 1 = 0 ∧ ∀ g h : G, ψ (g * h) = ψ g + ψ h`).

Not stated here: the explicit arithmetic description of the additive character `ψ` arising from
the Galois representation `ρ_j` on `G_{ℚ_p(μ_{p^∞})}`.
-/

namespace OMA.S_mo_49479

theorem main :
    (∀ (R : Type) [CommRing R],
      ∃ φ : Multiplicative R →* Matrix.SpecialLinearGroup (Fin 2) R,
        Function.Injective φ ∧
        (∀ a : R, (φ (Multiplicative.ofAdd a) : Matrix (Fin 2) (Fin 2) R) = !![1, a; 0, 1]) ∧
        (∀ (a : R) (n : ℕ),
          ((φ (Multiplicative.ofAdd a) ^ n : Matrix.SpecialLinearGroup (Fin 2) R) :
            Matrix (Fin 2) (Fin 2) R) = !![1, (n : R) * a; 0, 1])) ∧
    (∀ (G R : Type) [Group G] [CommRing R] (ψ : G → R),
      (∃ ρ : G →* Matrix.SpecialLinearGroup (Fin 2) R,
        ∀ g : G, (ρ g : Matrix (Fin 2) (Fin 2) R) = !![1, ψ g; 0, 1]) ↔
      (ψ 1 = 0 ∧ ∀ g h : G, ψ (g * h) = ψ g + ψ h)) := by
  sorry

end OMA.S_mo_49479
