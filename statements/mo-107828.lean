import Mathlib

/-!
# Elements whose conjugates have the same absolute value in a prime cyclotomic field

Source: https://mathoverflow.net/questions/107828 (Binzhou Xia).
Credit: @evstki

The embeddings of the field into ℂ enumerate the powers of the Galois generator
in the question. Elements are allowed to have denominators. The last two
clauses determine when the specified fiber exists and describe all its elements
from any one solution. For odd p, the congruence q^a = -1 identifies exactly
the unramified rational primes that have even multiplicative order modulo p.
-/

namespace OMA.S_mo_107828

noncomputable abbrev K (ζ : ℂ) := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)

def atRadius {ζ : ℂ} (m : ℤ) (z : K ζ) : Prop :=
  ∀ σ : K ζ →ₐ[ℚ] ℂ, ‖σ z‖ ^ 2 = (m : ℝ)

def admissible (p : ℕ) (m : ℤ) : Prop :=
  0 < m ∧
    if p = 2 then IsSquare m.toNat
    else ∀ q : ℕ, q.Prime → q ≠ p →
      (∃ a : ℕ, (q : ZMod p) ^ a = -1) → Even (m.toNat.factorization q)

theorem main : ∀ (p : ℕ) (hp : p.Prime) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p)
    (k : ℤ) (hk : Odd k),
    (∀ z : K ζ, (∀ σ : K ζ →ₐ[ℚ] ℂ, ‖σ z‖ = ‖(z : ℂ)‖) ↔
      ∃ b : ℚ, ‖(z : ℂ)‖ ^ 2 = (b : ℝ)) ∧
    ((∃ z : K ζ, atRadius (k * (p : ℤ) + 1) z) ↔
      admissible p (k * (p : ℤ) + 1)) ∧
    (∀ z₀ : K ζ, atRadius (k * (p : ℤ) + 1) z₀ → ∀ z : K ζ,
      atRadius (k * (p : ℤ) + 1) z ↔
        if p = 2 then z = z₀ ∨ z = -z₀
        else ∃ u : K ζ, u ≠ 0 ∧
          (z : ℂ) = (z₀ : ℂ) * (u : ℂ) / star (u : ℂ)) := by
  sorry

end OMA.S_mo_107828
