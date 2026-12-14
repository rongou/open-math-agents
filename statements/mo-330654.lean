import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Schur Index of a Representation and Its Divisors

Given a finite group `G`, a complex irreducible character `χ` of `G`, and its Schur index
`m = m_ℚ(χ)` over `ℚ`, we formalize the affirmative answer to the question of whether every
divisor `m' ∣ m` occurs as the Schur index `m_E(χ)` over some extension `E / ℚ` in `ℂ`:

1. **Character-Theoretic Schur Index Laws**: For any finite group `G`, any finite field
   extension `E₂ / E₁`, and any character `χ : G → E₁`, the set `RealizableMult χ` of positive
   multiplicities realized by finite-dimensional matrix representations over `E₁` embeds into
   that over `E₂` (scalar extension), and multiplying by `[E₂ : E₁]` maps `E₂`-realizable
   multiplicities back into `E₁`-realizable multiplicities (scalar restriction). Consequently,
   the Schur index satisfies `m(E₂) ∣ m(E₁)` and `m(E₁) ∣ [E₂ : E₁] * m(E₂)`.
2. **Divisor Realization over Abelian Galois Splitting Fields**: For any finite abelian Galois
   extension `L / K` (such as `ℚ(ζ_{|G|}) / ℚ(χ) ⊂ ℂ`) and any positive index function
   `m : IntermediateField K L → ℕ` with `m(L) = 1` obeying these two divisibility laws,
   every divisor `m' ∣ m(K)` is achieved as `m(E) = m'` for some intermediate field
   `K ⊆ E ⊆ L`.
-/

namespace OMA.S_mo_330654

/-- The set of positive integers `k` realized as the multiplicity of `χ` in some
finite-dimensional matrix representation `ρ : G →* Matrix (Fin d) (Fin d) E` over `E`. -/
def RealizableMult {G : Type*} [Group G] [Fintype G] {E : Type*} [CommRing E]
    (χ : G → E) : Set ℕ :=
  { k : ℕ | 0 < k ∧ ∃ (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) E),
      ∑ g : G, (ρ g).trace * χ g⁻¹ = ((k * Fintype.card G : ℕ) : E) }

/-- Character-theoretic Schur index monotonicity and degree-bound laws, together with
the complete divisor realization theorem for intermediate fields of a finite abelian
Galois splitting extension. -/
theorem main :
    (∀ (G : Type) [Group G] [Fintype G]
      (E₁ E₂ : Type) [Field E₁] [Field E₂] [Algebra E₁ E₂] [FiniteDimensional E₁ E₂]
      (χ : G → E₁),
      RealizableMult χ ⊆ RealizableMult (algebraMap E₁ E₂ ∘ χ) ∧
      (∀ k : ℕ, k ∈ RealizableMult (algebraMap E₁ E₂ ∘ χ) →
        Module.finrank E₁ E₂ * k ∈ RealizableMult χ) ∧
      (∀ m₁ m₂ : ℕ,
        (∀ k : ℕ, k ∈ RealizableMult χ ↔ 0 < k ∧ m₁ ∣ k) →
        (∀ k : ℕ, k ∈ RealizableMult (algebraMap E₁ E₂ ∘ χ) ↔ 0 < k ∧ m₂ ∣ k) →
        0 < m₁ → 0 < m₂ →
        m₂ ∣ m₁ ∧ m₁ ∣ Module.finrank E₁ E₂ * m₂)) ∧
    (∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L],
      (∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ) →
      ∀ (m : IntermediateField K L → ℕ),
        (∀ E : IntermediateField K L, 0 < m E) →
        m ⊤ = 1 →
        (∀ E₁ E₂ : IntermediateField K L, E₁ ≤ E₂ → m E₂ ∣ m E₁) →
        (∀ E₁ E₂ : IntermediateField K L, E₁ ≤ E₂ →
          m E₁ * Module.finrank K E₁ ∣ Module.finrank K E₂ * m E₂) →
        ∀ m' : ℕ, m' ∣ m ⊥ → ∃ E : IntermediateField K L, m E = m') := by
  sorry

end OMA.S_mo_330654
