import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# MO-449861: The dimension of the representation ring

MathOverflow 449861 asks for a proof that for a compact Lie group `G`, the
Krull dimension of its representation ring `R(G)` equals `rank(G) + 1`,
building on the torus case `R(T) ≅ ℤ[x₁, ..., xₙ, (x₁ ⋯ xₙ)⁻¹]` (of Krull
dimension `n + 1`) and Segal's theorem that restriction to a maximal torus
`R(G) ↪ R(T)` is an injective integral extension.

We formalize three results directly using Mathlib's `ringKrullDim`,
`MvPolynomial`, `Localization.Away`, and `Algebra.IsIntegral`:
1. For every `n : ℕ`, the Krull dimension of the `n`-torus representation ring
   `TorusRepRing n = Localization.Away (∏ i : Fin n, MvPolynomial.X i)` over
   `ℤ` is `n + 1`.
2. Any injective integral ring extension `algebraMap R S` preserves Krull
   dimension: `ringKrullDim R = ringKrullDim S`.
3. Consequently, any commutative ring `R` (such as `R(G)` for a connected
   compact Lie group `G` of rank `n`) admitting an injective integral
   embedding into `TorusRepRing n` has Krull dimension `n + 1`.
-/

namespace OMA.S_mo_449861

/-- The representation ring of an `n`-torus: the Laurent polynomial ring
`ℤ[x₁, ..., xₙ, (x₁ ⋯ xₙ)⁻¹]`, realized as the localization of
`MvPolynomial (Fin n) ℤ` away from `∏ i : Fin n, MvPolynomial.X i`. -/
abbrev TorusRepRing (n : ℕ) : Type :=
  Localization.Away (∏ i : Fin n, MvPolynomial.X i : MvPolynomial (Fin n) ℤ)

/-- Part 1: The Krull dimension of the `n`-torus representation ring is `n + 1`. -/
def part1_torus_rep_ring_dim : Prop :=
  ∀ n : ℕ, ringKrullDim (TorusRepRing n) = (n : WithBot ℕ∞) + 1

/-- Part 2: Injective integral extensions preserve Krull dimension
(Cohen-Seidenberg Going-Up and Incomparability). -/
def part2_integral_extension_preserves_dim : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S],
    Function.Injective (algebraMap R S) → ringKrullDim R = ringKrullDim S

/-- Part 3: Segal's dimension formula `dim R(G) = rank(G) + 1` for any ring `R`
admitting an injective integral restriction homomorphism into `TorusRepRing n`. -/
def part3_rep_ring_dim_eq_rank_add_one : Prop :=
  ∀ (n : ℕ) (R : Type) [CommRing R] [Algebra R (TorusRepRing n)]
    [Algebra.IsIntegral R (TorusRepRing n)],
    Function.Injective (algebraMap R (TorusRepRing n)) →
    ringKrullDim R = (n : WithBot ℕ∞) + 1

theorem main :
    part1_torus_rep_ring_dim ∧
    part2_integral_extension_preserves_dim ∧
    part3_rep_ring_dim_eq_rank_add_one := by
  sorry

end OMA.S_mo_449861
