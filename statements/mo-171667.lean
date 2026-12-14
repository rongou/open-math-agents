import Mathlib.Analysis.CStarAlgebra.ContinuousMap

/-!
# C*-algebras and bounded relations (MathOverflow 171667)

In Terry Loring's *Lifting Solutions to Perturbing Problems in C*-Algebras* (Lemma 1.1.1),
a relation `R` on a set of generators `G` is called *bounded* if the category of representations
`(B, b)` (non-unital C*-algebras `B` together with realizations `b : G → B` satisfying `R`,
and `*`-homomorphisms preserving generators) admits an initial object `C*⟨G | R⟩`.

For the single-generator relation `0 ≤ h ≤ 1` (positive contractions `0 ≤ b` and `‖b‖ ≤ 1`
in a complex non-unital C*-algebra `B`):
1. The universal C*-algebra is `C₀((0, 1], ℂ)` with canonical generator `h₀(t) = t`, which is
   itself a positive contraction of norm `1`.
2. Every `t ∈ [0, 1]` yields a 1-dimensional representation `(ℂ, t)` of `0 ≤ h ≤ 1`, whose
   unique `*`-homomorphism `C₀((0, 1], ℂ) →⋆ₙₐ[ℂ] ℂ` sending `h₀ ↦ t` is the zero map at `t = 0`
   and point evaluation `f ↦ f(t)` for `t ∈ (0, 1]`; moreover, these point evaluations determine
   the C*-norm `‖f‖ = ⨆ t : Set.Ioc (0 : ℝ) 1, ‖f t‖`.
3. Every representation `(B, b)` of `0 ≤ h ≤ 1` in any complex non-unital C*-algebra `B`
   admits a *unique* (strictly unique, not merely up to isomorphism) non-unital `*`-algebra
   homomorphism `π : C₀((0, 1], ℂ) →⋆ₙₐ[ℂ] B` with `π h₀ = b`, and `π` is contractive.
-/

namespace OMA.S_mo_171667

open scoped ZeroAtInfty ComplexOrder

/-- A positive contraction in a complex non-unital C*-algebra `B`, representing the
relation `0 ≤ h ≤ 1` (equivalently `0 ≤ b ≤ 1` in the unitization `B⁺¹`). -/
def IsPosContraction {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (b : B) : Prop :=
  0 ≤ b ∧ ‖b‖ ≤ 1

universe u

theorem main :
    ∃ h₀ : C₀(Set.Ioc (0 : ℝ) 1, ℂ),
      (∀ t : Set.Ioc (0 : ℝ) 1, h₀ t = (t : ℂ)) ∧
      (∃ g : C₀(Set.Ioc (0 : ℝ) 1, ℂ), h₀ = star g * g) ∧
      ‖h₀‖ = 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsPosContraction (t : ℂ)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ π : C₀(Set.Ioc (0 : ℝ) 1, ℂ) →⋆ₙₐ[ℂ] ℂ,
        π h₀ = (t : ℂ) →
          (t = 0 → ∀ f, π f = 0) ∧
          (∀ ht : t ∈ Set.Ioc (0 : ℝ) 1, ∀ f, π f = f ⟨t, ht⟩)) ∧
      (∀ f : C₀(Set.Ioc (0 : ℝ) 1, ℂ), ‖f‖ = ⨆ t : Set.Ioc (0 : ℝ) 1, ‖f t‖) ∧
      (∀ (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
        (b : B), IsPosContraction b →
          ∃! π : C₀(Set.Ioc (0 : ℝ) 1, ℂ) →⋆ₙₐ[ℂ] B,
            π h₀ = b ∧ ∀ f, ‖π f‖ ≤ ‖f‖) := by
  sorry

end OMA.S_mo_171667
