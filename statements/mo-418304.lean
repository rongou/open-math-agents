import Mathlib

/-!
# Space-time Lᵖ estimates for the Dirichlet heat equation

Source: https://mathoverflow.net/questions/418304 (daw)
Credit: @Eloitor

The question asks for suitable exponents. We state the strong norm estimate
for the heat operator displayed there. The critical lines come from the heat
potential estimate (arXiv:1504.04841, Theorem 3.4 with α = 2) and the initial
data estimate (arXiv:math/0607456, Lemma 3.2(i) with α = 1 and equal space
and time exponents). These are whole-space estimates. The Dirichlet heat
kernel is dominated by the free kernel, and the cylinder has finite measure.
-/

namespace OMA.S_mo_418304

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal NNReal

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The space-time cylinder, with space first. -/
def cylinder (Ω : Opens (Space d)) (T : ℝ) : Opens (Space d × ℝ) :=
  ⟨(Ω : Set (Space d)) ×ˢ Ioo 0 T, Ω.isOpen.prod isOpen_Ioo⟩

/-- Tests may be nonzero at time zero when imposing the initial datum. -/
def beforeFinalTime (Ω : Opens (Space d)) (T : ℝ) : Opens (Space d × ℝ) :=
  ⟨(Ω : Set (Space d)) ×ˢ Iio T, Ω.isOpen.prod isOpen_Iio⟩

noncomputable def dx (φ : Space d × ℝ → ℝ) (z : Space d × ℝ) : Space d :=
  gradient (fun x => φ (x, z.2)) z.1

noncomputable def dt (φ : Space d × ℝ → ℝ) (z : Space d × ℝ) : ℝ :=
  deriv (fun t => φ (z.1, t)) z.2

/-- Membership in L²(0,T; H¹₀(Ω)) with weak spatial gradient G, by closure
of smooth compactly supported functions in the spatial energy norm.
No time derivative occurs in this approximation. -/
def HasZeroBoundaryGradient (Q : Opens (Space d × ℝ))
    (u : Space d × ℝ → ℝ) (G : Space d × ℝ → Space d) : Prop :=
  let μ := volume.restrict (Q : Set (Space d × ℝ))
  MemLp u 2 μ ∧ MemLp G 2 μ ∧
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ φ : 𝓓(Q, ℝ),
    eLpNorm (fun z => u z - φ z) 2 μ + eLpNorm (fun z => G z - dx φ z) 2 μ < ε

/-- The distributional time derivative belongs to L²(0,T; H⁻¹(Ω)) exactly
when it acts boundedly on the dense tests in L²(0,T; H¹₀(Ω)). -/
def HasDualTimeDerivative (Q : Opens (Space d × ℝ)) (u : Space d × ℝ → ℝ) : Prop :=
  let μ := volume.restrict (Q : Set (Space d × ℝ))
  ∃ K : ℝ≥0, ∀ φ : 𝓓(Q, ℝ),
    ENNReal.ofReal |∫ z, u z * dt φ z ∂μ| ≤
      (K : ℝ≥0∞) * (eLpNorm (fun z => φ z) 2 μ + eLpNorm (dx φ) 2 μ)

/-- The weak equation integrated by parts in space and time.
The term at t = 0 imposes the L² trace of the energy solution. -/
def IsWeakSolution (Ω : Opens (Space d)) (T : ℝ)
    (u f : Space d × ℝ → ℝ) (u₀ : Space d → ℝ) : Prop :=
  let Q := cylinder Ω T
  MemLp u₀ 2 (volume.restrict (Ω : Set (Space d))) ∧
  IntegrableOn f (Q : Set (Space d × ℝ)) ∧
  HasDualTimeDerivative Q u ∧
  ∃ G : Space d × ℝ → Space d, HasZeroBoundaryGradient Q u G ∧
    ∀ φ : 𝓓(beforeFinalTime Ω T, ℝ),
      (∫ z in (Q : Set (Space d × ℝ)), inner ℝ (G z) (dx φ z) - u z * dt φ z) =
        (∫ z in (Q : Set (Space d × ℝ)), f z * φ z) +
        ∫ x in (Ω : Set (Space d)), u₀ x * φ (x, 0)

/-- Reciprocals take the value zero at infinity. For the forcing term,
equality in the scaling condition requires q > 1 and p finite. For the
initial datum, equality requires r > 1, including r = p = ∞. -/
def Admissible (d : ℕ) (p q r : ℝ≥0∞) : Prop :=
  1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ r ∧
  (q⁻¹ < p⁻¹ + 2 / (d + 2 : ℝ≥0∞) ∨
    (q⁻¹ = p⁻¹ + 2 / (d + 2 : ℝ≥0∞) ∧ 1 < q ∧ p < ⊤)) ∧
  ((d : ℝ≥0∞) * r⁻¹ < (d + 2 : ℝ≥0∞) * p⁻¹ ∨
    ((d : ℝ≥0∞) * r⁻¹ = (d + 2 : ℝ≥0∞) * p⁻¹ ∧ 1 < r))

theorem main :
    ∀ (d : ℕ), 1 ≤ d → ∀ (Ω : Opens (Space d)),
    IsConnected (Ω : Set (Space d)) → Bornology.IsBounded (Ω : Set (Space d)) →
    ∀ T : ℝ, 0 < T → ∀ p q r : ℝ≥0∞, Admissible d p q r →
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ (u f : Space d × ℝ → ℝ) (u₀ : Space d → ℝ),
      IsWeakSolution Ω T u f u₀ →
      MemLp f q (volume.restrict (cylinder Ω T : Set (Space d × ℝ))) →
      MemLp u₀ r (volume.restrict (Ω : Set (Space d))) →
      eLpNorm u p (volume.restrict (cylinder Ω T : Set (Space d × ℝ))) ≤
        (C : ℝ≥0∞) * (eLpNorm f q (volume.restrict (cylinder Ω T : Set (Space d × ℝ))) +
          eLpNorm u₀ r (volume.restrict (Ω : Set (Space d)))) := by
  sorry

end OMA.S_mo_418304
