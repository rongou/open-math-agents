import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

open scoped BigOperators InnerProductSpace

namespace OMA.S_mo_476233

/-- A finite-rank ambient density operator written in a candidate eigenbasis. -/
noncomputable def finiteDensity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (v : Fin (n + 1) → H) (p : Fin (n + 1) → ℝ) : H →L[ℂ] H :=
  ∑ i, (p i : ℂ) • InnerProductSpace.rankOne ℂ (v i) (v i)

/-- The mass of block k in a countable flag distribution. -/
noncomputable def blockMass (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)

/-- The flag has \(2^{k+1}\) equal-probability entries in block k. -/
abbrev Flag := Σ k : ℕ, Fin (2 ^ (k + 1))

noncomputable def flagWeight (x : Flag) : ℝ :=
  blockMass x.1 / (2 : ℝ) ^ (x.1 + 1)

/--
Orthogonal isometric copies in the commutant of the observable operators give
finite-rank density representatives of the same restricted vector state with
freely chosen spectra. A countable flag provides an explicit probability
distribution of infinite entropy. This is the density-representative ambiguity
at issue in MathOverflow 476233.
-/
theorem main :
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (n : ℕ) (V : Fin (n + 1) → H →ₗᵢ[ℂ] H) (ξ : H)
      (obs : Set (H →L[ℂ] H)) (p : Fin (n + 1) → ℝ),
      ‖ξ‖ = 1 →
      (∀ i j, i ≠ j → ∀ x y : H, ⟪V i x, V j y⟫_ℂ = 0) →
      (∀ i A, A ∈ obs → ∀ x : H, A (V i x) = V i (A x)) →
      (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      let v := fun i => V i ξ
      let D := finiteDensity v p
      Orthonormal ℂ v ∧
        (∀ i, D (v i) = (p i : ℂ) • v i) ∧
        (∀ x : H, (∀ i, ⟪v i, x⟫_ℂ = 0) → D x = 0) ∧
        (∀ x : H, 0 ≤ (⟪x, D x⟫_ℂ).re) ∧
        (∀ A, A ∈ obs → (∑ i, (p i : ℂ) * ⟪v i, A (v i)⟫_ℂ) = ⟪ξ, A ξ⟫_ℂ)) ∧
    (∀ n : ℕ,
      (∑ _ : Fin (n + 1), Real.negMulLog (1 / (n + 1 : ℝ))) = Real.log (n + 1 : ℝ)) ∧
    ((∀ x, 0 ≤ flagWeight x) ∧ HasSum flagWeight 1 ∧
      ¬ Summable (fun x : Flag => Real.negMulLog (flagWeight x))) := by
  sorry

end OMA.S_mo_476233
