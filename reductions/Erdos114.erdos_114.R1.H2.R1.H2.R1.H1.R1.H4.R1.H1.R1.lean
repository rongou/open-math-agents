import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib

/-! Split the unit-root sampled contour bound at the disk-limit and bias estimates. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
open Polynomial MeasureTheory Filter Set Finset Metric
open scoped ENNReal NNReal Topology BigOperators
noncomputable section

def H1 : Prop :=
  let D := fun (m : ℕ) (G : ℂ[X]) (k : ℕ) (ψ : ℝ) => (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (m:ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞)))
  let S := fun (k : ℕ) (v : ℝ) => (∑ j ∈ Finset.range k, |Real.sin ((v+(j:ℝ)*Real.pi)/(k:ℝ))|)/(k:ℝ)
  let L := fun (q : ℂ[X]) (k : ℕ) (ψ T : ℝ) => 2*(q.natDegree:ℝ)*T - (1/2:ℝ)*(∫ z in Metric.closedBall (0:ℂ) T, ‖q.derivative.eval z/q.eval z‖ * S k (ψ-(q.eval z).arg+(k:ℝ)*(q.derivative.eval z/q.eval z).arg))
  ∀ (m k : ℕ), 2 ≤ m → 0 < k → ∀ q : ℂ[X], q.Monic → q.natDegree=m → q.coeff (m-1)=0 →
      ∀ ξ : Fin m → ℂ, (List.ofFn ξ : Multiset ℂ)=q.roots → (∀ i, ‖ξ i‖ ≤ 1) → ∀ ψ : ℝ,
        Tendsto (L q k ψ) atTop (𝓝 (D m q k ψ).toReal)

def H2 : Prop :=
  (let D := fun (m : ℕ) (G : ℂ[X]) (k : ℕ) (ψ : ℝ) => (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (m:ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞)))
  let S := fun (k : ℕ) (v : ℝ) => (∑ j ∈ Finset.range k, |Real.sin ((v+(j:ℝ)*Real.pi)/(k:ℝ))|)/(k:ℝ)
  let L := fun (q : ℂ[X]) (k : ℕ) (ψ T : ℝ) => 2*(q.natDegree:ℝ)*T - (1/2:ℝ)*(∫ z in Metric.closedBall (0:ℂ) T, ‖q.derivative.eval z/q.eval z‖ * S k (ψ-(q.eval z).arg+(k:ℝ)*(q.derivative.eval z/q.eval z).arg))
  ∀ (m k : ℕ), 2 ≤ m → 0 < k → ∀ q : ℂ[X], q.Monic → q.natDegree=m → q.coeff (m-1)=0 →
      ∀ ξ : Fin m → ℂ, (List.ofFn ξ : Multiset ℂ)=q.roots → (∀ i, ‖ξ i‖ ≤ 1) → ∀ ψ : ℝ,
        Tendsto (L q k ψ) atTop (𝓝 (D m q k ψ).toReal)) →
  (let E := fun (m : ℕ) (ξ : Fin m → ℂ) => (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖))
  let D := fun (m : ℕ) (G : ℂ[X]) (k : ℕ) (ψ : ℝ) => (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (m:ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞)))
  let S := fun (k : ℕ) (v : ℝ) => (∑ j ∈ Finset.range k, |Real.sin ((v+(j:ℝ)*Real.pi)/(k:ℝ))|)/(k:ℝ)
  let B := fun (q : ℂ[X]) (k : ℕ) (ψ T : ℝ) => (1/2:ℝ) * (∫ z in Metric.closedBall (0:ℂ) T, ‖q.derivative.eval z/q.eval z‖ * (S k (ψ-(q.eval z).arg+(k:ℝ)*(q.derivative.eval z/q.eval z).arg)-2/Real.pi))
  ∀ (m k : ℕ), 2 ≤ m → 0 < k → ∀ q : ℂ[X], q.Monic → q.natDegree=m → q.coeff (m-1)=0 →
      ∀ ξ : Fin m → ℂ, (List.ofFn ξ : Multiset ℂ)=q.roots → (∀ i, ‖ξ i‖ ≤ 1) → ∀ ψ : ℝ,
        ∀ K : ℝ, (∀ T : ℝ, 2 ≤ T → B q k ψ T ≤ K) →
        E m ξ ≤ ENNReal.ofReal ((D m q k ψ).toReal + K) ∧ 0 ≤ (D m q k ψ).toReal + K)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro h1 h2
  exact h2 h1
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
