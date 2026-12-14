import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1_H4_R1
open Polynomial MeasureTheory Filter Set Finset Metric
open scoped ENNReal NNReal Topology BigOperators
noncomputable section
def H1 : Prop :=
let E := fun (m : ℕ) (ξ : Fin m → ℂ) => (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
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
        E m ξ ≤ ENNReal.ofReal ((D m q k ψ).toReal + K) ∧ 0 ≤ (D m q k ψ).toReal + K

def H2 : Prop :=
let S := fun (k : ℕ) (v : ℝ) => (∑ j ∈ Finset.range k, |Real.sin ((v+(j:ℝ)*Real.pi)/(k:ℝ))|)/(k:ℝ)
  let B := fun (q : ℂ[X]) (k : ℕ) (ψ T : ℝ) => (1/2:ℝ) * (∫ z in Metric.closedBall (0:ℂ) T, ‖q.derivative.eval z/q.eval z‖ * (S k (ψ-(q.eval z).arg+(k:ℝ)*(q.derivative.eval z/q.eval z).arg)-2/Real.pi))
  ∀ m k : ℕ, 2 ≤ m → 2 ≤ k → 256 ≤ m+k → 4*(m+k) ≤ k^2 →
    ∀ q : ℂ[X], q.Monic → q.natDegree=m → q.coeff (m-1)=0 →
      ∀ ξ : Fin m → ℂ, (List.ofFn ξ : Multiset ℂ)=q.roots → (∀ i, ‖ξ i‖≤1) →
      ∀ ψ T : ℝ, 2 ≤ T → B q k ψ T ≤ (423/1000:ℝ)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro hcore hbias m k hm hk hn hks q hq hd hc ξ hξ hunit ψ
  obtain ⟨h, hn₀⟩ := hcore m k hm (by omega) q hq hd hc ξ hξ hunit ψ (423/1000)
    (hbias m k hm hk hn hks q hq hd hc ξ hξ hunit ψ)
  exact h.trans (ENNReal.ofReal_add_le.trans (add_le_add_left ENNReal.ofReal_toReal_le _))
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1_H4_R1
