import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1
open Polynomial Set MeasureTheory Filter
open scoped ENNReal
def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    ‖F.coeff 2‖ ≤ 425/1000 →
    ‖F.coeff 3‖ ≤ 271/1000 →
    ‖F.coeff 4‖ ≤ 660/1000 →
    ‖F.coeff 5‖ ≤ 853/1000 →
    755/1000 ≤ ‖F.coeff 5‖ →
    2/5 ≤ ‖F.coeff 1‖ →
    ∃ Q : ℂ[X], Q.Monic ∧ Q.natDegree = 7 ∧ Q.coeff 6 = 0 ∧ (limUnder atTop (fun R : ℝ => 2 * (7 : ℝ) * R - (μH[1] (Q.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 7)) (R ^ 7)))).toReal)) ≤ (limUnder atTop (fun R : ℝ => 2 * (7 : ℝ) * R - (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 7)) (R ^ 7)))).toReal)) ∧
    ∃ N : ℕ, 0 < N ∧ ∃ A C : ℕ → ℝ,
    (∀ i < N, 0 ≤ A i ∧ A i ≤ C i) ∧
    (let bad := fun θ h : ℝ => ({z : ℂ | (Q.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im = h}.encard : ℝ≥0∞) ≤ 5
     ∀ i < N, ∀ θ ∈ Icc ((i:ℝ)*(Real.pi/N)) ((i+1:ℕ)*(Real.pi/N)),
       (∀ h ∈ Ioc 0 (A i), bad θ h ∧ bad θ (-h)) ∧
       (∀ h ∈ Ioc (A i) (C i), bad θ h ∨ bad θ (-h))) ∧ Real.pi/2048*(489978/1024) ≤ (Real.pi/N)*∑ i ∈ Finset.range N,(A i+C i)

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    ∀ N : ℕ, 0 < N → ∀ A C : ℕ → ℝ,
    (∀ i < N, 0 ≤ A i ∧ A i ≤ C i) →
    (let bad := fun θ h : ℝ => ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im = h}.encard : ℝ≥0∞) ≤ 5
     ∀ i < N, ∀ θ ∈ Icc ((i:ℝ)*(Real.pi/N)) ((i+1:ℕ)*(Real.pi/N)),
       (∀ h ∈ Ioc 0 (A i), bad θ h ∧ bad θ (-h)) ∧
       (∀ h ∈ Ioc (A i) (C i), bad θ h ∨ bad θ (-h))) →
    (Real.pi/N)*∑ i ∈ Finset.range N,(A i+C i) ≤ (limUnder atTop (fun R : ℝ => 2 * (7 : ℝ) * R - (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 7)) (R ^ 7)))).toReal))

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1.H4 := by
  intro hwitness harea F hF hd hc h0 h1 h2 h3 h4 h5
  obtain ⟨Q,hQ,hD,hC,hL,N,hN,A,C,hAC,hbad,hnum⟩ := hwitness F hF hd hc h0 h1 h2 h3 h4 h5
  exact hnum.trans ((harea Q hQ hD hC N hN A C hAC hbad).trans hL)
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1
