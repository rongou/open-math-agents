import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
open Polynomial Complex Metric Set MeasureTheory Filter
open scoped ENNReal
def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    ‖F.coeff 2‖ ≤ 159/500 → ‖F.coeff 3‖ ≤ 27/100 → ‖F.coeff 4‖ ≤ 33/50 →
    ‖F.coeff 5‖ ≤ 1/2 → 23/32 ≤ ‖F.coeff 1‖ →∀ φ ∈ Icc (0*(Real.pi/84)) (8*(Real.pi/84)),
    F.coeff 5 = (‖F.coeff 5‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
    ∃ A C : ℕ → ℝ, (∀ i < 168, 0 ≤ A i ∧ A i ≤ C i) ∧
    (let bad := fun θ h : ℝ => (let G := Polynomial.C ((7:ℂ)⁻¹) * hasseDeriv 1 (F.comp (Polynomial.C (Complex.exp ((θ:ℂ)*Complex.I))*Polynomial.X))
      let P := taylor ((h:ℂ)*Complex.I) G
      let S : ℝ[X] := Polynomial.ofFinsupp ⟨P.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
      ¬ S.Splits)
     ∀ (i : ℕ), i < 168 → ∀ θ ∈ Icc ((i:ℝ)*(Real.pi/168)) ((i+1:ℕ)*(Real.pi/168)),
       (∀ h ∈ Ioc 0 (A i), bad θ h ∧ bad θ (-h)) ∧
       (∀ h ∈ Ioc (A i) (C i), bad θ h ∨ bad θ (-h))) ∧
    Real.pi/168*(10128/256) ≤ (Real.pi/168)*∑ i ∈ Finset.range 168,(A i+C i)

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    ‖F.coeff 2‖ ≤ 159/500 → ‖F.coeff 3‖ ≤ 27/100 → ‖F.coeff 4‖ ≤ 33/50 →
    ‖F.coeff 5‖ ≤ 1/2 → 23/32 ≤ ‖F.coeff 1‖ →∀ φ ∈ Icc (8*(Real.pi/84)) (16*(Real.pi/84)),
    F.coeff 5 = (‖F.coeff 5‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
    ∃ A C : ℕ → ℝ, (∀ i < 168, 0 ≤ A i ∧ A i ≤ C i) ∧
    (let bad := fun θ h : ℝ => (let G := Polynomial.C ((7:ℂ)⁻¹) * hasseDeriv 1 (F.comp (Polynomial.C (Complex.exp ((θ:ℂ)*Complex.I))*Polynomial.X))
      let P := taylor ((h:ℂ)*Complex.I) G
      let S : ℝ[X] := Polynomial.ofFinsupp ⟨P.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
      ¬ S.Splits)
     ∀ (i : ℕ), i < 168 → ∀ θ ∈ Icc ((i:ℝ)*(Real.pi/168)) ((i+1:ℕ)*(Real.pi/168)),
       (∀ h ∈ Ioc 0 (A i), bad θ h ∧ bad θ (-h)) ∧
       (∀ h ∈ Ioc (A i) (C i), bad θ h ∨ bad θ (-h))) ∧
    Real.pi/168*(10128/256) ≤ (Real.pi/168)*∑ i ∈ Finset.range 168,(A i+C i)

def H3 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    ‖F.coeff 2‖ ≤ 159/500 → ‖F.coeff 3‖ ≤ 27/100 → ‖F.coeff 4‖ ≤ 33/50 →
    ‖F.coeff 5‖ ≤ 1/2 → 23/32 ≤ ‖F.coeff 1‖ →∀ φ ∈ Icc (16*(Real.pi/84)) (24*(Real.pi/84)),
    F.coeff 5 = (‖F.coeff 5‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
    ∃ A C : ℕ → ℝ, (∀ i < 168, 0 ≤ A i ∧ A i ≤ C i) ∧
    (let bad := fun θ h : ℝ => (let G := Polynomial.C ((7:ℂ)⁻¹) * hasseDeriv 1 (F.comp (Polynomial.C (Complex.exp ((θ:ℂ)*Complex.I))*Polynomial.X))
      let P := taylor ((h:ℂ)*Complex.I) G
      let S : ℝ[X] := Polynomial.ofFinsupp ⟨P.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
      ¬ S.Splits)
     ∀ (i : ℕ), i < 168 → ∀ θ ∈ Icc ((i:ℝ)*(Real.pi/168)) ((i+1:ℕ)*(Real.pi/168)),
       (∀ h ∈ Ioc 0 (A i), bad θ h ∧ bad θ (-h)) ∧
       (∀ h ∈ Ioc (A i) (C i), bad θ h ∨ bad θ (-h))) ∧
    Real.pi/168*(10128/256) ≤ (Real.pi/168)*∑ i ∈ Finset.range 168,(A i+C i)

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 F hF hd hc a2 a3 a4 a5 a1 φ hφ hphase
  by_cases h : φ ≤ 8*(Real.pi/84)
  · exact h1 F hF hd hc a2 a3 a4 a5 a1 φ ⟨hφ.1,h⟩ hphase
  by_cases h' : φ ≤ 16*(Real.pi/84)
  · exact h2 F hF hd hc a2 a3 a4 a5 a1 φ ⟨(lt_of_not_ge h).le,h'⟩ hphase
  · exact h3 F hF hd hc a2 a3 a4 a5 a1 φ ⟨(lt_of_not_ge h').le,hφ.2⟩ hphase
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
