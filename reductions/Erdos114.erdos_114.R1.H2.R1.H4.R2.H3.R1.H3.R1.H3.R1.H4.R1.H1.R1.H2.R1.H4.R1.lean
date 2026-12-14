import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1
open Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 6 → F.coeff 5 = 0 →
    ‖F.coeff 3‖ ≤ 3/5 →
    ‖F.coeff 4‖ ≤ 3/4 →
    3/5 ≤ ‖F.coeff 4‖ →
    ‖F.coeff 2‖ ≤ 786/1000 →
    575/1000 ≤ ‖F.coeff 1‖ →
    ∀ φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)),
    F.coeff 4 = (‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
    ∀ γ ∈ Icc ((252:ℝ)*(Real.pi/768)) ((288:ℝ)*(Real.pi/768)),
    (∀ t : ℝ, |(F.coeff 1*Complex.exp ((t:ℂ)*Complex.I)).im|=‖F.coeff 1‖*|Real.sin (t+γ)|) →
    ∃ A C : ℕ → ℝ, (∀ i < 768, 0 ≤ A i ∧ A i ≤ C i) ∧
    (let bad := fun θ h : ℝ => (let G := Polynomial.C ((6:ℂ)⁻¹) * hasseDeriv 1 (F.comp (Polynomial.C (Complex.exp ((θ:ℂ)*Complex.I))*Polynomial.X))
      let P := taylor ((h:ℂ)*Complex.I) G
      let S : ℝ[X] := Polynomial.ofFinsupp ⟨P.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
      ¬ S.Splits)
     ∀ (i : ℕ), i < 768 → ∀ θ ∈ Icc ((i:ℝ)*(Real.pi/768)) ((i+1:ℕ)*(Real.pi/768)),
       (∀ h ∈ Ioc 0 (A i), bad θ h ∧ bad θ (-h)) ∧
       (∀ h ∈ Ioc (A i) (C i), bad θ h ∨ bad θ (-h))) ∧
    Real.pi/768*(182741/1024) ≤ (Real.pi/768)*∑ i ∈ Finset.range 768,(A i+C i)

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 6 → F.coeff 5 = 0 →
    ‖F.coeff 3‖ ≤ 3/5 →
    ‖F.coeff 4‖ ≤ 3/4 →
    3/5 ≤ ‖F.coeff 4‖ →
    ‖F.coeff 2‖ ≤ 786/1000 →
    575/1000 ≤ ‖F.coeff 1‖ →
    ∀ φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)),
    F.coeff 4 = (‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
    ∀ γ ∈ Icc ((288:ℝ)*(Real.pi/768)) ((408:ℝ)*(Real.pi/768)),
    (∀ t : ℝ, |(F.coeff 1*Complex.exp ((t:ℂ)*Complex.I)).im|=‖F.coeff 1‖*|Real.sin (t+γ)|) →
    ∃ A C : ℕ → ℝ, (∀ i < 768, 0 ≤ A i ∧ A i ≤ C i) ∧
    (let bad := fun θ h : ℝ => (let G := Polynomial.C ((6:ℂ)⁻¹) * hasseDeriv 1 (F.comp (Polynomial.C (Complex.exp ((θ:ℂ)*Complex.I))*Polynomial.X))
      let P := taylor ((h:ℂ)*Complex.I) G
      let S : ℝ[X] := Polynomial.ofFinsupp ⟨P.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
      ¬ S.Splits)
     ∀ (i : ℕ), i < 768 → ∀ θ ∈ Icc ((i:ℝ)*(Real.pi/768)) ((i+1:ℕ)*(Real.pi/768)),
       (∀ h ∈ Ioc 0 (A i), bad θ h ∧ bad θ (-h)) ∧
       (∀ h ∈ Ioc (A i) (C i), bad θ h ∨ bad θ (-h))) ∧
    Real.pi/768*(182741/1024) ≤ (Real.pi/768)*∑ i ∈ Finset.range 768,(A i+C i)

def H3 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 6 → F.coeff 5 = 0 →
    ‖F.coeff 3‖ ≤ 3/5 →
    ‖F.coeff 4‖ ≤ 3/4 →
    3/5 ≤ ‖F.coeff 4‖ →
    ‖F.coeff 2‖ ≤ 786/1000 →
    575/1000 ≤ ‖F.coeff 1‖ →
    ∀ φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)),
    F.coeff 4 = (‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
    ∀ γ ∈ Icc ((408:ℝ)*(Real.pi/768)) ((456:ℝ)*(Real.pi/768)),
    (∀ t : ℝ, |(F.coeff 1*Complex.exp ((t:ℂ)*Complex.I)).im|=‖F.coeff 1‖*|Real.sin (t+γ)|) →
    ∃ A C : ℕ → ℝ, (∀ i < 768, 0 ≤ A i ∧ A i ≤ C i) ∧
    (let bad := fun θ h : ℝ => (let G := Polynomial.C ((6:ℂ)⁻¹) * hasseDeriv 1 (F.comp (Polynomial.C (Complex.exp ((θ:ℂ)*Complex.I))*Polynomial.X))
      let P := taylor ((h:ℂ)*Complex.I) G
      let S : ℝ[X] := Polynomial.ofFinsupp ⟨P.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
      ¬ S.Splits)
     ∀ (i : ℕ), i < 768 → ∀ θ ∈ Icc ((i:ℝ)*(Real.pi/768)) ((i+1:ℕ)*(Real.pi/768)),
       (∀ h ∈ Ioc 0 (A i), bad θ h ∧ bad θ (-h)) ∧
       (∀ h ∈ Ioc (A i) (C i), bad θ h ∨ bad θ (-h))) ∧
    Real.pi/768*(182741/1024) ≤ (Real.pi/768)*∑ i ∈ Finset.range 768,(A i+C i)

def H4 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 6 → F.coeff 5 = 0 →
    ‖F.coeff 3‖ ≤ 3/5 →
    ‖F.coeff 4‖ ≤ 3/4 →
    3/5 ≤ ‖F.coeff 4‖ →
    ‖F.coeff 2‖ ≤ 786/1000 →
    575/1000 ≤ ‖F.coeff 1‖ →
    ∀ φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)),
    F.coeff 4 = (‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
    ∀ γ ∈ Icc ((456:ℝ)*(Real.pi/768)) ((768:ℝ)*(Real.pi/768)),
    (∀ t : ℝ, |(F.coeff 1*Complex.exp ((t:ℂ)*Complex.I)).im|=‖F.coeff 1‖*|Real.sin (t+γ)|) →
    ∃ A C : ℕ → ℝ, (∀ i < 768, 0 ≤ A i ∧ A i ≤ C i) ∧
    (let bad := fun θ h : ℝ => (let G := Polynomial.C ((6:ℂ)⁻¹) * hasseDeriv 1 (F.comp (Polynomial.C (Complex.exp ((θ:ℂ)*Complex.I))*Polynomial.X))
      let P := taylor ((h:ℂ)*Complex.I) G
      let S : ℝ[X] := Polynomial.ofFinsupp ⟨P.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
      ¬ S.Splits)
     ∀ (i : ℕ), i < 768 → ∀ θ ∈ Icc ((i:ℝ)*(Real.pi/768)) ((i+1:ℕ)*(Real.pi/768)),
       (∀ h ∈ Ioc 0 (A i), bad θ h ∧ bad θ (-h)) ∧
       (∀ h ∈ Ioc (A i) (C i), bad θ h ∨ bad θ (-h))) ∧
    Real.pi/768*(182741/1024) ≤ (Real.pi/768)*∑ i ∈ Finset.range 768,(A i+C i)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 F hF hd hc c0 c1 c2 c3 c4 φ hφ hphase γ hγ hlow
  by_cases hcut0 : γ ≤ ((408:ℝ)*(Real.pi/768))
  · have hL0 : γ ∈ Icc ((252:ℝ)*(Real.pi/768)) ((408:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((288:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((252:ℝ)*(Real.pi/768)) ((288:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut1⟩
      exact h1 F hF hd hc c0 c1 c2 c3 c4 φ hφ hphase γ hL1 hlow
    · have hR1 : γ ∈ Icc ((288:ℝ)*(Real.pi/768)) ((408:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      exact h2 F hF hd hc c0 c1 c2 c3 c4 φ hφ hphase γ hR1 hlow
  · have hR0 : γ ∈ Icc ((408:ℝ)*(Real.pi/768)) ((768:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((456:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((408:ℝ)*(Real.pi/768)) ((456:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut1⟩
      exact h3 F hF hd hc c0 c1 c2 c3 c4 φ hφ hphase γ hL1 hlow
    · have hR1 : γ ∈ Icc ((456:ℝ)*(Real.pi/768)) ((768:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      exact h4 F hF hd hc c0 c1 c2 c3 c4 φ hφ hphase γ hR1 hlow
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1
