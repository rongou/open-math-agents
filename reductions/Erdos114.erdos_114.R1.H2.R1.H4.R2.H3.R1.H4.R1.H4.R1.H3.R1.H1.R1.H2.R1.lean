import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
open Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    ‖F.coeff 2‖ ≤ 425/1000 →
    ‖F.coeff 3‖ ≤ 271/1000 →
    ‖F.coeff 4‖ ≤ 660/1000 →
    ‖F.coeff 5‖ ≤ 755/1000 →
    1/2 ≤ ‖F.coeff 5‖ →
    47/100 ≤ ‖F.coeff 1‖ →
    ∀ φ ∈ Icc ((0:ℝ)*(Real.pi/1024)) ((146:ℝ)*(Real.pi/1024)),
    F.coeff 5 = (‖F.coeff 5‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
    ∀ γ ∈ Icc ((0:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)),
    (∀ t : ℝ, |(F.coeff 1*Complex.exp ((t:ℂ)*Complex.I)).im|=‖F.coeff 1‖*|Real.sin (t+γ)|) →
    ∃ A C : ℕ → ℝ, (∀ i < 1024, 0 ≤ A i ∧ A i ≤ C i) ∧
    (let bad := fun θ h : ℝ => (let G := Polynomial.C ((7:ℂ)⁻¹) * hasseDeriv 1 (F.comp (Polynomial.C (Complex.exp ((θ:ℂ)*Complex.I))*Polynomial.X))
      let P := taylor ((h:ℂ)*Complex.I) G
      let S : ℝ[X] := Polynomial.ofFinsupp ⟨P.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
      ¬ S.Splits)
     ∀ (i : ℕ), i < 1024 → ∀ θ ∈ Icc ((i:ℝ)*(Real.pi/1024)) ((i+1:ℕ)*(Real.pi/1024)),
       (∀ h ∈ Ioc 0 (A i), bad θ h ∧ bad θ (-h)) ∧
       (∀ h ∈ Ioc (A i) (C i), bad θ h ∨ bad θ (-h))) ∧
    Real.pi/1024*(244989/1024) ≤ (Real.pi/1024)*∑ i ∈ Finset.range 1024,(A i+C i)

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    ‖F.coeff 2‖ ≤ 425/1000 →
    ‖F.coeff 3‖ ≤ 271/1000 →
    ‖F.coeff 4‖ ≤ 660/1000 →
    ‖F.coeff 5‖ ≤ 755/1000 →
    1/2 ≤ ‖F.coeff 5‖ →
    47/100 ≤ ‖F.coeff 1‖ →
    ∀ φ ∈ Icc ((146:ℝ)*(Real.pi/1024)) ((293:ℝ)*(Real.pi/1024)),
    F.coeff 5 = (‖F.coeff 5‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
    ∀ γ ∈ Icc ((0:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)),
    (∀ t : ℝ, |(F.coeff 1*Complex.exp ((t:ℂ)*Complex.I)).im|=‖F.coeff 1‖*|Real.sin (t+γ)|) →
    ∃ A C : ℕ → ℝ, (∀ i < 1024, 0 ≤ A i ∧ A i ≤ C i) ∧
    (let bad := fun θ h : ℝ => (let G := Polynomial.C ((7:ℂ)⁻¹) * hasseDeriv 1 (F.comp (Polynomial.C (Complex.exp ((θ:ℂ)*Complex.I))*Polynomial.X))
      let P := taylor ((h:ℂ)*Complex.I) G
      let S : ℝ[X] := Polynomial.ofFinsupp ⟨P.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
      ¬ S.Splits)
     ∀ (i : ℕ), i < 1024 → ∀ θ ∈ Icc ((i:ℝ)*(Real.pi/1024)) ((i+1:ℕ)*(Real.pi/1024)),
       (∀ h ∈ Ioc 0 (A i), bad θ h ∧ bad θ (-h)) ∧
       (∀ h ∈ Ioc (A i) (C i), bad θ h ∨ bad θ (-h))) ∧
    Real.pi/1024*(244989/1024) ≤ (Real.pi/1024)*∑ i ∈ Finset.range 1024,(A i+C i)

def H3 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    ‖F.coeff 2‖ ≤ 425/1000 →
    ‖F.coeff 3‖ ≤ 271/1000 →
    ‖F.coeff 4‖ ≤ 660/1000 →
    ‖F.coeff 5‖ ≤ 755/1000 →
    1/2 ≤ ‖F.coeff 5‖ →
    47/100 ≤ ‖F.coeff 1‖ →
    ∀ φ ∈ Icc ((0:ℝ)*(Real.pi/1024)) ((146:ℝ)*(Real.pi/1024)),
    F.coeff 5 = (‖F.coeff 5‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
    ∀ γ ∈ Icc ((464:ℝ)*(Real.pi/1024)) ((1024:ℝ)*(Real.pi/1024)),
    (∀ t : ℝ, |(F.coeff 1*Complex.exp ((t:ℂ)*Complex.I)).im|=‖F.coeff 1‖*|Real.sin (t+γ)|) →
    ∃ A C : ℕ → ℝ, (∀ i < 1024, 0 ≤ A i ∧ A i ≤ C i) ∧
    (let bad := fun θ h : ℝ => (let G := Polynomial.C ((7:ℂ)⁻¹) * hasseDeriv 1 (F.comp (Polynomial.C (Complex.exp ((θ:ℂ)*Complex.I))*Polynomial.X))
      let P := taylor ((h:ℂ)*Complex.I) G
      let S : ℝ[X] := Polynomial.ofFinsupp ⟨P.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
      ¬ S.Splits)
     ∀ (i : ℕ), i < 1024 → ∀ θ ∈ Icc ((i:ℝ)*(Real.pi/1024)) ((i+1:ℕ)*(Real.pi/1024)),
       (∀ h ∈ Ioc 0 (A i), bad θ h ∧ bad θ (-h)) ∧
       (∀ h ∈ Ioc (A i) (C i), bad θ h ∨ bad θ (-h))) ∧
    Real.pi/1024*(244989/1024) ≤ (Real.pi/1024)*∑ i ∈ Finset.range 1024,(A i+C i)

def H4 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    ‖F.coeff 2‖ ≤ 425/1000 →
    ‖F.coeff 3‖ ≤ 271/1000 →
    ‖F.coeff 4‖ ≤ 660/1000 →
    ‖F.coeff 5‖ ≤ 755/1000 →
    1/2 ≤ ‖F.coeff 5‖ →
    47/100 ≤ ‖F.coeff 1‖ →
    ∀ φ ∈ Icc ((146:ℝ)*(Real.pi/1024)) ((293:ℝ)*(Real.pi/1024)),
    F.coeff 5 = (‖F.coeff 5‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
    ∀ γ ∈ Icc ((464:ℝ)*(Real.pi/1024)) ((1024:ℝ)*(Real.pi/1024)),
    (∀ t : ℝ, |(F.coeff 1*Complex.exp ((t:ℂ)*Complex.I)).im|=‖F.coeff 1‖*|Real.sin (t+γ)|) →
    ∃ A C : ℕ → ℝ, (∀ i < 1024, 0 ≤ A i ∧ A i ≤ C i) ∧
    (let bad := fun θ h : ℝ => (let G := Polynomial.C ((7:ℂ)⁻¹) * hasseDeriv 1 (F.comp (Polynomial.C (Complex.exp ((θ:ℂ)*Complex.I))*Polynomial.X))
      let P := taylor ((h:ℂ)*Complex.I) G
      let S : ℝ[X] := Polynomial.ofFinsupp ⟨P.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
      ¬ S.Splits)
     ∀ (i : ℕ), i < 1024 → ∀ θ ∈ Icc ((i:ℝ)*(Real.pi/1024)) ((i+1:ℕ)*(Real.pi/1024)),
       (∀ h ∈ Ioc 0 (A i), bad θ h ∧ bad θ (-h)) ∧
       (∀ h ∈ Ioc (A i) (C i), bad θ h ∨ bad θ (-h))) ∧
    Real.pi/1024*(244989/1024) ≤ (Real.pi/1024)*∑ i ∈ Finset.range 1024,(A i+C i)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 F hF hd hc c0 c1 c2 c3 c4 c5 φ hφ hphase γ hγ hlow
  by_cases hcut0 : γ ≤ ((464:ℝ)*(Real.pi/1024))
  · have hL0 : γ ∈ Icc ((0:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((146:ℝ)*(Real.pi/1024))
    · have hL1 : φ ∈ Icc ((0:ℝ)*(Real.pi/1024)) ((146:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut1⟩
      exact h1 F hF hd hc c0 c1 c2 c3 c4 c5 φ hL1 hphase γ hL0 hlow
    · have hR1 : φ ∈ Icc ((146:ℝ)*(Real.pi/1024)) ((293:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      exact h2 F hF hd hc c0 c1 c2 c3 c4 c5 φ hR1 hphase γ hL0 hlow
  · have hR0 : γ ∈ Icc ((464:ℝ)*(Real.pi/1024)) ((1024:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((146:ℝ)*(Real.pi/1024))
    · have hL1 : φ ∈ Icc ((0:ℝ)*(Real.pi/1024)) ((146:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut1⟩
      exact h3 F hF hd hc c0 c1 c2 c3 c4 c5 φ hL1 hphase γ hR0 hlow
    · have hR1 : φ ∈ Icc ((146:ℝ)*(Real.pi/1024)) ((293:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      exact h4 F hF hd hc c0 c1 c2 c3 c4 c5 φ hR1 hphase γ hR0 hlow
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
