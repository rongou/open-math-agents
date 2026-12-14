import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H3_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
open Polynomial Complex Metric Set MeasureTheory Filter
open scoped ENNReal
def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →∃ Q : ℂ[X], Q.Monic ∧ Q.natDegree = 7 ∧ Q.coeff 6 = 0 ∧
  (limUnder atTop (fun R : ℝ => 2*(7:ℝ)*R-(μH[1] (Q.eval ⁻¹' (Complex.ofReal '' Icc (-(R^7)) (R^7)))).toReal)) = (limUnder atTop (fun R : ℝ => 2*(7:ℝ)*R-(μH[1] (F.eval ⁻¹' (Complex.ofReal '' Icc (-(R^7)) (R^7)))).toReal)) ∧ (∀ j ≤ 7, ‖Q.coeff j‖ = ‖F.coeff j‖) ∧
  ∃ φ ∈ Icc (0:ℝ) (2*Real.pi/7), Q.coeff 5 = (‖Q.coeff 5‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I)

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    ‖F.coeff 2‖ ≤ 159/500 → ‖F.coeff 3‖ ≤ 27/100 → ‖F.coeff 4‖ ≤ 33/50 →
    ‖F.coeff 5‖ ≤ 1/2 → 23/32 ≤ ‖F.coeff 1‖ →∀ φ ∈ Icc (0*(Real.pi/84)) (24*(Real.pi/84)),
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
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →∀ θ h : ℝ, (let G := Polynomial.C ((7:ℂ)⁻¹) * hasseDeriv 1 (F.comp (Polynomial.C (Complex.exp ((θ:ℂ)*Complex.I))*Polynomial.X))
      let P := taylor ((h:ℂ)*Complex.I) G
      let S : ℝ[X] := Polynomial.ofFinsupp ⟨P.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
      ¬ S.Splits) →
    ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im = h}.encard : ℝ≥0∞) ≤ 5

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro hrot hgrid hcount F hF hd hc a2 a3 a4 a5 a1
  obtain ⟨Q,hQ,hD,hC,hL,hnorm,φ,hφ,hphase⟩ := hrot F hF hd hc
  obtain ⟨A,C,hAC,hbad,hnum⟩ := hgrid Q hQ hD hC
    (by rwa [hnorm 2 (by decide)]) (by rwa [hnorm 3 (by decide)])
    (by rwa [hnorm 4 (by decide)]) (by rwa [hnorm 5 (by decide)])
    (by rwa [hnorm 1 (by decide)]) φ ⟨by simpa using hφ.1, by linarith only [hφ.2]⟩ hphase
  refine ⟨Q,hQ,hD,hC,hL.le,168,by decide,A,C,hAC,?_,hnum⟩
  dsimp only at hbad ⊢
  intro i hi θ hθ
  obtain ⟨ha,hb⟩ := hbad i hi θ hθ
  exact ⟨fun h hh => ⟨hcount Q hQ hD hC θ h (ha h hh).1,
      hcount Q hQ hD hC θ (-h) (ha h hh).2⟩,
    fun h hh => (hb h hh).imp (hcount Q hQ hD hC θ h) (hcount Q hQ hD hC θ (-h))⟩
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
