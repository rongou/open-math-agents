import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1
open Polynomial Complex Metric Set MeasureTheory Filter
open scoped ENNReal
def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →∃ Q : ℂ[X], Q.Monic ∧ Q.natDegree = 7 ∧ Q.coeff 6 = 0 ∧
  (limUnder atTop (fun R : ℝ => 2*(7:ℝ)*R-(μH[1] (Q.eval ⁻¹' (Complex.ofReal '' Icc (-(R^7)) (R^7)))).toReal)) = (limUnder atTop (fun R : ℝ => 2*(7:ℝ)*R-(μH[1] (F.eval ⁻¹' (Complex.ofReal '' Icc (-(R^7)) (R^7)))).toReal)) ∧ (∀ j ≤ 7, ‖Q.coeff j‖ = ‖F.coeff j‖) ∧
  ∃ φ ∈ Icc (0:ℝ) (2*Real.pi/7), Q.coeff 5 = (‖Q.coeff 5‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I)
def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    ‖F.coeff 2‖ ≤ 425/1000 →
    ‖F.coeff 3‖ ≤ 271/1000 →
    ‖F.coeff 4‖ ≤ 660/1000 →
    ‖F.coeff 5‖ ≤ 853/1000 →
    755/1000 ≤ ‖F.coeff 5‖ →
    2/5 ≤ ‖F.coeff 1‖ →
    ∀ φ ∈ Icc ((0:ℝ)*(Real.pi/2048)) ((586:ℝ)*(Real.pi/2048)),
    F.coeff 5 = (‖F.coeff 5‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
    ∀ γ ∈ Icc ((0:ℝ)*(Real.pi/2048)) ((2048:ℝ)*(Real.pi/2048)),
    (∀ t : ℝ, |(F.coeff 1*Complex.exp ((t:ℂ)*Complex.I)).im|=‖F.coeff 1‖*|Real.sin (t+γ)|) →
    ∃ A C : ℕ → ℝ, (∀ i < 2048, 0 ≤ A i ∧ A i ≤ C i) ∧
    (let bad := fun θ h : ℝ => (let G := Polynomial.C ((7:ℂ)⁻¹) * hasseDeriv 1 (F.comp (Polynomial.C (Complex.exp ((θ:ℂ)*Complex.I))*Polynomial.X))
      let P := taylor ((h:ℂ)*Complex.I) G
      let S : ℝ[X] := Polynomial.ofFinsupp ⟨P.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
      ¬ S.Splits)
     ∀ (i : ℕ), i < 2048 → ∀ θ ∈ Icc ((i:ℝ)*(Real.pi/2048)) ((i+1:ℕ)*(Real.pi/2048)),
       (∀ h ∈ Ioc 0 (A i), bad θ h ∧ bad θ (-h)) ∧
       (∀ h ∈ Ioc (A i) (C i), bad θ h ∨ bad θ (-h))) ∧
    Real.pi/2048*(489978/1024) ≤ (Real.pi/2048)*∑ i ∈ Finset.range 2048,(A i+C i)
def H3 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →∀ θ h : ℝ, (let G := Polynomial.C ((7:ℂ)⁻¹) * hasseDeriv 1 (F.comp (Polynomial.C (Complex.exp ((θ:ℂ)*Complex.I))*Polynomial.X))
      let P := taylor ((h:ℂ)*Complex.I) G
      let S : ℝ[X] := Polynomial.ofFinsupp ⟨P.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
      ¬ S.Splits) →
    ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im = h}.encard : ℝ≥0∞) ≤ 5
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro hrot hgrid hcount F hF hd hc c0 c1 c2 c3 c4 c5
  obtain ⟨Q,hQ,hD,hC,hL,hnorm,φ,hφ,hphase⟩ := hrot F hF hd hc
  have gamma_exists : ∃ γ ∈ Icc (0:ℝ) Real.pi, ∀ t : ℝ,
      |(Q.coeff 1*Complex.exp ((t:ℂ)*Complex.I)).im|=‖Q.coeff 1‖*|Real.sin (t+γ)| := by
    let z := Q.coeff 1
    have eqn (θ : ℝ) : |(z*Complex.exp ((θ:ℂ)*Complex.I)).im| = ‖z‖*|Real.sin (θ+z.arg)| := by
      have he : z*Complex.exp ((θ:ℂ)*Complex.I) =
          (‖z‖:ℂ)*Complex.exp (((θ+z.arg:ℝ):ℂ)*Complex.I) := by
        conv_lhs => lhs; rw [←Complex.norm_mul_exp_arg_mul_I z]
        rw [Complex.ofReal_add,add_mul,Complex.exp_add]
        ring
      rw [he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
        Complex.exp_ofReal_mul_I_im,abs_mul,abs_of_nonneg (norm_nonneg _)]
    by_cases hs : 0 ≤ z.arg
    · exact ⟨z.arg,⟨hs,Complex.arg_le_pi z⟩,eqn⟩
    · refine ⟨z.arg+Real.pi,⟨by linarith only [Complex.neg_pi_lt_arg z],by linarith⟩,?_⟩
      intro θ
      change |(z*Complex.exp ((θ:ℂ)*Complex.I)).im| = ‖z‖*|Real.sin (θ+(z.arg+Real.pi))|
      rw [eqn,←add_assoc θ,Real.sin_add_pi,abs_neg]
  obtain ⟨γ,hγ,hgamma⟩ := gamma_exists
  obtain ⟨A,C,hAC,hbad,hnum⟩ := hgrid Q hQ hD hC
    (by rw [hnorm 2 (by decide)]; exact c0)
    (by rw [hnorm 3 (by decide)]; exact c1)
    (by rw [hnorm 4 (by decide)]; exact c2)
    (by rw [hnorm 5 (by decide)]; exact c3)
    (by rw [hnorm 5 (by decide)]; exact c4)
    (by rw [hnorm 1 (by decide)]; exact c5)
    φ ⟨by simpa using hφ.1, by linarith only [hφ.2,Real.pi_pos]⟩ hphase
    γ ⟨by simpa using hγ.1, by linarith only [hγ.2]⟩ hgamma
  refine ⟨Q,hQ,hD,hC,hL.le,2048,by decide,A,C,hAC,?_,hnum⟩
  dsimp only at hbad ⊢
  intro i hi θ hθ
  obtain ⟨ha,hb⟩ := hbad i hi θ hθ
  exact ⟨fun h hh => ⟨hcount Q hQ hD hC θ h (ha h hh).1,
      hcount Q hQ hD hC θ (-h) (ha h hh).2⟩,
    fun h hh => (hb h hh).imp (hcount Q hQ hD hC θ h) (hcount Q hQ hD hC θ (-h))⟩
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1
