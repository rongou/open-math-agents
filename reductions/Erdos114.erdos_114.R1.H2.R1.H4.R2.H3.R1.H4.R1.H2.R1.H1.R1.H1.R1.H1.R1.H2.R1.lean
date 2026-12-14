import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
open Polynomial MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section

def H1 : Prop :=
  let E := fun (m : ℕ) (ξ : Fin m → ℂ) => (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖));
  let D := fun (m : ℕ) (G : ℂ[X]) (k : ℕ) (ψ : ℝ) => (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (m:ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞)));
    ∀ (m k : ℕ) (a b : ℝ), 0 < a → 0 ≤ b →
      (∀ q : ℂ[X], q.Monic → q.natDegree=m → q.coeff (m-1)=0 →
        ∀ η : Fin m → ℂ, (List.ofFn η : Multiset ℂ)=q.roots → (∀ i, ‖η i‖ ≤ 1) →
        ∀ ψ : ℝ, ENNReal.ofReal a * E m η ≤ D m q k ψ + ENNReal.ofReal b) →
      ∀ G : ℂ[X], G.Monic → G.natDegree=m → G.coeff (m-1)=0 →
      ∀ ξ : Fin G.natDegree → ℂ, (List.ofFn ξ : Multiset ℂ)=G.roots →
      ∀ R : ℝ, 0 ≤ R → (∀ i, ‖ξ i‖ ≤ R) → ∀ ψ : ℝ,
        ENNReal.ofReal a * E G.natDegree ξ ≤ D m G k ψ + ENNReal.ofReal (R*b)

def H2 : Prop :=
  let E := fun (m : ℕ) (ξ : Fin m → ℂ) => (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖));
  let D := fun (m : ℕ) (G : ℂ[X]) (k : ℕ) (ψ : ℝ) => (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (m:ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞)));
    ∀ k : ℕ, 4 ≤ k → k ≤ 4 →
      let sample : Array ℚ := #[0, 0, 409/250, 29/50, 1/4];
      let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000]
    ∀ q : ℂ[X], q.Monic → q.natDegree=7-k → q.coeff (7-k-1)=0 →
      ∀ η : Fin (7-k) → ℂ, (List.ofFn η : Multiset ℂ)=q.roots →
        (∀ i, ‖η i‖ ≤ 1) → ∀ ψ : ℝ,
        ENNReal.ofReal ((gain[k]?.getD 0:ℚ):ℝ) * E (7-k) η ≤ 
          D (7-k) q k ψ + ENNReal.ofReal ((sample[k]?.getD 0:ℚ):ℝ)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro hs hU F hF hd hc k hk hkn
  let sample : Array ℚ := #[0, 0, 409/250, 29/50, 1/4]
  let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000]
  let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
  have hk' : k  <  F.natDegree := by omega
  have hdf : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk'.le).ne'
  have htop : (derivative^[k] F).coeff (F.natDegree-k) = (F.natDegree.descFactorial k : ℂ) := by
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hk'.le, hF.coeff_natDegree,nsmul_eq_mul,mul_one]
  have hd' : G.natDegree = 7-k := by
    dsimp only [G]
    rw [natDegree_C_mul (inv_ne_zero hdf), ← hd]
    apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_iterate_derivative F k)
    rwa [htop]
  have hG : G.Monic := by
    change G.leadingCoeff = 1
    rw [←coeff_natDegree,hd',←hd]
    simp only [G,coeff_C_mul,htop,inv_mul_cancel₀ hdf]
  have hcen : G.coeff (7-k-1)=0 := by
    simp only [G,coeff_C_mul,coeff_iterate_derivative]
    rw [show 7-k-1+k = 7-1 by omega,hc,smul_zero,mul_zero]
  have hsam : 0 ≤ ((sample[k]?.getD 0:ℚ):ℝ) := by interval_cases k <;> norm_num [sample]
  have hgain : 0  <  ((gain[k]?.getD 0:ℚ):ℝ) := by interval_cases k <;> norm_num [gain]
  have H := hs (7-k) k ((gain[k]?.getD 0:ℚ):ℝ) ((sample[k]?.getD 0:ℚ):ℝ)
    hgain hsam (hU k hk hkn) G hG hd' hcen
  dsimp only
  intro ψ hD ξ hξ R hR hM
  have he := H ξ hξ R hR hM ψ
  dsimp only at he
  have h := he.trans (add_le_add hD le_rfl)
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ (367/500:ℝ)) (mul_nonneg hR hsam)] at h
  have hz : ENNReal.ofReal ((gain[k]?.getD 0:ℚ):ℝ) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hgain)
  apply (ENNReal.mul_le_mul_iff_right hz ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hgain.le]
  have hr : ((gain[k]?.getD 0:ℚ):ℝ) * (((367/500:ℝ)+((sample[k]?.getD 0:ℚ):ℝ)*R)/((gain[k]?.getD 0:ℚ):ℝ))
      = (367/500:ℝ)+R*((sample[k]?.getD 0:ℚ):ℝ) := by field_simp <;> ring
  rw [hr]
  exact h
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
