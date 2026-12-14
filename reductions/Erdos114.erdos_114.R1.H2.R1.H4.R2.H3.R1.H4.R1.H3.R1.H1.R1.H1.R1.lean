import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
open Polynomial MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section

def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    (limUnder atTop (fun R : ℝ => 2 * (7 : ℝ) * R - (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 7)) (R ^ 7)))).toReal)) ≤ 367/500 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 4 →
    let sample : Array ℚ := #[0, 0, 409/250, 29/50, 1/4]
    let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000]
    let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
    ∀ (ξ : Fin G.natDegree → ℂ), (List.ofFn ξ : Multiset ℂ) = G.roots →
      ∀ R : ℝ, 0 ≤ R → (∀ i, ‖ξ i‖ ≤ R) →
      (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
        ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) ≤
      ENNReal.ofReal (((367/500:ℝ)+(sample[k]?.getD 0:ℚ)*R)/(gain[k]?.getD 0:ℚ))

def H2 : Prop :=
  ∀ (m : ℕ) (ξ : Fin m → ℂ), 2 ≤ m → (∑ j, ξ j)=0 → ∀ i,
    ENNReal.ofReal ((913/500:ℝ)*‖ξ i‖) ≤
      (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
        ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖))

set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro he hs F hF hd hc hl k hk hkn
  let sample : Array ℚ := #[0, 0, 409/250, 29/50, 1/4]
  let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000]
  let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
  have hk' : k < F.natDegree := by omega
  have hdf : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk'.le).ne'
  have htop : (derivative^[k] F).coeff (F.natDegree-k) = (F.natDegree.descFactorial k : ℂ) := by
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hk'.le, hF.coeff_natDegree,
      nsmul_eq_mul, mul_one]
  have hd' : G.natDegree = F.natDegree-k := by
    dsimp only [G]
    rw [natDegree_C_mul (inv_ne_zero hdf)]
    apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_iterate_derivative F k)
    rwa [htop]
  have hG : G.Monic := by
    change G.leadingCoeff = 1
    rw [←coeff_natDegree,hd']
    simp only [G,coeff_C_mul,htop,inv_mul_cancel₀ hdf]
  have hcen : G.coeff (G.natDegree-1)=0 := by
    rw [hd']
    simp only [G,coeff_C_mul,coeff_iterate_derivative]
    rw [show F.natDegree-k-1+k = 7-1 by omega,hc,smul_zero,mul_zero]
  let L := G.roots.toList
  have hL : L.length=G.natDegree := by
    simp only [L,Multiset.length_toList,←(IsAlgClosed.splits G).natDegree_eq_card_roots]
  let ξ : Fin G.natDegree → ℂ := fun i => L.get (Fin.cast hL.symm i)
  have hξ : (List.ofFn ξ : Multiset ℂ)=G.roots := by
    have h : List.ofFn ξ = L := by
      apply List.ext_getElem
      · simp [hL]
      · intro i hi hj
        simp [ξ,List.get_eq_getElem]
    rw [h]
    exact Multiset.coe_toList _
  have hcenter : ∑ j, ξ j=0 := by
    have hh : G.roots.sum=0 := by
      rw [←nextCoeff_of_natDegree_pos (by omega)] at hcen
      rw [(IsAlgClosed.splits G).nextCoeff_eq_neg_sum_roots_of_monic hG] at hcen
      exact neg_eq_zero.mp hcen
    rw [←hξ] at hh
    simpa only [Multiset.sum_coe,List.sum_ofFn] using hh
  have hn : (Finset.univ : Finset (Fin G.natDegree)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖ξ j‖) hn
  have hM (j) := hi j (Finset.mem_univ _)
  let R := ‖ξ i‖
  have hR : 0 ≤ R := norm_nonneg _
  have hsam : 0 ≤ ((sample[k]?.getD 0:ℚ):ℝ) := by
    interval_cases k <;> norm_num [sample]
  have hgain : 0 < ((gain[k]?.getD 0:ℚ):ℝ) := by
    interval_cases k <;> norm_num [gain]
  let A := ((367/500:ℝ)+(sample[k]?.getD 0:ℚ)*R)/((913/500:ℝ)*(gain[k]?.getD 0:ℚ))
  have hA : 0 < A := by dsimp only [A]; positivity
  have hbudget : (913/500:ℝ)*(gain[k]?.getD 0:ℚ)*A = (367/500:ℝ)+(sample[k]?.getD 0:ℚ)*R := by
    dsimp only [A]
    field_simp
  have hU := he F hF hd hc hl k hk hkn ξ hξ R hR hM
  have hU' : (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
      ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) ≤ ENNReal.ofReal ((913/500:ℝ)*A) := by
    convert hU using 2
    dsimp only [A,R,sample,gain]
    field_simp
  have hlow := (hs G.natDegree ξ (by omega) hcenter i).trans hU'
  have hlow' := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (913/500:ℝ)*A)).mp hlow
  have hrA : R ≤ A := by change ‖ξ i‖ ≤ A; linarith
  exact ⟨ξ,hξ,i,A,hA,hrA,hM,hU',hbudget.le⟩
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
