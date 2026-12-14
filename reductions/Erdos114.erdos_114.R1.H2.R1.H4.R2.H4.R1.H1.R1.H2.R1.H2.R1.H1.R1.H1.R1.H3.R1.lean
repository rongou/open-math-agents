import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Separate the finite angular strip certificate from the general Crofton area estimate. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
private theorem normalizeUnitTarget (n : ℕ) (hn : 2 ≤ n) (F : ℂ[X])
    (hF : F.Monic) (hd : F.natDegree = n) (hc : F.coeff (n - 1) = 0)
    (w u : ℂ) (hu : ‖u‖ = 1) :
    ∃ G : ℂ[X], G.Monic ∧ G.natDegree = n ∧ G.coeff (n - 1) = 0 ∧
      (∀ j : ℕ, 0 < j → ‖G.coeff j‖ = ‖F.coeff j‖) ∧
      limUnder atTop (fun R : ℝ => 2 * (n : ℝ) * R -
        (μH[1] (G.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ n)) (R ^ n)))).toReal) =
      limUnder atTop (fun R : ℝ => 2 * (n : ℝ) * R -
        (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w + u * (t : ℂ)) '' Set.Icc (-(R ^ n)) (R ^ n)))).toReal) := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  have hn0 : 0 < n := by omega
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u hn0
  have hvnorm : ‖v‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg v) hn0.ne').mp (by rw [← norm_pow, hv, hu])
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [hvnorm]; norm_num)
  let G : ℂ[X] := C u⁻¹ * ((F - C w).comp (C v * X))
  have hdeg : G.natDegree = n := by
    simp [G, natDegree_C_mul (inv_ne_zero hu0), natDegree_comp,
      natDegree_C_mul_X v hv0, natDegree_sub_C, hd]
  have hmon : G.Monic := by
    have hl : (F - C w).leadingCoeff = F.leadingCoeff :=
      leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (hd ▸ hn0)))
    apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [leadingCoeff_comp (by rw [natDegree_C_mul_X v hv0]; decide),
      hl, hF.leadingCoeff, leadingCoeff_C_mul_X, natDegree_sub_C, hd, one_mul, hv, inv_mul_cancel₀ hu0]
  have hcent : G.coeff (n - 1) = 0 := by
    have h1 : n - 1 ≠ 0 := by omega
    simp only [G, coeff_C_mul, comp_C_mul_X_coeff, coeff_sub, coeff_C, if_neg h1, sub_zero, hc,
      zero_mul, mul_zero]
  have hGeval (z : ℂ) : G.eval z = u⁻¹ * (F.eval (v * z) - w) := by
    simp [G, eval_comp]
  have hiso_v : Isometry (fun z : ℂ => v * z) := by
    apply isometry_iff_dist_eq.mpr
    intro a b
    simp only [dist_eq_norm, ← mul_sub, norm_mul, hvnorm, one_mul]
  have hsurj_v : Function.Surjective (fun z : ℂ => v * z) := mul_left_surjective₀ hv0
  have hlen (R : ℝ) :
      μH[1] (G.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ n)) (R ^ n))) =
        μH[1] (F.eval ⁻¹' ((fun t : ℝ => w + u * (t : ℂ)) '' Set.Icc (-(R ^ n)) (R ^ n))) := by
    have hpre : G.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ n)) (R ^ n)) =
        (fun z : ℂ => v * z) ⁻¹'
          (F.eval ⁻¹' ((fun t : ℝ => w + u * (t : ℂ)) '' Set.Icc (-(R ^ n)) (R ^ n))) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_image, hGeval]
      constructor
      · rintro ⟨t, ht, he⟩
        refine ⟨t, ht, ?_⟩
        rw [he, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
        ring
      · rintro ⟨t, ht, he⟩
        refine ⟨t, ht, ?_⟩
        rw [← he]
        simp [hu0]
    rw [hpre, hiso_v.hausdorffMeasure_preimage (Or.inr hsurj_v)]
    simp [hsurj_v.range_eq]
  refine ⟨G, hmon, hdeg, hcent, ?_, ?_⟩
  · intro j hj
    simp [G, coeff_C_mul, comp_C_mul_X_coeff, coeff_C, hj.ne', norm_inv, norm_pow, hu, hvnorm]
  · simp only [hlen]


def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
    ∀ N : ℕ, 0 < N → ∀ H : ℕ → ℝ, (∀ i < N, 0 ≤ H i) →
    (∀ i < N, 0 < H i → ∀ θ ∈ Set.Icc ((i:ℝ)*(Real.pi/N)) ((i+1:ℕ)*(Real.pi/N)),
      ∀ h : ℝ, |h| ≤ H i →
        let P := F.comp (C (Complex.exp ((θ:ℂ)*Complex.I)) * X +
          C (Complex.exp ((θ:ℂ)*Complex.I) * (h:ℂ) * Complex.I))
        let S : ℝ[X] := Polynomial.ofFinsupp ⟨P.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
        ¬ (C (n:ℝ)⁻¹ * S.derivative).Splits) →
    (2*(Real.pi/N)) * ∑ i ∈ Finset.range N, H i ≤ limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R - (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R^n)) (R^n)))).toReal)

def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 9 → ∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
    (let caps : Array ℕ := if n = 8 then #[0,0,189772,67368,321133,507656,778323,0,1000000]
      else #[0,0,118500,19200,83400,325800,607000,819600,0,1000000]
    ∀ j, 2 ≤ j → j ≤ n → ‖F.coeff j‖ ≤ (caps[j]?.getD 0 : ℝ) / 1000000) → (if n = 8 then (271/500:ℝ) else 4/13) ≤ ‖F.coeff 1‖ →
    ∃ N : ℕ, 0 < N ∧ ∃ H : ℕ → ℝ, (∀ i < N, 0 ≤ H i) ∧
    (∀ i < N, 0 < H i → ∀ θ ∈ Set.Icc ((i:ℝ)*(Real.pi/N)) ((i+1:ℕ)*(Real.pi/N)),
      ∀ h : ℝ, |h| ≤ H i →
        let P := F.comp (C (Complex.exp ((θ:ℂ)*Complex.I)) * X +
          C (Complex.exp ((θ:ℂ)*Complex.I) * (h:ℂ) * Complex.I))
        let S : ℝ[X] := Polynomial.ofFinsupp ⟨P.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
        ¬ (C (n:ℝ)⁻¹ * S.derivative).Splits) ∧ (if n = 8 then (77/100:ℝ) else 41/50) < (2*(Real.pi/N))*∑ i ∈ Finset.range N, H i

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro harea hgrid n hn hh F hF hd hc w u hu hcaps hlinear
  obtain ⟨G,hG,hdG,hcG,hnorm,hdef⟩ := normalizeUnitTarget n (by omega) F hF hd hc w u hu
  have hcapsG : let caps : Array ℕ := if n = 8 then #[0,0,189772,67368,321133,507656,778323,0,1000000]
      else #[0,0,118500,19200,83400,325800,607000,819600,0,1000000]
    ∀ j, 2 ≤ j → j ≤ n → ‖G.coeff j‖ ≤ (caps[j]?.getD 0 : ℝ) / 1000000 := by
    dsimp only
    intro j hj hjn
    rw [hnorm j (by omega)]
    exact hcaps j hj hjn
  have hlinearG : (if n = 8 then (271/500:ℝ) else 4/13) ≤ ‖G.coeff 1‖ := by
    rw [hnorm 1 (by decide)]
    exact hlinear
  obtain ⟨N,hN,H,hH,hbad,hgap⟩ := hgrid n hn hh G hG hdG hcG hcapsG hlinearG
  rw [← hdef]
  exact hgap.trans_le (harea n (by omega) G hG hdG hcG N hN H hH hbad)
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
