import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1
import Mathlib

/-!
Reduction of `OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1.H4`:
Normalized collinear line deficit for degrees 16-27.

After rotating and translating `(F, w, u)` to a centered monic polynomial `G`
with real target line `ℝ`, the proof splits into four independent components:
- `H1`: Crofton deficit inequality for centered monic polynomials on `ℝ`.
- `H2`: Sampled derivative root-energy bound from the real-axis slice deficit.
- `H3`: Planar root-energy inequalities (pair mass, central absolute moment,
  and ordered radial excess).
- `H4`: Peeled-root and derivative descent combined with terminal collinear
  critical-value moment exclusion for degrees 16-27.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H4_R1

open Polynomial MeasureTheory Filter Finset
open scoped ENNReal Topology

private theorem affine_line_normalize (n : ℕ) (hn : 2 ≤ n) (F : ℂ[X])
    (hF : F.Monic) (hd : F.natDegree = n) (hc : F.coeff (n - 1) = 0)
    (hdiam : Metric.diam (F.eval '' {z : ℂ | F.derivative.IsRoot z}) = 2)
    (w u : ℂ) (hu : ‖u‖ = 1)
    (hcol : F.eval '' {z : ℂ | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w + u * (t : ℂ))) :
    ∃ G : ℂ[X], G.Monic ∧ G.natDegree = n ∧ G.coeff (n - 1) = 0 ∧
      Metric.diam (G.eval '' {z : ℂ | G.derivative.IsRoot z}) = 2 ∧
      G.eval '' {z : ℂ | G.derivative.IsRoot z} ⊆ Set.range Complex.ofReal ∧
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
  have hGderiv : G.derivative = C (u⁻¹ * v) * (F.derivative.comp (C v * X)) := by
    have h1 : (F - C w).derivative = F.derivative := by simp
    have h2 : (C v * X : ℂ[X]).derivative = C v := by simp
    simp only [G, derivative_C_mul, derivative_comp, h1, h2, map_mul]
    ring
  have hcrit : G.eval '' {z : ℂ | G.derivative.IsRoot z} =
      (fun y : ℂ => u⁻¹ * (y - w)) '' (F.eval '' {z : ℂ | F.derivative.IsRoot z}) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have huv : u⁻¹ * v ≠ 0 := mul_ne_zero (inv_ne_zero hu0) hv0
      have hz' : F.derivative.IsRoot (v * z) := by
        have h0 : G.derivative.eval z = 0 := hz
        rw [hGderiv, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X] at h0
        exact (mul_eq_zero.mp h0).resolve_left huv
      exact ⟨F.eval (v * z), ⟨v * z, hz', rfl⟩, (hGeval z).symm⟩
    · rintro ⟨y₀, ⟨z₀, hz₀, rfl⟩, rfl⟩
      refine ⟨v⁻¹ * z₀, ?_, ?_⟩
      · show G.derivative.eval (v⁻¹ * z₀) = 0
        rw [hGderiv, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X,
          ← mul_assoc, mul_inv_cancel₀ hv0, one_mul, hz₀.eq_zero, mul_zero]
      · dsimp only; rw [hGeval, ← mul_assoc, mul_inv_cancel₀ hv0, one_mul]
  have hiso_aff : Isometry (fun y : ℂ => u⁻¹ * (y - w)) := by
    apply isometry_iff_dist_eq.mpr
    intro a b
    simp only [dist_eq_norm, ← mul_sub, sub_sub_sub_cancel_right, norm_mul, norm_inv, hu, inv_one, one_mul]
  have hdiamG : Metric.diam (G.eval '' {z : ℂ | G.derivative.IsRoot z}) = 2 := by
    rw [hcrit, hiso_aff.diam_image, hdiam]
  have hcolG : G.eval '' {z : ℂ | G.derivative.IsRoot z} ⊆ Set.range Complex.ofReal := by
    rw [hcrit]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨t, rfl⟩ := hcol hy
    refine ⟨t, ?_⟩
    simp [hu0]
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
  refine ⟨G, hmon, hdeg, hcent, hdiamG, hcolG, ?_⟩
  simp only [hlen]

/-- Crofton deficit inequality for centered monic polynomials on the real axis. -/
def H1 : Prop :=
  ∀ n : ℕ, 16 ≤ n → n ≤ 27 →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ENNReal.ofReal (1 / 2) * ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        ENNReal.ofReal ((n : ℝ) -
          (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) ≤
      ENNReal.ofReal (limUnder atTop (fun R : ℝ => 2 * (n : ℝ) * R -
        (μH[1] (G.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ n)) (R ^ n)))).toReal))

/-- Sampled derivative root-energy bound from the real-axis slice deficit. -/
def H2 : Prop :=
  ∀ n k : ℕ, 16 ≤ n → n ≤ 27 → 2 ≤ k → k + 5 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ c : ℝ, 0 ≤ c →
        ENNReal.ofReal (1 / 2) * ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
          ENNReal.ofReal ((n : ℝ) -
            (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
              ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) ≤ ENNReal.ofReal c →
      ∀ ξ : Fin (n - k) → ℂ,
        (List.ofFn ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
      ∀ R : ℝ, (∀ i, ‖ξ i‖ ≤ R) →
        ENNReal.ofReal (1 / Real.pi) *
          ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖) ≤
        ENNReal.ofReal (c + R * (2 * Real.pi * ((n - k : ℕ) : ℝ) *
          (1 / ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ)))) - 2 / Real.pi +
            4 * (2 / Real.pi - 1 / ((k : ℝ) * Real.tan (Real.pi / (2 * (k : ℝ))))) /
              (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)))

/-- Planar root-energy inequalities: pair mass, central absolute moment, and ordered excess. -/
def H3 : Prop :=
  (∀ (α β : ℝ), 0 ≤ α → 0 ≤ β → ∀ p q : ℂ,
    ENNReal.ofReal (Real.pi * (913 / 500) * (α * β / (α + β)) * ‖p - q‖) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (α * ‖(z - p)⁻¹‖ + β * ‖(z - q)⁻¹‖ -
        ‖(α : ℂ) * (z - p)⁻¹ + (β : ℂ) * (z - q)⁻¹‖)) ∧
  (∀ (m : ℕ) (ξ : Fin m → ℂ), ∑ i, ξ i = 0 →
    ENNReal.ofReal (Real.pi * (913 / 1000) * (433 / 500) * ∑ i, ‖ξ i‖) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖)) ∧
  (∀ m : ℕ, 5 ≤ m → ∀ ξ : Fin m → ℂ, ∑ i, ξ i = 0 →
    ∀ A : ℝ, 0 < A →
      ENNReal.ofReal (1 / Real.pi) *
        ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖) ≤
        ENNReal.ofReal (913 / 500 * A) →
      (∑ i, max (‖ξ i‖ - (1000 / 433 * A + A) / ((m : ℝ) - 1)) 0) ≤
        A - (1000 / 433 * A + A) / ((m : ℝ) - 1))

/-- Peeled and derivative descent with terminal collinear critical-value moment exclusion. -/
def H4 : Prop :=
  ∀ n : ℕ, 16 ≤ n → n ≤ 27 →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      Metric.diam (G.eval '' {z : ℂ | G.derivative.IsRoot z}) = 2 →
      G.eval '' {z : ℂ | G.derivative.IsRoot z} ⊆ Set.range Complex.ofReal →
      (∀ k : ℕ, 2 ≤ k → k + 5 ≤ n →
        ∀ ξ : Fin (n - k) → ℂ,
          (List.ofFn ξ : Multiset ℂ) =
            (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
        ∀ R : ℝ, (∀ i, ‖ξ i‖ ≤ R) →
          ENNReal.ofReal (1 / Real.pi) *
            ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖) ≤
          ENNReal.ofReal ((if n = 16 then (21 / 25 : ℝ) else 49 / 60) +
            R * (2 * Real.pi * ((n - k : ℕ) : ℝ) *
              (1 / ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ)))) - 2 / Real.pi +
                4 * (2 / Real.pi - 1 / ((k : ℝ) * Real.tan (Real.pi / (2 * (k : ℝ))))) /
                  (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)))) →
      (∀ (α β : ℝ), 0 ≤ α → 0 ≤ β → ∀ p q : ℂ,
        ENNReal.ofReal (Real.pi * (913 / 500) * (α * β / (α + β)) * ‖p - q‖) ≤
          ∫⁻ z : ℂ, ENNReal.ofReal (α * ‖(z - p)⁻¹‖ + β * ‖(z - q)⁻¹‖ -
            ‖(α : ℂ) * (z - p)⁻¹ + (β : ℂ) * (z - q)⁻¹‖)) →
      (∀ (m : ℕ) (ξ : Fin m → ℂ), ∑ i, ξ i = 0 →
        ENNReal.ofReal (Real.pi * (913 / 1000) * (433 / 500) * ∑ i, ‖ξ i‖) ≤
          ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖)) →
      (∀ m : ℕ, 5 ≤ m → ∀ ξ : Fin m → ℂ, ∑ i, ξ i = 0 →
        ∀ A : ℝ, 0 < A →
          ENNReal.ofReal (1 / Real.pi) *
            ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖) ≤
            ENNReal.ofReal (913 / 500 * A) →
          (∑ i, max (‖ξ i‖ - (1000 / 433 * A + A) / ((m : ℝ) - 1)) 0) ≤
            A - (1000 / 433 * A + A) / ((m : ℝ) - 1)) →
      False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1.H4 := by
  intro h1 h2 h3 h4 n hn hh F hF hd hc hdiam w u hu hcol
  obtain ⟨G, hG, hdG, hcG, hdiamG, hcolG, hdefG⟩ :=
    affine_line_normalize n (by omega) F hF hd hc hdiam w u hu hcol
  rw [← hdefG]
  by_contra! hline
  have hlc_nn : (0 : ℝ) ≤ (if n = 16 then (21 / 25 : ℝ) else 49 / 60) := by
    split_ifs <;> norm_num
  have hslice := (h1 n hn hh G hG hdG hcG).trans (ENNReal.ofReal_le_ofReal hline)
  exact h4 n hn hh G hG hdG hcG hdiamG hcolG
    (fun k hk2 hkn => h2 n k hn hh hk2 hkn G hG hdG hcG _ hlc_nn hslice)
    h3.1 h3.2.1 h3.2.2

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H4_R1
