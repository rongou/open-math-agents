import OMAReductions.R_arxiv_2504_17184_R2
import Mathlib

/-!
# Proof of H1 for arXiv:2504.17184.R2 (non-existence of m-stiff configurations on S^3 for m ≥ 6)

Source: https://arxiv.org/abs/2504.17184
Credit: @bigdegenenergy

We prove `OMA.R_arxiv_2504_17184_R2.H1`: for every `m ≥ 6`, there is no `m`-stiff configuration
in `S^3 ⊂ ℝ^4`.

Proof outline:
1. Using polar coordinates (`Measure.measurePreserving_homeomorphUnitSphereProd`) and orthogonal
   invariance of the 4-dimensional Gaussian integral, we compute the spherical moments of
   `y ↦ ⟨v, y⟩` on `S^3`: odd moments vanish and even moments equal `C(2j, j) / (4^j (j + 1))`.
2. Via finite geometric sums of `(2m + 2)`-th roots of unity, we show that the `m`-node
   Chebyshev-II quadrature rule with nodes `cos(rπ / (m + 1))` and weights
   `(2 / (m + 1)) sin²(rπ / (m + 1))` for `1 ≤ r ≤ m` has the exact same moments up to degree
   `2m - 1`.
3. By polynomial interpolation (`P_S · L_{r₀}` and `L_{r₀}` of degrees `≤ 2m - 1`), any
   `m`-stiff configuration on `S^3` must have hyperplane projections equal to the Chebyshev-II
   nodes and hyperplane weights `|X_r| / |X|` equal to the Chebyshev-II weights.
4. For `r = 1`, rationality of `|X_1| / |X|` implies rationality of `cos(2π / (m + 1))`. By
   Niven's theorem (`niven`), `cos(2π / (m + 1)) ∈ {-1, -1/2, 0, 1/2, 1}`, contradicting
   `1/2 < cos(2π / (m + 1)) < 1` for `m ≥ 6`.
-/

namespace OMA.P_arxiv_2504_17184_R2_H1

open MeasureTheory Set Finset
open scoped Real

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-! ### Part 1: Moments of `y ↦ ⟨v, y⟩` on `S^3 ⊂ ℝ^4` -/

private lemma integral_pow_mul_exp_neg_sq_odd (j : ℕ) :
    ∫ t : ℝ, t ^ (2 * j + 1) * Real.exp (-t ^ 2) = 0 := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp'
    (f := (Homeomorph.neg ℝ).toMeasurableEquiv)
    (fun t : ℝ => t ^ (2 * j + 1) * Real.exp (-t ^ 2))
  change ∫ t : ℝ, (-t) ^ (2 * j + 1) * Real.exp (-(-t) ^ 2) =
    ∫ t : ℝ, t ^ (2 * j + 1) * Real.exp (-t ^ 2) at h
  have heq : (fun t : ℝ => (-t) ^ (2 * j + 1) * Real.exp (-(-t) ^ 2)) =
      fun t : ℝ => -(t ^ (2 * j + 1) * Real.exp (-t ^ 2)) := by
    ext t
    rw [Odd.neg_pow ⟨j, rfl⟩, neg_sq, neg_mul]
  rw [heq, integral_neg] at h
  linarith

private lemma integral_pow_mul_exp_neg_sq_even (j : ℕ) :
    ∫ t : ℝ, t ^ (2 * j) * Real.exp (-t ^ 2) = Real.Gamma ((j : ℝ) + 1 / 2) := by
  have h2j_gt : (-1 : ℝ) < ((2 * j : ℕ) : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (2 * j)]
  have hint_pos : IntegrableOn (fun t : ℝ => t ^ (2 * j) * Real.exp (-t ^ 2)) (Ioi 0) := by
    have h0 := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) zero_lt_one
      (s := ((2 * j : ℕ) : ℝ)) h2j_gt
    refine h0.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_natCast, neg_mul, one_mul]
  have hint_neg : IntegrableOn (fun t : ℝ => t ^ (2 * j) * Real.exp (-t ^ 2)) (Iic 0) := by
    have hpre : (fun t : ℝ => -t) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext t; simp
    have hcomp : IntegrableOn (fun t : ℝ => (-t) ^ (2 * j) * Real.exp (-(-t) ^ 2)) (Iio 0) := by
      rw [← hpre]
      exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding).mpr hint_pos
    have hcomp' : IntegrableOn (fun t : ℝ => (-t) ^ (2 * j) * Real.exp (-(-t) ^ 2)) (Iic 0) :=
      hcomp.congr_set_ae Iio_ae_eq_Iic.symm
    refine hcomp'.congr_fun (fun t _ => ?_) measurableSet_Iic
    dsimp only
    rw [Even.neg_pow ⟨j, by ring⟩, neg_sq]
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hint_neg hint_pos
  have hsym : ∫ t in Iic (0 : ℝ), t ^ (2 * j) * Real.exp (-t ^ 2) =
      ∫ t in Ioi (0 : ℝ), t ^ (2 * j) * Real.exp (-t ^ 2) := by
    have hneg := integral_comp_neg_Ioi (c := (0 : ℝ))
      (fun t : ℝ => t ^ (2 * j) * Real.exp (-t ^ 2))
    rw [neg_zero] at hneg
    rw [← hneg]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    rw [Even.neg_pow ⟨j, by ring⟩, neg_sq]
  have hpos : ∫ t in Ioi (0 : ℝ), t ^ (2 * j) * Real.exp (-t ^ 2) =
      (1 / 2) * Real.Gamma ((j : ℝ) + 1 / 2) := by
    have hgam := integral_rpow_mul_exp_neg_rpow (p := (2 : ℝ)) (q := ((2 * j : ℕ) : ℝ))
      (by positivity) h2j_gt
    have hcongr : ∫ t in Ioi (0 : ℝ), t ^ (2 * j) * Real.exp (-t ^ 2) =
        ∫ t in Ioi (0 : ℝ), t ^ ((2 * j : ℕ) : ℝ) * Real.exp (-t ^ (2 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
      rw [Real.rpow_natCast, Real.rpow_two]
    rw [hcongr, hgam]
    congr 2
    push_cast
    ring
  linarith

private lemma integral_volumeIoiPow_three (k : ℕ) :
    ∫ r : Ioi (0 : ℝ), (r : ℝ) ^ k * Real.exp (-(r : ℝ) ^ 2) ∂(Measure.volumeIoiPow 3) =
      (1 / 2) * Real.Gamma (((k : ℝ) + 4) / 2) := by
  have hd : Measure.volumeIoiPow 3 =
      (Measure.comap Subtype.val volume).withDensity
        (fun r : Ioi (0 : ℝ) => (Real.toNNReal ((r : ℝ) ^ 3) : ENNReal)) := rfl
  rw [hd, integral_withDensity_eq_integral_smul]
  · simp only [NNReal.smul_def, smul_eq_mul]
    have hcoe : (fun r : Ioi (0 : ℝ) =>
        (Real.toNNReal ((r : ℝ) ^ 3) : ℝ) * ((r : ℝ) ^ k * Real.exp (-(r : ℝ) ^ 2))) =
        fun r : Ioi (0 : ℝ) => (r : ℝ) ^ 3 * ((r : ℝ) ^ k * Real.exp (-(r : ℝ) ^ 2)) := by
      ext r
      rw [Real.coe_toNNReal _ (pow_nonneg (le_of_lt r.2) 3)]
    rw [hcoe]
    have hsub :
        ∫ r : Ioi (0 : ℝ), (r : ℝ) ^ 3 * ((r : ℝ) ^ k * Real.exp (-(r : ℝ) ^ 2))
          ∂(Measure.comap Subtype.val volume) =
        ∫ r in Ioi (0 : ℝ), r ^ 3 * (r ^ k * Real.exp (-r ^ 2)) :=
      integral_subtype_comap measurableSet_Ioi
        (fun r : ℝ => r ^ 3 * (r ^ k * Real.exp (-r ^ 2)))
    rw [hsub]
    have hgam := integral_rpow_mul_exp_neg_rpow (p := (2 : ℝ)) (q := (k : ℝ) + 3)
      (by positivity) (by linarith)
    have hcongr : ∫ r in Ioi (0 : ℝ), r ^ 3 * (r ^ k * Real.exp (-r ^ 2)) =
        ∫ r in Ioi (0 : ℝ), r ^ ((k : ℝ) + 3) * Real.exp (-r ^ (2 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
      have hpow : r ^ ((k : ℝ) + 3) = r ^ k * r ^ 3 := by
        rw [Real.rpow_add hr, Real.rpow_natCast, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      rw [hpow, Real.rpow_two]
      ring
    rw [hcongr, hgam]
    congr 2
    ring
  · exact (measurable_subtype_coe.pow_const 3).real_toNNReal

private lemma gaussian_inner_moment_polar (v : E4) (k : ℕ) :
    ∫ x : E4, (@inner ℝ _ _ v x) ^ k * Real.exp (-‖x‖ ^ 2) =
      (∫ y : Metric.sphere (0 : E4) 1,
          (@inner ℝ _ _ v (y : E4)) ^ k ∂(volume : Measure E4).toSphere) *
        ((1 / 2) * Real.Gamma (((k : ℝ) + 4) / 2)) := by
  have hcompl : ∫ x : E4, (@inner ℝ _ _ v x) ^ k * Real.exp (-‖x‖ ^ 2) =
      ∫ x in ({0}ᶜ : Set E4), (@inner ℝ _ _ v x) ^ k * Real.exp (-‖x‖ ^ 2) := by
    rw [MeasureTheory.restrict_compl_singleton]
  rw [hcompl, ← integral_subtype_comap (measurableSet_singleton 0).compl
    (fun x : E4 => (@inner ℝ _ _ v x) ^ k * Real.exp (-‖x‖ ^ 2))]
  have hmp : MeasurePreserving (homeomorphUnitSphereProd E4).toMeasurableEquiv
      ((volume : Measure E4).comap Subtype.val)
      ((volume : Measure E4).toSphere.prod (Measure.volumeIoiPow 3)) := by
    have h := Measure.measurePreserving_homeomorphUnitSphereProd (μ := (volume : Measure E4))
    have hdim : Module.finrank ℝ E4 - 1 = 3 := by
      simp [E4]
    rwa [hdim] at h
  have hcomp := hmp.integral_comp'
    (fun z : Metric.sphere (0 : E4) 1 × Ioi (0 : ℝ) =>
      (@inner ℝ _ _ v (z.1 : E4)) ^ k * ((z.2 : ℝ) ^ k * Real.exp (-(z.2 : ℝ) ^ 2)))
  have heq : (fun x : ({0}ᶜ : Set E4) =>
      (@inner ℝ _ _ v (x : E4)) ^ k * Real.exp (-‖(x : E4)‖ ^ 2)) =
      fun x : ({0}ᶜ : Set E4) =>
        (@inner ℝ _ _ v (((homeomorphUnitSphereProd E4).toMeasurableEquiv x).1 : E4)) ^ k *
          ((((homeomorphUnitSphereProd E4).toMeasurableEquiv x).2 : ℝ) ^ k *
            Real.exp (-(((homeomorphUnitSphereProd E4).toMeasurableEquiv x).2 : ℝ) ^ 2)) := by
    ext x
    simp only [Homeomorph.toMeasurableEquiv_coe, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe, inner_smul_right, mul_pow]
    have hne : ‖(x : E4)‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
    rw [inv_pow]
    field_simp [hne]
  rw [heq, hcomp,
    integral_prod_mul (fun y : Metric.sphere (0 : E4) 1 => (@inner ℝ _ _ v (y : E4)) ^ k)
      (fun r : Ioi (0 : ℝ) => (r : ℝ) ^ k * Real.exp (-(r : ℝ) ^ 2)),
    integral_volumeIoiPow_three]

private lemma gaussian_inner_moment_orthog (v : E4) (hv : ‖v‖ = 1) (k : ℕ) :
    ∫ x : E4, (@inner ℝ _ _ v x) ^ k * Real.exp (-‖x‖ ^ 2) =
      (∫ t : ℝ, t ^ k * Real.exp (-t ^ 2)) * (∫ t : ℝ, Real.exp (-t ^ 2)) ^ 3 := by
  have horth : Orthonormal ℝ (({(0 : Fin 4)} : Set (Fin 4)).domRestrict (fun _ : Fin 4 => v)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : (i : Fin 4) = 0 := i.2
    have hj : (j : Fin 4) = 0 := j.2
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    subst hij
    simp [Set.domRestrict_apply, hv]
  have hcard : Module.finrank ℝ E4 = Fintype.card (Fin 4) := by
    simp [E4]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : b 0 = v := hb 0 (Set.mem_singleton 0)
  have hmp1 : MeasurePreserving b.repr.toHomeomorph.toMeasurableEquiv
      (volume : Measure E4) (volume : Measure E4) :=
    b.repr.measurePreserving
  have h1 : ∫ x : E4, (@inner ℝ _ _ v x) ^ k * Real.exp (-‖x‖ ^ 2) =
      ∫ y : E4, (y 0) ^ k * Real.exp (-‖y‖ ^ 2) := by
    rw [← hmp1.integral_comp' (fun y : E4 => (y 0) ^ k * Real.exp (-‖y‖ ^ 2))]
    congr 1
    ext x
    simp only [Homeomorph.toMeasurableEquiv_coe, LinearIsometryEquiv.coe_toHomeomorph,
      OrthonormalBasis.repr_apply_apply, hb0, LinearIsometryEquiv.norm_map]
  rw [h1]
  have hmp2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm
      (volume : Measure E4) (volume : Measure (Fin 4 → ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)
  have h2 : ∫ y : E4, (y 0) ^ k * Real.exp (-‖y‖ ^ 2) =
      ∫ z : Fin 4 → ℝ, (z 0) ^ k * Real.exp (-∑ i : Fin 4, (z i) ^ 2) := by
    rw [← hmp2.integral_comp' (fun z : Fin 4 → ℝ => (z 0) ^ k * Real.exp (-∑ i : Fin 4, (z i) ^ 2))]
    congr 1
    ext y
    congr 2
    rw [EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Real.norm_eq_abs, sq_abs]
  rw [h2]
  let g : Fin 4 → ℝ → ℝ := fun i t => if i = 0 then t ^ k * Real.exp (-t ^ 2) else Real.exp (-t ^ 2)
  have hprod : (fun z : Fin 4 → ℝ => (z 0) ^ k * Real.exp (-∑ i : Fin 4, (z i) ^ 2)) =
      fun z : Fin 4 → ℝ => ∏ i : Fin 4, g i (z i) := by
    ext z
    simp only [g, Fin.prod_univ_four, Fin.sum_univ_four]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, Real.exp_add, neg_add_rev]
    ring
  rw [hprod, integral_fintype_prod_volume_eq_prod]
  simp only [g, Fin.prod_univ_four, ↓reduceIte, Fin.isValue, Fin.reduceEq]
  ring

private lemma sphere3_measure_pos :
    0 < ((volume : Measure E4).toSphere Set.univ).toReal := by
  have hne : (volume : Measure E4).toSphere ≠ 0 := Measure.toSphere_ne_zero (volume : Measure E4)
  have hpos : 0 < (volume : Measure E4).toSphere Set.univ :=
    pos_iff_ne_zero.mpr (mt Measure.measure_univ_eq_zero.mp hne)
  have hfin : (volume : Measure E4).toSphere Set.univ ≠ ⊤ := measure_ne_top _ _
  exact ENNReal.toReal_pos (ne_of_gt hpos) hfin

private lemma sphere3_moment_odd (v : E4) (hv : ‖v‖ = 1) (j : ℕ) :
    (∫ y : Metric.sphere (0 : E4) 1,
        (@inner ℝ _ _ v (y : E4)) ^ (2 * j + 1) ∂(volume : Measure E4).toSphere) /
      (((volume : Measure E4).toSphere Set.univ).toReal) = 0 := by
  have hp := gaussian_inner_moment_polar v (2 * j + 1)
  have ho := gaussian_inner_moment_orthog v hv (2 * j + 1)
  rw [integral_pow_mul_exp_neg_sq_odd, zero_mul] at ho
  have hgam_pos : 0 < (1 / 2 : ℝ) * Real.Gamma ((((2 * j + 1 : ℕ) : ℝ) + 4) / 2) := by
    have : 0 < Real.Gamma ((((2 * j + 1 : ℕ) : ℝ) + 4) / 2) :=
      Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hint0 : ∫ y : Metric.sphere (0 : E4) 1,
      (@inner ℝ _ _ v (y : E4)) ^ (2 * j + 1) ∂(volume : Measure E4).toSphere = 0 := by
    have hmul : (∫ y : Metric.sphere (0 : E4) 1,
        (@inner ℝ _ _ v (y : E4)) ^ (2 * j + 1) ∂(volume : Measure E4).toSphere) *
        ((1 / 2) * Real.Gamma ((((2 * j + 1 : ℕ) : ℝ) + 4) / 2)) = 0 := hp.symm.trans ho
    exact (mul_eq_zero.mp hmul).resolve_right (ne_of_gt hgam_pos)
  rw [hint0, zero_div]

private lemma gamma_half_ratio (j : ℕ) :
    Real.Gamma ((j : ℝ) + 1 / 2) / (Real.Gamma (1 / 2) * Real.Gamma ((j : ℝ) + 2)) =
      (Nat.choose (2 * j) j : ℝ) / ((4 : ℝ) ^ j * ((j : ℝ) + 1)) := by
  induction j with
  | zero =>
    have h12 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
    have h2 : Real.Gamma (2 : ℝ) = 1 := by
      rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    simp only [Nat.cast_zero, zero_add, mul_zero, Nat.choose_self, Nat.cast_one, pow_zero, mul_one]
    rw [h2, mul_one, div_self h12, div_one]
  | succ j ih =>
    have h12 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
    have hgj2 : Real.Gamma ((j : ℝ) + 2) ≠ 0 :=
      ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
    have hstep1 : Real.Gamma (((j + 1 : ℕ) : ℝ) + 1 / 2) =
        ((j : ℝ) + 1 / 2) * Real.Gamma ((j : ℝ) + 1 / 2) := by
      rw [show (((j + 1 : ℕ) : ℝ) + 1 / 2) = ((j : ℝ) + 1 / 2) + 1 by push_cast; ring]
      exact Real.Gamma_add_one (by positivity)
    have hstep2 : Real.Gamma (((j + 1 : ℕ) : ℝ) + 2) =
        ((j : ℝ) + 2) * Real.Gamma ((j : ℝ) + 2) := by
      rw [show (((j + 1 : ℕ) : ℝ) + 2) = ((j : ℝ) + 2) + 1 by push_cast; ring]
      exact Real.Gamma_add_one (by positivity)
    have hchoose : ((j + 1 : ℕ) : ℝ) * (Nat.choose (2 * (j + 1)) (j + 1) : ℝ) =
        2 * (2 * (j : ℝ) + 1) * (Nat.choose (2 * j) j : ℝ) := by
      have hnat : (j + 1) * Nat.choose (2 * (j + 1)) (j + 1) =
          2 * (2 * j + 1) * Nat.choose (2 * j) j := by
        have hsym : Nat.choose (2 * j + 1) (j + 1) = Nat.choose (2 * j + 1) j :=
          Nat.choose_symm_of_eq_add (by omega : 2 * j + 1 = (j + 1) + j)
        have hpascal1 : Nat.choose (2 * j + 2) (j + 1) = 2 * Nat.choose (2 * j + 1) (j + 1) := by
          have hp := Nat.choose_succ_succ (2 * j + 1) j
          rw [show (2 * j + 1).succ = 2 * j + 2 by omega, Nat.succ_eq_add_one, ← hsym] at hp
          omega
        have hpascal2 : Nat.choose (2 * j + 1) (j + 1) =
            Nat.choose (2 * j) j + Nat.choose (2 * j) (j + 1) :=
          Nat.choose_succ_succ (2 * j) j
        have hstep : Nat.choose (2 * j) (j + 1) * (j + 1) = Nat.choose (2 * j) j * j := by
          have h := Nat.choose_succ_right_eq (2 * j) j
          have hsub : 2 * j - j = j := by omega
          rw [hsub] at h
          exact h
        have h1 : (j + 1) * Nat.choose (2 * j + 1) (j + 1) =
            (2 * j + 1) * Nat.choose (2 * j) j := by
          calc (j + 1) * Nat.choose (2 * j + 1) (j + 1)
              = (j + 1) * Nat.choose (2 * j) j + Nat.choose (2 * j) (j + 1) * (j + 1) := by
                rw [hpascal2]; ring
            _ = (j + 1) * Nat.choose (2 * j) j + Nat.choose (2 * j) j * j := by rw [hstep]
            _ = (2 * j + 1) * Nat.choose (2 * j) j := by ring
        have h2 : (j + 1) * Nat.choose (2 * j + 2) (j + 1) =
            2 * (2 * j + 1) * Nat.choose (2 * j) j := by
          calc (j + 1) * Nat.choose (2 * j + 2) (j + 1)
              = 2 * ((j + 1) * Nat.choose (2 * j + 1) (j + 1)) := by rw [hpascal1]; ring
            _ = 2 * ((2 * j + 1) * Nat.choose (2 * j) j) := by rw [h1]
            _ = 2 * (2 * j + 1) * Nat.choose (2 * j) j := by ring
        simpa [Nat.mul_add] using h2
      exact_mod_cast hnat
    rw [hstep1, hstep2]
    have hdiv : (((j : ℝ) + 1 / 2) * Real.Gamma ((j : ℝ) + 1 / 2)) /
        (Real.Gamma (1 / 2) * (((j : ℝ) + 2) * Real.Gamma ((j : ℝ) + 2))) =
        ((j : ℝ) + 1 / 2) / ((j : ℝ) + 2) *
          (Real.Gamma ((j : ℝ) + 1 / 2) / (Real.Gamma (1 / 2) * Real.Gamma ((j : ℝ) + 2))) := by
      field_simp [h12, hgj2]
    rw [hdiv, ih]
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
    have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
    push_cast at hchoose ⊢
    rw [pow_succ]
    field_simp [hj1, hj2, h4]
    linear_combination -2 * ((j : ℝ) + 2) * hchoose

private lemma sphere3_moment_even (v : E4) (hv : ‖v‖ = 1) (j : ℕ) :
    (∫ y : Metric.sphere (0 : E4) 1,
        (@inner ℝ _ _ v (y : E4)) ^ (2 * j) ∂(volume : Measure E4).toSphere) /
      (((volume : Measure E4).toSphere Set.univ).toReal) =
      (Nat.choose (2 * j) j : ℝ) / ((4 : ℝ) ^ j * ((j : ℝ) + 1)) := by
  have hp := gaussian_inner_moment_polar v (2 * j)
  have ho := gaussian_inner_moment_orthog v hv (2 * j)
  have hp0 := gaussian_inner_moment_polar v 0
  have ho0 := gaussian_inner_moment_orthog v hv 0
  rw [integral_pow_mul_exp_neg_sq_even] at ho
  have hg0 : ∫ t : ℝ, Real.exp (-t ^ 2) = Real.Gamma (1 / 2) := by
    have h := integral_pow_mul_exp_neg_sq_even 0
    simpa using h
  rw [hg0] at ho
  have ho0' : ∫ x : E4, (@inner ℝ _ _ v x) ^ 0 * Real.exp (-‖x‖ ^ 2) =
      Real.Gamma (1 / 2) ^ 4 := by
    rw [ho0]
    simp only [pow_zero, one_mul, hg0]
    ring
  have hp0' : ∫ x : E4, (@inner ℝ _ _ v x) ^ 0 * Real.exp (-‖x‖ ^ 2) =
      (((volume : Measure E4).toSphere Set.univ).toReal) * (1 / 2) := by
    rw [hp0]
    have hgam2 : Real.Gamma ((((0 : ℕ) : ℝ) + 4) / 2) = 1 := by
      rw [show ((((0 : ℕ) : ℝ) + 4) / 2) = ((1 : ℕ) : ℝ) + 1 by norm_num,
        Real.Gamma_nat_eq_factorial]
      norm_num
    rw [hgam2, mul_one]
    simp only [pow_zero, integral_const, smul_eq_mul, mul_one, Measure.real]
  have hvol : (((volume : Measure E4).toSphere Set.univ).toReal) * (1 / 2) =
      Real.Gamma (1 / 2) ^ 4 := hp0'.symm.trans ho0'
  have hgam_eq : (((2 * j : ℕ) : ℝ) + 4) / 2 = (j : ℝ) + 2 := by
    push_cast
    ring
  rw [hgam_eq] at hp
  have heq : (∫ y : Metric.sphere (0 : E4) 1,
      (@inner ℝ _ _ v (y : E4)) ^ (2 * j) ∂(volume : Measure E4).toSphere) *
      ((1 / 2) * Real.Gamma ((j : ℝ) + 2)) =
      Real.Gamma ((j : ℝ) + 1 / 2) * Real.Gamma (1 / 2) ^ 3 := hp.symm.trans ho
  have hvol_pos : 0 < ((volume : Measure E4).toSphere Set.univ).toReal := sphere3_measure_pos
  have hgam_pos : 0 < Real.Gamma ((j : ℝ) + 2) := Real.Gamma_pos_of_pos (by positivity)
  have h12_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [← gamma_half_ratio j]
  have hvol_ne : ((volume : Measure E4).toSphere Set.univ).toReal ≠ 0 := ne_of_gt hvol_pos
  have hgam_ne : Real.Gamma ((j : ℝ) + 2) ≠ 0 := ne_of_gt hgam_pos
  have h12_ne : Real.Gamma (1 / 2) ≠ 0 := ne_of_gt h12_pos
  rw [div_eq_div_iff hvol_ne (mul_ne_zero h12_ne hgam_ne)]
  have h1 : (∫ y : Metric.sphere (0 : E4) 1,
      (@inner ℝ _ _ v (y : E4)) ^ (2 * j) ∂(volume : Measure E4).toSphere) *
      (Real.Gamma (1 / 2) * Real.Gamma ((j : ℝ) + 2)) * (1 / 2) =
      Real.Gamma ((j : ℝ) + 1 / 2) * (((volume : Measure E4).toSphere Set.univ).toReal) * (1 / 2) := by
    calc (∫ y : Metric.sphere (0 : E4) 1,
          (@inner ℝ _ _ v (y : E4)) ^ (2 * j) ∂(volume : Measure E4).toSphere) *
          (Real.Gamma (1 / 2) * Real.Gamma ((j : ℝ) + 2)) * (1 / 2)
        = ((∫ y : Metric.sphere (0 : E4) 1,
            (@inner ℝ _ _ v (y : E4)) ^ (2 * j) ∂(volume : Measure E4).toSphere) *
            ((1 / 2) * Real.Gamma ((j : ℝ) + 2))) * Real.Gamma (1 / 2) := by ring
      _ = (Real.Gamma ((j : ℝ) + 1 / 2) * Real.Gamma (1 / 2) ^ 3) * Real.Gamma (1 / 2) := by
          rw [heq]
      _ = Real.Gamma ((j : ℝ) + 1 / 2) * Real.Gamma (1 / 2) ^ 4 := by ring
      _ = Real.Gamma ((j : ℝ) + 1 / 2) *
            ((((volume : Measure E4).toSphere Set.univ).toReal) * (1 / 2)) := by rw [← hvol]
      _ = Real.Gamma ((j : ℝ) + 1 / 2) * (((volume : Measure E4).toSphere Set.univ).toReal) *
            (1 / 2) := by ring
  linarith

/-! ### Part 2: Chebyshev-II quadrature moments via roots of unity -/

private noncomputable def chebNode (m r : ℕ) : ℝ :=
  Real.cos ((r : ℝ) * Real.pi / ((m : ℝ) + 1))

private noncomputable def chebWeight (m r : ℕ) : ℝ :=
  (2 / ((m : ℝ) + 1)) * Real.sin ((r : ℝ) * Real.pi / ((m : ℝ) + 1)) ^ 2

private lemma root_of_unity_sum (N : ℕ) (hN : 0 < N) (d : ℤ) (hd : |d| < 2 * (N : ℤ)) :
    ∑ r ∈ Finset.range (2 * N),
        Complex.exp (Complex.I * Real.pi * (d : ℂ) * (r : ℂ) / (N : ℂ)) =
      if d = 0 then (2 * N : ℂ) else 0 := by
  by_cases h0 : d = 0
  · subst h0
    simp [Finset.sum_const]
  · simp only [h0, ↓reduceIte]
    set z : ℂ := Complex.exp (Complex.I * Real.pi * (d : ℂ) / (N : ℂ))
    have hterm : ∀ r : ℕ,
        Complex.exp (Complex.I * Real.pi * (d : ℂ) * (r : ℂ) / (N : ℂ)) = z ^ r := by
      intro r
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    simp_rw [hterm]
    have hz_ne : z ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
      have hdk : (d : ℂ) = 2 * (k : ℂ) * (N : ℂ) := by
        have hmul : Complex.I * Real.pi * (d : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) := by
          have := congrArg (· * (N : ℂ)) hk
          simpa [div_mul_cancel₀ _ hN_ne] using this
        have hfac : (Complex.I * Real.pi) * (d : ℂ) = (Complex.I * Real.pi) * (2 * (k : ℂ) * (N : ℂ)) := by
          linear_combination hmul
        exact mul_left_cancel₀ (mul_ne_zero hI_ne hpi_ne) hfac
      have hdk_int : d = 2 * k * (N : ℤ) := by
        exact_mod_cast hdk
      have hk0 : k ≠ 0 := by
        intro hk0
        rw [hk0] at hdk_int
        exact h0 (by simpa using hdk_int)
      have habs : 2 * (N : ℤ) ≤ |d| := by
        rw [hdk_int, abs_mul, abs_mul, abs_of_pos (by omega : (0 : ℤ) < 2),
          abs_of_pos (by omega : (0 : ℤ) < (N : ℤ))]
        have hk1 : 1 ≤ |k| := Int.one_le_abs hk0
        nlinarith
      omega
    have hz_pow : z ^ (2 * N) = 1 := by
      rw [← Complex.exp_nat_mul]
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
      have hexp : ((2 * N : ℕ) : ℂ) * (Complex.I * Real.pi * (d : ℂ) / (N : ℂ)) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hN_ne]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul z (2 * N)
    rw [hz_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne)

private lemma cheb2_sum_eq_full (m k : ℕ) :
    ∑ r ∈ Finset.Icc 1 m, chebWeight m r * chebNode m r ^ k =
      (1 / ((m : ℝ) + 1)) *
        ∑ r ∈ Finset.range (2 * (m + 1)),
          Real.sin ((r : ℝ) * Real.pi / ((m : ℝ) + 1)) ^ 2 *
            Real.cos ((r : ℝ) * Real.pi / ((m : ℝ) + 1)) ^ k := by
  set N := m + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let f : ℕ → ℝ := fun r =>
    Real.sin ((r : ℝ) * Real.pi / (N : ℝ)) ^ 2 *
      Real.cos ((r : ℝ) * Real.pi / (N : ℝ)) ^ k
  have hf0 : f 0 = 0 := by simp [f]
  have hfN : f N = 0 := by
    simp only [f]
    have : (N : ℝ) * Real.pi / (N : ℝ) = Real.pi := mul_div_cancel_left₀ Real.pi (ne_of_gt hN_pos)
    rw [this, Real.sin_pi]
    simp
  have hfsym : ∀ r ∈ Finset.Icc 1 m, f (2 * N - r) = f r := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hr_le : r ≤ 2 * N := by omega
    simp only [f]
    have hang : ((2 * N - r : ℕ) : ℝ) * Real.pi / (N : ℝ) =
        2 * Real.pi - (r : ℝ) * Real.pi / (N : ℝ) := by
      rw [Nat.cast_sub hr_le]
      push_cast
      field_simp [ne_of_gt hN_pos]
    rw [hang, Real.sin_two_pi_sub, neg_sq, Real.cos_two_pi_sub]
  have hsplit : Finset.range (2 * N) =
      ({0, N} : Finset ℕ) ∪ Finset.Icc 1 m ∪ Finset.Icc (N + 1) (2 * N - 1) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Icc]
    omega
  have hdisj1 : Disjoint ({0, N} : Finset ℕ) (Finset.Icc 1 m) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hr1 hr2
    omega
  have hdisj2 : Disjoint (({0, N} : Finset ℕ) ∪ Finset.Icc 1 m) (Finset.Icc (N + 1) (2 * N - 1)) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hr1 hr2
    omega
  have hsum_full : ∑ r ∈ Finset.range (2 * N), f r = 2 * ∑ r ∈ Finset.Icc 1 m, f r := by
    rw [hsplit, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have h0N : ∑ r ∈ ({0, N} : Finset ℕ), f r = 0 := by
      rw [Finset.sum_pair (by omega : 0 ≠ N), hf0, hfN, add_zero]
    have hupper : ∑ r ∈ Finset.Icc (N + 1) (2 * N - 1), f r = ∑ r ∈ Finset.Icc 1 m, f r := by
      refine Finset.sum_bij (fun r _ => 2 * N - r) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_Icc] at hr ⊢
        omega
      · intro a ha b hb hab
        rw [Finset.mem_Icc] at ha hb
        omega
      · intro b hb
        rw [Finset.mem_Icc] at hb
        refine ⟨2 * N - b, ?_, by omega⟩
        rw [Finset.mem_Icc]
        omega
      · intro r hr
        rw [Finset.mem_Icc] at hr
        have hmem : 2 * N - r ∈ Finset.Icc 1 m := by
          rw [Finset.mem_Icc]
          omega
        have := hfsym (2 * N - r) hmem
        have hsub : 2 * N - (2 * N - r) = r := by omega
        rw [hsub] at this
        exact this
    rw [h0N, zero_add, hupper, two_mul]
  have hcast : ((m : ℝ) + 1) = (N : ℝ) := by push_cast [N]; ring
  simp only [chebWeight, chebNode, hcast]
  have hrew : ∑ r ∈ Finset.Icc 1 m, 2 / (N : ℝ) * Real.sin ((r : ℝ) * Real.pi / (N : ℝ)) ^ 2 *
      Real.cos ((r : ℝ) * Real.pi / (N : ℝ)) ^ k =
      ∑ r ∈ Finset.Icc 1 m, (2 / (N : ℝ)) * f r := by
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [f]
    ring
  rw [hrew, ← Finset.mul_sum]
  change 2 / (N : ℝ) * ∑ r ∈ Finset.Icc 1 m, f r = (1 / (N : ℝ)) * ∑ r ∈ Finset.range (2 * N), f r
  rw [hsum_full]
  ring

private lemma cheb2_full_sum_complex (N k : ℕ) (hN : 0 < N) (hk : k + 2 < 2 * N) :
    ((∑ r ∈ Finset.range (2 * N),
        Real.sin ((r : ℝ) * Real.pi / (N : ℝ)) ^ 2 *
          Real.cos ((r : ℝ) * Real.pi / (N : ℝ)) ^ k : ℝ) : ℂ) =
      (2 * N : ℂ) / (2 : ℂ) ^ (k + 2) *
        ∑ a ∈ Finset.range (k + 1), (Nat.choose k a : ℂ) *
          ((if (2 * (a : ℤ) - (k : ℤ)) = 0 then (2 : ℂ) else 0) -
           (if (2 * (a : ℤ) - (k : ℤ) + 2) = 0 then (1 : ℂ) else 0) -
           (if (2 * (a : ℤ) - (k : ℤ) - 2) = 0 then (1 : ℂ) else 0)) := by
  push_cast
  have hterm : ∀ r : ℕ,
      (Complex.sin ((r : ℂ) * Real.pi / (N : ℂ))) ^ 2 *
        (Complex.cos ((r : ℂ) * Real.pi / (N : ℂ))) ^ k =
      (1 / (2 : ℂ) ^ (k + 2)) *
        ∑ a ∈ Finset.range (k + 1), (Nat.choose k a : ℂ) *
          (2 * Complex.exp (Complex.I * Real.pi * ((2 * (a : ℤ) - (k : ℤ) : ℤ) : ℂ) * (r : ℂ) / (N : ℂ)) -
           Complex.exp (Complex.I * Real.pi * ((2 * (a : ℤ) - (k : ℤ) + 2 : ℤ) : ℂ) * (r : ℂ) / (N : ℂ)) -
           Complex.exp (Complex.I * Real.pi * ((2 * (a : ℤ) - (k : ℤ) - 2 : ℤ) : ℂ) * (r : ℂ) / (N : ℂ))) := by
    intro r
    set θ : ℂ := (r : ℂ) * Real.pi / (N : ℂ)
    set u : ℂ := Complex.exp (θ * Complex.I)
    set v : ℂ := Complex.exp (-θ * Complex.I)
    have huv : u * v = 1 := by
      simp only [u, v, ← Complex.exp_add]
      have : θ * Complex.I + -θ * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero]
    have hcos : Complex.cos θ = (u + v) / 2 := by rw [Complex.cos]
    have hsin2 : Complex.sin θ ^ 2 = (2 - u ^ 2 - v ^ 2) / 4 := by
      rw [Complex.sin]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have h1 : (v - u) ^ 2 = u ^ 2 + v ^ 2 - 2 := by
        linear_combination -2 * huv
      have h2 : ((v - u) * Complex.I / 2) ^ 2 = (-(v - u) ^ 2) / 4 := by
        calc ((v - u) * Complex.I / 2) ^ 2 = (v - u) ^ 2 * Complex.I ^ 2 / 4 := by ring
          _ = (v - u) ^ 2 * (-1) / 4 := by rw [hI2]
          _ = (-(v - u) ^ 2) / 4 := by ring
      rw [h2, h1]
      ring
    rw [hsin2, hcos, div_pow, add_pow]
    have hexp_mul : ∀ a : ℕ, a ≤ k →
        (2 - u ^ 2 - v ^ 2) * (u ^ a * v ^ (k - a)) =
          2 * Complex.exp (Complex.I * Real.pi * ((2 * (a : ℤ) - (k : ℤ) : ℤ) : ℂ) * (r : ℂ) / (N : ℂ)) -
          Complex.exp (Complex.I * Real.pi * ((2 * (a : ℤ) - (k : ℤ) + 2 : ℤ) : ℂ) * (r : ℂ) / (N : ℂ)) -
          Complex.exp (Complex.I * Real.pi * ((2 * (a : ℤ) - (k : ℤ) - 2 : ℤ) : ℂ) * (r : ℂ) / (N : ℂ)) := by
      intro a ha
      have hpow_uv : ∀ p q : ℕ,
          u ^ p * v ^ q = Complex.exp (Complex.I * Real.pi * (((p : ℤ) - (q : ℤ) : ℤ) : ℂ) * (r : ℂ) / (N : ℂ)) := by
        intro p q
        simp only [u, v, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        simp only [θ]
        push_cast
        ring
      have h1 : u ^ a * v ^ (k - a) =
          Complex.exp (Complex.I * Real.pi * ((2 * (a : ℤ) - (k : ℤ) : ℤ) : ℂ) * (r : ℂ) / (N : ℂ)) := by
        rw [hpow_uv a (k - a)]
        have hi : (a : ℤ) - ((k - a : ℕ) : ℤ) = 2 * (a : ℤ) - (k : ℤ) := by omega
        rw [hi]
      have h2 : u ^ 2 * (u ^ a * v ^ (k - a)) =
          Complex.exp (Complex.I * Real.pi * ((2 * (a : ℤ) - (k : ℤ) + 2 : ℤ) : ℂ) * (r : ℂ) / (N : ℂ)) := by
        rw [show u ^ 2 * (u ^ a * v ^ (k - a)) = u ^ (a + 2) * v ^ (k - a) by ring,
          hpow_uv (a + 2) (k - a)]
        have hi : ((a + 2 : ℕ) : ℤ) - ((k - a : ℕ) : ℤ) = 2 * (a : ℤ) - (k : ℤ) + 2 := by omega
        rw [hi]
      have h3 : v ^ 2 * (u ^ a * v ^ (k - a)) =
          Complex.exp (Complex.I * Real.pi * ((2 * (a : ℤ) - (k : ℤ) - 2 : ℤ) : ℂ) * (r : ℂ) / (N : ℂ)) := by
        rw [show v ^ 2 * (u ^ a * v ^ (k - a)) = u ^ a * v ^ (k - a + 2) by ring,
          hpow_uv a (k - a + 2)]
        have hi : (a : ℤ) - ((k - a + 2 : ℕ) : ℤ) = 2 * (a : ℤ) - (k : ℤ) - 2 := by omega
        rw [hi]
      rw [← h1, ← h2, ← h3]
      ring
    calc (2 - u ^ 2 - v ^ 2) / 4 *
          ((∑ a ∈ Finset.range (k + 1), u ^ a * v ^ (k - a) * (Nat.choose k a : ℂ)) / 2 ^ k)
        = (1 / (2 : ℂ) ^ (k + 2)) *
            ∑ a ∈ Finset.range (k + 1), (Nat.choose k a : ℂ) *
              ((2 - u ^ 2 - v ^ 2) * (u ^ a * v ^ (k - a))) := by
          rw [Finset.mul_sum]
          have hpow2 : (4 : ℂ) * (2 : ℂ) ^ k = (2 : ℂ) ^ (k + 2) := by
            rw [pow_add]
            norm_num
            ring
          rw [show (2 - u ^ 2 - v ^ 2) / 4 *
                ((∑ a ∈ Finset.range (k + 1), u ^ a * v ^ (k - a) * (Nat.choose k a : ℂ)) / 2 ^ k) =
                (1 / ((4 : ℂ) * 2 ^ k)) *
                  ((2 - u ^ 2 - v ^ 2) *
                    ∑ a ∈ Finset.range (k + 1), u ^ a * v ^ (k - a) * (Nat.choose k a : ℂ)) by ring]
          rw [hpow2, Finset.mul_sum, Finset.mul_sum]
          congr 1
          ext a
          ring
      _ = (1 / (2 : ℂ) ^ (k + 2)) *
            ∑ a ∈ Finset.range (k + 1), (Nat.choose k a : ℂ) *
              (2 * Complex.exp (Complex.I * Real.pi * ((2 * (a : ℤ) - (k : ℤ) : ℤ) : ℂ) * (r : ℂ) / (N : ℂ)) -
               Complex.exp (Complex.I * Real.pi * ((2 * (a : ℤ) - (k : ℤ) + 2 : ℤ) : ℂ) * (r : ℂ) / (N : ℂ)) -
               Complex.exp (Complex.I * Real.pi * ((2 * (a : ℤ) - (k : ℤ) - 2 : ℤ) : ℂ) * (r : ℂ) / (N : ℂ))) := by
          congr 1
          refine Finset.sum_congr rfl (fun a ha => ?_)
          rw [hexp_mul a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ a ∈ Finset.range (k + 1),
      ∑ r ∈ Finset.range (2 * N), (Nat.choose k a : ℂ) *
        (2 * Complex.exp (Complex.I * Real.pi * ((2 * (a : ℤ) - (k : ℤ) : ℤ) : ℂ) * (r : ℂ) / (N : ℂ)) -
         Complex.exp (Complex.I * Real.pi * ((2 * (a : ℤ) - (k : ℤ) + 2 : ℤ) : ℂ) * (r : ℂ) / (N : ℂ)) -
         Complex.exp (Complex.I * Real.pi * ((2 * (a : ℤ) - (k : ℤ) - 2 : ℤ) : ℂ) * (r : ℂ) / (N : ℂ))) =
      (2 * N : ℂ) * ((Nat.choose k a : ℂ) *
        ((if (2 * (a : ℤ) - (k : ℤ)) = 0 then (2 : ℂ) else 0) -
         (if (2 * (a : ℤ) - (k : ℤ) + 2) = 0 then (1 : ℂ) else 0) -
         (if (2 * (a : ℤ) - (k : ℤ) - 2) = 0 then (1 : ℂ) else 0))) := by
    intro a ha
    have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hd0 : |2 * (a : ℤ) - (k : ℤ)| < 2 * (N : ℤ) := by
      rw [abs_lt]; omega
    have hd1 : |2 * (a : ℤ) - (k : ℤ) + 2| < 2 * (N : ℤ) := by
      rw [abs_lt]; omega
    have hd2 : |2 * (a : ℤ) - (k : ℤ) - 2| < 2 * (N : ℤ) := by
      rw [abs_lt]; omega
    rw [root_of_unity_sum N hN _ hd0, root_of_unity_sum N hN _ hd1, root_of_unity_sum N hN _ hd2]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  ring

private lemma cheb2_moment_odd (m j : ℕ) (hj : 2 * j + 1 ≤ 2 * m - 1) :
    ∑ r ∈ Finset.Icc 1 m, chebWeight m r * chebNode m r ^ (2 * j + 1) = 0 := by
  rw [cheb2_sum_eq_full]
  have hfull : ∑ r ∈ Finset.range (2 * (m + 1)),
      Real.sin ((r : ℝ) * Real.pi / ((m : ℝ) + 1)) ^ 2 *
        Real.cos ((r : ℝ) * Real.pi / ((m : ℝ) + 1)) ^ (2 * j + 1) = 0 := by
    apply Complex.ofReal_injective
    have hc := cheb2_full_sum_complex (m + 1) (2 * j + 1) (Nat.succ_pos m) (by omega)
    have hsum0 : ∑ a ∈ Finset.range (2 * j + 1 + 1), (Nat.choose (2 * j + 1) a : ℂ) *
        ((if (2 * (a : ℤ) - ((2 * j + 1 : ℕ) : ℤ)) = 0 then (2 : ℂ) else 0) -
         (if (2 * (a : ℤ) - ((2 * j + 1 : ℕ) : ℤ) + 2) = 0 then (1 : ℂ) else 0) -
         (if (2 * (a : ℤ) - ((2 * j + 1 : ℕ) : ℤ) - 2) = 0 then (1 : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero (fun a _ => ?_)
      have h1 : 2 * (a : ℤ) - ((2 * j + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have h2 : 2 * (a : ℤ) - ((2 * j + 1 : ℕ) : ℤ) + 2 ≠ 0 := by omega
      have h3 : 2 * (a : ℤ) - ((2 * j + 1 : ℕ) : ℤ) - 2 ≠ 0 := by omega
      simp only [h1, h2, h3, ↓reduceIte, sub_self, mul_zero]
    rw [hsum0, mul_zero] at hc
    simpa [Nat.cast_add, Nat.cast_one] using hc
  rw [hfull, mul_zero]

private lemma cheb2_moment_even (m j : ℕ) (hm : 1 ≤ m) (hj : 2 * j ≤ 2 * m - 1) :
    ∑ r ∈ Finset.Icc 1 m, chebWeight m r * chebNode m r ^ (2 * j) =
      (Nat.choose (2 * j) j : ℝ) / ((4 : ℝ) ^ j * ((j : ℝ) + 1)) := by
  rw [cheb2_sum_eq_full]
  have hfull_c := cheb2_full_sum_complex (m + 1) (2 * j) (Nat.succ_pos m) (by omega)
  have hsum_val :
      ∑ a ∈ Finset.range (2 * j + 1), (Nat.choose (2 * j) a : ℂ) *
        ((if (2 * (a : ℤ) - ((2 * j : ℕ) : ℤ)) = 0 then (2 : ℂ) else 0) -
         (if (2 * (a : ℤ) - ((2 * j : ℕ) : ℤ) + 2) = 0 then (1 : ℂ) else 0) -
         (if (2 * (a : ℤ) - ((2 * j : ℕ) : ℤ) - 2) = 0 then (1 : ℂ) else 0)) =
      2 * (Nat.choose (2 * j) j : ℂ) / ((j : ℂ) + 1) := by
    cases j with
    | zero =>
      simp
    | succ j =>
      have hsplit : ∀ a : ℕ,
          (Nat.choose (2 * (j + 1)) a : ℂ) *
            ((if (2 * (a : ℤ) - ((2 * (j + 1) : ℕ) : ℤ)) = 0 then (2 : ℂ) else 0) -
             (if (2 * (a : ℤ) - ((2 * (j + 1) : ℕ) : ℤ) + 2) = 0 then (1 : ℂ) else 0) -
             (if (2 * (a : ℤ) - ((2 * (j + 1) : ℕ) : ℤ) - 2) = 0 then (1 : ℂ) else 0)) =
          (if a = j + 1 then 2 * (Nat.choose (2 * (j + 1)) a : ℂ) else 0) -
          (if a = j then (Nat.choose (2 * (j + 1)) a : ℂ) else 0) -
          (if a = j + 2 then (Nat.choose (2 * (j + 1)) a : ℂ) else 0) := by
        intro a
        have he1 : (2 * (a : ℤ) - ((2 * (j + 1) : ℕ) : ℤ) = 0) ↔ a = j + 1 := by omega
        have he2 : (2 * (a : ℤ) - ((2 * (j + 1) : ℕ) : ℤ) + 2 = 0) ↔ a = j := by omega
        have he3 : (2 * (a : ℤ) - ((2 * (j + 1) : ℕ) : ℤ) - 2 = 0) ↔ a = j + 2 := by omega
        simp only [he1, he2, he3]
        split_ifs <;> ring
      simp_rw [hsplit]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have hm1 : j + 1 ∈ Finset.range (2 * (j + 1) + 1) := Finset.mem_range.mpr (by omega)
      have hm2 : j ∈ Finset.range (2 * (j + 1) + 1) := Finset.mem_range.mpr (by omega)
      have hm3 : j + 2 ∈ Finset.range (2 * (j + 1) + 1) := Finset.mem_range.mpr (by omega)
      simp only [Finset.sum_ite_eq', hm1, hm2, hm3, ↓reduceIte]
      have hsym : Nat.choose (2 * (j + 1)) (j + 2) = Nat.choose (2 * (j + 1)) j :=
        Nat.choose_symm_of_eq_add (by omega : 2 * (j + 1) = j + 2 + j)
      have hrel : (j + 2) * Nat.choose (2 * (j + 1)) (j + 2) =
          (j + 1) * Nat.choose (2 * (j + 1)) (j + 1) := by
        have h := Nat.choose_succ_right_eq (2 * (j + 1)) (j + 1)
        have hsub : 2 * (j + 1) - (j + 1) = j + 1 := by omega
        rw [hsub] at h
        linarith
      have hrel_c : (((j + 1 : ℕ) : ℂ) + 1) * (Nat.choose (2 * (j + 1)) j : ℂ) =
          ((j + 1 : ℕ) : ℂ) * (Nat.choose (2 * (j + 1)) (j + 1) : ℂ) := by
        rw [← hsym]
        have : ((j + 2 : ℕ) : ℂ) * (Nat.choose (2 * (j + 1)) (j + 2) : ℂ) =
            ((j + 1 : ℕ) : ℂ) * (Nat.choose (2 * (j + 1)) (j + 1) : ℂ) := by
          exact_mod_cast hrel
        push_cast at this ⊢
        linear_combination this
      rw [hsym]
      have hden : ((j + 1 : ℕ) : ℂ) + 1 ≠ 0 := by
        have : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) + 1 := by positivity
        exact_mod_cast ne_of_gt this
      field_simp [hden]
      linear_combination -2 * hrel_c
  rw [hsum_val] at hfull_c
  have hfull_r : ∑ r ∈ Finset.range (2 * (m + 1)),
      Real.sin ((r : ℝ) * Real.pi / ((m : ℝ) + 1)) ^ 2 *
        Real.cos ((r : ℝ) * Real.pi / ((m : ℝ) + 1)) ^ (2 * j) =
      ((m : ℝ) + 1) * (Nat.choose (2 * j) j : ℝ) / ((4 : ℝ) ^ j * ((j : ℝ) + 1)) := by
    apply Complex.ofReal_injective
    have hpow4 : (2 : ℂ) ^ (2 * j + 2) = 4 * (4 : ℂ) ^ j := by
      rw [pow_add, pow_mul]
      norm_num
      ring
    have hfull_c' :
        ((∑ r ∈ Finset.range (2 * (m + 1)),
            Real.sin ((r : ℝ) * Real.pi / ((m : ℝ) + 1)) ^ 2 *
              Real.cos ((r : ℝ) * Real.pi / ((m : ℝ) + 1)) ^ (2 * j) : ℝ) : ℂ) =
        (2 * ((m : ℂ) + 1)) / (4 * (4 : ℂ) ^ j) *
          (2 * (Nat.choose (2 * j) j : ℂ) / ((j : ℂ) + 1)) := by
      simpa [Nat.cast_add, Nat.cast_one, hpow4] using hfull_c
    rw [hfull_c']
    push_cast
    have h4 : (4 : ℂ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    have hj1 : (j : ℂ) + 1 ≠ 0 := by
      have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      exact_mod_cast ne_of_gt this
    field_simp [h4, hj1]
    ring
  rw [hfull_r]
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hm1]

/-! ### Part 3: Uniqueness of Gaussian quadrature for `m`-stiff configurations on `S^3` -/

private noncomputable def empWeight (X : Finset E4) (v : E4) (t : ℝ) : ℝ :=
  ((X.filter (fun x => @inner ℝ _ _ v x = t)).card : ℝ) / (X.card : ℝ)

private lemma linear_form_totalDegree_le (v : E4) (k : ℕ) :
    ((∑ i : Fin 4, MvPolynomial.C (v i) * MvPolynomial.X i) ^ k).totalDegree ≤ k := by
  have h1 : (∑ i : Fin 4, MvPolynomial.C (v i) * MvPolynomial.X i).totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    rw [Finset.sup_le_iff]
    intro i _
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  exact le_trans (MvPolynomial.totalDegree_pow _ k) (by nlinarith)

private lemma linear_form_eval (v x : E4) (k : ℕ) :
    MvPolynomial.eval (fun i => x i)
      ((∑ i : Fin 4, MvPolynomial.C (v i) * MvPolynomial.X i) ^ k) =
      (@inner ℝ _ _ v x) ^ k := by
  simp only [map_pow, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)

private lemma sum_over_image_empWeight (X : Finset E4) (v : E4) (f : ℝ → ℝ) :
    (∑ x ∈ X, f (@inner ℝ _ _ v x)) / (X.card : ℝ) =
      ∑ t ∈ X.image (fun x => @inner ℝ _ _ v x), empWeight X v t * f t := by
  rw [Finset.sum_div]
  have hpart := Finset.sum_fiberwise_of_maps_to (s := X)
    (t := X.image (fun x => @inner ℝ _ _ v x))
    (g := fun x => @inner ℝ _ _ v x)
    (fun x hx => Finset.mem_image_of_mem _ hx)
    (fun x => f (@inner ℝ _ _ v x) / (X.card : ℝ))
  rw [← hpart]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  have hcongr : ∑ x ∈ X.filter (fun x => @inner ℝ _ _ v x = t), f (@inner ℝ _ _ v x) / (X.card : ℝ) =
      ∑ _x ∈ X.filter (fun x => @inner ℝ _ _ v x = t), (f t / (X.card : ℝ)) := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [(Finset.mem_filter.mp hx).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, empWeight]
  ring

private lemma stiff_poly_quadrature {m : ℕ} (hm : 1 ≤ m) {X : Finset E4}
    (hdes : OMA.S_arxiv_2504_17184.IsSphDesign 4 (2 * m - 1) X)
    {v : E4} (hv : ‖v‖ = 1)
    (q : Polynomial ℝ) (hq : q.natDegree ≤ 2 * m - 1) :
    ∑ t ∈ X.image (fun x => @inner ℝ _ _ v x), empWeight X v t * q.eval t =
      ∑ r ∈ Finset.Icc 1 m, chebWeight m r * q.eval (chebNode m r) := by
  have hmon : ∀ k ≤ 2 * m - 1,
      ∑ t ∈ X.image (fun x => @inner ℝ _ _ v x), empWeight X v t * t ^ k =
        ∑ r ∈ Finset.Icc 1 m, chebWeight m r * chebNode m r ^ k := by
    intro k hk
    rw [← sum_over_image_empWeight]
    have hsp := hdes ((∑ i : Fin 4, MvPolynomial.C (v i) * MvPolynomial.X i) ^ k)
      (le_trans (linear_form_totalDegree_le v k) hk)
    simp_rw [linear_form_eval] at hsp
    rw [hsp]
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [← two_mul] at hk ⊢
      rw [sphere3_moment_even v hv j, cheb2_moment_even m j hm hk]
    · rw [sphere3_moment_odd v hv j, cheb2_moment_odd m j hk]
  simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.Icc 1 m)]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk_le : k ≤ 2 * m - 1 := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hq
  have h1 : ∑ t ∈ X.image (fun x => @inner ℝ _ _ v x), empWeight X v t * (q.coeff k * t ^ k) =
      q.coeff k * ∑ t ∈ X.image (fun x => @inner ℝ _ _ v x), empWeight X v t * t ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => by ring)
  have h2 : ∑ r ∈ Finset.Icc 1 m, chebWeight m r * (q.coeff k * chebNode m r ^ k) =
      q.coeff k * ∑ r ∈ Finset.Icc 1 m, chebWeight m r * chebNode m r ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => by ring)
  rw [h1, h2, hmon k hk_le]

private lemma chebNode_injOn (m : ℕ) :
    Set.InjOn (chebNode m) (Finset.Icc 1 m : Set ℕ) := by
  intro a ha b hb hab
  simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have ha_mem : (a : ℝ) * Real.pi / ((m : ℝ) + 1) ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · rw [div_le_iff₀ hm1]
      have : (a : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : a ≤ m + 1)
      nlinarith [Real.pi_pos]
  have hb_mem : (b : ℝ) * Real.pi / ((m : ℝ) + 1) ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · rw [div_le_iff₀ hm1]
      have : (b : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : b ≤ m + 1)
      nlinarith [Real.pi_pos]
  have hang := Real.injOn_cos ha_mem hb_mem hab
  have hmul : (a : ℝ) * Real.pi = (b : ℝ) * Real.pi := by
    have := congrArg (· * ((m : ℝ) + 1)) hang
    simpa [div_mul_cancel₀ _ (ne_of_gt hm1)] using this
  have hab_r : (a : ℝ) = (b : ℝ) := mul_right_cancel₀ Real.pi_ne_zero hmul
  exact_mod_cast hab_r

private lemma chebWeight_pos {m r : ℕ} (hr : r ∈ Finset.Icc 1 m) :
    0 < chebWeight m r := by
  rw [Finset.mem_Icc] at hr
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsin_pos : 0 < Real.sin ((r : ℝ) * Real.pi / ((m : ℝ) + 1)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      positivity
    · rw [div_lt_iff₀ hm1]
      have : (r : ℝ) < (m : ℝ) + 1 := by exact_mod_cast (by omega : r < m + 1)
      nlinarith [Real.pi_pos]
  unfold chebWeight
  positivity

private lemma prod_sub_natDegree {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).natDegree ≤ s.card := by
  classical
  refine le_trans (Polynomial.natDegree_prod_le s _) ?_
  have h1 : ∀ i ∈ s, (Polynomial.X - Polynomial.C (f i)).natDegree = 1 := by
    intro i _
    exact Polynomial.natDegree_X_sub_C (f i)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

private lemma stiff_weight_eq_chebWeight {m : ℕ} (hm : 1 ≤ m) {X : Finset E4}
    (hstiff : OMA.S_arxiv_2504_17184.IsStiff 4 m X) :
    ∃ v : E4, ‖v‖ = 1 ∧
      ∀ r₀ ∈ Finset.Icc 1 m, empWeight X v (chebNode m r₀) = chebWeight m r₀ := by
  obtain ⟨_, _, hdes, v, hv, hcard⟩ := hstiff
  refine ⟨v, hv, ?_⟩
  set S := X.image (fun x => @inner ℝ _ _ v x)
  let PS : Polynomial ℝ := ∏ t ∈ S, (Polynomial.X - Polynomial.C t)
  have hPS_deg : PS.natDegree ≤ m := le_trans (prod_sub_natDegree S id) hcard
  have hPS_zero : ∀ t ∈ S, PS.eval t = 0 := by
    intro t ht
    simp only [PS, Polynomial.eval_prod]
    exact Finset.prod_eq_zero ht (by simp)
  have hmemS : ∀ r₀ ∈ Finset.Icc 1 m, chebNode m r₀ ∈ S := by
    intro r₀ hr₀
    let L : Polynomial ℝ := ∏ r ∈ (Finset.Icc 1 m).erase r₀, (Polynomial.X - Polynomial.C (chebNode m r))
    have hL_deg : L.natDegree ≤ m - 1 := by
      refine le_trans (prod_sub_natDegree _ _) ?_
      rw [Finset.card_erase_of_mem hr₀, Nat.card_Icc]
      omega
    have hL_zero : ∀ r ∈ Finset.Icc 1 m, r ≠ r₀ → L.eval (chebNode m r) = 0 := by
      intro r hr hne
      simp only [L, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hr⟩) (by simp)
    have hL_ne : L.eval (chebNode m r₀) ≠ 0 := by
      simp only [L, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [Finset.prod_ne_zero_iff]
      intro r hr
      rw [Finset.mem_erase] at hr
      intro heq
      have hinj := chebNode_injOn m (Finset.mem_coe.mpr hr₀) (Finset.mem_coe.mpr hr.2)
        (sub_eq_zero.mp heq)
      exact hr.1 hinj.symm
    have hq_deg : (PS * L).natDegree ≤ 2 * m - 1 := by
      refine le_trans (Polynomial.natDegree_mul_le) ?_
      omega
    have hquad := stiff_poly_quadrature hm hdes hv (PS * L) hq_deg
    have hlhs : ∑ t ∈ S, empWeight X v t * (PS * L).eval t = 0 := by
      refine Finset.sum_eq_zero (fun t ht => ?_)
      simp [Polynomial.eval_mul, hPS_zero t ht]
    have hrhs : ∑ r ∈ Finset.Icc 1 m, chebWeight m r * (PS * L).eval (chebNode m r) =
        chebWeight m r₀ * (PS.eval (chebNode m r₀) * L.eval (chebNode m r₀)) := by
      rw [Finset.sum_eq_single r₀]
      · simp [Polynomial.eval_mul]
      · intro r hr hne
        simp [Polynomial.eval_mul, hL_zero r hr hne]
      · intro hnot
        exact absurd hr₀ hnot
    rw [hlhs, hrhs] at hquad
    have hPS_val : PS.eval (chebNode m r₀) = 0 := by
      have hw_ne : chebWeight m r₀ ≠ 0 := ne_of_gt (chebWeight_pos hr₀)
      have h1 := (mul_eq_zero.mp hquad.symm).resolve_left hw_ne
      exact (mul_eq_zero.mp h1).resolve_right hL_ne
    simp only [PS, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hPS_val
    obtain ⟨t, htS, ht0⟩ := Finset.prod_eq_zero_iff.mp hPS_val
    rwa [sub_eq_zero.mp ht0]
  have hS_eq : S = (Finset.Icc 1 m).image (chebNode m) := by
    have hsub : (Finset.Icc 1 m).image (chebNode m) ⊆ S := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      exact hmemS r hr
    have hcard_img : ((Finset.Icc 1 m).image (chebNode m)).card = m := by
      rw [Finset.card_image_of_injOn (chebNode_injOn m), Nat.card_Icc]
      omega
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  intro r₀ hr₀
  let L : Polynomial ℝ := ∏ r ∈ (Finset.Icc 1 m).erase r₀, (Polynomial.X - Polynomial.C (chebNode m r))
  have hL_deg : L.natDegree ≤ 2 * m - 1 := by
    refine le_trans (prod_sub_natDegree _ _) ?_
    rw [Finset.card_erase_of_mem hr₀, Nat.card_Icc]
    omega
  have hL_zero : ∀ r ∈ Finset.Icc 1 m, r ≠ r₀ → L.eval (chebNode m r) = 0 := by
    intro r hr hne
    simp only [L, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hr⟩) (by simp)
  have hL_ne : L.eval (chebNode m r₀) ≠ 0 := by
    simp only [L, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Finset.prod_ne_zero_iff]
    intro r hr
    rw [Finset.mem_erase] at hr
    intro heq
    have hinj := chebNode_injOn m (Finset.mem_coe.mpr hr₀) (Finset.mem_coe.mpr hr.2)
      (sub_eq_zero.mp heq)
    exact hr.1 hinj.symm
  have hquad := stiff_poly_quadrature hm hdes hv L hL_deg
  change ∑ t ∈ S, empWeight X v t * L.eval t =
    ∑ r ∈ Finset.Icc 1 m, chebWeight m r * L.eval (chebNode m r) at hquad
  rw [hS_eq, Finset.sum_image (fun a ha b hb hab => chebNode_injOn m ha hb hab)] at hquad
  rw [Finset.sum_eq_single r₀, Finset.sum_eq_single r₀] at hquad
  · exact mul_right_cancel₀ hL_ne hquad
  · intro r hr hne
    simp [hL_zero r hr hne]
  · intro hnot
    exact absurd hr₀ hnot
  · intro r hr hne
    simp [hL_zero r hr hne]
  · intro hnot
    exact absurd hr₀ hnot

end OMA.P_arxiv_2504_17184_R2_H1

/-! ### Part 4: Main theorem via Niven's theorem -/

theorem OMA.solution : OMA.R_arxiv_2504_17184_R2.H1 := by
  intro m hm ⟨X, hstiff⟩
  obtain ⟨v, _, hw⟩ := OMA.P_arxiv_2504_17184_R2_H1.stiff_weight_eq_chebWeight (by omega) hstiff
  have hw1 := hw 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  set θ : ℝ := 2 * Real.pi / ((m : ℝ) + 1)
  have hcos_eq : Real.cos θ = 1 - ((m : ℝ) + 1) * OMA.P_arxiv_2504_17184_R2_H1.empWeight X v
      (OMA.P_arxiv_2504_17184_R2_H1.chebNode m 1) := by
    rw [hw1]
    simp only [OMA.P_arxiv_2504_17184_R2_H1.chebWeight, Nat.cast_one, one_mul]
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have h2 : θ = 2 * (Real.pi / ((m : ℝ) + 1)) := by simp only [θ]; ring
    rw [h2, Real.cos_two_mul, Real.cos_sq']
    field_simp [hm1]
    ring
  have hθ_rat : ∃ r : ℚ, θ = (r : ℝ) * Real.pi := by
    refine ⟨(2 : ℚ) / ((m : ℚ) + 1), ?_⟩
    simp only [θ]
    push_cast
    ring
  have hcos_rat : ∃ q : ℚ, Real.cos θ = (q : ℝ) := by
    refine ⟨1 - ((m : ℚ) + 1) *
      (((X.filter (fun x => @inner ℝ _ _ v x = OMA.P_arxiv_2504_17184_R2_H1.chebNode m 1)).card : ℚ) /
        (X.card : ℚ)), ?_⟩
    rw [hcos_eq, OMA.P_arxiv_2504_17184_R2_H1.empWeight]
    push_cast
    rfl
  have hniven := niven hθ_rat hcos_rat
  have hm_r : (7 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : 7 ≤ m + 1)
  have hθ_pos : 0 < θ := by
    simp only [θ]
    positivity
  have hθ_lt : θ < Real.pi / 3 := by
    simp only [θ]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hcos_gt : 1 / 2 < Real.cos θ := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos
      ⟨le_of_lt hθ_pos, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      hθ_lt
  have hcos_lt : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos
      ⟨le_rfl, le_of_lt Real.pi_pos⟩
      ⟨le_of_lt hθ_pos, by linarith [Real.pi_pos]⟩
      hθ_pos
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hniven
  rcases hniven with h | h | h | h | h <;> linarith
