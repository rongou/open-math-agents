import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H4_R1_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H4_R1_H2_R1.H3 states the same proposition as OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2,
-- solved in proofs/Erdos114.erdos_114.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H2.lean (LTS b8d53f3). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b8d53f31c5dbe2b5e8a3663e58b2261549ee310a/proofs/Erdos114.erdos_114.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H2.lean (via LTS Wiki)

/-!
Proof of `Erdos114.erdos_114.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H2`: angular mean and circular
rearrangement bound for the planar root energy.
-/

open Polynomial MeasureTheory Real
open scoped ENNReal

private lemma coeff_sub_one_prod_X_sub_C (s : Multiset ℂ) (hs : s ≠ 0) :
    (s.map fun a => X - C a).prod.coeff (s.card - 1) = -s.sum := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a s ih =>
    by_cases hs0 : s = 0
    · subst hs0
      simp
    · have hcard : 1 ≤ s.card := Nat.one_le_iff_ne_zero.mpr (mt Multiset.card_eq_zero.mp hs0)
      have hmon : (s.map fun b => X - C b).prod.Monic :=
        monic_multiset_prod_of_monic _ _ fun b _ => monic_X_sub_C b
      have hdeg : (s.map fun b => X - C b).prod.natDegree = s.card := by
        rw [natDegree_multiset_prod_of_monic _ fun p hp => by
          rcases Multiset.mem_map.mp hp with ⟨b, _, rfl⟩
          exact monic_X_sub_C b]
        simp
      have hX : (X * (s.map fun b => X - C b).prod).coeff s.card =
          (s.map fun b => X - C b).prod.coeff (s.card - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hcard]
        exact coeff_X_mul _ _
      have htop : (s.map fun b => X - C b).prod.coeff s.card = 1 := by
        rw [← hdeg]
        exact hmon.coeff_natDegree
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Multiset.card_cons,
        Nat.add_sub_cancel, sub_mul, coeff_sub, hX, coeff_C_mul, htop, ih hs0]
      ring

private lemma sum_roots_eq_zero {n k : ℕ} (hkn : k + 2 ≤ n)
    {G : ℂ[X]} (hG : G.Monic) (hdG : G.natDegree = n) (hcG : G.coeff (n - 1) = 0)
    {ξ : Fin (n - k) → ℂ}
    (hξ : (List.ofFn ξ : Multiset ℂ) =
      (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots) :
    ∑ i, ξ i = 0 := by
  set P : ℂ[X] := C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)
  have hkle : k ≤ n := by omega
  have hdf_ne : (n.descFactorial k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkle).ne'
  have htop : (Polynomial.derivative^[k] G).coeff (n - k) = (n.descFactorial k : ℂ) := by
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hkle, ← hdG, hG.coeff_natDegree,
      nsmul_eq_mul, mul_one]
  have hdeg : P.natDegree = n - k := by
    dsimp [P]
    rw [natDegree_C_mul (inv_ne_zero hdf_ne)]
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · simpa [hdG] using natDegree_iterate_derivative G k
    · rw [htop]; exact hdf_ne
  have hmonic : P.Monic := by
    change P.leadingCoeff = 1
    rw [← coeff_natDegree, hdeg]
    dsimp [P]
    rw [coeff_C_mul, htop, inv_mul_cancel₀ hdf_ne]
  have hcent : P.coeff (n - k - 1) = 0 := by
    dsimp [P]
    rw [coeff_C_mul, coeff_iterate_derivative, show n - k - 1 + k = n - 1 by omega,
      hcG, smul_zero, mul_zero]
  have hcard : P.roots.card = n - k := by
    rw [← hdeg]
    exact (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  have hsum : ∑ i, ξ i = P.roots.sum := by
    rw [← hξ, Multiset.sum_coe, List.sum_ofFn]
  rw [hsum]
  have hprod : (P.roots.map fun a => X - C a).prod = P :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic (by rw [hcard, hdeg])
  have hne : P.roots ≠ 0 := by
    intro h0
    have : P.roots.card = 0 := by rw [h0]; rfl
    omega
  have hcoeff := coeff_sub_one_prod_X_sub_C P.roots hne
  rw [hprod, hcard, hcent] at hcoeff
  exact neg_eq_zero.mp hcoeff.symm

private lemma lintegral_inv_norm_closedBall {T : ℝ} (hT : 0 ≤ T) :
    ∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal ‖z‖⁻¹ = ENNReal.ofReal (2 * π * T) := by
  rw [← lintegral_indicator measurableSet_closedBall, ← Complex.lintegral_comp_polarCoord_symm]
  have hsub : Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    exact ⟨hr.1, hθ⟩
  have hmeas : MeasurableSet (Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π) :=
    measurableSet_Ioc.prod measurableSet_Ioo
  have hcongr : Set.EqOn
      (fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
        (Metric.closedBall (0 : ℂ) T).indicator (fun z => ENNReal.ofReal ‖z‖⁻¹)
          (Complex.polarCoord.symm p))
      ((Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π).indicator fun _ => (1 : ℝ≥0∞))
      polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    have hr0 : (0 : ℝ) < r := hr
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
    dsimp only
    by_cases hle : r ≤ T
    · have hmem1 : Complex.polarCoord.symm (r, θ) ∈ Metric.closedBall (0 : ℂ) T := by
        rw [Metric.mem_closedBall, dist_zero_right, hnorm]
        exact hle
      have hmem2 : (r, θ) ∈ Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π := ⟨⟨hr0, hle⟩, hθ⟩
      rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, hnorm, smul_eq_mul,
        ← ENNReal.ofReal_mul hr0.le, mul_inv_cancel₀ hr0.ne', ENNReal.ofReal_one]
    · have hmem1 : Complex.polarCoord.symm (r, θ) ∉ Metric.closedBall (0 : ℂ) T := by
        rw [Metric.mem_closedBall, dist_zero_right, hnorm]
        exact hle
      have hmem2 : (r, θ) ∉ Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π := fun h => hle h.1.2
      rw [Set.indicator_of_notMem hmem1, Set.indicator_of_notMem hmem2, smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
    setLIntegral_indicator hmeas, setLIntegral_one, Set.inter_eq_left.mpr hsub,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo,
    sub_zero, sub_neg_eq_add, ← two_mul, ← ENNReal.ofReal_mul hT, mul_comm]

private lemma integrableOn_inv_norm_closedBall {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (Metric.closedBall (0 : ℂ) T) volume := by
  refine ⟨continuous_norm.measurable.inv.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : ∫⁻ z in Metric.closedBall (0 : ℂ) T, ‖‖z‖⁻¹‖ₑ =
      ∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal ‖z‖⁻¹ := by
    refine setLIntegral_congr_fun measurableSet_closedBall fun z _ => ?_
    rw [Real.enorm_eq_ofReal (inv_nonneg.mpr (norm_nonneg z))]
  rw [hcongr, lintegral_inv_norm_closedBall hT]
  exact ENNReal.ofReal_lt_top

private lemma integral_inv_norm_closedBall {T : ℝ} (hT : 0 ≤ T) :
    ∫ z in Metric.closedBall (0 : ℂ) T, ‖z‖⁻¹ = 2 * π * T := by
  have hint := integrableOn_inv_norm_closedBall hT
  have hnonneg : 0 ≤ᵐ[volume.restrict (Metric.closedBall (0 : ℂ) T)] fun z : ℂ => ‖z‖⁻¹ :=
    Filter.Eventually.of_forall fun z => inv_nonneg.mpr (norm_nonneg z)
  have h1 := ofReal_integral_eq_lintegral_ofReal hint hnonneg
  rw [lintegral_inv_norm_closedBall hT] at h1
  have h2 : 0 ≤ ∫ z in Metric.closedBall (0 : ℂ) T, ‖z‖⁻¹ :=
    integral_nonneg fun z => inv_nonneg.mpr (norm_nonneg z)
  have h3 : 0 ≤ 2 * π * T := by positivity
  exact (ENNReal.ofReal_eq_ofReal_iff h2 h3).mp h1

private lemma integrableOn_inv_norm_sub_closedBall (a : ℂ) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun z : ℂ => ‖(z - a)⁻¹‖) (Metric.closedBall (0 : ℂ) T) volume := by
  have htrans : IntegrableOn (fun z : ℂ => ‖z - a‖⁻¹) (Metric.closedBall (0 : ℂ) T) volume ↔
      IntegrableOn (fun w : ℂ => ‖w‖⁻¹) (Metric.closedBall (-a) T) volume := by
    have hmp := measurePreserving_sub_right (volume : Measure ℂ) a
    have hpre : (fun z : ℂ => z - a) ⁻¹' Metric.closedBall (-a) T = Metric.closedBall (0 : ℂ) T := by
      ext z
      simp [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, sub_add_cancel]
    have h := hmp.integrableOn_comp_preimage (Homeomorph.subRight a).measurableEmbedding
      (s := Metric.closedBall (-a) T) (f := fun w : ℂ => ‖w‖⁻¹)
    rw [hpre] at h
    exact h
  simp_rw [norm_inv]
  rw [htrans]
  set S₁ : Set ℂ := Metric.closedBall (-a) T
  set S₂ : Set ℂ := Metric.closedBall (0 : ℂ) T
  have hunion : S₁ = (S₁ ∩ S₂) ∪ (S₁ \ S₂) := (Set.inter_union_sdiff S₁ S₂).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · exact (integrableOn_inv_norm_closedBall hT.le).mono_set Set.inter_subset_right
  · have hfin : volume (S₁ \ S₂) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_closedBall_lt_top
    refine (integrableOn_const (C := T⁻¹) hfin.ne).mono'
      continuous_norm.measurable.inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_closedBall.diff measurableSet_closedBall)] with w hw
    have hgt : T < ‖w‖ := by
      have hnot : ¬ ‖w‖ ≤ T := by simpa [S₂, Metric.mem_closedBall, dist_zero_right] using hw.2
      exact lt_of_not_ge hnot
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w))]
    exact inv_anti₀ hT hgt.le

private lemma integral_inv_norm_sub_closedBall_le (a : ℂ) {T : ℝ} (hT : 0 < T) :
    ∫ z in Metric.closedBall (0 : ℂ) T, ‖(z - a)⁻¹‖ ≤ 2 * π * T := by
  simp_rw [norm_inv]
  have hmp := measurePreserving_sub_right (volume : Measure ℂ) a
  have hpre : (fun z : ℂ => z - a) ⁻¹' Metric.closedBall (-a) T = Metric.closedBall (0 : ℂ) T := by
    ext z
    simp [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, sub_add_cancel]
  have hshift : ∫ z in Metric.closedBall (0 : ℂ) T, ‖z - a‖⁻¹ =
      ∫ w in Metric.closedBall (-a) T, ‖w‖⁻¹ := by
    simpa [hpre] using
      (hmp.setIntegral_preimage_emb (Homeomorph.subRight a).measurableEmbedding
        (fun w : ℂ => ‖w‖⁻¹) (Metric.closedBall (-a) T))
  rw [hshift]
  set S₁ : Set ℂ := Metric.closedBall (-a) T
  set S₂ : Set ℂ := Metric.closedBall (0 : ℂ) T
  set I : Set ℂ := S₁ ∩ S₂
  set D₁ : Set ℂ := S₁ \ S₂
  set D₂ : Set ℂ := S₂ \ S₁
  have hmeasD₁ : MeasurableSet D₁ := measurableSet_closedBall.diff measurableSet_closedBall
  have hmeasD₂ : MeasurableSet D₂ := measurableSet_closedBall.diff measurableSet_closedBall
  have hdisj₁ : Disjoint I D₁ :=
    Disjoint.mono_left Set.inter_subset_right disjoint_sdiff_self_right
  have hdisj₂ : Disjoint I D₂ :=
    Disjoint.mono_left Set.inter_subset_left disjoint_sdiff_self_right
  have hunion₁ : I ∪ D₁ = S₁ := Set.inter_union_sdiff S₁ S₂
  have hunion₂ : I ∪ D₂ = S₂ := by
    ext x
    simp only [I, D₂, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  have hintS₁ : IntegrableOn (fun w : ℂ => ‖w‖⁻¹) S₁ volume := by
    have h1 := integrableOn_inv_norm_sub_closedBall a hT
    simp_rw [norm_inv] at h1
    have h2 := hmp.integrableOn_comp_preimage (Homeomorph.subRight a).measurableEmbedding
      (s := S₁) (f := fun w : ℂ => ‖w‖⁻¹)
    rw [hpre] at h2
    exact h2.mp h1
  have hintS₂ : IntegrableOn (fun w : ℂ => ‖w‖⁻¹) S₂ volume :=
    integrableOn_inv_norm_closedBall hT.le
  have hvol_eq : volume S₁ = volume S₂ := by
    have hmap := hmp.measure_preimage (s := S₁) measurableSet_closedBall.nullMeasurableSet
    rw [hpre] at hmap; exact hmap.symm
  have hvol_fin : volume I ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_closedBall_lt_top).ne
  have hvol_D : volume D₁ = volume D₂ := by
    have h1 : volume S₁ = volume I + volume D₁ := by
      rw [← measure_union hdisj₁ hmeasD₁, hunion₁]
    have h2 : volume S₂ = volume I + volume D₂ := by
      rw [← measure_union hdisj₂ hmeasD₂, hunion₂]
    have h3 : volume I + volume D₁ = volume I + volume D₂ := by rw [← h1, ← h2, hvol_eq]
    exact (ENNReal.add_right_inj hvol_fin).mp h3
  have hsplit₁ : ∫ w in S₁, ‖w‖⁻¹ = (∫ w in I, ‖w‖⁻¹) + (∫ w in D₁, ‖w‖⁻¹) := by
    rw [← setIntegral_union hdisj₁ hmeasD₁
      (hintS₁.mono_set Set.inter_subset_left) (hintS₁.mono_set Set.sdiff_subset), hunion₁]
  have hsplit₂ : ∫ w in S₂, ‖w‖⁻¹ = (∫ w in I, ‖w‖⁻¹) + (∫ w in D₂, ‖w‖⁻¹) := by
    rw [← setIntegral_union hdisj₂ hmeasD₂
      (hintS₂.mono_set Set.inter_subset_right) (hintS₂.mono_set Set.sdiff_subset), hunion₂]
  have hfinD₁ : volume D₁ < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_closedBall_lt_top
  have hfinD₂ : volume D₂ < ⊤ := by rwa [← hvol_D]
  have hD₁ : ∫ w in D₁, ‖w‖⁻¹ ≤ ∫ _ in D₁, T⁻¹ := by
    refine setIntegral_mono_on (hintS₁.mono_set Set.sdiff_subset)
      (integrableOn_const hfinD₁.ne) hmeasD₁ fun w hw => ?_
    have hgt : T < ‖w‖ := by
      have hnot : ¬ ‖w‖ ≤ T := by simpa [S₂, Metric.mem_closedBall, dist_zero_right] using hw.2
      exact lt_of_not_ge hnot
    exact inv_anti₀ hT hgt.le
  have hD₂ : ∫ _ in D₂, T⁻¹ ≤ ∫ w in D₂, ‖w‖⁻¹ := by
    refine setIntegral_mono_ae_restrict (integrableOn_const hfinD₂.ne)
      (hintS₂.mono_set Set.sdiff_subset) ?_
    have hne0 : ∀ᵐ w : ℂ ∂volume, w ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_of_ae hne0, ae_restrict_mem hmeasD₂] with w hw0 hw
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hle : ‖w‖ ≤ T := by simpa [S₂, Metric.mem_closedBall, dist_zero_right] using hw.1
    exact inv_anti₀ hpos hle
  have hconst : (∫ _ in D₁, T⁻¹) = ∫ _ in D₂, T⁻¹ := by
    rw [setIntegral_const, setIntegral_const, Measure.real, Measure.real, hvol_D]
  rw [hsplit₁, ← integral_inv_norm_closedBall hT.le, hsplit₂]
  linarith

private lemma lintegral_inv_norm_cube_compl {T : ℝ} (hT : 0 < T) :
    ∫⁻ z in (Metric.closedBall (0 : ℂ) T)ᶜ, ENNReal.ofReal ((‖z‖ ^ 3)⁻¹) =
      ENNReal.ofReal (2 * π / T) := by
  rw [← lintegral_indicator measurableSet_closedBall.compl, ← Complex.lintegral_comp_polarCoord_symm]
  have hsub : Set.Ioi T ×ˢ Set.Ioo (-π) π ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    exact ⟨hT.trans hr, hθ⟩
  have hmeas : MeasurableSet (Set.Ioi T ×ˢ Set.Ioo (-π) π) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  have hcongr : Set.EqOn
      (fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
        (Metric.closedBall (0 : ℂ) T)ᶜ.indicator (fun z => ENNReal.ofReal ((‖z‖ ^ 3)⁻¹))
          (Complex.polarCoord.symm p))
      ((Set.Ioi T ×ˢ Set.Ioo (-π) π).indicator fun p => ENNReal.ofReal ((p.1 ^ 2)⁻¹))
      polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    have hr0 : (0 : ℝ) < r := hr
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
    dsimp only
    by_cases hgt : T < r
    · have hmem1 : Complex.polarCoord.symm (r, θ) ∈ (Metric.closedBall (0 : ℂ) T)ᶜ := by
        rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, hnorm, not_le]
        exact hgt
      have hmem2 : (r, θ) ∈ Set.Ioi T ×ˢ Set.Ioo (-π) π := ⟨hgt, hθ⟩
      rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, hnorm, smul_eq_mul,
        ← ENNReal.ofReal_mul hr0.le]
      congr 1
      have hrne : r ≠ 0 := hr0.ne'
      field_simp
    · have hmem1 : Complex.polarCoord.symm (r, θ) ∉ (Metric.closedBall (0 : ℂ) T)ᶜ := by
        rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, hnorm, not_le]
        exact hgt
      have hmem2 : (r, θ) ∉ Set.Ioi T ×ˢ Set.Ioo (-π) π := fun h => hgt h.1
      rw [Set.indicator_of_notMem hmem1, Set.indicator_of_notMem hmem2, smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
    setLIntegral_indicator hmeas, Set.inter_eq_left.mpr hsub,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 ^ 2)⁻¹)) (by fun_prop)]
  simp_rw [lintegral_const, Measure.restrict_apply_univ]
  rw [lintegral_mul_const _ (by fun_prop)]
  have hint_r : IntegrableOn (fun r : ℝ => r ^ (-2 : ℝ)) (Set.Ioi T) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hT
  have hval_r : ∫ r in Set.Ioi T, r ^ (-2 : ℝ) = T⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hT]
    have hpow : T ^ ((-2 : ℝ) + 1) = T⁻¹ := by
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    rw [hpow]
    ring
  have hr_eq : ∫⁻ r in Set.Ioi T, ENNReal.ofReal ((r ^ 2)⁻¹) = ENNReal.ofReal T⁻¹ := by
    have hcongr_r : Set.EqOn (fun r : ℝ => ENNReal.ofReal ((r ^ 2)⁻¹))
        (fun r : ℝ => ENNReal.ofReal (r ^ (-2 : ℝ))) (Set.Ioi T) := by
      intro r hr
      have hr0 : 0 < r := hT.trans hr
      dsimp only
      congr 1
      rw [Real.rpow_neg hr0.le, Real.rpow_two]
    have hnonneg_r : 0 ≤ᵐ[volume.restrict (Set.Ioi T)] fun r : ℝ => r ^ (-2 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact Real.rpow_nonneg (hT.trans hr).le _
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr_r,
      ← ofReal_integral_eq_lintegral_ofReal hint_r hnonneg_r, hval_r]
  rw [hr_eq, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hT.le), inv_mul_eq_div]

private lemma norm_one_add_le {w : ℂ} (hre : (1 : ℝ) / 2 ≤ 1 + w.re) :
    ‖(1 : ℂ) + w‖ ≤ 1 + w.re + ‖w‖ ^ 2 := by
  have hrhs : 0 ≤ 1 + w.re + ‖w‖ ^ 2 := by positivity
  have hsq : ‖(1 : ℂ) + w‖ ^ 2 ≤ (1 + w.re + ‖w‖ ^ 2) ^ 2 := by
    have h1 : ‖(1 : ℂ) + w‖ ^ 2 = (1 + w.re) ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    have h2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    have him : w.im ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [sq_nonneg w.re]
    nlinarith [sq_nonneg (‖w‖ ^ 2)]
  nlinarith [norm_nonneg ((1 : ℂ) + w)]

private lemma tail_pointwise_bound {m : ℕ} {ξ : Fin m → ℂ} (hsum : ∑ j, ξ j = 0)
    {z : ℂ} (hz : 3 * (∑ j, ‖ξ j‖) + 1 ≤ ‖z‖) :
    (∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖ ≤
      8 * (m : ℝ) * (∑ j, ‖ξ j‖) ^ 2 * (‖z‖ ^ 3)⁻¹ := by
  set R : ℝ := ∑ j, ‖ξ j‖
  have hR : 0 ≤ R := Finset.sum_nonneg fun j _ => norm_nonneg (ξ j)
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have hzpos : 0 < ‖z‖ := by linarith
  have hzne : z ≠ 0 := norm_pos_iff.mp hzpos
  have hξle : ∀ j, ‖ξ j‖ ≤ R := fun j =>
    Finset.single_le_sum (fun i _ => norm_nonneg (ξ i)) (Finset.mem_univ j)
  have hsub_ge : ∀ j, ‖z‖ / 2 ≤ ‖z - ξ j‖ := fun j => by
    have h1 : ‖z‖ - ‖ξ j‖ ≤ ‖z - ξ j‖ := norm_sub_norm_le z (ξ j)
    have h2 := hξle j
    linarith
  have hsub_pos : ∀ j, 0 < ‖z - ξ j‖ := fun j => by linarith [hsub_ge j]
  have hsub_ne : ∀ j, z - ξ j ≠ 0 := fun j => norm_pos_iff.mp (hsub_pos j)
  have hupper_j : ∀ j, ‖(z - ξ j)⁻¹‖ ≤
      ‖z‖⁻¹ * (1 + (ξ j / z).re + 6 * R ^ 2 * (‖z‖ ^ 2)⁻¹) := by
    intro j
    set w : ℂ := ξ j / (z - ξ j)
    have hfac : (z - ξ j)⁻¹ = z⁻¹ * (1 + w) := by
      dsimp [w]
      have h1 := hzne
      have h2 := hsub_ne j
      field_simp
      ring
    have hw_le : ‖w‖ ≤ 1 / 2 := by
      dsimp [w]
      rw [norm_div]
      have hden : 2 * R ≤ ‖z - ξ j‖ := by
        have h1 : ‖z‖ - ‖ξ j‖ ≤ ‖z - ξ j‖ := norm_sub_norm_le z (ξ j)
        linarith [hξle j]
      rw [div_le_iff₀ (hsub_pos j)]
      linarith [hξle j]
    have hre : (1 : ℝ) / 2 ≤ 1 + w.re := by
      have h1 : -‖w‖ ≤ w.re := (abs_le.mp (Complex.abs_re_le_norm w)).1
      linarith
    have hw_split : w = ξ j / z + (ξ j) ^ 2 / (z * (z - ξ j)) := by
      dsimp [w]
      have h1 := hzne
      have h2 := hsub_ne j
      field_simp
      ring
    have hterm1 : ((ξ j) ^ 2 / (z * (z - ξ j))).re ≤ 2 * R ^ 2 * (‖z‖ ^ 2)⁻¹ := by
      calc ((ξ j) ^ 2 / (z * (z - ξ j))).re
          ≤ ‖(ξ j) ^ 2 / (z * (z - ξ j))‖ := Complex.re_le_norm _
        _ = ‖ξ j‖ ^ 2 / (‖z‖ * ‖z - ξ j‖) := by rw [norm_div, norm_pow, norm_mul]
        _ ≤ R ^ 2 / (‖z‖ * (‖z‖ / 2)) := by
            gcongr
            exact hξle j
            exact hsub_ge j
        _ = 2 * R ^ 2 * (‖z‖ ^ 2)⁻¹ := by field_simp
    have hterm2 : ‖w‖ ^ 2 ≤ 4 * R ^ 2 * (‖z‖ ^ 2)⁻¹ := by
      dsimp [w]
      rw [norm_div, div_pow]
      calc ‖ξ j‖ ^ 2 / ‖z - ξ j‖ ^ 2
          ≤ R ^ 2 / (‖z‖ / 2) ^ 2 := by
            gcongr
            exact hξle j
            exact hsub_ge j
        _ = 4 * R ^ 2 * (‖z‖ ^ 2)⁻¹ := by field_simp; ring
    have hw_re : w.re = (ξ j / z).re + ((ξ j) ^ 2 / (z * (z - ξ j))).re := by
      rw [hw_split, Complex.add_re]
    rw [hfac, norm_mul, norm_inv]
    gcongr
    have h1 := norm_one_add_le hre
    linarith
  have hsum_re : ∑ j : Fin m, (ξ j / z).re = 0 := by
    have h1 : ∑ j : Fin m, (ξ j / z).re = (∑ j : Fin m, ξ j / z).re := by
      rw [Complex.re_sum]
    rw [h1, ← Finset.sum_div, hsum, zero_div, Complex.zero_re]
  have hupper : ∑ j : Fin m, ‖(z - ξ j)⁻¹‖ ≤
      (m : ℝ) * ‖z‖⁻¹ + 6 * (m : ℝ) * R ^ 2 * (‖z‖ ^ 3)⁻¹ := by
    calc ∑ j : Fin m, ‖(z - ξ j)⁻¹‖
        ≤ ∑ j : Fin m, ‖z‖⁻¹ * (1 + (ξ j / z).re + 6 * R ^ 2 * (‖z‖ ^ 2)⁻¹) :=
          Finset.sum_le_sum fun j _ => hupper_j j
      _ = ‖z‖⁻¹ * ∑ j : Fin m, (1 + (ξ j / z).re + 6 * R ^ 2 * (‖z‖ ^ 2)⁻¹) := by
          rw [← Finset.mul_sum]
      _ = ‖z‖⁻¹ * ((m : ℝ) + 0 + (m : ℝ) * (6 * R ^ 2 * (‖z‖ ^ 2)⁻¹)) := by
          simp [Finset.sum_add_distrib, hsum_re]
      _ = (m : ℝ) * ‖z‖⁻¹ + 6 * (m : ℝ) * R ^ 2 * (‖z‖ ^ 3)⁻¹ := by
          have hz0 : ‖z‖ ≠ 0 := hzpos.ne'
          field_simp
          ring
  have hident : ∑ j : Fin m, (z - ξ j)⁻¹ =
      (m : ℂ) * z⁻¹ + ∑ j : Fin m, (ξ j) ^ 2 / (z ^ 2 * (z - ξ j)) := by
    have hj : ∀ j : Fin m, (z - ξ j)⁻¹ = z⁻¹ + ξ j / z ^ 2 + (ξ j) ^ 2 / (z ^ 2 * (z - ξ j)) := by
      intro j
      have h1 := hzne
      have h2 := hsub_ne j
      field_simp
      ring
    simp_rw [hj, Finset.sum_add_distrib, ← Finset.sum_div, hsum, zero_div, add_zero]
    simp
  have herr : ‖∑ j : Fin m, (ξ j) ^ 2 / (z ^ 2 * (z - ξ j))‖ ≤
      2 * (m : ℝ) * R ^ 2 * (‖z‖ ^ 3)⁻¹ := by
    calc ‖∑ j : Fin m, (ξ j) ^ 2 / (z ^ 2 * (z - ξ j))‖
        ≤ ∑ j : Fin m, ‖(ξ j) ^ 2 / (z ^ 2 * (z - ξ j))‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin m, 2 * R ^ 2 * (‖z‖ ^ 3)⁻¹ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_div, norm_pow, norm_mul, norm_pow]
          calc ‖ξ j‖ ^ 2 / (‖z‖ ^ 2 * ‖z - ξ j‖)
              ≤ R ^ 2 / (‖z‖ ^ 2 * (‖z‖ / 2)) := by
                gcongr
                exact hξle j
                exact hsub_ge j
            _ = 2 * R ^ 2 * (‖z‖ ^ 3)⁻¹ := by
                have hz0 : ‖z‖ ≠ 0 := hzpos.ne'
                field_simp
      _ = 2 * (m : ℝ) * R ^ 2 * (‖z‖ ^ 3)⁻¹ := by
          simp
          ring
  have hlower : (m : ℝ) * ‖z‖⁻¹ - 2 * (m : ℝ) * R ^ 2 * (‖z‖ ^ 3)⁻¹ ≤
      ‖∑ j : Fin m, (z - ξ j)⁻¹‖ := by
    have htri : ‖(m : ℂ) * z⁻¹‖ - ‖∑ j : Fin m, (ξ j) ^ 2 / (z ^ 2 * (z - ξ j))‖ ≤
        ‖(m : ℂ) * z⁻¹ + ∑ j : Fin m, (ξ j) ^ 2 / (z ^ 2 * (z - ξ j))‖ := by
      have h := norm_add_le ((m : ℂ) * z⁻¹ + ∑ j : Fin m, (ξ j) ^ 2 / (z ^ 2 * (z - ξ j)))
        (-(∑ j : Fin m, (ξ j) ^ 2 / (z ^ 2 * (z - ξ j))))
      rw [add_neg_cancel_right, norm_neg] at h
      linarith
    rw [← hident, norm_mul, Complex.norm_natCast, norm_inv] at htri
    linarith
  linarith

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H4_R1_H2_R1.H3 := by
  intro n k _ hkn G hG hdG hcG ξ hξ ε hε
  have hsum : ∑ j : Fin (n - k), ξ j = 0 := sum_roots_eq_zero hkn hG hdG hcG hξ
  set R : ℝ := ∑ j : Fin (n - k), ‖ξ j‖
  have hR : 0 ≤ R := Finset.sum_nonneg fun j _ => norm_nonneg (ξ j)
  set T₀ : ℝ := max (3 * R + 1) (16 * ((n - k : ℕ) : ℝ) * R ^ 2 / ε + 1)
  refine ⟨T₀, fun T hT => ?_⟩
  have hT_R : 3 * R + 1 ≤ T := le_trans (le_max_left _ _) hT
  have hT_ε : 16 * ((n - k : ℕ) : ℝ) * R ^ 2 / ε + 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT_pos : 0 < T := by linarith
  let f : ℂ → ℝ := fun z => (∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖
  have hf_nonneg : ∀ z : ℂ, 0 ≤ f z := fun z => sub_nonneg.mpr (norm_sum_le _ _)
  have hint_sum : IntegrableOn (fun z : ℂ => ∑ j, ‖(z - ξ j)⁻¹‖)
      (Metric.closedBall (0 : ℂ) T) volume :=
    integrable_finsetSum Finset.univ fun j _ => integrableOn_inv_norm_sub_closedBall (ξ j) hT_pos
  have hmeas_V : Measurable (fun z : ℂ => ∑ j, (z - ξ j)⁻¹) :=
    Finset.measurable_sum Finset.univ fun j _ => (measurable_id.sub measurable_const).inv
  have hint_V : IntegrableOn (fun z : ℂ => ‖∑ j, (z - ξ j)⁻¹‖)
      (Metric.closedBall (0 : ℂ) T) volume := by
    refine hint_sum.mono' hmeas_V.norm.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_sum_le _ _
  have hint_f : IntegrableOn f (Metric.closedBall (0 : ℂ) T) volume :=
    hint_sum.sub hint_V
  have hball_int : ∫ z in Metric.closedBall (0 : ℂ) T, f z ≤
      2 * π * ((n - k : ℕ) : ℝ) * T - ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ := by
    have hsub_int : ∫ z in Metric.closedBall (0 : ℂ) T, f z =
        (∫ z in Metric.closedBall (0 : ℂ) T, ∑ j, ‖(z - ξ j)⁻¹‖) -
          ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ :=
      integral_sub hint_sum hint_V
    have hsum_int : ∫ z in Metric.closedBall (0 : ℂ) T, ∑ j, ‖(z - ξ j)⁻¹‖ =
        ∑ j, ∫ z in Metric.closedBall (0 : ℂ) T, ‖(z - ξ j)⁻¹‖ :=
      integral_finsetSum Finset.univ fun j _ => integrableOn_inv_norm_sub_closedBall (ξ j) hT_pos
    have hsum_le : ∑ j, ∫ z in Metric.closedBall (0 : ℂ) T, ‖(z - ξ j)⁻¹‖ ≤
        2 * π * ((n - k : ℕ) : ℝ) * T := by
      calc ∑ j, ∫ z in Metric.closedBall (0 : ℂ) T, ‖(z - ξ j)⁻¹‖
          ≤ ∑ _ : Fin (n - k), (2 * π * T) :=
            Finset.sum_le_sum fun j _ => integral_inv_norm_sub_closedBall_le (ξ j) hT_pos
        _ = 2 * π * ((n - k : ℕ) : ℝ) * T := by simp; ring
    linarith
  have hball_nonneg : 0 ≤ 2 * ((n - k : ℕ) : ℝ) * T -
      1 / π * ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ := by
    have h1 : 0 ≤ ∫ z in Metric.closedBall (0 : ℂ) T, f z := integral_nonneg hf_nonneg
    have h2 : 0 ≤ (1 / π) * (2 * π * ((n - k : ℕ) : ℝ) * T -
        ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) := by
      have hpi : 0 < 1 / π := one_div_pos.mpr Real.pi_pos
      nlinarith
    have h3 : (1 / π) * (2 * π * ((n - k : ℕ) : ℝ) * T -
        ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) =
        2 * ((n - k : ℕ) : ℝ) * T -
          1 / π * ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ := by
      have hpi : π ≠ 0 := Real.pi_ne_zero
      field_simp
    linarith
  have hball_lint : ENNReal.ofReal (1 / π) *
      ∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal (f z) ≤
      ENNReal.ofReal (2 * ((n - k : ℕ) : ℝ) * T -
        1 / π * ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_f (Filter.Eventually.of_forall hf_nonneg),
      ← ENNReal.ofReal_mul (one_div_nonneg.mpr Real.pi_pos.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hpi_pos : 0 < 1 / π := one_div_pos.mpr Real.pi_pos
    have hmul : 1 / π * (2 * π * ((n - k : ℕ) : ℝ) * T -
        ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) =
        2 * ((n - k : ℕ) : ℝ) * T -
          1 / π * ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ := by
      field_simp
    nlinarith
  have htail_lint : ENNReal.ofReal (1 / π) *
      ∫⁻ z in (Metric.closedBall (0 : ℂ) T)ᶜ, ENNReal.ofReal (f z) ≤ ENNReal.ofReal ε := by
    have hle1 : ∫⁻ z in (Metric.closedBall (0 : ℂ) T)ᶜ, ENNReal.ofReal (f z) ≤
        ∫⁻ z in (Metric.closedBall (0 : ℂ) T)ᶜ,
          ENNReal.ofReal (8 * ((n - k : ℕ) : ℝ) * R ^ 2) * ENNReal.ofReal ((‖z‖ ^ 3)⁻¹) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with z hz
      have hgt : T < ‖z‖ := by
        have hnot : ¬ ‖z‖ ≤ T := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        exact lt_of_not_ge hnot
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (tail_pointwise_bound hsum (by linarith))
    have hle2 : ∫⁻ z in (Metric.closedBall (0 : ℂ) T)ᶜ,
          ENNReal.ofReal (8 * ((n - k : ℕ) : ℝ) * R ^ 2) * ENNReal.ofReal ((‖z‖ ^ 3)⁻¹) =
        ENNReal.ofReal (8 * ((n - k : ℕ) : ℝ) * R ^ 2) * ENNReal.ofReal (2 * π / T) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_inv_norm_cube_compl hT_pos]
    calc ENNReal.ofReal (1 / π) *
            ∫⁻ z in (Metric.closedBall (0 : ℂ) T)ᶜ, ENNReal.ofReal (f z)
        ≤ ENNReal.ofReal (1 / π) *
            (ENNReal.ofReal (8 * ((n - k : ℕ) : ℝ) * R ^ 2) * ENNReal.ofReal (2 * π / T)) := by
          gcongr
          exact hle1.trans_eq hle2
      _ = ENNReal.ofReal (16 * ((n - k : ℕ) : ℝ) * R ^ 2 / T) := by
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (one_div_nonneg.mpr Real.pi_pos.le)]
          congr 1
          have hpi : π ≠ 0 := Real.pi_ne_zero
          field_simp
          ring
      _ ≤ ENNReal.ofReal ε := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_le_iff₀ hT_pos]
          have h1 : 16 * ((n - k : ℕ) : ℝ) * R ^ 2 / ε ≤ T := by linarith
          have h2 := (div_le_iff₀ hε).mp h1
          linarith
  change ENNReal.ofReal (1 / π) * ∫⁻ z : ℂ, ENNReal.ofReal (f z) ≤ _
  have hsplit : ∫⁻ z : ℂ, ENNReal.ofReal (f z) =
      (∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal (f z)) +
        ∫⁻ z in (Metric.closedBall (0 : ℂ) T)ᶜ, ENNReal.ofReal (f z) :=
    (lintegral_add_compl (fun z => ENNReal.ofReal (f z)) measurableSet_closedBall).symm
  rw [hsplit, mul_add, ENNReal.ofReal_add hball_nonneg hε.le]
  exact add_le_add hball_lint htail_lint
