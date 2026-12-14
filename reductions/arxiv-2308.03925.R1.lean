import OMAStatements.S_arxiv_2308_03925
import Mathlib

-- Reduction arxiv-2308.03925.R1 of Extremal lattices and unrestricted sphere packings in dimension 48
-- Credit: @minimumnz

namespace OMA.R_arxiv_2308_03925_R1

open Filter MeasureTheory
open scoped Pointwise
open OMA.S_arxiv_2308_03925 (Ambient packingDensity IsExtremal)

private def cubeSet (t : ℝ) : Set Ambient :=
  {x | ∀ i : Fin 48, |x i| ≤ t / 2}

private def packedSet (X : Set Ambient) (r : ℝ) : Set Ambient :=
  ⋃ x ∈ X, Metric.closedBall x r

private noncomputable def densityRatio (X : Set Ambient) (r t : ℝ) : ℝ :=
  volume.real (packedSet X r ∩ cubeSet t) / volume.real (cubeSet t)

private lemma packingDensity_eq (X : Set Ambient) (r : ℝ) :
    packingDensity X r = Filter.limsup (densityRatio X r) atTop :=
  rfl

/-!
Layer 1: Ambient dimension, Euclidean norm vs L-infinity cube geometry, and Haar scaling.
-/

private lemma finrank_ambient : Module.finrank ℝ Ambient = 48 := by
  simp [Ambient]

private lemma coord_abs_le_norm (x : Ambient) (i : Fin 48) :
    |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le (p := 2) x i

private lemma norm_le_sum_coords (x : Ambient) :
    ‖x‖ ≤ ∑ i : Fin 48, |x i| := by
  rw [EuclideanSpace.norm_eq]
  have h0 : 0 ≤ ∑ i : Fin 48, |x i| :=
    Finset.sum_nonneg (fun i _ => abs_nonneg (x i))
  rw [← Real.sqrt_sq h0]
  refine Real.sqrt_le_sqrt ?_
  have hsq : (∑ i : Fin 48, |x i|) ^ 2 =
      ∑ i : Fin 48, ∑ j : Fin 48, |x i| * |x j| := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum]
  rw [hsq]
  have hdiag : ∑ i : Fin 48, ‖x i‖ ^ 2 =
      ∑ i : Fin 48, ∑ j : Fin 48, (if j = i then |x i| * |x j| else 0) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    simp [Real.norm_eq_abs, sq]
  rw [hdiag]
  refine Finset.sum_le_sum ?_
  intro i _
  refine Finset.sum_le_sum ?_
  intro j _
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (abs_nonneg _) (abs_nonneg _)

private lemma ball_half_subset_unitCube :
    Metric.ball (0 : Ambient) (1 / 2) ⊆ cubeSet 1 := by
  intro x hx i
  have hnorm : ‖x‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  exact le_of_lt (lt_of_le_of_lt (coord_abs_le_norm x i) hnorm)

private lemma cubeSet_subset_ball (t : ℝ) (_ht : 0 ≤ t) :
    cubeSet t ⊆ Metric.ball (0 : Ambient) (24 * t + 1) := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  have hsum : ∑ i : Fin 48, |x i| ≤ ∑ _i : Fin 48, (t / 2) :=
    Finset.sum_le_sum (fun i _ => hx i)
  have hval : (∑ _i : Fin 48, (t / 2)) = 24 * t := by
    simp
    ring
  have hle := le_trans (norm_le_sum_coords x) (hval ▸ hsum)
  linarith

private lemma volume_cubeSet_ne_top (t : ℝ) :
    volume (cubeSet t) ≠ ⊤ := by
  by_cases ht : 0 ≤ t
  · exact ne_of_lt (lt_of_le_of_lt (measure_mono (cubeSet_subset_ball t ht)) measure_ball_lt_top)
  · have hempty : cubeSet t = ∅ := by
      ext x
      simp only [cubeSet, Set.mem_empty_iff_false, iff_false]
      intro hall
      have h0 : |x 0| ≤ t / 2 := hall 0
      have habs : 0 ≤ |x 0| := abs_nonneg _
      linarith
    simp [hempty]

private lemma volume_closedBall_ne_top (x : Ambient) (R : ℝ) :
    volume (Metric.closedBall x R) ≠ ⊤ :=
  ne_of_lt (lt_of_le_of_lt (measure_mono (Metric.closedBall_subset_ball (lt_add_one R)))
    measure_ball_lt_top)

private lemma cubeSet_eq_smul_unitCube {t : ℝ} (ht : 0 < t) :
    cubeSet t = t • cubeSet 1 := by
  ext x
  constructor
  · intro hx
    refine ⟨t⁻¹ • x, ?_, smul_inv_smul₀ (ne_of_gt ht) x⟩
    intro i
    have hxi : |(t⁻¹ • x) i| = t⁻¹ * |x i| := by
      change |t⁻¹ * x i| = t⁻¹ * |x i|
      rw [abs_mul, abs_of_pos (inv_pos.mpr ht)]
    rw [hxi]
    have h1 := mul_le_mul_of_nonneg_left (hx i) (le_of_lt (inv_pos.mpr ht))
    have h2 : t⁻¹ * (t / 2) = 1 / 2 := by
      field_simp [ne_of_gt ht]
    linarith
  · rintro ⟨y, hy, rfl⟩ i
    have hyi : |(t • y) i| = t * |y i| := by
      change |t * y i| = t * |y i|
      rw [abs_mul, abs_of_pos ht]
    rw [hyi]
    have h1 := mul_le_mul_of_nonneg_left (hy i) (le_of_lt ht)
    linarith

private lemma volume_real_unitCube_pos :
    0 < volume.real (cubeSet 1) := by
  have hball_ne_zero : volume (Metric.ball (0 : Ambient) (1 / 2)) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have hcube_ne_zero : volume (cubeSet 1) ≠ 0 :=
    fun h0 => hball_ne_zero (measure_mono_null ball_half_subset_unitCube h0)
  rw [measureReal_def]
  exact ENNReal.toReal_pos hcube_ne_zero (volume_cubeSet_ne_top 1)

private lemma volume_real_smul (c : ℝ) (hc : 0 ≤ c) (S : Set Ambient) :
    volume.real (c • S) = c ^ (Module.finrank ℝ Ambient) * volume.real S := by
  simp only [measureReal_def, Measure.addHaar_smul]
  rw [abs_of_nonneg (pow_nonneg hc _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hc _)]

private lemma volume_real_cubeSet {t : ℝ} (ht : 0 < t) :
    volume.real (cubeSet t) = t ^ (Module.finrank ℝ Ambient) * volume.real (cubeSet 1) := by
  rw [cubeSet_eq_smul_unitCube ht, volume_real_smul t (le_of_lt ht)]

private lemma volume_real_ball_eq_closedBall (x : Ambient) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) = volume.real (Metric.closedBall (0 : Ambient) r) := by
  simp only [measureReal_def, Measure.addHaar_ball volume x hr,
    Measure.addHaar_closedBall volume (0 : Ambient) hr]

private lemma volume_real_closedBall_translate (x : Ambient) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) = volume.real (Metric.closedBall (0 : Ambient) r) := by
  simp only [measureReal_def, Measure.addHaar_closedBall volume x hr,
    Measure.addHaar_closedBall volume (0 : Ambient) hr]

private lemma volume_real_closedBall_ratio {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R) :
    volume.real (Metric.closedBall (0 : Ambient) r) =
      (r / R) ^ (Module.finrank ℝ Ambient) * volume.real (Metric.ball (0 : Ambient) R) := by
  simp only [measureReal_def, Measure.addHaar_closedBall volume (0 : Ambient) hr,
    Measure.addHaar_ball volume (0 : Ambient) (le_of_lt hR)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr _),
      ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hR) _)]
  have hRd : R ^ (Module.finrank ℝ Ambient) ≠ 0 := pow_ne_zero _ (ne_of_gt hR)
  rw [div_pow]
  field_simp [hRd]

/-!
Layer 2: Exact dilation invariance of packingDensity, local finiteness of 2R-separated center
sets, bounded/finite packing vanishing, and unconditional (r / R)^48 separation upper bound.
-/

private lemma limsup_le_of_eventually_le {u v : ℝ → ℝ} {a : ℝ}
    (h0 : ∀ᶠ t in atTop, 0 ≤ u t)
    (huv : ∀ᶠ t in atTop, u t ≤ v t)
    (hv : Filter.Tendsto v atTop (nhds a)) :
    Filter.limsup u atTop ≤ a := by
  refine le_of_forall_pos_lt_add ?_
  intro ε hε
  have hva : ∀ᶠ t in atTop, v t ≤ a + ε / 2 :=
    hv.eventually (ge_mem_nhds (by linarith))
  have hua : ∀ᶠ t in atTop, u t ≤ a + ε / 2 :=
    (huv.and hva).mono (fun _ ht => le_trans ht.1 ht.2)
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop u :=
    ⟨0, fun b hb => by
      rcases (h0.and hb).exists with ⟨t, ht0, htb⟩
      exact le_trans ht0 htb⟩
  have hle : Filter.limsup u atTop ≤ a + ε / 2 :=
    Filter.limsup_le_of_le hcob hua
  linarith

private lemma densityRatio_nonneg (X : Set Ambient) (r t : ℝ) :
    0 ≤ densityRatio X r t :=
  div_nonneg measureReal_nonneg measureReal_nonneg

private lemma map_mul_left_atTop {c : ℝ} (hc : 0 < c) :
    Filter.map (fun t : ℝ => c * t) atTop = atTop := by
  rw [Filter.ext_iff]
  intro S
  rw [Filter.mem_map, Filter.mem_atTop_sets, Filter.mem_atTop_sets]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨c * a, fun s hs => ?_⟩
    have hdiv : a ≤ s / c := (le_div_iff₀ hc).mpr (by linarith)
    have hmem : s / c ∈ (fun t : ℝ => c * t) ⁻¹' S := ha (s / c) hdiv
    simp only [Set.mem_preimage] at hmem
    have hcs : c * (s / c) = s := mul_div_cancel₀ s (ne_of_gt hc)
    rwa [hcs] at hmem
  · rintro ⟨b, hb⟩
    refine ⟨b / c, fun t ht => ?_⟩
    simp only [Set.mem_preimage]
    refine hb (c * t) ?_
    have hcb : c * (b / c) = b := mul_div_cancel₀ b (ne_of_gt hc)
    nlinarith [mul_le_mul_of_nonneg_left ht (le_of_lt hc)]

lemma packingDensity_smul (X : Set Ambient) {r c : ℝ} (hc : 0 < c) :
    packingDensity (c • X) (c * r) = packingDensity X r := by
  have hev : ∀ᶠ t : ℝ in atTop,
      densityRatio (c • X) (c * r) (c * t) = densityRatio X r t := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have hct : 0 < c * t := mul_pos hc ht
    have hcube : cubeSet (c * t) = c • cubeSet t := by
      rw [cubeSet_eq_smul_unitCube hct, cubeSet_eq_smul_unitCube ht, smul_smul]
    have hpack : packedSet (c • X) (c * r) = c • packedSet X r := by
      ext y
      simp only [packedSet, Set.mem_iUnion, Metric.mem_closedBall, Set.mem_smul_set]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
        refine ⟨c⁻¹ • y, ⟨x, hx, ?_⟩, smul_inv_smul₀ (ne_of_gt hc) y⟩
        have hdiff : c⁻¹ • y - x = c⁻¹ • (y - c • x) := by
          rw [smul_sub, inv_smul_smul₀ (ne_of_gt hc)]
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
        have hy' : ‖y - c • x‖ ≤ c * r := by rwa [← dist_eq_norm]
        exact (inv_mul_le_iff₀ hc).mpr hy'
      · rintro ⟨z, ⟨x, hx, hzx⟩, rfl⟩
        refine ⟨c • x, ⟨x, hx, rfl⟩, ?_⟩
        rw [dist_eq_norm, ← smul_sub c z x, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
        have hzx' : ‖z - x‖ ≤ r := by rwa [← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left hzx' (le_of_lt hc)
    have hinter : (c • packedSet X r) ∩ (c • cubeSet t) =
        c • (packedSet X r ∩ cubeSet t) :=
      (Set.smul_set_inter₀ (ne_of_gt hc)).symm
    unfold densityRatio
    rw [hpack, hcube, hinter,
        volume_real_smul c (le_of_lt hc), volume_real_smul c (le_of_lt hc)]
    have hcd : c ^ (Module.finrank ℝ Ambient) ≠ 0 := pow_ne_zero _ (ne_of_gt hc)
    exact mul_div_mul_left _ _ hcd
  have hcomp : Filter.limsup (fun t : ℝ => densityRatio (c • X) (c * r) (c * t)) atTop =
      packingDensity (c • X) (c * r) := by
    rw [packingDensity_eq]
    unfold Filter.limsup
    change Filter.limsSup
      (Filter.map ((densityRatio (c • X) (c * r)) ∘ (fun t : ℝ => c * t)) atTop) = _
    rw [← Filter.map_map, map_mul_left_atTop hc]
  rw [← hcomp, packingDensity_eq X r]
  exact Filter.limsup_congr hev

lemma finite_inter_closedBall_of_pairwise_sep {X : Set Ambient} {R : ℝ} (hR : 0 < R)
    (hsep : X.Pairwise (fun x y => 2 * R ≤ dist x y)) (K : ℝ) :
    (X ∩ Metric.closedBall (0 : Ambient) K).Finite := by
  let S := X ∩ Metric.closedBall (0 : Ambient) K
  have hS_sep : S.Pairwise (fun x y => 2 * R ≤ dist x y) :=
    hsep.mono Set.inter_subset_left
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro z hz
    by_cases hex : ∃ x ∈ S, dist x z < R
    · rcases hex with ⟨x, hxS, hxz⟩
      have hzx_ne : z ≠ x := fun h => hz (h ▸ hxS)
      have hdist_pos : 0 < dist z x := dist_pos.mpr hzx_ne
      refine ⟨min R (dist z x), lt_min hR hdist_pos, ?_⟩
      intro w hw hwS
      rw [Metric.mem_ball] at hw
      have hwR : dist w z < R := lt_of_lt_of_le (by simpa [dist_comm] using hw) (min_le_left _ _)
      have hwx_eq : w = x := by
        by_contra hne
        have h2R := hS_sep hwS hxS hne
        have htri := dist_triangle w z x
        rw [dist_comm z x] at htri
        linarith
      rw [hwx_eq, dist_comm] at hw
      have hlt : dist z x < dist z x := lt_of_lt_of_le hw (min_le_right _ _)
      exact lt_irrefl _ hlt
    · refine ⟨R, hR, ?_⟩
      intro w hw hwS
      rw [Metric.mem_ball] at hw
      exact hex ⟨w, hwS, hw⟩
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : Ambient) K).of_isClosed_subset hS_closed Set.inter_subset_right
  have hopen : ∀ x : S, IsOpen ({x} : Set S) := by
    rintro ⟨x, hxS⟩
    refine ⟨Metric.ball x (2 * R), Metric.isOpen_ball, ?_⟩
    ext ⟨y, hyS⟩
    simp only [Set.mem_preimage, Metric.mem_ball, Set.mem_singleton_iff, Subtype.mk.injEq]
    constructor
    · intro hlt
      by_contra hne
      have hge := hS_sep hyS hxS hne
      linarith
    · rintro rfl
      simp [hR]
  have hcomp_univ : IsCompact (Set.univ : Set S) :=
    isCompact_iff_isCompact_univ.mp hS_compact
  rcases hcomp_univ.elim_finite_subcover (fun x : S => ({x} : Set S)) hopen
      (fun x _ => Set.mem_iUnion.mpr ⟨x, rfl⟩) with ⟨t, ht⟩
  have hfin_S : Finite S := by
    refine Finite.of_surjective (fun i : t => i.1) ?_
    intro x
    have hx : x ∈ ⋃ i ∈ t, ({i} : Set S) := ht (Set.mem_univ x)
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hx
    rcases hx with ⟨j, hjt, hxj⟩
    exact ⟨⟨j, hjt⟩, hxj.symm⟩
  exact Set.toFinite S

lemma packingDensity_eq_zero_of_isBounded {X : Set Ambient} (hb : Bornology.IsBounded X)
    {r : ℝ} (hr : 0 < r) :
    packingDensity X r = 0 := by
  rcases hb.subset_closedBall (0 : Ambient) with ⟨K, hK⟩
  let K' : ℝ := max K 0 + r
  have hK'_pos : 0 < K' := by positivity
  have hpack_sub : packedSet X r ⊆ Metric.closedBall (0 : Ambient) K' := by
    intro z hz
    simp only [packedSet, Set.mem_iUnion, Metric.mem_closedBall] at hz ⊢
    rcases hz with ⟨x, hxX, hzx⟩
    have hxK : dist x 0 ≤ K := Metric.mem_closedBall.mp (hK hxX)
    have htri := dist_triangle z x 0
    have hmax : K ≤ max K 0 := le_max_left K 0
    dsimp only [K']
    linarith
  have hd_ne : Module.finrank ℝ Ambient ≠ 0 := by rw [finrank_ambient]; norm_num
  have hupper : ∀ᶠ t : ℝ in atTop,
      densityRatio X r t ≤
        (volume.real (Metric.closedBall (0 : Ambient) K') / volume.real (cubeSet 1)) *
          (1 / t) ^ (Module.finrank ℝ Ambient) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    unfold densityRatio
    rw [volume_real_cubeSet ht]
    have hnum : volume.real (packedSet X r ∩ cubeSet t) ≤
        volume.real (Metric.closedBall (0 : Ambient) K') :=
      measureReal_mono (Set.inter_subset_left.trans hpack_sub) (volume_closedBall_ne_top 0 K')
    have hden_pos : 0 < t ^ (Module.finrank ℝ Ambient) * volume.real (cubeSet 1) :=
      mul_pos (pow_pos ht _) volume_real_unitCube_pos
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
    refine le_trans hdiv ?_
    rw [one_div, inv_pow]
    have h_eq : volume.real (Metric.closedBall (0 : Ambient) K') /
          (t ^ (Module.finrank ℝ Ambient) * volume.real (cubeSet 1)) =
        (volume.real (Metric.closedBall (0 : Ambient) K') / volume.real (cubeSet 1)) *
          (t ^ (Module.finrank ℝ Ambient))⁻¹ := by
      field_simp [ne_of_gt (pow_pos ht (Module.finrank ℝ Ambient)),
        ne_of_gt volume_real_unitCube_pos]
    rw [h_eq]
  have htend : Filter.Tendsto
      (fun t : ℝ => (volume.real (Metric.closedBall (0 : Ambient) K') / volume.real (cubeSet 1)) *
        (1 / t) ^ (Module.finrank ℝ Ambient)) atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ => (1 / t : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hd_pow : Filter.Tendsto (fun t : ℝ => (1 / t : ℝ) ^ (Module.finrank ℝ Ambient))
        atTop (nhds 0) := by
      simpa [zero_pow hd_ne] using h1.pow (Module.finrank ℝ Ambient)
    simpa using tendsto_const_nhds.mul hd_pow
  have hle0 : packingDensity X r ≤ 0 :=
    limsup_le_of_eventually_le
      (Filter.Eventually.of_forall (densityRatio_nonneg X r)) hupper htend
  have hge0 : 0 ≤ packingDensity X r := by
    rw [packingDensity_eq]
    refine Filter.le_limsup_of_frequently_le
      (Filter.Eventually.frequently (Filter.Eventually.of_forall (densityRatio_nonneg X r))) ?_
    refine ⟨1, ?_⟩
    rw [Filter.eventually_map]
    filter_upwards [hupper, htend.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with t h1 h2
    exact le_trans h1 h2
  linarith

private lemma div_mul_cancel_mid {A B U W : ℝ} (hB : B ≠ 0) :
    A * (U * W) = A * (U / B) * (B * W) := by
  field_simp [hB]

private lemma mul_div_mul_cancel_mid {A B V W : ℝ} (hB : B ≠ 0) :
    (A / B) * V * (B * W) = A * W * V := by
  field_simp [hB]

lemma packingDensity_le_div_pow_of_pairwise_sep {X : Set Ambient} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R)
    (hsep : X.Pairwise (fun x y => 2 * R ≤ dist x y)) :
    packingDensity X r ≤ (r / R) ^ 48 := by
  rw [← finrank_ambient]
  let d := Module.finrank ℝ Ambient
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  have hupper : ∀ᶠ t : ℝ in atTop,
      densityRatio X r t ≤ (r / R) ^ d * ((t + 2 * r + 2 * R) / t) ^ d := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    let Xt : Set Ambient := {x ∈ X | (Metric.closedBall x r ∩ cubeSet t).Nonempty}
    have hXt_sub : Xt ⊆ X ∩ Metric.closedBall (0 : Ambient) (24 * t + 1 + r) := by
      intro x ⟨hxX, ⟨z, hzx, hzc⟩⟩
      refine ⟨hxX, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hz_norm : ‖z‖ < 24 * t + 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using cubeSet_subset_ball t (le_of_lt ht) hzc
      have hxz : ‖x - z‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hzx
      have htri := norm_add_le (x - z) z
      simp only [sub_add_cancel] at htri
      linarith
    have hXt_fin : Xt.Finite :=
      (finite_inter_closedBall_of_pairwise_sep hR hsep (24 * t + 1 + r)).subset hXt_sub
    let F : Finset Ambient := hXt_fin.toFinset
    have hcov : packedSet X r ∩ cubeSet t ⊆ ⋃ x ∈ F, Metric.closedBall x r := by
      intro z ⟨hzp, hzc⟩
      simp only [packedSet, Set.mem_iUnion] at hzp
      rcases hzp with ⟨x, hxX, hzx⟩
      have hxF : x ∈ F := hXt_fin.mem_toFinset.mpr ⟨hxX, ⟨z, hzx, hzc⟩⟩
      exact Set.mem_biUnion hxF hzx
    have hnum_le : volume.real (packedSet X r ∩ cubeSet t) ≤
        (F.card : ℝ) * volume.real (Metric.closedBall (0 : Ambient) r) := by
      have h1 : volume.real (packedSet X r ∩ cubeSet t) ≤
          volume.real (⋃ x ∈ F, Metric.closedBall x r) := by
        refine measureReal_mono hcov ?_
        refine ne_of_lt (lt_of_le_of_lt (measure_biUnion_finset_le F _) ?_)
        exact ENNReal.sum_lt_top.mpr
          (fun x _ => lt_top_iff_ne_top.mpr (volume_closedBall_ne_top x r))
      refine le_trans h1 ?_
      refine le_trans (measureReal_biUnion_finset_le F (fun x => Metric.closedBall x r)) ?_
      have hconst : ∀ x ∈ F,
          volume.real (Metric.closedBall x r) =
            volume.real (Metric.closedBall (0 : Ambient) r) :=
        fun x _ => volume_real_closedBall_translate x (le_of_lt hr)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hballs_disj : (F : Set Ambient).PairwiseDisjoint (fun x => Metric.ball x R) := by
      intro x hx y hy hxy
      rw [Function.onFun, Set.disjoint_left]
      intro z hzx hzy
      rw [Metric.mem_ball] at hzx hzy
      have hxX : x ∈ X := (hXt_fin.mem_toFinset.mp hx).1
      have hyX : y ∈ X := (hXt_fin.mem_toFinset.mp hy).1
      have h2R := hsep hxX hyX hxy
      have htri := dist_triangle x z y
      rw [dist_comm z x] at hzx
      linarith
    have hballs_sub : (⋃ x ∈ F, Metric.ball x R) ⊆ cubeSet (t + 2 * r + 2 * R) := by
      intro w hw
      simp only [Set.mem_iUnion] at hw
      rcases hw with ⟨x, hxF, hwx⟩
      rcases (hXt_fin.mem_toFinset.mp hxF).2 with ⟨z, hzx, hzc⟩
      intro i
      have hzi : |z i| ≤ t / 2 := hzc i
      have hxzi : |x i - z i| ≤ r := by
        have h1 : |(x - z) i| ≤ ‖x - z‖ := coord_abs_le_norm (x - z) i
        have h2 : ‖x - z‖ ≤ r := by
          simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hzx
        simpa using le_trans h1 h2
      have hwxi : |w i - x i| ≤ R := by
        have h1 : |(w - x) i| ≤ ‖w - x‖ := coord_abs_le_norm (w - x) i
        have h2 : ‖w - x‖ ≤ R :=
          le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hwx)
        simpa using le_trans h1 h2
      have htri : |w i| ≤ |z i| + |x i - z i| + |w i - x i| := by
        have h_eq : w i = z i + (x i - z i) + (w i - x i) := by ring
        conv_lhs => rw [h_eq]
        exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    have hcard_bound :
        (F.card : ℝ) * volume.real (Metric.ball (0 : Ambient) R) ≤
          (t + 2 * r + 2 * R) ^ d * volume.real (cubeSet 1) := by
      have hdisj_sum : volume.real (⋃ x ∈ F, Metric.ball x R) =
          ∑ x ∈ F, volume.real (Metric.ball x R) :=
        measureReal_biUnion_finset hballs_disj (fun _ _ => Metric.isOpen_ball.measurableSet)
          (fun _ _ => ne_of_lt measure_ball_lt_top)
      have hconst_R : ∀ x ∈ F,
          volume.real (Metric.ball x R) = volume.real (Metric.ball (0 : Ambient) R) := by
        intro x _
        rw [volume_real_ball_eq_closedBall x (le_of_lt hR),
            volume_real_ball_eq_closedBall (0 : Ambient) (le_of_lt hR)]
      rw [Finset.sum_congr rfl hconst_R, Finset.sum_const, nsmul_eq_mul] at hdisj_sum
      rw [← hdisj_sum, ← volume_real_cubeSet (by positivity : 0 < t + 2 * r + 2 * R)]
      exact measureReal_mono hballs_sub (volume_cubeSet_ne_top _)
    unfold densityRatio
    rw [volume_real_cubeSet ht]
    have hden_pos : 0 < t ^ d * volume.real (cubeSet 1) :=
      mul_pos (pow_pos ht d) volume_real_unitCube_pos
    refine (div_le_iff₀ hden_pos).mpr ?_
    rw [volume_real_closedBall_ratio (le_of_lt hr) hR] at hnum_le
    have hnum_le2 : volume.real (packedSet X r ∩ cubeSet t) ≤
        (r / R) ^ d * ((t + 2 * r + 2 * R) ^ d * volume.real (cubeSet 1)) := by
      have h1 : (F.card : ℝ) * ((r / R) ^ d * volume.real (Metric.ball (0 : Ambient) R)) =
          (r / R) ^ d * ((F.card : ℝ) * volume.real (Metric.ball (0 : Ambient) R)) := by ring
      rw [h1] at hnum_le
      exact le_trans hnum_le
        (mul_le_mul_of_nonneg_left hcard_bound
          (pow_nonneg (div_nonneg (le_of_lt hr) (le_of_lt hR)) d))
    refine le_trans hnum_le2 (le_of_eq ?_)
    rw [div_pow (t + 2 * r + 2 * R) t d]
    exact div_mul_cancel_mid (ne_of_gt (pow_pos ht d))
  have htend : Filter.Tendsto
      (fun t : ℝ => (r / R) ^ d * ((t + 2 * r + 2 * R) / t) ^ d)
      atTop (nhds ((r / R) ^ d)) := by
    have h1 : Filter.Tendsto (fun t : ℝ => 1 + (2 * r + 2 * R) / t) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    have h1_congr : Filter.Tendsto (fun t : ℝ => (t + 2 * r + 2 * R) / t) atTop (nhds 1) := by
      have heq : (fun t : ℝ => 1 + (2 * r + 2 * R) / t) =ᶠ[atTop]
          (fun t : ℝ => (t + 2 * r + 2 * R) / t) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp [ne_of_gt ht]
        ring
      simpa using h1.congr' heq
    have hd_pow : Filter.Tendsto (fun t : ℝ => ((t + 2 * r + 2 * R) / t) ^ d) atTop (nhds 1) := by
      simpa [one_pow d] using h1_congr.pow d
    simpa using tendsto_const_nhds.mul hd_pow
  exact limsup_le_of_eventually_le
    (Filter.Eventually.of_forall (densityRatio_nonneg X r)) hupper htend

lemma packingDensity_le_one {X : Set Ambient} {r : ℝ} (hr : 0 < r)
    (hsep : X.Pairwise (fun x y => 2 * r ≤ dist x y)) :
    packingDensity X r ≤ 1 := by
  have h := packingDensity_le_div_pow_of_pairwise_sep hr le_rfl hsep
  rwa [div_self (ne_of_gt hr), one_pow] at h

/-!
Layer 3: Unconditional 48D extremal lattice geometry, avoidance of Goncalves-Vedana's forbidden
shell (sqrt(8), sqrt(10)), and exact asymptotic evaluation
  packingDensity L (sqrt(6) / 2) = volume.real (Metric.closedBall 0 (sqrt(6) / 2)).
-/

lemma extremal_is_packing (L : Submodule ℤ Ambient) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : IsExtremal L) :
    (L : Set Ambient).Pairwise (fun x y => 2 * (Real.sqrt 6 / 2) ≤ dist x y) := by
  intro x hx y hy hxy
  have hsub_mem : x - y ∈ L := L.sub_mem hx hy
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hge6 : (6 : ℝ) ≤ ‖x - y‖ ^ 2 := hL.2.2.2 ⟨x - y, hsub_mem, hsub_ne, rfl⟩
  have h_lhs : 2 * (Real.sqrt 6 / 2) = Real.sqrt 6 := by ring
  rw [h_lhs, dist_eq_norm]
  rw [← Real.sqrt_sq (norm_nonneg (x - y))]
  exact Real.sqrt_le_sqrt hge6

lemma extremal_avoids_forbidden_shell (L : Submodule ℤ Ambient)
    [DiscreteTopology L] [IsZLattice ℝ L] (hL : IsExtremal L) :
    ∀ x ∈ (L : Set Ambient), ∀ y ∈ (L : Set Ambient),
      ¬ (Real.sqrt 8 < dist x y ∧ dist x y < Real.sqrt 10) := by
  intro x hx y hy ⟨hgt8, hlt10⟩
  rcases hL.2.1 (x - y) (L.sub_mem hx hy) with ⟨m, hm⟩
  rw [dist_eq_norm] at hgt8 hlt10
  have h8 : (8 : ℝ) < ‖x - y‖ ^ 2 := by
    have hsq := mul_lt_mul'' hgt8 hgt8 (Real.sqrt_nonneg 8) (Real.sqrt_nonneg 8)
    simpa [← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)] using hsq
  have h10 : ‖x - y‖ ^ 2 < 10 := by
    have hsq := mul_lt_mul'' hlt10 hlt10 (norm_nonneg _) (norm_nonneg _)
    simpa [← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)] using hsq
  rw [hm] at h8 h10
  have hm_gt : (4 : ℝ) < (m : ℝ) := by linarith
  have hm_lt : (m : ℝ) < (5 : ℝ) := by linarith
  have h4 : (4 : ℤ) < m := by exact_mod_cast hm_gt
  have h5 : m < (5 : ℤ) := by exact_mod_cast hm_lt
  omega

lemma extremal_tendsto_ball_volume (L : Submodule ℤ Ambient)
    [DiscreteTopology L] [IsZLattice ℝ L] (hL : IsExtremal L) :
    Filter.Tendsto (densityRatio (L : Set Ambient) (Real.sqrt 6 / 2)) atTop
      (nhds (volume.real (Metric.closedBall (0 : Ambient) (Real.sqrt 6 / 2)))) := by
  let r₀ : ℝ := Real.sqrt 6 / 2
  have hr₀_pos : 0 < r₀ := by positivity
  let V₀ : ℝ := volume.real (Metric.closedBall (0 : Ambient) r₀)
  have hV₀_nonneg : 0 ≤ V₀ := measureReal_nonneg
  have hfree : Module.Free ℤ L := ZLattice.module_free ℝ L
  have hfin : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let bZ := Module.Free.chooseBasis ℤ L
  let bR := Module.Basis.ofZLatticeBasis ℝ L bZ
  let P : Set Ambient := ZSpan.fundamentalDomain bR
  have hP_meas : MeasurableSet P := ZSpan.fundamentalDomain_measurableSet bR
  have hP_fund : IsAddFundamentalDomain L P volume :=
    ZLattice.isAddFundamentalDomain bZ volume
  have hP_vol : volume.real P = 1 := by
    rw [← ZLattice.covolume_eq_measure_fundamentalDomain L volume hP_fund, hL.1]
  have hP_fin_vol : volume P ≠ ⊤ := by
    rcases (ZSpan.fundamentalDomain_isBounded bR).subset_closedBall (0 : Ambient) with ⟨Dp, hDp⟩
    exact ne_of_lt (lt_of_le_of_lt (measure_mono hDp)
      (lt_top_iff_ne_top.mpr (volume_closedBall_ne_top 0 Dp)))
  rcases (ZSpan.fundamentalDomain_isBounded bR).subset_closedBall (0 : Ambient) with ⟨Dp, hDp⟩
  let D : ℝ := max Dp 0 + 1
  have hD_pos : 0 < D := by positivity
  have hP_coord : ∀ z ∈ P, ∀ i : Fin 48, |z i| ≤ D := by
    intro z hz i
    have h1 : |z i| ≤ ‖z‖ := coord_abs_le_norm z i
    have h2 : ‖z‖ ≤ Dp := by simpa [Metric.mem_closedBall, dist_zero_right] using hDp hz
    have h3 : Dp ≤ max Dp 0 := le_max_left Dp 0
    dsimp only [D]
    linarith
  have hspan_eq : Submodule.span ℤ (Set.range bR) = L :=
    Module.Basis.ofZLatticeBasis_span ℝ L bZ
  have hP_part_cover : ∀ x : Ambient, ∃ v ∈ (L : Set Ambient), x ∈ v +ᵥ P := by
    intro x
    rcases (ZSpan.exist_unique_vadd_mem_fundamentalDomain bR x).exists with ⟨g, hg⟩
    let gv : Ambient := g.1
    have hg1L : gv ∈ L := by
      have h : gv ∈ Submodule.span ℤ (Set.range bR) := g.2
      rwa [hspan_eq] at h
    refine ⟨-gv, L.neg_mem hg1L, ?_⟩
    refine ⟨gv + x, hg, ?_⟩
    change -gv + (gv + x) = x
    abel
  have hP_part_disj : (L : Set Ambient).PairwiseDisjoint (fun v : Ambient => v +ᵥ P) := by
    intro v₁ hv₁ v₂ hv₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases hx₁ with ⟨p₁, hp₁, hvp₁⟩
    rcases hx₂ with ⟨p₂, hp₂, hvp₂⟩
    have hspan₁ : -v₁ ∈ Submodule.span ℤ (Set.range bR) := by
      rw [hspan_eq]; exact L.neg_mem hv₁
    have hspan₂ : -v₂ ∈ Submodule.span ℤ (Set.range bR) := by
      rw [hspan_eq]; exact L.neg_mem hv₂
    let g₁ : Submodule.span ℤ (Set.range bR) := ⟨-v₁, hspan₁⟩
    let g₂ : Submodule.span ℤ (Set.range bR) := ⟨-v₂, hspan₂⟩
    have hg₁_eq : g₁ +ᵥ x = p₁ := by
      change -v₁ + x = p₁
      rw [← hvp₁]
      change -v₁ + (v₁ + p₁) = p₁
      abel
    have hg₂_eq : g₂ +ᵥ x = p₂ := by
      change -v₂ + x = p₂
      rw [← hvp₂]
      change -v₂ + (v₂ + p₂) = p₂
      abel
    have hun := (ZSpan.exist_unique_vadd_mem_fundamentalDomain bR x).unique
      (hg₁_eq.symm ▸ hp₁) (hg₂_eq.symm ▸ hp₂)
    have hneg_eq : -v₁ = -v₂ := congr_arg Subtype.val hun
    exact hne (neg_inj.mp hneg_eq)
  have hL_sep := extremal_is_packing L hL
  let d := Module.finrank ℝ Ambient
  let C : ℝ := 2 * r₀ + 2 * D
  have hC_pos : 0 < C := by positivity
  have h_bounds : ∀ᶠ t : ℝ in atTop,
      ((t - C) / t) ^ d * V₀ ≤ densityRatio (L : Set Ambient) r₀ t ∧
      densityRatio (L : Set Ambient) r₀ t ≤ ((t + C) / t) ^ d * V₀ := by
    filter_upwards [Filter.eventually_gt_atTop (C + 1)] with t ht
    have ht_pos : 0 < t := by linarith
    have htC_pos : 0 < t - C := by linarith
    constructor
    · let Lin : Set Ambient := {v ∈ (L : Set Ambient) | Metric.closedBall v r₀ ⊆ cubeSet t}
      have hLin_sub : Lin ⊆ (L : Set Ambient) ∩ Metric.closedBall (0 : Ambient) (24 * t + 1) := by
        intro v ⟨hvL, hsub⟩
        refine ⟨hvL, Metric.ball_subset_closedBall ?_⟩
        exact cubeSet_subset_ball t (le_of_lt ht_pos)
          (hsub (Metric.mem_closedBall_self (le_of_lt hr₀_pos)))
      have hLin_fin : Lin.Finite :=
        (finite_inter_closedBall_of_pairwise_sep hr₀_pos hL_sep (24 * t + 1)).subset hLin_sub
      let Fin_in : Finset Ambient := hLin_fin.toFinset
      have hinner_cov : cubeSet (t - C) ⊆ ⋃ v ∈ Fin_in, (v +ᵥ P) := by
        intro x hx
        rcases hP_part_cover x with ⟨v, hvL, ⟨p, hpP, hvp⟩⟩
        have hv_in : v ∈ Fin_in := by
          rw [hLin_fin.mem_toFinset]
          refine ⟨hvL, ?_⟩
          intro w hw i
          have hxi : |x i| ≤ (t - C) / 2 := hx i
          have hpi : |p i| ≤ D := hP_coord p hpP i
          have hwvi : |w i - v i| ≤ r₀ := by
            have h1 := coord_abs_le_norm (w - v) i
            have h2 : ‖w - v‖ ≤ r₀ := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hw
            simpa using le_trans h1 h2
          have hx_eq : x i = v i + p i :=
            congr_arg (fun u : Ambient => u i) hvp.symm
          have hwi_eq : w i = x i - p i + (w i - v i) := by linarith
          have htri : |w i| ≤ |x i| + |p i| + |w i - v i| := by
            conv_lhs => rw [hwi_eq]
            exact le_trans (abs_add_le _ _) (add_le_add (abs_sub _ _) le_rfl)
          dsimp only [C] at hxi
          linarith
        exact Set.mem_biUnion hv_in ⟨p, hpP, hvp⟩
      have hcard_ge : (t - C) ^ d * volume.real (cubeSet 1) ≤ (Fin_in.card : ℝ) := by
        have hvol_le : volume.real (cubeSet (t - C)) ≤
            volume.real (⋃ v ∈ Fin_in, (v +ᵥ P)) :=
          measureReal_mono hinner_cov (by
            refine ne_of_lt (lt_of_le_of_lt (measure_biUnion_finset_le Fin_in _) ?_)
            exact ENNReal.sum_lt_top.mpr (fun v _ => by
              rw [measure_vadd]; exact lt_top_iff_ne_top.mpr hP_fin_vol))
        rw [volume_real_cubeSet htC_pos] at hvol_le
        refine le_trans hvol_le (le_trans (measureReal_biUnion_finset_le Fin_in _) ?_)
        have hvP : ∀ v ∈ Fin_in, volume.real (v +ᵥ P) = 1 := by
          intro v _
          rw [measureReal_def, measure_vadd, ← measureReal_def, hP_vol]
        rw [Finset.sum_congr rfl hvP]
        simp
      have hballs_in : (⋃ v ∈ Fin_in, Metric.ball v r₀) ⊆
          packedSet (L : Set Ambient) r₀ ∩ cubeSet t := by
        intro w hw
        simp only [Set.mem_iUnion] at hw
        rcases hw with ⟨v, hvF, hwv⟩
        rcases hLin_fin.mem_toFinset.mp hvF with ⟨hvL, hsub_t⟩
        have hw_cb : w ∈ Metric.closedBall v r₀ := Metric.ball_subset_closedBall hwv
        exact ⟨Set.mem_biUnion hvL hw_cb, hsub_t hw_cb⟩
      have hballs_disj : (Fin_in : Set Ambient).PairwiseDisjoint (fun v => Metric.ball v r₀) := by
        intro v₁ hv₁ v₂ hv₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro w hw₁ hw₂
        rw [Metric.mem_ball] at hw₁ hw₂
        have h1 : v₁ ∈ (L : Set Ambient) := (hLin_fin.mem_toFinset.mp hv₁).1
        have h2 : v₂ ∈ (L : Set Ambient) := (hLin_fin.mem_toFinset.mp hv₂).1
        have h2r := hL_sep h1 h2 hne
        have htri := dist_triangle v₁ w v₂
        rw [dist_comm w v₁] at hw₁
        dsimp only [r₀] at hw₁ hw₂
        linarith
      have hpack_ge : (Fin_in.card : ℝ) * V₀ ≤
          volume.real (packedSet (L : Set Ambient) r₀ ∩ cubeSet t) := by
        have hsum : volume.real (⋃ v ∈ Fin_in, Metric.ball v r₀) =
            (Fin_in.card : ℝ) * V₀ := by
          rw [measureReal_biUnion_finset hballs_disj
            (fun _ _ => Metric.isOpen_ball.measurableSet)
            (fun _ _ => ne_of_lt measure_ball_lt_top)]
          have hconst : ∀ v ∈ Fin_in, volume.real (Metric.ball v r₀) = V₀ :=
            fun v _ => volume_real_ball_eq_closedBall v (le_of_lt hr₀_pos)
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        rw [← hsum]
        exact measureReal_mono hballs_in
          (ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right)
            (lt_top_iff_ne_top.mpr (volume_cubeSet_ne_top t))))
      unfold densityRatio
      rw [volume_real_cubeSet ht_pos]
      have hden_pos : 0 < t ^ d * volume.real (cubeSet 1) :=
        mul_pos (pow_pos ht_pos d) volume_real_unitCube_pos
      refine (le_div_iff₀ hden_pos).mpr ?_
      have hmul := mul_le_mul_of_nonneg_right hcard_ge hV₀_nonneg
      refine le_trans ?_ (le_trans hmul hpack_ge)
      rw [div_pow]
      exact le_of_eq (mul_div_mul_cancel_mid (ne_of_gt (pow_pos ht_pos d)))
    · let Lout : Set Ambient :=
        {v ∈ (L : Set Ambient) | (Metric.closedBall v r₀ ∩ cubeSet t).Nonempty}
      have hLout_sub : Lout ⊆
          (L : Set Ambient) ∩ Metric.closedBall (0 : Ambient) (24 * t + 1 + r₀) := by
        intro v ⟨hvL, ⟨z, hzv, hzc⟩⟩
        refine ⟨hvL, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hz_norm : ‖z‖ < 24 * t + 1 := by
          simpa [Metric.mem_ball, dist_zero_right] using
            cubeSet_subset_ball t (le_of_lt ht_pos) hzc
        have hvz : ‖v - z‖ ≤ r₀ := by
          simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hzv
        have htri := norm_add_le (v - z) z
        simp only [sub_add_cancel] at htri
        linarith
      have hLout_fin : Lout.Finite :=
        (finite_inter_closedBall_of_pairwise_sep hr₀_pos hL_sep (24 * t + 1 + r₀)).subset hLout_sub
      let Fin_out : Finset Ambient := hLout_fin.toFinset
      have hP_sub_outer : (⋃ v ∈ Fin_out, (v +ᵥ P)) ⊆ cubeSet (t + C) := by
        intro w hw
        simp only [Set.mem_iUnion] at hw
        rcases hw with ⟨v, hvF, ⟨p, hpP, rfl⟩⟩
        rcases (hLout_fin.mem_toFinset.mp hvF).2 with ⟨z, hzv, hzc⟩
        intro i
        have hzi : |z i| ≤ t / 2 := hzc i
        have hpi : |p i| ≤ D := hP_coord p hpP i
        have hvzi : |v i - z i| ≤ r₀ := by
          have h1 := coord_abs_le_norm (v - z) i
          have h2 : ‖v - z‖ ≤ r₀ := by
            simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hzv
          simpa using le_trans h1 h2
        have hwi_eq : (v +ᵥ p) i = z i + (v i - z i) + p i := by
          change v i + p i = z i + (v i - z i) + p i
          ring
        have htri : |(v +ᵥ p) i| ≤ |z i| + |v i - z i| + |p i| := by
          conv_lhs => rw [hwi_eq]
          exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
        dsimp only [C]
        linarith
      have hP_out_disj : (Fin_out : Set Ambient).PairwiseDisjoint (fun v => v +ᵥ P) :=
        hP_part_disj.subset (fun v hv => (hLout_fin.mem_toFinset.mp hv).1)
      have hcard_le : (Fin_out.card : ℝ) ≤ (t + C) ^ d * volume.real (cubeSet 1) := by
        have hdisj_sum : volume.real (⋃ v ∈ Fin_out, (v +ᵥ P)) = (Fin_out.card : ℝ) := by
          rw [measureReal_biUnion_finset hP_out_disj
            (fun v _ => hP_meas.const_vadd v)
            (fun v _ => by rw [measure_vadd]; exact hP_fin_vol)]
          have hvP : ∀ v ∈ Fin_out, volume.real (v +ᵥ P) = 1 := by
            intro v _
            rw [measureReal_def, measure_vadd, ← measureReal_def, hP_vol]
          rw [Finset.sum_congr rfl hvP]
          simp
        rw [← hdisj_sum, ← volume_real_cubeSet (by linarith : 0 < t + C)]
        exact measureReal_mono hP_sub_outer (volume_cubeSet_ne_top _)
      have hpack_sub : packedSet (L : Set Ambient) r₀ ∩ cubeSet t ⊆
          ⋃ v ∈ Fin_out, Metric.closedBall v r₀ := by
        intro z ⟨hzp, hzc⟩
        simp only [packedSet, Set.mem_iUnion] at hzp
        rcases hzp with ⟨v, hvL, hzv⟩
        have hvF : v ∈ Fin_out := hLout_fin.mem_toFinset.mpr ⟨hvL, ⟨z, hzv, hzc⟩⟩
        exact Set.mem_biUnion hvF hzv
      have hpack_le : volume.real (packedSet (L : Set Ambient) r₀ ∩ cubeSet t) ≤
          (Fin_out.card : ℝ) * V₀ := by
        refine le_trans (measureReal_mono hpack_sub ?_) ?_
        · refine ne_of_lt (lt_of_le_of_lt (measure_biUnion_finset_le Fin_out _) ?_)
          exact ENNReal.sum_lt_top.mpr
            (fun v _ => lt_top_iff_ne_top.mpr (volume_closedBall_ne_top v r₀))
        · refine le_trans (measureReal_biUnion_finset_le Fin_out _) ?_
          have hconst : ∀ v ∈ Fin_out, volume.real (Metric.closedBall v r₀) = V₀ :=
            fun v _ => volume_real_closedBall_translate v (le_of_lt hr₀_pos)
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      unfold densityRatio
      rw [volume_real_cubeSet ht_pos]
      have hden_pos : 0 < t ^ d * volume.real (cubeSet 1) :=
        mul_pos (pow_pos ht_pos d) volume_real_unitCube_pos
      refine (div_le_iff₀ hden_pos).mpr ?_
      have hmul := mul_le_mul_of_nonneg_right hcard_le hV₀_nonneg
      refine le_trans hpack_le (le_trans hmul (le_of_eq ?_))
      rw [div_pow]
      exact (mul_div_mul_cancel_mid (ne_of_gt (pow_pos ht_pos d))).symm
  have hlow_tend : Filter.Tendsto (fun t : ℝ => ((t - C) / t) ^ d * V₀) atTop (nhds V₀) := by
    have h1 : Filter.Tendsto (fun t : ℝ => 1 - C / t) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    have hcongr : Filter.Tendsto (fun t : ℝ => (t - C) / t) atTop (nhds 1) := by
      have heq : (fun t : ℝ => 1 - C / t) =ᶠ[atTop] (fun t : ℝ => (t - C) / t) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp [ne_of_gt ht]
      simpa using h1.congr' heq
    have hd_pow : Filter.Tendsto (fun t : ℝ => ((t - C) / t) ^ d) atTop (nhds 1) := by
      simpa [one_pow d] using hcongr.pow d
    simpa using hd_pow.mul tendsto_const_nhds
  have hhigh_tend : Filter.Tendsto (fun t : ℝ => ((t + C) / t) ^ d * V₀) atTop (nhds V₀) := by
    have h1 : Filter.Tendsto (fun t : ℝ => 1 + C / t) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    have hcongr : Filter.Tendsto (fun t : ℝ => (t + C) / t) atTop (nhds 1) := by
      have heq : (fun t : ℝ => 1 + C / t) =ᶠ[atTop] (fun t : ℝ => (t + C) / t) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp [ne_of_gt ht]
      simpa using h1.congr' heq
    have hd_pow : Filter.Tendsto (fun t : ℝ => ((t + C) / t) ^ d) atTop (nhds 1) := by
      simpa [one_pow d] using hcongr.pow d
    simpa using hd_pow.mul tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hhigh_tend
    (h_bounds.mono (fun _ h => h.1)) (h_bounds.mono (fun _ h => h.2))

lemma extremal_packingDensity_eq_ball_volume (L : Submodule ℤ Ambient)
    [DiscreteTopology L] [IsZLattice ℝ L] (hL : IsExtremal L) :
    packingDensity (L : Set Ambient) (Real.sqrt 6 / 2) =
      volume.real (Metric.closedBall (0 : Ambient) (Real.sqrt 6 / 2)) := by
  rw [packingDensity_eq]
  exact (extremal_tendsto_ball_volume L hL).limsup_eq

/-- Unconditional optimality of extremal 48D lattices against all sufficiently well-separated
(sparse) sphere packings whose pairwise separation `2 * R` satisfies
`(r / R) ^ 48 ≤ volume.real (Metric.closedBall 0 (Real.sqrt 6 / 2))`. -/
lemma sparse_packing_le_extremal (L : Submodule ℤ Ambient)
    [DiscreteTopology L] [IsZLattice ℝ L] (hL : IsExtremal L)
    {X : Set Ambient} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hsep : X.Pairwise (fun x y => 2 * R ≤ dist x y))
    (hsparse : (r / R) ^ 48 ≤
      volume.real (Metric.closedBall (0 : Ambient) (Real.sqrt 6 / 2))) :
    packingDensity X r ≤ packingDensity (L : Set Ambient) (Real.sqrt 6 / 2) := by
  rw [extremal_packingDensity_eq_ball_volume L hL]
  exact le_trans (packingDensity_le_div_pow_of_pairwise_sep hr hrR hsep) hsparse

/-!
Layer 4: Clean two-stage pipeline reduction at normalized radius sqrt(6) / 2.
- H1 is the true Cohn-Elkies periodic cube-tiling density approximation theorem in R^48:
  every unrestricted sphere packing of radius sqrt(6) / 2 can be approximated arbitrarily
  closely in packingDensity by a T-periodic sphere packing of radius sqrt(6) / 2.
- H2 is the open periodic 48-dimensional sphere packing density bound
  packingDensity Y (sqrt(6) / 2) <= volume.real (Metric.closedBall 0 (sqrt(6) / 2)).
-/

/-- Periodic cube-tiling density approximation for unrestricted 48-dimensional sphere packings:
every center set `X` of pairwise distance at least `Real.sqrt 6` is approximated within any
`ε > 0` in `packingDensity` at radius `Real.sqrt 6 / 2` by a `T`-periodic center set `Y`
(`0 < T`, invariant under `± T` shifts along all 48 coordinate axes) of pairwise distance at
least `Real.sqrt 6`. -/
def H1 : Prop :=
  ∀ (X : Set Ambient),
    X.Pairwise (fun x y => Real.sqrt 6 ≤ dist x y) →
    ∀ ε : ℝ, 0 < ε →
      ∃ (Y : Set Ambient) (T : ℝ),
        0 < T ∧
        (∀ y ∈ Y, ∀ i : Fin 48,
          y + T • EuclideanSpace.single i (1 : ℝ) ∈ Y ∧
          y - T • EuclideanSpace.single i (1 : ℝ) ∈ Y) ∧
        Y.Pairwise (fun x y => Real.sqrt 6 ≤ dist x y) ∧
        packingDensity X (Real.sqrt 6 / 2) ≤ packingDensity Y (Real.sqrt 6 / 2) + ε

/-- Periodic 48-dimensional sphere packing density bound: every `T`-periodic center set `Y`
(`0 < T`, invariant under `± T` shifts along all 48 coordinate axes) of pairwise distance at
least `Real.sqrt 6` has packing density at radius `Real.sqrt 6 / 2` at most
`volume.real (Metric.closedBall (0 : Ambient) (Real.sqrt 6 / 2))`. -/
def H2 : Prop :=
  ∀ (Y : Set Ambient) (T : ℝ),
    0 < T →
    (∀ y ∈ Y, ∀ i : Fin 48,
      y + T • EuclideanSpace.single i (1 : ℝ) ∈ Y ∧
      y - T • EuclideanSpace.single i (1 : ℝ) ∈ Y) →
    Y.Pairwise (fun x y => Real.sqrt 6 ≤ dist x y) →
    packingDensity Y (Real.sqrt 6 / 2) ≤
      volume.real (Metric.closedBall (0 : Ambient) (Real.sqrt 6 / 2))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2308_03925.main := by
  intro hH1 hH2 L _ _ hL X r hr hX_sep
  rw [extremal_packingDensity_eq_ball_volume L hL]
  let c : ℝ := (Real.sqrt 6 / 2) / r
  have hc : 0 < c := by positivity
  have hcr : c * r = Real.sqrt 6 / 2 := div_mul_cancel₀ _ (ne_of_gt hr)
  have hscale : packingDensity X r = packingDensity (c • X) (Real.sqrt 6 / 2) := by
    rw [← hcr, packingDensity_smul X hc]
  rw [hscale]
  have hX'_sep : (c • X).Pairwise (fun x y => Real.sqrt 6 ≤ dist x y) := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hne
    have hx_ne : x₁ ≠ x₂ := fun h => hne (congr_arg (c • ·) h)
    have h2r : 2 * r ≤ dist x₁ x₂ := hX_sep hx₁ hx₂ hx_ne
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc, ← dist_eq_norm]
    have hmul := mul_le_mul_of_nonneg_left h2r (le_of_lt hc)
    have hc2r : c * (2 * r) = Real.sqrt 6 := by
      calc c * (2 * r) = 2 * (c * r) := by ring
      _ = 2 * (Real.sqrt 6 / 2) := by rw [hcr]
      _ = Real.sqrt 6 := by ring
    linarith
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  rcases hH1 (c • X) hX'_sep ε hε with ⟨Y, T, hT, hY_per, hY_sep, hXY⟩
  have hY_bound := hH2 Y T hT hY_per hY_sep
  linarith

end OMA.R_arxiv_2308_03925_R1
