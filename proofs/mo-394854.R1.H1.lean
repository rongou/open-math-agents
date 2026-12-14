import OMAReductions.R_mo_394854_R1
import Mathlib

/-!
Proof of `OMA.R_mo_394854_R1.H1` (Batyrev–Hofscheier's simplex correspondence in character
coordinates): for every positive integer `v` and dimension `d`, integral affine equivalence
classes of lattice `d`-simplices of normalized volume `v` are in bijection with
`CodeClass v (d + 1)`, i.e., isomorphism classes of finite abelian groups of order `v`
equipped with a generating zero-sum multiset of `d + 1` elements.

The proof has two self-contained parts:
1. Geometric and lattice-index foundations: exact Lebesgue volume `1 / d!` of the standard
   `d`-simplex, normalized volume `|det M|` of a lattice `d`-simplex, identification of the
   extreme points of a nondegenerate lattice simplex with its `d + 1` vertices, and the
   Smith normal form index formula `Nat.card ((Fin m → ℤ) ⧸ range A) = |det A|`.
2. The Batyrev–Hofscheier bijection: associating to a lattice simplex `w : Fin (d + 1) → ℤ^d`
   the quotient `(Fin (d + 1) → ℤ) ⧸ im ψ_w` of order `v` together with the histogram of the
   images of the standard basis vectors, and reconstructing a simplex from a generating
   zero-sum histogram via a primitive-vector splitting of `ker π`.
-/

namespace OMA.Proof_mo_394854_R1_H1

open Set MeasureTheory Filter
open scoped Pointwise
open OMA.S_mo_394854 OMA.S_mo_394854.CharacterCode

/- ### Part 1: Simplex Volume, Extreme Points, and Smith Normal Form Index Formula -/

private def embLat {d : ℕ} (x : Lattice d) : Fin d → ℝ :=
  fun i => (x i : ℝ)

private def stdSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

private lemma isClosed_stdSimplex (d : ℕ) : IsClosed (stdSimplex d) := by
  have h1 : IsClosed {x : Fin d → ℝ | ∀ i, 0 ≤ x i} := by
    have : {x : Fin d → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : Fin d, {x : Fin d → ℝ | 0 ≤ x i} := by
      ext x; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {x : Fin d → ℝ | ∑ i : Fin d, x i ≤ 1} :=
    isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  exact h1.inter h2

private lemma measurableSet_stdSimplex (d : ℕ) : MeasurableSet (stdSimplex d) :=
  (isClosed_stdSimplex d).measurableSet

private lemma volume_stdSimplex :
    ∀ d : ℕ, volume (stdSimplex d) = ENNReal.ofReal (1 / (d.factorial : ℝ))
  | 0 => by
    have huniv : stdSimplex 0 = Set.univ := by
      ext x
      simp [stdSimplex]
    rw [huniv, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_univ]
    simp
  | d + 1 => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hvol_eq : volume (stdSimplex (d + 1)) =
        (volume.prod (volume : Measure (Fin d → ℝ))) (e '' stdSimplex (d + 1)) := by
      change volume (stdSimplex (d + 1)) = (volume : Measure (ℝ × (Fin d → ℝ))) (e '' stdSimplex (d + 1))
      rw [← hmp.measure_preimage (e.measurableSet_image.mpr (measurableSet_stdSimplex (d + 1))).nullMeasurableSet]
      change volume (stdSimplex (d + 1)) = volume (e ⁻¹' (e '' stdSimplex (d + 1)))
      rw [Set.preimage_image_eq _ e.injective]
    rw [hvol_eq]
    have hmeas : MeasurableSet (e '' stdSimplex (d + 1)) :=
      e.measurableSet_image.mpr (measurableSet_stdSimplex (d + 1))
    rw [MeasureTheory.Measure.prod_apply hmeas]
    have hslice : ∀ t : ℝ,
        volume (Prod.mk t ⁻¹' (e '' stdSimplex (d + 1))) =
          (Set.Icc (0 : ℝ) 1).indicator
            (fun s => ENNReal.ofReal ((1 - s) ^ d / (d.factorial : ℝ))) t := by
      intro t
      by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem ht]
        rcases ht with ⟨ht0, ht1⟩
        rcases eq_or_lt_of_le ht1 with rfl | ht_lt
        · have hpre : Prod.mk (1 : ℝ) ⁻¹' (e '' stdSimplex (d + 1)) = {0} := by
            ext y
            simp only [Set.mem_preimage, Set.mem_image, Set.mem_singleton_iff]
            constructor
            · rintro ⟨x, ⟨hx0, hxsum⟩, hxe⟩
              have hx0_eq : x 0 = 1 := congrArg Prod.fst hxe
              have hy_eq : Fin.tail x = y := congrArg Prod.snd hxe
              rw [Fin.sum_univ_succ, hx0_eq] at hxsum
              have htail0 : ∀ i : Fin d, x i.succ = 0 := by
                intro i
                have hi_nn : 0 ≤ x i.succ := hx0 i.succ
                have hrest_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, x j.succ :=
                  Finset.sum_nonneg fun j _ => hx0 j.succ
                have hsum_split := Finset.add_sum_erase Finset.univ (fun j : Fin d => x j.succ) (Finset.mem_univ i)
                linarith
              ext i
              rw [← hy_eq]
              exact htail0 i
            · rintro rfl
              refine ⟨Fin.cons 1 0, ⟨?_, ?_⟩, ?_⟩
              · intro i
                refine Fin.cases (by norm_num) (fun _ => by simp) i
              · rw [Fin.sum_univ_succ]
                simp
              · ext
                · simp [e]
                · simp [e]
          rw [hpre]
          by_cases hd0 : d = 0
          · subst hd0
            have hsing : ({0} : Set (Fin 0 → ℝ)) = Set.univ := by
              ext y; simp [Subsingleton.elim y 0]
            rw [hsing, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_univ]
            simp
          · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
            have hzero_pow : (1 - (1 : ℝ)) ^ d = 0 := by simp [hd0]
            rw [hzero_pow, zero_div, ENNReal.ofReal_zero]
            have hvol0 : volume ({(0 : Fin d → ℝ)} : Set (Fin d → ℝ)) = 0 := by
              have hne : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
              exact measure_singleton 0
            exact hvol0
        · have h1t_pos : 0 < 1 - t := by linarith
          have hpre : Prod.mk t ⁻¹' (e '' stdSimplex (d + 1)) = (1 - t) • stdSimplex d := by
            ext y
            simp only [Set.mem_preimage, Set.mem_image, Set.mem_smul_set]
            constructor
            · rintro ⟨x, ⟨hx0, hxsum⟩, hxe⟩
              have hx0_eq : x 0 = t := congrArg Prod.fst hxe
              have hy_eq : Fin.tail x = y := congrArg Prod.snd hxe
              rw [Fin.sum_univ_succ, hx0_eq] at hxsum
              refine ⟨(1 - t)⁻¹ • y, ⟨?_, ?_⟩, smul_inv_smul₀ h1t_pos.ne' y⟩
              · intro i
                rw [Pi.smul_apply, smul_eq_mul, ← hy_eq]
                exact mul_nonneg (inv_nonneg.mpr h1t_pos.le) (hx0 i.succ)
              · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hy_eq]
                rw [inv_mul_le_iff₀ h1t_pos, mul_one]
                change ∑ i : Fin d, x i.succ ≤ 1 - t
                linarith
            · rintro ⟨z, ⟨hz0, hzsum⟩, rfl⟩
              refine ⟨Fin.cons t ((1 - t) • z), ⟨?_, ?_⟩, ?_⟩
              · intro i
                refine Fin.cases ht0 (fun j => ?_) i
                simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
                exact mul_nonneg h1t_pos.le (hz0 j)
              · rw [Fin.sum_univ_succ]
                simp only [Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
                nlinarith
              · ext
                · simp [e]
                · simp [e]
          rw [hpre, MeasureTheory.Measure.addHaar_smul, volume_stdSimplex d]
          rw [Module.finrank_fin_fun, abs_of_nonneg (pow_nonneg h1t_pos.le d)]
          rw [← ENNReal.ofReal_mul (pow_nonneg h1t_pos.le d), mul_one_div]
      · rw [Set.indicator_of_notMem ht]
        have hemp : Prod.mk t ⁻¹' (e '' stdSimplex (d + 1)) = ∅ := by
          ext y
          simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
          rintro ⟨x, ⟨hx0, hxsum⟩, hxe⟩
          have hx0_eq : x 0 = t := congrArg Prod.fst hxe
          rw [Fin.sum_univ_succ, hx0_eq] at hxsum
          have hrest : 0 ≤ ∑ i : Fin d, x i.succ := Finset.sum_nonneg fun i _ => hx0 i.succ
          have ht0 : 0 ≤ t := hx0_eq ▸ hx0 0
          exact ht ⟨ht0, by linarith⟩
        rw [hemp, measure_empty]
    simp_rw [hslice]
    rw [MeasureTheory.lintegral_indicator measurableSet_Icc]
    have hint : IntegrableOn (fun s : ℝ => (1 - s) ^ d / (d.factorial : ℝ)) (Set.Icc 0 1) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
        (fun s : ℝ => (1 - s) ^ d / (d.factorial : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact div_nonneg (pow_nonneg (by linarith [hs.2]) d) (by positivity)
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]
    congr 1
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hcomp : ∫ s in (0 : ℝ)..1, (1 - s) ^ d / (d.factorial : ℝ) =
        ∫ u in (0 : ℝ)..1, u ^ d / (d.factorial : ℝ) := by
      have h := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ => u ^ d / (d.factorial : ℝ)) (1 : ℝ) (a := 0) (b := 1)
      simpa using h
    rw [hcomp, intervalIntegral.integral_div, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero d), sub_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp

private def simplexDiffMat {d : ℕ} (w : Fin (d + 1) → Lattice d) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => w j.succ i - w 0 i

private def affineEvalMat {d : ℕ} (w : Fin (d + 1) → Lattice d) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
  Matrix.of fun i j => Fin.cases (1 : ℤ) (fun k => w i k) j

private lemma det_affineEvalMat_eq_det_simplexDiffMat {d : ℕ} (w : Fin (d + 1) → Lattice d) :
    (affineEvalMat w).det = (simplexDiffMat w).det := by
  let E : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
    Matrix.of fun i j => if i = j then 1 else if j = 0 then -1 else 0
  have hE_tri : E.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    have hne : i ≠ j := ne_of_lt hij'
    have hj0 : j ≠ 0 := by
      intro h0
      subst h0
      exact not_lt_zero hij'
    simp [E, hne, hj0]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular E hE_tri]
    simp [E]
  have hmul : (E * affineEvalMat w) =
      Matrix.of fun i j =>
        Fin.cases (Fin.cases (1 : ℤ) (fun k => w 0 k) j)
          (fun i' => Fin.cases (0 : ℤ) (fun k => w i'.succ k - w 0 k) j) i := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply]
    refine Fin.cases ?_ (fun i' => ?_) i
    · rw [Finset.sum_eq_single (0 : Fin (d + 1))]
      · simp [E, affineEvalMat]
      · intro b _ hb
        have h0b : (0 : Fin (d + 1)) ≠ b := hb.symm
        simp [E, h0b, hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hi0 : i'.succ ≠ 0 := Fin.succ_ne_zero i'
      rw [Fin.sum_univ_succ]
      have htail : ∑ k : Fin d, E i'.succ k.succ * affineEvalMat w k.succ j =
          affineEvalMat w i'.succ j := by
        rw [Finset.sum_eq_single i']
        · simp [E]
        · intro k _ hki
          have hne : i'.succ ≠ k.succ := fun h => hki (Fin.succ_injective _ h).symm
          simp [E, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [htail]
      simp only [E, Matrix.of_apply, hi0, ↓reduceIte, Fin.cases_succ, affineEvalMat]
      refine Fin.cases (by simp) (fun k => by simp [sub_eq_add_neg, add_comm]) j
  have hdet_mul : (E * affineEvalMat w).det = (affineEvalMat w).det := by
    rw [Matrix.det_mul, hE_det, one_mul]
  rw [← hdet_mul, hmul]
  rw [Matrix.det_succ_column_zero]
  rw [Finset.sum_eq_single (0 : Fin (d + 1))]
  · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.of_apply, Fin.cases_zero]
    rw [← Matrix.det_transpose]
    apply congrArg Matrix.det
    ext i j
    simp [Matrix.submatrix_apply, simplexDiffMat]
  · intro i _ hi
    obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma hull_image_eq_affine_stdSimplex {d : ℕ} (w : Fin (d + 1) → Lattice d) :
    hull (Finset.univ.image w) =
      (fun y => embLat (w 0) + y) '' (((simplexDiffMat w).map (Int.cast : ℤ → ℝ)).mulVecLin '' stdSimplex d) := by
  have hrange : embLat '' ((Finset.univ.image w : Points d) : Set (Lattice d)) = Set.range (embLat ∘ w) := by
    ext y
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_image, Set.mem_range,
      Function.comp_apply]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨w i, ⟨i, rfl⟩, rfl⟩
  unfold hull
  change convexHull ℝ (embLat '' ((Finset.univ.image w : Points d) : Set (Lattice d))) = _
  rw [hrange]
  ext z
  rw [convexHull_range_eq_exists_affineCombination]
  simp only [Set.mem_image, Matrix.mulVecLin_apply, stdSimplex, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, c, hc0, hcsum, rfl⟩
    let c' : Fin (d + 1) → ℝ := fun i => if i ∈ s then c i else 0
    have hc'0 : ∀ i, 0 ≤ c' i := fun i => by dsimp only [c']; split_ifs with hi; exact hc0 i hi; exact le_rfl
    have hc'sum : ∑ i : Fin (d + 1), c' i = 1 := by
      dsimp only [c']
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact hcsum
    let x : Fin d → ℝ := fun j => c' j.succ
    have hx : (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := by
      refine ⟨fun j => hc'0 j.succ, ?_⟩
      rw [Fin.sum_univ_succ] at hc'sum
      have h0 := hc'0 0
      linarith
    refine ⟨((simplexDiffMat w).map (Int.cast : ℤ → ℝ)).mulVec x, ⟨x, hx, rfl⟩, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hcsum]
    ext k
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, simplexDiffMat,
      Matrix.of_apply, Int.cast_sub, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, embLat]
    have hsum_eq : ∑ i ∈ s, c i * (w i k : ℝ) = ∑ i : Fin (d + 1), c' i * (w i k : ℝ) := by
      symm
      rw [← Finset.sum_subset (Finset.subset_univ s)]
      · exact Finset.sum_congr rfl fun i hi => by simp [c', hi]
      · intro i _ hi; simp [c', hi]
    rw [hsum_eq, Fin.sum_univ_succ]
    have hc'0_eq : c' 0 = 1 - ∑ j : Fin d, x j := by
      rw [Fin.sum_univ_succ] at hc'sum
      dsimp only [x]
      linarith
    rw [hc'0_eq]
    have hlin : ∑ j : Fin d, ((w j.succ k : ℝ) - (w 0 k : ℝ)) * c' j.succ =
        (∑ j : Fin d, c' j.succ * (w j.succ k : ℝ)) - (∑ j : Fin d, c' j.succ) * (w 0 k : ℝ) := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      · rw [← Finset.mul_sum, mul_comm]
    dsimp only [x]
    rw [hlin]
    ring
  · rintro ⟨_, ⟨x, ⟨hx0, hxsum⟩, rfl⟩, rfl⟩
    let c : Fin (d + 1) → ℝ := Fin.cons (1 - ∑ j : Fin d, x j) x
    have hc0 : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))), 0 ≤ c i := by
      intro i _
      refine Fin.cases (by dsimp only [c]; rw [Fin.cons_zero]; linarith) (fun j => hx0 j) i
    have hcsum : ∑ i ∈ (Finset.univ : Finset (Fin (d + 1))), c i = 1 := by
      rw [Fin.sum_univ_succ]
      simp [c]
    refine ⟨Finset.univ, c, hc0, hcsum, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hcsum]
    ext k
    rw [Fin.sum_univ_succ]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, simplexDiffMat,
      Matrix.of_apply, Int.cast_sub, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, embLat, c, Fin.cons_zero, Fin.cons_succ]
    have hlin : ∑ j : Fin d, ((w j.succ k : ℝ) - (w 0 k : ℝ)) * x j =
        (∑ j : Fin d, x j * (w j.succ k : ℝ)) - (∑ j : Fin d, x j) * (w 0 k : ℝ) := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      · rw [← Finset.mul_sum, mul_comm]
    rw [hlin]
    ring

private lemma normVolume_simplex_eq_natAbs_det {d : ℕ} (w : Fin (d + 1) → Lattice d) :
    normVolume (Finset.univ.image w) = ((simplexDiffMat w).det.natAbs : ℝ) := by
  unfold normVolume
  rw [hull_image_eq_affine_stdSimplex]
  have htrans : volume ((fun y : Fin d → ℝ => embLat (w 0) + y) ''
      (((simplexDiffMat w).map (Int.cast : ℤ → ℝ)).mulVecLin '' stdSimplex d)) =
      volume (((simplexDiffMat w).map (Int.cast : ℤ → ℝ)).mulVecLin '' stdSimplex d) := by
    have hpre : (fun y : Fin d → ℝ => embLat (w 0) + y) ''
        (((simplexDiffMat w).map (Int.cast : ℤ → ℝ)).mulVecLin '' stdSimplex d) =
        (fun y : Fin d → ℝ => (-embLat (w 0)) + y) ⁻¹'
          (((simplexDiffMat w).map (Int.cast : ℤ → ℝ)).mulVecLin '' stdSimplex d) := by
      ext z
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hz; exact ⟨-embLat (w 0) + z, hz, by abel⟩
    rw [hpre, MeasureTheory.measure_preimage_add]
  rw [htrans, MeasureTheory.Measure.addHaar_image_linearMap, volume_stdSimplex d]
  have hdet : LinearMap.det (((simplexDiffMat w).map (Int.cast : ℤ → ℝ)).mulVecLin) =
      ((simplexDiffMat w).det : ℝ) := by
    have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d))
        ((simplexDiffMat w).map (Int.cast : ℤ → ℝ)).mulVecLin =
        (simplexDiffMat w).map (Int.cast : ℤ → ℝ) := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      simp
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin d)), hmat]
    change ((Int.castRingHom ℝ).mapMatrix (simplexDiffMat w)).det = (Int.castRingHom ℝ) (simplexDiffMat w).det
    rw [← RingHom.map_det]
  rw [hdet, ← ENNReal.ofReal_mul (abs_nonneg _)]
  have hnonneg : 0 ≤ |((simplexDiffMat w).det : ℝ)| * (1 / (d.factorial : ℝ)) := by positivity
  rw [ENNReal.toReal_ofReal hnonneg]
  have hfac : (d.factorial : ℝ) ≠ 0 := by positivity
  have habs : |((simplexDiffMat w).det : ℝ)| = ((simplexDiffMat w).det.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs]
  field_simp [hfac]

private lemma extremePoints_stdSimplex (d : ℕ) :
    Set.extremePoints ℝ (stdSimplex d) =
      insert (0 : Fin d → ℝ) (Set.range fun j : Fin d => Pi.single j (1 : ℝ)) := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_range]
  constructor
  · intro hx
    have hx_mem : x ∈ stdSimplex d := hx.1
    rcases hx_mem with ⟨hx0, hxsum⟩
    by_cases hsum0 : ∑ j : Fin d, x j = 0
    · left
      ext j
      have hj := hx0 j
      have hrest : 0 ≤ ∑ k ∈ Finset.univ.erase j, x k := Finset.sum_nonneg fun k _ => hx0 k
      have hsp := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)
      simp only [Pi.zero_apply]
      linarith
    · have hsum_pos : 0 < ∑ j : Fin d, x j :=
        lt_of_le_of_ne (Finset.sum_nonneg fun j _ => hx0 j) (Ne.symm hsum0)
      by_cases hsum1 : ∑ j : Fin d, x j < 1
      · exfalso
        let s : ℝ := ∑ j : Fin d, x j
        let y : Fin d → ℝ := s⁻¹ • x
        have hy_mem : y ∈ stdSimplex d := by
          refine ⟨fun j => mul_nonneg (inv_nonneg.mpr hsum_pos.le) (hx0 j), ?_⟩
          simp only [y, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          rw [inv_mul_cancel₀ hsum_pos.ne']
        have h0_mem : (0 : Fin d → ℝ) ∈ stdSimplex d := ⟨fun _ => le_rfl, by simp⟩
        have hopen : x ∈ openSegment ℝ (0 : Fin d → ℝ) y := by
          refine ⟨1 - s, s, by linarith, hsum_pos, by ring, ?_⟩
          simp only [smul_zero, zero_add, y, smul_smul]
          rw [mul_inv_cancel₀ hsum_pos.ne', one_smul]
        have h0eq : (0 : Fin d → ℝ) = x := hx.2 h0_mem hy_mem hopen
        exact hsum0 (by rw [← h0eq]; simp)
      · have hsum_eq : ∑ j : Fin d, x j = 1 := le_antisymm hxsum (not_lt.mp hsum1)
        obtain ⟨j₀, -, hj₀_pos⟩ : ∃ j₀ ∈ (Finset.univ : Finset (Fin d)), 0 < x j₀ := by
          by_contra hall
          push Not at hall
          have hle0 : ∑ j : Fin d, x j ≤ 0 := Finset.sum_nonpos fun j hj => hall j hj
          linarith
        by_cases hj₀1 : x j₀ = 1
        · right
          refine ⟨j₀, ?_⟩
          ext k
          by_cases hkj : k = j₀
          · subst hkj; simp [hj₀1]
          · simp only [Pi.single_eq_of_ne hkj]
            have hsp := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j₀)
            have hk_mem : k ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
            have hsp2 := Finset.add_sum_erase (Finset.univ.erase j₀) x hk_mem
            have hrest : 0 ≤ ∑ i ∈ (Finset.univ.erase j₀).erase k, x i :=
              Finset.sum_nonneg fun i _ => hx0 i
            have hk0 := hx0 k
            linarith
        · exfalso
          have hj₀_lt1 : x j₀ < 1 := by
            have hle : x j₀ ≤ ∑ j : Fin d, x j :=
              Finset.single_le_sum (fun j _ => hx0 j) (Finset.mem_univ j₀)
            exact lt_of_le_of_ne (hle.trans_eq hsum_eq) hj₀1
          let t : ℝ := x j₀
          have h1t_pos : 0 < 1 - t := by linarith
          let e₀ : Fin d → ℝ := Pi.single j₀ (1 : ℝ)
          let y : Fin d → ℝ := (1 - t)⁻¹ • (x - t • e₀)
          have he₀_mem : e₀ ∈ stdSimplex d := by
            refine ⟨fun k => ?_, ?_⟩
            · by_cases hkj : k = j₀
              · subst hkj; simp [e₀]
              · simp [e₀, Pi.single_eq_of_ne hkj]
            · simp [e₀]
          have hy_mem : y ∈ stdSimplex d := by
            refine ⟨fun k => ?_, ?_⟩
            · simp only [y, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
              refine mul_nonneg (inv_nonneg.mpr h1t_pos.le) ?_
              by_cases hkj : k = j₀
              · subst hkj; simp [e₀, t]
              · simp [e₀, Pi.single_eq_of_ne hkj, hx0 k]
            · simp only [y, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
                Finset.sum_sub_distrib, e₀]
              rw [Finset.sum_pi_single']
              simp only [Finset.mem_univ, ↓reduceIte, mul_one, hsum_eq]
              rw [inv_mul_cancel₀ h1t_pos.ne']
          have hopen : x ∈ openSegment ℝ e₀ y := by
            refine ⟨t, 1 - t, hj₀_pos, h1t_pos, by ring, ?_⟩
            dsimp only [y]
            rw [smul_smul, mul_inv_cancel₀ h1t_pos.ne', one_smul]
            abel
          have heq : e₀ = x := hx.2 he₀_mem hy_mem hopen
          exact hj₀1 (by rw [← heq]; simp [e₀])
  · rintro (rfl | ⟨j₀, rfl⟩)
    · refine ⟨⟨fun _ => le_rfl, by simp⟩, fun y hy z hz hopen => ?_⟩
      rcases hopen with ⟨a, b, ha, hb, -, hab⟩
      ext k
      have hk := congrFun hab k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      have hyk := hy.1 k
      have hzk := hz.1 k
      simp only [Pi.zero_apply]
      nlinarith
    · refine ⟨⟨fun k => by
          by_cases h : k = j₀
          · subst h; simp
          · rw [Pi.single_eq_of_ne h],
          by simp⟩, fun y hy z hz hopen => ?_⟩
      rcases hopen with ⟨a, b, ha, hb, hab1, hab⟩
      ext k
      have hk := congrFun hab k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
      by_cases hkj : k = j₀
      · subst hkj
        simp only [Pi.single_eq_same] at hk ⊢
        have hy1 : y k ≤ 1 := (Finset.single_le_sum (fun i _ => hy.1 i) (Finset.mem_univ k)).trans hy.2
        have hz1 : z k ≤ 1 := (Finset.single_le_sum (fun i _ => hz.1 i) (Finset.mem_univ k)).trans hz.2
        nlinarith
      · simp only [Pi.single_eq_of_ne hkj] at hk ⊢
        have hyk := hy.1 k
        have hzk := hz.1 k
        nlinarith

private lemma extremePoints_hull_simplex {d : ℕ} (w : Fin (d + 1) → Lattice d)
    (hdet : (simplexDiffMat w).det ≠ 0) :
    Set.extremePoints ℝ (hull (Finset.univ.image w)) = Set.range (embLat ∘ w) := by
  let M : Matrix (Fin d) (Fin d) ℝ := (simplexDiffMat w).map (Int.cast : ℤ → ℝ)
  have hMdet : M.det ≠ 0 := by
    have : M.det = ((simplexDiffMat w).det : ℝ) := by
      change ((Int.castRingHom ℝ).mapMatrix (simplexDiffMat w)).det = (Int.castRingHom ℝ) (simplexDiffMat w).det
      rw [← RingHom.map_det]
    rw [this]
    exact Int.cast_ne_zero.mpr hdet
  let L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofIsUnitDet (f := M.mulVecLin) (v := Pi.basisFun ℝ (Fin d))
      (v' := Pi.basisFun ℝ (Fin d)) (by
        have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d)) M.mulVecLin = M := by
          ext i j; rw [LinearMap.toMatrix_apply]; simp
        rw [hmat]
        exact isUnit_iff_ne_zero.mpr hMdet)
  let Φ : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ) :=
    L.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (Fin d → ℝ) (embLat (w 0)))
  have hΦ_apply : ∀ y, Φ y = embLat (w 0) + M.mulVec y := fun y => by
    simp [Φ, L]
  have hΦ_comb : ∀ (a b : ℝ) (u₁ u₂ : Fin d → ℝ), a + b = 1 →
      Φ (a • u₁ + b • u₂) = a • Φ u₁ + b • Φ u₂ := by
    intro a b u₁ u₂ hab
    have hL : ∀ y, Φ y = embLat (w 0) + L y := fun y => by simp [Φ]
    rw [hL, hL, hL, map_add, map_smul, map_smul]
    have h0 : embLat (w 0) = (a + b) • embLat (w 0) := by rw [hab, one_smul]
    nth_rw 1 [h0]
    module
  have hΦ_img : hull (Finset.univ.image w) = Φ '' stdSimplex d := by
    rw [hull_image_eq_affine_stdSimplex]
    ext z
    simp only [Set.mem_image, hΦ_apply, M, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨M.mulVec y, ⟨y, hy, rfl⟩, rfl⟩
  rw [hΦ_img]
  have hext_img : Set.extremePoints ℝ (Φ '' stdSimplex d) = Φ '' Set.extremePoints ℝ (stdSimplex d) := by
    ext z
    constructor
    · intro hz
      refine ⟨Φ.symm z, ⟨?_, fun y₁ hy₁ y₂ hy₂ hopen => ?_⟩, Φ.apply_symm_apply z⟩
      · rcases hz.1 with ⟨u, hu, rfl⟩
        simpa using hu
      · have hopen' : z ∈ openSegment ℝ (Φ y₁) (Φ y₂) := by
          rcases hopen with ⟨a, b, ha, hb, hab, heq⟩
          refine ⟨a, b, ha, hb, hab, ?_⟩
          rw [← hΦ_comb a b y₁ y₂ hab, heq, Φ.apply_symm_apply]
        have h1 := hz.2 ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩ hopen'
        exact Φ.injective (h1.trans (Φ.apply_symm_apply z).symm)
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨u, hu.1, rfl⟩, fun y₁ hy₁ y₂ hy₂ hopen => ?_⟩
      rcases hy₁ with ⟨u₁, hu₁, rfl⟩
      rcases hy₂ with ⟨u₂, hu₂, rfl⟩
      have hopen' : u ∈ openSegment ℝ u₁ u₂ := by
        rcases hopen with ⟨a, b, ha, hb, hab, heq⟩
        refine ⟨a, b, ha, hb, hab, ?_⟩
        exact Φ.injective (by rw [hΦ_comb a b u₁ u₂ hab, heq])
      exact congrArg Φ (hu.2 hu₁ hu₂ hopen')
  rw [hext_img, extremePoints_stdSimplex]
  ext z
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨_, rfl | ⟨j, rfl⟩, rfl⟩
    · refine ⟨0, ?_⟩
      simp [hΦ_apply]
    · refine ⟨j.succ, ?_⟩
      ext k
      simp only [hΦ_apply, Pi.add_apply, Matrix.mulVec, dotProduct, M, Matrix.map_apply,
        simplexDiffMat, Matrix.of_apply, Int.cast_sub, embLat]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
  · rintro ⟨i, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨0, Or.inl rfl, ?_⟩
      simp [hΦ_apply]
    · refine ⟨Pi.single j (1 : ℝ), Or.inr ⟨j, rfl⟩, ?_⟩
      ext k
      simp only [hΦ_apply, Pi.add_apply, Matrix.mulVec, dotProduct, M, Matrix.map_apply,
        simplexDiffMat, Matrix.of_apply, Int.cast_sub, embLat]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i' _ hi'; simp [Pi.single_eq_of_ne hi']
      · intro h; exact absurd (Finset.mem_univ _) h

private lemma card_quotient_range_eq_natAbs_det {m : ℕ}
    (A : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ)) (hdet : LinearMap.det A ≠ 0) :
    Finite ((Fin m → ℤ) ⧸ LinearMap.range A) ∧
      Nat.card ((Fin m → ℤ) ⧸ LinearMap.range A) = (LinearMap.det A).natAbs := by
  classical
  let M : Matrix (Fin m) (Fin m) ℤ := LinearMap.toMatrix (Pi.basisFun ℤ (Fin m)) (Pi.basisFun ℤ (Fin m)) A
  have hMdet : M.det ≠ 0 := by
    rwa [LinearMap.det_toMatrix (Pi.basisFun ℤ (Fin m)) A]
  have hA_inj : Function.Injective A := by
    intro x y hxy
    have hsub : A (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hmul : M.mulVec (x - y) = 0 := by
      have hM : M.mulVec (x - y) = A (x - y) := by
        have := Matrix.toLin_toMatrix (Pi.basisFun ℤ (Fin m)) (Pi.basisFun ℤ (Fin m)) A
        have h1 := LinearMap.congr_fun this (x - y)
        simp only [Matrix.toLin_eq_toLin', Matrix.toLin'_apply] at h1
        exact h1
      rw [hM, hsub]
    have hadj : M.det • (x - y) = 0 := by
      calc M.det • (x - y)
          = (M.adjugate * M).mulVec (x - y) := by rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = M.adjugate.mulVec (M.mulVec (x - y)) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    have hxy0 : x - y = 0 := by
      ext i
      have hi := congrFun hadj i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hMdet
    exact sub_eq_zero.mp hxy0
  let N : Submodule ℤ (Fin m → ℤ) := LinearMap.range A
  obtain ⟨n, snf⟩ := Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m)) N
  let V : (Fin m → ℤ) ≃ₗ[ℤ] N := LinearEquiv.ofInjective A hA_inj
  have hnm : n = m := by
    have h1 := Module.finrank_eq_card_basis snf.bN
    have h2 := V.finrank_eq
    rw [Fintype.card_fin] at h1
    rw [Module.finrank_fin_fun] at h2
    omega
  subst n
  let e : Fin m ≃ Fin m :=
    Equiv.ofBijective snf.f (Finite.injective_iff_bijective.mp snf.f.injective)
  have he_apply : ∀ i, e i = snf.f i := fun _ => rfl
  let U : (Fin m → ℤ) ≃ₗ[ℤ] (Fin m → ℤ) := V.trans snf.bN.equivFun
  let D : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ) :=
    { toFun := fun c i => snf.a i * c i
      map_add' := fun c₁ c₂ => by ext i; simp [mul_add]
      map_smul' := fun r c => by ext i; simp [mul_left_comm] }
  let bM' : Module.Basis (Fin m) ℤ (Fin m → ℤ) := snf.bM.reindex e.symm
  let W : (Fin m → ℤ) ≃ₗ[ℤ] (Fin m → ℤ) := bM'.equivFun.symm
  have hfact : A = W.toLinearMap ∘ₗ D ∘ₗ U.toLinearMap := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hVx : (V x : Fin m → ℤ) = A x := rfl
    have hdecomp : V x = ∑ i : Fin m, (U x i) • snf.bN i := (snf.bN.sum_equivFun (V x)).symm
    have hAx : A x = ∑ i : Fin m, (snf.a i * U x i) • snf.bM (e i) := by
      rw [← hVx, hdecomp, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Submodule.coe_smul_of_tower, snf.snf i, smul_smul, mul_comm]
      rfl
    rw [hAx]
    have hW : ∀ c : Fin m → ℤ, W c = ∑ i : Fin m, c i • snf.bM (e i) := by
      intro c
      have := bM'.equivFun_symm_apply c
      dsimp only [W]
      rw [this]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [bM']
    rw [hW (D (U x))]
    rfl
  have hD_det : LinearMap.det D = ∏ i : Fin m, snf.a i := by
    have hmat : LinearMap.toMatrix (Pi.basisFun ℤ (Fin m)) (Pi.basisFun ℤ (Fin m)) D =
        Matrix.diagonal snf.a := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      simp only [Pi.basisFun_apply, Pi.basisFun_repr, D, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℤ (Fin m)), hmat, Matrix.det_diagonal]
  have hdet_eq : (LinearMap.det A).natAbs = ∏ i : Fin m, (snf.a i).natAbs := by
    rw [hfact, LinearMap.det_comp, LinearMap.det_comp, hD_det]
    have hW_u : IsUnit (LinearMap.det W.toLinearMap) := by
      rw [← LinearMap.det_toMatrix (Pi.basisFun ℤ (Fin m))]
      exact W.isUnit_det (Pi.basisFun ℤ (Fin m)) (Pi.basisFun ℤ (Fin m))
    have hU_u : IsUnit (LinearMap.det U.toLinearMap) := by
      rw [← LinearMap.det_toMatrix (Pi.basisFun ℤ (Fin m))]
      exact U.isUnit_det (Pi.basisFun ℤ (Fin m)) (Pi.basisFun ℤ (Fin m))
    have hW1 : (LinearMap.det W.toLinearMap).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hW_u
    have hU1 : (LinearMap.det U.toLinearMap).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hU_u
    have hprod_abs : ∀ s : Finset (Fin m), (∏ i ∈ s, snf.a i).natAbs = ∏ i ∈ s, (snf.a i).natAbs := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s has ih => rw [Finset.prod_insert has, Finset.prod_insert has, Int.natAbs_mul, ih]
    rw [Int.natAbs_mul, Int.natAbs_mul, hW1, hU1, one_mul, mul_one, hprod_abs]
  have ha_ne : ∀ i : Fin m, snf.a i ≠ 0 := by
    intro i hi
    have h0 : ∏ j : Fin m, (snf.a j).natAbs = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [← hdet_eq] at h0
    exact hdet (Int.natAbs_eq_zero.mp h0)
  let p : Fin m → Submodule ℤ ℤ := fun i => Ideal.span {((snf.a i).natAbs : ℤ)}
  have hmapN : Submodule.map bM'.equivFun.toLinearMap N = Submodule.pi Set.univ p := by
    ext c
    simp only [Submodule.mem_map, Submodule.mem_pi, Set.mem_univ, forall_true_left, p,
      Ideal.mem_span_singleton]
    constructor
    · rintro ⟨x, hxN, rfl⟩ i
      have hdecomp : (⟨x, hxN⟩ : N) = ∑ j : Fin m, (snf.bN.repr ⟨x, hxN⟩ j) • snf.bN j :=
        (snf.bN.sum_repr ⟨x, hxN⟩).symm
      have hx_eq : x = ∑ j : Fin m, (snf.bN.repr ⟨x, hxN⟩ j * snf.a j) • bM' j := by
        have hc0 : x = ∑ j : Fin m, (snf.bN.repr ⟨x, hxN⟩ j) • (snf.bN j : Fin m → ℤ) := by
          have := congrArg (Subtype.val : N → (Fin m → ℤ)) hdecomp
          simpa only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul_of_tower] using this
        refine hc0.trans (Finset.sum_congr rfl fun j _ => ?_)
        rw [snf.snf j, smul_smul]
        simp [bM', he_apply]
      rw [hx_eq, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, LinearEquiv.coe_coe,
        Module.Basis.equivFun_self]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, mul_one]
        exact dvd_mul_of_dvd_right (Int.natAbs_dvd.mpr dvd_rfl) _
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro hc
      have hex : ∀ i : Fin m, ∃ k : ℤ, c i = k * snf.a i := by
        intro i
        have hdvd : snf.a i ∣ c i := dvd_trans (Int.dvd_natAbs.mpr dvd_rfl) (hc i)
        rcases hdvd with ⟨k, hk⟩
        exact ⟨k, by rw [hk, mul_comm]⟩
      choose k hk using hex
      refine ⟨∑ i : Fin m, k i • (snf.bN i : Fin m → ℤ),
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (snf.bN i).2, ?_⟩
      ext i
      rw [map_sum]
      simp only [Finset.sum_apply, LinearEquiv.coe_coe]
      rw [Finset.sum_eq_single i]
      · rw [map_smul, snf.snf i, map_smul]
        have hbi : snf.bM (snf.f i) = bM' i := by simp [bM', he_apply]
        rw [hbi]
        simp only [Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_self, ↓reduceIte,
          mul_one, hk i]
      · intro j _ hj
        rw [map_smul, snf.snf j, map_smul]
        have hbj : snf.bM (snf.f j) = bM' j := by simp [bM', he_apply]
        rw [hbj]
        simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hle1 : N ≤ Submodule.comap bM'.equivFun.toLinearMap (Submodule.pi Set.univ p) := by
    intro x hx
    rw [Submodule.mem_comap, ← hmapN]
    exact Submodule.mem_map_of_mem hx
  have hle2 : Submodule.pi Set.univ p ≤ Submodule.comap bM'.equivFun.symm.toLinearMap N := by
    intro c hc
    rw [← hmapN, Submodule.mem_map] at hc
    rcases hc with ⟨x, hx, rfl⟩
    rw [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact hx
  let qEquiv1 : ((Fin m → ℤ) ⧸ N) ≃ₗ[ℤ] ((Fin m → ℤ) ⧸ Submodule.pi Set.univ p) :=
    LinearEquiv.ofLinearMap
      (Submodule.mapQ N (Submodule.pi Set.univ p) bM'.equivFun.toLinearMap hle1)
      (Submodule.mapQ (Submodule.pi Set.univ p) N bM'.equivFun.symm.toLinearMap hle2)
      (by
        apply LinearMap.ext
        intro q
        refine Submodule.Quotient.induction_on _ q fun c => ?_
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mapQ_apply,
          LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply])
      (by
        apply LinearMap.ext
        intro q
        refine Submodule.Quotient.induction_on _ q fun x => ?_
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mapQ_apply,
          LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply])
  let qEquiv2 : ((Fin m → ℤ) ⧸ Submodule.pi Set.univ p) ≃ₗ[ℤ] (∀ i : Fin m, ℤ ⧸ p i) :=
    Submodule.quotientPi p
  let qEquiv3 : (∀ i : Fin m, ℤ ⧸ p i) ≃ (∀ i : Fin m, ZMod (snf.a i).natAbs) :=
    Equiv.piCongrRight fun i => (Int.quotientSpanNatEquivZMod (snf.a i).natAbs).toEquiv
  let totalEquiv : ((Fin m → ℤ) ⧸ N) ≃ (∀ i : Fin m, ZMod (snf.a i).natAbs) :=
    (qEquiv1.trans qEquiv2).toEquiv.trans qEquiv3
  have hne_i : ∀ i : Fin m, NeZero (snf.a i).natAbs := fun i =>
    ⟨Int.natAbs_ne_zero.mpr (ha_ne i)⟩
  let _ : ∀ i : Fin m, Fintype (ZMod (snf.a i).natAbs) := fun i => by
    have := hne_i i
    infer_instance
  refine ⟨Finite.of_equiv _ totalEquiv.symm, ?_⟩
  rw [Nat.card_congr totalEquiv, Nat.card_pi, hdet_eq]
  refine Finset.prod_congr rfl fun i _ => ?_
  have := hne_i i
  rw [Nat.card_eq_fintype_card, ZMod.card]

/- ### Part 2: The Batyrev–Hofscheier Bijection -/

private def affineEvalLin {d : ℕ} (w : Fin (d + 1) → Lattice d) :
    (Fin (d + 1) → ℤ) →ₗ[ℤ] (Fin (d + 1) → ℤ) :=
  (affineEvalMat w).mulVecLin

private lemma affineEvalLin_apply {d : ℕ} (w : Fin (d + 1) → Lattice d)
    (u : Fin (d + 1) → ℤ) (i : Fin (d + 1)) :
    affineEvalLin w u i = u 0 + ∑ k : Fin d, w i k * u k.succ := by
  simp only [affineEvalLin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    affineEvalMat, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, one_mul]

private lemma det_affineEvalLin {d : ℕ} (w : Fin (d + 1) → Lattice d) :
    LinearMap.det (affineEvalLin w) = (simplexDiffMat w).det := by
  have hmat : LinearMap.toMatrix (Pi.basisFun ℤ (Fin (d + 1))) (Pi.basisFun ℤ (Fin (d + 1)))
      (affineEvalLin w) = affineEvalMat w := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp [affineEvalLin]
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℤ (Fin (d + 1))), hmat,
    det_affineEvalMat_eq_det_simplexDiffMat]

private def oneVec (d : ℕ) : Fin (d + 1) → ℤ := fun _ => 1

private lemma affineEvalLin_single_zero {d : ℕ} (w : Fin (d + 1) → Lattice d) :
    affineEvalLin w (Pi.single 0 1) = oneVec d := by
  ext i
  rw [affineEvalLin_apply]
  simp [oneVec, Fin.succ_ne_zero]

private lemma affineEvalLin_single_succ {d : ℕ} (w : Fin (d + 1) → Lattice d) (k : Fin d) :
    affineEvalLin w (Pi.single k.succ 1) = fun i => w i k := by
  ext i
  rw [affineEvalLin_apply]
  rw [Pi.single_eq_of_ne (Fin.succ_ne_zero k).symm, zero_add, Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    have hne : j.succ ≠ k.succ := fun h => hj (Fin.succ_injective _ h)
    simp [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma det_ne_zero_of_injective_int {m : ℕ}
    (A : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ)) (hinj : Function.Injective A) :
    LinearMap.det A ≠ 0 := by
  let M : Matrix (Fin m) (Fin m) ℤ :=
    LinearMap.toMatrix (Pi.basisFun ℤ (Fin m)) (Pi.basisFun ℤ (Fin m)) A
  have hM : ∀ x, M.mulVec x = A x := by
    intro x
    have := Matrix.toLin_toMatrix (Pi.basisFun ℤ (Fin m)) (Pi.basisFun ℤ (Fin m)) A
    have h1 := LinearMap.congr_fun this x
    simp only [Matrix.toLin_eq_toLin', Matrix.toLin'_apply] at h1
    exact h1
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℤ (Fin m)) A]
  intro hdet0
  let MQ : Matrix (Fin m) (Fin m) ℚ := (Int.castRingHom ℚ).mapMatrix M
  have hMQ0 : MQ.det = 0 := by
    rw [← RingHom.map_det, hdet0, map_zero]
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMQ0
  let D : ℕ := ∏ i : Fin m, (v i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (v i).pos
  let w : Fin m → ℤ := fun i => (v i).num * ((D / (v i).den : ℕ) : ℤ)
  have hw_cast : ∀ i : Fin m, (w i : ℚ) = (D : ℚ) * v i := by
    intro i
    have hd : (v i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hden_ne : ((v i).den : ℚ) ≠ 0 := by exact_mod_cast (v i).pos.ne'
    have hmul : ((D / (v i).den : ℕ) : ℚ) * ((v i).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hd
    calc (w i : ℚ)
        = ((v i).num : ℚ) * ((D / (v i).den : ℕ) : ℚ) := by dsimp only [w]; push_cast; rfl
      _ = ((v i).num : ℚ) * ((D : ℚ) / ((v i).den : ℚ)) := by
            congr 1; exact eq_div_of_mul_eq hden_ne hmul
      _ = (D : ℚ) * (((v i).num : ℚ) / ((v i).den : ℚ)) := by ring
      _ = (D : ℚ) * v i := by rw [Rat.num_div_den]
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hv_ne
    ext i
    have hwi : (w i : ℚ) = 0 := by rw [hw0]; simp
    rw [hw_cast i] at hwi
    exact (mul_eq_zero.mp hwi).resolve_left (by exact_mod_cast hD_pos.ne')
  have hAw0 : A w = 0 := by
    rw [← hM w]
    ext i
    apply Int.cast_injective (α := ℚ)
    simp only [Pi.zero_apply, Int.cast_zero]
    have h1 : ((M.mulVec w i : ℤ) : ℚ) = MQ.mulVec (fun j => (w j : ℚ)) i := by
      simp [MQ, Matrix.mulVec, dotProduct]
    rw [h1]
    have h2 : (fun j => (w j : ℚ)) = (D : ℚ) • v := by
      ext j; simp [hw_cast j]
    rw [h2, Matrix.mulVec_smul, hv_zero, Pi.smul_apply, Pi.zero_apply, smul_zero]
  exact hw_ne (hinj (hAw0.trans (map_zero A).symm))

private lemma injective_of_det_ne_zero_int {m : ℕ}
    (A : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ)) (hdet : LinearMap.det A ≠ 0) :
    Function.Injective A := by
  let M : Matrix (Fin m) (Fin m) ℤ :=
    LinearMap.toMatrix (Pi.basisFun ℤ (Fin m)) (Pi.basisFun ℤ (Fin m)) A
  have hMdet : M.det ≠ 0 := by rwa [LinearMap.det_toMatrix (Pi.basisFun ℤ (Fin m)) A]
  intro x y hxy
  have hsub : A (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hM : M.mulVec (x - y) = A (x - y) := by
    have := Matrix.toLin_toMatrix (Pi.basisFun ℤ (Fin m)) (Pi.basisFun ℤ (Fin m)) A
    have h1 := LinearMap.congr_fun this (x - y)
    simp only [Matrix.toLin_eq_toLin', Matrix.toLin'_apply] at h1
    exact h1
  have hadj : M.det • (x - y) = 0 := by
    calc M.det • (x - y)
        = (M.adjugate * M).mulVec (x - y) := by rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = M.adjugate.mulVec (M.mulVec (x - y)) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hM, hsub, Matrix.mulVec_zero]
  have h0 : x - y = 0 := by
    ext i
    have hi := congrFun hadj i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hMdet
  exact sub_eq_zero.mp h0

private noncomputable def tableEquivOfEquiv {v : ℕ} {H : Type*} [AddCommGroup H]
    (α : H ≃ Fin v) :
    Σ t : Law v, H ≃+ Label t := by
  let op : Table v := fun x y => α (α.symm x + α.symm y)
  have hlaw : abelianLaw op := by
    refine ⟨fun x y z => ?_, fun x y => ?_, α 0, fun x => ?_, fun x => ⟨α (-α.symm x), ?_⟩⟩
    · simp [op, add_assoc]
    · simp [op, add_comm]
    · simp [op]
    · simp [op]
  let t : Law v := ⟨op, hlaw⟩
  refine ⟨t, {
    toFun := α
    invFun := α.symm
    left_inv := α.left_inv
    right_inv := α.right_inv
    map_add' := fun x y => by
      change α (x + y) = op (α x) (α y)
      simp [op] }⟩

private lemma sum_card_filter_smul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [AddCommMonoid β] (f : α → β) :
    ∑ b : β, (Finset.univ.filter fun a : α => f a = b).card • b = ∑ a : α, f a := by
  have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := f) (fun _ _ => Finset.mem_univ _) (fun a => f a)
  rw [← h]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_congr rfl fun a ha => (Finset.mem_filter.mp ha).2, Finset.sum_const]

private noncomputable def mkGenerating {v d : ℕ} {H : Type*} [AddCommGroup H]
    (α : H ≃ Fin v) (χ : Fin (d + 1) → H)
    (hsum : ∑ i : Fin (d + 1), χ i = 0)
    (hgen : AddSubgroup.closure (Set.range χ) = ⊤) :
    Generating v (d + 1) := by
  classical
  let t : Law v := (tableEquivOfEquiv α).1
  let e : H ≃+ Label t := (tableEquivOfEquiv α).2
  let m : Hist v := fun x => (Finset.univ.filter fun i : Fin (d + 1) => (e (χ i) : Fin v) = x).card
  have hmsum : ∑ x : Fin v, m x = d + 1 := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (d + 1))))
      (t := (Finset.univ : Finset (Fin v))) (f := fun i => (e (χ i) : Fin v))
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have hmwt : weight t m = tableZero t := by
    change (∑ x : Label t, m x • x) = (0 : Label t)
    have hf : ∑ x : Label t, m x • x = ∑ i : Fin (d + 1), e (χ i) :=
      sum_card_filter_smul (fun i : Fin (d + 1) => e (χ i))
    rw [hf, ← map_sum, hsum, map_zero]
  have hmgen : generates t m := by
    unfold generates
    have hset : {x : Label t | 0 < m x} = e '' Set.range χ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_range, m]
      constructor
      · intro hpos
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
        exact ⟨χ i, ⟨i, rfl⟩, (Finset.mem_filter.mp hi).2⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    rw [hset]
    change AddSubgroup.closure (e.toAddMonoidHom '' Set.range χ) = ⊤
    rw [← AddMonoidHom.map_closure e.toAddMonoidHom, hgen, AddSubgroup.map_top_of_surjective _ e.surjective]
  exact ⟨⟨t, ⟨m, hmsum, hmwt⟩⟩, hmgen⟩

private lemma mkGenerating_hist {v d : ℕ} {H : Type*} [AddCommGroup H]
    (α : H ≃ Fin v) (χ : Fin (d + 1) → H)
    (hsum : ∑ i, χ i = 0) (hgen : AddSubgroup.closure (Set.range χ) = ⊤) (x : Fin v) :
    (mkGenerating α χ hsum hgen).1.2.1 x =
      (Finset.univ.filter fun i : Fin (d + 1) => α (χ i) = x).card := by
  classical
  unfold mkGenerating
  dsimp only [tableEquivOfEquiv]
  refine Finset.card_bij (fun i _ => i) ?_ (fun _ _ _ _ h => h) ?_
  · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
  · intro i hi; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩, rfl⟩

private noncomputable def mkCodeClass {v d : ℕ} (H : Type*) [AddCommGroup H]
    (hcard : Nat.card H = v) (hv : 0 < v)
    (χ : Fin (d + 1) → H)
    (hsum : ∑ i : Fin (d + 1), χ i = 0)
    (hgen : AddSubgroup.closure (Set.range χ) = ⊤) :
    CodeClass v (d + 1) :=
  have : Finite H := Nat.finite_of_card_ne_zero (by omega)
  Quotient.mk (orbitRelation v (d + 1)) (mkGenerating (Finite.equivFinOfCardEq hcard) χ hsum hgen)

private lemma mkGenerating_rel_of_equiv {v d : ℕ} {H₁ H₂ : Type*} [AddCommGroup H₁] [AddCommGroup H₂]
    (α₁ : H₁ ≃ Fin v) (α₂ : H₂ ≃ Fin v)
    (χ₁ : Fin (d + 1) → H₁) (hsum₁ : ∑ i, χ₁ i = 0) (hgen₁ : AddSubgroup.closure (Set.range χ₁) = ⊤)
    (χ₂ : Fin (d + 1) → H₂) (hsum₂ : ∑ i, χ₂ i = 0) (hgen₂ : AddSubgroup.closure (Set.range χ₂) = ⊤)
    (φ : H₁ ≃+ H₂) (σ : Equiv.Perm (Fin (d + 1))) (hχ : ∀ i, φ (χ₁ i) = χ₂ (σ i)) :
    (orbitRelation v (d + 1)).r
      (mkGenerating α₁ χ₁ hsum₁ hgen₁) (mkGenerating α₂ χ₂ hsum₂ hgen₂) := by
  classical
  let e : Equiv.Perm (Fin v) := (α₁.symm.trans φ.toEquiv).trans α₂
  refine ⟨e, ?_, ?_⟩
  · intro x y
    change α₂ (φ (α₁.symm (α₁ (α₁.symm x + α₁.symm y)))) =
      α₂ (α₂.symm (α₂ (φ (α₁.symm x))) + α₂.symm (α₂ (φ (α₁.symm y))))
    simp [map_add]
  · intro x
    rw [mkGenerating_hist, mkGenerating_hist]
    symm
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hi' : α₁ (χ₁ i) = x := (Finset.mem_filter.mp hi).2
      change α₂ (χ₂ (σ i)) = α₂ (φ (α₁.symm x))
      rw [← hχ i, ← hi', α₁.symm_apply_apply]
    · intro i₁ _ i₂ _ h; exact σ.injective h
    · intro j hj
      have hj' : α₂ (χ₂ j) = α₂ (φ (α₁.symm x)) := (Finset.mem_filter.mp hj).2
      refine ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply j⟩
      have h1 : φ (χ₁ (σ.symm j)) = φ (α₁.symm x) := by
        rw [hχ, σ.apply_symm_apply]
        exact α₂.injective hj'
      have h2 := φ.injective h1
      simpa using congrArg α₁ h2

private lemma mkCodeClass_eq_of_equiv {v d : ℕ} {H₁ H₂ : Type*} [AddCommGroup H₁] [AddCommGroup H₂]
    (hcard₁ : Nat.card H₁ = v) (hcard₂ : Nat.card H₂ = v) (hv : 0 < v)
    (χ₁ : Fin (d + 1) → H₁) (hsum₁ : ∑ i, χ₁ i = 0) (hgen₁ : AddSubgroup.closure (Set.range χ₁) = ⊤)
    (χ₂ : Fin (d + 1) → H₂) (hsum₂ : ∑ i, χ₂ i = 0) (hgen₂ : AddSubgroup.closure (Set.range χ₂) = ⊤)
    (φ : H₁ ≃+ H₂) (σ : Equiv.Perm (Fin (d + 1))) (hχ : ∀ i, φ (χ₁ i) = χ₂ (σ i)) :
    mkCodeClass H₁ hcard₁ hv χ₁ hsum₁ hgen₁ = mkCodeClass H₂ hcard₂ hv χ₂ hsum₂ hgen₂ :=
  Quotient.sound (mkGenerating_rel_of_equiv _ _ χ₁ hsum₁ hgen₁ χ₂ hsum₂ hgen₂ φ σ hχ)

open Classical in
private lemma mkCodeClass_eq_of_label {v d : ℕ} (hv : 0 < v) (g : Generating v (d + 1))
    (χ : Fin (d + 1) → Label g.1.1)
    (hfib : ∀ x : Fin v, (Finset.univ.filter fun i : Fin (d + 1) => (χ i : Fin v) = x).card = g.1.2.1 x)
    (hsum : ∑ i, χ i = 0) (hgen : AddSubgroup.closure (Set.range χ) = ⊤) :
    mkCodeClass (Label g.1.1) (by rw [Nat.card_eq_fintype_card]; exact Fintype.card_fin v) hv χ hsum hgen =
      Quotient.mk (orbitRelation v (d + 1)) g := by
  apply Quotient.sound
  have hcard : Nat.card (Label g.1.1) = v := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_fin v
  let α : Label g.1.1 ≃ Fin v := Finite.equivFinOfCardEq hcard
  let e : Equiv.Perm (Fin v) :=
    { toFun := fun x => α.symm x
      invFun := fun y => α y
      left_inv := α.apply_symm_apply
      right_inv := α.symm_apply_apply }
  refine ⟨e, ?_, ?_⟩
  · intro x y
    change α.symm (α (α.symm x + α.symm y)) = g.1.1.1 (α.symm x) (α.symm y)
    rw [α.symm_apply_apply]
    rfl
  · intro x
    rw [← hfib (e x), mkGenerating_hist]
    refine Finset.card_bij (fun i _ => i) ?_ ?_ ?_
    · intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hi' : (χ i : Label g.1.1) = α.symm x := (Finset.mem_filter.mp hi).2
      change α (χ i) = x
      rw [hi', α.apply_symm_apply]
    · intro _ _ _ _ h; exact h
    · intro i hi
      have hi' : α (χ i) = x := (Finset.mem_filter.mp hi).2
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, rfl⟩
      change (χ i : Label g.1.1) = α.symm x
      rw [← hi', α.symm_apply_apply]

private noncomputable def tupleToCode {v d : ℕ} (hv : 0 < v)
    (w : Fin (d + 1) → Lattice d) (hdet : (simplexDiffMat w).det.natAbs = v) :
    CodeClass v (d + 1) := by
  let A := affineEvalLin w
  have hdetA : LinearMap.det A ≠ 0 := by
    rw [det_affineEvalLin]
    intro h0
    rw [h0] at hdet
    simp at hdet
    omega
  have hcard : Nat.card ((Fin (d + 1) → ℤ) ⧸ LinearMap.range A) = v := by
    rw [(card_quotient_range_eq_natAbs_det A hdetA).2, det_affineEvalLin, hdet]
  let χ : Fin (d + 1) → ((Fin (d + 1) → ℤ) ⧸ LinearMap.range A) :=
    fun i => Submodule.Quotient.mk (Pi.single i (1 : ℤ))
  have hsum : ∑ i : Fin (d + 1), χ i = 0 := by
    change ∑ i : Fin (d + 1), (LinearMap.range A).mkQ (Pi.single i (1 : ℤ)) = 0
    rw [← map_sum]
    have h1 : ∑ i : Fin (d + 1), Pi.single i (1 : ℤ) = oneVec d := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [oneVec]
      · intro i _ hi; simp [Pi.single_eq_of_ne (Ne.symm hi)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨Pi.single 0 1, affineEvalLin_single_zero w⟩
  have hgen : AddSubgroup.closure (Set.range χ) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    refine Submodule.Quotient.induction_on _ q fun c => ?_
    have hc : c = ∑ i : Fin (d + 1), c i • Pi.single i (1 : ℤ) := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne (Ne.symm hi)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmk : (Submodule.Quotient.mk c : (Fin (d + 1) → ℤ) ⧸ LinearMap.range A) =
        ∑ i : Fin (d + 1), c i • χ i := by
      change (LinearMap.range A).mkQ c = _
      conv_lhs => rw [hc]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => map_zsmul (LinearMap.range A).mkQ (c i) _
    rw [hmk]
    exact (AddSubgroup.closure (Set.range χ)).sum_mem fun i _ =>
      (AddSubgroup.closure (Set.range χ)).zsmul_mem (AddSubgroup.subset_closure ⟨i, rfl⟩) (c i)
  exact mkCodeClass ((Fin (d + 1) → ℤ) ⧸ LinearMap.range A) hcard hv χ hsum hgen

private lemma tupleToCode_perm {v d : ℕ} (hv : 0 < v)
    (w : Fin (d + 1) → Lattice d) (σ : Equiv.Perm (Fin (d + 1)))
    (hdet : (simplexDiffMat w).det.natAbs = v)
    (hdet' : (simplexDiffMat (w ∘ σ)).det.natAbs = v) :
    tupleToCode hv (w ∘ σ) hdet' = tupleToCode hv w hdet := by
  let P : (Fin (d + 1) → ℤ) ≃ₗ[ℤ] (Fin (d + 1) → ℤ) := LinearEquiv.funCongrLeft ℤ ℤ σ
  have hP_range : Submodule.map P.toLinearMap (LinearMap.range (affineEvalLin w)) =
      LinearMap.range (affineEvalLin (w ∘ σ)) := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨u, ?_⟩
      ext i
      simp [P, affineEvalLin_apply]
    · rintro ⟨u, rfl⟩
      refine ⟨affineEvalLin w u, ⟨u, rfl⟩, ?_⟩
      ext i
      simp [P, affineEvalLin_apply]
  have hle1 : LinearMap.range (affineEvalLin w) ≤
      Submodule.comap P.toLinearMap (LinearMap.range (affineEvalLin (w ∘ σ))) := by
    intro x hx; rw [Submodule.mem_comap, ← hP_range]; exact Submodule.mem_map_of_mem hx
  have hle2 : LinearMap.range (affineEvalLin (w ∘ σ)) ≤
      Submodule.comap P.symm.toLinearMap (LinearMap.range (affineEvalLin w)) := by
    intro y hy
    rw [← hP_range, Submodule.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact hx
  let φ : ((Fin (d + 1) → ℤ) ⧸ LinearMap.range (affineEvalLin w)) ≃ₗ[ℤ]
      ((Fin (d + 1) → ℤ) ⧸ LinearMap.range (affineEvalLin (w ∘ σ))) :=
    LinearEquiv.ofLinearMap
      (Submodule.mapQ _ _ P.toLinearMap hle1)
      (Submodule.mapQ _ _ P.symm.toLinearMap hle2)
      (by
        apply LinearMap.ext; intro q; refine Submodule.Quotient.induction_on _ q fun y => ?_
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mapQ_apply,
          LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply])
      (by
        apply LinearMap.ext; intro q; refine Submodule.Quotient.induction_on _ q fun x => ?_
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mapQ_apply,
          LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply])
  symm
  refine mkCodeClass_eq_of_equiv _ _ hv _ _ _ _ _ _ φ.toAddEquiv σ.symm fun i => ?_
  change Submodule.Quotient.mk (P (Pi.single i (1 : ℤ))) =
    Submodule.Quotient.mk (Pi.single (σ.symm i) (1 : ℤ))
  congr 1
  ext j
  simp only [P, LinearEquiv.funCongrLeft_apply]
  by_cases hj : j = σ.symm i
  · subst hj; simp
  · have hσj : σ j ≠ i := fun h => hj (by rw [← h, σ.symm_apply_apply])
    simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hσj]

private lemma range_affineEvalLin_affineEquiv {d : ℕ}
    (e : Lattice d ≃ᵃ[ℤ] Lattice d) (w : Fin (d + 1) → Lattice d) :
    LinearMap.range (affineEvalLin (e ∘ w)) = LinearMap.range (affineEvalLin w) := by
  have hsub : ∀ (f : Lattice d ≃ᵃ[ℤ] Lattice d) (w₀ : Fin (d + 1) → Lattice d),
      LinearMap.range (affineEvalLin (f ∘ w₀)) ≤ LinearMap.range (affineEvalLin w₀) := by
    intro f w₀ y hy
    rcases hy with ⟨u, rfl⟩
    let L : Lattice d ≃ₗ[ℤ] Lattice d := f.linear
    let b : Lattice d := f 0
    have hf : ∀ x : Lattice d, f x = b + L x := by
      intro x
      have := f.map_vadd 0 x
      simpa [b, L, add_comm] using this
    let M : Matrix (Fin d) (Fin d) ℤ :=
      LinearMap.toMatrix (Pi.basisFun ℤ (Fin d)) (Pi.basisFun ℤ (Fin d)) L.toLinearMap
    have hL : ∀ x : Lattice d, L x = M.mulVec x := by
      intro x
      have := Matrix.toLin_toMatrix (Pi.basisFun ℤ (Fin d)) (Pi.basisFun ℤ (Fin d)) L.toLinearMap
      have h1 := LinearMap.congr_fun this x
      simp only [Matrix.toLin_eq_toLin', Matrix.toLin'_apply] at h1
      exact h1.symm
    let u' : Fin (d + 1) → ℤ :=
      Fin.cons (u 0 + ∑ k : Fin d, b k * u k.succ) (fun j => ∑ k : Fin d, M k j * u k.succ)
    refine ⟨u', ?_⟩
    ext i
    rw [affineEvalLin_apply, affineEvalLin_apply]
    simp only [u', Fin.cons_zero, Fin.cons_succ, Function.comp_apply, hf (w₀ i), Pi.add_apply, hL (w₀ i)]
    simp only [add_mul, Finset.sum_add_distrib, Matrix.mulVec, dotProduct]
    rw [add_assoc]
    congr 1
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  refine le_antisymm (hsub e w) ?_
  have hcomp : e.symm ∘ (e ∘ w) = w := by ext i k; simp
  have := hsub e.symm (e ∘ w)
  rwa [hcomp] at this

private lemma tupleToCode_affineEquiv {v d : ℕ} (hv : 0 < v)
    (e : Lattice d ≃ᵃ[ℤ] Lattice d) (w : Fin (d + 1) → Lattice d)
    (hdet : (simplexDiffMat w).det.natAbs = v)
    (hdet' : (simplexDiffMat (e ∘ w)).det.natAbs = v) :
    tupleToCode hv (e ∘ w) hdet' = tupleToCode hv w hdet := by
  have hrange := range_affineEvalLin_affineEquiv e w
  let φ : ((Fin (d + 1) → ℤ) ⧸ LinearMap.range (affineEvalLin (e ∘ w))) ≃ₗ[ℤ]
      ((Fin (d + 1) → ℤ) ⧸ LinearMap.range (affineEvalLin w)) :=
    Submodule.quotEquivOfEq _ _ hrange
  refine mkCodeClass_eq_of_equiv _ _ hv _ _ _ _ _ _ φ.toAddEquiv (Equiv.refl _) fun i => ?_
  rfl

private noncomputable def liftAffineEquivReal {d : ℕ} (e : Lattice d ≃ᵃ[ℤ] Lattice d) :
    (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ) := by
  let L : Lattice d ≃ₗ[ℤ] Lattice d := e.linear
  let M : Matrix (Fin d) (Fin d) ℤ :=
    LinearMap.toMatrix (Pi.basisFun ℤ (Fin d)) (Pi.basisFun ℤ (Fin d)) L.toLinearMap
  let M' : Matrix (Fin d) (Fin d) ℤ :=
    LinearMap.toMatrix (Pi.basisFun ℤ (Fin d)) (Pi.basisFun ℤ (Fin d)) L.symm.toLinearMap
  have hMM' : M * M' = 1 := by
    rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id]
  have hM'M : M' * M = 1 := by
    rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id]
  let MR : Matrix (Fin d) (Fin d) ℝ := (Int.castRingHom ℝ).mapMatrix M
  let MR' : Matrix (Fin d) (Fin d) ℝ := (Int.castRingHom ℝ).mapMatrix M'
  have hMR1 : MR * MR' = 1 := by
    dsimp only [MR, MR']; rw [← map_mul, hMM', map_one]
  have hMR2 : MR' * MR = 1 := by
    dsimp only [MR, MR']; rw [← map_mul, hM'M, map_one]
  let LR : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofLinearMap MR.mulVecLin MR'.mulVecLin
      (by apply LinearMap.ext; intro x; simp [Matrix.mulVec_mulVec, hMR1])
      (by apply LinearMap.ext; intro x; simp [Matrix.mulVec_mulVec, hMR2])
  exact LR.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (Fin d → ℝ) (embLat (e 0)))

private lemma liftAffineEquivReal_embLat {d : ℕ} (e : Lattice d ≃ᵃ[ℤ] Lattice d) (x : Lattice d) :
    liftAffineEquivReal e (embLat x) = embLat (e x) := by
  let L : Lattice d ≃ₗ[ℤ] Lattice d := e.linear
  let M : Matrix (Fin d) (Fin d) ℤ :=
    LinearMap.toMatrix (Pi.basisFun ℤ (Fin d)) (Pi.basisFun ℤ (Fin d)) L.toLinearMap
  have hL : L x = M.mulVec x := by
    have := Matrix.toLin_toMatrix (Pi.basisFun ℤ (Fin d)) (Pi.basisFun ℤ (Fin d)) L.toLinearMap
    have h1 := LinearMap.congr_fun this x
    simp only [Matrix.toLin_eq_toLin', Matrix.toLin'_apply] at h1
    exact h1.symm
  have he : e x = e 0 + L x := by
    have := e.map_vadd 0 x
    simpa [L, add_comm] using this
  ext i
  change embLat (e 0) i + (((Int.castRingHom ℝ).mapMatrix M).mulVec (embLat x)) i = embLat (e x) i
  simp only [embLat, he, hL, Pi.add_apply, Int.cast_add, Matrix.mulVec, dotProduct,
    RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom, Int.cast_sum, Int.cast_mul]

private lemma liftAffineEquivReal_hull {d : ℕ} (e : Lattice d ≃ᵃ[ℤ] Lattice d) (P Q : Points d)
    (he : ∀ x, x ∈ P ↔ e x ∈ Q) :
    liftAffineEquivReal e '' hull P = hull Q := by
  unfold hull
  change (liftAffineEquivReal e).toAffineMap '' convexHull ℝ _ = _
  rw [(liftAffineEquivReal e).toAffineMap.image_convexHull]
  congr 1
  ext y
  simp only [Set.mem_image, Finset.mem_coe, AffineEquiv.coe_toAffineMap]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨e x, (he x).mp hx, (liftAffineEquivReal_embLat e x).symm⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨embLat (e.symm z), ⟨e.symm z, ?_, rfl⟩, ?_⟩
    · rw [he (e.symm z), e.apply_symm_apply]; exact hz
    · rw [liftAffineEquivReal_embLat, e.apply_symm_apply]; rfl

private lemma simplex_witness_of_mem {d v : ℕ} {c : Quotient (latticeEquiv d)}
    (hc : c ∈ simplexLayer d v) :
    ∃ (P : Points d) (w : Fin (d + 1) → Lattice d),
      Quotient.mk (latticeEquiv d) P = c ∧
      (∀ x : Lattice d, x ∈ P ↔ embLat x ∈ hull P) ∧
      hull (Finset.univ.image w) = hull P ∧
      (simplexDiffMat w).det.natAbs = v := by
  rcases hc with ⟨⟨P₀, hP₀_mk, hP₀_lat, -, -⟩, P, T, hP_mk, hP_vol, hT_card, hT_hull⟩
  have hrel : (latticeEquiv d).r P₀ P := Quotient.exact (hP₀_mk.trans hP_mk.symm)
  rcases hrel with ⟨e, he⟩
  have hP_lat : ∀ x : Lattice d, x ∈ P ↔ embLat x ∈ hull P := by
    intro x
    have h1 := (he (e.symm x)).symm
    rw [e.apply_symm_apply] at h1
    rw [h1, hP₀_lat (e.symm x)]
    have hhull := liftAffineEquivReal_hull e P₀ P he
    rw [← hhull]
    constructor
    · intro hx; exact ⟨embLat (e.symm x), hx, by rw [liftAffineEquivReal_embLat, e.apply_symm_apply]⟩
    · rintro ⟨y, hy, hyx⟩
      have hye : y = embLat (e.symm x) := (liftAffineEquivReal e).injective
        (hyx.trans (by rw [liftAffineEquivReal_embLat, e.apply_symm_apply]))
      change embLat (e.symm x) ∈ hull P₀
      rwa [← hye]
  let eT : Fin (d + 1) ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT_card])).symm
  let w : Fin (d + 1) → Lattice d := fun i => (eT i).1
  have himg : Finset.univ.image w = T := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, w]
    constructor
    · rintro ⟨i, rfl⟩; exact (eT i).2
    · intro hx; exact ⟨eT.symm ⟨x, hx⟩, by simp⟩
  have hdet_eq : (simplexDiffMat w).det.natAbs = v := by
    have hvol : normVolume (Finset.univ.image w) = normVolume P := by
      unfold normVolume
      rw [himg, hT_hull]
    rw [normVolume_simplex_eq_natAbs_det w, hP_vol] at hvol
    exact_mod_cast hvol
  exact ⟨P, w, hP_mk, hP_lat, himg ▸ hT_hull, hdet_eq⟩

private noncomputable def simplexToCode (v d : ℕ) (hv : 0 < v) (c : ↥(simplexLayer d v)) :
    CodeClass v (d + 1) :=
  let h := simplex_witness_of_mem c.2
  tupleToCode hv h.choose_spec.choose h.choose_spec.choose_spec.2.2.2

private lemma simplexToCode_eq {v d : ℕ} (hv : 0 < v) (c : ↥(simplexLayer d v))
    (P : Points d) (w : Fin (d + 1) → Lattice d)
    (hmk : Quotient.mk (latticeEquiv d) P = c.1)
    (hhull : hull (Finset.univ.image w) = hull P)
    (hdet : (simplexDiffMat w).det.natAbs = v) :
    simplexToCode v d hv c = tupleToCode hv w hdet := by
  let h := simplex_witness_of_mem c.2
  set P₀ := h.choose
  set w₀ := h.choose_spec.choose
  have hmk₀ : Quotient.mk (latticeEquiv d) P₀ = c.1 := h.choose_spec.choose_spec.1
  have hhull₀ : hull (Finset.univ.image w₀) = hull P₀ := h.choose_spec.choose_spec.2.2.1
  have hdet₀ : (simplexDiffMat w₀).det.natAbs = v := h.choose_spec.choose_spec.2.2.2
  change tupleToCode hv w₀ hdet₀ = tupleToCode hv w hdet
  have hrel : (latticeEquiv d).r P₀ P := Quotient.exact (hmk₀.trans hmk.symm)
  rcases hrel with ⟨e, he⟩
  have hdet₀_ne : (simplexDiffMat w₀).det ≠ 0 := by
    intro h0; rw [h0] at hdet₀; simp at hdet₀; omega
  have hdet_ne : (simplexDiffMat w).det ≠ 0 := by
    intro h0; rw [h0] at hdet; simp at hdet; omega
  have hhull_e : liftAffineEquivReal e '' hull (Finset.univ.image w₀) = hull (Finset.univ.image w) := by
    rw [hhull₀, hhull, liftAffineEquivReal_hull e P₀ P he]
  have hext_e : Set.range (embLat ∘ (e ∘ w₀)) = Set.range (embLat ∘ w) := by
    have h1 := extremePoints_hull_simplex w₀ hdet₀_ne
    have h2 := extremePoints_hull_simplex w hdet_ne
    have hΦ_comb : ∀ (a b : ℝ) (u₁ u₂ : Fin d → ℝ), a + b = 1 →
        liftAffineEquivReal e (a • u₁ + b • u₂) =
          a • liftAffineEquivReal e u₁ + b • liftAffineEquivReal e u₂ := by
      intro a b u₁ u₂ hab
      have hL : ∀ y, liftAffineEquivReal e y =
          embLat (e 0) + (liftAffineEquivReal e).linear y := fun y => by
        have := (liftAffineEquivReal e).map_vadd 0 y
        simp only [vadd_eq_add, add_zero] at this
        rw [this, add_comm]
        rw [show (0 : Fin d → ℝ) = embLat 0 by ext i; simp [embLat], liftAffineEquivReal_embLat]
      rw [hL, hL, hL, map_add, map_smul, map_smul]
      have h0 : embLat (e 0) = (a + b) • embLat (e 0) := by rw [hab, one_smul]
      nth_rw 1 [h0]
      module
    have hext_img : Set.extremePoints ℝ (liftAffineEquivReal e '' hull (Finset.univ.image w₀)) =
        liftAffineEquivReal e '' Set.extremePoints ℝ (hull (Finset.univ.image w₀)) := by
      ext z
      constructor
      · intro hz
        refine ⟨(liftAffineEquivReal e).symm z, ⟨?_, fun y₁ hy₁ y₂ hy₂ hopen => ?_⟩,
          (liftAffineEquivReal e).apply_symm_apply z⟩
        · rcases hz.1 with ⟨u, hu, rfl⟩; simpa using hu
        · have hopen' : z ∈ openSegment ℝ (liftAffineEquivReal e y₁) (liftAffineEquivReal e y₂) := by
            rcases hopen with ⟨a, b, ha, hb, hab, heq⟩
            refine ⟨a, b, ha, hb, hab, ?_⟩
            rw [← hΦ_comb a b y₁ y₂ hab, heq, (liftAffineEquivReal e).apply_symm_apply]
          have h1' := hz.2 ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩ hopen'
          exact (liftAffineEquivReal e).injective (h1'.trans ((liftAffineEquivReal e).apply_symm_apply z).symm)
      · rintro ⟨u, hu, rfl⟩
        refine ⟨⟨u, hu.1, rfl⟩, fun y₁ hy₁ y₂ hy₂ hopen => ?_⟩
        rcases hy₁ with ⟨u₁, hu₁, rfl⟩
        rcases hy₂ with ⟨u₂, hu₂, rfl⟩
        have hopen' : u ∈ openSegment ℝ u₁ u₂ := by
          rcases hopen with ⟨a, b, ha, hb, hab, heq⟩
          refine ⟨a, b, ha, hb, hab, ?_⟩
          exact (liftAffineEquivReal e).injective (by rw [hΦ_comb a b u₁ u₂ hab, heq])
        exact congrArg (liftAffineEquivReal e) (hu.2 hu₁ hu₂ hopen')
    rw [← h2, ← hhull_e, hext_img, h1]
    ext z
    simp only [Set.mem_range, Set.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨embLat (w₀ i), ⟨i, rfl⟩, liftAffineEquivReal_embLat e (w₀ i)⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (liftAffineEquivReal_embLat e (w₀ i)).symm⟩
  have hrange_eq : Set.range (e ∘ w₀) = Set.range w := by
    ext x
    simp only [Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩
      have hx : embLat (e (w₀ i)) ∈ Set.range (embLat ∘ w) := by
        rw [← hext_e]; exact ⟨i, rfl⟩
      rcases hx with ⟨j, hj⟩
      exact ⟨j, by ext k; exact Int.cast_injective (congrFun hj k)⟩
    · rintro ⟨j, rfl⟩
      have hx : embLat (w j) ∈ Set.range (embLat ∘ (e ∘ w₀)) := by
        rw [hext_e]; exact ⟨j, rfl⟩
      rcases hx with ⟨i, hi⟩
      exact ⟨i, by ext k; exact Int.cast_injective (congrFun hi k)⟩
  have hw_inj : ∀ (u : Fin (d + 1) → Lattice d), (simplexDiffMat u).det ≠ 0 → Function.Injective u := by
    intro u hdu i j hij
    by_contra hne
    have hdetA : LinearMap.det (affineEvalLin u) ≠ 0 := by rwa [det_affineEvalLin]
    have hA_row : affineEvalMat u i = affineEvalMat u j := by
      ext k; refine Fin.cases rfl (fun k' => by simp [affineEvalMat, hij]) k
    have hdet0 : (affineEvalMat u).det = 0 := Matrix.det_zero_of_row_eq hne hA_row
    rw [det_affineEvalMat_eq_det_simplexDiffMat] at hdet0
    exact hdu hdet0
  have hew₀_inj : Function.Injective (e ∘ w₀) := e.injective.comp (hw_inj w₀ hdet₀_ne)
  have hw_inj' : Function.Injective w := hw_inj w hdet_ne
  have hex_σ : ∀ i : Fin (d + 1), ∃ j : Fin (d + 1), w j = e (w₀ i) := by
    intro i
    have : e (w₀ i) ∈ Set.range w := by rw [← hrange_eq]; exact ⟨i, rfl⟩
    exact this
  choose σf hσf using hex_σ
  have hσf_inj : Function.Injective σf := by
    intro i₁ i₂ h
    exact hew₀_inj (by change e (w₀ i₁) = e (w₀ i₂); rw [← hσf i₁, ← hσf i₂, h])
  let σ : Equiv.Perm (Fin (d + 1)) :=
    Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hσf_inj)
  have hcomp : e ∘ w₀ = w ∘ σ := by
    ext i k
    exact congrFun (hσf i).symm k
  have hdet_e : (simplexDiffMat (e ∘ w₀)).det.natAbs = v := by
    have hrange := range_affineEvalLin_affineEquiv e w₀
    have hdetA₀ : LinearMap.det (affineEvalLin w₀) ≠ 0 := by rwa [det_affineEvalLin]
    have h1 := (card_quotient_range_eq_natAbs_det (affineEvalLin w₀) hdetA₀).2
    have hdetAe : LinearMap.det (affineEvalLin (e ∘ w₀)) ≠ 0 := by
      rw [det_affineEvalLin]
      have hAe_inj : Function.Injective (affineEvalLin (e ∘ w₀)) := by
        intro u₁ u₂ hu
        have h1' : affineEvalLin (w ∘ σ) u₁ = affineEvalLin (w ∘ σ) u₂ := by rwa [← hcomp]
        have h2' : ∀ i, affineEvalLin w u₁ (σ i) = affineEvalLin w u₂ (σ i) := by
          intro i; simpa [affineEvalLin_apply] using congrFun h1' i
        have h3' : affineEvalLin w u₁ = affineEvalLin w u₂ := by
          ext j; have := h2' (σ.symm j); simpa using this
        exact injective_of_det_ne_zero_int (affineEvalLin w) (by rwa [det_affineEvalLin]) h3'
      have := det_ne_zero_of_injective_int (affineEvalLin (e ∘ w₀)) hAe_inj
      rwa [det_affineEvalLin] at this
    have h2 := (card_quotient_range_eq_natAbs_det (affineEvalLin (e ∘ w₀)) hdetAe).2
    rw [hrange, h1, det_affineEvalLin, hdet₀] at h2
    rw [det_affineEvalLin] at h2
    exact h2.symm
  have hdet_σ : (simplexDiffMat (w ∘ σ)).det.natAbs = v := by rwa [← hcomp]
  rw [← tupleToCode_affineEquiv hv e w₀ hdet₀ hdet_e]
  have hrew : tupleToCode hv (e ∘ w₀) hdet_e = tupleToCode hv (w ∘ σ) hdet_σ := by
    congr 1
  rw [hrew, tupleToCode_perm hv w σ hdet hdet_σ]

private lemma simplexToCode_injective (v d : ℕ) (hv : 0 < v) :
    Function.Injective (simplexToCode v d hv) := by
  classical
  intro c₁ c₂ heq
  obtain ⟨P₁, w₁, hmk₁, hlat₁, hhull₁, hdet₁⟩ := simplex_witness_of_mem c₁.2
  obtain ⟨P₂, w₂, hmk₂, hlat₂, hhull₂, hdet₂⟩ := simplex_witness_of_mem c₂.2
  rw [simplexToCode_eq hv c₁ P₁ w₁ hmk₁ hhull₁ hdet₁,
    simplexToCode_eq hv c₂ P₂ w₂ hmk₂ hhull₂ hdet₂] at heq
  have hdet₁_ne : LinearMap.det (affineEvalLin w₁) ≠ 0 := by
    rw [det_affineEvalLin]; intro h0; rw [h0] at hdet₁; simp at hdet₁; omega
  have hdet₂_ne : LinearMap.det (affineEvalLin w₂) ≠ 0 := by
    rw [det_affineEvalLin]; intro h0; rw [h0] at hdet₂; simp at hdet₂; omega
  let H₁ := (Fin (d + 1) → ℤ) ⧸ LinearMap.range (affineEvalLin w₁)
  let H₂ := (Fin (d + 1) → ℤ) ⧸ LinearMap.range (affineEvalLin w₂)
  have hfin₁ : Finite H₁ := (card_quotient_range_eq_natAbs_det _ hdet₁_ne).1
  have hfin₂ : Finite H₂ := (card_quotient_range_eq_natAbs_det _ hdet₂_ne).1
  have hcard₁ : Nat.card H₁ = v := by
    rw [(card_quotient_range_eq_natAbs_det _ hdet₁_ne).2, det_affineEvalLin, hdet₁]
  have hcard₂ : Nat.card H₂ = v := by
    rw [(card_quotient_range_eq_natAbs_det _ hdet₂_ne).2, det_affineEvalLin, hdet₂]
  let α₁ : H₁ ≃ Fin v := Finite.equivFinOfCardEq hcard₁
  let α₂ : H₂ ≃ Fin v := Finite.equivFinOfCardEq hcard₂
  let χ₁ : Fin (d + 1) → H₁ := fun i => Submodule.Quotient.mk (Pi.single i (1 : ℤ))
  let χ₂ : Fin (d + 1) → H₂ := fun i => Submodule.Quotient.mk (Pi.single i (1 : ℤ))
  have hrel := Quotient.exact heq
  rcases hrel with ⟨ePerm, hresp, hhist⟩
  let φ : H₁ ≃+ H₂ :=
    { toFun := fun x => α₂.symm (ePerm (α₁ x))
      invFun := fun y => α₁.symm (ePerm.symm (α₂ y))
      left_inv := fun x => by simp
      right_inv := fun y => by simp
      map_add' := fun x y => by
        have h := hresp (α₁ x) (α₁ y)
        change α₂.symm (ePerm (α₁ (x + y))) = α₂.symm (ePerm (α₁ x)) + α₂.symm (ePerm (α₁ y))
        have h1 : α₁ (x + y) = α₁ (α₁.symm (α₁ x) + α₁.symm (α₁ y)) := by simp
        rw [h1]
        have h2 : ePerm (α₁ (α₁.symm (α₁ x) + α₁.symm (α₁ y))) =
            α₂ (α₂.symm (ePerm (α₁ x)) + α₂.symm (ePerm (α₁ y))) := h
        rw [h2, α₂.symm_apply_apply] }
  have hfib_eq : ∀ y : H₂,
      (Finset.univ.filter fun i : Fin (d + 1) => φ (χ₁ i) = y).card =
        (Finset.univ.filter fun j : Fin (d + 1) => χ₂ j = y).card := by
    intro y
    have h1 := hhist (ePerm.symm (α₂ y))
    rw [ePerm.apply_symm_apply, mkGenerating_hist, mkGenerating_hist] at h1
    have hs1 : (Finset.univ.filter fun i : Fin (d + 1) => φ (χ₁ i) = y) =
        (Finset.univ.filter fun i : Fin (d + 1) => α₁ (χ₁ i) = ePerm.symm (α₂ y)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi
        change α₂.symm (ePerm (α₁ (χ₁ i))) = y at hi
        have := congrArg α₂ hi
        rw [α₂.apply_symm_apply] at this
        simp [← this]
      · intro hi
        change α₂.symm (ePerm (α₁ (χ₁ i))) = y
        rw [hi, ePerm.apply_symm_apply, α₂.symm_apply_apply]
    have hs2 : (Finset.univ.filter fun j : Fin (d + 1) => χ₂ j = y) =
        (Finset.univ.filter fun j : Fin (d + 1) => α₂ (χ₂ j) = α₂ y) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_eq_iff_eq]
    rw [hs1, hs2]
    convert h1.symm using 2
  let _ : Fintype H₂ := Fintype.ofFinite H₂
  let fiberEquiv : ∀ y : H₂,
      {i : Fin (d + 1) // φ (χ₁ i) = y} ≃ {j : Fin (d + 1) // χ₂ j = y} := fun y =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact hfib_eq y)
  let σ : Equiv.Perm (Fin (d + 1)) :=
    ((Equiv.sigmaFiberEquiv (fun i => φ (χ₁ i))).symm.trans
      (Equiv.sigmaCongrRight fiberEquiv)).trans (Equiv.sigmaFiberEquiv χ₂)
  have hφχ : ∀ i : Fin (d + 1), φ (χ₁ i) = χ₂ (σ i) := by
    intro i
    change φ (χ₁ i) = χ₂ ((fiberEquiv (φ (χ₁ i)) ⟨i, rfl⟩).1)
    exact (fiberEquiv (φ (χ₁ i)) ⟨i, rfl⟩).2.symm
  let w₂' : Fin (d + 1) → Lattice d := w₂ ∘ σ
  have hrange_eq : LinearMap.range (affineEvalLin w₁) = LinearMap.range (affineEvalLin w₂') := by
    let Pσ : (Fin (d + 1) → ℤ) ≃ₗ[ℤ] (Fin (d + 1) → ℤ) := LinearEquiv.funCongrLeft ℤ ℤ σ
    have hPσ_symm : ∀ c j, Pσ.symm c j = c (σ.symm j) := fun _ _ => rfl
    have hP_range : ∀ c : Fin (d + 1) → ℤ,
        c ∈ LinearMap.range (affineEvalLin w₂') ↔ Pσ.symm c ∈ LinearMap.range (affineEvalLin w₂) := by
      intro c
      simp only [LinearMap.mem_range]
      constructor
      · rintro ⟨u, hu⟩
        refine ⟨u, ?_⟩
        ext j
        have := congrFun hu (σ.symm j)
        rw [hPσ_symm, affineEvalLin_apply]
        simp only [affineEvalLin_apply, w₂', Function.comp_apply, σ.apply_symm_apply] at this
        exact this
      · rintro ⟨u, hu⟩
        refine ⟨u, ?_⟩
        ext i
        have := congrFun hu (σ i)
        rw [hPσ_symm, σ.symm_apply_apply] at this
        simpa only [affineEvalLin_apply, w₂', Function.comp_apply] using this
    ext c
    rw [hP_range c, ← Submodule.Quotient.mk_eq_zero, ← Submodule.Quotient.mk_eq_zero]
    have hmk : φ (Submodule.Quotient.mk c) = Submodule.Quotient.mk (Pσ.symm c) := by
      have hc : c = ∑ i : Fin (d + 1), c i • Pi.single i (1 : ℤ) := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hi; simp [Pi.single_eq_of_ne (Ne.symm hi)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hc2 : Pσ.symm c = ∑ i : Fin (d + 1), c i • Pi.single (σ i) (1 : ℤ) := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single (σ.symm j)]
        · simp [hPσ_symm]
        · intro i _ hi
          have hne : j ≠ σ i := fun h => hi (by rw [h, σ.symm_apply_apply])
          simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      change φ ((LinearMap.range (affineEvalLin w₁)).mkQ c) =
        (LinearMap.range (affineEvalLin w₂)).mkQ (Pσ.symm c)
      conv_lhs => rw [hc]
      conv_rhs => rw [hc2]
      rw [map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, map_zsmul, map_zsmul]
      exact congrArg (c i • ·) (hφχ i)
    rw [← hmk]
    exact ⟨fun h => by rw [h, map_zero], fun h => φ.injective (h.trans (map_zero φ).symm)⟩
  have hA₁_inj := injective_of_det_ne_zero_int (affineEvalLin w₁) hdet₁_ne
  have hA₂'_inj : Function.Injective (affineEvalLin w₂') := by
    intro u₁ u₂ hu
    have h1 : ∀ i, affineEvalLin w₂ u₁ (σ i) = affineEvalLin w₂ u₂ (σ i) := by
      intro i; simpa [affineEvalLin_apply, w₂'] using congrFun hu i
    have h2 : affineEvalLin w₂ u₁ = affineEvalLin w₂ u₂ := by
      ext j; simpa using h1 (σ.symm j)
    exact injective_of_det_ne_zero_int (affineEvalLin w₂) hdet₂_ne h2
  let U : (Fin (d + 1) → ℤ) ≃ₗ[ℤ] (Fin (d + 1) → ℤ) :=
    ((LinearEquiv.ofInjective (affineEvalLin w₁) hA₁_inj).trans
      (LinearEquiv.ofEq _ _ hrange_eq)).trans
      (LinearEquiv.ofInjective (affineEvalLin w₂') hA₂'_inj).symm
  have hAU : ∀ u, affineEvalLin w₂' (U u) = affineEvalLin w₁ u := by
    intro u
    have h := (LinearEquiv.ofInjective (affineEvalLin w₂') hA₂'_inj).apply_symm_apply
      ((LinearEquiv.ofEq _ _ hrange_eq) ((LinearEquiv.ofInjective (affineEvalLin w₁) hA₁_inj) u))
    exact congrArg Subtype.val h
  have hAUsymm : ∀ u, affineEvalLin w₁ (U.symm u) = affineEvalLin w₂' u := by
    intro u
    have := hAU (U.symm u)
    rw [U.apply_symm_apply] at this
    exact this.symm
  have hU0 : U (Pi.single 0 1) = Pi.single 0 1 := by
    apply hA₂'_inj
    rw [hAU, affineEvalLin_single_zero, affineEvalLin_single_zero]
  have hU0' : U.symm (Pi.single 0 1) = Pi.single 0 1 := by
    apply hA₁_inj
    rw [hAUsymm, affineEvalLin_single_zero, affineEvalLin_single_zero]
  let b : Lattice d := fun k => U (Pi.single k.succ 1) 0
  let B : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun k j => U (Pi.single k.succ 1) j.succ
  let B' : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun k j => U.symm (Pi.single k.succ 1) j.succ
  have hu_decomp : ∀ u : Fin (d + 1) → ℤ,
      u = u 0 • Pi.single 0 1 + ∑ k : Fin d, u k.succ • Pi.single k.succ 1 := by
    intro u
    ext i
    refine Fin.cases ?_ (fun k' => ?_) i
    · rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Finset.sum_apply,
        Finset.sum_eq_zero (fun k _ => by simp), add_zero]
    · rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero k'), smul_zero,
        zero_add, Finset.sum_apply, Finset.sum_eq_single k']
      · simp
      · intro k _ hk
        have hne : k'.succ ≠ k.succ := fun h => hk (Fin.succ_injective _ h).symm
        simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hU_succ : ∀ (u : Fin (d + 1) → ℤ) (j : Fin d),
      U u j.succ = ∑ k : Fin d, B k j * u k.succ := by
    intro u j
    conv_lhs => rw [hu_decomp u]
    rw [map_add, map_smul, map_sum, Pi.add_apply, Pi.smul_apply, hU0,
      Pi.single_eq_of_ne (Fin.succ_ne_zero j), smul_zero, zero_add, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have hUsymm_succ : ∀ (u : Fin (d + 1) → ℤ) (j : Fin d),
      U.symm u j.succ = ∑ k : Fin d, B' k j * u k.succ := by
    intro u j
    conv_lhs => rw [hu_decomp u]
    rw [map_add, map_smul, map_sum, Pi.add_apply, Pi.smul_apply, hU0',
      Pi.single_eq_of_ne (Fin.succ_ne_zero j), smul_zero, zero_add, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have hBB' : B * B' = 1 := by
    ext k j
    simp only [Matrix.mul_apply, Matrix.one_apply, B, B', Matrix.of_apply]
    have hcomm : ∑ x : Fin d, U (Pi.single k.succ 1) x.succ * U.symm (Pi.single x.succ 1) j.succ =
        U.symm (U (Pi.single k.succ 1)) j.succ := by
      rw [hUsymm_succ]
      refine Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hcomm, U.symm_apply_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  have hB'B : B' * B = 1 := by
    ext k j
    have h1 := congrFun (U.apply_symm_apply (Pi.single k.succ (1 : ℤ))) j.succ
    rw [hU_succ] at h1
    simp only [Matrix.mul_apply, Matrix.one_apply, B, B', Matrix.of_apply]
    have hcomm : ∑ x : Fin d, U.symm (Pi.single k.succ 1) x.succ * U (Pi.single x.succ 1) j.succ =
        (Pi.single (M := fun _ : Fin (d + 1) => ℤ) k.succ 1) j.succ := by
      rw [← h1]
      refine Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hcomm]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  let LB : Lattice d ≃ₗ[ℤ] Lattice d :=
    LinearEquiv.ofLinearMap B.mulVecLin B'.mulVecLin
      (by apply LinearMap.ext; intro x; simp [Matrix.mulVec_mulVec, hBB'])
      (by apply LinearMap.ext; intro x; simp [Matrix.mulVec_mulVec, hB'B])
  let aff : Lattice d ≃ᵃ[ℤ] Lattice d :=
    LB.toAffineEquiv.trans (AffineEquiv.constVAdd ℤ (Lattice d) b)
  have haff_w : ∀ i : Fin (d + 1), aff (w₂' i) = w₁ i := by
    intro i
    ext k
    have h1 := congrFun (hAU (Pi.single k.succ 1)) i
    rw [affineEvalLin_apply, affineEvalLin_single_succ] at h1
    dsimp only at h1
    change b k + (B.mulVec (w₂' i)) k = w₁ i k
    simp only [Matrix.mulVec, dotProduct, B, b, Matrix.of_apply]
    rw [← h1]
    congr 1
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have haff_hull : liftAffineEquivReal aff '' hull P₂ = hull P₁ := by
    rw [← hhull₂, ← hhull₁]
    have himg2 : Finset.univ.image w₂' = Finset.univ.image w₂ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, w₂', Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩⟩
    rw [← himg2]
    unfold hull
    change (liftAffineEquivReal aff).toAffineMap '' convexHull ℝ _ = _
    rw [(liftAffineEquivReal aff).toAffineMap.image_convexHull]
    congr 1
    ext y
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
      AffineEquiv.coe_toAffineMap]
    constructor
    · rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
      exact ⟨w₁ i, ⟨i, rfl⟩, by
        change embLat (w₁ i) = liftAffineEquivReal aff (embLat (w₂' i))
        rw [liftAffineEquivReal_embLat, haff_w i]⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨embLat (w₂' i), ⟨w₂' i, ⟨i, rfl⟩, rfl⟩, by
        change liftAffineEquivReal aff (embLat (w₂' i)) = embLat (w₁ i)
        rw [liftAffineEquivReal_embLat, haff_w i]⟩
  have hP_rel : (latticeEquiv d).r P₂ P₁ := by
    refine ⟨aff, fun x => ?_⟩
    rw [hlat₂ x, hlat₁ (aff x), ← haff_hull]
    constructor
    · intro hx; exact ⟨embLat x, hx, liftAffineEquivReal_embLat aff x⟩
    · rintro ⟨y, hy, hyx⟩
      have hye : y = embLat x := (liftAffineEquivReal aff).injective
        (hyx.trans (liftAffineEquivReal_embLat aff x).symm)
      rwa [← hye]
  exact Subtype.ext (hmk₁.symm.trans ((Quotient.sound hP_rel).symm.trans hmk₂))

private lemma simplexToCode_surjective (v d : ℕ) (hv : 0 < v) :
    Function.Surjective (simplexToCode v d hv) := by
  classical
  intro q
  refine Quotient.inductionOn' q fun g => ?_
  let t : Law v := g.1.1
  let m : Hist v := g.1.2.1
  have hmsum : ∑ x : Fin v, m x = d + 1 := g.1.2.2.1
  have hmwt : weight t m = tableZero t := g.1.2.2.2
  have hmgen : generates t m := g.2
  let eIdx : (Σ x : Fin v, Fin (m x)) ≃ Fin (d + 1) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simp [hmsum])
  let χ : Fin (d + 1) → Label t := fun i => (eIdx.symm i).1
  have hfib : ∀ x : Fin v,
      (Finset.univ.filter fun i : Fin (d + 1) => (χ i : Fin v) = x).card = m x := by
    intro x
    have hbij : (Finset.univ : Finset (Fin (m x))).card =
        (Finset.univ.filter fun i : Fin (d + 1) => (χ i : Fin v) = x).card := by
      refine Finset.card_bij (fun (k : Fin (m x)) _ => eIdx ⟨x, k⟩) ?_ ?_ ?_
      · intro k _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change (eIdx.symm (eIdx ⟨x, k⟩)).1 = x
        rw [eIdx.symm_apply_apply]
      · intro k₁ _ k₂ _ h
        have hsig := eIdx.injective h
        simpa using hsig
      · intro i hi
        have hx : (eIdx.symm i).1 = x := (Finset.mem_filter.mp hi).2
        rcases hpair : eIdx.symm i with ⟨x', k⟩
        rw [hpair] at hx
        dsimp only at hx
        subst hx
        refine ⟨k, Finset.mem_univ k, ?_⟩
        rw [← hpair, eIdx.apply_symm_apply]
    rw [← hbij, Finset.card_univ, Fintype.card_fin]
  have hχ_sum : ∑ i : Fin (d + 1), χ i = 0 := by
    rw [← sum_card_filter_smul χ]
    have h1 : ∑ x : Label t, (Finset.univ.filter fun i : Fin (d + 1) => χ i = x).card • x =
        ∑ x : Label t, m x • x :=
      Finset.sum_congr rfl fun x _ => congrArg (· • x) (hfib x)
    rw [h1]
    exact hmwt
  have hχ_gen : AddSubgroup.closure (Set.range χ) = ⊤ := by
    have hset : Set.range χ = {x : Label t | 0 < m x} := by
      ext x
      simp only [Set.mem_range, Set.mem_ofPred_eq]
      rw [← hfib x, Finset.card_pos]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      · rintro ⟨i, hi⟩; exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    rw [hset]
    exact hmgen
  let π : (Fin (d + 1) → ℤ) →ₗ[ℤ] Label t :=
    { toFun := fun c => ∑ i : Fin (d + 1), c i • χ i
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_zsmul] }
  have hπ_surj : Function.Surjective π := by
    have hrange_top : π.toAddMonoidHom.range = ⊤ := by
      rw [eq_top_iff, ← hχ_gen, AddSubgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i (1 : ℤ), ?_⟩
      change ∑ j : Fin (d + 1), (Pi.single (M := fun _ : Fin (d + 1) => ℤ) i 1) j • χ j = χ i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    intro y
    have : y ∈ π.toAddMonoidHom.range := by rw [hrange_top]; trivial
    exact this
  let K : Submodule ℤ (Fin (d + 1) → ℤ) := LinearMap.ker π
  have h1K : oneVec d ∈ K := by
    change ∑ i : Fin (d + 1), (1 : ℤ) • χ i = 0
    simpa using hχ_sum
  have hvK : ∀ x : Fin (d + 1) → ℤ, (v : ℤ) • x ∈ K := by
    intro x
    change π ((v : ℤ) • x) = 0
    rw [map_smul, natCast_zsmul]
    obtain ⟨k, hk⟩ := addOrderOf_dvd_card (x := π x)
    have hv_eq : v = addOrderOf (π x) * k := (Fintype.card_fin v).symm.trans hk
    have hns : (addOrderOf (π x) * k) • π x = 0 := by
      rw [mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    exact (congrArg (· • π x) hv_eq).trans hns
  have hK_fin : Module.Finite ℤ K := inferInstance
  have hK_rank : Module.finrank ℤ K = d + 1 := by
    obtain ⟨n, bK⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin (d + 1))) K
    have hle : Module.finrank ℤ K ≤ d + 1 := by
      have := Submodule.finrank_le K
      rwa [Module.finrank_fin_fun] at this
    let incl : (Fin (d + 1) → ℤ) →ₗ[ℤ] K :=
      { toFun := fun x => ⟨(v : ℤ) • x, hvK x⟩
        map_add' := fun x y => Subtype.ext (smul_add _ x y)
        map_smul' := fun r x => Subtype.ext (smul_comm (v : ℤ) r x) }
    have hincl_inj : Function.Injective incl := by
      intro x y hxy
      have h1 : (v : ℤ) • x = (v : ℤ) • y := congrArg Subtype.val hxy
      ext i
      have hi := congrFun h1 i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      exact mul_left_cancel₀ (by exact_mod_cast hv.ne') hi
    have hge : d + 1 ≤ Module.finrank ℤ K := by
      have : Module.Free ℤ K := Module.Free.of_basis bK
      have := LinearMap.finrank_le_finrank_of_injective hincl_inj
      rwa [Module.finrank_fin_fun] at this
    omega
  let u₀ : K := ⟨oneVec d, h1K⟩
  let S : Submodule ℤ K := Submodule.span ℤ {u₀}
  let Q := K ⧸ S
  have hQ_tf : Module.IsTorsionFree ℤ Q := by
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun r q hq => ?_
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      refine Submodule.Quotient.induction_on S q (fun x hx => ?_) hq
      change Submodule.Quotient.mk (r • x) = 0 at hx
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at hx
      rcases hx with ⟨s, hs⟩
      have h0 : s * 1 = r * x.1 0 := congrFun (congrArg Subtype.val hs) 0
      have hs_eq : s = r * x.1 0 := by linarith
      have hx_eq : x = x.1 0 • u₀ := by
        apply Subtype.ext
        ext i
        have hi : s * 1 = r * x.1 i := congrFun (congrArg Subtype.val hs) i
        have hri : r * x.1 i = r * x.1 0 := by linarith
        have hxi : x.1 i = x.1 0 := mul_left_cancel₀ hr hri
        simpa [u₀, oneVec] using hxi
      change Submodule.Quotient.mk x = 0
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
      exact ⟨x.1 0, hx_eq.symm⟩
  have hQ_fin : Module.Finite ℤ Q := inferInstance
  have hQ_free : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  let bQ0 := Module.Free.chooseBasis ℤ Q
  let _ : Fintype (Module.Free.ChooseBasisIndex ℤ Q) := Module.Free.ChooseBasisIndex.fintype ℤ Q
  let r : ℕ := Fintype.card (Module.Free.ChooseBasisIndex ℤ Q)
  let bQ : Module.Basis (Fin r) ℤ Q := bQ0.reindex (Fintype.equivFin _)
  have hlift_ex : ∀ j : Fin r, ∃ y : K, Submodule.Quotient.mk y = bQ j :=
    fun j => Submodule.Quotient.mk_surjective S (bQ j)
  choose lift hlift using hlift_ex
  let splitMap : (ℤ × (Fin r → ℤ)) →ₗ[ℤ] K :=
    { toFun := fun ac => ac.1 • u₀ + ∑ j : Fin r, ac.2 j • lift j
      map_add' := fun ac₁ ac₂ => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun s ac => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          smul_add, Finset.smul_sum, smul_smul] }
  have hsplit_bij : Function.Bijective splitMap := by
    constructor
    · intro ac₁ ac₂ heq
      have hdiff : splitMap (ac₁ - ac₂) = 0 := by rw [map_sub, heq, sub_self]
      have hproj : S.mkQ (splitMap (ac₁ - ac₂)) = 0 := by
        rw [hdiff, map_zero]
      have hu₀_zero : S.mkQ u₀ = 0 :=
        (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span rfl)
      have hlin : ∑ j : Fin r, (ac₁.2 j - ac₂.2 j) • bQ j = 0 := by
        have h1 : S.mkQ ((ac₁.1 - ac₂.1) • u₀ + ∑ j : Fin r, (ac₁.2 j - ac₂.2 j) • lift j) = 0 := hproj
        rw [map_add, map_smul, hu₀_zero, smul_zero, zero_add, map_sum] at h1
        simpa [hlift] using h1
      have hc2 : ac₁.2 = ac₂.2 := by
        ext j
        have hj := Fintype.linearIndependent_iff.mp bQ.linearIndependent _ hlin j
        exact sub_eq_zero.mp hj
      have hc1_eq : (ac₁.1 - ac₂.1) • u₀ = 0 := by
        have h1 : (ac₁.1 - ac₂.1) • u₀ + ∑ j : Fin r, (ac₁.2 j - ac₂.2 j) • lift j = 0 := hdiff
        rw [hc2] at h1
        simpa using h1
      have hc1 : ac₁.1 = ac₂.1 := by
        have h0 := congrFun (congrArg Subtype.val hc1_eq) 0
        simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, u₀, oneVec, mul_one,
          Submodule.coe_zero, Pi.zero_apply] at h0
        exact sub_eq_zero.mp h0
      exact Prod.ext hc1 hc2
    · intro y
      let c : Fin r → ℤ := bQ.repr (S.mkQ y)
      have hdiff_mem : y - ∑ j : Fin r, c j • lift j ∈ S := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change S.mkQ (y - ∑ j : Fin r, c j • lift j) = 0
        rw [map_sub, map_sum]
        have hsum_eq : ∑ j : Fin r, S.mkQ (c j • lift j) = S.mkQ y := by
          have h1 : ∀ j : Fin r, S.mkQ (lift j) = bQ j := hlift
          simp only [map_zsmul, h1]
          exact bQ.sum_repr (S.mkQ y)
        rw [hsum_eq, sub_self]
      rw [Submodule.mem_span_singleton] at hdiff_mem
      rcases hdiff_mem with ⟨a, ha⟩
      refine ⟨(a, c), ?_⟩
      change a • u₀ + ∑ j : Fin r, c j • lift j = y
      rw [ha, sub_add_cancel]
  let splitEquiv : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] K := LinearEquiv.ofBijective splitMap hsplit_bij
  have hrd : r = d := by
    have h1 := splitEquiv.finrank_eq
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, hK_rank] at h1
    omega
  let eRD : Fin d ≃ Fin r := finCongr hrd.symm
  let liftD : Fin d → K := fun j => lift (eRD j)
  let splitMapD : (ℤ × (Fin d → ℤ)) →ₗ[ℤ] K :=
    { toFun := fun ac => ac.1 • u₀ + ∑ j : Fin d, ac.2 j • liftD j
      map_add' := fun ac₁ ac₂ => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun s ac => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          smul_add, Finset.smul_sum, smul_smul] }
  have hsplitD_eq : ∀ ac : ℤ × (Fin d → ℤ),
      splitMapD ac = splitMap (ac.1, fun j => ac.2 (eRD.symm j)) := by
    intro ac
    dsimp only [splitMapD, splitMap, liftD, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    exact Fintype.sum_equiv eRD _ _ fun j => by simp
  have hsplitD_bij : Function.Bijective splitMapD := by
    let equivRD : (ℤ × (Fin d → ℤ)) ≃ (ℤ × (Fin r → ℤ)) :=
      Equiv.prodCongr (Equiv.refl ℤ) (Equiv.arrowCongr eRD (Equiv.refl ℤ))
    have hcomp : (splitMapD : (ℤ × (Fin d → ℤ)) → K) = splitMap ∘ equivRD := by
      ext ac i
      exact congrFun (congrArg Subtype.val (hsplitD_eq ac)) i
    rw [hcomp]
    exact hsplit_bij.comp equivRD.bijective
  let w : Fin (d + 1) → Lattice d := fun i j => (liftD j).1 i
  have hsplitD_val : ∀ (a : ℤ) (c : Fin d → ℤ) (i : Fin (d + 1)),
      (splitMapD (a, c)).1 i = a + ∑ j : Fin d, w i j * c j := by
    intro a c i
    change (a • u₀ + ∑ j : Fin d, c j • liftD j).1 i = _
    rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum]
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Submodule.coe_smul, smul_eq_mul,
      u₀, oneVec, mul_one, w]
    congr 1
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hrange_w : LinearMap.range (affineEvalLin w) = K := by
    ext z
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨u, rfl⟩
      have hval : affineEvalLin w u = (splitMapD (u 0, fun j => u j.succ)).1 := by
        ext i
        rw [affineEvalLin_apply, hsplitD_val]
      rw [hval]
      exact (splitMapD (u 0, fun j => u j.succ)).2
    · intro hz
      obtain ⟨⟨a, c⟩, hac⟩ := hsplitD_bij.2 ⟨z, hz⟩
      refine ⟨Fin.cons a c, ?_⟩
      have hval : affineEvalLin w (Fin.cons a c) = (splitMapD (a, c)).1 := by
        ext i
        rw [affineEvalLin_apply, hsplitD_val]
        simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hval, hac]
  have hAw_inj : Function.Injective (affineEvalLin w) := by
    intro u₁ u₂ hu
    have hval : ∀ u, affineEvalLin w u = (splitMapD (u 0, fun j => u j.succ)).1 := fun u => by
      ext i
      rw [affineEvalLin_apply, hsplitD_val]
    rw [hval u₁, hval u₂] at hu
    have hsp := hsplitD_bij.1 (Subtype.ext hu)
    ext i
    refine Fin.cases (congrArg Prod.fst hsp) (fun j => congrFun (congrArg Prod.snd hsp) j) i
  have hdetA_ne : LinearMap.det (affineEvalLin w) ≠ 0 :=
    det_ne_zero_of_injective_int (affineEvalLin w) hAw_inj
  let qEquiv : ((Fin (d + 1) → ℤ) ⧸ LinearMap.range (affineEvalLin w)) ≃ₗ[ℤ] Label t :=
    (Submodule.quotEquivOfEq _ _ hrange_w).trans (π.quotKerEquivOfSurjective hπ_surj)
  have hdet_v : (simplexDiffMat w).det.natAbs = v := by
    have h1 := (card_quotient_range_eq_natAbs_det (affineEvalLin w) hdetA_ne).2
    rw [Nat.card_congr qEquiv.toEquiv, Nat.card_eq_fintype_card, det_affineEvalLin] at h1
    change Fintype.card (Fin v) = _ at h1
    rw [Fintype.card_fin] at h1
    exact h1.symm
  let B_nat : ℕ := Finset.univ.sup (fun i : Fin (d + 1) => Finset.univ.sup fun j : Fin d => (w i j).natAbs)
  let B : ℤ := (B_nat : ℤ)
  have hB_le : ∀ (i : Fin (d + 1)) (j : Fin d), |(w i j : ℝ)| ≤ (B : ℝ) := by
    intro i j
    have h1 : (w i j).natAbs ≤ Finset.univ.sup fun j' : Fin d => (w i j').natAbs :=
      Finset.le_sup (f := fun j' : Fin d => (w i j').natAbs) (Finset.mem_univ j)
    have h2 : (Finset.univ.sup fun j' : Fin d => (w i j').natAbs) ≤ B_nat :=
      Finset.le_sup (f := fun i' : Fin (d + 1) => Finset.univ.sup fun j' : Fin d => (w i' j').natAbs)
        (Finset.mem_univ i)
    have h3 : ((w i j).natAbs : ℤ) ≤ B := Int.ofNat_le.mpr (h1.trans h2)
    have h4 : |(w i j : ℝ)| = (((w i j).natAbs : ℤ) : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
    rw [h4]
    exact_mod_cast h3
  have hbox_hull : hull (Finset.univ.image w) ⊆ {y : Fin d → ℝ | ∀ j, |y j| ≤ (B : ℝ)} := by
    have hconv : Convex ℝ {y : Fin d → ℝ | ∀ j, |y j| ≤ (B : ℝ)} := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc |a * y₁ j + b * y₂ j|
          ≤ |a * y₁ j| + |b * y₂ j| := abs_add_le _ _
        _ = a * |y₁ j| + b * |y₂ j| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (B : ℝ) + b * (B : ℝ) := by nlinarith [hy₁ j, hy₂ j]
        _ = (B : ℝ) := by rw [← add_mul, hab, one_mul]
    refine convexHull_min ?_ hconv
    rintro _ ⟨_, hmem, rfl⟩ j
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨i, -, rfl⟩
    exact hB_le i j
  let box : Points d := Fintype.piFinset fun _ : Fin d => Finset.Icc (-B) B
  let P : Points d := box.filter fun x => embLat x ∈ hull (Finset.univ.image w)
  have hT_sub_P : Finset.univ.image w ⊆ P := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_,
      subset_convexHull ℝ _ ⟨w i, Finset.mem_coe.mpr hx, rfl⟩⟩
    have h := hB_le i j
    have h' : |w i j| ≤ B := by
      have : ((|w i j| : ℤ) : ℝ) ≤ (B : ℝ) := by simpa using h
      exact_mod_cast this
    exact abs_le.mp h'
  have hP_hull : hull P = hull (Finset.univ.image w) := by
    refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
      (convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hT_sub_P)))
    rintro _ ⟨x, hx, rfl⟩
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
  have hP_lat : ∀ x : Lattice d, x ∈ P ↔ embLat x ∈ hull P := by
    intro x
    rw [hP_hull]
    constructor
    · intro hx; exact (Finset.mem_filter.mp hx).2
    · intro hx
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_, hx⟩
      have h := hbox_hull hx j
      have h' : |x j| ≤ B := by
        have : ((|x j| : ℤ) : ℝ) ≤ (B : ℝ) := by simpa [embLat] using h
        exact_mod_cast this
      exact abs_le.mp h'
  have hP_vol : normVolume P = (v : ℝ) := by
    have : normVolume P = normVolume (Finset.univ.image w) := by unfold normVolume; rw [hP_hull]
    rw [this, normVolume_simplex_eq_natAbs_det w, hdet_v]
  have hw_inj : Function.Injective w := by
    intro i j hij
    by_contra hne
    have hrow : affineEvalMat w i = affineEvalMat w j := by
      ext k; refine Fin.cases rfl (fun k' => by simp [affineEvalMat, hij]) k
    have h0 : (affineEvalMat w).det = 0 := Matrix.det_zero_of_row_eq hne hrow
    rw [det_affineEvalMat_eq_det_simplexDiffMat] at h0
    rw [h0] at hdet_v
    simp at hdet_v
    omega
  have hT_card : (Finset.univ.image w).card = d + 1 := by
    rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_fin]
  have hc_mem : Quotient.mk (latticeEquiv d) P ∈ simplexLayer d v := by
    refine ⟨⟨P, rfl, hP_lat, ?_, ?_⟩, P, Finset.univ.image w, rfl, hP_vol, hT_card, hP_hull.symm⟩
    · rw [hP_vol]; positivity
    · rw [hP_vol]
  refine ⟨⟨Quotient.mk (latticeEquiv d) P, hc_mem⟩, ?_⟩
  rw [simplexToCode_eq hv ⟨Quotient.mk (latticeEquiv d) P, hc_mem⟩ P w rfl hP_hull.symm hdet_v]
  have hcode_eq : tupleToCode hv w hdet_v =
      mkCodeClass (Label t) (by rw [Nat.card_eq_fintype_card]; exact Fintype.card_fin v) hv χ hχ_sum hχ_gen := by
    refine mkCodeClass_eq_of_equiv _ _ hv _ _ _ _ _ _ qEquiv.toAddEquiv (Equiv.refl _) fun i => ?_
    change π (Pi.single i (1 : ℤ)) = χ i
    change ∑ j : Fin (d + 1), (Pi.single (M := fun _ : Fin (d + 1) => ℤ) i 1) j • χ j = χ i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcode_eq]
  exact mkCodeClass_eq_of_label hv g χ hfib hχ_sum hχ_gen

private lemma main_H1 : OMA.R_mo_394854_R1.H1 := by
  intro v hv d
  exact ⟨Equiv.ofBijective (simplexToCode v d hv)
    ⟨simplexToCode_injective v d hv, simplexToCode_surjective v d hv⟩⟩

end OMA.Proof_mo_394854_R1_H1

theorem OMA.solution : OMA.R_mo_394854_R1.H1 :=
  OMA.Proof_mo_394854_R1_H1.main_H1
