import OMAReductions.R_mo_394854_R1
import Mathlib

/-!
# Encoding lattice polytopes outside the largest-volume simplex layer

This file proves `OMA.R_mo_394854_R1.H3`: for every positive integer `v`, there exists `C : ℕ`
(depending only on `v`) such that for every dimension `d`, the lattice equivalence classes in
`classes d v \ simplexLayer d v` embed into `Fin C × Sym (Fin (v - 1)) (d + 1)`.

## Proof Strategy

1. Every lattice polytope `P` with `0 < normVolume P ≤ v` outside `simplexLayer d v` contains a
   maximum-volume lattice `d`-simplex `T = Finset.univ.image w` of normalized volume `q` with
   `1 ≤ q ≤ v - 1` (if `q = v`, any point outside `hull T` would add at least `1` to the normalized
   volume, forcing `hull T = hull P` and hence `⟦P⟧ ∈ simplexLayer d v`).
2. Adding a lattice point outside a full-dimensional lattice hull `hull S` increases `normVolume`
   by at least `1` (proved by shooting a ray from a general-position interior point of `hull T`
   to locate a separating supporting hyperplane through `d` affinely independent points of `S`).
   Inductively, `hull P = hull (T ∪ E)` for at most `m ≤ v - q ≤ v - 1` extra points `E ⊆ P`.
3. For each extra point `x ∈ E`, its scaled barycentric coordinates `μ(x) : Fin (d + 1) → ℤ`
   with respect to `w` (computed via the adjugate of `affineEvalMat w`) satisfy `∑ μ = q`,
   `∑ μ_i • w_i = q • x`, `|μ_i| ≤ q` (by maximality of `T`), and
   `q + ∑_{μ_i < 0} (-μ_i) ≤ normVolume P ≤ v` (via pairwise measure-disjoint placing simplices),
   so the support of `μ(x)` has size at most `2 * v` and the union `S_mark` of supports over all
   `x ∈ E` has size `k ≤ 2 * v * v`, independent of `d`.
4. Permuting `w` so that `S_mark` occupies the first `k` indices, we encode `⟦P⟧` by a finite
   header depending only on `v` (recording `q`, the character group law `t : Law q`, `k`, `m`,
   the marked character labels, and the marked barycentric coordinates) together with the full
   multiset of all `d + 1` character labels in `Sym (Fin (v - 1)) (d + 1)`.
5. Any two classes with the same encoding have identical marked data and identical unmarked
   character multiplicities, yielding a permutation fixing all marked indices and intertwining
   the character maps; this produces an integral affine equivalence sending `w₂ ∘ σ` to `w₁`
   and every extra vertex `x₂ r` to `x₁ r`, proving injectivity.
-/

namespace OMA.Proof_mo_394854_R1_H3

open Set MeasureTheory Filter
open scoped Pointwise Topology
open OMA.S_mo_394854 OMA.S_mo_394854.CharacterCode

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

private lemma exists_affineEquiv_of_range_eq {d : ℕ}
    (w₁ w₂ : Fin (d + 1) → Lattice d)
    (hdet₁ : (simplexDiffMat w₁).det ≠ 0)
    (hdet₂ : (simplexDiffMat w₂).det ≠ 0)
    (hrange : LinearMap.range (affineEvalLin w₁) = LinearMap.range (affineEvalLin w₂)) :
    ∃ aff : Lattice d ≃ᵃ[ℤ] Lattice d, ∀ i : Fin (d + 1), aff (w₂ i) = w₁ i := by
  have hA₁_inj : Function.Injective (affineEvalLin w₁) :=
    injective_of_det_ne_zero_int _ (by rwa [det_affineEvalLin])
  have hA₂_inj : Function.Injective (affineEvalLin w₂) :=
    injective_of_det_ne_zero_int _ (by rwa [det_affineEvalLin])
  let U : (Fin (d + 1) → ℤ) ≃ₗ[ℤ] (Fin (d + 1) → ℤ) :=
    (LinearEquiv.ofInjective (affineEvalLin w₁) hA₁_inj).trans
      ((LinearEquiv.ofEq _ _ hrange).trans
        (LinearEquiv.ofInjective (affineEvalLin w₂) hA₂_inj).symm)
  have hAU : ∀ u, affineEvalLin w₂ (U u) = affineEvalLin w₁ u := by
    intro u
    have h1 : (⟨affineEvalLin w₂ (U u), ⟨U u, rfl⟩⟩ : LinearMap.range (affineEvalLin w₂)) =
        ⟨affineEvalLin w₁ u, hrange ▸ ⟨u, rfl⟩⟩ :=
      (LinearEquiv.ofInjective (affineEvalLin w₂) hA₂_inj).apply_symm_apply
        ⟨affineEvalLin w₁ u, hrange ▸ ⟨u, rfl⟩⟩
    exact congrArg Subtype.val h1
  have hAUsymm : ∀ u, affineEvalLin w₁ (U.symm u) = affineEvalLin w₂ u := by
    intro u
    have := hAU (U.symm u)
    rw [U.apply_symm_apply] at this
    exact this.symm
  have hU0 : U (Pi.single 0 1) = Pi.single 0 1 := by
    apply hA₂_inj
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
  refine ⟨aff, fun i => ?_⟩
  ext k
  have h1 := congrFun (hAU (Pi.single k.succ 1)) i
  rw [affineEvalLin_apply, affineEvalLin_single_succ] at h1
  dsimp only at h1
  change b k + (B.mulVec (w₂ i)) k = w₁ i k
  simp only [Matrix.mulVec, dotProduct, B, b, Matrix.of_apply]
  rw [← h1]
  congr 1
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma measure_eq_zero_of_linear_eq {d : ℕ} (g : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (hg : g ≠ 0) (c : ℝ) :
    volume {y : Fin d → ℝ | g y = c} = 0 := by
  by_cases hne : ({y : Fin d → ℝ | g y = c}).Nonempty
  · rcases hne with ⟨y₀, hy₀⟩
    have hset : {y : Fin d → ℝ | g y = c} = (fun y => (-y₀) + y) ⁻¹' (LinearMap.ker g : Set (Fin d → ℝ)) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
        map_add, map_neg, neg_add_eq_zero]
      exact ⟨fun hy => by rw [hy, hy₀], fun hy => by rw [← hy, hy₀]⟩
    rw [hset, measure_preimage_add]
    have hker_ne : LinearMap.ker g ≠ ⊤ := by
      intro htop
      apply hg
      apply LinearMap.ext
      intro y
      have hy : y ∈ LinearMap.ker g := htop ▸ Submodule.mem_top
      exact hy
    exact Measure.addHaar_submodule volume (LinearMap.ker g) hker_ne
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

private lemma isCompact_hull {d : ℕ} (S : Points d) : IsCompact (hull S) :=
  ((Finset.finite_toSet S).image embLat).isCompact_convexHull (𝕜 := ℝ)

private lemma measurableSet_hull {d : ℕ} (S : Points d) : MeasurableSet (hull S) :=
  (isCompact_hull S).measurableSet

private lemma hull_mono {d : ℕ} {S₁ S₂ : Points d} (h : S₁ ⊆ S₂) : hull S₁ ⊆ hull S₂ :=
  convexHull_mono (Set.image_mono (Finset.coe_subset.mpr h))

private lemma normVolume_mono {d : ℕ} {S₁ S₂ : Points d} (h : S₁ ⊆ S₂) :
    normVolume S₁ ≤ normVolume S₂ := by
  unfold normVolume
  have hfin : volume (hull S₂) ≠ ⊤ := (isCompact_hull S₂).measure_lt_top.ne
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin (measure_mono (hull_mono h))) (by positivity)

private lemma exists_full_dim_simplex {d : ℕ} {P : Points d} (hpos : 0 < normVolume P) :
    ∃ w : Fin (d + 1) → Lattice d, (∀ i, w i ∈ P) ∧ (simplexDiffMat w).det ≠ 0 := by
  classical
  have hvol_ne : volume (hull P) ≠ 0 := by
    intro h0
    unfold normVolume at hpos
    rw [h0, ENNReal.toReal_zero, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hP_ne : P.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hvol_ne
    apply hvol_ne
    have : hull (∅ : Points d) = ∅ := by unfold hull; simp
    rw [this, measure_empty]
  rcases hP_ne with ⟨p₀, hp₀⟩
  have hspan_top : affineSpan ℝ (embLat '' (P : Set (Lattice d))) = ⊤ := by
    by_contra hne
    apply hvol_ne
    exact measure_mono_null (convexHull_subset_affineSpan (embLat '' (P : Set (Lattice d))))
      (Measure.addHaar_affineSubspace volume (affineSpan ℝ (embLat '' (P : Set (Lattice d)))) hne)
  have hdir_top : vectorSpan ℝ (embLat '' (P : Set (Lattice d))) = ⊤ := by
    rw [← direction_affineSpan, hspan_top, AffineSubspace.direction_top]
  let D : Set (Fin d → ℝ) := (fun p => embLat p - embLat p₀) '' (P : Set (Lattice d))
  have hD_span : Submodule.span ℝ D = ⊤ := by
    have hp₀' : embLat p₀ ∈ embLat '' (P : Set (Lattice d)) := ⟨p₀, hp₀, rfl⟩
    have hvec := vectorSpan_eq_span_vsub_set_right ℝ hp₀'
    have hD_eq : (fun x => x -ᵥ embLat p₀) '' (embLat '' (P : Set (Lattice d))) = D := by
      ext y
      simp only [Set.mem_image, vsub_eq_sub, D]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩; exact ⟨embLat p, ⟨p, hp, rfl⟩, rfl⟩
    rw [← hD_eq, ← hvec, hdir_top]
  obtain ⟨B, hBD, hB_span, hB_indep⟩ := exists_linearIndependent ℝ D
  have hB_fin : B.Finite := ((Finset.finite_toSet P).image _).subset hBD
  let _ : Fintype B := hB_fin.fintype
  have hB_top : Submodule.span ℝ (Set.range ((↑) : B → Fin d → ℝ)) = ⊤ := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hB_span, hD_span]
  let bB : Module.Basis B ℝ (Fin d → ℝ) := Module.Basis.mk hB_indep hB_top.ge
  have hcardB : Fintype.card B = d := by
    have h1 := Module.finrank_eq_card_basis bB
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let eB : Fin d ≃ B := (Fintype.equivFinOfCardEq hcardB).symm
  have hexP : ∀ j : Fin d, ∃ p ∈ P, embLat p - embLat p₀ = (eB j).1 := fun j =>
    hBD (eB j).2
  let p : Fin d → Lattice d := fun j => (hexP j).choose
  have hp_mem : ∀ j, p j ∈ P := fun j => (hexP j).choose_spec.1
  have hp_eq : ∀ j, embLat (p j) - embLat p₀ = (eB j).1 := fun j => (hexP j).choose_spec.2
  let w : Fin (d + 1) → Lattice d := Fin.cons p₀ p
  refine ⟨w, fun i => Fin.cases hp₀ hp_mem i, ?_⟩
  intro hdet0
  let MR : Matrix (Fin d) (Fin d) ℝ := (Int.castRingHom ℝ).mapMatrix (simplexDiffMat w)
  have hMR_det : MR.det = 0 := by
    rw [← RingHom.map_det (Int.castRingHom ℝ), hdet0, map_zero]
  have hcol_eq : ∀ j : Fin d, (fun k => MR k j) = (eB j).1 := by
    intro j
    ext k
    simp only [MR, RingHom.mapMatrix_apply, Matrix.map_apply, simplexDiffMat, Matrix.of_apply,
      w, Fin.cons_succ, Fin.cons_zero, Int.coe_castRingHom, Int.cast_sub]
    exact congrFun (hp_eq j) k
  have hlin_cols : LinearIndependent ℝ (fun j : Fin d => fun k => MR k j) := by
    have hcomp : (fun j : Fin d => fun k => MR k j) = ((↑) : B → Fin d → ℝ) ∘ eB := by
      ext j k; exact congrFun (hcol_eq j) k
    rw [hcomp]
    exact hB_indep.comp eB eB.injective
  have hker_triv : ∀ c : Fin d → ℝ, MR.mulVec c = 0 → c = 0 := by
    intro c hc
    have hsum : ∑ j : Fin d, c j • (fun k => MR k j) = 0 := by
      ext k
      have hk := congrFun hc k
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hk
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hk]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    ext j
    exact Fintype.linearIndependent_iff.mp hlin_cols c hsum j
  have hlin_inj : Function.Injective (Matrix.toLin' MR) := by
    intro c₁ c₂ h
    have hdiff : MR.mulVec (c₁ - c₂) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr h
    exact sub_eq_zero.mp (hker_triv (c₁ - c₂) hdiff)
  have hbij : Function.Bijective (Matrix.toLin' MR) :=
    ⟨hlin_inj, LinearMap.injective_iff_surjective.mp hlin_inj⟩
  let eL : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.ofBijective (Matrix.toLin' MR) hbij
  have h1 : LinearMap.det (eL.toLinearMap.comp eL.symm.toLinearMap) = 1 := by simp
  rw [LinearMap.det_comp] at h1
  change LinearMap.det (Matrix.toLin' MR) * _ = 1 at h1
  rw [LinearMap.det_toLin', hMR_det, zero_mul] at h1
  exact zero_ne_one h1

private lemma exists_max_vol_simplex {d : ℕ} {P : Points d} (hpos : 0 < normVolume P) :
    ∃ w : Fin (d + 1) → Lattice d,
      (∀ i, w i ∈ P) ∧ 0 < (simplexDiffMat w).det.natAbs ∧
      ∀ w' : Fin (d + 1) → Lattice d, (∀ i, w' i ∈ P) →
        (simplexDiffMat w').det.natAbs ≤ (simplexDiffMat w).det.natAbs := by
  classical
  obtain ⟨w₀, hw₀_mem, hw₀_det⟩ := exists_full_dim_simplex hpos
  let f : (Fin (d + 1) → P) → ℕ := fun u => (simplexDiffMat (fun i => (u i).1)).det.natAbs
  have hne : (Finset.univ : Finset (Fin (d + 1) → P)).Nonempty :=
    ⟨fun i => ⟨w₀ i, hw₀_mem i⟩, Finset.mem_univ _⟩
  obtain ⟨u, -, hu_max⟩ := Finset.exists_max_image Finset.univ f hne
  refine ⟨fun i => (u i).1, fun i => (u i).2, ?_, ?_⟩
  · have hle : f (fun i => ⟨w₀ i, hw₀_mem i⟩) ≤ f u := hu_max _ (Finset.mem_univ _)
    have hpos0 : 0 < (simplexDiffMat w₀).det.natAbs := Int.natAbs_pos.mpr hw₀_det
    exact lt_of_lt_of_le hpos0 hle
  · intro w' hw'
    exact hu_max (fun i => ⟨w' i, hw' i⟩) (Finset.mem_univ _)

private lemma exists_open_subset_hull_simplex {d : ℕ}
    (w : Fin (d + 1) → Lattice d) (hdet : (simplexDiffMat w).det ≠ 0) :
    ∃ U : Set (Fin d → ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ hull (Finset.univ.image w) := by
  let openStd : Set (Fin d → ℝ) := {y | (∀ i, 0 < y i) ∧ ∑ i : Fin d, y i < 1}
  have hopen_std : IsOpen openStd := by
    have h1 : IsOpen {y : Fin d → ℝ | ∀ i, 0 < y i} := by
      have : {y : Fin d → ℝ | ∀ i, 0 < y i} = ⋂ i : Fin d, {y : Fin d → ℝ | 0 < y i} := by
        ext y; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    have h2 : IsOpen {y : Fin d → ℝ | ∑ i : Fin d, y i < 1} :=
      isOpen_lt (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hne_std : openStd.Nonempty := by
    refine ⟨fun _ => (1 : ℝ) / ((d : ℝ) + 2), fun _ => by positivity, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
    rw [mul_one_div, div_lt_one hd2]
    linarith
  have hsub_std : openStd ⊆ stdSimplex d := fun y hy => ⟨fun i => le_of_lt (hy.1 i), le_of_lt hy.2⟩
  let M : Matrix (Fin d) (Fin d) ℝ := (Int.castRingHom ℝ).mapMatrix (simplexDiffMat w)
  have hM_det : M.det ≠ 0 := by
    rw [← RingHom.map_det (Int.castRingHom ℝ)]
    exact Int.cast_ne_zero.mpr hdet
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det
  let L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofLinearMap M.mulVecLin (M⁻¹).mulVecLin
      (by apply LinearMap.ext; intro x; simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM_unit])
      (by apply LinearMap.ext; intro x; simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM_unit])
  let Φ : (Fin d → ℝ) ≃ (Fin d → ℝ) :=
    L.toEquiv.trans (Equiv.addLeft (embLat (w 0)))
  have hΦ_symm_cont : Continuous Φ.symm := by
    have hL_cont : Continuous L.symm := LinearMap.continuous_of_finiteDimensional L.symm.toLinearMap
    have hadd_cont : Continuous (Equiv.addLeft (embLat (w 0))).symm :=
      continuous_const.add continuous_id
    exact hL_cont.comp hadd_cont
  refine ⟨Φ '' openStd, ?_, hne_std.image Φ, ?_⟩
  · rw [Equiv.image_eq_preimage_symm]
    exact hopen_std.preimage hΦ_symm_cont
  · rw [hull_image_eq_affine_stdSimplex w]
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨M.mulVec y, ⟨y, hsub_std hy, rfl⟩, rfl⟩

private lemma caratheodory_min_subset {d : ℕ} (S₀ : Points d) (p : Fin d → ℝ)
    (hp : p ∈ hull S₀) :
    ∃ A : Points d, A ⊆ S₀ ∧ p ∈ hull A ∧ AffineIndependent ℝ (fun a : A => embLat a.1) := by
  classical
  let C : Finset (Points d) := S₀.powerset.filter fun A => p ∈ hull A
  have hC_ne : C.Nonempty := ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self S₀, hp⟩⟩
  obtain ⟨A, hA_mem, hA_min⟩ := Finset.exists_min_image C Finset.card hC_ne
  have hA_sub : A ⊆ S₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hA_mem).1
  have hA_p : p ∈ hull A := (Finset.mem_filter.mp hA_mem).2
  refine ⟨A, hA_sub, hA_p, ?_⟩
  have hp_comb : ∃ c : Lattice d → ℝ, (∀ a ∈ A, 0 ≤ c a) ∧ ∑ a ∈ A, c a = 1 ∧
      ∑ a ∈ A, c a • embLat a = p := by
    unfold hull at hA_p
    rw [← Finset.coe_image, Finset.convexHull_eq] at hA_p
    rcases hA_p with ⟨w, hw_nonneg, hw_sum, hw_cm⟩
    have hwf : ∀ a ∈ A, 0 ≤ w (embLat a) := fun a ha =>
      hw_nonneg (embLat a) (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    have hemb_inj : Function.Injective (embLat (d := d)) := by
      intro x y hxy; ext i; exact Int.cast_injective (congrFun hxy i)
    refine ⟨fun a => w (embLat a), hwf, ?_, ?_⟩
    · rw [← Finset.sum_image (fun x _ y _ h => hemb_inj h)]; exact hw_sum
    · rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum] at hw_cm
      have hsum_img : ∑ a ∈ A, w (embLat a) • embLat a =
          ∑ y ∈ A.image embLat, w y • y :=
        (Finset.sum_image (f := fun y => w y • y) (fun x _ y _ h => hemb_inj h)).symm
      rw [hsum_img]
      exact hw_cm
  rcases hp_comb with ⟨c, hc_nonneg, hc_sum, hc_eq⟩
  have hc_pos : ∀ a ∈ A, 0 < c a := by
    intro a ha
    rcases eq_or_lt_of_le (hc_nonneg a ha) with h0 | hpos
    · exfalso
      have hA'_p : p ∈ hull (A.erase a) := by
        unfold hull
        rw [← Finset.coe_image]
        have hmem_comb : ∑ b ∈ A.erase a, c b • embLat b = p := by
          rw [← hc_eq, ← Finset.add_sum_erase A _ ha, ← h0, zero_smul, zero_add]
        have hsum' : ∑ b ∈ A.erase a, c b = 1 := by
          rw [← hc_sum, ← Finset.add_sum_erase A _ ha, ← h0, zero_add]
        have h_in : (A.erase a).centerMass c embLat ∈ convexHull ℝ (embLat '' (A.erase a : Set (Lattice d))) :=
          Finset.centerMass_mem_convexHull _ (fun b hb => hc_nonneg b (Finset.mem_of_mem_erase hb))
            (by rw [hsum']; positivity) (fun b hb => ⟨b, hb, rfl⟩)
        rw [Finset.centerMass_eq_of_sum_1 _ _ hsum', hmem_comb] at h_in
        rwa [Finset.coe_image]
      have hA'_mem : A.erase a ∈ C := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset a A).trans hA_sub), hA'_p⟩
      have hle := hA_min (A.erase a) hA'_mem
      have hlt : (A.erase a).card < A.card := Finset.card_erase_lt_of_mem ha
      omega
    · exact hpos
  by_contra hnot
  rw [affineIndependent_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨s, r, hr_sum, hr_comb, a_bad, ha_bad, hr_ne⟩
  let r' : Lattice d → ℝ := fun x =>
    if h : x ∈ A then (if ⟨x, h⟩ ∈ s then r ⟨x, h⟩ else 0) else 0
  have hr'_sum : ∑ x ∈ A, r' x = 0 := by
    have h1 : ∑ x ∈ A, r' x = ∑ a : A, (if a ∈ s then r a else 0) := by
      rw [← Finset.sum_attach A r']
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [r', a.2]
    rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
    exact hr_sum
  have hr'_comb : ∑ x ∈ A, r' x • embLat x = 0 := by
    have h1 : ∑ x ∈ A, r' x • embLat x = ∑ a : A, (if a ∈ s then r a else 0) • embLat a.1 := by
      rw [← Finset.sum_attach A (fun x => r' x • embLat x)]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [r', a.2]
    rw [h1]
    have h2 : ∑ a : A, (if a ∈ s then r a else 0) • embLat a.1 = ∑ a ∈ s, r a • embLat a.1 := by
      calc ∑ a : A, (if a ∈ s then r a else 0) • embLat a.1
          = ∑ a : A, if a ∈ s then r a • embLat a.1 else 0 :=
            Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
        _ = ∑ a ∈ s, r a • embLat a.1 := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h2, hr_comb]
  have hex_pos : ∃ d' : Lattice d → ℝ, (∑ x ∈ A, d' x = 0) ∧ (∑ x ∈ A, d' x • embLat x = 0) ∧
      ∃ x ∈ A, 0 < d' x := by
    have hne0 : r' a_bad.1 ≠ 0 := by simpa [r', a_bad.2, ha_bad] using hr_ne
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · refine ⟨fun x => -r' x, by simp [hr'_sum], by simp [neg_smul, hr'_comb],
        a_bad.1, a_bad.2, neg_pos.mpr hlt⟩
    · exact ⟨r', hr'_sum, hr'_comb, a_bad.1, a_bad.2, hgt⟩
  rcases hex_pos with ⟨d', hd'_sum, hd'_comb, x_pos, hx_pos_mem, hd'_pos⟩
  let Pset : Finset (Lattice d) := A.filter fun x => 0 < d' x
  have hPset_ne : Pset.Nonempty := ⟨x_pos, Finset.mem_filter.mpr ⟨hx_pos_mem, hd'_pos⟩⟩
  obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := Finset.exists_min_image Pset (fun x => c x / d' x) hPset_ne
  have ha₀_A : a₀ ∈ A := (Finset.mem_filter.mp ha₀_mem).1
  have ha₀_dpos : 0 < d' a₀ := (Finset.mem_filter.mp ha₀_mem).2
  let t : ℝ := c a₀ / d' a₀
  have ht_pos : 0 < t := div_pos (hc_pos a₀ ha₀_A) ha₀_dpos
  let c' : Lattice d → ℝ := fun x => c x - t * d' x
  have hc'_a0 : c' a₀ = 0 := by
    simp only [c', t]
    rw [div_mul_cancel₀ _ ha₀_dpos.ne', sub_self]
  have hc'_nonneg : ∀ x ∈ A, 0 ≤ c' x := by
    intro x hx
    by_cases hdx : 0 < d' x
    · have hle : t ≤ c x / d' x := ha₀_min x (Finset.mem_filter.mpr ⟨hx, hdx⟩)
      have hmul : t * d' x ≤ c x := (le_div_iff₀ hdx).mp hle
      linarith [show c' x = c x - t * d' x from rfl]
    · push Not at hdx
      have hmul : t * d' x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hdx
      linarith [hc_nonneg x hx, show c' x = c x - t * d' x from rfl]
  have hc'_sum : ∑ x ∈ A.erase a₀, c' x = 1 := by
    have h1 : ∑ x ∈ A, c' x = 1 := by
      simp only [c', Finset.sum_sub_distrib, ← Finset.mul_sum, hc_sum, hd'_sum, mul_zero, sub_zero]
    rw [← Finset.add_sum_erase A c' ha₀_A, hc'_a0, zero_add] at h1
    exact h1
  have hc'_comb : ∑ x ∈ A.erase a₀, c' x • embLat x = p := by
    have h1 : ∑ x ∈ A, c' x • embLat x = p := by
      have hsub : ∀ x ∈ A, c' x • embLat x = c x • embLat x - t • (d' x • embLat x) := by
        intro x _; simp only [c', sub_smul, mul_smul]
      rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, ← Finset.smul_sum, hc_eq, hd'_comb,
        smul_zero, sub_zero]
    rw [← Finset.add_sum_erase A (fun x => c' x • embLat x) ha₀_A, hc'_a0, zero_smul, zero_add] at h1
    exact h1
  have hA'_p : p ∈ hull (A.erase a₀) := by
    unfold hull
    have h_in := Finset.centerMass_mem_convexHull (A.erase a₀)
      (fun b hb => hc'_nonneg b (Finset.mem_of_mem_erase hb))
      (by rw [hc'_sum]; positivity)
      (fun b hb => Set.mem_image_of_mem embLat (Finset.mem_coe.mpr hb))
    rwa [Finset.centerMass_eq_of_sum_1 _ _ hc'_sum, hc'_comb] at h_in
  have hA'_mem : A.erase a₀ ∈ C := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset a₀ A).trans hA_sub), hA'_p⟩
  have hle := hA_min (A.erase a₀) hA'_mem
  have hlt : (A.erase a₀).card < A.card := Finset.card_erase_lt_of_mem ha₀_A
  omega

private lemma normVolume_insert_ge_add_one {d : ℕ} (S : Points d)
    (w : Fin (d + 1) → Lattice d) (hw_mem : ∀ i, w i ∈ S)
    (hdet : (simplexDiffMat w).det ≠ 0)
    (x : Lattice d) (hx : embLat x ∉ hull S) :
    normVolume S + 1 ≤ normVolume (insert x S) := by
  classical
  cases d with
  | zero =>
    exfalso
    apply hx
    have hxeq : x = w 0 := Subsingleton.elim _ _
    rw [hxeq]
    exact subset_convexHull ℝ _ ⟨w 0, Finset.mem_coe.mpr (hw_mem 0), rfl⟩
  | succ d' =>
    let d := d' + 1
    obtain ⟨U, hU_open, hU_ne, hU_sub⟩ := exists_open_subset_hull_simplex w hdet
    have hU_sub_S : U ⊆ hull S := hU_sub.trans (hull_mono (by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, -, rfl⟩
      exact hw_mem i))
    let badFam : Finset (Points d) := S.powerset.filter fun A => A.card ≤ d - 1
    let Bad : Set (Fin d → ℝ) :=
      ⋃ A ∈ badFam, (affineSpan ℝ (insert (embLat x) (embLat '' (A : Set (Lattice d)))) : Set (Fin d → ℝ))
    have hBad_null : volume Bad = 0 := by
      refine (measure_biUnion_null_iff (Finset.countable_toSet badFam)).mpr ?_
      intro A hA
      have hA_card : A.card ≤ d - 1 := (Finset.mem_filter.mp hA).2
      let E : AffineSubspace ℝ (Fin d → ℝ) :=
        affineSpan ℝ (insert (embLat x) (embLat '' (A : Set (Lattice d))))
      have hE_ne : E ≠ ⊤ := by
        intro htop
        have hdir : E.direction = ⊤ := by rw [htop, AffineSubspace.direction_top]
        have hvec : E.direction =
            Submodule.span ℝ ((fun y => y -ᵥ embLat x) '' (insert (embLat x) (embLat '' (A : Set (Lattice d))))) := by
          rw [direction_affineSpan]
          exact vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert _ _)
        have hsub_span : E.direction ≤ Submodule.span ℝ ((A.image fun a => embLat a - embLat x : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
          rw [hvec, Submodule.span_le]
          rintro _ ⟨y, hy, rfl⟩
          rcases Set.mem_insert_iff.mp hy with rfl | ⟨a, ha, rfl⟩
          · simp
          · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
        have hle1 : Module.finrank ℝ E.direction ≤
            Module.finrank ℝ (Submodule.span ℝ ((A.image fun a => embLat a - embLat x : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) :=
          Submodule.finrank_mono hsub_span
        have hle2 : Module.finrank ℝ (Submodule.span ℝ ((A.image fun a => embLat a - embLat x : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) ≤
            A.card := by
          let V : Finset (Fin d → ℝ) := A.image fun a => embLat a - embLat x
          calc Module.finrank ℝ (Submodule.span ℝ (V : Set (Fin d → ℝ)))
              ≤ (V : Set (Fin d → ℝ)).toFinset.card := finrank_span_le_card (V : Set (Fin d → ℝ))
            _ = V.card := by simp
            _ ≤ A.card := Finset.card_image_le
        rw [hdir, finrank_top, Module.finrank_fin_fun] at hle1
        omega
      exact Measure.addHaar_affineSubspace volume E hE_ne
    have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
    have hU_diff_ne : (U \ Bad).Nonempty := by
      by_contra hempty
      have hsub_bad : U ⊆ Bad := Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hempty)
      have h0 : volume U = 0 := measure_mono_null hsub_bad hBad_null
      rw [h0] at hU_pos
      exact lt_irrefl _ hU_pos
    rcases hU_diff_ne with ⟨z₀, hz₀_U, hz₀_not_Bad⟩
    let γ : ℝ → (Fin d → ℝ) := fun t => (1 - t) • z₀ + t • embLat x
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
    let I : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' hull S
    have hI_closed : IsClosed I :=
      isClosed_Icc.inter ((isCompact_hull S).isClosed.preimage hγ_cont)
    have h0_I : (0 : ℝ) ∈ I := ⟨⟨le_rfl, zero_le_one⟩, by
      change γ 0 ∈ hull S; simp [γ]; exact hU_sub_S hz₀_U⟩
    have hI_bdd : BddAbove I := ⟨1, fun _ ht => ht.1.2⟩
    let tStar : ℝ := sSup I
    have htStar_I : tStar ∈ I := hI_closed.csSup_mem ⟨0, h0_I⟩ hI_bdd
    have hp_hull : γ tStar ∈ hull S := htStar_I.2
    have htStar_lt_one : tStar < 1 := by
      rcases eq_or_lt_of_le htStar_I.1.2 with h1 | hlt
      · exfalso; apply hx
        have : γ tStar = embLat x := by simp [γ, h1]
        rwa [← this]
      · exact hlt
    have htStar_pos : 0 < tStar := by
      have hopen_pre : IsOpen (γ ⁻¹' U) := hU_open.preimage hγ_cont
      have h0_pre : (0 : ℝ) ∈ γ ⁻¹' U := by simpa [γ] using hz₀_U
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hopen_pre 0 h0_pre
      let t₁ : ℝ := min (δ / 2) 1
      have ht₁_pos : 0 < t₁ := lt_min (half_pos hδ_pos) zero_lt_one
      have ht₁_mem : t₁ ∈ I := by
        refine ⟨⟨ht₁_pos.le, min_le_right _ _⟩, hU_sub_S (hδ_ball ?_)⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
      exact lt_of_lt_of_le ht₁_pos (le_csSup hI_bdd ht₁_mem)
    let p : Fin d → ℝ := γ tStar
    let tn : ℕ → ℝ := fun n => tStar + (1 - tStar) / ((n : ℝ) + 2)
    have htn_not_mem : ∀ n : ℕ, γ (tn n) ∉ hull S := by
      intro n hmem
      have hgt : tStar < tn n := by
        simp only [tn]; linarith [div_pos (sub_pos.mpr htStar_lt_one) (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      have hle1 : tn n ≤ 1 := by
        simp only [tn]
        have h1 : (1 - tStar) / ((n : ℝ) + 2) ≤ 1 - tStar :=
          div_le_self (sub_nonneg.mpr htStar_lt_one.le) (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)
        linarith
      have hmemI : tn n ∈ I := ⟨⟨lt_trans htStar_pos hgt |>.le, hle1⟩, hmem⟩
      exact not_lt_of_ge (le_csSup hI_bdd hmemI) hgt
    have hsep : ∀ n : ℕ, ∃ g : (Fin d → ℝ) →L[ℝ] ℝ, ‖g‖ = 1 ∧ ∀ y ∈ hull S, g y < g (γ (tn n)) := by
      intro n
      obtain ⟨f, c, hf_lt, hfc⟩ :=
        geometric_hahn_banach_closed_point (convex_convexHull ℝ _) (isCompact_hull S).isClosed (htn_not_mem n)
      have hf_ne : f ≠ 0 := by
        intro h0
        have h1 := hf_lt p hp_hull
        rw [h0] at h1 hfc
        simp at h1 hfc
        linarith
      have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
      refine ⟨(‖f‖)⁻¹ • f, ?_, fun y hy => ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hfnorm.ne']
      · simp only [smul_apply, smul_eq_mul]
        exact mul_lt_mul_of_pos_left ((hf_lt y hy).trans hfc) (inv_pos.mpr hfnorm)
    let gn : ℕ → ((Fin d → ℝ) →L[ℝ] ℝ) := fun n => (hsep n).choose
    have hgn_norm : ∀ n, ‖gn n‖ = 1 := fun n => (hsep n).choose_spec.1
    have hgn_lt : ∀ n, ∀ y ∈ hull S, gn n y < gn n (γ (tn n)) := fun n => (hsep n).choose_spec.2
    have hcomp_sph : IsCompact (Metric.sphere (0 : (Fin d → ℝ) →L[ℝ] ℝ) 1) :=
      isCompact_sphere 0 1
    obtain ⟨g, hg_sph, φ, hφ_mono, hφ_lim⟩ :=
      hcomp_sph.tendsto_subseq (x := gn) (fun n => by simp [hgn_norm n])
    have hg_norm : ‖g‖ = 1 := by simpa [Metric.mem_sphere] using hg_sph
    have hg_ne : g ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hg_norm; exact zero_ne_one hg_norm
    have htn_lim : Tendsto (fun n => γ (tn (φ n))) atTop (𝓝 p) := by
      have h1 : Tendsto (fun n : ℕ => tn (φ n)) atTop (𝓝 tStar) := by
        have hdiv : Tendsto (fun n : ℕ => (1 - tStar) / ((φ n : ℝ) + 2)) atTop (𝓝 0) := by
          have hinf : Tendsto (fun n : ℕ => (φ n : ℝ) + 2) atTop atTop :=
            tendsto_atTop_add_const_right atTop 2
              (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
          exact tendsto_const_nhds.div_atTop hinf
        simpa [tn] using tendsto_const_nhds.add hdiv
      exact hγ_cont.continuousAt.tendsto.comp h1
    have hgn_eval_lim : Tendsto (fun n => gn (φ n) (γ (tn (φ n)))) atTop (𝓝 (g p)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h1 := Metric.tendsto_atTop.mp hφ_lim (ε / (2 * (‖p‖ + 1))) (by positivity)
      have h2 := Metric.tendsto_atTop.mp htn_lim (ε / 2) (half_pos hε)
      rcases h1 with ⟨N₁, hN₁⟩
      rcases h2 with ⟨N₂, hN₂⟩
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      have hn1 := hN₁ n (le_of_max_le_left hn)
      have hn2 := hN₂ n (le_of_max_le_right hn)
      rw [Real.dist_eq]
      have hdecomp : gn (φ n) (γ (tn (φ n))) - g p =
          gn (φ n) (γ (tn (φ n)) - p) + (gn (φ n) - g) p := by
        simp [map_sub]
      rw [hdecomp]
      calc |gn (φ n) (γ (tn (φ n)) - p) + (gn (φ n) - g) p|
          ≤ |gn (φ n) (γ (tn (φ n)) - p)| + |(gn (φ n) - g) p| := abs_add_le _ _
        _ = ‖gn (φ n) (γ (tn (φ n)) - p)‖ + ‖(gn (φ n) - g) p‖ := rfl
        _ ≤ ‖gn (φ n)‖ * ‖γ (tn (φ n)) - p‖ + ‖gn (φ n) - g‖ * ‖p‖ :=
            add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
        _ = ‖γ (tn (φ n)) - p‖ + ‖gn (φ n) - g‖ * ‖p‖ := by rw [hgn_norm, one_mul]
        _ < ε / 2 + (ε / (2 * (‖p‖ + 1))) * (‖p‖ + 1) := by
            have hlt1 : ‖γ (tn (φ n)) - p‖ < ε / 2 := by simpa [dist_eq_norm] using hn2
            have hlt2 : ‖gn (φ n) - g‖ < ε / (2 * (‖p‖ + 1)) := by simpa [dist_eq_norm] using hn1
            have hle3 : ‖gn (φ n) - g‖ * ‖p‖ ≤ ‖gn (φ n) - g‖ * (‖p‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
            have hlt3 : ‖gn (φ n) - g‖ * (‖p‖ + 1) < (ε / (2 * (‖p‖ + 1))) * (‖p‖ + 1) :=
              mul_lt_mul_of_pos_right hlt2 (by positivity)
            linarith
        _ = ε := by
            have hp1 : ‖p‖ + 1 ≠ 0 := by positivity
            field_simp [hp1]
            ring
    have hg_le_p : ∀ y ∈ hull S, g y ≤ g p := by
      intro y hy
      have hlim_y : Tendsto (fun n => gn (φ n) y) atTop (𝓝 (g y)) :=
        ((ContinuousLinearMap.apply ℝ ℝ y).continuous.tendsto g).comp hφ_lim
      exact le_of_tendsto_of_tendsto hlim_y hgn_eval_lim
        (Filter.Eventually.of_forall fun n => (hgn_lt (φ n) y hy).le)
    have hgz0_lt : g z₀ < g p := by
      have hex_v : ∃ v : Fin d → ℝ, 0 < g v := by
        by_contra hno
        push Not at hno
        apply hg_ne
        ext v
        have h1 := hno v
        have h2 := hno (-v)
        rw [map_neg] at h2
        change g v = 0
        linarith
      rcases hex_v with ⟨v, hv_pos⟩
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀_U
      let ε : ℝ := δ / (2 * (‖v‖ + 1))
      have hε_pos : 0 < ε := by positivity
      have hmemU : z₀ + ε • v ∈ U := by
        apply hδ_ball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε_pos.le]
        have hv1 : 0 < ‖v‖ + 1 := by positivity
        calc ε * ‖v‖ ≤ ε * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
          _ = δ / 2 := by simp only [ε]; field_simp [hv1.ne']
          _ < δ := half_lt_self hδ_pos
      have hle := hg_le_p (z₀ + ε • v) (hU_sub_S hmemU)
      rw [map_add, map_smul, smul_eq_mul] at hle
      nlinarith
    have hgp_lt_x : g p < g (embLat x) := by
      have hp_eq : g p = (1 - tStar) * g z₀ + tStar * g (embLat x) := by
        simp only [p, γ, map_add, map_smul, smul_eq_mul]
      nlinarith
    let S₀ : Points d := S.filter fun s => g (embLat s) = g p
    have hp_S0 : p ∈ hull S₀ := by
      have hp_comb : ∃ c : Lattice d → ℝ, (∀ s ∈ S, 0 ≤ c s) ∧ ∑ s ∈ S, c s = 1 ∧
          ∑ s ∈ S, c s • embLat s = p := by
        unfold hull at hp_hull
        rw [← Finset.coe_image, Finset.convexHull_eq] at hp_hull
        rcases hp_hull with ⟨w', hw'_nn, hw'_sum, hw'_cm⟩
        have hemb_inj : Function.Injective (embLat (d := d)) := by
          intro a b hab; ext i; exact Int.cast_injective (congrFun hab i)
        refine ⟨fun s => w' (embLat s), fun s hs => hw'_nn _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩), ?_, ?_⟩
        · rw [← Finset.sum_image (fun a _ b _ h => hemb_inj h)]; exact hw'_sum
        · rw [Finset.centerMass_eq_of_sum_1 _ _ hw'_sum] at hw'_cm
          have hsum_img : ∑ s ∈ S, w' (embLat s) • embLat s =
              ∑ y ∈ S.image embLat, w' y • y :=
            (Finset.sum_image (f := fun y => w' y • y) (fun a _ b _ h => hemb_inj h)).symm
          rw [hsum_img]
          exact hw'_cm
      rcases hp_comb with ⟨c, hc_nn, hc_sum, hc_eq⟩
      have hc_zero_out : ∀ s ∈ S, s ∉ S₀ → c s = 0 := by
        intro s hs hs_not
        have hlt : g (embLat s) < g p := by
          have hle := hg_le_p (embLat s) (subset_convexHull ℝ _ ⟨s, Finset.mem_coe.mpr hs, rfl⟩)
          have hne : g (embLat s) ≠ g p := fun heq => hs_not (Finset.mem_filter.mpr ⟨hs, heq⟩)
          exact lt_of_le_of_ne hle hne
        have hsum_diff : ∑ u ∈ S, c u * (g p - g (embLat u)) = 0 := by
          have h1 : ∑ u ∈ S, c u * g (embLat u) = g p := by
            have := congrArg g hc_eq
            simpa [map_sum, map_smul, smul_eq_mul] using this
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc_sum, one_mul, h1, sub_self]
        have hnonneg_term : ∀ u ∈ S, 0 ≤ c u * (g p - g (embLat u)) := fun u hu =>
          mul_nonneg (hc_nn u hu) (sub_nonneg.mpr
            (hg_le_p (embLat u) (subset_convexHull ℝ _ ⟨u, Finset.mem_coe.mpr hu, rfl⟩)))
        have hterm0 : c s * (g p - g (embLat s)) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hnonneg_term).mp hsum_diff s hs
        exact (mul_eq_zero.mp hterm0).resolve_right (sub_ne_zero.mpr hlt.ne')
      have hS0_sum : ∑ s ∈ S₀, c s = 1 := by
        rw [← hc_sum]
        refine Finset.sum_subset (Finset.filter_subset _ S) fun s hs hs_not => hc_zero_out s hs hs_not
      have hS0_eq : ∑ s ∈ S₀, c s • embLat s = p := by
        rw [← hc_eq]
        refine Finset.sum_subset (Finset.filter_subset _ S) fun s hs hs_not => by
          rw [hc_zero_out s hs hs_not, zero_smul]
      unfold hull
      have h_in := Finset.centerMass_mem_convexHull S₀
        (fun s hs => hc_nn s (Finset.mem_filter.mp hs).1)
        (by rw [hS0_sum]; positivity)
        (fun s hs => Set.mem_image_of_mem embLat (Finset.mem_coe.mpr hs))
      rwa [Finset.centerMass_eq_of_sum_1 _ _ hS0_sum, hS0_eq] at h_in
    obtain ⟨A, hA_sub_S0, hA_p, hA_indep⟩ := caratheodory_min_subset S₀ p hp_S0
    have hA_sub_S : A ⊆ S := hA_sub_S0.trans (Finset.filter_subset _ S)
    have hA_g : ∀ a ∈ A, g (embLat a) = g p := fun a ha => (Finset.mem_filter.mp (hA_sub_S0 ha)).2
    have hA_ge_d : d ≤ A.card := by
      by_contra hlt
      have hle_dm1 : A.card ≤ d - 1 := by omega
      apply hz₀_not_Bad
      refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA_sub_S, hle_dm1⟩) ?_
      have hp_span : p ∈ affineSpan ℝ (insert (embLat x) (embLat '' (A : Set (Lattice d)))) :=
        affineSpan_mono ℝ (Set.subset_insert (embLat x) _)
          (convexHull_subset_affineSpan (embLat '' (A : Set (Lattice d))) hA_p)
      have hx_span : embLat x ∈ affineSpan ℝ (insert (embLat x) (embLat '' (A : Set (Lattice d)))) :=
        subset_affineSpan ℝ _ (Set.mem_insert _ _)
      have hz0_eq : z₀ = (1 / (1 - tStar)) • (p -ᵥ embLat x) +ᵥ embLat x := by
        have hne : 1 - tStar ≠ 0 := (sub_pos.mpr htStar_lt_one).ne'
        simp only [vsub_eq_sub, vadd_eq_add, p, γ]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        field_simp [hne]
        ring
      rw [hz0_eq]
      exact AffineSubspace.smul_vsub_vadd_mem _ (1 / (1 - tStar)) hp_span hx_span hx_span
    have hA_le_d : A.card ≤ d := by
      by_cases hA_empty : A = ∅
      · simp [hA_empty]
      · obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA_empty
        have hlin : LinearIndependent ℝ (fun a : {a : A // a ≠ ⟨a₀, ha₀⟩} =>
            embLat a.1.1 - embLat a₀) := by
          have := (affineIndependent_iff_linearIndependent_vsub ℝ (fun a : A => embLat a.1) ⟨a₀, ha₀⟩).mp hA_indep
          simpa [vsub_eq_sub] using this
        have hsub_ker : ∀ a : {a : A // a ≠ ⟨a₀, ha₀⟩},
            embLat a.1.1 - embLat a₀ ∈ LinearMap.ker g.toLinearMap := by
          intro a
          change g (embLat a.1.1 - embLat a₀) = 0
          rw [map_sub, hA_g a.1.1 a.1.2, hA_g a₀ ha₀, sub_self]
        let fKer : {a : A // a ≠ ⟨a₀, ha₀⟩} → LinearMap.ker g.toLinearMap :=
          fun a => ⟨embLat a.1.1 - embLat a₀, hsub_ker a⟩
        have hlin_ker : LinearIndependent ℝ fKer := by
          refine LinearIndependent.of_comp (LinearMap.ker g.toLinearMap).subtype ?_
          exact hlin
        have hcard_le : Fintype.card {a : A // a ≠ ⟨a₀, ha₀⟩} ≤ Module.finrank ℝ (LinearMap.ker g.toLinearMap) :=
          hlin_ker.fintype_card_le_finrank
        have hker_lt : Module.finrank ℝ (LinearMap.ker g.toLinearMap) < d := by
          have hker_ne : LinearMap.ker g.toLinearMap ≠ ⊤ := by
            intro htop; apply hg_ne; ext y
            have hy : y ∈ LinearMap.ker g.toLinearMap := htop ▸ Submodule.mem_top
            exact hy
          have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hker_ne)
          rwa [finrank_top, Module.finrank_fin_fun] at hlt
        have hcard_sub : Fintype.card {a : A // a ≠ ⟨a₀, ha₀⟩} = A.card - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe]
        omega
    have hA_card : A.card = d := le_antisymm hA_le_d hA_ge_d
    let eA : Fin d ≃ A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA_card])).symm
    let wΔ : Fin (d + 1) → Lattice d := Fin.cons x (fun j => (eA j).1)
    have hdetΔ : (simplexDiffMat wΔ).det ≠ 0 := by
      intro h0
      let MΔ : Matrix (Fin d) (Fin d) ℝ := (Int.castRingHom ℝ).mapMatrix (simplexDiffMat wΔ)
      have hMΔ_det : MΔ.det = 0 := by
        rw [← RingHom.map_det (Int.castRingHom ℝ), h0, map_zero]
      have hker_triv : ∀ c : Fin d → ℝ, MΔ.mulVec c = 0 → c = 0 := by
        intro c hc
        have hcomb : ∑ j : Fin d, c j • (embLat (eA j).1 - embLat x) = 0 := by
          ext k
          have hk := congrFun hc k
          simp only [Matrix.mulVec, dotProduct, MΔ, RingHom.mapMatrix_apply, Matrix.map_apply,
            simplexDiffMat, Matrix.of_apply, wΔ, Fin.cons_succ, Fin.cons_zero,
            Int.coe_castRingHom, Int.cast_sub, Pi.zero_apply] at hk
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, embLat, Pi.zero_apply]
          rw [← hk]
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        have hsum_c : ∑ j : Fin d, c j = 0 := by
          have hg0 := congrArg g hcomb
          simp only [map_sum, map_smul, map_sub, smul_eq_mul, map_zero] at hg0
          have hconst : ∑ j : Fin d, c j * (g (embLat (eA j).1) - g (embLat x)) =
              (∑ j : Fin d, c j) * (g p - g (embLat x)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by rw [hA_g (eA j).1 (eA j).2]
          rw [hconst] at hg0
          exact (mul_eq_zero.mp hg0).resolve_right (sub_ne_zero.mpr hgp_lt_x.ne)
        have hcombA : ∑ j : Fin d, c j • embLat (eA j).1 = 0 := by
          have h1 : ∑ j : Fin d, c j • (embLat (eA j).1 - embLat x) =
              ∑ j : Fin d, c j • embLat (eA j).1 - (∑ j : Fin d, c j) • embLat x := by
            simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
          rw [h1, hsum_c, zero_smul, sub_zero] at hcomb
          exact hcomb
        have hA_indep' : AffineIndependent ℝ (fun j : Fin d => embLat (eA j).1) :=
          hA_indep.comp_embedding eA.toEmbedding
        ext j
        exact (affineIndependent_iff.mp hA_indep') Finset.univ c hsum_c hcombA j (Finset.mem_univ j)
      have hlin_inj : Function.Injective (Matrix.toLin' MΔ) := by
        intro c₁ c₂ h
        have hdiff : MΔ.mulVec (c₁ - c₂) = 0 := by rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr h
        exact sub_eq_zero.mp (hker_triv (c₁ - c₂) hdiff)
      let eL : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
        LinearEquiv.ofBijective (Matrix.toLin' MΔ) ⟨hlin_inj, LinearMap.injective_iff_surjective.mp hlin_inj⟩
      have h1 : LinearMap.det (eL.toLinearMap.comp eL.symm.toLinearMap) = 1 := by simp
      rw [LinearMap.det_comp] at h1
      change LinearMap.det (Matrix.toLin' MΔ) * _ = 1 at h1
      rw [LinearMap.det_toLin', hMΔ_det, zero_mul] at h1
      exact zero_ne_one h1
    let Δ : Points d := Finset.univ.image wΔ
    have hΔ_vol : (1 : ℝ) ≤ normVolume Δ := by
      rw [normVolume_simplex_eq_natAbs_det wΔ]
      have hpos : 1 ≤ (simplexDiffMat wΔ).det.natAbs := Int.natAbs_pos.mpr hdetΔ
      exact_mod_cast hpos
    have hΔ_ge_p : ∀ y ∈ hull Δ, g p ≤ g y := by
      have hconv : Convex ℝ {y : Fin d → ℝ | g p ≤ g y} := by
        intro y₁ hy₁ y₂ hy₂ a b ha hb hab
        change g p ≤ g (a • y₁ + b • y₂)
        calc g p = (a + b) * g p := by rw [hab, one_mul]
          _ = a * g p + b * g p := add_mul a b (g p)
          _ ≤ a * g y₁ + b * g y₂ :=
              add_le_add (mul_le_mul_of_nonneg_left hy₁ ha) (mul_le_mul_of_nonneg_left hy₂ hb)
          _ = g (a • y₁ + b • y₂) := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      refine convexHull_min ?_ hconv
      rintro _ ⟨_, hmem, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨i, -, rfl⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [wΔ, Fin.cons_zero]; exact hgp_lt_x.le
      · simp only [wΔ, Fin.cons_succ]; exact (hA_g (eA j).1 (eA j).2).ge
    have hinter_null : volume (hull S ∩ hull Δ) = 0 := by
      have hsub : hull S ∩ hull Δ ⊆ {y : Fin d → ℝ | g.toLinearMap y = g p} := fun y hy =>
        le_antisymm (hg_le_p y hy.1) (hΔ_ge_p y hy.2)
      exact measure_mono_null hsub (measure_eq_zero_of_linear_eq g.toLinearMap (by
        intro h0; apply hg_ne; ext y; exact congrArg (fun f : (Fin d → ℝ) →ₗ[ℝ] ℝ => f y) h0) (g p))
    have hΔ_sub : Δ ⊆ insert x S := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, -, rfl⟩
      refine Fin.cases (Finset.mem_insert_self x S) (fun j => ?_) i
      exact Finset.mem_insert_of_mem (hA_sub_S (eA j).2)
    have hunion_sub : hull S ∪ hull Δ ⊆ hull (insert x S) :=
      Set.union_subset (hull_mono (Finset.subset_insert x S)) (hull_mono hΔ_sub)
    have hvol_add : volume (hull S) + volume (hull Δ) ≤ volume (hull (insert x S)) := by
      have h1 := measure_union_add_inter (μ := volume) (hull S) (measurableSet_hull Δ)
      rw [hinter_null, add_zero] at h1
      rw [← h1]
      exact measure_mono hunion_sub
    have hfin_ins : volume (hull (insert x S)) ≠ ⊤ := (isCompact_hull (insert x S)).measure_lt_top.ne
    have hfin_S : volume (hull S) ≠ ⊤ := (isCompact_hull S).measure_lt_top.ne
    have hfin_Δ : volume (hull Δ) ≠ ⊤ := (isCompact_hull Δ).measure_lt_top.ne
    have htoReal : (volume (hull S)).toReal + (volume (hull Δ)).toReal ≤ (volume (hull (insert x S))).toReal := by
      rw [← ENNReal.toReal_add hfin_S hfin_Δ]
      exact ENNReal.toReal_mono hfin_ins hvol_add
    have hnv : normVolume S + normVolume Δ ≤ normVolume (insert x S) := by
      unfold normVolume
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left htoReal (by positivity)
    linarith

private lemma exists_extra_points {d v : ℕ} {P : Points d}
    (hP_vol : normVolume P ≤ v)
    (w : Fin (d + 1) → Lattice d)
    (hdet : (simplexDiffMat w).det ≠ 0) :
    ∀ (n : ℕ) (S : Points d), S ⊆ P → (∀ i, w i ∈ S) →
      (v : ℝ) - (n : ℝ) ≤ normVolume S →
      ∃ E : Points d, E ⊆ P ∧ E.card ≤ n ∧ hull (S ∪ E) = hull P := by
  intro n
  induction n with
  | zero =>
    intro S hS_sub hw_S hvol_S
    refine ⟨∅, Finset.empty_subset P, by simp, ?_⟩
    rw [Finset.union_empty]
    refine Set.Subset.antisymm (hull_mono hS_sub) (convexHull_min ?_ (convex_convexHull ℝ _))
    rintro _ ⟨x, hx, rfl⟩
    by_contra hnot
    have h1 := normVolume_insert_ge_add_one S w hw_S hdet x hnot
    have h2 : normVolume (insert x S) ≤ normVolume P :=
      normVolume_mono (Finset.insert_subset (Finset.mem_coe.mp hx) hS_sub)
    simp only [Nat.cast_zero, sub_zero] at hvol_S
    linarith
  | succ n ih =>
    intro S hS_sub hw_S hvol_S
    by_cases hall : ∀ x ∈ P, embLat x ∈ hull S
    · refine ⟨∅, Finset.empty_subset P, by simp, ?_⟩
      rw [Finset.union_empty]
      refine Set.Subset.antisymm (hull_mono hS_sub) (convexHull_min ?_ (convex_convexHull ℝ _))
      rintro _ ⟨x, hx, rfl⟩
      exact hall x (Finset.mem_coe.mp hx)
    · push Not at hall
      rcases hall with ⟨x, hx_P, hx_not⟩
      have h1 := normVolume_insert_ge_add_one S w hw_S hdet x hx_not
      have hvol_ins : (v : ℝ) - (n : ℝ) ≤ normVolume (insert x S) := by
        push_cast at hvol_S
        linarith
      obtain ⟨E', hE'_sub, hE'_card, hE'_hull⟩ := ih (insert x S)
        (Finset.insert_subset hx_P hS_sub) (fun i => Finset.mem_insert_of_mem (hw_S i)) hvol_ins
      refine ⟨insert x E', Finset.insert_subset hx_P hE'_sub, ?_, ?_⟩
      · exact (Finset.card_insert_le x E').trans (Nat.succ_le_succ hE'_card)
      · have heq : S ∪ insert x E' = insert x S ∪ E' := by
          ext y; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        rw [heq, hE'_hull]

private lemma barycentric_coords_basic {d : ℕ}
    (w : Fin (d + 1) → Lattice d) (hq_pos : 0 < (simplexDiffMat w).det.natAbs)
    (x : Lattice d) :
    ∃ μ : Fin (d + 1) → ℤ,
      (∑ i : Fin (d + 1), μ i = ((simplexDiffMat w).det.natAbs : ℤ)) ∧
      (∑ i : Fin (d + 1), μ i • w i = ((simplexDiffMat w).det.natAbs : ℤ) • x) ∧
      (∀ i : Fin (d + 1), (simplexDiffMat (Function.update w i x)).det.natAbs = (μ i).natAbs) ∧
      (∃ βcoord : (Fin d → ℝ) → (Fin (d + 1) → ℝ),
        (∀ k : Fin (d + 1), βcoord (embLat (w k)) = Pi.single k (1 : ℝ)) ∧
        (∀ i : Fin (d + 1), βcoord (embLat x) i = (μ i : ℝ) / ((simplexDiffMat w).det.natAbs : ℝ)) ∧
        (∀ (y₁ y₂ : Fin d → ℝ) (a b : ℝ), a + b = 1 →
          βcoord (a • y₁ + b • y₂) = a • βcoord y₁ + b • βcoord y₂) ∧
        (∀ i : Fin (d + 1), ∃ L : (Fin d → ℝ) →ₗ[ℝ] ℝ, ∀ y, L y = βcoord y i - βcoord 0 i)) := by
  let q : ℕ := (simplexDiffMat w).det.natAbs
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ := affineEvalMat w
  have hM_det_natAbs : M.det.natAbs = q := by rw [det_affineEvalMat_eq_det_simplexDiffMat]
  have hM_det_ne : M.det ≠ 0 := by
    intro h0; rw [h0] at hM_det_natAbs; simp at hM_det_natAbs; omega
  let s : ℤ := if 0 < M.det then 1 else -1
  have hs_mul : s * M.det = (q : ℤ) := by
    rw [← hM_det_natAbs]
    simp only [s]
    split_ifs with h
    · rw [one_mul, Int.natAbs_of_nonneg h.le]
    · push Not at h
      have hneg : M.det < 0 := lt_of_le_of_ne h hM_det_ne
      rw [neg_one_mul]
      omega
  let μ : Fin (d + 1) → ℤ := s • (M.adjugate.transpose.mulVec (Fin.cons 1 x))
  have hMT_μ : M.transpose.mulVec μ = (q : ℤ) • (Fin.cons 1 x) := by
    simp only [μ, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    have hprod : M.transpose * M.adjugate.transpose = M.det • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) := by
      rw [← Matrix.transpose_mul, Matrix.adjugate_mul, Matrix.transpose_smul, Matrix.transpose_one]
    rw [hprod, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, hs_mul]
  have hμ_sum : ∑ i : Fin (d + 1), μ i = (q : ℤ) := by
    have h0 := congrFun hMT_μ 0
    simpa [Matrix.mulVec, dotProduct, M, affineEvalMat, Fin.cons_zero] using h0
  have hμ_comb : ∑ i : Fin (d + 1), μ i • w i = (q : ℤ) • x := by
    ext j
    have hj := congrFun hMT_μ j.succ
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, affineEvalMat, Matrix.of_apply,
      Fin.cons_succ, Pi.smul_apply, smul_eq_mul] at hj
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hj]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hdet_upd : ∀ i : Fin (d + 1),
      (simplexDiffMat (Function.update w i x)).det.natAbs = (μ i).natAbs := by
    intro i
    rw [← det_affineEvalMat_eq_det_simplexDiffMat]
    let M' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ := affineEvalMat (Function.update w i x)
    have hrow_eq : M' = M.updateRow i (Fin.cons 1 x) := by
      ext r c
      by_cases hr : r = i
      · subst hr
        refine Fin.cases ?_ (fun j => ?_) c <;> simp [M', affineEvalMat]
      · refine Fin.cases ?_ (fun j => ?_) c <;> simp [M', M, affineEvalMat, hr]
    have hdet_eq : (q : ℤ) * M'.det = μ i * M.det := by
      have h1 : (q : ℤ) * M'.det = (M.updateRow i ((q : ℤ) • Fin.cons 1 x)).det := by
        rw [hrow_eq, Matrix.det_updateRow_smul]
      have hrow_lin : (q : ℤ) • Fin.cons 1 x = ∑ k : Fin (d + 1), μ k • M k := by
        ext c
        rw [← hMT_μ]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [h1, hrow_lin, Matrix.det_updateRow_sum, smul_eq_mul]
    have hnat := congrArg Int.natAbs hdet_eq
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, hM_det_natAbs] at hnat
    exact Nat.eq_of_mul_eq_mul_left hq_pos (hnat.trans (mul_comm _ _))
  let MR : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (Int.castRingHom ℝ).mapMatrix M
  let adjR : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (Int.castRingHom ℝ).mapMatrix M.adjugate.transpose
  let βcoord : (Fin d → ℝ) → (Fin (d + 1) → ℝ) :=
    fun y => ((q : ℝ)⁻¹ * (s : ℝ)) • adjR.mulVec (Fin.cons (α := fun _ => ℝ) 1 y)
  have hβ_w : ∀ k : Fin (d + 1), βcoord (embLat (w k)) = Pi.single k (1 : ℝ) := by
    intro k
    have hcol : Fin.cons (α := fun _ => ℝ) 1 (embLat (w k)) = MR.transpose.mulVec (Pi.single k 1) := by
      ext c
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, MR, RingHom.mapMatrix_apply,
        Matrix.map_apply, M, affineEvalMat, Matrix.of_apply, Int.coe_castRingHom, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Fin.cases (by simp) (fun j => by simp [embLat]) c
    simp only [βcoord, hcol, Matrix.mulVec_mulVec]
    have hprod : adjR * MR.transpose = (M.det : ℝ) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) := by
      have hZ : M.adjugate.transpose * M.transpose = M.det • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) := by
        rw [← Matrix.transpose_mul, Matrix.mul_adjugate, Matrix.transpose_smul, Matrix.transpose_one]
      ext r c
      have hZrc := congrArg (fun a : ℤ => (a : ℝ)) (congrFun (congrFun hZ r) c)
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero] at hZrc ⊢
      simpa [adjR, MR] using hZrc
    rw [hprod, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
    have hcoeff : ((q : ℝ)⁻¹ * (s : ℝ)) * (M.det : ℝ) = 1 := by
      have hsm : (s : ℝ) * (M.det : ℝ) = (q : ℝ) := by exact_mod_cast hs_mul
      rw [mul_assoc, hsm, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq_pos.ne')]
    rw [hcoeff, one_smul]
  have hβ_x : ∀ i : Fin (d + 1), βcoord (embLat x) i = (μ i : ℝ) / (q : ℝ) := by
    intro i
    have hcast : adjR.mulVec (Fin.cons (α := fun _ => ℝ) 1 (embLat x)) i =
        ((M.adjugate.transpose.mulVec (Fin.cons 1 x) i : ℤ) : ℝ) := by
      simp only [adjR, RingHom.mapMatrix_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Int.coe_castRingHom, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Fin.cases (by simp) (fun j => by simp [embLat]) c
    simp only [βcoord, Pi.smul_apply, smul_eq_mul, hcast, μ]
    push_cast
    ring
  have hβ_aff : ∀ (y₁ y₂ : Fin d → ℝ) (a b : ℝ), a + b = 1 →
      βcoord (a • y₁ + b • y₂) = a • βcoord y₁ + b • βcoord y₂ := by
    intro y₁ y₂ a b hab
    have hcons : Fin.cons (α := fun _ => ℝ) 1 (a • y₁ + b • y₂) =
        a • Fin.cons (α := fun _ => ℝ) 1 y₁ + b • Fin.cons (α := fun _ => ℝ) 1 y₂ := by
      ext c
      refine Fin.cases ?_ (fun j => ?_) c
      · simp [hab]
      · simp
    dsimp only [βcoord]
    rw [hcons, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add,
      smul_comm (((q : ℝ)⁻¹ * (s : ℝ))) a, smul_comm (((q : ℝ)⁻¹ * (s : ℝ))) b]
  have hβ_lin : ∀ i : Fin (d + 1), ∃ L : (Fin d → ℝ) →ₗ[ℝ] ℝ, ∀ y, L y = βcoord y i - βcoord 0 i := by
    intro i
    refine ⟨{
      toFun := fun y => βcoord y i - βcoord 0 i
      map_add' := fun y₁ y₂ => by
        have h1 : Fin.cons (α := fun _ => ℝ) 1 (y₁ + y₂) - Fin.cons (α := fun _ => ℝ) 1 0 =
            (Fin.cons (α := fun _ => ℝ) 1 y₁ - Fin.cons (α := fun _ => ℝ) 1 0) +
            (Fin.cons (α := fun _ => ℝ) 1 y₂ - Fin.cons (α := fun _ => ℝ) 1 0) := by
          ext c; refine Fin.cases (by simp) (fun j => by simp) c
        simp only [βcoord, Pi.smul_apply, smul_eq_mul, ← mul_sub, ← mul_add]
        congr 1
        have h2 := congrFun (congrArg adjR.mulVec h1) i
        simpa [Matrix.mulVec_sub, Matrix.mulVec_add] using h2
      map_smul' := fun r y => by
        have h1 : Fin.cons (α := fun _ => ℝ) 1 (r • y) - Fin.cons (α := fun _ => ℝ) 1 0 =
            r • (Fin.cons (α := fun _ => ℝ) 1 y - Fin.cons (α := fun _ => ℝ) 1 0) := by
          ext c; refine Fin.cases (by simp) (fun j => by simp) c
        simp only [βcoord, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h2 := congrFun (congrArg adjR.mulVec h1) i
        simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2
        rw [← mul_sub, h2]
        ring }, fun _ => rfl⟩
  exact ⟨μ, hμ_sum, hμ_comb, hdet_upd, βcoord, hβ_w, hβ_x, hβ_aff, hβ_lin⟩

private lemma barycentric_coords_bounds {d v : ℕ} {P : Points d}
    (hP_vol : normVolume P ≤ v)
    (w : Fin (d + 1) → Lattice d) (hw_mem : ∀ i, w i ∈ P)
    (hq_pos : 0 < (simplexDiffMat w).det.natAbs)
    (hw_max : ∀ w' : Fin (d + 1) → Lattice d, (∀ i, w' i ∈ P) →
      (simplexDiffMat w').det.natAbs ≤ (simplexDiffMat w).det.natAbs)
    (x : Lattice d) (hx : x ∈ P) :
    ∃ μ : Fin (d + 1) → ℤ,
      (∑ i : Fin (d + 1), μ i = ((simplexDiffMat w).det.natAbs : ℤ)) ∧
      (∑ i : Fin (d + 1), μ i • w i = ((simplexDiffMat w).det.natAbs : ℤ) • x) ∧
      (∀ i : Fin (d + 1), (μ i).natAbs ≤ (simplexDiffMat w).det.natAbs) ∧
      (Finset.univ.filter fun i : Fin (d + 1) => μ i ≠ 0).card ≤ 2 * v := by
  classical
  let q : ℕ := (simplexDiffMat w).det.natAbs
  obtain ⟨μ, hμ_sum, hμ_comb, hdet_upd, βcoord, hβ_w, hβ_x, hβ_aff, hβ_lin⟩ :=
    barycentric_coords_basic w hq_pos x
  have hμ_le : ∀ i : Fin (d + 1), (μ i).natAbs ≤ q := by
    intro i
    rw [← hdet_upd i]
    refine hw_max (Function.update w i x) fun k => ?_
    by_cases hk : k = i
    · subst hk; simpa using hx
    · simpa [hk] using hw_mem k
  let Neg : Finset (Fin (d + 1)) := Finset.univ.filter fun i => μ i < 0
  let D : Fin (d + 1) → Points d := fun i => Finset.univ.image (Function.update w i x)
  have hD_sub : ∀ i, D i ⊆ P := by
    intro i y hy
    rcases Finset.mem_image.mp hy with ⟨k, -, rfl⟩
    by_cases hk : k = i
    · subst hk; simpa using hx
    · simpa [hk] using hw_mem k
  have hT_D_null : ∀ i ∈ Neg, volume (hull (Finset.univ.image w) ∩ hull (D i)) = 0 := by
    intro i hi
    have hμi_neg : μ i < 0 := (Finset.mem_filter.mp hi).2
    have hT_nn : ∀ y ∈ hull (Finset.univ.image w), 0 ≤ βcoord y i := by
      have hconv : Convex ℝ {y : Fin d → ℝ | 0 ≤ βcoord y i} := by
        intro y₁ hy₁ y₂ hy₂ a b ha hb hab
        simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
        rw [hβ_aff y₁ y₂ a b hab, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        nlinarith [hy₁, hy₂]
      refine convexHull_min ?_ hconv
      rintro _ ⟨_, hmem, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨k, -, rfl⟩
      change 0 ≤ βcoord (embLat (w k)) i
      rw [hβ_w k]
      by_cases hk : i = k <;> simp [hk]
    have hDi_np : ∀ y ∈ hull (D i), βcoord y i ≤ 0 := by
      have hconv : Convex ℝ {y : Fin d → ℝ | βcoord y i ≤ 0} := by
        intro y₁ hy₁ y₂ hy₂ a b ha hb hab
        simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
        rw [hβ_aff y₁ y₂ a b hab, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        nlinarith [hy₁, hy₂]
      refine convexHull_min ?_ hconv
      rintro _ ⟨_, hmem, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨k, -, rfl⟩
      change βcoord (embLat (Function.update w i x k)) i ≤ 0
      by_cases hk : k = i
      · subst hk
        rw [Function.update_self, hβ_x]
        exact div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hμi_neg.le) (Nat.cast_nonneg q)
      · rw [Function.update_of_ne hk, hβ_w k, Pi.single_eq_of_ne (Ne.symm hk)]
    obtain ⟨L, hL⟩ := hβ_lin i
    have hsub : hull (Finset.univ.image w) ∩ hull (D i) ⊆ {y : Fin d → ℝ | L y = -βcoord 0 i} := by
      intro y hy
      have h0 : βcoord y i = 0 := le_antisymm (hDi_np y hy.2) (hT_nn y hy.1)
      change L y = -βcoord 0 i
      rw [hL y, h0, zero_sub]
    have hlin_ne : L ≠ 0 := by
      intro h0
      have hw1 := congrArg (fun f : (Fin d → ℝ) →ₗ[ℝ] ℝ => f (embLat (w i))) h0
      have hx1 := congrArg (fun f : (Fin d → ℝ) →ₗ[ℝ] ℝ => f (embLat x)) h0
      rw [hL, hβ_w i, Pi.single_eq_same] at hw1
      rw [hL, hβ_x i] at hx1
      simp only [LinearMap.zero_apply] at hw1 hx1
      have hneg : (μ i : ℝ) / (q : ℝ) < 0 :=
        div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hμi_neg) (Nat.cast_pos.mpr hq_pos)
      linarith
    exact measure_mono_null hsub (measure_eq_zero_of_linear_eq L hlin_ne (-βcoord 0 i))
  have hDD_null : ∀ i ∈ Neg, ∀ j ∈ Neg, i ≠ j → volume (hull (D i) ∩ hull (D j)) = 0 := by
    intro i hi j hj hij
    have hμi_neg : (μ i : ℝ) / (q : ℝ) < 0 :=
      div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr (Finset.mem_filter.mp hi).2) (Nat.cast_pos.mpr hq_pos)
    have hμj_neg : (μ j : ℝ) / (q : ℝ) < 0 :=
      div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr (Finset.mem_filter.mp hj).2) (Nat.cast_pos.mpr hq_pos)
    let bi : ℝ := (μ i : ℝ) / (q : ℝ)
    let bj : ℝ := (μ j : ℝ) / (q : ℝ)
    let Lij : (Fin d → ℝ) → ℝ := fun y => bj * βcoord y i - bi * βcoord y j
    have hLij_aff : ∀ (y₁ y₂ : Fin d → ℝ) (a b : ℝ), a + b = 1 →
        Lij (a • y₁ + b • y₂) = a * Lij y₁ + b * Lij y₂ := by
      intro y₁ y₂ a b hab
      simp only [Lij, hβ_aff y₁ y₂ a b hab, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hDi_nn : ∀ y ∈ hull (D i), 0 ≤ Lij y := by
      have hconv : Convex ℝ {y : Fin d → ℝ | 0 ≤ Lij y} := by
        intro y₁ hy₁ y₂ hy₂ a b ha hb hab
        simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
        rw [hLij_aff y₁ y₂ a b hab]
        nlinarith [hy₁, hy₂]
      refine convexHull_min ?_ hconv
      rintro _ ⟨_, hmem, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨k, -, rfl⟩
      change 0 ≤ Lij (embLat (Function.update w i x k))
      by_cases hki : k = i
      · subst hki; simp only [Function.update_self, Lij, hβ_x, bi, bj]; linarith
      · rw [Function.update_of_ne hki]
        simp only [Lij, hβ_w k]
        by_cases hkj : k = j
        · subst hkj; rw [Pi.single_eq_of_ne hij, Pi.single_eq_same]; linarith
        · rw [Pi.single_eq_of_ne (Ne.symm hki), Pi.single_eq_of_ne (Ne.symm hkj)]; linarith
    have hDj_np : ∀ y ∈ hull (D j), Lij y ≤ 0 := by
      have hconv : Convex ℝ {y : Fin d → ℝ | Lij y ≤ 0} := by
        intro y₁ hy₁ y₂ hy₂ a b ha hb hab
        simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
        rw [hLij_aff y₁ y₂ a b hab]
        nlinarith [hy₁, hy₂]
      refine convexHull_min ?_ hconv
      rintro _ ⟨_, hmem, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨k, -, rfl⟩
      change Lij (embLat (Function.update w j x k)) ≤ 0
      by_cases hkj : k = j
      · subst hkj; simp only [Function.update_self, Lij, hβ_x, bi, bj]; linarith
      · rw [Function.update_of_ne hkj]
        simp only [Lij, hβ_w k]
        by_cases hki : k = i
        · subst hki; rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij)]; linarith
        · rw [Pi.single_eq_of_ne (Ne.symm hki), Pi.single_eq_of_ne (Ne.symm hkj)]; linarith
    obtain ⟨Li, hLi⟩ := hβ_lin i
    obtain ⟨Lj, hLj⟩ := hβ_lin j
    let gij : (Fin d → ℝ) →ₗ[ℝ] ℝ := bj • Li - bi • Lj
    have hgij_apply : ∀ y, gij y = Lij y - Lij 0 := by
      intro y
      simp only [gij, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hLi, hLj, Lij]
      ring
    have hgij_ne : gij ≠ 0 := by
      intro h0
      have hx0 := congrArg (fun f : (Fin d → ℝ) →ₗ[ℝ] ℝ => f (embLat x)) h0
      have hwj := congrArg (fun f : (Fin d → ℝ) →ₗ[ℝ] ℝ => f (embLat (w j))) h0
      rw [hgij_apply] at hx0 hwj
      simp only [LinearMap.zero_apply, Lij, hβ_x, hβ_w j, Pi.single_eq_of_ne hij, Pi.single_eq_same,
        bi, bj] at hx0 hwj
      linarith
    have hsub : hull (D i) ∩ hull (D j) ⊆ {y : Fin d → ℝ | gij y = -Lij 0} := by
      intro y hy
      have h0 : Lij y = 0 := le_antisymm (hDj_np y hy.2) (hDi_nn y hy.1)
      change gij y = -Lij 0
      rw [hgij_apply, h0, zero_sub]
    exact measure_mono_null hsub (measure_eq_zero_of_linear_eq gij hgij_ne (-Lij 0))
  have hsum_vol : ∀ F : Finset (Fin (d + 1)), F ⊆ Neg →
      volume (hull (Finset.univ.image w)) + ∑ i ∈ F, volume (hull (D i)) =
        volume (hull (Finset.univ.image w) ∪ ⋃ i ∈ F, hull (D i)) := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; simp
    | insert a F ha ih =>
      intro hsub
      have ha_Neg : a ∈ Neg := hsub (Finset.mem_insert_self a F)
      have hF_Neg : F ⊆ Neg := (Finset.subset_insert a F).trans hsub
      rw [Finset.sum_insert ha, ← add_assoc, add_right_comm, ih hF_Neg]
      have hset_eq : hull (Finset.univ.image w) ∪ ⋃ i ∈ insert a F, hull (D i) =
          (hull (Finset.univ.image w) ∪ ⋃ i ∈ F, hull (D i)) ∪ hull (D a) := by
        ext y
        simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert]
        constructor
        · rintro (h | ⟨i, rfl | hi, h⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr ⟨i, hi, h⟩)
        · rintro ((h | ⟨i, hi, h⟩) | h)
          · exact Or.inl h
          · exact Or.inr ⟨i, Or.inr hi, h⟩
          · exact Or.inr ⟨a, Or.inl rfl, h⟩
      rw [hset_eq]
      have hinter : volume ((hull (Finset.univ.image w) ∪ ⋃ i ∈ F, hull (D i)) ∩ hull (D a)) = 0 := by
        have hdist : (hull (Finset.univ.image w) ∪ ⋃ i ∈ F, hull (D i)) ∩ hull (D a) =
            (hull (Finset.univ.image w) ∩ hull (D a)) ∪ ⋃ i ∈ F, (hull (D i) ∩ hull (D a)) := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion]
          constructor
          · rintro ⟨h1 | ⟨i, hi, h1⟩, h2⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨i, hi, h1, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩)
            · exact ⟨Or.inl h1, h2⟩
            · exact ⟨Or.inr ⟨i, hi, h1⟩, h2⟩
        rw [hdist]
        refine measure_union_null (hT_D_null a ha_Neg) ?_
        exact (measure_biUnion_null_iff (Finset.countable_toSet F)).mpr fun i hi =>
          hDD_null i (hF_Neg hi) a ha_Neg (fun h => ha (h ▸ hi))
      have hadd := measure_union_add_inter (μ := volume) (hull (Finset.univ.image w) ∪ ⋃ i ∈ F, hull (D i)) (measurableSet_hull (D a))
      rw [hinter, add_zero] at hadd
      exact hadd.symm
  have hvol_le : volume (hull (Finset.univ.image w)) + ∑ i ∈ Neg, volume (hull (D i)) ≤ volume (hull P) := by
    rw [hsum_vol Neg (Finset.Subset.refl _)]
    refine measure_mono (Set.union_subset (hull_mono fun y hy => ?_) (Set.iUnion₂_subset fun i _ => hull_mono (hD_sub i)))
    rcases Finset.mem_image.mp hy with ⟨k, -, rfl⟩
    exact hw_mem k
  have hfin_P : volume (hull P) ≠ ⊤ := (isCompact_hull P).measure_lt_top.ne
  have hfin_T : volume (hull (Finset.univ.image w)) ≠ ⊤ := (isCompact_hull _).measure_lt_top.ne
  have hfin_D : ∀ i ∈ Neg, volume (hull (D i)) ≠ ⊤ := fun i _ => (isCompact_hull (D i)).measure_lt_top.ne
  have htoReal : (volume (hull (Finset.univ.image w))).toReal + ∑ i ∈ Neg, (volume (hull (D i))).toReal ≤
      (volume (hull P)).toReal := by
    rw [← ENNReal.toReal_sum hfin_D, ← ENNReal.toReal_add hfin_T (ENNReal.sum_ne_top.mpr hfin_D)]
    exact ENNReal.toReal_mono hfin_P hvol_le
  have hnv_le : (q : ℝ) + ∑ i ∈ Neg, ((μ i).natAbs : ℝ) ≤ (v : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left htoReal (by positivity : (0 : ℝ) ≤ (d.factorial : ℝ))
    rw [mul_add, Finset.mul_sum] at hmul
    have hT_eq : (d.factorial : ℝ) * (volume (hull (Finset.univ.image w))).toReal = (q : ℝ) :=
      normVolume_simplex_eq_natAbs_det w
    have hD_eq : ∀ i ∈ Neg, (d.factorial : ℝ) * (volume (hull (D i))).toReal = ((μ i).natAbs : ℝ) := by
      intro i _
      change normVolume (D i) = _
      rw [normVolume_simplex_eq_natAbs_det (Function.update w i x), hdet_upd i]
    rw [hT_eq, Finset.sum_congr rfl hD_eq] at hmul
    exact hmul.trans hP_vol
  have hneg_sum : ∑ i ∈ Neg, (μ i).natAbs ≤ v - q := by
    have h1 : ((q + ∑ i ∈ Neg, (μ i).natAbs : ℕ) : ℝ) ≤ (v : ℝ) := by
      push_cast; exact hnv_le
    have h2 : q + ∑ i ∈ Neg, (μ i).natAbs ≤ v := by exact_mod_cast h1
    omega
  let Pos : Finset (Fin (d + 1)) := Finset.univ.filter fun i => 0 < μ i
  have hpos_sum_int : (∑ i ∈ Pos, ((μ i).natAbs : ℤ)) - (∑ i ∈ Neg, ((μ i).natAbs : ℤ)) = (q : ℤ) := by
    have hsplit : ∑ i : Fin (d + 1), μ i = (∑ i ∈ Pos, μ i) + (∑ i ∈ Neg, μ i) := by
      have hdisj : Disjoint Pos Neg := Finset.disjoint_filter.mpr fun i _ h1 h2 => by omega
      rw [← Finset.sum_union hdisj]
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Pos, Neg] at hi
      omega
    have hpos_eq : ∑ i ∈ Pos, ((μ i).natAbs : ℤ) = ∑ i ∈ Pos, μ i :=
      Finset.sum_congr rfl fun i hi => Int.natAbs_of_nonneg (Finset.mem_filter.mp hi).2.le
    have hneg_eq : ∑ i ∈ Neg, ((μ i).natAbs : ℤ) = -(∑ i ∈ Neg, μ i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hlt : μ i < 0 := (Finset.mem_filter.mp hi).2
      omega
    rw [hpos_eq, hneg_eq, sub_neg_eq_add, ← hsplit, hμ_sum]
  have hpos_sum : ∑ i ∈ Pos, (μ i).natAbs ≤ v := by
    have h1 : (q : ℕ) + ∑ i ∈ Neg, (μ i).natAbs ≤ v := by
      have h' : ((q + ∑ i ∈ Neg, (μ i).natAbs : ℕ) : ℝ) ≤ (v : ℝ) := by push_cast; exact hnv_le
      exact_mod_cast h'
    have h2 : (∑ i ∈ Pos, (μ i).natAbs : ℤ) = (q : ℤ) + ∑ i ∈ Neg, ((μ i).natAbs : ℤ) := by linarith
    have h3 : ∑ i ∈ Pos, (μ i).natAbs = q + ∑ i ∈ Neg, (μ i).natAbs := by exact_mod_cast h2
    omega
  have hsupp_card : (Finset.univ.filter fun i : Fin (d + 1) => μ i ≠ 0).card ≤ 2 * v := by
    have hsub : (Finset.univ.filter fun i : Fin (d + 1) => μ i ≠ 0) ⊆ Pos ∪ Neg := by
      intro i hi
      have hne : μ i ≠ 0 := (Finset.mem_filter.mp hi).2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Pos, Neg]
      omega
    have hcard_pos : Pos.card ≤ ∑ i ∈ Pos, (μ i).natAbs := by
      calc Pos.card = ∑ _i ∈ Pos, 1 := by simp
        _ ≤ ∑ i ∈ Pos, (μ i).natAbs := Finset.sum_le_sum fun i hi => by
            have := (Finset.mem_filter.mp hi).2; omega
    have hcard_neg : Neg.card ≤ ∑ i ∈ Neg, (μ i).natAbs := by
      calc Neg.card = ∑ _i ∈ Neg, 1 := by simp
        _ ≤ ∑ i ∈ Neg, (μ i).natAbs := Finset.sum_le_sum fun i hi => by
            have := (Finset.mem_filter.mp hi).2; omega
    calc (Finset.univ.filter fun i : Fin (d + 1) => μ i ≠ 0).card
        ≤ (Pos ∪ Neg).card := Finset.card_le_card hsub
      _ ≤ Pos.card + Neg.card := Finset.card_union_le Pos Neg
      _ ≤ (∑ i ∈ Pos, (μ i).natAbs) + (∑ i ∈ Neg, (μ i).natAbs) := add_le_add hcard_pos hcard_neg
      _ ≤ v + (v - q) := add_le_add hpos_sum hneg_sum
      _ ≤ 2 * v := by omega
  exact ⟨μ, hμ_sum, hμ_comb, hμ_le, hsupp_card⟩

private abbrev Header (v : ℕ) :=
  Σ (q0 : Fin (v - 1)),
    Law (q0.1 + 1) ×
    (Σ (k : Fin (2 * v * v + 1)),
      (Fin k.1 → Fin (q0.1 + 1)) ×
      (Σ (m : Fin v),
        Fin m.1 → Fin k.1 → Fin (2 * v + 1)))

private structure NonSimplexWitness (v d : ℕ) (c : Quotient (latticeEquiv d)) where
  P : Points d
  hmk : Quotient.mk (latticeEquiv d) P = c
  hlat : ∀ x : Lattice d, x ∈ P ↔ embLat x ∈ hull P
  q0 : Fin (v - 1)
  w : Fin (d + 1) → Lattice d
  hdet : (simplexDiffMat w).det.natAbs = q0.1 + 1
  k : Fin (2 * v * v + 1)
  hk_le : k.1 ≤ d + 1
  m : Fin v
  x : Fin m.1 → Lattice d
  hhull : hull (Finset.univ.image w ∪ Finset.univ.image x) = hull P
  μ : Fin m.1 → Fin (d + 1) → ℤ
  hμ_sum : ∀ r, ∑ i : Fin (d + 1), μ r i = (q0.1 + 1 : ℤ)
  hμ_comb : ∀ r, ∑ i : Fin (d + 1), μ r i • w i = (q0.1 + 1 : ℤ) • x r
  hμ_bound : ∀ r i, (μ r i).natAbs ≤ q0.1 + 1
  hμ_zero : ∀ r (i : Fin (d + 1)), k.1 ≤ i.1 → μ r i = 0

private lemma det_simplexDiffMat_comp_perm {d : ℕ}
    (w : Fin (d + 1) → Lattice d) (τ : Equiv.Perm (Fin (d + 1))) :
    (simplexDiffMat (w ∘ τ)).det.natAbs = (simplexDiffMat w).det.natAbs := by
  rw [← det_affineEvalMat_eq_det_simplexDiffMat, ← det_affineEvalMat_eq_det_simplexDiffMat]
  have hsub : affineEvalMat (w ∘ τ) = (affineEvalMat w).submatrix τ id := by
    ext r c
    refine Fin.cases rfl (fun j => rfl) c
  rw [hsub, Matrix.det_permute τ (affineEvalMat w), Int.natAbs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]

private lemma exists_nonSimplexWitness {v d : ℕ} (hv : 0 < v)
    {c : Quotient (latticeEquiv d)} (hc : c ∈ classes d v \ simplexLayer d v) :
    Nonempty (NonSimplexWitness v d c) := by
  classical
  rcases hc with ⟨⟨P, hmk, hlat, hpos, hle⟩, hnot_simp⟩
  obtain ⟨w₀, hw₀_mem, hq_pos, hw₀_max⟩ := exists_max_vol_simplex hpos
  let q : ℕ := (simplexDiffMat w₀).det.natAbs
  have hdet₀ : (simplexDiffMat w₀).det ≠ 0 := by
    intro h0; rw [h0] at hq_pos; simp at hq_pos
  have hT₀_sub : Finset.univ.image w₀ ⊆ P := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨i, -, rfl⟩; exact hw₀_mem i
  have hT₀_vol : normVolume (Finset.univ.image w₀) = (q : ℝ) :=
    normVolume_simplex_eq_natAbs_det w₀
  have hq_le : q ≤ v := by
    have h1 : (q : ℝ) ≤ (v : ℝ) := by
      rw [← hT₀_vol]; exact (normVolume_mono hT₀_sub).trans hle
    exact_mod_cast h1
  have hq_lt : q < v := by
    by_contra hge
    have hq_eq : q = v := by omega
    have hvol_eq : (v : ℝ) - (0 : ℕ) ≤ normVolume (Finset.univ.image w₀) := by
      simp only [Nat.cast_zero, sub_zero, hT₀_vol, hq_eq, le_refl]
    obtain ⟨E0, -, hE0_card, hE0_hull⟩ := exists_extra_points hle w₀ hdet₀ 0
      (Finset.univ.image w₀) hT₀_sub (fun i => Finset.mem_image_of_mem w₀ (Finset.mem_univ i)) hvol_eq
    have hE0_empty : E0 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hE0_card)
    rw [hE0_empty, Finset.union_empty] at hE0_hull
    have hw₀_inj : Function.Injective w₀ := by
      intro i j hij
      by_contra hne
      have hrow : affineEvalMat w₀ i = affineEvalMat w₀ j := by
        ext r; refine Fin.cases rfl (fun k' => by simp [affineEvalMat, hij]) r
      have h0 : (affineEvalMat w₀).det = 0 := Matrix.det_zero_of_row_eq hne hrow
      rw [det_affineEvalMat_eq_det_simplexDiffMat] at h0
      exact hdet₀ h0
    have hT₀_card : (Finset.univ.image w₀).card = d + 1 := by
      rw [Finset.card_image_of_injective _ hw₀_inj, Finset.card_univ, Fintype.card_fin]
    have hP_vol_eq : normVolume P = (v : ℝ) := by
      have : normVolume P = normVolume (Finset.univ.image w₀) := by unfold normVolume; rw [hE0_hull]
      rw [this, hT₀_vol, hq_eq]
    apply hnot_simp
    exact ⟨⟨P, hmk, hlat, hpos, hle⟩, P, Finset.univ.image w₀, hmk, hP_vol_eq, hT₀_card, hE0_hull⟩
  let q0 : Fin (v - 1) := ⟨q - 1, by omega⟩
  have hq0_eq : q0.1 + 1 = q := by simp only [q0]; omega
  have hvol_T0 : (v : ℝ) - ((v - q : ℕ) : ℝ) ≤ normVolume (Finset.univ.image w₀) := by
    rw [hT₀_vol, Nat.cast_sub hq_le]; linarith
  obtain ⟨E, hE_sub, hE_card, hE_hull⟩ := exists_extra_points hle w₀ hdet₀ (v - q)
    (Finset.univ.image w₀) hT₀_sub (fun i => Finset.mem_image_of_mem w₀ (Finset.mem_univ i)) hvol_T0
  let m : Fin v := ⟨E.card, by omega⟩
  let eE : Fin m.1 ≃ E := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let x : Fin m.1 → Lattice d := fun r => (eE r).1
  have himg_x : Finset.univ.image x = E := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, x]
    constructor
    · rintro ⟨r, rfl⟩; exact (eE r).2
    · intro hy; exact ⟨eE.symm ⟨y, hy⟩, by simp⟩
  have hbary : ∀ r : Fin m.1, ∃ μr : Fin (d + 1) → ℤ,
      (∑ i : Fin (d + 1), μr i = (q : ℤ)) ∧
      (∑ i : Fin (d + 1), μr i • w₀ i = (q : ℤ) • x r) ∧
      (∀ i : Fin (d + 1), (μr i).natAbs ≤ q) ∧
      (Finset.univ.filter fun i : Fin (d + 1) => μr i ≠ 0).card ≤ 2 * v := fun r =>
    barycentric_coords_bounds hle w₀ hw₀_mem hq_pos hw₀_max (x r) (hE_sub (eE r).2)
  let μ₀ : Fin m.1 → Fin (d + 1) → ℤ := fun r => (hbary r).choose
  have hμ₀_sum : ∀ r, ∑ i : Fin (d + 1), μ₀ r i = (q : ℤ) := fun r => (hbary r).choose_spec.1
  have hμ₀_comb : ∀ r, ∑ i : Fin (d + 1), μ₀ r i • w₀ i = (q : ℤ) • x r := fun r => (hbary r).choose_spec.2.1
  have hμ₀_bound : ∀ r i, (μ₀ r i).natAbs ≤ q := fun r => (hbary r).choose_spec.2.2.1
  have hμ₀_supp : ∀ r, (Finset.univ.filter fun i : Fin (d + 1) => μ₀ r i ≠ 0).card ≤ 2 * v :=
    fun r => (hbary r).choose_spec.2.2.2
  let S_mark : Finset (Fin (d + 1)) :=
    Finset.univ.biUnion fun r : Fin m.1 => Finset.univ.filter fun i : Fin (d + 1) => μ₀ r i ≠ 0
  have hS_card_le : S_mark.card ≤ 2 * v * v := by
    calc S_mark.card
        ≤ ∑ r : Fin m.1, (Finset.univ.filter fun i : Fin (d + 1) => μ₀ r i ≠ 0).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin m.1, 2 * v := Finset.sum_le_sum fun r _ => hμ₀_supp r
      _ = m.1 * (2 * v) := by simp
      _ ≤ v * (2 * v) := Nat.mul_le_mul_right (2 * v) (le_of_lt m.2)
      _ = 2 * v * v := by ring
  let k : Fin (2 * v * v + 1) := ⟨S_mark.card, by omega⟩
  have hk_le : k.1 ≤ d + 1 := by
    simpa [k] using (Finset.card_le_univ S_mark)
  let A1 : Finset (Fin (d + 1)) := Finset.univ.filter fun i : Fin (d + 1) => i.1 < k.1
  have hA1_card : A1.card = S_mark.card := by
    have hbij : (Finset.univ : Finset (Fin k.1)).card = A1.card := by
      refine Finset.card_bij (fun j _ => ⟨j.1, lt_of_lt_of_le j.2 hk_le⟩) ?_ ?_ ?_
      · intro j _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
      · intro j₁ _ j₂ _ h
        exact Fin.ext (congrArg (fun u : Fin (d + 1) => u.1) h)
      · intro i hi
        have hlt : i.1 < k.1 := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [← hbij, Finset.card_univ, Fintype.card_fin]
  let eIn : {i : Fin (d + 1) // i ∈ A1} ≃ {i : Fin (d + 1) // i ∈ S_mark} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, hA1_card])
  let eOut : {i : Fin (d + 1) // i ∉ A1} ≃ {i : Fin (d + 1) // i ∉ S_mark} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, hA1_card])
  let τ : Equiv.Perm (Fin (d + 1)) :=
    (Equiv.sumCompl (· ∈ A1)).symm.trans ((Equiv.sumCongr eIn eOut).trans (Equiv.sumCompl (· ∈ S_mark)))
  have hτ_out : ∀ i : Fin (d + 1), k.1 ≤ i.1 → τ i ∉ S_mark := by
    intro i hi
    have hnotA1 : i ∉ A1 := by
      simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have h1 : (Equiv.sumCompl (· ∈ A1)).symm i = Sum.inr ⟨i, hnotA1⟩ := by
      apply (Equiv.sumCompl (· ∈ A1)).injective
      simp
    change (Equiv.sumCompl (· ∈ S_mark)) ((Equiv.sumCongr eIn eOut) ((Equiv.sumCompl (· ∈ A1)).symm i)) ∉ S_mark
    rw [h1]
    exact (eOut ⟨i, hnotA1⟩).2
  let w : Fin (d + 1) → Lattice d := w₀ ∘ τ
  let μ : Fin m.1 → Fin (d + 1) → ℤ := fun r i => μ₀ r (τ i)
  refine ⟨⟨P, hmk, hlat, q0, w, ?_, k, hk_le, m, x, ?_, μ, ?_, ?_, ?_, ?_⟩⟩
  · rw [det_simplexDiffMat_comp_perm, hq0_eq]
  · have himg_w : Finset.univ.image w = Finset.univ.image w₀ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, w, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ => ⟨τ i, hi⟩, fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using hj⟩⟩
    rw [himg_w, himg_x, hE_hull]
  · intro r
    have hq0_int : (q0.1 : ℤ) + 1 = (q : ℤ) := by exact_mod_cast hq0_eq
    rw [hq0_int, ← hμ₀_sum r]
    exact Fintype.sum_equiv τ _ _ fun _ => rfl
  · intro r
    have hq0_int : (q0.1 : ℤ) + 1 = (q : ℤ) := by exact_mod_cast hq0_eq
    rw [hq0_int, ← hμ₀_comb r]
    exact Fintype.sum_equiv τ _ _ fun _ => rfl
  · intro r i
    rw [hq0_eq]
    exact hμ₀_bound r (τ i)
  · intro r i hi
    have hnotS := hτ_out i hi
    by_contra hne
    apply hnotS
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩

private noncomputable def encodeWitness {v d : ℕ} {c : Quotient (latticeEquiv d)}
    (W : NonSimplexWitness v d c) :
    Header v × Sym (Fin (v - 1)) (d + 1) :=
  let A := affineEvalLin W.w
  have hdetA : LinearMap.det A ≠ 0 := by
    rw [det_affineEvalLin]
    intro h0; have := W.hdet; rw [h0] at this; simp at this
  have hcard : Nat.card ((Fin (d + 1) → ℤ) ⧸ LinearMap.range A) = W.q0.1 + 1 := by
    rw [(card_quotient_range_eq_natAbs_det A hdetA).2, det_affineEvalLin, W.hdet]
  have _ : Finite ((Fin (d + 1) → ℤ) ⧸ LinearMap.range A) :=
    Nat.finite_of_card_ne_zero (by omega)
  let α : ((Fin (d + 1) → ℤ) ⧸ LinearMap.range A) ≃ Fin (W.q0.1 + 1) :=
    Finite.equivFinOfCardEq hcard
  let t : Law (W.q0.1 + 1) := (tableEquivOfEquiv α).1
  let χ : Fin (d + 1) → Fin (W.q0.1 + 1) := fun i => α (Submodule.Quotient.mk (Pi.single i 1))
  let χ_mark : Fin W.k.1 → Fin (W.q0.1 + 1) :=
    fun j => χ ⟨j.1, lt_of_lt_of_le j.2 W.hk_le⟩
  let μ_mark : Fin W.m.1 → Fin W.k.1 → Fin (2 * v + 1) :=
    fun r j =>
      let idx : Fin (d + 1) := ⟨j.1, lt_of_lt_of_le j.2 W.hk_le⟩
      ⟨(W.μ r idx + (v : ℤ)).toNat, by
        have hb := W.hμ_bound r idx
        have hq : W.q0.1 + 1 ≤ v - 1 := W.q0.2
        omega⟩
  let hdr : Header v := ⟨W.q0, t, W.k, χ_mark, W.m, μ_mark⟩
  let tail : Sym (Fin (v - 1)) (d + 1) :=
    ⟨Finset.univ.val.map fun i : Fin (d + 1) => Fin.castLE (by have := W.q0.2; omega) (χ i), by simp⟩
  (hdr, tail)

private lemma encodeWitness_injective {v d : ℕ}
    {c₁ c₂ : Quotient (latticeEquiv d)}
    (W₁ : NonSimplexWitness v d c₁) (W₂ : NonSimplexWitness v d c₂)
    (heq : encodeWitness W₁ = encodeWitness W₂) :
    c₁ = c₂ := by
  classical
  rcases W₁ with ⟨P₁, hmk₁, hlat₁, q0₁, w₁, hdet₁, k₁, hk_le₁, m₁, x₁, hhull₁, μ₁,
    hμ_sum₁, hμ_comb₁, hμ_bound₁, hμ_zero₁⟩
  rcases W₂ with ⟨P₂, hmk₂, hlat₂, q0₂, w₂, hdet₂, k₂, hk_le₂, m₂, x₂, hhull₂, μ₂,
    hμ_sum₂, hμ_comb₂, hμ_bound₂, hμ_zero₂⟩
  have hhdr : (encodeWitness ⟨P₁, hmk₁, hlat₁, q0₁, w₁, hdet₁, k₁, hk_le₁, m₁, x₁, hhull₁, μ₁,
      hμ_sum₁, hμ_comb₁, hμ_bound₁, hμ_zero₁⟩).1 =
    (encodeWitness ⟨P₂, hmk₂, hlat₂, q0₂, w₂, hdet₂, k₂, hk_le₂, m₂, x₂, hhull₂, μ₂,
      hμ_sum₂, hμ_comb₂, hμ_bound₂, hμ_zero₂⟩).1 := congrArg Prod.fst heq
  have htail : (encodeWitness ⟨P₁, hmk₁, hlat₁, q0₁, w₁, hdet₁, k₁, hk_le₁, m₁, x₁, hhull₁, μ₁,
      hμ_sum₁, hμ_comb₁, hμ_bound₁, hμ_zero₁⟩).2 =
    (encodeWitness ⟨P₂, hmk₂, hlat₂, q0₂, w₂, hdet₂, k₂, hk_le₂, m₂, x₂, hhull₂, μ₂,
      hμ_sum₂, hμ_comb₂, hμ_bound₂, hμ_zero₂⟩).2 := congrArg Prod.snd heq
  have hq0 : q0₁ = q0₂ := congrArg Sigma.fst hhdr
  subst hq0
  have hhdr2 := eq_of_heq (Sigma.mk.inj_iff.mp hhdr).2
  have ht_eq : ((encodeWitness ⟨P₁, hmk₁, hlat₁, q0₁, w₁, hdet₁, k₁, hk_le₁, m₁, x₁, hhull₁, μ₁,
      hμ_sum₁, hμ_comb₁, hμ_bound₁, hμ_zero₁⟩).1.2).1 =
    ((encodeWitness ⟨P₂, hmk₂, hlat₂, q0₁, w₂, hdet₂, k₂, hk_le₂, m₂, x₂, hhull₂, μ₂,
      hμ_sum₂, hμ_comb₂, hμ_bound₂, hμ_zero₂⟩).1.2).1 := congrArg Prod.fst hhdr2
  have hhdr3 := congrArg Prod.snd hhdr2
  have hk_eq : k₁ = k₂ := congrArg Sigma.fst hhdr3
  subst hk_eq
  have hhdr4 := eq_of_heq (Sigma.mk.inj_iff.mp hhdr3).2
  have hχ_mark_eq := congrArg Prod.fst hhdr4
  have hhdr5 := congrArg Prod.snd hhdr4
  have hm_eq : m₁ = m₂ := congrArg Sigma.fst hhdr5
  subst hm_eq
  have hμ_mark_eq := eq_of_heq (Sigma.mk.inj_iff.mp hhdr5).2
  -- Set up quotient groups H₁, H₂ and bijections α₁, α₂
  have hdetA₁ : LinearMap.det (affineEvalLin w₁) ≠ 0 := by
    rw [det_affineEvalLin]; intro h0; rw [h0] at hdet₁; simp at hdet₁
  have hdetA₂ : LinearMap.det (affineEvalLin w₂) ≠ 0 := by
    rw [det_affineEvalLin]; intro h0; rw [h0] at hdet₂; simp at hdet₂
  let H₁ := (Fin (d + 1) → ℤ) ⧸ LinearMap.range (affineEvalLin w₁)
  let H₂ := (Fin (d + 1) → ℤ) ⧸ LinearMap.range (affineEvalLin w₂)
  have hcard₁ : Nat.card H₁ = q0₁.1 + 1 := by
    rw [(card_quotient_range_eq_natAbs_det (affineEvalLin w₁) hdetA₁).2, det_affineEvalLin, hdet₁]
  have hcard₂ : Nat.card H₂ = q0₁.1 + 1 := by
    rw [(card_quotient_range_eq_natAbs_det (affineEvalLin w₂) hdetA₂).2, det_affineEvalLin, hdet₂]
  have _ : Finite H₁ := Nat.finite_of_card_ne_zero (by omega)
  have _ : Finite H₂ := Nat.finite_of_card_ne_zero (by omega)
  let α₁ : H₁ ≃ Fin (q0₁.1 + 1) := Finite.equivFinOfCardEq hcard₁
  let α₂ : H₂ ≃ Fin (q0₁.1 + 1) := Finite.equivFinOfCardEq hcard₂
  let χ₁ : Fin (d + 1) → Fin (q0₁.1 + 1) := fun i => α₁ (Submodule.Quotient.mk (Pi.single i 1))
  let χ₂ : Fin (d + 1) → Fin (q0₁.1 + 1) := fun i => α₂ (Submodule.Quotient.mk (Pi.single i 1))
  have ht_law : (tableEquivOfEquiv α₁).1 = (tableEquivOfEquiv α₂).1 := ht_eq
  have hχ_agree_lt : ∀ i : Fin (d + 1), i.1 < k₁.1 → χ₁ i = χ₂ i := by
    intro i hi
    have h1 := congrFun hχ_mark_eq ⟨i.1, hi⟩
    exact h1
  have hμ_agree : ∀ (r : Fin m₁.1) (i : Fin (d + 1)), i.1 < k₁.1 → μ₁ r i = μ₂ r i := by
    intro r i hi
    have h1 := congrArg Fin.val (congrFun (congrFun hμ_mark_eq r) ⟨i.1, hi⟩)
    dsimp only [encodeWitness] at h1
    have h1' : (μ₁ r i + (v : ℤ)).toNat = (μ₂ r i + (v : ℤ)).toNat := h1
    have hb₁ := hμ_bound₁ r i
    have hb₂ := hμ_bound₂ r i
    have hq := q0₁.2
    omega
  have hcount_all : ∀ a : Fin (q0₁.1 + 1),
      (Finset.univ.filter fun i : Fin (d + 1) => χ₁ i = a).card =
        (Finset.univ.filter fun i : Fin (d + 1) => χ₂ i = a).card := by
    intro a
    let castA : Fin (v - 1) := Fin.castLE (by have := q0₁.2; omega) a
    have hcnt := congrArg (fun s : Sym (Fin (v - 1)) (d + 1) => Multiset.count castA s.1) htail
    dsimp only [encodeWitness] at hcnt
    have hcount_eq : ∀ χ : Fin (d + 1) → Fin (q0₁.1 + 1),
        Multiset.count castA (Finset.univ.val.map fun i : Fin (d + 1) =>
          Fin.castLE (by have := q0₁.2; omega) (χ i)) =
          (Finset.univ.filter fun i : Fin (d + 1) => χ i = a).card := by
      intro χ
      rw [Multiset.count_map]
      have hfilt : Multiset.filter (fun i : Fin (d + 1) =>
          castA = Fin.castLE (by have := q0₁.2; omega) (χ i)) Finset.univ.val =
          (Finset.univ.filter fun i : Fin (d + 1) => χ i = a).val := by
        change Multiset.filter _ Finset.univ.val = Multiset.filter _ Finset.univ.val
        refine Multiset.filter_congr fun i _ => ?_
        simp only [castA, Fin.ext_iff, Fin.val_castLE]
        exact eq_comm
      rw [hfilt]
      rfl
    rw [hcount_eq χ₁, hcount_eq χ₂] at hcnt
    exact hcnt
  have hcount_ge : ∀ a : Fin (q0₁.1 + 1),
      (Finset.univ.filter fun i : Fin (d + 1) => k₁.1 ≤ i.1 ∧ χ₁ i = a).card =
        (Finset.univ.filter fun i : Fin (d + 1) => k₁.1 ≤ i.1 ∧ χ₂ i = a).card := by
    intro a
    have hsplit : ∀ χ : Fin (d + 1) → Fin (q0₁.1 + 1),
        (Finset.univ.filter fun i : Fin (d + 1) => χ i = a).card =
          (Finset.univ.filter fun i : Fin (d + 1) => i.1 < k₁.1 ∧ χ i = a).card +
          (Finset.univ.filter fun i : Fin (d + 1) => k₁.1 ≤ i.1 ∧ χ i = a).card := by
      intro χ
      have hdisj : Disjoint
          (Finset.univ.filter fun i : Fin (d + 1) => i.1 < k₁.1 ∧ χ i = a)
          (Finset.univ.filter fun i : Fin (d + 1) => k₁.1 ≤ i.1 ∧ χ i = a) :=
        Finset.disjoint_filter.mpr fun i _ h1 h2 => by omega
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h; by_cases hlt : i.1 < k₁.1
        · exact Or.inl ⟨hlt, h⟩
        · exact Or.inr ⟨by omega, h⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    have hlt_eq : (Finset.univ.filter fun i : Fin (d + 1) => i.1 < k₁.1 ∧ χ₁ i = a) =
        (Finset.univ.filter fun i : Fin (d + 1) => i.1 < k₁.1 ∧ χ₂ i = a) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨hlt, h⟩
      · exact ⟨hlt, (hχ_agree_lt i hlt).symm.trans h⟩
      · exact ⟨hlt, (hχ_agree_lt i hlt).trans h⟩
    have h1 := hcount_all a
    rw [hsplit χ₁, hsplit χ₂, hlt_eq] at h1
    omega
  -- Construct permutation σ fixing {i | i.1 < k₁.1} and matching χ₁, χ₂ on {i | k₁.1 ≤ i.1}
  let Tail : Set (Fin (d + 1)) := {i : Fin (d + 1) | k₁.1 ≤ i.1}
  let fiberEquiv : ∀ a : Fin (q0₁.1 + 1),
      {i : Tail // χ₁ i.1 = a} ≃ {j : Tail // χ₂ j.1 = a} := fun a =>
    Fintype.equivOfCardEq (by
      have hcard_fib : ∀ χ : Fin (d + 1) → Fin (q0₁.1 + 1),
          Fintype.card {i : Tail // χ i.1 = a} =
            (Finset.univ.filter fun i : Fin (d + 1) => k₁.1 ≤ i.1 ∧ χ i = a).card := by
        intro χ
        let e : {i : Tail // χ i.1 = a} ≃
            {i : Fin (d + 1) // i ∈ Finset.univ.filter fun i : Fin (d + 1) => k₁.1 ≤ i.1 ∧ χ i = a} :=
          { toFun := fun x => ⟨x.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1.2, x.2⟩⟩
            invFun := fun y => ⟨⟨y.1, (Finset.mem_filter.mp y.2).2.1⟩, (Finset.mem_filter.mp y.2).2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr e, Fintype.card_coe]
      rw [hcard_fib χ₁, hcard_fib χ₂, hcount_ge a])
  let σTail : Equiv.Perm Tail :=
    ((Equiv.sigmaFiberEquiv (fun i : Tail => χ₁ i.1)).symm.trans
      (Equiv.sigmaCongrRight fiberEquiv)).trans
        (Equiv.sigmaFiberEquiv (fun j : Tail => χ₂ j.1))
  have hσTail_χ : ∀ i : Tail, χ₁ i.1 = χ₂ (σTail i).1 := by
    intro i
    change χ₁ i.1 = χ₂ (fiberEquiv (χ₁ i.1) ⟨i, rfl⟩).1.1
    exact (fiberEquiv (χ₁ i.1) ⟨i, rfl⟩).2.symm
  let σ : Equiv.Perm (Fin (d + 1)) :=
    (Equiv.sumCompl (· ∈ Tail)).symm.trans
      ((Equiv.sumCongr σTail (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Tail)))
  have hσ_lt : ∀ i : Fin (d + 1), i.1 < k₁.1 → σ i = i := by
    intro i hi
    have hnot : i ∉ Tail := by simp only [Tail, Set.mem_ofPred_eq]; omega
    have h1 : (Equiv.sumCompl (· ∈ Tail)).symm i = Sum.inr ⟨i, hnot⟩ := by
      apply (Equiv.sumCompl (· ∈ Tail)).injective; simp
    change (Equiv.sumCompl (· ∈ Tail)) ((Equiv.sumCongr σTail (Equiv.refl _)) ((Equiv.sumCompl (· ∈ Tail)).symm i)) = i
    rw [h1]; rfl
  have hσ_ge : ∀ i : Fin (d + 1), k₁.1 ≤ i.1 → k₁.1 ≤ (σ i).1 := by
    intro i hi
    have hmem : i ∈ Tail := hi
    have h1 : (Equiv.sumCompl (· ∈ Tail)).symm i = Sum.inl ⟨i, hmem⟩ := by
      apply (Equiv.sumCompl (· ∈ Tail)).injective; simp
    change k₁.1 ≤ ((Equiv.sumCompl (· ∈ Tail)) ((Equiv.sumCongr σTail (Equiv.refl _)) ((Equiv.sumCompl (· ∈ Tail)).symm i))).1
    rw [h1]
    exact (σTail ⟨i, hmem⟩).2
  have hσ_χ : ∀ i : Fin (d + 1), χ₁ i = χ₂ (σ i) := by
    intro i
    by_cases hlt : i.1 < k₁.1
    · rw [hσ_lt i hlt]; exact hχ_agree_lt i hlt
    · have hmem : i ∈ Tail := by simp only [Tail, Set.mem_ofPred_eq]; omega
      have h1 : (Equiv.sumCompl (· ∈ Tail)).symm i = Sum.inl ⟨i, hmem⟩ := by
        apply (Equiv.sumCompl (· ∈ Tail)).injective; simp
      have h2 : σ i = (σTail ⟨i, hmem⟩).1 := by
        change (Equiv.sumCompl (· ∈ Tail)) ((Equiv.sumCongr σTail (Equiv.refl _)) ((Equiv.sumCompl (· ∈ Tail)).symm i)) = _
        rw [h1]; rfl
      rw [h2]
      exact hσTail_χ ⟨i, hmem⟩
  -- Build group isomorphism φ : H₁ ≃+ H₂ from t₁ = t₂
  let φ : H₁ ≃+ H₂ :=
    { toFun := fun x => α₂.symm (α₁ x)
      invFun := fun y => α₁.symm (α₂ y)
      left_inv := fun x => by simp
      right_inv := fun y => by simp
      map_add' := fun x y => by
        have htable := congrFun (congrFun (congrArg Subtype.val ht_law) (α₁ x)) (α₁ y)
        dsimp only [tableEquivOfEquiv] at htable
        simp only [Equiv.symm_apply_apply] at htable
        rw [htable, Equiv.symm_apply_apply] }
  have hφ_single : ∀ i : Fin (d + 1),
      φ (Submodule.Quotient.mk (Pi.single i (1 : ℤ))) =
        Submodule.Quotient.mk (Pi.single (σ i) (1 : ℤ)) := by
    intro i
    change α₂.symm (χ₁ i) = _
    rw [hσ_χ i]
    exact α₂.symm_apply_apply _
  let w₂' : Fin (d + 1) → Lattice d := w₂ ∘ σ
  have hrange_eq : LinearMap.range (affineEvalLin w₁) = LinearMap.range (affineEvalLin w₂') := by
    ext c
    have hc_decomp : c = ∑ i : Fin (d + 1), c i • Pi.single i (1 : ℤ) := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne (Ne.symm hi)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmem1 : c ∈ LinearMap.range (affineEvalLin w₁) ↔
        ∑ i : Fin (d + 1), c i • (Submodule.Quotient.mk (Pi.single i (1 : ℤ)) : H₁) = 0 := by
      rw [← Submodule.Quotient.mk_eq_zero]
      have hmk : (Submodule.Quotient.mk c : H₁) =
          ∑ i : Fin (d + 1), c i • (Submodule.Quotient.mk (Pi.single i (1 : ℤ)) : H₁) := by
        change (LinearMap.range (affineEvalLin w₁)).mkQ c = _
        conv_lhs => rw [hc_decomp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => map_zsmul (LinearMap.range (affineEvalLin w₁)).mkQ (c i) _
      rw [hmk]
    have hmem2 : c ∈ LinearMap.range (affineEvalLin w₂') ↔
        ∑ i : Fin (d + 1), c i • (Submodule.Quotient.mk (Pi.single (σ i) (1 : ℤ)) : H₂) = 0 := by
      have hswap : c ∈ LinearMap.range (affineEvalLin w₂') ↔
          (c ∘ σ.symm) ∈ LinearMap.range (affineEvalLin w₂) := by
        simp only [LinearMap.mem_range]
        constructor
        · rintro ⟨u, hu⟩
          refine ⟨u, ?_⟩
          ext j
          have := congrFun hu (σ.symm j)
          simpa [affineEvalLin_apply, w₂'] using this
        · rintro ⟨u, hu⟩
          refine ⟨u, ?_⟩
          ext i
          have := congrFun hu (σ i)
          simpa [affineEvalLin_apply, w₂'] using this
      rw [hswap, ← Submodule.Quotient.mk_eq_zero]
      have hc' : c ∘ σ.symm = ∑ i : Fin (d + 1), c i • Pi.single (σ i) (1 : ℤ) := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single (σ.symm j)]
        · simp
        · intro i _ hi
          have hne : j ≠ σ i := fun h => hi (by rw [h, σ.symm_apply_apply])
          simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hmk : (Submodule.Quotient.mk (c ∘ σ.symm) : H₂) =
          ∑ i : Fin (d + 1), c i • (Submodule.Quotient.mk (Pi.single (σ i) (1 : ℤ)) : H₂) := by
        change (LinearMap.range (affineEvalLin w₂)).mkQ (c ∘ σ.symm) = _
        conv_lhs => rw [hc']
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => map_zsmul (LinearMap.range (affineEvalLin w₂)).mkQ (c i) _
      rw [hmk]
    rw [hmem1, hmem2]
    have hmap : φ (∑ i : Fin (d + 1), c i • (Submodule.Quotient.mk (Pi.single i (1 : ℤ)) : H₁)) =
        ∑ i : Fin (d + 1), c i • (Submodule.Quotient.mk (Pi.single (σ i) (1 : ℤ)) : H₂) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_zsmul, hφ_single i]
    rw [← hmap]
    exact ⟨fun h => by rw [h, map_zero], fun h => φ.injective (h.trans (map_zero φ).symm)⟩
  have hdet₁_ne : (simplexDiffMat w₁).det ≠ 0 := by
    intro h0; rw [h0] at hdet₁; simp at hdet₁
  have hdet₂'_ne : (simplexDiffMat w₂').det ≠ 0 := by
    intro h0
    have h1 := det_simplexDiffMat_comp_perm w₂ σ
    rw [h0] at h1; simp at h1; rw [← h1] at hdet₂; simp at hdet₂
  obtain ⟨aff, haff_w⟩ := exists_affineEquiv_of_range_eq w₁ w₂' hdet₁_ne hdet₂'_ne hrange_eq
  -- Show aff sends every extra point x₂ r to x₁ r
  have haff_x : ∀ r : Fin m₁.1, aff (x₂ r) = x₁ r := by
    intro r
    have hμ_σ : ∀ i : Fin (d + 1), μ₂ r (σ i) = μ₁ r i := by
      intro i
      by_cases hlt : i.1 < k₁.1
      · rw [hσ_lt i hlt]; exact (hμ_agree r i hlt).symm
      · have hge : k₁.1 ≤ i.1 := by omega
        rw [hμ_zero₁ r i hge, hμ_zero₂ r (σ i) (hσ_ge i hge)]
    have haff_lin : ∀ z : Lattice d, aff z = aff 0 + aff.linear z := fun z => by
      have := aff.map_vadd 0 z
      simpa [add_comm] using this
    have hq_eq : ((q0₁.1 + 1 : ℕ) : ℤ) • aff (x₂ r) = ((q0₁.1 + 1 : ℕ) : ℤ) • x₁ r := by
      have hcomb2 : ∑ i : Fin (d + 1), μ₁ r i • w₂' i = (q0₁.1 + 1 : ℤ) • x₂ r := by
        rw [← hμ_comb₂ r]
        exact Fintype.sum_equiv σ _ _ fun i => by simp [w₂', hμ_σ i]
      calc ((q0₁.1 + 1 : ℕ) : ℤ) • aff (x₂ r)
          = ((q0₁.1 + 1 : ℕ) : ℤ) • (aff 0 + aff.linear (x₂ r)) := by rw [haff_lin]
        _ = ((q0₁.1 + 1 : ℕ) : ℤ) • aff 0 + aff.linear (((q0₁.1 + 1 : ℕ) : ℤ) • x₂ r) := by
            rw [smul_add, map_smul]
        _ = (∑ i : Fin (d + 1), μ₁ r i) • aff 0 + aff.linear (∑ i : Fin (d + 1), μ₁ r i • w₂' i) := by
            push_cast; rw [← hcomb2, ← hμ_sum₁ r]
        _ = ∑ i : Fin (d + 1), μ₁ r i • (aff 0 + aff.linear (w₂' i)) := by
            rw [Finset.sum_smul, map_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_add]
        _ = ∑ i : Fin (d + 1), μ₁ r i • aff (w₂' i) :=
            Finset.sum_congr rfl fun i _ => by rw [← haff_lin]
        _ = ∑ i : Fin (d + 1), μ₁ r i • w₁ i :=
            Finset.sum_congr rfl fun i _ => by rw [haff_w i]
        _ = ((q0₁.1 + 1 : ℕ) : ℤ) • x₁ r := by exact_mod_cast hμ_comb₁ r
    ext j
    have hj := congrFun hq_eq j
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    exact mul_left_cancel₀ (by positivity : ((q0₁.1 + 1 : ℕ) : ℤ) ≠ 0) hj
  have haff_hull : liftAffineEquivReal aff '' hull P₂ = hull P₁ := by
    rw [← hhull₂, ← hhull₁]
    have himg2 : Finset.univ.image w₂' = Finset.univ.image w₂ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, w₂', Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩⟩
    rw [← himg2]
    unfold hull
    change (liftAffineEquivReal aff).toAffineMap '' convexHull ℝ _ = _
    rw [(liftAffineEquivReal aff).toAffineMap.image_convexHull]
    congr 1
    ext y
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, AffineEquiv.coe_toAffineMap]
    constructor
    · rintro ⟨_, ⟨z, (⟨i, rfl⟩ | ⟨r, rfl⟩), rfl⟩, rfl⟩
      · exact ⟨w₁ i, Or.inl ⟨i, rfl⟩, by
          change embLat (w₁ i) = liftAffineEquivReal aff (embLat (w₂' i))
          rw [liftAffineEquivReal_embLat, haff_w i]⟩
      · exact ⟨x₁ r, Or.inr ⟨r, rfl⟩, by
          change embLat (x₁ r) = liftAffineEquivReal aff (embLat (x₂ r))
          rw [liftAffineEquivReal_embLat, haff_x r]⟩
    · rintro ⟨_, (⟨i, rfl⟩ | ⟨r, rfl⟩), rfl⟩
      · exact ⟨embLat (w₂' i), ⟨w₂' i, Or.inl ⟨i, rfl⟩, rfl⟩, by
          change liftAffineEquivReal aff (embLat (w₂' i)) = embLat (w₁ i)
          rw [liftAffineEquivReal_embLat, haff_w i]⟩
      · exact ⟨embLat (x₂ r), ⟨x₂ r, Or.inr ⟨r, rfl⟩, rfl⟩, by
          change liftAffineEquivReal aff (embLat (x₂ r)) = embLat (x₁ r)
          rw [liftAffineEquivReal_embLat, haff_x r]⟩
  have hP_rel : (latticeEquiv d).r P₂ P₁ := by
    refine ⟨aff, fun z => ?_⟩
    rw [hlat₂ z, hlat₁ (aff z), ← haff_hull]
    constructor
    · intro hz; exact ⟨embLat z, hz, liftAffineEquivReal_embLat aff z⟩
    · rintro ⟨y, hy, hyz⟩
      have hye : y = embLat z := (liftAffineEquivReal aff).injective
        (hyz.trans (liftAffineEquivReal_embLat aff z).symm)
      rwa [← hye]
  exact hmk₁.symm.trans ((Quotient.sound hP_rel).symm.trans hmk₂)

private lemma main_H3 : OMA.R_mo_394854_R1.H3 := by
  intro v hv
  let _ : Fintype (Header v) := Fintype.ofFinite (Header v)
  let eH : Header v ≃ Fin (Fintype.card (Header v)) := Fintype.equivFin (Header v)
  refine ⟨Fintype.card (Header v), fun d => ?_⟩
  let f : ↥(classes d v \ simplexLayer d v) → Fin (Fintype.card (Header v)) × Sym (Fin (v - 1)) (d + 1) :=
    fun c =>
      let W := (exists_nonSimplexWitness hv c.2).some
      let p := encodeWitness W
      (eH p.1, p.2)
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ h
    simp only [f, Prod.mk.injEq] at h
    have hp : encodeWitness (exists_nonSimplexWitness hv c₁.2).some =
        encodeWitness (exists_nonSimplexWitness hv c₂.2).some :=
      Prod.ext (eH.injective h.1) h.2
    exact Subtype.ext (encodeWitness_injective _ _ hp)
  exact ⟨⟨f, hf_inj⟩⟩

end OMA.Proof_mo_394854_R1_H3

theorem OMA.solution : OMA.R_mo_394854_R1.H3 :=
  OMA.Proof_mo_394854_R1_H3.main_H3
