import OMAReductions.R_wp_reinhardt_s_conjecture_R1
import Mathlib

-- Reduction wp-reinhardt-s-conjecture.R1.H2.R1 of Reinhardt conjecture (strictly convex regime)

/-!
Reinhardt conjecture on the minimum lattice packing density of strictly convex centrally symmetric
planar convex bodies (`wp-reinhardt-s-conjecture.R1.H2`), step R1: unconditional proof that every
centered planar ellipse `T '' Metric.closedBall (0 : E) 1` (`T : E ≃L[ℝ] E`) belongs to the
strictly convex centrally symmetric regime (strictly convex frontier with no boundary line
segments, compactness, convexity, nonempty interior, central symmetry), pullback of packing-density
boundedness from any elliptical image `K = T '' Metric.closedBall (0 : E) 1` to the unit disk
`Metric.closedBall (0 : E) 1`, and the `GL(2, ℝ)`-invariant split between:
* `H1`: Centered planar ellipses (`∃ T : E ≃L[ℝ] E, K = T '' Metric.closedBall (0 : E) 1`,
  resolved by Thue hexagonal circle and ellipse lattice-packing theorem).
* `H2`: Non-elliptical strictly convex centrally symmetric planar convex bodies
  (`¬ ∃ T : E ≃L[ℝ] E, K = T '' Metric.closedBall (0 : E) 1`, open Mahler-Reinhardt regime).
-/

open MeasureTheory OMA.S_wp_reinhardt_s_conjecture

namespace OMA.R_wp_reinhardt_s_conjecture_R1_H2_R1

/-- Squared Euclidean norm on `E = EuclideanSpace ℝ (Fin 2)`. -/
private lemma norm_sq_eq (x : E) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq x, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, sq]

/-- The unit disk `Metric.closedBall (0 : E) 1` has strictly convex frontier: its boundary circle
contains no nontrivial line segment. -/
private lemma closedBall_strict_frontier :
    ∀ p ∈ frontier (Metric.closedBall (0 : E) 1),
    ∀ q ∈ frontier (Metric.closedBall (0 : E) 1),
    p ≠ q → ¬ segment ℝ p q ⊆ frontier (Metric.closedBall (0 : E) 1) := by
  intro p hp q hq hpq hsub
  have hfr : frontier (Metric.closedBall (0 : E) 1) = Metric.sphere (0 : E) 1 :=
    frontier_closedBall (0 : E) one_ne_zero
  rw [hfr, mem_sphere_zero_iff_norm] at hp hq
  let m : E := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  have hm_seg : m ∈ segment ℝ p q :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hm_norm : ‖m‖ = 1 := by
    have hm_fr := hsub hm_seg
    rwa [hfr, mem_sphere_zero_iff_norm] at hm_fr
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 = 1 := by
    have h := norm_sq_eq p
    nlinarith
  have hq_sq : q 0 ^ 2 + q 1 ^ 2 = 1 := by
    have h := norm_sq_eq q
    nlinarith
  have hm_sq : (p 0 / 2 + q 0 / 2) ^ 2 + (p 1 / 2 + q 1 / 2) ^ 2 = 1 := by
    have h := norm_sq_eq m
    have hm0 : m 0 = p 0 / 2 + q 0 / 2 := by simp [m]; ring
    have hm1 : m 1 = p 1 / 2 + q 1 / 2 := by simp [m]; ring
    rw [hm0, hm1] at h
    nlinarith
  have hpq0 : p 0 = q 0 := by nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
  have hpq1 : p 1 = q 1 := by nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
  apply hpq
  ext i
  fin_cases i
  · exact hpq0
  · exact hpq1

/-- Every centered planar ellipse `T '' Metric.closedBall (0 : E) 1` (`T : E ≃L[ℝ] E`) has strictly
convex frontier with no nontrivial boundary line segment. -/
private lemma ellipse_strict_frontier (T : E ≃L[ℝ] E) :
    ∀ p ∈ frontier (T '' Metric.closedBall (0 : E) 1),
    ∀ q ∈ frontier (T '' Metric.closedBall (0 : E) 1),
    p ≠ q → ¬ segment ℝ p q ⊆ frontier (T '' Metric.closedBall (0 : E) 1) := by
  intro p hp q hq hpq hsub
  have himg : frontier (T '' Metric.closedBall (0 : E) 1) =
      T '' frontier (Metric.closedBall (0 : E) 1) :=
    (T.toHomeomorph.image_frontier (Metric.closedBall (0 : E) 1)).symm
  rw [himg] at hp hq hsub
  rcases hp with ⟨p₀, hp₀, rfl⟩
  rcases hq with ⟨q₀, hq₀, rfl⟩
  have hpq₀ : p₀ ≠ q₀ := fun h => hpq (congrArg T h)
  apply closedBall_strict_frontier p₀ hp₀ q₀ hq₀ hpq₀
  intro z hz
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  have hTz_seg : T (a • p₀ + b • q₀) ∈ segment ℝ (T p₀) (T q₀) := by
    refine ⟨a, b, ha, hb, hab, ?_⟩
    rw [map_add, map_smul, map_smul]
  rcases hsub hTz_seg with ⟨w, hw, hw_eq⟩
  rwa [← T.injective hw_eq]

/-- Interior commutes with any continuous linear equivalence `T : E ≃L[ℝ] E`. -/
private lemma interior_image_cle (T : E ≃L[ℝ] E) (S : Set E) :
    interior (T '' S) = T '' interior S :=
  (T.toHomeomorph.image_interior S).symm

/-- Every centered planar ellipse `T '' Metric.closedBall (0 : E) 1` satisfies all geometric
hypotheses of the strictly convex centrally symmetric planar convex body class. -/
lemma ellipse_strictly_convex_body (T : E ≃L[ℝ] E) :
    IsCompact (T '' Metric.closedBall (0 : E) 1) ∧
    Convex ℝ (T '' Metric.closedBall (0 : E) 1) ∧
    (interior (T '' Metric.closedBall (0 : E) 1)).Nonempty ∧
    (∀ x ∈ T '' Metric.closedBall (0 : E) 1, -x ∈ T '' Metric.closedBall (0 : E) 1) ∧
    (∀ p ∈ frontier (T '' Metric.closedBall (0 : E) 1),
      ∀ q ∈ frontier (T '' Metric.closedBall (0 : E) 1),
      p ≠ q → ¬ segment ℝ p q ⊆ frontier (T '' Metric.closedBall (0 : E) 1)) := by
  refine ⟨(isCompact_closedBall (0 : E) 1).image T.continuous,
    (convex_closedBall (0 : E) 1).linear_image T.toLinearMap, ?_, ?_,
    ellipse_strict_frontier T⟩
  · rw [interior_image_cle, interior_closedBall (0 : E) one_ne_zero]
    exact ⟨T 0, 0, Metric.mem_ball_self zero_lt_one, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨-x, ?_, map_neg T x⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg]
    simpa [Metric.mem_closedBall, dist_zero_right] using hx

/-- Scaling of `covol` under any continuous linear equivalence `T : E ≃L[ℝ] E`. -/
private lemma covol_map (T : E ≃L[ℝ] E) (b₁ b₂ : E) :
    covol (T b₁) (T b₂) = |LinearMap.det T.toLinearMap| * covol b₁ b₂ := by
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  have hdec : ∀ v : E, v = v 0 • e₀ + v 1 • e₁ := by
    intro v
    ext i
    fin_cases i <;> simp [e₀, e₁]
  have hdet : LinearMap.det T.toLinearMap =
      (T e₀) 0 * (T e₁) 1 - (T e₁) 0 * (T e₀) 1 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis T.toLinearMap,
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, e₀, e₁]
  unfold covol
  rw [hdet, ← abs_mul]
  have hb₁ : T b₁ = b₁ 0 • T e₀ + b₁ 1 • T e₁ := by
    conv_lhs => rw [hdec b₁]
    rw [map_add, map_smul, map_smul]
  have hb₂ : T b₂ = b₂ 0 • T e₀ + b₂ 1 • T e₁ := by
    conv_lhs => rw [hdec b₂]
    rw [map_add, map_smul, map_smul]
  have hb₁0 : (T b₁) 0 = b₁ 0 * (T e₀) 0 + b₁ 1 * (T e₁) 0 := by rw [hb₁]; simp
  have hb₁1 : (T b₁) 1 = b₁ 0 * (T e₀) 1 + b₁ 1 * (T e₁) 1 := by rw [hb₁]; simp
  have hb₂0 : (T b₂) 0 = b₂ 0 * (T e₀) 0 + b₂ 1 * (T e₁) 0 := by rw [hb₂]; simp
  have hb₂1 : (T b₂) 1 = b₂ 0 * (T e₀) 1 + b₂ 1 * (T e₁) 1 := by rw [hb₂]; simp
  rw [hb₁0, hb₁1, hb₂0, hb₂1]
  congr 1
  ring

/-- Every `T : E ≃L[ℝ] E` has strictly positive absolute determinant. -/
private lemma abs_det_pos (T : E ≃L[ℝ] E) :
    0 < |LinearMap.det T.toLinearMap| := by
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  have h1 : covol (T (T.symm e₀)) (T (T.symm e₁)) =
      |LinearMap.det T.toLinearMap| * covol (T.symm e₀) (T.symm e₁) :=
    covol_map T (T.symm e₀) (T.symm e₁)
  rw [T.apply_symm_apply, T.apply_symm_apply] at h1
  have hcov_std : covol e₀ e₁ = 1 := by
    unfold covol
    simp [e₀, e₁]
  rw [hcov_std] at h1
  have hne : |LinearMap.det T.toLinearMap| ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    norm_num at h1
  exact lt_of_le_of_ne (abs_nonneg _) hne.symm

/-- Forward lattice packing equivariance under `T : E ≃L[ℝ] E`. -/
private lemma packs_image_cle (T : E ≃L[ℝ] E) (S : Set E) (b₁ b₂ : E) (h : Packs S b₁ b₂) :
    Packs (T '' S) (T b₁) (T b₂) := by
  intro w hw hw0
  rcases hw with ⟨m, n, rfl⟩
  let v : E := (m : ℝ) • b₁ + (n : ℝ) • b₂
  have hTw : (m : ℝ) • T b₁ + (n : ℝ) • T b₂ = T v := by
    simp [v, map_add, map_smul]
  rw [hTw] at hw0 ⊢
  have hv0 : v ≠ 0 := fun hv => hw0 (by rw [hv, map_zero])
  have hdisj := h v ⟨m, n, rfl⟩ hv0
  have hshift :
      (fun x => x + T v) '' (T '' S) = T '' ((fun x => x + v) '' S) := by
    ext y
    simp only [Set.mem_image, exists_exists_and_eq_and, ← map_add]
  rw [hshift, interior_image_cle, interior_image_cle]
  exact (Set.disjoint_image_iff T.injective).mpr hdisj

/-- Pulling back `BddAbove` of lattice packing densities from `K = T '' Metric.closedBall (0 : E) 1`
to the unit disk `Metric.closedBall (0 : E) 1`. -/
private lemma bddAbove_closedBall_of_ellipse (T : E ≃L[ℝ] E) {K : Set E}
    (hKT : K = T '' Metric.closedBall (0 : E) 1)
    (hbdd : BddAbove {δ | ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧ Packs K b₁ b₂ ∧
      δ = (volume K).toReal / covol b₁ b₂}) :
    BddAbove {δ | ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧
      Packs (Metric.closedBall (0 : E) 1) b₁ b₂ ∧
      δ = (volume (Metric.closedBall (0 : E) 1)).toReal / covol b₁ b₂} := by
  refine hbdd.mono ?_
  rintro δ ⟨b₁, b₂, hcov, hpack, rfl⟩
  subst hKT
  have hdet_pos : 0 < |LinearMap.det T.toLinearMap| := abs_det_pos T
  have hvol : (volume (T '' Metric.closedBall (0 : E) 1)).toReal =
      |LinearMap.det T.toLinearMap| * (volume (Metric.closedBall (0 : E) 1)).toReal := by
    have hm : volume (T '' Metric.closedBall (0 : E) 1) =
        ENNReal.ofReal |LinearMap.det T.toLinearMap| * volume (Metric.closedBall (0 : E) 1) :=
      Measure.addHaar_image_linearMap volume T.toLinearMap (Metric.closedBall (0 : E) 1)
    rw [hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hdet_pos.le]
  refine ⟨T b₁, T b₂, ?_, packs_image_cle T (Metric.closedBall (0 : E) 1) b₁ b₂ hpack, ?_⟩
  · rw [covol_map]
    exact mul_ne_zero hdet_pos.ne' hcov
  · rw [hvol, covol_map, mul_div_mul_left _ _ hdet_pos.ne']

/-- Centered planar ellipses (`∃ T : E ≃L[ℝ] E, K = T '' Metric.closedBall (0 : E) 1`,
Thue hexagonal circle and ellipse lattice-packing theorem). -/
def H1 : Prop :=
  ∀ K : Set E,
    BddAbove {δ | ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧
      Packs (Metric.closedBall (0 : E) 1) b₁ b₂ ∧
      δ = (volume (Metric.closedBall (0 : E) 1)).toReal / covol b₁ b₂} →
    BddAbove {δ | ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧ Packs K b₁ b₂ ∧
      δ = (volume K).toReal / covol b₁ b₂} →
    (∀ T : E ≃L[ℝ] E, latticePackingDensity (T '' K) = latticePackingDensity K) →
    (∃ T : E ≃L[ℝ] E, K = T '' Metric.closedBall (0 : E) 1) →
    smoothedOctagonDensity ≤ latticePackingDensity K

/-- Non-elliptical strictly convex centrally symmetric planar convex bodies
(`¬ ∃ T : E ≃L[ℝ] E, K = T '' Metric.closedBall (0 : E) 1`, Mahler-Reinhardt open regime). -/
def H2 : Prop :=
  ∀ K : Set E,
    IsCompact K →
    Convex ℝ K →
    (interior K).Nonempty →
    (∀ x ∈ K, -x ∈ K) →
    (0 < smoothedOctagonDensity ∧ smoothedOctagonDensity < 1) →
    BddAbove {δ | ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧ Packs K b₁ b₂ ∧
      δ = (volume K).toReal / covol b₁ b₂} →
    latticePackingDensity K ≤ 1 →
    (∀ T : E ≃L[ℝ] E, latticePackingDensity (T '' K) = latticePackingDensity K) →
    (∀ p ∈ frontier K, ∀ q ∈ frontier K, p ≠ q → ¬ segment ℝ p q ⊆ frontier K) →
    (¬ ∃ T : E ≃L[ℝ] E, K = T '' Metric.closedBall (0 : E) 1) →
    smoothedOctagonDensity ≤ latticePackingDensity K

theorem main : H1 → H2 → OMA.R_wp_reinhardt_s_conjecture_R1.H2 := by
  intro h1 h2 K hcomp hconv hne hsymm hbounds hbdd hle1 hgl2 hstrict
  by_cases hell : ∃ T : E ≃L[ℝ] E, K = T '' Metric.closedBall (0 : E) 1
  · rcases hell with ⟨T, hKT⟩
    exact h1 K (bddAbove_closedBall_of_ellipse T hKT hbdd) hbdd hgl2 ⟨T, hKT⟩
  · exact h2 K hcomp hconv hne hsymm hbounds hbdd hle1 hgl2 hstrict hell

end OMA.R_wp_reinhardt_s_conjecture_R1_H2_R1
