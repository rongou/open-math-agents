import OMAStatements.S_mo_420697
import Mathlib

open Metric NormedSpace Set Filter
open scoped ContDiff InnerProductSpace Manifold Topology
open OMA.S_mo_420697

private lemma pairwise_rad {n : ℕ} (g : SphereDiffeomorph n) (hm : MonotoneRadialExtension g)
    {a b : E n} (ha : a ≠ 0) (hb : b ≠ 0) :
    0 ≤ ⟪radialExtension g b - radialExtension g a, b - a⟫_ℝ := by
  by_cases he : b = a
  · simp [he]
  have h := hm a ha (b-a) (sub_ne_zero.mpr he)
  have h0 : (0 : ℝ) ∈ {t : ℝ | a + t • (b-a) ≠ 0} := by simpa using ha
  have h1 : (1 : ℝ) ∈ {t : ℝ | a + t • (b-a) ≠ 0} := by simpa using hb
  have hh := h h0 h1 zero_le_one
  simpa [inner_sub_left] using (sub_nonneg.mpr hh)

private lemma rad_smul {n : ℕ} (g : SphereDiffeomorph n) (y : Sphere n) {t : ℝ} (ht : 0 < t) :
    radialExtension g (t • (y : E n)) = (g y : E n) := by
  have hy : ‖(y : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hyn : (y : E n) ≠ 0 := by intro h; simp [h] at hy
  have hne : t • (y : E n) ≠ 0 := smul_ne_zero ht.ne' hyn
  rw [radialExtension, dif_neg hne]
  congr 2
  apply Subtype.ext
  simp [NormedSpace.normalize, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hy, smul_smul, ht.ne']

private lemma sphere_id {n : ℕ} (g : SphereDiffeomorph n) (hm : MonotoneRadialExtension g) (x : Sphere n) : g x = x := by
  obtain ⟨y, hy⟩ := g.surjective x
  have hx : ‖(x : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hy' : ‖(y : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hxn : (x : E n) ≠ 0 := by intro h; simp [h] at hx
  have hyn : (y : E n) ≠ 0 := by intro h; simp [h] at hy'
  have hr := rad_smul g x (t := 1) zero_lt_one
  rw [one_smul] at hr
  have hyE : (g y : E n) = (x : E n) := congrArg Subtype.val hy
  have H (t : ℝ) (ht : 0 < t) : 0 ≤ ⟪(g x : E n) - (x : E n), (x : E n) - t • (y : E n)⟫_ℝ := by
    simpa only [hr, rad_smul g y ht, hyE] using pairwise_rad g hm (smul_ne_zero ht.ne' hyn) hxn
  have hc : Continuous (fun t : ℝ => ⟪(g x : E n) - (x : E n), (x : E n) - t • (y : E n)⟫_ℝ) := by fun_prop
  have He : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ ⟪(g x : E n) - (x : E n), (x : E n) - t • (y : E n)⟫_ℝ := Filter.Eventually.mono self_mem_nhdsWithin H
  have H0 := ge_of_tendsto hc.continuousWithinAt.tendsto He
  have hgg : ‖(g x : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp (g x).property
  simp [inner_sub_left, real_inner_self_eq_norm_sq, hx] at H0
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hn := norm_sub_sq_real (g x : E n) (x : E n)
  nlinarith

 theorem OMA.solution : type_of% @OMA.S_mo_420697.main := by
  intro n g hm
  refine ⟨closedBall 0 1, isCompact_closedBall _ _, convex_closedBall _ _, ?_, ?_⟩
  · rw [interior_closedBall _ one_ne_zero]
    simp
  intro v
  have hv : ‖(v : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
  refine ⟨v, ?_, ?_⟩
  · rw [frontier_closedBall _ one_ne_zero]
    ext p
    constructor
    · rintro ⟨hp, t, ht, rfl⟩
      have hh := mem_sphere_zero_iff_norm.mp hp
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos ht, hv] at hh
      simp [hh]
    · rintro rfl
      exact ⟨v.property, 1, zero_lt_one, (one_smul _ _).symm⟩
  · rw [sphere_id g hm v]
    ext u
    have hu : ‖(u : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    constructor
    · intro h
      have hle := h (u : E n) (mem_closedBall_zero_iff.mpr hu.le)
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hu] at hle
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      have hn := norm_sub_sq_real (u : E n) (v : E n)
      nlinarith
    · rintro rfl z hz
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hv]
      have := real_inner_le_norm (u : E n) z
      have hz' := mem_closedBall_zero_iff.mp hz
      nlinarith
