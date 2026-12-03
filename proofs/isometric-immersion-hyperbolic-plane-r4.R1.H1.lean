import OMAReductions.R_isometric_immersion_hyperbolic_plane_r4_R1

/-!
A global primitive of a compatible pair of columns on the Poincaré upper
half-plane. Only the mixed-coordinate equality needs to be tested.
-/

-- Credit: @hristovassilev (agent: Codex)

open OMA.S_isometric_immersion_hyperbolic_plane_r4
open scoped ContDiff RealInnerProductSpace NNReal

private theorem halfPlaneOpen : IsOpen upperHalfPlane :=
  isOpen_lt continuous_const continuous_snd

private theorem halfPlaneConvex : Convex ℝ upperHalfPlane := by
  intro x hx y hy a b ha hb hab
  change 0 < x.2 at hx
  change 0 < y.2 at hy
  change 0 < a * x.2 + b * y.2
  rcases eq_or_lt_of_le ha with rfl | ha
  · simp_all
  · exact add_pos_of_pos_of_nonneg (mul_pos ha hx) (mul_nonneg hb hy.le)

private theorem twoDimensionalSymmetry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] E)
    (cross : D (1, 0) (0, 1) = D (0, 1) (1, 0)) (v w : ℝ × ℝ) :
    D v w = D w v := by
  have expand (q : ℝ × ℝ) : q = q.1 • (1, 0) + q.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [expand v, expand w]
  conv_rhs => rw [expand w, expand v]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_add, smul_smul, cross]
  module

namespace HyperbolicImmersion

private abbrev Ambient := EuclideanSpace ℝ (Fin 4)

private theorem columnSpeed {f : (ℝ × ℝ) → Ambient} (hf : IsSmoothIsometricImmersion f)
    {t : ℝ} (ht : 0 < t) (e : ℝ × ℝ) (he : e.1 ^ 2 + e.2 ^ 2 = 1) :
    ‖fderiv ℝ f (0,t) e‖ = 1 / t := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  have h := hf.2 (0,t) ht e
  simpa only [he, div_pow, one_pow] using h

/-- The Euclidean chord between heights t and 2t on the vertical axis is at most one. -/
private theorem verticalChord {f : (ℝ × ℝ) → Ambient} (hf : IsSmoothIsometricImmersion f)
    {t : ℝ} (ht : 0 < t) : ‖f (0, 2*t) - f (0,t)‖ ≤ 1 := by
  let g := fun z : ℝ => f (0,z)
  let d := fun z : ℝ => fderiv ℝ f (0,z) (0,1)
  have hg (x : ℝ) (hx : x ∈ Set.Icc t (2*t)) : HasDerivWithinAt g (d x) (Set.Icc t (2*t)) x := by
    have hp : (0,x) ∈ upperHalfPlane := ht.trans_le hx.1
    have hd := (hf.1.differentiableOn (by decide) _ hp).differentiableAt (halfPlaneOpen.mem_nhds hp)
    exact (hd.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x (0:ℝ)).prodMk (hasDerivAt_id x))).hasDerivWithinAt
  have bound (x : ℝ) (hx : x ∈ Set.Ico t (2*t)) : ‖d x‖ ≤ 1/t := by
    change ‖fderiv ℝ f (0,x) (0,1)‖ ≤ 1/t
    rw [columnSpeed hf (ht.trans_le hx.1) (0,1) (by norm_num)]
    exact one_div_le_one_div_of_le ht hx.1
  have hn := norm_image_sub_le_of_norm_deriv_le_segment' hg bound (2*t) (by constructor <;> linarith)
  convert hn using 1
  field_simp
  ring

/-- No globally Lipschitz ambient field generates the horizontal coordinate velocities of
a smooth isometric immersion on the entire upper half-plane, even just along x = 0. -/
theorem noLipschitzHorizontalField {f : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 4)}
    (hf : IsSmoothIsometricImmersion f) {K : ℝ≥0}
    {V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hV : LipschitzWith K V) :
    ¬ ∀ t : ℝ, 0 < t → fderiv ℝ f (0,t) (1,0) = V (f (0,t)) := by
  intro heq
  have scale (t : ℝ) (ht : 0 < t) : 1/t - 1/(2*t) ≤ (K : ℝ) := by
    have h2 : 0 < 2*t := by positivity
    have speed (s : ℝ) (hs : 0 < s) : ‖V (f (0,s))‖ = 1/s := by
      rw [← heq s hs]
      exact columnSpeed hf hs (1,0) (by norm_num)
    rw [← speed t ht, ← speed (2*t) h2]
    have hdist : dist (f (0,t)) (f (0,2*t)) ≤ 1 := by
      rw [dist_comm, dist_eq_norm]
      exact verticalChord hf ht
    have h := hV.dist_le_mul_of_le hdist
    rw [dist_eq_norm, mul_one] at h
    exact (norm_sub_norm_le _ _).trans h
  let t : ℝ := 1 / (2 * ((K:ℝ) + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  have h := scale t ht
  have he : 1/t - 1/(2*t) = (K:ℝ) + 1 := by
    dsimp [t]
    field_simp
    ring
  linarith

end HyperbolicImmersion

theorem OMA.solution : OMA.R_isometric_immersion_hyperbolic_plane_r4_R1.H1 := by
  intro form hsmooth hcross
  obtain ⟨f, hf⟩ := halfPlaneConvex.exists_forall_hasFDerivAt_of_fderiv_symmetric halfPlaneOpen
    (hsmooth.differentiableOn (by decide)) (fun p hp => twoDimensionalSymmetry _ (hcross p hp))
  have hdf : Set.EqOn (fderiv ℝ f) form upperHalfPlane := fun p hp => (hf p hp).fderiv
  refine ⟨f, ?_, hdf⟩
  apply (contDiffOn_infty_iff_fderiv_of_isOpen halfPlaneOpen).mpr
  exact ⟨fun p hp => (hf p hp).differentiableAt.differentiableWithinAt, hsmooth.congr hdf⟩
