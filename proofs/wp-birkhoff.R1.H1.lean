import OMAReductions.R_wp_birkhoff_R1

-- Credit: @Oceanswave

/-!
Proves `wp-birkhoff.R1.H1`: translates a chosen interior point `x₀ ∈ interior Ω` to the origin
and rescales by `r⁻¹ = ‖γ 0 - x₀‖⁻¹ > 0`, verifying invariance of compactness, strict convexity,
smooth boundary, `reflectIn`, `BilliardStep`, `Supports`, `IsCaustic`, and collar integrability,
then transports the resulting affine ellipse back to `Ω`.
-/

open Set Metric OMA.S_wp_birkhoff
open scoped ContDiff Pointwise

private noncomputable def q1 (x₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  r⁻¹ • (x - x₀)

private noncomputable def q2 (x₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  r • y + x₀

private noncomputable def q3 (x₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun := q1 x₀ r
  invFun := q2 x₀ r
  left_inv x := by
    simp only [q1, q2, smul_inv_smul₀ hr.ne', sub_add_cancel]
  right_inv y := by
    simp only [q1, q2, add_sub_cancel_right, inv_smul_smul₀ hr.ne']
  continuous_toFun := (continuous_id.sub continuous_const).const_smul r⁻¹
  continuous_invFun := (continuous_id.const_smul r).add continuous_const

private noncomputable def q4 {r : ℝ} (hr : 0 < r) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := r • x
  invFun x := r⁻¹ • x
  left_inv x := inv_smul_smul₀ hr.ne' x
  right_inv x := smul_inv_smul₀ hr.ne' x
  map_add' x y := smul_add r x y
  map_smul' c x := by
    simp only [RingHom.id_apply, smul_comm r c x]

private noncomputable def q5 (x₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := q2 x₀ r
  invFun := q1 x₀ r
  left_inv y := by
    simp only [q1, q2, add_sub_cancel_right, inv_smul_smul₀ hr.ne']
  right_inv x := by
    simp only [q1, q2, smul_inv_smul₀ hr.ne', sub_add_cancel]
  linear := q4 hr
  map_vadd' p v := by
    show r • (v + p) + x₀ = r • v + (r • p + x₀)
    rw [smul_add]
    abel

private lemma q6 (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    cross (c • u) (c • v) = c ^ 2 * cross u v := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma q7 {c : ℝ} (hc : c ≠ 0) (τ v : EuclideanSpace ℝ (Fin 2)) :
    reflectIn (c • τ) (c • v) = c • reflectIn τ v := by
  simp only [reflectIn, real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  have z7 : 2 * (c * (c * inner ℝ v τ)) / (c ^ 2 * ‖τ‖ ^ 2) =
      2 * inner ℝ v τ / ‖τ‖ ^ 2 := by
    by_cases hτ : ‖τ‖ = 0
    · simp [hτ]
    · field_simp [hc, hτ]
  rw [z7, smul_comm _ c τ, ← smul_sub]

private lemma q8 (x₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (p q : EuclideanSpace ℝ (Fin 2)) :
    Supports (q1 x₀ r '' D) (q1 x₀ r p) (q1 x₀ r q) ↔ Supports D p q := by
  have z3 : 0 < (r⁻¹) ^ 2 := by positivity
  have z8 : ∀ a b : EuclideanSpace ℝ (Fin 2),
      q1 x₀ r a - q1 x₀ r b = r⁻¹ • (a - b) := by
    intro a b
    simp only [q1, ← smul_sub, sub_sub_sub_cancel_right]
  have z0 : ∀ z : EuclideanSpace ℝ (Fin 2),
      cross (q1 x₀ r q - q1 x₀ r p) (q1 x₀ r z - q1 x₀ r p) =
        (r⁻¹) ^ 2 * cross (q - p) (z - p) := by
    intro z
    rw [z8, z8, q6]
  constructor
  · rintro ⟨z10, ⟨z', ⟨z, z9, rfl⟩, z6⟩, z2⟩
    refine ⟨fun h => z10 (congrArg (q1 x₀ r) h), ⟨z, z9, ?_⟩, ?_⟩
    · rw [z0] at z6
      exact (mul_eq_zero.mp z6).resolve_left z3.ne'
    · rcases z2 with z5 | z4
      · left
        intro w z1
        have hw := z5 (q1 x₀ r w) ⟨w, z1, rfl⟩
        rw [z0] at hw
        exact nonneg_of_mul_nonneg_right hw z3
      · right
        intro w z1
        have hw := z4 (q1 x₀ r w) ⟨w, z1, rfl⟩
        rw [z0] at hw
        exact nonpos_of_mul_nonpos_right hw z3
  · rintro ⟨z11, ⟨z, z9, z6⟩, z2⟩
    refine ⟨fun h => z11 ((q3 x₀ hr).injective h),
      ⟨q1 x₀ r z, ⟨z, z9, rfl⟩, ?_⟩, ?_⟩
    · rw [z0, z6, mul_zero]
    · rcases z2 with z5 | z4
      · left
        rintro _ ⟨w, z1, rfl⟩
        rw [z0]
        exact mul_nonneg z3.le (z5 w z1)
      · right
        rintro _ ⟨w, z1, rfl⟩
        rw [z0]
        exact mul_nonpos_of_nonneg_of_nonpos z3.le (z4 w z1)

theorem OMA.solution : OMA.R_wp_birkhoff_R1.H1 := by
  intro h2 Ω γ z25 z41 ⟨x₀, z44⟩ z42 ⟨δ, z56, z22⟩
  rcases z42 with ⟨z12, z36, z35, z18, z5⟩
  have z33 : γ 0 ∈ frontier Ω := z5 ▸ ⟨0, rfl⟩
  have z34 : γ 0 ≠ x₀ := fun h => z33.2 (h ▸ z44)
  set r : ℝ := ‖γ 0 - x₀‖
  have z0 : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr z34)
  let hT := q3 x₀ z0
  let Ω' : Set (EuclideanSpace ℝ (Fin 2)) := hT '' Ω
  let γ' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => hT (γ t)
  have z17 : IsCompact Ω' := z25.image hT.continuous
  have z32 : StrictConvex ℝ Ω' := by
    have z31 : Ω' = r⁻¹ • ((-x₀) +ᵥ Ω) := by
      ext y
      simp only [Ω', Set.mem_image, Set.mem_smul_set, Set.mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨-x₀ + x, ⟨x, hx, rfl⟩, by
          show r⁻¹ • (-x₀ + x) = r⁻¹ • (x - x₀)
          rw [neg_add_eq_sub]⟩
      · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, by
          show r⁻¹ • (x - x₀) = r⁻¹ • (-x₀ + x)
          rw [neg_add_eq_sub]⟩
    rw [z31]
    exact (z41.vadd (-x₀)).smul r⁻¹
  have z26 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Ω' := by
    rw [← hT.image_interior Ω]
    refine ⟨x₀, z44, ?_⟩
    show r⁻¹ • (x₀ - x₀) = 0
    simp
  have z10 : ‖γ' 0‖ = 1 := by
    show ‖r⁻¹ • (γ 0 - x₀)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr z0), inv_mul_cancel₀ z0.ne']
  have z1 : ∀ t : ℝ, deriv γ' t = r⁻¹ • deriv γ t := by
    intro t
    change deriv (fun s => r⁻¹ • (γ s - x₀)) t = r⁻¹ • deriv γ t
    rw [deriv_fun_const_smul_field, deriv_sub_const]
  have z11 : SmoothBoundary γ' (frontier Ω') := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact ContDiff.const_smul r⁻¹ (z12.sub contDiff_const)
    · intro t
      show hT (γ (t + 1)) = hT (γ t)
      rw [z36 t]
    · intro s hs t ht z51
      exact z35 hs ht (hT.injective z51)
    · intro t
      rw [z1 t]
      exact smul_ne_zero (inv_ne_zero z0.ne') (z18 t)
    · have z50 : range γ' = hT '' range γ := Set.range_comp hT γ
      rw [z50, z5, hT.image_frontier Ω]
  have z13 : ∃ δ' > 0, ∀ x' ∈ interior Ω', infDist x' (frontier Ω') < δ' →
      ∃ D', IsCaustic Ω' γ' D' ∧ x' ∈ frontier D' := by
    refine ⟨r⁻¹ * δ, by positivity, fun x' z6 z16 => ?_⟩
    have z30 : hT.symm x' ∈ interior Ω := by
      rw [← hT.image_interior Ω] at z6
      obtain ⟨x, hx, rfl⟩ := z6
      rwa [hT.symm_apply_apply]
    set x : EuclideanSpace ℝ (Fin 2) := hT.symm x'
    have z9 : hT x = x' := hT.apply_symm_apply x'
    have z23 : (frontier Ω').Nonempty := ⟨γ' 0, z11.2.2.2.2 ▸ ⟨0, rfl⟩⟩
    obtain ⟨y', hy'_fr, hdist_xy'⟩ := (Metric.infDist_lt_iff z23).mp z16
    rw [← hT.image_frontier Ω] at hy'_fr
    obtain ⟨y, hy_fr, rfl⟩ := hy'_fr
    have z14 : dist x' (hT y) = r⁻¹ * dist x y := by
      rw [← z9, dist_eq_norm, dist_eq_norm]
      change ‖r⁻¹ • (x - x₀) - r⁻¹ • (y - x₀)‖ = r⁻¹ * ‖x - y‖
      rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr z0)]
    rw [z14] at hdist_xy'
    have z15 : dist x y < δ := lt_of_mul_lt_mul_left hdist_xy' (inv_pos.mpr z0).le
    have z24 : infDist x (frontier Ω) < δ :=
      lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hy_fr) z15
    obtain ⟨D, hD_caustic, hx_frD⟩ := z22 x z30 z24
    rcases hD_caustic with ⟨z19, z20, ⟨d₀, z48⟩, z27, z21⟩
    refine ⟨hT '' D, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact z19.image hT.continuous
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb z43
      refine ⟨a • u + b • v, z20 hu hv ha hb z43, ?_⟩
      change r⁻¹ • (a • u + b • v - x₀) = a • (r⁻¹ • (u - x₀)) + b • (r⁻¹ • (v - x₀))
      have z45 : a • u + b • v - x₀ = a • (u - x₀) + b • (v - x₀) := by
        calc a • u + b • v - x₀ = a • u + b • v - (a + b) • x₀ := by rw [z43, one_smul]
          _ = a • (u - x₀) + b • (v - x₀) := by rw [smul_sub, smul_sub, add_smul]; abel
      rw [z45, smul_add, smul_comm r⁻¹ a, smul_comm r⁻¹ b]
    · exact ⟨hT d₀, hT.image_interior D ▸ ⟨d₀, z48, rfl⟩⟩
    · rw [← hT.image_interior Ω]
      exact Set.image_mono z27
    · intro p' t q' z29 z8
      set p := hT.symm p'
      set q := hT.symm q'
      have z2 : q1 x₀ r p = p' := hT.apply_symm_apply p'
      have z3 : q1 x₀ r q = q' := hT.apply_symm_apply q'
      have z39 : BilliardStep γ p t q := by
        rcases z29 with ⟨⟨s₁, z52⟩, ⟨s₂, z53⟩, z37, z38, c, z28, z4⟩
        refine ⟨⟨s₁, hT.injective (z52.trans z2.symm)⟩,
          ⟨s₂, hT.injective (z53.trans z3.symm)⟩,
          fun h => z37 (by rw [← z2, h]; rfl),
          fun h => z38 (by rw [← z3, h]; rfl),
          c, z28, ?_⟩
        have h1 : q' - γ' t = r⁻¹ • (q - γ t) := by
          rw [← z3]
          change r⁻¹ • (q - x₀) - r⁻¹ • (γ t - x₀) = r⁻¹ • (q - γ t)
          rw [← smul_sub, sub_sub_sub_cancel_right]
        have z47 : γ' t - p' = r⁻¹ • (γ t - p) := by
          rw [← z2]
          change r⁻¹ • (γ t - x₀) - r⁻¹ • (p - x₀) = r⁻¹ • (γ t - p)
          rw [← smul_sub, sub_sub_sub_cancel_right]
        rw [h1, z47, z1 t, q7 (inv_ne_zero z0.ne'),
          smul_comm c r⁻¹] at z4
        have z46 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => r • v) z4
        rwa [smul_inv_smul₀ z0.ne', smul_inv_smul₀ z0.ne'] at z46
      have z40 : Supports D p (γ t) := by
        rw [← z2] at z8
        exact (q8 x₀ z0 D p (γ t)).mp z8
      have z7 : Supports D (γ t) q := z21 p t q z39 z40
      rw [← z3]
      exact (q8 x₀ z0 D (γ t) q).mpr z7
    · rw [← hT.image_frontier D, ← z9]
      exact ⟨x, hx_frD, rfl⟩
  obtain ⟨A', hA'⟩ := h2 Ω' γ' z17 z32 z26 z10 z11 z13
  refine ⟨A'.trans (q5 x₀ z0), ?_⟩
  ext x
  simp only [Set.mem_image, AffineEquiv.trans_apply]
  constructor
  · intro hx
    have z55 : hT x ∈ A' '' closedBall 0 1 := hA' ▸ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, hu_eq⟩ := z55
    refine ⟨u, hu, ?_⟩
    rw [hu_eq]
    exact hT.left_inv x
  · rintro ⟨u, hu, rfl⟩
    have z54 : A' u ∈ Ω' := hA'.symm ▸ ⟨u, hu, rfl⟩
    obtain ⟨y, hy, hy_eq⟩ := z54
    have z49 : q5 x₀ z0 (A' u) = y := by
      rw [← hy_eq]
      exact hT.left_inv y
    rwa [z49]
