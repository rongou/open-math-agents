import OMAStatements.S_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path

-- Reduction wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R2
-- Credit: @bigdegenenergy

/-!
# Non-Obtuse vs. Normalized Obtuse Reduction for Triangular Billiards

Splits the triangular billiards conjecture into two independent geometric regimes:
* `H1`: Every non-obtuse triangle (`∀ j, 0 ≤ inner ℝ (v (j + 1) - v j) (v (j + 2) - v j)`),
  encompassing all acute triangles (Fagnano's 1775 orthic 3-cycle) and all right triangles
  (perpendicular unfolded-rhombus 6-cycle), has a periodic billiard path.
* `H2`: Every obtuse triangle normalized by Euclidean similarity so that the obtuse vertex sits at
  the origin (`v 0 = 0`), the first adjacent side has unit length (`‖v 1‖ = 1`), and the angle at
  `v 0` is strictly obtuse (`inner ℝ (v 1) (v 2) < 0`), has a periodic billiard path.

To combine `H1` and `H2` into `main`, we establish that both `AffineIndependent ℝ` and
`HasPeriodicBilliardPath` are invariant under cyclic vertex permutations, translations, and
positive dilations.
-/

namespace OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2

open OMA.S_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path

def H1 : Prop :=
  ∀ v : Fin 3 → Plane, AffineIndependent ℝ v →
    (∀ j : Fin 3, 0 ≤ inner ℝ (v (j + 1) - v j) (v (j + 2) - v j)) →
    HasPeriodicBilliardPath v

def H2 : Prop :=
  ∀ v : Fin 3 → Plane, AffineIndependent ℝ v →
    v 0 = 0 → ‖v 1‖ = 1 → inner ℝ (v 1) (v 2) < 0 →
    HasPeriodicBilliardPath v

lemma affineIndependent_cycle {v : Fin 3 → Plane} (hv : AffineIndependent ℝ v) (c : Fin 3) :
    AffineIndependent ℝ (fun i => v (i + c)) :=
  (affineIndependent_equiv (Equiv.addRight c)).mpr hv

lemma sideEnds_cycle (v : Fin 3 → Plane) (c s : Fin 3) :
    sideEnds (fun i => v (i + c)) s = sideEnds v (s + c) := by
  simp only [sideEnds, add_right_comm _ _ c]

lemma hasPeriodicBilliardPath_cycle {v : Fin 3 → Plane} (c : Fin 3)
    (h : HasPeriodicBilliardPath (fun i => v (i + c))) :
    HasPeriodicBilliardPath v := by
  rcases h with ⟨k, q, s, hk, hper, hseg, hne, hrefl⟩
  refine ⟨k, q, fun i => s i + c, hk, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(hper i).1, congrArg (· + c) (hper i).2⟩
  · intro i
    simpa only [sideEnds_cycle] using hseg i
  · intro i heq
    exact hne i (add_right_cancel heq)
  · intro i
    simpa only [sideEnds_cycle] using hrefl i

lemma affineIndependent_sub_const {v : Fin 3 → Plane} (hv : AffineIndependent ℝ v) (p : Plane) :
    AffineIndependent ℝ (fun i => v i - p) := by
  have h : (fun i => v i - p) = AffineEquiv.constVAdd ℝ Plane (-p) ∘ v :=
    funext fun i => by simp [vadd_eq_add, sub_eq_add_neg, add_comm]
  rw [h]
  exact (AffineEquiv.constVAdd ℝ Plane (-p)).affineIndependent_iff.mpr hv

lemma mem_openSegment_of_sub {x a b p : Plane}
    (hx : x ∈ openSegment ℝ (a - p) (b - p)) :
    x + p ∈ openSegment ℝ a b := by
  rcases hx with ⟨α, β, hα, hβ, hαβ, hcomb⟩
  refine ⟨α, β, hα, hβ, hαβ, ?_⟩
  calc
    α • a + β • b = (α • (a - p) + β • (b - p)) + (α • p + β • p) := by
      simp only [smul_sub]
      abel
    _ = x + (α + β) • p := by rw [hcomb, add_smul]
    _ = x + p := by rw [hαβ, one_smul]

lemma hasPeriodicBilliardPath_of_sub_const {v : Fin 3 → Plane} (p : Plane)
    (h : HasPeriodicBilliardPath (fun i => v i - p)) :
    HasPeriodicBilliardPath v := by
  rcases h with ⟨k, q, s, hk, hper, hseg, hne, hrefl⟩
  refine ⟨k, fun i => q i + p, s, hk, ?_, ?_, hne, ?_⟩
  · intro i
    exact ⟨congrArg (· + p) (hper i).1, (hper i).2⟩
  · intro i
    exact mem_openSegment_of_sub (hseg i)
  · intro i
    rcases hrefl i with ⟨t, ht, hdir⟩
    refine ⟨t, ht, ?_⟩
    simpa only [sideEnds, add_sub_add_right_eq_sub, sub_sub_sub_cancel_right] using hdir

lemma affineIndependent_smul_of_ne_zero {v : Fin 3 → Plane} (hv : AffineIndependent ℝ v)
    {r : ℝ} (hr : r ≠ 0) :
    AffineIndependent ℝ (fun i => r • v i) :=
  ((LinearMap.lsmul ℝ Plane r).toAffineMap.affineIndependent_iff
    (smul_right_injective Plane hr)).mpr hv

lemma reflectDir_smul {r : ℝ} (hr : r ≠ 0) (u w : Plane) :
    reflectDir (r • u) (r • w) = r • reflectDir u w := by
  unfold reflectDir
  have hrr : r * r ≠ 0 := mul_ne_zero hr hr
  have hdiv : 2 * inner ℝ (r • w) (r • u) / inner ℝ (r • u) (r • u) =
      2 * inner ℝ w u / inner ℝ u u := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
    have h1 : 2 * (r * (r * inner ℝ w u)) = (r * r) * (2 * inner ℝ w u) := by ring
    have h2 : r * (r * inner ℝ u u) = (r * r) * inner ℝ u u := by ring
    rw [h1, h2]
    exact mul_div_mul_left _ _ hrr
  rw [hdiv, smul_sub, smul_comm]

lemma mem_openSegment_of_smul {x a b : Plane} {r : ℝ} (hr : r ≠ 0)
    (hx : x ∈ openSegment ℝ (r • a) (r • b)) :
    r⁻¹ • x ∈ openSegment ℝ a b := by
  rcases hx with ⟨α, β, hα, hβ, hαβ, hcomb⟩
  refine ⟨α, β, hα, hβ, hαβ, ?_⟩
  calc
    α • a + β • b = r⁻¹ • (α • (r • a) + β • (r • b)) := by
      rw [smul_add, smul_comm r⁻¹ α, smul_comm r⁻¹ β, inv_smul_smul₀ hr, inv_smul_smul₀ hr]
    _ = r⁻¹ • x := by rw [hcomb]

lemma hasPeriodicBilliardPath_of_smul {v : Fin 3 → Plane} {r : ℝ} (hr : 0 < r)
    (h : HasPeriodicBilliardPath (fun i => r • v i)) :
    HasPeriodicBilliardPath v := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  rcases h with ⟨k, q, s, hk, hper, hseg, hne, hrefl⟩
  refine ⟨k, fun i => r⁻¹ • q i, s, hk, ?_, ?_, hne, ?_⟩
  · intro i
    exact ⟨congrArg (r⁻¹ • ·) (hper i).1, (hper i).2⟩
  · intro i
    exact mem_openSegment_of_smul hr0 (hseg i)
  · intro i
    rcases hrefl i with ⟨t, ht, hdir⟩
    refine ⟨t, ht, ?_⟩
    have hw : q (i + 1) - q i = r • (r⁻¹ • q (i + 1) - r⁻¹ • q i) := by
      rw [← smul_sub, smul_inv_smul₀ hr0]
    have hu : (sideEnds (fun j => r • v j) (s (i + 1))).2 -
        (sideEnds (fun j => r • v j) (s (i + 1))).1 =
        r • ((sideEnds v (s (i + 1))).2 - (sideEnds v (s (i + 1))).1) := by
      simp only [sideEnds, smul_sub]
    rw [hw, hu, reflectDir_smul hr0] at hdir
    calc
      r⁻¹ • q (i + 2) - r⁻¹ • q (i + 1) = r⁻¹ • (q (i + 2) - q (i + 1)) := (smul_sub _ _ _).symm
      _ = r⁻¹ • (t • r • reflectDir ((sideEnds v (s (i + 1))).2 - (sideEnds v (s (i + 1))).1)
            (r⁻¹ • q (i + 1) - r⁻¹ • q i)) := by rw [hdir]
      _ = t • reflectDir ((sideEnds v (s (i + 1))).2 - (sideEnds v (s (i + 1))).1)
            (r⁻¹ • q (i + 1) - r⁻¹ • q i) := by
        rw [smul_comm r⁻¹ t, inv_smul_smul₀ hr0]

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path.main := by
  intro h1 h2 v hv
  by_cases hnonobt : ∀ j : Fin 3, 0 ≤ inner ℝ (v (j + 1) - v j) (v (j + 2) - v j)
  · exact h1 v hv hnonobt
  · obtain ⟨j, hj⟩ := not_forall.mp hnonobt
    replace hj : inner ℝ (v (j + 1) - v j) (v (j + 2) - v j) < 0 := lt_of_not_ge hj
    let v₁ : Fin 3 → Plane := fun i => v (i + j)
    have hv₁ : AffineIndependent ℝ v₁ := affineIndependent_cycle hv j
    have hj₁ : inner ℝ (v₁ 1 - v₁ 0) (v₁ 2 - v₁ 0) < 0 := by
      have h0 : (0 : Fin 3) + j = j := zero_add j
      have h1' : (1 : Fin 3) + j = j + 1 := add_comm 1 j
      have h2' : (2 : Fin 3) + j = j + 2 := add_comm 2 j
      simpa only [v₁, h0, h1', h2'] using hj
    let v₂ : Fin 3 → Plane := fun i => v₁ i - v₁ 0
    have hv₂ : AffineIndependent ℝ v₂ := affineIndependent_sub_const hv₁ (v₁ 0)
    have hj₂ : inner ℝ (v₂ 1) (v₂ 2) < 0 := hj₁
    have hne : v₂ 1 ≠ 0 := by
      intro hzero
      rw [hzero, inner_zero_left] at hj₂
      exact lt_irrefl 0 hj₂
    have hnorm_pos : 0 < ‖v₂ 1‖ := norm_pos_iff.mpr hne
    let r : ℝ := ‖v₂ 1‖⁻¹
    have hr_pos : 0 < r := inv_pos.mpr hnorm_pos
    let v₃ : Fin 3 → Plane := fun i => r • v₂ i
    have hv₃ : AffineIndependent ℝ v₃ :=
      affineIndependent_smul_of_ne_zero hv₂ (ne_of_gt hr_pos)
    have hv₃0 : v₃ 0 = 0 := by simp [v₃, v₂]
    have hv₃1 : ‖v₃ 1‖ = 1 := by
      simp only [v₃, r, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      exact inv_mul_cancel₀ (ne_of_gt hnorm_pos)
    have hj₃ : inner ℝ (v₃ 1) (v₃ 2) < 0 := by
      simp only [v₃, real_inner_smul_left, real_inner_smul_right]
      exact mul_neg_of_pos_of_neg hr_pos (mul_neg_of_pos_of_neg hr_pos hj₂)
    have hpath₃ : HasPeriodicBilliardPath v₃ := h2 v₃ hv₃ hv₃0 hv₃1 hj₃
    have hpath₂ : HasPeriodicBilliardPath v₂ := hasPeriodicBilliardPath_of_smul hr_pos hpath₃
    have hpath₁ : HasPeriodicBilliardPath v₁ := hasPeriodicBilliardPath_of_sub_const (v₁ 0) hpath₂
    exact hasPeriodicBilliardPath_cycle j hpath₁

end OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2
