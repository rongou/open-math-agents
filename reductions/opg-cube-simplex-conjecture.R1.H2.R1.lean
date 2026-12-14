import OMAReductions.R_opg_cube_simplex_conjecture_R1

/-!
# Full-Dimensional Reduction, Simplex / `(m + 2)`-Vertex Closure, and `k = 3` Split

Reduces `OMA.R_opg_cube_simplex_conjecture_R1.H2` (`k ≥ 3`) via three unconditional theorems:
1. **Full-dimensional isometric descent**: every `m`-dimensional polytope `convexHull ℝ S` in `ℝⁿ`
   descends along an isometric affine embedding `ι : ℝᵐ →ᵃ[ℝ] ℝⁿ` (with orthogonal projection
   retraction) to a full-dimensional `m`-polytope `convexHull ℝ S'` in `ℝᵐ` (`dim = m`), preserving
   vertex count, convex irreducibility, extreme points, exposed faces, face dimensions, and face
   poset order-isomorphism types.
2. **All `m`-simplices (`|S| = m + 1`)**: every `(k + 1)`-subset of vertices of a full-dimensional
   `m`-simplex spans an exposed `k`-simplex face.
3. **All `(m + 2)`-vertex `m`-polytopes (`|S| = m + 2`, `m ≥ k + 1`)**: using the unique (up to
   scale) affine dependence `α` on `S`, convex irreducibility forces at least two positive and two
   negative coefficients; omitting one vertex of each sign leaves `m ≥ k + 1` vertices, any
   `(k + 1)`-subset of which is affinely independent and exposed by a functional in `α⊥`.

Splits the remaining full-dimensional `|S| ≥ m + 3` regime into `H1` (`k = 3`) and `H2` (`k ≥ 4`).
-/

namespace OMA.R_opg_cube_simplex_conjecture_R1_H2_R1

open OMA.S_opg_cube_simplex_conjecture

/-! ### Section 1: Basic Convexity, Affine Span, and Dimension Helpers -/

private lemma vectorSpan_convexHull_eq {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    vectorSpan ℝ (convexHull ℝ A) = vectorSpan ℝ A := by
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]

private lemma dim_convexHull_eq {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    dim (convexHull ℝ A) = dim A := by
  unfold dim
  rw [vectorSpan_convexHull_eq]

private lemma card_ge_dim_add_one {n : ℕ} {S : Finset (EuclideanSpace ℝ (Fin n))}
    (hpos : 1 ≤ dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))) :
    dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) + 1 ≤ S.card := by
  classical
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.coe_empty, convexHull_empty,
      dim, vectorSpan_empty, finrank_bot] at hpos
    omega
  obtain ⟨x₀, hx₀⟩ := hSne
  let D : Finset (EuclideanSpace ℝ (Fin n)) := (S.erase x₀).image (· -ᵥ x₀)
  have hdim_eq :
      dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) =
        Module.finrank ℝ (Submodule.span ℝ (D : Set (EuclideanSpace ℝ (Fin n)))) := by
    unfold dim
    rw [vectorSpan_convexHull_eq, vectorSpan_eq_span_vsub_finset_right_ne ℝ hx₀]
  have hle1 : Module.finrank ℝ (Submodule.span ℝ (D : Set (EuclideanSpace ℝ (Fin n)))) ≤ D.card :=
    finrank_span_finset_le_card (R := ℝ) D
  have hle2 : D.card ≤ (S.erase x₀).card := Finset.card_image_le
  have hcard_ins : (insert x₀ (S.erase x₀)).card = S.card :=
    congrArg Finset.card (Finset.insert_erase hx₀)
  rw [Finset.card_insert_of_notMem (Finset.notMem_erase x₀ S)] at hcard_ins
  omega

private lemma extremePoints_convexHull_eq_of_irr {n : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin n))}
    (hirr : ∀ x ∈ S, x ∉ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin n))) \ {x})) :
    Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) =
      (S : Set (EuclideanSpace ℝ (Fin n))) := by
  refine Set.Subset.antisymm (extremePoints_convexHull_subset) ?_
  intro x hxS
  have hxP : x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))) :=
    subset_convexHull ℝ _ hxS
  refine ⟨hxP, fun y hy z hz hopen => ?_⟩
  by_contra hxy_ne
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hopen
  have hmem_sdiff : ∀ u ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))),
      u ≠ x → ∃ (t : ℝ) (w : EuclideanSpace ℝ (Fin n)),
        0 ≤ t ∧ t < 1 ∧ w ∈ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin n))) \ {x}) ∧
        u = t • x + (1 - t) • w := by
    intro u hu hux
    rw [Finset.convexHull_eq] at hu
    obtain ⟨f, hf_nonneg, hf_sum, rfl⟩ := hu
    have hfx_lt : f x < 1 := by
      by_contra hge
      push Not at hge
      have hfx_le : f x ≤ 1 := by
        rw [← hf_sum]
        exact Finset.single_le_sum (fun v hv => hf_nonneg v hv) (Finset.mem_coe.mp hxS)
      have hfx_eq : f x = 1 := le_antisymm hfx_le hge
      have hrest_zero : ∀ v ∈ S.erase x, f v = 0 := by
        have hsum_erase : ∑ v ∈ S.erase x, f v = 0 := by
          have hsplit := Finset.add_sum_erase S f (Finset.mem_coe.mp hxS)
          linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun v hv =>
          hf_nonneg v (Finset.mem_of_mem_erase hv))).mp hsum_erase
      have hval : S.centerMass f id = x := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hf_sum]
        simp only [id_eq]
        rw [← Finset.add_sum_erase S (fun v => f v • v) (Finset.mem_coe.mp hxS)]
        have hz_sum : ∑ v ∈ S.erase x, f v • v = 0 :=
          Finset.sum_eq_zero fun v hv => by rw [hrest_zero v hv, zero_smul]
        rw [hz_sum, add_zero, hfx_eq, one_smul]
      exact hux hval
    have h1m_pos : 0 < 1 - f x := sub_pos.mpr hfx_lt
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun v => f v / (1 - f x)
    have hg_nonneg : ∀ v ∈ S.erase x, 0 ≤ g v := fun v hv =>
      div_nonneg (hf_nonneg v (Finset.mem_of_mem_erase hv)) (le_of_lt h1m_pos)
    have hg_sum : ∑ v ∈ S.erase x, g v = 1 := by
      have hsplit := Finset.add_sum_erase S f (Finset.mem_coe.mp hxS)
      have hnum : ∑ v ∈ S.erase x, f v = 1 - f x := by linarith
      rw [← Finset.sum_div, hnum, div_self (ne_of_gt h1m_pos)]
    let w : EuclideanSpace ℝ (Fin n) := (S.erase x).centerMass g id
    have hw_mem : w ∈ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin n))) \ {x}) := by
      rw [← Finset.coe_erase, Finset.convexHull_eq]
      exact ⟨g, hg_nonneg, hg_sum, rfl⟩
    refine ⟨f x, w, hf_nonneg x (Finset.mem_coe.mp hxS), hfx_lt, hw_mem, ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hf_sum]
    change ∑ v ∈ S, f v • v = f x • x + (1 - f x) • (S.erase x).centerMass g id
    rw [Finset.centerMass_eq_of_sum_1 _ _ hg_sum]
    simp only [id_eq]
    rw [← Finset.add_sum_erase S (fun v => f v • v) (Finset.mem_coe.mp hxS)]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [g, smul_smul]
    congr 1
    field_simp [ne_of_gt h1m_pos]
  have hyx : y ≠ x := hxy_ne
  have hzx : z ≠ x := by
    intro hzx
    rw [hzx] at hcomb
    have h1 : a • y = a • x := by
      have hsub : x = (a + b) • x := by rw [hab, one_smul]
      rw [add_smul] at hsub
      exact add_right_cancel (hcomb.trans hsub)
    exact hyx (smul_right_injective _ (ne_of_gt ha) h1)
  obtain ⟨ty, wy, hty0, hty1, hwy, rfl⟩ := hmem_sdiff y hy hyx
  obtain ⟨tz, wz, htz0, htz1, hwz, rfl⟩ := hmem_sdiff z hz hzx
  have h1m_pos : 0 < a * (1 - ty) + b * (1 - tz) := by nlinarith
  have hsum_coeff : a * ty + b * tz + (a * (1 - ty) + b * (1 - tz)) = 1 := by linarith
  have hcomb2 : (a * (1 - ty) + b * (1 - tz)) • x =
      (a * (1 - ty)) • wy + (b * (1 - tz)) • wz := by
    have h1 : (a * ty + b * tz) • x + ((a * (1 - ty)) • wy + (b * (1 - tz)) • wz) = x := by
      calc (a * ty + b * tz) • x + ((a * (1 - ty)) • wy + (b * (1 - tz)) • wz)
          = a • (ty • x + (1 - ty) • wy) + b • (tz • x + (1 - tz) • wz) := by
            simp only [smul_add, smul_smul, add_smul]
            abel
        _ = x := hcomb
    have h2 : (a * ty + b * tz) • x + (a * (1 - ty) + b * (1 - tz)) • x = x := by
      rw [← add_smul, hsum_coeff, one_smul]
    exact add_left_cancel (h2.trans h1.symm)
  have hx_in : x ∈ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin n))) \ {x}) := by
    let D := a * (1 - ty) + b * (1 - tz)
    have hD : 0 < D := h1m_pos
    have hconv := convex_convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin n))) \ {x})
    have hcy : 0 ≤ a * (1 - ty) / D := div_nonneg (by nlinarith) (le_of_lt hD)
    have hcz : 0 ≤ b * (1 - tz) / D := div_nonneg (by nlinarith) (le_of_lt hD)
    have hcsum : a * (1 - ty) / D + b * (1 - tz) / D = 1 := by
      rw [← add_div]
      exact div_self (ne_of_gt hD)
    have hmem := hconv hwy hwz hcy hcz hcsum
    have hxeq : (a * (1 - ty) / D) • wy + (b * (1 - tz) / D) • wz = x := by
      apply smul_right_injective (EuclideanSpace ℝ (Fin n)) (ne_of_gt hD)
      dsimp only
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt hD),
        mul_div_cancel₀ _ (ne_of_gt hD)]
      exact hcomb2.symm
    rwa [hxeq] at hmem
  exact hirr x (Finset.mem_coe.mp hxS) hx_in

/-! ### Section 2: Full-Dimensional Isometric Affine Descent -/

private lemma image_exposed_iff {m n : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (e : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (ι : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (hι : ∀ y, ι y = (e.symm y : EuclideanSpace ℝ (Fin n)) + x₀)
    {A B : Set (EuclideanSpace ℝ (Fin m))} :
    IsExposed ℝ (ι '' A) (ι '' B) ↔ IsExposed ℝ A B := by
  have hι_inj : Function.Injective ι := by
    intro y₁ y₂ h
    rw [hι, hι] at h
    have h1 := add_right_cancel h
    exact e.symm.injective (Subtype.ext h1)
  constructor
  · intro hexp hBne
    obtain ⟨y₀, hy₀⟩ := hBne
    obtain ⟨l, hl⟩ := hexp ⟨ι y₀, Set.mem_image_of_mem ι hy₀⟩
    let l' : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
      l.comp (W.subtypeL.comp e.symm.toContinuousLinearMap)
    refine ⟨l', ?_⟩
    ext y
    simp only [Set.mem_ofPred_eq]
    have hiff : ι y ∈ ι '' B ↔ y ∈ B := hι_inj.mem_set_image
    rw [← hiff, hl]
    simp only [Set.mem_ofPred_eq, hι_inj.mem_set_image]
    constructor
    · rintro ⟨hyA, hmax⟩
      refine ⟨hyA, fun z hzA => ?_⟩
      have hle := hmax (ι z) (Set.mem_image_of_mem ι hzA)
      simp only [hι, map_add] at hle
      change l (e.symm z : EuclideanSpace ℝ (Fin n)) ≤
        l (e.symm y : EuclideanSpace ℝ (Fin n))
      linarith
    · rintro ⟨hyA, hmax⟩
      refine ⟨hyA, fun w hw => ?_⟩
      obtain ⟨z, hzA, rfl⟩ := hw
      have hle : l (e.symm z : EuclideanSpace ℝ (Fin n)) ≤
          l (e.symm y : EuclideanSpace ℝ (Fin n)) := hmax z hzA
      simp only [hι, map_add]
      linarith
  · intro hexp hne
    obtain ⟨w₀, y₀, hy₀, rfl⟩ := hne
    obtain ⟨l', hl'⟩ := hexp ⟨y₀, hy₀⟩
    let l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      l'.comp (e.toContinuousLinearMap.comp W.orthogonalProjectionOnto)
    have hl_eval : ∀ y : EuclideanSpace ℝ (Fin m),
        l (ι y) = l' y + l' (e (W.orthogonalProjectionOnto x₀)) := by
      intro y
      change l' (e (W.orthogonalProjectionOnto (ι y))) =
        l' y + l' (e (W.orthogonalProjectionOnto x₀))
      rw [hι, map_add, map_add, map_add]
      have hproj : W.orthogonalProjectionOnto (e.symm y : EuclideanSpace ℝ (Fin n)) = e.symm y :=
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (e.symm y)
      rw [hproj, e.apply_symm_apply]
    refine ⟨l, ?_⟩
    ext w
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hyB, rfl⟩
      have hy_spec : y ∈ A ∧ ∀ z ∈ A, l' z ≤ l' y := by
        rw [hl'] at hyB
        exact hyB
      refine ⟨Set.mem_image_of_mem ι hy_spec.1, fun u hu => ?_⟩
      obtain ⟨z, hzA, rfl⟩ := hu
      rw [hl_eval z, hl_eval y]
      linarith [hy_spec.2 z hzA]
    · rintro ⟨⟨y, hyA, rfl⟩, hmax⟩
      refine Set.mem_image_of_mem ι ?_
      rw [hl']
      refine ⟨hyA, fun z hzA => ?_⟩
      have hle := hmax (ι z) (Set.mem_image_of_mem ι hzA)
      rw [hl_eval z, hl_eval y] at hle
      linarith

private lemma faces_orderIso_image {m n : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (e : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (ι : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (hι : ∀ y, ι y = (e.symm y : EuclideanSpace ℝ (Fin n)) + x₀)
    (A : Set (EuclideanSpace ℝ (Fin m))) :
    Nonempty (Faces (ι '' A) ≃o Faces A) := by
  have hι_inj : Function.Injective ι := by
    intro y₁ y₂ h
    rw [hι, hι] at h
    exact e.symm.injective (Subtype.ext (add_right_cancel h))
  have hsub_of_exp : ∀ {F : Set (EuclideanSpace ℝ (Fin n))},
      IsExposed ℝ (ι '' A) F → F ⊆ ι '' A := fun h => h.subset
  refine ⟨{
    toFun := fun F =>
      ⟨ι ⁻¹' F.1,
        by
          obtain ⟨w, hw⟩ := F.2.1
          obtain ⟨y, _, rfl⟩ := hsub_of_exp F.2.2 hw
          exact ⟨y, hw⟩,
        by
          have heq : ι '' (ι ⁻¹' F.1) = F.1 := by
            ext w
            constructor
            · rintro ⟨y, hy, rfl⟩; exact hy
            · intro hw
              obtain ⟨y, _, rfl⟩ := hsub_of_exp F.2.2 hw
              exact ⟨y, hw, rfl⟩
          exact (image_exposed_iff e x₀ ι hι).mp (heq.symm ▸ F.2.2)⟩
    invFun := fun G =>
      ⟨ι '' G.1, G.2.1.image ι, (image_exposed_iff e x₀ ι hι).mpr G.2.2⟩
    left_inv := fun F => by
      apply Subtype.ext
      ext w
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hw
        obtain ⟨y, _, rfl⟩ := hsub_of_exp F.2.2 hw
        exact ⟨y, hw, rfl⟩
    right_inv := fun G => by
      apply Subtype.ext
      exact Set.preimage_image_eq G.1 hι_inj
    map_rel_iff' := fun {F₁ F₂} => by
      change (ι ⁻¹' F₁.1) ⊆ (ι ⁻¹' F₂.1) ↔ F₁.1 ⊆ F₂.1
      constructor
      · intro h w hw
        obtain ⟨y, _, rfl⟩ := hsub_of_exp F₁.2.2 hw
        exact h hw
      · intro h y hy
        exact h hy
  }⟩

private lemma dim_image_affine_isometry {m n : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (e : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (ι : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (hι : ∀ y, ι y = (e.symm y : EuclideanSpace ℝ (Fin n)) + x₀)
    (A : Set (EuclideanSpace ℝ (Fin m))) :
    dim (ι '' A) = dim A := by
  have hlin : ι.linear = W.subtype.comp e.symm.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro y
    have h0 : ι 0 = x₀ := by simp [hι]
    have h1 := ι.map_vadd 0 y
    simp only [vadd_eq_add, add_zero, h0, hι] at h1
    exact add_right_cancel h1.symm
  have hlin_inj : Function.Injective ι.linear := by
    rw [hlin]
    exact Subtype.val_injective.comp e.symm.injective
  unfold dim
  rw [← AffineMap.map_vectorSpan]
  exact (Submodule.equivMapOfInjective ι.linear hlin_inj (vectorSpan ℝ A)).finrank_eq.symm

private lemma extremePoints_image_affine_inj {m n : ℕ}
    (ι : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (hι_inj : Function.Injective ι)
    (A : Set (EuclideanSpace ℝ (Fin m))) :
    Set.extremePoints ℝ (ι '' A) = ι '' Set.extremePoints ℝ A := by
  ext w
  constructor
  · rintro ⟨⟨y, hyA, rfl⟩, hmem⟩
    refine ⟨y, ⟨hyA, fun u hu v hv hopen => ?_⟩, rfl⟩
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hopen
    have hopen' : ι y ∈ openSegment ℝ (ι u) (ι v) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      have haff := ι.apply_lineMap u v b
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at haff
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq] at hcomb ⊢
      rw [← hcomb]
      exact haff.symm
    exact hι_inj (hmem (Set.mem_image_of_mem ι hu) (Set.mem_image_of_mem ι hv) hopen')
  · rintro ⟨y, ⟨hyA, hmem⟩, rfl⟩
    refine ⟨Set.mem_image_of_mem ι hyA, fun w₁ hw₁ w₂ hw₂ hopen => ?_⟩
    obtain ⟨u, huA, rfl⟩ := hw₁
    obtain ⟨v, hvA, rfl⟩ := hw₂
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hopen
    have hopen' : y ∈ openSegment ℝ u v := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      have haff := ι.apply_lineMap u v b
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at haff
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq] at hcomb ⊢
      exact hι_inj (haff.trans hcomb)
    exact congrArg ι (hmem huA hvA hopen')

private lemma reduce_to_full_dim {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n)))
    (hpos : 1 ≤ dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))))
    (hirr : ∀ x ∈ S, x ∉ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin n))) \ {x})) :
    ∃ (m : ℕ) (S' : Finset (EuclideanSpace ℝ (Fin m))),
      m = dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) ∧
      S'.card = S.card ∧
      dim (convexHull ℝ (S' : Set (EuclideanSpace ℝ (Fin m)))) = m ∧
      (∀ y ∈ S', y ∉ convexHull ℝ ((S' : Set (EuclideanSpace ℝ (Fin m))) \ {y})) ∧
      Set.extremePoints ℝ (convexHull ℝ (S' : Set (EuclideanSpace ℝ (Fin m)))) =
        (S' : Set (EuclideanSpace ℝ (Fin m))) ∧
      ∀ (k : ℕ),
        (∃ F' : Set (EuclideanSpace ℝ (Fin m)),
          F'.Nonempty ∧ IsExposed ℝ (convexHull ℝ (S' : Set (EuclideanSpace ℝ (Fin m)))) F' ∧
          dim F' = k ∧
          ((Set.extremePoints ℝ F').ncard = k + 1 ∨ Nonempty (Faces F' ≃o Faces (cube k)))) →
        (∃ F : Set (EuclideanSpace ℝ (Fin n)),
          F.Nonempty ∧ IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) F ∧
          dim F = k ∧
          ((Set.extremePoints ℝ F).ncard = k + 1 ∨ Nonempty (Faces F ≃o Faces (cube k)))) := by
  classical
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.coe_empty, convexHull_empty,
      dim, vectorSpan_empty, finrank_bot] at hpos
    omega
  obtain ⟨x₀, hx₀⟩ := hSne
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
  let m : ℕ := Module.finrank ℝ W
  have hm_eq : m = dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) := by
    unfold dim
    rw [vectorSpan_convexHull_eq]
  let e : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) := (stdOrthonormalBasis ℝ W).repr
  let ι : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun y => (e.symm y : EuclideanSpace ℝ (Fin n)) + x₀
      linear := W.subtype.comp e.symm.toLinearEquiv.toLinearMap
      map_vadd' := fun p v => by
        simp only [vadd_eq_add, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toLinearEquiv, Submodule.coe_subtype, map_add,
          Submodule.coe_add]
        abel }
  have hι_def : ∀ y, ι y = (e.symm y : EuclideanSpace ℝ (Fin n)) + x₀ := fun _ => rfl
  have hι_inj : Function.Injective ι := by
    intro y₁ y₂ h
    rw [hι_def, hι_def] at h
    exact e.symm.injective (Subtype.ext (add_right_cancel h))
  let toW : ∀ x : S, W := fun x =>
    ⟨x.1 - x₀, vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr x.2) (Finset.mem_coe.mpr hx₀)⟩
  let S' : Finset (EuclideanSpace ℝ (Fin m)) := S.attach.image (fun x => e (toW x))
  have hι_S' : ι '' (S' : Set (EuclideanSpace ℝ (Fin m))) =
      (S : Set (EuclideanSpace ℝ (Fin n))) := by
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [Finset.mem_coe, Finset.mem_image] at hy
      obtain ⟨⟨x, hxS⟩, _, rfl⟩ := hy
      simp only [hι_def, e.symm_apply_apply, toW, sub_add_cancel]
      exact hxS
    · intro hw
      refine ⟨e (toW ⟨w, Finset.mem_coe.mp hw⟩), ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨⟨w, Finset.mem_coe.mp hw⟩, Finset.mem_attach _ _, rfl⟩
      · simp only [hι_def, e.symm_apply_apply, toW, sub_add_cancel]
  have hι_hull : ι '' convexHull ℝ (S' : Set (EuclideanSpace ℝ (Fin m))) =
      convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [AffineMap.image_convexHull, hι_S']
  have hcard : S'.card = S.card := by
    have h1 : (ι '' (S' : Set (EuclideanSpace ℝ (Fin m)))).ncard = S'.card := by
      rw [Set.ncard_image_of_injective _ hι_inj, Set.ncard_coe_finset]
    rw [hι_S', Set.ncard_coe_finset] at h1
    exact h1.symm
  have hdim_S' : dim (convexHull ℝ (S' : Set (EuclideanSpace ℝ (Fin m)))) = m := by
    have h := dim_image_affine_isometry e x₀ ι hι_def
      (convexHull ℝ (S' : Set (EuclideanSpace ℝ (Fin m))))
    rw [hι_hull, ← hm_eq] at h
    exact h.symm
  have hirr' : ∀ y ∈ S', y ∉ convexHull ℝ ((S' : Set (EuclideanSpace ℝ (Fin m))) \ {y}) := by
    intro y hyS' hy_conv
    have hιy_mem : ι y ∈ S := by
      have : ι y ∈ ι '' (S' : Set (EuclideanSpace ℝ (Fin m))) :=
        Set.mem_image_of_mem ι (Finset.mem_coe.mpr hyS')
      rwa [hι_S'] at this
    have hdiff_eq : ι '' ((S' : Set (EuclideanSpace ℝ (Fin m))) \ {y}) =
        (S : Set (EuclideanSpace ℝ (Fin n))) \ {ι y} := by
      rw [Set.image_sdiff hι_inj, hι_S', Set.image_singleton]
    have hmem : ι y ∈ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin n))) \ {ι y}) := by
      rw [← hdiff_eq, ← AffineMap.image_convexHull]
      exact Set.mem_image_of_mem ι hy_conv
    exact hirr (ι y) hιy_mem hmem
  refine ⟨m, S', hm_eq, hcard, hdim_S', hirr',
    extremePoints_convexHull_eq_of_irr hirr', ?_⟩
  intro k ⟨F', hF'ne, hF'exp, hF'dim, hF'type⟩
  refine ⟨ι '' F', hF'ne.image ι, ?_, ?_, ?_⟩
  · rw [← hι_hull]
    exact (image_exposed_iff e x₀ ι hι_def).mpr hF'exp
  · rw [dim_image_affine_isometry e x₀ ι hι_def F', hF'dim]
  · rcases hF'type with hsimp | hcube
    · left
      rw [extremePoints_image_affine_inj ι hι_inj F', Set.ncard_image_of_injective _ hι_inj, hsimp]
    · right
      obtain ⟨hcube'⟩ := hcube
      obtain ⟨hiso⟩ := faces_orderIso_image e x₀ ι hι_def F'
      exact ⟨OrderIso.trans hiso hcube'⟩

/-! ### Section 3: Unified Exposed `k`-Simplex Face Criterion -/

private lemma exposed_simplex_face_of_affInd_and_sep {m k : ℕ}
    (S A : Finset (EuclideanSpace ℝ (Fin m)))
    (hAS : A ⊆ S) (hAcard : A.card = k + 1)
    (hAffInd : AffineIndependent ℝ (fun v : A => (v : EuclideanSpace ℝ (Fin m))))
    (l : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (c : ℝ)
    (hA_eq : ∀ v ∈ A, l v = c)
    (hS_lt : ∀ v ∈ S \ A, l v < c) :
    ∃ F : Set (EuclideanSpace ℝ (Fin m)),
      F.Nonempty ∧ IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) F ∧
      dim F = k ∧ (Set.extremePoints ℝ F).ncard = k + 1 := by
  classical
  let F : Set (EuclideanSpace ℝ (Fin m)) := convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin m)))
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₀, ha₀⟩ := hAne
  have hFne : F.Nonempty := ⟨a₀, subset_convexHull ℝ _ (Finset.mem_coe.mpr ha₀)⟩
  have hl_le : ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m))), l x ≤ c := by
    intro x hx
    rw [Finset.convexHull_eq] at hx
    obtain ⟨w, hw0, hw1, rfl⟩ := hx
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, map_sum]
    calc ∑ v ∈ S, l (w v • v)
        = ∑ v ∈ S, w v * l v := Finset.sum_congr rfl fun v _ => by simp
      _ ≤ ∑ v ∈ S, w v * c := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hlv : l v ≤ c := by
            by_cases hvA : v ∈ A
            · exact le_of_eq (hA_eq v hvA)
            · exact le_of_lt (hS_lt v (Finset.mem_sdiff.mpr ⟨hv, hvA⟩))
          exact mul_le_mul_of_nonneg_left hlv (hw0 v hv)
      _ = c := by rw [← Finset.sum_mul, hw1, one_mul]
  have hl_on_F : ∀ x ∈ F, l x = c := by
    intro x hx
    change x ∈ convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin m))) at hx
    rw [Finset.convexHull_eq] at hx
    obtain ⟨w, _, hw1, rfl⟩ := hx
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, map_sum]
    calc ∑ v ∈ A, l (w v • v)
        = ∑ v ∈ A, w v * c := Finset.sum_congr rfl fun v hv => by simp [hA_eq v hv]
      _ = c := by rw [← Finset.sum_mul, hw1, one_mul]
  have hF_exp : IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) F := by
    intro _
    refine ⟨l, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hxF
      refine ⟨convexHull_mono (Finset.coe_subset.mpr hAS) hxF, fun y hy => ?_⟩
      rw [hl_on_F x hxF]
      exact hl_le y hy
    · rintro ⟨hxP, hmax⟩
      have hlx_eq : l x = c := by
        have hge := hmax a₀ (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hAS ha₀)))
        rw [hA_eq a₀ ha₀] at hge
        exact le_antisymm (hl_le x hxP) hge
      rw [Finset.convexHull_eq] at hxP
      obtain ⟨w, hw0, hw1, rfl⟩ := hxP
      have hzero_sdiff : ∀ v ∈ S \ A, w v = 0 := by
        intro v hv
        by_contra hne
        have hwv_pos : 0 < w v := lt_of_le_of_ne (hw0 v (Finset.mem_sdiff.mp hv).1) (Ne.symm hne)
        have hlt : ∑ u ∈ S, w u * l u < ∑ u ∈ S, w u * c := by
          refine Finset.sum_lt_sum ?_ ⟨v, (Finset.mem_sdiff.mp hv).1, ?_⟩
          · intro u hu
            have hlu : l u ≤ c := by
              by_cases huA : u ∈ A
              · exact le_of_eq (hA_eq u huA)
              · exact le_of_lt (hS_lt u (Finset.mem_sdiff.mpr ⟨hu, huA⟩))
            exact mul_le_mul_of_nonneg_left hlu (hw0 u hu)
          · exact mul_lt_mul_of_pos_left (hS_lt v hv) hwv_pos
        have hsum_eq : ∑ u ∈ S, w u * l u = c := by
          rw [← hlx_eq, Finset.centerMass_eq_of_sum_1 _ _ hw1, map_sum]
          exact Finset.sum_congr rfl fun u _ => by simp
        have hsum_c : ∑ u ∈ S, w u * c = c := by rw [← Finset.sum_mul, hw1, one_mul]
        linarith
      have hsumA : ∑ v ∈ A, w v = 1 := by
        rw [← hw1, ← Finset.sum_sdiff hAS]
        have h0 : ∑ v ∈ S \ A, w v = 0 := Finset.sum_eq_zero hzero_sdiff
        linarith
      change S.centerMass w id ∈ convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin m)))
      rw [Finset.convexHull_eq]
      refine ⟨w, fun v hv => hw0 v (hAS hv), hsumA, ?_⟩
      rw [Finset.centerMass_eq_of_sum_1 _ _ hsumA, Finset.centerMass_eq_of_sum_1 _ _ hw1]
      simp only [id_eq]
      rw [← Finset.sum_sdiff hAS]
      have h0 : ∑ v ∈ S \ A, w v • v = 0 :=
        Finset.sum_eq_zero fun v hv => by rw [hzero_sdiff v hv, zero_smul]
      simp [h0]
  have hF_dim : dim F = k := by
    rw [dim_convexHull_eq]
    unfold dim
    have hrange : Set.range (fun v : A => (v : EuclideanSpace ℝ (Fin m))) =
        (A : Set (EuclideanSpace ℝ (Fin m))) := Subtype.range_coe
    rw [← hrange]
    exact AffineIndependent.finrank_vectorSpan hAffInd (by rw [Fintype.card_coe, hAcard])
  have hAirr : ∀ v ∈ A, v ∉ convexHull ℝ ((A : Set (EuclideanSpace ℝ (Fin m))) \ {v}) := by
    intro v hvA hv_conv
    rw [← Finset.coe_erase, Finset.convexHull_eq] at hv_conv
    obtain ⟨w, _, hw1, hcm⟩ := hv_conv
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
    simp only [id_eq] at hcm
    let g : A → ℝ := fun u => if u.1 = v then -1 else w u.1
    have hg_sum : ∑ u : A, g u = 0 := by
      have h1 : ∑ u : A, g u = ∑ u ∈ A, (if u = v then (-1 : ℝ) else w u) :=
        Finset.sum_coe_sort A (fun u => if u = v then (-1 : ℝ) else w u)
      rw [h1, ← Finset.add_sum_erase A _ hvA]
      simp only [ite_true]
      have h2 : ∑ u ∈ A.erase v, (if u = v then (-1 : ℝ) else w u) = ∑ u ∈ A.erase v, w u :=
        Finset.sum_congr rfl fun u hu => by simp [(Finset.mem_erase.mp hu).1]
      rw [h2, hw1]
      ring
    have hg_wsum : Finset.univ.weightedVSub (fun u : A => (u : EuclideanSpace ℝ (Fin m))) g = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination (s := Finset.univ) (w := g)
        (p := fun u : A => (u : EuclideanSpace ℝ (Fin m))) hg_sum]
      have h1 : ∑ u : A, g u • (u : EuclideanSpace ℝ (Fin m)) =
          ∑ u ∈ A, (if u = v then (-1 : ℝ) else w u) • u :=
        Finset.sum_coe_sort A (fun u => (if u = v then (-1 : ℝ) else w u) • u)
      rw [h1, ← Finset.add_sum_erase A _ hvA]
      simp only [ite_true, neg_smul, one_smul]
      have h2 : ∑ u ∈ A.erase v, (if u = v then (-1 : ℝ) else w u) • u =
          ∑ u ∈ A.erase v, w u • u :=
        Finset.sum_congr rfl fun u hu => by simp [(Finset.mem_erase.mp hu).1]
      rw [h2, hcm, neg_add_cancel]
    have hzero := hAffInd Finset.univ g hg_sum hg_wsum ⟨v, hvA⟩ (Finset.mem_univ _)
    simp [g] at hzero
  have hF_ext : (Set.extremePoints ℝ F).ncard = k + 1 := by
    rw [extremePoints_convexHull_eq_of_irr hAirr, Set.ncard_coe_finset, hAcard]
  exact ⟨F, hFne, hF_exp, hF_dim, hF_ext⟩

/-! ### Section 4: Evaluation Map Surjectivity / Codimension-1 Orthogonality -/

private noncomputable def evalAff {m : ℕ} (S : Finset (EuclideanSpace ℝ (Fin m))) :
    ((EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) × ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun := fun p v => p.1 v.1 + p.2
  map_add' := fun p q => by ext v; simp; ring
  map_smul' := fun r p => by ext v; simp; ring

private lemma evalAff_injective {m : ℕ} {S : Finset (EuclideanSpace ℝ (Fin m))}
    (hSne : S.Nonempty)
    (hdim : dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) = m) :
    Function.Injective (evalAff S) := by
  classical
  have hVS : vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin m))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 : Module.finrank ℝ (vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) = m := by
      rw [← vectorSpan_convexHull_eq]; exact hdim
    rw [h1, finrank_euclideanSpace_fin]
  obtain ⟨x₀, hx₀⟩ := hSne
  rw [injective_iff_map_eq_zero]
  rintro ⟨l, b⟩ hzero
  have hval : ∀ v ∈ S, l v + b = 0 := fun v hv => congrFun hzero ⟨v, hv⟩
  have hl_vsub : ∀ v ∈ S, l (v - x₀) = 0 := by
    intro v hv
    rw [map_sub]
    have h1 := hval v hv
    have h0 := hval x₀ hx₀
    linarith
  have hl_zero_on_span : ∀ w ∈ vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin m))), l w = 0 := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (Finset.mem_coe.mpr hx₀)]
    intro w hw
    refine Submodule.span_induction ?_ (map_zero l)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun a x _ hx => by rw [map_smul, hx, smul_zero]) hw
    rintro _ ⟨v, hv, rfl⟩
    exact hl_vsub v (Finset.mem_coe.mp hv)
  have hl_zero : l = 0 := by
    ext x
    have hx : x ∈ vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin m))) := by
      rw [hVS]; trivial
    exact hl_zero_on_span x hx
  have hb_zero : b = 0 := by
    have h0 := hval x₀ hx₀
    rw [hl_zero] at h0
    simpa using h0
  exact Prod.ext hl_zero hb_zero

private lemma finrank_dual_prod_real (m : ℕ) :
    Module.finrank ℝ ((EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) × ℝ) = m + 1 := by
  rw [Module.finrank_prod, Module.finrank_self]
  have hclm : Module.finrank ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) = m := by
    let e : (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ) :=
      LinearMap.toContinuousLinearMap.symm
    rw [LinearEquiv.finrank_eq e, Module.finrank_linearMap, finrank_euclideanSpace_fin,
      Module.finrank_self, mul_one]
  omega

private noncomputable def affDepMap {m : ℕ} (S : Finset (EuclideanSpace ℝ (Fin m))) :
    (S → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin m) × ℝ) where
  toFun := fun α => (∑ v : S, α v • v.1, ∑ v : S, α v)
  map_add' := fun α β => by
    ext <;> simp [add_smul, Finset.sum_add_distrib]
  map_smul' := fun r α => by
    ext <;> simp [smul_smul, Finset.mul_sum, Finset.smul_sum]

private lemma affDepMap_surjective {m : ℕ} {S : Finset (EuclideanSpace ℝ (Fin m))}
    (hSne : S.Nonempty)
    (hdim : dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) = m) :
    Function.Surjective (affDepMap S) := by
  classical
  have hVS : vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin m))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 : Module.finrank ℝ (vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) = m := by
      rw [← vectorSpan_convexHull_eq]; exact hdim
    rw [h1, finrank_euclideanSpace_fin]
  obtain ⟨x₀, hx₀⟩ := hSne
  rintro ⟨w, s⟩
  have hmem : w - s • x₀ ∈ vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin m))) := by
    rw [hVS]; trivial
  rw [vectorSpan_eq_span_vsub_set_right ℝ (Finset.mem_coe.mpr hx₀),
    Finsupp.mem_span_iff_linearCombination] at hmem
  obtain ⟨c, hc⟩ := hmem
  let toSet : S → {u : EuclideanSpace ℝ (Fin m) // u ∈ (· -ᵥ x₀) '' (S : Set _)} :=
    fun v => ⟨v.1 -ᵥ x₀, ⟨v.1, Finset.mem_coe.mpr v.2, rfl⟩⟩
  have htoSet_bij : Function.Bijective toSet := by
    refine ⟨fun a b h => Subtype.ext ?_, ?_⟩
    · have h' : a.1 - x₀ = b.1 - x₀ := congrArg Subtype.val h
      exact sub_left_injective h'
    · rintro ⟨_, v, hv, rfl⟩
      exact ⟨⟨v, Finset.mem_coe.mp hv⟩, rfl⟩
  let eSet := Equiv.ofBijective toSet htoSet_bij
  let β : S → ℝ := fun v => c (eSet v)
  have hβ_sum : ∑ v : S, β v • (v.1 - x₀) = w - s • x₀ := by
    rw [← hc, Finsupp.linearCombination_apply]
    have hfin : Fintype {u : EuclideanSpace ℝ (Fin m) // u ∈ (· -ᵥ x₀) '' (S : Set _)} :=
      Fintype.ofEquiv S eSet
    rw [Finsupp.sum_fintype c (fun i a => a • (i : EuclideanSpace ℝ (Fin m)))
      (fun _ => zero_smul _ _)]
    exact Fintype.sum_equiv eSet _ _ (fun v => rfl)
  let α : S → ℝ := fun v => β v + if v.1 = x₀ then s - ∑ u : S, β u else 0
  refine ⟨α, Prod.ext ?_ ?_⟩
  · change ∑ v : S, α v • v.1 = w
    simp only [α, add_smul, Finset.sum_add_distrib]
    have hite : ∑ v : S, (if v.1 = x₀ then s - ∑ u : S, β u else (0 : ℝ)) • v.1 =
        (s - ∑ u : S, β u) • x₀ := by
      rw [Finset.sum_eq_single ⟨x₀, hx₀⟩]
      · simp
      · intro v _ hne
        have hne' : v.1 ≠ x₀ := fun h => hne (Subtype.ext h)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hite]
    have hsplit : ∑ v : S, β v • v.1 = (∑ v : S, β v • (v.1 - x₀)) + (∑ v : S, β v) • x₀ := by
      rw [Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [smul_sub, sub_add_cancel]
    rw [hsplit, hβ_sum]
    rw [sub_smul]
    abel
  · change ∑ v : S, α v = s
    simp only [α, Finset.sum_add_distrib]
    have hite : ∑ v : S, (if v.1 = x₀ then s - ∑ u : S, β u else (0 : ℝ)) =
        s - ∑ u : S, β u := by
      rw [Finset.sum_eq_single ⟨x₀, hx₀⟩]
      · simp
      · intro v _ hne
        have hne' : v.1 ≠ x₀ := fun h => hne (Subtype.ext h)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hite]
    ring

/-! ### Section 5: `m`-Simplices (`|S| = m + 1`) and Grünbaum `(m + 2)`-Vertex Polytopes -/

private lemma simplex_has_exposed_k_face {m k : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin m)))
    (hdim : dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) = m)
    (hcard : S.card = m + 1)
    (hkm : k ≤ m) :
    ∃ F : Set (EuclideanSpace ℝ (Fin m)),
      F.Nonempty ∧ IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) F ∧
      dim F = k ∧ (Set.extremePoints ℝ F).ncard = k + 1 := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ S.card by omega)
  have hinj : Function.Injective (evalAff S) := evalAff_injective hSne hdim
  have hfin_dom : Module.finrank ℝ ((EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) × ℝ) =
      Module.finrank ℝ (S → ℝ) := by
    rw [finrank_dual_prod_real, Module.finrank_pi, Fintype.card_coe, hcard]
  have hsurj : Function.Surjective (evalAff S) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_dom).mp hinj
  let target : S → ℝ := fun v => if v.1 ∈ A then 0 else -1
  obtain ⟨⟨l, b⟩, hlb⟩ := hsurj target
  have hAffInd_S : AffineIndependent ℝ (fun v : S => (v : EuclideanSpace ℝ (Fin m))) := by
    have hsurjDep := affDepMap_surjective hSne hdim
    have hfinDep : Module.finrank ℝ (S → ℝ) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin m) × ℝ) := by
      rw [Module.finrank_pi, Fintype.card_coe, hcard, Module.finrank_prod,
        finrank_euclideanSpace_fin, Module.finrank_self]
    have hinjDep : Function.Injective (affDepMap S) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinDep).mpr hsurjDep
    intro s w hw_sum hw_comb i hi
    let α : S → ℝ := fun v => if v ∈ s then w v else 0
    have hα_zero : affDepMap S α = 0 := by
      refine Prod.ext ?_ ?_
      · change ∑ v : S, α v • v.1 = 0
        have h1 : ∑ v : S, α v • v.1 = ∑ v ∈ s, w v • v.1 := by
          rw [← Finset.sum_subset (Finset.subset_univ s)]
          · exact Finset.sum_congr rfl fun v hv => by simp [α, hv]
          · intro v _ hvs; simp [α, hvs]
        rw [h1, ← Finset.weightedVSub_eq_linear_combination (s := s) (w := w)
          (p := fun v : S => (v : EuclideanSpace ℝ (Fin m))) hw_sum]
        exact hw_comb
      · change ∑ v : S, α v = 0
        have h1 : ∑ v : S, α v = ∑ v ∈ s, w v := by
          rw [← Finset.sum_subset (Finset.subset_univ s)]
          · exact Finset.sum_congr rfl fun v hv => by simp [α, hv]
          · intro v _ hvs; simp [α, hvs]
        rw [h1, hw_sum]
    have hα0 : α = 0 := hinjDep (hα_zero.trans (map_zero _).symm)
    have h := congrFun hα0 i
    simpa [α, hi] using h
  have hAffInd_A : AffineIndependent ℝ (fun v : A => (v : EuclideanSpace ℝ (Fin m))) := by
    let incl : A → S := fun v => ⟨v.1, hAS v.2⟩
    have hincl : Function.Injective incl := fun a b h =>
      Subtype.ext (congrArg (fun x : S => x.1) h)
    exact hAffInd_S.comp_embedding ⟨incl, hincl⟩
  refine exposed_simplex_face_of_affInd_and_sep S A hAS hAcard hAffInd_A l (-b) ?_ ?_
  · intro v hvA
    have h := congrFun hlb ⟨v, hAS hvA⟩
    simp only [evalAff, LinearMap.coe_mk, AddHom.coe_mk, target, hvA, ite_true] at h
    linarith
  · intro v hv
    have hvS : v ∈ S := (Finset.mem_sdiff.mp hv).1
    have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
    have h := congrFun hlb ⟨v, hvS⟩
    simp only [evalAff, LinearMap.coe_mk, AddHom.coe_mk, target, hvA, ite_false] at h
    linarith

private lemma grunbaum_d_plus_two_has_exposed_k_face {m k : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin m)))
    (hdim : dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) = m)
    (hcard : S.card = m + 2)
    (hkm : k + 1 ≤ m) :
    ∃ F : Set (EuclideanSpace ℝ (Fin m)),
      F.Nonempty ∧ IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) F ∧
      dim F = k ∧ (Set.extremePoints ℝ F).ncard = k + 1 := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsurjDep : Function.Surjective (affDepMap S) := affDepMap_surjective hSne hdim
  have hker_rank : Module.finrank ℝ (LinearMap.ker (affDepMap S)) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (affDepMap S)
    have hrange : Module.finrank ℝ (LinearMap.range (affDepMap S)) = m + 1 := by
      rw [LinearMap.range_eq_top.mpr hsurjDep, finrank_top, Module.finrank_prod,
        finrank_euclideanSpace_fin, Module.finrank_self]
    have hdom : Module.finrank ℝ (S → ℝ) = m + 2 := by
      rw [Module.finrank_pi, Fintype.card_coe, hcard]
    omega
  have hker_ne_bot : LinearMap.ker (affDepMap S) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_rank
    omega
  obtain ⟨α, hα_ker, hα_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hα_ne : (⟨α, hα_ker⟩ : LinearMap.ker (affDepMap S)) ≠ 0 := fun h =>
    hα_ne0 (congrArg Subtype.val h)
  have hα_vec : ∑ v : S, α v • v.1 = 0 := congrArg Prod.fst hα_ker
  have hα_sum : ∑ v : S, α v = 0 := congrArg Prod.snd hα_ker
  have hker_span : ∀ β ∈ LinearMap.ker (affDepMap S), ∃ t : ℝ, β = t • α := by
    intro β hβ
    have hspan : Submodule.span ℝ ({(⟨α, hα_ker⟩ : LinearMap.ker (affDepMap S))} : Set _) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton hα_ne, hker_rank]
    have hmem : (⟨β, hβ⟩ : LinearMap.ker (affDepMap S)) ∈
        Submodule.span ℝ ({(⟨α, hα_ker⟩ : LinearMap.ker (affDepMap S))} : Set _) := by
      rw [hspan]; trivial
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨t, ht⟩ := hmem
    exact ⟨t, (congrArg Subtype.val ht).symm⟩
  -- Both positive and negative supports of α are nonempty
  have hex_pos : ∃ u : S, 0 < α u := by
    by_contra hall
    push Not at hall
    have hzero : ∀ u : S, α u = 0 := by
      have hsum_neg : ∑ u : S, (-α u) = 0 := by
        rw [Finset.sum_neg_distrib, hα_sum, neg_zero]
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => neg_nonneg.mpr (hall u))).mp hsum_neg
      intro u
      linarith [h u (Finset.mem_univ u)]
    exact hα_ne0 (funext hzero)
  have hex_neg : ∃ u : S, α u < 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∀ u : S, α u = 0 :=
      fun u => (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hall v)).mp hα_sum u (Finset.mem_univ u)
    exact hα_ne0 (funext hzero)
  obtain ⟨uPos, huPos⟩ := hex_pos
  obtain ⟨uNeg, huNeg⟩ := hex_neg
  have hu_ne : uPos.1 ≠ uNeg.1 := by
    intro heq
    have : uPos = uNeg := Subtype.ext heq
    rw [this] at huPos
    linarith
  -- Construct B = S \ {uPos, uNeg}, |B| = m ≥ k + 1, pick A ⊆ B of size k + 1
  let B : Finset (EuclideanSpace ℝ (Fin m)) := (S.erase uPos.1).erase uNeg.1
  have hBcard : B.card = m := by
    have h1 : (S.erase uPos.1).card = m + 1 := by
      rw [Finset.card_erase_of_mem uPos.2, hcard]; omega
    have huNeg_in : uNeg.1 ∈ S.erase uPos.1 := Finset.mem_erase.mpr ⟨hu_ne.symm, uNeg.2⟩
    rw [Finset.card_erase_of_mem huNeg_in, h1]; omega
  obtain ⟨A, hAB, hAcard⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ B.card by omega)
  have hAS : A ⊆ S := hAB.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have huPos_notA : uPos.1 ∉ A := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hAB h))).1 rfl
  have huNeg_notA : uNeg.1 ∉ A := fun h => (Finset.mem_erase.mp (hAB h)).1 rfl
  -- Affine independence of A (any dependence extends to ker(affDepMap S) = ℝ ∙ α, vanishing at uPos)
  have hAffInd_A : AffineIndependent ℝ (fun v : A => (v : EuclideanSpace ℝ (Fin m))) := by
    intro s w hw_sum hw_comb i hi
    let β : S → ℝ := fun v =>
      if hvA : v.1 ∈ A then (if (⟨v.1, hvA⟩ : A) ∈ s then w ⟨v.1, hvA⟩ else 0) else 0
    have hβ_ker : β ∈ LinearMap.ker (affDepMap S) := by
      rw [LinearMap.mem_ker]
      refine Prod.ext ?_ ?_
      · change ∑ v : S, β v • v.1 = 0
        have h1 : ∑ v : S, β v • v.1 = ∑ v ∈ s, w v • v.1 := by
          have hsub : s.image (fun x : A => (⟨x.1, hAS x.2⟩ : S)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_image (g := fun x : A => (⟨x.1, hAS x.2⟩ : S))
              (fun a _ b _ h => Subtype.ext (congrArg (fun x : S => x.1) h))]
            refine Finset.sum_congr rfl fun v hv => ?_
            simp [β, v.2, hv]
          · intro v _ hvnot
            by_cases hvA : v.1 ∈ A
            · have hns : (⟨v.1, hvA⟩ : A) ∉ s := by
                intro hmem
                exact hvnot (Finset.mem_image.mpr ⟨⟨v.1, hvA⟩, hmem, Subtype.ext rfl⟩)
              simp [β, hvA, hns]
            · simp [β, hvA]
        rw [h1, ← Finset.weightedVSub_eq_linear_combination (s := s) (w := w)
          (p := fun v : A => (v : EuclideanSpace ℝ (Fin m))) hw_sum]
        exact hw_comb
      · change ∑ v : S, β v = 0
        have h1 : ∑ v : S, β v = ∑ v ∈ s, w v := by
          have hsub : s.image (fun x : A => (⟨x.1, hAS x.2⟩ : S)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_image (g := fun x : A => (⟨x.1, hAS x.2⟩ : S))
              (fun a _ b _ h => Subtype.ext (congrArg (fun x : S => x.1) h))]
            refine Finset.sum_congr rfl fun v hv => ?_
            simp [β, v.2, hv]
          · intro v _ hvnot
            by_cases hvA : v.1 ∈ A
            · have hns : (⟨v.1, hvA⟩ : A) ∉ s := by
                intro hmem
                exact hvnot (Finset.mem_image.mpr ⟨⟨v.1, hvA⟩, hmem, Subtype.ext rfl⟩)
              simp [β, hvA, hns]
            · simp [β, hvA]
        rw [h1, hw_sum]
    obtain ⟨t, ht⟩ := hker_span β hβ_ker
    have hup : β uPos = 0 := by simp [β, huPos_notA]
    have ht0 : t = 0 := by
      have h := congrFun ht uPos
      rw [hup] at h
      simp only [Pi.smul_apply, smul_eq_mul] at h
      exact (mul_eq_zero.mp h.symm).resolve_right (ne_of_gt huPos)
    have hβ0 : β = 0 := by rw [ht, ht0, zero_smul]
    have h := congrFun hβ0 ⟨i.1, hAS i.2⟩
    simpa [β, i.2, hi] using h
  -- Identify range (evalAff S) = ker (dot α)
  let dotα : (S → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∑ v : S, α v * f v
      map_add' := fun f g => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring }
  have hle_ker : LinearMap.range (evalAff S) ≤ LinearMap.ker dotα := by
    rintro _ ⟨⟨l, b⟩, rfl⟩
    rw [LinearMap.mem_ker]
    change ∑ v : S, α v * (l v.1 + b) = 0
    have h1 : ∑ v : S, α v * (l v.1 + b) = l (∑ v : S, α v • v.1) + b * ∑ v : S, α v := by
      rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [mul_add, mul_comm]
    rw [h1, hα_vec, map_zero, hα_sum, mul_zero, add_zero]
  have hrange_eq_ker : LinearMap.range (evalAff S) = LinearMap.ker dotα := by
    apply Submodule.eq_of_le_of_finrank_eq hle_ker
    have hrank_eval : Module.finrank ℝ (LinearMap.range (evalAff S)) = m + 1 := by
      rw [LinearMap.finrank_range_of_inj (evalAff_injective hSne hdim), finrank_dual_prod_real]
    have hdot_surj : Function.Surjective dotα := by
      intro y
      refine ⟨fun v => if v = uPos then y / α uPos else 0, ?_⟩
      change ∑ v : S, α v * (if v = uPos then y / α uPos else 0) = y
      rw [Finset.sum_eq_single uPos]
      · simp [mul_div_cancel₀ _ (ne_of_gt huPos)]
      · intro v _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrn := LinearMap.finrank_range_add_finrank_ker dotα
    have hrank_dot : Module.finrank ℝ (LinearMap.range dotα) = 1 := by
      rw [LinearMap.range_eq_top.mpr hdot_surj, finrank_top, Module.finrank_self]
    have hdom : Module.finrank ℝ (S → ℝ) = m + 2 := by
      rw [Module.finrank_pi, Fintype.card_coe, hcard]
    omega
  -- Construct separating target c ∈ ker dotα: 0 on A, -1 on B \ A, strictly negative on uPos, uNeg
  let R : ℝ := ∑ v : S, if v.1 ∈ B \ A then α v else 0
  let cPos : ℝ := -(|R| + 1) / α uPos
  let cNeg : ℝ := (R + |R| + 1) / α uNeg
  have hcPos_neg : cPos < 0 := div_neg_of_neg_of_pos (by linarith [abs_nonneg R]) huPos
  have hcNeg_neg : cNeg < 0 := div_neg_of_pos_of_neg (by linarith [neg_abs_le R]) huNeg
  let target : S → ℝ := fun v =>
    if v.1 ∈ A then 0
    else if v = uPos then cPos
    else if v = uNeg then cNeg
    else -1
  have htarget_ker : target ∈ LinearMap.ker dotα := by
    rw [LinearMap.mem_ker]
    change ∑ v : S, α v * target v = 0
    have hpoint : ∀ v : S, α v * target v =
        (if v = uPos then α uPos * cPos else 0) +
        (if v = uNeg then α uNeg * cNeg else 0) +
        (if v.1 ∈ B \ A then -α v else 0) := by
      intro v
      by_cases hvA : v.1 ∈ A
      · have h1 : v ≠ uPos := fun h => huPos_notA (h ▸ hvA)
        have h2 : v ≠ uNeg := fun h => huNeg_notA (h ▸ hvA)
        have h3 : v.1 ∉ B \ A := fun h => (Finset.mem_sdiff.mp h).2 hvA
        simp [target, hvA, h1, h2, h3]
      · by_cases h1 : v = uPos
        · have h2 : v ≠ uNeg := fun h => hu_ne (congrArg Subtype.val (h1.symm.trans h))
          have h3 : v.1 ∉ B \ A := fun h =>
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp h).1)).1
              (congrArg Subtype.val h1)
          dsimp only [target]
          rw [if_neg hvA, if_pos h1, if_pos h1, if_neg h2, if_neg h3, h1]
          ring
        · by_cases h2 : v = uNeg
          · have h3 : v.1 ∉ B \ A := fun h =>
              (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 (congrArg Subtype.val h2)
            dsimp only [target]
            rw [if_neg hvA, if_neg h1, if_pos h2, if_neg h1, if_pos h2, if_neg h3, h2]
            ring
          · have hvB : v.1 ∈ B := by
              refine Finset.mem_erase.mpr ⟨fun h => h2 (Subtype.ext h),
                Finset.mem_erase.mpr ⟨fun h => h1 (Subtype.ext h), v.2⟩⟩
            have h3 : v.1 ∈ B \ A := Finset.mem_sdiff.mpr ⟨hvB, hvA⟩
            simp [target, hvA, h1, h2, h3]
    simp_rw [hpoint, Finset.sum_add_distrib]
    have hs1 : ∑ v : S, (if v = uPos then α uPos * cPos else 0) = α uPos * cPos := by
      simp
    have hs2 : ∑ v : S, (if v = uNeg then α uNeg * cNeg else 0) = α uNeg * cNeg := by
      simp
    have hs3 : ∑ v : S, (if v.1 ∈ B \ A then -α v else 0) = -R := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [hs1, hs2, hs3]
    have hmulPos : α uPos * cPos = -(|R| + 1) := mul_div_cancel₀ _ (ne_of_gt huPos)
    have hmulNeg : α uNeg * cNeg = R + |R| + 1 := mul_div_cancel₀ _ (ne_of_lt huNeg)
    rw [hmulPos, hmulNeg]
    ring
  rw [← hrange_eq_ker] at htarget_ker
  obtain ⟨⟨l, b⟩, hlb⟩ := htarget_ker
  refine exposed_simplex_face_of_affInd_and_sep S A hAS hAcard hAffInd_A l (-b) ?_ ?_
  · intro v hvA
    have h := congrFun hlb ⟨v, hAS hvA⟩
    simp only [evalAff, LinearMap.coe_mk, AddHom.coe_mk, target, hvA, ite_true] at h
    linarith
  · intro v hv
    have hvS : v ∈ S := (Finset.mem_sdiff.mp hv).1
    have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
    have h := congrFun hlb ⟨v, hvS⟩
    simp only [evalAff, LinearMap.coe_mk, AddHom.coe_mk, target, hvA, ite_false] at h
    have hneg : (if (⟨v, hvS⟩ : S) = uPos then cPos else if (⟨v, hvS⟩ : S) = uNeg then cNeg else -1) < 0 := by
      split_ifs
      · exact hcPos_neg
      · exact hcNeg_neg
      · norm_num
    linarith

/-! ### Section 6: Reduced Hypotheses and Main Reduction Theorem -/

/-- Critical first open face dimension (`k = 3`) for full-dimensional `m`-polytopes in `ℝᵐ`
with at least `m + 3` vertices. -/
def H1 : Prop :=
  ∃ d : ℕ, ∀ (m : ℕ) (S : Finset (EuclideanSpace ℝ (Fin m))),
    d ≤ m → m + 3 ≤ S.card →
    (∀ x ∈ S, x ∉ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin m))) \ {x})) →
    Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) =
      (S : Set (EuclideanSpace ℝ (Fin m))) →
    dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) = m →
      ∃ F : Set (EuclideanSpace ℝ (Fin m)),
        F.Nonempty ∧ IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) F ∧
        dim F = 3 ∧
        ((Set.extremePoints ℝ F).ncard = 4 ∨ Nonempty (Faces F ≃o Faces (cube 3)))

/-- Higher face dimensions (`k ≥ 4`) for full-dimensional `m`-polytopes in `ℝᵐ`
with at least `m + 3` vertices. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ d : ℕ, ∀ (m : ℕ) (S : Finset (EuclideanSpace ℝ (Fin m))),
    d ≤ m → m + 3 ≤ S.card →
    (∀ x ∈ S, x ∉ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin m))) \ {x})) →
    Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) =
      (S : Set (EuclideanSpace ℝ (Fin m))) →
    dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) = m →
      ∃ F : Set (EuclideanSpace ℝ (Fin m)),
        F.Nonempty ∧ IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) F ∧
        dim F = k ∧
        ((Set.extremePoints ℝ F).ncard = k + 1 ∨ Nonempty (Faces F ≃o Faces (cube k)))

theorem main : H1 → H2 → OMA.R_opg_cube_simplex_conjecture_R1.H2 := by
  intro h1 h2 k hk
  have hcore : ∃ d : ℕ, ∀ (m : ℕ) (S : Finset (EuclideanSpace ℝ (Fin m))),
      d ≤ m → m + 3 ≤ S.card →
      (∀ x ∈ S, x ∉ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin m))) \ {x})) →
      Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) =
        (S : Set (EuclideanSpace ℝ (Fin m))) →
      dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) = m →
        ∃ F : Set (EuclideanSpace ℝ (Fin m)),
          F.Nonempty ∧ IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) F ∧
          dim F = k ∧
          ((Set.extremePoints ℝ F).ncard = k + 1 ∨ Nonempty (Faces F ≃o Faces (cube k))) := by
    by_cases hk3 : k = 3
    · subst hk3
      exact h1
    · exact h2 k (by omega)
  obtain ⟨d₀, hd₀⟩ := hcore
  refine ⟨max d₀ (k + 1), fun n S _ _ _ hirr _ hdim => ?_⟩
  have hm_ge_d0 : d₀ ≤ dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) :=
    (le_max_left d₀ (k + 1)).trans hdim
  have hm_ge_k1 : k + 1 ≤ dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) :=
    (le_max_right d₀ (k + 1)).trans hdim
  obtain ⟨m, S', hm_eq, hS'card, hS'dim, hS'irr, hS'ext, hlift⟩ :=
    reduce_to_full_dim S (by omega) hirr
  apply hlift k
  have hm_d0 : d₀ ≤ m := by omega
  have hm_k1 : k + 1 ≤ m := by omega
  have hcard_ge : m + 1 ≤ S'.card := by
    have h := card_ge_dim_add_one (S := S') (by omega)
    omega
  by_cases h1c : S'.card = m + 1
  · obtain ⟨F', hF'ne, hF'exp, hF'dim, hF'ext⟩ :=
      simplex_has_exposed_k_face (k := k) S' hS'dim h1c (by omega)
    exact ⟨F', hF'ne, hF'exp, hF'dim, Or.inl hF'ext⟩
  · by_cases h2c : S'.card = m + 2
    · obtain ⟨F', hF'ne, hF'exp, hF'dim, hF'ext⟩ :=
        grunbaum_d_plus_two_has_exposed_k_face (k := k) S' hS'dim h2c hm_k1
      exact ⟨F', hF'ne, hF'exp, hF'dim, Or.inl hF'ext⟩
    · exact hd₀ m S' hm_d0 (by omega) hS'irr hS'ext hS'dim

end OMA.R_opg_cube_simplex_conjecture_R1_H2_R1
