import OMAReductions.R_mo_425944_R1

open Set Metric AffineMap MeasureTheory
open scoped BigOperators RealInnerProductSpace Classical ENNReal
open OMA.S_mo_425944

namespace OMA.SteinerTiling

noncomputable section

-- The sphere and reference-vertex lemmas are shared with the H1 proof.
private lemma affine_apply (A : Placement) (x : Plane) : A x = A.linear x + A 0 := by
  simpa only [vadd_eq_add, add_zero] using A.map_vadd (0 : Plane) x

-- The center of a sphere is fixed by every affine permutation of the sphere.
private lemma sphere_linear (C : Placement) (h : C '' sphere (0 : Plane) 1 = sphere 0 1) :
    (∀ x, C x = C.linear x) ∧ ∀ x, ‖C.linear x‖ = ‖x‖ := by
  have preserves (x : Plane) (hx : ‖x‖ = 1) : ‖C x‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (h ▸ mem_image_of_mem C (mem_sphere_zero_iff_norm.mpr hx))
  have antipode (x : Plane) (hx : ‖x‖ = 1) : ‖(2 : ℝ) • C 0 - x‖ = 1 := by
    have hx' : x ∈ C '' sphere (0 : Plane) 1 := h.symm ▸ mem_sphere_zero_iff_norm.mpr hx
    obtain ⟨y, hy, rfl⟩ := hx'
    have he : (2 : ℝ) • C 0 - C y = C (-y) := by
      rw [affine_apply C y, affine_apply C (-y), map_neg, two_smul]
      abel
    rw [he]
    exact preserves _ (by simpa using mem_sphere_zero_iff_norm.mp hy)
  have hzero : C 0 = 0 := by
    by_contra hn
    have hp : 0 < ‖C 0‖ := norm_pos_iff.mpr hn
    have hu : ‖(-‖C 0‖⁻¹ : ℝ) • C 0‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.mpr hp.le),
        inv_mul_cancel₀ hp.ne']
    have ha := antipode _ hu
    rw [← sub_smul, sub_neg_eq_add, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), add_mul, inv_mul_cancel₀ hp.ne'] at ha
    linarith
  have hlin (x : Plane) : C x = C.linear x := by rw [affine_apply, hzero, add_zero]
  refine ⟨hlin, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hp := norm_pos_iff.mpr hx
  have hu : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  have hcx := preserves _ hu
  rw [hlin, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le)] at hcx
  calc
    ‖C.linear x‖ = ‖x‖ * (‖x‖⁻¹ * ‖C.linear x‖) := by rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
    _ = ‖x‖ := by rw [hcx, mul_one]

private noncomputable def vertex (i : Fin 3) : Plane :=
  ![WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ),
    WithLp.toLp 2 (![-(1/2), Real.sqrt 3 / 2] : Fin 2 → ℝ),
    WithLp.toLp 2 (![-(1/2), -(Real.sqrt 3 / 2)] : Fin 2 → ℝ)] i

private lemma reference_eq_range : referenceVertices = range vertex := by
  ext x
  simp [referenceVertices, vertex, Set.mem_range, Fin.exists_fin_succ]
  grind

private lemma affine_dist (A : Placement) (x y : Plane) : dist (A x) (A y) = ‖A.linear (x-y)‖ := by
  rw [dist_eq_norm, affine_apply A x, affine_apply A y, map_sub]
  congr 1
  abel

private lemma vertex_independent : AffineIndependent ℝ vertex := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hs i
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw (0 : Plane)] at hs
  simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero, Fin.sum_univ_three] at hs hw
  have h₀ := congrArg (fun x : Plane => x 0) hs
  have h₁ := congrArg (fun x : Plane => x 1) hs
  change w 0 * 1 + w 1 * (-(1/2)) + w 2 * (-(1/2)) = 0 at h₀
  change w 0 * 0 + w 1 * (Real.sqrt 3 / 2) + w 2 * (-(Real.sqrt 3 / 2)) = 0 at h₁
  have hn : Real.sqrt 3 / 2 ≠ 0 := by positivity
  have hdiff : w 1 - w 2 = 0 := (mul_eq_zero.mp (show
      (Real.sqrt 3 / 2) * (w 1 - w 2) = 0 by linarith)).resolve_left hn
  fin_cases i
  · change w 0 = 0; linarith
  · change w 1 = 0; linarith
  · change w 2 = 0; linarith

private def corners (A : Placement) : AffineBasis (Fin 3) ℝ Plane := by
  have hi : AffineIndependent ℝ (A ∘ vertex) :=
    A.affineIndependent_iff.mpr vertex_independent
  exact ⟨A ∘ vertex, hi, hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩

private lemma region_hull (A : Placement) : region A = convexHull ℝ (range (corners A)) := by
  rw [region, reference_eq_range]
  change A.toAffineMap '' convexHull ℝ (range vertex) = _
  rw [A.toAffineMap.image_convexHull]
  congr 1
  exact Set.range_comp _ _ |>.symm

private def bcoord (A : Placement) (i : Fin 3) : Plane →ᵃ[ℝ] ℝ := (corners A).coord i

private lemma region_coord {A : Placement} {x : Plane} :
    x ∈ region A ↔ ∀ i, 0 ≤ bcoord A i x := by
  rw [region_hull, (corners A).convexHull_eq_nonneg_coord]
  rfl

private lemma interior_coord {A : Placement} {x : Plane} :
    x ∈ interior (region A) ↔ ∀ i, 0 < bcoord A i x := by
  rw [region_hull, (corners A).interior_convexHull]
  rfl

private lemma region_closed (A : Placement) : IsClosed (region A) := by
  rw [region_hull]
  exact ((finite_range _).isCompact_convexHull (𝕜 := ℝ)).isClosed

private lemma coord_corner (A : Placement) (i j : Fin 3) :
    bcoord A i (corners A j) = if i = j then 1 else 0 :=
  (corners A).coord_apply _ _

private lemma coord_ray (A : Placement) (i : Fin 3) (x d : Plane) (t : ℝ) :
    bcoord A i (x + t • d) = bcoord A i x + t * (bcoord A i).linear d := by
  simpa [vadd_eq_add, add_comm] using (bcoord A i).map_vadd x (t • d)

private def openSide (A : Placement) (i : Fin 3) : Set Plane :=
  {x | bcoord A i x = 0 ∧ ∀ j ≠ i, 0 < bcoord A j x}

private def first (i : Fin 3) : Fin 3 := i + 1
private def second (i : Fin 3) : Fin 3 := i + 2

private lemma first_ne (i : Fin 3) : first i ≠ i := by fin_cases i <;> decide
private lemma second_ne (i : Fin 3) : second i ≠ i := by fin_cases i <;> decide
private lemma ends_ne (i : Fin 3) : first i ≠ second i := by fin_cases i <;> decide
private lemma index_cases (i j : Fin 3) : j = i ∨ j = first i ∨ j = second i := by
  fin_cases i <;> fin_cases j <;> decide

private def leftEnd (A : Placement) (i : Fin 3) : Plane := corners A (first i)
private def rightEnd (A : Placement) (i : Fin 3) : Plane := corners A (second i)
private def length (A : Placement) (i : Fin 3) : ℝ := dist (leftEnd A i) (rightEnd A i)

private lemma length_pos (A : Placement) (i : Fin 3) : 0 < length A i :=
  dist_pos.mpr (fun h => ends_ne i ((corners A).ind.injective h))

private lemma side_line (A : Placement) (i : Fin 3) (t : ℝ) (j : Fin 3) :
    bcoord A j (lineMap (leftEnd A i) (rightEnd A i) t) =
      (1-t) * (if j = first i then 1 else 0) + t * (if j = second i then 1 else 0) := by
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
  simp only [leftEnd, rightEnd, coord_corner]

private lemma on_wall {A : Placement} {i : Fin 3} {x : Plane} (h : bcoord A i x = 0) :
    lineMap (leftEnd A i) (rightEnd A i) (bcoord A (second i) x) = x := by
  apply (corners A).ext_elem
  intro j
  change bcoord A j _ = bcoord A j x
  rw [side_line]
  rcases index_cases i j with rfl | rfl | rfl
  · simp [h, (first_ne _).symm, (second_ne _).symm]
  · have hs := (corners A).sum_coord_apply_eq_one x
    rw [Fin.sum_univ_three] at hs
    simp [ends_ne]
    change bcoord A 0 x + bcoord A 1 x + bcoord A 2 x = 1 at hs
    fin_cases i
    · change bcoord A 0 x = 0 at h
      change 1 - bcoord A 2 x = bcoord A 1 x
      linarith
    · change bcoord A 1 x = 0 at h
      change 1 - bcoord A 0 x = bcoord A 2 x
      linarith
    · change bcoord A 2 x = 0 at h
      change 1 - bcoord A 1 x = bcoord A 0 x
      linarith
  · simp [(ends_ne i).symm]

private lemma openSide_param (A : Placement) (i : Fin 3) :
    openSide A i = lineMap (leftEnd A i) (rightEnd A i) '' Ioo (0 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨hz, hp⟩
    refine ⟨bcoord A (second i) x, ⟨hp _ (second_ne i), ?_⟩, on_wall hz⟩
    have h := hp _ (first_ne i)
    nth_rw 1 [← on_wall hz] at h
    rw [side_line] at h
    simpa [ends_ne] using h
  · rintro ⟨t, ht, rfl⟩
    refine ⟨by rw [side_line]; simp [(first_ne i).symm, (second_ne i).symm], ?_⟩
    intro j hj
    rcases index_cases i j with rfl | rfl | rfl
    · exact (hj rfl).elim
    · rw [side_line]
      simpa [ends_ne] using sub_pos.mpr ht.2
    · rw [side_line]
      simpa [(ends_ne i).symm] using ht.1

private lemma openSide_subset {A : Placement} {i : Fin 3} {x : Plane}
    (h : x ∈ openSide A i) : x ∈ region A := by
  apply region_coord.mpr
  intro j
  by_cases hj : j = i
  · subst j
    exact h.1.ge
  · exact (h.2 j hj).le

private lemma corner_mem (A : Placement) (i : Fin 3) : corners A i ∈ region A := by
  rw [region_hull]
  exact subset_convexHull ℝ _ (mem_range_self _)

private lemma boundary_cases {A : Placement} {x : Plane}
    (hx : x ∈ region A) (hn : x ∉ interior (region A)) :
    (∃ i, x = corners A i) ∨ ∃ i, x ∈ openSide A i := by
  have he : ∃ i, bcoord A i x = 0 := by
    by_contra! h
    exact hn (interior_coord.mpr fun i => lt_of_le_of_ne (region_coord.mp hx i) (Ne.symm (h i)))
  obtain ⟨i, hi⟩ := he
  have hl := on_wall hi
  let t := bcoord A (second i) x
  change lineMap (leftEnd A i) (rightEnd A i) t = x at hl
  have h₀ : 0 ≤ t := region_coord.mp hx _
  have h₁ : t ≤ 1 := by
    have h := region_coord.mp hx (first i)
    nth_rw 1 [← hl] at h
    rw [side_line] at h
    simpa [t, ends_ne] using h
  rcases h₀.eq_or_lt with he | he
  · exact Or.inl ⟨first i, by simpa [← he, leftEnd] using hl.symm⟩
  rcases h₁.eq_or_lt with hf | hf
  · exact Or.inl ⟨second i, by simpa [hf, rightEnd] using hl.symm⟩
  exact Or.inr ⟨i, by rw [openSide_param]; exact ⟨t, ⟨he, hf⟩, hl⟩⟩


-- A ray enters a triangle precisely when it points inward at every active wall.
private def enters (A : Placement) (x d : Plane) : Prop :=
  x ∈ region A ∧ ∀ i, bcoord A i x = 0 → 0 < (bcoord A i).linear d

open Filter Topology

private lemma eventually_ray {U : Set Plane} (hU : IsOpen U) {x : Plane} (hx : x ∈ U)
    (d : Plane) : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • d ∈ U := by
  have hc : Continuous (fun t : ℝ => x + t • d) := by fun_prop
  apply (hc.continuousAt.continuousWithinAt.tendsto.eventually ?_)
  simpa using hU.mem_nhds hx

private lemma ray_positive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin

private lemma enters_eventually {A : Placement} {x d : Plane} (h : enters A x d) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • d ∈ interior (region A) := by
  simp only [interior_coord, eventually_all]
  intro i
  rcases (region_coord.mp h.1 i).eq_or_lt with hz | hp
  · filter_upwards [ray_positive] with t ht
    rw [coord_ray, ← hz, zero_add]
    exact mul_pos ht (h.2 i hz.symm)
  · exact eventually_ray
      (isOpen_Ioi.preimage ((bcoord A i).continuous_of_finiteDimensional)) hp d

private lemma excludes_eventually {A : Placement} {x d : Plane}
    (hg : ∀ i, (bcoord A i).linear d ≠ 0) (h : ¬ enters A x d) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • d ∉ region A := by
  by_cases hx : x ∈ region A
  · have he : ∃ i, bcoord A i x = 0 ∧ (bcoord A i).linear d < 0 := by
      by_contra! hn
      exact h ⟨hx, fun i hi => lt_of_le_of_ne (hn i hi) (Ne.symm (hg i))⟩
    obtain ⟨i, hi, hd⟩ := he
    filter_upwards [ray_positive] with t ht hm
    have hh := region_coord.mp hm i
    rw [coord_ray, hi, zero_add] at hh
    exact (mul_neg_of_pos_of_neg ht hd).not_ge hh
  · exact eventually_ray (region_closed A).isOpen_compl hx d

private lemma enters_cover {ι : Type*} [Finite ι] (A : ι → Placement) {U : Set Plane}
    (hU : IsOpen U) (cover : ∀ x ∈ U, ∃ i, x ∈ region (A i)) {x d : Plane} (hx : x ∈ U)
    (hg : ∀ i j, (bcoord (A i) j).linear d ≠ 0) : ∃ i, enters (A i) x d := by
  by_contra! hn
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, x + t • d ∉ region (A i) :=
    eventually_all.mpr fun i => excludes_eventually (hg i) (hn i)
  obtain ⟨t, ht, ht'⟩ := ((eventually_ray hU hx d).and he).exists
  obtain ⟨i, hi⟩ := cover _ ht
  exact ht' i hi

private lemma enters_disjoint {A B : Placement} {x d : Plane}
    (hd : Disjoint (interior (region A)) (interior (region B)))
    (ha : enters A x d) (hb : enters B x d) : False := by
  obtain ⟨t, ht, hu⟩ := ((enters_eventually ha).and (enters_eventually hb)).exists
  exact Set.disjoint_left.mp hd ht hu

private lemma enters_side {A : Placement} {i : Fin 3} {x d : Plane} (hx : x ∈ openSide A i)
    (hd : 0 < (bcoord A i).linear d) : enters A x d :=
  ⟨openSide_subset hx, fun j hj => by
    have he : j = i := by
      by_contra hn
      exact (hx.2 j hn).ne' hj
    simpa [he] using hd⟩

private lemma enters_to_corner {A : Placement} {x : Plane} (hx : x ∈ region A)
    (z : Plane) (hz : z ∈ interior (region A)) : enters A x (z-x) := by
  refine ⟨hx, fun i hi => ?_⟩
  have he := coord_ray A i x (z-x) 1
  rw [show x + (1 : ℝ) • (z-x) = z by simp, hi, one_mul, zero_add] at he
  rw [← he]
  exact interior_coord.mp hz i

private lemma interior_nonempty (A : Placement) : (interior (region A)).Nonempty := by
  rw [region_hull]
  exact ⟨_, (corners A).centroid_mem_interior_convexHull⟩

private lemma disjoint_other_interior {A B : Placement}
    (hd : Disjoint (interior (region A)) (interior (region B))) :
    Disjoint (region A) (interior (region B)) := by
  rw [← (region_closed A).closure_eq, region_hull A,
    ← (convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
      (region_hull A ▸ interior_nonempty A), ← region_hull A]
  exact hd.closure_left isOpen_interior

private lemma derivative_corner (A : Placement) (i : Fin 3) :
    (bcoord A i).linear (corners A i - leftEnd A i) = 1 := by
  have h := coord_ray A i (leftEnd A i) (corners A i - leftEnd A i) 1
  simpa [leftEnd, coord_corner, (first_ne i).symm] using h.symm

private lemma generic_direction {ι : Type*} [Finite ι] (A : ι → Placement) :
    ∃ d : Plane, ∀ i j, (bcoord (A i) j).linear d ≠ 0 := by
  let bad (e : ι × Fin 3) := {t : ℝ | (bcoord (A e.1) e.2).linear
    (WithLp.toLp 2 (![1,t] : Fin 2 → ℝ)) = 0}
  have hb (e) : (bad e).Finite := by
    let L := (bcoord (A e.1) e.2).linear
    let u : Plane := WithLp.toLp 2 (![1,0] : Fin 2 → ℝ)
    let v : Plane := WithLp.toLp 2 (![0,1] : Fin 2 → ℝ)
    have form (p : Plane) : p = p 0 • u + p 1 • v := by
      ext k
      fin_cases k
      · change p 0 = p 0 * 1 + p 1 * 0; ring
      · change p 1 = p 0 * 0 + p 1 * 1; ring
    have h (t : ℝ) : t ∈ bad e ↔ L u + t * L v = 0 := by
      change L (WithLp.toLp 2 (![1,t] : Fin 2 → ℝ)) = 0 ↔ _
      rw [form (WithLp.toLp 2 (![1,t] : Fin 2 → ℝ)), map_add, map_smul, map_smul]
      change 1 * L u + t * L v = 0 ↔ _
      simp
    by_cases hv : L v = 0
    · have hu : L u ≠ 0 := by
        intro hu
        let p := corners (A e.1) e.2 - leftEnd (A e.1) e.2
        have hp := derivative_corner (A e.1) e.2
        change L p = 1 at hp
        have hp0 : L p = 0 := calc
          L p = L (p 0 • u + p 1 • v) := congrArg L (form p)
          _ = 0 := by simp [hu, hv]
        linarith
      exact finite_empty.subset fun t ht => (hu (by simpa [hv] using (h t).mp ht)).elim
    · refine (finite_singleton (-L u / L v)).subset ?_
      intro t ht
      exact mem_singleton_iff.mpr ((eq_div_iff hv).mpr (by linarith [(h t).mp ht]))
  obtain ⟨t, ht⟩ := (finite_iUnion hb).exists_notMem
  exact ⟨WithLp.toLp 2 (![1,t] : Fin 2 → ℝ), fun i j h =>
    ht (mem_iUnion.mpr ⟨(i,j), h⟩)⟩

private lemma wall_opposite {A B : Placement} {i j : Fin 3} {x : Plane}
    (ha : x ∈ openSide A i) (hb : x ∈ openSide B j)
    (hd : Disjoint (interior (region A)) (interior (region B))) :
    ∃ c : ℝ, c < 0 ∧ (bcoord B j).linear = c • (bcoord A i).linear := by
  let L := (bcoord A i).linear
  let M := (bcoord B j).linear
  let u := corners A i - leftEnd A i
  have hu : L u = 1 := derivative_corner A i
  have no (d : Plane) (hl : 0 < L d) (hm : 0 < M d) : False :=
    enters_disjoint hd (enters_side ha hl) (enters_side hb hm)
  have hneg : M u ≤ 0 := le_of_not_gt (no u (by rw [hu]; norm_num))
  have ker (d : Plane) (hl : L d = 0) : M d = 0 := by
    have nonpos (v : Plane) (hv : L v = 0) : M v ≤ 0 := by
      by_contra! hp
      let t := M v / (1 + |M u|)
      have ht : 0 < t := by positivity
      have he : t * (1 + |M u|) = M v := div_mul_cancel₀ _ (by positivity)
      have hm : 0 < M (v + t • u) := by
        rw [map_add, map_smul]
        change 0 < M v + t * M u
        nlinarith [mul_nonneg ht.le (show 0 ≤ |M u| + M u by linarith [neg_le_abs (M u)])]
      apply no (v + t • u) _ hm
      simp [hv, hu, ht]
    have hh := nonpos (-d) (by simp [hl])
    rw [map_neg] at hh
    exact le_antisymm (nonpos d hl) (by linarith)
  have he : M = M u • L := by
    ext d
    have hk := ker (d - L d • u) (by simp [hu])
    simp only [map_sub, map_smul, smul_eq_mul] at hk
    change M d = M u * L d
    linarith
  refine ⟨M u, lt_of_le_of_ne hneg ?_, he⟩
  intro hz
  have hn := derivative_corner B j
  change M _ = 1 at hn
  rw [he, hz, zero_smul, LinearMap.zero_apply] at hn
  norm_num at hn

private lemma walls_coincide {A B : Placement} {i j : Fin 3} {x : Plane}
    (ha : x ∈ openSide A i) (hb : x ∈ openSide B j)
    (hd : Disjoint (interior (region A)) (interior (region B))) :
    ∃ c : ℝ, c < 0 ∧ ∀ y, bcoord B j y = c * bcoord A i y := by
  obtain ⟨c, hc, he⟩ := wall_opposite ha hb hd
  refine ⟨c, hc, fun y => ?_⟩
  have ea := coord_ray A i x (y-x) 1
  have eb := coord_ray B j x (y-x) 1
  rw [show x + (1 : ℝ) • (y-x) = y by simp, ha.1, one_mul, zero_add] at ea
  rw [show x + (1 : ℝ) • (y-x) = y by simp, hb.1, one_mul, zero_add, he] at eb
  rw [ea, eb]
  rfl

private lemma openSide_segment (A : Placement) (i : Fin 3) :
    openSide A i = openSegment ℝ (leftEnd A i) (rightEnd A i) := by
  rw [openSide_param, openSegment_eq_image_lineMap]

private lemma endpoint_ne (A : Placement) (i : Fin 3) : leftEnd A i ≠ rightEnd A i :=
  dist_pos.mp (length_pos A i)

private def param (A : Placement) (i : Fin 3) := bcoord A (second i)

private lemma param_line (A : Placement) (i : Fin 3) (t : ℝ) :
    param A i (lineMap (leftEnd A i) (rightEnd A i) t) = t := by
  simp only [param, side_line, (ends_ne i).symm, if_false, mul_zero, if_true, mul_one, zero_add]

private lemma mem_openSide_iff {A : Placement} {i : Fin 3} {x : Plane}
    (hx : bcoord A i x = 0) : x ∈ openSide A i ↔ param A i x ∈ Ioo 0 1 := by
  rw [openSide_param]
  exact ⟨fun ⟨t, ht, he⟩ => by rwa [← he, param_line], fun h => ⟨_, h, on_wall hx⟩⟩

private def sideInterval (A B : Placement) (i j : Fin 3) : Set ℝ :=
  uIoo (param B j (leftEnd A i)) (param B j (rightEnd A i))

private lemma sideInterval_eq {A B : Placement} {i j : Fin 3}
    (h₁ : bcoord B j (leftEnd A i) = 0) (h₂ : bcoord B j (rightEnd A i) = 0) :
    sideInterval A B i j = param B j '' openSide A i := by
  rw [openSide_segment, image_openSegment, openSegment_eq_Ioo']
  · rfl
  · intro h
    exact endpoint_ne A i ((on_wall h₁).symm.trans ((congrArg
      (lineMap (leftEnd B j) (rightEnd B j)) h).trans (on_wall h₂)))

private lemma param_wall_unique {A : Placement} {i : Fin 3} {x y : Plane}
    (hx : bcoord A i x = 0) (hy : bcoord A i y = 0) (he : param A i x = param A i y) :
    x = y := by
  exact (on_wall hx).symm.trans ((congrArg
    (lineMap (leftEnd A i) (rightEnd A i)) he).trans (on_wall hy))

private lemma openSide_on_wall {A B : Placement} {i j : Fin 3}
    (h₁ : bcoord B j (leftEnd A i) = 0) (h₂ : bcoord B j (rightEnd A i) = 0)
    {x : Plane} (hx : x ∈ openSide A i) : bcoord B j x = 0 := by
  rw [openSide_param] at hx
  obtain ⟨t, _, rfl⟩ := hx
  rw [AffineMap.apply_lineMap, h₁, h₂, lineMap_apply_ring]
  ring

private lemma interval_length {A B : Placement} {i j : Fin 3}
    (h₁ : bcoord B j (leftEnd A i) = 0) (h₂ : bcoord B j (rightEnd A i) = 0) :
    length A i = volume.real (sideInterval A B i j) * length B j := by
  rw [length, ← on_wall h₁, ← on_wall h₂, dist_lineMap_lineMap]
  simp [sideInterval, param, measureReal_def, Real.dist_eq, length, abs_sub_comm]

private lemma interval_contained {a b z : ℝ} (hz : z ∈ Ioo 0 1)
    (hz' : z ∈ uIoo a b) (h₀ : (0 : ℝ) ∉ uIoo a b) (h₁ : (1 : ℝ) ∉ uIoo a b) :
    0 ≤ min a b ∧ max a b ≤ 1 := by
  change min a b < z ∧ z < max a b at hz'
  change ¬ (min a b < 0 ∧ 0 < max a b) at h₀
  change ¬ (min a b < 1 ∧ 1 < max a b) at h₁
  constructor
  · exact le_of_not_gt (fun h => h₀ ⟨h, hz.1.trans hz'.2⟩)
  · exact le_of_not_gt (fun h => h₁ ⟨hz'.1.trans hz.2, h⟩)

private lemma two_walls_no_vertex {A B C : Placement} {i j k : Fin 3} {x : Plane}
    (ha : x ∈ openSide A i) (hb : x ∈ openSide B j) (hx : x = corners C k)
    (hab : Disjoint (interior (region A)) (interior (region B)))
    (hac : Disjoint (interior (region A)) (interior (region C)))
    (hbc : Disjoint (interior (region B)) (interior (region C))) : False := by
  obtain ⟨c, hc, he⟩ := wall_opposite ha hb hab
  obtain ⟨z₀, hz₀⟩ := interior_nonempty C
  have hxC : x ∈ region C := hx ▸ corner_mem C k
  have had (z : Plane) (hz : z ∈ interior (region C)) : (bcoord A i).linear (z-x) ≤ 0 :=
    le_of_not_gt fun hp => enters_disjoint hac (enters_side ha hp) (enters_to_corner hxC z hz)
  have hbd (z : Plane) (hz : z ∈ interior (region C)) : (bcoord B j).linear (z-x) ≤ 0 :=
    le_of_not_gt fun hp => enters_disjoint hbc (enters_side hb hp) (enters_to_corner hxC z hz)
  have hz (z : Plane) (hz : z ∈ interior (region C)) : (bcoord A i).linear (z-x) = 0 := by
    have h := hbd z hz
    rw [he] at h
    change c * (bcoord A i).linear (z-x) ≤ 0 at h
    exact le_antisymm (had z hz) (nonneg_of_mul_nonpos_right h hc)
  have hevent := eventually_ray isOpen_interior hz₀ (corners A i - leftEnd A i)
  obtain ⟨t, hi, ht⟩ := (hevent.and ray_positive).exists
  have contradiction := hz _ hi
  rw [show z₀ + t • (corners A i - leftEnd A i) - x =
      (z₀ - x) + t • (corners A i - leftEnd A i) by abel,
    map_add, map_smul, hz _ hz₀, derivative_corner] at contradiction
  simp [ht.ne'] at contradiction

private lemma corner_not_openSide (A : Placement) (k i : Fin 3) :
    corners A k ∉ openSide A i := by
  intro h
  have h₁ := h.2 (first i) (first_ne i)
  have h₂ := h.2 (second i) (second_ne i)
  rw [coord_corner] at h₁ h₂
  by_cases h : first i = k
  · simp [← h, (ends_ne i).symm] at h₂
  · simp [h] at h₁

-- With a transverse direction fixed, only one corner of a triangle can
-- admit an entering ray in either orientation of that direction.
private lemma entering_corner_unique {A : Placement} {d : Plane} {i j : Fin 3}
    (hi : enters A (corners A i) d ∨ enters A (corners A i) (-d))
    (hj : enters A (corners A j) d ∨ enters A (corners A j) (-d)) : i = j := by
  have total : ∑ k, (bcoord A k).linear d = 0 := by
    have h₀ := (corners A).sum_coord_apply_eq_one (0 : Plane)
    have h₁ := (corners A).sum_coord_apply_eq_one d
    change ∑ i, bcoord A i 0 = 1 at h₀
    change ∑ i, bcoord A i d = 1 at h₁
    have h (k : Fin 3) : bcoord A k d = bcoord A k 0 + (bcoord A k).linear d := by
      simpa using coord_ray A k 0 d 1
    simp_rw [h] at h₁
    rw [Finset.sum_add_distrib, h₀] at h₁
    linarith
  have signs (k : Fin 3) (h : enters A (corners A k) d ∨ enters A (corners A k) (-d)) :
      (∀ l ≠ k, 0 < (bcoord A l).linear d) ∨ (∀ l ≠ k, (bcoord A l).linear d < 0) := by
    rcases h with h | h
    · exact Or.inl fun l hl => h.2 l (by simp [coord_corner, hl])
    · exact Or.inr fun l hl => by simpa [map_neg] using h.2 l (by simp [coord_corner, hl])
  replace hi := signs i hi
  replace hj := signs j hj
  by_contra hn
  have hk : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> decide +revert
  obtain ⟨k, hki, hkj⟩ := hk
  have allpos (h : ∀ l : Fin 3, 0 < (bcoord A l).linear d) : False := by
    rw [Fin.sum_univ_three] at total
    linarith [h 0, h 1, h 2]
  have allneg (h : ∀ l : Fin 3, (bcoord A l).linear d < 0) : False := by
    rw [Fin.sum_univ_three] at total
    linarith [h 0, h 1, h 2]
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact allpos fun l => if h : l = i then hj l (h.trans_ne hn) else hi l h
  · exact (hi k hki).not_ge (hj k hkj).le
  · exact (hj k hkj).not_ge (hi k hki).le
  · exact allneg fun l => if h : l = i then hj l (h.trans_ne hn) else hi l h

section FinitePatch

variable {ι : Type*} (A : ι → Placement)

private def split (e : ι × Fin 3) : Prop :=
  ∃ t k, corners (A t) k ∈ openSide (A e.1) e.2

private def marked (I : Finset ι) : Finset (ι × Fin 3) :=
  I ×ˢ Finset.univ

private lemma mem_marked {I : Finset ι} {e : ι × Fin 3} : e ∈ marked I ↔ e.1 ∈ I := by
  simp [marked]

variable {U : Set Plane} (hU : IsOpen U)
variable (cover : ∀ x ∈ U, ∃ i, x ∈ region (A i))
variable (disjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint (interior (region (A i))) (interior (region (A j))))
variable {I : Finset ι}
variable (inside : ∀ ⦃i⦄, i ∈ I → region (A i) ⊆ U)

-- Shoot a transverse ray out of each split side from a vertex on that side.
-- Its receiving tile determines the vertex and therefore the split side.
include hU cover disjoint inside in
private lemma split_count [Fintype ι] :
    ((marked I).filter (split A)).card ≤ Fintype.card ι := by
  classical
  obtain ⟨d, hd⟩ := generic_direction A
  have hw (d' : Plane) (h : d' = d ∨ d' = -d) (i : ι) (j : Fin 3) :
      (bcoord (A i) j).linear d' ≠ 0 := by
    rcases h with rfl | rfl
    · exact hd i j
    · simpa [map_neg] using hd i j
  have witness (e : ι × Fin 3) (he : e ∈ (marked I).filter (split A)) :
      ∃ t k, corners (A t) k ∈ openSide (A e.1) e.2 ∧
        (enters (A t) (corners (A t) k) d ∨ enters (A t) (corners (A t) k) (-d)) := by
    obtain ⟨s, l, hs⟩ := (Finset.mem_filter.mp he).2
    let x := corners (A s) l
    have hx : x ∈ U := inside (mem_marked.mp (Finset.mem_filter.mp he).1) (openSide_subset hs)
    let d' : Plane := if 0 < (bcoord (A e.1) e.2).linear d then -d else d
    have hsign : d' = d ∨ d' = -d := by
      by_cases h : 0 < (bcoord (A e.1) e.2).linear d <;> simp [d', h]
    have hn : (bcoord (A e.1) e.2).linear d' < 0 := by
      rcases lt_or_gt_of_ne (hd e.1 e.2) with hp | hp
      · simpa [d', hp.not_gt] using hp
      · simp [d', hp, map_neg]
    obtain ⟨t, ht⟩ := enters_cover A hU cover hx (hw d' hsign)
    have hte : t ≠ e.1 := by
      rintro rfl
      exact hn.not_gt (ht.2 _ hs.1)
    have hnt : x ∉ interior (region (A t)) := fun hm =>
      Set.disjoint_left.mp (disjoint_other_interior (disjoint hte.symm)) (openSide_subset hs) hm
    rcases boundary_cases ht.1 hnt with ⟨k, hk⟩ | ⟨j, hj⟩
    · refine ⟨t, k, hk ▸ hs, ?_⟩
      rcases hsign with he | he
      · exact Or.inl (hk ▸ he ▸ ht)
      · exact Or.inr (hk ▸ he ▸ ht)
    · have hse : s ≠ e.1 := fun h => by
        rw [← h] at hs
        exact corner_not_openSide _ _ _ hs
      have hst : s ≠ t := fun h => by
        rw [← h] at hj
        exact corner_not_openSide _ _ _ hj
      exact (two_walls_no_vertex hs hj rfl (disjoint hte.symm)
        (disjoint hse.symm) (disjoint hst.symm)).elim
  choose tile k hv henter using witness
  let tos : {e // e ∈ (marked I).filter (split A)} → ι :=
    fun e => tile e.val e.property
  have hinj : Function.Injective tos := by
    intro ⟨e, he⟩ ⟨f, hf⟩ h
    change tile e he = tile f hf at h
    have hvertex : corners (A (tile e he)) (k e he) =
        corners (A (tile f hf)) (k f hf) := by
      have hh := henter f hf
      rw [← h] at hh ⊢
      rw [entering_corner_unique (henter e he) hh]
    have hf' : corners (A (tile e he)) (k e he) ∈ openSide (A f.1) f.2 :=
      hvertex ▸ hv f hf
    have he' := hv e he
    apply Subtype.ext
    have hh : e.1 = f.1 := by
      by_contra hn
      have hte : tile e he ≠ e.1 := fun h => by
        rw [h] at he'
        exact corner_not_openSide _ _ _ he'
      have htf : tile e he ≠ f.1 := fun h => by
        rw [h] at hf'
        exact corner_not_openSide _ _ _ hf'
      exact two_walls_no_vertex he' hf' rfl (disjoint hn)
        (disjoint hte.symm) (disjoint htf.symm)
    apply Prod.ext hh
    by_contra hn
    have hz := he'.2 f.2 (Ne.symm hn)
    rw [hh, hf'.1] at hz
    exact lt_irrefl 0 hz
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective tos hinj

private structure Contact (e f : ι × Fin 3) : Prop where
  neighbor : e.1 ≠ f.1
  opposite : ∃ c : ℝ, c < 0 ∧ (bcoord (A e.1) e.2).linear =
    c • (bcoord (A f.1) f.2).linear
  left_wall : bcoord (A f.1) f.2 (leftEnd (A e.1) e.2) = 0
  right_wall : bcoord (A f.1) f.2 (rightEnd (A e.1) e.2) = 0
  contained : sideInterval (A e.1) (A f.1) e.2 f.2 ⊆ Ioo 0 1

-- The midpoint of an unsplit side lies inside an opposing side. In the
-- opposing side's affine parameter, the child interval is contained in (0,1).
include hU cover disjoint inside in
private lemma unsplit_contact [Finite ι]
    (different : ∀ e f : ι × Fin 3, e.1 ≠ f.1 → length (A e.1) e.2 ≠ length (A f.1) f.2)
    (e : ι × Fin 3) (he : e.1 ∈ I) (hu : ¬ split A e) :
    ∃ f : ι × Fin 3, split A f ∧ Contact A e f := by
  classical
  let x := lineMap (leftEnd (A e.1) e.2) (rightEnd (A e.1) e.2) (1/2 : ℝ)
  have hx : x ∈ openSide (A e.1) e.2 := by
    rw [openSide_param]
    exact ⟨1/2, by norm_num, rfl⟩
  obtain ⟨d, hd⟩ := generic_direction A
  let d' : Plane := if 0 < (bcoord (A e.1) e.2).linear d then -d else d
  have hn : (bcoord (A e.1) e.2).linear d' < 0 := by
    rcases lt_or_gt_of_ne (hd e.1 e.2) with h | h
    · simpa [d', h.not_gt] using h
    · simp [d', h, map_neg]
  obtain ⟨t, ht⟩ := enters_cover A hU cover (inside he (openSide_subset hx)) (d := d') (by
    intro i j
    by_cases h : 0 < (bcoord (A e.1) e.2).linear d <;> simpa [d', h, map_neg] using hd i j)
  have hte : t ≠ e.1 := fun h => by
    rw [h] at ht
    exact hn.not_gt (ht.2 _ hx.1)
  have hnt : x ∉ interior (region (A t)) := fun hm =>
    Set.disjoint_left.mp (disjoint_other_interior (disjoint hte.symm)) (openSide_subset hx) hm
  rcases boundary_cases ht.1 hnt with ⟨k, hk⟩ | ⟨j, hj⟩
  · exact (hu ⟨t, k, hk ▸ hx⟩).elim
  obtain ⟨c, hc, hw⟩ := walls_coincide hj hx (disjoint hte)
  obtain ⟨c', hc', hw'⟩ := wall_opposite hj hx (disjoint hte)
  let a := param (A t) j (leftEnd (A e.1) e.2)
  let b := param (A t) j (rightEnd (A e.1) e.2)
  have wall (y : Plane) (hy : bcoord (A e.1) e.2 y = 0) : bcoord (A t) j y = 0 := by
    have hh := hw y
    rw [hy] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hc.ne
  have hl : bcoord (A t) j (leftEnd (A e.1) e.2) = 0 :=
    wall _ (by simp [leftEnd, coord_corner, (first_ne e.2).symm])
  have hr : bcoord (A t) j (rightEnd (A e.1) e.2) = 0 :=
    wall _ (by simp [rightEnd, coord_corner, (second_ne e.2).symm])
  have hinterval : uIoo a b = param (A t) j '' openSide (A e.1) e.2 := sideInterval_eq hl hr
  have h₀ : (0 : ℝ) ∉ uIoo a b := by
    rw [hinterval]
    rintro ⟨y, hy, heq⟩
    have hL : param (A t) j (leftEnd (A t) j) = 0 := by simp [param, leftEnd, coord_corner, (ends_ne j).symm]
    have h := param_wall_unique (wall _ hy.1)
      (by simp [leftEnd, coord_corner, (first_ne j).symm]) (heq.trans hL.symm)
    exact hu ⟨t, first j, by change leftEnd (A t) j ∈ _; rwa [← h]⟩
  have h₁ : (1 : ℝ) ∉ uIoo a b := by
    rw [hinterval]
    rintro ⟨y, hy, heq⟩
    have hR : param (A t) j (rightEnd (A t) j) = 1 := by simp [param, rightEnd, coord_corner]
    have h := param_wall_unique (wall _ hy.1)
      (by simp [rightEnd, coord_corner, (second_ne j).symm]) (heq.trans hR.symm)
    exact hu ⟨t, second j, by change rightEnd (A t) j ∈ _; rwa [← h]⟩
  obtain ⟨hlo, hhi⟩ := interval_contained ((mem_openSide_iff hj.1).mp hj)
    (hinterval ▸ mem_image_of_mem _ hx) h₀ h₁
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨hlo.trans (min_le_left _ _), (le_max_left _ _).trans hhi⟩
  have hb : b ∈ Icc (0 : ℝ) 1 := ⟨hlo.trans (min_le_right _ _), (le_max_right _ _).trans hhi⟩
  refine ⟨(t,j), ?_, ⟨hte.symm, ⟨c', hc', hw'⟩, hl, hr, ?_⟩⟩
  · by_contra hn
    have hal : a ∉ Ioo (0 : ℝ) 1 := fun h =>
      hn ⟨e.1, first e.2, (mem_openSide_iff hl).mpr h⟩
    have hbl : b ∉ Ioo (0 : ℝ) 1 := fun h =>
      hn ⟨e.1, second e.2, (mem_openSide_iff hr).mpr h⟩
    have hab : a ≠ b := fun h => endpoint_ne _ _ (param_wall_unique hl hr h)
    have habs : |a-b| = 1 := by
      rcases ha.1.eq_or_lt with h | h <;> rcases hb.1.eq_or_lt with k | k
      · exact (hab (h.symm.trans k)).elim
      · have hb1 : b = 1 := le_antisymm hb.2 (le_of_not_gt (fun h => hbl ⟨k, h⟩))
        simp [← h, hb1]
      · have ha1 : a = 1 := le_antisymm ha.2 (le_of_not_gt (fun k => hal ⟨h, k⟩))
        simp [ha1, ← k]
      · exact (hab (by
          have ha1 := le_antisymm ha.2 (le_of_not_gt (fun k => hal ⟨h, k⟩))
          have hb1 := le_antisymm hb.2 (le_of_not_gt (fun h => hbl ⟨k, h⟩))
          exact ha1.trans hb1.symm)).elim
    apply different e (t,j) hte.symm
    rw [interval_length hl hr]
    change volume.real (uIoo a b) * length (A t) j = length (A t) j
    simp [measureReal_def, abs_sub_comm b a, habs]
  · intro y hy
    change min a b < y ∧ y < max a b at hy
    exact ⟨hlo.trans_lt hy.1, hy.2.trans_le hhi⟩

include disjoint in
private lemma contact_disjoint {e e' f : ι × Fin 3} (hne : e ≠ e')
    (he : Contact A e f) (he' : Contact A e' f) :
    Disjoint (sideInterval (A e.1) (A f.1) e.2 f.2)
      (sideInterval (A e'.1) (A f.1) e'.2 f.2) := by
  rw [sideInterval_eq he.left_wall he.right_wall, sideInterval_eq he'.left_wall he'.right_wall]
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  have hxy := param_wall_unique (openSide_on_wall he.left_wall he.right_wall hx)
    (openSide_on_wall he'.left_wall he'.right_wall hy) hyx.symm
  subst y
  by_cases h : e.1 = e'.1
  · have hh : e.2 ≠ e'.2 := fun heq => hne (Prod.ext h heq)
    have hc := hx.2 e'.2 hh.symm
    rw [h, hy.1] at hc
    exact lt_irrefl 0 hc
  · let d := leftEnd (A f.1) f.2 - corners (A f.1) f.2
    have hd : (bcoord (A f.1) f.2).linear d = -1 := by
      unfold d
      rw [← neg_sub, map_neg, derivative_corner]
    obtain ⟨c, hc, hc'⟩ := he.opposite
    obtain ⟨c', hd', hd''⟩ := he'.opposite
    refine enters_disjoint (disjoint h) (enters_side (d := d) hx ?_) (enters_side hy ?_)
    · rw [hc', LinearMap.smul_apply, smul_eq_mul, hd]
      linarith
    · rw [hd'', LinearMap.smul_apply, smul_eq_mul, hd]
      linarith

include disjoint in
private lemma contact_packing (F : Finset (ι × Fin 3)) (f : ι × Fin 3)
    (h : ∀ e ∈ F, Contact A e f) :
    ∑ e ∈ F, length (A e.1) e.2 ≤ length (A f.1) f.2 := by
  classical
  let J (e : ι × Fin 3) := sideInterval (A e.1) (A f.1) e.2 f.2
  have hJ : ∀ e ∈ F, J e ⊆ Ioo 0 1 := fun e he => (h e he).contained
  have hU' : (⋃ e ∈ F, J e) ⊆ Ioo 0 1 := iUnion₂_subset hJ
  have hfin : volume (Ioo (0 : ℝ) 1) ≠ ∞ := by simp
  have hvol : ∑ e ∈ F, volume.real (J e) ≤ 1 := by
    rw [← measureReal_biUnion_finset
      (fun e he e' he' hn => contact_disjoint A disjoint hn (h e he) (h e' he'))
      (fun _ _ => measurableSet_Ioo)
      (fun e he => ne_top_of_le_ne_top hfin (measure_mono (hJ e he)))]
    simpa using measureReal_mono hU' hfin
  calc
    ∑ e ∈ F, length (A e.1) e.2 =
        (∑ e ∈ F, volume.real (J e)) * length (A f.1) f.2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun e he => interval_length (h e he).left_wall (h e he).right_wall
    _ ≤ length (A f.1) f.2 := by
      simpa using mul_le_mul_of_nonneg_right hvol (length_pos _ _).le

include hU cover disjoint inside in
private lemma unsplit_packing [Fintype ι]
    (different : ∀ e f : ι × Fin 3, e.1 ≠ f.1 → length (A e.1) e.2 ≠ length (A f.1) f.2) :
    ∑ e ∈ (marked I).filter (fun e => ¬ split A e), length (A e.1) e.2 ≤
      ∑ f ∈ Finset.univ.filter (split A), length (A f.1) f.2 := by
  classical
  let S := Finset.univ.filter (split A)
  let F := (marked I).filter (fun e => ¬ split A e)
  have hp (e) (he : e ∈ F) : ∃ f, f ∈ S ∧ Contact A e f := by
    obtain ⟨f, hf, h⟩ := unsplit_contact A hU cover disjoint inside different e
      (mem_marked.mp (Finset.mem_filter.mp he).1) (Finset.mem_filter.mp he).2
    exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, h⟩
  let f (e : ι × Fin 3) := if h : e ∈ F then (hp e h).choose else e
  have hf (e) (he : e ∈ F) : f e ∈ S ∧ Contact A e (f e) := by
    simpa only [f, dif_pos he] using (hp e he).choose_spec
  calc
    ∑ e ∈ F, length (A e.1) e.2 =
        ∑ s ∈ S, ∑ e ∈ F.filter (fun e => f e = s), length (A e.1) e.2 := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun e he => (hf e he).1) (fun e => length (A e.1) e.2)
    _ ≤ ∑ s ∈ S, length (A s.1) s.2 := by
      refine Finset.sum_le_sum fun s _ => contact_packing A disjoint _ _ ?_
      intro e he
      obtain ⟨he, hfe⟩ := Finset.mem_filter.mp he
      exact hfe ▸ (hf e he).2

end FinitePatch

-- Congruence of the ellipses gives an orthogonal change of coordinates on
-- the source plane and preserves distances after the reference affine map.
private lemma ellipse_change {A B : Placement} (h : Congruent (outer A) (outer B)) :
    ∃ Q : Plane ≃ₗᵢ[ℝ] Plane, ∀ v, ‖B.linear v‖ = ‖A.linear (Q v)‖ := by
  obtain ⟨f, hf⟩ := h
  let F : Placement := f.symm.toRealAffineIsometryEquiv.toAffineEquiv
  let C := (B.trans F).trans A.symm
  have hc (z : Plane) : A (C z) = f.symm (B z) := by simp [C, F]
  have hC : C '' sphere (0 : Plane) 1 = sphere 0 1 := by
    apply Set.image_injective.mpr A.injective
    calc
      A '' (C '' sphere (0 : Plane) 1) = f.symm '' outer B := by
        simp only [outer, image_image, hc]
      _ = outer A := by rw [← hf]; exact f.toEquiv.symm_image_image _
  obtain ⟨hc₁, hc₂⟩ := sphere_linear C hC
  let Q : Plane ≃ₗᵢ[ℝ] Plane := { C.linear with norm_map' := hc₂ }
  refine ⟨Q, fun v => ?_⟩
  have hQ (v : Plane) : A (Q v) = f.symm (B v) := by
    change A (C.linear v) = _
    rw [← hc₁]
    exact hc v
  simpa [affine_dist] using (show dist (B v) (B 0) = dist (A (Q v)) (A (Q 0)) by
    rw [hQ, hQ, f.symm.dist_eq])

private def edge (i : Fin 3) : Plane := vertex (first i) - vertex (second i)

private lemma length_linear (A : Placement) (i : Fin 3) :
    length A i = ‖A.linear (edge i)‖ := affine_dist A _ _

private lemma reference_frame (x : Plane) :
    ∑ i, ⟪edge i, x⟫ ^ 2 = (9/2) * ‖x‖ ^ 2 := by
  rw [Fin.sum_univ_three, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    conj_trivial]
  change (x 0 * (-(1/2) - -(1/2)) + x 1 * (Real.sqrt 3 / 2 - -(Real.sqrt 3 / 2)))^2 +
      (x 0 * (-(1/2) - 1) + x 1 * (-(Real.sqrt 3 / 2) - 0))^2 +
      (x 0 * (1 - -(1/2)) + x 1 * (0 - Real.sqrt 3 / 2))^2 =
    (9/2) * (x 0 ^ 2 + x 1 ^ 2)
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  linear_combination (3/2 * x 1 ^ 2) * hs

private def energy (A : Placement) := ∑ i, length A i ^ 2

private lemma energy_eq {A B : Placement} (h : Congruent (outer A) (outer B)) :
    energy B = energy A := by
  obtain ⟨Q, hQ⟩ := ellipse_change h
  let D := A.linear.toLinearMap
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have formula (Q' : Plane ≃ₗᵢ[ℝ] Plane) : ∑ i, ‖D (Q' (edge i))‖ ^ 2 =
      ∑ j, (9/2) * ‖D.adjoint (b j)‖ ^ 2 := by
    calc
      _ = ∑ i : Fin 3, ∑ j : Fin 2, ⟪D (Q' (edge i)), b j⟫ ^ 2 :=
        Finset.sum_congr rfl fun i _ => (b.sum_sq_inner_left _).symm
      _ = ∑ j : Fin 2, ∑ i : Fin 3, ⟪D (Q' (edge i)), b j⟫ ^ 2 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        simp_rw [← LinearMap.adjoint_inner_right, Q'.inner_map_eq_flip, reference_frame, Q'.symm.norm_map]
  simp only [energy, length_linear, hQ]
  change (∑ i, ‖D (Q (edge i))‖ ^ 2) = ∑ i, ‖D ((LinearIsometryEquiv.refl ℝ Plane) (edge i))‖ ^ 2
  rw [formula Q, formula (LinearIsometryEquiv.refl ℝ Plane)]

private lemma norm_bounds (A₀ : Placement) :
    ∃ M N : ℝ, 0 < M ∧ 0 < N ∧ ∀ A, Congruent (outer A₀) (outer A) →
      ‖A.linear.toLinearMap.toContinuousLinearMap‖ ≤ M ∧
      ∀ v, ‖v‖ ≤ N * ‖A.linear v‖ := by
  let D := A₀.linear.toLinearMap.toContinuousLinearMap
  let B := A₀.linear.symm.toLinearMap.toContinuousLinearMap
  refine ⟨‖D‖+1, ‖B‖+1, by positivity, by positivity, ?_⟩
  intro A h
  obtain ⟨Q, hQ⟩ := ellipse_change h
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖A.linear v‖ ≤ _
    rw [hQ]
    exact (D.le_opNorm (Q v)).trans (by rw [Q.norm_map]; gcongr; linarith)
  · intro v
    have hc := B.le_opNorm (D (Q v))
    change ‖A₀.linear.symm (A₀.linear (Q v))‖ ≤ ‖B‖ * ‖A₀.linear (Q v)‖ at hc
    rw [A₀.linear.symm_apply_apply, Q.norm_map, ← hQ] at hc
    exact hc.trans (by gcongr; linarith)

private lemma norm_vertex (i : Fin 3) : ‖vertex i‖ = 1 := by
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  fin_cases i <;> simp [vertex, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] <;> nlinarith

private lemma reference_inball : ∃ r : ℝ, 0 < r ∧
    ball (0 : Plane) r ⊆ interior (region (AffineEquiv.refl ℝ Plane)) := by
  have hsum : vertex 0 + vertex 1 + vertex 2 = 0 := by
    ext i
    fin_cases i
    · change (1 : ℝ) - 1/2 - 1/2 = 0
      norm_num
    · change (0 : ℝ) + Real.sqrt 3 / 2 - Real.sqrt 3 / 2 = 0
      ring
  have he : Finset.univ.centroid ℝ (corners (AffineEquiv.refl ℝ Plane)) = 0 := by
    rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ (Finset.univ : Finset (Fin 3))
        Finset.univ_nonempty)]
    simp only [Finset.centroidWeights_apply]
    rw [← Finset.smul_sum, Fin.sum_univ_three]
    change (3 : ℝ)⁻¹ • (vertex 0 + vertex 1 + vertex 2) = 0
    simp [hsum]
  have hi := (corners (AffineEquiv.refl ℝ Plane)).centroid_mem_interior_convexHull
  rw [← region_hull, he] at hi
  exact Metric.isOpen_iff.mp isOpen_interior 0 hi

private lemma ball_block {A : Placement} {M N r : ℝ} (hN : 0 < N)
    (hM : ‖A.linear.toLinearMap.toContinuousLinearMap‖ ≤ M)
    (hL : ∀ v, ‖v‖ ≤ N * ‖A.linear v‖)
    (hin : ball (0 : Plane) r ⊆ interior (region (AffineEquiv.refl ℝ Plane))) :
    region A ⊆ closedBall (A 0) M ∧ ball (A 0) (r/N) ⊆ interior (region A) := by
  constructor
  · have hv : range vertex ⊆ closedBall (0 : Plane) 1 := by
      rintro y ⟨i, rfl⟩
      simp [mem_closedBall, dist_zero_right, norm_vertex]
    rintro _ ⟨x, hx, rfl⟩
    have hx' := (convexHull_min hv (convex_closedBall (0 : Plane) 1)) (reference_eq_range ▸ hx)
    rw [mem_closedBall, dist_zero_right] at hx'
    rw [mem_closedBall, affine_dist, sub_zero]
    have hd := A.linear.toLinearMap.toContinuousLinearMap.le_opNorm x
    exact hd.trans (mul_le_of_le_one_right (norm_nonneg _) hx' |>.trans hM)
  · let V := A '' interior (region (AffineEquiv.refl ℝ Plane))
    have ha : IsOpenMap A := by
      change IsOpenMap A.toAffineMap
      exact AffineMap.isOpenMap_linear_iff.mp
        (A.linear.toLinearMap.isOpenMap_of_finiteDimensional A.linear.surjective)
    have hV : IsOpen V := ha _ isOpen_interior
    have hsub : V ⊆ region A := by
      refine Set.image_mono ?_
      simpa [region] using (interior_subset :
        interior (region (AffineEquiv.refl ℝ Plane)) ⊆ region (AffineEquiv.refl ℝ Plane))
    have hv : V ⊆ interior (region A) := interior_maximal hsub hV
    intro y hy
    apply hv
    refine ⟨A.symm y, hin ?_, A.apply_symm_apply y⟩
    rw [mem_ball] at hy ⊢
    rw [dist_zero_right]
    have h := hL (A.symm y)
    have hy' : N * ‖A.linear (A.symm y)‖ < r := by
      rw [mul_comm, ← lt_div_iff₀ hN, ← sub_zero (A.symm y), ← affine_dist, A.apply_symm_apply]
      exact hy
    exact h.trans_lt hy'

private def gap (A : Placement) (i : Fin 3) :=
  length A (first i) + length A (second i) - length A i

private def linearGap (L : Plane →L[ℝ] Plane) (i : Fin 3) :=
  ‖L (edge (first i))‖ + ‖L (edge (second i))‖ - ‖L (edge i)‖

private lemma linearGap_pos (L : Plane →L[ℝ] Plane) (hL : Function.Injective L) (i : Fin 3) :
    0 < linearGap L i := by
  have h (i : Fin 3) : ‖L (edge i)‖ = dist (L (vertex (first i))) (L (vertex (second i))) := by
    simp [edge, dist_eq_norm, map_sub]
  have strict : dist (L (vertex (first i))) (L (vertex (second i))) <
      dist (L (vertex (first i))) (L (vertex i)) + dist (L (vertex i)) (L (vertex (second i))) := by
    rw [dist_lt_dist_add_dist_iff]
    intro hbetween
    have hm : L (vertex i) ∈ segment ℝ (L (vertex (first i))) (L (vertex (second i))) :=
      mem_segment_iff_wbtw.mpr hbetween
    have hh := image_segment ℝ L.toLinearMap.toAffineMap (vertex (first i)) (vertex (second i))
    change L '' segment ℝ (vertex (first i)) (vertex (second i)) =
      segment ℝ (L (vertex (first i))) (L (vertex (second i))) at hh
    rw [← hh] at hm
    obtain ⟨x, hx, he⟩ := hm
    have ex : x = vertex i := hL he
    subst x
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, _, he⟩ := hx
    let A : Placement := AffineEquiv.refl ℝ Plane
    change lineMap (leftEnd A i) (rightEnd A i) t = corners A i at he
    have hc := congrArg (fun y => bcoord A i y) he
    rw [side_line, coord_corner] at hc
    simp [(first_ne i).symm, (second_ne i).symm] at hc
  apply sub_pos.mpr
  simp_rw [h]
  all_goals
    have h₁ : first (first i) = second i := by fin_cases i <;> decide
    have h₂ : second (first i) = i := by fin_cases i <;> decide
    have h₃ : first (second i) = i := by fin_cases i <;> decide
    have h₄ : second (second i) = first i := by fin_cases i <;> decide
    rw [h₁, h₂, h₃, h₄, dist_comm (L (vertex (second i))),
      dist_comm (L (vertex i)) (L (vertex (first i))), add_comm]
    exact strict

-- A compact family of uniformly invertible linear maps gives a uniform
-- positive gap in the strict triangle inequalities.
private lemma uniform_gap (A₀ : Placement) {M N : ℝ}
    (h : ∀ A, Congruent (outer A₀) (outer A) →
      ‖A.linear.toLinearMap.toContinuousLinearMap‖ ≤ M ∧
      ∀ v, ‖v‖ ≤ N * ‖A.linear v‖) :
    ∃ η : ℝ, 0 < η ∧ ∀ A, Congruent (outer A₀) (outer A) → ∀ i, η ≤ gap A i := by
  let K : Set (Plane →L[ℝ] Plane) :=
    closedBall 0 M ∩ ⋂ v : Plane, {L | ‖v‖ ≤ N * ‖L v‖}
  have hc : IsCompact K := (isCompact_closedBall (0 : Plane →L[ℝ] Plane) M).inter_right (isClosed_iInter fun v =>
    isClosed_le continuous_const (by fun_prop))
  have hk (A) (ha : Congruent (outer A₀) (outer A)) :
      A.linear.toLinearMap.toContinuousLinearMap ∈ K :=
    ⟨by simpa [mem_closedBall] using (h A ha).1, mem_iInter.mpr (h A ha).2⟩
  have he : K.Nonempty := ⟨_, hk A₀ ⟨IsometryEquiv.refl _, image_id _⟩⟩
  have each (i : Fin 3) : ∃ η : ℝ, 0 < η ∧ ∀ A, Congruent (outer A₀) (outer A) → η ≤ gap A i := by
    have hcont : Continuous (fun L => linearGap L i) := by unfold linearGap; fun_prop
    obtain ⟨L, hL, hm⟩ := hc.exists_isMinOn he hcont.continuousOn
    have hinj : Function.Injective L := by
      intro x y hxy
      have hz := mem_iInter.mp hL.2 (x-y)
      change ‖x-y‖ ≤ N * ‖L (x-y)‖ at hz
      simp [map_sub, hxy] at hz
      exact sub_eq_zero.mp hz
    exact ⟨_, linearGap_pos L hinj i, fun A ha => by
      have hmin : linearGap L i ≤ linearGap (A.linear.toLinearMap.toContinuousLinearMap) i :=
        hm (hk A ha)
      simpa only [linearGap, gap, length_linear, LinearMap.coe_toContinuousLinearMap',
        LinearEquiv.coe_coe] using hmin⟩
  choose η hp hm using each
  refine ⟨min (η 0) (min (η 1) (η 2)), lt_min (hp 0) (lt_min (hp 1) (hp 2)), ?_⟩
  intro A hA i
  apply le_trans _ (hm i A hA)
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

private lemma perimeter_lower {x y z η : ℝ} (hη : 0 < η) (hx : η ≤ x) (hy : η ≤ y)
    (hz : η ≤ z) (hxy : η ≤ x+y-z) (hxz : η ≤ x+z-y) (hyz : η ≤ y+z-x) :
    η^2 ≤ (x+y+z)^2 - 2*(x^2+y^2+z^2) := by
  have max_case (a b c : ℝ) (ha : η ≤ a) (hb : η ≤ b) (hc : η ≤ a+b-c)
      (hac : a ≤ c) (hbc : b ≤ c) :
      η^2 ≤ (a+b+c)^2 - 2*(a^2+b^2+c^2) := by
    have hd : 0 ≤ a+b-c := hη.le.trans hc
    have hs : (a+b-c)^2 ≤ a*b := by
      rw [pow_two]
      exact mul_le_mul (by linarith) (by linarith) hd (hη.le.trans ha)
    have hp : η^2 ≤ a*b := by
      rw [pow_two]
      exact mul_le_mul ha hb hη.le (hη.le.trans ha)
    nlinarith
  by_cases hxz' : x ≤ z
  · by_cases hyz' : y ≤ z
    · exact max_case x y z hx hy hxy hxz' hyz'
    · linarith [max_case x z y hx hz hxz (hxz'.trans (le_of_not_ge hyz')) (le_of_not_ge hyz')]
  · by_cases hyx' : y ≤ x
    · linarith [max_case y z x hy hz hyz hyx' (le_of_not_ge hxz')]
    · linarith [max_case x z y hx hz hxz (le_of_not_ge hyx')
        ((le_of_not_ge hxz').trans (le_of_not_ge hyx'))]

private def credit (μ : ℝ) (p : Prop) [Decidable p] (l : ℝ) : ℝ :=
  if p then μ-l else l

-- Each split side contributes μ minus its length. Summing the three
-- contributions always exceeds μ by a uniform amount.
private lemma uniform_credit {η K L : ℝ} (hη : 0 < η) (hK : 0 < K) (hL : 0 < L) :
    ∃ μ δ : ℝ, 0 < μ ∧ 0 < δ ∧ ∀ (l : Fin 3 → ℝ) (s : Fin 3 → Prop),
      (∀ i, l i ≤ L) → (∀ i, η ≤ l (first i) + l (second i) - l i) →
      (∑ i, l i ^ 2) = K → δ + μ ≤ ∑ i, credit μ (s i) (l i) := by
  let μ := Real.sqrt (2*K)
  have hμ : 0 < μ := Real.sqrt_pos.mpr (by positivity)
  have hμsq : μ^2 = 2*K := Real.sq_sqrt (by positivity)
  let D := 3*L + 2*μ
  have hD : 0 < D := by positivity
  let δ := min η (min (η^2/D) (K/D))
  have hδη : δ ≤ η := min_le_left _ _
  have hδ₀ : δ * D ≤ η^2 := (le_div_iff₀ hD).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₃ : δ * D ≤ K := (le_div_iff₀ hD).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  have hδ : 0 < δ := lt_min hη (lt_min (by positivity) (by positivity))
  refine ⟨μ, δ, hμ, hδ, fun l s hL' hg he => ?_⟩
  rw [Fin.sum_univ_three] at he ⊢
  let x := l 0
  let y := l 1
  let z := l 2
  change x^2 + y^2 + z^2 = K at he
  have g₀ : η ≤ y+z-x := hg 0
  have g₁ : η ≤ z+x-y := hg 1
  have g₂ : η ≤ x+y-z := hg 2
  have hx : η ≤ x := by linarith
  have hy : η ≤ y := by linarith
  have hz : η ≤ z := by linarith
  have hP : x+y+z ≤ 3*L := by linarith [hL' 0, hL' 1, hL' 2]
  have hP₀ : 0 ≤ x+y+z := by linarith
  have two (a b : ℝ) (hh : a^2+b^2 ≤ K) : a+b ≤ μ := by
    by_contra! hn
    have hf : 0 < (a+b-μ)*(a+b+μ) := mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg (a-b)]
  have two₀ : x+y ≤ μ := two _ _ (by nlinarith [sq_nonneg z])
  have two₁ : x+z ≤ μ := two _ _ (by nlinarith [sq_nonneg y])
  have two₂ : y+z ≤ μ := two _ _ (by nlinarith [sq_nonneg x])
  have zero_case : δ + μ ≤ x+y+z := by
    have lower := perimeter_lower hη hx hy hz g₂ (by linarith) g₀
    have hh : δ * (x+y+z+μ) ≤ η^2 :=
      (mul_le_mul_of_nonneg_left (show x+y+z+μ ≤ D by dsimp [D]; linarith) hδ.le).trans hδ₀
    by_contra! hn
    have hp : 0 < (δ+μ-(x+y+z)) * (x+y+z+μ) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  have three_case : δ + (x+y+z) ≤ 2*μ := by
    have hh : δ * (2*μ+x+y+z) ≤ K :=
      (mul_le_mul_of_nonneg_left (show 2*μ+x+y+z ≤ D by dsimp [D]; linarith) hδ.le).trans hδ₃
    by_contra! hn
    have hp : 0 < (δ+(x+y+z)-2*μ)*(2*μ+x+y+z) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (z-x)]
  change δ + μ ≤ credit μ (s 0) x + credit μ (s 1) y + credit μ (s 2) z
  by_cases h₀ : s 0 <;> by_cases h₁ : s 1 <;> by_cases h₂ : s 2 <;>
    simp only [credit, h₀, h₁, h₂, if_true, if_false] <;> linarith

private lemma length_le {A : Placement} {M : ℝ}
    (hA : region A ⊆ closedBall (A 0) M) (i : Fin 3) : length A i ≤ 2*M := by
  have hl := mem_closedBall.mp (hA (corner_mem A (first i)))
  have hr := mem_closedBall.mp (hA (corner_mem A (second i)))
  have hd := dist_triangle (leftEnd A i) (A 0) (rightEnd A i)
  rw [dist_comm (A 0)] at hd
  change dist (leftEnd A i) (A 0) ≤ M at hl
  change dist (rightEnd A i) (A 0) ≤ M at hr
  unfold length
  linarith

section WeightedPatch

variable {ι : Type*} [Fintype ι] (A : ι → Placement)
variable {U : Set Plane} (hU : IsOpen U)
variable (cover : ∀ x ∈ U, ∃ i, x ∈ region (A i))
variable (disjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint (interior (region (A i))) (interior (region (A j))))
variable (I : Finset ι) (inside : ∀ ⦃i⦄, i ∈ I → region (A i) ⊆ U)
variable (different : ∀ e f : ι × Fin 3, e.1 ≠ f.1 → length (A e.1) e.2 ≠ length (A f.1) f.2)

include hU cover disjoint inside different in
private lemma patch_inequality {L μ δ : ℝ} (hμ : 0 ≤ μ)
    (hL : ∀ e : ι × Fin 3, length (A e.1) e.2 ≤ L)
    (hcredit : ∀ t, δ + μ ≤ ∑ i, credit μ (split A (t,i)) (length (A t) i)) :
    δ * I.card ≤ (3*L+μ) * ((Finset.univ : Finset ι) \ I).card := by
  let Z (e : ι × Fin 3) := length (A e.1) e.2
  let SI := (marked I).filter (split A)
  let UI := (marked I).filter (fun e => ¬ split A e)
  let B := (Finset.univ : Finset ι) \ I
  let SB := (marked B).filter (split A)
  let SA := Finset.univ.filter (split A)
  have hsi := split_count A hU cover disjoint inside
  have hpack : ∑ e ∈ UI, Z e ≤ ∑ e ∈ SA, Z e :=
    unsplit_packing A hU cover disjoint inside different
  have hsplit : SI ∪ SB = SA := by
    ext e
    by_cases h : e.1 ∈ I <;> simp [SI, SB, SA, B, mem_marked, h]
  have hdisjoint : Disjoint SI SB := by
    refine Finset.disjoint_left.mpr fun e he hf => ?_
    have hi := mem_marked.mp (Finset.mem_filter.mp he).1
    have hb := mem_marked.mp (Finset.mem_filter.mp hf).1
    exact (Finset.mem_sdiff.mp hb).2 hi
  have hsum : ∑ e ∈ SA, Z e = (∑ e ∈ SI, Z e) + ∑ e ∈ SB, Z e := by
    rw [← hsplit, Finset.sum_union hdisjoint]
  have hboundary : ∑ e ∈ SB, Z e ≤ 3*L*B.card := by
    calc
      _ ≤ ∑ e ∈ marked B, Z e := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun e _ _ => (length_pos _ e.2).le)
      _ ≤ ∑ _e ∈ marked B, L := Finset.sum_le_sum (fun e _ => hL e)
      _ = _ := by simp [marked, Finset.card_product]; ring
  have htotal : (δ+μ) * I.card ≤ ∑ e ∈ marked I, credit μ (split A e) (Z e) := by
    rw [marked, Finset.sum_product]
    calc
      _ = ∑ _t ∈ I, (δ+μ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun t _ => hcredit t)
  have hcredit_sum : ∑ e ∈ marked I, credit μ (split A e) (Z e) =
      μ * SI.card - (∑ e ∈ SI, Z e) + ∑ e ∈ UI, Z e := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := marked I) (p := split A)]
    have hs : ∑ e ∈ SI, credit μ (split A e) (Z e) = ∑ e ∈ SI, (μ - Z e) :=
      Finset.sum_congr rfl fun e he => if_pos (Finset.mem_filter.mp he).2
    have hu : ∑ e ∈ UI, credit μ (split A e) (Z e) = ∑ e ∈ UI, Z e :=
      Finset.sum_congr rfl fun e he => if_neg (Finset.mem_filter.mp he).2
    change (∑ e ∈ SI, _) + (∑ e ∈ UI, _) = _
    rw [hs, hu, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (SI.card : ℝ)]
  have hcard : Fintype.card ι = B.card + I.card := by
    simpa [B] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I) |>.symm
  have hcard' : (SI.card : ℝ) ≤ (B.card : ℝ) + I.card := by
    exact_mod_cast hcard ▸ hsi
  have hmul := mul_le_mul_of_nonneg_left hcard' hμ
  rw [hcredit_sum] at htotal
  rw [hsum] at hpack
  linarith

end WeightedPatch

private lemma ball_area (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = r^2 * Real.pi := by
  simp [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal Real.pi_nonneg]

private lemma closedBall_area (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = r^2 * Real.pi := by
  simp [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal Real.pi_nonneg]

private lemma ball_volume_finite (x : Plane) (r : ℝ) : volume (ball x r) ≠ ∞ := by
  simp [EuclideanSpace.volume_ball_fin_two, ENNReal.mul_ne_top]

private lemma closedBall_volume_finite (x : Plane) (r : ℝ) :
    volume (closedBall x r) ≠ ∞ := by
  simp [EuclideanSpace.volume_closedBall_fin_two, ENNReal.mul_ne_top]

-- Enclosing disks cover the inner disk. Disjoint inscribed disks of the
-- boundary tiles fit in an annulus of fixed width.
private lemma patch_lower {ι : Type*} (I : Finset ι) (C : ι → Plane) {R M : ℝ}
    (hR : 0 ≤ R-3*M) (hM : 0 ≤ M)
    (cover : ball (0 : Plane) (R-3*M) ⊆ ⋃ t ∈ I, closedBall (C t) M) :
    (R-3*M)^2 ≤ I.card * M^2 := by
  have hfin : volume (⋃ t ∈ I, closedBall (C t) M) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun _ _ => closedBall_volume_finite _ _)
      (measure_biUnion_finset_le I _)
  have h := (measureReal_mono cover hfin).trans (measureReal_biUnion_finset_le I _)
  rw [ball_area 0 hR] at h
  simp_rw [closedBall_area _ hM, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h
  exact le_of_mul_le_mul_right h Real.pi_pos

private lemma patch_upper {ι : Type*} (B : Finset ι) (C : ι → Plane) {R M ρ : ℝ}
    (hR : 0 ≤ R-3*M) (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (hdisjoint : (↑B : Set ι).PairwiseDisjoint (fun t => ball (C t) ρ))
    (contain : (⋃ t ∈ B, ball (C t) ρ) ⊆ ball (0 : Plane) (R+2*M) \
      ball (0 : Plane) (R-3*M)) :
    B.card * ρ^2 ≤ 10*M*R := by
  have hfin : volume (ball (0 : Plane) (R+2*M) \ ball 0 (R-3*M)) ≠ ∞ :=
    measure_ne_top_of_subset sdiff_subset (ball_volume_finite _ _)
  have h := measureReal_mono contain hfin
  rw [measureReal_biUnion_finset hdisjoint (fun _ _ => measurableSet_ball)
      (fun _ _ => ball_volume_finite _ _),
    measureReal_sdiff (ball_subset_ball (by linarith)) measurableSet_ball (ball_volume_finite _ _),
    ball_area 0 (show 0 ≤ R+2*M by linarith), ball_area 0 hR] at h
  simp_rw [ball_area _ hρ, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← sub_mul] at h
  have hb := le_of_mul_le_mul_right h Real.pi_pos
  nlinarith

private lemma congruent_same {E : Region} {A B : Placement}
    (ha : Congruent (outer A) E) (hb : Congruent (outer B) E) :
    Congruent (outer A) (outer B) := by
  obtain ⟨f, hf⟩ := ha
  obtain ⟨g, hg⟩ := hb
  refine ⟨f.trans g.symm, ?_⟩
  change (g.symm ∘ f) '' outer A = _
  rw [Set.image_comp, hf, ← hg]
  exact g.toEquiv.symm_image_image _

private lemma exists_repeat : OMA.R_mo_425944_R1.H2 := by
  classical
  intro E tiles tiling compatible
  by_contra norepeat
  choose P hP hE using fun t : tiles => compatible t.1 t.2
  obtain ⟨T₀, hT₀, _⟩ := tiling.1 0
  let P₀ := P ⟨T₀,hT₀⟩
  have hc (t : tiles) : Congruent (outer P₀) (outer (P t)) :=
    congruent_same (hE ⟨T₀,hT₀⟩) (hE t)
  obtain ⟨M, N, hM, hN, hn⟩ := norm_bounds P₀
  obtain ⟨r, hr, hri⟩ := reference_inball
  let ρ := min M (r/N)
  have hρ : 0 < ρ := lt_min hM (div_pos hr hN)
  have hρM : ρ ≤ M := min_le_left _ _
  let C (t : tiles) := P t 0
  have bounds (t : tiles) :
      region (P t) ⊆ closedBall (C t) M ∧ ball (C t) ρ ⊆ interior (region (P t)) := by
    obtain ⟨hout, hin⟩ := ball_block hN (hn _ (hc t)).1 (hn _ (hc t)).2 hri
    exact ⟨hout, (ball_subset_ball (min_le_right _ _)).trans hin⟩
  have center_mem (t : tiles) : C t ∈ (t : Region) := by
    rw [← hP]
    exact interior_subset ((bounds t).2 (mem_ball_self hρ))
  obtain ⟨η, hη, hgap⟩ := uniform_gap P₀ hn
  let K := energy P₀
  have hK : 0 < K := by
    unfold K energy
    rw [Fin.sum_univ_three]
    have h := length_pos P₀ 0
    positivity
  obtain ⟨μ, δ, hμ, hδ, hcredit⟩ := uniform_credit hη hK (show 0 < 2*M by positivity)
  let R := 6*M + (40 * M^3 * (6*M+μ))/(δ*ρ^2) + 1
  have hR : 6*M ≤ R := by
    have : 0 ≤ (40 * M^3 * (6*M+μ))/(δ*ρ^2) := by positivity
    dsimp [R]
    linarith
  let patch : Set tiles := {t | ‖C t‖ ≤ R+M}
  have hfinite : patch.Finite := by
    refine ((tiling.2.1 (R+M)).subset ?_).of_finite_image Subtype.val_injective.injOn
    rintro T ⟨t, ht, rfl⟩
    change ‖C t‖ ≤ R+M at ht
    exact ⟨t.2, ⟨C t, center_mem t, by simpa [mem_closedBall, dist_zero_right] using ht⟩⟩
  let ι := patch
  let _ : Fintype ι := hfinite.fintype
  let _ : DecidableEq ι := fun a b => Classical.propDecidable (a = b)
  let A (t : ι) := P t.val
  let I : Finset ι := Finset.univ.filter fun t => ‖C t.val‖ ≤ R-2*M
  let B : Finset ι := Finset.univ \ I
  have hincluded (t : ι) : t ∈ I ↔ ‖C t.val‖ ≤ R-2*M := by simp [I]
  have hcover (x : Plane) (hx : x ∈ ball (0 : Plane) R) : ∃ t : ι, x ∈ region (A t) := by
    obtain ⟨T, hT, hxT⟩ := tiling.1 x
    let t : tiles := ⟨T,hT⟩
    have hx' : x ∈ region (P t) := (hP t).symm ▸ hxT
    have hc' := mem_closedBall.mp ((bounds t).1 hx')
    have hd := dist_triangle (C t) x (0 : Plane)
    rw [dist_comm (C t) x, dist_zero_right, dist_zero_right] at hd
    have hxnorm : ‖x‖ < R := by simpa [mem_ball, dist_zero_right] using hx
    have ht : t ∈ patch := by change ‖C t‖ ≤ R+M; linarith
    exact ⟨⟨t, ht⟩, hx'⟩
  have hinside ⦃t : ι⦄ (ht : t ∈ I) : region (A t) ⊆ ball (0 : Plane) R := by
    intro x hx
    have hcx := mem_closedBall.mp ((bounds t.val).1 hx)
    have hd := dist_triangle x (C t.val) (0 : Plane)
    have htc := hincluded t |>.mp ht
    rw [dist_zero_right, dist_zero_right] at hd
    rw [mem_ball, dist_zero_right]
    linarith
  have hdis ⦃t u : ι⦄ (hne : t ≠ u) :
      Disjoint (interior (region (A t))) (interior (region (A u))) := by
    change Disjoint (interior (region (P t.val))) (interior (region (P u.val)))
    rw [hP, hP]
    exact tiling.2.2 _ t.val.2 _ u.val.2 (fun h => hne (Subtype.ext (Subtype.ext h)))
  have hdifferent (e f : ι × Fin 3) (hne : e.1 ≠ f.1) :
      length (A e.1) e.2 ≠ length (A f.1) f.2 := by
    intro h
    apply norepeat
    have hne' : region (A e.1) ≠ region (A f.1) := by
      change region (P e.1.val) ≠ region (P f.1.val)
      rw [hP, hP]
      exact fun he => hne (Subtype.ext (Subtype.ext he))
    refine ⟨A e.1, A f.1, ?_, ?_, hne', hE e.1.val, hE f.1.val, ?_⟩
    · change region (P e.1.val) ∈ tiles
      rw [hP]
      exact e.1.val.2
    · change region (P f.1.val) ∈ tiles
      rw [hP]
      exact f.1.val.2
    · rw [reference_eq_range]
      exact ⟨_, mem_range_self (first e.2), _, mem_range_self (second e.2),
        fun he => ends_ne e.2 (vertex_independent.injective he),
        _, mem_range_self (first f.2), _, mem_range_self (second f.2),
        fun he => ends_ne f.2 (vertex_independent.injective he), h⟩
  have hweighted : δ * I.card ≤ (6*M+μ) * B.card := by
    have h := patch_inequality A isOpen_ball hcover hdis I hinside hdifferent hμ.le
      (fun e => length_le (bounds e.1.val).1 e.2)
      (fun t => hcredit (length (A t)) (fun i => split A (t,i))
        (length_le (bounds t.val).1) (hgap _ (hc t.val)) (energy_eq (hc t.val)))
    rw [show 3 * (2*M) + μ = 6*M+μ by ring] at h
    simpa only [B] using h
  have cover_inner : ball (0 : Plane) (R-3*M) ⊆ ⋃ t ∈ I, closedBall (C t.val) M := by
    intro x hx
    have hxR : x ∈ ball (0 : Plane) R := ball_subset_ball (by linarith) hx
    obtain ⟨t, ht⟩ := hcover x hxR
    have hxc := (bounds t.val).1 ht
    refine mem_iUnion₂.mpr ⟨t, (hincluded t).mpr ?_, hxc⟩
    have hd := dist_triangle (C t.val) x (0 : Plane)
    rw [dist_comm (C t.val) x, dist_zero_right, dist_zero_right] at hd
    have hnorm : ‖x‖ < R-3*M := by simpa [mem_ball, dist_zero_right] using hx
    linarith [mem_closedBall.mp hxc]
  have hinball_dis : (↑B : Set ι).PairwiseDisjoint (fun t => ball (C t.val) ρ) :=
    fun t _ u _ hne => (hdis hne).mono (bounds t.val).2 (bounds u.val).2
  have surround : (⋃ t ∈ B, ball (C t.val) ρ) ⊆ ball (0 : Plane) (R+2*M) \
      ball (0 : Plane) (R-3*M) := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
    have hsmall : dist x (C t.val) < ρ := mem_ball.mp hxt
    have hfar : R-2*M < ‖C t.val‖ :=
      lt_of_not_ge (fun h => (Finset.mem_sdiff.mp ht).2 ((hincluded t).mpr h))
    have hnear : ‖C t.val‖ ≤ R+M := t.property
    have hi := dist_triangle x (C t.val) (0 : Plane)
    have ho := dist_triangle (C t.val) x (0 : Plane)
    rw [dist_zero_right, dist_zero_right] at hi
    rw [dist_comm (C t.val) x, dist_zero_right, dist_zero_right] at ho
    simp only [Set.mem_sdiff, mem_ball, dist_zero_right]
    constructor <;> linarith
  have hlow := patch_lower I (fun t => C t.val) (show 0 ≤ R-3*M by linarith) hM.le cover_inner
  have hupp := patch_upper B (fun t => C t.val) (show 0 ≤ R-3*M by linarith) hM.le hρ.le
    hinball_dis surround
  have hRpos : 0 < R := by linarith
  have hquad : R^2 ≤ 4 * I.card * M^2 := by
    have hh : (R/2)^2 ≤ (R-3*M)^2 := by gcongr; linarith
    nlinarith [hh.trans hlow]
  have hcombined : (δ*ρ^2) * R^2 ≤ 40*M^3*(6*M+μ)*R := calc
    _ ≤ (δ*ρ^2) * (4 * I.card * M^2) := mul_le_mul_of_nonneg_left hquad (by positivity)
    _ = (δ * I.card) * (4*M^2*ρ^2) := by ring
    _ ≤ ((6*M+μ) * B.card) * (4*M^2*ρ^2) :=
      mul_le_mul_of_nonneg_right hweighted (by positivity)
    _ = (B.card*ρ^2) * (4*M^2*(6*M+μ)) := by ring
    _ ≤ (10*M*R) * (4*M^2*(6*M+μ)) := mul_le_mul_of_nonneg_right hupp (by positivity)
    _ = _ := by ring
  have hlarge : 40*M^3*(6*M+μ) < (δ*ρ^2)*R := by
    have hh : 40*M^3*(6*M+μ)/(δ*ρ^2) < R := by
      dsimp [R]
      linarith
    exact ((div_lt_iff₀ (show 0 < δ*ρ^2 by positivity)).mp hh).trans_eq (mul_comm _ _)
  exact (not_lt_of_ge hcombined) (by
    convert mul_lt_mul_of_pos_right hlarge hRpos using 1; ring)

end
end OMA.SteinerTiling

theorem OMA.solution : OMA.R_mo_425944_R1.H2 := by
  exact OMA.SteinerTiling.exists_repeat
