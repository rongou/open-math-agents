import OMAStatements.S_mo_128653

/-
Crux. For every δ : ℝ with 0 < δ, every T : RhombicTiling δ, and every
e : Plane such that ∃ R : Rhombus δ, R ∈ T.tiles ∧ (e = R.b ∨ e = R.d),

  {p : Plane | ∃ R : Rhombus δ, R ∈ T.tiles ∧ (e = R.b ∨ e = R.d) ∧
    p ∈ convexHull ℝ ({e, R.a, R.c} : Set Plane)}
  =
  convexHull ℝ {p : Plane | ∃ R : Rhombus δ, R ∈ T.tiles ∧
    (e = R.b ∨ e = R.d) ∧ (p = R.a ∨ p = R.c)}.
-/

open Set Module
open scoped BigOperators
namespace OMA.S_mo_128653

private def EvenAt {δ : ℝ} (R : Rhombus δ) (e : Plane) : Prop :=
  e = R.b ∨ e = R.d

private def triangle {δ : ℝ} (R : Rhombus δ) (e : Plane) : Set Plane :=
  convexHull ℝ {e, R.a, R.c}

private def other {δ : ℝ} (R : Rhombus δ) (e : Plane) : Plane :=
  R.a + R.c - e

private theorem other_b {δ : ℝ} (R : Rhombus δ) : other R R.b = R.d := by
  simp [other, R.parallelogram]

private theorem other_d {δ : ℝ} (R : Rhombus δ) : other R R.d = R.b := by
  simp [other, R.parallelogram]

private theorem independent_base {δ : ℝ} (R : Rhombus δ) :
    LinearIndependent ℝ ![R.b - R.a, R.d - R.a] := by
  have h := (affineIndependent_iff_not_collinear_set (k := ℝ)).mpr R.noncollinear
  have k := (affineIndependent_iff_linearIndependent_vsub ℝ ![R.a, R.b, R.d] 0).mp h
  let f : Fin 2 → {i : Fin 3 // i ≠ 0} := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
  have hf : Function.Injective f := fun i j hij => Fin.succ_inj.mp (congrArg Subtype.val hij)
  have heq : (fun i : Fin 2 => ![R.a, R.b, R.d] (f i).val -ᵥ R.a) =
      ![R.b - R.a, R.d - R.a] := by
    funext i
    fin_cases i <;> rfl
  rw [← heq]
  exact k.comp f hf

private theorem independent_even {δ : ℝ} (R : Rhombus δ) {e : Plane} (he : EvenAt R e) :
    LinearIndependent ℝ ![R.a - e, R.c - e] := by
  have hb := independent_base R
  have hd : LinearIndependent ℝ ![R.d - R.a, R.b - R.a] := by
    convert hb.comp (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1).injective using 1
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  have hcb : R.c - R.b = R.d - R.a := by
    calc
      R.c - R.b = (R.a + R.c) - (R.a + R.b) := by abel
      _ = R.d - R.a := by rw [R.parallelogram]; abel
  have hcd : R.c - R.d = R.b - R.a := by
    calc
      R.c - R.d = (R.a + R.c) - (R.a + R.d) := by abel
      _ = R.b - R.a := by rw [R.parallelogram]; abel
  rcases he with rfl | rfl
  · rw [hcb, linearIndependent_fin2] 
    rw [linearIndependent_fin2] at hb
    refine ⟨hb.1, fun t ht => hb.2 (-t) ?_⟩
    have h : t • (R.d - R.a) = R.a - R.b := ht
    change (-t) • (R.d - R.a) = R.b - R.a
    rw [neg_smul, h, neg_sub]
  · rw [hcd, linearIndependent_fin2]
    rw [linearIndependent_fin2] at hd
    refine ⟨hd.1, fun t ht => hd.2 (-t) ?_⟩
    have h : t • (R.b - R.a) = R.a - R.d := ht
    change (-t) • (R.b - R.a) = R.d - R.a
    rw [neg_smul, h, neg_sub]

private noncomputable def tileBasis {δ : ℝ} (R : Rhombus δ) {e : Plane} (he : EvenAt R e) :
    Basis (Fin 2) ℝ Plane :=
  basisOfLinearIndependentOfCardEqFinrank (independent_even R he) (by simp [Plane])

private theorem tileBasis_eq {δ : ℝ} (R : Rhombus δ) {e : Plane} (he : EvenAt R e) :
    ⇑(tileBasis R he) = ![R.a - e, R.c - e] :=
  coe_basisOfLinearIndependentOfCardEqFinrank _ _

-- The even center is the origin, with the two adjacent odd corners as unit vectors.
private noncomputable def chart {δ : ℝ} (R : Rhombus δ) {e : Plane} (he : EvenAt R e) :
    Plane ≃ᵃ[ℝ] (Fin 2 → ℝ) :=
  (AffineEquiv.vaddConst ℝ e).symm.trans (tileBasis R he).equivFun.toAffineEquiv

private theorem chart_apply {δ : ℝ} (R : Rhombus δ) {e : Plane} (he : EvenAt R e)
    (p : Plane) : chart R he p = (tileBasis R he).equivFun (p - e) := rfl

private theorem chart_center {δ : ℝ} (R : Rhombus δ) {e : Plane} (he : EvenAt R e) :
    chart R he e = 0 := by
  rw [chart_apply, sub_self, map_zero]

private theorem chart_a {δ : ℝ} (R : Rhombus δ) {e : Plane} (he : EvenAt R e) :
    chart R he R.a = ![1, 0] := by
  rw [chart_apply, ← show tileBasis R he 0 = R.a - e by rw [tileBasis_eq]; rfl]
  ext i
  fin_cases i <;> simp

private theorem chart_c {δ : ℝ} (R : Rhombus δ) {e : Plane} (he : EvenAt R e) :
    chart R he R.c = ![0, 1] := by
  rw [chart_apply, ← show tileBasis R he 1 = R.c - e by rw [tileBasis_eq]; rfl]
  ext i
  fin_cases i <;> simp

private theorem chart_other {δ : ℝ} (R : Rhombus δ) {e : Plane} (he : EvenAt R e) :
    chart R he (other R e) = ![1, 1] := by
  rw [chart_apply, show other R e - e = (R.a - e) + (R.c - e) by unfold other; abel,
    map_add, ← chart_apply, ← chart_apply, chart_a, chart_c]
  ext i
  fin_cases i <;> norm_num

private theorem chart_vec {δ : ℝ} (R : Rhombus δ) {e : Plane} (he : EvenAt R e)
    (p : Plane) :
    p - e = chart R he p 0 • (R.a - e) + chart R he p 1 • (R.c - e) := by
  have h := (tileBasis R he).sum_equivFun (p - e)
  rw [Fin.sum_univ_two] at h
  simpa only [chart_apply, tileBasis_eq, Matrix.cons_val_zero, Matrix.cons_val_one] using h.symm

private theorem chart_line {δ : ℝ} (R : Rhombus δ) {e : Plane} (he : EvenAt R e)
    (x y : Plane) (t : ℝ) :
    chart R he (AffineMap.lineMap x y t) =
      (1 - t) • chart R he x + t • chart R he y := by
  rw [show chart R he (AffineMap.lineMap x y t) =
      AffineMap.lineMap (chart R he x) (chart R he y) t from
    (chart R he).toAffineMap.apply_lineMap _ _ _]
  rw [AffineMap.lineMap_apply_module]

private theorem chart_hull {δ : ℝ} (R : Rhombus δ) {e : Plane} (he : EvenAt R e)
    {s : Set Plane} {p : Plane} :
    p ∈ convexHull ℝ s ↔ chart R he p ∈ convexHull ℝ (chart R he '' s) := by
  have h : chart R he '' convexHull ℝ s = convexHull ℝ (chart R he '' s) :=
    (chart R he).toAffineMap.image_convexHull s
  rw [← h]
  exact ((chart R he).injective.mem_set_image).symm

private theorem in_segment {p x y : Plane} :
    p ∈ segment ℝ x y ↔ ∃ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap x y t = p := by
  rw [segment_eq_image_lineMap]
  rfl

private theorem tri_coords {δ : ℝ} {R : Rhombus δ} {e p : Plane} (he : EvenAt R e) :
    p ∈ triangle R e ↔
      0 ≤ chart R he p 0 ∧ 0 ≤ chart R he p 1 ∧ chart R he p 0 + chart R he p 1 ≤ 1 := by
  have hsum : IsLinearMap ℝ (fun q : Fin 2 → ℝ => q 0 + q 1) :=
    ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) + LinearMap.proj 1).isLinear
  have h0 := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).isLinear
  have h1 := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).isLinear
  unfold triangle
  rw [chart_hull R he, image_insert_eq, image_pair, chart_center, chart_a, chart_c]
  let s : Set (Fin 2 → ℝ) := {0, ![1,0], ![0,1]}
  let x := chart R he p 0
  let y := chart R he p 1
  change chart R he p ∈ convexHull ℝ s ↔ 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1
  constructor
  · intro hp
    exact ⟨convexHull_min (s := s) (by simp [s, insert_subset_iff]) (convex_halfSpace_ge h0 0) hp,
      convexHull_min (s := s) (by simp [s, insert_subset_iff]) (convex_halfSpace_ge h1 0) hp,
      convexHull_min (s := s) (by norm_num [s, insert_subset_iff]) (convex_halfSpace_le hsum 1) hp⟩
  · rintro ⟨hx, hy, hs⟩
    let w : Fin 3 → ℝ := ![1 - (x + y), x, y]
    let v : Fin 3 → (Fin 2 → ℝ) := ![0, ![1,0], ![0,1]]
    have h := (convex_convexHull ℝ s).sum_mem (t := Finset.univ) (w := w) (z := v)
      (by intro i _; fin_cases i <;> simp [w, hx, hy, sub_nonneg.mpr hs])
      (by simp [w, Fin.sum_univ_three]; ring)
      (by intro i _; apply subset_convexHull; fin_cases i <;> simp [s, v])
    have hv : (∑ i, w i • v i) = chart R he p := by
      ext i
      fin_cases i <;> simp [w, v, Fin.sum_univ_three, x, y]
    rwa [hv] at h

private theorem corner_chart {δ : ℝ} {R : Rhombus δ} {e : Plane} (he : EvenAt R e) :
    chart R he '' R.corners = {0, ![1,0], ![0,1], ![1,1]} := by
  have h : R.corners = {e, R.a, R.c, other R e} := by
    rcases he with rfl | rfl <;> simp only [Rhombus.corners, other_b, other_d] <;> ext p <;> simp <;> tauto
  rw [h, image_insert_eq, image_insert_eq, image_pair, chart_center, chart_a, chart_c, chart_other]

private theorem region_coords {δ : ℝ} {R : Rhombus δ} {e p : Plane} (he : EvenAt R e)
    (hp : p ∈ R.region) :
    0 ≤ chart R he p 0 ∧ chart R he p 0 ≤ 1 ∧
    0 ≤ chart R he p 1 ∧ chart R he p 1 ≤ 1 := by
  unfold Rhombus.region at hp
  rw [chart_hull R he, corner_chart he] at hp
  have h0 := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).isLinear
  have h1 := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).isLinear
  exact ⟨convexHull_min (by norm_num [insert_subset_iff]) (convex_halfSpace_ge h0 0) hp,
    convexHull_min (by norm_num [insert_subset_iff]) (convex_halfSpace_le h0 1) hp,
    convexHull_min (by norm_num [insert_subset_iff]) (convex_halfSpace_ge h1 0) hp,
    convexHull_min (by norm_num [insert_subset_iff]) (convex_halfSpace_le h1 1) hp⟩

private theorem center_in_triangle {δ : ℝ} (R : Rhombus δ) (e : Plane) : e ∈ triangle R e :=
  subset_convexHull ℝ _ (mem_insert _ _)

private theorem triangle_subset_region {δ : ℝ} {R : Rhombus δ} {e : Plane} (he : EvenAt R e) :
    triangle R e ⊆ R.region := by
  apply convexHull_mono
  rcases he with rfl | rfl <;> simp [Rhombus.corners, insert_subset_iff]

private theorem diag_subset_triangle {δ : ℝ} (R : Rhombus δ) (e : Plane) :
    segment ℝ R.a R.c ⊆ triangle R e := by
  rw [← convexHull_pair]
  exact convexHull_mono (subset_insert _ _)

private theorem diag_coords {δ : ℝ} {R : Rhombus δ} {e p : Plane} (he : EvenAt R e) :
    p ∈ segment ℝ R.a R.c ↔
      0 ≤ chart R he p 0 ∧ 0 ≤ chart R he p 1 ∧ chart R he p 0 + chart R he p 1 = 1 := by
  rw [in_segment]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [chart_line, chart_a, chart_c]
    simp [ht.1, sub_nonneg.mpr ht.2]
  · rintro ⟨h0, h1, hs⟩
    refine ⟨chart R he p 1, ⟨h1, by linarith⟩, (chart R he).injective ?_⟩
    rw [chart_line, chart_a, chart_c]
    ext i
    fin_cases i <;> simp <;> linarith

private theorem chart_change {δ : ℝ} {R : Rhombus δ} {e f : Plane}
    (he : EvenAt R e) (hf : EvenAt R f) (hef : f = other R e) (p : Plane) :
    chart R hf p 0 = 1 - chart R he p 1 ∧ chart R hf p 1 = 1 - chart R he p 0 := by
  have h : p - f =
      (1 - chart R he p 1) • (R.a - f) + (1 - chart R he p 0) • (R.c - f) := by
    calc
      p - f = (p - e) + (e - f) := by abel
      _ = _ := by rw [chart_vec R he p, hef]; unfold other; module
  have h' := congrArg (tileBasis R hf).equivFun h
  simp only [← chart_apply, map_add, map_smul, chart_a, chart_c] at h'
  constructor
  · simpa using congrFun h' 0
  · simpa using congrFun h' 1

private theorem region_split {δ : ℝ} (R : Rhombus δ) {p : Plane} (hp : p ∈ R.region) :
    p ∈ triangle R R.b ∨ p ∈ triangle R R.d := by
  have hb : EvenAt R R.b := Or.inl rfl
  have hd : EvenAt R R.d := Or.inr rfl
  obtain ⟨h0, h0', h1, h1'⟩ := region_coords hb hp
  obtain ⟨e0, e1⟩ := chart_change hb hd (other_b R).symm p
  by_cases h : chart R hb p 0 + chart R hb p 1 ≤ 1
  · exact Or.inl ((tri_coords hb).2 ⟨h0, h1, h⟩)
  · exact Or.inr ((tri_coords hd).2 ⟨by linarith, by linarith, by linarith⟩)

private theorem chart_ne_ac {δ : ℝ} (R : Rhombus δ) : R.a ≠ R.c := by
  intro h
  have hb : EvenAt R R.b := Or.inl rfl
  have hp := chart_a R hb
  rw [h, chart_c] at hp
  have := congrFun hp 0
  norm_num at this

private theorem even_other {δ : ℝ} {R : Rhombus δ} {e f : Plane}
    (he : EvenAt R e) (hf : EvenAt R f) (hne : e ≠ f) : f = other R e := by
  rcases he with rfl | rfl <;> rcases hf with h | h <;> subst f <;>
    simp_all [other_b, other_d]

private theorem a_or_c_mem_corners {δ : ℝ} {R : Rhombus δ} {p : Plane}
    (hp : p = R.a ∨ p = R.c) : p ∈ R.corners := by
  rcases hp with rfl | rfl <;> simp [Rhombus.corners]

private theorem a_or_c_mem_triangle {δ : ℝ} {R : Rhombus δ} {e p : Plane}
    (hp : p = R.a ∨ p = R.c) : p ∈ triangle R e := by
  apply subset_convexHull
  rcases hp with rfl | rfl <;> simp

private theorem diag_region {δ : ℝ} (R : Rhombus δ) :
    segment ℝ R.a R.c ⊆ R.region :=
  (diag_subset_triangle R R.b).trans (triangle_subset_region (Or.inl rfl))

private theorem corner_in_triangle {δ : ℝ} {R : Rhombus δ} {e p : Plane}
    (he : EvenAt R e) (hp : p ∈ triangle R e) (hc : p ∈ R.corners) :
    p = e ∨ p = R.a ∨ p = R.c := by
  have hc' : p = e ∨ p = R.a ∨ p = R.c ∨ p = other R e := by
    rcases he with rfl | rfl <;> simpa only [Rhombus.corners, other_b, other_d,
      mem_insert_iff, mem_singleton_iff, or_left_comm, or_comm, or_assoc] using hc
  rcases hc' with h | h | h | rfl
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · have h := (tri_coords he).1 hp
    norm_num [chart_other] at h

private theorem corner_on_diag {δ : ℝ} {R : Rhombus δ} {p : Plane}
    (hp : p ∈ segment ℝ R.a R.c) (hc : p ∈ R.corners) : p = R.a ∨ p = R.c := by
  have hb : EvenAt R R.b := Or.inl rfl
  rcases corner_in_triangle hb (diag_subset_triangle R R.b hp) hc with rfl | h
  · have h := (diag_coords hb).1 hp
    norm_num [chart_center] at h
  · exact h

private theorem side_repr {δ : ℝ} {R : Rhombus δ} {L : Set Plane} (hL : L ∈ R.sides) :
    ∃ e v, EvenAt R e ∧ (v = R.a ∨ v = R.c) ∧ L = segment ℝ e v := by
  simp only [Rhombus.sides, mem_insert_iff, mem_singleton_iff] at hL
  rcases hL with rfl | rfl | rfl | rfl
  · exact ⟨R.b, R.a, Or.inl rfl, Or.inl rfl, segment_symm ℝ _ _⟩
  · exact ⟨R.b, R.c, Or.inl rfl, Or.inr rfl, rfl⟩
  · exact ⟨R.d, R.c, Or.inr rfl, Or.inr rfl, segment_symm ℝ _ _⟩
  · exact ⟨R.d, R.a, Or.inr rfl, Or.inl rfl, rfl⟩

private theorem side_coord_sum {δ : ℝ} {R : Rhombus δ} {e f v : Plane}
    (he : EvenAt R e) (hf : EvenAt R f) (hv : v = R.a ∨ v = R.c) (t : ℝ) :
    chart R he (AffineMap.lineMap f v t) 0 + chart R he (AffineMap.lineMap f v t) 1 =
      if f = e then t else 2 - t := by
  classical
  rw [chart_line]
  by_cases h : f = e
  · subst f
    rcases hv with rfl | rfl <;> simp [chart_center, chart_a, chart_c]
  · rw [if_neg h, even_other he hf (Ne.symm h), chart_other]
    rcases hv with rfl | rfl <;> simp [chart_a, chart_c] <;> ring

private theorem side_coord_fixed {δ : ℝ} {R : Rhombus δ} {e v : Plane}
    (he : EvenAt R e) (hv : v = R.a ∨ v = R.c) (t : ℝ) :
    chart R he (AffineMap.lineMap e v t) 0 = 0 ∨
      chart R he (AffineMap.lineMap e v t) 1 = 0 := by
  rw [chart_line, chart_center]
  rcases hv with rfl | rfl <;> simp [chart_a, chart_c]

private theorem diag_on_side {δ : ℝ} {R : Rhombus δ} {e v p : Plane}
    (he : EvenAt R e) (hv : v = R.a ∨ v = R.c)
    (hp : p ∈ segment ℝ e v) (hd : p ∈ segment ℝ R.a R.c) : p = v := by
  obtain ⟨t, ht, rfl⟩ := in_segment.1 hp
  have h := (diag_coords he).1 hd
  rw [side_coord_sum he he hv, if_pos rfl] at h
  simp [h.2.2]

private theorem triangle_on_side {δ : ℝ} {R : Rhombus δ} {e f v p : Plane}
    (he : EvenAt R e) (hf : EvenAt R f) (hv : v = R.a ∨ v = R.c)
    (hp : p ∈ segment ℝ f v) (hd : p ∈ triangle R e) : f = e ∨ p = v := by
  classical
  by_cases h : f = e
  · exact Or.inl h
  · right
    obtain ⟨t, ht, rfl⟩ := in_segment.1 hp
    have hs := (tri_coords he).1 hd
    rw [side_coord_sum he hf hv, if_neg h] at hs
    have : t = 1 := by linarith [ht.2]
    simp [this]

private theorem strict_coords_not_side {δ : ℝ} {R : Rhombus δ} {e p : Plane}
    (he : EvenAt R e) (h0 : 0 < chart R he p 0) (h1 : 0 < chart R he p 1)
    (hs : chart R he p 0 + chart R he p 1 < 1) {L : Set Plane} (hL : L ∈ R.sides) : p ∉ L := by
  obtain ⟨f, v, hf, hv, rfl⟩ := side_repr hL
  intro hp
  rcases triangle_on_side he hf hv hp ((tri_coords he).2 ⟨h0.le, h1.le, hs.le⟩) with rfl | rfl
  · obtain ⟨t, ht, rfl⟩ := in_segment.1 hp
    rcases side_coord_fixed he hv t with h | h <;> linarith
  · rcases hv with rfl | rfl <;> simp [chart_a, chart_c] at hs

private theorem strict_coords_not_corner {δ : ℝ} {R : Rhombus δ} {e p : Plane}
    (he : EvenAt R e) (h0 : 0 < chart R he p 0) (h1 : 0 < chart R he p 1)
    (hs : chart R he p 0 + chart R he p 1 < 1) : p ∉ R.corners := by
  intro hp
  rcases corner_in_triangle he ((tri_coords he).2 ⟨h0.le, h1.le, hs.le⟩) hp with rfl | rfl | rfl
  · simp [chart_center] at h0
  · simp [chart_a] at hs
  · simp [chart_c] at hs

private theorem rhombus_lengths {δ : ℝ} {R : Rhombus δ} {e : Plane} (he : EvenAt R e) :
    dist R.a e = δ ∧ dist R.c e = δ := by
  rcases he with rfl | rfl
  · refine ⟨R.length_ab, ?_⟩
    rw [dist_eq_norm, show R.c - R.b = R.d - R.a by
      calc
        R.c - R.b = (R.a + R.c) - (R.a + R.b) := by abel
        _ = R.d - R.a := by rw [R.parallelogram]; abel,
      ← dist_eq_norm, dist_comm]
    exact R.length_ad
  · refine ⟨R.length_ad, ?_⟩
    rw [dist_eq_norm, show R.c - R.d = R.b - R.a by
      calc
        R.c - R.d = (R.a + R.c) - (R.a + R.d) := by abel
        _ = R.b - R.a := by rw [R.parallelogram]; abel,
      ← dist_eq_norm, dist_comm]
    exact R.length_ab

private theorem eq_or_eq_of_eq_length_segments {δ : ℝ} (hδ : 0 < δ)
    {e v f w : Plane} (hl : dist e v = δ) (hr : dist f w = δ)
    (h : segment ℝ e v = segment ℝ f w) : (f = e ∧ w = v) ∨ (f = v ∧ w = e) := by
  have hf : f ∈ segment ℝ e v := h ▸ left_mem_segment ℝ f w
  have hw : w ∈ segment ℝ e v := h ▸ right_mem_segment ℝ f w
  obtain ⟨s, hs, rfl⟩ := in_segment.1 hf
  obtain ⟨t, ht, rfl⟩ := in_segment.1 hw
  rw [dist_lineMap_lineMap, hl, Real.dist_eq] at hr
  have habs : |s - t| = 1 := by nlinarith
  rcases le_total s t with hst | hts
  · rw [abs_of_nonpos (sub_nonpos.mpr hst)] at habs
    have hs0 : s = 0 := by linarith [hs.1, ht.2]
    have ht1 : t = 1 := by linarith [hs.1, ht.2]
    simp [hs0, ht1]
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)] at habs
    have hs1 : s = 1 := by linarith [hs.2, ht.1]
    have ht0 : t = 0 := by linarith [hs.2, ht.1]
    simp [hs1, ht0]

private theorem odd_end {δ : ℝ} {T : RhombicTiling δ} {R : Rhombus δ}
    (hR : R ∈ T.tiles) {v : Plane} (hv : v = R.a ∨ v = R.c) : v ∈ T.odd :=
  (T.oddCorners v).2 ⟨R, hR, hv⟩

private theorem even_end {δ : ℝ} {T : RhombicTiling δ} {R : Rhombus δ}
    (hR : R ∈ T.tiles) {e : Plane} (he : EvenAt R e) : e ∉ T.odd := by
  rcases he with rfl | rfl
  · exact (T.evenCorners R hR).1
  · exact (T.evenCorners R hR).2

private theorem same_side_ends {δ : ℝ} (hδ : 0 < δ) {T : RhombicTiling δ}
    {R S : Rhombus δ} (hR : R ∈ T.tiles) (hS : S ∈ T.tiles)
    {e v f w : Plane} (he : EvenAt R e) (hf : EvenAt S f)
    (hv : v = R.a ∨ v = R.c) (hw : w = S.a ∨ w = S.c)
    (h : segment ℝ e v = segment ℝ f w) : f = e ∧ w = v := by
  have hlen : ∀ (A : Rhombus δ) (i j : Plane), EvenAt A i →
      (j = A.a ∨ j = A.c) → dist i j = δ := by
    intro A i j hi hj
    rw [dist_comm]
    rcases hj with rfl | rfl
    · exact (rhombus_lengths hi).1
    · exact (rhombus_lengths hi).2
  rcases eq_or_eq_of_eq_length_segments hδ (hlen R e v he hv) (hlen S f w hf hw) h with hab | ⟨h', _⟩
  · exact hab
  · exact (even_end hS hf (h' ▸ odd_end hR hv)).elim

private theorem odd_of_corner {δ : ℝ} {T : RhombicTiling δ} {R : Rhombus δ}
    (hR : R ∈ T.tiles) {p : Plane} (hp : p ∈ T.odd) (hc : p ∈ R.corners) :
    p = R.a ∨ p = R.c := by
  simp only [Rhombus.corners, mem_insert_iff, mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact ((T.evenCorners R hR).1 hp).elim
  · exact Or.inr rfl
  · exact ((T.evenCorners R hR).2 hp).elim

private theorem odd_in_region {δ : ℝ} (hδ : 0 < δ) {T : RhombicTiling δ} {R : Rhombus δ}
    (hR : R ∈ T.tiles) {p : Plane} (hp : p ∈ T.odd) (hpr : p ∈ R.region) :
    p = R.a ∨ p = R.c := by
  obtain ⟨S, hS, hs⟩ := (T.oddCorners p).1 hp
  by_cases h : R = S
  · exact h ▸ hs
  have hps : p ∈ S.region := subset_convexHull _ _ (a_or_c_mem_corners hs)
  have hi : p ∈ R.region ∩ S.region := ⟨hpr, hps⟩
  rcases T.faceToFace R hR S hS h with hempty | ⟨q, hq, hsingle⟩ | ⟨hRs, hSs⟩
  · rw [hempty] at hi
    exact hi.elim
  · rw [hsingle] at hi
    have hpq : p = q := hi
    exact odd_of_corner hR hp (hpq ▸ hq.1)
  · obtain ⟨e, v, he, hv, hrv⟩ := side_repr hRs
    obtain ⟨f, w, hf, hw, hsw⟩ := side_repr hSs
    have hend := (same_side_ends hδ hR hS he hf hv hw (hrv.symm.trans hsw)).2
    rw [hsw] at hi
    have hpw := diag_on_side hf hw hi (hs.elim (fun h => h ▸ left_mem_segment ℝ S.a S.c)
      (fun h => h ▸ right_mem_segment ℝ S.a S.c))
    exact (hpw.trans hend) ▸ hv

private theorem diag_meet {δ : ℝ} {T : RhombicTiling δ} {R S : Rhombus δ}
    (hR : R ∈ T.tiles) (hS : S ∈ T.tiles) (hne : R ≠ S) {p : Plane}
    (hpr : p ∈ segment ℝ R.a R.c) (hps : p ∈ segment ℝ S.a S.c) :
    (p = R.a ∨ p = R.c) ∧ (p = S.a ∨ p = S.c) := by
  have hi : p ∈ R.region ∩ S.region := ⟨diag_region R hpr, diag_region S hps⟩
  rcases T.faceToFace R hR S hS hne with hempty | ⟨q, hq, hsingle⟩ | ⟨hRs, hSs⟩
  · rw [hempty] at hi
    exact hi.elim
  · rw [hsingle] at hi
    have hpq : p = q := hi
    subst q
    exact ⟨corner_on_diag hpr hq.1, corner_on_diag hps hq.2⟩
  · obtain ⟨e, v, he, hv, hrv⟩ := side_repr hRs
    obtain ⟨f, w, hf, hw, hsw⟩ := side_repr hSs
    have hr := diag_on_side he hv (hrv ▸ hi) hpr
    have hs := diag_on_side hf hw (hsw ▸ hi) hps
    exact ⟨hr ▸ hv, hs ▸ hw⟩

private theorem adj_tile {δ : ℝ} {T : RhombicTiling δ} {u v : T.odd} (h : T.oddGraph.Adj u v) :
    ∃ R ∈ T.tiles, ((u : Plane) = R.a ∧ (v : Plane) = R.c) ∨
      ((u : Plane) = R.c ∧ (v : Plane) = R.a) := by
  rw [RhombicTiling.oddGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨R, hR, hu, hv⟩ | ⟨R, hR, hv, hu⟩
  · exact ⟨R, hR, Or.inl ⟨hu, hv⟩⟩
  · exact ⟨R, hR, Or.inr ⟨hu, hv⟩⟩

private theorem adj_tile_set {δ : ℝ} {T : RhombicTiling δ} {u v : T.odd}
    (h : T.oddGraph.Adj u v) :
    ∃ R ∈ T.tiles,
      segment ℝ (u : Plane) (v : Plane) = segment ℝ R.a R.c ∧
      ({(u : Plane), (v : Plane)} : Set Plane) = {R.a, R.c} := by
  obtain ⟨R, hR, h⟩ := adj_tile h
  refine ⟨R, hR, ?_⟩
  rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · simp [hu, hv]
  · rw [hu, hv, segment_symm ℝ R.c R.a]
    exact ⟨rfl, by ext; simp [or_comm]⟩

private theorem diag_drawing {δ : ℝ} {T : RhombicTiling δ} {R : Rhombus δ}
    (hR : R ∈ T.tiles) : segment ℝ R.a R.c ⊆ drawing T.oddGraph := by
  intro p hp
  let u : T.odd := ⟨R.a, odd_end hR (Or.inl rfl)⟩
  let v : T.odd := ⟨R.c, odd_end hR (Or.inr rfl)⟩
  have huv : T.oddGraph.Adj u v := by
    rw [RhombicTiling.oddGraph, SimpleGraph.fromRel_adj]
    exact ⟨fun h => chart_ne_ac R (congrArg Subtype.val h), Or.inl ⟨R, hR, rfl, rfl⟩⟩
  exact Or.inr ⟨u, v, huv, hp⟩

private theorem drawing_diag {δ : ℝ} {T : RhombicTiling δ} {p : Plane} (hp : p ∈ drawing T.oddGraph) :
    ∃ R ∈ T.tiles, p ∈ segment ℝ R.a R.c := by
  rcases hp with hodd | ⟨u, v, huv, hseg⟩
  · obtain ⟨R, hR, rfl | rfl⟩ := (T.oddCorners p).1 hodd
    · exact ⟨R, hR, left_mem_segment _ _ _⟩
    · exact ⟨R, hR, right_mem_segment _ _ _⟩
  · obtain ⟨R, hR, hs, _⟩ := adj_tile_set huv
    exact ⟨R, hR, hs ▸ hseg⟩

private theorem triangle_drawing {δ : ℝ} (hδ : 0 < δ) {T : RhombicTiling δ} {R : Rhombus δ}
    (hR : R ∈ T.tiles) {e p : Plane} (he : EvenAt R e)
    (hp : p ∈ triangle R e) (hd : p ∈ drawing T.oddGraph) :
    p ∈ segment ℝ R.a R.c := by
  have hpr := triangle_subset_region he hp
  obtain ⟨S, hS, hps⟩ := drawing_diag hd
  by_cases h : R = S
  · exact h ▸ hps
  have hi : p ∈ R.region ∩ S.region := ⟨hpr, diag_region S hps⟩
  have hodd : p ∈ T.odd := by
    apply odd_end hS
    rcases T.faceToFace R hR S hS h with hempty | ⟨q, hq, hsingle⟩ | ⟨_, hs⟩
    · rw [hempty] at hi
      exact hi.elim
    · rw [hsingle] at hi
      have hpq : p = q := hi
      exact corner_on_diag hps (hpq ▸ hq.2)
    · obtain ⟨f, v, hf, hv, hs⟩ := side_repr hs
      exact diag_on_side hf hv (hs ▸ hi) hps ▸ hv
  rcases odd_in_region hδ hR hodd hpr with rfl | rfl
  · exact left_mem_segment _ _ _
  · exact right_mem_segment _ _ _

-- Across a tile side the two incident triangles have the same even center.
private theorem triangles_same_center {δ : ℝ} (hδ : 0 < δ) {T : RhombicTiling δ}
    {R S : Rhombus δ} (hR : R ∈ T.tiles) (hS : S ∈ T.tiles) {e f p : Plane}
    (he : EvenAt R e) (hf : EvenAt S f) (hr : p ∈ triangle R e) (hs : p ∈ triangle S f)
    (hp : p ∉ drawing T.oddGraph) : e = f := by
  have hnodd : p ∉ T.odd := fun h => hp (Or.inl h)
  by_cases h : R = S
  · subst S
    by_contra hn
    obtain ⟨h0, h1, hsum⟩ := (tri_coords he).1 hr
    have hs' := (tri_coords hf).1 hs
    obtain ⟨h2, h3⟩ := chart_change he hf (even_other he hf hn) p
    exact hp (diag_drawing hR ((diag_coords he).2 ⟨h0, h1, by linarith [hs'.2.2]⟩))
  have hi : p ∈ R.region ∩ S.region := ⟨triangle_subset_region he hr, triangle_subset_region hf hs⟩
  rcases T.faceToFace R hR S hS h with hempty | ⟨q, hq, hsingle⟩ | ⟨hRs, hSs⟩
  · rw [hempty] at hi
    exact hi.elim
  · rw [hsingle] at hi
    have hpq : p = q := hi
    subst q
    have hpe := (corner_in_triangle he hr hq.1).resolve_right (fun hh => hnodd (odd_end hR hh))
    have hpf := (corner_in_triangle hf hs hq.2).resolve_right (fun hh => hnodd (odd_end hS hh))
    exact hpe.symm.trans hpf
  · obtain ⟨er, v, her, hv, hrv⟩ := side_repr hRs
    obtain ⟨es, w, hes, hw, hsw⟩ := side_repr hSs
    have hends := (same_side_ends hδ hR hS her hes hv hw (hrv.symm.trans hsw)).1
    have hr' := (triangle_on_side he her hv (hrv ▸ hi) hr).resolve_right
      (fun h' => hnodd (h' ▸ odd_end hR hv))
    have hs' := (triangle_on_side hf hes hw (hsw ▸ hi) hs).resolve_right
      (fun h' => hnodd (h' ▸ odd_end hS hw))
    exact hr'.symm.trans (hends.symm.trans hs')

private theorem center_not_drawing {δ : ℝ} (hδ : 0 < δ) {T : RhombicTiling δ} {R : Rhombus δ}
    (hR : R ∈ T.tiles) {e : Plane} (he : EvenAt R e) : e ∉ drawing T.oddGraph := by
  intro h
  have hd := (diag_coords he).1 (triangle_drawing hδ hR he (center_in_triangle R e) h)
  norm_num [chart_center] at hd

private theorem no_crossing {δ : ℝ} (hδ : 0 < δ) (T : RhombicTiling δ) :
    IsStraightLineEmbedding T.oddGraph := by
  constructor
  · intro u v huv p hp
    obtain ⟨R, hR, hseg, hends⟩ := adj_tile_set huv
    rw [hends]
    exact odd_in_region hδ hR hp.1 (diag_region R (hseg ▸ hp.2))
  · intro u v p q huv hpq hneq x hx
    obtain ⟨R, hR, hr⟩ := adj_tile huv
    obtain ⟨S, hS, hs⟩ := adj_tile hpq
    have hne : R ≠ S := by
      intro h
      subst S
      apply hneq
      rcases hr with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hs with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · exact Or.inl ⟨Subtype.ext (hu.trans hp.symm), Subtype.ext (hv.trans hq.symm)⟩
      · exact Or.inr ⟨Subtype.ext (hu.trans hq.symm), Subtype.ext (hv.trans hp.symm)⟩
      · exact Or.inr ⟨Subtype.ext (hu.trans hq.symm), Subtype.ext (hv.trans hp.symm)⟩
      · exact Or.inl ⟨Subtype.ext (hu.trans hp.symm), Subtype.ext (hv.trans hq.symm)⟩
    rcases hr with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hs with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
      simp only [mem_inter_iff, hu, hv, hp, hq, mem_insert_iff, mem_singleton_iff] at hx ⊢
    · exact diag_meet hR hS hne hx.1 hx.2
    · rw [segment_symm ℝ S.c S.a] at hx
      exact ⟨(diag_meet hR hS hne hx.1 hx.2).1, (diag_meet hR hS hne hx.1 hx.2).2.symm⟩
    · rw [segment_symm ℝ R.c R.a] at hx
      exact ⟨(diag_meet hR hS hne hx.1 hx.2).1.symm, (diag_meet hR hS hne hx.1 hx.2).2⟩
    · rw [segment_symm ℝ R.c R.a, segment_symm ℝ S.c S.a] at hx
      exact ⟨(diag_meet hR hS hne hx.1 hx.2).1.symm, (diag_meet hR hS hne hx.1 hx.2).2.symm⟩

private def patches {δ : ℝ} (T : RhombicTiling δ) (P : Plane → Prop) : Set Plane :=
  {p | ∃ R ∈ T.tiles, ∃ e, EvenAt R e ∧ P e ∧ p ∈ triangle R e}

private def star {δ : ℝ} (T : RhombicTiling δ) (e : Plane) : Set Plane :=
  patches T (· = e)

private def neighbors {δ : ℝ} (T : RhombicTiling δ) (e : Plane) : Set Plane :=
  {p | ∃ R ∈ T.tiles, EvenAt R e ∧ (p = R.a ∨ p = R.c)}

private theorem star_mem {δ : ℝ} {T : RhombicTiling δ} {e p : Plane} :
    p ∈ star T e ↔ ∃ R ∈ T.tiles, EvenAt R e ∧ p ∈ triangle R e := by
  constructor
  · rintro ⟨R, hR, f, hf, rfl, hp⟩
    exact ⟨R, hR, hf, hp⟩
  · rintro ⟨R, hR, he, hp⟩
    exact ⟨R, hR, e, he, rfl, hp⟩

private theorem neighbors_subset_star {δ : ℝ} (T : RhombicTiling δ) (e : Plane) :
    neighbors T e ⊆ star T e := by
  rintro p ⟨R, hR, he, hv⟩
  exact star_mem.2 ⟨R, hR, he, a_or_c_mem_triangle hv⟩

private theorem patches_closed {δ : ℝ} (T : RhombicTiling δ) (P : Plane → Prop) :
    IsClosed (patches T P) := by
  let b : {R : T.tiles // P R.val.b} → Set Plane := fun R => triangle R.val.val R.val.val.b
  let d : {R : T.tiles // P R.val.d} → Set Plane := fun R => triangle R.val.val R.val.val.d
  have hb : LocallyFinite b := (T.locallyFinite.comp_injective Subtype.val_injective).subset
    (fun _ => triangle_subset_region (Or.inl rfl))
  have hd : LocallyFinite d := (T.locallyFinite.comp_injective Subtype.val_injective).subset
    (fun _ => triangle_subset_region (Or.inr rfl))
  have htri (R : Rhombus δ) (e : Plane) : IsClosed (triangle R e) :=
    (finite_singleton _ |>.insert _ |>.insert _).isClosed_convexHull ℝ
  have h : patches T P = (⋃ i, b i) ∪ (⋃ i, d i) := by
    ext p
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro ⟨R, hR, e, rfl | rfl, he, hp⟩
      · exact Or.inl ⟨⟨⟨R, hR⟩, he⟩, hp⟩
      · exact Or.inr ⟨⟨⟨R, hR⟩, he⟩, hp⟩
    · rintro (⟨⟨⟨R, hR⟩, hP⟩, hp⟩ | ⟨⟨⟨R, hR⟩, hP⟩, hp⟩)
      · exact ⟨R, hR, R.b, Or.inl rfl, hP, hp⟩
      · exact ⟨R, hR, R.d, Or.inr rfl, hP, hp⟩
  rw [h]
  exact (hb.isClosed_iUnion (fun _ => htri _ _)).union (hd.isClosed_iUnion (fun _ => htri _ _))

private theorem star_closed {δ : ℝ} (T : RhombicTiling δ) (e : Plane) :
    IsClosed (star T e) := patches_closed T _

private theorem patches_cover {δ : ℝ} (T : RhombicTiling δ) (e p : Plane) :
    p ∈ star T e ∨ p ∈ patches T (· ≠ e) := by
  obtain ⟨R, hR, hp⟩ := T.cover p
  have h : ∃ f, EvenAt R f ∧ p ∈ triangle R f := by
    rcases region_split R hp with h | h
    · exact ⟨R.b, Or.inl rfl, h⟩
    · exact ⟨R.d, Or.inr rfl, h⟩
  obtain ⟨f, hf, hp⟩ := h
  by_cases hfe : f = e
  · exact Or.inl ⟨R, hR, f, hf, hfe, hp⟩
  · exact Or.inr ⟨R, hR, f, hf, hfe, hp⟩

private theorem star_off_drawing_interior {δ : ℝ} (hδ : 0 < δ) {T : RhombicTiling δ}
    {e p : Plane} (hs : p ∈ star T e) (hp : p ∉ drawing T.oddGraph) :
    p ∈ interior (star T e) := by
  apply mem_interior_iff_mem_nhds.2
  have hnot : p ∉ patches T (· ≠ e) := by
    rintro ⟨S, hS, f, hf, hne, hs'⟩
    obtain ⟨R, hR, he, hr⟩ := star_mem.1 hs
    exact hne (triangles_same_center hδ hS hR hf he hs' hr hp)
  apply Filter.mem_of_superset ((patches_closed T (· ≠ e)).isOpen_compl.mem_nhds hnot)
  intro q hq
  exact (patches_cover T e q).resolve_right hq

private theorem center_mem_interior {δ : ℝ} (hδ : 0 < δ) {T : RhombicTiling δ} {R : Rhombus δ}
    (hR : R ∈ T.tiles) {e : Plane} (he : EvenAt R e) :
    e ∈ interior (star T e) :=
  star_off_drawing_interior hδ (star_mem.2 ⟨R, hR, he, center_in_triangle R e⟩)
    (center_not_drawing hδ hR he)

private theorem neighbors_finite {δ : ℝ} {T : RhombicTiling δ} (e : Plane) :
    (neighbors T e).Finite := by
  let I : Set T.tiles := {R | e ∈ R.val.region}
  have hI : I.Finite := T.locallyFinite.point_finite e
  have hs : neighbors T e ⊆
      (fun R : T.tiles => R.val.a) '' I ∪ (fun R : T.tiles => R.val.c) '' I := by
    rintro p ⟨R, hR, he, hp⟩
    have h : (⟨R, hR⟩ : T.tiles) ∈ I :=
      triangle_subset_region he (center_in_triangle R e)
    rcases hp with rfl | rfl
    · exact Or.inl ⟨⟨R, hR⟩, h, rfl⟩
    · exact Or.inr ⟨⟨R, hR⟩, h, rfl⟩
  exact ((hI.image _).union (hI.image _)).subset hs

private theorem neighbors_on_sphere {δ : ℝ} {T : RhombicTiling δ} {e : Plane} :
    neighbors T e ⊆ Metric.sphere e δ := by
  rintro p ⟨R, hR, he, rfl | rfl⟩
  · exact (rhombus_lengths he).1
  · exact (rhombus_lengths he).2

private theorem odd_in_star {δ : ℝ} (hδ : 0 < δ) (T : RhombicTiling δ) (e : Plane) :
    T.odd ∩ star T e = neighbors T e := by
  ext p
  constructor
  · rintro ⟨hp, hs⟩
    obtain ⟨R, hR, he, hr⟩ := star_mem.1 hs
    exact ⟨R, hR, he, odd_in_region hδ hR hp (triangle_subset_region he hr)⟩
  · intro hp
    refine ⟨?_, neighbors_subset_star T e hp⟩
    obtain ⟨R, hR, _, hv⟩ := hp
    exact odd_end hR hv

private theorem line_near_start {U : Set Plane} (hU : IsOpen U) {x : Plane} (hx : x ∈ U)
    (y : Plane) : ∃ t ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap x y t ∈ U := by
  have hpre : IsOpen ((AffineMap.lineMap x y : ℝ →ᵃ[ℝ] Plane) ⁻¹' U) :=
    hU.preimage (AffineMap.lineMap_continuous (R := ℝ))
  have hzero : (0 : ℝ) ∈ (AffineMap.lineMap x y) ⁻¹' U := by simpa using hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hpre.mem_nhds hzero)
  let t : ℝ := min (r / 2) 1
  have ht : 0 < t := lt_min (by positivity) zero_lt_one
  refine ⟨t, ⟨ht, min_le_right _ _⟩, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
  exact (min_le_left _ _).trans_lt (by linarith)

-- A point on the circle beyond the chord must lie inside the angle at the center.
private theorem sphere_coords_pos {δ : ℝ} (hδ : 0 < δ) {R : Rhombus δ}
    {e p : Plane} (he : EvenAt R e) (hp : p ∈ Metric.sphere e δ)
    (h : 1 < chart R he p 0 + chart R he p 1) :
    0 < chart R he p 0 ∧ 0 < chart R he p 1 := by
  let u := R.a - e
  let v := R.c - e
  let s := chart R he p 0
  let t := chart R he p 1
  have hp' : ‖s • u + t • v‖ = δ := by
    rw [← chart_vec R he p, ← dist_eq_norm]
    exact hp
  have hu : ‖u‖ = δ := by simpa only [u, ← dist_eq_norm] using (rhombus_lengths he).1
  have hv : ‖v‖ = δ := by simpa only [v, ← dist_eq_norm] using (rhombus_lengths he).2
  have hn : δ ^ 2 = (s + t) ^ 2 * δ ^ 2 - s * t * ‖u - v‖ ^ 2 := by
    calc
      δ ^ 2 = ‖s • u + t • v‖ ^ 2 := by rw [hp']
      _ = _ := by
        rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
          norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
          sq_abs, sq_abs, hu, hv]
        ring
  have hsqt : 1 < (s + t) ^ 2 := by
    have h' : 1 < s + t := h
    nlinarith [sq_nonneg (s + t - 1)]
  have hmul : 0 < s * t := by
    by_contra! hc
    have hlt := mul_lt_mul_of_pos_right hsqt (sq_pos_of_pos hδ)
    have hnp := mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg ‖u - v‖)
    linarith
  change 0 < s ∧ 0 < t
  constructor
  · by_contra! hs
    have ht : 0 ≤ t := by change 1 < s + t at h; linarith
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hs ht)) hmul
  · by_contra! ht
    have hs : 0 ≤ s := by change 1 < s + t at h; linarith
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hs ht)) hmul

private theorem strict_triangle_excludes_other_tile {δ : ℝ} {T : RhombicTiling δ}
    {R S : Rhombus δ} (hR : R ∈ T.tiles) (hS : S ∈ T.tiles) (hne : R ≠ S)
    {e p : Plane} (he : EvenAt R e)
    (h0 : 0 < chart R he p 0) (h1 : 0 < chart R he p 1)
    (hs : chart R he p 0 + chart R he p 1 < 1) : p ∉ S.region := by
  intro hp
  have hi : p ∈ R.region ∩ S.region :=
    ⟨triangle_subset_region he ((tri_coords he).2 ⟨h0.le, h1.le, hs.le⟩), hp⟩
  rcases T.faceToFace R hR S hS hne with h | ⟨q, hq, h⟩ | ⟨h, _⟩
  · rw [h] at hi
    exact hi.elim
  · rw [h] at hi
    have hpq : p = q := hi
    exact strict_coords_not_corner he h0 h1 hs (hpq ▸ hq.1)
  · exact strict_coords_not_side he h0 h1 hs h hi

-- A ray strictly inside that angle would enter both incident tiles near the center.
private theorem chord_supports_neighbors {δ : ℝ} (hδ : 0 < δ) {T : RhombicTiling δ}
    {R : Rhombus δ} (hR : R ∈ T.tiles) {e p : Plane} (he : EvenAt R e) (hp : p ∈ neighbors T e) :
    chart R he p 0 + chart R he p 1 ≤ 1 := by
  by_contra! h
  obtain ⟨hx, hy⟩ := sphere_coords_pos hδ he (neighbors_on_sphere hp) h
  obtain ⟨S, hS, hs, hv⟩ := hp
  by_cases hRS : R = S
  · subst S
    rcases hv with rfl | rfl <;> norm_num [chart_a, chart_c] at h
  let s := chart R he p 0 + chart R he p 1
  have hspos : 0 < s := by change 1 < s at h; linarith
  let t : ℝ := (2 * s)⁻¹
  have ht : 0 < t := inv_pos.mpr (by positivity)
  have hts : t * s = 1 / 2 := by
    dsimp [t]
    field_simp [hspos.ne']
  have ht1 : t ≤ 1 := by
    change 1 < s at h
    by_contra! hc
    nlinarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr h)]
  let q := AffineMap.lineMap e p t
  have hq : q ∈ S.region := by
    apply (convex_convexHull ℝ S.corners).segment_subset
      (triangle_subset_region hs (center_in_triangle S e))
      (subset_convexHull _ _ (a_or_c_mem_corners hv))
    exact lineMap_mem_segment ℝ e p ⟨ht.le, ht1⟩
  have hchart : chart R he q = t • chart R he p := by
    change chart R he (AffineMap.lineMap e p t) = _
    rw [chart_line, chart_center, smul_zero, zero_add]
  have hq0 : 0 < chart R he q 0 := by rw [hchart]; exact mul_pos ht hx
  have hq1 : 0 < chart R he q 1 := by rw [hchart]; exact mul_pos ht hy
  have hqs : chart R he q 0 + chart R he q 1 < 1 := by
    rw [hchart]
    change t * chart R he p 0 + t * chart R he p 1 < 1
    rw [← mul_add, ← show s = chart R he p 0 + chart R he p 1 from rfl, hts]
    norm_num
  exact strict_triangle_excludes_other_tile hR hS hRS he hq0 hq1 hqs hq

private theorem chord_supports_hull {δ : ℝ} (hδ : 0 < δ) {T : RhombicTiling δ}
    {R : Rhombus δ} (hR : R ∈ T.tiles) {e p : Plane} (he : EvenAt R e)
    (hp : p ∈ convexHull ℝ (neighbors T e)) : chart R he p 0 + chart R he p 1 ≤ 1 := by
  let H : Set (Fin 2 → ℝ) := {q | q 0 + q 1 ≤ 1}
  have hsum : IsLinearMap ℝ (fun q : Fin 2 → ℝ => q 0 + q 1) :=
    ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) + LinearMap.proj 1).isLinear
  have hC : Convex ℝ H := convex_halfSpace_le hsum 1
  have hC' : Convex ℝ ((chart R he) ⁻¹' H) := hC.affine_preimage (chart R he).toAffineMap
  exact convexHull_min (fun _ h => chord_supports_neighbors hδ hR he h) hC' hp

private theorem triangle_as_segments {δ : ℝ} {R : Rhombus δ} {e p : Plane}
    (hp : p ∈ triangle R e) :
    ∃ z ∈ segment ℝ R.a R.c, ∃ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap e z t = p := by
  unfold triangle at hp
  rw [convexHull_insert (insert_nonempty _ _), convexHull_pair, mem_convexJoin] at hp
  obtain ⟨x, hx, z, hz, hp⟩ := hp
  have hxe : x = e := hx
  subst x
  exact ⟨z, hz, in_segment.1 hp⟩

-- An opposite ray puts the center on a segment between an odd corner and a chord.
private theorem center_in_neighbor_hull {δ : ℝ} (hδ : 0 < δ) {T : RhombicTiling δ}
    {R : Rhombus δ} (hR : R ∈ T.tiles) {e : Plane} (he : EvenAt R e) :
    e ∈ convexHull ℝ (neighbors T e) := by
  obtain ⟨t, ht, hq⟩ :=
    line_near_start isOpen_interior (center_mem_interior hδ hR he) (e + (e - R.a))
  obtain ⟨S, hS, hs, hq'⟩ := star_mem.1 (interior_subset hq)
  obtain ⟨z, hz, s, hst, hsEq⟩ := triangle_as_segments hq'
  have hEq : t • (e - R.a) = s • (z - e) := by
    rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply] at hsEq
    change (s • (z - e)) + e = (t • ((e + (e - R.a)) - e)) + e at hsEq
    rw [add_sub_cancel_left] at hsEq
    exact (add_right_cancel hsEq).symm
  have hm : (t + s) • e = t • R.a + s • z := by
    calc
      (t + s) • e = t • R.a + s • e + t • (e - R.a) := by module
      _ = _ := by rw [hEq]; module
  have hP : 0 < t + s := add_pos_of_pos_of_nonneg ht.1 hst.1
  have ha : R.a ∈ convexHull ℝ (neighbors T e) := subset_convexHull _ _ ⟨R, hR, he, Or.inl rfl⟩
  have hz' : z ∈ convexHull ℝ (neighbors T e) :=
    (convex_convexHull ℝ (neighbors T e)).segment_subset
      (subset_convexHull ℝ (neighbors T e) ⟨S, hS, hs, Or.inl rfl⟩)
      (subset_convexHull ℝ (neighbors T e) ⟨S, hS, hs, Or.inr rfl⟩) hz
  have hw : (t + s)⁻¹ * t + (t + s)⁻¹ * s = 1 := by
    rw [← mul_add, inv_mul_cancel₀ hP.ne']
  have h := (convex_convexHull ℝ (neighbors T e)) ha hz'
    (mul_nonneg (inv_nonneg.mpr hP.le) ht.1.le)
    (mul_nonneg (inv_nonneg.mpr hP.le) hst.1) hw
  rw [← smul_smul, ← smul_smul, ← smul_add, ← hm, smul_smul, inv_mul_cancel₀ hP.ne', one_smul] at h
  exact h

-- Shrink a hull point toward the center to find its triangle, then use the chord bound.
private theorem star_eq_hull {δ : ℝ} (hδ : 0 < δ) {T : RhombicTiling δ} {e : Plane}
    (he : ∃ R ∈ T.tiles, EvenAt R e) : star T e = convexHull ℝ (neighbors T e) := by
  obtain ⟨R, hR, hRe⟩ := he
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨S, hS, hs, hp⟩ := star_mem.1 hp
    apply convexHull_min ?_ (convex_convexHull ℝ (neighbors T e)) hp
    intro q hq
    simp only [mem_insert_iff, mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · exact center_in_neighbor_hull hδ hR hRe
    · exact subset_convexHull _ _ ⟨S, hS, hs, Or.inl rfl⟩
    · exact subset_convexHull _ _ ⟨S, hS, hs, Or.inr rfl⟩
  · intro p hp
    obtain ⟨t, ht, hq⟩ := line_near_start isOpen_interior (center_mem_interior hδ hR hRe) p
    obtain ⟨S, hS, hs, hq'⟩ := star_mem.1 (interior_subset hq)
    have hC := (tri_coords hs).1 hq'
    rw [chart_line, chart_center, smul_zero, zero_add] at hC
    exact star_mem.2 ⟨S, hS, hs, (tri_coords hs).2
      ⟨nonneg_of_mul_nonneg_right hC.1 ht.1, nonneg_of_mul_nonneg_right hC.2.1 ht.1,
        chord_supports_hull hδ hS hs hp⟩⟩

private theorem star_interior_off_drawing {δ : ℝ} (hδ : 0 < δ) {T : RhombicTiling δ}
    {e : Plane} : interior (star T e) ⊆ (drawing T.oddGraph)ᶜ := by
  intro p hp hd
  obtain ⟨R, hR, he, hRp⟩ := star_mem.1 (interior_subset hp)
  have hh := star_eq_hull hδ ⟨R, hR, he⟩
  have hs := ((diag_coords he).1 (triangle_drawing hδ hR he hRp hd)).2.2
  obtain ⟨t, ht, hq⟩ := line_near_start isOpen_interior hp (other R e)
  have hb := chord_supports_hull hδ hR he (hh ▸ interior_subset hq)
  rw [chart_line, chart_other] at hb
  change (1 - t) * chart R he p 0 + t * 1 +
    ((1 - t) * chart R he p 1 + t * 1) ≤ 1 at hb
  nlinarith [congrArg (fun z : ℝ => (1 - t) * z) hs, ht.1]

private theorem closure_star_interior {δ : ℝ} (hδ : 0 < δ) {T : RhombicTiling δ}
    {R : Rhombus δ} (hR : R ∈ T.tiles) {e : Plane} (he : EvenAt R e) :
    closure (interior (star T e)) = star T e := by
  have hh := star_eq_hull hδ ⟨R, hR, he⟩
  have hC : Convex ℝ (star T e) := hh ▸ convex_convexHull ℝ (neighbors T e)
  rw [hC.closure_interior_eq_closure_of_nonempty_interior ⟨e, center_mem_interior hδ hR he⟩,
    (star_closed T e).closure_eq]

private theorem component_eq_star {δ : ℝ} (hδ : 0 < δ) {T : RhombicTiling δ}
    {R : Rhombus δ} (hR : R ∈ T.tiles) {e x : Plane} (he : EvenAt R e)
    (hx : x ∈ triangle R e) (hx' : x ∉ drawing T.oddGraph) :
    connectedComponentIn (drawing T.oddGraph)ᶜ x = interior (star T e) := by
  have hi := star_off_drawing_interior hδ (star_mem.2 ⟨R, hR, he, hx⟩) hx'
  have hh := star_eq_hull hδ ⟨R, hR, he⟩
  have hC : Convex ℝ (star T e) := hh ▸ convex_convexHull ℝ (neighbors T e)
  apply Set.Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset isOpen_interior
      ⟨x, mem_connectedComponentIn hx', hi⟩
    intro p hp
    exact star_off_drawing_interior hδ ((closure_star_interior hδ hR he) ▸ hp.1)
      (connectedComponentIn_subset _ _ hp.2)
  · exact hC.interior.isPreconnected.subset_connectedComponentIn hi (star_interior_off_drawing hδ)

private theorem odd_on_frontier {δ : ℝ} (hδ : 0 < δ) {T : RhombicTiling δ}
    {R : Rhombus δ} (hR : R ∈ T.tiles) {e : Plane} (he : EvenAt R e) :
    T.odd ∩ frontier (interior (star T e)) = neighbors T e := by
  rw [← odd_in_star hδ T e]
  unfold frontier
  rw [interior_interior, closure_star_interior hδ hR he]
  ext p
  constructor
  · rintro ⟨ho, hs, _⟩
    exact ⟨ho, hs⟩
  · rintro ⟨ho, hs⟩
    exact ⟨ho, hs, fun hp => star_interior_off_drawing hδ hp (Or.inl ho)⟩

private theorem neighbors_card {δ : ℝ} (hδ : 0 < δ) {T : RhombicTiling δ}
    {R : Rhombus δ} (hR : R ∈ T.tiles) {e : Plane} (he : EvenAt R e)
    (F : Finset Plane) (hF : (↑F : Set Plane) = neighbors T e) : 3 ≤ F.card := by
  classical
  have hp : {R.a, R.c} ⊆ F := by
    intro p hp
    have h : p ∈ ({R.a, R.c} : Set Plane) := by simpa using hp
    show p ∈ (↑F : Set Plane)
    rw [hF]
    exact ⟨R, hR, he, h⟩
  by_contra! hn
  have hcard : ({R.a, R.c} : Finset Plane).card = 2 := by simp [chart_ne_ac R]
  have hf : {R.a, R.c} = F := Finset.eq_of_subset_of_card_le hp (by rw [hcard]; omega)
  have hc := center_in_neighbor_hull hδ hR he
  rw [← hF, ← hf, Finset.coe_insert, Finset.coe_singleton, convexHull_pair] at hc
  have hm := (diag_coords he).1 hc
  norm_num [chart_center] at hm

end OMA.S_mo_128653

open OMA.S_mo_128653

theorem OMA.solution : type_of% @OMA.S_mo_128653.main := by
  intro δ hδ T
  refine ⟨no_crossing hδ T, ?_⟩
  intro x hx
  obtain ⟨R, hR, hxr⟩ := T.cover x
  have hface : ∃ e, EvenAt R e ∧ x ∈ triangle R e := by
    rcases region_split R hxr with h | h
    · exact ⟨R.b, Or.inl rfl, h⟩
    · exact ⟨R.d, Or.inr rfl, h⟩
  obtain ⟨e, he, hxe⟩ := hface
  let F := (neighbors_finite (T := T) e).toFinset
  have hF : (↑F : Set Plane) = neighbors T e := (neighbors_finite e).coe_toFinset
  have hcomp := component_eq_star hδ hR he hxe hx
  refine ⟨F, e, neighbors_card hδ hR he F hF, ?_, ?_, ?_⟩
  · rw [hF, hcomp, odd_on_frontier hδ hR he]
  · rw [hF, hcomp, star_eq_hull hδ ⟨R, hR, he⟩]
  · rw [hF]
    exact neighbors_on_sphere
