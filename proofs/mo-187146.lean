import OMAStatements.S_mo_187146

namespace OMA.P_mo_187146

open Set

section PolytopeBasics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A nonempty convex polytope in a finite-dimensional real normed space `E`. -/
def IsPoly (P : Set E) : Prop :=
  (∃ S : Finset E, P = convexHull ℝ (S : Set E)) ∧ P.Nonempty

/-- The affine dimension of a subset `P ⊆ E`. -/
noncomputable def pdim (P : Set E) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ P)

/-- Extreme points (vertices) of `P`. -/
def pverts (P : Set E) : Set E :=
  P.extremePoints ℝ

/-- Facets (maximal proper faces) of `P`. -/
def pfacets (P : Set E) : Set (Set E) :=
  { F | IsExposed ℝ P F ∧ F ≠ P ∧ ∀ G, IsExposed ℝ P G → F ⊂ G → G = P }

/-- Face poset of `P` in `E`. -/
abbrev PFaceLattice (P : Set E) : Type _ :=
  { F : Set E // IsExposed ℝ P F }

/-- `P` is a pyramid if it has a nonempty facet `F` and a vertex `v ∉ F` such that
`pverts P = pverts F ∪ {v}`. -/
def IsPyramid (P : Set E) : Prop :=
  ∃ F ∈ pfacets P, F.Nonempty ∧ ∃ v ∈ pverts P,
    v ∉ F ∧ pverts P = pverts F ∪ {v}

omit [FiniteDimensional ℝ E] in
lemma isPoly_convex {P : Set E} (hP : IsPoly P) : Convex ℝ P := by
  obtain ⟨⟨S, rfl⟩, -⟩ := hP
  exact convex_convexHull ℝ (S : Set E)

omit [FiniteDimensional ℝ E] in
lemma isPoly_compact {P : Set E} (hP : IsPoly P) : IsCompact P := by
  obtain ⟨⟨S, rfl⟩, -⟩ := hP
  exact S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

omit [FiniteDimensional ℝ E] in
lemma isPoly_closed {P : Set E} (hP : IsPoly P) : IsClosed P :=
  (isPoly_compact hP).isClosed

omit [FiniteDimensional ℝ E] in
lemma pverts_finite {P : Set E} (hP : IsPoly P) : (pverts P).Finite := by
  obtain ⟨⟨S, rfl⟩, -⟩ := hP
  exact S.finite_toSet.subset extremePoints_convexHull_subset

omit [FiniteDimensional ℝ E] in
lemma convexHull_pverts_eq {P : Set E} (hP : IsPoly P) :
    convexHull ℝ (pverts P) = P := by
  have hcl : closure (convexHull ℝ (pverts P)) = P :=
    closure_convexHull_extremePoints (isPoly_compact hP) (isPoly_convex hP)
  have hcomp : IsCompact (convexHull ℝ (pverts P)) :=
    (pverts_finite hP).isCompact_convexHull (𝕜 := ℝ)
  rw [hcomp.isClosed.closure_eq] at hcl
  exact hcl

omit [FiniteDimensional ℝ E] in
lemma pverts_nonempty {P : Set E} (hP : IsPoly P) : (pverts P).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have h0 : P = ∅ := by
    rw [← convexHull_pverts_eq hP, h, convexHull_empty]
  exact hP.2.ne_empty h0

omit [FiniteDimensional ℝ E] in
lemma isExposed_convex {P F : Set E} (hP : Convex ℝ P) (hF : IsExposed ℝ P F) : Convex ℝ F := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact convex_empty
  · obtain ⟨l, rfl⟩ := hF hne
    intro x hx y hy a b ha hb hab
    refine ⟨hP hx.1 hy.1 ha hb hab, fun z hz => ?_⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : a * l z ≤ a * l x := mul_le_mul_of_nonneg_left (hx.2 z hz) ha
    have h2 : b * l z ≤ b * l y := mul_le_mul_of_nonneg_left (hy.2 z hz) hb
    linarith [show (a + b) * l z = l z by rw [hab, one_mul]]

omit [FiniteDimensional ℝ E] in
lemma convex_setOf_le (l : StrongDual ℝ E) (m : ℝ) : Convex ℝ { y : E | l y ≤ m } := by
  intro a ha b hb s t hs ht hst
  change l (s • a + t • b) ≤ m
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 : s * l a ≤ s * m := mul_le_mul_of_nonneg_left ha hs
  have h2 : t * l b ≤ t * m := mul_le_mul_of_nonneg_left hb ht
  linarith [show (s + t) * m = m by rw [hst, one_mul]]

omit [FiniteDimensional ℝ E] in
lemma convex_setOf_ge (l : StrongDual ℝ E) (m : ℝ) : Convex ℝ { y : E | m ≤ l y } := by
  intro a ha b hb s t hs ht hst
  change m ≤ l (s • a + t • b)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 : s * m ≤ s * l a := mul_le_mul_of_nonneg_left ha hs
  have h2 : t * m ≤ t * l b := mul_le_mul_of_nonneg_left hb ht
  linarith [show (s + t) * m = m by rw [hst, one_mul]]

omit [FiniteDimensional ℝ E] in
/-- Every exposed face of `convexHull ℝ S` is the convex hull of `S ∩ F`. -/
lemma face_eq_convexHull_inter {S : Finset E} {P F : Set E}
    (hPS : P = convexHull ℝ (S : Set E)) (hF : IsExposed ℝ P F) :
    F = convexHull ℝ ((S : Set E) ∩ F) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hconvF : Convex ℝ F := isExposed_convex (hPS ▸ convex_convexHull ℝ _) hF
    refine Subset.antisymm ?_ (convexHull_min inter_subset_right hconvF)
    obtain ⟨l, hFl⟩ := hF hne
    intro x hxF
    have hxP : x ∈ convexHull ℝ (S : Set E) := hPS ▸ hF.subset hxF
    rw [convexHull_eq] at hxP
    obtain ⟨ι, t, w, z, hw₀, hw₁, hzS, hcm⟩ := hxP
    have hsum : ∑ i ∈ t, w i * (l x - l (z i)) = 0 := by
      have h1 : l x = ∑ i ∈ t, w i * l (z i) := by
        rw [← hcm, Finset.centerMass_eq_of_sum_1 _ _ hw₁, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul]
      calc ∑ i ∈ t, w i * (l x - l (z i))
          = (∑ i ∈ t, w i) * l x - ∑ i ∈ t, w i * l (z i) := by
            simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        _ = 1 * l x - l x := by rw [hw₁, h1]
        _ = 0 := by ring
    have hnonneg : ∀ i ∈ t, 0 ≤ w i * (l x - l (z i)) := by
      intro i hi
      apply mul_nonneg (hw₀ i hi)
      have hzx : l (z i) ≤ l x := by
        rw [hFl] at hxF
        exact hxF.2 (z i) (hPS ▸ subset_convexHull ℝ (S : Set E) (hzS i hi))
      linarith
    have hzero : ∀ i ∈ t, w i * (l x - l (z i)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
    let t' := t.filter fun i => w i ≠ 0
    have hw₁' : ∑ i ∈ t', w i = 1 := by
      rw [← hw₁]
      exact Finset.sum_filter_of_ne fun i _ hne => hne
    have hcm' : t'.centerMass w z = x := by
      rw [← hcm, Finset.centerMass_eq_of_sum_1 _ _ hw₁, Finset.centerMass_eq_of_sum_1 _ _ hw₁']
      exact Finset.sum_filter_of_ne fun i _ hne => by
        intro h0; exact hne (by simp [h0])
    rw [← hcm']
    refine t'.centerMass_mem_convexHull (fun i hi => hw₀ i (Finset.mem_of_mem_filter i hi))
      (hw₁'.symm ▸ zero_lt_one) (fun i hi => ?_)
    have hit : i ∈ t := Finset.mem_of_mem_filter i hi
    have hwi : w i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hlz : l (z i) = l x := by
      have := hzero i hit
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hwi
      · linarith
    refine ⟨hzS i hit, ?_⟩
    rw [hFl]
    refine ⟨hPS ▸ subset_convexHull ℝ (S : Set E) (hzS i hit), fun y hy => ?_⟩
    rw [hlz]
    rw [hFl] at hxF
    exact hxF.2 y hy

omit [FiniteDimensional ℝ E] in
lemma face_isPoly {P F : Set E} (hP : IsPoly P) (hF : IsExposed ℝ P F) (hne : F.Nonempty) :
    IsPoly F := by
  obtain ⟨⟨S, hPS⟩, -⟩ := hP
  refine ⟨⟨(S.finite_toSet.inter_of_left F).toFinset, ?_⟩, hne⟩
  rw [Finite.coe_toFinset]
  exact face_eq_convexHull_inter hPS hF

omit [FiniteDimensional ℝ E] in
lemma face_pverts {P F : Set E} (hF : IsExposed ℝ P F) :
    pverts F = pverts P ∩ F := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    exact ⟨hF.isExtreme.extremePoints_subset_extremePoints hx, hx.1⟩
  · rintro x ⟨hxP, hxF⟩
    refine ⟨hxF, fun y hy z hz hxyz => hxP.2 (hF.subset hy) (hF.subset hz) hxyz⟩

omit [FiniteDimensional ℝ E] in
lemma face_eq_convexHull_pverts {P F : Set E} (hP : IsPoly P) (hF : IsExposed ℝ P F) :
    F = convexHull ℝ (pverts P ∩ F) := by
  have hPS : P = convexHull ℝ (((pverts_finite hP).toFinset : Finset E) : Set E) := by
    rw [Finite.coe_toFinset]
    exact (convexHull_pverts_eq hP).symm
  have := face_eq_convexHull_inter hPS hF
  simpa [Finite.coe_toFinset] using this

omit [FiniteDimensional ℝ E] in
lemma faces_finite {P : Set E} (hP : IsPoly P) :
    { F : Set E | IsExposed ℝ P F }.Finite := by
  have hinj : Set.InjOn (fun F : Set E => pverts P ∩ F) { F : Set E | IsExposed ℝ P F } := by
    intro F₁ hF₁ F₂ hF₂ heq
    dsimp only at heq
    rw [face_eq_convexHull_pverts hP hF₁, face_eq_convexHull_pverts hP hF₂, heq]
  have hsub : (fun F : Set E => pverts P ∩ F) '' { F : Set E | IsExposed ℝ P F } ⊆
      Set.powerset (pverts P) := by
    rintro _ ⟨F, -, rfl⟩
    exact inter_subset_left
  exact (Set.Finite.powerset (pverts_finite hP)).subset hsub |>.of_finite_image hinj

omit [FiniteDimensional ℝ E] in
lemma pfacets_finite {P : Set E} (hP : IsPoly P) : (pfacets P).Finite :=
  (faces_finite hP).subset fun _ hF => hF.1

omit [FiniteDimensional ℝ E] in
/-- Transitivity of `IsExposed` for polytopes. -/
lemma isExposed_trans {P F G : Set E} (hP : IsPoly P)
    (hF : IsExposed ℝ P F) (hG : IsExposed ℝ F G) :
    IsExposed ℝ P G := by
  intro hGne
  have hFne : F.Nonempty := hGne.mono hG.subset
  obtain ⟨l₁, hFl₁⟩ := hF hFne
  obtain ⟨l₂, hGl₂⟩ := hG hGne
  obtain ⟨x₀, hx₀G⟩ := hGne
  have hx₀F : x₀ ∈ F := hG.subset hx₀G
  have hx₀P : x₀ ∈ P := hF.subset hx₀F
  let m₁ := l₁ x₀
  let m₂ := l₂ x₀
  obtain ⟨⟨S, hPS⟩, -⟩ := hP
  let S' : Finset E := (S.finite_toSet.sdiff (t := F)).toFinset
  have hM_exists : ∃ M : ℝ, 0 < M ∧ ∀ s ∈ S', M * (m₁ - l₁ s) > l₂ s - m₂ := by
    by_cases hS' : S' = ∅
    · exact ⟨1, zero_lt_one, by simp [hS']⟩
    · have hS'ne : S'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS'
      let δ := S'.inf' hS'ne (fun s => m₁ - l₁ s)
      let K := S'.sup' hS'ne (fun s => l₂ s - m₂)
      have hδ : 0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro s hs
        have hs' : s ∈ (S : Set E) ∧ s ∉ F := by simpa [S'] using hs
        have hsP : s ∈ P := hPS ▸ subset_convexHull ℝ (S : Set E) hs'.1
        have hle : l₁ s ≤ m₁ := by
          rw [hFl₁] at hx₀F
          exact hx₀F.2 s hsP
        have hne_eq : l₁ s ≠ m₁ := by
          intro heq
          apply hs'.2
          rw [hFl₁]
          refine ⟨hsP, fun y hy => ?_⟩
          rw [heq]
          rw [hFl₁] at hx₀F
          exact hx₀F.2 y hy
        linarith [lt_of_le_of_ne hle hne_eq]
      refine ⟨max 1 ((K + 1) / δ), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun s hs => ?_⟩
      have h1 : δ ≤ m₁ - l₁ s := Finset.inf'_le _ hs
      have h2 : l₂ s - m₂ ≤ K := Finset.le_sup' (fun s => l₂ s - m₂) hs
      have h3 : (K + 1) / δ ≤ max 1 ((K + 1) / δ) := le_max_right _ _
      have h4 : K + 1 ≤ max 1 ((K + 1) / δ) * δ := by
        rw [div_le_iff₀ hδ] at h3
        exact h3
      have h5 : max 1 ((K + 1) / δ) * δ ≤ max 1 ((K + 1) / δ) * (m₁ - l₁ s) :=
        mul_le_mul_of_nonneg_left h1 (le_trans zero_le_one (le_max_left _ _))
      linarith
  obtain ⟨M, hMpos, hM⟩ := hM_exists
  let l : StrongDual ℝ E := M • l₁ + l₂
  refine ⟨l, ?_⟩
  have hle_on_S : ∀ s ∈ (S : Set E), l s ≤ l x₀ ∧ (l s = l x₀ ↔ s ∈ G) := by
    intro s hsS
    have hsP : s ∈ P := hPS ▸ subset_convexHull ℝ (S : Set E) hsS
    by_cases hsF : s ∈ F
    · have hl₁eq : l₁ s = m₁ := by
        have h1 : l₁ s ≤ m₁ := by rw [hFl₁] at hx₀F; exact hx₀F.2 s hsP
        have h2 : m₁ ≤ l₁ s := by rw [hFl₁] at hsF; exact hsF.2 x₀ hx₀P
        linarith
      have hl₂le : l₂ s ≤ m₂ := by rw [hGl₂] at hx₀G; exact hx₀G.2 s hsF
      refine ⟨by simp [l, hl₁eq, m₁]; linarith, ?_⟩
      constructor
      · intro heq
        have hl₂eq : l₂ s = m₂ := by
          simp only [l, FunLike.coe_add, FunLike.coe_smul,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, hl₁eq] at heq
          linarith
        rw [hGl₂]
        refine ⟨hsF, fun y hy => ?_⟩
        rw [hl₂eq]
        rw [hGl₂] at hx₀G
        exact hx₀G.2 y hy
      · intro hsG
        have hl₂eq : l₂ s = m₂ := by
          have h2 : m₂ ≤ l₂ s := by rw [hGl₂] at hsG; exact hsG.2 x₀ hx₀F
          linarith
        simp [l, hl₁eq, hl₂eq, m₁, m₂]
    · have hsS' : s ∈ S' := by simpa [S'] using ⟨hsS, hsF⟩
      have hstrict : l s < l x₀ := by
        have := hM s hsS'
        simp only [l, FunLike.coe_add, FunLike.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      exact ⟨hstrict.le, ⟨fun h => absurd h hstrict.ne, fun hsG => absurd (hG.subset hsG) hsF⟩⟩
  have hle_on_P : ∀ y ∈ P, l y ≤ l x₀ := by
    intro y hy
    rw [hPS] at hy
    exact convexHull_min (fun s hs => (hle_on_S s hs).1) (convex_setOf_le l (l x₀)) hy
  have hF'_eq : { x ∈ P | ∀ y ∈ P, l y ≤ l x } = { x ∈ P | l x = l x₀ } := by
    ext x
    constructor
    · rintro ⟨hxP, hmax⟩
      exact ⟨hxP, le_antisymm (hle_on_P x hxP) (hmax x₀ hx₀P)⟩
    · rintro ⟨hxP, heq⟩
      exact ⟨hxP, fun y hy => heq ▸ hle_on_P y hy⟩
  rw [hF'_eq]
  have hexp_l : IsExposed ℝ P { x ∈ P | l x = l x₀ } := by
    rw [← hF'_eq]
    exact ContinuousLinearMap.toExposed.isExposed
  rw [face_eq_convexHull_inter hPS hexp_l]
  have hG_conv : G = convexHull ℝ ((S : Set E) ∩ G) := by
    have hF_conv : F = convexHull ℝ ((S : Set E) ∩ F) := face_eq_convexHull_inter hPS hF
    let SF : Finset E := (S.finite_toSet.inter_of_left F).toFinset
    have hSF : F = convexHull ℝ (SF : Set E) := by
      rw [Finite.coe_toFinset]
      exact hF_conv
    have := face_eq_convexHull_inter hSF hG
    rw [Finite.coe_toFinset] at this
    convert this using 2
    ext s
    exact ⟨fun ⟨hsS, hsG⟩ => ⟨⟨hsS, hG.subset hsG⟩, hsG⟩, fun ⟨⟨hsS, _⟩, hsG⟩ => ⟨hsS, hsG⟩⟩
  rw [hG_conv]
  congr 1
  ext s
  constructor
  · rintro ⟨hsS, hsG⟩
    exact ⟨hsS, hPS ▸ subset_convexHull ℝ (S : Set E) hsS, (hle_on_S s hsS).2.mpr hsG⟩
  · rintro ⟨hsS, _, hls⟩
    exact ⟨hsS, (hle_on_S s hsS).2.mp hls⟩

omit [FiniteDimensional ℝ E] in
lemma isExposed_singleton_of_mem_pverts {P : Set E} (hP : IsPoly P) {v : E} (hv : v ∈ pverts P) :
    IsExposed ℝ P {v} := by
  intro _
  let V' : Set E := pverts P \ {v}
  have hv_not_mem : v ∉ convexHull ℝ V' := by
    have hci : ConvexIndependent ℝ ((↑) : pverts P → E) :=
      (isPoly_convex hP).convexIndependent_extremePoints
    rw [convexIndependent_set_iff_notMem_convexHull_sdiff] at hci
    exact hci v hv
  have hcomp : IsCompact (convexHull ℝ V') :=
    ((pverts_finite hP).subset sdiff_subset).isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨l, u, hlu, huv⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ V') hcomp.isClosed hv_not_mem
  refine ⟨l, ?_⟩
  have hle_V : ∀ w ∈ pverts P, l w ≤ l v ∧ (l w = l v ↔ w = v) := by
    intro w hw
    by_cases hwv : w = v
    · subst hwv; exact ⟨le_rfl, ⟨fun _ => rfl, fun _ => rfl⟩⟩
    · have hwV' : w ∈ V' := ⟨hw, hwv⟩
      have hlt : l w < l v := lt_trans (hlu w (subset_convexHull ℝ V' hwV')) huv
      exact ⟨hlt.le, ⟨fun h => absurd h hlt.ne, fun h => absurd h hwv⟩⟩
  have hle_P : ∀ y ∈ P, l y ≤ l v := by
    intro y hy
    rw [← convexHull_pverts_eq hP] at hy
    exact convexHull_min (fun w hw => (hle_V w hw).1) (convex_setOf_le l (l v)) hy
  have hEq : { x ∈ P | ∀ y ∈ P, l y ≤ l x } = { x ∈ P | l x = l v } := by
    ext x
    constructor
    · rintro ⟨hxP, hmax⟩
      exact ⟨hxP, le_antisymm (hle_P x hxP) (hmax v hv.1)⟩
    · rintro ⟨hxP, heq⟩
      exact ⟨hxP, fun y hy => heq ▸ hle_P y hy⟩
  rw [hEq]
  have hexp : IsExposed ℝ P { x ∈ P | l x = l v } := by
    rw [← hEq]; exact ContinuousLinearMap.toExposed.isExposed
  have hconv := face_eq_convexHull_pverts hP hexp
  rw [hconv]
  have hinter : pverts P ∩ { x ∈ P | l x = l v } = {v} := by
    ext w
    constructor
    · rintro ⟨hw, _, hlw⟩
      exact (hle_V w hw).2.mp hlw
    · rintro rfl
      exact ⟨hv, hv.1, rfl⟩
  rw [hinter, convexHull_singleton]

omit [FiniteDimensional ℝ E] in
lemma vectorSpan_convexHull_eq (s : Set E) : vectorSpan ℝ (convexHull ℝ s) = vectorSpan ℝ s := by
  rw [← direction_affineSpan, ← direction_affineSpan, affineSpan_convexHull]

lemma pdim_add_one_le_pverts_ncard {P : Set E} (hP : IsPoly P) :
    pdim P + 1 ≤ (pverts P).ncard := by
  obtain ⟨v₀, hv₀⟩ := pverts_nonempty hP
  have hvs : vectorSpan ℝ P = vectorSpan ℝ (pverts P) := by
    calc vectorSpan ℝ P = vectorSpan ℝ (convexHull ℝ (pverts P)) := by rw [convexHull_pverts_eq hP]
      _ = vectorSpan ℝ (pverts P) := vectorSpan_convexHull_eq (pverts P)
  have hle_span : vectorSpan ℝ (pverts P) ≤
      Submodule.span ℝ ((fun v => v - v₀) '' (pverts P \ {v₀})) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hmem : ∀ x ∈ pverts P,
        x - v₀ ∈ Submodule.span ℝ ((fun v => v - v₀) '' (pverts P \ {v₀})) := by
      intro x hx
      by_cases hxv : x = v₀
      · subst hxv; simp
      · exact Submodule.subset_span ⟨x, ⟨hx, hxv⟩, rfl⟩
    change a -ᵥ b ∈ Submodule.span ℝ ((fun v => v - v₀) '' (pverts P \ {v₀}))
    have hsub : a -ᵥ b = (a - v₀) - (b - v₀) := by simp [vsub_eq_sub]
    rw [hsub]
    exact Submodule.sub_mem _ (hmem a ha) (hmem b hb)
  have hfin_diff : (pverts P \ {v₀}).Finite := (pverts_finite hP).sdiff
  have hrank : Module.finrank ℝ (vectorSpan ℝ P) ≤ (pverts P \ {v₀}).ncard := by
    rw [hvs]
    calc Module.finrank ℝ (vectorSpan ℝ (pverts P))
        ≤ Module.finrank ℝ (Submodule.span ℝ ((fun v => v - v₀) '' (pverts P \ {v₀}))) :=
          Submodule.finrank_mono hle_span
      _ ≤ ((fun v => v - v₀) '' (pverts P \ {v₀})).ncard := by
          let t := (hfin_diff.image (fun v => v - v₀)).toFinset
          have ht : (t : Set E) = (fun v => v - v₀) '' (pverts P \ {v₀}) := Finite.coe_toFinset _
          rw [← ht, Set.ncard_coe_finset]
          exact finrank_span_finset_le_card t
      _ ≤ (pverts P \ {v₀}).ncard := Set.ncard_image_le hfin_diff
  have hcard : (pverts P \ {v₀}).ncard + 1 = (pverts P).ncard := by
    rw [Set.ncard_sdiff_singleton_add_one hv₀ (pverts_finite hP)]
  change Module.finrank ℝ (vectorSpan ℝ P) + 1 ≤ (pverts P).ncard
  omega

lemma pdim_eq_zero_iff {P : Set E} (hP : IsPoly P) :
    pdim P = 0 ↔ ∃ v, P = {v} := by
  constructor
  · intro h0
    have hbot : vectorSpan ℝ P = ⊥ := Submodule.finrank_eq_zero.mp h0
    obtain ⟨v, hv⟩ := hP.2
    refine ⟨v, Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.mpr hv)⟩
    have : x -ᵥ v ∈ vectorSpan ℝ P := vsub_mem_vectorSpan ℝ hx hv
    rw [hbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at this
    exact this
  · rintro ⟨v, rfl⟩
    simp [pdim, vectorSpan_singleton]

omit [FiniteDimensional ℝ E] in
lemma exists_strongDual_apply_eq_one {u : E} (hu : u ≠ 0) :
    ∃ l : StrongDual ℝ E, l u = 1 := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_point (E := E) hu.symm
  rw [map_zero] at hf
  refine ⟨(f u)⁻¹ • f, ?_⟩
  simp [inv_mul_cancel₀ (ne_of_gt hf)]

lemma pdim_eq_one_isPyramid {P : Set E} (hP : IsPoly P) (h1 : pdim P = 1) :
    IsPyramid P := by
  obtain ⟨v₀, hv₀⟩ := hP.2
  have hdim : Module.finrank ℝ (vectorSpan ℝ P) = 1 := h1
  have hne_bot : vectorSpan ℝ P ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hdim; omega
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hspan_u : Submodule.span ℝ {u} = vectorSpan ℝ P := by
    refine Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hu_mem) ?_
    rw [finrank_span_singleton hu_ne, hdim]
  obtain ⟨l, hlu⟩ := exists_strongDual_apply_eq_one hu_ne
  have hx_eq : ∀ x ∈ P, x = v₀ + (l x - l v₀) • u := by
    intro x hx
    have hmem : x - v₀ ∈ Submodule.span ℝ {u} := by
      rw [hspan_u]
      exact vsub_mem_vectorSpan ℝ hx hv₀
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hlc : c = l x - l v₀ := by
      have := congrArg l hc
      simp [map_sub, map_smul, hlu] at this
      linarith
    rw [← hlc, hc]; abel
  let S : Finset E := (pverts_finite hP).toFinset
  have hSne : S.Nonempty := by
    obtain ⟨x, hx⟩ := pverts_nonempty hP
    exact ⟨x, (Finite.mem_toFinset _).mpr hx⟩
  obtain ⟨a, haS, ha_min⟩ := S.exists_min_image l hSne
  obtain ⟨b, hbS, hb_max⟩ := S.exists_max_image l hSne
  have haV : a ∈ pverts P := (Finite.mem_toFinset _).mp haS
  have hbV : b ∈ pverts P := (Finite.mem_toFinset _).mp hbS
  have hlab : l a < l b := by
    by_contra hle
    have hge : l b ≤ l a := not_lt.mp hle
    have hall : ∀ x ∈ P, x = a := by
      intro x hx
      have hconv := (convexHull_pverts_eq hP) ▸ hx
      have hle_x : l x ≤ l b :=
        convexHull_min (fun w hw => hb_max w ((Finite.mem_toFinset _).mpr hw))
          (convex_setOf_le l (l b)) hconv
      have hge_x : l a ≤ l x :=
        convexHull_min (fun w hw => ha_min w ((Finite.mem_toFinset _).mpr hw))
          (convex_setOf_ge l (l a)) hconv
      have hlx : l x = l a := by linarith
      rw [hx_eq x hx, hx_eq a haV.1, hlx]
    have hPeq : P = {a} := Subset.antisymm hall (singleton_subset_iff.mpr haV.1)
    have h0 : pdim P = 0 := (pdim_eq_zero_iff hP).mpr ⟨a, hPeq⟩
    omega
  have hab : a ≠ b := fun h => by subst h; exact lt_irrefl _ hlab
  have hP_seg : P = convexHull ℝ ({a, b} : Set E) := by
    refine Subset.antisymm ?_ (convexHull_min (pair_subset haV.1 hbV.1) (isPoly_convex hP))
    intro x hx
    have hconv := (convexHull_pverts_eq hP) ▸ hx
    have hle_x : l x ≤ l b :=
      convexHull_min (fun w hw => hb_max w ((Finite.mem_toFinset _).mpr hw))
        (convex_setOf_le l (l b)) hconv
    have hge_x : l a ≤ l x :=
      convexHull_min (fun w hw => ha_min w ((Finite.mem_toFinset _).mpr hw))
        (convex_setOf_ge l (l a)) hconv
    let t : ℝ := (l x - l a) / (l b - l a)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hcomb : (1 - t) • a + t • b = x := by
      rw [hx_eq a haV.1, hx_eq b hbV.1, hx_eq x hx]
      have hsub : l b - l a ≠ 0 := ne_of_gt (by linarith)
      have hscalar : (1 - t) * (l a - l v₀) + t * (l b - l v₀) = l x - l v₀ := by
        dsimp [t]; field_simp [hsub]; ring
      calc (1 - t) • (v₀ + (l a - l v₀) • u) + t • (v₀ + (l b - l v₀) • u)
          = ((1 - t) + t) • v₀ + ((1 - t) * (l a - l v₀) + t * (l b - l v₀)) • u := by
            simp only [smul_add, smul_smul, add_smul]; abel
        _ = v₀ + (l x - l v₀) • u := by rw [sub_add_cancel, one_smul, hscalar]
    rw [← hcomb]
    exact convex_convexHull ℝ ({a, b} : Set E)
      (subset_convexHull ℝ _ (mem_insert a {b}))
      (subset_convexHull ℝ _ (mem_insert_of_mem a rfl))
      (by linarith) ht0 (by ring)
  have hVeq : pverts P = {a, b} := by
    refine Subset.antisymm ?_ (pair_subset haV hbV)
    rw [pverts, hP_seg]
    exact extremePoints_convexHull_subset
  have ha_facet : {a} ∈ pfacets P := by
    refine ⟨isExposed_singleton_of_mem_pverts hP haV, ?_, ?_⟩
    · intro heq
      have hb_in : b ∈ ({a} : Set E) := heq ▸ hbV.1
      exact hab hb_in.symm
    · intro G hG haG
      obtain ⟨y, hyG, hya⟩ := Set.exists_of_ssubset haG
      have hsubG : pverts P ∩ G = {a, b} := by
        refine Subset.antisymm (inter_subset_left.trans hVeq.subset) ?_
        have hnot_sub : ¬ (pverts P ∩ G ⊆ {a}) := by
          intro hsub
          have hy_in : y ∈ ({a} : Set E) := by
            have := face_eq_convexHull_pverts hP hG
            rw [this] at hyG
            exact (convexHull_mono hsub hyG) |> (by simpa using ·)
          exact hya hy_in
        rw [hVeq] at hnot_sub ⊢
        have hbG : b ∈ G := by
          by_contra hbG
          apply hnot_sub
          rintro z ⟨rfl | rfl, hzG⟩
          · exact rfl
          · exact absurd hzG hbG
        have haG' : a ∈ G := haG.1 rfl
        rintro z (rfl | rfl)
        · exact ⟨Or.inl rfl, haG'⟩
        · exact ⟨Or.inr rfl, hbG⟩
      rw [face_eq_convexHull_pverts hP hG, hsubG, hP_seg]
  refine ⟨{a}, ha_facet, singleton_nonempty a, b, hbV, ?_, ?_⟩
  · exact fun h => hab h.symm
  · rw [hVeq, face_pverts ha_facet.1, hVeq]
    ext x; simp; tauto

/-! ### Section 2: Centered Polytopes, Weyl-Minkowski, Facets, Diamond Property, Pyramids -/

/-- If `U < W` are subspaces of `E`, there is a `StrongDual ℝ E` vanishing on `U` and nonzero on `W`. -/
lemma exists_dual_eq_zero_on_ne_zero_on {U W : Submodule ℝ E} (hUW : U < W) :
    ∃ h : StrongDual ℝ E, (∀ u ∈ U, h u = 0) ∧ ∃ w ∈ W, h w ≠ 0 := by
  obtain ⟨w, hwW, hwU⟩ := SetLike.exists_of_lt hUW
  obtain ⟨h, t, hlt, htw⟩ := geometric_hahn_banach_closed_point U.convex
    (Submodule.closed_of_finiteDimensional U) hwU
  have hzero : ∀ u ∈ U, h u = 0 := by
    intro u hu
    by_contra hne
    have h1 : h ((t / h u) • u) < t := hlt _ (U.smul_mem _ hu)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h1
    exact lt_irrefl _ h1
  have ht0 : 0 < t := by
    have := hlt 0 U.zero_mem
    rwa [map_zero] at this
  exact ⟨h, hzero, w, hwW, ne_of_gt (lt_trans ht0 htw)⟩

/-- Translation by `-c`. -/
def shift (c : E) (s : Set E) : Set E := (fun x => x - c) '' s

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma mem_shift_iff (c : E) (s : Set E) (x : E) : x ∈ shift c s ↔ x + c ∈ s := by
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro hx; exact ⟨x + c, hx, by abel⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma shift_shift (c : E) (s : Set E) : shift (-c) (shift c s) = s := by
  ext x
  rw [mem_shift_iff, mem_shift_iff, add_assoc, neg_add_cancel, add_zero]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma shift_neg_shift (c : E) (s : Set E) : shift c (shift (-c) s) = s := by
  ext x
  rw [mem_shift_iff, mem_shift_iff, add_assoc, add_neg_cancel, add_zero]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma shift_injective (c : E) : Function.Injective (shift c) := by
  intro s₁ s₂ h
  have := congrArg (shift (-c)) h
  simpa [shift_shift] using this

omit [FiniteDimensional ℝ E] in
lemma shift_convexHull (c : E) (s : Set E) :
    shift c (convexHull ℝ s) = convexHull ℝ (shift c s) := by
  let f : E →ᵃ[ℝ] E := AffineMap.const ℝ E (-c) + AffineMap.id ℝ E
  have hf : ∀ x, f x = x - c := fun x => by simp [f, sub_eq_neg_add]
  have h1 : shift c (convexHull ℝ s) = f '' convexHull ℝ s := by
    ext x; simp [shift, hf]
  have h2 : shift c s = f '' s := by
    ext x; simp [shift, hf]
  rw [h1, h2, AffineMap.image_convexHull]

omit [FiniteDimensional ℝ E] in
lemma shift_isPoly (c : E) {P : Set E} (hP : IsPoly P) : IsPoly (shift c P) := by
  classical
  obtain ⟨⟨S, rfl⟩, hne⟩ := hP
  refine ⟨⟨S.image (· - c), ?_⟩, hne.image _⟩
  rw [shift_convexHull]
  simp [shift, Finset.coe_image]

omit [FiniteDimensional ℝ E] in
lemma shift_vectorSpan (c : E) (P : Set E) : vectorSpan ℝ (shift c P) = vectorSpan ℝ P := by
  rw [vectorSpan_def, vectorSpan_def]
  congr 1
  ext v
  simp only [mem_vsub, shift, mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, by simp [vsub_eq_sub]⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a - c, ⟨a, ha, rfl⟩, b - c, ⟨b, hb, rfl⟩, by simp [vsub_eq_sub]⟩

omit [FiniteDimensional ℝ E] in
lemma shift_pdim (c : E) (P : Set E) : pdim (shift c P) = pdim P := by
  unfold pdim
  rw [shift_vectorSpan]

omit [FiniteDimensional ℝ E] in
lemma shift_isExposed (c : E) {P F : Set E} :
    IsExposed ℝ (shift c P) (shift c F) ↔ IsExposed ℝ P F := by
  constructor
  · intro h hFne
    obtain ⟨l, hl⟩ := h (hFne.image _)
    refine ⟨l, ?_⟩
    ext x
    have hx : x - c ∈ shift c F ↔ x - c ∈ { y ∈ shift c P | ∀ z ∈ shift c P, l z ≤ l y } := by
      rw [hl]
    simp only [mem_shift_iff, sub_add_cancel, mem_ofPred_eq] at hx
    rw [hx]
    constructor
    · rintro ⟨hxP, hmax⟩
      refine ⟨hxP, fun y hy => ?_⟩
      have := hmax (y - c) (by simpa using hy)
      simp only [map_sub] at this
      linarith
    · rintro ⟨hxP, hmax⟩
      refine ⟨hxP, fun z hz => ?_⟩
      have := hmax (z + c) hz
      have hsub : l z = l (z + c) - l c := by rw [map_add]; ring
      rw [hsub, map_sub]
      linarith
  · intro h hne
    have hFne : F.Nonempty := by
      obtain ⟨_, ⟨x, hx, rfl⟩⟩ := hne
      exact ⟨x, hx⟩
    obtain ⟨l, hl⟩ := h hFne
    refine ⟨l, ?_⟩
    ext x
    rw [mem_shift_iff, hl]
    simp only [mem_ofPred_eq, mem_shift_iff]
    constructor
    · rintro ⟨hxP, hmax⟩
      refine ⟨hxP, fun z hz => ?_⟩
      have := hmax (z + c) hz
      rw [map_add, map_add] at this
      linarith
    · rintro ⟨hxP, hmax⟩
      refine ⟨hxP, fun y hy => ?_⟩
      have := hmax (y - c) (by simpa using hy)
      rw [map_sub] at this
      rw [map_add]
      linarith

omit [FiniteDimensional ℝ E] in
lemma shift_pverts (c : E) (P : Set E) : pverts (shift c P) = shift c (pverts P) := by
  ext x
  rw [mem_shift_iff]
  simp only [pverts, extremePoints, mem_ofPred_eq, mem_shift_iff]
  constructor
  · rintro ⟨hxP, h⟩
    refine ⟨hxP, fun a ha b hb hab => ?_⟩
    have h1 : x ∈ openSegment ℝ (a - c) (b - c) := by
      rcases hab with ⟨s, t, hs, ht, hst, heq⟩
      have hcomb : s • (a - c) + t • (b - c) = x := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, heq, ← add_smul, hst, one_smul, add_sub_cancel_right]
      exact ⟨s, t, hs, ht, hst, hcomb⟩
    have := h (by simpa using ha) (by simpa using hb) h1
    exact eq_add_of_sub_eq this
  · rintro ⟨hxP, h⟩
    refine ⟨hxP, fun a ha b hb hab => ?_⟩
    have h1 : x + c ∈ openSegment ℝ (a + c) (b + c) := by
      rcases hab with ⟨s, t, hs, ht, hst, heq⟩
      have hcomb : s • (a + c) + t • (b + c) = x + c := by
        rw [smul_add, smul_add, add_add_add_comm, heq, ← add_smul, hst, one_smul]
      exact ⟨s, t, hs, ht, hst, hcomb⟩
    have := h ha hb h1
    exact add_right_cancel this

omit [FiniteDimensional ℝ E] in
lemma shift_pfacets (c : E) {P F : Set E} :
    shift c F ∈ pfacets (shift c P) ↔ F ∈ pfacets P := by
  constructor
  · rintro ⟨hExp, hne, hmax⟩
    refine ⟨(shift_isExposed c).mp hExp, fun h => hne (by rw [h]), fun G hG hFG => ?_⟩
    have hG' : IsExposed ℝ (shift c P) (shift c G) := (shift_isExposed c).mpr hG
    have hFG' : shift c F ⊂ shift c G := by
      refine ⟨image_mono hFG.1, fun hsub => hFG.2 ?_⟩
      intro x hx
      have : x - c ∈ shift c F := hsub ⟨x, hx, rfl⟩
      rw [mem_shift_iff, sub_add_cancel] at this
      exact this
    exact shift_injective c (hmax (shift c G) hG' hFG')
  · rintro ⟨hExp, hne, hmax⟩
    refine ⟨(shift_isExposed c).mpr hExp, fun h => hne (shift_injective c h), fun G hG hFG => ?_⟩
    let G₀ := shift (-c) G
    have hGeq : shift c G₀ = G := shift_neg_shift c G
    have hG₀ : IsExposed ℝ P G₀ := (shift_isExposed c).mp (hGeq.symm ▸ hG)
    have hFG₀ : F ⊂ G₀ := by
      refine ⟨fun x hx => ?_, fun hsub => hFG.2 ?_⟩
      · have : x - c ∈ G := hFG.1 ⟨x, hx, rfl⟩
        exact ⟨x - c, this, by abel⟩
      · rintro y hy
        have : y + c ∈ G₀ := ⟨y, hy, by abel⟩
        exact ⟨y + c, hsub this, by abel⟩
    have hG₀P : G₀ = P := hmax G₀ hG₀ hFG₀
    rw [← hGeq, hG₀P]

/-- Centered polytope: `P = convexHull ℝ S₀` with `∑ s ∈ S₀, s = 0` and `S₀.Nonempty`. -/
structure Centered (P : Set E) where
  S : Finset E
  hS_ne : S.Nonempty
  hPS : P = convexHull ℝ (S : Set E)
  hsum : ∑ s ∈ S, s = 0

omit [FiniteDimensional ℝ E] in
lemma exists_centered {P : Set E} (hP : IsPoly P) :
    ∃ c : E, Nonempty (Centered (shift c P)) := by
  classical
  let S : Finset E := (pverts_finite hP).toFinset
  have hSne : S.Nonempty := by
    obtain ⟨x, hx⟩ := pverts_nonempty hP
    exact ⟨x, (Finite.mem_toFinset _).mpr hx⟩
  let c : E := (S.card : ℝ)⁻¹ • ∑ s ∈ S, s
  refine ⟨c, ⟨⟨S.image (· - c), hSne.image _, ?_, ?_⟩⟩⟩
  · rw [← convexHull_pverts_eq hP, shift_convexHull]
    have hSset : (S : Set E) = pverts P := Finite.coe_toFinset _
    rw [← hSset]
    simp [shift, Finset.coe_image]
  · rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_smul_eq_nsmul ℝ S.card c |>.symm]
    have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hSne).ne'
    simp [c, smul_smul, mul_inv_cancel₀ hcard]

omit [FiniteDimensional ℝ E] in
lemma centered_zero_mem {P : Set E} (C : Centered P) : (0 : E) ∈ P := by
  rw [C.hPS]
  have hpos : (0 : ℝ) < (C.S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr C.hS_ne)
  have hcm : C.S.centerMass (fun _ => (1 : ℝ)) id = 0 := by
    simp [Finset.centerMass, C.hsum]
  rw [← hcm]
  exact C.S.centerMass_mem_convexHull (fun _ _ => zero_le_one) (by simpa using hpos) (fun _ hs => hs)

omit [FiniteDimensional ℝ E] in
lemma centered_subset_span {P : Set E} (C : Centered P) :
    P ⊆ (Submodule.span ℝ (C.S : Set E) : Set E) := by
  intro x hx
  rw [C.hPS] at hx
  exact convexHull_min Submodule.subset_span (Submodule.span ℝ (C.S : Set E)).convex hx

omit [FiniteDimensional ℝ E] in
lemma centered_vectorSpan_eq_span {P : Set E} (C : Centered P) :
    vectorSpan ℝ P = Submodule.span ℝ (C.S : Set E) := by
  have h0P : (0 : E) ∈ P := centered_zero_mem C
  have hvs : vectorSpan ℝ P = Submodule.span ℝ P := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
    · rw [Submodule.span_le]
      intro x hx
      have : x -ᵥ (0 : E) ∈ vectorSpan ℝ P := vsub_mem_vectorSpan ℝ hx h0P
      simpa using this
  rw [hvs]
  refine le_antisymm (Submodule.span_le.mpr (centered_subset_span C)) ?_
  refine Submodule.span_mono ?_
  intro s hs
  rw [C.hPS]
  exact subset_convexHull ℝ (C.S : Set E) hs

omit [FiniteDimensional ℝ E] in
/-- Barycenter positivity: any `StrongDual` that does not vanish on `span S` is strictly
positive on some `s ∈ S`. -/
lemma centered_exists_pos {P : Set E} (C : Centered P) {l : StrongDual ℝ E}
    (hl : ∃ w ∈ Submodule.span ℝ (C.S : Set E), l w ≠ 0) :
    ∃ s ∈ C.S, 0 < l s := by
  by_contra hno
  push Not at hno
  have hsum : ∑ s ∈ C.S, l s = 0 := by
    rw [← map_sum, C.hsum, map_zero]
  have hneg_sum : ∑ s ∈ C.S, (-l s) = 0 := by
    rw [Finset.sum_neg_distrib, hsum, neg_zero]
  have hall_zero : ∀ s ∈ C.S, l s = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun s hs => neg_nonneg.mpr (hno s hs))).mp hneg_sum
    intro s hs
    linarith [this s hs]
  obtain ⟨w, hw, hlw⟩ := hl
  have : l w = 0 := by
    have hle : Submodule.span ℝ (C.S : Set E) ≤ LinearMap.ker l.toLinearMap := by
      rw [Submodule.span_le]
      intro s hs
      exact hall_zero s hs
    exact hle hw
  exact hlw this

omit [FiniteDimensional ℝ E] in
lemma centered_isPoly {P : Set E} (C : Centered P) : IsPoly P :=
  ⟨⟨C.S, C.hPS⟩, ⟨0, centered_zero_mem C⟩⟩

/-- Dimension identity for a nonempty face `F = {x ∈ P | l x = 1}` (where `0 ∉ aff F`). -/
lemma span_finrank_eq_pdim_add_one {F : Set E} (hFne : F.Nonempty)
    {l : StrongDual ℝ E} (hl : ∀ x ∈ F, l x = 1) :
    Module.finrank ℝ (Submodule.span ℝ F) = pdim F + 1 := by
  obtain ⟨x₀, hx₀⟩ := hFne
  have hspan_eq : Submodule.span ℝ F = vectorSpan ℝ F ⊔ Submodule.span ℝ {x₀} := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      intro x hx
      have h1 : x - x₀ ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hx hx₀
      have h2 : x₀ ∈ Submodule.span ℝ {x₀} := Submodule.subset_span rfl
      have hsum : x = (x - x₀) + x₀ := by abel
      rw [hsum]
      exact Submodule.add_mem_sup h1 h2
    · refine sup_le ?_ (Submodule.span_mono (singleton_subset_iff.mpr hx₀))
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
  have hker : ∀ u ∈ vectorSpan ℝ F, l u = 0 := by
    intro u hu
    have hle : vectorSpan ℝ F ≤ LinearMap.ker l.toLinearMap := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      change l (a - b) = 0
      rw [map_sub, hl a ha, hl b hb, sub_self]
    exact hle hu
  have hdisj : Disjoint (vectorSpan ℝ F) (Submodule.span ℝ {x₀}) := by
    rw [Submodule.disjoint_def]
    intro y hy₁ hy₂
    rw [Submodule.mem_span_singleton] at hy₂
    obtain ⟨c, rfl⟩ := hy₂
    have h0 : l (c • x₀) = 0 := hker _ hy₁
    rw [map_smul, smul_eq_mul, hl x₀ hx₀, mul_one] at h0
    simp [h0]
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0; have := hl x₀ hx₀; rw [h0, map_zero] at this; norm_num at this
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ F) (Submodule.span ℝ {x₀})
  have hinf : (vectorSpan ℝ F ⊓ Submodule.span ℝ {x₀} : Submodule ℝ E) = ⊥ := hdisj.eq_bot
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hx₀_ne] at hsum
  rw [hspan_eq, hsum]
  rfl

/-- Pivot step for centered polytopes: given `l ≤ 1` on `S`, and `h` vanishing on `S_l`
with `h ≠ 0` on `span S`, pivot `l' = l + t₀ • h` to strictly increase `finrank (span S_l)`. -/
lemma centered_pivot {P : Set E} (C : Centered P) {l h : StrongDual ℝ E}
    (hl : ∀ s ∈ C.S, l s ≤ 1)
    (hh_zero : ∀ s ∈ C.S, l s = 1 → h s = 0)
    (hh_pos : ∃ s ∈ C.S, 0 < h s) :
    ∃ t₀ : ℝ, 0 < t₀ ∧
      let l' : StrongDual ℝ E := l + t₀ • h
      (∀ s ∈ C.S, l' s ≤ 1) ∧
      (∀ s ∈ C.S, l s = 1 → l' s = 1) ∧
      (∃ s₀ ∈ C.S, 0 < h s₀ ∧ l' s₀ = 1) ∧
      Module.finrank ℝ (Submodule.span ℝ { s : E | s ∈ C.S ∧ l s = 1 }) <
        Module.finrank ℝ (Submodule.span ℝ { s : E | s ∈ C.S ∧ l' s = 1 }) := by
  classical
  let Pos : Finset E := C.S.filter (fun s => 0 < h s)
  have hPos_ne : Pos.Nonempty := by
    obtain ⟨s, hs, hhs⟩ := hh_pos
    exact ⟨s, Finset.mem_filter.mpr ⟨hs, hhs⟩⟩
  obtain ⟨s₀, hs₀Pos, hs₀_min⟩ := Pos.exists_min_image (fun s => (1 - l s) / h s) hPos_ne
  have hs₀S : s₀ ∈ C.S := (Finset.mem_filter.mp hs₀Pos).1
  have hhs₀ : 0 < h s₀ := (Finset.mem_filter.mp hs₀Pos).2
  have hls₀_lt : l s₀ < 1 := by
    have hle := hl s₀ hs₀S
    have hne : l s₀ ≠ 1 := fun heq => (ne_of_gt hhs₀) (hh_zero s₀ hs₀S heq)
    exact lt_of_le_of_ne hle hne
  let t₀ : ℝ := (1 - l s₀) / h s₀
  have ht₀ : 0 < t₀ := div_pos (by linarith) hhs₀
  let l' : StrongDual ℝ E := l + t₀ • h
  have hl'_le : ∀ s ∈ C.S, l' s ≤ 1 := by
    intro s hs
    simp only [l', FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hhs : 0 < h s
    · have hsPos : s ∈ Pos := Finset.mem_filter.mpr ⟨hs, hhs⟩
      have hmin : t₀ ≤ (1 - l s) / h s := hs₀_min s hsPos
      have hmul : t₀ * h s ≤ 1 - l s := (le_div_iff₀ hhs).mp hmin
      linarith
    · have hle0 : h s ≤ 0 := not_lt.mp hhs
      nlinarith [hl s hs]
  have hl'_keep : ∀ s ∈ C.S, l s = 1 → l' s = 1 := by
    intro s hs hls
    simp only [l', FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hh_zero s hs hls, mul_zero, add_zero, hls]
  have hl's₀ : l' s₀ = 1 := by
    simp only [l', FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, t₀]
    rw [div_mul_cancel₀ _ (ne_of_gt hhs₀)]
    ring
  have hsub : Submodule.span ℝ { s : E | s ∈ C.S ∧ l s = 1 } <
      Submodule.span ℝ { s : E | s ∈ C.S ∧ l' s = 1 } := by
    refine lt_of_le_of_ne (Submodule.span_mono fun s ⟨hs, hls⟩ => ⟨hs, hl'_keep s hs hls⟩) ?_
    intro heq
    have hs₀_in : s₀ ∈ Submodule.span ℝ { s : E | s ∈ C.S ∧ l s = 1 } := by
      rw [heq]; exact Submodule.subset_span ⟨hs₀S, hl's₀⟩
    have hker : Submodule.span ℝ { s : E | s ∈ C.S ∧ l s = 1 } ≤ LinearMap.ker h.toLinearMap := by
      rw [Submodule.span_le]
      rintro s ⟨hs, hls⟩
      exact hh_zero s hs hls
    have : h s₀ = 0 := hker hs₀_in
    linarith
  exact ⟨t₀, ht₀, hl'_le, hl'_keep, ⟨s₀, hs₀S, hhs₀, hl's₀⟩, Submodule.finrank_lt_finrank_of_lt hsub⟩

/-- Repeated pivoting: given `l ≤ 1` on `S`, pivot to `l'` with `l' ≤ 1` on `S`,
preserving `{s ∈ S | l s = 1}`, preserving `l z ≤ l' z`, and achieving
`finrank (span {s ∈ S | l' s = 1}) = pdim P`. -/
lemma centered_pivot_to_full {P : Set E} (C : Centered P) (z : E) :
    ∀ k : ℕ, ∀ l : StrongDual ℝ E,
      (∀ s ∈ C.S, l s ≤ 1) →
      pdim P - Module.finrank ℝ (Submodule.span ℝ { s : E | s ∈ C.S ∧ l s = 1 }) ≤ k →
      ∃ l' : StrongDual ℝ E,
        (∀ s ∈ C.S, l' s ≤ 1) ∧
        (∀ s ∈ C.S, l s = 1 → l' s = 1) ∧
        l z ≤ l' z ∧
        Module.finrank ℝ (Submodule.span ℝ { s : E | s ∈ C.S ∧ l' s = 1 }) = pdim P := by
  intro k
  induction k with
  | zero =>
    intro l hl hgap
    have hle : Module.finrank ℝ (Submodule.span ℝ { s : E | s ∈ C.S ∧ l s = 1 }) ≤ pdim P := by
      rw [pdim, centered_vectorSpan_eq_span C]
      exact Submodule.finrank_mono (Submodule.span_mono fun s hs => hs.1)
    exact ⟨l, hl, fun _ _ h => h, le_rfl, by omega⟩
  | succ k ih =>
    intro l hl hgap
    let U := Submodule.span ℝ { s : E | s ∈ C.S ∧ l s = 1 }
    let W := Submodule.span ℝ (C.S : Set E)
    have hUW_le : U ≤ W := Submodule.span_mono fun s hs => hs.1
    have hW_dim : Module.finrank ℝ W = pdim P := by rw [pdim, centered_vectorSpan_eq_span C]
    by_cases hUeq : Module.finrank ℝ U = pdim P
    · exact ⟨l, hl, fun _ _ h => h, le_rfl, hUeq⟩
    · have hU_lt : U < W := by
        refine lt_of_le_of_ne hUW_le fun heq => hUeq ?_
        rw [heq, hW_dim]
      obtain ⟨h₀, hh₀_zero, w, hwW, hh₀w⟩ := exists_dual_eq_zero_on_ne_zero_on hU_lt
      let h : StrongDual ℝ E := if 0 ≤ h₀ z then h₀ else -h₀
      have hhz : 0 ≤ h z := by
        dsimp [h]; split_ifs with hsign
        · exact hsign
        · simp; linarith
      have hh_zero : ∀ s ∈ C.S, l s = 1 → h s = 0 := by
        intro s hs hls
        have h0 : h₀ s = 0 := hh₀_zero s (Submodule.subset_span ⟨hs, hls⟩)
        dsimp [h]; split_ifs <;> simp [h0]
      have hh_ne : ∃ w' ∈ W, h w' ≠ 0 := by
        refine ⟨w, hwW, ?_⟩
        dsimp [h]; split_ifs <;> simp [hh₀w]
      have hh_pos : ∃ s ∈ C.S, 0 < h s := centered_exists_pos C hh_ne
      obtain ⟨t₀, ht₀, hl₁_le, hl₁_keep, -, hlt_dim⟩ := centered_pivot C hl hh_zero hh_pos
      let l₁ : StrongDual ℝ E := l + t₀ • h
      have hl₁z : l z ≤ l₁ z := by
        simp only [l₁, FunLike.coe_add, FunLike.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith
      have hlt_dim' : Module.finrank ℝ U <
          Module.finrank ℝ (Submodule.span ℝ { s : E | s ∈ C.S ∧ l₁ s = 1 }) := hlt_dim
      have hU_le : Module.finrank ℝ U ≤ pdim P := by
        rw [← hW_dim]; exact Submodule.finrank_mono hUW_le
      have hgap' : pdim P - Module.finrank ℝ U ≤ k + 1 := hgap
      have hgap₁ : pdim P - Module.finrank ℝ (Submodule.span ℝ { s : E | s ∈ C.S ∧ l₁ s = 1 }) ≤ k := by
        omega
      obtain ⟨l', hl'_le, hl'_keep, hl'z, hl'_dim⟩ := ih l₁ hl₁_le hgap₁
      exact ⟨l', hl'_le, fun s hs hls => hl'_keep s hs (hl₁_keep s hs hls),
        le_trans hl₁z hl'z, hl'_dim⟩

/-- Exact characterization of facets for centered polytopes with `pdim P ≥ 1`. -/
lemma centered_facet_of_full_span {P : Set E} (C : Centered P) (hd : 1 ≤ pdim P)
    {l : StrongDual ℝ E} (hl : ∀ s ∈ C.S, l s ≤ 1)
    (hdim : Module.finrank ℝ (Submodule.span ℝ { s : E | s ∈ C.S ∧ l s = 1 }) = pdim P) :
    let F := { x ∈ P | l x = 1 }
    F ∈ pfacets P ∧ F.Nonempty ∧ pdim F = pdim P - 1 ∧ (∀ x ∈ P, l x ≤ 1) := by
  have hP := centered_isPoly C
  have hlP : ∀ x ∈ P, l x ≤ 1 := by
    intro x hx; rw [C.hPS] at hx
    exact convexHull_min (fun s hs => hl s hs) (convex_setOf_le l 1) hx
  let F := { x ∈ P | l x = 1 }
  have hFne : F.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub_empty : { s : E | s ∈ C.S ∧ l s = 1 } = ∅ := by
      ext s; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hs hls
      have : s ∈ F := ⟨C.hPS ▸ subset_convexHull ℝ (C.S : Set E) hs, hls⟩
      rw [hemp] at this; exact this
    rw [hsub_empty, Submodule.span_empty, finrank_bot] at hdim
    omega
  have hF_exp : IsExposed ℝ P F := by
    intro _
    refine ⟨l, ?_⟩
    obtain ⟨x₀, hx₀P, hlx₀⟩ := hFne
    ext x
    constructor
    · rintro ⟨hxP, hlx⟩
      exact ⟨hxP, fun y hy => hlx.symm ▸ hlP y hy⟩
    · rintro ⟨hxP, hmax⟩
      exact ⟨hxP, le_antisymm (hlP x hxP) (hlx₀ ▸ hmax x₀ hx₀P)⟩
  have hF_ne_P : F ≠ P := by
    intro heq
    have h0F : (0 : E) ∈ F := heq.symm ▸ centered_zero_mem C
    have : l 0 = 1 := h0F.2
    rw [map_zero] at this
    norm_num at this
  have hspan_F : Submodule.span ℝ F = Submodule.span ℝ { s : E | s ∈ C.S ∧ l s = 1 } := by
    have hFconv : F = convexHull ℝ ((C.S : Set E) ∩ F) := face_eq_convexHull_inter C.hPS hF_exp
    have hinter : (C.S : Set E) ∩ F = { s : E | s ∈ C.S ∧ l s = 1 } := by
      ext s
      exact ⟨fun ⟨hs, _, hls⟩ => ⟨hs, hls⟩,
        fun ⟨hs, hls⟩ => ⟨hs, C.hPS ▸ subset_convexHull ℝ (C.S : Set E) hs, hls⟩⟩
    rw [hFconv, hinter]
    refine le_antisymm ?_ (Submodule.span_mono (subset_convexHull ℝ _))
    rw [Submodule.span_le]
    exact convexHull_min Submodule.subset_span (Submodule.span ℝ _).convex
  have hF_dim : pdim F = pdim P - 1 := by
    have h := span_finrank_eq_pdim_add_one hFne (fun x hx => hx.2)
    rw [hspan_F, hdim] at h
    omega
  have hF_max : ∀ G, IsExposed ℝ P G → F ⊂ G → G = P := by
    intro G hG hFG
    obtain ⟨y, hyG, hyF⟩ := Set.exists_of_ssubset hFG
    have hyP : y ∈ P := hG.subset hyG
    have hly_lt : l y < 1 := lt_of_le_of_ne (hlP y hyP) fun heq => hyF ⟨hyP, heq⟩
    have hGne : G.Nonempty := ⟨y, hyG⟩
    obtain ⟨lG, hGlG⟩ := hG hGne
    have hvs_F_lt : vectorSpan ℝ F < vectorSpan ℝ G := by
      refine lt_of_le_of_ne (vectorSpan_mono ℝ hFG.1) ?_
      intro heq
      obtain ⟨x₀, hx₀F⟩ := hFne
      have hyx₀ : y -ᵥ x₀ ∈ vectorSpan ℝ F := by
        rw [heq]; exact vsub_mem_vectorSpan ℝ hyG (hFG.1 hx₀F)
      have hker : vectorSpan ℝ F ≤ LinearMap.ker l.toLinearMap := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        change l (a - b) = 0
        rw [map_sub, ha.2, hb.2, sub_self]
      have h0 : l (y - x₀) = 0 := hker hyx₀
      rw [map_sub, hx₀F.2] at h0
      linarith
    have hvs_G_eq : vectorSpan ℝ G = vectorSpan ℝ P := by
      refine Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hG.subset) ?_
      have h1 : pdim F < pdim G := Submodule.finrank_lt_finrank_of_lt hvs_F_lt
      have h2 : pdim G ≤ pdim P := Submodule.finrank_mono (vectorSpan_mono ℝ hG.subset)
      change pdim G = pdim P
      omega
    have hconst : ∀ z ∈ P, lG z = lG y := by
      intro z hz
      have hzy : z -ᵥ y ∈ vectorSpan ℝ G := by
        rw [hvs_G_eq]; exact vsub_mem_vectorSpan ℝ hz hyP
      have hker : vectorSpan ℝ G ≤ LinearMap.ker lG.toLinearMap := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        change lG (a - b) = 0
        rw [map_sub]
        have ha' : ∀ w ∈ P, lG w ≤ lG a := (hGlG ▸ ha).2
        have hb' : ∀ w ∈ P, lG w ≤ lG b := (hGlG ▸ hb).2
        linarith [ha' b (hG.subset hb), hb' a (hG.subset ha)]
      have h0 : lG (z - y) = 0 := hker hzy
      rw [map_sub] at h0
      linarith
    rw [hGlG]
    ext z
    constructor
    · exact fun hz => hz.1
    · intro hzP
      exact ⟨hzP, fun w hw => by rw [hconst z hzP, hconst w hw]⟩
  exact ⟨⟨hF_exp, hF_ne_P, hF_max⟩, hFne, hF_dim, hlP⟩

/-- Every facet of a centered polytope (`pdim P ≥ 1`) is given by a functional `l ≤ 1`,
is nonempty, and has `pdim F = pdim P - 1`. -/
lemma centered_facet_exists_dual {P : Set E} (C : Centered P) (hd : 1 ≤ pdim P)
    {F : Set E} (hF : F ∈ pfacets P) :
    ∃ l : StrongDual ℝ E, (∀ x ∈ P, l x ≤ 1) ∧ F = { x ∈ P | l x = 1 } ∧
      F.Nonempty ∧ pdim F = pdim P - 1 := by
  have hP := centered_isPoly C
  have hFne : F.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨v, hv⟩ := pverts_nonempty hP
    have hv_exp : IsExposed ℝ P {v} := isExposed_singleton_of_mem_pverts hP hv
    have hv_eq_P : {v} = P := hF.2.2 {v} hv_exp (by rw [hemp]; exact empty_ssubset.mpr (singleton_nonempty v))
    have h0 : pdim P = 0 := (pdim_eq_zero_iff hP).mpr ⟨v, hv_eq_P.symm⟩
    omega
  obtain ⟨l₀, hFl₀⟩ := hF.1 hFne
  obtain ⟨x₀, hx₀F⟩ := hFne
  have hx₀P : x₀ ∈ P := hF.1.subset hx₀F
  have hl₀_max : ∀ y ∈ P, l₀ y ≤ l₀ x₀ := (hFl₀ ▸ hx₀F).2
  have hl₀_ne : ∃ w ∈ Submodule.span ℝ (C.S : Set E), l₀ w ≠ 0 := by
    by_contra hall
    push Not at hall
    have hPeq : F = P := by
      rw [hFl₀]
      ext x
      constructor
      · exact fun hx => hx.1
      · intro hxP
        have hsub := centered_subset_span C
        refine ⟨hxP, fun y hy => ?_⟩
        rw [hall x (hsub hxP), hall y (hsub hy)]
    exact hF.2.1 hPeq
  obtain ⟨s₁, hs₁, hl₀s₁⟩ := centered_exists_pos C hl₀_ne
  have hm_pos : 0 < l₀ x₀ := lt_of_lt_of_le hl₀s₁
    (hl₀_max s₁ (C.hPS ▸ subset_convexHull ℝ (C.S : Set E) hs₁))
  let l : StrongDual ℝ E := (l₀ x₀)⁻¹ • l₀
  have hl_le : ∀ s ∈ C.S, l s ≤ 1 := by
    intro s hs
    simp only [l, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [← div_eq_inv_mul, div_le_one hm_pos]
    exact hl₀_max s (C.hPS ▸ subset_convexHull ℝ (C.S : Set E) hs)
  have hF_eq_l : F = { x ∈ P | l x = 1 } := by
    rw [hFl₀]
    ext x
    constructor
    · rintro ⟨hxP, hmax⟩
      refine ⟨hxP, ?_⟩
      have h1 : l₀ x = l₀ x₀ := le_antisymm (hl₀_max x hxP) (hmax x₀ hx₀P)
      simp [l, h1, inv_mul_cancel₀ (ne_of_gt hm_pos)]
    · rintro ⟨hxP, hlx⟩
      refine ⟨hxP, fun y hy => ?_⟩
      simp only [l, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hlx
      have h1 : l₀ x = l₀ x₀ := by
        have := congrArg (l₀ x₀ * ·) hlx
        simp [mul_inv_cancel_left₀ (ne_of_gt hm_pos)] at this
        exact this
      rw [h1]
      exact hl₀_max y hy
  obtain ⟨l', hl'_le, hl'_keep, -, hl'_dim⟩ := centered_pivot_to_full C 0 (pdim P) l hl_le (Nat.sub_le _ _)
  obtain ⟨hF'_fac, hF'_ne, hF'_dim, hl'P⟩ := centered_facet_of_full_span C hd hl'_le hl'_dim
  let F' := { x ∈ P | l' x = 1 }
  have hF_sub_F' : F ⊆ F' := by
    rw [face_eq_convexHull_inter C.hPS hF.1]
    refine convexHull_min ?_ (isExposed_convex (isPoly_convex hP) hF'_fac.1)
    rintro s ⟨hsS, hsF⟩
    rw [hF_eq_l] at hsF
    exact ⟨hsF.1, hl'_keep s hsS hsF.2⟩
  have hFeqF' : F = F' := by
    by_contra hne
    have hss : F ⊂ F' := lt_of_le_of_ne hF_sub_F' hne
    exact hF'_fac.2.1 (hF.2.2 F' hF'_fac.1 hss)
  exact ⟨l', hl'P, hFeqF', hFeqF'.symm ▸ hF'_ne, hFeqF'.symm ▸ hF'_dim⟩

/-- Weyl-Minkowski H-representation for centered polytopes (`pdim P ≥ 1`). -/
lemma centered_hrep {P : Set E} (C : Centered P) (hd : 1 ≤ pdim P)
    (lF : ∀ F ∈ pfacets P, StrongDual ℝ E)
    (hlF : ∀ F (hF : F ∈ pfacets P), (∀ x ∈ P, lF F hF x ≤ 1) ∧ F = { x ∈ P | lF F hF x = 1 })
    {z : E} (hzW : z ∈ Submodule.span ℝ (C.S : Set E))
    (hz : ∀ F (hF : F ∈ pfacets P), lF F hF z ≤ 1) :
    z ∈ P := by
  by_contra hzP
  have hP := centered_isPoly C
  obtain ⟨l₀, u, hl₀P, huz⟩ := geometric_hahn_banach_closed_point (isPoly_convex hP) (isPoly_closed hP) hzP
  have hu_pos : 0 < u := by
    have := hl₀P 0 (centered_zero_mem C)
    rwa [map_zero] at this
  have hl₀_ne : ∃ w ∈ Submodule.span ℝ (C.S : Set E), l₀ w ≠ 0 :=
    ⟨z, hzW, ne_of_gt (lt_trans hu_pos huz)⟩
  obtain ⟨s₁, hs₁, hl₀s₁⟩ := centered_exists_pos C hl₀_ne
  obtain ⟨sₘ, hsₘ, hsₘ_max⟩ := C.S.exists_max_image l₀ C.hS_ne
  have hm_pos : 0 < l₀ sₘ := lt_of_lt_of_le hl₀s₁ (hsₘ_max s₁ hs₁)
  have hm_lt_z : l₀ sₘ < l₀ z := lt_trans (hl₀P sₘ (C.hPS ▸ subset_convexHull ℝ (C.S : Set E) hsₘ)) huz
  let l : StrongDual ℝ E := (l₀ sₘ)⁻¹ • l₀
  have hl_le : ∀ s ∈ C.S, l s ≤ 1 := by
    intro s hs
    simp only [l, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [← div_eq_inv_mul, div_le_one hm_pos]
    exact hsₘ_max s hs
  have hlz_gt : 1 < l z := by
    simp only [l, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [← div_eq_inv_mul, one_lt_div hm_pos]
    exact hm_lt_z
  obtain ⟨l', hl'_le, -, hl'z, hl'_dim⟩ := centered_pivot_to_full C z (pdim P) l hl_le (Nat.sub_le _ _)
  obtain ⟨hF'_fac, hF'_ne, hF'_dim, hl'P⟩ := centered_facet_of_full_span C hd hl'_le hl'_dim
  let F' := { x ∈ P | l' x = 1 }
  have hspan_F' : Submodule.span ℝ F' = Submodule.span ℝ (C.S : Set E) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      intro x hx
      exact centered_subset_span C hx.1
    · have h1 : Module.finrank ℝ (Submodule.span ℝ F') = pdim F' + 1 :=
        span_finrank_eq_pdim_add_one hF'_ne (fun x hx => hx.2)
      have h2 : Module.finrank ℝ (Submodule.span ℝ (C.S : Set E)) = pdim P := by
        rw [pdim, centered_vectorSpan_eq_span C]
      have hF'_dim' : pdim F' = pdim P - 1 := hF'_dim
      omega
  have heq_on_W : ∀ w ∈ Submodule.span ℝ (C.S : Set E), l' w = lF F' hF'_fac w := by
    intro w hw
    rw [← hspan_F'] at hw
    have hle : Submodule.span ℝ F' ≤ LinearMap.ker (l' - lF F' hF'_fac).toLinearMap := by
      rw [Submodule.span_le]
      intro x hxF'
      change l' x - lF F' hF'_fac x = 0
      have h1 : l' x = 1 := hxF'.2
      have h2 : lF F' hF'_fac x = 1 := by
        have := (hlF F' hF'_fac).2
        rw [this] at hxF'
        exact hxF'.2
      linarith
    have h0 : l' w - lF F' hF'_fac w = 0 := hle hw
    linarith
  have hbad := hz F' hF'_fac
  rw [← heq_on_W z hzW] at hbad
  linarith

/-- Diamond property (existence half) for centered polytopes with `pdim P ≥ 2`. -/
lemma centered_diamond {P : Set E} (C : Centered P) (hd : 2 ≤ pdim P)
    {F R : Set E} (hF : F ∈ pfacets P) (hR : R ∈ pfacets F) :
    ∃ F' ∈ pfacets P, F' ≠ F ∧ F ∩ F' = R := by
  classical
  have hd1 : 1 ≤ pdim P := by omega
  obtain ⟨l₁, hl₁P, hFeq, hFne, hFdim⟩ := centered_facet_exists_dual C hd1 hF
  have hP := centered_isPoly C
  have hFpoly : IsPoly F := face_isPoly hP hF.1 hFne
  have hFdim1 : 1 ≤ pdim F := by omega
  obtain ⟨cF, ⟨CF⟩⟩ := exists_centered hFpoly
  have hR_shift : shift cF R ∈ pfacets (shift cF F) := (shift_pfacets cF).mpr hR
  have hFdim_shift : 1 ≤ pdim (shift cF F) := by rwa [shift_pdim]
  obtain ⟨_, _, _, hRne_shift, hRdim_shift⟩ := centered_facet_exists_dual CF hFdim_shift hR_shift
  have hRne : R.Nonempty := by
    obtain ⟨_, ⟨x, hx, rfl⟩⟩ := hRne_shift
    exact ⟨x, hx⟩
  have hRdim : pdim R = pdim P - 2 := by
    rw [shift_pdim, shift_pdim] at hRdim_shift
    omega
  obtain ⟨l₂, hRl₂⟩ := hR.1 hRne
  obtain ⟨r₀, hr₀R⟩ := hRne
  let m₂ := l₂ r₀
  have hl₂F : ∀ x ∈ F, l₂ x ≤ m₂ := (hRl₂ ▸ hr₀R).2
  let h : StrongDual ℝ E := l₂ - m₂ • l₁
  have hh_R : ∀ x ∈ R, h x = 0 := by
    intro x hxR
    have hxF : x ∈ F := hR.1.subset hxR
    have hl₁x : l₁ x = 1 := (hFeq ▸ hxF).2
    have hl₂x : l₂ x = m₂ := le_antisymm (hl₂F x hxF) ((hRl₂ ▸ hxR).2 r₀ (hR.1.subset hr₀R))
    simp [h, hl₁x, hl₂x]
  have hh_F_neg : ∀ x ∈ F, x ∉ R → h x < 0 := by
    intro x hxF hxR
    have hl₁x : l₁ x = 1 := (hFeq ▸ hxF).2
    have hl₂lt : l₂ x < m₂ := by
      refine lt_of_le_of_ne (hl₂F x hxF) fun heq => hxR ?_
      rw [hRl₂]
      exact ⟨hxF, fun y hy => heq.symm ▸ hl₂F y hy⟩
    simp only [h, FunLike.coe_sub, FunLike.coe_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hl₁x, mul_one]
    linarith
  have hh_ne : ∃ w ∈ Submodule.span ℝ (C.S : Set E), h w ≠ 0 := by
    obtain ⟨x₁, hx₁F, hx₁R⟩ := Set.exists_of_ssubset (lt_of_le_of_ne hR.1.subset hR.2.1)
    have hx₁P : x₁ ∈ P := hF.1.subset hx₁F
    exact ⟨x₁, centered_subset_span C hx₁P, ne_of_lt (hh_F_neg x₁ hx₁F hx₁R)⟩
  obtain ⟨s₁, hs₁S, hhs₁⟩ := centered_exists_pos C hh_ne
  let Pos : Finset E := C.S.filter (fun s => 0 < h s)
  have hPos_ne : Pos.Nonempty := ⟨s₁, Finset.mem_filter.mpr ⟨hs₁S, hhs₁⟩⟩
  obtain ⟨s₀, hs₀Pos, hs₀_min⟩ := Pos.exists_min_image (fun s => (1 - l₁ s) / h s) hPos_ne
  have hs₀S : s₀ ∈ C.S := (Finset.mem_filter.mp hs₀Pos).1
  have hhs₀ : 0 < h s₀ := (Finset.mem_filter.mp hs₀Pos).2
  have hs₀_not_F : s₀ ∉ F := by
    intro hs₀F
    by_cases hs₀R : s₀ ∈ R
    · linarith [hh_R s₀ hs₀R]
    · linarith [hh_F_neg s₀ hs₀F hs₀R]
  have hs₀P : s₀ ∈ P := C.hPS ▸ subset_convexHull ℝ (C.S : Set E) hs₀S
  have hl₁s₀_lt : l₁ s₀ < 1 := lt_of_le_of_ne (hl₁P s₀ hs₀P) fun heq => hs₀_not_F (hFeq ▸ ⟨hs₀P, heq⟩)
  let t₀ : ℝ := (1 - l₁ s₀) / h s₀
  have ht₀ : 0 < t₀ := div_pos (by linarith) hhs₀
  let l' : StrongDual ℝ E := l₁ + t₀ • h
  have hl'_le : ∀ s ∈ C.S, l' s ≤ 1 := by
    intro s hs
    simp only [l', FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hhs : 0 < h s
    · have hsPos : s ∈ Pos := Finset.mem_filter.mpr ⟨hs, hhs⟩
      have hmul : t₀ * h s ≤ 1 - l₁ s := (le_div_iff₀ hhs).mp (hs₀_min s hsPos)
      linarith
    · have hle0 : h s ≤ 0 := not_lt.mp hhs
      have h1 := hl₁P s (C.hPS ▸ subset_convexHull ℝ (C.S : Set E) hs)
      nlinarith
  have hl's₀ : l' s₀ = 1 := by
    simp only [l', FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, t₀]
    rw [div_mul_cancel₀ _ (ne_of_gt hhs₀)]; ring
  have hl'_R : ∀ x ∈ R, l' x = 1 := by
    intro x hxR
    have hl₁x : l₁ x = 1 := (hFeq ▸ hR.1.subset hxR).2
    simp [l', hl₁x, hh_R x hxR]
  have hspan_R_le : Submodule.span ℝ R ≤ Submodule.span ℝ { s : E | s ∈ C.S ∧ l' s = 1 } := by
    have hR_exp_P : IsExposed ℝ P R := isExposed_trans hP hF.1 hR.1
    have hRconv : R = convexHull ℝ ((C.S : Set E) ∩ R) := face_eq_convexHull_inter C.hPS hR_exp_P
    rw [hRconv, Submodule.span_le]
    refine convexHull_min ?_ (Submodule.span ℝ _).convex
    rintro s ⟨hsS, hsR⟩
    exact Submodule.subset_span ⟨hsS, hl'_R s hsR⟩
  have hspan_R_lt : Submodule.span ℝ R < Submodule.span ℝ { s : E | s ∈ C.S ∧ l' s = 1 } := by
    refine lt_of_le_of_ne hspan_R_le fun heq => ?_
    have hs₀_in : s₀ ∈ Submodule.span ℝ R := by
      rw [heq]; exact Submodule.subset_span ⟨hs₀S, hl's₀⟩
    have hker : Submodule.span ℝ R ≤ LinearMap.ker h.toLinearMap := by
      rw [Submodule.span_le]; exact hh_R
    linarith [show h s₀ = 0 from hker hs₀_in]
  have hdim_R : Module.finrank ℝ (Submodule.span ℝ R) = pdim P - 1 := by
    have h1 := span_finrank_eq_pdim_add_one ⟨r₀, hr₀R⟩ (fun x hx => (hFeq ▸ hR.1.subset hx).2)
    omega
  have hdim_l' : Module.finrank ℝ (Submodule.span ℝ { s : E | s ∈ C.S ∧ l' s = 1 }) = pdim P := by
    have hlt := Submodule.finrank_lt_finrank_of_lt hspan_R_lt
    have hle : Module.finrank ℝ (Submodule.span ℝ { s : E | s ∈ C.S ∧ l' s = 1 }) ≤ pdim P := by
      rw [pdim, centered_vectorSpan_eq_span C]
      exact Submodule.finrank_mono (Submodule.span_mono fun s hs => hs.1)
    omega
  obtain ⟨hF'_fac, -, -, -⟩ := centered_facet_of_full_span C hd1 hl'_le hdim_l'
  let F' := { x ∈ P | l' x = 1 }
  refine ⟨F', hF'_fac, ?_, ?_⟩
  · intro heq
    exact hs₀_not_F (heq ▸ ⟨hs₀P, hl's₀⟩)
  · ext x
    constructor
    · rintro ⟨hxF, hxF'⟩
      by_contra hxR
      have hneg : h x < 0 := hh_F_neg x hxF hxR
      have hl₁x : l₁ x = 1 := (hFeq ▸ hxF).2
      have hl'x : l' x = 1 := hxF'.2
      simp only [l', FunLike.coe_add, FunLike.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hl₁x] at hl'x
      nlinarith
    · intro hxR
      exact ⟨hR.1.subset hxR, hF.1.subset (hR.1.subset hxR), hl'_R x hxR⟩

lemma facet_nonempty_and_pdim {P F : Set E} (hP : IsPoly P) (hd : 1 ≤ pdim P)
    (hF : F ∈ pfacets P) : F.Nonempty ∧ pdim F = pdim P - 1 := by
  obtain ⟨c, ⟨C⟩⟩ := exists_centered hP
  have hF' : shift c F ∈ pfacets (shift c P) := (shift_pfacets c).mpr hF
  have hd' : 1 ≤ pdim (shift c P) := by rwa [shift_pdim]
  obtain ⟨_, _, _, hne', hdim'⟩ := centered_facet_exists_dual C hd' hF'
  refine ⟨?_, ?_⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩⟩ := hne'; exact ⟨x, hx⟩
  · rwa [shift_pdim, shift_pdim] at hdim'

lemma diamond_property {P F R : Set E} (hP : IsPoly P) (hd : 2 ≤ pdim P)
    (hF : F ∈ pfacets P) (hR : R ∈ pfacets F) :
    ∃ F' ∈ pfacets P, F' ≠ F ∧ F ∩ F' = R := by
  obtain ⟨c, ⟨C⟩⟩ := exists_centered hP
  have hF' : shift c F ∈ pfacets (shift c P) := (shift_pfacets c).mpr hF
  have hR' : shift c R ∈ pfacets (shift c F) := (shift_pfacets c).mpr hR
  have hd' : 2 ≤ pdim (shift c P) := by rwa [shift_pdim]
  obtain ⟨G', hG'fac, hG'ne, hG'inter⟩ := centered_diamond C hd' hF' hR'
  let F' := shift (-c) G'
  have hF'shift : shift c F' = G' := shift_neg_shift c G'
  refine ⟨F', (shift_pfacets c).mp (hF'shift.symm ▸ hG'fac), ?_, ?_⟩
  · intro heq; apply hG'ne; rw [← hF'shift, heq]
  · apply shift_injective c
    have himg : shift c (F ∩ F') = shift c F ∩ shift c F' := by
      ext x
      simp only [mem_shift_iff, mem_inter_iff]
    rw [himg, hF'shift, hG'inter]

/-- Pyramid Lemma Part 1: if a vertex `v` lies in every facet of `P` except `F₀`,
then `P` is a pyramid with base `F₀` and apex `v`. -/
lemma pyramid_of_misses_one_facet {P F₀ : Set E} (hP : IsPoly P) (hd : 1 ≤ pdim P)
    (hF₀ : F₀ ∈ pfacets P) {v : E} (hv : v ∈ pverts P) (hvF₀ : v ∉ F₀)
    (hall : ∀ F ∈ pfacets P, F ≠ F₀ → v ∈ F) :
    IsPyramid P := by
  obtain ⟨c, ⟨C⟩⟩ := exists_centered hP
  have hd' : 1 ≤ pdim (shift c P) := by rwa [shift_pdim]
  have hF₀' : shift c F₀ ∈ pfacets (shift c P) := (shift_pfacets c).mpr hF₀
  have hv' : v - c ∈ pverts (shift c P) := by rw [shift_pverts]; exact ⟨v, hv, rfl⟩
  have hvF₀' : v - c ∉ shift c F₀ := by
    intro h; rw [mem_shift_iff, sub_add_cancel] at h; exact hvF₀ h
  let lF : ∀ F ∈ pfacets (shift c P), StrongDual ℝ E :=
    fun F hF => Classical.choose (centered_facet_exists_dual C hd' hF)
  have hlF : ∀ F (hF : F ∈ pfacets (shift c P)),
      (∀ x ∈ shift c P, lF F hF x ≤ 1) ∧ F = { x ∈ shift c P | lF F hF x = 1 } :=
    fun F hF => ⟨(Classical.choose_spec (centered_facet_exists_dual C hd' hF)).1,
      (Classical.choose_spec (centered_facet_exists_dual C hd' hF)).2.1⟩
  have hF₀ne : F₀.Nonempty := (facet_nonempty_and_pdim hP hd hF₀).1
  refine ⟨F₀, hF₀, hF₀ne, v, hv, hvF₀, ?_⟩
  refine Subset.antisymm ?_ ?_
  · intro w hw
    by_cases hwv : w = v
    · exact Or.inr hwv
    · left
      rw [face_pverts hF₀.1]
      refine ⟨hw, ?_⟩
      by_contra hwF₀
      have hw' : w - c ∈ pverts (shift c P) := by rw [shift_pverts]; exact ⟨w, hw, rfl⟩
      have hwF₀' : w - c ∉ shift c F₀ := by
        intro h; rw [mem_shift_iff, sub_add_cancel] at h; exact hwF₀ h
      have hlw_lt : lF (shift c F₀) hF₀' (w - c) < 1 :=
        lt_of_le_of_ne ((hlF _ hF₀').1 _ hw'.1) fun heq =>
          hwF₀' ((hlF _ hF₀').2 ▸ ⟨hw'.1, heq⟩)
      let a := v - c
      let b := w - c
      have hab : a ≠ b := fun h => hwv (by simp [a, b] at h; exact h.symm)
      let l₀ := lF (shift c F₀) hF₀'
      let ε : ℝ := min (1 / 2) ((1 - l₀ b) / (2 * (|l₀ (b - a)| + 1)))
      have hε_pos : 0 < ε := by
        apply lt_min (by norm_num)
        exact div_pos (by linarith) (by positivity)
      have hε_lt : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hε_bound : ε * |l₀ (b - a)| < 1 - l₀ b := by
        have h1 : ε ≤ (1 - l₀ b) / (2 * (|l₀ (b - a)| + 1)) := min_le_right _ _
        have hden : 0 < 2 * (|l₀ (b - a)| + 1) := by positivity
        have h2 : ε * (2 * (|l₀ (b - a)| + 1)) ≤ 1 - l₀ b := (le_div_iff₀ hden).mp h1
        have h3 : ε * |l₀ (b - a)| < ε * (2 * (|l₀ (b - a)| + 1)) := by
          have : |l₀ (b - a)| < 2 * (|l₀ (b - a)| + 1) := by linarith [abs_nonneg (l₀ (b - a))]
          exact mul_lt_mul_of_pos_left this hε_pos
        linarith
      let x₁ : E := a + (1 - ε) • (b - a)
      let x₂ : E := a + (1 + ε) • (b - a)
      have haW : a ∈ Submodule.span ℝ (C.S : Set E) := centered_subset_span C hv'.1
      have hbW : b ∈ Submodule.span ℝ (C.S : Set E) := centered_subset_span C hw'.1
      have hx_mem : ∀ t : ℝ, 0 < t → |t - 1| ≤ ε → a + t • (b - a) ∈ shift c P := by
        intro t ht0 htε
        refine centered_hrep C hd' lF hlF
          (Submodule.add_mem _ haW (Submodule.smul_mem _ _ (Submodule.sub_mem _ hbW haW))) ?_
        intro G hG
        by_cases hGF₀ : G = shift c F₀
        · subst hGF₀
          have h1 : l₀ (a + t • (b - a)) = l₀ b + (t - 1) * l₀ (b - a) := by
            have : a + t • (b - a) = b + (t - 1) • (b - a) := by
              rw [sub_smul, one_smul]; abel
            rw [this, map_add, map_smul, smul_eq_mul]
          rw [h1]
          have h2 : (t - 1) * l₀ (b - a) ≤ |t - 1| * |l₀ (b - a)| := by
            calc (t - 1) * l₀ (b - a) ≤ |(t - 1) * l₀ (b - a)| := le_abs_self _
              _ = |t - 1| * |l₀ (b - a)| := abs_mul _ _
          have h3 : |t - 1| * |l₀ (b - a)| ≤ ε * |l₀ (b - a)| :=
            mul_le_mul_of_nonneg_right htε (abs_nonneg _)
          linarith
        · have hG₀ : shift (-c) G ∈ pfacets P :=
            (shift_pfacets c).mp (by rwa [shift_neg_shift])
          have hG₀ne : shift (-c) G ≠ F₀ := by
            intro heq; apply hGF₀
            have := congrArg (shift c) heq
            rwa [shift_neg_shift] at this
          have hvG₀ : v ∈ shift (-c) G := hall _ hG₀ hG₀ne
          have haG : a ∈ G := by
            rw [mem_shift_iff] at hvG₀
            simpa [a, sub_eq_add_neg] using hvG₀
          have hla : lF G hG a = 1 := ((hlF G hG).2 ▸ haG).2
          have hlb : lF G hG b ≤ 1 := (hlF G hG).1 b hw'.1
          have hval : lF G hG (a + t • (b - a)) = lF G hG a + t * (lF G hG b - lF G hG a) := by
            have hba : lF G hG (b - a) = lF G hG b - lF G hG a := map_sub (lF G hG) b a
            rw [map_add, map_smul, smul_eq_mul, hba]
          rw [hval, hla]
          nlinarith
      have hx₁P : x₁ ∈ shift c P := hx_mem (1 - ε) (by linarith) (by simp [abs_of_pos hε_pos])
      have hx₂P : x₂ ∈ shift c P := hx_mem (1 + ε) (by linarith) (by simp [abs_of_pos hε_pos])
      have hb_seg : b ∈ openSegment ℝ x₁ x₂ := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        dsimp [x₁, x₂]
        module
      have hx₁_eq : x₁ = b := hw'.2 hx₁P hx₂P hb_seg
      have hdiff : ε • (b - a) = 0 := by
        have h1 : a + (1 - ε) • (b - a) = b := hx₁_eq
        have h2 : (1 - ε) • (b - a) = b - a := eq_sub_of_add_eq' h1
        have h3 : (1 : ℝ) • (b - a) - (1 - ε) • (b - a) = 0 := by rw [one_smul, h2, sub_self]
        rw [← sub_smul] at h3
        simpa using h3
      rcases smul_eq_zero.mp hdiff with h0 | h0
      · linarith
      · exact hab (sub_eq_zero.mp h0).symm
  · rintro w (hw | rfl)
    · rw [face_pverts hF₀.1] at hw; exact hw.1
    · exact hv

/-- Pyramid Lemma Part 2: exact face lattice and facet structure of a pyramid `P` with
nonempty base `F₀ ∈ pfacets P` and apex `v ∈ pverts P \ F₀`. -/
lemma pyramid_structure {P F₀ : Set E} (hP : IsPoly P) (hF₀ : F₀ ∈ pfacets P) (hF₀ne : F₀.Nonempty)
    {v : E} (hv : v ∈ pverts P) (hvF₀ : v ∉ F₀) (hV : pverts P = pverts F₀ ∪ {v}) :
    pdim P = pdim F₀ + 1 ∧
    (pverts P).ncard = (pverts F₀).ncard + 1 ∧
    (pfacets P).ncard = (pfacets F₀).ncard + 1 ∧
    (∀ R ∈ pfacets F₀, convexHull ℝ (R ∪ {v}) ∈ pfacets P ∧
      convexHull ℝ (R ∪ {v}) ∩ F₀ = R ∧ v ∈ convexHull ℝ (R ∪ {v})) ∧
    Nonempty (PFaceLattice P ≃o PFaceLattice F₀ × Bool) := by
  have hF₀poly : IsPoly F₀ := face_isPoly hP hF₀.1 hF₀ne
  have hd1 : 1 ≤ pdim P := by
    by_contra h0
    have h0' : pdim P = 0 := by omega
    obtain ⟨w, hPw⟩ := (pdim_eq_zero_iff hP).mp h0'
    obtain ⟨x₀, hx₀⟩ := hF₀ne
    have hx₀w : x₀ = w := by simpa [hPw] using hF₀.1.subset hx₀
    have hvw : v = w := by simpa [hPw] using hv.1
    exact hvF₀ (hvw.symm ▸ hx₀w ▸ hx₀)
  have hpdim_eq : pdim P = pdim F₀ + 1 := by
    have := (facet_nonempty_and_pdim hP hd1 hF₀).2
    omega
  have hpverts_card : (pverts P).ncard = (pverts F₀).ncard + 1 := by
    rw [hV, Set.ncard_union_eq (Set.disjoint_singleton_right.mpr fun h => hvF₀ h.1)
      (pverts_finite hF₀poly) (Set.finite_singleton v), Set.ncard_singleton]
  -- Supporting functional `l₀` for `F₀` in `P`
  obtain ⟨l₀, hF₀l₀⟩ := hF₀.1 hF₀ne
  obtain ⟨x₀, hx₀F₀⟩ := hF₀ne
  let m₀ := l₀ x₀
  have hl₀P : ∀ x ∈ P, l₀ x ≤ m₀ := (hF₀l₀ ▸ hx₀F₀).2
  have hl₀F₀ : ∀ x ∈ F₀, l₀ x = m₀ := fun x hx =>
    le_antisymm (hl₀P x (hF₀.1.subset hx)) ((hF₀l₀ ▸ hx).2 x₀ (hF₀.1.subset hx₀F₀))
  have hl₀v_lt : l₀ v < m₀ := by
    refine lt_of_le_of_ne (hl₀P v hv.1) fun heq => hvF₀ ?_
    rw [hF₀l₀]
    exact ⟨hv.1, fun y hy => heq.symm ▸ hl₀P y hy⟩
  -- For any face `G` of `F₀`, `convexHull ℝ (G ∪ {v})` is a face of `P` with
  -- `convexHull ℝ (G ∪ {v}) ∩ F₀ = G` and `v ∈ convexHull ℝ (G ∪ {v})`.
  have hlift : ∀ G, IsExposed ℝ F₀ G →
      IsExposed ℝ P (convexHull ℝ (G ∪ {v})) ∧
      convexHull ℝ (G ∪ {v}) ∩ F₀ = G ∧
      v ∈ convexHull ℝ (G ∪ {v}) := by
    intro G hG
    have hv_in : v ∈ convexHull ℝ (G ∪ {v}) := subset_convexHull ℝ _ (Or.inr rfl)
    rcases G.eq_empty_or_nonempty with rfl | hGne
    · refine ⟨by simpa using isExposed_singleton_of_mem_pverts hP hv, ?_, hv_in⟩
      simp only [empty_union, convexHull_singleton]
      ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      rintro rfl; exact hvF₀
    · obtain ⟨l₁, hGl₁⟩ := hG hGne
      obtain ⟨g₀, hg₀G⟩ := hGne
      let m₁ := l₁ g₀
      have hl₁F₀ : ∀ x ∈ F₀, l₁ x ≤ m₁ := (hGl₁ ▸ hg₀G).2
      have hl₁G : ∀ x ∈ F₀, l₁ x = m₁ ↔ x ∈ G := by
        intro x hxF₀
        constructor
        · intro heq; rw [hGl₁]; exact ⟨hxF₀, fun y hy => heq.symm ▸ hl₁F₀ y hy⟩
        · intro hxG; exact le_antisymm (hl₁F₀ x hxF₀) ((hGl₁ ▸ hxG).2 g₀ (hG.subset hg₀G))
      let c : ℝ := (m₁ - l₁ v) / (m₀ - l₀ v)
      let l : StrongDual ℝ E := l₁ - c • l₀
      let M : ℝ := m₁ - c * m₀
      have hden : m₀ - l₀ v ≠ 0 := ne_of_gt (by linarith)
      have hlv : l v = M := by
        simp only [l, M, c, FunLike.coe_sub, FunLike.coe_smul,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hden]; ring
      have hlF₀_le : ∀ x ∈ F₀, l x ≤ M ∧ (l x = M ↔ x ∈ G) := by
        intro x hxF₀
        have h1 : l x = l₁ x - c * m₀ := by
          simp only [l, FunLike.coe_sub, FunLike.coe_smul,
            Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hl₀F₀ x hxF₀]
        rw [h1]
        refine ⟨by linarith [hl₁F₀ x hxF₀], ?_⟩
        constructor
        · intro heq; exact (hl₁G x hxF₀).mp (by linarith)
        · intro hxG; rw [(hl₁G x hxF₀).mpr hxG]
      have hlP_le : ∀ y ∈ P, l y ≤ M := by
        intro y hy
        rw [← convexHull_pverts_eq hP, hV] at hy
        refine convexHull_min ?_ (convex_setOf_le l M) hy
        rintro w (hw | rfl)
        · exact (hlF₀_le w hw.1).1
        · exact hlv.le
      let H := { x ∈ P | l x = M }
      have hH_exp : IsExposed ℝ P H := by
        intro _
        refine ⟨l, ?_⟩
        ext x
        constructor
        · rintro ⟨hxP, hlx⟩; exact ⟨hxP, fun y hy => hlx.symm ▸ hlP_le y hy⟩
        · rintro ⟨hxP, hmax⟩; exact ⟨hxP, le_antisymm (hlP_le x hxP) (hlv ▸ hmax v hv.1)⟩
      have hH_verts : pverts P ∩ H = (pverts F₀ ∩ G) ∪ {v} := by
        ext w
        rw [hV]
        constructor
        · rintro ⟨hw | rfl, -, hlw⟩
          · exact Or.inl ⟨hw, (hlF₀_le w hw.1).2.mp hlw⟩
          · exact Or.inr rfl
        · rintro (⟨hw, hwG⟩ | rfl)
          · exact ⟨Or.inl hw, hF₀.1.subset hw.1, (hlF₀_le w hw.1).2.mpr hwG⟩
          · exact ⟨Or.inr rfl, hv.1, hlv⟩
      have hH_eq : H = convexHull ℝ (G ∪ {v}) := by
        rw [face_eq_convexHull_pverts hP hH_exp, hH_verts]
        refine Subset.antisymm (convexHull_mono (union_subset_union_left _ inter_subset_right)) ?_
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro x (hxG | rfl)
        · rw [face_eq_convexHull_pverts hF₀poly hG] at hxG
          exact convexHull_mono subset_union_left hxG
        · exact subset_convexHull ℝ _ (Or.inr rfl)
      have hH_inter : H ∩ F₀ = G := by
        have hHF₀_exp : IsExposed ℝ H (H ∩ F₀) := by
          intro _
          refine ⟨l₀, ?_⟩
          ext x
          constructor
          · rintro ⟨hxH, hxF₀⟩
            exact ⟨hxH, fun y hyH => (hl₀F₀ x hxF₀).symm ▸ hl₀P y (hH_exp.subset hyH)⟩
          · rintro ⟨hxH, hmax⟩
            refine ⟨hxH, ?_⟩
            rw [hF₀l₀]
            have hg₀H : g₀ ∈ H := ⟨hF₀.1.subset (hG.subset hg₀G), (hlF₀_le g₀ (hG.subset hg₀G)).2.mpr hg₀G⟩
            have hle : l₀ x ≤ m₀ := hl₀P x (hH_exp.subset hxH)
            have hge : m₀ ≤ l₀ x := (hl₀F₀ g₀ (hG.subset hg₀G)) ▸ hmax g₀ hg₀H
            have heq : l₀ x = m₀ := le_antisymm hle hge
            exact ⟨hH_exp.subset hxH, fun y hy => heq.symm ▸ hl₀P y hy⟩
        have hHpoly : IsPoly H := face_isPoly hP hH_exp ⟨v, hv.1, hlv⟩
        rw [face_eq_convexHull_pverts hHpoly hHF₀_exp, face_pverts hH_exp, hH_verts]
        have hinter : ((pverts F₀ ∩ G) ∪ {v}) ∩ (H ∩ F₀) = pverts F₀ ∩ G := by
          ext w
          constructor
          · rintro ⟨⟨hw, hwG⟩ | rfl, -, hwF₀⟩
            · exact ⟨hw, hwG⟩
            · exact absurd hwF₀ hvF₀
          · rintro ⟨hw, hwG⟩
            exact ⟨Or.inl ⟨hw, hwG⟩, ⟨hF₀.1.subset hw.1, (hlF₀_le w hw.1).2.mpr hwG⟩, hw.1⟩
        rw [hinter, ← face_eq_convexHull_pverts hF₀poly hG]
      exact ⟨hH_eq ▸ hH_exp, hH_eq ▸ hH_inter, hv_in⟩
  -- For any face `H` of `P`, `H ∩ F₀` is a face of `F₀`.
  have hinter_exp : ∀ H, IsExposed ℝ P H → IsExposed ℝ F₀ (H ∩ F₀) := by
    intro H hH hne
    obtain ⟨lH, hHlH⟩ := hH (hne.mono inter_subset_left)
    obtain ⟨w, hwH, hwF₀⟩ := hne
    refine ⟨lH, ?_⟩
    ext x
    constructor
    · rintro ⟨hxH, hxF₀⟩
      exact ⟨hxF₀, fun y hyF₀ => (hHlH ▸ hxH).2 y (hF₀.1.subset hyF₀)⟩
    · rintro ⟨hxF₀, hmax⟩
      refine ⟨?_, hxF₀⟩
      rw [hHlH]
      exact ⟨hF₀.1.subset hxF₀, fun y hyP => le_trans ((hHlH ▸ hwH).2 y hyP) (hmax w hwF₀)⟩
  -- Build the order isomorphism `Φ : PFaceLattice F₀ × Bool ≃o PFaceLattice P`
  classical
  let toFun : PFaceLattice F₀ × Bool → PFaceLattice P := fun p =>
    match p.2 with
    | false => ⟨p.1.1, isExposed_trans hP hF₀.1 p.1.2⟩
    | true => ⟨convexHull ℝ (p.1.1 ∪ {v}), (hlift p.1.1 p.1.2).1⟩
  let invFun : PFaceLattice P → PFaceLattice F₀ × Bool := fun H =>
    (⟨H.1 ∩ F₀, hinter_exp H.1 H.2⟩, decide (v ∈ H.1))
  have hleft : ∀ p, invFun (toFun p) = p := by
    rintro ⟨⟨G, hG⟩, b⟩
    cases b
    · dsimp [toFun, invFun]
      have hGF₀ : G ∩ F₀ = G := inter_eq_left.mpr hG.subset
      have hvG : v ∉ G := fun hvG => hvF₀ (hG.subset hvG)
      apply Prod.ext
      · exact Subtype.ext hGF₀
      · simp [hvG]
    · dsimp [toFun, invFun]
      have h1 := (hlift G hG).2.1
      have h2 := (hlift G hG).2.2
      apply Prod.ext
      · exact Subtype.ext h1
      · exact decide_eq_true h2
  have hright : ∀ H, toFun (invFun H) = H := by
    rintro ⟨H, hH⟩
    dsimp [toFun, invFun]
    by_cases hvH : v ∈ H
    · simp only [hvH, decide_true]
      apply Subtype.ext
      change convexHull ℝ (H ∩ F₀ ∪ {v}) = H
      have hH_eq : H = convexHull ℝ ((pverts F₀ ∩ (H ∩ F₀)) ∪ {v}) := by
        have h1 := face_eq_convexHull_pverts hP hH
        rw [hV] at h1
        have hinter_eq : (pverts F₀ ∪ {v}) ∩ H = (pverts F₀ ∩ (H ∩ F₀)) ∪ {v} := by
          ext w
          constructor
          · rintro ⟨hw | rfl, hwH⟩
            · exact Or.inl ⟨hw, hwH, hw.1⟩
            · exact Or.inr rfl
          · rintro (⟨hw, hwH, _⟩ | rfl)
            · exact ⟨Or.inl hw, hwH⟩
            · exact ⟨Or.inr rfl, hvH⟩
        rwa [hinter_eq] at h1
      conv_rhs => rw [hH_eq]
      refine Subset.antisymm ?_ (convexHull_mono (union_subset_union_left _ inter_subset_right))
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro x (hxHF₀ | rfl)
      · rw [face_eq_convexHull_pverts hF₀poly (hinter_exp H hH)] at hxHF₀
        exact convexHull_mono subset_union_left hxHF₀
      · exact subset_convexHull ℝ _ (Or.inr rfl)
    · simp only [hvH, decide_false]
      apply Subtype.ext
      change H ∩ F₀ = H
      refine inter_eq_left.mpr ?_
      rw [face_eq_convexHull_pverts hP hH, hV]
      refine convexHull_min ?_ (isPoly_convex hF₀poly)
      rintro w ⟨hw | rfl, hwH⟩
      · exact hw.1
      · exact absurd hwH hvH
  have hmap_le : ∀ p q : PFaceLattice F₀ × Bool, toFun p ≤ toFun q ↔ p ≤ q := by
    rintro ⟨⟨G₁, hG₁⟩, b₁⟩ ⟨⟨G₂, hG₂⟩, b₂⟩
    constructor
    · intro hle
      have h1 : (toFun (⟨G₁, hG₁⟩, b₁)).1 ∩ F₀ ⊆ (toFun (⟨G₂, hG₂⟩, b₂)).1 ∩ F₀ :=
        inter_subset_inter_left F₀ hle
      have hG12 : G₁ ⊆ G₂ := by
        cases b₁ <;> cases b₂ <;> dsimp [toFun] at h1
        · rwa [inter_eq_left.mpr hG₁.subset, inter_eq_left.mpr hG₂.subset] at h1
        · rwa [inter_eq_left.mpr hG₁.subset, (hlift G₂ hG₂).2.1] at h1
        · rwa [(hlift G₁ hG₁).2.1, inter_eq_left.mpr hG₂.subset] at h1
        · rwa [(hlift G₁ hG₁).2.1, (hlift G₂ hG₂).2.1] at h1
      have hb12 : b₁ ≤ b₂ := by
        cases b₁ <;> cases b₂
        · exact le_rfl
        · decide
        · exfalso
          have hv1 : v ∈ (toFun (⟨G₁, hG₁⟩, true)).1 := (hlift G₁ hG₁).2.2
          exact hvF₀ (hG₂.subset (hle hv1))
        · exact le_rfl
      exact ⟨hG12, hb12⟩
    · rintro ⟨hG12, hb12⟩
      cases b₁ <;> cases b₂
      · exact hG12
      · change G₁ ⊆ convexHull ℝ (G₂ ∪ {v})
        exact Set.Subset.trans hG12 (Set.Subset.trans subset_union_left (subset_convexHull ℝ (G₂ ∪ {v})))
      · change true ≤ false at hb12
        exact absurd hb12 (by decide)
      · exact convexHull_mono (union_subset_union_left _ hG12)
  let e : PFaceLattice F₀ × Bool ≃o PFaceLattice P :=
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := @hmap_le }
  -- Deduce facet characterization via `e`!
  have htop : e (⟨F₀, IsExposed.refl F₀⟩, true) = ⟨P, IsExposed.refl P⟩ := by
    apply Subtype.ext
    change convexHull ℝ (F₀ ∪ {v}) = P
    refine Subset.antisymm (convexHull_min (union_subset hF₀.1.subset (singleton_subset_iff.mpr hv.1)) (isPoly_convex hP)) ?_
    rw [← convexHull_pverts_eq hP, hV]
    refine convexHull_mono (union_subset_union_left _ ?_)
    exact extremePoints_subset
  have hfacet_iff : ∀ p : PFaceLattice F₀ × Bool,
      (e p).1 ∈ pfacets P ↔
        (p = (⟨F₀, IsExposed.refl F₀⟩, false) ∨ (p.1.1 ∈ pfacets F₀ ∧ p.2 = true)) := by
    intro p
    constructor
    · rintro ⟨hHexp, hHne, hHmax⟩
      rcases p with ⟨⟨G, hG⟩, b⟩
      cases b
      · left
        have hle_base : ((⟨G, hG⟩, false) : PFaceLattice F₀ × Bool) ≤
            (⟨F₀, IsExposed.refl F₀⟩, false) := ⟨hG.subset, le_rfl⟩
        by_cases hGF₀ : G = F₀
        · subst hGF₀; rfl
        · exfalso
          have hlt : e (⟨G, hG⟩, false) < e (⟨F₀, IsExposed.refl F₀⟩, false) :=
            e.lt_iff_lt.mpr (lt_of_le_of_ne hle_base fun heq => hGF₀ (congrArg (fun q => q.1.1) heq))
          have hEqP : F₀ = P := hHmax F₀ hF₀.1 hlt
          exact hF₀.2.1 hEqP
      · right
        refine ⟨⟨hG, ?_, ?_⟩, rfl⟩
        · intro heq
          apply hHne
          have hp : ((⟨G, hG⟩, true) : PFaceLattice F₀ × Bool) = (⟨F₀, IsExposed.refl F₀⟩, true) := by
            apply Prod.ext
            · exact Subtype.ext heq
            · rfl
          exact congrArg Subtype.val ((congrArg e hp).trans htop)
        · intro G' hG' hGG'
          have hle_GG' : ((⟨G, hG⟩, true) : PFaceLattice F₀ × Bool) ≤ (⟨G', hG'⟩, true) :=
            ⟨hGG'.1, le_rfl⟩
          have hlt : e (⟨G, hG⟩, true) < e (⟨G', hG'⟩, true) :=
            e.lt_iff_lt.mpr (lt_of_le_of_ne hle_GG' fun heq =>
              hGG'.2 (le_of_eq (congrArg (fun q => q.1.1) heq).symm))
          have hEqP : (e (⟨G', hG'⟩, true)).1 = P := hHmax _ (e (⟨G', hG'⟩, true)).2 hlt
          have hEq : e (⟨G', hG'⟩, true) = e (⟨F₀, IsExposed.refl F₀⟩, true) := by
            apply Subtype.ext; rw [hEqP, htop]
          exact congrArg (fun q => q.1.1) (e.injective hEq)
    · rintro (rfl | ⟨hGfac, hb⟩)
      · exact hF₀
      · rcases p with ⟨⟨G, hG⟩, b⟩
        dsimp only at hGfac hb; subst hb
        refine ⟨(e (⟨G, hG⟩, true)).2, ?_, ?_⟩
        · intro hEqP
          have hEq : e (⟨G, hG⟩, true) = e (⟨F₀, IsExposed.refl F₀⟩, true) := by
            apply Subtype.ext; rw [hEqP, htop]
          exact hGfac.2.1 (congrArg (fun q => q.1.1) (e.injective hEq))
        · intro H' hH' hlt
          let q := e.symm ⟨H', hH'⟩
          have hq_eq : e q = ⟨H', hH'⟩ := e.apply_symm_apply _
          have hlt_q : (⟨G, hG⟩, true) < q := by
            rw [← e.lt_iff_lt, hq_eq]; exact hlt
          have hqb : q.2 = true := by
            have hle_b : true ≤ q.2 := hlt_q.1.2
            cases h : q.2
            · rw [h] at hle_b; exact absurd hle_b (by decide)
            · rfl
          have hGG' : G ⊂ q.1.1 := by
            refine lt_of_le_of_ne hlt_q.1.1 fun heq => hlt_q.2 ?_
            refine ⟨?_, ?_⟩
            · exact le_of_eq (Subtype.ext heq.symm)
            · change q.2 ≤ true; rw [hqb]
          have hq1 : q.1.1 = F₀ := hGfac.2.2 q.1.1 q.1.2 hGG'
          have hq_top : q = (⟨F₀, IsExposed.refl F₀⟩, true) := by
            rcases q with ⟨⟨q1, hq1p⟩, qb⟩
            dsimp only at hq1 hqb; subst hq1; subst hqb; rfl
          have : (⟨H', hH'⟩ : PFaceLattice P) = ⟨P, IsExposed.refl P⟩ := by
            rw [← hq_eq, hq_top, htop]
          exact congrArg Subtype.val this
  have hlift_facets : ∀ R ∈ pfacets F₀, convexHull ℝ (R ∪ {v}) ∈ pfacets P ∧
      convexHull ℝ (R ∪ {v}) ∩ F₀ = R ∧ v ∈ convexHull ℝ (R ∪ {v}) := by
    intro R hR
    have h1 : (e (⟨R, hR.1⟩, true)).1 ∈ pfacets P := (hfacet_iff _).mpr (Or.inr ⟨hR, rfl⟩)
    exact ⟨h1, (hlift R hR.1).2.1, (hlift R hR.1).2.2⟩
  -- Compute `(pfacets P).ncard = (pfacets F₀).ncard + 1`
  have hfacets_eq : pfacets P = insert F₀ ((fun R => convexHull ℝ (R ∪ {v})) '' pfacets F₀) := by
    ext H
    constructor
    · intro hH
      let p := e.symm ⟨H, hH.1⟩
      have hp : e p = ⟨H, hH.1⟩ := e.apply_symm_apply _
      have hHp : (e p).1 ∈ pfacets P := by rw [hp]; exact hH
      rcases (hfacet_iff p).mp hHp with hp_base | ⟨hRfac, hpb⟩
      · left
        have := congrArg Subtype.val (hp.symm.trans (congrArg e hp_base))
        exact this
      · right
        refine ⟨p.1.1, hRfac, ?_⟩
        dsimp only
        have : (e p).1 = convexHull ℝ (p.1.1 ∪ {v}) := by
          rcases p with ⟨⟨G, hG⟩, b⟩; dsimp only at hpb; subst hpb; rfl
        rw [← this, hp]
    · rintro (rfl | ⟨R, hR, rfl⟩)
      · exact hF₀
      · exact (hlift_facets R hR).1
  have hF₀_not_in : F₀ ∉ (fun R => convexHull ℝ (R ∪ {v})) '' pfacets F₀ := by
    rintro ⟨R, hR, heq⟩
    exact hvF₀ (heq ▸ (hlift_facets R hR).2.2)
  have hinj_lift : Set.InjOn (fun R => convexHull ℝ (R ∪ {v})) (pfacets F₀) := by
    intro R₁ hR₁ R₂ hR₂ heq
    dsimp only at heq
    have h1 := (hlift_facets R₁ hR₁).2.1
    have h2 := (hlift_facets R₂ hR₂).2.1
    rw [← h1, heq, h2]
  have hfacets_card : (pfacets P).ncard = (pfacets F₀).ncard + 1 := by
    rw [hfacets_eq, Set.ncard_insert_of_notMem hF₀_not_in ((pfacets_finite hF₀poly).image _),
      hinj_lift.ncard_image]
  exact ⟨hpdim_eq, hpverts_card, hfacets_card, hlift_facets, ⟨e.symm⟩⟩

/-! ### Section 3: k-Fold Pyramid Decomposition -/

/-- Product of two order isomorphisms. -/
def orderIsoProdCongr {α β γ δ : Type*} [LE α] [LE β] [LE γ] [LE δ]
    (e₁ : α ≃o γ) (e₂ : β ≃o δ) : α × β ≃o γ × δ where
  toEquiv := Equiv.prodCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    exact and_congr (e₁.map_rel_iff) (e₂.map_rel_iff)

lemma kfold_pyramid_decomp :
    ∀ n : ℕ, ∀ P : Set E, IsPoly P → pdim P = n →
      ∃ (k : ℕ) (Q : Set E) (v : Fin k → E) (R : Fin k → Set E),
        IsPoly Q ∧ ¬ IsPyramid Q ∧
        pdim P = pdim Q + k ∧
        (pverts Q).ncard + k = (pverts P).ncard ∧
        (pfacets Q).ncard + k = (pfacets P).ncard ∧
        (∀ i, v i ∈ pverts P) ∧ Function.Injective v ∧
        (∀ j, R j ∈ pfacets P) ∧ Function.Injective R ∧
        (∀ i j, v i ∈ R j ↔ i ≠ j) ∧
        Nonempty (PFaceLattice P ≃o PFaceLattice Q × (Fin k → Bool)) := by
  intro n
  induction n with
  | zero =>
    intro P hP hdim0
    have hnot_pyr : ¬ IsPyramid P := by
      rintro ⟨F, hF, hFne, v, hv, hvF, -⟩
      obtain ⟨w, hPw⟩ := (pdim_eq_zero_iff hP).mp hdim0
      obtain ⟨x₀, hx₀⟩ := hFne
      have hx₀w : x₀ = w := by simpa [hPw] using hF.1.subset hx₀
      have hvw : v = w := by simpa [hPw] using hv.1
      exact hvF (hvw.symm ▸ hx₀w ▸ hx₀)
    let e0 : PFaceLattice P ≃o PFaceLattice P × (Fin 0 → Bool) :=
      { toFun := fun x => (x, Fin.elim0)
        invFun := fun p => p.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨x, f⟩ => Prod.ext rfl (funext fun i => i.elim0)
        map_rel_iff' := ⟨fun h => h.1, fun h => ⟨h, fun i => i.elim0⟩⟩ }
    exact ⟨0, P, Fin.elim0, Fin.elim0, hP, hnot_pyr, by omega, by omega, by omega,
      fun i => i.elim0, fun i => i.elim0, fun j => j.elim0, fun j => j.elim0,
      fun i => i.elim0, ⟨e0⟩⟩
  | succ n ih =>
    intro P hP hdim
    by_cases hpyr : IsPyramid P
    · obtain ⟨F₀, hF₀, hF₀ne, v₀, hv₀, hv₀F₀, hV⟩ := hpyr
      obtain ⟨hpdim_eq, hpverts_card, hfacets_card, hlift_facets, ⟨ePyr⟩⟩ :=
        pyramid_structure hP hF₀ hF₀ne hv₀ hv₀F₀ hV
      have hF₀poly : IsPoly F₀ := face_isPoly hP hF₀.1 hF₀ne
      have hF₀dim : pdim F₀ = n := by omega
      obtain ⟨k', Q, v', R', hQpoly, hQnot_pyr, hdimQ, hvQ, hfQ,
        hv'_mem, hv'_inj, hR'_mem, hR'_inj, hinc', ⟨eF₀⟩⟩ := ih F₀ hF₀poly hF₀dim
      let v : Fin (k' + 1) → E := Fin.cons v₀ v'
      let R : Fin (k' + 1) → Set E := Fin.cons F₀ (fun j => convexHull ℝ (R' j ∪ {v₀}))
      -- OrderIso `(PFaceLattice Q × (Fin k' → Bool)) × Bool ≃o PFaceLattice Q × (Fin (k' + 1) → Bool)`
      let eProd : (PFaceLattice Q × (Fin k' → Bool)) × Bool ≃o
          PFaceLattice Q × (Fin (k' + 1) → Bool) :=
        { toFun := fun p => (p.1.1, Fin.cons p.2 p.1.2)
          invFun := fun q => ((q.1, Fin.tail q.2), q.2 0)
          left_inv := fun ⟨⟨x, f⟩, b⟩ =>
            Prod.ext (Prod.ext rfl (funext fun i => by simp [Fin.tail, Fin.cons])) (by simp [Fin.cons])
          right_inv := fun ⟨x, g⟩ =>
            Prod.ext rfl (funext fun i => by
              refine Fin.cases ?_ ?_ i
              · simp [Fin.cons]
              · intro j; simp [Fin.cons, Fin.tail])
          map_rel_iff' := by
            rintro ⟨⟨x₁, f₁⟩, b₁⟩ ⟨⟨x₂, f₂⟩, b₂⟩
            simp only [Prod.mk_le_mk, Pi.le_def]
            constructor
            · rintro ⟨hx, hcons⟩
              refine ⟨⟨hx, fun j => ?_⟩, ?_⟩
              · simpa [Fin.cons] using hcons j.succ
              · simpa [Fin.cons] using hcons 0
            · rintro ⟨⟨hx, hf⟩, hb⟩
              refine ⟨hx, fun i => ?_⟩
              refine Fin.cases ?_ ?_ i
              · simpa [Fin.cons] using hb
              · intro j; simpa [Fin.cons] using hf j }
      let eTotal : PFaceLattice P ≃o PFaceLattice Q × (Fin (k' + 1) → Bool) :=
        ePyr.trans ((orderIsoProdCongr eF₀ (OrderIso.refl Bool)).trans eProd)
      refine ⟨k' + 1, Q, v, R, hQpoly, hQnot_pyr, by omega, by omega, by omega,
        ?_, ?_, ?_, ?_, ?_, ⟨eTotal⟩⟩
      · intro i
        refine Fin.cases hv₀ (fun j => ?_) i
        have := hv'_mem j
        rw [hV]; exact Or.inl this
      · intro i₁ i₂ heq
        refine Fin.cases (motive := fun i₁ => v i₁ = v i₂ → i₁ = i₂) ?_ ?_ i₁ heq
        · refine Fin.cases (fun _ => rfl) (fun j₂ heq => ?_) i₂
          exfalso
          have : v₀ ∈ F₀ := by
            change v₀ = v' j₂ at heq
            rw [heq]; exact (hv'_mem j₂).1
          exact hv₀F₀ this
        · intro j₁
          refine Fin.cases (fun heq => ?_) (fun j₂ heq => ?_) i₂
          · exfalso
            have : v₀ ∈ F₀ := by
              change v' j₁ = v₀ at heq
              rw [← heq]; exact (hv'_mem j₁).1
            exact hv₀F₀ this
          · change v' j₁ = v' j₂ at heq
            exact congrArg Fin.succ (hv'_inj heq)
      · intro j
        refine Fin.cases hF₀ (fun j' => (hlift_facets (R' j') (hR'_mem j')).1) j
      · intro j₁ j₂ heq
        refine Fin.cases (motive := fun j₁ => R j₁ = R j₂ → j₁ = j₂) ?_ ?_ j₁ heq
        · refine Fin.cases (fun _ => rfl) (fun j₂ heq => ?_) j₂
          exfalso
          change F₀ = convexHull ℝ (R' j₂ ∪ {v₀}) at heq
          exact hv₀F₀ (heq ▸ (hlift_facets (R' j₂) (hR'_mem j₂)).2.2)
        · intro j₁
          refine Fin.cases (fun heq => ?_) (fun j₂ heq => ?_) j₂
          · exfalso
            change convexHull ℝ (R' j₁ ∪ {v₀}) = F₀ at heq
            exact hv₀F₀ (heq ▸ (hlift_facets (R' j₁) (hR'_mem j₁)).2.2)
          · change convexHull ℝ (R' j₁ ∪ {v₀}) = convexHull ℝ (R' j₂ ∪ {v₀}) at heq
            have h1 := (hlift_facets (R' j₁) (hR'_mem j₁)).2.1
            have h2 := (hlift_facets (R' j₂) (hR'_mem j₂)).2.1
            rw [← h1, heq, h2] at h1
            -- directly:
            have hR_eq : R' j₁ = R' j₂ := by
              rw [← (hlift_facets (R' j₁) (hR'_mem j₁)).2.1, heq,
                  (hlift_facets (R' j₂) (hR'_mem j₂)).2.1]
            exact congrArg Fin.succ (hR'_inj hR_eq)
      · intro i j
        refine Fin.cases ?_ ?_ i
        · refine Fin.cases ?_ ?_ j
          · simp [v, R, hv₀F₀]
          · intro j'
            simp only [v, R, Fin.cons_zero, Fin.cons_succ]
            exact ⟨fun _ => (Fin.succ_ne_zero j').symm, fun _ => (hlift_facets (R' j') (hR'_mem j')).2.2⟩
        · intro i'
          refine Fin.cases ?_ ?_ j
          · simp [v, R, (hv'_mem i').1]
          · intro j'
            simp only [v, R, Fin.cons_succ, ne_eq, Fin.succ_inj]
            have hmemF₀ : v' i' ∈ F₀ := (hv'_mem i').1
            have hinter := (hlift_facets (R' j') (hR'_mem j')).2.1
            have hiff : v' i' ∈ convexHull ℝ (R' j' ∪ {v₀}) ↔ v' i' ∈ R' j' := by
              constructor
              · intro h; rw [← hinter]; exact ⟨h, hmemF₀⟩
              · intro h; exact subset_convexHull ℝ _ (Or.inl h)
            rw [hiff, hinc' i' j']
    · let e0 : PFaceLattice P ≃o PFaceLattice P × (Fin 0 → Bool) :=
        { toFun := fun x => (x, Fin.elim0)
          invFun := fun p => p.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨x, f⟩ => Prod.ext rfl (funext fun i => i.elim0)
          map_rel_iff' := ⟨fun h => h.1, fun h => ⟨h, fun i => i.elim0⟩⟩ }
      exact ⟨0, P, Fin.elim0, Fin.elim0, hP, hpyr, by omega, by omega, by omega,
        fun i => i.elim0, fun i => i.elim0, fun j => j.elim0, fun j => j.elim0,
        fun i => i.elim0, ⟨e0⟩⟩

/-! ### Section 4: Dimension Bound for Non-Pyramids -/

/-- Recursive upper bound on the dimension of a non-pyramid polytope with
at most `d + 1 + α` vertices and at most `d + 1 + β` facets. -/
def dimBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | α + 1, β => (α + 3) * dimBound α β + (α + 2) * (β + 1) + 1

lemma non_pyramid_pdim_le :
    ∀ α β : ℕ, ∀ P : Set E, IsPoly P → ¬ IsPyramid P →
      (pverts P).ncard ≤ pdim P + 1 + α →
      (pfacets P).ncard ≤ pdim P + 1 + β →
      pdim P ≤ dimBound α β := by
  intro α
  induction α with
  | zero =>
    intro β P hP hnot_pyr hV _
    by_contra hgt
    have hd1 : 1 ≤ pdim P := by simp [dimBound] at hgt; omega
    -- Any polytope of dimension `d ≥ 1` has at least one facet `F`!
    obtain ⟨c, ⟨C⟩⟩ := exists_centered hP
    have hd1' : 1 ≤ pdim (shift c P) := by rwa [shift_pdim]
    obtain ⟨l', hl'_le, -, -, hl'_dim⟩ :=
      centered_pivot_to_full C 0 (pdim (shift c P)) 0 (fun _ _ => by simp) (Nat.sub_le _ _)
    obtain ⟨hF'_fac, hF'_ne, -, -⟩ := centered_facet_of_full_span C hd1' hl'_le hl'_dim
    let F := shift (-c) { x ∈ shift c P | l' x = 1 }
    have hF : F ∈ pfacets P := (shift_pfacets c).mp (by rwa [shift_neg_shift])
    have ⟨hFne, hFdim⟩ := facet_nonempty_and_pdim hP hd1 hF
    have hFpoly : IsPoly F := face_isPoly hP hF.1 hFne
    have hFV_lb : pdim P ≤ (pverts F).ncard := by
      have := pdim_add_one_le_pverts_ncard hFpoly
      omega
    have hFV_sub : pverts F ⊆ pverts P := by
      rw [face_pverts hF.1]; exact inter_subset_left
    have hFV_ne : pverts F ≠ pverts P := by
      intro heq
      have hFP : F = P := by
        rw [← convexHull_pverts_eq hFpoly, heq, convexHull_pverts_eq hP]
      exact hF.2.1 hFP
    have hFV_lt : (pverts F).ncard < (pverts P).ncard :=
      Set.ncard_lt_ncard (lt_of_le_of_ne hFV_sub hFV_ne) (pverts_finite hP)
    have hdiff_card : (pverts P \ pverts F).ncard = 1 := by
      have h1 := Set.ncard_sdiff_add_ncard_of_subset hFV_sub (pverts_finite hP)
      omega
    obtain ⟨v, hv_eq⟩ := Set.ncard_eq_one.mp hdiff_card
    have hv_mem : v ∈ pverts P \ pverts F := hv_eq ▸ rfl
    have hvP : v ∈ pverts P := hv_mem.1
    have hvF : v ∉ F := fun hvF => hv_mem.2 (by rw [face_pverts hF.1]; exact ⟨hvP, hvF⟩)
    have hV_union : pverts P = pverts F ∪ {v} := by
      rw [← hv_eq, union_comm, sdiff_union_of_subset hFV_sub]
    exact hnot_pyr ⟨F, hF, hFne, v, hvP, hvF, hV_union⟩
  | succ α ih =>
    intro β P hP hnot_pyr hV hF_card
    by_cases hd0 : pdim P = 0
    · simp [hd0]
    · by_cases hd1 : pdim P = 1
      · exact absurd (pdim_eq_one_isPyramid hP hd1) hnot_pyr
      · have hd2 : 2 ≤ pdim P := by omega
        -- Pick a facet `F` of `P`
        obtain ⟨c, ⟨C⟩⟩ := exists_centered hP
        have hd1' : 1 ≤ pdim (shift c P) := by rw [shift_pdim]; omega
        obtain ⟨l', hl'_le, -, -, hl'_dim⟩ :=
          centered_pivot_to_full C 0 (pdim (shift c P)) 0 (fun _ _ => by simp) (Nat.sub_le _ _)
        obtain ⟨hF'_fac, -, -, -⟩ := centered_facet_of_full_span C hd1' hl'_le hl'_dim
        let F := shift (-c) { x ∈ shift c P | l' x = 1 }
        have hF : F ∈ pfacets P := (shift_pfacets c).mp (by rwa [shift_neg_shift])
        have ⟨hFne, hFdim⟩ := facet_nonempty_and_pdim hP (by omega) hF
        have hFpoly : IsPoly F := face_isPoly hP hF.1 hFne
        -- Bound `(pverts F).ncard ≤ pdim F + 1 + α`
        have hFV_sub : pverts F ⊆ pverts P := by
          rw [face_pverts hF.1]; exact inter_subset_left
        have hdiff_ge2 : 2 ≤ (pverts P \ pverts F).ncard := by
          by_contra hlt2
          have hle1 : (pverts P \ pverts F).ncard ≤ 1 := by omega
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
          · have hdiff_emp : pverts P \ pverts F = ∅ :=
              (Set.ncard_eq_zero ((pverts_finite hP).sdiff)).mp h0
            have hEqV : pverts P = pverts F :=
              Subset.antisymm (sdiff_eq_empty.mp hdiff_emp) hFV_sub
            have hFP : F = P := by
              rw [← convexHull_pverts_eq hFpoly, ← hEqV, convexHull_pverts_eq hP]
            exact hF.2.1 hFP
          · obtain ⟨v, hv_eq⟩ := Set.ncard_eq_one.mp h1
            have hv_mem : v ∈ pverts P \ pverts F := hv_eq ▸ rfl
            have hvF : v ∉ F := fun hvF => hv_mem.2 (by rw [face_pverts hF.1]; exact ⟨hv_mem.1, hvF⟩)
            have hV_union : pverts P = pverts F ∪ {v} := by
              rw [← hv_eq, union_comm, sdiff_union_of_subset hFV_sub]
            exact hnot_pyr ⟨F, hF, hFne, v, hv_mem.1, hvF, hV_union⟩
        have hFV_card : (pverts F).ncard ≤ pdim F + 1 + α := by
          have hsum := Set.ncard_sdiff_add_ncard_of_subset hFV_sub (pverts_finite hP)
          omega
        -- Bound `(pfacets F).ncard ≤ pdim F + 1 + β` via Diamond Property
        classical
        let liftR : Set E → Set E := fun R =>
          if hR : R ∈ pfacets F then Classical.choose (diamond_property hP hd2 hF hR) else ∅
        have hliftR_spec : ∀ R ∈ pfacets F,
            liftR R ∈ pfacets P ∧ liftR R ≠ F ∧ F ∩ liftR R = R := by
          intro R hR
          simp only [liftR, dif_pos hR]
          exact Classical.choose_spec (diamond_property hP hd2 hF hR)
        have hliftR_inj : Set.InjOn liftR (pfacets F) := by
          intro R₁ hR₁ R₂ hR₂ heq
          have h1 := (hliftR_spec R₁ hR₁).2.2
          have h2 := (hliftR_spec R₂ hR₂).2.2
          rw [← h1, heq, h2]
        have hliftR_sub : liftR '' pfacets F ⊆ pfacets P \ {F} := by
          rintro _ ⟨R, hR, rfl⟩
          exact ⟨(hliftR_spec R hR).1, (hliftR_spec R hR).2.1⟩
        have hFF_card : (pfacets F).ncard ≤ pdim F + 1 + β := by
          have h1 : (pfacets F).ncard = (liftR '' pfacets F).ncard :=
            (hliftR_inj.ncard_image).symm
          have h2 : (liftR '' pfacets F).ncard ≤ (pfacets P \ {F}).ncard :=
            Set.ncard_le_ncard hliftR_sub ((pfacets_finite hP).sdiff)
          have h3 : (pfacets P \ {F}).ncard + 1 = (pfacets P).ncard :=
            Set.ncard_sdiff_singleton_add_one hF (pfacets_finite hP)
          omega
        -- k-fold pyramid decomposition of `F`
        obtain ⟨k, Q, v, R, hQpoly, hQnot_pyr, hdimQ, hvQ, hfQ,
          hv_mem, hv_inj, hR_mem, hR_inj, hinc, -⟩ := kfold_pyramid_decomp (pdim F) F hFpoly rfl
        have hQ_bound : pdim Q ≤ dimBound α β := ih β Q hQpoly hQnot_pyr (by omega) (by omega)
        -- Lift `R 0, ..., R (k - 1)` to distinct facets `F_j = liftR (R j) ∈ pfacets P \ {F}`
        let Fj : Fin k → Set E := fun j => liftR (R j)
        have hFj_fac : ∀ j, Fj j ∈ pfacets P := fun j => (hliftR_spec (R j) (hR_mem j)).1
        have hFj_ne_F : ∀ j, Fj j ≠ F := fun j => (hliftR_spec (R j) (hR_mem j)).2.1
        have hFj_inter : ∀ j, F ∩ Fj j = R j := fun j => (hliftR_spec (R j) (hR_mem j)).2.2
        have hFj_inj : Function.Injective Fj := by
          intro j₁ j₂ heq
          exact hR_inj (hliftR_inj (hR_mem j₁) (hR_mem j₂) heq)
        -- Remaining facets `Rem = pfacets P \ (insert F (range Fj))`
        let Used : Set (Set E) := insert F (Set.range Fj)
        let Rem : Set (Set E) := pfacets P \ Used
        have hUsed_sub : Used ⊆ pfacets P := by
          rintro G (rfl | ⟨j, rfl⟩)
          · exact hF
          · exact hFj_fac j
        have hUsed_card : Used.ncard = k + 1 := by
          have hF_not_range : F ∉ Set.range Fj := by
            rintro ⟨j, hj⟩; exact hFj_ne_F j hj
          rw [Set.ncard_insert_of_notMem hF_not_range (Set.finite_range Fj),
            Set.ncard_range_of_injective hFj_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
        have hRem_card : Rem.ncard ≤ dimBound α β + 1 + β := by
          have hsum : Rem.ncard + Used.ncard = (pfacets P).ncard :=
            Set.ncard_sdiff_add_ncard_of_subset hUsed_sub (pfacets_finite hP)
          omega
        -- Each `v i` must miss some facet `G_i ∈ Rem`!
        have hex_miss : ∀ i : Fin k, ∃ G ∈ Rem, v i ∉ G := by
          intro i
          by_contra hno
          push Not at hno
          have hvi_P : v i ∈ pverts P := hFV_sub (hv_mem i)
          have hvi_F : v i ∈ F := (hv_mem i).1
          have hvi_not_Fi : v i ∉ Fj i := by
            intro hmem
            have : v i ∈ R i := by rw [← hFj_inter i]; exact ⟨hvi_F, hmem⟩
            exact (hinc i i).mp this rfl
          have hall : ∀ G ∈ pfacets P, G ≠ Fj i → v i ∈ G := by
            intro G hG hGne
            by_cases hGused : G ∈ Used
            · rcases hGused with rfl | ⟨j, rfl⟩
              · exact hvi_F
              · have hij : i ≠ j := fun h => hGne (by rw [h])
                have hR : v i ∈ R j := (hinc i j).mpr hij
                rw [← hFj_inter j] at hR
                exact hR.2
            · exact hno G ⟨hG, hGused⟩
          exact hnot_pyr (pyramid_of_misses_one_facet hP (by omega) (hFj_fac i) hvi_P hvi_not_Fi hall)
        -- Map `g : Fin k → Set E` sending `i` to a facet in `Rem` missing `v i`
        classical
        let g : Fin k → Set E := fun i => Classical.choose (hex_miss i)
        have hg_mem : ∀ i, g i ∈ Rem := fun i => (Classical.choose_spec (hex_miss i)).1
        have hg_miss : ∀ i, v i ∉ g i := fun i => (Classical.choose_spec (hex_miss i)).2
        -- Each fiber of `g` has size `≤ α + 2` (since every facet `G ∈ Rem` misses `≤ α + 2` vertices of `P`!)
        let RemFin : Finset (Set E) := ((pfacets_finite hP).sdiff (t := Used)).toFinset
        have hRemFin_card : RemFin.card = Rem.ncard := by
          rw [← Set.ncard_coe_finset, Finite.coe_toFinset]
        have hfiber_le : ∀ G ∈ RemFin, (Finset.univ.filter fun i : Fin k => g i = G).card ≤ α + 2 := by
          intro G hG_fin
          have hGRem : G ∈ Rem := (Finite.mem_toFinset _).mp hG_fin
          have hGfac : G ∈ pfacets P := hGRem.1
          have ⟨hGne, hGdim⟩ := facet_nonempty_and_pdim hP (by omega) hGfac
          have hGpoly : IsPoly G := face_isPoly hP hGfac.1 hGne
          have hGV_lb : pdim P ≤ (pverts G).ncard := by
            have := pdim_add_one_le_pverts_ncard hGpoly
            omega
          have hGV_sub : pverts G ⊆ pverts P := by
            rw [face_pverts hGfac.1]; exact inter_subset_left
          have hmiss_le : (pverts P \ pverts G).ncard ≤ α + 2 := by
            have hsum := Set.ncard_sdiff_add_ncard_of_subset hGV_sub (pverts_finite hP)
            omega
          let fib : Finset (Fin k) := Finset.univ.filter fun i : Fin k => g i = G
          have hsub_miss : (fib.image v : Set E) ⊆ pverts P \ pverts G := by
            intro x hx
            rw [Finset.coe_image] at hx
            rcases hx with ⟨i, hi, rfl⟩
            have hgi : g i = G := (Finset.mem_filter.mp hi).2
            refine ⟨hFV_sub (hv_mem i), fun h => ?_⟩
            exact hg_miss i (hgi ▸ h.1)
          have hfib_card : (Finset.univ.filter fun i : Fin k => g i = G).card =
              (fib.image v : Set E).ncard := by
            change fib.card = (fib.image v : Set E).ncard
            rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hv_inj]
          have hle : (fib.image v : Set E).ncard ≤ (pverts P \ pverts G).ncard :=
            Set.ncard_le_ncard hsub_miss ((pverts_finite hP).sdiff)
          omega
        -- Sum fiber sizes over `RemFin` to bound `k`
        have hk_le : k ≤ (α + 2) * Rem.ncard := by
          have hpart : (Finset.univ : Finset (Fin k)).card =
              ∑ G ∈ RemFin, (Finset.univ.filter fun i : Fin k => g i = G).card := by
            rw [← Finset.card_biUnion]
            · congr 1
              ext i
              simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
              exact ⟨g i, (Finite.mem_toFinset _).mpr (hg_mem i), rfl⟩
            · intro G₁ _ G₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro i hi₁ hi₂
              exact hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
          have hsum_le : ∑ G ∈ RemFin, (Finset.univ.filter fun i : Fin k => g i = G).card ≤
              ∑ _G ∈ RemFin, (α + 2) := Finset.sum_le_sum hfiber_le
          rw [Finset.sum_const, smul_eq_mul, hRemFin_card, mul_comm] at hsum_le
          rw [Finset.card_univ, Fintype.card_fin] at hpart
          omega
        -- Combine!
        change pdim P ≤ (α + 3) * dimBound α β + (α + 2) * (β + 1) + 1
        have hmul : (α + 2) * Rem.ncard ≤ (α + 2) * (dimBound α β + 1 + β) :=
          Nat.mul_le_mul_left (α + 2) hRem_card
        have hcalc : (α + 2) * (dimBound α β + 1 + β) + dimBound α β + 1 =
            (α + 3) * dimBound α β + (α + 2) * (β + 1) + 1 := by ring
        omega

end PolytopeBasics

/-! ### Section 5: Counting Combinatorial Types -/

section MainTheorem

open OMA.S_mo_187146

/-- Signature space for non-pyramid polytopes of dimension `≤ D` with `≤ N` vertices. -/
abbrev Sig (D N : ℕ) : Type :=
  Σ (_dQ : Fin (D + 1)), Σ (nQ : Fin (N + 1)), Finset (Finset (Fin nQ.1))

lemma faceLattice_orderIso_finset {d : ℕ} {Q : Set (Fin d → ℝ)} (hQ : IsPoly Q) :
    ∃ (nQ : ℕ) (S : Finset (Finset (Fin nQ))),
      nQ = (pverts Q).ncard ∧
      Nonempty (PFaceLattice Q ≃o { s : Finset (Fin nQ) // s ∈ S }) := by
  classical
  let Vfin : Finset (Fin d → ℝ) := (pverts_finite hQ).toFinset
  have hVfin_card : Vfin.card = (pverts Q).ncard := by
    rw [← Set.ncard_coe_finset, Finite.coe_toFinset]
  let nQ : ℕ := Vfin.card
  let eV : Vfin ≃ Fin nQ := Vfin.equivFin
  -- Map each face `F` of `Q` to `Finset (Fin nQ)` via `v ↦ eV v` for `v ∈ Vfin ∩ F`
  let f : PFaceLattice Q → Finset (Fin nQ) := fun F =>
    Finset.univ.filter fun i : Fin nQ => (eV.symm i).1 ∈ F.1
  have hf_le : ∀ F₁ F₂ : PFaceLattice Q, f F₁ ≤ f F₂ ↔ F₁ ≤ F₂ := by
    intro F₁ F₂
    constructor
    · intro hle
      change F₁.1 ⊆ F₂.1
      rw [face_eq_convexHull_pverts hQ F₁.2, face_eq_convexHull_pverts hQ F₂.2]
      refine convexHull_mono ?_
      rintro v ⟨hvQ, hvF₁⟩
      refine ⟨hvQ, ?_⟩
      have hvV : v ∈ Vfin := (Finite.mem_toFinset _).mpr hvQ
      let i := eV ⟨v, hvV⟩
      have hi1 : i ∈ f F₁ := by
        simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, i, Equiv.symm_apply_apply]
        exact hvF₁
      have hi2 : i ∈ f F₂ := hle hi1
      simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, i, Equiv.symm_apply_apply] at hi2
      exact hi2
    · intro hle i hi
      simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hle hi
  let _ : Fintype (PFaceLattice Q) := (faces_finite hQ).fintype
  let S : Finset (Finset (Fin nQ)) := Finset.univ.image f
  have hf_inj : Function.Injective f := by
    intro F₁ F₂ heq
    exact le_antisymm ((hf_le F₁ F₂).mp (le_of_eq heq)) ((hf_le F₂ F₁).mp (le_of_eq heq.symm))
  let toSub : PFaceLattice Q → { s : Finset (Fin nQ) // s ∈ S } :=
    fun F => ⟨f F, Finset.mem_image_of_mem f (Finset.mem_univ F)⟩
  have hbij : Function.Bijective toSub := by
    constructor
    · intro F₁ F₂ heq
      exact hf_inj (congrArg Subtype.val heq)
    · rintro ⟨s, hs⟩
      obtain ⟨F, -, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨F, rfl⟩
  let eEquiv : PFaceLattice Q ≃ { s : Finset (Fin nQ) // s ∈ S } := Equiv.ofBijective toSub hbij
  let eOrd : PFaceLattice Q ≃o { s : Finset (Fin nQ) // s ∈ S } :=
    { toEquiv := eEquiv
      map_rel_iff' := by
        intro F₁ F₂
        exact hf_le F₁ F₂ }
  exact ⟨nQ, S, hVfin_card, ⟨eOrd⟩⟩

lemma isPolytope_to_isPoly {d : ℕ} {P : Set (Fin d → ℝ)} (hP : IsPolytope d P) :
    IsPoly P ∧ pdim P = d := by
  have hne : P.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hbot : affineSpan ℝ P ≤ ⊥ := by
      rw [hemp]
      exact affineSpan_le.mpr (empty_subset _)
    have h0 : (0 : Fin d → ℝ) ∈ (⊥ : AffineSubspace ℝ (Fin d → ℝ)) :=
      hbot (by rw [hP.2]; trivial)
    exact h0
  have hvs : vectorSpan ℝ P = ⊤ := by
    rw [← direction_affineSpan, hP.2, AffineSubspace.direction_top]
  have hdim : pdim P = d := by
    unfold pdim
    rw [hvs, finrank_top, Module.finrank_fin_fun]
  exact ⟨⟨hP.1, hne⟩, hdim⟩

lemma main_proof :
    ∀ α β : ℕ, ∃ C : ℕ, ∀ d : ℕ,
      Finite (CombTypes d α β) ∧ Nat.card (CombTypes d α β) ≤ C := by
  intro α β
  let D : ℕ := dimBound α β
  let N : ℕ := D + 1 + α
  refine ⟨Fintype.card (Sig D N), fun d => ?_⟩
  -- For each `P : BoundedPolytopes d α β`, build its signature `σ P : Sig D N`
  -- along with an order iso `FaceLattice P.1 ≃o {s // s ∈ σ.2.2} × (Fin (d - σ.1.1) → Bool)`.
  have hex_sig : ∀ P : BoundedPolytopes d α β,
      ∃ sig : Sig D N,
        Nonempty (FaceLattice P.1 ≃o
          { s : Finset (Fin sig.2.1.1) // s ∈ sig.2.2 } × (Fin (d - sig.1.1) → Bool)) := by
    intro P
    obtain ⟨hPoly, hdimP⟩ := isPolytope_to_isPoly P.2.1
    obtain ⟨k, Q, -, -, hQpoly, hQnot_pyr, hdimQ, hvQ, hfQ, -, -, -, -, -, ⟨ePyr⟩⟩ :=
      kfold_pyramid_decomp d P.1 hPoly hdimP
    have hQV_bound : (pverts Q).ncard ≤ pdim Q + 1 + α := by
      have h1 : (pverts P.1).ncard ≤ d + 1 + α := P.2.2.1
      omega
    have hQF_bound : (pfacets Q).ncard ≤ pdim Q + 1 + β := by
      have h1 : (pfacets P.1).ncard ≤ d + 1 + β := P.2.2.2
      omega
    have hdQ_le : pdim Q ≤ D := non_pyramid_pdim_le α β Q hQpoly hQnot_pyr hQV_bound hQF_bound
    have hnQ_le : (pverts Q).ncard ≤ N := by omega
    obtain ⟨nQ, S, hnQ_eq, ⟨eQ⟩⟩ := faceLattice_orderIso_finset hQpoly
    have hnQ_lt : nQ < N + 1 := by omega
    have hdQ_lt : pdim Q < D + 1 := by omega
    have hk_eq : k = d - pdim Q := by omega
    let sig : Sig D N := ⟨⟨pdim Q, hdQ_lt⟩, ⟨nQ, hnQ_lt⟩, S⟩
    refine ⟨sig, ⟨?_⟩⟩
    let eK : (Fin k → Bool) ≃o (Fin (d - pdim Q) → Bool) :=
      { toEquiv := Equiv.arrowCongr (finCongr hk_eq) (Equiv.refl Bool)
        map_rel_iff' := by
          intro f g
          constructor
          · intro h i
            simpa using h (finCongr hk_eq i)
          · intro h j
            simpa using h ((finCongr hk_eq).symm j) }
    exact ePyr.trans (orderIsoProdCongr eQ eK)
  let σ : BoundedPolytopes d α β → Sig D N := fun P => Classical.choose (hex_sig P)
  have hσ_iso : ∀ P : BoundedPolytopes d α β,
      Nonempty (FaceLattice P.1 ≃o
        { s : Finset (Fin (σ P).2.1.1) // s ∈ (σ P).2.2 } × (Fin (d - (σ P).1.1) → Bool)) :=
    fun P => Classical.choose_spec (hex_sig P)
  -- Define map `CombTypes d α β → Sig D N` via `Quotient.out`
  let φ : CombTypes d α β → Sig D N := fun q => σ q.out
  have hφ_inj : Function.Injective φ := by
    intro q₁ q₂ heq
    have hsig_eq : σ q₁.out = σ q₂.out := heq
    obtain ⟨e₁⟩ := hσ_iso q₁.out
    obtain ⟨e₂⟩ := hσ_iso q₂.out
    have hcomb : CombinatoriallyEquiv q₁.out.1 q₂.out.1 := by
      let eMid : { s : Finset (Fin (σ q₁.out).2.1.1) // s ∈ (σ q₁.out).2.2 } ×
            (Fin (d - (σ q₁.out).1.1) → Bool) ≃o
          { s : Finset (Fin (σ q₂.out).2.1.1) // s ∈ (σ q₂.out).2.2 } ×
            (Fin (d - (σ q₂.out).1.1) → Bool) := by
        rw [hsig_eq]
      exact ⟨e₁.trans (eMid.trans e₂.symm)⟩
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
    exact Quotient.sound hcomb
  have hfin : Finite (CombTypes d α β) := Finite.of_injective φ hφ_inj
  refine ⟨hfin, ?_⟩
  have hle := Nat.card_le_card_of_injective φ hφ_inj
  rwa [Nat.card_eq_fintype_card (α := Sig D N)] at hle

end MainTheorem

end OMA.P_mo_187146

theorem OMA.solution : type_of% @OMA.S_mo_187146.main :=
  OMA.P_mo_187146.main_proof
