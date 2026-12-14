import OMAStatements.S_mo_159473

/- Crux.

For every m n r : ℕ with 2 ≤ n, every K : Complex m with IsPLManifold n K,
every ε : ℝ with 0 < ε and ((n : ℝ) + 1) * ε < 1, and every
f : Fin r → Finset (EuclideanCoordinates m) satisfying Function.Injective f,
Set.range f = K.faces, and Monotone (fun i => (f i).card), take any
F : ∀ i : Fin r, ThresholdSectorFamily n K ε (f i).
For every L : Complex m with IsSubdivision L K and EdgeStellarRefinement K L,
assume that for every i : Fin r and a : Fin (F i).count, the space of
regionComplex L (thresholdSector K ε (f i) ((F i).direction a)) equals that
threshold sector. Order the dependent pairs (i, a) lexicographically. For every
such pair let Q be its sector complex, P the unionWithin L of the sector
complexes at all strictly earlier pairs, and N the unionWithin L of the sector
complexes at all pairs up to and including the current one. Assume IsPLManifold
n P. For every s ∈ (P ⊓ Q).faces with s.card < n, prove

  HasBallLink n N s ∨
    PLHomeomorphic (linkSpace N s) (simplexBoundary (n + 2 - s.card)).

The local affine model of Q identifies its interface with marked facets.
A homogeneous map sends the model to a tent whose base is the interface.
The proof glues this tent to the normal cone of P along that base. The local
openness lemma applies to maps that are continuous and injective on a subset D
of a finite-dimensional real normed space, with a codomain of the same dimension.
It uses a finite cover of D by intersections with finitely many affine
halfspaces, with a linear formula on each member of the cover. Every
interior point of D maps to an interior point of its image.
-/

open Set Geometry OMA.S_mo_159473
open Geometry.SimplicialComplex (mem_space_iff)
open Finset (mem_erase erase_subset mem_filter coe_subset coe_inter coe_image mem_map card_pos
    card_union_of_disjoint card_erase_of_mem card_eq_one card_insert_of_notMem
    card_sdiff_of_subset sum_congr sum_add_distrib sum_subset sum_eq_zero sum_sub_distrib
    sum_nonneg sum_ite_eq sum_attach sum_const sum_div sum_mul sum_eq_zero_iff_of_nonneg
    sum_union sum_sdiff sum_insert sum_image sum_le_sum sum_pair sum_lt_sum sum_filter mul_sum
    smul_sum)

namespace OMA.Mo159473

private abbrev Coord := EuclideanCoordinates

private def unionWithin {m : ℕ} (L : Complex m) {ι : Type*}
    (A : ι → Complex m) (h : ∀ i, A i ≤ L) : Complex m where
  faces := ⋃ i, (A i).faces
  indep := fun hs => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    exact L.indep (h i hi)
  isRelLowerSet_faces := IsRelLowerSet.iUnion fun i => (A i).isRelLowerSet_faces
  inter_subset_convexHull := fun hs ht => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    obtain ⟨j, hj⟩ := mem_iUnion.mp ht
    exact L.inter_subset_convexHull (h i hi) (h j hj)

private theorem unionWithin_le {m : ℕ} {L : Complex m} {ι : Type*}
    {A : ι → Complex m} (h : ∀ i, A i ≤ L) : unionWithin L A h ≤ L :=
  iUnion_subset h

private theorem space_unionWithin {m : ℕ} {L : Complex m} {ι : Type*}
    {A : ι → Complex m} (h : ∀ i, A i ≤ L) :
    (unionWithin L A h).space = ⋃ i, (A i).space := by
  ext x
  simp only [mem_space_iff, unionWithin, mem_iUnion]
  exact ⟨fun ⟨s, ⟨i, hi⟩, hx⟩ => ⟨i, s, hi, hx⟩,
    fun ⟨i, s, hi, hx⟩ => ⟨s, ⟨i, hi⟩, hx⟩⟩

private def faceComplex {m : ℕ} (K : Complex m) (s : Finset (Coord m))
    (hs : s ∈ K.faces) : Complex m where
  faces := {t | t.Nonempty ∧ t ⊆ s}
  indep := fun ht => K.indep (K.down_closed hs ht.2 ht.1)
  isRelLowerSet_faces := fun {_} ht => ⟨ht.1, fun _ huv hu => ⟨hu, huv.trans ht.2⟩⟩
  inter_subset_convexHull := fun ht hu =>
    K.inter_subset_convexHull (K.down_closed hs ht.2 ht.1) (K.down_closed hs hu.2 hu.1)

private theorem faceComplex_le {m : ℕ} {K : Complex m} {s} (hs : s ∈ K.faces) :
    faceComplex K s hs ≤ K :=
  fun _ ht => K.down_closed hs ht.2 ht.1

private theorem faceComplex_space {m : ℕ} {K : Complex m} {s} (hs : s ∈ K.faces) :
    (faceComplex K s hs).space = convexHull ℝ (s : Set (Coord m)) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    exact convexHull_mono (coe_subset.mpr ht.2) hxt
  · apply SimplicialComplex.convexHull_subset_space
    exact ⟨K.nonempty_of_mem_faces hs, Finset.Subset.refl _⟩

private theorem linkSpace_empty_of_maximal {m : ℕ} {K : Complex m} {s}
    (h : ∀ t ∈ K.faces, s ⊆ t → t ⊆ s) : linkSpace K s = ∅ := by
  classical
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  unfold linkSpace at hx
  obtain ⟨t, ht, _⟩ := mem_iUnion₂.mp hx
  have hu := h _ ht.2.2 Finset.subset_union_left
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces ht.1
  exact (Finset.disjoint_left.mp ht.2.1) (hu (Finset.mem_union_right _ hv)) hv

private theorem manifold_zero_subcomplex {m : ℕ} {K P : Complex m}
    (hK : IsPLManifold 0 K) (hP : P ≤ K) : IsPLManifold 0 P := by
  classical
  have hcard : ∀ s ∈ K.faces, s.card = 1 := by
    intro s hs
    obtain ⟨t, _, hst, ht⟩ := (hK.2 s hs).1
    have hle := Finset.card_le_card hst
    have hpos := card_pos.mpr (K.nonempty_of_mem_faces hs)
    omega
  refine ⟨hK.1.subset hP, fun s hs => ⟨⟨s, hs, Finset.Subset.refl _, hcard _ (hP hs)⟩, ?_⟩⟩
  have hmax : ∀ t ∈ K.faces, s ⊆ t → t ⊆ s := fun t ht hst =>
    (Finset.eq_of_subset_of_card_le hst (by rw [hcard _ ht, hcard _ (hP hs)])).ge
  have hlink : linkSpace P s = linkSpace K s := by
    rw [linkSpace_empty_of_maximal (fun t ht => hmax t (hP ht)),
      linkSpace_empty_of_maximal hmax]
  rcases (hK.2 s (hP hs)).2 with hb | hb
  · exact (by have := hb.1; have := hcard _ (hP hs); omega)
  · exact Or.inr (hlink.symm ▸ hb)

private theorem faces_enum {m n : ℕ} {K : Complex m} (hK : IsPLManifold n K) :
    ∃ (k : ℕ) (f : Fin k → Finset (Coord m)),
      Function.Injective f ∧ (∀ i, f i ∈ K.faces ∧ (f i).card = n + 1) ∧
      ∀ s ∈ K.faces, ∃ i, s ⊆ f i := by
  classical
  let T := {s ∈ K.faces | s.card = n+1}
  letI : Fintype T := (hK.1.subset (fun _ hs => hs.1 : T ⊆ K.faces)).fintype
  let e := (Fintype.equivFin T).symm
  refine ⟨Fintype.card T, (fun i => (e i).val), Subtype.val_injective.comp e.injective,
    fun i => (e i).property, fun s hs => ?_⟩
  obtain ⟨t, ht, hst, hcard⟩ := (hK.2 s hs).1
  exact ⟨e.symm ⟨t, ht, hcard⟩, by simpa only [Equiv.apply_symm_apply] using hst⟩

private theorem union_facet_spaces {m : ℕ} {K : Complex m} {ι : Type*}
    {f : ι → Finset (Coord m)} (hf : ∀ i, f i ∈ K.faces)
    (hcover : ∀ s ∈ K.faces, ∃ i, s ⊆ f i) :
    (⋃ i, (faceComplex K (f i) (hf i)).space) = K.space := by
  simp only [faceComplex_space]
  apply Set.Subset.antisymm
  · exact iUnion_subset fun i => K.convexHull_subset_space (hf i)
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨i, hi⟩ := hcover s hs
    exact mem_iUnion.mpr ⟨i, convexHull_mono (coe_subset.mpr hi) hxs⟩

private theorem solve_zero {m : ℕ} {K : Complex m} (hK : IsPLManifold 0 K) :
    ∃ (L : Complex m) (k : ℕ) (pieces : Fin k → Complex m),
      IsSubdivision L K ∧ (∀ i, pieces i ≤ L) ∧
      (⋃ i, (pieces i).space) = K.space ∧
      (∀ i, ∃ P ≤ L, P.space = (⋃ j : {j : Fin k // j < i}, (pieces j.val).space) ∧
        MeetsNicely 0 P (pieces i)) ∧
      ∀ i, ∃ s ∈ K.faces, (pieces i).space ⊆ convexHull ℝ (s : Set (Coord m)) := by
  classical
  obtain ⟨k, f, hf, hface, hcover⟩ := faces_enum hK
  let Q := fun i => faceComplex K (f i) (hface i).1
  have hQ : ∀ i, Q i ≤ K := fun i => faceComplex_le (hface i).1
  refine ⟨K, k, Q, ⟨hK.1, rfl, fun s hs => ⟨s, hs, Set.Subset.rfl⟩⟩,
    hQ, union_facet_spaces (fun i => (hface i).1) hcover, ?_, ?_⟩
  · intro i
    let H := fun j : {j : Fin k // j < i} => hQ j.val
    let P := unionWithin K (fun j : {j : Fin k // j < i} => Q j.val) H
    have hP : P ≤ K := unionWithin_le H
    have hdis : P ⊓ Q i = ⊥ := by
      apply SimplicialComplex.ext
      apply Set.eq_empty_of_forall_notMem
      intro s hs
      change s ∈ P.faces ∧ s ∈ (Q i).faces at hs
      obtain ⟨j, hj⟩ := mem_iUnion.mp hs.1
      have eqface : ∀ l, s ∈ (Q l).faces → s = f l := by
        intro l hl
        change s.Nonempty ∧ s ⊆ f l at hl
        refine Finset.eq_of_subset_of_card_le hl.2 ?_
        have := card_pos.mpr hl.1
        rw [(hface l).2]
        omega
      exact j.property.ne (hf ((eqface _ hj).symm.trans (eqface _ hs.2)))
    refine ⟨P, hP, space_unionWithin H, manifold_zero_subcomplex hK hP,
      manifold_zero_subcomplex hK (hQ i), ?_, ?_⟩
    · rw [hdis, SimplicialComplex.space_bot]
      exact Set.empty_subset _
    · rw [if_pos rfl, hdis, SimplicialComplex.space_bot]
  · intro i
    exact ⟨f i, (hface i).1, (faceComplex_space (hface i).1).subset⟩


private def discreteComplex {m : ℕ} (A : Set (Coord m)) : Complex m where
  faces := (fun x => ({x} : Finset _)) '' A
  indep := by
    rintro _ ⟨x, hx, rfl⟩
    classical
    apply affineIndependent_of_subsingleton
  isRelLowerSet_faces := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨Finset.singleton_nonempty _, fun t ht hne => ?_⟩
    obtain ⟨y, hy⟩ := hne
    have h : y = x := Finset.mem_singleton.mp (ht hy)
    exact ⟨x, hx, (Finset.Subset.antisymm ht (Finset.singleton_subset_iff.mpr (h ▸ hy))).symm⟩
  inter_subset_convexHull := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    classical
    simpa only [Finset.coe_singleton, convexHull_singleton, coe_inter] using
      (subset_convexHull ℝ ({x} ∩ {y} : Set (Coord m)))

private theorem discrete_vertices {m : ℕ} (A : Set (Coord m)) :
    (discreteComplex A).vertices = A := by
  ext x
  simp [SimplicialComplex.mem_vertices, discreteComplex]

private theorem discrete_space {m : ℕ} (A : Set (Coord m)) :
    (discreteComplex A).space = A := by
  ext x
  simp only [mem_space_iff, discreteComplex, mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
    simpa using (show x = y by simpa using hxy) ▸ hy
  · exact fun hx => ⟨{x}, ⟨x, hx, rfl⟩, by simp⟩

private theorem discrete_map_mem {m : ℕ} {A : Set (Coord m)} {ι : Type*}
    (e : ι ↪ Coord m) (he : ∀ i, e i ∈ A) (s : Finset ι) :
    s.map e ∈ (discreteComplex A).faces ↔ s.card = 1 := by
  constructor
  · rintro ⟨x, hx, heq⟩
    rw [← Finset.card_map e, ← heq, Finset.card_singleton]
  · intro hs
    obtain ⟨i, rfl⟩ := card_eq_one.mp hs
    exact ⟨e i, he i, (Finset.map_singleton _ _).symm⟩

private theorem plHomeomorphic_of_encard {m p : ℕ} {A : Set (Coord m)}
    {B : Set (Coord p)} (hA : A.Finite) (heq : A.encard = B.encard) :
    PLHomeomorphic A B := by
  classical
  have hB : B.Finite := by
    apply encard_ne_top_iff.mp
    rw [← heq]
    exact encard_ne_top_iff.mpr hA
  letI := hA.fintype
  letI := hB.fintype
  have hcard : Fintype.card A = Fintype.card B := by
    simpa only [Set.encard, ENat.card_eq_coe_fintype_card, Nat.cast_inj] using heq
  let e := (Equiv.setCongr (discrete_vertices A)).trans
    ((Fintype.equivOfCardEq hcard).trans (Equiv.setCongr (discrete_vertices B).symm))
  refine ⟨discreteComplex A, discreteComplex B, hA.image _, hB.image _,
    discrete_space A, discrete_space B, e, fun s => ?_⟩
  exact (discrete_map_mem _ (fun i => (Equiv.setCongr (discrete_vertices A) i).property) s).trans
    (discrete_map_mem _ (fun i => (Equiv.setCongr (discrete_vertices B) (e i)).property) s).symm

private theorem vertices_eq_space_of_finite {m : ℕ} {K : Complex m}
    (h : K.space.Finite) : K.vertices = K.space := by
  refine Set.Subset.antisymm K.vertices_subset_space ?_
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  have hfin := h.subset (K.convexHull_subset_space hs)
  have hss : (convexHull ℝ (s : Set (Coord m))).Subsingleton := by
    by_contra hss
    exact ((convex_convexHull ℝ _).isPreconnected.infinite_of_nontrivial
      (Set.not_subsingleton_iff.mp hss)) hfin
  obtain ⟨y, hy⟩ := K.nonempty_of_mem_faces hs
  have hyv : y ∈ K.vertices := SimplicialComplex.mem_vertices.mpr
    (K.down_closed hs (Finset.singleton_subset_iff.mpr hy) (Finset.singleton_nonempty _))
  exact (hss (subset_convexHull ℝ _ hy) hxs) ▸ hyv

private theorem encard_plHomeomorphic {m p : ℕ} {A : Set (Coord m)}
    {B : Set (Coord p)} (h : PLHomeomorphic A B)
    (hA : A.Finite) (hB : B.Finite) : A.encard = B.encard := by
  obtain ⟨K, L, _, _, rfl, rfl, e, _⟩ := h
  rw [← vertices_eq_space_of_finite hA, ← vertices_eq_space_of_finite hB]
  exact Set.encard_congr e

private theorem boundary_one : simplexBoundary 1 = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨hx, j, hj⟩
  rw [stdSimplex_unique, Set.mem_singleton_iff] at hx
  subst x
  norm_num at hj

private theorem boundary_two : simplexBoundary 2 =
    {Pi.single (0 : Fin 2) (1 : ℝ), Pi.single (1 : Fin 2) (1 : ℝ)} := by
  ext x
  constructor
  · rintro ⟨hx, j, hj⟩
    have hsum : x 0 + x 1 = 1 := by
      have := hx.2
      rwa [Fin.sum_univ_two] at this
    fin_cases j
    · have h0 : x 0 = 0 := hj
      have h1 : x 1 = 1 := by linarith
      right
      funext i
      fin_cases i <;> simp_all
    · have h1 : x 1 = 0 := hj
      have h0 : x 0 = 1 := by linarith
      left
      funext i
      fin_cases i <;> simp_all
  · rintro (rfl | rfl)
    · exact ⟨single_mem_stdSimplex ℝ 0, 1, by simp⟩
    · exact ⟨single_mem_stdSimplex ℝ 1, 0, by simp⟩

private theorem boundary_two_encard : (simplexBoundary 2).encard = 2 := by
  rw [boundary_two]
  refine Set.encard_pair ?_
  intro h
  have h0 := congrFun h (0 : Fin 2)
  simp at h0

private theorem linkSpace_mono {m : ℕ} {P K : Complex m} (hPK : P ≤ K)
    (s : Finset (Coord m)) : linkSpace P s ⊆ linkSpace K s := by
  classical
  intro x hx
  unfold linkSpace at hx ⊢
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨t, ⟨hPK ht.1, ht.2.1, hPK ht.2.2⟩, hxt⟩

private theorem linkSpace_vertex {m : ℕ} {K : Complex m}
    (hd : ∀ s ∈ K.faces, s.card ≤ 2) (v : Coord m) :
    linkSpace K {v} = {w | w ≠ v ∧ ({v, w} : Finset _) ∈ K.faces} := by
  classical
  ext x
  unfold linkSpace
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
    have htotal := hd _ ht.2.2
    rw [card_union_of_disjoint ht.2.1, Finset.card_singleton] at htotal
    have hpos := card_pos.mpr (K.nonempty_of_mem_faces ht.1)
    obtain ⟨w, rfl⟩ := card_eq_one.mp (show t.card = 1 by omega)
    have hxw : x = w := by simpa using hxt
    subst x
    refine ⟨(Finset.disjoint_singleton.mp ht.2.1).symm, ?_⟩
    simpa using ht.2.2
  · rintro ⟨hxv, hx⟩
    have ht := K.down_closed hx (Finset.singleton_subset_iff.mpr (by simp : x ∈ {v, x}))
      (Finset.singleton_nonempty x)
    exact mem_iUnion₂.mpr
      ⟨{x}, ⟨ht, Finset.disjoint_singleton.mpr hxv.symm, by simpa using hx⟩, by simp⟩

private theorem linkSpace_vertex_finite {m : ℕ} {K : Complex m}
    (hK : K.faces.Finite) (hd : ∀ s ∈ K.faces, s.card ≤ 2) (v : Coord m) :
    (linkSpace K {v}).Finite := by
  rw [linkSpace_vertex hd]
  rw [← Set.finite_image_iff (f := fun w => ({v, w} : Finset (Coord m))) (by
    intro a ha b hb hab
    change ({v, a} : Finset _) = {v, b} at hab
    have ham : a ∈ ({v, b} : Finset _) := hab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a)
    exact Finset.mem_singleton.mp ((Finset.mem_insert.mp ham).resolve_left ha.1))]
  exact hK.subset (by rintro _ ⟨w, hw, rfl⟩; exact hw.2)

private theorem pure_card_le {m n : ℕ} {K : Complex m} (h : IsPLManifold n K)
    {s : Finset (Coord m)} (hs : s ∈ K.faces) : s.card ≤ n+1 := by
  obtain ⟨t, ht, hst, he⟩ := (h.2 s hs).1
  exact he ▸ Finset.card_le_card hst

private theorem linkSpace_vertex_encard_le_two {m : ℕ} {K : Complex m} (hK : IsPLManifold 1 K)
    {v : Coord m} (hv : {v} ∈ K.faces) : (linkSpace K {v}).encard ≤ 2 := by
  have hfin := linkSpace_vertex_finite hK.1 (fun _ => pure_card_le hK) v
  rcases (hK.2 {v} hv).2 with hb | hb
  · have hpl : PLHomeomorphic (linkSpace K {v}) (stdSimplex ℝ (Fin 1)) := hb.2
    have heq := encard_plHomeomorphic hpl hfin (by rw [stdSimplex_unique]; exact finite_singleton _)
    rw [stdSimplex_unique, encard_singleton] at heq
    rw [heq]
    norm_num
  · have hpl : PLHomeomorphic (linkSpace K {v}) (simplexBoundary 2) := hb
    rw [encard_plHomeomorphic hpl hfin (by rw [boundary_two]; exact (finite_singleton _).insert _),
      boundary_two_encard]

private theorem ballLink_of_encard_one {m : ℕ} {K : Complex m}
    {v : Coord m} (h : (linkSpace K {v}).encard = 1) : HasBallLink 1 K {v} := by
  refine ⟨by simp, ?_⟩
  change PLHomeomorphic _ (stdSimplex ℝ (Fin 1))
  apply plHomeomorphic_of_encard (finite_of_encard_eq_coe (k := 1) h)
  rw [stdSimplex_unique, encard_singleton, h]

private theorem manifold_of_discrete_faces {m : ℕ} {K : Complex m} (hK : K.faces.Finite)
    (hd : ∀ s ∈ K.faces, s.card = 1) : IsPLManifold 0 K := by
  classical
  refine ⟨hK, fun s hs => ⟨⟨s, hs, Finset.Subset.refl _, hd s hs⟩, Or.inr ?_⟩⟩
  rw [linkSpace_empty_of_maximal (fun t ht hst =>
    (Finset.eq_of_subset_of_card_le hst (by rw [hd _ ht, hd _ hs])).ge)]
  have hsub : 0 + 2 - s.card = 1 := by rw [hd _ hs]
  rw [hsub, boundary_one]
  exact plHomeomorphic_of_encard finite_empty (by simp)


private theorem linkSpace_vertex_nonempty {m : ℕ} {P : Complex m}
    (hd : ∀ s ∈ P.faces, s.card ≤ 2) {v : Coord m}
    (hv : ∃ t ∈ P.faces, {v} ⊆ t ∧ t.card = 2) :
    (linkSpace P {v}).Nonempty := by
  classical
  obtain ⟨t, ht, hvt, ht₂⟩ := hv
  rw [linkSpace_vertex hd]
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp ht₂
  rcases (show v = a ∨ v = b by simpa using hvt) with rfl | rfl
  · exact ⟨b, hab.symm, ht⟩
  · exact ⟨a, hab, by simpa [Finset.pair_comm] using ht⟩

private theorem manifold_one_subcomplex {m : ℕ} {K P : Complex m}
    (hK : IsPLManifold 1 K) (hP : P ≤ K)
    (hpure : ∀ s ∈ P.faces, ∃ t ∈ P.faces, s ⊆ t ∧ t.card = 2) : IsPLManifold 1 P := by
  classical
  refine ⟨hK.1.subset hP, fun s hs => ⟨hpure s hs, ?_⟩⟩
  have hcard := pure_card_le hK (hP hs)
  have hpos := card_pos.mpr (P.nonempty_of_mem_faces hs)
  rcases (show s.card = 1 ∨ s.card = 2 by omega) with h | h
  · obtain ⟨v, rfl⟩ := card_eq_one.mp h
    have hd : ∀ s ∈ P.faces, s.card ≤ 2 := fun _ hs => pure_card_le hK (hP hs)
    have hnonempty := linkSpace_vertex_nonempty hd (hpure _ hs)
    have hlo := one_le_encard_iff_nonempty.mpr hnonempty
    have hhi := (encard_le_encard (linkSpace_mono hP {v})).trans
      (linkSpace_vertex_encard_le_two hK (hP hs))
    rcases (show (linkSpace P {v}).encard = 1 ∨ (linkSpace P {v}).encard = 2 by
      have hsucc : (Order.succ 1 : ℕ∞) = 2 := by norm_num [Order.succ_eq_add_one]
      rw [← hsucc] at hhi
      rcases Order.le_succ_iff_eq_or_le.mp hhi with heq | hle
      · exact Or.inr (heq.trans hsucc)
      · exact Or.inl (le_antisymm hle hlo)) with h₁ | h₂
    · exact Or.inl (ballLink_of_encard_one h₁)
    · right
      simp only [Finset.card_singleton, Nat.reduceAdd, Nat.reduceSub]
      exact plHomeomorphic_of_encard (finite_of_encard_eq_coe (k := 2) h₂)
        (h₂.trans boundary_two_encard.symm)
  · have hmax : ∀ t ∈ P.faces, s ⊆ t → t ⊆ s := fun t ht hst =>
      (Finset.eq_of_subset_of_card_le hst (h ▸ pure_card_le hK (hP ht))).ge
    right
    rw [linkSpace_empty_of_maximal hmax, h]
    change PLHomeomorphic (∅ : Set (Coord m)) (simplexBoundary 1)
    rw [boundary_one]
    exact plHomeomorphic_of_encard finite_empty (by simp)

private theorem nice_one_of_no_shared_edge {m : ℕ} {K P Q : Complex m}
    (hK : IsPLManifold 1 K) (hP : P ≤ K) (hQ : Q ≤ K)
    (hpure : ∀ s ∈ P.faces, ∃ t ∈ P.faces, s ⊆ t ∧ t.card = 2)
    (hqPure : ∀ s ∈ Q.faces, ∃ t ∈ Q.faces, s ⊆ t ∧ t.card = 2)
    (hdis : ∀ s ∈ (P ⊓ Q).faces, s.card < 2) : MeetsNicely 1 P Q := by
  classical
  have hcard : ∀ s ∈ (P ⊓ Q).faces, s.card = 1 := fun s hs => by
    have hpos := card_pos.mpr ((P ⊓ Q).nonempty_of_mem_faces hs)
    have hlt := hdis s hs
    omega
  have hboundary : ∀ s ∈ (P ⊓ Q).faces, HasBallLink 1 P s ∧ HasBallLink 1 Q s := by
    intro s hs
    obtain ⟨v, rfl⟩ := card_eq_one.mp (hcard s hs)
    change {v} ∈ P.faces ∧ {v} ∈ Q.faces at hs
    have hpDim : ∀ t ∈ P.faces, t.card ≤ 2 := fun _ ht => pure_card_le hK (hP ht)
    have hqDim : ∀ t ∈ Q.faces, t.card ≤ 2 := fun _ ht => pure_card_le hK (hQ ht)
    have hdisLinks : Disjoint (linkSpace P {v}) (linkSpace Q {v}) := by
      rw [linkSpace_vertex hpDim, linkSpace_vertex hqDim]
      refine Set.disjoint_left.mpr fun w hwP hwQ => ?_
      have hmem : ({v, w} : Finset _) ∈ (P ⊓ Q).faces := ⟨hwP.2, hwQ.2⟩
      exact (hdis _ hmem).not_ge (by simp [Finset.card_pair, hwP.1.symm])
    have hu : (linkSpace P {v}).encard + (linkSpace Q {v}).encard ≤ 2 := by
      rw [← Set.encard_union_eq hdisLinks]
      exact (encard_le_encard (Set.union_subset (linkSpace_mono hP _) (linkSpace_mono hQ _))).trans
        (linkSpace_vertex_encard_le_two hK (hP hs.1))
    have hpLo := one_le_encard_iff_nonempty.mpr
      (linkSpace_vertex_nonempty hpDim (hpure _ hs.1))
    have hqLo := one_le_encard_iff_nonempty.mpr
      (linkSpace_vertex_nonempty hqDim (hqPure _ hs.2))
    have hone (a b : ℕ∞) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ 2) : a = 1 := by
      refine le_antisymm ((ENat.add_le_add_iff_right ENat.one_ne_top).mp ?_) ha
      exact (add_le_add (le_refl a) hb).trans (by norm_num; exact hab)
    exact ⟨ballLink_of_encard_one (hone _ _ hpLo hqLo hu),
      ballLink_of_encard_one (hone _ _ hqLo hpLo (by simpa [add_comm] using hu))⟩
  refine ⟨manifold_one_subcomplex hK hP hpure, manifold_one_subcomplex hK hQ hqPure, ?_, ?_⟩
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨hBP, hBQ⟩ := hboundary s hs
    change s ∈ P.faces ∧ s ∈ Q.faces at hs
    exact ⟨mem_iUnion₂.mpr ⟨s, ⟨hs.1, hBP⟩, hxs⟩, mem_iUnion₂.mpr ⟨s, ⟨hs.2, hBQ⟩, hxs⟩⟩
  · exact manifold_of_discrete_faces (hK.1.subset (le_trans inf_le_left hP)) hcard

private theorem solve_one {m : ℕ} {K : Complex m} (hK : IsPLManifold 1 K) :
    ∃ (L : Complex m) (k : ℕ) (pieces : Fin k → Complex m),
      IsSubdivision L K ∧ (∀ i, pieces i ≤ L) ∧
      (⋃ i, (pieces i).space) = K.space ∧
      (∀ i, ∃ P ≤ L, P.space = (⋃ j : {j : Fin k // j < i}, (pieces j.val).space) ∧
        MeetsNicely 1 P (pieces i)) ∧
      ∀ i, ∃ s ∈ K.faces, (pieces i).space ⊆ convexHull ℝ (s : Set (Coord m)) := by
  classical
  obtain ⟨k, f, hf, hface, hcover⟩ := faces_enum hK
  let Q := fun i => faceComplex K (f i) (hface i).1
  have hQ : ∀ i, Q i ≤ K := fun i => faceComplex_le (hface i).1
  have hqPure : ∀ i, ∀ s ∈ (Q i).faces, ∃ t ∈ (Q i).faces, s ⊆ t ∧ t.card = 2 :=
    fun i s hs => ⟨f i, ⟨K.nonempty_of_mem_faces (hface i).1, Finset.Subset.refl _⟩, hs.2, (hface i).2⟩
  refine ⟨K, k, Q, ⟨hK.1, rfl, fun s hs => ⟨s, hs, Set.Subset.rfl⟩⟩,
    hQ, union_facet_spaces (fun i => (hface i).1) hcover, ?_, ?_⟩
  · intro i
    let H := fun j : {j : Fin k // j < i} => hQ j.val
    let P := unionWithin K (fun j : {j : Fin k // j < i} => Q j.val) H
    have hP : P ≤ K := unionWithin_le H
    refine ⟨P, hP, space_unionWithin H, nice_one_of_no_shared_edge hK hP (hQ i) ?_ (hqPure i) ?_⟩
    · intro s hs
      obtain ⟨j, hj⟩ := mem_iUnion.mp hs
      obtain ⟨t, ht, hst, hcard⟩ := hqPure j s hj
      exact ⟨t, mem_iUnion.mpr ⟨j, ht⟩, hst, hcard⟩
    · intro s hs
      change s ∈ P.faces ∧ s ∈ (Q i).faces at hs
      obtain ⟨j, hj⟩ := mem_iUnion.mp hs.1
      have hsub : s ⊆ f i := hs.2.2
      have hle := Finset.card_le_card hsub
      rw [(hface i).2] at hle
      refine lt_of_le_of_ne hle fun h => j.property.ne (hf ?_)
      have hsi : s = f i := Finset.eq_of_subset_of_card_le hsub (by rw [(hface i).2, h])
      have hsj : s = f j := Finset.eq_of_subset_of_card_le hj.2 (by rw [(hface j).2, h])
      exact hsj.symm.trans hsi
  · intro i
    exact ⟨f i, (hface i).1, (faceComplex_space (hface i).1).subset⟩


private theorem space_inf_eq {m : ℕ} {L P Q : Complex m} (hP : P ≤ L) (hQ : Q ≤ L) :
    (P ⊓ Q).space = P.space ∩ Q.space := by
  classical
  ext x
  simp only [mem_space_iff, mem_inter_iff]
  constructor
  · rintro ⟨s, hs, hxs⟩
    change s ∈ P.faces ∧ s ∈ Q.faces at hs
    exact ⟨⟨s, hs.1, hxs⟩, ⟨s, hs.2, hxs⟩⟩
  · rintro ⟨⟨s, hs, hxs⟩, ⟨t, ht, hxt⟩⟩
    have hx := L.inter_subset_convexHull (hP hs) (hQ ht) ⟨hxs, hxt⟩
    rw [← coe_inter] at hx
    have hn : (s ∩ t).Nonempty := by
      exact Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hx⟩)
    exact ⟨s ∩ t, ⟨P.down_closed hs Finset.inter_subset_left hn,
      Q.down_closed ht Finset.inter_subset_right hn⟩, hx⟩

open scoped Classical in
private def linkComplex {m : ℕ} (K : Complex m) (s : Finset (Coord m)) :
    Complex m where
  faces := {t ∈ K.faces | Disjoint s t ∧ s ∪ t ∈ K.faces}
  indep := fun ht => K.indep ht.1
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨K.nonempty_of_mem_faces ht.1, fun u hut hne => ⟨K.down_closed ht.1 hut hne, ?_, ?_⟩⟩
    · exact ht.2.1.mono_right hut
    · exact K.down_closed ht.2.2 (Finset.union_subset_union_right hut)
        (hne.mono Finset.subset_union_right)
  inter_subset_convexHull := fun ht hu => K.inter_subset_convexHull ht.1 hu.1

private theorem space_linkComplex {m : ℕ} (K : Complex m) (s : Finset (Coord m)) :
    (linkComplex K s).space = linkSpace K s := rfl

private structure Barycentric {m : ℕ} (s : Finset (Coord m))
    (x : Coord m) (w : Coord m → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ w v
  zero_off : ∀ v ∉ s, w v = 0
  mass : ∑ v ∈ s, w v = 1
  point : ∑ v ∈ s, w v • v = x

private theorem barycentric_exists {m : ℕ} {s : Finset (Coord m)}
    {x : Coord m} (hx : x ∈ convexHull ℝ (s : Set (Coord m))) :
    ∃ w, Barycentric s x w := by
  classical
  obtain ⟨w, hw, hsum, hpoint⟩ := Finset.mem_convexHull'.mp hx
  let w' := fun v => if v ∈ s then w v else 0
  have hagree : ∀ v ∈ s, w' v = w v := fun v hv => if_pos hv
  refine ⟨w', fun v => ?_, fun v hv => if_neg hv, ?_, ?_⟩
  · by_cases hv : v ∈ s
    · simpa [w', hv] using hw v hv
    · simp [w', hv]
  · rw [sum_congr rfl hagree, hsum]
  · rw [sum_congr rfl fun v hv => by rw [hagree v hv], hpoint]

private theorem Barycentric.mem_convexHull {m : ℕ} {s : Finset (Coord m)}
    {x : Coord m} {w : Coord m → ℝ} (hw : Barycentric s x w) :
    x ∈ convexHull ℝ (s : Set (Coord m)) :=
  Finset.mem_convexHull'.mpr ⟨w, fun v _ => hw.nonneg v, hw.mass, hw.point⟩

private theorem Barycentric.mono {m : ℕ} {s t : Finset (Coord m)}
    {x : Coord m} {w : Coord m → ℝ} (hw : Barycentric s x w)
    (hst : s ⊆ t) : Barycentric t x w := by
  refine ⟨hw.nonneg, fun v hv => hw.zero_off v (fun hs => hv (hst hs)), ?_, ?_⟩
  · rw [← sum_subset hst (fun v _ hv => hw.zero_off v hv)]
    exact hw.mass
  · rw [← sum_subset hst (fun v _ hv => by simp [hw.zero_off v hv])]
    exact hw.point

private theorem barycentric_weights_eq {m : ℕ} {K : Complex m}
    {s t : Finset (Coord m)} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    {x : Coord m} {w w' : Coord m → ℝ}
    (hw : Barycentric s x w) (hw' : Barycentric t x w') : w = w' := by
  classical
  have hx := K.inter_subset_convexHull hs ht ⟨hw.mem_convexHull, hw'.mem_convexHull⟩
  rw [← coe_inter] at hx
  obtain ⟨u, hu⟩ := barycentric_exists hx
  have unique {r : Finset (Coord m)} (hr : r ∈ K.faces)
      {a b : Coord m → ℝ} (ha : Barycentric r x a) (hb : Barycentric r x b) :
      a = b := by
    funext v
    by_cases hv : v ∈ r
    · exact (K.indep hr).eq_of_sum_eq_sum_subtype
        (ha.mass.trans hb.mass.symm) (ha.point.trans hb.point.symm) v hv
    · rw [ha.zero_off v hv, hb.zero_off v hv]
  exact (unique hs hw (hu.mono Finset.inter_subset_left)).trans
    (unique ht hw' (hu.mono Finset.inter_subset_right)).symm

private def FitsThreshold {m : ℕ} (ε : ℝ) (s : Finset (Coord m))
    (w : Coord m → ℝ) : Prop :=
  (∀ v ∈ s, ε ≤ w v) ∧ ∀ v ∉ s, w v ≤ ε

private def thresholdBlock {m : ℕ} (K : Complex m) (ε : ℝ)
    (s : Finset (Coord m)) : Set (Coord m) :=
  {x | ∃ t ∈ K.faces, ∃ w, Barycentric t x w ∧ FitsThreshold ε s w}

private theorem exists_weight_gt_threshold {m : ℕ} {ε : ℝ}
    {t : Finset (Coord m)} {x : Coord m}
    {w : Coord m → ℝ} (hw : Barycentric t x w) (hε : (t.card : ℝ) * ε < 1) :
    ∃ a ∈ t, ε < w a := by
  by_contra! hle
  have hsum : ∑ v ∈ t, w v ≤ ∑ _v ∈ t, ε := sum_le_sum hle
  rw [hw.mass, sum_const, nsmul_eq_mul] at hsum
  exact hε.not_ge hsum

private theorem thresholdBlocks_cover {m n : ℕ} {K : Complex m} (hK : IsPLManifold n K)
    {ε : ℝ} (hε : 0 < ε) (hsmall : (n + 1 : ℝ) * ε < 1) :
    (⋃ s ∈ K.faces, thresholdBlock K ε s) = K.space := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, t, ht, w, hw, _⟩ := mem_iUnion₂.mp hx
    exact mem_space_iff.mpr ⟨t, ht, hw.mem_convexHull⟩
  · intro hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    obtain ⟨w, hw⟩ := barycentric_exists hxt
    have hcard : (t.card : ℝ) ≤ n + 1 := by exact_mod_cast (pure_card_le hK ht)
    have hsmall' := (mul_le_mul_of_nonneg_right hcard hε.le).trans_lt hsmall
    obtain ⟨v, hvt, hv⟩ := exists_weight_gt_threshold hw hsmall'
    let s := t.filter (fun v => ε < w v)
    have hs : s ∈ K.faces := K.down_closed ht (Finset.filter_subset _ _)
      ⟨v, mem_filter.mpr ⟨hvt, hv⟩⟩
    refine mem_iUnion₂.mpr ⟨s, hs, t, ht, w, hw, ?_, ?_⟩
    · exact fun a ha => (mem_filter.mp ha).2.le
    · intro a ha
      by_cases hat : a ∈ t
      · exact le_of_not_gt fun h => ha (mem_filter.mpr ⟨hat, h⟩)
      · rw [hw.zero_off a hat]
        exact hε.le

private theorem thresholdBlock_attachment {m n : ℕ} {K : Complex m} (hK : IsPLManifold n K)
    {ε : ℝ} (hε : 0 < ε) (hsmall : (n + 1 : ℝ) * ε < 1)
    {s : Finset (Coord m)} (hs : s ∈ K.faces)
    (U : Set (Finset (Coord m)))
    (hEarlier : ∀ r ∈ U, ¬ s ⊆ r)
    (hSubfaces : ∀ r ∈ K.faces, r ⊂ s → r ∈ U) :
    thresholdBlock K ε s ∩ (⋃ r ∈ U, thresholdBlock K ε r) =
      {x | ∃ t ∈ K.faces, ∃ w, Barycentric t x w ∧ FitsThreshold ε s w ∧ ∃ v ∈ s, w v = ε} := by
  classical
  ext x
  constructor
  · rintro ⟨⟨t, ht, w, hw, hfit⟩, hx⟩
    obtain ⟨r, hr, u, hu, w', hw', hfit'⟩ := mem_iUnion₂.mp hx
    obtain ⟨v, hvs, hvr⟩ := Finset.not_subset.mp (hEarlier r hr)
    have heq := barycentric_weights_eq ht hu hw hw'
    exact ⟨t, ht, w, hw, hfit, v, hvs,
      le_antisymm (heq.symm ▸ hfit'.2 v hvr) (hfit.1 v hvs)⟩
  · rintro ⟨t, ht, w, hw, hfit, v, hvs, hv⟩
    refine ⟨⟨t, ht, w, hw, hfit⟩, ?_⟩
    have hcard : (t.card : ℝ) ≤ n + 1 := by exact_mod_cast (pure_card_le hK ht)
    have hsmall' := (mul_le_mul_of_nonneg_right hcard hε.le).trans_lt hsmall
    obtain ⟨a, _, ha⟩ := exists_weight_gt_threshold hw hsmall'
    have has : a ∈ s := by
      by_contra h
      exact ha.not_ge (hfit.2 a h)
    have hav : a ≠ v := fun h => ha.ne (by simpa only [h] using hv.symm)
    have hr : s.erase v ∈ K.faces := K.down_closed hs (erase_subset _ _)
      ⟨a, mem_erase.mpr ⟨hav, has⟩⟩
    refine mem_iUnion₂.mpr ⟨s.erase v, hSubfaces _ hr (Finset.erase_ssubset hvs),
      t, ht, w, hw, ?_, ?_⟩
    · exact fun b hb => hfit.1 b (Finset.mem_of_mem_erase hb)
    · intro b hb
      by_cases hbv : b = v
      · rw [hbv, hv]
      · exact hfit.2 b (fun hbs => hb (mem_erase.mpr ⟨hbv, hbs⟩))

private theorem Barycentric.restrict {m : ℕ} {s t : Finset (Coord m)}
    {x : Coord m} {w : Coord m → ℝ} (hw : Barycentric t x w)
    (hst : s ⊆ t) (hzero : ∀ v ∉ s, w v = 0) : Barycentric s x w := by
  refine ⟨hw.nonneg, hzero, ?_, ?_⟩
  · rw [sum_subset hst (fun v _ hv => hzero v hv)]
    exact hw.mass
  · rw [sum_subset hst (fun v _ hv => by simp [hzero v hv])]
    exact hw.point

private theorem Barycentric.replace_face {m : ℕ} {s t : Finset (Coord m)}
    {x : Coord m} {w : Coord m → ℝ} (hw : Barycentric t x w)
    (hzero : ∀ v ∉ s, w v = 0) : Barycentric s x w := by
  classical
  exact (hw.restrict Finset.inter_subset_left
    (fun v hv => by
      by_cases ht : v ∈ t
      · exact hzero v (fun hs => hv (Finset.mem_inter.mpr ⟨ht, hs⟩))
      · exact hw.zero_off v ht)).mono Finset.inter_subset_right

private theorem FitsThreshold.subset {m : ℕ} {s t : Finset (Coord m)}
    {ε : ℝ} (hε : 0 < ε) {x : Coord m} {w : Coord m → ℝ}
    (hw : Barycentric t x w) (hfit : FitsThreshold ε s w) : s ⊆ t := by
  intro v hv
  by_contra hvt
  exact hε.not_ge ((hfit.1 v hv).trans_eq (hw.zero_off v hvt))

private def transverseMass {m : ℕ} (s : Finset (Coord m))
    (w : Coord m → ℝ) : ℝ :=
  1 - ∑ v ∈ s, w v

private def transverseVector {m : ℕ} (s : Finset (Coord m))
    (x : Coord m) (w : Coord m → ℝ) : Coord m :=
  x - ∑ v ∈ s, w v • v

open scoped Classical in
private theorem transverseMass_eq {m : ℕ} {s t : Finset (Coord m)}
    {x : Coord m} {w : Coord m → ℝ} (hw : Barycentric t x w)
    (hst : s ⊆ t) : transverseMass s w = ∑ v ∈ t \ s, w v := by
  rw [transverseMass, ← hw.mass, ← sum_sdiff hst]
  exact add_sub_cancel_right _ _

open scoped Classical in
private theorem transverseVector_eq {m : ℕ} {s t : Finset (Coord m)}
    {x : Coord m} {w : Coord m → ℝ} (hw : Barycentric t x w)
    (hst : s ⊆ t) : transverseVector s x w = ∑ v ∈ t \ s, w v • v := by
  rw [transverseVector, ← hw.point, ← sum_sdiff hst]
  exact add_sub_cancel_right _ _

open scoped Classical in
private theorem transverse_zero_weights {m : ℕ} {s t : Finset (Coord m)}
    {x : Coord m} {w : Coord m → ℝ} (hw : Barycentric t x w)
    (hst : s ⊆ t) (hzero : transverseMass s w = 0) : ∀ v ∉ s, w v = 0 := by
  rw [transverseMass_eq hw hst] at hzero
  intro v hv
  by_cases hvt : v ∈ t
  · exact (sum_eq_zero_iff_of_nonneg (fun a _ => hw.nonneg a)).mp hzero
      v (Finset.mem_sdiff.mpr ⟨hvt, hv⟩)
  · exact hw.zero_off v hvt

open scoped Classical in
private theorem transverse_direction_weights {m : ℕ} {K : Complex m}
    {s t : Finset (Coord m)} {x : Coord m}
    {w : Coord m → ℝ} (hw : Barycentric t x w) (hst : s ⊆ t)
    (ht : t ∈ K.faces) (hzero : transverseMass s w ≠ 0) :
    t \ s ∈ (linkComplex K s).faces ∧
      Barycentric (t \ s) ((transverseMass s w)⁻¹ • transverseVector s x w)
        (fun v => if v ∈ s then 0 else w v / transverseMass s w) := by
  have hm : 0 ≤ transverseMass s w := by
    rw [transverseMass_eq hw hst]
    exact sum_nonneg fun v _ => hw.nonneg v
  have hne : (t \ s).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    apply hzero
    simp [transverseMass_eq hw hst, hn]
  refine ⟨⟨K.down_closed ht Finset.sdiff_subset hne, ?_, ?_⟩, ?_⟩
  · exact Finset.disjoint_left.mpr fun v hv hvs => (Finset.mem_sdiff.mp hvs).2 hv
  · rwa [Finset.union_sdiff_of_subset hst]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    split
    · exact le_rfl
    · exact div_nonneg (hw.nonneg v) hm
  · intro v hv
    split
    · rfl
    · rename_i hvs
      rw [hw.zero_off v (fun hvt => hv (Finset.mem_sdiff.mpr ⟨hvt, hvs⟩)), zero_div]
  · rw [sum_congr rfl
      (fun v hv => if_neg (Finset.mem_sdiff.mp hv).2), ← sum_div,
      ← transverseMass_eq hw hst, div_self hzero]
  · rw [transverseVector_eq hw hst, smul_sum]
    apply sum_congr rfl
    intro v hv
    rw [if_neg (Finset.mem_sdiff.mp hv).2, smul_smul, div_eq_inv_mul]

private def HasTransverseDirection {m : ℕ} (s : Finset (Coord m))
    (x : Coord m) (w : Coord m → ℝ)
    (D : Set (Coord m)) : Prop :=
  transverseMass s w = 0 ∨ (transverseMass s w)⁻¹ • transverseVector s x w ∈ D

private def thresholdSector {m : ℕ} (K : Complex m) (ε : ℝ)
    (s : Finset (Coord m)) (D : Set (Coord m)) :
    Set (Coord m) :=
  {x | ∃ t ∈ K.faces, ∃ w, Barycentric t x w ∧ FitsThreshold ε s w ∧
    HasTransverseDirection s x w D}

private theorem thresholdSector_subset_block {m : ℕ} {K : Complex m} {ε : ℝ}
    {s : Finset (Coord m)} {D : Set (Coord m)} :
    thresholdSector K ε s D ⊆ thresholdBlock K ε s := by
  rintro x ⟨t, ht, w, hw, hfit, _⟩
  exact ⟨t, ht, w, hw, hfit⟩

private theorem thresholdSector_cover {m : ℕ} {K : Complex m} {ε : ℝ} (hε : 0 < ε)
    {s : Finset (Coord m)} {ι : Type*} [Nonempty ι]
    (D : ι → Set (Coord m))
    (hD : linkSpace K s ⊆ ⋃ i, D i) :
    (⋃ i, thresholdSector K ε s (D i)) = thresholdBlock K ε s := by
  classical
  apply Set.Subset.antisymm
  · exact iUnion_subset fun _ => thresholdSector_subset_block
  · rintro x ⟨t, ht, w, hw, hfit⟩
    by_cases hzero : transverseMass s w = 0
    · obtain ⟨i⟩ := ‹Nonempty ι›
      exact mem_iUnion.mpr ⟨i, t, ht, w, hw, hfit, Or.inl hzero⟩
    · obtain ⟨hl, hb⟩ := transverse_direction_weights hw (hfit.subset hε hw) ht hzero
      have hx : (transverseMass s w)⁻¹ • transverseVector s x w ∈ linkSpace K s := by
        rw [← space_linkComplex]
        exact mem_space_iff.mpr ⟨t \ s, hl, hb.mem_convexHull⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hD hx)
      exact mem_iUnion.mpr ⟨i, t, ht, w, hw, hfit, Or.inr hi⟩

open scoped Classical in
private theorem thresholdSector_subset_simplex {m : ℕ} {K : Complex m} {ε : ℝ} (hε : 0 < ε)
    {s u : Finset (Coord m)} (hu : u ∈ (linkComplex K s).faces)
    {D : Set (Coord m)}
    (hD : D ⊆ convexHull ℝ (u : Set (Coord m))) :
    thresholdSector K ε s D ⊆ convexHull ℝ ((s ∪ u : Finset _) : Set (Coord m)) := by
  classical
  rintro x ⟨t, ht, w, hw, hfit, hdir⟩
  have hst := hfit.subset hε hw
  apply Barycentric.mem_convexHull (w := w)
  refine hw.replace_face fun v hv => ?_
  have hvs : v ∉ s := fun hs => hv (Finset.mem_union_left _ hs)
  have hvu : v ∉ u := fun hu => hv (Finset.mem_union_right _ hu)
  by_cases hzero : transverseMass s w = 0
  · exact transverse_zero_weights hw hst hzero v hvs
  · obtain ⟨hl, hb⟩ := transverse_direction_weights hw hst ht hzero
    obtain ⟨q, hq⟩ := barycentric_exists (hD (hdir.resolve_left hzero))
    have hsame := barycentric_weights_eq hl.1 hu.1 hb hq
    have heq := congrFun hsame v
    rw [if_neg hvs, hq.zero_off v hvu, div_eq_zero_iff] at heq
    exact heq.resolve_right hzero

private theorem thresholdSector_inter {m : ℕ} {K : Complex m} {ε : ℝ}
    {s : Finset (Coord m)} (D E : Set (Coord m)) :
    thresholdSector K ε s D ∩ thresholdSector K ε s E =
      thresholdSector K ε s (D ∩ E) := by
  ext x
  constructor
  · rintro ⟨⟨t, ht, w, hw, hf, hd⟩, ⟨u, hu, q, hq, _, he⟩⟩
    have hsame := barycentric_weights_eq ht hu hw hq
    subst q
    refine ⟨t, ht, w, hw, hf, ?_⟩
    by_cases hzero : transverseMass s w = 0
    · exact Or.inl hzero
    · exact Or.inr ⟨hd.resolve_left hzero, he.resolve_left hzero⟩
  · rintro ⟨t, ht, w, hw, hf, hz | ⟨hd, he⟩⟩
    · exact ⟨⟨t, ht, w, hw, hf, Or.inl hz⟩, ⟨t, ht, w, hw, hf, Or.inl hz⟩⟩
    · exact ⟨⟨t, ht, w, hw, hf, Or.inr hd⟩, ⟨t, ht, w, hw, hf, Or.inr he⟩⟩

private theorem faces_enum_by_card {m : ℕ} {K : Complex m} (hK : K.faces.Finite) :
    ∃ (k : ℕ) (f : Fin k → Finset (Coord m)),
      Function.Injective f ∧ Set.range f = K.faces ∧ Monotone (fun i => (f i).card) := by
  classical
  let a := hK.toFinset.toList
  let cmp := fun (s t : Finset (Coord m)) => decide (s.card ≤ t.card)
  let l := a.mergeSort cmp
  have hp : l.Perm a := List.mergeSort_perm _ _
  have hn : l.Nodup := hp.nodup_iff.mpr (Finset.nodup_toList _)
  refine ⟨l.length, l.get, List.nodup_iff_injective_get.mp hn, ?_, ?_⟩
  · ext s
    rw [mem_range, ← List.mem_iff_get, hp.mem_iff]
    simp [a]
  · have hs : l.Pairwise (fun s t => s.card ≤ t.card) := by
      apply List.Pairwise.imp _ (List.pairwise_mergeSort (le := cmp) ?_ ?_ a)
      · intro s t h
        exact of_decide_eq_true h
      · intro s t u hst htu
        exact decide_eq_true (le_trans (of_decide_eq_true hst) (of_decide_eq_true htu))
      · intro s t
        rcases le_total s.card t.card with h | h <;> simp [cmp, h]
    intro i j hij
    rcases lt_or_eq_of_le hij with h | rfl
    · exact List.pairwise_iff_get.mp hs i j h
    · exact le_rfl

private theorem card_order_predecessors {m k : ℕ} {K : Complex m}
    {f : Fin k → Finset (Coord m)} (hf : Function.Injective f)
    (hrange : Set.range f = K.faces) (hmono : Monotone (fun i => (f i).card)) (i : Fin k) :
    (∀ r ∈ f '' Set.Iio i, ¬ f i ⊆ r) ∧
      ∀ r ∈ K.faces, r ⊂ f i → r ∈ f '' Set.Iio i := by
  constructor
  · rintro _ ⟨j, hji, rfl⟩ hsub
    have heq := Finset.eq_of_subset_of_card_le hsub (hmono (le_of_lt hji))
    exact (ne_of_lt hji) (hf heq).symm
  · intro r hr hri
    rw [← hrange] at hr
    obtain ⟨j, rfl⟩ := hr
    refine ⟨j, ?_, rfl⟩
    change j < i
    apply lt_of_not_ge
    intro hij
    exact (Finset.card_lt_card hri).not_ge (hmono hij)

private theorem thresholdSector_iUnion {m : ℕ} {K : Complex m} {ε : ℝ}
    {s : Finset (Coord m)} {ι : Type*} [Nonempty ι]
    (D : ι → Set (Coord m)) :
    (⋃ i, thresholdSector K ε s (D i)) = thresholdSector K ε s (⋃ i, D i) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, t, ht, w, hw, hf, hz | hd⟩ := mem_iUnion.mp hx
    · exact ⟨t, ht, w, hw, hf, Or.inl hz⟩
    · exact ⟨t, ht, w, hw, hf, Or.inr (mem_iUnion.mpr ⟨i, hd⟩)⟩
  · rintro ⟨t, ht, w, hw, hf, hz | hd⟩
    · obtain ⟨i⟩ := ‹Nonempty ι›
      exact mem_iUnion.mpr ⟨i, t, ht, w, hw, hf, Or.inl hz⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hd
      exact mem_iUnion.mpr ⟨i, t, ht, w, hw, hf, Or.inr hi⟩

private def thresholdWall {m : ℕ} (K : Complex m) (ε : ℝ)
    (s : Finset (Coord m)) : Set (Coord m) :=
  {x | ∃ t ∈ K.faces, ∃ w, Barycentric t x w ∧ FitsThreshold ε s w ∧ ∃ v ∈ s, w v = ε}

private theorem thresholdSector_attachment {m n : ℕ} {K : Complex m} (hK : IsPLManifold n K)
    {ε : ℝ} (hε : 0 < ε) (hsmall : (n + 1 : ℝ) * ε < 1)
    {s : Finset (Coord m)} (hs : s ∈ K.faces)
    (U : Set (Finset (Coord m)))
    (hEarlier : ∀ r ∈ U, ¬ s ⊆ r)
    (hSubfaces : ∀ r ∈ K.faces, r ⊂ s → r ∈ U)
    {ι : Type*} (D : ι → Set (Coord m)) (E : Set (Coord m)) :
    thresholdSector K ε s E ∩
        ((⋃ r ∈ U, thresholdBlock K ε r) ∪ (⋃ j, thresholdSector K ε s (D j))) =
      (thresholdSector K ε s E ∩ thresholdWall K ε s) ∪
        ⋃ j, thresholdSector K ε s (E ∩ D j) := by
  rw [Set.inter_union_distrib_left]
  congr 1
  · have he := thresholdBlock_attachment hK hε hsmall hs U hEarlier hSubfaces
    change thresholdBlock K ε s ∩ _ = thresholdWall K ε s at he
    rw [← he, ← Set.inter_assoc,
      Set.inter_eq_left.mpr (thresholdSector_subset_block (D := E))]
  · rw [Set.inter_iUnion]
    exact congrArg Set.iUnion (funext fun j => thresholdSector_inter E (D j))

private def stellarFacet {V : Type*} [DecidableEq V]
    (T : Finset V) (p a : V) : Finset V :=
  insert p (T.erase a)

private def stellarDeletedVertices {V : Type*} [DecidableEq V]
    (A D E : Finset V) (p a : V) : Finset V :=
  ((D \ A) ∪ E) ∪ if a ∈ D then {p} else ∅

private theorem stellar_attachment_vertices {V : Type*} [DecidableEq V]
    {T A D E σ : Finset V} {p a : V}
    (hbefore : a ∉ D → A ∩ D ⊆ E) (hσ : σ ⊆ stellarFacet T p a) :
    ((∃ d ∈ D, d ∉ σ ∧ (d ∈ A → p ∉ σ)) ∨ ∃ b ∈ E, b ∉ σ) ↔
      ∃ v ∈ stellarDeletedVertices A D E p a, v ∉ σ := by
  constructor
  · rintro (⟨d, hd, hdσ, hdp⟩ | ⟨b, hb, hbσ⟩)
    · by_cases hdA : d ∈ A
      · by_cases haD : a ∈ D
        · exact ⟨p, by simp [stellarDeletedVertices, haD], hdp hdA⟩
        · have hdE := hbefore haD (Finset.mem_inter.mpr ⟨hdA, hd⟩)
          exact ⟨d, by simp [stellarDeletedVertices, hdE], hdσ⟩
      · exact ⟨d, by simp [stellarDeletedVertices, hd, hdA], hdσ⟩
    · exact ⟨b, by simp [stellarDeletedVertices, hb], hbσ⟩
  · rintro ⟨v, hv, hvσ⟩
    rcases Finset.mem_union.mp hv with hv | hv
    · rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨hvD, hvA⟩ := Finset.mem_sdiff.mp hv
        exact Or.inl ⟨v, hvD, hvσ, fun h => (hvA h).elim⟩
      · exact Or.inr ⟨v, hv, hvσ⟩
    · by_cases haD : a ∈ D
      · have hvp : v = p := by simpa [haD] using hv
        have haσ : a ∉ σ := by
          intro ham
          have hh := hσ ham
          change a ∈ insert p (T.erase a) at hh
          have hap : a = p := by simpa using hh
          exact hvσ (hvp.trans hap.symm ▸ ham)
        exact Or.inl ⟨a, haD, haσ, fun _ => hvp ▸ hvσ⟩
      · simp [haD] at hv

private theorem stellar_deleted_subset {V : Type*} [DecidableEq V]
    {T A D E : Finset V} {p a : V}
    (hAT : A ⊆ T) (hDT : D ⊆ T) (ha : a ∈ A) (hE : E ⊆ A.erase a) :
    stellarDeletedVertices A D E p a ⊆ stellarFacet T p a := by
  intro v hv
  rcases Finset.mem_union.mp hv with hv | hv
  · apply Finset.mem_insert_of_mem
    apply mem_erase.mpr
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨hd, hna⟩ := Finset.mem_sdiff.mp hv
      exact ⟨fun h => hna (h.symm ▸ ha), hDT hd⟩
    · obtain ⟨hne, hmem⟩ := mem_erase.mp (hE hv)
      exact ⟨hne, hAT hmem⟩
  · by_cases haD : a ∈ D
    · have hvp : v = p := by simpa [haD] using hv
      simp [stellarFacet, hvp]
    · simp [haD] at hv

open scoped Classical in
private theorem stellar_expand_weights {m : ℕ} {T : Finset (Coord m)}
    {p a x : Coord m} {q w : Coord m → ℝ}
    (hp : p ∉ T) (hq : Barycentric T p q)
    (hw : Barycentric (stellarFacet T p a) x w) :
    Barycentric T x (fun v => if v = p then 0 else w v + w p * q v) := by
  have hw' : Barycentric (insert p T) x w :=
    hw.mono (Finset.insert_subset_insert _ (erase_subset _ _))
  have hne : ∀ v ∈ T, v ≠ p := fun v hv he => hp (he ▸ hv)
  refine ⟨fun v => ?_, fun v hv => ?_, ?_, ?_⟩
  · split
    · exact le_rfl
    · exact add_nonneg (hw.nonneg v) (mul_nonneg (hw.nonneg p) (hq.nonneg v))
  · split
    · rfl
    · rename_i hvp
      rw [hw'.zero_off v (by simp [hvp, hv]), hq.zero_off v hv, mul_zero, add_zero]
  · rw [sum_congr rfl (fun v hv => if_neg (hne v hv)), sum_add_distrib,
      ← mul_sum, hq.mass, mul_one, add_comm, ← sum_insert hp]
    exact hw'.mass
  · rw [sum_congr rfl (fun v hv => by rw [if_neg (hne v hv)])]
    simp_rw [add_smul, mul_smul]
    rw [sum_add_distrib, ← smul_sum, hq.point, add_comm]
    simpa only [sum_insert hp] using hw'.point

open scoped Classical in
private theorem stellar_contract_weights {m : ℕ} {T : Finset (Coord m)}
    {p a x : Coord m} {q w : Coord m → ℝ}
    (hp : p ∉ T) (ha : a ∈ T) (hq : Barycentric T p q) (hw : Barycentric T x w)
    {r : ℝ} (hr : 0 ≤ r) (hmin : ∀ v ∈ T, r * q v ≤ w v) (heq : w a = r * q a) :
    Barycentric (stellarFacet T p a) x
      (fun v => if v = p then r else w v - r * q v) := by
  let u := fun v => if v = p then r else w v - r * q v
  have hne : ∀ v ∈ T, v ≠ p := fun v hv he => hp (he ▸ hv)
  have hnonneg : ∀ v, 0 ≤ u v := by
    intro v
    by_cases hvp : v = p
    · simp [u, hvp, hr]
    · by_cases hv : v ∈ T
      · simpa [u, hvp] using (sub_nonneg.mpr (hmin v hv))
      · simp [u, hvp, hw.zero_off v hv, hq.zero_off v hv]
  have hzero : ∀ v ∉ stellarFacet T p a, u v = 0 := by
    intro v hv
    have hvp : v ≠ p := fun h => hv (by simp [stellarFacet, h])
    by_cases hvt : v ∈ T
    · have hva : v = a := by
        by_contra hn
        exact hv (Finset.mem_insert_of_mem (mem_erase.mpr ⟨hn, hvt⟩))
      subst v
      simp [u, hvp, heq]
    · simp [u, hvp, hw.zero_off v hvt, hq.zero_off v hvt]
  refine (show Barycentric (insert p T) x u from ⟨hnonneg, ?_, ?_, ?_⟩).replace_face hzero
  · intro v hv
    exact hzero v fun h => hv (Finset.insert_subset_insert _ (erase_subset _ _) h)
  · rw [sum_insert hp, show u p = r by simp [u]]
    rw [sum_congr rfl (fun v hv => if_neg (hne v hv)),
      sum_sub_distrib, ← mul_sum, hq.mass, mul_one, hw.mass]
    ring
  · rw [sum_insert hp, show u p = r by simp [u]]
    rw [sum_congr rfl (fun v hv => by
      rw [show u v = w v - r * q v from if_neg (hne v hv)])]
    simp_rw [sub_smul, mul_smul]
    rw [sum_sub_distrib, ← smul_sum, hq.point, hw.point]
    abel

open scoped Classical in
private theorem stellarFacet_cover {m : ℕ} {A T : Finset (Coord m)}
    {p : Coord m} {q : Coord m → ℝ}
    (hp : p ∉ T) (hAT : A ⊆ T) (hA : A.Nonempty)
    (hq : Barycentric A p q) (hpos : ∀ v ∈ A, 0 < q v) :
    (⋃ a ∈ A, convexHull ℝ (stellarFacet T p a : Set (Coord m))) =
      convexHull ℝ (T : Set (Coord m)) := by
  apply Set.Subset.antisymm
  · apply Set.iUnion₂_subset
    intro a ha x hx
    obtain ⟨w, hw⟩ := barycentric_exists hx
    exact (stellar_expand_weights hp (hq.mono hAT) hw).mem_convexHull
  · intro x hx
    obtain ⟨w, hw⟩ := barycentric_exists hx
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image A (fun v => w v / q v) hA
    let r := w a / q a
    have hr : 0 ≤ r := div_nonneg (hw.nonneg a) (hpos a ha).le
    have heq : w a = r * q a := by
      rw [div_mul_cancel₀ _ (hpos a ha).ne']
    have hmin' : ∀ v ∈ T, r * q v ≤ w v := by
      intro v _
      by_cases hv : v ∈ A
      · exact (le_div_iff₀ (hpos v hv)).mp (hmin v hv)
      · simpa [hq.zero_off v hv] using hw.nonneg v
    exact mem_iUnion₂.mpr ⟨a, ha,
      (stellar_contract_weights hp (hAT ha) (hq.mono hAT) hw hr hmin' heq).mem_convexHull⟩

open scoped Classical in
private theorem barycentric_notMem_affineSpan_erase {m : ℕ}
    {T : Finset (Coord m)} {p a : Coord m}
    {q : Coord m → ℝ} (hq : Barycentric T p q)
    (hT : AffineIndependent ℝ ((↑) : T → Coord m))
    (ha : a ∈ T) (hqa : q a ≠ 0) :
    p ∉ affineSpan ℝ ((T.erase a : Finset _) : Set (Coord m)) := by
  classical
  intro hp
  let f : T → Coord m := (↑)
  let i : T := ⟨a, ha⟩
  let w : T → ℝ := fun v => q (f v)
  have hs : f '' {j | j ≠ i} = (T.erase a : Set (Coord m)) := by
    ext v
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact mem_erase.mpr ⟨fun he => hj (Subtype.ext he), j.property⟩
    · intro hv
      obtain ⟨hne, hT'⟩ := mem_erase.mp hv
      exact ⟨⟨v, hT'⟩, fun e => hne (congrArg f e), rfl⟩
  have hm : ∑ j : T, w j = 1 := by
    change ∑ j ∈ T.attach, q j = 1
    rw [sum_attach]
    exact hq.mass
  have hc : Finset.univ.affineCombination ℝ f w = p := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hm]
    change ∑ j ∈ T.attach, q j • (j : Coord m) = p
    rw [sum_attach T (fun j : Coord m => q j • j)]
    exact hq.point
  rw [← hs, ← hc] at hp
  exact hqa (hT.eq_zero_of_affineCombination_mem_affineSpan hm hp (Finset.mem_univ i) (by simp))

open scoped Classical in
private theorem stellarFacet_indep {m : ℕ} {T : Finset (Coord m)}
    {p a : Coord m} {q : Coord m → ℝ}
    (hq : Barycentric T p q) (hT : AffineIndependent ℝ ((↑) : T → Coord m))
    (ha : a ∈ T) (hqa : q a ≠ 0) :
    AffineIndependent ℝ ((↑) : stellarFacet T p a → Coord m) := by
  classical
  let U := stellarFacet T p a
  let f : U → Coord m := (↑)
  let i : U := ⟨p, Finset.mem_insert_self _ _⟩
  have hsub (j : U) (hj : j ≠ i) : f j ∈ T.erase a :=
    (Finset.mem_insert.mp j.property).resolve_left (fun h => hj (Subtype.ext h))
  have hRest : AffineIndependent ℝ (fun j : {j : U // j ≠ i} => f j) := by
    let g : {j : U // j ≠ i} ↪ T :=
      ⟨fun j => ⟨f j, Finset.mem_of_mem_erase (hsub j j.property)⟩,
        fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : T => (z : Coord m)) h))⟩
    exact hT.comp_embedding g
  apply hRest.affineIndependent_of_notMem_span
  have hinc : f '' {j | j ≠ i} ⊆ (T.erase a : Set (Coord m)) := by
    rintro _ ⟨j, hj, rfl⟩
    exact hsub j hj
  exact fun h => barycentric_notMem_affineSpan_erase hq hT ha hqa (affineSpan_mono ℝ hinc h)

open scoped Classical in
private theorem stellarFacet_inter {m : ℕ} {K : Complex m}
    {A T U : Finset (Coord m)} {p a b : Coord m}
    {q : Coord m → ℝ} (hAT : A ⊆ T) (hAU : A ⊆ U)
    (hT : T ∈ K.faces) (hU : U ∈ K.faces) (hpT : p ∉ T) (hpU : p ∉ U)
    (hq : Barycentric A p q) (ha : a ∈ A) (hb : b ∈ A) (hqa : 0 < q a) (hqb : 0 < q b) :
    convexHull ℝ (stellarFacet T p a : Set (Coord m)) ∩
        convexHull ℝ (stellarFacet U p b : Set (Coord m)) ⊆
      convexHull ℝ ((stellarFacet T p a ∩ stellarFacet U p b : Finset _) :
        Set (Coord m)) := by
  classical
  rintro x ⟨hxT, hxU⟩
  obtain ⟨w, hw⟩ := barycentric_exists hxT
  obtain ⟨z, hz⟩ := barycentric_exists hxU
  have he := barycentric_weights_eq hT hU
    (stellar_expand_weights hpT (hq.mono hAT) hw) (stellar_expand_weights hpU (hq.mono hAU) hz)
  have he' : ∀ v ≠ p, w v + w p * q v = z v + z p * q v := by
    intro v hv
    simpa only [if_neg hv] using congrFun he v
  have hap : a ≠ p := fun h => hpT (h ▸ hAT ha)
  have hbp : b ≠ p := fun h => hpU (h ▸ hAU hb)
  have hwa : w a = 0 := hw.zero_off a (by simp [stellarFacet, hap])
  have hzb : z b = 0 := hz.zero_off b (by simp [stellarFacet, hbp])
  have hzp : z p ≤ w p := by
    have h := he' a hap
    rw [hwa, zero_add] at h
    exact (mul_le_mul_iff_of_pos_right hqa).mp (by linarith [hz.nonneg a])
  have hwp : w p ≤ z p := by
    have h := he' b hbp
    rw [hzb, zero_add] at h
    exact (mul_le_mul_iff_of_pos_right hqb).mp (by linarith [hw.nonneg b])
  have hp := le_antisymm hwp hzp
  have hwz : w = z := by
    funext v
    by_cases hv : v = p
    · exact hv ▸ hp
    · exact add_right_cancel (by simpa only [hp] using he' v hv)
  apply (hw.replace_face ?_).mem_convexHull
  intro v hv
  by_cases h : v ∈ stellarFacet T p a
  · rw [hwz]
    exact hz.zero_off v fun hu => hv (Finset.mem_inter.mpr ⟨h, hu⟩)
  · exact hw.zero_off v h

open scoped Classical in
private theorem stellarFacet_inter_unstarred {m : ℕ} {K : Complex m}
    {A T U : Finset (Coord m)} {p a : Coord m}
    {q : Coord m → ℝ} (hAT : A ⊆ T) (hAU : ¬ A ⊆ U)
    (hT : T ∈ K.faces) (hU : U ∈ K.faces) (hpT : p ∉ T) (hpU : p ∉ U)
    (hq : Barycentric A p q) (hpos : ∀ v ∈ A, 0 < q v) :
    convexHull ℝ (stellarFacet T p a : Set (Coord m)) ∩
        convexHull ℝ (U : Set (Coord m)) ⊆
      convexHull ℝ ((stellarFacet T p a ∩ U : Finset _) : Set (Coord m)) := by
  classical
  rintro x ⟨hxT, hxU⟩
  obtain ⟨w, hw⟩ := barycentric_exists hxT
  obtain ⟨z, hz⟩ := barycentric_exists hxU
  have he := barycentric_weights_eq hT hU (stellar_expand_weights hpT (hq.mono hAT) hw) hz
  obtain ⟨v, hvA, hvU⟩ := Finset.not_subset.mp hAU
  have hvp : v ≠ p := fun e => hpT (e ▸ hAT hvA)
  have hsum : w v + w p * q v = 0 := by
    simpa only [if_neg hvp, hz.zero_off v hvU] using congrFun he v
  have hwp : w p = 0 := by
    have hmul : w p * q v ≤ 0 := by linarith [hw.nonneg v]
    refine le_antisymm ?_ (hw.nonneg p)
    by_contra! h
    exact (mul_pos h (hpos v hvA)).not_ge hmul
  have hwz : w = z := by
    funext v
    by_cases hv : v = p
    · rw [hv, hwp, hz.zero_off p hpU]
    · simpa only [if_neg hv, hwp, zero_mul, add_zero] using congrFun he v
  apply (hw.replace_face ?_).mem_convexHull
  intro v hv
  by_cases h : v ∈ stellarFacet T p a
  · rw [hwz]
    exact hz.zero_off v fun hu => hv (Finset.mem_inter.mpr ⟨h, hu⟩)
  · exact hw.zero_off v h

open scoped Classical in
private def complexOfGenerators {m : ℕ}
    (G : Set (Finset (Coord m)))
    (hi : ∀ t ∈ G, AffineIndependent ℝ ((↑) : t → Coord m))
    (hc : ∀ t ∈ G, ∀ u ∈ G,
      convexHull ℝ (t : Set (Coord m)) ∩ convexHull ℝ (u : Set (Coord m)) ⊆
        convexHull ℝ ((t ∩ u : Finset _) : Set (Coord m))) : Complex m where
  faces := {s | s.Nonempty ∧ ∃ t ∈ G, s ⊆ t}
  indep := by
    rintro s ⟨_, t, ht, hst⟩
    exact (hi t ht).mono (by exact_mod_cast hst)
  isRelLowerSet_faces := by
    rintro s ⟨hne, t, ht, hst⟩
    exact ⟨hne, fun u hus hune => ⟨hune, t, ht, hus.trans hst⟩⟩
  inter_subset_convexHull := by
    rintro s r ⟨_, t, ht, hst⟩ ⟨_, u, hu, hru⟩ x ⟨hxs, hxr⟩
    have hxt : x ∈ convexHull ℝ (t : Set (Coord m)) :=
      convexHull_mono (coe_subset.mpr hst) hxs
    have hxu : x ∈ convexHull ℝ (u : Set (Coord m)) :=
      convexHull_mono (coe_subset.mpr hru) hxr
    have hxI := hc t ht u hu ⟨hxt, hxu⟩
    have hxSI : x ∈ convexHull ℝ ((s ∩ (t ∩ u) : Finset _) : Set (Coord m)) := by
      rw [coe_inter, (hi t ht).convexHull_inter hst
        (Finset.inter_subset_left : t ∩ u ⊆ t)]
      exact ⟨hxs, hxI⟩
    have hSIU : s ∩ (t ∩ u) ⊆ u := Finset.inter_subset_right.trans Finset.inter_subset_right
    have hxSIR : x ∈ convexHull ℝ (((s ∩ (t ∩ u)) ∩ r : Finset _) : Set (Coord m)) := by
      rw [coe_inter, (hi u hu).convexHull_inter hSIU hru]
      exact ⟨hxSI, hxr⟩
    rw [← coe_inter]
    exact convexHull_mono (coe_subset.mpr fun v hv =>
      Finset.mem_inter.mpr ⟨Finset.mem_of_mem_inter_left (Finset.mem_of_mem_inter_left hv),
        Finset.mem_of_mem_inter_right hv⟩) hxSIR

open scoped Classical in
private def stellarGenerators {m : ℕ}
    (K : Complex m) (A : Finset (Coord m)) (p : Coord m) :
    Set (Finset (Coord m)) :=
  {u | u ∈ K.faces ∧ ¬ A ⊆ u} ∪
    {u | ∃ t ∈ K.faces, A ⊆ t ∧ ∃ a ∈ A, u = stellarFacet t p a}

open scoped Classical in
private theorem stellarGenerators_finite {m : ℕ} {K : Complex m} (hK : K.faces.Finite)
    (A : Finset (Coord m)) (p : Coord m) :
    (stellarGenerators K A p).Finite := by
  apply Set.Finite.union (hK.subset fun _ h => h.1)
  apply ((hK.prod A.finite_toSet).image (fun z => stellarFacet z.1 p z.2)).subset
  rintro _ ⟨t, ht, _, a, ha, rfl⟩
  exact ⟨(t, a), ⟨ht, ha⟩, rfl⟩

open scoped Classical in
private theorem stellar_point_notMem_vertices {m : ℕ} {K : Complex m}
    {A : Finset (Coord m)} (hA : A ∈ K.faces) (hcard : 1 < A.card)
    {p : Coord m} {q : Coord m → ℝ} (hq : Barycentric A p q)
    (hpos : ∀ a ∈ A, 0 < q a) : p ∉ K.vertices := by
  classical
  intro hp
  have hpA := (K.vertex_mem_convexHull_iff hp hA).mp hq.mem_convexHull
  have hcard' := card_erase_of_mem hpA
  have hne : (A.erase p).Nonempty := card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hne
  obtain ⟨hne, haA⟩ := mem_erase.mp ha
  exact barycentric_notMem_affineSpan_erase hq (K.indep hA) haA (hpos a haA).ne'
    (mem_affineSpan ℝ (mem_erase.mpr ⟨hne.symm, hpA⟩))

open scoped Classical in
private def stellarComplex {m : ℕ} (K : Complex m)
    {A : Finset (Coord m)} (hA : A ∈ K.faces) (hcard : 1 < A.card)
    {p : Coord m} {q : Coord m → ℝ} (hq : Barycentric A p q)
    (hpos : ∀ a ∈ A, 0 < q a) : Complex m := by
  classical
  have hp (T) (hT : T ∈ K.faces) : p ∉ T := fun h =>
    stellar_point_notMem_vertices hA hcard hq hpos
      (K.mem_vertices.mpr (K.down_closed hT (Finset.singleton_subset_iff.mpr h)
        (Finset.singleton_nonempty p)))
  refine complexOfGenerators (stellarGenerators K A p) ?_ ?_
  · rintro _ (⟨hT, _⟩ | ⟨T, hT, hAT, a, ha, rfl⟩)
    · exact K.indep hT
    · exact stellarFacet_indep (hq.mono hAT) (K.indep hT) (hAT ha) (hpos a ha).ne'
  · rintro s (⟨hs, hsA⟩ | ⟨T, hT, hAT, a, ha, rfl⟩) u
      (⟨hu, huA⟩ | ⟨U, hU, hAU, b, hb, rfl⟩)
    · simpa only [coe_inter] using K.inter_subset_convexHull hs hu
    · rw [Set.inter_comm, Finset.inter_comm]
      exact stellarFacet_inter_unstarred hAU hsA hU hs (hp _ hU) (hp _ hs) hq hpos
    · exact stellarFacet_inter_unstarred hAT huA hT hu (hp _ hT) (hp _ hu) hq hpos
    · exact stellarFacet_inter hAT hAU hT hU (hp _ hT) (hp _ hU) hq ha hb (hpos a ha) (hpos b hb)

open scoped Classical in
private theorem stellarComplex_isSubdivision {m : ℕ} {K : Complex m} (hK : K.faces.Finite)
    {A : Finset (Coord m)} (hA : A ∈ K.faces) (hcard : 1 < A.card)
    {p : Coord m} {q : Coord m → ℝ} (hq : Barycentric A p q)
    (hpos : ∀ a ∈ A, 0 < q a) : IsSubdivision (stellarComplex K hA hcard hq hpos) K := by
  classical
  let L := stellarComplex K hA hcard hq hpos
  have hp (T) (hT : T ∈ K.faces) : p ∉ T := fun h =>
    stellar_point_notMem_vertices hA hcard hq hpos
      (K.mem_vertices.mpr (K.down_closed hT (Finset.singleton_subset_iff.mpr h)
        (Finset.singleton_nonempty p)))
  have hcover : ∀ t ∈ L.faces, ∃ s ∈ K.faces,
      convexHull ℝ (t : Set (Coord m)) ⊆
        convexHull ℝ (s : Set (Coord m)) := by
    intro t ht
    change t.Nonempty ∧ ∃ u ∈ stellarGenerators K A p, t ⊆ u at ht
    obtain ⟨_, u, hu, htu⟩ := ht
    rcases hu with ⟨hu, _⟩ | ⟨s, hs, hAs, a, ha, rfl⟩
    · exact ⟨u, hu, convexHull_mono (coe_subset.mpr htu)⟩
    · refine ⟨s, hs, (convexHull_mono (coe_subset.mpr htu)).trans ?_⟩
      rw [← stellarFacet_cover (hp _ hs) hAs (K.nonempty_of_mem_faces hA) hq hpos]
      exact fun x hx => mem_iUnion₂.mpr ⟨a, ha, hx⟩
  refine ⟨?_, Set.Subset.antisymm ?_ ?_, hcover⟩
  · refine ((stellarGenerators_finite hK A p).biUnion
      (t := fun u => (u.powerset : Set (Finset (Coord m))))
      (fun u _ => u.powerset.finite_toSet)).subset ?_
    rintro t ⟨_, u, hu, htu⟩
    exact mem_iUnion₂.mpr ⟨u, hu, Finset.mem_powerset.mpr htu⟩
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    obtain ⟨s, hs, hts⟩ := hcover t ht
    exact mem_space_iff.mpr ⟨s, hs, hts hxt⟩
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    apply mem_space_iff.mpr
    by_cases hAt : A ⊆ t
    · rw [← stellarFacet_cover (hp _ ht) hAt (K.nonempty_of_mem_faces hA) hq hpos] at hxt
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hxt
      refine ⟨stellarFacet t p a, ?_, hxa⟩
      exact ⟨Finset.insert_nonempty _ _, _, Or.inr ⟨t, ht, hAt, a, ha, rfl⟩, Finset.Subset.rfl⟩
    · exact ⟨t, ⟨K.nonempty_of_mem_faces ht, t, Or.inl ⟨ht, hAt⟩, Finset.Subset.rfl⟩, hxt⟩

open scoped Classical in
private theorem stellarComplex_old_faces {m : ℕ} {K : Complex m}
    {A : Finset (Coord m)} (hA : A ∈ K.faces) (hcard : 1 < A.card)
    {p : Coord m} {q : Coord m → ℝ} (hq : Barycentric A p q)
    (hpos : ∀ a ∈ A, 0 < q a) {s : Finset (Coord m)} (hps : p ∉ s) :
    s ∈ (stellarComplex K hA hcard hq hpos).faces ↔ s ∈ K.faces ∧ ¬ A ⊆ s := by
  classical
  constructor
  · rintro ⟨hne, u, hu, hsu⟩
    rcases hu with ⟨hu, hn⟩ | ⟨t, ht, _, a, ha, rfl⟩
    · exact ⟨K.down_closed hu hsu hne, fun h => hn (h.trans hsu)⟩
    · have hst : s ⊆ t.erase a := fun v hv =>
        (Finset.mem_insert.mp (hsu hv)).resolve_left (fun h => hps (h ▸ hv))
      exact ⟨K.down_closed ht (hst.trans (erase_subset _ _)) hne,
        fun h => Finset.notMem_erase a t (hst (h ha))⟩
  · rintro ⟨hs, hn⟩
    exact ⟨K.nonempty_of_mem_faces hs, s, Or.inl ⟨hs, hn⟩, Finset.Subset.rfl⟩

private theorem subdivision_trans {m : ℕ} {K L M : Complex m}
    (hML : IsSubdivision M L) (hLK : IsSubdivision L K) : IsSubdivision M K := by
  refine ⟨hML.1, hML.2.1.trans hLK.2.1, ?_⟩
  intro u hu
  obtain ⟨t, ht, hut⟩ := hML.2.2 u hu
  obtain ⟨s, hs, hts⟩ := hLK.2.2 t ht
  exact ⟨s, hs, hut.trans hts⟩

private def crossesCut {m : ℕ} (f : Coord m → ℝ)
    (s : Finset (Coord m)) : Prop :=
  ∃ a ∈ s, ∃ b ∈ s, f a < 0 ∧ 0 < f b

open scoped Classical in
private theorem stellarComplex_crossing_edges {m : ℕ} {K : Complex m}
    {A : Finset (Coord m)} (hA : A ∈ K.faces) (hcard : A.card = 2)
    {p : Coord m} {q : Coord m → ℝ} (hq : Barycentric A p q)
    (hpos : ∀ a ∈ A, 0 < q a) {f : Coord m → ℝ} (hf : f p = 0) :
    {s ∈ (stellarComplex K hA (by omega) hq hpos).faces | s.card = 2 ∧ crossesCut f s} =
      {s ∈ K.faces | s.card = 2 ∧ crossesCut f s} \ {A} := by
  classical
  ext s
  change (s ∈ (stellarComplex K hA (by omega) hq hpos).faces ∧ s.card = 2 ∧ crossesCut f s) ↔
    (s ∈ K.faces ∧ s.card = 2 ∧ crossesCut f s) ∧ s ≠ A
  have hps (hs : s.card = 2) (hc : crossesCut f s) : p ∉ s := by
    obtain ⟨a, ha, b, hb, hfa, hfb⟩ := hc
    have hab : a ≠ b := fun h => hfa.not_ge (h ▸ hfb.le)
    have hsa : {a, b} ⊆ s := Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
    have he : {a, b} = s := Finset.eq_of_subset_of_card_le hsa (by simp [hs, hab])
    rw [← he]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hfa.ne (h ▸ hf), fun h => hfb.ne' (h ▸ hf)⟩
  constructor
  · rintro ⟨hs, hcs, hc⟩
    obtain ⟨hK, hn⟩ := (stellarComplex_old_faces hA (by omega) hq hpos (hps hcs hc)).mp hs
    exact ⟨⟨hK, hcs, hc⟩, fun h => hn (h ▸ Finset.Subset.rfl)⟩
  · rintro ⟨⟨hK, hcs, hc⟩, hn⟩
    refine ⟨(stellarComplex_old_faces hA (by omega) hq hpos (hps hcs hc)).mpr ⟨hK, ?_⟩, hcs, hc⟩
    intro h
    exact hn (Finset.eq_of_subset_of_card_le h (by omega)).symm

private def simplexwiseAffine {m : ℕ} (K : Complex m) (f : Coord m → ℝ) : Prop :=
  ∀ t ∈ K.faces, ∃ g : Coord m →ᵃ[ℝ] ℝ,
    EqOn f g (convexHull ℝ (t : Set (Coord m)))

private def cutSeparated {m : ℕ} (K : Complex m) (f : Coord m → ℝ) : Prop :=
  ∀ t ∈ K.faces, ¬ crossesCut f t

private theorem simplexwiseAffine_of_subdivision {m : ℕ} {K L : Complex m}
    (hKL : IsSubdivision L K) {f : Coord m → ℝ} (hf : simplexwiseAffine K f) :
    simplexwiseAffine L f := by
  intro t ht
  obtain ⟨s, hs, hts⟩ := hKL.2.2 t ht
  obtain ⟨g, hg⟩ := hf s hs
  exact ⟨g, hg.mono hts⟩

private theorem side_of_not_crossesCut {m : ℕ} {f : Coord m → ℝ}
    {s : Finset (Coord m)} (h : ¬ crossesCut f s) :
    (∀ v ∈ s, 0 ≤ f v) ∨ (∀ v ∈ s, f v ≤ 0) := by
  by_cases hleft : ∀ v ∈ s, 0 ≤ f v
  · exact Or.inl hleft
  · push Not at hleft
    obtain ⟨a, ha, hva⟩ := hleft
    exact Or.inr fun b hb => le_of_not_gt fun hvb => h ⟨a, ha, b, hb, hva, hvb⟩

private theorem cutSeparated_of_subdivision {m : ℕ} {K L : Complex m}
    (hKL : IsSubdivision L K) {f : Coord m → ℝ} (hf : simplexwiseAffine K f)
    (hsep : cutSeparated K f) : cutSeparated L f := by
  intro t ht hc
  obtain ⟨s, hs, hts⟩ := hKL.2.2 t ht
  obtain ⟨g, hg⟩ := hf s hs
  obtain ⟨a, ha, b, hb, hfa, hfb⟩ := hc
  have hga := hg (hts (subset_convexHull ℝ _ ha))
  have hgb := hg (hts (subset_convexHull ℝ _ hb))
  rcases side_of_not_crossesCut (hsep s hs) with hn | hn
  · have hconv : Convex ℝ (g ⁻¹' Set.Ici 0) := (convex_Ici (𝕜 := ℝ) (0 : ℝ)).affine_preimage g
    have hsub : (s : Set (Coord m)) ⊆ g ⁻¹' Set.Ici 0 := by
      intro v hv
      change 0 ≤ g v
      rw [← hg (subset_convexHull ℝ _ hv)]
      exact hn v hv
    have hp := (convexHull_min hsub hconv) (hts (subset_convexHull ℝ _ ha))
    exact hfa.not_ge (hga ▸ hp)
  · have hconv : Convex ℝ (g ⁻¹' Set.Iic 0) := (convex_Iic (𝕜 := ℝ) (0 : ℝ)).affine_preimage g
    have hsub : (s : Set (Coord m)) ⊆ g ⁻¹' Set.Iic 0 := by
      intro v hv
      change g v ≤ 0
      rw [← hg (subset_convexHull ℝ _ hv)]
      exact hn v hv
    have hp := (convexHull_min hsub hconv) (hts (subset_convexHull ℝ _ hb))
    exact hfb.not_ge (hgb ▸ hp)

open scoped Classical in
private theorem crossingEdge_point {m : ℕ} {K : Complex m} {f : Coord m → ℝ}
    (hf : simplexwiseAffine K f) {A : Finset (Coord m)}
    (hA : A ∈ K.faces) (hcard : A.card = 2) (hc : crossesCut f A) :
    ∃ (p : Coord m) (q : Coord m → ℝ),
      Barycentric A p q ∧ (∀ a ∈ A, 0 < q a) ∧ f p = 0 := by
  classical
  obtain ⟨a, ha, b, hb, hfa, hfb⟩ := hc
  have hab : a ≠ b := fun h => hfa.not_ge (h ▸ hfb.le)
  have hsub : {a, b} ⊆ A :=
    Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
  have hpair : {a, b} = A := Finset.eq_of_subset_of_card_le hsub (by simp [hcard, hab])
  let g := fun r : ℝ => (1 - r) * f a + r * f b
  have hg : Continuous g := by fun_prop
  obtain ⟨r, hr, hr0⟩ : ∃ r ∈ Set.Icc (0 : ℝ) 1, g r = 0 := by
    have hi := intermediate_value_Icc (a := (0 : ℝ)) (b := 1) (by norm_num) hg.continuousOn
    exact hi ⟨by simpa [g] using hfa.le, by simpa [g] using hfb.le⟩
  have hr' : 0 < r ∧ r < 1 := by
    refine ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩
    · intro h
      rw [← h] at hr0
      exact hfa.ne (by simpa [g] using hr0)
    · intro h
      rw [h] at hr0
      exact hfb.ne' (by simpa [g] using hr0)
  let p := AffineMap.lineMap a b r
  let q := fun v => if v = a then 1 - r else if v = b then r else 0
  have hq : Barycentric A p q := by
    rw [← hpair]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v
      dsimp [q]
      split_ifs
      · linarith [hr.2]
      · exact hr.1
      · exact le_rfl
    · intro v hv
      have hva : v ≠ a := fun h => hv (by simp [h])
      have hvb : v ≠ b := fun h => hv (by simp [h])
      simp [q, hva, hvb]
    · rw [sum_pair hab]
      simp [q, hab.symm]
    · rw [sum_pair hab]
      simp [q, p, hab.symm, AffineMap.lineMap_apply_module]
  refine ⟨p, q, hq, ?_, ?_⟩
  · intro v hv
    rw [← hpair, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · simpa [q] using sub_pos.mpr hr'.2
    · simpa [q, hab.symm] using hr'.1
  · obtain ⟨u, hu⟩ := hf A hA
    rw [hu hq.mem_convexHull]
    change u (AffineMap.lineMap a b r) = 0
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    rw [← hu (subset_convexHull ℝ _ ha), ← hu (subset_convexHull ℝ _ hb)]
    exact hr0

open scoped Classical in
private def crossingEdges {m : ℕ} (K : Complex m) (f : Coord m → ℝ) :
    Set (Finset (Coord m)) :=
  {s ∈ K.faces | s.card = 2 ∧ crossesCut f s}

private theorem cutSeparated_iff_crossingEdges_empty {m : ℕ} {K : Complex m}
    {f : Coord m → ℝ} :
    cutSeparated K f ↔ crossingEdges K f = ∅ := by
  classical
  refine ⟨fun h => eq_empty_iff_forall_notMem.mpr (fun a ha => h a ha.1 ha.2.2), ?_⟩
  intro h s hs hc
  obtain ⟨a, ha, b, hb, hfa, hfb⟩ := hc
  have hab : a ≠ b := fun e => hfa.not_ge (e ▸ hfb.le)
  have hsub : {a, b} ⊆ s :=
    Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
  have hmem : ({a, b} : Finset _) ∈ crossingEdges K f :=
    ⟨K.down_closed hs hsub (Finset.insert_nonempty _ _), by simp [hab],
      a, by simp, b, by simp, hfa, hfb⟩
  exact (eq_empty_iff_forall_notMem.mp h) _ hmem

private theorem subdivision_refl {m : ℕ} {K : Complex m} (hK : K.faces.Finite) :
    IsSubdivision K K := ⟨hK, rfl, fun t ht => ⟨t, ht, Set.Subset.rfl⟩⟩

private inductive EdgeStellarRefinement {m : ℕ} : Complex m → Complex m → Prop
  | refl (K) : EdgeStellarRefinement K K
  | step {K : Complex m} {A : Finset (Coord m)}
      (hA : A ∈ K.faces) (hcard : A.card = 2) {p : Coord m}
      {q : Coord m → ℝ} (hq : Barycentric A p q)
      (hpos : ∀ v ∈ A, 0 < q v) {L : Complex m}
      (hL : EdgeStellarRefinement (stellarComplex K hA (by omega) hq hpos) L) :
      EdgeStellarRefinement K L

private theorem EdgeStellarRefinement.trans {m : ℕ} {K L M : Complex m}
    (hKL : EdgeStellarRefinement K L) (hLM : EdgeStellarRefinement L M) :
    EdgeStellarRefinement K M := by
  induction hKL with
  | refl => exact hLM
  | step hA hcard hq hpos _ ih => exact .step hA hcard hq hpos (ih hLM)

private theorem exists_separated_subdivision {m : ℕ} {K : Complex m} (hK : K.faces.Finite)
    {f : Coord m → ℝ} (hf : simplexwiseAffine K f) :
    ∃ L : Complex m, IsSubdivision L K ∧ EdgeStellarRefinement K L ∧ cutSeparated L f := by
  classical
  generalize hc : (crossingEdges K f).ncard = c
  induction c using Nat.strong_induction_on generalizing K with
  | h c ih =>
    by_cases hsep : cutSeparated K f
    · exact ⟨K, subdivision_refl hK, .refl _, hsep⟩
    have hn : (crossingEdges K f).Nonempty := (Set.nonempty_iff_ne_empty).mpr
      (mt cutSeparated_iff_crossingEdges_empty.mpr hsep)
    obtain ⟨A, hA, hcard, hcross⟩ := hn
    obtain ⟨p, q, hq, hp, hp0⟩ := crossingEdge_point hf hA hcard hcross
    let M := stellarComplex K hA (by omega) hq hp
    have hMK : IsSubdivision M K := stellarComplex_isSubdivision hK hA (by omega) hq hp
    have hM : crossingEdges M f = crossingEdges K f \ {A} :=
      stellarComplex_crossing_edges hA hcard hq hp hp0
    have hlt : (crossingEdges M f).ncard < c := by
      rw [hM, ← hc]
      refine Set.ncard_lt_ncard ?_ (hK.subset fun _ h => h.1)
      refine Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, ?_⟩
      intro he
      have hx : A ∈ crossingEdges K f := ⟨hA, hcard, hcross⟩
      have hx' : A ∈ crossingEdges K f \ {A} := he.symm ▸ hx
      exact hx'.2 (mem_singleton A)
    obtain ⟨L, hLM, hstep, hsep⟩ :=
      ih _ hlt hMK.1 (simplexwiseAffine_of_subdivision hMK hf) rfl
    exact ⟨L, subdivision_trans hLM hMK, .step hA hcard hq hp hstep, hsep⟩

private theorem exists_simultaneously_separated_subdivision {m : ℕ} {K : Complex m}
    (hK : K.faces.Finite) {F : Set (Coord m → ℝ)} (hF : F.Finite)
    (hf : ∀ f ∈ F, simplexwiseAffine K f) :
    ∃ L : Complex m, IsSubdivision L K ∧ EdgeStellarRefinement K L ∧
      ∀ f ∈ F, cutSeparated L f := by
  classical
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    exact ⟨K, subdivision_refl hK, .refl _, by simp⟩
  | @insert f F _ hF ih =>
    have hsub : F ⊆ insert f F := Set.subset_insert _ _
    obtain ⟨M, hMK, hKM, hsep⟩ := ih (fun g hg => hf g (hsub hg))
    obtain ⟨L, hLM, hML, hcut⟩ := exists_separated_subdivision hMK.1
      (simplexwiseAffine_of_subdivision hMK (hf f (Set.mem_insert _ _)))
    refine ⟨L, subdivision_trans hLM hMK, hKM.trans hML, ?_⟩
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact hcut
    · exact cutSeparated_of_subdivision hLM
        (simplexwiseAffine_of_subdivision hMK (hf g (hsub hg))) (hsep g hg)


private theorem Barycentric.affine_apply {m : ℕ} {s : Finset (Coord m)}
    {w : Coord m → ℝ} {x : Coord m}
    (hw : Barycentric s x w) (f : Coord m →ᵃ[ℝ] ℝ) :
    f x = ∑ v ∈ s, w v * f v := by
  have he : s.affineCombination ℝ id w = x := by
    rw [s.affineCombination_eq_linear_combination _ _ hw.mass]
    exact hw.point
  rw [← he, s.map_affineCombination id w hw.mass, s.affineCombination_eq_linear_combination _ _ hw.mass]
  rfl

private theorem Barycentric.nonneg_on_face_of_nonneg {m : ℕ}
    {s : Finset (Coord m)} {x : Coord m}
    {w : Coord m → ℝ} (hw : Barycentric s x w) (hpos : ∀ v ∈ s, 0 < w v)
    {f : Coord m → ℝ} {g : Coord m →ᵃ[ℝ] ℝ}
    (hg : EqOn f g (convexHull ℝ (s : Set (Coord m))))
    (hsep : ¬ crossesCut f s) (hx : 0 ≤ f x) :
    ∀ v ∈ s, 0 ≤ f v := by
  intro v hv
  by_contra! hfv
  have hfn : ∀ a ∈ s, f a ≤ 0 := fun a ha => le_of_not_gt fun hfa =>
    hsep ⟨v, hv, a, ha, hfv, hfa⟩
  have hgn (a) (ha : a ∈ s) : g a ≤ 0 := by
    rw [← hg (subset_convexHull ℝ _ ha)]
    exact hfn a ha
  have hgv : g v < 0 := by
    rw [← hg (subset_convexHull ℝ _ hv)]
    exact hfv
  rw [hg hw.mem_convexHull, hw.affine_apply] at hx
  have hle := Finset.single_le_sum
    (f := fun a => -(w a * g a))
    (fun a ha => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw.nonneg a) (hgn a ha))) hv
  rw [Finset.sum_neg_distrib] at hle
  linarith [mul_neg_of_pos_of_neg (hpos v hv) hgv]

private def regionComplex {m : ℕ} (L : Complex m) (A : Set (Coord m)) :
    Complex m where
  faces := {s ∈ L.faces | convexHull ℝ (s : Set (Coord m)) ⊆ A}
  indep := fun hs => L.indep hs.1
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨L.nonempty_of_mem_faces hs.1, ?_⟩
    intro t hts hne
    exact ⟨L.down_closed hs.1 hts hne, (convexHull_mono (coe_subset.mpr hts)).trans hs.2⟩
  inter_subset_convexHull := fun hs ht => L.inter_subset_convexHull hs.1 ht.1

private theorem regionComplex_le {m : ℕ} (L : Complex m) (A : Set (Coord m)) :
    regionComplex L A ≤ L := fun _ hs => hs.1

private def cutRegion {m : ℕ} (F : Set (Coord m → ℝ)) :
    Set (Coord m) := {x | ∀ f ∈ F, 0 ≤ f x}

private theorem space_regionComplex_of_cuts {m : ℕ} {L : Complex m}
    {F : Set (Coord m → ℝ)}
    (haf : ∀ f ∈ F, simplexwiseAffine L f) (hsep : ∀ f ∈ F, cutSeparated L f) :
    (regionComplex L (cutRegion F)).space = L.space ∩ cutRegion F := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact ⟨mem_space_iff.mpr ⟨s, hs.1, hxs⟩, hs.2 hxs⟩
  · rintro x ⟨hx, hxf⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨w, hw⟩ := barycentric_exists hxs
    let t := s.filter (fun v => 0 < w v)
    have hts : t ⊆ s := Finset.filter_subset _ _
    have hwt : Barycentric t x w := hw.restrict hts fun v hvt => by
      by_cases hvs : v ∈ s
      · apply le_antisymm _ (hw.nonneg v)
        exact le_of_not_gt fun hv => hvt (mem_filter.mpr ⟨hvs, hv⟩)
      · exact hw.zero_off v hvs
    have htne : t.Nonempty := by
      by_contra! he
      have hm := hwt.mass
      simp [he] at hm
    have ht : t ∈ L.faces := L.down_closed hs hts htne
    refine mem_space_iff.mpr ⟨t, ⟨ht, ?_⟩, hwt.mem_convexHull⟩
    intro y hy f hf
    obtain ⟨g, hg⟩ := haf f hf t ht
    have hpos : ∀ v ∈ t, 0 < w v := fun v hv => (mem_filter.mp hv).2
    have hv := hwt.nonneg_on_face_of_nonneg hpos hg (hsep f hf t ht) (hxf f hf)
    obtain ⟨q, hq⟩ := barycentric_exists hy
    rw [hg hy, hq.affine_apply]
    exact sum_nonneg fun v hvt =>
      mul_nonneg (hq.nonneg v) ((hg (subset_convexHull ℝ _ hvt)) ▸ hv v hvt)

private theorem simplex_convexHull_is_cutRegion {m : ℕ}
    {s : Finset (Coord m)}
    (hi : AffineIndependent ℝ ((↑) : s → Coord m)) :
    ∃ F : Set (Coord m →ᵃ[ℝ] ℝ),
      F.Finite ∧ convexHull ℝ (s : Set (Coord m)) =
        cutRegion ((fun f : Coord m →ᵃ[ℝ] ℝ => (f : Coord m → ℝ)) '' F) := by
  classical
  obtain ⟨U, hsU, hU, htop⟩ := exists_subset_affineIndependent_affineSpan_eq_top hi
  let b : AffineBasis U ℝ (Coord m) :=
    ⟨Subtype.val, hU, by rwa [Subtype.range_coe]⟩
  letI : Finite U := b.finite
  letI : Fintype U := Fintype.ofFinite U
  let F := Set.range b.coord ∪ Set.range (fun i : {j : U // (j : Coord m) ∉ s} =>
    -b.coord i.val)
  refine ⟨F, Set.Finite.union (finite_range _) (finite_range _), ?_⟩
  let embed : U ↪ Coord m := Function.Embedding.subtype _
  let T : Finset U := Finset.univ.filter (fun i : U => (i : Coord m) ∈ s)
  have hT : T.map embed = s := by
    ext v
    rw [mem_map]
    refine ⟨fun ⟨i, hi, e⟩ => e ▸ (mem_filter.mp hi).2, ?_⟩
    intro h
    exact ⟨⟨v, hsU h⟩, mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  ext x
  constructor
  · intro hx
    obtain ⟨w, hw⟩ := barycentric_exists hx
    have hcomb : T.affineCombination ℝ b (w ∘ embed) = x := by
      change T.affineCombination ℝ (id ∘ embed) (w ∘ embed) = x
      rw [← Finset.affineCombination_map, hT, s.affineCombination_eq_linear_combination _ _ hw.mass]
      exact hw.point
    have hmass : T.sum (w ∘ embed) = 1 := by
      change (∑ i ∈ T, w (embed i)) = 1
      rw [← Finset.sum_map, hT]
      exact hw.mass
    have hval (i : U) : 0 ≤ b.coord i x := by
      by_cases hi : i ∈ T
      · rw [← hcomb, b.coord_apply_combination_of_mem hi hmass]
        exact hw.nonneg _
      · rw [← hcomb, b.coord_apply_combination_of_notMem hi hmass]
    intro f hf
    obtain ⟨g, hg, rfl⟩ := hf
    rcases hg with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hval i
    · have hn : i.val ∉ T := fun h => i.property (mem_filter.mp h).2
      change 0 ≤ -b.coord i.val x
      rw [← hcomb, b.coord_apply_combination_of_notMem hn hmass, neg_zero]
  · intro hx
    have hnon (i : U) : 0 ≤ b.coord i x := hx _ ⟨_, Or.inl ⟨i, rfl⟩, rfl⟩
    have hz (i : U) (hi : i ∉ T) : b.coord i x = 0 := by
      have hi' : (i : Coord m) ∉ s := fun hs =>
        hi (mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
      have hn : 0 ≤ (-b.coord i) x := hx _ ⟨_, Or.inr ⟨⟨i, hi'⟩, rfl⟩, rfl⟩
      exact le_antisymm (neg_nonneg.mp hn) (hnon i)
    have hmass : ∑ i ∈ T, b.coord i x = 1 := by
      rw [sum_subset (Finset.subset_univ T) (fun i _ h => hz i h)]
      exact b.sum_coord_apply_eq_one x
    have hpoint : T.affineCombination ℝ b (fun i => b.coord i x) = x := by
      rw [T.affineCombination_eq_linear_combination _ _ hmass,
        sum_subset (Finset.subset_univ T) (fun i _ h => by rw [hz i h, zero_smul])]
      exact b.linear_combination_coord_eq_self x
    have hx' := affineCombination_mem_convexHull (R := ℝ)
      (v := fun i : T => b i.val) (s := Finset.univ)
      (w := fun i => b.coord i.val x) (fun i _ => hnon i.val) (T.sum_coe_sort (fun i => b.coord i x) |>.trans hmass)
    have hrange : Set.range (fun i : T => b i.val) = (s : Set (Coord m)) := by
      rw [← hT, Finset.coe_map]
      ext v
      exact ⟨fun ⟨i, hi⟩ => ⟨i.val, i.property, hi⟩,
        fun ⟨i, hi, hiv⟩ => ⟨⟨i, hi⟩, hiv⟩⟩
    rw [hrange] at hx'
    rw [← hpoint]
    have htmap : (Finset.univ : Finset T).map (Function.Embedding.subtype _) = T := by
      ext i
      simp
    rw [← htmap, Finset.affineCombination_map]
    exact hx'


private def IsAffineCutRegion {m : ℕ} (A : Set (Coord m)) : Prop :=
  ∃ F : Set (Coord m →ᵃ[ℝ] ℝ),
    F.Finite ∧ A =
      cutRegion ((fun f : Coord m →ᵃ[ℝ] ℝ => (f : Coord m → ℝ)) '' F)

private theorem simultaneously_triangulate_cutRegions {m : ℕ} {K : Complex m}
    (hK : K.faces.Finite) {ι : Type*} [Finite ι] (A : ι → Set (Coord m))
    (hA : ∀ i, IsAffineCutRegion (A i)) :
    ∃ L : Complex m, IsSubdivision L K ∧ EdgeStellarRefinement K L ∧
      ∀ i, (regionComplex L (A i)).space = K.space ∩ A i := by
  classical
  choose F hF heq using hA
  let coeAffine : (Coord m →ᵃ[ℝ] ℝ) → (Coord m → ℝ) := fun f => f
  let G := ⋃ i, coeAffine '' F i
  have hG : G.Finite := Set.finite_iUnion fun i => (hF i).image coeAffine
  have ha : ∀ f ∈ G, simplexwiseAffine K f := by
    intro f hf t ht
    obtain ⟨i, g, hg, rfl⟩ := mem_iUnion.mp hf
    exact ⟨g, fun _ _ => rfl⟩
  obtain ⟨L, hLK, hstep, hsep⟩ := exists_simultaneously_separated_subdivision hK hG ha
  refine ⟨L, hLK, hstep, fun i => ?_⟩
  rw [heq i, ← hLK.2.1]
  have hsub : coeAffine '' F i ⊆ G := Set.subset_iUnion (fun j => coeAffine '' F j) i
  exact space_regionComplex_of_cuts (fun f hf => simplexwiseAffine_of_subdivision hLK (ha f (hsub hf)))
    (fun f hf => hsep f (hsub hf))

private theorem positiveBarycentric_exists {m : ℕ} {s : Finset (Coord m)}
    (hs : s.Nonempty) :
    ∃ (x : Coord m) (w : Coord m → ℝ),
      Barycentric s x w ∧ ∀ v ∈ s, 0 < w v := by
  classical
  let w := fun v => if v ∈ s then (s.card : ℝ)⁻¹ else 0
  have hcard : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  refine ⟨∑ v ∈ s, w v • v, w, ⟨?_, ?_, ?_, rfl⟩, ?_⟩
  · intro v
    by_cases h : v ∈ s <;> simp [w, h, hcard.le]
  · intro v hv
    simp [w, hv]
  · rw [sum_congr rfl (fun v hv => if_pos hv)]
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
  · intro v hv
    simp [w, hv, hcard]

private theorem subset_of_mem_convexHull_positive {m : ℕ} {K : Complex m}
    {t s : Finset (Coord m)} (ht : t ∈ K.faces) (hs : s ∈ K.faces)
    {x : Coord m} {w : Coord m → ℝ} (hw : Barycentric t x w)
    (hpos : ∀ v ∈ t, 0 < w v) (hx : x ∈ convexHull ℝ (s : Set (Coord m))) :
    t ⊆ s := by
  obtain ⟨q, hq⟩ := barycentric_exists hx
  rw [barycentric_weights_eq ht hs hw hq] at hpos
  exact fun v hv => by_contra fun h => (hpos v hv).ne' (hq.zero_off v h)

private theorem exists_common_subdivision {m : ℕ} {K M : Complex m}
    (hK : K.faces.Finite) (hM : M.faces.Finite) (hspace : K.space = M.space) :
    ∃ L : Complex m, IsSubdivision L K ∧ IsSubdivision L M ∧ EdgeStellarRefinement K L := by
  classical
  letI : Finite M.faces := hM.to_subtype
  let A := fun s : M.faces => convexHull ℝ (s.val : Set (Coord m))
  obtain ⟨L, hLK, hstep, hregions⟩ := simultaneously_triangulate_cutRegions hK A
    (fun s => simplex_convexHull_is_cutRegion (M.indep s.property))
  refine ⟨L, hLK, ⟨hLK.1, hLK.2.1.trans hspace, ?_⟩, hstep⟩
  intro t ht
  obtain ⟨x, w, hw, hpos⟩ := positiveBarycentric_exists (L.nonempty_of_mem_faces ht)
  have hx : x ∈ M.space := by
    rw [← hspace, ← hLK.2.1]
    exact mem_space_iff.mpr ⟨t, ht, hw.mem_convexHull⟩
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  have hreg : x ∈ (regionComplex L (A ⟨s, hs⟩)).space := by
    rw [hregions]
    exact ⟨hspace.symm ▸ hx, hxs⟩
  obtain ⟨u, hu, hxu⟩ := mem_space_iff.mp hreg
  exact ⟨s, hs, (convexHull_mono (coe_subset.mpr
    (subset_of_mem_convexHull_positive ht hu.1 hw hpos hxu))).trans hu.2⟩


private theorem simplex_affine_weights {m : ℕ} {t : Finset (Coord m)}
    (hi : AffineIndependent ℝ ((↑) : t → Coord m)) :
    ∃ c : Coord m → (Coord m →ᵃ[ℝ] ℝ),
      ∀ x w, Barycentric t x w → ∀ v, c v x = w v := by
  classical
  obtain ⟨U, htU, hU, htop⟩ := exists_subset_affineIndependent_affineSpan_eq_top hi
  let b : AffineBasis U ℝ (Coord m) :=
    ⟨Subtype.val, hU, by rwa [Subtype.range_coe]⟩
  refine ⟨fun v => if hv : v ∈ t then b.coord ⟨v, htU hv⟩ else 0, ?_⟩
  intro x w hw v
  by_cases hv : v ∈ t
  · simp only [dif_pos hv]
    rw [hw.affine_apply]
    have he (u : Coord m) (hu : u ∈ t) :
        b.coord ⟨v, htU hv⟩ u = if v = u then 1 else 0 := by
      have h := b.coord_apply ⟨v, htU hv⟩ ⟨u, htU hu⟩
      change b.coord ⟨v, htU hv⟩ (b ⟨u, htU hu⟩) = _
      simpa only [Subtype.mk.injEq] using h
    rw [sum_congr rfl (fun u hu => by rw [he u hu])]
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq, if_pos hv]
  · simpa only [dif_neg hv, AffineMap.coe_zero, Pi.zero_apply] using (hw.zero_off v hv).symm

open scoped Classical in
private theorem thresholdSector_isAffineCutRegion {m : ℕ} {K : Complex m} {ε : ℝ}
    (hε : 0 ≤ ε) {s t : Finset (Coord m)} (ht : t ∈ K.faces) (hst : s ⊆ t)
    {D : Set (Coord m)} (hD : IsAffineCutRegion D)
    (hcontainer : thresholdSector K ε s D ⊆ convexHull ℝ (t : Set (Coord m))) :
    IsAffineCutRegion (thresholdSector K ε s D) := by
  classical
  obtain ⟨Ft, hFt, het⟩ := simplex_convexHull_is_cutRegion (K.indep ht)
  obtain ⟨Fd, hFd, hed⟩ := hD
  obtain ⟨c, hc⟩ := simplex_affine_weights (K.indep ht)
  let C : Coord m →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ ε
  let a := fun v : t => if (v : Coord m) ∈ s then c v - C else C - c v
  let h := fun g : Coord m →ᵃ[ℝ] ℝ => ∑ v ∈ t \ s, g v • c v
  let F := Ft ∪ Set.range a ∪ h '' Fd
  have hF : F.Finite := (hFt.union (finite_range a)).union (hFd.image h)
  let coeAffine : (Coord m →ᵃ[ℝ] ℝ) → (Coord m → ℝ) := fun f => f
  have hcut (x) : x ∈ cutRegion (coeAffine '' F) ↔
      x ∈ convexHull ℝ (t : Set (Coord m)) ∧
        (∀ v : t, 0 ≤ a v x) ∧ ∀ g ∈ Fd, 0 ≤ h g x := by
    rw [het]
    simp only [cutRegion, mem_setOf_eq, forall_mem_image, F, mem_union, or_imp, forall_and,
      Set.forall_mem_range, coeAffine]
    tauto
  have hfit {x w} (hw : Barycentric t x w) :
      (∀ v : t, 0 ≤ a v x) ↔ FitsThreshold ε s w := by
    have ha (v : t) : a v x =
        if (v : Coord m) ∈ s then w v - ε else ε - w v := by
      by_cases hv : (v : Coord m) ∈ s <;>
        simp [a, C, hv, hc x w hw, AffineMap.coe_sub]
    refine ⟨?_, ?_⟩
    · intro hsign
      constructor
      · intro v hv
        have := hsign ⟨v, hst hv⟩
        simpa [ha, hv, sub_nonneg] using this
      · intro v hv
        by_cases hvt : v ∈ t
        · have := hsign ⟨v, hvt⟩
          simpa [ha, hv, sub_nonneg] using this
        · rw [hw.zero_off v hvt]
          exact hε
    · intro hsign v
      rw [ha]
      split
      · exact sub_nonneg.mpr (hsign.1 v ‹_›)
      · exact sub_nonneg.mpr (hsign.2 v ‹_›)
  have hdir {x w} (hw : Barycentric t x w) :
      (∀ g ∈ Fd, 0 ≤ h g x) ↔ HasTransverseDirection s x w D := by
    let eval : (Coord m →ᵃ[ℝ] ℝ) →+ ℝ :=
      ⟨⟨fun f => f x, rfl⟩, fun _ _ => rfl⟩
    have he (g : Coord m →ᵃ[ℝ] ℝ) : h g x = ∑ v ∈ t \ s, w v * g v := by
      change eval (∑ v ∈ t \ s, g v • c v) = _
      rw [map_sum]
      apply sum_congr rfl
      intro v hv
      change g v * c v x = _
      rw [hc x w hw, mul_comm]
    by_cases hm : transverseMass s w = 0
    · refine ⟨fun _ => Or.inl hm, fun _ g hg => ?_⟩
      rw [he, sum_eq_zero]
      exact fun v hv => by rw [transverse_zero_weights hw hst hm v (Finset.mem_sdiff.mp hv).2,
        zero_mul]
    · obtain ⟨_, hb⟩ := transverse_direction_weights hw hst ht hm
      have hpos : 0 < transverseMass s w := lt_of_le_of_ne (by
        rw [transverseMass_eq hw hst]
        exact sum_nonneg fun v _ => hw.nonneg v) (Ne.symm hm)
      have hg (g : Coord m →ᵃ[ℝ] ℝ) :
          g ((transverseMass s w)⁻¹ • transverseVector s x w) = h g x / transverseMass s w := by
        rw [hb.affine_apply, he, sum_div]
        apply sum_congr rfl
        intro v hv
        rw [if_neg (Finset.mem_sdiff.mp hv).2, div_mul_eq_mul_div]
      simp only [HasTransverseDirection, hm, false_or, hed, cutRegion, mem_setOf_eq,
        forall_mem_image]
      exact forall₂_congr fun g _ => by simp [hg, div_nonneg_iff, hpos.not_ge, hpos.le]
  refine ⟨F, hF, ?_⟩
  ext x
  rw [hcut]
  constructor
  · intro hx
    obtain ⟨q, hq⟩ := barycentric_exists (hcontainer hx)
    obtain ⟨u, hu, w, hw, hwfit, hwdir⟩ := hx
    have hsame := barycentric_weights_eq hu ht hw hq
    subst q
    exact ⟨hq.mem_convexHull, (hfit hq).mpr hwfit, (hdir hq).mpr hwdir⟩
  · rintro ⟨hx, hf, hd⟩
    obtain ⟨w, hw⟩ := barycentric_exists hx
    exact ⟨t, ht, w, hw, (hfit hw).mp hf, (hdir hw).mp hd⟩


private def stellarChildren {V : Type*} [DecidableEq V]
    (A : Finset V) (p : V) (T : Finset V) : Set (Finset V) :=
  {U | (¬ A ⊆ T ∧ U = T) ∨ (A ⊆ T ∧ ∃ a ∈ A, U = stellarFacet T p a)}

private def stellarLift {V : Type*} [DecidableEq V] (A : Finset V) (p : V) (σ : Finset V) :
    Finset V :=
  if p ∈ σ then σ.erase p ∪ A else σ

private theorem mem_stellarFacet_iff {V : Type*} [DecidableEq V] {T : Finset V} {p a v : V} :
    v ∈ stellarFacet T p a ↔ v = p ∨ (v ≠ a ∧ v ∈ T) := by
  simp [stellarFacet]

private theorem stellarChildren_subset_iff {V : Type*} [DecidableEq V]
    {A T σ : Finset V} {p : V} (hpT : p ∉ T) (hAσ : ¬ A ⊆ σ) :
    (∃ U ∈ stellarChildren A p T, σ ⊆ U) ↔ stellarLift A p σ ⊆ T := by
  constructor
  · rintro ⟨U, (⟨hAu, rfl⟩ | ⟨hAT, a, ha, rfl⟩), hσ⟩
    · have hnp : p ∉ σ := fun h => hpT (hσ h)
      simpa [stellarLift, hnp] using hσ
    · intro v hv
      by_cases hps : p ∈ σ
      · rcases Finset.mem_union.mp (by simpa only [stellarLift, if_pos hps] using hv) with hv' | hv'
        · obtain ⟨hvp, hvσ⟩ := mem_erase.mp hv'
          exact ((mem_stellarFacet_iff.mp (hσ hvσ)).resolve_left hvp).2
        · exact hAT hv'
      · have hvσ : v ∈ σ := by simpa [stellarLift, hps] using hv
        exact ((mem_stellarFacet_iff.mp (hσ hvσ)).resolve_left (fun e => hps (e ▸ hvσ))).2
  · intro h
    by_cases hAT : A ⊆ T
    · obtain ⟨a, ha, haσ⟩ := Finset.not_subset.mp hAσ
      refine ⟨stellarFacet T p a, Or.inr ⟨hAT, a, ha, rfl⟩, ?_⟩
      intro v hv
      apply mem_stellarFacet_iff.mpr
      by_cases hvp : v = p
      · exact Or.inl hvp
      · refine Or.inr ⟨fun e => haσ (e ▸ hv), h ?_⟩
        by_cases hps : p ∈ σ
        · rw [stellarLift, if_pos hps]
          exact Finset.mem_union_left _ (mem_erase.mpr ⟨hvp, hv⟩)
        · simpa only [stellarLift, if_neg hps] using hv
    · have hps : p ∉ σ := by
        intro hps
        exact hAT (Finset.subset_union_right.trans (by simpa [stellarLift, hps] using h))
      exact ⟨T, Or.inl ⟨hAT, rfl⟩, by simpa [stellarLift, hps] using h⟩

private theorem stellarLift_deleted_iff {V : Type*} [DecidableEq V]
    {A D σ : Finset V} {p : V} (hpD : p ∉ D) :
    (∃ d ∈ D, d ∉ stellarLift A p σ) ↔
      ∃ d ∈ D, d ∉ σ ∧ (d ∈ A → p ∉ σ) := by
  constructor
  · rintro ⟨d, hd, hn⟩
    have hdp : d ≠ p := fun e => hpD (e ▸ hd)
    by_cases hps : p ∈ σ
    · simp [stellarLift, hps, hdp] at hn
      exact ⟨d, hd, hn.1, fun h => (hn.2 h).elim⟩
    · exact ⟨d, hd, by simpa [stellarLift, hps] using hn, fun _ => hps⟩
  · rintro ⟨d, hd, hn, hh⟩
    by_cases hps : p ∈ σ
    · exact ⟨d, hd, by
        have hdA : d ∉ A := fun h => hh h hps
        simp [stellarLift, hps, hn, hdA]⟩
    · exact ⟨d, hd, by simpa [stellarLift, hps] using hn⟩

private theorem subset_stellarFacet_iff {V : Type*} [DecidableEq V]
    {T σ : Finset V} {p a : V} (ha : a ≠ p) (hσ : σ ⊆ insert p T) :
    σ ⊆ stellarFacet T p a ↔ a ∉ σ := by
  constructor
  · exact fun hs h => (mem_stellarFacet_iff.mp (hs h)).elim ha fun hn => hn.1 rfl
  · intro h v hv
    rcases Finset.mem_insert.mp (hσ hv) with e | hvT
    · exact mem_stellarFacet_iff.mpr (Or.inl e)
    · exact mem_stellarFacet_iff.mpr (Or.inr ⟨fun e => h (e ▸ hv), hvT⟩)


private structure FacetShelling {m : ℕ} (K : Complex m) (d : ℕ)
    (I : Type) [LinearOrder I] where
  facet : I → Finset (Coord m)
  deleted : I → Finset (Coord m)
  mem_faces : ∀ i, facet i ∈ K.faces
  card_facet : ∀ i, (facet i).card = d + 1
  covers : ∀ t ∈ K.faces, ∃ i, t ⊆ facet i
  deleted_subset : ∀ i, deleted i ⊆ facet i
  attachment : ∀ i σ, σ ⊆ facet i →
    ((∃ j < i, σ ⊆ facet j) ↔ ∃ a ∈ deleted i, a ∉ σ)

private def HasFacetShelling {m : ℕ} (K : Complex m) (d : ℕ) : Prop :=
  ∃ (I : Type) (lo : LinearOrder I), Finite I ∧ Nonempty (@FacetShelling m K d I lo)

private theorem stellarChildren_not_subset {V : Type*} [DecidableEq V]
    {A T U : Finset V} {p : V} (hpA : p ∉ A) (hU : U ∈ stellarChildren A p T) :
    ¬ A ⊆ U := by
  rcases hU with ⟨hn, rfl⟩ | ⟨_, a, ha, rfl⟩
  · exact hn
  · intro he
    exact (mem_stellarFacet_iff.mp (he ha)).elim (fun e => hpA (e ▸ ha)) (fun h => h.1 rfl)

open scoped Classical in
private theorem stellarComplex_edge_hasFacetShelling {m d : ℕ} {K : Complex m}
    (hK : HasFacetShelling K d)
    {A : Finset (Coord m)} (hA : A ∈ K.faces) (hcard : A.card = 2)
    {p : Coord m} {q : Coord m → ℝ} (hq : Barycentric A p q)
    (hpos : ∀ a ∈ A, 0 < q a) :
    HasFacetShelling (stellarComplex K hA (by omega) hq hpos) d := by
  classical
  obtain ⟨I, lo, hfinit, ⟨S⟩⟩ := hK
  letI : LinearOrder I := lo
  letI : Finite I := hfinit
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hcard
  let first := fun i : I => if a ∈ S.deleted i ∨ b ∉ S.deleted i then a else b
  let second := fun i : I => if a ∈ S.deleted i ∨ b ∉ S.deleted i then b else a
  let remove := fun (i : I) (r : Fin 2) => if r = 0 then first i else second i
  have hremove (i : I) (r : Fin 2) : remove i r ∈ A := by
    simp only [he, Finset.mem_insert, Finset.mem_singleton]
    by_cases h : a ∈ S.deleted i ∨ b ∉ S.deleted i <;> by_cases hr : r = 0 <;>
      simp [remove, first, second, h, hr]
  have hrem_ne (i : I) : first i ≠ second i := by
    by_cases h : a ∈ S.deleted i ∨ b ∉ S.deleted i <;> simp [first, second, h, hab, hab.symm]
  have horder (i : I) : second i ∈ S.deleted i → first i ∈ S.deleted i := by
    by_cases h : a ∈ S.deleted i ∨ b ∉ S.deleted i
    · simp only [first, second, if_pos h]
      exact fun hb => h.resolve_right (not_not_intro hb)
    · simp only [first, second, if_neg h]
      exact fun ha => (h (Or.inl ha)).elim
  have hrem_total (i : I) (x) (hx : x ∈ A) : x = first i ∨ x = second i := by
    by_cases h : a ∈ S.deleted i ∨ b ∉ S.deleted i
    · simpa [he, first, second, h] using hx
    · simpa [he, first, second, h, or_comm] using hx
  have hp (T) (hT : T ∈ K.faces) : p ∉ T := fun h =>
    stellar_point_notMem_vertices hA (by omega) hq hpos
      (K.mem_vertices.mpr (K.down_closed hT (Finset.singleton_subset_iff.mpr h)
        (Finset.singleton_nonempty p)))
  let J := {j : I ×ₗ Fin 2 // (ofLex j).2 = 0 ∨ A ⊆ S.facet (ofLex j).1}
  letI : Finite (I ×ₗ Fin 2) := Finite.of_equiv (I × Fin 2) (Equiv.refl _)
  letI : Finite J := Finite.of_injective (fun j : J => j.val) Subtype.val_injective
  let old := fun j : J => (ofLex j.val).1
  let rank := fun j : J => (ofLex j.val).2
  let child := fun (i : I) (r : Fin 2) =>
    if A ⊆ S.facet i then stellarFacet (S.facet i) p (remove i r) else S.facet i
  let sib := fun j : J =>
    if rank j = 0 then (∅ : Finset (Coord m)) else {first (old j)}
  let del := fun j : J => if A ⊆ S.facet (old j) then
    stellarDeletedVertices A (S.deleted (old j)) (sib j) p (remove (old j) (rank j))
    else S.deleted (old j)
  have hchild (j : J) : child (old j) (rank j) ∈ stellarChildren A p (S.facet (old j)) := by
    by_cases hstar : A ⊆ S.facet (old j)
    · exact Or.inr ⟨hstar, remove (old j) (rank j), hremove _ _, if_pos hstar⟩
    · exact Or.inl ⟨hstar, if_neg hstar⟩
  have hchildren (i : I) (U) (hU : U ∈ stellarChildren A p (S.facet i)) :
      ∃ j : J, old j = i ∧ child (old j) (rank j) = U := by
    rcases hU with ⟨hstar, rfl⟩ | ⟨hstar, x, hx, rfl⟩
    · exact ⟨⟨toLex (i, 0), Or.inl rfl⟩, rfl, if_neg hstar⟩
    · rcases hrem_total i x hx with rfl | rfl
      · refine ⟨⟨toLex (i, 0), Or.inr hstar⟩, rfl, ?_⟩
        simp [child, old, rank, remove, hstar]
      · refine ⟨⟨toLex (i, 1), Or.inr hstar⟩, rfl, ?_⟩
        simp [child, old, rank, remove, hstar]
  have hlt (i j : J) : j < i ↔ old j < old i ∨ (old j = old i ∧ rank j < rank i) :=
    Prod.Lex.lt_iff
  have hold (j : J) (σ) (hσ : ¬ A ⊆ σ) :
      (∃ i : J, old i < old j ∧ σ ⊆ child (old i) (rank i)) ↔
        ∃ i < old j, stellarLift A p σ ⊆ S.facet i := by
    constructor
    · rintro ⟨i, hi, hsi⟩
      exact ⟨old i, hi, (stellarChildren_subset_iff (hp _ (S.mem_faces _)) hσ).mp
        ⟨_, hchild i, hsi⟩⟩
    · rintro ⟨i, hi, hsi⟩
      obtain ⟨U, hU, hsu⟩ := (stellarChildren_subset_iff (hp _ (S.mem_faces _)) hσ).mpr hsi
      obtain ⟨ii, he, hu⟩ := hchildren i U hU
      exact ⟨ii, he.symm ▸ hi, hu.symm ▸ hsu⟩
  have hEs (j : J) : sib j ⊆ A.erase (remove (old j) (rank j)) := by
    intro x hx
    by_cases hj : rank j = 0
    · simp [sib, hj] at hx
    · have hxf : x = first (old j) := by simpa [sib, hj] using hx
      subst x
      exact mem_erase.mpr ⟨by simpa [remove, hj] using hrem_ne (old j),
        by simpa [remove] using hremove (old j) 0⟩
  have hattach (j : J) (σ : Finset (Coord m))
      (hσ : σ ⊆ child (old j) (rank j)) :
      (∃ i < j, σ ⊆ child (old i) (rank i)) ↔ ∃ x ∈ del j, x ∉ σ := by
    have hnσ : ¬ A ⊆ σ := fun h => stellarChildren_not_subset (hp A hA) (hchild j) (h.trans hσ)
    have hh : stellarLift A p σ ⊆ S.facet (old j) :=
      (stellarChildren_subset_iff (hp _ (S.mem_faces _)) hnσ).mp ⟨_, hchild j, hσ⟩
    have hreform :
        (∃ i < j, σ ⊆ child (old i) (rank i)) ↔
          ((∃ i < old j, stellarLift A p σ ⊆ S.facet i) ∨
            ∃ i : J, (old i = old j ∧ rank i < rank j) ∧ σ ⊆ child (old i) (rank i)) := by
      simp only [hlt, exists_prop, or_and_right, exists_or, hold j σ hnσ]
    rw [hreform, S.attachment _ _ hh]
    by_cases hstar : A ⊆ S.facet (old j)
    · simp only [del, hstar, if_true]
      have hstarσ : σ ⊆ stellarFacet (S.facet (old j)) p (remove (old j) (rank j)) := by
        simpa [child, hstar] using hσ
      have hwithin :
          (∃ i : J, (old i = old j ∧ rank i < rank j) ∧ σ ⊆ child (old i) (rank i)) ↔
            ∃ x ∈ sib j, x ∉ σ := by
        by_cases hj : rank j = 0
        · simp [sib, hj]
        · have hj1 : rank j = 1 := by omega
          have hsp : first (old j) ≠ p := fun e =>
            hp A hA (e ▸ (by simpa [remove] using hremove (old j) 0))
          have hsub : σ ⊆ insert p (S.facet (old j)) := fun v hv =>
            (mem_stellarFacet_iff.mp (hstarσ hv)).elim (fun e => Finset.mem_insert.mpr (Or.inl e))
              (fun h => Finset.mem_insert_of_mem h.2)
          constructor
          · rintro ⟨i, ⟨hi, hij⟩, hsi⟩
            have hi0 : rank i = 0 := by omega
            have hsf : σ ⊆ stellarFacet (S.facet (old j)) p (first (old j)) := by
              simpa [child, hi, hi0, hstar, remove] using hsi
            exact ⟨first (old j), by simp [sib, hj], (subset_stellarFacet_iff hsp hsub).mp hsf⟩
          · rintro ⟨x, hx, hn⟩
            have hxf : x = first (old j) := by simpa [sib, hj] using hx
            subst x
            let i : J := ⟨toLex (old j, 0), Or.inl rfl⟩
            refine ⟨i, ⟨rfl, ?_⟩, ?_⟩
            · change (0 : Fin 2) < rank j
              rw [hj1]
              decide
            · simpa [i, child, old, rank, hstar, remove] using
                (subset_stellarFacet_iff hsp hsub).mpr hn
      rw [hwithin, stellarLift_deleted_iff (fun h => hp _ (S.mem_faces (old j)) (S.deleted_subset _ h))]
      refine stellar_attachment_vertices ?_ hstarσ
      intro hnot v hv
      obtain ⟨hvA, hvD⟩ := Finset.mem_inter.mp hv
      rcases hrem_total (old j) v hvA with rfl | rfl
      · by_cases hr : rank j = 0
        · exact (hnot (by simpa [remove, hr] using hvD)).elim
        · simp [sib, hr]
      · by_cases hr : rank j = 0
        · exact (hnot (by simpa [remove, hr] using horder (old j) hvD)).elim
        · exact (hnot (by simpa [remove, hr] using hvD)).elim
    · have hj0 : rank j = 0 := j.property.resolve_right hstar
      have hσold : σ ⊆ S.facet (old j) := by simpa [child, hstar] using hσ
      have hnp : p ∉ σ := fun h => hp _ (S.mem_faces (old j)) (hσold h)
      simp [hj0, del, hstar, stellarLift, hnp]

  refine ⟨J, inferInstance, inferInstance, ⟨⟨fun j => child (old j) (rank j), del, ?_, ?_, ?_, ?_, hattach⟩⟩⟩
  · intro j
    have ht := S.mem_faces (old j)
    obtain h | h := hchild j
    · rw [h.2]
      exact ⟨K.nonempty_of_mem_faces ht, _, Or.inl ⟨ht, h.1⟩, Finset.Subset.rfl⟩
    · obtain ⟨hstar, x, hx, hr⟩ := h
      rw [hr]
      exact ⟨Finset.insert_nonempty _ _, _, Or.inr ⟨_, ht, hstar, x, hx, rfl⟩, Finset.Subset.rfl⟩
  · intro j
    by_cases hstar : A ⊆ S.facet (old j)
    · have hr := hstar (hremove (old j) (rank j))
      dsimp only [child]
      rw [if_pos hstar, stellarFacet,
        card_insert_of_notMem (fun h => hp _ (S.mem_faces (old j)) (Finset.mem_of_mem_erase h)),
        card_erase_of_mem hr, S.card_facet]
      omega
    · simp [child, hstar, S.card_facet]
  · rintro σ ⟨_, U, hU, hσ⟩
    obtain ⟨T, hT, hchildU⟩ : ∃ T ∈ K.faces, U ∈ stellarChildren A p T := by
      rcases hU with ⟨hT, hAU⟩ | ⟨T, hT, hAT, x, hx, rfl⟩
      · exact ⟨U, hT, Or.inl ⟨hAU, rfl⟩⟩
      · exact ⟨T, hT, Or.inr ⟨hAT, x, hx, rfl⟩⟩
    have hnσ : ¬ A ⊆ σ := fun h =>
      stellarChildren_not_subset (hp A hA) hchildU (h.trans hσ)
    have hσT := (stellarChildren_subset_iff (hp _ hT) hnσ).mp ⟨U, hchildU, hσ⟩
    obtain ⟨i, hTi⟩ := S.covers T hT
    obtain ⟨V, hV, hσV⟩ := (stellarChildren_subset_iff (hp _ (S.mem_faces i)) hnσ).mpr
      (hσT.trans hTi)
    obtain ⟨j, _, hj⟩ := hchildren i V hV
    exact ⟨j, hj.symm ▸ hσV⟩
  · intro j
    by_cases hstar : A ⊆ S.facet (old j)
    · simp only [del, child, hstar, if_true]
      exact stellar_deleted_subset hstar (S.deleted_subset _) (hremove _ _) (hEs j)
    · simpa [del, child, hstar] using S.deleted_subset (old j)

private theorem EdgeStellarRefinement.hasFacetShelling {m d : ℕ} {K L : Complex m}
    (h : EdgeStellarRefinement K L) (hK : HasFacetShelling K d) : HasFacetShelling L d := by
  induction h with
  | refl => exact hK
  | step hA hcard hq hpos _ ih =>
    exact ih (stellarComplex_edge_hasFacetShelling hK hA hcard hq hpos)

open scoped Classical in
private def simplexSubcomplex {m : ℕ} (T : Finset (Coord m))
    (hT : AffineIndependent ℝ ((↑) : T → Coord m))
    (G : Set (Finset (Coord m))) (hG : ∀ U ∈ G, U ⊆ T) : Complex m :=
  complexOfGenerators G (fun U hU => hT.mono (coe_subset.mpr (hG U hU))) fun U hU V hV => by
    rw [coe_inter, hT.convexHull_inter (hG U hU) (hG V hV)]

private theorem simplexSubcomplex_finite {m : ℕ} (T : Finset (Coord m))
    (hT : AffineIndependent ℝ ((↑) : T → Coord m))
    (G : Set (Finset (Coord m))) (hG : ∀ U ∈ G, U ⊆ T) :
    (simplexSubcomplex T hT G hG).faces.Finite := by
  classical
  apply (T.powerset.finite_toSet).subset
  rintro U ⟨_, V, hV, hUV⟩
  exact Finset.mem_powerset.mpr (hUV.trans (hG V hV))

private theorem space_simplexSubcomplex {m : ℕ} (T : Finset (Coord m))
    (hT : AffineIndependent ℝ ((↑) : T → Coord m))
    (G : Set (Finset (Coord m))) (hG : ∀ U ∈ G, U ⊆ T) :
    (simplexSubcomplex T hT G hG).space =
      ⋃ U ∈ G, convexHull ℝ (U : Set (Coord m)) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨s, ⟨_, U, hU, hsU⟩, hxs⟩ := mem_space_iff.mp hx
    exact mem_iUnion₂.mpr ⟨U, hU, convexHull_mono (coe_subset.mpr hsU) hxs⟩
  · intro x hx
    obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp hx
    have hne : U.Nonempty := by
      by_contra hn
      simp [Finset.not_nonempty_iff_eq_empty.mp hn] at hxU
    exact mem_space_iff.mpr ⟨U, ⟨hne, U, hU, Finset.Subset.rfl⟩, hxU⟩

private def standardVertex (k : ℕ) : Fin k ↪ Coord k :=
  ⟨fun i => Pi.single i 1, (Pi.linearIndependent_single_one (Fin k) ℝ).injective⟩

private def standardVertices (k : ℕ) : Finset (Coord k) :=
  Finset.univ.map (standardVertex k)

private theorem standardVertices_indep (k : ℕ) :
    AffineIndependent ℝ (fun v : standardVertices k => (v : Coord k)) := by
  apply (Pi.linearIndependent_single_one (Fin k) ℝ).affineIndependent.range.mono
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  exact ⟨i, rfl⟩

private theorem standardVertices_card (k : ℕ) : (standardVertices k).card = k := by
  simp [standardVertices]

private theorem convexHull_standardVertices (k : ℕ) :
    convexHull ℝ (standardVertices k : Set (Coord k)) = stdSimplex ℝ (Fin k) := by
  convert convexHull_rangle_single_eq_stdSimplex ℝ (Fin k) using 2
  simp [standardVertices, standardVertex, Set.image_univ]

private theorem stdSimplex_has_shelling (d : ℕ) :
    ∃ K : Complex (d + 1), K.faces.Finite ∧ K.space = stdSimplex ℝ (Fin (d + 1)) ∧
      HasFacetShelling K d := by
  let T := standardVertices (d + 1)
  have hT := standardVertices_indep (d + 1)
  let G : Set (Finset (Coord (d + 1))) := {T}
  have hG : ∀ U ∈ G, U ⊆ T := by
    rintro U (rfl : U = T)
    exact Finset.Subset.rfl
  let K := simplexSubcomplex T hT G hG
  have hcard : T.card = d + 1 := standardVertices_card _
  have hne : T.Nonempty := card_pos.mp (by omega)
  refine ⟨K, simplexSubcomplex_finite _ _ _ _, ?_, ?_⟩
  · rw [space_simplexSubcomplex]
    simpa [G, T] using convexHull_standardVertices (d + 1)
  · refine ⟨Fin 1, inferInstance, inferInstance, ⟨{
      facet := fun _ => T
      deleted := fun _ => ∅
      mem_faces := fun _ => ⟨hne, T, mem_singleton _, Finset.Subset.rfl⟩
      card_facet := fun _ => hcard
      covers := ?_
      deleted_subset := fun _ => Finset.empty_subset _
      attachment := ?_ }⟩⟩
    · rintro U ⟨_, V, (rfl : V = T), hUV⟩
      exact ⟨0, hUV⟩
    · intro i U hU
      fin_cases i
      simp

open scoped Classical in
private theorem simplexBoundary_has_shelling (d : ℕ) :
    ∃ K : Complex (d + 2), K.faces.Finite ∧ K.space = simplexBoundary (d + 2) ∧
      HasFacetShelling K d := by
  classical
  let T := standardVertices (d + 2)
  let v := standardVertex (d + 2)
  have hT := standardVertices_indep (d + 2)
  have hv (i) : v i ∈ T := mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  let F := fun i => T.erase (v i)
  let G := Set.range F
  have hG : ∀ U ∈ G, U ⊆ T := by
    rintro U ⟨i, rfl⟩
    exact erase_subset _ _
  have hcard (i) : (F i).card = d + 1 := by
    change (T.erase (v i)).card = d + 1
    rw [card_erase_of_mem (hv i)]
    have := standardVertices_card (d + 2)
    change T.card = _ at this
    omega
  let K := simplexSubcomplex T hT G hG
  refine ⟨K, simplexSubcomplex_finite _ _ _ _, ?_, ?_⟩
  · rw [space_simplexSubcomplex]
    ext x
    constructor
    · intro hx
      obtain ⟨U, ⟨i, rfl⟩, hxU⟩ := mem_iUnion₂.mp hx
      have hxT := convexHull_mono (coe_subset.mpr (erase_subset (v i) T)) hxU
      refine ⟨(convexHull_standardVertices _).subset hxT, i, ?_⟩
      obtain ⟨w, hw⟩ := barycentric_exists hxU
      rw [← hw.point]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply sum_eq_zero
      intro u hu
      obtain ⟨j, _, rfl⟩ := mem_map.mp (Finset.mem_of_mem_erase hu)
      have hji : j ≠ i := fun e => (mem_erase.mp hu).1 (congrArg v e)
      simp [v, standardVertex, Pi.single_eq_of_ne hji.symm]
    · rintro ⟨hx, i, hxi⟩
      have hxT : x ∈ convexHull ℝ (T : Set (Coord (d + 2))) :=
        (convexHull_standardVertices _).symm.subset hx
      obtain ⟨w, hw⟩ := barycentric_exists hxT
      have hw_i : w (v i) = 0 := by
        rw [← hw.point] at hxi
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hxi
        rw [Finset.sum_eq_single (v i)] at hxi
        · simpa [v, standardVertex] using hxi
        · intro u hu hne
          obtain ⟨j, _, rfl⟩ := mem_map.mp hu
          have hji : j ≠ i := fun e => hne (congrArg v e)
          simp [v, standardVertex, Pi.single_eq_of_ne hji.symm]
        · exact fun h => (h (hv i)).elim
      refine mem_iUnion₂.mpr ⟨F i, ⟨i, rfl⟩, (hw.replace_face ?_).mem_convexHull⟩
      intro u hu
      by_cases huu : u ∈ T
      · have he : u = v i := by
          by_contra h
          exact hu (mem_erase.mpr ⟨h, huu⟩)
        simpa [he] using hw_i
      · exact hw.zero_off _ huu
  · let D := fun i => (Finset.univ.filter (fun j => j < i)).map v
    refine ⟨Fin (d + 2), inferInstance, inferInstance, ⟨{
      facet := F
      deleted := D
      mem_faces := fun i => ⟨card_pos.mp (by have := hcard i; omega),
        F i, ⟨i, rfl⟩, Finset.Subset.rfl⟩
      card_facet := hcard
      covers := ?_
      deleted_subset := ?_
      attachment := ?_ }⟩⟩
    · rintro U ⟨_, V, ⟨i, rfl⟩, hUV⟩
      exact ⟨i, hUV⟩
    · intro i a ha
      obtain ⟨j, hj, rfl⟩ := mem_map.mp ha
      have hji := (mem_filter.mp hj).2
      exact mem_erase.mpr ⟨fun e => hji.ne (v.injective e), hv j⟩
    · intro i σ hσ
      constructor
      · rintro ⟨j, hj, hσj⟩
        exact ⟨v j, mem_map.mpr ⟨j, mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩,
          fun h => (mem_erase.mp (hσj h)).1 rfl⟩
      · rintro ⟨a, ha, hn⟩
        obtain ⟨j, hj, rfl⟩ := mem_map.mp ha
        exact ⟨j, (mem_filter.mp hj).2,
          fun u hu => mem_erase.mpr ⟨fun e => hn (e ▸ hu), Finset.mem_of_mem_erase (hσ hu)⟩⟩

private theorem image_hull_eq_of_eqOn_affine {m p : ℕ}
    {f : Coord m → Coord p}
    {A : Coord m →ᵃ[ℝ] Coord p}
    {t : Finset (Coord m)}
    (h : EqOn f A (convexHull ℝ (t : Set (Coord m)))) :
    f '' convexHull ℝ (t : Set (Coord m)) =
      convexHull ℝ (f '' (t : Set (Coord m))) := by
  rw [h.image_eq, A.image_convexHull, (h.mono (subset_convexHull ℝ _)).image_eq]

private structure AffineComplexMap {m p : ℕ} (K : Complex m) (N : Complex p)
    (f : Coord m → Coord p) : Prop where
  affineOn : ∀ t ∈ K.faces, ∃ A : Coord m →ᵃ[ℝ] Coord p,
    EqOn f A (convexHull ℝ (t : Set (Coord m)))
  mapsFace : ∀ t ∈ K.faces, t.image f ∈ N.faces

private theorem AffineComplexMap.mapsHull {m p : ℕ} {K : Complex m} {N : Complex p}
    {f : Coord m → Coord p} (h : AffineComplexMap K N f)
    {t : Finset (Coord m)} (ht : t ∈ K.faces) :
    f '' convexHull ℝ (t : Set (Coord m)) =
      convexHull ℝ ((t.image f : Finset _) : Set (Coord p)) := by
  obtain ⟨A, hA⟩ := h.affineOn t ht
  rw [coe_image, image_hull_eq_of_eqOn_affine hA]

private theorem AffineComplexMap.mapsSpace {m p : ℕ} {K : Complex m} {N : Complex p}
    {f : Coord m → Coord p} (h : AffineComplexMap K N f) :
    MapsTo f K.space N.space := by
  intro x hx
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
  refine N.convexHull_subset_space (h.mapsFace t ht) ?_
  rw [← h.mapsHull ht]
  exact mem_image_of_mem _ hxt

open scoped Classical in
private def transportComplex {m p : ℕ} {K : Complex m} {N : Complex p}
    {f : Coord m → Coord p}
    {g : Coord p → Coord m}
    (hf : AffineComplexMap K N f) (hg : AffineComplexMap N K g)
    (hgf : ∀ x ∈ K.space, g (f x) = x)
    {M : Complex m} (hM : IsSubdivision M K) : Complex p := by
  classical
  have hface {t} (ht : t ∈ M.faces) : (t : Set (Coord m)) ⊆ K.space := by
    rw [← hM.2.1]
    exact (subset_convexHull ℝ _).trans (M.convexHull_subset_space ht)
  have hHull {t} (ht : t ∈ M.faces) :
      f '' convexHull ℝ (t : Set (Coord m)) =
        convexHull ℝ ((t.image f : Finset _) : Set (Coord p)) := by
    obtain ⟨u, hu, htu⟩ := hM.2.2 t ht
    obtain ⟨A, hA⟩ := hf.affineOn u hu
    rw [coe_image, image_hull_eq_of_eqOn_affine (hA.mono htu)]
  refine {
    faces := (fun t : Finset (Coord m) => t.image f) '' M.faces
    indep := ?_
    isRelLowerSet_faces := ?_
    inter_subset_convexHull := ?_ }
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨(M.nonempty_of_mem_faces ht).image f, ?_⟩
    intro s hst hs
    let r := t.filter (fun x => f x ∈ s)
    have hr : r.image f = s := by
      ext y
      constructor
      · rintro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact (mem_filter.mp hx).2
      · intro hy
        obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp (hst hy)
        exact Finset.mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hxy.symm ▸ hy⟩, hxy⟩
    have hrne : r.Nonempty := by
      obtain ⟨y, hy⟩ := hs
      rw [← hr] at hy
      obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hy
      exact ⟨x, hx⟩
    exact ⟨r, M.down_closed ht (Finset.filter_subset _ _) hrne, hr⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨u, hu, htu⟩ := hM.2.2 t ht
    obtain ⟨B, hB⟩ := hg.affineOn (u.image f) (hf.mapsFace u hu)
    apply AffineIndependent.of_comp B
    have hrange : Set.range (B ∘ ((↑) : t.image f → Coord p)) ⊆
        (t : Set (Coord m)) := by
      rintro _ ⟨y, rfl⟩
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.property
      have hfx : f x ∈ convexHull ℝ ((u.image f : Finset _) : Set (Coord p)) := by
        rw [← hf.mapsHull hu]
        exact mem_image_of_mem f (htu (subset_convexHull ℝ _ hx))
      change B y.val ∈ t
      rw [← hxy, ← hB hfx, hgf x (hface ht hx)]
      exact hx
    have hinj : Function.Injective (B ∘ ((↑) : t.image f → Coord p)) := by
      intro y z hyz
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.property
      obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp z.property
      have hval {x} (hx : x ∈ t) : B (f x) = x := by
        have hfx : f x ∈ convexHull ℝ ((u.image f : Finset _) : Set (Coord p)) := by
          rw [← hf.mapsHull hu]
          exact mem_image_of_mem f (htu (subset_convexHull ℝ _ hx))
        rw [← hB hfx, hgf x (hface ht hx)]
      change B y.val = B z.val at hyz
      rw [← hxy, ← hwz, hval hx, hval hw] at hyz
      exact Subtype.ext (hxy.symm.trans (hyz ▸ hwz))
    let e : (t.image f : Finset _) ↪ t :=
      ⟨fun y => ⟨B y.val, hrange ⟨y, rfl⟩⟩, fun y z h => hinj (congrArg Subtype.val h)⟩
    exact (M.indep ht).comp_embedding e
  · rintro _ _ ⟨t, ht, rfl⟩ ⟨u, hu, rfl⟩ y ⟨hyt, hyu⟩
    rw [← hHull ht] at hyt
    rw [← hHull hu] at hyu
    obtain ⟨x, hxt, hxy⟩ := hyt
    obtain ⟨z, hzu, hzy⟩ := hyu
    have hxs : x ∈ K.space := hM.2.1 ▸ M.convexHull_subset_space ht hxt
    have hzs : z ∈ K.space := hM.2.1 ▸ M.convexHull_subset_space hu hzu
    have hxz : x = z := by rw [← hgf x hxs, ← hgf z hzs, hxy, hzy]
    have hx := M.inter_subset_convexHull ht hu ⟨hxt, hxz.symm ▸ hzu⟩
    have htu : t ∩ u ∈ M.faces := by
      apply M.down_closed ht Finset.inter_subset_left
      by_contra hn
      have hempty := Finset.not_nonempty_iff_eq_empty.mp hn
      rw [← coe_inter, hempty, Finset.coe_empty, convexHull_empty] at hx
      exact hx
    have hss : (t ∩ u).image f ⊆ t.image f ∩ u.image f := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hbt, hbu⟩ := Finset.mem_inter.mp hb
      exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hbt, Finset.mem_image_of_mem _ hbu⟩
    have hxy' : y ∈ convexHull ℝ (((t ∩ u).image f : Finset _) : Set (Coord p)) := by
      rw [← hHull htu]
      exact ⟨x, by simpa only [coe_inter] using hx, hxy⟩
    simpa only [coe_inter] using convexHull_mono (coe_subset.mpr hss) hxy'

open scoped Classical in
private theorem transportComplex_subdivision {m p : ℕ} {K : Complex m} {N : Complex p}
    {f : Coord m → Coord p}
    {g : Coord p → Coord m}
    (hf : AffineComplexMap K N f) (hg : AffineComplexMap N K g)
    (hgf : ∀ x ∈ K.space, g (f x) = x) (hfg : ∀ y ∈ N.space, f (g y) = y)
    {M : Complex m} (hM : IsSubdivision M K) :
    IsSubdivision (transportComplex hf hg hgf hM) N := by
  classical
  have hHull {t} (ht : t ∈ M.faces) :
      f '' convexHull ℝ (t : Set (Coord m)) =
        convexHull ℝ ((t.image f : Finset _) : Set (Coord p)) := by
    obtain ⟨u, hu, htu⟩ := hM.2.2 t ht
    obtain ⟨A, hA⟩ := hf.affineOn u hu
    rw [coe_image, image_hull_eq_of_eqOn_affine (hA.mono htu)]
  refine ⟨?_, Set.Subset.antisymm ?_ ?_, ?_⟩
  · change ((fun t : Finset (Coord m) => t.image f) '' M.faces).Finite
    exact hM.1.image _
  · intro y hy
    obtain ⟨_, ⟨t, ht, rfl⟩, hyt⟩ := mem_space_iff.mp hy
    rw [← hHull ht] at hyt
    obtain ⟨x, hxt, rfl⟩ := hyt
    exact hf.mapsSpace (hM.2.1 ▸ M.convexHull_subset_space ht hxt)
  · intro y hy
    have hx : g y ∈ M.space := hM.2.1.symm ▸ hg.mapsSpace hy
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    refine mem_space_iff.mpr ⟨_, ⟨t, ht, rfl⟩, ?_⟩
    rw [← hHull ht]
    exact ⟨g y, hxt, hfg y hy⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨u, hu, htu⟩ := hM.2.2 t ht
    refine ⟨u.image f, hf.mapsFace u hu, ?_⟩
    rw [← hHull ht, ← hf.mapsHull hu]
    exact image_mono htu

private theorem complex_face_vertex {m : ℕ} {K : Complex m}
    {t : Finset (Coord m)} (ht : t ∈ K.faces)
    {v : Coord m} (hv : v ∈ t) : v ∈ K.vertices :=
  K.mem_vertices.mpr (K.down_closed ht (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty _))

private theorem exists_face_barycentric {m : ℕ} {K : Complex m}
    {x : Coord m} (hx : x ∈ K.space) :
    ∃ t ∈ K.faces, ∃ w, Barycentric t x w := by
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
  exact ⟨t, ht, barycentric_exists hxt⟩

open scoped Classical in
private noncomputable def simplexwiseExtension {m p : ℕ} (K : Complex m)
    (f : Coord m → Coord p) (x : Coord m) :
    Coord p :=
  if hx : x ∈ K.space then
    let t := (exists_face_barycentric hx).choose
    let w := (exists_face_barycentric hx).choose_spec.2.choose
    ∑ v ∈ t, w v • f v
  else 0

private theorem simplexwiseExtension_apply {m p : ℕ} {K : Complex m}
    (f : Coord m → Coord p)
    {t : Finset (Coord m)} (ht : t ∈ K.faces)
    {x : Coord m} {w : Coord m → ℝ} (hw : Barycentric t x w) :
    simplexwiseExtension K f x = ∑ v ∈ t, w v • f v := by
  classical
  have hx := K.convexHull_subset_space ht hw.mem_convexHull
  let u := (exists_face_barycentric hx).choose
  have hu := (exists_face_barycentric hx).choose_spec.1
  let z := (exists_face_barycentric hx).choose_spec.2.choose
  have hz := (exists_face_barycentric hx).choose_spec.2.choose_spec
  change Barycentric u x z at hz
  have he : z = w := barycentric_weights_eq hu ht hz hw
  rw [simplexwiseExtension, dif_pos hx]
  change (∑ v ∈ u, z v • f v) = _
  rw [he]
  calc
    _ = ∑ v ∈ u ∪ t, w v • f v := sum_subset Finset.subset_union_left
      (fun v _ hv => by rw [← he, hz.zero_off v hv, zero_smul])
    _ = _ := (sum_subset Finset.subset_union_right
      (fun v _ hv => by rw [hw.zero_off v hv, zero_smul])).symm

private theorem simplexwiseExtension_vertex {m p : ℕ} {K : Complex m}
    (f : Coord m → Coord p)
    {v : Coord m} (hv : v ∈ K.vertices) :
    simplexwiseExtension K f v = f v := by
  classical
  let w : Coord m → ℝ := fun x => if x = v then 1 else 0
  have hw : Barycentric {v} v w := by
    refine ⟨fun x => by by_cases h : x = v <;> simp [w, h], fun x hx => by simpa [w] using hx, ?_, ?_⟩
    · simp [w]
    · simp [w]
  rw [simplexwiseExtension_apply f (K.mem_vertices.mp hv) hw]
  simp [w]

open scoped Classical in
private theorem simplexwiseExtension_isAffineComplexMap {m p : ℕ} {K : Complex m}
    {N : Complex p} (f : Coord m → Coord p)
    (h : ∀ t ∈ K.faces, t.image f ∈ N.faces) :
    AffineComplexMap K N (simplexwiseExtension K f) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨c, hc⟩ := simplex_affine_weights (K.indep ht)
    let A : Coord m →ᵃ[ℝ] Coord p :=
      ∑ v ∈ t, (LinearMap.toAffineMap (LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (f v))).comp
        (c v)
    refine ⟨A, fun x hx => ?_⟩
    obtain ⟨w, hw⟩ := barycentric_exists hx
    rw [simplexwiseExtension_apply f ht hw]
    let eval : (Coord m →ᵃ[ℝ] Coord p) →+ Coord p :=
      ⟨⟨fun B => B x, rfl⟩, fun _ _ => rfl⟩
    change _ = eval (∑ v ∈ t, (LinearMap.toAffineMap
      (LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (f v))).comp (c v))
    rw [map_sum]
    exact sum_congr rfl (fun v _ => by
      change w v • f v = c v x • f v
      rw [hc x w hw])
  · intro t ht
    rw [Finset.image_congr (fun x hx => simplexwiseExtension_vertex f (complex_face_vertex ht hx))]
    exact h t ht

open scoped Classical in
private noncomputable def vertexExtension {m p : ℕ} {K : Complex m} {N : Complex p}
    (e : K.vertices ≃ N.vertices) (x : Coord m) : Coord p :=
  if hx : x ∈ K.vertices then (e ⟨x, hx⟩).val else 0

private theorem vertexExtension_apply {m p : ℕ} {K : Complex m} {N : Complex p}
    (e : K.vertices ≃ N.vertices) {x : Coord m} (hx : x ∈ K.vertices) :
    vertexExtension e x = (e ⟨x, hx⟩).val := by
  classical
  simp only [vertexExtension, dif_pos hx]

private theorem vertexExtension_inverse {m p : ℕ} {K : Complex m} {N : Complex p}
    (e : K.vertices ≃ N.vertices) {x : Coord m} (hx : x ∈ K.vertices) :
    vertexExtension e.symm (vertexExtension e x) = x := by
  classical
  rw [vertexExtension_apply e hx, vertexExtension_apply e.symm (e ⟨x, hx⟩).property]
  exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)

private theorem vertexExtension_mapsFace {m p : ℕ} {K : Complex m} {N : Complex p}
    (e : K.vertices ≃ N.vertices)
    (he : ∀ s : Finset K.vertices, s.map (Function.Embedding.subtype _) ∈ K.faces ↔
      s.map (e.toEmbedding.trans (Function.Embedding.subtype _)) ∈ N.faces)
    {t : Finset (Coord m)} (ht : t ∈ K.faces) :
    t.image (vertexExtension e) ∈ N.faces := by
  classical
  let v : t ↪ K.vertices := ⟨fun x => ⟨x.val, complex_face_vertex ht x.property⟩,
    fun x y h => Subtype.ext (congrArg (fun z : K.vertices => z.val) h)⟩
  let s := t.attach.map v
  have hs : s.map (Function.Embedding.subtype _) = t := by
    ext x
    simp only [s, mem_map, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨y, ⟨u, _, rfl⟩, h⟩
      exact h ▸ u.property
    · intro hx
      exact ⟨v ⟨x, hx⟩, ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  have him : s.map (e.toEmbedding.trans (Function.Embedding.subtype _)) =
      t.image (vertexExtension e) := by
    ext y
    simp only [s, mem_map, Finset.mem_image, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨x, ⟨u, _, rfl⟩, rfl⟩
      exact ⟨u.val, u.property, vertexExtension_apply e (complex_face_vertex ht u.property)⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨v ⟨x, hx⟩, ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, (vertexExtension_apply e (complex_face_vertex ht hx)).symm⟩
  rw [← him]
  exact (he s).mp (hs.symm ▸ ht)

private theorem Barycentric.image_of_leftInverse {m p : ℕ}
    {t : Finset (Coord m)} {x : Coord m}
    {w : Coord m → ℝ} (hw : Barycentric t x w)
    {f : Coord m → Coord p}
    {g : Coord p → Coord m}
    (hgf : ∀ v ∈ t, g (f v) = v) :
    ∃ z, Barycentric (t.image f) (∑ v ∈ t, w v • f v) z ∧
      ∀ v ∈ t, z (f v) = w v := by
  classical
  let z := fun y => if y ∈ t.image f then w (g y) else 0
  have hval (v) (hv : v ∈ t) : z (f v) = w v := by
    simp only [z, if_pos (Finset.mem_image_of_mem f hv), hgf v hv]
  have hinj : InjOn f (t : Set (Coord m)) := by
    intro a ha b hb h
    rw [← hgf a ha, ← hgf b hb, h]
  refine ⟨z, ⟨fun y => by dsimp [z]; split <;> simp [hw.nonneg], fun y hy => if_neg hy, ?_, ?_⟩, hval⟩
  · rw [sum_image (fun _ ha _ hb h => hinj ha hb h),
      sum_congr rfl hval]
    exact hw.mass
  · rw [sum_image (fun _ ha _ hb h => hinj ha hb h)]
    exact sum_congr rfl (fun v hv => by rw [hval v hv])

private theorem simplexwiseExtension_inverse {m p : ℕ} {K : Complex m} {N : Complex p}
    {f : Coord m → Coord p}
    {g : Coord p → Coord m}
    (hf : ∀ t ∈ K.faces, t.image f ∈ N.faces)
    (hfg : ∀ v ∈ K.vertices, g (f v) = v) {x : Coord m} (hx : x ∈ K.space) :
    simplexwiseExtension N g (simplexwiseExtension K f x) = x := by
  classical
  obtain ⟨t, ht, w, hw⟩ := exists_face_barycentric hx
  have hgf (v) (hv : v ∈ t) := hfg v (complex_face_vertex ht hv)
  obtain ⟨z, hz, hval⟩ := hw.image_of_leftInverse hgf
  have he : InjOn f (t : Set (Coord m)) := by
    intro a ha b hb h
    rw [← hgf a ha, ← hgf b hb, h]
  rw [simplexwiseExtension_apply f ht hw, simplexwiseExtension_apply g (hf t ht) hz,
    sum_image (fun _ ha _ hb h => he ha hb h)]
  rw [← hw.point]
  exact sum_congr rfl (fun v hv => by rw [hval v hv, hgf v hv])

private theorem simpliciallyIsomorphic_affineMaps {m p : ℕ} {K : Complex m} {N : Complex p}
    (h : SimpliciallyIsomorphic K N) :
    ∃ (f : Coord m → Coord p)
      (g : Coord p → Coord m),
      AffineComplexMap K N f ∧ AffineComplexMap N K g ∧
      (∀ x ∈ K.space, g (f x) = x) ∧ (∀ y ∈ N.space, f (g y) = y) := by
  classical
  obtain ⟨e, he⟩ := h
  have he' (s : Finset N.vertices) :
      s.map (Function.Embedding.subtype _) ∈ N.faces ↔
        s.map (e.symm.toEmbedding.trans (Function.Embedding.subtype _)) ∈ K.faces := by
    specialize he (s.map e.symm.toEmbedding)
    rw [Finset.map_map, Finset.map_map] at he
    have hc : e.symm.toEmbedding.trans (e.toEmbedding.trans (Function.Embedding.subtype _)) =
        Function.Embedding.subtype _ := by
      ext x
      simp
    rw [hc] at he
    exact he.symm
  have hf (t) (ht : t ∈ K.faces) := vertexExtension_mapsFace e he ht
  have hg (t) (ht : t ∈ N.faces) := vertexExtension_mapsFace e.symm he' ht
  exact ⟨_, _, simplexwiseExtension_isAffineComplexMap _ hf,
    simplexwiseExtension_isAffineComplexMap _ hg,
    fun x hx => simplexwiseExtension_inverse hf (fun _ hv => vertexExtension_inverse e hv) hx,
    fun y hy => simplexwiseExtension_inverse hg (fun _ hv => vertexExtension_inverse e.symm hv) hy⟩

private theorem transport_hull_subdivision {m p : ℕ} {K M : Complex m} {N : Complex p}
    {f : Coord m → Coord p} (hf : AffineComplexMap K N f)
    (hM : IsSubdivision M K) {t : Finset (Coord m)} (ht : t ∈ M.faces) :
    f '' convexHull ℝ (t : Set (Coord m)) =
      convexHull ℝ ((t.image f : Finset _) : Set (Coord p)) := by
  obtain ⟨u, hu, htu⟩ := hM.2.2 t ht
  obtain ⟨A, hA⟩ := hf.affineOn u hu
  rw [coe_image, image_hull_eq_of_eqOn_affine (hA.mono htu)]

open scoped Classical in
private theorem transportComplex_hasFacetShelling {m p d : ℕ} {K : Complex m} {N : Complex p}
    {f : Coord m → Coord p}
    {g : Coord p → Coord m}
    (hf : AffineComplexMap K N f) (hg : AffineComplexMap N K g)
    (hgf : ∀ x ∈ K.space, g (f x) = x)
    {M : Complex m} (hM : IsSubdivision M K) (hS : HasFacetShelling M d) :
    HasFacetShelling (transportComplex hf hg hgf hM) d := by
  classical
  obtain ⟨I, lo, hI, ⟨S⟩⟩ := hS
  letI := lo
  have hface {t} (ht : t ∈ M.faces) : (t : Set (Coord m)) ⊆ K.space := by
    rw [← hM.2.1]
    exact (subset_convexHull ℝ _).trans (M.convexHull_subset_space ht)
  have hing : InjOn f K.space := fun a ha b hb e => by rw [← hgf a ha, ← hgf b hb, e]
  have hsub {t u : Finset (Coord m)}
      (ht : (t : Set (Coord m)) ⊆ K.space)
      (hu : (u : Set (Coord m)) ⊆ K.space) :
      t.image f ⊆ u.image f ↔ t ⊆ u := by
    constructor
    · intro h x hx
      obtain ⟨y, hy, e⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem f hx))
      exact hing (hu hy) (ht hx) e ▸ hy
    · exact Finset.image_subset_image
  refine ⟨I, lo, hI, ⟨{
    facet := fun i => (S.facet i).image f
    deleted := fun i => (S.deleted i).image f
    mem_faces := fun i => ⟨S.facet i, S.mem_faces i, rfl⟩
    card_facet := ?_
    covers := ?_
    deleted_subset := fun i => Finset.image_subset_image (S.deleted_subset i)
    attachment := ?_ }⟩⟩
  · intro i
    rw [Finset.card_image_of_injOn (hing.mono (hface (S.mem_faces i))), S.card_facet]
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨i, hi⟩ := S.covers t ht
    exact ⟨i, Finset.image_subset_image hi⟩
  · intro i σ hσ
    let t := (S.facet i).filter (fun x => f x ∈ σ)
    have ht : t ⊆ S.facet i := Finset.filter_subset _ _
    have htK : (t : Set (Coord m)) ⊆ K.space :=
      fun _ hx => hface (S.mem_faces i) (ht hx)
    have he : t.image f = σ := by
      ext y
      constructor
      · rintro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact (mem_filter.mp hx).2
      · intro hy
        obtain ⟨x, hx, e⟩ := Finset.mem_image.mp (hσ hy)
        exact Finset.mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, e.symm ▸ hy⟩, e⟩
    rw [← he]
    simp only [hsub htK (hface (S.mem_faces _)), S.attachment i t ht]
    constructor
    · rintro ⟨x, hx, hxt⟩
      refine ⟨f x, Finset.mem_image_of_mem _ hx, ?_⟩
      intro hh
      obtain ⟨y, hy, e⟩ := Finset.mem_image.mp hh
      exact hxt (hing (htK hy) (hface (S.mem_faces i) (S.deleted_subset i hx)) e ▸ hy)
    · rintro ⟨y, hy, hyt⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨x, hx, fun h => hyt (Finset.mem_image_of_mem _ h)⟩

open scoped Classical in
private theorem transportComplex_back_subdivision {m p : ℕ} {K : Complex m} {N : Complex p}
    {f : Coord m → Coord p}
    {g : Coord p → Coord m}
    (hf : AffineComplexMap K N f) (hg : AffineComplexMap N K g)
    (hgf : ∀ x ∈ K.space, g (f x) = x) (hfg : ∀ y ∈ N.space, f (g y) = y)
    {U : Complex m} (hU : IsSubdivision U K) {R : Complex p}
    (hR : IsSubdivision R (transportComplex hf hg hgf hU)) :
    IsSubdivision (transportComplex hg hf hfg
      (subdivision_trans hR (transportComplex_subdivision hf hg hgf hfg hU))) U := by
  classical
  let hRN := subdivision_trans hR (transportComplex_subdivision hf hg hgf hfg hU)
  have hsub := transportComplex_subdivision hg hf hfg hgf hRN
  refine ⟨hsub.1, hsub.2.1.trans hU.2.1.symm, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨_, ⟨u, hu, rfl⟩, hru⟩ := hR.2.2 r hr
  refine ⟨u, hu, ?_⟩
  rw [← transport_hull_subdivision hg hRN hr]
  have hru' : convexHull ℝ (r : Set (Coord p)) ⊆
      f '' convexHull ℝ (u : Set (Coord m)) := by
    rw [transport_hull_subdivision hf hU hu]
    exact hru
  refine (image_mono hru').trans ?_
  rw [Set.image_image]
  rintro _ ⟨x, hx, rfl⟩
  have hxK : x ∈ K.space := hU.2.1 ▸ U.convexHull_subset_space hu hx
  change g (f x) ∈ _
  rwa [hgf x hxK]

private theorem exists_shellable_subdivision_of_plHomeomorphic {m p d : ℕ}
    {C : Complex m} (hC : C.faces.Finite) {T : Complex p}
    (hT : T.faces.Finite) (hshell : HasFacetShelling T d) (hpl : PLHomeomorphic C.space T.space) :
    ∃ S : Complex m, IsSubdivision S C ∧ HasFacetShelling S d := by
  obtain ⟨K, N, hK, hN, heK, heN, hiso⟩ := hpl
  obtain ⟨U, hUC, hUK, _⟩ := exists_common_subdivision hC hK heK.symm
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := simpliciallyIsomorphic_affineMaps hiso
  let V := transportComplex hf hg hgf hUK
  have hVN : IsSubdivision V N := transportComplex_subdivision hf hg hgf hfg hUK
  obtain ⟨R, _, hRV, hstep⟩ := exists_common_subdivision hT hVN.1 (hVN.2.1.trans heN).symm
  have hRN := subdivision_trans hRV hVN
  let S := transportComplex hg hf hfg hRN
  have hSU : IsSubdivision S U := transportComplex_back_subdivision hf hg hgf hfg hUK hRV
  exact ⟨S, subdivision_trans hSU hUC,
    transportComplex_hasFacetShelling hg hf hfg hRN (hstep.hasFacetShelling hshell)⟩

private theorem exists_shellable_subdivision {m d : ℕ} {C : Complex m} (hC : C.faces.Finite)
    (hpl : PLHomeomorphic C.space (stdSimplex ℝ (Fin (d + 1))) ∨
      PLHomeomorphic C.space (simplexBoundary (d + 2))) :
    ∃ S : Complex m, IsSubdivision S C ∧ HasFacetShelling S d := by
  rcases hpl with hb | hs
  · obtain ⟨T, hT, he, ht⟩ := stdSimplex_has_shelling d
    exact exists_shellable_subdivision_of_plHomeomorphic hC hT ht (he.symm ▸ hb)
  · obtain ⟨T, hT, he, ht⟩ := simplexBoundary_has_shelling d
    exact exists_shellable_subdivision_of_plHomeomorphic hC hT ht (he.symm ▸ hs)

open scoped Classical in
private noncomputable def complexWeight {m : ℕ} (K : Complex m)
    (v x : Coord m) : ℝ :=
  if hx : x ∈ K.space then (exists_face_barycentric hx).choose_spec.2.choose v else 0

private theorem complexWeight_eq {m : ℕ} {K : Complex m}
    {t : Finset (Coord m)} (ht : t ∈ K.faces)
    {x : Coord m} {w : Coord m → ℝ} (hw : Barycentric t x w)
    (v : Coord m) : complexWeight K v x = w v := by
  classical
  have hx := K.convexHull_subset_space ht hw.mem_convexHull
  simp only [complexWeight, dif_pos hx]
  exact congrFun (barycentric_weights_eq (exists_face_barycentric hx).choose_spec.1 ht
    (exists_face_barycentric hx).choose_spec.2.choose_spec hw) v

open scoped Classical in
private theorem exists_shelling_with_maximal_weight {m d : ℕ} {K M : Complex m}
    (hK : K.faces.Finite) (hM : IsSubdivision M K) (hS : HasFacetShelling M d) :
    ∃ L : Complex m, IsSubdivision L K ∧ HasFacetShelling L d ∧
      ∀ t ∈ L.faces, ∃ u ∈ K.faces,
        convexHull ℝ (t : Set (Coord m)) ⊆
          convexHull ℝ (u : Set (Coord m)) ∧
        ∃ a ∈ u, ∀ x ∈ convexHull ℝ (t : Set (Coord m)),
          ∀ v ∈ u, complexWeight K v x ≤ complexWeight K a x := by
  classical
  let mk : K.vertices → K.faces := fun v => ⟨{v.val}, K.mem_vertices.mp v.property⟩
  letI : Finite K.faces := hK.to_subtype
  letI : Finite K.vertices := Finite.of_injective mk (fun x y h => by
    have he : ({x.val} : Finset _) = {y.val} := congrArg Subtype.val h
    exact Subtype.ext (Finset.singleton_injective he))
  let G := fun a : K.vertices × K.vertices => fun x =>
    complexWeight K a.1.val x - complexWeight K a.2.val x
  have hG (a : K.vertices × K.vertices) : simplexwiseAffine K (G a) := by
    intro t ht
    obtain ⟨c, hc⟩ := simplex_affine_weights (K.indep ht)
    refine ⟨c a.1.val - c a.2.val, ?_⟩
    intro x hx
    obtain ⟨w, hw⟩ := barycentric_exists hx
    simp [G, complexWeight_eq ht hw, hc x w hw, AffineMap.coe_sub]
  obtain ⟨L, hLM, hStep, hcuts⟩ :=
    exists_simultaneously_separated_subdivision hM.1 (finite_range G)
      (by
        intro g hg
        obtain ⟨a, rfl⟩ := mem_range.mp hg
        exact simplexwiseAffine_of_subdivision hM (hG a))
  have hLK := subdivision_trans hLM hM
  refine ⟨L, hLK, hStep.hasFacetShelling hS, fun t ht => ?_⟩
  obtain ⟨u, hu, htu⟩ := hLK.2.2 t ht
  obtain ⟨x, q, hq, hqpos⟩ := positiveBarycentric_exists (L.nonempty_of_mem_faces ht)
  obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image u (fun v => complexWeight K v x)
    (K.nonempty_of_mem_faces hu)
  refine ⟨u, hu, htu, a, ha, fun y hy v hv => ?_⟩
  let b : K.vertices × K.vertices :=
    (⟨a, complex_face_vertex hu ha⟩, ⟨v, complex_face_vertex hu hv⟩)
  obtain ⟨A, hA⟩ := simplexwiseAffine_of_subdivision hLK (hG b) t ht
  have hn : 0 ≤ G b x := sub_nonneg.mpr (hamax v hv)
  have hs : ¬ crossesCut (G b) t := hcuts _ (mem_range_self b) t ht
  have hsign := hq.nonneg_on_face_of_nonneg hqpos hA hs hn
  obtain ⟨w, hw⟩ := barycentric_exists hy
  have hsignY : 0 ≤ G b y := by
    rw [hA hy, hw.affine_apply]
    exact sum_nonneg fun z hz => mul_nonneg (hw.nonneg z)
      (by rw [← hA (subset_convexHull ℝ _ hz)]; exact hsign z hz)
  exact sub_nonneg.mp hsignY

private theorem transverse_weight_le_max {m : ℕ} {K : Complex m}
    {s t u : Finset (Coord m)} (ht : t ∈ K.faces)
    (hst : s ⊆ t) (hu : u ∈ (linkComplex K s).faces)
    {D : Set (Coord m)} (hD : D ⊆ convexHull ℝ (u : Set (Coord m)))
    {a : Coord m} (ha : a ∈ u)
    (hMax : ∀ x ∈ D, ∀ v ∈ u, complexWeight (linkComplex K s) v x ≤ complexWeight (linkComplex K s) a x)
    {x : Coord m} {w : Coord m → ℝ}
    (hw : Barycentric t x w) (hdir : HasTransverseDirection s x w D) :
    ∀ v ∉ s, w v ≤ w a := by
  classical
  intro v hvs
  by_cases hm : transverseMass s w = 0
  · rw [transverse_zero_weights hw hst hm v hvs]
    exact hw.nonneg a
  · obtain ⟨hface, hb⟩ := transverse_direction_weights hw hst ht hm
    have hdz := hdir.resolve_left hm
    obtain ⟨q, hq⟩ := barycentric_exists (hD hdz)
    have he := barycentric_weights_eq hface hu hb hq
    have htpos : 0 < transverseMass s w := lt_of_le_of_ne (by
      rw [transverseMass_eq hw hst]
      exact sum_nonneg fun v _ => hw.nonneg v) (Ne.symm hm)
    have has : a ∉ s := fun h => (Finset.disjoint_left.mp hu.2.1) h ha
    by_cases hvu : v ∈ u
    · have h := hMax _ hdz v hvu
      rw [complexWeight_eq hu hq, complexWeight_eq hu hq, ← he] at h
      simp only [if_neg hvs, if_neg has] at h
      exact (div_le_div_iff_of_pos_right htpos).mp h
    · have h := congrFun he v
      rw [if_neg hvs, hq.zero_off v hvu, div_eq_zero_iff] at h
      rw [h.resolve_right hm]
      exact hw.nonneg a

private theorem threshold_maximum_inequality {m : ℕ} {K : Complex m}
    {s t u : Finset (Coord m)} (ht : t ∈ K.faces)
    (hst : s ⊆ t) (hu : u ∈ (linkComplex K s).faces)
    {D : Set (Coord m)} (hD : D ⊆ convexHull ℝ (u : Set (Coord m)))
    {a : Coord m} (ha : a ∈ u)
    (hMax : ∀ x ∈ D, ∀ v ∈ u, complexWeight (linkComplex K s) v x ≤ complexWeight (linkComplex K s) a x)
    {x : Coord m} {w : Coord m → ℝ}
    (hw : Barycentric t x w) (hdir : HasTransverseDirection s x w D) {ε : ℝ} :
    FitsThreshold ε s w ↔ (∀ v ∈ s, ε ≤ w v) ∧ w a ≤ ε := by
  constructor
  · intro h
    exact ⟨h.1, h.2 a (fun h => (Finset.disjoint_left.mp hu.2.1) h ha)⟩
  · intro h
    exact ⟨h.1, fun v hv => (transverse_weight_le_max ht hst hu hD ha hMax hw hdir v hv).trans h.2⟩

private theorem complexWeight_affineOn {m : ℕ} {K : Complex m}
    {u : Finset (Coord m)} (hu : u ∈ K.faces) (a : Coord m) :
    ∃ c : Coord m →ᵃ[ℝ] ℝ,
      EqOn (complexWeight K a) c (convexHull ℝ (u : Set (Coord m))) := by
  obtain ⟨c, hc⟩ := simplex_affine_weights (K.indep hu)
  refine ⟨c a, fun x hx => ?_⟩
  obtain ⟨w, hw⟩ := barycentric_exists hx
  rw [complexWeight_eq hu hw, hc x w hw]

open scoped Classical in
private theorem Barycentric.join_of_coefficients {m : ℕ}
    {s u : Finset (Coord m)} (hsu : Disjoint s u)
    {z : Coord m} {q : Coord m → ℝ} (hq : Barycentric u z q)
    {A : Coord m → ℝ} (hA : ∀ i ∈ s, 0 ≤ A i) {r : ℝ} (hr : 0 ≤ r)
    (hMass : (∑ v ∈ s, A v) + r = 1) :
    Barycentric (s ∪ u) ((∑ v ∈ s, A v • v) + r • z)
      (fun v => if v ∈ s then A v else r * q v) := by
  have hnot (v) (hv : v ∈ u) : v ∉ s := fun hs => (Finset.disjoint_left.mp hsu) hs hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    split
    · exact hA v ‹_›
    · exact mul_nonneg hr (hq.nonneg v)
  · intro v hv
    rw [if_neg (fun hs => hv (Finset.mem_union_left u hs)),
      hq.zero_off v (fun hu => hv (Finset.mem_union_right s hu)), mul_zero]
  · rw [sum_union hsu,
      sum_congr rfl (fun v hv => if_pos hv),
      sum_congr rfl (fun v hv => if_neg (hnot v hv)), ← mul_sum, hq.mass,
      mul_one, hMass]
  · rw [sum_union hsu]
    congr 1
    · exact sum_congr rfl fun v hv => by rw [if_pos hv]
    · calc
        _ = ∑ v ∈ u, r • (q v • v) :=
          sum_congr rfl fun v hv => by rw [if_neg (hnot v hv), smul_smul]
        _ = r • z := by rw [← smul_sum, hq.point]

private def SectorCoordinates {m : ℕ} (K : Complex m) (ε : ℝ)
    (s σ : Finset (Coord m)) (a x : Coord m)
    (A B : Coord m → ℝ) : Prop :=
  (∀ v ∈ s, ε ≤ A v) ∧ (∀ z ∈ σ, 0 ≤ B z) ∧
  (∑ v ∈ s, A v) + (∑ z ∈ σ, B z) = 1 ∧
  (∑ z ∈ σ, B z * complexWeight (linkComplex K s) a z) ≤ ε ∧
  (∑ v ∈ s, A v • v) + (∑ z ∈ σ, B z • z) = x ∧
  (∀ v ∈ s, A v = complexWeight K v x)

open scoped Classical in
private theorem thresholdSector_of_parameters {m : ℕ} {K : Complex m}
    {s u σ : Finset (Coord m)} (hu : u ∈ (linkComplex K s).faces)
    (hD : convexHull ℝ (σ : Set (Coord m)) ⊆
      convexHull ℝ (u : Set (Coord m)))
    {a : Coord m} (ha : a ∈ u)
    (hMax : ∀ z ∈ convexHull ℝ (σ : Set (Coord m)), ∀ v ∈ u,
      complexWeight (linkComplex K s) v z ≤ complexWeight (linkComplex K s) a z)
    {ε : ℝ} (hε : 0 < ε)
    {A B : Coord m → ℝ}
    (hA : ∀ v ∈ s, ε ≤ A v) (hB : ∀ z ∈ σ, 0 ≤ B z)
    (hsum : (∑ v ∈ s, A v) + (∑ z ∈ σ, B z) = 1)
    (hcap : (∑ z ∈ σ, B z * complexWeight (linkComplex K s) a z) ≤ ε) :
    let x := (∑ v ∈ s, A v • v) + (∑ z ∈ σ, B z • z)
    x ∈ thresholdSector K ε s (convexHull ℝ (σ : Set (Coord m))) ∧
      ∀ v ∈ s, A v = complexWeight K v x := by
  dsimp only
  let D := convexHull ℝ (σ : Set (Coord m))
  have hst : s ⊆ s ∪ u := Finset.subset_union_left
  have has : a ∉ s := fun hs => (Finset.disjoint_left.mp hu.2.1) hs ha
  obtain ⟨c, hc⟩ := complexWeight_affineOn hu a
  let r := ∑ z ∈ σ, B z
  have hr : 0 ≤ r := sum_nonneg hB
  have hrepr : ∃ z ∈ convexHull ℝ (u : Set (Coord m)),
      (r = 0 ∨ z ∈ D) ∧ r • z = ∑ y ∈ σ, B y • y ∧
      r * complexWeight (linkComplex K s) a z =
        ∑ y ∈ σ, B y * complexWeight (linkComplex K s) a y := by
    by_cases hz : r = 0
    · have hzero := (sum_eq_zero_iff_of_nonneg hB).mp hz
      refine ⟨a, subset_convexHull ℝ _ ha, Or.inl hz, ?_, ?_⟩
      ·
        rw [hz, zero_smul, sum_eq_zero (fun v hv => by rw [hzero v hv, zero_smul])]
      · rw [hz, zero_mul, sum_eq_zero (fun v hv => by rw [hzero v hv, zero_mul])]
    · let b := fun y => if y ∈ σ then B y / r else 0
      let z := ∑ v ∈ σ, b v • v
      have hb : Barycentric σ z b := by
        refine ⟨?_, fun y hy => if_neg hy, ?_, rfl⟩
        · intro y
          by_cases hy : y ∈ σ
          · rw [show b y = _ from if_pos hy]
            exact div_nonneg (hB y hy) hr
          · simp [b, hy]
        · rw [sum_congr rfl (fun v hv => if_pos hv), ← sum_div]
          exact div_self hz
      have hzD : z ∈ D := hb.mem_convexHull
      refine ⟨z, hD hzD, Or.inr hzD, ?_, ?_⟩
      · rw [show z = _ from hb.point.symm, smul_sum]
        apply sum_congr rfl
        intro v hv
        rw [smul_smul, show b v = _ from if_pos hv, mul_div_cancel₀ _ hz]
      · rw [hc (hD hzD), hb.affine_apply c, mul_sum]
        apply sum_congr rfl
        intro v hv
        rw [show b v = _ from if_pos hv, ← mul_assoc, mul_div_cancel₀ _ hz,
          ← hc (hD (subset_convexHull ℝ _ hv))]
  obtain ⟨z, hzu, hzD, hpoint, hval⟩ := hrepr
  obtain ⟨q, hq⟩ := barycentric_exists hzu
  let w := fun v => if v ∈ s then A v else r * q v
  have hw := hq.join_of_coefficients hu.2.1 (fun v hv => hε.le.trans (hA v hv)) hr hsum
  have hdir :
      HasTransverseDirection s ((∑ v ∈ s, A v • v) + r • z) w D := by
    have hAeq (v) (hv : v ∈ s) : w v = A v := if_pos hv
    have hm : transverseMass s w = r := by
      unfold transverseMass
      rw [sum_congr rfl hAeq]
      linarith
    by_cases hz : r = 0
    · exact Or.inl (hm.trans hz)
    · right
      unfold transverseVector
      have he : (∑ v ∈ s, w v • v) = ∑ v ∈ s, A v • v :=
        sum_congr rfl fun v hv => by rw [hAeq v hv]
      rw [hm, he, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hz, one_smul]
      exact hzD.resolve_left hz
  have hfit := (threshold_maximum_inequality hu.2.2 hst hu hD ha hMax hw hdir).mpr (by
    refine ⟨fun v hv => (if_pos hv : w v = A v).symm ▸ hA v hv, ?_⟩
    change (if a ∈ s then A a else r * q a) ≤ ε
    rw [if_neg has, ← complexWeight_eq hu hq a, hval]
    exact hcap)
  rw [← hpoint]
  refine ⟨⟨s ∪ u, hu.2.2, w, hw, hfit, hdir⟩, fun v hv => ?_⟩
  rw [complexWeight_eq hu.2.2 hw, if_pos hv]

open scoped Classical in
private theorem thresholdSector_join_coordinates {m : ℕ} {K : Complex m}
    {s u σ : Finset (Coord m)} (hu : u ∈ (linkComplex K s).faces)
    (hD : convexHull ℝ (σ : Set (Coord m)) ⊆
      convexHull ℝ (u : Set (Coord m)))
    {a : Coord m} (ha : a ∈ u)
    (hMax : ∀ z ∈ convexHull ℝ (σ : Set (Coord m)), ∀ v ∈ u,
      complexWeight (linkComplex K s) v z ≤ complexWeight (linkComplex K s) a z)
    {ε : ℝ} (hε : 0 < ε) {x : Coord m} :
    x ∈ thresholdSector K ε s (convexHull ℝ (σ : Set (Coord m))) ↔
      ∃ A B, SectorCoordinates K ε s σ a x A B := by
  let D := convexHull ℝ (σ : Set (Coord m))
  have hst : s ⊆ s ∪ u := Finset.subset_union_left
  have has : a ∉ s := fun hs => (Finset.disjoint_left.mp hu.2.1) hs ha
  obtain ⟨c, hc⟩ := complexWeight_affineOn hu a
  constructor
  · intro hx
    have hxt := thresholdSector_subset_simplex hε hu hD hx
    obtain ⟨t, ht, w, hw, hfit, hdir⟩ := hx
    obtain ⟨q, hq⟩ := barycentric_exists hxt
    have heq := barycentric_weights_eq ht hu.2.2 hw hq
    subst q
    have hweights (v) (_ : v ∈ s) : w v = complexWeight K v x :=
      (complexWeight_eq ht hw v).symm
    let r := transverseMass s w
    have hr : 0 ≤ r := by
      dsimp [r]
      rw [transverseMass_eq hq hst]
      exact sum_nonneg fun v _ => hq.nonneg v
    by_cases hz : r = 0
    · refine ⟨w, 0, hfit.1, by simp, ?_, by simpa using hε.le, ?_, hweights⟩
      · have hm := hz
        simp only [r, transverseMass, sub_eq_zero] at hm
        simpa using hm.symm
      · have hm := transverseVector_eq hq hst
        have hv : ∀ v ∈ (s ∪ u) \ s, w v • v = 0 := by
          intro v hv
          rw [transverse_zero_weights hq hst hz v (Finset.mem_sdiff.mp hv).2, zero_smul]
        rw [sum_eq_zero hv, transverseVector, sub_eq_zero] at hm
        simpa using hm.symm
    · let z := r⁻¹ • transverseVector s x w
      have hzD : z ∈ D := hdir.resolve_left hz
      obtain ⟨b, hb⟩ := barycentric_exists hzD
      obtain ⟨hl, hqz⟩ := transverse_direction_weights hq hst hu.2.2 hz
      have hwz : complexWeight (linkComplex K s) a z = w a / r := by
        rw [complexWeight_eq hl hqz, if_neg has]
      have he (y) (hy : y ∈ σ) : complexWeight (linkComplex K s) a y = c y :=
        hc (hD (subset_convexHull ℝ _ hy))
      refine ⟨w, fun p => r * b p, hfit.1, fun p _ => mul_nonneg hr (hb.nonneg p), ?_, ?_, ?_, hweights⟩
      · rw [← mul_sum, hb.mass, mul_one]
        dsimp [r, transverseMass]
        ring
      · rw [sum_congr rfl (fun p hp => by rw [he p hp, mul_assoc]), ← mul_sum,
          ← hb.affine_apply c, ← hc (hD hzD), hwz, mul_div_cancel₀ _ hz]
        exact hfit.2 a has
      · have hsum : (∑ p ∈ σ, (r * b p) • p) = r • z := by
          calc
            _ = ∑ p ∈ σ, r • (b p • p) :=
              sum_congr rfl fun p _ => (smul_smul r (b p) p).symm
            _ = r • z := by rw [← smul_sum, hb.point]
        rw [hsum]
        change _ + r • (r⁻¹ • _) = _
        rw [smul_smul, mul_inv_cancel₀ hz, one_smul, transverseVector]
        abel
  · rintro ⟨A, B, hA, hB, hsum, hcap, rfl, _⟩
    exact (thresholdSector_of_parameters hu hD ha hMax hε hA hB hsum hcap).1

private theorem thresholdWall_at_sector {m : ℕ} {K : Complex m} {ε : ℝ}
    {s : Finset (Coord m)} {D : Set (Coord m)}
    {x : Coord m} (hx : x ∈ thresholdSector K ε s D) :
    x ∈ thresholdWall K ε s ↔ ∃ v ∈ s, complexWeight K v x = ε := by
  obtain ⟨t, ht, w, hw, hfit, _⟩ := hx
  constructor
  · rintro ⟨u, hu, q, hq, _, v, hv, he⟩
    exact ⟨v, hv, (complexWeight_eq hu hq v).trans he⟩
  · rintro ⟨v, hv, he⟩
    exact ⟨t, ht, w, hw, hfit, v, hv, (complexWeight_eq ht hw v).symm.trans he⟩

open scoped Classical in
private theorem SectorCoordinates.erase_iff {m : ℕ} {K : Complex m} {ε : ℝ}
    {s σ : Finset (Coord m)} {a x z : Coord m}
    {A B : Coord m → ℝ} (hz : z ∈ σ) (hB : B z = 0) :
    SectorCoordinates K ε s (σ.erase z) a x A B ↔ SectorCoordinates K ε s σ a x A B := by
  have hsum {U : Type} [AddCommMonoid U] (f : Coord m → U)
      (hf : f z = 0) : (∑ y ∈ σ.erase z, f y) = ∑ y ∈ σ, f y := by
    have h := Finset.sum_erase_add _ f hz
    rwa [hf, add_zero] at h
  have h1 := hsum B hB
  have h2 := hsum (fun y => B y * complexWeight (linkComplex K s) a y) (by simp [hB])
  have h3 := hsum (fun y => B y • y) (by simp [hB])
  unfold SectorCoordinates
  rw [h1, h2, h3]
  have hn : (∀ y ∈ σ.erase z, 0 ≤ B y) ↔ ∀ y ∈ σ, 0 ≤ B y := by
    constructor
    · intro h y hy
      by_cases hyz : y = z
      · simp [hyz, hB]
      · exact h y (mem_erase.mpr ⟨hyz, hy⟩)
    · exact fun h y hy => h y (Finset.mem_of_mem_erase hy)
  rw [hn]

open scoped Classical in
private theorem thresholdSector_erase_coordinates {m : ℕ} {K : Complex m}
    {s u σ : Finset (Coord m)} (hu : u ∈ (linkComplex K s).faces)
    (hD : convexHull ℝ (σ : Set (Coord m)) ⊆
      convexHull ℝ (u : Set (Coord m)))
    {a : Coord m} (ha : a ∈ u)
    (hMax : ∀ y ∈ convexHull ℝ (σ : Set (Coord m)), ∀ v ∈ u,
      complexWeight (linkComplex K s) v y ≤ complexWeight (linkComplex K s) a y)
    {ε : ℝ} (hε : 0 < ε) {x z : Coord m} (hz : z ∈ σ) :
    x ∈ thresholdSector K ε s (convexHull ℝ ((σ.erase z : Finset _) : Set (Coord m))) ↔
      ∃ A B, SectorCoordinates K ε s σ a x A B ∧ B z = 0 := by
  have hs : convexHull ℝ ((σ.erase z : Finset _) : Set (Coord m)) ⊆
      convexHull ℝ (σ : Set (Coord m)) :=
    convexHull_mono (coe_subset.mpr (erase_subset _ _))
  rw [thresholdSector_join_coordinates hu (hs.trans hD) ha (fun y hy => hMax y (hs hy)) hε]
  constructor
  · rintro ⟨A, B, h⟩
    let B' := fun y => if y = z then 0 else B y
    have hz' : B' z = 0 := if_pos rfl
    have he (y) (hy : y ∈ σ.erase z) : B' y = B y := if_neg (mem_erase.mp hy).1
    have h' : SectorCoordinates K ε s (σ.erase z) a x A B' := by
      obtain ⟨hA, hB, hm, hc, hp, hw⟩ := h
      refine ⟨hA, fun y hy => (he y hy).symm ▸ hB y hy, ?_, ?_, ?_, hw⟩
      · rw [sum_congr rfl he]
        exact hm
      · rw [sum_congr rfl (fun y hy => by rw [he y hy])]
        exact hc
      · have hsum : (∑ y ∈ σ.erase z, B' y • y) = ∑ y ∈ σ.erase z, B y • y :=
          sum_congr rfl fun y hy => by rw [he y hy]
        rwa [hsum]
    exact ⟨A, B', (SectorCoordinates.erase_iff hz hz').mp h', hz'⟩
  · rintro ⟨A, B, h, hz'⟩
    exact ⟨A, B, (SectorCoordinates.erase_iff hz hz').mpr h⟩

open scoped Classical in
private theorem thresholdSector_attachment_coordinates {m : ℕ} {K : Complex m}
    {s u σ : Finset (Coord m)} (hu : u ∈ (linkComplex K s).faces)
    (hD : convexHull ℝ (σ : Set (Coord m)) ⊆
      convexHull ℝ (u : Set (Coord m)))
    {a : Coord m} (ha : a ∈ u)
    (hMax : ∀ y ∈ convexHull ℝ (σ : Set (Coord m)), ∀ v ∈ u,
      complexWeight (linkComplex K s) v y ≤ complexWeight (linkComplex K s) a y)
    {ε : ℝ} (hε : 0 < ε) {x : Coord m}
    {D : Finset (Coord m)} (hDσ : D ⊆ σ) :
    x ∈ (thresholdSector K ε s (convexHull ℝ (σ : Set (Coord m))) ∩
          thresholdWall K ε s) ∪
        (⋃ z ∈ D, thresholdSector K ε s
          (convexHull ℝ ((σ.erase z : Finset _) : Set (Coord m)))) ↔
      ∃ A B, SectorCoordinates K ε s σ a x A B ∧
        ((∃ v ∈ s, A v = ε) ∨ ∃ z ∈ D, B z = 0) := by
  constructor
  · intro hx
    rcases hx with ⟨h, hw⟩ | h
    · obtain ⟨A, B, hC⟩ := (thresholdSector_join_coordinates hu hD ha hMax hε).mp h
      obtain ⟨v, hv, he⟩ := (thresholdWall_at_sector h).mp hw
      exact ⟨A, B, hC, Or.inl ⟨v, hv, (hC.2.2.2.2.2 v hv).trans he⟩⟩
    · obtain ⟨z, hz, h⟩ := mem_iUnion₂.mp h
      obtain ⟨A, B, hC, hb⟩ := (thresholdSector_erase_coordinates hu hD ha hMax hε (hDσ hz)).mp h
      exact ⟨A, B, hC, Or.inr ⟨z, hz, hb⟩⟩
  · rintro ⟨A, B, hC, (⟨v, hv, he⟩ | ⟨z, hz, he⟩)⟩
    · have h := (thresholdSector_join_coordinates hu hD ha hMax hε).mpr ⟨A, B, hC⟩
      exact Or.inl ⟨h, (thresholdWall_at_sector h).mpr ⟨v, hv, (hC.2.2.2.2.2 v hv).symm.trans he⟩⟩
    · exact Or.inr (mem_iUnion₂.mpr ⟨z, hz,
        (thresholdSector_erase_coordinates hu hD ha hMax hε (hDσ hz)).mpr ⟨A, B, hC, he⟩⟩)

open scoped Classical in
private theorem barycentric_vertex {m : ℕ} {t : Finset (Coord m)}
    {v : Coord m} (hv : v ∈ t) :
    Barycentric t v (fun u => if u = v then 1 else 0) := by
  refine ⟨fun u => by split <;> norm_num, ?_, ?_, ?_⟩
  · intro u hu
    change (if u = v then (1 : ℝ) else 0) = 0
    exact if_neg (fun (e : u = v) => hu (e.symm ▸ hv))
  · rw [Finset.sum_ite_eq', if_pos hv]
  · simp only [ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq', if_pos hv]

open scoped Classical in
private theorem transverseJoin_independent {m : ℕ} {K : Complex m}
    {s u σ : Finset (Coord m)} (hu : u ∈ (linkComplex K s).faces)
    (hD : convexHull ℝ (σ : Set (Coord m)) ⊆
      convexHull ℝ (u : Set (Coord m)))
    (hi : AffineIndependent ℝ ((↑) : σ → Coord m)) :
    Disjoint s σ ∧ AffineIndependent ℝ ((↑) : (s ∪ σ : Finset _) → Coord m) := by
  have hdu : Disjoint s u := hu.2.1
  have hd : Disjoint s σ := Finset.disjoint_left.mpr (by
    intro v hv hvσ
    exact (Finset.disjoint_left.mp hdu) hv
      ((K.vertex_mem_convexHull_iff (complex_face_vertex hu.2.2 (Finset.mem_union_left u hv)) hu.1).mp
        (hD (subset_convexHull ℝ _ hvσ))))
  refine ⟨hd, ?_⟩
  obtain ⟨c, hc⟩ := simplex_affine_weights (K.indep hu.2.2)
  obtain ⟨b, hb⟩ := simplex_affine_weights hi
  let f (i : (s ∪ σ : Finset _)) : Coord m →ᵃ[ℝ] ℝ :=
    if (i : Coord m) ∈ s then c i else ∑ v ∈ u, b i v • c v
  let F := AffineMap.pi f
  have hf (i j : (s ∪ σ : Finset _)) : f i j = if i = j then 1 else 0 := by
    have he : ((i : Coord m) = (j : Coord m)) ↔ i = j :=
      Subtype.coe_inj
    have hsum (x : Coord m) :
        (∑ v ∈ u, b i v • c v) x = ∑ v ∈ u, b i v * c v x := by
      let ev : (Coord m →ᵃ[ℝ] ℝ) →+ ℝ :=
        ⟨⟨fun g => g x, rfl⟩, fun _ _ => rfl⟩
      change ev (∑ v ∈ u, b i v • c v) = _
      rw [map_sum]
      rfl
    by_cases hj : (j : Coord m) ∈ s
    · have hcv (v : Coord m) :
          c v j = if v = (j : Coord m) then 1 else 0 :=
        hc _ _ (barycentric_vertex (Finset.mem_union_left u hj)) v
      by_cases hi' : (i : Coord m) ∈ s
      · simp only [f, if_pos hi']
        simp only [hcv, he]
      · have hne : i ≠ j := fun h => hi' (h.symm ▸ hj)
        simp only [f, if_neg hi']
        rw [hsum, if_neg hne]
        apply sum_eq_zero
        intro v hv
        have hvj : v ≠ (j : Coord m) :=
          fun h => (Finset.disjoint_left.mp hdu) (h.symm ▸ hj) hv
        rw [hcv, if_neg hvj, mul_zero]
    · have hjσ : (j : Coord m) ∈ σ :=
        (Finset.mem_union.mp j.property).resolve_left hj
      obtain ⟨q, hq⟩ := barycentric_exists (hD (subset_convexHull ℝ _ hjσ))
      have hcq (v : Coord m) : c v j = q v :=
        hc _ _ (hq.mono Finset.subset_union_right) v
      by_cases hi' : (i : Coord m) ∈ s
      · have hne : i ≠ j := fun h => hj (h ▸ hi')
        simp only [f, if_pos hi']
        rw [hcq, if_neg hne, hq.zero_off _
          (fun h => (Finset.disjoint_left.mp hdu) hi' h)]
      · simp only [f, if_neg hi']
        rw [hsum]
        have heval := hq.affine_apply (b i)
        simp only [hb _ _ (barycentric_vertex hjσ) i, he] at heval
        rw [heval]
        apply sum_congr rfl
        intro v hv
        rw [hcq, mul_comm]
  apply AffineIndependent.of_comp F
  have hF : F ∘ ((↑) : (s ∪ σ : Finset _) → Coord m) =
      fun j => Pi.single j (1 : ℝ) := by
    funext j i
    change f i j = _
    rw [hf, Pi.single_apply, eq_comm]
  rw [hF]
  exact (Pi.linearIndependent_single_one _ ℝ).affineIndependent

private theorem maximal_transverse_weight_pos {m : ℕ} {K : Complex m}
    {s u : Finset (Coord m)} (hu : u ∈ (linkComplex K s).faces)
    {z a : Coord m} (hz : z ∈ convexHull ℝ (u : Set (Coord m)))
    (hMax : ∀ v ∈ u, complexWeight (linkComplex K s) v z ≤ complexWeight (linkComplex K s) a z) :
    (u.card : ℝ)⁻¹ ≤ complexWeight (linkComplex K s) a z := by
  obtain ⟨w, hw⟩ := barycentric_exists hz
  have hsum := sum_le_sum (fun v hv => (complexWeight_eq hu hw v) ▸ hMax v hv)
  rw [hw.mass, sum_const, nsmul_eq_mul] at hsum
  have hc : 0 < (u.card : ℝ) := by
    exact_mod_cast card_pos.mpr ((linkComplex K s).nonempty_of_mem_faces hu)
  rw [← one_div, div_le_iff₀ hc, mul_comm]
  exact hsum

private theorem clipped_sector_separates_vertices {m n : ℕ} {K : Complex m}
    (hK : IsPLManifold n K) {s u : Finset (Coord m)}
    (hu : u ∈ (linkComplex K s).faces)
    {z a : Coord m} (hz : z ∈ convexHull ℝ (u : Set (Coord m)))
    (hMax : ∀ v ∈ u, complexWeight (linkComplex K s) v z ≤ complexWeight (linkComplex K s) a z)
    {ε : ℝ} (hε : 0 < ε) (hsmall : (n + 1 : ℝ) * ε < 1) :
    ε < (1 - (s.card : ℝ) * ε) * complexWeight (linkComplex K s) a z := by
  have hc := pure_card_le hK hu.2.2
  rw [card_union_of_disjoint hu.2.1] at hc
  have hc' : (s.card : ℝ) + (u.card : ℝ) ≤ n + 1 := by exact_mod_cast hc
  have hs : ((s.card : ℝ) + (u.card : ℝ)) * ε < 1 :=
    (mul_le_mul_of_nonneg_right hc' hε.le).trans_lt hsmall
  have hp : 0 < (u.card : ℝ) := by
    exact_mod_cast card_pos.mpr ((linkComplex K s).nonempty_of_mem_faces hu)
  have hε' : ε * (u.card : ℝ) < 1 - (s.card : ℝ) * ε := by nlinarith
  have hr : 0 ≤ 1 - (s.card : ℝ) * ε := le_trans (mul_nonneg hε.le hp.le) hε'.le
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (maximal_transverse_weight_pos hu hz hMax) hr)
  rw [← div_eq_mul_inv, lt_div_iff₀ hp]
  exact hε'

private def PureComplex {m : ℕ} (n : ℕ) (K : Complex m) : Prop :=
  ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = n + 1

private theorem PureComplex.card_le {m n : ℕ} {K : Complex m}
    (hK : PureComplex n K) {s} (hs : s ∈ K.faces) : s.card ≤ n + 1 := by
  obtain ⟨t, _, hst, ht⟩ := hK s hs
  exact ht ▸ Finset.card_le_card hst

private def incidentFacets {m : ℕ} (n : ℕ) (K : Complex m)
    (s : Finset (Coord m)) : Set (Finset (Coord m)) :=
  {t | t ∈ K.faces ∧ s ⊆ t ∧ t.card = n + 1}

private theorem linkSpace_ridge {m n : ℕ} {K : Complex m}
    (hK : ∀ t ∈ K.faces, t.card ≤ n + 1) {s : Finset (Coord m)}
    (hs : s.card = n) : linkSpace K s = {v | v ∉ s ∧ insert v s ∈ K.faces} := by
  classical
  ext x
  unfold linkSpace
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
    have htotal := hK _ ht.2.2
    rw [card_union_of_disjoint ht.2.1, hs] at htotal
    have hpos := card_pos.mpr (K.nonempty_of_mem_faces ht.1)
    obtain ⟨v, rfl⟩ := card_eq_one.mp (show t.card = 1 by omega)
    have hxv : x = v := by simpa using hxt
    subst x
    refine ⟨fun hv => (Finset.disjoint_left.mp ht.2.1) hv (Finset.mem_singleton_self _), ?_⟩
    simpa [Finset.union_comm] using ht.2.2
  · rintro ⟨hxs, hx⟩
    have ht := K.down_closed hx (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
      (Finset.singleton_nonempty x)
    have hdis : Disjoint s ({x} : Finset _) := by
      exact Finset.disjoint_left.mpr fun v hv hvx => hxs ((Finset.mem_singleton.mp hvx) ▸ hv)
    exact mem_iUnion₂.mpr ⟨{x}, ⟨ht, hdis, by simpa [Finset.union_comm] using hx⟩, by simp⟩

private theorem ridge_encard_eq {m n : ℕ} {K : Complex m}
    (hK : ∀ t ∈ K.faces, t.card ≤ n + 1) {s : Finset (Coord m)}
    (hs : s.card = n) : (linkSpace K s).encard = (incidentFacets n K s).encard := by
  classical
  rw [linkSpace_ridge hK hs]
  let V : Set (Coord m) := {v | v ∉ s ∧ insert v s ∈ K.faces}
  have himg : (fun v => insert v s) '' V = incidentFacets n K s := by
    ext t
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv.2, Finset.subset_insert _ _, by rw [card_insert_of_notMem hv.1, hs]⟩
    · rintro ⟨ht, hst, hc⟩
      obtain ⟨v, hv, hvs⟩ := Finset.not_subset.mp (show ¬ t ⊆ s from fun h => by
        have := Finset.card_le_card h
        omega)
      have he : insert v s = t := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hv, hst⟩) (by rw [card_insert_of_notMem hvs, hs, hc])
      exact ⟨v, ⟨hvs, he.symm ▸ ht⟩, he⟩
  change V.encard = _
  rw [← himg]
  symm
  apply InjOn.encard_image
  intro a ha b hb hab
  change insert a s = insert b s at hab
  have ham : a ∈ insert b s := hab ▸ Finset.mem_insert_self a s
  exact (Finset.mem_insert.mp ham).resolve_right ha.1

private theorem ridge_bound_of_manifold {m n : ℕ} {K : Complex m}
    (hK : IsPLManifold n K) {s} (hs : s ∈ K.faces) (hc : s.card = n) :
    (incidentFacets n K s).encard ≤ 2 := by
  classical
  have hfinite : (linkSpace K s).Finite := by
    rw [← encard_ne_top_iff, ridge_encard_eq (fun _ => pure_card_le hK) hc]
    exact encard_ne_top_iff.mpr (hK.1.subset (by
      intro t ht
      exact ht.1 : incidentFacets n K s ⊆ K.faces))
  rw [← ridge_encard_eq (fun _ => pure_card_le hK) hc]
  rcases (hK.2 s hs).2 with hb | hsph
  · have hh : PLHomeomorphic (linkSpace K s) (stdSimplex ℝ (Fin 1)) := by
      rw [← show n + 1 - s.card = 1 by omega]
      exact hb.2
    rw [encard_plHomeomorphic hh hfinite (by rw [stdSimplex_unique]; exact finite_singleton _),
      stdSimplex_unique, encard_singleton]
    norm_num
  · have hh : PLHomeomorphic (linkSpace K s) (simplexBoundary 2) := by
      rw [← show n + 2 - s.card = 2 by omega]
      exact hsph
    rw [encard_plHomeomorphic hh hfinite (by rw [boundary_two]; exact (finite_singleton _).insert _),
      boundary_two_encard]

private theorem boundary_of_pure_interface {m n : ℕ} {L P Q : Complex m}
    (hn : 0 < n) (hP : P ≤ L) (hQ : Q ≤ L)
    (hp : PureComplex n P) (hq : PureComplex n Q) (hi : PureComplex (n - 1) (P ⊓ Q))
    (hL : ∀ s ∈ L.faces, s.card = n → (incidentFacets n L s).encard ≤ 2) :
    (P ⊓ Q).space ⊆ manifoldBoundary n P ∩ manifoldBoundary n Q := by
  classical
  have hno (t) (htP : t ∈ P.faces) (htQ : t ∈ Q.faces) (ht : t.card = n + 1) : False := by
    have hh := hi.card_le (show t ∈ (P ⊓ Q).faces from ⟨htP, htQ⟩)
    omega
  have ball {X Y : Complex m} (hX : X ≤ L) (hY : Y ≤ L)
      (hXp : PureComplex n X) (hYp : PureComplex n Y)
      (hXY : ∀ t ∈ X.faces, t ∈ Y.faces → t.card = n + 1 → False)
      {s} (hsX : s ∈ X.faces) (hsY : s ∈ Y.faces) (hs : s.card = n) :
      HasBallLink n X s := by
    obtain ⟨u, huY, hsu, hu⟩ := hYp s hsY
    obtain ⟨t, htX, hst, ht⟩ := hXp s hsX
    have htu : t ≠ u := fun e => hXY _ htX (e.symm ▸ huY) ht
    have htop : incidentFacets n L s ⊆ {t, u} := by
      intro v hv
      by_contra hvn
      have h3 : (({v, t, u} : Finset _) : Set _) ⊆ incidentFacets n L s := by
        intro w hw
        change w ∈ ({v, t, u} : Finset _) at hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hv
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact ⟨hX htX, hst, ht⟩
        rw [Finset.mem_singleton] at hw
        subst w
        exact ⟨hY huY, hsu, hu⟩
      have hh := (encard_le_encard h3).trans (hL s (hX hsX) hs)
      have hv' : v ≠ t ∧ v ≠ u := by simpa using hvn
      rw [Set.encard_coe_eq_coe_finsetCard] at hh
      have he : ({v, t, u} : Finset _).card = 3 := by simp [hv'.1, hv'.2, htu]
      rw [he] at hh
      norm_num at hh
    have hx : incidentFacets n X s = {t} := by
      ext v
      constructor
      · intro hv
        have he : v ∈ ({t, u} : Set _) := htop ⟨hX hv.1, hv.2⟩
        rcases he with (rfl | he)
        · exact mem_singleton _
        · change v = u at he
          subst v
          exact (hXY _ hv.1 huY hv.2.2).elim
      · rintro rfl
        exact ⟨htX, hst, ht⟩
    refine ⟨hs.le, ?_⟩
    rw [hs, show n + 1 - n = 1 by omega, stdSimplex_unique]
    have he : (linkSpace X s).encard = 1 := by
      rw [ridge_encard_eq (fun _ => hXp.card_le) hs, hx, encard_singleton]
    refine plHomeomorphic_of_encard (encard_ne_top_iff.mp (by rw [he]; simp)) ?_
    rw [he, encard_singleton]
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  obtain ⟨t, ht, hst, htc⟩ := hi s hs
  have htP : t ∈ P.faces := ht.1
  have htQ : t ∈ Q.faces := ht.2
  have hcard : t.card = n := by omega
  have hxt := convexHull_mono (coe_subset.mpr hst) hxs
  exact ⟨mem_iUnion₂.mpr ⟨t, ⟨htP, ball hP hQ hp hq hno htP htQ hcard⟩, hxt⟩,
    mem_iUnion₂.mpr ⟨t, ⟨htQ, ball hQ hP hq hp (fun u hu hv => hno u hv hu)
      htQ htP hcard⟩, hxt⟩⟩

open scoped Classical in
private theorem stellarLift_mono {V : Type*} [DecidableEq V]
    (A : Finset V) (p : V) : Monotone (stellarLift A p) := by
  intro s t hst v hv
  by_cases hpt : p ∈ t
  · rw [stellarLift, if_pos hpt]
    by_cases hps : p ∈ s
    · rw [stellarLift, if_pos hps] at hv
      rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨hn, hm⟩ := mem_erase.mp hv
        exact Finset.mem_union_left _ (mem_erase.mpr ⟨hn, hst hm⟩)
      · exact Finset.mem_union_right _ hv
    · rw [stellarLift, if_neg hps] at hv
      exact Finset.mem_union_left _ (mem_erase.mpr ⟨fun he => hps (he ▸ hv), hst hv⟩)
  · have hps : p ∉ s := fun h => hpt (hst h)
    rw [stellarLift, if_neg hps] at hv
    simpa only [stellarLift, if_neg hpt] using hst hv

open scoped Classical in
private theorem stellarFacet_card_and_lift {V : Type*} [DecidableEq V]
    {A T : Finset V} {p a : V} (hp : p ∉ T) (hAT : A ⊆ T) (ha : a ∈ A) :
    (stellarFacet T p a).card = T.card ∧ stellarLift A p (stellarFacet T p a) = T := by
  have hp' : p ∉ T.erase a := fun h => hp (Finset.mem_of_mem_erase h)
  constructor
  · rw [stellarFacet, card_insert_of_notMem hp', Finset.card_erase_add_one (hAT ha)]
  · rw [stellarLift, stellarFacet, if_pos (Finset.mem_insert_self _ _), Finset.erase_insert hp']
    ext v
    simp only [Finset.mem_union, mem_erase]
    exact ⟨fun h => h.elim And.right (fun hv => hAT hv), fun h => by
      by_cases hva : v = a
      · exact Or.inr (hva.symm ▸ ha)
      · exact Or.inl ⟨hva, h⟩⟩

open scoped Classical in
private theorem stellarComplex_pure {m n : ℕ} {K : Complex m}
    (hK : PureComplex n K) {A : Finset (Coord m)}
    (hA : A ∈ K.faces) (hcard : 1 < A.card)
    {p : Coord m} {q : Coord m → ℝ}
    (hq : Barycentric A p q) (hpos : ∀ a ∈ A, 0 < q a) :
    PureComplex n (stellarComplex K hA hcard hq hpos) := by
  have hp (T) (hT : T ∈ K.faces) : p ∉ T := fun h =>
    stellar_point_notMem_vertices hA hcard hq hpos (complex_face_vertex hT h)
  intro s hs
  change s.Nonempty ∧ ∃ u ∈ stellarGenerators K A p, s ⊆ u at hs
  obtain ⟨hne, u, hu, hsu⟩ := hs
  rcases hu with ⟨hu, hAu⟩ | ⟨v, hv, hAv, a, ha, rfl⟩
  · obtain ⟨t, ht, hut, hct⟩ := hK u hu
    by_cases hAt : A ⊆ t
    · obtain ⟨a, ha, hau⟩ := Finset.not_subset.mp hAu
      refine ⟨stellarFacet t p a, ⟨Finset.insert_nonempty _ _, _, Or.inr
        ⟨t, ht, hAt, a, ha, rfl⟩, Finset.Subset.rfl⟩, ?_, ?_⟩
      · intro v hv
        have hvo := hsu hv
        exact mem_stellarFacet_iff.mpr (Or.inr ⟨fun e => hau (e ▸ hvo), hut hvo⟩)
      · exact (stellarFacet_card_and_lift (hp t ht) hAt ha).1.trans hct
    · exact ⟨t, ⟨K.nonempty_of_mem_faces ht, _, Or.inl ⟨ht, hAt⟩, Finset.Subset.rfl⟩,
        hsu.trans hut, hct⟩
  · obtain ⟨t, ht, hvt, hct⟩ := hK v hv
    have hAt := hAv.trans hvt
    refine ⟨stellarFacet t p a, ⟨Finset.insert_nonempty _ _, _, Or.inr
      ⟨t, ht, hAt, a, ha, rfl⟩, Finset.Subset.rfl⟩, ?_,
      (stellarFacet_card_and_lift (hp t ht) hAt ha).1.trans hct⟩
    intro w hw
    exact mem_stellarFacet_iff.mpr ((mem_stellarFacet_iff.mp (hsu hw)).imp_right
      fun h => ⟨h.1, hvt h.2⟩)

open scoped Classical in
private theorem stellarComplex_facet_lift {m n : ℕ} {K : Complex m}
    (hK : PureComplex n K) {A : Finset (Coord m)}
    (hA : A ∈ K.faces) (hcard : 1 < A.card)
    {p : Coord m} {q : Coord m → ℝ}
    (hq : Barycentric A p q) (hpos : ∀ a ∈ A, 0 < q a)
    {t} (ht : t ∈ (stellarComplex K hA hcard hq hpos).faces) (hc : t.card = n + 1) :
    let T := stellarLift A p t
    T ∈ K.faces ∧ T.card = n + 1 ∧ t ∈ stellarChildren A p T := by
  have hp (T) (hT : T ∈ K.faces) : p ∉ T := fun h =>
    stellar_point_notMem_vertices hA hcard hq hpos (complex_face_vertex hT h)
  change t.Nonempty ∧ ∃ u ∈ stellarGenerators K A p, t ⊆ u at ht
  obtain ⟨_, u, hu, htu⟩ := ht
  rcases hu with ⟨hu, huA⟩ | ⟨T, hT, hAT, a, ha, rfl⟩
  · have he : t = u := Finset.eq_of_subset_of_card_le htu (hc ▸ hK.card_le hu)
    subst t
    rw [stellarLift, if_neg (hp u hu)]
    exact ⟨hu, hc, Or.inl ⟨huA, rfl⟩⟩
  · have h := stellarFacet_card_and_lift (hp T hT) hAT ha
    have he : t = stellarFacet T p a := Finset.eq_of_subset_of_card_le htu
      (by rw [h.1, hc]; exact hK.card_le hT)
    subst t
    rw [h.2]
    exact ⟨hT, h.1.symm.trans hc, Or.inr ⟨hAT, a, ha, rfl⟩⟩

open scoped Classical in
private theorem edgeStellar_ridges {m n : ℕ} {K : Complex m}
    (hK : PureComplex n K)
    (hKR : ∀ s ∈ K.faces, s.card = n → (incidentFacets n K s).encard ≤ 2)
    {A : Finset (Coord m)} (hA : A ∈ K.faces) (hcard : A.card = 2)
    {p : Coord m} {q : Coord m → ℝ}
    (hq : Barycentric A p q) (hpos : ∀ a ∈ A, 0 < q a) :
    let L := stellarComplex K hA (by omega) hq hpos
    ∀ s ∈ L.faces, s.card = n → (incidentFacets n L s).encard ≤ 2 := by
  classical
  let L := stellarComplex K hA (by omega) hq hpos
  have hp (T) (hT : T ∈ K.faces) : p ∉ T := fun h =>
    stellar_point_notMem_vertices hA (by omega) hq hpos (complex_face_vertex hT h)
  change ∀ s ∈ L.faces, s.card = n → (incidentFacets n L s).encard ≤ 2
  intro s hs hsCard
  let S := stellarLift A p s
  let lift := stellarLift A p
  have hchild (t) (ht : t ∈ incidentFacets n L s) :
      lift t ∈ K.faces ∧ (lift t).card = n + 1 ∧ t ∈ stellarChildren A p (lift t) :=
    stellarComplex_facet_lift hK hA (by omega) hq hpos ht.1 ht.2.2
  have hsub (t) (ht : t ∈ incidentFacets n L s) : S ⊆ lift t :=
    stellarLift_mono A p ht.2.1
  obtain ⟨t, ht, hst, hct⟩ := stellarComplex_pure hK hA (by omega) hq hpos s hs
  have htt : t ∈ incidentFacets n L s := ⟨ht, hst, hct⟩
  have hSK : S ∈ K.faces := by
    apply K.down_closed (hchild t htt).1 (hsub t htt)
    by_cases hps : p ∈ s
    · exact (K.nonempty_of_mem_faces hA).mono (by
        rw [show S = stellarLift A p s from rfl, stellarLift, if_pos hps]
        exact Finset.subset_union_right)
    · simpa [S, stellarLift, hps] using L.nonempty_of_mem_faces hs
  have hpA := hp A hA
  have hAn : ¬ A ⊆ s := by
    rcases (hchild t htt).2.2 with ⟨hn, he⟩ | ⟨hAt, a, ha, he⟩
    · exact fun h => hn (he ▸ h.trans hst)
    · intro h
      have hmem := hst (h ha)
      rw [he, mem_stellarFacet_iff] at hmem
      exact hmem.elim (fun eq => hpA (eq ▸ ha)) (fun hh => hh.1 rfl)
  by_cases hspecial : p ∈ s ∧ Disjoint s A
  · have hScard : S.card = n + 1 := by
      have hd : Disjoint (s.erase p) A :=
        Finset.disjoint_of_subset_left (erase_subset _ _) hspecial.2
      have ha' := Finset.card_erase_add_one hspecial.1
      dsimp [S, stellarLift]
      rw [if_pos hspecial.1, card_union_of_disjoint hd, hcard]
      omega
    have himage : incidentFacets n L s ⊆ (fun a => stellarFacet S p a) '' (A : Set _) := by
      intro u hu
      have hcu := hchild u hu
      have he : S = lift u := Finset.eq_of_subset_of_card_le (hsub u hu) (by
        rw [hScard, hcu.2.1])
      have hps : p ∈ u := hu.2.1 hspecial.1
      rcases hcu.2.2 with ⟨ha, h⟩ | ⟨ha, a, haa, h⟩
      · exact (hp _ hcu.1 (h ▸ hps)).elim
      · exact ⟨a, haa, (congrArg (fun T => stellarFacet T p a) he).trans h.symm⟩
    refine (encard_le_encard himage).trans ?_
    exact (Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard, hcard]; norm_num)
  · have hScard : S.card = n := by
      by_cases hps : p ∈ s
      · have hnd : ¬ Disjoint s A := fun h => hspecial ⟨hps, h⟩
        have hne : (s ∩ A).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hnd
        have he : s.erase p ∩ A = s ∩ A := by
          ext a
          simp only [Finset.mem_inter, mem_erase]
          exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun e => hpA (e ▸ h.2), h.1⟩, h.2⟩⟩
        have hcardI : (s ∩ A).card = 1 := by
          have hless := Finset.card_lt_card (show s ∩ A ⊂ A from
            lt_of_le_of_ne Finset.inter_subset_right (fun e => hAn
              (e ▸ Finset.inter_subset_left)))
          have hpos' := card_pos.mpr hne
          omega
        have h := Finset.card_union_add_card_inter (s.erase p) A
        rw [he, hcardI, hcard] at h
        have herase := Finset.card_erase_add_one hps
        simpa only [S, stellarLift, if_pos hps] using
          (show (s.erase p ∪ A).card = n by omega)
      · simpa only [S, stellarLift, if_neg hps] using hsCard
    have hinj : InjOn lift (incidentFacets n L s) := by
      intro u hu v hv he
      have hcu := hchild u hu
      have hcv := he.symm ▸ (hchild v hv).2.2
      rcases hcu.2.2 with ⟨hAu, hu'⟩ | ⟨hAu, a, ha, hu'⟩ <;>
        rcases hcv with ⟨hAv, hv'⟩ | ⟨hAv, b, hb, hv'⟩
      · exact hu'.trans hv'.symm
      · exact (hAu hAv).elim
      · exact (hAv hAu).elim
      · by_cases hab : a = b
        · exact hu'.trans (hab.symm ▸ hv'.symm)
        · exfalso
          have hAB : A = {a, b} := (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩)
            (by simp [hcard, hab])).symm
          have hsSub : s ⊆ insert p (lift u \ A) := by
            intro w hw
            have h1 := hu.2.1 hw
            have h2 := hv.2.1 hw
            rw [hu', mem_stellarFacet_iff] at h1
            rw [hv', mem_stellarFacet_iff] at h2
            rcases h1 with rfl | h1
            · exact Finset.mem_insert_self _ _
            rcases h2 with rfl | h2
            · exact Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨h1.2, ?_⟩)
              rw [hAB]
              simp [h1.1, h2.1]
          have hsd : s = insert p (lift u \ A) := by
            apply Finset.eq_of_subset_of_card_le hsSub
            have hn' : 2 ≤ n + 1 := by
              simpa only [hcard, hcu.2.1] using Finset.card_le_card hAu
            rw [card_insert_of_notMem (fun h => hp _ hcu.1 (Finset.mem_sdiff.mp h).1),
              card_sdiff_of_subset hAu, hcu.2.1, hcard, hsCard]
            omega
          apply hspecial
          rw [hsd]
          exact ⟨Finset.mem_insert_self _ _, Finset.disjoint_left.mpr (by
            intro w hw hwA
            rcases Finset.mem_insert.mp hw with rfl | hh
            · exact hpA hwA
            · exact (Finset.mem_sdiff.mp hh).2 hwA)⟩
    exact (Set.encard_le_encard_of_injOn
      (f := lift) (t := incidentFacets n K S)
      (fun u hu => ⟨(hchild u hu).1, hsub u hu, (hchild u hu).2.1⟩) hinj).trans (hKR _ hSK hScard)

private theorem EdgeStellarRefinement.pure_ridges {m n : ℕ} {K L : Complex m}
    (hKL : EdgeStellarRefinement K L) (hK : PureComplex n K)
    (hR : ∀ s ∈ K.faces, s.card = n → (incidentFacets n K s).encard ≤ 2) :
    PureComplex n L ∧ ∀ s ∈ L.faces, s.card = n → (incidentFacets n L s).encard ≤ 2 := by
  induction hKL with
  | refl => exact ⟨hK, hR⟩
  | step hA hc hq hp _ ih =>
    exact ih (stellarComplex_pure hK hA (by omega) hq hp) (edgeStellar_ridges hK hR hA hc hq hp)

private theorem FacetShelling.geometricAttachment {m d : ℕ} {K : Complex m}
    {I : Type} [LinearOrder I] (S : FacetShelling K d I) (i : I) :
    convexHull ℝ (S.facet i : Set (Coord m)) ∩
      (⋃ j : {j : I // j < i}, convexHull ℝ (S.facet j.val : Set (Coord m))) =
    ⋃ a ∈ S.deleted i, convexHull ℝ ((S.facet i).erase a : Set (Coord m)) := by
  classical
  ext x
  constructor
  · rintro ⟨hxi, hx⟩
    obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.mp hx
    have hxij := K.inter_subset_convexHull (S.mem_faces i) (S.mem_faces j) ⟨hxi, hxj⟩
    obtain ⟨a, ha, hna⟩ := (S.attachment i _ Finset.inter_subset_left).mp
      ⟨j, hj, Finset.inter_subset_right⟩
    refine mem_iUnion₂.mpr ⟨a, ha, convexHull_mono ?_ hxij⟩
    intro v hv
    rw [← coe_inter] at hv
    exact mem_erase.mpr ⟨fun h => hna (h ▸ hv), Finset.inter_subset_left hv⟩
  · intro hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
    have he := erase_subset a (S.facet i)
    obtain ⟨j, hj, hsub⟩ := (S.attachment i _ he).mpr ⟨a, ha, Finset.notMem_erase _ _⟩
    exact ⟨convexHull_mono (coe_subset.mpr he) hxa,
      mem_iUnion.mpr ⟨⟨j, hj⟩, convexHull_mono (coe_subset.mpr hsub) hxa⟩⟩

private theorem exists_link_shelling {m n : ℕ} {K : Complex m} (hK : IsPLManifold n K)
    {s : Finset (Coord m)} (hs : s ∈ K.faces) (hcard : s.card ≤ n) :
    ∃ (L : Complex m) (k : ℕ), IsSubdivision L (linkComplex K s) ∧ 0 < k ∧
      Nonempty (FacetShelling L (n - s.card) (Fin k)) ∧
      (∀ t ∈ L.faces, ∃ u ∈ (linkComplex K s).faces,
        convexHull ℝ (t : Set (Coord m)) ⊆
          convexHull ℝ (u : Set (Coord m)) ∧
        ∃ a ∈ u, ∀ x ∈ convexHull ℝ (t : Set (Coord m)),
          ∀ v ∈ u, complexWeight (linkComplex K s) v x ≤ complexWeight (linkComplex K s) a x) := by
  classical
  have hfin : (linkComplex K s).faces.Finite := hK.1.subset fun _ h => h.1
  have hpl : PLHomeomorphic (linkComplex K s).space (stdSimplex ℝ (Fin (n - s.card + 1))) ∨
      PLHomeomorphic (linkComplex K s).space (simplexBoundary (n - s.card + 2)) := by
    rw [space_linkComplex, show n - s.card + 1 = n + 1 - s.card by omega,
      show n - s.card + 2 = n + 2 - s.card by omega]
    rcases (hK.2 s hs).2 with hb | hs
    · exact Or.inl hb.2
    · exact Or.inr hs
  obtain ⟨M, hM, hShell⟩ := exists_shellable_subdivision hfin hpl
  obtain ⟨L, hL, ⟨I, lo, hI, ⟨S⟩⟩, hMax⟩ := exists_shelling_with_maximal_weight hfin hM hShell
  letI := lo
  letI := Fintype.ofFinite I
  let e := Fintype.orderIsoFinOfCardEq I (rfl : Fintype.card I = Fintype.card I)
  have hi : Nonempty I := by
    obtain ⟨t, ht, hst, htc⟩ := (hK.2 s hs).1
    have hne : (t \ s).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hst]; omega)
    have hu : t \ s ∈ (linkComplex K s).faces := by
      refine ⟨K.down_closed ht Finset.sdiff_subset hne, ?_, ?_⟩
      · exact Finset.disjoint_left.mpr fun _ hv hw => (Finset.mem_sdiff.mp hw).2 hv
      · rwa [Finset.union_sdiff_of_subset hst]
    obtain ⟨v, hv⟩ := hne
    have hx : v ∈ L.space := hL.2.1.symm ▸
      (linkComplex K s).convexHull_subset_space hu (subset_convexHull ℝ _ hv)
    obtain ⟨u, hu, _⟩ := mem_space_iff.mp hx
    obtain ⟨i, _⟩ := S.covers u hu
    exact ⟨i⟩
  refine ⟨L, Fintype.card I, hL, Fintype.card_pos_iff.mpr hi, ⟨{
    facet := fun j => S.facet (e j)
    deleted := fun j => S.deleted (e j)
    mem_faces := fun j => S.mem_faces (e j)
    card_facet := fun j => S.card_facet (e j)
    covers := ?_
    deleted_subset := fun j => S.deleted_subset (e j)
    attachment := ?_ }⟩, hMax⟩
  · intro u hu
    obtain ⟨i, hi⟩ := S.covers u hu
    exact ⟨e.symm i, by simpa using hi⟩
  · intro i σ hσ
    rw [← S.attachment _ _ hσ]
    constructor
    · rintro ⟨j, hj, h⟩
      exact ⟨e j, e.strictMono hj, h⟩
    · rintro ⟨j, hj, h⟩
      refine ⟨e.symm j, ?_, by simpa using h⟩
      exact e.lt_iff_lt.mp (by simpa using hj)

private theorem thresholdSector_empty_subset {m : ℕ} {K : Complex m} {ε : ℝ}
    (hε : 0 < ε) {s : Finset (Coord m)} :
    thresholdSector K ε s ∅ ⊆ convexHull ℝ (s : Set (Coord m)) := by
  rintro x ⟨t, ht, w, hw, hfit, hdir⟩
  exact (hw.replace_face (transverse_zero_weights hw (hfit.subset hε hw) (hdir.resolve_right id))).mem_convexHull

private theorem empty_isAffineCutRegion (m : ℕ) : IsAffineCutRegion (∅ : Set (Coord m)) := by
  let a : Coord m →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ (-1)
  refine ⟨{a}, finite_singleton _, ?_⟩
  ext x
  simp [cutRegion, a]

private structure ThresholdSectorFamily {m : ℕ} (n : ℕ) (K : Complex m) (ε : ℝ)
    (s : Finset (Coord m)) where
  count : ℕ
  direction : Fin count → Set (Coord m)
  positive : 0 < count
  order : (s.card = n + 1 ∧ count = 1 ∧ ∀ i, direction i = ∅) ∨
    ∃ (L : Complex m) (S : FacetShelling L (n - s.card) (Fin count)),
      IsSubdivision L (linkComplex K s) ∧
        (∀ i, direction i = convexHull ℝ (S.facet i : Set (Coord m))) ∧
        ∀ i, ∃ u ∈ (linkComplex K s).faces,
          direction i ⊆ convexHull ℝ (u : Set (Coord m)) ∧
          ∃ a ∈ u, ∀ x ∈ direction i,
            ∀ v ∈ u, complexWeight (linkComplex K s) v x ≤ complexWeight (linkComplex K s) a x
  cover : (⋃ i, thresholdSector K ε s (direction i)) = thresholdBlock K ε s
  cuts : ∀ i, IsAffineCutRegion (thresholdSector K ε s (direction i))
  carrier : ∀ i, ∃ t ∈ K.faces, thresholdSector K ε s (direction i) ⊆
    convexHull ℝ (t : Set (Coord m))

private theorem exists_threshold_sectors {m n : ℕ} {K : Complex m} (hK : IsPLManifold n K)
    {s : Finset (Coord m)} (hs : s ∈ K.faces) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (ThresholdSectorFamily n K ε s) := by
  classical
  by_cases hcard : s.card ≤ n
  · obtain ⟨L, k, hL, hk, ⟨S⟩, hMax⟩ := exists_link_shelling hK hs hcard
    let D := fun i => convexHull ℝ (S.facet i : Set (Coord m))
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have hcover : linkSpace K s ⊆ ⋃ i, D i := by
      rw [← space_linkComplex, ← hL.2.1]
      intro x hx
      obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
      obtain ⟨i, hi⟩ := S.covers t ht
      exact mem_iUnion.mpr ⟨i, convexHull_mono (coe_subset.mpr hi) hxt⟩
    refine ⟨⟨k, D, hk, Or.inr ⟨L, S, hL, fun _ => rfl, fun i => hMax _ (S.mem_faces i)⟩,
      thresholdSector_cover hε D hcover, ?_, ?_⟩⟩
    · intro i
      obtain ⟨u, hu, hDu⟩ := hL.2.2 (S.facet i) (S.mem_faces i)
      exact thresholdSector_isAffineCutRegion hε.le hu.2.2 Finset.subset_union_left
        (simplex_convexHull_is_cutRegion (L.indep (S.mem_faces i)))
        (thresholdSector_subset_simplex hε hu hDu)
    · intro i
      obtain ⟨u, hu, hDu⟩ := hL.2.2 (S.facet i) (S.mem_faces i)
      exact ⟨s ∪ u, hu.2.2, thresholdSector_subset_simplex hε hu hDu⟩
  · have hsc : s.card = n + 1 := by have := pure_card_le hK hs; omega
    have hlink : linkSpace K s = ∅ := linkSpace_empty_of_maximal (by
      intro t ht hst
      exact (Finset.eq_of_subset_of_card_le hst (by rw [hsc]; exact pure_card_le hK ht)).ge)
    let D : Fin 1 → Set (Coord m) := fun _ => ∅
    exact ⟨⟨1, D, by decide, Or.inl ⟨hsc, rfl, fun _ => rfl⟩,
      thresholdSector_cover hε D (by simp [hlink]),
      fun _ => thresholdSector_isAffineCutRegion hε.le hs Finset.Subset.rfl
        (empty_isAffineCutRegion m) (thresholdSector_empty_subset hε),
      fun _ => ⟨s, hs, thresholdSector_empty_subset hε⟩⟩⟩

private theorem exists_threshold_piece_cover {m n : ℕ} {K : Complex m} (hK : IsPLManifold n K)
    {ε : ℝ} (hε : 0 < ε) (hsmall : (n + 1 : ℝ) * ε < 1) :
    ∃ (r : ℕ) (f : Fin r → Finset (Coord m))
      (F : ∀ i, ThresholdSectorFamily n K ε (f i)) (L : Complex m),
      Function.Injective f ∧ Set.range f = K.faces ∧ Monotone (fun i => (f i).card) ∧
      IsSubdivision L K ∧ EdgeStellarRefinement K L ∧
      (∀ j : Σ i, Fin (F i).count,
        (regionComplex L (thresholdSector K ε (f j.1) ((F j.1).direction j.2))).space =
          thresholdSector K ε (f j.1) ((F j.1).direction j.2)) ∧
      (⋃ j : Σ i, Fin (F i).count,
        (regionComplex L (thresholdSector K ε (f j.1) ((F j.1).direction j.2))).space) = K.space := by
  classical
  obtain ⟨r, f, hfi, hfr, hfm⟩ := faces_enum_by_card hK.1
  have hf (i) : f i ∈ K.faces := hfr ▸ mem_range_self i
  let F := fun i => Classical.choice (exists_threshold_sectors hK (hf i) hε)
  let A := fun j : Σ i, Fin (F i).count => thresholdSector K ε (f j.1) ((F j.1).direction j.2)
  obtain ⟨L, hL, hRef, he⟩ := simultaneously_triangulate_cutRegions hK.1 A
    (fun j => (F j.1).cuts j.2)
  have hspace (j) : (regionComplex L (A j)).space = A j := by
    rw [he, Set.inter_eq_right.mpr]
    rintro x ⟨t, ht, w, hw, _, _⟩
    exact K.convexHull_subset_space ht hw.mem_convexHull
  refine ⟨r, f, F, L, hfi, hfr, hfm, hL, hRef, hspace, ?_⟩
  change (⋃ j, (regionComplex L (A j)).space) = K.space
  simp only [hspace, A, Set.iUnion_sigma]
  simp only [ThresholdSectorFamily.cover]
  rw [← thresholdBlocks_cover hK hε hsmall, ← hfr]
  simp only [Set.biUnion_range]

private theorem thresholdSector_prefix_space {m n r : ℕ} {K : Complex m} (hK : IsPLManifold n K)
    {ε : ℝ} (hε : 0 < ε) (hsmall : (n + 1 : ℝ) * ε < 1)
    {f : Fin r → Finset (Coord m)}
    (hfi : Function.Injective f) (hfr : Set.range f = K.faces)
    (hfm : Monotone (fun i => (f i).card))
    (F : ∀ i, ThresholdSectorFamily n K ε (f i))
    (i : Fin r) (a : Fin (F i).count) :
    (thresholdSector K ε (f i) ((F i).direction a)) ∩
      (⋃ j : {j : (Σₗ l, Fin (F l).count) // j < toLex ⟨i, a⟩},
        thresholdSector K ε (f (ofLex j.val).1) ((F (ofLex j.val).1).direction (ofLex j.val).2)) =
      (thresholdSector K ε (f i) ((F i).direction a) ∩ thresholdWall K ε (f i)) ∪
        ⋃ j : {j : Fin (F i).count // j < a},
          thresholdSector K ε (f i) ((F i).direction a ∩ (F i).direction j.val) := by
  classical
  let U := f '' Set.Iio i
  have hU := card_order_predecessors hfi hfr hfm i
  have hi : f i ∈ K.faces := hfr ▸ mem_range_self i
  have hsplit :
      (⋃ j : {j : (Σₗ l, Fin (F l).count) // j < toLex ⟨i, a⟩},
        thresholdSector K ε (f (ofLex j.val).1) ((F (ofLex j.val).1).direction (ofLex j.val).2)) =
      (⋃ s ∈ U, thresholdBlock K ε s) ∪
        ⋃ j : {j : Fin (F i).count // j < a}, thresholdSector K ε (f i) ((F i).direction j.val) := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨⟨l, b⟩, hj⟩, h⟩ := mem_iUnion.mp hx
      change x ∈ thresholdSector K ε (f l) ((F l).direction b) at h
      change Sigma.Lex (· < ·) (fun l : Fin r => ((· < ·) : Fin (F l).count → Fin (F l).count → Prop)) ⟨l, b⟩ ⟨i, a⟩ at hj
      cases hj with
      | left _ _ hj =>
        exact Or.inl (mem_iUnion₂.mpr ⟨f l, ⟨l, hj, rfl⟩, thresholdSector_subset_block h⟩)
      | right _ _ hj => exact Or.inr (mem_iUnion.mpr ⟨⟨b, hj⟩, h⟩)
    · rintro (hx | hx)
      · obtain ⟨s, ⟨l, hl, rfl⟩, hs⟩ := mem_iUnion₂.mp hx
        rw [← (F l).cover] at hs
        obtain ⟨b, hb⟩ := mem_iUnion.mp hs
        exact mem_iUnion.mpr ⟨⟨toLex ⟨l, b⟩, Sigma.Lex.left _ _ hl⟩, hb⟩
      · obtain ⟨⟨b, hb⟩, h⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨⟨toLex ⟨i, b⟩, Sigma.Lex.right _ _ hb⟩, h⟩
  rw [hsplit]
  exact thresholdSector_attachment hK hε hsmall hi U hU.1 hU.2
    (fun j : {j : Fin (F i).count // j < a} => (F i).direction j.val) ((F i).direction a)

private theorem thresholdSector_shelling_interface {m d : ℕ} {K L : Complex m}
    {ε : ℝ} {s : Finset (Coord m)} {I : Type} [LinearOrder I]
    (S : FacetShelling L d I) (i : I) [Nonempty {j : I // j < i}] :
    (⋃ j : {j : I // j < i},
      thresholdSector K ε s
        (convexHull ℝ (S.facet i : Set (Coord m)) ∩
          convexHull ℝ (S.facet j.val : Set (Coord m)))) =
      thresholdSector K ε s
        (⋃ a ∈ S.deleted i, convexHull ℝ ((S.facet i).erase a : Set (Coord m))) := by
  rw [thresholdSector_iUnion, ← Set.inter_iUnion, S.geometricAttachment]

open scoped Classical in
private theorem thresholdSector_shelling_coordinates {m n : ℕ} {K L : Complex m}
    (hK : IsPLManifold n K) {s u : Finset (Coord m)}
    (hu : u ∈ (linkComplex K s).faces) {I : Type} [LinearOrder I]
    {d : ℕ} (S : FacetShelling L d I) (i : I)
    (hD : convexHull ℝ ((S.facet i : Finset _) : Set (Coord m)) ⊆
      convexHull ℝ (u : Set (Coord m)))
    {a : Coord m} (ha : a ∈ u)
    (hMax : ∀ y ∈ convexHull ℝ ((S.facet i : Finset _) : Set (Coord m)),
      ∀ v ∈ u, complexWeight (linkComplex K s) v y ≤ complexWeight (linkComplex K s) a y)
    {ε : ℝ} (hε : 0 < ε) (hsmall : (n + 1 : ℝ) * ε < 1) :
    let σ : Finset (Coord m) := S.facet i
    let D := convexHull ℝ (σ : Set (Coord m))
    ∃ E : Finset (Coord m), E ⊆ σ ∧ Disjoint s σ ∧
      AffineIndependent ℝ ((↑) : (s ∪ σ : Finset _) → Coord m) ∧
      (∀ z ∈ σ, ε < (1 - (s.card : ℝ) * ε) * complexWeight (linkComplex K s) a z) ∧
      (∀ x, x ∈ thresholdSector K ε s D ↔ ∃ A B, SectorCoordinates K ε s σ a x A B) ∧
      ∀ x, x ∈ (thresholdSector K ε s D ∩ thresholdWall K ε s) ∪
          (⋃ j : {j : I // j < i}, thresholdSector K ε s
            (D ∩ convexHull ℝ (S.facet j.val : Set (Coord m)))) ↔
        ∃ A B, SectorCoordinates K ε s σ a x A B ∧
          ((∃ v ∈ s, A v = ε) ∨ ∃ z ∈ E, B z = 0) := by
  dsimp only
  let σ : Finset (Coord m) := S.facet i
  let D := convexHull ℝ (σ : Set (Coord m))
  obtain ⟨hd, hi⟩ := transverseJoin_independent hu hD (L.indep (S.mem_faces i))
  have hsep (z) (hz : z ∈ σ) :=
    clipped_sector_separates_vertices hK hu (hD (subset_convexHull ℝ _ hz))
      (hMax z (subset_convexHull ℝ _ hz)) hε hsmall
  have hcoord (x) := thresholdSector_join_coordinates (x := x) hu hD ha hMax hε
  by_cases h : Nonempty {j : I // j < i}
  · letI := h
    refine ⟨S.deleted i, S.deleted_subset i, hd, hi, hsep, hcoord, ?_⟩
    intro x
    have hn : Nonempty {z // z ∈ S.deleted i} := by
      obtain ⟨⟨j, hj⟩⟩ := h
      have he : (∅ : Finset (Coord m)) ⊆ σ := Finset.empty_subset _
      obtain ⟨z, hz, _⟩ := (S.attachment i ∅ he).mp ⟨j, hj, Finset.empty_subset _⟩
      exact ⟨⟨z, hz⟩⟩
    letI := hn
    have he :
        thresholdSector K ε s (⋃ z ∈ S.deleted i,
          convexHull ℝ ((σ.erase z : Finset _) : Set (Coord m))) =
        ⋃ z ∈ S.deleted i, thresholdSector K ε s
          (convexHull ℝ ((σ.erase z : Finset _) : Set (Coord m))) := by
      have hEq (A : Coord m → Set (Coord m)) :
          (⋃ z : {z // z ∈ S.deleted i}, A z.val) = ⋃ z ∈ S.deleted i, A z := by
        ext x
        exact ⟨fun hx => by
          obtain ⟨⟨z, hz⟩, h⟩ := mem_iUnion.mp hx
          exact mem_iUnion₂.mpr ⟨z, hz, h⟩, fun hx => by
          obtain ⟨z, hz, h⟩ := mem_iUnion₂.mp hx
          exact mem_iUnion.mpr ⟨⟨z, hz⟩, h⟩⟩
      rw [← hEq (fun z => convexHull ℝ ((σ.erase z : Finset _) : Set (Coord m))),
        ← hEq (fun z => thresholdSector K ε s
          (convexHull ℝ ((σ.erase z : Finset _) : Set (Coord m)))),
        thresholdSector_iUnion]
    rw [thresholdSector_shelling_interface S i, he]
    exact thresholdSector_attachment_coordinates hu hD ha hMax hε (S.deleted_subset i)
  · letI : IsEmpty {j : I // j < i} := not_nonempty_iff.mp h
    refine ⟨∅, Finset.empty_subset _, hd, hi, hsep, hcoord, ?_⟩
    intro x
    simp only [Set.iUnion_of_empty, union_empty, mem_inter_iff,
      Finset.notMem_empty, false_and, exists_false, or_false]
    constructor
    · rintro ⟨hq, hw⟩
      obtain ⟨A, B, hc⟩ := (hcoord x).mp hq
      obtain ⟨v, hv, he⟩ := (thresholdWall_at_sector hq).mp hw
      exact ⟨A, B, hc, v, hv, (hc.2.2.2.2.2 v hv).trans he⟩
    · rintro ⟨A, B, hc, v, hv, he⟩
      have hq := (hcoord x).mpr ⟨A, B, hc⟩
      exact ⟨hq, (thresholdWall_at_sector hq).mpr ⟨v, hv, (hc.2.2.2.2.2 v hv).symm.trans he⟩⟩


private def shiftedSimplexMap {m : ℕ} (ε : ℝ) (s : Finset (Coord m))
    (x : Coord m) : Coord m :=
  (∑ v ∈ s, ε • v) + (1 - (s.card : ℝ) * ε) • x

private theorem thresholdSector_empty_convexHull {m : ℕ} {K : Complex m}
    {s : Finset (Coord m)} (hs : s ∈ K.faces)
    {ε : ℝ} (hε : 0 < ε) (hcap : (s.card : ℝ) * ε < 1) :
    thresholdSector K ε s ∅ =
      shiftedSimplexMap ε s '' convexHull ℝ (s : Set (Coord m)) := by
  classical
  let R : ℝ := 1 - (s.card : ℝ) * ε
  have hR : 0 < R := sub_pos.mpr hcap
  have hconst : (∑ _v ∈ s, ε) = (s.card : ℝ) * ε := by
    rw [sum_const, nsmul_eq_mul]
  ext x
  constructor
  · rintro ⟨t, ht, w, hw, hf, hz⟩
    have hs' := hw.replace_face (transverse_zero_weights hw (hf.subset hε hw)
      (hz.resolve_right fun h => h))
    let b := fun v => (w v - ε) / R
    have hmass : ∑ v ∈ s, b v = 1 := by
      dsimp only [b]
      rw [← sum_div, sum_sub_distrib, hs'.mass, hconst, div_self hR.ne']
    let y : Coord m := ∑ v ∈ s, b v • v
    refine ⟨y, Finset.mem_convexHull'.mpr ⟨b, fun v hv =>
      div_nonneg (sub_nonneg.mpr (hf.1 v hv)) hR.le, hmass, rfl⟩, ?_⟩
    change (∑ v ∈ s, ε • v) + R • (∑ v ∈ s, b v • v) = x
    have hterm (v : Coord m) : R • (b v • v) = (w v - ε) • v := by
      rw [smul_smul]
      congr 1
      exact mul_div_cancel₀ (w v - ε) hR.ne'
    rw [smul_sum, sum_congr rfl (fun v _ => hterm v),
      ← sum_add_distrib, ← hs'.point]
    apply sum_congr rfl
    intro v hv
    rw [← add_smul, add_sub_cancel]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨b, hb⟩ := barycentric_exists hy
    let w := fun v => if v ∈ s then ε + R * b v else 0
    have he (v) (hv : v ∈ s) : w v = ε + R * b v := if_pos hv
    have hfit : FitsThreshold ε s w := by
      constructor
      · intro v hv
        rw [he v hv]
        exact le_add_of_nonneg_right (mul_nonneg hR.le (hb.nonneg v))
      · intro v hv
        rw [show w v = 0 from if_neg hv]
        exact hε.le
    have hw : Barycentric s (shiftedSimplexMap ε s y) w := by
      refine ⟨?_, fun v hv => if_neg hv, ?_, ?_⟩
      · intro v
        by_cases hv : v ∈ s
        · exact hε.le.trans (hfit.1 v hv)
        · simp [w, hv]
      · rw [sum_congr rfl he, sum_add_distrib, ← mul_sum,
          hb.mass, mul_one, hconst]
        exact add_sub_cancel _ _
      · change (∑ v ∈ s, w v • v) = (∑ v ∈ s, ε • v) + R • y
        rw [← hb.point, smul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro v hv
        rw [he v hv, add_smul, mul_smul]
    exact ⟨s, hs, w, hw, hfit, Or.inl (sub_eq_zero.mpr hw.mass.symm)⟩


private theorem convex_complex_space_subset_affineSpan {m : ℕ} {C : Complex m}
    (hfin : C.faces.Finite) (hconv : Convex ℝ C.space)
    {s : Finset (Coord m)} (hs : s ∈ C.faces)
    (hmax : ∀ t ∈ C.faces, s ⊆ t → t ⊆ s) :
    C.space ⊆ affineSpan ℝ (s : Set (Coord m)) := by
  classical
  let w := fun v : Coord m => if v ∈ s then (s.card : ℝ)⁻¹ else 0
  let x : Coord m := ∑ v ∈ s, w v • v
  have hcard : 0 < (s.card : ℝ) := by
    exact_mod_cast card_pos.mpr (C.nonempty_of_mem_faces hs)
  have hpos (v) (hv : v ∈ s) : 0 < w v := by
    simpa [w, hv] using inv_pos.mpr hcard
  have hw : Barycentric s x w := by
    refine ⟨fun v => ?_, fun v hv => if_neg hv, ?_, rfl⟩
    · by_cases hv : v ∈ s
      · exact (hpos v hv).le
      · simp [w, hv]
    · rw [sum_congr rfl (fun v hv => if_pos hv), sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ hcard.ne']
  let Y := ⋃ t ∈ {t ∈ C.faces | ¬ s ⊆ t}, convexHull ℝ (t : Set (Coord m))
  have hY : IsClosed Y :=
    (hfin.subset (fun _ ht => ht.1 : {t ∈ C.faces | ¬ s ⊆ t} ⊆ C.faces)).isClosed_biUnion
      (fun t _ => (t.finite_toSet.isCompact_convexHull ℝ).isClosed)
  have hxY : x ∉ Y := by
    intro h
    obtain ⟨t, ⟨ht, hst⟩, hxt⟩ := mem_iUnion₂.mp h
    obtain ⟨q, hq⟩ := barycentric_exists hxt
    have he := barycentric_weights_eq hs ht hw hq
    apply hst
    intro v hv
    by_contra h
    exact (hpos v hv).ne' (he ▸ hq.zero_off v h)
  intro y hy
  by_contra hb
  have hx := convexHull_subset_affineSpan _ hw.mem_convexHull
  have hsY : Set.Ioo (0 : ℝ) 1 ⊆ (AffineMap.lineMap (k := ℝ) x y) ⁻¹' Y := by
    intro t ht
    have hg := hconv.lineMap_mem (C.convexHull_subset_space hs hw.mem_convexHull) hy
      ⟨ht.1.le, ht.2.le⟩
    obtain ⟨u, hu, hgu⟩ := mem_space_iff.mp hg
    refine mem_iUnion₂.mpr ⟨u, ⟨hu, ?_⟩, hgu⟩
    intro hsu
    have hgu' := convexHull_subset_affineSpan _
      (convexHull_mono (coe_subset.mpr (hmax u hu hsu)) hgu)
    have hpoint : AffineMap.lineMap x (AffineMap.lineMap x y t) t⁻¹ = y := by
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
        smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul, sub_add_cancel]
    have hmem : AffineMap.lineMap x (AffineMap.lineMap x y t) t⁻¹ ∈
        affineSpan ℝ (s : Set (Coord m)) :=
      (affineSpan ℝ (s : Set (Coord m))).smul_vsub_vadd_mem _ hgu' hx hx
    exact hb (hpoint ▸ hmem)
  have hclosed : IsClosed ((AffineMap.lineMap (k := ℝ) x y) ⁻¹' Y) :=
    hY.preimage AffineMap.lineMap_continuous
  have hzero : (0 : ℝ) ∈ closure (Set.Ioo 0 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  have hmem := closure_minimal hsY hclosed hzero
  exact hxY (by simpa using hmem)

private theorem convex_complex_pure {m d : ℕ} {C : Complex m}
    (hfin : C.faces.Finite) (hconv : Convex ℝ C.space)
    (hd : Module.finrank ℝ (vectorSpan ℝ C.space) = d) : PureComplex d C := by
  classical
  intro s hs
  let T := hfin.toFinset.filter (fun t => s ⊆ t)
  have hT : ∀ t, t ∈ T ↔ t ∈ C.faces ∧ s ⊆ t := by
    intro t
    simp [T]
  obtain ⟨t, ht, htmax⟩ := Finset.exists_max_image T Finset.card
    ⟨s, (hT s).mpr ⟨hs, Finset.Subset.rfl⟩⟩
  obtain ⟨htC, hst⟩ := (hT t).mp ht
  have hmax (u) (hu : u ∈ C.faces) (htu : t ⊆ u) : u ⊆ t :=
    (Finset.eq_of_subset_of_card_le htu (htmax u ((hT u).mpr ⟨hu, hst.trans htu⟩))).ge
  have hspan : affineSpan ℝ C.space = affineSpan ℝ (t : Set (Coord m)) := by
    apply le_antisymm
    · exact affineSpan_le.mpr (convex_complex_space_subset_affineSpan hfin hconv htC hmax)
    · exact affineSpan_mono ℝ (Set.Subset.trans (subset_convexHull ℝ _) (C.convexHull_subset_space htC))
  rw [← direction_affineSpan, hspan, direction_affineSpan] at hd
  have he : Set.range ((↑) : t → Coord m) = (t : Set (Coord m)) := by
    simp
  have hne := C.nonempty_of_mem_faces htC
  letI : Nonempty t := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have hc := (C.indep htC).finrank_vectorSpan_add_one
  rw [he, hd, Fintype.card_coe] at hc
  exact ⟨t, htC, hst, hc.symm⟩


private theorem manifold_of_pure_and_lower_links {m n : ℕ} {C : Complex m}
    (hfin : C.faces.Finite) (hp : PureComplex n C)
    (hR : ∀ s ∈ C.faces, s.card = n → (incidentFacets n C s).encard ≤ 2)
    (hLinks : ∀ s ∈ C.faces, s.card < n →
      HasBallLink n C s ∨ PLHomeomorphic (linkSpace C s) (simplexBoundary (n + 2 - s.card))) :
    IsPLManifold n C := by
  classical
  refine ⟨hfin, fun s hs => ⟨hp s hs, ?_⟩⟩
  by_cases h : s.card < n
  · exact hLinks s hs h
  have hc := hp.card_le hs
  rcases (show s.card = n ∨ s.card = n + 1 by omega) with hr | hf
  · have hfi : (linkSpace C s).encard ≤ 2 := by
      rw [ridge_encard_eq (fun _ => hp.card_le) hr]
      exact hR s hs hr
    have hlo : 1 ≤ (linkSpace C s).encard := by
      rw [ridge_encard_eq (fun _ => hp.card_le) hr, one_le_encard_iff_nonempty]
      obtain ⟨t, ht, hst, he⟩ := hp s hs
      exact ⟨t, ht, hst, he⟩
    have hcases : (linkSpace C s).encard = 1 ∨ (linkSpace C s).encard = 2 := by
      have he : (Order.succ 1 : ℕ∞) = 2 := by norm_num [Order.succ_eq_add_one]
      rw [← he] at hfi
      rcases Order.le_succ_iff_eq_or_le.mp hfi with hc | hc
      · exact Or.inr (hc.trans he)
      · exact Or.inl (le_antisymm hc hlo)
    rcases hcases with h₁ | h₂
    · left
      refine ⟨hr.le, ?_⟩
      rw [show n + 1 - s.card = 1 by omega]
      exact plHomeomorphic_of_encard (finite_of_encard_eq_coe (k := 1) h₁)
        (by rw [stdSimplex_unique, encard_singleton, h₁])
    · right
      rw [show n + 2 - s.card = 2 by omega]
      exact plHomeomorphic_of_encard (finite_of_encard_eq_coe (k := 2) h₂)
        (h₂.trans boundary_two_encard.symm)
  · have hmax (t) (ht : t ∈ C.faces) (hst : s ⊆ t) : t ⊆ s :=
      (Finset.eq_of_subset_of_card_le hst (hf ▸ hp.card_le ht)).ge
    right
    rw [linkSpace_empty_of_maximal hmax, show n + 2 - s.card = 1 by omega, boundary_one]
    exact plHomeomorphic_of_encard finite_empty (by simp)

private theorem subcomplex_ridge_bound {m n : ℕ} {C L : Complex m} (hC : C ≤ L)
    (hL : ∀ s ∈ L.faces, s.card = n → (incidentFacets n L s).encard ≤ 2) :
    ∀ s ∈ C.faces, s.card = n → (incidentFacets n C s).encard ≤ 2 := by
  intro s hs hc
  have hsub : incidentFacets n C s ⊆ incidentFacets n L s :=
    fun _ ht => ⟨hC ht.1, ht.2⟩
  exact (encard_le_encard hsub).trans (hL s (hC hs) hc)


private theorem shiftedSimplex_pure {m n : ℕ} {C : Complex m}
    (hfin : C.faces.Finite) {s : Finset (Coord m)}
    (hi : AffineIndependent ℝ ((↑) : s → Coord m)) (hs : s.card = n + 1)
    {ε : ℝ} (hcap : (s.card : ℝ) * ε < 1)
    (hC : C.space = shiftedSimplexMap ε s '' convexHull ℝ (s : Set (Coord m))) :
    PureComplex n C := by
  classical
  let R : ℝ := 1 - (s.card : ℝ) * ε
  let v : Coord m := ∑ v ∈ s, ε • v
  let F : Coord m →ᵃ[ℝ] Coord m :=
    AffineMap.const ℝ _ v + R • AffineMap.id ℝ _
  have hF : (F : Coord m → Coord m) = shiftedSimplexMap ε s := rfl
  have hinj : Function.Injective F := by
    intro x y h
    change v + R • x = v + R • y at h
    have he : R • x = R • y := add_left_cancel h
    have hR : R ≠ 0 := sub_ne_zero.mpr hcap.ne'
    have he' := congrArg (fun z : Coord m => R⁻¹ • z) he
    change R⁻¹ • (R • x) = R⁻¹ • (R • y) at he'
    simpa only [smul_smul, inv_mul_cancel₀ hR, one_smul] using he'
  have he : F '' (s : Set (Coord m)) = Set.range (F ∘ ((↑) : s → Coord m)) := by
    ext x
    simp [Function.comp]
  letI : Nonempty s := by
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < s.card)
    exact ⟨⟨v, hv⟩⟩
  have hc := (hi.map' F hinj).finrank_vectorSpan_add_one
  rw [← he, Fintype.card_coe, hs] at hc
  apply convex_complex_pure hfin
  · rw [hC, ← hF]
    exact (convex_convexHull ℝ _).affine_image _
  · have hSpan : affineSpan ℝ C.space = affineSpan ℝ (F '' (s : Set (Coord m))) := by
      rw [hC, ← hF, AffineMap.image_convexHull, affineSpan_convexHull]
    rw [← direction_affineSpan, hSpan, direction_affineSpan]
    omega


private def cappedHull {m : ℕ} (T : Finset (Coord m))
    (q : Coord m → ℝ) (h : ℝ) : Set (Coord m) :=
  {x | ∃ w, Barycentric T x w ∧ (∑ v ∈ T, w v * q v) ≤ h}

private theorem cappedHull_convex {m : ℕ} {T : Finset (Coord m)}
    {q : Coord m → ℝ} {h : ℝ} :
    Convex ℝ (cappedHull T q h) := by
  intro x ⟨w, hw, hq⟩ y ⟨z, hz, hq'⟩ a b ha hb hab
  refine ⟨fun v => a * w v + b * z v, ⟨fun v => add_nonneg (mul_nonneg ha (hw.nonneg v)) (mul_nonneg hb (hz.nonneg v)), ?_, ?_, ?_⟩, ?_⟩
  · intro v hv
    rw [hw.zero_off v hv, hz.zero_off v hv, mul_zero, mul_zero, add_zero]
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hw.mass, hz.mass]
    simpa using hab
  · simp only [add_smul, mul_smul, sum_add_distrib, ← smul_sum, hw.point, hz.point]
  · simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    calc
      _ ≤ a * h + b * h := add_le_add (mul_le_mul_of_nonneg_left hq ha)
        (mul_le_mul_of_nonneg_left hq' hb)
      _ = h := by rw [← add_mul, hab, one_mul]

private theorem affineSpan_cappedHull {m : ℕ} {T : Finset (Coord m)}
    {q : Coord m → ℝ} {h : ℝ} {p : Coord m}
    (hp : p ∈ T) (hqp : q p < h) :
    affineSpan ℝ (cappedHull T q h) = affineSpan ℝ (T : Set (Coord m)) := by
  classical
  apply le_antisymm
  · exact affineSpan_le.mpr fun _ ⟨w, hw, _⟩ =>
      convexHull_subset_affineSpan _ hw.mem_convexHull
  · apply affineSpan_le.mpr
    intro v hv
    let F := AffineMap.lineMap (k := ℝ) p v
    have hmem (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
        (hq : (1 - a) * q p + a * q v ≤ h) : F a ∈ cappedHull T q h := by
      have h1 := barycentric_vertex hp
      have h2 := barycentric_vertex (show v ∈ T from hv)
      refine ⟨fun i => (1 - a) * (if i = p then 1 else 0) +
          a * (if i = v then 1 else 0), ⟨fun i => by
            have := h1.nonneg i
            have := h2.nonneg i
            positivity, ?_, ?_, ?_⟩, ?_⟩
      · intro i hi
        rw [h1.zero_off i hi, h2.zero_off i hi, mul_zero, mul_zero, add_zero]
      · rw [sum_add_distrib, ← mul_sum, ← mul_sum, h1.mass, h2.mass]
        ring
      · rw [AffineMap.lineMap_apply_module]
        simp only [add_smul, mul_smul, sum_add_distrib, ← smul_sum,
          h1.point, h2.point]
      · simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', if_pos hp, if_pos (show v ∈ T from hv)]
        exact hq
    have hp' : p ∈ affineSpan ℝ (cappedHull T q h) := by
      apply subset_affineSpan ℝ
      simpa [F] using hmem 0 le_rfl zero_le_one (by simpa using hqp.le)
    let a : ℝ := min 1 ((h - q p) / (|q v - q p| + 1))
    have ha : 0 < a := lt_min zero_lt_one (div_pos (sub_pos.mpr hqp) (by positivity))
    have ha' : a ≤ 1 := min_le_left _ _
    have hqa : (1 - a) * q p + a * q v ≤ h := by
      have hle := (le_div_iff₀ (by positivity : 0 < |q v - q p| + 1)).mp
        (min_le_right 1 ((h - q p) / (|q v - q p| + 1)))
      have hmul := mul_le_mul_of_nonneg_left (le_abs_self (q v - q p)) ha.le
      nlinarith
    have haq := subset_affineSpan ℝ _ (hmem a ha.le ha' hqa)
    have hw := (affineSpan ℝ (cappedHull T q h)).smul_vsub_vadd_mem a⁻¹ haq hp' hp'
    change v ∈ affineSpan ℝ (cappedHull T q h)
    simpa only [F, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
      smul_smul, inv_mul_cancel₀ ha.ne', one_smul, sub_add_cancel] using hw

private theorem affine_cappedHull_pure {m n : ℕ} {C : Complex m}
    (hfin : C.faces.Finite) {T : Finset (Coord m)}
    (hi : AffineIndependent ℝ ((↑) : T → Coord m)) (hc : T.card = n + 1)
    {q : Coord m → ℝ} {h : ℝ} {p : Coord m}
    (hp : p ∈ T) (hqp : q p < h)
    (F : Coord m →ᵃ[ℝ] Coord m) (hf : Function.Injective F)
    (he : C.space = F '' cappedHull T q h) : PureComplex n C := by
  classical
  have hSpan : affineSpan ℝ C.space =
      affineSpan ℝ (F '' (T : Set (Coord m))) := by
    rw [he, ← AffineSubspace.map_span, ← AffineSubspace.map_span, affineSpan_cappedHull hp hqp]
  letI : Nonempty T := ⟨⟨p, hp⟩⟩
  have hr : F '' (T : Set (Coord m)) = Set.range (F ∘ ((↑) : T → Coord m)) := by
    ext x
    simp [Function.comp]
  apply convex_complex_pure hfin
  · rw [he]
    exact cappedHull_convex.affine_image F
  · rw [← direction_affineSpan, hSpan, hr, direction_affineSpan]
    have h := (hi.map' F hf).finrank_vectorSpan_add_one
    rw [Fintype.card_coe, hc] at h
    omega


private def shiftedSectorAffine {m : ℕ} (ε : ℝ) (s : Finset (Coord m)) :
    Coord m →ᵃ[ℝ] Coord m :=
  AffineMap.const ℝ _ (∑ v ∈ s, ε • v) + (1 - (s.card : ℝ) * ε) • AffineMap.id ℝ _

private theorem shiftedSectorAffine_injective {m : ℕ} {ε : ℝ}
    {s : Finset (Coord m)} (hR : 0 < 1 - (s.card : ℝ) * ε) :
    Function.Injective (shiftedSectorAffine ε s) := by
  intro x y h
  let R : ℝ := 1 - (s.card : ℝ) * ε
  change (∑ v ∈ s, ε • v) + R • x = (∑ v ∈ s, ε • v) + R • y at h
  have he := congrArg (fun z : Coord m => R⁻¹ • z) (add_left_cancel h)
  change R⁻¹ • (R • x) = R⁻¹ • (R • y) at he
  have hR' : R ≠ 0 := hR.ne'
  simpa only [smul_smul, inv_mul_cancel₀ hR', one_smul] using he

open scoped Classical in
private noncomputable def sectorCost {m : ℕ} (ε : ℝ) (s : Finset (Coord m))
    (c : Coord m → ℝ) (v : Coord m) : ℝ :=
  if v ∈ s then 0 else (1 - (s.card : ℝ) * ε) * c v

open scoped Classical in
private theorem mem_shifted_cappedHull_iff {m : ℕ}
    {s t σ τ : Finset (Coord m)} (ht : t ⊆ s) (hτ : τ ⊆ σ)
    (hd : Disjoint s σ) {ε : ℝ} (hR : 0 < 1 - (s.card : ℝ) * ε)
    {c : Coord m → ℝ} {x : Coord m} :
    x ∈ shiftedSectorAffine ε s '' cappedHull (t ∪ τ) (sectorCost ε s c) ε ↔
      ∃ A B : Coord m → ℝ,
        (∀ v ∈ s, ε ≤ A v) ∧ (∀ z ∈ σ, 0 ≤ B z) ∧
        (∑ v ∈ s, A v) + (∑ z ∈ σ, B z) = 1 ∧
        (∑ z ∈ σ, B z * c z) ≤ ε ∧
        (∑ v ∈ s, A v • v) + (∑ z ∈ σ, B z • z) = x ∧
        (∀ v ∈ s, v ∉ t → A v = ε) ∧ (∀ z ∈ σ, z ∉ τ → B z = 0) := by
  classical
  let R : ℝ := 1 - (s.card : ℝ) * ε
  have hR' : 0 < R := hR
  have htu : t ∪ τ ⊆ s ∪ σ := Finset.union_subset_union ht hτ
  have hnot (z) (hz : z ∈ σ) : z ∉ s := fun hz' => Finset.disjoint_left.mp hd hz' hz
  have hsOff (v) (hv : v ∈ s) (hvt : v ∉ t) : v ∉ t ∪ τ := by
    simpa only [Finset.mem_union, not_or] using
      And.intro hvt (fun hvτ => hnot v (hτ hvτ) hv)
  have hσOff (z) (hz : z ∈ σ) (hzτ : z ∉ τ) : z ∉ t ∪ τ := by
    simpa only [Finset.mem_union, not_or] using And.intro (fun hzt => hnot z hz (ht hzt)) hzτ
  have hmass (w : Coord m → ℝ) :
      (∑ v ∈ s, (ε + R * w v)) + (∑ z ∈ σ, R * w z) =
        (s.card : ℝ) * ε + R * (∑ v ∈ s ∪ σ, w v) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum, ← mul_sum, sum_union hd]
    ring
  have hcap (w : Coord m → ℝ) :
      (∑ z ∈ σ, R * w z * c z) = ∑ v ∈ s ∪ σ, w v * sectorCost ε s c v := by
    have hz : ∑ v ∈ s, w v * sectorCost ε s c v = 0 :=
      sum_eq_zero (fun v hv => by simp [sectorCost, hv])
    rw [sum_union hd, hz, zero_add]
    exact sum_congr rfl (fun v hv => by simp only [sectorCost, if_neg (hnot v hv), R]; ring)
  have hpoint (w : Coord m → ℝ) :
      (∑ v ∈ s, (ε + R * w v) • v) + (∑ z ∈ σ, (R * w z) • z) =
        shiftedSectorAffine ε s (∑ v ∈ s ∪ σ, w v • v) := by
    change _ = (∑ v ∈ s, ε • v) + R • (∑ v ∈ s ∪ σ, w v • v)
    simp only [sum_union hd, add_smul, mul_smul, sum_add_distrib, ← smul_sum, smul_add]
    abel
  constructor
  · rintro ⟨y, ⟨w, hw, hq⟩, rfl⟩
    have hw' := hw.mono htu
    refine ⟨fun v => ε + R * w v, fun z => R * w z,
      fun v _ => le_add_of_nonneg_right (mul_nonneg hR'.le (hw.nonneg v)),
      fun z _ => mul_nonneg hR'.le (hw.nonneg z), ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmass, hw'.mass, mul_one]
      exact add_sub_cancel _ _
    · rwa [hcap, ← sum_subset htu (fun v _ hv => by rw [hw.zero_off v hv, zero_mul])]
    · rw [hpoint, hw'.point]
    · intro v hv hvt
      change ε + R * w v = ε
      rw [hw.zero_off v (hsOff v hv hvt), mul_zero, add_zero]
    · intro z hz hzτ
      change R * w z = 0
      rw [hw.zero_off z (hσOff z hz hzτ), mul_zero]
  · rintro ⟨A, B, hA, hB, hAB, hq, hp, hAt, hBτ⟩
    let w := fun v => if v ∈ s then (A v - ε) / R else
      if v ∈ σ then B v / R else 0
    have hAw (v) (hv : v ∈ s) : ε + R * w v = A v := by
      simp only [w, if_pos hv, mul_div_cancel₀ _ hR'.ne']
      ring
    have hBw (z) (hz : z ∈ σ) : R * w z = B z := by
      simp only [w, if_neg (hnot z hz), if_pos hz, mul_div_cancel₀ _ hR'.ne']
    have hzero (v) (hv : v ∉ t ∪ τ) : w v = 0 := by
      by_cases hs : v ∈ s
      · simp only [w, if_pos hs, hAt v hs (fun h => hv (Finset.mem_union_left τ h)),
          sub_self, zero_div]
      · by_cases hσ : v ∈ σ
        · simp only [w, if_neg hs, if_pos hσ,
            hBτ v hσ (fun h => hv (Finset.mem_union_right t h)), zero_div]
        · simp [w, hs, hσ]
    have hnonneg (v) : 0 ≤ w v := by
      by_cases hs : v ∈ s
      · simpa only [w, if_pos hs] using div_nonneg (sub_nonneg.mpr (hA v hs)) hR'.le
      · by_cases hσ : v ∈ σ
        · simpa [w, hs, hσ] using div_nonneg (hB v hσ) hR'.le
        · simp [w, hs, hσ]
    have hsum : ∑ v ∈ s ∪ σ, w v = 1 := by
      have he := hmass w
      rw [sum_congr rfl hAw, sum_congr rfl hBw, hAB] at he
      have hRsum : R * (∑ v ∈ s ∪ σ, w v) = R := by dsimp only [R] at he; dsimp [R]; linarith
      exact mul_left_cancel₀ hR'.ne' (hRsum.trans (mul_one R).symm)
    refine ⟨∑ v ∈ s ∪ σ, w v • v, ⟨w, ⟨hnonneg, hzero, ?_, ?_⟩, ?_⟩, ?_⟩
    · rwa [sum_subset htu (fun v _ hv => hzero v hv)]
    · rw [sum_subset htu (fun v _ hv => by rw [hzero v hv, zero_smul])]
    · rw [sum_subset htu (fun v _ hv => by rw [hzero v hv, zero_mul]),
        ← hcap, sum_congr rfl (fun z hz => by rw [hBw z hz])]
      exact hq
    · have hs' : (∑ v ∈ s, (ε + R * w v) • v) = ∑ v ∈ s, A v • v :=
        sum_congr rfl (fun v hv => by rw [hAw v hv])
      have hσ' : (∑ z ∈ σ, (R * w z) • z) = ∑ z ∈ σ, B z • z :=
        sum_congr rfl (fun z hz => by rw [hBw z hz])
      rwa [← hpoint, hs', hσ']


private theorem unionWithin_pure {m n : ℕ} {L : Complex m} {ι : Type*}
    {A : ι → Complex m} (hA : ∀ i, A i ≤ L) (hp : ∀ i, PureComplex n (A i)) :
    PureComplex n (unionWithin L A hA) := by
  intro t ht
  obtain ⟨i, hi⟩ := mem_iUnion.mp ht
  obtain ⟨u, hu, htu, hcu⟩ := hp i t hi
  exact ⟨u, mem_iUnion.mpr ⟨i, hu⟩, htu, hcu⟩

open scoped Classical in
private theorem thresholdSector_eq_shifted_cappedHull {m : ℕ} {K : Complex m}
    {s u σ : Finset (Coord m)} (hu : u ∈ (linkComplex K s).faces)
    (hD : convexHull ℝ (σ : Set (Coord m)) ⊆
      convexHull ℝ (u : Set (Coord m)))
    (hd : Disjoint s σ) {a : Coord m} (ha : a ∈ u)
    (hMax : ∀ z ∈ convexHull ℝ (σ : Set (Coord m)), ∀ v ∈ u,
      complexWeight (linkComplex K s) v z ≤ complexWeight (linkComplex K s) a z)
    {ε : ℝ} (hε : 0 < ε) (hR : 0 < 1 - (s.card : ℝ) * ε) :
    thresholdSector K ε s (convexHull ℝ (σ : Set (Coord m))) =
      shiftedSectorAffine ε s '' cappedHull (s ∪ σ)
        (sectorCost ε s (complexWeight (linkComplex K s) a)) ε := by
  ext x
  rw [mem_shifted_cappedHull_iff (t := s) (τ := σ)
    Finset.Subset.rfl Finset.Subset.rfl hd hR]
  constructor
  · intro hx
    obtain ⟨A, B, hA, hB, hsum, hcap, hpt, _⟩ :=
      (thresholdSector_join_coordinates hu hD ha hMax hε).mp hx
    exact ⟨A, B, hA, hB, hsum, hcap, hpt, fun _ h h' => (h' h).elim,
      fun _ h h' => (h' h).elim⟩
  · rintro ⟨A, B, hA, hB, hsum, hcap, rfl, _⟩
    exact (thresholdSector_of_parameters hu hD ha hMax hε hA hB hsum hcap).1

open scoped Classical in
private theorem threshold_family_sector_pure {m n : ℕ} {K C : Complex m}
    (hK : IsPLManifold n K) (hC : C.faces.Finite) {ε : ℝ}
    (hε : 0 < ε) (hsmall : (n + 1 : ℝ) * ε < 1)
    {s : Finset (Coord m)} (hs : s ∈ K.faces)
    (F : ThresholdSectorFamily n K ε s) (i : Fin F.count)
    (hspace : C.space = thresholdSector K ε s (F.direction i)) : PureComplex n C := by
  have hsc := pure_card_le hK hs
  have hR : 0 < 1 - (s.card : ℝ) * ε := by
    have h' : (s.card : ℝ) ≤ n + 1 := by exact_mod_cast hsc
    exact sub_pos.mpr ((mul_le_mul_of_nonneg_right h' hε.le).trans_lt hsmall)
  rcases F.order with ⟨hcard, _, hdir⟩ | ⟨M, S, _, hdir, hmax⟩
  · apply shiftedSimplex_pure hC (K.indep hs) hcard (sub_pos.mp hR)
    rw [hspace, hdir, thresholdSector_empty_convexHull hs hε (sub_pos.mp hR)]
  · obtain ⟨u, hu, hD, a, ha, hMax⟩ := hmax i
    rw [hdir i] at hD hMax hspace
    obtain ⟨hd, hind⟩ := transverseJoin_independent hu hD (M.indep (S.mem_faces i))
    obtain ⟨p, hp⟩ := K.nonempty_of_mem_faces hs
    have hsize : (s ∪ S.facet i).card = n + 1 := by
      have hsu := pure_card_le hK hu.2.2
      rw [card_union_of_disjoint hu.2.1] at hsu
      have hpos := card_pos.mpr ((linkComplex K s).nonempty_of_mem_faces hu)
      rw [card_union_of_disjoint hd, S.card_facet]
      omega
    rw [thresholdSector_eq_shifted_cappedHull hu hD hd ha hMax hε hR] at hspace
    refine affine_cappedHull_pure hC hind hsize (Finset.mem_union_left _ hp) ?_
      _ (shiftedSectorAffine_injective hR) hspace
    simpa [sectorCost, hp] using hε


private theorem subcomplex_le_of_space_subset {m : ℕ} {L P Q : Complex m}
    (hP : P ≤ L) (hQ : Q ≤ L) (h : P.space ⊆ Q.space) : P ≤ Q := by
  intro t ht
  obtain ⟨x, w, hw, hpos⟩ := positiveBarycentric_exists (P.nonempty_of_mem_faces ht)
  obtain ⟨u, hu, hxu⟩ := mem_space_iff.mp
    (h (P.convexHull_subset_space ht hw.mem_convexHull))
  exact Q.down_closed hu (subset_of_mem_convexHull_positive (hP ht) (hQ hu) hw hpos hxu)
    (P.nonempty_of_mem_faces ht)

private theorem regionComplex_exposed_space {m : ℕ} {Q : Complex m}
    (f : Coord m →ᵃ[ℝ] ℝ) (hf : ∀ x ∈ Q.space, 0 ≤ f x) :
    (regionComplex Q {x | f x = 0}).space = {x ∈ Q.space | f x = 0} := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    exact ⟨Q.convexHull_subset_space ht.1 hxt, ht.2 hxt⟩
  · rintro ⟨hx, hf₀⟩
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    obtain ⟨w, hw⟩ := barycentric_exists hxt
    let u := t.filter (fun v => f v = 0)
    have hut : u ⊆ t := Finset.filter_subset _ _
    have hf' (v) (hv : v ∈ t) : 0 ≤ f v :=
      hf v (Q.convexHull_subset_space ht (subset_convexHull ℝ _ hv))
    have he := (hw.affine_apply f).symm.trans hf₀
    have he' := (sum_eq_zero_iff_of_nonneg
      (fun v hv => mul_nonneg (hw.nonneg v) (hf' v hv))).mp he
    have hu : Barycentric u x w := hw.restrict hut fun v hv => by
      by_cases hvt : v ∈ t
      · exact (mul_eq_zero.mp (he' v hvt)).resolve_right (fun h =>
          hv (mem_filter.mpr ⟨hvt, h⟩))
      · exact hw.zero_off v hvt
    have hne : u.Nonempty := by
      by_contra! h
      simpa [h] using hu.mass
    refine mem_space_iff.mpr ⟨u, ⟨Q.down_closed ht hut hne, ?_⟩, hu.mem_convexHull⟩
    intro y hy
    obtain ⟨z, hz⟩ := barycentric_exists hy
    change f y = 0
    rw [hz.affine_apply f]
    exact sum_eq_zero fun v hv => by rw [(mem_filter.mp hv).2, mul_zero]

private theorem cappedHull_erase_iff {m : ℕ} {T : Finset (Coord m)}
    {q : Coord m → ℝ} {h : ℝ} {v x : Coord m} :
    x ∈ cappedHull (T.erase v) q h ↔
      ∃ w, Barycentric T x w ∧ (∑ u ∈ T, w u * q u) ≤ h ∧ w v = 0 := by
  classical
  have hs := erase_subset v T
  constructor
  · rintro ⟨w, hw, hq⟩
    refine ⟨w, hw.mono hs, ?_, hw.zero_off _ (Finset.notMem_erase _ _)⟩
    change ∑ u ∈ T, w u * q u ≤ h
    rwa [← sum_subset hs (fun u _ hu => by
      change w u * q u = 0
      rw [hw.zero_off _ hu, zero_mul])]
  · rintro ⟨w, hw, hq, hv⟩
    have hz (u) (hu : u ∉ T.erase v) : w u = 0 := by
      by_cases h : u = v
      · exact h ▸ hv
      · exact hw.zero_off u (fun hT => hu (mem_erase.mpr ⟨h, hT⟩))
    refine ⟨w, hw.restrict hs hz, ?_⟩
    rwa [sum_subset hs (fun u _ hu => by rw [hz u hu, zero_mul])]

private theorem affine_cappedHull_interface_pure {m n : ℕ} {Q J : Complex m}
    (hQ : Q.faces.Finite) (hJ : J ≤ Q) (hn : 0 < n)
    {T E s : Finset (Coord m)} (hE : E ⊆ T) (hs : s ⊆ T)
    (hi : AffineIndependent ℝ ((↑) : T → Coord m)) (hc : T.card = n + 1)
    {q : Coord m → ℝ} {h : ℝ} (hbelow : ∀ v ∈ s, q v < h)
    (habove : ∀ v ∈ T, v ∉ s → h < q v)
    (F G : Coord m →ᵃ[ℝ] Coord m)
    (hGF : Function.LeftInverse G F)
    (hspace : Q.space = F '' cappedHull T q h)
    (hspaceJ : J.space = ⋃ v ∈ E, F '' cappedHull (T.erase v) q h) :
    PureComplex (n - 1) J := by
  classical
  obtain ⟨f, hf⟩ := simplex_affine_weights hi
  let A := fun v : E => regionComplex Q {x | f v.val (G x) = 0}
  have hA (v : E) : A v ≤ Q := regionComplex_le _ _
  have hAs (v : E) : (A v).space = F '' cappedHull (T.erase v.val) q h := by
    have hnneg : ∀ x ∈ Q.space, 0 ≤ (f v.val).comp G x := by
      rw [hspace]
      rintro _ ⟨y, ⟨w, hw, _⟩, rfl⟩
      change 0 ≤ f v.val (G (F y))
      rw [hGF y, hf y w hw]
      exact hw.nonneg _
    rw [show (A v).space = {x ∈ Q.space | f v.val (G x) = 0} from
      regionComplex_exposed_space ((f v.val).comp G) hnneg, hspace]
    ext x
    constructor
    · rintro ⟨⟨y, ⟨w, hw, hq⟩, rfl⟩, hf₀⟩
      change f v.val (G (F y)) = 0 at hf₀
      rw [hGF y, hf y w hw] at hf₀
      exact ⟨y, cappedHull_erase_iff.mpr ⟨w, hw, hq, hf₀⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨w, hw, hq, hv⟩ := cappedHull_erase_iff.mp hy
      refine ⟨⟨y, ⟨w, hw, hq⟩, rfl⟩, ?_⟩
      change f v.val (G (F y)) = 0
      rw [hGF y, hf y w hw, hv]
  have hAp (v : E) : PureComplex (n - 1) (A v) := by
    by_cases hn' : (s.erase v.val).Nonempty
    · obtain ⟨p, hp⟩ := hn'
      obtain ⟨hnp, hps⟩ := mem_erase.mp hp
      let e : (T.erase v.val : Finset (Coord m)) ↪ T :=
        ⟨fun u => ⟨u.val, erase_subset v.val T u.property⟩,
          fun _ _ h => Subtype.ext (congrArg (fun x : T => x.val) h)⟩
      exact affine_cappedHull_pure (hQ.subset (hA v)) (hi.comp_embedding e)
        (by rw [card_erase_of_mem (hE v.property), hc]; omega)
        (mem_erase.mpr ⟨hnp, hs hps⟩) (hbelow p hps) F hGF.injective (hAs v)
    · have he : cappedHull (T.erase v.val) q h = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨w, hw, hq⟩
        obtain ⟨u, hu, hwu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
          rw [hw.mass]; exact one_ne_zero)
        have hstrict (z) (hz : z ∈ T.erase v.val) : h < q z := by
          obtain ⟨hzv, hzT⟩ := mem_erase.mp hz
          exact habove z hzT (fun hzs => hn' ⟨z, mem_erase.mpr ⟨hzv, hzs⟩⟩)
        have hlt := sum_lt_sum
          (fun z hz => mul_le_mul_of_nonneg_left (hstrict z hz).le (hw.nonneg z))
          ⟨u, hu, mul_lt_mul_of_pos_left (hstrict u hu) (lt_of_le_of_ne (hw.nonneg u) hwu.symm)⟩
        rw [← sum_mul, hw.mass, one_mul] at hlt
        exact (not_lt_of_ge hq) hlt
      have h0 : (A v).space = ∅ := by rw [hAs, he, Set.image_empty]
      intro u hu
      obtain ⟨z, hz⟩ := (A v).nonempty_of_mem_faces hu
      have hz' := (A v).convexHull_subset_space hu (subset_convexHull ℝ _ hz)
      rw [h0] at hz'
      exact hz'.elim
  have hU : (unionWithin Q A hA).space = J.space := by
    rw [space_unionWithin, hspaceJ]
    simp only [hAs]
    ext x
    exact ⟨fun h => by
      obtain ⟨⟨v, hv⟩, hx⟩ := mem_iUnion.mp h
      exact mem_iUnion₂.mpr ⟨v, hv, hx⟩, fun h => by
      obtain ⟨v, hv, hx⟩ := mem_iUnion₂.mp h
      exact mem_iUnion.mpr ⟨⟨v, hv⟩, hx⟩⟩
  have heq : unionWithin Q A hA = J := le_antisymm
    (subcomplex_le_of_space_subset (unionWithin_le _) hJ hU.subset)
    (subcomplex_le_of_space_subset hJ (unionWithin_le _) hU.symm.subset)
  rw [← heq]
  exact unionWithin_pure hA hAp

private noncomputable def unshiftedSectorAffine {m : ℕ} (ε : ℝ) (s : Finset (Coord m)) :
    Coord m →ᵃ[ℝ] Coord m :=
  (1 - (s.card : ℝ) * ε)⁻¹ •
    (AffineMap.id ℝ _ - AffineMap.const ℝ _ (∑ v ∈ s, ε • v))

private theorem shiftedSectorAffine_leftInverse {m : ℕ} {ε : ℝ}
    {s : Finset (Coord m)} (hR : 0 < 1 - (s.card : ℝ) * ε) :
    Function.LeftInverse (unshiftedSectorAffine ε s) (shiftedSectorAffine ε s) := by
  intro x
  let R : ℝ := 1 - (s.card : ℝ) * ε
  let p : Coord m := ∑ v ∈ s, ε • v
  change R⁻¹ • (p + R • x - p) = x
  have hR' : R ≠ 0 := hR.ne'
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR', one_smul]

open scoped Classical in
private theorem threshold_marked_cappedHull_interface {m : ℕ} {K : Complex m}
    {s u σ E : Finset (Coord m)} (hu : u ∈ (linkComplex K s).faces)
    (hD : convexHull ℝ (σ : Set (Coord m)) ⊆
      convexHull ℝ (u : Set (Coord m)))
    (hd : Disjoint s σ) (hE : E ⊆ σ) {a : Coord m} (ha : a ∈ u)
    (hMax : ∀ z ∈ convexHull ℝ (σ : Set (Coord m)), ∀ v ∈ u,
      complexWeight (linkComplex K s) v z ≤ complexWeight (linkComplex K s) a z)
    {ε : ℝ} (hε : 0 < ε) (hR : 0 < 1 - (s.card : ℝ) * ε)
    {W : Set (Coord m)}
    (hW : ∀ x, x ∈ W ↔ ∃ A B, SectorCoordinates K ε s σ a x A B ∧
      ((∃ v ∈ s, A v = ε) ∨ ∃ z ∈ E, B z = 0)) :
    W = ⋃ v ∈ s ∪ E, shiftedSectorAffine ε s '' cappedHull ((s ∪ σ).erase v)
      (sectorCost ε s (complexWeight (linkComplex K s) a)) ε := by
  classical
  let c := complexWeight (linkComplex K s) a
  have hs (v) (hv : v ∈ s) :
      (s ∪ σ).erase v = s.erase v ∪ σ := by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem
      (fun hv' => (Finset.disjoint_left.mp hd) hv hv')]
  have hz (z) (hz : z ∈ E) :
      (s ∪ σ).erase z = s ∪ σ.erase z := by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem
      (fun hz' => (Finset.disjoint_left.mp hd) hz' (hE hz))]
  ext x
  rw [hW]
  constructor
  · rintro ⟨A, B, ⟨hA, hB, hsum, hcap, hpoint, _⟩, h⟩
    rcases h with ⟨v, hv, hv'⟩ | ⟨z, hzE, hz'⟩
    · apply mem_iUnion₂.mpr
      refine ⟨v, Finset.mem_union_left _ hv, ?_⟩
      rw [hs v hv, mem_shifted_cappedHull_iff (erase_subset v s) Finset.Subset.rfl hd hR]
      refine ⟨A, B, hA, hB, hsum, hcap, hpoint, ?_, fun _ h h' => (h' h).elim⟩
      intro w hw hw'
      by_cases he : w = v
      · exact he.symm ▸ hv'
      · exact (hw' (mem_erase.mpr ⟨he, hw⟩)).elim
    · apply mem_iUnion₂.mpr
      refine ⟨z, Finset.mem_union_right _ hzE, ?_⟩
      rw [hz z hzE, mem_shifted_cappedHull_iff Finset.Subset.rfl (erase_subset z σ) hd hR]
      refine ⟨A, B, hA, hB, hsum, hcap, hpoint, fun _ h h' => (h' h).elim, ?_⟩
      intro w hw hw'
      by_cases he : w = z
      · exact he.symm ▸ hz'
      · exact (hw' (mem_erase.mpr ⟨he, hw⟩)).elim
  · intro hx
    obtain ⟨v, hv, hx⟩ := mem_iUnion₂.mp hx
    rcases Finset.mem_union.mp hv with hv | hv
    · rw [hs v hv, mem_shifted_cappedHull_iff (erase_subset v s) Finset.Subset.rfl hd hR] at hx
      obtain ⟨A, B, hA, hB, hsum, hcap, rfl, hAt, _⟩ := hx
      exact ⟨A, B, ⟨hA, hB, hsum, hcap, rfl,
        (thresholdSector_of_parameters hu hD ha hMax hε hA hB hsum hcap).2⟩,
        Or.inl ⟨v, hv, hAt v hv (Finset.notMem_erase _ _)⟩⟩
    · rw [hz v hv, mem_shifted_cappedHull_iff Finset.Subset.rfl (erase_subset v σ) hd hR] at hx
      obtain ⟨A, B, hA, hB, hsum, hcap, rfl, _, hBτ⟩ := hx
      exact ⟨A, B, ⟨hA, hB, hsum, hcap, rfl,
        (thresholdSector_of_parameters hu hD ha hMax hε hA hB hsum hcap).2⟩,
        Or.inr ⟨v, hv, hBτ v (hE hv) (Finset.notMem_erase _ _)⟩⟩

private theorem cappedHull_zero {m : ℕ} {T : Finset (Coord m)}
    {ε : ℝ} (hε : 0 ≤ ε) :
    cappedHull T 0 ε = convexHull ℝ (T : Set (Coord m)) := by
  ext x
  refine ⟨fun ⟨w, hw, _⟩ => hw.mem_convexHull, fun hx => ?_⟩
  obtain ⟨w, hw⟩ := barycentric_exists hx
  exact ⟨w, hw, by simpa using hε⟩

open scoped Classical in
private theorem threshold_maximal_cappedHull_interface {m : ℕ} {K : Complex m}
    {s : Finset (Coord m)} (hs : s ∈ K.faces) {ε : ℝ} (hε : 0 < ε)
    (hR : 0 < 1 - (s.card : ℝ) * ε) :
    thresholdSector K ε s ∅ ∩ thresholdWall K ε s =
      ⋃ v ∈ s, shiftedSectorAffine ε s '' cappedHull (s.erase v) 0 ε := by
  classical
  let R : ℝ := 1 - (s.card : ℝ) * ε
  have hR' : 0 < R := hR
  let F := shiftedSectorAffine ε s
  have he : thresholdSector K ε s ∅ = F '' convexHull ℝ (s : Set (Coord m)) :=
    thresholdSector_empty_convexHull hs hε (sub_pos.mp hR)
  have hweight {y w} (hw : Barycentric s y w) (v) (hv : v ∈ s) :
      complexWeight K v (F y) = ε + R * w v := by
    let q := fun u => if u ∈ s then ε + R * w u else 0
    have hq : Barycentric s (F y) q := by
      refine ⟨fun u => ?_, fun u hu => if_neg hu, ?_, ?_⟩
      · by_cases hu : u ∈ s
        · simpa only [q, if_pos hu] using add_nonneg hε.le (mul_nonneg hR'.le (hw.nonneg u))
        · simp [q, hu]
      · rw [sum_congr rfl (fun u hu => if_pos hu), sum_add_distrib,
          sum_const, nsmul_eq_mul, ← mul_sum, hw.mass, mul_one]
        exact add_sub_cancel _ _
      · rw [sum_congr rfl (fun u hu => by rw [show q u = _ from if_pos hu])]
        simp only [add_smul, mul_smul, sum_add_distrib, ← smul_sum, hw.point]
        rfl
    rw [complexWeight_eq hs hq]
    exact if_pos hv
  ext x
  constructor
  · rintro ⟨hx, hw⟩
    obtain ⟨v, hv, hvis⟩ := (thresholdWall_at_sector hx).mp hw
    rw [he] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨w, hw⟩ := barycentric_exists hy
    rw [hweight hw v hv] at hvis
    have hz : w v = 0 := (mul_eq_zero.mp (by linarith : R * w v = 0)).resolve_left hR'.ne'
    exact mem_iUnion₂.mpr ⟨v, hv, y, cappedHull_erase_iff.mpr
      ⟨w, hw, by simpa using hε.le, hz⟩, rfl⟩
  · intro hx
    obtain ⟨v, hv, y, hy, rfl⟩ := mem_iUnion₂.mp hx
    obtain ⟨w, hw, _, hv₀⟩ := cappedHull_erase_iff.mp hy
    have hs' : F y ∈ thresholdSector K ε s ∅ := he.symm ▸
      mem_image_of_mem F hw.mem_convexHull
    refine ⟨hs', (thresholdWall_at_sector hs').mpr ⟨v, hv, ?_⟩⟩
    rw [hweight hw v hv, hv₀, mul_zero, add_zero]


open scoped Classical in
private theorem simpliciallyIsomorphic_of_image_faces {m p : ℕ} {K : Complex m} {N : Complex p}
    {f : Coord m → Coord p}
    (hf : InjOn f K.vertices) (hN : N.faces = (fun t => t.image f) '' K.faces) :
    SimpliciallyIsomorphic K N := by
  classical
  have hNv : N.vertices = f '' K.vertices := by
    ext y
    rw [SimplicialComplex.mem_vertices, hN]
    constructor
    · rintro ⟨t, ht, he⟩
      have hy : y ∈ t.image f := by
        change t.image f = {y} at he
        rw [he]
        exact Finset.mem_singleton_self _
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨x, complex_face_vertex ht hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨{x}, SimplicialComplex.mem_vertices.mp hx, Finset.image_singleton f x⟩
  have hmaps (x : K.vertices) : f x.val ∈ N.vertices := hNv.symm ▸ mem_image_of_mem _ x.property
  let f' : K.vertices → N.vertices := fun x => ⟨f x.val, hmaps x⟩
  have hbij : Function.Bijective f' := by
    refine ⟨fun x y h => Subtype.ext (hf x.property y.property (congrArg Subtype.val h)), ?_⟩
    intro y
    obtain ⟨x, hx, he⟩ := hNv.subset y.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  let e := Equiv.ofBijective f' hbij
  refine ⟨e, fun t => ?_⟩
  let T := t.map (Function.Embedding.subtype _)
  have he : t.map (e.toEmbedding.trans (Function.Embedding.subtype _)) = T.image f := by
    ext v
    simp [T, e, f']
  rw [he, hN]
  change T ∈ K.faces ↔ T.image f ∈ (fun t => t.image f) '' K.faces
  refine ⟨fun ht => ⟨T, ht, rfl⟩, ?_⟩
  rintro ⟨u, hu, hEq⟩
  change u.image f = T.image f at hEq
  suffices T = u by rwa [this]
  ext v
  constructor
  · intro hv
    obtain ⟨hv', hv's, rfl⟩ := mem_map.mp hv
    have hx : f hv'.val ∈ u.image f := hEq.symm ▸ Finset.mem_image_of_mem _ hv
    obtain ⟨x, hx, h⟩ := Finset.mem_image.mp hx
    change hv'.val ∈ u
    exact (hf (complex_face_vertex hu hx) hv'.property h) ▸ hx
  · intro hv
    have hx : f v ∈ T.image f := hEq ▸ Finset.mem_image_of_mem _ hv
    obtain ⟨x, hx, h⟩ := Finset.mem_image.mp hx
    obtain ⟨x', hxt, rfl⟩ := mem_map.mp hx
    have he : x'.val = v := hf x'.property (complex_face_vertex hu hv) h
    change x'.val ∈ T at hx
    exact he ▸ hx

private theorem simpliciallyIsomorphic_symm {m p : ℕ} {K : Complex m} {N : Complex p}
    (h : SimpliciallyIsomorphic K N) : SimpliciallyIsomorphic N K := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun s => ?_⟩
  specialize he (s.map e.symm.toEmbedding)
  rw [Finset.map_map, Finset.map_map] at he
  have hc : e.symm.toEmbedding.trans (e.toEmbedding.trans (Function.Embedding.subtype _)) =
      Function.Embedding.subtype _ := by ext x; simp
  rw [hc] at he
  exact he.symm

private theorem simpliciallyIsomorphic_trans {m p q : ℕ}
    {K : Complex m} {N : Complex p} {L : Complex q}
    (h : SimpliciallyIsomorphic K N) (h' : SimpliciallyIsomorphic N L) :
    SimpliciallyIsomorphic K L := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  refine ⟨e.trans f, fun s => (he s).trans ?_⟩
  specialize hf (s.map e.toEmbedding)
  rwa [Finset.map_map, Finset.map_map] at hf

private theorem transportComplex_iso {m p : ℕ} {K : Complex m} {N : Complex p}
    {f : Coord m → Coord p}
    {g : Coord p → Coord m} (hf : AffineComplexMap K N f)
    (hg : AffineComplexMap N K g) (hgf : ∀ x ∈ K.space, g (f x) = x)
    {M : Complex m} (hM : IsSubdivision M K) :
    SimpliciallyIsomorphic M (transportComplex hf hg hgf hM) := by
  apply simpliciallyIsomorphic_of_image_faces ?_ rfl
  intro x hx y hy he
  have hxs : x ∈ K.space := hM.2.1 ▸ M.vertices_subset_space hx
  have hys : y ∈ K.space := hM.2.1 ▸ M.vertices_subset_space hy
  rw [← hgf x hxs, ← hgf y hys, he]

private theorem plHomeomorphic_trans {m p q : ℕ}
    {A : Set (Coord m)} {B : Set (Coord p)}
    {D : Set (Coord q)}
    (h : PLHomeomorphic A B) (h' : PLHomeomorphic B D) : PLHomeomorphic A D := by
  obtain ⟨K, N, hK, hN, hKA, hNB, hiso⟩ := h
  obtain ⟨U, V, hU, _, hUB, hVD, hiso'⟩ := h'
  obtain ⟨R, hRN, hRU, _⟩ := exists_common_subdivision hN hU (hNB.trans hUB.symm)
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := simpliciallyIsomorphic_affineMaps hiso
  obtain ⟨u, v, hu, hv, hvu, huv⟩ := simpliciallyIsomorphic_affineMaps hiso'
  have hRK := transportComplex_subdivision hg hf hfg hgf hRN
  have hRV := transportComplex_subdivision hu hv hvu huv hRU
  refine ⟨_, _, hRK.1, hRV.1, hRK.2.1.trans hKA, hRV.2.1.trans hVD, ?_⟩
  exact simpliciallyIsomorphic_trans (simpliciallyIsomorphic_symm (transportComplex_iso hg hf hfg hRN))
    (transportComplex_iso hu hv hvu hRU)


private theorem plHomeomorphic_symm {m p : ℕ}
    {A : Set (Coord m)} {B : Set (Coord p)}
    (h : PLHomeomorphic A B) : PLHomeomorphic B A := by
  obtain ⟨K, L, hK, hL, hKA, hLB, hKL⟩ := h
  exact ⟨L, K, hL, hK, hLB, hKA, simpliciallyIsomorphic_symm hKL⟩

open scoped Classical in
private structure HullEmbedding {m p : ℕ} (K : Complex m)
    (f : Coord m → Coord p) : Prop where
  injOn : InjOn f K.space
  map_hull : ∀ t ∈ K.faces,
    f '' convexHull ℝ (t : Set (Coord m)) =
      convexHull ℝ ((t.image f : Finset _) : Set (Coord p))

open scoped Classical in
private theorem HullEmbedding.independent {m p : ℕ} {K : Complex m}
    {f : Coord m → Coord p} (h : HullEmbedding K f)
    {t : Finset (Coord m)} (ht : t ∈ K.faces) :
    AffineIndependent ℝ ((↑) : t.image f → Coord p) := by
  classical
  by_contra hi
  obtain ⟨b, w, hw, hwpos⟩ := positiveBarycentric_exists (K.nonempty_of_mem_faces ht)
  have hb : f b ∈ convexHull ℝ ((t.image f : Finset _) : Set (Coord p)) :=
    h.map_hull _ ht ▸ mem_image_of_mem f hw.mem_convexHull
  obtain ⟨⟨y, hy⟩, hyh⟩ := Caratheodory.mem_convexHull_erase hi hb
  obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
  change f b ∈ convexHull ℝ (((t.image f).erase y : Finset _) : Set (Coord p)) at hyh
  subst y
  have htH : (t : Set (Coord m)) ⊆ K.space :=
    (subset_convexHull ℝ _).trans (K.convexHull_subset_space ht)
  have he : (t.image f).erase (f x) = (t.erase x).image f := by
    ext y
    simp only [mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hne, z, hz, rfl⟩
      exact ⟨z, ⟨fun e => hne (congrArg f e), hz⟩, rfl⟩
    · rintro ⟨z, ⟨hne, hz⟩, rfl⟩
      exact ⟨fun he => hne (h.injOn (htH hz) (htH hx) he), z, hz, rfl⟩
  rw [he] at hyh
  have hne : (t.erase x).Nonempty := by
    by_contra! hz
    simpa [hz] using hyh
  have ht' := K.down_closed ht (erase_subset x t) hne
  rw [← h.map_hull _ ht'] at hyh
  obtain ⟨z, hz, he⟩ := hyh
  have hzb := h.injOn (K.convexHull_subset_space ht' hz)
    (K.convexHull_subset_space ht hw.mem_convexHull) he
  exact barycentric_notMem_affineSpan_erase hw (K.indep ht) hx
    (hwpos x hx).ne' (convexHull_subset_affineSpan _ (hzb ▸ hz))

open scoped Classical in
private def HullEmbedding.imageComplex {m p : ℕ} {K : Complex m}
    {f : Coord m → Coord p} (h : HullEmbedding K f) : Complex p := by
  classical
  refine complexOfGenerators ((fun t => t.image f) '' K.faces) ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact h.independent ht
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu, rfl⟩ y ⟨hyt, hyu⟩
    rw [← h.map_hull _ ht] at hyt
    rw [← h.map_hull _ hu] at hyu
    obtain ⟨x, hx, rfl⟩ := hyt
    obtain ⟨z, hz, he⟩ := hyu
    have hzx := h.injOn (K.convexHull_subset_space hu hz) (K.convexHull_subset_space ht hx) he
    have hxu := K.inter_subset_convexHull ht hu ⟨hx, hzx ▸ hz⟩
    rw [← coe_inter] at hxu
    have hne : (t ∩ u).Nonempty := by
      by_contra! he'
      simpa [he'] using hxu
    have htu := K.down_closed ht Finset.inter_subset_left hne
    have hxI : f x ∈ convexHull ℝ (((t ∩ u).image f : Finset _) : Set (Coord p)) :=
      h.map_hull _ htu ▸ mem_image_of_mem f hxu
    refine convexHull_mono (coe_subset.mpr ?_) hxI
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_of_mem_inter_left hv),
      Finset.mem_image_of_mem _ (Finset.mem_of_mem_inter_right hv)⟩

open scoped Classical in
private theorem HullEmbedding.imageComplex_faces {m p : ℕ} {K : Complex m}
    {f : Coord m → Coord p} (h : HullEmbedding K f) :
    h.imageComplex.faces = (fun t => t.image f) '' K.faces := by
  classical
  ext s
  constructor
  · rintro ⟨hne, _, ⟨t, ht, rfl⟩, hst⟩
    let u := t.filter (fun x => f x ∈ s)
    have he : u.image f = s := by
      ext y
      simp only [u, Finset.mem_image, mem_filter]
      exact ⟨fun ⟨x, ⟨_, hx⟩, e⟩ => e ▸ hx, fun hy => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hst hy)
        exact ⟨x, ⟨hx, hy⟩, rfl⟩⟩
    have hu : u.Nonempty := Finset.Nonempty.of_image (he.symm ▸ hne)
    exact ⟨u, K.down_closed ht (Finset.filter_subset _ _) hu, he⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(K.nonempty_of_mem_faces ht).image f, _, ⟨t, ht, rfl⟩, Finset.Subset.rfl⟩

open scoped Classical in
private theorem HullEmbedding.imageComplex_space {m p : ℕ} {K : Complex m}
    {f : Coord m → Coord p} (h : HullEmbedding K f) :
    h.imageComplex.space = f '' K.space := by
  classical
  ext y
  simp only [mem_space_iff, h.imageComplex_faces]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hy⟩
    rw [← h.map_hull _ ht] at hy
    exact image_mono (K.convexHull_subset_space ht) hy
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    exact ⟨t.image f, ⟨t, ht, rfl⟩, h.map_hull _ ht ▸ mem_image_of_mem f hxt⟩

private theorem HullEmbedding.plHomeomorphic {m p : ℕ} {K : Complex m}
    {f : Coord m → Coord p} (h : HullEmbedding K f)
    (hfin : K.faces.Finite) : PLHomeomorphic K.space (f '' K.space) := by
  classical
  refine ⟨K, h.imageComplex, hfin, ?_, rfl, h.imageComplex_space, ?_⟩
  · rw [h.imageComplex_faces]
    exact hfin.image _
  · exact simpliciallyIsomorphic_of_image_faces
      (h.injOn.mono K.vertices_subset_space) h.imageComplex_faces


private noncomputable def projectiveMap {m p : ℕ}
    (A : Coord m →ᵃ[ℝ] Coord p)
    (d : Coord m →ᵃ[ℝ] ℝ) (x : Coord m) :
    Coord p :=
  (d x)⁻¹ • A x

private theorem projectiveMap_lineMap {m p : ℕ}
    (A : Coord m →ᵃ[ℝ] Coord p)
    (d : Coord m →ᵃ[ℝ] ℝ)
    {x y : Coord m} (hx : 0 < d x) (hy : 0 < d y)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    let r := d (AffineMap.lineMap x y t)
    (t * d y / r) ∈ Set.Icc 0 1 ∧
      projectiveMap A d (AffineMap.lineMap x y t) =
        AffineMap.lineMap (projectiveMap A d x) (projectiveMap A d y) (t * d y / r) := by
  dsimp only
  let r := d (AffineMap.lineMap x y t)
  have hr : r = (1 - t) * d x + t * d y := by
    change d (AffineMap.lineMap x y t) = _
    rw [d.apply_lineMap, AffineMap.lineMap_apply_ring]
  have hpos : 0 < r := by
    rw [hr]
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]
      simpa using hx
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hx.le) (mul_pos h hy)
  have hle : t * d y ≤ r := by rw [hr]; linarith [mul_nonneg (sub_nonneg.mpr ht.2) hx.le]
  refine ⟨⟨div_nonneg (mul_nonneg ht.1 hy.le) hpos.le, (div_le_one₀ hpos).mpr hle⟩, ?_⟩
  have hleft : (1 - t * d y / r) * (d x)⁻¹ = r⁻¹ * (1 - t) := by
    field_simp [hpos.ne', hx.ne']
    linarith only [hr]
  have hright : (t * d y / r) * (d y)⁻¹ = r⁻¹ * t := by
    field_simp [hpos.ne', hy.ne']
  change r⁻¹ • A (AffineMap.lineMap x y t) = _
  rw [A.apply_lineMap, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
  change r⁻¹ • ((1 - t) • A x + t • A y) =
    (1 - t * d y / r) • ((d x)⁻¹ • A x) + (t * d y / r) • ((d y)⁻¹ • A y)
  simp only [smul_add, smul_smul, hleft, hright]

private theorem projectiveMap_image_segment {m p : ℕ}
    (A : Coord m →ᵃ[ℝ] Coord p)
    (d : Coord m →ᵃ[ℝ] ℝ)
    {x y : Coord m} (hx : 0 < d x) (hy : 0 < d y) :
    projectiveMap A d '' segment ℝ x y =
      segment ℝ (projectiveMap A d x) (projectiveMap A d y) := by
  simp only [segment_eq_image_lineMap]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨hr, he⟩ := projectiveMap_lineMap A d hx hy ht
    exact ⟨_, hr, he.symm⟩
  · rintro _ ⟨t, ht, rfl⟩
    let r := (1 - t) * d y + t * d x
    have hr : 0 < r := by
      dsimp [r]
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h]
        simpa using hy
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hy.le) (mul_pos h hx)
    let u := t * d x / r
    have hu : u ∈ Set.Icc 0 1 := ⟨div_nonneg (mul_nonneg ht.1 hx.le) hr.le,
      (div_le_one₀ hr).mpr (by
        dsimp [r]
        linarith [mul_nonneg (sub_nonneg.mpr ht.2) hy.le])⟩
    refine ⟨AffineMap.lineMap x y u, ⟨u, hu, rfl⟩, ?_⟩
    have he := (projectiveMap_lineMap A d hx hy hu).2
    have hdu : d (AffineMap.lineMap x y u) = d x * d y / r := by
      rw [d.apply_lineMap, AffineMap.lineMap_apply_ring]
      dsimp only [u]
      field_simp [hr.ne']
      dsimp only [r]
      ring
    rw [he, hdu]
    congr 1
    dsimp only [u]
    field_simp [hr.ne', hx.ne', hy.ne']

private theorem projectiveMap_image_convexHull {m p : ℕ}
    (A : Coord m →ᵃ[ℝ] Coord p)
    (d : Coord m →ᵃ[ℝ] ℝ)
    {S : Set (Coord m)} (hd : ∀ x ∈ S, 0 < d x) :
    projectiveMap A d '' convexHull ℝ S = convexHull ℝ (projectiveMap A d '' S) := by
  let f := projectiveMap A d
  have hpos (x) (hx : x ∈ convexHull ℝ S) : 0 < d x := by
    have hconv : Convex ℝ (d ⁻¹' Set.Ioi 0) := (convex_Ioi _).affine_preimage d
    exact convexHull_min hd hconv hx
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    let C : Set (Coord m) := {z | z ∈ convexHull ℝ S ∧
      f z ∈ convexHull ℝ (f '' S)}
    have hsub : S ⊆ C := fun z hz => ⟨subset_convexHull ℝ S hz,
      subset_convexHull ℝ _ (mem_image_of_mem _ hz)⟩
    have hC : Convex ℝ C := by
      rw [convex_iff_segment_subset]
      rintro a ⟨haS, haI⟩ b ⟨hbS, hbI⟩ z hz
      refine ⟨(convex_convexHull ℝ S).segment_subset haS hbS hz, ?_⟩
      apply (convex_convexHull ℝ (f '' S)).segment_subset haI hbI
      rw [← projectiveMap_image_segment A d (hpos a haS) (hpos b hbS)]
      exact mem_image_of_mem _ hz
    exact (convexHull_min hsub hC hx).2
  · apply convexHull_min (image_mono (subset_convexHull ℝ S))
    rw [convex_iff_segment_subset]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change segment ℝ (f x) (f y) ⊆ _
    rw [← projectiveMap_image_segment A d (hpos x hx) (hpos y hy)]
    exact image_mono ((convex_convexHull ℝ S).segment_subset hx hy)


private def radialRegion {m : ℕ} (u : Finset (Coord m)) :
    Set (Coord m) :=
  {x | ∃ r : ℝ, 0 ≤ r ∧ ∃ y ∈ convexHull ℝ (u : Set (Coord m)), r • y = x}

private theorem radialRegion_coordinates {m : ℕ} {u : Finset (Coord m)}
    (hu : LinearIndependent ℝ ((↑) : u → Coord m))
    (hne : u.Nonempty) :
    IsAffineCutRegion (radialRegion u) ∧
      ∃ d : Coord m →ₗ[ℝ] ℝ,
        ∀ x ∈ radialRegion u, x ≠ 0 →
          0 < d x ∧ (d x)⁻¹ • x ∈ convexHull ℝ (u : Set (Coord m)) := by
  classical
  let I := Fintype.linearCombination ℝ ((↑) : u → Coord m)
  have hI : Function.Injective I :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hu
  obtain ⟨g, hg⟩ := I.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hI)
  have hgi (w : u → ℝ) : g (I w) = w := DFunLike.congr_fun hg w
  have hHull : convexHull ℝ (u : Set (Coord m)) = I '' stdSimplex ℝ u := by
    rw [← convexHull_rangle_single_eq_stdSimplex, LinearMap.image_convexHull, ← Set.range_comp]
    congr 1
    ext x
    simp [I, Function.comp_def]
  let d : Coord m →ₗ[ℝ] ℝ := (∑ i : u, LinearMap.proj i).comp g
  have hd (x) : d x = ∑ i : u, g x i := by
    simp [d]
  have hdy (y) (hy : y ∈ convexHull ℝ (u : Set (Coord m))) : d y = 1 := by
    rw [hHull] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    rw [hd, hgi]
    exact hw.2
  have hcoord (x : Coord m) :
      x ∈ radialRegion u ↔ (∀ i : u, 0 ≤ g x i) ∧ I (g x) = x := by
    constructor
    · rintro ⟨r, hr, y, hy, rfl⟩
      rw [hHull] at hy
      obtain ⟨w, hw, rfl⟩ := hy
      rw [map_smul, hgi, map_smul]
      exact ⟨fun i => mul_nonneg hr (hw.1 i), rfl⟩
    · rintro ⟨hw, hix⟩
      have hnon : 0 ≤ d x := hd x ▸ sum_nonneg (fun i _ => hw i)
      rcases hnon.eq_or_lt with hz | hp
      · have hw0 : g x = 0 := by
          funext i
          have he : ∑ i : u, g x i = 0 := (hd x).symm.trans hz.symm
          exact (sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).mp he i (Finset.mem_univ _)
        obtain ⟨v, hv⟩ := hne
        exact ⟨0, le_rfl, v, subset_convexHull ℝ _ hv, by simpa [hw0] using hix⟩
      · let w : u → ℝ := fun i => (d x)⁻¹ * g x i
        have hw' : w ∈ stdSimplex ℝ u := by
          refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hp.le) (hw i), ?_⟩
          simp only [w, ← mul_sum, ← hd, inv_mul_cancel₀ hp.ne']
        have hwdef : w = (d x)⁻¹ • g x := rfl
        refine ⟨d x, hp.le, I w, hHull.symm ▸ mem_image_of_mem I hw', ?_⟩
        rw [hwdef, map_smul, smul_smul, mul_inv_cancel₀ hp.ne', one_smul, hix]
  let F (i : u) : Coord m →ᵃ[ℝ] ℝ :=
    ((LinearMap.proj i).comp g).toAffineMap
  let G (i : Fin m) : Coord m →ᵃ[ℝ] ℝ :=
    ((LinearMap.proj i).comp (I.comp g - LinearMap.id)).toAffineMap
  refine ⟨⟨Set.range F ∪ (Set.range G ∪ Set.range fun i => -G i), ?_, ?_⟩, d, ?_⟩
  · exact (finite_range F).union ((finite_range G).union (finite_range _))
  · ext x
    rw [hcoord]
    constructor
    · rintro ⟨hw, hx⟩ _ ⟨f, hf, rfl⟩
      rcases hf with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact hw i
      · change 0 ≤ I (g x) i - x i
        rw [hx, sub_self]
      · change 0 ≤ -(I (g x) i - x i)
        rw [hx, sub_self, neg_zero]
    · intro hx
      refine ⟨fun i => hx _ ⟨F i, Or.inl ⟨i, rfl⟩, rfl⟩, ?_⟩
      funext i
      have hp : 0 ≤ I (g x) i - x i := hx _ ⟨G i, Or.inr (Or.inl ⟨i, rfl⟩), rfl⟩
      have hn : 0 ≤ -(I (g x) i - x i) := hx _ ⟨-G i, Or.inr (Or.inr ⟨i, rfl⟩), rfl⟩
      linarith
  · rintro _ ⟨r, hr, y, hy, rfl⟩ hz
    have hne : r ≠ 0 := fun h => hz (by simp [h])
    rw [map_smul, smul_eq_mul, hdy y hy, mul_one, smul_smul, inv_mul_cancel₀ hne, one_smul]
    exact ⟨lt_of_le_of_ne hr (Ne.symm hne), hy⟩

private def IsRadialSection {m : ℕ} (S : Set (Coord m)) : Prop :=
  0 ∉ S ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ r : ℝ, 0 < r → r • x = y → x = y

private theorem plHomeomorphic_of_same_positive_rays {m : ℕ} {K N : Complex m}
    (hK : K.faces.Finite) (hN : N.faces.Finite)
    (hKs : IsRadialSection K.space) (hNs : IsRadialSection N.space)
    (hlin : ∀ u ∈ N.faces, LinearIndependent ℝ ((↑) : u → Coord m))
    (hcover : ∀ x ∈ K.space, ∃ y ∈ N.space, ∃ r : ℝ, 0 < r ∧ r • y = x)
    (honto : ∀ y ∈ N.space, ∃ x ∈ K.space, ∃ r : ℝ, 0 < r ∧ r • y = x) :
    PLHomeomorphic K.space N.space := by
  classical
  letI : Finite N.faces := hN.to_subtype
  let A (u : N.faces) := radialRegion u.val
  have hc (u : N.faces) := radialRegion_coordinates (hlin u.val u.property)
    (N.nonempty_of_mem_faces u.property)
  obtain ⟨L, hLK, _, hregions⟩ := simultaneously_triangulate_cutRegions hK A (fun u => (hc u).1)
  have hex (x) (hx : x ∈ K.space) : ∃ y, y ∈ N.space ∧ ∃ r : ℝ, 0 < r ∧ r • y = x := by
    obtain ⟨y, hy, r, hr, he⟩ := hcover x hx
    exact ⟨y, hy, r, hr, he⟩
  let f (x : Coord m) := if hx : x ∈ K.space then (hex x hx).choose else 0
  have hf (x) (hx : x ∈ K.space) : f x ∈ N.space ∧ ∃ r : ℝ, 0 < r ∧ r • f x = x := by
    rw [show f x = (hex x hx).choose from dif_pos hx]
    exact (hex x hx).choose_spec
  have huniq (x) (hx : x ∈ K.space) (y) (hy : y ∈ N.space) {r : ℝ}
      (hr : 0 < r) (he : r • y = x) : f x = y := by
    obtain ⟨hfx, s, hs, hse⟩ := hf x hx
    apply hNs.2 _ hfx _ hy (r⁻¹ * s) (mul_pos (inv_pos.mpr hr) hs)
    rw [← smul_smul, hse, ← he, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hEmb : HullEmbedding L f := by
    constructor
    · rw [hLK.2.1]
      intro x hx y hy h
      obtain ⟨_, r, hr, he⟩ := hf x hx
      obtain ⟨_, s, hs, hs'⟩ := hf y hy
      apply hKs.2 _ hx _ hy (s * r⁻¹) (mul_pos hs (inv_pos.mpr hr))
      rw [← he, smul_smul, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one, h, hs']
    · intro t ht
      obtain ⟨x, w, hw, hp⟩ := positiveBarycentric_exists (L.nonempty_of_mem_faces ht)
      have hx : x ∈ K.space :=
        hLK.2.1 ▸ L.convexHull_subset_space ht hw.mem_convexHull
      obtain ⟨y, hy, r, hr, he⟩ := hcover x hx
      obtain ⟨u, hu, hyu⟩ := mem_space_iff.mp hy
      let U : N.faces := ⟨u, hu⟩
      have hreg : x ∈ (regionComplex L (A U)).space := by
        rw [hregions]
        exact ⟨hx, r, hr.le, y, hyu, he⟩
      obtain ⟨v, hv, hxv⟩ := mem_space_iff.mp hreg
      have hsub : convexHull ℝ (t : Set (Coord m)) ⊆ radialRegion u :=
        (convexHull_mono (coe_subset.mpr
          (subset_of_mem_convexHull_positive ht hv.1 hw hp hxv))).trans hv.2
      obtain ⟨d, hd⟩ := (hc U).2
      let p := projectiveMap (AffineMap.id ℝ _) d.toAffineMap
      have hagree (z) (hz : z ∈ convexHull ℝ (t : Set (Coord m))) :
          0 < d z ∧ f z = p z := by
        have hz' : z ∈ K.space := hLK.2.1 ▸ L.convexHull_subset_space ht hz
        obtain ⟨hdz, hpz⟩ := hd z (hsub hz) (fun e => hKs.1 (e ▸ hz'))
        refine ⟨hdz, huniq z hz' (p z) (N.convexHull_subset_space hu hpz) hdz ?_⟩
        change d z • ((d z)⁻¹ • z) = z
        rw [smul_smul, mul_inv_cancel₀ hdz.ne', one_smul]
      rw [Set.image_congr (fun z hz => (hagree z hz).2)]
      have he' : ((t.image f : Finset _) : Set (Coord m)) =
          p '' (t : Set (Coord m)) := by
        rw [coe_image]
        exact Set.image_congr (fun z hz => (hagree z (subset_convexHull ℝ _ hz)).2)
      rw [he']
      exact projectiveMap_image_convexHull _ _
        (fun z hz => (hagree z (subset_convexHull ℝ _ hz)).1)
  have hIm : f '' K.space = N.space := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact (hf x hx).1
    · intro y hy
      obtain ⟨x, hx, r, hr, he⟩ := honto y hy
      exact ⟨x, hx, huniq x hx y hy hr he⟩
  simpa only [hLK.2.1, hIm] using hEmb.plHomeomorphic hLK.1


open scoped Classical in
private theorem mem_linkComplex_stellarPoint_iff {m : ℕ} {K : Complex m}
    {A : Finset (Coord m)} (hA : A ∈ K.faces) (hcard : 1 < A.card)
    {p : Coord m} {q : Coord m → ℝ} (hq : Barycentric A p q)
    (hpos : ∀ a ∈ A, 0 < q a) {t : Finset (Coord m)} :
    t ∈ (linkComplex (stellarComplex K hA hcard hq hpos) {p}).faces ↔
      t.Nonempty ∧ A ∪ t ∈ K.faces ∧ ¬ A ⊆ t := by
  classical
  have hp (s) (hs : s ∈ K.faces) : p ∉ s := fun h =>
    stellar_point_notMem_vertices hA hcard hq hpos (complex_face_vertex hs h)
  let L := stellarComplex K hA hcard hq hpos
  constructor
  · intro ht
    have hn := L.nonempty_of_mem_faces ht.1
    have hpt : p ∉ t := fun h => Finset.disjoint_left.mp ht.2.1 (Finset.mem_singleton_self _) h
    obtain ⟨_, s, hs, hts⟩ := ht.2.2
    have hps : p ∈ s := hts (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    rcases hs with ⟨hs, _⟩ | ⟨T, hT, hAT, a, ha, rfl⟩
    · exact (hp s hs hps).elim
    · have hsub (v) (hv : v ∈ t) : v ≠ a ∧ v ∈ T :=
        (mem_stellarFacet_iff.mp (hts (Finset.mem_union_right _ hv))).resolve_left
          (fun e => hpt (e ▸ hv))
      exact ⟨hn, K.down_closed hT (Finset.union_subset hAT (fun _ hv => (hsub _ hv).2))
        (hn.mono Finset.subset_union_right), fun h => (hsub a (h ha)).1 rfl⟩
  · rintro ⟨hne, ht, hn⟩
    obtain ⟨a, ha, hat⟩ := Finset.not_subset.mp hn
    have hG : stellarFacet (A ∪ t) p a ∈ stellarGenerators K A p :=
      Or.inr ⟨A ∪ t, ht, Finset.subset_union_left, a, ha, rfl⟩
    have hsub : t ⊆ stellarFacet (A ∪ t) p a := fun v hv =>
      mem_stellarFacet_iff.mpr (Or.inr ⟨fun e => hat (e ▸ hv), Finset.mem_union_right _ hv⟩)
    have hsub' : {p} ∪ t ⊆ stellarFacet (A ∪ t) p a :=
      Finset.union_subset (Finset.singleton_subset_iff.mpr (mem_stellarFacet_iff.mpr (Or.inl rfl))) hsub
    refine ⟨⟨hne, _, hG, hsub⟩, Finset.disjoint_left.mpr ?_,
      ⟨hne.mono Finset.subset_union_right, _, hG, hsub'⟩⟩
    intro v hv hvt
    have he : v = p := Finset.mem_singleton.mp hv
    exact hp (A ∪ t) ht (Finset.mem_union_right _ (he ▸ hvt))

open Filter
open scoped Topology
private theorem signed_weights_of_mem_vectorSpan {m : ℕ}
    {s : Finset (Coord m)} {d : Coord m}
    (hd : d ∈ vectorSpan ℝ (s : Set (Coord m))) :
    ∃ w : Coord m → ℝ, (∑ v ∈ s, w v) = 0 ∧ (∑ v ∈ s, w v • v) = d := by
  classical
  have he : Set.range ((↑) : s → Coord m) = (s : Set (Coord m)) := by
    simp
  rw [← he] at hd
  obtain ⟨t, c, hc, hd⟩ := (mem_vectorSpan_iff_eq_weightedVSub ℝ).mp hd
  let w (v : Coord m) := if hv : v ∈ s then
    if (⟨v, hv⟩ : s) ∈ t then c ⟨v, hv⟩ else 0 else 0
  have hfilter : s.attach.filter (fun v => v ∈ t) = t := by
    ext v
    simp
  refine ⟨w, ?_, ?_⟩
  · rw [← sum_attach s w]
    rw [sum_congr rfl (fun v _ => dif_pos v.property),
      ← sum_filter, hfilter]
    exact hc
  · rw [← sum_attach s (fun v => w v • v)]
    rw [sum_congr rfl (fun v _ => by rw [show w v.val = _ from dif_pos v.property,
      ite_smul, zero_smul]), ← sum_filter, hfilter, hd,
      Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hc 0,
      Finset.weightedVSubOfPoint_apply]
    simp

private theorem eventually_pos_of_face_weights {m : ℕ}
    {s : Finset (Coord m)} {a : Coord m → ℝ}
    (ha : ∀ v ∈ s, 0 < a v) (b : Coord m → ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ v ∈ s, 0 < a v + t * b v := by
  have he : {t : ℝ | ∀ v ∈ s, 0 < a v + t * b v} =
      ⋂ v : s, {t : ℝ | 0 < a v.val + t * b v.val} := by
    ext t
    simp
  have ho : IsOpen {t : ℝ | ∀ v ∈ s, 0 < a v + t * b v} := by
    rw [he]
    exact isOpen_iInter_of_finite (fun v => isOpen_lt continuous_const (by fun_prop))
  exact ho.mem_nhds (show ∀ v ∈ s, 0 < a v + 0 * b v from by simpa using ha)

open scoped Classical in
private theorem Barycentric.perturbed_join {m : ℕ}
    {s u : Finset (Coord m)} (hdis : Disjoint s u)
    {o y : Coord m} {a b δ : Coord m → ℝ}
    (ha : Barycentric s o a) (hb : Barycentric u y b)
    (hδ : (∑ v ∈ s, δ v) = 0)
    {t : ℝ} (ht : 0 ≤ t)
    (hpos : ∀ v ∈ s, 0 ≤ a v + t * (δ v - a v)) :
    Barycentric (s ∪ u) (o + t • (y - o + ∑ v ∈ s, δ v • v))
      (fun v => if v ∈ s then a v + t * (δ v - a v) else t * b v) := by
  have hmass : (∑ v ∈ s, (a v + t * (δ v - a v))) + t = 1 := by
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ha.mass, hδ]
    ring
  have hw := hb.join_of_coefficients hdis hpos ht hmass
  convert hw using 1
  simp_rw [add_smul, mul_smul, sub_smul]
  rw [sum_add_distrib, ← smul_sum, sum_sub_distrib, ha.point]
  simp only [smul_add, smul_sub]
  abel

private theorem face_link_projected_ray_unique {m : ℕ} {K : Complex m}
    {s : Finset (Coord m)} {o : Coord m}
    {a : Coord m → ℝ} (ha : Barycentric s o a)
    (hpos : ∀ v ∈ s, 0 < a v)
    (p : Coord m →ₗ[ℝ] Coord m)
    (hp : p.ker = vectorSpan ℝ (s : Set (Coord m)))
    {x y : Coord m} (hx : x ∈ linkSpace K s) (hy : y ∈ linkSpace K s)
    {r : ℝ} (hr : 0 < r) (he : r • p (x - o) = p (y - o)) :
    r = 1 ∧ x = y := by
  classical
  rw [← space_linkComplex] at hx hy
  obtain ⟨u, hu, hxu⟩ := mem_space_iff.mp hx
  obtain ⟨v, hv, hyv⟩ := mem_space_iff.mp hy
  obtain ⟨b, hb⟩ := barycentric_exists hxu
  obtain ⟨c, hc⟩ := barycentric_exists hyv
  have hd : r • (x - o) - (y - o) ∈ vectorSpan ℝ (s : Set (Coord m)) := by
    rw [← hp, LinearMap.mem_ker, map_sub, map_smul, he, sub_self]
  obtain ⟨δ, hδ, hd⟩ := signed_weights_of_mem_vectorSpan hd
  have hnear := eventually_pos_of_face_weights hpos (fun v => δ v - a v)
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, t * r < 1 := by
    apply (isOpen_lt (continuous_id.mul continuous_const) continuous_const).mem_nhds
    simp
  obtain ⟨t, ⟨hnear, hsmall⟩, ht⟩ :=
    (((hnear.and hsmall).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, t ∈ Set.Ioi 0)).exists
  have htr : 0 < t * r := mul_pos ht hr
  have hx' := ha.perturbed_join hu.2.1 hb (δ := fun _ => 0)
    (by simp) htr.le (fun z hz => by
      simp only [zero_sub]
      have h := mul_nonneg (sub_nonneg.mpr hsmall.le) (hpos z hz).le
      linarith only [h])
  have hy' := ha.perturbed_join hv.2.1 hc hδ ht.le (fun z hz => (hnear z hz).le)
  have hx'' : Barycentric (s ∪ u) (o + (t * r) • (x - o))
      (fun z => if z ∈ s then a z + (t * r) * (0 - a z) else (t * r) * b z) := by
    simpa only [zero_smul, Finset.sum_const_zero, add_zero] using hx'
  have hpoint : y - o + (∑ z ∈ s, δ z • z) = r • (x - o) := by rw [hd]; abel
  rw [hpoint, smul_smul] at hy' 
  have hw := barycentric_weights_eq hu.2.2 hv.2.2 hx'' hy'
  have hbc (z : Coord m) : r * b z = c z := by
    by_cases hz : z ∈ s
    · rw [hb.zero_off z (fun h => Finset.disjoint_left.mp hu.2.1 hz h),
        hc.zero_off z (fun h => Finset.disjoint_left.mp hv.2.1 hz h), mul_zero]
    · have hh := congrFun hw z
      simp only [if_neg hz, mul_assoc] at hh
      exact mul_left_cancel₀ (ne_of_gt ht) hh
  have hsum_b : (∑ z ∈ u ∪ v, b z) = 1 := by
    rw [← sum_subset Finset.subset_union_left (fun z _ hz => hb.zero_off z hz), hb.mass]
  have hsum_c : (∑ z ∈ u ∪ v, c z) = 1 := by
    rw [← sum_subset Finset.subset_union_right (fun z _ hz => hc.zero_off z hz), hc.mass]
  have hr1 : r = 1 := by
    calc
      r = r * (∑ z ∈ u ∪ v, b z) := by rw [hsum_b, mul_one]
      _ = ∑ z ∈ u ∪ v, c z := by rw [mul_sum]; exact sum_congr rfl (fun z _ => hbc z)
      _ = 1 := hsum_c
  have hbw : b = c := funext fun z => by simpa [hr1] using hbc z
  have hxb := (hb.mono (t := u ∪ v) Finset.subset_union_left).point
  have hyc := (hc.mono (t := u ∪ v) Finset.subset_union_right).point
  rw [← hbw] at hyc
  exact ⟨hr1, hxb.symm.trans hyc⟩

private theorem exists_open_face_star {m : ℕ} {K : Complex m} (hK : K.faces.Finite)
    {s : Finset (Coord m)} (hs : s ∈ K.faces)
    {o : Coord m} {a : Coord m → ℝ}
    (ha : Barycentric s o a) (hpos : ∀ v ∈ s, 0 < a v) :
    ∃ E : Set (Coord m), IsOpen E ∧ o ∈ E ∧
      ∀ t ∈ K.faces, ∀ x ∈ E, x ∈ convexHull ℝ (t : Set (Coord m)) → s ⊆ t := by
  classical
  let Y := ⋃ t ∈ {t ∈ K.faces | ¬ s ⊆ t}, convexHull ℝ (t : Set (Coord m))
  have hY : IsClosed Y :=
    (hK.subset (fun _ ht => ht.1 : {t ∈ K.faces | ¬ s ⊆ t} ⊆ K.faces)).isClosed_biUnion
      (fun t _ => (t.finite_toSet.isCompact_convexHull ℝ).isClosed)
  refine ⟨Yᶜ, hY.isOpen_compl, ?_, fun t ht x hx hxt => ?_⟩
  · intro ho
    obtain ⟨t, ⟨ht, hst⟩, hot⟩ := mem_iUnion₂.mp ho
    obtain ⟨b, hb⟩ := barycentric_exists hot
    have he := barycentric_weights_eq hs ht ha hb
    apply hst
    intro v hv
    by_contra hn
    exact (hpos v hv).ne' (he ▸ hb.zero_off v hn)
  · by_contra hn
    exact hx (mem_iUnion₂.mpr ⟨t, ⟨ht, hn⟩, hxt⟩)

private theorem eventually_mem_face_normal_slice {m : ℕ} {K : Complex m}
    {s : Finset (Coord m)} {o : Coord m}
    {a : Coord m → ℝ} (ha : Barycentric s o a)
    (hpos : ∀ v ∈ s, 0 < a v)
    (p : Coord m →ₗ[ℝ] Coord m)
    (hp : p.ker = vectorSpan ℝ (s : Set (Coord m)))
    (hproj : ∀ d, p (p d) = p d)
    {y : Coord m} (hy : y ∈ linkSpace K s) :
    ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, o + t • p (y - o) ∈ K.space := by
  classical
  rw [← space_linkComplex] at hy
  obtain ⟨u, hu, hyu⟩ := mem_space_iff.mp hy
  obtain ⟨b, hb⟩ := barycentric_exists hyu
  have hd : p (y - o) - (y - o) ∈ vectorSpan ℝ (s : Set (Coord m)) := by
    rw [← hp, LinearMap.mem_ker, map_sub, hproj, sub_self]
  obtain ⟨δ, hδ, hd⟩ := signed_weights_of_mem_vectorSpan hd
  have he := (eventually_pos_of_face_weights hpos (fun v => δ v - a v)).filter_mono
    (show 𝓝[Set.Ioi 0] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  filter_upwards [he, (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, t ∈ Set.Ioi 0)]
    with t hnear ht
  have hpoint : y - o + (∑ z ∈ s, δ z • z) = p (y - o) := by rw [hd]; abel
  rw [← hpoint]
  exact K.convexHull_subset_space hu.2.2
    (ha.perturbed_join hu.2.1 hb hδ ht.le (fun z hz => (hnear z hz).le)).mem_convexHull

private theorem Barycentric.map_sub_sum {m : ℕ} {s : Finset (Coord m)}
    {o x : Coord m} {w : Coord m → ℝ}
    (hw : Barycentric s x w) (p : Coord m →ₗ[ℝ] Coord m) :
    p (x - o) = ∑ z ∈ s, w z • p (z - o) := by
  simp_rw [← map_smul]
  rw [← map_sum]
  simp_rw [smul_sub]
  rw [sum_sub_distrib, ← Finset.sum_smul, hw.mass, hw.point, one_smul]

private theorem projected_face_link_direction {m : ℕ} {K : Complex m}
    {s u : Finset (Coord m)} {o x : Coord m}
    {a w : Coord m → ℝ} (ha : Barycentric s o a)
    (hu : u ∈ K.faces) (hsu : s ⊆ u) (hw : Barycentric u x w)
    (p : Coord m →ₗ[ℝ] Coord m)
    (hp : p.ker = vectorSpan ℝ (s : Set (Coord m)))
    (hx : p (x - o) ≠ 0) :
    ∃ y ∈ linkSpace K s, ∃ t : ℝ, 0 < t ∧ t • p (y - o) = p (x - o) := by
  classical
  have hz (v) (hv : v ∈ s) : p (v - o) = 0 := by
    rw [← LinearMap.mem_ker, hp, ← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hv)
      (convexHull_subset_affineSpan _ ha.mem_convexHull)
  have hpx : p (x - o) = ∑ v ∈ u \ s, w v • p (v - o) := by
    rw [hw.map_sub_sum p, ← sum_sdiff hsu, show (∑ v ∈ s, w v • p (v - o)) = 0 from
      sum_eq_zero (fun v hv => by rw [hz v hv, smul_zero]), add_zero]
  let t := transverseMass s w
  have ht : 0 ≤ t := by
    rw [show t = transverseMass s w from rfl, transverseMass_eq hw hsu]
    exact sum_nonneg fun v _ => hw.nonneg v
  have ht0 : t ≠ 0 := by
    intro he
    apply hx
    rw [hpx]
    apply sum_eq_zero
    intro v hv
    rw [transverse_zero_weights hw hsu he v (Finset.mem_sdiff.mp hv).2, zero_smul]
  obtain ⟨hv, hb⟩ := transverse_direction_weights hw hsu hu ht0
  refine ⟨_, space_linkComplex K s ▸
    (linkComplex K s).convexHull_subset_space hv hb.mem_convexHull,
    t, lt_of_le_of_ne ht ht0.symm, ?_⟩
  rw [hb.map_sub_sum p, hpx, smul_sum]
  apply sum_congr rfl
  intro v hv
  rw [if_neg (Finset.mem_sdiff.mp hv).2, smul_smul, mul_div_cancel₀ _ ht0]

private theorem eventually_add_smul_mem {m : ℕ} {E : Set (Coord m)}
    (hE : IsOpen E) {o : Coord m} (ho : o ∈ E) (d : Coord m) :
    ∀ᶠ t : ℝ in 𝓝 0, o + t • d ∈ E := by
  have hcont : Continuous (fun t : ℝ => o + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact (hE.preimage hcont).mem_nhds (by simpa using ho)

open scoped Classical in
private theorem sum_univ_split {ι A : Type*} [Fintype ι] [AddCommMonoid A]
    (s : Finset ι) (f : ι → A) :
    (∑ i, f i) = (∑ i ∈ s, f i) + ∑ i ∈ Finset.univ \ s, f i := by
  rw [← sum_sdiff (Finset.subset_univ s), add_comm]

open scoped Classical in
private theorem cappedSimplex_projective_coordinates {ι : Type*} [Fintype ι]
    (s : Finset ι) {q w : ι → ℝ} {h : ℝ} (hh : 0 < h)
    (hq₀ : ∀ i ∈ s, q i = 0) (hq₁ : ∀ i ∉ s, h < q i)
    (hw : ∀ i, 0 ≤ w i) (hmass : ∑ i, w i = 1) (hcap : ∑ i, w i * q i ≤ h) :
    let D := ∑ i ∈ s, w i
    let z := fun i => w i / D
    0 < D ∧ (∀ i, 0 ≤ z i) ∧ (∑ i ∈ s, z i) = 1 ∧
      (∑ i ∈ Finset.univ \ s, z i * (q i - h)) ≤ h ∧
      ((∑ i ∈ Finset.univ \ s, z i * (q i - h)) = h ↔ (∑ i, w i * q i) = h) ∧
      ∀ i, z i = 0 ↔ w i = 0 := by
  dsimp only
  let D := ∑ i ∈ s, w i
  let u := Finset.univ \ s
  have hsplit : (∑ i ∈ u, w i) + D = 1 := by
    rw [add_comm, ← sum_univ_split s, hmass]
  have hcost : (∑ i, w i * q i) = ∑ i ∈ u, w i * q i := by
    rw [sum_univ_split s, show (∑ i ∈ s, w i * q i) = 0 from
      sum_eq_zero (fun i hi => by rw [hq₀ i hi, mul_zero]), zero_add]
  have hD : 0 < D := by
    have hDn : 0 ≤ D := sum_nonneg fun i _ => hw i
    by_contra! hn
    have h0 := le_antisymm hn hDn
    have hU : (∑ i ∈ u, w i) = 1 := by simpa [h0] using hsplit
    obtain ⟨i, hi, hwne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hU.trans_ne one_ne_zero)
    have hterm (j) (hj : j ∈ u) : h ≤ q j :=
      (hq₁ j (Finset.mem_sdiff.mp hj).2).le
    have hlt := sum_lt_sum
      (fun j hj => mul_le_mul_of_nonneg_left (hterm j hj) (hw j))
      ⟨i, hi, mul_lt_mul_of_pos_left (hq₁ i (Finset.mem_sdiff.mp hi).2)
        (lt_of_le_of_ne (hw i) hwne.symm)⟩
    rw [← sum_mul, hU, one_mul, ← hcost] at hlt
    exact (not_lt_of_ge hcap) hlt
  change 0 < D ∧ (∀ i, 0 ≤ w i / D) ∧ (∑ i ∈ s, w i / D) = 1 ∧
    (∑ i ∈ u, w i / D * (q i - h)) ≤ h ∧
      ((∑ i ∈ u, w i / D * (q i - h)) = h ↔ (∑ i, w i * q i) = h) ∧ _
  refine ⟨hD, fun i => div_nonneg (hw i) hD.le, ?_, ?_, ?_, ?_⟩
  · rw [← sum_div, div_self hD.ne']
  · have he : (∑ i ∈ u, w i / D * (q i - h)) =
        ((∑ i, w i * q i) - (∑ i ∈ u, w i) * h) / D := by
      rw [hcost, sum_congr rfl (fun i _ => by rw [div_mul_eq_mul_div]),
        ← sum_div]
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul]
    rw [he, div_le_iff₀ hD]
    nlinarith only [hcap, congrArg (fun z : ℝ => z * h) hsplit]
  · rw [sum_congr rfl (fun i _ => by rw [div_mul_eq_mul_div]), ← sum_div,
      div_eq_iff hD.ne']
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, ← hcost]
    have hsum := congrArg (fun z : ℝ => z * h) hsplit
    constructor <;> intro he <;> nlinarith only [he, hsum]
  · intro i
    exact ⟨fun hz => (div_eq_zero_iff.mp hz).resolve_right hD.ne', fun hz => by simp [hz]⟩

private theorem isAffineCutRegion_normal_plane {m : ℕ} (o : Coord m)
    (p : Coord m →ₗ[ℝ] Coord m) :
    IsAffineCutRegion {x | p (x - o) = x - o} := by
  let d : Coord m →ᵃ[ℝ] Coord m :=
    AffineMap.id ℝ _ - AffineMap.const ℝ _ o
  let F (i : Fin m) : Coord m →ᵃ[ℝ] ℝ :=
    ((LinearMap.proj i).comp (p - LinearMap.id)).toAffineMap.comp d
  refine ⟨Set.range F ∪ Set.range (fun i => -F i),
    (finite_range F).union (finite_range _), ?_⟩
  ext x
  change p (x - o) = x - o ↔ _
  constructor
  · rintro hx _ ⟨f, hf, rfl⟩
    rcases hf with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · change 0 ≤ p (x - o) i - (x - o) i
      rw [hx, sub_self]
    · change 0 ≤ -(p (x - o) i - (x - o) i)
      rw [hx, sub_self, neg_zero]
  · intro hx
    funext i
    have hpos : 0 ≤ p (x - o) i - (x - o) i :=
      hx (F i) ⟨F i, Or.inl ⟨i, rfl⟩, rfl⟩
    have hneg : 0 ≤ -(p (x - o) i - (x - o) i) :=
      hx (-F i : Coord m →ᵃ[ℝ] ℝ)
        ⟨-F i, Or.inr ⟨i, rfl⟩, rfl⟩
    linarith

private theorem affine_cut_local_active {m : ℕ} {ι : Type*} [Finite ι]
    (f : ι → Coord m →ᵃ[ℝ] ℝ) {o : Coord m}
    (ho : ∀ i, 0 ≤ f i o) :
    ∃ U : Set (Coord m), IsOpen U ∧ o ∈ U ∧
      ∀ x ∈ U, (∀ i, 0 ≤ f i x ↔ f i o = 0 → 0 ≤ (f i).linear (x - o)) ∧
        (∀ i, f i x = 0 ↔ f i o = 0 ∧ (f i).linear (x - o) = 0) := by
  let U := ⋂ i : {i // 0 < f i o}, {x : Coord m | 0 < f i.val x}
  have hU : IsOpen U := isOpen_iInter_of_finite (fun i =>
    isOpen_lt continuous_const (f i.val).continuous_of_finiteDimensional)
  refine ⟨U, hU, mem_iInter.mpr fun i => i.property, fun x hx => ?_⟩
  have hlin (i : ι) : (f i).linear (x - o) = f i x - f i o := by
    exact (f i).linearMap_vsub x o
  have hstrict (i : ι) (hi : 0 < f i o) : 0 < f i x :=
    mem_iInter.mp hx ⟨i, hi⟩
  constructor
  · intro i
    rcases (ho i).eq_or_lt with he | he
    · simp [hlin, ← he]
    · simp [(hstrict i he).le, he.ne']
  · intro i
    rcases (ho i).eq_or_lt with he | he
    · simp [hlin, ← he]
    · simp [(hstrict i he).ne', he.ne']


private theorem exists_zeroMass_prescribed_on_active {ι : Type*} [Fintype ι]
    {o : ι → ℝ} (ho : ∑ i, o i = 1) (a : ι → ℝ) :
    ∃ e : ι → ℝ, (∑ i, e i = 0) ∧ ∀ i, o i = 0 → e i = a i := by
  classical
  have hne : ∃ j, o j ≠ 0 := by
    by_contra! h
    simp [h] at ho
  obtain ⟨j, hj⟩ := hne
  let e := fun i => a i - if i = j then ∑ k, a k else 0
  refine ⟨e, ?_, ?_⟩
  · simp [e, sum_sub_distrib]
  · intro i hi
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    simp [e, hij]

private theorem existsUnique_markedLinearCone_line {m : ℕ} {ι : Type*}
    (I M : Finset ι) (hMI : M ⊆ I) (hM : M.Nonempty)
    (f : ι → Coord m →ₗ[ℝ] ℝ) (e x : Coord m)
    (heM : ∀ i ∈ M, f i e = 1)
    (heI : ∀ i ∈ I, i ∉ M → f i e = 0) :
    (∃! t : ℝ, (∀ i ∈ I, 0 ≤ f i (x + t • e)) ∧ ∃ i ∈ M, f i (x + t • e) = 0) ↔
      ∀ i ∈ I, i ∉ M → 0 ≤ f i x := by
  classical
  have heval (i : ι) (t : ℝ) : f i (x + t • e) = f i x + t * f i e := by
    rw [map_add, map_smul, smul_eq_mul]
  constructor
  · rintro ⟨t, ⟨ht, _⟩, _⟩ i hi hm
    simpa [heval, heI i hi hm] using ht i hi
  · intro hx
    obtain ⟨j, hj, hmin⟩ := M.exists_min_image (fun i => f i x) hM
    refine ⟨-f j x, ⟨?_, ⟨j, hj, by simp [heval, heM j hj]⟩⟩, ?_⟩
    · intro i hi
      by_cases hm : i ∈ M
      · simp only [heval, heM i hm, mul_one]
        linarith [hmin i hm]
      · simpa [heval, heI i hi hm] using hx i hi hm
    · rintro t ⟨ht, i, hi, hi0⟩
      have hj0 := ht j (hMI hj)
      rw [heval, heM j hj, mul_one] at hj0
      rw [heval, heM i hi, mul_one] at hi0
      linarith [hmin i hi]

private def fullSimplex {m : ℕ} (T : Finset (Coord m))
    (hT : AffineIndependent ℝ ((↑) : T → Coord m)) : Complex m :=
  simplexSubcomplex T hT {T} (fun _ h => (Set.mem_singleton_iff.mp h).le)

private theorem mem_fullSimplex_faces {m : ℕ} {T : Finset (Coord m)}
    {hT : AffineIndependent ℝ ((↑) : T → Coord m)}
    {u : Finset (Coord m)} :
    u ∈ (fullSimplex T hT).faces ↔ u.Nonempty ∧ u ⊆ T := by
  constructor
  · rintro ⟨hn, _, rfl, hu⟩
    exact ⟨hn, hu⟩
  · rintro ⟨hn, hu⟩
    exact ⟨hn, T, rfl, hu⟩

private theorem fullSimplex_finite {m : ℕ} {T : Finset (Coord m)}
    (hT : AffineIndependent ℝ ((↑) : T → Coord m)) :
    (fullSimplex T hT).faces.Finite :=
  simplexSubcomplex_finite _ _ _ _

private theorem fullSimplex_space {m : ℕ} {T : Finset (Coord m)}
    (hT : AffineIndependent ℝ ((↑) : T → Coord m)) :
    (fullSimplex T hT).space = convexHull ℝ (T : Set (Coord m)) := by
  rw [fullSimplex, space_simplexSubcomplex]
  simp

private theorem plHomeomorphic_convexHull_affineIndependent {m : ℕ}
    {T : Finset (Coord m)}
    (hT : AffineIndependent ℝ ((↑) : T → Coord m)) :
    PLHomeomorphic (convexHull ℝ (T : Set (Coord m)))
      (stdSimplex ℝ (Fin T.card)) := by
  classical
  let U := standardVertices T.card
  let hU := standardVertices_indep T.card
  let K := fullSimplex T hT
  let N := fullSimplex U hU
  have hcT : Fintype.card T = T.card := by simp
  have hcU : Fintype.card U = T.card := by simp [U, standardVertices_card]
  let e : T ≃ U := (Fintype.equivFinOfCardEq hcT).trans (Fintype.equivFinOfCardEq hcU).symm
  let f (x : Coord m) := if hx : x ∈ T then (e ⟨x, hx⟩).val else 0
  have hf (x) (hx : x ∈ T) : f x = (e ⟨x, hx⟩).val := dif_pos hx
  let g (x : Coord T.card) := if hx : x ∈ U then (e.symm ⟨x, hx⟩).val else 0
  have hg (x) (hx : x ∈ U) : g x = (e.symm ⟨x, hx⟩).val := dif_pos hx
  have hfm (x) (hx : x ∈ T) : f x ∈ U := hf x hx ▸ (e ⟨x, hx⟩).property
  have hgm (x) (hx : x ∈ U) : g x ∈ T := hg x hx ▸ (e.symm ⟨x, hx⟩).property
  have hinv (x) (hx : x ∈ U) : f (g x) = x := by
    have he : (⟨g x, hgm x hx⟩ : T) = e.symm ⟨x, hx⟩ := Subtype.ext (hg x hx)
    rw [hf _ (hgm x hx), he, e.apply_symm_apply]
  refine ⟨K, N, fullSimplex_finite hT, fullSimplex_finite hU, fullSimplex_space hT,
    (fullSimplex_space hU).trans (convexHull_standardVertices T.card), ?_⟩
  apply simpliciallyIsomorphic_of_image_faces (f := f)
  · intro x hx y hy h
    have hxT := (mem_fullSimplex_faces.mp (K.mem_vertices.mp hx)).2 (Finset.mem_singleton_self x)
    have hyT := (mem_fullSimplex_faces.mp (K.mem_vertices.mp hy)).2 (Finset.mem_singleton_self y)
    have he : e ⟨x, hxT⟩ = e ⟨y, hyT⟩ := Subtype.ext ((hf x hxT).symm.trans (h.trans (hf y hyT)))
    exact congrArg Subtype.val (e.injective he)
  · ext s
    change s ∈ (fullSimplex U hU).faces ↔ _
    constructor
    · intro hs
      obtain ⟨hne, hsU⟩ := mem_fullSimplex_faces.mp hs
      refine ⟨s.image g, mem_fullSimplex_faces.mpr ⟨hne.image _, ?_⟩, ?_⟩
      · intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        exact hgm x (hsU hx)
      · change (s.image g).image f = s
        rw [Finset.image_image]
        exact Finset.image_congr (fun x hx => hinv x (hsU hx)) |>.trans Finset.image_id
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨hne, huT⟩ := mem_fullSimplex_faces.mp hu
      exact mem_fullSimplex_faces.mpr ⟨hne.image _, fun _ hz => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        exact hfm x (huT hx)⟩

open scoped Classical in
private theorem mem_stellar_fullSimplex_faces {m : ℕ} {T A : Finset (Coord m)}
    (hT : AffineIndependent ℝ ((↑) : T → Coord m))
    (hA : A ∈ (fullSimplex T hT).faces) (hc : 1 < A.card)
    {p : Coord m} {a : Coord m → ℝ}
    (ha : Barycentric A p a) (hpos : ∀ v ∈ A, 0 < a v)
    {u : Finset (Coord m)} :
    u ∈ (stellarComplex (fullSimplex T hT) hA hc ha hpos).faces ↔
      u.Nonempty ∧ u ⊆ insert p T ∧ ¬ A ⊆ u := by
  classical
  have hAT := (mem_fullSimplex_faces.mp hA).2
  have hTT : T ∈ (fullSimplex T hT).faces :=
    mem_fullSimplex_faces.mpr ⟨(mem_fullSimplex_faces.mp hA).1.mono hAT, Finset.Subset.rfl⟩
  have hp : p ∉ T := fun h => stellar_point_notMem_vertices hA hc ha hpos (complex_face_vertex hTT h)
  constructor
  · rintro ⟨hne, U, hU, hu⟩
    refine ⟨hne, ?_, ?_⟩
    all_goals
      rcases hU with ⟨hU, hAU⟩ | ⟨V, hV, _, v, hv, rfl⟩
    · exact hu.trans ((mem_fullSimplex_faces.mp hU).2.trans (Finset.subset_insert _ _))
    · intro x hx
      rcases mem_stellarFacet_iff.mp (hu hx) with rfl | ⟨_, hx⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem ((mem_fullSimplex_faces.mp hV).2 hx)
    · exact fun h => hAU (h.trans hu)
    · intro h
      rcases mem_stellarFacet_iff.mp (hu (h hv)) with h | ⟨h, _⟩
      · exact hp (h ▸ hAT hv)
      · exact h rfl
  · rintro ⟨hne, hu, hAu⟩
    obtain ⟨v, hv, hvu⟩ := Finset.not_subset.mp hAu
    refine ⟨hne, stellarFacet T p v, Or.inr ⟨T, hTT, hAT, v, hv, rfl⟩, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp (hu hx) with rfl | hxT
    · exact mem_stellarFacet_iff.mpr (Or.inl rfl)
    · exact mem_stellarFacet_iff.mpr (Or.inr ⟨fun h => hvu (h ▸ hx), hxT⟩)

open scoped Classical in
private theorem stellar_fullSimplex_properFace_link_ball {m : ℕ}
    {T A : Finset (Coord m)}
    (hT : AffineIndependent ℝ ((↑) : T → Coord m))
    (hA : A ∈ (fullSimplex T hT).faces) (hc : 1 < A.card)
    {p : Coord m} {a : Coord m → ℝ}
    (ha : Barycentric A p a) (hpos : ∀ v ∈ A, 0 < a v)
    {v : Coord m} (hv : v ∈ T) (hvA : v ∉ A) :
    PLHomeomorphic (linkSpace (stellarComplex (fullSimplex T hT) hA hc ha hpos) {p})
      (stdSimplex ℝ (Fin (T.card - 1))) := by
  classical
  let U := T.erase v
  have hAU : A ⊆ U := fun x hx => mem_erase.mpr
    ⟨fun h => hvA (h ▸ hx), (mem_fullSimplex_faces.mp hA).2 hx⟩
  have hU : AffineIndependent ℝ ((↑) : U → Coord m) :=
    hT.mono (coe_subset.mpr (erase_subset _ _))
  have hA' : A ∈ (fullSimplex U hU).faces :=
    mem_fullSimplex_faces.mpr ⟨(mem_fullSimplex_faces.mp hA).1, hAU⟩
  let K := fullSimplex T hT
  let L := stellarComplex K hA hc ha hpos
  let S := stellarComplex (fullSimplex U hU) hA' hc ha hpos
  let J := linkComplex L {p}
  have hS := stellarComplex_isSubdivision (fullSimplex_finite hU) hA' hc ha hpos
  have hL := stellarComplex_isSubdivision (fullSimplex_finite hT) hA hc ha hpos
  have hp : p ∉ T := fun hp =>
    stellar_point_notMem_vertices hA hc ha hpos (complex_face_vertex
      (mem_fullSimplex_faces.mpr ⟨⟨v, hv⟩, Finset.Subset.rfl⟩) hp)
  let f := Equiv.swap v p
  have hff (x : Coord m) : f (f x) = x := Equiv.swap_apply_self _ _ _
  have hfx (x) : f x ∈ insert p U ↔ x ∈ T := by
    by_cases hxv : x = v
    · subst x
      simp [f, hv]
    by_cases hxp : x = p
    · subst x
      simp [f, U, hp, Ne.symm hxv]
    rw [show f x = x from Equiv.swap_apply_of_ne_of_ne hxv hxp]
    simp [U, hxv, hxp]
  have hfix (x) (hx : x ∈ A) : f x = x := Equiv.swap_apply_of_ne_of_ne
    (fun h => hvA (h ▸ hx)) (fun h => hp (h ▸ (mem_fullSimplex_faces.mp hA).2 hx))
  have him (t : Finset (Coord m)) : (t.image f).image f = t := by
    rw [Finset.image_image]
    exact Finset.image_congr (fun x _ => hff x) |>.trans Finset.image_id
  have hmem (t : Finset (Coord m)) : t.image f ∈ S.faces ↔ t ∈ J.faces := by
    change t.image f ∈ (stellarComplex _ hA' hc ha hpos).faces ↔
      t ∈ (linkComplex (stellarComplex K hA hc ha hpos) {p}).faces
    rw [mem_stellar_fullSimplex_faces, mem_linkComplex_stellarPoint_iff hA hc ha hpos]
    have hsub : t.image f ⊆ insert p U ↔ t ⊆ T := by
      constructor
      · exact fun h _ hx => (hfx _).mp (h (Finset.mem_image_of_mem f hx))
      · intro h y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact (hfx x).mpr (h hx)
    have hAt : A ⊆ t.image f ↔ A ⊆ t := by
      constructor
      · intro h x hx
        obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp (h hx)
        exact (f.injective (hxy.trans (hfix x hx).symm)) ▸ hy
      · intro h x hx
        exact Finset.mem_image.mpr ⟨x, h hx, hfix x hx⟩
    change _ ↔ _ ∧ A ∪ t ∈ (fullSimplex T hT).faces ∧ _
    rw [hsub, hAt, mem_fullSimplex_faces, Finset.union_subset_iff, Finset.image_nonempty]
    have hAne := (mem_fullSimplex_faces.mp hA).1
    simp [hAne.mono Finset.subset_union_left, (mem_fullSimplex_faces.mp hA).2]
  have hJS : SimpliciallyIsomorphic J S := by
    apply simpliciallyIsomorphic_of_image_faces f.injective.injOn
    ext t
    constructor
    · intro ht
      exact ⟨t.image f, (hmem _).mp (by rwa [him]), him t⟩
    · rintro ⟨u, hu, rfl⟩
      exact (hmem _).mpr hu
  have hPL : PLHomeomorphic (linkSpace L {p}) (convexHull ℝ (U : Set (Coord m))) :=
    ⟨J, S, hL.1.subset (fun _ h => h.1), hS.1, space_linkComplex _ _,
      hS.2.1.trans (fullSimplex_space hU), hJS⟩
  have hcard : U.card = T.card - 1 := card_erase_of_mem hv
  exact plHomeomorphic_trans hPL (hcard ▸ plHomeomorphic_convexHull_affineIndependent hU)

open scoped Classical in
private theorem cappedSimplex_prescribed_active_derivatives {ι : Type*} [Fintype ι]
    (s : Finset ι) {q w : ι → ℝ} {h : ℝ} (hh : 0 < h)
    (hq₀ : ∀ i ∈ s, q i = 0) (hq₁ : ∀ i ∉ s, h < q i)
    (hw : ∀ i, 0 ≤ w i) (hmass : ∑ i, w i = 1) (hcap : ∑ i, w i * q i ≤ h)
    (a : ι → ℝ) (b : ℝ) :
    ∃ e : ι → ℝ, (∑ i, e i = 0) ∧ (∀ i, w i = 0 → e i = a i) ∧
      ((∑ i, w i * q i) = h → (∑ i, e i * q i) = b) := by
  classical
  obtain ⟨d, hd, hactive⟩ := exists_zeroMass_prescribed_on_active hmass a
  by_cases ha : (∑ i, w i * q i) = h
  · have hD := (cappedSimplex_projective_coordinates s hh hq₀ hq₁ hw hmass hcap).1
    obtain ⟨i, hi, hwi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hD.ne'
    have hcost : (∑ k ∈ Finset.univ \ s, w k * q k) = h := by
      rw [sum_univ_split s] at ha
      have hzero : (∑ k ∈ s, w k * q k) = 0 :=
        sum_eq_zero (fun k hk => by rw [hq₀ k hk, mul_zero])
      simpa only [hzero, zero_add] using ha
    obtain ⟨j, hj, hwj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hcost.trans_ne hh.ne')
    have hqj : 0 < q j := hh.trans (hq₁ j (Finset.mem_sdiff.mp hj).2)
    have hwj' : w j ≠ 0 := left_ne_zero_of_mul hwj
    let c := (b - ∑ k, d k * q k) / q j
    let e := fun k => d k + (if k = j then c else 0) - (if k = i then c else 0)
    refine ⟨e, ?_, ?_, ?_⟩
    · simp [e, sum_add_distrib, sum_sub_distrib, hd]
    · intro k hk
      have hki : k ≠ i := fun he => hwi (he ▸ hk)
      have hkj : k ≠ j := fun he => hwj' (he ▸ hk)
      simp [e, hki, hkj, hactive k hk]
    · intro _
      have he (k : ι) (z : ι) :
          (if k = z then c else 0) * q k = if k = z then c * q z else 0 := by
        by_cases hz : k = z <;> simp [hz]
      simp only [e, sub_mul, add_mul, he, sum_add_distrib, sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, hq₀ i hi, mul_zero, sub_zero]
      rw [show c * q j = b - ∑ k, d k * q k from div_mul_cancel₀ _ hqj.ne']
      ring
  · exact ⟨d, hd, hactive, fun h' => (ha h').elim⟩

open scoped Classical in
private theorem markedLinearCone_projection {m : ℕ} {ι : Type*}
    (I M : Finset ι) (hMI : M ⊆ I)
    (f : ι → Coord m →ₗ[ℝ] ℝ)
    (V : Submodule ℝ (Coord m)) {e : Coord m} (heV : e ∈ V)
    (heM : ∀ i ∈ M, f i e = 1)
    (heI : ∀ i ∈ I, i ∉ M → f i e = 0)
    {j : ι} (hj : j ∈ M) :
    let B := {x ∈ V | (∀ i ∈ I, 0 ≤ f i x) ∧ ∃ i ∈ M, f i x = 0}
    let C := {y ∈ V | f j y = 0 ∧ ∀ i ∈ I, i ∉ M → 0 ≤ f i y}
    ∃ p : Coord m →ₗ[ℝ] Coord m,
      InjOn p B ∧ p '' B = C := by
  classical
  let p : Coord m →ₗ[ℝ] Coord m :=
    LinearMap.id - (f j).smulRight e
  have hp (x) : p x = x - f j x • e := rfl
  have hpV (x) (hx : x ∈ V) : p x ∈ V :=
    hp x ▸ V.sub_mem hx (V.smul_mem _ heV)
  have hpj (x) : f j (p x) = 0 := by
    rw [hp, map_sub, map_smul, smul_eq_mul, heM j hj, mul_one, sub_self]
  have hinv (x) : p x + f j x • e = x := by rw [hp, sub_add_cancel]
  have hunmarked (x) (i) (hi : i ∈ I) (hm : i ∉ M) : f i (p x) = f i x := by
    rw [hp, map_sub, map_smul, heI i hi hm, smul_zero, sub_zero]
  dsimp only
  refine ⟨p, ?_, ?_⟩
  · intro x hx y hy h
    have hx' : ∀ i ∈ I, i ∉ M → 0 ≤ f i (p x) := fun i hi hm =>
      (hunmarked x i hi hm).symm ▸ hx.2.1 i hi
    obtain ⟨t, _, ht⟩ := (existsUnique_markedLinearCone_line I M hMI ⟨j, hj⟩ f e
      (p x) heM heI).mpr hx'
    have htx : f j x = t := ht _ (by simpa only [hinv] using hx.2)
    have hty : f j y = t := ht _ (by simpa only [h, hinv] using hy.2)
    rw [← hinv x, ← hinv y, h, htx, hty]
  · apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨hpV x hx.1, hpj x, fun i hi hm => ?_⟩
      rw [hunmarked x i hi hm]
      exact hx.2.1 i hi
    · intro y hy
      obtain ⟨t, ht, _⟩ := (existsUnique_markedLinearCone_line I M hMI ⟨j, hj⟩ f e
        y heM heI).mpr hy.2.2
      refine ⟨y + t • e, ⟨V.add_mem hy.1 (V.smul_mem _ heV), ht⟩, ?_⟩
      rw [hp, map_add, map_smul, smul_eq_mul, hy.2.1, heM j hj, mul_one, zero_add, add_sub_cancel_right]

private theorem face_link_radial_model {m : ℕ} {K : Complex m}
    (hK : K.faces.Finite) {s : Finset (Coord m)} (hs : s ∈ K.faces)
    {o : Coord m} {a : Coord m → ℝ}
    (ha : Barycentric s o a) (hpos : ∀ v ∈ s, 0 < a v)
    (p : Coord m →ₗ[ℝ] Coord m)
    (hp : p.ker = vectorSpan ℝ (s : Set (Coord m)))
    (hproj : ∀ d, p (p d) = p d)
    {E B : Set (Coord m)} (hE : IsOpen E) (ho : o ∈ E)
    (hEq : ∀ x ∈ E, x - o ∈ B ↔ x ∈ K.space ∧ p (x - o) = x - o)
    (hB : ∀ (r : ℝ), 0 < r → ∀ x : Coord m, r • x ∈ B ↔ x ∈ B)
    (q : Coord m →ₗ[ℝ] Coord m)
    (hq : InjOn q B) :
    ∃ R : Complex m, R.faces.Finite ∧ IsRadialSection R.space ∧
      PLHomeomorphic (linkSpace K s) R.space ∧ R.space ⊆ q '' B ∧
        ∀ y ∈ q '' B, y ≠ 0 → ∃ x ∈ R.space, ∃ r : ℝ, 0 < r ∧ r • x = y := by
  classical
  let C := linkComplex K s
  let g : Coord m →ᵃ[ℝ] Coord m :=
    AffineMap.id ℝ _ - AffineMap.const ℝ _ o
  let f := p.toAffineMap.comp g
  let h := q.toAffineMap.comp f
  have hf (x) : f x = p (x - o) := rfl
  have hh (x) : h x = q (f x) := rfl
  have htpos : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, 0 < t := self_mem_nhdsWithin
  have hC : C.faces.Finite := hK.subset fun _ h => h.1
  have hface (x) (hx : x ∈ linkSpace K s) : f x ∈ B := by
    have hnear := (eventually_add_smul_mem hE ho (f x)).filter_mono
      (show 𝓝[Set.Ioi 0] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have hKnear := eventually_mem_face_normal_slice ha hpos p hp hproj hx
    obtain ⟨t, ⟨htE, htK⟩, ht0⟩ := ((hnear.and hKnear).and htpos).exists
    apply (hB t ht0 _).mp
    let z := o + t • f x
    have hz : z - o = t • f x := add_sub_cancel_left _ _
    have htz : p (z - o) = z - o := by rw [hz, map_smul, hf, hproj]
    exact hz ▸ (hEq z htE).mpr ⟨htK, htz⟩
  have hray (x) (hx : x ∈ linkSpace K s) (y) (hy : y ∈ linkSpace K s)
      (r : ℝ) (hr : 0 < r) (he : r • h x = h y) : r = 1 ∧ x = y := by
    have he' : r • f x = f y := by
      apply hq ((hB r hr _).mpr (hface x hx)) (hface y hy)
      simpa only [map_smul, ← hh] using he
    exact face_link_projected_ray_unique ha hpos p hp hx hy hr (by simpa only [hf] using he')
  let emb : HullEmbedding C h := by
    constructor
    · intro x hx y hy he
      rw [space_linkComplex] at hx hy
      exact (hray x hx y hy 1 zero_lt_one (by simpa using he)).2
    · intro t _
      rw [coe_image]
      exact h.image_convexHull _
  have hspace : emb.imageComplex.space = h '' linkSpace K s := by
    rw [emb.imageComplex_space, space_linkComplex]
  refine ⟨emb.imageComplex, ?_, ?_, ?_, ?_, ?_⟩
  · rw [emb.imageComplex_faces]
    exact hC.image _
  · rw [hspace]
    constructor
    · rintro ⟨x, hx, hx0⟩
      have he : (2 : ℝ) • h x = h x := by rw [hx0, smul_zero]
      have h' := (hray x hx x hx 2 (by norm_num) he).1
      norm_num at h'
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ r hr hxy
      exact congrArg h (hray x hx y hy r hr hxy).2
  · rw [hspace]
    simpa only [C, space_linkComplex] using emb.plHomeomorphic hC
  · rw [hspace]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, hface x hx, rfl⟩
  · rw [hspace]
    rintro _ ⟨y, hy, rfl⟩ hy0
    have hne : y ≠ 0 := fun he => hy0 (by simp [he])
    obtain ⟨U, hU, hoU, hstarK⟩ := exists_open_face_star hK hs ha hpos
    have hnear := (eventually_add_smul_mem (hE.inter hU) ⟨ho, hoU⟩ y).filter_mono
      (show 𝓝[Set.Ioi 0] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    obtain ⟨t, ⟨htE, htU⟩, ht0⟩ := (hnear.and htpos).exists
    let z := o + t • y
    have hz : z - o = t • y := add_sub_cancel_left _ _
    obtain ⟨hzK, hzproj⟩ := (hEq z htE).mp (hz.symm ▸ (hB t ht0 y).mpr hy)
    obtain ⟨u, hu, hzu⟩ := mem_space_iff.mp hzK
    obtain ⟨w, hw⟩ := barycentric_exists hzu
    have hznon : p (z - o) ≠ 0 := by
      rw [hzproj, hz]
      exact smul_ne_zero ht0.ne' hne
    obtain ⟨x, hx, r, hr, hrx⟩ :=
      projected_face_link_direction ha hu (hstarK u hu z htU hzu) hw p hp hznon
    have hrx' : r • q (f x) = t • q y := by
      rw [hf, ← map_smul, hrx, hzproj, hz, map_smul]
    refine ⟨h x, ⟨x, hx, rfl⟩, t⁻¹ * r, mul_pos (inv_pos.mpr ht0) hr, ?_⟩
    rw [hh, ← smul_smul, hrx', smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]

open scoped Classical in
private theorem markedLinearCone_smul_mem_iff {m : ℕ} {ι : Type*}
    (I M : Finset ι) (f : ι → Coord m →ₗ[ℝ] ℝ)
    (V : Submodule ℝ (Coord m))
    {r : ℝ} (hr : 0 < r) (x : Coord m) :
    let B := {x ∈ V | (∀ i ∈ I, 0 ≤ f i x) ∧ ∃ i ∈ M, f i x = 0}
    r • x ∈ B ↔ x ∈ B := by
  have hv : r • x ∈ V ↔ x ∈ V := by
    refine ⟨fun h => ?_, fun h => V.smul_mem _ h⟩
    simpa only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using V.smul_mem r⁻¹ h
  change (_ ∈ V ∧ _) ↔ (_ ∈ V ∧ _)
  simp only [hv, map_smul, smul_eq_mul, mul_nonneg_iff_of_pos_left hr, mul_eq_zero,
    hr.ne', false_or]

open scoped Classical in
private theorem marked_face_link_convex_radial_model {m : ℕ} {K : Complex m}
    (hK : K.faces.Finite) {s : Finset (Coord m)} (hs : s ∈ K.faces)
    {o : Coord m} {a : Coord m → ℝ}
    (ha : Barycentric s o a) (hpos : ∀ v ∈ s, 0 < a v)
    (p : Coord m →ₗ[ℝ] Coord m)
    (hp : p.ker = vectorSpan ℝ (s : Set (Coord m)))
    (hproj : ∀ d, p (p d) = p d)
    {E : Set (Coord m)} (hE : IsOpen E) (ho : o ∈ E)
    {ι : Type*} (I M : Finset ι) (hMI : M ⊆ I)
    (f : ι → Coord m →ₗ[ℝ] ℝ)
    (V : Submodule ℝ (Coord m))
    (hEq : ∀ x ∈ E, (x - o ∈ V ∧ (∀ i ∈ I, 0 ≤ f i (x - o)) ∧
        (∃ i ∈ M, f i (x - o) = 0)) ↔ x ∈ K.space ∧ p (x - o) = x - o)
    {e : Coord m} (heV : e ∈ V)
    (heM : ∀ i ∈ M, f i e = 1)
    (heI : ∀ i ∈ I, i ∉ M → f i e = 0)
    {j : ι} (hj : j ∈ M) :
    let D := {y ∈ V | f j y = 0 ∧ ∀ i ∈ I, i ∉ M → 0 ≤ f i y}
    ∃ R : Complex m, R.faces.Finite ∧ IsRadialSection R.space ∧
      PLHomeomorphic (linkSpace K s) R.space ∧ R.space ⊆ D ∧
        ∀ y ∈ D, y ≠ 0 → ∃ x ∈ R.space, ∃ r : ℝ, 0 < r ∧ r • x = y := by
  obtain ⟨q, hq, hq'⟩ := markedLinearCone_projection I M hMI f V heV heM heI hj
  let B := {x ∈ V | (∀ i ∈ I, 0 ≤ f i x) ∧ ∃ i ∈ M, f i x = 0}
  obtain ⟨R, hR, hrs, hPL, hsub, hcover⟩ := face_link_radial_model hK hs ha hpos
    p hp hproj hE ho (B := B) hEq (fun _ hr x => markedLinearCone_smul_mem_iff I M f V hr x) q hq
  rw [hq'] at hsub hcover
  exact ⟨R, hR, hrs, hPL, hsub, hcover⟩

private theorem affineMap_sum_apply {m : ℕ} {W : Type*}
    [AddCommGroup W] [Module ℝ W] {ι : Type*} (s : Finset ι)
    (f : ι → Coord m →ᵃ[ℝ] W) (x : Coord m) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  let eval : (Coord m →ᵃ[ℝ] W) →ₗ[ℝ] W :=
    { toFun := fun g => g x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact map_sum eval f s


open scoped Classical in
private theorem simplex_affine_weights_on_span {m : ℕ}
    {T : Finset (Coord m)}
    (hi : AffineIndependent ℝ ((↑) : T → Coord m)) :
    ∃ c : Coord m → (Coord m →ᵃ[ℝ] ℝ),
      (∀ x w, Barycentric T x w → ∀ v, c v x = w v) ∧
      ∀ x ∈ affineSpan ℝ (T : Set (Coord m)),
        (∑ v ∈ T, c v x) = 1 ∧ (∑ v ∈ T, c v x • v) = x ∧
          ∀ v ∉ T, c v x = 0 := by
  classical
  obtain ⟨c, hc⟩ := simplex_affine_weights hi
  refine ⟨c, hc, ?_⟩
  have hδ (v : Coord m) (hv : v ∈ T) :
      Barycentric T v (fun u => if u = v then 1 else 0) := by
    refine ⟨fun u => by split <;> norm_num, fun u hu => by
      have hne : u ≠ v := fun he => hu (he.symm ▸ hv)
      exact if_neg hne,
      by simp [hv], ?_⟩
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', hv, if_true]
  have he (v : Coord m) (hv : v ∈ T) (u) :
      c u v = if u = v then 1 else 0 := hc v _ (hδ v hv) u
  let mass : Coord m →ᵃ[ℝ] ℝ := ∑ u ∈ T, c u
  let recon : Coord m →ᵃ[ℝ] Coord m :=
    ∑ u ∈ T, ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight u).toAffineMap.comp (c u)
  have hmass : EqOn mass (AffineMap.const ℝ _ (1 : ℝ)) (T : Set (Coord m)) := by
    intro v hv
    change v ∈ T at hv
    simp [mass, affineMap_sum_apply, he v hv, hv]
  have hrecon : EqOn recon (AffineMap.id ℝ _) (T : Set (Coord m)) := by
    intro v hv
    change v ∈ T at hv
    simp [recon, affineMap_sum_apply, he v hv, hv, ite_smul, Finset.sum_ite_eq']
  intro x hx
  refine ⟨?_, ?_, fun v hv => ?_⟩
  · simpa [mass, affineMap_sum_apply] using AffineMap.eqOn_affineSpan hmass hx
  · simpa [recon, affineMap_sum_apply] using AffineMap.eqOn_affineSpan hrecon hx
  · have hz : EqOn (c v) (AffineMap.const ℝ _ (0 : ℝ)) (T : Set (Coord m)) := by
      intro u hu
      have hne : v ≠ u := fun h => hv (h.symm ▸ hu)
      exact (he u hu v).trans (if_neg hne)
    exact AffineMap.eqOn_affineSpan hz hx

open scoped Classical in
private theorem finiteLinearCone_flattening {m : ℕ} {ι : Type*}
    (I : Finset ι) {j : ι} (hj : j ∈ I)
    (f : ι → Coord m →ₗ[ℝ] ℝ)
    (V : Submodule ℝ (Coord m)) {e : Coord m} (heV : e ∈ V)
    (he : ∀ i ∈ I, f i e = 1) :
    let C := {x ∈ V | ∀ i ∈ I, 0 ≤ f i x}
    let H := {x ∈ V | 0 ≤ f j x}
    ∃ g : Coord m → Coord m,
      Function.Injective g ∧ g '' C = H ∧
      (∀ (r : ℝ), 0 < r → ∀ x : Coord m, g (r • x) = r • g x) ∧
      ∀ i ∈ I, ∃ A : Coord m →ₗ[ℝ] Coord m,
        EqOn g A {x | ∀ k ∈ I, f i x ≤ f k x} := by
  classical
  have hex (x : Coord m) := I.exists_min_image (fun i => f i x) ⟨j, hj⟩
  let index (x : Coord m) := (hex x).choose
  let μ (x : Coord m) := f (index x) x
  have hi (x) : index x ∈ I := (hex x).choose_spec.1
  have hmin (x) (i) (hi' : i ∈ I) : μ x ≤ f i x := (hex x).choose_spec.2 i hi'
  have hvalue (x) {i} (hi' : i ∈ I) (h : ∀ k ∈ I, f i x ≤ f k x) : μ x = f i x :=
    le_antisymm (hmin x i hi') (h _ (hi x))
  have hshift (x : Coord m) (t : ℝ) (i) (hi' : i ∈ I) :
      f i (x + t • e) = f i x + t := by simp [map_add, map_smul, he i hi']
  have hμshift (x : Coord m) (t : ℝ) : μ (x + t • e) = μ x + t := by
    rw [hvalue _ (hi x) (fun k hk => by
      rw [hshift x t _ (hi x), hshift x t k hk]
      simpa only [add_comm t] using add_le_add_right (hmin x k hk) t), hshift x t _ (hi x)]
  have hμmul (r : ℝ) (hr : 0 < r) (x : Coord m) : μ (r • x) = r * μ x := by
    rw [hvalue _ (hi x) (fun k hk => by
      simp only [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hmin x k hk) hr.le), map_smul, smul_eq_mul]
  let θ (x : Coord m) := μ x - f j x
  have hθ (x) (t : ℝ) : θ (x + t • e) = θ x := by
    simp [θ, hμshift, hshift x t j hj]
  let g (x : Coord m) := x + θ x • e
  let ginv (x : Coord m) := x + (-θ x) • e
  have hinv : Function.LeftInverse ginv g := by
    intro x
    change x + θ x • e + (-θ (x + θ x • e)) • e = x
    rw [hθ, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
  have hginv : Function.RightInverse ginv g := by
    intro x
    change x + (-θ x) • e + θ (x + (-θ x) • e) • e = x
    rw [hθ, add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
  have hg (x) : f j (g x) = μ x := by
    change f j (x + θ x • e) = μ x
    rw [hshift x (θ x) j hj]
    dsimp only [θ]
    ring
  have hnon (x) : 0 ≤ μ x ↔ ∀ i ∈ I, 0 ≤ f i x :=
    ⟨fun h i hi' => h.trans (hmin x i hi'), fun h => h _ (hi x)⟩
  refine ⟨g, hinv.injective, ?_, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨V.add_mem hx.1 (V.smul_mem _ heV), (hg x).symm ▸ (hnon x).mpr hx.2⟩
    · intro y hy
      have hyV : ginv y ∈ V := V.add_mem hy.1 (V.smul_mem _ heV)
      have hyH : 0 ≤ μ (ginv y) := (hg (ginv y)) ▸ ((hginv y).symm ▸ hy.2)
      exact ⟨ginv y, ⟨hyV, (hnon _).mp hyH⟩, hginv y⟩
  · intro r hr x
    have hh : θ (r • x) = r * θ x := by
      simp only [θ, hμmul r hr, map_smul, smul_eq_mul, mul_sub]
    change r • x + θ (r • x) • e = r • (x + θ x • e)
    rw [hh, smul_add, smul_smul]
  · intro i hi'
    refine ⟨LinearMap.id + (f i - f j).smulRight e, ?_⟩
    intro x hx
    change x + (μ x - f j x) • e = x + (f i x - f j x) • e
    rw [hvalue x hi' hx]

open scoped Classical in
private theorem finiteLinearCone_radial_halfspace {m : ℕ} {ι : Type*} {K : Complex m}
    (hK : K.faces.Finite) (hKs : IsRadialSection K.space)
    (I : Finset ι) {j : ι} (hj : j ∈ I)
    (f : ι → Coord m →ₗ[ℝ] ℝ)
    (V : Submodule ℝ (Coord m)) {e : Coord m} (heV : e ∈ V)
    (he : ∀ i ∈ I, f i e = 1)
    (hsub : K.space ⊆ {x ∈ V | ∀ i ∈ I, 0 ≤ f i x})
    (hcover : ∀ y ∈ {x ∈ V | ∀ i ∈ I, 0 ≤ f i x}, y ≠ 0 →
      ∃ x ∈ K.space, ∃ r : ℝ, 0 < r ∧ r • x = y) :
    let H := {x ∈ V | 0 ≤ f j x}
    ∃ N : Complex m, N.faces.Finite ∧ IsRadialSection N.space ∧
      PLHomeomorphic K.space N.space ∧ N.space ⊆ H ∧
        ∀ y ∈ H, y ≠ 0 → ∃ x ∈ N.space, ∃ r : ℝ, 0 < r ∧ r • x = y := by
  classical
  obtain ⟨g, hgi, hgimage, hgsmul, hgcell⟩ := finiteLinearCone_flattening I hj f V heV he
  let A (i : I) : Set (Coord m) := {x | ∀ k ∈ I, f i.val x ≤ f k x}
  have hA (i : I) : IsAffineCutRegion (A i) := by
    let F (k : I) := (f k.val - f i.val).toAffineMap
    refine ⟨Set.range F, finite_range F, ?_⟩
    ext x
    constructor
    · rintro hx _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact sub_nonneg.mpr (hx k.val k.property)
    · intro hx k hk
      exact sub_nonneg.mp (hx (F ⟨k, hk⟩) ⟨_, ⟨⟨k, hk⟩, rfl⟩, rfl⟩)
  obtain ⟨L, hLK, _, hL⟩ := simultaneously_triangulate_cutRegions hK A hA
  let emb : HullEmbedding L g := by
    refine ⟨hgi.injOn, fun t ht => ?_⟩
    obtain ⟨x, w, hw, hpos⟩ := positiveBarycentric_exists (L.nonempty_of_mem_faces ht)
    have hx : x ∈ K.space := hLK.2.1 ▸ L.convexHull_subset_space ht hw.mem_convexHull
    obtain ⟨i, hiI, hiMin⟩ := I.exists_min_image (fun i => f i x) ⟨j, hj⟩
    let i' : I := ⟨i, hiI⟩
    have hxr : x ∈ (regionComplex L (A i')).space := (hL i').symm ▸ ⟨hx, hiMin⟩
    obtain ⟨u, hu, hxu⟩ := mem_space_iff.mp hxr
    have htA := (convexHull_mono (coe_subset.mpr
      (subset_of_mem_convexHull_positive ht hu.1 hw hpos hxu))).trans hu.2
    obtain ⟨b, hb⟩ := hgcell i hiI
    rw [(hb.mono htA).image_eq, LinearMap.image_convexHull, ← coe_image]
    have heq : t.image b = t.image g := by
      apply Finset.image_congr
      intro v hv
      exact (hb (htA (subset_convexHull ℝ _ hv))).symm
    rw [heq]
  have hspace : emb.imageComplex.space = g '' K.space := emb.imageComplex_space.trans
    (congrArg (Set.image g) hLK.2.1)
  have hg0 : g 0 = 0 := by
    have heq : g 0 = (2 : ℝ) • g 0 := by simpa only [smul_zero] using hgsmul 2 (by norm_num) 0
    have hz : ((1 : ℝ) - 2) • g 0 = 0 := by rw [sub_smul, one_smul, ← heq, sub_self]
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  refine ⟨emb.imageComplex, ?_, ?_, ?_, ?_, ?_⟩
  · rw [emb.imageComplex_faces]
    exact hLK.1.image _
  · rw [hspace]
    constructor
    · rintro ⟨x, hx, heq⟩
      exact hKs.1 (hgi (heq.trans hg0.symm) ▸ hx)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ r hr heq
      exact congrArg g (hKs.2 x hx y hy r hr (hgi ((hgsmul r hr x).trans heq)))
  · rw [hspace]
    simpa only [hLK.2.1] using emb.plHomeomorphic hLK.1
  · rw [hspace, ← hgimage]
    exact image_mono hsub
  · intro y hy hyn
    obtain ⟨z, hz, rfl⟩ := hgimage.symm ▸ hy
    obtain ⟨x, hx, r, hr, hxr⟩ := hcover z hz (fun heq => hyn (heq ▸ hg0))
    exact ⟨g x, hspace.symm ▸ ⟨x, hx, rfl⟩, r, hr, (hgsmul r hr x).symm.trans (congrArg g hxr)⟩

open Filter
open scoped Topology

private theorem zeroMass_linear_apply {m : ℕ} {ι : Type*} [Fintype ι]
    (p : ι → Coord m) (w : ι → ℝ) (hmass : ∑ i, w i = 0)
    (f : Coord m →ᵃ[ℝ] ℝ) :
    f.linear (∑ i, w i • p i) = ∑ i, w i * f (p i) := by
  have hlin (i : ι) : f.linear (p i) = f (p i) - f 0 := by
    have h := f.linearMap_vsub (p i) 0
    change f.linear (p i - 0) = f (p i) - f 0 at h
    rw [sub_zero] at h
    exact h
  simp only [map_sum, map_smul, smul_eq_mul, hlin, mul_sub, sum_sub_distrib]
  rw [← sum_mul, hmass, zero_mul, sub_zero]

private theorem zeroMass_sum_mem_direction {m : ℕ} {ι : Type*} [Fintype ι]
    (p : ι → Coord m) (w : ι → ℝ) (hmass : ∑ i, w i = 0) :
    (∑ i, w i • p i) ∈ (affineSpan ℝ (Set.range p)).direction := by
  have h := weightedVSub_mem_vectorSpan hmass p
  rw [← direction_affineSpan, Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero
    _ _ _ hmass 0, Finset.weightedVSubOfPoint_apply] at h
  simpa using h

open scoped Classical in
private theorem cappedSimplex_prescribed_affine_derivatives {m : ℕ} {ι : Type*} [Fintype ι]
    (s : Finset ι) {q w : ι → ℝ} {h : ℝ} (hh : 0 < h)
    (hq₀ : ∀ i ∈ s, q i = 0) (hq₁ : ∀ i ∉ s, h < q i)
    (hw : ∀ i, 0 ≤ w i) (hmass : ∑ i, w i = 1) (hcap : ∑ i, w i * q i ≤ h)
    (p : ι → Coord m) (f : Option ι → Coord m →ᵃ[ℝ] ℝ)
    (hf : ∀ i j, f (some i) (p j) = if j = i then 1 else 0)
    (hf₀ : ∀ j, f none (p j) = h - q j) (a : ι → ℝ) (b : ℝ) :
    ∃ e ∈ (affineSpan ℝ (Set.range p)).direction,
      (∀ i, w i = 0 → (f (some i)).linear e = a i) ∧
      ((∑ i, w i * q i) = h → (f none).linear e = b) := by
  classical
  obtain ⟨d, hd, hcoord, hcut⟩ :=
    cappedSimplex_prescribed_active_derivatives s hh hq₀ hq₁ hw hmass hcap a (-b)
  refine ⟨∑ i, d i • p i, zeroMass_sum_mem_direction p d hd, ?_, ?_⟩
  · intro i hi
    rw [zeroMass_linear_apply p d hd, ← hcoord i hi]
    simp [hf, mul_ite]
  · intro hact
    rw [zeroMass_linear_apply p d hd]
    simp only [hf₀, mul_sub, sum_sub_distrib]
    rw [← sum_mul, hd, zero_mul, zero_sub, hcut hact, neg_neg]

private theorem standard_barycentric_coordinate {k : ℕ}
    {A : Finset (Coord k)} (hA : A ⊆ standardVertices k)
    {x : Coord k} {w : Coord k → ℝ}
    (hw : Barycentric A x w) (i : Fin k) : x i = w (standardVertex k i) := by
  classical
  let v := standardVertex k
  rw [← hw.point]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : v i ∈ A
  · rw [Finset.sum_eq_single (v i)]
    · simp [v, standardVertex]
    · intro z hz hne
      obtain ⟨j, _, rfl⟩ := mem_map.mp (hA hz)
      have hji : j ≠ i := fun e => hne (congrArg v e)
      simp [v, standardVertex, Pi.single_eq_of_ne hji.symm]
    · exact fun h => (h hi).elim
  · rw [hw.zero_off _ hi]
    apply sum_eq_zero
    intro z hz
    obtain ⟨j, _, rfl⟩ := mem_map.mp (hA hz)
    have hji : j ≠ i := fun e => hi (e ▸ hz)
    simp [v, standardVertex, Pi.single_eq_of_ne hji.symm]

open scoped Classical in
private theorem linkSpace_stellar_standard_full {k : ℕ} (hk : 1 < k)
    {o : Coord k} {w : Coord k → ℝ}
    (hw : Barycentric (standardVertices k) o w)
    (hpos : ∀ v ∈ standardVertices k, 0 < w v) :
    let T := standardVertices k
    let C := fullSimplex T (standardVertices_indep k)
    let hT : T ∈ C.faces := mem_fullSimplex_faces.mpr
      ⟨card_pos.mp (by rw [standardVertices_card]; omega), Finset.Subset.rfl⟩
    let L := stellarComplex C hT (by change 1 < (standardVertices k).card; rwa [standardVertices_card]) hw hpos
    linkSpace L {o} = simplexBoundary k := by
  classical
  dsimp only
  let T := standardVertices k
  let v := standardVertex k
  have hv (i : Fin k) : v i ∈ T := mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hT : T ∈ (fullSimplex T (standardVertices_indep k)).faces :=
    mem_fullSimplex_faces.mpr ⟨card_pos.mp (by rw [standardVertices_card]; omega), Finset.Subset.rfl⟩
  have hc : 1 < T.card := by change 1 < (standardVertices k).card; rwa [standardVertices_card]
  let L := stellarComplex _ hT hc hw hpos
  change linkSpace L {o} = _
  rw [← space_linkComplex]
  ext x
  rw [mem_space_iff]
  constructor
  · rintro ⟨u, hu, hx⟩
    obtain ⟨hne, huT, hproper⟩ := (mem_linkComplex_stellarPoint_iff hT hc hw hpos).mp hu
    have hsub : u ⊆ T := fun z hz => (mem_fullSimplex_faces.mp huT).2 (Finset.mem_union_right _ hz)
    obtain ⟨a, haT, hau⟩ := Finset.not_subset.mp hproper
    obtain ⟨i, _, rfl⟩ := mem_map.mp haT
    obtain ⟨b, hb⟩ := barycentric_exists hx
    exact ⟨(convexHull_standardVertices k).subset ((convexHull_mono (coe_subset.mpr hsub)) hx),
      i, (standard_barycentric_coordinate hsub hb i).trans (hb.zero_off _ hau)⟩
  · rintro ⟨hx, i, hi⟩
    obtain ⟨b, hb⟩ := barycentric_exists ((convexHull_standardVertices k).symm.subset hx)
    have hbi : b (v i) = 0 := (standard_barycentric_coordinate Finset.Subset.rfl hb i).symm.trans hi
    let u := T.erase (v i)
    have hu : u ⊆ T := erase_subset _ _
    have hne : u.Nonempty := card_pos.mp (by
      rw [card_erase_of_mem (hv i), standardVertices_card]
      omega)
    have hbu := hb.restrict hu (fun z hz => by
      by_cases h : z ∈ T
      · have hzv : z = v i := by
          by_contra h'
          exact hz (mem_erase.mpr ⟨h', h⟩)
        exact hzv ▸ hbi
      · exact hb.zero_off z h)
    refine ⟨u, (mem_linkComplex_stellarPoint_iff hT hc hw hpos).mpr
      ⟨hne, mem_fullSimplex_faces.mpr ⟨hne.mono Finset.subset_union_right, Finset.union_subset Finset.Subset.rfl hu⟩,
        fun h => (Finset.notMem_erase _ _) (h (hv i))⟩, hbu.mem_convexHull⟩

private def coordinateSum (k : ℕ) : Coord k →ₗ[ℝ] ℝ :=
  ∑ i : Fin k, LinearMap.proj i

private theorem coordinateSum_apply (k : ℕ) (x : Coord k) :
    coordinateSum k x = ∑ i, x i := by
  simp [coordinateSum, LinearMap.sum_apply]

private theorem coordinateSum_standardVertex {k : ℕ} (i : Fin k) :
    coordinateSum k (standardVertex k i) = 1 := by
  classical
  simp [coordinateSum_apply, standardVertex, Pi.single_apply]

private def standardRadialTarget (k : ℕ) (j : Option (Fin k)) :
    Set (Coord (if j.isSome then k - 1 else k)) := by
  cases j with
  | none => exact simplexBoundary k
  | some _ => exact stdSimplex ℝ (Fin (k - 1))

private theorem standard_radial_model {k : ℕ} (hk : 2 < k) (j : Option (Fin k)) :
    let W := (coordinateSum k).ker
    let D : Set (Coord k) := {x ∈ W | ∀ i, j = some i → 0 ≤ x i}
    let X := standardRadialTarget k j
    ∃ R : Complex k, R.faces.Finite ∧ IsRadialSection R.space ∧
      PLHomeomorphic R.space X ∧ R.space ⊆ D ∧
      ∀ y ∈ D, y ≠ 0 → ∃ x ∈ R.space, ∃ r : ℝ, 0 < r ∧ r • x = y := by
  classical
  let W := (coordinateSum k).ker
  let T := standardVertices k
  let v := standardVertex k
  let A := j.elim T (fun i => T.erase (v i))
  have hv (i : Fin k) : v i ∈ T := mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hA : A ⊆ T := by cases j <;> simp [A, erase_subset]
  have hAc : 1 < A.card := by
    cases j with
    | none => simpa [A, T, standardVertices_card] using (show 1 < k by omega)
    | some i =>
      change 1 < (T.erase (v i)).card
      rw [card_erase_of_mem (hv i), standardVertices_card]
      omega
  have hiA (i : Fin k) : v i ∈ A ↔ j ≠ some i := by
    cases j with
    | none => simpa [A] using hv i
    | some a =>
      change v i ∈ T.erase (v a) ↔ some a ≠ some i
      simp [(standardVertex k).injective.ne_iff, hv, ne_comm]
  obtain ⟨o, w, hw, hpos⟩ := positiveBarycentric_exists (card_pos.mp (by omega : 0 < A.card))
  let C := fullSimplex T (standardVertices_indep k)
  have hAf : A ∈ C.faces := mem_fullSimplex_faces.mpr ⟨card_pos.mp (by omega), hA⟩
  let L := stellarComplex C hAf hAc hw hpos
  have hLC := stellarComplex_isSubdivision (fullSimplex_finite (standardVertices_indep k)) hAf hAc hw hpos
  have hL : L.space = stdSimplex ℝ (Fin k) := hLC.2.1.trans
    ((fullSimplex_space _).trans (convexHull_standardVertices k))
  have ho : o ∈ stdSimplex ℝ (Fin k) :=
    (convexHull_standardVertices k).subset ((convexHull_mono (coe_subset.mpr hA)) hw.mem_convexHull)
  have ho0 (i : Fin k) : o i = 0 ↔ j = some i := by
    rw [standard_barycentric_coordinate hA hw i]
    constructor
    · intro h
      by_contra hn
      exact (hpos _ ((hiA i).mpr hn)).ne' h
    · intro h
      exact hw.zero_off _ (fun hx => ((hiA i).mp hx) h)
  have hvo : {o} ∈ L.faces := by
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < A.card)
    exact ⟨Finset.singleton_nonempty _, stellarFacet A o a, Or.inr ⟨A, hAf, Finset.Subset.rfl, a, ha, rfl⟩,
      Finset.singleton_subset_iff.mpr (mem_stellarFacet_iff.mpr (Or.inl rfl))⟩
  have hPL : PLHomeomorphic (linkSpace L {o}) (standardRadialTarget k j) := by
    cases j with
    | none =>
      change PLHomeomorphic (linkSpace L {o}) (simplexBoundary k)
      have h' := linkSpace_stellar_standard_full (k := k) (by omega) (o := o) (w := w)
        (show Barycentric (standardVertices k) o w from hw)
        (show ∀ v ∈ standardVertices k, 0 < w v from hpos)
      change linkSpace L {o} = simplexBoundary k at h'
      rw [h']
      exact ⟨linkComplex L {o}, linkComplex L {o}, hLC.1.subset (fun _ h => h.1),
        hLC.1.subset (fun _ h => h.1), by rwa [space_linkComplex], by rwa [space_linkComplex],
        ⟨Equiv.refl _, fun _ => Iff.rfl⟩⟩
    | some i =>
      have hn : v i ∉ A := fun h => ((hiA i).mp h) rfl
      have hb := stellar_fullSimplex_properFace_link_ball (standardVertices_indep k)
        hAf hAc hw hpos (hv i) hn
      rw [standardVertices_card] at hb
      exact hb
  let f (i : Fin k) : Coord k →ᵃ[ℝ] ℝ := (LinearMap.proj i).toAffineMap
  obtain ⟨E, hE, hoE, hlocal⟩ := affine_cut_local_active f (show ∀ i, 0 ≤ f i o from ho.1)
  let p : Coord k →ₗ[ℝ] Coord k := LinearMap.id
  have hp : p.ker = vectorSpan ℝ (({o} : Finset _) : Set (Coord k)) := by simp [p]
  have hb : Barycentric ({o} : Finset _) o (fun z => if z = o then 1 else 0) := by
    refine ⟨fun z => by split <;> norm_num, ?_, by simp, by simp⟩
    intro z hz
    have hn : z ≠ o := by simpa using hz
    exact if_neg hn
  let D : Set (Coord k) := {x ∈ W | ∀ i, j = some i → 0 ≤ x i}
  have hEq (x) (hx : x ∈ E) : x - o ∈ D ↔ x ∈ L.space ∧ p (x - o) = x - o := by
    have hmass : x - o ∈ W ↔ (∑ i, x i) = 1 := by
      change coordinateSum k (x - o) = 0 ↔ _
      rw [map_sub, coordinateSum_apply, coordinateSum_apply, ho.2, sub_eq_zero]
    have hsign : (∀ i : Fin k, 0 ≤ x i) ↔ ∀ i, j = some i → 0 ≤ (x - o) i := by
      apply forall_congr'
      intro i
      have h := (hlocal x hx).1 i
      change 0 ≤ x i ↔ (o i = 0 → 0 ≤ (x - o) i) at h
      rwa [ho0] at h
    rw [hL]
    change (x - o ∈ W ∧ _) ↔ (((∀ i : Fin k, 0 ≤ x i) ∧ _) ∧ _)
    rw [hmass, hsign, and_comm]
    simp [p]
  have hD (r : ℝ) (hr : 0 < r) (x : Coord k) :
      r • x ∈ D ↔ x ∈ D := by
    change (coordinateSum k (r • x) = 0 ∧ _) ↔ (coordinateSum k x = 0 ∧ _)
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hr.ne', false_or,
      mul_nonneg_iff_of_pos_left hr]
  obtain ⟨R, hR, hRs, hRP, hRd, hRf⟩ :=
    face_link_radial_model hLC.1 hvo hb (by intro z hz; simp only [Finset.mem_singleton] at hz; simp [hz])
      p hp (fun _ => rfl) hE hoE hEq hD LinearMap.id (fun _ _ _ _ h => h)
  have he : (LinearMap.id : Coord k →ₗ[ℝ] Coord k) '' D = D := Set.image_id D
  rw [he] at hRd hRf
  change ∃ R : Complex k, R.faces.Finite ∧ IsRadialSection R.space ∧
    PLHomeomorphic R.space (standardRadialTarget k j) ∧ R.space ⊆ D ∧
    ∀ y ∈ D, y ≠ 0 → ∃ x ∈ R.space, ∃ r : ℝ, 0 < r ∧ r • x = y
  exact ⟨R, hR, hRs, plHomeomorphic_trans (plHomeomorphic_symm hRP) hPL, hRd, hRf⟩

private theorem radial_simplex_linearIndependent {m : ℕ} {K : Complex m}
    (hK : IsRadialSection K.space) {s : Finset (Coord m)}
    (hs : s ∈ K.faces) : LinearIndependent ℝ ((↑) : s → Coord m) := by
  classical
  have hn : (0 : Coord m) ∉ affineSpan ℝ (s : Set (Coord m)) := by
    intro hz
    obtain ⟨x, a, ha, hpos⟩ := positiveBarycentric_exists (K.nonempty_of_mem_faces hs)
    have hx := K.convexHull_subset_space hs ha.mem_convexHull
    have hx0 : x ≠ 0 := fun h => hK.1 (h ▸ hx)
    have hxspan := convexHull_subset_affineSpan _ ha.mem_convexHull
    have hd : x ∈ vectorSpan ℝ (s : Set (Coord m)) := by
      rw [← direction_affineSpan]
      simpa using (affineSpan ℝ (s : Set (Coord m))).vsub_mem_direction hxspan hz
    obtain ⟨b, hb, hbpoint⟩ := signed_weights_of_mem_vectorSpan hd
    have he := (eventually_pos_of_face_weights hpos b).filter_mono
      (show 𝓝[Set.Ioi 0] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have hpos' : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, ht0⟩ := (he.and hpos').exists
    let w (z : Coord m) := if z ∈ s then a z + t * b z else 0
    have hw : Barycentric s (x + t • x) w := by
      have hw' (z) (hz : z ∈ s) : w z = a z + t * b z := if_pos hz
      refine ⟨fun z => ?_, fun z hz => if_neg hz, ?_, ?_⟩
      · by_cases hz : z ∈ s
        · exact (hw' z hz).symm ▸ (ht z hz).le
        · simp [w, hz]
      · rw [sum_congr rfl hw', sum_add_distrib, ← mul_sum,
          ha.mass, hb, mul_zero, add_zero]
      · rw [sum_congr rfl (fun z hz => congrArg (· • z) (hw' z hz))]
        simp only [add_smul, mul_smul, sum_add_distrib, ← smul_sum, ha.point, hbpoint]
    have hy := K.convexHull_subset_space hs hw.mem_convexHull
    have h := hK.2 _ hx _ hy (1 + t) (by linarith)
      (by rw [add_smul, one_smul])
    have hh : x + t • x = x + 0 := by simpa only [add_zero] using h.symm
    exact (smul_ne_zero ht0.ne' hx0) (add_left_cancel hh)
  let f : s → Coord m := (↑)
  have hf : Set.range f = (s : Set (Coord m)) := by simp [f]
  change LinearIndependent ℝ f
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have hmass : (∑ i, w i) = 0 := by
    by_contra hn'
    let u (i : s) := (∑ j, w j)⁻¹ * w i
    have hu : (∑ i, u i) = 1 := by rw [show ∑ i, u i = _ from (mul_sum ..).symm,
      inv_mul_cancel₀ hn']
    have hmem := affineCombination_mem_affineSpan hu f
    rw [hf, Finset.affineCombination_eq_linear_combination _ _ _ hu] at hmem
    simp only [u, mul_smul, ← smul_sum, hw, smul_zero] at hmem
    exact hn hmem
  apply (affineIndependent_iff_of_fintype ℝ f).mp (K.indep hs) w hmass
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hmass 0,
    Finset.weightedVSubOfPoint_apply]
  simpa using hw

private theorem plHomeomorphic_radial_sections {m : ℕ} {K N : Complex m}
    {D : Set (Coord m)}
    (hK : K.faces.Finite) (hN : N.faces.Finite)
    (hKs : IsRadialSection K.space) (hNs : IsRadialSection N.space)
    (hKD : K.space ⊆ D) (hND : N.space ⊆ D)
    (hKcov : ∀ y ∈ D, y ≠ 0 → ∃ x ∈ K.space, ∃ r : ℝ, 0 < r ∧ r • x = y)
    (hNcov : ∀ y ∈ D, y ≠ 0 → ∃ x ∈ N.space, ∃ r : ℝ, 0 < r ∧ r • x = y) :
    PLHomeomorphic K.space N.space :=
  plHomeomorphic_of_same_positive_rays hK hN hKs hNs
    (fun _ hs => radial_simplex_linearIndependent hNs hs)
    (fun x hx => hNcov x (hKD hx) (fun h => hKs.1 (h ▸ hx)))
    (fun x hx => by
      obtain ⟨y, hy, r, hr, h⟩ := hKcov x (hND hx) (fun h => hNs.1 (h ▸ hx))
      exact ⟨y, hy, r⁻¹, inv_pos.mpr hr, by rw [← h, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩)

private theorem radial_section_linear_image {m p : ℕ} {K : Complex m}
    {V : Submodule ℝ (Coord m)} {D : Set (Coord m)}
    (hK : K.faces.Finite) (hKs : IsRadialSection K.space) (hDV : D ⊆ V)
    (hKD : K.space ⊆ D)
    (hKcov : ∀ y ∈ D, y ≠ 0 → ∃ x ∈ K.space, ∃ r : ℝ, 0 < r ∧ r • x = y)
    (g : Coord m →ₗ[ℝ] Coord p)
    (hg : InjOn g V) :
    ∃ N : Complex p, N.faces.Finite ∧ IsRadialSection N.space ∧
      PLHomeomorphic K.space N.space ∧ N.space ⊆ g '' D ∧
      ∀ y ∈ g '' D, y ≠ 0 → ∃ x ∈ N.space, ∃ r : ℝ, 0 < r ∧ r • x = y := by
  classical
  let emb : HullEmbedding K g := by
    refine ⟨hg.mono (hKD.trans hDV), fun t _ => ?_⟩
    rw [coe_image]
    exact g.image_convexHull _
  refine ⟨emb.imageComplex, ?_, ?_, ?_, ?_, ?_⟩
  · rw [emb.imageComplex_faces]
    exact hK.image _
  · rw [emb.imageComplex_space]
    constructor
    · rintro ⟨x, hx, heq⟩
      have hz := hg (hDV (hKD hx)) V.zero_mem (heq.trans g.map_zero.symm)
      exact hKs.1 (hz ▸ hx)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ r hr hxy
      exact congrArg g (hKs.2 _ hx _ hy r hr
        (hg (V.smul_mem r (hDV (hKD hx))) (hDV (hKD hy)) ((g.map_smul r x).trans hxy)))
  · rw [emb.imageComplex_space]
    exact emb.plHomeomorphic hK
  · rw [emb.imageComplex_space]
    exact image_mono hKD
  · rintro _ ⟨y, hy, rfl⟩ hy0
    obtain ⟨x, hx, r, hr, hxy⟩ := hKcov y hy (fun h => hy0 (h ▸ g.map_zero))
    exact ⟨g x, emb.imageComplex_space.symm ▸ ⟨x, hx, rfl⟩, r, hr, by rw [← g.map_smul, hxy]⟩

private theorem linearEquiv_align_functionals {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {f g : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ E : V ≃ₗ[ℝ] V, ∀ x, g (E x) = f x := by
  have hex (l : V →ₗ[ℝ] ℝ) (hl : l ≠ 0) : ∃ x, l x ≠ 0 := by
    by_contra! h
    exact hl (LinearMap.ext h)
  obtain ⟨x, hx⟩ := hex f hf
  obtain ⟨y, hy⟩ := hex g hg
  obtain ⟨v, hvf, hvg⟩ : ∃ v, f v ≠ 0 ∧ g v ≠ 0 := by
    by_cases hxg : g x = 0
    · by_cases hyf : f y = 0
      · exact ⟨x + y, by simpa [hyf] using hx, by simpa [hxg] using hy⟩
      · exact ⟨y, hyf, hy⟩
    · exact ⟨x, hx, hxg⟩
  let e := (g v)⁻¹ • v
  have heg : g e = 1 := by simp [e, inv_mul_cancel₀ hvg]
  have hef : f e ≠ 0 := by simp [e, hvf, hvg]
  let B : V →ₗ[ℝ] V := LinearMap.id + (f - g).smulRight e
  have hB (x : V) : B x = x + (f x - g x) • e := rfl
  have hBg (x : V) : g (B x) = f x := by simp [hB, heg]
  have hBi : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hfx : f x = 0 := by rw [← hBg, hx, map_zero]
    have hxe : x = g x • e := by
      rw [hB, hfx, zero_sub, neg_smul, ← sub_eq_add_neg, sub_eq_zero] at hx
      exact hx
    have hz : g x * f e = 0 := by
      have h := congrArg f hxe
      rwa [map_smul, smul_eq_mul, hfx, eq_comm] at h
    rw [hxe, (mul_eq_zero.mp hz).resolve_right hef, zero_smul]
  exact ⟨LinearEquiv.ofInjectiveOfFinrankEq B hBi rfl, hBg⟩

private theorem coordinateSum_ker_finrank {k : ℕ} (hk : 0 < k) :
    Module.finrank ℝ (coordinateSum k).ker = k - 1 := by
  have hn : coordinateSum k ≠ 0 := by
    intro h
    have hh := coordinateSum_standardVertex ⟨0, hk⟩
    simp [h] at hh
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

private theorem radial_section_standard {m d : ℕ} {K : Complex m}
    (hd : 2 ≤ d) (V : Submodule ℝ (Coord m)) (hV : Module.finrank ℝ V = d)
    (j : Option (Fin (d + 1))) (f : V →ₗ[ℝ] ℝ) (hf : j.isSome = true → f ≠ 0)
    (hK : K.faces.Finite) (hKs : IsRadialSection K.space)
    (hKD : K.space ⊆ {x | ∃ hx : x ∈ V, ∀ i, j = some i → 0 ≤ f ⟨x, hx⟩})
    (hKcov : ∀ y ∈ {x | ∃ hx : x ∈ V, ∀ i, j = some i → 0 ≤ f ⟨x, hx⟩},
      y ≠ 0 → ∃ x ∈ K.space, ∃ r : ℝ, 0 < r ∧ r • x = y) :
    PLHomeomorphic K.space (standardRadialTarget (d + 1) j) := by
  let W := (coordinateSum (d + 1)).ker
  have hW : Module.finrank ℝ W = d := coordinateSum_ker_finrank (by omega)
  let E₀ : V ≃ₗ[ℝ] W := LinearEquiv.ofFinrankEq _ _ (hV.trans hW.symm)
  have hE : ∃ E : V ≃ₗ[ℝ] W, ∀ x i, j = some i → (E x).val i = f x := by
    cases j with
    | none => exact ⟨E₀, fun _ _ h => by cases h⟩
    | some i =>
      let l : V →ₗ[ℝ] ℝ := (LinearMap.proj i).comp (W.subtype.comp E₀.toLinearMap)
      have hl : l ≠ 0 := by
        have he : ∃ a : Fin (d + 1), a ≠ i := by
          let a : Fin (d + 1) := ⟨0, by omega⟩
          let b : Fin (d + 1) := ⟨1, by omega⟩
          by_cases h : a = i
          · exact ⟨b, fun h' => by
              have hz : b.val = a.val := congrArg Fin.val (h'.trans h.symm)
              nomatch hz⟩
          · exact ⟨a, h⟩
        obtain ⟨a, ha⟩ := he
        let z := standardVertex (d + 1) i - standardVertex (d + 1) a
        have hz : z ∈ W := by
          change coordinateSum (d + 1) z = 0
          simp [z, coordinateSum_standardVertex]
        have hzi : z i = 1 := by simp [z, standardVertex, Pi.single_eq_of_ne ha.symm]
        intro hl
        have hvan := LinearMap.congr_fun hl (E₀.symm ⟨z, hz⟩)
        change ((E₀ (E₀.symm ⟨z, hz⟩)).val) i = 0 at hvan
        rw [E₀.apply_symm_apply] at hvan
        change z i = 0 at hvan
        rw [hzi] at hvan
        exact one_ne_zero hvan
      obtain ⟨B, hB⟩ := linearEquiv_align_functionals (hf rfl) hl
      refine ⟨B.trans E₀, fun x a h => ?_⟩
      cases h
      exact hB x
  obtain ⟨E, hE⟩ := hE
  obtain ⟨U, hU⟩ := V.exists_isCompl
  let g := W.subtype.comp (E.toLinearMap.comp (V.projectionOnto U hU))
  have hg (x : V) : g x = (E x).val := by
    change (E (V.projectionOnto U hU x)).val = _
    rw [Submodule.projectionOnto_apply_left]
  have hgInj : InjOn g V := by
    intro x hx y hy he
    rw [hg (⟨x, hx⟩ : V), hg (⟨y, hy⟩ : V)] at he
    exact congrArg Subtype.val (E.injective (Subtype.ext he))
  let C := {x | ∃ hx : x ∈ V, ∀ i, j = some i → 0 ≤ f ⟨x, hx⟩}
  let D : Set (Coord (d + 1)) := {x ∈ W | ∀ i, j = some i → 0 ≤ x i}
  have hCD : g '' C = D := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy, hyf⟩, rfl⟩
      rw [hg (⟨y, hy⟩ : V)]
      exact ⟨(E ⟨y, hy⟩).property, fun i hi => (hE ⟨y, hy⟩ i hi).symm ▸ hyf i hi⟩
    · rintro ⟨hx, hxf⟩
      let y := E.symm ⟨x, hx⟩
      have hxy : E y = ⟨x, hx⟩ := E.apply_symm_apply _
      refine ⟨y.val, ⟨y.property, fun i hi => (hE y i hi) ▸ ?_⟩, (hg y).trans (congrArg Subtype.val hxy)⟩
      exact (congrArg (fun z : W => z.val i) hxy).symm ▸ hxf i hi
  obtain ⟨N, hN, hNs, hKN, hND, hNcov⟩ :=
    radial_section_linear_image hK hKs (show C ⊆ V from fun _ h => h.choose) hKD hKcov g hgInj
  rw [hCD] at hND hNcov
  obtain ⟨R, hR, hRs, hRX, hRD, hRcov⟩ := standard_radial_model (by omega : 2 < d + 1) j
  exact plHomeomorphic_trans hKN
    (plHomeomorphic_trans (plHomeomorphic_radial_sections hN hR hNs hRs hND hRD hNcov hRcov) hRX)

private theorem affineMap_linear_zero_on_faceSpan {m : ℕ}
    {s : Finset (Coord m)} {o : Coord m}
    {a : Coord m → ℝ} (ha : Barycentric s o a)
    (hpos : ∀ v ∈ s, 0 < a v) (f : Coord m →ᵃ[ℝ] ℝ)
    (hv : ∀ v ∈ s, 0 ≤ f v) (ho : f o = 0) :
    ∀ x ∈ vectorSpan ℝ (s : Set (Coord m)), f.linear x = 0 := by
  classical
  have hsum : ∑ v ∈ s, a v * f v = 0 := by
    rw [← ha.affine_apply f, ho]
  have hf : EqOn f (AffineMap.const ℝ _ (0 : ℝ)) (s : Set (Coord m)) := by
    intro v hv'
    have hx := (sum_eq_zero_iff_of_nonneg
      (fun x hx => mul_nonneg (ha.nonneg x) (hv x hx))).mp hsum v hv'
    exact (mul_eq_zero.mp hx).resolve_left (hpos v hv').ne'
  exact AffineMap.linear_eqOn_vectorSpan hf

private theorem linearCut_radial_standard {m d : ℕ} {ι : Type*}
    {K : Complex m} (hd : 2 ≤ d) (I : Finset ι)
    (f : ι → Coord m →ₗ[ℝ] ℝ)
    (V : Submodule ℝ (Coord m)) (hV : Module.finrank ℝ V = d)
    (hK : K.faces.Finite) (hKs : IsRadialSection K.space)
    (he : ∃ e ∈ V, ∀ i ∈ I, f i e = 1)
    (hsub : K.space ⊆ {x ∈ V | ∀ i ∈ I, 0 ≤ f i x})
    (hcov : ∀ y ∈ {x ∈ V | ∀ i ∈ I, 0 ≤ f i x}, y ≠ 0 →
      ∃ x ∈ K.space, ∃ r : ℝ, 0 < r ∧ r • x = y) :
    PLHomeomorphic K.space (stdSimplex ℝ (Fin d)) ∨
      PLHomeomorphic K.space (simplexBoundary (d + 1)) := by
  classical
  by_cases hI : I.Nonempty
  · obtain ⟨j, hj⟩ := hI
    obtain ⟨e, heV, hef⟩ := he
    obtain ⟨N, hN, hNs, hKN, hND, hNcov⟩ :=
      finiteLinearCone_radial_halfspace hK hKs I hj f V heV hef hsub hcov
    let g := (f j).comp V.subtype
    have hg : g ≠ 0 := by
      intro hz
      have h := LinearMap.congr_fun hz ⟨e, heV⟩
      exact one_ne_zero ((hef j hj).symm.trans h)
    let a : Fin (d + 1) := ⟨0, by omega⟩
    have hD : {x | ∃ hx : x ∈ V, ∀ i, some a = some i → 0 ≤ g ⟨x, hx⟩} =
        {x ∈ V | 0 ≤ f j x} := by
      ext x
      exact ⟨fun ⟨hx, h⟩ => ⟨hx, h a rfl⟩, fun ⟨hx, h⟩ => ⟨hx, fun _ _ => h⟩⟩
    have h := radial_section_standard hd V hV (some a) g (fun _ => hg) hN hNs
      (hD.symm ▸ hND) (hD.symm ▸ hNcov)
    left
    exact plHomeomorphic_trans hKN h
  · have hI0 := Finset.not_nonempty_iff_eq_empty.mp hI
    have hD : {x | ∃ hx : x ∈ V, ∀ i : Fin (d + 1), (none : Option (Fin (d + 1))) = some i →
        0 ≤ (0 : V →ₗ[ℝ] ℝ) ⟨x, hx⟩} = {x ∈ V | ∀ i ∈ I, 0 ≤ f i x} := by
      ext x
      simp [hI0]
    right
    exact radial_section_standard hd V hV none 0 (by simp) hK hKs
      (hD.symm ▸ hsub) (hD.symm ▸ hcov)

open scoped Classical in
private theorem affineCut_low_links {m n : ℕ} {ι : Type*} [Fintype ι]
    {K : Complex m} (hK : K.faces.Finite) (A : AffineSubspace ℝ (Coord m))
    (hA : Module.finrank ℝ A.direction = n)
    (f : ι → Coord m →ᵃ[ℝ] ℝ)
    (hspace : ∀ x, x ∈ K.space ↔ x ∈ A ∧ ∀ i, 0 ≤ f i x)
    (hderiv : ∀ o ∈ K.space, ∀ b : ι → ℝ,
      ∃ e ∈ A.direction, ∀ i, f i o = 0 → (f i).linear e = b i)
    {s : Finset (Coord m)} (hs : s ∈ K.faces) (hsc : s.card < n) :
    HasBallLink n K s ∨ PLHomeomorphic (linkSpace K s) (simplexBoundary (n + 2 - s.card)) := by
  classical
  obtain ⟨o, a, ha, hpos⟩ := positiveBarycentric_exists (K.nonempty_of_mem_faces hs)
  have hoK := K.convexHull_subset_space hs ha.mem_convexHull
  obtain ⟨hoA, hof⟩ := (hspace o).mp hoK
  let S := vectorSpan ℝ (s : Set (Coord m))
  have hsA : (s : Set (Coord m)) ⊆ A :=
    fun v hv => ((hspace v).mp (K.convexHull_subset_space hs (subset_convexHull ℝ _ hv))).1
  have hSA : S ≤ A.direction := by
    change vectorSpan ℝ (s : Set (Coord m)) ≤ A.direction
    rw [← direction_affineSpan]
    exact AffineSubspace.direction_le (affineSpan_le.mpr hsA)
  obtain ⟨U, hSU⟩ := S.exists_isCompl
  let p := U.projection S hSU.symm
  have hpker : p.ker = S := Submodule.ker_projection _
  have hproj (x) : p (p x) = p x :=
    Submodule.projection_apply_of_mem_left _ (Submodule.projection_apply_mem _ _)
  have hpfix (x) : p x = x ↔ x ∈ U := Submodule.projection_eq_self_iff _ x
  let V := U ⊓ A.direction
  have hpd (x) : x - p x ∈ S := Submodule.sub_projection_mem _ _
  have hpV (x) (hx : x ∈ A.direction) : p x ∈ V := by
    refine ⟨Submodule.projection_apply_mem _ _, ?_⟩
    change p x ∈ A.direction
    have h := A.direction.sub_mem hx (hSA (hpd x))
    simpa only [sub_sub_cancel] using h
  have hSA' : S ⊔ V = A.direction := by
    apply le_antisymm (sup_le hSA inf_le_right)
    intro x hx
    exact Submodule.mem_sup.mpr ⟨x - p x, hpd x, p x, hpV x hx, sub_add_cancel _ _⟩
  have hSV : S ⊓ V = ⊥ := (hSU.disjoint.mono_right inf_le_left).eq_bot
  let d := n + 1 - s.card
  have hspos : 0 < s.card := card_pos.mpr (K.nonempty_of_mem_faces hs)
  have hS : Module.finrank ℝ S = s.card - 1 := by
    have h := (K.indep hs).finrank_vectorSpan (n := s.card - 1)
      (by rw [Fintype.card_coe]; omega)
    have he : Set.range ((↑) : s → Coord m) = (s : Set (Coord m)) := by simp
    rw [he] at h
    exact h
  have hV : Module.finrank ℝ V = d := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq S V
    rw [hSA', hSV, finrank_bot, add_zero, hA, hS] at h
    dsimp [d]
    omega
  let I : Finset ι := Finset.univ.filter (fun i => f i o = 0)
  have hI (i) : i ∈ I ↔ f i o = 0 := by simp [I]
  let g (i) := (f i).linear
  have hSzero (i) (hi : i ∈ I) : ∀ x ∈ S, g i x = 0 :=
    affineMap_linear_zero_on_faceSpan ha hpos (f i)
      (fun v hv => ((hspace v).mp (K.convexHull_subset_space hs
        (subset_convexHull ℝ _ hv))).2 i) ((hI i).mp hi)
  have he : ∃ e ∈ V, ∀ i ∈ I, g i e = 1 := by
    obtain ⟨e, he, hef⟩ := hderiv o hoK (fun _ => 1)
    refine ⟨p e, hpV e he, fun i hi => ?_⟩
    have hz := hSzero i hi _ (hpd e)
    rw [map_sub, sub_eq_zero] at hz
    exact hz.symm.trans (hef i ((hI i).mp hi))
  obtain ⟨E, hE, hoE, hlocal⟩ := affine_cut_local_active f hof
  let B : Set (Coord m) := {x ∈ V | ∀ i ∈ I, 0 ≤ g i x}
  have hEq (x) (hx : x ∈ E) : x - o ∈ B ↔ x ∈ K.space ∧ p (x - o) = x - o := by
    have hmem : x - o ∈ A.direction ↔ x ∈ A := A.vsub_right_mem_direction_iff_mem hoA x
    have hf : (∀ i ∈ I, 0 ≤ g i (x - o)) ↔ ∀ i, 0 ≤ f i x := by
      simp only [hI]
      exact forall_congr' fun i => ((hlocal x hx).1 i).symm
    change (((x - o ∈ U) ∧ x - o ∈ A.direction) ∧ _) ↔ _
    rw [hspace, hpfix, hmem, hf]
    exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨⟨h₂, h₃⟩, h₁⟩, fun ⟨⟨h₂, h₃⟩, h₁⟩ => ⟨⟨h₁, h₂⟩, h₃⟩⟩
  have hB (r : ℝ) (hr : 0 < r) (x) : r • x ∈ B ↔ x ∈ B := by
    have hv : r • x ∈ V ↔ x ∈ V := by
      refine ⟨fun h => ?_, fun h => V.smul_mem _ h⟩
      simpa only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using V.smul_mem r⁻¹ h
    change (_ ∈ V ∧ _) ↔ (_ ∈ V ∧ _)
    simp only [hv, map_smul, smul_eq_mul, mul_nonneg_iff_of_pos_left hr]
  obtain ⟨R, hR, hRs, hLR, hRD, hRcov⟩ :=
    face_link_radial_model hK hs ha hpos p hpker hproj hE hoE hEq hB
      LinearMap.id (fun _ _ _ _ h => h)
  rw [show (LinearMap.id : Coord m →ₗ[ℝ] Coord m) '' B = B from Set.image_id B] at hRD hRcov
  rcases linearCut_radial_standard (by dsimp [d]; omega) I g V hV hR hRs he hRD hRcov with h | h
  · exact Or.inl ⟨hsc.le, plHomeomorphic_trans hLR h⟩
  · right
    rw [show n + 2 - s.card = d + 1 by dsimp [d]; omega]
    exact plHomeomorphic_trans hLR h

open scoped Classical in
private theorem affine_cappedHull_cut_model {m n : ℕ} {Q : Complex m}
    {T s : Finset (Coord m)} (hs : s ⊆ T)
    (hi : AffineIndependent ℝ ((↑) : T → Coord m)) (hc : T.card = n + 1)
    {q : Coord m → ℝ} {h : ℝ} (hh : 0 < h)
    (hq₀ : ∀ v ∈ s, q v = 0) (hq₁ : ∀ v ∈ T, v ∉ s → h < q v)
    (F G : Coord m →ᵃ[ℝ] Coord m)
    (hGF : Function.LeftInverse G F) (hFG : Function.RightInverse G F)
    (hQ : Q.space = F '' cappedHull T q h) :
    ∃ (A : AffineSubspace ℝ (Coord m))
      (f : Option T → Coord m →ᵃ[ℝ] ℝ),
      Module.finrank ℝ A.direction = n ∧
      (∀ x, x ∈ Q.space ↔ x ∈ A ∧ ∀ i, 0 ≤ f i x) ∧
      (∀ o ∈ Q.space, ∀ b : Option T → ℝ,
        ∃ e ∈ A.direction, ∀ i, f i o = 0 → (f i).linear e = b i) ∧
      ∀ (M : Finset (Coord m)), M ⊆ T → ∀ x,
        x ∈ (⋃ v ∈ M, F '' cappedHull (T.erase v) q h) ↔
        x ∈ Q.space ∧ ∃ i : T, i.val ∈ M ∧ f (some i) x = 0 := by
  classical
  obtain ⟨c, hcweight, hspan⟩ := simplex_affine_weights_on_span hi
  let cap : Coord m →ᵃ[ℝ] ℝ :=
    AffineMap.const ℝ _ h - ∑ v ∈ T, q v • c v
  let u : Option T → Coord m →ᵃ[ℝ] ℝ :=
    fun i => i.elim cap (fun v => c v.val)
  have hcap (x : Coord m) : u none x = h - ∑ v ∈ T, c v x * q v := by
    simp [u, cap, affineMap_sum_apply, smul_eq_mul, mul_comm]
  have hineq (x) : x ∈ cappedHull T q h ↔
      x ∈ affineSpan ℝ (T : Set (Coord m)) ∧ ∀ i, 0 ≤ u i x := by
    constructor
    · rintro ⟨w, hw, hwcap⟩
      refine ⟨convexHull_subset_affineSpan _ hw.mem_convexHull, fun i => ?_⟩
      cases i with
      | none =>
        rw [hcap]
        exact sub_nonneg.mpr (by simpa only [hcweight x w hw] using hwcap)
      | some i => exact hcweight x w hw i.val ▸ hw.nonneg i.val
    · rintro ⟨hx, hf⟩
      obtain ⟨hm, hp, hz⟩ := hspan x hx
      let w (z) := c z x
      have hnon (v) : 0 ≤ w v := by
        by_cases hv : v ∈ T
        · exact hf (some ⟨v, hv⟩)
        · rw [show w v = 0 from hz v hv]
      have hcost := hf none
      rw [hcap, sub_nonneg] at hcost
      exact ⟨w, ⟨hnon, hz, hm, hp⟩, hcost⟩
  let p (i : T) := F i.val
  let A := affineSpan ℝ (Set.range p)
  let f (i : Option T) := (u i).comp G
  have hFr : Set.range p = F '' (T : Set (Coord m)) := by
    ext x
    exact ⟨fun ⟨v, hv⟩ => ⟨v.val, v.property, hv⟩, fun ⟨v, hv, he⟩ => ⟨⟨v, hv⟩, he⟩⟩
  have hA : A = (affineSpan ℝ (T : Set (Coord m))).map F := by
    rw [AffineSubspace.map_span]
    exact congrArg (affineSpan ℝ) hFr
  have hT : T.Nonempty := card_pos.mp (by omega)
  letI : Nonempty T := ⟨⟨hT.choose, hT.choose_spec⟩⟩
  have hdim : Module.finrank ℝ A.direction = n := by
    rw [direction_affineSpan]
    exact (hi.map' F hGF.injective).finrank_vectorSpan (by rw [Fintype.card_coe, hc])
  have hg_mem (x) (X : Set (Coord m)) : x ∈ F '' X ↔ G x ∈ X :=
    ⟨fun ⟨y, hy, he⟩ => (congrArg G he ▸ (hGF y).symm) ▸ hy,
      fun hx => ⟨G x, hx, hFG x⟩⟩
  have hAs (x) : x ∈ A ↔ G x ∈ affineSpan ℝ (T : Set (Coord m)) := by
    rw [hA]
    exact hg_mem x _
  refine ⟨A, f, hdim, fun x => ?_, ?_, ?_⟩
  · rw [hQ, hg_mem x, hineq, hAs]
    rfl
  · intro o ho b
    rw [hQ, hg_mem o] at ho
    obtain ⟨w, hw, hcost⟩ := ho
    have hδc (i j : T) : c i.val j.val = if j = i then 1 else 0 := by
      let a (z : Coord m) := if z = j.val then (1 : ℝ) else 0
      have ha : Barycentric T j.val a := by
        refine ⟨fun x => by dsimp [a]; split <;> norm_num, fun x hx => ?_, ?_, ?_⟩
        · exact if_neg (fun (e : x = j.val) => hx (e.symm ▸ j.property))
        · simp [a, j.property]
        · simp only [a, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', j.property, if_true]
      rw [hcweight j.val a ha]
      by_cases hij : j = i
      · subst j
        simp [a]
      · have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h.symm)
        simp [a, hij, hne]
    have hδ (i j : T) : f (some i) (p j) = if j = i then 1 else 0 := by
      change c i.val (G (F j.val)) = _
      rw [hGF, hδc]
    have hf₀ (j : T) : f none (p j) = h - q j.val := by
      change u none (G (F j.val)) = _
      rw [hGF, hcap]
      congr 1
      rw [← sum_attach T (fun v => c v j.val * q v)]
      change (∑ i : T, c i.val j.val * q i.val) = q j.val
      simp only [hδc, ite_mul, one_mul, zero_mul, sum_ite_eq]
      simp
    let S : Finset T := Finset.univ.filter (fun v => v.val ∈ s)
    have hS (i : T) : i ∈ S ↔ i.val ∈ s := by simp [S]
    have hwM : (∑ i : T, w i.val) = 1 := by
      change (∑ i ∈ T.attach, w i.val) = 1
      rw [sum_attach T w]
      exact hw.mass
    have hwC : (∑ i : T, w i.val * q i.val) ≤ h := by
      change (∑ i ∈ T.attach, w i.val * q i.val) ≤ h
      rw [sum_attach T (fun v => w v * q v)]
      exact hcost
    obtain ⟨e, heA, heW, heC⟩ := cappedSimplex_prescribed_affine_derivatives
      (q := fun i : T => q i.val) (w := fun i : T => w i.val) S hh
      (fun i hi' => hq₀ _ ((hS i).mp hi')) (fun i hi' => hq₁ _ i.property (fun hv => hi' ((hS i).mpr hv)))
      (fun i => hw.nonneg i.val) hwM hwC p f (by intro i j; by_cases hij : j = i <;> simpa [hij] using hδ i j) hf₀ (fun i => b (some i)) (b none)
    refine ⟨e, heA, fun i hi' => ?_⟩
    cases i with
    | none =>
      change u none (G o) = 0 at hi'
      have hsum : (∑ v ∈ T, c v (G o) * q v) = ∑ i : T, w i.val * q i.val := by
        change _ = ∑ i ∈ T.attach, w i.val * q i.val
        rw [sum_attach T (fun v => w v * q v)]
        simp only [hcweight _ _ hw]
      rw [hcap, hsum, sub_eq_zero] at hi'
      exact heC hi'.symm
    | some i =>
      change c i.val (G o) = 0 at hi'
      rw [hcweight _ _ hw] at hi'
      exact heW i hi'
  · intro M hM x
    rw [hQ, hg_mem x]
    constructor
    · intro hx
      obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
      obtain ⟨w, hw, hcost, hv0⟩ := cappedHull_erase_iff.mp ((hg_mem x _).mp hxv)
      exact ⟨⟨w, hw, hcost⟩, ⟨v, hM hv⟩, hv, (hcweight _ _ hw v).trans hv0⟩
    · rintro ⟨⟨w, hw, hcost⟩, i, hiM, hi0⟩
      exact mem_iUnion₂.mpr ⟨i.val, hiM,
        (hg_mem x _).mpr (cappedHull_erase_iff.mpr ⟨w, hw, hcost, (hcweight _ _ hw i.val).symm.trans hi0⟩)⟩

private theorem shiftedSectorAffine_rightInverse {m : ℕ} {ε : ℝ}
    {s : Finset (Coord m)} (hR : 0 < 1 - (s.card : ℝ) * ε) :
    Function.RightInverse (unshiftedSectorAffine ε s) (shiftedSectorAffine ε s) := by
  intro x
  let R : ℝ := 1 - (s.card : ℝ) * ε
  let p : Coord m := ∑ v ∈ s, ε • v
  change p + R • (R⁻¹ • (x - p)) = x
  rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  abel


open scoped Classical in
private theorem affineCut_marked_link_model {m n : ℕ} {ι : Type*} [Fintype ι]
    {K J : Complex m} (hfin : J.faces.Finite) (hJ : J ≤ K)
    (A : AffineSubspace ℝ (Coord m)) (hA : Module.finrank ℝ A.direction = n)
    (f : ι → Coord m →ᵃ[ℝ] ℝ) (F : Finset ι)
    (hspace : ∀ x, x ∈ K.space ↔ x ∈ A ∧ ∀ i, 0 ≤ f i x)
    (hJspace : ∀ x, x ∈ J.space ↔ x ∈ K.space ∧ ∃ i ∈ F, f i x = 0)
    (hderiv : ∀ o ∈ K.space, ∀ b : ι → ℝ,
      ∃ e ∈ A.direction, ∀ i, f i o = 0 → (f i).linear e = b i)
    {s : Finset (Coord m)} (hs : s ∈ J.faces) (hsc : s.card < n) :
    ∃ (W : Submodule ℝ (Coord m)) (I : Finset ι)
      (g : ι → Coord m →ₗ[ℝ] ℝ) (R : Complex m),
      Module.finrank ℝ W = n - s.card ∧ R.faces.Finite ∧ IsRadialSection R.space ∧
      PLHomeomorphic (linkSpace J s) R.space ∧
      (∃ e ∈ W, ∀ i ∈ I, g i e = 1) ∧
      R.space ⊆ {x ∈ W | ∀ i ∈ I, 0 ≤ g i x} ∧
      ∀ y ∈ {x ∈ W | ∀ i ∈ I, 0 ≤ g i x}, y ≠ 0 →
        ∃ x ∈ R.space, ∃ r : ℝ, 0 < r ∧ r • x = y := by
  classical
  obtain ⟨o, a, ha, hpos⟩ := positiveBarycentric_exists (J.nonempty_of_mem_faces hs)
  have hoJ := J.convexHull_subset_space hs ha.mem_convexHull
  obtain ⟨hoK, hoM⟩ := (hJspace o).mp hoJ
  obtain ⟨hoA, hof⟩ := (hspace o).mp hoK
  let S := vectorSpan ℝ (s : Set (Coord m))
  have hsA : (s : Set (Coord m)) ⊆ A :=
    fun v hv => ((hspace v).mp (K.convexHull_subset_space (hJ hs) (subset_convexHull ℝ _ hv))).1
  have hSA : S ≤ A.direction := by
    change vectorSpan ℝ (s : Set (Coord m)) ≤ A.direction
    rw [← direction_affineSpan]
    exact AffineSubspace.direction_le (affineSpan_le.mpr hsA)
  obtain ⟨U, hSU⟩ := S.exists_isCompl
  let p := U.projection S hSU.symm
  have hpker : p.ker = S := Submodule.ker_projection _
  have hproj (x) : p (p x) = p x :=
    Submodule.projection_apply_of_mem_left _ (Submodule.projection_apply_mem _ _)
  have hpfix (x) : p x = x ↔ x ∈ U := Submodule.projection_eq_self_iff _ x
  let V := U ⊓ A.direction
  have hpd (x) : x - p x ∈ S := Submodule.sub_projection_mem _ _
  have hpV (x) (hx : x ∈ A.direction) : p x ∈ V := by
    refine ⟨Submodule.projection_apply_mem _ _, ?_⟩
    change p x ∈ A.direction
    have h := A.direction.sub_mem hx (hSA (hpd x))
    simpa only [sub_sub_cancel] using h
  have hSA' : S ⊔ V = A.direction := by
    apply le_antisymm (sup_le hSA inf_le_right)
    intro x hx
    exact Submodule.mem_sup.mpr ⟨x - p x, hpd x, p x, hpV x hx, sub_add_cancel _ _⟩
  have hSV : S ⊓ V = ⊥ := (hSU.disjoint.mono_right inf_le_left).eq_bot
  let d := n + 1 - s.card
  have hspos : 0 < s.card := card_pos.mpr (J.nonempty_of_mem_faces hs)
  have hS : Module.finrank ℝ S = s.card - 1 := by
    have h := (J.indep hs).finrank_vectorSpan (n := s.card - 1)
      (by rw [Fintype.card_coe]; omega)
    have he : Set.range ((↑) : s → Coord m) = (s : Set (Coord m)) := by simp
    rw [he] at h
    exact h
  have hV : Module.finrank ℝ V = d := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq S V
    rw [hSA', hSV, finrank_bot, add_zero, hA, hS] at h
    dsimp [d]
    omega
  let I : Finset ι := Finset.univ.filter (fun i => f i o = 0)
  have hI (i) : i ∈ I ↔ f i o = 0 := by simp [I]
  let g (i) := (f i).linear
  have hSzero (i) (hi : i ∈ I) : ∀ x ∈ S, g i x = 0 :=
    affineMap_linear_zero_on_faceSpan ha hpos (f i)
      (fun v hv => ((hspace v).mp (K.convexHull_subset_space (hJ hs)
        (subset_convexHull ℝ _ hv))).2 i) ((hI i).mp hi)
  have hprescribed (b : ι → ℝ) : ∃ e ∈ V, ∀ i ∈ I, g i e = b i := by
    obtain ⟨e, he, hef⟩ := hderiv o hoK b
    refine ⟨p e, hpV e he, fun i hi => ?_⟩
    have hz := hSzero i hi _ (hpd e)
    rw [map_sub, sub_eq_zero] at hz
    exact hz.symm.trans (hef i ((hI i).mp hi))
  let M := F ∩ I
  have hMI : M ⊆ I := Finset.inter_subset_right
  obtain ⟨j, hjF, hj0⟩ := hoM
  have hj : j ∈ M := Finset.mem_inter.mpr ⟨hjF, (hI j).mpr hj0⟩
  obtain ⟨e, heV, he⟩ := hprescribed (fun i => if i ∈ M then 1 else 0)
  have heM (i) (hi : i ∈ M) : g i e = 1 := (he i (hMI hi)).trans (if_pos hi)
  have heI (i) (hi : i ∈ I) (hm : i ∉ M) : g i e = 0 := (he i hi).trans (if_neg hm)
  obtain ⟨E, hE, hoE, hlocal⟩ := affine_cut_local_active f hof
  have hEq (x) (hx : x ∈ E) :
      (x - o ∈ V ∧ (∀ i ∈ I, 0 ≤ g i (x - o)) ∧ ∃ i ∈ M, g i (x - o) = 0) ↔
        x ∈ J.space ∧ p (x - o) = x - o := by
    have hmem : x - o ∈ A.direction ↔ x ∈ A := A.vsub_right_mem_direction_iff_mem hoA x
    have hf : (∀ i ∈ I, 0 ≤ g i (x - o)) ↔ ∀ i, 0 ≤ f i x := by
      simp only [hI]
      exact forall_congr' fun i => ((hlocal x hx).1 i).symm
    have hz : (∃ i ∈ M, g i (x - o) = 0) ↔ ∃ i ∈ F, f i x = 0 := by
      constructor
      · rintro ⟨i, hi, hi0⟩
        obtain ⟨hiF, hiI⟩ := Finset.mem_inter.mp hi
        exact ⟨i, hiF, ((hlocal x hx).2 i).mpr ⟨(hI i).mp hiI, hi0⟩⟩
      · rintro ⟨i, hi, hi0⟩
        obtain ⟨ha, hb⟩ := ((hlocal x hx).2 i).mp hi0
        exact ⟨i, Finset.mem_inter.mpr ⟨hi, (hI i).mpr ha⟩, hb⟩
    change (((x - o ∈ U) ∧ x - o ∈ A.direction) ∧ _) ↔ _
    rw [hJspace, hspace, hpfix, hmem, hf, hz]
    exact ⟨fun ⟨⟨h₁, h₂⟩, h₃, h₄⟩ => ⟨⟨⟨h₂, h₃⟩, h₄⟩, h₁⟩,
      fun ⟨⟨⟨h₂, h₃⟩, h₄⟩, h₁⟩ => ⟨⟨h₁, h₂⟩, h₃, h₄⟩⟩
  obtain ⟨R, hR, hRs, hPL, hRD, hRcov⟩ :=
    marked_face_link_convex_radial_model hfin hs ha hpos p hpker hproj hE hoE I M hMI g V
      hEq heV heM heI hj
  let W := V ⊓ (g j).ker
  let l := (g j).comp V.subtype
  have hl : l ≠ 0 := by
    intro h
    exact one_ne_zero ((heM j hj).symm.trans (LinearMap.congr_fun h ⟨e, heV⟩))
  have hW₀ : W.comap V.subtype = l.ker := by
    ext x
    exact ⟨fun h => h.2, fun h => ⟨x.property, h⟩⟩
  let Lw := Submodule.comap_equiv_self_of_inj_of_le
    (p := W) V.subtype_injective (show W ≤ LinearMap.range V.subtype from by
      rw [Submodule.range_subtype]; exact inf_le_left)
  have hW : Module.finrank ℝ W = n - s.card := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hl
    rw [← hW₀, Lw.finrank_eq, hV] at h
    dsimp [d] at h
    omega
  let N := I \ M
  have hN (i) : i ∈ N ↔ i ∈ I ∧ i ∉ M := Finset.mem_sdiff
  have hD : {y ∈ V | g j y = 0 ∧ ∀ i ∈ I, i ∉ M → 0 ≤ g i y} =
      {y ∈ W | ∀ i ∈ N, 0 ≤ g i y} := by
    ext y
    exact ⟨fun ⟨hy, hj', hf⟩ => ⟨⟨hy, hj'⟩, fun i hi => hf i ((hN i).mp hi).1 ((hN i).mp hi).2⟩,
      fun ⟨⟨hy, hj'⟩, hf⟩ => ⟨hy, hj', fun i hi hm => hf i ((hN i).mpr ⟨hi, hm⟩)⟩⟩
  obtain ⟨w, hw, hwg⟩ := hprescribed (fun i => if i ∈ N then 1 else 0)
  have hjN : j ∉ N := fun h => ((hN j).mp h).2 hj
  have hwW : w ∈ W := ⟨hw, (hwg j (hMI hj)).trans (if_neg hjN)⟩
  rw [hD] at hRD hRcov
  exact ⟨W, N, g, R, hW, hR, hRs, hPL,
    ⟨w, hwW, fun i hi => (hwg i ((hN i).mp hi).1).trans (if_pos hi)⟩, hRD, hRcov⟩

private theorem radialSection_encard_le_two_of_finrank_one {m : ℕ}
    {V : Submodule ℝ (Coord m)} (hV : Module.finrank ℝ V = 1)
    {D : Set (Coord m)} (hD : IsRadialSection D) (hDV : D ⊆ V) :
    D.encard ≤ 2 := by
  classical
  by_cases h : D.Nonempty
  · obtain ⟨x, hx⟩ := h
    have hx0 : x ≠ 0 := fun h => hD.1 (h ▸ hx)
    have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hV (hDV hx) hx0
    have hy (y) (hy : y ∈ D) : ∃ t : ℝ, t ≠ 0 ∧ t • x = y := by
      have h := hDV hy
      rw [hspan] at h
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp h
      exact ⟨t, fun h => hD.1 (by rw [h, zero_smul] at ht; exact ht.symm ▸ hy), ht⟩
    by_cases hneg : ∃ (z : Coord m), z ∈ D ∧ ∃ t : ℝ, t < 0 ∧ t • x = z
    · obtain ⟨z, hz, t, ht, htx⟩ := hneg
      have hsub : D ⊆ {x, z} := by
        intro y hyy
        obtain ⟨u, hu, hux⟩ := hy y hyy
        rcases lt_or_gt_of_ne hu with hn | hp
        · right
          exact (hD.2 z hz y hyy (u / t) (div_pos_of_neg_of_neg hn ht)
            (by rw [← htx, smul_smul, div_mul_cancel₀ _ ht.ne, hux])).symm
        · left
          exact (hD.2 x hx y hyy u hp hux).symm
      calc
        D.encard ≤ ({x, z} : Set (Coord m)).encard := encard_le_encard hsub
        _ ≤ ({z} : Set (Coord m)).encard + 1 := Set.encard_insert_le _ _
        _ = 2 := by rw [encard_singleton, one_add_one_eq_two]
    · have hsub : D ⊆ {x} := by
        intro y hyy
        obtain ⟨u, hu, hux⟩ := hy y hyy
        have hp : 0 < u := lt_of_le_of_ne (le_of_not_gt (fun h => hneg ⟨y, hyy, u, h, hux⟩)) hu.symm
        exact (hD.2 x hx y hyy u hp hux).symm
      exact (encard_le_encard hsub).trans (by simp)
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

open scoped Classical in
private theorem affineCut_marked_manifold {m n : ℕ} {ι : Type*} [Fintype ι]
    {K J : Complex m} (hfin : J.faces.Finite) (hJ : J ≤ K) (hn : 0 < n)
    (hpur : PureComplex (n - 1) J)
    (A : AffineSubspace ℝ (Coord m)) (hA : Module.finrank ℝ A.direction = n)
    (f : ι → Coord m →ᵃ[ℝ] ℝ) (F : Finset ι)
    (hspace : ∀ x, x ∈ K.space ↔ x ∈ A ∧ ∀ i, 0 ≤ f i x)
    (hJspace : ∀ x, x ∈ J.space ↔ x ∈ K.space ∧ ∃ i ∈ F, f i x = 0)
    (hderiv : ∀ o ∈ K.space, ∀ b : ι → ℝ,
      ∃ e ∈ A.direction, ∀ i, f i o = 0 → (f i).linear e = b i) :
    IsPLManifold (n - 1) J := by
  apply manifold_of_pure_and_lower_links hfin hpur
  · intro s hs hc
    obtain ⟨W, I, g, R, hW, hR, hRs, hPL, he, hRD, hRcov⟩ :=
      affineCut_marked_link_model hfin hJ A hA f F hspace hJspace hderiv hs (by omega)
    have hec := radialSection_encard_le_two_of_finrank_one
      (show Module.finrank ℝ W = 1 by omega) hRs (fun _ h => (hRD h).1)
    have hRL : R.space.Finite := encard_ne_top_iff.mp (ne_of_lt (hec.trans_lt (show (2 : ℕ∞) < ⊤ from ENat.natCast_lt_top 2)))
    have hLs : (linkSpace J s).Finite := by
      apply encard_ne_top_iff.mp
      rw [ridge_encard_eq (fun _ h => hpur.card_le h) hc]
      exact encard_ne_top_iff.mpr (hfin.subset (fun _ h => h.1))
    rw [← ridge_encard_eq (fun _ h => hpur.card_le h) hc, encard_plHomeomorphic hPL hLs hRL]
    exact hec
  · intro s hs hc
    obtain ⟨W, I, g, R, hW, hR, hRs, hPL, he, hRD, hRcov⟩ :=
      affineCut_marked_link_model hfin hJ A hA f F hspace hJspace hderiv hs (by omega)
    rcases linearCut_radial_standard (by omega : 2 ≤ n - s.card) I g W hW hR hRs he hRD hRcov with h | h
    · left
      refine ⟨hc.le, ?_⟩
      rw [show n - 1 + 1 - s.card = n - s.card by omega]
      exact plHomeomorphic_trans hPL h
    · right
      rw [show n - 1 + 2 - s.card = n - s.card + 1 by omega]
      exact plHomeomorphic_trans hPL h

private def HasMarkedCutModel {m : ℕ} (n : ℕ) (Q J : Complex m) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (A : AffineSubspace ℝ (Coord m))
    (f : ι → Coord m →ᵃ[ℝ] ℝ) (F : Finset ι),
    Module.finrank ℝ A.direction = n ∧
    (∀ x, x ∈ Q.space ↔ x ∈ A ∧ ∀ i, 0 ≤ f i x) ∧
    (∀ x, x ∈ J.space ↔ x ∈ Q.space ∧ ∃ i ∈ F, f i x = 0) ∧
    ∀ o ∈ Q.space, ∀ b : ι → ℝ,
      ∃ e ∈ A.direction, ∀ i, f i o = 0 → (f i).linear e = b i

open scoped Classical in
private theorem affine_cappedHull_links {m n : ℕ} {Q J : Complex m}
    (hfin : Q.faces.Finite) (hJ : J ≤ Q) (hn : 0 < n)
    {T M s : Finset (Coord m)} (hM : M ⊆ T) (hs : s ⊆ T)
    (hi : AffineIndependent ℝ ((↑) : T → Coord m)) (hc : T.card = n + 1)
    {q : Coord m → ℝ} {h : ℝ} (hh : 0 < h)
    (hq₀ : ∀ v ∈ s, q v = 0) (hq₁ : ∀ v ∈ T, v ∉ s → h < q v)
    (F G : Coord m →ᵃ[ℝ] Coord m)
    (hGF : Function.LeftInverse G F) (hFG : Function.RightInverse G F)
    (hQ : Q.space = F '' cappedHull T q h)
    (hJspace : J.space = ⋃ v ∈ M, F '' cappedHull (T.erase v) q h) :
    PureComplex (n - 1) J ∧
      (∀ t ∈ Q.faces, t.card < n →
        HasBallLink n Q t ∨ PLHomeomorphic (linkSpace Q t) (simplexBoundary (n + 2 - t.card))) ∧
      IsPLManifold (n - 1) J ∧ HasMarkedCutModel n Q J := by
  classical
  have hpure := affine_cappedHull_interface_pure hfin hJ hn hM hs hi hc
    (fun v hv => (hq₀ v hv).symm ▸ hh) hq₁ F G hGF hQ hJspace
  obtain ⟨A, f, hA, hspace, hderiv, hMark⟩ :=
    affine_cappedHull_cut_model hs hi hc hh hq₀ hq₁ F G hGF hFG hQ
  let I : Finset (Option T) := (Finset.univ.filter (fun v : T => v.val ∈ M)).map
    ⟨some, fun _ _ h => Option.some.inj h⟩
  have hJs (x) : x ∈ J.space ↔ x ∈ Q.space ∧ ∃ i ∈ I, f i x = 0 := by
    rw [hJspace, hMark M hM]
    refine and_congr_right (fun _ => ⟨?_, ?_⟩)
    · rintro ⟨i, hi, hz⟩
      exact ⟨some i, mem_map.mpr ⟨i, mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩, hz⟩
    · rintro ⟨i, hI, hz⟩
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hI
      exact ⟨v, (mem_filter.mp hv).2, hz⟩
  exact ⟨hpure, fun _ ht hc' => affineCut_low_links hfin A hA f hspace hderiv ht hc',
    affineCut_marked_manifold (hfin.subset hJ) hJ hn hpure A hA f I hspace hJs hderiv,
    ⟨Option T, inferInstance, A, f, I, hA, hspace, hJs, hderiv⟩⟩

private def radialCone {m : ℕ} (S : Set (Coord m)) :
    Set (Coord m) :=
  {z | z = 0 ∨ ∃ x ∈ S, ∃ r : ℝ, 0 < r ∧ r • x = z}

private theorem radial_representation_unique {m : ℕ}
    {S : Set (Coord m)} (hS : IsRadialSection S)
    {x y : Coord m} (hx : x ∈ S) (hy : y ∈ S)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (he : a • x = b • y) :
    a = b ∧ x = y := by
  have hxy : (a / b) • x = y := by
    rw [div_eq_inv_mul, ← smul_smul, he, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
  have h := hS.2 x hx y hy (a / b) (div_pos ha hb) hxy
  have hx0 : x ≠ 0 := fun e => hS.1 (e ▸ hx)
  have hab : (a - b) • x = 0 := by rw [sub_smul, he, ← h, sub_self]
  exact ⟨sub_eq_zero.mp ((smul_eq_zero.mp hab).resolve_right hx0), h⟩

private theorem affineComplexMap_radialLift {m p : ℕ} {K : Complex m}
    {N : Complex p} (hK : IsRadialSection K.space)
    {f : Coord m → Coord p}
    (hf : AffineComplexMap K N f) :
    ∃ F : Coord m → Coord p,
      F 0 = 0 ∧
      (∀ x ∈ K.space, ∀ (r : ℝ), 0 < r → F (r • x) = r • f x) ∧
      ∀ t ∈ K.faces, ∃ L : Coord m →ₗ[ℝ] Coord p,
        EqOn F L (radialCone (convexHull ℝ (t : Set (Coord m)))) := by
  classical
  let Rep (z : Coord m) :=
    ∃ x ∈ K.space, ∃ r : ℝ, 0 < r ∧ r • x = z
  let F (z : Coord m) : Coord p :=
    if h : Rep z then h.choose_spec.2.choose • f h.choose else 0
  have h0 : F 0 = 0 := by
    refine dif_neg ?_
    rintro ⟨x, hx, r, hr, he⟩
    exact smul_ne_zero hr.ne' (fun h => hK.1 (h ▸ hx)) he
  have hF (x) (hx : x ∈ K.space) (r : ℝ) (hr : 0 < r) :
      F (r • x) = r • f x := by
    have h : Rep (r • x) := ⟨x, hx, r, hr, rfl⟩
    have he := radial_representation_unique hK hx h.choose_spec.1 hr
      h.choose_spec.2.choose_spec.1 h.choose_spec.2.choose_spec.2.symm
    change (if h' : Rep (r • x) then h'.choose_spec.2.choose • f h'.choose else 0) = _
    rw [dif_pos h]
    exact congrArg₂ (· • ·) he.1.symm (congrArg f he.2.symm)
  refine ⟨F, h0, hF, fun t ht => ?_⟩
  let v : t → Coord m := (↑)
  let V := Submodule.span ℝ (Set.range v)
  obtain ⟨W, hVW⟩ := V.exists_isCompl
  let q : Coord m →ₗ[ℝ] V :=
    (V.projection W hVW).codRestrict V (V.projection_apply_mem hVW)
  let a := radial_simplex_linearIndependent hK ht
  let L : Coord m →ₗ[ℝ] Coord p :=
    (Finsupp.linearCombination ℝ (f ∘ v)).comp (a.repr.comp q)
  have hL (i : t) : L (v i) = f (v i) := by
    have hi : v i ∈ V := Submodule.subset_span (mem_range_self _)
    have hq : (q (v i) : Coord m) = v i := V.projection_apply_of_mem_left hVW hi
    change Finsupp.linearCombination ℝ (f ∘ v) (a.repr (q (v i))) = _
    rw [a.repr_eq_single i _ hq, Finsupp.linearCombination_single, one_smul]
    rfl
  have hHull (x) (hx : x ∈ convexHull ℝ (t : Set (Coord m))) :
      L x = f x := by
    obtain ⟨A, hA⟩ := hf.affineOn t ht
    rw [hA hx]
    have hE : EqOn L.toAffineMap A (t : Set (Coord m)) := by
      intro y hy
      exact (hL ⟨y, hy⟩).trans (hA (subset_convexHull ℝ _ hy))
    exact (AffineMap.eqOn_affineSpan hE) (convexHull_subset_affineSpan _ hx)
  refine ⟨L, fun z hz => ?_⟩
  rcases hz with rfl | ⟨x, hx, r, hr, rfl⟩
  · rw [h0, map_zero]
  · rw [hF x (K.convexHull_subset_space ht hx) r hr, map_smul, hHull x hx]

private theorem radialLift_bijOn {m p : ℕ} {S : Set (Coord m)}
    {T : Set (Coord p)}
    (hT : IsRadialSection T)
    {f : Coord m → Coord p} (hf : BijOn f S T)
    {F : Coord m → Coord p} (h0 : F 0 = 0)
    (hF : ∀ x ∈ S, ∀ (r : ℝ), 0 < r → F (r • x) = r • f x) :
    BijOn F (radialCone S) (radialCone T) := by
  have hne (x) (hx : x ∈ S) {r : ℝ} (hr : 0 < r) : r • f x ≠ 0 :=
    smul_ne_zero hr.ne' (fun h => hT.1 (h ▸ hf.mapsTo hx))
  refine ⟨?_, ?_, ?_⟩
  · rintro _ (rfl | ⟨x, hx, r, hr, rfl⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨f x, hf.mapsTo hx, r, hr, (hF x hx r hr).symm⟩
  · rintro _ (rfl | ⟨x, hx, r, hr, rfl⟩) _ (rfl | ⟨y, hy, s, hs, rfl⟩) he
    · rfl
    · rw [h0, hF y hy s hs] at he
      exact False.elim (hne y hy hs he.symm)
    · rw [hF x hx r hr, h0] at he
      exact False.elim (hne x hx hr he)
    · rw [hF x hx r hr, hF y hy s hs] at he
      obtain ⟨rfl, hxy⟩ := radial_representation_unique hT (hf.mapsTo hx) (hf.mapsTo hy) hr hs he
      rw [hf.injOn hx hy hxy]
  · rintro _ (rfl | ⟨y, hy, r, hr, rfl⟩)
    · exact ⟨0, Or.inl rfl, h0⟩
    · obtain ⟨x, hx, hxy⟩ := hf.surjOn hy
      exact ⟨r • x, Or.inr ⟨x, hx, r, hr, rfl⟩, (hF x hx r hr).trans (by rw [hxy])⟩

private theorem projectedLink_hullEmbedding {m : ℕ} {L : Complex m}
    {s : Finset (Coord m)} {o : Coord m}
    {a : Coord m → ℝ}
    (ha : Barycentric s o a) (hpos : ∀ v ∈ s, 0 < a v)
    (p : Coord m →ₗ[ℝ] Coord m)
    (hp : p.ker = vectorSpan ℝ (s : Set (Coord m)))
    {K : Complex m} (hKL : K ≤ L) :
    let g := p.toAffineMap.comp (AffineMap.id ℝ _ - AffineMap.const ℝ _ o)
    ∃ e : HullEmbedding (linkComplex K s) g, IsRadialSection e.imageComplex.space := by
  classical
  intro g
  have hg (x : Coord m) : g x = p (x - o) := rfl
  have hl : linkComplex K s ≤ linkComplex L s := fun _ ht =>
    ⟨hKL ht.1, ht.2.1, hKL ht.2.2⟩
  have hray (x) (hx : x ∈ (linkComplex K s).space) (y) (hy : y ∈ (linkComplex K s).space)
      (r : ℝ) (hr : 0 < r) (he : r • g x = g y) : r = 1 ∧ x = y := by
    have hs : (linkComplex K s).space ⊆ linkSpace L s :=
      by
        intro x hx
        obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
        exact mem_space_iff.mpr ⟨t, hl ht, hxt⟩
    exact face_link_projected_ray_unique ha hpos p hp (hs hx) (hs hy) hr (by simpa only [hg] using he)
  let e : HullEmbedding (linkComplex K s) g :=
    ⟨fun x hx y hy he => (hray x hx y hy 1 zero_lt_one (by simpa using he)).2,
      fun _ _ => by rw [coe_image]; exact g.image_convexHull _⟩
  refine ⟨e, ?_⟩
  rw [HullEmbedding.imageComplex_space]
  constructor
  · rintro ⟨x, hx, hx0⟩
    have he : (2 : ℝ) • g x = g x := by rw [hx0, smul_zero]
    have h := (hray x hx x hx 2 (by norm_num) he).1
    norm_num at h
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ r hr he
    exact congrArg g (hray x hx y hy r hr he).2

private theorem projectedLink_cones_inter {m : ℕ} {L P Q : Complex m}
    (hP : P ≤ L) (hQ : Q ≤ L)
    {s : Finset (Coord m)}
    {g : Coord m → Coord m}
    (hg : InjOn g (linkSpace L s))
    (hRad : IsRadialSection (g '' linkSpace L s)) :
    radialCone (g '' linkSpace (P ⊓ Q) s) =
      radialCone (g '' linkSpace P s) ∩ radialCone (g '' linkSpace Q s) := by
  have hle {K : Complex m} (h : K ≤ L) : linkSpace K s ⊆ linkSpace L s := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp
      (show x ∈ (linkComplex K s).space from hx)
    show x ∈ (linkComplex L s).space
    exact mem_space_iff.mpr ⟨t, ⟨h ht.1, ht.2.1, h ht.2.2⟩, hxt⟩
  have he : linkSpace (P ⊓ Q) s = linkSpace P s ∩ linkSpace Q s := by
    have hKP : linkComplex P s ≤ linkComplex L s := fun _ ht => ⟨hP ht.1, ht.2.1, hP ht.2.2⟩
    have hKQ : linkComplex Q s ≤ linkComplex L s := fun _ ht => ⟨hQ ht.1, ht.2.1, hQ ht.2.2⟩
    have hK : linkComplex (P ⊓ Q) s = linkComplex P s ⊓ linkComplex Q s := by
      apply SimplicialComplex.ext
      ext t
      exact ⟨fun h => ⟨⟨h.1.1, h.2.1, h.2.2.1⟩, ⟨h.1.2, h.2.1, h.2.2.2⟩⟩,
        fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2.1, ⟨h.1.2.2, h.2.2.2⟩⟩⟩
    simp only [← space_linkComplex]
    rw [hK, space_inf_eq hKP hKQ]
  rw [he, hg.image_inter (hle hP) (hle hQ)]
  ext z
  constructor
  · rintro (rfl | ⟨x, hx, r, hr, rfl⟩)
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inr ⟨x, hx.1, r, hr, rfl⟩, Or.inr ⟨x, hx.2, r, hr, rfl⟩⟩
  · rintro ⟨(h | ⟨x, hx, r, hr, hrz⟩), (h' | ⟨y, hy, t, ht, htz⟩)⟩
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inl h'
    · have h := radial_representation_unique hRad (image_mono (hle hP) hx)
        (image_mono (hle hQ) hy) hr ht (hrz.trans htz.symm)
      exact Or.inr ⟨x, ⟨hx, h.2.symm ▸ hy⟩, r, hr, hrz⟩

private theorem projectedLink_cone_eq_local {m : ℕ} {K : Complex m}
    (hK : K.faces.Finite) {s : Finset (Coord m)} (hs : s ∈ K.faces)
    {o : Coord m} {a : Coord m → ℝ}
    (ha : Barycentric s o a) (hpos : ∀ v ∈ s, 0 < a v)
    (p : Coord m →ₗ[ℝ] Coord m)
    (hp : p.ker = vectorSpan ℝ (s : Set (Coord m)))
    (hproj : ∀ d, p (p d) = p d)
    {E B : Set (Coord m)} (hE : IsOpen E) (ho : o ∈ E)
    (hEq : ∀ x ∈ E, x - o ∈ B ↔ x ∈ K.space ∧ p (x - o) = x - o)
    (hB : ∀ (r : ℝ), 0 < r → ∀ x : Coord m, r • x ∈ B ↔ x ∈ B) :
    radialCone ((fun x => p (x - o)) '' linkSpace K s) = B := by
  have htpos : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, 0 < t := self_mem_nhdsWithin
  have hzero : 0 ∈ B := by
    have hx := (hEq o ho).mpr ⟨K.convexHull_subset_space hs ha.mem_convexHull, by simp⟩
    simpa using hx
  ext y
  constructor
  · rintro (rfl | ⟨_, ⟨x, hx, rfl⟩, r, hr, rfl⟩)
    · exact hzero
    · let d := p (x - o)
      have hnear := (eventually_add_smul_mem hE ho d).filter_mono
        (show 𝓝[Set.Ioi 0] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
      have hKnear := eventually_mem_face_normal_slice ha hpos p hp hproj hx
      obtain ⟨t, ⟨htE, htK⟩, ht0⟩ := ((hnear.and hKnear).and htpos).exists
      have htz : p ((o + t • d) - o) = (o + t • d) - o := by
        rw [add_sub_cancel_left, map_smul, show p d = d from hproj _]
      have htd := (hEq _ htE).mpr ⟨htK, htz⟩
      rw [add_sub_cancel_left] at htd
      exact (hB _ hr _).mpr ((hB _ ht0 _).mp htd)
  · intro hy
    by_cases hy0 : y = 0
    · exact Or.inl hy0
    obtain ⟨U, hU, hoU, hstarK⟩ := exists_open_face_star hK hs ha hpos
    have hnear := (eventually_add_smul_mem (hE.inter hU) ⟨ho, hoU⟩ y).filter_mono
      (show 𝓝[Set.Ioi 0] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    obtain ⟨t, ⟨htE, htU⟩, ht0⟩ := (hnear.and htpos).exists
    let z := o + t • y
    have hz : z - o = t • y := add_sub_cancel_left _ _
    obtain ⟨hzK, hzproj⟩ := (hEq z htE).mp (hz.symm ▸ (hB t ht0 y).mpr hy)
    obtain ⟨u, hu, hzu⟩ := mem_space_iff.mp hzK
    obtain ⟨w, hw⟩ := barycentric_exists hzu
    have hznon : p (z - o) ≠ 0 := by
      rw [hzproj, hz]
      exact smul_ne_zero ht0.ne' hy0
    obtain ⟨x, hx, r, hr, hrx⟩ :=
      projected_face_link_direction ha hu (hstarK u hu z htU hzu) hw p hp hznon
    refine Or.inr ⟨p (x - o), ⟨x, hx, rfl⟩, t⁻¹ * r, mul_pos (inv_pos.mpr ht0) hr, ?_⟩
    rw [← smul_smul, hrx, hzproj, hz, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]

open scoped Classical in
private theorem finrank_inf_ker_of_level_one {m : ℕ}
    {V : Submodule ℝ (Coord m)} (l : Coord m →ₗ[ℝ] ℝ)
    {e : Coord m} (he : e ∈ V) (he' : l e = 1) :
    Module.finrank ℝ (V ⊓ l.ker : Submodule ℝ _) + 1 = Module.finrank ℝ V := by
  let W := V ⊓ l.ker
  let l' := l.comp V.subtype
  have hl : l' ≠ 0 := by
    intro h
    exact one_ne_zero (he'.symm.trans (LinearMap.congr_fun h ⟨e, he⟩))
  have hW : W.comap V.subtype = l'.ker := by
    ext x
    exact ⟨fun h => h.2, fun h => ⟨x.property, h⟩⟩
  let eW := Submodule.comap_equiv_self_of_inj_of_le
    (p := W) V.subtype_injective (show W ≤ LinearMap.range V.subtype from by
      rw [Submodule.range_subtype]; exact inf_le_left)
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hl
  rwa [← hW, eW.finrank_eq] at h

private theorem affineCut_projected_marked_pair {m n : ℕ} {ι : Type*} [Fintype ι]
    {Q J : Complex m} (hfin : Q.faces.Finite) (hJ : J ≤ Q)
    (A : AffineSubspace ℝ (Coord m)) (hdim : Module.finrank ℝ A.direction = n)
    (f : ι → Coord m →ᵃ[ℝ] ℝ) (F : Finset ι)
    (hspace : ∀ x, x ∈ Q.space ↔ x ∈ A ∧ ∀ i, 0 ≤ f i x)
    (hJspace : ∀ x, x ∈ J.space ↔ x ∈ Q.space ∧ ∃ i ∈ F, f i x = 0)
    (hderiv : ∀ o ∈ Q.space, ∀ b : ι → ℝ,
      ∃ e ∈ A.direction, ∀ i, f i o = 0 → (f i).linear e = b i)
    {s : Finset (Coord m)} (hs : s ∈ J.faces) :
    ∃ (o : Coord m) (a : Coord m → ℝ)
      (p : Coord m →ₗ[ℝ] Coord m)
      (V : Submodule ℝ (Coord m)) (I M : Finset ι),
      Barycentric s o a ∧ (∀ w ∈ s, 0 < a w) ∧
      p.ker = vectorSpan ℝ (s : Set (Coord m)) ∧
      Module.finrank ℝ V = n + 1 - s.card ∧ M ⊆ I ∧ M.Nonempty ∧
      (∀ b : ι → ℝ, ∃ e ∈ V, ∀ i ∈ I, (f i).linear e = b i) ∧
      radialCone ((fun x => p (x - o)) '' linkSpace Q s) =
        {x ∈ V | ∀ i ∈ I, 0 ≤ (f i).linear x} ∧
      radialCone ((fun x => p (x - o)) '' linkSpace J s) =
        {x ∈ V | (∀ i ∈ I, 0 ≤ (f i).linear x) ∧ ∃ i ∈ M, (f i).linear x = 0} := by
  classical
  obtain ⟨o, a, ha, hpos⟩ := positiveBarycentric_exists (J.nonempty_of_mem_faces hs)
  have hoJ := J.convexHull_subset_space hs ha.mem_convexHull
  obtain ⟨hoK, hoM⟩ := (hJspace o).mp hoJ
  obtain ⟨hoA, hof⟩ := (hspace o).mp hoK
  let S := vectorSpan ℝ (s : Set (Coord m))
  have hsA : (s : Set (Coord m)) ⊆ A :=
    fun v hv => ((hspace v).mp (Q.convexHull_subset_space (hJ hs) (subset_convexHull ℝ _ hv))).1
  have hSA : S ≤ A.direction := by
    change vectorSpan ℝ (s : Set (Coord m)) ≤ A.direction
    rw [← direction_affineSpan]
    exact AffineSubspace.direction_le (affineSpan_le.mpr hsA)
  obtain ⟨U, hSU⟩ := S.exists_isCompl
  let p := U.projection S hSU.symm
  have hpker : p.ker = S := Submodule.ker_projection _
  have hproj (x) : p (p x) = p x :=
    Submodule.projection_apply_of_mem_left _ (Submodule.projection_apply_mem _ _)
  have hpfix (x) : p x = x ↔ x ∈ U := Submodule.projection_eq_self_iff _ x
  let V := U ⊓ A.direction
  have hpd (x) : x - p x ∈ S := Submodule.sub_projection_mem _ _
  have hpV (x) (hx : x ∈ A.direction) : p x ∈ V := by
    refine ⟨Submodule.projection_apply_mem _ _, ?_⟩
    change p x ∈ A.direction
    have h := A.direction.sub_mem hx (hSA (hpd x))
    simpa only [sub_sub_cancel] using h
  have hSA' : S ⊔ V = A.direction := by
    apply le_antisymm (sup_le hSA inf_le_right)
    intro x hx
    exact Submodule.mem_sup.mpr ⟨x - p x, hpd x, p x, hpV x hx, sub_add_cancel _ _⟩
  have hSV : S ⊓ V = ⊥ := (hSU.disjoint.mono_right inf_le_left).eq_bot
  let d := n + 1 - s.card
  have hspos : 0 < s.card := card_pos.mpr (J.nonempty_of_mem_faces hs)
  have hS : Module.finrank ℝ S = s.card - 1 := by
    have h := (J.indep hs).finrank_vectorSpan (n := s.card - 1)
      (by rw [Fintype.card_coe]; omega)
    have he : Set.range ((↑) : s → Coord m) = (s : Set (Coord m)) := by simp
    rw [he] at h
    exact h
  have hV : Module.finrank ℝ V = d := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq S V
    rw [hSA', hSV, finrank_bot, add_zero, hdim, hS] at h
    dsimp [d]
    omega
  let I : Finset ι := Finset.univ.filter (fun i => f i o = 0)
  have hI (i) : i ∈ I ↔ f i o = 0 := by simp [I]
  let g (i) := (f i).linear
  have hSzero (i) (hi : i ∈ I) : ∀ x ∈ S, g i x = 0 :=
    affineMap_linear_zero_on_faceSpan ha hpos (f i)
      (fun v hv => ((hspace v).mp (Q.convexHull_subset_space (hJ hs)
        (subset_convexHull ℝ _ hv))).2 i) ((hI i).mp hi)
  have hprescribed (b : ι → ℝ) : ∃ e ∈ V, ∀ i ∈ I, g i e = b i := by
    obtain ⟨e, he, hef⟩ := hderiv o hoK b
    refine ⟨p e, hpV e he, fun i hi => ?_⟩
    have hz := hSzero i hi _ (hpd e)
    rw [map_sub, sub_eq_zero] at hz
    exact hz.symm.trans (hef i ((hI i).mp hi))
  let M := F ∩ I
  have hMI : M ⊆ I := Finset.inter_subset_right
  obtain ⟨j, hjF, hj0⟩ := hoM
  have hj : j ∈ M := Finset.mem_inter.mpr ⟨hjF, (hI j).mpr hj0⟩
  obtain ⟨E, hE, hoE, hlocal⟩ := affine_cut_local_active f hof
  have hEq (x) (hx : x ∈ E) :
      (x - o ∈ V ∧ (∀ i ∈ I, 0 ≤ g i (x - o)) ∧ ∃ i ∈ M, g i (x - o) = 0) ↔
        x ∈ J.space ∧ p (x - o) = x - o := by
    have hmem : x - o ∈ A.direction ↔ x ∈ A := A.vsub_right_mem_direction_iff_mem hoA x
    have hf : (∀ i ∈ I, 0 ≤ g i (x - o)) ↔ ∀ i, 0 ≤ f i x := by
      simp only [hI]
      exact forall_congr' fun i => ((hlocal x hx).1 i).symm
    have hz : (∃ i ∈ M, g i (x - o) = 0) ↔ ∃ i ∈ F, f i x = 0 := by
      constructor
      · rintro ⟨i, hi, hi0⟩
        obtain ⟨hiF, hiI⟩ := Finset.mem_inter.mp hi
        exact ⟨i, hiF, ((hlocal x hx).2 i).mpr ⟨(hI i).mp hiI, hi0⟩⟩
      · rintro ⟨i, hi, hi0⟩
        obtain ⟨ha, hb⟩ := ((hlocal x hx).2 i).mp hi0
        exact ⟨i, Finset.mem_inter.mpr ⟨hi, (hI i).mpr ha⟩, hb⟩
    change (((x - o ∈ U) ∧ x - o ∈ A.direction) ∧ _) ↔ _
    rw [hJspace, hspace, hpfix, hmem, hf, hz]
    exact ⟨fun ⟨⟨h₁, h₂⟩, h₃, h₄⟩ => ⟨⟨⟨h₂, h₃⟩, h₄⟩, h₁⟩,
      fun ⟨⟨⟨h₂, h₃⟩, h₄⟩, h₁⟩ => ⟨⟨h₁, h₂⟩, h₃, h₄⟩⟩
  let C : Set (Coord m) := {x ∈ V | ∀ i ∈ I, 0 ≤ g i x}
  have hEqQ (x) (hx : x ∈ E) :
      x - o ∈ C ↔ x ∈ Q.space ∧ p (x - o) = x - o := by
    have hmem : x - o ∈ A.direction ↔ x ∈ A := A.vsub_right_mem_direction_iff_mem hoA x
    have hf : (∀ i ∈ I, 0 ≤ g i (x - o)) ↔ ∀ i, 0 ≤ f i x := by
      simp only [hI]
      exact forall_congr' fun i => ((hlocal x hx).1 i).symm
    change (((x - o ∈ U) ∧ x - o ∈ A.direction) ∧ _) ↔ _
    rw [hspace, hpfix, hmem, hf]
    exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨⟨h₂, h₃⟩, h₁⟩, fun ⟨⟨h₂, h₃⟩, h₁⟩ => ⟨⟨h₁, h₂⟩, h₃⟩⟩
  have hC (r : ℝ) (hr : 0 < r) (x : Coord m) : r • x ∈ C ↔ x ∈ C := by
    have hv : r • x ∈ V ↔ x ∈ V := by
      refine ⟨fun h => ?_, fun h => V.smul_mem _ h⟩
      simpa only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using V.smul_mem r⁻¹ h
    change (_ ∈ V ∧ _) ↔ (_ ∈ V ∧ _)
    simp only [hv, map_smul, smul_eq_mul, mul_nonneg_iff_of_pos_left hr]
  exact ⟨o, a, p, V, I, M, ha, hpos, hpker, hV, hMI, ⟨j, hj⟩, hprescribed,
    projectedLink_cone_eq_local hfin (hJ hs) ha hpos p hpker hproj hE hoE hEqQ hC,
    projectedLink_cone_eq_local (hfin.subset hJ) hs ha hpos p hpker hproj hE hoE hEq
      (fun _ hr x => markedLinearCone_smul_mem_iff I M g V hr x)⟩

private theorem affineCutMap_triangulation {m p : ℕ} {K : Complex m}
    (hK : K.faces.Finite) {ι : Type*} [Finite ι] (A : ι → Set (Coord m))
    (hA : ∀ i, IsAffineCutRegion (A i)) (hcov : K.space ⊆ ⋃ i, A i)
    (f : Coord m → Coord p) (hf : InjOn f K.space)
    (hlin : ∀ i, ∃ g : Coord m →ᵃ[ℝ] Coord p,
      EqOn f g (K.space ∩ A i)) :
    ∃ N : Complex p, N.faces.Finite ∧ N.space = f '' K.space ∧
      PLHomeomorphic K.space N.space := by
  classical
  obtain ⟨L, hL, _, hregions⟩ := simultaneously_triangulate_cutRegions hK A hA
  have hHull (t) (ht : t ∈ L.faces) :
      f '' convexHull ℝ (t : Set (Coord m)) =
        convexHull ℝ ((t.image f : Finset _) : Set (Coord p)) := by
    obtain ⟨x, w, hw, hpos⟩ := positiveBarycentric_exists (L.nonempty_of_mem_faces ht)
    have hx : x ∈ K.space := hL.2.1 ▸ L.convexHull_subset_space ht hw.mem_convexHull
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
    have hxi : x ∈ (regionComplex L (A i)).space := by
      rw [hregions i]
      exact ⟨hx, hi⟩
    obtain ⟨u, hu, hxu⟩ := mem_space_iff.mp hxi
    have hsub := subset_of_mem_convexHull_positive ht hu.1 hw hpos hxu
    obtain ⟨g, hg⟩ := hlin i
    have he : EqOn f g (convexHull ℝ (t : Set (Coord m))) := by
      intro y hy
      exact hg ⟨hL.2.1 ▸ L.convexHull_subset_space ht hy,
        hu.2 (convexHull_mono (coe_subset.mpr hsub) hy)⟩
    rw [coe_image, image_hull_eq_of_eqOn_affine he]
  let e : HullEmbedding L f := ⟨hL.2.1.symm ▸ hf, hHull⟩
  have he : e.imageComplex.space = f '' K.space := e.imageComplex_space.trans (by rw [hL.2.1])
  refine ⟨e.imageComplex, ?_, he, ?_⟩
  · rw [e.imageComplex_faces]
    exact hL.1.image _
  · rw [he, ← hL.2.1]
    exact e.plHomeomorphic hL.1

private theorem radialCone_mapped_sections {m p : ℕ} {K : Complex m} {N : Complex p}
    (hK : K.faces.Finite) (hN : N.faces.Finite)
    (hKs : IsRadialSection K.space) (hNs : IsRadialSection N.space)
    {ι : Type*} [Finite ι] (A : ι → Set (Coord m))
    (hA : ∀ i, IsAffineCutRegion (A i)) (hcov : K.space ⊆ ⋃ i, A i)
    (f : Coord m → Coord p) (hf : f 0 = 0)
    (hfc : ∀ x ∈ K.space, ∀ r : ℝ, 0 < r → f (r • x) = r • f x)
    (hbij : BijOn f (radialCone K.space) (radialCone N.space))
    (hlin : ∀ i, ∃ g : Coord m →ᵃ[ℝ] Coord p,
      EqOn f g (K.space ∩ A i)) :
    PLHomeomorphic K.space N.space := by
  have hmem (x) (hx : x ∈ K.space) : x ∈ radialCone K.space :=
    Or.inr ⟨x, hx, 1, zero_lt_one, one_smul _ _⟩
  have hinj : InjOn f K.space := fun x hx y hy => hbij.injOn (hmem x hx) (hmem y hy)
  obtain ⟨R, hR, hRs, hPR⟩ := affineCutMap_triangulation hK A hA hcov f hinj hlin
  have h0 (x) (hx : x ∈ K.space) : f x ≠ 0 := by
    intro h
    exact hKs.1 ((hbij.injOn (hmem x hx) (Or.inl rfl) (h.trans hf.symm)) ▸ hx)
  have hRad : IsRadialSection R.space := by
    rw [hRs]
    constructor
    · rintro ⟨x, hx, he⟩
      exact h0 x hx he
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ r hr he
      rw [← hfc x hx r hr] at he
      have hxy := hbij.injOn (Or.inr ⟨x, hx, r, hr, rfl⟩) (hmem y hy) he
      exact congrArg f (hKs.2 x hx y hy r hr hxy)
  have hRD : R.space ⊆ radialCone N.space := by
    rw [hRs]
    rintro _ ⟨x, hx, rfl⟩
    exact hbij.mapsTo (hmem x hx)
  have hRcov (y) (hy : y ∈ radialCone N.space) (hy0 : y ≠ 0) :
      ∃ x ∈ R.space, ∃ r : ℝ, 0 < r ∧ r • x = y := by
    obtain ⟨x, (hx | ⟨z, hz, r, hr, rfl⟩), hxy⟩ := hbij.surjOn hy
    · exact (hy0 (hxy.symm.trans (hx ▸ hf))).elim
    · exact ⟨f z, hRs.symm ▸ mem_image_of_mem f hz, r, hr, (hfc z hz r hr).symm.trans hxy⟩
  exact plHomeomorphic_trans hPR
    (plHomeomorphic_radial_sections hR hN hRad hNs hRD
      (fun x hx => Or.inr ⟨x, hx, 1, zero_lt_one, one_smul _ _⟩)
      hRcov (fun y hy hy0 => hy.resolve_left hy0))

open scoped Classical in
private theorem markedLinearCone_tent {m : ℕ} {ι : Type*}
    (I M : Finset ι) (hMI : M ⊆ I) {j : ι} (hj : j ∈ M)
    (f : ι → Coord m →ₗ[ℝ] ℝ)
    (V : Submodule ℝ (Coord m))
    {e v : Coord m} (heV : e ∈ V) (hvV : v ∈ V)
    (heM : ∀ i ∈ M, f i e = 1) (heI : ∀ i ∈ I, i ∉ M → f i e = 0)
    (hvM : ∀ i ∈ M, f i v = 0) (hvI : ∀ i ∈ I, i ∉ M → f i v = 1) :
    let C := {x ∈ V | ∀ i ∈ I, 0 ≤ f i x}
    let J := {x ∈ C | ∃ i ∈ M, f i x = 0}
    let W := V ⊓ (f j).ker
    let B := {y ∈ W | ∀ i ∈ I, i ∉ M → 0 ≤ f i y}
    let T := {z : Coord m × ℝ | z.1 ∈ W ∧
      0 ≤ z.2 ∧ ∀ i ∈ I, i ∉ M → z.2 ≤ f i z.1}
    ∃ (g : Coord m → Coord m × ℝ)
      (b : Coord m → Coord m),
      Function.Injective g ∧ g '' C = T ∧ g '' J = {z : Coord m × ℝ | z.1 ∈ B ∧ z.2 = 0} ∧
      (∀ (r : ℝ), 0 < r → ∀ x : Coord m, g (r • x) = r • g x) ∧
      (∀ y ∈ B, g (b y) = (y, 0)) ∧
      (∀ (r : ℝ), 0 < r → ∀ y, b (r • y) = r • b y) ∧
      (∀ i ∈ M, ∃ U : Coord m →ₗ[ℝ] Coord m,
        EqOn b U {x | ∀ k ∈ M, f i x ≤ f k x}) ∧
      ∀ i ∈ M, ∃ L : Coord m →ₗ[ℝ] Coord m × ℝ,
        EqOn g L {x | ∀ k ∈ M, f i x ≤ f k x} := by
  classical
  let W := V ⊓ (f j).ker
  let C := {x ∈ V | ∀ i ∈ I, 0 ≤ f i x}
  let J := {x ∈ C | ∃ i ∈ M, f i x = 0}
  let B := {y ∈ W | ∀ i ∈ I, i ∉ M → 0 ≤ f i y}
  let T := {z : Coord m × ℝ | z.1 ∈ W ∧
      0 ≤ z.2 ∧ ∀ i ∈ I, i ∉ M → z.2 ≤ f i z.1}
  have hex (x : Coord m) := M.exists_min_image (fun i => f i x) ⟨j, hj⟩
  let idx (x : Coord m) := (hex x).choose
  let μ (x : Coord m) := f (idx x) x
  have hidx (x) : idx x ∈ M := (hex x).choose_spec.1
  have hmin (x) (i) (hi : i ∈ M) : μ x ≤ f i x := (hex x).choose_spec.2 i hi
  have hval (x) {i} (hi : i ∈ M) (h : ∀ k ∈ M, f i x ≤ f k x) : μ x = f i x :=
    le_antisymm (hmin x i hi) (h _ (hidx x))
  have hshift (x : Coord m) (t : ℝ) (i) (hi : i ∈ M) :
      f i (x + t • e) = f i x + t := by simp [heM i hi]
  have hμshift (x : Coord m) (t : ℝ) : μ (x + t • e) = μ x + t := by
    rw [hval _ (hidx x) (fun k hk => by
      rw [hshift x t _ (hidx x), hshift x t k hk]
      simpa only [add_comm t] using add_le_add_right (hmin x k hk) t), hshift x t _ (hidx x)]
  have hμscale (r : ℝ) (hr : 0 < r) (x : Coord m) : μ (r • x) = r • μ x := by
    rw [hval _ (hidx x) (fun k hk => by
      simp only [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hmin x k hk) hr.le), map_smul]
  let q : Coord m →ₗ[ℝ] Coord m :=
    LinearMap.id - (f j).smulRight e
  have hq (x) : q x = x - f j x • e := rfl
  have hqj (x) : f j (q x) = 0 := by simp [hq, heM j hj]
  have hμq (x) : μ (q x) = μ x - f j x := by
    rw [hq, sub_eq_add_neg, ← neg_smul, hμshift, sub_eq_add_neg]
  have hvW : v ∈ W := ⟨hvV, hvM j hj⟩
  have hxW (x) (hx : x ∈ V) : q x ∈ W := ⟨V.sub_mem hx (V.smul_mem _ heV), hqj x⟩
  let g (x : Coord m) := (q x + μ x • v, μ x)
  let inv (z : Coord m × ℝ) :=
    let y := z.1 - z.2 • v
    y + (z.2 - μ y) • e
  have hinv : Function.LeftInverse inv g := by
    intro x
    change q x + μ x • v - μ x • v + (μ x - μ (q x + μ x • v - μ x • v)) • e = x
    rw [add_sub_cancel_right, hμq, sub_sub_cancel, hq, sub_add_cancel]
  have hgq (z : Coord m × ℝ) (hz : z.1 ∈ W) :
      q (inv z) = z.1 - z.2 • v := by
    have h : f j (z.1 - z.2 • v) = 0 := by
      have hzj : f j z.1 = 0 := hz.2
      simp [hzj, hvM j hj]
    change q ((z.1 - z.2 • v) + (z.2 - μ (z.1 - z.2 • v)) • e) = _
    rw [hq, hshift _ _ _ hj, h, zero_add, add_sub_cancel_right]
  have hgi (z : Coord m × ℝ) (hz : z.1 ∈ W) : g (inv z) = z := by
    have hμ (z : Coord m × ℝ) : μ (inv z) = z.2 := by
      change μ ((z.1 - z.2 • v) + (z.2 - μ (z.1 - z.2 • v)) • e) = _
      rw [hμshift, add_sub_cancel]
    exact Prod.ext (by change q (inv z) + μ (inv z) • v = z.1
                       rw [hgq z hz, hμ, sub_add_cancel]) (hμ z)
  have hgI (x) (i) (hi : i ∈ I) (hm : i ∉ M) : f i (g x).1 = f i x + μ x := by
    change f i (q x + μ x • v) = _
    simp [hq, heI i hi hm, hvI i hi hm]
  have hgW (x) (hx : x ∈ V) : (g x).1 ∈ W :=
    W.add_mem (hxW x hx) (W.smul_mem _ hvW)
  have htest (x) (hx : x ∈ V) : g x ∈ T ↔ x ∈ C := by
    constructor
    · rintro ⟨_, ht, hti⟩
      refine ⟨hx, fun i hi => ?_⟩
      by_cases hm : i ∈ M
      · exact ht.trans (hmin x i hm)
      · have hh := hti i hi hm
        rw [hgI x i hi hm] at hh
        change μ x ≤ f i x + μ x at hh
        linarith
    · rintro ⟨_, hc⟩
      refine ⟨hgW x hx, hc _ (hMI (hidx x)), fun i hi hm => ?_⟩
      rw [hgI x i hi hm]
      change μ x ≤ f i x + μ x
      linarith [hc i hi]
  have him : g '' C = T := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (htest x hx.1).mpr hx
    · intro hz
      have hi : inv z ∈ V :=
        V.add_mem (V.sub_mem hz.1.1 (V.smul_mem _ hvV)) (V.smul_mem _ heV)
      exact ⟨inv z, (htest _ hi).mp ((hgi z hz.1).symm ▸ hz), hgi z hz.1⟩
  have hmark (x) (hx : x ∈ C) : (g x).2 = 0 ↔ x ∈ J := by
    constructor
    · intro h
      exact ⟨hx, idx x, hidx x, h⟩
    · rintro ⟨_, i, hi, hzero⟩
      exact le_antisymm ((hmin x i hi).trans_eq hzero) (hx.2 _ (hMI (hidx x)))
  let b (y : Coord m) := y - μ y • e
  have hb (y) : b y = inv (y, 0) := by simp [b, inv, neg_smul, sub_eq_add_neg]
  refine ⟨g, b, hinv.injective, him, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have ht : g x ∈ T := (htest x hx.1.1).mpr hx.1
      have h0 := (hmark _ hx.1).mpr hx
      exact ⟨⟨ht.1, fun i hi hm => h0 ▸ ht.2.2 i hi hm⟩, h0⟩
    · rintro ⟨hB, hz⟩
      have ht : z ∈ T := ⟨hB.1, hz.symm ▸ le_rfl, fun i hi hm => hz.symm ▸ hB.2 i hi hm⟩
      obtain ⟨x, hx, rfl⟩ := him.symm ▸ ht
      exact ⟨x, (hmark _ hx).mp hz, rfl⟩
  · intro r hr x
    change (q (r • x) + μ (r • x) • v, μ (r • x)) = r • (q x + μ x • v, μ x)
    change (q (r • x) + μ (r • x) • v, μ (r • x)) = (r • (q x + μ x • v), r • μ x)
    rw [map_smul, hμscale r hr, smul_add, smul_smul, smul_eq_mul]
  · intro y hy
    rw [hb]
    exact hgi (y, 0) hy.1
  · intro r hr y
    change r • y - μ (r • y) • e = r • (y - μ y • e)
    rw [hμscale r hr, smul_sub, smul_smul, smul_eq_mul]
  · intro i hi
    refine ⟨LinearMap.id - (f i).smulRight e, fun x hx => ?_⟩
    change x - μ x • e = x - f i x • e
    rw [hval x hi hx]
  · intro i hi
    refine ⟨(q + (f i).smulRight v).prod (f i), fun x hx => ?_⟩
    change (q x + μ x • v, μ x) = (q x + f i x • v, f i x)
    rw [hval x hi hx]

open scoped Classical in
private theorem affineCut_projected_tent {m n : ℕ} {ι : Type*} [Fintype ι]
    {Q J : Complex m} (hfin : Q.faces.Finite) (hJ : J ≤ Q)
    (A : AffineSubspace ℝ (Coord m)) (hdim : Module.finrank ℝ A.direction = n)
    (f : ι → Coord m →ᵃ[ℝ] ℝ) (F : Finset ι)
    (hspace : ∀ x, x ∈ Q.space ↔ x ∈ A ∧ ∀ i, 0 ≤ f i x)
    (hJspace : ∀ x, x ∈ J.space ↔ x ∈ Q.space ∧ ∃ i ∈ F, f i x = 0)
    (hderiv : ∀ o ∈ Q.space, ∀ b : ι → ℝ,
      ∃ e ∈ A.direction, ∀ i, f i o = 0 → (f i).linear e = b i)
    {s : Finset (Coord m)} (hs : s ∈ J.faces) :
    ∃ (o : Coord m) (a : Coord m → ℝ)
      (p : Coord m →ₗ[ℝ] Coord m)
      (W : Submodule ℝ (Coord m)) (I M : Finset ι)
      (g : Coord m → Coord m × ℝ)
      (b : Coord m → Coord m),
      let B := {y ∈ W | ∀ i ∈ I, i ∉ M → 0 ≤ (f i).linear y}
      let T := {z : Coord m × ℝ | z.1 ∈ W ∧
        0 ≤ z.2 ∧ ∀ i ∈ I, i ∉ M → z.2 ≤ (f i).linear z.1}
      Barycentric s o a ∧ (∀ w ∈ s, 0 < a w) ∧
      p.ker = vectorSpan ℝ (s : Set (Coord m)) ∧ Function.Injective g ∧
      g '' radialCone ((fun x => p (x - o)) '' linkSpace Q s) = T ∧
      g '' radialCone ((fun x => p (x - o)) '' linkSpace J s) =
        {z : Coord m × ℝ | z.1 ∈ B ∧ z.2 = 0} ∧
      (∀ (r : ℝ), 0 < r → ∀ x : Coord m, g (r • x) = r • g x) ∧
      (∀ y ∈ B, g (b y) = (y, 0)) ∧
      (∀ (r : ℝ), 0 < r → ∀ y, b (r • y) = r • b y) ∧
      (∀ i ∈ M, ∃ U : Coord m →ₗ[ℝ] Coord m,
        EqOn b U {x | ∀ k ∈ M, (f i).linear x ≤ (f k).linear x}) ∧
      M.Nonempty ∧
      Module.finrank ℝ W + 1 = n + 1 - s.card ∧
      ∀ i ∈ M, ∃ L : Coord m →ₗ[ℝ] Coord m × ℝ,
        EqOn g L {x | ∀ k ∈ M, (f i).linear x ≤ (f k).linear x} := by
  classical
  obtain ⟨o, a, p, V, I, M, ha, hpos, hp, hV, hMI, ⟨j, hj⟩, hb, hQ, hJ'⟩ :=
    affineCut_projected_marked_pair hfin hJ A hdim f F hspace hJspace hderiv hs
  obtain ⟨e, heV, he⟩ := hb (fun i => if i ∈ M then 1 else 0)
  obtain ⟨v, hvV, hv⟩ := hb (fun i => if i ∈ M then 0 else 1)
  obtain ⟨g, b, hginj, hgQ, hgJ, hgscale, hbg, hbscale, hblinear, hglinear⟩ :=
    markedLinearCone_tent I M hMI hj (fun i => (f i).linear) V heV hvV
      (fun i hi => (he i (hMI hi)).trans (if_pos hi))
      (fun i hi hm => (he i hi).trans (if_neg hm))
      (fun i hi => (hv i (hMI hi)).trans (if_pos hi))
      (fun i hi hm => (hv i hi).trans (if_neg hm))
  refine ⟨o, a, p, V ⊓ (f j).linear.ker, I, M, g, b, ha, hpos, hp, hginj,
    hQ.symm ▸ hgQ, ?_, hgscale, hbg, hbscale, hblinear, ⟨j, hj⟩, ?_, hglinear⟩
  · rw [hJ']
    simpa only [mem_setOf_eq, and_assoc] using hgJ
  · rw [← hV]
    exact finrank_inf_ker_of_level_one (f j).linear heV ((he j (hMI hj)).trans (if_pos hj))

private theorem affineCut_nonneg {m : ℕ} (f : Coord m →ᵃ[ℝ] ℝ) :
    IsAffineCutRegion {x | 0 ≤ f x} := by
  refine ⟨{f}, finite_singleton _, ?_⟩
  simp [cutRegion]

private theorem affineCut_inter {m : ℕ} {A B : Set (Coord m)}
    (hA : IsAffineCutRegion A) (hB : IsAffineCutRegion B) :
    IsAffineCutRegion (A ∩ B) := by
  obtain ⟨F, hF, rfl⟩ := hA
  obtain ⟨G, hG, rfl⟩ := hB
  refine ⟨F ∪ G, hF.union hG, ?_⟩
  rw [Set.image_union]
  ext x
  simp only [cutRegion, mem_inter_iff, mem_setOf_eq, mem_union]
  exact ⟨fun ⟨h, h'⟩ f hf => hf.elim (h f) (h' f),
    fun h => ⟨fun f hf => h f (Or.inl hf), fun f hf => h f (Or.inr hf)⟩⟩

private theorem affineCut_preimage {m p : ℕ} {B : Set (Coord p)}
    (hB : IsAffineCutRegion B) (f : Coord m →ᵃ[ℝ] Coord p) :
    IsAffineCutRegion (f ⁻¹' B) := by
  obtain ⟨G, hG, rfl⟩ := hB
  refine ⟨(fun g => g.comp f) '' G, hG.image _, ?_⟩
  ext x
  simp only [Set.mem_preimage, cutRegion, mem_setOf_eq, forall_mem_image]
  rfl

private theorem affineCut_univ (m : ℕ) :
    IsAffineCutRegion (Set.univ : Set (Coord m)) :=
  ⟨∅, finite_empty, by simp [cutRegion]⟩

private theorem affineCut_iInter {m : ℕ} {ι : Type*} [Finite ι]
    (A : ι → Set (Coord m)) (hA : ∀ i, IsAffineCutRegion (A i)) :
    IsAffineCutRegion (⋂ i, A i) := by
  choose F hF h using hA
  refine ⟨⋃ i, F i, Set.finite_iUnion hF, ?_⟩
  ext x
  simp only [mem_iInter, h, cutRegion, mem_setOf_eq, forall_mem_image]
  exact ⟨fun h f hf =>
    let ⟨i, hi⟩ := mem_iUnion.mp hf
    h i hi, fun h i f hf => h (mem_iUnion.mpr ⟨i, hf⟩)⟩

private def FiniteLinearOn {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (D : Set (Coord m))
    (f : Coord m → E) : Prop :=
  ∃ I : Type, ∃ _ : Finite I,
    ∃ (A : I → Set (Coord m))
      (g : I → Coord m →ₗ[ℝ] E),
      (∀ i, IsAffineCutRegion (A i)) ∧ D ⊆ ⋃ i, A i ∧
        ∀ i, EqOn f (g i) (D ∩ A i)

private theorem FiniteLinearOn.mono {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] {D D' : Set (Coord m)}
    {f : Coord m → E}
    (h : FiniteLinearOn D f) (hD : D' ⊆ D) : FiniteLinearOn D' f := by
  obtain ⟨I, hI, A, g, hA, hcov, hlin⟩ := h
  exact ⟨I, hI, A, g, hA, hD.trans hcov, fun i x hx => hlin i ⟨hD hx.1, hx.2⟩⟩

private theorem FiniteLinearOn.congr {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] {D : Set (Coord m)}
    {f g : Coord m → E}
    (h : FiniteLinearOn D f) (he : EqOn f g D) : FiniteLinearOn D g := by
  obtain ⟨I, hI, A, L, hA, hcov, hlin⟩ := h
  exact ⟨I, hI, A, L, hA, hcov, fun i x hx => (he hx.1).symm.trans (hlin i hx)⟩

private theorem finiteLinearOn_linear {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (D : Set (Coord m))
    (f : Coord m →ₗ[ℝ] E) : FiniteLinearOn D f :=
  ⟨Unit, inferInstance, fun _ => Set.univ, fun _ => f, fun _ => affineCut_univ m,
    fun x _ => mem_iUnion.mpr ⟨(), Set.mem_univ x⟩, fun _ _ _ => rfl⟩

private theorem FiniteLinearOn.comp {m p : ℕ} {G₀ : Type*} [AddCommGroup G₀] [Module ℝ G₀]
    {D : Set (Coord m)} {E : Set (Coord p)}
    {f : Coord m → Coord p}
    {g : Coord p → G₀}
    (hf : FiniteLinearOn D f) (hg : FiniteLinearOn E g) (he : MapsTo f D E) :
    FiniteLinearOn D (g ∘ f) := by
  obtain ⟨I, hI, A, F, hA, hcov, hF⟩ := hf
  obtain ⟨J, hJ, B, G, hB, hcov', hG⟩ := hg
  refine ⟨I × J, inferInstance, fun i => A i.1 ∩ (F i.1) ⁻¹' B i.2,
    fun i => (G i.2).comp (F i.1),
    fun i => affineCut_inter (hA _) (affineCut_preimage (hB _) (F i.1).toAffineMap),
    ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov' (he hx))
    have hv := hF i ⟨hx, hi⟩
    refine mem_iUnion.mpr ⟨(i, j), hi, ?_⟩
    change F i x ∈ B j
    rwa [← hv]
  · intro i x hx
    have hv := hF i.1 ⟨hx.1, hx.2.1⟩
    have h := hG i.2 ⟨he hx.1, hv.symm ▸ hx.2.2⟩
    exact h.trans (congrArg (G i.2) hv)

private theorem FiniteLinearOn.add {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] {D : Set (Coord m)}
    {f g : Coord m → E}
    (hf : FiniteLinearOn D f) (hg : FiniteLinearOn D g) :
    FiniteLinearOn D (fun x => f x + g x) := by
  obtain ⟨I, hI, A, F, hA, hcov, hF⟩ := hf
  obtain ⟨J, hJ, B, G, hB, hcov', hG⟩ := hg
  refine ⟨I × J, inferInstance, fun i => A i.1 ∩ B i.2, fun i => F i.1 + G i.2,
    fun i => affineCut_inter (hA _) (hB _), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov' hx)
    exact mem_iUnion.mpr ⟨(i, j), hi, hj⟩
  · intro i x hx
    exact congrArg₂ (· + ·) (hF i.1 ⟨hx.1, hx.2.1⟩) (hG i.2 ⟨hx.1, hx.2.2⟩)

private theorem radialCone_convexHull {m : ℕ} {t : Finset (Coord m)}
    (ht : t.Nonempty) :
    radialCone (convexHull ℝ (t : Set (Coord m))) = radialRegion t := by
  ext x
  constructor
  · rintro (rfl | ⟨y, hy, r, hr, rfl⟩)
    · obtain ⟨v, hv⟩ := ht
      exact ⟨0, le_rfl, v, subset_convexHull ℝ _ hv, zero_smul _ _⟩
    · exact ⟨r, hr.le, y, hy, rfl⟩
  · rintro ⟨r, hr, y, hy, rfl⟩
    rcases hr.eq_or_lt with hr | hr
    · exact Or.inl (by simp [← hr])
    · exact Or.inr ⟨y, hy, r, hr, rfl⟩

private theorem radialCone_mem_iff_faces {m : ℕ} {K : Complex m}
    (hne : K.space.Nonempty) (x : Coord m) :
    x ∈ radialCone K.space ↔ ∃ t ∈ K.faces, x ∈ radialRegion t := by
  constructor
  · rintro (rfl | ⟨y, hy, r, hr, rfl⟩)
    · obtain ⟨y, hy⟩ := hne
      obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp hy
      exact ⟨t, ht, 0, le_rfl, y, hyt, zero_smul _ _⟩
    · obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp hy
      exact ⟨t, ht, r, hr.le, y, hyt, rfl⟩
  · rintro ⟨t, ht, hx⟩
    rw [← radialCone_convexHull (K.nonempty_of_mem_faces ht)] at hx
    rcases hx with h | ⟨y, hy, r, hr, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨y, K.convexHull_subset_space ht hy, r, hr, h⟩

private theorem radialLift_finiteLinearOn {m p : ℕ}
    {K : Complex m} (hK : K.faces.Finite) (hne : K.space.Nonempty)
    (hRad : IsRadialSection K.space)
    (f : Coord m → Coord p)
    (hlin : ∀ t ∈ K.faces, ∃ L : Coord m →ₗ[ℝ] Coord p,
      EqOn f L (radialCone (convexHull ℝ (t : Set (Coord m))))) :
    FiniteLinearOn (radialCone K.space) f := by
  classical
  choose L hL using hlin
  refine ⟨K.faces, hK.to_subtype, fun t => radialRegion t.val, fun t => L t.val t.property,
    fun t => ((radialRegion_coordinates (radial_simplex_linearIndependent hRad t.property)
      (K.nonempty_of_mem_faces t.property))).1, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := (radialCone_mem_iff_faces hne x).mp hx
    exact mem_iUnion.mpr ⟨⟨t, ht⟩, hxt⟩
  · intro t x hx
    apply hL t.val t.property
    rw [radialCone_convexHull (K.nonempty_of_mem_faces t.property)]
    exact hx.2

private theorem plHomeomorphic_of_radial_FiniteLinearOn {m p : ℕ}
    {K : Complex m} {N : Complex p}
    (hK : K.faces.Finite) (hN : N.faces.Finite)
    (hKs : IsRadialSection K.space) (hNs : IsRadialSection N.space)
    (f : Coord m → Coord p) (hf : f 0 = 0)
    (hscale : ∀ x ∈ K.space, ∀ r : ℝ, 0 < r → f (r • x) = r • f x)
    (hbij : BijOn f (radialCone K.space) (radialCone N.space))
    (hlin : FiniteLinearOn (radialCone K.space) f) :
    PLHomeomorphic K.space N.space := by
  obtain ⟨I, hI, A, F, hA, hcov, hF⟩ := hlin
  have hmem : K.space ⊆ radialCone K.space := fun x hx =>
    Or.inr ⟨x, hx, 1, zero_lt_one, one_smul _ _⟩
  exact radialCone_mapped_sections hK hN hKs hNs A hA (hmem.trans hcov) f hf hscale hbij
    (fun i => ⟨(F i).toAffineMap, fun x hx => hF i ⟨hmem hx.1, hx.2⟩⟩)

private def FinitelyCut {m : ℕ} (D : Set (Coord m)) : Prop :=
  ∃ I : Type, ∃ _ : Finite I, ∃ A : I → Set (Coord m),
    (∀ i, IsAffineCutRegion (A i)) ∧ D = ⋃ i, A i

private theorem finitelyCut_radialCone {m : ℕ} {K : Complex m}
    (hK : K.faces.Finite) (hne : K.space.Nonempty) (hRad : IsRadialSection K.space) :
    FinitelyCut (radialCone K.space) := by
  refine ⟨K.faces, hK.to_subtype, fun t => radialRegion t.val,
    fun t => (radialRegion_coordinates (radial_simplex_linearIndependent hRad t.property)
      (K.nonempty_of_mem_faces t.property)).1, ?_⟩
  ext x
  rw [radialCone_mem_iff_faces hne]
  simp only [mem_iUnion, Subtype.exists]
  exact ⟨fun ⟨t, ht, hx⟩ => ⟨t, ht, hx⟩, fun ⟨t, ht, hx⟩ => ⟨t, ht, hx⟩⟩

private theorem FiniteLinearOn.union {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] {D D' : Set (Coord m)}
    {f : Coord m → E}
    (hD : FinitelyCut D) (hE : FinitelyCut D')
    (hf : FiniteLinearOn D f) (hg : FiniteLinearOn D' f) :
    FiniteLinearOn (D ∪ D') f := by
  obtain ⟨I, hI, A, hA, hDA⟩ := hD
  obtain ⟨J, hJ, B, hB, hEB⟩ := hE
  obtain ⟨I', hI', A', F, hA', hcov, hF⟩ := hf
  obtain ⟨J', hJ', B', G, hB', hcov', hG⟩ := hg
  let C : (I × I') ⊕ (J × J') → Set (Coord m) :=
    Sum.elim (fun i => A i.1 ∩ A' i.2) (fun i => B i.1 ∩ B' i.2)
  let H : (I × I') ⊕ (J × J') → Coord m →ₗ[ℝ] E :=
    Sum.elim (fun i => F i.2) (fun i => G i.2)
  refine ⟨_, inferInstance, C, H, ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact affineCut_inter (hA _) (hA' _)
    · exact affineCut_inter (hB _) (hB' _)
  · rintro x (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hDA ▸ hx)
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov hx)
      exact mem_iUnion.mpr ⟨Sum.inl (i, j), hi, hj⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hEB ▸ hx)
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov' hx)
      exact mem_iUnion.mpr ⟨Sum.inr (i, j), hi, hj⟩
  · rintro (i | i) x hx
    · exact hF i.2 ⟨hDA.symm ▸ mem_iUnion.mpr ⟨i.1, hx.2.1⟩, hx.2.2⟩
    · exact hG i.2 ⟨hEB.symm ▸ mem_iUnion.mpr ⟨i.1, hx.2.1⟩, hx.2.2⟩

private theorem radialCone_union {m : ℕ} (S T : Set (Coord m)) :
    radialCone (S ∪ T) = radialCone S ∪ radialCone T := by
  ext x
  constructor
  · rintro (rfl | ⟨y, hy | hy, r, hr, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨y, hy, r, hr, rfl⟩)
    · exact Or.inr (Or.inr ⟨y, hy, r, hr, rfl⟩)
  · rintro ((h | ⟨y, hy, r, hr, he⟩) | (h | ⟨y, hy, r, hr, he⟩))
    · exact Or.inl h
    · exact Or.inr ⟨y, Or.inl hy, r, hr, he⟩
    · exact Or.inl h
    · exact Or.inr ⟨y, Or.inr hy, r, hr, he⟩

private theorem radialCone_smul_iff {m : ℕ} (S : Set (Coord m))
    {r : ℝ} (hr : 0 < r) (x : Coord m) :
    r • x ∈ radialCone S ↔ x ∈ radialCone S := by
  constructor
  · rintro (h | ⟨y, hy, a, ha, he⟩)
    · exact Or.inl ((smul_eq_zero.mp h).resolve_left hr.ne')
    · refine Or.inr ⟨y, hy, r⁻¹ * a, mul_pos (inv_pos.mpr hr) ha, ?_⟩
      rw [← smul_smul, he, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  · rintro (rfl | ⟨y, hy, a, ha, rfl⟩)
    · exact Or.inl (smul_zero _)
    · exact Or.inr ⟨y, hy, r * a, mul_pos hr ha, mul_smul r a y⟩

private theorem radialCone_glue {m p : ℕ}
    {P Q K : Complex m}
    (hP : P.faces.Finite) (hQ : Q.faces.Finite)
    (hPs : IsRadialSection P.space) (hQs : IsRadialSection Q.space)
    (hneP : P.space.Nonempty) (hneQ : Q.space.Nonempty)
    (hUnion : K.space = P.space ∪ Q.space)
    {A B : Set (Coord p)}
    (f g : Coord m → Coord p)
    (hf : BijOn f (radialCone P.space) A) (hg : BijOn g (radialCone Q.space) B)
    (hf' : FiniteLinearOn (radialCone P.space) f) (hg' : FiniteLinearOn (radialCone Q.space) g)
    (hf0 : f 0 = 0)
    (hfscale : ∀ x ∈ radialCone P.space, ∀ r : ℝ, 0 < r → f (r • x) = r • f x)
    (hgscale : ∀ x ∈ radialCone Q.space, ∀ r : ℝ, 0 < r → g (r • x) = r • g x)
    (he : EqOn f g (radialCone P.space ∩ radialCone Q.space))
    (hA : A ∩ B ⊆ f '' (radialCone P.space ∩ radialCone Q.space)) :
    ∃ F : Coord m → Coord p,
      F 0 = 0 ∧ (∀ x ∈ radialCone K.space, ∀ r : ℝ, 0 < r → F (r • x) = r • F x) ∧
      BijOn F (radialCone K.space) (A ∪ B) ∧ FiniteLinearOn (radialCone K.space) F := by
  classical
  let F (x : Coord m) := if x ∈ radialCone P.space then f x else g x
  have hFP : EqOn F f (radialCone P.space) := fun _ hx => if_pos hx
  have hFQ : EqOn F g (radialCone Q.space) := by
    intro x hx
    by_cases h : x ∈ radialCone P.space
    · exact (hFP h).trans (he ⟨h, hx⟩)
    · exact if_neg h
  have hF : FiniteLinearOn (radialCone K.space) F := by
    rw [hUnion, radialCone_union]
    exact FiniteLinearOn.union (finitelyCut_radialCone hP hneP hPs)
      (finitelyCut_radialCone hQ hneQ hQs) (hf'.congr hFP.symm) (hg'.congr hFQ.symm)
  have hcross : ∀ x ∈ radialCone P.space, ∀ y ∈ radialCone Q.space, F x = F y → x = y := by
    intro x hx y hy hxy
    have hfgy : f x = g y := (hFP hx).symm.trans (hxy.trans (hFQ hy))
    obtain ⟨z, hz, hzx⟩ := hA ⟨hf.mapsTo hx, hfgy.symm ▸ hg.mapsTo hy⟩
    have hzy : g z = g y := (he hz).symm.trans (hzx.trans hfgy)
    exact (hf.injOn hz.1 hx hzx).symm.trans (hg.injOn hz.2 hy hzy)
  refine ⟨F, (hFP (Or.inl rfl)).trans hf0, ?_, ?_, hF⟩
  · intro x hx r hr
    rw [hUnion, radialCone_union] at hx
    rcases hx with hx | hx
    · rw [hFP ((radialCone_smul_iff _ hr x).mpr hx), hFP hx, hfscale _ hx r hr]
    · rw [hFQ ((radialCone_smul_iff _ hr x).mpr hx), hFQ hx, hgscale _ hx r hr]
  · rw [hUnion, radialCone_union]
    refine ⟨?_, ?_, ?_⟩
    · rintro x (hx | hx)
      · exact Or.inl ((hFP hx).symm ▸ hf.mapsTo hx)
      · exact Or.inr ((hFQ hx).symm ▸ hg.mapsTo hx)
    · rintro x (hx | hx) y (hy | hy) hxy
      · exact hf.injOn hx hy ((hFP hx).symm.trans (hxy.trans (hFP hy)))
      · exact hcross x hx y hy hxy
      · exact (hcross y hy x hx hxy.symm).symm
      · exact hg.injOn hx hy ((hFQ hx).symm.trans (hxy.trans (hFQ hy)))
    · rintro y (hy | hy)
      · obtain ⟨x, hx, h⟩ := hf.surjOn hy
        exact ⟨x, Or.inl hx, (hFP hx).trans h⟩
      · obtain ⟨x, hx, h⟩ := hg.surjOn hy
        exact ⟨x, Or.inr hx, (hFQ hx).trans h⟩

private theorem FiniteLinearOn.postcomp {m : ℕ}
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {D : Set (Coord m)} {f : Coord m → V}
    (hf : FiniteLinearOn D f) (g : V →ₗ[ℝ] W) :
    FiniteLinearOn D (g ∘ f) := by
  obtain ⟨I, hI, A, F, hA, hcov, hF⟩ := hf
  exact ⟨I, hI, A, fun i => g.comp (F i), hA, hcov, fun i x hx => congrArg g (hF i hx)⟩

private theorem finiteLinearOn_min {m : ℕ} {ι : Type} (I : Finset ι) (hI : I.Nonempty)
    (f : ι → Coord m →ₗ[ℝ] ℝ) :
    ∃ μ : Coord m → ℝ,
      FiniteLinearOn Set.univ μ ∧
      (∀ x i, i ∈ I → μ x ≤ f i x) ∧
      (∀ x, ∃ i ∈ I, μ x = f i x) := by
  classical
  have hex (x : Coord m) := I.exists_min_image (fun i => f i x) hI
  let μ (x : Coord m) := f ((hex x).choose) x
  have hmin (x) (i) (hi : i ∈ I) : μ x ≤ f i x := (hex x).choose_spec.2 i hi
  refine ⟨μ, ?_, hmin, fun x => ⟨(hex x).choose, (hex x).choose_spec.1, rfl⟩⟩
  let A (i : I) : Set (Coord m) := {x | ∀ k ∈ I, f i x ≤ f k x}
  have hA (i : I) : IsAffineCutRegion (A i) := by
    have he : A i = ⋂ k : I, {x | 0 ≤ (f k - f i).toAffineMap x} := by
      ext x
      simpa [A, Subtype.forall, sub_nonneg]
    rw [he]
    exact affineCut_iInter _ (fun k => affineCut_nonneg _)
  refine ⟨I, inferInstance, A, fun i => f i, hA, ?_, ?_⟩
  · intro x _
    exact mem_iUnion.mpr ⟨⟨(hex x).choose, (hex x).choose_spec.1⟩, hmin x⟩
  · intro i x hx
    exact le_antisymm (hmin x i i.property) (hx.2 _ (hex x).choose_spec.1)

private theorem FiniteLinearOn.smul_const {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set (Coord m)} {f : Coord m → ℝ}
    (h : FiniteLinearOn D f) (v : E) :
    FiniteLinearOn D (fun x => f x • v) := by
  exact h.postcomp (LinearMap.id.smulRight v)

private theorem FiniteLinearOn.neg {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set (Coord m)} {f : Coord m → E}
    (h : FiniteLinearOn D f) : FiniteLinearOn D (fun x => -f x) := by
  exact h.postcomp (-LinearMap.id)

private theorem tentPush_bijOn {m p : ℕ}
    {Q : Set (Coord m)} {B : Set (Coord m)}
    {W : Submodule ℝ (Coord p)}
    (ell : Coord p →ₗ[ℝ] ℝ) {e : Coord p} (he : ell e = 1)
    (hell : ∀ y ∈ W, ell y = 0)
    (g : Coord m → Coord m × ℝ)
    (b : Coord m → Coord p) {B' : Set (Coord p)}
    (hbW : B' ⊆ W) (hb : BijOn b B B')
    (Top : Coord m → ℝ → Prop) (Top' : Coord p → ℝ → Prop)
    (hTop : ∀ y ∈ B, ∀ t, Top' (b y) t ↔ Top y t)
    (hg : BijOn g Q {z | z.1 ∈ B ∧ 0 ≤ z.2 ∧ Top z.1 z.2}) :
    let q (x : Coord m) := b (g x).1 + (g x).2 • e
    let base (z : Coord p) := z - ell z • e
    BijOn q Q {z | base z ∈ B' ∧ 0 ≤ ell z ∧ Top' (base z) (ell z)} := by
  intro q base
  have hval (y) (hy : y ∈ B') (t : ℝ) : ell (y + t • e) = t := by
    simp [hell y (hbW hy), he]
  have hbase (y) (hy : y ∈ B') (t : ℝ) : base (y + t • e) = y := by
    change y + t • e - ell (y + t • e) • e = y
    rw [hval y hy, add_sub_cancel_right]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have ht := hg.mapsTo hx
    change base (b (g x).1 + (g x).2 • e) ∈ B' ∧
      0 ≤ ell (b (g x).1 + (g x).2 • e) ∧
      Top' (base (b (g x).1 + (g x).2 • e)) (ell (b (g x).1 + (g x).2 • e))
    rw [hval _ (hb.mapsTo ht.1), hbase _ (hb.mapsTo ht.1), hTop _ ht.1]
    exact ⟨hb.mapsTo ht.1, ht.2⟩
  · intro x hx y hy hxy
    have hx' := hg.mapsTo hx
    have hy' := hg.mapsTo hy
    have ht := congrArg ell hxy
    change ell (b (g x).1 + (g x).2 • e) = ell (b (g y).1 + (g y).2 • e) at ht
    rw [hval _ (hb.mapsTo hx'.1), hval _ (hb.mapsTo hy'.1)] at ht
    have hz := congrArg base hxy
    change base (b (g x).1 + (g x).2 • e) = base (b (g y).1 + (g y).2 • e) at hz
    rw [hbase _ (hb.mapsTo hx'.1), hbase _ (hb.mapsTo hy'.1)] at hz
    exact hg.injOn hx hy (Prod.ext (hb.injOn hx'.1 hy'.1 hz) ht)
  · intro z hz
    obtain ⟨y, hy, heq⟩ := hb.surjOn hz.1
    obtain ⟨x, hx, hxz⟩ := hg.surjOn
      (show (y, ell z) ∈ {z | z.1 ∈ B ∧ 0 ≤ z.2 ∧ Top z.1 z.2} from
        ⟨hy, hz.2.1, (hTop y hy _).mp (heq.symm ▸ hz.2.2)⟩)
    refine ⟨x, hx, ?_⟩
    change b (g x).1 + (g x).2 • e = z
    rw [hxz, heq]
    exact sub_add_cancel _ _

private theorem tentShear_bijOn {p : ℕ}
    (V : Submodule ℝ (Coord p))
    (ell : Coord p →ₗ[ℝ] ℝ) {e : Coord p}
    (he : e ∈ V) (he' : ell e = 1)
    {B : Set (Coord p)} (hB : B ⊆ V ⊓ ell.ker)
    (H : Coord p → ℝ)
    (hH : ∀ y ∈ B, 0 ≤ H y) (hH₀ : ∀ y ∈ V ⊓ ell.ker, y ∉ B → H y = 0) :
    let base (z : Coord p) := z - ell z • e
    let P := {z ∈ V | ell z ≤ 0}
    let Q := {z | base z ∈ B ∧ 0 ≤ ell z ∧ ell z ≤ H (base z)}
    let s (z : Coord p) := z - H (base z) • e
    BijOn s (P ∪ Q) P := by
  intro base P Q s
  have hbase (z : Coord p) (t : ℝ) : base (z + t • e) = base z := by
    change z + t • e - ell (z + t • e) • e = z - ell z • e
    rw [map_add, map_smul, smul_eq_mul, he', mul_one, add_smul]
    abel
  have hbaseV (z : Coord p) (hz : z ∈ V) : base z ∈ V ⊓ ell.ker := by
    refine ⟨V.sub_mem hz (V.smul_mem _ he), ?_⟩
    change ell (z - ell z • e) = 0
    simp [he']
  have hmem (z : Coord p) (hz : base z ∈ V) : z ∈ V := by
    have h := V.add_mem hz (V.smul_mem (ell z) he)
    simpa only [base, sub_add_cancel] using h
  have hnon (y : Coord p) (hy : y ∈ V ⊓ ell.ker) : 0 ≤ H y := by
    by_cases h : y ∈ B
    · exact hH y h
    · rw [hH₀ y hy h]
  have hsbase (z : Coord p) : base (s z) = base z := by
    change base (z - H (base z) • e) = base z
    rw [sub_eq_add_neg, ← neg_smul, hbase]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    change z - H (base z) • e ∈ V ∧ ell (z - H (base z) • e) ≤ 0
    rw [map_sub, map_smul, smul_eq_mul, he', mul_one, sub_nonpos]
    rcases hz with hz | hz
    · exact ⟨V.sub_mem hz.1 (V.smul_mem _ he), hz.2.trans (hnon _ (hbaseV z hz.1))⟩
    · exact ⟨V.sub_mem (hmem z (hB hz.1).1) (V.smul_mem _ he), hz.2.2⟩
  · intro x _ y _ hxy
    have hb := congrArg base hxy
    rw [hsbase, hsbase] at hb
    change x - H (base x) • e = y - H (base y) • e at hxy
    rw [hb] at hxy
    exact sub_left_injective hxy
  · intro z hz
    let x := z + H (base z) • e
    have hxb : base x = base z := hbase _ _
    have hxV : x ∈ V := V.add_mem hz.1 (V.smul_mem _ he)
    have hxl : ell x = ell z + H (base z) := by simp [x, he']
    refine ⟨x, ?_, ?_⟩
    · by_cases hx : ell x ≤ 0
      · exact Or.inl ⟨hxV, hx⟩
      · have hxB : base x ∈ B := by
          by_contra hb
          rw [hxb] at hb
          rw [hxl, hH₀ _ (hbaseV z hz.1) hb, add_zero] at hx
          exact hx hz.2
        exact Or.inr ⟨hxB, (lt_of_not_ge hx).le, by rw [hxl, hxb]; linarith [hz.2]⟩
    · change x - H (base x) • e = z
      rw [hxb, show x = z + H (base z) • e from rfl, add_sub_cancel_right]

private theorem coordinateSum_level {d : ℕ} (hd : 2 ≤ d) (j : Fin (d + 1)) :
    ∃ e : Coord (d + 1), e ∈ (coordinateSum (d + 1)).ker ∧ e j = 1 := by
  classical
  have hcard : 1 < Fintype.card (Fin (d + 1)) := by simp; omega
  letI := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨k, hk⟩ := exists_ne j
  let e := standardVertex (d + 1) j - standardVertex (d + 1) k
  refine ⟨e, ?_, ?_⟩
  · change coordinateSum (d + 1) e = 0
    rw [map_sub, coordinateSum_standardVertex, coordinateSum_standardVertex, sub_self]
  · simp [e, standardVertex, Pi.single_eq_of_ne, hk, Ne.symm hk]

private theorem radialCone_contains_space {m : ℕ} (S : Set (Coord m)) :
    S ⊆ radialCone S :=
  fun x hx => Or.inr ⟨x, hx, 1, zero_lt_one, one_smul _ _⟩

private def planeProjection {p : ℕ} (ell : Coord p →ₗ[ℝ] ℝ)
    (e : Coord p) : Coord p →ₗ[ℝ] Coord p :=
  LinearMap.id - ell.smulRight e

private theorem planeProjection_apply {p : ℕ} (ell : Coord p →ₗ[ℝ] ℝ)
    (e z : Coord p) : planeProjection ell e z = z - ell z • e := rfl

private theorem planeProjection_mem {p : ℕ} {V : Submodule ℝ (Coord p)}
    (ell : Coord p →ₗ[ℝ] ℝ) {e : Coord p}
    (he : e ∈ V) (he' : ell e = 1) {z : Coord p} (hz : z ∈ V) :
    planeProjection ell e z ∈ V ⊓ ell.ker := by
  refine ⟨V.sub_mem hz (V.smul_mem _ he), ?_⟩
  change ell (planeProjection ell e z) = 0
  simp [planeProjection_apply, he']

private theorem radialCone_section_eq {p : ℕ} {R : Complex p}
    {D : Set (Coord p)} (hsub : R.space ⊆ D)
    (h0 : 0 ∈ D) (hsmul : ∀ r : ℝ, 0 < r → ∀ x ∈ D, r • x ∈ D)
    (hcov : ∀ y ∈ D, y ≠ 0 → ∃ x ∈ R.space, ∃ r : ℝ, 0 < r ∧ r • x = y) :
    radialCone R.space = D := by
  ext x
  constructor
  · rintro (rfl | ⟨y, hy, r, hr, rfl⟩)
    · exact h0
    · exact hsmul r hr y (hsub hy)
  · intro hx
    by_cases h : x = 0
    · exact Or.inl h
    · exact Or.inr (hcov x hx h)

private theorem radial_tent_push {m p : ℕ} {P Q K : Complex m}
    (hP : P.faces.Finite) (hQ : Q.faces.Finite)
    (hPs : IsRadialSection P.space) (hQs : IsRadialSection Q.space)
    (hneP : P.space.Nonempty) (hneQ : Q.space.Nonempty)
    (hUnion : K.space = P.space ∪ Q.space)
    (V : Submodule ℝ (Coord p))
    (ell : Coord p →ₗ[ℝ] ℝ) {e : Coord p}
    (he : e ∈ V) (he' : ell e = 1)
    {B : Set (Coord m)}
    (Top : Coord m → ℝ → Prop) (Top' : Coord p → ℝ → Prop)
    (f : Coord m → Coord p)
    (g : Coord m → Coord m × ℝ)
    (hf : BijOn f (radialCone P.space) {x ∈ V | ell x ≤ 0})
    (hf' : FiniteLinearOn (radialCone P.space) f)
    (hf0 : f 0 = 0)
    (hfscale : ∀ x ∈ radialCone P.space, ∀ r : ℝ, 0 < r → f (r • x) = r • f x)
    (hg : BijOn g (radialCone Q.space) {z | z.1 ∈ B ∧ 0 ≤ z.2 ∧ Top z.1 z.2})
    (hg' : FiniteLinearOn (radialCone Q.space) g)
    (hgscale : ∀ x ∈ radialCone Q.space, ∀ r : ℝ, 0 < r → g (r • x) = r • g x)
    (b : Coord m → Coord p)
    (hb : InjOn b B) (hb' : FiniteLinearOn B b)
    (hbscale : ∀ x ∈ B, ∀ r : ℝ, 0 < r → b (r • x) = r • b x)
    (hB : b '' B ⊆ V ⊓ ell.ker)
    (hshared : ∀ x ∈ radialCone Q.space, x ∈ radialCone P.space →
      (g x).2 = 0 ∧ b (g x).1 = f x)
    (hbase : ∀ x ∈ radialCone Q.space, (g x).2 = 0 → x ∈ radialCone P.space)
    (hTop : ∀ y ∈ B, ∀ t, Top' (b y) t ↔ Top y t) :
    let base := planeProjection ell e
    let D : Set (Coord p) :=
      {x ∈ V | ell x ≤ 0} ∪ {z | base z ∈ b '' B ∧ 0 ≤ ell z ∧ Top' (base z) (ell z)}
    ∃ F : Coord m → Coord p,
      F 0 = 0 ∧ (∀ x ∈ radialCone K.space, ∀ r : ℝ, 0 < r → F (r • x) = r • F x) ∧
      BijOn F (radialCone K.space) D ∧ FiniteLinearOn (radialCone K.space) F := by
  intro base D
  let P' : Set (Coord p) := {x ∈ V | ell x ≤ 0}
  let Q' : Set (Coord p) :=
    {z | base z ∈ b '' B ∧ 0 ≤ ell z ∧ Top' (base z) (ell z)}
  let q (x : Coord m) := b (g x).1 + (g x).2 • e
  have hbBij : BijOn b B (b '' B) :=
    ⟨Set.mapsTo_image _ _, hb, Set.surjOn_image _ _⟩
  have hq : BijOn q (radialCone Q.space) Q' :=
    tentPush_bijOn (W := V ⊓ ell.ker) ell he' (fun y hy => hy.2) g b hB hbBij Top Top' hTop hg
  have hq' : FiniteLinearOn (radialCone Q.space) q :=
    ((hg'.postcomp (LinearMap.fst ℝ _ _)).comp hb'
      (fun x hx => (hg.mapsTo hx).1)).add
      ((hg'.postcomp (LinearMap.snd ℝ _ _)).smul_const e)
  have hqscale (x) (hx : x ∈ radialCone Q.space) (r : ℝ) (hr : 0 < r) :
      q (r • x) = r • q x := by
    change b (g (r • x)).1 + (g (r • x)).2 • e = r • (b (g x).1 + (g x).2 • e)
    rw [hgscale x hx r hr]
    change b (r • (g x).1) + (r * (g x).2) • e = _
    rw [hbscale _ (hg.mapsTo hx).1 r hr, smul_add, mul_smul]
  have hAgree : EqOn f q (radialCone P.space ∩ radialCone Q.space) := by
    intro x hx
    change f x = b (g x).1 + (g x).2 • e
    rw [(hshared x hx.2 hx.1).1, zero_smul, add_zero, (hshared x hx.2 hx.1).2]
  have hcross : P' ∩ Q' ⊆ f '' (radialCone P.space ∩ radialCone Q.space) := by
    intro y hy
    have hzero : ell y = 0 := le_antisymm hy.1.2 hy.2.2.1
    obtain ⟨x, hx, hxy⟩ := hq.surjOn hy.2
    have hxg := hg.mapsTo hx
    have ht : ell (b (g x).1) = 0 := hB (mem_image_of_mem b hxg.1) |>.2
    have hval : (g x).2 = 0 := by
      have h := congrArg ell hxy
      change ell (b (g x).1 + (g x).2 • e) = ell y at h
      simpa [ht, he', hzero] using h
    have hxP := hbase x hx hval
    exact ⟨x, ⟨hxP, hx⟩, (hAgree ⟨hxP, hx⟩).trans hxy⟩
  exact radialCone_glue hP hQ hPs hQs hneP hneQ
    hUnion f q hf hq hf' hq' hf0 hfscale hqscale hAgree hcross

private theorem radial_tent_glue {m p : ℕ} {P Q K : Complex m} {R : Complex p}
    (hP : P.faces.Finite) (hQ : Q.faces.Finite) (hK : K.faces.Finite) (hR : R.faces.Finite)
    (hPs : IsRadialSection P.space) (hQs : IsRadialSection Q.space)
    (hKs : IsRadialSection K.space) (hRs : IsRadialSection R.space)
    (hneP : P.space.Nonempty) (hneQ : Q.space.Nonempty)
    (hUnion : K.space = P.space ∪ Q.space)
    (V : Submodule ℝ (Coord p))
    (ell : Coord p →ₗ[ℝ] ℝ) {e : Coord p}
    (he : e ∈ V) (he' : ell e = 1)
    {B : Set (Coord m)}
    (Top : Coord m → ℝ) (H : Coord p → ℝ)
    (hTop : ∀ y ∈ B, 0 ≤ Top y)
    (f : Coord m → Coord p)
    (g : Coord m → Coord m × ℝ)
    (hf : BijOn f (radialCone P.space) {x ∈ V | ell x ≤ 0})
    (hf' : FiniteLinearOn (radialCone P.space) f)
    (hf0 : f 0 = 0)
    (hfscale : ∀ x ∈ radialCone P.space, ∀ r : ℝ, 0 < r → f (r • x) = r • f x)
    (hg : BijOn g (radialCone Q.space) {z | z.1 ∈ B ∧ 0 ≤ z.2 ∧ z.2 ≤ Top z.1})
    (hg' : FiniteLinearOn (radialCone Q.space) g)
    (hgscale : ∀ x ∈ radialCone Q.space, ∀ r : ℝ, 0 < r → g (r • x) = r • g x)
    (b : Coord m → Coord p)
    (hb : InjOn b B) (hb' : FiniteLinearOn B b)
    (hbscale : ∀ x ∈ B, ∀ r : ℝ, 0 < r → b (r • x) = r • b x)
    (hB : b '' B ⊆ V ⊓ ell.ker)
    (hshared : ∀ x ∈ radialCone Q.space, x ∈ radialCone P.space →
      (g x).2 = 0 ∧ b (g x).1 = f x)
    (hbase : ∀ x ∈ radialCone Q.space, (g x).2 = 0 → x ∈ radialCone P.space)
    (hH : ∀ y ∈ B, H (b y) = Top y)
    (hH₀ : ∀ y ∈ V ⊓ ell.ker, y ∉ b '' B → H y = 0)
    (hH0 : H 0 = 0)
    (hHscale : ∀ y ∈ V ⊓ ell.ker, ∀ r : ℝ, 0 < r → H (r • y) = r * H y)
    (hH' : FiniteLinearOn (V ⊓ ell.ker : Submodule ℝ (Coord p)) H)
    (hRcone : radialCone R.space = {x ∈ V | ell x ≤ 0}) :
    PLHomeomorphic K.space R.space := by
  let base := planeProjection ell e
  let P' : Set (Coord p) := {x ∈ V | ell x ≤ 0}
  let Q' : Set (Coord p) :=
    {z | base z ∈ b '' B ∧ 0 ≤ ell z ∧ ell z ≤ H (base z)}
  let shear (z : Coord p) := z - H (base z) • e
  obtain ⟨F, hF0, hFs, hFb, hF'⟩ := radial_tent_push hP hQ hPs hQs hneP hneQ hUnion V ell he he'
    (fun y t => t ≤ Top y) (fun y t => t ≤ H y) f g hf hf' hf0 hfscale hg hg' hgscale b hb hb'
    hbscale hB hshared hbase (fun y hy t => by rw [hH y hy])
  have hnon (y) (hy : y ∈ b '' B) : 0 ≤ H y := by
    obtain ⟨z, hz, rfl⟩ := hy
    rw [hH _ hz]
    exact hTop _ hz
  have hSb : BijOn shear (P' ∪ Q') P' := tentShear_bijOn V ell he he' hB H hnon hH₀
  have hdom : P' ∪ Q' ⊆ V := by
    rintro x (hx | hx)
    · exact hx.1
    · change x ∈ V
      have h := V.add_mem (hB hx.1).1 (V.smul_mem (ell x) he)
      simpa only [base, planeProjection_apply, sub_add_cancel] using h
  have hbaseM : MapsTo base (P' ∪ Q') (V ⊓ ell.ker : Submodule ℝ _) :=
    fun _ hx => planeProjection_mem ell he he' (hdom hx)
  have hS' : FiniteLinearOn (P' ∪ Q') shear :=
    (finiteLinearOn_linear _ LinearMap.id).add
      (((finiteLinearOn_linear _ base).comp hH' hbaseM).smul_const e).neg
  refine plHomeomorphic_of_radial_FiniteLinearOn hK hR hKs hRs (shear ∘ F) ?_ ?_ ?_
    (hF'.comp hS' hFb.mapsTo)
  · change F 0 - H (base (F 0)) • e = 0
    rw [hF0, map_zero, hH0, zero_smul, sub_zero]
  · intro x hx r hr
    have hx' := radialCone_contains_space _ hx
    change F (r • x) - H (base (F (r • x))) • e = r • (F x - H (base (F x)) • e)
    rw [hFs _ hx' _ hr, map_smul, hHscale _ (hbaseM (hFb.mapsTo hx')) _ hr, smul_sub, mul_smul]
  · rw [hRcone]
    exact hSb.comp hFb

private theorem tent_full_base_union {p : ℕ}
    {V : Submodule ℝ (Coord p)}
    (ell : Coord p →ₗ[ℝ] ℝ) {e : Coord p}
    (he : e ∈ V) (he' : ell e = 1) :
    {x ∈ V | ell x ≤ 0} ∪ {z | planeProjection ell e z ∈ V ⊓ ell.ker ∧ 0 ≤ ell z} =
      (V : Set (Coord p)) := by
  ext x
  constructor
  · rintro (hx | hx)
    · exact hx.1
    · have h : planeProjection ell e x + ell x • e ∈ V :=
        V.add_mem hx.1.1 (V.smul_mem _ he)
      change x ∈ V
      simpa only [planeProjection_apply, sub_add_cancel] using h
  · intro hx
    rcases le_total (ell x) 0 with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨planeProjection_mem ell he he' hx, h⟩

private theorem affineSpan_insert_proper_of_codim_two
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (A : AffineSubspace ℝ E) (hA : Module.finrank ℝ A.direction + 1 < Module.finrank ℝ E)
    (x : E) : affineSpan ℝ (insert x (A : Set E)) ≠ ⊤ := by
  by_cases h : (A : Set E).Nonempty
  · obtain ⟨a, ha⟩ := h
    intro htop
    have hd := AffineSubspace.direction_affineSpan_insert (p₂ := x) ha
    rw [htop, AffineSubspace.direction_top] at hd
    have he := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ (x -ᵥ a)) A.direction
    have hs : Module.finrank ℝ (ℝ ∙ (x -ᵥ a)) ≤ 1 := by
      by_cases hz : x -ᵥ a = (0 : E)
      · rw [hz, Submodule.span_zero_singleton, finrank_bot]
        omega
      · rw [finrank_span_singleton hz]
    rw [← hd, finrank_top] at he
    omega
  · have he : (A : Set E) = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    intro htop
    rw [he, show insert x (∅ : Set E) = {x} by ext y; simp] at htop
    have hd := congrArg (fun B : AffineSubspace ℝ E => Module.finrank ℝ B.direction) htop
    rw [direction_affineSpan, vectorSpan_singleton, finrank_bot,
      AffineSubspace.direction_top, finrank_top] at hd
    omega

private theorem dense_compl_proper_affineSubspace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : AffineSubspace ℝ E) (hA : A ≠ ⊤) : Dense ((A : Set E)ᶜ) := by
  rw [← interior_eq_empty_iff_dense_compl, ← Set.not_nonempty_iff_eq_empty]
  intro h
  apply hA
  apply top_unique
  exact (isOpen_interior.affineSpan_eq_top h).symm ▸ affineSpan_le.mpr interior_subset

open scoped Convex in
private theorem segment_avoids_affineSubspace
    {E : Type*} [AddCommGroup E] [Module ℝ E] {A : AffineSubspace ℝ E}
    {x z : E} (hx : x ∉ A) (hz : z ∉ affineSpan ℝ (insert x (A : Set E))) :
    segment ℝ x z ⊆ (A : Set E)ᶜ := by
  intro y hy h
  rw [segment_eq_image_lineMap] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  have ht0 : t ≠ 0 := by
    intro h0
    subst t
    exact hx (by simpa using h)
  let B := affineSpan ℝ (insert x (A : Set E))
  have hxB : x ∈ B := subset_affineSpan ℝ _ (Set.mem_insert _ _)
  have hyB : AffineMap.lineMap x z t ∈ B := subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ h)
  have he := B.smul_vsub_vadd_mem t⁻¹ hyB hxB hxB
  apply hz
  rw [AffineMap.lineMap_apply] at he
  change t⁻¹ • (t • (z - x) + x - x) + x ∈ B at he
  rwa [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ ht0, one_smul, sub_add_cancel] at he

open scoped Convex in
private theorem isPathConnected_convex_diff_codimTwo
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type} [Finite ι] (A : ι → AffineSubspace ℝ E)
    (hA : ∀ i, Module.finrank ℝ (A i).direction + 1 < Module.finrank ℝ E)
    {U : Set E} (hU : IsOpen U) (hUC : Convex ℝ U) (hne : U.Nonempty) :
    IsPathConnected (U \ ⋃ i, (A i : Set E)) := by
  classical
  let G := ⋂ i, (A i : Set E)ᶜ
  have hG (x : E) : x ∈ G ↔ ∀ i, x ∉ A i := mem_iInter
  have hG' : U \ (⋃ i, (A i : Set E)) = U ∩ G := by
    ext x
    simp [G]
  rw [hG', isPathConnected_iff]
  have hD (x : E) : Dense (⋂ i, (affineSpan ℝ (insert x (A i : Set E)) : Set E)ᶜ) := by
    apply dense_iInter_of_isOpen
    · intro i
      exact (AffineSubspace.closed_of_finiteDimensional _).isOpen_compl
    · intro i
      exact dense_compl_proper_affineSubspace _
        (affineSpan_insert_proper_of_codim_two _ (hA i) x)
  have hO (x : E) : IsOpen (⋂ i, (affineSpan ℝ (insert x (A i : Set E)) : Set E)ᶜ) :=
    isOpen_iInter_of_finite fun _ => (AffineSubspace.closed_of_finiteDimensional _).isOpen_compl
  constructor
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨z, hz, hzU⟩ := (hD x).inter_nhds_nonempty (hU.mem_nhds hx)
    refine ⟨z, hzU, (hG z).mpr (fun i hi => ?_)⟩
    exact (mem_iInter.mp hz i) (subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ hi))
  · intro x hx y hy
    obtain ⟨z, ⟨hzx, hzy⟩, hzU⟩ :=
      ((hD x).inter_of_isOpen_left (hD y) (hO x)).inter_nhds_nonempty (hU.mem_nhds hx.1)
    have hs (w : E) (hw : w ∈ U ∩ G)
        (hzw : ∀ i, z ∉ affineSpan ℝ (insert w (A i : Set E))) :
        JoinedIn (U ∩ G) w z := by
      apply JoinedIn.of_segment_subset
      intro t ht
      exact ⟨hUC.segment_subset hw.1 hzU ht,
        (hG t).mpr fun i => segment_avoids_affineSubspace ((hG w).mp hw.2 i) (hzw i) ht⟩
    exact (hs x hx (mem_iInter.mp hzx)).trans (hs y hy (mem_iInter.mp hzy)).symm

open scoped Convex in
private theorem frontier_meets_open_convex_off_codimTwo
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type} [Finite ι] (A : ι → AffineSubspace ℝ E)
    (hA : ∀ i, Module.finrank ℝ (A i).direction + 1 < Module.finrank ℝ E)
    {U C : Set E} (hU : IsOpen U) (hUC : Convex ℝ U) (hC : IsClosed C)
    (h₁ : (U ∩ interior C).Nonempty) (h₂ : (U ∩ Cᶜ).Nonempty) :
    ((U ∩ frontier C) \ ⋃ i, (A i : Set E)).Nonempty := by
  classical
  let G := ⋂ i, (A i : Set E)ᶜ
  have hG (x : E) : x ∈ G ↔ x ∉ ⋃ i, (A i : Set E) := by simp [G]
  have hd : Dense G := by
    apply dense_iInter_of_isOpen
    · intro i
      exact (AffineSubspace.closed_of_finiteDimensional _).isOpen_compl
    · intro i
      apply dense_compl_proper_affineSubspace
      intro h
      have hi := hA i
      rw [h, AffineSubspace.direction_top, finrank_top] at hi
      omega
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨x, hxG, hx⟩ := hd.inter_nhds_nonempty ((hU.inter isOpen_interior).mem_nhds ha)
  obtain ⟨y, hyG, hy⟩ := hd.inter_nhds_nonempty ((hU.inter hC.isOpen_compl).mem_nhds hb)
  let X := U \ ⋃ i, (A i : Set E)
  have hxX : x ∈ X := ⟨hx.1, (hG x).mp hxG⟩
  have hyX : y ∈ X := ⟨hy.1, (hG y).mp hyG⟩
  by_contra hn
  have hsub : X ⊆ interior C ∪ Cᶜ := by
    intro z hz
    by_cases hi : z ∈ interior C
    · exact Or.inl hi
    · right
      intro hc
      apply hn
      refine ⟨z, ⟨hz.1, ?_⟩, hz.2⟩
      rw [frontier, hC.closure_eq]
      exact ⟨hc, hi⟩
  have hconn : IsPreconnected X :=
    (isPathConnected_convex_diff_codimTwo A hA hU hUC ⟨a, ha.1⟩).isConnected.isPreconnected
  rcases hconn.subset_or_subset isOpen_interior hC.isOpen_compl
    (Set.disjoint_left.mpr fun _ hi hc => hc (interior_subset hi)) hsub with h | h
  · exact hy.2 (interior_subset (h hyX))
  · exact h hxX (interior_subset hx.2)

private theorem interior_of_local_image_at
    {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {D C : Set E} {f : E → F} (hCD : C ⊆ D) (hcont : ContinuousOn f D)
    (hinj : InjOn f D) {x : E} (hx : x ∈ D)
    (hlocal : ∀ᶠ y in nhds (f x), y ∈ f '' D → y ∈ f '' C)
    (hint : x ∈ interior D) : x ∈ interior C := by
  rw [mem_interior_iff_mem_nhds]
  have h : ∀ᶠ y in nhdsWithin x D, f y ∈ f '' D → f y ∈ f '' C :=
    (hcont x hx).eventually hlocal
  have he : ∀ᶠ y in nhdsWithin x D, y ∈ C := by
    filter_upwards [h, self_mem_nhdsWithin] with y hy hD
    obtain ⟨z, hz, hzy⟩ := hy (mem_image_of_mem _ hD)
    exact hinj (hCD hz) hD hzy ▸ hz
  rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hint)] at he

private theorem affineCut_isClosed {m : ℕ} {D : Set (Coord m)}
    (h : IsAffineCutRegion D) : IsClosed D := by
  obtain ⟨F, _, rfl⟩ := h
  have he : cutRegion ((fun f : Coord m →ᵃ[ℝ] ℝ => ⇑f) '' F) =
      ⋂ f : F, {x | 0 ≤ f.val x} := by
    ext x
    simp [cutRegion]
  rw [he]
  exact isClosed_iInter fun f => isClosed_le continuous_const f.val.continuous_of_finiteDimensional

open scoped Convex in
private theorem finitelyCut_closure_diff {m : ℕ}
    {D B : Set (Coord m)} (hD : IsAffineCutRegion D) (hDC : Convex ℝ D)
    (hB : FinitelyCut B) : FinitelyCut (closure (D \ B)) := by
  classical
  obtain ⟨I, hI, A, hA, rfl⟩ := hB
  choose F hF hAf using hA
  letI (i : I) : Finite (F i) := (hF i).to_subtype
  let G := (i : I) → F i
  let O (g : G) := {x ∈ D | ∀ i, (g i).val x < 0}
  let J := {g : G // (O g).Nonempty}
  let C (g : J) := D ∩ ⋂ i : I, {x | 0 ≤ (-(g.val i).val) x}
  have hOC (g : J) : O g.val ⊆ C g := by
    intro x hx
    exact ⟨hx.1, mem_iInter.mpr fun i => by exact neg_nonneg.mpr (hx.2 i).le⟩
  have hCC (g : J) : IsAffineCutRegion (C g) :=
    affineCut_inter hD (affineCut_iInter _ fun i => affineCut_nonneg (-(g.val i).val))
  have hO (g : G) : O g ⊆ D \ ⋃ i, A i := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    intro hh
    obtain ⟨i, hi⟩ := mem_iUnion.mp hh
    rw [hAf] at hi
    exact (not_lt_of_ge (hi _ (mem_image_of_mem _ (g i).property))) (hx.2 i)
  have hC (g : J) : C g ⊆ closure (O g.val) := by
    intro x hx
    obtain ⟨y, hy⟩ := g.property
    apply closure_mono (show openSegment ℝ x y ⊆ O g.val from ?_)
      (segment_subset_closure_openSegment (left_mem_segment ℝ x y))
    intro z hz
    refine ⟨hDC.segment_subset hx.1 hy.1 (openSegment_subset_segment ℝ x y hz), ?_⟩
    rw [openSegment_eq_image_lineMap] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    intro i
    have hxi : (g.val i).val x ≤ 0 :=
      neg_nonneg.mp (mem_iInter.mp hx.2 i)
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2.le) hxi)
      (mul_neg_of_pos_of_neg ht.1 (hy.2 i))
  refine ⟨J, inferInstance, C, hCC, Set.Subset.antisymm ?_ ?_⟩
  · apply closure_minimal _ (isClosed_iUnion_of_finite fun g => affineCut_isClosed (hCC g))
    intro x hx
    have hfail (i : I) : ∃ f ∈ F i, f x < 0 := by
      have hnot : x ∉ A i := fun h => hx.2 (mem_iUnion.mpr ⟨i, h⟩)
      rw [hAf, cutRegion] at hnot
      simpa only [mem_setOf_eq, forall_mem_image, not_forall, not_le, exists_prop] using hnot
    choose g hg hg' using hfail
    let j : J := ⟨fun i => ⟨g i, hg i⟩, x, hx.1, hg'⟩
    exact mem_iUnion.mpr ⟨j, hOC j ⟨hx.1, hg'⟩⟩
  · exact iUnion_subset fun g => (hC g).trans (closure_mono (hO g.val))

private theorem FiniteLinearOn.extend_zero {m : ℕ}
    {D B : Set (Coord m)} {f : Coord m → ℝ}
    (hD : IsAffineCutRegion D) (hDC : Convex ℝ D) (hB : FinitelyCut B)
    (hBD : B ⊆ D) (hf : FiniteLinearOn B f)
    (hzero : ∀ x ∈ B ∩ closure (D \ B), f x = 0) :
    ∃ H : Coord m → ℝ, FiniteLinearOn D H ∧ EqOn H f B ∧
      ∀ x ∉ B, H x = 0 := by
  classical
  let H (x : Coord m) := if x ∈ B then f x else 0
  have he : EqOn H f B := fun _ hx => if_pos hx
  have hz (x) (hx : x ∉ B) : H x = 0 := if_neg hx
  have hC : FinitelyCut (closure (D \ B)) := finitelyCut_closure_diff hD hDC hB
  have hc : EqOn H (0 : Coord m →ₗ[ℝ] ℝ) (closure (D \ B)) := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact (he hxB).trans (hzero x ⟨hxB, hx⟩)
    · exact hz x hxB
  refine ⟨H, ?_, he, hz⟩
  apply (FiniteLinearOn.union hB hC (hf.congr he.symm)
    ((finiteLinearOn_linear _ 0).congr hc.symm)).mono
  intro x hx
  by_cases hxB : x ∈ B
  · exact Or.inl hxB
  · exact Or.inr (subset_closure ⟨hx, hxB⟩)

private theorem FiniteLinearOn.finitelyCut_preimage {m p : ℕ}
    {D : Set (Coord m)} {B : Set (Coord p)}
    {f : Coord m → Coord p}
    (hf : FiniteLinearOn D f) (hD : FinitelyCut D) (hB : FinitelyCut B) :
    FinitelyCut (D ∩ f ⁻¹' B) := by
  classical
  obtain ⟨I, hI, A, F, hA, hcov, hF⟩ := hf
  obtain ⟨J, hJ, C, hC, hDeq⟩ := hD
  obtain ⟨K, hK, E, hE, hBeq⟩ := hB
  let R (i : I × J × K) := (C i.2.1 ∩ A i.1) ∩ F i.1 ⁻¹' E i.2.2
  refine ⟨I × J × K, inferInstance, R,
    fun i => affineCut_inter (affineCut_inter (hC _) (hA _))
      (affineCut_preimage (hE _) (F i.1).toAffineMap), ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx.1)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hDeq ▸ hx.1)
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hBeq ▸ hx.2)
    refine mem_iUnion.mpr ⟨(i, j, k), ⟨hj, hi⟩, ?_⟩
    change F i x ∈ E k
    rwa [← hF i ⟨hx.1, hi⟩]
  · intro hx
    obtain ⟨⟨i, j, k⟩, ⟨hj, hi⟩, hk⟩ := mem_iUnion.mp hx
    have hxD : x ∈ D := hDeq.symm ▸ mem_iUnion.mpr ⟨j, hj⟩
    refine ⟨hxD, ?_⟩
    show f x ∈ B
    rw [hBeq, hF i ⟨hxD, hi⟩]
    exact mem_iUnion.mpr ⟨k, hk⟩

private theorem FiniteLinearOn.extend_zero_cone {m : ℕ}
    {W : Submodule ℝ (Coord m)}
    {B : Set (Coord m)} {f : Coord m → ℝ}
    (hD : IsAffineCutRegion (W : Set (Coord m))) (hB : FinitelyCut B)
    (hBW : B ⊆ W) (hf : FiniteLinearOn B f) (h0 : 0 ∈ B) (hf0 : f 0 = 0)
    (hBsmul : ∀ (x : Coord m) (r : ℝ), 0 < r → (r • x ∈ B ↔ x ∈ B))
    (hfscale : ∀ x ∈ B, ∀ r : ℝ, 0 < r → f (r • x) = r * f x)
    (hzero : ∀ x ∈ B ∩ closure ((W : Set (Coord m)) \ B), f x = 0) :
    ∃ H : Coord m → ℝ, FiniteLinearOn (W : Set (Coord m)) H ∧
      EqOn H f B ∧ (∀ x ∉ B, H x = 0) ∧ H 0 = 0 ∧
      ∀ x ∈ W, ∀ r : ℝ, 0 < r → H (r • x) = r * H x := by
  obtain ⟨H, hH, he, hz⟩ := hf.extend_zero hD W.convex hB hBW hzero
  refine ⟨H, hH, he, hz, (he h0).trans hf0, ?_⟩
  intro x _ r hr
  by_cases hx : x ∈ B
  · rw [he ((hBsmul x r hr).mpr hx), he hx, hfscale x hx r hr]
  · rw [hz _ (fun h => hx ((hBsmul x r hr).mp h)), hz _ hx, mul_zero]

private theorem plHomeomorphic_radial_charts {m p : ℕ} {P : Complex m} {R : Complex p}
    (hP : IsRadialSection P.space) (hR : IsRadialSection R.space)
    (hneP : P.space.Nonempty) (hneR : R.space.Nonempty)
    (h : PLHomeomorphic P.space R.space) :
    ∃ (f : Coord m → Coord p)
      (g : Coord p → Coord m),
      BijOn f (radialCone P.space) (radialCone R.space) ∧
      BijOn g (radialCone R.space) (radialCone P.space) ∧
      LeftInvOn g f (radialCone P.space) ∧ RightInvOn g f (radialCone R.space) ∧
      FiniteLinearOn (radialCone P.space) f ∧ FiniteLinearOn (radialCone R.space) g ∧
      f 0 = 0 ∧ g 0 = 0 ∧
      (∀ x ∈ radialCone P.space, ∀ r : ℝ, 0 < r → f (r • x) = r • f x) ∧
      (∀ y ∈ radialCone R.space, ∀ r : ℝ, 0 < r → g (r • y) = r • g y) := by
  obtain ⟨K, N, hK, hN, hKS, hNS, hIso⟩ := h
  rw [← hKS] at hP hneP ⊢
  rw [← hNS] at hR hneR ⊢
  obtain ⟨a, b, ha, hb, hba, hab⟩ := simpliciallyIsomorphic_affineMaps hIso
  obtain ⟨f, hf0, hfs, hfl⟩ := affineComplexMap_radialLift hP ha
  obtain ⟨g, hg0, hgs, hgl⟩ := affineComplexMap_radialLift hR hb
  have hba' : LeftInvOn b a K.space := hba
  have hab' : RightInvOn b a N.space := hab
  have ha' : BijOn a K.space N.space :=
    ⟨ha.mapsSpace, hba'.injOn, hab'.surjOn hb.mapsSpace⟩
  have hb' : BijOn b N.space K.space :=
    ⟨hb.mapsSpace, hab'.injOn, hba'.surjOn ha.mapsSpace⟩
  have hf := radialLift_bijOn hR ha' hf0 hfs
  have hg := radialLift_bijOn hP hb' hg0 hgs
  refine ⟨f, g, hf, hg, ?_, ?_, radialLift_finiteLinearOn hK hneP hP f hfl,
    radialLift_finiteLinearOn hN hneR hR g hgl, hf0, hg0, ?_, ?_⟩
  · rintro _ (rfl | ⟨x, hx, r, hr, rfl⟩)
    · change g (f 0) = 0
      rw [hf0, hg0]
    · change g (f (r • x)) = r • x
      rw [hfs x hx r hr, hgs _ (ha.mapsSpace hx) r hr, hba x hx]
  · rintro _ (rfl | ⟨y, hy, r, hr, rfl⟩)
    · change f (g 0) = 0
      rw [hg0, hf0]
    · change f (g (r • y)) = r • y
      rw [hgs y hy r hr, hfs _ (hb.mapsSpace hy) r hr, hab y hy]
  · rintro _ (rfl | ⟨x, hx, s, hs, rfl⟩) r hr
    · simp [hf0]
    · rw [smul_smul, hfs x hx _ (mul_pos hr hs), hfs x hx s hs, smul_smul]
  · rintro _ (rfl | ⟨y, hy, s, hs, rfl⟩) r hr
    · simp [hg0]
    · rw [smul_smul, hgs y hy _ (mul_pos hr hs), hgs y hy s hs, smul_smul]

private theorem finiteLinearOn_of_min_chambers {m : ℕ} {ι : Type}
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : Finset ι) (hM : M.Nonempty) (l : ι → Coord m →ₗ[ℝ] ℝ)
    (f : Coord m → E)
    (h : ∀ i ∈ M, ∃ L : Coord m →ₗ[ℝ] E,
      EqOn f L {x | ∀ j ∈ M, l i x ≤ l j x}) :
    FiniteLinearOn Set.univ f := by
  classical
  choose L hL using h
  let A (i : M) : Set (Coord m) := {x | ∀ j ∈ M, l i x ≤ l j x}
  have hA (i : M) : IsAffineCutRegion (A i) := by
    have he : A i = ⋂ j : M, {x | 0 ≤ (l j - l i).toAffineMap x} := by
      ext x
      simp [A, Subtype.forall, sub_nonneg]
    rw [he]
    exact affineCut_iInter _ fun _ => affineCut_nonneg _
  refine ⟨M, inferInstance, A, fun i => L i i.property, hA, ?_, ?_⟩
  · intro x _
    obtain ⟨i, hi, hmin⟩ := M.exists_min_image (fun i => l i x) hM
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hmin⟩
  · intro i x hx
    exact hL _ i.property hx.2

private theorem projected_face_link_configuration {m : ℕ}
    {L P Q N : Complex m} (hL : L.faces.Finite) (hP : P ≤ L) (hQ : Q ≤ L) (hN : N ≤ L)
    (hUnion : N.faces = P.faces ∪ Q.faces)
    {s : Finset (Coord m)} {o : Coord m}
    {a : Coord m → ℝ} (ha : Barycentric s o a) (hpos : ∀ v ∈ s, 0 < a v)
    (p : Coord m →ₗ[ℝ] Coord m)
    (hp : p.ker = vectorSpan ℝ (s : Set (Coord m))) :
    let φ := fun x => p (x - o)
    ∃ P' Q' N' : Complex m,
      P'.faces.Finite ∧ Q'.faces.Finite ∧ N'.faces.Finite ∧
      P'.space = φ '' linkSpace P s ∧ Q'.space = φ '' linkSpace Q s ∧
      N'.space = φ '' linkSpace N s ∧
      IsRadialSection P'.space ∧ IsRadialSection Q'.space ∧ IsRadialSection N'.space ∧
      N'.space = P'.space ∪ Q'.space ∧
      radialCone (φ '' linkSpace (P ⊓ Q) s) = radialCone P'.space ∩ radialCone Q'.space ∧
      PLHomeomorphic (linkSpace P s) P'.space ∧ PLHomeomorphic (linkSpace N s) N'.space := by
  intro φ
  obtain ⟨eL, hRL⟩ := projectedLink_hullEmbedding ha hpos p hp (le_refl L)
  obtain ⟨eP, hRP⟩ := projectedLink_hullEmbedding ha hpos p hp hP
  obtain ⟨eQ, hRQ⟩ := projectedLink_hullEmbedding ha hpos p hp hQ
  obtain ⟨eN, hRN⟩ := projectedLink_hullEmbedding ha hpos p hp hN
  have heL := eL.imageComplex_space
  have heP := eP.imageComplex_space
  have heQ := eQ.imageComplex_space
  have heN := eN.imageComplex_space
  change eL.imageComplex.space = φ '' linkSpace L s at heL
  change eP.imageComplex.space = φ '' linkSpace P s at heP
  change eQ.imageComplex.space = φ '' linkSpace Q s at heQ
  change eN.imageComplex.space = φ '' linkSpace N s at heN
  have hfin {A : Complex m} (hA : A ≤ L) : (linkComplex A s).faces.Finite :=
    hL.subset fun _ ht => hA ht.1
  have hfi {A : Complex m} (hA : A ≤ L) {g : Coord m → Coord m} (e : HullEmbedding (linkComplex A s) g) :
      e.imageComplex.faces.Finite := by
    rw [e.imageComplex_faces]
    exact (hfin hA).image _
  refine ⟨eP.imageComplex, eQ.imageComplex, eN.imageComplex, hfi hP eP,
    hfi hQ eQ, hfi hN eN, heP, heQ, heN, hRP, hRQ, hRN, ?_, ?_, ?_, ?_⟩
  · have h : linkSpace N s = linkSpace P s ∪ linkSpace Q s := by
      ext x
      simp only [← space_linkComplex, mem_space_iff, mem_union]
      constructor
      · rintro ⟨t, ⟨ht, hdis, hst⟩, hx⟩
        rcases hUnion ▸ hst with hst | hst
        · exact Or.inl ⟨t, ⟨P.down_closed hst Finset.subset_union_right
            (N.nonempty_of_mem_faces ht), hdis, hst⟩, hx⟩
        · exact Or.inr ⟨t, ⟨Q.down_closed hst Finset.subset_union_right
            (N.nonempty_of_mem_faces ht), hdis, hst⟩, hx⟩
      · rintro (⟨t, ⟨ht, hdis, hst⟩, hx⟩ | ⟨t, ⟨ht, hdis, hst⟩, hx⟩)
        · exact ⟨t, show t ∈ (linkComplex N s).faces from
            ⟨(show t ∈ N.faces by rw [hUnion]; exact Or.inl ht), hdis,
              (show s ∪ t ∈ N.faces by rw [hUnion]; exact Or.inl hst)⟩, hx⟩
        · exact ⟨t, show t ∈ (linkComplex N s).faces from
            ⟨(show t ∈ N.faces by rw [hUnion]; exact Or.inr ht), hdis,
              (show s ∪ t ∈ N.faces by rw [hUnion]; exact Or.inr hst)⟩, hx⟩
    rw [heN, heP, heQ, h, Set.image_union]
  · rw [heP, heQ]
    exact projectedLink_cones_inter hP hQ (show InjOn φ (linkSpace L s) from eL.injOn)
      (heL ▸ hRL)
  · rw [heP]
    exact eP.plHomeomorphic (hfin hP)
  · rw [heN]
    exact eN.plHomeomorphic (hfin hN)

private theorem tent_base_transport {m p : ℕ}
    {P Q C B : Set (Coord m)} (hC : C = P ∩ Q)
    {g : Coord m → Coord m × ℝ}
    {b : Coord m → Coord m}
    (hginj : Function.Injective g)
    (hbg : ∀ y ∈ B, g (b y) = (y, 0))
    (himage : g '' C = {z : Coord m × ℝ | z.1 ∈ B ∧ z.2 = 0})
    (f : Coord m → Coord p)
    (hf : InjOn f P) :
    BijOn b B C ∧ InjOn (f ∘ b) B ∧
    (∀ x ∈ Q, x ∈ P → (g x).2 = 0 ∧ (f ∘ b) (g x).1 = f x) ∧
    (∀ x ∈ Q, (g x).2 = 0 → (g x).1 ∈ B → x ∈ P) := by
  have hbm : MapsTo b B C := by
    intro y hy
    obtain ⟨z, hz, heq⟩ := himage.symm.subset (show (y, 0) ∈ _ from ⟨hy, rfl⟩)
    exact (hginj (heq.trans (hbg y hy).symm)) ▸ hz
  have hbi : InjOn b B := by
    intro y hy z hz h
    exact congrArg Prod.fst ((hbg y hy).symm.trans ((congrArg g h).trans (hbg z hz)))
  have hs (x) (hx : x ∈ C) : (g x).1 ∈ B ∧ (g x).2 = 0 :=
    himage.subset (mem_image_of_mem g hx)
  have hinv (x) (hx : x ∈ C) : b (g x).1 = x := by
    have h := hbg _ (hs x hx).1
    exact hginj (h.trans (Prod.ext rfl (hs x hx).2.symm))
  refine ⟨⟨hbm, hbi, fun x hx => ⟨(g x).1, (hs x hx).1, hinv x hx⟩⟩,
    hf.comp hbi (hbm.mono_right (hC.symm ▸ inter_subset_left)), ?_, ?_⟩
  · intro x hx hxP
    have h : x ∈ C := hC.symm ▸ ⟨hxP, hx⟩
    exact ⟨(hs x h).2, congrArg f (hinv x h)⟩
  · intro x _ hx hy
    have h : b (g x).1 ∈ C := hbm hy
    have he := hginj ((hbg _ hy).trans (Prod.ext rfl hx.symm))
    exact (hC ▸ he ▸ h).1

private theorem finitelyCut_isClosed {m : ℕ} {D : Set (Coord m)}
    (h : FinitelyCut D) : IsClosed D := by
  obtain ⟨I, hI, A, hA, rfl⟩ := h
  exact isClosed_iUnion_of_finite fun i => affineCut_isClosed (hA i)

private theorem FiniteLinearOn.continuousOn {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set (Coord m)}
    {f : Coord m → E} (hf : FiniteLinearOn D f) (hD : IsClosed D) :
    ContinuousOn f D := by
  obtain ⟨I, hI, A, F, hA, hcov, hF⟩ := hf
  have hEq : D = ⋃ i, D ∩ A i := by
    rw [← Set.inter_iUnion, Set.inter_eq_left.mpr hcov]
  have h : ContinuousOn f (⋃ i, D ∩ A i) := by
    apply (locallyFinite_of_finite (fun i => D ∩ A i)).continuousOn_iUnion
    · exact fun i => hD.inter (affineCut_isClosed (hA i))
    · intro i
      exact (F i).continuous_of_finiteDimensional.continuousOn.congr (hF i)
  exact hEq.symm ▸ h

private def prefixComplex {m k : ℕ} (L : Complex m)
    (pieces : Fin k → Complex m) (hP : ∀ i, pieces i ≤ L) (a : ℕ) : Complex m :=
  unionWithin L (fun j : {j : Fin k // j.val < a} => pieces j.val) (fun j => hP j.val)

private def cutPlane {E : Type*} [AddCommGroup E] [Module ℝ E] (l : E →ᵃ[ℝ] ℝ) :
    AffineSubspace ℝ E :=
  (affineSpan ℝ ({0} : Set ℝ)).comap l

private theorem mem_cutPlane {E : Type*} [AddCommGroup E] [Module ℝ E]
    (l : E →ᵃ[ℝ] ℝ) (x : E) : x ∈ cutPlane l ↔ l x = 0 := by
  simp [cutPlane, AffineSubspace.mem_comap]

private theorem direction_cutPlane {E : Type*} [AddCommGroup E] [Module ℝ E]
    (l : E →ᵃ[ℝ] ℝ) {x : E} (hx : l x = 0) :
    (cutPlane l).direction = l.linear.ker := by
  ext v
  rw [← (cutPlane l).vadd_mem_iff_mem_direction v ((mem_cutPlane l x).mpr hx), mem_cutPlane,
    AffineMap.map_vadd, hx]
  simp

private theorem cutPlane_inf_codim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (l k : E →ᵃ[ℝ] ℝ) {x : E}
    (hl : l.linear ≠ 0) (hlx : l x = 0) (hkx : k x = 0)
    (hn : l.linear.ker ≠ k.linear.ker) (hk : k.linear ≠ 0) :
    Module.finrank ℝ (cutPlane l ⊓ cutPlane k).direction + 1 < Module.finrank ℝ E := by
  rw [AffineSubspace.direction_inf_of_mem ((mem_cutPlane l x).mpr hlx)
    ((mem_cutPlane k x).mpr hkx), direction_cutPlane l hlx, direction_cutPlane k hkx]
  have h₁ := Module.Dual.finrank_ker_add_one_of_ne_zero hl
  have h₂ := Module.Dual.finrank_ker_add_one_of_ne_zero hk
  have hlt : l.linear.ker ⊓ k.linear.ker < l.linear.ker := by
    refine lt_of_le_of_ne inf_le_left fun h => hn ?_
    apply Submodule.eq_of_le_of_finrank_le
    · exact inf_eq_left.mp h
    · omega
  have hr := Submodule.finrank_lt_finrank_of_lt hlt
  omega

private theorem cutDirection_proportional {E : Type*} [AddCommGroup E] [Module ℝ E]
    (l k : E →ₗ[ℝ] ℝ) (h : l.ker = k.ker) {e : E} (he : l e = 1) (x : E) :
    k x = l x * k e := by
  have hx : x - l x • e ∈ l.ker := by
    simp [LinearMap.mem_ker, he]
  rw [h, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hx
  exact hx

private theorem linear_exists_value_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (l : E →ₗ[ℝ] ℝ) (hl : l ≠ 0) : ∃ e, l e = 1 := by
  have h : ∃ x, l x ≠ 0 := by
    by_contra! h
    exact hl (LinearMap.ext fun x => h x)
  obtain ⟨x, hx⟩ := h
  exact ⟨(l x)⁻¹ • x, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx]⟩

private theorem affineCutFamily_local_side
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Finite ι] (a : ι → E →ᵃ[ℝ] ℝ) {o : E}
    (ho : ∀ i, 0 ≤ a i o) (hstrict : ∃ y, ∀ i, (a i).linear ≠ 0 → 0 < a i y)
    (l : E →ₗ[ℝ] ℝ) (hl : l ≠ 0)
    (hker : ∀ i, a i o = 0 → (a i).linear ≠ 0 → l.ker = (a i).linear.ker) :
    (∀ᶠ z in nhds o, ∀ i, 0 ≤ a i z) ∨
      (∀ᶠ z in nhds o, (∀ i, 0 ≤ a i z) ↔ 0 ≤ l (z - o)) ∨
      (∀ᶠ z in nhds o, (∀ i, 0 ≤ a i z) ↔ l (z - o) ≤ 0) := by
  classical
  obtain ⟨e, he⟩ := linear_exists_value_one l hl
  obtain ⟨y, hy⟩ := hstrict
  have hinactive : ∀ᶠ z in nhds o, ∀ i : {i // 0 < a i o}, 0 ≤ a i.val z := by
    rw [Filter.eventually_all]
    intro i
    exact (show ∀ᶠ z in nhds o, 0 < a i.val z from
      (isOpen_lt continuous_const (a i.val).continuous_of_finiteDimensional).mem_nhds i.property).mono fun _ hz => (show 0 < a i.val _ from hz).le
  have hform (i) (hi : a i o = 0) (z : E) : a i z = (a i).linear (z - o) := by
    change a i z = (a i).linear (z -ᵥ o)
    rw [AffineMap.linearMap_vsub, vsub_eq_sub, hi, sub_zero]
  have hcoef (i) (hi : a i o = 0) (hn : (a i).linear ≠ 0) :
      0 < l (y - o) * (a i).linear e := by
    rw [← cutDirection_proportional _ _ (hker i hi hn) he, ← hform i hi]
    exact hy i hn
  by_cases hactive : ∃ i, a i o = 0 ∧ (a i).linear ≠ 0
  · obtain ⟨i₀, hi₀, hi₀n⟩ := hactive
    have ht : l (y - o) ≠ 0 := by
      intro hz
      simpa [hz] using hcoef i₀ hi₀ hi₀n
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · right; right
      have hc (i) (hi : a i o = 0) (hn : (a i).linear ≠ 0) :
          (a i).linear e < 0 := neg_of_mul_pos_right (hcoef i hi hn) hneg.le
      filter_upwards [hinactive] with z hz
      constructor
      · intro hs
        have h := hs i₀
        rw [hform i₀ hi₀, cutDirection_proportional _ _ (hker i₀ hi₀ hi₀n) he] at h
        exact nonpos_of_mul_nonneg_left h (hc i₀ hi₀ hi₀n)
      · intro hs i
        rcases (ho i).eq_or_lt with hi | hi
        · have hi := hi.symm
          rw [hform i hi]
          by_cases h0 : (a i).linear = 0
          · simp [h0]
          · rw [cutDirection_proportional _ _ (hker i hi h0) he]
            exact mul_nonneg_of_nonpos_of_nonpos hs (hc i hi h0).le
        · exact hz ⟨i, hi⟩
    · right; left
      have hc (i) (hi : a i o = 0) (hn : (a i).linear ≠ 0) :
          0 < (a i).linear e := pos_of_mul_pos_right (hcoef i hi hn) hpos.le
      filter_upwards [hinactive] with z hz
      constructor
      · intro hs
        have h := hs i₀
        rw [hform i₀ hi₀, cutDirection_proportional _ _ (hker i₀ hi₀ hi₀n) he] at h
        exact nonneg_of_mul_nonneg_left h (hc i₀ hi₀ hi₀n)
      · intro hs i
        rcases (ho i).eq_or_lt with hi | hi
        · have hi := hi.symm
          rw [hform i hi]
          by_cases h0 : (a i).linear = 0
          · simp [h0]
          · rw [cutDirection_proportional _ _ (hker i hi h0) he]
            exact mul_nonneg hs (hc i hi h0).le
        · exact hz ⟨i, hi⟩
  · left
    filter_upwards [hinactive] with z hz i
    rcases (ho i).eq_or_lt with hi | hi
    · have hi := hi.symm
      have h0 : (a i).linear = 0 := by
        by_contra hh
        exact hactive ⟨i, hi, hh⟩
      simp [hform i hi, h0]
    · exact hz ⟨i, hi⟩


private theorem affineCutFamily_nhds_of_strict
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Finite ι] (a : ι → E →ᵃ[ℝ] ℝ) {o : E}
    (ho : ∀ i, 0 ≤ a i o) (hs : ∀ i, (a i).linear ≠ 0 → 0 < a i o) :
    ∀ᶠ z in nhds o, ∀ i, 0 ≤ a i z := by
  rw [Filter.eventually_all]
  intro i
  by_cases hi : (a i).linear = 0
  · exact Filter.Eventually.of_forall fun z => by
      have h := (a i).linearMap_vsub z o
      rw [hi, LinearMap.zero_apply, eq_comm, vsub_eq_sub, sub_eq_zero] at h
      rw [h]
      exact ho i
  · exact (show ∀ᶠ z in nhds o, 0 < a i z from
      (isOpen_lt continuous_const (a i).continuous_of_finiteDimensional).mem_nhds (hs i hi)).mono fun z hz => (show 0 < a i z from hz).le

private theorem affineCutFamily_strict_of_interior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a : E →ᵃ[ℝ] ℝ} {C : Set E} {x : E} (hx : x ∈ interior C)
    (hC : ∀ z ∈ C, 0 ≤ a z) (ha : a.linear ≠ 0) : 0 < a x := by
  by_contra! hn
  have h0 := (hC x (interior_subset hx)).antisymm hn
  obtain ⟨e, he⟩ := linear_exists_value_one a.linear ha
  have hcont : Continuous fun r : ℝ => x + r • e := by fun_prop
  have hnear : ∀ᶠ r : ℝ in nhdsWithin 0 (Iio 0), x + r • e ∈ C := by
    have hc : ∀ᶠ r : ℝ in nhds 0, x + r • e ∈ C :=
      hcont.continuousAt.eventually (by simpa using mem_interior_iff_mem_nhds.mp hx)
    exact hc.filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr, hrn⟩ := (hnear.and self_mem_nhdsWithin).exists
  have hh := hC _ hr
  rw [add_comm, ← vadd_eq_add, AffineMap.map_vadd, map_smul, he, smul_eq_mul, mul_one, ← h0,
    vadd_eq_add, add_zero] at hh
  exact (not_lt_of_ge hh) hrn

private theorem frontier_finite_cells_local_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Finite ι] {κ : ι → Type*} [∀ i, Finite (κ i)]
    (a : ∀ i, κ i → E →ᵃ[ℝ] ℝ) (C : ι → Set E) (hC : ∀ i, IsClosed (C i))
    (hcut : ∀ i x, x ∈ C i → ∀ j, 0 ≤ a i j x)
    (hstrict : ∀ i, ∃ y, ∀ j, (a i j).linear ≠ 0 → 0 < a i j y)
    {o : E} (ho : o ∈ frontier (⋃ i, C i))
    (hlocal : ∀ i, o ∈ C i → ∀ᶠ z in nhds o, z ∈ C i ↔ ∀ j, 0 ≤ a i j z)
    (hker : ∀ i j k l, a i j o = 0 → a k l o = 0 → (a i j).linear ≠ 0 →
      (a k l).linear ≠ 0 → (a i j).linear.ker = (a k l).linear.ker) :
    ∃ i, ∀ᶠ z in nhds o, z ∈ (⋃ k, C k) → z ∈ C i := by
  classical
  have hc : IsClosed (⋃ i, C i) := isClosed_iUnion_of_finite hC
  rw [frontier, hc.closure_eq, Set.mem_diff] at ho
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp ho.1
  have himpossible (i) : (∀ᶠ z in nhds o, z ∈ C i) → False := by
    intro h
    exact ho.2 (mem_interior_iff_mem_nhds.mpr (h.mono fun z hz => mem_iUnion.mpr ⟨i, hz⟩))
  have ha : ∃ j, a i₀ j o = 0 ∧ (a i₀ j).linear ≠ 0 := by
    by_contra! hh
    refine himpossible i₀ ?_
    filter_upwards [hlocal i₀ hi₀, affineCutFamily_nhds_of_strict (a i₀) (hcut i₀ o hi₀)
      (fun j hn => lt_of_le_of_ne (hcut i₀ o hi₀ j) (fun he => hn (hh j he.symm)))] with z h₁ h₂
    exact h₁.mpr h₂
  obtain ⟨j₀, hj₀, hj₀n⟩ := ha
  let l := (a i₀ j₀).linear
  let Up := {z : E | 0 ≤ l (z - o)}
  let Down := {z : E | l (z - o) ≤ 0}
  have hside (i) (hi : o ∈ C i) :
      (∀ᶠ z in nhds o, z ∈ C i ↔ z ∈ Up) ∨ (∀ᶠ z in nhds o, z ∈ C i ↔ z ∈ Down) := by
    rcases affineCutFamily_local_side (a i) (hcut i o hi) (hstrict i) l hj₀n
      (fun j hj hn => hker i₀ j₀ i j hj₀ hj hj₀n hn) with h | h | h
    · exact (himpossible i (by
        filter_upwards [hlocal i hi, h] with z hz hz'
        exact hz.mpr hz')).elim
    · left
      filter_upwards [hlocal i hi, h] with z hz hz'
      exact hz.trans hz'
    · right
      filter_upwards [hlocal i hi, h] with z hz hz'
      exact hz.trans hz'
  have hno (i k) (hu : ∀ᶠ z in nhds o, z ∈ C i ↔ z ∈ Up)
      (hd : ∀ᶠ z in nhds o, z ∈ C k ↔ z ∈ Down) : False := by
    apply ho.2
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hu, hd] with z hz hz'
    rcases le_total 0 (l (z - o)) with h | h
    · exact mem_iUnion.mpr ⟨i, hz.mpr h⟩
    · exact mem_iUnion.mpr ⟨k, hz'.mpr h⟩
  have hout (i) (hi : o ∉ C i) : ∀ᶠ z in nhds o, z ∉ C i :=
    (hC i).isOpen_compl.mem_nhds hi
  refine ⟨i₀, ?_⟩
  have habs (i) : ∀ᶠ z in nhds o, z ∈ C i → z ∈ C i₀ := by
    by_cases hi : o ∈ C i
    · rcases hside i₀ hi₀ with h₀ | h₀ <;> rcases hside i hi with h | h
      · filter_upwards [h₀, h] with z hz hz' hi
        exact hz.mpr (hz'.mp hi)
      · exact (hno i₀ i h₀ h).elim
      · exact (hno i i₀ h h₀).elim
      · filter_upwards [h₀, h] with z hz hz' hi
        exact hz.mpr (hz'.mp hi)
    · filter_upwards [hout i hi] with z hz hz'
      exact (hz hz').elim
  filter_upwards [Filter.eventually_all.mpr habs] with z hz hz'
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz'
  exact hz i hi


private theorem linear_injective_of_injOn_interior
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℝ F]
    (g : E →ₗ[ℝ] F) {S : Set E} (hS : (interior S).Nonempty)
    (hg : InjOn g S) : Function.Injective g := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  obtain ⟨x, hx⟩ := hS
  have hc : Continuous fun t : ℝ => x + t • v := by fun_prop
  have hn : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), x + t • v ∈ S := by
    have hnear : ∀ᶠ t : ℝ in nhds 0, x + t • v ∈ S :=
      hc.continuousAt.eventually (by simpa using mem_interior_iff_mem_nhds.mp hx)
    exact hnear.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, hpos⟩ := (hn.and self_mem_nhdsWithin).exists
  have he := hg ht (interior_subset hx) (show g (x + t • v) = g x by simp [show g v = 0 from hv])
  have hz : t • v = 0 := by exact add_right_injective x (he.trans (add_zero x).symm)
  exact (smul_eq_zero.mp hz).resolve_left (ne_of_gt (show 0 < t from hpos))

private theorem finite_affineCells_interior_image
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)]
    (a : ∀ i, κ i → E →ᵃ[ℝ] ℝ) (g : ι → E →ₗ[ℝ] F)
    {D : Set E} {f : E → F} (hf : ContinuousOn f D) (hinj : InjOn f D)
    (hcov : ∀ x ∈ D, ∃ i, ∀ j, 0 ≤ a i j x)
    (hlin : ∀ i x, x ∈ D → (∀ j, 0 ≤ a i j x) → f x = g i x)
    {x : E} (hx : x ∈ interior D) : f x ∈ interior (f '' D) := by
  classical
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨r, hr, hrD⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let S := Metric.closedBall x (r / 2)
  let B := Metric.ball x (r / 2)
  have hr' : 0 < r / 2 := by positivity
  have hS : S ⊆ D := fun z hz => hrD (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt
    (by linarith)))
  have hBS : B ⊆ S := Metric.ball_subset_closedBall
  have hB : IsOpen B := Metric.isOpen_ball
  have hxB : x ∈ B := Metric.mem_ball_self hr'
  have hDCl : closure B = S := closure_ball x hr'.ne'
  let A (i : ι) := {z | ∀ j, 0 ≤ a i j z}
  have hA (i) : IsClosed (A i) := by
    have hEq : A i = ⋂ j, {z | 0 ≤ a i j z} := by ext z; simp [A]
    rw [hEq]
    exact isClosed_iInter fun j => isClosed_le continuous_const (a i j).continuous_of_finiteDimensional
  let J := {i : ι // (interior (S ∩ A i)).Nonempty}
  let J₀ := {i : ι // ¬ (interior (S ∩ A i)).Nonempty}
  let P (i : J) := S ∩ A i.val
  have hP (i : J) : IsClosed (P i) := Metric.isClosed_closedBall.inter (hA i.val)
  have hSP : S = ⋃ i, P i := by
    apply Set.Subset.antisymm _ (iUnion_subset fun i => inter_subset_left)
    suffices h : closure B ⊆ ⋃ i, P i from fun z hz => h (hDCl.symm ▸ hz)
    apply closure_minimal _ (isClosed_iUnion_of_finite hP)
    intro z hz
    by_contra hn
    let U := B ∩ (⋃ i, P i)ᶜ
    have hU : IsOpen U := hB.inter (isClosed_iUnion_of_finite hP).isOpen_compl
    have hG : Dense (⋂ i : J₀, (S ∩ A i.val)ᶜ) := by
      apply dense_iInter_of_isOpen
      · intro i
        exact (Metric.isClosed_closedBall.inter (hA i.val)).isOpen_compl
      · intro i
        exact interior_eq_empty_iff_dense_compl.mp (Set.not_nonempty_iff_eq_empty.mp i.property)
    obtain ⟨z', hz'G, hz'U⟩ := hG.inter_nhds_nonempty (hU.mem_nhds ⟨hz, hn⟩)
    have hz'S := hBS hz'U.1
    obtain ⟨i, hi⟩ := hcov z' (hS hz'S)
    by_cases hp : (interior (S ∩ A i)).Nonempty
    · exact hz'U.2 (mem_iUnion.mpr ⟨⟨i, hp⟩, hz'S, hi⟩)
    · exact (mem_iInter.mp hz'G ⟨i, hp⟩) ⟨hz'S, hi⟩
  have heq (i : J) : EqOn f (g i.val) (P i) := fun z hz => hlin i z (hS hz.1) hz.2
  have hgi (i : J) : Function.Injective (g i.val) :=
    linear_injective_of_injOn_interior _ i.property fun u hu v hv huv =>
      hinj (hS hu.1) (hS hv.1) ((heq i hu).trans (huv.trans (heq i hv).symm))
  have hgs (i : J) : Function.Surjective (g i.val) := by
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq ((LinearEquiv.ofInjective _ (hgi i)).finrank_eq.symm.trans hdim)
  let e (i : J) := (LinearEquiv.ofBijective (g i.val) ⟨hgi i, hgs i⟩).toContinuousLinearEquiv
  let C (i : J) := f '' P i
  have heC (i : J) : C i = (e i).symm ⁻¹' P i := by
    change f '' P i = _
    rw [(heq i).image_eq]
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      change (e i).symm (e i u) ∈ P i
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hu
    · intro hz
      exact ⟨(e i).symm z, hz, (e i).apply_symm_apply z⟩
  have hC (i : J) : IsClosed (C i) := by
    rw [heC]
    exact (hP i).preimage (e i).symm.continuous
  have hCS : f '' S = ⋃ i, C i := by
    exact (congrArg (fun Z => f '' Z) hSP).trans Set.image_iUnion
  let a' (i : J) (j : κ i.val) := (a i.val j).comp (e i).symm.toLinearEquiv.toLinearMap.toAffineMap
  have hCi (i : J) (z : F) (hz : z ∈ C i) (j : κ i.val) : 0 ≤ a' i j z := by
    rw [heC] at hz
    exact hz.2 j
  have hCint (i : J) : (interior (C i)).Nonempty := by
    obtain ⟨z, hz⟩ := i.property
    refine ⟨e i z, mem_interior_iff_mem_nhds.mpr ?_⟩
    rw [heC]
    apply (e i).symm.continuous.continuousAt.preimage_mem_nhds
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using mem_interior_iff_mem_nhds.mp hz
  let U₀ := (f '' Metric.sphere x (r / 2))ᶜ
  have hU₀ : IsOpen U₀ := ((isCompact_sphere _ _).image_of_continuousOn
    (hf.mono (Metric.sphere_subset_closedBall.trans hS))).isClosed.isOpen_compl
  have hxU₀ : f x ∈ U₀ := by
    rintro ⟨z, hz, he⟩
    have heq := hinj (hS (Metric.sphere_subset_closedBall hz)) (hS (hBS hxB)) he
    subst z
    exact hr'.ne' (by simpa [Metric.mem_sphere] using (Metric.mem_sphere.mp hz).symm)
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hU₀.mem_nhds hxU₀)
  let U := Metric.ball (f x) δ
  have hU : IsOpen U := Metric.isOpen_ball
  have hxU : f x ∈ U := Metric.mem_ball_self hδ
  have hCnear (v : F) (hv : v ∈ U) (i : J) (hi : v ∈ C i) : (e i).symm v ∈ B := by
    have hh : (e i).symm v ∈ P i := (heC i).subset hi
    change (e i).symm v ∈ Metric.ball x (r / 2)
    rw [← Metric.closedBall_sdiff_sphere]
    refine ⟨hh.1, fun hz => hδU hv ?_⟩
    exact ⟨(e i).symm v, hz, (heq i hh).trans ((e i).apply_symm_apply v)⟩
  by_contra! hn
  have hnS : f x ∉ interior (⋃ i, C i) := by
    rw [← hCS]
    exact fun h => hn (interior_mono (image_mono hS) h)
  have hcl : IsClosed (⋃ i, C i) := isClosed_iUnion_of_finite hC
  have h₁ : (U ∩ interior (⋃ i, C i)).Nonempty := by
    have hh : (U ∩ ⋃ i, C i).Nonempty := ⟨f x, hxU, hCS ▸ mem_image_of_mem f (hBS hxB)⟩
    obtain ⟨v, hvU, hvC⟩ := hh
    obtain ⟨i, hi⟩ := mem_iUnion.mp hvC
    have hPC (i : J) : Convex ℝ (C i) := by
      rw [heC]
      change Convex ℝ ((e i).symm.toLinearEquiv.toLinearMap ⁻¹' P i)
      apply Convex.linear_preimage
      apply (convex_closedBall _ _).inter
      have hEq : A i.val = ⋂ j, (a i.val j) ⁻¹' Ici 0 := by ext z; simp [A]
      rw [hEq]
      exact convex_iInter fun j => (convex_Ici _).affine_preimage _
    have hv : v ∈ closure (interior (C i)) := by
      rw [(hPC i).closure_interior_eq_closure_of_nonempty_interior (hCint i), (hC i).closure_eq]
      exact hi
    obtain ⟨z, hzU, hzC⟩ := mem_closure_iff_nhds.mp hv U (hU.mem_nhds hvU)
    exact ⟨z, hzU, interior_mono (Set.subset_iUnion C i) hzC⟩
  have h₂ : (U ∩ (⋃ i, C i)ᶜ).Nonempty := by
    by_contra! hh
    apply hnS
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hU.mem_nhds hxU] with z hz
    by_contra hab
    exact (Set.not_nonempty_iff_eq_empty.mpr hh) ⟨z, hz, hab⟩
  let T := Σ i : J, κ i.val
  let l (i : T) := a' i.1 i.2
  let Bad := {p : T × T // (∃ z, l p.1 z = 0 ∧ l p.2 z = 0) ∧
     (l p.1).linear ≠ 0 ∧ (l p.2).linear ≠ 0 ∧ (l p.1).linear.ker ≠ (l p.2).linear.ker}
  let H (p : Bad) := cutPlane (l p.val.1) ⊓ cutPlane (l p.val.2)
  have hH (p : Bad) : Module.finrank ℝ (H p).direction + 1 < Module.finrank ℝ F := by
    obtain ⟨⟨z, hz₁, hz₂⟩, h₁, h₂, h₃⟩ := p.property
    exact cutPlane_inf_codim _ _ h₁ hz₁ hz₂ h₃ h₂
  obtain ⟨v, ⟨hvU, hv⟩, hvbad⟩ :=
    frontier_meets_open_convex_off_codimTwo (E := F) (U := U) (C := ⋃ i, C i)
      H hH hU (convex_ball _ _) hcl h₁ h₂
  have hker (i : J) (j : κ i.val) (k : J) (l' : κ k.val)
      (hj : a' i j v = 0) (hl : a' k l' v = 0) (hjn : (a' i j).linear ≠ 0)
      (hln : (a' k l').linear ≠ 0) : (a' i j).linear.ker = (a' k l').linear.ker := by
    by_contra h
    let p : Bad := ⟨(⟨i, j⟩, ⟨k, l'⟩), ⟨⟨v, hj, hl⟩, hjn, hln, h⟩⟩
    exact hvbad (mem_iUnion.mpr ⟨p, (mem_cutPlane _ _).mpr hj, (mem_cutPlane _ _).mpr hl⟩)
  have hlocal (i : J) (hi : v ∈ C i) : ∀ᶠ z in nhds v, z ∈ C i ↔ ∀ j, 0 ≤ a' i j z := by
    have he := (e i).symm.continuous.continuousAt.preimage_mem_nhds
      (show B ∈ nhds ((e i).symm v) from hB.mem_nhds (hCnear v hvU i hi))
    filter_upwards [he] with z hz
    rw [heC]
    exact ⟨fun h => h.2, fun h => ⟨hBS hz, h⟩⟩
  have hs' (i : J) : ∃ z, ∀ j, (a' i j).linear ≠ 0 → 0 < a' i j z := by
    obtain ⟨z, hz⟩ := hCint i
    exact ⟨z, fun j h => affineCutFamily_strict_of_interior hz (fun _ hz => hCi i _ hz j) h⟩
  obtain ⟨i, hi⟩ := frontier_finite_cells_local_one a' C hC hCi hs' hv hlocal hker
  have hvS : v ∈ f '' S := hCS.symm ▸ hcl.frontier_subset hv
  obtain ⟨z, hz, rfl⟩ := hvS
  have hzB : z ∈ B := by
    change z ∈ Metric.ball x (r / 2)
    rw [← Metric.closedBall_sdiff_sphere]
    exact ⟨hz, fun hh => hδU hvU ⟨z, hh, rfl⟩⟩
  rw [← hCS] at hi
  have hzI := interior_of_local_image_at (show P i ⊆ S from inter_subset_left)
    (hf.mono hS) (hinj.mono hS) hz hi (Metric.ball_subset_interior_closedBall hzB)
  have hopen : IsOpen (e i '' interior (P i)) := (e i).toHomeomorph.isOpenMap _ isOpen_interior
  apply hv.2
  apply mem_interior_iff_mem_nhds.mpr
  have hez : e i z = f z := (heq i (interior_subset hzI)).symm
  filter_upwards [hopen.mem_nhds (show f z ∈ e i '' interior (P i) from ⟨z, hzI, hez⟩)] with q hq
  obtain ⟨t, ht, rfl⟩ := hq
  exact mem_iUnion.mpr ⟨i, t, interior_subset ht, heq i (interior_subset ht)⟩


private theorem FiniteLinearOn.relative_interior_image {m p : ℕ}
    {V : Submodule ℝ (Coord m)} {W : Submodule ℝ (Coord p)}
    (hd : Module.finrank ℝ V = Module.finrank ℝ W)
    {D : Set (Coord m)} {f : Coord m → Coord p}
    (hf : FiniteLinearOn D f) (hclosed : IsClosed D) (hDV : D ⊆ V) (hW : MapsTo f D W) (hi : InjOn f D)
    {x : Coord m} (hx : x ∈ D) (hnear : D ∈ nhdsWithin x V) :
    f '' D ∈ nhdsWithin (f x) W := by
  classical
  have hcont := hf.continuousOn hclosed
  obtain ⟨J, hJ, A, g, hA, hcov, hlin⟩ := hf
  choose I hI hEq using hA
  letI (j : J) : Finite (I j) := (hI j).to_subtype
  obtain ⟨U, hWU⟩ := W.exists_isCompl
  let q := W.projectionOnto U hWU
  let D' := V.subtype ⁻¹' D
  let f' (z : V) : W := q (f z)
  have hf' (z : V) (hz : z ∈ D') : (f' z : Coord p) = f z :=
    congrArg Subtype.val (W.projectionOnto_apply_of_mem_left hWU (hW hz))
  let a (j : J) (i : I j) := i.val.comp V.subtype.toAffineMap
  let g' (j : J) := q.comp ((g j).comp V.subtype)
  have hDx : (⟨x, hDV hx⟩ : V) ∈ interior D' := by
    rw [mem_interior_iff_mem_nhds]
    rw [nhdsWithin_eq_map_subtype_coe (hDV hx)] at hnear
    exact hnear
  have hci : ContinuousOn f' D' :=
    q.continuous_of_finiteDimensional.comp_continuousOn
      (hcont.comp continuous_subtype_val.continuousOn (fun _ h => h))
  have hii : InjOn f' D' := fun y hy z hz he =>
    Subtype.ext (hi hy hz ((hf' y hy).symm.trans ((congrArg Subtype.val he).trans (hf' z hz))))
  have hform (j : J) (z : V) : (∀ i, 0 ≤ a j i z) ↔ (z : Coord m) ∈ A j := by
    rw [hEq, cutRegion]
    simp only [mem_setOf_eq, forall_mem_image]
    change (∀ i : I j, 0 ≤ i.val (z : Coord m)) ↔
      (∀ i ∈ I j, 0 ≤ i (z : Coord m))
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.property⟩
  have hcov' (z : V) (hz : z ∈ D') : ∃ j, ∀ i, 0 ≤ a j i z := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov hz)
    exact ⟨j, (hform j z).mpr hj⟩
  have hlin' (j : J) (z : V) (hz : z ∈ D') (ha : ∀ i, 0 ≤ a j i z) : f' z = g' j z :=
    congrArg q (hlin j ⟨hz, (hform j z).mp ha⟩)
  have h := finite_affineCells_interior_image hd a g' hci hii hcov' hlin' hDx
  rw [mem_interior_iff_mem_nhds] at h
  rw [nhdsWithin_eq_map_subtype_coe (hW hx)]
  have he : (⟨f x, hW hx⟩ : W) = f' ⟨x, hDV hx⟩ := (W.projectionOnto_apply_of_mem_left hWU (hW hx)).symm
  rw [he]
  change Subtype.val ⁻¹' (f '' D) ∈ nhds (f' ⟨x, hDV hx⟩)
  filter_upwards [h] with z hz
  obtain ⟨t, ht, rfl⟩ := hz
  exact ⟨t.val, ht, (hf' t ht).symm⟩


private theorem radial_unique_facet_germ {m : ℕ} {K : Complex m}
    (hK : K.faces.Finite) (hR : IsRadialSection K.space)
    {t u : Finset (Coord m)} (ht : t ∈ K.faces)
    (hstar : ∀ w ∈ K.faces, t ⊆ w → w ⊆ u)
    {x : Coord m} {a : Coord m → ℝ}
    (ha : Barycentric t x a) (hpos : ∀ v ∈ t, 0 < a v) :
    ∀ᶠ y in nhds x, y ∈ radialCone K.space → y ∈ radialRegion u := by
  have hx := K.convexHull_subset_space ht ha.mem_convexHull
  obtain ⟨O, _, hxO, hO⟩ := exists_open_face_star hK ht ha hpos
  let C := ⋃ w : {w ∈ K.faces | ¬ t ⊆ w}, radialRegion w.val
  letI : Finite {w ∈ K.faces | ¬ t ⊆ w} :=
    (hK.subset (fun _ h => h.1 : {w ∈ K.faces | ¬ t ⊆ w} ⊆ K.faces)).to_subtype
  have hC : IsClosed C := isClosed_iUnion_of_finite fun w =>
    affineCut_isClosed (radialRegion_coordinates (radial_simplex_linearIndependent hR w.property.1)
      (K.nonempty_of_mem_faces w.property.1)).1
  have hxC : x ∉ C := by
    intro h
    obtain ⟨w, r, hr, z, hz, rfl⟩ := mem_iUnion.mp h
    have h0 : r ≠ 0 := fun hr => hR.1 (by simpa [hr] using hx)
    have he := (radial_representation_unique hR (K.convexHull_subset_space w.property.1 hz)
      hx (lt_of_le_of_ne hr (Ne.symm h0)) zero_lt_one (by simp)).2
    exact w.property.2 (hO w w.property.1 _ hxO (he ▸ hz))
  filter_upwards [hC.isOpen_compl.mem_nhds hxC] with y hy hyK
  obtain ⟨w, hw, r, hr, z, hz, rfl⟩ := (radialCone_mem_iff_faces ⟨x, hx⟩ y).mp hyK
  by_cases hd : t ⊆ w
  · exact ⟨r, hr, z, convexHull_mono (coe_subset.mpr (hstar w hw hd)) hz, rfl⟩
  · exact (hy (mem_iUnion.mpr ⟨⟨w, hw, hd⟩, r, hr, z, hz, rfl⟩)).elim

private theorem radial_facet_not_nhds {m : ℕ} {K : Complex m}
    (hR : IsRadialSection K.space) {t u : Finset (Coord m)}
    (hu : u ∈ K.faces) (htu : t ⊆ u) (hne : t ≠ u)
    {x : Coord m} (hx : x ∈ convexHull ℝ (t : Set (Coord m))) :
    let V := Submodule.span ℝ (u : Set (Coord m))
    radialRegion u ⊆ V ∧ radialRegion u ∉ nhdsWithin x V ∧
      Module.finrank ℝ V = u.card := by
  classical
  intro V
  let I := Fintype.linearCombination ℝ ((↑) : u → Coord m)
  have hInd := radial_simplex_linearIndependent hR hu
  have hI : Function.Injective I := linearIndependent_iff_injective_fintypeLinearCombination.mp hInd
  obtain ⟨g, hg⟩ := I.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hI)
  obtain ⟨v, hv, hvt⟩ := Finset.not_subset.mp (fun h => hne (Finset.Subset.antisymm htu h))
  let l := (LinearMap.proj ⟨v, hv⟩).comp g
  have hg' (a : u → ℝ) : g (I a) = a := DFunLike.congr_fun hg a
  have hl (w : u) : l w = if w.val = v then 1 else 0 := by
    have hIw : I (Pi.single w 1) = w := by simp [I]
    change g w ⟨v, hv⟩ = _
    have hgw : g w = Pi.single w 1 := by
      calc
        g w = g (I (Pi.single w 1)) := congrArg g hIw.symm
        _ = _ := hg' _
    rw [hgw]
    by_cases h : w.val = v
    · have he : w = ⟨v, hv⟩ := Subtype.ext h
      subst w
      simp
    · have he : ⟨v, hv⟩ ≠ w := fun he => h (congrArg Subtype.val he).symm
      simp [h, Pi.single_eq_of_ne he]
  have hHull : convexHull ℝ (u : Set (Coord m)) ⊆ V :=
    convexHull_min (Submodule.subset_span) V.convex
  have hxV := hHull (convexHull_mono (coe_subset.mpr htu) hx)
  have hzero : l x = 0 := by
    obtain ⟨b, hb⟩ := barycentric_exists hx
    rw [← hb.point, map_sum]
    apply sum_eq_zero
    intro w hw
    rw [map_smul, hl ⟨w, htu hw⟩, if_neg (fun he : w = v => hvt (he ▸ hw)), smul_zero]
  have hnon (z : Coord m) (hz : z ∈ radialRegion u) : 0 ≤ l z := by
    obtain ⟨r, hr, y, hy, rfl⟩ := hz
    obtain ⟨b, hb⟩ := barycentric_exists hy
    rw [map_smul, smul_eq_mul, ← hb.point, map_sum]
    exact mul_nonneg hr (sum_nonneg fun w hw => by
      rw [map_smul, smul_eq_mul, hl ⟨w, hw⟩]
      exact mul_nonneg (hb.nonneg w) (by split <;> norm_num))
  refine ⟨fun z hz => ?_, ?_, ?_⟩
  · obtain ⟨r, _, y, hy, rfl⟩ := hz
    exact V.smul_mem _ (hHull hy)
  · intro hh
    let z (r : ℝ) : V := ⟨x - r • v, V.sub_mem hxV (V.smul_mem r (Submodule.subset_span hv))⟩
    have hc : Continuous z := Continuous.subtype_mk (by fun_prop) _
    have hz0 : z 0 = ⟨x, hxV⟩ := by ext; simp [z]
    rw [nhdsWithin_eq_map_subtype_coe hxV] at hh
    have hh' : ∀ᶠ r : ℝ in nhds 0, (z r : Coord m) ∈ radialRegion u :=
      hc.continuousAt.eventually (hz0.symm ▸ hh)
    obtain ⟨r, hr, hr'⟩ := ((hh'.filter_mono (show nhdsWithin (0 : ℝ) (Ioi 0) ≤ _ from
      nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
    have hn := hnon _ hr
    change 0 ≤ l (x - r • v) at hn
    rw [map_sub, hzero, map_smul, smul_eq_mul, hl ⟨v, hv⟩, if_pos rfl, mul_one] at hn
    exact (not_le_of_gt (show 0 < r from hr')) (by linarith)
  · have h := finrank_span_eq_card hInd
    rw [show (Set.range ((↑) : u → Coord m)) = (u : Set _) from Subtype.range_val] at h
    simpa [V] using h

private theorem radial_chart_at_unique_facet {m p : ℕ} {K : Complex m}
    (hK : K.faces.Finite) (hR : IsRadialSection K.space)
    {t u : Finset (Coord m)} (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (htu : t ⊆ u) (hne : t ≠ u) (hstar : ∀ w ∈ K.faces, t ⊆ w → w ⊆ u)
    (V : Submodule ℝ (Coord p)) (hd : Module.finrank ℝ V = u.card)
    {D : Set (Coord p)} (hDV : D ⊆ V) (hDcl : IsClosed D)
    {f : Coord m → Coord p}
    {g : Coord p → Coord m}
    (hf : MapsTo f (radialCone K.space) D)
    (hg : MapsTo g D (radialCone K.space)) (hgi : InjOn g D)
    (hgf : LeftInvOn g f (radialCone K.space)) (hgL : FiniteLinearOn D g)
    {x : Coord m} {a : Coord m → ℝ}
    (ha : Barycentric t x a) (hpos : ∀ v ∈ t, 0 < a v) :
    D ∉ nhdsWithin (f x) V := by
  intro hdnh
  let U := Submodule.span ℝ (u : Set (Coord m))
  obtain ⟨hU, hUnh, hr⟩ := radial_facet_not_nhds hR hu htu hne ha.mem_convexHull
  have hx := radialCone_contains_space _ (K.convexHull_subset_space ht ha.mem_convexHull)
  let E := D ∩ g ⁻¹' radialRegion u
  have hy : f x ∈ D := hf hx
  have hgC := hgL.continuousOn hDcl
  have hucl := affineCut_isClosed (radialRegion_coordinates (radial_simplex_linearIndependent hR hu)
    (K.nonempty_of_mem_faces hu)).1
  have hEcl : IsClosed E := (hgC.preimage_isClosed_of_isClosed hDcl hucl)
  have hge : ∀ᶠ y in nhdsWithin (f x) D, g y ∈ radialRegion u := by
    have hh := (hgC (f x) hy).eventually
      (show ∀ᶠ z in nhds (g (f x)), z ∈ radialCone K.space → z ∈ radialRegion u by
        rw [hgf hx]
        exact radial_unique_facet_germ hK hR ht hstar ha hpos)
    filter_upwards [hh, self_mem_nhdsWithin] with y hy hy'
    exact hy (hg hy')
  have he : E ∈ nhdsWithin (f x) V := by
    have heq : nhdsWithin (f x) D = nhdsWithin (f x) V :=
      le_antisymm (nhdsWithin_mono _ hDV) (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hdnh))
    rw [← heq]
    filter_upwards [hge, self_mem_nhdsWithin] with y h hy
    exact ⟨hy, h⟩
  have hey : f x ∈ E := by
    refine ⟨hy, ?_⟩
    change g (f x) ∈ radialRegion u
    rw [hgf hx]
    exact ⟨1, zero_le_one, x, convexHull_mono (coe_subset.mpr htu) ha.mem_convexHull,
      one_smul _ _⟩
  have hope := (hgL.mono (inter_subset_left : E ⊆ D)).relative_interior_image
    (hd.trans hr.symm : Module.finrank ℝ V = Module.finrank ℝ U) hEcl
    (fun _ hy => hDV hy.1) (fun _ hy => hU hy.2) (hgi.mono inter_subset_left) hey he
  rw [hgf hx] at hope
  exact hUnh (Filter.mem_of_superset hope (fun _ ⟨_, hy, he⟩ => he ▸ hy.2))


private theorem standard_link_radial_chart {m d : ℕ} {P : Complex m}
    (hd : 2 ≤ d) (hPs : IsRadialSection P.space) (hne : P.space.Nonempty)
    (j : Option (Fin (d + 1))) (h : PLHomeomorphic P.space (standardRadialTarget (d + 1) j)) :
    let D : Set (Coord (d + 1)) :=
      {x ∈ (coordinateSum (d + 1)).ker | ∀ i, j = some i → 0 ≤ x i}
    ∃ (f : Coord m → Coord (d + 1))
      (g : Coord (d + 1) → Coord m),
      BijOn f (radialCone P.space) D ∧ BijOn g D (radialCone P.space) ∧
      LeftInvOn g f (radialCone P.space) ∧ RightInvOn g f D ∧
      FiniteLinearOn (radialCone P.space) f ∧ FiniteLinearOn D g ∧
      f 0 = 0 ∧ g 0 = 0 ∧
      (∀ x ∈ radialCone P.space, ∀ r : ℝ, 0 < r → f (r • x) = r • f x) ∧
      (∀ y ∈ D, ∀ r : ℝ, 0 < r → g (r • y) = r • g y) := by
  intro D
  obtain ⟨R, hR, hRs, hRp, hsub, hcov⟩ := standard_radial_model (show 2 < d + 1 by omega) j
  have hPR := plHomeomorphic_trans h (plHomeomorphic_symm hRp)
  have hneR : R.space.Nonempty := by
    obtain ⟨K, N, _, _, hK, hN, hIso⟩ := hPR
    obtain ⟨f, _, hf, _, _, _⟩ := simpliciallyIsomorphic_affineMaps hIso
    rw [← hK] at hne
    obtain ⟨x, hx⟩ := hne
    exact ⟨f x, hN ▸ hf.mapsSpace hx⟩
  have hD : radialCone R.space = D := by
    apply radialCone_section_eq hsub _ _ hcov
    · exact ⟨Submodule.zero_mem _, fun _ _ => le_rfl⟩
    · intro r hr x hx
      exact ⟨Submodule.smul_mem _ _ hx.1, fun i hi => mul_nonneg hr.le (hx.2 i hi)⟩
  obtain ⟨f, g, hf, hg, hgf, hfg, hfL, hgL, hf0, hg0, hfs, hgs⟩ :=
    plHomeomorphic_radial_charts hPs hRs hne hneR hPR
  rw [hD] at hf hg hfg hgL hgs
  exact ⟨f, g, hf, hg, hgf, hfg, hfL, hgL, hf0, hg0, hfs, hgs⟩


private theorem tent_base_mem_nhdsWithin_of_strict {m : ℕ} {ι : Type*}
    (I : Finset ι) (M : Set ι) (l : ι → Coord m →ₗ[ℝ] ℝ)
    (W : Submodule ℝ (Coord m)) (y : Coord m)
    (hy : ∀ i ∈ I, i ∉ M → 0 < l i y) :
    {x ∈ W | ∀ i ∈ I, i ∉ M → 0 ≤ l i x} ∈ nhdsWithin y W := by
  have hs : ∀ᶠ x in nhds y, ∀ i ∈ I, i ∉ M → 0 ≤ l i x := by
    rw [Filter.eventually_all_finset]
    intro i hi
    by_cases hm : i ∈ M
    · exact Filter.Eventually.of_forall fun _ h => (h hm).elim
    · have ho : IsOpen {x : Coord m | 0 < l i x} :=
        isOpen_lt continuous_const (l i).continuous_of_finiteDimensional
      filter_upwards [ho.mem_nhds (hy i hi hm)] with x hx _
      exact hx.le
  filter_upwards [self_mem_nhdsWithin, hs.filter_mono nhdsWithin_le_nhds] with x hx hcut
  exact ⟨hx, hcut⟩

private theorem tent_height_zero_on_frontier_of_open_positive {E : Type*}
    [TopologicalSpace E] {D B : Set E} {H : E → ℝ}
    (hH : ∀ y ∈ B, 0 ≤ H y)
    (hopen : ∀ y ∈ B, 0 < H y → B ∈ nhdsWithin y D) :
    ∀ y ∈ B ∩ closure (D \ B), H y = 0 := by
  intro y hy
  refine (hH y hy.1).antisymm' (le_of_not_gt fun hh => ?_)
  haveI : Filter.NeBot (nhdsWithin y (D \ B)) := mem_closure_iff_nhdsWithin_neBot.mp hy.2
  have hb : ∀ᶠ z in nhdsWithin y D, z ∈ B := hopen y hy.1 hh
  have hB := hb.filter_mono (nhdsWithin_mono y (Set.diff_subset : D \ B ⊆ D))
  have hs : ∀ᶠ z in nhdsWithin y (D \ B), z ∈ D \ B := self_mem_nhdsWithin
  obtain ⟨z, hzB, hzD⟩ := (hB.and hs).exists
  exact hzD.2 hzB


private theorem shared_ridge_unique_facet {m n : ℕ} {L X Y : Complex m}
    (hn : 0 < n) (hX : X ≤ L) (hY : Y ≤ L)
    (hXp : PureComplex n X) (hYp : PureComplex n Y) (hi : PureComplex (n - 1) (X ⊓ Y))
    (hL : ∀ s ∈ L.faces, s.card = n → (incidentFacets n L s).encard ≤ 2)
    {s} (hsX : s ∈ X.faces) (hsY : s ∈ Y.faces) (hs : s.card = n) :
    ∃ t, incidentFacets n X s = {t} := by
  classical
  have hXY (t) (htX : t ∈ X.faces) (htY : t ∈ Y.faces) (ht : t.card = n + 1) : False := by
    have hh := hi.card_le (show t ∈ (X ⊓ Y).faces from ⟨htX, htY⟩)
    omega
  obtain ⟨u, huY, hsu, hu⟩ := hYp s hsY
  obtain ⟨t, htX, hst, ht⟩ := hXp s hsX
  have htu : t ≠ u := fun e => hXY _ htX (e.symm ▸ huY) ht
  have htop : incidentFacets n L s ⊆ {t, u} := by
    intro v hv
    by_contra hvn
    have h3 : (({v, t, u} : Finset _) : Set _) ⊆ incidentFacets n L s := by
      intro w hw
      change w ∈ ({v, t, u} : Finset _) at hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hv
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨hX htX, hst, ht⟩
      rw [Finset.mem_singleton] at hw
      subst w
      exact ⟨hY huY, hsu, hu⟩
    have hh := (encard_le_encard h3).trans (hL s (hX hsX) hs)
    have hv' : v ≠ t ∧ v ≠ u := by simpa using hvn
    rw [Set.encard_coe_eq_coe_finsetCard] at hh
    have he : ({v, t, u} : Finset _).card = 3 := by simp [hv'.1, hv'.2, htu]
    rw [he] at hh
    norm_num at hh
  have hx : incidentFacets n X s = {t} := by
    ext v
    constructor
    · intro hv
      have he : v ∈ ({t, u} : Set _) := htop ⟨hX hv.1, hv.2⟩
      rcases he with (rfl | he)
      · exact mem_singleton _
      · change v = u at he
        subst v
        exact (hXY _ hv.1 huY hv.2.2).elim
    · rintro rfl
      exact ⟨htX, hst, ht⟩
  exact ⟨t, hx⟩

open scoped Classical in
private theorem HullEmbedding.image_card {m p : ℕ} {K : Complex m}
    {f : Coord m → Coord p} (h : HullEmbedding K f)
    {u : Finset (Coord m)} (hu : u ∈ K.faces) :
    (u.image f).card = u.card := by
  apply Finset.card_image_of_injOn
  exact h.injOn.mono (fun _ hx => K.convexHull_subset_space hu (subset_convexHull ℝ _ hx))

open scoped Classical in
private theorem HullEmbedding.image_subset_iff {m p : ℕ} {K : Complex m}
    {f : Coord m → Coord p} (h : HullEmbedding K f)
    {t u : Finset (Coord m)} (ht : t ∈ K.faces) (hu : u ∈ K.faces) :
    t.image f ⊆ u.image f ↔ t ⊆ u := by
  refine ⟨?_, fun h => Finset.image_mono f h⟩
  intro hh x hx
  obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp (hh (Finset.mem_image_of_mem _ hx))
  have he := h.injOn (K.convexHull_subset_space hu (subset_convexHull ℝ _ hy))
    (K.convexHull_subset_space ht (subset_convexHull ℝ _ hx)) hxy
  exact he ▸ hy

private theorem sdiff_mem_linkComplex {m : ℕ} {K : Complex m}
    {s t : Finset (Coord m)} (ht : t ∈ K.faces) (hst : s ⊆ t)
    (hne : (t \ s).Nonempty) : t \ s ∈ (linkComplex K s).faces := by
  classical
  refine ⟨K.down_closed ht Finset.sdiff_subset hne, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr fun _ hv hw => (Finset.mem_sdiff.mp hw).2 hv
  · rwa [Finset.union_sdiff_of_subset hst]

private theorem linkSpace_nonempty_of_pure {m n : ℕ} {K : Complex m}
    (hK : PureComplex n K) {s : Finset (Coord m)} (hs : s ∈ K.faces)
    (hsc : s.card ≤ n) : (linkSpace K s).Nonempty := by
  classical
  obtain ⟨t, ht, hst, hc⟩ := hK s hs
  have hne : (t \ s).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hst]; omega)
  have hface := sdiff_mem_linkComplex ht hst hne
  obtain ⟨v, hv⟩ := hne
  rw [← space_linkComplex]
  exact ⟨v, (linkComplex K s).convexHull_subset_space hface
    (subset_convexHull ℝ _ hv)⟩

private theorem link_shared_ridge_extension {m n : ℕ} {L P Q : Complex m}
    (hP : P ≤ L) (hQ : Q ≤ L)
    (hp : PureComplex n P) (hq : PureComplex n Q) (hi : PureComplex (n - 1) (P ⊓ Q))
    (hL : ∀ s ∈ L.faces, s.card = n → (incidentFacets n L s).encard ≤ 2)
    {s v : Finset (Coord m)} (hsc : s.card < n)
    (hv : v ∈ (linkComplex (P ⊓ Q) s).faces) :
    ∃ t ∈ (linkComplex P s).faces, ∃ u ∈ (linkComplex P s).faces,
      v ⊆ t ∧ t ⊆ u ∧ t ≠ u ∧ u.card = n + 1 - s.card ∧
      ∀ w ∈ (linkComplex P s).faces, t ⊆ w → w ⊆ u := by
  classical
  obtain ⟨r, hr, hsr, hrc⟩ := hi _ hv.2.2
  have hrc' : r.card = n := by omega
  have hsub : s ⊆ r := Finset.subset_union_left.trans hsr
  obtain ⟨r', huniq⟩ := shared_ridge_unique_facet (by omega) hP hQ hp hq hi hL hr.1 hr.2 hrc'
  have hr' : r' ∈ incidentFacets n P r := by rw [huniq]; exact mem_singleton _
  let t := r \ s
  let u := r' \ s
  have htc : t.card = n - s.card := by rw [card_sdiff_of_subset hsub, hrc']
  have huc : u.card = n + 1 - s.card := by
    rw [card_sdiff_of_subset (hsub.trans hr'.2.1), hr'.2.2]
  have htn : t.Nonempty := card_pos.mp (by omega)
  have hun : u.Nonempty := card_pos.mp (by omega)
  refine ⟨t, sdiff_mem_linkComplex hr.1 hsub htn,
    u, sdiff_mem_linkComplex hr'.1 (hsub.trans hr'.2.1) hun, ?_,
    Finset.sdiff_subset_sdiff_left s hr'.2.1, ?_, huc, ?_⟩
  · intro x hx
    exact Finset.mem_sdiff.mpr ⟨hsr (Finset.mem_union_right _ hx),
      fun hs => Finset.disjoint_left.mp hv.2.1 hs hx⟩
  · intro h
    rw [h] at htc
    omega
  · intro w hw htw x hx
    have hru : r ⊆ s ∪ w := by
      rw [← Finset.union_sdiff_of_subset hsub]
      exact Finset.union_subset_union Finset.Subset.rfl htw
    obtain ⟨z, hz, hwz, hzc⟩ := hp _ hw.2.2
    have hh : z ∈ incidentFacets n P r := ⟨hz, hru.trans hwz, hzc⟩
    rw [huniq] at hh
    change z = r' at hh
    exact Finset.mem_sdiff.mpr ⟨hh ▸ hwz (Finset.mem_union_right _ hx),
      fun hs => Finset.disjoint_left.mp hw.2.1 hs hx⟩


private theorem convexHull_subset_closure_positiveBarycentric {m : ℕ}
    {t : Finset (Coord m)} (ht : t.Nonempty) :
    convexHull ℝ (t : Set (Coord m)) ⊆
      closure {x | ∃ a, Barycentric t x a ∧ ∀ v ∈ t, 0 < a v} := by
  obtain ⟨z, b, hb, hz⟩ := positiveBarycentric_exists ht
  intro x hx
  obtain ⟨a, ha⟩ := barycentric_exists hx
  apply closure_mono (show openSegment ℝ x z ⊆ _ from ?_)
    (segment_subset_closure_openSegment (left_mem_segment ℝ x z))
  rintro y ⟨r, q, hr, hq, hsum, rfl⟩
  let c (v : Coord m) := r * a v + q * b v
  refine ⟨c, ⟨fun v => add_nonneg (mul_nonneg hr.le (ha.nonneg v))
    (mul_nonneg hq.le (hb.nonneg v)), ?_, ?_, ?_⟩, ?_⟩
  · intro v hv
    simp [c, ha.zero_off _ hv, hb.zero_off _ hv]
  · simp only [c, sum_add_distrib, ← mul_sum, ha.mass, hb.mass, mul_one]
    exact hsum
  · simp only [c, add_smul, sum_add_distrib, mul_smul, ← smul_sum,
      ha.point, hb.point]
  · exact fun v hv => add_pos_of_nonneg_of_pos (mul_nonneg hr.le (ha.nonneg v)) (mul_pos hq (hz v hv))

private theorem standardCone_isClosed {p : ℕ} (V : Submodule ℝ (Coord p))
    (j : Option (Fin p)) :
    IsClosed {x ∈ V | ∀ i, j = some i → 0 ≤ x i} := by
  cases j with
  | none => simpa using V.closed_of_finiteDimensional
  | some i =>
    have he : {x ∈ V | ∀ l, some i = some l → 0 ≤ x l} =
        (V : Set (Coord p)) ∩ {x | 0 ≤ x i} := by
      ext x
      simp
    rw [he]
    exact V.closed_of_finiteDimensional.inter
      (isClosed_le continuous_const (continuous_apply i))

private theorem standardCone_boundary {p : ℕ} (V : Submodule ℝ (Coord p))
    (j : Option (Fin p)) {x : Coord p}
    (hx : x ∈ {x ∈ V | ∀ i, j = some i → 0 ≤ x i})
    (hn : {x ∈ V | ∀ i, j = some i → 0 ≤ x i} ∉ nhdsWithin x V) :
    ∃ i, j = some i ∧ x i = 0 := by
  cases j with
  | none => exact (hn (by simpa using (self_mem_nhdsWithin : (V : Set _) ∈ nhdsWithin x V))).elim
  | some i =>
    refine ⟨i, rfl, le_antisymm (le_of_not_gt fun hp => hn ?_) (hx.2 i rfl)⟩
    have hO : IsOpen {y : Coord p | 0 < y i} :=
      isOpen_lt continuous_const (continuous_apply i)
    have hh : ∀ᶠ y in nhds x, 0 < y i := hO.mem_nhds hp
    filter_upwards [self_mem_nhdsWithin, hh.filter_mono nhdsWithin_le_nhds] with y hy hpos
    exact ⟨hy, fun l he => (Option.some.inj he) ▸ hpos.le⟩

private theorem projected_prefix_interface_boundary {m n d : ℕ} {L P Q : Complex m}
    (hLfin : L.faces.Finite) (hPL : P ≤ L) (hQL : Q ≤ L)
    (hp : PureComplex n P) (hq : PureComplex n Q)
    (hi : PureComplex (n - 1) (P ⊓ Q))
    (hL : ∀ s ∈ L.faces, s.card = n → (incidentFacets n L s).encard ≤ 2)
    {s : Finset (Coord m)} (hs : s ∈ (P ⊓ Q).faces) (hsc : s.card < n)
    {φ : Coord m → Coord m}
    (eP : HullEmbedding (linkComplex P s) φ)
    (hR : IsRadialSection eP.imageComplex.space)
    (V : Submodule ℝ (Coord d)) (hd : Module.finrank ℝ V = n + 1 - s.card)
    (j : Option (Fin d))
    {f : Coord m → Coord d}
    {g : Coord d → Coord m}
    (hf : MapsTo f (radialCone eP.imageComplex.space)
      {x ∈ V | ∀ i, j = some i → 0 ≤ x i})
    (hg : BijOn g {x ∈ V | ∀ i, j = some i → 0 ≤ x i}
      (radialCone eP.imageComplex.space))
    (hgf : LeftInvOn g f (radialCone eP.imageComplex.space))
    (hfL : FiniteLinearOn (radialCone eP.imageComplex.space) f)
    (hgL : FiniteLinearOn {x ∈ V | ∀ i, j = some i → 0 ≤ x i} g)
    (hf0 : f 0 = 0)
    (hfs : ∀ x ∈ radialCone eP.imageComplex.space, ∀ r : ℝ, 0 < r → f (r • x) = r • f x) :
    ∃ i, j = some i ∧
      MapsTo f (radialCone (φ '' linkSpace (P ⊓ Q) s))
        (V ⊓ (LinearMap.proj i : Coord d →ₗ[ℝ] ℝ).ker : Submodule ℝ _) := by
  classical
  let K := eP.imageComplex
  let D : Set (Coord d) := {x ∈ V | ∀ i, j = some i → 0 ≤ x i}
  have hDcl : IsClosed D := standardCone_isClosed V j
  have hKfin : K.faces.Finite := by
    rw [eP.imageComplex_faces]
    exact (hLfin.subset (fun _ ht => hPL ht.1) : (linkComplex P s).faces.Finite).image _
  have hKne : K.space.Nonempty := by
    rw [eP.imageComplex_space, space_linkComplex]
    exact (linkSpace_nonempty_of_pure hp hs.1 (by omega)).image _
  have hKcl := finitelyCut_isClosed (finitelyCut_radialCone hKfin hKne hR)
  have hJne : (linkSpace (P ⊓ Q) s).Nonempty :=
    linkSpace_nonempty_of_pure hi hs (by omega)
  have hex (x : Coord m) (hx : x ∈ φ '' linkSpace (P ⊓ Q) s) :
      ∃ t ∈ K.faces, ∃ u ∈ K.faces, t ⊆ u ∧ t ≠ u ∧ u.card = n + 1 - s.card ∧
        (∀ w ∈ K.faces, t ⊆ w → w ⊆ u) ∧ x ∈ convexHull ℝ (t : Set _) := by
    obtain ⟨y, hy, rfl⟩ := hx
    rw [← space_linkComplex] at hy
    obtain ⟨v, hv, hyv⟩ := mem_space_iff.mp hy
    obtain ⟨t, ht, u, hu, hvt, htu, hne, huc, hstar⟩ :=
      link_shared_ridge_extension hPL hQL hp hq hi hL hsc hv
    refine ⟨t.image φ, ?_, u.image φ, ?_, Finset.image_mono φ htu, ?_,
      (eP.image_card hu).trans huc, ?_, ?_⟩
    · rw [eP.imageComplex_faces]; exact mem_image_of_mem _ ht
    · rw [eP.imageComplex_faces]; exact mem_image_of_mem _ hu
    · intro he
      exact hne (Finset.Subset.antisymm htu ((eP.image_subset_iff hu ht).mp he.ge))
    · intro w hw htw
      rw [eP.imageComplex_faces] at hw
      obtain ⟨w, hw, rfl⟩ := hw
      exact Finset.image_mono φ (hstar w hw ((eP.image_subset_iff ht hw).mp htw))
    · rw [← eP.map_hull t ht]
      exact mem_image_of_mem _ (convexHull_mono (coe_subset.mpr hvt) hyv)
  have hpos (t : Finset (Coord m)) (ht : t ∈ K.faces)
      (u : Finset (Coord m)) (hu : u ∈ K.faces)
      (htu : t ⊆ u) (hne : t ≠ u) (hc : u.card = n + 1 - s.card)
      (hstar : ∀ w ∈ K.faces, t ⊆ w → w ⊆ u)
      (x : Coord m) (a : Coord m → ℝ)
      (ha : Barycentric t x a) (ha' : ∀ v ∈ t, 0 < a v) :
      ∃ i, j = some i ∧ f x i = 0 := by
    apply standardCone_boundary V j (hf (radialCone_contains_space _ (K.convexHull_subset_space ht ha.mem_convexHull)))
    exact radial_chart_at_unique_facet hKfin hR ht hu htu hne hstar V (hd.trans hc.symm)
      (fun _ hx => hx.1) hDcl hf hg.mapsTo hg.injOn hgf hgL ha ha'
  obtain ⟨x, hx⟩ := hJne.image φ
  obtain ⟨t, ht, u, hu, htu, hne, hc, hstar, _⟩ := hex x hx
  obtain ⟨z, a, ha, hapos⟩ := positiveBarycentric_exists (K.nonempty_of_mem_faces ht)
  obtain ⟨i, hj, _⟩ := hpos t ht u hu htu hne hc hstar z a ha hapos
  let Z : Submodule ℝ (Coord d) := V ⊓ (LinearMap.proj i).ker
  have hZcl : IsClosed (Z : Set (Coord d)) := Z.closed_of_finiteDimensional
  have hfC : ContinuousOn f (radialCone K.space) := hfL.continuousOn hKcl
  have hcl : IsClosed (radialCone K.space ∩ f ⁻¹' (Z : Set _)) :=
    (hfC.preimage_isClosed_of_isClosed hKcl hZcl)
  have hbase (x) (hx : x ∈ φ '' linkSpace (P ⊓ Q) s) : f x ∈ Z := by
    obtain ⟨t, ht, u, hu, htu, hne, hc, hstar, hxt⟩ := hex x hx
    have hh := convexHull_subset_closure_positiveBarycentric (K.nonempty_of_mem_faces ht) hxt
    have hc' : x ∈ radialCone K.space ∩ f ⁻¹' (Z : Set _) := closure_minimal (by
      rintro y ⟨a, ha, ha'⟩
      have hy := radialCone_contains_space _ (K.convexHull_subset_space ht ha.mem_convexHull)
      obtain ⟨l, hl, hy'⟩ := hpos t ht u hu htu hne hc hstar y a ha ha'
      have he := Option.some.inj (hl.symm.trans hj)
      exact ⟨hy, (hf hy).1, he ▸ hy'⟩) hcl hh
    exact hc'.2
  refine ⟨i, hj, ?_⟩
  rintro x (rfl | ⟨y, hy, r, hr, rfl⟩)
  · rw [hf0]
    exact Z.zero_mem
  · have hyK : y ∈ radialCone K.space := by
      obtain ⟨t, ht, u, hu, htu, hne, hc, hstar, hyt⟩ := hex y hy
      exact radialCone_contains_space _ (K.convexHull_subset_space ht hyt)
    rw [hfs _ hyK r hr]
    exact Z.smul_mem r (hbase _ hy)


private theorem affineCut_submodule {m : ℕ} (V : Submodule ℝ (Coord m)) :
    IsAffineCutRegion (V : Set (Coord m)) := by
  obtain ⟨U, hU⟩ := V.exists_isCompl
  have he : {x | V.projection U hU (x - 0) = x - 0} = (V : Set (Coord m)) := by
    ext x
    change V.projection U hU (x - 0) = x - 0 ↔ x ∈ V
    rw [sub_zero, Submodule.projection_eq_self_iff]
  rw [← he]
  exact isAffineCutRegion_normal_plane 0 (V.projection U hU)

private theorem finitelyCut_of_affineCut {m : ℕ} {D : Set (Coord m)}
    (hD : IsAffineCutRegion D) : FinitelyCut D :=
  ⟨Unit, inferInstance, fun _ => D, fun _ => hD, by ext x; simp⟩

private theorem submodule_subset_of_conic_nhds_zero {m : ℕ}
    {V : Submodule ℝ (Coord m)} {C : Set (Coord m)}
    (h : C ∈ nhdsWithin 0 V)
    (hsmul : ∀ x, ∀ r : ℝ, 0 < r → (r • x ∈ C ↔ x ∈ C)) : (V : Set _) ⊆ C := by
  intro x hx
  let a (r : ℝ) : V := ⟨r • x, V.smul_mem _ hx⟩
  have ha : Continuous a := Continuous.subtype_mk (by fun_prop) _
  have ha0 : a 0 = ⟨0, V.zero_mem⟩ := Subtype.ext (zero_smul _ _)
  rw [nhdsWithin_eq_map_subtype_coe V.zero_mem] at h
  have h' : ∀ᶠ r : ℝ in nhds 0, r • x ∈ C := ha.continuousAt.eventually (ha0.symm ▸ h)
  obtain ⟨r, hr, hr'⟩ := ((h'.filter_mono (show nhdsWithin (0 : ℝ) (Ioi 0) ≤ _ from
    nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  exact (hsmul x r hr').mp hr

private theorem standard_radial_cone_model {d : ℕ} (hd : 2 ≤ d)
    (j : Option (Fin (d + 1))) :
    ∃ R : Complex (d + 1), R.faces.Finite ∧ IsRadialSection R.space ∧
      PLHomeomorphic R.space (standardRadialTarget (d + 1) j) ∧
      radialCone R.space = {x ∈ (coordinateSum (d + 1)).ker | ∀ i, j = some i → 0 ≤ x i} := by
  obtain ⟨R, hR, hRs, hRp, hsub, hcov⟩ := standard_radial_model (show 2 < d + 1 by omega) j
  refine ⟨R, hR, hRs, hRp, radialCone_section_eq hsub ?_ ?_ hcov⟩
  · exact ⟨Submodule.zero_mem _, fun _ _ => le_rfl⟩
  · intro r hr x hx
    exact ⟨Submodule.smul_mem _ _ hx.1, fun i hi => mul_nonneg hr.le (hx.2 i hi)⟩

private theorem radial_tent_complete {m d : ℕ} {P Q K : Complex m} (hd : 2 ≤ d)
    (hP : P.faces.Finite) (hQ : Q.faces.Finite) (hK : K.faces.Finite)
    (hPs : IsRadialSection P.space) (hQs : IsRadialSection Q.space) (hKs : IsRadialSection K.space)
    (hneP : P.space.Nonempty) (hneQ : Q.space.Nonempty)
    (hUnion : K.space = P.space ∪ Q.space)
    (j : Fin (d + 1))
    (F : Coord m → Coord (d + 1))
    (G : Coord (d + 1) → Coord m)
    (W : Submodule ℝ (Coord m)) (hW : Module.finrank ℝ W + 1 = d)
    {ι : Type} (I M : Finset ι) (l : ι → Coord m →ₗ[ℝ] ℝ)
    (g : Coord m → Coord m × ℝ)
    (b : Coord m → Coord m)
    (C₀ : Set (Coord m)) (hC₀ : C₀ = radialCone P.space ∩ radialCone Q.space) :
    let V := (coordinateSum (d + 1)).ker
    let D : Set (Coord (d + 1)) := {x ∈ V | 0 ≤ x j}
    let W' := V ⊓ (LinearMap.proj j : Coord (d + 1) →ₗ[ℝ] ℝ).ker
    let B : Set (Coord m) := {y ∈ W | ∀ i ∈ I, i ∉ M → 0 ≤ l i y}
    let T : Set (Coord m × ℝ) :=
      {z | z.1 ∈ W ∧ 0 ≤ z.2 ∧ ∀ i ∈ I, i ∉ M → z.2 ≤ l i z.1}
    BijOn F (radialCone P.space) D →
    MapsTo G D (radialCone P.space) →
    LeftInvOn G F (radialCone P.space) → RightInvOn G F D →
    FiniteLinearOn (radialCone P.space) F → FiniteLinearOn D G → F 0 = 0 → G 0 = 0 →
    (∀ x ∈ radialCone P.space, ∀ r : ℝ, 0 < r → F (r • x) = r • F x) →
    (∀ y ∈ D, ∀ r : ℝ, 0 < r → G (r • y) = r • G y) →
    MapsTo F C₀ W' →
    Function.Injective g → g '' radialCone Q.space = T →
    g '' C₀ = {z | z.1 ∈ B ∧ z.2 = 0} →
    FiniteLinearOn (radialCone Q.space) g → FiniteLinearOn B b →
    (∀ r : ℝ, 0 < r → ∀ x, g (r • x) = r • g x) →
    (∀ r : ℝ, 0 < r → ∀ y, b (r • y) = r • b y) →
    (∀ y ∈ B, g (b y) = (y, 0)) →
    PLHomeomorphic K.space (stdSimplex ℝ (Fin d)) ∨
      PLHomeomorphic K.space (simplexBoundary (d + 1)) := by
  classical
  intro V D W' B T hF hG hGF hFG hFL hGL hF0 hG0 hFs hGs hFW hgi hgQ hgC hgL hbL hgs hbs hbg
  let ell : Coord (d + 1) →ₗ[ℝ] ℝ := -(LinearMap.proj j)
  have hD : D = {x ∈ V | ell x ≤ 0} := by
    ext x
    simp [D, ell]
  have hF' : BijOn F (radialCone P.space) {x ∈ V | ell x ≤ 0} := hD ▸ hF
  obtain ⟨e₀, he₀, he₀'⟩ := coordinateSum_level hd j
  let e := -e₀
  have he : e ∈ V := V.neg_mem he₀
  have he' : ell e = 1 := by simp [ell, e, he₀']
  have hW' : W' = V ⊓ ell.ker := by
    ext x
    change (x ∈ V ∧ x j = 0) ↔ (x ∈ V ∧ -x j = 0)
    simp
  have hVr : Module.finrank ℝ V = d := by
    simpa [V] using (coordinateSum_ker_finrank (k := d + 1) (by omega))
  have hWW : Module.finrank ℝ W = Module.finrank ℝ W' := by
    have h := finrank_inf_ker_of_level_one ell he he'
    rw [← hW', hVr] at h
    omega
  have hWD : (W' : Set _) ⊆ D := fun x hx => ⟨hx.1, (show x j = 0 from hx.2).ge⟩
  have hgQb : BijOn g (radialCone Q.space) T :=
    ⟨fun _ hx => hgQ ▸ mem_image_of_mem _ hx, hgi.injOn,
      fun _ hx => (hgQ.symm ▸ hx : _ ∈ g '' radialCone Q.space)⟩
  have hgQB (z) (hz : z ∈ T) : z.1 ∈ B :=
    ⟨hz.1, fun i hi hm => hz.2.1.trans (hz.2.2 i hi hm)⟩
  let b' := F ∘ b
  let C := b' '' B
  obtain ⟨hb, hb'i, hshared, hbase⟩ := tent_base_transport hC₀ hgi hbg hgC F hF.injOn
  have hbase' (x) (hx : x ∈ radialCone Q.space) (hx0 : (g x).2 = 0) :
      x ∈ radialCone P.space := hbase x hx hx0 (hgQB _ (hgQb.mapsTo hx))
  have hb'L : FiniteLinearOn B b' := hbL.comp hFL (fun _ hx => (hC₀ ▸ hb.mapsTo hx).1)
  have hb's (x) (hx : x ∈ B) (r : ℝ) (hr : 0 < r) : b' (r • x) = r • b' x := by
    change F (b (r • x)) = r • F (b x)
    rw [hbs r hr, hFs _ (hC₀ ▸ hb.mapsTo hx).1 r hr]
  have hCW : C ⊆ W' := by
    rintro _ ⟨y, hy, rfl⟩
    exact hFW (hb.mapsTo hy)
  have hCW' : b' '' B ⊆ (V ⊓ ell.ker : Set _) := by
    intro x hx
    have h : x ∈ W' := hCW hx
    rw [hW'] at h
    exact ⟨h.1, h.2⟩
  have hb0 : (0 : Coord m) ∈ B :=
    ⟨W.zero_mem, by simp⟩
  have hb'0 : b' 0 = 0 := by
    have h := hbs 2 (by norm_num) 0
    simp only [smul_zero] at h
    have h0 : b 0 = 0 := by
      have h' : (2 : ℝ) • b 0 = b 0 + b 0 := two_smul _ _
      rw [h'] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    change F (b 0) = 0
    rw [h0, hF0]
  have hC0 : 0 ∈ C := ⟨0, hb0, hb'0⟩
  have hBs (x : Coord m) (r : ℝ) (hr : 0 < r) : r • x ∈ B ↔ x ∈ B := by
    have hmem : r • x ∈ W ↔ x ∈ W := by
      refine ⟨fun h => ?_, fun h => W.smul_mem _ h⟩
      simpa only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using W.smul_mem r⁻¹ h
    change (_ ∈ W ∧ _) ↔ (_ ∈ W ∧ _)
    simp only [hmem, map_smul, smul_eq_mul, mul_nonneg_iff_of_pos_left hr]
  have hCs (x : Coord (d + 1)) (r : ℝ) (hr : 0 < r) : r • x ∈ C ↔ x ∈ C := by
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hy' := (hBs (r⁻¹ • y) r hr).mp (by simpa [smul_smul, mul_inv_cancel₀ hr.ne'] using hy)
      refine ⟨r⁻¹ • y, hy', ?_⟩
      rw [hb's _ hy _ (inv_pos.mpr hr), hyx, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨r • y, (hBs y r hr).mpr hy, hb's y hy r hr⟩
  have hBcut : IsAffineCutRegion B := by
    have hEq : B = (W : Set _) ∩ ⋂ i : (↑(I \ M) : Type), {x | 0 ≤ l i.val x} := by
      ext x
      simp [B, Subtype.forall, Finset.mem_sdiff, and_imp]
    rw [hEq]
    exact affineCut_inter (affineCut_submodule W) (affineCut_iInter _ (fun i => affineCut_nonneg (l i.val).toAffineMap))
  have hopen (x) (hx : x ∈ B) (hnear : B ∈ nhdsWithin x W) :
      C ∈ nhdsWithin (b' x) W' :=
    hb'L.relative_interior_image hWW (affineCut_isClosed hBcut) (fun _ hy => hy.1)
      (fun _ hy => hCW (mem_image_of_mem _ hy)) hb'i hx hnear
  have hCeq : C = (W' : Set _) ∩ G ⁻¹' radialCone Q.space := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzC := hb.mapsTo hz
      have hzPQ := hC₀ ▸ hzC
      refine ⟨hFW hzC, ?_⟩
      change G (F (b z)) ∈ radialCone Q.space
      rw [hGF hzPQ.1]
      exact hzPQ.2
    · rintro ⟨hy, hyQ⟩
      have hGD := hG (hWD hy)
      have hyC : G y ∈ C₀ := by rw [hC₀]; exact ⟨hGD, hyQ⟩
      obtain ⟨x, hx, hxy⟩ := hb.surjOn hyC
      exact ⟨x, hx, (congrArg F hxy).trans (hFG (hWD hy))⟩
  have hCcut : FinitelyCut C := by
    rw [hCeq]
    exact (hGL.mono hWD).finitelyCut_preimage (finitelyCut_of_affineCut (affineCut_submodule W'))
      (finitelyCut_radialCone hQ hneQ hQs)
  let v := (LinearMap.fst ℝ (Coord m) ℝ) ∘ g ∘ G
  have hv (x) (hx : x ∈ B) : v (b' x) = x := by
    change (g (G (F (b x)))).1 = x
    rw [hGF (hC₀ ▸ hb.mapsTo hx).1, hbg x hx]
  have hvB : MapsTo v C B := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [hv x hx] using hx
  have hvL : FiniteLinearOn C v :=
    ((hGL.mono (hCW.trans hWD)).comp (hgL.postcomp (LinearMap.fst ℝ _ _)) (fun _ hx => (hCeq ▸ hx).2))
  have hv0 : v 0 = 0 := hb'0 ▸ hv 0 hb0
  have hvs (x) (hx : x ∈ C) (r : ℝ) (hr : 0 < r) : v (r • x) = r • v x := by
    change (g (G (r • x))).1 = r • (g (G x)).1
    rw [hGs _ (hWD (hCW hx)) _ hr, hgs _ hr]
    rfl
  by_cases hN : (I \ M).Nonempty
  · obtain ⟨μ, hμL, hμle, hμeq⟩ := finiteLinearOn_min (I \ M) hN l
    have hμ0 : μ 0 = 0 := by
      obtain ⟨i, _, hi⟩ := hμeq 0
      simpa using hi
    have hμs (x : Coord m) (r : ℝ) (hr : 0 < r) : μ (r • x) = r * μ x := by
      obtain ⟨i, hi, hix⟩ := hμeq x
      obtain ⟨l', hl', hly⟩ := hμeq (r • x)
      apply le_antisymm
      · have h := hμle (r • x) i hi
        rwa [map_smul, smul_eq_mul, ← hix] at h
      · rw [hly, map_smul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hμle x l' hl') hr.le
    have hμnon (x) (hx : x ∈ B) : 0 ≤ μ x := by
      obtain ⟨i, hi, heq⟩ := hμeq x
      rw [heq]
      exact hx.2 i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
    have hT : T = {z | z.1 ∈ B ∧ 0 ≤ z.2 ∧ z.2 ≤ μ z.1} := by
      ext z
      constructor
      · intro hz
        obtain ⟨i, hi, heq⟩ := hμeq z.1
        exact ⟨hgQB z hz, hz.2.1, heq.symm ▸ hz.2.2 i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2⟩
      · exact fun hz => ⟨hz.1.1, hz.2.1, fun i hi hm => hz.2.2.trans (hμle _ _ (Finset.mem_sdiff.mpr ⟨hi, hm⟩))⟩
    let H₀ := μ ∘ v
    have hH₀ : FiniteLinearOn C H₀ := hvL.comp hμL (fun _ _ => Set.mem_univ _)
    have hH₀zero : ∀ x ∈ C ∩ closure ((W' : Set _) \ C), H₀ x = 0 := by
      apply tent_height_zero_on_frontier_of_open_positive (fun _ hx => hμnon _ (hvB hx))
      rintro _ ⟨y, hy, rfl⟩ ht
      change 0 < μ (v (b' y)) at ht
      rw [hv y hy] at ht
      exact hopen y hy (tent_base_mem_nhdsWithin_of_strict I M l W y
        (fun i hi hm => ht.trans_le (hμle y i (Finset.mem_sdiff.mpr ⟨hi, hm⟩))))
    obtain ⟨H, hH, hHagree, hHzero, hH0, hHs⟩ := hH₀.extend_zero_cone
      (affineCut_submodule W') hCcut hCW hC0
      (show H₀ 0 = 0 by change μ (v 0) = 0; rw [hv0, hμ0]) hCs
      (fun x hx r hr => by change μ (v (r • x)) = r * μ (v x); rw [hvs x hx r hr, hμs _ r hr])
      hH₀zero
    obtain ⟨R, hR, hRs, hRp, hRc⟩ := standard_radial_cone_model hd (some j)
    have hRc' : radialCone R.space = {x ∈ V | ell x ≤ 0} := by
      rw [← hD, hRc]
      ext x
      simp [D, V]
    left
    exact plHomeomorphic_trans (radial_tent_glue hP hQ hK hR hPs hQs hKs hRs hneP hneQ
      hUnion V ell he he' μ H hμnon F g hF' hFL hF0 hFs (hT ▸ hgQb) hgL
      (fun x _ r hr => hgs r hr x) b' hb'i hb'L hb's hCW' hshared hbase'
      (fun y hy => (hHagree (mem_image_of_mem b' hy)).trans (congrArg μ (hv y hy)))
      (fun y _ hy => hHzero y hy) hH0 (hW' ▸ hHs) (hW' ▸ hH) hRc') hRp
  · have hNM : ∀ i ∈ I, i ∈ M := fun i hi => by
      by_contra hm
      exact hN ⟨i, Finset.mem_sdiff.mpr ⟨hi, hm⟩⟩
    have hB : B = (W : Set _) := by
      ext x
      exact ⟨fun h => h.1, fun h => ⟨h, fun i hi hm => (hm (hNM i hi)).elim⟩⟩
    have hC : C = (W' : Set _) := by
      apply Set.Subset.antisymm hCW
      apply submodule_subset_of_conic_nhds_zero _ hCs
      rw [← hb'0]
      exact hopen 0 hb0 (hB.symm ▸ self_mem_nhdsWithin)
    have hT : T = {z | z.1 ∈ B ∧ 0 ≤ z.2 ∧ True} := by
      ext z
      exact ⟨fun h => ⟨hgQB z h, h.2.1, trivial⟩,
        fun h => ⟨h.1.1, h.2.1, fun i hi hm => (hm (hNM i hi)).elim⟩⟩
    obtain ⟨f', hf'0, hf's, hf'b, hf'L⟩ := radial_tent_push hP hQ hPs hQs hneP hneQ hUnion V ell he he'
      (fun _ _ => True) (fun _ _ => True) F g hF' hFL hF0 hFs (hT ▸ hgQb) hgL
      (fun x _ r hr => hgs r hr x) b' hb'i hb'L hb's hCW' hshared hbase' (fun _ _ _ => Iff.rfl)
    have htarget : {x ∈ V | ell x ≤ 0} ∪
        {z | planeProjection ell e z ∈ b' '' B ∧ 0 ≤ ell z ∧ True} = (V : Set _) := by
      change _ ∪ {z | planeProjection ell e z ∈ C ∧ 0 ≤ ell z ∧ True} = _
      rw [hC, hW']
      change _ ∪ {z | planeProjection ell e z ∈ (V ⊓ ell.ker : Submodule ℝ _) ∧ 0 ≤ ell z ∧ True} = _
      simpa only [and_true] using (tent_full_base_union (V := V) ell he he')
    obtain ⟨R, hR, hRs, hRp, hRc⟩ := standard_radial_cone_model hd none
    have hRc' : radialCone R.space = (V : Set _) := by
      rw [hRc]
      ext y
      exact ⟨fun hy => hy.1, fun hy => ⟨hy, fun _ h => (show False by cases h).elim⟩⟩
    rw [htarget, ← hRc'] at hf'b
    right
    exact plHomeomorphic_trans (plHomeomorphic_of_radial_FiniteLinearOn hK hR hKs hRs f' hf'0
      (fun x hx r hr => hf's x (radialCone_contains_space _ hx) r hr) hf'b hf'L) hRp


private theorem prefixComplex_step_faces {m k : ℕ} {L : Complex m}
    {pieces : Fin k → Complex m} (hP : ∀ i, pieces i ≤ L) (i : Fin k) :
    (prefixComplex L pieces hP (i.val + 1)).faces =
      (prefixComplex L pieces hP i.val).faces ∪ (pieces i).faces := by
  ext t
  change (t ∈ ⋃ j : {j : Fin k // j.val < i.val + 1}, (pieces j.val).faces) ↔
    (t ∈ ⋃ j : {j : Fin k // j.val < i.val}, (pieces j.val).faces) ∨ t ∈ (pieces i).faces
  constructor
  · intro ht
    obtain ⟨⟨j, hj⟩, ht⟩ := mem_iUnion.mp ht
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
    · exact Or.inl (mem_iUnion.mpr ⟨⟨j, h⟩, ht⟩)
    · exact Or.inr ((Fin.ext h : j = i) ▸ ht)
  · rintro (ht | ht)
    · obtain ⟨⟨j, hj⟩, ht⟩ := mem_iUnion.mp ht
      exact mem_iUnion.mpr ⟨⟨j, by omega⟩, ht⟩
    · exact mem_iUnion.mpr ⟨⟨i, by omega⟩, ht⟩

private theorem linkSpace_prefixComplex_step {m k : ℕ} {L : Complex m}
    {pieces : Fin k → Complex m} (hP : ∀ i, pieces i ≤ L) (i : Fin k)
    (s : Finset (Coord m)) :
    linkSpace (prefixComplex L pieces hP (i.val + 1)) s =
      linkSpace (prefixComplex L pieces hP i.val) s ∪ linkSpace (pieces i) s := by
  classical
  simp only [← space_linkComplex]
  ext x
  simp only [mem_union, mem_space_iff]
  constructor
  · rintro ⟨t, ht, hx⟩
    obtain ⟨htN, hdis, huv⟩ := ht
    rw [prefixComplex_step_faces hP i, mem_union] at huv
    have hn : t.Nonempty :=
      (prefixComplex L pieces hP (i.val + 1)).nonempty_of_mem_faces htN
    rcases huv with h | h
    · exact Or.inl ⟨t, ⟨(prefixComplex L pieces hP i.val).down_closed h Finset.subset_union_right hn, hdis, h⟩, hx⟩
    · exact Or.inr ⟨t, ⟨(pieces i).down_closed h Finset.subset_union_right hn, hdis, h⟩, hx⟩
  · rintro (⟨t, ⟨ht, hdis, huv⟩, hx⟩ | ⟨t, ⟨ht, hdis, huv⟩, hx⟩)
    · exact ⟨t, ⟨(prefixComplex_step_faces hP i).symm ▸ Or.inl ht, hdis,
        (prefixComplex_step_faces hP i).symm ▸ Or.inl huv⟩, hx⟩
    · exact ⟨t, ⟨(prefixComplex_step_faces hP i).symm ▸ Or.inr ht, hdis,
        (prefixComplex_step_faces hP i).symm ▸ Or.inr huv⟩, hx⟩

private theorem linkSpace_empty_of_not_face {m : ℕ} {K : Complex m}
    {s : Finset (Coord m)} (hne : s.Nonempty) (hs : s ∉ K.faces) :
    linkSpace K s = ∅ := by
  classical
  rw [← space_linkComplex]
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨t, ht, _⟩ := mem_space_iff.mp hx
  exact hs (K.down_closed ht.2.2 Finset.subset_union_left hne)

private theorem manifold_prefixComplex_induction {m n k : ℕ} {L : Complex m}
    (hL : L.faces.Finite)
    (hR : ∀ s ∈ L.faces, s.card = n → (incidentFacets n L s).encard ≤ 2)
    {pieces : Fin k → Complex m} (hP : ∀ i, pieces i ≤ L)
    (hq : ∀ i, IsPLManifold n (pieces i))
    (hstep : ∀ i : Fin k, IsPLManifold n (prefixComplex L pieces hP i.val) →
      ∀ s ∈ (prefixComplex L pieces hP i.val ⊓ pieces i).faces, s.card < n →
        HasBallLink n (prefixComplex L pieces hP (i.val + 1)) s ∨
          PLHomeomorphic (linkSpace (prefixComplex L pieces hP (i.val + 1)) s)
            (simplexBoundary (n + 2 - s.card))) :
    ∀ a ≤ k, IsPLManifold n (prefixComplex L pieces hP a) := by
  classical
  intro a
  induction a with
  | zero =>
    intro _
    refine ⟨hL.subset (unionWithin_le _), fun s hs => ?_⟩
    obtain ⟨⟨j, hj⟩, _⟩ := mem_iUnion.mp hs
    omega
  | succ a ih =>
    intro ha
    let i : Fin k := ⟨a, by omega⟩
    have hprev := ih (by omega)
    have hq' := hq i
    let P := prefixComplex L pieces hP a
    let Q := pieces i
    let N := prefixComplex L pieces hP (a + 1)
    have hfaces : N.faces = P.faces ∪ Q.faces := prefixComplex_step_faces hP i
    have hNL : N ≤ L := unionWithin_le _
    have hpur : PureComplex n N := by
      intro s hs
      rw [hfaces, mem_union] at hs
      rcases hs with hs | hs
      · obtain ⟨t, ht, hsub, hc⟩ := (hprev.2 s hs).1
        exact ⟨t, hfaces.symm ▸ Or.inl ht, hsub, hc⟩
      · obtain ⟨t, ht, hsub, hc⟩ := (hq'.2 s hs).1
        exact ⟨t, hfaces.symm ▸ Or.inr ht, hsub, hc⟩
    refine manifold_of_pure_and_lower_links (hL.subset hNL) hpur (subcomplex_ridge_bound hNL hR)
      (fun s hs hsc => ?_)
    have hne := N.nonempty_of_mem_faces hs
    have hlinks : linkSpace N s = linkSpace P s ∪ linkSpace Q s := linkSpace_prefixComplex_step hP i s
    by_cases hPs : s ∈ P.faces
    · by_cases hQs : s ∈ Q.faces
      · exact hstep i hprev s ⟨hPs, hQs⟩ hsc
      · have he : linkSpace N s = linkSpace P s := by rw [hlinks, linkSpace_empty_of_not_face hne hQs, union_empty]
        change HasBallLink n N s ∨ PLHomeomorphic (linkSpace N s) _
        simpa only [HasBallLink, he] using (hprev.2 s hPs).2
    · have hQs : s ∈ Q.faces := (hfaces ▸ hs).resolve_left hPs
      have he : linkSpace N s = linkSpace Q s := by rw [hlinks, linkSpace_empty_of_not_face hne hPs, Set.empty_union]
      change HasBallLink n N s ∨ PLHomeomorphic (linkSpace N s) _
      simpa only [HasBallLink, he] using (hq'.2 s hQs).2

end OMA.Mo159473


open Set OMA.S_mo_159473 OMA.Mo159473 in
theorem OMA.solution : type_of% @OMA.S_mo_159473.main := by
  classical
  intro m n K hK
  rcases n with _ | n
  · exact solve_zero hK
  rcases n with _ | n
  · exact solve_one hK
  let ε : ℝ := ((n : ℝ) + 4)⁻¹
  have hε : 0 < ε := by positivity
  have hsmall : ((↑(n + 1 + 1) : ℝ) + 1) * ε < 1 := by
    dsimp [ε]
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    push_cast
    linarith
  obtain ⟨r, f, F, L, hfi, hfr, hfm, hL, hRef, hspaces, hcover⟩ :=
    exists_threshold_piece_cover hK hε hsmall
  let I := Σₗ i, Fin (F i).count
  letI : Finite I := Finite.of_equiv (Σ i, Fin (F i).count) (Equiv.refl _)
  letI : Fintype I := Fintype.ofFinite I
  let e := Fintype.orderIsoFinOfCardEq I (rfl : Fintype.card I = Fintype.card I)
  let A := fun j : I => thresholdSector K ε (f (ofLex j).1) ((F (ofLex j).1).direction (ofLex j).2)
  let pieces := fun j => regionComplex L (A (e j))
  have hP (j) : pieces j ≤ L := regionComplex_le L _
  have hR := (hRef.pure_ridges (fun s hs => (hK.2 s hs).1)
    (fun s hs hc => ridge_bound_of_manifold hK hs hc)).2
  have hsmall' : (((n + 2 : ℕ) : ℝ) + 1) * ε < 1 := by
    simpa only [Nat.add_assoc] using hsmall
  have hpure (i) : PureComplex (n + 2) (pieces i) :=
    threshold_family_sector_pure hK (hL.1.subset (hP i)) hε hsmall'
      (hfr ▸ mem_range_self _) (F (ofLex (e i)).1) (ofLex (e i)).2 (hspaces (ofLex (e i)))
  have sector (i : Fin (Fintype.card I)) :
    PureComplex (n + 1) (prefixComplex L pieces hP i.val ⊓ pieces i) ∧
    (∀ t ∈ (pieces i).faces, t.card < n + 2 →
      HasBallLink (n + 2) (pieces i) t ∨
        PLHomeomorphic (linkSpace (pieces i) t) (simplexBoundary (n + 4 - t.card))) ∧
    IsPLManifold (n + 1) (prefixComplex L pieces hP i.val ⊓ pieces i) ∧
    HasMarkedCutModel (n + 2) (pieces i) (prefixComplex L pieces hP i.val ⊓ pieces i) := by
    let P := prefixComplex L pieces hP i.val
    have hprefix :
        P.space =
          ⋃ j : {j : I // j < e i}, A j.val := by
      rw [show P.space = ⋃ j : {j // j < i}, (pieces j.val).space from space_unionWithin _]
      ext x
      constructor
      · intro hx
        obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨⟨e j, e.strictMono hj⟩,
          (hspaces (ofLex (e j))).subset hxj⟩
      · intro hx
        obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.mp hx
        have hl : e.symm j < i := e.lt_iff_lt.mp (by simpa only [e.apply_symm_apply] using hj)
        refine mem_iUnion.mpr ⟨⟨e.symm j, hl⟩, ?_⟩
        change x ∈ (regionComplex L (A (e (e.symm j)))).space
        rw [e.apply_symm_apply]
        exact (hspaces (ofLex j)).symm.subset hxj
    have hinterface :
        (P ⊓ pieces i).space =
          (A (e i) ∩ thresholdWall K ε (f (ofLex (e i)).1)) ∪
            ⋃ b : {b : Fin (F (ofLex (e i)).1).count // b < (ofLex (e i)).2},
              thresholdSector K ε (f (ofLex (e i)).1)
                ((F (ofLex (e i)).1).direction (ofLex (e i)).2 ∩ (F (ofLex (e i)).1).direction b.val) := by
      rw [space_inf_eq (show P ≤ L from unionWithin_le _) (hP i), hprefix,
        show (pieces i).space = A (e i) from hspaces (ofLex (e i)), Set.inter_comm]
      exact thresholdSector_prefix_space hK hε hsmall hfi hfr hfm F (ofLex (e i)).1 (ofLex (e i)).2
    let j := (ofLex (e i)).1
    let b := (ofLex (e i)).2
    let s := f j
    have hs : s ∈ K.faces := hfr ▸ mem_range_self j
    have hQ : (pieces i).space = thresholdSector K ε s ((F j).direction b) :=
      hspaces (ofLex (e i))
    have hcut : 0 < 1 - (s.card : ℝ) * ε := by
      have hcard : (s.card : ℝ) ≤ ((n + 2 : ℕ) : ℝ) + 1 := by exact_mod_cast pure_card_le hK hs
      exact sub_pos.mpr ((mul_le_mul_of_nonneg_right hcard hε.le).trans_lt hsmall')
    have hJ : P ⊓ pieces i ≤ pieces i := inf_le_right
    have hfin := hL.1.subset (hP i)
    have hp : 0 < n + 2 := by omega
    change (P ⊓ pieces i).space =
      (thresholdSector K ε s ((F j).direction b) ∩ thresholdWall K ε s) ∪
        ⋃ c : {c : Fin (F j).count // c < b},
          thresholdSector K ε s ((F j).direction b ∩ (F j).direction c.val) at hinterface
    rcases (F j).order with ⟨hcard, hc, hdir⟩ | ⟨M, S, hM, hdir, hmax⟩
    · letI : IsEmpty {c : Fin (F j).count // c < b} := ⟨fun c => by
        have h := c.property
        have hb := b.isLt
        have hc' := c.val.isLt
        change c.val.val < b.val at h
        omega⟩
      rw [hdir b, Set.iUnion_of_empty, union_empty] at hinterface
      apply affine_cappedHull_links hfin hJ hp
        (T := s) (M := s) (s := s) Finset.Subset.rfl Finset.Subset.rfl
        (K.indep hs) hcard (q := 0) (h := ε) hε (fun _ _ => rfl) (fun _ h h' => (h' h).elim)
        (shiftedSectorAffine ε s) (unshiftedSectorAffine ε s)
        (shiftedSectorAffine_leftInverse hcut) (shiftedSectorAffine_rightInverse hcut)
      · rw [hQ, hdir, cappedHull_zero hε.le]
        exact thresholdSector_empty_convexHull hs hε (sub_pos.mp hcut)
      · exact hinterface.trans (threshold_maximal_cappedHull_interface hs hε hcut)
    · obtain ⟨u, hu, hdu, a, ha, hma⟩ := hmax b
      have hdu' := hdu
      have hma' := hma
      rw [hdir b] at hdu' hma'
      obtain ⟨E, hE, hd, hi, hsep, _, hbdd⟩ :=
        thresholdSector_shelling_coordinates hK hu S b hdu' ha hma' hε hsmall'
      have hcard : (s ∪ S.facet b).card = n + 2 + 1 := by
        rw [card_union_of_disjoint hd, S.card_facet]
        have hsu := pure_card_le hK hu.2.2
        rw [card_union_of_disjoint hu.2.1] at hsu
        change s.card + u.card ≤ n + 2 + 1 at hsu
        have hpos := card_pos.mpr ((linkComplex K s).nonempty_of_mem_faces hu)
        change s.card + ((n + 2) - s.card + 1) = n + 2 + 1
        omega
      apply affine_cappedHull_links hfin hJ hp
        (T := s ∪ S.facet b) (M := s ∪ E) (s := s)
        (Finset.union_subset_union Finset.Subset.rfl hE) Finset.subset_union_left
        hi hcard (q := sectorCost ε s (complexWeight (linkComplex K s) a)) (h := ε)
        hε (fun v hv => by simp [sectorCost, hv])
        (fun v hv hvs => by
          have hv' := (Finset.mem_union.mp hv).resolve_left hvs
          simpa [sectorCost, hvs] using hsep v hv')
        (shiftedSectorAffine ε s) (unshiftedSectorAffine ε s)
        (shiftedSectorAffine_leftInverse hcut) (shiftedSectorAffine_rightInverse hcut)
      · rw [hQ, hdir]
        exact thresholdSector_eq_shifted_cappedHull hu hdu' hd ha hma' hε hcut
      · apply threshold_marked_cappedHull_interface hu hdu' hd hE ha hma' hε hcut
        intro x
        rw [hinterface]
        simp only [hdir]
        exact hbdd x
  have hQman (i : Fin (Fintype.card I)) : IsPLManifold (n + 2) (pieces i) :=
    manifold_of_pure_and_lower_links (hL.1.subset (hP i)) (hpure i)
      (subcomplex_ridge_bound (hP i) hR) (sector i).2.1
  have hBoundary (i : Fin (Fintype.card I)) :
      (prefixComplex L pieces hP i.val ⊓ pieces i).space ⊆
        manifoldBoundary (n + 2) (prefixComplex L pieces hP i.val) ∩
          manifoldBoundary (n + 2) (pieces i) :=
    boundary_of_pure_interface (by omega) (unionWithin_le _) (hP i)
      (unionWithin_pure _ (fun j => hpure j.val)) (hpure i) (sector i).1 hR
  have hPrefixes : ∀ a ≤ Fintype.card I, IsPLManifold (n + 2) (prefixComplex L pieces hP a) := by
    apply manifold_prefixComplex_induction hL.1 hR hP hQman
    intro i hPrev s hs hsc
    let P := prefixComplex L pieces hP i.val
    let Q := pieces i
    let N := prefixComplex L pieces hP (i.val + 1)
    have hPL : P ≤ L := unionWithin_le _
    have hQL : Q ≤ L := hP i
    have hNL : N ≤ L := unionWithin_le _
    have hJ := (sector i).2.2.1
    have hB := hBoundary i
    obtain ⟨ι, hι, A, cuts, marked, hdim, hCuts, hJcuts, hDirections⟩ := (sector i).2.2.2
    letI : Fintype ι := hι
    obtain ⟨o, a, p, W, I₀, M, g, b, ha, hpos, hker, hginj, hgQ, hgJ, hgs,
      hbg, hbs, hbl, hM, hW, hgl⟩ :=
      affineCut_projected_tent (hL.1.subset hQL) (show P ⊓ Q ≤ Q from inf_le_right)
        A hdim cuts marked hCuts hJcuts hDirections hs
    obtain ⟨P', Q', N', hP'fin, hQ'fin, hN'fin, hP'space, hQ'space, hN'space,
      hP'rad, hQ'rad, hN'rad, hUnion, hInter, hP'pl, hN'pl⟩ :=
      projected_face_link_configuration hL.1 hPL hQL hNL (prefixComplex_step_faces hP i) ha hpos p hker
    rw [← hQ'space] at hgQ
    have hgQb := BijOn.mk (Set.mapsTo_image g (radialCone Q'.space))
      (hginj.injOn : InjOn g (radialCone Q'.space)) (Set.surjOn_image g (radialCone Q'.space))
    rw [hgQ] at hgQb
    have hgf := (finiteLinearOn_of_min_chambers M hM (fun u => (cuts u).linear) g hgl).mono
      (Set.subset_univ (radialCone Q'.space))
    have hbf := finiteLinearOn_of_min_chambers M hM (fun u => (cuts u).linear) b hbl
    have hPstandard := (hPrev.2 s hs.1).2
    have hPrevPure : PureComplex (n + 2) P := fun t ht => (hPrev.2 t ht).1
    let d := n + 2 + 1 - s.card
    have hd : 2 ≤ d := by dsimp [d]; omega
    have hV : Module.finrank ℝ (coordinateSum (d + 1)).ker = d := by
      simpa using (coordinateSum_ker_finrank (k := d + 1) (by omega))
    have hd' : d + 1 = n + 4 - s.card := by dsimp [d]; omega
    have hPne : P'.space.Nonempty := by
      rw [hP'space]
      exact (linkSpace_nonempty_of_pure hPrevPure hs.1 (by omega)).image _
    have hQne : Q'.space.Nonempty := by
      rw [hQ'space]
      exact (linkSpace_nonempty_of_pure (hpure i) hs.2 (by omega)).image _
    have hshape : ∃ j : Option (Fin (d + 1)),
        PLHomeomorphic P'.space (standardRadialTarget (d + 1) j) := by
      rcases hPstandard with hb | hSphere
      · refine ⟨some 0, ?_⟩
        have h := plHomeomorphic_trans (plHomeomorphic_symm hP'pl) hb.2
        simpa [HasBallLink, standardRadialTarget, d] using h
      · refine ⟨none, ?_⟩
        have h := plHomeomorphic_trans (plHomeomorphic_symm hP'pl) hSphere
        change PLHomeomorphic P'.space (simplexBoundary (d + 1))
        rwa [hd']
    obtain ⟨j, hj⟩ := hshape
    obtain ⟨F, G, hF, hG, hGF, hFG, hFL, hGL, hF0, hG0, hFs, hGs⟩ :=
      standard_link_radial_chart hd hP'rad hPne j hj
    let V := (coordinateSum (d + 1)).ker
    let D : Set (Coord (d + 1)) := {x ∈ V | ∀ l, j = some l → 0 ≤ x l}
    change BijOn F (radialCone P'.space) D at hF
    change BijOn G D (radialCone P'.space) at hG
    change RightInvOn G F D at hFG
    change FiniteLinearOn D G at hGL
    change ∀ y ∈ D, ∀ r : ℝ, 0 < r → G (r • y) = r • G y at hGs
    obtain ⟨eP, heRad⟩ := projectedLink_hullEmbedding ha hpos p hker hPL
    have heP : eP.imageComplex.space = P'.space := by
      rw [eP.imageComplex_space, space_linkComplex, hP'space] <;> rfl
    have hboundary :
        ∃ l, j = some l ∧ MapsTo F
          (radialCone ((fun x => p (x - o)) '' linkSpace (P ⊓ Q) s))
          (V ⊓ (LinearMap.proj l : Coord (d + 1) →ₗ[ℝ] ℝ).ker : Submodule ℝ _) := by
      have h := projected_prefix_interface_boundary (f := F) (g := G) hL.1 hPL hQL hPrevPure (hpure i)
        (show PureComplex (n + 2 - 1) (P ⊓ Q) from (sector i).1) hR hs hsc eP heRad V hV j
      rw [heP] at h
      exact h hF.mapsTo hG hGF hFL hGL hF0 hFs
    obtain ⟨l, rfl, hbound⟩ := hboundary
    have hEqD : D = {x ∈ V | 0 ≤ x l} := by
      ext x
      simp [D]
    rw [hEqD] at hF hG hFG hGL hGs
    have hG' := hG.mapsTo
    have hOut := radial_tent_complete hd hP'fin hQ'fin hN'fin hP'rad hQ'rad hN'rad
      hPne hQne hUnion l F G W hW I₀ M (fun u => (cuts u).linear) g b _ hInter
      hF hG' hGF hFG hFL hGL hF0 hG0 hFs hGs hbound hginj hgQ hgJ hgf (hbf.mono (Set.subset_univ _)) hgs hbs hbg
    rcases hOut with hball | hSphere
    · left
      exact ⟨hsc.le, plHomeomorphic_trans hN'pl hball⟩
    · right
      rw [← hd']
      exact plHomeomorphic_trans hN'pl hSphere
  refine ⟨L, Fintype.card I, pieces, hL, hP, ?_, ?_, ?_⟩
  · rw [← hcover]
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨ofLex (e j), hj⟩
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨e.symm (toLex j), ?_⟩
      change x ∈ (regionComplex L (A (e (e.symm (toLex j))))).space
      rw [e.apply_symm_apply]
      exact hj
  · intro i
    refine ⟨prefixComplex L pieces hP i.val, unionWithin_le _, space_unionWithin _, ?_⟩
    exact ⟨hPrefixes i.val i.isLt.le, hQman i, hBoundary i, by simpa using (sector i).2.2.1⟩
  · intro i
    rw [show (pieces i).space = A (e i) from hspaces (ofLex (e i))]
    exact (F (ofLex (e i)).1).carrier (ofLex (e i)).2
