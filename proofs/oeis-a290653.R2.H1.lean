import OMAReductions.R_oeis_a290653_R2

/-!
# The common orientation frame of an equilateral dissection

A nonvertex contact yields a common edge direction by convex separation.
Two equilateral frames sharing one direction are signed dilates up to
translation. A finite closed-cover argument propagates this relation across
the punctured outer interior, and a boundary contact fixes the outer frame.

Credit: @csjune
-/

open Set MeasureTheory OMA.S_oeis_a290653

namespace TriangleContacts

private lemma proper_line (x y : Plane) : line[ℝ,x,y] ≠ ⊤ := by
  intro h
  have dim := (collinear_pair ℝ x y).finrank_le_one
  rw [← direction_affineSpan, h] at dim
  rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at dim
  omega

/-- Any two points of an open convex planar set avoiding a given finite set
can be joined inside the set by a broken line avoiding those points. -/
theorem joined_away {U : Set Plane} (ho : IsOpen U) (hc : Convex ℝ U)
    (V : Finset Plane) {x y : Plane} (hx : x ∈ U \ (V : Set Plane))
    (hy : y ∈ U \ (V : Set Plane)) : JoinedIn (U \ (V : Set Plane)) x y := by
  classical
  let blocked (t : Plane) : Set Plane := ⋃ v : (V : Set Plane), (line[ℝ,t,v.val] : Set Plane)
  have null (t : Plane) : volume (blocked t) = 0 := measure_iUnion_null fun v =>
    Measure.addHaar_affineSubspace volume _ (proper_line t v.val)
  have pos := ho.measure_pos volume (Set.nonempty_of_mem hx.1)
  have outside : ¬ U ⊆ blocked x ∪ blocked y := fun h => pos.ne'
    (measure_mono_null h (measure_union_null (null x) (null y)))
  obtain ⟨z, hz, havoid⟩ := Set.not_subset.mp outside
  have path (t : Plane) (ht : t ∈ U \ (V : Set Plane)) (good : z ∉ blocked t) :
      JoinedIn (U \ (V : Set Plane)) t z := by
    apply JoinedIn.of_segment_subset
    intro v hv
    refine ⟨hc.segment_subset ht.1 hz hv, ?_⟩
    intro hvV
    have col := (mem_segment_iff_wbtw.mp hv).collinear
    have ne : t ≠ v := fun eq => ht.2 (eq ▸ hvV)
    have hit : z ∈ line[ℝ,t,v] :=
      col.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) ne
    exact good (Set.mem_iUnion.mpr ⟨⟨v,hvV⟩,hit⟩)
  exact (path x hx fun h => havoid (Or.inl h)).trans (path y hy fun h => havoid (Or.inr h)).symm

/-- A property passed across every nonvertex contact propagates to all members
of a finite closed cover, provided each one meets the punctured region. -/
theorem propagate {ι : Type*} [Finite ι] {U : Set Plane} (ho : IsOpen U) (hc : Convex ℝ U)
    (V : Finset Plane) (T : ι → Set Plane) (closed : ∀ i, IsClosed (T i))
    (cover : U ⊆ ⋃ i, T i) (meets : ∀ i, ((U \ (V : Set Plane)) ∩ T i).Nonempty)
    (P : ι → Prop) (step : ∀ i j, ∀ z ∈ U \ (V : Set Plane), z ∈ T i → z ∈ T j → P i → P j)
    {i j : ι} (hi : P i) : P j := by
  classical
  by_contra hj
  let D := U \ (V : Set Plane)
  obtain ⟨x, hx, hxi⟩ := meets i
  obtain ⟨y, hy, hyj⟩ := meets j
  have connected : IsPathConnected D := ⟨x,hx,fun t ht => joined_away ho hc V hx ht⟩
  let yes := ⋃ k : {k // P k}, T k.val
  let no := ⋃ k : {k // ¬ P k}, T k.val
  have left : IsClosed yes := isClosed_iUnion_of_finite fun k => closed k.val
  have right : IsClosed no := isClosed_iUnion_of_finite fun k => closed k.val
  have covered : D ⊆ yes ∪ no := by
    intro z hz
    obtain ⟨k, ht⟩ := Set.mem_iUnion.mp (cover hz.1)
    by_cases hk : P k
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨k,hk⟩,ht⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k,hk⟩,ht⟩)
  obtain ⟨z, hz, za, zb⟩ := isPreconnected_closed_iff.mp connected.isConnected.isPreconnected
    yes no left right covered ⟨x,hx,Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩⟩
      ⟨y,hy,Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hyj⟩⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp za
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp zb
  exact b.prop (step a.val b.val z hz ha hb a.prop)

/-- Positive side length forces full affine dimension, including for real vertices. -/
theorem triangle_facts {s : ℝ} {T : Set Plane} (h : IsEquilateralTriangle s T) :
    IsClosed T ∧ Convex ℝ T ∧ (interior T).Nonempty := by
  obtain ⟨hs,p,q,r,hpq,hqr,hrp,rfl⟩ := h
  refine ⟨(Set.toFinite _).isClosed_convexHull ℝ,convex_convexHull _ _,?_⟩
  have hi : AffineIndependent ℝ ![p,q,r] := affineIndependent_iff_not_collinear_set.mpr (by
    intro col
    have hpr := (dist_comm p r).trans hrp
    have hqp := (dist_comm q p).trans hpq
    have hrq := (dist_comm r q).trans hqr
    rcases col.wbtw_or_wbtw_or_wbtw with w|w|w <;>
      have eq := dist_add_dist_eq_iff.mpr w <;> linarith)
  have span := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  simp_rw [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq] at span
  exact span

/-- For an actual dissection the graph joining tiles at nonvertex contacts in
the outer interior is connected.  The finite exceptional set may be chosen freely. -/
theorem dissection_propagate {n : ℕ} {L : ℝ} {S : Set Plane} {s : Fin n → ℕ}
    {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (tiles : ∀ i, IsEquilateralTriangle (s i : ℝ) (T i)) (union_eq : ⋃ i, T i = S)
    (V : Finset Plane) (P : Fin n → Prop)
    (step : ∀ i j, ∀ z ∈ interior S \ (V : Set Plane), z ∈ T i → z ∈ T j → P i → P j)
    {i j : Fin n} (hi : P i) : P j := by
  classical
  have incl (k : Fin n) : T k ⊆ S := union_eq ▸ Set.subset_iUnion T k
  apply propagate isOpen_interior (triangle_facts outer).2.1.interior V T
    (fun k => (triangle_facts (tiles k)).1) (union_eq.symm ▸ interior_subset) _ P step hi
  intro k
  have pos := isOpen_interior.measure_pos volume (triangle_facts (tiles k)).2.2
  have outside : ¬ interior (T k) ⊆ (V : Set Plane) := fun h => pos.ne'
    (measure_mono_null h (V.finite_toSet.measure_zero _))
  obtain ⟨z,hz,hv⟩ := Set.not_subset.mp outside
  exact ⟨z,⟨interior_mono (incl k) hz,hv⟩,interior_subset hz⟩

/-- A nonvertex maximizer in a polytope forces two distinct vertices on its
supporting hyperplane.  No generic-position assumption is needed. -/
theorem exposed_vertices {A : Set Plane} {z : Plane} (hz : z ∈ convexHull ℝ A)
    (nonvertex : z ∉ A) (f : StrongDual ℝ Plane) (bound : ∀ x ∈ A, f x ≤ f z) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ f x = f z ∧ f y = f z := by
  classical
  have reaches : ∃ u ∈ A, f u = f z := by
    by_contra! none
    have low : Convex ℝ {x : Plane | f x < f z} := (convex_Iio _).linear_preimage f.toLinearMap
    have hzlow := convexHull_min (fun x hx => (bound x hx).lt_of_ne (none x hx)) low hz
    exact (lt_irrefl (f z)) hzlow
  obtain ⟨u,hu,hfu⟩ := reaches
  by_contra! one
  let K : Set Plane := {x | f x < f z ∨ x = u}
  have convexK : Convex ℝ K := by
    apply convex_iff_openSegment_subset.mpr
    rintro x (hx|rfl) y (hy|rfl) _ ⟨a,b,ha,hb,hab,rfl⟩
    · left
      simp only [map_add, map_smul, smul_eq_mul]
      nlinarith [congrArg (fun t : ℝ => t * f z) hab, mul_pos ha (sub_pos.mpr hx),
        mul_pos hb (sub_pos.mpr hy)]
    · left
      simp only [map_add, map_smul, smul_eq_mul, hfu]
      nlinarith [congrArg (fun t : ℝ => t * f z) hab, mul_pos ha (sub_pos.mpr hx)]
    · left
      simp only [map_add, map_smul, smul_eq_mul, hfu]
      nlinarith [congrArg (fun t : ℝ => t * f z) hab, mul_pos hb (sub_pos.mpr hy)]
    · right
      rw [← add_smul,hab,one_smul]
  have sub : A ⊆ K := by
    intro x hx
    rcases (bound x hx).lt_or_eq with lt|eq
    · exact Or.inl lt
    · exact Or.inr (by
        by_contra h
        exact one u hu x hx (Ne.symm h) hfu eq)
  rcases convexHull_min sub convexK hz with lt|eq
  · exact (lt_irrefl _) lt
  · exact nonvertex (eq ▸ hu)

/-- Nonzero functionals constant on a line between distinct vertices.
For a triangle these encode precisely its three unoriented edge directions. -/
def edgeNormals (V : Set Plane) : Set (StrongDual ℝ Plane) :=
  {f | f ≠ 0 ∧ ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ f x = f y}

/-- Distinct tiles meeting away from both vertex sets have parallel edges. -/
theorem contact_normal {A B VA VB : Set Plane} {z : Plane}
    (ha : A = convexHull ℝ VA) (hb : B = convexHull ℝ VB)
    (ia : (interior A).Nonempty) (ib : (interior B).Nonempty)
    (dis : Disjoint (interior A) (interior B)) (za : z ∈ A) (zb : z ∈ B)
    (nva : z ∉ VA) (nvb : z ∉ VB) : (edgeNormals VA ∩ edgeNormals VB).Nonempty := by
  have ca : Convex ℝ A := ha ▸ convex_convexHull ℝ VA
  have cb : Convex ℝ B := hb ▸ convex_convexHull ℝ VB
  have sub : interior B ⊆ (interior A)ᶜ := fun x h hx => Set.disjoint_left.mp dis hx h
  have cls : closure (interior B) ⊆ (interior A)ᶜ := closure_minimal sub isOpen_interior.isClosed_compl
  rw [cb.closure_interior_eq_closure_of_nonempty_interior ib] at cls
  have sep : Disjoint (interior A) B :=
    Set.disjoint_left.mpr fun _ hx hy => cls (subset_closure hy) hx
  obtain ⟨f,c,hn,lo,up⟩ := geometric_hahn_banach_of_nonempty_interior ca cb sep ia ⟨z,zb⟩
  have eq := le_antisymm (lo z za) (up z zb)
  obtain ⟨p,hp,q,hq,hpq,ep,eq'⟩ := exposed_vertices (ha ▸ za) nva f (by
    intro x hx
    rw [eq]
    exact lo x (ha ▸ subset_convexHull ℝ VA hx))
  obtain ⟨u,hu,v,hv,huv,eu,ev⟩ := exposed_vertices (hb ▸ zb) nvb (-f) (by
    intro x hx
    change -f x ≤ -f z
    rw [eq]
    exact neg_le_neg (up x (hb ▸ subset_convexHull ℝ VB hx)))
  refine ⟨f,⟨hn,p,hp,q,hq,hpq,ep.trans eq'.symm⟩,hn,u,hu,v,hv,huv,?_⟩
  exact neg_injective (eu.trans ev.symm)

/-- In every geometric dissection, any two tiles can be joined by a chain
of tiles with shared unoriented edge directions. -/
theorem edge_chain {n : ℕ} {L : ℝ} {S : Set Plane} {s : Fin n → ℕ}
    {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (tiles : ∀ i, IsEquilateralTriangle (s i : ℝ) (T i)) (union_eq : ⋃ i, T i = S)
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (V : Fin n → Finset Plane) (hull : ∀ i, T i = convexHull ℝ (V i : Set Plane))
    (i j : Fin n) :
    Relation.ReflTransGen (fun a b => (edgeNormals (V a) ∩ edgeNormals (V b)).Nonempty) i j := by
  classical
  let allV := Finset.univ.biUnion V
  have avoids {z : Plane} (hz : z ∉ (allV : Set Plane)) (k : Fin n) : z ∉ (V k : Set Plane) :=
    fun h => hz (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ k,h⟩)
  apply dissection_propagate outer tiles union_eq allV _ _ (Relation.ReflTransGen.refl (a := i))
  intro a b z hz za zb path
  by_cases eq : a = b
  · exact eq ▸ path
  · exact path.tail (contact_normal (hull a) (hull b) (triangle_facts (tiles a)).2.2
      (triangle_facts (tiles b)).2.2 (dis a b eq) za zb (avoids hz.2 a) (avoids hz.2 b))

/-- Two finite vertex configurations are related by a translation and a
nonzero signed scalar dilation. -/
def Homothetic (A B : Set Plane) : Prop :=
  ∃ (k : ℝ) (_ : k ≠ 0) (v : Plane), B = (fun x => k • x + v) '' A

theorem Homothetic.refl (A : Set Plane) : Homothetic A A :=
  ⟨1,one_ne_zero,0,by simp⟩

theorem Homothetic.trans {A B C : Set Plane} (h : Homothetic A B) (g : Homothetic B C) :
    Homothetic A C := by
  obtain ⟨k,hk,v,rfl⟩ := h
  obtain ⟨l,hl,w,rfl⟩ := g
  refine ⟨l*k,mul_ne_zero hl hk,l • v+w,?_⟩
  simp [Set.image_image, smul_add, smul_smul, add_assoc]

private theorem along_kernel (f : StrongDual ℝ Plane) (hn : f ≠ 0) {a b d e : Plane}
    (hab : a ≠ b) (hde : d ≠ e) (ha : f a = f b) (hd : f d = f e) :
    ∃ k : ℝ, k ≠ 0 ∧ k • (b-a) = e-d := by
  have hn' : f.toLinearMap ≠ 0 := fun h => hn (by ext x; exact LinearMap.congr_fun h x)
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero hn'
  rw [finrank_euclideanSpace_fin] at dim
  let v : f.toLinearMap.ker := ⟨b-a,by change f (b-a) = 0; rw [map_sub,ha,sub_self]⟩
  let w : f.toLinearMap.ker := ⟨e-d,by change f (e-d) = 0; rw [map_sub,hd,sub_self]⟩
  have nz : v ≠ 0 := fun eq => hab ((sub_eq_zero.mp (congrArg Subtype.val eq)).symm)
  obtain ⟨k,hk⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℝ) v nz).mp (by omega) w
  have raw : k • (b-a) = e-d := congrArg Subtype.val hk
  exact ⟨k,fun zero => hde (sub_eq_zero.mp (by simpa [zero] using raw.symm)).symm,raw⟩

/-- A parallel pair of sides fixes the whole unoriented equilateral frame.
Once the first two vertices match, the third lies at one of two circle
intersections, interchanged by central reflection about the side midpoint. -/
theorem parallel_triangles {a b c d e t : Plane} (hab : a ≠ b) (hde : d ≠ e)
    (ca : dist c a = dist a b) (cb : dist c b = dist a b)
    (td : dist t d = dist d e) (te : dist t e = dist d e)
    (f : StrongDual ℝ Plane) (hf : f ≠ 0) (fab : f a = f b) (fde : f d = f e) :
    Homothetic {a,b,c} {d,e,t} := by
  obtain ⟨k,hk,parallel⟩ := along_kernel f hf hab hde fab fde
  let v := d - k • a
  let w := k • c + v
  have fa : k • a + v = d := by dsimp [v]; abel
  have fb : k • b + v = e := by rw [smul_sub] at parallel; dsimp [v]; rw [← sub_add_cancel e d,← parallel]; abel
  have len : dist d e = |k| * dist a b := by simpa only [fa,fb] using OMA.R_oeis_a290653_R2.scaled_distance k v a b
  have wd : dist w d = dist d e := by simpa only [w,fa,ca,← len] using OMA.R_oeis_a290653_R2.scaled_distance k v c a
  have we : dist w e = dist d e := by simpa only [w,fb,cb,← len] using OMA.R_oeis_a290653_R2.scaled_distance k v c b
  let w' := d+e-w
  have wd' : dist w' d = dist d e := by
    rw [← we, dist_comm w e, dist_eq_norm, dist_eq_norm]
    congr 1
    dsimp [w']; abel
  have we' : dist w' e = dist d e := by
    rw [← wd, dist_comm w d, dist_eq_norm, dist_eq_norm]
    congr 1
    dsimp [w']; abel
  have different : w ≠ w' := by
    intro eq
    have sum : d+e = w+w := sub_eq_iff_eq_add.mp eq.symm
    have mid : midpoint ℝ d e = w := by
      rw [midpoint_eq_smul_add, sum, ← two_smul ℝ w, smul_smul]
      norm_num
    have len' := dist_midpoint_left (𝕜 := ℝ) d e
    rw [mid,wd,Real.norm_two] at len'
    linarith [dist_pos.mpr hde]
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
    hde different wd wd' td we we' te with h|h
  · refine ⟨k,hk,v,?_⟩
    simp only [Set.image_insert_eq,Set.image_singleton,fa,fb,h,w]
  · let v' := d+e-v
    have ga : -k • a+v' = e := by rw [neg_smul]; dsimp [v']; rw [← fa]; abel
    have gb : -k • b+v' = d := by rw [neg_smul]; dsimp [v']; rw [← fb]; abel
    have gc : -k • c+v' = w' := by rw [neg_smul]; dsimp [v',w',w]; abel
    refine ⟨-k,neg_ne_zero.mpr hk,v',?_⟩
    simp only [Set.image_insert_eq,Set.image_singleton,ga,gb,gc,h]
    exact Set.insert_comm _ _ _

def Regular (V : Set Plane) : Prop :=
  ∃ (s : ℝ) (p q r : Plane), 0 < s ∧ V = {p,q,r} ∧
    dist p q = s ∧ dist q r = s ∧ dist r p = s

private theorem edge_vertices {V : Set Plane} (regular : Regular V) {f : StrongDual ℝ Plane}
    (edge : f ∈ edgeNormals V) : ∃ a b c : Plane, V = {a,b,c} ∧ a ≠ b ∧ f a = f b ∧
    dist c a = dist a b ∧ dist c b = dist a b := by
  obtain ⟨s,p,q,r,hs,rfl,pq,qr,rp⟩ := regular
  obtain ⟨_,a,ha,b,hb,hab,ef⟩ := edge
  have qp := (dist_comm q p).trans pq
  have rq := (dist_comm r q).trans qr
  have pr := (dist_comm p r).trans rp
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  rcases ha with (rfl|rfl|rfl) <;> rcases hb with (rfl|rfl|rfl) <;> try contradiction
  all_goals first
    | exact ⟨_,_,p,(by ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto),
        hab,ef,(by grind),(by grind)⟩
    | exact ⟨_,_,q,(by ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto),
        hab,ef,(by grind),(by grind)⟩
    | exact ⟨_,_,r,(by ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff] <;> tauto),
        hab,ef,(by grind),(by grind)⟩

theorem edge_rigidity {A B : Set Plane} (ra : Regular A) (rb : Regular B)
    (h : (edgeNormals A ∩ edgeNormals B).Nonempty) : Homothetic A B := by
  obtain ⟨f,ha,hb⟩ := h
  obtain ⟨a,b,c,va,ab,fa,ca,cb⟩ := edge_vertices ra ha
  obtain ⟨d,e,t,vb,de,fd,td,te⟩ := edge_vertices rb hb
  rw [va,vb]
  exact parallel_triangles ab de ca cb td te f ha.1 fa fd

theorem Homothetic.hull {A B : Set Plane} (h : Homothetic A B) :
    Homothetic (convexHull ℝ A) (convexHull ℝ B) := by
  obtain ⟨k,hk,v,rfl⟩ := h
  let F : Plane →ᵃ[ℝ] Plane :=
    (LinearMap.lsmul ℝ Plane k).toAffineMap + AffineMap.const ℝ Plane v
  exact ⟨k,hk,v,(F.image_convexHull A).symm⟩

private theorem regular_vertices {s : ℝ} {T : Set Plane} (tile : IsEquilateralTriangle s T) :
    ∃ V : Finset Plane, Regular (V : Set Plane) ∧ T = convexHull ℝ (V : Set Plane) := by
  classical
  obtain ⟨hs,p,q,r,pq,qr,rp,h⟩ := tile
  refine ⟨{p,q,r},⟨s,p,q,r,hs,by simp,pq,qr,rp⟩,?_⟩
  simpa using h

/-- All tiles of a dissection are translates of signed dilates of any chosen
tile, even with arbitrary real vertices and non-edge-to-edge contacts. -/
theorem tile_homothety {n : ℕ} {L : ℝ} {S : Set Plane} {s : Fin n → ℕ}
    {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (tiles : ∀ i, IsEquilateralTriangle (s i : ℝ) (T i)) (union_eq : ⋃ i, T i = S)
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) (i j : Fin n) :
    Homothetic (T i) (T j) := by
  classical
  choose V reg hull using fun k => regular_vertices (tiles k)
  have chain := edge_chain outer tiles union_eq dis V hull i j
  have same : Homothetic (V i) (V j) := by
    induction chain with
    | refl => exact .refl _
    | tail _ next ih => exact ih.trans (edge_rigidity (reg _) (reg _) next)
  rw [hull i,hull j]
  exact same.hull

private theorem side_support {a b : Plane} (ab : a ≠ b) (c : Plane) :
    ∃ f : StrongDual ℝ Plane, f ≠ 0 ∧ f a = f b ∧ f c ≤ f a := by
  let line := Submodule.span ℝ ({b-a} : Set Plane)
  have rank : Module.finrank ℝ line = 1 := finrank_span_singleton (sub_ne_zero.mpr ab.symm)
  have proper : line < ⊤ := lt_top_iff_ne_top.mpr (by
    intro eq
    rw [eq,finrank_top,finrank_euclideanSpace_fin] at rank
    contradiction)
  obtain ⟨g,hg,sub⟩ := line.exists_le_ker_of_lt_top proper
  let f : StrongDual ℝ Plane := ⟨g,g.continuous_of_finiteDimensional⟩
  have nz : f ≠ 0 := fun h => hg (by ext x; exact DFunLike.congr_fun h x)
  have z : g (b-a) = 0 := sub (Submodule.subset_span (Set.mem_singleton _))
  have ef : f a = f b := (sub_eq_zero.mp ((g.map_sub b a).symm.trans z)).symm
  rcases le_total (f c) (f a) with le|le
  · exact ⟨f,nz,ef,le⟩
  · exact ⟨-f,neg_ne_zero.mpr nz,congrArg Neg.neg ef,neg_le_neg le⟩

/-- The frame of the outer triangle coincides with the frame of every tile.
The outer side has infinitely many points, so one of its points avoids every
tile vertex and exposes an actual tile edge on that side. -/
theorem outer_homothety {n : ℕ} {L : ℝ} {S : Set Plane} {s : Fin n → ℕ}
    {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (tiles : ∀ i, IsEquilateralTriangle (s i : ℝ) (T i)) (union_eq : ⋃ i, T i = S)
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) (j : Fin n) :
    Homothetic S (T j) := by
  classical
  choose V reg hull using fun k => regular_vertices (tiles k)
  obtain ⟨pos,a,b,c,ab,bc,ca,hs⟩ := outer
  have ne : a ≠ b := dist_pos.mp (ab.symm ▸ pos)
  obtain ⟨f,fn,fe,fc⟩ := side_support ne c
  have bound : S ⊆ {x | f x ≤ f a} := by
    rw [hs]
    refine convexHull_min ?_ ((convex_Iic _).linear_preimage f.toLinearMap)
    intro x hx
    change f x ≤ f a
    rcases hx with rfl|rfl|eq
    · exact le_rfl
    · exact fe.ge
    · exact eq ▸ fc
  have inf : (segment ℝ a b).Infinite := by
    rw [segment_eq_image_lineMap]
    exact Set.Infinite.image (AffineMap.lineMap_injective ℝ ne).injOn (Set.Icc_infinite zero_lt_one)
  obtain ⟨z,hz,avoid⟩ := inf.exists_notMem_finset (Finset.univ.biUnion V)
  have zs : z ∈ S := by
    rw [hs]
    apply (convex_convexHull ℝ _).segment_subset _ _ hz <;> apply subset_convexHull <;> simp
  have fz : f z = f a := by
    obtain ⟨u,v,_,_,h,rfl⟩ := hz
    simp only [map_add,map_smul,smul_eq_mul,← fe,← add_mul,h,one_mul]
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (union_eq.symm ▸ zs)
  have incl : T k ⊆ S := union_eq ▸ Set.subset_iUnion T k
  obtain ⟨x,hx,y,hy,xy,ex,ey⟩ := exposed_vertices (hull k ▸ hk)
    (fun h => avoid (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ k,h⟩)) f (by
      intro p hp
      rw [fz]
      exact bound (incl (hull k ▸ subset_convexHull ℝ (V k : Set Plane) hp)))
  have hframe := edge_rigidity (A := {a,b,c}) (B := (V k : Set Plane))
    ⟨L,a,b,c,pos,rfl,ab,bc,ca⟩ (reg k)
    ⟨f,⟨fn,a,by simp,b,by simp,ne,fe⟩,fn,x,hx,y,hy,xy,ex.trans ey.symm⟩
  have seed : Homothetic S (T k) := by rw [hs,hull k]; exact hframe.hull
  exact seed.trans (tile_homothety ⟨pos,a,b,c,ab,bc,ca,hs⟩ tiles union_eq dis k j)

end TriangleContacts

theorem OMA.solution : OMA.R_oeis_a290653_R2.H1 := by
  intro n L S s T outer tiles cover dis i
  obtain ⟨k,hk,v,place⟩ := TriangleContacts.outer_homothety outer tiles cover dis i
  have scaled := OMA.R_oeis_a290653_R2.scaled_triangle outer hk v
  rw [← place] at scaled
  have len := (OMA.R_oeis_a290653_R2.triangle_diameter scaled).symm.trans
    (OMA.R_oeis_a290653_R2.triangle_diameter (tiles i))
  rcases le_or_gt 0 k with h|h
  · refine ⟨(s i : ℤ),v,by simp,?_⟩
    have ratio : (s i : ℝ) / L = k := (div_eq_iff outer.1.ne').mpr (by simpa [abs_of_nonneg h] using len.symm)
    simpa only [Int.cast_natCast,ratio] using place
  · refine ⟨-(s i : ℤ),v,by simp,?_⟩
    have ratio : -(s i : ℝ) / L = k := (div_eq_iff outer.1.ne').mpr (by
      rw [abs_of_neg h,neg_mul] at len
      linarith)
    simpa only [Int.cast_neg,Int.cast_natCast,ratio] using place
