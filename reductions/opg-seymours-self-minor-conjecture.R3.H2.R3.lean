import OMAReductions.R_opg_seymours_self_minor_conjecture_R3

/-!
# One-ended regions and tree partitions with many cycles in every bag

Author: Ethan
Credit: @Ethant35

The proof uses no graph minor comparison theorem. If further finite
deletions cannot split an infinite component into two infinite pieces,
that component has a unique end. A proper model pinning its finitely many
boundary vertices extends by singletons. Otherwise, given any required
branching at each depth, build finite connected bags over a rooted tree.
Each new bag at a component contains its incoming boundary and a separating
set for the requested number of children. Connect this finite set within
the component, and absorb the finite components left by that enlargement.

Such a splitting graph is universal for locally finite trees as
minors, with any roots prescribed. If an infinite cut component is
a tree, take a ball there containing its pins. An infinite component
outside that ball has a single attachment vertex. It either reduces
to the one-ended case or admits a rooted proper model by universality.
Thus in the remaining case we can require arbitrarily many disjoint
cycles without edges between them in every bag, by including one from
each of sufficiently many further components when constructing the bag.

The projection, core, and extension arguments adapt my PR 264550.
The original component extension on which the last one is based was
introduced in PR 112862. All cuts and ends here are those of Mathlib.
-/

namespace OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R3

open SimpleGraph Set OMA.S_opg_seymours_self_minor_conjecture

/-- A one-ended graph, with finitely many vertices pinned to their
own branch sets. Only inclusion is required at a pin. -/
def H1 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∀ x, (G.neighborSet x).Finite) → Nonempty (Unique G.end) →
    ∀ P : Finset V, ∃ B : V → Set V,
      IsSelfMinorModel G B ∧ IsProperModel G B ∧ ∀ x ∈ P, x ∈ B x

/-- Graphs admitting arbitrarily branching tree partitions into finite
connected bags. Edges between bags occur exactly across tree edges.
Each bag contains at least as many pairwise nonadjacent disjoint
cycles as the requested lower bound on branching at that depth. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∀ x, (G.neighborSet x).Finite) →
    (∀ b : ℕ → ℕ, ∃ (T : Type) (o : T) (p : T → T) (d : T → ℕ) (A : T → Set V),
      p o = o ∧ (∀ t, d t = 0 ↔ t = o) ∧ (∀ t, t ≠ o → d t = d (p t)+1) ∧
      (∀ t, {u | p u = t}.Finite) ∧
      (∀ t, ∃ f : Fin (b (d t)+2) ↪ T, ∀ i, p (f i) = t ∧ f i ≠ t) ∧
      (∀ t, (A t).Finite ∧ (G.induce (A t)).Connected) ∧
      (∀ t, ∃ (x : Fin (b (d t)+2) → V) (c : ∀ i, G.Walk (x i) (x i)),
          (∀ i, (c i).IsCycle ∧ ∀ u ∈ (c i).support, u ∈ A t) ∧
          ∀ i j, i ≠ j → ∀ u ∈ (c i).support, ∀ v ∈ (c j).support, u ≠ v ∧ ¬G.Adj u v) ∧
      (Pairwise fun s t => Disjoint (A s) (A t)) ∧ (∀ x, ∃ t, x ∈ A t) ∧
      (∀ s t, s ≠ t → ((∃ x ∈ A s, ∃ y ∈ A t, G.Adj x y) ↔ p s = t ∨ p t = s))) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

/-- The carrier of a component of a vertex deletion induces a connected
graph in the original ambient type. -/
lemma connected_carrier {V : Type} (G : SimpleGraph V)
    {K : Set V} (C : G.ComponentCompl K) : (G.induce (C : Set V)).Connected := by
  let D : (G.induce Kᶜ).ConnectedComponent := C
  let f : D.toSimpleGraph →g (G.induce (C : Set V)) :=
    ⟨fun x => ⟨x.val.val,x.val.property,x.property⟩,fun h => h⟩
  refine D.connected_toSimpleGraph.map f ?_
  rintro ⟨v,hv,eq⟩
  exact ⟨⟨⟨v,hv⟩,eq⟩,rfl⟩

/-- If no sufficiently late cut splits C, all but finitely many of
its vertices lie together in one connected piece after any finite
deletion. This also accounts for the vertices in the cut itself. -/
lemma cofinite_core {V : Type} (G : SimpleGraph V)
    (small : ∀ K : Finset V,
      {v | ∃ C : G.ComponentCompl K, v ∈ C ∧ (C : Set V).Finite}.Finite)
    (K : Finset V) (C : G.ComponentCompl K) (inf : (C : Set V).Infinite)
    (F : Finset V)
    (stop : ¬ ∃ L : Finset V, K ⊆ L ∧ F ⊆ L ∧ ∃ A B : G.ComponentCompl L,
      (A : Set V).Infinite ∧ (B : Set V).Infinite ∧
      (A : Set V) ⊆ C ∧ (B : Set V) ⊆ C ∧ Disjoint (A : Set V) (B : Set V))
    (S : Set V) (fs : S.Finite) : ∃ D : Set V, D ⊆ (C : Set V) \ S ∧
      (G.induce D).Connected ∧ ((C : Set V) \ D).Finite := by
  classical
  let L := K ∪ F ∪ fs.toFinset
  have kl : K ⊆ L := Finset.subset_union_left.trans Finset.subset_union_left
  have fl : F ⊆ L := Finset.subset_union_right.trans Finset.subset_union_left
  have sl : S ⊆ (L : Set V) := fun _ h => Finset.mem_union_right _ (fs.mem_toFinset.mpr h)
  let T := (L : Set V) ∪ {v | ∃ A : G.ComponentCompl L, v ∈ A ∧ (A : Set V).Finite}
  have ft : T.Finite := L.finite_toSet.union (small L)
  have large (x : V) (hx : x ∈ (C : Set V) \ T) :
      ∃ A : G.ComponentCompl L, x ∈ A ∧ (A : Set V).Infinite ∧ (A : Set V) ⊆ C := by
    have xl : x ∉ (L : Set V) := fun h => hx.2 (Or.inl h)
    let A := G.componentComplMk xl
    have xa : x ∈ A := G.componentComplMk_mem xl
    have ac := (ComponentCompl.hom_eq_iff_not_disjoint A (Finset.coe_subset.mpr kl) C).mpr
      (Set.not_disjoint_iff.mpr ⟨x,xa,hx.1⟩)
    exact ⟨A,xa,fun h => hx.2 (Or.inr ⟨A,xa,h⟩),
      (ComponentCompl.hom_eq_iff_le A _ C).mp ac⟩
  obtain ⟨x,hx⟩ := (inf.sdiff ft).nonempty
  obtain ⟨A,_,ai,ac⟩ := large x hx
  refine ⟨A,fun _ h => ⟨ac h,fun s => ComponentCompl.notMem_of_mem h (sl s)⟩,
    connected_carrier G A,ft.subset ?_⟩
  rintro y ⟨yc,ya⟩
  by_contra yt
  obtain ⟨B,yb,bi,bc⟩ := large y ⟨yc,yt⟩
  have ne : A ≠ B := fun e => ya (e.symm ▸ yb)
  exact stop ⟨L,kl,fl,A,B,ai,bi,ac,bc,ComponentCompl.pairwise_disjoint ne⟩

/-- The actual end type is a singleton. Each of its values has infinite
support and must meet the cofinite connected set at the same cut. -/
lemma unique_of_cofinite {W : Type} [Infinite W] (H : SimpleGraph W)
    (hc : H.Connected) (hf : ∀ w, (H.neighborSet w).Finite)
    (cover : ∀ S : Set W, S.Finite → ∃ D : Set W, D ⊆ Sᶜ ∧
      (H.induce D).Connected ∧ Dᶜ.Finite) : Nonempty (Unique H.end) := by
  classical
  let _ : H.LocallyFinite := fun w => (hf w).fintype
  let _ : Fact H.Preconnected := ⟨hc.preconnected⟩
  obtain ⟨e,he⟩ := H.nonempty_ends_of_infinite
  have eq (a b : H.end) (S : Finset W) :
      a.val (Opposite.op S) = b.val (Opposite.op S) := by
    obtain ⟨D,ds,dc,fd⟩ := cover S S.finite_toSet
    have hit (p : H.end) : ∃ x ∈ D, ∃ h : x ∉ (S : Set W),
        H.componentComplMk h = p.val (Opposite.op S) := by
      obtain ⟨x,⟨h,eq⟩,n⟩ := ((H.end_componentCompl_infinite p (Opposite.op S)).sdiff fd).nonempty
      exact ⟨x,not_not.mp n,h,eq⟩
    obtain ⟨x,hx,nx,ax⟩ := hit a
    obtain ⟨y,hy,ny,by'⟩ := hit b
    have h := (dc.preconnected ⟨x,hx⟩ ⟨y,hy⟩).map (induceHom Hom.id ds)
    exact ax.symm.trans ((ConnectedComponent.eq.mpr h).trans by')
  refine ⟨⟨⟨⟨e,he⟩⟩,?_⟩⟩
  intro p
  apply Subtype.ext
  funext S
  exact eq p ⟨e,he⟩ S.unop

/-- The connectivity property passes to a cofinite induced subgraph. -/
lemma core_inherit {V : Type} (G : SimpleGraph V) (X : Set V)
    (core : ∀ S : Set V, S.Finite → ∃ D : Set V, D ⊆ X \ S ∧
      (G.induce D).Connected ∧ (X \ D).Finite)
    {Y : Set V} (sub : Y ⊆ X) (cof : (X \ Y).Finite)
    (S : Set Y) (fin : S.Finite) :
    ∃ D : Set Y, D ⊆ Sᶜ ∧ ((G.induce Y).induce D).Connected ∧ Dᶜ.Finite := by
  obtain ⟨Z,sz,cz,fz⟩ := core _ (cof.union (fin.image Subtype.val))
  have zy : Z ⊆ Y := fun _ h =>
    Classical.byContradiction fun n => (sz h).2 (Or.inl ⟨(sz h).1,n⟩)
  let D : Set Y := Subtype.val ⁻¹' Z
  refine ⟨D,fun u hu n => (sz hu).2 (Or.inr ⟨u,n,rfl⟩),?_,?_⟩
  · let f : G.induce Z →g (G.induce Y).induce D :=
      ⟨fun x => ⟨⟨x.val,zy x.property⟩,x.property⟩,fun h => h⟩
    exact cz.map f (by rintro ⟨⟨x,_⟩,hx⟩; exact ⟨⟨x,hx⟩,rfl⟩)
  · exact (fz.preimage (Subtype.val_injective.injOn (s := _))).subset
      fun u h => ⟨sub u.property,h⟩

-- Adapted from the component extension in PR 112862, used in
-- https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/opg-seymours-self-minor-conjecture.R3.lean#L31-L93
/-- A labelled proper model within C extends by singletons outside C.
A witness to properness inside C remains a witness in the whole graph.
Any requirements to pin vertices are preserved. -/
theorem extend_labelled {V : Type} (G : SimpleGraph V) (C : Set V) (Q : Finset V)
    {B : C → Set C} (hB : IsSelfMinorModel (G.induce C) B) (hP : IsProperModel (G.induce C) B)
    (pin : ∀ x : C, x.val ∈ Q → x ∈ B x)
    (labels : ∀ x : C, ∃ y ∈ B x, ∀ v ∉ C, G.Adj x.val v → G.Adj y.val v) :
    ∃ D : V → Set V, IsSelfMinorModel G D ∧ IsProperModel G D ∧ ∀ x ∈ Q, x ∈ D x := by
  classical
  let D (v : V) : Set V :=
    if hv : v ∈ C then Subtype.val '' B ⟨v,hv⟩ else {v}
  have ins (v : C) : D v.val = Subtype.val '' B v := dif_pos v.property
  have outs {v : V} (hv : v ∉ C) : D v = {v} := dif_neg hv
  have same {u v w : V} (hu : w ∈ D u) (hv : w ∈ D v) : u = v := by
    by_cases a : u ∈ C <;> by_cases b : v ∈ C
    · rw [ins ⟨_,a⟩] at hu
      rw [ins ⟨_,b⟩] at hv
      obtain ⟨x,hx,rfl⟩ := hu
      obtain ⟨y,hy,e⟩ := hv
      have hxy : y = x := Subtype.ext e
      subst y
      by_contra ne
      exact Set.disjoint_left.mp (hB.2.1 (show (⟨u,a⟩ : C) ≠ ⟨v,b⟩ from fun eq => ne (congrArg Subtype.val eq))) hx hy
    · rw [ins ⟨_,a⟩] at hu
      rw [outs b, Set.mem_singleton_iff] at hv
      obtain ⟨x,_,rfl⟩ := hu
      exact False.elim (b (hv ▸ x.property))
    · rw [ins ⟨_,b⟩] at hv
      rw [outs a, Set.mem_singleton_iff] at hu
      obtain ⟨x,_,rfl⟩ := hv
      exact False.elim (a (hu ▸ x.property))
    · simp_all
  refine ⟨D, ⟨?_, fun u v huv => Set.disjoint_left.mpr fun w hu hv => huv (same hu hv), ?_⟩, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ C
    · rw [ins ⟨_,hv⟩]
      let S := B ⟨v,hv⟩
      let φ : ((G.induce C).induce S) →g (G.induce (Subtype.val '' S)) :=
        ⟨fun x => ⟨x.val.val, x.val, x.property, rfl⟩, fun h => h⟩
      exact (hB.1 ⟨v,hv⟩).map φ (by rintro ⟨_,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩)
    · rw [outs hv]
      exact Connected.of_subsingleton
  · intro u v hadj
    by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
    · obtain ⟨x,hx,y,hy,hxy⟩ := hB.2.2 ⟨u,hu⟩ ⟨v,hv⟩ hadj
      rw [ins ⟨_,hu⟩,ins ⟨_,hv⟩]
      exact ⟨x,⟨x,hx,rfl⟩,y,⟨y,hy,rfl⟩,hxy⟩
    · obtain ⟨x,hx,e⟩ := labels ⟨u,hu⟩
      rw [ins ⟨_,hu⟩,outs hv]
      exact ⟨x,⟨x,hx,rfl⟩,v,rfl,e v hv hadj⟩
    · obtain ⟨y,hy,e⟩ := labels ⟨v,hv⟩
      rw [outs hu,ins ⟨_,hv⟩]
      exact ⟨u,rfl,y,⟨y,hy,rfl⟩,(e u hu hadj.symm).symm⟩
    · rw [outs hu,outs hv]
      exact ⟨u,rfl,v,rfl,hadj⟩
  · rcases hP with ⟨w,hw⟩ | ⟨v,x,hx,y,hy,hne⟩ | ⟨u,v,x,y,huv,hna,hx,hy,hxy⟩
    · left
      refine ⟨w,fun v hv => ?_⟩
      by_cases h : v ∈ C
      · rw [ins ⟨_,h⟩] at hv
        obtain ⟨z,hz,he⟩ := hv
        exact hw ⟨v,h⟩ ((Subtype.ext he : z = w) ▸ hz)
      · rw [outs h, Set.mem_singleton_iff] at hv
        exact h (hv ▸ w.property)
    · right; left
      refine ⟨v, x, ?_, y, ?_, fun h => hne (Subtype.ext h)⟩
      · rw [ins]; exact ⟨x,hx,rfl⟩
      · rw [ins]; exact ⟨y,hy,rfl⟩
    · right; right
      refine ⟨u,v,x,y,fun h => huv (Subtype.ext h), hna, ?_, ?_,hxy⟩
      · rw [ins]; exact ⟨x,hx,rfl⟩
      · rw [ins]; exact ⟨y,hy,rfl⟩
  · intro v hq
    by_cases hv : v ∈ C
    · rw [ins ⟨v,hv⟩]
      exact ⟨⟨v,hv⟩,pin ⟨v,hv⟩ hq,rfl⟩
    · rw [outs hv]
      exact rfl

/-- Local finiteness keeps all incoming boundary vertices in a finite set. -/
lemma near_finite {V : Type} (G : SimpleGraph V) (loc : ∀ x, (G.neighborSet x).Finite)
    (K : Finset V) : {x | ∃ y ∈ K, G.Adj x y}.Finite := by
  apply (K.finite_toSet.biUnion (fun y _ => loc y)).subset
  rintro x ⟨y,h,e⟩
  exact Set.mem_iUnion.mpr ⟨y,Set.mem_iUnion.mpr ⟨h,e.symm⟩⟩

lemma small_components {V : Type} (G : SimpleGraph V)
    (conn : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (K : Finset V) : {v | ∃ C : G.ComponentCompl K, v ∈ C ∧ (C : Set V).Finite}.Finite := by
  classical
  let _ : Fact G.Preconnected := ⟨conn.preconnected⟩
  let _ : G.LocallyFinite := fun v => (loc v).fintype
  let D := {C : G.ComponentCompl K | (C : Set V).Finite}
  have fd : D.Finite := Set.toFinite _
  apply (fd.biUnion (fun C h => show (C : Set V).Finite from h)).subset
  rintro x ⟨C,hx,f⟩
  exact Set.mem_iUnion.mpr ⟨C,Set.mem_iUnion.mpr ⟨f,hx⟩⟩

lemma pinned_case (one : H1) {V : Type} [Countable V] (G : SimpleGraph V)
    (loc : ∀ x, (G.neighborSet x).Finite)
    (Q K : Finset V) (C : G.ComponentCompl K) (inf : (C : Set V).Infinite)
    (core : ∀ S : Set V, S.Finite → ∃ D : Set V, D ⊆ (C : Set V) \ S ∧
      (G.induce D).Connected ∧ ((C : Set V) \ D).Finite) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B ∧
      ∀ x ∈ Q, x ∈ B x := by
  classical
  let X := (C : Set V)
  let H := G.induce X
  let _ : Infinite X := Set.infinite_coe_iff.mpr inf
  have hf (v : X) : (H.neighborSet v).Finite :=
    ((loc v).preimage (Subtype.val_injective.injOn (s := _))).subset (fun _ h => h)
  have hc := connected_carrier G C
  have unq := unique_of_cofinite H hc hf
    (core_inherit G X core (Y := X) Subset.rfl (by simp))
  let P : Set X := Subtype.val ⁻¹' ({x | ∃ y ∈ K, G.Adj x y} ∪ (Q : Set V))
  have fp : P.Finite := ((near_finite G loc K).union Q.finite_toSet).preimage Subtype.val_injective.injOn
  obtain ⟨B,hb,hp,pin⟩ := one X H hc hf unq fp.toFinset
  apply extend_labelled G X Q hb hp (fun x h => pin x (fp.mem_toFinset.mpr (Or.inr h)))
  intro x
  by_cases hx : x ∈ P
  · exact ⟨x,pin x (fp.mem_toFinset.mpr hx),fun _ _ e => e⟩
  obtain ⟨⟨y,hy⟩⟩ := (hb.1 x).nonempty
  refine ⟨y,hy,?_⟩
  intro v nv e
  have vk : v ∈ K := Classical.byContradiction fun h =>
    nv (ComponentCompl.mem_of_adj _ _ x.property h e)
  exact (hx (Or.inl ⟨v,vk,e⟩)).elim

lemma split_of_failure (one : H1) {V : Type} [Countable V] (G : SimpleGraph V)
    (conn : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (Q : Finset V) (bad : ¬ ∃ B : V → Set V,
      IsSelfMinorModel G B ∧ IsProperModel G B ∧ ∀ x ∈ Q, x ∈ B x) :
    ∀ (K : Finset V) (C : G.ComponentCompl K), (C : Set V).Infinite →
      ∀ F : Finset V, ∃ L : Finset V, K ⊆ L ∧ F ⊆ L ∧ ∃ A B : G.ComponentCompl L,
        (A : Set V).Infinite ∧ (B : Set V).Infinite ∧
        (A : Set V) ⊆ C ∧ (B : Set V) ⊆ C ∧ Disjoint (A : Set V) (B : Set V) := by
  intro K C inf F
  by_contra stop
  exact bad (pinned_case one G loc Q K C inf
    (cofinite_core G (small_components G conn loc) K C inf F stop))

/-- A component of the complement of the larger cut lies in each
component of the smaller complement that it meets. -/
lemma overlap_sub {V : Type} {G : SimpleGraph V} {K L : Finset V}
    (kl : K ⊆ L) {D : G.ComponentCompl L} {C : G.ComponentCompl K}
    {x : V} (xd : x ∈ D) (xc : x ∈ C) : (D : Set V) ⊆ C :=
  (ComponentCompl.hom_eq_iff_le D (Finset.coe_subset.mpr kl) C).mp
    ((ComponentCompl.hom_eq_iff_not_disjoint D _ C).mpr
      (Set.not_disjoint_iff.mpr ⟨x,xd,xc⟩))

lemma survives {V : Type} (G : SimpleGraph V)
    (small : ∀ K : Finset V,
      {v | ∃ C : G.ComponentCompl K, v ∈ C ∧ (C : Set V).Finite}.Finite)
    {K L : Finset V} (kl : K ⊆ L) (C : G.ComponentCompl K) (inf : (C : Set V).Infinite) :
    ∃ D : G.ComponentCompl L, (D : Set V).Infinite ∧ (D : Set V) ⊆ C := by
  obtain ⟨x,xc,hx⟩ := (inf.sdiff (L.finite_toSet.union (small L))).nonempty
  have nx : x ∉ (L : Set V) := fun h => hx (Or.inl h)
  have xd := G.componentComplMk_mem nx
  exact ⟨_,fun f => hx (Or.inr ⟨_,xd,f⟩),overlap_sub kl xd xc⟩

/-- Repeated splitting gives arbitrarily many descendants, even if
the separating set must subsequently be enlarged. -/
lemma many {V : Type} (G : SimpleGraph V)
    (small : ∀ K : Finset V,
      {v | ∃ C : G.ComponentCompl K, v ∈ C ∧ (C : Set V).Finite}.Finite)
    (split : ∀ (K : Finset V) (C : G.ComponentCompl K), (C : Set V).Infinite →
      ∀ F : Finset V, ∃ L : Finset V, K ⊆ L ∧ F ⊆ L ∧ ∃ A B : G.ComponentCompl L,
        (A : Set V).Infinite ∧ (B : Set V).Infinite ∧
        (A : Set V) ⊆ C ∧ (B : Set V) ⊆ C ∧ Disjoint (A : Set V) (B : Set V))
    (n : ℕ) (K : Finset V) (C : G.ComponentCompl K) (inf : (C : Set V).Infinite) :
    ∃ E : Finset V, K ⊆ E ∧ ∀ L : Finset V, E ⊆ L →
    ∃ f : Fin n ↪ G.ComponentCompl L, ∀ i, (f i : Set V).Infinite ∧ (f i : Set V) ⊆ C := by
  induction n generalizing K with
  | zero =>
    exact ⟨K,Finset.Subset.refl _,fun L _ =>
      ⟨⟨Fin.elim0,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    obtain ⟨J,kj,_,A,B,ai,bi,ac,bc,sep⟩ := split K C inf K
    obtain ⟨E,je,good⟩ := ih J A ai
    refine ⟨E,kj.trans je,?_⟩
    intro L el
    obtain ⟨f,hf⟩ := good L el
    obtain ⟨D,di,db⟩ := survives G small (je.trans el) B bi
    have ne (i : Fin n) : f i ≠ D := by
      intro eq
      obtain ⟨x,xh⟩ := (hf i).1.nonempty
      exact Set.disjoint_left.mp sep ((hf i).2 xh) (db (eq ▸ xh))
    let g : Fin (n+1) → G.ComponentCompl L := Fin.cases D f
    have inj : Function.Injective g := by
      intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun _ => rfl
      · exact fun e => (ne _ e.symm).elim
      · exact fun e => (ne _ e).elim
      · exact fun e => congrArg Fin.succ (f.injective e)
    refine ⟨⟨g,inj⟩,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨di,db.trans bc⟩
    | succ i => exact ⟨(hf i).1,(hf i).2.trans ac⟩

lemma connected_cover {V : Type} (G : SimpleGraph V) {S : Set V} {x : V}
    (xs : x ∈ S) (cover : ∀ y ∈ S,
      ∃ A : Set V, A ⊆ S ∧ (G.induce A).Connected ∧ x ∈ A ∧ y ∈ A) :
    (G.induce S).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨x,xs⟩,?_⟩
  rintro ⟨y,ys⟩
  obtain ⟨A,sub,h,xa,ya⟩ := cover y ys
  exact (h.preconnected ⟨x,xa⟩ ⟨y,ya⟩).map (induceHom Hom.id sub)

/-- One can connect a prescribed finite set within a component without
using any vertices outside the component. -/
lemma finite_hull {V : Type} (G : SimpleGraph V) {C : Set V}
    (cc : (G.induce C).Connected) (P : Set V) (pf : P.Finite) (pc : P ⊆ C) :
    ∃ S : Set V, P ⊆ S ∧ S ⊆ C ∧ S.Finite ∧ (G.induce S).Connected := by
  classical
  obtain ⟨x⟩ := cc.nonempty
  have paths (y : P) : ∃ A : Set V, A ⊆ C ∧ A.Finite ∧
      (G.induce A).Connected ∧ x.val ∈ A ∧ y.val ∈ A := by
    obtain ⟨p⟩ := cc.preconnected x ⟨y,pc y.property⟩
    let U : Set C := {z | z ∈ p.support}
    refine ⟨Subtype.val '' U,Set.image_subset_iff.mpr (fun z _ => z.property),
      (List.finite_toSet p.support).image _,?_,⟨x,p.start_mem_support,rfl⟩,
      ⟨⟨y,pc y.property⟩,p.end_mem_support,rfl⟩⟩
    let f : (G.induce C).induce U →g G.induce (Subtype.val '' U) :=
      ⟨fun z => ⟨z.val.val,z.val,z.property,rfl⟩,fun h => h⟩
    exact p.connected_induce_support.map f (by rintro ⟨_,z,hz,rfl⟩; exact ⟨⟨z,hz⟩,rfl⟩)
  choose A good using paths
  let _ := pf.fintype
  let S := insert x.val (⋃ y, A y)
  have sx : x.val ∈ S := Set.mem_insert _ _
  have sub (y : P) : A y ⊆ S := (Set.subset_iUnion A y).trans (Set.subset_insert _ _)
  refine ⟨S,fun v h => sub ⟨v,h⟩ (good ⟨v,h⟩).2.2.2.2,
    Set.insert_subset x.property (Set.iUnion_subset fun y => (good y).1),
    (Set.finite_iUnion fun y => (good y).2.1).insert _,connected_cover G sx ?_⟩
  intro z hz
  rcases hz with rfl | hz
  · refine ⟨{x.val},Set.singleton_subset_iff.mpr sx,?_,rfl,rfl⟩
    exact (connected_iff_exists_forall_reachable _).mpr
      ⟨⟨x.val,rfl⟩,fun w => (Subsingleton.elim (⟨x.val,rfl⟩ : ({x.val} : Set V)) w) ▸
        SimpleGraph.Reachable.refl _⟩
  · obtain ⟨y,h⟩ := Set.mem_iUnion.mp hz
    exact ⟨A y,sub y,(good y).2.2.1,(good y).2.2.2.1,h⟩

/-- All the separators and all the new boundary vertices can be
included in finite connected bags, one per old component. -/
lemma basic_stage {V : Type} (G : SimpleGraph V)
    (conn : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (split : ∀ (K : Finset V) (C : G.ComponentCompl K), (C : Set V).Infinite →
      ∀ F : Finset V, ∃ L : Finset V, K ⊆ L ∧ F ⊆ L ∧ ∃ A B : G.ComponentCompl L,
        (A : Set V).Infinite ∧ (B : Set V).Infinite ∧
        (A : Set V) ⊆ C ∧ (B : Set V) ⊆ C ∧ Disjoint (A : Set V) (B : Set V))
    (m : ℕ) (K : Finset V) (ki : ∀ C : G.ComponentCompl K, (C : Set V).Infinite)
    (P : Set V → Prop)
    (force : ∀ C : G.ComponentCompl K, ∃ S : Set V, S ⊆ C ∧ S.Finite ∧
      ∀ A : Set V, S ⊆ A → P A) :
    ∃ J : Finset V, K ⊆ J ∧ (∀ x ∈ K, ∀ y, G.Adj x y → y ∈ J) ∧
      (∀ C : G.ComponentCompl K, (G.induce ((C : Set V) ∩ (J : Set V))).Connected) ∧
      ∀ L : Finset V, J ⊆ L → ∀ C : G.ComponentCompl K,
        P ((C : Set V) ∩ (L : Set V)) ∧
        ∃ f : Fin m ↪ G.ComponentCompl L, ∀ i, (f i : Set V) ⊆ C := by
  classical
  let _ : Fact G.Preconnected := ⟨conn.preconnected⟩
  let _ : G.LocallyFinite := fun v => (loc v).fintype
  choose E he using fun C => many G (small_components G conn loc) split m K C (ki C)
  choose F mark using force
  let T := (⋃ C, F C) ∪ (⋃ C, (E C : Set V)) ∪ {x | ∃ y ∈ K, G.Adj x y}
  have ft : T.Finite :=
    ((Set.finite_iUnion fun C => (mark C).2.1).union
      (Set.finite_iUnion fun C => (E C).finite_toSet)).union
      (near_finite G loc K)
  choose B hb using fun C : G.ComponentCompl K =>
    finite_hull G (connected_carrier G C) ((C : Set V) ∩ T)
      (ft.inter_of_right _) Set.inter_subset_left
  let U := (K : Set V) ∪ (⋃ C, B C)
  have fu : U.Finite := K.finite_toSet.union (Set.finite_iUnion fun C => (hb C).2.2.1)
  let J := fu.toFinset
  have mem (x : V) : x ∈ J ↔ x ∈ U := fu.mem_toFinset
  have tj : T ⊆ (J : Set V) := by
    intro x hx
    refine (mem x).mpr ?_
    by_cases xk : x ∈ (K : Set V)
    · exact Or.inl xk
    · exact Or.inr (Set.mem_iUnion.mpr ⟨_,(hb _).1 ⟨G.componentComplMk_mem xk,hx⟩⟩)
  refine ⟨J,fun x hx => (mem x).mpr (Or.inl hx),
    fun x hx y e => tj (Or.inr ⟨x,hx,e.symm⟩),?_,?_⟩
  · intro C
    have eq : (C : Set V) ∩ (J : Set V) = B C := by
      ext x
      constructor
      · rintro ⟨xc,xj⟩
        rcases (mem x).mp xj with xk | xh
        · exact (ComponentCompl.notMem_of_mem xc xk).elim
        obtain ⟨D,xd⟩ := Set.mem_iUnion.mp xh
        have e : D = C := ComponentCompl.pairwise_disjoint.eq
          (Set.not_disjoint_iff.mpr ⟨x,(hb D).2.1 xd,xc⟩)
        exact e ▸ xd
      · exact fun h => ⟨(hb C).2.1 h,(mem x).mpr (Or.inr (Set.mem_iUnion.mpr ⟨C,h⟩))⟩
    rw [eq]
    exact (hb C).2.2.2
  · intro L jl C
    have el : E C ⊆ L := fun x h => jl (tj (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨C,h⟩))))
    obtain ⟨f,hf⟩ := (he C).2 L el
    refine ⟨?_,f,fun i => (hf i).2⟩
    apply (mark C).2.2
    exact fun x h => ⟨(mark C).1 h,jl (tj (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨C,h⟩))))⟩

/-- A new component attaches to the preceding layer. The boundary
vertex cannot be deeper in the old cut because that whole neighborhood
has already been included. -/
lemma touches {V : Type} (G : SimpleGraph V) (conn : G.Connected)
    {K J : Finset V} (near : ∀ x ∈ K, ∀ y, G.Adj x y → y ∈ J)
    {C : G.ComponentCompl K} (cc : (G.induce ((C : Set V) ∩ (J : Set V))).Connected)
    {D : G.ComponentCompl J} (dc : (D : Set V) ⊆ C) :
    ∃ x ∈ D, ∃ y ∈ (C : Set V) ∩ (J : Set V), G.Adj x y := by
  obtain ⟨⟨z,hz⟩⟩ := cc.nonempty
  have jne : (J : Set V).Nonempty := ⟨z,hz.2⟩
  obtain ⟨⟨x,y⟩,xd,yj,e⟩ := ComponentCompl.exists_adj_boundary_pair conn.preconnected jne D
  have ny : y ∉ (K : Set V) :=
    fun h => ComponentCompl.notMem_of_mem xd (near y h x e.symm)
  exact ⟨x,xd,y,⟨ComponentCompl.mem_of_adj x y (dc xd) ny e,yj⟩,e⟩

/-- Absorb all finite components of the intervening cut. This preserves
connectivity of each bag and the lower bounds on its branching. -/
lemma stage {V : Type} (G : SimpleGraph V)
    (conn : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (split : ∀ (K : Finset V) (C : G.ComponentCompl K), (C : Set V).Infinite →
      ∀ F : Finset V, ∃ L : Finset V, K ⊆ L ∧ F ⊆ L ∧ ∃ A B : G.ComponentCompl L,
        (A : Set V).Infinite ∧ (B : Set V).Infinite ∧
        (A : Set V) ⊆ C ∧ (B : Set V) ⊆ C ∧ Disjoint (A : Set V) (B : Set V))
    (m : ℕ) (K : Finset V) (ki : ∀ C : G.ComponentCompl K, (C : Set V).Infinite)
    (P : Set V → Prop)
    (force : ∀ C : G.ComponentCompl K, ∃ S : Set V, S ⊆ C ∧ S.Finite ∧
      ∀ A : Set V, S ⊆ A → P A) :
    ∃ L : Finset V, (∀ D : G.ComponentCompl L, (D : Set V).Infinite) ∧
      K ⊆ L ∧ (∀ x ∈ K, ∀ y, G.Adj x y → y ∈ L) ∧
      (∀ C : G.ComponentCompl K, (G.induce ((C : Set V) ∩ (L : Set V))).Connected) ∧
      ∀ C : G.ComponentCompl K, P ((C : Set V) ∩ (L : Set V)) ∧
        ∃ f : Fin m ↪ G.ComponentCompl L, ∀ i, (f i : Set V) ⊆ C := by
  classical
  obtain ⟨J,kj,near,bag,good⟩ := basic_stage G conn loc split m K ki P force
  let U := (J : Set V) ∪ {v | ∃ D : G.ComponentCompl J, v ∈ D ∧ (D : Set V).Finite}
  have fu : U.Finite := J.finite_toSet.union (small_components G conn loc J)
  let L := fu.toFinset
  have mem (x : V) : x ∈ L ↔ x ∈ U := fu.mem_toFinset
  have jl : J ⊆ L := fun x h => (mem x).mpr (Or.inl h)
  refine ⟨L,?_,kj.trans jl,fun x hx y e => jl (near x hx y e),?_,good L jl⟩
  · intro E
    obtain ⟨⟨x,xe⟩⟩ := (connected_carrier G E).nonempty
    have xu : x ∉ U := fun h => ComponentCompl.notMem_of_mem xe ((mem x).mpr h)
    have xj : x ∉ (J : Set V) := fun h => xu (Or.inl h)
    let D := G.componentComplMk xj
    have xd : x ∈ D := G.componentComplMk_mem xj
    have di : (D : Set V).Infinite := fun f => xu (Or.inr ⟨D,xd,f⟩)
    have sub : (D : Set V) ⊆ (L : Set V)ᶜ := by
      intro y yd yl
      rcases (mem y).mp yl with yj | ⟨F,yf,ff⟩
      · exact ComponentCompl.notMem_of_mem yd yj
      · have eq : F = D := ComponentCompl.pairwise_disjoint.eq
          (Set.not_disjoint_iff.mpr ⟨y,yf,yd⟩)
        exact di (eq ▸ ff)
    apply di.mono
    intro y yd
    obtain ⟨nx,he⟩ := xe
    exact ⟨sub yd,(ConnectedComponent.eq.mpr
      (((connected_carrier G D).preconnected ⟨y,yd⟩ ⟨x,xd⟩).map
        (induceHom Hom.id sub))).trans he⟩
  · intro C
    let B := (C : Set V) ∩ (J : Set V)
    have sub : B ⊆ (C : Set V) ∩ (L : Set V) := fun _ h => ⟨h.1,jl h.2⟩
    obtain ⟨⟨a,ha⟩⟩ := (bag C).nonempty
    apply connected_cover G (sub ha)
    rintro z ⟨zc,zl⟩
    rcases (mem z).mp zl with zj | ⟨D,zd,fd⟩
    · exact ⟨B,sub,bag C,ha,zc,zj⟩
    · have dc := overlap_sub kj zd zc
      obtain ⟨x,xd,y,yb,e⟩ := touches G conn near (bag C) dc
      have ds : (D : Set V) ⊆ (C : Set V) ∩ (L : Set V) :=
        fun v h => ⟨dc h,(mem v).mpr (Or.inr ⟨D,h,fd⟩)⟩
      exact ⟨B ∪ (D : Set V),Set.union_subset sub ds,
        G.connected_induce_union (bag C).preconnected (connected_carrier G D).preconnected
          yb xd e.symm,Or.inl ha,Or.inr zd⟩

lemma empty_cut {V : Type} (G : SimpleGraph V) (conn : G.Connected)
    (C : G.ComponentCompl (↑(∅ : Finset V) : Set V)) : ∀ v : V, v ∈ C := by
  obtain ⟨⟨x,_,h⟩⟩ := (connected_carrier G C).nonempty
  let f : G →g G.induce (↑(∅ : Finset V) : Set V)ᶜ :=
    ⟨fun v => ⟨v,by simp⟩,fun e => e⟩
  exact fun v => ⟨by simp,(ConnectedComponent.eq.mpr ((conn.preconnected v x).map f)).trans h⟩

lemma cut_sequence {V : Type} [Infinite V] (G : SimpleGraph V)
    (conn : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (split : ∀ (K : Finset V) (C : G.ComponentCompl K), (C : Set V).Infinite →
      ∀ F : Finset V, ∃ L : Finset V, K ⊆ L ∧ F ⊆ L ∧ ∃ A B : G.ComponentCompl L,
        (A : Set V).Infinite ∧ (B : Set V).Infinite ∧
        (A : Set V) ⊆ C ∧ (B : Set V) ⊆ C ∧ Disjoint (A : Set V) (B : Set V))
    (b : ℕ → ℕ) (P : ℕ → Set V → Prop)
    (force : ∀ (n : ℕ) (K : Finset V) (C : G.ComponentCompl K), (C : Set V).Infinite →
      ∃ S : Set V, S ⊆ C ∧ S.Finite ∧ ∀ A : Set V, S ⊆ A → P n A) :
    ∃ (K : ℕ → Finset V) (o : G.ComponentCompl (K 0)), (∀ v : V, v ∈ o) ∧
      Monotone K ∧ (∀ n, ∀ x ∈ K n, ∀ y, G.Adj x y → y ∈ K (n+1)) ∧
      (∀ n, ∀ C : G.ComponentCompl (K n),
        (G.induce ((C : Set V) ∩ (K (n+1) : Set V))).Connected) ∧
      ∀ n, ∀ C : G.ComponentCompl (K n),
        P n ((C : Set V) ∩ (K (n+1) : Set V)) ∧
        ∃ f : Fin (b n+2) ↪ G.ComponentCompl (K (n+1)), ∀ i, (f i : Set V) ⊆ C := by
  classical
  let State := {K : Finset V // ∀ C : G.ComponentCompl K, (C : Set V).Infinite}
  have step (n : ℕ) (K : State) : ∃ L : State, K.val ⊆ L.val ∧
      (∀ x ∈ K.val, ∀ y, G.Adj x y → y ∈ L.val) ∧
      (∀ C : G.ComponentCompl K.val, (G.induce ((C : Set V) ∩ (L.val : Set V))).Connected) ∧
      ∀ C : G.ComponentCompl K.val, P n ((C : Set V) ∩ (L.val : Set V)) ∧
        ∃ f : Fin (b n+2) ↪ G.ComponentCompl L.val,
        ∀ i, (f i : Set V) ⊆ C := by
    obtain ⟨L,li,h⟩ := stage G conn loc split (b n+2) K.val K.property (P n)
      (fun C => force n K.val C (K.property C))
    exact ⟨⟨L,li⟩,h⟩
  choose next good using step
  have base : ∀ C : G.ComponentCompl (↑(∅ : Finset V) : Set V), (C : Set V).Infinite :=
    fun C => Set.infinite_univ.mono (fun v _ => empty_cut G conn C v)
  let seq : ℕ → State := Nat.rec ⟨∅,base⟩ next
  let K (n : ℕ) := (seq n).val
  obtain ⟨x⟩ := conn.nonempty
  have nx : x ∉ (↑(∅ : Finset V) : Set V) := by simp
  let o := G.componentComplMk nx
  exact ⟨K,o,empty_cut G conn o,monotone_nat_of_le_succ (fun n => (good n (seq n)).1),
    fun n => (good n (seq n)).2.1,fun n => (good n (seq n)).2.2.1,
    fun n => (good n (seq n)).2.2.2⟩

/-- Including all neighbors at each stage makes the cuts exhaustive. -/
lemma covers {V : Type} (G : SimpleGraph V) (conn : G.Connected)
    (K : ℕ → Finset V) (o : G.ComponentCompl (K 0)) (whole : ∀ v : V, v ∈ o)
    (near : ∀ n, ∀ x ∈ K n, ∀ y, G.Adj x y → y ∈ K (n+1))
    (co : (G.induce ((o : Set V) ∩ (K 1 : Set V))).Connected) (v : V) :
    ∃ n, ∃ C : G.ComponentCompl (K n), v ∈ (C : Set V) ∩ (K (n+1) : Set V) := by
  classical
  obtain ⟨⟨x,_,hx⟩⟩ := co.nonempty
  have along {u w : V} (p : G.Walk u w) :
      (∃ n, u ∈ K n) → ∃ n, w ∈ K n := by
    induction p with
    | nil => exact id
    | @cons a c _ e _ ih =>
      rintro ⟨n,h⟩
      exact ih ⟨n+1,near n a h c e⟩
  obtain ⟨p⟩ := conn.preconnected x v
  have h : ∃ n, v ∈ K n := along p ⟨1,hx⟩
  have f := Nat.find_spec h
  cases eq : Nat.find h with
  | zero =>
    rw [eq] at f
    exact (ComponentCompl.notMem_of_mem (whole v) f).elim
  | succ n =>
    have vn : v ∉ (K n : Set V) := Nat.find_min h (by omega : n < Nat.find h)
    rw [eq] at f
    exact ⟨n,_,G.componentComplMk_mem vn,f⟩

/-- The tree has exactly one node for each cut component at each
depth. Its quotient graph has precisely the parent-child edges. -/
lemma build_tree {V : Type} (G : SimpleGraph V)
    (conn : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (b : ℕ → ℕ) (P : ℕ → Set V → Prop) (K : ℕ → Finset V)
    (o : G.ComponentCompl (K 0)) (whole : ∀ v : V, v ∈ o)
    (inc : Monotone K) (near : ∀ n, ∀ x ∈ K n, ∀ y, G.Adj x y → y ∈ K (n+1))
    (bag : ∀ n, ∀ C : G.ComponentCompl (K n),
      (G.induce ((C : Set V) ∩ (K (n+1) : Set V))).Connected)
    (kids : ∀ n, ∀ C : G.ComponentCompl (K n),
      P n ((C : Set V) ∩ (K (n+1) : Set V)) ∧
      ∃ f : Fin (b n+2) ↪ G.ComponentCompl (K (n+1)), ∀ i, (f i : Set V) ⊆ C) :
    ∃ (T : Type) (o : T) (p : T → T) (d : T → ℕ) (A : T → Set V),
      p o = o ∧ (∀ t, d t = 0 ↔ t = o) ∧ (∀ t, t ≠ o → d t = d (p t)+1) ∧
      (∀ t, {u | p u = t}.Finite) ∧
      (∀ t, ∃ f : Fin (b (d t)+2) ↪ T, ∀ i, p (f i) = t ∧ f i ≠ t) ∧
      (∀ t, (A t).Finite ∧ (G.induce (A t)).Connected) ∧
      (∀ t, P (d t) (A t)) ∧
      (Pairwise fun s t => Disjoint (A s) (A t)) ∧ (∀ x, ∃ t, x ∈ A t) ∧
      (∀ s t, s ≠ t → ((∃ x ∈ A s, ∃ y ∈ A t, G.Adj x y) ↔ p s = t ∨ p t = s)) := by
  classical
  let _ : Fact G.Preconnected := ⟨conn.preconnected⟩
  let _ : G.LocallyFinite := fun v => (loc v).fintype
  let T := Σ n : ℕ, G.ComponentCompl (K n)
  let O : T := ⟨0,o⟩
  let d (s : T) := s.1
  let A (s : T) := (s.2 : Set V) ∩ (K (d s+1) : Set V)
  have edge (n : ℕ) : (K n : Set V) ⊆ (K (n+1) : Set V) :=
    Finset.coe_subset.mpr (inc (Nat.le_succ n))
  let p : T → T
    | ⟨0,_⟩ => O
    | ⟨n+1,D⟩ => ⟨n,D.hom (edge n)⟩
  have eq0 (C : G.ComponentCompl (K 0)) : C = o := by
    obtain ⟨⟨x,hx⟩⟩ := (connected_carrier G C).nonempty
    exact ComponentCompl.pairwise_disjoint.eq
      (Set.not_disjoint_iff.mpr ⟨x,hx,whole x⟩)
  have cross {s t : T} (lt : d s < d t) {x y : V} (xs : x ∈ A s) (yt : y ∈ A t)
      (adj : G.Adj x y) : p t = s := by
    obtain ⟨n,C⟩ := s
    obtain ⟨m,D⟩ := t
    change n < m at lt
    have yn : y ∉ (K m : Set V) := ComponentCompl.notMem_of_mem yt.1
    have ym : y ∈ K (n+1+1) := near (n+1) x xs.2 y adj
    have h : ¬ n+1+1 ≤ m := fun h => yn (inc h ym)
    have e : m = n+1 := by omega
    subst m
    have yc : y ∈ C := ComponentCompl.mem_of_adj x y xs.1 (fun hy => yn (edge n hy)) adj
    have eq := (ComponentCompl.hom_eq_iff_not_disjoint D (edge n) C).mpr
      (Set.not_disjoint_iff.mpr ⟨y,yt.1,yc⟩)
    exact congrArg (fun F => (⟨n,F⟩ : T)) eq
  have adjacent (s : T) (ne : s ≠ p s) :
      ∃ x ∈ A s, ∃ y ∈ A (p s), G.Adj x y := by
    obtain ⟨n,D⟩ := s
    cases n with
    | zero => exact (ne (congrArg (fun F => (⟨0,F⟩ : T)) (eq0 D))).elim
    | succ n =>
      obtain ⟨x,xd,y,yb,e⟩ :=
        touches G conn (near n) (bag n (D.hom (edge n))) (D.subset_hom (edge n))
      exact ⟨x,⟨xd,near (n+1) y yb.2 x e.symm⟩,y,yb,e⟩
  refine ⟨T,O,p,d,A,rfl,?_,?_,?_,?_,?_,fun s => (kids s.1 s.2).1,?_,?_,?_⟩
  · rintro ⟨n,C⟩
    constructor
    · intro h
      change n = 0 at h
      subst n
      exact congrArg (fun F => (⟨0,F⟩ : T)) (eq0 C)
    · exact fun h => congrArg d h
  · rintro ⟨n,C⟩ ne
    cases n with
    | zero => exact (ne (congrArg (fun F => (⟨0,F⟩ : T)) (eq0 C))).elim
    | succ n => rfl
  · rintro ⟨n,C⟩
    apply ((Set.finite_range (fun D : G.ComponentCompl (K (n+1)) =>
      (⟨n+1,D⟩ : T))).insert O).subset
    rintro ⟨m,D⟩ h
    cases m with
    | zero => exact Or.inl (congrArg (fun F => (⟨0,F⟩ : T)) (eq0 D))
    | succ m =>
      have eq : m = n := congrArg d (show p ⟨m+1,D⟩ = ⟨n,C⟩ from h)
      subst m
      exact Or.inr ⟨D,rfl⟩
  · rintro ⟨n,C⟩
    obtain ⟨f,hf⟩ := (kids n C).2
    let g (i : Fin (b n+2)) : T := ⟨n+1,f i⟩
    have inj : Function.Injective g :=
      fun i j h => f.injective (eq_of_heq (Sigma.mk.inj h).2)
    refine ⟨⟨g,inj⟩,fun i => ⟨?_,?_⟩⟩
    · exact congrArg (fun F => (⟨n,F⟩ : T))
        ((ComponentCompl.hom_eq_iff_le (f i) (edge n) C).mpr (hf i))
    · exact fun h => Nat.succ_ne_self n (congrArg d h)
  · exact fun s => ⟨(K (d s+1)).finite_toSet.inter_of_right _,bag s.1 s.2⟩
  · rintro ⟨n,C⟩ ⟨m,D⟩ ne
    apply Set.disjoint_left.mpr
    intro x xc xd
    rcases lt_trichotomy n m with lt | eq | gt
    · exact ComponentCompl.notMem_of_mem xd.1 (inc lt xc.2)
    · subst m
      have h : C = D := ComponentCompl.pairwise_disjoint.eq
        (Set.not_disjoint_iff.mpr ⟨x,xc.1,xd.1⟩)
      exact ne (congrArg (fun F => (⟨n,F⟩ : T)) h)
    · exact ComponentCompl.notMem_of_mem xc.1 (inc gt xd.2)
  · intro v
    obtain ⟨n,C,h⟩ := covers G conn K o whole near (bag 0 o) v
    exact ⟨⟨n,C⟩,h⟩
  · intro s t ne
    constructor
    · rintro ⟨x,xs,y,yt,e⟩
      rcases lt_trichotomy (d s) (d t) with lt | eq | gt
      · exact Or.inr (cross lt xs yt e)
      · obtain ⟨n,C⟩ := s
        obtain ⟨m,D⟩ := t
        change n = m at eq
        subst m
        have yc : y ∈ C := ComponentCompl.mem_of_adj x y xs.1
          (ComponentCompl.notMem_of_mem yt.1) e
        have h : C = D := ComponentCompl.pairwise_disjoint.eq
          (Set.not_disjoint_iff.mpr ⟨y,yc,yt.1⟩)
        exact (ne (congrArg (fun F => (⟨n,F⟩ : T)) h)).elim
      · exact Or.inl (cross gt yt xs e.symm)
    · rintro (rfl | rfl)
      · exact adjacent s ne
      · obtain ⟨y,yt,x,xs,e⟩ := adjacent t ne.symm
        exact ⟨x,xs,y,yt,e.symm⟩

/-- The finite balls provide one branching bound for all vertices
at distance at most a given depth. -/
lemma finite_ball {V : Type} (G : SimpleGraph V)
    (conn : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (o : V) (n : ℕ) : {v | G.dist v o ≤ n}.Finite := by
  induction n with
  | zero =>
    exact (Set.finite_singleton o).subset (fun v h =>
      (conn.dist_eq_zero_iff).mp (Nat.eq_zero_of_le_zero h))
  | succ n ih =>
    classical
    apply (ih.union (near_finite G loc ih.toFinset)).subset
    intro v h
    change G.dist v o ≤ n+1 at h
    by_cases hv : v = o
    · exact Or.inl (show G.dist v o ≤ n by simp [hv])
    obtain ⟨w,e,eq⟩ := OMA.R_opg_seymours_self_minor_conjecture_R3.closer_neighbor G conn hv
    exact Or.inr ⟨w,ih.mem_toFinset.mpr (show G.dist w o ≤ n by omega),e⟩

/-- Orient each tree edge towards the root. A descending edge must
start the unique path to the root. -/
lemma orientation {V : Type}
    (G : SimpleGraph V) (tr : G.IsTree) (o : V) :
    ∃ q : V → V, (∀ v, v ≠ o → G.dist v o = G.dist (q v) o + 1) ∧
      (∀ v w, G.Adj v w → (v ≠ o ∧ q v = w) ∨ (w ≠ o ∧ q w = v)) := by
  classical
  choose p hp len using fun v => tr.connected.exists_path_of_dist v o
  let q (v : V) := (p v).snd
  have uniq (v w : V) (e : G.Adj v w) (h : G.dist v o = G.dist w o + 1) :
      v ≠ o ∧ q v = w := by
    have shortest : (Walk.cons e (p w)).length = G.dist v o := by
      rw [Walk.length_cons,len,h]
    have eq : p v = Walk.cons e (p w) := Subtype.mk.inj
      ((tr.isAcyclic.subsingleton_path v o).elim (⟨p v,hp v⟩ : G.Path v o)
        ⟨_,Walk.isPath_of_length_eq_dist _ shortest⟩)
    refine ⟨fun hvo => ?_,?_⟩
    · rw [hvo,dist_self] at h
      omega
    · exact (tr.isAcyclic.eq_snd_of_adj_start (hp v) e (by rw [eq]; simp)).symm
  refine ⟨q,?_,?_⟩
  · intro v ne
    obtain ⟨w,e,h⟩ := OMA.R_opg_seymours_self_minor_conjecture_R3.closer_neighbor
      G tr.connected ne
    rw [(uniq v w e h).2,h]
  · intro v w e
    have h := tr.dist_eq_dist_add_one_of_adj o e
    rw [dist_comm (u := o) (v := v),dist_comm (u := o) (v := w)] at h
    exact h.imp (uniq v w e) (uniq w v e.symm)

/-- In a locally finite infinite tree, beyond a ball covering any
given pins, some infinite component attaches at a single inside vertex.
On each component the ancestor just beyond the ball is constant. -/
lemma one_gate {V : Type} [Infinite V] (G : SimpleGraph V) (tr : G.IsTree)
    (loc : ∀ x, (G.neighborSet x).Finite) (Q : Finset V) :
    ∃ (K : Finset V) (C : G.ComponentCompl K) (z : V), Q ⊆ K ∧
      (C : Set V).Infinite ∧ z ∈ C ∧ ∀ x ∈ C, ∀ y ∉ C, G.Adj x y → x = z := by
  classical
  obtain ⟨o⟩ := tr.connected.nonempty
  obtain ⟨q,down,orient⟩ := orientation G tr o
  let r := Q.sup fun v => G.dist v o
  let h := finite_ball G tr.connected loc o r
  let K := h.toFinset
  have mem (v : V) : v ∈ K ↔ G.dist v o ≤ r := h.mem_toFinset
  have qk : Q ⊆ K := fun v hv => (mem v).mpr (Finset.le_sup (f := fun w => G.dist w o) hv)
  obtain ⟨x,_,nx⟩ := (Set.infinite_univ.sdiff
    (K.finite_toSet.union (small_components G tr.connected loc K))).nonempty
  have xk : x ∉ (K : Set V) := fun hx => nx (Or.inl hx)
  let C := G.componentComplMk xk
  have xc : x ∈ C := G.componentComplMk_mem xk
  have ci : (C : Set V).Infinite := fun f => nx (Or.inr ⟨C,xc,f⟩)
  let a : ℕ → V → V := Nat.rec id
    (fun _ prev v => if G.dist v o ≤ r+1 then v else prev (q v))
  let g (v : V) := a (G.dist v o) v
  have small (v : V) (hv : G.dist v o ≤ r+1) : g v = v := by
    unfold g
    cases G.dist v o with
    | zero => rfl
    | succ n => exact if_pos hv
  have up (v : V) (nv : v ≠ o) (big : q v ∉ (K : Set V)) : g v = g (q v) := by
    have l := not_le.mp (mt (mem (q v)).mpr big)
    have hv := down v nv
    have no : ¬ G.dist v o ≤ r + 1 := by omega
    unfold g
    rw [hv]
    exact if_neg no
  have move (u v : V) (nu : u ∉ (K : Set V)) (nv : v ∉ (K : Set V))
      (e : G.Adj u v) : g u = g v := by
    rcases orient u v e with ⟨ne,rfl⟩ | ⟨ne,rfl⟩
    · exact up u ne nv
    · exact (up v ne nu).symm
  have along {u v : (↑C : Set V)} (p : (G.induce (C : Set V)).Walk u v) :
      g u.val = g v.val := by
    induction p with
    | nil => rfl
    | @cons u v _ e _ ih =>
      exact (move _ _ (ComponentCompl.notMem_of_mem u.property)
        (ComponentCompl.notMem_of_mem v.property) e).trans ih
  have rim (u : V) (hu : u ∈ C) (v : V) (hv : v ∉ C) (e : G.Adj u v) : g u = u := by
    have vk : v ∈ K := Classical.byContradiction fun h' =>
      hv (ComponentCompl.mem_of_adj _ _ hu h' e)
    have vsmall := (mem v).mp vk
    apply small
    rcases orient u v e with ⟨ne,rfl⟩ | ⟨ne,rfl⟩
    · have := down u ne
      omega
    · have := down v ne
      omega
  have kne : (K : Set V).Nonempty := ⟨o,(mem o).mpr (by simp)⟩
  obtain ⟨⟨z,w⟩,zc,wk,e⟩ := ComponentCompl.exists_adj_boundary_pair
    tr.connected.preconnected kne C
  refine ⟨K,C,z,qk,ci,zc,?_⟩
  intro u hu v hv edge
  obtain ⟨p⟩ := (connected_carrier G C).preconnected ⟨u,hu⟩ ⟨z,zc⟩
  exact (rim u hu v hv edge).symm.trans
    ((along p).trans (rim z zc w (fun hw => ComponentCompl.notMem_of_mem hw wk) e))

/-- The depth bound allows us to allocate a distinct child to each
potential next vertex of a locally finite source graph. Keep one
child unused to witness properness. -/
lemma enough_children {V : Type} (G : SimpleGraph V)
    (conn : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (o : V) :
    ∃ b : ℕ → ℕ, ∀ (T : Type) (r : T) (p : T → T) (d : T → ℕ),
      p r = r → (∀ t, t ≠ r → d t = d (p t)+1) →
      (∀ t, ∃ f : Fin (b (d t)+2) ↪ T, ∀ i, p (f i) = t ∧ f i ≠ t) →
      ∃ (go : T → V → T) (free : T → T),
        (∀ t v, G.dist v o ≤ d t+1 → p (go t v) = t ∧ d (go t v) = d t+1 ∧
          go t v ≠ free t) ∧
        (∀ t v w, G.dist v o ≤ d t+1 → G.dist w o ≤ d t+1 → go t v = go t w → v = w) ∧
        (∀ t, p (free t) = t ∧ d (free t) = d t+1) := by
  classical
  let U (n : ℕ) := {v : V // G.dist v o ≤ n+1}
  let ft (n : ℕ) : Fintype (U n) := (finite_ball G conn loc o (n+1)).fintype
  let b (n : ℕ) := Fintype.card (U n)
  let e (n : ℕ) : U n ≃ Fin (b n) := Fintype.equivFin _
  refine ⟨b,?_⟩
  intro T r p d pr depth kids
  choose f hf using kids
  have plus (t : T) (i : Fin (b (d t)+2)) : d (f t i) = d t+1 := by
    have ne : f t i ≠ r := by
      intro eq
      have tr : t = r := (hf t i).1.symm.trans ((congrArg p eq).trans pr)
      exact (hf t i).2 (eq.trans tr.symm)
    rw [depth _ ne,(hf t i).1]
  let go (t : T) (v : V) : T :=
    if hv : G.dist v o ≤ d t+1 then f t (e (d t) ⟨v,hv⟩).succ.succ else t
  let free (t : T) := f t 0
  refine ⟨go,free,?_,?_,fun t => ⟨(hf t 0).1,plus t 0⟩⟩
  · intro t v h
    rw [show go t v = f t (e (d t) ⟨v,h⟩).succ.succ from dif_pos h]
    exact ⟨(hf t _).1,plus t _,fun eq => Fin.succ_ne_zero _ ((f t).injective eq)⟩
  · intro t v w hv hw eq
    unfold go at eq
    rw [dif_pos hv,dif_pos hw] at eq
    have h := (f t).injective eq
    exact congrArg Subtype.val ((e (d t)).injective (Fin.succ_injective _ (Fin.succ_injective _ h)))

/-- Embed a rooted locally finite tree below any chosen node. No
global choice of embeddings of successive levels is needed. The image
of each vertex is determined by the image of its parent. -/
lemma embed_tree {V T : Type}
    (G : SimpleGraph V) (tr : G.IsTree) (o : V)
    (q : V → V) (down : ∀ v, v ≠ o → G.dist v o = G.dist (q v) o + 1)
    (orient : ∀ v w, G.Adj v w → (v ≠ o ∧ q v = w) ∨ (w ≠ o ∧ q w = v))
    (p : T → T) (d : T → ℕ)
    (go : T → V → T) (free : T → T)
    (child : ∀ t v, G.dist v o ≤ d t+1 → p (go t v) = t ∧ d (go t v) = d t+1 ∧
      go t v ≠ free t)
    (inj : ∀ t v w, G.dist v o ≤ d t+1 → G.dist w o ≤ d t+1 → go t v = go t w → v = w)
    (free_child : ∀ t, p (free t) = t ∧ d (free t) = d t+1)
    (s : T) :
    ∃ f : V ↪ T, f o = s ∧ (∀ v w, G.Adj v w → p (f v) = f w ∨ p (f w) = f v) ∧
      ∀ v, f v ≠ free s := by
  let F : ℕ → V → T := Nat.rec (fun _ => s) (fun _ prev v => go (prev (q v)) v)
  let f (v : V) := F (G.dist v o) v
  have root : f o = s := by simp [f, F]
  have recu (v : V) (ne : v ≠ o) : f v = go (f (q v)) v := by
    unfold f
    rw [down v ne]
  have depth (n : ℕ) (v : V) (h : G.dist v o = n) : d (f v) = d s + n := by
    induction n generalizing v with
    | zero =>
      rw [tr.connected.dist_eq_zero_iff.mp h,root,Nat.add_zero]
    | succ n ih =>
      have ne : v ≠ o := fun e => by rw [e,SimpleGraph.dist_self] at h; omega
      have dr := down v ne
      have a := ih (q v) (by omega)
      rw [recu v ne,(child (f (q v)) v (by omega)).2.1,a]
      omega
  have bound (v : V) (ne : v ≠ o) : G.dist v o ≤ d (f (q v))+1 := by
    have a := depth _ (q v) rfl
    have b := down v ne
    omega
  have parent (v : V) (ne : v ≠ o) : p (f v) = f (q v) := by
    rw [recu v ne]
    exact (child _ _ (bound v ne)).1
  have inject : Function.Injective f := by
    intro v w eq
    have dv := depth _ v rfl
    have dw := depth _ w rfl
    rw [eq] at dv
    have dist : G.dist v o = G.dist w o := by omega
    by_cases ev : v = o
    · rw [ev,SimpleGraph.dist_self] at dist
      exact ev.trans (tr.connected.dist_eq_zero_iff.mp dist.symm).symm
    have ew : w ≠ o := fun e => ev (tr.connected.dist_eq_zero_iff.mp
      (dist.trans (tr.connected.dist_eq_zero_iff.mpr e)))
    have he : f (q v) = f (q w) := (parent v ev).symm.trans
      ((congrArg p eq).trans (parent w ew))
    rw [recu v ev,recu w ew,he] at eq
    exact inj _ v w (he ▸ bound v ev) (bound w ew) eq
  refine ⟨⟨f,inject⟩,root,?_,?_⟩
  · intro v w e
    rcases orient v w e with ⟨ne,rfl⟩ | ⟨ne,rfl⟩
    · exact Or.inl (parent v ne)
    · exact Or.inr (parent w ne)
  · intro v eq
    change f v = free s at eq
    by_cases h : v = o
    · have bad := (free_child s).2
      rw [h,root] at eq
      rw [←eq] at bad
      omega
    have he := (parent v h).symm.trans ((congrArg p eq).trans (free_child s).1)
    exact (child _ _ (bound v h)).2.2
      (((recu v h).symm.trans eq).trans (congrArg free he.symm))

/-- A splitting locally finite graph contains every locally finite
tree as a minor, with an arbitrary pair of roots specified and a
nonempty bag to spare. -/
theorem tree_universality {W V : Type} [Infinite V]
    (H : SimpleGraph W) (tr : H.IsTree) (hl : ∀ x, (H.neighborSet x).Finite) (w : W)
    (G : SimpleGraph V)
    (conn : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (split : ∀ (K : Finset V) (C : G.ComponentCompl K), (C : Set V).Infinite →
      ∀ F : Finset V, ∃ L : Finset V, K ⊆ L ∧ F ⊆ L ∧ ∃ A B : G.ComponentCompl L,
        (A : Set V).Infinite ∧ (B : Set V).Infinite ∧
        (A : Set V) ⊆ C ∧ (B : Set V) ⊆ C ∧ Disjoint (A : Set V) (B : Set V))
    (v : V) :
    ∃ B : W → Set V,
      (∀ x, (B x).Finite ∧ (G.induce (B x)).Connected) ∧
      (Pairwise fun x y => Disjoint (B x) (B y)) ∧
      (∀ x y, H.Adj x y → ∃ u ∈ B x, ∃ z ∈ B y, G.Adj u z) ∧
      v ∈ B w ∧ ∃ z, ∀ x, z ∉ B x := by
  obtain ⟨q,down,orient⟩ := orientation H tr w
  obtain ⟨b,hb⟩ := enough_children H tr.connected hl w
  obtain ⟨K,o,whole,inc,near,bag,kids⟩ :=
    cut_sequence G conn loc split b (fun _ _ => True)
      (fun _ _ _ _ => ⟨∅,Set.empty_subset _,Set.finite_empty,fun _ _ => trivial⟩)
  obtain ⟨T,r,p,d,A,pr,_,depth,_,manyKids,connected,_,sep,cover,edge⟩ :=
    build_tree G conn loc b (fun _ _ => True) K o whole inc near bag kids
  obtain ⟨go,free,child,inj,free_child⟩ := hb T r p d pr depth manyKids
  obtain ⟨s,vs⟩ := cover v
  obtain ⟨f,eq,preserve,unused⟩ :=
    embed_tree H tr w q down orient p d go free child inj free_child s
  obtain ⟨⟨z,hz⟩⟩ := (connected (free s)).2.nonempty
  refine ⟨fun x => A (f x),fun x => connected (f x),
    fun x y ne => sep (f.injective.ne ne),?_,(show v ∈ A (f w) from eq.symm ▸ vs),z,?_⟩
  · exact fun x y e => (edge _ _ (f.injective.ne e.ne)).mpr (preserve x y e)
  · exact fun x h => Set.disjoint_left.mp (sep (unused x)) h hz

lemma rooted_tree_minor (one : H1) {V : Type} [Countable V] [Infinite V]
    (G : SimpleGraph V) (tr : G.IsTree) (loc : ∀ x, (G.neighborSet x).Finite)
    (v : V) : ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B ∧ v ∈ B v := by
  classical
  by_contra bad
  have no : ¬ ∃ B : V → Set V,
      IsSelfMinorModel G B ∧ IsProperModel G B ∧ ∀ x ∈ ({v} : Finset V), x ∈ B x := by
    rintro ⟨B,m,h,pin⟩
    exact bad ⟨B,m,h,pin v (Finset.mem_singleton_self _)⟩
  have split := split_of_failure one G tr.connected loc {v} no
  obtain ⟨B,co,sep,edge,hv,w⟩ := tree_universality G tr loc v G tr.connected loc split v
  exact bad ⟨B,⟨fun x => (co x).2,sep,edge⟩,Or.inl w,hv⟩

/-- Move beyond the pinned ball, and use a rooted model only inside
the infinite tree there. -/
lemma tree_pins (one : H1) {V : Type} [Countable V] [Infinite V]
    (G : SimpleGraph V) (tr : G.IsTree) (loc : ∀ x, (G.neighborSet x).Finite)
    (Q : Finset V) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B ∧ ∀ x ∈ Q, x ∈ B x := by
  classical
  obtain ⟨K,C,z,qk,ci,zc,gate⟩ := one_gate G tr loc Q
  let X := (C : Set V)
  let H := G.induce X
  let _ : Infinite X := Set.infinite_coe_iff.mpr ci
  have hf (v : X) : (H.neighborSet v).Finite :=
    ((loc v).preimage (Subtype.val_injective.injOn (s := _))).subset (fun _ h => h)
  have ht : H.IsTree := ⟨connected_carrier G C,tr.isAcyclic.induce X⟩
  let a : X := ⟨z,zc⟩
  obtain ⟨B,hb,hp,pin⟩ := rooted_tree_minor one H ht hf a
  apply extend_labelled G X Q hb hp
  · exact fun x hx => (ComponentCompl.notMem_of_mem x.property (qk hx)).elim
  intro x
  by_cases hx : x = a
  · exact ⟨x,hx.symm ▸ pin,fun _ _ e => e⟩
  obtain ⟨⟨y,hy⟩⟩ := (hb.1 x).nonempty
  exact ⟨y,hy,fun v nv e => (hx (Subtype.ext (gate _ x.property v nv e))).elim⟩

lemma cycles_of_failure (one : H1) {V : Type} [Countable V] (G : SimpleGraph V)
    (loc : ∀ x, (G.neighborSet x).Finite)
    (bad : ¬ ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B)
    (K : Finset V) (C : G.ComponentCompl K) (inf : (C : Set V).Infinite) :
    ¬ (G.induce (C : Set V)).IsAcyclic := by
  classical
  intro ac
  let X := (C : Set V)
  let H := G.induce X
  let _ : Infinite X := Set.infinite_coe_iff.mpr inf
  have hf (v : X) : (H.neighborSet v).Finite :=
    ((loc v).preimage (Subtype.val_injective.injOn (s := _))).subset (fun _ h => h)
  let P : Set X := Subtype.val ⁻¹' {x | ∃ y ∈ K, G.Adj x y}
  have fp : P.Finite := (near_finite G loc K).preimage Subtype.val_injective.injOn
  obtain ⟨B,hb,hp,pin⟩ := tree_pins one H ⟨connected_carrier G C,ac⟩ hf fp.toFinset
  have labels (x : X) : ∃ y ∈ B x, ∀ v ∉ X, G.Adj x.val v → G.Adj y.val v := by
    by_cases hx : x ∈ P
    · exact ⟨x,pin x (fp.mem_toFinset.mpr hx),fun _ _ e => e⟩
    obtain ⟨⟨y,hy⟩⟩ := (hb.1 x).nonempty
    refine ⟨y,hy,?_⟩
    intro v nv e
    have vk : v ∈ K := Classical.byContradiction fun h =>
      nv (ComponentCompl.mem_of_adj _ _ x.property h e)
    exact (hx ⟨v,vk,e⟩).elim
  obtain ⟨D,hD,pD,_⟩ := extend_labelled G X ∅ hb hp (by simp) labels
  exact bad ⟨D,hD,pD⟩

/-- A cycle in a component lifts to a cycle on the original vertex
type. Its support remains inside that component. -/
lemma in_cycle {V : Type} (G : SimpleGraph V) {C : Set V}
    (h : ¬ (G.induce C).IsAcyclic) :
    ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ ∀ v ∈ p.support, v ∈ C := by
  classical
  unfold IsAcyclic at h
  push Not at h
  obtain ⟨x,p,hp⟩ := h
  let f : G.induce C →g G := ⟨Subtype.val,fun h => h⟩
  refine ⟨x.val,p.map f,hp.map (show Function.Injective f from Subtype.val_injective),?_⟩
  intro v hv
  rw [Walk.support_map] at hv
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
  exact y.property

/-- Every infinite cut component contains a finite witness forcing
m vertex-disjoint cycles with no edges between different cycles.
Take one cycle from each of m separated descendants. -/
lemma cycle_request {V : Type} (G : SimpleGraph V)
    (small : ∀ K : Finset V,
      {v | ∃ C : G.ComponentCompl K, v ∈ C ∧ (C : Set V).Finite}.Finite)
    (split : ∀ (K : Finset V) (C : G.ComponentCompl K), (C : Set V).Infinite →
      ∀ F : Finset V, ∃ L : Finset V, K ⊆ L ∧ F ⊆ L ∧ ∃ A B : G.ComponentCompl L,
        (A : Set V).Infinite ∧ (B : Set V).Infinite ∧
        (A : Set V) ⊆ C ∧ (B : Set V) ⊆ C ∧ Disjoint (A : Set V) (B : Set V))
    (cyclic : ∀ (K : Finset V) (C : G.ComponentCompl K),
      (C : Set V).Infinite → ¬ (G.induce (C : Set V)).IsAcyclic)
    (m : ℕ) (K : Finset V) (C : G.ComponentCompl K) (ci : (C : Set V).Infinite) :
    ∃ S : Set V, S ⊆ C ∧ S.Finite ∧ ∀ A : Set V, S ⊆ A →
      ∃ (x : Fin m → V) (c : ∀ i, G.Walk (x i) (x i)),
        (∀ i, (c i).IsCycle ∧ ∀ u ∈ (c i).support, u ∈ A) ∧
        ∀ i j, i ≠ j → ∀ u ∈ (c i).support, ∀ v ∈ (c j).support, u ≠ v ∧ ¬G.Adj u v := by
  classical
  obtain ⟨E,_,good⟩ := many G small split m K C ci
  obtain ⟨f,hf⟩ := good E (Finset.Subset.refl _)
  choose x c hc using fun i => in_cycle G (cyclic E (f i) (hf i).1)
  let Y (i : Fin m) := {v | v ∈ (c i).support}
  refine ⟨⋃ i, Y i,Set.iUnion_subset (fun i => ?_),
    Set.finite_iUnion (fun i => List.finite_toSet (c i).support),?_⟩
  · exact fun u h => (hf i).2 ((hc i).2 u h)
  intro A sub
  refine ⟨x,c,fun i => ⟨(hc i).1,fun u h => sub (Set.mem_iUnion.mpr ⟨i,h⟩)⟩,?_⟩
  intro i j ne u hu v hv
  have ui : u ∈ f i := (hc i).2 u hu
  have vj : v ∈ f j := (hc j).2 v hv
  have nv : v ∉ f i := fun vi =>
    Set.disjoint_left.mp (ComponentCompl.pairwise_disjoint (f.injective.ne ne)) vi vj
  exact ⟨fun h => nv (h ▸ ui),fun e => nv (ComponentCompl.mem_of_adj u v ui
    (ComponentCompl.notMem_of_mem vj) e)⟩

/-- The alternative applies to all connected countably infinite locally
finite graphs. The other restrictions in the parent are unnecessary. -/
theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R3.H2 := by
  intro one branch V _ _ G conn loc _ _ _
  classical
  by_contra bad
  have split := split_of_failure one G conn loc ∅
    (fun ⟨B,m,h,_⟩ => bad ⟨B,m,h⟩)
  have cyclic := cycles_of_failure one G loc bad
  apply bad
  apply branch V G conn loc
  intro b
  let P (n : ℕ) (A : Set V) : Prop :=
    ∃ (x : Fin (b n+2) → V) (c : ∀ i, G.Walk (x i) (x i)),
      (∀ i, (c i).IsCycle ∧ ∀ u ∈ (c i).support, u ∈ A) ∧
      ∀ i j, i ≠ j → ∀ u ∈ (c i).support, ∀ v ∈ (c j).support, u ≠ v ∧ ¬G.Adj u v
  obtain ⟨K,o,h,inc,near,bag,kids⟩ := cut_sequence G conn loc split b P
    (fun n => cycle_request G (small_components G conn loc) split cyclic (b n+2))
  exact build_tree G conn loc b P K o h inc near bag kids

end OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R3
