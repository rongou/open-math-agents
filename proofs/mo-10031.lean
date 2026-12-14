import OMAStatements.S_mo_10031

/-
Crux. For every set X : Set Point and every P : FacetPresentation X,
if X is compact and convex and its interior is nonempty, there exists
base : Point such that roofHeight base is injective on the extreme points
of roof P and the following holds. For every extreme point p of roof P
with nonempty ascendingSlice P p base, let L consist of every
E ∈ medialRoofCells P such that {p} ⊂ E and for every q ∈ cellVertices P E
with q ≠ p, roofHeight base p < roofHeight base q. The graph on L with
edges given by strict inclusion in either direction is a tree, or there
exists E ∈ L such that for every F ∈ L, E ⊆ F or F ⊆ E.
-/

namespace OMA.Medial

open S_mo_10031

noncomputable section
open Classical

private def deletion (K : Set Simplex) (a : Set Point) : Set Simplex :=
  {s ∈ K | a ∉ s}

private def link (K : Set Simplex) (a : Set Point) : Set Simplex :=
  {s | s.Nonempty ∧ a ∉ s ∧ insert a s ∈ K}

private def FaceClosed (K : Set Simplex) : Prop :=
  ∀ ⦃s t : Simplex⦄, s.Nonempty → s ⊆ t → t ∈ K → s ∈ K

private theorem chains_faceClosed (C : Set (Set Point)) :
    FaceClosed (barycentricSimplices C) := by
  intro s t hn hst ht
  exact ⟨hn, fun x hx => ht.2.1 x (hst hx),
    fun x hx y hy => ht.2.2 x (hst hx) y (hst hy)⟩

private theorem collapse_deletes (K L : Set Simplex) (h : ElementaryCollapse K L) :
    L ⊆ K := by
  obtain ⟨s, hs, t, ht, hst, hcard, hu, rfl⟩ := h
  exact fun _ hx => hx.1

private theorem collapse_link_step (K L : Set Simplex) (a : Set Point)
    (h : ElementaryCollapse K L) (hn : ∀ s ∈ K, s.Nonempty) (ha : ∀ s ∈ K, a ∉ s)
    (D : Set Simplex) (hD : ∀ s ∈ D, a ∉ s) :
    ElementaryCollapse
      (D ∪ {({a} : Simplex)} ∪ (insert a '' K))
      (D ∪ {({a} : Simplex)} ∪ (insert a '' L)) := by
  obtain ⟨s, hs, t, ht, hst, hcard, hu, rfl⟩ := h
  have has := ha s hs
  have hat := ha t ht
  have hinj {x y : Simplex} (hx : a ∉ x) (hy : a ∉ y)
      (he : insert a x = insert a y) : x = y := by
    simpa [Finset.erase_insert, hx, hy] using congrArg (fun z : Simplex => z.erase a) he
  have hins : insert a s ⊂ insert a t := by
    exact Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.insert_subset_insert _ hst.le,
        fun he => hst.ne (hinj has hat he)⟩
  refine ⟨insert a s, Or.inr ⟨s, hs, rfl⟩, insert a t,
    Or.inr ⟨t, ht, rfl⟩, hins, ?_, ?_, ?_⟩
  · simp only [Finset.card_insert_of_notMem has, Finset.card_insert_of_notMem hat, hcard]
  · intro u huK hsu
    rcases huK with (huD | husing) | ⟨w, hw, rfl⟩
    · exact (hD u huD (hsu.le (Finset.mem_insert_self _ _))).elim
    · have he : u = ({a} : Simplex) := husing
      subst u
      exact (not_lt_of_ge (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a s)) hsu).elim
    · have haw := ha w hw
      have hsw : s ⊂ w := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro z hz
          exact (Finset.mem_insert.mp (hsu.le (Finset.mem_insert_of_mem hz))).resolve_left
            (fun he => has (he ▸ hz))
        · intro he
          exact hsu.ne (congrArg (insert a) he)
      rw [hu w hw hsw]
  · ext u
    constructor
    · rintro ((huD | husing) | ⟨w, ⟨hw, hws, hwt⟩, rfl⟩)
      · exact ⟨Or.inl (Or.inl huD),
          fun he => hD u huD (he ▸ Finset.mem_insert_self a s),
          fun he => hD u huD (he ▸ Finset.mem_insert_self a t)⟩
      · have he : u = ({a} : Simplex) := husing
        subst u
        have hne (w : Simplex) (hw : a ∉ w) (hwn : w.Nonempty) :
            ({a} : Simplex) ≠ insert a w := by
          obtain ⟨z, hz⟩ := hwn
          intro h
          exact hw ((Finset.mem_singleton.mp (h.symm ▸ Finset.mem_insert_of_mem hz)) ▸ hz)
        exact ⟨Or.inl (Or.inr rfl), hne s has (hn s hs), hne t hat (hn t ht)⟩
      · exact ⟨Or.inr ⟨w, hw, rfl⟩,
          fun he => hws (hinj (ha w hw) has he),
          fun he => hwt (hinj (ha w hw) hat he)⟩
    · rintro ⟨(huD | husing) | ⟨w, hw, rfl⟩, hus, hut⟩
      · exact Or.inl (Or.inl huD)
      · exact Or.inl (Or.inr husing)
      · exact Or.inr ⟨w, ⟨hw, fun he => hus (he ▸ rfl), fun he => hut (he ▸ rfl)⟩, rfl⟩

private theorem lift_link_collapses {K L : Set Simplex}
    (D : Set Simplex) (a : Set Point)
    (hD : ∀ s ∈ D, a ∉ s)
    (hK : ∀ s ∈ K, s.Nonempty ∧ a ∉ s)
    (h : Relation.ReflTransGen ElementaryCollapse K L) :
    (∀ s ∈ L, s.Nonempty ∧ a ∉ s) ∧
      Relation.ReflTransGen ElementaryCollapse
        (D ∪ {({a} : Simplex)} ∪ (insert a '' K))
        (D ∪ {({a} : Simplex)} ∪ (insert a '' L)) := by
  induction h with
  | refl => exact ⟨hK, .refl⟩
  | tail _ hstep ih =>
    exact ⟨fun s hs => ih.1 s (collapse_deletes _ _ hstep hs),
      ih.2.tail (collapse_link_step _ _ a hstep
        (fun s hs => (ih.1 s hs).1) (fun s hs => (ih.1 s hs).2) D hD)⟩

private theorem collapse_vertex (K : Set Simplex) (a : Set Point)
    (ha : ({a} : Simplex) ∈ K)
    (hlink : Collapsible (link K a)) :
    Relation.ReflTransGen ElementaryCollapse K (deletion K a) := by
  obtain ⟨b, hb⟩ := hlink
  let D := deletion K a
  have hD (s : Simplex) (hs : s ∈ D) : a ∉ s := hs.2
  have hKsplit : D ∪ {({a} : Simplex)} ∪ (insert a '' link K a) = K := by
    ext s
    constructor
    · rintro ((hs | hs) | ⟨t, ht, rfl⟩)
      · exact hs.1
      · have he : s = ({a} : Simplex) := hs
        exact he.symm ▸ ha
      · exact ht.2.2
    · intro hs
      by_cases has : a ∈ s
      · by_cases ht : (s.erase a).Nonempty
        · have hi := Finset.insert_erase has
          exact Or.inr ⟨s.erase a, ⟨ht, Finset.notMem_erase a s, hi.symm ▸ hs⟩, hi⟩
        · have hz := Finset.not_nonempty_iff_eq_empty.mp ht
          have hi := Finset.insert_erase has
          rw [hz] at hi
          exact Or.inl (Or.inr hi.symm)
      · exact Or.inl (Or.inl ⟨hs, has⟩)
  obtain ⟨hb', hsteps⟩ :=
    lift_link_collapses D a hD (fun s (hs : s ∈ link K a) => ⟨hs.1, hs.2.1⟩) hb
  rw [hKsplit] at hsteps
  have hab : a ≠ b := by
    simpa using (hb' ({b} : Simplex) rfl).2
  have himage : insert a '' ({({b} : Simplex)} : Set Simplex) =
      {({a, b} : Simplex)} := Set.image_singleton
  rw [himage] at hsteps
  refine hsteps.tail ⟨{a}, Or.inl (Or.inr rfl), {a, b},
    Or.inr rfl, ?_, ?_, ?_, ?_⟩
  · exact Finset.ssubset_iff_subset_ne.mpr
      ⟨by simp, fun he => hab ((Finset.mem_singleton.mp
        (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).symm)⟩
  · simp [hab]
  · intro u hu hsu
    rcases hu with (huD | husing) | hupair
    · exact (hD u huD (hsu.le (Finset.mem_singleton_self a))).elim
    · exact (hsu.ne (show u = ({a} : Simplex) from husing).symm).elim
    · exact hupair
  · ext s
    constructor
    · intro hs
      exact ⟨Or.inl (Or.inl hs),
        fun he => hD s hs (he ▸ Finset.mem_singleton_self a),
        fun he => hD s hs (he ▸ Finset.mem_insert_self a ({b} : Simplex))⟩
    · intro hs
      rcases hs.1 with (hsD | hsing) | hpair
      · exact hsD
      · exact (hs.2.1 hsing).elim
      · exact (hs.2.2 hpair).elim

private theorem collapse_preserves_faces {K L : Set Simplex}
    (h : ElementaryCollapse K L) (hK : FaceClosed K) : FaceClosed L := by
  obtain ⟨s, hs, t, ht, hst, _, hu, rfl⟩ := h
  intro v u hv hvu huL
  refine ⟨hK hv hvu huL.1, ?_, ?_⟩
  · rintro rfl
    exact (lt_or_eq_of_le hvu).elim
      (fun h => huL.2.2 (hu u huL.1 h)) (fun h => huL.2.1 h.symm)
  · rintro rfl
    exact huL.2.2 (hu u huL.1 (lt_of_lt_of_le hst hvu))

private theorem cone_collapsible (a : Set Point) (K : Set Simplex)
    (hfin : K.Finite) (hK : FaceClosed K) (hn : ∀ s ∈ K, s.Nonempty)
    (ha : ({a} : Simplex) ∈ K)
    (hcone : ∀ s ∈ K, insert a s ∈ K) : Collapsible K := by
  induction K using WellFounded.induction (measure (fun K : Set Simplex => K.ncard)).wf with
  | h K ih =>
    let D := deletion K a
    by_cases hD : D.Nonempty
    · obtain ⟨s, hs, hmax⟩ := Set.exists_max_image D Finset.card
        (hfin.subset (fun _ hs => hs.1)) hD
      have hsK : s ∈ K := hs.1
      have has : a ∉ s := hs.2
      let t := insert a s
      have htK : t ∈ K := hcone s hsK
      have hst : s ⊂ t := Finset.ssubset_insert has
      let L : Set Simplex := {u ∈ K | u ≠ s ∧ u ≠ t}
      have step : ElementaryCollapse K L := by
        refine ⟨s, hsK, t, htK, hst, Finset.card_insert_of_notMem has, ?_, rfl⟩
        intro u hu hsu
        by_cases hau : a ∈ u
        · have hse : s ⊆ u.erase a := by
            intro z hz
            exact Finset.mem_erase.mpr ⟨fun he => has (he ▸ hz), hsu.le hz⟩
          have hne : (u.erase a).Nonempty := (hn s hsK).mono hse
          have huD : u.erase a ∈ D :=
            ⟨hK hne (Finset.erase_subset _ _) hu, Finset.notMem_erase _ _⟩
          have he := Finset.eq_of_subset_of_card_le hse (hmax _ huD)
          exact (Finset.insert_erase hau).symm.trans (congrArg (insert a) he.symm)
        · exact (not_lt_of_ge (hmax u ⟨hu, hau⟩) (Finset.card_lt_card hsu)).elim
      have hL : L ⊆ K := collapse_deletes _ _ step
      have hlt : L ⊂ K := Set.ssubset_iff_subset_ne.mpr
        ⟨hL, fun he => (show s ∉ L from fun hs => hs.2.1 rfl) (he.symm ▸ hsK)⟩
      have haL : ({a} : Simplex) ∈ L := by
        refine ⟨ha, ?_, ?_⟩
        · intro he
          exact has (he ▸ Finset.mem_singleton_self a)
        · obtain ⟨z, hz⟩ := hn s hsK
          intro he
          have hz' : z ∈ t := Finset.mem_insert_of_mem hz
          exact has ((Finset.mem_singleton.mp (he.symm ▸ hz')) ▸ hz)
      have hconeL (u : Simplex) (hu : u ∈ L) : insert a u ∈ L := by
        refine ⟨hcone u hu.1, fun he => has (he ▸ Finset.mem_insert_self a u), ?_⟩
        intro he
        by_cases hau : a ∈ u
        · exact hu.2.2 ((Finset.insert_eq_of_mem hau).symm.trans he)
        · have herase := congrArg (fun w : Simplex => w.erase a) he
          exact hu.2.1 (by simpa [t, Finset.erase_insert, hau, has] using herase)
      obtain ⟨r, hr⟩ := ih L (Set.ncard_lt_ncard hlt hfin) (hfin.subset hL)
        (collapse_preserves_faces step hK) (fun u hu => hn u (hL hu)) haL hconeL
      exact ⟨r, (Relation.ReflTransGen.single step).trans hr⟩
    · have he : K = {({a} : Simplex)} := by
        ext s
        constructor
        · intro hs
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨by_contra (fun h => hD ⟨s, hs, h⟩), ?_⟩
          intro z hz
          by_contra hza
          exact hD ⟨{z}, hK (Finset.singleton_nonempty z)
            (Finset.singleton_subset_iff.mpr hz) hs, by simpa using Ne.symm hza⟩
        · intro hs
          exact (show s = ({a} : Simplex) from hs).symm ▸ ha
      exact ⟨a, he ▸ Relation.ReflTransGen.refl⟩

private theorem chains_finite {C : Set (Set Point)} (hC : C.Finite) :
    (barycentricSimplices C).Finite := by
  apply (hC.toFinset.powerset.finite_toSet).subset
  intro s hs
  exact Finset.mem_powerset.mpr (fun a ha => hC.mem_toFinset.mpr (hs.2.1 a ha))

private theorem chains_singleton (a : Set Point) :
    barycentricSimplices {a} = {({a} : Simplex)} := by
  ext s
  constructor
  · intro hs
    obtain ⟨b, hb⟩ := hs.1
    have hba : b = a := hs.2.1 b hb
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hba ▸ hb, hs.2.1⟩
  · intro hs
    have he : s = ({a} : Simplex) := hs
    subst s
    simp [barycentricSimplices]

private theorem chains_deletion (C : Set (Set Point)) (a : Set Point) :
    deletion (barycentricSimplices C) a = barycentricSimplices (C \ {a}) := by
  ext s
  constructor
  · rintro ⟨⟨hn, hmem, hchain⟩, ha⟩
    exact ⟨hn, fun b hb => ⟨hmem b hb, fun he => ha (he ▸ hb)⟩, hchain⟩
  · rintro ⟨hn, hmem, hchain⟩
    exact ⟨⟨hn, fun b hb => (hmem b hb).1, hchain⟩, fun ha => (hmem a ha).2 rfl⟩

private def comparableCells {α : Type*} [PartialOrder α] (C : Set α) (a : α) : Set α :=
  {b ∈ C | a < b ∨ b < a}

private theorem chains_link {C : Set (Set Point)} {a : Set Point} (ha : a ∈ C) :
    link (barycentricSimplices C) a = barycentricSimplices (comparableCells C a) := by
  ext s
  constructor
  · rintro ⟨hn, has, hs⟩
    refine ⟨hn, ?_, fun x hx y hy =>
      hs.2.2 x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)⟩
    intro b hb
    have hab : a ≠ b := fun he => has (he ▸ hb)
    refine ⟨hs.2.1 b (Finset.mem_insert_of_mem hb), ?_⟩
    exact (hs.2.2 a (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb)).imp
      (fun h => Set.ssubset_iff_subset_ne.mpr ⟨h, hab⟩)
      (fun h => Set.ssubset_iff_subset_ne.mpr ⟨h, hab.symm⟩)
  · rintro ⟨hn, hmem, hchain⟩
    refine ⟨hn, ?_, Finset.insert_nonempty _ _, ?_, ?_⟩
    · intro hs
      exact (hmem a hs).2.elim (lt_irrefl _) (lt_irrefl _)
    · intro b hb
      exact (Finset.mem_insert.mp hb).elim (fun he => he.symm ▸ ha) (fun h => (hmem b h).1)
    · intro b hb c hc
      rcases Finset.mem_insert.mp hb with hba | hb
      · rcases Finset.mem_insert.mp hc with hca | hc
        · exact Or.inl (hba.trans hca.symm).subset
        · rw [hba]
          exact (hmem c hc).2.imp le_of_lt le_of_lt
      · rcases Finset.mem_insert.mp hc with hca | hc
        · rw [hca]
          exact ((hmem b hb).2.imp le_of_lt le_of_lt).symm
        · exact hchain b hb c hc

private def comparability {α : Type*} [PartialOrder α] (C : Set α) : SimpleGraph C where
  Adj a b := a.val < b.val ∨ b.val < a.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (lt_irrefl _) (lt_irrefl _)⟩

private def comparabilityDeletionIso (C : Set (Set Point)) (a : C) :
    SimpleGraph.Iso (comparability (C \ {a.val})) ((comparability C).induce {a}ᶜ) where
  toFun b := ⟨⟨b.val, b.prop.1⟩, fun he => b.prop.2 (congrArg Subtype.val he)⟩
  invFun b := ⟨b.val.val, b.val.prop, fun he => b.prop (Subtype.ext he)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private theorem tree_collapsible (C : Set (Set Point)) (hfin : C.Finite)
    (htree : (comparability C).IsTree) : Collapsible (barycentricSimplices C) := by
  induction C using WellFounded.induction (measure (fun C : Set (Set Point) => C.ncard)).wf with
  | h C ih =>
    letI : Fintype C := hfin.fintype
    by_cases hnt : Nontrivial C
    · letI : Nontrivial C := hnt
      obtain ⟨a, hdeg⟩ := htree.exists_vert_degree_one_of_nontrivial
      obtain ⟨b, hab, hb⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
      have hlink : comparableCells C a.val = {b.val} := by
        ext c
        constructor
        · intro hc
          exact congrArg Subtype.val (hb ⟨c, hc.1⟩ hc.2)
        · intro hc
          have he : c = b.val := hc
          exact he.symm ▸ ⟨b.prop, hab⟩
      have has : ({a.val} : Simplex) ∈ barycentricSimplices C := by
        simp [barycentricSimplices, a.prop]
      have hvertex : Collapsible (link (barycentricSimplices C) a.val) := by
        rw [chains_link a.prop, hlink, chains_singleton]
        exact ⟨b.val, .refl⟩
      have hsteps := collapse_vertex _ _ has hvertex
      rw [chains_deletion] at hsteps
      have htree' : (comparability (C \ {a.val})).IsTree :=
        (comparabilityDeletionIso C a).isTree_iff.mpr
          ⟨htree.connected.induce_compl_singleton_of_degree_eq_one hdeg,
            htree.isAcyclic.induce _⟩
      obtain ⟨z, hz⟩ := ih _ (Set.ncard_sdiff_singleton_lt_of_mem a.prop hfin)
        (hfin.subset Set.sdiff_subset) htree'
      exact ⟨z, hsteps.trans hz⟩
    · have hsub := not_nontrivial_iff_subsingleton.mp hnt
      obtain ⟨a⟩ := htree.connected.nonempty
      have he : C = {a.val} := by
        ext b
        constructor
        · intro hb
          exact congrArg Subtype.val (hsub.elim (⟨b, hb⟩ : C) a)
        · intro hb
          exact (show b = a.val from hb).symm ▸ a.prop
      rw [he, chains_singleton]
      exact ⟨a.val, .refl⟩

private theorem universal_cell_collapsible (C : Set (Set Point)) (hfin : C.Finite)
    (a : Set Point) (ha : a ∈ C) (hcmp : ∀ b ∈ C, a ⊆ b ∨ b ⊆ a) :
    Collapsible (barycentricSimplices C) := by
  apply cone_collapsible a _ (chains_finite hfin) (chains_faceClosed C)
    (fun _ hs => hs.1)
  · simp [barycentricSimplices, ha]
  · intro s hs
    refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
    · intro b hb
      exact (Finset.mem_insert.mp hb).elim (fun he => he.symm ▸ ha) (hs.2.1 b)
    · intro b hb c hc
      rcases Finset.mem_insert.mp hb with hba | hb
      · rw [hba]
        exact hcmp c ((Finset.mem_insert.mp hc).elim (fun he => he.symm ▸ ha) (hs.2.1 c))
      · rcases Finset.mem_insert.mp hc with hca | hc
        · rw [hca]
          exact (hcmp b (hs.2.1 b hb)).symm
        · exact hs.2.2 b hb c hc

private def laterLink {α : Type*} [PartialOrder α] (C : Set α) (rank : α → ℕ) (a : α) : Set α :=
  {b ∈ comparableCells C a | rank a < rank b}

private def TreeOrCone {α : Type*} [PartialOrder α] (D : Set α) : Prop :=
  (comparability D).IsTree ∨ ∃ a ∈ D, ∀ b ∈ D, a ≤ b ∨ b ≤ a

private theorem preconnected_closed_cover {E : Type*} [TopologicalSpace E]
    {U L R : Set E} (hU : IsPreconnected U) (hL : IsClosed L) (hR : IsClosed R)
    (hcov : U ⊆ L ∪ R) (hdis : ∀ ⦃x⦄, x ∈ U → x ∈ L → x ∉ R)
    (hn : (U ∩ L).Nonempty) : U ⊆ L := by
  intro y hy
  by_contra hyL
  obtain ⟨x, hx, hxL⟩ := hn
  have hopen : U ⊆ Lᶜ ∪ Rᶜ := by
    intro z hz
    by_cases hzL : z ∈ L
    · exact Or.inr (hdis hz hzL)
    · exact Or.inl hzL
  obtain ⟨z, hz, hzL, hzR⟩ := hU Lᶜ Rᶜ hL.isOpen_compl hR.isOpen_compl hopen
    ⟨y, hy, hyL⟩ ⟨x, hx, hdis hx hxL⟩
  exact (hcov hz).elim hzL hzR

private def minimumRegion {I E : Type*} (f : I → E → ℝ) (i : I) : Set E :=
  {w | ∀ j, f i w ≤ f j w}

private def minimumCells {I E : Type*} (U : Set E) (f : I → E → ℝ) : Set (Set I) :=
  {S | ∃ w ∈ U, S = {i | w ∈ minimumRegion f i}}

private theorem minimum_region_closed {I E : Type*} [TopologicalSpace E]
    (f : I → E → ℝ) (hf : ∀ i, Continuous (f i)) (i : I) :
    IsClosed (minimumRegion f i) := by
  rw [show minimumRegion f i = ⋂ j, {w | f i w ≤ f j w} by ext w; simp [minimumRegion]]
  exact isClosed_iInter fun j => isClosed_le (hf i) (hf j)

private theorem minimum_set_nonempty {I E : Type*} [Finite I] [Nonempty I]
    (f : I → E → ℝ) (w : E) : ({i | w ∈ minimumRegion f i} : Set I).Nonempty := by
  obtain ⟨i, _, hi⟩ := Set.exists_min_image Set.univ (fun i => f i w)
    (Set.toFinite _) Set.univ_nonempty
  exact ⟨i, fun j => hi j (Set.mem_univ _)⟩

private theorem minimum_cells_connected {I E : Type*} [Finite I] [Nonempty I]
    [TopologicalSpace E] (U : Set E) (f : I → E → ℝ) (hU : IsPreconnected U)
    (hf : ∀ i, Continuous (f i)) (h1 : ∀ i : I, {i} ∈ minimumCells U f) :
    (comparability (minimumCells U f)).Connected := by
  let C := minimumCells U f
  let G := comparability C
  let one (i : I) : C := ⟨{i}, h1 i⟩
  letI : Nonempty C := ⟨one (Classical.choice inferInstance)⟩
  have hreach (S : C) (i : I) (hi : i ∈ S.val) : G.Reachable (one i) S := by
    have hle : one i ≤ S := Set.singleton_subset_iff.mpr hi
    rcases hle.eq_or_lt with he | hlt
    · exact he ▸ SimpleGraph.Reachable.refl (one i)
    · exact SimpleGraph.Adj.reachable (show G.Adj (one i) S from Or.inl hlt)
  have hs (i j : I) : G.Reachable (one i) (one j) := by
    let B := {k | G.Reachable (one i) (one k)}
    let L := ⋃ k ∈ B, minimumRegion f k
    let R := ⋃ k ∈ Bᶜ, minimumRegion f k
    have hL : IsClosed L := (Set.toFinite B).isClosed_biUnion
      (fun k _ => minimum_region_closed f hf k)
    have hR : IsClosed R := (Set.toFinite Bᶜ).isClosed_biUnion
      (fun k _ => minimum_region_closed f hf k)
    have hcov : U ⊆ L ∪ R := by
      intro w _
      obtain ⟨k, hk⟩ := minimum_set_nonempty f w
      by_cases hb : k ∈ B
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨k, hb, hk⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨k, hb, hk⟩)
    have hdis (w : E) (hw : w ∈ U) (hl : w ∈ L) (hr : w ∈ R) : False := by
      obtain ⟨k, hk, hwk⟩ := Set.mem_iUnion₂.mp hl
      obtain ⟨m, hm, hwm⟩ := Set.mem_iUnion₂.mp hr
      let S : C := ⟨{a | w ∈ minimumRegion f a}, w, hw, rfl⟩
      exact hm ((hk.trans (hreach S k hwk)).trans (hreach S m hwm).symm)
    have hn : (U ∩ L).Nonempty := by
      obtain ⟨w, hw, he⟩ := h1 i
      have hi : w ∈ minimumRegion f i := by
        change i ∈ {i | w ∈ minimumRegion f i}
        rw [← he]
        exact Set.mem_singleton i
      exact ⟨w, hw, Set.mem_iUnion₂.mpr ⟨i, SimpleGraph.Reachable.refl _, hi⟩⟩
    have hUL := preconnected_closed_cover hU hL hR hcov hdis hn
    obtain ⟨w, hw, he⟩ := h1 j
    by_contra hn'
    have hj : w ∈ minimumRegion f j := by
      change j ∈ {i | w ∈ minimumRegion f i}
      rw [← he]
      exact Set.mem_singleton j
    exact hdis w hw (hUL hw) (Set.mem_iUnion₂.mpr ⟨j, hn', hj⟩)
  constructor
  intro S T
  obtain ⟨u, _, hu⟩ := S.prop
  obtain ⟨v, _, hv⟩ := T.prop
  obtain ⟨i, hi⟩ := hu.symm ▸ minimum_set_nonempty f u
  obtain ⟨j, hj⟩ := hv.symm ▸ minimum_set_nonempty f v
  exact ((hreach S i hi).symm.trans (hs i j)).trans (hreach T j hj)

private theorem acyclic_of_unique_crossing {A : Type*} (G : SimpleGraph A)
    (h : ∀ ⦃x y⦄, G.Adj x y → ∃ side : A → Prop, side x ≠ side y ∧
      ∀ ⦃a b⦄, G.Adj a b → side a ≠ side b → s(a, b) = s(x, y)) :
    G.IsAcyclic := by
  intro x w hw
  cases w with
  | nil => exact hw.not_nil (by simp)
  | @cons _ y _ hxy w =>
    obtain ⟨side, hxy', hcross⟩ := h hxy
    have hwalk {a b : A} (p : G.Walk a b)
        (hp : s(x, y) ∉ p.edges) : side a = side b := by
      induction p with
      | nil => rfl
      | @cons a b c hab p ih =>
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hp
        have he : side a = side b := by
          by_contra hn
          exact hp.1 (hcross hab hn).symm
        exact he.trans (ih hp.2)
    exact hxy' (hwalk w ((w.cons_isCycle_iff hxy).mp hw).2).symm

private theorem minimum_region_convex {I E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : I → E →ₗ[ℝ] ℝ) (i : I) :
    Convex ℝ (minimumRegion (fun j => f j) i) := by
  intro u hu v hv a b ha hb _
  change ∀ j, f i (a • u + b • v) ≤ f j (a • u + b • v)
  intro j
  simp only [map_add, map_smul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hu j) ha) (mul_le_mul_of_nonneg_left (hv j) hb)

private theorem minimum_cells_tree {I E : Type*} [Finite I] [Nonempty I]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (U : Set E) (f : I → E →ₗ[ℝ] ℝ) (hU : Convex ℝ U) (hf : ∀ i, Continuous (f i))
    (h1 : ∀ i : I, {i} ∈ minimumCells U (fun j => f j))
    (h2 : ∀ S ∈ minimumCells U (fun j => f j), ∀ a ∈ S, ∀ b ∈ S, a ≠ b → S = {a, b}) :
    (comparability (minimumCells U (fun j => f j))).IsTree := by
  refine ⟨minimum_cells_connected U _ hU.isPreconnected hf h1, ?_⟩
  apply acyclic_of_unique_crossing
  let C := minimumCells U (fun j => f j)
  let M (i : I) := minimumRegion (fun j => f j) i
  have hnon (S : C) : S.val.Nonempty := by
    obtain ⟨w, _, he⟩ := S.prop
    exact he.symm ▸ minimum_set_nonempty (fun j => f j) w
  let pick (S : C) : I := (hnon S).choose
  have hpick (S : C) : pick S ∈ S.val := (hnon S).choose_spec
  have hsingle {S T : C} (hST : S < T) : S.val = {pick S} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨hpick S, fun i hi => ?_⟩
    by_contra hn
    exact hST.ne (Subtype.ext ((h2 S S.prop _ hi _ (hpick S) hn).trans
      (h2 T T.prop _ (hST.le hi) _ (hST.le (hpick S)) hn).symm))
  have hordered (S T : C) (hST : S < T) :
      ∃ a b : I, a ≠ b ∧ S.val = {a} ∧ T.val = {a, b} := by
    obtain ⟨b, hb, hn⟩ := Set.exists_of_ssubset hST
    have hab : pick S ≠ b := fun he => hn (he ▸ hpick S)
    exact ⟨pick S, b, hab, hsingle hST, h2 _ T.prop _ (hST.le (hpick S)) _ hb hab⟩
  have hcut (S T : C) (hST : S < T) :
      ∃ color : C → Prop, color S ≠ color T ∧
        ∀ A B : C, A < B → color A ≠ color B → A = S ∧ B = T := by
    obtain ⟨a, b, hab, hS, hT⟩ := hordered S T hST
    let H := U ∩ {w | f a w = f b w}
    let R := ⋃ i ∈ ({a, b} : Set I)ᶜ, {w : E | f i w ≤ f a w}
    have hHT (w : E) (hw : w ∈ H) (hmin : w ∈ M a) :
        {i | w ∈ M i} = ({a, b} : Set I) := by
      apply h2 _ ⟨w, hw.1, rfl⟩ a hmin b _ hab
      intro i
      have he : f a w = f b w := hw.2
      change f b w ≤ f i w
      rw [← he]
      exact hmin i
    have hH : Convex ℝ H := by
      refine hU.inter ?_
      intro u hu v hv r s _ _ _
      change f a u = f b u at hu
      change f a v = f b v at hv
      change f a (r • u + s • v) = f b (r • u + s • v)
      simp only [map_add, map_smul, hu, hv]
    have hR : IsClosed R := (Set.toFinite (({a, b} : Set I)ᶜ)).isClosed_biUnion
      (fun i _ => isClosed_le (hf i) (hf a))
    have hcov : H ⊆ M a ∪ R := by
      intro w hw
      by_cases hmin : w ∈ M a
      · exact Or.inl hmin
      · change ¬ ∀ i, f a w ≤ f i w at hmin
        push_neg at hmin
        obtain ⟨i, hi⟩ := hmin
        have hne : i ∉ ({a, b} : Set I) := by
          intro hj
          rcases hj with (rfl | hj)
          · exact hi.false
          · have hj' : i = b := hj
            subst i
            exact hi.ne hw.2.symm
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, hne, hi.le⟩)
    have hdis (w : E) (hw : w ∈ H) (hmin : w ∈ M a) (hr : w ∈ R) : False := by
      obtain ⟨i, hi, hwle⟩ := Set.mem_iUnion₂.mp hr
      have him : w ∈ M i := fun j => hwle.trans (hmin j)
      exact hi (hHT w hw hmin ▸ him)
    have hn : (H ∩ M a).Nonempty := by
      obtain ⟨w, hw, he⟩ := T.prop
      have hwa : w ∈ M a := by
        change a ∈ {i | w ∈ M i}
        rw [← he, hT]
        exact Or.inl rfl
      have hwb : w ∈ M b := by
        change b ∈ {i | w ∈ M i}
        rw [← he, hT]
        exact Or.inr rfl
      exact ⟨w, ⟨hw, (hwa b).antisymm (hwb a)⟩, hwa⟩
    have hTie (w : E) (hw : w ∈ U) (he : f a w = f b w) :
        {i | w ∈ M i} = ({a, b} : Set I) := by
      have hw' : w ∈ H := ⟨hw, he⟩
      exact hHT w hw' (preconnected_closed_cover hH.isPreconnected
        (minimum_region_closed _ hf a) hR hcov hdis hn hw')
    choose rep hrepU hrep using h1
    have hrM (i : I) : rep i ∈ M i := by
      change i ∈ {j | rep i ∈ M j}
      rw [← hrep i]
      exact Set.mem_singleton i
    let side (i : I) : Prop := f a (rep i) < f b (rep i)
    have hsa : side a := (hrM a b).lt_of_ne fun he => by
      have hb : rep a ∈ M b := fun i => he ▸ hrM a i
      exact hab (Set.mem_singleton_iff.mp ((hrep a).symm ▸ hb)).symm
    have hsb : ¬ side b := not_lt_of_ge (hrM b a)
    have hsign (i : I) (w : E) (hw : w ∈ U) (hwi : w ∈ M i) (hne : f a w ≠ f b w) :
        side i ↔ f a w < f b w := by
      by_cases hia : i = a
      · subst i
        exact ⟨fun _ => (hwi b).lt_of_ne hne, fun _ => hsa⟩
      by_cases hib : i = b
      · subst i
        exact ⟨fun h => (hsb h).elim, fun h => (h.not_ge (hwi a)).elim⟩
      let W := U ∩ M i
      let L := {v | f a v < f b v}
      let R := {v | f b v < f a v}
      have hcov' : W ⊆ L ∪ R := by
        intro v hv
        rcases lt_trichotomy (f a v) (f b v) with hlt | he | hgt
        · exact Or.inl hlt
        · have hi : i ∈ ({a, b} : Set I) := hTie v hv.1 he ▸ hv.2
          exact (hi.elim hia hib).elim
        · exact Or.inr hgt
      have hout := ((hU.inter (minimum_region_convex f i)).isPreconnected).subset_or_subset
        (isOpen_lt (hf a) (hf b)) (isOpen_lt (hf b) (hf a))
        (Set.disjoint_left.mpr (fun v (hl : v ∈ L) (hr : v ∈ R) =>
          (show f a v < f b v from hl).asymm hr)) hcov'
      rcases hout with hL | hR
      · exact ⟨fun _ => hL ⟨hw, hwi⟩, fun _ => hL ⟨hrepU i, hrM i⟩⟩
      · exact ⟨fun h => (h.asymm (hR ⟨hrepU i, hrM i⟩)).elim,
          fun h => (h.asymm (hR ⟨hw, hwi⟩)).elim⟩
    let color (D : C) : Prop := if D.val = {a, b} then side b else side (pick D)
    have hcolor (D : C) (hd : D ≠ T) (i : I) (hi : i ∈ D.val) : color D = side i := by
      have hne : D.val ≠ {a, b} := fun h => hd (Subtype.ext (h.trans hT.symm))
      obtain ⟨w, hw, he⟩ := D.prop
      have hwne : f a w ≠ f b w := fun ht => hne (he.trans (hTie w hw ht))
      rw [show color D = side (pick D) by simp [color, hne]]
      have hmem (j : I) (hj : j ∈ D.val) : w ∈ M j :=
        show j ∈ {i | w ∈ M i} from he ▸ hj
      exact propext ((hsign _ w hw (hmem _ (hpick D)) hwne).trans (hsign _ w hw (hmem i hi) hwne).symm)
    have hcolT : color T = side b := by simp [color, hT]
    have hcolS : color S = side a := hcolor S hST.ne a (hS.symm ▸ Set.mem_singleton a)
    refine ⟨color, fun he => hsb (hcolT ▸ (he ▸ (hcolS.symm ▸ hsa))), ?_⟩
    intro A B hAB hne
    have hAT : A ≠ T := by
      intro he
      have hAa : a ∈ A.val := he.symm ▸ (hT.symm ▸ (Or.inl rfl : a ∈ ({a,b} : Set I)))
      have hAb : b ∈ A.val := he.symm ▸ (hT.symm ▸ (Or.inr rfl : b ∈ ({a,b} : Set I)))
      exact hab ((Set.mem_singleton_iff.mp (hsingle hAB ▸ hAa)).trans
        (Set.mem_singleton_iff.mp (hsingle hAB ▸ hAb)).symm)
    have hcA := hcolor A hAT (pick A) (hpick A)
    have hBT : B = T := by
      by_contra hn'
      exact hne (hcA.trans (hcolor B hn' (pick A) (hAB.le (hpick A))).symm)
    have hi : pick A ∈ ({a,b} : Set I) := hT ▸ (hBT ▸ hAB.le (hpick A))
    rcases hi with hi | hi
    · exact ⟨Subtype.ext ((hsingle hAB).trans (hi ▸ hS.symm)), hBT⟩
    · have hi' : pick A = b := hi
      exact (hne (hcA.trans (hi' ▸ (hBT ▸ hcolT).symm))).elim
  intro x y hxy
  rcases hxy with hxy | hyx
  · obtain ⟨color, hne, h⟩ := hcut x y hxy
    refine ⟨color, hne, fun A B hAB hc => ?_⟩
    rcases hAB with hAB | hBA
    · exact Sym2.eq_iff.mpr (Or.inl (h A B hAB hc))
    · exact Sym2.eq_iff.mpr (Or.inr ((h B A hBA hc.symm).symm))
  · obtain ⟨color, hne, h⟩ := hcut y x hyx
    refine ⟨color, hne.symm, fun A B hAB hc => ?_⟩
    rcases hAB with hAB | hBA
    · exact Sym2.eq_iff.mpr (Or.inr (h A B hAB hc))
    · exact Sym2.eq_iff.mpr (Or.inl ((h B A hBA hc.symm).symm))

private theorem treeOrCone_map {α β : Type*} [PartialOrder α] [PartialOrder β]
    {D : Set α} {E : Set β} (f : D ≃o E) (h : TreeOrCone D) : TreeOrCone E := by
  let e : SimpleGraph.Iso (comparability D) (comparability E) :=
    { toEquiv := f.toEquiv
      map_rel_iff' := by intros; exact or_congr f.lt_iff_lt f.lt_iff_lt }
  rcases h with ht | ⟨a, ha, hcmp⟩
  · exact Or.inl (e.isTree_iff.mp ht)
  · refine Or.inr ⟨f ⟨a, ha⟩, (f ⟨a, ha⟩).prop, fun b hb => ?_⟩
    let c := f.symm ⟨b, hb⟩
    have he : f c = ⟨b, hb⟩ := f.apply_symm_apply _
    have hc : (⟨a, ha⟩ : D) ≤ c ∨ c ≤ (⟨a, ha⟩ : D) := hcmp c c.prop
    rcases hc with hc | hc
    · have h' := f.monotone hc
      rw [he] at h'
      exact Or.inl h'
    · have h' := f.monotone hc
      rw [he] at h'
      exact Or.inr h'

private def transportRank {α β : Type*} [PartialOrder α] [PartialOrder β]
    {C : Set α} {D : Set β} (f : C ≃o D) (rank : α → ℕ) (b : β) : ℕ :=
  if hb : b ∈ D then rank (f.symm ⟨b, hb⟩) else 0

private theorem transportRank_apply {α β : Type*} [PartialOrder α] [PartialOrder β]
    {C : Set α} {D : Set β} (f : C ≃o D) (rank : α → ℕ) (a : C) :
    transportRank f rank (f a) = rank a := by
  rw [transportRank, dif_pos (f a).prop]
  exact congrArg (fun p : C => rank p) (f.symm_apply_apply a)

private def laterLinkOrderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    {C : Set α} {D : Set β} (f : C ≃o D) (rank : α → ℕ) (a : C) :
    laterLink C rank a ≃o laterLink D (transportRank f rank) (f a) := by
  have h (b : C) : b.val ∈ laterLink C rank a ↔
      (f b).val ∈ laterLink D (transportRank f rank) (f a) := by
    change ((b.val ∈ C ∧ (a < b ∨ b < a)) ∧ rank a < rank b) ↔
      (((f b).val ∈ D ∧ (f a < f b ∨ f b < f a)) ∧
        transportRank f rank (f a) < transportRank f rank (f b))
    rw [transportRank_apply, transportRank_apply, f.lt_iff_lt, f.lt_iff_lt]
    simp [b.prop, (f b).prop]
  let g (b : laterLink C rank a) : laterLink D (transportRank f rank) (f a) :=
    ⟨f ⟨b, b.prop.1.1⟩, (h ⟨b, b.prop.1.1⟩).mp b.prop⟩
  have hi : Function.Injective g := by
    intro b c he
    have he' : (g b).val = (g c).val := congrArg Subtype.val he
    have h₁ : f ⟨b, b.prop.1.1⟩ = f ⟨c, c.prop.1.1⟩ :=
      Subtype.ext he'
    have h₂ := f.injective h₁
    exact Subtype.ext (congrArg (fun x : C => x.val) h₂)
  have hs : Function.Surjective g := by
    intro b
    let c := f.symm ⟨b, b.prop.1.1⟩
    have he : (f c).val = b.val := congrArg Subtype.val (f.apply_symm_apply _)
    exact ⟨⟨c, (h c).mpr (he.symm ▸ b.prop)⟩, Subtype.ext he⟩
  exact ⟨Equiv.ofBijective g ⟨hi, hs⟩, fun {_ _} => f.le_iff_le⟩

private theorem rank_refining {α K : Type*} [LinearOrder K]
    (C : Set α) (hC : C.Finite) (key : α → K) :
    ∃ rank : α → ℕ, Set.InjOn rank C ∧
      ∀ a ∈ C, ∀ b ∈ C, key a < key b → rank a < rank b := by
  letI : Fintype C := hC.fintype
  let e := Fintype.equivFin C
  let tag (a : α) : ℕ := if ha : a ∈ C then (e ⟨a, ha⟩).val else 0
  have htag : Set.InjOn tag C := by
    intro a ha b hb h
    simp only [tag, dif_pos ha, dif_pos hb] at h
    exact congrArg (fun x : C => x.val) (e.injective (Fin.ext h))
  let k (a : α) : Lex (K × ℕ) := toLex (key a, tag a)
  have hk : Set.InjOn k C := by
    intro a ha b hb h
    exact htag ha hb (congrArg Prod.snd (toLex.injective h))
  let L (a : α) := {b ∈ C | k b < k a}
  have hf (a : α) : (L a).Finite := hC.subset fun _ h => h.1
  let rank (a : α) := (L a).ncard
  have hr (a b : α) (ha : a ∈ C) (h : k a < k b) : rank a < rank b := by
    apply Set.ncard_lt_ncard _ (hf b)
    refine Set.ssubset_iff_subset_ne.mpr ⟨fun x hx => ⟨hx.1, hx.2.trans h⟩, ?_⟩
    intro he
    have hb : a ∈ L b := ⟨ha, h⟩
    have h' : a ∈ L a := he.symm ▸ hb
    exact (lt_irrefl _) h'.2
  refine ⟨rank, ?_, fun a ha b _ hab => hr a b ha (Prod.Lex.lt_iff.mpr (Or.inl hab))⟩
  intro a ha b hb h
  rcases lt_trichotomy (k a) (k b) with hlt | he | hgt
  · exact ((hr a b ha hlt).ne h).elim
  · exact hk ha hb he
  · exact ((hr b a hb hgt).ne h.symm).elim

private theorem sweep_collapsible (C : Set (Set Point)) (rank : Set Point → ℕ)
    (last : Set Point) (hfin : C.Finite) (hlast : last ∈ C)
    (hinj : Set.InjOn rank C) (hmax : ∀ a ∈ C, rank a ≤ rank last)
    (hlinks : ∀ a ∈ C, a ≠ last → TreeOrCone (laterLink C rank a)) :
    Collapsible (barycentricSimplices C) := by
  induction C using WellFounded.induction (measure (fun C : Set (Set Point) => C.ncard)).wf with
  | h C ih =>
    by_cases hsingle : C = {last}
    · rw [hsingle, chains_singleton]
      exact ⟨last, .refl⟩
    · obtain ⟨a, ha, hmin⟩ := Set.exists_min_image C rank hfin ⟨last, hlast⟩
      have strict_min (b : Set Point) (hb : b ∈ C) (hne : b ≠ a) :
          rank a < rank b := (hmin b hb).lt_of_ne (fun he => hne (hinj hb ha he.symm))
      have halast : a ≠ last := by
        intro he
        apply hsingle
        ext b
        constructor
        · intro hb
          exact hinj hb hlast ((hmax b hb).antisymm (he ▸ hmin b hb))
        · intro hb
          exact (show b = last from hb).symm ▸ hlast
      have he : laterLink C rank a = comparableCells C a := by
        ext b
        exact ⟨fun hb => hb.1, fun hb => ⟨hb,
          strict_min b hb.1 (hb.2.elim (fun h => h.ne.symm) (fun h => h.ne))⟩⟩
      have hvertex : Collapsible (link (barycentricSimplices C) a) := by
        rw [chains_link ha, ← he]
        have hfin' : (laterLink C rank a).Finite := hfin.subset (fun _ h => h.1.1)
        rcases hlinks a ha halast with htree | ⟨b, hb, hcmp⟩
        · exact tree_collapsible _ hfin' htree
        · exact universal_cell_collapsible _ hfin' b hb hcmp
      have has : ({a} : Simplex) ∈ barycentricSimplices C := by
        simp [barycentricSimplices, ha]
      have hsteps := collapse_vertex _ _ has hvertex
      rw [chains_deletion] at hsteps
      have hsub : C \ {a} ⊆ C := Set.sdiff_subset
      have he' (b : Set Point) (hb : b ∈ C \ {a}) :
          laterLink (C \ {a}) rank b = laterLink C rank b := by
        ext c
        constructor
        · exact fun hc => ⟨⟨hc.1.1.1, hc.1.2⟩, hc.2⟩
        · intro hc
          refine ⟨⟨⟨hc.1.1, ?_⟩, hc.1.2⟩, hc.2⟩
          intro hca
          have h : c = a := hca
          exact (not_lt_of_ge (hmin b hb.1)) (h ▸ hc.2)
      obtain ⟨z, hz⟩ := ih _ (Set.ncard_sdiff_singleton_lt_of_mem ha hfin)
        (hfin.subset hsub) ⟨hlast, Ne.symm halast⟩ (hinj.mono hsub)
        (fun b hb => hmax b hb.1)
        (fun b hb hne => he' b hb ▸ hlinks b hb.1 hne)
      exact ⟨z, hsteps.trans hz⟩

private def slopeQuadratic (x : Point) (t : ℝ) (g : Point) : ℝ :=
  ‖g‖ ^ 2 - (t - inner ℝ g x) ^ 2

private theorem slope_exposed (x g : Point) (t : ℝ) (hx : ‖x‖ < 1) :
    ∃ p : Point, ∀ q : Point, q ≠ g → slopeQuadratic x t q ≤ slopeQuadratic x t g →
      inner ℝ p q < inner ℝ p g := by
  let p := g + (t - inner ℝ g x) • x
  refine ⟨p, ?_⟩
  intro q hq hle
  let d := q - g
  have hd : d ≠ 0 := sub_ne_zero.mpr hq
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hinner : |inner ℝ d x| < ‖d‖ :=
    (abs_real_inner_le_norm d x).trans_lt (by nlinarith)
  have habs : (inner ℝ d x) ^ 2 < ‖d‖ ^ 2 := by
    rw [← sq_abs (inner ℝ d x)]
    exact sq_lt_sq' (by linarith [abs_nonneg (inner ℝ d x)]) hinner
  have he : g + d = q := by dsimp [d]; abel
  have hs : ‖q‖ ^ 2 = ‖g‖ ^ 2 + 2 * inner ℝ g d + ‖d‖ ^ 2 := by
    rw [← he, norm_add_sq_real]
  have hi : inner ℝ q x = inner ℝ g x + inner ℝ d x := by
    rw [← he, inner_add_left]
  have hquad : slopeQuadratic x t q - slopeQuadratic x t g =
      2 * inner ℝ p d + ‖d‖ ^ 2 - (inner ℝ d x) ^ 2 := by
    simp only [slopeQuadratic, p, inner_add_left, real_inner_smul_left, hs, hi]
    rw [real_inner_comm x d]
    ring
  have hpd : inner ℝ p d < 0 := by linarith
  simpa only [d, inner_sub_right, sub_neg] using hpd

private theorem active_slope_extreme (x g : Point) (t : ℝ) (hx : ‖x‖ < 1)
    (hg : slopeQuadratic x t g = 1) :
    g ∉ convexHull ℝ (insert 0 {q : Point | q ≠ g ∧ slopeQuadratic x t q = 1}) := by
  obtain ⟨p, hp⟩ := slope_exposed x g t hx
  have hz : slopeQuadratic x t 0 < 1 := by
    simp [slopeQuadratic]
    nlinarith [sq_nonneg t]
  have hsub : insert 0 {q : Point | q ≠ g ∧ slopeQuadratic x t q = 1} ⊆
      {q : Point | inner ℝ p q < inner ℝ p g} := by
    intro q hq
    rcases hq with rfl | hq
    · exact hp 0 (fun he => (ne_of_lt hz) (he ▸ hg)) (hg.symm ▸ hz.le)
    · exact hp q hq.1 (hq.2.trans hg.symm).le
  have hconv := convex_halfSpace_lt
    (f := fun q : Point => inner ℝ p q)
    ⟨fun q r => inner_add_right _ _ _, fun r q => real_inner_smul_right _ _ _⟩
    (inner ℝ p g)
  intro h
  exact (lt_irrefl (inner ℝ p g)) (convexHull_min hsub hconv h)

private theorem feasible_slope_not_conic (x base g d : Point) (t : ℝ)
    (hx : ‖x‖ < 1) (hbase : slopeQuadratic x t base < 1)
    (hg : slopeQuadratic x t g = 1) (S : Finset Point)
    (hS : ∀ q ∈ S, q ≠ g ∧ slopeQuadratic x t q = 1)
    (hd : inner ℝ d (g - base) = 1)
    (hdS : ∀ q ∈ S, 1 ≤ inner ℝ d (q - base)) :
    ¬ ∃ w : Point → ℝ, (∀ q ∈ S, 0 ≤ w q) ∧
      g - base = ∑ q ∈ S, w q • (q - base) := by
  rintro ⟨w, hw, hcomb⟩
  obtain ⟨p, hp⟩ := slope_exposed x g t hx
  have he (y : Point) : inner ℝ y (g - base) =
      ∑ q ∈ S, w q * inner ℝ y (q - base) := by
    rw [hcomb, inner_sum]
    apply Finset.sum_congr rfl
    intro q hq
    exact real_inner_smul_right _ _ _
  have hsum : (∑ q ∈ S, w q) ≤ 1 := calc
    _ ≤ ∑ q ∈ S, w q * inner ℝ d (q - base) :=
      Finset.sum_le_sum fun q hq => by simpa using mul_le_mul_of_nonneg_left (hdS q hq) (hw q hq)
    _ = inner ℝ d (g - base) := (he d).symm
    _ = 1 := hd
  have hpos : ∃ q ∈ S, 0 < w q := by
    by_contra! h
    have hz : inner ℝ d (g - base) = 0 := by
      rw [he]
      exact Finset.sum_eq_zero fun q hq => by
        rw [le_antisymm (h q hq) (hw q hq), zero_mul]
    linarith
  have hpg : 0 < inner ℝ p (g - base) := by
    rw [inner_sub_right]
    apply sub_pos.mpr
    exact hp base (fun h => (ne_of_lt hbase) (h ▸ hg)) (hg.symm ▸ hbase.le)
  have hless (q : Point) (hq : q ∈ S) :
      inner ℝ p (q - base) < inner ℝ p (g - base) := by
    simp only [inner_sub_right]
    exact sub_lt_sub_right (hp q (hS q hq).1 ((hS q hq).2.trans hg.symm).le) _
  have hlt : (∑ q ∈ S, w q * inner ℝ p (q - base)) <
      ∑ q ∈ S, w q * inner ℝ p (g - base) := by
    apply Finset.sum_lt_sum
    · exact fun q hq => mul_le_mul_of_nonneg_left (hless q hq).le (hw q hq)
    · obtain ⟨q, hq, hqw⟩ := hpos
      exact ⟨q, hq, mul_lt_mul_of_pos_left (hless q hq) hqw⟩
  rw [← he p, ← Finset.sum_mul] at hlt
  exact (not_lt_of_ge (by simpa using mul_le_mul_of_nonneg_right hsum hpg.le)) hlt

private theorem visible_slope_projects_to_exposed_point
    (x base g d view : Point) (t : ℝ) (S : Set Point)
    (hx : ‖x‖ < 1) (hbase : slopeQuadratic x t base < 1)
    (hg : slopeQuadratic x t g = 1)
    (hS : ∀ q ∈ S, slopeQuadratic x t q = 1)
    (hdg : inner ℝ d (g - base) = 1)
    (hdS : ∀ q ∈ S, 1 ≤ inner ℝ d (q - base))
    (hvS : ∀ q ∈ S, 0 < inner ℝ view (q - base)) :
    let project := fun q : Point => (inner ℝ view (q - base))⁻¹ • (q - base)
    ∃ n : Point, inner ℝ n (project g) = 0 ∧
      ∀ q ∈ S, q ≠ g → inner ℝ n (project q) < 0 := by
  obtain ⟨p, hp⟩ := slope_exposed x g t hx
  have hpb : 0 < inner ℝ p (g - base) := by
    rw [inner_sub_right]
    apply sub_pos.mpr
    exact hp base (fun he => hbase.ne (he ▸ hg)) (hg.symm ▸ hbase.le)
  let c := inner ℝ p (g - base)
  let n := p - c • d
  refine ⟨n, ?_, ?_⟩
  · change inner ℝ n ((inner ℝ view (g - base))⁻¹ • (g - base)) = 0
    rw [real_inner_smul_right]
    have he : inner ℝ n (g - base) = 0 := by
      rw [show n = p - c • d from rfl, inner_sub_left, real_inner_smul_left, hdg,
        mul_one]
      exact sub_self _
    rw [he, mul_zero]
  · intro q hq hne
    change inner ℝ n ((inner ℝ view (q - base))⁻¹ • (q - base)) < 0
    rw [real_inner_smul_right]
    refine mul_neg_of_pos_of_neg (inv_pos.mpr (hvS q hq)) ?_
    have hlt : inner ℝ p (q - base) < c := by
      dsimp [c]
      simp only [inner_sub_right]
      exact sub_lt_sub_right (hp q hne ((hS q hq).trans hg.symm).le) _
    rw [show n = p - c • d from rfl, inner_sub_left, real_inner_smul_left]
    have hle : c ≤ c * inner ℝ d (q - base) := by
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left (hdS q hq) hpb.le)
    exact sub_neg.mpr (hlt.trans_le hle)

private abbrev LorentzPoint := ℝ × Point

private def lorentz (x y : LorentzPoint) : ℝ :=
  x.1 * y.1 - inner ℝ x.2 y.2

private theorem lorentz_comm (x y : LorentzPoint) : lorentz x y = lorentz y x := by
  simp only [lorentz, real_inner_comm x.2 y.2, mul_comm x.1 y.1]

private theorem lorentz_add (x y z : LorentzPoint) :
    lorentz x (y + z) = lorentz x y + lorentz x z := by
  simp only [lorentz, Prod.fst_add, Prod.snd_add, inner_add_right]
  ring

private theorem lorentz_smul (r : ℝ) (x y : LorentzPoint) :
    lorentz x (r • y) = r * lorentz x y := by
  change x.1 * (r * y.1) - inner ℝ x.2 (r • y.2) = r * (x.1 * y.1 - inner ℝ x.2 y.2)
  rw [real_inner_smul_right]
  ring

private theorem lorentz_add_left (x y z : LorentzPoint) :
    lorentz (x + y) z = lorentz x z + lorentz y z := by
  rw [lorentz_comm (x + y) z, lorentz_add, lorentz_comm z x, lorentz_comm z y]

private theorem lorentz_smul_left (r : ℝ) (x y : LorentzPoint) :
    lorentz (r • x) y = r * lorentz x y := by
  rw [lorentz_comm (r • x) y, lorentz_smul, lorentz_comm y x]

private theorem lorentz_sub (x y z : LorentzPoint) :
    lorentz x (y - z) = lorentz x y - lorentz x z := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ z, lorentz_add, lorentz_smul]
  ring

private theorem lorentz_sub_left (x y z : LorentzPoint) :
    lorentz (x - y) z = lorentz x z - lorentz y z := by
  rw [lorentz_comm (x - y) z, lorentz_sub, lorentz_comm z x, lorentz_comm z y]

private theorem lorentz_diag (x : LorentzPoint) :
    lorentz x x = x.1 ^ 2 - ‖x.2‖ ^ 2 := by
  rw [lorentz, real_inner_self_eq_norm_sq, pow_two x.1]

private theorem lorentz_orthogonal_negative (x y : LorentzPoint)
    (hx : lorentz x x = 1) (hxy : lorentz x y = 0) :
    lorentz y y ≤ 0 ∧ (lorentz y y = 0 → y = 0) := by
  rw [lorentz_diag] at hx ⊢
  have hprod : x.1 * y.1 = inner ℝ x.2 y.2 := by
    simpa [lorentz, sub_eq_zero] using hxy
  have hsquare : x.1 ^ 2 * y.1 ^ 2 ≤ ‖x.2‖ ^ 2 * ‖y.2‖ ^ 2 := by
    rw [← mul_pow, ← mul_pow, hprod, ← sq_abs (inner ℝ x.2 y.2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have hy : y.1 ^ 2 ≤ ‖y.2‖ ^ 2 := by
    by_contra! h
    have hp := mul_nonneg (sq_nonneg ‖x.2‖) (sub_nonneg.mpr h.le)
    rw [show x.1 ^ 2 = 1 + ‖x.2‖ ^ 2 by linarith] at hsquare
    nlinarith
  refine ⟨sub_nonpos.mpr hy, ?_⟩
  intro he
  have hv : y.1 = 0 := by
    rw [show x.1 ^ 2 = 1 + ‖x.2‖ ^ 2 by linarith,
      show ‖y.2‖ ^ 2 = y.1 ^ 2 by linarith] at hsquare
    nlinarith
  have hsp : ‖y.2‖ = 0 := by rw [hv] at he; nlinarith
  exact Prod.ext hv (norm_eq_zero.mp hsp)

private def FutureUnit (x : LorentzPoint) : Prop :=
  0 < x.1 ∧ lorentz x x = 1

private theorem lorentz_positive_iff (x y : LorentzPoint) (hx : FutureUnit x)
    (hy : lorentz y y = 1) : 0 < lorentz x y ↔ 0 < y.1 := by
  have hxnorm : ‖x.2‖ < x.1 := by
    have h := hx.2
    rw [lorentz_diag] at h
    nlinarith [hx.1, norm_nonneg x.2]
  have hynorm : ‖y.2‖ < |y.1| := by
    rw [lorentz_diag] at hy
    nlinarith [sq_abs y.1, abs_nonneg y.1, norm_nonneg y.2]
  have hinner' : |inner ℝ x.2 y.2| < x.1 * |y.1| := calc
    _ ≤ ‖x.2‖ * ‖y.2‖ := abs_real_inner_le_norm _ _
    _ ≤ x.1 * ‖y.2‖ := mul_le_mul_of_nonneg_right hxnorm.le (norm_nonneg _)
    _ < x.1 * |y.1| := mul_lt_mul_of_pos_left hynorm hx.1
  constructor
  · intro h
    by_contra! hn
    rw [abs_of_nonpos hn] at hinner'
    have hlow := (abs_lt.mp hinner').1
    dsimp [lorentz] at h
    linarith
  · intro h
    rw [abs_of_pos h] at hinner'
    exact sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) hinner')

private theorem lorentz_front_ge_one (x y : LorentzPoint) (hx : FutureUnit x)
    (hy : FutureUnit y) : 1 ≤ lorentz x y := by
  let a := lorentz x y
  have ha : 0 < a := (lorentz_positive_iff x y hx hy.2).mpr hy.1
  have horth : lorentz x (y - a • x) = 0 := by
    rw [lorentz_sub, lorentz_smul, hx.2, mul_one, sub_self]
  have h := (lorentz_orthogonal_negative x _ hx.2 horth).1
  simp only [lorentz_sub, lorentz_sub_left, lorentz_smul, lorentz_smul_left,
    hx.2, hy.2, lorentz_comm y x, ← show lorentz x y = a by rfl] at h
  change 1 - lorentz x y * lorentz x y -
    lorentz x y * (lorentz x y - lorentz x y * 1) ≤ 0 at h
  nlinarith

private def liftToHyperboloid (x : Point) : LorentzPoint :=
  ((Real.sqrt (1 - ‖x‖ ^ 2))⁻¹, (Real.sqrt (1 - ‖x‖ ^ 2))⁻¹ • x)

private theorem klein_lift_unit {x : Point} (hx : x ∈ kleinSpace) :
    FutureUnit (liftToHyperboloid x) := by
  have hx' : ‖x‖ < 1 := hx
  have hpos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hsqrt : 0 < Real.sqrt (1 - ‖x‖ ^ 2) := Real.sqrt_pos.2 hpos
  refine ⟨inv_pos.mpr hsqrt, ?_⟩
  rw [lorentz_diag]
  simp only [liftToHyperboloid, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsqrt]
  field_simp [hsqrt.ne']
  nlinarith [Real.sq_sqrt hpos.le]

private def projectToKlein (x : LorentzPoint) : Point := x.1⁻¹ • x.2

private theorem project_klein {x : LorentzPoint} (hx : FutureUnit x) :
    projectToKlein x ∈ kleinSpace := by
  have ht : 0 < x.1 := hx.1
  have h := hx.2
  rw [lorentz_diag] at h
  have hn : ‖x.2‖ < x.1 := by nlinarith [norm_nonneg x.2]
  change ‖projectToKlein x‖ < 1
  rw [projectToKlein, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div]
  exact (div_lt_one ht).mpr hn

private theorem lift_project {x : LorentzPoint} (hx : FutureUnit x) :
    liftToHyperboloid (projectToKlein x) = x := by
  have ht : 0 < x.1 := hx.1
  have h := hx.2
  rw [lorentz_diag] at h
  have hnorm : ‖projectToKlein x‖ = ‖x.2‖ / x.1 := by
    rw [projectToKlein, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div]
  have harg : 1 - ‖projectToKlein x‖ ^ 2 = (x.1⁻¹) ^ 2 := by
    rw [hnorm]
    field_simp [ht.ne']
    linarith
  simp only [liftToHyperboloid, harg, Real.sqrt_sq (inv_nonneg.mpr ht.le), inv_inv]
  exact Prod.ext rfl (by simp [projectToKlein, smul_smul, ht.ne'])

private theorem project_lift {x : Point} (hx : x ∈ kleinSpace) :
    projectToKlein (liftToHyperboloid x) = x := by
  have h := (klein_lift_unit hx).1.ne'
  change (Real.sqrt (1 - ‖x‖ ^ 2))⁻¹ ≠ 0 at h
  simp only [projectToKlein, liftToHyperboloid, smul_smul]
  rw [inv_mul_cancel₀ h, one_smul]

private theorem klein_cosh_lorentz (x y : Point) :
    coshDistance x y = lorentz (liftToHyperboloid x) (liftToHyperboloid y) := by
  simp only [coshDistance, lorentz, liftToHyperboloid, real_inner_smul_left,
    real_inner_smul_right, div_eq_mul_inv, mul_inv]
  ring

private theorem lorentz_unit_spacelike (x u z : LorentzPoint)
    (hx : lorentz x x = 1) (hxu : lorentz x u = 0)
    (hu : lorentz u u = -1) (hxz : lorentz x z = 0) :
    (lorentz u z) ^ 2 ≤ -lorentz z z ∧
      ((lorentz u z) ^ 2 = -lorentz z z → z = (-lorentz u z) • u) := by
  let a := lorentz u z
  let w := z + a • u
  have hxw : lorentz x w = 0 := by simp [w, lorentz_add, lorentz_smul, hxu, hxz]
  have hw : lorentz w w = lorentz z z + a ^ 2 := by
    simp only [w, lorentz_add, lorentz_add_left, lorentz_smul, lorentz_smul_left,
      lorentz_comm z u, hu]
    change lorentz z z + a * a + a * (a + a * -1) = lorentz z z + a ^ 2
    ring
  obtain ⟨hneg, hzero⟩ := lorentz_orthogonal_negative x w hx hxw
  refine ⟨by linarith, ?_⟩
  intro he
  have hw0 : w = 0 := hzero (by linarith)
  exact (eq_neg_of_add_eq_zero_left hw0).trans (neg_smul a u).symm

private theorem lorentz_normal_frame (x n : LorentzPoint)
    (hx : lorentz x x = 1) (hn : lorentz n n = -1) :
    ∃ u : LorentzPoint, lorentz x u = 0 ∧ lorentz u u = -1 ∧
      n = lorentz x n • x + Real.sqrt (1 + (lorentz x n) ^ 2) • u := by
  let d := lorentz x n
  let b := Real.sqrt (1 + d ^ 2)
  let w := n - d • x
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hb2 : b ^ 2 = 1 + d ^ 2 := Real.sq_sqrt (by positivity)
  have hxw : lorentz x w = 0 := by simp [w, d, lorentz_sub, lorentz_smul, hx]
  have hw : lorentz w w = -(1 + d ^ 2) := by
    simp only [w, lorentz_sub, lorentz_sub_left, lorentz_smul, lorentz_smul_left,
      lorentz_comm n x, hx, hn]
    change -1 - d * d - d * (d - d * 1) = -(1 + d ^ 2)
    ring
  refine ⟨b⁻¹ • w, by simp [lorentz_smul, hxw], ?_, ?_⟩
  · rw [lorentz_smul, lorentz_smul_left, hw, ← hb2]
    field_simp [hb.ne']
  · change n = d • x + b • b⁻¹ • (n - d • x)
    rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
    abel

private theorem lorentz_slice_support (x u y : LorentzPoint) (hx : FutureUnit x)
    (hxu : lorentz x u = 0) (hu : lorentz u u = -1) (hy : FutureUnit y) :
    let a := lorentz x y
    let b := Real.sqrt (a ^ 2 - 1)
    (-b) ≤ lorentz u y ∧ (lorentz u y = -b → y = a • x + b • u) := by
  let a := lorentz x y
  let b := Real.sqrt (a ^ 2 - 1)
  let z := y - a • x
  have ha : 1 ≤ a := lorentz_front_ge_one x y hx hy
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = a ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hxz : lorentz x z = 0 := by simp [z, a, lorentz_sub, lorentz_smul, hx.2]
  have huz : lorentz u z = lorentz u y := by
    simp [z, lorentz_sub, lorentz_smul, lorentz_comm u x, hxu]
  have hzz : lorentz z z = 1 - a ^ 2 := by
    simp only [z, lorentz_sub, lorentz_sub_left, lorentz_smul, lorentz_smul_left,
      hy.2, hx.2, lorentz_comm y x]
    change 1 - a * a - a * (a - a * 1) = 1 - a ^ 2
    ring
  obtain ⟨hle, heq⟩ := lorentz_unit_spacelike x u z hx.2 hxu hu hxz
  change -b ≤ lorentz u y ∧ (lorentz u y = -b → y = a • x + b • u)
  have habs : |lorentz u y| ≤ b := by
    apply (sq_le_sq₀ (abs_nonneg _) hb).mp
    rw [sq_abs, hb2, ← huz]
    linarith
  refine ⟨(abs_le.mp habs).1, ?_⟩
  intro he
  have hz : z = b • u := by
    have hs : (lorentz u z) ^ 2 = - lorentz z z := by
      rw [huz, he, neg_sq, hb2, hzz]
      ring
    simpa only [huz, he, neg_neg] using heq hs
  exact (sub_eq_iff_eq_add.mp hz).trans (add_comm _ _)

private theorem hyperboloid_slice_point (x u : LorentzPoint) (hx : FutureUnit x)
    (hxu : lorentz x u = 0) (hu : lorentz u u = -1) (a b : ℝ) (ha : 0 < a)
    (hab : a ^ 2 - b ^ 2 = 1) :
    FutureUnit (a • x + b • u) ∧ lorentz x (a • x + b • u) = a ∧
      lorentz u (a • x + b • u) = -b := by
  have hh : lorentz x (a • x + b • u) = a := by
    simp [lorentz_add, lorentz_smul, hx.2, hxu]
  have hu' : lorentz u (a • x + b • u) = -b := by
    simp [lorentz_add, lorentz_smul, hu, lorentz_comm u x, hxu]
  have hself : lorentz (a • x + b • u) (a • x + b • u) = 1 := by
    rw [lorentz_add_left, lorentz_smul_left, lorentz_smul_left, hh, hu']
    nlinarith
  exact ⟨⟨(lorentz_positive_iff _ _ hx hself).mp (hh.symm ▸ ha), hself⟩, hh, hu'⟩

private theorem support_nonneg_iff (a b d : ℝ) (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hab : a ^ 2 - b ^ 2 = 1) :
    0 ≤ d * a - Real.sqrt (1 + d ^ 2) * b ↔ b ≤ d := by
  have hnonneg : 0 ≤ Real.sqrt (1 + d ^ 2) * b := by positivity
  have hnonneg' : 0 ≤ d * a := mul_nonneg hd (by linarith)
  have hs := Real.sq_sqrt (show 0 ≤ 1 + d ^ 2 by positivity)
  rw [sub_nonneg, ← sq_le_sq₀ hnonneg hnonneg', mul_pow, mul_pow, hs, ← sq_le_sq₀ hb hd]
  constructor <;> intro h
  · nlinarith [congrArg (fun z : ℝ => d ^ 2 * z) hab]
  · nlinarith [congrArg (fun z : ℝ => d ^ 2 * z) hab]

private theorem support_pos_iff (a b d : ℝ) (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hab : a ^ 2 - b ^ 2 = 1) :
    0 < d * a - Real.sqrt (1 + d ^ 2) * b ↔ b < d := by
  have hnonneg : 0 ≤ Real.sqrt (1 + d ^ 2) * b := by positivity
  have hnonneg' : 0 ≤ d * a := mul_nonneg hd (by linarith)
  have hs := Real.sq_sqrt (show 0 ≤ 1 + d ^ 2 by positivity)
  rw [sub_pos, ← sq_lt_sq₀ hnonneg hnonneg', mul_pow, mul_pow, hs, ← sq_lt_sq₀ hb hd]
  constructor <;> intro h
  · nlinarith [congrArg (fun z : ℝ => d ^ 2 * z) hab]
  · nlinarith [congrArg (fun z : ℝ => d ^ 2 * z) hab]

private theorem lorentz_ball_support (x n : LorentzPoint) (r : ℝ) (hx : FutureUnit x)
    (hn : lorentz n n = -1) (hr : 0 ≤ r) (hd : 0 ≤ lorentz x n) :
    (∀ y : LorentzPoint, FutureUnit y → lorentz x y ≤ Real.cosh r → 0 ≤ lorentz n y) ↔
      Real.sinh r ≤ lorentz x n := by
  obtain ⟨u, hxu, hu, hsplit⟩ := lorentz_normal_frame x n hx.2 hn
  let d := lorentz x n
  let c := Real.sqrt (1 + d ^ 2)
  have hsplit' (y : LorentzPoint) :
      lorentz n y = d * lorentz x y + c * lorentz u y := by
    conv_lhs => rw [hsplit, lorentz_add_left, lorentz_smul_left, lorentz_smul_left]
  have hs : 0 ≤ Real.sinh r := Real.sinh_nonneg_iff.mpr hr
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  constructor
  · intro h
    let y := Real.cosh r • x + Real.sinh r • u
    obtain ⟨hy, ha, hb⟩ := hyperboloid_slice_point x u hx hxu hu (Real.cosh r) (Real.sinh r)
      (by linarith [Real.one_le_cosh r]) (Real.cosh_sq_sub_sinh_sq r)
    have hny : 0 ≤ lorentz n y := h y hy ha.le
    rw [hsplit' y, show lorentz x y = Real.cosh r from ha,
      show lorentz u y = -Real.sinh r from hb] at hny
    apply (support_nonneg_iff (Real.cosh r) (Real.sinh r) d
      (Real.one_le_cosh r) hs hd (Real.cosh_sq_sub_sinh_sq r)).mp
    change 0 ≤ d * Real.cosh r - c * Real.sinh r
    linarith
  · intro h y hy hay
    let a := lorentz x y
    let b := Real.sqrt (a ^ 2 - 1)
    have ha : 1 ≤ a := lorentz_front_ge_one x y hx hy
    have hb : 0 ≤ b := Real.sqrt_nonneg _
    have hb2 : b ^ 2 = a ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have hbs : b ≤ Real.sinh r := by
      apply (sq_le_sq₀ hb hs).mp
      rw [hb2]
      have hasq := (sq_le_sq₀ (by linarith : 0 ≤ a) (by linarith [Real.one_le_cosh r])).mpr hay
      linarith [Real.cosh_sq_sub_sinh_sq r]
    have hbound : -b ≤ lorentz u y := (lorentz_slice_support x u y hx hxu hu hy).1
    have hnonneg := (support_nonneg_iff a b d ha hb hd (by linarith)).mpr (hbs.trans h)
    rw [hsplit']
    change 0 ≤ d * a + c * lorentz u y
    linarith [mul_le_mul_of_nonneg_left hbound hc]

private theorem klein_ball_halfspace (x : Point) (n : LorentzPoint) (r : ℝ)
    (hx : x ∈ kleinSpace) (hn : lorentz n n = -1) (hr : 0 ≤ r)
    (hd : 0 ≤ lorentz (liftToHyperboloid x) n) :
    roundBall x r ⊆ {y ∈ kleinSpace | 0 ≤ lorentz n (liftToHyperboloid y)} ↔
      Real.sinh r ≤ lorentz (liftToHyperboloid x) n := by
  rw [← lorentz_ball_support _ n r (klein_lift_unit hx) hn hr hd]
  constructor
  · intro h y hy hxy
    have hp := project_klein hy
    have hball : projectToKlein y ∈ roundBall x r := by
      refine ⟨hp, ?_⟩
      rwa [klein_cosh_lorentz, lift_project hy]
    have hnonneg := (h hball).2
    rwa [lift_project hy] at hnonneg
  · intro h y hy
    refine ⟨hy.1, h (liftToHyperboloid y) (klein_lift_unit hy.1) ?_⟩
    exact (klein_cosh_lorentz x y).symm ▸ hy.2

private theorem hyperboloid_contacts (x n : LorentzPoint) (r : ℝ) (hx : FutureUnit x)
    (hn : lorentz n n = -1) (hr : 0 ≤ r) (hd : Real.sinh r ≤ lorentz x n) :
    ∃ p : LorentzPoint,
      (lorentz x n = Real.sinh r → Real.cosh r • p = x + Real.sinh r • n) ∧
      ∀ y : LorentzPoint,
      (FutureUnit y ∧ lorentz x y = Real.cosh r ∧ lorentz n y = 0) ↔
        lorentz x n = Real.sinh r ∧ y = p := by
  obtain ⟨u, hxu, hu, hsplit⟩ := lorentz_normal_frame x n hx.2 hn
  let d := lorentz x n
  let c := Real.sqrt (1 + d ^ 2)
  have hs : 0 ≤ Real.sinh r := Real.sinh_nonneg_iff.mpr hr
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hsplit' (y : LorentzPoint) :
      lorentz n y = d * lorentz x y + c * lorentz u y := by
    conv_lhs => rw [hsplit, lorentz_add_left, lorentz_smul_left, lorentz_smul_left]
  have harg : Real.sqrt (Real.cosh r ^ 2 - 1) = Real.sinh r := by
    rw [show Real.cosh r ^ 2 - 1 = Real.sinh r ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq r],
      Real.sqrt_sq hs]
  have hcEq (he : d = Real.sinh r) : c = Real.cosh r := by
    dsimp [c]
    rw [he, show 1 + Real.sinh r ^ 2 = Real.cosh r ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq r],
      Real.sqrt_sq (by linarith [Real.one_le_cosh r] : 0 ≤ Real.cosh r)]
  let p := Real.cosh r • x + Real.sinh r • u
  refine ⟨p, ?_, fun y => ⟨?_, ?_⟩⟩
  · intro he
    change d = Real.sinh r at he
    have hnormal : n = Real.sinh r • x + Real.cosh r • u := by
      change n = d • x + c • u at hsplit
      rwa [hcEq he, he] at hsplit
    rw [hnormal]
    simp only [p, smul_add, smul_smul, mul_comm (Real.sinh r) (Real.cosh r)]
    have hcoeff : Real.cosh r * Real.cosh r = 1 + Real.sinh r * Real.sinh r := by
      nlinarith [Real.cosh_sq_sub_sinh_sq r]
    rw [hcoeff, add_smul, one_smul, add_assoc]
  · rintro ⟨hy, hxy, hny⟩
    obtain ⟨hle, heq⟩ := lorentz_slice_support x u y hx hxu hu hy
    rw [hxy, harg] at hle heq
    rw [hsplit', hxy] at hny
    have he : d = Real.sinh r := by
      by_contra hne
      have hp := (support_pos_iff (Real.cosh r) (Real.sinh r) d
        (Real.one_le_cosh r) hs (hs.trans hd) (Real.cosh_sq_sub_sinh_sq r)).mpr
          (hd.lt_of_ne (fun hin => hne hin.symm))
      linarith [mul_le_mul_of_nonneg_left hle hc.le]
    refine ⟨he, heq ?_⟩
    have hprod : c * (lorentz u y + Real.sinh r) = 0 := by
      rw [hcEq he, he] at hny
      rw [mul_add, hcEq he]
      linarith
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hprod).resolve_left hc.ne')
  · rintro ⟨he, rfl⟩
    change d = Real.sinh r at he
    obtain ⟨hp, hxp, hup⟩ := hyperboloid_slice_point x u hx hxu hu
      (Real.cosh r) (Real.sinh r) (by linarith [Real.one_le_cosh r]) (Real.cosh_sq_sub_sinh_sq r)
    refine ⟨hp, hxp, ?_⟩
    rw [hsplit' p, show lorentz x p = Real.cosh r from hxp,
      show lorentz u p = -Real.sinh r from hup, hcEq he, he]
    ring

private theorem normalized_support (u p : Point) (b : ℝ) (hu : u ≠ 0)
    (hp : p ∈ kleinSpace) (hb : inner ℝ u p = b) :
    ∃ (g : Point) (s : ℝ), ‖g‖ ^ 2 - s ^ 2 = 1 ∧
      (∀ x : Point, inner ℝ u x ≤ b ↔ 0 ≤ s + inner ℝ g x) ∧
      (∀ x : Point, inner ℝ u x = b ↔ s + inner ℝ g x = 0) := by
  have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hp' : ‖p‖ < 1 := hp
  have hLt : |b| < ‖u‖ := by
    rw [← hb]
    exact (abs_real_inner_le_norm _ _).trans_lt (by nlinarith)
  have hpos : 0 < ‖u‖ ^ 2 - b ^ 2 := by
    have h := sq_lt_sq' (by linarith [abs_nonneg b]) hLt
    rw [sq_abs] at h
    linarith
  let k := Real.sqrt (‖u‖ ^ 2 - b ^ 2)
  have hk : 0 < k := Real.sqrt_pos.2 hpos
  have hk2 : k ^ 2 = ‖u‖ ^ 2 - b ^ 2 := Real.sq_sqrt hpos.le
  refine ⟨(-k⁻¹) • u, k⁻¹ * b, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hk)]
    field_simp [hk.ne']
    linarith
  · intro x
    rw [real_inner_smul_left]
    rw [show k⁻¹ * b + -k⁻¹ * inner ℝ u x = k⁻¹ * (b - inner ℝ u x) by ring]
    exact sub_nonneg.symm.trans (mul_nonneg_iff_of_pos_left (inv_pos.mpr hk)).symm
  · intro x
    rw [real_inner_smul_left]
    rw [show k⁻¹ * b + -k⁻¹ * inner ℝ u x = k⁻¹ * (b - inner ℝ u x) by ring]
    exact ⟨fun he => by rw [he, sub_self, mul_zero],
      fun he => (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (inv_ne_zero hk.ne'))).symm⟩

private theorem lorentz_affine_support (x g : Point) (s : ℝ) :
    lorentz (s, -g) (liftToHyperboloid x) =
      (s + inner ℝ g x) / Real.sqrt (1 - ‖x‖ ^ 2) := by
  simp only [lorentz, liftToHyperboloid, real_inner_smul_right, inner_neg_left, div_eq_mul_inv]
  ring

private theorem hyperboloid_centers_eq_of_two_contacts
    (x y p q : LorentzPoint) (R S : ℝ) (hx : FutureUnit x) (hy : FutureUnit y)
    (hp : FutureUnit p) (hq : FutureUnit q) (hne : p ≠ q)
    (hpR : lorentz x p = R) (hqR : lorentz x q = R)
    (hpS : lorentz y p = S) (hqS : lorentz y q = S)
    (hxy : ∀ z, FutureUnit z → lorentz x z ≤ R → lorentz y z ≤ S) :
    x = y := by
  by_contra! hdiff
  let a := lorentz x y
  let w := a • x - y
  have ha : 1 ≤ a := lorentz_front_ge_one x y hx hy
  have hxw : lorentz x w = 0 := by simp [w, a, lorentz_sub, lorentz_smul, hx.2]
  have hww : lorentz w w = 1 - a ^ 2 := by
    simp only [w, lorentz_sub_left, lorentz_sub, lorentz_smul, lorentz_smul_left,
      hx.2, hy.2, lorentz_comm y x]
    change a * (a * 1 - a) - (a * a - 1) = 1 - a ^ 2
    ring
  have hap : 1 < a := ha.lt_of_ne (fun he => by
    have hw0 := (lorentz_orthogonal_negative x w hx.2 hxw).2
      (by rw [hww, ← he]; norm_num)
    exact hdiff (by simpa [w, ← he, sub_eq_zero] using hw0))
  let b := Real.sqrt (a ^ 2 - 1)
  have hb : 0 < b := Real.sqrt_pos.2 (by nlinarith)
  have hb2 : b ^ 2 = a ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  let u := b⁻¹ • w
  have hxu : lorentz x u = 0 := by simp [u, lorentz_smul, hxw]
  have hu : lorentz u u = -1 := by
    simp only [u, lorentz_smul, lorentz_smul_left, hww]
    rw [show 1 - a ^ 2 = -(b ^ 2) by linarith]
    field_simp [hb.ne']
  have hsplit : y = a • x - b • u := by
    change y = a • x - b • b⁻¹ • w
    rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
    dsimp [w]
    abel
  have hsplit' (z : LorentzPoint) :
      lorentz y z = a * lorentz x z - b * lorentz u z := by
    conv_lhs => rw [hsplit, lorentz_sub_left, lorentz_smul_left, lorentz_smul_left]
  have hR : 1 ≤ R := hpR ▸ lorentz_front_ge_one x p hx hp
  let c := Real.sqrt (R ^ 2 - 1)
  have hc2 : c ^ 2 = R ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  let z := R • x + c • u
  obtain ⟨hz, hxz, huz⟩ := hyperboloid_slice_point x u hx hxu hu R c
    (by linarith) (by linarith)
  have hmax : a * R + b * c ≤ S := by
    have hs := hxy z hz hxz.le
    rw [hsplit' z, show lorentz x z = R from hxz, show lorentz u z = -c from huz] at hs
    linarith
  have unique (v : LorentzPoint) (hv : FutureUnit v)
      (hvR : lorentz x v = R) (hvS : lorentz y v = S) : v = z := by
    obtain ⟨hle, heq⟩ := lorentz_slice_support x u v hx hxu hu hv
    rw [hvR] at hle heq
    rw [hsplit' v, hvR] at hvS
    change -c ≤ lorentz u v at hle
    apply heq
    change lorentz u v = -c
    have hy1 := mul_le_mul_of_nonneg_left hle hb.le
    have h1 : b * (lorentz u v + c) = 0 := by
      rw [mul_add]
      linarith
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h1).resolve_left hb.ne')
  exact hne ((unique p hp hpR hpS).trans (unique q hq hqR hqS).symm)

private theorem maximal_of_two_contacts (X : Set Point) (x : Point) (r : ℝ)
    (hx : x ∈ kleinSpace) (hr : 0 < r)
    (hball : roundBall x r ⊆ X)
    (hpq : ∃ p ∈ frontier X, ∃ q ∈ frontier X, p ≠ q ∧
      onSphere x r p ∧ onSphere x r q) : IsMedialBall X x r := by
  refine ⟨hx, hr, hball, ?_, hpq⟩
  intro y hy s hs hbig hnest
  obtain ⟨p, hp, q, hq, hpq, hpR, hqR⟩ := hpq
  have hballInterior (z : Point) (hz : z ∈ kleinSpace) (hl : coshDistance y z < Real.cosh s) :
      z ∈ interior X := by
    have hnorm : ‖z‖ < 1 := hz
    let T : Set Point := {v | ‖v‖ < 1 ∧ coshDistance y v < Real.cosh s}
    have hopen : IsOpen T := by
      have hcont : ContinuousOn (coshDistance y) kleinSpace := by
        have hnum : Continuous (fun v : Point => 1 - inner ℝ y v) :=
          continuous_const.sub (continuous_const.inner continuous_id)
        have hden : Continuous (fun v : Point =>
            Real.sqrt (1 - ‖y‖ ^ 2) * Real.sqrt (1 - ‖v‖ ^ 2)) :=
          continuous_const.mul (Real.continuous_sqrt.comp
            (continuous_const.sub (continuous_norm.pow 2)))
        refine hnum.continuousOn.div hden.continuousOn ?_
        intro v hv
        have hy' : ‖y‖ < 1 := hy
        have hv' : ‖v‖ < 1 := hv
        exact mul_ne_zero (Real.sqrt_pos.2 (by nlinarith [norm_nonneg y])).ne'
          (Real.sqrt_pos.2 (by nlinarith [norm_nonneg v])).ne'
      have hk : IsOpen kleinSpace := isOpen_lt continuous_norm continuous_const
      exact hcont.isOpen_inter_preimage hk (isOpen_Iio (a := Real.cosh s))
    have hsub : T ⊆ X := fun v hv => hbig ⟨hv.1, hv.2.le⟩
    exact interior_maximal hsub hopen ⟨hz, hl⟩
  have sphere_of_frontier (z : Point) (hz : z ∈ frontier X) (hR : onSphere x r z) :
      coshDistance y z = Real.cosh s := by
    have hsmall : z ∈ roundBall x r := ⟨hR.1, hR.2.le⟩
    have hmem := hnest hsmall
    exact hmem.2.eq_of_not_lt (fun hlt => hz.2 (hballInterior z hR.1 hlt))
  have hpS := sphere_of_frontier p hp hpR
  have hqS := sphere_of_frontier q hq hqR
  have hcenters := hyperboloid_centers_eq_of_two_contacts (liftToHyperboloid x)
    (liftToHyperboloid y) (liftToHyperboloid p) (liftToHyperboloid q)
    (Real.cosh r) (Real.cosh s) (klein_lift_unit hx) (klein_lift_unit hy)
    (klein_lift_unit hpR.1) (klein_lift_unit hqR.1)
    (fun he => hpq (by
      simpa only [project_lift hpR.1, project_lift hqR.1] using congrArg projectToKlein he))
    ((klein_cosh_lorentz x p) ▸ hpR.2) ((klein_cosh_lorentz x q) ▸ hqR.2)
    ((klein_cosh_lorentz y p) ▸ hpS) ((klein_cosh_lorentz y q) ▸ hqS) (by
      intro z hz hle
      have hmem : projectToKlein z ∈ roundBall x r := ⟨project_klein hz, by
        rwa [klein_cosh_lorentz, lift_project hz]⟩
      have h := (hnest hmem).2
      rwa [klein_cosh_lorentz, lift_project hz] at h)
  have hxy : x = y := by
    simpa only [project_lift hx, project_lift hy] using congrArg projectToKlein hcenters
  subst y
  have he := hpR.2.symm.trans hpS
  intro z hz
  exact ⟨hz.1, he.symm ▸ hz.2⟩

private theorem exposed_face_hull (V : Finset Point) (F : Set Point)
    (hF : IsFace (convexHull ℝ (↑V : Set Point)) F) :
    F = convexHull ℝ (F ∩ (↑V : Set Point)) := by
  let X := convexHull ℝ (↑V : Set Point)
  obtain ⟨hne, u, b, hu, hX, hF⟩ := hF
  have hconv : Convex ℝ F := by
    intro x hx y hy a c ha hc hac
    rw [hF] at hx hy ⊢
    exact ⟨convex_convexHull ℝ (↑V : Set Point) hx.1 hy.1 ha hc hac, by
      change inner ℝ u (a • x + c • y) = b
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx.2, hy.2,
        ← add_mul, hac, one_mul]⟩
  have hcont : Continuous (fun x : Point => inner ℝ u x) := continuous_const.inner continuous_id
  have hcomp : IsCompact F := by
    rw [hF]
    exact (V.finite_toSet.isCompact_convexHull ℝ).inter_right (isClosed_eq hcont continuous_const)
  have hext : IsExtreme ℝ X F := by
    refine ⟨fun x hx => (hF ▸ hx).1, ?_⟩
    intro x hx y hy z hz hseg
    obtain ⟨a, c, ha, hc, hac, rfl⟩ := hseg
    rw [hF] at hz ⊢
    have hzeq : inner ℝ u (a • x + c • y) = b := hz.2
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hzeq
    refine ⟨hx, le_antisymm (hX x hx) ?_⟩
    by_contra! hlt
    have hxlt := mul_lt_mul_of_pos_left hlt ha
    have hyLe := mul_le_mul_of_nonneg_left (hX y hy) hc.le
    nlinarith [congrArg (fun i : ℝ => i * b) hac]
  have hsub : F.extremePoints ℝ ⊆ F ∩ (↑V : Set Point) := fun x hx =>
    ⟨extremePoints_subset hx, extremePoints_convexHull_subset
      (hext.extremePoints_subset_extremePoints hx)⟩
  apply le_antisymm
  · have hclosed := (V.finite_toSet.subset (Set.inter_subset_right :
      F ∩ (↑V : Set Point) ⊆ ↑V)).isClosed_convexHull ℝ
    calc
      F = closure (convexHull ℝ (F.extremePoints ℝ)) :=
        (closure_convexHull_extremePoints hcomp hconv).symm
      _ ⊆ convexHull ℝ (F ∩ (↑V : Set Point)) :=
        closure_minimal (convexHull_mono hsub) hclosed
  · exact convexHull_min Set.inter_subset_left hconv

private theorem exposed_faces_finite (V : Finset Point) :
    {F | IsFace (convexHull ℝ (↑V : Set Point)) F}.Finite := by
  apply (V.finite_toSet.finite_subsets.image (convexHull ℝ)).subset
  intro F hF
  exact ⟨F ∩ (↑V : Set Point), Set.inter_subset_right, (exposed_face_hull V F hF).symm⟩

private theorem point_finrank : Module.finrank ℝ Point = 3 := by
  simp [Point, EuclideanSpace]

private theorem normal_hyperplane_finrank (u : Point) (hu : u ≠ 0) :
    Module.finrank ℝ ↥(ℝ ∙ u)ᗮ = 2 := by
  letI : Fact (Module.finrank ℝ Point = 2 + 1) := ⟨point_finrank⟩
  exact Submodule.finrank_orthogonal_span_singleton hu

private theorem affineSpan_support {F : Set Point} (p u : Point)
    (h : ∀ y ∈ F, inner ℝ u y = inner ℝ u p) :
    affineSpan ℝ F ≤ AffineSubspace.mk' p (ℝ ∙ u)ᗮ := by
  apply affineSpan_le.mpr
  intro y hy
  change y ∈ AffineSubspace.mk' p (ℝ ∙ u)ᗮ
  rw [AffineSubspace.mem_mk', Submodule.mem_orthogonal_singleton_iff_inner_right]
  change inner ℝ u (y - p) = 0
  rw [inner_sub_right, h y hy, sub_self]

private theorem full_span_normal_detected (V : Finset Point)
    (hint : (interior (convexHull ℝ (↑V : Set Point))).Nonempty)
    (p w : Point) (hw : w ≠ 0) :
    ∃ v ∈ V, inner ℝ w (v - p) ≠ 0 := by
  by_contra! hz
  have h := affineSpan_support (F := (↑V : Set Point)) p w fun v hv => by
    simpa only [inner_sub_right, sub_eq_zero] using hz v hv
  rw [affineSpan_eq_top_of_nonempty_interior hint, top_le_iff] at h
  have hd := congrArg AffineSubspace.direction h
  rw [AffineSubspace.direction_top, AffineSubspace.direction_mk'] at hd
  have hr := congrArg (fun K : Submodule ℝ Point => Module.finrank ℝ K) hd
  rw [finrank_top, point_finrank, normal_hyperplane_finrank w hw] at hr
  omega

private theorem support_on_hull (V : Finset Point) (u : Point) (b : ℝ)
    (h : ∀ v ∈ V, inner ℝ u v ≤ b) :
    ∀ v ∈ convexHull ℝ (↑V : Set Point), inner ℝ u v ≤ b := by
  exact convexHull_min (t := {v | inner ℝ u v ≤ b}) h
    (convex_halfSpace_le
      ⟨fun x y => inner_add_right _ _ _, fun r x => real_inner_smul_right _ _ _⟩ b)

private theorem exposed_face_extend (V : Finset Point)
    (hint : (interior (convexHull ℝ (↑V : Set Point))).Nonempty)
    (F : Set Point) (hF : IsFace (convexHull ℝ (↑V : Set Point)) F)
    (hdim : faceDimension F < 2) :
    ∃ G, IsFace (convexHull ℝ (↑V : Set Point)) G ∧ F ⊆ G ∧
      faceDimension F < faceDimension G := by
  let X := convexHull ℝ (↑V : Set Point)
  obtain ⟨⟨p, hp⟩, u, b, hu, hX, hEq⟩ := hF
  have hpEq : inner ℝ u p = b := (hEq ▸ hp).2
  let D := (affineSpan ℝ F).direction
  have hDu : D ≤ (ℝ ∙ u)ᗮ := by
    have h := AffineSubspace.direction_le (affineSpan_support (F := F) p u
      (fun y hy => (hEq ▸ hy).2.trans hpEq.symm))
    rwa [AffineSubspace.direction_mk'] at h
  have huD : u ∈ Dᗮ := by
    apply (D.mem_orthogonal u).mpr
    intro z hz
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hDu hz)
  have hDdim : 1 < Module.finrank ℝ ↥Dᗮ := by
    have h := D.finrank_add_finrank_orthogonal
    rw [point_finrank] at h
    change Module.finrank ℝ D < 2 at hdim
    omega
  have huv : (ℝ ∙ u) < Dᗮ := by
    refine lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem u _).mpr huD) ?_
    intro he
    have h : Module.finrank ℝ ↥(ℝ ∙ u) = 1 := finrank_span_singleton hu
    rw [he] at h
    omega
  obtain ⟨w, hwD, hwu⟩ := SetLike.exists_of_lt huv
  have hw : w ≠ 0 := fun he => hwu (he.symm ▸ (ℝ ∙ u).zero_mem)
  obtain ⟨v, hv, hvw⟩ := full_span_normal_detected V hint p w hw
  let d := if 0 < inner ℝ w (v - p) then w else -w
  have hdD : d ∈ Dᗮ := by
    dsimp [d]
    split
    · exact hwD
    · exact Submodule.neg_mem _ hwD
  have hdu : d ∉ (ℝ ∙ u) := by
    dsimp [d]
    split
    · exact hwu
    · simpa using hwu
  have hvd : 0 < inner ℝ d (v - p) := by
    dsimp [d]
    split
    · assumption
    · rw [inner_neg_left]
      rename_i hn
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hn) hvw)
  have horth (y : Point) (hy : y ∈ F) : inner ℝ d (y - p) = 0 := by
    rw [real_inner_comm]
    exact (D.mem_orthogonal d).mp hdD _ (AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ F hy) (subset_affineSpan ℝ F hp))
  let S : Set Point := {z ∈ (↑V : Set Point) | 0 < inner ℝ d (z - p)}
  let ratio := fun z : Point => (b - inner ℝ u z) / inner ℝ d (z - p)
  obtain ⟨q, hq, hmin⟩ := Set.exists_min_image S ratio
    (V.finite_toSet.subset (fun _ h => h.1)) ⟨v, hv, hvd⟩
  have hqV : q ∈ V := hq.1
  have hqd : 0 < inner ℝ d (q - p) := hq.2
  have hqX : q ∈ X := subset_convexHull ℝ (↑V : Set Point) hqV
  have hqu : inner ℝ u q < b := by
    apply (hX q hqX).lt_of_ne
    intro he
    have hqF : q ∈ F := hEq.symm ▸ ⟨hqX, he⟩
    exact hqd.ne' (horth q hqF)
  let t := ratio q
  have ht : 0 < t := div_pos (sub_pos.mpr hqu) hqd
  let n := u + t • d
  have hn : n ≠ 0 := by
    intro he
    apply hdu
    have he' : t • d = -u := eq_neg_of_add_eq_zero_right he
    have hm : t • d ∈ (ℝ ∙ u) := he'.symm ▸
      Submodule.neg_mem _ (Submodule.mem_span_singleton_self u)
    simpa only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] using
      ((ℝ ∙ u).smul_mem t⁻¹ hm)
  have hnval (z : Point) :
      inner ℝ n z - inner ℝ n p =
        inner ℝ u z - b + t * inner ℝ d (z - p) := by
    simp only [n, inner_add_left, real_inner_smul_left, inner_sub_right, hpEq]
    ring
  have hnV (z : Point) (hz : z ∈ V) : inner ℝ n z ≤ inner ℝ n p := by
    have hzu := hX z (subset_convexHull ℝ (↑V : Set Point) hz)
    by_cases hzd : 0 < inner ℝ d (z - p)
    · have hr := hmin z ⟨hz, hzd⟩
      change t ≤ (b - inner ℝ u z) / inner ℝ d (z - p) at hr
      have hh := (le_div_iff₀ hzd).mp hr
      linarith [hnval z]
    · have hh := mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hzd)
      linarith [hnval z]
  let G := {z ∈ X | inner ℝ n z = inner ℝ n p}
  have hFG : F ⊆ G := by
    intro z hz
    have hz' : z ∈ {z ∈ X | inner ℝ u z = b} := hEq ▸ hz
    refine ⟨hz'.1, ?_⟩
    change inner ℝ n z = inner ℝ n p
    rw [← sub_eq_zero, hnval, hz'.2, horth z hz]
    ring
  have hqG : q ∈ G := by
    have hh : t * inner ℝ d (q - p) = b - inner ℝ u q := div_mul_cancel₀ _ hqd.ne'
    refine ⟨hqX, ?_⟩
    change inner ℝ n q = inner ℝ n p
    rw [← sub_eq_zero, hnval, hh]
    ring
  have hDlt : D < (affineSpan ℝ G).direction := by
    refine lt_of_le_of_ne (AffineSubspace.direction_le (affineSpan_mono ℝ hFG)) ?_
    intro he
    have hmem : q -ᵥ p ∈ (affineSpan ℝ G).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ G hqG)
        (subset_affineSpan ℝ G (hFG hp))
    rw [← he] at hmem
    have hh : inner ℝ u (q - p) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hDu hmem)
    rw [inner_sub_right, hpEq] at hh
    linarith
  exact ⟨G, ⟨⟨p, hFG hp⟩, n, inner ℝ n p, hn,
    support_on_hull V n _ hnV, rfl⟩, hFG, Submodule.finrank_lt_finrank_of_lt hDlt⟩

private theorem frontier_in_facet (V : Finset Point)
    (hint : (interior (convexHull ℝ (↑V : Set Point))).Nonempty)
    (p : Point) (hp : p ∈ frontier (convexHull ℝ (↑V : Set Point))) :
    ∃ F, IsFace (convexHull ℝ (↑V : Set Point)) F ∧ faceDimension F = 2 ∧ p ∈ F := by
  let X := convexHull ℝ (↑V : Set Point)
  have hpX : p ∈ X := by
    simpa only [(V.finite_toSet.isClosed_convexHull ℝ).closure_eq] using hp.1
  obtain ⟨f, hf, hle⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_convexHull ℝ (↑V : Set Point)) hp.2 hint
  let u := (InnerProductSpace.toDual ℝ Point).symm f
  have hu : u ≠ 0 := by
    intro he
    apply hf
    ext y
    have hh : inner ℝ u y = f y := InnerProductSpace.toDual_symm_apply
    simpa [he] using hh.symm
  let S : Set (Set Point) := {F | IsFace X F ∧ p ∈ F}
  have hSne : S.Nonempty := by
    let F := {x ∈ X | inner ℝ u x = inner ℝ u p}
    have hpF : p ∈ F := ⟨hpX, rfl⟩
    refine ⟨F, ⟨⟨p, hpF⟩, u, inner ℝ u p, hu, ?_, rfl⟩, hpF⟩
    intro x hx
    simpa only [u, InnerProductSpace.toDual_symm_apply] using hle x hx
  obtain ⟨F, hF, hmax⟩ := Set.exists_max_image S faceDimension
    ((exposed_faces_finite V).subset (fun _ h => h.1)) hSne
  refine ⟨F, hF.1, ?_, hF.2⟩
  have hlo : 2 ≤ faceDimension F := by
    by_contra! hlt
    obtain ⟨G, hG, hFG, hlt'⟩ := exposed_face_extend V hint F hF.1 hlt
    exact (not_lt_of_ge (hmax G ⟨hG, hFG hF.2⟩)) hlt'
  obtain ⟨_, n, b, hn, _, hEq⟩ := hF.1
  have hdir := AffineSubspace.direction_le (affineSpan_support p n (F := F) fun y hy =>
    (hEq ▸ hy).2.trans (hEq ▸ hF.2).2.symm)
  rw [AffineSubspace.direction_mk'] at hdir
  have hhi := Submodule.finrank_mono hdir
  rw [normal_hyperplane_finrank n hn] at hhi
  exact hhi.antisymm hlo

private structure FacetPresentation (X : Set Point) where
  facets : Finset (Set Point)
  slope : Set Point → Point
  offset : Set Point → ℝ
  mem_facets : ∀ F, F ∈ facets ↔ IsFace X F ∧ faceDimension F = 2
  normalized : ∀ F ∈ facets, ‖slope F‖ ^ 2 - offset F ^ 2 = 1
  klein : X ⊆ kleinSpace
  global_solid : X = {x | ∀ F ∈ facets, 0 ≤ offset F + inner ℝ (slope F) x}
  facet : ∀ F ∈ facets, F = {x ∈ X | offset F + inner ℝ (slope F) x = 0}

private theorem FacetPresentation.solid {X : Set Point} (P : FacetPresentation X) :
    X = {x ∈ kleinSpace | ∀ F ∈ P.facets, 0 ≤ P.offset F + inner ℝ (P.slope F) x} := by
  ext x
  constructor
  · intro hx
    refine ⟨P.klein hx, ?_⟩
    rw [P.global_solid] at hx
    exact hx
  · intro hx
    rw [P.global_solid]
    exact hx.2

private def FacetPresentation.value {X : Set Point} (P : FacetPresentation X)
    (F : Set Point) (x : Point) : ℝ := P.offset F + inner ℝ (P.slope F) x

private def FacetPresentation.normal {X : Set Point} (P : FacetPresentation X)
    (F : Set Point) : LorentzPoint := (P.offset F, -P.slope F)

private theorem support_strict_at_interior {X : Set Point} {p g : Point} {b : ℝ}
    (hp : p ∈ interior X) (hg : g ≠ 0)
    (hle : ∀ x ∈ X, 0 ≤ b + inner ℝ g x) :
    0 < b + inner ℝ g p := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hgn := norm_pos_iff.mpr hg
  let δ := ε / (2 * ‖g‖)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hmem : p - δ • g ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm, show p - δ • g - p = -(δ • g) by abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    dsimp [δ]
    field_simp [hgn.ne']
    nlinarith
  have hs := hle _ (hball hmem)
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hs
  linarith [mul_pos hδ (sq_pos_of_pos hgn)]

private theorem facet_presentation (V : Finset Point) (hV : (↑V : Set Point) ⊆ kleinSpace)
    (hint : (interior (convexHull ℝ (↑V : Set Point))).Nonempty) :
    Nonempty (FacetPresentation (convexHull ℝ (↑V : Set Point))) := by
  let X := convexHull ℝ (↑V : Set Point)
  have hclosed : IsClosed X := V.finite_toSet.isClosed_convexHull ℝ
  have hklein : X ⊆ kleinSpace := by
    apply convexHull_min hV
    simpa [kleinSpace, Metric.ball, dist_zero_right] using (convex_ball (0 : Point) 1)
  let faces : Set (Set Point) := {F | IsFace X F ∧ faceDimension F = 2}
  let hfinite : faces.Finite := (exposed_faces_finite V).subset (fun _ h => h.1)
  let facets := hfinite.toFinset
  have hfac (F : Set Point) : F ∈ facets ↔ IsFace X F ∧ faceDimension F = 2 :=
    hfinite.mem_toFinset
  have hnorm (F : Set Point) : ∃ (g : Point) (s : ℝ), F ∈ facets →
      ‖g‖ ^ 2 - s ^ 2 = 1 ∧ (∀ x ∈ X, 0 ≤ s + inner ℝ g x) ∧
      F = {x ∈ X | s + inner ℝ g x = 0} := by
    by_cases hF : F ∈ facets
    · obtain ⟨⟨p, hp⟩, u, b, hu, hle, hEq⟩ := ((hfac F).mp hF).1
      have hp' : p ∈ {x ∈ X | inner ℝ u x = b} := hEq ▸ hp
      obtain ⟨g, s, hgs, hle', hEq'⟩ := normalized_support u p b hu (hklein hp'.1) hp'.2
      refine ⟨g, s, fun _ => ⟨hgs, fun x hx => (hle' x).mp (hle x hx), ?_⟩⟩
      rw [hEq]
      exact Set.ext fun x => and_congr_right (fun _ => hEq' x)
    · exact ⟨0, 0, fun h => (hF h).elim⟩
  choose g s hn using hnorm
  let val (F : Set Point) (x : Point) := s F + inner ℝ (g F) x
  let U : Set Point := ⋂ F ∈ facets, {x | 0 < val F x}
  obtain ⟨p, hp⟩ := hint
  have hpU : p ∈ U := by
    apply Set.mem_iInter₂.mpr
    intro F hF
    have hg : g F ≠ 0 := by
      intro hzero
      have h := (hn F hF).1
      rw [hzero, norm_zero] at h
      nlinarith
    exact support_strict_at_interior hp hg (hn F hF).2.1
  have hcover : U ⊆ interior X ∪ Xᶜ := by
    intro x hx
    by_cases hxX : x ∈ X
    · apply Or.inl
      by_contra hxi
      have hfront : x ∈ frontier X := ⟨subset_closure hxX, hxi⟩
      obtain ⟨F, hF, hdim, hxF⟩ := frontier_in_facet V ⟨p, hp⟩ x hfront
      have hF' := (hfac F).mpr ⟨hF, hdim⟩
      have hz : x ∈ {x ∈ X | s F + inner ℝ (g F) x = 0} := (hn F hF').2.2 ▸ hxF
      exact (show 0 < val F x from Set.mem_iInter₂.mp hx F hF').ne' hz.2
    · exact Or.inr hxX
  have hconv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    apply Set.mem_iInter₂.mpr
    intro F hF
    have hxp : 0 < val F x := Set.mem_iInter₂.mp hx F hF
    have hyp : 0 < val F y := Set.mem_iInter₂.mp hy F hF
    have he : val F (a • x + b • y) = a * val F x + b * val F y := by
      simp only [val, inner_add_right, real_inner_smul_right]
      nlinarith [congrArg (fun r : ℝ => r * s F) hab]
    change 0 < val F (a • x + b • y)
    rw [he]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb' : b = 1 := by linarith
      simpa [hb'] using hyp
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hxp) (mul_nonneg hb hyp.le)
  have hU : U ⊆ interior X := by
    exact IsPreconnected.subset_left_of_subset_union isOpen_interior hclosed.isOpen_compl
      (Set.disjoint_left.mpr fun _ hx hy => hy (interior_subset hx))
      hcover ⟨p, hpU, hp⟩ hconv.isPreconnected
  refine ⟨⟨facets, g, s, hfac, fun F hF => (hn F hF).1, hklein, ?_,
    fun F hF => (hn F hF).2.2⟩⟩
  apply le_antisymm
  · exact fun x hx F hF => (hn F hF).2.1 x hx
  · intro y hy
    have hseg : openSegment ℝ y p ⊆ U := by
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      apply Set.mem_iInter₂.mpr
      intro F hF
      have hx : 0 ≤ val F y := hy F hF
      have hp' : 0 < val F p := Set.mem_iInter₂.mp hpU F hF
      have he : val F (a • y + b • p) = a * val F y + b * val F p := by
        simp only [val, inner_add_right, real_inner_smul_right]
        nlinarith [congrArg (fun r : ℝ => r * s F) hab]
      change 0 < val F (a • y + b • p)
      rw [he]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hx) (mul_pos hb hp')
    exact closure_minimal (hseg.trans (hU.trans interior_subset)) hclosed
      (segment_subset_closure_openSegment (left_mem_segment ℝ y p))

private theorem FacetPresentation.normal_unit {X : Set Point} (P : FacetPresentation X)
    {F : Set Point} (hF : F ∈ P.facets) :
    lorentz (P.normal F) (P.normal F) = -1 := by
  rw [lorentz_diag]
  simpa [FacetPresentation.normal] using congrArg Neg.neg (P.normalized F hF)

private theorem square_root_positive {x : Point} (hx : x ∈ kleinSpace) :
    0 < Real.sqrt (1 - ‖x‖ ^ 2) := by
  have h : ‖x‖ < 1 := hx
  exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg x])

private theorem affine_ball_containment {X : Set Point} (P : FacetPresentation X)
    (x : Point) (r : ℝ) (hx : x ∈ X) (hr : 0 ≤ r) :
    roundBall x r ⊆ X ↔ ∀ F ∈ P.facets,
      Real.sinh r * Real.sqrt (1 - ‖x‖ ^ 2) ≤ P.value F x := by
  have hx' : x ∈ kleinSpace ∧ ∀ F ∈ P.facets, 0 ≤ P.value F x := by
    rw [P.solid] at hx
    exact hx
  have hk := square_root_positive hx'.1
  have hyp (F : Set Point) (hF : F ∈ P.facets) :
      roundBall x r ⊆ {y ∈ kleinSpace | 0 ≤ P.value F y} ↔
        Real.sinh r * Real.sqrt (1 - ‖x‖ ^ 2) ≤ P.value F x := by
    have he : {y ∈ kleinSpace | 0 ≤ P.value F y} =
        {y ∈ kleinSpace | 0 ≤ lorentz (P.normal F) (liftToHyperboloid y)} := by
      ext y
      refine and_congr_right (fun hy => ?_)
      change 0 ≤ P.value F y ↔ 0 ≤ lorentz (P.offset F, -P.slope F) (liftToHyperboloid y)
      rw [lorentz_affine_support]
      rw [le_div_iff₀ (square_root_positive hy), zero_mul]
      rfl
    rw [he, klein_ball_halfspace x (P.normal F) r hx'.1 (P.normal_unit hF) hr]
    · rw [lorentz_comm]
      change Real.sinh r ≤ lorentz (P.offset F, -P.slope F) (liftToHyperboloid x) ↔ _
      rw [lorentz_affine_support, le_div_iff₀ hk]
      rfl
    · rw [lorentz_comm]
      change 0 ≤ lorentz (P.offset F, -P.slope F) (liftToHyperboloid x)
      rw [lorentz_affine_support]
      exact div_nonneg (hx'.2 F hF) hk.le
  constructor
  · intro h F hF
    apply (hyp F hF).mp
    intro y hy
    have hy' : y ∈ kleinSpace ∧ ∀ G ∈ P.facets, 0 ≤ P.value G y := by
      have hmem := h hy
      rw [P.solid] at hmem
      exact hmem
    exact ⟨hy'.1, hy'.2 F hF⟩
  · intro h y hy
    rw [P.solid]
    exact ⟨hy.1, fun F hF => ((hyp F hF).mpr (h F hF) hy).2⟩

private theorem affine_tangent_facets {X : Set Point} (P : FacetPresentation X)
    (x : Point) (r : ℝ) (hx : x ∈ X) (hr : 0 ≤ r) (hball : roundBall x r ⊆ X) :
    tangentFacets X x r =
      {F | F ∈ P.facets ∧ P.value F x = Real.sinh r * Real.sqrt (1 - ‖x‖ ^ 2)} := by
  have hx' : x ∈ kleinSpace := by
    rw [P.solid] at hx
    exact hx.1
  have hk := square_root_positive hx'
  have hle := (affine_ball_containment P x r hx hr).mp hball
  ext F
  by_cases hF : F ∈ P.facets
  · have hn := P.normal_unit hF
    have he : lorentz (liftToHyperboloid x) (P.normal F) =
        P.value F x / Real.sqrt (1 - ‖x‖ ^ 2) := by
      rw [lorentz_comm]
      exact lorentz_affine_support x (P.slope F) (P.offset F)
    have h := (le_div_iff₀ hk).mpr (hle F hF)
    obtain ⟨p, _, hp⟩ := hyperboloid_contacts (liftToHyperboloid x) (P.normal F) r
      (klein_lift_unit hx') hn hr (he.symm ▸ h)
    constructor
    · rintro ⟨_, _, y, hy, hys⟩
      rw [P.facet F hF] at hy
      have hY : P.value F y = 0 := hy.2
      have hLor : lorentz (P.normal F) (liftToHyperboloid y) = 0 := by
        change lorentz (P.offset F, -P.slope F) (liftToHyperboloid y) = 0
        rw [lorentz_affine_support]
        change P.value F y / _ = 0
        rw [hY, zero_div]
      have hnEq := ((hp _).mp ⟨klein_lift_unit hys.1,
        klein_cosh_lorentz x y ▸ hys.2, hLor⟩).1
      rw [he, div_eq_iff hk.ne'] at hnEq
      exact ⟨hF, hnEq⟩
    · rintro ⟨_, hEq⟩
      have hd : lorentz (liftToHyperboloid x) (P.normal F) = Real.sinh r := by
        rwa [he, div_eq_iff hk.ne']
      obtain ⟨hpU, hpD, hpL⟩ := (hp p).mpr ⟨hd, rfl⟩
      let y := projectToKlein p
      have hy : y ∈ kleinSpace := project_klein hpU
      have hys : onSphere x r y := ⟨hy, by rwa [klein_cosh_lorentz, lift_project hpU]⟩
      have hyX := hball (show y ∈ roundBall x r from ⟨hy, hys.2.le⟩)
      have hzero : P.value F y = 0 := by
        rw [← lift_project hpU] at hpL
        change lorentz (P.offset F, -P.slope F) (liftToHyperboloid y) = 0 at hpL
        rw [lorentz_affine_support] at hpL
        exact (div_eq_zero_iff.mp hpL).resolve_right (square_root_positive hy).ne'
      have hyF : y ∈ F := (P.facet F hF).symm ▸
        (show y ∈ X ∧ P.value F y = 0 from ⟨hyX, hzero⟩)
      have hface := (P.mem_facets F).mp hF
      exact ⟨hface.1, hface.2, y, hyF, hys⟩
  · constructor
    · intro h
      exact (hF ((P.mem_facets F).mpr ⟨h.1, h.2.1⟩)).elim
    · intro h
      exact (hF h.1).elim

private theorem facet_frontier {X : Set Point} (P : FacetPresentation X)
    (x : Point) (hx : x ∈ X) :
    x ∈ frontier X ↔ ∃ F ∈ P.facets, P.value F x = 0 := by
  have hx' : x ∈ kleinSpace ∧ ∀ F ∈ P.facets, 0 ≤ P.value F x := by
    rw [P.solid] at hx
    exact hx
  constructor
  · intro hfront
    by_contra! hnone
    let U := kleinSpace ∩ (⋂ F ∈ P.facets, {y | 0 < P.value F y})
    have hOpen : IsOpen U :=
      (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_biInter_finset fun F _ =>
          isOpen_lt continuous_const (continuous_const.add (continuous_const.inner continuous_id)))
    have hsub : U ⊆ X := by
      intro y hy
      rw [P.solid]
      exact ⟨hy.1, fun F hF => (show 0 < P.value F y from Set.mem_iInter₂.mp hy.2 F hF).le⟩
    have hxU : x ∈ U :=
      ⟨hx'.1, Set.mem_iInter₂.mpr (fun F hF => (hx'.2 F hF).lt_of_ne
        (fun he => hnone F hF he.symm))⟩
    exact hfront.2 (interior_maximal hsub hOpen hxU)
  · rintro ⟨F, hF, hf⟩
    refine ⟨subset_closure hx, ?_⟩
    intro hInt
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hInt)
    let g := P.slope F
    have hg : 0 < ‖g‖ := by
      have hh := P.normalized F hF
      change ‖g‖ ^ 2 - P.offset F ^ 2 = 1 at hh
      by_contra! hn
      have hz : ‖g‖ = 0 := hn.antisymm (norm_nonneg _)
      rw [hz] at hh
      nlinarith
    let δ := ε / (2 * ‖g‖)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    let y := x - δ • g
    have hyB : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have he : y - x = -(δ • g) := by dsimp [y]; abel
      rw [he, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      dsimp [δ]
      field_simp [hg.ne']
      nlinarith
    have hyX := hball hyB
    rw [P.solid] at hyX
    have hyF : 0 ≤ P.value F y := hyX.2 F hF
    have he : P.value F y = -(δ * ‖g‖ ^ 2) := by
      dsimp [FacetPresentation.value, y, g] at hf ⊢
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      linarith
    exact (not_le_of_gt (mul_pos hδ (sq_pos_of_pos hg))) (by linarith)

private theorem FacetPresentation.sphere_contact {X : Set Point} (P : FacetPresentation X)
    {x y : Point} {r : ℝ} {F : Set Point} (hx : x ∈ X) (hr : 0 ≤ r)
    (hball : roundBall x r ⊆ X) (hF : F ∈ P.facets) (hyF : y ∈ F) (hy : onSphere x r y) :
    Real.cosh r • liftToHyperboloid y =
      liftToHyperboloid x + Real.sinh r • P.normal F := by
  have hxk := P.klein hx
  have hsep : Real.sinh r ≤ lorentz (liftToHyperboloid x) (P.normal F) := by
    have h := (affine_ball_containment P x r hx hr).mp hball F hF
    rw [lorentz_comm]
    change Real.sinh r ≤ lorentz (P.offset F, -P.slope F) (liftToHyperboloid x)
    rw [lorentz_affine_support, le_div_iff₀ (square_root_positive hxk)]
    exact h
  obtain ⟨p, hp, heq⟩ := hyperboloid_contacts (liftToHyperboloid x) (P.normal F) r
    (klein_lift_unit hxk) (P.normal_unit hF) hr hsep
  have hy0 : lorentz (P.normal F) (liftToHyperboloid y) = 0 := by
    have h : y ∈ {y ∈ X | P.offset F + inner ℝ (P.slope F) y = 0} := P.facet F hF ▸ hyF
    change lorentz (P.offset F, -P.slope F) (liftToHyperboloid y) = 0
    rw [lorentz_affine_support, h.2, zero_div]
  obtain ⟨hval, hyEq⟩ := (heq _).mp
    ⟨klein_lift_unit hy.1, klein_cosh_lorentz x y ▸ hy.2, hy0⟩
  rw [hyEq]
  exact hp hval

private theorem smul_lorentz_injective {a : ℝ} (ha : a ≠ 0) :
    Function.Injective (fun z : LorentzPoint => a • z) := by
  intro x y h
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using
    congrArg (fun z : LorentzPoint => a⁻¹ • z) h

private theorem FacetPresentation.contact_point_unique {X : Set Point} (P : FacetPresentation X)
    {x y z : Point} {r : ℝ} {F : Set Point} (hx : x ∈ X) (hr : 0 ≤ r)
    (hball : roundBall x r ⊆ X) (hF : F ∈ P.facets)
    (hyF : y ∈ F) (hy : onSphere x r y) (hzF : z ∈ F) (hz : onSphere x r z) :
    y = z := by
  have he := (P.sphere_contact hx hr hball hF hyF hy).trans
    (P.sphere_contact hx hr hball hF hzF hz).symm
  have hc : Real.cosh r ≠ 0 := (zero_lt_one.trans_le (Real.one_le_cosh r)).ne'
  simpa only [project_lift hy.1, project_lift hz.1] using
    congrArg projectToKlein (smul_lorentz_injective hc he)

private theorem FacetPresentation.contact_facet_unique {X : Set Point} (P : FacetPresentation X)
    {x y : Point} {r : ℝ} {F G : Set Point} (hx : x ∈ X) (hr : 0 < r)
    (hball : roundBall x r ⊆ X) (hF : F ∈ P.facets) (hG : G ∈ P.facets)
    (hyF : y ∈ F) (hyG : y ∈ G) (hy : onSphere x r y) :
    F = G := by
  have hEq := (P.sphere_contact hx hr.le hball hF hyF hy).symm.trans
    (P.sphere_contact hx hr.le hball hG hyG hy)
  have he := smul_lorentz_injective (Real.sinh_pos_iff.mpr hr).ne'
    (add_left_cancel hEq)
  have hs : P.offset F = P.offset G := congrArg Prod.fst he
  have hg : P.slope F = P.slope G := neg_injective (congrArg Prod.snd he)
  rw [P.facet F hF, P.facet G hG, hs, hg]

private theorem ball_contains_center {x : Point} (hx : x ∈ kleinSpace) (r : ℝ) :
    x ∈ roundBall x r := by
  refine ⟨hx, ?_⟩
  rw [klein_cosh_lorentz, (klein_lift_unit hx).2]
  exact Real.one_le_cosh r

private theorem active_slope_quadratic {X : Set Point} (P : FacetPresentation X)
    (F : Set Point) (hF : F ∈ P.facets) (x : Point) (t : ℝ) (h : P.value F x = t) :
    slopeQuadratic x t (P.slope F) = 1 := by
  have h' : t - inner ℝ (P.slope F) x = P.offset F := by
    dsimp [FacetPresentation.value] at h
    linarith
  rw [slopeQuadratic, h', P.normalized F hF]

private def strictStratum {X : Set Point} (P : FacetPresentation X)
    (A : Set (Set Point)) (a : Set Point) : Set Point :=
  {x ∈ X | 0 < P.value a x ∧ (∀ F ∈ A, P.value F x = P.value a x) ∧
    (∀ F ∈ P.facets, F ∉ A → P.value a x < P.value F x)}

private def weakStratum {X : Set Point} (P : FacetPresentation X)
    (A : Set (Set Point)) (a : Set Point) : Set Point :=
  {x ∈ X | 0 ≤ P.value a x ∧ (∀ F ∈ A, P.value F x = P.value a x) ∧
    (∀ F ∈ P.facets, F ∉ A → P.value a x ≤ P.value F x)}

private theorem stratum_closure {X : Set Point} (P : FacetPresentation X)
    (A : Set (Set Point)) (a : Set Point) (hX : IsClosed X) (hcv : Convex ℝ X)
    (hne : (strictStratum P A a).Nonempty) :
    closure (strictStratum P A a) = weakStratum P A a := by
  have hcont (F : Set Point) : Continuous (P.value F) :=
    continuous_const.add (continuous_const.inner continuous_id)
  have hweak : IsClosed (weakStratum P A a) := by
    have hs : weakStratum P A a = X ∩ ({x | 0 ≤ P.value a x} ∩
        ((⋂ F ∈ A, {x | P.value F x = P.value a x}) ∩
          (⋂ F ∈ P.facets, ⋂ _ : F ∉ A, {x | P.value a x ≤ P.value F x}))) := by
      ext x
      simp [weakStratum]
      tauto
    rw [hs]
    exact hX.inter ((isClosed_le continuous_const (hcont a)).inter
      ((isClosed_iInter fun F => isClosed_iInter fun _ => isClosed_eq (hcont F) (hcont a)).inter
        (isClosed_iInter fun F => isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_le (hcont a) (hcont F))))
  apply le_antisymm
  · exact closure_minimal
      (fun x hx => ⟨hx.1, hx.2.1.le, hx.2.2.1, fun F hF ho => (hx.2.2.2 F hF ho).le⟩)
      hweak
  · obtain ⟨p, hp⟩ := hne
    intro x hx
    apply closure_mono (show openSegment ℝ x p ⊆ strictStratum P A a from ?_)
      (segment_subset_closure_openSegment (left_mem_segment ℝ x p))
    intro z hz
    obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
    have hmix (F : Set Point) :
        P.value F (u • x + v • p) = u * P.value F x + v * P.value F p := by
      simp only [FacetPresentation.value, inner_add_right, real_inner_smul_right]
      nlinarith [congrArg (fun i : ℝ => i * P.offset F) huv]
    refine ⟨hcv hx.1 hp.1 hu.le hv.le huv, ?_, ?_, ?_⟩
    · rw [hmix]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hu.le hx.2.1) (mul_pos hv hp.2.1)
    · intro F hF
      rw [hmix, hmix, hx.2.2.1 F hF, hp.2.2.1 F hF]
    · intro F hF ho
      rw [hmix, hmix]
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hx.2.2.2 F hF ho) hu.le)
        (mul_lt_mul_of_pos_left (hp.2.2.2 F hF ho) hv)

private theorem medial_contacts_facets {X : Set Point} (P : FacetPresentation X)
    {x : Point} {r : ℝ} (hmed : IsMedialBall X x r) :
    tangentFacets X x r ⊆ (↑P.facets : Set (Set Point)) ∧
      ∃ a ∈ tangentFacets X x r, ∃ b ∈ tangentFacets X x r, a ≠ b := by
  have hx := hmed.2.2.1 (ball_contains_center hmed.1 r)
  refine ⟨fun F hF => (P.mem_facets F).mpr ⟨hF.1, hF.2.1⟩, ?_⟩
  obtain ⟨y, hy, z, hz, hyz, hys, hzs⟩ := hmed.2.2.2.2
  have hyX := hmed.2.2.1 (show y ∈ roundBall x r from ⟨hys.1, hys.2.le⟩)
  have hzX := hmed.2.2.1 (show z ∈ roundBall x r from ⟨hzs.1, hzs.2.le⟩)
  obtain ⟨a, ha, hay⟩ := (facet_frontier P y hyX).mp hy
  obtain ⟨b, hb, hbz⟩ := (facet_frontier P z hzX).mp hz
  have hya : y ∈ a := (P.facet a ha).symm ▸
    (show y ∈ {w ∈ X | P.offset a + inner ℝ (P.slope a) w = 0} from ⟨hyX, hay⟩)
  have hzb : z ∈ b := (P.facet b hb).symm ▸
    (show z ∈ {w ∈ X | P.offset b + inner ℝ (P.slope b) w = 0} from ⟨hzX, hbz⟩)
  have ha' := (P.mem_facets a).mp ha
  have hb' := (P.mem_facets b).mp hb
  refine ⟨a, ⟨ha'.1, ha'.2, y, hya, hys⟩, b, ⟨hb'.1, hb'.2, z, hzb, hzs⟩, ?_⟩
  intro he
  subst b
  exact hyz (P.contact_point_unique hx hmed.2.1.le hmed.2.2.1 ha hya hys hzb hzs)

private theorem medial_centers_strict_stratum {X : Set Point} (P : FacetPresentation X)
    (A : Set (Set Point)) (a b : Set Point)
    (hA : A ⊆ (↑P.facets : Set (Set Point))) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    {x | ∃ r, IsMedialBall X x r ∧ tangentFacets X x r = A} = strictStratum P A a := by
  ext x
  constructor
  · rintro ⟨r, hmed, hEq⟩
    have hx := hmed.2.2.1 (ball_contains_center hmed.1 r)
    have hval : A = {F | F ∈ P.facets ∧
        P.value F x = Real.sinh r * Real.sqrt (1 - ‖x‖ ^ 2)} :=
      hEq.symm.trans (affine_tangent_facets P x r hx hmed.2.1.le hmed.2.2.1)
    have ha' : a ∈ {F | F ∈ P.facets ∧
        P.value F x = Real.sinh r * Real.sqrt (1 - ‖x‖ ^ 2)} := hval ▸ ha
    refine ⟨hx, ?_, ?_, ?_⟩
    · rw [ha'.2]
      exact mul_pos (Real.sinh_pos_iff.mpr hmed.2.1) (square_root_positive hmed.1)
    · intro F hF
      have hF' : F ∈ {F | F ∈ P.facets ∧
          P.value F x = Real.sinh r * Real.sqrt (1 - ‖x‖ ^ 2)} := hval ▸ hF
      exact hF'.2.trans ha'.2.symm
    · intro F hF hFA
      have hle := (affine_ball_containment P x r hx hmed.2.1.le).mp hmed.2.2.1 F hF
      rw [ha'.2]
      refine hle.lt_of_ne fun he => hFA ?_
      rw [hval]
      exact ⟨hF, he.symm⟩
  · intro hx
    have hxX := hx.1
    have hxK := P.klein hxX
    let c := Real.sqrt (1 - ‖x‖ ^ 2)
    have hc : 0 < c := square_root_positive hxK
    let r := Real.arsinh (P.value a x / c)
    have hr : 0 < r := by
      apply Real.sinh_pos_iff.mp
      dsimp [r]
      rw [Real.sinh_arsinh]
      exact div_pos hx.2.1 hc
    have hval : Real.sinh r * c = P.value a x := by
      dsimp [r]
      rw [Real.sinh_arsinh, div_mul_cancel₀ _ hc.ne']
    have hball : roundBall x r ⊆ X := by
      apply (affine_ball_containment P x r hxX hr.le).mpr
      intro F hF
      change Real.sinh r * c ≤ P.value F x
      rw [hval]
      by_cases hFA : F ∈ A
      · exact (hx.2.2.1 F hFA).ge
      · exact (hx.2.2.2 F hF hFA).le
    have hT : tangentFacets X x r = A := by
      rw [affine_tangent_facets P x r hxX hr.le hball]
      ext F
      change (F ∈ P.facets ∧ P.value F x = Real.sinh r * c) ↔ F ∈ A
      rw [hval]
      exact ⟨fun ⟨hF, hv⟩ => by
        by_contra hFA
        exact (hx.2.2.2 F hF hFA).ne hv.symm,
        fun hFA => ⟨hA hFA, hx.2.2.1 F hFA⟩⟩
    obtain ⟨_, _, y, hya, hys⟩ := (show a ∈ tangentFacets X x r from hT.symm ▸ ha)
    obtain ⟨_, _, z, hzb, hzs⟩ := (show b ∈ tangentFacets X x r from hT.symm ▸ hb)
    have hfront (F : Set Point) (hF : F ∈ P.facets) (w : Point) (hw : w ∈ F) :
        w ∈ frontier X := by
      have h : w ∈ {w ∈ X | P.offset F + inner ℝ (P.slope F) w = 0} :=
        P.facet F hF ▸ hw
      exact (facet_frontier P w h.1).mpr ⟨F, hF, h.2⟩
    have hyz : y ≠ z := by
      intro he
      subst z
      exact hab (P.contact_facet_unique hxX hr hball (hA ha) (hA hb) hya hzb hys)
    exact ⟨r, maximal_of_two_contacts X x r hxK hr hball
      ⟨y, hfront a (hA ha) y hya, z, hfront b (hA hb) z hzb, hyz, hys, hzs⟩, hT⟩

private theorem medial_cells_affine {X : Set Point} (P : FacetPresentation X)
    (hclosed : IsClosed X) (hconv : Convex ℝ X) :
    medialCells X = {F | IsFace X F ∧ faceDimension F ≤ 1} ∪
      {F | ∃ (A : Set (Set Point)) (a b : Set Point),
        A ⊆ (↑P.facets : Set (Set Point)) ∧ a ∈ A ∧ b ∈ A ∧ a ≠ b ∧
        (strictStratum P A a).Nonempty ∧ F = weakStratum P A a} := by
  ext F
  change (_ ∨ _) ↔ (_ ∨ _)
  apply or_congr_right
  constructor
  · rintro ⟨hF, A, hEq⟩
    let S : Set Point := {x | ∃ r, IsMedialBall X x r ∧ tangentFacets X x r = A}
    have hSne : S.Nonempty := by
      by_contra h
      have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      have he' : F = closure S := hEq
      rw [he, closure_empty] at he'
      exact Set.not_nonempty_empty (he' ▸ hF)
    obtain ⟨x, r, hm, hA⟩ := hSne
    obtain ⟨hsub, a, ha, b, hb, hab⟩ := medial_contacts_facets P hm
    rw [hA] at hsub ha hb
    have hS : S = strictStratum P A a := medial_centers_strict_stratum P A a b hsub ha hb hab
    have hSne' : (strictStratum P A a).Nonempty :=
      ⟨x, hS ▸ (show x ∈ S from ⟨r, hm, hA⟩)⟩
    refine ⟨A, a, b, hsub, ha, hb, hab, hSne', ?_⟩
    exact hEq.trans ((congrArg closure hS).trans (stratum_closure P A a hclosed hconv hSne'))
  · rintro ⟨A, a, b, hsub, ha, hb, hab, hne, rfl⟩
    have hS := medial_centers_strict_stratum P A a b hsub ha hb hab
    have hcl := stratum_closure P A a hclosed hconv hne
    exact ⟨hcl ▸ hne.closure, A, hcl.symm.trans (congrArg closure hS.symm)⟩

private def affineFeasible {ι E : Type*} (I : Finset ι) (f : ι → E → ℝ) : Set E :=
  {x | ∀ i ∈ I, 0 ≤ f i x}

private def tightCell {ι E : Type*} (I : Finset ι) (f : ι → E → ℝ) (p : E) : Set E :=
  {x ∈ affineFeasible I f | ∀ i ∈ I, f i p = 0 → f i x = 0}

private def AffineValues {ι E : Type*} [AddCommGroup E] [Module ℝ E] (f : ι → E → ℝ) : Prop :=
  ∀ i x y (a b : ℝ), a + b = 1 → f i (a • x + b • y) = a * f i x + b * f i y

private theorem exists_strict_for_finite_constraints {ι E : Type*}
    [AddCommGroup E] [Module ℝ E] (I : Finset ι) (f : ι → E → ℝ) (hf : AffineValues f)
    (G : Set E) (hconv : Convex ℝ G) (hne : G.Nonempty)
    (hn : ∀ i ∈ I, ∀ x ∈ G, 0 ≤ f i x) (hpos : ∀ i ∈ I, ∃ x ∈ G, 0 < f i x) :
    ∃ p ∈ G, ∀ i ∈ I, 0 < f i p := by
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨p, hp⟩ := hne
    exact ⟨p, hp, by simp⟩
  | @insert i J hi ih =>
    obtain ⟨x, hx, hix⟩ := hpos i (Finset.mem_insert_self _ _)
    obtain ⟨y, hy, hjy⟩ := ih (fun j hj => hn j (Finset.mem_insert_of_mem hj))
      (fun j hj => hpos j (Finset.mem_insert_of_mem hj))
    refine ⟨(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y,
      hconv hx hy (by norm_num) (by norm_num) (by norm_num), ?_⟩
    intro j hj
    rw [hf j x y _ _ (by norm_num)]
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · linarith [hn j hj y hy]
    · linarith [hn j hj x hx, hjy j hj']

private theorem tightCell_minimal {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (I : Finset ι) (f : ι → E → ℝ) (hf : AffineValues f)
    (hc : ∀ i, Continuous (f i)) {G : Set E} (hG : IsExtreme ℝ (affineFeasible I f) G)
    {p : E} (hp : p ∈ G) : tightCell I f p ⊆ G := by
  intro q hq
  let m (t : ℝ) := (1 + t) • p + (-t) • q
  have hm : Continuous m :=
    (continuous_const.add continuous_id).smul continuous_const |>.add
      (continuous_neg.smul continuous_const)
  let J := I.filter (fun i => f i p ≠ 0)
  let U : Set ℝ := ⋂ i ∈ J, {t | 0 < f i (m t)}
  have hopen : IsOpen U := isOpen_biInter_finset fun i _ =>
    isOpen_lt continuous_const ((hc i).comp hm)
  have hpJ : (0 : ℝ) ∈ U := by
    apply Set.mem_iInter₂.mpr
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    change 0 < f i (m 0)
    simpa [m] using (hG.1 hp i hi'.1).lt_of_ne hi'.2.symm
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hpJ)
  let t := ε / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t ∈ U := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht]
    dsimp [t]
    linarith)
  have hmQ : m t ∈ affineFeasible I f := by
    intro i hi
    by_cases hz : f i p = 0
    · have hqz : f i q = 0 := hq.2 i hi hz
      change 0 ≤ f i ((1 + t) • p + (-t) • q)
      rw [hf i p q _ _ (by ring), hz, hqz]
      simp
    · exact (show 0 < f i (m t) from Set.mem_iInter₂.mp ht' i (Finset.mem_filter.mpr ⟨hi, hz⟩)).le
  have hpseg : p ∈ openSegment ℝ q (m t) := by
    have ht1 : 0 < 1 + t := by linarith
    refine ⟨t / (1 + t), (1 + t)⁻¹, div_pos ht ht1, inv_pos.mpr ht1, ?_, ?_⟩
    · calc
        t / (1 + t) + (1 + t)⁻¹ = (1 + t) * (1 + t)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ ht1.ne'
    · dsimp [m]
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ht1.ne', one_smul]
      have he : (1 + t)⁻¹ * (-t) = -(t / (1 + t)) := by ring
      rw [he, neg_smul]
      abel
  exact hG.2 hq.1 hmQ hp hpseg

private theorem exists_point_generating_face {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (I : Finset ι) (f : ι → E → ℝ) (hf : AffineValues f)
    (hc : ∀ i, Continuous (f i)) {G : Set E}
    (hG : IsExtreme ℝ (affineFeasible I f) G) (hconv : Convex ℝ G) (hne : G.Nonempty) :
    ∃ p ∈ G, G = tightCell I f p := by
  let J := I.filter (fun i => ∃ x ∈ G, 0 < f i x)
  have hJ (i : ι) (hi : i ∈ J) : ∃ x ∈ G, 0 < f i x := (Finset.mem_filter.mp hi).2
  obtain ⟨p, hp, hpos⟩ := exists_strict_for_finite_constraints J f hf G hconv hne
    (fun i hi x hx => hG.1 hx i (Finset.mem_filter.mp hi).1) hJ
  refine ⟨p, hp, le_antisymm ?_ (tightCell_minimal I f hf hc hG hp)⟩
  intro x hx
  refine ⟨hG.1 hx, ?_⟩
  intro i hi hz
  have hxle := hG.1 hx i hi
  by_contra hne'
  exact (hpos i (Finset.mem_filter.mpr ⟨hi, x, hx, hxle.lt_of_ne (Ne.symm hne')⟩)).ne' hz

private theorem affine_feasible_closed {ι E : Type*} [TopologicalSpace E]
    (I : Finset ι) (f : ι → E → ℝ) (hc : ∀ i, Continuous (f i)) :
    IsClosed (affineFeasible I f) := by
  have h : affineFeasible I f = ⋂ i ∈ I, {x | 0 ≤ f i x} := by
    ext x
    exact ⟨fun hx => Set.mem_iInter₂.mpr fun i hi => hx i hi,
      fun hx i hi => Set.mem_iInter₂.mp hx i hi⟩
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le continuous_const (hc i)

private theorem tight_cell_closed {ι E : Type*} [TopologicalSpace E]
    (I : Finset ι) (f : ι → E → ℝ) (hc : ∀ i, Continuous (f i)) (p : E) :
    IsClosed (tightCell I f p) := by
  have h : tightCell I f p = affineFeasible I f ∩
      ⋂ i ∈ I.filter (fun i => f i p = 0), {x | f i x = 0} := by
    ext x
    exact and_congr_right fun _ => ⟨fun h => Set.mem_iInter₂.mpr fun i hi =>
      h i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2,
      fun h i hi hz => Set.mem_iInter₂.mp h i (Finset.mem_filter.mpr ⟨hi, hz⟩)⟩
  rw [h]
  exact (affine_feasible_closed I f hc).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (hc i) continuous_const)

private theorem tight_cell_convex {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (I : Finset ι) (f : ι → E → ℝ) (hf : AffineValues f) (p : E) :
    Convex ℝ (tightCell I f p) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · intro i hi
    change 0 ≤ f i (a • x + b • y)
    rw [hf i x y a b hab]
    exact add_nonneg (mul_nonneg ha (hx.1 i hi)) (mul_nonneg hb (hy.1 i hi))
  · intro i hi hz
    rw [hf i x y a b hab, hx.2 i hi hz, hy.2 i hi hz, mul_zero, mul_zero, add_zero]

private theorem tight_cell_extreme {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (I : Finset ι) (f : ι → E → ℝ) (hf : AffineValues f) (p : E) :
    IsExtreme ℝ (affineFeasible I f) (tightCell I f p) := by
  refine ⟨fun x hx => hx.1, ?_⟩
  intro x hx y hy z hz hseg
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
  refine ⟨hx, ?_⟩
  intro i hi hp
  have he := hz.2 i hi hp
  rw [hf i x y a b hab] at he
  by_contra hn
  exact (add_pos_of_pos_of_nonneg (mul_pos ha ((hx i hi).lt_of_ne (Ne.symm hn)))
    (mul_nonneg hb.le (hy i hi))).ne' he

private theorem tight_cell_singleton_iff {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (I : Finset ι) (f : ι → E → ℝ) (hf : AffineValues f)
    (hc : ∀ i, Continuous (f i)) {p : E} (hp : p ∈ affineFeasible I f) :
    tightCell I f p = {p} ↔ p ∈ (affineFeasible I f).extremePoints ℝ := by
  constructor
  · intro h
    have he := tight_cell_extreme I f hf p
    rw [h] at he
    exact he.extremePoints_subset_extremePoints (by rw [extremePoints_singleton]; rfl)
  · intro h
    have he : IsExtreme ℝ (affineFeasible I f) {p} := by
      refine ⟨fun x hx => (show x = p from hx).symm ▸ hp, ?_⟩
      intro x hx y hy z hz hseg
      have hz' : z = p := hz
      subst z
      exact (mem_extremePoints_iff_left.mp h).2 x hx y hy hseg
    apply le_antisymm (tightCell_minimal I f hf hc he rfl)
    exact Set.singleton_subset_iff.mpr ⟨hp, fun _ _ h => h⟩

private theorem affine_feasible_extreme_points_finite {ι E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (I : Finset ι) (f : ι → E → ℝ) (hf : AffineValues f)
    (hc : ∀ i, Continuous (f i)) :
    ((affineFeasible I f).extremePoints ℝ).Finite := by
  let S := (affineFeasible I f).extremePoints ℝ
  let mask (p : E) := {i ∈ (↑I : Set ι) | f i p = 0}
  have hinj : Set.InjOn mask S := by
    intro p hp q hq he
    have hqp : q ∈ tightCell I f p := by
      refine ⟨extremePoints_subset hq, ?_⟩
      intro i hi hz
      have hm : i ∈ mask p := ⟨hi, hz⟩
      exact (he ▸ hm).2
    have ht := (tight_cell_singleton_iff I f hf hc (extremePoints_subset hp)).mpr hp
    rw [ht] at hqp
    exact (show q = p from hqp).symm
  exact (((I.finite_toSet.finite_subsets).subset
    (show mask '' S ⊆ {A | A ⊆ (↑I : Set ι)} from by
      rintro A ⟨p, hp, rfl⟩
      exact fun _ hi => hi.1)).of_finite_image hinj)

private theorem facet_values_affine {X : Set Point} (P : FacetPresentation X) :
    AffineValues P.value := by
  intro F x y a b hab
  simp only [FacetPresentation.value, inner_add_right, real_inner_smul_right]
  nlinarith [congrArg (fun r : ℝ => r * P.offset F) hab]

private theorem facet_values_continuous {X : Set Point} (P : FacetPresentation X) (F : Set Point) :
    Continuous (P.value F) :=
  continuous_const.add (continuous_const.inner continuous_id)

private theorem exposed_face_properties {X F : Set Point}
    (hX : Convex ℝ X) (hF : IsFace X F) :
    Convex ℝ F ∧ IsExtreme ℝ X F := by
  obtain ⟨_, n, b, _, hle, he⟩ := hF
  rw [he]
  refine ⟨?_, fun x hx => hx.1, ?_⟩
  · intro x hx y hy a c ha hc hac
    refine ⟨hX hx.1 hy.1 ha hc hac, ?_⟩
    change inner ℝ n (a • x + c • y) = b
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hx.2, hy.2, ← add_mul, hac, one_mul]
  · intro x hx y hy z hz hseg
    obtain ⟨a, c, ha, hc, hac, rfl⟩ := hseg
    have hz' : inner ℝ n (a • x + c • y) = b := hz.2
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hz'
    refine ⟨hx, (hle x hx).antisymm ?_⟩
    by_contra! hlt
    have hh := mul_lt_mul_of_pos_left hlt ha
    have hh' := mul_le_mul_of_nonneg_left (hle y hy) hc.le
    nlinarith [congrArg (fun k : ℝ => k * b) hac]

private theorem exposed_face_dimension_strict {X F G : Set Point}
    (hF : IsFace X F) (hG : G ⊆ X) (hFG : F ⊂ G) :
    faceDimension F < faceDimension G := by
  obtain ⟨⟨p, hp⟩, n, b, _, _, he⟩ := hF
  have hp' : p ∈ {x ∈ X | inner ℝ n x = b} := he ▸ hp
  have hn := AffineSubspace.direction_le (affineSpan_support (F := F) p n fun x hx =>
    (he ▸ hx).2.trans hp'.2.symm)
  rw [AffineSubspace.direction_mk'] at hn
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (AffineSubspace.direction_le (affineSpan_mono ℝ hFG.le)) ?_
  intro h
  apply hFG.ne
  apply le_antisymm hFG.le
  intro q hq
  have hd := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ G hq)
    (subset_affineSpan ℝ G (hFG.le hp))
  rw [← h] at hd
  have hz : inner ℝ n (q - p) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hn hd)
  rw [inner_sub_right, hp'.2, sub_eq_zero] at hz
  exact he.symm ▸ (show q ∈ {x ∈ X | inner ℝ n x = b} from ⟨hG hq, hz⟩)

private theorem base_tight_cell_face {X : Set Point} (P : FacetPresentation X)
    (hint : (interior X).Nonempty) {p : Point} (hp : p ∈ X)
    {a : Set Point} (ha : a ∈ P.facets) (hpa : P.value a p = 0) :
    IsFace X (tightCell P.facets P.value p) := by
  let A := P.facets.filter (fun F => P.value F p = 0)
  have haA : a ∈ A := Finset.mem_filter.mpr ⟨ha, hpa⟩
  let n : Point := ∑ F ∈ A, P.slope F
  let b : ℝ := ∑ F ∈ A, P.offset F
  have hsum (x : Point) : (∑ F ∈ A, P.value F x) = b + inner ℝ n x := by
    simp only [FacetPresentation.value, Finset.sum_add_distrib, n, b, sum_inner]
  have hpQ : p ∈ affineFeasible P.facets P.value := by
    rw [P.global_solid] at hp
    exact hp
  have hzp : b + inner ℝ n p = 0 := by
    rw [← hsum]
    exact Finset.sum_eq_zero (fun F hF => (Finset.mem_filter.mp hF).2)
  have hnonneg (x : Point) (hx : x ∈ X) (F : Set Point) (hF : F ∈ A) :
      0 ≤ P.value F x := by
    rw [P.global_solid] at hx
    exact hx F (Finset.mem_filter.mp hF).1
  have hn : n ≠ 0 := by
    obtain ⟨x, hx⟩ := hint
    have hFa : P.slope a ≠ 0 := by
      intro he
      have h := P.normalized a ha
      rw [he, norm_zero] at h
      nlinarith
    have hpos : 0 < P.value a x :=
      support_strict_at_interior hx hFa (fun y hy => hnonneg y hy a haA)
    have hle := Finset.single_le_sum (fun F hF => hnonneg x (interior_subset hx) F hF) haA
    intro he
    have hz : b = 0 := by simpa [he] using hzp
    rw [hsum, he, hz, inner_zero_left, add_zero] at hle
    exact hpos.not_ge hle
  refine ⟨⟨p, hpQ, fun _ _ hz => hz⟩, -n, b, neg_ne_zero.mpr hn, ?_, ?_⟩
  · intro x hx
    have hh : 0 ≤ b + inner ℝ n x := by
      rw [← hsum]
      exact Finset.sum_nonneg (fun F hF => hnonneg x hx F hF)
    rw [inner_neg_left]
    linarith
  · ext x
    constructor
    · intro hx
      have hxX : x ∈ X := by rw [P.global_solid]; exact hx.1
      have hz : b + inner ℝ n x = 0 := by
        rw [← hsum]
        exact Finset.sum_eq_zero (fun F hF => hx.2 F (Finset.mem_filter.mp hF).1
          (Finset.mem_filter.mp hF).2)
      refine ⟨hxX, ?_⟩
      change inner ℝ (-n) x = b
      rw [inner_neg_left]
      linarith
    · intro hx
      have hEq : inner ℝ (-n) x = b := hx.2
      rw [inner_neg_left] at hEq
      have hsumzero : (∑ F ∈ A, P.value F x) = 0 := by
        rw [hsum]
        linarith
      refine ⟨?_, ?_⟩
      · have hxX : x ∈ X := hx.1
        rw [P.global_solid] at hxX
        exact hxX
      · intro F hF hFp
        have hFA : F ∈ A := Finset.mem_filter.mpr ⟨hF, hFp⟩
        have hle := Finset.single_le_sum (fun G hG => hnonneg x hx.1 G hG) hFA
        rw [hsumzero] at hle
        exact hle.antisymm (hnonneg x hx.1 F hFA)

private theorem base_tight_cell_dimension {X : Set Point} (P : FacetPresentation X)
    (hint : (interior X).Nonempty) {p : Point} (hp : p ∈ X)
    {a b : Set Point} (ha : a ∈ P.facets) (hb : b ∈ P.facets) (hab : a ≠ b)
    (hpa : P.value a p = 0) (hpb : P.value b p = 0) :
    faceDimension (tightCell P.facets P.value p) ≤ 1 := by
  let F := tightCell P.facets P.value p
  have hsub (c : Set Point) (hc : c ∈ P.facets) (hz : P.value c p = 0) : F ⊆ c := by
    intro x hx
    rw [P.facet c hc]
    refine ⟨?_, hx.2 c hc hz⟩
    rw [P.global_solid]
    exact hx.1
  have habdim := ((P.mem_facets a).mp ha).2
  have hbbdim := ((P.mem_facets b).mp hb).2
  have hbX : b ⊆ X := by
    rw [P.facet b hb]
    exact fun _ hx => hx.1
  have haX : a ⊆ X := by
    rw [P.facet a ha]
    exact fun _ hx => hx.1
  have hFa : F ⊂ a := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨hsub a ha hpa, ?_⟩
    intro he
    have hlt := exposed_face_dimension_strict ((P.mem_facets a).mp ha).1 hbX
      (Set.ssubset_iff_subset_ne.mpr ⟨he ▸ hsub b hb hpb, hab⟩)
    omega
  have hlt := exposed_face_dimension_strict (base_tight_cell_face P hint hp ha hpa) haX hFa
  omega

private theorem base_face_generated {X : Set Point} (P : FacetPresentation X)
    (hX : Convex ℝ X) {F : Set Point} (hF : IsFace X F) (hdim : faceDimension F ≤ 1) :
    ∃ p ∈ X, ∃ a ∈ P.facets, ∃ b ∈ P.facets, a ≠ b ∧
      P.value a p = 0 ∧ P.value b p = 0 ∧ F = tightCell P.facets P.value p := by
  have he : X = affineFeasible P.facets P.value := P.global_solid
  obtain ⟨hc, hG⟩ := exposed_face_properties hX hF
  obtain ⟨p, hp, hEq⟩ := exists_point_generating_face P.facets P.value (facet_values_affine P)
    (facet_values_continuous P) (he ▸ hG) hc hF.1
  have hpX := hG.1 hp
  have hfront : p ∈ frontier X := by
    refine ⟨subset_closure hpX, ?_⟩
    obtain ⟨_, n, b, hn, hle, hface⟩ := hF
    intro hi
    have hpos := support_strict_at_interior (g := -n) (b := b) hi (neg_ne_zero.mpr hn)
      (fun x hx => by rw [inner_neg_left]; linarith [hle x hx])
    have hzero : p ∈ {x ∈ X | inner ℝ n x = b} := hface ▸ hp
    rw [inner_neg_left, hzero.2, add_neg_cancel] at hpos
    exact (lt_irrefl 0) hpos
  obtain ⟨a, ha, hpa⟩ := (facet_frontier P p hpX).mp hfront
  have hex : ∃ b ∈ P.facets, a ≠ b ∧ P.value b p = 0 := by
    by_contra! h
    have hFa : F = a := by
      rw [hEq, P.facet a ha]
      ext x
      constructor
      · intro hx
        exact ⟨he.symm ▸ hx.1, hx.2 a ha hpa⟩
      · intro hx
        refine ⟨he ▸ hx.1, ?_⟩
        intro b hb hpb
        have hbEq : a = b := by
          by_contra hne
          exact h b hb hne hpb
        subst b
        exact hx.2
    have ha' := ((P.mem_facets a).mp ha).2
    rw [hFa] at hdim
    omega
  obtain ⟨b, hb, hab, hpb⟩ := hex
  exact ⟨p, hpX, a, ha, b, hb, hab, hpa, hpb, hEq⟩

private def roofIndices {X : Set Point} (P : FacetPresentation X) :
    Finset (Option (Set Point)) :=
  insert none (P.facets.image some)

private def roofSlack {X : Set Point} (P : FacetPresentation X) :
    Option (Set Point) → LorentzPoint → ℝ
  | none, z => z.1
  | some F, z => P.value F z.2 - z.1

private def roof {X : Set Point} (P : FacetPresentation X) : Set LorentzPoint :=
  affineFeasible (roofIndices P) (roofSlack P)

private def roofCell {X : Set Point} (P : FacetPresentation X) (p : LorentzPoint) :
    Set LorentzPoint :=
  tightCell (roofIndices P) (roofSlack P) p

private theorem roof_slack_affine {X : Set Point} (P : FacetPresentation X) :
    AffineValues (roofSlack P) := by
  intro i x y a b hab
  cases i with
  | none => rfl
  | some F =>
    change P.value F (a • x.2 + b • y.2) - (a * x.1 + b * y.1) =
      a * (P.value F x.2 - x.1) + b * (P.value F y.2 - y.1)
    rw [facet_values_affine P F x.2 y.2 a b hab]
    ring

private theorem roof_slack_continuous {X : Set Point} (P : FacetPresentation X)
    (i : Option (Set Point)) : Continuous (roofSlack P i) := by
  cases i with
  | none => exact continuous_fst
  | some F => exact ((facet_values_continuous P F).comp continuous_snd).sub continuous_fst

private def roofDerivative {X : Set Point} (P : FacetPresentation X) :
    Option (Set Point) → LorentzPoint → ℝ
  | none, d => d.1
  | some F, d => inner ℝ (P.slope F) d.2 - d.1

private theorem roof_slack_ray {X : Set Point} (P : FacetPresentation X)
    (i : Option (Set Point)) (p d : LorentzPoint) (r : ℝ) :
    roofSlack P i (p + r • d) = roofSlack P i p + r * roofDerivative P i d := by
  cases i with
  | none => rfl
  | some F =>
    change P.offset F + inner ℝ (P.slope F) (p.2 + r • d.2) -
        (p.1 + r * d.1) =
      P.offset F + inner ℝ (P.slope F) p.2 - p.1 +
        r * (inner ℝ (P.slope F) d.2 - d.1)
    rw [inner_add_right, real_inner_smul_right]
    ring

private def roofTangentCone {X : Set Point} (P : FacetPresentation X) (p : LorentzPoint) :
    Set LorentzPoint :=
  affineFeasible ((roofIndices P).filter (fun i => roofSlack P i p = 0)) (roofDerivative P)

private def roofDerivativeLinear {X : Set Point} (P : FacetPresentation X)
    (i : Option (Set Point)) : LorentzPoint →ₗ[ℝ] ℝ where
  toFun := roofDerivative P i
  map_add' x y := by
    cases i with
    | none => rfl
    | some F =>
      change inner ℝ (P.slope F) (x.2 + y.2) - (x.1 + y.1) =
        (inner ℝ (P.slope F) x.2 - x.1) + (inner ℝ (P.slope F) y.2 - y.1)
      rw [inner_add_right]
      ring
  map_smul' r x := by
    cases i with
    | none => rfl
    | some F =>
      change inner ℝ (P.slope F) (r • x.2) - r * x.1 =
        r * (inner ℝ (P.slope F) x.2 - x.1)
      rw [real_inner_smul_right]
      ring

private def roofDirection {X : Set Point} (P : FacetPresentation X) (p : LorentzPoint) :
    Submodule ℝ LorentzPoint :=
  ⨅ i ∈ (roofIndices P).filter (fun i => roofSlack P i p = 0),
    LinearMap.ker (roofDerivativeLinear P i)

private theorem roof_direction_mem_iff {X : Set Point} (P : FacetPresentation X)
    (p d : LorentzPoint) :
    d ∈ roofDirection P p ↔ ∀ i ∈ roofIndices P,
      roofSlack P i p = 0 → roofDerivative P i d = 0 := by
  simp only [roofDirection, Submodule.mem_iInf, Finset.mem_filter, LinearMap.mem_ker]
  exact ⟨fun h i hi hz => h i ⟨hi, hz⟩, fun h i hi => h i hi.1 hi.2⟩

private theorem roof_tangent_ray {X : Set Point} (P : FacetPresentation X)
    {p d : LorentzPoint} (hp : p ∈ roof P) (hd : d ∈ roofTangentCone P p) :
    ∃ r : ℝ, 0 < r ∧ p + r • d ∈ roof P ∧ ∀ i ∈ roofIndices P,
      roofSlack P i (p + r • d) = 0 ↔
        roofSlack P i p = 0 ∧ roofDerivative P i d = 0 := by
  let J := (roofIndices P).filter (fun i => roofSlack P i p ≠ 0)
  let U : Set ℝ := ⋂ i ∈ J, {r | 0 < roofSlack P i (p + r • d)}
  have hc : Continuous (fun r : ℝ => p + r • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ho : IsOpen U := isOpen_biInter_finset fun i _ =>
    isOpen_lt continuous_const ((roof_slack_continuous P i).comp hc)
  have h0 : (0 : ℝ) ∈ U := by
    apply Set.mem_iInter₂.mpr
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    change 0 < roofSlack P i (p + (0 : ℝ) • d)
    simpa using (hp i hi'.1).lt_of_ne hi'.2.symm
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds h0)
  let r := ε / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrU : r ∈ U := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr]
    dsimp [r]
    linarith)
  have hne (i : Option (Set Point)) (hi : i ∈ roofIndices P) (hz : roofSlack P i p ≠ 0) :
      0 < roofSlack P i (p + r • d) :=
    Set.mem_iInter₂.mp hrU i (Finset.mem_filter.mpr ⟨hi, hz⟩)
  refine ⟨r, hr, ?_, ?_⟩
  · intro i hi
    by_cases hz : roofSlack P i p = 0
    · rw [roof_slack_ray, hz, zero_add]
      exact mul_nonneg hr.le (hd i (Finset.mem_filter.mpr ⟨hi, hz⟩))
    · exact (hne i hi hz).le
  · intro i hi
    by_cases hz : roofSlack P i p = 0
    · rw [roof_slack_ray, hz, zero_add, mul_eq_zero]
      simp [hr.ne']
    · simp [hz, (hne i hi hz).ne']

private theorem roof_difference_tangent {X : Set Point} (P : FacetPresentation X)
    {p q : LorentzPoint} (hq : q ∈ roof P) :
    q - p ∈ roofTangentCone P p := by
  intro i hi
  have hi' := Finset.mem_filter.mp hi
  have he := roof_slack_ray P i p (q - p) 1
  rw [one_smul, show p + (q - p) = q by abel, hi'.2, zero_add, one_mul] at he
  rw [← he]
  exact hq i hi'.1

private theorem roof_cell_direction {X : Set Point} (P : FacetPresentation X)
    {p : LorentzPoint} (hp : p ∈ roof P) :
    (affineSpan ℝ (roofCell P p)).direction = roofDirection P p := by
  apply le_antisymm
  · have h : affineSpan ℝ (roofCell P p) ≤ AffineSubspace.mk' p (roofDirection P p) := by
      apply affineSpan_le.mpr
      intro q hq
      apply AffineSubspace.mem_mk'.mpr
      apply (roof_direction_mem_iff P p (q - p)).mpr
      intro i hi hz
      have hqz := hq.2 i hi hz
      simpa only [one_smul, show p + (q - p) = q by abel, hz, zero_add, one_mul, hqz,
        eq_comm] using roof_slack_ray P i p (q - p) 1
    simpa only [AffineSubspace.direction_mk'] using AffineSubspace.direction_le h
  · intro d hd
    have hz := (roof_direction_mem_iff P p d).mp hd
    have hcone : d ∈ roofTangentCone P p := by
      intro i hi
      obtain ⟨hi, hi0⟩ := Finset.mem_filter.mp hi
      exact (hz i hi hi0).ge
    obtain ⟨r, hr, hq, hmask⟩ := roof_tangent_ray P hp hcone
    have hq' : p + r • d ∈ roofCell P p :=
      ⟨hq, fun i hi hi0 => (hmask i hi).mpr ⟨hi0, hz i hi hi0⟩⟩
    have hp' : p ∈ roofCell P p := ⟨hp, fun _ _ h => h⟩
    have hv := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hq')
      (subset_affineSpan ℝ _ hp')
    change p + r • d - p ∈ (affineSpan ℝ (roofCell P p)).direction at hv
    rw [add_sub_cancel_left] at hv
    have hv' := (affineSpan ℝ (roofCell P p)).direction.smul_mem r⁻¹ hv
    simpa only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using hv'

private theorem roof_tight_face_subset {X : Set Point} (P : FacetPresentation X)
    {p q : LorentzPoint} (hq : q ∈ roof P) :
    roofCell P q ⊆ roofCell P p ↔ q ∈ roofCell P p := by
  refine ⟨fun h => h ⟨hq, fun _ _ h => h⟩, ?_⟩
  intro h z hz
  exact ⟨hz.1, fun i hi hp => hz.2 i hi (h.2 i hi hp)⟩

private theorem roof_mem_iff {X : Set Point} (P : FacetPresentation X) (p : LorentzPoint) :
    p ∈ roof P ↔ 0 ≤ p.1 ∧ ∀ F ∈ P.facets, p.1 ≤ P.value F p.2 := by
  constructor
  · intro hp
    refine ⟨hp none (by simp [roofIndices]), ?_⟩
    intro F hF
    exact sub_nonneg.mp (hp (some F) (by simpa [roofIndices] using hF))
  · intro hp i hi
    cases i with
    | none => exact hp.1
    | some F => exact sub_nonneg.mpr (hp.2 F (by simpa [roofIndices] using hi))

private theorem roof_compact {X : Set Point} (P : FacetPresentation X) (hX : IsCompact X) :
    IsCompact (roof P) := by
  have hne : P.facets.Nonempty := by
    by_contra h
    have hz := Finset.not_nonempty_iff_eq_empty.mp h
    obtain ⟨x, hx⟩ := exists_norm_eq (E := Point) (zero_le_one : (0 : ℝ) ≤ 1)
    have hxX : x ∈ X := by
      rw [P.global_solid]
      simp [hz]
    exact (show ‖x‖ < 1 from P.klein hxX).ne hx
  obtain ⟨F, hF⟩ := hne
  let b := |P.offset F| + ‖P.slope F‖
  have hsub : roof P ⊆ Set.Icc (0 : ℝ) b ×ˢ X := by
    intro p hp
    obtain ⟨ht, hle⟩ := (roof_mem_iff P p).mp hp
    have hx : p.2 ∈ X := by
      rw [P.global_solid]
      exact fun G hG => ht.trans (hle G hG)
    have hk : ‖p.2‖ < 1 := P.klein hx
    refine ⟨⟨ht, (hle F hF).trans ?_⟩, hx⟩
    change P.offset F + inner ℝ (P.slope F) p.2 ≤ b
    have hinner := (le_abs_self (inner ℝ (P.slope F) p.2)).trans
      (abs_real_inner_le_norm (P.slope F) p.2)
    have hmul := mul_le_mul_of_nonneg_left hk.le (norm_nonneg (P.slope F))
    dsimp [b]
    linarith [le_abs_self (P.offset F)]
  exact (isCompact_Icc.prod hX).of_isClosed_subset
    (affine_feasible_closed _ _ (roof_slack_continuous P)) hsub

private theorem roof_vertices_finite {X : Set Point} (P : FacetPresentation X) :
    ((roof P).extremePoints ℝ).Finite :=
  affine_feasible_extreme_points_finite _ _ (roof_slack_affine P) (roof_slack_continuous P)

private theorem roof_cell_hull_of_vertices {X : Set Point} (P : FacetPresentation X)
    (hX : IsCompact X) (p : LorentzPoint) :
    roofCell P p = convexHull ℝ ((roof P).extremePoints ℝ ∩ roofCell P p) := by
  have hcv := tight_cell_convex (roofIndices P) (roofSlack P) (roof_slack_affine P) p
  have hcl := tight_cell_closed (roofIndices P) (roofSlack P) (roof_slack_continuous P) p
  have he := tight_cell_extreme (roofIndices P) (roofSlack P) (roof_slack_affine P) p
  have hcmp : IsCompact (roofCell P p) := (roof_compact P hX).of_isClosed_subset hcl he.1
  have hsub : (roofCell P p).extremePoints ℝ ⊆ (roof P).extremePoints ℝ ∩ roofCell P p :=
    fun x hx => ⟨he.extremePoints_subset_extremePoints hx, extremePoints_subset hx⟩
  apply le_antisymm
  · have hs := ((roof_vertices_finite P).inter_of_left (roofCell P p)).isClosed_convexHull ℝ
    exact (closure_convexHull_extremePoints hcmp hcv).symm.trans_le
      (closure_minimal (convexHull_mono hsub) hs)
  · exact convexHull_min Set.inter_subset_right hcv

private theorem roof_cell_mem_iff {X : Set Point} (P : FacetPresentation X) (p z : LorentzPoint) :
    z ∈ roofCell P p ↔ z ∈ roof P ∧ (p.1 = 0 → z.1 = 0) ∧
      ∀ F ∈ P.facets, P.value F p.2 = p.1 → P.value F z.2 = z.1 := by
  constructor
  · intro hz
    refine ⟨hz.1, hz.2 none (by simp [roofIndices]), ?_⟩
    intro F hF hFp
    exact sub_eq_zero.mp (hz.2 (some F) (by simpa [roofIndices] using hF) (sub_eq_zero.mpr hFp))
  · intro hz
    refine ⟨hz.1, ?_⟩
    intro i hi hp
    cases i with
    | none => exact hz.2.1 hp
    | some F =>
      exact sub_eq_zero.mpr (hz.2.2 F (by simpa [roofIndices] using hi) (sub_eq_zero.mp hp))

private def roofActive {X : Set Point} (P : FacetPresentation X) (p : LorentzPoint) :
    Set (Set Point) :=
  {F | F ∈ P.facets ∧ P.value F p.2 = p.1}

private theorem roof_active_slopes_injective {X : Set Point} (P : FacetPresentation X)
    (p : LorentzPoint) : Set.InjOn P.slope (roofActive P p) := by
  intro F hF G hG h
  have hf : P.value F p.2 = p.1 := hF.2
  have hg : P.value G p.2 = p.1 := hG.2
  have he : P.offset F = P.offset G := by
    dsimp [FacetPresentation.value] at hf hg
    rw [h] at hf
    linarith
  rw [P.facet F hF.1, P.facet G hG.1, h, he]

private def ascendingSlice {X : Set Point} (P : FacetPresentation X)
    (p : LorentzPoint) (base : Point) : Set Point :=
  {v | (p.1 = 0 → 0 ≤ 1 + inner ℝ base v) ∧
    ∀ F ∈ roofActive P p, 1 ≤ inner ℝ (P.slope F - base) v}

private def roofHeight (base : Point) (p : LorentzPoint) : ℝ :=
  p.1 - inner ℝ base p.2

private def roofHeightLinear (base : Point) : LorentzPoint →ₗ[ℝ] ℝ where
  toFun := roofHeight base
  map_add' x y := by
    change x.1 + y.1 - inner ℝ base (x.2 + y.2) =
      (x.1 - inner ℝ base x.2) + (y.1 - inner ℝ base y.2)
    rw [inner_add_right]
    ring
  map_smul' r x := by
    change r * x.1 - inner ℝ base (r • x.2) = r * (x.1 - inner ℝ base x.2)
    rw [real_inner_smul_right]
    ring

private theorem roof_height_ray (base : Point) (p d : LorentzPoint) (r : ℝ) :
    roofHeight base (p + r • d) = roofHeight base p + r * roofHeight base d := by
  change (p.1 + r * d.1) - inner ℝ base (p.2 + r • d.2) =
    p.1 - inner ℝ base p.2 + r * (d.1 - inner ℝ base d.2)
  rw [inner_add_right, real_inner_smul_right]
  ring

private theorem roof_height_continuous_base (p : LorentzPoint) :
    Continuous (fun b : Point => roofHeight b p) :=
  continuous_const.sub (continuous_id.inner continuous_const)

private theorem roof_height_separation_dense {p q : LorentzPoint} (hpq : p ≠ q) :
    Dense {b : Point | roofHeight b p ≠ roofHeight b q} := by
  apply dense_iff_inter_open.mpr
  intro U hU hUn
  obtain ⟨b, hb⟩ := hUn
  by_cases h : roofHeight b p = roofHeight b q
  · have hxy : p.2 - q.2 ≠ 0 := by
      intro he
      have hs := sub_eq_zero.mp he
      apply hpq
      refine Prod.ext ?_ hs
      dsimp [roofHeight] at h
      rw [hs] at h
      linarith
    obtain ⟨ε, hε, hbU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hb)
    let x := p.2 - q.2
    let s := ε / (2 * ‖x‖)
    have hx : 0 < ‖x‖ := norm_pos_iff.mpr hxy
    have hs : 0 < s := by dsimp [s]; positivity
    have hball : b + s • x ∈ Metric.ball b ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hs]
      have he : s * ‖x‖ = ε / 2 := by dsimp [s]; field_simp
      rw [he]
      linarith
    refine ⟨b + s • x, hbU hball, ?_⟩
    intro he
    change p.1 - inner ℝ (b + s • x) p.2 = q.1 - inner ℝ (b + s • x) q.2 at he
    simp only [inner_add_left, real_inner_smul_left] at he
    have hdiff : 0 < inner ℝ x p.2 - inner ℝ x q.2 := by
      rw [← inner_sub_right]
      exact real_inner_self_pos.mpr hxy
    dsimp [roofHeight] at h
    nlinarith [mul_pos hs hdiff]
  · exact ⟨b, hb, h⟩

private theorem roof_height_generic (S : Set LorentzPoint) (hS : S.Finite)
    (U : Set Point) (hU : IsOpen U) (h0 : 0 ∈ U) :
    ∃ b ∈ U, Set.InjOn (roofHeight b) S ∧
      ∀ p ∈ S, ∀ q ∈ S, p.1 < q.1 → roofHeight b p < roofHeight b q := by
  let A : Set (LorentzPoint × LorentzPoint) := {z ∈ S ×ˢ S | z.1 ≠ z.2}
  let B : Set (LorentzPoint × LorentzPoint) := {z ∈ S ×ˢ S | z.1.1 < z.2.1}
  let D (z : LorentzPoint × LorentzPoint) : Set Point :=
    {b | roofHeight b z.1 ≠ roofHeight b z.2}
  let W (z : LorentzPoint × LorentzPoint) : Set Point :=
    {b | roofHeight b z.1 < roofHeight b z.2}
  have hA : A.Finite := (hS.prod hS).subset (fun _ h => h.1)
  have hB : B.Finite := (hS.prod hS).subset (fun _ h => h.1)
  have hd : Dense (⋂ z ∈ A, D z) := dense_biInter_of_isOpen (S := A) (f := D)
    (fun z _ => isOpen_ne_fun (roof_height_continuous_base z.1) (roof_height_continuous_base z.2))
    hA.countable (fun _ hz => roof_height_separation_dense hz.2)
  have hw : IsOpen (⋂ z ∈ B, W z) := hB.isOpen_biInter fun z _ =>
    isOpen_lt (roof_height_continuous_base z.1) (roof_height_continuous_base z.2)
  have hw0 : (0 : Point) ∈ ⋂ z ∈ B, W z := by
    apply Set.mem_iInter₂.mpr
    intro z hz
    simpa [W, roofHeight] using hz.2
  obtain ⟨b, ⟨hbU, hbW⟩, hbD⟩ := hd.inter_open_nonempty _ (hU.inter hw) ⟨0, h0, hw0⟩
  refine ⟨b, hbU, ?_, ?_⟩
  · intro p hp q hq he
    by_contra hn
    exact (Set.mem_iInter₂.mp hbD (p, q) ⟨⟨hp, hq⟩, hn⟩) he
  · intro p hp q hq hpq
    exact Set.mem_iInter₂.mp hbW (p, q) ⟨⟨hp, hq⟩, hpq⟩

private theorem roof_ascending_slice_iff {X : Set Point} (P : FacetPresentation X)
    (p : LorentzPoint) (base v : Point) :
    (1 + inner ℝ base v, v) ∈ roofTangentCone P p ↔ v ∈ ascendingSlice P p base := by
  let d : LorentzPoint := (1 + inner ℝ base v, v)
  constructor
  · intro hd
    refine ⟨?_, ?_⟩
    · intro hp
      exact hd none (Finset.mem_filter.mpr ⟨by simp [roofIndices], hp⟩)
    · intro F hF
      have hm : some F ∈ roofIndices P := by simpa [roofIndices] using hF.1
      have hz : roofSlack P (some F) p = 0 := sub_eq_zero.mpr hF.2
      have hle : 0 ≤ roofDerivative P (some F) d :=
        hd (some F) (Finset.mem_filter.mpr ⟨hm, hz⟩)
      change 0 ≤ inner ℝ (P.slope F) v - (1 + inner ℝ base v) at hle
      rw [inner_sub_left]
      linarith
  · intro hv i hi
    have hi' := Finset.mem_filter.mp hi
    cases i with
    | none => exact hv.1 hi'.2
    | some F =>
      have hm : F ∈ P.facets := by simpa [roofIndices] using hi'.1
      have hF : F ∈ roofActive P p := ⟨hm, sub_eq_zero.mp hi'.2⟩
      have hle := hv.2 F hF
      change 1 ≤ inner ℝ (P.slope F - base) v at hle
      rw [inner_sub_left] at hle
      change 0 ≤ inner ℝ (P.slope F) v - (1 + inner ℝ base v)
      linarith

private theorem roof_ascending_slice_nonempty {X : Set Point} (P : FacetPresentation X)
    (base : Point) {p : LorentzPoint} (hp : p ∈ roof P) :
    (ascendingSlice P p base).Nonempty ↔
      ∃ q ∈ roof P, roofHeight base p < roofHeight base q := by
  constructor
  · rintro ⟨v, hv⟩
    let d : LorentzPoint := (1 + inner ℝ base v, v)
    have hd : d ∈ roofTangentCone P p := (roof_ascending_slice_iff P p base v).mpr hv
    obtain ⟨r, hr, hq, _⟩ := roof_tangent_ray P hp hd
    refine ⟨p + r • d, hq, ?_⟩
    have h1 : roofHeight base d = 1 := by dsimp [roofHeight, d]; ring
    rw [roof_height_ray, h1, mul_one]
    linarith
  · rintro ⟨q, hq, hhigh⟩
    have hd := roof_difference_tangent P (p := p) hq
    let h := roofHeight base q - roofHeight base p
    have hh : 0 < h := sub_pos.mpr hhigh
    let d := h⁻¹ • (q - p)
    have hder (i : Option (Set Point)) :
        roofDerivative P i d = h⁻¹ * roofDerivative P i (q - p) := by
      cases i with
      | none => rfl
      | some F =>
        change inner ℝ (P.slope F) (h⁻¹ • (q.2 - p.2)) - h⁻¹ * (q.1 - p.1) =
          h⁻¹ * (inner ℝ (P.slope F) (q.2 - p.2) - (q.1 - p.1))
        rw [real_inner_smul_right]
        ring
    have hd' : d ∈ roofTangentCone P p := by
      intro i hi
      rw [hder]
      exact mul_nonneg (inv_nonneg.mpr hh.le) (hd i hi)
    have h1 : roofHeight base d = 1 := by
      change h⁻¹ * (q.1 - p.1) - inner ℝ base (h⁻¹ • (q.2 - p.2)) = 1
      rw [real_inner_smul_right, ← mul_sub, inner_sub_right]
      have he : q.1 - p.1 - (inner ℝ base q.2 - inner ℝ base p.2) = h := by
        dsimp [h, roofHeight]
        ring
      rw [he, inv_mul_cancel₀ hh.ne']
    have hD : (1 + inner ℝ base d.2, d.2) = d := by
      apply Prod.ext
      · change 1 + inner ℝ base d.2 = d.1
        dsimp [roofHeight] at h1
        linarith
      · rfl
    exact ⟨d.2, (roof_ascending_slice_iff P p base d.2).mp (hD.symm ▸ hd')⟩

private theorem ascending_active_projected_exposed {X : Set Point} (P : FacetPresentation X)
    {p : LorentzPoint} (hp : p ∈ roof P) (base d view : Point) (hbase : ‖base‖ < 1)
    (F : Set Point) (hF : F ∈ roofActive P p)
    (hdF : inner ℝ d (P.slope F - base) = 1)
    (hd : ∀ G ∈ roofActive P p, 1 ≤ inner ℝ d (P.slope G - base))
    (hview : ∀ G ∈ roofActive P p, 0 < inner ℝ view (P.slope G - base)) :
    let project := fun G : Set Point =>
      (inner ℝ view (P.slope G - base))⁻¹ • (P.slope G - base)
    ∃ n : Point, inner ℝ n (project F) = 0 ∧
      ∀ G ∈ roofActive P p, G ≠ F → inner ℝ n (project G) < 0 := by
  have hp' := (roof_mem_iff P p).mp hp
  have hx : p.2 ∈ X := by
    rw [P.global_solid]
    exact fun G hG => hp'.1.trans (hp'.2 G hG)
  have hb : slopeQuadratic p.2 p.1 base < 1 := by
    dsimp [slopeQuadratic]
    nlinarith [norm_nonneg base, sq_nonneg (p.1 - inner ℝ base p.2)]
  let S := P.slope '' roofActive P p
  have hS : ∀ q ∈ S, slopeQuadratic p.2 p.1 q = 1 := by
    rintro q ⟨G, hG, rfl⟩
    exact active_slope_quadratic P G hG.1 p.2 p.1 hG.2
  obtain ⟨n, hn, hlt⟩ := visible_slope_projects_to_exposed_point
    p.2 base (P.slope F) d view p.1 S (P.klein hx) hb (hS _ ⟨F, hF, rfl⟩)
    hS hdF (by rintro q ⟨G, hG, rfl⟩; exact hd G hG)
    (by rintro q ⟨G, hG, rfl⟩; exact hview G hG)
  exact ⟨n, hn, fun G hG hne => hlt _ ⟨G, hG, rfl⟩
    (fun he => hne (roof_active_slopes_injective P p hG hF he))⟩

private def medialRoofCells {X : Set Point} (P : FacetPresentation X) :
    Set (Set LorentzPoint) :=
  {D | ∃ p ∈ roof P, ∃ a ∈ roofActive P p, ∃ b ∈ roofActive P p,
    a ≠ b ∧ D = roofCell P p}

private theorem roof_vertex_is_medial {X : Set Point} (P : FacetPresentation X)
    {p : LorentzPoint} (hp : p ∈ (roof P).extremePoints ℝ) :
    ({p} : Set LorentzPoint) ∈ medialRoofCells P := by
  have hpr := extremePoints_subset hp
  have hs : roofCell P p = {p} :=
    (tight_cell_singleton_iff _ _ (roof_slack_affine P) (roof_slack_continuous P) hpr).mpr hp
  suffices h : ∃ a ∈ roofActive P p, ∃ b ∈ roofActive P p, a ≠ b by
    obtain ⟨a, ha, b, hb, hab⟩ := h
    exact ⟨p, hpr, a, ha, b, hb, hab, hs.symm⟩
  by_contra! hn
  have hx : ∃ x : Point, x ≠ 0 ∧ ∀ a ∈ roofActive P p, inner ℝ (P.slope a) x = 0 := by
    have hex : ∃ x : Point, x ≠ 0 := by
      obtain ⟨x, hx⟩ := exists_norm_eq (E := Point) (zero_le_one : (0 : ℝ) ≤ 1)
      refine ⟨x, ?_⟩
      rintro rfl
      simp at hx
    by_cases hne : (roofActive P p).Nonempty
    · obtain ⟨a, ha⟩ := hne
      suffices h : ∃ x : Point, x ≠ 0 ∧ inner ℝ (P.slope a) x = 0 by
        obtain ⟨x, hx, hax⟩ := h
        refine ⟨x, hx, fun b hb => ?_⟩
        have he := hn a ha b hb
        simpa only [← he] using hax
      by_cases hz : P.slope a = 0
      · obtain ⟨x, hx⟩ := hex
        exact ⟨x, hx, by simp [hz]⟩
      · have hbot : (ℝ ∙ P.slope a)ᗮ ≠ ⊥ := by
          intro he
          have hf := normal_hyperplane_finrank _ hz
          rw [he] at hf
          simp at hf
        obtain ⟨x, hx, hxn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        exact ⟨x, hxn, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx⟩
    · obtain ⟨x, hx⟩ := hex
      exact ⟨x, hx, fun a ha => (hne ⟨a, ha⟩).elim⟩
  obtain ⟨x, hx, hxs⟩ := hx
  let d : LorentzPoint := (0, x)
  have hd (i : Option (Set Point)) (hi : i ∈ roofIndices P) (hz : roofSlack P i p = 0) :
      roofDerivative P i d = 0 := by
    cases i with
    | none => rfl
    | some F =>
      have hF : F ∈ roofActive P p := ⟨by simpa [roofIndices] using hi, sub_eq_zero.mp hz⟩
      change inner ℝ (P.slope F) x - 0 = 0
      simp [hxs F hF]
  have hdt : d ∈ roofTangentCone P p := by
    intro i hi
    obtain ⟨hi, hz⟩ := Finset.mem_filter.mp hi
    exact (hd i hi hz).ge
  obtain ⟨r, hr, hq, hmask⟩ := roof_tangent_ray P hpr hdt
  have hqc : p + r • d ∈ roofCell P p :=
    ⟨hq, fun i hi hz => (hmask i hi).mpr ⟨hz, hd i hi hz⟩⟩
  rw [hs] at hqc
  have he : p + r • d = p := hqc
  have hzero : r • d = 0 := by apply add_left_cancel (a := p); simpa using he
  exact hx (congrArg Prod.snd ((smul_eq_zero.mp hzero).resolve_left hr.ne'))

private def cellVertices {X : Set Point} (P : FacetPresentation X) (D : Set LorentzPoint) :
    Set LorentzPoint := (roof P).extremePoints ℝ ∩ D

private def roofDimension (D : Set LorentzPoint) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ D).direction

private theorem medial_roof_dim_le_two {X : Set Point} (P : FacetPresentation X)
    {D : Set LorentzPoint} (hD : D ∈ medialRoofCells P) : roofDimension D ≤ 2 := by
  obtain ⟨p, hp, a, ha, b, hb, hab, rfl⟩ := hD
  have hne : P.slope a - P.slope b ≠ 0 :=
    sub_ne_zero.mpr (fun h => hab (roof_active_slopes_injective P p ha hb h))
  rw [roofDimension, roof_cell_direction P hp, ← normal_hyperplane_finrank _ hne]
  let f := (LinearMap.snd ℝ ℝ Point).comp (roofDirection P p).subtype
  have hder (u : roofDirection P p) (F : Set Point) (hF : F ∈ roofActive P p) :
      inner ℝ (P.slope F) u.val.2 = u.val.1 := by
    apply sub_eq_zero.mp
    exact (roof_direction_mem_iff P p u).mp u.prop (some F)
      (by simpa [roofIndices] using hF.1) (sub_eq_zero.mpr hF.2)
  have hinj : Function.Injective f := by
    intro u v he
    change u.val.2 = v.val.2 at he
    exact Subtype.ext (Prod.ext ((hder u a ha).symm.trans (he ▸ hder v a ha)) he)
  rw [← LinearMap.finrank_range_of_inj hinj]
  apply Submodule.finrank_mono
  rintro _ ⟨u, rfl⟩
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  change inner ℝ (P.slope a - P.slope b) u.val.2 = 0
  rw [inner_sub_left, hder u a ha, hder u b hb, sub_self]

private theorem roof_cell_dim_strict {X : Set Point} (P : FacetPresentation X)
    {p q : LorentzPoint} (hp : p ∈ roof P) (hq : q ∈ roof P)
    (h : roofCell P q ⊂ roofCell P p) :
    roofDimension (roofCell P q) < roofDimension (roofCell P p) := by
  rw [roofDimension, roofDimension, roof_cell_direction P hp, roof_cell_direction P hq]
  apply Submodule.finrank_lt_finrank_of_lt
  have hle := AffineSubspace.direction_le (affineSpan_mono ℝ h.le)
  rw [roof_cell_direction P hp, roof_cell_direction P hq] at hle
  refine lt_of_le_of_ne hle (fun he => h.not_ge ?_)
  apply (roof_tight_face_subset P hp).mpr
  have hp' : p ∈ roofCell P p := ⟨hp, fun _ _ h0 => h0⟩
  have hq' : q ∈ roofCell P p := h.le ⟨hq, fun _ _ h0 => h0⟩
  have hv := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hp')
    (subset_affineSpan ℝ _ hq')
  rw [roof_cell_direction P hp, ← he] at hv
  refine ⟨hp, fun i hi hz => ?_⟩
  have hd := (roof_direction_mem_iff P q (p - q)).mp hv i hi hz
  simpa only [one_smul, show q + (p - q) = p by abel, hz, hd, zero_add, mul_zero]
    using roof_slack_ray P i q (p - q) 1

private theorem medial_roof_dim_strict {X : Set Point} (P : FacetPresentation X)
    {D E : Set LorentzPoint} (hD : D ∈ medialRoofCells P) (hE : E ∈ medialRoofCells P)
    (h : D ⊂ E) : roofDimension D < roofDimension E := by
  obtain ⟨q, hq, _, _, _, _, _, rfl⟩ := hD
  obtain ⟨p, hp, _, _, _, _, _, rfl⟩ := hE
  exact roof_cell_dim_strict P hp hq h

private theorem medial_roof_hull {X : Set Point} (P : FacetPresentation X)
    (hX : IsCompact X) {D : Set LorentzPoint} (hD : D ∈ medialRoofCells P) :
    D = convexHull ℝ (cellVertices P D) := by
  obtain ⟨p, _, _, _, _, _, _, rfl⟩ := hD
  exact roof_cell_hull_of_vertices P hX p

private theorem medial_roof_vertex_min {X : Set Point} (P : FacetPresentation X)
    (hX : IsCompact X) (base : Point) {D : Set LorentzPoint} (hD : D ∈ medialRoofCells P) :
    ∃ p ∈ cellVertices P D, ∀ q ∈ cellVertices P D, roofHeight base p ≤ roofHeight base q := by
  obtain ⟨p, hp, _, _, _, _, _, rfl⟩ := hD
  have hn : (cellVertices P (roofCell P p)).Nonempty := by
    by_contra hn
    have he := Set.not_nonempty_iff_eq_empty.mp hn
    have hh := roof_cell_hull_of_vertices P hX p
    change roofCell P p = convexHull ℝ (cellVertices P (roofCell P p)) at hh
    rw [he, convexHull_empty] at hh
    have hp' : p ∈ roofCell P p := ⟨hp, fun _ _ h => h⟩
    rw [hh] at hp'
    exact hp'
  exact Set.exists_min_image _ (roofHeight base) ((roof_vertices_finite P).inter_of_left _) hn

private theorem medial_roof_small_cell {X : Set Point} (P : FacetPresentation X)
    (hX : IsCompact X) (base : Point)
    (hgen : Set.InjOn (roofHeight base) ((roof P).extremePoints ℝ))
    {D : Set LorentzPoint} (hD : D ∈ medialRoofCells P) (hd : roofDimension D ≤ 1) :
    (∃ p ∈ cellVertices P D, D = {p}) ∨
      ∃ p q : LorentzPoint, cellVertices P D = {p, q} ∧ roofHeight base p < roofHeight base q := by
  let S := cellVertices P D
  have hS : S.Finite := (roof_vertices_finite P).inter_of_left D
  obtain ⟨p, hp, hmin⟩ := medial_roof_vertex_min P hX base hD
  obtain ⟨q, hq, hmax⟩ := Set.exists_max_image S (roofHeight base) hS ⟨p, hp⟩
  have hpq := hmin q hq
  rcases hpq.eq_or_lt with he | hlt
  · have hs : S = {p} := by
      apply le_antisymm _ (Set.singleton_subset_iff.mpr hp)
      intro r hr
      exact hgen hr.1 hp.1 ((hmax r hr).trans_eq he.symm |>.antisymm (hmin r hr))
    exact Or.inl ⟨p, hp, by rw [medial_roof_hull P hX hD, show cellVertices P D = {p} from hs,
      convexHull_singleton]⟩
  · let U := (affineSpan ℝ D).direction
    let f := (roofHeightLinear base).comp U.subtype
    have hdiff {x y : LorentzPoint} (hx : x ∈ affineSpan ℝ D) (hy : y ∈ affineSpan ℝ D) :
        x - y ∈ U := AffineSubspace.vsub_mem_direction hx hy
    obtain ⟨u, hu⟩ := finrank_le_one_iff.mp hd
    have hfu : f u ≠ 0 := by
      intro hz
      obtain ⟨r, hr⟩ := hu ⟨q - p, hdiff (subset_affineSpan ℝ D hq.2)
        (subset_affineSpan ℝ D hp.2)⟩
      have hf := congrArg f hr
      rw [map_smul, hz, smul_zero] at hf
      have hzero : roofHeightLinear base (q - p) = 0 := hf.symm
      rw [map_sub] at hzero
      exact hlt.ne (sub_eq_zero.mp hzero).symm
    have hHeq {x y : LorentzPoint} (hx : x ∈ affineSpan ℝ D) (hy : y ∈ affineSpan ℝ D)
        (hxy : roofHeight base x = roofHeight base y) : x = y := by
      obtain ⟨r, hr⟩ := hu ⟨x - y, hdiff hx hy⟩
      have hf := congrArg f hr
      have hf0 : roofHeightLinear base (x - y) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr hxy
      change f (r • u) = roofHeightLinear base (x - y) at hf
      rw [map_smul, hf0] at hf
      have hr0 := (smul_eq_zero.mp hf).resolve_right hfu
      rw [hr0, zero_smul] at hr
      exact sub_eq_zero.mp (congrArg Subtype.val hr.symm)
    refine Or.inr ⟨p, q, le_antisymm ?_ ?_, hlt⟩
    · intro r hr
      by_contra hn
      have hnp : r ≠ p := fun e => hn (Or.inl e)
      have hnq : r ≠ q := fun e => hn (Or.inr (Set.mem_singleton_iff.mpr e))
      have hpr := (hmin r hr).lt_of_ne (fun e => hnp (hgen hr.1 hp.1 e.symm))
      have hrq := (hmax r hr).lt_of_ne (fun e => hnq (hgen hr.1 hq.1 e))
      let a := (roofHeight base q - roofHeight base r) / (roofHeight base q - roofHeight base p)
      let b := (roofHeight base r - roofHeight base p) / (roofHeight base q - roofHeight base p)
      have hab : a + b = 1 := by
        dsimp [a, b]
        rw [← add_div, show roofHeight base q - roofHeight base r +
          (roofHeight base r - roofHeight base p) = roofHeight base q - roofHeight base p by ring,
          div_self (sub_ne_zero.mpr hlt.ne')]
      have hv : a • p + b • q ∈ affineSpan ℝ D :=
        (affineSpan ℝ D).convex (subset_affineSpan ℝ D hp.2) (subset_affineSpan ℝ D hq.2)
          (div_pos (sub_pos.mpr hrq) (sub_pos.mpr hlt)).le
          (div_pos (sub_pos.mpr hpr) (sub_pos.mpr hlt)).le hab
      have he' : r = a • p + b • q := by
        apply hHeq (subset_affineSpan ℝ D hr.2) hv
        change roofHeight base r = roofHeightLinear base (a • p + b • q)
        rw [map_add, map_smul, map_smul]
        change roofHeight base r = a * roofHeight base p + b * roofHeight base q
        dsimp [a, b]
        field_simp
        <;> ring
      exact hnp ((mem_extremePoints_iff_left.mp hr.1).2 p hp.1.1 q hq.1.1
        ⟨a, b, div_pos (sub_pos.mpr hrq) (sub_pos.mpr hlt),
          div_pos (sub_pos.mpr hpr) (sub_pos.mpr hlt), hab, he'.symm⟩).symm
    · intro r hr
      rcases hr with (rfl | hr)
      · exact hp
      · exact (Set.mem_singleton_iff.mp hr).symm ▸ hq

private theorem medial_roof_cells_finite {X : Set Point} (P : FacetPresentation X)
    (hX : IsCompact X) : (medialRoofCells P).Finite := by
  apply ((roof_vertices_finite P).finite_subsets.image (convexHull ℝ)).subset
  rintro D ⟨p, _, _, _, _, _, _, rfl⟩
  exact ⟨cellVertices P (roofCell P p), Set.inter_subset_left,
    (roof_cell_hull_of_vertices P hX p).symm⟩

private theorem medial_roof_rank {X : Set Point} (P : FacetPresentation X)
    (hX : IsCompact X) (base : Point) :
    ∃ (vertex : Set LorentzPoint → LorentzPoint) (rank : Set LorentzPoint → ℕ),
      Set.InjOn rank (medialRoofCells P) ∧
      (∀ D ∈ medialRoofCells P, vertex D ∈ cellVertices P D ∧
        ∀ q ∈ cellVertices P D, roofHeight base (vertex D) ≤ roofHeight base q) ∧
      (∀ D ∈ medialRoofCells P, ∀ E ∈ medialRoofCells P,
        roofHeight base (vertex D) < roofHeight base (vertex E) → rank D < rank E) ∧
      ∀ D ∈ medialRoofCells P, ∀ E ∈ medialRoofCells P, D ⊂ E →
        roofHeight base (vertex D) = roofHeight base (vertex E) → rank D < rank E := by
  have hex (D : Set LorentzPoint) (hD : D ∈ medialRoofCells P) :=
    medial_roof_vertex_min P hX base hD
  let v (D : Set LorentzPoint) := if hD : D ∈ medialRoofCells P then (hex D hD).choose else 0
  have hv (D : Set LorentzPoint) (hD : D ∈ medialRoofCells P) : v D ∈ cellVertices P D ∧
      ∀ q ∈ cellVertices P D, roofHeight base (v D) ≤ roofHeight base q := by
    simp only [v, dif_pos hD]
    exact (hex D hD).choose_spec
  let key (D : Set LorentzPoint) : Lex (ℝ × ℕ) :=
    toLex (roofHeight base (v D), (cellVertices P D).ncard)
  obtain ⟨rank, hi, hmono⟩ := rank_refining _ (medial_roof_cells_finite P hX) key
  refine ⟨v, rank, hi, hv, fun D hD E hE h => hmono D hD E hE
    (Prod.Lex.lt_iff.mpr (Or.inl h)), ?_⟩
  intro D hD E hE hDE he
  have hsv : cellVertices P D ⊂ cellVertices P E := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨fun p hp => ⟨hp.1, hDE.le hp.2⟩, ?_⟩
    intro hh
    obtain ⟨p, _, _, _, _, _, _, hDp⟩ := hD
    obtain ⟨q, _, _, _, _, _, _, hEq⟩ := hE
    have hd : D = convexHull ℝ (cellVertices P D) := by
      rw [hDp]
      exact roof_cell_hull_of_vertices P hX p
    have hr : E = convexHull ℝ (cellVertices P E) := by
      rw [hEq]
      exact roof_cell_hull_of_vertices P hX q
    exact hDE.ne (hd.trans ((congrArg (convexHull ℝ) hh).trans hr.symm))
  exact hmono D hD E hE (Prod.Lex.lt_iff.mpr (Or.inr
    ⟨he, Set.ncard_lt_ncard hsv ((roof_vertices_finite P).inter_of_left E)⟩))

private theorem highest_roof_vertex_last {X : Set Point} (P : FacetPresentation X)
    (hX : IsCompact X) (hXn : X.Nonempty) (base : Point)
    (hgen : Set.InjOn (roofHeight base) ((roof P).extremePoints ℝ))
    (v : Set LorentzPoint → LorentzPoint) (rank : Set LorentzPoint → ℕ)
    (hv : ∀ E ∈ medialRoofCells P, v E ∈ cellVertices P E ∧
      ∀ z ∈ cellVertices P E, roofHeight base (v E) ≤ roofHeight base z)
    (hlt : ∀ E ∈ medialRoofCells P, ∀ F ∈ medialRoofCells P,
      roofHeight base (v E) < roofHeight base (v F) → rank E < rank F) :
    ∃ p ∈ (roof P).extremePoints ℝ, ({p} : Set LorentzPoint) ∈ medialRoofCells P ∧
      ∀ E ∈ medialRoofCells P, E ≠ {p} → rank E < rank ({p} : Set LorentzPoint) := by
  have hn : (roof P).Nonempty := by
    obtain ⟨x, hx⟩ := hXn
    rw [P.global_solid] at hx
    exact ⟨(0, x), (roof_mem_iff P (0, x)).mpr ⟨le_rfl, hx⟩⟩
  obtain ⟨p, hp, hmax⟩ := Set.exists_max_image _ (roofHeight base) (roof_vertices_finite P)
    ((roof_compact P hX).extremePoints_nonempty hn)
  have hpm := roof_vertex_is_medial P hp
  have hvp : v ({p} : Set LorentzPoint) = p := (hv _ hpm).1.2
  refine ⟨p, hp, hpm, fun E hE hne => hlt E hE _ hpm ?_⟩
  rw [hvp]
  apply (hmax (v E) (hv E hE).1.1).lt_of_ne
  intro he
  have hsingle : cellVertices P E = {p} := by
    apply le_antisymm
    · intro q hq
      exact hgen hq.1 hp ((hmax q hq.1).antisymm (he ▸ (hv E hE).2 q hq))
    · apply Set.singleton_subset_iff.mpr
      exact hgen (hv E hE).1.1 hp he ▸ (hv E hE).1
  obtain ⟨q, _, _, _, _, _, _, hEq⟩ := hE
  have hh : E = convexHull ℝ (cellVertices P E) := by
    rw [hEq]
    exact roof_cell_hull_of_vertices P hX q
  rw [hsingle, convexHull_singleton] at hh
  exact hne hh

private theorem two_vertex_later_link_cone {X : Set Point} (P : FacetPresentation X)
    (base : Point) (v : Set LorentzPoint → LorentzPoint) (rank : Set LorentzPoint → ℕ)
    (hv : ∀ E ∈ medialRoofCells P, v E ∈ cellVertices P E ∧
      ∀ z ∈ cellVertices P E, roofHeight base (v E) ≤ roofHeight base z)
    (hlt : ∀ E ∈ medialRoofCells P, ∀ F ∈ medialRoofCells P,
      roofHeight base (v E) < roofHeight base (v F) → rank E < rank F)
    (heq : ∀ E ∈ medialRoofCells P, ∀ F ∈ medialRoofCells P, E ⊂ F →
      roofHeight base (v E) = roofHeight base (v F) → rank E < rank F)
    {D : Set LorentzPoint} (hD : D ∈ medialRoofCells P) {p q : LorentzPoint}
    (hDverts : cellVertices P D = {p, q}) (hpq : roofHeight base p < roofHeight base q) :
    TreeOrCone (laterLink (medialRoofCells P) rank D) := by
  have hp : p ∈ cellVertices P D := by rw [hDverts]; simp
  have hq : q ∈ cellVertices P D := by rw [hDverts]; simp
  have hvD : v D = p := by
    have hv' := (hv D hD).1
    rw [hDverts] at hv'
    rcases hv' with he | he
    · exact he
    · have he' : v D = q := he
      have hle := (hv D hD).2 p hp
      rw [he'] at hle
      exact (hpq.not_ge hle).elim
  have hqm := roof_vertex_is_medial P hq.1
  have hvq : v ({q} : Set LorentzPoint) = q := (hv _ hqm).1.2
  have hqD : ({q} : Set LorentzPoint) ⊂ D := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.singleton_subset_iff.mpr hq.2, ?_⟩
    intro he
    have hp' : p ∈ D := hp.2
    rw [← he] at hp'
    have he' : p = q := hp'
    exact hpq.ne (congrArg (roofHeight base) he')
  refine Or.inr ⟨{q}, ⟨⟨hqm, Or.inr hqD⟩, hlt D hD _ hqm ?_⟩, ?_⟩
  · simpa only [hvD, hvq] using hpq
  · intro E hE
    left
    apply Set.singleton_subset_iff.mpr
    rcases hE.1.2 with hDE | hED
    · exact hDE.le hq.2
    · have hvED : v E ∈ cellVertices P D := ⟨(hv E hE.1.1).1.1, hED.le (hv E hE.1.1).1.2⟩
      rw [hDverts] at hvED
      rcases hvED with hEvp | hEvq
      · exact (hE.2.asymm (heq E hE.1.1 D hD hED (congrArg (roofHeight base)
          ((show v E = p from hEvp).trans hvD.symm)))).elim
      · exact (show v E = q from hEvq) ▸ (hv E hE.1.1).1.2

private theorem vertex_later_link_iff {X : Set Point} (P : FacetPresentation X)
    (base : Point) (v : Set LorentzPoint → LorentzPoint) (rank : Set LorentzPoint → ℕ)
    (hgen : Set.InjOn (roofHeight base) ((roof P).extremePoints ℝ))
    (hv : ∀ E ∈ medialRoofCells P, v E ∈ cellVertices P E ∧
      ∀ z ∈ cellVertices P E, roofHeight base (v E) ≤ roofHeight base z)
    (hlt : ∀ E ∈ medialRoofCells P, ∀ F ∈ medialRoofCells P,
      roofHeight base (v E) < roofHeight base (v F) → rank E < rank F)
    (heq : ∀ E ∈ medialRoofCells P, ∀ F ∈ medialRoofCells P, E ⊂ F →
      roofHeight base (v E) = roofHeight base (v F) → rank E < rank F)
    {p : LorentzPoint} (hp : p ∈ (roof P).extremePoints ℝ) (E : Set LorentzPoint) :
    E ∈ laterLink (medialRoofCells P) rank {p} ↔
      E ∈ medialRoofCells P ∧ ({p} : Set LorentzPoint) ⊂ E ∧
        ∀ q ∈ cellVertices P E, q ≠ p → roofHeight base p < roofHeight base q := by
  have hm := roof_vertex_is_medial P hp
  have hvp : v ({p} : Set LorentzPoint) = p := (hv _ hm).1.2
  constructor
  · intro hE
    obtain ⟨⟨hE, hcmp⟩, hr⟩ := hE
    have hsub : ({p} : Set LorentzPoint) ⊂ E := by
      rcases hcmp with h | h
      · exact h
      · have he : v E = p := h.le (hv E hE).1.2
        have hpE : p ∈ E := he ▸ (hv E hE).1.2
        exact (h.ne (le_antisymm h.le (Set.singleton_subset_iff.mpr hpE))).elim
    have hle := (hv E hE).2 p ⟨hp, hsub.le (Set.mem_singleton p)⟩
    have he : roofHeight base (v E) = roofHeight base p := by
      apply hle.antisymm
      by_contra! h
      exact hr.asymm (hlt E hE _ hm (by simpa only [hvp] using h))
    refine ⟨hE, hsub, fun q hq hn => ?_⟩
    have h := (hv E hE).2 q hq
    rw [he] at h
    exact h.lt_of_ne (fun e => hn (hgen hq.1 hp e.symm))
  · rintro ⟨hE, hsub, h⟩
    have hve : v E = p := by
      by_contra hn
      exact (h (v E) (hv E hE).1 hn).not_ge
        ((hv E hE).2 p ⟨hp, hsub.le (Set.mem_singleton p)⟩)
    exact ⟨⟨hE, Or.inl hsub⟩, heq _ hm E hE hsub (by rw [hvp, hve])⟩

private theorem polygon_later_link_iff {X : Set Point} (P : FacetPresentation X)
    (base : Point) (v : Set LorentzPoint → LorentzPoint) (rank : Set LorentzPoint → ℕ)
    (hgen : Set.InjOn (roofHeight base) ((roof P).extremePoints ℝ))
    (hv : ∀ E ∈ medialRoofCells P, v E ∈ cellVertices P E ∧
      ∀ z ∈ cellVertices P E, roofHeight base (v E) ≤ roofHeight base z)
    (hlt : ∀ E ∈ medialRoofCells P, ∀ F ∈ medialRoofCells P,
      roofHeight base (v E) < roofHeight base (v F) → rank E < rank F)
    (heq : ∀ E ∈ medialRoofCells P, ∀ F ∈ medialRoofCells P, E ⊂ F →
      roofHeight base (v E) = roofHeight base (v F) → rank E < rank F)
    {D : Set LorentzPoint} (hD : D ∈ medialRoofCells P) (hd : roofDimension D = 2)
    (E : Set LorentzPoint) :
    E ∈ laterLink (medialRoofCells P) rank D ↔
      E ∈ medialRoofCells P ∧ E ⊂ D ∧ v D ∉ E := by
  constructor
  · rintro ⟨⟨hE, hDE | hED⟩, hrank⟩
    · have hdim := medial_roof_dim_strict P hD hE hDE
      rw [hd] at hdim
      exact ((medial_roof_dim_le_two P hE).not_gt hdim).elim
    · refine ⟨hE, hED, fun hp => ?_⟩
      have h₁ := (hv E hE).2 (v D) ⟨(hv D hD).1.1, hp⟩
      have h₂ := (hv D hD).2 (v E) ⟨(hv E hE).1.1, hED.le (hv E hE).1.2⟩
      exact hrank.asymm (heq E hE D hD hED (h₁.antisymm h₂))
  · rintro ⟨hE, hED, hn⟩
    have h₁ := (hv D hD).2 (v E) ⟨(hv E hE).1.1, hED.le (hv E hE).1.2⟩
    have h₂ : roofHeight base (v D) ≠ roofHeight base (v E) := by
      intro he
      exact hn (hgen (hv D hD).1.1 (hv E hE).1.1 he ▸ (hv E hE).1.2)
    exact ⟨⟨hE, Or.inr hED⟩, hlt D hD E hE (h₁.lt_of_ne h₂)⟩

private theorem roof_subface_is_medial {X : Set Point} (P : FacetPresentation X)
    {q : LorentzPoint} (hq : q ∈ roof P) {D : Set LorentzPoint}
    (hD : D ∈ medialRoofCells P) (hsub : roofCell P q ⊆ D) :
    roofCell P q ∈ medialRoofCells P := by
  obtain ⟨r, _, a, ha, b, hb, hab, rfl⟩ := hD
  have hqr := (roof_cell_mem_iff P r q).mp (hsub ⟨hq, fun _ _ h => h⟩)
  exact ⟨q, hq, a, ⟨ha.1, hqr.2.2 a ha.1 ha.2⟩,
    b, ⟨hb.1, hqr.2.2 b hb.1 hb.2⟩, hab, rfl⟩

private def roofCellLinear {X : Set Point} (P : FacetPresentation X) (q : LorentzPoint) :
    LorentzPoint →ₗ[ℝ] ℝ :=
  ∑ i ∈ (roofIndices P).filter (fun i => roofSlack P i q = 0), roofDerivativeLinear P i

private theorem roof_cell_linear_spec {X : Set Point} (P : FacetPresentation X) (q : LorentzPoint)
    {z : LorentzPoint} (hz : z ∈ roof P) :
    0 ≤ roofCellLinear P q (z - q) ∧
      (roofCellLinear P q (z - q) = 0 ↔ z ∈ roofCell P q) := by
  let J := (roofIndices P).filter (fun i => roofSlack P i q = 0)
  have he : roofCellLinear P q (z - q) = ∑ i ∈ J, roofSlack P i z := by
    rw [roofCellLinear, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    change roofDerivative P i (z - q) = roofSlack P i z
    have hr := roof_slack_ray P i q (z - q) 1
    simpa only [one_smul, show q + (z - q) = z by abel, (Finset.mem_filter.mp hi).2,
      zero_add, one_mul] using hr.symm
  have hle (i : Option (Set Point)) (hi : i ∈ J) : 0 ≤ roofSlack P i z :=
    hz i (Finset.mem_filter.mp hi).1
  rw [he]
  refine ⟨Finset.sum_nonneg hle, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hle]
  exact ⟨fun h => ⟨hz, fun i hi h0 => h i (Finset.mem_filter.mpr ⟨hi, h0⟩)⟩,
    fun h i hi => h.2 i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2⟩

private abbrev RoofObjective := (LorentzPoint →L[ℝ] ℝ) × ℝ

private def polygonObjective (p : LorentzPoint) (base : Point) (z : LorentzPoint) :
    RoofObjective →ₗ[ℝ] ℝ where
  toFun w := (w.1 (z - p) + w.2) / (roofHeight base z - roofHeight base p)
  map_add' u v := by
    change ((u.1 + v.1) (z - p) + (u.2 + v.2)) / _ = _ + _
    simp only [ContinuousLinearMap.add_apply]
    rw [← add_div]
    congr 1
    ring
  map_smul' r u := by
    change ((r • u.1) (z - p) + r * u.2) / _ = r * _
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul, ← mul_add, mul_div_assoc]

private theorem polygon_boundary_tree {X : Set Point} (P : FacetPresentation X)
    (hX : IsCompact X) (base : Point)
    (hgen : Set.InjOn (roofHeight base) ((roof P).extremePoints ℝ))
    {D : Set LorentzPoint} (hD : D ∈ medialRoofCells P) (hd : roofDimension D = 2)
    {p : LorentzPoint} (hp : p ∈ cellVertices P D)
    (hmin : ∀ z ∈ cellVertices P D, roofHeight base p ≤ roofHeight base z) :
    (comparability {E ∈ medialRoofCells P | E ⊂ D ∧ p ∉ E}).IsTree := by
  let I := {z : LorentzPoint | z ∈ cellVertices P D ∧ z ≠ p}
  have hI : (I : Set LorentzPoint).Finite := (roof_vertices_finite P).subset
    (show I ⊆ (roof P).extremePoints ℝ from fun _ h => h.1.1)
  letI : Fintype I := hI.fintype
  have hn : Nonempty I := by
    by_contra hn
    have hs : cellVertices P D = {p} := by
      apply Set.eq_singleton_iff_unique_mem.mpr
      exact ⟨hp, fun z hz => by_contra fun h => hn ⟨⟨z, hz, h⟩⟩⟩
    have he : D = {p} := by rw [medial_roof_hull P hX hD, hs, convexHull_singleton]
    have hz : (affineSpan ℝ D).direction = ⊥ := by
      have hh : affineSpan ℝ D ≤ AffineSubspace.mk' p ⊥ := by
        rw [he, affineSpan_le]
        exact Set.singleton_subset_iff.mpr (AffineSubspace.mem_mk'.mpr (by simp))
      have hh' := AffineSubspace.direction_le hh
      rw [AffineSubspace.direction_mk'] at hh'
      exact le_bot_iff.mp hh'
    change Module.finrank ℝ (affineSpan ℝ D).direction = 2 at hd
    rw [hz] at hd
    simp at hd
  letI : Nonempty I := hn
  let U : Set RoofObjective := {w | 0 < w.2}
  let f (i : I) := polygonObjective p base i
  have hgap (i : I) : 0 < roofHeight base i - roofHeight base p :=
    sub_pos.mpr ((hmin i i.prop.1).lt_of_ne (fun h => i.prop.2 (hgen i.prop.1.1 hp.1 h.symm)))
  have hU : Convex ℝ U := by
    intro u hu v hv a b ha hb hab
    change 0 < a * u.2 + b * v.2
    have hu' : 0 < u.2 := hu
    have hv' : 0 < v.2 := hv
    rcases ha.eq_or_lt with he | ha
    · rw [← he, zero_mul, zero_add]
      exact mul_pos (by linarith) hv'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha hu') (mul_nonneg hb hv'.le)
  let C := {E ∈ medialRoofCells P | E ⊂ D ∧ p ∉ E}
  let B := minimumCells U (fun i => f i)
  let points (E : Set LorentzPoint) : Set I := {i | i.val ∈ E}
  have hto (E : Set LorentzPoint) (hE : E ∈ C) : points E ∈ B := by
    obtain ⟨q, hq, _, _, _, _, _, hEq⟩ := hE.1
    have hqE : q ∈ E := hEq.symm ▸ (show q ∈ roofCell P q from ⟨hq, fun _ _ h => h⟩)
    let k := (roofCellLinear P q).toContinuousLinearMap
    let w : RoofObjective := (k, k p - k q)
    have hwp := roof_cell_linear_spec P q hp.1.1
    have hw : w ∈ U := by
      change 0 < roofCellLinear P q p - roofCellLinear P q q
      rw [← map_sub]
      exact hwp.1.lt_of_ne (fun he => hE.2.2 (hEq.symm ▸ (hwp.2.mp he.symm)))
    have hval (i : I) : f i w = roofCellLinear P q (i.val - q) /
        (roofHeight base i - roofHeight base p) := by
      change (roofCellLinear P q (i.val - p) + (roofCellLinear P q p - roofCellLinear P q q)) / _ = _
      rw [map_sub, map_sub]
      congr 1
      ring
    have hnon (i : I) : 0 ≤ f i w := by
      rw [hval]
      exact div_nonneg (roof_cell_linear_spec P q i.prop.1.1.1).1 (hgap i).le
    have heq (i : I) : f i w = 0 ↔ i ∈ points E := by
      rw [hval, div_eq_zero_iff]
      change roofCellLinear P q (i.val - q) = 0 ∨ _ ↔ i.val ∈ E
      rw [or_iff_left (ne_of_gt (hgap i)), hEq]
      exact (roof_cell_linear_spec P q i.prop.1.1.1).2
    obtain ⟨i, hi, _⟩ := medial_roof_vertex_min P hX base hE.1
    let j : I := ⟨i, ⟨hi.1, hE.2.1.le hi.2⟩, fun he => hE.2.2 (he ▸ hi.2)⟩
    have hz : f j w = 0 := (heq j).mpr hi.2
    refine ⟨w, hw, ?_⟩
    ext i
    constructor
    · intro hi l
      change f i w ≤ f l w
      rw [(heq i).mpr hi]
      exact hnon l
    · intro hi
      have hle : f i w ≤ f j w := hi j
      rw [hz] at hle
      exact (heq i).mp (hle.antisymm (hnon i))
  have hfrom (S : Set I) (hS : S ∈ B) : ∃ E ∈ C, points E = S := by
    obtain ⟨w, hw, he⟩ := hS
    obtain ⟨i, hi⟩ := minimum_set_nonempty (fun j => f j) w
    let k := w.1.toLinearMap - f i w • roofHeightLinear base
    let b := k p - w.2
    let E : Set LorentzPoint := {z ∈ D | k z = b}
    have hg (j : I) : k j - b = (roofHeight base j - roofHeight base p) * (f j w - f i w) := by
      change (w.1 j - f i w * roofHeight base j) -
        (w.1 p - f i w * roofHeight base p - w.2) = _
      have he' : (roofHeight base j - roofHeight base p) * f j w = w.1 (j.val - p) + w.2 := by
        change _ * ((w.1 (j.val - p) + w.2) / _) = _
        field_simp [(hgap j).ne']
      rw [map_sub] at he'
      rw [mul_sub, he']
      ring
    have hwp : 0 < w.2 := hw
    have hlow : ∀ z ∈ D, b ≤ k z := by
      rw [medial_roof_hull P hX hD]
      apply convexHull_min _ (convex_halfSpace_ge (f := k) ⟨k.map_add, fun r x => k.map_smul r x⟩ _)
      intro z hz
      change b ≤ k z
      by_cases hzp : z = p
      · subst z
        dsimp [b]
        linarith
      let j : I := ⟨z, hz, hzp⟩
      exact sub_nonneg.mp ((hg j).trans_ge (mul_nonneg (hgap j).le (sub_nonneg.mpr (hi j))))
    have hE : E.Nonempty := ⟨i, i.prop.1.2, sub_eq_zero.mp (by rw [hg, sub_self, mul_zero])⟩
    have hnp : p ∉ E := fun hz => by
      have hp' : k p = k p - w.2 := hz.2
      linarith
    have hD' := hD
    obtain ⟨q, hq, _, _, _, _, _, hDq⟩ := hD'
    have hDconv : Convex ℝ D := hDq.symm ▸
      tight_cell_convex (roofIndices P) (roofSlack P) (roof_slack_affine P) q
    have hDext : IsExtreme ℝ (roof P) D := hDq.symm ▸
      tight_cell_extreme (roofIndices P) (roofSlack P) (roof_slack_affine P) q
    have hEconv : Convex ℝ E := by
      intro x hx y hy a c ha hc hac
      refine ⟨hDconv hx.1 hy.1 ha hc hac, ?_⟩
      rw [map_add, map_smul, map_smul, hx.2, hy.2]
      change a * b + c * b = b
      rw [← add_mul, hac, one_mul]
    have hEext : IsExtreme ℝ (roof P) E := by
      refine ⟨fun _ hx => hDext.1 hx.1, ?_⟩
      intro x hx y hy z hz hseg
      have hxD := hDext.2 hx hy hz.1 hseg
      have hyD := hDext.2 hy hx hz.1 (openSegment_symm ℝ x y ▸ hseg)
      obtain ⟨a, c, ha, hc, hac, rfl⟩ := hseg
      refine ⟨hxD, le_antisymm ?_ (hlow x hxD)⟩
      have he' := hz.2
      rw [map_add, map_smul, map_smul] at he'
      change a * k x + c * k y = b at he'
      by_contra! hn'
      have h₁ := mul_lt_mul_of_pos_left hn' ha
      have h₂ := mul_le_mul_of_nonneg_left (hlow y hyD) hc.le
      nlinarith [congrArg (fun t : ℝ => t * b) hac]
    obtain ⟨r, hr, hrE⟩ := exists_point_generating_face (roofIndices P) (roofSlack P)
      (roof_slack_affine P) (roof_slack_continuous P) hEext hEconv hE
    have hED : E ⊂ D := Set.ssubset_iff_subset_ne.mpr
      ⟨fun _ h => h.1, fun he => hnp (he.symm ▸ hp.2)⟩
    have hEm : E ∈ medialRoofCells P := by
      rw [hrE]
      apply roof_subface_is_medial P (hEext.1 hr) hD
      rw [← show E = roofCell P r from hrE]
      exact hED.le
    refine ⟨E, ⟨hEm, hED, hnp⟩, ?_⟩
    rw [he]
    ext j
    constructor
    · intro hj l
      have hj' : k j = b := hj.2
      have hz : (roofHeight base j - roofHeight base p) * (f j w - f i w) = 0 := by
        rw [← hg j, hj', sub_self]
      change f j w ≤ f l w
      rw [sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (hgap j).ne')]
      exact hi l
    · intro hj
      have he' : f j w = f i w := (hj i).antisymm (hi j)
      exact ⟨j.prop.1.2, sub_eq_zero.mp (by rw [hg, he', sub_self, mul_zero])⟩
  have hle {E F : Set LorentzPoint} (hE : E ∈ C) (hF : F ∈ C) :
      points E ⊆ points F ↔ E ⊆ F := by
    refine ⟨fun h => ?_, fun h i hi => h hi⟩
    rw [medial_roof_hull P hX hE.1, medial_roof_hull P hX hF.1]
    apply convexHull_mono
    intro z hz
    let i : I := ⟨z, ⟨hz.1, hE.2.1.le hz.2⟩, fun he => hE.2.2 (he ▸ hz.2)⟩
    exact ⟨hz.1, h (show i ∈ points E from hz.2)⟩
  let g (E : C) : B := ⟨points E, hto E E.prop⟩
  have hmono (E F : C) : g E ≤ g F ↔ E ≤ F := hle E.prop F.prop
  let iso : C ≃o B :=
    ⟨Equiv.ofBijective g ⟨fun E F he => le_antisymm ((hmono E F).mp he.le) ((hmono F E).mp he.ge),
        fun S => by
          obtain ⟨E, hE, he⟩ := hfrom S S.prop
          exact ⟨⟨E, hE⟩, Subtype.ext he⟩⟩, fun {E F} => hmono E F⟩
  have h1 (j : I) : {j} ∈ B := by
    have hj : ({j.val} : Set LorentzPoint) ∈ C := by
      refine ⟨roof_vertex_is_medial P j.prop.1.1, ?_, fun he => j.prop.2 (Set.mem_singleton_iff.mp he).symm⟩
      refine Set.ssubset_iff_subset_ne.mpr ⟨Set.singleton_subset_iff.mpr j.prop.1.2, ?_⟩
      exact fun he => j.prop.2 (Set.mem_singleton_iff.mp (he.symm ▸ hp.2)).symm
    have he : points {j.val} = {j} := by
      ext i
      exact ⟨fun hi => Subtype.ext (Set.mem_singleton_iff.mp hi), fun hi => congrArg Subtype.val hi⟩
    exact he ▸ hto _ hj
  have h2 : ∀ S ∈ B, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → S = {i, j} := by
    intro S hS i hi j hj hij
    obtain ⟨E, hE, rfl⟩ := hfrom S hS
    have hdim := medial_roof_dim_strict P hE.1 hD hE.2.1
    have hsmall : roofDimension E ≤ 1 := by omega
    rcases medial_roof_small_cell P hX base hgen hE.1 hsmall with ⟨z, _, he⟩ | ⟨z, t, he, _⟩
    · have hi' : i.val = z := Set.mem_singleton_iff.mp (he ▸ (show i.val ∈ E from hi))
      have hj' : j.val = z := Set.mem_singleton_iff.mp (he ▸ (show j.val ∈ E from hj))
      exact (hij (Subtype.ext (hi'.trans hj'.symm))).elim
    · have hset (k : I) : k ∈ points E ↔ k.val ∈ ({z, t} : Set LorentzPoint) := by
        rw [← he]
        exact ⟨fun hk => ⟨k.prop.1.1, hk⟩, fun hk => hk.2⟩
      apply le_antisymm _ (fun k hk => by rcases hk with (rfl | rfl); exacts [hi, hj])
      intro k hk
      rcases (hset k).mp hk with h₁ | h₁ <;>
        rcases (hset i).mp hi with h₂ | h₂ <;>
        rcases (hset j).mp hj with h₃ | h₃
      all_goals first
        | exact Or.inl (Subtype.ext (h₁.trans h₂.symm))
        | exact Or.inr (Subtype.ext (h₁.trans h₃.symm))
        | exact (hij (Subtype.ext (h₂.trans h₃.symm))).elim
  let gi : SimpleGraph.Iso (comparability C) (comparability B) :=
    ⟨iso.toEquiv, by intros; exact or_congr iso.lt_iff_lt iso.lt_iff_lt⟩
  exact gi.isTree_iff.mpr (minimum_cells_tree U f hU
    (fun i => (f i).continuous_of_finiteDimensional) h1 h2)

private theorem roof_active_strict {X : Set Point} (P : FacetPresentation X)
    {p : LorentzPoint} (hp : p ∈ roof P) (ht : 0 < p.1)
    {a : Set Point} (ha : a ∈ roofActive P p) :
    p.2 ∈ strictStratum P (roofActive P p) a := by
  have hp' := (roof_mem_iff P p).mp hp
  have hax : P.value a p.2 = p.1 := ha.2
  refine ⟨?_, hax.symm ▸ ht, ?_, ?_⟩
  · rw [P.global_solid]
    exact fun F hF => hp'.1.trans (hp'.2 F hF)
  · intro F hF
    exact (show P.value F p.2 = p.1 from hF.2).trans hax.symm
  · intro F hF hne
    rw [hax]
    exact (hp'.2 F hF).lt_of_ne (fun h => hne ⟨hF, h.symm⟩)

private theorem positive_roof_cell_projection {X : Set Point} (P : FacetPresentation X)
    {p : LorentzPoint} (ht : 0 < p.1) {a : Set Point} (ha : a ∈ roofActive P p) :
    Prod.snd '' roofCell P p = weakStratum P (roofActive P p) a := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' := (roof_cell_mem_iff P p z).mp hz
    have hq := (roof_mem_iff P z).mp hz'.1
    have he := hz'.2.2 a ha.1 ha.2
    refine ⟨?_, he.symm ▸ hq.1, ?_, ?_⟩
    · rw [P.global_solid]
      exact fun F hF => hq.1.trans (hq.2 F hF)
    · exact fun F hF => (hz'.2.2 F hF.1 hF.2).trans he.symm
    · intro F hF _
      rw [he]
      exact hq.2 F hF
  · intro hx
    let z : LorentzPoint := (P.value a x, x)
    refine ⟨z, (roof_cell_mem_iff P p z).mpr ⟨?_, ?_, ?_⟩, rfl⟩
    · apply (roof_mem_iff P z).mpr
      refine ⟨hx.2.1, ?_⟩
      intro F hF
      by_cases hA : F ∈ roofActive P p
      · exact (hx.2.2.1 F hA).ge
      · exact hx.2.2.2 F hF hA
    · exact fun h => (ht.ne' h).elim
    · exact fun F hF hEq => hx.2.2.1 F ⟨hF, hEq⟩

private theorem zero_roof_cell_projection {X : Set Point} (P : FacetPresentation X)
    {p : LorentzPoint} (ht : p.1 = 0) :
    Prod.snd '' roofCell P p = tightCell P.facets P.value p.2 := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hz', hzero, hEq⟩ := (roof_cell_mem_iff P p z).mp hz
    have hq := (roof_mem_iff P z).mp hz'
    refine ⟨fun F hF => hq.1.trans (hq.2 F hF), ?_⟩
    intro F hF hFz
    exact (hEq F hF (hFz.trans ht.symm)).trans (hzero ht)
  · intro hx
    let z : LorentzPoint := (0, x)
    refine ⟨z, ?_, rfl⟩
    apply (roof_cell_mem_iff P p z).mpr
    exact ⟨(roof_mem_iff P z).mpr ⟨le_rfl, hx.1⟩, fun _ => rfl,
      fun F hF hEq => hx.2 F hF (hEq.trans ht)⟩

private theorem medial_roof_projection {X : Set Point} (P : FacetPresentation X)
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hint : (interior X).Nonempty) :
    (fun D : Set LorentzPoint => Prod.snd '' D) '' medialRoofCells P = medialCells X := by
  rw [medial_cells_affine P hclosed hconv]
  ext F
  constructor
  · rintro ⟨D, ⟨p, hp, a, ha, b, hb, hab, rfl⟩, rfl⟩
    change Prod.snd '' roofCell P p ∈ _
    have hp' := (roof_mem_iff P p).mp hp
    rcases eq_or_lt_of_le hp'.1 with ht | ht
    · rw [zero_roof_cell_projection P ht.symm]
      have hpX : p.2 ∈ X := by
        rw [P.global_solid]
        exact fun G hG => hp'.1.trans (hp'.2 G hG)
      have ha' : P.value a p.2 = 0 := ha.2.trans ht.symm
      have hb' : P.value b p.2 = 0 := hb.2.trans ht.symm
      exact Or.inl ⟨base_tight_cell_face P hint hpX ha.1 ha',
        base_tight_cell_dimension P hint hpX ha.1 hb.1 hab ha' hb'⟩
    · exact Or.inr ⟨roofActive P p, a, b, fun _ h => h.1, ha, hb, hab,
        ⟨p.2, roof_active_strict P hp ht ha⟩, positive_roof_cell_projection P ht ha⟩
  · rintro (⟨hF, hdim⟩ | ⟨A, a, b, hA, ha, hb, hab, ⟨x, hx⟩, hF⟩)
    · obtain ⟨p, hp, a, ha, b, hb, hab, hpa, hpb, hEq⟩ := base_face_generated P hconv hF hdim
      have hp' : p ∈ affineFeasible P.facets P.value := by rw [P.global_solid] at hp; exact hp
      let z : LorentzPoint := (0, p)
      exact ⟨roofCell P z, ⟨z, (roof_mem_iff P z).mpr ⟨le_rfl, hp'⟩, a, ⟨ha, hpa⟩,
        b, ⟨hb, hpb⟩, hab, rfl⟩, (zero_roof_cell_projection P rfl).trans hEq.symm⟩
    · let z : LorentzPoint := (P.value a x, x)
      have hz : z ∈ roof P := by
        apply (roof_mem_iff P z).mpr
        refine ⟨hx.2.1.le, ?_⟩
        intro G hG
        by_cases hGA : G ∈ A
        · exact (hx.2.2.1 G hGA).ge
        · exact (hx.2.2.2 G hG hGA).le
      have hAz : roofActive P z = A := by
        ext G
        constructor
        · intro h
          by_contra hne
          exact (hx.2.2.2 G h.1 hne).ne h.2.symm
        · exact fun h => ⟨hA h, hx.2.2.1 G h⟩
      have ha' : a ∈ roofActive P z := hAz.symm ▸ ha
      refine ⟨roofCell P z, ⟨z, hz, a, ha', b, hAz.symm ▸ hb, hab, rfl⟩, ?_⟩
      have hproj := positive_roof_cell_projection P (p := z) hx.2.1 ha'
      rw [hAz] at hproj
      exact hproj.trans hF.symm

private theorem medial_roof_projection_order {X : Set Point} (P : FacetPresentation X)
    {D E : Set LorentzPoint} (hD : D ∈ medialRoofCells P) (hE : E ∈ medialRoofCells P) :
    Prod.snd '' D ⊆ Prod.snd '' E ↔ D ⊆ E := by
  refine ⟨?_, Set.image_mono⟩
  rintro h ⟨t, x⟩ hz
  obtain ⟨⟨u, y⟩, hy, he⟩ := h ⟨(t, x), hz, rfl⟩
  change y = x at he
  subst y
  obtain ⟨p, _, a, ha, _, _, _, rfl⟩ := hD
  obtain ⟨q, _, b, hb, _, _, _, rfl⟩ := hE
  have hz' := (roof_cell_mem_iff P p (t, x)).mp hz
  have hy' := (roof_cell_mem_iff P q (u, x)).mp hy
  have hta : P.value a x = t := hz'.2.2 a ha.1 ha.2
  have hub : P.value b x = u := hy'.2.2 b hb.1 hb.2
  have htu : t ≤ u := hub ▸ ((roof_mem_iff P (t, x)).mp hz'.1).2 b hb.1
  have hut : u ≤ t := hta ▸ ((roof_mem_iff P (u, x)).mp hy'.1).2 a ha.1
  exact (htu.antisymm hut).symm ▸ hy

private def medial_roof_order_iso {X : Set Point} (P : FacetPresentation X)
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hint : (interior X).Nonempty) :
    medialRoofCells P ≃o medialCells X := by
  let f : medialRoofCells P → medialCells X := fun D =>
    ⟨Prod.snd '' D.val, medial_roof_projection P hclosed hconv hint ▸
      (show Prod.snd '' D.val ∈
          (fun E : Set LorentzPoint => Prod.snd '' E) '' medialRoofCells P from ⟨D, D.prop, rfl⟩)⟩
  have hle (D E : medialRoofCells P) : f D ≤ f E ↔ D ≤ E :=
    medial_roof_projection_order P D.prop E.prop
  have hi : Function.Injective f := by
    intro D E he
    exact le_antisymm ((hle D E).mp he.le) ((hle E D).mp he.symm.le)
  have hs : Function.Surjective f := by
    intro F
    have hF : F.val ∈ (fun D : Set LorentzPoint => Prod.snd '' D) '' medialRoofCells P :=
      (medial_roof_projection P hclosed hconv hint).symm ▸ F.prop
    obtain ⟨D, hD, he⟩ := hF
    exact ⟨⟨D, hD⟩, Subtype.ext he⟩
  exact ⟨Equiv.ofBijective f ⟨hi, hs⟩, fun {D E} => hle D E⟩

private theorem medial_cells_finite (V : Finset Point) :
    (medialCells (convexHull ℝ (↑V : Set Point))).Finite := by
  let X := convexHull ℝ (↑V : Set Point)
  let faces : Set (Set Point) := {F | IsFace X F}
  have hfinite : faces.Finite := exposed_faces_finite V
  let centers (A : Set (Set Point)) : Set Point :=
    {x | ∃ r, IsMedialBall X x r ∧ tangentFacets X x r = A}
  rw [medialCells]
  apply Set.Finite.union
  · exact hfinite.subset (fun _ h => h.1)
  · apply (hfinite.finite_subsets.image (fun A => closure (centers A))).subset
    rintro F ⟨hF, A, hA⟩
    refine ⟨A, ?_, hA.symm⟩
    have hc : (centers A).Nonempty := by
      by_contra! h
      have hA' : F = closure (centers A) := hA
      rw [hA', h, closure_empty] at hF
      exact Set.not_nonempty_empty hF
    obtain ⟨x, r, hmedial, he⟩ := hc
    rw [← he]
    exact fun _ h => h.1

private def roofSection {X : Set Point} (P : FacetPresentation X)
    (p : LorentzPoint) (base : Point) (D : Set LorentzPoint) : Set LorentzPoint :=
  {d | roofHeight base d = 1 ∧ d ∈ roofTangentCone P p ∧
    d ∈ (affineSpan ℝ D).direction}

private theorem roof_section_ray {X : Set Point} (P : FacetPresentation X)
    {p : LorentzPoint} (base : Point) {D : Set LorentzPoint}
    (hD : D ∈ medialRoofCells P) (hp : p ∈ D) {d : LorentzPoint}
    (hd : d ∈ roofSection P p base D) :
    ∃ r : ℝ, 0 < r ∧ p + r • d ∈ D := by
  obtain ⟨z, hz, _, _, _, _, _, rfl⟩ := hD
  obtain ⟨r, hr, hw, hm⟩ := roof_tangent_ray P hp.1 hd.2.1
  refine ⟨r, hr, hw, fun i hi hzi => (hm i hi).mpr ⟨hp.2 i hi hzi, ?_⟩⟩
  exact (roof_direction_mem_iff P z d).mp ((roof_cell_direction P hz) ▸ hd.2.2) i hi hzi

private theorem roof_section_normalize {X : Set Point} (P : FacetPresentation X)
    {p q : LorentzPoint} (base : Point) {D : Set LorentzPoint}
    (hD : D ∈ medialRoofCells P) (hp : p ∈ D) (hq : q ∈ D)
    (hh : roofHeight base p < roofHeight base q) :
    (roofHeight base q - roofHeight base p)⁻¹ • (q - p) ∈ roofSection P p base D := by
  let r := roofHeight base q - roofHeight base p
  have hr : 0 < r := sub_pos.mpr hh
  have hqroof : q ∈ roof P := by
    obtain ⟨z, _, _, _, _, _, _, rfl⟩ := hD
    exact hq.1
  refine ⟨?_, ?_, (affineSpan ℝ D).direction.smul_mem _ ?_⟩
  · change roofHeightLinear base (r⁻¹ • (q - p)) = 1
    rw [map_smul, map_sub]
    exact inv_mul_cancel₀ hr.ne'
  · intro i hi
    change 0 ≤ roofDerivativeLinear P i (r⁻¹ • (q - p))
    rw [map_smul]
    exact mul_nonneg (inv_nonneg.mpr hr.le) (roof_difference_tangent P hqroof i hi)
  · exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ D hq)
      (subset_affineSpan ℝ D hp)

private theorem roof_section_bounded {X : Set Point} (P : FacetPresentation X)
    (hX : IsCompact X) (base : Point) {p : LorentzPoint} {D : Set LorentzPoint}
    (hD : D ∈ medialRoofCells P) (hp : p ∈ D)
    (hmin : ∀ q ∈ cellVertices P D, q ≠ p → roofHeight base p < roofHeight base q) :
    ∃ C : ℝ, ∀ d ∈ roofSection P p base D, ‖d‖ ≤ C := by
  let S := (cellVertices P D) \ {p}
  let f (q : LorentzPoint) := ‖q - p‖ / (roofHeight base q - roofHeight base p)
  have hSf : (f '' S).Finite := ((roof_vertices_finite P).inter_of_left D).diff.image f
  obtain ⟨C, hC⟩ := hSf.bddAbove
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  let U : Set LorentzPoint := {q | ‖q - p‖ ≤ B * (roofHeight base q - roofHeight base p)}
  have hU : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    have hxp : a • x + b • y - p = a • (x - p) + b • (y - p) := by
      have hp' : a • p + b • p = p := by rw [← add_smul, hab, one_smul]
      calc
        _ = a • x + b • y - (a • p + b • p) := by rw [hp']
        _ = _ := by rw [smul_sub, smul_sub]; abel
    have hH : roofHeight base (a • x + b • y) - roofHeight base p =
        a * (roofHeight base x - roofHeight base p) +
          b * (roofHeight base y - roofHeight base p) := by
      change roofHeightLinear base (a • x + b • y) - roofHeight base p = _
      rw [map_add, map_smul, map_smul]
      change a * roofHeight base x + b * roofHeight base y - roofHeight base p = _
      linear_combination roofHeight base p * hab
    change ‖a • x + b • y - p‖ ≤ _
    rw [hxp, hH]
    calc
      _ ≤ ‖a • (x - p)‖ + ‖b • (y - p)‖ := norm_add_le _ _
      _ = a * ‖x - p‖ + b * ‖y - p‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ _ := by
        change ‖x - p‖ ≤ _ at hx
        change ‖y - p‖ ≤ _ at hy
        linarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  have hsub : cellVertices P D ⊆ U := by
    intro q hq
    by_cases he : q = p
    · subst q
      simp [U]
    have hh := sub_pos.mpr (hmin q hq he)
    have hqf : f q ≤ B := (hC ⟨q, ⟨hq, he⟩, rfl⟩).trans (le_max_left _ _)
    exact (div_le_iff₀ hh).mp hqf
  have hDU : D ⊆ U := by rw [medial_roof_hull P hX hD]; exact convexHull_min hsub hU
  refine ⟨B, fun d hd => ?_⟩
  obtain ⟨r, hr, hrd⟩ := roof_section_ray P base hD hp hd
  have h := hDU hrd
  change ‖p + r • d - p‖ ≤ B * (roofHeight base (p + r • d) - roofHeight base p) at h
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, roof_height_ray,
    hd.1, mul_one, add_sub_cancel_left, mul_comm B r] at h
  exact le_of_mul_le_mul_left h hr

private theorem roof_section_add_ray {X : Set Point} (P : FacetPresentation X)
    (p : LorentzPoint) (base : Point) (D : Set LorentzPoint)
    {d v : LorentzPoint} (hd : d ∈ roofSection P p base D)
    (hv0 : roofHeight base v = 0) (hvt : v ∈ roofTangentCone P p)
    (hvD : v ∈ (affineSpan ℝ D).direction) {r : ℝ} (hr : 0 ≤ r) :
    d + r • v ∈ roofSection P p base D := by
  refine ⟨?_, ?_, Submodule.add_mem _ hd.2.2 (Submodule.smul_mem _ r hvD)⟩
  · rw [roof_height_ray, hd.1, hv0, mul_zero, add_zero]
  · intro i hi
    change 0 ≤ roofDerivativeLinear P i (d + r • v)
    rw [map_add, map_smul]
    exact add_nonneg (hd.2.1 i hi) (mul_nonneg hr (hvt i hi))

private theorem roof_section_recession_zero {X : Set Point} (P : FacetPresentation X)
    (p : LorentzPoint) (base : Point) (D : Set LorentzPoint)
    (hn : (roofSection P p base D).Nonempty)
    (hb : ∃ C : ℝ, ∀ d ∈ roofSection P p base D, ‖d‖ ≤ C)
    {v : LorentzPoint} (hv0 : roofHeight base v = 0) (hvt : v ∈ roofTangentCone P p)
    (hvD : v ∈ (affineSpan ℝ D).direction) : v = 0 := by
  by_contra hv
  obtain ⟨d, hd⟩ := hn
  obtain ⟨C, hC⟩ := hb
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hCd := hC d hd
  let r := (C + ‖d‖ + 1) / ‖v‖
  have hr : 0 ≤ r := div_nonneg (by linarith [norm_nonneg d]) hvn.le
  have h := hC _ (roof_section_add_ray P p base D hd hv0 hvt hvD hr)
  have he : ‖r • v‖ = C + ‖d‖ + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
    exact div_mul_cancel₀ _ hvn.ne'
  have ht := norm_add_le (d + r • v) (-d)
  rw [show d + r • v + -d = r • v by abel, norm_neg, he] at ht
  linarith

private theorem roof_section_ascending {X : Set Point} (P : FacetPresentation X)
    (base : Point)
    {p : LorentzPoint} {D : Set LorentzPoint} (hD : D ∈ medialRoofCells P)
    (hp : p ∈ cellVertices P D) (hn : (roofSection P p base D).Nonempty)
    (hb : ∃ C : ℝ, ∀ d ∈ roofSection P p base D, ‖d‖ ≤ C) :
    ∀ q ∈ cellVertices P D, q ≠ p → roofHeight base p < roofHeight base q := by
  intro q hq hqp
  by_contra! hle
  have hlt : roofHeight base q < roofHeight base p := by
    refine hle.lt_of_ne (fun he => hqp (sub_eq_zero.mp ?_))
    apply roof_section_recession_zero P p base D hn hb
    · change roofHeightLinear base (q - p) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr he
    · exact roof_difference_tangent P (extremePoints_subset hq.1)
    · exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ D hq.2)
        (subset_affineSpan ℝ D hp.2)
  obtain ⟨d, hd⟩ := hn
  obtain ⟨r, hr, hs⟩ := roof_section_ray P base hD hp.2 hd
  let s := p + r • d
  have hhigh : roofHeight base p < roofHeight base s := by
    dsimp [s]
    rw [roof_height_ray, hd.1, mul_one]
    linarith
  let a := roofHeight base s - roofHeight base p
  let b := roofHeight base p - roofHeight base q
  have ha : 0 < a := sub_pos.mpr hhigh
  have hb' : 0 < b := sub_pos.mpr hlt
  let v := a • (q - p) + b • (s - p)
  have hv0 : roofHeight base v = 0 := by
    change roofHeightLinear base (a • (q - p) + b • (s - p)) = 0
    rw [map_add, map_smul, map_smul, map_sub, map_sub]
    change a * (roofHeight base q - roofHeight base p) +
      b * (roofHeight base s - roofHeight base p) = 0
    dsimp [a, b]
    ring
  have hsroof : s ∈ roof P := by
    obtain ⟨z, _, _, _, _, _, _, rfl⟩ := hD
    exact hs.1
  have hvt : v ∈ roofTangentCone P p := by
    intro i hi
    change 0 ≤ roofDerivativeLinear P i (a • (q - p) + b • (s - p))
    rw [map_add, map_smul, map_smul]
    exact add_nonneg (mul_nonneg ha.le (roof_difference_tangent P (extremePoints_subset hq.1) i hi))
      (mul_nonneg hb'.le (roof_difference_tangent P hsroof i hi))
  have hvD : v ∈ (affineSpan ℝ D).direction := by
    have hdiff {z : LorentzPoint} (hz : z ∈ D) : z - p ∈ (affineSpan ℝ D).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ D hz) (subset_affineSpan ℝ D hp.2)
    exact Submodule.add_mem _ (Submodule.smul_mem _ a (hdiff hq.2)) (Submodule.smul_mem _ b (hdiff hs))
  have hv := roof_section_recession_zero P p base D ⟨d, hd⟩ hb hv0 hvt hvD
  have he : a • q + b • s = (a + b) • p := by
    change a • (q - p) + b • (s - p) = 0 at hv
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul] at hv
    exact sub_eq_zero.mp hv
  have hab : 0 < a + b := add_pos ha hb'
  have hcomb : p ∈ openSegment ℝ q s := by
    refine ⟨(a + b)⁻¹ * a, (a + b)⁻¹ * b, mul_pos (inv_pos.mpr hab) ha,
      mul_pos (inv_pos.mpr hab) hb', ?_, ?_⟩
    · rw [← mul_add, inv_mul_cancel₀ hab.ne']
    · rw [mul_smul, mul_smul, ← smul_add, he, smul_smul, inv_mul_cancel₀ hab.ne', one_smul]
  exact hqp ((mem_extremePoints_iff_left.mp hp.1).2 q (extremePoints_subset hq.1) s hsroof hcomb)

private theorem roof_vertex_active_pair {X : Set Point} (P : FacetPresentation X)
    {p : LorentzPoint} (hp : p ∈ (roof P).extremePoints ℝ) :
    ∃ F ∈ roofActive P p, ∃ G ∈ roofActive P p, F ≠ G := by
  obtain ⟨z, _, F, hF, G, hG, hne, he⟩ := roof_vertex_is_medial P hp
  have hpz : p ∈ roofCell P z := he ▸ Set.mem_singleton p
  have h := (roof_cell_mem_iff P z p).mp hpz
  exact ⟨F, ⟨hF.1, h.2.2 F hF.1 hF.2⟩, G, ⟨hG.1, h.2.2 G hG.1 hG.2⟩, hne⟩

private theorem roof_section_bounded_active_pair {X : Set Point} (P : FacetPresentation X)
    {p z : LorentzPoint} (hp : p ∈ (roof P).extremePoints ℝ) (hz : z ∈ roof P)
    (hpz : p ∈ roofCell P z) (base : Point) (hbase : ‖base‖ < 1)
    (hbottom : p.1 ≠ 0 ∨ base = 0)
    (hn : (roofSection P p base (roofCell P z)).Nonempty)
    (hb : ∃ C : ℝ, ∀ d ∈ roofSection P p base (roofCell P z), ‖d‖ ≤ C) :
    ∃ F ∈ roofActive P z, ∃ G ∈ roofActive P z, F ≠ G := by
  by_contra! hsingle
  obtain ⟨d, hd⟩ := hn
  have hpz' := (roof_cell_mem_iff P z p).mp hpz
  have hA : roofActive P z ⊆ roofActive P p :=
    fun _ hF => ⟨hF.1, hpz'.2.2 _ hF.1 hF.2⟩
  obtain ⟨F₀, hF₀, G₀, hG₀, hne₀⟩ := roof_vertex_active_pair P hp
  have hnorm : (1 + inner ℝ base d.2, d.2) = d := by
    apply Prod.ext
    · change 1 + inner ℝ base d.2 = d.1
      have h := hd.1
      change d.1 - inner ℝ base d.2 = 1 at h
      linarith
    · rfl
  have hslice : d.2 ∈ ascendingSlice P p base :=
    (roof_ascending_slice_iff P p base d.2).mp (hnorm.symm ▸ hd.2.1)
  have hview (F : Set Point) (hF : F ∈ roofActive P p) :
      0 < inner ℝ d.2 (P.slope F - base) := by
    rw [real_inner_comm]
    exact zero_lt_one.trans_le (hslice.2 F hF)
  have hu : ∃ u : Point, u ≠ 0 ∧
      (∀ F ∈ roofActive P p, 0 ≤ inner ℝ (P.slope F - base) u) ∧
      ∀ F ∈ roofActive P z, inner ℝ (P.slope F - base) u = 0 := by
    by_cases hAne : (roofActive P z).Nonempty
    · obtain ⟨F, hF⟩ := hAne
      have hf0 := (roof_direction_mem_iff P z d).mp
        ((roof_cell_direction P hz) ▸ hd.2.2) (some F)
        (by simpa [roofIndices] using hF.1) (sub_eq_zero.mpr hF.2)
      change inner ℝ (P.slope F) d.2 - d.1 = 0 at hf0
      have hFd : inner ℝ d.2 (P.slope F - base) = 1 := by
        rw [real_inner_comm, inner_sub_left]
        have h := hd.1
        change d.1 - inner ℝ base d.2 = 1 at h
        linarith
      obtain ⟨n, hnF, hnG⟩ := ascending_active_projected_exposed P hpz'.1 base d.2 d.2
        hbase F (hA hF) hFd (fun G hG => by rw [real_inner_comm]; exact hslice.2 G hG) hview
      simp only [real_inner_smul_right] at hnF hnG
      have hFzero : inner ℝ (P.slope F - base) (-n) = 0 := by
        rw [inner_neg_right, real_inner_comm]
        exact neg_eq_zero.mpr ((mul_eq_zero.mp hnF).resolve_left (inv_ne_zero (hview F (hA hF)).ne'))
      have hGpos (G : Set Point) (hG : G ∈ roofActive P p) (hne : G ≠ F) :
          0 < inner ℝ (P.slope G - base) (-n) := by
        rw [inner_neg_right, real_inner_comm]
        exact neg_pos.mpr (neg_of_mul_neg_right (hnG G hG hne) (inv_nonneg.mpr (hview G hG).le))
      have hex : ∃ G ∈ roofActive P p, G ≠ F := by
        by_cases he : F₀ = F
        · exact ⟨G₀, hG₀, he ▸ hne₀.symm⟩
        · exact ⟨F₀, hF₀, he⟩
      obtain ⟨G, hG, hGF⟩ := hex
      refine ⟨-n, ?_, ?_, ?_⟩
      · intro he
        simpa [he] using hGpos G hG hGF
      · intro H hH
        by_cases he : H = F
        · simpa only [he] using hFzero.ge
        · exact (hGpos H hH he).le
      · intro H hH
        simpa only [hsingle H hH F hF] using hFzero
    · refine ⟨d.2, ?_, fun F hF => ?_, fun F hF => (hAne ⟨F, hF⟩).elim⟩
      · intro he
        simpa [he] using hview F₀ hF₀
      · rw [real_inner_comm]
        exact (hview F hF).le
  obtain ⟨u, hune, huPos, huZero⟩ := hu
  let v : LorentzPoint := (inner ℝ base u, u)
  have hbot (h : p.1 = 0) : v.1 = 0 := by
    have he := hbottom.resolve_left (fun hne => hne h)
    simp [v, he]
  have hvt : v ∈ roofTangentCone P p := by
    intro i hi
    obtain ⟨hi, hit⟩ := Finset.mem_filter.mp hi
    cases i with
    | none => exact (hbot hit).ge
    | some F =>
      have hF : F ∈ roofActive P p := ⟨by simpa [roofIndices] using hi, sub_eq_zero.mp hit⟩
      change 0 ≤ inner ℝ (P.slope F) u - inner ℝ base u
      rw [← inner_sub_left]
      exact huPos F hF
  have hvD : v ∈ (affineSpan ℝ (roofCell P z)).direction := by
    rw [roof_cell_direction P hz, roof_direction_mem_iff]
    intro i hi hit
    cases i with
    | none => exact hbot (hpz'.2.1 hit)
    | some F =>
      have hF : F ∈ roofActive P z := ⟨by simpa [roofIndices] using hi, sub_eq_zero.mp hit⟩
      change inner ℝ (P.slope F) u - inner ℝ base u = 0
      rw [← inner_sub_left]
      exact huZero F hF
  have hv0 : roofHeight base v = 0 := sub_self _
  exact hune (congrArg Prod.snd (roof_section_recession_zero P p base (roofCell P z) ⟨d, hd⟩ hb hv0 hvt hvD))

private theorem closed_convex_unbounded_ray {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {Q : Set E} (hcl : IsClosed Q)
    (hcv : Convex ℝ Q) {x : E} (hx : x ∈ Q) (hQ : ¬ Bornology.IsBounded Q) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ n : ℕ, x + (n : ℝ) • v ∈ Q := by
  have hseg {y : E} (hy : y ∈ Q) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
      x + r • (y - x) ∈ Q := by
    have h := hcv hx hy (sub_nonneg.mpr hr1) hr (sub_add_cancel 1 r)
    have he : (1 - r) • x + r • y = x + r • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    exact he ▸ h
  let T (n : ℕ) : Set E := Metric.sphere 0 1 ∩ {v | x + (n : ℝ) • v ∈ Q}
  have hclT (n : ℕ) : IsClosed (T n) :=
    Metric.isClosed_sphere.inter (hcl.preimage (continuous_const.add (continuous_const.smul continuous_id)))
  have hsub : Antitone T := by
    intro n m hnm v hv
    refine ⟨hv.1, ?_⟩
    by_cases hm : m = 0
    · have hn : n = 0 := Nat.eq_zero_of_le_zero (hm ▸ hnm)
      simpa [hn] using hx
    have hm' : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    have hh := hseg hv.2 (div_nonneg (Nat.cast_nonneg n) hm'.le) ((div_le_one hm').mpr hnm')
    change x + (↑n / ↑m : ℝ) • (x + (m : ℝ) • v - x) ∈ Q at hh
    rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hm'.ne'] at hh
    exact hh
  have hne (n : ℕ) : (T n).Nonempty := by
    rw [isBounded_iff_forall_norm_le] at hQ
    push_neg at hQ
    obtain ⟨y, hy, hyl⟩ := hQ ((n : ℝ) + ‖x‖)
    let d := y - x
    have hlt : (n : ℝ) < ‖d‖ := by
      have ht := norm_add_le d x
      rw [show d + x = y by dsimp [d]; abel] at ht
      linarith
    have hd : 0 < ‖d‖ := (Nat.cast_nonneg n).trans_lt hlt
    refine ⟨‖d‖⁻¹ • d, ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hd), inv_mul_cancel₀ hd.ne']
    · have hr := hseg hy (div_nonneg (Nat.cast_nonneg n) hd.le) ((div_le_one hd).mpr hlt.le)
      change x + (n : ℝ) • (‖d‖⁻¹ • d) ∈ Q
      rw [smul_smul, ← div_eq_mul_inv]
      exact hr
  have hcmp : IsCompact (T 0) :=
    (isCompact_sphere 0 1).of_isClosed_subset (hclT 0) Set.inter_subset_left
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    (fun n => hsub (Nat.le_succ n)) hne hcmp hclT
  have h := Set.mem_iInter.mp hv
  exact ⟨v, by simpa only [Metric.mem_sphere, dist_zero_right] using (h 0).1, fun n => (h n).2⟩

private def roofSliceSet {X : Set Point} (P : FacetPresentation X)
    (p : LorentzPoint) (base : Point) : Set LorentzPoint :=
  {d ∈ roofTangentCone P p | roofHeight base d = 1}

private theorem roof_slice_sublevel_compact {X : Set Point} (P : FacetPresentation X)
    (p : LorentzPoint) (base : Point) (k : LorentzPoint →L[ℝ] ℝ) (c : ℝ)
    (hk : ∀ v ∈ roofTangentCone P p, roofHeight base v = 0 → v ≠ 0 → 0 < k v) :
    IsCompact {d ∈ roofSliceSet P p base | k d ≤ c} := by
  let Q := {d ∈ roofSliceSet P p base | k d ≤ c}
  have hct : IsClosed (roofTangentCone P p) :=
    affine_feasible_closed _ _ fun i => (roofDerivativeLinear P i).continuous_of_finiteDimensional
  have hcl : IsClosed Q := (hct.inter
    (isClosed_eq (roofHeightLinear base).continuous_of_finiteDimensional continuous_const)).inter
      (isClosed_le k.continuous continuous_const)
  have hcv : Convex ℝ Q := by
    intro x hx y hy a b ha hb hab
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi
      change 0 ≤ roofDerivativeLinear P i (a • x + b • y)
      rw [map_add, map_smul, map_smul]
      exact add_nonneg (mul_nonneg ha (hx.1.1 i hi)) (mul_nonneg hb (hy.1.1 i hi))
    · change roofHeightLinear base (a • x + b • y) = 1
      rw [map_add, map_smul, map_smul]
      change a * roofHeight base x + b * roofHeight base y = 1
      rw [hx.1.2, hy.1.2, mul_one, mul_one, hab]
    · change k (a • x + b • y) ≤ c
      rw [map_add, map_smul, map_smul]
      change a * k x + b * k y ≤ c
      linarith only [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb,
        congrArg (fun z : ℝ => z * c) hab]
  apply Metric.isCompact_of_isClosed_isBounded hcl
  by_contra hb
  obtain ⟨x, hx⟩ := Bornology.nonempty_of_not_isBounded hb
  obtain ⟨v, hvn, hv⟩ := closed_convex_unbounded_ray hcl hcv hx hb
  have hv0 : roofHeight base v = 0 := by
    have h := (hv 1).1.2
    rw [roof_height_ray, hx.1.2, Nat.cast_one, one_mul] at h
    linarith
  have hvne : v ≠ 0 := by
    intro he
    simp [he] at hvn
  have hvt : v ∈ roofTangentCone P p := by
    intro i hi
    by_contra! hneg
    obtain ⟨n, hn⟩ := exists_nat_gt (roofDerivative P i x / (-roofDerivative P i v))
    have hlt := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hn
    have hnon := (hv n).1.1 i hi
    change 0 ≤ roofDerivativeLinear P i (x + (n : ℝ) • v) at hnon
    rw [map_add, map_smul] at hnon
    change 0 ≤ roofDerivative P i x + (n : ℝ) * roofDerivative P i v at hnon
    linarith
  have hkpos := hk v hvt hv0 hvne
  obtain ⟨n, hn⟩ := exists_nat_gt ((c - k x) / k v)
  have hlt := (div_lt_iff₀ hkpos).mp hn
  have hnon := (hv n).2
  change k (x + (n : ℝ) • v) ≤ c at hnon
  rw [map_add, map_smul] at hnon
  change k x + (n : ℝ) * k v ≤ c at hnon
  linarith

private theorem roof_slice_tight_face {X : Set Point} (P : FacetPresentation X)
    {p : LorentzPoint} (hp : p ∈ roof P) (base : Point)
    {d : LorentzPoint} (hd : d ∈ roofSliceSet P p base) :
    ∃ z ∈ roof P, p ∈ roofCell P z ∧ d ∈ roofSection P p base (roofCell P z) ∧
      roofSection P p base (roofCell P z) =
        {e ∈ roofSliceSet P p base | ∀ i ∈ roofIndices P,
          roofSlack P i p = 0 → roofDerivative P i d = 0 → roofDerivative P i e = 0} := by
  obtain ⟨r, hr, hz, hm⟩ := roof_tangent_ray P hp hd.1
  let z := p + r • d
  refine ⟨z, hz, ⟨hp, fun i hi hzi => ((hm i hi).mp hzi).1⟩,
    ⟨hd.2, hd.1, ?_⟩, ?_⟩
  · rw [roof_cell_direction P hz, roof_direction_mem_iff]
    exact fun i hi hzi => ((hm i hi).mp hzi).2
  · ext e
    change (roofHeight base e = 1 ∧ e ∈ roofTangentCone P p ∧
      e ∈ (affineSpan ℝ (roofCell P z)).direction) ↔ _
    rw [roof_cell_direction P hz, roof_direction_mem_iff]
    refine ⟨fun h => ⟨⟨h.2.1, h.1⟩, ?_⟩, fun h => ⟨h.1.2, h.1.1, ?_⟩⟩
    · exact fun i hi hpi hdi => h.2.2 i hi ((hm i hi).mpr ⟨hpi, hdi⟩)
    · exact fun i hi hzi => h.2 i hi ((hm i hi).mp hzi).1 ((hm i hi).mp hzi).2

private theorem roof_section_order {X : Set Point} (P : FacetPresentation X)
    (hX : IsCompact X) (base : Point) {p : LorentzPoint} {D E : Set LorentzPoint}
    (hD : D ∈ medialRoofCells P) (hE : E ∈ medialRoofCells P) (hpD : p ∈ D) (hpE : p ∈ E)
    (hmin : ∀ q ∈ cellVertices P D, q ≠ p → roofHeight base p < roofHeight base q) :
    roofSection P p base D ⊆ roofSection P p base E ↔ D ⊆ E := by
  refine ⟨fun h => ?_, fun h d hd => ⟨hd.1, hd.2.1,
    AffineSubspace.direction_le (affineSpan_mono ℝ h) hd.2.2⟩⟩
  have hverts : cellVertices P D ⊆ E := by
    intro q hq
    by_cases he : q = p
    · exact he.symm ▸ hpE
    let r := roofHeight base q - roofHeight base p
    have hr : 0 < r := sub_pos.mpr (hmin q hq he)
    have hd := (h (roof_section_normalize P base hD hpD hq.2 (hmin q hq he))).2.2
    have hv := (affineSpan ℝ E).direction.smul_mem r hd
    change r • (r⁻¹ • (q - p)) ∈ (affineSpan ℝ E).direction at hv
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] at hv
    obtain ⟨z, hz, _, _, _, _, _, rfl⟩ := hE
    refine ⟨extremePoints_subset hq.1, fun i hi hit => ?_⟩
    have hdir := (roof_direction_mem_iff P z (q - p)).mp
      ((roof_cell_direction P hz) ▸ hv) i hi hit
    have heq := roof_slack_ray P i p (q - p) 1
    rw [one_smul, show p + (q - p) = q by abel, hpE.2 i hi hit, hdir, mul_zero, add_zero]
      at heq
    exact heq
  obtain ⟨z, _, _, _, _, _, _, rfl⟩ := hE
  rw [medial_roof_hull P hX hD]
  exact convexHull_min hverts (tight_cell_convex _ _ (roof_slack_affine P) z)

private theorem roof_section_nonempty_of_ascending {X : Set Point} (P : FacetPresentation X)
    (hX : IsCompact X) (base : Point) {p : LorentzPoint} {D : Set LorentzPoint}
    (hD : D ∈ medialRoofCells P) (hp : ({p} : Set LorentzPoint) ⊂ D)
    (hmin : ∀ q ∈ cellVertices P D, q ≠ p → roofHeight base p < roofHeight base q) :
    (roofSection P p base D).Nonempty := by
  have hex : ∃ q ∈ cellVertices P D, q ≠ p := by
    by_contra! hn
    have hsub : cellVertices P D ⊆ {p} := hn
    have hle := convexHull_mono (𝕜 := ℝ) hsub
    rw [← medial_roof_hull P hX hD, convexHull_singleton] at hle
    exact hp.not_ge hle
  obtain ⟨q, hq, hne⟩ := hex
  exact ⟨_, roof_section_normalize P base hD (hp.le (Set.mem_singleton p)) hq.2 (hmin q hq hne)⟩

private def roofSliceObjectives {X : Set Point} (P : FacetPresentation X)
    (p : LorentzPoint) (base : Point) : Set (LorentzPoint →L[ℝ] ℝ) :=
  {k | ∀ v ∈ roofTangentCone P p, roofHeight base v = 0 → v ≠ 0 → 0 < k v}

private theorem roof_slice_objectives_convex {X : Set Point} (P : FacetPresentation X)
    (p : LorentzPoint) (base : Point) : Convex ℝ (roofSliceObjectives P p base) := by
  intro k hk l hl a b ha hb hab v hv hh hne
  change 0 < a * k v + b * l v
  have hpos := hk v hv hh hne
  have hpos' := hl v hv hh hne
  rcases ha.eq_or_lt with h | h
  · have hb' : 0 < b := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha hpos.le) (mul_pos hb' hpos')
  · exact add_pos_of_pos_of_nonneg (mul_pos h hpos) (mul_nonneg hb hpos'.le)

private theorem roof_cell_linear_tangent_spec {X : Set Point} (P : FacetPresentation X)
    {p z v : LorentzPoint} (hp : p ∈ roofCell P z) (hv : v ∈ roofTangentCone P p) :
    0 ≤ roofCellLinear P z v ∧
      (roofCellLinear P z v = 0 ↔ v ∈ roofDirection P z) := by
  unfold roofCellLinear
  rw [LinearMap.sum_apply]
  have hle (i) (hi : i ∈ (roofIndices P).filter (fun i => roofSlack P i z = 0)) :
      0 ≤ roofDerivativeLinear P i v := by
    obtain ⟨hi, hit⟩ := Finset.mem_filter.mp hi
    exact hv i (Finset.mem_filter.mpr ⟨hi, hp.2 i hi hit⟩)
  refine ⟨Finset.sum_nonneg hle, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hle, roof_direction_mem_iff]
  exact ⟨fun h i hi hit => h i (Finset.mem_filter.mpr ⟨hi, hit⟩),
    fun h i hi => h i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2⟩

private theorem roof_section_exposed {X : Set Point} (P : FacetPresentation X)
    {p z : LorentzPoint} (hz : z ∈ roof P) (hp : p ∈ roofCell P z) (base : Point)
    (hn : (roofSection P p base (roofCell P z)).Nonempty)
    (hb : ∃ C : ℝ, ∀ d ∈ roofSection P p base (roofCell P z), ‖d‖ ≤ C) :
    ∃ k ∈ roofSliceObjectives P p base,
      (∀ d ∈ roofSliceSet P p base, 0 ≤ k d) ∧
      roofSection P p base (roofCell P z) = {d ∈ roofSliceSet P p base | k d = 0} := by
  let k := (roofCellLinear P z).toContinuousLinearMap
  refine ⟨k, ?_, fun d hd => (roof_cell_linear_tangent_spec P hp hd.1).1, ?_⟩
  · intro v hv hv0 hvne
    obtain ⟨hle, heq⟩ := roof_cell_linear_tangent_spec P hp hv
    apply hle.lt_of_ne
    intro h
    apply hvne
    apply roof_section_recession_zero P p base (roofCell P z) hn hb hv0 hv
    rw [roof_cell_direction P hz]
    exact heq.mp h.symm
  · ext d
    refine ⟨fun hd => ⟨⟨hd.2.1, hd.1⟩, ?_⟩, fun hd => ⟨hd.1.2, hd.1.1, ?_⟩⟩
    · exact (roof_cell_linear_tangent_spec P hp hd.2.1).2.mpr
        ((roof_cell_direction P hz) ▸ hd.2.2)
    · rw [roof_cell_direction P hz]
      exact (roof_cell_linear_tangent_spec P hp hd.1.1).2.mp hd.2

private def roofSliceIndices {X : Set Point} (P : FacetPresentation X) (p : LorentzPoint) :
    Finset (Option (Set Point) ⊕ Bool) :=
  insert (Sum.inr false) (insert (Sum.inr true)
    (((roofIndices P).filter (fun i => roofSlack P i p = 0)).map ⟨Sum.inl, Sum.inl_injective⟩))

private def roofSliceSlack {X : Set Point} (P : FacetPresentation X) (base : Point) :
    Option (Set Point) ⊕ Bool → LorentzPoint → ℝ
  | Sum.inl i, d => roofDerivative P i d
  | Sum.inr false, d => roofHeight base d - 1
  | Sum.inr true, d => 1 - roofHeight base d

private theorem roof_slice_slack_affine {X : Set Point} (P : FacetPresentation X) (base : Point) :
    AffineValues (roofSliceSlack P base) := by
  intro i x y a b hab
  cases i with
  | inl i =>
    change roofDerivativeLinear P i (a • x + b • y) =
      a * roofDerivativeLinear P i x + b * roofDerivativeLinear P i y
    simp only [map_add, map_smul, smul_eq_mul]
  | inr i =>
    cases i
    · change roofHeightLinear base (a • x + b • y) - 1 =
        a * (roofHeightLinear base x - 1) + b * (roofHeightLinear base y - 1)
      simp only [map_add, map_smul, smul_eq_mul]
      linarith
    · change 1 - roofHeightLinear base (a • x + b • y) =
        a * (1 - roofHeightLinear base x) + b * (1 - roofHeightLinear base y)
      simp only [map_add, map_smul, smul_eq_mul]
      linarith

private theorem roof_slice_slack_continuous {X : Set Point} (P : FacetPresentation X) (base : Point)
    (i : Option (Set Point) ⊕ Bool) : Continuous (roofSliceSlack P base i) := by
  cases i with
  | inl i => exact (roofDerivativeLinear P i).continuous_of_finiteDimensional
  | inr i =>
    cases i
    · exact (roofHeightLinear base).continuous_of_finiteDimensional.sub continuous_const
    · exact continuous_const.sub (roofHeightLinear base).continuous_of_finiteDimensional

private theorem roof_slice_feasible {X : Set Point} (P : FacetPresentation X)
    (p : LorentzPoint) (base : Point) :
    roofSliceSet P p base = affineFeasible (roofSliceIndices P p) (roofSliceSlack P base) := by
  ext d
  refine ⟨fun hd i hi => ?_, fun hd => ⟨?_, ?_⟩⟩
  · cases i with
    | inl i =>
      exact hd.1 i (by simpa [roofSliceIndices] using hi)
    | inr i => cases i <;> simp [roofSliceSlack, hd.2]
  · exact fun i hi => hd (Sum.inl i) (by simpa [roofSliceIndices] using hi)
  · exact (sub_nonneg.mp (hd (Sum.inr true) (by simp [roofSliceIndices]))).antisymm
      (sub_nonneg.mp (hd (Sum.inr false) (by simp [roofSliceIndices])))

private theorem roof_slice_face_is_section {X : Set Point} (P : FacetPresentation X)
    {p : LorentzPoint} (hp : p ∈ roof P) (base : Point) {G : Set LorentzPoint}
    (hG : IsExtreme ℝ (roofSliceSet P p base) G) (hc : Convex ℝ G) (hne : G.Nonempty) :
    ∃ z ∈ roof P, p ∈ roofCell P z ∧ G = roofSection P p base (roofCell P z) := by
  obtain ⟨d, hd, hGt⟩ := exists_point_generating_face _ _ (roof_slice_slack_affine P base)
    (roof_slice_slack_continuous P base) ((roof_slice_feasible P p base) ▸ hG) hc hne
  obtain ⟨z, hz, hpz, _, hsec⟩ := roof_slice_tight_face P hp base (hG.1 hd)
  refine ⟨z, hz, hpz, ?_⟩
  rw [hGt, hsec]
  ext e
  refine ⟨fun he => ⟨(roof_slice_feasible P p base).symm ▸ he.1, ?_⟩,
    fun he => ⟨(roof_slice_feasible P p base) ▸ he.1, ?_⟩⟩
  · intro i hi hpi hdi
    exact he.2 (Sum.inl i) (by simp [roofSliceIndices, hi, hpi]) hdi
  · intro i hi hdi
    cases i with
    | inl i =>
      have hi' : i ∈ roofIndices P ∧ roofSlack P i p = 0 := by
        simpa [roofSliceIndices] using hi
      exact he.2 i hi'.1 hi'.2 hdi
    | inr i => cases i <;> simp [roofSliceSlack, he.1.2]

private theorem roof_slice_minimizer_coface {X : Set Point} (P : FacetPresentation X)
    {p : LorentzPoint} (hp : p ∈ (roof P).extremePoints ℝ)
    (base : Point) (hbase : ‖base‖ < 1) (hbottom : p.1 ≠ 0 ∨ base = 0)
    (hn : (roofSliceSet P p base).Nonempty)
    {k : LorentzPoint →L[ℝ] ℝ} (hk : k ∈ roofSliceObjectives P p base) :
    ∃ c : ℝ, (∀ d ∈ roofSliceSet P p base, c ≤ k d) ∧
      ∃ D ∈ medialRoofCells P, ({p} : Set LorentzPoint) ⊂ D ∧
        (∀ q ∈ cellVertices P D, q ≠ p → roofHeight base p < roofHeight base q) ∧
        {d ∈ roofSliceSet P p base | k d = c} = roofSection P p base D := by
  obtain ⟨x, hx⟩ := hn
  have hcmp := roof_slice_sublevel_compact P p base k (k x) hk
  obtain ⟨y, hy, hmin⟩ := hcmp.exists_isMinOn ⟨x, hx, le_rfl⟩ k.continuous.continuousOn
  have hy' : y ∈ roofSliceSet P p base ∧ k y ≤ k x := hy
  have hlow (d) (hd : d ∈ roofSliceSet P p base) : k y ≤ k d := by
    by_cases he : k d ≤ k x
    · exact hmin ⟨hd, he⟩
    · exact hy'.2.trans (le_of_not_ge he)
  let G := {d ∈ roofSliceSet P p base | k d = k y}
  have hGne : G.Nonempty := ⟨y, hy'.1, rfl⟩
  have hGcv : Convex ℝ G := by
    intro d hd e he a b ha hb hab
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi
      change 0 ≤ roofDerivativeLinear P i (a • d + b • e)
      rw [map_add, map_smul, map_smul]
      exact add_nonneg (mul_nonneg ha (hd.1.1 i hi)) (mul_nonneg hb (he.1.1 i hi))
    · change roofHeightLinear base (a • d + b • e) = 1
      rw [map_add, map_smul, map_smul]
      change a * roofHeight base d + b * roofHeight base e = 1
      rw [hd.1.2, he.1.2, mul_one, mul_one, hab]
    · change k (a • d + b • e) = k y
      rw [map_add, map_smul, map_smul]
      change a * k d + b * k e = k y
      rw [hd.2, he.2, ← add_mul, hab, one_mul]
  have hGe : IsExtreme ℝ (roofSliceSet P p base) G := by
    refine ⟨fun _ h => h.1, ?_⟩
    intro d hd e he w hw hseg
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
    refine ⟨hd, le_antisymm ?_ (hlow d hd)⟩
    by_contra! hlt
    have heq : k (a • d + b • e) = k y := hw.2
    rw [map_add, map_smul, map_smul] at heq
    change a * k d + b * k e = k y at heq
    linarith only [heq, mul_lt_mul_of_pos_left hlt ha,
      mul_le_mul_of_nonneg_left (hlow e he) hb.le, congrArg (fun z : ℝ => z * k y) hab]
  obtain ⟨z, hz, hpz, hG⟩ := roof_slice_face_is_section P (extremePoints_subset hp) base hGe hGcv hGne
  have hbdd : ∃ C : ℝ, ∀ d ∈ roofSection P p base (roofCell P z), ‖d‖ ≤ C := by
    have hs : G ⊆ {d ∈ roofSliceSet P p base | k d ≤ k x} :=
      fun d hd => ⟨hd.1, hd.2.le.trans hy'.2⟩
    rw [← hG]
    exact (hcmp.isBounded.subset hs).exists_norm_le
  obtain ⟨F, hF, H, hH, hne⟩ := roof_section_bounded_active_pair P hp hz hpz base hbase hbottom
    (hG ▸ hGne) hbdd
  have hmed : roofCell P z ∈ medialRoofCells P := ⟨z, hz, F, hF, H, hH, hne, rfl⟩
  refine ⟨k y, hlow, roofCell P z, hmed, ?_, ?_, hG⟩
  · apply lt_of_le_of_ne (Set.singleton_subset_iff.mpr hpz)
    intro he
    have hysec : y ∈ roofSection P p base (roofCell P z) := hG ▸ (show y ∈ G from ⟨hy'.1, rfl⟩)
    obtain ⟨r, hr, hyz⟩ := roof_section_ray P base hmed hpz hysec
    have heq : p + r • y = p := Set.mem_singleton_iff.mp (he.symm ▸ hyz)
    have heq' := congrArg (roofHeight base) heq
    rw [roof_height_ray, hysec.1, mul_one] at heq'
    linarith
  · exact roof_section_ascending P base hmed ⟨hp, hpz⟩ (hG ▸ hGne) hbdd

private theorem roof_section_dim_le_one {X : Set Point} (P : FacetPresentation X)
    (p : LorentzPoint) (base : Point) {D : Set LorentzPoint} (hD : D ∈ medialRoofCells P)
    (hn : (roofSection P p base D).Nonempty) :
    roofDimension (roofSection P p base D) ≤ 1 := by
  obtain ⟨d, hd⟩ := hn
  let U := (affineSpan ℝ D).direction
  let f := (roofHeightLinear base).comp U.subtype
  let d' : U := ⟨d, hd.2.2⟩
  have hfd : f d' = 1 := hd.1
  have hf : Function.Surjective f := by
    intro y
    refine ⟨y • d', ?_⟩
    rw [map_smul, hfd, smul_eq_mul, mul_one]
  have hK := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_self] at hK
  have hdim : Module.finrank ℝ U ≤ 2 := medial_roof_dim_le_two P hD
  let K := f.ker.map U.subtype
  have hle : affineSpan ℝ (roofSection P p base D) ≤ AffineSubspace.mk' d K := by
    apply affineSpan_le.mpr
    intro e he
    apply AffineSubspace.mem_mk'.mpr
    refine Submodule.mem_map.mpr ⟨⟨e - d, U.sub_mem he.2.2 hd.2.2⟩, ?_, rfl⟩
    change roofHeightLinear base (e - d) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (he.1.trans hd.1.symm)
  have hdir := AffineSubspace.direction_le hle
  rw [AffineSubspace.direction_mk'] at hdir
  have hh := Submodule.finrank_mono hdir
  change roofDimension (roofSection P p base D) ≤ Module.finrank ℝ (f.ker.map U.subtype) at hh
  rw [Submodule.finrank_map_subtype_eq] at hh
  omega

private theorem roof_slice_objectives_nonempty {X : Set Point} (P : FacetPresentation X)
    {p : LorentzPoint} (hp : p ∈ (roof P).extremePoints ℝ) (base : Point) :
    (roofSliceObjectives P p base).Nonempty := by
  let k := (roofCellLinear P p).toContinuousLinearMap
  have hp' := extremePoints_subset hp
  have hpp : p ∈ roofCell P p := ⟨hp', fun _ _ he => he⟩
  refine ⟨k, fun v hv _ hvne => ?_⟩
  obtain ⟨hle, heq⟩ := roof_cell_linear_tangent_spec P hpp hv
  apply hle.lt_of_ne
  intro h
  have hvdir := heq.mp h.symm
  obtain ⟨r, hr, hq, hm⟩ := roof_tangent_ray P hp' hv
  have hmem : p + r • v ∈ roofCell P p :=
    ⟨hq, fun i hi hit => (hm i hi).mpr
      ⟨hit, (roof_direction_mem_iff P p v).mp hvdir i hi hit⟩⟩
  have hs := (tight_cell_singleton_iff _ _ (roof_slack_affine P) (roof_slack_continuous P) hp').mpr hp
  change roofCell P p = {p} at hs
  rw [hs] at hmem
  have hvz : r • v = 0 := by
    apply add_left_cancel (a := p)
    simpa only [add_zero] using (Set.mem_singleton_iff.mp hmem)
  exact hvne ((smul_eq_zero.mp hvz).resolve_left hr.ne')

private theorem roof_slice_vertices_finite {X : Set Point} (P : FacetPresentation X)
    (p : LorentzPoint) (base : Point) : ((roofSliceSet P p base).extremePoints ℝ).Finite := by
  rw [roof_slice_feasible]
  exact affine_feasible_extreme_points_finite _ _ (roof_slice_slack_affine P base)
    (roof_slice_slack_continuous P base)

private theorem roof_slice_face_hull {X : Set Point} (P : FacetPresentation X)
    (p : LorentzPoint) (base : Point) {G : Set LorentzPoint}
    (hG : IsExtreme ℝ (roofSliceSet P p base) G) (hc : Convex ℝ G) (hcmp : IsCompact G) :
    G = convexHull ℝ ((roofSliceSet P p base).extremePoints ℝ ∩ G) := by
  let S := (roofSliceSet P p base).extremePoints ℝ ∩ G
  have hsub : G.extremePoints ℝ ⊆ S :=
    fun _ h => ⟨hG.extremePoints_subset_extremePoints h, extremePoints_subset h⟩
  have hcl := ((roof_slice_vertices_finite P p base).inter_of_left G).isClosed_convexHull ℝ
  exact le_antisymm ((closure_convexHull_extremePoints hcmp hc).symm.trans_le
    (closure_minimal (convexHull_mono hsub) hcl)) (convexHull_min Set.inter_subset_right hc)

private theorem roof_slice_vertex_exposed {X : Set Point} (P : FacetPresentation X)
    {p : LorentzPoint} (hp : p ∈ roof P) (base : Point) {d : LorentzPoint}
    (hd : d ∈ (roofSliceSet P p base).extremePoints ℝ) :
    ∃ k ∈ roofSliceObjectives P p base, (∀ e ∈ roofSliceSet P p base, 0 ≤ k e) ∧
      {e ∈ roofSliceSet P p base | k e = 0} = {d} := by
  have he : IsExtreme ℝ (roofSliceSet P p base) ({d} : Set LorentzPoint) := by
    refine ⟨fun x hx => (Set.mem_singleton_iff.mp hx).symm ▸ extremePoints_subset hd, ?_⟩
    intro x hx y hy z hz hseg
    have hz' := Set.mem_singleton_iff.mp hz
    subst z
    exact (mem_extremePoints_iff_left.mp hd).2 x hx y hy hseg
  obtain ⟨z, hz, hpz, hs⟩ := roof_slice_face_is_section P hp base he (convex_singleton d) ⟨d, rfl⟩
  have hne : (roofSection P p base (roofCell P z)).Nonempty := hs ▸ ⟨d, rfl⟩
  have hb : ∃ C : ℝ, ∀ e ∈ roofSection P p base (roofCell P z), ‖e‖ ≤ C := by
    rw [← hs]
    exact ⟨‖d‖, fun e he => (Set.mem_singleton_iff.mp he).symm ▸ le_rfl⟩
  obtain ⟨k, hk, hpos, hzero⟩ := roof_section_exposed P hz hpz base hne hb
  exact ⟨k, hk, hpos, hzero.symm.trans hs.symm⟩


private theorem middle_of_collinear_triple {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b c : E} (h : Collinear ℝ ({a, b, c} : Set E))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    b ∈ openSegment ℝ a c ∨ c ∈ openSegment ℝ b a ∨ a ∈ openSegment ℝ c b := by
  have hm {x y z : E} (h : Wbtw ℝ x y z) (hyx : y ≠ x) (hyz : y ≠ z) :
      y ∈ openSegment ℝ x z := by
    change y ∈ affineSegment ℝ x z at h
    rw [affineSegment_eq_segment] at h
    obtain ⟨u, v, hu, hv, huv, he⟩ := h
    refine ⟨u, v, hu.lt_of_ne ?_, hv.lt_of_ne ?_, huv, he⟩
    · rintro rfl
      have hv' : v = 1 := by linarith
      exact hyz (by simpa [hv'] using he.symm)
    · rintro rfl
      have hu' : u = 1 := by linarith
      exact hyx (by simpa [hu'] using he.symm)
  rcases h.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact Or.inl (hm h hab.symm hbc)
  · exact Or.inr (Or.inl (hm h hbc.symm hac.symm))
  · exact Or.inr (Or.inr (hm h hac hab))

private def risingRoofCells {X : Set Point} (P : FacetPresentation X)
    (p : LorentzPoint) (base : Point) : Set (Set LorentzPoint) :=
  {D ∈ medialRoofCells P | ({p} : Set LorentzPoint) ⊂ D ∧
    ∀ q ∈ cellVertices P D, q ≠ p → roofHeight base p < roofHeight base q}

set_option maxHeartbeats 650000 in
private theorem roof_rising_tree {X : Set Point} (P : FacetPresentation X)
    (hX : IsCompact X) {p : LorentzPoint} (hp : p ∈ (roof P).extremePoints ℝ)
    (base : Point) (hbase : ‖base‖ < 1) (hbottom : p.1 ≠ 0 ∨ base = 0)
    (hn : (roofSliceSet P p base).Nonempty) :
    (comparability (risingRoofCells P p base)).IsTree := by
  let Q := roofSliceSet P p base
  let I := Q.extremePoints ℝ
  let U := roofSliceObjectives P p base
  let C := risingRoofCells P p base
  let f (i : I) : (LorentzPoint →L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ i.val
  let B := minimumCells U (fun i => f i)
  let points (D : Set LorentzPoint) : Set I := {i | i.val ∈ roofSection P p base D}
  letI : Fintype I := (roof_slice_vertices_finite P p base).fintype
  have hmin (k : LorentzPoint →L[ℝ] ℝ) (hk : k ∈ U) :
      ∃ c : ℝ, (∀ d ∈ Q, c ≤ k d) ∧ ∃ D ∈ C,
        {d ∈ Q | k d = c} = roofSection P p base D := by
    obtain ⟨c, hc, D, hD, hpD, hrise, he⟩ :=
      roof_slice_minimizer_coface P hp base hbase hbottom hn hk
    exact ⟨c, hc, D, ⟨hD, hpD, hrise⟩, he⟩
  have hface (k : LorentzPoint →L[ℝ] ℝ) (hk : k ∈ U) (c : ℝ)
      (hc : ∀ d ∈ Q, c ≤ k d) :
      {d ∈ Q | k d = c} = convexHull ℝ (I ∩ {d ∈ Q | k d = c}) := by
    let G : Set LorentzPoint := {d ∈ Q | k d = c}
    have hcv : Convex ℝ Q := by
      rw [show Q = roofSliceSet P p base from rfl, roof_slice_feasible]
      intro x hx y hy a b ha hb hab i hi
      rw [roof_slice_slack_affine P base i x y a b hab]
      exact add_nonneg (mul_nonneg ha (hx i hi)) (mul_nonneg hb (hy i hi))
    have hext : IsExtreme ℝ Q G := by
      refine ⟨fun _ hd => hd.1, ?_⟩
      intro x hx y hy d hd hseg
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
      refine ⟨hx, le_antisymm ?_ (hc x hx)⟩
      by_contra! hlt
      have he := hd.2
      rw [map_add, map_smul, map_smul] at he
      change a * k x + b * k y = c at he
      linarith only [he, mul_lt_mul_of_pos_left hlt ha,
        mul_le_mul_of_nonneg_left (hc y hy) hb.le, congrArg (fun t : ℝ => t * c) hab]
    have hgcv : Convex ℝ G := by
      intro x hx y hy a b ha hb hab
      refine ⟨hcv hx.1 hy.1 ha hb hab, ?_⟩
      rw [map_add, map_smul, map_smul, hx.2, hy.2]
      change a * c + b * c = c
      rw [← add_mul, hab, one_mul]
    have hcmp : IsCompact G := by
      convert roof_slice_sublevel_compact P p base k c hk using 1
      ext d
      exact ⟨fun h => ⟨h.1, h.2.le⟩, fun h => ⟨h.1, h.2.antisymm (hc d h.1)⟩⟩
    exact roof_slice_face_hull P p base hext hgcv hcmp
  have hsec (D) (hD : D ∈ C) :
      ∃ k ∈ U, (∀ d ∈ Q, 0 ≤ k d) ∧
        roofSection P p base D = {d ∈ Q | k d = 0} := by
    have hne := roof_section_nonempty_of_ascending P hX base hD.1 hD.2.1 hD.2.2
    have hmem := hD.2.1.le (Set.mem_singleton p)
    have hb := roof_section_bounded P hX base hD.1 hmem hD.2.2
    obtain ⟨z, hz, _, _, _, _, _, he⟩ := hD.1
    rw [he] at hmem hb hne ⊢
    exact roof_section_exposed P hz hmem base hne hb
  have hhull (D) (hD : D ∈ C) :
      roofSection P p base D = convexHull ℝ (I ∩ roofSection P p base D) := by
    obtain ⟨k, hk, hnon, he⟩ := hsec D hD
    rw [he]
    exact hface k hk 0 hnon
  have hne (D) (hD : D ∈ C) : (points D).Nonempty := by
    by_contra he
    have hz : I ∩ roofSection P p base D = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact he ⟨⟨x, hx.1⟩, hx.2⟩
    have hn' := roof_section_nonempty_of_ascending P hX base hD.1 hD.2.1 hD.2.2
    rw [hhull D hD, hz, convexHull_empty] at hn'
    exact Set.not_nonempty_empty hn'
  letI : Nonempty I := by
    obtain ⟨k, hk⟩ := roof_slice_objectives_nonempty P hp base
    obtain ⟨_, _, D, hD, _⟩ := hmin k hk
    obtain ⟨i, _⟩ := hne D hD
    exact ⟨i⟩
  have hminset {k : LorentzPoint →L[ℝ] ℝ} {c D} (hc : ∀ d ∈ Q, c ≤ k d) (hD : D ∈ C)
      (he : {d ∈ Q | k d = c} = roofSection P p base D) :
      points D = {i | k ∈ minimumRegion (fun j => f j) i} := by
    obtain ⟨j, hj⟩ := hne D hD
    have hjc : k j.val = c := (he.symm ▸ hj : j.val ∈ {d ∈ Q | k d = c}).2
    ext i
    change (i.val ∈ roofSection P p base D) ↔ ∀ j : I, k i.val ≤ k j.val
    rw [← he]
    exact ⟨fun hi j => hi.2.trans_le (hc j (extremePoints_subset j.prop)),
      fun hi => ⟨extremePoints_subset i.prop,
        ((hi j).trans_eq hjc).antisymm (hc i (extremePoints_subset i.prop))⟩⟩
  have hto (D) (hD : D ∈ C) : points D ∈ B := by
    obtain ⟨k, hk, hnon, he⟩ := hsec D hD
    exact ⟨k, hk, hminset hnon hD he.symm⟩
  have hfrom (S) (hS : S ∈ B) : ∃ D ∈ C, points D = S := by
    obtain ⟨k, hk, he⟩ := hS
    obtain ⟨c, hc, D, hD, hE⟩ := hmin k hk
    exact ⟨D, hD, (hminset hc hD hE).trans he.symm⟩
  let g (D : C) : B := ⟨points D, hto D D.prop⟩
  have hmono (D E : C) : g D ≤ g E ↔ D ≤ E := by
    change points D ⊆ points E ↔ D.val ⊆ E.val
    rw [← roof_section_order P hX base D.prop.1 E.prop.1
      (D.prop.2.1.le (Set.mem_singleton p)) (E.prop.2.1.le (Set.mem_singleton p)) D.prop.2.2]
    refine ⟨fun h => ?_, fun h i hi => h hi⟩
    rw [hhull D D.prop, hhull E E.prop]
    exact convexHull_mono (fun x hx => ⟨hx.1, h (show (⟨x, hx.1⟩ : I) ∈ points D from hx.2)⟩)
  let iso : C ≃o B :=
    ⟨Equiv.ofBijective g
      ⟨fun D E he => le_antisymm ((hmono D E).mp he.le) ((hmono E D).mp he.ge),
        fun S => by
          obtain ⟨D, hD, he⟩ := hfrom S S.prop
          exact ⟨⟨D, hD⟩, Subtype.ext he⟩⟩, fun {D E} => hmono D E⟩
  have h1 (i : I) : {i} ∈ B := by
    obtain ⟨k, hk, hlo, he⟩ := roof_slice_vertex_exposed P (extremePoints_subset hp) base i.prop
    obtain ⟨c, hc, D, hD, hE⟩ := hmin k hk
    have hiz : i.val ∈ {d ∈ Q | k d = 0} := he.symm ▸ Set.mem_singleton _
    obtain ⟨j, hj⟩ := hne D hD
    have hjc : k j.val = c := (hE.symm ▸ hj : j.val ∈ {d ∈ Q | k d = c}).2
    have hcz : c = 0 := (hiz.2 ▸ hc i hiz.1).antisymm (hjc ▸ hlo j (extremePoints_subset j.prop))
    rw [hcz, he] at hE
    have hh : points D = {i} := by
      ext j
      change (j.val ∈ roofSection P p base D) ↔ _
      rw [← hE]
      exact ⟨fun h => Subtype.ext (Set.mem_singleton_iff.mp h),
        fun h => congrArg Subtype.val (Set.mem_singleton_iff.mp h)⟩
    exact hh ▸ hto D hD
  have h2 : ∀ S ∈ B, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → S = {i, j} := by
    intro S hS i hi j hj hij
    obtain ⟨D, hD, rfl⟩ := hfrom S hS
    have hn' := roof_section_nonempty_of_ascending P hX base hD.1 hD.2.1 hD.2.2
    have hdim : Module.finrank ℝ (vectorSpan ℝ (roofSection P p base D)) ≤ 1 := by
      rw [← direction_affineSpan]
      exact roof_section_dim_le_one P p base hD.1 hn'
    have hcol := (collinear_iff_finrank_le_one (s := roofSection P p base D)).2 hdim
    refine Set.Subset.antisymm ?_ ?_
    swap
    · intro k hk
      rcases hk with (rfl | rfl)
      · exact hi
      · exact hj
    intro k hk
    by_contra hn''
    have hki : k ≠ i := fun h => hn'' (Or.inl h)
    have hkj : k ≠ j := fun h => hn'' (Or.inr h)
    have htr : Collinear ℝ ({i.val, j.val, k.val} : Set LorentzPoint) :=
      hcol.subset (by intro x hx; rcases hx with (rfl | rfl | rfl); exacts [hi, hj, hk])
    rcases middle_of_collinear_triple htr (fun h => hij (Subtype.ext h))
        (fun h => hki (Subtype.ext h.symm)) (fun h => hkj (Subtype.ext h.symm)) with h | h | h
    · exact hij (Subtype.ext ((mem_extremePoints_iff_left.mp j.prop).2 i
        (extremePoints_subset i.prop) k (extremePoints_subset k.prop) h))
    · exact hkj (Subtype.ext ((mem_extremePoints_iff_left.mp k.prop).2 j
        (extremePoints_subset j.prop) i (extremePoints_subset i.prop) h).symm)
    · exact hki (Subtype.ext ((mem_extremePoints_iff_left.mp i.prop).2 k
        (extremePoints_subset k.prop) j (extremePoints_subset j.prop) h))
  let gi : SimpleGraph.Iso (comparability C) (comparability B) :=
    ⟨iso.toEquiv, by intros; exact or_congr iso.lt_iff_lt iso.lt_iff_lt⟩
  exact gi.isTree_iff.mpr (minimum_cells_tree U f (roof_slice_objectives_convex P p base)
    (fun i => (f i).continuous_of_finiteDimensional) h1 h2)


private theorem roof_point_in_base {X : Set Point} (P : FacetPresentation X)
    {p : LorentzPoint} (hp : p ∈ roof P) : p.2 ∈ X := by
  rw [P.global_solid]
  have h := (roof_mem_iff P p).mp hp
  exact fun F hF => h.1.trans (h.2 F hF)

private theorem facet_not_subset {X F G : Set Point} (P : FacetPresentation X)
    (hF : F ∈ P.facets) (hG : G ∈ P.facets) (hne : F ≠ G) :
    ∃ x ∈ F, x ∉ G := by
  apply Set.not_subset.mp
  intro h
  have hf := (P.mem_facets F).mp hF
  have hg := (P.mem_facets G).mp hG
  have hGX : G ⊆ X := by rw [P.facet G hG]; exact fun _ hx => hx.1
  have hh := exposed_face_dimension_strict hf.1 hGX (Set.ssubset_iff_subset_ne.mpr ⟨h, hne⟩)
  omega

private theorem facet_value_pos {X : Set Point} (P : FacetPresentation X)
    {F : Set Point} (hF : F ∈ P.facets) {x : Point} (hx : x ∈ X) (hn : x ∉ F) :
    0 < P.value F x := by
  have hx' := hx
  rw [P.global_solid] at hx'
  exact (hx' F hF).lt_of_ne (fun he => hn ((P.facet F hF).symm ▸ ⟨hx, he.symm⟩))

private theorem facet_value_pos_interior {X : Set Point} (P : FacetPresentation X)
    {F : Set Point} (hF : F ∈ P.facets) {x : Point} (hx : x ∈ interior X) :
    0 < P.value F x := by
  have hn : P.slope F ≠ 0 := by
    intro he
    have h := P.normalized F hF
    rw [he, norm_zero] at h
    nlinarith
  exact support_strict_at_interior hx hn (fun y hy => by
    rw [P.global_solid] at hy
    exact hy F hF)

private theorem linear_ker_finrank_add_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] ℝ) {x : E} (hx : f x = 1) :
    Module.finrank ℝ f.ker + 1 = Module.finrank ℝ E := by
  have hs : Function.Surjective f := fun y =>
    ⟨y • x, by rw [map_smul, hx, smul_eq_mul, mul_one]⟩
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self, add_comm] at h
  exact h

private theorem roof_bottom_active_pair {X : Set Point} (P : FacetPresentation X)
    (hint : (interior X).Nonempty) {z q : LorentzPoint}
    (hz : z ∈ roof P) (hz0 : z.1 = 0) (hq : q ∈ roofCell P z) (hneq : q ≠ z)
    {F G : Set Point} (hF : F ∈ roofActive P z) (hG : G ∈ roofActive P z) (hne : F ≠ G) :
    roofActive P z = {F, G} := by
  obtain ⟨x, hx⟩ := hint
  let u := x - z.2
  let v := q.2 - z.2
  obtain ⟨hqroof, hq0, hqA⟩ := (roof_cell_mem_iff P z q).mp hq
  have hv : v ≠ 0 := fun he => hneq (Prod.ext ((hq0 hz0).trans hz0.symm) (sub_eq_zero.mp he))
  let H := (ℝ ∙ v)ᗮ
  let f : H →ₗ[ℝ] ℝ :=
    { toFun := fun w => inner ℝ u w.val
      map_add' := fun a b => inner_add_right _ _ _
      map_smul' := fun a b => real_inner_smul_right _ _ _ }
  let t (A : Set Point) := inner ℝ (P.slope A) u
  let n (A : Set Point) := (t A)⁻¹ • P.slope A
  have hzA (A) (hA : A ∈ roofActive P z) : P.value A z.2 = 0 := hA.2.trans hz0
  have ht (A) (hA : A ∈ roofActive P z) : 0 < t A := by
    have hh := facet_value_pos_interior P hA.1 hx
    dsimp [t, u]
    rw [inner_sub_right]
    dsimp [FacetPresentation.value] at hh
    have he := hzA A hA
    dsimp [FacetPresentation.value] at he
    linarith
  have hH (A) (hA : A ∈ roofActive P z) : n A ∈ H := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    dsimp [v, n]
    rw [real_inner_smul_right, real_inner_comm (P.slope A) (q.2 - z.2), inner_sub_right]
    have h₁ := hzA A hA
    have h₂ := (hqA A hA.1 hA.2).trans (hq0 hz0)
    dsimp [FacetPresentation.value] at h₁ h₂
    rw [show inner ℝ (P.slope A) q.2 - inner ℝ (P.slope A) z.2 = 0 by linarith, mul_zero]
  have hf (A) (hA : A ∈ roofActive P z) : f ⟨n A, hH A hA⟩ = 1 := by
    change inner ℝ u (n A) = 1
    rw [real_inner_comm, show n A = (t A)⁻¹ • P.slope A from rfl, real_inner_smul_left]
    exact inv_mul_cancel₀ (ht A hA).ne'
  let K := f.ker.map H.subtype
  have hK : Module.finrank ℝ K ≤ 1 := by
    have he := linear_ker_finrank_add_one f (hf F hF)
    have hh : Module.finrank ℝ H = 2 := normal_hyperplane_finrank v hv
    rw [Submodule.finrank_map_subtype_eq]
    rw [hh] at he
    omega
  have hl (A) (hA : A ∈ roofActive P z) : n A ∈ AffineSubspace.mk' (n F) K := by
    apply AffineSubspace.mem_mk'.mpr
    refine Submodule.mem_map.mpr ⟨⟨n A - n F, H.sub_mem (hH A hA) (hH F hF)⟩, ?_, rfl⟩
    change f ((⟨n A, hH A hA⟩ : H) - ⟨n F, hH F hF⟩) = 0
    rw [map_sub, hf A hA, hf F hF, sub_self]
  have hval (A) (hA : A ∈ roofActive P z) (y : Point) :
      inner ℝ (n A) (y - z.2) = (t A)⁻¹ * P.value A y := by
    rw [show n A = (t A)⁻¹ • P.slope A from rfl, real_inner_smul_left, inner_sub_right]
    congr 1
    have he := hzA A hA
    dsimp [FacetPresentation.value] at he ⊢
    linarith
  have hnon (A) (hA : A ∈ roofActive P z) {y} (hy : y ∈ X) :
      0 ≤ inner ℝ (n A) (y - z.2) := by
    rw [hval A hA]
    rw [P.global_solid] at hy
    exact mul_nonneg (inv_nonneg.mpr (ht A hA).le) (hy A hA.1)
  have hsep (A B : Set Point) (hA : A ∈ roofActive P z) (hB : B ∈ roofActive P z)
      (hAB : A ≠ B) :
      ∃ y ∈ X, inner ℝ (n A) (y - z.2) = 0 ∧ 0 < inner ℝ (n B) (y - z.2) := by
    obtain ⟨y, hy, hyn⟩ := facet_not_subset P hA.1 hB.1 hAB
    have hy' : y ∈ {y ∈ X | P.value A y = 0} := P.facet A hA.1 ▸ hy
    refine ⟨y, hy'.1, ?_, ?_⟩
    · rw [hval A hA, hy'.2, mul_zero]
    · rw [hval B hB]
      exact mul_pos (inv_pos.mpr (ht B hB)) (facet_value_pos P hB.1 hy'.1 hyn)
  have hinj : Set.InjOn n (roofActive P z) := by
    intro A hA B hB he
    by_contra hn
    obtain ⟨y, _, ha, hb⟩ := hsep A B hA hB hn
    rw [he] at ha
    exact hb.ne' ha
  have hnot (A B C : Set Point) (hA : A ∈ roofActive P z) (hB : B ∈ roofActive P z)
      (hC : C ∈ roofActive P z) (hBA : B ≠ A) : n B ∉ openSegment ℝ (n A) (n C) := by
    rintro ⟨a, b, ha, hb, _, he⟩
    obtain ⟨y, hy, hzero, hpos⟩ := hsep B A hB hA hBA
    have hh : a * inner ℝ (n A) (y - z.2) + b * inner ℝ (n C) (y - z.2) = 0 := calc
      _ = inner ℝ (a • n A + b • n C) (y - z.2) :=
        ((inner_add_left _ _ _).trans (congrArg₂ (· + ·)
          (real_inner_smul_left _ _ _) (real_inner_smul_left _ _ _))).symm
      _ = 0 := he ▸ hzero
    exact (add_pos_of_pos_of_nonneg (mul_pos ha hpos) (mul_nonneg hb.le (hnon C hC hy))).ne' hh
  refine le_antisymm ?_ (fun A hA => by rcases hA with (rfl | rfl); exacts [hF, hG])
  intro A hA
  by_contra hn
  have hAF : A ≠ F := fun he => hn (Or.inl he)
  have hAG : A ≠ G := fun he => hn (Or.inr he)
  have hcol : Collinear ℝ ({n F, n G, n A} : Set Point) := by
    apply collinear_iff_finrank_le_one.mpr
    have hh := AffineSubspace.direction_le (affineSpan_le.mpr
      (show ({n F, n G, n A} : Set Point) ⊆ AffineSubspace.mk' (n F) K from by
        intro y hy; rcases hy with (rfl | rfl | rfl); exacts [hl F hF, hl G hG, hl A hA]))
    rw [AffineSubspace.direction_mk'] at hh
    rw [← direction_affineSpan]
    exact (Submodule.finrank_mono hh).trans hK
  rcases middle_of_collinear_triple hcol (fun h => hne (hinj hF hG h))
      (fun h => hAF (hinj hF hA h).symm) (fun h => hAG (hinj hG hA h).symm) with h | h | h
  · exact hnot F G A hF hG hA hne.symm h
  · exact hnot G A F hG hA hF hAG h
  · exact hnot A F G hA hF hG hAF.symm h


private theorem roof_bottom_cell_lift {X : Set Point} (P : FacetPresentation X)
    (hint : (interior X).Nonempty) {D : Set LorentzPoint}
    (hD : D ∈ medialRoofCells P) (hzero : ∀ z ∈ D, z.1 = 0)
    (hnt : ∃ p ∈ D, ∃ q ∈ D, p ≠ q) :
    ∃ E ∈ medialRoofCells P, D ⊂ E ∧ {z ∈ E | z.1 = 0} = D ∧
      ∀ E' ∈ medialRoofCells P, D ⊂ E' → E' = E := by
  obtain ⟨z, hz, F, hF, G, hG, hne, rfl⟩ := hD
  have hzm : z ∈ roofCell P z := ⟨hz, fun _ _ he => he⟩
  have hz0 := hzero z hzm
  have hq : ∃ q ∈ roofCell P z, q ≠ z := by
    obtain ⟨p, hp, q, hq, hpq⟩ := hnt
    by_cases hpz : p = z
    · exact ⟨q, hq, fun h => hpq (hpz.trans h.symm)⟩
    · exact ⟨p, hp, hpz⟩
  obtain ⟨q, hq, hqz⟩ := hq
  have hA := roof_bottom_active_pair P hint hz hz0 hq hqz hF hG hne
  obtain ⟨x, hx, hxG⟩ := facet_not_subset P hF.1 hG.1 hne
  obtain ⟨y, hy, hyF⟩ := facet_not_subset P hG.1 hF.1 hne.symm
  have hx' : x ∈ {a ∈ X | P.value F a = 0} := P.facet F hF.1 ▸ hx
  have hy' : y ∈ {a ∈ X | P.value G a = 0} := P.facet G hG.1 ▸ hy
  have hxpos := facet_value_pos P hG.1 hx'.1 hxG
  have hypos := facet_value_pos P hF.1 hy'.1 hyF
  let u := (P.value G x)⁻¹ • (x - z.2) + (P.value F y)⁻¹ • (y - z.2)
  have hdiff (A : Set Point) (hA : A ∈ roofActive P z) (t : Point) :
      inner ℝ (P.slope A) (t - z.2) = P.value A t := by
    rw [inner_sub_right]
    have hh := hA.2.trans hz0
    dsimp [FacetPresentation.value] at hh ⊢
    linarith
  have huF : inner ℝ (P.slope F) u = 1 := by
    dsimp [u]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hdiff F hF,
      hdiff F hF, hx'.2, mul_zero, zero_add, inv_mul_cancel₀ hypos.ne']
  have huG : inner ℝ (P.slope G) u = 1 := by
    dsimp [u]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hdiff G hG,
      hdiff G hG, hy'.2, mul_zero, add_zero, inv_mul_cancel₀ hxpos.ne']
  let d : LorentzPoint := (1, u)
  have hd (A : Set Point) (hA : A ∈ roofActive P z) :
      roofDerivative P (some A) d = 0 := by
    change inner ℝ (P.slope A) u - 1 = 0
    have hm : A ∈ ({F, G} : Set (Set Point)) := ‹roofActive P z = {F, G}› ▸ hA
    rcases hm with (rfl | rfl)
    · exact sub_eq_zero.mpr huF
    · exact sub_eq_zero.mpr huG
  have hcone : d ∈ roofTangentCone P z := by
    intro i hi
    cases i with
    | none => exact zero_le_one
    | some A =>
      obtain ⟨hi, hz'⟩ := Finset.mem_filter.mp hi
      exact (hd A ⟨by simpa [roofIndices] using hi, sub_eq_zero.mp hz'⟩).ge
  obtain ⟨r, hr, hw, hmask⟩ := roof_tangent_ray P hz hcone
  let w := z + r • d
  have hwpos : 0 < w.1 := by change 0 < z.1 + r * 1; simpa [hz0] using hr
  have hwA : roofActive P w = roofActive P z := by
    ext A
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hm := (hmask (some A) (by simpa [roofIndices] using h.1)).mp (sub_eq_zero.mpr h.2)
      exact ⟨h.1, sub_eq_zero.mp hm.1⟩
    · exact ⟨h.1, sub_eq_zero.mp ((hmask (some A) (by simpa [roofIndices] using h.1)).mpr
        ⟨sub_eq_zero.mpr h.2, hd A h⟩)⟩
  have hcut {v : LorentzPoint} (hv : v ∈ roof P) :
      v ∈ roofCell P w ↔
        ∀ A ∈ roofActive P z, P.value A v.2 = v.1 := by
    rw [roof_cell_mem_iff]
    exact ⟨fun h A hA => h.2.2 A hA.1 ((hwA.symm ▸ hA : A ∈ roofActive P w).2),
      fun h => ⟨hv, fun he => (hwpos.ne' he).elim, fun A hA he =>
        h A (hwA ▸ (show A ∈ roofActive P w from ⟨hA, he⟩))⟩⟩
  have hset : {v ∈ roofCell P w | v.1 = 0} = roofCell P z := by
    ext v
    refine ⟨fun h => (roof_cell_mem_iff P z v).mpr
      ⟨h.1.1, fun _ => h.2, fun A hA he => (hcut h.1.1).mp h.1 A ⟨hA, he⟩⟩, fun h => ?_⟩
    obtain ⟨hv, hv0, hvA⟩ := (roof_cell_mem_iff P z v).mp h
    exact ⟨(hcut hv).mpr (fun A hA => hvA A hA.1 hA.2), hv0 hz0⟩
  refine ⟨roofCell P w, ⟨w, hw, F, hwA.symm ▸ hF, G, hwA.symm ▸ hG, hne, rfl⟩,
    Set.ssubset_iff_subset_ne.mpr ⟨fun v hv => (hset.symm ▸ hv).1, ?_⟩, hset, ?_⟩
  · intro he
    exact hwpos.ne' (hzero w (he.symm ▸ (show w ∈ roofCell P w from ⟨hw, fun _ _ h => h⟩)))
  · rintro E' ⟨w', hw', F', hF', G', hG', hne', rfl⟩ he
    have hz' := (roof_cell_mem_iff P w' z).mp (he.le hzm)
    have hsub : roofActive P w' ⊆ roofActive P z := fun A hA =>
      ⟨hA.1, hz'.2.2 A hA.1 hA.2⟩
    have hA' : roofActive P w' = roofActive P z := by
      refine le_antisymm hsub ?_
      have hF'' := hsub hF'
      have hG'' := hsub hG'
      rw [hA] at hF'' hG'' ⊢
      rcases hF'' with h | h <;> rcases hG'' with j | j
      · exact (hne' (h.trans j.symm)).elim
      · rintro A (rfl | rfl)
        · exact h ▸ hF'
        · exact j ▸ hG'
      · rintro A (rfl | rfl)
        · exact j ▸ hG'
        · exact h ▸ hF'
      · exact (hne' (h.trans j.symm)).elim
    by_cases h0 : w'.1 = 0
    · exfalso
      apply he.not_ge
      intro v hv
      obtain ⟨hv', hv0, hvA⟩ := (roof_cell_mem_iff P w' v).mp hv
      exact (roof_cell_mem_iff P z v).mpr ⟨hv', fun _ => hv0 h0, fun A hA hh =>
        hvA A hA ((hA'.symm ▸ (show A ∈ roofActive P z from ⟨hA, hh⟩)).2)⟩
    · ext v
      refine ⟨fun hv => ?_, fun hv => ?_⟩
      · obtain ⟨hv', _, hvA⟩ := (roof_cell_mem_iff P w' v).mp hv
        exact (hcut hv').mpr (fun A hA => hvA A hA.1 ((hA'.symm ▸ hA : A ∈ roofActive P w').2))
      · exact (roof_cell_mem_iff P w' v).mpr
          ⟨hv.1, fun h => (h0 h).elim, fun A hA hh =>
            (hcut hv.1).mp hv A (hA' ▸ (show A ∈ roofActive P w' from ⟨hA, hh⟩))⟩

private theorem roof_medial_bottom_face {X : Set Point} (P : FacetPresentation X)
    {D : Set LorentzPoint} (hD : D ∈ medialRoofCells P)
    (hne : {z ∈ D | z.1 = 0}.Nonempty) :
    {z ∈ D | z.1 = 0} ∈ medialRoofCells P := by
  obtain ⟨w, hw, F, hF, G, hG, hFG, rfl⟩ := hD
  let B : Set LorentzPoint := {z ∈ roofCell P w | z.1 = 0}
  have hD := tight_cell_extreme (roofIndices P) (roofSlack P) (roof_slack_affine P) w
  have hB : IsExtreme ℝ (roof P) B := by
    refine ⟨fun _ hx => hx.1.1, ?_⟩
    intro x hx y hy z hz hseg
    have hxd := hD.2 hx hy hz.1 hseg
    have hx0 := ((roof_mem_iff P x).mp hx).1
    have hy0 := ((roof_mem_iff P y).mp hy).1
    obtain ⟨a, b, ha, hb, _, rfl⟩ := hseg
    have h := hz.2
    change a * x.1 + b * y.1 = 0 at h
    refine ⟨hxd, le_antisymm ?_ hx0⟩
    by_contra! hh
    exact (add_pos_of_pos_of_nonneg (mul_pos ha hh) (mul_nonneg hb.le hy0)).ne' h
  have hcv : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    refine ⟨tight_cell_convex _ _ (roof_slack_affine P) w hx.1 hy.1 ha hb hab, ?_⟩
    change a * x.1 + b * y.1 = 0
    rw [hx.2, hy.2, mul_zero, mul_zero, zero_add]
  obtain ⟨z, hz, he⟩ := exists_point_generating_face _ _ (roof_slack_affine P)
    (roof_slack_continuous P) hB hcv hne
  change B ∈ medialRoofCells P
  rw [he]
  exact roof_subface_is_medial P (hB.1 hz) ⟨w, hw, F, hF, G, hG, hFG, rfl⟩
    (fun _ hv => (he.symm ▸ hv : _ ∈ B).1)


private theorem roof_cell_points_mem {X : Set Point} (P : FacetPresentation X)
    {D : Set LorentzPoint} (hD : D ∈ medialRoofCells P) : D ⊆ roof P := by
  obtain ⟨z, _, _, _, _, _, _, rfl⟩ := hD
  exact fun _ hz => hz.1

private theorem roof_height_zero_base (z : LorentzPoint) : roofHeight 0 z = z.1 := by
  simp [roofHeight]

private theorem roof_section_min_ray {X : Set Point} (P : FacetPresentation X)
    {p : LorentzPoint} (hp : p ∈ (roof P).extremePoints ℝ) {D : Set LorentzPoint}
    (hD : D ∈ medialRoofCells P) (hpD : p ∈ D)
    (hS : (roofSection P p 0 D).Nonempty)
    {v : LorentzPoint} (hv : v ∈ roofTangentCone P p) (hv0 : roofHeight 0 v = 0)
    (hvne : v ≠ 0) (hvD : v ∈ (affineSpan ℝ D).direction) :
    ∃ y ∈ (roofSliceSet P p 0).extremePoints ℝ, y ∈ roofSection P p 0 D ∧
      ∀ d ∈ roofSection P p 0 D, ∃ t : ℝ, 0 ≤ t ∧ d = y + t • v := by
  let S := roofSection P p 0 D
  obtain ⟨x, hx⟩ := hS
  have hQ (d : LorentzPoint) (hd : d ∈ S) : d ∈ roofSliceSet P p 0 := ⟨hd.2.1, hd.1⟩
  obtain ⟨k, hk⟩ := roof_slice_objectives_nonempty P hp 0
  have hkpos := hk v hv hv0 hvne
  have hclosed : IsClosed S := by
    have hcone : IsClosed (roofTangentCone P p) := affine_feasible_closed _ _
      (fun i => (roofDerivativeLinear P i).continuous_of_finiteDimensional)
    exact (isClosed_eq (roofHeightLinear 0).continuous_of_finiteDimensional continuous_const).inter
      (hcone.inter (Submodule.closed_of_finiteDimensional _))
  have hcmp : IsCompact (S ∩ {d ∈ roofSliceSet P p 0 | k d ≤ k x}) :=
    (roof_slice_sublevel_compact P p 0 k (k x) hk).inter_left hclosed
  obtain ⟨y, hy, hymin⟩ := hcmp.exists_isMinOn ⟨x, hx, hQ x hx, le_rfl⟩ k.continuous.continuousOn
  have hyS : y ∈ S := hy.1
  have hmin (d) (hd : d ∈ S) : k y ≤ k d := by
    by_cases he : k d ≤ k x
    · exact hymin ⟨hd, hQ d hd, he⟩
    · exact hy.2.2.trans (le_of_not_ge he)
  let U := (affineSpan ℝ S).direction
  have hvU : v ∈ U := by
    have h := AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ S (roof_section_add_ray P p 0 D hyS hv0 hv hvD zero_le_one))
      (subset_affineSpan ℝ S hyS)
    change y + (1 : ℝ) • v - y ∈ U at h
    rwa [one_smul, add_sub_cancel_left] at h
  have hspan : (ℝ ∙ v) = U := by
    refine Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem v U).mpr hvU) ?_
    rw [finrank_span_singleton hvne]
    exact roof_section_dim_le_one P p 0 hD ⟨x, hx⟩
  have hray (d) (hd : d ∈ S) : ∃ t : ℝ, 0 ≤ t ∧ d = y + t • v := by
    have hh : d - y ∈ U :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hd) (subset_affineSpan ℝ S hyS)
    rw [← hspan] at hh
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hh
    have hde : d = y + t • v := by rw [ht]; abel
    have hdmin := hmin d hd
    rw [hde, map_add, map_smul, smul_eq_mul] at hdmin
    exact ⟨t, nonneg_of_mul_nonneg_left (by linarith) hkpos, hde⟩
  refine ⟨y, mem_extremePoints_iff_left.mpr ⟨hQ y hyS, ?_⟩, hyS, hray⟩
  intro d hd e he hseg
  obtain ⟨a, b, ha, hb, hab, hay⟩ := hseg
  have hDS (w : LorentzPoint) (hw : w ∈ roofSliceSet P p 0) :
      w ∈ S ↔ ∀ i ∈ (roofIndices P), (∀ z ∈ D, roofSlack P i z = 0) →
        roofDerivative P i w = 0 := by
    obtain ⟨z, hz, _, _, _, _, _, rfl⟩ := hD
    change (_ ∧ _ ∧ w ∈ (affineSpan ℝ (roofCell P z)).direction) ↔ _
    rw [roof_cell_direction P hz, roof_direction_mem_iff]
    exact ⟨fun h i hi hall => h.2.2 i hi (hall z ⟨hz, fun _ _ he => he⟩),
      fun h => ⟨hw.2, hw.1, fun i hi hz0 => h i hi (fun t ht => ht.2 i hi hz0)⟩⟩
  have hdeS : d ∈ S ∧ e ∈ S := by
    have hn (w : LorentzPoint) (hw : w ∈ roofSliceSet P p 0) (i) (hi : i ∈ roofIndices P)
        (hiD : ∀ z ∈ D, roofSlack P i z = 0) : 0 ≤ roofDerivative P i w :=
      hw.1 i (Finset.mem_filter.mpr ⟨hi, hiD p hpD⟩)
    have heq (i) (hi : i ∈ roofIndices P) (hiD : ∀ z ∈ D, roofSlack P i z = 0) :
        a * roofDerivative P i d + b * roofDerivative P i e = 0 := by
      have hh := (hDS y (hQ y hyS)).mp hyS i hi hiD
      rw [← hay] at hh
      change roofDerivativeLinear P i (a • d + b • e) = 0 at hh
      change a * roofDerivativeLinear P i d + b * roofDerivativeLinear P i e = 0
      simpa only [map_add, map_smul, smul_eq_mul] using hh
    exact ⟨(hDS d hd).mpr (fun i hi hiD => by
        by_contra! h; exact (add_pos_of_pos_of_nonneg (mul_pos ha ((hn d hd i hi hiD).lt_of_ne
          (Ne.symm h))) (mul_nonneg hb.le (hn e he i hi hiD))).ne' (heq i hi hiD)),
      (hDS e he).mpr (fun i hi hiD => by
        by_contra! h; exact (add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hn d hd i hi hiD))
          (mul_pos hb ((hn e he i hi hiD).lt_of_ne (Ne.symm h)))).ne' (heq i hi hiD))⟩
  obtain ⟨t, ht, hdt⟩ := hray d hdeS.1
  have hkdy : k d = k y := by
    have heq := congrArg k hay
    rw [map_add, map_smul, map_smul] at heq
    change a * k d + b * k e = k y at heq
    refine (hmin d hdeS.1).antisymm' ?_
    by_contra! h
    linarith only [heq, mul_lt_mul_of_pos_left h ha,
      mul_le_mul_of_nonneg_left (hmin e hdeS.2) hb.le, congrArg (fun u : ℝ => u * k y) hab]
  rw [hdt, map_add, map_smul, smul_eq_mul] at hkdy
  have ht0 : t = 0 := (mul_eq_zero.mp (show t * k v = 0 by linarith)).resolve_right hkpos.ne'
  simpa [hdt, ht0]

private theorem roof_mixed_lower_neighbor {X : Set Point} (P : FacetPresentation X)
    (hX : IsCompact X) {p : LorentzPoint} (hp : p ∈ (roof P).extremePoints ℝ)
    (hp0 : p.1 = 0) {D : Set LorentzPoint} (hD : D ∈ medialRoofCells P) (hpD : p ∈ D)
    {q : LorentzPoint} (hq : q ∈ D) (hq0 : q.1 = 0) (hqne : q ≠ p)
    {w : LorentzPoint} (hw : w ∈ D) (hwpos : 0 < w.1) :
    ∃ E ∈ risingRoofCells P p 0, E ⊂ D ∧
      ∀ F ∈ risingRoofCells P p 0, F ⊆ D → F = E := by
  let v := q - p
  have hv0 : roofHeight 0 v = 0 := by rw [roof_height_zero_base]; change q.1 - p.1 = 0; rw [hq0, hp0, sub_zero]
  have hvt : v ∈ roofTangentCone P p := roof_difference_tangent P (roof_cell_points_mem P hD hq)
  have hvdir : v ∈ (affineSpan ℝ D).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ D hq) (subset_affineSpan ℝ D hpD)
  have hn : (roofSection P p 0 D).Nonempty := by
    have hh : roofHeight 0 p < roofHeight 0 w := by simpa only [roof_height_zero_base, hp0]
    exact ⟨_, roof_section_normalize P 0 hD hpD hw hh⟩
  obtain ⟨y, hy, hyD, hray⟩ := roof_section_min_ray P hp hD hpD hn hvt hv0
    (sub_ne_zero.mpr hqne) hvdir
  have hyext : IsExtreme ℝ (roofSliceSet P p 0) ({y} : Set LorentzPoint) := by
    refine ⟨fun _ h => (Set.mem_singleton_iff.mp h).symm ▸ extremePoints_subset hy, ?_⟩
    intro d hd e he z hz hs
    have hz' : z = y := hz
    subst z
    exact (mem_extremePoints_iff_left.mp hy).2 d hd e he hs
  obtain ⟨z, hz, hpz, hzsec⟩ := roof_slice_face_is_section P (extremePoints_subset hp) 0
    hyext (convex_singleton y) ⟨y, rfl⟩
  have hyv : y ∈ roofSection P p 0 (roofCell P z) := hzsec ▸ Set.mem_singleton y
  have hne : (roofSection P p 0 (roofCell P z)).Nonempty := ⟨y, hyv⟩
  have hbdd : ∃ C : ℝ, ∀ d ∈ roofSection P p 0 (roofCell P z), ‖d‖ ≤ C := by
    rw [← hzsec]
    exact ⟨‖y‖, fun d hd => (Set.mem_singleton_iff.mp hd).symm ▸ le_rfl⟩
  obtain ⟨A, hA, B, hB, hAB⟩ :=
    roof_section_bounded_active_pair P hp hz hpz 0 (by simp) (Or.inr rfl) hne hbdd
  have hmed : roofCell P z ∈ medialRoofCells P := ⟨z, hz, A, hA, B, hB, hAB, rfl⟩
  have hrise := roof_section_ascending P 0 hmed ⟨hp, hpz⟩ hne hbdd
  have hsub := (roof_section_order P hX 0 hmed hD hpz hpD hrise).mp
    (fun d hd => (Set.mem_singleton_iff.mp (hzsec.symm ▸ hd)).symm ▸ hyD)
  refine ⟨roofCell P z, ⟨hmed, Set.ssubset_iff_subset_ne.mpr
    ⟨Set.singleton_subset_iff.mpr hpz, ?_⟩, hrise⟩,
    Set.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩, ?_⟩
  · intro he
    obtain ⟨r, hr, hrd⟩ := roof_section_ray P 0 hmed hpz hyv
    have hpm : p + r • y ∈ ({p} : Set LorentzPoint) := he ▸ hrd
    have heq : p + r • y = p := Set.mem_singleton_iff.mp hpm
    have hh := congrArg (roofHeight 0) heq
    rw [roof_height_ray, hyv.1, mul_one] at hh
    linarith
  · intro he
    have hvz := roof_section_recession_zero P p 0 (roofCell P z) hne hbdd hv0 hvt (he.symm ▸ hvdir)
    exact (sub_ne_zero.mpr hqne) hvz
  · intro F hF hFD
    have hpF := hF.2.1.le (Set.mem_singleton p)
    have hFn := roof_section_nonempty_of_ascending P hX 0 hF.1 hF.2.1 hF.2.2
    have hFb := roof_section_bounded P hX 0 hF.1 hpF hF.2.2
    obtain ⟨r, hr, _, _, _, _, _, hrF⟩ := hF.1
    obtain ⟨k, hk, hnon, hkF⟩ := roof_section_exposed P hr (hrF ▸ hpF) 0
      (hrF ▸ hFn) (hrF ▸ hFb)
    rw [← hrF] at hkF
    have hkpos := hk v hvt hv0 (sub_ne_zero.mpr hqne)
    have huniq (d : LorentzPoint) (hd : d ∈ roofSection P p 0 F) : d = y := by
      have hdD := (roof_section_order P hX 0 hF.1 hD hpF hpD hF.2.2).mpr hFD hd
      obtain ⟨t, ht, hdt⟩ := hray d hdD
      have hz := (hkF ▸ hd : d ∈ {e ∈ roofSliceSet P p 0 | k e = 0}).2
      rw [hdt, map_add, map_smul, smul_eq_mul] at hz
      have hky := hnon y (extremePoints_subset hy)
      have ht0 : t = 0 := by
        by_contra hn'
        exact (add_pos_of_nonneg_of_pos hky (mul_pos (ht.lt_of_ne (Ne.symm hn')) hkpos)).ne' hz
      simp [hdt, ht0]
    have hsecs : roofSection P p 0 F = {y} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨?_, huniq⟩
      obtain ⟨d, hd⟩ := hFn
      exact huniq d hd ▸ hd
    have heq : roofSection P p 0 F = roofSection P p 0 (roofCell P z) := hsecs.trans hzsec
    exact le_antisymm
      ((roof_section_order P hX 0 hF.1 hmed hpF hpz hF.2.2).mp heq.le)
      ((roof_section_order P hX 0 hmed hF.1 hpz hpF hrise).mp heq.ge)

private theorem comparability_tree_attach_leaves {α : Type*} [PartialOrder α]
    {C B : Set α} (hCB : C ⊆ B) (hC : (comparability C).IsTree)
    (hattach : ∀ x ∈ B, x ∉ C → ∃ y ∈ C, (x < y ∨ y < x) ∧
      ∀ z ∈ B, (x < z ∨ z < x) → z = y) :
    (comparability B).IsTree := by
  classical
  let incl : comparability C →g comparability B :=
    ⟨fun x => ⟨x.val, hCB x.prop⟩, fun h => h⟩
  let proj (x : B) : C :=
    if hx : x.val ∈ C then ⟨x.val, hx⟩ else
      ⟨(hattach x.val x.prop hx).choose, (hattach x.val x.prop hx).choose_spec.1⟩
  have hin (x : B) (hx : x.val ∈ C) : incl (proj x) = x := by
    apply Subtype.ext
    change (proj x).val = x.val
    simp [proj, hx]
  have hout (x : B) (hx : x.val ∉ C) :
      (comparability B).Adj x (incl (proj x)) ∧
        ∀ y, (comparability B).Adj x y → y = incl (proj x) := by
    have h := (hattach x.val x.prop hx).choose_spec.2
    refine ⟨?_, fun y hy => Subtype.ext ?_⟩
    · change x.val < (proj x).val ∨ (proj x).val < x.val
      simpa [proj, hx] using h.1
    · change y.val = (proj x).val
      simpa [proj, hx] using h.2 y.val y.prop hy
  have h_same {a b : B} (ha : a.val ∉ C) (hab : (comparability B).Adj a b) :
      proj a = proj b := by
    have he := (hout a ha).2 b hab
    have hb : b.val ∈ C := he.symm ▸ (proj a).prop
    apply Subtype.ext
    exact congrArg (fun k : B => k.val) (he.symm.trans (hin b hb).symm)
  have hreach (x : B) : (comparability B).Reachable x (incl (proj x)) := by
    by_cases hx : x.val ∈ C
    · rw [hin x hx]
    · exact (hout x hx).1.reachable
  refine ⟨?_, acyclic_of_unique_crossing _ ?_⟩
  · letI : Nonempty C := hC.1.nonempty
    letI : Nonempty B := Nonempty.map incl inferInstance
    exact ⟨fun x y => (hreach x).trans
      (((hC.1 (proj x) (proj y)).map incl).trans (hreach y).symm)⟩
  have hleaf {x y : B} (hx : x.val ∉ C) (hxy : (comparability B).Adj x y) :
      ∃ side : B → Prop, side x ≠ side y ∧
        ∀ ⦃a b⦄, (comparability B).Adj a b → side a ≠ side b → s(a, b) = s(x, y) := by
    refine ⟨fun a => a = x, ?_, ?_⟩
    · intro he
      change (x = x) = (y = x) at he
      exact hxy.ne ((Eq.mp he rfl).symm)
    · intro a b hab hc
      have hyn := (hout x hx).2 y hxy
      by_cases ha : a = x
      · subst a
        rw [(hout x hx).2 b hab, ← hyn]
      · have hb : b = x := by
          by_contra hb
          exact hc (propext ⟨fun h => (ha h).elim, fun h => (hb h).elim⟩)
        subst b
        rw [(hout x hx).2 a hab.symm, ← hyn, Sym2.eq_swap]
  intro x y hxy
  by_cases hx : x.val ∈ C
  · by_cases hy : y.val ∈ C
    · have hxy' : (comparability C).Adj (proj x) (proj y) := by
        change (comparability B).Adj (incl (proj x)) (incl (proj y))
        simpa [hin x hx, hin y hy] using hxy
      let K := (comparability C).deleteEdges {s(proj x, proj y)}
      have hn : ¬ K.Reachable (proj x) (proj y) :=
        SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hC.2 hxy')
      refine ⟨fun a => K.Reachable (proj x) (proj a), ?_, ?_⟩
      · intro he
        change K.Reachable (proj x) (proj x) = K.Reachable (proj x) (proj y) at he
        exact hn (Eq.mp he SimpleGraph.Reachable.rfl)
      · intro a b hab hc
        have habC (u v : B) (hu : u.val ∉ C) (huv : (comparability B).Adj u v) :
            K.Reachable (proj x) (proj u) = K.Reachable (proj x) (proj v) := by
          rw [h_same hu huv]
        by_contra hn'
        have ha : a.val ∈ C := by
          by_contra h
          exact hc (habC a b h hab)
        have hb : b.val ∈ C := by
          by_contra h
          exact hc (habC b a h hab.symm).symm
        have hh : K.Adj (proj a) (proj b) := by
          apply SimpleGraph.deleteEdges_adj.mpr
          refine ⟨?_, ?_⟩
          · change (comparability B).Adj (incl (proj a)) (incl (proj b))
            simpa [hin a ha, hin b hb] using hab
          · intro he
            have he' := congrArg (Sym2.map incl) (Set.mem_singleton_iff.mp he)
            exact hn' (by simpa [hin a ha, hin b hb, hin x hx, hin y hy] using he')
        exact hc (propext ⟨fun h => h.trans hh.reachable, fun h => h.trans hh.symm.reachable⟩)
    · obtain ⟨side, hne, hs⟩ := hleaf hy hxy.symm
      exact ⟨side, hne.symm, fun _ _ hab h => (hs hab h).trans Sym2.eq_swap⟩
  · exact hleaf hx hxy

private theorem roof_slice_nonempty_of_ascending {X : Set Point} (P : FacetPresentation X)
    {p : LorentzPoint} {base : Point} (hn : (ascendingSlice P p base).Nonempty) :
    (roofSliceSet P p base).Nonempty := by
  obtain ⟨v, hv⟩ := hn
  refine ⟨(1 + inner ℝ base v, v), (roof_ascending_slice_iff P p base v).mpr hv, ?_⟩
  dsimp [roofHeight]
  ring

private theorem roof_positive_point {X : Set Point} (P : FacetPresentation X)
    (hint : (interior X).Nonempty) {p : LorentzPoint}
    (hp : p ∈ (roof P).extremePoints ℝ) : ∃ z ∈ roof P, 0 < z.1 := by
  obtain ⟨x, hx⟩ := hint
  obtain ⟨w, _, F, hF, _⟩ := roof_vertex_is_medial P hp
  obtain ⟨G, hG, hmin⟩ := P.facets.exists_min_image (fun A => P.value A x) ⟨F, hF.1⟩
  have hpos := facet_value_pos_interior P hG hx
  exact ⟨(P.value G x, x), (roof_mem_iff P _).mpr ⟨hpos.le, hmin⟩, hpos⟩

set_option maxHeartbeats 500000 in
private theorem roof_bottom_link_tree {X : Set Point} (P : FacetPresentation X)
    (hX : IsCompact X) (hint : (interior X).Nonempty)
    {p : LorentzPoint} (hp : p ∈ (roof P).extremePoints ℝ) (hp0 : p.1 = 0) (base : Point)
    (horder : ∀ u ∈ (roof P).extremePoints ℝ, ∀ v ∈ (roof P).extremePoints ℝ,
      u.1 < v.1 → roofHeight base u < roofHeight base v) :
    (comparability (risingRoofCells P p base)).IsTree := by
  let C := risingRoofCells P p 0
  let B := risingRoofCells P p base
  let M : Set (Set LorentzPoint) := {D ∈ B | ∃ z ∈ D, 0 < z.1}
  have hnonneg {D : Set LorentzPoint} (hD : D ∈ medialRoofCells P)
      {z : LorentzPoint} (hz : z ∈ D) : 0 ≤ z.1 :=
    ((roof_mem_iff P z).mp (roof_cell_points_mem P hD hz)).1
  have hmem {D : Set LorentzPoint} (hD : D ∈ B) : p ∈ D := hD.2.1.le (Set.mem_singleton p)
  have hCM : C ⊆ M := by
    intro D hD
    have hpos (q) (hq : q ∈ cellVertices P D) (hne : q ≠ p) : 0 < q.1 := by
      simpa only [roof_height_zero_base, hp0] using hD.2.2 q hq hne
    refine ⟨⟨hD.1, hD.2.1, fun q hq hn => horder p hp q hq.1 (hp0 ▸ hpos q hq hn)⟩, ?_⟩
    by_contra hnp
    have hsub : cellVertices P D ⊆ {p} := by
      intro q hq
      by_contra hn
      exact hnp ⟨q, hq.2, hpos q hq hn⟩
    have hle := convexHull_mono (𝕜 := ℝ) hsub
    rw [← medial_roof_hull P hX hD.1, convexHull_singleton] at hle
    exact hD.2.1.not_ge hle
  have hCt : (comparability C).IsTree := by
    obtain ⟨z, hz, hpos⟩ := roof_positive_point P hint hp
    have hn : (ascendingSlice P p 0).Nonempty :=
      (roof_ascending_slice_nonempty P 0 (extremePoints_subset hp)).mpr
        ⟨z, hz, by simpa only [roof_height_zero_base, hp0]⟩
    exact roof_rising_tree P hX hp 0 (by simp) (Or.inr rfl)
      (roof_slice_nonempty_of_ascending P hn)
  have hlift (D : Set LorentzPoint) (hD : D ∈ B) (hzero : ∀ z ∈ D, z.1 = 0) :
      ∃ E ∈ M, D ⊂ E ∧ ∀ E' ∈ medialRoofCells P, D ⊂ E' → E' = E := by
    obtain ⟨q, hq, hqp⟩ := Set.exists_of_ssubset hD.2.1
    obtain ⟨E, hE, hDE, hcut, huniq⟩ :=
      roof_bottom_cell_lift P hint hD.1 hzero ⟨p, hmem hD, q, hq, Ne.symm hqp⟩
    have hEB : E ∈ B := by
      refine ⟨hE, hD.2.1.trans hDE, fun z hz hzp => ?_⟩
      by_cases hz0 : z.1 = 0
      · exact hD.2.2 z ⟨hz.1, hcut ▸ ⟨hz.2, hz0⟩⟩ hzp
      · exact horder p hp z hz.1 (hp0 ▸ (hnonneg hE hz.2).lt_of_ne (Ne.symm hz0))
    obtain ⟨z, hz, hzD⟩ := Set.exists_of_ssubset hDE
    have hzp : 0 < z.1 := (hnonneg hE hz).lt_of_ne
      (fun h => hzD (hcut ▸ ⟨hz, h.symm⟩))
    exact ⟨E, ⟨hEB, z, hz, hzp⟩, hDE, huniq⟩
  have hmixed (D : Set LorentzPoint) (hD : D ∈ M) (hn : D ∉ C) :
      ∃ q ∈ D, q.1 = 0 ∧ q ≠ p := by
    by_contra he
    apply hn
    refine ⟨hD.1.1, hD.1.2.1, fun q hq hne => ?_⟩
    rw [roof_height_zero_base, roof_height_zero_base, hp0]
    exact (hnonneg hD.1.1 hq.2).lt_of_ne (fun h => he ⟨q, hq.2, h.symm, hne⟩)
  have hmixed_dim (D : Set LorentzPoint) (hD : D ∈ M) (hn : D ∉ C) :
      2 ≤ roofDimension D := by
    obtain ⟨q, hq, hq0, hqp⟩ := hmixed D hD hn
    obtain ⟨w, hw, hwp⟩ := hD.2
    let T : Set LorentzPoint := {z ∈ D | z.1 = 0}
    have hpT : p ∈ T := ⟨hmem hD.1, hp0⟩
    have hqT : q ∈ T := ⟨hq, hq0⟩
    have hT := roof_medial_bottom_face P hD.1.1 ⟨p, hpT⟩
    have hpt : ({p} : Set LorentzPoint) ⊂ T :=
      Set.ssubset_iff_subset_ne.mpr ⟨Set.singleton_subset_iff.mpr hpT,
        fun h => hqp (Set.mem_singleton_iff.mp (h.symm ▸ hqT))⟩
    have htd : T ⊂ D := Set.ssubset_iff_subset_ne.mpr
      ⟨fun _ h => h.1, fun h => hwp.ne' ((show w ∈ T from h.symm ▸ hw).2)⟩
    have h1 := medial_roof_dim_strict P (roof_vertex_is_medial P hp) hT hpt
    have h2 := medial_roof_dim_strict P hT hD.1.1 htd
    omega
  have hMt : (comparability M).IsTree := by
    apply comparability_tree_attach_leaves hCM hCt
    intro D hD hn
    obtain ⟨q, hq, hq0, hqp⟩ := hmixed D hD hn
    obtain ⟨w, hw, hwp⟩ := hD.2
    obtain ⟨E, hE, hED, huniq⟩ :=
      roof_mixed_lower_neighbor P hX hp hp0 hD.1.1 (hmem hD.1) hq hq0 hqp hw hwp
    refine ⟨E, hE, Or.inr hED, fun F hF hcmp => ?_⟩
    have hdim := hmixed_dim D hD hn
    rcases hcmp with hDF | hFD
    · exact ((medial_roof_dim_strict P hD.1.1 hF.1.1 hDF).not_ge
        ((medial_roof_dim_le_two P hF.1.1).trans hdim)).elim
    · have hFC : F ∈ C := by
        by_contra he
        exact ((medial_roof_dim_strict P hF.1.1 hD.1.1 hFD).not_ge
          ((medial_roof_dim_le_two P hD.1.1).trans (hmixed_dim F hF he)))
      exact huniq F hFC hFD.le
  apply comparability_tree_attach_leaves (show M ⊆ B from fun _ h => h.1) hMt
  intro D hD hn
  have hzero (z : LorentzPoint) (hz : z ∈ D) : z.1 = 0 :=
    le_antisymm (le_of_not_gt (fun h => hn ⟨hD, z, hz, h⟩)) (hnonneg hD.1 hz)
  obtain ⟨E, hE, hDE, huniq⟩ := hlift D hD hzero
  refine ⟨E, hE, Or.inl hDE, fun F hF hcmp => ?_⟩
  rcases hcmp with hDF | hFD
  · exact huniq F hF.1 hDF
  · have hdim := medial_roof_dim_strict P (roof_vertex_is_medial P hp) hF.1 hF.2.1
    have hdim' := medial_roof_dim_strict P hF.1 hD.1 hFD
    have hdim'' := medial_roof_dim_strict P hD.1 hE.1.1 hDE
    have hmax := medial_roof_dim_le_two P hE.1.1
    omega

private theorem medial_roof_links {X : Set Point} (P : FacetPresentation X)
    (hX : IsCompact X) (hconv : Convex ℝ X) (hint : (interior X).Nonempty) :
    ∃ base : Point, Set.InjOn (roofHeight base) ((roof P).extremePoints ℝ) ∧
      ∀ p ∈ (roof P).extremePoints ℝ, (ascendingSlice P p base).Nonempty →
        TreeOrCone {E ∈ medialRoofCells P | ({p} : Set LorentzPoint) ⊂ E ∧
          ∀ q ∈ cellVertices P E, q ≠ p → roofHeight base p < roofHeight base q} := by
  obtain ⟨base, hb, hinj, horder⟩ := roof_height_generic _ (roof_vertices_finite P)
    (Metric.ball 0 1) Metric.isOpen_ball (by simp)
  have hbase : ‖base‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hb
  refine ⟨base, hinj, fun p hp hn => Or.inl ?_⟩
  by_cases hp0 : p.1 = 0
  · exact roof_bottom_link_tree P hX hint hp hp0 base horder
  · exact roof_rising_tree P hX hp base hbase (Or.inl hp0)
      (roof_slice_nonempty_of_ascending P hn)

private theorem medial_sweep (V : Finset Point) (hV : (↑V : Set Point) ⊆ kleinSpace)
    (hint : (interior (convexHull ℝ (↑V : Set Point))).Nonempty) :
    let C := medialCells (convexHull ℝ (↑V : Set Point))
    ∃ (rank : Set Point → ℕ) (last : Set Point), last ∈ C ∧
      Set.InjOn rank C ∧ (∀ a ∈ C, rank a ≤ rank last) ∧
      ∀ a ∈ C, a ≠ last → TreeOrCone (laterLink C rank a) := by
  let X := convexHull ℝ (↑V : Set Point)
  have hX : IsCompact X := V.finite_toSet.isCompact_convexHull ℝ
  have hconv : Convex ℝ X := convex_convexHull ℝ _
  obtain ⟨P⟩ := facet_presentation V hV hint
  obtain ⟨base, hgen, hvert⟩ := medial_roof_links P hX hconv hint
  obtain ⟨v, rank, hinj, hv, hlt, heq⟩ := medial_roof_rank P hX base
  obtain ⟨p, hp, hpmed, hpmax⟩ := highest_roof_vertex_last P hX
    (hint.mono interior_subset) base hgen v rank hv hlt
  let f := medial_roof_order_iso P hX.isClosed hconv hint
  let a : medialRoofCells P := ⟨{p}, hpmed⟩
  refine ⟨transportRank f rank, f a, (f a).prop, ?_, ?_, ?_⟩
  · intro D hD E hE h
    let d := f.symm ⟨D, hD⟩
    let e := f.symm ⟨E, hE⟩
    have hd : f d = ⟨D, hD⟩ := f.apply_symm_apply _
    have he : f e = ⟨E, hE⟩ := f.apply_symm_apply _
    have hde : rank d = rank e := by
      rw [← transportRank_apply f rank d, ← transportRank_apply f rank e, hd, he]
      exact h
    have hde' : d = e := Subtype.ext (hinj d.prop e.prop hde)
    exact congrArg Subtype.val (hd.symm.trans ((congrArg f hde').trans he))
  · intro D hD
    let d := f.symm ⟨D, hD⟩
    have hd : f d = ⟨D, hD⟩ := f.apply_symm_apply _
    change transportRank f rank ((⟨D, hD⟩ : medialCells X).val) ≤ transportRank f rank (f a)
    rw [← hd, transportRank_apply, transportRank_apply]
    by_cases he : d.val = {p}
    · exact (congrArg rank he).le
    · exact (hpmax d d.prop he).le
  · intro D hD hn
    let d := f.symm ⟨D, hD⟩
    have hd : f d = ⟨D, hD⟩ := f.apply_symm_apply _
    have hdn : d.val ≠ {p} := fun he =>
      hn (congrArg Subtype.val (hd.symm.trans (congrArg f (Subtype.ext he : d = a))))
    suffices H : TreeOrCone (laterLink (medialRoofCells P) rank d) by
      have H' := treeOrCone_map (laterLinkOrderIso f rank d) H
      simpa only [hd] using H'
    by_cases h₂ : roofDimension d.val = 2
    · have he : laterLink (medialRoofCells P) rank d =
          {E ∈ medialRoofCells P | E ⊂ d.val ∧ v d ∉ E} :=
        Set.ext (polygon_later_link_iff P base v rank hgen hv hlt heq d.prop h₂)
      rw [he]
      exact Or.inl (polygon_boundary_tree P hX base hgen d.prop h₂ (hv d d.prop).1 (hv d d.prop).2)
    have h₁ : roofDimension d.val ≤ 1 := by
      have hh := medial_roof_dim_le_two P d.prop
      omega
    rcases medial_roof_small_cell P hX base hgen d.prop h₁ with
      ⟨q, hq, hqD⟩ | ⟨q, r, hqr, hhigh⟩
    · have he : laterLink (medialRoofCells P) rank ({q} : Set LorentzPoint) =
          {E ∈ medialRoofCells P | ({q} : Set LorentzPoint) ⊂ E ∧
            ∀ z ∈ cellVertices P E, z ≠ q → roofHeight base q < roofHeight base z} :=
        Set.ext (vertex_later_link_iff P base v rank hgen hv hlt heq hq.1)
      change TreeOrCone (laterLink (medialRoofCells P) rank d.val)
      rw [hqD, he]
      apply hvert q hq.1
      apply (roof_ascending_slice_nonempty P base (extremePoints_subset hq.1)).mpr
      refine ⟨p, extremePoints_subset hp, ?_⟩
      have hqp : q ≠ p := fun h => hdn (hqD.trans (congrArg (fun x => ({x} : Set LorentzPoint)) h))
      have hvq : v ({q} : Set LorentzPoint) = q := (hv _ (roof_vertex_is_medial P hq.1)).1.2
      have hvp : v ({p} : Set LorentzPoint) = p := (hv _ hpmed).1.2
      rcases lt_trichotomy (roofHeight base q) (roofHeight base p) with hh | hh | hh
      · exact hh
      · exact (hqp (hgen hq.1 hp hh)).elim
      · have hh' := hlt _ hpmed _ (roof_vertex_is_medial P hq.1) (by simpa [hvp, hvq] using hh)
        exact (hh'.asymm (hqD ▸ hpmax d d.prop hdn)).elim
    · exact two_vertex_later_link_cone P base v rank hv hlt heq d.prop hqr hhigh

theorem collapse_medial (V : Finset Point) (hV : (↑V : Set Point) ⊆ kleinSpace)
    (hint : (interior (convexHull ℝ (↑V : Set Point))).Nonempty) :
    Collapsible (barycentricSimplices (medialCells (convexHull ℝ (↑V : Set Point)))) := by
  obtain ⟨rank, last, hlast, hinj, hmax, hlinks⟩ := medial_sweep V hV hint
  exact sweep_collapsible _ rank last (medial_cells_finite V) hlast hinj hmax hlinks

end
end OMA.Medial

open OMA.S_mo_10031 in
theorem OMA.solution : type_of% @OMA.S_mo_10031.main := by
  exact OMA.Medial.collapse_medial
