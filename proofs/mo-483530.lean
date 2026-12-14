import OMAStatements.S_mo_483530

open CategoryTheory SimpleGraph

universe u

namespace MO483530

private abbrev endComponent {V : Type u} {G : SimpleGraph V} (e : G.end)
    (K : Finset V) : G.ComponentCompl (K : Set V) :=
  e.1 (Opposite.op K)

private theorem endComponent_hom {V : Type u} {G : SimpleGraph V} (e : G.end)
    {K L : Finset V} (h : K ⊆ L) :
    (endComponent e L).hom (show (K : Set V) ⊆ L from h) = endComponent e K :=
  e.2 (opHomOfLE h)

private theorem endComponent_infinite {V : Type u} {G : SimpleGraph V} (e : G.end)
    (K : Finset V) : (endComponent e K).supp.Infinite :=
  (endComponent e K).infinite_iff_in_all_ranges.mpr
    fun L h => ⟨endComponent e L, endComponent_hom e h⟩

private def pullDeletion {V : Type u} {G : SimpleGraph V} (φ : G ≃g G)
    (K : Finset V) : Finset V :=
  K.map φ.toEquiv.symm.toEmbedding

private theorem mem_pullDeletion {V : Type u} {G : SimpleGraph V} (φ : G ≃g G)
    (K : Finset V) (x : V) : x ∈ pullDeletion φ K ↔ φ x ∈ K := by
  simp [pullDeletion, Finset.mem_map_equiv]

private def complementIso {V : Type u} {G : SimpleGraph V} (φ : G ≃g G)
    (K : Finset V) : G.induce (↑(pullDeletion φ K) : Set V)ᶜ ≃g G.induce (K : Set V)ᶜ where
  toEquiv := φ.toEquiv.subtypeEquiv fun x => not_congr (mem_pullDeletion φ K x)
  map_rel_iff' := φ.map_rel_iff'

private def translateEnd {V : Type u} {G : SimpleGraph V} (φ : G ≃g G) (e : G.end) :
    G.end := by
  refine ⟨fun K => (complementIso φ K.unop).connectedComponentEquiv
    (endComponent e (pullDeletion φ K.unop)), ?_⟩
  intro L K f
  have h : K.unop ⊆ L.unop := le_of_op_hom f
  have hp : pullDeletion φ K.unop ⊆ pullDeletion φ L.unop := Finset.map_subset_map.mpr h
  obtain ⟨v, hv, he⟩ := (endComponent e (pullDeletion φ L.unop)).exists_eq_mk
  have he' : G.componentComplMk (Set.notMem_subset hp hv) = endComponent e (pullDeletion φ K.unop) := by
    rw [← endComponent_hom e hp, ← he]
    rfl
  change ComponentCompl.hom (show (K.unop : Set V) ⊆ L.unop from h)
      ((complementIso φ L.unop).connectedComponentEquiv (endComponent e (pullDeletion φ L.unop))) =
    (complementIso φ K.unop).connectedComponentEquiv (endComponent e (pullDeletion φ K.unop))
  rw [← he, ← he']
  rfl

private theorem mem_translateEnd {V : Type u} {G : SimpleGraph V} (φ : G ≃g G)
    {e : G.end} {K : Finset V} {v : V} (h : v ∈ endComponent e (pullDeletion φ K)) :
    φ v ∈ endComponent (translateEnd φ e) K := by
  obtain ⟨hv, he⟩ := h
  refine ⟨fun hvK => hv ((mem_pullDeletion φ K v).mpr hvK), ?_⟩
  change _ = (complementIso φ K).connectedComponentEquiv (endComponent e (pullDeletion φ K))
  rw [← he]
  rfl

private theorem walk_mem_component {V : Type u} {G : SimpleGraph V} {K : Set V}
    {C : G.ComponentCompl K} {x y : V} (p : G.Walk x y) (hx : x ∈ C)
    (hp : ∀ v ∈ p.support, v ∉ K) : y ∈ C := by
  induction p with
  | nil => exact hx
  | @cons x z y adj p ih =>
    have hp' : ∀ v ∈ p.support, v ∉ K := fun v hv =>
      hp v (List.mem_cons_of_mem _ hv)
    exact ih (C.mem_of_adj x z hx (hp' z p.start_mem_support) adj) hp'

/-- Finitely many vertices lie in a finite union of walks from a common base vertex. -/
private theorem finite_walk_hull {V : Type u} {G : SimpleGraph V} (hG : G.Connected)
    (a : V) (F : Finset V) : ∃ K : Finset V, a ∈ K ∧ F ⊆ K ∧
      ∀ x ∈ K, ∃ p : G.Walk a x, ∀ v ∈ p.support, v ∈ K := by
  classical
  let p : (x : V) → G.Walk a x := fun x => Classical.choice (hG.preconnected a x)
  let K := insert a (F.biUnion fun x => (p x).support.toFinset)
  have hmem {x v} (hx : x ∈ F) (hv : v ∈ (p x).support) : v ∈ K :=
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x, hx, List.mem_toFinset.mpr hv⟩)
  refine ⟨K, Finset.mem_insert_self _ _, fun x hx => hmem hx (p x).end_mem_support, ?_⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ⟨.nil, by simp [K]⟩
  · obtain ⟨y, hy, hx⟩ := Finset.mem_biUnion.mp hx
    let hx' : x ∈ (p y).support := List.mem_toFinset.mp hx
    exact ⟨(p y).takeUntil x hx', fun v hv => hmem hy ((p y).support_takeUntil_subset_support hx' hv)⟩

private def leftIso {H : Type u} [Group H] {G : SimpleGraph H}
    (hG : ∀ g x y : H, G.Adj x y ↔ G.Adj (g * x) (g * y)) (g : H) : G ≃g G where
  toEquiv := Equiv.mulLeft g
  map_rel_iff' := fun {x y} => (hG g x y).symm

/-- Only finitely many left translations of a finite union of walks hit a given finite set. -/
private theorem exists_translate_into {H : Type u} [Group H] {G : SimpleGraph H}
    (hc : G.Connected) (hG : ∀ g x y : H, G.Adj x y ↔ G.Adj (g * x) (g * y))
    {K : Finset H} {C : G.ComponentCompl (K : Set H)} (hC : C.supp.Infinite)
    (F : Finset H) : ∃ g : H, ∀ x ∈ F, g * x ∈ C := by
  classical
  obtain ⟨P, _, hFP, hP⟩ := finite_walk_hull hc 1 F
  let bad := (K ×ˢ P).image fun pair => pair.1 * pair.2⁻¹
  obtain ⟨g, hg, hgbad⟩ := hC.exists_notMem_finset bad
  have havoid (x : H) (hx : x ∈ P) : g * x ∉ K := by
    intro h
    apply hgbad
    exact Finset.mem_image.mpr ⟨(g * x, x), Finset.mem_product.mpr ⟨h, hx⟩, by simp⟩
  refine ⟨g, fun x hx => ?_⟩
  obtain ⟨p, hp⟩ := hP x (hFP hx)
  let φ := leftIso hG g
  have hg' : φ.toHom 1 ∈ C := by
    change g * 1 ∈ C
    rw [mul_one]
    exact hg
  change φ.toHom x ∈ C
  refine walk_mem_component (p.map φ.toHom) hg' ?_
  intro v hv
  rw [Walk.support_map] at hv
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
  exact havoid t (hp t ht)

/-- A component avoiding a second deletion is contained in the component there of any of its vertices. -/
private theorem component_subset_of_avoids {V : Type u} {G : SimpleGraph V} {K L : Set V}
    {D : G.ComponentCompl L} {C : G.ComponentCompl K} {a : V} (haD : a ∈ D) (haC : a ∈ C)
    (havoid : ∀ v ∈ D, v ∉ K) : (D : Set V) ⊆ C := by
  classical
  intro b hb
  obtain ⟨ha, hamk⟩ := haD
  obtain ⟨hb, hbmk⟩ := hb
  obtain ⟨p⟩ := ConnectedComponent.eq.mp (hamk.trans hbmk.symm)
  let inclusion := (SimpleGraph.Embedding.induce (G := G) Lᶜ).toHom
  change inclusion ⟨b, hb⟩ ∈ C
  have haC' : inclusion ⟨a, ha⟩ ∈ C := haC
  refine walk_mem_component (p.map inclusion) haC' ?_
  intro v hv
  rw [Walk.support_map] at hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  have hreach := ((p.takeUntil w hw).reachable)
  exact havoid w.1 ⟨w.2, (ConnectedComponent.eq.mpr hreach).symm.trans hamk⟩

end MO483530

open MO483530

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483530.main) := by
  classical
  rintro ⟨H, groupH, G, hc, hG, hInfinite, hIsolated⟩
  let _ : Group H := groupH
  let _ : Infinite G.end := hInfinite
  let e : Fin 3 → G.end := fun i => Infinite.natEmbedding G.end i.val
  have he : Function.Injective e := fun _ _ h =>
    Fin.ext ((Infinite.natEmbedding G.end).injective h)
  choose cut hcut using fun i : Fin 3 => hIsolated (e i)
  let F : Finset H := Finset.univ.biUnion cut
  obtain ⟨K, hOne, hFK, hK⟩ := finite_walk_hull hc 1 F
  have hcutK (i : Fin 3) : cut i ⊆ K := fun x hx =>
    hFK (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)
  have isolatedAt (i : Fin 3) (d : G.end)
      (hd : endComponent d K = endComponent (e i) K) : d = e i := by
    apply hcut i d
    change endComponent d (cut i) = endComponent (e i) (cut i)
    rw [← endComponent_hom d (hcutK i), ← endComponent_hom (e i) (hcutK i), hd]
  have hDistinct : Function.Injective (fun i => endComponent (e i) K) :=
    fun _ j h => he (isolatedAt j _ h)
  choose v hv using fun i : Fin 3 => (endComponent (e i) K).nonempty
  let F' : Finset H := K ∪ Finset.univ.image v
  obtain ⟨g, hg⟩ := exists_translate_into hc hG (endComponent_infinite (e 0) K) F'
  let φ := leftIso hG g
  let L := K.map φ.toEquiv.toEmbedding
  have hPull : pullDeletion φ L = K := by
    ext x
    rw [mem_pullDeletion, Finset.mem_map_equiv]
    exact Iff.of_eq (congrArg (· ∈ K) (φ.toEquiv.symm_apply_apply x))
  let shifted : Fin 3 → G.end := fun i => translateEnd φ (e i)
  have hShiftDistinct : Function.Injective (fun i => endComponent (shifted i) L) := by
    intro i j h
    change (complementIso φ L).connectedComponentEquiv (endComponent (e i) (pullDeletion φ L)) =
      (complementIso φ L).connectedComponentEquiv (endComponent (e j) (pullDeletion φ L)) at h
    have h' := (complementIso φ L).connectedComponentEquiv.injective h
    rw [hPull] at h'
    exact hDistinct h'
  have hDisjoint (x : H) (hx : x ∈ K) : x ∉ (L : Set H) := by
    intro h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (show x ∈ L from h)
    exact ComponentCompl.notMem_of_mem (hg y (Finset.mem_union_left _ hy)) hx
  let D := G.componentComplMk (hDisjoint 1 hOne)
  have hKD (x : H) (hx : x ∈ K) : x ∈ D := by
    obtain ⟨p, hp⟩ := hK x hx
    exact walk_mem_component p (G.componentComplMk_mem (hDisjoint 1 hOne))
      fun y hy => hDisjoint y (hp y hy)
  have captured (i : Fin 3) (hi : endComponent (shifted i) L ≠ D) : shifted i = e 0 := by
    have avoids (x : H) (hx : x ∈ endComponent (shifted i) L) : x ∉ (K : Set H) := by
      intro hxK
      obtain ⟨_, hx⟩ := hx
      obtain ⟨_, hxD⟩ := hKD x hxK
      exact hi (hx.symm.trans hxD)
    have hWitness : v i ∈ endComponent (e i) (pullDeletion φ L) := by
      rw [hPull]
      exact hv i
    have hInside : (endComponent (shifted i) L : Set H) ⊆ endComponent (e 0) K :=
      component_subset_of_avoids (mem_translateEnd φ hWitness)
        (hg (v i) (Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ i)))) avoids
    apply isolatedAt 0
    let M := K ∪ L
    have hL : L ⊆ M := Finset.subset_union_right
    have hK' : K ⊆ M := Finset.subset_union_left
    have hSub := (endComponent (shifted i) M).subset_hom (show (L : Set H) ⊆ M from hL)
    rw [endComponent_hom (shifted i) hL] at hSub
    exact (endComponent_hom (shifted i) hK').symm.trans
      ((ComponentCompl.hom_eq_iff_le _ _ _).mpr (hSub.trans hInside))
  have impossible (i j : Fin 3) (hij : i ≠ j)
      (hi : endComponent (shifted i) L ≠ D) (hj : endComponent (shifted j) L ≠ D) : False :=
    hij (hShiftDistinct (congrArg (fun d => endComponent d L)
      ((captured i hi).trans (captured j hj).symm)))
  by_cases h0 : endComponent (shifted 0) L = D
  · have avoidsD (i : Fin 3) (hi : i ≠ 0) : endComponent (shifted i) L ≠ D :=
      fun h => hi (hShiftDistinct (h.trans h0.symm))
    exact impossible 1 2 (by decide) (avoidsD 1 (by decide)) (avoidsD 2 (by decide))
  · by_cases h1 : endComponent (shifted 1) L = D
    · exact impossible 0 2 (by decide) h0 (fun h => by
        have h' : (2 : Fin 3) = 1 := hShiftDistinct (h.trans h1.symm)
        exact (by decide : (2 : Fin 3) ≠ 1) h')
    · exact impossible 0 1 (by decide) h0 h1
