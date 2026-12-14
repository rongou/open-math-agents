import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R1_H2_R1

/-! In a minimal family of uncolourable selected triangles, every active link has at least
eight vertices. An eight-vertex link is Wagner and all its spokes have multiplicity three. -/

-- Reduction Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R1.H2.R1.H1.R1 of step Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R1.H2.R1.H1
-- Credit: @GlancerZ

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R1_H2_R1_H1_R1

open Finset SimpleGraph
open scoped Classical

-- Cut and finite-link arguments adapted from shawnveltman, PR #96830 (cubic_eq_wagner).

private theorem not_four_clique {V : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 4)
    {v a b c : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  classical
  apply hG {v, a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hva
    · exact hvb
    · exact hvc
    · exact hva.symm
    · exact (hxy rfl).elim
    · exact hab
    · exact hac
    · exact hvb.symm
    · exact hab.symm
    · exact (hxy rfl).elim
    · exact hbc
    · exact hvc.symm
    · exact hac.symm
    · exact hbc.symm
    · exact (hxy rfl).elim
  · have hv1 : v ∉ ({a, b, c} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hva.ne, hvb.ne, hvc.ne⟩
    have ha1 : a ∉ ({b, c} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab.ne, hac.ne⟩
    rw [card_insert_of_notMem hv1, card_insert_of_notMem ha1, card_pair hbc.ne]

private theorem nearBipartite_adapted {V : Type*} (L : SimpleGraph V)
    (h : (∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y → (x = a ∧ y = b) ∨ (x = b ∧ y = a))) (c : V → V → Bool) (hc : ∀ x y, c x y = c y x) :
    ∃ d : V → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y) := by
  obtain ⟨side,a,b,hs⟩ := h
  let d (x : V) := if side x = side a then !(c a b) else c a b
  refine ⟨d, ?_⟩
  intro x y hxy ⟨hx,hy⟩
  have hinj (i j r k : Bool) :
      (if i = r then !k else k) = (if j = r then !k else k) → i = j := by
    cases i <;> cases j <;> cases r <;> cases k <;> decide
  have he := hinj (side x) (side y) (side a) (c a b) (hx.trans hy.symm)
  have flip (k : Bool) : (!k) ≠ k := by cases k <;> decide
  rcases hs x y hxy he with ⟨hxa,hyb⟩ | ⟨hxb,hya⟩
  · have hx' := hx
    rw [show d x = !(c a b) by simp [d, hxa]] at hx'
    rw [hxa,hyb] at hx'
    exact flip _ hx'
  · have hy' := hy
    rw [show d y = !(c a b) by simp [d, hya]] at hy'
    rw [hxb,hya,hc b a] at hy'
    exact flip _ hy'

private theorem triangle_false {V : Type*} (L : SimpleGraph V) (hL : L.CliqueFree 3)
    {a b c : V} (hab : L.Adj a b) (hbc : L.Adj b c) (hac : L.Adj a c) : False := by
  classical
  apply hL {a,b,c}
  rw [is3Clique_triple_iff]
  exact ⟨hab, hac, hbc⟩

/-- A triangle-free graph with a vertex missing at most two other vertices
is bipartite after removing at most one edge. -/
private theorem nearBipartite_of_two_nonneighbors {V : Type*} [Fintype V]
    (L : SimpleGraph V) (hL : L.CliqueFree 3) (v : V)
    (hsmall : (insert v (L.neighborFinset v))ᶜ.card ≤ 2) : (∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y → (x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
  classical
  let T := (insert v (L.neighborFinset v))ᶜ
  let side (z : V) : Bool := decide (L.Adj v z)
  have internal (x y : V) (hxy : L.Adj x y) (hs : side x = side y) :
      x ∈ T ∧ y ∈ T := by
    have he : L.Adj v x ↔ L.Adj v y := by
      simpa [side] using congrArg (fun b : Bool => b = true) hs
    have hnx : ¬ L.Adj v x := fun h => triangle_false L hL h hxy (he.mp h)
    have hny : ¬ L.Adj v y := fun h => hnx (he.mpr h)
    have hxv : x ≠ v := fun h => hny (h ▸ hxy)
    have hyv : y ≠ v := fun h => hnx (by simpa [h] using hxy.symm)
    simpa [T, mem_compl, mem_insert, mem_neighborFinset, not_or] using
      And.intro (And.intro hxv hnx) (And.intro hyv hny)
  by_cases hex : ∃ a ∈ T, ∃ b ∈ T, L.Adj a b
  · obtain ⟨a,ha,b,hb,hab⟩ := hex
    have heq : ({a,b} : Finset V) = T := by
      apply eq_of_subset_of_card_le
      · simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨ha,hb⟩
      · calc T.card ≤ 2 := hsmall
             _ = ({a,b} : Finset V).card := by simp [hab.ne]
    refine ⟨side,a,b,?_⟩
    intro x y hxy hs
    obtain ⟨hx,hy⟩ := internal x y hxy hs
    rw [← heq] at hx hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (L.irrefl hxy).elim
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · exact (L.irrefl hxy).elim
  · refine ⟨side,v,v,?_⟩
    intro x y hxy hs
    obtain ⟨hx,hy⟩ := internal x y hxy hs
    exact False.elim (hex ⟨x,hx,y,hy,hxy⟩)

private theorem max_degree_four {V : Type*} [Fintype V] (hV : Fintype.card V = 8)
    (L : SimpleGraph V) (hL : L.CliqueFree 3) (hbad : ¬ (∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y → (x = a ∧ y = b) ∨ (x = b ∧ y = a)))
    (v : V) : L.degree v ≤ 4 := by
  classical
  by_contra! hd
  apply hbad
  apply nearBipartite_of_two_nonneighbors L hL v
  rw [card_compl, card_insert_of_notMem (L.notMem_neighborFinset_self v),
    card_neighborFinset_eq_degree, hV]
  omega

private theorem nearBipartite_of_outside_edge_cover {V : Type*} [Fintype V]
    (L : SimpleGraph V) (hL : L.CliqueFree 3) (v a b : V)
    (hcover : ∀ x y, x ∈ (insert v (L.neighborFinset v))ᶜ →
      y ∈ (insert v (L.neighborFinset v))ᶜ → L.Adj x y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)) : (∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y → (x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
  classical
  refine ⟨fun z => decide (L.Adj v z), a, b, ?_⟩
  intro x y hxy hs
  have he : L.Adj v x ↔ L.Adj v y := by
    simpa using congrArg (fun b : Bool => b = true) hs
  have hnx : ¬ L.Adj v x := fun h => triangle_false L hL h hxy (he.mp h)
  have hny : ¬ L.Adj v y := fun h => hnx (he.mpr h)
  have hxv : x ≠ v := fun h => hny (h ▸ hxy)
  have hyv : y ≠ v := fun h => hnx (by simpa [h] using hxy.symm)
  apply hcover x y _ _ hxy
  · simpa using And.intro hxv hnx
  · simpa using And.intro hyv hny

/-- The three nonneighbors of a degree-four vertex induce a path. -/
private theorem degree_four_complement_path {V : Type*} [Fintype V]
    (hV : Fintype.card V = 8) (L : SimpleGraph V) (hL : L.CliqueFree 3)
    (hbad : ¬ (∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y → (x = a ∧ y = b) ∨ (x = b ∧ y = a))) (v : V) (hv : L.degree v = 4) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (insert v (L.neighborFinset v))ᶜ = {a,b,c} ∧
      L.Adj a b ∧ L.Adj a c ∧ ¬ L.Adj b c := by
  classical
  have hcard : (insert v (L.neighborFinset v))ᶜ.card = 3 := by
    rw [card_compl, card_insert_of_notMem (L.notMem_neighborFinset_self v),
      card_neighborFinset_eq_degree, hV, hv]
  obtain ⟨a,b,c,hab,hac,hbc,hT⟩ := card_eq_three.mp hcard
  have near (p q : V)
      (hpq : ∀ x y, x ∈ ({a,b,c} : Finset V) → y ∈ ({a,b,c} : Finset V) →
        L.Adj x y → (x = p ∧ y = q) ∨ (x = q ∧ y = p)) : False := by
    apply hbad
    apply nearBipartite_of_outside_edge_cover L hL v p q
    simpa only [hT] using hpq
  by_cases eab : L.Adj a b <;> by_cases eac : L.Adj a c <;> by_cases ebc : L.Adj b c
  · exact (triangle_false L hL eab ebc eac).elim
  · exact ⟨a,b,c,hab,hac,hbc,hT,eab,eac,ebc⟩
  · refine ⟨b,a,c,hab.symm,hbc,hac,?_,eab.symm,ebc,eac⟩
    rw [hT]
    ext z
    simp only [mem_insert, mem_singleton]
    tauto
  · exfalso
    apply near a b
    intro x y hx hy hxy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (L.irrefl hxy).elim | exact (eac hxy).elim |
      exact (eac hxy.symm).elim | exact (ebc hxy).elim | exact (ebc hxy.symm).elim |
      exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
  · refine ⟨c,a,b,hac.symm,hbc.symm,hab,?_,eac.symm,ebc.symm,eab⟩
    rw [hT]
    ext z
    simp only [mem_insert, mem_singleton]
    tauto
  · exfalso
    apply near a c
    intro x y hx hy hxy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (L.irrefl hxy).elim | exact (eab hxy).elim |
      exact (eab hxy.symm).elim | exact (ebc hxy).elim | exact (ebc hxy.symm).elim |
      exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
  · exfalso
    apply near b c
    intro x y hx hy hxy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (L.irrefl hxy).elim | exact (eab hxy).elim |
      exact (eab hxy.symm).elim | exact (eac hxy).elim | exact (eac hxy.symm).elim |
      exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
  · exfalso
    apply near a a
    intro x y hx hy hxy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (L.irrefl hxy).elim | exact (eab hxy).elim |
      exact (eab hxy.symm).elim | exact (eac hxy).elim | exact (eac hxy.symm).elim |
      exact (ebc hxy).elim | exact (ebc hxy.symm).elim

-- The support of v consists of its other vertices in selected triangles.
private theorem triangle_at {n : ℕ} {G : SimpleGraph (Fin n)}
    {t : Finset (Fin n)} (ht : t ∈ G.cliqueFinset 3) {v : Fin n} (hv : v ∈ t) :
    ∃ x y : Fin n, x ≠ v ∧ y ≠ v ∧ x ≠ y ∧ t = {v,x,y} := by
  classical
  have hc := (G.mem_cliqueFinset_iff.mp ht).2
  have htwo : (t.erase v).card = 2 := by rw [card_erase_of_mem hv, hc]
  obtain ⟨x,y,hxy,h⟩ := card_eq_two.mp htwo
  have hx : x ∈ t.erase v := by rw [h]; simp
  have hy : y ∈ t.erase v := by rw [h]; simp
  exact ⟨x,y,(mem_erase.mp hx).1,(mem_erase.mp hy).1,hxy,by rw [← h,insert_erase hv]⟩

private theorem selected_pair {n : ℕ} {G : SimpleGraph (Fin n)} {t : Finset (Fin n)}
    (ht : t ∈ G.cliqueFinset 3) {x y : Fin n} (hx : x ∈ t) (hy : y ∈ t) (hne : x ≠ y) :
    s(x,y) ∈ t.sym2 ∩ G.edgeFinset := by
  classical
  exact mem_inter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hx,hy⟩,
    G.mem_edgeFinset.mpr ((G.mem_cliqueFinset_iff.mp ht).1 hx hy hne)⟩

private theorem selected_link_degree {n : ℕ} {G : SimpleGraph (Fin n)}
    {T : Finset (Finset (Fin n))} (hT : T ⊆ G.cliqueFinset 3)
    (v : Fin n) (S : Finset (Fin n))
    (hs : ∀ x, x ∈ S ↔ x ≠ v ∧ ∃ t ∈ T, v ∈ t ∧ x ∈ t)
    (L : SimpleGraph ↥S)
    (he : ∀ i j : ↥S, L.Adj i j ↔ i ≠ j ∧ ({v,i.val,j.val} : Finset (Fin n)) ∈ T)
    (i : ↥S) :
    L.degree i = (T.filter (fun t => s(v,i.val) ∈ t.sym2 ∩ G.edgeFinset)).card := by
  classical
  have hiv := ((hs i).mp i.property).1
  rw [← L.card_neighborFinset_eq_degree]
  apply card_bij (fun j _ => ({v,i.val,j.val} : Finset (Fin n)))
  · intro j hj
    obtain ⟨_,ht⟩ := (he i j).mp ((L.mem_neighborFinset ..).mp hj)
    exact mem_filter.mpr ⟨ht,selected_pair (hT ht) (by simp) (by simp) hiv.symm⟩
  · intro j hj k hk h
    have hji := ((he i j).mp ((L.mem_neighborFinset ..).mp hj)).1.symm
    have hkv := ((hs k).mp k.property).1
    have hjv := ((hs j).mp j.property).1
    have hm : j.val ∈ ({v,i.val,k.val} : Finset (Fin n)) := h ▸ (by simp : j.val ∈ ({v,i.val,j.val} : Finset (Fin n)))
    simp only [mem_insert,mem_singleton] at hm
    exact Subtype.ext ((hm.resolve_left hjv).resolve_left (fun h' => hji (Subtype.ext h')))
  · intro t ht
    obtain ⟨ht,hpair⟩ := mem_filter.mp ht
    obtain ⟨hv,hi⟩ := Finset.mk_mem_sym2_iff.mp (mem_inter.mp hpair).1
    obtain ⟨x,y,hx,hy,hxy,rfl⟩ := triangle_at (hT ht) hv
    simp only [mem_insert,mem_singleton] at hi
    rcases hi.resolve_left hiv with hix | hiy
    · subst x
      let j : ↥S := ⟨y,(hs y).mpr ⟨hy,_,ht,by simp,by simp⟩⟩
      exact ⟨j,(L.mem_neighborFinset ..).mpr ((he i j).mpr ⟨fun h => hxy (congrArg Subtype.val h),ht⟩), rfl⟩
    · subst y
      let j : ↥S := ⟨x,(hs x).mpr ⟨hx,_,ht,by simp,by simp⟩⟩
      have hset : ({v,i.val,x} : Finset (Fin n)) = {v,x,i.val} := by rw [Finset.pair_comm i.val x]
      exact ⟨j,(L.mem_neighborFinset ..).mpr ((he i j).mpr ⟨fun h => hxy (congrArg Subtype.val h).symm,hset.symm ▸ ht⟩),hset⟩

private theorem selected_link_triangle_free {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 4) {T : Finset (Finset (Fin n))} (hT : T ⊆ G.cliqueFinset 3)
    (v : Fin n) (S : Finset (Fin n))
    (hs : ∀ x, x ∈ S ↔ x ≠ v ∧ ∃ t ∈ T, v ∈ t ∧ x ∈ t)
    (L : SimpleGraph ↥S)
    (he : ∀ i j : ↥S, L.Adj i j ↔ i ≠ j ∧ ({v,i.val,j.val} : Finset (Fin n)) ∈ T) :
    L.CliqueFree 3 := by
  classical
  have spoke (i : ↥S) : G.Adj v i.val := by
    obtain ⟨hne,t,ht,hv,hi⟩ := (hs i).mp i.property
    exact (G.mem_cliqueFinset_iff.mp (hT ht)).1 hv hi hne.symm
  have rim (i j : ↥S) (h : L.Adj i j) : G.Adj i.val j.val := by
    obtain ⟨hne,ht⟩ := (he i j).mp h
    exact (G.mem_cliqueFinset_iff.mp (hT ht)).1 (by simp) (by simp) (fun x => hne (Subtype.ext x))
  intro t ht
  obtain ⟨a,b,c,hab,hac,hbc,_⟩ := SimpleGraph.is3Clique_iff.mp ht
  exact not_four_clique hG (spoke a) (spoke b) (spoke c) (rim a b hab) (rim a c hac) (rim b c hbc)

private theorem other_spoke {α : Type*} [DecidableEq α] (a x : α) (h : a ∈ s(a,x)) :
    Sym2.Mem.other' h = x := by
  rcases Sym2.eq_iff.mp (Sym2.other_spec' h) with ⟨_,h⟩ | ⟨h₁,h₂⟩
  · exact h
  · exact h₂.trans h₁

private theorem selected_link_no_cut {n : ℕ} {G : SimpleGraph (Fin n)}
    {T : Finset (Finset (Fin n))} (hT : T ⊆ G.cliqueFinset 3)
    (E : Finset (Fin n) → Finset (Sym2 (Fin n)))
    (hE : ∀ t, E t = t.sym2 ∩ G.edgeFinset)
    (hu : ¬ ∃ c : Sym2 (Fin n) → Bool, ∀ t ∈ T, ∃ a ∈ E t, ∃ b ∈ E t, c a ≠ c b)
    (hm : ∀ r ∈ T, ∃ c : Sym2 (Fin n) → Bool, ∀ t ∈ T.erase r, ∃ a ∈ E t, ∃ b ∈ E t, c a ≠ c b)
    (v : Fin n) (S : Finset (Fin n)) (hne : S.Nonempty)
    (hs : ∀ x, x ∈ S ↔ x ≠ v ∧ ∃ t ∈ T, v ∈ t ∧ x ∈ t)
    (L : SimpleGraph ↥S)
    (he : ∀ i j : ↥S, L.Adj i j ↔ i ≠ j ∧ ({v,i.val,j.val} : Finset (Fin n)) ∈ T) :
    ¬ (∃ (side : ↥S → Bool) (a b : ↥S), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
  classical
  intro cut
  obtain ⟨z,hz⟩ := hne
  obtain ⟨_,r,hr,hvr,_⟩ := (hs z).mp hz
  obtain ⟨old,hold⟩ := hm r hr
  obtain ⟨d,hd⟩ := nearBipartite_adapted L cut (fun x y => old s(x.val,y.val))
    (fun x y => congrArg old (Sym2.eq_swap))
  let c (e : Sym2 (Fin n)) : Bool := if h : v ∈ e then
    if h' : Sym2.Mem.other' h ∈ S then d ⟨_,h'⟩ else false else old e
  have spoke (x : ↥S) : c s(v,x.val) = d x := by simp [c,other_spoke,x.property]
  apply hu
  refine ⟨c,fun t ht => ?_⟩
  by_cases hv : v ∈ t
  · obtain ⟨x,y,hx,hy,hxy,rfl⟩ := triangle_at (hT ht) hv
    let i : ↥S := ⟨x,(hs x).mpr ⟨hx,_,ht,by simp,by simp⟩⟩
    let j : ↥S := ⟨y,(hs y).mpr ⟨hy,_,ht,by simp,by simp⟩⟩
    have hij : L.Adj i j := (he i j).mpr ⟨fun h => hxy (congrArg Subtype.val h),ht⟩
    have hvx : s(v,x) ∈ E {v,x,y} := by rw [hE]; exact selected_pair (hT ht) (by simp) (by simp) hx.symm
    have hvy : s(v,y) ∈ E {v,x,y} := by rw [hE]; exact selected_pair (hT ht) (by simp) (by simp) hy.symm
    have hxyE : s(x,y) ∈ E {v,x,y} := by rw [hE]; exact selected_pair (hT ht) (by simp) (by simp) hxy
    have hout : c s(x,y) = old s(x,y) := by simp [c,Sym2.mem_iff,hx.symm,hy.symm]
    have diag := hd i j hij
    change ¬ (d i = old s(x,y) ∧ d j = old s(x,y)) at diag
    by_cases hi : d i = old s(x,y)
    · refine ⟨_,hvy,_,hxyE,?_⟩
      rw [show c s(v,y) = d j from spoke j, hout]
      exact fun hj => diag ⟨hi,hj⟩
    · refine ⟨_,hvx,_,hxyE,?_⟩
      rw [show c s(v,x) = d i from spoke i, hout]
      exact hi
  · have htr : t ≠ r := fun h => hv (h ▸ hvr)
    obtain ⟨a,ha,b,hb,hab⟩ := hold t (mem_erase.mpr ⟨htr,ht⟩)
    have outside (e : Sym2 (Fin n)) (h : e ∈ E t) : c e = old e := by
      rw [hE] at h
      have miss : v ∉ e := fun hmem => hv (Finset.mem_sym2_iff.mp (mem_inter.mp h).1 v hmem)
      simp [c,miss]
    exact ⟨a,ha,b,hb,by rwa [outside a ha,outside b hb]⟩

private theorem small_link_order {V : Type*} [Fintype V] (v : V)
    (L : SimpleGraph V) (ht : L.CliqueFree 3)
    (hbad : ¬ (∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y → (x = a ∧ y = b) ∨ (x = b ∧ y = a))) (lo : ∀ x, 3 ≤ L.degree x) : 8 ≤ Fintype.card V := by
  classical
  have bound (x : V) : L.degree x + 4 ≤ Fintype.card V := by
    have h : ¬ (insert x (L.neighborFinset x))ᶜ.card ≤ 2 :=
      fun h => hbad (nearBipartite_of_two_nonneighbors L ht x h)
    rw [card_compl,card_insert_of_notMem (L.notMem_neighborFinset_self x),card_neighborFinset_eq_degree] at h
    omega
  by_contra! h
  have h7 : Fintype.card V = 7 := by have := bound v; have := lo v; omega
  have hc (x : V) : L.degree x = 3 := by have := bound x; have := lo x; omega
  have degree_sum := L.sum_degrees_eq_twice_card_edges
  simp only [hc,Finset.sum_const,Finset.card_univ,h7] at degree_sum
  change 21 = 2 * L.edgeFinset.card at degree_sum
  omega

private theorem cubic_of_eight {V : Type*} [Fintype V] (hV : Fintype.card V = 8)
    (L : SimpleGraph V) (ht : L.CliqueFree 3) (hbad : ¬ (∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y → (x = a ∧ y = b) ∨ (x = b ∧ y = a)))
    (lo : ∀ x, 3 ≤ L.degree x) (v : V) : L.degree v = 3 := by
  classical
  have hi := max_degree_four hV L ht hbad v
  by_contra h
  have hv : L.degree v = 4 := by have := lo v; omega
  obtain ⟨a,b,c,hab,hac,hbc,outside,eab,eac,_⟩ := degree_four_complement_path hV L ht hbad v hv
  have hat : a ∈ (insert v (L.neighborFinset v))ᶜ := by rw [outside]; simp
  have hva : ¬ L.Adj v a := fun e => mem_compl.mp hat (mem_insert_of_mem ((L.mem_neighborFinset ..).mpr e))
  obtain ⟨x,hxa,hxb,hxc⟩ : ∃ x, L.Adj a x ∧ x ≠ b ∧ x ≠ c := by
    by_contra! miss
    have sub : L.neighborFinset a ⊆ {b,c} := by
      intro x hx
      by_cases hxb : x = b
      · simp [hxb]
      · simp [miss x ((L.mem_neighborFinset ..).mp hx) hxb]
    have s := card_le_card sub
    rw [card_neighborFinset_eq_degree,card_pair hbc] at s
    have := lo a
    omega
  have hxv : x ≠ v := fun h => hva (h ▸ hxa.symm)
  have within (z : V) (hz : z ≠ v) (hn : ¬ L.Adj v z) : z = a ∨ z = b ∨ z = c := by
    have hz' : z ∈ (insert v (L.neighborFinset v))ᶜ := by simp [hz,hn]
    simpa only [outside,mem_insert,mem_singleton] using hz'
  have vx : L.Adj v x := by
    by_contra hn
    rcases within x hxv hn with ha | hb | hc
    · exact hxa.ne ha.symm
    · exact hxb hb
    · exact hxc hc
  have sub : L.neighborFinset x ⊆ {v,a} := by
    intro y hy
    have xy := (L.mem_neighborFinset ..).mp hy
    by_cases hyv : y = v
    · simp [hyv]
    have vy : ¬ L.Adj v y := fun vy => triangle_false L ht vx xy vy
    rcases within y hyv vy with hya | hyb | hyc
    · simp [hya]
    · exact (triangle_false L ht hxa (hyb ▸ xy) eab).elim
    · exact (triangle_false L ht hxa (hyc ▸ xy) eac).elim
  have s := card_le_card sub
  have hva' : v ≠ a := fun h => mem_compl.mp hat (h ▸ mem_insert_self ..)
  rw [card_neighborFinset_eq_degree,card_pair hva'] at s
  have := lo x
  omega

-- A chart fixes 0 and its three neighbours and the other two neighbours of 1.
-- The two remaining pairs and the six possible edges on 4,5,6,7 specify the graph.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem finite_cubic_cases :
    let pairTable (i : Fin 6) : Fin 8 × Fin 8 :=
      ![(4,5), (4,6), (4,7), (5,6), (5,7), (6,7)] i
    let pairMem (i : Fin 6) (j : Fin 8) : Bool :=
      j == (pairTable i).1 || j == (pairTable i).2
    let outer (i j : Fin 8) : Option (Fin 6) :=
      if i = 4 then (if j = 5 then some 0 else if j = 6 then some 1 else if j = 7 then some 2 else none)
      else if i = 5 then (if j = 6 then some 3 else if j = 7 then some 4 else none)
      else if i = 6 ∧ j = 7 then some 5 else none
    let edgeForward (r s : Fin 6) (m : Fin 64) (i j : Fin 8) : Bool :=
      if i = 0 then j == 1 || j == 2 || j == 3
      else if i = 1 then pairMem 0 j
      else if i = 2 then pairMem r j
      else if i = 3 then pairMem s j
      else match outer i j with
        | none => false
        | some k => m.val.testBit k.val
    let adj (r s : Fin 6) (m : Fin 64) (i j : Fin 8) : Bool :=
      edgeForward r s m i j || edgeForward r s m j i
    ∀ (r s : Fin 6) (m : Fin 64),
      (∀ i : Fin 8, ((List.finRange 8).filter (adj r s m i)).length = 3) →
      (∀ i j k : Fin 8, ¬ (adj r s m i j = true ∧ adj r s m i k = true ∧ adj r s m j k = true)) →
      (∃ p : Fin 8 → Fin 8, Function.Injective p ∧ ∀ i j, adj r s m (p i) (p j) = true ↔
        j = i + 1 ∨ i = j + 1 ∨ j = i + 4) ∨
      ∃ p : Fin 8 → Bool, ∀ i j, adj r s m i j = true → p i ≠ p j := by
  let pairTable (i : Fin 6) : Fin 8 × Fin 8 :=
    ![(4,5), (4,6), (4,7), (5,6), (5,7), (6,7)] i

  let pairMem (i : Fin 6) (j : Fin 8) : Bool :=
    j == (pairTable i).1 || j == (pairTable i).2

  let outer (i j : Fin 8) : Option (Fin 6) :=
    if i = 4 then (if j = 5 then some 0 else if j = 6 then some 1 else if j = 7 then some 2 else none)
    else if i = 5 then (if j = 6 then some 3 else if j = 7 then some 4 else none)
    else if i = 6 ∧ j = 7 then some 5 else none

  let edgeForward (r s : Fin 6) (m : Fin 64) (i j : Fin 8) : Bool :=
    if i = 0 then j == 1 || j == 2 || j == 3
    else if i = 1 then pairMem 0 j
    else if i = 2 then pairMem r j
    else if i = 3 then pairMem s j
    else match outer i j with
      | none => false
      | some k => m.val.testBit k.val

  let adj (r s : Fin 6) (m : Fin 64) (i j : Fin 8) : Bool :=
    edgeForward r s m i j || edgeForward r s m j i

  let cubic (r s : Fin 6) (m : Fin 64) : Prop :=
    ∀ i : Fin 8, ((List.finRange 8).filter (adj r s m i)).length = 3


  let triangleFree (r s : Fin 6) (m : Fin 64) : Prop :=
    ∀ i j k : Fin 8, ¬ (adj r s m i j = true ∧ adj r s m i k = true ∧ adj r s m j k = true)


  let code (r s : Fin 6) (m : Fin 64) : ℕ := 384 * r.val + 64 * s.val + m.val

  let witness : ℕ → Option (Sum (Fin 8 → Fin 8) (Fin 8 → Bool)) := fun
    | 628 => some (.inr ![false,true,true,true,false,false,false,true])
    | 684 => some (.inl ![0,2,6,5,1,4,7,3])
    | 732 => some (.inl ![0,1,5,6,2,4,7,3])
    | 1010 => some (.inl ![0,2,7,5,1,4,6,3])
    | 1066 => some (.inr ![false,true,true,true,false,false,true,false])
    | 1114 => some (.inl ![0,1,5,7,2,4,6,3])
    | 1268 => some (.inr ![false,true,true,true,false,false,false,true])
    | 1330 => some (.inl ![0,2,6,4,1,5,7,3])
    | 1494 => some (.inl ![0,1,4,6,2,5,7,3])
    | 1644 => some (.inl ![0,2,7,4,1,5,6,3])
    | 1706 => some (.inr ![false,true,true,true,false,false,true,false])
    | 1870 => some (.inl ![0,1,4,7,2,5,6,3])
    | 2012 => some (.inl ![0,1,5,6,3,4,7,2])
    | 2074 => some (.inl ![0,1,5,7,3,4,6,2])
    | 2134 => some (.inl ![0,1,4,6,3,5,7,2])
    | 2190 => some (.inl ![0,1,4,7,3,5,6,2])
    | _ => none


  let validated (r s : Fin 6) (m : Fin 64) : Bool :=
    match witness (code r s m) with
    | none => false
    | some (.inl f) => decide ((∀ i j : Fin 8, f i = f j → i = j) ∧
        ∀ i j : Fin 8, adj r s m (f i) (f j) = true ↔ j = i + 1 ∨ i = j + 1 ∨ j = i + 4)
    | some (.inr p) => decide (∀ i j : Fin 8, adj r s m i j = true → p i ≠ p j)

  have finRangeEight : List.finRange 8 = [0,1,2,3,4,5,6,7] := by decide

  have toNat_bit (b : Bool) : (if b then (1 : ℕ) else 0) = b.toNat := by
    cases b <;> rfl



  have degreeAt4 (r s : Fin 6) (m : Fin 64) :
      ((List.finRange 8).filter (adj r s m 4)).length =
        (pairMem r 4).toNat + (pairMem s 4).toNat + 1 + (m.val.testBit 0).toNat + (m.val.testBit 1).toNat + (m.val.testBit 2).toNat := by
    rw [← List.countP_eq_length_filter, finRangeEight]
    simp only [List.countP_cons, List.countP_nil, toNat_bit,
      adj, edgeForward]
    simp [outer, pairTable, pairMem]
    omega

  have degreeAt5 (r s : Fin 6) (m : Fin 64) :
      ((List.finRange 8).filter (adj r s m 5)).length =
        (pairMem r 5).toNat + (pairMem s 5).toNat + 1 + (m.val.testBit 0).toNat + (m.val.testBit 3).toNat + (m.val.testBit 4).toNat := by
    rw [← List.countP_eq_length_filter, finRangeEight]
    simp only [List.countP_cons, List.countP_nil, toNat_bit,
      adj, edgeForward]
    simp [outer, pairTable, pairMem]
    omega

  have degreeAt6 (r s : Fin 6) (m : Fin 64) :
      ((List.finRange 8).filter (adj r s m 6)).length =
        (pairMem r 6).toNat + (pairMem s 6).toNat + (m.val.testBit 1).toNat + (m.val.testBit 3).toNat + (m.val.testBit 5).toNat := by
    rw [← List.countP_eq_length_filter, finRangeEight]
    simp only [List.countP_cons, List.countP_nil, toNat_bit,
      adj, edgeForward]
    simp [outer, pairTable, pairMem]
    omega

  have degreeAt7 (r s : Fin 6) (m : Fin 64) :
      ((List.finRange 8).filter (adj r s m 7)).length =
        (pairMem r 7).toNat + (pairMem s 7).toNat + (m.val.testBit 2).toNat + (m.val.testBit 4).toNat + (m.val.testBit 5).toNat := by
    rw [← List.countP_eq_length_filter, finRangeEight]
    simp only [List.countP_cons, List.countP_nil, toNat_bit,
      adj, edgeForward]
    simp [outer, pairTable, pairMem]
    omega

  let variableCubic (r s : Fin 6) (m : Fin 64) : Prop :=
      (pairMem r 4).toNat + (pairMem s 4).toNat + 1 + (m.val.testBit 0).toNat + (m.val.testBit 1).toNat + (m.val.testBit 2).toNat = 3 ∧
      (pairMem r 5).toNat + (pairMem s 5).toNat + 1 + (m.val.testBit 0).toNat + (m.val.testBit 3).toNat + (m.val.testBit 4).toNat = 3 ∧
      (pairMem r 6).toNat + (pairMem s 6).toNat + (m.val.testBit 1).toNat + (m.val.testBit 3).toNat + (m.val.testBit 5).toNat = 3 ∧
      (pairMem r 7).toNat + (pairMem s 7).toNat + (m.val.testBit 2).toNat + (m.val.testBit 4).toNat + (m.val.testBit 5).toNat = 3

  letI degreesDec (r s : Fin 6) (m : Fin 64) : Decidable (variableCubic r s m) := by
    unfold variableCubic
    infer_instance

  -- The four outside vertices receive six spokes in total, leaving three
  -- edges among themselves. No pair selected by spoke 1, 2 or 3 is an edge.
  let weight (m : Fin 64) :=
    (m.val.testBit 0).toNat + (m.val.testBit 1).toNat + (m.val.testBit 2).toNat +
    (m.val.testBit 3).toNat + (m.val.testBit 4).toNat + (m.val.testBit 5).toNat
  have pairWeight : ∀ r : Fin 6, (pairMem r 4).toNat + (pairMem r 5).toNat +
      (pairMem r 6).toNat + (pairMem r 7).toNat = 2 := by decide +kernel
  have totalWeight (r s : Fin 6) (m : Fin 64) (h : variableCubic r s m) : weight m = 3 := by
    obtain ⟨h4,h5,h6,h7⟩ := h
    have pr := pairWeight r
    have ps := pairWeight s
    dsimp only [weight]
    omega
  have outside : ∀ i : Fin 6, 4 ≤ (pairTable i).1.val := by decide +kernel
  have edgeAt (r s : Fin 6) (m : Fin 64) (k : Fin 6) (hk : m.val.testBit k.val = true) :
      adj r s m (pairTable k).1 (pairTable k).2 = true := by
    let a := (pairTable k).1
    let b := (pairTable k).2
    have ha := outside k
    change 4 ≤ a.val at ha
    have a0 : a ≠ 0 := by intro h; rw [h] at ha; omega
    have a1 : a ≠ 1 := by intro h; rw [h] at ha; omega
    have a2 : a ≠ 2 := by intro h; rw [h] at ha; omega
    have a3 : a ≠ 3 := by intro h; rw [h] at ha; omega
    have found : ∀ k : Fin 6, outer (pairTable k).1 (pairTable k).2 = some k := by decide +kernel
    have front : edgeForward r s m a b = true := by
      simp only [edgeForward,a0,a1,a2,a3,if_false]
      change (match outer (pairTable k).1 (pairTable k).2 with | none => false | some z => m.val.testBit z.val) = true
      rw [found]
      exact hk
    change (edgeForward r s m a b || edgeForward r s m b a) = true
    simp only [front, Bool.true_or]
  have triangleBits (r s : Fin 6) (m : Fin 64) (ht : triangleFree r s m) :
      m.val.testBit 0 = false ∧ m.val.testBit r.val = false ∧ m.val.testBit s.val = false := by
    have unselected (k : Fin 6) (i : Fin 8)
        (row : ∀ j, pairMem k j = true → adj r s m i j = true) : m.val.testBit k.val = false := by
      cases hk : m.val.testBit k.val with
      | false => rfl
      | true =>
        exact (ht i (pairTable k).1 (pairTable k).2 ⟨row _ (by simp [pairMem]),
          row _ (by simp [pairMem]),edgeAt r s m k hk⟩).elim
    refine ⟨unselected 0 1 ?_, unselected r 2 ?_, unselected s 3 ?_⟩
    all_goals intro j h; simp [adj,edgeForward,h]
  have checkModelCandidates : ∀ m : Fin 64, weight m = 3 → m.val.testBit 0 = false →
      ¬ (m.val.testBit 1 = true ∧ m.val.testBit 2 = true ∧ m.val.testBit 5 = true) →
      ¬ (m.val.testBit 3 = true ∧ m.val.testBit 4 = true ∧ m.val.testBit 5 = true) →
      ∀ r : Fin 6, m.val.testBit r.val = false → ∀ s : Fin 6, m.val.testBit s.val = false →
      variableCubic r s m → validated r s m = true := by
    decide

  have checkModel (r s : Fin 6) (m : Fin 64)
      (hc : cubic r s m) (ht : triangleFree r s m) : validated r s m = true := by
    have d4 := (degreeAt4 r s m).symm.trans (hc 4)
    have d5 := (degreeAt5 r s m).symm.trans (hc 5)
    have d6 := (degreeAt6 r s m).symm.trans (hc 6)
    have d7 := (degreeAt7 r s m).symm.trans (hc 7)
    have degrees : variableCubic r s m := ⟨d4,d5,d6,d7⟩
    obtain ⟨h0,hr,hs⟩ := triangleBits r s m ht
    have t467 : ¬ (m.val.testBit 1 = true ∧ m.val.testBit 2 = true ∧ m.val.testBit 5 = true) := by
      rintro ⟨x,y,z⟩
      exact ht 4 6 7 ⟨edgeAt r s m 1 x,edgeAt r s m 2 y,edgeAt r s m 5 z⟩
    have t567 : ¬ (m.val.testBit 3 = true ∧ m.val.testBit 4 = true ∧ m.val.testBit 5 = true) := by
      rintro ⟨x,y,z⟩
      exact ht 5 6 7 ⟨edgeAt r s m 3 x,edgeAt r s m 4 y,edgeAt r s m 5 z⟩
    exact checkModelCandidates m (totalWeight r s m degrees) h0 t467 t567 r hr s hs degrees

  change ∀ (r s : Fin 6) (m : Fin 64),
      (∀ i : Fin 8, ((List.finRange 8).filter (adj r s m i)).length = 3) →
      (∀ i j k : Fin 8, ¬ (adj r s m i j = true ∧ adj r s m i k = true ∧ adj r s m j k = true)) →
      (∃ p : Fin 8 → Fin 8, Function.Injective p ∧ ∀ i j, adj r s m (p i) (p j) = true ↔
        j = i + 1 ∨ i = j + 1 ∨ j = i + 4) ∨
      ∃ p : Fin 8 → Bool, ∀ i j, adj r s m i j = true → p i ≠ p j
  intro r s m hc ht
  have hw := checkModel r s m hc ht
  unfold validated at hw
  split at hw
  · contradiction
  · rename_i p hp
    have hp := of_decide_eq_true hw
    exact Or.inl ⟨p,hp.1,hp.2⟩
  · rename_i p hp
    exact Or.inr ⟨p,of_decide_eq_true hw⟩

-- Encoding the six possible exterior edges uses six Boolean values.
private theorem six_bit_mask (p : Fin 6 → Bool) :
    ∃ m : Fin 64, ∀ k, m.val.testBit k.val = p k := by
  let pack (a b c d e f : Bool) : Fin 64 := Fin.ofNat 64
    (a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*f.toNat)
  have checked : ∀ a b c d e f : Bool,
      (pack a b c d e f).val.testBit 0 = a ∧ (pack a b c d e f).val.testBit 1 = b ∧
      (pack a b c d e f).val.testBit 2 = c ∧ (pack a b c d e f).val.testBit 3 = d ∧
      (pack a b c d e f).val.testBit 4 = e ∧ (pack a b c d e f).val.testBit 5 = f := by
    decide +kernel
  have h := checked (p 0) (p 1) (p 2) (p 3) (p 4) (p 5)
  refine ⟨pack (p 0) (p 1) (p 2) (p 3) (p 4) (p 5),?_⟩
  intro k
  fin_cases k
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2

private theorem canonical_chart {V : Type*} [Fintype V] (hV : Fintype.card V = 8)
    (L : SimpleGraph V) (hL : L.CliqueFree 3) (hc : ∀ v : V, L.degree v = 3) :
    ∃ f : Fin 8 ≃ V,
      (∀ j, L.Adj (f 0) (f j) ↔ j = 1 ∨ j = 2 ∨ j = 3) ∧
      ∀ j, L.Adj (f 1) (f j) ↔ j = 0 ∨ j = 4 ∨ j = 5 := by
  obtain ⟨o⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hN0c : (L.neighborFinset o).card = 3 := (L.card_neighborFinset_eq_degree o).trans (hc o)
  obtain ⟨a,b,c,hab,hac,hbc,hN0⟩ := Finset.card_eq_three.mp hN0c
  have oa : L.Adj o a := (L.mem_neighborFinset o a).mp (by rw [hN0]; simp)
  have ob : L.Adj o b := (L.mem_neighborFinset o b).mp (by rw [hN0]; simp)
  have oc : L.Adj o c := (L.mem_neighborFinset o c).mp (by rw [hN0]; simp)
  have ho : o ∈ L.neighborFinset a := (L.mem_neighborFinset a o).mpr oa.symm
  have hN1c : ((L.neighborFinset a).erase o).card = 2 := by
    rw [card_erase_of_mem ho, L.card_neighborFinset_eq_degree, hc]
  obtain ⟨d,e,hde,hN1erase⟩ := card_eq_two.mp hN1c
  have hN1 : L.neighborFinset a = {o,d,e} := by rw [← insert_erase ho, hN1erase]
  have hdm : d ∈ (L.neighborFinset a).erase o := by rw [hN1erase]; simp
  have hem : e ∈ (L.neighborFinset a).erase o := by rw [hN1erase]; simp
  have hdo := (mem_erase.mp hdm).1
  have heo := (mem_erase.mp hem).1
  have ad := (L.mem_neighborFinset a d).mp (mem_erase.mp hdm).2
  have ae := (L.mem_neighborFinset a e).mp (mem_erase.mp hem).2
  have hdb : d ≠ b := fun h => triangle_false L hL oa (h ▸ ad) ob
  have hdc : d ≠ c := fun h => triangle_false L hL oa (h ▸ ad) oc
  have heb : e ≠ b := fun h => triangle_false L hL oa (h ▸ ae) ob
  have hec : e ≠ c := fun h => triangle_false L hL oa (h ▸ ae) oc
  have on : o ∉ ({a,b,c,d,e} : Finset V) := by
    simp [oa.ne,ob.ne,oc.ne,hdo.symm,heo.symm]
  have an : a ∉ ({b,c,d,e} : Finset V) := by simp [hab,hac,ad.ne,ae.ne]
  have bn : b ∉ ({c,d,e} : Finset V) := by simp [hbc,hdb.symm,heb.symm]
  have cn : c ∉ ({d,e} : Finset V) := by simp [hdc.symm,hec.symm]
  have hrest : (({o,a,b,c,d,e} : Finset V)ᶜ).card = 2 := by
    rw [card_compl, card_insert_of_notMem on, card_insert_of_notMem an,
      card_insert_of_notMem bn, card_insert_of_notMem cn, card_pair hde, hV]
  obtain ⟨f,g,hfg,hfgset⟩ := card_eq_two.mp hrest
  let label : Fin 8 → V := ![o,a,b,c,d,e,f,g]
  have hs : Function.Surjective label := by
    intro x
    by_cases hx : x ∈ ({o,a,b,c,d,e} : Finset V)
    · simp only [mem_insert,mem_singleton] at hx
      rcases hx with h | h | h | h | h | h
      · exact ⟨0,h.symm⟩
      · exact ⟨1,h.symm⟩
      · exact ⟨2,h.symm⟩
      · exact ⟨3,h.symm⟩
      · exact ⟨4,h.symm⟩
      · exact ⟨5,h.symm⟩
    · have he : x ∈ ({f,g} : Finset V) := by rw [← hfgset]; exact mem_compl.mpr hx
      rcases mem_insert.mp he with h | h
      · exact ⟨6,h.symm⟩
      · exact ⟨7,(mem_singleton.mp h).symm⟩
  have hlabel : Function.Injective label :=
    ((Fintype.bijective_iff_surjective_and_card label).mpr ⟨hs,by simp [hV]⟩).1
  refine ⟨Equiv.ofBijective label ⟨hlabel,hs⟩, ?_, ?_⟩
  · intro j
    change L.Adj o (label j) ↔ _
    rw [← L.mem_neighborFinset, hN0]
    change label j ∈ ({label 1,label 2,label 3} : Finset V) ↔ _
    simp only [mem_insert, mem_singleton, hlabel.eq_iff]
  · intro j
    change L.Adj a (label j) ↔ _
    rw [← L.mem_neighborFinset, hN1]
    change label j ∈ ({label 0,label 4,label 5} : Finset V) ↔ _
    simp only [mem_insert, mem_singleton, hlabel.eq_iff]



-- Cubic-to-Wagner classification, reproved here using the chart and certificates
-- of shawnveltman, PR #96830, cubic_eq_wagner. All table checks reduce in the kernel.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cubic_eq_wagner {V : Type*} [Fintype V] (hV : Fintype.card V = 8)
    (L : SimpleGraph V) (hL : L.CliqueFree 3) (hbad : ¬ (∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y → (x = a ∧ y = b) ∨ (x = b ∧ y = a)))
    (hc : ∀ v : V, L.degree v = 3) :
    ∃ f : Fin 8 ≃ V, ∀ i j : Fin 8, L.Adj (f i) (f j) ↔ (j = i + 1 ∨ i = j + 1 ∨ j = i + 4) := by
  let pairTable (i : Fin 6) : Fin 8 × Fin 8 :=
    ![(4,5), (4,6), (4,7), (5,6), (5,7), (6,7)] i

  let pairMem (i : Fin 6) (j : Fin 8) : Bool :=
    j == (pairTable i).1 || j == (pairTable i).2

  let outer (i j : Fin 8) : Option (Fin 6) :=
    if i = 4 then (if j = 5 then some 0 else if j = 6 then some 1 else if j = 7 then some 2 else none)
    else if i = 5 then (if j = 6 then some 3 else if j = 7 then some 4 else none)
    else if i = 6 ∧ j = 7 then some 5 else none

  let edgeForward (r s : Fin 6) (m : Fin 64) (i j : Fin 8) : Bool :=
    if i = 0 then j == 1 || j == 2 || j == 3
    else if i = 1 then pairMem 0 j
    else if i = 2 then pairMem r j
    else if i = 3 then pairMem s j
    else match outer i j with
      | none => false
      | some k => m.val.testBit k.val

  let adj (r s : Fin 6) (m : Fin 64) (i j : Fin 8) : Bool :=
    edgeForward r s m i j || edgeForward r s m j i

  have outer_spec : ∀ i j : Fin 8, ∀ k : Fin 6, outer i j = some k ↔ (i,j) = pairTable k := by
    decide +kernel

  have pair_cover : ∀ d e : Fin 8, 4 ≤ d.val → 4 ≤ e.val → d ≠ e →
      ∃ i : Fin 6, pairTable i = (d,e) ∨ pairTable i = (e,d) := by decide +kernel



  have below_cases : ∀ i : Fin 8, i.val < 4 →
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel

  have pairMem_zero : ∀ k : Fin 6, pairMem k 0 = false := by decide +kernel

  have remaining_row (Q : SimpleGraph (Fin 8)) (hQ : Q.CliqueFree 3)
      (h0 : ∀ j, Q.Adj 0 j ↔ j = 1 ∨ j = 2 ∨ j = 3)
      (i : Fin 8) (hi : i = 2 ∨ i = 3) (hc : Q.degree i = 3) :
      ∃ r : Fin 6, ∀ j, Q.Adj i j ↔ j = 0 ∨ pairMem r j = true := by
    have h0i : Q.Adj 0 i := (h0 i).mpr (Or.inr hi)
    have hN0 : 0 ∈ Q.neighborFinset i := (Q.mem_neighborFinset i 0).mpr h0i.symm
    have hc2 : ((Q.neighborFinset i).erase 0).card = 2 := by
      rw [card_erase_of_mem hN0, Q.card_neighborFinset_eq_degree, hc]
    obtain ⟨d,e,hde,hN⟩ := card_eq_two.mp hc2
    have outside (j : Fin 8) (hj : j ∈ (Q.neighborFinset i).erase 0) : 4 ≤ j.val := by
      by_contra! hn
      rcases below_cases j hn with hj0 | hj1 | hj2 | hj3
      · exact (mem_erase.mp hj).1 hj0
      all_goals
        have h0j := (h0 j).mpr (by tauto)
        exact triangle_false Q hQ h0i
          ((Q.mem_neighborFinset i j).mp (mem_erase.mp hj).2) h0j
    obtain ⟨r,hr⟩ := pair_cover d e
      (outside d (by rw [hN]; simp)) (outside e (by rw [hN]; simp)) hde
    have hN' : Q.neighborFinset i = {0,d,e} := by rw [← insert_erase hN0, hN]
    refine ⟨r, fun j => ?_⟩
    rw [← Q.mem_neighborFinset, hN']
    rcases hr with hr | hr
    · simp [pairMem, hr]
    · simp [pairMem, hr, or_comm]

  have represented_adj (Q : SimpleGraph (Fin 8))
      (h0 : ∀ j, Q.Adj 0 j ↔ j = 1 ∨ j = 2 ∨ j = 3)
      (r s : Fin 6) (h1 : ∀ j, Q.Adj 1 j ↔ j = 0 ∨ pairMem 0 j = true)
      (h2 : ∀ j, Q.Adj 2 j ↔ j = 0 ∨ pairMem r j = true)
      (h3 : ∀ j, Q.Adj 3 j ↔ j = 0 ∨ pairMem s j = true) :
      ∃ m : Fin 64, ∀ i j, Q.Adj i j ↔ adj r s m i j = true := by
    obtain ⟨m,hm⟩ := six_bit_mask (fun k => decide (Q.Adj (pairTable k).1 (pairTable k).2))
    have hmask (k : Fin 6) : m.val.testBit k.val = true ↔ Q.Adj (pairTable k).1 (pairTable k).2 := by
      simp [hm]

    have low (i j : Fin 8) (hi : i.val < 4) :
        edgeForward r s m i j = true ↔ Q.Adj i j ∧ (i = 0 ∨ j ≠ 0) := by
      rcases below_cases i hi with rfl | rfl | rfl | rfl
      · simp [edgeForward, h0, or_assoc]
      · by_cases hj : j = 0 <;> simp [edgeForward, h1, hj, pairMem_zero]
      · by_cases hj : j = 0 <;> simp [edgeForward, h2, hj, pairMem_zero]
      · by_cases hj : j = 0 <;> simp [edgeForward, h3, hj, pairMem_zero]
    have high (i j : Fin 8) (hi : 4 ≤ i.val) :
        edgeForward r s m i j = true ↔ ∃ k : Fin 6, (i,j) = pairTable k ∧ Q.Adj i j := by
      have hi0 : i ≠ 0 := fun h => by subst i; omega
      have hi1 : i ≠ 1 := fun h => by subst i; omega
      have hi2 : i ≠ 2 := fun h => by subst i; omega
      have hi3 : i ≠ 3 := fun h => by subst i; omega
      simp only [edgeForward, hi0, hi1, hi2, hi3, if_false]
      cases hk : outer i j with
      | none =>
        constructor
        · intro h; contradiction
        · rintro ⟨k,he,_⟩
          have contra := (outer_spec i j k).mpr he
          rw [hk] at contra
          contradiction
      | some k =>
        have he := (outer_spec i j k).mp hk
        constructor
        · intro h
          exact ⟨k,he,by simpa only [← he] using (hmask k).mp h⟩
        · rintro ⟨_,_,h⟩
          exact (hmask k).mpr (by simpa only [← he] using h)
    have forward_sound (i j : Fin 8) (h : edgeForward r s m i j = true) : Q.Adj i j := by
      by_cases hi : i.val < 4
      · exact ((low i j hi).mp h).1
      · obtain ⟨_,_,h⟩ := (high i j (by omega)).mp h
        exact h
    refine ⟨m, fun i j => ?_⟩
    simp only [adj, Bool.or_eq_true]
    constructor
    · intro hij
      by_cases h0i : i = 0
      · subst i
        exact Or.inl ((low 0 j (by decide)).mpr ⟨hij, Or.inl rfl⟩)
      by_cases h0j : j = 0
      · subst j
        exact Or.inr ((low 0 i (by decide)).mpr ⟨hij.symm, Or.inl rfl⟩)
      by_cases hi : i.val < 4
      · exact Or.inl ((low i j hi).mpr ⟨hij, Or.inr h0j⟩)
      by_cases hj : j.val < 4
      · exact Or.inr ((low j i hj).mpr ⟨hij.symm, Or.inr h0i⟩)
      obtain ⟨k,hk | hk⟩ := pair_cover i j (by omega) (by omega) hij.ne
      · exact Or.inl ((high i j (by omega)).mpr ⟨k,hk.symm,hij⟩)
      · exact Or.inr ((high j i (by omega)).mpr ⟨k,hk.symm,hij.symm⟩)
    · exact fun h => h.elim (forward_sound i j) (fun hh => (forward_sound j i hh).symm)

  obtain ⟨f,h0,h1'⟩ := canonical_chart hV L hL hc
  have h1 (j : Fin 8) : L.Adj (f 1) (f j) ↔ j = 0 ∨ pairMem 0 j = true := by
    rw [h1']
    simp [pairMem,pairTable]
  let Q := L.comap f
  have hQc (i : Fin 8) : Q.degree i = 3 :=
    ((SimpleGraph.Iso.comap f L).degree_eq i).symm.trans (hc (f i))
  have hQ : Q.CliqueFree 3 := by
    intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    exact triangle_false L hL ab bc ac
  obtain ⟨r,h2⟩ := remaining_row Q hQ h0 2 (Or.inl rfl) (hQc 2)
  obtain ⟨s,h3⟩ := remaining_row Q hQ h0 3 (Or.inr rfl) (hQc 3)
  obtain ⟨m,hm⟩ := represented_adj Q h0 r s h1 h2 h3
  have hd (i : Fin 8) : ((List.finRange 8).filter (adj r s m i)).length = 3 := by
    let li := (List.finRange 8).filter (adj r s m i)
    have hn := (List.nodup_finRange 8).filter (adj r s m i)
    have he : li.toFinset = Q.neighborFinset i := by ext j; simp [li, Q.mem_neighborFinset, hm]
    change li.length = 3
    rw [← List.toFinset_card_of_nodup (show li.Nodup from hn), he, Q.card_neighborFinset_eq_degree]
    exact hQc i
  have ht (i j k : Fin 8) : ¬ (adj r s m i j = true ∧ adj r s m i k = true ∧ adj r s m j k = true) := by
    rintro ⟨hij,hik,hjk⟩
    exact triangle_false Q hQ ((hm i j).mpr hij) ((hm j k).mpr hjk) ((hm i k).mpr hik)
  rcases finite_cubic_cases r s m hd ht with ⟨p,pinj,hw⟩ | ⟨p,hw⟩
  · let ep := Equiv.ofBijective p ⟨pinj, Finite.surjective_of_injective pinj⟩
    exact ⟨ep.trans f, fun i j => (hm (p i) (p j)).trans (hw i j)⟩
  · exfalso
    apply hbad
    refine ⟨p ∘ f.symm, f 0, f 0, fun x y hxy hsame => ?_⟩
    have hxy' : Q.Adj (f.symm x) (f.symm y) := by simpa [Q] using hxy
    exact (hw _ _ ((hm _ _).mp hxy') hsame).elim

private theorem selected_profile {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 4) {T : Finset (Finset (Fin n))} (hT : T ⊆ G.cliqueFinset 3)
    (E : Finset (Fin n) → Finset (Sym2 (Fin n)))
    (hE : ∀ t, E t = t.sym2 ∩ G.edgeFinset)
    (hu : ¬ ∃ c : Sym2 (Fin n) → Bool, ∀ t ∈ T, ∃ a ∈ E t, ∃ b ∈ E t, c a ≠ c b)
    (hm : ∀ r ∈ T, ∃ c : Sym2 (Fin n) → Bool, ∀ t ∈ T.erase r, ∃ a ∈ E t, ∃ b ∈ E t, c a ≠ c b)
    (multi : ∀ t ∈ T, ∀ e ∈ E t, 3 ≤ (T.filter fun u => e ∈ E u).card)
    (v : Fin n) (S : Finset (Fin n)) (hn : S.Nonempty)
    (hs : ∀ x, x ∈ S ↔ x ≠ v ∧ ∃ t ∈ T, v ∈ t ∧ x ∈ t)
    (L : SimpleGraph ↥S)
    (he : ∀ i j : ↥S, L.Adj i j ↔ i ≠ j ∧ ({v,i.val,j.val} : Finset (Fin n)) ∈ T) :
    8 ≤ S.card ∧ (S.card = 8 →
      (∃ f : Fin 8 ≃ ↥S, ∀ i j,
        (f i ≠ f j ∧ ({v,(f i).val,(f j).val} : Finset (Fin n)) ∈ T) ↔
          j = i + 1 ∨ i = j + 1 ∨ j = i + 4) ∧
      ∀ u ∈ S, (T.filter fun t => s(v,u) ∈ E t).card = 3) := by
  classical
  have htri := selected_link_triangle_free hG hT v S hs L he
  have hcut := selected_link_no_cut hT E hE hu hm v S hn hs L he
  have count (i : ↥S) : L.degree i = (T.filter (fun t => s(v,i.val) ∈ E t)).card := by
    simpa only [hE] using selected_link_degree hT v S hs L he i
  have low (i : ↥S) : 3 ≤ L.degree i := by
    obtain ⟨hne,t,ht,hv,hi⟩ := (hs i).mp i.property
    rw [count]
    apply multi t ht
    rw [hE]
    exact selected_pair (hT ht) hv hi hne.symm
  obtain ⟨z,hz⟩ := hn
  refine ⟨by simpa only [Fintype.card_coe] using small_link_order (⟨z,hz⟩ : ↥S) L htri hcut low, ?_⟩
  intro eight
  have h8 : Fintype.card ↥S = 8 := (Fintype.card_coe S).trans eight
  have hc := cubic_of_eight h8 L htri hcut low
  obtain ⟨f,hf⟩ := cubic_eq_wagner h8 L htri hcut hc
  exact ⟨⟨f,fun i j => (he (f i) (f j)).symm.trans (hf i j)⟩,fun u hu => (count ⟨u,hu⟩).symm.trans (hc ⟨u,hu⟩)⟩

def H1 : Prop :=
  ∀ n, 11 ≤ Erdos151.H n → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    let E (t : Finset (Fin n)) := t.sym2 ∩ G.edgeFinset
    let good (c : Sym2 (Fin n) → Bool) (t : Finset (Fin n)) :=
      ∃ a ∈ E t, ∃ b ∈ E t, c a ≠ c b
    ∀ T ⊆ G.cliqueFinset 3,
      (¬ ∃ c, ∀ t ∈ T, good c t) →
      (∀ r ∈ T, ∃ c, ∀ t ∈ T.erase r, good c t) →
      (∀ t ∈ T, ∀ e ∈ E t, 3 ≤ (T.filter fun u => e ∈ E u).card) →
      let N (v : Fin n) := univ.filter fun x => x ≠ v ∧ ∃ t ∈ T, v ∈ t ∧ x ∈ t
      (∀ v, (N v).Nonempty → 9 ≤ (N v).card) →
      cliqueTransversalNumber G ≤ n - Erdos151.H n

def H2 : Prop :=
  ∀ n, 11 ≤ Erdos151.H n → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    let E (t : Finset (Fin n)) := t.sym2 ∩ G.edgeFinset
    let good (c : Sym2 (Fin n) → Bool) (t : Finset (Fin n)) :=
      ∃ a ∈ E t, ∃ b ∈ E t, c a ≠ c b
    ∀ T ⊆ G.cliqueFinset 3,
      (¬ ∃ c, ∀ t ∈ T, good c t) →
      (∀ r ∈ T, ∃ c, ∀ t ∈ T.erase r, good c t) →
      (∀ t ∈ T, ∀ e ∈ E t, 3 ≤ (T.filter fun u => e ∈ E u).card) →
      let N (v : Fin n) := univ.filter fun x => x ≠ v ∧ ∃ t ∈ T, v ∈ t ∧ x ∈ t
      (∃ v, (N v).card = 8) →
      (∀ v, (N v).Nonempty → 8 ≤ (N v).card) →
      (∀ v, (N v).card = 8 →
        (∃ f : Fin 8 ≃ ↥(N v), ∀ i j,
          (f i ≠ f j ∧ ({v,(f i).val,(f j).val} : Finset (Fin n)) ∈ T) ↔
            j = i + 1 ∨ i = j + 1 ∨ j = i + 4) ∧
        ∀ u ∈ N v, (T.filter fun t => s(v,u) ∈ E t).card = 3) →
      cliqueTransversalNumber G ≤ n - Erdos151.H n

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R1_H2_R1.H1 := by
  classical
  intro h1 h2 n hn G hG hdeg
  dsimp only
  intro T hT hu hm multi
  let E (t : Finset (Fin n)) := t.sym2 ∩ G.edgeFinset
  let N (v : Fin n) := univ.filter fun x => x ≠ v ∧ ∃ t ∈ T, v ∈ t ∧ x ∈ t
  have hs (v x : Fin n) : x ∈ N v ↔ x ≠ v ∧ ∃ t ∈ T, v ∈ t ∧ x ∈ t := by simp [N]
  have profile (v : Fin n) (hv : (N v).Nonempty) :
      8 ≤ (N v).card ∧ ((N v).card = 8 →
      (∃ f : Fin 8 ≃ ↥(N v), ∀ i j,
        (f i ≠ f j ∧ ({v,(f i).val,(f j).val} : Finset (Fin n)) ∈ T) ↔
          j = i + 1 ∨ i = j + 1 ∨ j = i + 4) ∧
      ∀ u ∈ N v, (T.filter fun t => s(v,u) ∈ E t).card = 3) := by
    let L : SimpleGraph ↥(N v) := {
      Adj := fun a b => a ≠ b ∧ ({v,a.val,b.val} : Finset (Fin n)) ∈ T
      symm := ⟨fun a b h => ⟨h.1.symm, by simpa only [Finset.pair_comm a.val b.val] using h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
    exact selected_profile hG hT E (fun _ => rfl) hu hm multi v (N v) hv (hs v) L (fun _ _ => Iff.rfl)
  by_cases eight : ∃ v, (N v).card = 8
  · apply h2 n hn G hG hdeg T hT hu hm multi eight (fun v hv => (profile v hv).1)
    intro v hv
    change (N v).card = 8 at hv
    have pos : 0 < (N v).card := by rw [hv]; decide
    exact (profile v (card_pos.mp pos)).2 hv
  · apply h1 n hn G hG hdeg T hT hu hm multi
    intro v hv
    change 9 ≤ (N v).card
    have low := (profile v hv).1
    have ne : (N v).card ≠ 8 := fun e => eight ⟨v,e⟩
    omega

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R1_H2_R1_H1_R1
