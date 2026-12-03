import OMAStatements.S_wpc_lovasz_woodall_conjecture
import Mathlib

/-!
# Lovász–Woodall under contractions that preserve the prescribed matching

A contraction identifies a vertex outside the prescribed edges with a
neighbor. Every newly available edge touches that neighbor. A cycle using
one such edge lifts by inserting the removed vertex. If the cycle uses two,
it lifts by using the removed vertex in place of the neighbor. Either lift
preserves every original cycle edge, including the prescribed edges.

Induct on the vertex count, permitting a contraction whenever the smaller
graph satisfies the same hypotheses. The two residuals account for the
additional connectivity requirement on deleting the matching when k is odd.
-/

namespace OMA.R_wpc_lovasz_woodall_conjecture_R1
open SimpleGraph

private theorem exists_pair {V : Type*} (e : Sym2 V) : ∃ a b, s(a,b) = e := by
  induction e using Sym2.inductionOn with
  | _ a b => exact ⟨a,b,rfl⟩

private theorem rotate_with_first {V : Type*} {H : SimpleGraph V} {v a b : V}
    {p : H.Walk v v} (hp : p.IsCycle) (he : s(a,b) ∈ p.edges) :
    ∃ q : H.Walk a a, q.IsCycle ∧ q.snd = b ∧
      (∀ e, e ∈ q.edges ↔ e ∈ p.edges) ∧ (∀ x, x ∈ q.support ↔ x ∈ p.support) := by
  classical
  let hmem := p.fst_mem_support_of_mem_edges he
  let r := p.rotate a hmem
  have hr : r.IsCycle := hp.rotate hmem
  have hre (e) : e ∈ r.edges ↔ e ∈ p.edges := (p.rotate_edges a hmem).mem_iff
  have hrs (x) : x ∈ r.support ↔ x ∈ p.support := p.mem_support_rotate_iff a hmem
  have hb : b ∈ r.toSubgraph.neighborSet a := Walk.adj_toSubgraph_iff_mem_edges.mpr ((hre _).mpr he)
  rw [hr.neighborSet_toSubgraph_endpoint] at hb
  rcases (show b = r.snd ∨ b = r.penultimate by simpa using hb) with hh | hh
  · exact ⟨r,hr,hh.symm,hre,hrs⟩
  · refine ⟨r.reverse,hr.reverse,by simpa using hh.symm,fun e => ?_,fun x => ?_⟩
    · simpa only [Walk.edges_reverse, List.mem_reverse] using hre e
    · simpa only [Walk.support_reverse, List.mem_reverse] using hrs x

private theorem neighbors_exhausted {V : Type*} [Finite V] {H : SimpleGraph V} {v a b c : V}
    {p : H.Walk v v} (hp : p.IsCycle)
    (hb : s(a,b) ∈ p.edges) (hc : s(a,c) ∈ p.edges) (hne : b ≠ c) :
    p.toSubgraph.neighborSet a = {b,c} := by
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
  · intro x hx
    rcases (show x = b ∨ x = c by simpa using hx) with rfl | rfl
    · exact Walk.adj_toSubgraph_iff_mem_edges.mpr hb
    · exact Walk.adj_toSubgraph_iff_mem_edges.mpr hc
  · rw [hp.ncard_neighborSet_toSubgraph_eq_two (p.fst_mem_support_of_mem_edges hb), Set.ncard_pair hne]

/-- A cycle using a prescribed edge at the center of a star can use only one added
edge from that star. If the added edge stands for a two-edge path through an
unused vertex, expanding it preserves the cycle and every original edge. -/
private theorem lift_star_completed_cycle {V : Type*} [Finite V] {G H : SimpleGraph V} (z a c v : V)
    (p : H.Walk v v) (hp : p.IsCycle) (hz : z ∉ p.support)
    (hcG : G.Adj a c) (hc : s(a,c) ∈ p.edges)
    (hnew : ∀ x y, H.Adj x y → ¬ G.Adj x y →
      (x = a ∨ y = a) ∧ G.Adj x z ∧ G.Adj z y) :
    ∃ (w : V) (q : G.Walk w w), q.IsCycle ∧
      ∀ e, e ∈ p.edges → e ∈ G.edgeSet → e ∈ q.edges := by
  classical
  by_cases hAll : ∀ e, e ∈ p.edges → e ∈ G.edgeSet
  · exact ⟨v,p.transfer G hAll,hp.transfer hAll,fun e he _ => by simpa using he⟩
  push Not at hAll
  obtain ⟨e,he,hnot⟩ := hAll
  obtain ⟨x,y,rfl⟩ := exists_pair e
  have hHxy : H.Adj x y := p.edges_subset_edgeSet he
  have hGxy : ¬ G.Adj x y := hnot
  have hex : ∃ b, s(a,b) ∈ p.edges ∧ ¬ G.Adj a b ∧ G.Adj a z ∧ G.Adj z b := by
    obtain ⟨hxa | hya,hxz,hzy⟩ := hnew x y hHxy hGxy
    · subst x
      exact ⟨y,he,hGxy,hxz,hzy⟩
    · subst y
      exact ⟨x, by simpa [Sym2.eq_swap] using he, fun h => hGxy h.symm, hzy.symm, hxz.symm⟩
  obtain ⟨b,hEv,hab,hxz,hzy⟩ := hex
  have hbc : b ≠ c := fun hh => hab (hh ▸ hcG)
  have hEx := neighbors_exhausted hp hEv hc hbc
  have hbad (f : Sym2 V) (hf : f ∈ p.edges) (hfg : f ∉ G.edgeSet) : f = s(a,b) := by
    obtain ⟨s,t,rfl⟩ := exists_pair f
    obtain ⟨hst | hts,_,_⟩ := hnew s t (p.edges_subset_edgeSet hf) hfg
    · subst s
      have ht : t ∈ p.toSubgraph.neighborSet a := Walk.adj_toSubgraph_iff_mem_edges.mpr hf
      rw [hEx] at ht
      rcases (show t = b ∨ t = c by simpa using ht) with rfl | rfl
      · rfl
      · exact (hfg hcG).elim
    · subst t
      rw [Sym2.eq_swap] at hf hfg ⊢
      have hs : s ∈ p.toSubgraph.neighborSet a := Walk.adj_toSubgraph_iff_mem_edges.mpr hf
      rw [hEx] at hs
      rcases (show s = b ∨ s = c by simpa using hs) with rfl | rfl
      · rfl
      · exact (hfg hcG).elim
  obtain ⟨r,hr,hrsnd,hre,hrs⟩ := rotate_with_first hp hEv
  cases r with
  | nil => simp at hr
  | @cons _u j _w hAj r =>
    have ha' : j = b := by simpa using hrsnd
    subst j
    have hh := (r.cons_isCycle_iff hAj).mp hr
    have hOld (f : Sym2 V) (hf : f ∈ r.edges) : f ∈ G.edgeSet := by
      by_contra hfG
      have hfr : f ∈ (Walk.cons hAj r).edges := by simp [hf]
      exact hh.2 (hbad f ((hre _).mp hfr) hfG ▸ hf)
    let t := r.transfer G hOld
    refine ⟨a,Walk.cons hxz (Walk.cons hzy t),?_,?_⟩
    · apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      constructor
      · have hz' : z ∉ t.support := by
          simpa only [t, Walk.support_transfer] using
            (fun h => hz ((hrs z).mp (by simp [h])) : z ∉ r.support)
        have ht : t.IsPath := hh.1.transfer hOld
        simpa using And.intro ht hz'
      · have hlen := hr.three_le_length
        simp only [Walk.length_cons, t, Walk.length_transfer] at hlen ⊢
        omega
    · intro f hf hfG
      have hfr : f ∈ (Walk.cons hAj r).edges := (hre _).mpr hf
      simp only [Walk.edges_cons,List.mem_cons] at hfr
      rcases hfr with hh' | hh'
      · subst f
        exact (hab hfG).elim
      · simp [t,hh']


/-- Every cycle after identifying z with a can be lifted if it avoids the
unused name z. The two added edges case uses z instead of a. -/
private theorem lift_contracted_cycle {V : Type*} [Finite V] {G H : SimpleGraph V} (z a v : V)
    (p : H.Walk v v) (hp : p.IsCycle) (hz : z ∉ p.support)
    (hnew : ∀ x y, H.Adj x y → ¬ G.Adj x y →
      (x = a ∨ y = a) ∧ G.Adj x z ∧ G.Adj z y) :
    ∃ (w : V) (q : G.Walk w w), q.IsCycle ∧
      ∀ e, e ∈ p.edges → e ∈ G.edgeSet → e ∈ q.edges := by
  classical
  by_cases hc : ∃ c, G.Adj a c ∧ s(a,c) ∈ p.edges
  · obtain ⟨c,hcG,hce⟩ := hc
    exact lift_star_completed_cycle z a c v p hp hz hcG hce hnew
  · let σ : Equiv.Perm V := Equiv.swap z a
    let K := G.comap σ
    have heK (e : Sym2 V) (he : e ∈ p.edges) : e ∈ K.edgeSet := by
      obtain ⟨x,y,rfl⟩ := exists_pair e
      have hxz : x ≠ z := fun hx => hz (hx ▸ p.fst_mem_support_of_mem_edges he)
      have hyz : y ≠ z := fun hy => hz (hy ▸ p.snd_mem_support_of_mem_edges he)
      have hHxy : H.Adj x y := p.edges_subset_edgeSet he
      change G.Adj (σ x) (σ y)
      by_cases hxa : x = a
      · subst x
        have hya : y ≠ a := hHxy.ne.symm
        have hn : ¬ G.Adj a y := fun h => hc ⟨y,h,he⟩
        simpa [σ,Equiv.swap_apply_of_ne_of_ne hyz hya] using (hnew a y hHxy hn).2.2
      · by_cases hya : y = a
        · subst y
          have hn : ¬ G.Adj x a := fun h => hc ⟨x,h.symm,by simpa [Sym2.eq_swap] using he⟩
          simpa [σ,Equiv.swap_apply_of_ne_of_ne hxz hxa] using (hnew x a hHxy hn).2.1
        · have hGxy : G.Adj x y := by
            by_contra hn
            exact (hnew x y hHxy hn).1.elim hxa hya
          simpa [σ,Equiv.swap_apply_of_ne_of_ne hxz hxa,Equiv.swap_apply_of_ne_of_ne hyz hya] using hGxy
    let f : K →g G := ⟨σ, fun h => h⟩
    refine ⟨σ v,(p.transfer K heK).map f,(hp.transfer heK).map σ.injective,?_⟩
    intro e he heg
    rw [Walk.edges_map,Walk.edges_transfer]
    apply List.mem_map.mpr
    refine ⟨e,he,?_⟩
    obtain ⟨x,y,rfl⟩ := exists_pair e
    have hxz : x ≠ z := fun hx => hz (hx ▸ p.fst_mem_support_of_mem_edges he)
    have hyz : y ≠ z := fun hy => hz (hy ▸ p.snd_mem_support_of_mem_edges he)
    have hxa : x ≠ a := fun hx => hc ⟨y,by simpa [hx] using heg,by simpa [hx] using he⟩
    have hya : y ≠ a := fun hy => hc ⟨x,by simpa [hy,adj_comm] using heg,
      by simpa [hy,Sym2.eq_swap] using he⟩
    change s(σ x,σ y) = s(x,y)
    simp [σ,Equiv.swap_apply_of_ne_of_ne hxz hxa,Equiv.swap_apply_of_ne_of_ne hyz hya]

private def identify {V : Type*} (G : SimpleGraph V) (z a : V) : SimpleGraph V where
  Adj x y := x ≠ z ∧ y ≠ z ∧ x ≠ y ∧
    (G.Adj x y ∨ x = a ∧ G.Adj z y ∨ y = a ∧ G.Adj x z)
  symm := ⟨by
    intro x y h
    refine ⟨h.2.1,h.1,h.2.2.1.symm,?_⟩
    rcases h.2.2.2 with hxy | ⟨rfl,hzy⟩ | ⟨rfl,hxz⟩
    · exact Or.inl hxy.symm
    · exact Or.inr (Or.inr ⟨rfl,hzy.symm⟩)
    · exact Or.inr (Or.inl ⟨rfl,hxz.symm⟩)⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

private theorem lift_identified_cycle {V : Type*} [Finite V] {G : SimpleGraph V} {z a v : V} (hza : G.Adj z a)
    (p : (identify G z a).Walk v v) (hp : p.IsCycle) :
    ∃ (w : V) (q : G.Walk w w), q.IsCycle ∧
      ∀ e, e ∈ p.edges → e ∈ G.edgeSet → e ∈ q.edges := by
  have hz : z ∉ p.support := by
    intro h
    obtain ⟨e,he,hze⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).mp h
    obtain ⟨x,y,rfl⟩ := exists_pair e
    have hxy : (identify G z a).Adj x y := p.edges_subset_edgeSet he
    have hx : x ≠ z := hxy.1
    have hy : y ≠ z := hxy.2.1
    simp [hx.symm,hy.symm] at hze
  apply lift_contracted_cycle z a v p hp hz
  intro x y hxy hGxy
  rcases hxy.2.2.2 with h | ⟨rfl,hzy⟩ | ⟨rfl,hxz⟩
  · exact (hGxy h).elim
  · exact ⟨Or.inl rfl,hza.symm,hzy⟩
  · exact ⟨Or.inr rfl,hxz,hza⟩


open OMA.S_wpc_lovasz_woodall_conjecture

private abbrev survivors {V : Type*} (z : V) := (↑({z}ᶜ : Set V) : Type _)

private def keepEdges {V : Type*} (z : V) : Sym2 (survivors z) ↪ Sym2 V :=
  (Function.Embedding.subtype (fun x : V => x ∈ ({z}ᶜ : Set V))).sym2Map

private abbrev contracted {V : Type*} (G : SimpleGraph V) (z a : V) : SimpleGraph (survivors z) :=
  (identify G z a).induce ({z}ᶜ : Set V)

private def ContainsMatchingCycle {V : Type*} (G : SimpleGraph V) (L : Finset (Sym2 V)) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ ∀ e ∈ L, e ∈ p.edges

private theorem identify_preserves_matching {V : Type*} {G : SimpleGraph V} {z a : V} [Fintype V]
    {L : Finset (Sym2 V)} {L' : Finset (Sym2 (survivors z))}
    (h : IsIndependentEdges G L) (hm : L'.map (keepEdges z) = L) :
    IsIndependentEdges (contracted G z a) L' := by
  have hmem (e : Sym2 (survivors z)) (he : e ∈ L') : keepEdges z e ∈ L :=
    hm ▸ Finset.mem_map_of_mem _ he
  constructor
  · intro e he
    obtain ⟨x,y,rfl⟩ := exists_pair e
    have hxy : G.Adj (x : V) (y : V) := h.1 (hmem _ he)
    exact ⟨x.property,y.property,hxy.ne,Or.inl hxy⟩
  · intro e he f hf hne x hx hxf
    have he' : (x : V) ∈ keepEdges z e := Sym2.mem_map.mpr ⟨x,hx,rfl⟩
    have hf' : (x : V) ∈ keepEdges z f := Sym2.mem_map.mpr ⟨x,hxf,rfl⟩
    exact h.2 _ (hmem _ he) _ (hmem _ hf) (fun h => hne ((keepEdges z).injective h)) _ he' hf'

private theorem identify_preserves_cycle_goal {V : Type*} [Finite V] {G : SimpleGraph V} {z a : V}
    (hza : G.Adj z a) {L : Finset (Sym2 V)} {L' : Finset (Sym2 (survivors z))}
    (hm : L'.map (keepEdges z) = L) (hL : (L : Set (Sym2 V)) ⊆ G.edgeSet)
    (h : ContainsMatchingCycle (contracted G z a) L') : ContainsMatchingCycle G L := by
  obtain ⟨v,q,hq,hL'⟩ := h
  let f := SimpleGraph.Embedding.induce (G := identify G z a) ({z}ᶜ : Set V)
  obtain ⟨w,p,hp,hkeep⟩ := lift_identified_cycle hza (q.map f.toHom) (hq.map f.injective)
  exact ⟨w,p,hp,fun e he => by
    apply hkeep e _ (hL he)
    rw [← hm] at he
    obtain ⟨e',he',rfl⟩ := Finset.mem_map.mp he
    have hmap : Sym2.map f.toHom e' = keepEdges z e' := rfl
    rw [Walk.edges_map,← hmap]
    exact List.mem_map.mpr ⟨e',hL' e' he',rfl⟩⟩

/-- An edge can be contracted when its projection keeps all prescribed
edges and leaves the connectivity hypotheses valid on the smaller graph. -/
private noncomputable def AllowsContraction {V : Type} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (L : Finset (Sym2 V)) : Prop :=
  ∃ z a, G.Adj z a ∧
    ∃ L' : Finset (Sym2 (survivors z)), L'.map (keepEdges z) = L ∧
      (letI : Fintype (survivors z) := Fintype.ofFinite _
       IsKConnected (contracted G z a) k) ∧
      (Even k ∨ ((contracted G z a).deleteEdges (L' : Set (Sym2 (survivors z)))).Connected)

/-- Even k in a graph with no admissible contraction. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    2 ≤ k → Even k → IsKConnected G k → ∀ L : Finset (Sym2 V),
    IsIndependentEdges G L → L.card = k → ¬ AllowsContraction G k L →
    ContainsMatchingCycle G L

/-- Odd k in a graph with no admissible contraction. After removing the
prescribed matching, both the input graph and any admissible contraction must
still be connected. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    2 ≤ k → Odd k → IsKConnected G k → ∀ L : Finset (Sym2 V),
    IsIndependentEdges G L → L.card = k → (G.deleteEdges (L : Set (Sym2 V))).Connected →
    ¬ AllowsContraction G k L → ContainsMatchingCycle G L

theorem main : H1 → H2 → type_of% @OMA.S_wpc_lovasz_woodall_conjecture.main := by
  intro h1 h2 V _ _ G k hk hc L hL hn hpar
  change ContainsMatchingCycle G L
  classical
  suffices run : ∀ n : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    Fintype.card V = n → IsKConnected G k → ∀ L : Finset (Sym2 V),
    IsIndependentEdges G L → L.card = k →
    (Even k ∨ (G.deleteEdges (L : Set (Sym2 V))).Connected) → ContainsMatchingCycle G L by
    exact run (Fintype.card V) V G rfl hc L hL hn hpar
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ G' hw hc' M hm hM hpar'
    by_cases safe : AllowsContraction G' k M
    · obtain ⟨z,a,hza,M',hmap,hcb,hparb⟩ := safe
      let B := survivors z
      let _ : Fintype B := Fintype.ofFinite _
      have hb : Fintype.card B < n := by
        rw [← hw]
        exact Fintype.card_lt_of_injective_of_notMem (b := z) Subtype.val Subtype.val_injective
          (fun ⟨w,he⟩ => w.property he)
      have hindb := identify_preserves_matching (a := a) hm hmap
      have hmb : M'.card = k := by rw [← hM,← hmap,Finset.card_map]
      exact identify_preserves_cycle_goal hza hmap hm.1
        (ih (Fintype.card B) hb B (contracted G' z a) rfl hcb M' hindb hmb hparb)
    · by_cases he : Even k
      · exact h1 W G' k hk he hc' M hm hM safe
      · exact h2 W G' k hk (Nat.not_even_iff_odd.mp he) hc' M hm hM (hpar'.resolve_left he) safe

end OMA.R_wpc_lovasz_woodall_conjecture_R1
