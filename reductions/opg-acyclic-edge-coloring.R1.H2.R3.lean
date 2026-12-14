import OMAReductions.R_opg_acyclic_edge_coloring_R1
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Logic.Equiv.Basic

/-!
Bridges impose only the ordinary degree requirement on a fixed acyclic
edge-color palette. To restore one bridge, permute the palette throughout
one component of its deletion to align the two free endpoint colors.
Source: https://onlinelibrary.wiley.com/doi/10.1002/jgt.1010.
-/
namespace OMA.R_opg_acyclic_edge_coloring_R1_H2_R3
open SimpleGraph Finset
open scoped Classical

private def valid {V : Type} {k : ℕ} (G : SimpleGraph V) (c : Sym2 V → Fin k) : Prop :=
  (∀ u v w : V, G.Adj u v → G.Adj u w → v≠w → c s(u,v) ≠ c s(u,w)) ∧
  ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3≤(p.edges.map c).toFinset.card

private def colorable {V : Type} (G : SimpleGraph V) (k : ℕ) := ∃ c : Sym2 V → Fin k, valid G c

private theorem free_color {V : Type} [Fintype V] (G : SimpleGraph V) {u v : V} {k : ℕ}
    (edge : G.Adj u v) (bound : G.degree u ≤ k) (c : Sym2 V → Fin k) :
    ∃ s : Fin k, ∀ w, G.Adj u w → w≠v → c s(u,w) ≠ s := by
  let N := (G.neighborFinset u).erase v
  let used := N.image (fun w => c s(u,w))
  have hN : N.card < k := by
    dsimp [N]
    rw [card_erase_of_mem ((G.mem_neighborFinset u v).mpr edge),G.card_neighborFinset_eq_degree]
    have pos : 0<G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨v,(G.mem_neighborFinset u v).mpr edge⟩
    omega
  have hcard : used.card < (univ : Finset (Fin k)).card := by
    simpa using (card_image_le (s:=N) (f:=fun w => c s(u,w))).trans_lt hN
  obtain ⟨z,_,free⟩ := exists_mem_notMem_of_card_lt_card hcard
  exact ⟨z,fun w hw ne h => free (mem_image.mpr ⟨w,mem_erase.mpr ⟨ne,(G.mem_neighborFinset u w).mpr hw⟩,h⟩)⟩

private theorem bridge_step {V : Type} [Fintype V] {G : SimpleGraph V} {a b : V} {k : ℕ}
    (ab : G.Adj a b) (br : G.IsBridge s(a,b)) (degrees : ∀ v, G.degree v ≤ k)
    (prev : colorable (G.deleteEdges {s(a,b)}) k) : colorable G k := by
  let K := G.deleteEdges {s(a,b)}
  obtain ⟨c,proper,cycles⟩ := prev
  obtain ⟨α,freA⟩ := free_color G ab (degrees a) c
  obtain ⟨β,freB⟩ := free_color G ab.symm (degrees b) c
  let side (u : V) := K.Reachable b u
  let perm (u : V) : Equiv.Perm (Fin k) := if side u then Equiv.swap α β else Equiv.refl _
  let recolor (e : Sym2 V) : Fin k :=
    if e=s(a,b) then α else if ∀ u∈e, side u then Equiv.swap α β (c e) else c e
  have sA : ¬side a := fun h => (isBridge_iff.mp br) h.symm
  have sB : side b := Reachable.refl b
  have along {u v : V} (h : K.Reachable u v) : side u ↔ side v :=
    ⟨fun g => g.trans h,fun g => g.trans h.symm⟩
  have oldEdge {u v : V} (huv : K.Adj u v) : recolor s(u,v) = perm u (c s(u,v)) := by
    have ne : s(u,v)≠s(a,b) := (deleteEdges_adj.mp huv).2
    have both : (∀ x∈s(u,v), side x) ↔ side u := by
      constructor
      · exact fun h => h u (by simp)
      · intro su x hx
        rcases Sym2.mem_iff.mp hx with rfl|rfl
        · exact su
        · exact (along huv.reachable).mp su
    by_cases hu : side u
    · simp only [recolor,if_neg ne,if_pos (both.mpr hu),perm,if_pos hu]
    · have hn : ¬∀ x∈s(u,v), side x := fun h => hu (both.mp h)
      simp only [recolor,if_neg ne,if_neg hn,perm,if_neg hu,Equiv.refl_apply]
  have newEdge : recolor s(a,b)=α := by simp [recolor]
  have atEnd {u v : V} (endpoint : u=a ∨ u=b) (old : K.Adj u v) : recolor s(u,v)≠α := by
    rw [oldEdge old]
    have intact := (deleteEdges_adj.mp old).1
    have other := (deleteEdges_adj.mp old).2
    rcases endpoint with rfl|rfl
    · have ne : v≠b := fun eq => other (by subst v; rfl)
      simpa [perm,sA] using freA v intact ne
    · have ne : v≠a := fun eq => other (by subst v; exact Sym2.eq_swap)
      have miss := freB v intact ne
      simp only [perm,if_pos sB]
      intro hit
      exact miss ((Equiv.swap α β).injective (hit.trans (Equiv.swap_apply_right α β).symm))
  refine ⟨recolor,?_,?_⟩
  · intro u v w uv uw ne
    by_cases first : s(u,v)=s(a,b)
    · have second : s(u,w)≠s(a,b) := by
        intro eq
        have same : s(u,v)=s(u,w) := first.trans eq.symm
        have hv : v∈s(u,w) := same ▸ (show v∈s(u,v) by simp)
        exact (Sym2.mem_iff.mp hv).elim (fun h => uv.ne h.symm) ne
      have endpoint : u=a ∨ u=b := Sym2.mem_iff.mp (first ▸ (show u∈s(u,v) by simp))
      rw [first,newEdge]
      exact (atEnd endpoint (deleteEdges_adj.mpr ⟨uw,second⟩)).symm
    by_cases second : s(u,w)=s(a,b)
    · have endpoint : u=a ∨ u=b := Sym2.mem_iff.mp (second ▸ (show u∈s(u,w) by simp))
      rw [second,newEdge]
      exact atEnd endpoint (deleteEdges_adj.mpr ⟨uv,first⟩)
    have old1 : K.Adj u v := deleteEdges_adj.mpr ⟨uv,first⟩
    have old2 : K.Adj u w := deleteEdges_adj.mpr ⟨uw,second⟩
    rw [oldEdge old1,oldEdge old2]
    exact fun h => proper u v w old1 old2 ne ((perm u).injective h)
  · intro x p hp
    have avoid := (isBridge_iff_forall_cycle_notMem ((G.mem_edgeSet).mpr ab)).mp br p hp
    have stays (e : Sym2 V) (he : e∈p.edges) : e∈K.edgeSet := by
      rw [show K.edgeSet=G.edgeSet \ {s(a,b)} from edgeSet_deleteEdges _]
      exact ⟨p.edges_subset_edgeSet he,fun eq => avoid ((show e=s(a,b) from eq) ▸ he)⟩
    let q := p.transfer K stays
    have edges : q.edges=p.edges := p.edges_transfer stays
    have three := cycles x q (hp.transfer stays)
    have same (e : Sym2 V) (he : e∈q.edges) : recolor e = perm x (c e) := by
      induction e using Sym2.ind with
      | h u v =>
        have adj : K.Adj u v := (K.mem_edgeSet).mp (q.edges_subset_edgeSet he)
        have reach : K.Reachable x u := (q.takeUntil u (q.fst_mem_support_of_mem_edges he)).reachable
        rw [oldEdge adj]
        simp only [perm,propext (along reach)]
    have setEq : (q.edges.map recolor).toFinset=(q.edges.map c).toFinset.image (perm x) := by
      ext i
      simp only [List.mem_toFinset,List.mem_map,mem_image]
      constructor
      · rintro ⟨e,he,rfl⟩
        exact ⟨c e,⟨e,he,rfl⟩,(same e he).symm⟩
      · rintro ⟨j,⟨e,he,rfl⟩,rfl⟩
        exact ⟨e,he,same e he⟩
    rw [← edges,setEq,card_image_of_injective _ (perm x).injective]
    exact three

private theorem restrict_coloring {V : Type} {G F : SimpleGraph V} {k : ℕ} (sub : F≤G) :
    colorable G k → colorable F k := by
  rintro ⟨c,proper,cycles⟩
  refine ⟨c,fun _ _ _ a b ne => proper _ _ _ (sub a) (sub b) ne,?_⟩
  intro x p hp
  have inside (e : Sym2 V) (he : e∈p.edges) : e∈G.edgeSet :=
    edgeSet_subset_edgeSet.mpr sub (p.edges_subset_edgeSet he)
  have h := cycles x (p.transfer G inside) (hp.transfer inside)
  simpa only [Walk.edges_transfer] using h

/-- Extend across any collection of bridges without increasing the palette. -/
theorem extend_bridges {V : Type} [Fintype V] (G F : SimpleGraph V) (k : ℕ)
    (degrees : ∀ v, G.degree v≤k) (sub : F≤G)
    (bridges : ∀ e∈G.edgeSet, e∉F.edgeSet → G.IsBridge e)
    (colored : colorable F k) : colorable G k := by
  let n := G.edgeFinset.card
  have claim (m : ℕ) : ∀ H : SimpleGraph V, H.edgeFinset.card=m → H≤G → F≤H →
      (∀ e∈H.edgeSet, e∉F.edgeSet → H.IsBridge e) → colorable H k := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro H count below inc still
      by_cases eq : H=F
      · simpa [eq] using colored
      have diff : ∃ e∈H.edgeSet, e∉F.edgeSet := by
        by_contra! contra
        exact eq (le_antisymm (edgeSet_subset_edgeSet.mp contra) inc)
      obtain ⟨e,he,missing⟩ := diff
      induction e using Sym2.ind with
      | h a b =>
        obtain ⟨J,hJ⟩ : ∃ J : SimpleGraph V, J=H.deleteEdges {s(a,b)} := ⟨_,rfl⟩
        have smaller : J.edgeFinset.card < m := by
          have er : J.edgeFinset=H.edgeFinset.erase s(a,b) := by
            ext d
            simp only [mem_edgeFinset,mem_erase]
            rw [hJ,edgeSet_deleteEdges]
            simp [and_comm]
          rw [er,card_erase_of_mem (mem_edgeFinset.mpr he),count]
          have pos : 0<H.edgeFinset.card := card_pos.mpr ⟨_,mem_edgeFinset.mpr he⟩
          omega
        have jsub : J≤H := by rw [hJ]; exact deleteEdges_le _
        have retain : F≤J := by
          apply edgeSet_subset_edgeSet.mp
          intro d hd
          rw [hJ,edgeSet_deleteEdges]
          exact ⟨edgeSet_subset_edgeSet.mpr inc hd,fun eq => missing ((show d=s(a,b) from eq) ▸ hd)⟩
        have jb (d : Sym2 V) (hd : d∈J.edgeSet) (notF : d∉F.edgeSet) : J.IsBridge d := by
          have hb := still d (edgeSet_subset_edgeSet.mpr jsub hd) notF
          induction d using Sym2.ind with
          | h u v =>
            apply isBridge_iff.mpr
            intro reach
            apply isBridge_iff.mp hb
            apply reach.mono
            intro a b hab
            exact deleteEdges_adj.mpr ⟨jsub (deleteEdges_adj.mp hab).1,(deleteEdges_adj.mp hab).2⟩
        have prev := ih J.edgeFinset.card smaller J rfl (jsub.trans below) retain jb
        exact bridge_step ((H.mem_edgeSet).mp he) (still _ he missing)
          (fun v => (SimpleGraph.degree_le_of_le below).trans (degrees v)) (by simpa only [hJ] using prev)
  exact claim n G rfl le_rfl sub bridges

/-- Every edge left after deleting all bridges still lies on a cycle. -/
theorem core_has_no_bridges {V : Type} (G : SimpleGraph V) {e : Sym2 V}
    (edge : e∈(G.deleteEdges {d | G.IsBridge d}).edgeSet) :
    ¬ (G.deleteEdges {d | G.IsBridge d}).IsBridge e := by
  let F := G.deleteEdges {d | G.IsBridge d}
  have original : e∈G.edgeSet ∧ ¬G.IsBridge e := by
    simpa only [edgeSet_deleteEdges,Set.mem_sdiff,Set.mem_ofPred_eq] using edge
  intro cut
  apply original.2
  apply (isBridge_iff_forall_cycle_notMem original.1).mpr
  intro x p cycle occurs
  have intact (d : Sym2 V) (hd : d∈p.edges) : d∈F.edgeSet := by
    rw [show F.edgeSet=G.edgeSet \ {d | G.IsBridge d} from edgeSet_deleteEdges _]
    have orig := p.edges_subset_edgeSet hd
    exact ⟨orig,fun bridge => ((isBridge_iff_forall_cycle_notMem orig).mp bridge p cycle) hd⟩
  have avoid := (isBridge_iff_forall_cycle_notMem edge).mp cut (p.transfer F intact) (cycle.transfer intact)
  apply avoid
  rw [p.edges_transfer intact]
  exact occurs

/-- A forest with maximum degree at most k admits an acyclic edge coloring
with k colors whenever the palette is nonempty. -/
theorem color_forest {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (degrees : ∀ v, G.degree v≤k) (positive : 0<k) (forest : G.IsAcyclic) :
    colorable G k := by
  apply extend_bridges G ⊥ k degrees bot_le
  · exact fun _ he _ => isAcyclic_iff_forall_isBridge.mp forest he
  · refine ⟨fun _ => ⟨0,positive⟩,?_,?_⟩
    · intro u v w uv
      exact False.elim uv
    · intro x p hp
      exact (isAcyclic_bot p hp).elim

/-- A graph and its spanning subgraph obtained by deleting all bridges
have exactly the same acyclic colorability for every palette of size at
least the maximum degree. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
  G.maxDegree≤k → (colorable G k ↔ colorable (G.deleteEdges {e | G.IsBridge e}) k)

theorem H1_holds : H1 := by
  intro V fv G dec k hk
  have d : dec = (fun a b => Classical.propDecidable (G.Adj a b)) := Subsingleton.elim _ _
  subst dec
  let F := G.deleteEdges {e | G.IsBridge e}
  have incl : F≤G := deleteEdges_le _
  refine ⟨restrict_coloring incl,extend_bridges G F k (fun v => (G.degree_le_maxDegree v).trans hk) incl ?_⟩
  intro e he absent
  by_contra negative
  apply absent
  change e∈(G.deleteEdges {e | G.IsBridge e}).edgeSet
  rw [edgeSet_deleteEdges]
  exact ⟨he,negative⟩

/-- The common palette can be chosen on the spanning subgraph containing
only non-bridge edges. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
  G.Connected → 5≤G.maxDegree →
    colorable (G.deleteEdges {e | G.IsBridge e}) (G.maxDegree+2)

theorem main : H1 → H2 → OMA.R_opg_acyclic_edge_coloring_R1.H2 := by
  intro extension cores V _ G _ connected high
  exact (extension V G (G.maxDegree+2) (by omega)).mpr (cores V G connected high)

end OMA.R_opg_acyclic_edge_coloring_R1_H2_R3
