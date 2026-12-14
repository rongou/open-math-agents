import OMAReductions.R_opg_seagull_problem_R1
import Mathlib

/-! Reduce the graph minor problem using a clique and its complement. -/
-- Source: reductions/opg-seagull-problem.R1.lean
namespace OMA.R_opg_seagull_problem_R1_H2_R1

open OMA.S_opg_seagull_problem SimpleGraph
open scoped Classical

private lemma hasCompleteMinor_of_clique_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (m : ℕ) (hm : m ≤ S.card)
    (hclique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) :
    HasCompleteMinor G m := by
  have hm' : m ≤ Fintype.card S := by simpa [Fintype.card_coe] using hm
  let e := (Fintype.equivFin S).symm
  let B : Fin m → Set V := fun i => {(e ⟨i.val, lt_of_lt_of_le i.isLt hm'⟩).val}
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨_, Set.mem_singleton _⟩
  · intro i
    refine { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_, nonempty := ⟨⟨_, Set.mem_singleton _⟩⟩ }
    have hxy : x = y := (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
    subst hxy
    exact Reachable.refl _
  · intro i j hij
    rw [Set.disjoint_singleton]
    intro heq
    apply hij
    have heq' : e ⟨i.val, lt_of_lt_of_le i.isLt hm'⟩ = e ⟨j.val, lt_of_lt_of_le j.isLt hm'⟩ :=
      Subtype.ext heq
    have hfin := e.injective heq'
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  · intro i j hij
    let ui := e ⟨i.val, lt_of_lt_of_le i.isLt hm'⟩
    let vj := e ⟨j.val, lt_of_lt_of_le j.isLt hm'⟩
    refine ⟨ui.val, Set.mem_singleton _, vj.val, Set.mem_singleton _, hclique ui.val ui.property vj.val vj.property ?_⟩
    intro heq
    apply hij
    have hfin := e.injective (Subtype.ext heq)
    exact Fin.ext (by simpa using congrArg Fin.val hfin)

private lemma indepSetFree_three_adj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (hind : G.IndepSetFree 3) {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hnxz : ¬ G.Adj x z) (hnyz : ¬ G.Adj y z) :
    G.Adj x y := by
  by_contra hnxy
  apply hind {x, y, z}
  rw [SimpleGraph.isNIndepSet_iff]
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact huv rfl
    · exact hnxy hadj
    · exact hnxz hadj
    · exact hnxy hadj.symm
    · exact huv rfl
    · exact hnyz hadj
    · exact hnxz hadj.symm
    · exact hnyz hadj.symm
    · exact huv rfl
  · rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
    simp [hxy, hxz]

private def target (V : Type) [Fintype V] := (Fintype.card V + 1) / 2

section
variable {V : Type} [Fintype V] (G : SimpleGraph V)

private theorem small_cliques (bad : ¬ HasCompleteMinor G (target V))
    (S : Finset V) (cl : G.IsClique S) : S.card < target V := by
  by_contra! big
  exact bad (hasCompleteMinor_of_clique_subset G S _ big (fun _ hx _ hy => cl hx hy))

set_option maxHeartbeats 1000000 in
/-- Two anticomplete nonempty sides outside a clique give a cover by two cliques.
Put each separator vertex complete to the left side on the left. -/
private theorem no_cut (ind : G.IndepSetFree 3) (bad : ¬ HasCompleteMinor G (target V))
    (S : Finset V) (cl : G.IsClique S) (L : V → Prop)
    (outside : ∀ z, L z → z ∉ S) (x y : V) (hx : L x) (hy : y ∉ S) (ny : ¬ L y)
    (sep : ∀ u v, L u → v ∉ S → ¬ L v → ¬ G.Adj u v) : False := by
  let P := fun z => L z ∨ (z ∈ S ∧ ∀ u, L u → G.Adj z u)
  let A := Finset.univ.filter P
  have acl : G.IsClique A := by
    intro u hu v hv ne
    change u ∈ A at hu
    change v ∈ A at hv
    rcases (Finset.mem_filter.mp hu).2 with lu | ⟨su, cu⟩ <;>
      rcases (Finset.mem_filter.mp hv).2 with lv | ⟨sv, cv⟩
    · exact indepSetFree_three_adj G ind (z := y) ne (fun eq => ny (eq ▸ lu)) (fun eq => ny (eq ▸ lv))
        (sep u y lu hy ny) (sep v y lv hy ny)
    · exact (cv u lu).symm
    · exact cu v lv
    · exact cl su sv ne
  have other (u v : V) (nu : ¬ P u) (nv : ¬ P v) (su : u ∈ S)
      (sv : v ∉ S) (ne : u ≠ v) : G.Adj u v := by
    have miss : ¬ ∀ w, L w → G.Adj u w := fun h => nu (.inr ⟨su,h⟩)
    push Not at miss
    obtain ⟨w, lw, uw⟩ := miss
    have nlv : ¬ L v := fun h => nv (.inl h)
    exact indepSetFree_three_adj G ind (z := w) ne (fun eq => outside w lw (eq ▸ su))
      (fun eq => nlv (eq.symm ▸ lw)) uw (fun h => sep w v lw sv nlv h.symm)
  have bcl : G.IsClique (↑(Aᶜ) : Set V) := by
    intro u hu v hv ne
    change u ∈ Aᶜ at hu
    change v ∈ Aᶜ at hv
    have nu : ¬ P u := fun h => Finset.mem_compl.mp hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have nv : ¬ P v := fun h => Finset.mem_compl.mp hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    by_cases su : u ∈ S
    · by_cases sv : v ∈ S
      · exact cl su sv ne
      · exact other u v nu nv su sv ne
    by_cases sv : v ∈ S
    · exact (other v u nv nu sv su ne.symm).symm
    have ul : ¬ L u := fun h => nu (.inl h)
    have vl : ¬ L v := fun h => nv (.inl h)
    exact indepSetFree_three_adj G ind (z := x) ne (fun eq => ul (eq.symm ▸ hx)) (fun eq => vl (eq.symm ▸ hx))
      (fun h => sep x u hx su ul h.symm) (fun h => sep x v hx sv vl h.symm)
  have hA := small_cliques G bad A acl
  have hB := small_cliques G bad Aᶜ bcl
  have total := Finset.card_add_card_compl A
  unfold target at hA hB
  omega

private theorem outside_connected (ind : G.IndepSetFree 3) (bad : ¬ HasCompleteMinor G (target V))
    (S : Finset V) (cl : G.IsClique S) : (G.induce (↑(Sᶜ) : Set V)).Connected := by
  have size := small_cliques G bad S cl
  unfold target at size
  have total := Finset.card_add_card_compl S
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (Sᶜ).card by omega)
  let H := G.induce (↑(Sᶜ) : Set V)
  let r : (↑(Sᶜ) : Set V) := ⟨x,hx⟩
  refine (connected_iff_exists_forall_reachable _).mpr ⟨r,?_⟩
  intro y
  by_contra miss
  let L := fun z : V => ∃ hz : z ∈ Sᶜ, H.Reachable r ⟨z,hz⟩
  have out (z) (hz : L z) : z ∉ S := Finset.mem_compl.mp hz.choose
  refine no_cut G ind bad S cl L out x y.val ⟨hx, Reachable.refl _⟩
    (Finset.mem_compl.mp y.property) (fun h => miss h.choose_spec) ?_
  intro u v hu hv nv edge
  obtain ⟨uout,reach⟩ := hu
  have vout : v ∈ Sᶜ := Finset.mem_compl.mpr hv
  have step : H.Adj ⟨u,uout⟩ ⟨v,vout⟩ := edge
  exact nv ⟨vout,reach.trans step.reachable⟩

set_option maxHeartbeats 1000000 in
/-- Contract the connected outside of the clique to the extra branch. -/
private theorem gap (ind : G.IndepSetFree 3) (bad : ¬ HasCompleteMinor G (target V))
    (S : Finset V) (cl : G.IsClique S) : S.card + 1 < target V := by
  have size := small_cliques G bad S cl
  have conn := outside_connected G ind bad S cl
  have touch (u : ↥S) : ∃ v ∈ Sᶜ, G.Adj u.val v := by
    by_contra! miss
    have other : G.IsClique (↑(Sᶜ) : Set V) := by
      intro x hx y hy ne
      change x ∈ Sᶜ at hx
      change y ∈ Sᶜ at hy
      have xu : x ≠ u.val := fun eq => Finset.mem_compl.mp hx (eq.symm ▸ u.property)
      have yu : y ≠ u.val := fun eq => Finset.mem_compl.mp hy (eq.symm ▸ u.property)
      exact indepSetFree_three_adj G ind ne xu yu
        (fun h => miss x hx h.symm) (fun h => miss y hy h.symm)
    have small := small_cliques G bad Sᶜ other
    have total := Finset.card_add_card_compl S
    unfold target at size small
    omega
  by_contra! big
  have count : Fintype.card (Option ↥S) = target V := by
    rw [Fintype.card_option, Fintype.card_coe]
    omega
  let e := (Fintype.equivFinOfCardEq count).symm
  let B : Option ↥S → Set V := fun o => match o with
    | none => ↑(Sᶜ)
    | some u => {u.val}
  have nonempty : ∀ o, (B o).Nonempty := by
    rintro (_ | u)
    · obtain ⟨v⟩ := conn.nonempty
      exact ⟨v.val,v.property⟩
    · exact ⟨u.val, Set.mem_singleton _⟩
  have connected : ∀ o, (G.induce (B o)).Connected := by
    rintro (_ | u)
    · exact conn
    · refine { preconnected := fun ⟨x,hx⟩ ⟨y,hy⟩ => ?_,
               nonempty := ⟨⟨u.val,Set.mem_singleton _⟩⟩ }
      have eq : x = y := (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
      subst eq
      exact Reachable.refl _
  have disjoint : ∀ o p, o ≠ p → Disjoint (B o) (B p) := by
    rintro (_ | u) (_ | v) ne
    · exact (ne rfl).elim
    · exact Set.disjoint_singleton_right.mpr (fun h => Finset.mem_compl.mp h v.property)
    · exact Set.disjoint_singleton_left.mpr (fun h => Finset.mem_compl.mp h u.property)
    · exact Set.disjoint_singleton.mpr (fun h => ne (congrArg some (Subtype.ext h)))
  have linked : ∀ o p, o ≠ p → ∃ u ∈ B o, ∃ v ∈ B p, G.Adj u v := by
    rintro (_ | u) (_ | v) ne
    · exact (ne rfl).elim
    · obtain ⟨w,hw,edge⟩ := touch v
      exact ⟨w,hw,v.val,Set.mem_singleton _,edge.symm⟩
    · obtain ⟨w,hw,edge⟩ := touch u
      exact ⟨u.val,Set.mem_singleton _,w,hw,edge⟩
    · exact ⟨u.val,Set.mem_singleton _,v.val,Set.mem_singleton _,
        cl u.property v.property (fun h => ne (congrArg some (Subtype.ext h)))⟩
  exact bad ⟨fun i => B (e i), fun i => nonempty (e i), fun i => connected (e i),
    fun i j h => disjoint (e i) (e j) (fun eq => h (e.injective eq)),
    fun i j h => linked (e i) (e j) (fun eq => h (e.injective eq))⟩

private def Residual : Prop :=
  G.IndepSetFree 3 ∧ G.Connected ∧ ¬ G.CliqueFree 3 ∧ 9 ≤ Fintype.card V ∧
  (∀ S : Finset V, G.IsClique S → S.card + 1 < target V) ∧
  (∀ v, Fintype.card V / 2 < G.degree v) ∧
  ∀ S : Finset V, G.IsClique S → (G.induce (↑(Sᶜ) : Set V)).Connected

private def DominatingEdge : Prop :=
  ∃ u v, G.Adj u v ∧ ∀ w, G.Adj u w ∨ G.Adj v w

end

/-- An adjacent pair can serve as one branch dominating the remaining vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Residual G → DominatingEdge G →
    HasCompleteMinor G (target V)

/-- Every edge has a common nonneighbor. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Residual G →
    (∀ u v, G.Adj u v → ∃ w, ¬ G.Adj u w ∧ ¬ G.Adj v w) →
    HasCompleteMinor G (target V)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_opg_seagull_problem_R1.H2 := by
  intro dom localCase V inst G ind conn _ triangle
  change HasCompleteMinor G (target V)
  by_contra bad
  have cliqueGap := gap G ind bad
  have large : 9 ≤ Fintype.card V := by
    unfold CliqueFree at triangle
    obtain ⟨S,hs⟩ := not_forall.mp triangle
    have h := not_not.mp hs
    have bound := cliqueGap S h.isClique
    rw [h.card_eq] at bound
    unfold target at bound
    omega
  have degreeBound (v : V) : Fintype.card V / 2 < G.degree v := by
    have clique : G.IsClique (Gᶜ.neighborFinset v) := by
      intro x hx y hy ne
      have xx := (G.compl_adj v x).mp ((Gᶜ.mem_neighborFinset v x).mp hx)
      have yy := (G.compl_adj v y).mp ((Gᶜ.mem_neighborFinset v y).mp hy)
      exact indepSetFree_three_adj G ind ne xx.1.symm yy.1.symm
        (fun h => xx.2 h.symm) (fun h => yy.2 h.symm)
    have bound := cliqueGap _ clique
    rw [card_neighborFinset_eq_degree, degree_compl] at bound
    unfold target at bound
    omega
  have core : Residual G :=
    ⟨ind, conn, triangle, large, cliqueGap, degreeBound, outside_connected G ind bad⟩
  by_cases edge : DominatingEdge G
  · exact bad (dom V G core edge)
  · apply bad
    apply localCase V G core
    intro u v huv
    by_contra missing
    apply edge
    refine ⟨u,v,huv,?_⟩
    intro w
    by_cases hu : G.Adj u w
    · exact Or.inl hu
    · exact Or.inr (Classical.byContradiction fun hv => missing ⟨w, hu, hv⟩)

end OMA.R_opg_seagull_problem_R1_H2_R1
