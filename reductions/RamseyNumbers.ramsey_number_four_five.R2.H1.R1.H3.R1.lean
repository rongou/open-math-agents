import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1

-- Reduction RamseyNumbers.ramsey_number_four_five.R2.H1.R1.H3.R1 of step RamseyNumbers.ramsey_number_four_five.R2.H1.R1.H3
-- Credit: @tic-top

/-
# Vertex excess in the regular tight case

Let `G` be `K₄`-free and `10`-regular on `24` vertices with `15` triangles at every vertex.
For a triangle `abc` the vertices adjacent to none of `a, b, c` number
`c(ab) + c(bc) + c(ca) - 6`, where `c` is the codegree.  Summing over triangles gives
`∑ v, s v = 2 * ∑ v, t v + 1440`, where `s v = ∑ x ∈ N(v), |N(v) ∩ N(x)|²` and `t v` is the
number of triangles in the non-neighbourhood of `v`.  So either some vertex has positive
excess `s v - 60 - 2 t v` (H2), or every vertex has excess zero (H3).  H1 is the triangle
bound for the non-neighbourhoods, which are `(4,4)`-graphs on `13` vertices with `35` edges.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1_H3_R1

open Finset
open scoped BigOperators

namespace Excess

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem pair_common (a b : V) :
    (univ.filter (fun w => ({a, b} : Finset V) ⊆ G.neighborFinset w)) =
      G.neighborFinset a ∩ G.neighborFinset b := by
  ext w
  simp [Finset.insert_subset_iff, SimpleGraph.adj_comm]

theorem incident_sum (v : V) (f : Finset V → ℕ) :
    ∑ x ∈ G.neighborFinset v, f {v, x} = ∑ e ∈ (G.cliqueFinset 2).filter (v ∈ ·), f e := by
  refine Finset.sum_bij (fun x _ => ({v, x} : Finset V)) ?_ ?_ ?_ ?_
  · intro x hx
    have adj := (G.mem_neighborFinset v x).mp hx
    refine Finset.mem_filter.mpr ⟨G.mem_cliqueFinset_iff.mpr ⟨?_, by simp [adj.ne]⟩, by simp⟩
    simpa [SimpleGraph.isClique_pair, adj.ne] using adj
  · intro x hx y hy eqn
    have xx := ((G.mem_neighborFinset v x).mp hx).ne
    have yy := ((G.mem_neighborFinset v y).mp hy).ne
    have eq := congrArg (fun e : Finset V => e.erase v) eqn
    simpa [xx, yy, Ne.symm xx, Ne.symm yy] using eq
  · intro e he
    obtain ⟨cl, hv⟩ := Finset.mem_filter.mp he
    have c := G.mem_cliqueFinset_iff.mp cl
    obtain ⟨a, b, ne, rfl⟩ := Finset.card_eq_two.mp c.card_eq
    have ab := c.isClique (Finset.mem_insert_self ..)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) ne
    rcases Finset.mem_insert.mp hv with rfl | h
    · exact ⟨b, (G.mem_neighborFinset _ _).mpr ab, rfl⟩
    · obtain rfl := Finset.mem_singleton.mp h
      exact ⟨a, (G.mem_neighborFinset _ _).mpr ab.symm, Finset.pair_comm ..⟩
  · intro x _
    rfl

theorem sum_pairs (f : Finset V → ℕ) :
    ∑ v, ∑ x ∈ G.neighborFinset v, f {v, x} = 2 * ∑ e ∈ G.cliqueFinset 2, f e := by
  rw [Finset.sum_congr rfl (fun v _ => incident_sum G v f)]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
    (G.mem_cliqueFinset_iff.mp he).card_eq]

theorem tri_through_edge (e : Finset V) (he : e ∈ G.cliqueFinset 2) :
    ((G.cliqueFinset 3).filter (e ⊆ ·)).card =
      (univ.filter (fun w => e ⊆ G.neighborFinset w)).card := by
  have c := G.mem_cliqueFinset_iff.mp he
  obtain ⟨a, b, ne, rfl⟩ := Finset.card_eq_two.mp c.card_eq
  have ab : G.Adj a b := c.isClique (by simp) (by simp) ne
  symm
  refine Finset.card_nbij (fun w => insert w {a, b}) ?_ ?_ ?_
  · intro w hw
    have hw' := (Finset.mem_filter.mp hw).2
    have wa : G.Adj w a := (G.mem_neighborFinset w a).mp (hw' (by simp))
    have wb : G.Adj w b := (G.mem_neighborFinset w b).mp (hw' (by simp))
    exact Finset.mem_filter.mpr ⟨G.mem_cliqueFinset_iff.mpr
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨wa, wb, ab⟩), Finset.subset_insert _ _⟩
  · intro w hw w' hw' h
    have hw1 := (Finset.mem_filter.mp hw).2
    have wa : G.Adj w a := (G.mem_neighborFinset w a).mp (hw1 (by simp))
    have wb : G.Adj w b := (G.mem_neighborFinset w b).mp (hw1 (by simp))
    have h' : insert w ({a, b} : Finset V) = insert w' {a, b} := h
    have hm : w ∈ insert w' ({a, b} : Finset V) := by
      rw [← h']
      exact Finset.mem_insert_self w _
    rcases Finset.mem_insert.mp hm with h1 | h1
    · exact h1
    · exfalso
      rcases Finset.mem_insert.mp h1 with h2 | h2
      · exact wa.ne h2
      · exact wb.ne (Finset.mem_singleton.mp h2)
  · intro T hT
    obtain ⟨hc, sub⟩ := Finset.mem_filter.mp hT
    have hT3 := G.mem_cliqueFinset_iff.mp hc
    obtain ⟨w, wT, wab⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({a, b} : Finset V).card < T.card by rw [Finset.card_pair ne, hT3.card_eq]; norm_num)
    have wa : w ≠ a := fun h => wab (by rw [h]; simp)
    have wb : w ≠ b := fun h => wab (by rw [h]; simp)
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro x hx
      rw [G.mem_neighborFinset]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hT3.isClique wT (sub (by simp)) wa
      · rw [Finset.mem_singleton.mp hx]
        exact hT3.isClique wT (sub (by simp)) wb
    · apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset wT sub
      · rw [hT3.card_eq, Finset.card_insert_of_notMem wab, Finset.card_pair ne]

theorem per_pair (red : G.CliqueFree 4) (T : Finset V) (hT : T ∈ G.cliqueFinset 3) (w : V) :
    (if T ⊆ (G.neighborFinset w)ᶜ then 1 else 0) + (T ∩ G.neighborFinset w).card =
      1 + ((G.cliqueFinset 2).filter (fun e => e ⊆ T ∧ e ⊆ G.neighborFinset w)).card := by
  have hT3 := G.mem_cliqueFinset_iff.mp hT
  have pw : ((G.cliqueFinset 2).filter (fun e => e ⊆ T ∧ e ⊆ G.neighborFinset w)) =
      (T ∩ G.neighborFinset w).powersetCard 2 := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_powersetCard, G.mem_cliqueFinset_iff,
      Finset.subset_inter_iff]
    constructor
    · rintro ⟨hc, h1, h2⟩
      exact ⟨⟨h1, h2⟩, hc.card_eq⟩
    · rintro ⟨⟨h1, h2⟩, hc⟩
      exact ⟨⟨hT3.isClique.subset h1, hc⟩, h1, h2⟩
  have le : (T ∩ G.neighborFinset w).card ≤ 2 := by
    by_contra! h
    have hST : T ∩ G.neighborFinset w = T :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hT3.card_eq]; omega)
    have sub : T ⊆ G.neighborFinset w := hST ▸ Finset.inter_subset_right
    exact red _ (hT3.insert fun x hx => (G.mem_neighborFinset w x).mp (sub hx))
  have empty : T ⊆ (G.neighborFinset w)ᶜ ↔ (T ∩ G.neighborFinset w).card = 0 := by
    rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty,
      Finset.subset_compl_iff_disjoint_right]
  have key : ∀ k : ℕ, k ≤ 2 → (if k = 0 then 1 else 0) + k = 1 + k.choose 2 := by
    intro k hk
    interval_cases k <;> rfl
  rw [pw, Finset.card_powersetCard, if_congr empty rfl rfl]
  exact key _ le

theorem triangle_balance (red : G.CliqueFree 4) (T : Finset V) (hT : T ∈ G.cliqueFinset 3) :
    (univ.filter (fun w => T ⊆ (G.neighborFinset w)ᶜ)).card + ∑ x ∈ T, G.degree x =
      Fintype.card V + ∑ e ∈ (G.cliqueFinset 2).filter (· ⊆ T),
        (univ.filter (fun w => e ⊆ G.neighborFinset w)).card := by
  have h := Finset.sum_congr (s₁ := (univ : Finset V)) rfl (fun w _ => per_pair G red T hT w)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  have h1 : ∑ w : V, (if T ⊆ (G.neighborFinset w)ᶜ then 1 else 0) =
      (univ.filter (fun w => T ⊆ (G.neighborFinset w)ᶜ)).card :=
    (Finset.card_filter _ _).symm
  have h2 : ∑ w : V, (T ∩ G.neighborFinset w).card = ∑ x ∈ T, G.degree x := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (w : V) (x : V) => x ∈ G.neighborFinset w) (s := univ) (t := T)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow, Finset.filter_mem_eq_inter] at this
    rw [this]
    apply Finset.sum_congr rfl
    intro x _
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [SimpleGraph.adj_comm]
  have h3 : ∑ w : V, ((G.cliqueFinset 2).filter (fun e => e ⊆ T ∧ e ⊆ G.neighborFinset w)).card =
      ∑ e ∈ (G.cliqueFinset 2).filter (· ⊆ T),
        (univ.filter (fun w => e ⊆ G.neighborFinset w)).card := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (w : V) (e : Finset V) => e ⊆ G.neighborFinset w) (s := univ)
      (t := (G.cliqueFinset 2).filter (· ⊆ T))
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow, Finset.filter_filter] at this
    exact this
  have h4 : ∑ _w : V, (1 : ℕ) = Fintype.card V := by simp
  omega

theorem global_balance (red : G.CliqueFree 4) (reg : ∀ v, G.degree v = 10) :
    (∑ w, ((G.cliqueFinset 3).filter (· ⊆ (G.neighborFinset w)ᶜ)).card) +
        (G.cliqueFinset 3).card * 30 =
      (G.cliqueFinset 3).card * Fintype.card V +
        ∑ e ∈ G.cliqueFinset 2, (univ.filter (fun w => e ⊆ G.neighborFinset w)).card ^ 2 := by
  have h := Finset.sum_congr (s₁ := G.cliqueFinset 3) rfl (fun T hT => triangle_balance G red T hT)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  have s1 : ∑ T ∈ G.cliqueFinset 3, (univ.filter (fun w => T ⊆ (G.neighborFinset w)ᶜ)).card =
      ∑ w, ((G.cliqueFinset 3).filter (· ⊆ (G.neighborFinset w)ᶜ)).card := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (w : V) (T : Finset V) => T ⊆ (G.neighborFinset w)ᶜ) (s := univ) (t := G.cliqueFinset 3)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
    exact this.symm
  have s2 : ∑ T ∈ G.cliqueFinset 3, ∑ x ∈ T, G.degree x = (G.cliqueFinset 3).card * 30 := by
    rw [Finset.sum_congr rfl (fun T hT => by
      rw [Finset.sum_congr rfl (fun x _ => reg x), Finset.sum_const, smul_eq_mul,
        (G.mem_cliqueFinset_iff.mp hT).card_eq] : ∀ T ∈ G.cliqueFinset 3, ∑ x ∈ T, G.degree x = 3 * 10)]
    rw [Finset.sum_const, smul_eq_mul]
  have s3 : ∑ T ∈ G.cliqueFinset 3, ∑ e ∈ (G.cliqueFinset 2).filter (· ⊆ T),
        (univ.filter (fun w => e ⊆ G.neighborFinset w)).card =
      ∑ e ∈ G.cliqueFinset 2, (univ.filter (fun w => e ⊆ G.neighborFinset w)).card ^ 2 := by
    have := Finset.sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow
      (fun (T : Finset V) (e : Finset V) => e ⊆ T) (s := G.cliqueFinset 3) (t := G.cliqueFinset 2)
      (f := fun _ e => (univ.filter (fun w => e ⊆ G.neighborFinset w)).card)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow, Finset.sum_const, smul_eq_mul] at this
    rw [this]
    apply Finset.sum_congr rfl
    intro e he
    rw [tri_through_edge G e he, sq]
  have s4 : ∑ T ∈ G.cliqueFinset 3, Fintype.card V = (G.cliqueFinset 3).card * Fintype.card V := by
    rw [Finset.sum_const, smul_eq_mul]
  omega

theorem anti_tri (v : V) : ((G.cliqueFinset 3).filter (· ⊆ (G.neighborFinset v)ᶜ)) =
    ((G.cliqueFinset 3).filter (· ⊆ Gᶜ.neighborFinset v)) := by
  rw [G.neighborFinset_compl]
  ext T
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hT, sub⟩
    refine ⟨hT, fun x hx => Finset.mem_sdiff.mpr ⟨sub hx, ?_⟩⟩
    intro hxv
    rw [Finset.mem_singleton] at hxv
    subst hxv
    have hc := G.mem_cliqueFinset_iff.mp hT
    obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne (show 1 < T.card by rw [hc.card_eq]; norm_num) x
    exact (Finset.mem_compl.mp (sub hy)) ((G.mem_neighborFinset _ _).mpr (hc.isClique hx hy hne.symm))
  · rintro ⟨hT, sub⟩
    exact ⟨hT, fun x hx => (Finset.mem_sdiff.mp (sub hx)).1⟩

theorem excess_identity (size : Fintype.card V = 24) (red : G.CliqueFree 4)
    (tight : ∀ v, G.degree v = 10 ∧ ((G.cliqueFinset 2).filter (· ⊆ G.neighborFinset v)).card = 15) :
    ∑ v, ∑ x ∈ G.neighborFinset v, (G.neighborFinset v ∩ G.neighborFinset x).card ^ 2 =
      2 * ∑ v, ((G.cliqueFinset 3).filter (· ⊆ Gᶜ.neighborFinset v)).card + 1440 := by
  have tri : (G.cliqueFinset 3).card = 120 := by
    have h : ∑ v, ((G.cliqueFinset 2).filter (· ⊆ G.neighborFinset v)).card =
        (G.cliqueFinset 3).card * 3 :=
      OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1.Counting.sum_inside_neighbors G 2
    rw [Finset.sum_congr rfl (fun v _ => (tight v).2), Finset.sum_const, Finset.card_univ, size,
      smul_eq_mul] at h
    omega
  have hs : ∑ v, ∑ x ∈ G.neighborFinset v, (G.neighborFinset v ∩ G.neighborFinset x).card ^ 2 =
      2 * ∑ e ∈ G.cliqueFinset 2, (univ.filter (fun w => e ⊆ G.neighborFinset w)).card ^ 2 := by
    have := sum_pairs G (fun e => (univ.filter (fun w => e ⊆ G.neighborFinset w)).card ^ 2)
    simp only [pair_common] at this
    exact this
  have ht := global_balance G red (fun v => (tight v).1)
  simp only [anti_tri, size, tri] at ht
  omega

end Excess

/-- Every `(4,4)`-graph on `13` vertices with `35` edges has at least `18` triangles. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (B : SimpleGraph V) [DecidableRel B.Adj],
    Fintype.card V = 13 → B.CliqueFree 4 → Bᶜ.CliqueFree 4 → (B.cliqueFinset 2).card = 35 →
      18 ≤ (B.cliqueFinset 3).card

/-- The regular tight case has no vertex of positive excess. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v, G.degree v = 10 ∧ ((G.cliqueFinset 2).filter (· ⊆ G.neighborFinset v)).card = 15) →
    (∀ v, 18 ≤ ((G.cliqueFinset 3).filter (· ⊆ Gᶜ.neighborFinset v)).card) →
    ∀ v, 2 * ((G.cliqueFinset 3).filter (· ⊆ Gᶜ.neighborFinset v)).card + 60 <
      ∑ x ∈ G.neighborFinset v, (G.neighborFinset v ∩ G.neighborFinset x).card ^ 2 → False

/-- The regular tight case with excess zero at every vertex is impossible. -/
def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v, G.degree v = 10 ∧ ((G.cliqueFinset 2).filter (· ⊆ G.neighborFinset v)).card = 15) →
    (∀ v, 18 ≤ ((G.cliqueFinset 3).filter (· ⊆ Gᶜ.neighborFinset v)).card ∧
      ∑ x ∈ G.neighborFinset v, (G.neighborFinset v ∩ G.neighborFinset x).card ^ 2 =
        2 * ((G.cliqueFinset 3).filter (· ⊆ Gᶜ.neighborFinset v)).card + 60) → False

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1.H3 := by
  intro thirteen pos zero G _ red blue tight
  have floor (v : Fin 24) : 18 ≤ ((G.cliqueFinset 3).filter (· ⊆ Gᶜ.neighborFinset v)).card := by
    have card : (Gᶜ.neighborFinset v).card = 13 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.degree_compl, Fintype.card_fin,
        (tight v).1]
    have free : Gᶜ.CliqueFreeOn (Gᶜ.neighborFinset v) 4 := by
      intro t ht hc
      exact blue _ (hc.insert fun x hx => (Gᶜ.mem_neighborFinset v x).mp (ht hx))
    have edges : ((G.cliqueFinset 2).filter (· ⊆ Gᶜ.neighborFinset v)).card = 35 := by
      have e2 := OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1.Counting.sum_degrees_eq G
      rw [Finset.sum_congr rfl (fun w _ => (tight w).1), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul] at e2
      have h := OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1.Counting.cut_balance G
        (G.neighborFinset v)
      rw [OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1.Counting.anti_edges_eq, (tight v).2,
        Finset.sum_congr rfl (fun w _ => (tight w).1), Finset.sum_const, smul_eq_mul,
        G.card_neighborFinset_eq_degree, (tight v).1] at h
      omega
    generalize Gᶜ.neighborFinset v = s at card free edges ⊢
    rw [OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1.Counting.inside_eq_induced]
    have eq : (G.induce (s : Set (Fin 24)))ᶜ = Gᶜ.induce (s : Set (Fin 24)) := by
      ext a b
      change (a ≠ b ∧ ¬G.Adj a.val b.val) ↔ (a.val ≠ b.val ∧ ¬G.Adj a.val b.val)
      simp
    apply thirteen (G.induce (s : Set (Fin 24))) (by simpa using card)
      ((G.cliqueFree_induce_iff _ _).mpr red.cliqueFreeOn)
    · rw [eq]
      exact (Gᶜ.cliqueFree_induce_iff _ _).mpr free
    · rw [← OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1.Counting.inside_eq_induced]
      exact edges
  have ident := Excess.excess_identity G (by simp) red tight
  by_cases hp : ∃ v, 2 * ((G.cliqueFinset 3).filter (· ⊆ Gᶜ.neighborFinset v)).card + 60 <
      ∑ x ∈ G.neighborFinset v, (G.neighborFinset v ∩ G.neighborFinset x).card ^ 2
  · obtain ⟨v, hv⟩ := hp
    exact pos G red blue tight floor v hv
  · simp only [not_exists, not_lt] at hp
    refine zero G red blue tight (fun v => ⟨floor v, ?_⟩)
    apply le_antisymm (hp v)
    by_contra! hlt
    have ss := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin 24))) (fun w _ => hp w)
      ⟨v, Finset.mem_univ _, hlt⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at ss
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at ss
    omega

end OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1_H3_R1
