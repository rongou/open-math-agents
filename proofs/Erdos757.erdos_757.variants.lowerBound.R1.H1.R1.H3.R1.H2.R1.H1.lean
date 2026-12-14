import OMAReductions.R_Erdos757_erdos_757_variants_lowerBound_R1_H1_R1_H3_R1_H2_R1

/-!
# A localized degree-three case of the Henning–Yeo transversal bound

The underlying transversal theorem is due to Henning and Yeo,
DOI 10.1007/s00373-021-02285-x. This proof closes a localized step of its
formalization. Deleting the degree-three center leaves maximum degree two.
A strengthened dual matching estimate supplies the three units of slack needed
to restore that center. The at-most-five-edge case is handled constructively:
two disjoint extra triples on the seven-point star force the excluded configuration.

The Tutte–Berge formalization and dual matching extraction below are adapted from
`proofs/Erdos757.erdos_757.variants.lowerBound.R1.H1.R1.H3.R1.H1.lean`
in lefttosolve2/open-math-agents. The former retains its original author credit
and Apache-2.0 license below. The strengthened incidence bound, localized
induction-free argument, and small configuration proof are new to this submission.
-/

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! The Tutte–Berge formula below is adapted from Juan Pablo Traverso Gianini,
 jtraverso/berge-matching, commit f01d042c071c778fb3f432312356136a92369076,
 Apache-2.0. The dual matching extraction is adapted from the existing OMA proof
 cited above; the strengthened incidence count appears in OMA757Strong below. -/

open SimpleGraph

namespace BergeMatching

variable {V : Type*}

/-- The number of connected components of odd order of `G − U` (as in Mathlib's
`SimpleGraph.IsTutteViolator`). -/
noncomputable def oddCount (G : SimpleGraph V) (U : Set V) : ℕ :=
  ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard
lemma ncard_oddComponents_congr {W W' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'}
    (e : H ≃g H') : H.oddComponents.ncard = H'.oddComponents.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr (e.connectedComponentEquiv.subtypeEquiv fun c => ?_)
  simp only [Set.mem_ofPred_eq]
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (ConnectedComponent.isoEquivSupp e c)]

open Finset in
lemma ncard_verts_eq_two_mul [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) : M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  have := Fintype.ofFinite V
  have h := M.spanningCoe.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v, M.spanningCoe.degree v = if v ∈ M.verts then 1 else 0 := by
    intro v
    rw [Subgraph.degree_spanningCoe]
    split_ifs with hv
    · exact (Subgraph.isMatching_iff_forall_degree.1 hM) v hv
    · exact Subgraph.degree_of_notMem_verts hv
  simp only [hdeg, Finset.sum_boole, Nat.cast_id] at h
  have e1 : M.verts.ncard = #{x | x ∈ M.verts} := by
    rw [← Set.ncard_coe_finset]; congr; ext; simp
  have e2 : M.edgeSet.ncard = #M.spanningCoe.edgeFinset := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset, Subgraph.edgeSet_spanningCoe]
  rw [e1, e2, h]

/-- The graph `G` with `d` extra universal vertices. -/
def aug (G : SimpleGraph V) (d : ℕ) : SimpleGraph (V ⊕ Fin d) where
  Adj x y := x ≠ y ∧ ∀ a b, x = .inl a → y = .inl b → G.Adj a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun a b hx hy => (h.2 b a hy hx).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp] private lemma aug_adj_inl_inl {G : SimpleGraph V} {d : ℕ} {a b : V} :
    (aug G d).Adj (.inl a) (.inl b) ↔ G.Adj a b := by
  change _ ∧ _ ↔ _
  refine ⟨fun h => h.2 a b rfl rfl, fun h => ⟨fun h' => h.ne (Sum.inl_injective h'), ?_⟩⟩
  rintro a' b' ha hb
  cases ha; cases hb; exact h

@[simp] private lemma aug_adj_inl_inr {G : SimpleGraph V} {d : ℕ} {a : V} {i : Fin d} :
    (aug G d).Adj (.inl a) (.inr i) :=
  show _ ∧ _ from ⟨Sum.inl_ne_inr, fun _ _ _ h => by cases h⟩

@[simp] private lemma aug_adj_inr_inl {G : SimpleGraph V} {d : ℕ} {a : V} {i : Fin d} :
    (aug G d).Adj (.inr i) (.inl a) :=
  aug_adj_inl_inr.symm

/-- The set of vertices of `aug G d` corresponding to `U` together with all new vertices. -/
def augSet (U : Set V) (d : ℕ) : Set (V ⊕ Fin d) := Sum.inl '' U ∪ Set.range Sum.inr

@[simp] private lemma inl_mem_augSet {U : Set V} {d : ℕ} {a : V} :
    (Sum.inl a : V ⊕ Fin d) ∈ augSet U d ↔ a ∈ U := by
  simp [augSet]

@[simp] private lemma inr_mem_augSet {U : Set V} {d : ℕ} {i : Fin d} :
    (Sum.inr i : V ⊕ Fin d) ∈ augSet U d := by
  simp [augSet]

lemma ncard_augSet [Finite V] (U : Set V) (d : ℕ) : (augSet U d).ncard = U.ncard + d := by
  rw [augSet, Set.ncard_union_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  simp

lemma oddCount_aug_augSet [Finite V] (G : SimpleGraph V) (U : Set V) (d : ℕ) :
    oddCount (aug G d) (augSet U d) = oddCount G U := by
  let f : ((⊤ : G.Subgraph).deleteVerts U).verts →
      ((⊤ : (aug G d).Subgraph).deleteVerts (augSet U d)).verts :=
    fun a => ⟨Sum.inl a.1, by
      have := a.2
      simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
        true_and, augSet, Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right,
        Set.mem_range, reduceCtorEq, exists_false, or_false] at this ⊢
      exact this⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨x, hx⟩
    simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
      true_and, augSet, Set.mem_union, Set.mem_image, Set.mem_range, not_or] at hx
    rcases x with a | i
    · refine ⟨⟨a, ?_⟩, rfl⟩
      simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
        true_and]
      exact fun ha => hx.1 ⟨a, ha, rfl⟩
    · exact absurd ⟨i, rfl⟩ hx.2
  let e : ((⊤ : G.Subgraph).deleteVerts U).coe ≃g
      ((⊤ : (aug G d).Subgraph).deleteVerts (augSet U d)).coe :=
    { Equiv.ofBijective f hf with
      map_rel_iff' := by
        intro a b
        simp [f, inl_mem_augSet] }
  exact (ncard_oddComponents_congr e).symm

/-- The copy of a subgraph `M` of `G` inside `aug G d`. -/
def liftSub {G : SimpleGraph V} (M : G.Subgraph) (d : ℕ) : (aug G d).Subgraph where
  verts := Sum.inl '' M.verts
  Adj x y := ∃ a b, x = .inl a ∧ y = .inl b ∧ M.Adj a b
  adj_sub := by grind [aug_adj_inl_inl.2]
  edge_vert := by
    rintro _ _ ⟨a, b, rfl, rfl, h⟩
    exact ⟨a, M.edge_vert h, rfl⟩
  symm := ⟨by
    rintro _ _ ⟨a, b, rfl, rfl, h⟩
    exact ⟨b, a, rfl, rfl, h.symm⟩⟩

lemma liftSub_isMatching {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) (d : ℕ) :
    (liftSub M d).IsMatching := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨b, hb, hu⟩ := hM ha
  refine ⟨.inl b, ⟨a, b, rfl, rfl, hb⟩, ?_⟩
  rintro _ ⟨a', b', h1, rfl, h⟩
  cases h1
  rw [hu b' h]

lemma card_deleteVerts_add [Finite V] (G : SimpleGraph V) (U : Set V) :
    Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts + U.ncard = Nat.card V := by
  have : ((⊤ : G.Subgraph).deleteVerts U).verts = Uᶜ := by ext; simp
  rw [this, Nat.card_coe_set_eq, add_comm, Set.ncard_add_ncard_compl]

lemma aug_no_tutteViolator [Finite V] (G : SimpleGraph V) (d : ℕ)
    (hd : ∀ U : Set V, oddCount G U ≤ U.ncard + d) (hpar : Even (Nat.card V + d))
    (W : Set (V ⊕ Fin d)) : ¬ (aug G d).IsTutteViolator W := by
  intro hW
  rw [IsTutteViolator] at hW
  by_cases h : ∀ i, Sum.inr i ∈ W
  · have hWeq : W = augSet (Sum.inl ⁻¹' W) d := by
      ext x
      rcases x with a | i
      · simp
      · simp [h i]
    have h1 : oddCount (aug G d) W ≤ W.ncard := by
      rw [hWeq, oddCount_aug_augSet, ncard_augSet]
      exact hd _
    exact absurd hW (not_lt.2 h1)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    set H := ((⊤ : (aug G d).Subgraph).deleteVerts W).coe
    have hj : (Sum.inr i : V ⊕ Fin d) ∈ ((⊤ : (aug G d).Subgraph).deleteVerts W).verts := by
      simpa using hi
    have hconn : ∀ x : ((⊤ : (aug G d).Subgraph).deleteVerts W).verts,
        H.connectedComponentMk x = H.connectedComponentMk ⟨_, hj⟩ := by
      rintro ⟨x, hx⟩
      by_cases hxi : x = Sum.inr i
      · subst hxi; rfl
      · apply ConnectedComponent.connectedComponentMk_eq_of_adj
        have hx' : x ∉ W := by simpa using hx
        simp only [H, Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.verts_top,
          Set.mem_univ, true_and, Subgraph.top_adj]
        refine ⟨hx', hi, ?_⟩
        rcases x with a | i'
        · exact aug_adj_inl_inr
        · refine ⟨hxi, fun _ _ h _ => by cases h⟩
    have hle : H.oddComponents.ncard ≤ 1 := by
      refine (Set.ncard_le_one (Set.toFinite _)).2 fun c _ c' _ => ?_
      induction c using ConnectedComponent.ind
      induction c' using ConnectedComponent.ind
      grind
    have hW0 : W.ncard = 0 := by
      change W.ncard < H.oddComponents.ncard at hW
      omega
    have hodd : Odd H.oddComponents.ncard := by
      change W.ncard < H.oddComponents.ncard at hW
      grind
    rw [odd_ncard_oddComponents] at hodd
    have := card_deleteVerts_add (aug G d) W
    rw [hW0, Nat.card_sum, Nat.card_eq_fintype_card (α := Fin d), Fintype.card_fin] at this
    rw [Nat.add_zero] at this
    change Odd (Nat.card ((⊤ : (aug G d).Subgraph).deleteVerts W).verts) at hodd
    rw [this] at hodd
    exact (Nat.not_even_iff_odd.2 hodd) hpar
theorem two_mul_card_add_le [Finite V] {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    (U : Set V) : 2 * M.edgeSet.ncard + oddCount G U ≤ Nat.card V + U.ncard := by
  classical
  set d := (M.vertsᶜ).ncard with hd
  let s : Set (V ⊕ Fin d) := Sum.inl '' M.vertsᶜ
  let t : Set (V ⊕ Fin d) := Set.range Sum.inr
  have hst : Disjoint s t := by aesop
  have hcard : Nat.card s = Nat.card t := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨f⟩ := Finite.card_eq.1 hcard
  have hadj : ∀ v : s, (aug G d).Adj v (f v) := by
    rintro ⟨_, a, _, rfl⟩
    generalize f _ = y
    obtain ⟨_, i, rfl⟩ := y
    simp
  obtain ⟨M2, hM2v, hM2⟩ := Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv hst f hadj
  have hM1 := liftSub_isMatching hM d
  have hdisj : Disjoint (liftSub M d).support M2.support := by
    rw [hM1.support_eq_verts, hM2.support_eq_verts, hM2v, Set.disjoint_union_right]
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      cases hab
      exact hb ha
    · rw [Set.disjoint_left]
      rintro _ ⟨a, _, rfl⟩ ⟨i, hi⟩
      cases hi
  have hperf : (liftSub M d ⊔ M2).IsPerfectMatching := by
    refine ⟨hM1.sup hM2 hdisj, fun x => ?_⟩
    rw [Subgraph.verts_sup, hM2v]
    rcases x with a | i
    · by_cases ha : a ∈ M.verts
      · exact Or.inl ⟨a, ha, rfl⟩
      · aesop
    · tauto
  have h1 := not_isTutteViolator_of_isPerfectMatching hperf (augSet U d)
  rw [IsTutteViolator, not_lt] at h1
  have h2 : oddCount (aug G d) (augSet U d) ≤ U.ncard + d := by
    rw [← ncard_augSet]; exact h1
  rw [oddCount_aug_augSet] at h2
  have h3 := Set.ncard_add_ncard_compl M.verts
  rw [ncard_verts_eq_two_mul hM] at h3
  omega

/-- **The Tutte–Berge formula.** A finite graph has a matching `M` and a vertex set `U` with
`2 |M| + odd(G − U) = |V| + |U|`. -/
theorem exists_tutte_berge [Finite V] (G : SimpleGraph V) :
    ∃ (M : G.Subgraph) (U : Set V), M.IsMatching ∧
      2 * M.edgeSet.ncard + oddCount G U = Nat.card V + U.ncard := by
  classical
  obtain ⟨U0, hU0⟩ := Finite.exists_max (fun U : Set V => (oddCount G U : ℤ) - U.ncard)
  have hge : U0.ncard ≤ oddCount G U0 := by
    have := hU0 ∅
    simp only [Set.ncard_empty, Nat.cast_zero, sub_zero] at this
    omega
  set d := oddCount G U0 - U0.ncard with hd
  have hdU : ∀ U : Set V, oddCount G U ≤ U.ncard + d := by grind
  have hpar : Even (Nat.card V + d) := by
    have h1 := (odd_ncard_oddComponents (G := ((⊤ : G.Subgraph).deleteVerts U0).coe))
    have h2 := card_deleteVerts_add G U0
    change Odd (oddCount G U0) ↔ _ at h1
    grind
  obtain ⟨M', hM'⟩ := tutte.2 (aug_no_tutteViolator G d hdU hpar)
  let M : G.Subgraph :=
    { verts := {a | ∃ b, M'.Adj (.inl a) (.inl b)}
      Adj a b := M'.Adj (.inl a) (.inl b)
      adj_sub := fun h => aug_adj_inl_inl.1 (M'.adj_sub h)
      edge_vert := fun h => ⟨_, h⟩
      symm := ⟨fun _ _ h => h.symm⟩ }
  have hM : M.IsMatching := by
    rintro a ⟨b, hb⟩
    exact ⟨b, hb, fun c hc => Sum.inl_injective (hM'.1.eq_of_adj_left hc hb)⟩
  have hp : ∀ a : V, ∃ y, M'.Adj (.inl a) y := fun a => (hM'.1 (hM'.2 (.inl a))).exists
  choose p hp using hp
  have hcompl : (M.vertsᶜ).ncard ≤ d := by
    have := Set.ncard_le_ncard_of_injOn (s := M.vertsᶜ)
      (t := Set.range (Sum.inr : Fin d → V ⊕ Fin d)) p ?_ ?_
    · rwa [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
        Fintype.card_fin] at this
    · intro a ha
      rcases hpa : p a with b | i
      · grind
      · exact ⟨i, rfl⟩
    · intro a _ a' _ h
      have := hM'.1.eq_of_adj_right (hp a) (h ▸ hp a')
      exact Sum.inl_injective this
  have hweak := two_mul_card_add_le hM U0
  have h3 := Set.ncard_add_ncard_compl M.verts
  rw [ncard_verts_eq_two_mul hM] at h3
  exact ⟨M, U0, hM, by omega⟩

end BergeMatching

namespace OMA757Dual
open Finset SimpleGraph
open scoped Classical

lemma extract {A : Finset ℝ} {E : Finset (Finset ℝ)}
    (uniform : ∀ e ∈ E, e ⊆ A ∧ e.card = 3)
    (deg : ∀ v ∈ A, (E.filter fun e => v ∈ e).card ≤ 2)
    (G : SimpleGraph E) (graph : ∀ i j : E, G.Adj i j ↔ i ≠ j ∧ (i.val ∩ j.val).Nonempty)
    (M : G.Subgraph) (hm : M.IsMatching) :
    let L := fun v : ℝ => E.filter fun e => v ∈ e
    ∃ T ⊆ A, T.card = M.edgeSet.ncard ∧ (∀ v ∈ T, (L v).card = 2) ∧
      (T : Set ℝ).PairwiseDisjoint L := by
  classical
  intro L
  let : Fintype M.edgeSet := Fintype.ofFinite _
  have ends (z : M.edgeSet) : ∃ i j : E, z.val = s(i,j) ∧ M.Adj i j := by
    obtain ⟨z,hz⟩ := z
    induction z using Sym2.ind with
    | _ i j => exact ⟨i,j,rfl,hz⟩
  choose i j form adj using ends
  have cross (z : M.edgeSet) := (graph _ _).mp (M.adj_sub (adj z))
  choose w hw using fun z => (cross z).2
  have inside (z) : w z ∈ A := (uniform _ (i z).property).1 (mem_inter.mp (hw z)).1
  have ne (z) : (i z).val ≠ (j z).val := fun h => (cross z).1 (Subtype.ext h)
  have both (z) : L (w z) = {(i z).val,(j z).val} := by
    symm
    apply eq_of_subset_of_card_le
    · grind
    · grind
  have recover (z) (e) (he : e ∈ L (w z)) :
      ∃ t : M.verts, t.val.val = e ∧ hm.toEdge t = z := by
    rw [both] at he
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl | rfl
    · refine ⟨⟨_,(adj z).fst_mem⟩,rfl,?_⟩
      rw [hm.toEdge_eq_of_adj (adj z)]
      exact Subtype.ext (form z).symm
    · refine ⟨⟨_,(adj z).snd_mem⟩,rfl,?_⟩
      rw [hm.toEdge_eq_of_adj (adj z).symm]
      exact Subtype.ext ((Sym2.eq_swap ..).trans (form z).symm)
  have same (z z') (e) (he : e ∈ L (w z)) (he' : e ∈ L (w z')) : z=z' := by
    obtain ⟨t,ht,eq⟩ := recover z e he
    obtain ⟨t',ht',eq'⟩ := recover z' e he'
    grind
  have inj : Function.Injective w := by
    intro z z' h
    have he : (i z).val ∈ L (w z) := by rw [both]; simp
    exact same z z' _ he (h ▸ he)
  refine ⟨univ.image w,?_,?_,?_,?_⟩
  · grind
  · rw [card_image_of_injective _ inj,card_univ,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  · grind
  · intro v hv u hu ne
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    obtain ⟨z',_,rfl⟩ := mem_image.mp hu
    exact disjoint_left.mpr (fun {e} h₁ h₂ => ne (congrArg w (same z z' e h₁ h₂)))

end OMA757Dual

open Finset SimpleGraph
open scoped Classical

namespace OMA757Strong

lemma union_three_lower {A : Finset ℝ} {E V : Finset (Finset ℝ)}
    (uniform : ∀ e ∈ E, e ⊆ A ∧ e.card = 3)
    (linear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    (sub : V ⊆ E) (size : V.card = 3) : 6 ≤ (V.biUnion id).card := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp size
  have ha : a ∈ E := sub (by simp)
  have hb : b ∈ E := sub (by simp)
  have hc : c ∈ E := sub (by simp)
  have ca := (uniform a ha).2
  have cb := (uniform b hb).2
  have cc := (uniform c hc).2
  have ab := linear a ha b hb hab
  have ac := linear a ha c hc hac
  have bc := linear b hb c hc hbc
  have uab := card_union_add_card_inter a b
  have uabc := card_union_add_card_inter (a ∪ b) c
  have iabc : ((a ∪ b) ∩ c).card ≤ (a ∩ c).card + (b ∩ c).card := by grind [union_inter_distrib_right]
  have size : 6 ≤ ((a ∪ b) ∪ c).card := by omega
  simpa [biUnion_insert, biUnion_singleton, union_assoc] using size

lemma incidence_count {A : Finset ℝ} {E V : Finset (Finset ℝ)}
    (uniform : ∀ e ∈ E, e ⊆ A ∧ e.card = 3)
    (linear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    (deg : ∀ v ∈ A, (E.filter fun e => v ∈ e).card ≤ 2) (sub : V ⊆ E) :
    let X := V.biUnion id
    11*V.card + (if Odd V.card then 17 else 0) + 2*min V.card 3 ≤ 10*X.card := by
  classical
  intro X
  have each {e} (he : e ∈ V) : e ⊆ X := fun v hv => mem_biUnion.mpr ⟨e,he,hv⟩
  have toA : X ⊆ A := by grind
  have lo (e) (he : e ∈ V) : 3 ≤ (X.bipartiteAbove (fun e v => v ∈ e) e).card := by
    rw [show X.bipartiteAbove (fun e v => v ∈ e) e = e by
      ext v
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨each he h,h⟩⟩,
      (uniform e (sub he)).2]
  have hi (v) (hv : v ∈ X) : (V.bipartiteBelow (fun e v => v ∈ e) v).card ≤ 2 :=
    (card_le_card (filter_subset_filter _ sub)).trans (deg v (toA hv))
  have count := card_nsmul_le_card_nsmul (R := ℕ) (fun (e : Finset ℝ) (v : ℝ) => v ∈ e) lo hi
  change V.card * 3 ≤ X.card * 2 at count
  split_ifs with odd
  · obtain ⟨k,hk⟩ := odd
    by_cases three : V.card = 3
    · have bound := union_three_lower uniform linear sub three
      change 6 ≤ X.card at bound
      omega
    · obtain ⟨e,he⟩ := card_pos.mp (show 0<V.card by omega)
      have large := card_le_card (each he)
      rw [(uniform e (sub he)).2] at large
      omega
  · omega

lemma min_sum_le_sum_min {α : Type*} (s : Finset α) (f : α → ℕ) (k : ℕ) :
    min (∑ a ∈ s, f a) k ≤ ∑ a ∈ s, min (f a) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    omega

lemma barrier_bound {A : Finset ℝ} {E : Finset (Finset ℝ)}
    (uniform : ∀ e ∈ E, e ⊆ A ∧ e.card = 3)
    (linear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    (deg : ∀ v ∈ A, (E.filter fun e => v ∈ e).card ≤ 2) (large : 3 ≤ E.card)
    (G : SimpleGraph E) (graph : ∀ i j : E, G.Adj i j ↔ i ≠ j ∧ (i.val ∩ j.val).Nonempty)
    (S : Set E) : 11*E.card + 17*BergeMatching.oddCount G S + 6 ≤ 10*A.card + 17*S.ncard := by
  classical
  let R := (⊤ : G.Subgraph).deleteVerts S
  let C := R.coe.ConnectedComponent
  let : Fintype R.verts := Fintype.ofFinite _
  let : Fintype C := Fintype.ofFinite _
  let edge (i : R.verts) : Finset ℝ := i.val.val
  have ei : Function.Injective edge := fun _ _ h => Subtype.ext (Subtype.ext h)
  let V (c : C) := c.supp.toFinset.image edge
  let X (c : C) := (V c).biUnion id
  have vsub (c : C) : V c ⊆ E := by grind
  have xsub (c : C) : X c ⊆ A := by grind
  have vc (c : C) : (V c).card = c.supp.ncard := by
    rw [show (V c).card = c.supp.toFinset.card from card_image_of_injective _ ei,Set.ncard_eq_toFinset_card']
  have fiber (c : C) : c.supp.toFinset = univ.filter (fun i : R.verts => R.coe.connectedComponentMk i = c) := by aesop
  have total : (∑ c : C, (V c).card) = Nat.card R.verts := by
    simp_rw [vc,Set.ncard_eq_toFinset_card',fiber]
    simpa using (card_eq_sum_card_fiberwise (s:=univ) (t:=(univ : Finset C))
      (f:=R.coe.connectedComponentMk) (fun _ _ => mem_univ _)).symm
  have odd : (∑ c : C, if Odd (V c).card then 17 else 0) = 17*BergeMatching.oddCount G S := by
    simp_rw [vc]
    rw [← sum_filter]
    simp only [sum_const,nsmul_eq_mul]
    rw [Nat.mul_comm]
    congr 1
    change (univ.filter fun c : C => Odd c.supp.ncard).card = R.coe.oddComponents.ncard
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    grind
  have disj : ((univ : Finset C) : Set C).PairwiseDisjoint X := by
    intro c _ d _ ne
    apply Finset.disjoint_left.mpr
    intro x hc hd
    obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hc
    obtain ⟨f,hf,hxf⟩ := mem_biUnion.mp hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
    have hci := (ConnectedComponent.mem_supp_iff c i).mp (Set.mem_toFinset.mp hi)
    have hdj := (ConnectedComponent.mem_supp_iff d j).mp (Set.mem_toFinset.mp hj)
    apply ne
    rw [← hci,← hdj]
    by_cases eq : i = j
    · rw [eq]
    · apply ConnectedComponent.connectedComponentMk_eq_of_adj
      exact ⟨i.property,j.property,(graph _ _).mpr ⟨fun h => eq (Subtype.ext h),x,mem_inter.mpr ⟨hxe,hxf⟩⟩⟩
  have parts : (∑ c : C,(X c).card) ≤ A.card := by
    rw [← card_biUnion disj]
    exact card_le_card (fun x hx => by
      obtain ⟨c,_,h⟩ := mem_biUnion.mp hx
      exact xsub c h)
  have sum := sum_le_sum (s:=(univ : Finset C)) (fun c _ => incidence_count uniform linear deg (vsub c))
  change (∑ c : C, (11*(V c).card + (if Odd (V c).card then 17 else 0) + 2*min (V c).card 3)) ≤ ∑ c : C,10*(X c).card at sum
  rw [sum_add_distrib, sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,total,odd] at sum
  have card := BergeMatching.card_deleteVerts_add G S
  change Nat.card R.verts + S.ncard = Nat.card E at card
  rw [show Nat.card E = E.card by simp] at card
  have clipped := min_sum_le_sum_min (univ : Finset C) (fun c => (V c).card) 3
  rw [total] at clipped
  omega

lemma matching_strong {A : Finset ℝ} {E : Finset (Finset ℝ)}
    (uniform : ∀ e ∈ E, e ⊆ A ∧ e.card = 3)
    (linear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    (deg : ∀ v ∈ A, (E.filter fun e => v ∈ e).card ≤ 2) (large : 3 ≤ E.card) :
    let L := fun v : ℝ => E.filter fun e => v ∈ e
    ∃ M ⊆ A, (∀ v ∈ M, (L v).card = 2) ∧ (M : Set ℝ).PairwiseDisjoint L ∧
      14*E.card + 3 ≤ 5*A.card + 17*M.card := by
  classical
  intro L
  let G : SimpleGraph E := {
    Adj := fun i j => i ≠ j ∧ (i.val ∩ j.val).Nonempty
    symm := ⟨fun _ _ h => ⟨h.1.symm,by rw [inter_comm]; exact h.2⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  obtain ⟨M,S,hm,hsize⟩ := BergeMatching.exists_tutte_berge G
  have bound := barrier_bound uniform linear deg large G (fun _ _ => Iff.rfl) S
  obtain ⟨T,sub,size,two,disj⟩ := OMA757Dual.extract uniform deg G (fun _ _ => Iff.rfl) M hm
  refine ⟨T,sub,two,disj,?_⟩
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe] at hsize
  omega

lemma transversal_strong {A : Finset ℝ} {E : Finset (Finset ℝ)}
    (uniform : ∀ e ∈ E, e ⊆ A ∧ e.card = 3)
    (linear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    (deg : ∀ v ∈ A, (E.filter fun e => v ∈ e).card ≤ 2) (large : 3 ≤ E.card) :
    ∃ T ⊆ A, (∀ e ∈ E, (e ∩ T).Nonempty) ∧ 17*T.card + 3 ≤ 5*A.card+3*E.card := by
  classical
  let L := fun v : ℝ => E.filter fun e => v ∈ e
  obtain ⟨M,hM,two,disj,lower⟩ := matching_strong uniform linear deg large
  let B := M.biUnion L
  have sub : B ⊆ E := by aesop
  have size : B.card = 2*M.card := by
    calc
      B.card = ∑ v ∈ M, (L v).card := card_biUnion disj
      _ = ∑ _v ∈ M, 2 := sum_congr rfl two
      _ = _ := by simp [Nat.mul_comm]
  let F := E \ B
  have rem : F.card + B.card = E.card := card_sdiff_add_card_eq_card sub
  let rep (e : Finset ℝ) := if h : e.Nonempty then h.choose else 0
  have repMem (e) (he : e ∈ E) : rep e ∈ e := by
    have h := card_pos.mp (show 0 < e.card by rw [(uniform e he).2]; decide)
    grind
  let T := M ∪ F.image rep
  refine ⟨T,union_subset hM ?_,?_,?_⟩
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    have h := (mem_sdiff.mp he).1
    exact (uniform e h).1 (repMem e h)
  · intro e he
    by_cases h : e ∈ B
    · obtain ⟨v,hv,hev⟩ := mem_biUnion.mp h
      exact ⟨v,mem_inter.mpr ⟨(mem_filter.mp hev).2,mem_union_left _ hv⟩⟩
    · exact ⟨rep e,mem_inter.mpr ⟨repMem e he,
        mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨he,h⟩))⟩⟩
  · grind

end OMA757Strong

open Finset
open scoped Classical

namespace OMA757Strong

theorem localized_large (A : Finset ℝ) (E : Finset (Finset ℝ))
    (uniform : ∀ e ∈ E, e ⊆ A ∧ e.card = 3)
    (linear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    (max3 : ∀ v ∈ A, (E.filter fun e => v ∈ e).card ≤ 3)
    (loc : ∃ x ∈ A, (E.filter fun e => x ∈ e).card = 3 ∧
      ∀ z ∈ A, (E.filter fun e => z ∈ e).card = 3 →
        z = x ∨ ∃ e ∈ E, x ∈ e ∧ z ∈ e)
    (large : 6 ≤ E.card) :
    ∃ T ⊆ A, (∀ e ∈ E, (e ∩ T).Nonempty) ∧ 17*T.card ≤ 5*A.card+3*E.card := by
  classical
  obtain ⟨x,hx,dx,locality⟩ := loc
  let F := E.filter fun e => x ∉ e
  have sub : F ⊆ E := filter_subset _ _
  have uniform' (e) (he : e ∈ F) : e ⊆ A.erase x ∧ e.card = 3 := by grind
  have max2 (v) (hv : v ∈ A.erase x) : (F.filter fun e => v ∈ e).card ≤ 2 := by
    have va := (mem_erase.mp hv).2
    have ne := (mem_erase.mp hv).1
    have upper := max3 v va
    have sub' : F.filter (fun e => v ∈ e) ⊆ E.filter (fun e => v ∈ e) :=
      filter_subset_filter _ sub
    by_cases equal : (E.filter fun e => v ∈ e).card = 3
    · obtain eq | ⟨e,he,hxe,hve⟩ := locality v va equal
      · exact (ne eq).elim
      · have lost : e ∉ F.filter (fun e => v ∈ e) := by
          intro h
          exact (mem_filter.mp (mem_filter.mp h).1).2 hxe
        have strict : F.filter (fun e => v ∈ e) ⊂ E.filter (fun e => v ∈ e) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨sub',fun h =>
            lost (h ▸ mem_filter.mpr ⟨he,hve⟩)⟩
        have := card_lt_card strict
        omega
    · have := card_le_card sub'
      omega
  have split : (E.filter fun e => x ∈ e).card + F.card = E.card :=
    card_filter_add_card_filter_not (s := E) (fun e => x ∈ e)
  have rem_large : 3 ≤ F.card := by omega
  obtain ⟨T,hT,hit,bound⟩ := transversal_strong uniform'
    (fun e he f hf h => linear e (sub he) f (sub hf) h) max2 rem_large
  refine ⟨insert x T,insert_subset hx (hT.trans (erase_subset _ _)),?_,?_⟩
  · intro e he
    by_cases h : x ∈ e
    · exact ⟨x,mem_inter.mpr ⟨h,mem_insert_self _ _⟩⟩
    · obtain ⟨v,hv⟩ := hit e (mem_filter.mpr ⟨he,h⟩)
      exact ⟨v,mem_inter.mpr ⟨(mem_inter.mp hv).1,mem_insert_of_mem (mem_inter.mp hv).2⟩⟩
  · have erase := card_erase_add_one hx
    have size := card_insert_le x T
    omega

end OMA757Strong

namespace Erdos757Small

open Finset

variable {α : Type*} [DecidableEq α]

/-- A triple contained in three parts, meeting each at most once, chooses one point
from every part. The parts need not be disjoint for this elementary lemma. -/
theorem triple_transversal {P Q R F : Finset α}
    (hF : F.card = 3) (hsub : F ⊆ P ∪ Q ∪ R)
    (hP : (F ∩ P).card ≤ 1) (hQ : (F ∩ Q).card ≤ 1)
    (hR : (F ∩ R).card ≤ 1) :
    ∃ a ∈ P, ∃ c ∈ Q, ∃ e ∈ R, F = {a, c, e} := by
  have hs : (F ∩ P) ∪ (F ∩ Q) ∪ (F ∩ R) = F := by grind
  have hsum : 3 ≤ (F ∩ P).card + (F ∩ Q).card + (F ∩ R).card := by grind
  obtain ⟨a, ha⟩ := card_eq_one.mp (show (F ∩ P).card = 1 by omega)
  obtain ⟨c, hc⟩ := card_eq_one.mp (show (F ∩ Q).card = 1 by omega)
  obtain ⟨e, he⟩ := card_eq_one.mp (show (F ∩ R).card = 1 by omega)
  refine ⟨a, ?_, c, ?_, e, ?_, ?_⟩
  · grind
  · grind
  · grind
  · grind

/-- Two disjoint triple transversals of three pairs are complementary, with a
labeling that displays the five forbidden Fano-minus-two edges. -/
theorem complementary_triples {P Q R F G : Finset α}
    (hPc : P.card = 2) (hQc : Q.card = 2) (hRc : R.card = 2)
    (hF : F.card = 3) (hG : G.card = 3)
    (hFs : F ⊆ P ∪ Q ∪ R) (hGs : G ⊆ P ∪ Q ∪ R)
    (hFP : (F ∩ P).card ≤ 1) (hFQ : (F ∩ Q).card ≤ 1)
    (hFR : (F ∩ R).card ≤ 1)
    (hGP : (G ∩ P).card ≤ 1) (hGQ : (G ∩ Q).card ≤ 1)
    (hGR : (G ∩ R).card ≤ 1) (hd : Disjoint F G) :
    ∃ a b c d e f : α,
      P = {a,b} ∧ Q = {c,d} ∧ R = {e,f} ∧
      F = {a,c,e} ∧ G = {b,d,f} := by
  obtain ⟨a, ha, c, hc, e, he, rfl⟩ := triple_transversal hF hFs hFP hFQ hFR
  obtain ⟨b, hb, d, hd', f, hf, rfl⟩ := triple_transversal hG hGs hGP hGQ hGR
  have hab : a ≠ b := by grind
  have hcd : c ≠ d := by grind
  have hef : e ≠ f := by grind
  have hp : ({a,b} : Finset α) = P := by
    refine eq_of_subset_of_card_le ?_ ?_
    · grind
    · simpa [hab] using hPc.le
  have hq : ({c,d} : Finset α) = Q := by
    refine eq_of_subset_of_card_le ?_ ?_
    · grind
    · simpa [hcd] using hQc.le
  have hr : ({e,f} : Finset α) = R := by
    refine eq_of_subset_of_card_le ?_ ?_
    · grind
    · simpa [hef] using hRc.le
  exact ⟨a,b,c,d,e,f,hp.symm,hq.symm,hr.symm,rfl,rfl⟩

/-- The cardinality-seven hypothesis itself supplies the injective labeling of
the forbidden configuration; there is no case enumeration on permutations. -/
theorem forbidden_of_pair_label {E : Finset (Finset α)} {x a b c d e f : α}
    (hseven : (insert x ({a,b} ∪ {c,d} ∪ {e,f} : Finset α)).card = 7)
    (h₁ : {x,a,b} ∈ E) (h₂ : {x,c,d} ∈ E) (h₃ : {x,e,f} ∈ E)
    (h₄ : {a,c,e} ∈ E) (h₅ : {b,d,f} ∈ E) :
    ∃ g : Fin 7 ↪ α, {g 0,g 1,g 2} ∈ E ∧ {g 0,g 3,g 4} ∈ E ∧
      {g 0,g 5,g 6} ∈ E ∧ {g 1,g 3,g 5} ∈ E ∧ {g 2,g 4,g 6} ∈ E := by
  let v : Fin 7 → α := ![x,a,b,c,d,e,f]
  have hi : univ.image v = insert x ({a,b} ∪ {c,d} ∪ {e,f}) := by
    ext z
    simp [v, Fin.exists_fin_succ, eq_comm, or_left_comm]
  have hc : (univ.image v).card = (univ : Finset (Fin 7)).card := by aesop
  have hinj : Function.Injective v := fun i j h =>
    (card_image_iff.mp hc) (mem_univ i) (mem_univ j) h
  let g : Fin 7 ↪ α := ⟨v, hinj⟩
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [g, v] using h₁
  · simpa [g, v] using h₂
  · simpa [g, v] using h₃
  · simpa [g, v] using h₄
  · simpa [g, v] using h₅

/-- In a seven-vertex three-edge star, two further linear triples intersect
unless the five edges contain the forbidden Fano-minus-two configuration. -/
theorem extras_intersect {E : Finset (Finset α)} {x : α} {P Q R F G : Finset α}
    (hPc : P.card = 2) (hQc : Q.card = 2) (hRc : R.card = 2)
    (hseven : (insert x (P ∪ Q ∪ R)).card = 7)
    (h₁ : insert x P ∈ E) (h₂ : insert x Q ∈ E) (h₃ : insert x R ∈ E)
    (hFE : F ∈ E) (hGE : G ∈ E)
    (hF : F.card = 3) (hG : G.card = 3)
    (hFs : F ⊆ P ∪ Q ∪ R) (hGs : G ⊆ P ∪ Q ∪ R)
    (hFP : (F ∩ P).card ≤ 1) (hFQ : (F ∩ Q).card ≤ 1)
    (hFR : (F ∩ R).card ≤ 1)
    (hGP : (G ∩ P).card ≤ 1) (hGQ : (G ∩ Q).card ≤ 1)
    (hGR : (G ∩ R).card ≤ 1)
    (hfree : ¬ ∃ g : Fin 7 ↪ α, {g 0,g 1,g 2} ∈ E ∧ {g 0,g 3,g 4} ∈ E ∧
      {g 0,g 5,g 6} ∈ E ∧ {g 1,g 3,g 5} ∈ E ∧ {g 2,g 4,g 6} ∈ E) :
    (F ∩ G).Nonempty := by
  by_contra h
  have hd : Disjoint F G := disjoint_iff_inter_eq_empty.mpr
    (not_nonempty_iff_eq_empty.mp h)
  obtain ⟨a,b,c,d,e,f,hP,hQ,hR,hF',hG'⟩ :=
    complementary_triples hPc hQc hRc hF hG hFs hGs hFP hFQ hFR hGP hGQ hGR hd
  apply hfree
  apply forbidden_of_pair_label (x := x) (a := a) (b := b) (c := c) (d := d)
    (e := e) (f := f)
  · grind
  · simpa [hP] using h₁
  · simpa [hQ] using h₂
  · simpa [hR] using h₃
  · simpa [hF'] using hFE
  · simpa [hG'] using hGE

/-- The three edges at a degree-three vertex form a seven-vertex star. -/
theorem star_parts {A : Finset α} {E : Finset (Finset α)} {x : α}
    (three : ∀ e ∈ E, e ⊆ A ∧ e.card = 3)
    (linear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    (hx : x ∈ A) (dx : (E.filter fun e => x ∈ e).card = 3) :
    ∃ P Q R : Finset α,
      P.card = 2 ∧ Q.card = 2 ∧ R.card = 2 ∧
      x ∉ P ∪ Q ∪ R ∧ (insert x (P ∪ Q ∪ R)).card = 7 ∧
      insert x (P ∪ Q ∪ R) ⊆ A ∧
      insert x P ∈ E ∧ insert x Q ∈ E ∧ insert x R ∈ E := by
  obtain ⟨S₁,S₂,S₃,h₁₂,h₁₃,h₂₃,hs⟩ := card_eq_three.mp dx
  have he₁ : S₁ ∈ E ∧ x ∈ S₁ := by
    apply mem_filter.mp
    grind
  have he₂ : S₂ ∈ E ∧ x ∈ S₂ := by
    apply mem_filter.mp
    grind
  have he₃ : S₃ ∈ E ∧ x ∈ S₃ := by
    apply mem_filter.mp
    grind
  let P := S₁.erase x
  let Q := S₂.erase x
  let R := S₃.erase x
  have hp : P.card = 2 := by grind
  have hq : Q.card = 2 := by grind
  have hr : R.card = 2 := by grind
  have dis (S T : Finset α) (hS : S ∈ E ∧ x ∈ S) (hT : T ∈ E ∧ x ∈ T)
      (hne : S ≠ T) : Disjoint (S.erase x) (T.erase x) := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    have hxy := card_le_one.mp (linear S hS.1 T hT.1 hne) x
      (mem_inter.mpr ⟨hS.2,hT.2⟩) y
      (mem_inter.mpr ⟨(mem_erase.mp hy).2,(mem_erase.mp hz).2⟩)
    exact (mem_erase.mp hy).1 hxy.symm
  have hxn : x ∉ P ∪ Q ∪ R := by simp [P,Q,R]
  have hseven : (insert x (P ∪ Q ∪ R)).card = 7 := by aesop
  have hsub : insert x (P ∪ Q ∪ R) ⊆ A := by
    apply insert_subset hx
    exact union_subset (union_subset
      ((erase_subset _ _).trans (three S₁ he₁.1).1)
      ((erase_subset _ _).trans (three S₂ he₂.1).1))
      ((erase_subset _ _).trans (three S₃ he₃.1).1)
  refine ⟨P,Q,R,hp,hq,hr,hxn,hseven,hsub,?_,?_,?_⟩
  · aesop
  · aesop
  · aesop

/-- Pick one vertex from each edge, with no more chosen vertices than edges. -/
theorem cover_card_le {A : Finset α} {E : Finset (Finset α)}
    (he : ∀ e ∈ E, e ⊆ A ∧ e.Nonempty) :
    ∃ T ⊆ A, (∀ e ∈ E, (e ∩ T).Nonempty) ∧ T.card ≤ E.card := by
  classical
  let pick (e : E) : α := (he e e.property).2.choose
  have hp (e : E) : pick e ∈ e.val := (he e e.property).2.choose_spec
  let T := E.attach.image pick
  refine ⟨T,?_,?_,?_⟩
  · grind
  · intro e he'
    refine ⟨pick ⟨e,he'⟩,mem_inter.mpr ⟨hp ⟨e,he'⟩,?_⟩⟩
    exact mem_image.mpr ⟨⟨e,he'⟩,mem_attach _ _,rfl⟩
  · grind

/-- The small-edge case of the Henning--Yeo bound, around any degree-three
vertex. Neither a global degree bound nor localization is needed here. -/
theorem small_case {A : Finset α} {E : Finset (Finset α)} {x : α}
    (three : ∀ e ∈ E, e ⊆ A ∧ e.card = 3)
    (linear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    (free : ¬ ∃ g : Fin 7 ↪ α, {g 0,g 1,g 2} ∈ E ∧ {g 0,g 3,g 4} ∈ E ∧
      {g 0,g 5,g 6} ∈ E ∧ {g 1,g 3,g 5} ∈ E ∧ {g 2,g 4,g 6} ∈ E)
    (hx : x ∈ A) (dx : (E.filter fun e => x ∈ e).card = 3)
    (small : E.card ≤ 5) :
    ∃ T ⊆ A, (∀ e ∈ E, (e ∩ T).Nonempty) ∧ 17*T.card ≤ 5*A.card+3*E.card := by
  classical
  obtain ⟨P,Q,R,hPc,hQc,hRc,hxn,hseven,hsub,hP,hQ,hR⟩ :=
    star_parts three linear hx dx
  have hn : 7 ≤ A.card := hseven ▸ card_le_card hsub
  let D := E.filter fun e => x ∉ e
  have hDsub : D ⊆ E := filter_subset _ _
  have dcard : 3 + D.card = E.card := by
    simpa [D, dx] using card_filter_add_card_filter_not (s := E) (fun e => x ∈ e)
  obtain ⟨T,hTA,hit,hTc⟩ := cover_card_le (A := A) (E := D) (fun e he =>
    ⟨(three e (hDsub he)).1, card_pos.mp (by rw [(three e (hDsub he)).2]; omega)⟩)
  have liftHit : ∀ e ∈ E, (e ∩ insert x T).Nonempty := by
    intro e he
    by_cases hxe : x ∈ e
    · aesop
    · grind
  by_cases paid : 17*(D.card+1) ≤ 5*A.card+3*E.card
  · refine ⟨insert x T,insert_subset hx hTA,liftHit,?_⟩
    have := card_insert_le x T
    omega
  have hd : D.card = 2 := by omega
  have hA : insert x (P ∪ Q ∪ R) = A :=
    eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨F,G,hne,hD⟩ := card_eq_two.mp hd
  have hFD : F ∈ D := by rw [hD]; simp
  have hGD : G ∈ D := by rw [hD]; simp
  have extra_sub (S : Finset α) (hS : S ∈ D) : S ⊆ P ∪ Q ∪ R := by
    intro z hz
    have hzA := (three S (hDsub hS)).1 hz
    grind
  have extra_cap (S B : Finset α) (hS : S ∈ D) (hB : insert x B ∈ E) :
      (S ∩ B).card ≤ 1 := by
    have hne' : S ≠ insert x B := by grind
    apply (card_le_card (inter_subset_inter (Subset.refl S) (subset_insert x B))).trans
    exact linear S (hDsub hS) (insert x B) hB hne'
  obtain ⟨y,hy⟩ := extras_intersect hPc hQc hRc hseven hP hQ hR
    (hDsub hFD) (hDsub hGD) (three F (hDsub hFD)).2 (three G (hDsub hGD)).2
    (extra_sub F hFD) (extra_sub G hGD)
    (extra_cap F P hFD hP) (extra_cap F Q hFD hQ) (extra_cap F R hFD hR)
    (extra_cap G P hGD hP) (extra_cap G Q hGD hQ) (extra_cap G R hGD hR) free
  have hyA : y ∈ A := (three F (hDsub hFD)).1 (mem_inter.mp hy).1
  refine ⟨{x,y},insert_subset hx (singleton_subset_iff.mpr hyA),?_,?_⟩
  · intro e he
    by_cases hxe : x ∈ e
    · aesop
    · have heD : e ∈ D := mem_filter.mpr ⟨he,hxe⟩
      rw [hD] at heD
      simp only [mem_insert,mem_singleton] at heD
      rcases heD with rfl | rfl
      · aesop
      · aesop
  · have hc : ({x,y} : Finset α).card ≤ 2 := by
      simpa using card_insert_le x ({y} : Finset α)
    omega

end Erdos757Small

theorem OMA.solution :
    OMA.R_Erdos757_erdos_757_variants_lowerBound_R1_H1_R1_H3_R1_H2_R1.H1 := by
  classical
  intro A E uniform linear free max3 exists3 loc
  by_cases large : 6 ≤ E.card
  · simp_all [OMA757Strong.localized_large]
  · obtain ⟨x,hx,dx⟩ := exists3
    exact Erdos757Small.small_case uniform linear free hx dx (by omega)
