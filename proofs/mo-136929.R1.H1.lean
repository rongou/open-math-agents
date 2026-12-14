import OMAReductions.R_mo_136929_R1

open SimpleGraph Finset

namespace MO136929

/-- Three-connectivity matching the problem statement. -/
def ThreeConnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  4 ≤ Fintype.card V ∧ ∀ S : Finset V, S.card ≤ 2 → (G.induce {v | v ∉ S}).Connected

/-- Ordered boundary edges leaving a vertex set U. -/
def cutEdges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) : Finset (V × V) :=
  (U ×ˢ Uᶜ).filter (fun p => G.Adj p.1 p.2)

/-- Number of edges crossing between U and Uᶜ. -/
def cutSize {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  (cutEdges G U).card

/-- Three-edge-connectivity for finite graphs of order at least 4. -/
def ThreeEdgeConnected {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  4 ≤ Fintype.card V ∧ ∀ U : Finset V, U.Nonempty → Uᶜ.Nonempty → 3 ≤ cutSize G U

/-- Internally 4-edge-connected: 3-edge-connected and no non-trivial 3-edge cut. -/
def InternallyFourEC {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ThreeEdgeConnected G ∧
    ∀ U : Finset V, 2 ≤ U.card → U.card + 2 ≤ Fintype.card V → 4 ≤ cutSize G U

/-- Triangle-freeness. -/
def K3Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c : V, ¬(G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)

/-- No two distinct vertices share the exact same neighborhood (K_{2,3}-free for cubic graphs). -/
def K23Free {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ x y : V, x ≠ y → G.neighborFinset x ≠ G.neighborFinset y

/-- Existence of a simple cycle of length L >= 3. -/
def HasCycleOfLen {V : Type*} (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∃ hL : 3 ≤ L, ∃ f : Fin L → V, Function.Injective f ∧
    ∀ i : Fin L, G.Adj (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)

/-- Girth at least g. -/
def GirthGe {V : Type*} (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ L : ℕ, L < g → ¬HasCycleOfLen G L

/-- Fixed point set of a subgroup of automorphisms. -/
noncomputable def fixSet {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (H : Subgroup (G ≃g G)) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => ∀ g ∈ H, g x = x)

/-- Vertex stabilizer in Aut(G). -/
def stab {V : Type*} (G : SimpleGraph V) (v : V) : Subgroup (G ≃g G) where
  carrier := {g | g v = v}
  mul_mem' := by
    intro a b ha hb
    change a (b v) = v
    rw [hb, ha]
  one_mem' := rfl
  inv_mem' := by
    intro a ha
    change a.symm v = v
    exact a.injective ((a.apply_symm_apply v).trans ha.symm)

/-- Directed arc stabilizer in Aut(G). -/
def arcStab {V : Type*} (G : SimpleGraph V) (v w : V) : Subgroup (G ≃g G) :=
  stab G v ⊓ stab G w

/-- Closed neighborhood stabilizer in Aut(G). -/
def nbhdStab {V : Type*} (G : SimpleGraph V) (v : V) : Subgroup (G ≃g G) where
  carrier := {g | g v = v ∧ ∀ x, G.Adj v x → g x = x}
  mul_mem' := by
    intro a b ⟨hav, han⟩ ⟨hbv, hbn⟩
    refine ⟨?_, fun x hx => ?_⟩
    · change a (b v) = v; rw [hbv, hav]
    · change a (b x) = x; rw [hbn x hx, han x hx]
  one_mem' := ⟨rfl, fun _ _ => rfl⟩
  inv_mem' := by
    intro a ⟨hav, han⟩
    refine ⟨a.injective ((a.apply_symm_apply v).trans hav.symm), fun x hx => ?_⟩
    exact a.injective ((a.apply_symm_apply x).trans (han x hx).symm)

/-- Setwise stabilizer of a vertex subset S in Aut(G). -/
def setStab {V : Type*} (G : SimpleGraph V) (S : Finset V) : Subgroup (G ≃g G) where
  carrier := {g | ∀ x, g x ∈ S ↔ x ∈ S}
  mul_mem' := by
    intro a b ha hb x
    change a (b x) ∈ S ↔ x ∈ S
    exact (ha (b x)).trans (hb x)
  one_mem' := fun _ => Iff.rfl
  inv_mem' := by
    intro a ha x
    change a.symm x ∈ S ↔ x ∈ S
    have h := ha (a.symm x)
    rw [a.apply_symm_apply] at h
    exact h.symm

/-- Unified bound predicate for strong induction on n = Fintype.card V. -/
def MainBound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  (16 ≤ Fintype.card V → (Nat.card (G ≃g G)) ^ 4 < (Fintype.card V) ^ 4 * 2 ^ (Fintype.card V)) ∧
  (Fintype.card V = 4 → Nat.card (G ≃g G) ≤ 24) ∧
  (Fintype.card V = 6 → Nat.card (G ≃g G) ≤ 72 ∧
    ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → Nat.card (setStab G S) ≤ 36) ∧
  (Fintype.card V = 8 → Nat.card (G ≃g G) ≤ 48) ∧
  (Fintype.card V = 10 → Nat.card (G ≃g G) ≤ 120 ∧
    ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → Nat.card (setStab G S) ≤ 72) ∧
  (Fintype.card V = 12 → Nat.card (G ≃g G) ≤ 102) ∧
  (Fintype.card V = 14 → Nat.card (G ≃g G) ≤ 336 ∧
    ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → Nat.card (setStab G S) ≤ 168)

lemma mem_fixSet {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {H : Subgroup (G ≃g G)} {x : V} :
    x ∈ fixSet H ↔ ∀ g ∈ H, g x = x := by
  classical
  simp [fixSet]

lemma cutSize_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) :
    cutSize G Uᶜ = cutSize G U := by
  unfold cutSize cutEdges
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product, mem_compl] at hp ⊢
    exact ⟨⟨by simpa using hp.1.2, hp.1.1⟩, G.adj_symm hp.2⟩
  · intro p1 _ p2 _ h
    cases p1; cases p2; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  · intro p hp
    simp only [mem_filter, mem_product, mem_compl] at hp
    refine ⟨(p.2, p.1), ?_, rfl⟩
    simp only [mem_filter, mem_product, mem_compl]
    exact ⟨⟨hp.1.2, by simpa using hp.1.1⟩, G.adj_symm hp.2⟩

lemma cutSize_eq_sum_card_inter {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) :
    cutSize G U = ∑ u ∈ U, (G.neighborFinset u \ U).card := by
  unfold cutSize cutEdges
  have h : (U ×ˢ Uᶜ).filter (fun p => G.Adj p.1 p.2) =
      U.biUnion (fun u => (G.neighborFinset u \ U).image (fun v => (u, v))) := by
    ext ⟨u, v⟩
    simp only [mem_filter, mem_product, mem_compl, mem_biUnion, mem_image, mem_sdiff,
      SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu, hv⟩, hadj⟩
      exact ⟨u, hu, v, ⟨hadj, hv⟩, rfl, rfl⟩
    · rintro ⟨u', hu', v', ⟨hadj, hv'⟩, rfl, rfl⟩
      exact ⟨⟨hu', hv'⟩, hadj⟩
  rw [h, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ =>
      Finset.card_image_of_injective _ (fun a b hab => by simpa using hab)
  · intro u1 _ u2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_image] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩
    rcases hp2 with ⟨_, _, h2⟩
    exact hne (Prod.mk.inj h2).1.symm

lemma sum_degree_eq_internal_plus_cut {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) :
    ∑ u ∈ U, G.degree u =
      (∑ u ∈ U, (G.neighborFinset u ∩ U).card) + cutSize G U := by
  rw [cutSize_eq_sum_card_inter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← G.card_neighborFinset_eq_degree]
  exact (Finset.card_inter_add_card_sdiff (G.neighborFinset u) U).symm

lemma even_internal_degree_sum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) :
    Even (∑ u ∈ U, (G.neighborFinset u ∩ U).card) := by
  let H : SimpleGraph U := G.induce (U : Set V)
  have hsum : ∑ u : U, H.degree u = ∑ u ∈ U, (G.neighborFinset u ∩ U).card := by
    rw [← Finset.sum_attach U (fun u => (G.neighborFinset u ∩ U).card)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      exact mem_inter.mpr ⟨(G.mem_neighborFinset u.1 x.1).mpr hx, x.2⟩
    · intro x1 _ x2 _ h; exact Subtype.ext h
    · intro y hy
      rcases mem_inter.mp hy with ⟨hyN, hyU⟩
      refine ⟨⟨y, hyU⟩, ?_, rfl⟩
      exact (H.mem_neighborFinset u ⟨y, hyU⟩).mpr ((G.mem_neighborFinset u.1 y).mp hyN)
  rw [← hsum, H.sum_degrees_eq_twice_card_edges]
  exact even_two_mul _

lemma cubic_card_even {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) :
    Even (Fintype.card V) := by
  have h := sum_degree_eq_internal_plus_cut G Finset.univ
  have hcut : cutSize G (Finset.univ : Finset V) = 0 := by
    simp [cutSize, cutEdges]
  rw [hcut, add_zero] at h
  have hsum : ∑ u ∈ (Finset.univ : Finset V), G.degree u = 3 * Fintype.card V := by
    simp [hreg.degree_eq, mul_comm]
  rw [hsum] at h
  have hev := even_internal_degree_sum G Finset.univ
  rw [← h] at hev
  rcases hev with ⟨m, hm⟩
  refine ⟨m - Fintype.card V, ?_⟩
  omega

lemma cubic_cutSize_parity {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (U : Finset V) :
    U.card % 2 = cutSize G U % 2 := by
  have h := sum_degree_eq_internal_plus_cut G U
  have hsum : ∑ u ∈ U, G.degree u = 3 * U.card := by
    simp [hreg.degree_eq, mul_comm]
  rw [hsum] at h
  rcases even_internal_degree_sum G U with ⟨m, hm⟩
  omega

lemma threeConnected_imp_threeEdgeConnected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3c : ThreeConnected G) :
    ThreeEdgeConnected G := by
  refine ⟨h3c.1, fun U hU hUc => ?_⟩
  by_contra hlt
  push Not at hlt
  let S := (cutEdges G U).image Prod.fst
  have hSU : S ⊆ U := by
    intro u hu
    simp only [S, cutEdges, mem_image, mem_filter, mem_product] at hu
    rcases hu with ⟨⟨a, b⟩, ⟨⟨ha, _⟩, _⟩, rfl⟩
    exact ha
  have hScard : S.card ≤ 2 := by
    calc S.card ≤ (cutEdges G U).card := Finset.card_image_le
    _ = cutSize G U := rfl
    _ ≤ 2 := by omega
  by_cases hsub : (U \ S).Nonempty
  · rcases hsub with ⟨u0, hu0⟩
    rcases hUc with ⟨v0, hv0⟩
    have hu0_mem : u0 ∈ U := (mem_sdiff.mp hu0).1
    have hu0_notS : u0 ∉ S := (mem_sdiff.mp hu0).2
    have hv0_notU : v0 ∉ U := mem_compl.mp hv0
    have hv0_notS : v0 ∉ S := fun h => hv0_notU (hSU h)
    have hconn := h3c.2 S hScard
    have hreach := hconn.preconnected ⟨u0, hu0_notS⟩ ⟨v0, hv0_notS⟩
    rcases hreach with ⟨p⟩
    have hwalk : ∀ (a b : {v : V | v ∉ S}) (q : (G.induce {v | v ∉ S}).Walk a b),
        a.1 ∈ U → b.1 ∈ U := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y z hxy q' ih =>
        intro hxU
        apply ih
        by_contra hyU
        have hmem : (x.1, y.1) ∈ cutEdges G U := by
          simp only [cutEdges, mem_filter, mem_product, mem_compl]
          exact ⟨⟨hxU, hyU⟩, hxy⟩
        have hxS : x.1 ∈ S := Finset.mem_image.mpr ⟨(x.1, y.1), hmem, rfl⟩
        exact x.2 hxS
    exact hv0_notU (hwalk ⟨u0, hu0_notS⟩ ⟨v0, hv0_notS⟩ p hu0_mem)
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hsub
    have hUcard : U.card ≤ 2 := (Finset.card_le_card hsub).trans hScard
    have hUpos : 1 ≤ U.card := Finset.card_pos.mpr hU
    have hcut_lb : ∀ u ∈ U, 3 - (U.card - 1) ≤ (G.neighborFinset u \ U).card := by
      intro u hu
      have hdeg : (G.neighborFinset u).card = 3 := by
        rw [G.card_neighborFinset_eq_degree, hreg u]
      have hinter : (G.neighborFinset u ∩ U).card ≤ U.card - 1 := by
        have hsub2 : G.neighborFinset u ∩ U ⊆ U.erase u := by
          intro x hx
          simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_erase] at hx ⊢
          exact ⟨(G.ne_of_adj hx.1).symm, hx.2⟩
        calc (G.neighborFinset u ∩ U).card ≤ (U.erase u).card := Finset.card_le_card hsub2
        _ = U.card - 1 := Finset.card_erase_of_mem hu
      have hsplit := Finset.card_inter_add_card_sdiff (G.neighborFinset u) U
      omega
    have hsum : U.card * (3 - (U.card - 1)) ≤ cutSize G U := by
      rw [cutSize_eq_sum_card_inter]
      calc U.card * (3 - (U.card - 1))
          = ∑ _u ∈ U, (3 - (U.card - 1)) := by simp
        _ ≤ ∑ u ∈ U, (G.neighborFinset u \ U).card := Finset.sum_le_sum hcut_lb
    interval_cases hc : U.card
    · omega
    · omega

lemma threeEdgeConnected_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h3e : ThreeEdgeConnected G) :
    G.Connected := by
  have hne : Nonempty V := by
    have : 0 < Fintype.card V := by have := h3e.1; omega
    exact Fintype.card_pos_iff.mp this
  refine ⟨fun u v => ?_⟩
  by_contra hnr
  classical
  let U : Finset V := Finset.univ.filter (fun x => G.Reachable u x)
  have huU : u ∈ U := by simp [U]
  have hvUc : v ∈ Uᶜ := by simp [U, hnr]
  have hcut := h3e.2 U ⟨u, huU⟩ ⟨v, hvUc⟩
  have hzero : cutSize G U = 0 := by
    rw [cutSize, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ⟨a, b⟩ hp
    simp only [cutEdges, mem_filter, mem_product, mem_compl, U, mem_univ, true_and] at hp
    exact hp.1.2 (hp.1.1.trans (SimpleGraph.Adj.reachable hp.2))
  omega

lemma i4ec_k3Free {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hi4 : InternallyFourEC G) (hn : 6 ≤ Fintype.card V) :
    K3Free G := by
  intro a b c ⟨hab, hbc, hca⟩
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ca : c ≠ a := G.ne_of_adj hca
  let U : Finset V := {a, b, c}
  have hUcard : U.card = 3 := by
    simp [U, hne_ab, hne_bc, hne_ca.symm]
  have hcut := hi4.2 U (by omega) (by omega)
  have hdeg_in : ∀ x ∈ U, 2 ≤ (G.neighborFinset x ∩ U).card := by
    intro x hx
    simp only [U, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · have hsub : ({b, c} : Finset V) ⊆ G.neighborFinset x ∩ U := by
        intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hab, by simp [U]⟩
        · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (G.adj_symm hca), by simp [U]⟩
      calc 2 = ({b, c} : Finset V).card := by simp [hne_bc]
        _ ≤ (G.neighborFinset x ∩ U).card := Finset.card_le_card hsub
    · have hsub : ({a, c} : Finset V) ⊆ G.neighborFinset x ∩ U := by
        intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (G.adj_symm hab), by simp [U]⟩
        · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hbc, by simp [U]⟩
      calc 2 = ({a, c} : Finset V).card := by simp [hne_ca.symm]
        _ ≤ (G.neighborFinset x ∩ U).card := Finset.card_le_card hsub
    · have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset x ∩ U := by
        intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hca, by simp [U]⟩
        · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (G.adj_symm hbc), by simp [U]⟩
      calc 2 = ({a, b} : Finset V).card := by simp [hne_ab]
        _ ≤ (G.neighborFinset x ∩ U).card := Finset.card_le_card hsub
  have hsum := sum_degree_eq_internal_plus_cut G U
  have h1 : ∑ u ∈ U, G.degree u = 9 := by simp [hreg.degree_eq, hUcard]
  have h2 : 6 ≤ ∑ u ∈ U, (G.neighborFinset u ∩ U).card := by
    calc 6 = ∑ _u ∈ U, 2 := by simp [hUcard]
      _ ≤ ∑ u ∈ U, (G.neighborFinset u ∩ U).card := Finset.sum_le_sum hdeg_in
  omega

lemma i4ec_k23Free {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hi4 : InternallyFourEC G) (hn : 8 ≤ Fintype.card V) :
    K23Free G := by
  intro x y hxy hN
  let N := G.neighborFinset x
  have hNcard : N.card = 3 := by rw [G.card_neighborFinset_eq_degree, hreg x]
  have hxN : x ∉ N := by simp [N, SimpleGraph.mem_neighborFinset]
  have hyN : y ∉ N := by rw [show N = G.neighborFinset y from hN]; simp [SimpleGraph.mem_neighborFinset]
  let U : Finset V := insert x (insert y N)
  have hUcard : U.card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hyN, hNcard]
    simp [hxy, hxN]
  have hcut := hi4.2 U (by omega) (by omega)
  have hcut_le : cutSize G U ≤ 3 := by
    rw [cutSize_eq_sum_card_inter]
    have hsplit : ∑ u ∈ U, (G.neighborFinset u \ U).card =
        (G.neighborFinset x \ U).card + (G.neighborFinset y \ U).card +
        ∑ z ∈ N, (G.neighborFinset z \ U).card := by
      rw [Finset.sum_insert, Finset.sum_insert hyN, add_assoc]
      simp [hxy, hxN]
    rw [hsplit]
    have hx0 : (G.neighborFinset x \ U).card = 0 := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      intro z hz; exact mem_insert_of_mem (mem_insert_of_mem hz)
    have hy0 : (G.neighborFinset y \ U).card = 0 := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      intro z hz; rw [← hN] at hz; exact mem_insert_of_mem (mem_insert_of_mem hz)
    rw [hx0, hy0, zero_add, zero_add]
    have hz_le : ∀ z ∈ N, (G.neighborFinset z \ U).card ≤ 1 := by
      intro z hz
      have hzx : G.Adj z x := G.adj_symm ((G.mem_neighborFinset x z).mp hz)
      have hzy : G.Adj z y := G.adj_symm ((G.mem_neighborFinset y z).mp (hN ▸ hz))
      have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset z ∩ U := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hzx, by simp [U]⟩
        · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hzy, by simp [U]⟩
      have hin : 2 ≤ (G.neighborFinset z ∩ U).card := by
        calc 2 = ({x, y} : Finset V).card := by simp [hxy]
          _ ≤ (G.neighborFinset z ∩ U).card := Finset.card_le_card hsub
      have htot := Finset.card_inter_add_card_sdiff (G.neighborFinset z) U
      have hdeg : (G.neighborFinset z).card = 3 := by
        rw [G.card_neighborFinset_eq_degree, hreg z]
      omega
    calc ∑ z ∈ N, (G.neighborFinset z \ U).card ≤ ∑ _z ∈ N, 1 := Finset.sum_le_sum hz_le
      _ = 3 := by simp [hNcard]
  omega

/-- Auxiliary: fixing a vertex and two of its neighbors in a cubic graph fixes the third. -/
lemma cubic_fix_third_neighbor {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (g : G ≃g G) {u x y z : V}
    (hx : G.Adj u x) (hy : G.Adj u y) (hz : G.Adj u z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hgu : g u = u) (hgx : g x = x) (hgy : g y = y) :
    g z = z := by
  have hN : G.neighborFinset u = {x, y, z} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hx
      · exact (G.mem_neighborFinset _ _).mpr hy
      · exact (G.mem_neighborFinset _ _).mpr hz
    · rw [G.card_neighborFinset_eq_degree, hreg u]
      simp [hxy, hxz, hyz]
  have hgz_mem : g z ∈ G.neighborFinset u := by
    rw [SimpleGraph.mem_neighborFinset, ← hgu]
    exact g.map_rel_iff.mpr hz
  rw [hN] at hgz_mem
  simp only [mem_insert, mem_singleton] at hgz_mem
  rcases hgz_mem with h1 | h2 | h3
  · exfalso; exact hxz (g.injective (h1.trans hgx.symm)).symm
  · exfalso; exact hyz (g.injective (h2.trans hgy.symm)).symm
  · exact h3

/-- Auxiliary: if H fixes u and a neighbor w of u in a cubic graph, and x is another neighbor
of u not fixed by H, then the H-orbit of x has size 2, so |H| = 2 * |H ⊓ stab x| and
fixing x fixes the third neighbor too. -/
lemma cubic_orbit_two_of_fixed_edge {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (H : Subgroup (G ≃g G)) {u w x : V}
    (huw : G.Adj u w) (hux : G.Adj u x) (hwx : w ≠ x)
    (hu : ∀ g ∈ H, g u = u) (hw : ∀ g ∈ H, g w = w)
    (hx_not : ∃ g ∈ H, g x ≠ x) :
    ∃ y : V, G.Adj u y ∧ y ≠ w ∧ y ≠ x ∧
      (∀ g ∈ H, g x = x ∨ g x = y) ∧
      (Nat.card H = 2 * Nat.card (H ⊓ stab G x : Subgroup (G ≃g G))) ∧
      (∀ g ∈ (H ⊓ stab G x : Subgroup (G ≃g G)), g y = y) := by
  have hdeg : (G.neighborFinset u).card = 3 := by
    rw [G.card_neighborFinset_eq_degree, hreg u]
  have hsub : ({w, x} : Finset V) ⊆ G.neighborFinset u := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr huw
    · exact (G.mem_neighborFinset _ _).mpr hux
  have hsdiff : (G.neighborFinset u \ {w, x}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hdeg, Finset.card_pair hwx]
  rcases Finset.card_eq_one.mp hsdiff with ⟨y, hy_eq⟩
  have hy_mem : y ∈ G.neighborFinset u \ {w, x} := by rw [hy_eq]; simp
  have huy : G.Adj u y := (G.mem_neighborFinset u y).mp (mem_sdiff.mp hy_mem).1
  have hy_ne : y ∉ ({w, x} : Finset V) := (mem_sdiff.mp hy_mem).2
  have hyw : y ≠ w := fun h => hy_ne (by simp [h])
  have hyx : y ≠ x := fun h => hy_ne (by simp [h])
  have hN : G.neighborFinset u = {w, x, y} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr huw
      · exact (G.mem_neighborFinset _ _).mpr hux
      · exact (G.mem_neighborFinset _ _).mpr huy
    · rw [hdeg]; simp [hwx, hyw.symm, hyx.symm]
  have horb : ∀ g ∈ H, g x = x ∨ g x = y := by
    intro g hg
    have hgx : g x ∈ G.neighborFinset u := by
      rw [SimpleGraph.mem_neighborFinset, ← hu g hg]
      exact g.map_rel_iff.mpr hux
    rw [hN] at hgx
    simp only [mem_insert, mem_singleton] at hgx
    rcases hgx with h1 | h2 | h3
    · exfalso; exact hwx (g.injective ((hw g hg).trans h1.symm))
    · exact Or.inl h2
    · exact Or.inr h3
  have hfix_y : ∀ g ∈ (H ⊓ stab G x : Subgroup (G ≃g G)), g y = y := by
    intro g ⟨hgH, hgx⟩
    exact cubic_fix_third_neighbor G hreg g huw hux huy hwx hyw.symm hyx.symm
      (hu g hgH) (hw g hgH) hgx
  rcases hx_not with ⟨g0, hg0H, hg0x⟩
  have hg0_eq_y : g0 x = y := (horb g0 hg0H).resolve_left hg0x
  -- Direct bijection Bool × (H ⊓ stab G x) ≃ H via (false, k) ↦ k, (true, k) ↦ g0 * k
  let K := (H ⊓ stab G x : Subgroup (G ≃g G))
  have hg0_inv_y : g0⁻¹ y = x := by
    change g0.symm y = x
    rw [← hg0_eq_y]
    exact g0.symm_apply_apply x
  have hbij : Nonempty ((Bool × K) ≃ H) := by
    refine ⟨
      { toFun := fun p => if p.1 then ⟨g0 * p.2.1, H.mul_mem hg0H p.2.2.1⟩
                          else ⟨p.2.1, p.2.2.1⟩
        invFun := fun g =>
          if hgx : g.1 x = x then (false, ⟨g.1, g.2, hgx⟩)
          else (true, ⟨g0⁻¹ * g.1, H.mul_mem (H.inv_mem hg0H) g.2, by
            change g0.symm (g.1 x) = x
            have hgy : g.1 x = y := (horb g.1 g.2).resolve_left hgx
            rw [hgy]; exact hg0_inv_y⟩)
        left_inv := by
          rintro ⟨b, ⟨k, hkH, hkx⟩⟩
          cases b
          · have hkx' : k x = x := hkx
            simp [hkx']
          · have hkx' : k x = x := hkx
            have h1 : (g0 * k) x ≠ x := by
              change g0 (k x) ≠ x
              rw [hkx']; exact hg0x
            simp only [ite_true, dif_neg h1, Prod.mk.injEq, true_and]
            ext; simp
        right_inv := by
          intro ⟨g, hgH⟩
          by_cases hgx : g x = x
          · simp [hgx]
          · simp only [dif_neg hgx, ite_true]
            ext; simp }⟩
  rcases hbij with ⟨e⟩
  have hcard_eq : Nat.card H = 2 * Nat.card K := by
    rw [← Nat.card_congr e, Nat.card_prod]
    simp
  exact ⟨y, huy, hyw, hyx, horb, hcard_eq, hfix_y⟩

/-- Basic BFS 2-group bound: for any connected cubic graph G, any adjacent (v, w), and any
subgroup H <= arcStab G v w, |H| = 2^k with 2*k + 2 <= n. -/
theorem arcStab_two_group_and_bfs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected)
    {v w : V} (hvw : G.Adj v w) (H : Subgroup (G ≃g G)) (hH : H ≤ arcStab G v w) :
    ∃ k : ℕ, Nat.card H = 2 ^ k ∧ 2 * k + 2 ≤ Fintype.card V := by
  suffices ∀ (m : ℕ) (K : Subgroup (G ≃g G)), K ≤ arcStab G v w →
      Fintype.card V - (fixSet K).card ≤ m →
      ∃ k : ℕ, Nat.card K = 2 ^ k ∧ 2 * k + (fixSet K).card ≤ Fintype.card V by
    rcases this (Fintype.card V) H hH (Nat.sub_le _ _) with ⟨k, hk, hle⟩
    have hvw_ne : v ≠ w := G.ne_of_adj hvw
    have hv_fix : v ∈ fixSet H := mem_fixSet.mpr (fun g hg => (hH hg).1)
    have hw_fix : w ∈ fixSet H := mem_fixSet.mpr (fun g hg => (hH hg).2)
    have h2 : 2 ≤ (fixSet H).card := by
      calc 2 = ({v, w} : Finset V).card := by simp [hvw_ne]
        _ ≤ (fixSet H).card := Finset.card_le_card (by
            intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
    exact ⟨k, hk, by omega⟩
  intro m
  induction m with
  | zero =>
    intro K _ hm
    have hfull : fixSet K = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      have := Finset.card_le_univ (fixSet K)
      omega
    have htriv : Nat.card K = 1 := by
      have : K = ⊥ := by
        ext g
        simp only [Subgroup.mem_bot]
        constructor
        · intro hg
          ext x
          have hx : x ∈ fixSet K := by rw [hfull]; simp
          exact (mem_fixSet.mp hx) g hg
        · rintro rfl; exact K.one_mem
      rw [this]; simp
    exact ⟨0, by simp [htriv], by rw [hfull]; simp⟩
  | succ m ih =>
    intro K hK hm
    by_cases hfull : fixSet K = Finset.univ
    · have htriv : Nat.card K = 1 := by
        have : K = ⊥ := by
          ext g; simp only [Subgroup.mem_bot]
          constructor
          · intro hg; ext x; exact (mem_fixSet.mp (by rw [hfull]; simp)) g hg
          · rintro rfl; exact K.one_mem
        rw [this]; simp
      exact ⟨0, by simp [htriv], by rw [hfull]; simp⟩
    · have hne_compl : (fixSet K)ᶜ.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hc
        apply hfull
        ext x; simp only [mem_univ, iff_true]
        by_contra hx; have : x ∈ (fixSet K)ᶜ := mem_compl.mpr hx; rw [hc] at this; simp at this
      rcases hne_compl with ⟨z0, hz0⟩
      have hz0_not : z0 ∉ fixSet K := mem_compl.mp hz0
      have hv_fix : v ∈ fixSet K := mem_fixSet.mpr (fun g hg => (hK hg).1)
      have hw_fix : w ∈ fixSet K := mem_fixSet.mpr (fun g hg => (hK hg).2)
      classical
      let C : Finset V := Finset.univ.filter (fun x =>
        ∃ (hx : x ∈ fixSet K), (G.induce {a | a ∈ fixSet K}).Reachable ⟨v, hv_fix⟩ ⟨x, hx⟩)
      have hvC : v ∈ C := by simp [C, hv_fix]
      have hC_sub : C ⊆ fixSet K := by
        intro x hx; simp only [C, mem_filter, mem_univ, true_and] at hx; exact hx.1
      have hC_has_nbhd : ∀ u ∈ C, ∃ w' ∈ fixSet K, G.Adj u w' := by
        intro u hu
        by_cases huv : u = v
        · exact ⟨w, hw_fix, huv ▸ hvw⟩
        · simp only [C, mem_filter, mem_univ, true_and] at hu
          rcases hu with ⟨hu_fix, ⟨p⟩⟩
          have hp_rev := p.reverse
          cases hp_rev with
          | nil => exact absurd rfl huv
          | @cons _ y _ huy _ => exact ⟨y.1, y.2, huy⟩
      have hcut : ∃ u ∈ C, ∃ x ∉ fixSet K, G.Adj u x := by
        rcases hconn.preconnected v z0 with ⟨p⟩
        have hstep : ∀ (a b : V) (q : G.Walk a b), a ∈ C → b ∉ C →
            ∃ u ∈ C, ∃ x ∉ C, G.Adj u x := by
          intro a b q
          induction q with
          | nil => intro ha hb; exact absurd ha hb
          | @cons a1 a2 b1 ha12 q' ih =>
            intro ha1 hb1
            by_cases ha2 : a2 ∈ C
            · exact ih ha2 hb1
            · exact ⟨a1, ha1, a2, ha2, ha12⟩
        have hz0C : z0 ∉ C := fun h => hz0_not (hC_sub h)
        rcases hstep v z0 p hvC hz0C with ⟨u, huC, x, hxC, hux⟩
        have hx_notfix : x ∉ fixSet K := by
          intro hxfix
          apply hxC
          simp only [C, mem_filter, mem_univ, true_and] at huC ⊢
          exact ⟨hxfix, huC.2.trans (SimpleGraph.Adj.reachable hux)⟩
        exact ⟨u, huC, x, hx_notfix, hux⟩
      rcases hcut with ⟨u, huC, x, hx_notfix, hux⟩
      rcases hC_has_nbhd u huC with ⟨w', hw'_fix, huw'⟩
      have hwx' : w' ≠ x := fun h => hx_notfix (h ▸ hw'_fix)
      have hx_not : ∃ g ∈ K, g x ≠ x := by
        by_contra hall
        push Not at hall
        exact hx_notfix (mem_fixSet.mpr hall)
      rcases cubic_orbit_two_of_fixed_edge G hreg K huw' hux hwx'
        (fun g hg => (mem_fixSet.mp (hC_sub huC)) g hg)
        (fun g hg => (mem_fixSet.mp hw'_fix) g hg) hx_not with
        ⟨y, huy, hyw', hyx, _, hcard_eq, hfix_y⟩
      let K' : Subgroup (G ≃g G) := K ⊓ stab G x
      have hK'_le : K' ≤ arcStab G v w := le_trans inf_le_left hK
      have hS_sub : insert x (insert y (fixSet K)) ⊆ fixSet K' := by
        intro z hz
        simp only [mem_insert] at hz
        rw [mem_fixSet]
        rcases hz with rfl | rfl | hz
        · intro g hg; exact hg.2
        · intro g hg; exact hfix_y g hg
        · intro g hg; exact (mem_fixSet.mp hz) g hg.1
      have hy_notfix : y ∉ fixSet K := by
        intro hyf
        rcases hx_not with ⟨g, hgK, hgx⟩
        have := cubic_fix_third_neighbor G hreg g huw' huy hux hyw'.symm hwx' hyx
          ((mem_fixSet.mp (hC_sub huC)) g hgK)
          ((mem_fixSet.mp hw'_fix) g hgK)
          ((mem_fixSet.mp hyf) g hgK)
        exact hgx this
      have hcard_inc : (fixSet K).card + 2 ≤ (fixSet K').card := by
        have h1 : (insert x (insert y (fixSet K))).card = (fixSet K).card + 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hyx.symm, hx_notfix]),
              Finset.card_insert_of_notMem hy_notfix]
        linarith [Finset.card_le_card hS_sub]
      have hm' : Fintype.card V - (fixSet K').card ≤ m := by
        have hlt_univ : (fixSet K).card < Fintype.card V := by
          exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hfull)
        have hle_univ : (fixSet K').card ≤ Fintype.card V := Finset.card_le_univ _
        omega
      rcases ih K' hK'_le hm' with ⟨k', hk', hle'⟩
      refine ⟨k' + 1, ?_, ?_⟩
      · rw [hcard_eq, hk', pow_succ']
      · omega

/-- Convert the natural-number 4th-power inequality to the real rpow target inequality. -/
theorem nat_fourth_pow_to_real (a n : ℕ) (h : a ^ 4 < n ^ 4 * 2 ^ n) :
    (a : ℝ) < (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 4) := by
  have hpos : (0 : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 4) := by positivity
  by_contra hge
  push Not at hge
  have hpow : ((n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 4)) ^ 4 ≤ (a : ℝ) ^ 4 :=
    pow_le_pow_left₀ hpos hge 4
  have h2pow : ((2 : ℝ) ^ ((n : ℝ) / 4)) ^ 4 = (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 4)) 4,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hmul : ((n : ℝ) / 4) * (4 : ℕ) = (n : ℝ) := by push_cast; ring
    rw [hmul, Real.rpow_natCast]
  have hrhs : ((n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 4)) ^ 4 = (n : ℝ) ^ 4 * (2 : ℝ) ^ n := by
    rw [mul_pow, h2pow]
  have hlt : ((a ^ 4 : ℕ) : ℝ) < ((n ^ 4 * 2 ^ n : ℕ) : ℝ) := Nat.cast_lt.mpr h
  rw [hrhs] at hpow
  push_cast at hlt
  linarith

end MO136929


namespace MO136929

open SimpleGraph Finset

/-! Section 1: Orbits and 2-group neighbor dichotomy -/

/-- The K-orbit of a vertex x as a Finset. -/
noncomputable def orb {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (K : Subgroup (G ≃g G)) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun y => ∃ g ∈ K, g x = y)

lemma mem_orb {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {K : Subgroup (G ≃g G)} {x y : V} :
    y ∈ orb K x ↔ ∃ g ∈ K, g x = y := by
  classical
  simp [orb]

lemma self_mem_orb {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (K : Subgroup (G ≃g G)) (x : V) : x ∈ orb K x :=
  mem_orb.mpr ⟨1, K.one_mem, rfl⟩

lemma orb_eq_of_mem {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {K : Subgroup (G ≃g G)} {x y : V} (hy : y ∈ orb K x) :
    orb K y = orb K x := by
  rcases mem_orb.mp hy with ⟨g0, hg0, rfl⟩
  ext z
  simp only [mem_orb]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g * g0, K.mul_mem hg hg0, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g * g0⁻¹, K.mul_mem hg (K.inv_mem hg0), ?_⟩
    change g (g0.symm (g0 x)) = g x
    rw [g0.symm_apply_apply]

lemma card_orb_mul_card_stab {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (K : Subgroup (G ≃g G)) (x : V) :
    Nat.card K = (orb K x).card * Nat.card (K ⊓ stab G x : Subgroup (G ≃g G)) := by
  classical
  have : Finite (G ≃g G) :=
    Finite.of_injective (fun g : G ≃g G => (g : V → V)) (fun _ _ h => RelIso.ext (congrFun h))
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype (K ⊓ stab G x : Subgroup (G ≃g G)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hmaps : ∀ g ∈ (Finset.univ : Finset K), g.1 x ∈ orb K x :=
    fun g _ => mem_orb.mpr ⟨g.1, g.2, rfl⟩
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun g : K => g.1 x)
    (s := (Finset.univ : Finset K)) (t := orb K x) hmaps
  rw [Finset.card_univ] at hfib
  rw [hfib]
  have hconst : ∀ y ∈ orb K x,
      ((Finset.univ : Finset K).filter (fun g => g.1 x = y)).card =
        Fintype.card (K ⊓ stab G x : Subgroup (G ≃g G)) := by
    intro y hy
    rcases mem_orb.mp hy with ⟨g0, hg0, rfl⟩
    rw [← Finset.card_univ]
    symm
    refine Finset.card_bij
      (fun (k : (K ⊓ stab G x : Subgroup (G ≃g G))) _ =>
        (⟨g0 * k.1, K.mul_mem hg0 k.2.1⟩ : K)) ?_ ?_ ?_
    · intro k _
      simp only [mem_filter, mem_univ, true_and]
      change g0 (k.1 x) = g0 x
      rw [k.2.2]
    · intro k1 _ k2 _ h
      have h1 : g0 * k1.1 = g0 * k2.1 := congrArg Subtype.val h
      exact Subtype.ext (mul_left_cancel h1)
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg
      have hmem : g0⁻¹ * g.1 ∈ (K ⊓ stab G x : Subgroup (G ≃g G)) := by
        refine ⟨K.mul_mem (K.inv_mem hg0) g.2, ?_⟩
        change g0.symm (g.1 x) = x
        rw [hg]
        exact g0.symm_apply_apply x
      refine ⟨⟨g0⁻¹ * g.1, hmem⟩, mem_univ _, ?_⟩
      ext
      simp
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

lemma card_orb_ne_three_of_two_pow {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {K : Subgroup (G ≃g G)} {k : ℕ} (hk : Nat.card K = 2 ^ k) (x : V) :
    (orb K x).card ≠ 3 := by
  intro h3
  have hmul := card_orb_mul_card_stab G K x
  rw [hk, h3] at hmul
  have hdvd : 3 ∣ 2 ^ k := ⟨_, hmul⟩
  have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd
  omega

/-- Neighbors of u outside fixSet K. -/
noncomputable def outPair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Subgroup (G ≃g G)) (u : V) : Finset V :=
  G.neighborFinset u \ fixSet K

/-- Frontier vertices in fixSet K with at least one neighbor outside fixSet K. -/
noncomputable def frontier {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Subgroup (G ≃g G)) : Finset V :=
  (fixSet K).filter (fun u => (outPair G K u).card ≠ 0)

/-- Outgoing 2-element neighbor pairs (slots) of frontier vertices. -/
noncomputable def slots {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Subgroup (G ≃g G)) : Finset (Finset V) :=
  (frontier G K).image (outPair G K)

/-- Frontier vertices sharing a given slot P. -/
noncomputable def slotFiber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Subgroup (G ≃g G)) (P : Finset V) : Finset V :=
  (frontier G K).filter (fun u => outPair G K u = P)

lemma fixSet_has_fixed_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {K : Subgroup (G ≃g G)} {k : ℕ} (hk : Nat.card K = 2 ^ k)
    {u : V} (hu : u ∈ fixSet K) :
    ∃ w' ∈ G.neighborFinset u, w' ∈ fixSet K := by
  classical
  have hdeg : (G.neighborFinset u).card = 3 := by
    rw [G.card_neighborFinset_eq_degree, hreg u]
  have horb_sub : ∀ x ∈ G.neighborFinset u, orb K x ⊆ G.neighborFinset u := by
    intro x hx y hy
    rcases mem_orb.mp hy with ⟨g, hg, rfl⟩
    rw [SimpleGraph.mem_neighborFinset] at hx ⊢
    rw [← (mem_fixSet.mp hu) g hg]
    exact g.map_rel_iff.mpr hx
  have horb_card : ∀ x ∈ G.neighborFinset u, (orb K x).card = 1 ∨ (orb K x).card = 2 := by
    intro x hx
    have hpos : 1 ≤ (orb K x).card := Finset.card_pos.mpr ⟨x, self_mem_orb K x⟩
    have hle : (orb K x).card ≤ 3 := hdeg ▸ Finset.card_le_card (horb_sub x hx)
    have hne3 : (orb K x).card ≠ 3 := card_orb_ne_three_of_two_pow G hk x
    omega
  by_contra hnone
  push Not at hnone
  have hall2 : ∀ x ∈ G.neighborFinset u, (orb K x).card = 2 := by
    intro x hx
    rcases horb_card x hx with h1 | h2
    · exfalso
      apply hnone x hx
      rw [mem_fixSet]
      intro g hg
      have hgx : g x ∈ orb K x := mem_orb.mpr ⟨g, hg, rfl⟩
      rcases Finset.card_eq_one.mp h1 with ⟨z, hz⟩
      have hx_eq : x = z := Finset.mem_singleton.mp (hz ▸ self_mem_orb K x)
      have hgx_eq : g x = z := Finset.mem_singleton.mp (hz ▸ hgx)
      exact hgx_eq.trans hx_eq.symm
    · exact h2
  let O := (G.neighborFinset u).image (orb K)
  have hbi : G.neighborFinset u = O.biUnion id := by
    ext x
    simp only [O, mem_biUnion, mem_image, id_eq]
    constructor
    · intro hx
      exact ⟨orb K x, ⟨x, hx, rfl⟩, self_mem_orb K x⟩
    · rintro ⟨P, ⟨y, hy, rfl⟩, hxP⟩
      exact horb_sub y hy hxP
  have hdisj : (O : Set (Finset V)).PairwiseDisjoint id := by
    intro P1 hP1 P2 hP2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz1 hz2
    simp only [O, mem_coe, mem_image] at hP1 hP2
    rcases hP1 with ⟨x1, _, rfl⟩
    rcases hP2 with ⟨x2, _, rfl⟩
    have e1 := orb_eq_of_mem hz1
    have e2 := orb_eq_of_mem hz2
    exact hne (e1.symm.trans e2)
  have hcard3 : 3 = ∑ P ∈ O, P.card := by
    rw [← hdeg, hbi, Finset.card_biUnion hdisj]
    rfl
  have hconst2 : ∀ P ∈ O, P.card = 2 := by
    intro P hP
    simp only [O, mem_image] at hP
    rcases hP with ⟨x, hx, rfl⟩
    exact hall2 x hx
  rw [Finset.sum_congr rfl hconst2, Finset.sum_const, smul_eq_mul] at hcard3
  omega

lemma fixSet_neighbor_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {K : Subgroup (G ≃g G)} {k : ℕ} (hk : Nat.card K = 2 ^ k)
    {u : V} (hu : u ∈ fixSet K) :
    outPair G K u = ∅ ∨
      ((outPair G K u).card = 2 ∧
        ∀ x ∈ outPair G K u, orb K x = outPair G K u ∧
          Nat.card K = 2 * Nat.card (K ⊓ stab G x : Subgroup (G ≃g G))) := by
  by_cases hempty : outPair G K u = ∅
  · exact Or.inl hempty
  · right
    have hne : (outPair G K u).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    rcases fixSet_has_fixed_neighbor G hreg hk hu with ⟨w', hw'N, hw'fix⟩
    have huw' : G.Adj u w' := (G.mem_neighborFinset u w').mp hw'N
    have hprop : ∀ x ∈ outPair G K u,
        (outPair G K u).card = 2 ∧ orb K x = outPair G K u ∧
          Nat.card K = 2 * Nat.card (K ⊓ stab G x : Subgroup (G ≃g G)) := by
      intro x hx
      have hxN : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_sdiff.mp hx).1
      have hx_notfix : x ∉ fixSet K := (mem_sdiff.mp hx).2
      have hwx' : w' ≠ x := fun h => hx_notfix (h ▸ hw'fix)
      have hx_not : ∃ g ∈ K, g x ≠ x := by
        by_contra hall
        push Not at hall
        exact hx_notfix (mem_fixSet.mpr hall)
      rcases cubic_orbit_two_of_fixed_edge G hreg K huw' hxN hwx'
        (fun g hg => (mem_fixSet.mp hu) g hg)
        (fun g hg => (mem_fixSet.mp hw'fix) g hg) hx_not with
        ⟨y, huy, hyw', hyx, horb_xy, hcard_eq, _⟩
      have hy_notfix : y ∉ fixSet K := by
        intro hyf
        rcases hx_not with ⟨g, hgK, hgx⟩
        exact hgx (cubic_fix_third_neighbor G hreg g huw' huy hxN hyw'.symm hwx' hyx
          ((mem_fixSet.mp hu) g hgK) ((mem_fixSet.mp hw'fix) g hgK) ((mem_fixSet.mp hyf) g hgK))
      have hN : G.neighborFinset u = {w', x, y} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact (G.mem_neighborFinset _ _).mpr huw'
          · exact (G.mem_neighborFinset _ _).mpr hxN
          · exact (G.mem_neighborFinset _ _).mpr huy
        · rw [G.card_neighborFinset_eq_degree, hreg u]
          simp [hwx', hyw'.symm, hyx.symm]
      have hout_eq : outPair G K u = {x, y} := by
        ext z
        simp only [outPair, mem_sdiff, hN, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hz⟩
          · exact absurd hw'fix hz
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), hx_notfix⟩
          · exact ⟨Or.inr (Or.inr rfl), hy_notfix⟩
      have horb_eq : orb K x = {x, y} := by
        ext z
        simp only [mem_orb, mem_insert, mem_singleton]
        constructor
        · rintro ⟨g, hg, rfl⟩
          exact horb_xy g hg
        · rintro (rfl | rfl)
          · exact ⟨1, K.one_mem, rfl⟩
          · rcases hx_not with ⟨g0, hg0, hg0x⟩
            exact ⟨g0, hg0, (horb_xy g0 hg0).resolve_left hg0x⟩
      refine ⟨?_, ?_, hcard_eq⟩
      · rw [hout_eq, Finset.card_pair hyx.symm]
      · rw [horb_eq, hout_eq]
    rcases hne with ⟨x0, hx0⟩
    exact ⟨(hprop x0 hx0).1, fun x hx => ⟨(hprop x hx).2.1, (hprop x hx).2.2⟩⟩

lemma mem_frontier_card_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {K : Subgroup (G ≃g G)} {k : ℕ} (hk : Nat.card K = 2 ^ k)
    {u : V} (hu : u ∈ frontier G K) :
    (outPair G K u).card = 2 ∧
      ∀ x ∈ outPair G K u, orb K x = outPair G K u ∧
        Nat.card K = 2 * Nat.card (K ⊓ stab G x : Subgroup (G ≃g G)) := by
  have hufix : u ∈ fixSet K := (mem_filter.mp hu).1
  have hne : (outPair G K u).card ≠ 0 := (mem_filter.mp hu).2
  rcases fixSet_neighbor_dichotomy G hreg hk hufix with hempty | h2
  · exfalso; exact hne (by rw [hempty]; simp)
  · exact h2

lemma slot_props {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {K : Subgroup (G ≃g G)} {k : ℕ} (hk : Nat.card K = 2 ^ k)
    {P : Finset V} (hP : P ∈ slots G K) :
    P.card = 2 ∧ P ⊆ (fixSet K)ᶜ ∧ ∀ x ∈ P, orb K x = P := by
  rcases mem_image.mp hP with ⟨u, hu, rfl⟩
  have h2 := mem_frontier_card_two G hreg hk hu
  refine ⟨h2.1, ?_, fun x hx => (h2.2 x hx).1⟩
  intro x hx
  exact mem_compl.mpr (mem_sdiff.mp hx).2

lemma card_slotFiber_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hk23 : K23Free G) {K : Subgroup (G ≃g G)} {k : ℕ} (hk : Nat.card K = 2 ^ k)
    {P : Finset V} (hP : P ∈ slots G K) :
    (slotFiber G K P).card ≤ 2 := by
  have hP2 : P.card = 2 := (slot_props G hreg hk hP).1
  rcases Finset.card_eq_two.mp hP2 with ⟨y1, y2, hy12, hPeq⟩
  by_contra hgt
  push Not at hgt
  have hsub1 : slotFiber G K P ⊆ G.neighborFinset y1 := by
    intro u hu
    have hout : outPair G K u = P := (mem_filter.mp hu).2
    have hy1 : y1 ∈ outPair G K u := by rw [hout, hPeq]; simp
    exact (G.mem_neighborFinset y1 u).mpr (G.adj_symm ((G.mem_neighborFinset u y1).mp (mem_sdiff.mp hy1).1))
  have hsub2 : slotFiber G K P ⊆ G.neighborFinset y2 := by
    intro u hu
    have hout : outPair G K u = P := (mem_filter.mp hu).2
    have hy2 : y2 ∈ outPair G K u := by rw [hout, hPeq]; simp
    exact (G.mem_neighborFinset y2 u).mpr (G.adj_symm ((G.mem_neighborFinset u y2).mp (mem_sdiff.mp hy2).1))
  have hd1 : (G.neighborFinset y1).card = 3 := by rw [G.card_neighborFinset_eq_degree, hreg y1]
  have hd2 : (G.neighborFinset y2).card = 3 := by rw [G.card_neighborFinset_eq_degree, hreg y2]
  have heq1 : slotFiber G K P = G.neighborFinset y1 :=
    Finset.eq_of_subset_of_card_le hsub1 (by omega)
  have heq2 : slotFiber G K P = G.neighborFinset y2 :=
    Finset.eq_of_subset_of_card_le hsub2 (by omega)
  exact hk23 y1 y2 hy12 (heq1.symm.trans heq2)

/-! Section 2: Connected components of G - S and K-orbits -/

/-- Connected component of x in G - S (empty if x in S). -/
noncomputable def compOf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun y =>
    ∃ (hx : x ∉ S) (hy : y ∉ S),
      (G.induce {z | z ∉ S}).Reachable ⟨x, hx⟩ ⟨y, hy⟩)

/-- All connected components of G - S. -/
noncomputable def comps {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) : Finset (Finset V) := by
  classical
  exact Sᶜ.image (compOf G S)

/-- K-orbit of the component of x in G - fixSet K. -/
noncomputable def compOrb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (K : Subgroup (G ≃g G)) (x : V) : Finset (Finset V) := by
  classical
  exact (comps G (fixSet K)).filter (fun C => ∃ g ∈ K, C = compOf G (fixSet K) (g x))

/-- Set of all K-orbits of connected components of G - fixSet K. -/
noncomputable def compOrbs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (K : Subgroup (G ≃g G)) : Finset (Finset (Finset V)) := by
  classical
  exact (fixSet K)ᶜ.image (compOrb G K)

/-- The unique K-orbit of components touched by a slot P. -/
noncomputable def slotToCompOrb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (K : Subgroup (G ≃g G)) (P : Finset V) : Finset (Finset V) := by
  classical
  exact P.biUnion (compOrb G K)

lemma mem_compOf {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {x y : V} :
    y ∈ compOf G S x ↔
      ∃ (hx : x ∉ S) (hy : y ∉ S), (G.induce {z | z ∉ S}).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  simp [compOf]

lemma self_mem_compOf {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {x : V} (hx : x ∉ S) :
    x ∈ compOf G S x :=
  mem_compOf.mpr ⟨hx, hx, SimpleGraph.Reachable.refl _⟩

lemma compOf_subset_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (x : V) :
    compOf G S x ⊆ Sᶜ := by
  intro y hy
  rcases mem_compOf.mp hy with ⟨_, hyS, _⟩
  exact mem_compl.mpr hyS

lemma compOf_eq_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {x y : V} (hy : y ∈ compOf G S x) :
    compOf G S y = compOf G S x := by
  rcases mem_compOf.mp hy with ⟨hxS, hyS, hxy⟩
  ext z
  simp only [mem_compOf]
  constructor
  · rintro ⟨_, hzS, hyz⟩
    exact ⟨hxS, hzS, hxy.trans hyz⟩
  · rintro ⟨_, hzS, hxz⟩
    exact ⟨hyS, hzS, hxy.symm.trans hxz⟩

lemma mem_compOf_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {x y z : V}
    (hy : y ∈ compOf G S x) (hyz : G.Adj y z) (hz : z ∉ S) :
    z ∈ compOf G S x := by
  rcases mem_compOf.mp hy with ⟨hxS, hyS, hxy⟩
  exact mem_compOf.mpr ⟨hxS, hz, hxy.trans (SimpleGraph.Adj.reachable hyz)⟩

lemma cutEdges_compOf_snd_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V)
    {p : V × V} (hp : p ∈ cutEdges G (compOf G S x)) :
    p.2 ∈ S := by
  simp only [cutEdges, mem_filter, mem_product, mem_compl] at hp
  by_contra hnotS
  exact hp.1.2 (mem_compOf_of_adj hp.1.1 hp.2 hnotS)

lemma iso_mem_fixSet_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K : Subgroup (G ≃g G)} {g : G ≃g G} (hg : g ∈ K) (x : V) :
    g x ∈ fixSet K ↔ x ∈ fixSet K := by
  constructor
  · intro hgx
    have h1 : g⁻¹ (g x) = g x := (mem_fixSet.mp hgx) g⁻¹ (K.inv_mem hg)
    have h2 : g⁻¹ (g x) = x := g.symm_apply_apply x
    rw [← h2, h1]
    exact hgx
  · intro hx
    rw [(mem_fixSet.mp hx) g hg]
    exact hx

lemma walk_map_iso_induce {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (g : G ≃g G)
    (hgS : ∀ z, g z ∈ S ↔ z ∈ S)
    {a b : {z : V | z ∉ S}} (p : (G.induce {z | z ∉ S}).Walk a b) :
    (G.induce {z | z ∉ S}).Reachable
      ⟨g a.1, fun h => a.2 ((hgS a.1).mp h)⟩
      ⟨g b.1, fun h => b.2 ((hgS b.1).mp h)⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w huv q ih =>
    have hadj : (G.induce {z | z ∉ S}).Adj
        ⟨g u.1, fun h => u.2 ((hgS u.1).mp h)⟩
        ⟨g v.1, fun h => v.2 ((hgS v.1).mp h)⟩ := g.map_rel_iff.mpr huv
    exact (SimpleGraph.Adj.reachable hadj).trans ih

lemma compOf_image_iso {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {S : Finset V} (g : G ≃g G) (hgS : ∀ z, g z ∈ S ↔ z ∈ S) (x : V) :
    (compOf G S x).image g = compOf G S (g x) := by
  have hgS_inv : ∀ z, g.symm z ∈ S ↔ z ∈ S := by
    intro z
    have h := hgS (g.symm z)
    rw [g.apply_symm_apply] at h
    exact h.symm
  ext y
  simp only [mem_image, mem_compOf]
  constructor
  · rintro ⟨z, ⟨hxS, hzS, ⟨p⟩⟩, rfl⟩
    exact ⟨fun h => hxS ((hgS x).mp h), fun h => hzS ((hgS z).mp h),
      walk_map_iso_induce g hgS p⟩
  · rintro ⟨hgxS, hyS, ⟨p⟩⟩
    refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
    have hxS : x ∉ S := fun h => hgxS ((hgS x).mpr h)
    have hgyS : g.symm y ∉ S := fun h => hyS ((hgS_inv y).mp h)
    have hr := walk_map_iso_induce g.symm hgS_inv p
    have heq : (⟨g.symm (g x), fun h => hgxS ((hgS_inv (g x)).mp h)⟩ : {z : V | z ∉ S}) =
        ⟨x, hxS⟩ := Subtype.ext (g.symm_apply_apply x)
    rw [heq] at hr
    exact ⟨hxS, hgyS, hr⟩

lemma compOf_image_mem_K {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {K : Subgroup (G ≃g G)} {g : G ≃g G} (hg : g ∈ K) (x : V) :
    (compOf G (fixSet K) x).image g = compOf G (fixSet K) (g x) :=
  compOf_image_iso G g (iso_mem_fixSet_iff hg) x

lemma mem_compOrb_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K : Subgroup (G ≃g G)} {x : V} (hx : x ∉ fixSet K) {C : Finset V} :
    C ∈ compOrb G K x ↔ ∃ g ∈ K, C = compOf G (fixSet K) (g x) := by
  classical
  simp only [compOrb, mem_filter, comps, mem_image, mem_compl, and_iff_right_iff_imp]
  rintro ⟨g, hg, rfl⟩
  exact ⟨g x, fun h => hx ((iso_mem_fixSet_iff hg x).mp h), rfl⟩

lemma compOf_mem_compOrb {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K : Subgroup (G ≃g G)} {x : V} (hx : x ∉ fixSet K) :
    compOf G (fixSet K) x ∈ compOrb G K x :=
  (mem_compOrb_iff hx).mpr ⟨1, K.one_mem, rfl⟩

lemma compOrb_eq_of_mem_K {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K : Subgroup (G ≃g G)} {g : G ≃g G} (hg : g ∈ K) {x : V}
    (hx : x ∉ fixSet K) :
    compOrb G K (g x) = compOrb G K x := by
  have hgx : g x ∉ fixSet K := fun h => hx ((iso_mem_fixSet_iff hg x).mp h)
  ext C
  rw [mem_compOrb_iff hgx, mem_compOrb_iff hx]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h * g, K.mul_mem hh hg, rfl⟩
  · rintro ⟨h, hh, rfl⟩
    refine ⟨h * g⁻¹, K.mul_mem hh (K.inv_mem hg), ?_⟩
    show compOf G (fixSet K) (h x) = compOf G (fixSet K) (h (g.symm (g x)))
    rw [g.symm_apply_apply]

lemma compOrb_eq_of_mem_compOf {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K : Subgroup (G ≃g G)} {x y : V}
    (hy : y ∈ compOf G (fixSet K) x) :
    compOrb G K y = compOrb G K x := by
  have hx : x ∉ fixSet K := (mem_compOf.mp hy).1
  have hyS : y ∉ fixSet K := (mem_compOf.mp hy).2.1
  have hceq : compOf G (fixSet K) y = compOf G (fixSet K) x := compOf_eq_of_mem hy
  ext C
  rw [mem_compOrb_iff hyS, mem_compOrb_iff hx]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g, hg, ?_⟩
    rw [← compOf_image_mem_K G hg y, ← compOf_image_mem_K G hg x, hceq]
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g, hg, ?_⟩
    rw [← compOf_image_mem_K G hg y, ← compOf_image_mem_K G hg x, hceq]

lemma compOrb_eq_of_mem_compOrb {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K : Subgroup (G ≃g G)} {x y : V} {C : Finset V}
    (hx : x ∉ fixSet K) (hC : C ∈ compOrb G K x) (hy : y ∈ C) :
    compOrb G K y = compOrb G K x := by
  rcases (mem_compOrb_iff hx).mp hC with ⟨g, hg, rfl⟩
  exact (compOrb_eq_of_mem_compOf hy).trans (compOrb_eq_of_mem_K hg hx)

lemma slotToCompOrb_eq_compOrb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {K : Subgroup (G ≃g G)} {k : ℕ} (hk : Nat.card K = 2 ^ k)
    {P : Finset V} (hP : P ∈ slots G K) {y : V} (hy : y ∈ P) :
    slotToCompOrb G K P = compOrb G K y := by
  classical
  have hprops := slot_props G hreg hk hP
  have hyS : y ∉ fixSet K := mem_compl.mp (hprops.2.1 hy)
  ext C
  simp only [slotToCompOrb, mem_biUnion]
  constructor
  · rintro ⟨z, hz, hCz⟩
    have hz_orb : z ∈ orb K y := by rw [hprops.2.2 y hy]; exact hz
    rcases mem_orb.mp hz_orb with ⟨g, hg, rfl⟩
    rwa [compOrb_eq_of_mem_K hg hyS] at hCz
  · intro hCy
    exact ⟨y, hy, hCy⟩

lemma slotToCompOrb_mem_compOrbs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {K : Subgroup (G ≃g G)} {k : ℕ} (hk : Nat.card K = 2 ^ k)
    {P : Finset V} (hP : P ∈ slots G K) :
    slotToCompOrb G K P ∈ compOrbs G K := by
  classical
  have hprops := slot_props G hreg hk hP
  rcases Finset.card_pos.mp (by omega : 0 < P.card) with ⟨y, hy⟩
  rw [slotToCompOrb_eq_compOrb G hreg hk hP hy]
  exact mem_image.mpr ⟨y, hprops.2.1 hy, rfl⟩

/-! Section 3: Slot-Component Lemma (2 * c*(K) <= |slots(K)|) -/

lemma card_slots_touching_compOrb_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    (hk3 : K3Free G) (hk23 : K23Free G)
    {v w : V} (K : Subgroup (G ≃g G)) (hK : K ≤ arcStab G v w)
    {k : ℕ} (hk : Nat.card K = 2 ^ k)
    {D : Finset (Finset V)} (hD : D ∈ compOrbs G K) :
    2 ≤ ((slots G K).filter (fun P => slotToCompOrb G K P = D)).card := by
  classical
  rcases mem_image.mp hD with ⟨x0, hx0c, rfl⟩
  let F := (slots G K).filter (fun P => slotToCompOrb G K P = compOrb G K x0)
  change 2 ≤ F.card
  by_contra hlt
  push Not at hlt
  have hx0 : x0 ∉ fixSet K := mem_compl.mp hx0c
  let C := compOf G (fixSet K) x0
  have hC_ne : C.Nonempty := ⟨x0, self_mem_compOf hx0⟩
  have hv_fix : v ∈ fixSet K := mem_fixSet.mpr (fun g hg => (hK hg).1)
  have hC_sub_compl : C ⊆ (fixSet K)ᶜ := compOf_subset_compl G (fixSet K) x0
  have hCc_ne : Cᶜ.Nonempty := ⟨v, mem_compl.mpr (fun hvC => (mem_compl.mp (hC_sub_compl hvC)) hv_fix)⟩
  have hcutC : 3 ≤ cutSize G C := h3e.2 C hC_ne hCc_ne
  have hedge_slot : ∀ p ∈ cutEdges G C,
      p.2 ∈ frontier G K ∧ outPair G K p.2 ∈ F ∧ p.1 ∈ outPair G K p.2 := by
    intro p hp
    have huS : p.2 ∈ fixSet K := cutEdges_compOf_snd_mem G (fixSet K) x0 hp
    simp only [cutEdges, mem_filter, mem_product, mem_compl] at hp
    have hyC : p.1 ∈ C := hp.1.1
    have hy_notS : p.1 ∉ fixSet K := mem_compl.mp (hC_sub_compl hyC)
    have hpy_out : p.1 ∈ outPair G K p.2 :=
      mem_sdiff.mpr ⟨(G.mem_neighborFinset p.2 p.1).mpr (G.adj_symm hp.2), hy_notS⟩
    have huF : p.2 ∈ frontier G K :=
      mem_filter.mpr ⟨huS, (Finset.card_pos.mpr ⟨p.1, hpy_out⟩).ne'⟩
    have hslot : outPair G K p.2 ∈ slots G K := mem_image.mpr ⟨p.2, huF, rfl⟩
    have horb_eq : slotToCompOrb G K (outPair G K p.2) = compOrb G K x0 := by
      rw [slotToCompOrb_eq_compOrb G hreg hk hslot hpy_out]
      exact compOrb_eq_of_mem_compOf hyC
    exact ⟨huF, mem_filter.mpr ⟨hslot, horb_eq⟩, hpy_out⟩
  have hF_ne : F.Nonempty := by
    have hce_ne : (cutEdges G C).Nonempty := Finset.card_pos.mp (by omega : 0 < cutSize G C)
    rcases hce_ne with ⟨p, hp⟩
    exact ⟨outPair G K p.2, (hedge_slot p hp).2.1⟩
  have hF_card1 : F.card = 1 := by
    have hpos := Finset.card_pos.mpr hF_ne
    omega
  rcases Finset.card_eq_one.mp hF_card1 with ⟨P, hFeq⟩
  have hP_slot : P ∈ slots G K := (mem_filter.mp (by rw [hFeq]; simp : P ∈ F)).1
  have hce_sub : cutEdges G C ⊆ (P ∩ C) ×ˢ slotFiber G K P := by
    intro p hp
    have h1 := hedge_slot p hp
    have hPeq : outPair G K p.2 = P := Finset.mem_singleton.mp (hFeq ▸ h1.2.1)
    have hyC : p.1 ∈ C := (mem_product.mp (mem_filter.mp hp).1).1
    refine mem_product.mpr ⟨mem_inter.mpr ⟨hPeq ▸ h1.2.2, hyC⟩, mem_filter.mpr ⟨h1.1, hPeq⟩⟩
  have hcut_le : cutSize G C ≤ (P ∩ C).card * (slotFiber G K P).card := by
    calc cutSize G C = (cutEdges G C).card := rfl
      _ ≤ ((P ∩ C) ×ˢ slotFiber G K P).card := Finset.card_le_card hce_sub
      _ = (P ∩ C).card * (slotFiber G K P).card := Finset.card_product _ _
  have hPcard : P.card = 2 := (slot_props G hreg hk hP_slot).1
  have hPC_le : (P ∩ C).card ≤ 2 := hPcard ▸ Finset.card_le_card Finset.inter_subset_left
  have hfib_le : (slotFiber G K P).card ≤ 2 := card_slotFiber_le_two G hreg hk23 hk hP_slot
  have hPC_eq : (P ∩ C).card = 2 := by nlinarith
  have hfib_eq : (slotFiber G K P).card = 2 := by nlinarith
  have hP_sub_C : P ⊆ C := by
    have heq : P ∩ C = P := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    rw [← heq]
    exact Finset.inter_subset_right
  rcases Finset.card_eq_two.mp hPcard with ⟨y1, y2, hy12, hPeq⟩
  rcases Finset.card_eq_two.mp hfib_eq with ⟨u1, u2, hu12, hfibeq⟩
  have hu1_mem : u1 ∈ slotFiber G K P := by rw [hfibeq]; simp
  have hu2_mem : u2 ∈ slotFiber G K P := by rw [hfibeq]; simp
  have hu1_adj1 : G.Adj u1 y1 := by
    have h : y1 ∈ outPair G K u1 := by rw [(mem_filter.mp hu1_mem).2, hPeq]; simp
    exact (G.mem_neighborFinset u1 y1).mp (mem_sdiff.mp h).1
  have hu1_adj2 : G.Adj u1 y2 := by
    have h : y2 ∈ outPair G K u1 := by rw [(mem_filter.mp hu1_mem).2, hPeq]; simp
    exact (G.mem_neighborFinset u1 y2).mp (mem_sdiff.mp h).1
  have hu2_adj1 : G.Adj u2 y1 := by
    have h : y1 ∈ outPair G K u2 := by rw [(mem_filter.mp hu2_mem).2, hPeq]; simp
    exact (G.mem_neighborFinset u2 y1).mp (mem_sdiff.mp h).1
  have hu2_adj2 : G.Adj u2 y2 := by
    have h : y2 ∈ outPair G K u2 := by rw [(mem_filter.mp hu2_mem).2, hPeq]; simp
    exact (G.mem_neighborFinset u2 y2).mp (mem_sdiff.mp h).1
  let U := C \ P
  by_cases hU : U.Nonempty
  · have hUc : Uᶜ.Nonempty := ⟨v, mem_compl.mpr (fun hvU =>
      (mem_compl.mp (hC_sub_compl (mem_sdiff.mp hvU).1)) hv_fix)⟩
    have hcutU : 3 ≤ cutSize G U := h3e.2 U hU hUc
    have hceU_snd : ∀ p ∈ cutEdges G U, p.2 ∈ P := by
      intro p hp
      simp only [cutEdges, mem_filter, mem_product, mem_compl, U, mem_sdiff] at hp
      have hp1C : p.1 ∈ C := hp.1.1.1
      have hp1notP : p.1 ∉ P := hp.1.1.2
      by_cases hp2S : p.2 ∈ fixSet K
      · exfalso
        have hp2C : p.2 ∉ C := fun h => (mem_compl.mp (hC_sub_compl h)) hp2S
        have hp_cutC : p ∈ cutEdges G C := by
          simp only [cutEdges, mem_filter, mem_product, mem_compl]
          exact ⟨⟨hp1C, hp2C⟩, hp.2⟩
        have h1 := hedge_slot p hp_cutC
        have hPeq2 : outPair G K p.2 = P := Finset.mem_singleton.mp (hFeq ▸ h1.2.1)
        exact hp1notP (hPeq2 ▸ h1.2.2)
      · have hp2C : p.2 ∈ C := mem_compOf_of_adj hp1C hp.2 hp2S
        by_contra hp2notP
        exact hp.1.2 ⟨hp2C, hp2notP⟩
    have hcutU_le : cutSize G U ≤ (G.neighborFinset y1 ∩ U).card + (G.neighborFinset y2 ∩ U).card := by
      have hsub : cutEdges G U ⊆
          (G.neighborFinset y1 ∩ U).image (fun a => (a, y1)) ∪
          (G.neighborFinset y2 ∩ U).image (fun a => (a, y2)) := by
        intro p hp
        have hp2P : p.2 ∈ P := hceU_snd p hp
        rw [hPeq] at hp2P
        simp only [mem_insert, mem_singleton] at hp2P
        simp only [cutEdges, mem_filter, mem_product, mem_compl] at hp
        rcases hp2P with h1 | h2
        · apply Finset.mem_union_left
          refine mem_image.mpr ⟨p.1, mem_inter.mpr ⟨?_, hp.1.1⟩, Prod.ext rfl h1.symm⟩
          rw [SimpleGraph.mem_neighborFinset, ← h1]
          exact G.adj_symm hp.2
        · apply Finset.mem_union_right
          refine mem_image.mpr ⟨p.1, mem_inter.mpr ⟨?_, hp.1.1⟩, Prod.ext rfl h2.symm⟩
          rw [SimpleGraph.mem_neighborFinset, ← h2]
          exact G.adj_symm hp.2
      calc cutSize G U = (cutEdges G U).card := rfl
        _ ≤ ((G.neighborFinset y1 ∩ U).image (fun a => (a, y1)) ∪
             (G.neighborFinset y2 ∩ U).image (fun a => (a, y2))).card := Finset.card_le_card hsub
        _ ≤ ((G.neighborFinset y1 ∩ U).image (fun a => (a, y1))).card +
            ((G.neighborFinset y2 ∩ U).image (fun a => (a, y2))).card := Finset.card_union_le _ _
        _ ≤ (G.neighborFinset y1 ∩ U).card + (G.neighborFinset y2 ∩ U).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
    have hu1_notU : u1 ∉ U := fun h =>
      (mem_compl.mp (hC_sub_compl (mem_sdiff.mp h).1)) (mem_filter.mp (mem_filter.mp hu1_mem).1).1
    have hu2_notU : u2 ∉ U := fun h =>
      (mem_compl.mp (hC_sub_compl (mem_sdiff.mp h).1)) (mem_filter.mp (mem_filter.mp hu2_mem).1).1
    have hnb_le : ∀ (y : V), G.Adj u1 y → G.Adj u2 y → (G.neighborFinset y ∩ U).card ≤ 1 := by
      intro y h1 h2
      have hsub_sdiff : ({u1, u2} : Finset V) ⊆ G.neighborFinset y \ U := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr (G.adj_symm h1), hu1_notU⟩
        · exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr (G.adj_symm h2), hu2_notU⟩
      have hs2 : 2 ≤ (G.neighborFinset y \ U).card := by
        calc 2 = ({u1, u2} : Finset V).card := by simp [hu12]
          _ ≤ (G.neighborFinset y \ U).card := Finset.card_le_card hsub_sdiff
      have htot := Finset.card_inter_add_card_sdiff (G.neighborFinset y) U
      have hdeg : (G.neighborFinset y).card = 3 := by rw [G.card_neighborFinset_eq_degree, hreg y]
      omega
    have h1le := hnb_le y1 hu1_adj1 hu2_adj1
    have h2le := hnb_le y2 hu1_adj2 hu2_adj2
    omega
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hU
    have hCeqP : C = P := Finset.Subset.antisymm hU hP_sub_C
    have hy1C : y1 ∈ C := hCeqP ▸ (by rw [hPeq]; simp)
    have hsub3 : G.neighborFinset y1 ⊆ {u1, u2, y2} := by
      intro z hz
      have hy1z : G.Adj y1 z := (G.mem_neighborFinset y1 z).mp hz
      by_cases hzS : z ∈ fixSet K
      · have hznotC : z ∉ C := fun h => (mem_compl.mp (hC_sub_compl h)) hzS
        have hp_cut : (y1, z) ∈ cutEdges G C := by
          simp only [cutEdges, mem_filter, mem_product, mem_compl]
          exact ⟨⟨hy1C, hznotC⟩, hy1z⟩
        have hz_fib : z ∈ slotFiber G K P := (mem_product.mp (hce_sub hp_cut)).2
        rw [hfibeq] at hz_fib
        simp only [mem_insert, mem_singleton] at hz_fib ⊢
        rcases hz_fib with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have hzC : z ∈ C := mem_compOf_of_adj hy1C hy1z hzS
        rw [hCeqP, hPeq] at hzC
        simp only [mem_insert, mem_singleton] at hzC ⊢
        rcases hzC with rfl | rfl
        · exact absurd rfl (G.ne_of_adj hy1z)
        · exact Or.inr (Or.inr rfl)
    have hdeg1 : (G.neighborFinset y1).card = 3 := by
      rw [G.card_neighborFinset_eq_degree, hreg y1]
    have hcard_le : ({u1, u2, y2} : Finset V).card ≤ 3 := by
      calc ({u1, u2, y2} : Finset V).card ≤ ({u2, y2} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ (({y2} : Finset V).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
        _ = 3 := by simp
    have heq3 : G.neighborFinset y1 = {u1, u2, y2} :=
      Finset.eq_of_subset_of_card_le hsub3 (by omega)
    have hy1y2 : G.Adj y1 y2 := by
      have : y2 ∈ G.neighborFinset y1 := by rw [heq3]; simp
      exact (G.mem_neighborFinset y1 y2).mp this
    exact hk3 u1 y1 y2 ⟨hu1_adj1, hy1y2, G.adj_symm hu1_adj2⟩

lemma two_mul_cstar_le_slots {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    (hk3 : K3Free G) (hk23 : K23Free G)
    {v w : V} (K : Subgroup (G ≃g G)) (hK : K ≤ arcStab G v w)
    {k : ℕ} (hk : Nat.card K = 2 ^ k) :
    2 * (compOrbs G K).card ≤ (slots G K).card := by
  classical
  have hmaps : ∀ P ∈ slots G K, slotToCompOrb G K P ∈ compOrbs G K :=
    fun P hP => slotToCompOrb_mem_compOrbs G hreg hk hP
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hfib]
  calc 2 * (compOrbs G K).card
      = ∑ _D ∈ compOrbs G K, 2 := by simp [mul_comm]
    _ ≤ ∑ D ∈ compOrbs G K, ((slots G K).filter (fun P => slotToCompOrb G K P = D)).card :=
        Finset.sum_le_sum (fun D hD =>
          card_slots_touching_compOrb_ge_two G hreg h3e hk3 hk23 K hK hk hD)

/-! Section 4: Single-step index-2 descent -/

lemma exists_index_two_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected)
    {v w : V} {K : Subgroup (G ≃g G)} (hK : K ≤ arcStab G v w)
    {k' : ℕ} (hk : Nat.card K = 2 ^ (k' + 1)) :
    ∃ (K' : Subgroup (G ≃g G)) (γ : G ≃g G),
      K' ≤ K ∧ Nat.card K' = 2 ^ k' ∧
      γ ∈ K ∧ γ ∉ K' ∧
      (∀ g ∈ K, g ∈ K' ∨ γ⁻¹ * g ∈ K') ∧
      (∀ k ∈ K', γ * k * γ⁻¹ ∈ K') ∧
      (∀ k ∈ K', γ⁻¹ * k * γ ∈ K') ∧
      γ * γ ∈ K' ∧
      (fixSet K' \ fixSet K).Nonempty := by
  have hK_ne_bot : K ≠ ⊥ := by
    intro hbot
    rw [hbot] at hk
    have h1 : Nat.card (⊥ : Subgroup (G ≃g G)) = 1 := Nat.card_unique
    have h2 : 2 ≤ 2 ^ (k' + 1) := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ (k' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hS_ne_univ : fixSet K ≠ Finset.univ := by
    intro huniv
    apply hK_ne_bot
    ext g
    simp only [Subgroup.mem_bot]
    constructor
    · intro hg
      ext x
      have hx : x ∈ fixSet K := by rw [huniv]; simp
      exact (mem_fixSet.mp hx) g hg
    · rintro rfl; exact K.one_mem
  have hSc_ne : (fixSet K)ᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hc
    apply hS_ne_univ
    ext x
    simp only [mem_univ, iff_true]
    by_contra hx
    have : x ∈ (fixSet K)ᶜ := mem_compl.mpr hx
    rw [hc] at this
    simp at this
  rcases hSc_ne with ⟨z0, hz0⟩
  have hv_fix : v ∈ fixSet K := mem_fixSet.mpr (fun g hg => (hK hg).1)
  have hz0_not : z0 ∉ fixSet K := mem_compl.mp hz0
  have hcut : ∃ u0 ∈ fixSet K, ∃ x0 ∉ fixSet K, G.Adj u0 x0 := by
    rcases hconn.preconnected v z0 with ⟨p⟩
    have hwalk : ∀ (a b : V) (q : G.Walk a b), a ∈ fixSet K → b ∉ fixSet K →
        ∃ u0 ∈ fixSet K, ∃ x0 ∉ fixSet K, G.Adj u0 x0 := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact absurd ha hb
      | @cons a1 a2 b1 ha12 q' ih =>
        intro ha1 hb1
        by_cases ha2 : a2 ∈ fixSet K
        · exact ih ha2 hb1
        · exact ⟨a1, ha1, a2, ha2, ha12⟩
    exact hwalk v z0 p hv_fix hz0_not
  rcases hcut with ⟨u0, hu0_fix, x0, hx0_not, hu0x0⟩
  have hx0_out : x0 ∈ outPair G K u0 :=
    mem_sdiff.mpr ⟨(G.mem_neighborFinset u0 x0).mpr hu0x0, hx0_not⟩
  have hu0_fr : u0 ∈ frontier G K :=
    mem_filter.mpr ⟨hu0_fix, (Finset.card_pos.mpr ⟨x0, hx0_out⟩).ne'⟩
  have h2 := mem_frontier_card_two G hreg hk hu0_fr
  have hcard2 : (outPair G K u0).card = 2 := h2.1
  have horb_eq : orb K x0 = outPair G K u0 := (h2.2 x0 hx0_out).1
  have hcard_mul : Nat.card K = 2 * Nat.card (K ⊓ stab G x0 : Subgroup (G ≃g G)) :=
    (h2.2 x0 hx0_out).2
  let K' : Subgroup (G ≃g G) := K ⊓ stab G x0
  have hK'_card : Nat.card K' = 2 ^ k' := by
    change Nat.card K = 2 * Nat.card K' at hcard_mul
    have hpow : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [pow_succ']
    omega
  have herase : ((outPair G K u0).erase x0).card = 1 := by
    rw [Finset.card_erase_of_mem hx0_out, hcard2]
  rcases Finset.card_eq_one.mp herase with ⟨y0, hy0_eq⟩
  have hy0_mem_er : y0 ∈ (outPair G K u0).erase x0 := by rw [hy0_eq]; simp
  have hy0_ne : y0 ≠ x0 := (Finset.mem_erase.mp hy0_mem_er).1
  have hy0_out : y0 ∈ outPair G K u0 := (Finset.mem_erase.mp hy0_mem_er).2
  have hout_pair : outPair G K u0 = {x0, y0} := by
    ext z
    constructor
    · intro hz
      by_cases hzx : z = x0
      · simp [hzx]
      · have hzer : z ∈ (outPair G K u0).erase x0 := Finset.mem_erase.mpr ⟨hzx, hz⟩
        rw [hy0_eq] at hzer
        simp [Finset.mem_singleton.mp hzer]
    · intro hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx0_out
      · exact hy0_out
  have horb_pair : orb K x0 = {x0, y0} := horb_eq.trans hout_pair
  have hy0_orb : y0 ∈ orb K x0 := by rw [horb_pair]; simp
  rcases mem_orb.mp hy0_orb with ⟨γ, hγK, hγx0⟩
  have hγ_not : γ ∉ K' := by
    intro hmem
    have : γ x0 = x0 := hmem.2
    exact hy0_ne (hγx0.symm.trans this)
  have hγy0 : γ y0 = x0 := by
    have hmem : γ y0 ∈ orb K x0 := by
      rw [← hγx0]
      exact mem_orb.mpr ⟨γ * γ, K.mul_mem hγK hγK, rfl⟩
    rw [horb_pair] at hmem
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact h1
    · exfalso
      exact hy0_ne (γ.injective (h2.trans hγx0.symm))
  have hγinv_x0 : γ⁻¹ x0 = y0 := by
    change γ.symm x0 = y0
    rw [← hγy0]
    exact γ.symm_apply_apply y0
  have hγinv_y0 : γ⁻¹ y0 = x0 := by
    change γ.symm y0 = x0
    rw [← hγx0]
    exact γ.symm_apply_apply x0
  have hk_fix_y0 : ∀ k ∈ K', k y0 = y0 := by
    intro k hk'
    have hmem : k y0 ∈ orb K x0 := by
      rw [← hγx0]
      exact mem_orb.mpr ⟨k * γ, K.mul_mem hk'.1 hγK, rfl⟩
    rw [horb_pair] at hmem
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exfalso
      have hkx0 : k x0 = x0 := hk'.2
      exact hy0_ne (k.injective (h1.trans hkx0.symm))
    · exact h2
  have hcoset : ∀ g ∈ K, g ∈ K' ∨ γ⁻¹ * g ∈ K' := by
    intro g hg
    have hmem : g x0 ∈ orb K x0 := mem_orb.mpr ⟨g, hg, rfl⟩
    rw [horb_pair] at hmem
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact Or.inl ⟨hg, h1⟩
    · right
      refine ⟨K.mul_mem (K.inv_mem hγK) hg, ?_⟩
      change γ.symm (g x0) = x0
      rw [h2]
      exact hγinv_y0
  have hnorm1 : ∀ k ∈ K', γ * k * γ⁻¹ ∈ K' := by
    intro k hk'
    refine ⟨K.mul_mem (K.mul_mem hγK hk'.1) (K.inv_mem hγK), ?_⟩
    change γ (k (γ⁻¹ x0)) = x0
    rw [hγinv_x0, hk_fix_y0 k hk', hγy0]
  have hnorm2 : ∀ k ∈ K', γ⁻¹ * k * γ ∈ K' := by
    intro k hk'
    refine ⟨K.mul_mem (K.mul_mem (K.inv_mem hγK) hk'.1) hγK, ?_⟩
    change γ⁻¹ (k (γ x0)) = x0
    rw [hγx0, hk_fix_y0 k hk', hγinv_y0]
  have hsq : γ * γ ∈ K' := by
    refine ⟨K.mul_mem hγK hγK, ?_⟩
    change γ (γ x0) = x0
    rw [hγx0, hγy0]
  have hAne : (fixSet K' \ fixSet K).Nonempty := by
    refine ⟨x0, mem_sdiff.mpr ⟨mem_fixSet.mpr (fun k hk' => hk'.2), hx0_not⟩⟩
  exact ⟨K', γ, inf_le_left, hK'_card, hγK, hγ_not, hcoset, hnorm1, hnorm2, hsq, hAne⟩

lemma card_eq_two_mul_invol_pairs {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (f : V → V)
    (hf_mem : ∀ z ∈ A, f z ∈ A)
    (hf_invol : ∀ z ∈ A, f (f z) = z)
    (hf_ne : ∀ z ∈ A, f z ≠ z) :
    A.card = 2 * (A.image (fun z => ({z, f z} : Finset V))).card := by
  classical
  let P := A.image (fun z => ({z, f z} : Finset V))
  have hbi : A = P.biUnion id := by
    ext x
    simp only [P, mem_biUnion, mem_image, id_eq]
    constructor
    · intro hx
      exact ⟨{x, f x}, ⟨x, hx, rfl⟩, by simp⟩
    · rintro ⟨Q, ⟨z, hz, rfl⟩, hxQ⟩
      simp only [mem_insert, mem_singleton] at hxQ
      rcases hxQ with rfl | rfl
      · exact hz
      · exact hf_mem z hz
  have hdisj : (P : Set (Finset V)).PairwiseDisjoint id := by
    intro Q1 hQ1 Q2 hQ2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    have hQ1' : Q1 ∈ A.image (fun z => ({z, f z} : Finset V)) := hQ1
    have hQ2' : Q2 ∈ A.image (fun z => ({z, f z} : Finset V)) := hQ2
    rcases mem_image.mp hQ1' with ⟨z1, hz1, rfl⟩
    rcases mem_image.mp hQ2' with ⟨z2, hz2, rfl⟩
    simp only [id_eq, mem_insert, mem_singleton] at hx1 hx2
    apply hne
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · rw [h]
    · subst h
      ext y; simp only [mem_insert, mem_singleton]
      rw [hf_invol z2 hz2]; tauto
    · subst h
      ext y; simp only [mem_insert, mem_singleton]
      rw [hf_invol z1 hz1]; tauto
    · have heq : z1 = z2 := by
        have := congrArg f h
        rwa [hf_invol z1 hz1, hf_invol z2 hz2] at this
      rw [heq]
  have hcard2 : ∀ Q ∈ P, Q.card = 2 := by
    intro Q hQ
    rcases mem_image.mp hQ with ⟨z, hz, rfl⟩
    exact Finset.card_pair (hf_ne z hz).symm
  calc A.card = (P.biUnion id).card := by rw [hbi]
    _ = ∑ Q ∈ P, Q.card := Finset.card_biUnion hdisj
    _ = ∑ _Q ∈ P, 2 := Finset.sum_congr rfl hcard2
    _ = 2 * P.card := by simp [mul_comm]

lemma outPair_image_iso {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {K' : Subgroup (G ≃g G)} (g : G ≃g G)
    (hgS : ∀ z, g z ∈ fixSet K' ↔ z ∈ fixSet K') (u : V) :
    (outPair G K' u).image g = outPair G K' (g u) := by
  ext y
  simp only [outPair, mem_image, mem_sdiff, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨x, ⟨hux, hxS⟩, rfl⟩
    exact ⟨g.map_rel_iff.mpr hux, fun h => hxS ((hgS x).mp h)⟩
  · rintro ⟨hguy, hyS⟩
    refine ⟨g.symm y, ⟨?_, ?_⟩, g.apply_symm_apply y⟩
    · have h1 := g.symm.map_rel_iff.mpr hguy
      rwa [g.symm_apply_apply] at h1
    · intro h
      apply hyS
      have := (hgS (g.symm y)).mpr h
      rwa [g.apply_symm_apply] at this

lemma compOf_eq_of_subset_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {S S' : Finset V} (hSS' : S ⊆ S') {x : V}
    (hdisj : Disjoint (compOf G S x) (S' \ S)) :
    compOf G S' x = compOf G S x := by
  ext y
  simp only [mem_compOf]
  constructor
  · rintro ⟨hxS', hyS', ⟨p⟩⟩
    have hxS : x ∉ S := fun h => hxS' (hSS' h)
    have hyS : y ∉ S := fun h => hyS' (hSS' h)
    refine ⟨hxS, hyS, ?_⟩
    have hlift : ∀ (a b : {z : V | z ∉ S'}) (q : (G.induce {z | z ∉ S'}).Walk a b),
        (G.induce {z | z ∉ S}).Reachable
          ⟨a.1, fun h => a.2 (hSS' h)⟩ ⟨b.1, fun h => b.2 (hSS' h)⟩ := by
      intro a b q
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v w huv q' ih =>
        have hadj : (G.induce {z | z ∉ S}).Adj
            ⟨u.1, fun h => u.2 (hSS' h)⟩ ⟨v.1, fun h => v.2 (hSS' h)⟩ := huv
        exact (SimpleGraph.Adj.reachable hadj).trans ih
    exact hlift _ _ p
  · rintro ⟨hxS, hyS, ⟨p⟩⟩
    have hmem_notS' : ∀ z, z ∈ compOf G S x → z ∉ S' := by
      intro z hz hzS'
      have hzS : z ∉ S := (mem_compOf.mp hz).2.1
      exact Finset.disjoint_left.mp hdisj hz (mem_sdiff.mpr ⟨hzS', hzS⟩)
    have hxS' : x ∉ S' := hmem_notS' x (self_mem_compOf hxS)
    have hyS' : y ∉ S' := hmem_notS' y (mem_compOf.mpr ⟨hxS, hyS, ⟨p⟩⟩)
    refine ⟨hxS', hyS', ?_⟩
    have hlift : ∀ (a b : {z : V | z ∉ S}) (q : (G.induce {z | z ∉ S}).Walk a b)
        (ha : a.1 ∈ compOf G S x),
        (G.induce {z | z ∉ S'}).Reachable
          ⟨a.1, hmem_notS' a.1 ha⟩
          ⟨b.1, hmem_notS' b.1 (mem_compOf.mpr ⟨hxS, b.2, (mem_compOf.mp ha).2.2.trans ⟨q⟩⟩)⟩ := by
      intro a b q
      induction q with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons u v w huv q' ih =>
        intro hu
        have hv : v.1 ∈ compOf G S x := mem_compOf_of_adj hu huv v.2
        have hadj : (G.induce {z | z ∉ S'}).Adj
            ⟨u.1, hmem_notS' u.1 hu⟩ ⟨v.1, hmem_notS' v.1 hv⟩ := huv
        exact (SimpleGraph.Adj.reachable hadj).trans (ih hv)
    exact hlift ⟨x, hxS⟩ ⟨y, hyS⟩ p (self_mem_compOf hxS)

lemma single_step_descent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    (hk3 : K3Free G) (hk23 : K23Free G)
    {v w : V} (K : Subgroup (G ≃g G)) (hK : K ≤ arcStab G v w)
    {k' : ℕ} (hk : Nat.card K = 2 ^ (k' + 1)) :
    ∃ K' : Subgroup (G ≃g G), K' ≤ K ∧ Nat.card K' = 2 ^ k' ∧
      (fixSet K).card + 2 * (slots G K).card + 4 + 4 * (compOrbs G K').card ≤
      (fixSet K').card + 2 * (slots G K').card + 4 * (compOrbs G K).card := by
  classical
  have hconn : G.Connected := threeEdgeConnected_connected G h3e
  rcases exists_index_two_step G hreg hconn hK hk with
    ⟨K', γ, hK'K, hk', hγK, hγ_not, hcoset, hnorm1, hnorm2, hsq, hAne⟩
  have hK'_le : K' ≤ arcStab G v w := le_trans hK'K hK
  let S := fixSet K
  let S' := fixSet K'
  let A := S' \ S
  have hSS' : S ⊆ S' := by
    intro z hz
    exact mem_fixSet.mpr (fun k hk' => (mem_fixSet.mp hz) k (hK'K hk'))
  have hγ_pres_S' : ∀ z, γ z ∈ S' ↔ z ∈ S' := by
    intro z
    simp only [S', mem_fixSet]
    constructor
    · intro h k hk1
      have h1 := h (γ * k * γ⁻¹) (hnorm1 k hk1)
      have h2 : (γ * k * γ⁻¹) (γ z) = γ (k z) := by
        change γ (k (γ.symm (γ z))) = γ (k z)
        rw [γ.symm_apply_apply]
      rw [h2] at h1
      exact γ.injective h1
    · intro h k hk1
      have h1 := h (γ⁻¹ * k * γ) (hnorm2 k hk1)
      have h2 : γ ((γ⁻¹ * k * γ) z) = k (γ z) := by
        change γ (γ.symm (k (γ z))) = k (γ z)
        rw [γ.apply_symm_apply]
      rw [← h2, h1]
  have hK_pres_S' : ∀ g ∈ K, ∀ z, g z ∈ S' ↔ z ∈ S' := by
    intro g hg z
    rcases hcoset g hg with hgK' | hcos
    · constructor
      · intro hgz
        have h1 : g⁻¹ (g z) = g z := (mem_fixSet.mp hgz) g⁻¹ (K'.inv_mem hgK')
        have h2 : g⁻¹ (g z) = z := g.symm_apply_apply z
        rwa [← h2, h1]
      · intro hz
        rwa [(mem_fixSet.mp hz) g hgK']
    · have hg_eq : g = γ * (γ⁻¹ * g) := by simp
      rw [hg_eq]
      change γ ((γ⁻¹ * g) z) ∈ S' ↔ z ∈ S'
      rw [hγ_pres_S']
      constructor
      · intro hgz
        have h1 : (γ⁻¹ * g)⁻¹ ((γ⁻¹ * g) z) = (γ⁻¹ * g) z :=
          (mem_fixSet.mp hgz) (γ⁻¹ * g)⁻¹ (K'.inv_mem hcos)
        have h2 : (γ⁻¹ * g)⁻¹ ((γ⁻¹ * g) z) = z := (γ⁻¹ * g).symm_apply_apply z
        rwa [← h2, h1]
      · intro hz
        rwa [(mem_fixSet.mp hz) (γ⁻¹ * g) hcos]
  have hK_pres_A : ∀ g ∈ K, ∀ z, g z ∈ A ↔ z ∈ A := by
    intro g hg z
    simp only [A, mem_sdiff]
    rw [hK_pres_S' g hg z, iso_mem_fixSet_iff hg z]
  have hγ_invol_S' : ∀ z ∈ S', γ (γ z) = z := by
    intro z hz
    exact (mem_fixSet.mp hz) (γ * γ) hsq
  have hγ_A_mem : ∀ z ∈ A, γ z ∈ A := fun z hz => (hK_pres_A γ hγK z).mpr hz
  have hγ_A_invol : ∀ z ∈ A, γ (γ z) = z := fun z hz => hγ_invol_S' z (mem_sdiff.mp hz).1
  have hγ_A_ne : ∀ z ∈ A, γ z ≠ z := by
    intro z hz hfix
    have hzS' : z ∈ S' := (mem_sdiff.mp hz).1
    have hznotS : z ∉ S := (mem_sdiff.mp hz).2
    apply hznotS
    rw [mem_fixSet]
    intro g hg
    rcases hcoset g hg with hgK' | hcos
    · exact (mem_fixSet.mp hzS') g hgK'
    · have hg_eq : g = γ * (γ⁻¹ * g) := by simp
      rw [hg_eq]
      change γ ((γ⁻¹ * g) z) = z
      rw [(mem_fixSet.mp hzS') (γ⁻¹ * g) hcos, hfix]
  have horb_A : ∀ z ∈ A, orb K z = {z, γ z} := by
    intro z hz
    have hzS' : z ∈ S' := (mem_sdiff.mp hz).1
    ext y
    simp only [mem_orb, mem_insert, mem_singleton]
    constructor
    · rintro ⟨g, hg, rfl⟩
      rcases hcoset g hg with hgK' | hcos
      · exact Or.inl ((mem_fixSet.mp hzS') g hgK')
      · right
        have hg_eq : g = γ * (γ⁻¹ * g) := by simp
        rw [hg_eq]
        change γ ((γ⁻¹ * g) z) = γ z
        rw [(mem_fixSet.mp hzS') (γ⁻¹ * g) hcos]
    · rintro (rfl | rfl)
      · exact ⟨1, K.one_mem, rfl⟩
      · exact ⟨γ, hγK, rfl⟩
  let pairsA : Finset (Finset V) := A.image (fun z => ({z, γ z} : Finset V))
  have hA_card : A.card = 2 * pairsA.card :=
    card_eq_two_mul_invol_pairs A γ hγ_A_mem hγ_A_invol hγ_A_ne
  have hS'_card : S'.card = S.card + 2 * pairsA.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hSS'
    change A.card + S.card = S'.card at h1
    omega
  -- Frontier & slots decomposition
  let B := frontier G K
  let B' := frontier G K'
  let B_surv := B ∩ B'
  let B_closed := B \ B'
  let B_new := B' \ B
  have hB'_inter_S : B' ∩ S = B_surv := by
    ext u
    simp only [B', B_surv, B, frontier, mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨_, hne'⟩, huS⟩
      have hsub : outPair G K' u ⊆ outPair G K u :=
        Finset.sdiff_subset_sdiff Subset.rfl hSS'
      have hne : (outPair G K u).card ≠ 0 := by
        have := Finset.card_le_card hsub
        omega
      exact ⟨⟨huS, hne⟩, ⟨hSS' huS, hne'⟩⟩
    · rintro ⟨⟨huS, _⟩, huB'⟩
      exact ⟨huB', huS⟩
  have hB_new_eq : B_new = B' ∩ A := by
    ext u
    simp only [B_new, A, mem_sdiff, mem_inter]
    constructor
    · rintro ⟨huB', huNotB⟩
      have huS' : u ∈ S' := (mem_filter.mp huB').1
      refine ⟨huB', huS', fun huS => huNotB ?_⟩
      have : u ∈ B' ∩ S := mem_inter.mpr ⟨huB', huS⟩
      rw [hB'_inter_S] at this
      exact (mem_inter.mp this).1
    · rintro ⟨huB', _, huNotS⟩
      exact ⟨huB', fun huB => huNotS (mem_filter.mp huB).1⟩
  have hB_new_γ : ∀ z ∈ B_new, γ z ∈ B_new := by
    intro z hz
    rw [hB_new_eq] at hz ⊢
    rcases mem_inter.mp hz with ⟨hzB', hzA⟩
    refine mem_inter.mpr ⟨?_, hγ_A_mem z hzA⟩
    refine mem_filter.mpr ⟨(mem_sdiff.mp (hγ_A_mem z hzA)).1, ?_⟩
    rw [← outPair_image_iso G γ hγ_pres_S' z, Finset.card_image_of_injective _ γ.injective]
    exact (mem_filter.mp hzB').2
  have hout_surv : ∀ u ∈ B_surv, outPair G K' u = outPair G K u := by
    intro u hu
    have huB : u ∈ B := (mem_inter.mp hu).1
    have huB' : u ∈ B' := (mem_inter.mp hu).2
    have hsub : outPair G K' u ⊆ outPair G K u :=
      Finset.sdiff_subset_sdiff Subset.rfl hSS'
    have hc1 : (outPair G K u).card = 2 := (mem_frontier_card_two G hreg hk huB).1
    have hc2 : (outPair G K' u).card = 2 := (mem_frontier_card_two G hreg hk' huB').1
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  let closedSlots := B_closed.image (outPair G K)
  let survSlots := B_surv.image (outPair G K)
  let newSlots := B_new.image (outPair G K')
  have hclosed_sub_pairsA : closedSlots ⊆ pairsA := by
    intro P hP
    rcases mem_image.mp hP with ⟨u, hu, rfl⟩
    have huB : u ∈ B := (mem_sdiff.mp hu).1
    have huNotB' : u ∉ B' := (mem_sdiff.mp hu).2
    have huS : u ∈ S := (mem_filter.mp huB).1
    have hout'_empty : outPair G K' u = ∅ := by
      by_contra hne
      apply huNotB'
      exact mem_filter.mpr ⟨hSS' huS, (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)).ne'⟩
    have hout_sub_A : outPair G K u ⊆ A := by
      intro z hz
      have hzN : z ∈ G.neighborFinset u := (mem_sdiff.mp hz).1
      have hzNotS : z ∉ S := (mem_sdiff.mp hz).2
      have hzS' : z ∈ S' := by
        by_contra hzNotS'
        have : z ∈ outPair G K' u := mem_sdiff.mpr ⟨hzN, hzNotS'⟩
        rw [hout'_empty] at this
        simp at this
      exact mem_sdiff.mpr ⟨hzS', hzNotS⟩
    have h2 := mem_frontier_card_two G hreg hk huB
    rcases Finset.card_pos.mp (by omega : 0 < (outPair G K u).card) with ⟨z, hz⟩
    have hzA : z ∈ A := hout_sub_A hz
    have hPeq : outPair G K u = {z, γ z} := by
      rw [← (h2.2 z hz).1, horb_A z hzA]
    rw [hPeq]
    exact mem_image.mpr ⟨z, hzA, rfl⟩
  let L0 := (pairsA \ closedSlots).card
  have hpairsA_split : pairsA.card = closedSlots.card + L0 := by
    have h := Finset.card_sdiff_add_card_eq_card hclosed_sub_pairsA
    change L0 + closedSlots.card = pairsA.card at h
    omega
  have hdisj_cs : Disjoint closedSlots survSlots := by
    rw [Finset.disjoint_left]
    intro P hPc hPs
    have hPA : P ∈ pairsA := hclosed_sub_pairsA hPc
    rcases mem_image.mp hPA with ⟨z, hzA, rfl⟩
    rcases mem_image.mp hPs with ⟨u, hu, hPeq⟩
    have h1 : z ∈ outPair G K' u := by
      rw [hout_surv u hu, hPeq]; simp
    exact (mem_sdiff.mp h1).2 (mem_sdiff.mp hzA).1
  have hslots_K : slots G K = closedSlots ∪ survSlots := by
    have hBsplit : B = B_closed ∪ B_surv := by
      ext u; simp only [B_closed, B_surv, mem_union, mem_sdiff, mem_inter]; tauto
    change B.image (outPair G K) = _
    rw [hBsplit, Finset.image_union]
  have hslots_K_card : (slots G K).card = closedSlots.card + survSlots.card := by
    rw [hslots_K, Finset.card_union_of_disjoint hdisj_cs]
  have hsurv_eq' : survSlots = B_surv.image (outPair G K') := by
    ext P
    simp only [survSlots, mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, hout_surv u hu⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, (hout_surv u hu).symm⟩
  have hdisj_sn : Disjoint survSlots newSlots := by
    rw [Finset.disjoint_left]
    intro P hPs hPn
    rcases mem_image.mp hPs with ⟨u, hu, hPu⟩
    rcases mem_image.mp hPn with ⟨z, hz, hPz⟩
    have huS : u ∈ S := (mem_filter.mp (mem_inter.mp hu).1).1
    have huB' : u ∈ B' := (mem_inter.mp hu).2
    have hPu' : outPair G K' u = P := (hout_surv u hu).trans hPu
    have hPslot' : P ∈ slots G K' := mem_image.mpr ⟨u, huB', hPu'⟩
    have hPγ : P.image γ = P := by
      rw [← hPu', outPair_image_iso G γ hγ_pres_S' u, (mem_fixSet.mp huS) γ hγK]
    have hzB' : z ∈ B' := (mem_sdiff.mp hz).1
    have hzA : z ∈ A := (mem_inter.mp (hB_new_eq ▸ hz)).2
    have hγzB' : γ z ∈ B' := (mem_sdiff.mp (hB_new_γ z hz)).1
    have hγz_out : outPair G K' (γ z) = P := by
      rw [← outPair_image_iso G γ hγ_pres_S' z, hPz, hPγ]
    have hsub3 : ({u, z, γ z} : Finset V) ⊆ slotFiber G K' P := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨huB', hPu'⟩
      · exact mem_filter.mpr ⟨hzB', hPz⟩
      · exact mem_filter.mpr ⟨hγzB', hγz_out⟩
    have huz : u ≠ z := fun h => (mem_sdiff.mp hzA).2 (h ▸ huS)
    have huγz : u ≠ γ z := fun h => (mem_sdiff.mp (hγ_A_mem z hzA)).2 (h ▸ huS)
    have hzγz : z ≠ γ z := (hγ_A_ne z hzA).symm
    have h3 : 3 ≤ (slotFiber G K' P).card := by
      calc 3 = ({u, z, γ z} : Finset V).card := by simp [huz, huγz, hzγz]
        _ ≤ (slotFiber G K' P).card := Finset.card_le_card hsub3
    have hle2 := card_slotFiber_le_two G hreg hk23 hk' hPslot'
    omega
  have hslots_K' : slots G K' = survSlots ∪ newSlots := by
    have hB'split : B' = B_surv ∪ B_new := by
      ext u; simp only [B_surv, B_new, mem_union, mem_sdiff, mem_inter]; tauto
    change B'.image (outPair G K') = _
    rw [hB'split, Finset.image_union, hsurv_eq']
  have hslots_K'_card : (slots G K').card = survSlots.card + newSlots.card := by
    rw [hslots_K', Finset.card_union_of_disjoint hdisj_sn]
  -- Self-bonded new slots and b_self <= L0
  let selfSlots := newSlots.filter (fun P => P.image γ = P)
  have hself_le_L0 : selfSlots.card ≤ L0 := by
    have hmaps : ∀ P ∈ selfSlots, slotFiber G K' P ∈ pairsA \ closedSlots := by
      intro P hP
      have hPn : P ∈ newSlots := (mem_filter.mp hP).1
      have hPγ : P.image γ = P := (mem_filter.mp hP).2
      rcases mem_image.mp hPn with ⟨z, hz, hPz⟩
      have hzB' : z ∈ B' := (mem_sdiff.mp hz).1
      have hzA : z ∈ A := (mem_inter.mp (hB_new_eq ▸ hz)).2
      have hγzB' : γ z ∈ B' := (mem_sdiff.mp (hB_new_γ z hz)).1
      have hγz_out : outPair G K' (γ z) = P := by
        rw [← outPair_image_iso G γ hγ_pres_S' z, hPz, hPγ]
      have hPslot' : P ∈ slots G K' := mem_image.mpr ⟨z, hzB', hPz⟩
      have hsub2 : ({z, γ z} : Finset V) ⊆ slotFiber G K' P := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_filter.mpr ⟨hzB', hPz⟩
        · exact mem_filter.mpr ⟨hγzB', hγz_out⟩
      have hle2 := card_slotFiber_le_two G hreg hk23 hk' hPslot'
      have hfib_eq : slotFiber G K' P = {z, γ z} := by
        refine (Finset.eq_of_subset_of_card_le hsub2 ?_).symm
        rw [Finset.card_pair (hγ_A_ne z hzA).symm]
        exact hle2
      rw [hfib_eq]
      refine mem_sdiff.mpr ⟨mem_image.mpr ⟨z, hzA, rfl⟩, ?_⟩
      intro hcl
      rcases mem_image.mp hcl with ⟨u, hu, hu_out⟩
      have huS : u ∈ S := (mem_filter.mp (mem_sdiff.mp hu).1).1
      have huz_adj : G.Adj u z := by
        have : z ∈ outPair G K u := by rw [hu_out]; simp
        exact (G.mem_neighborFinset u z).mp (mem_sdiff.mp this).1
      have huγz_adj : G.Adj u (γ z) := by
        have : γ z ∈ outPair G K u := by rw [hu_out]; simp
        exact (G.mem_neighborFinset u (γ z)).mp (mem_sdiff.mp this).1
      have hPcard2 : P.card = 2 := (slot_props G hreg hk' hPslot').1
      have huNotP : u ∉ P := fun huP =>
        (mem_compl.mp ((slot_props G hreg hk' hPslot').2.1 huP)) (hSS' huS)
      have hcard3 : (insert u P).card = 3 := by
        rw [Finset.card_insert_of_notMem huNotP, hPcard2]
      have hsub_z : insert u P ⊆ G.neighborFinset z := by
        intro y hy
        simp only [mem_insert] at hy
        rcases hy with hyu | hyP
        · rw [hyu]
          exact (G.mem_neighborFinset z u).mpr (G.adj_symm huz_adj)
        · rw [← hPz] at hyP
          exact (mem_sdiff.mp hyP).1
      have hsub_γz : insert u P ⊆ G.neighborFinset (γ z) := by
        intro y hy
        simp only [mem_insert] at hy
        rcases hy with hyu | hyP
        · rw [hyu]
          exact (G.mem_neighborFinset (γ z) u).mpr (G.adj_symm huγz_adj)
        · rw [← hγz_out] at hyP
          exact (mem_sdiff.mp hyP).1
      have hdz : (G.neighborFinset z).card = 3 := by rw [G.card_neighborFinset_eq_degree, hreg z]
      have hdγz : (G.neighborFinset (γ z)).card = 3 := by
        rw [G.card_neighborFinset_eq_degree, hreg (γ z)]
      have heqz : insert u P = G.neighborFinset z :=
        Finset.eq_of_subset_of_card_le hsub_z (by omega)
      have heqγz : insert u P = G.neighborFinset (γ z) :=
        Finset.eq_of_subset_of_card_le hsub_γz (by omega)
      exact hk23 z (γ z) (hγ_A_ne z hzA).symm (heqz.symm.trans heqγz)
    have hinj : Set.InjOn (slotFiber G K') (selfSlots : Set (Finset V)) := by
      intro P1 hP1 P2 hP2 heq
      have hP1n : P1 ∈ newSlots := (mem_filter.mp hP1).1
      rcases mem_image.mp hP1n with ⟨z, hz, hP1z⟩
      have hz_fib1 : z ∈ slotFiber G K' P1 := mem_filter.mpr ⟨(mem_sdiff.mp hz).1, hP1z⟩
      have hz_fib2 : z ∈ slotFiber G K' P2 := heq ▸ hz_fib1
      exact hP1z.symm.trans (mem_filter.mp hz_fib2).2
    calc selfSlots.card = (selfSlots.image (slotFiber G K')).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (pairsA \ closedSlots).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
  -- Component orbits O = compOrbs G K and O' = compOrbs G K'
  let O := compOrbs G K
  let O' := compOrbs G K'
  let O_untouched := O.filter (fun D => Disjoint (D.biUnion id) A)
  let O_hit := O.filter (fun D => ¬Disjoint (D.biUnion id) A)
  have hO_card : O.card = O_untouched.card + O_hit.card := by
    have hO_eq : O = O_untouched ∪ O_hit := by
      ext D; simp only [O_untouched, O_hit, mem_union, mem_filter]; tauto
    have hO_disj : Disjoint O_untouched O_hit := by
      rw [Finset.disjoint_left]
      intro D h1 h2
      exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    rw [hO_eq, Finset.card_union_of_disjoint hO_disj]
  have hO_hit_pos : 1 ≤ O_hit.card := by
    rcases hAne with ⟨a0, ha0⟩
    have ha0_notS : a0 ∉ S := (mem_sdiff.mp ha0).2
    have hD0 : compOrb G K a0 ∈ O := mem_image.mpr ⟨a0, mem_compl.mpr ha0_notS, rfl⟩
    have hnotdisj : ¬Disjoint ((compOrb G K a0).biUnion id) A := by
      rw [Finset.not_disjoint_iff]
      refine ⟨a0, ?_, ha0⟩
      exact mem_biUnion.mpr ⟨compOf G S a0, compOf_mem_compOrb ha0_notS, self_mem_compOf ha0_notS⟩
    exact Finset.card_pos.mpr ⟨compOrb G K a0, mem_filter.mpr ⟨hD0, hnotdisj⟩⟩
  have hO_untouched_sub : O_untouched ⊆ O' := by
    intro D hD
    have hDO : D ∈ O := (mem_filter.mp hD).1
    have hDdisj : Disjoint (D.biUnion id) A := (mem_filter.mp hD).2
    rcases mem_image.mp hDO with ⟨x0, hx0c, rfl⟩
    have hx0S : x0 ∉ S := mem_compl.mp hx0c
    have hcomp_eq : ∀ C ∈ compOrb G K x0, ∀ y ∈ C, compOf G S' y = compOf G S y := by
      intro C hC y hy
      have hCsub : C ⊆ (compOrb G K x0).biUnion id :=
        fun z hz => mem_biUnion.mpr ⟨C, hC, hz⟩
      have hCdisj : Disjoint C A := Disjoint.mono_left hCsub hDdisj
      rcases (mem_compOrb_iff hx0S).mp hC with ⟨g, hg, rfl⟩
      have heq_y : compOf G S y = compOf G S (g x0) := compOf_eq_of_mem hy
      exact compOf_eq_of_subset_disjoint G hSS' (heq_y.symm ▸ hCdisj)
    have hx0_in_C0 : x0 ∈ compOf G S x0 := self_mem_compOf hx0S
    have hC0_mem : compOf G S x0 ∈ compOrb G K x0 := compOf_mem_compOrb hx0S
    have hx0_notS' : x0 ∉ S' := by
      have h := hcomp_eq _ hC0_mem x0 hx0_in_C0
      have hx0_in' : x0 ∈ compOf G S' x0 := h.symm ▸ hx0_in_C0
      exact (mem_compOf.mp hx0_in').1
    have hγ_step : ∃ k0 ∈ K', compOf G S (γ x0) = compOf G S (k0 x0) := by
      let C0 := compOf G S x0
      have hC0_ne : C0.Nonempty := ⟨x0, hx0_in_C0⟩
      have hv_fix : v ∈ S := mem_fixSet.mpr (fun g hg => (hK hg).1)
      have hC0c_ne : C0ᶜ.Nonempty :=
        ⟨v, mem_compl.mpr (fun hvC => (mem_compl.mp (compOf_subset_compl G S x0 hvC)) hv_fix)⟩
      have hcutC0 : 3 ≤ cutSize G C0 := h3e.2 C0 hC0_ne hC0c_ne
      rcases Finset.card_pos.mp (by omega : 0 < cutSize G C0) with ⟨p, hp⟩
      have huS : p.2 ∈ S := cutEdges_compOf_snd_mem G S x0 hp
      simp only [cutEdges, mem_filter, mem_product, mem_compl] at hp
      have hyC0 : p.1 ∈ C0 := hp.1.1
      have hy_notS' : p.1 ∉ S' := by
        have h := hcomp_eq C0 hC0_mem p.1 hyC0
        have hy_in' : p.1 ∈ compOf G S' p.1 := h.symm ▸ self_mem_compOf (mem_compOf.mp hyC0).2.1
        exact (mem_compOf.mp hy_in').1
      have hy_out' : p.1 ∈ outPair G K' p.2 :=
        mem_sdiff.mpr ⟨(G.mem_neighborFinset p.2 p.1).mpr (G.adj_symm hp.2), hy_notS'⟩
      have huB' : p.2 ∈ frontier G K' :=
        mem_filter.mpr ⟨hSS' huS, (Finset.card_pos.mpr ⟨p.1, hy_out'⟩).ne'⟩
      have horb'_eq : orb K' p.1 = outPair G K' p.2 :=
        ((mem_frontier_card_two G hreg hk' huB').2 p.1 hy_out').1
      have hγy_out' : γ p.1 ∈ outPair G K' p.2 := by
        have h1 : G.Adj p.2 (γ p.1) := by
          rw [← (mem_fixSet.mp huS) γ hγK]
          exact γ.map_rel_iff.mpr (G.adj_symm hp.2)
        exact mem_sdiff.mpr ⟨(G.mem_neighborFinset p.2 (γ p.1)).mpr h1,
          fun h => hy_notS' ((hγ_pres_S' p.1).mp h)⟩
      have hγy_orb' : γ p.1 ∈ orb K' p.1 := horb'_eq.symm ▸ hγy_out'
      rcases mem_orb.mp hγy_orb' with ⟨k0, hk0, hk0y⟩
      refine ⟨k0, hk0, ?_⟩
      have hCy : compOf G S p.1 = compOf G S x0 := compOf_eq_of_mem hyC0
      calc compOf G S (γ x0)
          = (compOf G S x0).image γ := (compOf_image_mem_K G hγK x0).symm
        _ = (compOf G S p.1).image γ := by rw [hCy]
        _ = compOf G S (γ p.1) := compOf_image_mem_K G hγK p.1
        _ = compOf G S (k0 p.1) := by rw [hk0y]
        _ = (compOf G S p.1).image k0 := (compOf_image_mem_K G (hK'K hk0) p.1).symm
        _ = (compOf G S x0).image k0 := by rw [hCy]
        _ = compOf G S (k0 x0) := compOf_image_mem_K G (hK'K hk0) x0
    rcases hγ_step with ⟨k0, hk0, hk0_eq⟩
    have heq_orb : compOrb G K x0 = compOrb G K' x0 := by
      ext C
      rw [mem_compOrb_iff hx0S, mem_compOrb_iff hx0_notS']
      constructor
      · rintro ⟨g, hg, rfl⟩
        rcases hcoset g hg with hgK' | hcos
        · refine ⟨g, hgK', ?_⟩
          have hgxS : g x0 ∉ S := fun h => hx0S ((iso_mem_fixSet_iff hg x0).mp h)
          have hCmem : compOf G S (g x0) ∈ compOrb G K x0 :=
            (mem_compOrb_iff hx0S).mpr ⟨g, hg, rfl⟩
          exact (hcomp_eq _ hCmem (g x0) (self_mem_compOf hgxS)).symm
        · let k1 := γ⁻¹ * g
          let k2 := γ * k1 * γ⁻¹
          have hk2 : k2 ∈ K' := hnorm1 k1 hcos
          have hg_eq : g = k2 * γ := by
            simp only [k2, k1]
            group
          have hcomp_g : compOf G S (g x0) = compOf G S ((k2 * k0) x0) := by
            rw [hg_eq]
            calc compOf G S ((k2 * γ) x0)
                = (compOf G S (γ x0)).image k2 := (compOf_image_mem_K G (hK'K hk2) (γ x0)).symm
              _ = (compOf G S (k0 x0)).image k2 := by rw [hk0_eq]
              _ = compOf G S ((k2 * k0) x0) := compOf_image_mem_K G (hK'K hk2) (k0 x0)
          refine ⟨k2 * k0, K'.mul_mem hk2 hk0, ?_⟩
          rw [hcomp_g]
          have hkxS : (k2 * k0) x0 ∉ S :=
            fun h => hx0S ((iso_mem_fixSet_iff (hK'K (K'.mul_mem hk2 hk0)) x0).mp h)
          have hCmem : compOf G S ((k2 * k0) x0) ∈ compOrb G K x0 :=
            (mem_compOrb_iff hx0S).mpr ⟨k2 * k0, hK'K (K'.mul_mem hk2 hk0), rfl⟩
          exact (hcomp_eq _ hCmem _ (self_mem_compOf hkxS)).symm
      · rintro ⟨k, hk1, rfl⟩
        refine ⟨k, hK'K hk1, ?_⟩
        have hkxS : k x0 ∉ S := fun h => hx0S ((iso_mem_fixSet_iff (hK'K hk1) x0).mp h)
        have hCmem : compOf G S (k x0) ∈ compOrb G K x0 :=
          (mem_compOrb_iff hx0S).mpr ⟨k, hK'K hk1, rfl⟩
        exact hcomp_eq _ hCmem _ (self_mem_compOf hkxS)
    rw [heq_orb]
    exact mem_image.mpr ⟨x0, mem_compl.mpr hx0_notS', rfl⟩
  let O'_new := O' \ O_untouched
  have hO'_card : O'.card = O_untouched.card + O'_new.card := by
    have h := Finset.card_sdiff_add_card_eq_card hO_untouched_sub
    change O'_new.card + O_untouched.card = O'.card at h
    omega
  -- Action of γ on component orbits O'
  let actγ : Finset (Finset V) → Finset (Finset V) := fun D' => D'.image (fun C => C.image γ)
  have hactγ_compOrb : ∀ x, x ∉ S' → actγ (compOrb G K' x) = compOrb G K' (γ x) := by
    intro x hx
    have hγx : γ x ∉ S' := fun h => hx ((hγ_pres_S' x).mp h)
    ext C
    simp only [actγ, mem_image, mem_compOrb_iff hx, mem_compOrb_iff hγx]
    constructor
    · rintro ⟨C1, ⟨k, hk1, rfl⟩, rfl⟩
      refine ⟨γ * k * γ⁻¹, hnorm1 k hk1, ?_⟩
      rw [compOf_image_iso G γ hγ_pres_S']
      show compOf G S' (γ (k x)) = compOf G S' (γ (k (γ.symm (γ x))))
      rw [γ.symm_apply_apply]
    · rintro ⟨k', hk', rfl⟩
      refine ⟨compOf G S' ((γ⁻¹ * k' * γ) x), ⟨γ⁻¹ * k' * γ, hnorm2 k' hk', rfl⟩, ?_⟩
      rw [compOf_image_iso G γ hγ_pres_S']
      show compOf G S' (γ (γ.symm (k' (γ x)))) = compOf G S' (k' (γ x))
      rw [γ.apply_symm_apply]
  have hslotTo_γ : ∀ P ∈ slots G K',
      slotToCompOrb G K' (P.image γ) = actγ (slotToCompOrb G K' P) := by
    intro P hP
    rcases mem_image.mp hP with ⟨u, hu, rfl⟩
    have huB' : γ u ∈ B' := by
      refine mem_filter.mpr ⟨(hγ_pres_S' u).mpr (mem_filter.mp hu).1, ?_⟩
      rw [← outPair_image_iso G γ hγ_pres_S' u, Finset.card_image_of_injective _ γ.injective]
      exact (mem_filter.mp hu).2
    have hPγ_slot : (outPair G K' u).image γ ∈ slots G K' := by
      rw [outPair_image_iso G γ hγ_pres_S' u]
      exact mem_image.mpr ⟨γ u, huB', rfl⟩
    have hprops := slot_props G hreg hk' hP
    rcases Finset.card_pos.mp (by omega : 0 < (outPair G K' u).card) with ⟨y, hy⟩
    have hy_notS' : y ∉ S' := mem_compl.mp (hprops.2.1 hy)
    rw [slotToCompOrb_eq_compOrb G hreg hk' hP hy,
        slotToCompOrb_eq_compOrb G hreg hk' hPγ_slot (mem_image_of_mem γ hy),
        hactγ_compOrb y hy_notS']
  -- Map newSlots into O'_new
  have hnewSlots_maps : ∀ P ∈ newSlots, slotToCompOrb G K' P ∈ O'_new := by
    intro P hP
    rcases mem_image.mp hP with ⟨z, hz, rfl⟩
    have hzB' : z ∈ B' := (mem_sdiff.mp hz).1
    have hzA : z ∈ A := (mem_inter.mp (hB_new_eq ▸ hz)).2
    have hPslot' : outPair G K' z ∈ slots G K' := mem_image.mpr ⟨z, hzB', rfl⟩
    refine mem_sdiff.mpr ⟨slotToCompOrb_mem_compOrbs G hreg hk' hPslot', ?_⟩
    intro hunt
    have hprops := slot_props G hreg hk' hPslot'
    rcases Finset.card_pos.mp (by omega : 0 < (outPair G K' z).card) with ⟨y, hy⟩
    have hy_notS' : y ∉ S' := mem_compl.mp (hprops.2.1 hy)
    have hzy : G.Adj z y := (G.mem_neighborFinset z y).mp (mem_sdiff.mp hy).1
    rw [slotToCompOrb_eq_compOrb G hreg hk' hPslot' hy] at hunt
    have hDO : compOrb G K' y ∈ O := (mem_filter.mp hunt).1
    rcases mem_image.mp hDO with ⟨x1, hx1c, hxeq⟩
    have hx1S : x1 ∉ S := mem_compl.mp hx1c
    have hC'_mem : compOf G S' y ∈ compOrb G K x1 := hxeq ▸ compOf_mem_compOrb hy_notS'
    rcases (mem_compOrb_iff hx1S).mp hC'_mem with ⟨g, _, hC'eq⟩
    have hy_in : y ∈ compOf G S (g x1) := hC'eq ▸ self_mem_compOf hy_notS'
    have hz_in : z ∈ compOf G S (g x1) :=
      mem_compOf_of_adj hy_in (G.adj_symm hzy) (mem_sdiff.mp hzA).2
    have hz_in' : z ∈ compOf G S' y := hC'eq.symm ▸ hz_in
    exact (mem_compOf.mp hz_in').2.1 (mem_sdiff.mp hzA).1
  -- Main counting bound: 2 * O'_new.card <= newSlots.card + selfSlots.card
  have h2d_le : 2 * O'_new.card ≤ newSlots.card + selfSlots.card := by
    have hfib_new := Finset.card_eq_sum_card_fiberwise hnewSlots_maps
    have hself_maps : ∀ P ∈ selfSlots, slotToCompOrb G K' P ∈ O'_new :=
      fun P hP => hnewSlots_maps P (mem_filter.mp hP).1
    have hfib_self := Finset.card_eq_sum_card_fiberwise hself_maps
    rw [hfib_new, hfib_self, ← Finset.sum_add_distrib]
    calc 2 * O'_new.card
        = ∑ _D' ∈ O'_new, 2 := by simp [mul_comm]
      _ ≤ ∑ D' ∈ O'_new,
            ((newSlots.filter (fun P => slotToCompOrb G K' P = D')).card +
             (selfSlots.filter (fun P => slotToCompOrb G K' P = D')).card) := by
          refine Finset.sum_le_sum fun D' hD' => ?_
          have hD'O' : D' ∈ O' := (mem_sdiff.mp hD').1
          have hD'notU : D' ∉ O_untouched := (mem_sdiff.mp hD').2
          by_cases hfix : actγ D' = D'
          · -- Show F(D') is nonempty
            rcases mem_image.mp hD'O' with ⟨x0, hx0c, rfl⟩
            have hx0_notS' : x0 ∉ S' := mem_compl.mp hx0c
            have hx0_notS : x0 ∉ S := fun h => hx0_notS' (hSS' h)
            have hnotdisj : ¬Disjoint ((compOrb G K x0).biUnion id) A := by
              intro hdisj
              have hD_unt : compOrb G K x0 ∈ O_untouched :=
                mem_filter.mpr ⟨mem_image.mpr ⟨x0, mem_compl.mpr hx0_notS, rfl⟩, hdisj⟩
              have hC0_disj : Disjoint (compOf G S x0) A :=
                Disjoint.mono_left
                  (fun z hz => mem_biUnion.mpr ⟨compOf G S x0, compOf_mem_compOrb hx0_notS, hz⟩)
                  hdisj
              have hC0_eq : compOf G S' x0 = compOf G S x0 :=
                compOf_eq_of_subset_disjoint G hSS' hC0_disj
              have hD_in_O' : compOrb G K x0 ∈ O' := hO_untouched_sub hD_unt
              rcases mem_image.mp hD_in_O' with ⟨x1, hx1c, hx1eq⟩
              have hx1_notS' : x1 ∉ S' := mem_compl.mp hx1c
              have hmem1 : compOf G S' x0 ∈ compOrb G K' x1 :=
                hx1eq ▸ (hC0_eq.symm ▸ compOf_mem_compOrb hx0_notS)
              have heq_orb : compOrb G K' x0 = compOrb G K' x1 :=
                compOrb_eq_of_mem_compOrb hx1_notS' hmem1 (self_mem_compOf hx0_notS')
              exact hD'notU (heq_orb.symm ▸ hx1eq.symm ▸ hD_unt)
            rw [Finset.not_disjoint_iff] at hnotdisj
            rcases hnotdisj with ⟨w1, hw1_bi, hw1A⟩
            rcases mem_biUnion.mp hw1_bi with ⟨C1, hC1, hw1C1⟩
            rcases (mem_compOrb_iff hx0_notS).mp hC1 with ⟨g, hg, rfl⟩
            have hw0_in : (g⁻¹ : G ≃g G) w1 ∈ compOf G S x0 := by
              have h1 : (g⁻¹ : G ≃g G) w1 ∈ (compOf G S (g x0)).image (g⁻¹ : G ≃g G) :=
                mem_image_of_mem (g⁻¹ : G ≃g G) hw1C1
              rw [compOf_image_mem_K G (K.inv_mem hg) (g x0)] at h1
              have h2 : (g⁻¹ : G ≃g G) (g x0) = x0 := g.symm_apply_apply x0
              rwa [h2] at h1
            have hw0A : (g⁻¹ : G ≃g G) w1 ∈ A := (hK_pres_A g⁻¹ (K.inv_mem hg) w1).mpr hw1A
            rcases (mem_compOf.mp hw0_in).2.2 with ⟨p⟩
            have hwalk_edge : ∀ (a b : {z : V | z ∉ S}) (q : (G.induce {z | z ∉ S}).Walk a b),
                a.1 ∈ compOf G S' x0 → b.1 ∉ compOf G S' x0 →
                ∃ y ∈ compOf G S' x0, ∃ z ∈ A, G.Adj y z := by
              intro a b q
              induction q with
              | nil => intro ha hb; exact absurd ha hb
              | @cons u1 u2 b1 hu12 q' ih =>
                intro hu1 hb1
                by_cases hu2 : u2.1 ∈ compOf G S' x0
                · exact ih hu2 hb1
                · have hu2S' : u2.1 ∈ S' := by
                    by_contra hu2notS'
                    exact hu2 (mem_compOf_of_adj hu1 hu12 hu2notS')
                  exact ⟨u1.1, hu1, u2.1, mem_sdiff.mpr ⟨hu2S', u2.2⟩, hu12⟩
            have hw0_notC' : g⁻¹ w1 ∉ compOf G S' x0 := fun h =>
              (mem_compOf.mp h).2.1 (mem_sdiff.mp hw0A).1
            rcases hwalk_edge ⟨x0, hx0_notS⟩ ⟨g⁻¹ w1, (mem_sdiff.mp hw0A).2⟩ p
              (self_mem_compOf hx0_notS') hw0_notC' with ⟨y, hyC', z, hzA, hyz⟩
            have hy_notS' : y ∉ S' := (mem_compOf.mp hyC').2.1
            have hy_out' : y ∈ outPair G K' z :=
              mem_sdiff.mpr ⟨(G.mem_neighborFinset z y).mpr (G.adj_symm hyz), hy_notS'⟩
            have hzB' : z ∈ B' :=
              mem_filter.mpr ⟨(mem_sdiff.mp hzA).1, (Finset.card_pos.mpr ⟨y, hy_out'⟩).ne'⟩
            have hz_new : z ∈ B_new := hB_new_eq.symm ▸ mem_inter.mpr ⟨hzB', hzA⟩
            let P0 := outPair G K' z
            have hP0_new : P0 ∈ newSlots := mem_image.mpr ⟨z, hz_new, rfl⟩
            have hP0_slot' : P0 ∈ slots G K' := mem_image.mpr ⟨z, hzB', rfl⟩
            have hP0_to : slotToCompOrb G K' P0 = compOrb G K' x0 := by
              rw [slotToCompOrb_eq_compOrb G hreg hk' hP0_slot' hy_out']
              exact compOrb_eq_of_mem_compOf hyC'
            have hP0_F : P0 ∈ newSlots.filter (fun P => slotToCompOrb G K' P = compOrb G K' x0) :=
              mem_filter.mpr ⟨hP0_new, hP0_to⟩
            by_cases hP0_self : P0.image γ = P0
            · have h1 : 1 ≤ (newSlots.filter (fun P => slotToCompOrb G K' P = compOrb G K' x0)).card :=
                Finset.card_pos.mpr ⟨P0, hP0_F⟩
              have h2 : 1 ≤ (selfSlots.filter (fun P => slotToCompOrb G K' P = compOrb G K' x0)).card :=
                Finset.card_pos.mpr ⟨P0, mem_filter.mpr ⟨mem_filter.mpr ⟨hP0_new, hP0_self⟩, hP0_to⟩⟩
              omega
            · have hP0γ_new : P0.image γ ∈ newSlots := by
                have h1 : P0.image γ = outPair G K' (γ z) := outPair_image_iso G γ hγ_pres_S' z
                rw [h1]
                exact mem_image.mpr ⟨γ z, hB_new_γ z hz_new, rfl⟩
              have hP0γ_to : slotToCompOrb G K' (P0.image γ) = compOrb G K' x0 := by
                rw [hslotTo_γ P0 hP0_slot', hP0_to, hfix]
              have hP0γ_F : P0.image γ ∈ newSlots.filter (fun P => slotToCompOrb G K' P = compOrb G K' x0) :=
                mem_filter.mpr ⟨hP0γ_new, hP0γ_to⟩
              have hpair_sub : ({P0, P0.image γ} : Finset (Finset V)) ⊆
                  newSlots.filter (fun P => slotToCompOrb G K' P = compOrb G K' x0) := by
                intro Q hQ
                simp only [mem_insert, mem_singleton] at hQ
                rcases hQ with rfl | rfl
                · exact hP0_F
                · exact hP0γ_F
              have h2 : 2 ≤ (newSlots.filter (fun P => slotToCompOrb G K' P = compOrb G K' x0)).card := by
                calc 2 = ({P0, P0.image γ} : Finset (Finset V)).card :=
                      (Finset.card_pair (Ne.symm hP0_self)).symm
                  _ ≤ _ := Finset.card_le_card hpair_sub
              omega
          · -- Case actγ D' ≠ D': every slot of K' touching D' lies in newSlots
            have hge2 := card_slots_touching_compOrb_ge_two G hreg h3e hk3 hk23 K' hK'_le hk' hD'O'
            have hsub_new : (slots G K').filter (fun P => slotToCompOrb G K' P = D') ⊆
                newSlots.filter (fun P => slotToCompOrb G K' P = D') := by
              intro P hP
              have hPslot' : P ∈ slots G K' := (mem_filter.mp hP).1
              have hPto : slotToCompOrb G K' P = D' := (mem_filter.mp hP).2
              refine mem_filter.mpr ⟨?_, hPto⟩
              rw [hslots_K'] at hPslot'
              rcases mem_union.mp hPslot' with hPsurv | hPnew
              · exfalso
                rcases mem_image.mp hPsurv with ⟨u, hu, hPu⟩
                have huS : u ∈ S := (mem_filter.mp (mem_inter.mp hu).1).1
                have hPu' : outPair G K' u = P := (hout_surv u hu).trans hPu
                have hPγ : P.image γ = P := by
                  rw [← hPu', outPair_image_iso G γ hγ_pres_S' u, (mem_fixSet.mp huS) γ hγK]
                have h1 := hslotTo_γ P (hslots_K'.symm ▸ mem_union_left _ hPsurv)
                rw [hPγ, hPto] at h1
                exact hfix h1.symm
              · exact hPnew
            have h2 : 2 ≤ (newSlots.filter (fun P => slotToCompOrb G K' P = D')).card :=
              le_trans hge2 (Finset.card_le_card hsub_new)
            omega
  refine ⟨K', hK'K, hk', ?_⟩
  change S.card + 2 * (slots G K).card + 4 + 4 * O'.card ≤
    S'.card + 2 * (slots G K').card + 4 * O.card
  omega

/-! Section 5: Inductive invariant and arcStab_bound -/

lemma invariant_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    (hk3 : K3Free G) (hk23 : K23Free G)
    {v w : V} (k : ℕ) (K : Subgroup (G ≃g G)) (hK : K ≤ arcStab G v w)
    (hk : Nat.card K = 2 ^ k) :
    4 * k + (fixSet K).card + 2 * (slots G K).card ≤
      Fintype.card V + 4 * (compOrbs G K).card := by
  induction k generalizing K with
  | zero =>
    have hK_bot : K = ⊥ := by
      have hcard1 : Nat.card K = 1 := by simpa using hk
      have : Finite (G ≃g G) :=
        Finite.of_injective (fun g : G ≃g G => (g : V → V)) (fun _ _ h => RelIso.ext (congrFun h))
      have : Subsingleton K := (Nat.card_eq_one_iff_unique.mp hcard1).1
      ext g
      simp only [Subgroup.mem_bot]
      constructor
      · intro hg
        have h := Subsingleton.elim (⟨g, hg⟩ : K) (⟨1, K.one_mem⟩ : K)
        exact congrArg Subtype.val h
      · rintro rfl; exact K.one_mem
    have hS_univ : fixSet K = Finset.univ := by
      ext x
      simp only [mem_fixSet, mem_univ, iff_true]
      intro g hg
      rw [hK_bot] at hg
      rw [Subgroup.mem_bot.mp hg]
      rfl
    have hfr_empty : frontier G K = ∅ := by
      ext u
      simp [frontier, outPair, hS_univ]
    have hslots_empty : slots G K = ∅ := by simp [slots, hfr_empty]
    rw [hS_univ, hslots_empty]
    simp
  | succ k' ih =>
    rcases single_step_descent G hreg h3e hk3 hk23 K hK hk with
      ⟨K', hK'K, hk', hstep⟩
    have hIH := ih K' (le_trans hK'K hK) hk'
    omega

theorem arcStab_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    (hk3 : K3Free G) (hk23 : K23Free G)
    {v w : V} (hvw : G.Adj v w) (H : Subgroup (G ≃g G)) (hH : H ≤ arcStab G v w) :
    ∃ k : ℕ, Nat.card H = 2 ^ k ∧ 4 * k + (fixSet H).card ≤ Fintype.card V := by
  have hconn : G.Connected := threeEdgeConnected_connected G h3e
  rcases arcStab_two_group_and_bfs G hreg hconn hvw H hH with ⟨k, hk, _⟩
  have hinv := invariant_bound G hreg h3e hk3 hk23 k H hH hk
  have hslots := two_mul_cstar_le_slots G hreg h3e hk3 hk23 H hH hk
  exact ⟨k, hk, by omega⟩

/-! Section 6: Girth >= 7 strict bound (6-cycle obstruction) -/

lemma girthGe_imp_k3Free {V : Type*} (G : SimpleGraph V) {g : ℕ} (hg : 4 ≤ g)
    (hgg : GirthGe G g) : K3Free G := by
  intro a b c ⟨hab, hbc, hca⟩
  apply hgg 3 (by omega)
  refine ⟨by omega, ![a, b, c], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact absurd hij (G.ne_of_adj hab)
    · exact absurd hij (G.ne_of_adj hca).symm
    · exact absurd hij (G.ne_of_adj hab).symm
    · exact absurd hij (G.ne_of_adj hbc)
    · exact absurd hij (G.ne_of_adj hca)
    · exact absurd hij (G.ne_of_adj hbc).symm
  · intro i
    fin_cases i
    · simpa using hab
    · simpa using hbc
    · simpa using hca

lemma girthGe_imp_no_c4 {V : Type*} (G : SimpleGraph V) {g : ℕ} (hg : 5 ≤ g)
    (hgg : GirthGe G g) {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  apply hgg 4 (by omega)
  refine ⟨by omega, ![a, b, c, d], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact absurd hij (G.ne_of_adj hab)
    · exact absurd hij hac
    · exact absurd hij (G.ne_of_adj hda).symm
    · exact absurd hij (G.ne_of_adj hab).symm
    · exact absurd hij (G.ne_of_adj hbc)
    · exact absurd hij hbd
    · exact absurd hij hac.symm
    · exact absurd hij (G.ne_of_adj hbc).symm
    · exact absurd hij (G.ne_of_adj hcd)
    · exact absurd hij (G.ne_of_adj hda)
    · exact absurd hij hbd.symm
    · exact absurd hij (G.ne_of_adj hcd).symm
  · intro i
    fin_cases i
    · simpa using hab
    · simpa using hbc
    · simpa using hcd
    · simpa using hda

lemma girthGe_imp_k23Free {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {g : ℕ} (hg : 5 ≤ g)
    (hgg : GirthGe G g) : K23Free G := by
  intro x y hxy hN
  have hdeg : (G.neighborFinset x).card = 3 := by rw [G.card_neighborFinset_eq_degree, hreg x]
  rcases Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset x).card) with ⟨a, ha, b, hb, hab⟩
  have hxa : G.Adj x a := (G.mem_neighborFinset x a).mp ha
  have hxb : G.Adj x b := (G.mem_neighborFinset x b).mp hb
  have hya : G.Adj y a := (G.mem_neighborFinset y a).mp (hN ▸ ha)
  have hyb : G.Adj y b := (G.mem_neighborFinset y b).mp (hN ▸ hb)
  exact girthGe_imp_no_c4 G hg hgg hxa (G.adj_symm hya) hyb (G.adj_symm hxb) hxy hab

lemma girth7_base_case {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    (hg7 : GirthGe G 7)
    {v w : V} (K : Subgroup (G ≃g G)) (hK : K ≤ arcStab G v w)
    (hk : Nat.card K = 2 ^ 1) :
    4 + (fixSet K).card + 2 * (slots G K).card + 2 ≤
      Fintype.card V + 4 * (compOrbs G K).card := by
  classical
  have hconn : G.Connected := threeEdgeConnected_connected G h3e
  have hk3 : K3Free G := girthGe_imp_k3Free G (by omega) hg7
  rcases exists_index_two_step G hreg hconn hK hk with
    ⟨K', γ, hK'K, hk', hγK, hγ_not, hcoset, _, _, hsq, hAne⟩
  have hK'_bot : K' = ⊥ := by
    have hcard1 : Nat.card K' = 1 := by simpa using hk'
    have : Finite (G ≃g G) :=
      Finite.of_injective (fun g : G ≃g G => (g : V → V)) (fun _ _ h => RelIso.ext (congrFun h))
    have : Subsingleton K' := (Nat.card_eq_one_iff_unique.mp hcard1).1
    ext g
    simp only [Subgroup.mem_bot]
    constructor
    · intro hg
      exact congrArg Subtype.val (Subsingleton.elim (⟨g, hg⟩ : K') (⟨1, K'.one_mem⟩ : K'))
    · rintro rfl; exact K'.one_mem
  have hS'_univ : fixSet K' = Finset.univ := by
    ext x
    simp only [mem_fixSet, mem_univ, iff_true]
    intro g hg
    rw [hK'_bot] at hg
    rw [Subgroup.mem_bot.mp hg]
    rfl
  have hγsq : γ * γ = 1 := Subgroup.mem_bot.mp (hK'_bot ▸ hsq)
  have hγ_invol : ∀ z : V, γ (γ z) = z := by
    intro z
    change (γ * γ) z = z
    rw [hγsq]
    rfl
  let S := fixSet K
  let A := Sᶜ
  have hA_eq : A = fixSet K' \ S := by
    rw [hS'_univ]; ext z; simp [A]
  have hγ_A_mem : ∀ z ∈ A, γ z ∈ A := by
    intro z hz
    simp only [A, mem_compl] at hz ⊢
    intro h
    exact hz ((iso_mem_fixSet_iff hγK z).mp h)
  have hγ_A_ne : ∀ z ∈ A, γ z ≠ z := by
    intro z hz hfix
    apply (mem_compl.mp hz)
    rw [mem_fixSet]
    intro g hg
    rcases hcoset g hg with hgK' | hcos
    · rw [hK'_bot] at hgK'
      rw [Subgroup.mem_bot.mp hgK']; rfl
    · rw [hK'_bot] at hcos
      have heq : g = γ := by
        have h1 : γ⁻¹ * g = 1 := Subgroup.mem_bot.mp hcos
        calc g = γ * (γ⁻¹ * g) := by simp
          _ = γ * 1 := by rw [h1]
          _ = γ := mul_one γ
      rw [heq, hfix]
  have horb_A : ∀ z ∈ A, orb K z = {z, γ z} := by
    intro z _
    ext y
    simp only [mem_orb, mem_insert, mem_singleton]
    constructor
    · rintro ⟨g, hg, rfl⟩
      rcases hcoset g hg with hgK' | hcos
      · rw [hK'_bot] at hgK'; rw [Subgroup.mem_bot.mp hgK']; exact Or.inl rfl
      · rw [hK'_bot] at hcos
        have heq : g = γ := by
          have h1 : γ⁻¹ * g = 1 := Subgroup.mem_bot.mp hcos
          calc g = γ * (γ⁻¹ * g) := by simp
            _ = γ * 1 := by rw [h1]
            _ = γ := mul_one γ
        rw [heq]; exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨1, K.one_mem, rfl⟩
      · exact ⟨γ, hγK, rfl⟩
  let pairsA : Finset (Finset V) := A.image (fun z => ({z, γ z} : Finset V))
  have hA_card : A.card = 2 * pairsA.card :=
    card_eq_two_mul_invol_pairs A γ hγ_A_mem (fun z _ => hγ_invol z) hγ_A_ne
  have hn_eq : Fintype.card V = S.card + 2 * pairsA.card := by
    have h1 := Finset.card_add_card_compl S
    change S.card + A.card = Fintype.card V at h1
    omega
  have hslots_sub : slots G K ⊆ pairsA := by
    intro P hP
    have hprops := slot_props G hreg hk hP
    rcases Finset.card_pos.mp (by omega : 0 < P.card) with ⟨z, hz⟩
    have hzA : z ∈ A := hprops.2.1 hz
    have hPeq : P = {z, γ z} := (hprops.2.2 z hz).symm.trans (horb_A z hzA)
    rw [hPeq]
    exact mem_image.mpr ⟨z, hzA, rfl⟩
  let L0 := (pairsA \ slots G K).card
  have hpairsA_split : pairsA.card = (slots G K).card + L0 := by
    have h := Finset.card_sdiff_add_card_eq_card hslots_sub
    change L0 + (slots G K).card = pairsA.card at h
    omega
  have hAne' : A.Nonempty := hA_eq.symm ▸ hAne
  have hcstar_pos : 1 ≤ (compOrbs G K).card := by
    rcases hAne' with ⟨a0, ha0⟩
    exact Finset.card_pos.mpr ⟨compOrb G K a0, mem_image.mpr ⟨a0, ha0, rfl⟩⟩
  by_cases hL0 : 1 ≤ L0
  · change 4 + S.card + 2 * (slots G K).card + 2 ≤ Fintype.card V + 4 * (compOrbs G K).card
    omega
  · exfalso
    have hL0_zero : L0 = 0 := by omega
    have hslots_eq : slots G K = pairsA := by
      have hsdiff_empty : pairsA \ slots G K = ∅ := Finset.card_eq_zero.mp hL0_zero
      exact Finset.Subset.antisymm hslots_sub (Finset.sdiff_eq_empty_iff_subset.mp hsdiff_empty)
    -- Every x in A has a unique neighbor in S, and two neighbors in A
    have huniq_S : ∀ x ∈ A, ∃ u ∈ S, G.Adj u x ∧ G.Adj u (γ x) ∧
        outPair G K u = {x, γ x} ∧ ∀ u' ∈ S, G.Adj u' x → u' = u := by
      intro x hxA
      have hpair_slot : ({x, γ x} : Finset V) ∈ slots G K :=
        hslots_eq.symm ▸ mem_image.mpr ⟨x, hxA, rfl⟩
      rcases mem_image.mp hpair_slot with ⟨u, hu, hu_out⟩
      have huS : u ∈ S := (mem_filter.mp hu).1
      have hux : G.Adj u x := by
        have : x ∈ outPair G K u := by rw [hu_out]; simp
        exact (G.mem_neighborFinset u x).mp (mem_sdiff.mp this).1
      have huγx : G.Adj u (γ x) := by
        have : γ x ∈ outPair G K u := by rw [hu_out]; simp
        exact (G.mem_neighborFinset u (γ x)).mp (mem_sdiff.mp this).1
      refine ⟨u, huS, hux, huγx, hu_out, ?_⟩
      intro u' hu'S hu'x
      by_contra hne
      have hu'γx : G.Adj u' (γ x) := by
        rw [← (mem_fixSet.mp hu'S) γ hγK]
        exact γ.map_rel_iff.mpr hu'x
      exact girthGe_imp_no_c4 G (by omega) hg7 hux (G.adj_symm hu'x) hu'γx (G.adj_symm huγx)
        (Ne.symm hne) (hγ_A_ne x hxA).symm
    rcases hAne' with ⟨x, hxA⟩
    rcases huniq_S x hxA with ⟨ux, huxS, hux_x, hux_γx, hux_out, hux_uniq⟩
    have hnot_xγx : ¬G.Adj x (γ x) := fun h => hk3 ux x (γ x) ⟨hux_x, h, G.adj_symm hux_γx⟩
    have hx_inter_sub : G.neighborFinset x ∩ S ⊆ {ux} := by
      intro z hz
      simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_singleton] at hz ⊢
      exact hux_uniq z hz.2 (G.adj_symm hz.1)
    have hx_inter_le : (G.neighborFinset x ∩ S).card ≤ 1 := by
      calc (G.neighborFinset x ∩ S).card ≤ ({ux} : Finset V).card := Finset.card_le_card hx_inter_sub
        _ = 1 := by simp
    have hx_deg : (G.neighborFinset x).card = 3 := by rw [G.card_neighborFinset_eq_degree, hreg x]
    have hx_sdiff_pos : 0 < (G.neighborFinset x \ S).card := by
      have := Finset.card_inter_add_card_sdiff (G.neighborFinset x) S
      omega
    rcases Finset.card_pos.mp hx_sdiff_pos with ⟨y, hy_sdiff⟩
    have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp (mem_sdiff.mp hy_sdiff).1
    have hyA : y ∈ A := mem_compl.mpr (mem_sdiff.mp hy_sdiff).2
    rcases huniq_S y hyA with ⟨uy, huyS, huy_y, huy_γy, huy_out, _⟩
    -- Check pairwise distinctness of [ux, x, y, uy, γ y, γ x]
    have hne_xy : x ≠ y := G.ne_of_adj hxy
    have hne_xγx : x ≠ γ x := (hγ_A_ne x hxA).symm
    have hne_yγy : y ≠ γ y := (hγ_A_ne y hyA).symm
    have hne_yγx : y ≠ γ x := fun h => hnot_xγx (h ▸ hxy)
    have hne_xγy : x ≠ γ y := fun h => hne_yγx (by rw [h, hγ_invol])
    have hne_uxuy : ux ≠ uy := by
      intro heq
      have h1 : y ∈ ({x, γ x} : Finset V) := by
        rw [← hux_out, heq, huy_out]; simp
      simp only [mem_insert, mem_singleton] at h1
      rcases h1 with rfl | h2
      · exact hne_xy rfl
      · exact hne_yγx h2
    have hdisj_SA : ∀ a ∈ S, ∀ b ∈ A, a ≠ b := fun a ha b hb heq => (mem_compl.mp hb) (heq ▸ ha)
    have hγxA : γ x ∈ A := hγ_A_mem x hxA
    have hγyA : γ y ∈ A := hγ_A_mem y hyA
    have hγyγx : G.Adj (γ y) (γ x) := γ.map_rel_iff.mpr (G.adj_symm hxy)
    apply hg7 6 (by omega)
    refine ⟨by omega, ![ux, x, y, uy, γ y, γ x], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact absurd hij (hdisj_SA ux huxS x hxA)
      · exact absurd hij (hdisj_SA ux huxS y hyA)
      · exact absurd hij hne_uxuy
      · exact absurd hij (hdisj_SA ux huxS (γ y) hγyA)
      · exact absurd hij (hdisj_SA ux huxS (γ x) hγxA)
      · exact absurd hij (hdisj_SA ux huxS x hxA).symm
      · exact absurd hij hne_xy
      · exact absurd hij (hdisj_SA uy huyS x hxA).symm
      · exact absurd hij hne_xγy
      · exact absurd hij hne_xγx
      · exact absurd hij (hdisj_SA ux huxS y hyA).symm
      · exact absurd hij hne_xy.symm
      · exact absurd hij (hdisj_SA uy huyS y hyA).symm
      · exact absurd hij hne_yγy
      · exact absurd hij hne_yγx
      · exact absurd hij hne_uxuy.symm
      · exact absurd hij (hdisj_SA uy huyS x hxA)
      · exact absurd hij (hdisj_SA uy huyS y hyA)
      · exact absurd hij (hdisj_SA uy huyS (γ y) hγyA)
      · exact absurd hij (hdisj_SA uy huyS (γ x) hγxA)
      · exact absurd hij (hdisj_SA ux huxS (γ y) hγyA).symm
      · exact absurd hij hne_xγy.symm
      · exact absurd hij hne_yγy.symm
      · exact absurd hij (hdisj_SA uy huyS (γ y) hγyA).symm
      · exact absurd hij hne_xy.symm
      · exact absurd hij (hdisj_SA ux huxS (γ x) hγxA).symm
      · exact absurd hij hne_xγx.symm
      · exact absurd hij hne_yγx.symm
      · exact absurd hij (hdisj_SA uy huyS (γ x) hγxA).symm
      · exact absurd hij hne_xy
    · intro i
      fin_cases i
      · simpa using hux_x
      · simpa using hxy
      · simpa using G.adj_symm huy_y
      · simpa using huy_γy
      · simpa using hγyγx
      · simpa using G.adj_symm hux_γx

lemma invariant_girth7 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    (hg7 : GirthGe G 7)
    {v w : V} (m : ℕ) (K : Subgroup (G ≃g G)) (hK : K ≤ arcStab G v w)
    (hk : Nat.card K = 2 ^ (m + 1)) :
    4 * (m + 1) + (fixSet K).card + 2 * (slots G K).card + 2 ≤
      Fintype.card V + 4 * (compOrbs G K).card := by
  have hk3 : K3Free G := girthGe_imp_k3Free G (by omega) hg7
  have hk23 : K23Free G := girthGe_imp_k23Free G hreg (by omega) hg7
  induction m generalizing K with
  | zero =>
    simpa using girth7_base_case G hreg h3e hg7 K hK hk
  | succ m' ih =>
    rcases single_step_descent G hreg h3e hk3 hk23 K hK hk with
      ⟨K', hK'K, hk', hstep⟩
    have hIH := ih K' (le_trans hK'K hK) hk'
    omega

theorem arcStab_girth7_strict {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    (hg7 : GirthGe G 7)
    {v w : V} (hvw : G.Adj v w) (H : Subgroup (G ≃g G)) (hH : H ≤ arcStab G v w)
    {k : ℕ} (hk : Nat.card H = 2 ^ k) (hk1 : 1 ≤ k) :
    4 * k + 4 ≤ Fintype.card V := by
  have hk3 : K3Free G := girthGe_imp_k3Free G (by omega) hg7
  have hk23 : K23Free G := girthGe_imp_k23Free G hreg (by omega) hg7
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hinv := invariant_girth7 G hreg h3e hg7 m H hH hk
  have hslots := two_mul_cstar_le_slots G hreg h3e hk3 hk23 H hH hk
  have hvw_ne : v ≠ w := G.ne_of_adj hvw
  have hv_fix : v ∈ fixSet H := mem_fixSet.mpr (fun g hg => (hH hg).1)
  have hw_fix : w ∈ fixSet H := mem_fixSet.mpr (fun g hg => (hH hg).2)
  have h2 : 2 ≤ (fixSet H).card := by
    calc 2 = ({v, w} : Finset V).card := by simp [hvw_ne]
      _ ≤ (fixSet H).card := Finset.card_le_card (by
          intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
  omega

end MO136929


namespace MO136929

open SimpleGraph Finset

-- Section 1: Basic group, orbit-stabilizer, and neighborhood stabilizer helpers

lemma finite_aut {V : Type*} [Fintype V] (G : SimpleGraph V) : Finite (G ≃g G) :=
  Finite.of_injective (fun g : G ≃g G => (g : V ≃ V))
    (fun _ _ h => RelIso.ext (Equiv.congr_fun h))

lemma card_aut_le_factorial {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Nat.card (G ≃g G) ≤ Nat.factorial (Fintype.card V) := by
  classical
  have : Finite (G ≃g G) := finite_aut G
  have hinj : Function.Injective (fun g : G ≃g G => (g : V ≃ V)) :=
    fun _ _ h => RelIso.ext (Equiv.congr_fun h)
  calc Nat.card (G ≃g G) ≤ Nat.card (Equiv.Perm V) := Nat.card_le_card_of_injective _ hinj
    _ = Nat.factorial (Fintype.card V) := by rw [Nat.card_eq_fintype_card, Fintype.card_perm]

lemma card_subgroup_le_factorial_compl_fixSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (H : Subgroup (G ≃g G)) :
    Nat.card H ≤ Nat.factorial (Fintype.card V - (fixSet H).card) := by
  have : Finite (G ≃g G) := finite_aut G
  let S := (fixSet H)ᶜ
  have hScard : Fintype.card {x : V // x ∈ S} = Fintype.card V - (fixSet H).card := by
    rw [Fintype.card_coe, Finset.card_compl]
  have hpres : ∀ (g : H) (x : V), x ∈ S → g.1 x ∈ S := by
    intro g x hx
    simp only [S, mem_compl] at hx ⊢
    intro hgx
    apply hx
    have hfix := (mem_fixSet.mp hgx) g.1⁻¹ (H.inv_mem g.2)
    change g.1.symm (g.1 x) = g.1 x at hfix
    rw [g.1.symm_apply_apply] at hfix
    rw [hfix]
    exact hgx
  let φ : H → Equiv.Perm {x : V // x ∈ S} := fun g =>
    { toFun := fun x => ⟨g.1 x.1, hpres g x.1 x.2⟩
      invFun := fun x => ⟨g.1⁻¹ x.1, hpres ⟨g.1⁻¹, H.inv_mem g.2⟩ x.1 x.2⟩
      left_inv := fun x => Subtype.ext (g.1.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (g.1.apply_symm_apply x.1) }
  have hinj : Function.Injective φ := by
    intro g1 g2 h
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ fixSet H
    · rw [(mem_fixSet.mp hx) g1.1 g1.2, (mem_fixSet.mp hx) g2.1 g2.2]
    · have hxS : x ∈ S := mem_compl.mpr hx
      have hval := congrArg (fun e => (e ⟨x, hxS⟩).1) h
      exact hval
  calc Nat.card H ≤ Nat.card (Equiv.Perm {x : V // x ∈ S}) := Nat.card_le_card_of_injective φ hinj
    _ = Nat.factorial (Fintype.card {x : V // x ∈ S}) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    _ = Nat.factorial (Fintype.card V - (fixSet H).card) := by rw [hScard]

lemma card_subgroup_le {Γ : Type*} [Group Γ] [Finite Γ] {K H : Subgroup Γ} (hKH : K ≤ H) :
    Nat.card K ≤ Nat.card H :=
  Nat.card_le_card_of_injective (fun k : K => (⟨k.1, hKH k.2⟩ : H))
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

lemma subgroup_eq_of_le_of_card_eq {Γ : Type*} [Group Γ] [Finite Γ] {K H : Subgroup Γ}
    (hKH : K ≤ H) (hcard : Nat.card K = Nat.card H) : K = H := by
  classical
  have : Fintype H := Fintype.ofFinite H
  have : Fintype K := Fintype.ofFinite K
  let f : K → H := fun k => ⟨k.1, hKH k.2⟩
  have hinj : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  have hcard' : Fintype.card K = Fintype.card H := by simpa [Nat.card_eq_fintype_card] using hcard
  have hsurj : Function.Surjective f :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard')).mp hinj
  ext g
  constructor
  · exact fun hg => hKH hg
  · intro hg
    rcases hsurj ⟨g, hg⟩ with ⟨k, hk⟩
    have : k.1 = g := Subtype.mk.inj hk
    rw [← this]
    exact k.2

lemma two_mul_card_le_of_lt {Γ : Type*} [Group Γ] [Finite Γ] {K H : Subgroup Γ}
    (hKH : K < H) : 2 * Nat.card K ≤ Nat.card H := by
  have hdvd : Nat.card K ∣ Nat.card H := by
    let K' : Subgroup H := K.subgroupOf H
    have heq : Nat.card K' = Nat.card K := by
      refine Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hKH.le x.2⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [← heq]
    exact Subgroup.card_subgroup_dvd_card K'
  have hne : Nat.card K ≠ Nat.card H := fun h => hKH.ne (subgroup_eq_of_le_of_card_eq hKH.le h)
  have hle : Nat.card K ≤ Nat.card H := card_subgroup_le hKH.le
  rcases hdvd with ⟨m, hm⟩
  have hm2 : 2 ≤ m := by
    by_contra hlt
    push Not at hlt
    have hm0 : m = 0 ∨ m = 1 := by omega
    rcases hm0 with rfl | rfl
    · simp only [mul_zero] at hm
      have hpos : 0 < Nat.card H := Nat.card_pos
      omega
    · simp only [mul_one] at hm
      exact hne hm.symm
  calc 2 * Nat.card K = Nat.card K * 2 := mul_comm _ _
    _ ≤ Nat.card K * m := Nat.mul_le_mul_left _ hm2
    _ = Nat.card H := hm.symm

/-- Generic orbit-stabilizer identity for any finite group subgroup acting on a type. -/
lemma card_eq_card_orbit_mul_card_stab {Γ α : Type*} [Group Γ] [Finite Γ] [DecidableEq α]
    (act : Γ → α → α) (h1 : ∀ x, act 1 x = x) (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (H : Subgroup Γ) (x : α) :
    ∃ (O : Finset α) (K : Subgroup Γ),
      (∀ y, y ∈ O ↔ ∃ g ∈ H, act g x = y) ∧
      (∀ g, g ∈ K ↔ g ∈ H ∧ act g x = x) ∧
      Nat.card H = O.card * Nat.card K := by
  classical
  have : Fintype H := Fintype.ofFinite H
  let K : Subgroup Γ :=
    { carrier := {g | g ∈ H ∧ act g x = x}
      mul_mem' := fun {a b} ⟨haH, hax⟩ ⟨hbH, hbx⟩ =>
        ⟨H.mul_mem haH hbH, by rw [hmul, hbx, hax]⟩
      one_mem' := ⟨H.one_mem, h1 x⟩
      inv_mem' := fun {a} ⟨haH, hax⟩ =>
        ⟨H.inv_mem haH, by
          have h := hmul a⁻¹ a x
          rw [inv_mul_cancel, h1, hax] at h
          exact h.symm⟩ }
  have : Fintype K := Fintype.ofFinite K
  let f : H → α := fun g => act g.1 x
  let O : Finset α := Finset.univ.image f
  have hO : ∀ y, y ∈ O ↔ ∃ g ∈ H, act g x = y := by
    intro y
    simp only [O, mem_image, mem_univ, true_and, f]
    constructor
    · rintro ⟨⟨g, hg⟩, rfl⟩; exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩
  have hfiber : ∀ y ∈ O, (Finset.univ.filter (fun g : H => f g = y)).card = Fintype.card K := by
    intro y hy
    rcases (hO y).mp hy with ⟨g0, hg0H, hg0x⟩
    refine Finset.card_bij
      (fun (g : H) (hg : g ∈ Finset.univ.filter (fun g : H => f g = y)) =>
        (⟨g0⁻¹ * g.1, H.mul_mem (H.inv_mem hg0H) g.2, by
          have hfg : act g.1 x = y := (mem_filter.mp hg).2
          rw [hmul, hfg, ← hg0x, ← hmul, inv_mul_cancel, h1]⟩ : K))
      (fun _ _ => mem_univ _) ?_ ?_
    · intro g1 _ g2 _ heq
      apply Subtype.ext
      exact mul_left_cancel (Subtype.mk.inj heq)
    · intro k _
      refine ⟨⟨g0 * k.1, H.mul_mem hg0H k.2.1⟩, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and, f]
        rw [hmul, k.2.2, hg0x]
      · apply Subtype.ext
        exact inv_mul_cancel_left g0 k.1
  have hsum : Fintype.card H = ∑ y ∈ O, (Finset.univ.filter (fun g : H => f g = y)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise
      (f := f) (s := (Finset.univ : Finset H)) (t := O)
      (fun g _ => Finset.mem_image_of_mem f (mem_univ g))
  have hcard : Nat.card H = O.card * Nat.card K := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hsum]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  exact ⟨O, K, hO, fun _ => Iff.rfl, hcard⟩

lemma exists_adj_of_cubic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (v : V) :
    ∃ w : V, G.Adj v w := by
  have hcard : (G.neighborFinset v).card = 3 := by
    rw [G.card_neighborFinset_eq_degree, hreg v]
  have hne : (G.neighborFinset v).Nonempty := Finset.card_pos.mp (by omega)
  rcases hne with ⟨w, hw⟩
  exact ⟨w, (G.mem_neighborFinset v w).mp hw⟩

lemma card_fixSet_nbhdStab_ge_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (p : V) :
    4 ≤ (fixSet (nbhdStab G p)).card := by
  have hsub : insert p (G.neighborFinset p) ⊆ fixSet (nbhdStab G p) := by
    intro x hx
    rw [mem_fixSet]
    simp only [mem_insert, SimpleGraph.mem_neighborFinset] at hx
    rcases hx with rfl | hadj
    · intro g hg; exact hg.1
    · intro g hg; exact hg.2 x hadj
  have hp_not : p ∉ G.neighborFinset p := by simp [SimpleGraph.mem_neighborFinset]
  have hcard : (insert p (G.neighborFinset p)).card = 4 := by
    rw [Finset.card_insert_of_notMem hp_not, G.card_neighborFinset_eq_degree, hreg p]
  calc 4 = (insert p (G.neighborFinset p)).card := hcard.symm
    _ ≤ (fixSet (nbhdStab G p)).card := Finset.card_le_card hsub

lemma nbhdStab_le_arcStab {V : Type*} (G : SimpleGraph V) {p w : V} (hpw : G.Adj p w) :
    nbhdStab G p ≤ arcStab G p w :=
  fun _ hg => ⟨hg.1, hg.2 w hpw⟩

theorem i4ec_nbhdStab_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hi4 : InternallyFourEC G)
    (hArcBnd : ∀ (_hk3 : K3Free G) (_hk23 : K23Free G) {v w : V} (_ : G.Adj v w)
      (H : Subgroup (G ≃g G)), H ≤ arcStab G v w →
      ∃ k : ℕ, Nat.card H = 2 ^ k ∧ 4 * k + (fixSet H).card ≤ Fintype.card V)
    (p : V) :
    (Nat.card (nbhdStab G p)) ^ 4 ≤ 2 ^ (Fintype.card V - 2) ∧
    (Fintype.card V = 4 → Nat.card (nbhdStab G p) = 1) := by
  have : Finite (G ≃g G) := finite_aut G
  have hge4 : 4 ≤ Fintype.card V := hi4.1.1
  have hev : Even (Fintype.card V) := cubic_card_even G hreg
  have hfix4 : 4 ≤ (fixSet (nbhdStab G p)).card := card_fixSet_nbhdStab_ge_four G hreg p
  have h4case : Fintype.card V = 4 → Nat.card (nbhdStab G p) = 1 := by
    intro hn4
    have hle := card_subgroup_le_factorial_compl_fixSet (nbhdStab G p)
    have hsub0 : Fintype.card V - (fixSet (nbhdStab G p)).card = 0 := by omega
    rw [hsub0] at hle
    have hpos : 0 < Nat.card (nbhdStab G p) := Nat.card_pos
    simp only [Nat.factorial_zero] at hle
    omega
  refine ⟨?_, h4case⟩
  by_cases hn4 : Fintype.card V = 4
  · rw [h4case hn4, hn4]
    norm_num
  · by_cases hn6 : Fintype.card V = 6
    · have hle := card_subgroup_le_factorial_compl_fixSet (nbhdStab G p)
      have hsub2 : Fintype.card V - (fixSet (nbhdStab G p)).card ≤ 2 := by omega
      have hfac : Nat.factorial (Fintype.card V - (fixSet (nbhdStab G p)).card) ≤ 2 := by
        have := Nat.factorial_le hsub2
        simpa using this
      have hcard2 : Nat.card (nbhdStab G p) ≤ 2 := le_trans hle hfac
      rw [hn6]
      calc (Nat.card (nbhdStab G p)) ^ 4 ≤ 2 ^ 4 := Nat.pow_le_pow_left hcard2 4
        _ = 2 ^ (6 - 2) := rfl
    · have hn8 : 8 ≤ Fintype.card V := by
        rcases hev with ⟨m, hm⟩
        omega
      have hk3 : K3Free G := i4ec_k3Free G hreg hi4 (by omega)
      have hk23 : K23Free G := i4ec_k23Free G hreg hi4 hn8
      rcases exists_adj_of_cubic G hreg p with ⟨w, hpw⟩
      rcases hArcBnd hk3 hk23 hpw (nbhdStab G p) (nbhdStab_le_arcStab G hpw) with ⟨k, hk, hle⟩
      rw [hk, ← pow_mul]
      have hexp : k * 4 ≤ Fintype.card V - 2 := by omega
      exact Nat.pow_le_pow_right (by norm_num) hexp


end MO136929

namespace MO136929

open SimpleGraph Finset

section ModuleD

-- Section 1: Transport along graph isomorphisms

/-- Finiteness of the set of graph isomorphisms between finite graphs. -/
local instance modD_finiteGraphIso {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) : Finite (G ≃g H) :=
  Finite.of_injective (fun f => f.toEquiv) (fun _ _ h => RelIso.ext (fun x => Equiv.congr_fun h x))

/-- Transport a simple graph along an equivalence of vertex types. -/
def transportGraph {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) : SimpleGraph W where
  Adj x y := G.Adj (e.symm x) (e.symm y)
  symm := ⟨fun _ _ h => G.adj_symm h⟩
  loopless := ⟨fun _ h => G.ne_of_adj h rfl⟩

instance transportGraphDecidableRel {V W : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V ≃ W) : DecidableRel (transportGraph G e).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj (e.symm x) (e.symm y)))

/-- The canonical graph isomorphism from G to its transport along e. -/
def transportIso {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) : G ≃g transportGraph G e where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    simp [transportGraph]

/-- Conjugation isomorphism between automorphism groups induced by a graph isomorphism. -/
def autCongr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    (G ≃g G) ≃* (H ≃g H) where
  toFun g := (φ.symm.trans g).trans φ
  invFun h := (φ.trans h).trans φ.symm
  left_inv g := by
    ext x
    simp
  right_inv h := by
    ext y
    simp
  map_mul' g1 g2 := by
    ext y
    change φ (g1 (g2 (φ.symm y))) = φ (g1 (φ.symm (φ (g2 (φ.symm y)))))
    simp

lemma iso_card_aut {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    Nat.card (G ≃g G) = Nat.card (H ≃g H) :=
  Nat.card_congr (autCongr φ).toEquiv

lemma iso_card_nbhdStab {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (v : V) :
    Nat.card (nbhdStab G v) = Nat.card (nbhdStab H (φ v)) := by
  refine Nat.card_congr
    { toFun := fun g => ⟨autCongr φ g.1, by
        constructor
        · change φ (g.1 (φ.symm (φ v))) = φ v
          simp [g.2.1]
        · intro y hy
          change φ (g.1 (φ.symm y)) = y
          have hadj : G.Adj v (φ.symm y) := by
            have := φ.symm.map_rel_iff.mpr hy
            simpa using this
          rw [g.2.2 (φ.symm y) hadj]
          exact φ.apply_symm_apply y⟩
      invFun := fun h => ⟨(autCongr φ).symm h.1, by
        constructor
        · change φ.symm (h.1 (φ v)) = v
          rw [h.2.1]; exact φ.symm_apply_apply v
        · intro x hx
          change φ.symm (h.1 (φ x)) = x
          have hadj : H.Adj (φ v) (φ x) := φ.map_rel_iff.mpr hx
          rw [h.2.2 (φ x) hadj]
          exact φ.symm_apply_apply x⟩
      left_inv := fun g => by ext x; simp [autCongr]
      right_inv := fun h => by ext y; simp [autCongr] }

lemma iso_card_setStab {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (S : Finset V) :
    Nat.card (setStab G S) = Nat.card (setStab H (S.map φ.toEquiv.toEmbedding)) := by
  refine Nat.card_congr
    { toFun := fun g => ⟨autCongr φ g.1, by
        intro y
        change φ (g.1 (φ.symm y)) ∈ S.map φ.toEquiv.toEmbedding ↔ y ∈ S.map φ.toEquiv.toEmbedding
        simp only [mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨a, ha, hfa⟩
          have h1 : g.1 (φ.symm y) = a := φ.injective hfa.symm
          have h2 : φ.symm y ∈ S := (g.2 (φ.symm y)).mp (h1 ▸ ha)
          exact ⟨φ.symm y, h2, φ.apply_symm_apply y⟩
        · rintro ⟨a, ha, rfl⟩
          refine ⟨g.1 a, (g.2 a).mpr ha, ?_⟩
          simp⟩
      invFun := fun h => ⟨(autCongr φ).symm h.1, by
        intro x
        change φ.symm (h.1 (φ x)) ∈ S ↔ x ∈ S
        have hmem := h.2 (φ x)
        simp only [mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding] at hmem
        constructor
        · intro hx
          have h1 : ∃ a ∈ S, φ a = h.1 (φ x) := ⟨φ.symm (h.1 (φ x)), hx, φ.apply_symm_apply _⟩
          rcases hmem.mp h1 with ⟨a, ha, hfa⟩
          exact (φ.injective hfa) ▸ ha
        · intro hx
          have h1 : ∃ a ∈ S, φ a = φ x := ⟨x, hx, rfl⟩
          rcases hmem.mpr h1 with ⟨a, ha, hfa⟩
          have h2 : a = φ.symm (h.1 (φ x)) := by
            apply φ.injective
            rw [hfa, φ.apply_symm_apply]
          exact h2 ▸ ha⟩
      left_inv := fun g => by ext x; simp [autCongr]
      right_inv := fun h => by ext y; simp [autCongr] }

lemma iso_isRegularOfDegree {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    H.IsRegularOfDegree d := by
  intro w
  rw [← H.card_neighborFinset_eq_degree]
  have hcard : (H.neighborFinset w).card = (G.neighborFinset (φ.symm w)).card := by
    refine Finset.card_bij (fun y _ => φ.symm y) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact φ.symm.map_rel_iff.mpr hy
    · intro y1 _ y2 _ h; exact φ.symm.injective h
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      refine ⟨φ x, ?_, φ.symm_apply_apply x⟩
      rw [SimpleGraph.mem_neighborFinset]
      have := φ.map_rel_iff.mpr hx
      simpa using this
  rw [hcard, G.card_neighborFinset_eq_degree, hreg (φ.symm w)]

lemma iso_cutSize {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (U : Finset V) :
    cutSize H (U.map φ.toEquiv.toEmbedding) = cutSize G U := by
  unfold cutSize cutEdges
  refine Finset.card_bij (fun p _ => (φ.symm p.1, φ.symm p.2)) ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    simp only [mem_filter, mem_product, mem_compl, mem_map, RelIso.coe_fn_toEquiv,
      Equiv.coe_toEmbedding] at hp ⊢
    rcases hp with ⟨⟨⟨u, hu, rfl⟩, hb⟩, hab⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa using hu
    · intro hmem
      exact hb ⟨φ.symm b, hmem, φ.apply_symm_apply b⟩
    · have := φ.symm.map_rel_iff.mpr hab
      simpa using this
  · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (φ.symm.injective h.1) (φ.symm.injective h.2)
  · intro ⟨a, b⟩ hp
    simp only [mem_filter, mem_product, mem_compl] at hp
    refine ⟨(φ a, φ b), ?_, by simp⟩
    simp only [mem_filter, mem_product, mem_compl, mem_map, RelIso.coe_fn_toEquiv,
      Equiv.coe_toEmbedding]
    refine ⟨⟨⟨a, hp.1.1, rfl⟩, ?_⟩, φ.map_rel_iff.mpr hp.2⟩
    rintro ⟨u, hu, hfu⟩
    exact hp.1.2 ((φ.injective hfu) ▸ hu)

lemma iso_threeEdgeConnected {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (h3e : ThreeEdgeConnected G) :
    ThreeEdgeConnected H := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  refine ⟨hcard ▸ h3e.1, fun U hU hUc => ?_⟩
  let U' : Finset V := U.map φ.symm.toEquiv.toEmbedding
  have hUeq : U'.map φ.toEquiv.toEmbedding = U := by
    ext y
    simp only [U', mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩; simpa using hb
    · intro hy; exact ⟨φ.symm y, ⟨y, hy, rfl⟩, φ.apply_symm_apply y⟩
  have hU'_ne : U'.Nonempty := by
    rcases hU with ⟨y, hy⟩
    exact ⟨φ.symm y, Finset.mem_map.mpr ⟨y, hy, rfl⟩⟩
  have hU'c_ne : U'ᶜ.Nonempty := by
    rcases hUc with ⟨y, hy⟩
    refine ⟨φ.symm y, mem_compl.mpr ?_⟩
    simp only [U', mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding]
    rintro ⟨z, hz, hfz⟩
    exact mem_compl.mp hy ((φ.symm.injective hfz) ▸ hz)
  have hcut := h3e.2 U' hU'_ne hU'c_ne
  rw [← iso_cutSize φ U', hUeq] at hcut
  exact hcut

lemma iso_internallyFourEC {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (hi4 : InternallyFourEC G) :
    InternallyFourEC H := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  refine ⟨iso_threeEdgeConnected φ hi4.1, fun U hU1 hU2 => ?_⟩
  let U' : Finset V := U.map φ.symm.toEquiv.toEmbedding
  have hUeq : U'.map φ.toEquiv.toEmbedding = U := by
    ext y
    simp only [U', mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩; simpa using hb
    · intro hy; exact ⟨φ.symm y, ⟨y, hy, rfl⟩, φ.apply_symm_apply y⟩
  have hU'card : U'.card = U.card := Finset.card_map _
  have hcut := hi4.2 U' (by omega) (by omega)
  rw [← iso_cutSize φ U', hUeq] at hcut
  exact hcut

lemma iso_mainBound {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (hH : MainBound H) :
    MainBound G := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  have haut : Nat.card (G ≃g G) = Nat.card (H ≃g H) := iso_card_aut φ
  have hstab : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty →
      ∃ T : Finset W, T.Nonempty ∧ Tᶜ.Nonempty ∧ Nat.card (setStab G S) = Nat.card (setStab H T) := by
    intro S hS hSc
    refine ⟨S.map φ.toEquiv.toEmbedding, ?_, ?_, iso_card_setStab φ S⟩
    · rcases hS with ⟨x, hx⟩
      exact ⟨φ x, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
    · rcases hSc with ⟨x, hx⟩
      refine ⟨φ x, mem_compl.mpr ?_⟩
      simp only [mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding]
      rintro ⟨a, ha, hfa⟩
      exact mem_compl.mp hx ((φ.injective hfa) ▸ ha)
  rcases hH with ⟨h16, h4, h6, h8, h10, h12, h14⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hn; rw [hcard, haut]; exact h16 (hcard ▸ hn)
  · intro hn; rw [haut]; exact h4 (hcard ▸ hn)
  · intro hn
    rcases h6 (hcard ▸ hn) with ⟨ha, hs⟩
    refine ⟨haut ▸ ha, fun S hS hSc => ?_⟩
    rcases hstab S hS hSc with ⟨T, hT, hTc, heq⟩
    rw [heq]; exact hs T hT hTc
  · intro hn; rw [haut]; exact h8 (hcard ▸ hn)
  · intro hn
    rcases h10 (hcard ▸ hn) with ⟨ha, hs⟩
    refine ⟨haut ▸ ha, fun S hS hSc => ?_⟩
    rcases hstab S hS hSc with ⟨T, hT, hTc, heq⟩
    rw [heq]; exact hs T hT hTc
  · intro hn; rw [haut]; exact h12 (hcard ▸ hn)
  · intro hn
    rcases h14 (hcard ▸ hn) with ⟨ha, hs⟩
    refine ⟨haut ▸ ha, fun S hS hSc => ?_⟩
    rcases hstab S hS hSc with ⟨T, hT, hTc, heq⟩
    rw [heq]; exact hs T hT hTc

-- Section 2: Directed edge counts between vertex sets

/-- Number of ordered edges (u, v) with u in X, v in Y, and G.Adj u v. -/
def edgeCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) : ℕ :=
  ((X ×ˢ Y).filter (fun p => G.Adj p.1 p.2)).card

lemma cutSize_eq_edgeCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) :
    cutSize G U = edgeCount G U Uᶜ := rfl

lemma edgeCount_symm {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) :
    edgeCount G X Y = edgeCount G Y X := by
  unfold edgeCount
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    simp only [mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, G.adj_symm hp.2⟩
  · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro ⟨a, b⟩ hp
    simp only [mem_filter, mem_product] at hp
    exact ⟨(b, a), by simp only [mem_filter, mem_product]; exact ⟨⟨hp.1.2, hp.1.1⟩, G.adj_symm hp.2⟩, rfl⟩

lemma edgeCount_union_left {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {X1 X2 : Finset V} (h : Disjoint X1 X2) (Y : Finset V) :
    edgeCount G (X1 ∪ X2) Y = edgeCount G X1 Y + edgeCount G X2 Y := by
  unfold edgeCount
  have heq : ((X1 ∪ X2) ×ˢ Y).filter (fun p => G.Adj p.1 p.2) =
      (X1 ×ˢ Y).filter (fun p => G.Adj p.1 p.2) ∪ (X2 ×ˢ Y).filter (fun p => G.Adj p.1 p.2) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_union]
    tauto
  rw [heq, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro ⟨a, b⟩ h1 h2
  simp only [mem_filter, mem_product] at h1 h2
  exact Finset.disjoint_left.mp h h1.1.1 h2.1.1

lemma edgeCount_union_right {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) {Y1 Y2 : Finset V} (h : Disjoint Y1 Y2) :
    edgeCount G X (Y1 ∪ Y2) = edgeCount G X Y1 + edgeCount G X Y2 := by
  rw [edgeCount_symm, edgeCount_union_left G h X, edgeCount_symm G Y1 X, edgeCount_symm G Y2 X]

lemma edgeCount_empty_left {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Y : Finset V) :
    edgeCount G ∅ Y = 0 := by
  simp [edgeCount]

lemma edgeCount_biUnion_left {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset ι) (f : ι → Finset V)
    (hf : (S : Set ι).PairwiseDisjoint f) (Y : Finset V) :
    edgeCount G (S.biUnion f) Y = ∑ i ∈ S, edgeCount G (f i) Y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [edgeCount_empty_left]
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hdisj : Disjoint (f a) (s.biUnion f) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hf (by simp) (by simp [hb]) (fun h => ha (h ▸ hb))
    rw [edgeCount_union_left G hdisj Y]
    have hfs : (s : Set ι).PairwiseDisjoint f :=
      hf.subset (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
    rw [ih hfs]

lemma edgeCount_biUnion_right {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (T : Finset ι) (f : ι → Finset V)
    (hf : (T : Set ι).PairwiseDisjoint f) :
    edgeCount G X (T.biUnion f) = ∑ j ∈ T, edgeCount G X (f j) := by
  rw [edgeCount_symm, edgeCount_biUnion_left G T f hf X]
  refine Finset.sum_congr rfl fun j _ => edgeCount_symm G (f j) X

lemma edgeCount_singleton_left {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) (Y : Finset V) :
    edgeCount G {u} Y = (G.neighborFinset u ∩ Y).card := by
  unfold edgeCount
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    simp only [mem_filter, mem_product, mem_singleton] at hp
    rcases hp with ⟨⟨rfl, hb⟩, hab⟩
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hab, hb⟩
  · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 hb
    simp only [mem_filter, mem_product, mem_singleton] at h1 h2
    exact Prod.ext (h1.1.1.trans h2.1.1.symm) hb
  · intro b hb
    rcases mem_inter.mp hb with ⟨hN, hY⟩
    refine ⟨(u, b), ?_, rfl⟩
    simp [mem_filter, hY, (G.mem_neighborFinset _ _).mp hN]

lemma cutSize_singleton {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    cutSize G {u} = G.degree u := by
  rw [cutSize_eq_edgeCount, edgeCount_singleton_left, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_compl, mem_singleton,
    and_iff_left_iff_imp]
  intro huv hvu
  exact G.ne_of_adj huv hvu.symm

lemma cutSize_disjoint_union {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {A B : Finset V} (h : Disjoint A B) :
    cutSize G (A ∪ B) + 2 * edgeCount G A B = cutSize G A + cutSize G B := by
  let C := (A ∪ B)ᶜ
  have hAc : Aᶜ = B ∪ C := by
    ext x
    simp only [C, mem_compl, mem_union]
    have hdisj := Finset.disjoint_left.mp h
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
    exact hdisj hxA hxB
  have hBc : Bᶜ = A ∪ C := by
    ext x
    simp only [C, mem_compl, mem_union]
    have hdisj := Finset.disjoint_left.mp h
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
    exact hdisj hxA hxB
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro x hxB hxC
    simp [C, hxB] at hxC
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro x hxA hxC
    simp [C, hxA] at hxC
  have h1 : cutSize G A = edgeCount G A B + edgeCount G A C := by
    rw [cutSize_eq_edgeCount, hAc, edgeCount_union_right G A hBC]
  have h2 : cutSize G B = edgeCount G A B + edgeCount G B C := by
    rw [cutSize_eq_edgeCount, hBc, edgeCount_union_right G B hAC, edgeCount_symm G B A]
  have h3 : cutSize G (A ∪ B) = edgeCount G A C + edgeCount G B C := by
    rw [cutSize_eq_edgeCount]
    exact edgeCount_union_left G h C
  omega

-- Section 3: Non-trivial 3-edge cuts, matching property, laminarity, and minimal cuts

/-- A non-trivial 3-edge cut: at least 2 vertices on each side and exactly 3 crossing edges. -/
def NonTriv3Cut {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) : Prop :=
  2 ≤ U.card ∧ U.card + 2 ≤ Fintype.card V ∧ cutSize G U = 3

lemma nonTriv3Cut_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {U : Finset V} (h : NonTriv3Cut G U) :
    NonTriv3Cut G Uᶜ := by
  rcases h with ⟨h1, h2, h3⟩
  have hc : Uᶜ.card = Fintype.card V - U.card := Finset.card_compl U
  refine ⟨by omega, by omega, ?_⟩
  rw [cutSize_compl]
  exact h3

lemma nonTriv3Cut_card_odd {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {U : Finset V} (h : NonTriv3Cut G U) :
    U.card % 2 = 1 := by
  have hp := cubic_cutSize_parity G hreg U
  rw [h.2.2] at hp
  omega

lemma nonTriv3Cut_card_bounds {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {U : Finset V} (h : NonTriv3Cut G U) :
    3 ≤ U.card ∧ U.card + 3 ≤ Fintype.card V := by
  have hodd := nonTriv3Cut_card_odd G hreg h
  rcases h with ⟨h1, h2, _⟩
  rcases cubic_card_even G hreg with ⟨m, hm⟩
  omega

lemma nonTriv3Cut_matching_left {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    {U : Finset V} (h : NonTriv3Cut G U) {u : V} (hu : u ∈ U) :
    (G.neighborFinset u \ U).card ≤ 1 := by
  rcases h with ⟨h1, h2, h3⟩
  have hdisj : Disjoint ({u} : Finset V) (U.erase u) := by simp
  have hunion : ({u} : Finset V) ∪ U.erase u = U := by
    ext x
    simp only [mem_union, mem_singleton, mem_erase]
    by_cases hxu : x = u
    · subst hxu; simp [hu]
    · simp [hxu]
  have hcu := cutSize_disjoint_union G hdisj
  rw [hunion, h3, cutSize_singleton, hreg u] at hcu
  have hne1 : (U.erase u).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have := Finset.card_erase_of_mem hu
    rw [he, Finset.card_empty] at this
    omega
  have hne2 : (U.erase u)ᶜ.Nonempty := by
    have hUc : Uᶜ.Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl]
      omega
    rcases hUc with ⟨v, hv⟩
    refine ⟨v, mem_compl.mpr ?_⟩
    intro hmem
    exact mem_compl.mp hv (Finset.erase_subset u U hmem)
  have hcut_ge : 3 ≤ cutSize G (U.erase u) := h3e.2 (U.erase u) hne1 hne2
  have hin : 2 ≤ edgeCount G {u} (U.erase u) := by omega
  have htot : edgeCount G {u} (U.erase u) + edgeCount G {u} Uᶜ = 3 := by
    have hdisj2 : Disjoint (U.erase u) Uᶜ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact mem_compl.mp hx2 (Finset.erase_subset u U hx1)
    have hunion2 : U.erase u ∪ Uᶜ = ({u} : Finset V)ᶜ := by
      ext x
      simp only [mem_union, mem_erase, mem_compl, mem_singleton]
      by_cases hxu : x = u
      · subst hxu; simp [hu]
      · simp [hxu]; tauto
    rw [← edgeCount_union_right G {u} hdisj2, hunion2, ← cutSize_eq_edgeCount,
        cutSize_singleton, hreg u]
  have hdiff : edgeCount G {u} Uᶜ = (G.neighborFinset u \ U).card := by
    rw [edgeCount_singleton_left]
    congr 1
    ext x
    simp [mem_inter, mem_compl, mem_sdiff]
  omega

/-- Boundary vertices of U: those u in U having a neighbor outside U. -/
def boundary {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) : Finset V :=
  U.filter (fun u => ∃ v ∉ U, G.Adj u v)

lemma card_sdiff_eq_ite_boundary {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    {U : Finset V} (h : NonTriv3Cut G U) {u : V} (hu : u ∈ U) :
    (G.neighborFinset u \ U).card = if u ∈ boundary G U then 1 else 0 := by
  have hle := nonTriv3Cut_matching_left G hreg h3e h hu
  split_ifs with hb
  · simp only [boundary, mem_filter] at hb
    rcases hb.2 with ⟨v, hvU, huv⟩
    have hpos : 0 < (G.neighborFinset u \ U).card :=
      Finset.card_pos.mpr ⟨v, mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr huv, hvU⟩⟩
    omega
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rcases mem_sdiff.mp hv with ⟨hN, hvU⟩
    exact hb (mem_filter.mpr ⟨hu, v, hvU, (G.mem_neighborFinset _ _).mp hN⟩)

lemma card_boundary_eq_three {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    {U : Finset V} (h : NonTriv3Cut G U) :
    (boundary G U).card = 3 := by
  have hcut := h.2.2
  rw [cutSize_eq_sum_card_inter] at hcut
  have hsum : ∑ u ∈ U, (G.neighborFinset u \ U).card = (boundary G U).card := by
    calc ∑ u ∈ U, (G.neighborFinset u \ U).card
        = ∑ u ∈ U, (if u ∈ boundary G U then 1 else 0) :=
          Finset.sum_congr rfl fun u hu => card_sdiff_eq_ite_boundary G hreg h3e h hu
      _ = (U.filter (fun u => u ∈ boundary G U)).card := by simp [Finset.card_filter]
      _ = (boundary G U).card := by
          congr 1; ext u; simp [boundary]
  omega

/-- Laminarity of non-trivial 3-edge cuts in a 3-edge-connected graph. -/
lemma laminar_three_cuts {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3e : ThreeEdgeConnected G)
    {A B : Finset V} (hA : NonTriv3Cut G A) (hB : NonTriv3Cut G B) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = Finset.univ := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hAB, hBA, hndisj, hnuniv⟩
  let Q1 := A ∩ B
  let Q2 := A \ B
  let Q3 := Aᶜ ∩ Bᶜ
  let Q4 := B \ A
  have hQ1_ne : Q1.Nonempty := by
    rw [Finset.not_disjoint_iff] at hndisj
    rcases hndisj with ⟨x, hxA, hxB⟩
    exact ⟨x, mem_inter.mpr ⟨hxA, hxB⟩⟩
  have hQ2_ne : Q2.Nonempty := by
    rw [Finset.not_subset] at hAB
    rcases hAB with ⟨x, hxA, hxB⟩
    exact ⟨x, mem_sdiff.mpr ⟨hxA, hxB⟩⟩
  have hQ3_ne : Q3.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hnuniv
    ext x
    simp only [mem_union, mem_univ, iff_true]
    by_contra hx
    push Not at hx
    have hmem : x ∈ Q3 := mem_inter.mpr ⟨mem_compl.mpr hx.1, mem_compl.mpr hx.2⟩
    rw [hemp] at hmem
    simp at hmem
  have hQ4_ne : Q4.Nonempty := by
    rw [Finset.not_subset] at hBA
    rcases hBA with ⟨x, hxB, hxA⟩
    exact ⟨x, mem_sdiff.mpr ⟨hxB, hxA⟩⟩
  have hd12 : Disjoint Q1 Q2 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
  have hd13 : Disjoint Q1 Q3 := by
    rw [Finset.disjoint_left]; intro x h1 h3
    exact mem_compl.mp (mem_inter.mp h3).1 (mem_inter.mp h1).1
  have hd14 : Disjoint Q1 Q4 := by
    rw [Finset.disjoint_left]; intro x h1 h4
    exact (mem_sdiff.mp h4).2 (mem_inter.mp h1).1
  have hd23 : Disjoint Q2 Q3 := by
    rw [Finset.disjoint_left]; intro x h2 h3
    exact mem_compl.mp (mem_inter.mp h3).1 (mem_sdiff.mp h2).1
  have hd24 : Disjoint Q2 Q4 := by
    rw [Finset.disjoint_left]; intro x h2 h4
    exact (mem_sdiff.mp h2).2 (mem_sdiff.mp h4).1
  have hd34 : Disjoint Q3 Q4 := by
    rw [Finset.disjoint_left]; intro x h3 h4
    exact mem_compl.mp (mem_inter.mp h3).2 (mem_sdiff.mp h4).1
  have hQ1c_ne : Q1ᶜ.Nonempty := by
    rcases hQ2_ne with ⟨x, hx⟩
    exact ⟨x, mem_compl.mpr (Finset.disjoint_right.mp hd12 hx)⟩
  have hQ2c_ne : Q2ᶜ.Nonempty := by
    rcases hQ1_ne with ⟨x, hx⟩
    exact ⟨x, mem_compl.mpr (Finset.disjoint_left.mp hd12 hx)⟩
  have hQ3c_ne : Q3ᶜ.Nonempty := by
    rcases hQ1_ne with ⟨x, hx⟩
    exact ⟨x, mem_compl.mpr (Finset.disjoint_left.mp hd13 hx)⟩
  have hQ4c_ne : Q4ᶜ.Nonempty := by
    rcases hQ1_ne with ⟨x, hx⟩
    exact ⟨x, mem_compl.mpr (Finset.disjoint_left.mp hd14 hx)⟩
  have hA_eq : A = Q1 ∪ Q2 := by
    ext x; simp only [Q1, Q2, mem_union, mem_inter, mem_sdiff]; by_cases hxB : x ∈ B <;> simp [hxB]
  have hAc_eq : Aᶜ = Q3 ∪ Q4 := by
    ext x; simp only [Q3, Q4, mem_compl, mem_union, mem_inter, mem_sdiff]
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
  have hB_eq : B = Q1 ∪ Q4 := by
    ext x; simp only [Q1, Q4, mem_union, mem_inter, mem_sdiff]; by_cases hxA : x ∈ A <;> simp [hxA]
  have hBc_eq : Bᶜ = Q2 ∪ Q3 := by
    ext x; simp only [Q2, Q3, mem_compl, mem_union, mem_inter, mem_sdiff]
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
  have hQ1c_eq : Q1ᶜ = Q2 ∪ (Q3 ∪ Q4) := by
    ext x; simp only [Q1, Q2, Q3, Q4, mem_compl, mem_union, mem_inter, mem_sdiff]
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
  have hQ2c_eq : Q2ᶜ = Q1 ∪ (Q3 ∪ Q4) := by
    ext x; simp only [Q1, Q2, Q3, Q4, mem_compl, mem_union, mem_inter, mem_sdiff]
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
  have hQ3c_eq : Q3ᶜ = Q1 ∪ (Q2 ∪ Q4) := by
    ext x; simp only [Q1, Q2, Q3, Q4, mem_compl, mem_union, mem_inter, mem_sdiff]
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
  have hQ4c_eq : Q4ᶜ = Q1 ∪ (Q2 ∪ Q3) := by
    ext x; simp only [Q1, Q2, Q3, Q4, mem_compl, mem_union, mem_inter, mem_sdiff]
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
  let a := edgeCount G Q1 Q2
  let b := edgeCount G Q2 Q3
  let c := edgeCount G Q3 Q4
  let d := edgeCount G Q4 Q1
  let x := edgeCount G Q1 Q3
  let y := edgeCount G Q2 Q4
  have hcA : x + d + (b + y) = 3 := by
    have h := hA.2.2
    rw [cutSize_eq_edgeCount, hAc_eq, hA_eq, edgeCount_union_left G hd12,
        edgeCount_union_right G Q1 hd34, edgeCount_union_right G Q2 hd34,
        edgeCount_symm G Q1 Q4] at h
    exact h
  have hcB : a + x + (y + c) = 3 := by
    have h := hB.2.2
    rw [cutSize_eq_edgeCount, hBc_eq, hB_eq, edgeCount_union_left G hd14,
        edgeCount_union_right G Q1 hd23, edgeCount_union_right G Q4 hd23,
        edgeCount_symm G Q4 Q2, edgeCount_symm G Q4 Q3] at h
    exact h
  have hc1 : 3 ≤ a + (x + d) := by
    have h := h3e.2 Q1 hQ1_ne hQ1c_ne
    rw [cutSize_eq_edgeCount, hQ1c_eq, edgeCount_union_right G Q1 (Finset.disjoint_union_right.mpr ⟨hd23, hd24⟩),
        edgeCount_union_right G Q1 hd34, edgeCount_symm G Q1 Q4] at h
    exact h
  have hc2 : 3 ≤ a + (b + y) := by
    have h := h3e.2 Q2 hQ2_ne hQ2c_ne
    rw [cutSize_eq_edgeCount, hQ2c_eq, edgeCount_union_right G Q2 (Finset.disjoint_union_right.mpr ⟨hd13, hd14⟩),
        edgeCount_union_right G Q2 hd34, edgeCount_symm G Q2 Q1] at h
    exact h
  have hc3 : 3 ≤ x + (b + c) := by
    have h := h3e.2 Q3 hQ3_ne hQ3c_ne
    rw [cutSize_eq_edgeCount, hQ3c_eq, edgeCount_union_right G Q3 (Finset.disjoint_union_right.mpr ⟨hd12, hd14⟩),
        edgeCount_union_right G Q3 hd24, edgeCount_symm G Q3 Q1, edgeCount_symm G Q3 Q2] at h
    exact h
  have hc4 : 3 ≤ d + (y + c) := by
    have h := h3e.2 Q4 hQ4_ne hQ4c_ne
    rw [cutSize_eq_edgeCount, hQ4c_eq, edgeCount_union_right G Q4 (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
        edgeCount_union_right G Q4 hd23, edgeCount_symm G Q4 Q2, edgeCount_symm G Q4 Q3] at h
    exact h
  omega

/-- Inclusion-minimal non-trivial 3-edge cuts of G. -/
noncomputable def minCuts {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (fun U => NonTriv3Cut G U ∧ ∀ W, NonTriv3Cut G W → W ⊆ U → W = U)

lemma mem_minCuts {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {U : Finset V} :
    U ∈ minCuts G ↔ NonTriv3Cut G U ∧ ∀ W, NonTriv3Cut G W → W ⊆ U → W = U := by
  classical
  simp [minCuts]

lemma exists_minCut_subset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {U : Finset V} (hU : NonTriv3Cut G U) :
    ∃ W ∈ minCuts G, W ⊆ U := by
  suffices ∀ k : ℕ, ∀ A : Finset V, A.card ≤ k → NonTriv3Cut G A → ∃ W ∈ minCuts G, W ⊆ A by
    exact this U.card U le_rfl hU
  intro k
  induction k with
  | zero =>
    intro A hAk hA
    have := hA.1
    omega
  | succ k ih =>
    intro A hAk hA
    by_cases hmin : ∀ W, NonTriv3Cut G W → W ⊆ A → W = A
    · exact ⟨A, (mem_minCuts G).mpr ⟨hA, hmin⟩, Finset.Subset.refl A⟩
    · push Not at hmin
      rcases hmin with ⟨W, hW, hWA, hWne⟩
      have hWlt : W.card < A.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hWA, hWne⟩)
      rcases ih W (by omega) hW with ⟨M0, hM0, hM0W⟩
      exact ⟨M0, hM0, hM0W.trans hWA⟩

lemma minCuts_nonempty_of_not_i4ec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3e : ThreeEdgeConnected G) (hni4 : ¬ InternallyFourEC G) :
    (minCuts G).Nonempty := by
  have hex : ∃ U : Finset V, NonTriv3Cut G U := by
    by_contra hno
    push Not at hno
    apply hni4
    refine ⟨h3e, fun U hU1 hU2 => ?_⟩
    have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
    have hUc_ne : Uᶜ.Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl]; omega)
    have hge3 := h3e.2 U hU_ne hUc_ne
    have hne3 : cutSize G U ≠ 3 := fun h3 => hno U ⟨hU1, hU2, h3⟩
    omega
  rcases hex with ⟨U, hU⟩
  rcases exists_minCut_subset G hU with ⟨W, hW, _⟩
  exact ⟨W, hW⟩

lemma minCuts_disjoint {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3e : ThreeEdgeConnected G)
    {A B : Finset V} (hA : A ∈ minCuts G) (hB : B ∈ minCuts G) (hne : A ≠ B) :
    Disjoint A B := by
  rw [mem_minCuts] at hA hB
  rcases laminar_three_cuts G h3e hA.1 hB.1 with h1 | h2 | h3 | h4
  · exact absurd (hB.2 A hA.1 h1) hne
  · exact absurd (hA.2 B hB.1 h2).symm hne
  · exact h3
  · have hAcB : Aᶜ ⊆ B := by
      intro x hx
      have huniv : x ∈ A ∪ B := by rw [h4]; exact mem_univ x
      rcases mem_union.mp huniv with hxA | hxB
      · exact absurd hxA (mem_compl.mp hx)
      · exact hxB
    have heq : Aᶜ = B := hB.2 Aᶜ (nonTriv3Cut_compl G hA.1) hAcB
    rw [← heq]
    exact disjoint_compl_right

lemma aut_map_nonTriv3Cut {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (g : G ≃g G) {U : Finset V} (hU : NonTriv3Cut G U) :
    NonTriv3Cut G (U.map g.toEquiv.toEmbedding) := by
  refine ⟨by rw [Finset.card_map]; exact hU.1, by rw [Finset.card_map]; exact hU.2.1, ?_⟩
  rw [iso_cutSize g U]
  exact hU.2.2

lemma aut_map_mem_minCuts {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (g : G ≃g G) {U : Finset V} (hU : U ∈ minCuts G) :
    U.map g.toEquiv.toEmbedding ∈ minCuts G := by
  rw [mem_minCuts] at hU ⊢
  refine ⟨aut_map_nonTriv3Cut G g hU.1, fun W hW hWsub => ?_⟩
  let W' := W.map g.symm.toEquiv.toEmbedding
  have hW'_sub : W' ⊆ U := by
    intro x hx
    simp only [W', mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding] at hx
    rcases hx with ⟨y, hyW, rfl⟩
    have hy := hWsub hyW
    simp only [mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding] at hy
    rcases hy with ⟨u, huU, rfl⟩
    simpa using huU
  have hW'_eq : W' = U := hU.2 W' (aut_map_nonTriv3Cut G g.symm hW) hW'_sub
  rw [← hW'_eq]
  ext y
  simp only [W', mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding]
  constructor
  · intro hy; exact ⟨g.symm y, ⟨y, hy, rfl⟩, g.apply_symm_apply y⟩
  · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩; simpa using hb

-- Section 4: Single piece contraction pieceGraph G U

/-- Graph obtained from G by contracting the complement of U to a single vertex none. -/
def pieceGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) : SimpleGraph (Option U) where
  Adj x y := match x, y with
    | some u, some v => G.Adj u.1 v.1
    | some u, none => ∃ w ∉ U, G.Adj u.1 w
    | none, some v => ∃ w ∉ U, G.Adj v.1 w
    | none, none => False
  symm := ⟨by
    rintro (_ | u) (_ | v) h
    · exact h
    · exact h
    · exact h
    · exact G.adj_symm h⟩
  loopless := ⟨by
    rintro (_ | u) h
    · exact h
    · exact G.ne_of_adj h rfl⟩

instance pieceGraphDecidableRel {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) : DecidableRel (pieceGraph G U).Adj := by
  intro x y
  cases x with
  | none =>
    cases y with
    | none => exact isFalse id
    | some v => exact inferInstanceAs (Decidable (∃ w, w ∉ U ∧ G.Adj v.1 w))
  | some u =>
    cases y with
    | none => exact inferInstanceAs (Decidable (∃ w, w ∉ U ∧ G.Adj u.1 w))
    | some v => exact inferInstanceAs (Decidable (G.Adj u.1 v.1))

lemma pieceGraph_card {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V) :
    Fintype.card (Option U) = U.card + 1 := by
  rw [Fintype.card_option, Fintype.card_coe]

lemma pieceGraph_isRegular {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    {U : Finset V} (hU : NonTriv3Cut G U) :
    (pieceGraph G U).IsRegularOfDegree 3 := by
  intro x
  rw [← (pieceGraph G U).card_neighborFinset_eq_degree]
  cases x with
  | none =>
    have hcard : ((pieceGraph G U).neighborFinset none).card = (boundary G U).card := by
      refine Finset.card_bij (fun y hy => match y with
        | some u => u.1
        | none => False.elim (((pieceGraph G U).mem_neighborFinset none none).mp hy)) ?_ ?_ ?_
      · intro y hy
        cases y with
        | none => exact False.elim (((pieceGraph G U).mem_neighborFinset none none).mp hy)
        | some u =>
          have hadj := ((pieceGraph G U).mem_neighborFinset none (some u)).mp hy
          exact mem_filter.mpr ⟨u.2, hadj⟩
      · intro y1 hy1 y2 hy2 heq
        cases y1 with
        | none => exact False.elim (((pieceGraph G U).mem_neighborFinset none none).mp hy1)
        | some u1 =>
          cases y2 with
          | none => exact False.elim (((pieceGraph G U).mem_neighborFinset none none).mp hy2)
          | some u2 => exact congrArg some (Subtype.ext heq)
      · intro u hu
        rcases mem_filter.mp hu with ⟨huU, hne⟩
        refine ⟨some ⟨u, huU⟩, ?_, rfl⟩
        exact ((pieceGraph G U).mem_neighborFinset none (some ⟨u, huU⟩)).mpr hne
    rw [hcard, card_boundary_eq_three G hreg h3e hU]
  | some u =>
    let N := (pieceGraph G U).neighborFinset (some u)
    have hsplit : N.card = (N.erase none).card + (if none ∈ N then 1 else 0) := by
      split_ifs with hn
      · have := Finset.card_erase_add_one hn; omega
      · rw [Finset.erase_eq_of_notMem hn]; omega
    have h1 : (N.erase none).card = (G.neighborFinset u.1 ∩ U).card := by
      refine Finset.card_bij (fun y hy => match y with
        | some v => v.1
        | none => absurd rfl (mem_erase.mp hy).1) ?_ ?_ ?_
      · intro y hy
        cases y with
        | none => exact absurd rfl (mem_erase.mp hy).1
        | some v =>
          have hadj : G.Adj u.1 v.1 := ((pieceGraph G U).mem_neighborFinset (some u) (some v)).mp (mem_erase.mp hy).2
          exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, v.2⟩
      · intro y1 hy1 y2 hy2 heq
        cases y1 with
        | none => exact absurd rfl (mem_erase.mp hy1).1
        | some v1 =>
          cases y2 with
          | none => exact absurd rfl (mem_erase.mp hy2).1
          | some v2 => exact congrArg some (Subtype.ext heq)
      · intro v hv
        rcases mem_inter.mp hv with ⟨hN, hvU⟩
        refine ⟨some ⟨v, hvU⟩, ?_, rfl⟩
        exact mem_erase.mpr ⟨by simp, ((pieceGraph G U).mem_neighborFinset (some u) (some ⟨v, hvU⟩)).mpr ((G.mem_neighborFinset _ _).mp hN)⟩
    have h2 : (if none ∈ N then 1 else 0) = (G.neighborFinset u.1 \ U).card := by
      rw [card_sdiff_eq_ite_boundary G hreg h3e hU u.2]
      have hiff : none ∈ N ↔ u.1 ∈ boundary G U := by
        rw [show N = (pieceGraph G U).neighborFinset (some u) from rfl,
            (pieceGraph G U).mem_neighborFinset]
        simp [pieceGraph, boundary, u.2]
      simp [hiff]
    rw [hsplit, h1, h2, Finset.card_inter_add_card_sdiff, G.card_neighborFinset_eq_degree, hreg u.1]

lemma pieceGraph_cutSize_of_notMem_none {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    {U : Finset V} (hU : NonTriv3Cut G U) (W : Finset (Option U)) (hnone : none ∉ W) :
    let W' : Finset V := U.filter (fun u => ∃ hu : u ∈ U, some ⟨u, hu⟩ ∈ W)
    W' ⊆ U ∧ W'.card = W.card ∧ cutSize (pieceGraph G U) W = cutSize G W' := by
  intro W'
  have hW'_sub : W' ⊆ U := Finset.filter_subset _ U
  have hW'_card : W'.card = W.card := by
    refine Finset.card_bij (fun u hu => some ⟨u, (mem_filter.mp hu).1⟩) ?_ ?_ ?_
    · intro u hu
      rcases (mem_filter.mp hu).2 with ⟨huU, hmem⟩
      exact hmem
    · intro u1 _ u2 _ h
      simpa using h
    · intro x hx
      cases x with
      | none => exact absurd hx hnone
      | some u => exact ⟨u.1, mem_filter.mpr ⟨u.2, u.2, hx⟩, rfl⟩
  refine ⟨hW'_sub, hW'_card, ?_⟩
  rw [cutSize_eq_sum_card_inter, cutSize_eq_sum_card_inter]
  refine Finset.sum_bij (fun x hx => match x with | some u => u.1 | none => absurd hx hnone) ?_ ?_ ?_ ?_
  · intro x hx
    cases x with
    | none => exact absurd hx hnone
    | some u => exact mem_filter.mpr ⟨u.2, u.2, hx⟩
  · intro x1 hx1 x2 hx2 h
    cases x1 with
    | none => exact absurd hx1 hnone
    | some u1 =>
      cases x2 with
      | none => exact absurd hx2 hnone
      | some u2 => exact congrArg some (Subtype.ext h)
  · intro u hu
    rcases mem_filter.mp hu with ⟨huU, _, hmem⟩
    exact ⟨some ⟨u, huU⟩, hmem, rfl⟩
  · intro x hx
    cases x with
    | none => exact absurd hx hnone
    | some u =>
      dsimp only
      let S := (pieceGraph G U).neighborFinset (some u) \ W
      have hsplit : S.card = (S.erase none).card + (if none ∈ S then 1 else 0) := by
        split_ifs with hn
        · have := Finset.card_erase_add_one hn; omega
        · rw [Finset.erase_eq_of_notMem hn]; omega
      have h1 : (S.erase none).card = ((G.neighborFinset u.1 \ W') ∩ U).card := by
        refine Finset.card_bij (fun y hy => match y with
          | some v => v.1
          | none => absurd rfl (mem_erase.mp hy).1) ?_ ?_ ?_
        · intro y hy
          cases y with
          | none => exact absurd rfl (mem_erase.mp hy).1
          | some v =>
            rcases mem_sdiff.mp (mem_erase.mp hy).2 with ⟨hN, hvW⟩
            have hadj : G.Adj u.1 v.1 := ((pieceGraph G U).mem_neighborFinset (some u) (some v)).mp hN
            refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, ?_⟩, v.2⟩
            intro hvW'
            rcases (mem_filter.mp hvW').2 with ⟨_, hmem⟩
            exact hvW hmem
        · intro y1 hy1 y2 hy2 heq
          cases y1 with
          | none => exact absurd rfl (mem_erase.mp hy1).1
          | some v1 =>
            cases y2 with
            | none => exact absurd rfl (mem_erase.mp hy2).1
            | some v2 => exact congrArg some (Subtype.ext heq)
        · intro v hv
          rcases mem_inter.mp hv with ⟨hNW, hvU⟩
          rcases mem_sdiff.mp hNW with ⟨hN, hvW'⟩
          refine ⟨some ⟨v, hvU⟩, mem_erase.mpr ⟨by simp, mem_sdiff.mpr ⟨?_, ?_⟩⟩, rfl⟩
          · exact ((pieceGraph G U).mem_neighborFinset (some u) (some ⟨v, hvU⟩)).mpr ((G.mem_neighborFinset _ _).mp hN)
          · intro hmem; exact hvW' (mem_filter.mpr ⟨hvU, hvU, hmem⟩)
      have h2 : (if none ∈ S then 1 else 0) = ((G.neighborFinset u.1 \ W') \ U).card := by
        have hsdiff_eq : (G.neighborFinset u.1 \ W') \ U = G.neighborFinset u.1 \ U := by
          ext v
          simp only [mem_sdiff]
          constructor
          · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun hvW' => h2 (hW'_sub hvW')⟩, h2⟩
        rw [hsdiff_eq, card_sdiff_eq_ite_boundary G hreg h3e hU u.2]
        have hiff : none ∈ S ↔ u.1 ∈ boundary G U := by
          rw [show S = (pieceGraph G U).neighborFinset (some u) \ W from rfl,
              mem_sdiff, (pieceGraph G U).mem_neighborFinset]
          simp [pieceGraph, boundary, u.2, hnone]
        simp [hiff]
      rw [hsplit, h1, h2, Finset.card_inter_add_card_sdiff]

lemma pieceGraph_internallyFourEC {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    {U : Finset V} (hU : U ∈ minCuts G) :
    InternallyFourEC (pieceGraph G U) := by
  have hU_nt : NonTriv3Cut G U := (mem_minCuts G).mp hU |>.1
  have hU_min := (mem_minCuts G).mp hU |>.2
  have hU_bds := nonTriv3Cut_card_bounds G hreg hU_nt
  have hcard : Fintype.card (Option U) = U.card + 1 := pieceGraph_card U
  refine ⟨⟨by omega, fun W hW hWc => ?_⟩, fun W hW1 hW2 => ?_⟩
  · by_cases hnone : none ∈ W
    · have hnone' : none ∉ Wᶜ := by simp [hnone]
      rcases pieceGraph_cutSize_of_notMem_none G hreg h3e hU_nt Wᶜ hnone' with ⟨hsub, hwc, hcut⟩
      rw [← cutSize_compl, hcut]
      have hne1 : (U.filter (fun u => ∃ hu : u ∈ U, some ⟨u, hu⟩ ∈ Wᶜ)).Nonempty := by
        rw [← Finset.card_pos, hwc]
        exact Finset.card_pos.mpr hWc
      have hne2 : (U.filter (fun u => ∃ hu : u ∈ U, some ⟨u, hu⟩ ∈ Wᶜ))ᶜ.Nonempty := by
        have hUc : Uᶜ.Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl]; omega)
        rcases hUc with ⟨v, hv⟩
        exact ⟨v, mem_compl.mpr fun h => mem_compl.mp hv (hsub h)⟩
      exact h3e.2 _ hne1 hne2
    · rcases pieceGraph_cutSize_of_notMem_none G hreg h3e hU_nt W hnone with ⟨hsub, hwc, hcut⟩
      rw [hcut]
      have hne1 : (U.filter (fun u => ∃ hu : u ∈ U, some ⟨u, hu⟩ ∈ W)).Nonempty := by
        rw [← Finset.card_pos, hwc]
        exact Finset.card_pos.mpr hW
      have hne2 : (U.filter (fun u => ∃ hu : u ∈ U, some ⟨u, hu⟩ ∈ W))ᶜ.Nonempty := by
        have hUc : Uᶜ.Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl]; omega)
        rcases hUc with ⟨v, hv⟩
        exact ⟨v, mem_compl.mpr fun h => mem_compl.mp hv (hsub h)⟩
      exact h3e.2 _ hne1 hne2
  · have haux : ∀ W0 : Finset (Option U), none ∉ W0 → 2 ≤ W0.card →
        W0.card + 2 ≤ Fintype.card (Option U) → 4 ≤ cutSize (pieceGraph G U) W0 := by
      intro W0 hnone h1 h2
      rcases pieceGraph_cutSize_of_notMem_none G hreg h3e hU_nt W0 hnone with ⟨hsub, hwc, hcut⟩
      set W' := U.filter (fun u => ∃ hu : u ∈ U, some ⟨u, hu⟩ ∈ W0)
      rw [hcut]
      have hne1 : W'.Nonempty := Finset.card_pos.mp (by omega)
      have hne2 : W'ᶜ.Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl]; omega)
      have hge3 : 3 ≤ cutSize G W' := h3e.2 W' hne1 hne2
      have hne3 : cutSize G W' ≠ 3 := by
        intro h3
        have hnt : NonTriv3Cut G W' := ⟨by omega, by omega, h3⟩
        have heq : W' = U := hU_min W' hnt hsub
        have : W'.card = U.card := congrArg Finset.card heq
        omega
      omega
    by_cases hnone : none ∈ W
    · have hWc_card : Wᶜ.card = Fintype.card (Option U) - W.card := Finset.card_compl W
      rw [← cutSize_compl]
      exact haux Wᶜ (by simp [hnone]) (by omega) (by omega)
    · exact haux W hnone hW1 hW2

/-- Restrict an automorphism fixing U setwise and boundary G U pointwise to pieceGraph G U. -/
def restrictToPiece {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (g : G ≃g G)
    (hU_inv : ∀ x, g x ∈ U ↔ x ∈ U) (hbdry : ∀ u ∈ boundary G U, g u = u) :
    nbhdStab (pieceGraph G U) none :=
  ⟨{ toFun := fun x => match x with
       | none => none
       | some u => some ⟨g u.1, (hU_inv u.1).mpr u.2⟩
     invFun := fun x => match x with
       | none => none
       | some u => some ⟨g.symm u.1, (hU_inv (g.symm u.1)).mp (by rw [g.apply_symm_apply]; exact u.2)⟩
     left_inv := by
       rintro (_ | u)
       · rfl
       · exact congrArg some (Subtype.ext (g.symm_apply_apply u.1))
     right_inv := by
       rintro (_ | u)
       · rfl
       · exact congrArg some (Subtype.ext (g.apply_symm_apply u.1))
     map_rel_iff' := by
       rintro (_ | u) (_ | v)
       · exact Iff.rfl
       · constructor
         · rintro ⟨w, hwU, hadj⟩
           refine ⟨g.symm w, fun hmem => hwU ((hU_inv (g.symm w)).mpr hmem |> fun h => by
             simpa using h), ?_⟩
           have := g.symm.map_rel_iff.mpr hadj
           simpa using this
         · rintro ⟨w, hwU, hadj⟩
           exact ⟨g w, fun hmem => hwU ((hU_inv w).mp hmem), g.map_rel_iff.mpr hadj⟩
       · constructor
         · rintro ⟨w, hwU, hadj⟩
           refine ⟨g.symm w, fun hmem => hwU ((hU_inv (g.symm w)).mpr hmem |> fun h => by
             simpa using h), ?_⟩
           have := g.symm.map_rel_iff.mpr hadj
           simpa using this
         · rintro ⟨w, hwU, hadj⟩
           exact ⟨g w, fun hmem => hwU ((hU_inv w).mp hmem), g.map_rel_iff.mpr hadj⟩
       · exact g.map_rel_iff },
   by
     refine ⟨rfl, fun x hx => ?_⟩
     cases x with
     | none => exact False.elim hx
     | some u =>
       have hu_bdry : u.1 ∈ boundary G U := mem_filter.mpr ⟨u.2, hx⟩
       exact congrArg some (Subtype.ext (hbdry u.1 hu_bdry))⟩

-- Section 5: Cardinality and arithmetic helpers

lemma modD_card_subgroup_le {α : Type*} [Group α] [Finite α] (H : Subgroup α) :
    Nat.card H ≤ Nat.card α :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

lemma modD_card_subgroup_le_of_le {α : Type*} [Group α] [Finite α] {H K : Subgroup α} (h : H ≤ K) :
    Nat.card H ≤ Nat.card K :=
  Nat.card_le_card_of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)

lemma modD_card_eq_range_mul_ker {A B : Type*} [Group A] [Group B] (f : A →* B) :
    Nat.card A = Nat.card f.range * Nat.card f.ker := by
  have h1 : Nat.card f.ker * f.ker.index = Nat.card A := Subgroup.card_mul_index f.ker
  have h2 : f.ker.index = Nat.card f.range := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
  rw [← h1, h2, mul_comm]

lemma modD_le_of_pow_four_le {a b : ℕ} (h : a ^ 4 ≤ b ^ 4) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hlt4 : b ^ 4 < a ^ 4 := Nat.pow_lt_pow_left hlt (by norm_num)
  omega

lemma pieceGraph_nbhd_bound
    (hNbhd : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.IsRegularOfDegree 3 → InternallyFourEC H → ∀ p : Fin m,
      (Nat.card (nbhdStab H p)) ^ 4 ≤ 2 ^ (m - 2) ∧ (m = 4 → Nat.card (nbhdStab H p) = 1))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    {U : Finset V} (hU : U ∈ minCuts G) :
    (Nat.card (nbhdStab (pieceGraph G U) none)) ^ 4 ≤ 2 ^ (U.card - 1) ∧
    (U.card = 3 → Nat.card (nbhdStab (pieceGraph G U) none) = 1) := by
  let e : Option U ≃ Fin (Fintype.card (Option U)) := Fintype.equivFin (Option U)
  let H := transportGraph (pieceGraph G U) e
  let φ : pieceGraph G U ≃g H := transportIso (pieceGraph G U) e
  have hU_nt : NonTriv3Cut G U := ((mem_minCuts G).mp hU).1
  have hH_reg : H.IsRegularOfDegree 3 :=
    iso_isRegularOfDegree φ (pieceGraph_isRegular G hreg h3e hU_nt)
  have hH_i4 : InternallyFourEC H :=
    iso_internallyFourEC φ (pieceGraph_internallyFourEC G hreg h3e hU)
  have hres := hNbhd (Fintype.card (Option U)) H hH_reg hH_i4 (φ none)
  rw [← iso_card_nbhdStab φ none, pieceGraph_card U] at hres
  refine ⟨?_, ?_⟩
  · have hsub : U.card + 1 - 2 = U.card - 1 := by omega
    rw [← hsub]
    exact hres.1
  · intro h3
    exact hres.2 (by omega)


-- Section 7: Case Ib/II: simultaneous contraction of all minimal 3-edge cuts

/-- Vertex type of the contracted graph: minimal 3-edge cuts plus remaining uncovered vertices. -/
noncomputable abbrev BlockVert {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :=
  {U : Finset V // U ∈ minCuts G} ⊕ {v : V // v ∈ (Finset.univ \ (minCuts G).biUnion id)}

/-- The vertex subset of G represented by each block vertex. -/
noncomputable def block {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : BlockVert G → Finset V
  | Sum.inl U => U.1
  | Sum.inr r => {r.1}

/-- The contracted graph on BlockVert G. -/
noncomputable def contractedGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : SimpleGraph (BlockVert G) where
  Adj w1 w2 := w1 ≠ w2 ∧ ∃ u ∈ block G w1, ∃ v ∈ block G w2, G.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, hadj⟩ => ⟨hne.symm, v, hv, u, hu, G.adj_symm hadj⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

noncomputable instance contractedGraphDecidableRel {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (contractedGraph G).Adj := by
  intro w1 w2
  classical
  exact inferInstance

lemma block_nonempty {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : BlockVert G) :
    (block G w).Nonempty := by
  cases w with
  | inl U =>
    dsimp only [block]
    have hU := ((mem_minCuts G).mp U.2).1.1
    exact Finset.card_pos.mp (by omega)
  | inr r => exact Finset.singleton_nonempty r.1

lemma block_cutSize {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (w : BlockVert G) :
    cutSize G (block G w) = 3 := by
  cases w with
  | inl U => exact ((mem_minCuts G).mp U.2).1.2.2
  | inr r => rw [block, cutSize_singleton, hreg r.1]

lemma block_disjoint {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3e : ThreeEdgeConnected G)
    {w1 w2 : BlockVert G} (hne : w1 ≠ w2) :
    Disjoint (block G w1) (block G w2) := by
  cases w1 with
  | inl U1 =>
    cases w2 with
    | inl U2 =>
      have hneU : U1.1 ≠ U2.1 := fun h => hne (congrArg Sum.inl (Subtype.ext h))
      exact minCuts_disjoint G h3e U1.2 U2.2 hneU
    | inr r2 =>
      rw [block, block, Finset.disjoint_singleton_right]
      intro hmem
      have hnot := (mem_sdiff.mp r2.2).2
      exact hnot (mem_biUnion.mpr ⟨U1.1, U1.2, hmem⟩)
  | inr r1 =>
    cases w2 with
    | inl U2 =>
      rw [block, block, Finset.disjoint_singleton_left]
      intro hmem
      have hnot := (mem_sdiff.mp r1.2).2
      exact hnot (mem_biUnion.mpr ⟨U2.1, U2.2, hmem⟩)
    | inr r2 =>
      have hner : r1.1 ≠ r2.1 := fun h => hne (congrArg Sum.inr (Subtype.ext h))
      exact Finset.disjoint_singleton.mpr hner

lemma block_biUnion_univ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (Finset.univ : Finset (BlockVert G)).biUnion (block G) = Finset.univ := by
  ext v
  simp only [mem_biUnion, mem_univ, true_and, iff_true]
  by_cases hv : v ∈ (minCuts G).biUnion id
  · rcases mem_biUnion.mp hv with ⟨U, hU, hvU⟩
    exact ⟨Sum.inl ⟨U, hU⟩, hvU⟩
  · exact ⟨Sum.inr ⟨v, mem_sdiff.mpr ⟨mem_univ v, hv⟩⟩, mem_singleton_self v⟩

lemma exists_block_mem {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    ∃ w : BlockVert G, v ∈ block G w := by
  have hv : v ∈ (Finset.univ : Finset (BlockVert G)).biUnion (block G) := by
    rw [block_biUnion_univ]; exact mem_univ v
  rcases mem_biUnion.mp hv with ⟨w, _, hvw⟩
  exact ⟨w, hvw⟩

lemma lift_compl_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3e : ThreeEdgeConnected G) (S : Finset (BlockVert G)) :
    (S.biUnion (block G))ᶜ = Sᶜ.biUnion (block G) := by
  ext v
  simp only [mem_compl, mem_biUnion]
  constructor
  · intro hv
    rcases exists_block_mem G v with ⟨w, hvw⟩
    refine ⟨w, ?_, hvw⟩
    intro hwS
    exact hv ⟨w, hwS, hvw⟩
  · rintro ⟨w, hwSc, hvw⟩ ⟨w', hw'S, hvw'⟩
    have hne : w ≠ w' := fun h => hwSc (h ▸ hw'S)
    exact Finset.disjoint_left.mp (block_disjoint G h3e hne) hvw hvw'

lemma edgeCount_blocks_le_one {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    (hnotIa : ¬ ((minCuts G).card = 2 ∧ (minCuts G).biUnion id = Finset.univ))
    {w1 w2 : BlockVert G} (hne : w1 ≠ w2) :
    edgeCount G (block G w1) (block G w2) ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hdisj := block_disjoint G h3e hne
  have hcu := cutSize_disjoint_union G hdisj
  rw [block_cutSize G hreg w1, block_cutSize G hreg w2] at hcu
  have hcut_le : cutSize G (block G w1 ∪ block G w2) ≤ 2 := by omega
  have huniv : block G w1 ∪ block G w2 = Finset.univ := by
    by_contra hnu
    have hne1 : (block G w1 ∪ block G w2).Nonempty := (block_nonempty G w1).mono subset_union_left
    have hne2 : (block G w1 ∪ block G w2)ᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      apply hnu
      ext x; simp only [mem_univ, iff_true]
      by_contra hx; have : x ∈ (block G w1 ∪ block G w2)ᶜ := mem_compl.mpr hx
      rw [he] at this; simp at this
    have := h3e.2 _ hne1 hne2
    omega
  cases w1 with
  | inl U1 =>
    cases w2 with
    | inl U2 =>
      have hneU : U1.1 ≠ U2.1 := fun h => hne (congrArg Sum.inl (Subtype.ext h))
      have hMeq : minCuts G = {U1.1, U2.1} := by
        ext A
        simp only [mem_insert, mem_singleton]
        constructor
        · intro hA
          by_contra hnot
          push Not at hnot
          have hd1 := minCuts_disjoint G h3e hA U1.2 hnot.1
          have hd2 := minCuts_disjoint G h3e hA U2.2 hnot.2
          have hA_ne : A.Nonempty := Finset.card_pos.mp (by have := ((mem_minCuts G).mp hA).1.1; omega)
          rcases hA_ne with ⟨x, hxA⟩
          have hxU : x ∈ U1.1 ∪ U2.1 := by rw [← block, ← block, huniv]; exact mem_univ x
          rcases mem_union.mp hxU with h1 | h2
          · exact Finset.disjoint_left.mp hd1 hxA h1
          · exact Finset.disjoint_left.mp hd2 hxA h2
        · rintro (rfl | rfl)
          · exact U1.2
          · exact U2.2
      apply hnotIa
      refine ⟨by rw [hMeq, Finset.card_pair hneU], ?_⟩
      rw [hMeq]; simpa [block] using huniv
    | inr r2 =>
      have hcard := congrArg Finset.card huniv
      rw [Finset.card_univ] at hcard
      have hle : (U1.1 ∪ {r2.1}).card ≤ U1.1.card + 1 := by
        calc (U1.1 ∪ {r2.1}).card ≤ U1.1.card + ({r2.1} : Finset V).card := Finset.card_union_le _ _
          _ = U1.1.card + 1 := by simp
      have hU2 := ((mem_minCuts G).mp U1.2).1.2.1
      dsimp only [block] at hcard
      omega
  | inr r1 =>
    cases w2 with
    | inl U2 =>
      have hcard := congrArg Finset.card huniv
      rw [Finset.card_univ] at hcard
      have hle : ({r1.1} ∪ U2.1).card ≤ U2.1.card + 1 := by
        calc ({r1.1} ∪ U2.1).card ≤ ({r1.1} : Finset V).card + U2.1.card := Finset.card_union_le _ _
          _ = U2.1.card + 1 := by simp [add_comm]
      have hU2 := ((mem_minCuts G).mp U2.2).1.2.1
      dsimp only [block] at hcard
      omega
    | inr r2 =>
      have hcard := congrArg Finset.card huniv
      rw [Finset.card_univ] at hcard
      have hle : ({r1.1} ∪ {r2.1} : Finset V).card ≤ 2 := by
        calc ({r1.1} ∪ {r2.1} : Finset V).card ≤ ({r1.1} : Finset V).card + ({r2.1} : Finset V).card :=
              Finset.card_union_le _ _
          _ = 2 := by simp
      have h4 := h3e.1
      dsimp only [block] at hcard
      omega

lemma edgeCount_blocks_eq_ite {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    (hnotIa : ¬ ((minCuts G).card = 2 ∧ (minCuts G).biUnion id = Finset.univ))
    {w1 w2 : BlockVert G} (hne : w1 ≠ w2) :
    edgeCount G (block G w1) (block G w2) = if (contractedGraph G).Adj w1 w2 then 1 else 0 := by
  have hle := edgeCount_blocks_le_one G hreg h3e hnotIa hne
  split_ifs with hadj
  · rcases hadj with ⟨_, u, hu, v, hv, huv⟩
    have hpos : 0 < edgeCount G (block G w1) (block G w2) :=
      Finset.card_pos.mpr ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, huv⟩⟩
    omega
  · rw [edgeCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ⟨u, v⟩ hp
    simp only [mem_filter, mem_product] at hp
    exact hadj ⟨hne, u, hp.1.1, v, hp.1.2, hp.2⟩

lemma cutSize_contracted {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    (hnotIa : ¬ ((minCuts G).card = 2 ∧ (minCuts G).biUnion id = Finset.univ))
    (S : Finset (BlockVert G)) :
    cutSize (contractedGraph G) S = cutSize G (S.biUnion (block G)) := by
  have hdisj_all : (Set.univ : Set (BlockVert G)).PairwiseDisjoint (block G) :=
    fun _ _ _ _ hne => block_disjoint G h3e hne
  have h1 : cutSize G (S.biUnion (block G)) =
      ∑ w1 ∈ S, ∑ w2 ∈ Sᶜ, edgeCount G (block G w1) (block G w2) := by
    rw [cutSize_eq_edgeCount, lift_compl_eq G h3e S,
        edgeCount_biUnion_left G S (block G) (hdisj_all.subset (Set.subset_univ _))]
    refine Finset.sum_congr rfl fun w1 _ =>
      edgeCount_biUnion_right G (block G w1) Sᶜ (block G) (hdisj_all.subset (Set.subset_univ _))
  rw [h1]
  unfold cutSize cutEdges
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun w1 hw1 => Finset.sum_congr rfl fun w2 hw2 => ?_
  have hne : w1 ≠ w2 := fun h => mem_compl.mp hw2 (h ▸ hw1)
  exact (edgeCount_blocks_eq_ite G hreg h3e hnotIa hne).symm

lemma contractedGraph_isRegular {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    (hnotIa : ¬ ((minCuts G).card = 2 ∧ (minCuts G).biUnion id = Finset.univ)) :
    (contractedGraph G).IsRegularOfDegree 3 := by
  intro w
  rw [← cutSize_singleton, cutSize_contracted G hreg h3e hnotIa {w}, Finset.singleton_biUnion]
  exact block_cutSize G hreg w

lemma contractedGraph_threeEdgeConnected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    (hM_ne : (minCuts G).Nonempty)
    (hnotIa : ¬ ((minCuts G).card = 2 ∧ (minCuts G).biUnion id = Finset.univ)) :
    ThreeEdgeConnected (contractedGraph G) := by
  have hreg' := contractedGraph_isRegular G hreg h3e hnotIa
  refine ⟨?_, fun S hS hSc => ?_⟩
  · rcases hM_ne with ⟨U0, hU0⟩
    let w0 : BlockVert G := Sum.inl ⟨U0, hU0⟩
    have hdeg : ((contractedGraph G).neighborFinset w0).card = 3 := by
      rw [(contractedGraph G).card_neighborFinset_eq_degree, hreg' w0]
    have hnot : w0 ∉ (contractedGraph G).neighborFinset w0 := by
      simp [SimpleGraph.mem_neighborFinset]
    have h4 : (insert w0 ((contractedGraph G).neighborFinset w0)).card = 4 := by
      rw [Finset.card_insert_of_notMem hnot, hdeg]
    calc 4 = (insert w0 ((contractedGraph G).neighborFinset w0)).card := h4.symm
      _ ≤ Fintype.card (BlockVert G) := Finset.card_le_univ _
  · rw [cutSize_contracted G hreg h3e hnotIa S]
    have hne1 : (S.biUnion (block G)).Nonempty := by
      rcases hS with ⟨w, hw⟩
      rcases block_nonempty G w with ⟨v, hv⟩
      exact ⟨v, mem_biUnion.mpr ⟨w, hw, hv⟩⟩
    have hne2 : (S.biUnion (block G))ᶜ.Nonempty := by
      rw [lift_compl_eq G h3e S]
      rcases hSc with ⟨w, hw⟩
      rcases block_nonempty G w with ⟨v, hv⟩
      exact ⟨v, mem_biUnion.mpr ⟨w, hw, hv⟩⟩
    exact h3e.2 _ hne1 hne2

/-- Induced action of Aut(G) on BlockVert G. -/
noncomputable def mapBlock {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (g : G ≃g G) : BlockVert G → BlockVert G
  | Sum.inl U => Sum.inl ⟨U.1.map g.toEquiv.toEmbedding, aut_map_mem_minCuts G g U.2⟩
  | Sum.inr r => Sum.inr ⟨g r.1, by
      refine mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩
      rcases mem_biUnion.mp hmem with ⟨U, hU, hgrU⟩
      have hU' : U.map g.symm.toEquiv.toEmbedding ∈ minCuts G := aut_map_mem_minCuts G g.symm hU
      have hr : r.1 ∈ U.map g.symm.toEquiv.toEmbedding :=
        Finset.mem_map.mpr ⟨g r.1, hgrU, g.symm_apply_apply r.1⟩
      exact (mem_sdiff.mp r.2).2 (mem_biUnion.mpr ⟨_, hU', hr⟩)⟩

lemma block_mapBlock {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (g : G ≃g G) (w : BlockVert G) :
    block G (mapBlock G g w) = (block G w).map g.toEquiv.toEmbedding := by
  cases w with
  | inl U => rfl
  | inr r => simp [block, mapBlock]

lemma mapBlock_mul {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (g1 g2 : G ≃g G) (w : BlockVert G) :
    mapBlock G (g1 * g2) w = mapBlock G g1 (mapBlock G g2 w) := by
  cases w with
  | inl U =>
    refine congrArg Sum.inl (Subtype.ext ?_)
    ext y
    simp only [mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨g2 x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  | inr r => rfl

lemma mapBlock_one {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : BlockVert G) :
    mapBlock G 1 w = w := by
  cases w with
  | inl U =>
    refine congrArg Sum.inl (Subtype.ext ?_)
    ext y
    simp only [mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy; exact ⟨y, hy, rfl⟩
  | inr r => rfl

/-- Group homomorphism Aut(G) ->* Aut(contractedGraph G). -/
noncomputable def contractHom {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (G ≃g G) →* (contractedGraph G ≃g contractedGraph G) where
  toFun g :=
    { toFun := mapBlock G g
      invFun := mapBlock G g⁻¹
      left_inv := fun w => by rw [← mapBlock_mul, inv_mul_cancel, mapBlock_one]
      right_inv := fun w => by rw [← mapBlock_mul, mul_inv_cancel, mapBlock_one]
      map_rel_iff' := by
        intro w1 w2
        have hinj : Function.Injective (mapBlock G g) := fun a b hab => by
          have := congrArg (mapBlock G g⁻¹) hab
          rw [← mapBlock_mul, ← mapBlock_mul, inv_mul_cancel, mapBlock_one, mapBlock_one] at this
          exact this
        change (contractedGraph G).Adj (mapBlock G g w1) (mapBlock G g w2) ↔
          (contractedGraph G).Adj w1 w2
        simp only [contractedGraph, block_mapBlock]
        constructor
        · rintro ⟨hne, u', hu', v', hv', hadj⟩
          simp only [mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding] at hu' hv'
          rcases hu' with ⟨u, hu, rfl⟩
          rcases hv' with ⟨v, hv, rfl⟩
          exact ⟨fun h => hne (congrArg _ h), u, hu, v, hv, g.map_rel_iff.mp hadj⟩
        · rintro ⟨hne, u, hu, v, hv, hadj⟩
          refine ⟨fun h => hne (hinj h), g u, Finset.mem_map.mpr ⟨u, hu, rfl⟩,
            g v, Finset.mem_map.mpr ⟨v, hv, rfl⟩, g.map_rel_iff.mpr hadj⟩ }
  map_one' := by ext w; exact mapBlock_one G w
  map_mul' g1 g2 := by ext w; exact mapBlock_mul G g1 g2 w

lemma contractHom_range_le_setStab {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (contractHom G).range ≤
      setStab (contractedGraph G) (Finset.univ.filter (fun w => w.isLeft = true)) := by
  rintro f ⟨g, rfl⟩ w
  simp only [mem_filter, mem_univ, true_and]
  cases w <;> rfl

lemma contractHom_ker_bound
    (hNbhd : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.IsRegularOfDegree 3 → InternallyFourEC H → ∀ p : Fin m,
      (Nat.card (nbhdStab H p)) ^ 4 ≤ 2 ^ (m - 2) ∧ (m = 4 → Nat.card (nbhdStab H p) = 1))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    (hnotIa : ¬ ((minCuts G).card = 2 ∧ (minCuts G).biUnion id = Finset.univ)) :
    let M := minCuts G
    let M3 := M.filter (fun U => U.card = 3)
    (Nat.card (contractHom G).ker) ^ 4 * 4 ^ M3.card ≤
      2 ^ (Fintype.card V - Fintype.card (BlockVert G)) := by
  intro M M3
  have hker_apply : ∀ (g : G ≃g G), g ∈ (contractHom G).ker →
      ∀ w : BlockVert G, mapBlock G g w = w := by
    intro g hg w
    exact congrArg (fun f : contractedGraph G ≃g contractedGraph G => f w) hg
  have hker_fix_R : ∀ (g : G ≃g G), g ∈ (contractHom G).ker →
      ∀ (r : {v : V // v ∈ Finset.univ \ M.biUnion id}), g r.1 = r.1 := by
    intro g hg r
    have hw : mapBlock G g (Sum.inr r) = Sum.inr r := hker_apply g hg (Sum.inr r)
    exact congrArg Subtype.val (Sum.inr.inj hw)
  have hker_inv_U : ∀ (g : G ≃g G), g ∈ (contractHom G).ker →
      ∀ (U : {U : Finset V // U ∈ M}), ∀ x, g x ∈ U.1 ↔ x ∈ U.1 := by
    intro g hg U x
    have hw : mapBlock G g (Sum.inl U) = Sum.inl U := hker_apply g hg (Sum.inl U)
    have hmap : U.1.map g.toEquiv.toEmbedding = U.1 := congrArg Subtype.val (Sum.inl.inj hw)
    constructor
    · intro hgx
      rw [← hmap] at hgx
      simp only [mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding] at hgx
      rcases hgx with ⟨a, ha, hfa⟩
      exact (g.injective hfa) ▸ ha
    · intro hx
      rw [← hmap]
      exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
  have hker_fix_bdry : ∀ (g : G ≃g G), g ∈ (contractHom G).ker →
      ∀ (U : {U : Finset V // U ∈ M}), ∀ u ∈ boundary G U.1, g u = u := by
    intro g hg U u hu
    rcases mem_filter.mp hu with ⟨huU, v, hvU, huv⟩
    rcases exists_block_mem G v with ⟨w, hvw⟩
    have hne : (Sum.inl U : BlockVert G) ≠ w := by
      intro h; subst h; exact hvU hvw
    have hbw_inv : ∀ x, g x ∈ block G w ↔ x ∈ block G w := by
      intro x
      have hw : block G (mapBlock G g w) = block G w :=
        congrArg (block G) (hker_apply g hg w)
      rw [block_mapBlock] at hw
      constructor
      · intro hgx
        rw [← hw] at hgx
        simp only [mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding] at hgx
        rcases hgx with ⟨a, ha, hfa⟩
        exact (g.injective hfa) ▸ ha
      · intro hx
        rw [← hw]
        exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
    have hle : edgeCount G (block G (Sum.inl U)) (block G w) ≤ 1 :=
      edgeCount_blocks_le_one G hreg h3e hnotIa hne
    have hp1 : (u, v) ∈ ((block G (Sum.inl U) ×ˢ block G w).filter (fun p => G.Adj p.1 p.2)) :=
      mem_filter.mpr ⟨mem_product.mpr ⟨huU, hvw⟩, huv⟩
    have hp2 : (g u, g v) ∈ ((block G (Sum.inl U) ×ˢ block G w).filter (fun p => G.Adj p.1 p.2)) :=
      mem_filter.mpr ⟨mem_product.mpr ⟨(hker_inv_U g hg U u).mpr huU, (hbw_inv v).mpr hvw⟩,
        g.map_rel_iff.mpr huv⟩
    have heq := Finset.card_le_one.mp hle (g u, g v) hp2 (u, v) hp1
    exact (Prod.mk.inj heq).1
  let kerToPieces : (contractHom G).ker →
      (∀ U : {U : Finset V // U ∈ M}, nbhdStab (pieceGraph G U.1) none) :=
    fun g U => restrictToPiece G U.1 g.1 (hker_inv_U g.1 g.2 U) (hker_fix_bdry g.1 g.2 U)
  have hker_inj : Function.Injective kerToPieces := by
    intro g1 g2 heq
    ext x
    by_cases hx : x ∈ M.biUnion id
    · rcases mem_biUnion.mp hx with ⟨U, hU, hxU⟩
      have hUeq := congrFun heq ⟨U, hU⟩
      have hval := congrArg (fun f : nbhdStab (pieceGraph G U) none => f.1 (some ⟨x, hxU⟩)) hUeq
      dsimp only [kerToPieces, restrictToPiece] at hval
      exact congrArg Subtype.val (Option.some.inj hval)
    · have hr : x ∈ Finset.univ \ M.biUnion id := mem_sdiff.mpr ⟨mem_univ x, hx⟩
      rw [hker_fix_R g1.1 g1.2 ⟨x, hr⟩, hker_fix_R g2.1 g2.2 ⟨x, hr⟩]
  have hker_le_prod : Nat.card (contractHom G).ker ≤
      ∏ U ∈ M, Nat.card (nbhdStab (pieceGraph G U) none) := by
    calc Nat.card (contractHom G).ker
        ≤ Nat.card (∀ U : {U : Finset V // U ∈ M}, nbhdStab (pieceGraph G U.1) none) :=
          Nat.card_le_card_of_injective kerToPieces hker_inj
      _ = ∏ U : {U : Finset V // U ∈ M}, Nat.card (nbhdStab (pieceGraph G U.1) none) :=
          Nat.card_pi
      _ = ∏ U ∈ M, Nat.card (nbhdStab (pieceGraph G U) none) :=
          Finset.prod_coe_sort M (fun U => Nat.card (nbhdStab (pieceGraph G U) none))
  have hsum_eq : ∑ U ∈ M, (U.card - 1) = Fintype.card V - Fintype.card (BlockVert G) := by
    have hdisjM : (M : Set (Finset V)).PairwiseDisjoint id :=
      fun A hA B hB hne => minCuts_disjoint G h3e hA hB hne
    have hbi : (M.biUnion id).card = ∑ U ∈ M, U.card := Finset.card_biUnion hdisjM
    have hR : (Finset.univ \ M.biUnion id).card + (M.biUnion id).card = Fintype.card V := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
    have hW : Fintype.card (BlockVert G) = M.card + (Finset.univ \ M.biUnion id).card := by
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have hsum1 : (∑ U ∈ M, (U.card - 1)) + M.card = ∑ U ∈ M, U.card := by
      calc (∑ U ∈ M, (U.card - 1)) + M.card
          = ∑ U ∈ M, (U.card - 1) + ∑ _U ∈ M, 1 := by simp
        _ = ∑ U ∈ M, ((U.card - 1) + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ U ∈ M, U.card := Finset.sum_congr rfl fun U hU => by
            have := ((mem_minCuts G).mp hU).1.1; omega
    omega
  have h4_eq : 4 ^ M3.card = ∏ U ∈ M, (if U.card = 3 then 4 else 1) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  calc (Nat.card (contractHom G).ker) ^ 4 * 4 ^ M3.card
      ≤ (∏ U ∈ M, Nat.card (nbhdStab (pieceGraph G U) none)) ^ 4 * 4 ^ M3.card :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hker_le_prod 4)
    _ = (∏ U ∈ M, (Nat.card (nbhdStab (pieceGraph G U) none)) ^ 4) *
          (∏ U ∈ M, if U.card = 3 then 4 else 1) := by
        rw [Finset.prod_pow, h4_eq]
    _ = ∏ U ∈ M, ((Nat.card (nbhdStab (pieceGraph G U) none)) ^ 4 *
          (if U.card = 3 then 4 else 1)) := (Finset.prod_mul_distrib).symm
    _ ≤ ∏ U ∈ M, 2 ^ (U.card - 1) := by
        refine Finset.prod_le_prod' fun U hU => ?_
        have hbd := pieceGraph_nbhd_bound hNbhd G hreg h3e hU
        split_ifs with h3
        · rw [hbd.2 h3, h3]; norm_num
        · rw [mul_one]; exact hbd.1
    _ = 2 ^ (∑ U ∈ M, (U.card - 1)) := Finset.prod_pow_eq_pow_sum M (fun U => U.card - 1) 2
    _ = 2 ^ (Fintype.card V - Fintype.card (BlockVert G)) := by rw [hsum_eq]


-- Section 8: Closed-neighborhood stabilizer bound for all 3-edge-connected cubic graphs

lemma pieceGraph_nbhd_bound_any
    (hNbhd : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.IsRegularOfDegree 3 → InternallyFourEC H → ∀ p : Fin m,
      (Nat.card (nbhdStab H p)) ^ 4 ≤ 2 ^ (m - 2) ∧ (m = 4 → Nat.card (nbhdStab H p) = 1))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    {U : Finset V} (hU : U ∈ minCuts G) (p : Option U) :
    (Nat.card (nbhdStab (pieceGraph G U) p)) ^ 4 ≤ 2 ^ (U.card - 1) := by
  let e : Option U ≃ Fin (Fintype.card (Option U)) := Fintype.equivFin (Option U)
  let H := transportGraph (pieceGraph G U) e
  let φ : pieceGraph G U ≃g H := transportIso (pieceGraph G U) e
  have hU_nt : NonTriv3Cut G U := ((mem_minCuts G).mp hU).1
  have hH_reg : H.IsRegularOfDegree 3 :=
    iso_isRegularOfDegree φ (pieceGraph_isRegular G hreg h3e hU_nt)
  have hH_i4 : InternallyFourEC H :=
    iso_internallyFourEC φ (pieceGraph_internallyFourEC G hreg h3e hU)
  have hres := (hNbhd (Fintype.card (Option U)) H hH_reg hH_i4 (φ p)).1
  rw [← iso_card_nbhdStab φ p, pieceGraph_card U] at hres
  have hsub : U.card + 1 - 2 = U.card - 1 := by omega
  rwa [← hsub]

lemma nbhdStab_fixes_minCut {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3e : ThreeEdgeConnected G)
    {U : Finset V} (hU : U ∈ minCuts G) {v : V} (hvU : v ∈ U)
    {g : G ≃g G} (hg : g ∈ nbhdStab G v) :
    ∀ x, g x ∈ U ↔ x ∈ U := by
  have hU' : U.map g.toEquiv.toEmbedding ∈ minCuts G := aut_map_mem_minCuts G g hU
  have heq : U.map g.toEquiv.toEmbedding = U := by
    by_contra hne
    have hdisj := minCuts_disjoint G h3e hU' hU hne
    have hv' : v ∈ U.map g.toEquiv.toEmbedding :=
      Finset.mem_map.mpr ⟨v, hvU, hg.1⟩
    exact Finset.disjoint_left.mp hdisj hv' hvU
  intro x
  constructor
  · intro hgx
    rw [← heq] at hgx
    simp only [mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding] at hgx
    rcases hgx with ⟨a, ha, hfa⟩
    exact (g.injective hfa) ▸ ha
  · intro hx
    rw [← heq]
    exact Finset.mem_map.mpr ⟨x, hx, rfl⟩

/-- Restricting nbhdStab G v to pieceGraph G U when v lies in a minimal 3-edge cut U. -/
def restrictPieceHom {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3e : ThreeEdgeConnected G)
    {U : Finset V} (hU : U ∈ minCuts G) {v : V} (hvU : v ∈ U) :
    nbhdStab G v →* (pieceGraph G U ≃g pieceGraph G U) where
  toFun g :=
    have hU_inv : ∀ x, g.1 x ∈ U ↔ x ∈ U := nbhdStab_fixes_minCut G h3e hU hvU g.2
    { toFun := fun x => match x with
        | none => none
        | some u => some ⟨g.1 u.1, (hU_inv u.1).mpr u.2⟩
      invFun := fun x => match x with
        | none => none
        | some u => some ⟨g.1.symm u.1,
            (hU_inv (g.1.symm u.1)).mp (by rw [g.1.apply_symm_apply]; exact u.2)⟩
      left_inv := by
        rintro (_ | u)
        · rfl
        · exact congrArg some (Subtype.ext (g.1.symm_apply_apply u.1))
      right_inv := by
        rintro (_ | u)
        · rfl
        · exact congrArg some (Subtype.ext (g.1.apply_symm_apply u.1))
      map_rel_iff' := by
        rintro (_ | u) (_ | w)
        · exact Iff.rfl
        · constructor
          · rintro ⟨z, hzU, hadj⟩
            refine ⟨g.1.symm z, fun hmem => hzU ((hU_inv (g.1.symm z)).mpr hmem |> fun h => by
              simpa using h), ?_⟩
            have := g.1.symm.map_rel_iff.mpr hadj
            simpa using this
          · rintro ⟨z, hzU, hadj⟩
            exact ⟨g.1 z, fun hmem => hzU ((hU_inv z).mp hmem), g.1.map_rel_iff.mpr hadj⟩
        · constructor
          · rintro ⟨z, hzU, hadj⟩
            refine ⟨g.1.symm z, fun hmem => hzU ((hU_inv (g.1.symm z)).mpr hmem |> fun h => by
              simpa using h), ?_⟩
            have := g.1.symm.map_rel_iff.mpr hadj
            simpa using this
          · rintro ⟨z, hzU, hadj⟩
            exact ⟨g.1 z, fun hmem => hzU ((hU_inv z).mp hmem), g.1.map_rel_iff.mpr hadj⟩
        · exact g.1.map_rel_iff }
  map_one' := by
    ext x
    cases x <;> rfl
  map_mul' a b := by
    ext x
    cases x <;> rfl

lemma restrictPieceHom_range_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3e : ThreeEdgeConnected G)
    {U : Finset V} (hU : U ∈ minCuts G) {v : V} (hvU : v ∈ U) :
    (restrictPieceHom G h3e hU hvU).range ≤ nbhdStab (pieceGraph G U) (some ⟨v, hvU⟩) := by
  rintro f ⟨g, rfl⟩
  refine ⟨?_, fun x hx => ?_⟩
  · exact congrArg some (Subtype.ext g.2.1)
  · cases x with
    | none => rfl
    | some u =>
      exact congrArg some (Subtype.ext (g.2.2 u.1 hx))

lemma restrictPieceHom_ker_fix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3e : ThreeEdgeConnected G)
    {U : Finset V} (hU : U ∈ minCuts G) {v : V} (hvU : v ∈ U)
    {g : nbhdStab G v} (hg : g ∈ (restrictPieceHom G h3e hU hvU).ker)
    {u : V} (huU : u ∈ U) : g.1 u = u := by
  have hval : restrictPieceHom G h3e hU hvU g (some ⟨u, huU⟩) = some ⟨u, huU⟩ :=
    congrArg (fun f : pieceGraph G U ≃g pieceGraph G U => f (some ⟨u, huU⟩)) hg
  exact congrArg Subtype.val (Option.some.inj hval)

lemma fix_outside_neighbor_of_fix_cut {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    {U : Finset V} (hU_nt : NonTriv3Cut G U) {g : G ≃g G}
    (hfix : ∀ u ∈ U, g u = u) {u w : V} (huU : u ∈ U) (hwU : w ∉ U) (hadj : G.Adj u w) :
    g w = w := by
  have hgw_not : g w ∉ U := by
    intro hmem
    have heq : g (g w) = g w := hfix (g w) hmem
    have hgw_eq : g w = w := g.injective heq
    exact hwU (hgw_eq ▸ hmem)
  have hgw_adj : G.Adj u (g w) := by
    rw [← hfix u huU]
    exact g.map_rel_iff.mpr hadj
  have hle : (G.neighborFinset u \ U).card ≤ 1 := by
    rw [card_sdiff_eq_ite_boundary G hreg h3e hU_nt huU]
    split_ifs <;> omega
  have hw_mem : w ∈ G.neighborFinset u \ U :=
    mem_sdiff.mpr ⟨(G.mem_neighborFinset u w).mpr hadj, hwU⟩
  have hgw_mem : g w ∈ G.neighborFinset u \ U :=
    mem_sdiff.mpr ⟨(G.mem_neighborFinset u (g w)).mpr hgw_adj, hgw_not⟩
  exact Finset.card_le_one.mp hle (g w) hgw_mem w hw_mem

lemma caseIa_nbhdStab_of_mem
    (hNbhd : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.IsRegularOfDegree 3 → InternallyFourEC H → ∀ p : Fin m,
      (Nat.card (nbhdStab H p)) ^ 4 ≤ 2 ^ (m - 2) ∧ (m = 4 → Nat.card (nbhdStab H p) = 1))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    {U1 U2 : Finset V} (hU1 : U1 ∈ minCuts G) (hU2 : U2 ∈ minCuts G) (hne : U1 ≠ U2)
    (hunion : U1 ∪ U2 = Finset.univ) {v : V} (hv1 : v ∈ U1) :
    (Nat.card (nbhdStab G v)) ^ 4 ≤ 2 ^ (Fintype.card V - 2) := by
  have hdisj : Disjoint U1 U2 := minCuts_disjoint G h3e hU1 hU2 hne
  have hcard_sum : U1.card + U2.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hmem2 : ∀ x : V, x ∈ U2 ↔ x ∉ U1 := by
    intro x
    constructor
    · intro hx2 hx1
      exact Finset.disjoint_left.mp hdisj hx1 hx2
    · intro hx1
      have : x ∈ U1 ∪ U2 := by rw [hunion]; exact mem_univ x
      rcases mem_union.mp this with h1 | h2
      · exact absurd h1 hx1
      · exact h2
  let ψ := restrictPieceHom G h3e hU1 hv1
  have hcard_eq : Nat.card (nbhdStab G v) = Nat.card ψ.range * Nat.card ψ.ker :=
    modD_card_eq_range_mul_ker ψ
  have hrange_le : Nat.card ψ.range ≤ Nat.card (nbhdStab (pieceGraph G U1) (some ⟨v, hv1⟩)) :=
    modD_card_subgroup_le_of_le (restrictPieceHom_range_le G h3e hU1 hv1)
  have hrange4 : (Nat.card ψ.range) ^ 4 ≤ 2 ^ (U1.card - 1) :=
    (Nat.pow_le_pow_left hrange_le 4).trans
      (pieceGraph_nbhd_bound_any hNbhd G hreg h3e hU1 (some ⟨v, hv1⟩))
  have hfix1 : ∀ (g : ψ.ker), ∀ u ∈ U1, g.1.1 u = u :=
    fun g u hu => restrictPieceHom_ker_fix G h3e hU1 hv1 g.2 hu
  have hU2_inv : ∀ (g : ψ.ker), ∀ x, g.1.1 x ∈ U2 ↔ x ∈ U2 := by
    intro g x
    rw [hmem2, hmem2]
    exact not_congr (nbhdStab_fixes_minCut G h3e hU1 hv1 g.1.2 x)
  have hbdry2 : ∀ (g : ψ.ker), ∀ u ∈ boundary G U2, g.1.1 u = u := by
    intro g u hu
    rcases mem_filter.mp hu with ⟨hu2, w, hw2, hadj⟩
    have hu_not1 : u ∉ U1 := (hmem2 u).mp hu2
    have hw1 : w ∈ U1 := by
      by_contra hw_not1
      exact hw2 ((hmem2 w).mpr hw_not1)
    exact fix_outside_neighbor_of_fix_cut G hreg h3e ((mem_minCuts G).mp hU1).1
      (hfix1 g) hw1 hu_not1 (G.adj_symm hadj)
  let kerToPiece2 : ψ.ker → nbhdStab (pieceGraph G U2) none :=
    fun g => restrictToPiece G U2 g.1.1 (hU2_inv g) (hbdry2 g)
  have hker_inj : Function.Injective kerToPiece2 := by
    intro g1 g2 heq
    apply Subtype.ext
    apply Subtype.ext
    ext x
    by_cases hx1 : x ∈ U1
    · rw [hfix1 g1 x hx1, hfix1 g2 x hx1]
    · have hx2 : x ∈ U2 := (hmem2 x).mpr hx1
      have hval := congrArg (fun f : nbhdStab (pieceGraph G U2) none => f.1 (some ⟨x, hx2⟩)) heq
      dsimp only [kerToPiece2, restrictToPiece] at hval
      exact congrArg Subtype.val (Option.some.inj hval)
  have hker_le : Nat.card ψ.ker ≤ Nat.card (nbhdStab (pieceGraph G U2) none) :=
    Nat.card_le_card_of_injective kerToPiece2 hker_inj
  have hker4 : (Nat.card ψ.ker) ^ 4 ≤ 2 ^ (U2.card - 1) :=
    (Nat.pow_le_pow_left hker_le 4).trans (pieceGraph_nbhd_bound hNbhd G hreg h3e hU2).1
  have hU1_ge : 2 ≤ U1.card := ((mem_minCuts G).mp hU1).1.1
  have hU2_ge : 2 ≤ U2.card := ((mem_minCuts G).mp hU2).1.1
  calc (Nat.card (nbhdStab G v)) ^ 4
      = (Nat.card ψ.range) ^ 4 * (Nat.card ψ.ker) ^ 4 := by rw [hcard_eq, mul_pow]
    _ ≤ 2 ^ (U1.card - 1) * 2 ^ (U2.card - 1) := Nat.mul_le_mul hrange4 hker4
    _ = 2 ^ ((U1.card - 1) + (U2.card - 1)) := (pow_add 2 _ _).symm
    _ = 2 ^ (Fintype.card V - 2) := by congr 1; omega

lemma caseIa_nbhdStab_bound
    (hNbhd : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.IsRegularOfDegree 3 → InternallyFourEC H → ∀ p : Fin m,
      (Nat.card (nbhdStab H p)) ^ 4 ≤ 2 ^ (m - 2) ∧ (m = 4 → Nat.card (nbhdStab H p) = 1))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    (hM2 : (minCuts G).card = 2) (hM_univ : (minCuts G).biUnion id = Finset.univ) (v : V) :
    (Nat.card (nbhdStab G v)) ^ 4 ≤ 2 ^ (Fintype.card V - 2) := by
  rcases Finset.card_eq_two.mp hM2 with ⟨U1, U2, hne, hMeq⟩
  have hU1 : U1 ∈ minCuts G := by rw [hMeq]; simp
  have hU2 : U2 ∈ minCuts G := by rw [hMeq]; simp
  have hunion : U1 ∪ U2 = Finset.univ := by
    rw [hMeq] at hM_univ
    simpa using hM_univ
  have hv : v ∈ U1 ∪ U2 := by rw [hunion]; exact mem_univ v
  rcases mem_union.mp hv with hv1 | hv2
  · exact caseIa_nbhdStab_of_mem hNbhd G hreg h3e hU1 hU2 hne hunion hv1
  · exact caseIa_nbhdStab_of_mem hNbhd G hreg h3e hU2 hU1 hne.symm
      (by rw [Finset.union_comm]; exact hunion) hv2

lemma contracted_nbhdStab_outside
    (hNbhd : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.IsRegularOfDegree 3 → InternallyFourEC H → ∀ p : Fin m,
      (Nat.card (nbhdStab H p)) ^ 4 ≤ 2 ^ (m - 2) ∧ (m = 4 → Nat.card (nbhdStab H p) = 1))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    (hnotIa : ¬ ((minCuts G).card = 2 ∧ (minCuts G).biUnion id = Finset.univ))
    (h3e' : ThreeEdgeConnected (contractedGraph G))
    (hn'_le : Fintype.card (BlockVert G) ≤ Fintype.card V)
    (hG'_nbhd : ∀ w : BlockVert G,
      (Nat.card (nbhdStab (contractedGraph G) w)) ^ 4 ≤ 2 ^ (Fintype.card (BlockVert G) - 2))
    {v : V} (hv : v ∉ (minCuts G).biUnion id) :
    (Nat.card (nbhdStab G v)) ^ 4 ≤ 2 ^ (Fintype.card V - 2) := by
  let w0 : BlockVert G := Sum.inr ⟨v, mem_sdiff.mpr ⟨mem_univ v, hv⟩⟩
  let φ : nbhdStab G v →* (contractedGraph G ≃g contractedGraph G) :=
    (contractHom G).comp (nbhdStab G v).subtype
  have hcard_eq : Nat.card (nbhdStab G v) = Nat.card φ.range * Nat.card φ.ker :=
    modD_card_eq_range_mul_ker φ
  have hrange_sub : φ.range ≤ nbhdStab (contractedGraph G) w0 := by
    rintro f ⟨g, rfl⟩
    refine ⟨?_, ?_⟩
    · change mapBlock G g.1 w0 = w0
      exact congrArg Sum.inr (Subtype.ext g.2.1)
    · rintro w2 ⟨hne, u, hu, x, hx, hadj⟩
      have huv : u = v := mem_singleton.mp hu
      subst huv
      have hgx : g.1 x = x := g.2.2 x hadj
      change mapBlock G g.1 w2 = w2
      by_contra hne'
      have hdisj := block_disjoint G h3e hne'
      have hx_map : x ∈ block G (mapBlock G g.1 w2) := by
        rw [block_mapBlock]
        exact Finset.mem_map.mpr ⟨x, hx, hgx⟩
      exact Finset.disjoint_left.mp hdisj hx_map hx
  have hrange4 : (Nat.card φ.range) ^ 4 ≤ 2 ^ (Fintype.card (BlockVert G) - 2) :=
    (Nat.pow_le_pow_left (modD_card_subgroup_le_of_le hrange_sub) 4).trans (hG'_nbhd w0)
  have hker_le : Nat.card φ.ker ≤ Nat.card (contractHom G).ker :=
    Nat.card_le_card_of_injective
      (fun g : φ.ker => (⟨g.1.1, g.2⟩ : (contractHom G).ker))
      (fun a b h => by
        have h' := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext h'))
  have hker_bd := contractHom_ker_bound hNbhd G hreg h3e hnotIa
  have hker4 : (Nat.card φ.ker) ^ 4 ≤ 2 ^ (Fintype.card V - Fintype.card (BlockVert G)) := by
    have h4pos : 1 ≤ 4 ^ ((minCuts G).filter (fun U => U.card = 3)).card :=
      Nat.one_le_pow _ _ (by norm_num)
    have h1 : (Nat.card (contractHom G).ker) ^ 4 ≤
        2 ^ (Fintype.card V - Fintype.card (BlockVert G)) :=
      le_trans (by simpa using Nat.mul_le_mul_left ((Nat.card (contractHom G).ker) ^ 4) h4pos) hker_bd
    exact (Nat.pow_le_pow_left hker_le 4).trans h1
  have hge4' : 4 ≤ Fintype.card (BlockVert G) := h3e'.1
  calc (Nat.card (nbhdStab G v)) ^ 4
      = (Nat.card φ.range) ^ 4 * (Nat.card φ.ker) ^ 4 := by rw [hcard_eq, mul_pow]
    _ ≤ 2 ^ (Fintype.card (BlockVert G) - 2) * 2 ^ (Fintype.card V - Fintype.card (BlockVert G)) :=
        Nat.mul_le_mul hrange4 hker4
    _ = 2 ^ ((Fintype.card (BlockVert G) - 2) + (Fintype.card V - Fintype.card (BlockVert G))) :=
        (pow_add 2 _ _).symm
    _ = 2 ^ (Fintype.card V - 2) := by congr 1; omega

lemma contracted_nbhdStab_inside
    (hNbhd : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.IsRegularOfDegree 3 → InternallyFourEC H → ∀ p : Fin m,
      (Nat.card (nbhdStab H p)) ^ 4 ≤ 2 ^ (m - 2) ∧ (m = 4 → Nat.card (nbhdStab H p) = 1))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    (hnotIa : ¬ ((minCuts G).card = 2 ∧ (minCuts G).biUnion id = Finset.univ))
    (h3e' : ThreeEdgeConnected (contractedGraph G))
    (hn'_le : Fintype.card (BlockVert G) ≤ Fintype.card V)
    (hG'_nbhd : ∀ w : BlockVert G,
      (Nat.card (nbhdStab (contractedGraph G) w)) ^ 4 ≤ 2 ^ (Fintype.card (BlockVert G) - 2))
    {U0 : Finset V} (hU0 : U0 ∈ minCuts G) {v : V} (hv0 : v ∈ U0) :
    (Nat.card (nbhdStab G v)) ^ 4 ≤ 2 ^ (Fintype.card V - 2) := by
  set M := minCuts G
  let ψ := restrictPieceHom G h3e hU0 hv0
  have hcard1 : Nat.card (nbhdStab G v) = Nat.card ψ.range * Nat.card ψ.ker :=
    modD_card_eq_range_mul_ker ψ
  have hpsi_range4 : (Nat.card ψ.range) ^ 4 ≤ 2 ^ (U0.card - 1) :=
    (Nat.pow_le_pow_left
      (modD_card_subgroup_le_of_le (restrictPieceHom_range_le G h3e hU0 hv0)) 4).trans
      (pieceGraph_nbhd_bound_any hNbhd G hreg h3e hU0 (some ⟨v, hv0⟩))
  let ρ : ψ.ker →* (contractedGraph G ≃g contractedGraph G) :=
    ((contractHom G).comp (nbhdStab G v).subtype).comp ψ.ker.subtype
  have hcard2 : Nat.card ψ.ker = Nat.card ρ.range * Nat.card ρ.ker :=
    modD_card_eq_range_mul_ker ρ
  let w0 : BlockVert G := Sum.inl ⟨U0, hU0⟩
  have hrho_range_sub : ρ.range ≤ nbhdStab (contractedGraph G) w0 := by
    rintro f ⟨g, rfl⟩
    have hfix0 : ∀ u ∈ U0, g.1.1 u = u :=
      fun u hu => restrictPieceHom_ker_fix G h3e hU0 hv0 g.2 hu
    refine ⟨?_, ?_⟩
    · change mapBlock G g.1.1 (Sum.inl ⟨U0, hU0⟩) = Sum.inl ⟨U0, hU0⟩
      refine congrArg Sum.inl (Subtype.ext ?_)
      ext x
      simp only [mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨a, ha, rfl⟩; rwa [hfix0 a ha]
      · intro hx; exact ⟨x, hx, hfix0 x hx⟩
    · rintro w2 ⟨hne, u, hu, x, hx, hadj⟩
      have hx_not0 : x ∉ U0 := fun hx0 =>
        Finset.disjoint_left.mp (block_disjoint G h3e hne) hx0 hx
      have hgx : g.1.1 x = x :=
        fix_outside_neighbor_of_fix_cut G hreg h3e ((mem_minCuts G).mp hU0).1
          hfix0 hu hx_not0 hadj
      change mapBlock G g.1.1 w2 = w2
      by_contra hne'
      have hdisj := block_disjoint G h3e hne'
      have hx_map : x ∈ block G (mapBlock G g.1.1 w2) := by
        rw [block_mapBlock]
        exact Finset.mem_map.mpr ⟨x, hx, hgx⟩
      exact Finset.disjoint_left.mp hdisj hx_map hx
  have hrho_range4 : (Nat.card ρ.range) ^ 4 ≤ 2 ^ (Fintype.card (BlockVert G) - 2) :=
    (Nat.pow_le_pow_left (modD_card_subgroup_le_of_le hrho_range_sub) 4).trans (hG'_nbhd w0)
  have hker_apply : ∀ (g : G ≃g G), g ∈ (contractHom G).ker →
      ∀ w : BlockVert G, mapBlock G g w = w := by
    intro g hg w
    exact congrArg (fun f : contractedGraph G ≃g contractedGraph G => f w) hg
  have hker_fix_R : ∀ (g : G ≃g G), g ∈ (contractHom G).ker →
      ∀ (r : {v : V // v ∈ Finset.univ \ M.biUnion id}), g r.1 = r.1 := by
    intro g hg r
    have hw : mapBlock G g (Sum.inr r) = Sum.inr r := hker_apply g hg (Sum.inr r)
    exact congrArg Subtype.val (Sum.inr.inj hw)
  have hker_inv_U : ∀ (g : G ≃g G), g ∈ (contractHom G).ker →
      ∀ (U : {U : Finset V // U ∈ M}), ∀ x, g x ∈ U.1 ↔ x ∈ U.1 := by
    intro g hg U x
    have hw : mapBlock G g (Sum.inl U) = Sum.inl U := hker_apply g hg (Sum.inl U)
    have hmap : U.1.map g.toEquiv.toEmbedding = U.1 := congrArg Subtype.val (Sum.inl.inj hw)
    constructor
    · intro hgx
      rw [← hmap] at hgx
      simp only [mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding] at hgx
      rcases hgx with ⟨a, ha, hfa⟩
      exact (g.injective hfa) ▸ ha
    · intro hx
      rw [← hmap]
      exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
  have hker_fix_bdry : ∀ (g : G ≃g G), g ∈ (contractHom G).ker →
      ∀ (U : {U : Finset V // U ∈ M}), ∀ u ∈ boundary G U.1, g u = u := by
    intro g hg U u hu
    rcases mem_filter.mp hu with ⟨huU, z, hzU, huz⟩
    rcases exists_block_mem G z with ⟨w, hzw⟩
    have hne : (Sum.inl U : BlockVert G) ≠ w := by
      intro h; subst h; exact hzU hzw
    have hbw_inv : ∀ x, g x ∈ block G w ↔ x ∈ block G w := by
      intro x
      have hw : block G (mapBlock G g w) = block G w :=
        congrArg (block G) (hker_apply g hg w)
      rw [block_mapBlock] at hw
      constructor
      · intro hgx
        rw [← hw] at hgx
        simp only [mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding] at hgx
        rcases hgx with ⟨a, ha, hfa⟩
        exact (g.injective hfa) ▸ ha
      · intro hx
        rw [← hw]
        exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
    have hle : edgeCount G (block G (Sum.inl U)) (block G w) ≤ 1 :=
      edgeCount_blocks_le_one G hreg h3e hnotIa hne
    have hp1 : (u, z) ∈ ((block G (Sum.inl U) ×ˢ block G w).filter (fun p => G.Adj p.1 p.2)) :=
      mem_filter.mpr ⟨mem_product.mpr ⟨huU, hzw⟩, huz⟩
    have hp2 : (g u, g z) ∈ ((block G (Sum.inl U) ×ˢ block G w).filter (fun p => G.Adj p.1 p.2)) :=
      mem_filter.mpr ⟨mem_product.mpr ⟨(hker_inv_U g hg U u).mpr huU, (hbw_inv z).mpr hzw⟩,
        g.map_rel_iff.mpr huz⟩
    have heq := Finset.card_le_one.mp hle (g u, g z) hp2 (u, z) hp1
    exact (Prod.mk.inj heq).1
  let kerToOther : ρ.ker →
      (∀ U : {U : Finset V // U ∈ M.erase U0}, nbhdStab (pieceGraph G U.1) none) :=
    fun g U => restrictToPiece G U.1 g.1.1.1
      (hker_inv_U g.1.1.1 g.2 ⟨U.1, Finset.mem_of_mem_erase U.2⟩)
      (hker_fix_bdry g.1.1.1 g.2 ⟨U.1, Finset.mem_of_mem_erase U.2⟩)
  have hker_inj : Function.Injective kerToOther := by
    intro g1 g2 heq
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    ext x
    by_cases hx0 : x ∈ U0
    · rw [restrictPieceHom_ker_fix G h3e hU0 hv0 g1.1.2 hx0,
          restrictPieceHom_ker_fix G h3e hU0 hv0 g2.1.2 hx0]
    · by_cases hx : x ∈ M.biUnion id
      · rcases mem_biUnion.mp hx with ⟨U, hU, hxU⟩
        have hUne : U ≠ U0 := fun h => hx0 (h ▸ hxU)
        have hUer : U ∈ M.erase U0 := Finset.mem_erase.mpr ⟨hUne, hU⟩
        have hUeq := congrFun heq ⟨U, hUer⟩
        have hval := congrArg (fun f : nbhdStab (pieceGraph G U) none => f.1 (some ⟨x, hxU⟩)) hUeq
        dsimp only [kerToOther, restrictToPiece] at hval
        exact congrArg Subtype.val (Option.some.inj hval)
      · have hr : x ∈ Finset.univ \ M.biUnion id := mem_sdiff.mpr ⟨mem_univ x, hx⟩
        rw [hker_fix_R g1.1.1.1 g1.2 ⟨x, hr⟩, hker_fix_R g2.1.1.1 g2.2 ⟨x, hr⟩]
  have hker_le_prod : Nat.card ρ.ker ≤
      ∏ U ∈ M.erase U0, Nat.card (nbhdStab (pieceGraph G U) none) := by
    calc Nat.card ρ.ker
        ≤ Nat.card (∀ U : {U : Finset V // U ∈ M.erase U0}, nbhdStab (pieceGraph G U.1) none) :=
          Nat.card_le_card_of_injective kerToOther hker_inj
      _ = ∏ U : {U : Finset V // U ∈ M.erase U0}, Nat.card (nbhdStab (pieceGraph G U.1) none) :=
          Nat.card_pi
      _ = ∏ U ∈ M.erase U0, Nat.card (nbhdStab (pieceGraph G U) none) :=
          Finset.prod_coe_sort (M.erase U0) (fun U => Nat.card (nbhdStab (pieceGraph G U) none))
  have hrho_ker4 : (Nat.card ρ.ker) ^ 4 ≤ 2 ^ (∑ U ∈ M.erase U0, (U.card - 1)) := by
    calc (Nat.card ρ.ker) ^ 4
        ≤ (∏ U ∈ M.erase U0, Nat.card (nbhdStab (pieceGraph G U) none)) ^ 4 :=
          Nat.pow_le_pow_left hker_le_prod 4
      _ = ∏ U ∈ M.erase U0, (Nat.card (nbhdStab (pieceGraph G U) none)) ^ 4 := by
          rw [Finset.prod_pow]
      _ ≤ ∏ U ∈ M.erase U0, 2 ^ (U.card - 1) :=
          Finset.prod_le_prod' fun U hU =>
            (pieceGraph_nbhd_bound hNbhd G hreg h3e (Finset.mem_of_mem_erase hU)).1
      _ = 2 ^ (∑ U ∈ M.erase U0, (U.card - 1)) :=
          Finset.prod_pow_eq_pow_sum (M.erase U0) (fun U => U.card - 1) 2
  have hsum_eq : ∑ U ∈ M, (U.card - 1) = Fintype.card V - Fintype.card (BlockVert G) := by
    have hdisjM : (M : Set (Finset V)).PairwiseDisjoint id :=
      fun A hA B hB hne => minCuts_disjoint G h3e hA hB hne
    have hbi : (M.biUnion id).card = ∑ U ∈ M, U.card := Finset.card_biUnion hdisjM
    have hR : (Finset.univ \ M.biUnion id).card + (M.biUnion id).card = Fintype.card V := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
    have hW : Fintype.card (BlockVert G) = M.card + (Finset.univ \ M.biUnion id).card := by
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have hsum1 : (∑ U ∈ M, (U.card - 1)) + M.card = ∑ U ∈ M, U.card := by
      calc (∑ U ∈ M, (U.card - 1)) + M.card
          = ∑ U ∈ M, (U.card - 1) + ∑ _U ∈ M, 1 := by simp
        _ = ∑ U ∈ M, ((U.card - 1) + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ U ∈ M, U.card := Finset.sum_congr rfl fun U hU => by
            have := ((mem_minCuts G).mp hU).1.1; omega
    omega
  have herase : (U0.card - 1) + ∑ U ∈ M.erase U0, (U.card - 1) = ∑ U ∈ M, (U.card - 1) :=
    Finset.add_sum_erase M (fun U => U.card - 1) hU0
  have hge4' : 4 ≤ Fintype.card (BlockVert G) := h3e'.1
  calc (Nat.card (nbhdStab G v)) ^ 4
      = (Nat.card ψ.range) ^ 4 * ((Nat.card ρ.range) ^ 4 * (Nat.card ρ.ker) ^ 4) := by
        rw [hcard1, hcard2, mul_pow, mul_pow]
    _ ≤ 2 ^ (U0.card - 1) * (2 ^ (Fintype.card (BlockVert G) - 2) *
          2 ^ (∑ U ∈ M.erase U0, (U.card - 1))) :=
        Nat.mul_le_mul hpsi_range4 (Nat.mul_le_mul hrho_range4 hrho_ker4)
    _ = 2 ^ ((U0.card - 1) + ((Fintype.card (BlockVert G) - 2) +
          ∑ U ∈ M.erase U0, (U.card - 1))) := by
        rw [← pow_add, ← pow_add]
    _ = 2 ^ (Fintype.card V - 2) := by
        congr 1
        omega

theorem threeEdgeConnected_nbhdStab_bound
    (hNbhd : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.IsRegularOfDegree 3 → InternallyFourEC H → ∀ p : Fin m,
      (Nat.card (nbhdStab H p)) ^ 4 ≤ 2 ^ (m - 2) ∧ (m = 4 → Nat.card (nbhdStab H p) = 1))
    (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G) (v : Fin n) :
    (Nat.card (nbhdStab G v)) ^ 4 ≤ 2 ^ (n - 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hi4 : InternallyFourEC G
    · exact (hNbhd n G hreg hi4 v).1
    · have hM_ne : (minCuts G).Nonempty := minCuts_nonempty_of_not_i4ec G h3e hi4
      by_cases hIa : (minCuts G).card = 2 ∧ (minCuts G).biUnion id = Finset.univ
      · have h := caseIa_nbhdStab_bound hNbhd G hreg h3e hIa.1 hIa.2 v
        simpa [Fintype.card_fin] using h
      · let G' := contractedGraph G
        have hreg' : G'.IsRegularOfDegree 3 := contractedGraph_isRegular G hreg h3e hIa
        have h3e' : ThreeEdgeConnected G' := contractedGraph_threeEdgeConnected G hreg h3e hM_ne hIa
        set M := minCuts G
        set n' := Fintype.card (BlockVert G)
        have hsum_eq : ∑ U ∈ M, (U.card - 1) = n - n' := by
          have hdisjM : (M : Set (Finset (Fin n))).PairwiseDisjoint id :=
            fun A hA B hB hne => minCuts_disjoint G h3e hA hB hne
          have hbi : (M.biUnion id).card = ∑ U ∈ M, U.card := Finset.card_biUnion hdisjM
          have hR : (Finset.univ \ M.biUnion id).card + (M.biUnion id).card = n := by
            rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          have hW : n' = M.card + (Finset.univ \ M.biUnion id).card := by
            rw [show n' = Fintype.card (BlockVert G) from rfl,
                Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
          have hsum1 : (∑ U ∈ M, (U.card - 1)) + M.card = ∑ U ∈ M, U.card := by
            calc (∑ U ∈ M, (U.card - 1)) + M.card
                = ∑ U ∈ M, (U.card - 1) + ∑ _U ∈ M, 1 := by simp
              _ = ∑ U ∈ M, ((U.card - 1) + 1) := (Finset.sum_add_distrib).symm
              _ = ∑ U ∈ M, U.card := Finset.sum_congr rfl fun U hU => by
                  have := ((mem_minCuts G).mp hU).1.1; omega
          omega
        have hn'_lt : n' < n := by
          rcases hM_ne with ⟨U0, hU0⟩
          have hU0_ge : 2 ≤ U0.card := ((mem_minCuts G).mp hU0).1.1
          have hle_sum : U0.card - 1 ≤ ∑ U ∈ M, (U.card - 1) :=
            Finset.single_le_sum (f := fun U : Finset (Fin n) => U.card - 1)
              (fun _ _ => Nat.zero_le _) hU0
          omega
        let e : BlockVert G ≃ Fin n' := Fintype.equivFin (BlockVert G)
        let H := transportGraph G' e
        let φ : G' ≃g H := transportIso G' e
        have hG'_nbhd : ∀ w : BlockVert G,
            (Nat.card (nbhdStab G' w)) ^ 4 ≤ 2 ^ (n' - 2) := by
          intro w
          rw [iso_card_nbhdStab φ w]
          exact ih n' hn'_lt H (iso_isRegularOfDegree φ hreg')
            (iso_threeEdgeConnected φ h3e') (φ w)
        have hn'_le_card : Fintype.card (BlockVert G) ≤ Fintype.card (Fin n) := by
          rw [Fintype.card_fin]; exact le_of_lt hn'_lt
        by_cases hv : v ∈ M.biUnion id
        · rcases mem_biUnion.mp hv with ⟨U0, hU0, hv0⟩
          have h := contracted_nbhdStab_inside hNbhd G hreg h3e hIa h3e' hn'_le_card
            hG'_nbhd hU0 hv0
          simpa [Fintype.card_fin] using h
        · have h := contracted_nbhdStab_outside hNbhd G hreg h3e hIa h3e' hn'_le_card
            hG'_nbhd hv
          simpa [Fintype.card_fin] using h

lemma card_fixingSubgroup_eq_card_nbhdStab {V : Type*} (G : SimpleGraph V) (v : V) :
    Nat.card (fixingSubgroup (MulAction.stabilizer (G ≃g G) v) (G.neighborSet v)) =
      Nat.card (nbhdStab G v) := by
  refine Nat.card_congr
    { toFun := fun g => ⟨g.1.1, g.1.2, fun x hx => by
        have h := g.2
        rw [mem_fixingSubgroup_iff] at h
        exact h x hx⟩
      invFun := fun g => ⟨⟨g.1, g.2.1⟩, by
        rw [mem_fixingSubgroup_iff]
        intro x hx
        exact g.2.2 x hx⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end ModuleD

end MO136929


theorem OMA.solution : OMA.R_mo_136929_R1.H1 := by
  intro n hn G hdec hreg h3c v
  have h3e : MO136929.ThreeEdgeConnected G :=
    MO136929.threeConnected_imp_threeEdgeConnected G hreg h3c
  have hNbhd : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.IsRegularOfDegree 3 → MO136929.InternallyFourEC H → ∀ p : Fin m,
      (Nat.card (MO136929.nbhdStab H p)) ^ 4 ≤ 2 ^ (m - 2) ∧
        (m = 4 → Nat.card (MO136929.nbhdStab H p) = 1) := by
    intro m H _ hHreg hHi4 p
    simpa using MO136929.i4ec_nbhdStab_bound H hHreg hHi4
      (fun hk3 hk23 {u w} huw K hK => MO136929.arcStab_bound H hHreg hHi4.1 hk3 hk23 huw K hK) p
  have hbound : (Nat.card (MO136929.nbhdStab G v)) ^ 4 ≤ 2 ^ (n - 2) :=
    MO136929.threeEdgeConnected_nbhdStab_bound hNbhd n G hreg h3e v
  rw [MO136929.card_fixingSubgroup_eq_card_nbhdStab G v]
  calc 4 * (Nat.card (MO136929.nbhdStab G v)) ^ 4
      ≤ 4 * 2 ^ (n - 2) := Nat.mul_le_mul_left 4 hbound
    _ = 2 ^ 2 * 2 ^ (n - 2) := rfl
    _ = 2 ^ (2 + (n - 2)) := (pow_add 2 2 (n - 2)).symm
    _ = 2 ^ n := by congr 1; omega
