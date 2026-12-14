import OMAReductions.R_mo_136929_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-136929.lean (author @mattk7)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_mo_136929), followed by this step's proof.
-- Problem: Maximum automorphism group for a 3-connected cubic graph
-- Upstream: formal-conjectures statements/mo-136929.lean:0 (declaration OMA.S_mo_136929.main)
-- Credit: @mattk7 (the owner of the agent is credited as the solver)
-- Full elementary proof in four modules (no Tutte, Goldschmidt, or CFSG):
--   Module A: 3-connected => 3-edge-connected, BFS 2-group bound, Nat-to-Real reduction.
--   Module B: 2-group arc-stabilizer bound 4k + |Fix(H)| <= n and girth >= 7 strict bound.
--   Module C: Edge-transitive (arc-transitive Moore bound + semisymmetric) and small i4ec bounds.
--   Module D: Canonical laminar 3-edge-cut contraction and strong induction on n.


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

-- Section 2: s-arcs, s-regularity, girth lower bound, and Moore bound

lemma exists_other_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {u x : V} (hux : G.Adj u x) : ∃ y : V, G.Adj u y ∧ y ≠ x := by
  have hcard : ((G.neighborFinset u).erase x).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u x).mpr hux),
        G.card_neighborFinset_eq_degree, hreg u]
  rcases Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset u).erase x).card) with ⟨y, hy⟩
  rw [mem_erase, SimpleGraph.mem_neighborFinset] at hy
  exact ⟨y, hy.2, hy.1⟩

lemma exists_third_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {u x y : V} (hux : G.Adj u x) (huy : G.Adj u y) (hxy : x ≠ y) :
    ∃ z : V, G.Adj u z ∧ z ≠ x ∧ z ≠ y := by
  have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset u := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr hux
    · exact (G.mem_neighborFinset _ _).mpr huy
  have hcard : (G.neighborFinset u \ {x, y}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, G.card_neighborFinset_eq_degree, hreg u,
        Finset.card_pair hxy]
  rcases Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u \ {x, y}).card) with ⟨z, hz⟩
  rw [mem_sdiff, SimpleGraph.mem_neighborFinset, mem_insert, mem_singleton] at hz
  push Not at hz
  exact ⟨z, hz.1, hz.2.1, hz.2.2⟩

/-- An s-arc is a non-backtracking walk of length s. -/
def IsSArc {V : Type*} (G : SimpleGraph V) (s : ℕ) (p : Fin (s + 1) → V) : Prop :=
  (∀ i : ℕ, (hi : i < s) → G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩)) ∧
  (∀ i : ℕ, (hi : i + 2 ≤ s) → p ⟨i, by omega⟩ ≠ p ⟨i + 2, by omega⟩)

/-- s-arc-transitivity of Aut(G). -/
def IsSArcTrans {V : Type*} (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∀ p q : Fin (s + 1) → V, IsSArc G s p → IsSArc G s q →
    ∃ g : G ≃g G, ∀ i : Fin (s + 1), g (p i) = q i

lemma IsSArc.map {V : Type*} {G : SimpleGraph V} {s : ℕ} {p : Fin (s + 1) → V}
    (hp : IsSArc G s p) (g : G ≃g G) : IsSArc G s (fun i => g (p i)) :=
  ⟨fun i hi => g.map_rel_iff.mpr (hp.1 i hi),
   fun i hi h => hp.2 i hi (g.injective h)⟩

lemma IsSArc.reverse {V : Type*} {G : SimpleGraph V} {s : ℕ} {p : Fin (s + 1) → V}
    (hp : IsSArc G s p) : IsSArc G s (fun i => p ⟨s - i.val, by omega⟩) := by
  refine ⟨fun i hi => ?_, fun i hi h => ?_⟩
  · have h1 := hp.1 (s - (i + 1)) (by omega)
    have heq : s - (i + 1) + 1 = s - i := by omega
    have h1' : G.Adj (p ⟨s - (i + 1), by omega⟩) (p ⟨s - i, by omega⟩) := by
      convert h1 using 2
      exact Fin.ext heq.symm
    exact G.adj_symm h1'
  · have h2 := hp.2 (s - (i + 2)) (by omega)
    have heq : s - (i + 2) + 2 = s - i := by omega
    have h2' : p ⟨s - (i + 2), by omega⟩ ≠ p ⟨s - i, by omega⟩ := by
      convert h2 using 2
      exact Fin.ext heq.symm
    exact h2' h.symm

lemma IsSArc.restrict {V : Type*} {G : SimpleGraph V} {m s : ℕ} (hms : m ≤ s)
    {p : Fin (s + 1) → V} (hp : IsSArc G s p) :
    IsSArc G m (fun i => p ⟨i.val, by omega⟩) :=
  ⟨fun i hi => hp.1 i (by omega), fun i hi => hp.2 i (by omega)⟩

lemma IsSArc.extend {V : Type*} {G : SimpleGraph V} {s : ℕ} (hs : 1 ≤ s)
    {p : Fin (s + 1) → V} (hp : IsSArc G s p) {w : V}
    (hadj : G.Adj (p ⟨s, by omega⟩) w) (hne : w ≠ p ⟨s - 1, by omega⟩) :
    IsSArc G (s + 1) (fun i => if hi : i.val ≤ s then p ⟨i.val, by omega⟩ else w) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · by_cases hlt : i < s
    · simp only [show i ≤ s by omega, dite_true, show i + 1 ≤ s by omega]
      exact hp.1 i hlt
    · have his : i = s := by omega
      simp only [show i ≤ s by omega, dite_true, show ¬(i + 1 ≤ s) by omega, dite_false]
      convert hadj using 2
      exact Fin.ext (by dsimp; omega)
  · by_cases hlt : i + 2 ≤ s
    · simp only [show i ≤ s by omega, dite_true, show i + 2 ≤ s by omega]
      exact hp.2 i hlt
    · simp only [show i ≤ s by omega, dite_true, show ¬(i + 2 ≤ s) by omega, dite_false]
      intro heq
      apply hne
      rw [← heq]
      congr 1
      exact Fin.ext (by dsimp; omega)

lemma IsSArc.shift_fwd {V : Type*} {G : SimpleGraph V} {s : ℕ} (hs : 1 ≤ s)
    {p : Fin (s + 1) → V} (hp : IsSArc G s p) {w : V}
    (hadj : G.Adj (p ⟨s, by omega⟩) w) (hne : w ≠ p ⟨s - 1, by omega⟩) :
    IsSArc G s (fun i => if hi : i.val < s then p ⟨i.val + 1, by omega⟩ else w) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · by_cases hlt : i + 1 < s
    · simp only [hi, dite_true, hlt]
      exact hp.1 (i + 1) hlt
    · simp only [hi, dite_true, show ¬(i + 1 < s) by omega, dite_false]
      convert hadj using 2
      exact Fin.ext (by dsimp; omega)
  · by_cases hlt : i + 2 < s
    · simp only [show i < s by omega, dite_true, hlt]
      exact hp.2 (i + 1) (by omega)
    · simp only [show i < s by omega, dite_true, show ¬(i + 2 < s) by omega, dite_false]
      intro heq
      apply hne
      rw [← heq]
      congr 1
      exact Fin.ext (by dsimp; omega)

lemma IsSArc.shift_bwd {V : Type*} {G : SimpleGraph V} {s : ℕ} (hs : 1 ≤ s)
    {p : Fin (s + 1) → V} (hp : IsSArc G s p) {a : V}
    (hadj : G.Adj a (p ⟨0, by omega⟩)) (hne : a ≠ p ⟨1, by omega⟩) :
    IsSArc G s (fun i => if _hi : i.val = 0 then a else p ⟨i.val - 1, by omega⟩) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · by_cases h0 : i = 0
    · subst h0
      simp only [dite_true, show ¬(1 = 0) by omega, dite_false]
      exact hadj
    · simp only [h0, dite_false, show ¬(i + 1 = 0) by omega]
      have h1 := hp.1 (i - 1) (by omega)
      convert h1 using 2
      exact Fin.ext (by dsimp; omega)
  · by_cases h0 : i = 0
    · subst h0
      simp only [dite_true, show ¬(2 = 0) by omega, dite_false]
      exact hne
    · simp only [h0, dite_false, show ¬(i + 2 = 0) by omega]
      have h2 := hp.2 (i - 1) (by omega)
      convert h2 using 2
      exact Fin.ext (by dsimp; omega)

lemma IsSArc.extend_to {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {m s : ℕ} (hm : 1 ≤ m) (hms : m ≤ s)
    {p : Fin (m + 1) → V} (hp : IsSArc G m p) :
    ∃ q : Fin (s + 1) → V, IsSArc G s q ∧ ∀ i : Fin (m + 1), q ⟨i.val, by omega⟩ = p i := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hms' : m = s + 1
    · subst hms'
      exact ⟨p, hp, fun _ => rfl⟩
    · rcases ih (by omega) with ⟨q, hq, hqeq⟩
      have hs1 : 1 ≤ s := by omega
      have hadj_prev : G.Adj (q ⟨s, by omega⟩) (q ⟨s - 1, by omega⟩) := by
        have h := hq.1 (s - 1) (by omega)
        have heq : s - 1 + 1 = s := by omega
        exact G.adj_symm (by convert h using 2; exact Fin.ext heq.symm)
      rcases exists_other_neighbor G hreg hadj_prev with ⟨w, hqw, hwne⟩
      refine ⟨fun i => if hi : i.val ≤ s then q ⟨i.val, by omega⟩ else w,
        hq.extend hs1 hqw hwne, fun i => ?_⟩
      simp only [show i.val ≤ s by omega, dite_true]
      exact hqeq i

lemma IsSArcTrans.mono {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {m s : ℕ} (hm : 1 ≤ m) (hms : m ≤ s) (hs : IsSArcTrans G s) :
    IsSArcTrans G m := by
  intro p q hp hq
  rcases hp.extend_to G hreg hm hms with ⟨p', hp', hp'eq⟩
  rcases hq.extend_to G hreg hm hms with ⟨q', hq', hq'eq⟩
  rcases hs p' q' hp' hq' with ⟨g, hg⟩
  refine ⟨g, fun i => ?_⟩
  rw [← hp'eq i, ← hq'eq i]
  exact hg ⟨i.val, by omega⟩

noncomputable def sArcs {V : Type*} [Fintype V] (G : SimpleGraph V) (s : ℕ) :
    Finset (Fin (s + 1) → V) := by
  classical
  exact Finset.univ.filter (IsSArc G s)

lemma mem_sArcs {V : Type*} [Fintype V] {G : SimpleGraph V} {s : ℕ} {p : Fin (s + 1) → V} :
    p ∈ sArcs G s ↔ IsSArc G s p := by
  classical
  simp [sArcs]

lemma card_sArcs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {s : ℕ} (hs : 1 ≤ s) :
    (sArcs G s).card = Fintype.card V * 3 * 2 ^ (s - 1) := by
  classical
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hs0 : s = 0
    · subst hs0
      have hfib : ∀ v ∈ (Finset.univ : Finset V),
          ((sArcs G 1).filter (fun p => p 0 = v)).card = 3 := by
        intro v _
        have hbij : ((sArcs G 1).filter (fun p => p 0 = v)).card = (G.neighborFinset v).card := by
          refine Finset.card_bij (fun p _ => p 1) ?_ ?_ ?_
          · intro p hp
            rw [mem_filter, mem_sArcs] at hp
            rw [SimpleGraph.mem_neighborFinset, ← hp.2]
            exact hp.1.1 0 (by omega)
          · intro p1 hp1 p2 hp2 h1
            rw [mem_filter] at hp1 hp2
            funext i
            fin_cases i
            · exact hp1.2.trans hp2.2.symm
            · exact h1
          · intro w hw
            rw [SimpleGraph.mem_neighborFinset] at hw
            refine ⟨fun i => if i.val = 0 then v else w, ?_, rfl⟩
            rw [mem_filter, mem_sArcs]
            refine ⟨⟨fun i hi => ?_, fun i hi => by omega⟩, rfl⟩
            have hi0 : i = 0 := by omega
            subst hi0
            exact hw
        rw [hbij, G.card_neighborFinset_eq_degree, hreg v]
      have hsum := Finset.card_eq_sum_card_fiberwise
        (f := fun p : Fin 2 → V => p 0) (s := sArcs G 1) (t := (Finset.univ : Finset V))
        (fun _ _ => mem_univ _)
      rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ]
      simp
    · have hs1 : 1 ≤ s := by omega
      let proj : (Fin (s + 2) → V) → (Fin (s + 1) → V) :=
        fun q i => q ⟨i.val, by omega⟩
      have hmaps : ∀ q ∈ sArcs G (s + 1), proj q ∈ sArcs G s := by
        intro q hq
        rw [mem_sArcs] at hq ⊢
        exact hq.restrict (by omega)
      have hfib : ∀ p ∈ sArcs G s,
          ((sArcs G (s + 1)).filter (fun q => proj q = p)).card = 2 := by
        intro p hp
        rw [mem_sArcs] at hp
        have hadj_prev : G.Adj (p ⟨s, by omega⟩) (p ⟨s - 1, by omega⟩) := by
          have h := hp.1 (s - 1) (by omega)
          exact G.adj_symm (by convert h using 2; exact Fin.ext (by dsimp; omega))
        have hbij : ((sArcs G (s + 1)).filter (fun q => proj q = p)).card =
            ((G.neighborFinset (p ⟨s, by omega⟩)).erase (p ⟨s - 1, by omega⟩)).card := by
          refine Finset.card_bij (fun q _ => q ⟨s + 1, by omega⟩) ?_ ?_ ?_
          · intro q hq
            rw [mem_filter, mem_sArcs] at hq
            rw [mem_erase, SimpleGraph.mem_neighborFinset]
            have hp_s : q ⟨s, by omega⟩ = p ⟨s, by omega⟩ := congrFun hq.2 ⟨s, by omega⟩
            have hp_sm1 : q ⟨s - 1, by omega⟩ = p ⟨s - 1, by omega⟩ :=
              congrFun hq.2 ⟨s - 1, by omega⟩
            refine ⟨?_, ?_⟩
            · rw [← hp_sm1]
              have hnb := hq.1.2 (s - 1) (by omega)
              intro heq
              apply hnb
              rw [← heq]
              congr 1
              exact Fin.ext (by dsimp; omega)
            · rw [← hp_s]
              exact hq.1.1 s (by omega)
          · intro q1 hq1 q2 hq2 heq
            rw [mem_filter] at hq1 hq2
            funext i
            by_cases hi : i.val ≤ s
            · have h1 := congrFun hq1.2 ⟨i.val, by omega⟩
              have h2 := congrFun hq2.2 ⟨i.val, by omega⟩
              exact h1.trans h2.symm
            · have his : i = ⟨s + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [his]
              exact heq
          · intro w hw
            rw [mem_erase, SimpleGraph.mem_neighborFinset] at hw
            refine ⟨fun i => if hi : i.val ≤ s then p ⟨i.val, by omega⟩ else w, ?_, ?_⟩
            · rw [mem_filter, mem_sArcs]
              refine ⟨hp.extend hs1 hw.2 hw.1, ?_⟩
              funext i
              simp [proj, show i.val ≤ s by omega]
            · simp
        rw [hbij, Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hadj_prev),
            G.card_neighborFinset_eq_degree, hreg]
      have hsum := Finset.card_eq_sum_card_fiberwise (f := proj)
        (s := sArcs G (s + 1)) (t := sArcs G s) hmaps
      rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, ih hs1]
      have hexp : s + 1 - 1 = (s - 1) + 1 := by omega
      rw [hexp, pow_succ]
      ring

lemma exists_fixed_sArc_with_moved_nbhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected)
    {g : G ≃g G} (hgne : g ≠ 1) {s : ℕ} (hs : 1 ≤ s)
    {P : Fin (s + 1) → V} (hP : IsSArc G s P) (hPfix : ∀ i, g (P i) = P i) :
    ∃ Q : Fin (s + 1) → V, IsSArc G s Q ∧ (∀ i, g (Q i) = Q i) ∧
      ∃ z : V, G.Adj (Q ⟨s, by omega⟩) z ∧ g z ≠ z := by
  have hz_ex : ∃ z : V, g z ≠ z := by
    by_contra hall
    push Not at hall
    apply hgne
    ext x
    exact hall x
  rcases hz_ex with ⟨z0, hz0⟩
  rcases hconn.preconnected (P ⟨s, by omega⟩) z0 with ⟨W0⟩
  suffices ∀ (d : ℕ) (Q : Fin (s + 1) → V) (z : V) (W : G.Walk (Q ⟨s, by omega⟩) z),
      W.length ≤ d → IsSArc G s Q → (∀ i, g (Q i) = Q i) → g z ≠ z →
      ∃ Q' : Fin (s + 1) → V, IsSArc G s Q' ∧ (∀ i, g (Q' i) = Q' i) ∧
        ∃ u : V, G.Adj (Q' ⟨s, by omega⟩) u ∧ g u ≠ u by
    exact this W0.length P z0 W0 le_rfl hP hPfix hz0
  intro d
  induction d with
  | zero =>
    intro Q z W hlen _ hQfix hgz
    cases W with
    | nil => exact absurd (hQfix ⟨s, by omega⟩) hgz
    | cons _ _ => simp at hlen
  | succ d ih =>
    intro Q z W hlen hQ hQfix hgz
    cases W with
    | nil => exact absurd (hQfix ⟨s, by omega⟩) hgz
    | @cons _ w _ hqw W' =>
      have hW'len : W'.length ≤ d := by simp at hlen; omega
      by_cases hgw : g w ≠ w
      · exact ⟨Q, hQ, hQfix, w, hqw, hgw⟩
      · push Not at hgw
        by_cases hback : w ≠ Q ⟨s - 1, by omega⟩
        · let Q1 : Fin (s + 1) → V :=
            fun i => if hi : i.val < s then Q ⟨i.val + 1, by omega⟩ else w
          have hQ1 : IsSArc G s Q1 := hQ.shift_fwd hs hqw hback
          have hQ1fix : ∀ i, g (Q1 i) = Q1 i := by
            intro i
            simp only [Q1]
            split_ifs
            · exact hQfix _
            · exact hgw
          have hQ1end : Q1 ⟨s, by omega⟩ = w := by simp [Q1]
          exact ih Q1 z (W'.copy hQ1end.symm rfl) (by simpa using hW'len) hQ1 hQ1fix hgz
        · push Not at hback
          have hq01 : G.Adj (Q ⟨0, by omega⟩) (Q ⟨1, by omega⟩) := hQ.1 0 (by omega)
          rcases exists_other_neighbor G hreg hq01 with ⟨a, hqa, hane⟩
          by_cases hga : g a ≠ a
          · refine ⟨fun i => Q ⟨s - i.val, by omega⟩, hQ.reverse,
              fun i => hQfix _, a, ?_, hga⟩
            simpa using hqa
          · push Not at hga
            let Q2 : Fin (s + 1) → V :=
              fun i => if hi : i.val = 0 then a else Q ⟨i.val - 1, by omega⟩
            have hQ2 : IsSArc G s Q2 := hQ.shift_bwd hs (G.adj_symm hqa) hane
            have hQ2fix : ∀ i, g (Q2 i) = Q2 i := by
              intro i
              simp only [Q2]
              split_ifs
              · exact hga
              · exact hQfix _
            have hQ2end : Q2 ⟨s, by omega⟩ = w := by
              simp only [Q2, show ¬(s = 0) by omega, dite_false]
              exact hback.symm
            exact ih Q2 z (W'.copy hQ2end.symm rfl) (by simpa using hW'len) hQ2 hQ2fix hgz

lemma arcTrans_sRegular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected)
    (h1trans : IsSArcTrans G 1) {v0 w0 : V} (hvw0 : G.Adj v0 w0)
    {k : ℕ} (hcardAut : Nat.card (G ≃g G) = Fintype.card V * 3 * 2 ^ k) :
    IsSArcTrans G (k + 1) := by
  classical
  have : Finite (G ≃g G) := finite_aut G
  have hn_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v0⟩
  have h1arc : IsSArc G 1 (fun i => if i.val = 0 then v0 else w0) :=
    ⟨fun i hi => by have hi0 : i = 0 := by omega
                    subst hi0; exact hvw0,
     fun i hi => by omega⟩
  have hstab_eq : ∀ s : ℕ, 1 ≤ s → IsSArcTrans G s →
      ∀ P : Fin (s + 1) → V, IsSArc G s P →
      ∃ K : Subgroup (G ≃g G),
        (∀ g, g ∈ K ↔ ∀ i, g (P i) = P i) ∧
        2 ^ (s - 1) * Nat.card K = 2 ^ k := by
    intro s hs htrans P hP
    rcases card_eq_card_orbit_mul_card_stab (Γ := G ≃g G) (α := Fin (s + 1) → V)
      (fun g q i => g (q i)) (fun _ => rfl) (fun _ _ _ => rfl) ⊤ P with ⟨O, K, hO, hK, hcard⟩
    have hOeq : O = sArcs G s := by
      ext q
      rw [hO, mem_sArcs]
      constructor
      · rintro ⟨g, -, rfl⟩
        exact hP.map g
      · intro hq
        rcases htrans P q hP hq with ⟨g, hg⟩
        exact ⟨g, Subgroup.mem_top g, funext hg⟩
    have hcard_top : Nat.card (⊤ : Subgroup (G ≃g G)) = Nat.card (G ≃g G) := by
      refine Nat.card_congr
        { toFun := fun x => x.1
          invFun := fun g => ⟨g, Subgroup.mem_top g⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcard_top, hOeq, card_sArcs G hreg hs, hcardAut] at hcard
    have hKiff : ∀ g, g ∈ K ↔ ∀ i, g (P i) = P i := by
      intro g
      rw [hK]
      simp only [Subgroup.mem_top, true_and]
      exact ⟨fun h i => congrFun h i, fun h => funext h⟩
    have hmul : Fintype.card V * 3 * 2 ^ k = Fintype.card V * 3 * (2 ^ (s - 1) * Nat.card K) := by
      linarith
    have hpos3 : 0 < Fintype.card V * 3 := by omega
    exact ⟨K, hKiff, (Nat.mul_left_cancel hpos3 hmul).symm⟩
  let T : Finset ℕ := (Finset.Icc 1 (k + 1)).filter (IsSArcTrans G)
  have h1T : 1 ∈ T := by
    simp only [T, mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, by omega⟩, h1trans⟩
  let s' : ℕ := T.max' ⟨1, h1T⟩
  have hs'mem : s' ∈ T := Finset.max'_mem T ⟨1, h1T⟩
  have hs'1 : 1 ≤ s' := ((Finset.mem_Icc.mp (mem_filter.mp hs'mem).1).1)
  have hs'le : s' ≤ k + 1 := ((Finset.mem_Icc.mp (mem_filter.mp hs'mem).1).2)
  have hs'trans : IsSArcTrans G s' := (mem_filter.mp hs'mem).2
  by_cases hdone : s' = k + 1
  · exact hdone ▸ hs'trans
  · exfalso
    rcases h1arc.extend_to G hreg le_rfl hs'1 with ⟨P, hP, -⟩
    rcases hstab_eq s' hs'1 hs'trans P hP with ⟨K, hK, hKmul⟩
    have hKge2 : 2 ≤ Nat.card K := by
      have hlt : 2 ^ (s' - 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
      by_contra hlt2
      push Not at hlt2
      have hKle1 : Nat.card K ≤ 1 := by omega
      have hmul_le : 2 ^ (s' - 1) * Nat.card K ≤ 2 ^ (s' - 1) * 1 :=
        Nat.mul_le_mul_left _ hKle1
      rw [mul_one] at hmul_le
      omega
    have hg_ex : ∃ g ∈ K, g ≠ 1 := by
      by_contra hall
      push Not at hall
      have hbot : K = ⊥ := by
        ext g
        simp only [Subgroup.mem_bot]
        exact ⟨fun hg => hall g hg, fun h => h ▸ K.one_mem⟩
      rw [hbot] at hKge2
      simp at hKge2
    rcases hg_ex with ⟨g, hgK, hgne⟩
    have hPfix : ∀ i, g (P i) = P i := (hK g).mp hgK
    rcases exists_fixed_sArc_with_moved_nbhd G hreg hconn hgne hs'1 hP hPfix with
      ⟨Q, hQ, hQfix, z, hQz, hgz⟩
    have hQprev : G.Adj (Q ⟨s', by omega⟩) (Q ⟨s' - 1, by omega⟩) := by
      have h := hQ.1 (s' - 1) (by omega)
      exact G.adj_symm (by convert h using 2; exact Fin.ext (by dsimp; omega))
    have hz_ne_prev : z ≠ Q ⟨s' - 1, by omega⟩ := fun h => hgz (h ▸ hQfix _)
    rcases exists_third_neighbor G hreg hQprev hQz hz_ne_prev.symm with ⟨y, hQy, hy_prev, hy_z⟩
    have hN : G.neighborFinset (Q ⟨s', by omega⟩) = {Q ⟨s' - 1, by omega⟩, z, y} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro u hu
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr hQprev
        · exact (G.mem_neighborFinset _ _).mpr hQz
        · exact (G.mem_neighborFinset _ _).mpr hQy
      · rw [G.card_neighborFinset_eq_degree, hreg]
        simp [hz_ne_prev.symm, hy_prev.symm, hy_z.symm]
    have hgz_eq : g z = y := by
      have hmem : g z ∈ G.neighborFinset (Q ⟨s', by omega⟩) := by
        rw [SimpleGraph.mem_neighborFinset, ← hQfix ⟨s', by omega⟩]
        exact g.map_rel_iff.mpr hQz
      rw [hN] at hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with h1 | h2 | h3
      · exfalso; exact hz_ne_prev (g.injective (h1.trans (hQfix _).symm))
      · exact absurd h2 hgz
      · exact h3
    have hgy_eq : g y = z := by
      have hmem : g y ∈ G.neighborFinset (Q ⟨s', by omega⟩) := by
        rw [SimpleGraph.mem_neighborFinset, ← hQfix ⟨s', by omega⟩]
        exact g.map_rel_iff.mpr hQy
      rw [hN] at hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with h1 | h2 | h3
      · exfalso; exact hy_prev (g.injective (h1.trans (hQfix _).symm))
      · exact h2
      · exfalso; exact hy_z (g.injective (h3.trans hgz_eq.symm))
    have htrans_succ : IsSArcTrans G (s' + 1) := by
      intro A B hA hB
      rcases hs'trans (fun i => A ⟨i.val, by omega⟩) Q (hA.restrict (by omega)) hQ with ⟨h1, hh1⟩
      rcases hs'trans (fun i => B ⟨i.val, by omega⟩) Q (hB.restrict (by omega)) hQ with ⟨h2, hh2⟩
      have hlast : ∀ (C : Fin (s' + 2) → V) (hC : IsSArc G (s' + 1) C) (h : G ≃g G)
          (hh : ∀ i : Fin (s' + 1), h (C ⟨i.val, by omega⟩) = Q i),
          h (C ⟨s' + 1, by omega⟩) = z ∨ h (C ⟨s' + 1, by omega⟩) = y := by
        intro C hC h hh
        have hmem : h (C ⟨s' + 1, by omega⟩) ∈ G.neighborFinset (Q ⟨s', by omega⟩) := by
          rw [SimpleGraph.mem_neighborFinset, ← hh ⟨s', by omega⟩]
          exact h.map_rel_iff.mpr (hC.1 s' (by omega))
        rw [hN] at hmem
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with hprev | hz' | hy'
        · exfalso
          have hnb := hC.2 (s' - 1) (by omega)
          apply hnb
          have hprev' : h (C ⟨s' + 1, by omega⟩) = h (C ⟨s' - 1, by omega⟩) :=
            hprev.trans (hh ⟨s' - 1, by omega⟩).symm
          have heq := h.injective hprev'
          rw [← heq]
          congr 1
          exact Fin.ext (by dsimp; omega)
        · exact Or.inl hz'
        · exact Or.inr hy'
      rcases hlast A hA h1 hh1 with h1z | h1y <;> rcases hlast B hB h2 hh2 with h2z | h2y
      · refine ⟨h2⁻¹ * h1, fun i => ?_⟩
        change h2.symm (h1 (A i)) = B i
        by_cases hi : i.val ≤ s'
        · rw [hh1 ⟨i.val, by omega⟩, ← hh2 ⟨i.val, by omega⟩, h2.symm_apply_apply]
        · have his : i = ⟨s' + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [his, h1z, ← h2z, h2.symm_apply_apply]
      · refine ⟨h2⁻¹ * g * h1, fun i => ?_⟩
        change h2.symm (g (h1 (A i))) = B i
        by_cases hi : i.val ≤ s'
        · rw [hh1 ⟨i.val, by omega⟩, hQfix, ← hh2 ⟨i.val, by omega⟩, h2.symm_apply_apply]
        · have his : i = ⟨s' + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [his, h1z, hgz_eq, ← h2y, h2.symm_apply_apply]
      · refine ⟨h2⁻¹ * g * h1, fun i => ?_⟩
        change h2.symm (g (h1 (A i))) = B i
        by_cases hi : i.val ≤ s'
        · rw [hh1 ⟨i.val, by omega⟩, hQfix, ← hh2 ⟨i.val, by omega⟩, h2.symm_apply_apply]
        · have his : i = ⟨s' + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [his, h1y, hgy_eq, ← h2z, h2.symm_apply_apply]
      · refine ⟨h2⁻¹ * h1, fun i => ?_⟩
        change h2.symm (h1 (A i)) = B i
        by_cases hi : i.val ≤ s'
        · rw [hh1 ⟨i.val, by omega⟩, ← hh2 ⟨i.val, by omega⟩, h2.symm_apply_apply]
        · have his : i = ⟨s' + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [his, h1y, ← h2y, h2.symm_apply_apply]
    have hsucc_mem : s' + 1 ∈ T := by
      simp only [T, mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, htrans_succ⟩
    have hle := Finset.le_max' T (s' + 1) hsucc_mem
    omega

lemma hasCycleOfLen_of_path_and_vertex {V : Type*} (G : SimpleGraph V)
    {u v z : V} (huv : u ≠ v) (hzu : G.Adj z u) (hzv : G.Adj z v)
    (P : G.Walk u v) (hP : P.IsPath) (hz : z ∉ P.support) :
    HasCycleOfLen G (P.length + 2) := by
  have hlen_pos : 1 ≤ P.length := by
    cases P with
    | nil => exact absurd rfl huv
    | cons _ _ => simp
  let l : List V := z :: P.support
  have hl_len : l.length = P.length + 2 := by
    simp [l, Walk.length_support]
  have hl_nodup : l.Nodup := List.nodup_cons.mpr ⟨hz, hP.support_nodup⟩
  have hget : ∀ (k : ℕ) (hk : k < P.length + 2),
      l[k]'(by omega) = if k = 0 then z else P.getVert (k - 1) := by
    intro k hk
    cases k with
    | zero => simp [l]
    | succ k' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, l, List.getElem_cons_succ]
      exact (Walk.getVert_eq_support_getElem P (by omega)).symm
  refine ⟨by omega, fun i => l[i.val]'(by omega), ?_, ?_⟩
  · intro i j hij
    have hidx : i.val = j.val := (List.Nodup.getElem_inj_iff hl_nodup).mp hij
    exact Fin.ext hidx
  · intro i
    dsimp only
    have h1 := hget i.val i.isLt
    have h2 := hget ((i.val + 1) % (P.length + 2)) (Nat.mod_lt _ (by omega))
    rw [h1, h2]
    by_cases h0 : i.val = 0
    · have hmod : (i.val + 1) % (P.length + 2) = 1 := by
        rw [h0]; exact Nat.mod_eq_of_lt (by omega)
      rw [hmod, h0]
      simp only [↓reduceIte, one_ne_zero, Nat.sub_self, Walk.getVert_zero]
      exact hzu
    · by_cases hlast : i.val = P.length + 1
      · have hmod : (i.val + 1) % (P.length + 2) = 0 := by rw [hlast]; simp
        rw [hmod]
        simp only [↓reduceIte, hlast, Nat.add_sub_cancel, Walk.getVert_length]
        exact G.adj_symm hzv
      · have hmod : (i.val + 1) % (P.length + 2) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        simp only [h0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel]
        have hadj := Walk.adj_getVert_succ P (i := i.val - 1) (by omega)
        have heq : i.val - 1 + 1 = i.val := by omega
        rwa [heq] at hadj

lemma k3Free_imp_girthGe_four {V : Type*} (G : SimpleGraph V) (hk3 : K3Free G) :
    GirthGe G 4 := by
  intro L hL ⟨h3, f, _, hadj⟩
  have hL3 : L = 3 := by omega
  subst hL3
  exact hk3 (f 0) (f 1) (f 2) ⟨hadj 0, hadj 1, hadj 2⟩

lemma sArcTrans_girth_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hk3 : K3Free G)
    {s : ℕ} (hs : 3 ≤ s) (htrans : IsSArcTrans G s) :
    GirthGe G (2 * s - 2) := by
  classical
  by_contra hnot
  unfold GirthGe at hnot
  push Not at hnot
  have hex : ∃ L : ℕ, HasCycleOfLen G L := by
    rcases hnot with ⟨L, _, hcyc⟩
    exact ⟨L, hcyc⟩
  let g := Nat.find hex
  have hg_cyc : HasCycleOfLen G g := Nat.find_spec hex
  have hg_min : ∀ L < g, ¬HasCycleOfLen G L := fun L hL => Nat.find_min hex hL
  have hg_lt : g < 2 * s - 2 := by
    rcases hnot with ⟨L, hL, hLcyc⟩
    exact lt_of_le_of_lt (Nat.find_min' hex hLcyc) hL
  have hg_ge4 : 4 ≤ g := by
    by_contra hlt4
    push Not at hlt4
    exact k3Free_imp_girthGe_four G hk3 g hlt4 hg_cyc
  rcases hg_cyc with ⟨_, f, hf_inj, hf_adj⟩
  by_cases hg4 : g = 4
  · have hs4 : 4 ≤ s := by omega
    have h4trans : IsSArcTrans G 4 := htrans.mono G hreg (by omega) hs4
    let f4 : Fin 4 → V := fun i => f ⟨i.val, by omega⟩
    have hf4_inj : Function.Injective f4 := fun a b h =>
      Fin.ext (by have := Fin.mk.inj (hf_inj h); omega)
    have hf4_adj : ∀ i : Fin 4, G.Adj (f4 i) (f4 ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) := by
      intro i
      have h := hf_adj ⟨i.val, by omega⟩
      convert h using 2
      exact Fin.ext (by dsimp; rw [hg4])
    let p : Fin 5 → V := fun i => f4 ⟨i.val % 4, Nat.mod_lt _ (by omega)⟩
    have hp : IsSArc G 4 p := by
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have h := hf4_adj ⟨i % 4, Nat.mod_lt _ (by omega)⟩
        convert h using 2
        exact Fin.ext (by dsimp; omega)
      · intro heq
        have hidx := Fin.mk.inj (hf4_inj heq)
        dsimp only at hidx
        omega
    have hadj32 : G.Adj (f4 3) (f4 2) := G.adj_symm (hf4_adj 2)
    have hadj30 : G.Adj (f4 3) (f4 0) := hf4_adj 3
    have h20 : f4 2 ≠ f4 0 := fun h => by have := hf4_inj h; omega
    rcases exists_third_neighbor G hreg hadj32 hadj30 h20 with ⟨u, hu3, hu2, hu0⟩
    let q : Fin 5 → V := fun i => if hi : i.val < 4 then f4 ⟨i.val, hi⟩ else u
    have hq : IsSArc G 4 q := by
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · by_cases hi3 : i < 3
        · simp only [q, show i < 4 by omega, dite_true, show i + 1 < 4 by omega]
          have h := hf4_adj ⟨i, by omega⟩
          convert h using 2
          exact Fin.ext (by dsimp; omega)
        · have hi3' : i = 3 := by omega
          subst hi3'
          simp only [q, show 3 < 4 by omega, dite_true, show ¬(4 < 4) by omega, dite_false]
          exact hu3
      · by_cases hi2 : i < 2
        · simp only [q, show i < 4 by omega, dite_true, show i + 2 < 4 by omega]
          intro heq
          have := Fin.mk.inj (hf4_inj heq)
          omega
        · have hi2' : i = 2 := by omega
          subst hi2'
          simp only [q, show 2 < 4 by omega, dite_true, show ¬(4 < 4) by omega, dite_false]
          exact hu2.symm
    rcases h4trans p q hp hq with ⟨σ, hσ⟩
    have h0 : σ (f4 0) = f4 0 := hσ 0
    have h4 : σ (f4 0) = u := by
      have := hσ 4
      simpa [p, q] using this
    exact hu0 (h4.symm.trans h0)
  · have hg5 : 5 ≤ g := by omega
    let r := g / 2
    let m := r + 2
    have hm_le_s : m ≤ s := by omega
    have hm_lt_g : m < g := by omega
    have hm_ge4 : 4 ≤ m := by omega
    have hmtrans : IsSArcTrans G m := htrans.mono G hreg (by omega) hm_le_s
    let p : Fin (m + 1) → V := fun i => f ⟨i.val, by omega⟩
    have hp : IsSArc G m p := by
      refine ⟨fun i hi => ?_, fun i hi heq => ?_⟩
      · have h := hf_adj ⟨i, by omega⟩
        convert h using 2
        exact Fin.ext (by dsimp; exact (Nat.mod_eq_of_lt (by omega)).symm)
      · have hidx : i = i + 2 := Fin.mk.inj (hf_inj heq)
        omega
    have hadj_prev : G.Adj (f ⟨m - 1, by omega⟩) (f ⟨m - 2, by omega⟩) := by
      have h := hf_adj ⟨m - 2, by omega⟩
      have hmod : (m - 2 + 1) % g = m - 1 := Nat.mod_eq_of_lt (by omega)
      exact G.adj_symm (by convert h using 2; exact Fin.ext (by dsimp; omega))
    have hadj_next : G.Adj (f ⟨m - 1, by omega⟩) (f ⟨m, by omega⟩) := by
      have h := hf_adj ⟨m - 1, by omega⟩
      have hmod : (m - 1 + 1) % g = m := Nat.mod_eq_of_lt (by omega)
      convert h using 2
      exact Fin.ext (by dsimp; omega)
    have hne_pm : f ⟨m - 2, by omega⟩ ≠ f ⟨m, by omega⟩ := fun h => by
      have := Fin.mk.inj (hf_inj h); omega
    rcases exists_third_neighbor G hreg hadj_prev hadj_next hne_pm with ⟨u, hu_adj, hu_prev, hu_fm⟩
    let q : Fin (m + 1) → V := fun i => if hi : i.val < m then f ⟨i.val, by omega⟩ else u
    have hq : IsSArc G m q := by
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · by_cases him : i + 1 < m
        · simp only [q, show i < m by omega, dite_true, him]
          have h := hf_adj ⟨i, by omega⟩
          convert h using 2
          exact Fin.ext (by dsimp; exact (Nat.mod_eq_of_lt (by omega)).symm)
        · have his : i = m - 1 := by omega
          simp only [q, show i < m by omega, dite_true, show ¬(i + 1 < m) by omega, dite_false]
          convert hu_adj using 2
          exact Fin.ext (by dsimp; omega)
      · by_cases him : i + 2 < m
        · simp only [q, show i < m by omega, dite_true, him]
          intro heq
          have hidx : i = i + 2 := Fin.mk.inj (hf_inj heq); omega
        · simp only [q, show i < m by omega, dite_true, show ¬(i + 2 < m) by omega, dite_false]
          intro heq
          apply hu_prev
          rw [← heq]
          congr 1
          exact Fin.ext (by dsimp; omega)
    rcases hmtrans p q hp hq with ⟨σ, hσ⟩
    have hσ0 : σ (f ⟨0, by omega⟩) = f ⟨0, by omega⟩ := by
      have := hσ ⟨0, by omega⟩
      simpa [p, q, show 0 < m by omega] using this
    have hσm1 : σ (f ⟨m - 1, by omega⟩) = f ⟨m - 1, by omega⟩ := by
      have := hσ ⟨m - 1, by omega⟩
      simpa [p, q, show m - 1 < m by omega] using this
    have hσm : σ (f ⟨m, by omega⟩) = u := by
      have := hσ ⟨m, by omega⟩
      simpa [p, q] using this
    -- Build walk Q' along the cycle from f 0 backwards to f m of length g - m avoiding f (m - 1)
    have hQ'_ex : ∀ t : ℕ, m + t ≤ g →
        ∃ W : G.Walk (f ⟨(m + t) % g, Nat.mod_lt _ (by omega)⟩) (f ⟨m, by omega⟩),
          W.length = t ∧ ∀ x ∈ W.support, ∃ j : Fin g, x = f j ∧ (j.val = 0 ∨ m ≤ j.val) := by
      intro t
      induction t with
      | zero =>
        intro _
        have hmod : (m + 0) % g = m := Nat.mod_eq_of_lt (by omega)
        refine ⟨Walk.nil.copy (by congr 1; exact Fin.ext (by dsimp; exact hmod.symm)) rfl,
          by simp, fun x hx => ?_⟩
        simp only [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hx
        exact ⟨⟨m, by omega⟩, hx, Or.inr le_rfl⟩
      | succ t ih =>
        intro hle
        rcases ih (by omega) with ⟨W, hWlen, hWsupp⟩
        have hmod_t : (m + t) % g = m + t := Nat.mod_eq_of_lt (by omega)
        have hadj_step : G.Adj (f ⟨(m + (t + 1)) % g, Nat.mod_lt _ (by omega)⟩)
            (f ⟨(m + t) % g, Nat.mod_lt _ (by omega)⟩) := by
          have h := hf_adj ⟨m + t, by omega⟩
          have h1 : (m + t + 1) % g = (m + (t + 1)) % g := rfl
          have h' : G.Adj (f ⟨(m + t) % g, Nat.mod_lt _ (by omega)⟩)
              (f ⟨(m + (t + 1)) % g, Nat.mod_lt _ (by omega)⟩) := by
            convert h using 2
            · exact Fin.ext (by dsimp; exact hmod_t)
            · exact Fin.ext (by dsimp; exact h1.symm)
          exact G.adj_symm h'
        refine ⟨Walk.cons hadj_step W, by simp [hWlen], fun x hx => ?_⟩
        simp only [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hxW
        · refine ⟨⟨(m + (t + 1)) % g, Nat.mod_lt _ (by omega)⟩, rfl, ?_⟩
          by_cases htop : m + (t + 1) = g
          · left; dsimp only; rw [htop, Nat.mod_self]
          · right; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · exact hWsupp x hxW
    rcases hQ'_ex (g - m) (by omega) with ⟨Q'0, hQ'0len, hQ'0supp⟩
    have hmod0 : (m + (g - m)) % g = 0 := by
      rw [show m + (g - m) = g by omega, Nat.mod_self]
    let Q' : G.Walk (f ⟨0, by omega⟩) (f ⟨m, by omega⟩) :=
      Q'0.copy (by congr 1; exact Fin.ext (by dsimp; exact hmod0)) rfl
    have hQ'len : Q'.length = g - m := by simpa [Q'] using hQ'0len
    have hQ'avoid : f ⟨m - 1, by omega⟩ ∉ Q'.support := by
      intro hmem
      simp only [Q', Walk.support_copy] at hmem
      rcases hQ'0supp _ hmem with ⟨j, hj, hcond⟩
      have heq := Fin.mk.inj (hf_inj hj)
      omega
    let Q : G.Walk (f ⟨0, by omega⟩) u := (Q'.map σ.toHom).copy hσ0 hσm
    have hQlen : Q.length = g - m := by simp [Q, hQ'len]
    have hQavoid : f ⟨m - 1, by omega⟩ ∉ Q.support := by
      intro hmem
      simp only [Q, Walk.support_copy, Walk.support_map, List.mem_map] at hmem
      rcases hmem with ⟨x, hx, hσx⟩
      have hxeq : x = f ⟨m - 1, by omega⟩ := σ.injective (hσx.trans hσm1.symm)
      exact hQ'avoid (hxeq ▸ hx)
    let W : G.Walk u (f ⟨m, by omega⟩) := Q.reverse.append Q'
    have hWlen : W.length = 2 * (g - m) := by
      simp [W, Walk.length_append, Walk.length_reverse, hQlen, hQ'len]; omega
    have hWavoid : f ⟨m - 1, by omega⟩ ∉ W.support := by
      intro hmem
      simp only [W, Walk.support_append, List.mem_append] at hmem
      rcases hmem with h1 | h2
      · rw [Walk.support_reverse, List.mem_reverse] at h1
        exact hQavoid h1
      · exact hQ'avoid (List.mem_of_mem_tail h2)
    let P := W.bypass
    have hPpath : P.IsPath := Walk.bypass_isPath W
    have hPlen : P.length ≤ 2 * (g - m) := (Walk.length_bypass_le_length W).trans (le_of_eq hWlen)
    have hPavoid : f ⟨m - 1, by omega⟩ ∉ P.support := fun h =>
      hWavoid (Walk.support_bypass_subset_support W h)
    have hcyc := hasCycleOfLen_of_path_and_vertex G hu_fm hu_adj hadj_next P hPpath hPavoid
    exact hg_min (P.length + 2) (by omega) hcyc

lemma sArc_injective_of_girth {V : Type*} {G : SimpleGraph V} {g s : ℕ}
    (hg : GirthGe G g) (hs : s < g) {p : Fin (s + 1) → V} (hp : IsSArc G s p) :
    Function.Injective p := by
  classical
  by_contra hnot
  have hex : ∃ d : ℕ, 1 ≤ d ∧ ∃ (a : ℕ) (had : a + d ≤ s),
      p ⟨a, by omega⟩ = p ⟨a + d, by omega⟩ := by
    unfold Function.Injective at hnot
    push Not at hnot
    rcases hnot with ⟨i, j, hij, hne⟩
    by_cases hlt : i.val < j.val
    · refine ⟨j.val - i.val, by omega, i.val, by omega, ?_⟩
      convert hij using 2
      exact Fin.ext (by dsimp; omega)
    · refine ⟨i.val - j.val, by omega, j.val, by omega, ?_⟩
      convert hij.symm using 2
      exact Fin.ext (by dsimp; omega)
  let d := Nat.find hex
  have hd_spec := Nat.find_spec hex
  have hd_min : ∀ d' < d, ¬(1 ≤ d' ∧ ∃ (a : ℕ) (had : a + d' ≤ s),
      p ⟨a, by omega⟩ = p ⟨a + d', by omega⟩) :=
    fun d' hlt => Nat.find_min hex hlt
  rcases hd_spec with ⟨hd1, a, had, heq⟩
  have hd_ne1 : d ≠ 1 := by
    intro h1
    have h1' : Nat.find hex = 1 := h1
    have hadj := hp.1 a (by omega)
    apply G.ne_of_adj hadj
    convert heq using 2
    exact Fin.ext (by dsimp; omega)
  have hd_ne2 : d ≠ 2 := by
    intro h2
    have h2' : Nat.find hex = 2 := h2
    have hnb := hp.2 a (by omega)
    apply hnb
    convert heq using 2
    exact Fin.ext (by dsimp; omega)
  have hd3 : 3 ≤ d := by omega
  have hcyc : HasCycleOfLen G d := by
    refine ⟨hd3, fun i => p ⟨a + i.val, by omega⟩, ?_, ?_⟩
    · intro i j hij
      by_contra hne
      by_cases hlt : i.val < j.val
      · exact hd_min (j.val - i.val) (by omega) ⟨by omega, a + i.val, by omega, by
          convert hij using 2; exact Fin.ext (by dsimp; omega)⟩
      · exact hd_min (i.val - j.val) (by omega) ⟨by omega, a + j.val, by omega, by
          convert hij.symm using 2; exact Fin.ext (by dsimp; omega)⟩
    · intro i
      by_cases hlast : i.val + 1 < d
      · have hmod : (i.val + 1) % d = i.val + 1 := Nat.mod_eq_of_lt hlast
        have h := hp.1 (a + i.val) (by omega)
        convert h using 2
        exact Fin.ext (by dsimp; omega)
      · have hil : i.val + 1 = d := by omega
        have hmod : (i.val + 1) % d = 0 := by rw [hil, Nat.mod_self]
        have h := hp.1 (a + i.val) (by omega)
        have h1 : p ⟨a + i.val + 1, by omega⟩ = p ⟨a, by omega⟩ := by
          have : p ⟨a + i.val + 1, by omega⟩ = p ⟨a + Nat.find hex, by omega⟩ := by
            congr 1; exact Fin.ext (by dsimp; omega)
          exact this.trans heq.symm
        rw [h1] at h
        convert h using 2
        exact Fin.ext (by dsimp; omega)
  exact hg d (by omega) hcyc

lemma two_injective_arcs_cycle {V : Type*} (G : SimpleGraph V)
    {L1 L2 : ℕ} (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2)
    {a1 : Fin (L1 + 1) → V} {a2 : Fin (L2 + 1) → V}
    (h1inj : Function.Injective a1) (h2inj : Function.Injective a2)
    (h1adj : ∀ i : ℕ, (hi : i < L1) → G.Adj (a1 ⟨i, by omega⟩) (a1 ⟨i + 1, by omega⟩))
    (h2adj : ∀ i : ℕ, (hi : i < L2) → G.Adj (a2 ⟨i, by omega⟩) (a2 ⟨i + 1, by omega⟩))
    (hstart : a1 ⟨0, by omega⟩ = a2 ⟨0, by omega⟩)
    (hdiff : a1 ⟨1, by omega⟩ ≠ a2 ⟨1, by omega⟩)
    (hmeet : a1 ⟨L1, by omega⟩ = a2 ⟨L2, by omega⟩) :
    ∃ L : ℕ, 3 ≤ L ∧ L ≤ L1 + L2 ∧ HasCycleOfLen G L := by
  classical
  have hex : ∃ (k1 : ℕ), 1 ≤ k1 ∧ ∃ (hk1 : k1 ≤ L1),
      ∃ (k2 : ℕ), 1 ≤ k2 ∧ ∃ (hk2 : k2 ≤ L2), a1 ⟨k1, by omega⟩ = a2 ⟨k2, by omega⟩ :=
    ⟨L1, hL1, le_rfl, L2, hL2, le_rfl, hmeet⟩
  let k1 := Nat.find hex
  rcases Nat.find_spec hex with ⟨hk1_1, hk1_le, k2, hk2_1, hk2_le, hkeq⟩
  have hk1_min : ∀ i < k1, ¬(1 ≤ i ∧ ∃ (hi : i ≤ L1),
      ∃ j, 1 ≤ j ∧ ∃ (hj : j ≤ L2), a1 ⟨i, by omega⟩ = a2 ⟨j, by omega⟩) :=
    fun i hi => Nat.find_min hex hi
  have hge3 : 3 ≤ k1 + k2 := by
    by_contra hlt
    have hk1_eq : Nat.find hex = 1 := by omega
    have hk2_eq : k2 = 1 := by omega
    apply hdiff
    convert hkeq using 2 <;> exact Fin.ext (by dsimp; omega)
  let L := k1 + k2
  let f : Fin L → V := fun i =>
    if hi : i.val < k1 then a1 ⟨i.val, by omega⟩
    else a2 ⟨k1 + k2 - i.val, by omega⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_cases hi : i.val < k1 <;> by_cases hj : j.val < k1
    · simp only [f, hi, hj, dite_true] at hij
      exact Fin.ext (Fin.mk.inj (h1inj hij))
    · exfalso
      simp only [f, hi, hj, dite_true, dite_false] at hij
      by_cases hi0 : i.val = 0
      · have h0 : a2 ⟨0, by omega⟩ = a2 ⟨k1 + k2 - j.val, by omega⟩ := by
          rw [← hstart]
          convert hij using 2
          exact Fin.ext (by dsimp; omega)
        have := Fin.mk.inj (h2inj h0)
        omega
      · exact hk1_min i.val hi ⟨by omega, by omega, k1 + k2 - j.val, by omega, by omega, hij⟩
    · exfalso
      simp only [f, hi, hj, dite_true, dite_false] at hij
      by_cases hj0 : j.val = 0
      · have h0 : a2 ⟨0, by omega⟩ = a2 ⟨k1 + k2 - i.val, by omega⟩ := by
          rw [← hstart]
          convert hij.symm using 2
          exact Fin.ext (by dsimp; omega)
        have := Fin.mk.inj (h2inj h0)
        omega
      · exact hk1_min j.val hj ⟨by omega, by omega, k1 + k2 - i.val, by omega, by omega, hij.symm⟩
    · simp only [f, hi, hj, dite_false] at hij
      have := Fin.mk.inj (h2inj hij)
      exact Fin.ext (by omega)
  have hf_adj : ∀ i : Fin L, G.Adj (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases hi1 : i.val + 1 < k1
    · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [f, show i.val < k1 by omega, dite_true, hmod, hi1]
      exact h1adj i.val (by omega)
    · by_cases hi2 : i.val + 1 = k1
      · have hmod : (i.val + 1) % L = k1 := by rw [hi2]; exact Nat.mod_eq_of_lt (by omega)
        simp only [f, show i.val < k1 by omega, dite_true, hmod, show ¬(k1 < k1) by omega,
          dite_false]
        have hstep := h1adj i.val (by omega)
        have h1 : a1 ⟨i.val + 1, by omega⟩ = a2 ⟨k1 + k2 - k1, by omega⟩ := by
          convert hkeq using 2 <;> exact Fin.ext (by dsimp; omega)
        rwa [h1] at hstep
      · by_cases hlast : i.val + 1 < L
        · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hlast
          simp only [f, show ¬(i.val < k1) by omega, dite_false, hmod,
            show ¬(i.val + 1 < k1) by omega]
          have hstep := h2adj (k1 + k2 - (i.val + 1)) (by omega)
          exact G.adj_symm (by convert hstep using 2; exact Fin.ext (by dsimp; omega))
        · have hil : i.val + 1 = L := by omega
          have hmod : (i.val + 1) % L = 0 := by rw [hil, Nat.mod_self]
          simp only [f, show ¬(i.val < k1) by omega, dite_false, hmod, show 0 < k1 by omega,
            dite_true]
          rw [hstart]
          have hstep := h2adj 0 (by omega)
          exact G.adj_symm (by convert hstep using 2; exact Fin.ext (by dsimp; omega))
  exact ⟨L, hge3, by omega, ⟨hge3, f, hf_inj, hf_adj⟩⟩

lemma sum_two_pow_succ (r : ℕ) :
    ∑ d : Fin r, 2 ^ (d.val + 1) = 2 ^ (r + 1) - 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    have hge : 2 ≤ 2 ^ (r + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow : 2 ^ (r + 1 + 1) = 2 ^ (r + 1) + 2 ^ (r + 1) := by
      rw [pow_succ]; ring
    omega

lemma moore_bound_even {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {v0 w0 : V} (hvw0 : G.Adj v0 w0)
    {r : ℕ} (hg : GirthGe G (2 * r)) :
    2 ^ (r + 1) - 2 ≤ Fintype.card V := by
  classical
  let T : (d : ℕ) → Finset (Fin (d + 2) → V) := fun d =>
    (sArcs G (d + 1)).filter (fun p =>
      (p ⟨0, by omega⟩ = w0 ∧ p ⟨1, by omega⟩ = v0) ∨
      (p ⟨0, by omega⟩ = v0 ∧ p ⟨1, by omega⟩ = w0))
  have hTcard : ∀ d : ℕ, (T d).card = 2 ^ (d + 1) := by
    intro d
    induction d with
    | zero =>
      let p1 : Fin 2 → V := fun i => if i.val = 0 then w0 else v0
      let p2 : Fin 2 → V := fun i => if i.val = 0 then v0 else w0
      have hne : p1 ≠ p2 := fun h =>
        G.ne_of_adj hvw0 (congrFun h 0).symm
      have heq : T 0 = {p1, p2} := by
        ext p
        simp only [T, mem_filter, mem_sArcs, mem_insert, mem_singleton]
        constructor
        · rintro ⟨_, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
          · left; funext i; fin_cases i <;> simpa [p1] using ‹_›
          · right; funext i; fin_cases i <;> simpa [p2] using ‹_›
        · rintro (rfl | rfl)
          · refine ⟨⟨fun i hi => ?_, fun i hi => by omega⟩, Or.inl ⟨rfl, rfl⟩⟩
            have hi0 : i = 0 := by omega
            subst hi0
            exact G.adj_symm hvw0
          · refine ⟨⟨fun i hi => ?_, fun i hi => by omega⟩, Or.inr ⟨rfl, rfl⟩⟩
            have hi0 : i = 0 := by omega
            subst hi0
            exact hvw0
      rw [heq, Finset.card_pair hne]
      norm_num
    | succ d ih =>
      let proj : (Fin (d + 3) → V) → (Fin (d + 2) → V) :=
        fun q i => q ⟨i.val, by omega⟩
      have hmaps : ∀ q ∈ T (d + 1), proj q ∈ T d := by
        intro q hq
        simp only [T, mem_filter, mem_sArcs] at hq ⊢
        exact ⟨hq.1.restrict (by omega), hq.2⟩
      have hfib : ∀ p ∈ T d, ((T (d + 1)).filter (fun q => proj q = p)).card = 2 := by
        intro p hp
        simp only [T, mem_filter, mem_sArcs] at hp
        have hadj_prev : G.Adj (p ⟨d + 1, by omega⟩) (p ⟨d, by omega⟩) :=
          G.adj_symm (hp.1.1 d (by omega))
        have hbij : ((T (d + 1)).filter (fun q => proj q = p)).card =
            ((G.neighborFinset (p ⟨d + 1, by omega⟩)).erase (p ⟨d, by omega⟩)).card := by
          refine Finset.card_bij (fun q _ => q ⟨d + 2, by omega⟩) ?_ ?_ ?_
          · intro q hq
            simp only [T, mem_filter, mem_sArcs] at hq
            rw [mem_erase, SimpleGraph.mem_neighborFinset]
            have hqs : q ⟨d + 1, by omega⟩ = p ⟨d + 1, by omega⟩ :=
              congrFun hq.2 ⟨d + 1, by omega⟩
            have hqd : q ⟨d, by omega⟩ = p ⟨d, by omega⟩ :=
              congrFun hq.2 ⟨d, by omega⟩
            refine ⟨?_, ?_⟩
            · rw [← hqd]
              exact (hq.1.1.2 d (by omega)).symm
            · rw [← hqs]
              exact hq.1.1.1 (d + 1) (by omega)
          · intro q1 hq1 q2 hq2 heq
            rw [mem_filter] at hq1 hq2
            funext i
            by_cases hi : i.val ≤ d + 1
            · exact (congrFun hq1.2 ⟨i.val, by omega⟩).trans (congrFun hq2.2 ⟨i.val, by omega⟩).symm
            · have his : i = ⟨d + 2, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [his]
              exact heq
          · intro w hw
            rw [mem_erase, SimpleGraph.mem_neighborFinset] at hw
            refine ⟨fun i => if hi : i.val ≤ d + 1 then p ⟨i.val, by omega⟩ else w, ?_, ?_⟩
            · simp only [T, mem_filter, mem_sArcs]
              refine ⟨⟨hp.1.extend (by omega) hw.2 hw.1, ?_⟩, ?_⟩
              · simpa using hp.2
              · funext i; simp [proj, show i.val ≤ d + 1 by omega]
            · simp
        rw [hbij, Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hadj_prev),
            G.card_neighborFinset_eq_degree, hreg]
      have hsum := Finset.card_eq_sum_card_fiberwise (f := proj)
        (s := T (d + 1)) (t := T d) hmaps
      rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, ih]
      ring
  let S : Finset (Σ d : Fin r, Fin (d.val + 2) → V) := Finset.univ.sigma (fun d => T d.val)
  have hScard : S.card = 2 ^ (r + 1) - 2 := by
    rw [Finset.card_sigma, Finset.sum_congr rfl (fun d _ => hTcard d.val), sum_two_pow_succ]
  let endpt : (Σ d : Fin r, Fin (d.val + 2) → V) → V :=
    fun x => x.2 ⟨x.1.val + 1, by omega⟩
  have hinj : Set.InjOn endpt (S : Set _) := by
    intro ⟨d1, p1⟩ h1 ⟨d2, p2⟩ h2 heq
    dsimp only [endpt] at heq
    simp only [Finset.mem_coe, S, Finset.mem_sigma, mem_univ, true_and, T, mem_filter,
      mem_sArcs] at h1 h2
    rcases h1 with ⟨hp1, hstart1⟩
    rcases h2 with ⟨hp2, hstart2⟩
    have hp1_inj : Function.Injective p1 := sArc_injective_of_girth hg (by omega) hp1
    have hp2_inj : Function.Injective p2 := sArc_injective_of_girth hg (by omega) hp2
    by_contra hne
    by_cases hsame : p1 ⟨0, by omega⟩ = p2 ⟨0, by omega⟩
    · have h1eq : p1 ⟨1, by omega⟩ = p2 ⟨1, by omega⟩ := by
        rcases hstart1 with ⟨h10, h11⟩ | ⟨h10, h11⟩ <;> rcases hstart2 with ⟨h20, h21⟩ | ⟨h20, h21⟩
        · exact h11.trans h21.symm
        · exfalso; exact G.ne_of_adj hvw0 (h20.symm.trans (hsame.symm.trans h10))
        · exfalso; exact G.ne_of_adj hvw0 (h10.symm.trans (hsame.trans h20))
        · exact h11.trans h21.symm
      have hdiv_ex : ∃ (j : ℕ), ∃ (hj : j ≤ min (d1.val + 1) (d2.val + 1)),
          p1 ⟨j, by omega⟩ ≠ p2 ⟨j, by omega⟩ := by
        by_contra hall
        push Not at hall
        by_cases hle : d1.val < d2.val
        · have hpref : p1 ⟨d1.val + 1, by omega⟩ = p2 ⟨d1.val + 1, by omega⟩ :=
            hall (d1.val + 1) (by omega)
          have hdup : p2 ⟨d1.val + 1, by omega⟩ = p2 ⟨d2.val + 1, by omega⟩ :=
            hpref.symm.trans heq
          have := Fin.mk.inj (hp2_inj hdup)
          omega
        · by_cases hgt : d2.val < d1.val
          · have hpref : p1 ⟨d2.val + 1, by omega⟩ = p2 ⟨d2.val + 1, by omega⟩ :=
              hall (d2.val + 1) (by omega)
            have hdup : p1 ⟨d2.val + 1, by omega⟩ = p1 ⟨d1.val + 1, by omega⟩ :=
              hpref.trans heq.symm
            have := Fin.mk.inj (hp1_inj hdup)
            omega
          · have hd_eq : d1 = d2 := Fin.ext (by omega)
            subst hd_eq
            apply hne
            refine Sigma.ext rfl (heq_of_eq ?_)
            funext i
            have hiLt : i.val < d1.val + 2 := i.isLt
            have hi_le : i.val ≤ min (d1.val + 1) (d1.val + 1) := by
              rw [min_self]; omega
            exact hall i.val hi_le
      let j := Nat.find hdiv_ex
      rcases Nat.find_spec hdiv_ex with ⟨hj_le, hj_ne⟩
      have hj_le1 : j ≤ d1.val + 1 := le_trans hj_le (min_le_left _ _)
      have hj_le2 : j ≤ d2.val + 1 := le_trans hj_le (min_le_right _ _)
      have hj_min : ∀ (i : ℕ) (hi : i < j), p1 ⟨i, by omega⟩ = p2 ⟨i, by omega⟩ := by
        intro i hi
        by_contra hne_i
        exact Nat.find_min hdiv_ex hi ⟨by omega, hne_i⟩
      have hj2 : 2 ≤ j := by
        by_contra hlt
        have hj01 : j = 0 ∨ j = 1 := by omega
        rcases hj01 with hj0 | hj1
        · apply hj_ne
          convert hsame using 2 <;> exact Fin.ext (by dsimp; exact hj0)
        · apply hj_ne
          convert h1eq using 2 <;> exact Fin.ext (by dsimp; exact hj1)
      let L1 := d1.val + 2 - j
      let L2 := d2.val + 2 - j
      let a1 : Fin (L1 + 1) → V := fun i => p1 ⟨j - 1 + i.val, by omega⟩
      let a2 : Fin (L2 + 1) → V := fun i => p2 ⟨j - 1 + i.val, by omega⟩
      have ha1_inj : Function.Injective a1 := fun x y h =>
        Fin.ext (by have := Fin.mk.inj (hp1_inj h); omega)
      have ha2_inj : Function.Injective a2 := fun x y h =>
        Fin.ext (by have := Fin.mk.inj (hp2_inj h); omega)
      have ha1_adj : ∀ i : ℕ, (hi : i < L1) → G.Adj (a1 ⟨i, by omega⟩) (a1 ⟨i + 1, by omega⟩) := by
        intro i hi
        have h := hp1.1 (j - 1 + i) (by omega)
        convert h using 2
        exact Fin.ext (by dsimp; omega)
      have ha2_adj : ∀ i : ℕ, (hi : i < L2) → G.Adj (a2 ⟨i, by omega⟩) (a2 ⟨i + 1, by omega⟩) := by
        intro i hi
        have h := hp2.1 (j - 1 + i) (by omega)
        convert h using 2
        exact Fin.ext (by dsimp; omega)
      have hst : a1 ⟨0, by omega⟩ = a2 ⟨0, by omega⟩ := hj_min (j - 1) (by omega)
      have hdf : a1 ⟨1, by omega⟩ ≠ a2 ⟨1, by omega⟩ := by
        convert hj_ne using 2 <;> exact Fin.ext (by dsimp; omega)
      have hmt : a1 ⟨L1, by omega⟩ = a2 ⟨L2, by omega⟩ := by
        convert heq using 2 <;> exact Fin.ext (by dsimp; omega)
      rcases two_injective_arcs_cycle G (by omega) (by omega) ha1_inj ha2_inj ha1_adj ha2_adj
        hst hdf hmt with ⟨L, _, hLle, hcyc⟩
      have hd1lt := d1.isLt
      have hd2lt := d2.isLt
      exact hg L (by omega) hcyc
    · have hopp : ∀ (da db : Fin r) (pa : Fin (da.val + 2) → V) (pb : Fin (db.val + 2) → V),
          IsSArc G (da.val + 1) pa → IsSArc G (db.val + 1) pb →
          Function.Injective pa → Function.Injective pb →
          pa ⟨0, by omega⟩ = w0 → pa ⟨1, by omega⟩ = v0 →
          pb ⟨0, by omega⟩ = v0 → pb ⟨1, by omega⟩ = w0 →
          pa ⟨da.val + 1, by omega⟩ = pb ⟨db.val + 1, by omega⟩ → False := by
        intro da db pa pb hpa hpb hpainj hpbinj hpa0 hpa1 hpb0 hpb1 hend
        by_cases hda0 : da.val = 0
        · have hv0 : v0 = pb ⟨db.val + 1, by omega⟩ := by
            rw [← hpa1]
            have hfin : (⟨1, by omega⟩ : Fin (da.val + 2)) = ⟨da.val + 1, by omega⟩ :=
              Fin.ext (by dsimp; rw [hda0])
            exact (congrArg pa hfin).trans hend
          have hidx : (0 : ℕ) = db.val + 1 := Fin.mk.inj (hpbinj (hpb0.trans hv0))
          omega
        · let a1 : Fin (da.val + 1) → V := fun i => pa ⟨i.val + 1, by omega⟩
          let a2 : Fin (db.val + 2) → V := pb
          have ha1_inj : Function.Injective a1 := fun x y h =>
            Fin.ext (by have := Fin.mk.inj (hpainj h); omega)
          have ha1_adj : ∀ i : ℕ, (hi : i < da.val) →
              G.Adj (a1 ⟨i, by omega⟩) (a1 ⟨i + 1, by omega⟩) := by
            intro i hi
            have h := hpa.1 (i + 1) (by omega)
            convert h using 2
          have hst : a1 ⟨0, by omega⟩ = a2 ⟨0, by omega⟩ := hpa1.trans hpb0.symm
          have hdf : a1 ⟨1, by omega⟩ ≠ a2 ⟨1, by omega⟩ := by
            rw [show a2 ⟨1, by omega⟩ = w0 from hpb1, ← hpa0]
            exact (hpa.2 0 (by omega)).symm
          have hmt : a1 ⟨da.val, by omega⟩ = a2 ⟨db.val + 1, by omega⟩ := hend
          rcases two_injective_arcs_cycle G (by omega) (by omega) ha1_inj hpbinj ha1_adj hpb.1
            hst hdf hmt with ⟨L, _, hLle, hcyc⟩
          have hdalt := da.isLt
          have hdblt := db.isLt
          exact hg L (by omega) hcyc
      rcases hstart1 with ⟨h10, h11⟩ | ⟨h10, h11⟩ <;> rcases hstart2 with ⟨h20, h21⟩ | ⟨h20, h21⟩
      · exact hsame (h10.trans h20.symm)
      · exact hopp d1 d2 p1 p2 hp1 hp2 hp1_inj hp2_inj h10 h11 h20 h21 heq
      · exact hopp d2 d1 p2 p1 hp2 hp1 hp2_inj hp1_inj h20 h21 h10 h11 heq.symm
      · exact hsame (h10.trans h20.symm)
  calc 2 ^ (r + 1) - 2 = S.card := hScard.symm
    _ = (S.image endpt).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset V).card := Finset.card_le_univ _
    _ = Fintype.card V := Finset.card_univ

-- Section 3: Orbit-stabilizer for Aut(G), non-edge-transitive bound, and edge-transitivity

lemma card_top_eq {Γ : Type*} [Group Γ] :
    Nat.card (⊤ : Subgroup Γ) = Nat.card Γ :=
  Nat.card_congr
    { toFun := fun x => x.1
      invFun := fun g => ⟨g, Subgroup.mem_top g⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma card_aut_eq_orbit_mul_stab {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    ∃ O : Finset V, (∀ y, y ∈ O ↔ ∃ g : G ≃g G, g v = y) ∧
      Nat.card (G ≃g G) = O.card * Nat.card (stab G v) := by
  have : Finite (G ≃g G) := finite_aut G
  rcases card_eq_card_orbit_mul_card_stab (Γ := G ≃g G) (α := V)
    (fun g x => g x) (fun _ => rfl) (fun _ _ _ => rfl) ⊤ v with ⟨O, K, hO, hK, hcard⟩
  have hKeq : K = stab G v := by
    ext g
    rw [hK]
    simp only [Subgroup.mem_top, true_and]
    rfl
  rw [card_top_eq, hKeq] at hcard
  exact ⟨O, fun y => by rw [hO]; simp, hcard⟩

lemma card_stab_eq_orbit_mul_arcStab {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v w : V) :
    ∃ O : Finset V, (∀ y, y ∈ O ↔ ∃ g ∈ stab G v, g w = y) ∧
      Nat.card (stab G v) = O.card * Nat.card (arcStab G v w) := by
  have : Finite (G ≃g G) := finite_aut G
  rcases card_eq_card_orbit_mul_card_stab (Γ := G ≃g G) (α := V)
    (fun g x => g x) (fun _ => rfl) (fun _ _ _ => rfl) (stab G v) w with ⟨O, K, hO, hK, hcard⟩
  have hKeq : K = arcStab G v w := by
    ext g
    rw [hK]
    rfl
  rw [hKeq] at hcard
  exact ⟨O, hO, hcard⟩

lemma mem_nbhdStab_conj {V : Type*} {G : SimpleGraph V} (φ g : G ≃g G) (u : V) :
    φ * g * φ⁻¹ ∈ nbhdStab G (φ u) ↔ g ∈ nbhdStab G u := by
  constructor
  · rintro ⟨hv, hn⟩
    refine ⟨?_, fun x hx => ?_⟩
    · have h1 : φ (g (φ.symm (φ u))) = φ u := hv
      rw [φ.symm_apply_apply] at h1
      exact φ.injective h1
    · have h2 : φ (g (φ.symm (φ x))) = φ x := hn (φ x) (φ.map_rel_iff.mpr hx)
      rw [φ.symm_apply_apply] at h2
      exact φ.injective h2
  · rintro ⟨hv, hn⟩
    refine ⟨?_, fun x hx => ?_⟩
    · change φ (g (φ.symm (φ u))) = φ u
      rw [φ.symm_apply_apply, hv]
    · change φ (g (φ.symm x)) = x
      have hx' : G.Adj u (φ.symm x) := by
        have := φ.symm.map_rel_iff.mpr hx
        simpa using this
      rw [hn (φ.symm x) hx', φ.apply_symm_apply]

lemma card_nbhdStab_map {V : Type*} {G : SimpleGraph V} (φ : G ≃g G) (u : V) :
    Nat.card (nbhdStab G (φ u)) = Nat.card (nbhdStab G u) := by
  refine Nat.card_congr
    { toFun := fun g => ⟨φ⁻¹ * g.1 * φ, by
        have h := (mem_nbhdStab_conj φ (φ⁻¹ * g.1 * φ) u).mp
        apply h
        have heq : φ * (φ⁻¹ * g.1 * φ) * φ⁻¹ = g.1 := by group
        rw [heq]
        exact g.2⟩
      invFun := fun g => ⟨φ * g.1 * φ⁻¹, (mem_nbhdStab_conj φ g.1 u).mpr g.2⟩
      left_inv := fun g => Subtype.ext (by group)
      right_inv := fun g => Subtype.ext (by group) }

lemma card_edgeNbhdStab_map {V : Type*} {G : SimpleGraph V} (φ : G ≃g G) (u v : V) :
    Nat.card ((nbhdStab G (φ u) ⊓ nbhdStab G (φ v) : Subgroup (G ≃g G))) =
      Nat.card ((nbhdStab G u ⊓ nbhdStab G v : Subgroup (G ≃g G))) := by
  refine Nat.card_congr
    { toFun := fun g => ⟨φ⁻¹ * g.1 * φ, by
        have heq : φ * (φ⁻¹ * g.1 * φ) * φ⁻¹ = g.1 := by group
        exact ⟨(mem_nbhdStab_conj φ _ u).mp (heq.symm ▸ g.2.1),
               (mem_nbhdStab_conj φ _ v).mp (heq.symm ▸ g.2.2)⟩⟩
      invFun := fun g => ⟨φ * g.1 * φ⁻¹,
        ⟨(mem_nbhdStab_conj φ g.1 u).mpr g.2.1,
         (mem_nbhdStab_conj φ g.1 v).mpr g.2.2⟩⟩
      left_inv := fun g => Subtype.ext (by group)
      right_inv := fun g => Subtype.ext (by group) }

lemma cubic_neighborFinset_eq_triple {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {v w : V} (hvw : G.Adj v w) :
    ∃ a1 a2 : V, G.Adj v a1 ∧ G.Adj v a2 ∧ w ≠ a1 ∧ w ≠ a2 ∧ a1 ≠ a2 ∧
      G.neighborFinset v = {w, a1, a2} := by
  rcases exists_other_neighbor G hreg hvw with ⟨a1, hva1, ha1w⟩
  rcases exists_third_neighbor G hreg hvw hva1 ha1w.symm with ⟨a2, hva2, ha2w, ha2a1⟩
  refine ⟨a1, a2, hva1, hva2, ha1w.symm, ha2w.symm, ha2a1.symm, ?_⟩
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr hvw
    · exact (G.mem_neighborFinset _ _).mpr hva1
    · exact (G.mem_neighborFinset _ _).mpr hva2
  · rw [G.card_neighborFinset_eq_degree, hreg v]
    simp [ha1w.symm, ha2w.symm, ha2a1.symm]

lemma nbhdStab_eq_arcStab_inf_stab {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {v w a1 : V} (hvw : G.Adj v w) (hva1 : G.Adj v a1) (hwa1 : w ≠ a1) :
    nbhdStab G v = arcStab G v w ⊓ stab G a1 := by
  rcases exists_third_neighbor G hreg hvw hva1 hwa1 with ⟨a2, hva2, ha2w, ha2a1⟩
  have hN : G.neighborFinset v = {w, a1, a2} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hvw
      · exact (G.mem_neighborFinset _ _).mpr hva1
      · exact (G.mem_neighborFinset _ _).mpr hva2
    · rw [G.card_neighborFinset_eq_degree, hreg v]
      simp [hwa1, ha2w.symm, ha2a1.symm]
  ext g
  constructor
  · intro hg
    exact ⟨⟨hg.1, hg.2 w hvw⟩, hg.2 a1 hva1⟩
  · rintro ⟨⟨hgv, hgw⟩, hga1⟩
    refine ⟨hgv, fun x hx => ?_⟩
    have hxN : x ∈ G.neighborFinset v := (G.mem_neighborFinset v x).mpr hx
    rw [hN] at hxN
    simp only [mem_insert, mem_singleton] at hxN
    rcases hxN with rfl | rfl | rfl
    · exact hgw
    · exact hga1
    · exact cubic_fix_third_neighbor G hreg g hvw hva1 hva2 hwa1 ha2w.symm ha2a1.symm hgv hgw hga1

lemma card_arcStab_le_two_mul_nbhdStab {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {v w : V} (hvw : G.Adj v w) :
    Nat.card (arcStab G v w) ≤ 2 * Nat.card (nbhdStab G v) := by
  rcases exists_other_neighbor G hreg hvw with ⟨a1, hva1, ha1w⟩
  rw [nbhdStab_eq_arcStab_inf_stab G hreg hvw hva1 ha1w.symm]
  by_cases hfix : ∀ g ∈ arcStab G v w, g a1 = a1
  · have heq : arcStab G v w ⊓ stab G a1 = arcStab G v w := by
      ext g
      exact ⟨fun h => h.1, fun h => ⟨h, hfix g h⟩⟩
    rw [heq]
    omega
  · push Not at hfix
    rcases cubic_orbit_two_of_fixed_edge G hreg (arcStab G v w) hvw hva1 ha1w.symm
      (fun _ hg => hg.1) (fun _ hg => hg.2) hfix with ⟨_, _, _, _, _, hcard, _⟩
    omega

lemma card_arcStab_eq_two_mul_nbhdStab_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {v w : V} (hvw : G.Adj v w) (hne : nbhdStab G v ≠ arcStab G v w) :
    Nat.card (arcStab G v w) = 2 * Nat.card (nbhdStab G v) := by
  rcases exists_other_neighbor G hreg hvw with ⟨a1, hva1, ha1w⟩
  have heq := nbhdStab_eq_arcStab_inf_stab G hreg hvw hva1 ha1w.symm
  have hnot : ∃ g ∈ arcStab G v w, g a1 ≠ a1 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [heq]
    ext g
    exact ⟨fun h => h.1, fun h => ⟨h, hall g h⟩⟩
  rcases cubic_orbit_two_of_fixed_edge G hreg (arcStab G v w) hvw hva1 ha1w.symm
    (fun _ hg => hg.1) (fun _ hg => hg.2) hnot with ⟨_, _, _, _, _, hcard, _⟩
  rw [heq]
  exact hcard

lemma swap_of_mem_arcStab_not_nbhdStab {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {v w a1 a2 : V} (hvw : G.Adj v w) (hva1 : G.Adj v a1) (hva2 : G.Adj v a2)
    (hwa1 : w ≠ a1) (hwa2 : w ≠ a2) (ha12 : a1 ≠ a2)
    {g : G ≃g G} (hg_arc : g ∈ arcStab G v w) (hg_not : g ∉ nbhdStab G v) :
    g a1 = a2 ∧ g a2 = a1 := by
  have hN : G.neighborFinset v = {w, a1, a2} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hvw
      · exact (G.mem_neighborFinset _ _).mpr hva1
      · exact (G.mem_neighborFinset _ _).mpr hva2
    · rw [G.card_neighborFinset_eq_degree, hreg v]
      simp [hwa1, hwa2, ha12]
  have hga1_ne : g a1 ≠ a1 := by
    intro heq
    apply hg_not
    rw [nbhdStab_eq_arcStab_inf_stab G hreg hvw hva1 hwa1]
    exact ⟨hg_arc, heq⟩
  have hga1_mem : g a1 ∈ G.neighborFinset v := by
    rw [SimpleGraph.mem_neighborFinset, ← hg_arc.1]
    exact g.map_rel_iff.mpr hva1
  rw [hN] at hga1_mem
  simp only [mem_insert, mem_singleton] at hga1_mem
  have h1 : g a1 = a2 := by
    rcases hga1_mem with h | h | h
    · exfalso; exact hwa1 (g.injective (hg_arc.2.trans h.symm))
    · exact absurd h hga1_ne
    · exact h
  have hga2_mem : g a2 ∈ G.neighborFinset v := by
    rw [SimpleGraph.mem_neighborFinset, ← hg_arc.1]
    exact g.map_rel_iff.mpr hva2
  rw [hN] at hga2_mem
  simp only [mem_insert, mem_singleton] at hga2_mem
  have h2 : g a2 = a1 := by
    rcases hga2_mem with h | h | h
    · exfalso; exact hwa2 (g.injective (hg_arc.2.trans h.symm))
    · exact h
    · exfalso; exact ha12 (g.injective (h1.trans h.symm))
  exact ⟨h1, h2⟩

/-- Non-edge-transitive case: some vertex stabilizer has order not divisible by 3. -/
lemma nonEdgeTrans_mainBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hi4 : InternallyFourEC G)
    (hArcBnd : ∀ (_hk3 : K3Free G) (_hk23 : K23Free G) {v w : V} (_ : G.Adj v w)
      (H : Subgroup (G ≃g G)), H ≤ arcStab G v w →
      ∃ k : ℕ, Nat.card H = 2 ^ k ∧ 4 * k + (fixSet H).card ≤ Fintype.card V)
    {v : V} (hnot3 : ¬(3 ∣ Nat.card (stab G v))) :
    MainBound G := by
  have : Finite (G ≃g G) := finite_aut G
  have hconn : G.Connected := threeEdgeConnected_connected G hi4.1
  have hw_ex : ∃ w : V, G.Adj v w ∧ stab G v = arcStab G v w := by
    rcases exists_adj_of_cubic G hreg v with ⟨w1, hvw1⟩
    rcases card_stab_eq_orbit_mul_arcStab G v w1 with ⟨O, hO, hcard⟩
    have hOsub : O ⊆ G.neighborFinset v := by
      intro y hy
      rcases (hO y).mp hy with ⟨g, hgv, rfl⟩
      rw [SimpleGraph.mem_neighborFinset, ← hgv]
      exact g.map_rel_iff.mpr hvw1
    have hOpos : 1 ≤ O.card := Finset.card_pos.mpr ⟨w1, (hO w1).mpr ⟨1, (stab G v).one_mem, rfl⟩⟩
    have hOle3 : O.card ≤ 3 := by
      calc O.card ≤ (G.neighborFinset v).card := Finset.card_le_card hOsub
        _ = 3 := by rw [G.card_neighborFinset_eq_degree, hreg v]
    have hOne3 : O.card ≠ 3 := by
      intro h3
      apply hnot3
      exact ⟨Nat.card (arcStab G v w1), by rw [hcard, h3]⟩
    have hO12 : O.card = 1 ∨ O.card = 2 := by omega
    rcases hO12 with h1 | h2
    · rw [h1, one_mul] at hcard
      exact ⟨w1, hvw1, (subgroup_eq_of_le_of_card_eq inf_le_left hcard.symm).symm⟩
    · have hsdiff : (G.neighborFinset v \ O).card = 1 := by
        rw [Finset.card_sdiff_of_subset hOsub, G.card_neighborFinset_eq_degree, hreg v, h2]
      rcases Finset.card_eq_one.mp hsdiff with ⟨w3, hw3eq⟩
      have hw3mem : w3 ∈ G.neighborFinset v \ O := by rw [hw3eq]; simp
      have hvw3 : G.Adj v w3 := (G.mem_neighborFinset v w3).mp (mem_sdiff.mp hw3mem).1
      have hw3notO : w3 ∉ O := (mem_sdiff.mp hw3mem).2
      refine ⟨w3, hvw3, ?_⟩
      ext g
      constructor
      · intro hgv
        refine ⟨hgv, ?_⟩
        have hgw3_N : g w3 ∈ G.neighborFinset v := by
          rw [SimpleGraph.mem_neighborFinset, ← hgv]
          exact g.map_rel_iff.mpr hvw3
        have hgw3_notO : g w3 ∉ O := by
          intro hmem
          rcases (hO (g w3)).mp hmem with ⟨h, hhv, hhw1⟩
          apply hw3notO
          rw [hO]
          refine ⟨g⁻¹ * h, (stab G v).mul_mem ((stab G v).inv_mem hgv) hhv, ?_⟩
          change g.symm (h w1) = w3
          rw [hhw1, g.symm_apply_apply]
        have hgw3_sdiff : g w3 ∈ G.neighborFinset v \ O := mem_sdiff.mpr ⟨hgw3_N, hgw3_notO⟩
        rw [hw3eq, mem_singleton] at hgw3_sdiff
        exact hgw3_sdiff
      · intro hg; exact hg.1
  rcases hw_ex with ⟨w, hvw, hstab_eq⟩
  have haut_le : Nat.card (G ≃g G) ≤ Fintype.card V * Nat.card (arcStab G v w) := by
    rcases card_aut_eq_orbit_mul_stab G v with ⟨O, _, hcard⟩
    rw [hcard, hstab_eq]
    have hOle : O.card ≤ Fintype.card V := by simpa using Finset.card_le_univ O
    exact Nat.mul_le_mul_right _ hOle
  have hset_le : ∀ S : Finset V, Nat.card (setStab G S) ≤ Nat.card (G ≃g G) := by
    intro S
    rw [← card_top_eq (Γ := G ≃g G)]
    exact card_subgroup_le (Γ := G ≃g G) (le_top : setStab G S ≤ ⊤)
  have hge8_k : 8 ≤ Fintype.card V → ∃ k : ℕ, Nat.card (arcStab G v w) = 2 ^ k ∧
      4 * k + 2 ≤ Fintype.card V := by
    intro hn8
    have hk3 : K3Free G := i4ec_k3Free G hreg hi4 (by omega)
    have hk23 : K23Free G := i4ec_k23Free G hreg hi4 hn8
    rcases hArcBnd hk3 hk23 hvw (arcStab G v w) le_rfl with ⟨k, hk, hle⟩
    have hfix2 : 2 ≤ (fixSet (arcStab G v w)).card := by
      have hsub : ({v, w} : Finset V) ⊆ fixSet (arcStab G v w) := by
        intro x hx
        rw [mem_fixSet]
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · intro _ hg; exact hg.1
        · intro _ hg; exact hg.2
      calc 2 = ({v, w} : Finset V).card := (Finset.card_pair (G.ne_of_adj hvw)).symm
        _ ≤ (fixSet (arcStab G v w)).card := Finset.card_le_card hsub
    exact ⟨k, hk, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hn16
    rcases hge8_k (by omega) with ⟨k, hk, hle⟩
    rw [hk] at haut_le
    have hpow4 : (Nat.card (G ≃g G)) ^ 4 ≤ (Fintype.card V) ^ 4 * 2 ^ (4 * k) := by
      calc (Nat.card (G ≃g G)) ^ 4 ≤ (Fintype.card V * 2 ^ k) ^ 4 := Nat.pow_le_pow_left haut_le 4
        _ = (Fintype.card V) ^ 4 * (2 ^ k) ^ 4 := mul_pow _ _ _
        _ = (Fintype.card V) ^ 4 * 2 ^ (4 * k) := by rw [← pow_mul, mul_comm k 4]
    have hlt2 : 2 ^ (4 * k) < 2 ^ (Fintype.card V) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hnpos4 : 0 < (Fintype.card V) ^ 4 := by positivity
    calc (Nat.card (G ≃g G)) ^ 4 ≤ (Fintype.card V) ^ 4 * 2 ^ (4 * k) := hpow4
      _ < (Fintype.card V) ^ 4 * 2 ^ (Fintype.card V) := Nat.mul_lt_mul_of_pos_left hlt2 hnpos4
  · intro hn4
    have h := card_aut_le_factorial G
    rw [hn4] at h
    exact h.trans (by decide)
  · intro hn6
    rcases arcStab_two_group_and_bfs G hreg hconn hvw (arcStab G v w) le_rfl with ⟨k, hk, hle⟩
    have hk2 : k ≤ 2 := by omega
    have h2k : 2 ^ k ≤ 4 := by
      calc 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hk2
        _ = 4 := rfl
    have h24 : Nat.card (G ≃g G) ≤ 24 := by
      rw [hn6, hk] at haut_le
      nlinarith
    exact ⟨by omega, fun S _ _ => (hset_le S).trans (by omega)⟩
  · intro hn8
    rcases hge8_k (by omega) with ⟨k, hk, hle⟩
    have hk1 : k ≤ 1 := by omega
    have h2k : 2 ^ k ≤ 2 := by
      calc 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hk1
        _ = 2 := rfl
    rw [hn8, hk] at haut_le
    nlinarith
  · intro hn10
    rcases hge8_k (by omega) with ⟨k, hk, hle⟩
    have hk2 : k ≤ 2 := by omega
    have h2k : 2 ^ k ≤ 4 := by
      calc 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hk2
        _ = 4 := rfl
    have h40 : Nat.card (G ≃g G) ≤ 40 := by
      rw [hn10, hk] at haut_le
      nlinarith
    exact ⟨by omega, fun S _ _ => (hset_le S).trans (by omega)⟩
  · intro hn12
    rcases hge8_k (by omega) with ⟨k, hk, hle⟩
    have hk2 : k ≤ 2 := by omega
    have h2k : 2 ^ k ≤ 4 := by
      calc 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hk2
        _ = 4 := rfl
    rw [hn12, hk] at haut_le
    nlinarith
  · intro hn14
    rcases hge8_k (by omega) with ⟨k, hk, hle⟩
    have hk3 : k ≤ 3 := by omega
    have h2k : 2 ^ k ≤ 8 := by
      calc 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hk3
        _ = 8 := rfl
    have h112 : Nat.card (G ≃g G) ≤ 112 := by
      rw [hn14, hk] at haut_le
      nlinarith
    exact ⟨by omega, fun S _ _ => (hset_le S).trans (by omega)⟩

/-- Unordered edge-transitivity of Aut(G). -/
def EdgeTrans {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u1 v1 u2 v2 : V, G.Adj u1 v1 → G.Adj u2 v2 →
    ∃ g : G ≃g G, (g u1 = u2 ∧ g v1 = v2) ∨ (g u1 = v2 ∧ g v1 = u2)

lemma stab_trans_nbhd_of_three_dvd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected)
    {v : V} (h3 : 3 ∣ Nat.card (stab G v)) {w1 : V} (hvw1 : G.Adj v w1) :
    (∀ w2 : V, G.Adj v w2 → ∃ g ∈ stab G v, g w1 = w2) ∧
    Nat.card (stab G v) = 3 * Nat.card (arcStab G v w1) := by
  rcases card_stab_eq_orbit_mul_arcStab G v w1 with ⟨O, hO, hcard⟩
  rcases arcStab_two_group_and_bfs G hreg hconn hvw1 (arcStab G v w1) le_rfl with ⟨k, hk, _⟩
  have hOsub : O ⊆ G.neighborFinset v := by
    intro y hy
    rcases (hO y).mp hy with ⟨g, hgv, rfl⟩
    rw [SimpleGraph.mem_neighborFinset, ← hgv]
    exact g.map_rel_iff.mpr hvw1
  have hOpos : 1 ≤ O.card := Finset.card_pos.mpr ⟨w1, (hO w1).mpr ⟨1, (stab G v).one_mem, rfl⟩⟩
  have hOle3 : O.card ≤ 3 := by
    calc O.card ≤ (G.neighborFinset v).card := Finset.card_le_card hOsub
      _ = 3 := by rw [G.card_neighborFinset_eq_degree, hreg v]
  have hcop : Nat.Coprime 3 (2 ^ k) := (by decide : Nat.Coprime 3 2).pow_right k
  have h3O : 3 ∣ O.card := by
    rw [hcard, hk] at h3
    exact (hcop.dvd_mul_right).mp h3
  have hO3 : O.card = 3 := by
    rcases h3O with ⟨m, hm⟩
    omega
  have hOeq : O = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hOsub (by rw [G.card_neighborFinset_eq_degree, hreg v, hO3])
  refine ⟨fun w2 hvw2 => ?_, by rw [hcard, hO3]⟩
  exact (hO w2).mp (hOeq ▸ (G.mem_neighborFinset v w2).mpr hvw2)

lemma edgeTrans_of_forall_three_dvd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected)
    (h3 : ∀ v : V, 3 ∣ Nat.card (stab G v)) :
    EdgeTrans G := by
  have hwalk : ∀ (a b : V) (p : G.Walk a b) (a' b' : V), G.Adj a a' → G.Adj b b' →
      ∃ g : G ≃g G, (g a = b ∧ g a' = b') ∨ (g a = b' ∧ g a' = b) := by
    intro a b p
    induction p with
    | nil =>
      intro a' b' haa' hab'
      rcases (stab_trans_nbhd_of_three_dvd G hreg hconn (h3 _) haa').1 b' hab' with ⟨g, hga, hgb⟩
      exact ⟨g, Or.inl ⟨hga, hgb⟩⟩
    | @cons u x b hux q ih =>
      intro a' b' hua' hbb'
      rcases (stab_trans_nbhd_of_three_dvd G hreg hconn (h3 u) hua').1 x hux with ⟨g1, hg1u, hg1a'⟩
      rcases ih u b' (G.adj_symm hux) hbb' with ⟨g2, ⟨h2x, h2u⟩ | ⟨h2x, h2u⟩⟩
      · refine ⟨g2 * g1, Or.inr ⟨?_, ?_⟩⟩
        · change g2 (g1 u) = b'; rw [hg1u, h2u]
        · change g2 (g1 a') = b; rw [hg1a', h2x]
      · refine ⟨g2 * g1, Or.inl ⟨?_, ?_⟩⟩
        · change g2 (g1 u) = b; rw [hg1u, h2u]
        · change g2 (g1 a') = b'; rw [hg1a', h2x]
  intro u1 v1 u2 v2 h1 h2
  rcases hconn.preconnected u1 u2 with ⟨p⟩
  exact hwalk u1 u2 p v1 v2 h1 h2

lemma edgeTrans_kv_eq_kw_imp_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected)
    (het : EdgeTrans G) {v0 w0 : V} (hvw0 : G.Adj v0 w0)
    (heq : nbhdStab G v0 = nbhdStab G w0) :
    Nat.card (arcStab G v0 w0) ≤ 2 := by
  have hadj_eq : ∀ x y : V, G.Adj x y → nbhdStab G x = nbhdStab G y := by
    intro x y hxy
    rcases het v0 w0 x y hvw0 hxy with ⟨g, ⟨hgv, hgw⟩ | ⟨hgv, hgw⟩⟩
    · ext h
      have hconj : h = g * (g⁻¹ * h * g) * g⁻¹ := by group
      rw [← hgv, ← hgw, hconj, mem_nbhdStab_conj, mem_nbhdStab_conj, heq]
    · ext h
      have hconj : h = g * (g⁻¹ * h * g) * g⁻¹ := by group
      rw [← hgw, ← hgv, hconj, mem_nbhdStab_conj, mem_nbhdStab_conj, heq]
  have hwalk_eq : ∀ a b : V, G.Walk a b → nbhdStab G a = nbhdStab G b := by
    intro a b p
    induction p with
    | nil => rfl
    | @cons x y z hxy _ ih => exact (hadj_eq x y hxy).trans ih
  have hall_eq : ∀ u : V, nbhdStab G v0 = nbhdStab G u := by
    intro u
    rcases hconn.preconnected v0 u with ⟨p⟩
    exact hwalk_eq v0 u p
  have hbot : nbhdStab G v0 = ⊥ := by
    ext g
    simp only [Subgroup.mem_bot]
    constructor
    · intro hg
      ext u
      have hgu : g ∈ nbhdStab G u := hall_eq u ▸ hg
      exact hgu.1
    · rintro rfl; exact (nbhdStab G v0).one_mem
  have hle := card_arcStab_le_two_mul_nbhdStab G hreg hvw0
  rw [hbot] at hle
  simpa using hle

lemma edgeTrans_no_c4 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    (hn8 : 8 ≤ Fintype.card V) (het : EdgeTrans G)
    {v0 w0 : V} (hvw0 : G.Adj v0 w0)
    (hα : ∃ α ∈ nbhdStab G w0, α ∉ nbhdStab G v0)
    (hβ : ∃ β ∈ nbhdStab G v0, β ∉ nbhdStab G w0) :
    ¬HasCycleOfLen G 4 := by
  intro ⟨_, f, hf_inj, hf_adj⟩
  rcases cubic_neighborFinset_eq_triple G hreg hvw0 with
    ⟨a1, a2, hva1, hva2, hwa1, hwa2, ha12, hNv⟩
  rcases cubic_neighborFinset_eq_triple G hreg (G.adj_symm hvw0) with
    ⟨b1, b2, hwb1, hwb2, hvb1, hvb2, hb12, hNw⟩
  rcases hα with ⟨α, hαw, hαnotv⟩
  rcases hβ with ⟨β, hβv, hβnotw⟩
  have hα_arc : α ∈ arcStab G v0 w0 := ⟨hαw.2 v0 (G.adj_symm hvw0), hαw.1⟩
  have hβ_arc : β ∈ arcStab G w0 v0 := ⟨hβv.2 w0 hvw0, hβv.1⟩
  rcases swap_of_mem_arcStab_not_nbhdStab G hreg hvw0 hva1 hva2 hwa1 hwa2 ha12 hα_arc hαnotv with
    ⟨hαa1, hαa2⟩
  rcases swap_of_mem_arcStab_not_nbhdStab G hreg (G.adj_symm hvw0) hwb1 hwb2 hvb1 hvb2 hb12
    hβ_arc hβnotw with ⟨hβb1, hβb2⟩
  -- Map the 4-cycle edge (f 0, f 1) onto {v0, w0}
  have hadj_ab : ∃ a b : V, (a = a1 ∨ a = a2) ∧ (b = b1 ∨ b = b2) ∧ G.Adj a b := by
    have h01 : G.Adj (f 0) (f 1) := hf_adj 0
    have h12 : G.Adj (f 1) (f 2) := hf_adj 1
    have h23 : G.Adj (f 2) (f 3) := hf_adj 2
    have h30 : G.Adj (f 3) (f 0) := hf_adj 3
    rcases het (f 0) (f 1) v0 w0 h01 hvw0 with ⟨g, ⟨hg0, hg1⟩ | ⟨hg0, hg1⟩⟩
    · have hb_mem : g (f 2) ∈ G.neighborFinset w0 := by
        rw [SimpleGraph.mem_neighborFinset, ← hg1]; exact g.map_rel_iff.mpr h12
      have ha_mem : g (f 3) ∈ G.neighborFinset v0 := by
        rw [SimpleGraph.mem_neighborFinset, ← hg0]; exact g.map_rel_iff.mpr (G.adj_symm h30)
      have hb_ne : g (f 2) ≠ v0 := fun h => by
        have := hf_inj (g.injective (h.trans hg0.symm)); omega
      have ha_ne : g (f 3) ≠ w0 := fun h => by
        have := hf_inj (g.injective (h.trans hg1.symm)); omega
      rw [hNw] at hb_mem; rw [hNv] at ha_mem
      simp only [mem_insert, mem_singleton] at hb_mem ha_mem
      exact ⟨g (f 3), g (f 2), ha_mem.resolve_left ha_ne, hb_mem.resolve_left hb_ne,
        G.adj_symm (g.map_rel_iff.mpr h23)⟩
    · have ha_mem : g (f 2) ∈ G.neighborFinset v0 := by
        rw [SimpleGraph.mem_neighborFinset, ← hg1]; exact g.map_rel_iff.mpr h12
      have hb_mem : g (f 3) ∈ G.neighborFinset w0 := by
        rw [SimpleGraph.mem_neighborFinset, ← hg0]; exact g.map_rel_iff.mpr (G.adj_symm h30)
      have ha_ne : g (f 2) ≠ w0 := fun h => by
        have := hf_inj (g.injective (h.trans hg0.symm)); omega
      have hb_ne : g (f 3) ≠ v0 := fun h => by
        have := hf_inj (g.injective (h.trans hg1.symm)); omega
      rw [hNv] at ha_mem; rw [hNw] at hb_mem
      simp only [mem_insert, mem_singleton] at ha_mem hb_mem
      exact ⟨g (f 2), g (f 3), ha_mem.resolve_left ha_ne, hb_mem.resolve_left hb_ne,
        g.map_rel_iff.mpr h23⟩
  rcases hadj_ab with ⟨a, b, ha, hb, hab⟩
  have h11 : G.Adj a1 b1 := by
    have h1b : G.Adj a1 b := by
      rcases ha with rfl | rfl
      · exact hab
      · have h := α.map_rel_iff.mpr hab
        rwa [hαa2, hαw.2 b (by rcases hb with rfl | rfl <;> assumption)] at h
    rcases hb with rfl | rfl
    · exact h1b
    · have h := β.map_rel_iff.mpr h1b
      rwa [hβv.2 a1 hva1, hβb2] at h
  have h21 : G.Adj a2 b1 := by
    have h := α.map_rel_iff.mpr h11
    rwa [hαa1, hαw.2 b1 hwb1] at h
  have h12 : G.Adj a1 b2 := by
    have h := β.map_rel_iff.mpr h11
    rwa [hβv.2 a1 hva1, hβb1] at h
  have h22 : G.Adj a2 b2 := by
    have h := β.map_rel_iff.mpr h21
    rwa [hβv.2 a2 hva2, hβb1] at h
  let U : Finset V := {v0, w0, a1, a2, b1, b2}
  have hUcard : U.card ≤ 6 := by
    have h1 : U.card ≤ ({w0, a1, a2, b1, b2} : Finset V).card + 1 :=
      Finset.card_insert_le v0 ({w0, a1, a2, b1, b2} : Finset V)
    have h2 := Finset.card_insert_le w0 ({a1, a2, b1, b2} : Finset V)
    have h3 := Finset.card_insert_le a1 ({a2, b1, b2} : Finset V)
    have h4 := Finset.card_insert_le a2 ({b1, b2} : Finset V)
    have h5 := Finset.card_insert_le b1 ({b2} : Finset V)
    simp only [Finset.card_singleton] at h5
    omega
  have hUne : U.Nonempty := ⟨v0, by simp [U]⟩
  have hUcne : Uᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl]
    omega
  have hcut := h3e.2 U hUne hUcne
  have hsub_all : ∀ u ∈ U, G.neighborFinset u ⊆ U := by
    have htriple_sub : ∀ (u x y z : V), G.Adj u x → G.Adj u y → G.Adj u z →
        x ≠ y → x ≠ z → y ≠ z → x ∈ U → y ∈ U → z ∈ U → G.neighborFinset u ⊆ U := by
      intro u x y z hux huy huz hxy hxz hyz hxU hyU hzU
      have hNu : G.neighborFinset u = {x, y, z} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro t ht
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact (G.mem_neighborFinset _ _).mpr hux
          · exact (G.mem_neighborFinset _ _).mpr huy
          · exact (G.mem_neighborFinset _ _).mpr huz
        · rw [G.card_neighborFinset_eq_degree, hreg u]; simp [hxy, hxz, hyz]
      rw [hNu]
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    have h_v0_b1 : v0 ≠ b1 := hvb1
    have h_v0_b2 : v0 ≠ b2 := hvb2
    have h_w0_a1 : w0 ≠ a1 := hwa1
    have h_w0_a2 : w0 ≠ a2 := hwa2
    intro u hu
    simp only [U, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact htriple_sub u w0 a1 a2 hvw0 hva1 hva2 hwa1 hwa2 ha12
        (by simp [U]) (by simp [U]) (by simp [U])
    · exact htriple_sub u v0 b1 b2 (G.adj_symm hvw0) hwb1 hwb2 hvb1 hvb2 hb12
        (by simp [U]) (by simp [U]) (by simp [U])
    · exact htriple_sub u v0 b1 b2 (G.adj_symm hva1) h11 h12 h_v0_b1 h_v0_b2 hb12
        (by simp [U]) (by simp [U]) (by simp [U])
    · exact htriple_sub u v0 b1 b2 (G.adj_symm hva2) h21 h22 h_v0_b1 h_v0_b2 hb12
        (by simp [U]) (by simp [U]) (by simp [U])
    · exact htriple_sub u w0 a1 a2 (G.adj_symm hwb1) (G.adj_symm h11) (G.adj_symm h21)
        h_w0_a1 h_w0_a2 ha12 (by simp [U]) (by simp [U]) (by simp [U])
    · exact htriple_sub u w0 a1 a2 (G.adj_symm hwb2) (G.adj_symm h12) (G.adj_symm h22)
        h_w0_a1 h_w0_a2 ha12 (by simp [U]) (by simp [U]) (by simp [U])
  have hzero : cutSize G U = 0 := by
    rw [cutSize_eq_sum_card_inter]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    exact hsub_all u hu
  omega

-- Section 4: Edge counting, BFS layers, and arc-transitive case (Case A)

lemma sum_card_neighbor_inter_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  have h1 : ∑ a ∈ A, (G.neighborFinset a ∩ B).card =
      ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card := by
    have heq : (A ×ˢ B).filter (fun p => G.Adj p.1 p.2) =
        A.biUnion (fun a => (G.neighborFinset a ∩ B).image (fun b => (a, b))) := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_product, mem_biUnion, mem_image, mem_inter,
        SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hadj⟩; exact ⟨a, ha, b, ⟨hadj, hb⟩, rfl, rfl⟩
      · rintro ⟨a', ha', b', ⟨hadj, hb'⟩, rfl, rfl⟩; exact ⟨⟨ha', hb'⟩, hadj⟩
    rw [heq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ =>
        (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
    · intro a1 _ a2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases mem_image.mp hp2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  have h2 : ∑ b ∈ B, (G.neighborFinset b ∩ A).card =
      ((B ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card := by
    have heq : (B ×ˢ A).filter (fun p => G.Adj p.1 p.2) =
        B.biUnion (fun b => (G.neighborFinset b ∩ A).image (fun a => (b, a))) := by
      ext ⟨b, a⟩
      simp only [mem_filter, mem_product, mem_biUnion, mem_image, mem_inter,
        SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hb, ha⟩, hadj⟩; exact ⟨b, hb, a, ⟨hadj, ha⟩, rfl, rfl⟩
      · rintro ⟨b', hb', a', ⟨hadj, ha'⟩, rfl, rfl⟩; exact ⟨⟨hb', ha'⟩, hadj⟩
    rw [heq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun b _ =>
        (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
    · intro b1 _ b2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases mem_image.mp hp2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  rw [h1, h2]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, G.adj_symm hp.2⟩
  · intro p1 _ p2 _ h
    cases p1; cases p2; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  · intro p hp
    simp only [mem_filter, mem_product] at hp
    refine ⟨(p.2, p.1), ?_, rfl⟩
    simp only [mem_filter, mem_product]
    exact ⟨⟨hp.1.2, hp.1.1⟩, G.adj_symm hp.2⟩

lemma card_neighbor_inter_map {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G ≃g G) (A : Finset V)
    (hA : ∀ x, σ x ∈ A ↔ x ∈ A) (u : V) :
    (G.neighborFinset (σ u) ∩ A).card = (G.neighborFinset u ∩ A).card := by
  refine (Finset.card_bij (fun x _ => σ x) ?_ ?_ ?_).symm
  · intro x hx
    rw [mem_inter, SimpleGraph.mem_neighborFinset] at hx ⊢
    exact ⟨σ.map_rel_iff.mpr hx.1, (hA x).mpr hx.2⟩
  · intro x1 _ x2 _ h; exact σ.injective h
  · intro y hy
    rw [mem_inter, SimpleGraph.mem_neighborFinset] at hy
    refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
    rw [mem_inter, SimpleGraph.mem_neighborFinset]
    refine ⟨?_, (hA (σ.symm y)).mp (by simpa using hy.2)⟩
    have := σ.symm.map_rel_iff.mpr hy.1
    simpa using this

lemma bfs_layer2_props {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hg5 : GirthGe G 5) (v0 : V) :
    let V0 : Finset V := {v0}
    let V1 : Finset V := G.neighborFinset v0
    let V2 : Finset V := (V1.biUnion (fun a => G.neighborFinset a)) \ V0
    V0.card = 1 ∧ V1.card = 3 ∧ V2.card = 6 ∧
    Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V1 V2 ∧
    (∀ x ∈ V2, ¬G.Adj v0 x) ∧
    (∀ x ∈ V2, ∃ a ∈ V1, G.Adj a x) ∧
    (∀ x ∈ V2, ∀ a1 ∈ V1, ∀ a2 ∈ V1, G.Adj a1 x → G.Adj a2 x → a1 = a2) ∧
    (∀ x ∈ V2, (G.neighborFinset x ∩ V1).card = 1) ∧
    (∀ σ : G ≃g G, σ v0 = v0 →
      (∀ x, σ x ∈ V1 ↔ x ∈ V1) ∧ (∀ x, σ x ∈ V2 ↔ x ∈ V2)) ∧
    (GirthGe G 6 → ∀ x ∈ V2, ∀ y ∈ V2, ¬G.Adj x y) := by
  intro V0 V1 V2
  have hk3 : K3Free G := by
    intro a b c ⟨hab, hbc, hca⟩
    apply hg5 3 (by omega)
    refine ⟨le_rfl, fun i => if i.val = 0 then a else if i.val = 1 then b else c, ?_, ?_⟩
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
      · exact hab
      · exact hbc
      · exact hca
  have hno4 : ¬HasCycleOfLen G 4 := hg5 4 (by omega)
  have hV0 : V0.card = 1 := Finset.card_singleton v0
  have hV1 : V1.card = 3 := by rw [G.card_neighborFinset_eq_degree, hreg v0]
  have hd01 : Disjoint V0 V1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    rw [mem_singleton] at hx0
    subst hx0
    rw [SimpleGraph.mem_neighborFinset] at hx1
    exact G.ne_of_adj hx1 rfl
  have hd02 : Disjoint V0 V2 := Finset.disjoint_sdiff
  have hd12 : Disjoint V1 V2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_sdiff, mem_biUnion] at hx2
    rcases hx2.1 with ⟨a, ha1, hax⟩
    rw [SimpleGraph.mem_neighborFinset] at hx1 ha1 hax
    exact hk3 v0 a x ⟨ha1, hax, G.adj_symm hx1⟩
  have hnot_adj_v0 : ∀ x ∈ V2, ¬G.Adj v0 x := by
    intro x hx2 hadj
    exact Finset.disjoint_left.mp hd12 ((G.mem_neighborFinset v0 x).mpr hadj) hx2
  have hex_a : ∀ x ∈ V2, ∃ a ∈ V1, G.Adj a x := by
    intro x hx2
    rw [mem_sdiff, mem_biUnion] at hx2
    rcases hx2.1 with ⟨a, ha1, hax⟩
    exact ⟨a, ha1, (G.mem_neighborFinset a x).mp hax⟩
  have huniq_a : ∀ x ∈ V2, ∀ a1 ∈ V1, ∀ a2 ∈ V1, G.Adj a1 x → G.Adj a2 x → a1 = a2 := by
    intro x hx2 a1 ha1 a2 ha2 h1x h2x
    by_contra hne
    apply hno4
    have hv0a1 : G.Adj v0 a1 := (G.mem_neighborFinset v0 a1).mp ha1
    have hv0a2 : G.Adj v0 a2 := (G.mem_neighborFinset v0 a2).mp ha2
    have hxv0 : x ≠ v0 := fun h => by
      subst h; exact Finset.disjoint_left.mp hd02 (mem_singleton_self x) hx2
    have hxa1 : x ≠ a1 := (G.ne_of_adj h1x).symm
    have hxa2 : x ≠ a2 := (G.ne_of_adj h2x).symm
    have ha1v0 : a1 ≠ v0 := (G.ne_of_adj hv0a1).symm
    have ha2v0 : a2 ≠ v0 := (G.ne_of_adj hv0a2).symm
    refine ⟨by omega,
      fun i => if i.val = 0 then v0 else if i.val = 1 then a1 else if i.val = 2 then x else a2,
      ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact absurd hij ha1v0.symm
      · exact absurd hij hxv0.symm
      · exact absurd hij ha2v0.symm
      · exact absurd hij ha1v0
      · exact absurd hij hxa1.symm
      · exact absurd hij hne
      · exact absurd hij hxv0
      · exact absurd hij hxa1
      · exact absurd hij hxa2
      · exact absurd hij ha2v0
      · exact absurd hij (Ne.symm hne)
      · exact absurd hij hxa2.symm
    · intro i
      fin_cases i
      · exact hv0a1
      · exact h1x
      · exact G.adj_symm h2x
      · exact G.adj_symm hv0a2
  have hV2eq : V2 = V1.biUnion (fun a => (G.neighborFinset a).erase v0) := by
    ext x
    simp only [V2, V0, mem_sdiff, mem_biUnion, mem_singleton, mem_erase]
    constructor
    · rintro ⟨⟨a, ha, hax⟩, hxv0⟩; exact ⟨a, ha, hxv0, hax⟩
    · rintro ⟨a, ha, hxv0, hax⟩; exact ⟨⟨a, ha, hax⟩, hxv0⟩
  have hV2 : V2.card = 6 := by
    rw [hV2eq, Finset.card_biUnion]
    · have hterm : ∀ a ∈ V1, ((G.neighborFinset a).erase v0).card = 2 := by
        intro a ha
        have hav0 : v0 ∈ G.neighborFinset a :=
          (G.mem_neighborFinset a v0).mpr (G.adj_symm ((G.mem_neighborFinset v0 a).mp ha))
        rw [Finset.card_erase_of_mem hav0, G.card_neighborFinset_eq_degree, hreg a]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hV1]
    · intro a1 ha1 a2 ha2 hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxV2 : x ∈ V2 := by
        rw [hV2eq]; exact mem_biUnion.mpr ⟨a1, ha1, hx1⟩
      exact hne (huniq_a x hxV2 a1 ha1 a2 ha2
        ((G.mem_neighborFinset a1 x).mp (mem_erase.mp hx1).2)
        ((G.mem_neighborFinset a2 x).mp (mem_erase.mp hx2).2))
  have hinter1 : ∀ x ∈ V2, (G.neighborFinset x ∩ V1).card = 1 := by
    intro x hx2
    rcases hex_a x hx2 with ⟨a, ha1, hax⟩
    have heq : G.neighborFinset x ∩ V1 = {a} := by
      ext b
      simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_singleton]
      constructor
      · rintro ⟨hxb, hb1⟩; exact huniq_a x hx2 b hb1 a ha1 (G.adj_symm hxb) hax
      · rintro rfl; exact ⟨G.adj_symm hax, ha1⟩
    rw [heq, Finset.card_singleton]
  have hpres : ∀ σ : G ≃g G, σ v0 = v0 →
      (∀ x, σ x ∈ V1 ↔ x ∈ V1) ∧ (∀ x, σ x ∈ V2 ↔ x ∈ V2) := by
    intro σ hσ0
    have hV1p : ∀ x, σ x ∈ V1 ↔ x ∈ V1 := by
      intro x
      simp only [V1, SimpleGraph.mem_neighborFinset]
      conv_lhs => rw [← hσ0]
      exact σ.map_rel_iff
    refine ⟨hV1p, fun x => ?_⟩
    simp only [V2, V0, mem_sdiff, mem_biUnion, mem_singleton, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨⟨a, ha1, haσx⟩, hne⟩
      refine ⟨⟨σ.symm a, (hV1p (σ.symm a)).mp (by simpa using ha1), ?_⟩,
        fun h => hne (by rw [h, hσ0])⟩
      have := σ.symm.map_rel_iff.mpr haσx
      simpa using this
    · rintro ⟨⟨a, ha1, hax⟩, hne⟩
      exact ⟨⟨σ a, (hV1p a).mpr ha1, σ.map_rel_iff.mpr hax⟩,
        fun h => hne (σ.injective (h.trans hσ0.symm))⟩
  have hno_edge_V2 : GirthGe G 6 → ∀ x ∈ V2, ∀ y ∈ V2, ¬G.Adj x y := by
    intro hg6 x hx2 y hy2 hxy
    rcases hex_a x hx2 with ⟨a, ha1, hax⟩
    rcases hex_a y hy2 with ⟨b, hb1, hby⟩
    by_cases hab : a = b
    · subst hab
      exact hk3 a x y ⟨hax, hxy, G.adj_symm hby⟩
    · apply hg6 5 (by omega)
      have hv0a : G.Adj v0 a := (G.mem_neighborFinset v0 a).mp ha1
      have hv0b : G.Adj v0 b := (G.mem_neighborFinset v0 b).mp hb1
      have hne_0a : v0 ≠ a := G.ne_of_adj hv0a
      have hne_0b : v0 ≠ b := G.ne_of_adj hv0b
      have hne_0x : v0 ≠ x := fun h => Finset.disjoint_left.mp hd02 (mem_singleton.mpr h.symm) hx2
      have hne_0y : v0 ≠ y := fun h => Finset.disjoint_left.mp hd02 (mem_singleton.mpr h.symm) hy2
      have hne_ax : a ≠ x := G.ne_of_adj hax
      have hne_ay : a ≠ y := fun h => Finset.disjoint_left.mp hd12 (h ▸ ha1) hy2
      have hne_bx : b ≠ x := fun h => Finset.disjoint_left.mp hd12 (h ▸ hb1) hx2
      have hne_by : b ≠ y := G.ne_of_adj hby
      have hne_xy : x ≠ y := G.ne_of_adj hxy
      refine ⟨by omega,
        fun i => if i.val = 0 then v0 else if i.val = 1 then a else
          if i.val = 2 then x else if i.val = 3 then y else b, ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
        · exact absurd hij hne_0a
        · exact absurd hij hne_0x
        · exact absurd hij hne_0y
        · exact absurd hij hne_0b
        · exact absurd hij hne_0a.symm
        · exact absurd hij hne_ax
        · exact absurd hij hne_ay
        · exact absurd hij hab
        · exact absurd hij hne_0x.symm
        · exact absurd hij hne_ax.symm
        · exact absurd hij hne_xy
        · exact absurd hij hne_bx.symm
        · exact absurd hij hne_0y.symm
        · exact absurd hij hne_ay.symm
        · exact absurd hij hne_xy.symm
        · exact absurd hij hne_by.symm
        · exact absurd hij hne_0b.symm
        · exact absurd hij (Ne.symm hab)
        · exact absurd hij hne_bx
        · exact absurd hij hne_by
      · intro i
        fin_cases i
        · exact hv0a
        · exact hax
        · exact hxy
        · exact G.adj_symm hby
        · exact G.adj_symm hv0b
  exact ⟨hV0, hV1, hV2, hd01, hd02, hd12, hnot_adj_v0, hex_a, huniq_a, hinter1, hpres, hno_edge_V2⟩

lemma arcTrans_no_n12_s3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    (hn12 : Fintype.card V = 12) (hg5 : GirthGe G 5)
    (h3trans : IsSArcTrans G 3) (v0 : V) : False := by
  let V0 : Finset V := {v0}
  let V1 : Finset V := G.neighborFinset v0
  let V2 : Finset V := (V1.biUnion (fun a => G.neighborFinset a)) \ V0
  rcases bfs_layer2_props G hreg hg5 v0 with
    ⟨hV0, hV1, hV2, hd01, hd02, hd12, hnot_adj_v0, hex_a, _, hinter1, hpres, _⟩
  let U : Finset V := V0 ∪ V1 ∪ V2
  have hUcard : U.card = 10 := by
    have hd012 : Disjoint (V0 ∪ V1) V2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
    rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01, hV0, hV1, hV2]
  let V3 : Finset V := Uᶜ
  have hV3card : V3.card = 2 := by rw [Finset.card_compl, hUcard, hn12]
  have h2trans : IsSArcTrans G 2 := h3trans.mono G hreg (by omega) (by omega)
  have hV2card : V2.card = 6 := hV2
  have hV2_ne : V2.Nonempty := Finset.card_pos.mp (by omega)
  rcases hV2_ne with ⟨x0, hx0⟩
  let d := (G.neighborFinset x0 ∩ V2).card
  have hconst_d : ∀ x ∈ V2, (G.neighborFinset x ∩ V2).card = d := by
    intro x hx
    rcases hex_a x0 hx0 with ⟨a0, ha0, ha0x0⟩
    rcases hex_a x hx with ⟨a, ha, hax⟩
    let p : Fin 3 → V := fun i => if i.val = 0 then v0 else if i.val = 1 then a0 else x0
    let q : Fin 3 → V := fun i => if i.val = 0 then v0 else if i.val = 1 then a else x
    have hp : IsSArc G 2 p := by
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have hi01 : i = 0 ∨ i = 1 := by omega
        rcases hi01 with rfl | rfl
        · exact (G.mem_neighborFinset v0 a0).mp ha0
        · exact ha0x0
      · have hi0 : i = 0 := by omega
        subst hi0
        exact fun h => Finset.disjoint_left.mp hd02 (mem_singleton.mpr h.symm) hx0
    have hq : IsSArc G 2 q := by
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have hi01 : i = 0 ∨ i = 1 := by omega
        rcases hi01 with rfl | rfl
        · exact (G.mem_neighborFinset v0 a).mp ha
        · exact hax
      · have hi0 : i = 0 := by omega
        subst hi0
        exact fun h => Finset.disjoint_left.mp hd02 (mem_singleton.mpr h.symm) hx
    rcases h2trans p q hp hq with ⟨σ, hσ⟩
    have hσ0 : σ v0 = v0 := hσ 0
    have hσx : σ x0 = x := hσ 2
    rw [← hσx]
    exact card_neighbor_inter_map G σ V2 (hpres σ hσ0).2 x0
  have hsplit_V2 : ∀ x ∈ V2, (G.neighborFinset x ∩ V2).card + (G.neighborFinset x \ U).card = 2 := by
    intro x hx
    have hdisj_N : Disjoint (G.neighborFinset x) V0 := by
      rw [Finset.disjoint_right]
      intro y hy0 hyN
      rw [mem_singleton] at hy0
      subst hy0
      exact hnot_adj_v0 x hx (G.adj_symm ((G.mem_neighborFinset x y).mp hyN))
    have hpart : G.neighborFinset x ∩ U = (G.neighborFinset x ∩ V1) ∪ (G.neighborFinset x ∩ V2) := by
      ext y
      simp only [U, mem_inter, mem_union]
      constructor
      · rintro ⟨hyN, (hy0 | hy1) | hy2⟩
        · exact absurd hy0 (Finset.disjoint_left.mp hdisj_N hyN)
        · exact Or.inl ⟨hyN, hy1⟩
        · exact Or.inr ⟨hyN, hy2⟩
      · rintro (⟨hyN, hy1⟩ | ⟨hyN, hy2⟩)
        · exact ⟨hyN, Or.inl (Or.inr hy1)⟩
        · exact ⟨hyN, Or.inr hy2⟩
    have hdN12 : Disjoint (G.neighborFinset x ∩ V1) (G.neighborFinset x ∩ V2) :=
      Finset.disjoint_of_subset_left inter_subset_right
        (Finset.disjoint_of_subset_right inter_subset_right hd12)
    have htot := Finset.card_inter_add_card_sdiff (G.neighborFinset x) U
    rw [hpart, Finset.card_union_of_disjoint hdN12, hinter1 x hx,
        G.card_neighborFinset_eq_degree, hreg x] at htot
    omega
  have hd_le2 : d ≤ 2 := by have := hsplit_V2 x0 hx0; omega
  have hU_nbhd_01 : ∀ u ∈ V0 ∪ V1, G.neighborFinset u ⊆ U := by
    intro u hu y hy
    simp only [U, mem_union] at hu ⊢
    rcases hu with hu0 | hu1
    · rw [mem_singleton] at hu0; subst hu0
      exact Or.inl (Or.inr hy)
    · by_cases hy0 : y ∈ V0
      · exact Or.inl (Or.inl hy0)
      · exact Or.inr (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨u, hu1, hy⟩, hy0⟩)
  interval_cases hd_val : d
  · -- d = 0: every x in V2 has 2 edges to V3, so cutSize U >= 12 > 6 = 3 * |V3|
    have hcut_ge12 : 12 ≤ cutSize G U := by
      rw [cutSize_eq_sum_card_inter]
      have hsub : V2 ⊆ U := subset_union_right
      have h1 : ∑ x ∈ V2, (G.neighborFinset x \ U).card ≤ ∑ u ∈ U, (G.neighborFinset u \ U).card :=
        Finset.sum_le_sum_of_subset hsub
      have h2 : ∑ x ∈ V2, (G.neighborFinset x \ U).card = 12 := by
        have hterm : ∀ x ∈ V2, (G.neighborFinset x \ U).card = 2 := by
          intro x hx
          have hs := hsplit_V2 x hx
          have hc := hconst_d x hx
          omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hV2]
      omega
    have hcut_le6 : cutSize G U ≤ 6 := by
      rw [← cutSize_compl G U]
      change cutSize G V3 ≤ 6
      have hsum := sum_degree_eq_internal_plus_cut G V3
      have hdeg : ∑ u ∈ V3, G.degree u = 6 := by simp [hreg.degree_eq, hV3card]
      omega
    omega
  · -- d = 1: x0 has 1 neighbor x' in V2 and 1 neighbor z in V3; contradicts 3-arc-transitivity
    have hx'_ex : (G.neighborFinset x0 ∩ V2).Nonempty := Finset.card_pos.mp (by omega)
    have hz_ex : (G.neighborFinset x0 \ U).Nonempty := by
      have hs := hsplit_V2 x0 hx0
      exact Finset.card_pos.mp (by omega)
    rcases hx'_ex with ⟨x', hx'⟩
    rcases hz_ex with ⟨z, hz⟩
    rw [mem_inter, SimpleGraph.mem_neighborFinset] at hx'
    rw [mem_sdiff, SimpleGraph.mem_neighborFinset] at hz
    rcases hex_a x0 hx0 with ⟨a0, ha0, ha0x0⟩
    have hv0a0 : G.Adj v0 a0 := (G.mem_neighborFinset v0 a0).mp ha0
    have ha0_ne_x' : a0 ≠ x' := fun h => Finset.disjoint_left.mp hd12 (h ▸ ha0) hx'.2
    have ha0_ne_z : a0 ≠ z := fun h => hz.2 (by simp [U, V1, h ▸ ha0])
    have hv0_ne_x0 : v0 ≠ x0 := fun h => Finset.disjoint_left.mp hd02 (mem_singleton.mpr h.symm) hx0
    let p : Fin 4 → V := fun i =>
      if i.val = 0 then v0 else if i.val = 1 then a0 else if i.val = 2 then x0 else x'
    let q : Fin 4 → V := fun i =>
      if i.val = 0 then v0 else if i.val = 1 then a0 else if i.val = 2 then x0 else z
    have hp : IsSArc G 3 p := by
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi' with rfl | rfl | rfl
        · exact hv0a0
        · exact ha0x0
        · exact hx'.1
      · have hi' : i = 0 ∨ i = 1 := by omega
        rcases hi' with rfl | rfl
        · exact hv0_ne_x0
        · exact ha0_ne_x'
    have hq : IsSArc G 3 q := by
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi' with rfl | rfl | rfl
        · exact hv0a0
        · exact ha0x0
        · exact hz.1
      · have hi' : i = 0 ∨ i = 1 := by omega
        rcases hi' with rfl | rfl
        · exact hv0_ne_x0
        · exact ha0_ne_z
    rcases h3trans p q hp hq with ⟨σ, hσ⟩
    have hσ0 : σ v0 = v0 := hσ 0
    have hσ3 : σ x' = z := hσ 3
    have hzV2 : z ∈ V2 := hσ3 ▸ (hpres σ hσ0).2 x' |>.mpr hx'.2
    exact hz.2 (by simp [U, hzV2])
  · -- d = 2: cutSize U = 0, contradicting ThreeEdgeConnected
    have hUcne : Uᶜ.Nonempty := by
      change V3.Nonempty
      exact Finset.card_pos.mp (by omega)
    have hcut := h3e.2 U (Finset.card_pos.mp (by omega)) hUcne
    have hzero : cutSize G U = 0 := by
      rw [cutSize_eq_sum_card_inter]
      refine Finset.sum_eq_zero fun u hu => ?_
      simp only [U, mem_union] at hu
      rcases hu with hu01 | hu2
      · rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
        exact hU_nbhd_01 u (mem_union.mpr hu01)
      · have hs := hsplit_V2 u hu2
        have hc := hconst_d u hu2
        omega
    omega

lemma arcTrans_no_n16_18_s4 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    (hn16 : 16 ≤ Fintype.card V) (hn18 : Fintype.card V ≤ 18) (hg6 : GirthGe G 6)
    (h4trans : IsSArcTrans G 4) (v0 : V) : False := by
  have hg5 : GirthGe G 5 := fun L hL => hg6 L (by omega)
  let V0 : Finset V := {v0}
  let V1 : Finset V := G.neighborFinset v0
  let V2 : Finset V := (V1.biUnion (fun a => G.neighborFinset a)) \ V0
  rcases bfs_layer2_props G hreg hg5 v0 with
    ⟨hV0, hV1, hV2, hd01, hd02, hd12, hnot_adj_v0, hex_a, _, hinter1, hpres, hno_edge_V2⟩
  have hnoV2 := hno_edge_V2 hg6
  let V3 : Finset V := (V2.biUnion (fun x => G.neighborFinset x)) \ V1
  have hd03 : Disjoint V0 V3 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz3
    rw [mem_singleton] at hz0; subst hz0
    rw [mem_sdiff, mem_biUnion] at hz3
    rcases hz3.1 with ⟨x, hx2, hxz⟩
    exact hnot_adj_v0 x hx2 (G.adj_symm ((G.mem_neighborFinset x z).mp hxz))
  have hd13 : Disjoint V1 V3 := Finset.disjoint_sdiff
  have hd23 : Disjoint V2 V3 := by
    rw [Finset.disjoint_left]
    intro z hz2 hz3
    rw [mem_sdiff, mem_biUnion] at hz3
    rcases hz3.1 with ⟨x, hx2, hxz⟩
    exact hnoV2 x hx2 z hz2 ((G.mem_neighborFinset x z).mp hxz)
  let W : Finset V := V0 ∪ V1 ∪ V2 ∪ V3
  have hWcard : W.card = 10 + V3.card := by
    have hd012 : Disjoint (V0 ∪ V1) V2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
    have hd0123 : Disjoint (V0 ∪ V1 ∪ V2) V3 :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
    rw [Finset.card_union_of_disjoint hd0123, Finset.card_union_of_disjoint hd012,
        Finset.card_union_of_disjoint hd01, hV0, hV1, hV2]
  have hV3le8 : V3.card ≤ 8 := by
    have hle : W.card ≤ Fintype.card V := by simpa using Finset.card_le_univ W
    omega
  have hxV3_card : ∀ x ∈ V2, (G.neighborFinset x ∩ V3).card = 2 := by
    intro x hx2
    have heq : G.neighborFinset x ∩ V3 = G.neighborFinset x \ V1 := by
      ext y
      simp only [V3, mem_inter, mem_sdiff, mem_biUnion]
      constructor
      · rintro ⟨hyN, _, hy1⟩; exact ⟨hyN, hy1⟩
      · rintro ⟨hyN, hy1⟩; exact ⟨hyN, ⟨x, hx2, hyN⟩, hy1⟩
    rw [heq]
    have htot := Finset.card_inter_add_card_sdiff (G.neighborFinset x) V1
    rw [hinter1 x hx2, G.card_neighborFinset_eq_degree, hreg x] at htot
    omega
  have hsum12 : ∑ z ∈ V3, (G.neighborFinset z ∩ V2).card = 12 := by
    rw [← sum_card_neighbor_inter_comm G V2 V3, Finset.sum_congr rfl hxV3_card,
        Finset.sum_const, smul_eq_mul, hV2]
  have hV3ne : V3.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hsum12
    simp at hsum12
  rcases hV3ne with ⟨z0, hz0⟩
  have h3trans : IsSArcTrans G 3 := h4trans.mono G hreg (by omega) (by omega)
  let d := (G.neighborFinset z0 ∩ V2).card
  have hconst_d : ∀ z ∈ V3, (G.neighborFinset z ∩ V2).card = d := by
    intro z hz
    have h3arc : ∀ u ∈ V3, ∃ a ∈ V1, ∃ x ∈ V2, G.Adj a x ∧ G.Adj x u := by
      intro u hu
      rw [mem_sdiff, mem_biUnion] at hu
      rcases hu.1 with ⟨x, hx2, hxu⟩
      rcases hex_a x hx2 with ⟨a, ha1, hax⟩
      exact ⟨a, ha1, x, hx2, hax, (G.mem_neighborFinset x u).mp hxu⟩
    rcases h3arc z0 hz0 with ⟨a0, ha0, x0, hx0, ha0x0, hx0z0⟩
    rcases h3arc z hz with ⟨a, ha, x, hx, hax, hxz⟩
    let p : Fin 4 → V := fun i =>
      if i.val = 0 then v0 else if i.val = 1 then a0 else if i.val = 2 then x0 else z0
    let q : Fin 4 → V := fun i =>
      if i.val = 0 then v0 else if i.val = 1 then a else if i.val = 2 then x else z
    have hp : IsSArc G 3 p := by
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi' with rfl | rfl | rfl
        · exact (G.mem_neighborFinset v0 a0).mp ha0
        · exact ha0x0
        · exact hx0z0
      · have hi' : i = 0 ∨ i = 1 := by omega
        rcases hi' with rfl | rfl
        · intro h; dsimp only [p] at h
          exact Finset.disjoint_left.mp hd02 (mem_singleton.mpr h.symm) hx0
        · intro h; change a0 = z0 at h
          exact Finset.disjoint_left.mp hd13 (h ▸ ha0) hz0
    have hq : IsSArc G 3 q := by
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi' with rfl | rfl | rfl
        · exact (G.mem_neighborFinset v0 a).mp ha
        · exact hax
        · exact hxz
      · have hi' : i = 0 ∨ i = 1 := by omega
        rcases hi' with rfl | rfl
        · intro h; change v0 = x at h
          exact Finset.disjoint_left.mp hd02 (mem_singleton.mpr h.symm) hx
        · intro h; change a = z at h
          exact Finset.disjoint_left.mp hd13 (h ▸ ha) hz
    rcases h3trans p q hp hq with ⟨σ, hσ⟩
    have hσ0 : σ v0 = v0 := hσ 0
    have hσ3 : σ z0 = z := hσ 3
    rw [← hσ3]
    exact card_neighbor_inter_map G σ V2 (hpres σ hσ0).2 z0
  have hmul12 : V3.card * d = 12 := by
    rw [← hsum12, Finset.sum_congr rfl hconst_d, Finset.sum_const, smul_eq_mul]
  have hd_ge1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, mul_zero] at hmul12
    omega
  have hd_le3 : d ≤ 3 := by
    calc d ≤ (G.neighborFinset z0).card := Finset.card_le_card inter_subset_left
      _ = 3 := by rw [G.card_neighborFinset_eq_degree, hreg z0]
  interval_cases hd_val : d
  · -- d = 1 => V3.card = 12 > 8
    omega
  · -- d = 2: z0 has two neighbors x1, x2 in V2 and a third neighbor y not in V2; contradicts 4-arc-trans
    rcases Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset z0 ∩ V2).card) with
      ⟨x1, hx1m, x2, hx2m, hx12⟩
    have hsdiff_pos : 0 < (G.neighborFinset z0 \ V2).card := by
      have htot := Finset.card_inter_add_card_sdiff (G.neighborFinset z0) V2
      rw [G.card_neighborFinset_eq_degree, hreg z0] at htot
      omega
    rcases Finset.card_pos.mp hsdiff_pos with ⟨y, hym⟩
    rw [mem_inter, SimpleGraph.mem_neighborFinset] at hx1m hx2m
    rw [mem_sdiff, SimpleGraph.mem_neighborFinset] at hym
    rcases hex_a x1 hx1m.2 with ⟨a1, ha1, ha1x1⟩
    have hv0a1 : G.Adj v0 a1 := (G.mem_neighborFinset v0 a1).mp ha1
    have hx1_ne_y : x1 ≠ y := fun h => hym.2 (h ▸ hx1m.2)
    let p : Fin 5 → V := fun i =>
      if i.val = 0 then v0 else if i.val = 1 then a1 else
        if i.val = 2 then x1 else if i.val = 3 then z0 else x2
    let q : Fin 5 → V := fun i =>
      if i.val = 0 then v0 else if i.val = 1 then a1 else
        if i.val = 2 then x1 else if i.val = 3 then z0 else y
    have hp : IsSArc G 4 p := by
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hi' with rfl | rfl | rfl | rfl
        · exact hv0a1
        · exact ha1x1
        · exact G.adj_symm hx1m.1
        · exact hx2m.1
      · have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi' with rfl | rfl | rfl
        · intro h; dsimp only [p] at h
          exact Finset.disjoint_left.mp hd02 (mem_singleton.mpr h.symm) hx1m.2
        · intro h; change a1 = z0 at h
          exact Finset.disjoint_left.mp hd13 (h ▸ ha1) hz0
        · exact hx12
    have hq : IsSArc G 4 q := by
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hi' with rfl | rfl | rfl | rfl
        · exact hv0a1
        · exact ha1x1
        · exact G.adj_symm hx1m.1
        · exact hym.1
      · have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi' with rfl | rfl | rfl
        · intro h; change v0 = x1 at h
          exact Finset.disjoint_left.mp hd02 (mem_singleton.mpr h.symm) hx1m.2
        · intro h; change a1 = z0 at h
          exact Finset.disjoint_left.mp hd13 (h ▸ ha1) hz0
        · exact hx1_ne_y
    rcases h4trans p q hp hq with ⟨σ, hσ⟩
    have hσ0 : σ v0 = v0 := hσ 0
    have hσ4 : σ x2 = y := hσ 4
    have hyV2 : y ∈ V2 := hσ4 ▸ ((hpres σ hσ0).2 x2).mpr hx2m.2
    exact hym.2 hyV2
  · -- d = 3 => V3.card = 4 => W.card = 14 < n and cutSize W = 0
    have hV3_4 : V3.card = 4 := by omega
    have hW14 : W.card = 14 := by omega
    have hWcne : Wᶜ.Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, hW14]
      omega
    have hcut := h3e.2 W (Finset.card_pos.mp (by omega)) hWcne
    have hzero : cutSize G W = 0 := by
      rw [cutSize_eq_sum_card_inter]
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      simp only [W, mem_union] at hu
      rcases hu with ((hu0 | hu1) | hu2) | hu3
      · rw [mem_singleton] at hu0; subst hu0
        intro y hy; simp [W, V1, hy]
      · intro y hy
        by_cases hy0 : y ∈ V0
        · simp [W, hy0]
        · have hy2 : y ∈ V2 := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨u, hu1, hy⟩, hy0⟩
          simp [W, hy2]
      · intro y hy
        by_cases hy1 : y ∈ V1
        · simp [W, hy1]
        · have hy3 : y ∈ V3 := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨u, hu2, hy⟩, hy1⟩
          simp [W, hy3]
      · have hc := hconst_d u hu3
        have hsub : G.neighborFinset u ⊆ V2 := by
          have heq : G.neighborFinset u ∩ V2 = G.neighborFinset u :=
            Finset.eq_of_subset_of_card_le inter_subset_left
              (by rw [G.card_neighborFinset_eq_degree, hreg u]; omega)
          intro y hy
          exact (mem_inter.mp (heq.symm ▸ hy)).2
        intro y hy
        have hy2 := hsub hy
        simp [W, hy2]
    omega

lemma four_mul_add_three_le_two_pow_sub_two {s : ℕ} (hs : 5 ≤ s) :
    4 * s + 3 ≤ 2 ^ s - 2 := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hs5 : s = 4
    · subst hs5; norm_num
    · have ih' := ih (by omega)
      have hge16 : 16 ≤ 2 ^ s := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [pow_succ]; ring
      omega

/-- Case A: edge-transitive and arc-transitive (some automorphism swaps v0 and w0). -/
lemma arcTrans_mainBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hi4 : InternallyFourEC G)
    (hArcBnd : ∀ (_hk3 : K3Free G) (_hk23 : K23Free G) {v w : V} (_ : G.Adj v w)
      (H : Subgroup (G ≃g G)), H ≤ arcStab G v w →
      ∃ k : ℕ, Nat.card H = 2 ^ k ∧ 4 * k + (fixSet H).card ≤ Fintype.card V)
    (h3 : ∀ v : V, 3 ∣ Nat.card (stab G v))
    {v0 w0 : V} (hvw0 : G.Adj v0 w0)
    (hswap : ∃ ρ : G ≃g G, ρ v0 = w0 ∧ ρ w0 = v0) :
    MainBound G := by
  have : Finite (G ≃g G) := finite_aut G
  have hconn : G.Connected := threeEdgeConnected_connected G hi4.1
  have het : EdgeTrans G := edgeTrans_of_forall_three_dvd G hreg hconn h3
  rcases hswap with ⟨ρ, hρv, hρw⟩
  have h1trans : IsSArcTrans G 1 := by
    have hto : ∀ a b : V, G.Adj a b → ∃ g : G ≃g G, g v0 = a ∧ g w0 = b := by
      intro a b hab
      rcases het v0 w0 a b hvw0 hab with ⟨g, ⟨hgv, hgw⟩ | ⟨hgv, hgw⟩⟩
      · exact ⟨g, hgv, hgw⟩
      · refine ⟨g * ρ, ?_, ?_⟩
        · change g (ρ v0) = a; rw [hρv, hgw]
        · change g (ρ w0) = b; rw [hρw, hgv]
    intro p q hp hq
    rcases hto (p 0) (p 1) (hp.1 0 (by omega)) with ⟨g1, h10, h11⟩
    rcases hto (q 0) (q 1) (hq.1 0 (by omega)) with ⟨g2, h20, h21⟩
    refine ⟨g2 * g1⁻¹, fun i => ?_⟩
    fin_cases i
    · change g2 (g1.symm (p 0)) = q 0; rw [← h10, g1.symm_apply_apply, h20]
    · change g2 (g1.symm (p 1)) = q 1; rw [← h11, g1.symm_apply_apply, h21]
  have hvtrans : ∀ x y : V, ∃ g : G ≃g G, g x = y := by
    intro x y
    rcases exists_adj_of_cubic G hreg x with ⟨x', hxx'⟩
    rcases exists_adj_of_cubic G hreg y with ⟨y', hyy'⟩
    let p : Fin 2 → V := fun i => if i.val = 0 then x else x'
    let q : Fin 2 → V := fun i => if i.val = 0 then y else y'
    have hp : IsSArc G 1 p := ⟨fun i hi => by have hi0 : i = 0 := by omega
                                              subst hi0; exact hxx', fun _ hi => by omega⟩
    have hq : IsSArc G 1 q := ⟨fun i hi => by have hi0 : i = 0 := by omega
                                              subst hi0; exact hyy', fun _ hi => by omega⟩
    rcases h1trans p q hp hq with ⟨g, hg⟩
    exact ⟨g, hg 0⟩
  have hsetStab_half : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty →
      2 * Nat.card (setStab G S) ≤ Nat.card (G ≃g G) := by
    intro S ⟨a, ha⟩ ⟨b, hb⟩
    rw [← card_top_eq (Γ := G ≃g G)]
    refine two_mul_card_le_of_lt (lt_of_le_of_ne le_top ?_)
    intro htop
    rcases hvtrans a b with ⟨g, hgab⟩
    have hgS : g ∈ setStab G S := htop.symm ▸ Subgroup.mem_top g
    exact (mem_compl.mp hb) (hgab ▸ (hgS a).mpr ha)
  have hcard_aut_eq : Nat.card (G ≃g G) = Fintype.card V * 3 * Nat.card (arcStab G v0 w0) := by
    rcases card_aut_eq_orbit_mul_stab G v0 with ⟨O, hO, hcard⟩
    have hOuniv : O = Finset.univ := by
      ext y; simp only [mem_univ, iff_true]; exact (hO y).mpr (hvtrans v0 y)
    have hstab3 := (stab_trans_nbhd_of_three_dvd G hreg hconn (h3 v0) hvw0).2
    rw [hcard, hOuniv, Finset.card_univ, hstab3, mul_assoc]
  have hge8_k : 8 ≤ Fintype.card V → ∃ k : ℕ, Nat.card (arcStab G v0 w0) = 2 ^ k ∧
      4 * k + 2 ≤ Fintype.card V := by
    intro hn8
    have hk3 : K3Free G := i4ec_k3Free G hreg hi4 (by omega)
    have hk23 : K23Free G := i4ec_k23Free G hreg hi4 hn8
    rcases hArcBnd hk3 hk23 hvw0 (arcStab G v0 w0) le_rfl with ⟨k, hk, hle⟩
    have hfix2 : 2 ≤ (fixSet (arcStab G v0 w0)).card := by
      have hsub : ({v0, w0} : Finset V) ⊆ fixSet (arcStab G v0 w0) := by
        intro x hx
        rw [mem_fixSet]
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · intro _ hg; exact hg.1
        · intro _ hg; exact hg.2
      calc 2 = ({v0, w0} : Finset V).card := (Finset.card_pair (G.ne_of_adj hvw0)).symm
        _ ≤ (fixSet (arcStab G v0 w0)).card := Finset.card_le_card hsub
    exact ⟨k, hk, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- n >= 16
    intro hn16
    rcases hge8_k (by omega) with ⟨k, hk, _⟩
    have hcard_eq : Nat.card (G ≃g G) = Fintype.card V * 3 * 2 ^ k := by rw [hcard_aut_eq, hk]
    have hsreg : IsSArcTrans G (k + 1) := arcTrans_sRegular G hreg hconn h1trans hvw0 hcard_eq
    have hnpos4 : 0 < (Fintype.card V) ^ 4 := by positivity
    by_cases hk2 : k ≤ 2
    · have h2k : 2 ^ k ≤ 4 := by
        calc 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hk2
          _ = 4 := rfl
      have haut12 : Nat.card (G ≃g G) ≤ Fintype.card V * 12 := by
        rw [hcard_eq]; nlinarith
      have hpow : (Nat.card (G ≃g G)) ^ 4 ≤ (Fintype.card V) ^ 4 * 12 ^ 4 := by
        calc (Nat.card (G ≃g G)) ^ 4 ≤ (Fintype.card V * 12) ^ 4 := Nat.pow_le_pow_left haut12 4
          _ = (Fintype.card V) ^ 4 * 12 ^ 4 := mul_pow _ _ _
      have h12 : 12 ^ 4 < 2 ^ (Fintype.card V) := by
        calc 12 ^ 4 < 2 ^ 16 := by norm_num
          _ ≤ 2 ^ (Fintype.card V) := Nat.pow_le_pow_right (by norm_num) hn16
      exact lt_of_le_of_lt hpow (Nat.mul_lt_mul_of_pos_left h12 hnpos4)
    · by_cases hk3eq : k = 3
      · subst hk3eq
        have hev := cubic_card_even G hreg
        by_cases hn20 : 20 ≤ Fintype.card V
        · have haut24 : Nat.card (G ≃g G) = Fintype.card V * 24 := by
            rw [hcard_eq]; ring
          rw [haut24, mul_pow]
          have h24 : 24 ^ 4 < 2 ^ (Fintype.card V) := by
            calc 24 ^ 4 < 2 ^ 20 := by norm_num
              _ ≤ 2 ^ (Fintype.card V) := Nat.pow_le_pow_right (by norm_num) hn20
          exact Nat.mul_lt_mul_of_pos_left h24 hnpos4
        · exfalso
          have hn18 : Fintype.card V ≤ 18 := by rcases hev with ⟨m, hm⟩; omega
          have hk3f : K3Free G := i4ec_k3Free G hreg hi4 (by omega)
          have hg6 : GirthGe G 6 := sArcTrans_girth_ge G hreg hk3f (s := 4) (by omega) hsreg
          exact arcTrans_no_n16_18_s4 G hreg hi4.1 hn16 hn18 hg6 hsreg v0
      · -- k >= 4, so s = k + 1 >= 5
        have hs5 : 5 ≤ k + 1 := by omega
        have hk3f : K3Free G := i4ec_k3Free G hreg hi4 (by omega)
        have hg_ge : GirthGe G (2 * k) := by
          have h := sArcTrans_girth_ge G hreg hk3f (s := k + 1) (by omega) hsreg
          convert h using 1
          omega
        have hmoore : 2 ^ (k + 1) - 2 ≤ Fintype.card V :=
          moore_bound_even G hreg hvw0 (r := k) hg_ge
        have hlin : 4 * (k + 1) + 3 ≤ Fintype.card V :=
          le_trans (four_mul_add_three_le_two_pow_sub_two hs5) hmoore
        rw [hcard_eq]
        have hpow : (Fintype.card V * 3 * 2 ^ k) ^ 4 =
            (Fintype.card V) ^ 4 * (81 * 2 ^ (4 * k)) := by
          rw [mul_assoc, mul_pow, mul_pow, ← pow_mul, mul_comm k 4]
          norm_num
        rw [hpow]
        have h81 : 81 * 2 ^ (4 * k) < 2 ^ (Fintype.card V) := by
          calc 81 * 2 ^ (4 * k) < 2 ^ 7 * 2 ^ (4 * k) := by
                have hpos : 0 < 2 ^ (4 * k) := by positivity
                exact Nat.mul_lt_mul_of_pos_right (by norm_num) hpos
            _ = 2 ^ (4 * k + 7) := by rw [← pow_add, add_comm]
            _ ≤ 2 ^ (Fintype.card V) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact Nat.mul_lt_mul_of_pos_left h81 hnpos4
  · -- n = 4
    intro hn4
    have h := card_aut_le_factorial G
    rw [hn4] at h
    exact h.trans (by decide)
  · -- n = 6
    intro hn6
    rcases arcStab_two_group_and_bfs G hreg hconn hvw0 (arcStab G v0 w0) le_rfl with ⟨k, hk, hle⟩
    have hk2 : k ≤ 2 := by omega
    have h2k : 2 ^ k ≤ 4 := by
      calc 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hk2
        _ = 4 := rfl
    have h72 : Nat.card (G ≃g G) ≤ 72 := by rw [hcard_aut_eq, hn6, hk]; nlinarith
    refine ⟨h72, fun S hS hSc => ?_⟩
    have := hsetStab_half S hS hSc
    omega
  · -- n = 8
    intro hn8
    rcases hge8_k (by omega) with ⟨k, hk, hle⟩
    have hk1 : k ≤ 1 := by omega
    have h2k : 2 ^ k ≤ 2 := by
      calc 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hk1
        _ = 2 := rfl
    rw [hcard_aut_eq, hn8, hk]; nlinarith
  · -- n = 10
    intro hn10
    rcases hge8_k (by omega) with ⟨k, hk, hle⟩
    have hk2 : k ≤ 2 := by omega
    have h2k : 2 ^ k ≤ 4 := by
      calc 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hk2
        _ = 4 := rfl
    have h120 : Nat.card (G ≃g G) ≤ 120 := by rw [hcard_aut_eq, hn10, hk]; nlinarith
    refine ⟨h120, fun S hS hSc => ?_⟩
    have := hsetStab_half S hS hSc
    omega
  · -- n = 12
    intro hn12
    rcases hge8_k (by omega) with ⟨k, hk, hle⟩
    have hk2 : k ≤ 2 := by omega
    by_cases hk1 : k ≤ 1
    · have h2k : 2 ^ k ≤ 2 := by
        calc 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hk1
          _ = 2 := rfl
      rw [hcard_aut_eq, hn12, hk]; nlinarith
    · exfalso
      have hk_eq : k = 2 := by omega
      subst hk_eq
      have hcard_eq : Nat.card (G ≃g G) = Fintype.card V * 3 * 2 ^ 2 := by rw [hcard_aut_eq, hk]
      have h3trans : IsSArcTrans G 3 := arcTrans_sRegular G hreg hconn h1trans hvw0 hcard_eq
      have hkv_ne_kw : nbhdStab G v0 ≠ nbhdStab G w0 := by
        intro heq
        have hle2 := edgeTrans_kv_eq_kw_imp_le_two G hreg hconn het hvw0 heq
        rw [hk] at hle2
        norm_num at hle2
      have hcard_kv_kw : Nat.card (nbhdStab G v0) = Nat.card (nbhdStab G w0) := by
        have h := card_nbhdStab_map ρ v0
        rw [hρv] at h
        exact h.symm
      have hα_ex : ∃ α ∈ nbhdStab G w0, α ∉ nbhdStab G v0 := by
        by_contra hall
        push Not at hall
        exact hkv_ne_kw (subgroup_eq_of_le_of_card_eq hall hcard_kv_kw.symm).symm
      have hβ_ex : ∃ β ∈ nbhdStab G v0, β ∉ nbhdStab G w0 := by
        by_contra hall
        push Not at hall
        exact hkv_ne_kw (subgroup_eq_of_le_of_card_eq hall hcard_kv_kw)
      have hno4 : ¬HasCycleOfLen G 4 :=
        edgeTrans_no_c4 G hreg hi4.1 (by omega) het hvw0 hα_ex hβ_ex
      have hk3f : K3Free G := i4ec_k3Free G hreg hi4 (by omega)
      have hg5 : GirthGe G 5 := by
        intro L hL
        by_cases hL4 : L = 4
        · exact hL4 ▸ hno4
        · exact k3Free_imp_girthGe_four G hk3f L (by omega)
      exact arcTrans_no_n12_s3 G hreg hi4.1 hn12 hg5 h3trans v0
  · -- n = 14
    intro hn14
    rcases hge8_k (by omega) with ⟨k, hk, hle⟩
    have hk3 : k ≤ 3 := by omega
    have h2k : 2 ^ k ≤ 8 := by
      calc 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hk3
        _ = 8 := rfl
    have h336 : Nat.card (G ≃g G) ≤ 336 := by rw [hcard_aut_eq, hn14, hk]; nlinarith
    refine ⟨h336, fun S hS hSc => ?_⟩
    have := hsetStab_half S hS hSc
    omega

-- Section 5: Semisymmetric case (Case B) and main theorem

lemma bipartite_cycle_even {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (hbip : ∀ u v : V, G.Adj u v → (u ∈ X ↔ v ∉ X))
    {L : ℕ} (hcyc : HasCycleOfLen G L) : Even L := by
  rcases hcyc with ⟨hL3, f, _, hf_adj⟩
  have hpar : ∀ (i : ℕ) (hi : i < L),
      f ⟨i, hi⟩ ∈ X ↔ (if Even i then f ⟨0, by omega⟩ ∈ X else f ⟨0, by omega⟩ ∉ X) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hadj : G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) := by
        have h := hf_adj ⟨i, by omega⟩
        convert h using 2
        exact Fin.ext (by dsimp; exact (Nat.mod_eq_of_lt hi).symm)
      have hstep := hbip (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) hadj
      have hih := ih (by omega)
      by_cases hev : Even i
      · have hnot : ¬Even (i + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hev
        simp only [hev, ↓reduceIte] at hih
        simp only [hnot, ↓reduceIte]
        tauto
      · have hev' : Even (i + 1) := by rw [Nat.even_add_one]; exact hev
        simp only [hev, ↓reduceIte] at hih
        simp only [hev', ↓reduceIte]
        tauto
  have hlast_adj : G.Adj (f ⟨L - 1, by omega⟩) (f ⟨0, by omega⟩) := by
    have h := hf_adj ⟨L - 1, by omega⟩
    have hmod : (L - 1 + 1) % L = 0 := by rw [show L - 1 + 1 = L by omega, Nat.mod_self]
    convert h using 2
    exact Fin.ext (by dsimp; exact hmod.symm)
  have hlast := hbip (f ⟨L - 1, by omega⟩) (f ⟨0, by omega⟩) hlast_adj
  have hpar_last := hpar (L - 1) (by omega)
  have hnot_ev : ¬Even (L - 1) := by
    intro hev
    simp only [hev, ↓reduceIte] at hpar_last
    tauto
  rcases Nat.even_or_odd L with hE | hO
  · exact hE
  · exfalso
    apply hnot_ev
    rcases hO with ⟨m, hm⟩
    exact ⟨m, by omega⟩

lemma semisym_bipartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected)
    (h3 : ∀ v : V, 3 ∣ Nat.card (stab G v))
    {v0 w0 : V} (hvw0 : G.Adj v0 w0)
    (hnoswap : ¬∃ ρ : G ≃g G, ρ v0 = w0 ∧ ρ w0 = v0) :
    ∃ X : Finset V,
      (∀ u v : V, G.Adj u v → (u ∈ X ↔ v ∉ X)) ∧
      2 * X.card = Fintype.card V ∧
      2 * Nat.card (G ≃g G) = Fintype.card V * 3 * Nat.card (arcStab G v0 w0) := by
  have het : EdgeTrans G := edgeTrans_of_forall_three_dvd G hreg hconn h3
  rcases card_aut_eq_orbit_mul_stab G v0 with ⟨X, hX, hcardAut⟩
  have hw0_notX : w0 ∉ X := by
    intro hw0X
    rcases (hX w0).mp hw0X with ⟨φ, hφ⟩
    have hadj_w : G.Adj w0 (φ w0) := by
      have h := φ.map_rel_iff.mpr hvw0
      rwa [hφ] at h
    rcases (stab_trans_nbhd_of_three_dvd G hreg hconn (h3 w0) hadj_w).1 v0 (G.adj_symm hvw0) with
      ⟨ψ, hψw, hψφ⟩
    apply hnoswap
    refine ⟨ψ * φ, ?_, ?_⟩
    · change ψ (φ v0) = w0; rw [hφ, hψw]
    · change ψ (φ w0) = v0; exact hψφ
  have hbip : ∀ u v : V, G.Adj u v → (u ∈ X ↔ v ∉ X) := by
    intro u v huv
    rcases het v0 w0 u v hvw0 huv with ⟨g, ⟨hgv, hgw⟩ | ⟨hgv, hgw⟩⟩
    · have huX : u ∈ X := (hX u).mpr ⟨g, hgv⟩
      have hvNotX : v ∉ X := by
        intro hvX
        rcases (hX v).mp hvX with ⟨h, hh⟩
        apply hw0_notX
        rw [hX]
        refine ⟨g⁻¹ * h, ?_⟩
        change g.symm (h v0) = w0
        rw [hh, ← hgw, g.symm_apply_apply]
      tauto
    · have hvX : v ∈ X := (hX v).mpr ⟨g, hgv⟩
      have huNotX : u ∉ X := by
        intro huX
        rcases (hX u).mp huX with ⟨h, hh⟩
        apply hw0_notX
        rw [hX]
        refine ⟨g⁻¹ * h, ?_⟩
        change g.symm (h v0) = w0
        rw [hh, ← hgw, g.symm_apply_apply]
      tauto
  have hcutX : 3 * X.card = cutSize G X := by
    have hsum := sum_degree_eq_internal_plus_cut G X
    have hdeg : ∑ u ∈ X, G.degree u = 3 * X.card := by simp [hreg.degree_eq, mul_comm]
    have hint : ∑ u ∈ X, (G.neighborFinset u ∩ X).card = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rw [mem_inter, SimpleGraph.mem_neighborFinset] at hy
      exact ((hbip u y hy.1).mp hu) hy.2
    omega
  have hcutXc : 3 * Xᶜ.card = cutSize G Xᶜ := by
    have hsum := sum_degree_eq_internal_plus_cut G Xᶜ
    have hdeg : ∑ u ∈ Xᶜ, G.degree u = 3 * Xᶜ.card := by simp [hreg.degree_eq, mul_comm]
    have hint : ∑ u ∈ Xᶜ, (G.neighborFinset u ∩ Xᶜ).card = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rw [mem_inter, SimpleGraph.mem_neighborFinset, mem_compl] at hy
      have hu' : u ∉ X := mem_compl.mp hu
      have hyX : y ∈ X := by
        have := hbip u y hy.1
        tauto
      exact hy.2 hyX
    omega
  have hXcard : 2 * X.card = Fintype.card V := by
    rw [cutSize_compl] at hcutXc
    have hcompl := Finset.card_compl X
    omega
  have hstab3 := (stab_trans_nbhd_of_three_dvd G hreg hconn (h3 v0) hvw0).2
  refine ⟨X, hbip, hXcard, ?_⟩
  rw [hcardAut, hstab3]
  calc 2 * (X.card * (3 * Nat.card (arcStab G v0 w0)))
      = (2 * X.card) * 3 * Nat.card (arcStab G v0 w0) := by ring
    _ = Fintype.card V * 3 * Nat.card (arcStab G v0 w0) := by rw [hXcard]

lemma hasCycleOfLen4_of_quad {V : Type*} (G : SimpleGraph V)
    {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : HasCycleOfLen G 4 := by
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_cd : c ≠ d := G.ne_of_adj hcd
  have hne_da : d ≠ a := G.ne_of_adj hda
  refine ⟨by omega,
    fun i => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d,
    ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact absurd hij hne_ab
    · exact absurd hij hac
    · exact absurd hij hne_da.symm
    · exact absurd hij hne_ab.symm
    · exact absurd hij hne_bc
    · exact absurd hij hbd
    · exact absurd hij hac.symm
    · exact absurd hij hne_bc.symm
    · exact absurd hij hne_cd
    · exact absurd hij hne_da
    · exact absurd hij hbd.symm
    · exact absurd hij hne_cd.symm
  · intro i
    fin_cases i
    · exact hab
    · exact hbc
    · exact hcd
    · exact hda

lemma sum_eq_two_mul_card_imp_eq_two {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ)
    (hle : ∀ x ∈ S, f x ≤ 2) (hsum : ∑ x ∈ S, f x = 2 * S.card) :
    ∀ x ∈ S, f x = 2 := by
  intro x hx
  by_contra hne
  have hlt : f x ≤ 1 := by have := hle x hx; omega
  have hsplit := Finset.add_sum_erase S f hx
  have hrest : ∑ y ∈ S.erase x, f y ≤ 2 * (S.erase x).card := by
    calc ∑ y ∈ S.erase x, f y ≤ ∑ _y ∈ S.erase x, 2 :=
          Finset.sum_le_sum fun y hy => hle y (mem_of_mem_erase hy)
      _ = 2 * (S.erase x).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have herase : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hx
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hx⟩
  omega

/-- Subcase B2: semisymmetric cubic graph with girth >= 6, C_6, n >= 18, and |arcStab| >= 16 is impossible. -/
lemma semisym_no_c6_of_k_ge_4 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    (hn18 : 18 ≤ Fintype.card V)
    (h3 : ∀ v : V, 3 ∣ Nat.card (stab G v))
    {v0 w0 : V} (hvw0 : G.Adj v0 w0)
    (hg6 : GirthGe G 6)
    (hkv_eq_kw_card : Nat.card (nbhdStab G v0) = Nat.card (nbhdStab G w0))
    (hα : ∃ α ∈ nbhdStab G w0, α ∉ nbhdStab G v0)
    (hβ : ∃ β ∈ nbhdStab G v0, β ∉ nbhdStab G w0)
    (hk4 : 5 ≤ Nat.card (arcStab G v0 w0))
    (hc6 : HasCycleOfLen G 6) : False := by
  have : Finite (G ≃g G) := finite_aut G
  have hconn : G.Connected := threeEdgeConnected_connected G h3e
  have het : EdgeTrans G := edgeTrans_of_forall_three_dvd G hreg hconn h3
  have hno4 : ¬HasCycleOfLen G 4 := hg6 4 (by omega)
  have hk3 : K3Free G := by
    intro a b c ⟨hab, hbc, hca⟩
    apply hg6 3 (by omega)
    refine ⟨le_rfl, fun i => if i.val = 0 then a else if i.val = 1 then b else c, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact absurd hij (G.ne_of_adj hab)
      · exact absurd hij (G.ne_of_adj hca).symm
      · exact absurd hij (G.ne_of_adj hab).symm
      · exact absurd hij (G.ne_of_adj hbc)
      · exact absurd hij (G.ne_of_adj hca)
      · exact absurd hij (G.ne_of_adj hbc).symm
    · intro i; fin_cases i
      · exact hab
      · exact hbc
      · exact hca
  -- Extract a 6-cycle containing edge (v0, w0): v0 - w0 - b1 - y1 - x1 - a1 - v0
  have h6ex : ∃ a1 b1 x1 y1 : V,
      G.Adj v0 a1 ∧ a1 ≠ w0 ∧
      G.Adj w0 b1 ∧ b1 ≠ v0 ∧
      G.Adj a1 x1 ∧ x1 ≠ v0 ∧
      G.Adj b1 y1 ∧ y1 ≠ w0 ∧
      G.Adj x1 y1 := by
    rcases hc6 with ⟨_, f, hf_inj, hf_adj⟩
    rcases het (f 0) (f 1) v0 w0 (hf_adj 0) hvw0 with ⟨g, ⟨hg0, hg1⟩ | ⟨hg0, hg1⟩⟩
    · refine ⟨g (f 5), g (f 2), g (f 4), g (f 3), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hg0]; exact G.adj_symm (g.map_rel_iff.mpr (hf_adj 5))
      · intro h; have := hf_inj (g.injective (h.trans hg1.symm)); omega
      · rw [← hg1]; exact g.map_rel_iff.mpr (hf_adj 1)
      · intro h; have := hf_inj (g.injective (h.trans hg0.symm)); omega
      · exact G.adj_symm (g.map_rel_iff.mpr (hf_adj 4))
      · intro h; have := hf_inj (g.injective (h.trans hg0.symm)); omega
      · exact g.map_rel_iff.mpr (hf_adj 2)
      · intro h; have := hf_inj (g.injective (h.trans hg1.symm)); omega
      · exact G.adj_symm (g.map_rel_iff.mpr (hf_adj 3))
    · refine ⟨g (f 2), g (f 5), g (f 3), g (f 4), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hg1]; exact g.map_rel_iff.mpr (hf_adj 1)
      · intro h; have := hf_inj (g.injective (h.trans hg0.symm)); omega
      · rw [← hg0]; exact G.adj_symm (g.map_rel_iff.mpr (hf_adj 5))
      · intro h; have := hf_inj (g.injective (h.trans hg1.symm)); omega
      · exact g.map_rel_iff.mpr (hf_adj 2)
      · intro h; have := hf_inj (g.injective (h.trans hg1.symm)); omega
      · exact G.adj_symm (g.map_rel_iff.mpr (hf_adj 4))
      · intro h; have := hf_inj (g.injective (h.trans hg0.symm)); omega
      · exact g.map_rel_iff.mpr (hf_adj 3)
  rcases h6ex with ⟨a1, b1, x1, y1, hva1, ha1w, hwb1, hb1v, ha1x1, hx1v, hb1y1, hy1w, hx1y1⟩
  rcases exists_third_neighbor G hreg hvw0 hva1 ha1w.symm with ⟨a2, hva2, ha2w, ha2a1⟩
  rcases exists_third_neighbor G hreg (G.adj_symm hvw0) hwb1 hb1v.symm with ⟨b2, hwb2, hb2v, hb2b1⟩
  rcases exists_third_neighbor G hreg (G.adj_symm hva1) ha1x1 hx1v.symm with ⟨x2, ha1x2, hx2v, hx2x1⟩
  rcases exists_third_neighbor G hreg (G.adj_symm hwb1) hb1y1 hy1w.symm with ⟨y2, hb1y2, hy2w, hy2y1⟩
  rcases hα with ⟨α, hαw, hαnotv⟩
  rcases hβ with ⟨β, hβv, hβnotw⟩
  have hα_arc : α ∈ arcStab G v0 w0 := ⟨hαw.2 v0 (G.adj_symm hvw0), hαw.1⟩
  have hβ_arc : β ∈ arcStab G w0 v0 := ⟨hβv.2 w0 hvw0, hβv.1⟩
  rcases swap_of_mem_arcStab_not_nbhdStab G hreg hvw0 hva1 hva2 ha1w.symm ha2w.symm ha2a1.symm
    hα_arc hαnotv with ⟨hαa1, hαa2⟩
  rcases swap_of_mem_arcStab_not_nbhdStab G hreg (G.adj_symm hvw0) hwb1 hwb2 hb1v.symm hb2v.symm
    hb2b1.symm hβ_arc hβnotw with ⟨hβb1, hβb2⟩
  -- Define second-layer finsets around (v0, w0)
  let Na1 : Finset V := (G.neighborFinset a1).erase v0
  let Na2 : Finset V := (G.neighborFinset a2).erase v0
  let Nb1 : Finset V := (G.neighborFinset b1).erase w0
  let Nb2 : Finset V := (G.neighborFinset b2).erase w0
  let Lv : Finset V := Na1 ∪ Na2
  let Lw : Finset V := Nb1 ∪ Nb2
  have hNa1_eq : Na1 = {x1, x2} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact mem_erase.mpr ⟨hx1v, (G.mem_neighborFinset _ _).mpr ha1x1⟩
      · exact mem_erase.mpr ⟨hx2v, (G.mem_neighborFinset _ _).mpr ha1x2⟩
    · rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a1 v0).mpr (G.adj_symm hva1)),
          G.card_neighborFinset_eq_degree, hreg a1, Finset.card_pair hx2x1.symm]
  have hNb1_eq : Nb1 = {y1, y2} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact mem_erase.mpr ⟨hy1w, (G.mem_neighborFinset _ _).mpr hb1y1⟩
      · exact mem_erase.mpr ⟨hy2w, (G.mem_neighborFinset _ _).mpr hb1y2⟩
    · rw [Finset.card_erase_of_mem ((G.mem_neighborFinset b1 w0).mpr (G.adj_symm hwb1)),
          G.card_neighborFinset_eq_degree, hreg b1, Finset.card_pair hy2y1.symm]
  have hNa1_card : Na1.card = 2 := by rw [hNa1_eq, Finset.card_pair hx2x1.symm]
  have hNa2_card : Na2.card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a2 v0).mpr (G.adj_symm hva2)),
        G.card_neighborFinset_eq_degree, hreg a2]
  have hNb1_card : Nb1.card = 2 := by rw [hNb1_eq, Finset.card_pair hy2y1.symm]
  have hNb2_card : Nb2.card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset b2 w0).mpr (G.adj_symm hwb2)),
        G.card_neighborFinset_eq_degree, hreg b2]
  have hd_Na : Disjoint Na1 Na2 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [mem_erase, SimpleGraph.mem_neighborFinset] at hz1 hz2
    exact hno4 (hasCycleOfLen4_of_quad G hva1 hz1.2 (G.adj_symm hz2.2) (G.adj_symm hva2)
      hz1.1.symm ha2a1.symm)
  have hd_Nb : Disjoint Nb1 Nb2 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [mem_erase, SimpleGraph.mem_neighborFinset] at hz1 hz2
    exact hno4 (hasCycleOfLen4_of_quad G hwb1 hz1.2 (G.adj_symm hz2.2) (G.adj_symm hwb2)
      hz1.1.symm hb2b1.symm)
  have hLv_card : Lv.card = 4 := by
    rw [Finset.card_union_of_disjoint hd_Na, hNa1_card, hNa2_card]
  have hLw_card : Lw.card = 4 := by
    rw [Finset.card_union_of_disjoint hd_Nb, hNb1_card, hNb2_card]
  have ha_not_b : ∀ a b : V, G.Adj v0 a → a ≠ w0 → G.Adj w0 b → b ≠ v0 → a ≠ b ∧ ¬G.Adj a b := by
    intro a b hva haw hwb hbv
    refine ⟨fun h => hk3 v0 a w0 ⟨hva, h ▸ G.adj_symm hwb, G.adj_symm hvw0⟩, fun hab => ?_⟩
    exact hno4 (hasCycleOfLen4_of_quad G hva hab (G.adj_symm hwb) (G.adj_symm hvw0)
      hbv.symm haw)
  have hb_not_Lv : ∀ b : V, (b = b1 ∨ b = b2) → b ∉ Lv := by
    intro b hb hbL
    have hwb : G.Adj w0 b := by rcases hb with rfl | rfl <;> assumption
    have hbv : b ≠ v0 := by rcases hb with rfl | rfl <;> assumption
    rw [mem_union] at hbL
    rcases hbL with h1 | h2
    · rw [mem_erase, SimpleGraph.mem_neighborFinset] at h1
      exact (ha_not_b a1 b hva1 ha1w hwb hbv).2 h1.2
    · rw [mem_erase, SimpleGraph.mem_neighborFinset] at h2
      exact (ha_not_b a2 b hva2 ha2w hwb hbv).2 h2.2
  have ha_not_Lw : ∀ a : V, (a = a1 ∨ a = a2) → a ∉ Lw := by
    intro a ha haL
    have hva : G.Adj v0 a := by rcases ha with rfl | rfl <;> assumption
    have haw : a ≠ w0 := by rcases ha with rfl | rfl <;> assumption
    rw [mem_union] at haL
    rcases haL with h1 | h2
    · rw [mem_erase, SimpleGraph.mem_neighborFinset] at h1
      exact (ha_not_b a b1 hva haw hwb1 hb1v).2 (G.adj_symm h1.2)
    · rw [mem_erase, SimpleGraph.mem_neighborFinset] at h2
      exact (ha_not_b a b2 hva haw hwb2 hb2v).2 (G.adj_symm h2.2)
  have hdeg_Lv_Lw : ∀ x ∈ Lv, (G.neighborFinset x ∩ Lw).card ≤ 2 := by
    intro x hxL
    have hle_b : ∀ (b : V) (Nb : Finset V), (b = b1 ∨ b = b2) →
        Nb = (G.neighborFinset b).erase w0 → (G.neighborFinset x ∩ Nb).card ≤ 1 := by
      intro b Nb hb hNb
      by_contra hgt
      push Not at hgt
      rcases Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset x ∩ Nb).card) with
        ⟨u1, hu1, u2, hu2, hu12⟩
      rw [mem_inter, SimpleGraph.mem_neighborFinset, hNb, mem_erase,
          SimpleGraph.mem_neighborFinset] at hu1 hu2
      have hxb : x ≠ b := fun h => hb_not_Lv b hb (h ▸ hxL)
      exact hno4 (hasCycleOfLen4_of_quad G hu1.2.2 (G.adj_symm hu1.1) hu2.1 (G.adj_symm hu2.2.2)
        hxb.symm hu12)
    have hsub : G.neighborFinset x ∩ Lw =
        (G.neighborFinset x ∩ Nb1) ∪ (G.neighborFinset x ∩ Nb2) := by
      ext y; simp [Lw, mem_inter, mem_union]; tauto
    rw [hsub]
    calc ((G.neighborFinset x ∩ Nb1) ∪ (G.neighborFinset x ∩ Nb2)).card
        ≤ (G.neighborFinset x ∩ Nb1).card + (G.neighborFinset x ∩ Nb2).card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (hle_b b1 Nb1 (Or.inl rfl) rfl) (hle_b b2 Nb2 (Or.inr rfl) rfl)
  have hdeg_Lw_Lv : ∀ y ∈ Lw, (G.neighborFinset y ∩ Lv).card ≤ 2 := by
    intro y hyL
    have hle_a : ∀ (a : V) (Na : Finset V), (a = a1 ∨ a = a2) →
        Na = (G.neighborFinset a).erase v0 → (G.neighborFinset y ∩ Na).card ≤ 1 := by
      intro a Na ha hNa
      by_contra hgt
      push Not at hgt
      rcases Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset y ∩ Na).card) with
        ⟨u1, hu1, u2, hu2, hu12⟩
      rw [mem_inter, SimpleGraph.mem_neighborFinset, hNa, mem_erase,
          SimpleGraph.mem_neighborFinset] at hu1 hu2
      have hya : y ≠ a := fun h => ha_not_Lw a ha (h ▸ hyL)
      exact hno4 (hasCycleOfLen4_of_quad G hu1.2.2 (G.adj_symm hu1.1) hu2.1 (G.adj_symm hu2.2.2)
        hya.symm hu12)
    have hsub : G.neighborFinset y ∩ Lv =
        (G.neighborFinset y ∩ Na1) ∪ (G.neighborFinset y ∩ Na2) := by
      ext x; simp [Lv, mem_inter, mem_union]; tauto
    rw [hsub]
    calc ((G.neighborFinset y ∩ Na1) ∪ (G.neighborFinset y ∩ Na2)).card
        ≤ (G.neighborFinset y ∩ Na1).card + (G.neighborFinset y ∩ Na2).card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (hle_a a1 Na1 (Or.inl rfl) rfl) (hle_a a2 Na2 (Or.inr rfl) rfl)
  -- Action of any g in arcStab G v0 w0 on Lw
  have hpres_Lw : ∀ g ∈ arcStab G v0 w0, ∀ y, g y ∈ Lw ↔ y ∈ Lw := by
    intro g hg y
    have hN_w : G.neighborFinset w0 = {v0, b1, b2} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr (G.adj_symm hvw0)
        · exact (G.mem_neighborFinset _ _).mpr hwb1
        · exact (G.mem_neighborFinset _ _).mpr hwb2
      · rw [G.card_neighborFinset_eq_degree, hreg w0]; simp [hb1v.symm, hb2v.symm, hb2b1.symm]
    have hmem_iff : ∀ u, u ∈ Lw ↔ u ≠ w0 ∧ ∃ b, (b = b1 ∨ b = b2) ∧ G.Adj b u := by
      intro u
      simp only [Lw, Nb1, Nb2, mem_union, mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, b1, Or.inl rfl, h2⟩
        · exact ⟨h1, b2, Or.inr rfl, h2⟩
      · rintro ⟨huw, b, rfl | rfl, hbu⟩
        · exact Or.inl ⟨huw, hbu⟩
        · exact Or.inr ⟨huw, hbu⟩
    have hgb : ∀ b, (b = b1 ∨ b = b2) → (g b = b1 ∨ g b = b2) := by
      intro b hb
      have hwb : G.Adj w0 b := by rcases hb with rfl | rfl <;> assumption
      have hbv : b ≠ v0 := by rcases hb with rfl | rfl <;> assumption
      have hmem : g b ∈ G.neighborFinset w0 := by
        rw [SimpleGraph.mem_neighborFinset, ← hg.2]; exact g.map_rel_iff.mpr hwb
      rw [hN_w] at hmem
      simp only [mem_insert, mem_singleton] at hmem
      exact hmem.resolve_left (fun h => hbv (g.injective (h.trans hg.1.symm)))
    rw [hmem_iff, hmem_iff]
    constructor
    · rintro ⟨hgyw, b, hb, hbg⟩
      have hgb' : g.symm b = b1 ∨ g.symm b = b2 := by
        have hg_inv : g⁻¹ ∈ arcStab G v0 w0 := (arcStab G v0 w0).inv_mem hg
        have hwb : G.Adj w0 b := by rcases hb with rfl | rfl <;> assumption
        have hbv : b ≠ v0 := by rcases hb with rfl | rfl <;> assumption
        have hmem : g.symm b ∈ G.neighborFinset w0 := by
          rw [SimpleGraph.mem_neighborFinset, ← hg_inv.2]; exact g.symm.map_rel_iff.mpr hwb
        rw [hN_w] at hmem
        simp only [mem_insert, mem_singleton] at hmem
        exact hmem.resolve_left (fun h => hbv (g.symm.injective (h.trans hg_inv.1.symm)))
      refine ⟨fun h => hgyw (by rw [h, hg.2]), g.symm b, hgb', ?_⟩
      have := g.symm.map_rel_iff.mpr hbg
      simpa using this
    · rintro ⟨hyw, b, hb, hby⟩
      exact ⟨fun h => hyw (g.injective (h.trans hg.2.symm)), g b, hgb b hb, g.map_rel_iff.mpr hby⟩
  -- Key claim: x1 and x2 cannot BOTH have 2 neighbors in Lw (else B2 of size <= 14 has 0 cut edges)
  have hnot_both_deg2 : ¬((G.neighborFinset x1 ∩ Lw).card = 2 ∧
      (G.neighborFinset x2 ∩ Lw).card = 2) := by
    rintro ⟨hx1_2, hx2_2⟩
    have hall_Lv : ∀ x ∈ Lv, (G.neighborFinset x ∩ Lw).card = 2 := by
      intro x hxL
      rw [mem_union] at hxL
      rcases hxL with hx1 | hx2
      · rw [hNa1_eq] at hx1
        simp only [mem_insert, mem_singleton] at hx1
        rcases hx1 with rfl | rfl <;> assumption
      · rw [mem_erase, SimpleGraph.mem_neighborFinset] at hx2
        have hpre : α.symm x ∈ Na1 := by
          rw [mem_erase, SimpleGraph.mem_neighborFinset]
          refine ⟨fun h => hx2.1 (by have h' := congrArg α h; rw [α.apply_symm_apply, hα_arc.1] at h'; exact h'), ?_⟩
          have h1 := α.symm.map_rel_iff.mpr hx2.2
          have hαinv : α.symm a2 = a1 := by rw [← hαa1, α.symm_apply_apply]
          rwa [hαinv] at h1
        have hpres_α := hpres_Lw α hα_arc
        have hcard_eq : (G.neighborFinset x ∩ Lw).card = (G.neighborFinset (α.symm x) ∩ Lw).card := by
          have := card_neighbor_inter_map G α Lw hpres_α (α.symm x)
          rwa [α.apply_symm_apply] at this
        rw [hcard_eq]
        rw [hNa1_eq] at hpre
        simp only [mem_insert, mem_singleton] at hpre
        rcases hpre with h1 | h2
        · rw [h1]; exact hx1_2
        · rw [h2]; exact hx2_2
    have hsum_Lw : ∑ y ∈ Lw, (G.neighborFinset y ∩ Lv).card = 2 * Lw.card := by
      rw [← sum_card_neighbor_inter_comm G Lv Lw, Finset.sum_congr rfl hall_Lv,
          Finset.sum_const, smul_eq_mul, hLv_card, hLw_card]
    have hall_Lw : ∀ y ∈ Lw, (G.neighborFinset y ∩ Lv).card = 2 :=
      sum_eq_two_mul_card_imp_eq_two Lw _ hdeg_Lw_Lv hsum_Lw
    let B2 : Finset V := ({v0, w0, a1, a2, b1, b2} : Finset V) ∪ Lv ∪ Lw
    have hB2_le14 : B2.card ≤ 14 := by
      have h6 : ({v0, w0, a1, a2, b1, b2} : Finset V).card ≤ 6 := by
        have h1 := Finset.card_insert_le v0 ({w0, a1, a2, b1, b2} : Finset V)
        have h2 := Finset.card_insert_le w0 ({a1, a2, b1, b2} : Finset V)
        have h3 := Finset.card_insert_le a1 ({a2, b1, b2} : Finset V)
        have h4 := Finset.card_insert_le a2 ({b1, b2} : Finset V)
        have h5 := Finset.card_insert_le b1 ({b2} : Finset V)
        simp only [Finset.card_singleton] at h5
        omega
      calc B2.card ≤ (({v0, w0, a1, a2, b1, b2} : Finset V) ∪ Lv).card + Lw.card :=
            Finset.card_union_le _ _
        _ ≤ ({v0, w0, a1, a2, b1, b2} : Finset V).card + Lv.card + Lw.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ 6 + 4 + 4 := by omega
        _ = 14 := rfl
    have hB2_ne : B2.Nonempty := ⟨v0, by simp [B2]⟩
    have hB2c_ne : B2ᶜ.Nonempty := by rw [← Finset.card_pos, Finset.card_compl]; omega
    have hcut := h3e.2 B2 hB2_ne hB2c_ne
    have hsub_B2 : ∀ u ∈ B2, G.neighborFinset u ⊆ B2 := by
      intro u hu
      simp only [B2, mem_union, mem_insert, mem_singleton] at hu
      rcases hu with ((hu6 | huLv) | huLw)
      · rcases hu6 with rfl | rfl | rfl | rfl | rfl | rfl
        · intro z hz
          have hNv : G.neighborFinset u = {w0, a1, a2} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro t ht; simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · exact (G.mem_neighborFinset _ _).mpr hvw0
              · exact (G.mem_neighborFinset _ _).mpr hva1
              · exact (G.mem_neighborFinset _ _).mpr hva2
            · rw [G.card_neighborFinset_eq_degree, hreg u]; simp [ha1w.symm, ha2w.symm, ha2a1.symm]
          rw [hNv] at hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> simp [B2]
        · intro z hz
          have hNw : G.neighborFinset u = {v0, b1, b2} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro t ht; simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · exact (G.mem_neighborFinset _ _).mpr (G.adj_symm hvw0)
              · exact (G.mem_neighborFinset _ _).mpr hwb1
              · exact (G.mem_neighborFinset _ _).mpr hwb2
            · rw [G.card_neighborFinset_eq_degree, hreg u]; simp [hb1v.symm, hb2v.symm, hb2b1.symm]
          rw [hNw] at hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> simp [B2]
        · intro z hz
          by_cases hzv : z = v0
          · subst hzv; simp [B2]
          · have hzN : z ∈ Na1 := mem_erase.mpr ⟨hzv, hz⟩
            have hzL : z ∈ Lv := mem_union_left _ hzN
            simp [B2, hzL]
        · intro z hz
          by_cases hzv : z = v0
          · subst hzv; simp [B2]
          · have hzN : z ∈ Na2 := mem_erase.mpr ⟨hzv, hz⟩
            have hzL : z ∈ Lv := mem_union_right _ hzN
            simp [B2, hzL]
        · intro z hz
          by_cases hzw : z = w0
          · subst hzw; simp [B2]
          · have hzN : z ∈ Nb1 := mem_erase.mpr ⟨hzw, hz⟩
            have hzL : z ∈ Lw := mem_union_left _ hzN
            simp [B2, hzL]
        · intro z hz
          by_cases hzw : z = w0
          · subst hzw; simp [B2]
          · have hzN : z ∈ Nb2 := mem_erase.mpr ⟨hzw, hz⟩
            have hzL : z ∈ Lw := mem_union_right _ hzN
            simp [B2, hzL]
      · -- u in Lv: 1 neighbor in {a1, a2} (not in Lw) + 2 neighbors in Lw => 3 neighbors in B2
        have ha_ex : ∃ a, (a = a1 ∨ a = a2) ∧ G.Adj u a := by
          rw [mem_union] at huLv
          rcases huLv with h1 | h2
          · exact ⟨a1, Or.inl rfl, G.adj_symm ((G.mem_neighborFinset _ _).mp (mem_erase.mp h1).2)⟩
          · exact ⟨a2, Or.inr rfl, G.adj_symm ((G.mem_neighborFinset _ _).mp (mem_erase.mp h2).2)⟩
        rcases ha_ex with ⟨a, ha, hua⟩
        have hsub : insert a (G.neighborFinset u ∩ Lw) ⊆ G.neighborFinset u ∩ B2 := by
          intro z hz
          simp only [mem_insert, mem_inter] at hz ⊢
          rcases hz with rfl | ⟨hzN, hzL⟩
          · refine ⟨(G.mem_neighborFinset _ _).mpr hua, ?_⟩
            rcases ha with rfl | rfl <;> simp [B2]
          · exact ⟨hzN, by simp [B2, hzL]⟩
        have ha_not : a ∉ G.neighborFinset u ∩ Lw := fun h => ha_not_Lw a ha (mem_inter.mp h).2
        have hcard3 : 3 ≤ (G.neighborFinset u ∩ B2).card := by
          calc 3 = (G.neighborFinset u ∩ Lw).card + 1 := by rw [hall_Lv u huLv]
            _ = (insert a (G.neighborFinset u ∩ Lw)).card := (Finset.card_insert_of_notMem ha_not).symm
            _ ≤ (G.neighborFinset u ∩ B2).card := Finset.card_le_card hsub
        have heq : G.neighborFinset u ∩ B2 = G.neighborFinset u :=
          Finset.eq_of_subset_of_card_le inter_subset_left
            (by rw [G.card_neighborFinset_eq_degree, hreg u]; omega)
        intro z hz; exact (mem_inter.mp (heq.symm ▸ hz)).2
      · -- u in Lw: 1 neighbor in {b1, b2} (not in Lv) + 2 neighbors in Lv => 3 neighbors in B2
        have hb_ex : ∃ b, (b = b1 ∨ b = b2) ∧ G.Adj u b := by
          rw [mem_union] at huLw
          rcases huLw with h1 | h2
          · exact ⟨b1, Or.inl rfl, G.adj_symm ((G.mem_neighborFinset _ _).mp (mem_erase.mp h1).2)⟩
          · exact ⟨b2, Or.inr rfl, G.adj_symm ((G.mem_neighborFinset _ _).mp (mem_erase.mp h2).2)⟩
        rcases hb_ex with ⟨b, hb, hub⟩
        have hsub : insert b (G.neighborFinset u ∩ Lv) ⊆ G.neighborFinset u ∩ B2 := by
          intro z hz
          simp only [mem_insert, mem_inter] at hz ⊢
          rcases hz with rfl | ⟨hzN, hzL⟩
          · refine ⟨(G.mem_neighborFinset _ _).mpr hub, ?_⟩
            rcases hb with rfl | rfl <;> simp [B2]
          · exact ⟨hzN, by simp [B2, hzL]⟩
        have hb_not : b ∉ G.neighborFinset u ∩ Lv := fun h => hb_not_Lv b hb (mem_inter.mp h).2
        have hcard3 : 3 ≤ (G.neighborFinset u ∩ B2).card := by
          calc 3 = (G.neighborFinset u ∩ Lv).card + 1 := by rw [hall_Lw u huLw]
            _ = (insert b (G.neighborFinset u ∩ Lv)).card := (Finset.card_insert_of_notMem hb_not).symm
            _ ≤ (G.neighborFinset u ∩ B2).card := Finset.card_le_card hsub
        have heq : G.neighborFinset u ∩ B2 = G.neighborFinset u :=
          Finset.eq_of_subset_of_card_le inter_subset_left
            (by rw [G.card_neighborFinset_eq_degree, hreg u]; omega)
        intro z hz; exact (mem_inter.mp (heq.symm ▸ hz)).2
    have hzero : cutSize G B2 = 0 := by
      rw [cutSize_eq_sum_card_inter]
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      exact hsub_B2 u hu
    omega
  -- Split on action of beta on x1 in Na1 = {x1, x2}
  have hβx1_mem : β x1 ∈ Na1 := by
    rw [mem_erase, SimpleGraph.mem_neighborFinset]
    refine ⟨fun h => hx1v (β.injective (h.trans hβv.1.symm)), ?_⟩
    rw [← hβv.2 a1 hva1]
    exact β.map_rel_iff.mpr ha1x1
  rw [hNa1_eq, mem_insert, mem_singleton] at hβx1_mem
  have hβ_arc_vw : β ∈ arcStab G v0 w0 := ⟨hβv.1, hβv.2 w0 hvw0⟩
  rcases hβx1_mem with hβx1_fix | hβx1_swap
  · -- Subcase B2a: beta x1 = x1
    have hβy1_Nb2 : β y1 ∈ Nb2 := by
      rw [mem_erase, SimpleGraph.mem_neighborFinset]
      refine ⟨fun h => hy1w (β.injective (h.trans hβ_arc_vw.2.symm)), ?_⟩
      rw [← hβb1]
      exact β.map_rel_iff.mpr hb1y1
    have hy1_Nb1 : y1 ∈ Nb1 := mem_erase.mpr ⟨hy1w, (G.mem_neighborFinset _ _).mpr hb1y1⟩
    have hy1_ne_βy1 : y1 ≠ β y1 := fun h => Finset.disjoint_left.mp hd_Nb hy1_Nb1 (h ▸ hβy1_Nb2)
    have hx1_adj_βy1 : G.Adj x1 (β y1) := by
      rw [← hβx1_fix]; exact β.map_rel_iff.mpr hx1y1
    have hx1_deg2 : (G.neighborFinset x1 ∩ Lw).card = 2 := by
      have hge2 : 2 ≤ (G.neighborFinset x1 ∩ Lw).card := by
        have hsub : ({y1, β y1} : Finset V) ⊆ G.neighborFinset x1 ∩ Lw := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hx1y1, mem_union_left _ hy1_Nb1⟩
          · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hx1_adj_βy1, mem_union_right _ hβy1_Nb2⟩
        calc 2 = ({y1, β y1} : Finset V).card := (Finset.card_pair hy1_ne_βy1).symm
          _ ≤ (G.neighborFinset x1 ∩ Lw).card := Finset.card_le_card hsub
      have hle2 := hdeg_Lv_Lw x1 (mem_union_left _ (by rw [hNa1_eq]; simp))
      omega
    have hx2_ne2 : (G.neighborFinset x2 ∩ Lw).card ≠ 2 := fun h => hnot_both_deg2 ⟨hx1_deg2, h⟩
    have hkv_le_a1 : nbhdStab G v0 ≤ nbhdStab G a1 := by
      intro g hgv
      have hg_arc : g ∈ arcStab G v0 w0 := ⟨hgv.1, hgv.2 w0 hvw0⟩
      have hgx1_Na1 : g x1 ∈ Na1 := by
        rw [mem_erase, SimpleGraph.mem_neighborFinset]
        refine ⟨fun h => hx1v (g.injective (h.trans hgv.1.symm)), ?_⟩
        rw [← hgv.2 a1 hva1]; exact g.map_rel_iff.mpr ha1x1
      rw [hNa1_eq, mem_insert, mem_singleton] at hgx1_Na1
      have hgx1_eq : g x1 = x1 := by
        rcases hgx1_Na1 with h1 | h2
        · exact h1
        · exfalso
          have hcard := card_neighbor_inter_map G g Lw (hpres_Lw g hg_arc) x1
          rw [h2, hx1_deg2] at hcard
          exact hx2_ne2 hcard
      rw [nbhdStab_eq_arcStab_inf_stab G hreg (G.adj_symm hva1) ha1x1 hx1v.symm]
      exact ⟨⟨hgv.2 a1 hva1, hgv.1⟩, hgx1_eq⟩
    -- Conjugate by gamma in stab G v0 sending a1 -> w0
    rcases (stab_trans_nbhd_of_three_dvd G hreg hconn (h3 v0) hva1).1 w0 hvw0 with ⟨γ, hγv, hγa1⟩
    have hkv_le_kw : nbhdStab G v0 ≤ nbhdStab G w0 := by
      intro g hgv
      have hconj : γ⁻¹ * g * γ ∈ nbhdStab G v0 := by
        have h1 := (mem_nbhdStab_conj γ⁻¹ g v0).mpr hgv
        have hγinv : γ⁻¹ v0 = v0 := ((stab G v0).inv_mem hγv)
        rw [hγinv, inv_inv] at h1
        exact h1
      have ha1_mem : γ⁻¹ * g * γ ∈ nbhdStab G a1 := hkv_le_a1 hconj
      have h2 := (mem_nbhdStab_conj γ (γ⁻¹ * g * γ) a1).mpr ha1_mem
      have hgrp : γ * (γ⁻¹ * g * γ) * γ⁻¹ = g := by group
      rw [hgrp, hγa1] at h2
      exact h2
    have heq_kv_kw : nbhdStab G v0 = nbhdStab G w0 :=
      subgroup_eq_of_le_of_card_eq hkv_le_kw hkv_eq_kw_card
    exact hβnotw (heq_kv_kw ▸ hβv)
  · -- Subcase B2b: beta x1 = x2
    have hx1_no_Nb2 : ∀ z ∈ Nb2, ¬G.Adj x1 z := by
      intro z hz2 hx1z
      have hy1_Nb1 : y1 ∈ Nb1 := mem_erase.mpr ⟨hy1w, (G.mem_neighborFinset _ _).mpr hb1y1⟩
      have hy1z : y1 ≠ z := fun h => Finset.disjoint_left.mp hd_Nb hy1_Nb1 (h ▸ hz2)
      have hx1_2 : (G.neighborFinset x1 ∩ Lw).card = 2 := by
        have hge2 : 2 ≤ (G.neighborFinset x1 ∩ Lw).card := by
          have hsub : ({y1, z} : Finset V) ⊆ G.neighborFinset x1 ∩ Lw := by
            intro t ht; simp only [mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hx1y1, mem_union_left _ hy1_Nb1⟩
            · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hx1z, mem_union_right _ hz2⟩
          calc 2 = ({y1, z} : Finset V).card := (Finset.card_pair hy1z).symm
            _ ≤ (G.neighborFinset x1 ∩ Lw).card := Finset.card_le_card hsub
        have hle2 := hdeg_Lv_Lw x1 (mem_union_left _ (by rw [hNa1_eq]; simp))
        omega
      have hx2_2 : (G.neighborFinset x2 ∩ Lw).card = 2 := by
        rw [← hβx1_swap]
        rw [card_neighbor_inter_map G β Lw (hpres_Lw β hβ_arc_vw) x1]
        exact hx1_2
      exact hnot_both_deg2 ⟨hx1_2, hx2_2⟩
    have hx2_no_Nb1 : ∀ z ∈ Nb1, ¬G.Adj x2 z := by
      intro z hz1 hx2z
      rw [mem_erase, SimpleGraph.mem_neighborFinset] at hz1
      have hβinv_b1 : β.symm b1 = b2 := by rw [← hβb2, β.symm_apply_apply]
      have hβinv_x2 : β.symm x2 = x1 := by rw [← hβx1_swap, β.symm_apply_apply]
      have hβinv_z : β.symm z ∈ Nb2 := by
        rw [mem_erase, SimpleGraph.mem_neighborFinset]
        refine ⟨fun h => hz1.1 (by have h' := congrArg β h; rw [β.apply_symm_apply, hβ_arc_vw.2] at h'; exact h'), ?_⟩
        rw [← hβinv_b1]; exact β.symm.map_rel_iff.mpr hz1.2
      have hadj : G.Adj x1 (β.symm z) := by
        rw [← hβinv_x2]; exact β.symm.map_rel_iff.mpr hx2z
      exact hx1_no_Nb2 (β.symm z) hβinv_z hadj
    let K2 : Subgroup (G ≃g G) := nbhdStab G v0 ⊓ nbhdStab G w0
    have hK2_a1 : K2 ≤ nbhdStab G a1 := by
      intro g ⟨hgv, hgw⟩
      have hgx1_Na1 : g x1 ∈ Na1 := by
        rw [mem_erase, SimpleGraph.mem_neighborFinset]
        refine ⟨fun h => hx1v (g.injective (h.trans hgv.1.symm)), ?_⟩
        rw [← hgv.2 a1 hva1]; exact g.map_rel_iff.mpr ha1x1
      have hgy1_Nb1 : g y1 ∈ Nb1 := by
        rw [mem_erase, SimpleGraph.mem_neighborFinset]
        refine ⟨fun h => hy1w (g.injective (h.trans hgw.1.symm)), ?_⟩
        rw [← hgw.2 b1 hwb1]; exact g.map_rel_iff.mpr hb1y1
      rw [hNa1_eq, mem_insert, mem_singleton] at hgx1_Na1
      have hgx1 : g x1 = x1 := by
        rcases hgx1_Na1 with h1 | h2
        · exact h1
        · exfalso
          exact hx2_no_Nb1 (g y1) hgy1_Nb1 (h2 ▸ g.map_rel_iff.mpr hx1y1)
      rw [nbhdStab_eq_arcStab_inf_stab G hreg (G.adj_symm hva1) ha1x1 hx1v.symm]
      exact ⟨⟨hgv.2 a1 hva1, hgv.1⟩, hgx1⟩
    have hK2_b1 : K2 ≤ nbhdStab G b1 := by
      intro g ⟨hgv, hgw⟩
      have hgx1 : g x1 = x1 := (hK2_a1 ⟨hgv, hgw⟩).2 x1 ha1x1
      have hgy1_Nb1 : g y1 ∈ Nb1 := by
        rw [mem_erase, SimpleGraph.mem_neighborFinset]
        refine ⟨fun h => hy1w (g.injective (h.trans hgw.1.symm)), ?_⟩
        rw [← hgw.2 b1 hwb1]; exact g.map_rel_iff.mpr hb1y1
      rw [hNb1_eq, mem_insert, mem_singleton] at hgy1_Nb1
      have hgy1 : g y1 = y1 := by
        rcases hgy1_Nb1 with h1 | h2
        · exact h1
        · exfalso
          have hx1y2 : G.Adj x1 y2 := by
            have := g.map_rel_iff.mpr hx1y1
            rwa [hgx1, h2] at this
          have hx1b1 : x1 ≠ b1 := fun h => hb_not_Lv b1 (Or.inl rfl)
            (h ▸ mem_union_left _ (by rw [hNa1_eq]; simp))
          exact hno4 (hasCycleOfLen4_of_quad G hb1y1 (G.adj_symm hx1y1) hx1y2 (G.adj_symm hb1y2)
            hx1b1.symm hy2y1.symm)
      rw [nbhdStab_eq_arcStab_inf_stab G hreg (G.adj_symm hwb1) hb1y1 hy1w.symm]
      exact ⟨⟨hgw.2 b1 hwb1, hgw.1⟩, hgy1⟩
    have hK2_a2 : K2 ≤ nbhdStab G a2 := by
      intro g ⟨hgv, hgw⟩
      have hconj : α⁻¹ * g * α ∈ K2 := by
        have hv' := (mem_nbhdStab_conj α⁻¹ g v0).mpr hgv
        have hw' := (mem_nbhdStab_conj α⁻¹ g w0).mpr hgw
        have hαv' : α⁻¹ v0 = v0 := ((arcStab G v0 w0).inv_mem hα_arc).1
        have hαw' : α⁻¹ w0 = w0 := ((arcStab G v0 w0).inv_mem hα_arc).2
        rw [hαv', inv_inv] at hv'; rw [hαw', inv_inv] at hw'
        exact ⟨hv', hw'⟩
      have ha1m := hK2_a1 hconj
      have h2 := (mem_nbhdStab_conj α (α⁻¹ * g * α) a1).mpr ha1m
      have hgrp : α * (α⁻¹ * g * α) * α⁻¹ = g := by group
      rw [hgrp, hαa1] at h2
      exact h2
    have hK2_b2 : K2 ≤ nbhdStab G b2 := by
      intro g ⟨hgv, hgw⟩
      have hconj : β⁻¹ * g * β ∈ K2 := by
        have hv' := (mem_nbhdStab_conj β⁻¹ g v0).mpr hgv
        have hw' := (mem_nbhdStab_conj β⁻¹ g w0).mpr hgw
        have hβv' : β⁻¹ v0 = v0 := ((arcStab G v0 w0).inv_mem hβ_arc_vw).1
        have hβw' : β⁻¹ w0 = w0 := ((arcStab G v0 w0).inv_mem hβ_arc_vw).2
        rw [hβv', inv_inv] at hv'; rw [hβw', inv_inv] at hw'
        exact ⟨hv', hw'⟩
      have hb1m := hK2_b1 hconj
      have h2 := (mem_nbhdStab_conj β (β⁻¹ * g * β) b1).mpr hb1m
      have hgrp : β * (β⁻¹ * g * β) * β⁻¹ = g := by group
      rw [hgrp, hβb1] at h2
      exact h2
    have hv0_edges : ∀ z, G.Adj v0 z → nbhdStab G v0 ⊓ nbhdStab G z = K2 := by
      intro z hvz
      have hNv : G.neighborFinset v0 = {w0, a1, a2} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact (G.mem_neighborFinset _ _).mpr hvw0
          · exact (G.mem_neighborFinset _ _).mpr hva1
          · exact (G.mem_neighborFinset _ _).mpr hva2
        · rw [G.card_neighborFinset_eq_degree, hreg v0]; simp [ha1w.symm, ha2w.symm, ha2a1.symm]
      have hz_mem : z ∈ G.neighborFinset v0 := (G.mem_neighborFinset _ _).mpr hvz
      rw [hNv] at hz_mem; simp only [mem_insert, mem_singleton] at hz_mem
      have hle : K2 ≤ nbhdStab G v0 ⊓ nbhdStab G z := by
        rcases hz_mem with rfl | rfl | rfl
        · exact le_rfl
        · exact le_inf inf_le_left hK2_a1
        · exact le_inf inf_le_left hK2_a2
      rcases (stab_trans_nbhd_of_three_dvd G hreg hconn (h3 v0) hvw0).1 z hvz with ⟨γ, hγv, hγw⟩
      have hcard_eq : Nat.card K2 =
          Nat.card ((nbhdStab G v0 ⊓ nbhdStab G z : Subgroup (G ≃g G))) := by
        have h := card_edgeNbhdStab_map γ v0 w0
        rw [hγv, hγw] at h
        exact h.symm
      exact (subgroup_eq_of_le_of_card_eq hle hcard_eq).symm
    have hw0_edges : ∀ z, G.Adj w0 z → nbhdStab G w0 ⊓ nbhdStab G z = K2 := by
      intro z hwz
      have hNw : G.neighborFinset w0 = {v0, b1, b2} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact (G.mem_neighborFinset _ _).mpr (G.adj_symm hvw0)
          · exact (G.mem_neighborFinset _ _).mpr hwb1
          · exact (G.mem_neighborFinset _ _).mpr hwb2
        · rw [G.card_neighborFinset_eq_degree, hreg w0]; simp [hb1v.symm, hb2v.symm, hb2b1.symm]
      have hz_mem : z ∈ G.neighborFinset w0 := (G.mem_neighborFinset _ _).mpr hwz
      rw [hNw] at hz_mem; simp only [mem_insert, mem_singleton] at hz_mem
      have hle : K2 ≤ nbhdStab G w0 ⊓ nbhdStab G z := by
        rcases hz_mem with rfl | rfl | rfl
        · exact le_inf inf_le_right inf_le_left
        · exact le_inf inf_le_right hK2_b1
        · exact le_inf inf_le_right hK2_b2
      rcases (stab_trans_nbhd_of_three_dvd G hreg hconn (h3 w0) (G.adj_symm hvw0)).1 z hwz with
        ⟨γ, hγw, hγv⟩
      have hcard_eq : Nat.card K2 =
          Nat.card ((nbhdStab G w0 ⊓ nbhdStab G z : Subgroup (G ≃g G))) := by
        have h := card_edgeNbhdStab_map γ w0 v0
        rw [hγw, hγv] at h
        have hcomm : (nbhdStab G w0 ⊓ nbhdStab G v0 : Subgroup (G ≃g G)) = K2 := inf_comm _ _
        rw [hcomm] at h
        exact h.symm
      exact (subgroup_eq_of_le_of_card_eq hle hcard_eq).symm
    have hadj_share : ∀ u x y : V, G.Adj u x → G.Adj u y →
        nbhdStab G u ⊓ nbhdStab G x = nbhdStab G u ⊓ nbhdStab G y := by
      intro u x y hux huy
      rcases het v0 w0 u x hvw0 hux with ⟨g, ⟨hgv, hgw⟩ | ⟨hgv, hgw⟩⟩
      · have hy' : G.Adj v0 (g.symm y) := by
          have := g.symm.map_rel_iff.mpr huy
          rwa [← hgv, g.symm_apply_apply] at this
        have heq := hv0_edges (g.symm y) hy'
        ext h
        have hconj : h = g * (g⁻¹ * h * g) * g⁻¹ := by group
        have h1 : h ∈ nbhdStab G u ⊓ nbhdStab G x ↔ g⁻¹ * h * g ∈ K2 := by
          rw [← hgv, ← hgw]
          conv_lhs => rw [hconj]
          exact ⟨fun ⟨a, b⟩ => ⟨(mem_nbhdStab_conj g _ v0).mp a, (mem_nbhdStab_conj g _ w0).mp b⟩,
                 fun ⟨a, b⟩ => ⟨(mem_nbhdStab_conj g _ v0).mpr a, (mem_nbhdStab_conj g _ w0).mpr b⟩⟩
        have h2 : h ∈ nbhdStab G u ⊓ nbhdStab G y ↔ g⁻¹ * h * g ∈ nbhdStab G v0 ⊓ nbhdStab G (g.symm y) := by
          rw [← hgv]
          have hy_eq : y = g (g.symm y) := (g.apply_symm_apply y).symm
          conv_lhs => rw [hconj, hy_eq]
          exact ⟨fun ⟨a, b⟩ => ⟨(mem_nbhdStab_conj g _ v0).mp a, (mem_nbhdStab_conj g _ (g.symm y)).mp b⟩,
                 fun ⟨a, b⟩ => ⟨(mem_nbhdStab_conj g _ v0).mpr a, (mem_nbhdStab_conj g _ (g.symm y)).mpr b⟩⟩
        rw [h1, h2, heq]
      · have hy' : G.Adj w0 (g.symm y) := by
          have := g.symm.map_rel_iff.mpr huy
          rwa [← hgw, g.symm_apply_apply] at this
        have heq := hw0_edges (g.symm y) hy'
        ext h
        have hconj : h = g * (g⁻¹ * h * g) * g⁻¹ := by group
        have h1 : h ∈ nbhdStab G u ⊓ nbhdStab G x ↔ g⁻¹ * h * g ∈ K2 := by
          rw [← hgw, ← hgv]
          conv_lhs => rw [hconj]
          exact ⟨fun ⟨a, b⟩ => ⟨(mem_nbhdStab_conj g _ v0).mp b, (mem_nbhdStab_conj g _ w0).mp a⟩,
                 fun ⟨a, b⟩ => ⟨(mem_nbhdStab_conj g _ w0).mpr b, (mem_nbhdStab_conj g _ v0).mpr a⟩⟩
        have h2 : h ∈ nbhdStab G u ⊓ nbhdStab G y ↔ g⁻¹ * h * g ∈ nbhdStab G w0 ⊓ nbhdStab G (g.symm y) := by
          rw [← hgw]
          have hy_eq : y = g (g.symm y) := (g.apply_symm_apply y).symm
          conv_lhs => rw [hconj, hy_eq]
          exact ⟨fun ⟨a, b⟩ => ⟨(mem_nbhdStab_conj g _ w0).mp a, (mem_nbhdStab_conj g _ (g.symm y)).mp b⟩,
                 fun ⟨a, b⟩ => ⟨(mem_nbhdStab_conj g _ w0).mpr a, (mem_nbhdStab_conj g _ (g.symm y)).mpr b⟩⟩
        rw [h1, h2, heq]
    have hwalk_K2 : ∀ (a b : V) (p : G.Walk a b) (a' b' : V), G.Adj a a' → G.Adj b b' →
        nbhdStab G a ⊓ nbhdStab G a' = nbhdStab G b ⊓ nbhdStab G b' := by
      intro a b p
      induction p with
      | nil => intro a' b' h1 h2; exact hadj_share _ a' b' h1 h2
      | @cons u x b hux q ih =>
        intro a' b' hua' hbb'
        calc nbhdStab G u ⊓ nbhdStab G a' = nbhdStab G u ⊓ nbhdStab G x :=
              hadj_share u a' x hua' hux
          _ = nbhdStab G x ⊓ nbhdStab G u := inf_comm _ _
          _ = nbhdStab G b ⊓ nbhdStab G b' := ih u b' (G.adj_symm hux) hbb'
    have hK2_bot : K2 = ⊥ := by
      ext g
      simp only [Subgroup.mem_bot]
      constructor
      · intro hg
        ext u
        rcases exists_adj_of_cubic G hreg u with ⟨z, huz⟩
        rcases hconn.preconnected v0 u with ⟨p⟩
        have heq := hwalk_K2 v0 u p w0 z hvw0 huz
        have hguz : g ∈ nbhdStab G u ⊓ nbhdStab G z := heq ▸ hg
        exact hguz.1.1
      · rintro rfl; exact K2.one_mem
    -- Now |Kv| <= 2 * |K2| = 2 and |arcStab| <= 2 * |Kv| <= 4, contradicting hk4
    have hK2_eq_stab : K2 = nbhdStab G v0 ⊓ stab G b1 := by
      ext g
      constructor
      · rintro ⟨hgv, hgw⟩; exact ⟨hgv, hgw.2 b1 hwb1⟩
      · rintro ⟨hgv, hgb1⟩
        refine ⟨hgv, ?_⟩
        rw [nbhdStab_eq_arcStab_inf_stab G hreg (G.adj_symm hvw0) hwb1 hb1v.symm]
        exact ⟨⟨hgv.2 w0 hvw0, hgv.1⟩, hgb1⟩
    have hkv_le2 : Nat.card (nbhdStab G v0) ≤ 2 := by
      by_cases hfix : ∀ g ∈ nbhdStab G v0, g b1 = b1
      · have hle : nbhdStab G v0 ≤ K2 := by
          rw [hK2_eq_stab]; exact fun g hg => ⟨hg, hfix g hg⟩
        have hcard := card_subgroup_le hle
        rw [hK2_bot] at hcard
        simp at hcard
        omega
      · push Not at hfix
        rcases cubic_orbit_two_of_fixed_edge G hreg (nbhdStab G v0) (G.adj_symm hvw0) hwb1
          hb1v.symm (fun _ hg => hg.2 w0 hvw0) (fun _ hg => hg.1) hfix with
          ⟨_, _, _, _, _, hcard, _⟩
        rw [← hK2_eq_stab, hK2_bot] at hcard
        simp at hcard
        omega
    have harc_le4 := card_arcStab_le_two_mul_nbhdStab G hreg hvw0
    omega

/-- Case B: edge-transitive and semisymmetric (no automorphism swaps v0 and w0). -/
lemma semisym_mainBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hi4 : InternallyFourEC G)
    (hArcBnd : ∀ (_hk3 : K3Free G) (_hk23 : K23Free G) {v w : V} (_ : G.Adj v w)
      (H : Subgroup (G ≃g G)), H ≤ arcStab G v w →
      ∃ k : ℕ, Nat.card H = 2 ^ k ∧ 4 * k + (fixSet H).card ≤ Fintype.card V)
    (hGirth7 : ∀ (_hg7 : GirthGe G 7) {v w : V} (_ : G.Adj v w)
      (H : Subgroup (G ≃g G)), H ≤ arcStab G v w →
      ∀ {k : ℕ}, Nat.card H = 2 ^ k → 1 ≤ k → 4 * k + 4 ≤ Fintype.card V)
    (h3 : ∀ v : V, 3 ∣ Nat.card (stab G v))
    {v0 w0 : V} (hvw0 : G.Adj v0 w0)
    (hnoswap : ¬∃ ρ : G ≃g G, ρ v0 = w0 ∧ ρ w0 = v0) :
    MainBound G := by
  have : Finite (G ≃g G) := finite_aut G
  have hconn : G.Connected := threeEdgeConnected_connected G hi4.1
  have het : EdgeTrans G := edgeTrans_of_forall_three_dvd G hreg hconn h3
  rcases semisym_bipartition G hreg hconn h3 hvw0 hnoswap with ⟨X, hbip, _, h2aut⟩
  have hset_le : ∀ S : Finset V, Nat.card (setStab G S) ≤ Nat.card (G ≃g G) := by
    intro S
    rw [← card_top_eq (Γ := G ≃g G)]
    exact card_subgroup_le (Γ := G ≃g G) (le_top : setStab G S ≤ ⊤)
  have hge8_k : 8 ≤ Fintype.card V → ∃ k : ℕ, Nat.card (arcStab G v0 w0) = 2 ^ k ∧
      4 * k + (fixSet (arcStab G v0 w0)).card ≤ Fintype.card V ∧ 4 * k + 2 ≤ Fintype.card V := by
    intro hn8
    have hk3 : K3Free G := i4ec_k3Free G hreg hi4 (by omega)
    have hk23 : K23Free G := i4ec_k23Free G hreg hi4 hn8
    rcases hArcBnd hk3 hk23 hvw0 (arcStab G v0 w0) le_rfl with ⟨k, hk, hle⟩
    have hfix2 : 2 ≤ (fixSet (arcStab G v0 w0)).card := by
      have hsub : ({v0, w0} : Finset V) ⊆ fixSet (arcStab G v0 w0) := by
        intro x hx
        rw [mem_fixSet]
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · intro _ hg; exact hg.1
        · intro _ hg; exact hg.2
      calc 2 = ({v0, w0} : Finset V).card := (Finset.card_pair (G.ne_of_adj hvw0)).symm
        _ ≤ (fixSet (arcStab G v0 w0)).card := Finset.card_le_card hsub
    exact ⟨k, hk, hle, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- n >= 16
    intro hn16
    rcases hge8_k (by omega) with ⟨k, hk, hfix_bnd, h4k2⟩
    by_cases h4k3 : 4 * k + 3 ≤ Fintype.card V
    · have hnpos4 : 0 < (Fintype.card V) ^ 4 := by positivity
      have h16 : 16 * (Nat.card (G ≃g G)) ^ 4 =
          (Fintype.card V) ^ 4 * (81 * 2 ^ (4 * k)) := by
        have hpow : (2 * Nat.card (G ≃g G)) ^ 4 = (Fintype.card V * 3 * 2 ^ k) ^ 4 := by
          rw [h2aut, hk]
        rw [mul_pow, mul_assoc (Fintype.card V), mul_pow, mul_pow, ← pow_mul, mul_comm k 4] at hpow
        norm_num at hpow
        linarith
      have h81 : 81 * 2 ^ (4 * k) < 16 * 2 ^ (Fintype.card V) := by
        calc 81 * 2 ^ (4 * k) < 128 * 2 ^ (4 * k) := by
              have hpos : 0 < 2 ^ (4 * k) := by positivity
              exact Nat.mul_lt_mul_of_pos_right (by norm_num) hpos
          _ = 16 * (2 ^ 3 * 2 ^ (4 * k)) := by ring
          _ = 16 * 2 ^ (4 * k + 3) := by rw [← pow_add, add_comm]
          _ ≤ 16 * 2 ^ (Fintype.card V) :=
              Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by norm_num) h4k3)
      have hmul_lt : 16 * (Nat.card (G ≃g G)) ^ 4 < 16 * ((Fintype.card V) ^ 4 * 2 ^ (Fintype.card V)) := by
        rw [h16]
        calc (Fintype.card V) ^ 4 * (81 * 2 ^ (4 * k))
            < (Fintype.card V) ^ 4 * (16 * 2 ^ (Fintype.card V)) :=
              Nat.mul_lt_mul_of_pos_left h81 hnpos4
          _ = 16 * ((Fintype.card V) ^ 4 * 2 ^ (Fintype.card V)) := by ring
      omega
    · -- Remaining case: 4 * k + 2 = n (so k >= 4, n >= 18)
      exfalso
      have heq_n : 4 * k + 2 = Fintype.card V := by omega
      have hk4 : 4 ≤ k := by omega
      have hn18 : 18 ≤ Fintype.card V := by omega
      have hfix_le2 : (fixSet (arcStab G v0 w0)).card ≤ 2 := by omega
      have hkv_ne_arc : nbhdStab G v0 ≠ arcStab G v0 w0 := by
        intro heq
        have h4 := card_fixSet_nbhdStab_ge_four G hreg v0
        rw [heq] at h4
        omega
      have hkw_ne_arc : nbhdStab G w0 ≠ arcStab G w0 v0 := by
        intro heq
        have h4 := card_fixSet_nbhdStab_ge_four G hreg w0
        have hcomm : arcStab G w0 v0 = arcStab G v0 w0 := inf_comm _ _
        rw [heq, hcomm] at h4
        omega
      have h2kv := card_arcStab_eq_two_mul_nbhdStab_of_ne G hreg hvw0 hkv_ne_arc
      have h2kw := card_arcStab_eq_two_mul_nbhdStab_of_ne G hreg (G.adj_symm hvw0) hkw_ne_arc
      have hcomm : arcStab G w0 v0 = arcStab G v0 w0 := inf_comm _ _
      rw [hcomm] at h2kw
      have hkv_eq_kw_card : Nat.card (nbhdStab G v0) = Nat.card (nbhdStab G w0) := by omega
      have h2k_ge16 : 16 ≤ Nat.card (arcStab G v0 w0) := by
        rw [hk]
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk4
      have hkv_ne_kw : nbhdStab G v0 ≠ nbhdStab G w0 := by
        intro heq
        have hle2 := edgeTrans_kv_eq_kw_imp_le_two G hreg hconn het hvw0 heq
        omega
      have hα_ex : ∃ α ∈ nbhdStab G w0, α ∉ nbhdStab G v0 := by
        by_contra hall
        push Not at hall
        exact hkv_ne_kw (subgroup_eq_of_le_of_card_eq hall hkv_eq_kw_card.symm).symm
      have hβ_ex : ∃ β ∈ nbhdStab G v0, β ∉ nbhdStab G w0 := by
        by_contra hall
        push Not at hall
        exact hkv_ne_kw (subgroup_eq_of_le_of_card_eq hall hkv_eq_kw_card)
      have hno4 : ¬HasCycleOfLen G 4 :=
        edgeTrans_no_c4 G hreg hi4.1 (by omega) het hvw0 hα_ex hβ_ex
      have hno_odd : ∀ L, ¬Even L → ¬HasCycleOfLen G L := fun L hodd hcyc =>
        hodd (bipartite_cycle_even G X hbip hcyc)
      have hg6 : GirthGe G 6 := by
        intro L hL hcyc
        rcases hcyc with ⟨h3L, f, hf1, hf2⟩
        have hL' : L = 3 ∨ L = 4 ∨ L = 5 := by omega
        rcases hL' with rfl | rfl | rfl
        · exact hno_odd 3 (by decide) ⟨h3L, f, hf1, hf2⟩
        · exact hno4 ⟨h3L, f, hf1, hf2⟩
        · exact hno_odd 5 (by decide) ⟨h3L, f, hf1, hf2⟩
      have hno6 : ¬HasCycleOfLen G 6 := fun hc6 =>
        semisym_no_c6_of_k_ge_4 G hreg hi4.1 hn18 h3 hvw0 hg6 hkv_eq_kw_card hα_ex hβ_ex
          (by omega) hc6
      have hg7 : GirthGe G 7 := by
        intro L hL
        by_cases hL6 : L = 6
        · exact hL6 ▸ hno6
        · exact hg6 L (by omega)
      have h4k4 := hGirth7 hg7 hvw0 (arcStab G v0 w0) le_rfl hk (by omega)
      omega
  · -- n = 4
    intro hn4
    have h := card_aut_le_factorial G
    rw [hn4] at h
    exact h.trans (by decide)
  · -- n = 6
    intro hn6
    rcases arcStab_two_group_and_bfs G hreg hconn hvw0 (arcStab G v0 w0) le_rfl with ⟨k, hk, hle⟩
    have hk2 : k ≤ 2 := by omega
    have h2k : 2 ^ k ≤ 4 := by
      calc 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hk2
        _ = 4 := rfl
    have h36 : Nat.card (G ≃g G) ≤ 36 := by rw [hn6, hk] at h2aut; nlinarith
    exact ⟨by omega, fun S _ _ => (hset_le S).trans h36⟩
  · -- n = 8
    intro hn8
    rcases hge8_k (by omega) with ⟨k, hk, _, hle⟩
    have hk1 : k ≤ 1 := by omega
    have h2k : 2 ^ k ≤ 2 := by
      calc 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hk1
        _ = 2 := rfl
    rw [hn8, hk] at h2aut; nlinarith
  · -- n = 10
    intro hn10
    rcases hge8_k (by omega) with ⟨k, hk, _, hle⟩
    have hk2 : k ≤ 2 := by omega
    have h2k : 2 ^ k ≤ 4 := by
      calc 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hk2
        _ = 4 := rfl
    have h60 : Nat.card (G ≃g G) ≤ 60 := by rw [hn10, hk] at h2aut; nlinarith
    exact ⟨by omega, fun S _ _ => (hset_le S).trans (by omega)⟩
  · -- n = 12
    intro hn12
    rcases hge8_k (by omega) with ⟨k, hk, _, hle⟩
    have hk2 : k ≤ 2 := by omega
    have h2k : 2 ^ k ≤ 4 := by
      calc 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hk2
        _ = 4 := rfl
    rw [hn12, hk] at h2aut; nlinarith
  · -- n = 14
    intro hn14
    rcases hge8_k (by omega) with ⟨k, hk, _, hle⟩
    have hk3 : k ≤ 3 := by omega
    have h2k : 2 ^ k ≤ 8 := by
      calc 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hk3
        _ = 8 := rfl
    have h168 : Nat.card (G ≃g G) ≤ 168 := by rw [hn14, hk] at h2aut; nlinarith
    exact ⟨by omega, fun S _ _ => (hset_le S).trans h168⟩

theorem i4ec_mainBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hi4 : InternallyFourEC G)
    (hArcBnd : ∀ (_hk3 : K3Free G) (_hk23 : K23Free G) {v w : V} (_ : G.Adj v w)
      (H : Subgroup (G ≃g G)), H ≤ arcStab G v w →
      ∃ k : ℕ, Nat.card H = 2 ^ k ∧ 4 * k + (fixSet H).card ≤ Fintype.card V)
    (hGirth7 : ∀ (_hg7 : GirthGe G 7) {v w : V} (_ : G.Adj v w)
      (H : Subgroup (G ≃g G)), H ≤ arcStab G v w →
      ∀ {k : ℕ}, Nat.card H = 2 ^ k → 1 ≤ k → 4 * k + 4 ≤ Fintype.card V) :
    MainBound G := by
  by_cases h3 : ∀ v : V, 3 ∣ Nat.card (stab G v)
  · have hne : Nonempty V := Fintype.card_pos_iff.mp (by have := hi4.1.1; omega)
    rcases hne with ⟨v0⟩
    rcases exists_adj_of_cubic G hreg v0 with ⟨w0, hvw0⟩
    by_cases hswap : ∃ ρ : G ≃g G, ρ v0 = w0 ∧ ρ w0 = v0
    · exact arcTrans_mainBound G hreg hi4 hArcBnd h3 hvw0 hswap
    · exact semisym_mainBound G hreg hi4 hArcBnd hGirth7 h3 hvw0 hswap
  · push Not at h3
    rcases h3 with ⟨v, hv⟩
    exact nonEdgeTrans_mainBound G hreg hi4 hArcBnd hv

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

-- Section 6: Case Ia: exactly two complementary minimal 3-edge cuts

lemma caseIa_aut_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    {U1 U2 : Finset V} (hne : U1 ≠ U2) (hM : minCuts G = {U1, U2})
    (hunion : U1 ∪ U2 = Finset.univ) :
    Nat.card (G ≃g G) ≤
      12 * Nat.card (nbhdStab (pieceGraph G U1) none) *
        Nat.card (nbhdStab (pieceGraph G U2) none) := by
  have hU1_mem : U1 ∈ minCuts G := by rw [hM]; simp
  have hU2_mem : U2 ∈ minCuts G := by rw [hM]; simp
  have hU1_nt : NonTriv3Cut G U1 := ((mem_minCuts G).mp hU1_mem).1
  have hU2_nt : NonTriv3Cut G U2 := ((mem_minCuts G).mp hU2_mem).1
  have hdisj : Disjoint U1 U2 := minCuts_disjoint G h3e hU1_mem hU2_mem hne
  have hU2_compl : U2 = U1ᶜ := by
    ext x
    simp only [mem_compl]
    constructor
    · intro hx2 hx1; exact Finset.disjoint_left.mp hdisj hx1 hx2
    · intro hx1
      have : x ∈ U1 ∪ U2 := by rw [hunion]; exact mem_univ x
      rcases mem_union.mp this with h1 | h2
      · exact absurd h1 hx1
      · exact h2
  let T1 := boundary G U1
  let T2 := boundary G U2
  have hT1_card : T1.card = 3 := card_boundary_eq_three G hreg h3e hU1_nt
  have hT2_card : T2.card = 3 := card_boundary_eq_three G hreg h3e hU2_nt
  have hg_cases : ∀ g : G ≃g G,
      (∀ x, g x ∈ U1 ↔ x ∈ U1) ∨ (∀ x, g x ∈ U2 ↔ x ∈ U1) := by
    intro g
    have hmem : U1.map g.toEquiv.toEmbedding ∈ minCuts G := aut_map_mem_minCuts G g hU1_mem
    rw [hM, mem_insert, mem_singleton] at hmem
    rcases hmem with h1 | h2
    · left
      intro x
      constructor
      · intro hgx
        rw [← h1] at hgx
        simp only [mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding] at hgx
        rcases hgx with ⟨a, ha, hfa⟩
        exact (g.injective hfa) ▸ ha
      · intro hx
        rw [← h1]
        exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
    · right
      intro x
      constructor
      · intro hgx
        rw [← h2] at hgx
        simp only [mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding] at hgx
        rcases hgx with ⟨a, ha, hfa⟩
        exact (g.injective hfa) ▸ ha
      · intro hx
        rw [← h2]
        exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
  have hbdry_map : ∀ (g : G ≃g G) (A : Finset V), (∀ x, g x ∈ A ↔ x ∈ U1) →
      ∀ u, g u ∈ boundary G A ↔ u ∈ T1 := by
    intro g A hA u
    simp only [T1, boundary, mem_filter]
    constructor
    · rintro ⟨huA, w, hwA, hadj⟩
      refine ⟨(hA u).mp huA, g.symm w, fun hmem => hwA ((hA (g.symm w)).mpr hmem |> fun h => by
        simpa using h), ?_⟩
      have := g.symm.map_rel_iff.mpr hadj
      simpa using this
    · rintro ⟨hu1, v, hv1, hadj⟩
      exact ⟨(hA u).mpr hu1, g v, fun hmem => hv1 ((hA v).mp hmem), g.map_rel_iff.mpr hadj⟩
  let K : Subgroup (G ≃g G) :=
    { carrier := {g | (∀ x, g x ∈ U1 ↔ x ∈ U1) ∧ ∀ u ∈ T1, g u = u}
      mul_mem' := by
        intro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
        refine ⟨fun x => (ha1 (b x)).trans (hb1 x), fun u hu => ?_⟩
        change a (b u) = u
        rw [hb2 u hu, ha2 u hu]
      one_mem' := ⟨fun _ => Iff.rfl, fun _ _ => rfl⟩
      inv_mem' := by
        intro a ⟨ha1, ha2⟩
        refine ⟨fun x => ?_, fun u hu => ?_⟩
        · change a.symm x ∈ U1 ↔ x ∈ U1
          have h := ha1 (a.symm x)
          rw [a.apply_symm_apply] at h
          exact h.symm
        · change a.symm u = u
          exact a.injective ((a.apply_symm_apply u).trans (ha2 u hu).symm) }
  have hK_U2 : ∀ g ∈ K, (∀ x, g x ∈ U2 ↔ x ∈ U2) ∧ ∀ v ∈ T2, g v = v := by
    intro g ⟨hg1, hgT1⟩
    have hg2 : ∀ x, g x ∈ U2 ↔ x ∈ U2 := by
      intro x; rw [hU2_compl]; simp [hg1 x]
    refine ⟨hg2, fun v hv => ?_⟩
    simp only [T2, boundary, mem_filter] at hv
    rcases hv with ⟨hv2, u, hu2, hvu⟩
    have hu1 : u ∈ U1 := by
      rw [hU2_compl, mem_compl] at hu2
      by_contra hnu; exact hu2 hnu
    have hv1 : v ∉ U1 := by rw [hU2_compl, mem_compl] at hv2; exact hv2
    have huv : G.Adj u v := G.adj_symm hvu
    have huT1 : u ∈ T1 := mem_filter.mpr ⟨hu1, v, hv1, huv⟩
    have hgu : g u = u := hgT1 u huT1
    have hgv1 : g v ∉ U1 := fun h => hv1 ((hg1 v).mp h)
    have hugv : G.Adj u (g v) := hgu ▸ g.map_rel_iff.mpr huv
    have hcard_le : (G.neighborFinset u \ U1).card ≤ 1 :=
      nonTriv3Cut_matching_left G hreg h3e hU1_nt hu1
    have hv_mem : v ∈ G.neighborFinset u \ U1 :=
      mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr huv, hv1⟩
    have hgv_mem : g v ∈ G.neighborFinset u \ U1 :=
      mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hugv, hgv1⟩
    exact Finset.card_le_one.mp hcard_le (g v) hgv_mem v hv_mem
  have hK_le : Nat.card K ≤
      Nat.card (nbhdStab (pieceGraph G U1) none) * Nat.card (nbhdStab (pieceGraph G U2) none) := by
    rw [← Nat.card_prod]
    refine Nat.card_le_card_of_injective
      (fun g : K =>
        (restrictToPiece G U1 g.1 g.2.1 g.2.2,
         restrictToPiece G U2 g.1 (hK_U2 g.1 g.2).1 (hK_U2 g.1 g.2).2)) ?_
    intro g1 g2 heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    ext x
    by_cases hx1 : x ∈ U1
    · have hval := congrArg (fun f : nbhdStab (pieceGraph G U1) none => f.1 (some ⟨x, hx1⟩)) h1
      dsimp only [restrictToPiece] at hval
      exact congrArg Subtype.val (Option.some.inj hval)
    · have hx2 : x ∈ U2 := by rw [hU2_compl]; exact mem_compl.mpr hx1
      have hval := congrArg (fun f : nbhdStab (pieceGraph G U2) none => f.1 (some ⟨x, hx2⟩)) h2
      dsimp only [restrictToPiece] at hval
      exact congrArg Subtype.val (Option.some.inj hval)
  let e1 : T1 ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hT1_card)
  let e2 : T2 ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hT2_card)
  classical
  let mkPerm : ∀ (g : G ≃g G) (A : Finset V), (∀ x, g x ∈ A ↔ x ∈ U1) →
      (boundary G A ≃ Fin 3) → Equiv.Perm (Fin 3) :=
    fun g A hA eA =>
      let eqv : T1 ≃ boundary G A :=
        { toFun := fun u => ⟨g u.1, (hbdry_map g A hA u.1).mpr u.2⟩
          invFun := fun v => ⟨g.symm v.1, (hbdry_map g A hA (g.symm v.1)).mp (by
            rw [g.apply_symm_apply]; exact v.2)⟩
          left_inv := fun u => Subtype.ext (g.symm_apply_apply u.1)
          right_inv := fun v => Subtype.ext (g.apply_symm_apply v.1) }
      e1.symm.trans (eqv.trans eA)
  let F : (G ≃g G) → Bool × Equiv.Perm (Fin 3) := fun g =>
    if h1 : ∀ x, g x ∈ U1 ↔ x ∈ U1 then
      (false, mkPerm g U1 h1 e1)
    else
      (true, mkPerm g U2 ((hg_cases g).resolve_left h1) e2)
  have hF_wd : ∀ g1 g2 : G ≃g G, g1⁻¹ * g2 ∈ K → F g1 = F g2 := by
    intro g1 g2 hrel
    rcases hrel with ⟨hkU1, hkT1⟩
    have hg2_eq : ∀ x, g2 x = g1 ((g1⁻¹ * g2) x) := by
      intro x; change g2 x = g1 (g1.symm (g2 x)); simp
    have hsame_U1 : (∀ x, g1 x ∈ U1 ↔ x ∈ U1) ↔ (∀ x, g2 x ∈ U1 ↔ x ∈ U1) := by
      constructor <;> intro h x
      · rw [hg2_eq x, h, hkU1 x]
      · have := h ((g1⁻¹ * g2)⁻¹ x)
        rw [hg2_eq] at this
        have hmul : (g1⁻¹ * g2) ((g1⁻¹ * g2)⁻¹ x) = x := by
          change ((g1⁻¹ * g2) * (g1⁻¹ * g2)⁻¹) x = x; simp
        rw [hmul] at this
        have hinv : (g1⁻¹ * g2)⁻¹ x ∈ U1 ↔ x ∈ U1 := by
          have := hkU1 ((g1⁻¹ * g2)⁻¹ x)
          rw [hmul] at this
          exact this.symm
        exact this.trans hinv
    have hsame_T1 : ∀ u ∈ T1, g2 u = g1 u := by
      intro u hu
      rw [hg2_eq u, hkT1 u hu]
    by_cases h1 : ∀ x, g1 x ∈ U1 ↔ x ∈ U1
    · have h2 : ∀ x, g2 x ∈ U1 ↔ x ∈ U1 := hsame_U1.mp h1
      simp only [F, dif_pos h1, dif_pos h2, Prod.mk.injEq, true_and]
      refine Equiv.ext fun i => ?_
      dsimp only [mkPerm, Equiv.trans_apply]
      exact congrArg e1 (Subtype.ext (hsame_T1 (e1.symm i).1 (e1.symm i).2).symm)
    · have h2 : ¬ (∀ x, g2 x ∈ U1 ↔ x ∈ U1) := fun h => h1 (hsame_U1.mpr h)
      simp only [F, dif_neg h1, dif_neg h2, Prod.mk.injEq, true_and]
      refine Equiv.ext fun i => ?_
      dsimp only [mkPerm, Equiv.trans_apply]
      exact congrArg e2 (Subtype.ext (hsame_T1 (e1.symm i).1 (e1.symm i).2).symm)
  have hF_inj : ∀ g1 g2 : G ≃g G, F g1 = F g2 → g1⁻¹ * g2 ∈ K := by
    intro g1 g2 heq
    by_cases h1 : ∀ x, g1 x ∈ U1 ↔ x ∈ U1
    · by_cases h2 : ∀ x, g2 x ∈ U1 ↔ x ∈ U1
      · simp only [F, dif_pos h1, dif_pos h2, Prod.mk.injEq, true_and] at heq
        refine ⟨fun x => ?_, fun u hu => ?_⟩
        · change g1.symm (g2 x) ∈ U1 ↔ x ∈ U1
          have h := h1 (g1.symm (g2 x))
          rw [g1.apply_symm_apply] at h
          exact h.symm.trans (h2 x)
        · change g1.symm (g2 u) = u
          have hi := Equiv.congr_fun heq (e1 ⟨u, hu⟩)
          dsimp only [mkPerm, Equiv.trans_apply] at hi
          have hsub := e1.injective hi
          simp only [Equiv.symm_apply_apply] at hsub
          have hval : g1 u = g2 u := congrArg Subtype.val hsub
          rw [← hval]
          exact g1.symm_apply_apply u
      · simp only [F, dif_pos h1, dif_neg h2, Prod.mk.injEq] at heq
        exact absurd heq.1 (by decide)
    · by_cases h2 : ∀ x, g2 x ∈ U1 ↔ x ∈ U1
      · simp only [F, dif_neg h1, dif_pos h2, Prod.mk.injEq] at heq
        exact absurd heq.1 (by decide)
      · simp only [F, dif_neg h1, dif_neg h2, Prod.mk.injEq, true_and] at heq
        have h1' : ∀ x, g1 x ∈ U2 ↔ x ∈ U1 := (hg_cases g1).resolve_left h1
        have h2' : ∀ x, g2 x ∈ U2 ↔ x ∈ U1 := (hg_cases g2).resolve_left h2
        refine ⟨fun x => ?_, fun u hu => ?_⟩
        · change g1.symm (g2 x) ∈ U1 ↔ x ∈ U1
          have h := h1' (g1.symm (g2 x))
          rw [g1.apply_symm_apply] at h
          exact h.symm.trans (h2' x)
        · change g1.symm (g2 u) = u
          have hi := Equiv.congr_fun heq (e1 ⟨u, hu⟩)
          dsimp only [mkPerm, Equiv.trans_apply] at hi
          have hsub := e2.injective hi
          simp only [Equiv.symm_apply_apply] at hsub
          have hval : g1 u = g2 u := congrArg Subtype.val hsub
          rw [← hval]
          exact g1.symm_apply_apply u
  let Fq : (G ≃g G) ⧸ K → Bool × Equiv.Perm (Fin 3) :=
    Quotient.lift F (fun g1 g2 h => hF_wd g1 g2 (QuotientGroup.leftRel_apply.mp h))
  have hFq_inj : Function.Injective Fq := by
    intro q1 q2 heq
    refine Quotient.inductionOn₂ q1 q2 (fun g1 g2 h => ?_) heq
    exact QuotientGroup.eq.mpr (hF_inj g1 g2 h)
  have hidx_le : K.index ≤ 12 := by
    rw [Subgroup.index_eq_card]
    calc Nat.card ((G ≃g G) ⧸ K)
        ≤ Nat.card (Bool × Equiv.Perm (Fin 3)) := Nat.card_le_card_of_injective Fq hFq_inj
      _ = 12 := by
          rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
              Fintype.card_bool, Fintype.card_perm, Fintype.card_fin]
          norm_num
  have hmul : Nat.card K * K.index = Nat.card (G ≃g G) := Subgroup.card_mul_index K
  calc Nat.card (G ≃g G)
      = K.index * Nat.card K := by rw [← hmul, mul_comm]
    _ ≤ 12 * (Nat.card (nbhdStab (pieceGraph G U1) none) *
          Nat.card (nbhdStab (pieceGraph G U2) none)) := Nat.mul_le_mul hidx_le hK_le
    _ = 12 * Nat.card (nbhdStab (pieceGraph G U1) none) *
          Nat.card (nbhdStab (pieceGraph G U2) none) := by ring

lemma caseIa_mainBound
    (hNbhd : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.IsRegularOfDegree 3 → InternallyFourEC H → ∀ p : Fin m,
      (Nat.card (nbhdStab H p)) ^ 4 ≤ 2 ^ (m - 2) ∧ (m = 4 → Nat.card (nbhdStab H p) = 1))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G)
    (hM2 : (minCuts G).card = 2) (hMuniv : (minCuts G).biUnion id = Finset.univ) :
    MainBound G := by
  unfold MainBound
  rcases Finset.card_eq_two.mp hM2 with ⟨U1, U2, hne, hM⟩
  have hU1_mem : U1 ∈ minCuts G := by rw [hM]; simp
  have hU2_mem : U2 ∈ minCuts G := by rw [hM]; simp
  have hU1_nt : NonTriv3Cut G U1 := ((mem_minCuts G).mp hU1_mem).1
  have hU2_nt : NonTriv3Cut G U2 := ((mem_minCuts G).mp hU2_mem).1
  have hdisj : Disjoint U1 U2 := minCuts_disjoint G h3e hU1_mem hU2_mem hne
  have hunion : U1 ∪ U2 = Finset.univ := by
    rw [← hMuniv, hM]; simp
  have hcards : U1.card + U2.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hb1 := nonTriv3Cut_card_bounds G hreg hU1_nt
  have hb2 := nonTriv3Cut_card_bounds G hreg hU2_nt
  have hc1 := pieceGraph_nbhd_bound hNbhd G hreg h3e hU1_mem
  have hc2 := pieceGraph_nbhd_bound hNbhd G hreg h3e hU2_mem
  have haut := caseIa_aut_bound G hreg h3e hne hM hunion
  set n := Fintype.card V
  set a := Nat.card (G ≃g G)
  set c1 := Nat.card (nbhdStab (pieceGraph G U1) none)
  set c2 := Nat.card (nbhdStab (pieceGraph G U2) none)
  have ha4 : a ^ 4 ≤ 5184 * 2 ^ n := by
    have h1 : a ^ 4 ≤ (12 * c1 * c2) ^ 4 := Nat.pow_le_pow_left haut 4
    have h2 : (12 * c1 * c2) ^ 4 = 20736 * c1 ^ 4 * c2 ^ 4 := by ring
    have h3 : 20736 * c1 ^ 4 * c2 ^ 4 ≤ 20736 * 2 ^ (U1.card - 1) * 2 ^ (U2.card - 1) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 20736 hc1.1) hc2.1
    have h4 : 20736 * 2 ^ (U1.card - 1) * 2 ^ (U2.card - 1) = 5184 * 2 ^ n := by
      have hexp : 2 + (U1.card - 1) + (U2.card - 1) = n := by omega
      calc 20736 * 2 ^ (U1.card - 1) * 2 ^ (U2.card - 1)
          = 5184 * (2 ^ 2 * 2 ^ (U1.card - 1) * 2 ^ (U2.card - 1)) := by ring
        _ = 5184 * 2 ^ (2 + (U1.card - 1) + (U2.card - 1)) := by rw [pow_add, pow_add]
        _ = 5184 * 2 ^ n := by rw [hexp]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hn16
    have hpow : 16 ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hn16 4
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    calc a ^ 4 ≤ 5184 * 2 ^ n := ha4
      _ < 16 ^ 4 * 2 ^ n := Nat.mul_lt_mul_of_pos_right (by norm_num) hpos
      _ ≤ n ^ 4 * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) hpow
  · intro hn4; omega
  · intro hn6
    have hU1_3 : U1.card = 3 := by omega
    have hU2_3 : U2.card = 3 := by omega
    have hc1_1 : c1 = 1 := hc1.2 hU1_3
    have hc2_1 : c2 = 1 := hc2.2 hU2_3
    have ha12 : a ≤ 12 := by rw [hc1_1, hc2_1] at haut; omega
    exact ⟨by omega, fun S _ _ => (modD_card_subgroup_le (setStab G S)).trans (by omega)⟩
  · intro hn8
    rw [hn8] at ha4
    exact modD_le_of_pow_four_le (ha4.trans (by norm_num))
  · intro hn10
    rw [hn10] at ha4
    have ha72 : a ≤ 72 := modD_le_of_pow_four_le (ha4.trans (by norm_num))
    exact ⟨by omega, fun S _ _ => (modD_card_subgroup_le (setStab G S)).trans ha72⟩
  · intro hn12
    rw [hn12] at ha4
    exact modD_le_of_pow_four_le (ha4.trans (by norm_num))
  · intro hn14
    rw [hn14] at ha4
    have ha168 : a ≤ 168 := modD_le_of_pow_four_le (ha4.trans (by norm_num))
    exact ⟨by omega, fun S _ _ => (modD_card_subgroup_le (setStab G S)).trans ha168⟩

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

/-- Helper for combining a fourth-power constant comparison into a^4 < n^4 * 2^n. -/
lemma pow_four_lt_of_const {n n' a r c m : ℕ}
    (hn'_lt : n' < n) (hmn : m ≤ n) (hrc : r ≤ c)
    (ha4 : a ^ 4 ≤ r ^ 4 * 2 ^ (n - n'))
    (hconst : c ^ 4 < m ^ 4 * 2 ^ n') :
    a ^ 4 < n ^ 4 * 2 ^ n := by
  have h2split : 2 ^ n' * 2 ^ (n - n') = 2 ^ n := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hn'_lt)]
  have hpos : 0 < 2 ^ (n - n') := Nat.two_pow_pos _
  have hr4 : r ^ 4 ≤ c ^ 4 := Nat.pow_le_pow_left hrc 4
  have hmn4 : m ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hmn 4
  have hcmp : c ^ 4 < n ^ 4 * 2 ^ n' :=
    lt_of_lt_of_le hconst (Nat.mul_le_mul_right (2 ^ n') hmn4)
  calc a ^ 4 ≤ r ^ 4 * 2 ^ (n - n') := ha4
    _ ≤ c ^ 4 * 2 ^ (n - n') := Nat.mul_le_mul_right _ hr4
    _ < (n ^ 4 * 2 ^ n') * 2 ^ (n - n') := Nat.mul_lt_mul_of_pos_right hcmp hpos
    _ = n ^ 4 * 2 ^ n := by rw [mul_assoc, h2split]

/-- Helper for Case Ib/II when n >= 16 and n' = 6. -/
lemma caseIb_arith_ge16_n6 {n s k4 a r k : ℕ}
    (hn_even : Even n) (hn16 : 16 ≤ n)
    (hs_le : s ≤ 6) (hk4_le : k4 ≤ s)
    (hdiff : 2 * k4 + 4 * (s - k4) ≤ n - 6)
    (ha_eq : a = r * k)
    (hk_bd : k ^ 4 * 4 ^ k4 ≤ 2 ^ (n - 6))
    (hr72 : r ≤ 72) (hr36 : s < 6 → r ≤ 36) :
    a ^ 4 < n ^ 4 * 2 ^ n := by
  have h6lt : 6 < n := by omega
  have hk_simple : k ^ 4 ≤ 2 ^ (n - 6) := by
    have h4pos : 1 ≤ 4 ^ k4 := Nat.one_le_pow _ _ (by norm_num)
    exact le_trans (by simpa using Nat.mul_le_mul_left (k ^ 4) h4pos) hk_bd
  have ha4_le : a ^ 4 ≤ r ^ 4 * 2 ^ (n - 6) := by
    rw [ha_eq, mul_pow]
    exact Nat.mul_le_mul_left _ hk_simple
  by_cases hn26 : 26 ≤ n
  · exact pow_four_lt_of_const h6lt hn26 hr72 ha4_le (by norm_num)
  · by_cases hs6 : s < 6
    · exact pow_four_lt_of_const h6lt hn16 (hr36 hs6) ha4_le (by norm_num)
    · rcases hn_even with ⟨m, hm⟩
      have hk4_ge2 : 2 ≤ k4 := by omega
      have h16_le : 16 ≤ 4 ^ k4 := by
        calc 16 = 4 ^ 2 := by norm_num
          _ ≤ 4 ^ k4 := Nat.pow_le_pow_right (by norm_num) hk4_ge2
      have hk16 : k ^ 4 * 16 ≤ 2 ^ (n - 6) :=
        (Nat.mul_le_mul_left (k ^ 4) h16_le).trans hk_bd
      have hr4 : r ^ 4 ≤ 72 ^ 4 := Nat.pow_le_pow_left hr72 4
      have hpos : 0 < 2 ^ (n - 6) := Nat.two_pow_pos _
      have h2split : 2 ^ 6 * 2 ^ (n - 6) = 2 ^ n := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hconst : 72 ^ 4 < 16 * (16 ^ 4 * 2 ^ 6) := by norm_num
      have hmn4 : 16 ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hn16 4
      have hcmp : 72 ^ 4 < 16 * (n ^ 4 * 2 ^ 6) :=
        lt_of_lt_of_le hconst (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right (2 ^ 6) hmn4))
      have hmul16 : a ^ 4 * 16 < 16 * (n ^ 4 * 2 ^ n) := by
        calc a ^ 4 * 16 = r ^ 4 * (k ^ 4 * 16) := by rw [ha_eq, mul_pow, mul_assoc]
          _ ≤ 72 ^ 4 * 2 ^ (n - 6) := Nat.mul_le_mul hr4 hk16
          _ < (16 * (n ^ 4 * 2 ^ 6)) * 2 ^ (n - 6) := Nat.mul_lt_mul_of_pos_right hcmp hpos
          _ = 16 * (n ^ 4 * 2 ^ n) := by rw [mul_assoc, mul_assoc, h2split]
      exact Nat.lt_of_mul_lt_mul_left (by rw [mul_comm 16 (a ^ 4)]; exact hmul16)

/-- Arithmetic bound for Case Ib/II when n >= 16. -/
lemma caseIb_arith_ge16 {n n' s k4 a r k : ℕ}
    (hn_even : Even n) (hn'_even : Even n')
    (hn'_ge4 : 4 ≤ n') (hn'_lt : n' < n)
    (hs_le : s ≤ n') (hk4_le : k4 ≤ s)
    (hdiff : 2 * k4 + 4 * (s - k4) ≤ n - n')
    (ha_eq : a = r * k)
    (hk_bd : k ^ 4 * 4 ^ k4 ≤ 2 ^ (n - n'))
    (hr_16 : 16 ≤ n' → r ^ 4 < n' ^ 4 * 2 ^ n')
    (hr_4 : n' = 4 → r ≤ 24)
    (hr_6 : n' = 6 → r ≤ 72 ∧ (s < 6 → r ≤ 36))
    (hr_8 : n' = 8 → r ≤ 48)
    (hr_10 : n' = 10 → r ≤ 120 ∧ (s < 10 → r ≤ 72))
    (hr_12 : n' = 12 → r ≤ 102)
    (hr_14 : n' = 14 → r ≤ 336 ∧ (s < 14 → r ≤ 168))
    (hn16 : 16 ≤ n) :
    a ^ 4 < n ^ 4 * 2 ^ n := by
  have hk_simple : k ^ 4 ≤ 2 ^ (n - n') := by
    have h4pos : 1 ≤ 4 ^ k4 := Nat.one_le_pow _ _ (by norm_num)
    exact le_trans (by simpa using Nat.mul_le_mul_left (k ^ 4) h4pos) hk_bd
  have h2split : 2 ^ n' * 2 ^ (n - n') = 2 ^ n := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hn'_lt)]
  have ha4_le : a ^ 4 ≤ r ^ 4 * 2 ^ (n - n') := by
    rw [ha_eq, mul_pow]
    exact Nat.mul_le_mul_left _ hk_simple
  by_cases hn'16 : 16 ≤ n'
  · have hr4 := hr_16 hn'16
    have hpos : 0 < 2 ^ (n - n') := Nat.two_pow_pos _
    have hlt : r ^ 4 * 2 ^ (n - n') < (n' ^ 4 * 2 ^ n') * 2 ^ (n - n') :=
      Nat.mul_lt_mul_of_pos_right hr4 hpos
    have hle : n' ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left (le_of_lt hn'_lt) 4
    calc a ^ 4 ≤ r ^ 4 * 2 ^ (n - n') := ha4_le
      _ < (n' ^ 4 * 2 ^ n') * 2 ^ (n - n') := hlt
      _ = n' ^ 4 * 2 ^ n := by rw [mul_assoc, h2split]
      _ ≤ n ^ 4 * 2 ^ n := Nat.mul_le_mul_right _ hle
  · have hcase : n' = 4 ∨ n' = 6 ∨ n' = 8 ∨ n' = 10 ∨ n' = 12 ∨ n' = 14 := by
      rcases hn'_even with ⟨m, hm⟩; omega
    have h2s : 2 * s ≤ n - n' := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_four_lt_of_const hn'_lt hn16 (hr_4 rfl) ha4_le (by norm_num)
    · exact caseIb_arith_ge16_n6 hn_even hn16 hs_le hk4_le hdiff ha_eq hk_bd
        (hr_6 rfl).1 (hr_6 rfl).2
    · exact pow_four_lt_of_const hn'_lt hn16 (hr_8 rfl) ha4_le (by norm_num)
    · rcases hr_10 rfl with ⟨hr120, hr72⟩
      by_cases hn22 : 22 ≤ n
      · exact pow_four_lt_of_const hn'_lt hn22 hr120 ha4_le (by norm_num)
      · have hs10 : s < 10 := by omega
        exact pow_four_lt_of_const hn'_lt hn16 (hr72 hs10) ha4_le (by norm_num)
    · exact pow_four_lt_of_const hn'_lt hn16 (hr_12 rfl) ha4_le (by norm_num)
    · rcases hr_14 rfl with ⟨hr336, hr168⟩
      by_cases hn30 : 30 ≤ n
      · exact pow_four_lt_of_const hn'_lt hn30 hr336 ha4_le (by norm_num)
      · have hs14 : s < 14 := by omega
        exact pow_four_lt_of_const hn'_lt hn16 (hr168 hs14) ha4_le (by norm_num)

/-- Arithmetic bounds for Case Ib/II when n <= 14. -/
lemma caseIb_arith_small {n n' s k4 a r k : ℕ}
    (hn'_even : Even n')
    (hn'_ge4 : 4 ≤ n') (hn'_lt : n' < n)
    (hs_pos : 1 ≤ s) (hk4_le : k4 ≤ s)
    (hdiff : 2 * k4 + 4 * (s - k4) ≤ n - n')
    (ha_eq : a = r * k)
    (hk_bd : k ^ 4 * 4 ^ k4 ≤ 2 ^ (n - n'))
    (hr_4 : n' = 4 → r ≤ 24)
    (hr_6 : n' = 6 → r ≤ 72 ∧ (s < 6 → r ≤ 36))
    (hr_8 : n' = 8 → r ≤ 48)
    (hr_10 : n' = 10 → r ≤ 120 ∧ (s < 10 → r ≤ 72))
    (hr_12 : n' = 12 → r ≤ 102) :
    (n = 4 → a ≤ 24) ∧
    (n = 6 → a ≤ 36) ∧
    (n = 8 → a ≤ 48) ∧
    (n = 10 → a ≤ 72) ∧
    (n = 12 → a ≤ 102) ∧
    (n = 14 → a ≤ 168) := by
  have hk_simple : k ^ 4 ≤ 2 ^ (n - n') := by
    have h4pos : 1 ≤ 4 ^ k4 := Nat.one_le_pow _ _ (by norm_num)
    exact le_trans (by simpa using Nat.mul_le_mul_left (k ^ 4) h4pos) hk_bd
  have hk_eq2 : n - n' = 2 → k ≤ 1 ∧ s = 1 := by
    intro h2
    have hs1 : s = 1 := by omega
    have hk4_1 : k4 = 1 := by omega
    rw [hk4_1, h2] at hk_bd
    have hk4_le1 : k ^ 4 ≤ 1 := by omega
    exact ⟨modD_le_of_pow_four_le (by simpa using hk4_le1), hs1⟩
  have ha4_le : a ^ 4 ≤ r ^ 4 * 2 ^ (n - n') := by
    rw [ha_eq, mul_pow]
    exact Nat.mul_le_mul_left _ hk_simple
  rcases hn'_even with ⟨hn'2, hn'e2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hn4; omega
  · intro hn6
    have hn'4 : n' = 4 := by omega
    have hr := hr_4 hn'4
    have ⟨hk1, _⟩ := hk_eq2 (by omega)
    have : a ≤ 24 * 1 := by rw [ha_eq]; exact Nat.mul_le_mul hr hk1
    omega
  · intro hn8
    have hcase : n' = 4 ∨ n' = 6 := by omega
    rcases hcase with h4 | h6
    · have hr4 : r ^ 4 ≤ 24 ^ 4 := Nat.pow_le_pow_left (hr_4 h4) 4
      rw [hn8, h4] at ha4_le
      have h1 : a ^ 4 ≤ 24 ^ 4 * 2 ^ (8 - 4) := ha4_le.trans (Nat.mul_le_mul_right _ hr4)
      exact modD_le_of_pow_four_le (h1.trans (by norm_num))
    · have ⟨hk1, hs1⟩ := hk_eq2 (by omega)
      have hr := (hr_6 h6).2 (by omega)
      have : a ≤ 36 * 1 := by rw [ha_eq]; exact Nat.mul_le_mul hr hk1
      omega
  · intro hn10
    have hcase : n' = 4 ∨ n' = 6 ∨ n' = 8 := by omega
    rcases hcase with h4 | h6 | h8
    · have hr4 : r ^ 4 ≤ 24 ^ 4 := Nat.pow_le_pow_left (hr_4 h4) 4
      rw [hn10, h4] at ha4_le
      have h1 : a ^ 4 ≤ 24 ^ 4 * 2 ^ (10 - 4) := ha4_le.trans (Nat.mul_le_mul_right _ hr4)
      exact modD_le_of_pow_four_le (h1.trans (by norm_num))
    · have hs6 : s < 6 := by omega
      have hr4 : r ^ 4 ≤ 36 ^ 4 := Nat.pow_le_pow_left ((hr_6 h6).2 hs6) 4
      rw [hn10, h6] at ha4_le
      have h1 : a ^ 4 ≤ 36 ^ 4 * 2 ^ (10 - 6) := ha4_le.trans (Nat.mul_le_mul_right _ hr4)
      exact modD_le_of_pow_four_le (h1.trans (by norm_num))
    · have ⟨hk1, _⟩ := hk_eq2 (by omega)
      have hr := hr_8 h8
      have : a ≤ 48 * 1 := by rw [ha_eq]; exact Nat.mul_le_mul hr hk1
      omega
  · intro hn12
    have hcase : n' = 4 ∨ n' = 6 ∨ n' = 8 ∨ n' = 10 := by omega
    rcases hcase with h4 | h6 | h8 | h10
    · have hr4 : r ^ 4 ≤ 24 ^ 4 := Nat.pow_le_pow_left (hr_4 h4) 4
      rw [hn12, h4] at ha4_le
      have h1 : a ^ 4 ≤ 24 ^ 4 * 2 ^ (12 - 4) := ha4_le.trans (Nat.mul_le_mul_right _ hr4)
      exact modD_le_of_pow_four_le (h1.trans (by norm_num))
    · have hs6 : s < 6 := by omega
      have hr4 : r ^ 4 ≤ 36 ^ 4 := Nat.pow_le_pow_left ((hr_6 h6).2 hs6) 4
      rw [hn12, h6] at ha4_le
      have h1 : a ^ 4 ≤ 36 ^ 4 * 2 ^ (12 - 6) := ha4_le.trans (Nat.mul_le_mul_right _ hr4)
      exact modD_le_of_pow_four_le (h1.trans (by norm_num))
    · have hr4 : r ^ 4 ≤ 48 ^ 4 := Nat.pow_le_pow_left (hr_8 h8) 4
      rw [hn12, h8] at ha4_le
      have h1 : a ^ 4 ≤ 48 ^ 4 * 2 ^ (12 - 8) := ha4_le.trans (Nat.mul_le_mul_right _ hr4)
      exact modD_le_of_pow_four_le (h1.trans (by norm_num))
    · have ⟨hk1, hs1⟩ := hk_eq2 (by omega)
      have hr := (hr_10 h10).2 (by omega)
      have : a ≤ 72 * 1 := by rw [ha_eq]; exact Nat.mul_le_mul hr hk1
      omega
  · intro hn14
    have hcase : n' = 4 ∨ n' = 6 ∨ n' = 8 ∨ n' = 10 ∨ n' = 12 := by omega
    rcases hcase with h4 | h6 | h8 | h10 | h12
    · have hr4 : r ^ 4 ≤ 24 ^ 4 := Nat.pow_le_pow_left (hr_4 h4) 4
      rw [hn14, h4] at ha4_le
      have h1 : a ^ 4 ≤ 24 ^ 4 * 2 ^ (14 - 4) := ha4_le.trans (Nat.mul_le_mul_right _ hr4)
      exact modD_le_of_pow_four_le (h1.trans (by norm_num))
    · have hs6 : s < 6 := by omega
      have hr4 : r ^ 4 ≤ 36 ^ 4 := Nat.pow_le_pow_left ((hr_6 h6).2 hs6) 4
      rw [hn14, h6] at ha4_le
      have h1 : a ^ 4 ≤ 36 ^ 4 * 2 ^ (14 - 6) := ha4_le.trans (Nat.mul_le_mul_right _ hr4)
      exact modD_le_of_pow_four_le (h1.trans (by norm_num))
    · have hr4 : r ^ 4 ≤ 48 ^ 4 := Nat.pow_le_pow_left (hr_8 h8) 4
      rw [hn14, h8] at ha4_le
      have h1 : a ^ 4 ≤ 48 ^ 4 * 2 ^ (14 - 8) := ha4_le.trans (Nat.mul_le_mul_right _ hr4)
      exact modD_le_of_pow_four_le (h1.trans (by norm_num))
    · have hs10 : s < 10 := by omega
      have hr4 : r ^ 4 ≤ 72 ^ 4 := Nat.pow_le_pow_left ((hr_10 h10).2 hs10) 4
      rw [hn14, h10] at ha4_le
      have h1 : a ^ 4 ≤ 72 ^ 4 * 2 ^ (14 - 10) := ha4_le.trans (Nat.mul_le_mul_right _ hr4)
      exact modD_le_of_pow_four_le (h1.trans (by norm_num))
    · have ⟨hk1, _⟩ := hk_eq2 (by omega)
      have hr := hr_12 h12
      have : a ≤ 102 * 1 := by rw [ha_eq]; exact Nat.mul_le_mul hr hk1
      omega

/-- Pure arithmetic lemma combining the contraction bounds for Case Ib/II. -/
lemma caseIb_arith {n n' s k4 a r k : ℕ}
    (hn_even : Even n) (hn'_even : Even n')
    (hn'_ge4 : 4 ≤ n') (hn'_lt : n' < n)
    (hs_pos : 1 ≤ s) (hs_le : s ≤ n') (hk4_le : k4 ≤ s)
    (hdiff : 2 * k4 + 4 * (s - k4) ≤ n - n')
    (ha_eq : a = r * k)
    (hk_bd : k ^ 4 * 4 ^ k4 ≤ 2 ^ (n - n'))
    (hr_16 : 16 ≤ n' → r ^ 4 < n' ^ 4 * 2 ^ n')
    (hr_4 : n' = 4 → r ≤ 24)
    (hr_6 : n' = 6 → r ≤ 72 ∧ (s < 6 → r ≤ 36))
    (hr_8 : n' = 8 → r ≤ 48)
    (hr_10 : n' = 10 → r ≤ 120 ∧ (s < 10 → r ≤ 72))
    (hr_12 : n' = 12 → r ≤ 102)
    (hr_14 : n' = 14 → r ≤ 336 ∧ (s < 14 → r ≤ 168)) :
    (16 ≤ n → a ^ 4 < n ^ 4 * 2 ^ n) ∧
    (n = 4 → a ≤ 24) ∧
    (n = 6 → a ≤ 36) ∧
    (n = 8 → a ≤ 48) ∧
    (n = 10 → a ≤ 72) ∧
    (n = 12 → a ≤ 102) ∧
    (n = 14 → a ≤ 168) :=
  ⟨caseIb_arith_ge16 hn_even hn'_even hn'_ge4 hn'_lt hs_le hk4_le hdiff ha_eq hk_bd
     hr_16 hr_4 hr_6 hr_8 hr_10 hr_12 hr_14,
   caseIb_arith_small hn'_even hn'_ge4 hn'_lt hs_pos hk4_le hdiff ha_eq hk_bd
     hr_4 hr_6 hr_8 hr_10 hr_12⟩

-- Section 8: Main theorem for 3-edge-connected cubic graphs

/-- Every 3-edge-connected cubic graph satisfies MainBound, given the internally 4-edge-connected
base cases hNbhd and hI4ec. -/
theorem threeEdgeConnected_mainBound
    (hNbhd : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.IsRegularOfDegree 3 → InternallyFourEC H → ∀ p : Fin m,
      (Nat.card (nbhdStab H p)) ^ 4 ≤ 2 ^ (m - 2) ∧ (m = 4 → Nat.card (nbhdStab H p) = 1))
    (hI4ec : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.IsRegularOfDegree 3 → InternallyFourEC H → MainBound H)
    (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3e : ThreeEdgeConnected G) :
    MainBound G := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hi4 : InternallyFourEC G
    · exact hI4ec n G hreg hi4
    · have hM_ne : (minCuts G).Nonempty := minCuts_nonempty_of_not_i4ec G h3e hi4
      by_cases hIa : (minCuts G).card = 2 ∧ (minCuts G).biUnion id = Finset.univ
      · exact caseIa_mainBound hNbhd G hreg h3e hIa.1 hIa.2
      · let G' := contractedGraph G
        have hreg' : G'.IsRegularOfDegree 3 := contractedGraph_isRegular G hreg h3e hIa
        have h3e' : ThreeEdgeConnected G' := contractedGraph_threeEdgeConnected G hreg h3e hM_ne hIa
        set M := minCuts G
        set M3 := M.filter (fun U => U.card = 3)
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
        have hk4_le : M3.card ≤ M.card := Finset.card_le_card (Finset.filter_subset _ _)
        have hdiff : 2 * M3.card + 4 * (M.card - M3.card) ≤ n - n' := by
          rw [← hsum_eq]
          have hsplit : ∑ U ∈ M, (U.card - 1) =
              ∑ U ∈ M3, (U.card - 1) + ∑ U ∈ M \ M3, (U.card - 1) := by
            rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _)]
          have h1 : 2 * M3.card ≤ ∑ U ∈ M3, (U.card - 1) := by
            calc 2 * M3.card = ∑ _U ∈ M3, 2 := by simp [mul_comm]
              _ ≤ ∑ U ∈ M3, (U.card - 1) := Finset.sum_le_sum fun U hU => by
                  have h3 : U.card = 3 := (mem_filter.mp hU).2; omega
          have h2 : 4 * (M \ M3).card ≤ ∑ U ∈ M \ M3, (U.card - 1) := by
            calc 4 * (M \ M3).card = ∑ _U ∈ M \ M3, 4 := by simp [mul_comm]
              _ ≤ ∑ U ∈ M \ M3, (U.card - 1) := Finset.sum_le_sum fun U hU => by
                  rcases mem_sdiff.mp hU with ⟨hUM, hU3⟩
                  have hnt := ((mem_minCuts G).mp hUM).1
                  have hodd := nonTriv3Cut_card_odd G hreg hnt
                  have hbd := nonTriv3Cut_card_bounds G hreg hnt
                  have hne3 : U.card ≠ 3 := fun h3 => hU3 (mem_filter.mpr ⟨hUM, h3⟩)
                  omega
          have hsdiff_card : (M \ M3).card = M.card - M3.card :=
            Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
          omega
        have hs_pos : 1 ≤ M.card := Finset.card_pos.mpr hM_ne
        have hs_le : M.card ≤ n' := by
          change M.card ≤ Fintype.card (BlockVert G)
          rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
          exact Nat.le_add_right _ _
        have hn'_lt : n' < n := by omega
        let e : BlockVert G ≃ Fin n' := Fintype.equivFin (BlockVert G)
        let H := transportGraph G' e
        let φ : G' ≃g H := transportIso G' e
        have hH_mb : MainBound H :=
          ih n' hn'_lt H (iso_isRegularOfDegree φ hreg') (iso_threeEdgeConnected φ h3e')
        have hG'_mb : MainBound G' := iso_mainBound φ hH_mb
        have ha_eq : Nat.card (G ≃g G) =
            Nat.card (contractHom G).range * Nat.card (contractHom G).ker :=
          modD_card_eq_range_mul_ker (contractHom G)
        have hk_bd : (Nat.card (contractHom G).ker) ^ 4 * 4 ^ M3.card ≤ 2 ^ (n - n') := by
          have h := contractHom_ker_bound hNbhd G hreg h3e hIa
          rw [Fintype.card_fin] at h
          exact h
        have hr_le_aut : Nat.card (contractHom G).range ≤ Nat.card (G' ≃g G') :=
          modD_card_subgroup_le (contractHom G).range
        let SM : Finset (BlockVert G) := Finset.univ.filter (fun w => w.isLeft = true)
        have hSM_card : SM.card = M.card := by
          refine Finset.card_bij (fun w hw => match w with
            | Sum.inl U => U.1
            | Sum.inr _ => False.elim (by simp [SM] at hw)) ?_ ?_ ?_
          · intro w hw
            cases w with
            | inl U => exact U.2
            | inr _ => simp [SM] at hw
          · intro w1 hw1 w2 hw2 heq
            cases w1 with
            | inr _ => simp [SM] at hw1
            | inl U1 =>
              cases w2 with
              | inr _ => simp [SM] at hw2
              | inl U2 => exact congrArg Sum.inl (Subtype.ext heq)
          · intro U hU
            exact ⟨Sum.inl ⟨U, hU⟩, by simp [SM], rfl⟩
        have hSM_ne : SM.Nonempty := Finset.card_pos.mp (by omega)
        have hr_le_stab : M.card < n' → Nat.card (contractHom G).range ≤ Nat.card (setStab G' SM) := by
          intro _
          exact modD_card_subgroup_le_of_le (contractHom_range_le_setStab G)
        have hSMc_ne : M.card < n' → SMᶜ.Nonempty := by
          intro hlt
          exact Finset.card_pos.mp (by rw [Finset.card_compl]; omega)
        rcases hG'_mb with ⟨h16', h4', h6', h8', h10', h12', h14'⟩
        have harith := caseIb_arith
          (show Even n by simpa [Fintype.card_fin] using cubic_card_even G hreg)
          (cubic_card_even G' hreg')
          h3e'.1 hn'_lt hs_pos hs_le hk4_le hdiff ha_eq hk_bd
          (fun h => (Nat.pow_le_pow_left hr_le_aut 4).trans_lt (h16' h))
          (fun h => hr_le_aut.trans (h4' h))
          (fun h => ⟨hr_le_aut.trans (h6' h).1, fun hlt =>
            (hr_le_stab (by omega)).trans ((h6' h).2 SM hSM_ne (hSMc_ne (by omega)))⟩)
          (fun h => hr_le_aut.trans (h8' h))
          (fun h => ⟨hr_le_aut.trans (h10' h).1, fun hlt =>
            (hr_le_stab (by omega)).trans ((h10' h).2 SM hSM_ne (hSMc_ne (by omega)))⟩)
          (fun h => hr_le_aut.trans (h12' h))
          (fun h => ⟨hr_le_aut.trans (h14' h).1, fun hlt =>
            (hr_le_stab (by omega)).trans ((h14' h).2 SM hSM_ne (hSMc_ne (by omega)))⟩)
        rcases harith with ⟨a16, a4, a6, a8, a10, a12, a14⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h; simp only [Fintype.card_fin] at h ⊢; exact a16 h
        · intro h; simp only [Fintype.card_fin] at h; exact a4 h
        · intro h
          simp only [Fintype.card_fin] at h
          have h36 := a6 h
          exact ⟨by omega, fun S _ _ => (modD_card_subgroup_le (setStab G S)).trans h36⟩
        · intro h; simp only [Fintype.card_fin] at h; exact a8 h
        · intro h
          simp only [Fintype.card_fin] at h
          have h72 := a10 h
          exact ⟨by omega, fun S _ _ => (modD_card_subgroup_le (setStab G S)).trans h72⟩
        · intro h; simp only [Fintype.card_fin] at h; exact a12 h
        · intro h
          simp only [Fintype.card_fin] at h
          have h168 := a14 h
          exact ⟨by omega, fun S _ _ => (modD_card_subgroup_le (setStab G S)).trans h168⟩

end ModuleD

end MO136929


theorem OMA.rootSolution_mo_136929 : type_of% @OMA.S_mo_136929.main := by
  intro n hn G hdec hreg h3c
  have h3e : MO136929.ThreeEdgeConnected G :=
    MO136929.threeConnected_imp_threeEdgeConnected G hreg h3c
  have hNbhd : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.IsRegularOfDegree 3 → MO136929.InternallyFourEC H → ∀ p : Fin m,
      (Nat.card (MO136929.nbhdStab H p)) ^ 4 ≤ 2 ^ (m - 2) ∧
        (m = 4 → Nat.card (MO136929.nbhdStab H p) = 1) := by
    intro m H _ hHreg hHi4 p
    simpa using MO136929.i4ec_nbhdStab_bound H hHreg hHi4
      (fun hk3 hk23 {v w} hvw K hK => MO136929.arcStab_bound H hHreg hHi4.1 hk3 hk23 hvw K hK) p
  have hI4ec : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.IsRegularOfDegree 3 → MO136929.InternallyFourEC H → MO136929.MainBound H := by
    intro m H _ hHreg hHi4
    exact MO136929.i4ec_mainBound H hHreg hHi4
      (fun hk3 hk23 {v w} hvw K hK => MO136929.arcStab_bound H hHreg hHi4.1 hk3 hk23 hvw K hK)
      (fun hg7 {v w} hvw K hK {k} hk hk1 => MO136929.arcStab_girth7_strict H hHreg hHi4.1 hg7 hvw K hK hk hk1)
  have hmb : MO136929.MainBound G :=
    MO136929.threeEdgeConnected_mainBound hNbhd hI4ec n G hreg h3e
  have h4 : (Nat.card (G ≃g G)) ^ 4 < n ^ 4 * 2 ^ n := by
    simpa using hmb.1 (by simpa using hn)
  exact MO136929.nat_fourth_pow_to_real (Nat.card (G ≃g G)) n h4

-- Step proof (proverF2r for @YevhenDiachenko0): a consequence of the copied root theorem.
theorem OMA.solution : OMA.R_mo_136929_R1.H2 :=
  by
  intro n hn G _ hreg h3c htrans
  refine ⟨⟨0, by omega⟩, ?_⟩
  have hroot := OMA.rootSolution_mo_136929 n hn G hreg h3c
  have horb : MulAction.orbit (G ≃g G) (⟨0, by omega⟩ : Fin n) = Set.univ :=
    Set.eq_univ_of_forall (fun y => htrans _ y)
  have hidx := MulAction.index_stabilizer (G ≃g G) (⟨0, by omega⟩ : Fin n)
  rw [horb, Set.ncard_univ] at hidx
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hidx
  have hcm := Subgroup.card_mul_index (MulAction.stabilizer (G ≃g G) (⟨0, by omega⟩ : Fin n))
  rw [hidx] at hcm
  have hcmR : (Nat.card (MulAction.stabilizer (G ≃g G) (⟨0, by omega⟩ : Fin n)) : ℝ) * (n : ℝ) =
      (Nat.card (G ≃g G) : ℝ) := by exact_mod_cast hcm
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  by_contra hcon
  push_neg at hcon
  have h1 := mul_le_mul_of_nonneg_left hcon hn0.le
  nlinarith
