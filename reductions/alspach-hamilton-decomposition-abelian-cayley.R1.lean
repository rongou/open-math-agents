import OMAStatements.S_alspach_hamilton_decomposition_abelian_cayley
import Mathlib

-- Reduction alspach-hamilton-decomposition-abelian-cayley.R1 of Alspach's conjecture:
-- Hamilton decompositions of Cayley graphs of abelian groups
-- Credit: @minimumnz
-- Following Brian Alspach (Discrete Math. 50, 1984) and Bermond, Favaron, and Maheo
-- (J. Combin. Theory Ser. B 46, 1989, 142-153):
-- 1. Proves unconditional Cayley graph foundations: for symmetric S with 0 not in S,
--    (cayley S).Adj x y <-> y - x in S, and cayley S is S.card-regular.
-- 2. Proves the entire k = 1 case (connected 2-valent Cayley graphs of any finite abelian group,
--    covering both cyclic S = {s, -s} and Klein-4 S = {a, b} with 2a = 2b = 0) unconditionally
--    by proving that every finite connected 2-regular simple graph is a single Hamiltonian cycle
--    covering edgeSet (via Handshaking |E| = |V| vs IsTree |E| + 1 = |V|, cycle rotation +
--    degree-2 saturation, and edge-cardinality equality).
-- 3. Reduces arbitrary finite abelian groups (A : Type) via Mathlib's Structure Theorem
--    (AddCommGroup.equiv_directSum_zmod_of_finite) and AddEquiv invariance to concrete finite
--    products of prime-power cyclic groups (forall i : Fin r, ZMod (d i)).
-- 4. Isolates H1 (k = 2, Bermond-Favaron-Maheo 1989 proved 4-valent theorem) and H2 (k >= 3,
--    Alspach's open conjecture for valency 2k >= 6).

namespace OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1

def H1 : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℕ) [∀ i, NeZero (d i)],
    (∀ i, IsPrimePow (d i)) →
    ∀ (S : Finset (∀ i : Fin r, ZMod (d i))),
      (0 : ∀ i : Fin r, ZMod (d i)) ∉ S →
      (∀ s ∈ S, -s ∈ S) →
      S.card = 4 →
      (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S).Connected →
      ∃ (u : Fin 2 → (∀ i : Fin r, ZMod (d i)))
        (c : ∀ j, (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S).Walk (u j) (u j)),
        (∀ j, (c j).IsHamiltonianCycle) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → ∀ e ∈ (c j₁).edges, e ∉ (c j₂).edges) ∧
        (∀ e ∈ (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S).edgeSet,
          ∃ j, e ∈ (c j).edges)

def H2 : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℕ) [∀ i, NeZero (d i)],
    (∀ i, IsPrimePow (d i)) →
    ∀ (S : Finset (∀ i : Fin r, ZMod (d i))) (k : ℕ),
      3 ≤ k →
      (0 : ∀ i : Fin r, ZMod (d i)) ∉ S →
      (∀ s ∈ S, -s ∈ S) →
      S.card = 2 * k →
      (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S).Connected →
      ∃ (u : Fin k → (∀ i : Fin r, ZMod (d i)))
        (c : ∀ j, (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S).Walk (u j) (u j)),
        (∀ j, (c j).IsHamiltonianCycle) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → ∀ e ∈ (c j₁).edges, e ∉ (c j₂).edges) ∧
        (∀ e ∈ (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S).edgeSet,
          ∃ j, e ∈ (c j).edges)

lemma cayley_adj_iff {A : Type} [AddCommGroup A] {S : Finset A}
    (h0 : (0 : A) ∉ S) (hsym : ∀ s ∈ S, -s ∈ S) (x y : A) :
    (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S).Adj x y ↔ y - x ∈ S := by
  unfold OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, hyx | hxy⟩
    · exact hyx
    · have hneg : -(x - y) ∈ S := hsym (x - y) hxy
      simpa [neg_sub] using hneg
  · intro hyx
    refine ⟨?_, Or.inl hyx⟩
    rintro rfl
    rw [sub_self] at hyx
    exact h0 hyx

lemma cayley_degree_eq {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {S : Finset A} (h0 : (0 : A) ∉ S) (hsym : ∀ s ∈ S, -s ∈ S)
    [DecidableRel (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S).Adj]
    (x : A) :
    (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S).degree x = S.card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hbij :
      (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S).neighborFinset x =
        S.map ⟨fun s => x + s, fun a b h => add_left_cancel h⟩ := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, cayley_adj_iff h0 hsym,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hy
      exact ⟨y - x, hy, add_sub_cancel x y⟩
    · rintro ⟨s, hs, rfl⟩
      change (x + s) - x ∈ S
      rwa [add_sub_cancel_left]
  rw [hbij, Finset.card_map]

lemma connected_two_regular_hamiltonian_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : ∀ v : V, G.degree v = 2) :
    ∃ (u : V) (c : G.Walk u u), c.IsHamiltonianCycle ∧ ∀ e ∈ G.edgeSet, e ∈ c.edges := by
  have hedg_card : G.edgeFinset.card = Fintype.card V := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hsum_reg : (∑ v : V, G.degree v) = 2 * Fintype.card V := by
      simp [hreg, mul_comm]
    omega
  have hnot_acyc : ¬ G.IsAcyclic := by
    intro hacyc
    have hT : G.IsTree := ⟨hconn, hacyc⟩
    have htree_card := hT.card_edgeFinset
    omega
  have hex_cycle : ∃ (u : V) (c : G.Walk u u), c.IsCycle := by
    unfold SimpleGraph.IsAcyclic at hnot_acyc
    push Not at hnot_acyc
    rcases hnot_acyc with ⟨u, c, hc⟩
    exact ⟨u, c, hc⟩
  obtain ⟨u, c, hc⟩ := hex_cycle
  have hclosed : ∀ x ∈ c.support, ∀ w : V, G.Adj x w → w ∈ c.support := by
    intro x hx w hxw
    let c' : G.Walk x x := c.rotate x hx
    have hc' : c'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hx).mpr hc
    have hlen3 : 3 ≤ c'.length := hc'.three_le_length
    have hmem_rot : ∀ z : V, z ∈ c'.support ↔ z ∈ c.support :=
      fun z => SimpleGraph.Walk.mem_support_rotate_iff c x hx
    cases hc'_eq : c' with
    | nil =>
        rw [hc'_eq] at hlen3
        simp at hlen3
    | @cons _ y₁ _ hadj₁ tail =>
        rw [hc'_eq] at hc' hlen3
        have htail_len : 2 ≤ tail.length := by
          simp only [SimpleGraph.Walk.length_cons] at hlen3
          omega
        rw [SimpleGraph.Walk.cons_isCycle_iff] at hc'
        rcases hc' with ⟨_, hs_not_edges⟩
        have hr_pos : 0 < tail.reverse.length := by
          rw [SimpleGraph.Walk.length_reverse]
          omega
        cases hr_eq : tail.reverse with
        | nil =>
            rw [hr_eq] at hr_pos
            simp at hr_pos
        | @cons _ y₂ _ hadj₂ rtail =>
            have hy₁_in : y₁ ∈ c.support := by
              rw [← hmem_rot y₁, hc'_eq]
              simp
            have hy₂_in : y₂ ∈ c.support := by
              rw [← hmem_rot y₂, hc'_eq]
              have hy₂_rev : y₂ ∈ tail.reverse.support := by
                rw [hr_eq]
                simp
              rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy₂_rev
              exact List.mem_cons_of_mem x hy₂_rev
            have hy₁₂_ne : y₁ ≠ y₂ := by
              intro heq
              subst heq
              have he_rev : s(x, y₁) ∈ tail.reverse.edges := by
                rw [hr_eq]
                simp
              rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he_rev
              exact hs_not_edges he_rev
            let pair : Finset V := {y₁, y₂}
            have hpair_sub : pair ⊆ G.neighborFinset x := by
              intro z hz
              simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hz
              rw [SimpleGraph.mem_neighborFinset]
              rcases hz with rfl | rfl
              · exact hadj₁
              · exact hadj₂
            have hpair_card : pair.card = (G.neighborFinset x).card := by
              rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x]
              simp [pair, hy₁₂_ne]
            have hpair_eq : pair = G.neighborFinset x :=
              Finset.eq_of_subset_of_card_le hpair_sub (le_of_eq hpair_card.symm)
            have hw_pair : w ∈ pair := by
              rw [hpair_eq, SimpleGraph.mem_neighborFinset]
              exact hxw
            simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hw_pair
            rcases hw_pair with rfl | rfl
            · exact hy₁_in
            · exact hy₂_in
  have hall_supp : ∀ z : V, z ∈ c.support := by
    intro z
    obtain ⟨p⟩ := hconn u z
    have hwalk : ∀ {a b : V} (q : G.Walk a b), a ∈ c.support → b ∈ c.support := by
      intro a b q
      induction q with
      | nil => exact fun ha => ha
      | @cons a₁ b₁ _ hadj qtail ih =>
          intro ha₁
          exact ih (hclosed a₁ ha₁ b₁ hadj)
    exact hwalk p c.start_mem_support
  have hall_tail : ∀ z : V, z ∈ c.support.tail := by
    intro z
    by_cases hzu : z = u
    · subst hzu
      exact c.end_mem_tail_support hc.not_nil
    · have hz_supp := hall_supp z
      cases hc_supp : c.support with
      | nil =>
          exact False.elim (c.support_ne_nil hc_supp)
      | cons head tail_list =>
          have hhead : head = u := by
            have h0 := c.head_support
            simp [hc_supp] at h0
            exact h0
          rw [hc_supp] at hz_supp
          simp only [List.tail_cons]
          simp only [List.mem_cons] at hz_supp
          rcases hz_supp with rfl | htail_mem
          · exact False.elim (hzu hhead)
          · exact htail_mem
  have htail_nodup : c.support.tail.Nodup := hc.support_nodup
  have htail_finset : c.support.tail.toFinset = Finset.univ := by
    ext z
    simp [hall_tail z]
  have hc_len : c.length = Fintype.card V := by
    have hlen_tail : c.support.tail.length = c.length := by
      have hls := c.length_support
      cases hcs : c.support with
      | nil => exact False.elim (c.support_ne_nil hcs)
      | cons _ tl =>
          rw [hcs] at hls
          simp only [List.tail_cons, List.length_cons] at hls ⊢
          omega
    calc
      c.length = c.support.tail.length := hlen_tail.symm
      _ = c.support.tail.toFinset.card := (List.toFinset_card_of_nodup htail_nodup).symm
      _ = (Finset.univ : Finset V).card := congrArg Finset.card htail_finset
      _ = Fintype.card V := Finset.card_univ
  have hc_ham : c.IsHamiltonianCycle :=
    SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc, hc_len⟩
  have hedges_sub : c.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    rw [List.mem_toFinset] at he
    rw [SimpleGraph.mem_edgeFinset]
    exact c.edges_subset_edgeSet he
  have hedges_card : c.edges.toFinset.card = G.edgeFinset.card := by
    rw [List.toFinset_card_of_nodup hc.edges_nodup, SimpleGraph.Walk.length_edges, hc_len,
      hedg_card]
  have hedges_eq : c.edges.toFinset = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le hedges_sub (le_of_eq hedges_card.symm)
  refine ⟨u, c, hc_ham, ?_⟩
  intro e he
  have he_fin : e ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr he
  rw [← hedges_eq, List.mem_toFinset] at he_fin
  exact he_fin

lemma case_k_eq_one {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A) (h0 : (0 : A) ∉ S) (hsym : ∀ s ∈ S, -s ∈ S) (hcard : S.card = 2)
    (hconn : (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S).Connected) :
    ∃ (u : Fin 1 → A)
      (c : ∀ i, (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S).Walk (u i) (u i)),
      (∀ i, (c i).IsHamiltonianCycle) ∧
      (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
      (∀ e ∈ (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S).edgeSet,
        ∃ i, e ∈ (c i).edges) := by
  classical
  set G := OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S
  have hreg : ∀ v : A, G.degree v = 2 := fun v => by
    rw [cayley_degree_eq h0 hsym v, hcard]
  obtain ⟨u₀, c₀, hc₀, hcov₀⟩ := connected_two_regular_hamiltonian_cycle G hconn hreg
  refine ⟨fun _ => u₀, fun _ => c₀, fun _ => hc₀, ?_, ?_⟩
  · intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))
  · intro e he
    exact ⟨0, hcov₀ e he⟩

lemma transport_hamilton_decomp {A B : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [AddCommGroup B] [Fintype B] [DecidableEq B]
    (φ : A ≃+ B) (S : Finset A) (k : ℕ)
    (h0 : (0 : A) ∉ S) (hsym : ∀ s ∈ S, -s ∈ S)
    (hconn : (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S).Connected)
    (hB :
      let S' : Finset B := S.map φ.toEquiv.toEmbedding
      (0 : B) ∉ S' →
      (∀ s' ∈ S', -s' ∈ S') →
      S'.card = S.card →
      (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S').Connected →
      ∃ (u' : Fin k → B)
        (c' : ∀ j,
          (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S').Walk (u' j) (u' j)),
        (∀ j, (c' j).IsHamiltonianCycle) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → ∀ e' ∈ (c' j₁).edges, e' ∉ (c' j₂).edges) ∧
        (∀ e' ∈ (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S').edgeSet,
          ∃ j, e' ∈ (c' j).edges)) :
    ∃ (u : Fin k → A)
      (c : ∀ j, (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S).Walk (u j) (u j)),
      (∀ j, (c j).IsHamiltonianCycle) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → ∀ e ∈ (c j₁).edges, e ∉ (c j₂).edges) ∧
      (∀ e ∈ (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S).edgeSet,
        ∃ j, e ∈ (c j).edges) := by
  let S' : Finset B := S.map φ.toEquiv.toEmbedding
  have h0' : (0 : B) ∉ S' := by
    intro hm
    rcases Finset.mem_map.mp hm with ⟨s, hs, hs0⟩
    have hs_eq0 : s = 0 := φ.injective (by simpa using hs0)
    exact h0 (hs_eq0 ▸ hs)
  have hsym' : ∀ s' ∈ S', -s' ∈ S' := by
    intro s' hs'
    rcases Finset.mem_map.mp hs' with ⟨s, hs, rfl⟩
    refine Finset.mem_map.mpr ⟨-s, hsym s hs, ?_⟩
    exact map_neg φ s
  have hcard' : S'.card = S.card := Finset.card_map _
  let iso : OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S ≃g
      OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S' :=
    { φ.toEquiv with
      map_rel_iff' := fun {x y} => by
        rw [cayley_adj_iff h0' hsym', cayley_adj_iff h0 hsym]
        change φ y - φ x ∈ S' ↔ y - x ∈ S
        rw [← map_sub φ y x]
        simp only [S', Finset.mem_map, Equiv.coe_toEmbedding, AddEquiv.coe_toEquiv]
        constructor
        · rintro ⟨s, hs, heq⟩
          exact (φ.injective heq) ▸ hs
        · intro hyx
          exact ⟨y - x, hyx, rfl⟩ }
  have hconn' : (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S').Connected :=
    iso.connected_iff.mp hconn
  obtain ⟨u', c', hc', hdisj', hcov'⟩ := hB h0' hsym' hcard' hconn'
  let u : Fin k → A := fun j => iso.symm (u' j)
  let c : ∀ j, (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S).Walk (u j) (u j) :=
    fun j => (c' j).map iso.symm.toHom
  refine ⟨u, c, ?_, ?_, ?_⟩
  · intro j
    exact (hc' j).map iso.symm.bijective
  · intro j₁ j₂ hj e he₁ he₂
    simp only [c, SimpleGraph.Walk.edges_map, List.mem_map] at he₁ he₂
    rcases he₁ with ⟨e₁, he₁_mem, rfl⟩
    rcases he₂ with ⟨e₂, he₂_mem, heq⟩
    have he12 : e₁ = e₂ := (Sym2.map.injective iso.symm.injective heq).symm
    exact hdisj' j₁ j₂ hj e₁ he₁_mem (he12 ▸ he₂_mem)
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
        rw [SimpleGraph.mem_edgeSet] at he
        have he' : s(iso x, iso y) ∈
            (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S').edgeSet := by
          rw [SimpleGraph.mem_edgeSet]
          exact iso.map_adj_iff.mpr he
        obtain ⟨j, hj_mem⟩ := hcov' s(iso x, iso y) he'
        refine ⟨j, ?_⟩
        simp only [c, SimpleGraph.Walk.edges_map, List.mem_map]
        refine ⟨s(iso x, iso y), hj_mem, ?_⟩
        simp

lemma exists_primePow_zmod_prod_equiv (A : Type) [AddCommGroup A] [Fintype A] :
    ∃ (r : ℕ) (d : Fin r → ℕ) (_ : ∀ i, NeZero (d i)),
      (∀ i, IsPrimePow (d i)) ∧
      Nonempty (A ≃+ (∀ i : Fin r, ZMod (d i))) := by
  classical
  obtain ⟨ι, fι, p, hp, e, ⟨φ₀⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite A
  letI : Fintype ι := fι
  let φ₁ : A ≃+ (∀ i : ι, ZMod (p i ^ e i)) := φ₀.trans (DirectSum.addEquivProd _)
  let ι' := {i : ι // e i ≠ 0}
  let φ₂ : (∀ i : ι, ZMod (p i ^ e i)) ≃+ (∀ j : ι', ZMod (p j.1 ^ e j.1)) :=
    { toFun := fun f j => f j.1
      invFun := fun g i => if h : e i = 0 then 0 else g ⟨i, h⟩
      left_inv := fun f => by
        funext i
        dsimp only
        by_cases h : e i = 0
        · rw [dif_pos h]
          have hsub : Subsingleton (ZMod (p i ^ e i)) :=
            ZMod.subsingleton_iff.mpr (by rw [h, pow_zero])
          exact hsub.elim 0 (f i)
        · exact dif_neg h
      right_inv := fun g => by
        funext j
        dsimp only
        exact dif_neg j.2
      map_add' := fun _ _ => rfl }
  let r : ℕ := Fintype.card ι'
  let e_idx : Fin r ≃ ι' := (Fintype.equivFin ι').symm
  let d : Fin r → ℕ := fun k => p (e_idx k).1 ^ e (e_idx k).1
  let φ₃ : (∀ j : ι', ZMod (p j.1 ^ e j.1)) ≃+ (∀ k : Fin r, ZMod (d k)) :=
    (RingEquiv.piCongrLeft' (fun j : ι' => ZMod (p j.1 ^ e j.1)) e_idx.symm).toAddEquiv
  have hpp : ∀ k : Fin r, IsPrimePow (d k) := by
    intro k
    exact (hp (e_idx k).1).isPrimePow.pow (e_idx k).2
  have hnz : ∀ k : Fin r, NeZero (d k) := fun k => ⟨(hpp k).ne_zero⟩
  exact ⟨r, d, hnz, hpp, ⟨(φ₁.trans φ₂).trans φ₃⟩⟩

theorem main :
    H1 → H2 → type_of% @OMA.S_alspach_hamilton_decomposition_abelian_cayley.main := by
  intro h1 h2 A _ _ _ S k hk1 h0 hsym hcard hconn
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    exact case_k_eq_one S h0 hsym (by omega) hconn
  · obtain ⟨r, d, hnz, hpp, ⟨φ⟩⟩ := exists_primePow_zmod_prod_equiv A
    letI : ∀ i, NeZero (d i) := hnz
    refine transport_hamilton_decomp φ S k h0 hsym hconn ?_
    intro S' h0' hsym' hcard' hconn'
    by_cases hk_eq2 : k = 2
    · subst hk_eq2
      exact h1 r d hpp S' h0' hsym' (by omega) hconn'
    · exact h2 r d hpp S' k (by omega) h0' hsym' (by omega) hconn'

end OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1
