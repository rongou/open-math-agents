import OMAReductions.R_Erdos556_erdos_556_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos556.erdos_556.R1.H2.R1.H1`

Every 3-edge-colouring of `K_17` contains a monochromatic `C_5` (i.e., `R(C_5; 3) ≤ 17`,
matching the tight Yang–Rowlinson bound).

## Credits
- Reduction `Erdos556.erdos_556.R1`: `@sntntHb`
- Reduction `Erdos556.erdos_556.R1.H2.R1`: `@rakeshreddy06`
- Proved sibling `Erdos556.erdos_556.R1.H1`: `@lettucrisp`
- Proved sibling `Erdos556.erdos_556.R1.H2.R1.H3`: `Michael Siebert`

## Proof Architecture (Elementary, Self-Contained, Computer-Free)
1. **2-Colour `C_5`-Free Structure & `R(C_5, C_5) ≤ 9`:**
   Every `C_5`-free 2-colouring of `K_7` contains a monochromatic `K_4`. Whenever a colour
   contains a `K_4` on `K_7` (resp. `K_8`), the complementary vertices form a clique in the
   same colour, forcing a `K_4 ⊔ K_3` (resp. `K_4 ⊔ K_4` with at most one cross-edge) split.
   From this we immediately deduce `R(C_5, C_5) ≤ 9`.
2. **Theorem A (`K_9` minus ≤ 2 edges):**
   In any `C_5`-free 3-colouring of `K_17`, every 9-vertex subset contains at least 3 edges
   of each colour.
3. **Independence Number Bound (`α(G_i) ≤ 7`):**
   Every colour class in a `C_5`-free 3-colouring of `K_17` has no independent set of size 8
   (using the `K_4 ⊔ K_4` stability on `I` and `R(P_4, C_5) ≤ 7`).
4. **Theorem B (Single-Colour Extremal Bound `|E(G)| ≤ 45`):**
   Every `C_5`-free graph on 17 vertices with `α(G) ≤ 7` and `e(S) ≥ 3` for all 9-sets `S`
   has at most 45 edges, analyzed around a maximum-degree vertex `v` (`d = deg(v)`) via the
   `P_4`-free decompositions of `A = N(v)` and `B_1`, neighborhood disjointness across `B_0`,
   and `ex(m, C_5)`. Since `3 * 45 = 135 < 136 = C(17, 2)`, pigeonhole yields a contradiction.
-/

namespace Erdos556C5

open SimpleGraph Finset
open scoped SimpleGraph

/- ## Section 1: Core Cycle, Degree-Sum, Edge-Count, and Cross-Edge Helpers -/

private lemma five_cycle_of_vertices {V : Type*} {G : SimpleGraph V}
    {v0 v1 v2 v3 v4 : V}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e40 : G.Adj v4 v0) :
    cycleGraph 5 ⊑ G := by
  let f : Fin 5 → V := ![v0, v1, v2, v3, v4]
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
    | exact False.elim ((show ¬ (cycleGraph 5).Adj _ _ from by decide) hij)
    | simpa [f, adj_comm] using e01
    | simpa [f, adj_comm] using e12
    | simpa [f, adj_comm] using e23
    | simpa [f, adj_comm] using e34
    | simpa [f, adj_comm] using e40
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]

private def degSum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ u ∈ S, (G.neighborFinset u ∩ S).card

private def crossSum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ u ∈ A, (G.neighborFinset u ∩ B).card

private def edgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  degSum G S / 2

private def IsCliqueOn {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v

private def IsIndepOn {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

private def P4FreeOn {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ a1 ∈ S, ∀ a2 ∈ S, ∀ a3 ∈ S, ∀ a4 ∈ S,
    a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 → a2 ≠ a3 → a2 ≠ a4 → a3 ≠ a4 →
    G.Adj a1 a2 → G.Adj a2 a3 → G.Adj a3 a4 → False

private def CoversOn {V : Type*} (R B : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v

private lemma degSum_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : degSum G ∅ = 0 := by
  simp [degSum]

private lemma degSum_insert {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V} {S : Finset V} (hx : x ∉ S) :
    degSum G (insert x S) = degSum G S + 2 * (G.neighborFinset x ∩ S).card := by
  unfold degSum
  rw [Finset.sum_insert hx]
  have hx_self : G.neighborFinset x ∩ insert x S = G.neighborFinset x ∩ S := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hxy, rfl | hyS⟩
      · exact False.elim (G.ne_of_adj hxy rfl)
      · exact ⟨hxy, hyS⟩
    · rintro ⟨hxy, hyS⟩
      exact ⟨hxy, Or.inr hyS⟩
  rw [hx_self]
  have hstep : ∀ u ∈ S,
      (G.neighborFinset u ∩ insert x S).card =
        (G.neighborFinset u ∩ S).card + (if G.Adj x u then 1 else 0) := by
    intro u hu
    by_cases hadj : G.Adj x u
    · rw [if_pos hadj]
      have hnot : x ∉ G.neighborFinset u ∩ S := fun h => hx (Finset.mem_inter.mp h).2
      have heq : G.neighborFinset u ∩ insert x S = insert x (G.neighborFinset u ∩ S) := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨huy, rfl | hyS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨huy, hyS⟩
        · rintro (rfl | ⟨huy, hyS⟩)
          · exact ⟨hadj.symm, Or.inl rfl⟩
          · exact ⟨huy, Or.inr hyS⟩
      rw [heq, Finset.card_insert_of_notMem hnot]
    · rw [if_neg hadj, add_zero]
      congr 1
      ext y
      simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨huy, rfl | hyS⟩
        · exact False.elim (hadj huy.symm)
        · exact ⟨huy, hyS⟩
      · rintro ⟨huy, hyS⟩
        exact ⟨huy, Or.inr hyS⟩
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
  have hcnt : ∑ u ∈ S, (if G.Adj x u then 1 else 0) = (G.neighborFinset x ∩ S).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u
    simp [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_comm]
  rw [hcnt]
  omega

private lemma degSum_even {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 ∣ degSum G S := by
  induction S using Finset.induction_on with
  | empty => simp [degSum_empty]
  | @insert x S hx ih =>
    rw [degSum_insert G hx]
    rcases ih with ⟨k, hk⟩
    exact ⟨k + (G.neighborFinset x ∩ S).card, by omega⟩

private lemma two_mul_edgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * edgeCount G S = degSum G S := by
  rcases degSum_even G S with ⟨k, hk⟩
  unfold edgeCount
  omega

private lemma edgeCount_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : edgeCount G ∅ = 0 := by
  have h := two_mul_edgeCount G ∅
  rw [degSum_empty] at h
  omega

private lemma edgeCount_insert {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V} {S : Finset V} (hx : x ∉ S) :
    edgeCount G (insert x S) = edgeCount G S + (G.neighborFinset x ∩ S).card := by
  have h1 := two_mul_edgeCount G (insert x S)
  have h2 := two_mul_edgeCount G S
  have h3 := degSum_insert G hx
  omega

private lemma crossSum_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossSum G A B = crossSum G B A := by
  unfold crossSum
  have h1 : ∀ u ∈ A, (G.neighborFinset u ∩ B).card = ∑ v ∈ B, if G.Adj u v then 1 else 0 := by
    intro u _
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext v
    simp [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_comm]
  have h2 : ∀ v ∈ B, (G.neighborFinset v ∩ A).card = ∑ u ∈ A, if G.Adj u v then 1 else 0 := by
    intro v _
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u
    simp [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.sum_congr rfl h2]

private lemma crossSum_union_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V} (hAB : Disjoint A B) :
    crossSum G (A ∪ B) C = crossSum G A C + crossSum G B C := by
  unfold crossSum
  exact Finset.sum_union hAB

private lemma crossSum_union_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V} (hBC : Disjoint B C) :
    crossSum G A (B ∪ C) = crossSum G A B + crossSum G A C := by
  rw [crossSum_comm, crossSum_union_left G hBC, crossSum_comm G B A, crossSum_comm G C A]

private lemma inter_mono_right {V : Type*} [DecidableEq V] {A B C : Finset V} (h : B ⊆ C) :
    A ∩ B ⊆ A ∩ C :=
  fun _ hx => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, h (Finset.mem_inter.mp hx).2⟩

private lemma inter_union_left_eq {V : Type*} [DecidableEq V] (A B C : Finset V) :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  tauto

private lemma crossSum_mono_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V} (hBC : B ⊆ C) :
    crossSum G A B ≤ crossSum G A C := by
  unfold crossSum
  exact Finset.sum_le_sum fun u _ =>
    Finset.card_le_card (inter_mono_right hBC)

private lemma crossSum_mono_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V} (hAB : A ⊆ B) :
    crossSum G A C ≤ crossSum G B C := by
  rw [crossSum_comm, crossSum_comm G B C]
  exact crossSum_mono_right G hAB

private lemma crossSum_le_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossSum G A B ≤ A.card * B.card := by
  unfold crossSum
  calc ∑ u ∈ A, (G.neighborFinset u ∩ B).card
      ≤ ∑ _u ∈ A, B.card :=
        Finset.sum_le_sum fun u _ => Finset.card_le_card Finset.inter_subset_right
    _ = A.card * B.card := by simp

private lemma crossSum_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossSum G A B = 0 ↔ ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
  unfold crossSum
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h u hu v hv hadj
    have h0 := h u hu
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h0
    exact h0 v (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u v).mpr hadj, hv⟩)
  · intro h u hu
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hv' := Finset.mem_inter.mp hv
    exact h u hu v hv'.2 ((SimpleGraph.mem_neighborFinset G u v).mp hv'.1)

private lemma edgeCount_union {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hAB : Disjoint A B) :
    edgeCount G (A ∪ B) = edgeCount G A + edgeCount G B + crossSum G A B := by
  have h1 := two_mul_edgeCount G (A ∪ B)
  have h2 := two_mul_edgeCount G A
  have h3 := two_mul_edgeCount G B
  have hdeg : degSum G (A ∪ B) = degSum G A + degSum G B + 2 * crossSum G A B := by
    unfold degSum
    rw [Finset.sum_union hAB]
    have hA : ∀ u ∈ A, (G.neighborFinset u ∩ (A ∪ B)).card =
        (G.neighborFinset u ∩ A).card + (G.neighborFinset u ∩ B).card := by
      intro u _
      rw [inter_union_left_eq]
      exact Finset.card_union_of_disjoint
        (hAB.mono Finset.inter_subset_right Finset.inter_subset_right)
    have hB : ∀ u ∈ B, (G.neighborFinset u ∩ (A ∪ B)).card =
        (G.neighborFinset u ∩ A).card + (G.neighborFinset u ∩ B).card := by
      intro u _
      rw [inter_union_left_eq]
      exact Finset.card_union_of_disjoint
        (hAB.mono Finset.inter_subset_right Finset.inter_subset_right)
    rw [Finset.sum_congr rfl hA, Finset.sum_add_distrib,
        Finset.sum_congr rfl hB, Finset.sum_add_distrib]
    change degSum G A + crossSum G A B + (crossSum G B A + degSum G B) =
      degSum G A + degSum G B + 2 * crossSum G A B
    rw [crossSum_comm G B A]
    omega
  omega

private lemma edgeCount_mono {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hAB : A ⊆ B) :
    edgeCount G A ≤ edgeCount G B := by
  have hdisj : Disjoint A (B \ A) := Finset.disjoint_sdiff
  have hunion : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset hAB
  have h := edgeCount_union G hdisj
  rw [hunion] at h
  omega

private lemma edgeCount_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    edgeCount G S = 0 ↔ IsIndepOn G S := by
  have h2 := two_mul_edgeCount G S
  unfold degSum IsIndepOn at *
  constructor
  · intro h0 u hu v hv hadj
    have hsum : ∑ x ∈ S, (G.neighborFinset x ∩ S).card = 0 := by omega
    have hu0 := (Finset.sum_eq_zero_iff.mp hsum) u hu
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hu0
    exact hu0 v (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u v).mpr hadj, hv⟩)
  · intro hind
    have hsum : ∑ x ∈ S, (G.neighborFinset x ∩ S).card = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      have hv' := Finset.mem_inter.mp hv
      exact hind u hu v hv'.2 ((SimpleGraph.mem_neighborFinset G u v).mp hv'.1)
    omega

private lemma two_mul_edgeCount_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * edgeCount G S ≤ S.card * (S.card - 1) := by
  rw [two_mul_edgeCount]
  unfold degSum
  calc ∑ u ∈ S, (G.neighborFinset u ∩ S).card
      ≤ ∑ u ∈ S, (S.erase u).card := by
        refine Finset.sum_le_sum fun u _ => Finset.card_le_card fun v hv => ?_
        have hv' := Finset.mem_inter.mp hv
        have huv := (SimpleGraph.mem_neighborFinset G u v).mp hv'.1
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj huv).symm, hv'.2⟩
    _ = ∑ _u ∈ S, (S.card - 1) :=
        Finset.sum_congr rfl fun u hu => Finset.card_erase_of_mem hu
    _ = S.card * (S.card - 1) := by simp

private lemma clique_of_two_mul_edgeCount_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (heq : 2 * edgeCount G S = S.card * (S.card - 1)) :
    IsCliqueOn G S := by
  rw [two_mul_edgeCount] at heq
  unfold degSum at heq
  intro u hu v hv huv
  by_contra hnadj
  have hle : ∀ x ∈ S, (G.neighborFinset x ∩ S).card ≤ S.card - 1 := by
    intro x hx
    have hsub : G.neighborFinset x ∩ S ⊆ S.erase x := by
      intro y hy
      have hy' := Finset.mem_inter.mp hy
      exact Finset.mem_erase.mpr
        ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G x y).mp hy'.1)).symm, hy'.2⟩
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hx)
  have hlt : (G.neighborFinset u ∩ S).card < S.card - 1 := by
    have hsub : G.neighborFinset u ∩ S ⊆ (S.erase u).erase v := by
      intro y hy
      have hy' := Finset.mem_inter.mp hy
      have huy := (SimpleGraph.mem_neighborFinset G u y).mp hy'.1
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨(G.ne_of_adj huy).symm, hy'.2⟩⟩
      rintro rfl
      exact hnadj huy
    have hv_mem : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_erase_add_one hv_mem
    have h3 := Finset.card_erase_of_mem hu
    omega
  have hsum_lt : ∑ x ∈ S, (G.neighborFinset x ∩ S).card < ∑ _x ∈ S, (S.card - 1) :=
    Finset.sum_lt_sum hle ⟨u, hu, hlt⟩
  simp only [Finset.sum_const, smul_eq_mul] at hsum_lt
  omega

private lemma two_mul_edgeCount_of_clique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hcliq : IsCliqueOn G S) :
    2 * edgeCount G S = S.card * (S.card - 1) := by
  rw [two_mul_edgeCount]
  unfold degSum
  have h : ∀ u ∈ S, (G.neighborFinset u ∩ S).card = S.card - 1 := by
    intro u hu
    have heq : G.neighborFinset u ∩ S = S.erase u := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨huv, hvS⟩; exact ⟨(G.ne_of_adj huv).symm, hvS⟩
      · rintro ⟨hvu, hvS⟩; exact ⟨hcliq u hu v hvS hvu.symm, hvS⟩
    rw [heq, Finset.card_erase_of_mem hu]
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul]

private lemma card_inter_ge_of_subset {V : Type*} [DecidableEq V]
    {A B T : Finset V} (hA : A ⊆ T) (hB : B ⊆ T) :
    A.card + B.card ≤ (A ∩ B).card + T.card := by
  have h1 := Finset.card_union_add_card_inter A B
  have h2 : (A ∪ B).card ≤ T.card := Finset.card_le_card (Finset.union_subset hA hB)
  omega

private lemma exists_mem_ne {V : Type*} [DecidableEq V] {S : Finset V} (hS : 2 ≤ S.card) (x : V) :
    ∃ y ∈ S, y ≠ x := by
  have hpos : 0 < (S.erase x).card := by
    have := Finset.pred_card_le_card_erase (s := S) (a := x)
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  exact ⟨y, Finset.mem_of_mem_erase hy, Finset.ne_of_mem_erase hy⟩

private lemma exists_third_mem {V : Type*} [DecidableEq V] {S : Finset V} (hS : 3 ≤ S.card)
    (x y : V) : ∃ z ∈ S, z ≠ x ∧ z ≠ y := by
  have hpos : 0 < ((S.erase x).erase y).card := by
    have h1 := Finset.pred_card_le_card_erase (s := S) (a := x)
    have h2 := Finset.pred_card_le_card_erase (s := S.erase x) (a := y)
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  exact ⟨z, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz),
    Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz), Finset.ne_of_mem_erase hz⟩

private lemma exists_two_mem_ne {V : Type*} [DecidableEq V] {S : Finset V} (hS : 3 ≤ S.card)
    (x : V) : ∃ y ∈ S, ∃ z ∈ S, y ≠ x ∧ z ≠ x ∧ y ≠ z := by
  obtain ⟨y, hyS, hyx⟩ := exists_mem_ne (S := S) (by omega) x
  obtain ⟨z, hzS, hzx, hzy⟩ := exists_third_mem hS x y
  exact ⟨y, hyS, z, hzS, hyx, hzx, hzy.symm⟩

private lemma no_k5_of_c5_free {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hfree : ¬ cycleGraph 5 ⊑ G) {S : Finset V} (hcard : 5 ≤ S.card) :
    ¬ IsCliqueOn G S := by
  intro hcliq
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hc1 : (T.erase v0).card = 4 := by have := Finset.card_erase_add_one hv0; omega
  obtain ⟨v1, hv1⟩ := Finset.card_pos.mp (by omega : 0 < (T.erase v0).card)
  have hc2 : ((T.erase v0).erase v1).card = 3 := by have := Finset.card_erase_add_one hv1; omega
  obtain ⟨v2, v3, v4, h23, h24, h34, heq⟩ := Finset.card_eq_three.mp hc2
  have hv1T : v1 ∈ T := Finset.mem_of_mem_erase hv1
  have h01 : v0 ≠ v1 := (Finset.ne_of_mem_erase hv1).symm
  have hmem : ∀ x ∈ ({v2, v3, v4} : Finset V), x ∈ T ∧ x ≠ v0 ∧ x ≠ v1 := by
    intro x hx
    rw [← heq] at hx
    exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx),
      Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx), Finset.ne_of_mem_erase hx⟩
  obtain ⟨hv2T, h20, h21⟩ := hmem v2 (by simp)
  obtain ⟨hv3T, h30, h31⟩ := hmem v3 (by simp)
  obtain ⟨hv4T, h40, h41⟩ := hmem v4 (by simp)
  exact hfree (five_cycle_of_vertices
    h01 h20.symm h30.symm h40.symm h21.symm h31.symm h41.symm h23 h24 h34
    (hcliq v0 (hTS hv0) v1 (hTS hv1T) h01)
    (hcliq v1 (hTS hv1T) v2 (hTS hv2T) h21.symm)
    (hcliq v2 (hTS hv2T) v3 (hTS hv3T) h23)
    (hcliq v3 (hTS hv3T) v4 (hTS hv4T) h34)
    (hcliq v4 (hTS hv4T) v0 (hTS hv0) h40))

private lemma exists_non_adj_of_five {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hfree : ¬ cycleGraph 5 ⊑ G) {S : Finset V} (hcard : 5 ≤ S.card) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ G.Adj u v := by
  have hnot := no_k5_of_c5_free hfree hcard
  unfold IsCliqueOn at hnot
  push Not at hnot
  exact hnot

/- ## Section 2: `C_5`-Free Rules on `K_4`, `K_3`, and `P_4`-Free Graphs -/

private lemma k4_ext_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G) {Q : Finset V} (hQcard : Q.card = 4) (hQ : IsCliqueOn G Q)
    {w : V} (hw : w ∉ Q) : (G.neighborFinset w ∩ Q).card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨u1, hu1, u2, hu2, h12⟩ := Finset.one_lt_card.mp hgt
  have hu1' := Finset.mem_inter.mp hu1
  have hu2' := Finset.mem_inter.mp hu2
  have hw1 : G.Adj w u1 := (SimpleGraph.mem_neighborFinset G w u1).mp hu1'.1
  have hw2 : G.Adj w u2 := (SimpleGraph.mem_neighborFinset G w u2).mp hu2'.1
  have hQ' : ((Q.erase u1).erase u2).card = 2 := by
    have h1 := Finset.card_erase_add_one hu1'.2
    have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨h12.symm, hu2'.2⟩)
    omega
  obtain ⟨u3, u4, h34, heq⟩ := Finset.card_eq_two.mp hQ'
  have hm3 : u3 ∈ (Q.erase u1).erase u2 := by rw [heq]; simp
  have hm4 : u4 ∈ (Q.erase u1).erase u2 := by rw [heq]; simp
  have hu3Q : u3 ∈ Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm3)
  have hu4Q : u4 ∈ Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm4)
  have h31 : u3 ≠ u1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm3)
  have h32 : u3 ≠ u2 := Finset.ne_of_mem_erase hm3
  have h41 : u4 ≠ u1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm4)
  have h42 : u4 ≠ u2 := Finset.ne_of_mem_erase hm4
  have hwu1 : w ≠ u1 := fun h => hw (h ▸ hu1'.2)
  have hwu2 : w ≠ u2 := fun h => hw (h ▸ hu2'.2)
  have hwu3 : w ≠ u3 := fun h => hw (h ▸ hu3Q)
  have hwu4 : w ≠ u4 := fun h => hw (h ▸ hu4Q)
  exact hfree (five_cycle_of_vertices
    hwu1 hwu3 hwu4 hwu2 h31.symm h41.symm h12 h34 h32 h42
    hw1 (hQ u1 hu1'.2 u3 hu3Q h31.symm) (hQ u3 hu3Q u4 hu4Q h34)
    (hQ u4 hu4Q u2 hu2'.2 h42) hw2.symm)

private lemma k3_no_cross_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hfree : ¬ cycleGraph 5 ⊑ G) {T : Finset V} (hTcard : T.card = 3) (hT : IsCliqueOn G T)
    {w1 w2 : V} (hw1 : w1 ∉ T) (hw2 : w2 ∉ T) (he : G.Adj w1 w2)
    {u1 u2 : V} (hu1 : u1 ∈ T) (hu2 : u2 ∈ T) (he1 : G.Adj w1 u1) (he2 : G.Adj w2 u2) :
    u1 = u2 := by
  by_contra h12
  obtain ⟨u3, hu3, h31, h32⟩ := exists_third_mem (by omega : 3 ≤ T.card) u1 u2
  have hw12 : w1 ≠ w2 := G.ne_of_adj he
  have hw1u1 : w1 ≠ u1 := fun h => hw1 (h ▸ hu1)
  have hw1u2 : w1 ≠ u2 := fun h => hw1 (h ▸ hu2)
  have hw1u3 : w1 ≠ u3 := fun h => hw1 (h ▸ hu3)
  have hw2u1 : w2 ≠ u1 := fun h => hw2 (h ▸ hu1)
  have hw2u2 : w2 ≠ u2 := fun h => hw2 (h ▸ hu2)
  have hw2u3 : w2 ≠ u3 := fun h => hw2 (h ▸ hu3)
  exact hfree (five_cycle_of_vertices
    hw12 hw1u2 hw1u3 hw1u1 hw2u2 hw2u3 hw2u1 h32.symm (Ne.symm h12) h31
    he he2 (hT u2 hu2 u3 hu3 h32.symm) (hT u3 hu3 u1 hu1 h31) he1.symm)

private lemma k4_no_cross_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hfree : ¬ cycleGraph 5 ⊑ G) {Q : Finset V} (hQcard : Q.card = 4) (hQ : IsCliqueOn G Q)
    {w1 w2 : V} (hw1 : w1 ∉ Q) (hw2 : w2 ∉ Q) (he : G.Adj w1 w2)
    {u1 u2 : V} (hu1 : u1 ∈ Q) (hu2 : u2 ∈ Q) (he1 : G.Adj w1 u1) (he2 : G.Adj w2 u2) :
    u1 = u2 := by
  by_contra h12
  obtain ⟨u3, hu3, h31, h32⟩ := exists_third_mem (by omega : 3 ≤ Q.card) u1 u2
  have hTcard : ({u1, u2, u3} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h31.symm]), Finset.card_pair h32.symm]
  have hTsub : ({u1, u2, u3} : Finset V) ⊆ Q := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  exact h12 (k3_no_cross_edge hfree hTcard
    (fun a ha b hb hab => hQ a (hTsub ha) b (hTsub hb) hab)
    (fun h => hw1 (hTsub h)) (fun h => hw2 (hTsub h)) he
    (by simp) (by simp) he1 he2)

private lemma k4_disjoint_cross_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G) {X Y : Finset V}
    (hXY : Disjoint X Y) (hXc : X.card = 4) (hYc : Y.card = 4)
    (hX : IsCliqueOn G X) (hY : IsCliqueOn G Y) :
    crossSum G X Y ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hex1 : ∃ x1 ∈ X, ∃ y1 ∈ Y, G.Adj x1 y1 := by
    by_contra hall
    push Not at hall
    have h0 := (crossSum_eq_zero_iff G X Y).mpr hall
    omega
  rcases hex1 with ⟨x1, hx1, y1, hy1, he1⟩
  have hx1Y : x1 ∉ Y := Finset.disjoint_left.mp hXY hx1
  have hy1X : y1 ∉ X := Finset.disjoint_right.mp hXY hy1
  have hx1_deg : (G.neighborFinset x1 ∩ Y).card ≤ 1 := k4_ext_le_one hfree hYc hY hx1Y
  have hrest : 0 < crossSum G (X.erase x1) Y := by
    unfold crossSum at hgt ⊢
    rw [← Finset.add_sum_erase _ _ hx1] at hgt
    omega
  have hex2 : ∃ x2 ∈ X.erase x1, ∃ y2 ∈ Y, G.Adj x2 y2 := by
    by_contra hall
    push Not at hall
    have h0 := (crossSum_eq_zero_iff G (X.erase x1) Y).mpr hall
    omega
  rcases hex2 with ⟨x2, hx2e, y2, hy2, he2⟩
  have hx2 : x2 ∈ X := Finset.mem_of_mem_erase hx2e
  have h12 : x1 ≠ x2 := (Finset.ne_of_mem_erase hx2e).symm
  have hx2Y : x2 ∉ Y := Finset.disjoint_left.mp hXY hx2
  have hy_eq : y1 = y2 := k4_no_cross_edge hfree hYc hY hx1Y hx2Y (hX x1 hx1 x2 hx2 h12) hy1 hy2 he1 he2
  subst y2
  have hdeg_y1 : 2 ≤ (G.neighborFinset y1 ∩ X).card := by
    have hsub : ({x1, x2} : Finset V) ⊆ G.neighborFinset y1 ∩ X := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G y1 z).mpr he1.symm, hx1⟩
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G y1 z).mpr he2.symm, hx2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair h12] at this
    exact this
  have := k4_ext_le_one hfree hXc hX hy1X
  omega

private lemma p4_free_of_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G) (v : V) :
    P4FreeOn G (G.neighborFinset v) := by
  intro a1 h1 a2 h2 a3 h3 a4 h4 d12 d13 d14 d23 d24 d34 e12 e23 e34
  have hv1 := (SimpleGraph.mem_neighborFinset G v a1).mp h1
  have hv2 := (SimpleGraph.mem_neighborFinset G v a2).mp h2
  have hv3 := (SimpleGraph.mem_neighborFinset G v a3).mp h3
  have hv4 := (SimpleGraph.mem_neighborFinset G v a4).mp h4
  exact hfree (five_cycle_of_vertices
    (G.ne_of_adj hv1) (G.ne_of_adj hv2) (G.ne_of_adj hv3) (G.ne_of_adj hv4)
    d12 d13 d14 d23 d24 d34 hv1 e12 e23 e34 hv4.symm)

/- ### `P_4`-Free Component Peeling Lemma -/

/-- Every nonempty `P_4`-free induced subgraph contains a nonempty closed component `C`
which is either an isolated vertex (`K_1`), an isolated edge (`K_2`), an isolated triangle (`K_3`),
or a star `K_{1, s}` with `s ≥ 2` leaves. -/
private lemma p4_free_exists_component {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hP4 : P4FreeOn G S) (hne : S.Nonempty) :
    ∃ C ⊆ S, C.Nonempty ∧ (∀ c ∈ C, ∀ z ∈ S, G.Adj c z → z ∈ C) ∧
      ((C.card = 1 ∧ edgeCount G C = 0) ∨
       (C.card = 2 ∧ edgeCount G C = 1) ∨
       (C.card = 3 ∧ edgeCount G C = 3) ∨
       (∃ u ∈ C, 2 ≤ (C.erase u).card ∧
         (∀ w ∈ C.erase u, G.Adj u w) ∧ IsIndepOn G (C.erase u) ∧
         edgeCount G C = (C.erase u).card)) := by
  classical
  obtain ⟨u, huS, hmax⟩ := S.exists_max_image (fun x => (G.neighborFinset x ∩ S).card) hne
  let N := G.neighborFinset u ∩ S
  have hNS : N ⊆ S := Finset.inter_subset_right
  have huN : u ∉ N := by simp [N]
  by_cases hd0 : N.card = 0
  · refine ⟨{u}, Finset.singleton_subset_iff.mpr huS, Finset.singleton_nonempty u, ?_, Or.inl ⟨by simp, ?_⟩⟩
    · intro c hc z hzS hcz
      rw [Finset.mem_singleton] at hc; subst c
      have hzN : z ∈ N := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u z).mpr hcz, hzS⟩
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hd0
      exact False.elim (hd0 z hzN)
    · rw [edgeCount_eq_zero_iff]
      intro a ha b hb hadj
      rw [Finset.mem_singleton] at ha hb; subst a; subst b
      exact G.ne_of_adj hadj rfl
  · by_cases hd1 : N.card = 1
    · obtain ⟨w, hNw⟩ := Finset.card_eq_one.mp hd1
      have hwN : w ∈ N := by rw [hNw]; simp
      have hw1 := Finset.mem_inter.mp hwN
      have huw : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp hw1.1
      have hwS : w ∈ S := hw1.2
      have hne_uw : u ≠ w := G.ne_of_adj huw
      have hw_deg_le : (G.neighborFinset w ∩ S).card ≤ 1 := by
        have := hmax w hwS; change _ ≤ N.card at this; omega
      have hw_nbr : G.neighborFinset w ∩ S = {u} := by
        symm
        apply Finset.eq_of_subset_of_card_le _ (by simp [hw_deg_le])
        intro z hz
        rw [Finset.mem_singleton] at hz; subst z
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w u).mpr huw.symm, huS⟩
      refine ⟨{u, w}, ?_, ⟨u, by simp⟩, ?_, Or.inr (Or.inl ⟨Finset.card_pair hne_uw, ?_⟩)⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · intro c hc z hzS hcz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢
        rcases hc with hcu | hcw
        · rw [hcu] at hcz
          have hzN : z ∈ N := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u z).mpr hcz, hzS⟩
          rw [hNw, Finset.mem_singleton] at hzN
          exact Or.inr hzN
        · rw [hcw] at hcz
          have hzw : z ∈ G.neighborFinset w ∩ S :=
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w z).mpr hcz, hzS⟩
          rw [hw_nbr, Finset.mem_singleton] at hzw
          exact Or.inl hzw
      · have h2 := two_mul_edgeCount_of_clique G (S := {u, w}) (by
          intro a ha b hb hab
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact False.elim (hab rfl)
          · exact huw
          · exact huw.symm
          · exact False.elim (hab rfl))
        rw [Finset.card_pair hne_uw] at h2
        omega
    · have hd2 : 2 ≤ N.card := by omega
      by_cases hedge : ∃ x ∈ N, ∃ y ∈ N, G.Adj x y
      · rcases hedge with ⟨x, hxN, y, hyN, hxy⟩
        have hx1 := Finset.mem_inter.mp hxN
        have hy1 := Finset.mem_inter.mp hyN
        have hux : G.Adj u x := (SimpleGraph.mem_neighborFinset G u x).mp hx1.1
        have huy : G.Adj u y := (SimpleGraph.mem_neighborFinset G u y).mp hy1.1
        have hxS : x ∈ S := hx1.2
        have hyS : y ∈ S := hy1.2
        have hux_ne : u ≠ x := G.ne_of_adj hux
        have huy_ne : u ≠ y := G.ne_of_adj huy
        have hxy_ne : x ≠ y := G.ne_of_adj hxy
        let C : Finset V := {u, x, y}
        have hCS : C ⊆ S := by
          intro a ha
          simp only [C, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl <;> assumption
        have hCcard : C.card = 3 := by
          simp only [C]
          rw [Finset.card_insert_of_notMem (by simp [hux_ne, huy_ne]), Finset.card_pair hxy_ne]
        have hclosed : ∀ c ∈ C, ∀ z ∈ S, G.Adj c z → z ∈ C := by
          intro c hc z hzS hcz
          simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc ⊢
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨hzu, hzx, hzy⟩
          rcases hc with hcu | hcx | hcy
          · rw [hcu] at hcz
            exact hP4 z hzS u huS x hxS y hyS
              hzu hzx hzy hux_ne huy_ne hxy_ne hcz.symm hux hxy
          · rw [hcx] at hcz
            exact hP4 z hzS x hxS u huS y hyS
              hzx hzu hzy hux_ne.symm hxy_ne huy_ne hcz.symm hux.symm huy
          · rw [hcy] at hcz
            exact hP4 z hzS y hyS u huS x hxS
              hzy hzu hzx huy_ne.symm hxy_ne.symm hux_ne hcz.symm huy.symm hux
        have hcliq : IsCliqueOn G C := by
          intro a ha b hb hab
          simp only [C, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            first | exact False.elim (hab rfl) | exact hux | exact hux.symm |
              exact huy | exact huy.symm | exact hxy | exact hxy.symm
        have heC : edgeCount G C = 3 := by
          have h2 := two_mul_edgeCount_of_clique G hcliq
          rw [hCcard] at h2
          omega
        exact ⟨C, hCS, ⟨u, by simp [C]⟩, hclosed, Or.inr (Or.inr (Or.inl ⟨hCcard, heC⟩))⟩
      · push Not at hedge
        let C := insert u N
        have hCS : C ⊆ S := Finset.insert_subset huS hNS
        have hCer : C.erase u = N := Finset.erase_insert huN
        have hclosed : ∀ c ∈ C, ∀ z ∈ S, G.Adj c z → z ∈ C := by
          intro c hc z hzS hcz
          simp only [C, Finset.mem_insert] at hc ⊢
          rcases hc with hcu | hcN
          · rw [hcu] at hcz
            exact Or.inr (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u z).mpr hcz, hzS⟩)
          · by_cases hzu : z = u
            · exact Or.inl hzu
            · have hc1 := Finset.mem_inter.mp hcN
              have huc : G.Adj u c := (SimpleGraph.mem_neighborFinset G u c).mp hc1.1
              have hcS : c ∈ S := hc1.2
              have hzc : z ≠ c := (G.ne_of_adj hcz).symm
              have hcu : c ≠ u := (G.ne_of_adj huc).symm
              have hz_not_N : z ∉ N := fun hzN => hedge c hcN z hzN hcz
              obtain ⟨w, hwN, hwc⟩ := exists_mem_ne hd2 c
              have hw1 := Finset.mem_inter.mp hwN
              have huw : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp hw1.1
              have hwS : w ∈ S := hw1.2
              have hwu : w ≠ u := (G.ne_of_adj huw).symm
              have hwz : w ≠ z := fun h => hz_not_N (h ▸ hwN)
              exact False.elim (hP4 w hwS u huS c hcS z hzS
                hwu hwc hwz hcu.symm (Ne.symm hzu) hzc.symm huw.symm huc hcz)
        have hindN : IsIndepOn G N := fun a ha b hb => hedge a ha b hb
        have heC : edgeCount G C = N.card := by
          rw [edgeCount_insert G huN]
          have h0 : edgeCount G N = 0 := (edgeCount_eq_zero_iff G N).mpr hindN
          have hinter : G.neighborFinset u ∩ N = N := by
            ext x
            simp only [N, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
            tauto
          rw [h0, hinter, zero_add]
        refine ⟨C, hCS, ⟨u, Finset.mem_insert_self u N⟩, hclosed, Or.inr (Or.inr (Or.inr ?_))⟩
        refine ⟨u, Finset.mem_insert_self u N, ?_, ?_, ?_, ?_⟩
        · rw [hCer]; exact hd2
        · intro w hw
          rw [hCer] at hw
          exact (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_inter.mp hw).1
        · rw [hCer]; exact hindN
        · rw [hCer]; exact heC

/-- Full structural profile of any `P_4`-free induced subgraph `G[S]`. -/
private lemma p4_free_profile {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (S : Finset V) (hP4 : P4FreeOn G S) :
    ∃ (a0 k2 t3 sl sc : ℕ) (S0 S2 S3 Ssl Ssc I0 I1 I2 : Finset V),
      S0 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧ Ssl ⊆ S ∧ Ssc ⊆ S ∧
      S0.card = a0 ∧ S2.card = 2 * k2 ∧ S3.card = 3 * t3 ∧ Ssl.card = sl ∧ Ssc.card = sc ∧
      a0 + 2 * k2 + 3 * t3 + sl + sc = S.card ∧
      2 * sc ≤ sl ∧ sl ≤ S.card * sc ∧
      edgeCount G S = k2 + 3 * t3 + sl ∧
      (∀ u ∈ S0, ∀ v ∈ S, ¬ G.Adj u v) ∧
      (∀ u ∈ S2, ∃ u' ∈ S2, u' ≠ u ∧ G.Adj u u' ∧ ∀ z ∈ S, G.Adj u z → z = u') ∧
      (∀ u ∈ S3, ∃ x ∈ S3, ∃ y ∈ S3, x ≠ u ∧ y ≠ u ∧ x ≠ y ∧ G.Adj u x ∧ G.Adj u y ∧ G.Adj x y) ∧
      (∀ u ∈ Ssc, 2 ≤ (G.neighborFinset u ∩ S).card) ∧
      (∀ u ∈ Ssl, ∃ c ∈ Ssc, G.Adj u c ∧ 2 ≤ (G.neighborFinset c ∩ S).card) ∧
      (∀ u ∈ S, u ∈ S0 ∨ u ∈ S2 ∨ u ∈ S3 ∨ u ∈ Ssl ∨ u ∈ Ssc) ∧
      I0 ⊆ S ∧ I0.card = a0 + k2 + t3 + sl ∧ edgeCount G I0 = 0 ∧
      I1 ⊆ S ∧ I1.card = a0 + k2 + t3 + sl + min 1 (k2 + t3) ∧ edgeCount G I1 ≤ 1 ∧
      I2 ⊆ S ∧ I2.card = a0 + k2 + t3 + sl + min 2 (k2 + t3) ∧ edgeCount G I2 ≤ 2 := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hemp : S = ∅
    · subst hemp
      refine ⟨0, 0, 0, 0, 0, ∅, ∅, ∅, ∅, ∅, ∅, ∅, ∅,
        by simp, by simp, by simp, by simp, by simp,
        by simp, by simp, by simp, by simp, by simp,
        by simp at hn; omega, by omega, by simp, by simp [edgeCount_empty],
        by simp, by simp, by simp, by simp, by simp, by simp,
        by simp, by simp, by simp [edgeCount_empty],
        by simp, by simp, by simp [edgeCount_empty],
        by simp, by simp, by simp [edgeCount_empty]⟩
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨C, hCS, hCne, hclosed, hCtype⟩ := p4_free_exists_component hP4 hne
      let R := S \ C
      have hRS : R ⊆ S := Finset.sdiff_subset
      have hCR : Disjoint C R := Finset.disjoint_sdiff
      have hCRu : C ∪ R = S := Finset.union_sdiff_of_subset hCS
      have hRcard : R.card < n := by
        have h1 : R.card = S.card - C.card := Finset.card_sdiff_of_subset hCS
        have h2 := Finset.card_pos.mpr hCne
        have h3 := Finset.card_le_card hCS
        omega
      have hnoCross : ∀ c ∈ C, ∀ r ∈ R, ¬ G.Adj c r := by
        intro c hc r hr hcr
        exact (Finset.mem_sdiff.mp hr).2 (hclosed c hc r (hRS hr) hcr)
      have hcross0 : crossSum G C R = 0 := (crossSum_eq_zero_iff G C R).mpr hnoCross
      have hedge_split : edgeCount G S = edgeCount G C + edgeCount G R := by
        rw [← hCRu, edgeCount_union G hCR, hcross0, add_zero]
      have hP4R : P4FreeOn G R := fun a1 h1 a2 h2 a3 h3 a4 h4 =>
        hP4 a1 (hRS h1) a2 (hRS h2) a3 (hRS h3) a4 (hRS h4)
      obtain ⟨a0, k2, t3, sl, sc, R0, R2, R3, Rsl, Rsc, J0, J1, J2,
        hR0, hR2, hR3, hRsl, hRsc,
        hc0, hc2, hc3, hcsl, hcsc, hRsum, hsl_lo, hsl_hi, heR,
        hp0, hp2, hp3, hpsc, hpsl, hRpart,
        hJ0S, hJ0c, hJ0e, hJ1S, hJ1c, hJ1e, hJ2S, hJ2c, hJ2e⟩ := ih R.card hRcard R hP4R rfl
      have hCcard_add : C.card + R.card = S.card := by
        rw [← hCRu, Finset.card_union_of_disjoint hCR]
      have hR_le_S : R.card ≤ S.card := by omega
      have hR_le_n : R.card ≤ n := by omega
      have hR_closed : ∀ r ∈ R, ∀ z ∈ S, G.Adj r z → z ∈ R := by
        intro r hr z hzS hrz
        refine Finset.mem_sdiff.mpr ⟨hzS, fun hzC => hnoCross z hzC r hr hrz.symm⟩
      rcases hCtype with ⟨hC1, hCe0⟩ | ⟨hC2, hCe1⟩ | ⟨hC3, hCe3⟩ | ⟨u, huC, hs_ge2, hu_adj, hindL, hCeL⟩
      · -- Isolated vertex C = {u}
        obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hC1
        have huR : u ∉ R := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self u)
        have huS : u ∈ S := hCS (Finset.mem_singleton_self u)
        have huJ0 : u ∉ J0 := fun h => huR (hJ0S h)
        have huJ1 : u ∉ J1 := fun h => huR (hJ1S h)
        have huJ2 : u ∉ J2 := fun h => huR (hJ2S h)
        have huR0 : u ∉ R0 := fun h => huR (hR0 h)
        have hu_no_S : ∀ z ∈ S, ¬ G.Adj u z := by
          intro z hzS huz
          have hzC := hclosed u (Finset.mem_singleton_self u) z hzS huz
          rw [Finset.mem_singleton] at hzC; subst z
          exact G.ne_of_adj huz rfl
        have hnbr_empty : ∀ T : Finset V, T ⊆ S → (G.neighborFinset u ∩ T).card = 0 := by
          intro T hTS
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz
          have hz' := Finset.mem_inter.mp hz
          exact hu_no_S z (hTS hz'.2) ((SimpleGraph.mem_neighborFinset G u z).mp hz'.1)
        refine ⟨a0 + 1, k2, t3, sl, sc, insert u R0, R2, R3, Rsl, Rsc,
          insert u J0, insert u J1, insert u J2,
          Finset.insert_subset huS (hR0.trans hRS), hR2.trans hRS, hR3.trans hRS,
          hRsl.trans hRS, hRsc.trans hRS,
          by rw [Finset.card_insert_of_notMem huR0, hc0], hc2, hc3, hcsl, hcsc,
          by simp at hCcard_add; omega, hsl_lo,
          hsl_hi.trans (Nat.mul_le_mul_right sc hR_le_n),
          by omega,
          ?_, ?_, ?_, ?_, ?_, ?_,
          Finset.insert_subset huS (hJ0S.trans hRS),
          by rw [Finset.card_insert_of_notMem huJ0, hJ0c]; omega,
          by rw [edgeCount_insert G huJ0, hJ0e, hnbr_empty J0 (hJ0S.trans hRS)],
          Finset.insert_subset huS (hJ1S.trans hRS),
          by rw [Finset.card_insert_of_notMem huJ1, hJ1c]; omega,
          by rw [edgeCount_insert G huJ1, hnbr_empty J1 (hJ1S.trans hRS)]; omega,
          Finset.insert_subset huS (hJ2S.trans hRS),
          by rw [Finset.card_insert_of_notMem huJ2, hJ2c]; omega,
          by rw [edgeCount_insert G huJ2, hnbr_empty J2 (hJ2S.trans hRS)]; omega⟩
        · intro x hx z hzS hxz
          simp only [Finset.mem_insert] at hx
          rcases hx with rfl | hxR0
          · exact hu_no_S z hzS hxz
          · exact hp0 x hxR0 z (hR_closed x (hR0 hxR0) z hzS hxz) hxz
        · intro x hx
          obtain ⟨x', hx', hne', hadj', huniq⟩ := hp2 x hx
          exact ⟨x', hx', hne', hadj', fun z hzS hxz => huniq z (hR_closed x (hR2 hx) z hzS hxz) hxz⟩
        · exact hp3
        · intro x hx
          have hsub : G.neighborFinset x ∩ R ⊆ G.neighborFinset x ∩ S :=
            inter_mono_right hRS
          exact (hpsc x hx).trans (Finset.card_le_card hsub)
        · intro x hx
          obtain ⟨c, hcsc', hxc, hdegc⟩ := hpsl x hx
          exact ⟨c, hcsc', hxc, hdegc.trans
            (Finset.card_le_card (inter_mono_right hRS))⟩
        · intro x hxS
          rw [← hCRu, Finset.mem_union, Finset.mem_singleton] at hxS
          rcases hxS with hxu | hxR
          · rw [hxu]; exact Or.inl (Finset.mem_insert_self u R0)
          · rcases hRpart x hxR with h | h | h | h | h
            · exact Or.inl (Finset.mem_insert_of_mem h)
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · -- Isolated K_2 component C = {u, w}
        obtain ⟨u, w, huw_ne, rfl⟩ := Finset.card_eq_two.mp hC2
        have hcliqC : IsCliqueOn G {u, w} :=
          clique_of_two_mul_edgeCount_eq G (by rw [Finset.card_pair huw_ne, hCe1])
        have huw : G.Adj u w := hcliqC u (by simp) w (by simp) huw_ne
        have huS : u ∈ S := hCS (by simp)
        have hwS : w ∈ S := hCS (by simp)
        have hdisj_sub : ∀ T : Finset V, T ⊆ R → Disjoint ({u, w} : Finset V) T :=
          fun T hTR => hCR.mono_right hTR
        have hu_no_R : ∀ T : Finset V, T ⊆ R → (G.neighborFinset u ∩ T).card = 0 := by
          intro T hTR
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz
          have hz' := Finset.mem_inter.mp hz
          exact hnoCross u (by simp) z (hTR hz'.2) ((SimpleGraph.mem_neighborFinset G u z).mp hz'.1)
        have hw_no_R : ∀ T : Finset V, T ⊆ R → (G.neighborFinset w ∩ T).card = 0 := by
          intro T hTR
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz
          have hz' := Finset.mem_inter.mp hz
          exact hnoCross w (by simp) z (hTR hz'.2) ((SimpleGraph.mem_neighborFinset G w z).mp hz'.1)
        have hdisj_R2 : Disjoint ({u, w} : Finset V) R2 := hdisj_sub R2 hR2
        have hu_not_J0 : u ∉ J0 := Finset.disjoint_left.mp (hdisj_sub J0 hJ0S) (by simp)
        have hu_not_J1 : u ∉ J1 := Finset.disjoint_left.mp (hdisj_sub J1 hJ1S) (by simp)
        have hw_not_J0 : w ∉ J0 := Finset.disjoint_left.mp (hdisj_sub J0 hJ0S) (by simp)
        have hw_not_J1 : w ∉ J1 := Finset.disjoint_left.mp (hdisj_sub J1 hJ1S) (by simp)
        have hu_not_J2 : u ∉ J2 := Finset.disjoint_left.mp (hdisj_sub J2 hJ2S) (by simp)
        have hI1_card : ({u, w} ∪ J0).card = a0 + (k2 + 1) + t3 + sl + min 1 (k2 + 1 + t3) := by
          rw [Finset.card_union_of_disjoint (hdisj_sub J0 hJ0S), Finset.card_pair huw_ne, hJ0c]
          omega
        have hI1_edge : edgeCount G ({u, w} ∪ J0) ≤ 1 := by
          rw [edgeCount_union G (hdisj_sub J0 hJ0S), hCe1, hJ0e]
          have hc0' : crossSum G {u, w} J0 = 0 :=
            (crossSum_eq_zero_iff G _ _).mpr fun a ha b hb => hnoCross a ha b (hJ0S hb)
          omega
        have hI2_card : ({u, w} ∪ J1).card = a0 + (k2 + 1) + t3 + sl + min 2 (k2 + 1 + t3) := by
          rw [Finset.card_union_of_disjoint (hdisj_sub J1 hJ1S), Finset.card_pair huw_ne, hJ1c]
          omega
        have hI2_edge : edgeCount G ({u, w} ∪ J1) ≤ 2 := by
          rw [edgeCount_union G (hdisj_sub J1 hJ1S), hCe1]
          have hc0' : crossSum G {u, w} J1 = 0 :=
            (crossSum_eq_zero_iff G _ _).mpr fun a ha b hb => hnoCross a ha b (hJ1S hb)
          omega
        refine ⟨a0, k2 + 1, t3, sl, sc, R0, {u, w} ∪ R2, R3, Rsl, Rsc,
          insert u J0, {u, w} ∪ J0, {u, w} ∪ J1,
          hR0.trans hRS, Finset.union_subset hCS (hR2.trans hRS), hR3.trans hRS,
          hRsl.trans hRS, hRsc.trans hRS,
          hc0, by rw [Finset.card_union_of_disjoint hdisj_R2, Finset.card_pair huw_ne, hc2]; omega,
          hc3, hcsl, hcsc,
          by rw [Finset.card_pair huw_ne] at hCcard_add; omega, hsl_lo,
          hsl_hi.trans (Nat.mul_le_mul_right sc hR_le_n),
          by omega,
          ?_, ?_, ?_, ?_, ?_, ?_,
          Finset.insert_subset huS (hJ0S.trans hRS),
          by rw [Finset.card_insert_of_notMem hu_not_J0, hJ0c]; omega,
          by rw [edgeCount_insert G hu_not_J0, hJ0e, hu_no_R J0 hJ0S],
          Finset.union_subset hCS (hJ0S.trans hRS), hI1_card, hI1_edge,
          Finset.union_subset hCS (hJ1S.trans hRS), hI2_card, hI2_edge⟩
        · intro x hx z hzS hxz
          exact hp0 x hx z (hR_closed x (hR0 hx) z hzS hxz) hxz
        · intro x hx
          rw [Finset.mem_union] at hx
          rcases hx with hxC | hxR2
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hxC
            rcases hxC with hxu | hxw
            · rw [hxu]
              refine ⟨w, Finset.mem_union_left R2 (by simp), huw_ne.symm, huw, fun z hzS huz => ?_⟩
              have hzC := hclosed u (by simp) z hzS huz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzC
              rcases hzC with rfl | rfl
              · exact False.elim (G.ne_of_adj huz rfl)
              · rfl
            · rw [hxw]
              refine ⟨u, Finset.mem_union_left R2 (by simp), huw_ne, huw.symm, fun z hzS hwz => ?_⟩
              have hzC := hclosed w (by simp) z hzS hwz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzC
              rcases hzC with rfl | rfl
              · rfl
              · exact False.elim (G.ne_of_adj hwz rfl)
          · obtain ⟨x', hx', hne', hadj', huniq⟩ := hp2 x hxR2
            exact ⟨x', Finset.mem_union_right _ hx', hne', hadj',
              fun z hzS hxz => huniq z (hR_closed x (hR2 hxR2) z hzS hxz) hxz⟩
        · exact hp3
        · intro x hx
          exact (hpsc x hx).trans (Finset.card_le_card (inter_mono_right hRS))
        · intro x hx
          obtain ⟨c, hcsc', hxc, hdegc⟩ := hpsl x hx
          exact ⟨c, hcsc', hxc, hdegc.trans
            (Finset.card_le_card (inter_mono_right hRS))⟩
        · intro x hxS
          rw [← hCRu, Finset.mem_union] at hxS
          rcases hxS with hxC | hxR
          · exact Or.inr (Or.inl (Finset.mem_union_left R2 hxC))
          · rcases hRpart x hxR with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl (Finset.mem_union_right _ h))
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · -- Isolated K_3 component C = {u, x, y}
        obtain ⟨u, x, y, hux_ne, huy_ne, hxy_ne, rfl⟩ := Finset.card_eq_three.mp hC3
        have hCcard3 : ({u, x, y} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hux_ne, huy_ne]), Finset.card_pair hxy_ne]
        have hcliqC : IsCliqueOn G {u, x, y} :=
          clique_of_two_mul_edgeCount_eq G (by rw [hCcard3, hCe3])
        have hux : G.Adj u x := hcliqC u (by simp) x (by simp) hux_ne
        have huy : G.Adj u y := hcliqC u (by simp) y (by simp) huy_ne
        have hxy : G.Adj x y := hcliqC x (by simp) y (by simp) hxy_ne
        have huS : u ∈ S := hCS (by simp)
        have hxS : x ∈ S := hCS (by simp)
        have hdisj_sub : ∀ T : Finset V, T ⊆ R → Disjoint ({u, x, y} : Finset V) T :=
          fun T hTR => hCR.mono_right hTR
        have hdisj_ux : ∀ T : Finset V, T ⊆ R → Disjoint ({u, x} : Finset V) T := by
          intro T hTR
          exact (hdisj_sub T hTR).mono_left (by
            intro a ha
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
            rcases ha with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl))
        have hux_sub : ({u, x} : Finset V) ⊆ S := by
          intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> assumption
        have he_ux : edgeCount G {u, x} = 1 := by
          have h2 := two_mul_edgeCount_of_clique G (S := {u, x}) (by
            intro a ha b hb hab
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact False.elim (hab rfl)
            · exact hux
            · exact hux.symm
            · exact False.elim (hab rfl))
          rw [Finset.card_pair hux_ne] at h2
          omega
        have hu_no_R : ∀ T : Finset V, T ⊆ R → (G.neighborFinset u ∩ T).card = 0 := by
          intro T hTR
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz
          have hz' := Finset.mem_inter.mp hz
          exact hnoCross u (by simp) z (hTR hz'.2) ((SimpleGraph.mem_neighborFinset G u z).mp hz'.1)
        have hu_not_J0 : u ∉ J0 := Finset.disjoint_left.mp (hdisj_sub J0 hJ0S) (by simp)
        have hdisj_R3 : Disjoint ({u, x, y} : Finset V) R3 := hdisj_sub R3 hR3
        have hI1_card : ({u, x} ∪ J0).card = a0 + k2 + (t3 + 1) + sl + min 1 (k2 + (t3 + 1)) := by
          rw [Finset.card_union_of_disjoint (hdisj_ux J0 hJ0S), Finset.card_pair hux_ne, hJ0c]
          omega
        have hI1_edge : edgeCount G ({u, x} ∪ J0) ≤ 1 := by
          rw [edgeCount_union G (hdisj_ux J0 hJ0S), he_ux, hJ0e]
          have hc0' : crossSum G {u, x} J0 = 0 :=
            (crossSum_eq_zero_iff G _ _).mpr fun a ha b hb =>
              hnoCross a (by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
                rcases ha with rfl | rfl <;> simp) b (hJ0S hb)
          omega
        have hI2_card : ({u, x} ∪ J1).card = a0 + k2 + (t3 + 1) + sl + min 2 (k2 + (t3 + 1)) := by
          rw [Finset.card_union_of_disjoint (hdisj_ux J1 hJ1S), Finset.card_pair hux_ne, hJ1c]
          omega
        have hI2_edge : edgeCount G ({u, x} ∪ J1) ≤ 2 := by
          rw [edgeCount_union G (hdisj_ux J1 hJ1S), he_ux]
          have hc0' : crossSum G {u, x} J1 = 0 :=
            (crossSum_eq_zero_iff G _ _).mpr fun a ha b hb =>
              hnoCross a (by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
                rcases ha with rfl | rfl <;> simp) b (hJ1S hb)
          omega
        refine ⟨a0, k2, t3 + 1, sl, sc, R0, R2, {u, x, y} ∪ R3, Rsl, Rsc,
          insert u J0, {u, x} ∪ J0, {u, x} ∪ J1,
          hR0.trans hRS, hR2.trans hRS, Finset.union_subset hCS (hR3.trans hRS),
          hRsl.trans hRS, hRsc.trans hRS,
          hc0, hc2, by rw [Finset.card_union_of_disjoint hdisj_R3, hCcard3, hc3]; omega,
          hcsl, hcsc,
          by rw [hCcard3] at hCcard_add; omega, hsl_lo,
          hsl_hi.trans (Nat.mul_le_mul_right sc hR_le_n),
          by omega,
          ?_, ?_, ?_, ?_, ?_, ?_,
          Finset.insert_subset huS (hJ0S.trans hRS),
          by rw [Finset.card_insert_of_notMem hu_not_J0, hJ0c]; omega,
          by rw [edgeCount_insert G hu_not_J0, hJ0e, hu_no_R J0 hJ0S],
          Finset.union_subset hux_sub (hJ0S.trans hRS), hI1_card, hI1_edge,
          Finset.union_subset hux_sub (hJ1S.trans hRS), hI2_card, hI2_edge⟩
        · intro a ha z hzS haz
          exact hp0 a ha z (hR_closed a (hR0 ha) z hzS haz) haz
        · intro a ha
          obtain ⟨a', ha', hne', hadj', huniq⟩ := hp2 a ha
          exact ⟨a', ha', hne', hadj', fun z hzS haz => huniq z (hR_closed a (hR2 ha) z hzS haz) haz⟩
        · intro a ha
          rw [Finset.mem_union] at ha
          rcases ha with haC | haR3
          · simp only [Finset.mem_insert, Finset.mem_singleton] at haC
            rcases haC with hau | hax | hay
            · rw [hau]
              exact ⟨x, Finset.mem_union_left R3 (by simp), y, Finset.mem_union_left R3 (by simp),
                hux_ne.symm, huy_ne.symm, hxy_ne, hux, huy, hxy⟩
            · rw [hax]
              exact ⟨u, Finset.mem_union_left R3 (by simp), y, Finset.mem_union_left R3 (by simp),
                hux_ne, hxy_ne.symm, huy_ne, hux.symm, hxy, huy⟩
            · rw [hay]
              exact ⟨u, Finset.mem_union_left R3 (by simp), x, Finset.mem_union_left R3 (by simp),
                huy_ne, hxy_ne, hux_ne, huy.symm, hxy.symm, hux⟩
          · obtain ⟨a1, ha1, a2, ha2, h1, h2, h3, e1, e2, e3⟩ := hp3 a haR3
            exact ⟨a1, Finset.mem_union_right _ ha1, a2, Finset.mem_union_right _ ha2,
              h1, h2, h3, e1, e2, e3⟩
        · intro a ha
          exact (hpsc a ha).trans (Finset.card_le_card (inter_mono_right hRS))
        · intro a ha
          obtain ⟨c, hcsc', hac, hdegc⟩ := hpsl a ha
          exact ⟨c, hcsc', hac, hdegc.trans
            (Finset.card_le_card (inter_mono_right hRS))⟩
        · intro a haS
          rw [← hCRu, Finset.mem_union] at haS
          rcases haS with haC | haR
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left R3 haC)))
          · rcases hRpart a haR with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · -- Star component K_{1, s} with center u and leaves L = C.erase u (|L| >= 2)
        let L := C.erase u
        change 2 ≤ L.card at hs_ge2
        change edgeCount G C = L.card at hCeL
        have hLS : L ⊆ S := (Finset.erase_subset u C).trans hCS
        have huS : u ∈ S := hCS huC
        have hCeq : insert u L = C := Finset.insert_erase huC
        have huL : u ∉ L := Finset.notMem_erase u C
        have hCcard_L : C.card = L.card + 1 := by
          rw [← hCeq, Finset.card_insert_of_notMem huL]
        have hdisj_L : ∀ T : Finset V, T ⊆ R → Disjoint L T :=
          fun T hTR => (hCR.mono_left (Finset.erase_subset u C)).mono_right hTR
        have hu_not_Rsc : u ∉ Rsc := fun h => (Finset.disjoint_left.mp hCR huC) (hRsc h)
        have heL0 : edgeCount G L = 0 := (edgeCount_eq_zero_iff G L).mpr hindL
        have hL_cross0 : ∀ T : Finset V, T ⊆ R → crossSum G L T = 0 := by
          intro T hTR
          exact (crossSum_eq_zero_iff G L T).mpr fun a ha b hb =>
            hnoCross a (Finset.mem_of_mem_erase ha) b (hTR hb)
        have hdeg_u_S : 2 ≤ (G.neighborFinset u ∩ S).card := by
          have hsub : L ⊆ G.neighborFinset u ∩ S := by
            intro w hw
            exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u w).mpr (hu_adj w hw), hLS hw⟩
          exact hs_ge2.trans (Finset.card_le_card hsub)
        refine ⟨a0, k2, t3, sl + L.card, sc + 1, R0, R2, R3, L ∪ Rsl, insert u Rsc,
          L ∪ J0, L ∪ J1, L ∪ J2,
          hR0.trans hRS, hR2.trans hRS, hR3.trans hRS,
          Finset.union_subset hLS (hRsl.trans hRS), Finset.insert_subset huS (hRsc.trans hRS),
          hc0, hc2, hc3,
          by rw [Finset.card_union_of_disjoint (hdisj_L Rsl hRsl), hcsl]; omega,
          by rw [Finset.card_insert_of_notMem hu_not_Rsc, hcsc],
          by omega, by omega,
          by
            have hL_le : L.card ≤ n := by omega
            have h1 : sl ≤ n * sc := hsl_hi.trans (Nat.mul_le_mul_right sc hR_le_n)
            have h2 : n * (sc + 1) = n * sc + n := Nat.mul_succ n sc
            omega,
          by omega,
          ?_, ?_, ?_, ?_, ?_, ?_,
          Finset.union_subset hLS (hJ0S.trans hRS),
          by rw [Finset.card_union_of_disjoint (hdisj_L J0 hJ0S), hJ0c]; omega,
          by rw [edgeCount_union G (hdisj_L J0 hJ0S), heL0, hJ0e, hL_cross0 J0 hJ0S],
          Finset.union_subset hLS (hJ1S.trans hRS),
          by rw [Finset.card_union_of_disjoint (hdisj_L J1 hJ1S), hJ1c]; omega,
          by rw [edgeCount_union G (hdisj_L J1 hJ1S), heL0, hL_cross0 J1 hJ1S]; omega,
          Finset.union_subset hLS (hJ2S.trans hRS),
          by rw [Finset.card_union_of_disjoint (hdisj_L J2 hJ2S), hJ2c]; omega,
          by rw [edgeCount_union G (hdisj_L J2 hJ2S), heL0, hL_cross0 J2 hJ2S]; omega⟩
        · intro a ha z hzS haz
          exact hp0 a ha z (hR_closed a (hR0 ha) z hzS haz) haz
        · intro a ha
          obtain ⟨a', ha', hne', hadj', huniq⟩ := hp2 a ha
          exact ⟨a', ha', hne', hadj', fun z hzS haz => huniq z (hR_closed a (hR2 ha) z hzS haz) haz⟩
        · exact hp3
        · intro a ha
          simp only [Finset.mem_insert] at ha
          rcases ha with rfl | haRsc
          · exact hdeg_u_S
          · exact (hpsc a haRsc).trans (Finset.card_le_card (inter_mono_right hRS))
        · intro a ha
          rw [Finset.mem_union] at ha
          rcases ha with haL | haRsl
          · exact ⟨u, Finset.mem_insert_self u Rsc, (hu_adj a haL).symm, hdeg_u_S⟩
          · obtain ⟨c, hcsc', hac, hdegc⟩ := hpsl a haRsl
            exact ⟨c, Finset.mem_insert_of_mem hcsc', hac,
              hdegc.trans (Finset.card_le_card (inter_mono_right hRS))⟩
        · intro a haS
          rw [← hCRu, Finset.mem_union] at haS
          rcases haS with haC | haR
          · by_cases hau : a = u
            · subst a; exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_insert_self u Rsc))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_left Rsl (Finset.mem_erase.mpr ⟨hau, haC⟩)))))
          · rcases hRpart a haR with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_right L h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_insert_of_mem h))))

/-- `R(P_4, C_5) ≤ 7`: if `S` has 7 vertices covered by `(G1, G2)` and `G2` is `P_4`-free on `S`,
then `G1` contains a 5-cycle. -/
private lemma ramsey_p4_c5_7 {V : Type*} [Fintype V] [DecidableEq V]
    {G1 G2 : SimpleGraph V} [DecidableRel G1.Adj] [DecidableRel G2.Adj]
    {S : Finset V} (hScard : S.card = 7) (hcov : CoversOn G1 G2 S) (hP4 : P4FreeOn G2 S) :
    cycleGraph 5 ⊑ G1 := by
  classical
  by_contra hno1
  have hind_le4 : ∀ I ⊆ S, IsIndepOn G2 I → I.card ≤ 4 := by
    intro I hIS hI
    by_contra hgt
    push Not at hgt
    refine no_k5_of_c5_free hno1 (by omega : 5 ≤ I.card) ?_
    intro u hu v hv huv
    rcases hcov u (hIS hu) v (hIS hv) huv with h1 | h2
    · exact h1
    · exact False.elim (hI u hu v hv h2)
  have hthree : ∀ A B C : Finset V, A ⊆ S → B ⊆ S → C ⊆ S →
      Disjoint A B → Disjoint A C → Disjoint B C →
      2 ≤ A.card → 2 ≤ B.card → 1 ≤ C.card →
      (∀ a ∈ A, ∀ b ∈ B, ¬ G2.Adj a b) →
      (∀ a ∈ A, ∀ c ∈ C, ¬ G2.Adj a c) →
      (∀ b ∈ B, ∀ c ∈ C, ¬ G2.Adj b c) → False := by
    intro A B C hAS hBS hCS hAB hAC hBC hAc hBc hCc hnoAB hnoAC hnoBC
    obtain ⟨a1, ha1, a2, ha2, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    obtain ⟨b1, hb1, b2, hb2, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    have hne : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hAB hx (h ▸ hy)
    have hneAC : ∀ x ∈ A, ∀ y ∈ C, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hAC hx (h ▸ hy)
    have hneBC : ∀ x ∈ B, ∀ y ∈ C, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hBC hx (h ▸ hy)
    have gAB : ∀ x ∈ A, ∀ y ∈ B, G1.Adj x y := fun x hx y hy =>
      (hcov x (hAS hx) y (hBS hy) (hne x hx y hy)).resolve_right (hnoAB x hx y hy)
    have gAC : ∀ x ∈ A, ∀ y ∈ C, G1.Adj x y := fun x hx y hy =>
      (hcov x (hAS hx) y (hCS hy) (hneAC x hx y hy)).resolve_right (hnoAC x hx y hy)
    have gBC : ∀ x ∈ B, ∀ y ∈ C, G1.Adj x y := fun x hx y hy =>
      (hcov x (hBS hx) y (hCS hy) (hneBC x hx y hy)).resolve_right (hnoBC x hx y hy)
    exact hno1 (five_cycle_of_vertices
      (hne a1 ha1 b1 hb1) ha12 (hne a1 ha1 b2 hb2) (hneAC a1 ha1 c hc)
      (hne a2 ha2 b1 hb1).symm hb12 (hneBC b1 hb1 c hc)
      (hne a2 ha2 b2 hb2) (hneAC a2 ha2 c hc) (hneBC b2 hb2 c hc)
      (gAB a1 ha1 b1 hb1) (gAB a2 ha2 b1 hb1).symm (gAB a2 ha2 b2 hb2)
      (gBC b2 hb2 c hc) (gAC a1 ha1 c hc).symm)
  have hstar_c5 : ∀ L A : Finset V, L ⊆ S → A ⊆ S → Disjoint L A →
      3 ≤ L.card → 2 ≤ A.card → IsIndepOn G2 L →
      (∀ l ∈ L, ∀ a ∈ A, ¬ G2.Adj l a) → False := by
    intro L A hLS hAS hLA hLc hAc hLind hnoLA
    obtain ⟨l1, hl1, l2, hl2, l3, hl3, h12, h13, h23⟩ := Finset.two_lt_card.mp (by omega : 2 < L.card)
    obtain ⟨a1, ha1, a2, ha2, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    have hne : ∀ l ∈ L, ∀ a ∈ A, l ≠ a := fun l hl a ha h => Finset.disjoint_left.mp hLA hl (h ▸ ha)
    have gLA : ∀ l ∈ L, ∀ a ∈ A, G1.Adj l a := fun l hl a ha =>
      (hcov l (hLS hl) a (hAS ha) (hne l hl a ha)).resolve_right (hnoLA l hl a ha)
    have gL : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → G1.Adj x y := fun x hx y hy hxy =>
      (hcov x (hLS hx) y (hLS hy) hxy).resolve_right (hLind x hx y hy)
    exact hno1 (five_cycle_of_vertices
      (hne l1 hl1 a1 ha1).symm ha12 (hne l2 hl2 a1 ha1).symm (hne l3 hl3 a1 ha1).symm
      (hne l1 hl1 a2 ha2) h12 h13
      (hne l2 hl2 a2 ha2).symm (hne l3 hl3 a2 ha2).symm h23
      (gLA l1 hl1 a1 ha1).symm (gLA l1 hl1 a2 ha2) (gLA l2 hl2 a2 ha2).symm
      (gL l2 hl2 l3 hl3 h23) (gLA l3 hl3 a1 ha1))
  by_cases hstar4 : ∃ u ∈ S, 3 ≤ (G2.neighborFinset u ∩ S).card
  · rcases hstar4 with ⟨u, huS, hdeg3⟩
    let L := G2.neighborFinset u ∩ S
    have hLS : L ⊆ S := Finset.inter_subset_right
    have huL : u ∉ L := by simp [L]
    have hLind : IsIndepOn G2 L := by
      intro x hx y hy hxy
      obtain ⟨z, hzL, hzx, hzy⟩ := exists_third_mem hdeg3 x y
      have hux := (SimpleGraph.mem_neighborFinset G2 u x).mp (Finset.mem_inter.mp hx).1
      have huy := (SimpleGraph.mem_neighborFinset G2 u y).mp (Finset.mem_inter.mp hy).1
      have huz := (SimpleGraph.mem_neighborFinset G2 u z).mp (Finset.mem_inter.mp hzL).1
      exact hP4 z (hLS hzL) u huS x (hLS hx) y (hLS hy)
        (G2.ne_of_adj huz).symm hzx hzy (G2.ne_of_adj hux) (G2.ne_of_adj huy) (G2.ne_of_adj hxy)
        huz.symm hux hxy
    have hL_le4 : L.card ≤ 4 := hind_le4 L hLS hLind
    let A := S \ insert u L
    have hAS : A ⊆ S := Finset.sdiff_subset
    have hsub : insert u L ⊆ S := Finset.insert_subset huS hLS
    have hAcard : 2 ≤ A.card := by
      have h1 : A.card = S.card - (insert u L).card := Finset.card_sdiff_of_subset hsub
      have h2 := Finset.card_insert_of_notMem huL
      omega
    have hnoLA : ∀ l ∈ L, ∀ a ∈ A, ¬ G2.Adj l a := by
      intro l hl a ha hla
      have haS := hAS ha
      have ha_not : a ∉ insert u L := (Finset.mem_sdiff.mp ha).2
      have hau : a ≠ u := fun h => ha_not (h ▸ Finset.mem_insert_self u L)
      have haL : a ∉ L := fun h => ha_not (Finset.mem_insert_of_mem h)
      have hLge3 : 3 ≤ L.card := hdeg3
      obtain ⟨l', hl'L, hl'l⟩ := exists_mem_ne (by omega : 2 ≤ L.card) l
      have hul := (SimpleGraph.mem_neighborFinset G2 u l).mp (Finset.mem_inter.mp hl).1
      have hul' := (SimpleGraph.mem_neighborFinset G2 u l').mp (Finset.mem_inter.mp hl'L).1
      have hl'a : l' ≠ a := fun h => haL (h ▸ hl'L)
      exact hP4 l' (hLS hl'L) u huS l (hLS hl) a haS
        (G2.ne_of_adj hul').symm hl'l hl'a (G2.ne_of_adj hul) hau.symm (G2.ne_of_adj hla)
        hul'.symm hul hla
    exact hstar_c5 L A hLS hAS
      (Finset.disjoint_sdiff.mono_left (Finset.subset_insert u L)) hdeg3 hAcard hLind hnoLA
  · -- Every vertex in S has G2-degree <= 2! So every component of G2[S] has size <= 3!
    push Not at hstar4
    have hex_comp : ∀ T ⊆ S, (∃ x ∈ T, ∃ y ∈ T, G2.Adj x y) →
        ∃ A ⊆ T, 2 ≤ A.card ∧ A.card ≤ 3 ∧ (∀ a ∈ A, ∀ z ∈ T, G2.Adj a z → z ∈ A) := by
      intro T hTS ⟨x, hxT, y, hyT, hxy⟩
      have hP4T : P4FreeOn G2 T := fun a1 h1 a2 h2 a3 h3 a4 h4 =>
        hP4 a1 (hTS h1) a2 (hTS h2) a3 (hTS h3) a4 (hTS h4)
      obtain ⟨u, huT, hmax⟩ := T.exists_max_image (fun v => (G2.neighborFinset v ∩ T).card) ⟨x, hxT⟩
      have hdu_pos : 1 ≤ (G2.neighborFinset u ∩ T).card := by
        have h1 : 1 ≤ (G2.neighborFinset x ∩ T).card :=
          Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G2 x y).mpr hxy, hyT⟩⟩
        have h2 := hmax x hxT
        omega
      have hdu_le2 : (G2.neighborFinset u ∩ T).card ≤ 2 := by
        have h1 := hstar4 u (hTS huT)
        have h2 : (G2.neighborFinset u ∩ T).card ≤ (G2.neighborFinset u ∩ S).card :=
          Finset.card_le_card (inter_mono_right hTS)
        omega
      let N := G2.neighborFinset u ∩ T
      have hN_pos : 1 ≤ N.card := hdu_pos
      have hN_le2 : N.card ≤ 2 := hdu_le2
      have hNT : N ⊆ T := Finset.inter_subset_right
      have huN : u ∉ N := by simp [N]
      let A := insert u N
      have hAT : A ⊆ T := Finset.insert_subset huT hNT
      have hAcard : A.card = N.card + 1 := Finset.card_insert_of_notMem huN
      refine ⟨A, hAT, by omega, by omega, ?_⟩
      intro c hc z hzT hcz
      simp only [A, Finset.mem_insert] at hc ⊢
      rcases hc with hcu | hcN
      · rw [hcu] at hcz
        exact Or.inr (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G2 u z).mpr hcz, hzT⟩)
      · by_cases hzu : z = u
        · exact Or.inl hzu
        · by_cases hzN : z ∈ N
          · exact Or.inr hzN
          · -- c ∈ N, z ∈ T \ (insert u N), G2.Adj c z
            have huc : G2.Adj u c := (SimpleGraph.mem_neighborFinset G2 u c).mp (Finset.mem_inter.mp hcN).1
            have hcT : c ∈ T := (Finset.mem_inter.mp hcN).2
            by_cases hd1 : N.card = 1
            · -- max deg in T is 1, so deg_T(c) <= 1, contradicting c adj to both u and z
              have hdc_le1 : (G2.neighborFinset c ∩ T).card ≤ 1 := by
                have := hmax c hcT; change _ ≤ N.card at this; omega
              have hsub : ({u, z} : Finset V) ⊆ G2.neighborFinset c ∩ T := by
                intro a ha
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                rcases ha with hau | haz
                · rw [hau]; exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G2 c u).mpr huc.symm, huT⟩
                · rw [haz]; exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G2 c z).mpr hcz, hzT⟩
              have := Finset.card_le_card hsub
              rw [Finset.card_pair (Ne.symm hzu)] at this
              omega
            · -- N.card = 2: pick other neighbor w ∈ N \ {c} -> w-u-c-z is a P_4!
              obtain ⟨w, hwN, hwc⟩ := exists_mem_ne (by omega : 2 ≤ N.card) c
              have huw : G2.Adj u w := (SimpleGraph.mem_neighborFinset G2 u w).mp (Finset.mem_inter.mp hwN).1
              have hwT : w ∈ T := (Finset.mem_inter.mp hwN).2
              have hwz : w ≠ z := fun h => hzN (h ▸ hwN)
              exact False.elim (hP4T w hwT u huT c hcT z hzT
                (G2.ne_of_adj huw).symm hwc hwz (G2.ne_of_adj huc) (Ne.symm hzu) (G2.ne_of_adj hcz)
                huw.symm huc hcz)
    have hex1 : ∃ x ∈ S, ∃ y ∈ S, G2.Adj x y := by
      by_contra hno
      push Not at hno
      have := hind_le4 S Finset.Subset.rfl hno
      omega
    obtain ⟨A1, hA1S, hA1_lo, hA1_hi, hA1_cl⟩ := hex_comp S Finset.Subset.rfl hex1
    let R1 := S \ A1
    have hR1S : R1 ⊆ S := Finset.sdiff_subset
    have hR1c : R1.card = 7 - A1.card := by rw [Finset.card_sdiff_of_subset hA1S, hScard]
    have hnoA1R1 : ∀ a ∈ A1, ∀ r ∈ R1, ¬ G2.Adj a r := by
      intro a ha r hr har
      exact (Finset.mem_sdiff.mp hr).2 (hA1_cl a ha r (hR1S hr) har)
    have hex2 : ∃ x ∈ R1, ∃ y ∈ R1, G2.Adj x y := by
      by_contra hno
      push Not at hno
      obtain ⟨a0', ha0'⟩ := Finset.card_pos.mp (by omega : 0 < A1.card)
      have ha0R1 : a0' ∉ R1 := fun h => (Finset.mem_sdiff.mp h).2 ha0'
      have hind5 : IsIndepOn G2 (insert a0' R1) := by
        intro x hx y hy hxy
        simp only [Finset.mem_insert] at hx hy
        rcases hx with hx0 | hxR <;> rcases hy with hy0 | hyR
        · rw [hx0, hy0] at hxy; exact G2.ne_of_adj hxy rfl
        · rw [hx0] at hxy; exact hnoA1R1 a0' ha0' y hyR hxy
        · rw [hy0] at hxy; exact hnoA1R1 a0' ha0' x hxR hxy.symm
        · exact hno x hxR y hyR hxy
      have hcard5 := hind_le4 (insert a0' R1) (Finset.insert_subset (hA1S ha0') hR1S) hind5
      rw [Finset.card_insert_of_notMem ha0R1] at hcard5
      omega
    obtain ⟨A2, hA2R1, hA2_lo, hA2_hi, hA2_cl⟩ := hex_comp R1 hR1S hex2
    let R2 := R1 \ A2
    have hR2R1 : R2 ⊆ R1 := Finset.sdiff_subset
    have hR2c : 1 ≤ R2.card := by
      have : R2.card = R1.card - A2.card := Finset.card_sdiff_of_subset hA2R1
      omega
    exact hthree A1 A2 R2 hA1S (hA2R1.trans hR1S) (hR2R1.trans hR1S)
      (Finset.disjoint_sdiff.mono_right hA2R1)
      (Finset.disjoint_sdiff.mono_right hR2R1)
      Finset.disjoint_sdiff
      hA1_lo hA2_lo hR2c
      (fun a ha b hb => hnoA1R1 a ha b (hA2R1 hb))
      (fun a ha c hc => hnoA1R1 a ha c (hR2R1 hc))
      (fun b hb c hc hbc => (Finset.mem_sdiff.mp hc).2 (hA2_cl b hb c (hR2R1 hc) hbc))

/- ## Section 3: 2-Colour `C_5`-Free Structure (`K_7`, `K_8`) & `R(C_5, C_5) ≤ 9` -/

private lemma ramsey_k3_k3_6 {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    {S : Finset V} (hSc : 6 ≤ S.card) (hcov : CoversOn R B S) :
    ∃ T ⊆ S, T.card = 3 ∧ (IsCliqueOn R T ∨ IsCliqueOn B T) := by
  classical
  obtain ⟨v, hvS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let S' := S.erase v
  have hS'c : 5 ≤ S'.card := by have : S'.card + 1 = S.card := Finset.card_erase_add_one hvS; omega
  let NR := S'.filter (fun u => R.Adj v u)
  let NB := S'.filter (fun u => ¬ R.Adj v u)
  have hpart : NR.card + NB.card = S'.card :=
    Finset.card_filter_add_card_filter_not (s := S') (fun u => R.Adj v u)
  have hS'S : S' ⊆ S := Finset.erase_subset v S
  have hcases : 3 ≤ NR.card ∨ 3 ≤ NB.card := by omega
  rcases hcases with hR3 | hB3
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < NR.card)
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have hc' := Finset.mem_filter.mp hc
    have haS : a ∈ S := hS'S ha'.1
    have hbS : b ∈ S := hS'S hb'.1
    have hcS : c ∈ S := hS'S hc'.1
    have hva : v ≠ a := (Finset.ne_of_mem_erase ha'.1).symm
    have hvb : v ≠ b := (Finset.ne_of_mem_erase hb'.1).symm
    have hvc : v ≠ c := (Finset.ne_of_mem_erase hc'.1).symm
    by_cases eab : R.Adj a b
    · refine ⟨{v, a, b}, ?_, ?_, Or.inl ?_⟩
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [hva, hvb]), Finset.card_pair hab]
      · intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact False.elim (hxy rfl) | exact ha'.2 | exact ha'.2.symm |
            exact hb'.2 | exact hb'.2.symm | exact eab | exact eab.symm
    · by_cases eac : R.Adj a c
      · refine ⟨{v, a, c}, ?_, ?_, Or.inl ?_⟩
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem (by simp [hva, hvc]), Finset.card_pair hac]
        · intro x hx y hy hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            first | exact False.elim (hxy rfl) | exact ha'.2 | exact ha'.2.symm |
              exact hc'.2 | exact hc'.2.symm | exact eac | exact eac.symm
      · by_cases ebc : R.Adj b c
        · refine ⟨{v, b, c}, ?_, ?_, Or.inl ?_⟩
          · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · rw [Finset.card_insert_of_notMem (by simp [hvb, hvc]), Finset.card_pair hbc]
          · intro x hx y hy hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
              first | exact False.elim (hxy rfl) | exact hb'.2 | exact hb'.2.symm |
                exact hc'.2 | exact hc'.2.symm | exact ebc | exact ebc.symm
        · have bab := (hcov a haS b hbS hab).resolve_left eab
          have bac := (hcov a haS c hcS hac).resolve_left eac
          have bbc := (hcov b hbS c hcS hbc).resolve_left ebc
          refine ⟨{a, b, c}, ?_, ?_, Or.inr ?_⟩
          · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
          · intro x hx y hy hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
              first | exact False.elim (hxy rfl) | exact bab | exact bab.symm |
                exact bac | exact bac.symm | exact bbc | exact bbc.symm
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < NB.card)
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have hc' := Finset.mem_filter.mp hc
    have haS : a ∈ S := hS'S ha'.1
    have hbS : b ∈ S := hS'S hb'.1
    have hcS : c ∈ S := hS'S hc'.1
    have hva : v ≠ a := (Finset.ne_of_mem_erase ha'.1).symm
    have hvb : v ≠ b := (Finset.ne_of_mem_erase hb'.1).symm
    have hvc : v ≠ c := (Finset.ne_of_mem_erase hc'.1).symm
    have bva : B.Adj v a := (hcov v hvS a haS hva).resolve_left ha'.2
    have bvb : B.Adj v b := (hcov v hvS b hbS hvb).resolve_left hb'.2
    have bvc : B.Adj v c := (hcov v hvS c hcS hvc).resolve_left hc'.2
    by_cases eab : B.Adj a b
    · refine ⟨{v, a, b}, ?_, ?_, Or.inr ?_⟩
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [hva, hvb]), Finset.card_pair hab]
      · intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact False.elim (hxy rfl) | exact bva | exact bva.symm |
            exact bvb | exact bvb.symm | exact eab | exact eab.symm
    · by_cases eac : B.Adj a c
      · refine ⟨{v, a, c}, ?_, ?_, Or.inr ?_⟩
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem (by simp [hva, hvc]), Finset.card_pair hac]
        · intro x hx y hy hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            first | exact False.elim (hxy rfl) | exact bva | exact bva.symm |
              exact bvc | exact bvc.symm | exact eac | exact eac.symm
      · by_cases ebc : B.Adj b c
        · refine ⟨{v, b, c}, ?_, ?_, Or.inr ?_⟩
          · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · rw [Finset.card_insert_of_notMem (by simp [hvb, hvc]), Finset.card_pair hbc]
          · intro x hx y hy hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
              first | exact False.elim (hxy rfl) | exact bvb | exact bvb.symm |
                exact bvc | exact bvc.symm | exact ebc | exact ebc.symm
        · have rab := (hcov a haS b hbS hab).resolve_right eab
          have rac := (hcov a haS c hcS hac).resolve_right eac
          have rbc := (hcov b hbS c hcS hbc).resolve_right ebc
          refine ⟨{a, b, c}, ?_, ?_, Or.inl ?_⟩
          · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
          · intro x hx y hy hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
              first | exact False.elim (hxy rfl) | exact rab | exact rab.symm |
                exact rac | exact rac.symm | exact rbc | exact rbc.symm

/-- Core lemma: if a 7-set `S` covered by `C_5`-free `(R, B)` contains an `R`-triangle `T`,
then `S` contains either an `R`-`K_4` or a `B`-`K_4`. -/
private lemma two_color_k7_k4_of_k3 {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hRfree : ¬ cycleGraph 5 ⊑ R) (hBfree : ¬ cycleGraph 5 ⊑ B)
    {S T : Finset V} (hSc : S.card = 7) (hcov : CoversOn R B S)
    (hTS : T ⊆ S) (hTc : T.card = 3) (hT : IsCliqueOn R T) :
    ∃ Q ⊆ S, Q.card = 4 ∧ (IsCliqueOn R Q ∨ IsCliqueOn B Q) := by
  classical
  by_contra hnoK4
  have hnoR4 : ∀ Q ⊆ S, Q.card = 4 → ¬ IsCliqueOn R Q := fun Q hQS hQc hQ =>
    hnoK4 ⟨Q, hQS, hQc, Or.inl hQ⟩
  have hnoB4 : ∀ Q ⊆ S, Q.card = 4 → ¬ IsCliqueOn B Q := fun Q hQS hQc hQ =>
    hnoK4 ⟨Q, hQS, hQc, Or.inr hQ⟩
  let W := S \ T
  have hWS : W ⊆ S := Finset.sdiff_subset
  have hWc : W.card = 4 := by rw [Finset.card_sdiff_of_subset hTS, hSc, hTc]
  have hWT_disj : ∀ w ∈ W, w ∉ T := fun w hw => (Finset.mem_sdiff.mp hw).2
  have hdegR_le2 : ∀ w ∈ W, (R.neighborFinset w ∩ T).card ≤ 2 := by
    intro w hw
    by_contra hgt
    push Not at hgt
    have heq : R.neighborFinset w ∩ T = T :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have hQsub : insert w T ⊆ S := Finset.insert_subset (hWS hw) hTS
    have hQcard : (insert w T).card = 4 := by
      rw [Finset.card_insert_of_notMem (hWT_disj w hw), hTc]
    refine hnoR4 (insert w T) hQsub hQcard ?_
    intro u hu v hv huv
    simp only [Finset.mem_insert] at hu hv
    rcases hu with huw | huT <;> rcases hv with hvw | hvT
    · exact False.elim (huv (huw.trans hvw.symm))
    · rw [huw]; have : v ∈ R.neighborFinset w ∩ T := by rw [heq]; exact hvT
      exact (SimpleGraph.mem_neighborFinset R w v).mp (Finset.mem_inter.mp this).1
    · rw [hvw]; have : u ∈ R.neighborFinset w ∩ T := by rw [heq]; exact huT
      exact ((SimpleGraph.mem_neighborFinset R w u).mp (Finset.mem_inter.mp this).1).symm
    · exact hT u huT v hvT huv
  have hdegB_ge : ∀ w ∈ W, 3 - (R.neighborFinset w ∩ T).card ≤ (B.neighborFinset w ∩ T).card := by
    intro w hw
    have hsub : T \ (R.neighborFinset w ∩ T) ⊆ B.neighborFinset w ∩ T := by
      intro t ht
      have ht' := Finset.mem_sdiff.mp ht
      have hwt : w ≠ t := fun h => hWT_disj w hw (h ▸ ht'.1)
      have hnotR : ¬ R.Adj w t := fun hadj =>
        ht'.2 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset R w t).mpr hadj, ht'.1⟩)
      exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset B w t).mpr ((hcov w (hWS hw) t (hTS ht'.1) hwt).resolve_left hnotR), ht'.1⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hTc] at h1
    exact h1
  let W2 := W.filter (fun w => (R.neighborFinset w ∩ T).card = 2)
  let W1 := W.filter (fun w => (R.neighborFinset w ∩ T).card = 1)
  let W0 := W.filter (fun w => (R.neighborFinset w ∩ T).card = 0)
  have hW2W : W2 ⊆ W := Finset.filter_subset _ W
  have hW1W : W1 ⊆ W := Finset.filter_subset _ W
  have hW0W : W0 ⊆ W := Finset.filter_subset _ W
  have hWpart : W2 ∪ (W1 ∪ W0) = W := by
    ext w
    simp only [W2, W1, W0, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    · intro hw
      have hle := hdegR_le2 w hw
      rcases (show (R.neighborFinset w ∩ T).card = 2 ∨ (R.neighborFinset w ∩ T).card = 1 ∨
          (R.neighborFinset w ∩ T).card = 0 by omega) with h | h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr (Or.inl ⟨hw, h⟩)
      · exact Or.inr (Or.inr ⟨hw, h⟩)
  have hdisj21 : Disjoint W2 W1 := by
    rw [Finset.disjoint_left]; intro w h2 h1
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h1).2; omega
  have hdisj20 : Disjoint W2 W0 := by
    rw [Finset.disjoint_left]; intro w h2 h0
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h0).2; omega
  have hdisj10 : Disjoint W1 W0 := by
    rw [Finset.disjoint_left]; intro w h1 h0
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h0).2; omega
  have hWsum : W2.card + W1.card + W0.card = 4 := by
    have h1 : (W2 ∪ (W1 ∪ W0)).card = W2.card + (W1 ∪ W0).card :=
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj21, hdisj20⟩)
    have h2 : (W1 ∪ W0).card = W1.card + W0.card := Finset.card_union_of_disjoint hdisj10
    rw [hWpart, hWc] at h1
    omega
  have hW0_allB : ∀ x ∈ W0, ∀ t ∈ T, B.Adj x t := by
    intro x hx t ht
    have hxW : x ∈ W := hW0W hx
    have h0 : (R.neighborFinset x ∩ T).card = 0 := (Finset.mem_filter.mp hx).2
    have hxt : x ≠ t := fun h => hWT_disj x hxW (h ▸ ht)
    have hnotR : ¬ R.Adj x t := by
      intro hadj
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h0
      exact h0 t (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset R x t).mpr hadj, ht⟩)
    exact (hcov x (hWS hxW) t (hTS ht) hxt).resolve_left hnotR
  have hRule1 : ∀ u ∈ W2, ∀ v ∈ W2 ∪ W1, u ≠ v → B.Adj u v := by
    intro u hu v hv huv
    have huW : u ∈ W := hW2W hu
    have hvW : v ∈ W := by
      rw [Finset.mem_union] at hv; rcases hv with h | h; exact hW2W h; exact hW1W h
    have hdu : (R.neighborFinset u ∩ T).card = 2 := (Finset.mem_filter.mp hu).2
    have hdv : 1 ≤ (R.neighborFinset v ∩ T).card := by
      rw [Finset.mem_union] at hv
      rcases hv with h | h
      · have := (Finset.mem_filter.mp h).2; omega
      · have := (Finset.mem_filter.mp h).2; omega
    refine (hcov u (hWS huW) v (hWS hvW) huv).resolve_left ?_
    intro hRuv
    obtain ⟨t2, ht2⟩ := Finset.card_pos.mp (by omega : 0 < (R.neighborFinset v ∩ T).card)
    obtain ⟨t1, ht1, h12⟩ := exists_mem_ne (by omega : 2 ≤ (R.neighborFinset u ∩ T).card) t2
    have ht1' := Finset.mem_inter.mp ht1
    have ht2' := Finset.mem_inter.mp ht2
    exact h12 (k3_no_cross_edge hRfree hTc hT (hWT_disj u huW) (hWT_disj v hvW) hRuv
      ht1'.2 ht2'.2 ((SimpleGraph.mem_neighborFinset R u t1).mp ht1'.1)
      ((SimpleGraph.mem_neighborFinset R v t2).mp ht2'.1))
  have hRule2 : ∀ x ∈ W0, ∀ u ∈ W2, ∀ v ∈ W2, u ≠ v → ¬ (R.Adj x u ∧ R.Adj x v) := by
    intro x hx u hu v hv huv ⟨hxu, hxv⟩
    have hxW := hW0W hx
    have huW := hW2W hu
    have hvW := hW2W hv
    have hdu : (R.neighborFinset u ∩ T).card = 2 := (Finset.mem_filter.mp hu).2
    have hdv : (R.neighborFinset v ∩ T).card = 2 := (Finset.mem_filter.mp hv).2
    have hinter := card_inter_ge_of_subset (A := R.neighborFinset u ∩ T) (B := R.neighborFinset v ∩ T)
      Finset.inter_subset_right Finset.inter_subset_right
    obtain ⟨a1, ha1⟩ := Finset.card_pos.mp (by omega : 0 < ((R.neighborFinset u ∩ T) ∩ (R.neighborFinset v ∩ T)).card)
    have ha1_u := (Finset.mem_inter.mp ha1).1
    have ha1_v := (Finset.mem_inter.mp ha1).2
    obtain ⟨a2, ha2, ha21⟩ := exists_mem_ne (by omega : 2 ≤ (R.neighborFinset v ∩ T).card) a1
    have ha1T : a1 ∈ T := (Finset.mem_inter.mp ha1_u).2
    have ha2T : a2 ∈ T := (Finset.mem_inter.mp ha2).2
    have hua1 : R.Adj u a1 := (SimpleGraph.mem_neighborFinset R u a1).mp (Finset.mem_inter.mp ha1_u).1
    have hva2 : R.Adj v a2 := (SimpleGraph.mem_neighborFinset R v a2).mp (Finset.mem_inter.mp ha2).1
    have hux : u ≠ x := (R.ne_of_adj hxu).symm
    have hvx : v ≠ x := (R.ne_of_adj hxv).symm
    exact hRfree (five_cycle_of_vertices
      hux huv (fun h => hWT_disj u huW (h ▸ ha2T)) (fun h => hWT_disj u huW (h ▸ ha1T))
      hvx.symm (fun h => hWT_disj x hxW (h ▸ ha2T)) (fun h => hWT_disj x hxW (h ▸ ha1T))
      (fun h => hWT_disj v hvW (h ▸ ha2T)) (fun h => hWT_disj v hvW (h ▸ ha1T)) ha21
      hxu.symm hxv hva2 (hT a2 ha2T a1 ha1T ha21) hua1.symm)
  have hRule3 : ∀ x ∈ W0, ∀ z ∈ W, ∀ w ∈ W0 ∪ W1, z ≠ x → w ≠ x → z ≠ w → ¬ B.Adj z w := by
    intro x hx z hzW w hw hzx hwx hzw hBzw
    have hxW := hW0W hx
    have hwW : w ∈ W := by
      rw [Finset.mem_union] at hw; rcases hw with h | h; exact hW0W h; exact hW1W h
    have hdzB : 1 ≤ (B.neighborFinset z ∩ T).card := by
      have := hdegB_ge z hzW; have := hdegR_le2 z hzW; omega
    have hdwB : 2 ≤ (B.neighborFinset w ∩ T).card := by
      have h1 := hdegB_ge w hwW
      rw [Finset.mem_union] at hw
      rcases hw with h | h
      · have := (Finset.mem_filter.mp h).2; omega
      · have := (Finset.mem_filter.mp h).2; omega
    obtain ⟨t1, ht1⟩ := Finset.card_pos.mp (by omega : 0 < (B.neighborFinset z ∩ T).card)
    obtain ⟨t2, ht2, h21⟩ := exists_mem_ne hdwB t1
    have ht1T : t1 ∈ T := (Finset.mem_inter.mp ht1).2
    have ht2T : t2 ∈ T := (Finset.mem_inter.mp ht2).2
    have hzt1 : B.Adj z t1 := (SimpleGraph.mem_neighborFinset B z t1).mp (Finset.mem_inter.mp ht1).1
    have hwt2 : B.Adj w t2 := (SimpleGraph.mem_neighborFinset B w t2).mp (Finset.mem_inter.mp ht2).1
    exact hBfree (five_cycle_of_vertices
      hzw (fun h => hWT_disj z hzW (h ▸ ht2T)) hzx (fun h => hWT_disj z hzW (h ▸ ht1T))
      (fun h => hWT_disj w hwW (h ▸ ht2T)) hwx (fun h => hWT_disj w hwW (h ▸ ht1T))
      (fun (h : t2 = x) => hWT_disj x hxW (h ▸ ht2T)) h21 (fun h => hWT_disj x hxW (h ▸ ht1T))
      hBzw hwt2 (hW0_allB x hx t2 ht2T).symm (hW0_allB x hx t1 ht1T) hzt1.symm)
  have hRule4 : 3 ≤ (W0 ∪ W1).card → ∀ x ∈ W0, ∀ w ∈ W0 ∪ W1, x ≠ w → ¬ B.Adj x w := by
    intro h3 x hx w hw hxw hBxw
    have hxW := hW0W hx
    have hwW : w ∈ W := by
      rw [Finset.mem_union] at hw; rcases hw with h | h; exact hW0W h; exact hW1W h
    obtain ⟨z, hz, hzx, hzw⟩ := exists_third_mem h3 x w
    have hzW : z ∈ W := by
      rw [Finset.mem_union] at hz; rcases hz with h | h; exact hW0W h; exact hW1W h
    have hdwB : 2 ≤ (B.neighborFinset w ∩ T).card := by
      have h1 := hdegB_ge w hwW
      rw [Finset.mem_union] at hw
      rcases hw with h | h
      · have := (Finset.mem_filter.mp h).2; omega
      · have := (Finset.mem_filter.mp h).2; omega
    have hdzB : 2 ≤ (B.neighborFinset z ∩ T).card := by
      have h1 := hdegB_ge z hzW
      rw [Finset.mem_union] at hz
      rcases hz with h | h
      · have := (Finset.mem_filter.mp h).2; omega
      · have := (Finset.mem_filter.mp h).2; omega
    have hinter := card_inter_ge_of_subset (A := B.neighborFinset w ∩ T) (B := B.neighborFinset z ∩ T)
      Finset.inter_subset_right Finset.inter_subset_right
    obtain ⟨t1, ht1⟩ := Finset.card_pos.mp (by omega : 0 < ((B.neighborFinset w ∩ T) ∩ (B.neighborFinset z ∩ T)).card)
    obtain ⟨t2, ht2, h21⟩ := exists_mem_ne hdzB t1
    have ht1_w := (Finset.mem_inter.mp ht1).1
    have ht1_z := (Finset.mem_inter.mp ht1).2
    have ht1T : t1 ∈ T := (Finset.mem_inter.mp ht1_w).2
    have ht2T : t2 ∈ T := (Finset.mem_inter.mp ht2).2
    have hwt1 : B.Adj w t1 := (SimpleGraph.mem_neighborFinset B w t1).mp (Finset.mem_inter.mp ht1_w).1
    have hzt1 : B.Adj z t1 := (SimpleGraph.mem_neighborFinset B z t1).mp (Finset.mem_inter.mp ht1_z).1
    have hzt2 : B.Adj z t2 := (SimpleGraph.mem_neighborFinset B z t2).mp (Finset.mem_inter.mp ht2).1
    exact hBfree (five_cycle_of_vertices
      hxw (fun h => hWT_disj x hxW (h ▸ ht1T)) hzx.symm (fun h => hWT_disj x hxW (h ▸ ht2T))
      (fun h => hWT_disj w hwW (h ▸ ht1T)) hzw.symm (fun h => hWT_disj w hwW (h ▸ ht2T))
      (fun (h : t1 = z) => hWT_disj z hzW (h ▸ ht1T)) h21.symm (fun h => hWT_disj z hzW (h ▸ ht2T))
      hBxw hwt1 hzt1.symm hzt2 (hW0_allB x hx t2 ht2T).symm)
  have hW2_le3 : W2.card ≤ 3 := by
    by_contra hgt
    push Not at hgt
    refine hnoB4 W2 (hW2W.trans hWS) (by omega) ?_
    intro u hu v hv huv
    exact hRule1 u hu v (Finset.mem_union_left W1 hv) huv
  interval_cases hW2c : W2.card
  · -- Case |W2| = 0, so W = W1 ∪ W0 (size 4)
    have hW01c : (W0 ∪ W1).card = 4 := by
      rw [Finset.card_union_of_disjoint hdisj10.symm]; omega
    by_cases hW0ne : W0.Nonempty
    · -- Pick x ∈ W0: every edge in W = W0 ∪ W1 is Red (Rules 3 & 4) -> W is R-K4!
      obtain ⟨x, hx0⟩ := hW0ne
      refine hnoR4 W hWS hWc ?_
      intro u hu v hv huv
      have hu01 : u ∈ W0 ∪ W1 := by
        rw [← hWpart, Finset.mem_union] at hu
        rcases hu with h2 | h10
        · exfalso; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hW2c; exact hW2c u h2
        · rwa [Finset.union_comm]
      have hv01 : v ∈ W0 ∪ W1 := by
        rw [← hWpart, Finset.mem_union] at hv
        rcases hv with h2 | h10
        · exfalso; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hW2c; exact hW2c v h2
        · rwa [Finset.union_comm]
      refine (hcov u (hWS hu) v (hWS hv) huv).resolve_right ?_
      by_cases hux : u = x
      · subst u; exact hRule4 (by omega) x hx0 v hv01 huv
      · by_cases hvx : v = x
        · subst v; intro hB; exact hRule4 (by omega) x hx0 u hu01 huv.symm hB.symm
        · exact hRule3 x hx0 u hu v hv01 hux hvx huv
    · -- W0 = ∅ and W2 = ∅, so W = W1 (every w ∈ W has unique R-nbr r(w) ∈ T and 2 B-nbrs in T)
      rw [Finset.not_nonempty_iff_eq_empty] at hW0ne
      have hW1c : W1.card = 4 := by rw [hW0ne] at hWsum; simp at hWsum; omega
      have hW_eq_W1 : W = W1 := (Finset.eq_of_subset_of_card_le hW1W (by omega)).symm
      let F := fun t => W.filter (fun w => R.Adj w t)
      have hF_cover : ∀ w ∈ W, ∃ t ∈ T, w ∈ F t := by
        intro w hw
        have hw1 : w ∈ W1 := hW_eq_W1 ▸ hw
        have hd1 : (R.neighborFinset w ∩ T).card = 1 := (Finset.mem_filter.mp hw1).2
        obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < (R.neighborFinset w ∩ T).card)
        have ht' := Finset.mem_inter.mp ht
        exact ⟨t, ht'.2, Finset.mem_filter.mpr ⟨hw, (SimpleGraph.mem_neighborFinset R w t).mp ht'.1⟩⟩
      have hF_uniq : ∀ w ∈ W, ∀ t1 ∈ T, ∀ t2 ∈ T, w ∈ F t1 → w ∈ F t2 → t1 = t2 := by
        intro w hw t1 ht1 t2 ht2 h1 h2
        have hw1 : w ∈ W1 := hW_eq_W1 ▸ hw
        have hd1 : (R.neighborFinset w ∩ T).card = 1 := (Finset.mem_filter.mp hw1).2
        have hm1 : t1 ∈ R.neighborFinset w ∩ T :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset R w t1).mpr (Finset.mem_filter.mp h1).2, ht1⟩
        have hm2 : t2 ∈ R.neighborFinset w ∩ T :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset R w t2).mpr (Finset.mem_filter.mp h2).2, ht2⟩
        exact Finset.card_le_one.mp (by omega : (R.neighborFinset w ∩ T).card ≤ 1) t1 hm1 t2 hm2
      have hF_B_other : ∀ t ∈ T, ∀ w ∈ F t, ∀ t' ∈ T, t' ≠ t → B.Adj w t' := by
        intro t ht w hw t' ht' hne
        have hwW := (Finset.mem_filter.mp hw).1
        have hnotR : ¬ R.Adj w t' := fun hR =>
          hne (hF_uniq w hwW t' ht' t ht (Finset.mem_filter.mpr ⟨hwW, hR⟩) hw)
        exact (hcov w (hWS hwW) t' (hTS ht') (fun h => hWT_disj w hwW (h ▸ ht'))).resolve_left hnotR
      have hdiff_B : ∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≠ t2 → ∀ u ∈ F t1, ∀ v ∈ F t2, B.Adj u v := by
        intro t1 ht1 t2 ht2 h12 u hu v hv
        have huW := (Finset.mem_filter.mp hu).1
        have hvW := (Finset.mem_filter.mp hv).1
        have huv : u ≠ v := fun h => h12 (hF_uniq u huW t1 ht1 t2 ht2 hu (h ▸ hv))
        refine (hcov u (hWS huW) v (hWS hvW) huv).resolve_left ?_
        intro hRuv
        exact h12 (k3_no_cross_edge hRfree hTc hT (hWT_disj u huW) (hWT_disj v hvW) hRuv
          ht1 ht2 (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2)
      have hF_le2 : ∀ t ∈ T, (F t).card ≤ 2 := by
        intro t ht
        by_contra hgt
        push Not at hgt
        have hnoB : ∀ u ∈ F t, ∀ v ∈ F t, ¬ B.Adj u v := by
          intro u hu v hv hBuv
          have huv := B.ne_of_adj hBuv
          obtain ⟨x, hx, hxu, hxv⟩ := exists_third_mem (by omega : 3 ≤ (F t).card) u v
          obtain ⟨b, hbT, c, hcT, hbt, hct, hbc⟩ := exists_two_mem_ne (by omega : 3 ≤ T.card) t
          have huW := (Finset.mem_filter.mp hu).1
          have hvW := (Finset.mem_filter.mp hv).1
          have hxW := (Finset.mem_filter.mp hx).1
          exact hBfree (five_cycle_of_vertices
            huv (fun h => hWT_disj u huW (h ▸ hbT)) hxu.symm (fun h => hWT_disj u huW (h ▸ hcT))
            (fun h => hWT_disj v hvW (h ▸ hbT)) hxv.symm (fun h => hWT_disj v hvW (h ▸ hcT))
            (fun (h : b = x) => hWT_disj x hxW (h ▸ hbT)) hbc (fun h => hWT_disj x hxW (h ▸ hcT))
            hBuv (hF_B_other t ht v hv b hbT hbt) (hF_B_other t ht x hx b hbT hbt).symm
            (hF_B_other t ht x hx c hcT hct) (hF_B_other t ht u hu c hcT hct).symm)
        obtain ⟨U, hUF, hUc⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ (F t).card)
        have htU : t ∉ U := fun h => hWT_disj t (Finset.mem_filter.mp (hUF h)).1 ht
        refine hnoR4 (insert t U) (Finset.insert_subset (hTS ht) (fun x hx => hWS (Finset.mem_filter.mp (hUF hx)).1))
          (by rw [Finset.card_insert_of_notMem htU, hUc]) ?_
        intro u hu v hv huv
        simp only [Finset.mem_insert] at hu hv
        rcases hu with rfl | huU <;> rcases hv with rfl | hvU
        · exact False.elim (huv rfl)
        · exact (Finset.mem_filter.mp (hUF hvU)).2.symm
        · exact (Finset.mem_filter.mp (hUF huU)).2
        · exact (hcov u (hWS (Finset.mem_filter.mp (hUF huU)).1) v
            (hWS (Finset.mem_filter.mp (hUF hvU)).1) huv).resolve_right (hnoB u (hUF huU) v (hUF hvU))
      obtain ⟨a, b, c, hab, hac, hbc, hTeq⟩ := Finset.card_eq_three.mp hTc
      have haT : a ∈ T := by rw [hTeq]; simp
      have hbT : b ∈ T := by rw [hTeq]; simp
      have hcT : c ∈ T := by rw [hTeq]; simp
      have hFsum : (F a).card + (F b).card + (F c).card = 4 := by
        have hunion : F a ∪ (F b ∪ F c) = W := by
          ext w
          simp only [Finset.mem_union]
          constructor
          · rintro (h | h | h) <;> exact (Finset.mem_filter.mp h).1
          · intro hw
            obtain ⟨t, htT, hwt⟩ := hF_cover w hw
            rw [hTeq] at htT
            simp only [Finset.mem_insert, Finset.mem_singleton] at htT
            rcases htT with rfl | rfl | rfl
            · exact Or.inl hwt
            · exact Or.inr (Or.inl hwt)
            · exact Or.inr (Or.inr hwt)
        have hd_ab : Disjoint (F a) (F b) := by
          rw [Finset.disjoint_left]; intro w ha' hb'
          exact hab (hF_uniq w (Finset.mem_filter.mp ha').1 a haT b hbT ha' hb')
        have hd_ac : Disjoint (F a) (F c) := by
          rw [Finset.disjoint_left]; intro w ha' hc'
          exact hac (hF_uniq w (Finset.mem_filter.mp ha').1 a haT c hcT ha' hc')
        have hd_bc : Disjoint (F b) (F c) := by
          rw [Finset.disjoint_left]; intro w hb' hc'
          exact hbc (hF_uniq w (Finset.mem_filter.mp hb').1 b hbT c hcT hb' hc')
        have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd_ab, hd_ac⟩)
        have h2 := Finset.card_union_of_disjoint hd_bc
        rw [hunion, hWc] at h1
        omega
      have hsolve : ∀ t1 t2 t3 : V, t1 ∈ T → t2 ∈ T → t3 ∈ T →
          t1 ≠ t2 → t1 ≠ t3 → t2 ≠ t3 →
          (F t1).card = 2 → (F t2).card + (F t3).card = 2 → False := by
        intro t1 t2 t3 h1 h2 h3 h12 h13 h23 hc1 hsum23
        obtain ⟨u1, u2, hu12, hF1eq⟩ := Finset.card_eq_two.mp hc1
        have hu1 : u1 ∈ F t1 := by rw [hF1eq]; simp
        have hu2 : u2 ∈ F t1 := by rw [hF1eq]; simp
        have hu1W := (Finset.mem_filter.mp hu1).1
        have hu2W := (Finset.mem_filter.mp hu2).1
        by_cases hc2 : (F t2).card = 2
        · obtain ⟨v1, v2, hv12, hF2eq⟩ := Finset.card_eq_two.mp hc2
          have hv1 : v1 ∈ F t2 := by rw [hF2eq]; simp
          have hv2 : v2 ∈ F t2 := by rw [hF2eq]; simp
          have hv1W := (Finset.mem_filter.mp hv1).1
          have hv2W := (Finset.mem_filter.mp hv2).1
          have hne_uv : ∀ u ∈ F t1, ∀ v ∈ F t2, u ≠ v := fun u hu v hv h =>
            h12 (hF_uniq u (Finset.mem_filter.mp hu).1 t1 h1 t2 h2 hu (h ▸ hv))
          exact hBfree (five_cycle_of_vertices
            (hne_uv u1 hu1 v1 hv1) hu12 (hne_uv u1 hu1 v2 hv2) (fun h => hWT_disj u1 hu1W (h ▸ h3))
            (hne_uv u2 hu2 v1 hv1).symm hv12 (fun h => hWT_disj v1 hv1W (h ▸ h3))
            (hne_uv u2 hu2 v2 hv2) (fun h => hWT_disj u2 hu2W (h ▸ h3)) (fun h => hWT_disj v2 hv2W (h ▸ h3))
            (hdiff_B t1 h1 t2 h2 h12 u1 hu1 v1 hv1)
            (hdiff_B t1 h1 t2 h2 h12 u2 hu2 v1 hv1).symm
            (hdiff_B t1 h1 t2 h2 h12 u2 hu2 v2 hv2)
            (hF_B_other t2 h2 v2 hv2 t3 h3 h23.symm)
            (hF_B_other t1 h1 u1 hu1 t3 h3 h13.symm).symm)
        · by_cases hc3 : (F t3).card = 2
          · obtain ⟨v1, v2, hv12, hF3eq⟩ := Finset.card_eq_two.mp hc3
            have hv1 : v1 ∈ F t3 := by rw [hF3eq]; simp
            have hv2 : v2 ∈ F t3 := by rw [hF3eq]; simp
            have hv1W := (Finset.mem_filter.mp hv1).1
            have hv2W := (Finset.mem_filter.mp hv2).1
            have hne_uv : ∀ u ∈ F t1, ∀ v ∈ F t3, u ≠ v := fun u hu v hv h =>
              h13 (hF_uniq u (Finset.mem_filter.mp hu).1 t1 h1 t3 h3 hu (h ▸ hv))
            exact hBfree (five_cycle_of_vertices
              (hne_uv u1 hu1 v1 hv1) hu12 (hne_uv u1 hu1 v2 hv2) (fun h => hWT_disj u1 hu1W (h ▸ h2))
              (hne_uv u2 hu2 v1 hv1).symm hv12 (fun h => hWT_disj v1 hv1W (h ▸ h2))
              (hne_uv u2 hu2 v2 hv2) (fun h => hWT_disj u2 hu2W (h ▸ h2)) (fun h => hWT_disj v2 hv2W (h ▸ h2))
              (hdiff_B t1 h1 t3 h3 h13 u1 hu1 v1 hv1)
              (hdiff_B t1 h1 t3 h3 h13 u2 hu2 v1 hv1).symm
              (hdiff_B t1 h1 t3 h3 h13 u2 hu2 v2 hv2)
              (hF_B_other t3 h3 v2 hv2 t2 h2 h23)
              (hF_B_other t1 h1 u1 hu1 t2 h2 h12.symm).symm)
          · -- (2, 1, 1): pick v ∈ F t2, w ∈ F t3 -> u1 - v - u2 - w - t2 - u1 is Blue C5!
            obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (F t2).card)
            obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (F t3).card)
            have hvW := (Finset.mem_filter.mp hv).1
            have hwW := (Finset.mem_filter.mp hw).1
            have hu1v : u1 ≠ v := fun h => h12 (hF_uniq u1 hu1W t1 h1 t2 h2 hu1 (h ▸ hv))
            have hu2v : u2 ≠ v := fun h => h12 (hF_uniq u2 hu2W t1 h1 t2 h2 hu2 (h ▸ hv))
            have hu1w : u1 ≠ w := fun h => h13 (hF_uniq u1 hu1W t1 h1 t3 h3 hu1 (h ▸ hw))
            have hu2w : u2 ≠ w := fun h => h13 (hF_uniq u2 hu2W t1 h1 t3 h3 hu2 (h ▸ hw))
            have hvw : v ≠ w := fun h => h23 (hF_uniq v hvW t2 h2 t3 h3 hv (h ▸ hw))
            exact hBfree (five_cycle_of_vertices
              hu1v hu12 hu1w (fun h => hWT_disj u1 hu1W (h ▸ h2))
              hu2v.symm hvw (fun h => hWT_disj v hvW (h ▸ h2))
              hu2w (fun h => hWT_disj u2 hu2W (h ▸ h2)) (fun h => hWT_disj w hwW (h ▸ h2))
              (hdiff_B t1 h1 t2 h2 h12 u1 hu1 v hv)
              (hdiff_B t1 h1 t2 h2 h12 u2 hu2 v hv).symm
              (hdiff_B t1 h1 t3 h3 h13 u2 hu2 w hw)
              (hF_B_other t3 h3 w hw t2 h2 h23)
              (hF_B_other t1 h1 u1 hu1 t2 h2 h12.symm).symm)
      have ha_le := hF_le2 a haT
      have hb_le := hF_le2 b hbT
      have hc_le := hF_le2 c hcT
      by_cases hfa : (F a).card = 2
      · exact hsolve a b c haT hbT hcT hab hac hbc hfa (by omega)
      · by_cases hfb : (F b).card = 2
        · exact hsolve b a c hbT haT hcT hab.symm hbc hac hfb (by omega)
        · exact hsolve c a b hcT haT hbT hac.symm hbc.symm hab (by omega) (by omega)
  · -- Case |W2| = 1: W2 = {u}, |W0 ∪ W1| = 3
    obtain ⟨u, hW2eq⟩ := Finset.card_eq_one.mp hW2c
    have hu2 : u ∈ W2 := by rw [hW2eq]; simp
    have huW : u ∈ W := hW2W hu2
    have hW01c : (W0 ∪ W1).card = 3 := by
      rw [Finset.card_union_of_disjoint hdisj10.symm]; omega
    by_cases hW0ne : W0.Nonempty
    · obtain ⟨x, hx0⟩ := hW0ne
      by_cases hW1ne : W1.Nonempty
      · obtain ⟨y, hy1⟩ := hW1ne
        have huy : u ≠ y := fun h => Finset.disjoint_left.mp hdisj21 hu2 (h ▸ hy1)
        have hux : u ≠ x := fun h => Finset.disjoint_left.mp hdisj20 hu2 (h ▸ hx0)
        have hyx : y ≠ x := fun h => Finset.disjoint_left.mp hdisj10 hy1 (h ▸ hx0)
        exact hRule3 x hx0 u huW y (Finset.mem_union_right W0 hy1) hux hyx huy
          (hRule1 u hu2 y (Finset.mem_union_right W2 hy1) huy)
      · -- W1 = ∅, so W0 has size 3! Rules 3 & 4 force W = {u} ∪ W0 to be an R-K4!
        rw [Finset.not_nonempty_iff_eq_empty] at hW1ne
        have hW0c : W0.card = 3 := by rw [hW1ne] at hWsum; simp at hWsum; omega
        refine hnoR4 W hWS hWc ?_
        intro a ha b hb hab
        refine (hcov a (hWS ha) b (hWS hb) hab).resolve_right ?_
        have hmemW : ∀ z ∈ W, z = u ∨ z ∈ W0 := by
          intro z hz
          rw [← hWpart, hW2eq, hW1ne] at hz
          simpa using hz
        rcases hmemW a ha with hau | ha0 <;> rcases hmemW b hb with hbu | hb0
        · exact False.elim (hab (hau.trans hbu.symm))
        · rw [hau] at hab ⊢
          obtain ⟨x', hx'0, hx'b⟩ := exists_mem_ne (by omega : 2 ≤ W0.card) b
          have hux' : u ≠ x' := fun h => Finset.disjoint_left.mp hdisj20 hu2 (h ▸ hx'0)
          exact hRule3 x' hx'0 u huW b (Finset.mem_union_left W1 hb0) hux' hx'b.symm hab
        · rw [hbu] at hab ⊢
          obtain ⟨x', hx'0, hx'a⟩ := exists_mem_ne (by omega : 2 ≤ W0.card) a
          have hux' : u ≠ x' := fun h => Finset.disjoint_left.mp hdisj20 hu2 (h ▸ hx'0)
          intro hB
          exact hRule3 x' hx'0 u huW a (Finset.mem_union_left W1 ha0) hux' hx'a.symm hab.symm hB.symm
        · exact hRule4 (by omega) a ha0 b (Finset.mem_union_left W1 hb0) hab
    · -- W0 = ∅, W2 = {u}, W1 = {x, y, z}
      rw [Finset.not_nonempty_iff_eq_empty] at hW0ne
      have hW1c : W1.card = 3 := by rw [hW0ne] at hWsum; simp at hWsum; omega
      obtain ⟨x, y, z, hxy, hxz, hyz, hW1eq⟩ := Finset.card_eq_three.mp hW1c
      have hx1 : x ∈ W1 := by rw [hW1eq]; simp
      have hy1 : y ∈ W1 := by rw [hW1eq]; simp
      have hz1 : z ∈ W1 := by rw [hW1eq]; simp
      have hux : u ≠ x := fun h => Finset.disjoint_left.mp hdisj21 hu2 (h ▸ hx1)
      have huy : u ≠ y := fun h => Finset.disjoint_left.mp hdisj21 hu2 (h ▸ hy1)
      have huz : u ≠ z := fun h => Finset.disjoint_left.mp hdisj21 hu2 (h ▸ hz1)
      have hBux : B.Adj u x := hRule1 u hu2 x (Finset.mem_union_right W2 hx1) hux
      have hBuy : B.Adj u y := hRule1 u hu2 y (Finset.mem_union_right W2 hy1) huy
      have hBuz : B.Adj u z := hRule1 u hu2 z (Finset.mem_union_right W2 hz1) huz
      have hnoB_W1 : ∀ a ∈ W1, ∀ b ∈ W1, ¬ B.Adj a b := by
        intro a ha b hb hBab
        have hab := B.ne_of_adj hBab
        obtain ⟨c, hc, hca, hcb⟩ := exists_third_mem (by omega : 3 ≤ W1.card) a b
        have haW := hW1W ha; have hbW := hW1W hb; have hcW := hW1W hc
        have hdb : 2 ≤ (B.neighborFinset b ∩ T).card := by
          have := hdegB_ge b hbW; have := (Finset.mem_filter.mp hb).2; omega
        have hdc : 2 ≤ (B.neighborFinset c ∩ T).card := by
          have := hdegB_ge c hcW; have := (Finset.mem_filter.mp hc).2; omega
        have hinter := card_inter_ge_of_subset (A := B.neighborFinset b ∩ T) (B := B.neighborFinset c ∩ T)
          Finset.inter_subset_right Finset.inter_subset_right
        obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < ((B.neighborFinset b ∩ T) ∩ (B.neighborFinset c ∩ T)).card)
        have ht_b := (Finset.mem_inter.mp ht).1
        have ht_c := (Finset.mem_inter.mp ht).2
        have htT : t ∈ T := (Finset.mem_inter.mp ht_b).2
        have hbt : B.Adj b t := (SimpleGraph.mem_neighborFinset B b t).mp (Finset.mem_inter.mp ht_b).1
        have hct : B.Adj c t := (SimpleGraph.mem_neighborFinset B c t).mp (Finset.mem_inter.mp ht_c).1
        have hua : u ≠ a := fun h => Finset.disjoint_left.mp hdisj21 hu2 (h ▸ ha)
        have hub : u ≠ b := fun h => Finset.disjoint_left.mp hdisj21 hu2 (h ▸ hb)
        have huc : u ≠ c := fun h => Finset.disjoint_left.mp hdisj21 hu2 (h ▸ hc)
        exact hBfree (five_cycle_of_vertices
          huc (fun h => hWT_disj u huW (h ▸ htT)) hub hua
          (fun h => hWT_disj c hcW (h ▸ htT)) hcb hca
          (fun (h : t = b) => hWT_disj b hbW (h ▸ htT)) (fun (h : t = a) => hWT_disj a haW (h ▸ htT)) hab.symm
          (hRule1 u hu2 c (Finset.mem_union_right W2 hc) huc) hct hbt.symm hBab.symm
          (hRule1 u hu2 a (Finset.mem_union_right W2 ha) hua).symm)
      have hW1_Rcliq : IsCliqueOn R W1 := fun a ha b hb hab =>
        (hcov a (hWS (hW1W ha)) b (hWS (hW1W hb)) hab).resolve_right (hnoB_W1 a ha b hb)
      have hdx1 : (R.neighborFinset x ∩ T).card = 1 := (Finset.mem_filter.mp hx1).2
      obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < (R.neighborFinset x ∩ T).card)
      have ha0T : a0 ∈ T := (Finset.mem_inter.mp ha0).2
      have hxa0 : R.Adj x a0 := (SimpleGraph.mem_neighborFinset R x a0).mp (Finset.mem_inter.mp ha0).1
      have hall_a0 : ∀ w ∈ W1, R.Adj w a0 := by
        intro w hw
        by_cases hwx : w = x
        · subst w; exact hxa0
        · have hdw1 : (R.neighborFinset w ∩ T).card = 1 := (Finset.mem_filter.mp hw).2
          obtain ⟨a1, ha1⟩ := Finset.card_pos.mp (by omega : 0 < (R.neighborFinset w ∩ T).card)
          have ha1T : a1 ∈ T := (Finset.mem_inter.mp ha1).2
          have hwa1 : R.Adj w a1 := (SimpleGraph.mem_neighborFinset R w a1).mp (Finset.mem_inter.mp ha1).1
          have heq := k3_no_cross_edge hRfree hTc hT (hWT_disj w (hW1W hw)) (hWT_disj x (hW1W hx1))
            (hW1_Rcliq w hw x hx1 hwx) ha1T ha0T hwa1 hxa0
          rwa [← heq]
      have ha0_not_W1 : a0 ∉ W1 := fun h => hWT_disj a0 (hW1W h) ha0T
      refine hnoR4 (insert a0 W1) (Finset.insert_subset (hTS ha0T) (hW1W.trans hWS))
        (by rw [Finset.card_insert_of_notMem ha0_not_W1, hW1c]) ?_
      intro a ha b hb hab
      simp only [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha1 <;> rcases hb with rfl | hb1
      · exact False.elim (hab rfl)
      · exact (hall_a0 b hb1).symm
      · exact hall_a0 a ha1
      · exact hW1_Rcliq a ha1 b hb1 hab
  · -- Case |W2| = 2: W2 = {u, v}, W0 ∪ W1 = {x, y}
    obtain ⟨u, v, huv, hW2eq⟩ := Finset.card_eq_two.mp hW2c
    have hu2 : u ∈ W2 := by rw [hW2eq]; simp
    have hv2 : v ∈ W2 := by rw [hW2eq]; simp
    have huW := hW2W hu2; have hvW := hW2W hv2
    have hBuv : B.Adj u v := hRule1 u hu2 v (Finset.mem_union_left W1 hv2) huv
    have hW01c : (W0 ∪ W1).card = 2 := by
      rw [Finset.card_union_of_disjoint hdisj10.symm]; omega
    obtain ⟨x, y, hxy, hW01eq⟩ := Finset.card_eq_two.mp hW01c
    have hx01 : x ∈ W0 ∪ W1 := by rw [hW01eq]; simp
    have hy01 : y ∈ W0 ∪ W1 := by rw [hW01eq]; simp
    have hxW : x ∈ W := by rw [Finset.mem_union] at hx01; rcases hx01 with h | h; exact hW0W h; exact hW1W h
    have hyW : y ∈ W := by rw [Finset.mem_union] at hy01; rcases hy01 with h | h; exact hW0W h; exact hW1W h
    have hux : u ≠ x := fun h => by
      rw [Finset.mem_union] at hx01; rcases hx01 with h0 | h1
      · exact Finset.disjoint_left.mp hdisj20 hu2 (h ▸ h0)
      · exact Finset.disjoint_left.mp hdisj21 hu2 (h ▸ h1)
    have huy : u ≠ y := fun h => by
      rw [Finset.mem_union] at hy01; rcases hy01 with h0 | h1
      · exact Finset.disjoint_left.mp hdisj20 hu2 (h ▸ h0)
      · exact Finset.disjoint_left.mp hdisj21 hu2 (h ▸ h1)
    have hvx : v ≠ x := fun h => by
      rw [Finset.mem_union] at hx01; rcases hx01 with h0 | h1
      · exact Finset.disjoint_left.mp hdisj20 hv2 (h ▸ h0)
      · exact Finset.disjoint_left.mp hdisj21 hv2 (h ▸ h1)
    have hvy : v ≠ y := fun h => by
      rw [Finset.mem_union] at hy01; rcases hy01 with h0 | h1
      · exact Finset.disjoint_left.mp hdisj20 hv2 (h ▸ h0)
      · exact Finset.disjoint_left.mp hdisj21 hv2 (h ▸ h1)
    by_cases hboth1 : x ∈ W1 ∧ y ∈ W1
    · rcases hboth1 with ⟨hx1, hy1⟩
      have hdxB : 2 ≤ (B.neighborFinset x ∩ T).card := by
        have := hdegB_ge x hxW; have := (Finset.mem_filter.mp hx1).2; omega
      have hdyB : 2 ≤ (B.neighborFinset y ∩ T).card := by
        have := hdegB_ge y hyW; have := (Finset.mem_filter.mp hy1).2; omega
      have hinter := card_inter_ge_of_subset (A := B.neighborFinset x ∩ T) (B := B.neighborFinset y ∩ T)
        Finset.inter_subset_right Finset.inter_subset_right
      obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < ((B.neighborFinset x ∩ T) ∩ (B.neighborFinset y ∩ T)).card)
      have ht_x := (Finset.mem_inter.mp ht).1
      have ht_y := (Finset.mem_inter.mp ht).2
      have htT : t ∈ T := (Finset.mem_inter.mp ht_x).2
      have hxt : B.Adj x t := (SimpleGraph.mem_neighborFinset B x t).mp (Finset.mem_inter.mp ht_x).1
      have hyt : B.Adj y t := (SimpleGraph.mem_neighborFinset B y t).mp (Finset.mem_inter.mp ht_y).1
      exact hBfree (five_cycle_of_vertices
        huv huy (fun h => hWT_disj u huW (h ▸ htT)) hux
        hvy (fun h => hWT_disj v hvW (h ▸ htT)) hvx
        (fun h => hWT_disj y hyW (h ▸ htT)) hxy.symm (fun (h : t = x) => hWT_disj x hxW (h ▸ htT))
        hBuv (hRule1 v hv2 y (Finset.mem_union_right W2 hy1) hvy) hyt hxt.symm
        (hRule1 u hu2 x (Finset.mem_union_right W2 hx1) hux).symm)
    · -- At least one of x, y is in W0; handle symmetrically
      have hone0 : ∀ a b : V, a ∈ W0 → b ∈ W0 ∪ W1 → a ≠ b →
          u ≠ a → u ≠ b → v ≠ a → v ≠ b → False := by
        intro a b ha0 hb01 hab hua hub hva hvb
        have haW := hW0W ha0
        have hbW : b ∈ W := by rw [Finset.mem_union] at hb01; rcases hb01 with h | h; exact hW0W h; exact hW1W h
        have haB : B.Adj a u ∨ B.Adj a v := by
          by_contra hno
          push Not at hno
          have hRu := (hcov a (hWS haW) u (hWS huW) hua.symm).resolve_right hno.1
          have hRv := (hcov a (hWS haW) v (hWS hvW) hva.symm).resolve_right hno.2
          exact hRule2 a ha0 u hu2 v hv2 huv ⟨hRu, hRv⟩
        have hstep : ∀ p q : V, p ∈ W2 → q ∈ W2 → p ≠ q → B.Adj p q →
            p ≠ a → p ≠ b → q ≠ a → q ≠ b → B.Adj a p → False := by
          intro p q hp2 hq2 hpq hBpq hpa hpb hqa hqb hBap
          have hpW := hW2W hp2; have hqW := hW2W hq2
          rw [Finset.mem_union] at hb01
          rcases hb01 with hb0 | hb1
          · -- b ∈ W0 too: by Rule 2, b has B.Adj b q ∨ B.Adj b p
            have hbB : B.Adj b q ∨ B.Adj b p := by
              by_contra hno
              push Not at hno
              have hRq := (hcov b (hWS hbW) q (hWS hqW) hqb.symm).resolve_right hno.1
              have hRp := (hcov b (hWS hbW) p (hWS hpW) hpb.symm).resolve_right hno.2
              exact hRule2 b hb0 p hp2 q hq2 hpq ⟨hRp, hRq⟩
            rcases hbB with hBbq | hBbp
            · -- a - p - q - b - t - a is Blue C5 for any t ∈ T
              obtain ⟨t, htT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
              exact hBfree (five_cycle_of_vertices
                hpa.symm hqa.symm hab (fun h => hWT_disj a haW (h ▸ htT))
                hpq hpb (fun h => hWT_disj p hpW (h ▸ htT))
                hqb (fun h => hWT_disj q hqW (h ▸ htT)) (fun h => hWT_disj b hbW (h ▸ htT))
                hBap hBpq hBbq.symm (hW0_allB b hb0 t htT) (hW0_allB a ha0 t htT).symm)
            · -- p - t1 - a - t2 - b - p is Blue C5!
              have hdpB : 1 ≤ (B.neighborFinset p ∩ T).card := by
                have := hdegB_ge p hpW; have := (Finset.mem_filter.mp hp2).2; omega
              obtain ⟨t1, ht1⟩ := Finset.card_pos.mp (by omega : 0 < (B.neighborFinset p ∩ T).card)
              have ht1T : t1 ∈ T := (Finset.mem_inter.mp ht1).2
              have hpt1 : B.Adj p t1 := (SimpleGraph.mem_neighborFinset B p t1).mp (Finset.mem_inter.mp ht1).1
              obtain ⟨t2, ht2T, ht21⟩ := exists_mem_ne (by omega : 2 ≤ T.card) t1
              exact hBfree (five_cycle_of_vertices
                (fun (h : p = t1) => hWT_disj p hpW (h ▸ ht1T)) hpa (fun (h : p = t2) => hWT_disj p hpW (h ▸ ht2T)) hpb
                (fun (h : t1 = a) => hWT_disj a haW (h ▸ ht1T)) ht21.symm (fun (h : t1 = b) => hWT_disj b hbW (h ▸ ht1T))
                (fun (h : a = t2) => hWT_disj a haW (h ▸ ht2T)) hab (fun (h : t2 = b) => hWT_disj b hbW (h ▸ ht2T))
                hpt1 (hW0_allB a ha0 t1 ht1T).symm (hW0_allB a ha0 t2 ht2T)
                (hW0_allB b hb0 t2 ht2T).symm hBbp)
          · -- b ∈ W1: B.Adj q b (Rule 1), pick t ∈ B.neighborFinset b ∩ T -> a - p - q - b - t - a is Blue C5!
            have hdbB : 1 ≤ (B.neighborFinset b ∩ T).card := by
              have := hdegB_ge b hbW; have := (Finset.mem_filter.mp hb1).2; omega
            obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < (B.neighborFinset b ∩ T).card)
            have htT : t ∈ T := (Finset.mem_inter.mp ht).2
            have hbt : B.Adj b t := (SimpleGraph.mem_neighborFinset B b t).mp (Finset.mem_inter.mp ht).1
            exact hBfree (five_cycle_of_vertices
              hpa.symm hqa.symm hab (fun h => hWT_disj a haW (h ▸ htT))
              hpq hpb (fun h => hWT_disj p hpW (h ▸ htT))
              hqb (fun h => hWT_disj q hqW (h ▸ htT)) (fun h => hWT_disj b hbW (h ▸ htT))
              hBap hBpq (hRule1 q hq2 b (Finset.mem_union_right W2 hb1) hqb) hbt (hW0_allB a ha0 t htT).symm)
        rcases haB with hBau | hBav
        · exact hstep u v hu2 hv2 huv hBuv hua hub hva hvb hBau
        · exact hstep v u hv2 hu2 huv.symm hBuv.symm hva hvb hua hub hBav
      rw [Finset.mem_union] at hx01 hy01
      rcases hx01 with hx0 | hx1
      · exact hone0 x y hx0 (by rw [hW01eq]; simp) hxy hux huy hvx hvy
      · rcases hy01 with hy0 | hy1
        · exact hone0 y x hy0 (by rw [hW01eq]; simp) hxy.symm huy hux hvy hvx
        · exact hboth1 ⟨hx1, hy1⟩
  · -- Case |W2| = 3: W2 = {u, v, w} Blue K3, W0 ∪ W1 = {x}
    obtain ⟨u, v, w, huv, huw, hvw, hW2eq⟩ := Finset.card_eq_three.mp hW2c
    have hu2 : u ∈ W2 := by rw [hW2eq]; simp
    have hv2 : v ∈ W2 := by rw [hW2eq]; simp
    have hw2 : w ∈ W2 := by rw [hW2eq]; simp
    have huW := hW2W hu2; have hvW := hW2W hv2; have hwW := hW2W hw2
    have hW01c : (W0 ∪ W1).card = 1 := by
      rw [Finset.card_union_of_disjoint hdisj10.symm]; omega
    obtain ⟨x, hW01eq⟩ := Finset.card_eq_one.mp hW01c
    have hx01 : x ∈ W0 ∪ W1 := by rw [hW01eq]; simp
    rw [Finset.mem_union] at hx01
    rcases hx01 with hx0 | hx1
    · -- x ∈ W0: by Rule 2, x has a Blue edge to W2 (say x ~ p); remaining {q, r} in W2 give x-p-q-r-t-x!
      have hxW := hW0W hx0
      have hux : u ≠ x := fun h => Finset.disjoint_left.mp hdisj20 hu2 (h ▸ hx0)
      have hvx : v ≠ x := fun h => Finset.disjoint_left.mp hdisj20 hv2 (h ▸ hx0)
      have hwx : w ≠ x := fun h => Finset.disjoint_left.mp hdisj20 hw2 (h ▸ hx0)
      have hstep : ∀ p q r : V, p ∈ W2 → q ∈ W2 → r ∈ W2 →
          p ≠ q → p ≠ r → q ≠ r → p ≠ x → q ≠ x → r ≠ x → B.Adj x p → False := by
        intro p q r hp2 hq2 hr2 hpq hpr hqr hpx hqx hrx hBxp
        have hpW := hW2W hp2; have hqW := hW2W hq2; have hrW := hW2W hr2
        have hdrB : 1 ≤ (B.neighborFinset r ∩ T).card := by
          have := hdegB_ge r hrW; have := (Finset.mem_filter.mp hr2).2; omega
        obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < (B.neighborFinset r ∩ T).card)
        have htT : t ∈ T := (Finset.mem_inter.mp ht).2
        have hrt : B.Adj r t := (SimpleGraph.mem_neighborFinset B r t).mp (Finset.mem_inter.mp ht).1
        exact hBfree (five_cycle_of_vertices
          hpx.symm hqx.symm hrx.symm (fun h => hWT_disj x hxW (h ▸ htT))
          hpq hpr (fun h => hWT_disj p hpW (h ▸ htT))
          hqr (fun h => hWT_disj q hqW (h ▸ htT)) (fun h => hWT_disj r hrW (h ▸ htT))
          hBxp (hRule1 p hp2 q (Finset.mem_union_left W1 hq2) hpq)
          (hRule1 q hq2 r (Finset.mem_union_left W1 hr2) hqr) hrt (hW0_allB x hx0 t htT).symm)
      by_cases hBxu : B.Adj x u
      · exact hstep u v w hu2 hv2 hw2 huv huw hvw hux hvx hwx hBxu
      · by_cases hBxv : B.Adj x v
        · exact hstep v u w hv2 hu2 hw2 huv.symm hvw huw hvx hux hwx hBxv
        · have hRxu := (hcov x (hWS hxW) u (hWS huW) hux.symm).resolve_right hBxu
          have hRxv := (hcov x (hWS hxW) v (hWS hvW) hvx.symm).resolve_right hBxv
          exact hRule2 x hx0 u hu2 v hv2 huv ⟨hRxu, hRxv⟩
    · -- x ∈ W1: by Rule 1, W = W2 ∪ {x} is a Blue K4!
      refine hnoB4 W hWS hWc ?_
      intro a ha b hb hab
      have hmem : ∀ z ∈ W, z ∈ W2 ∨ z = x := by
        intro z hz
        rw [← hWpart, Finset.union_comm W1 W0, hW01eq] at hz
        simpa [or_comm] using hz
      rcases hmem a ha with ha2 | hax <;> rcases hmem b hb with hb2 | hbx
      · exact hRule1 a ha2 b (Finset.mem_union_left W1 hb2) hab
      · rw [hbx] at hab ⊢; exact hRule1 a ha2 x (Finset.mem_union_right W2 hx1) hab
      · rw [hax] at hab ⊢; exact (hRule1 b hb2 x (Finset.mem_union_right W2 hx1) hab.symm).symm
      · exact False.elim (hab (hax.trans hbx.symm))

/-- Every `C_5`-free 2-colouring of a 7-set contains a monochromatic `K_4`. -/
private lemma two_color_k7_has_k4 {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hRfree : ¬ cycleGraph 5 ⊑ R) (hBfree : ¬ cycleGraph 5 ⊑ B)
    {S : Finset V} (hSc : S.card = 7) (hcov : CoversOn R B S) :
    ∃ Q ⊆ S, Q.card = 4 ∧ (IsCliqueOn R Q ∨ IsCliqueOn B Q) := by
  obtain ⟨T, hTS, hTc, hT⟩ := ramsey_k3_k3_6 (by omega : 6 ≤ S.card) hcov
  rcases hT with hTR | hTB
  · exact two_color_k7_k4_of_k3 hRfree hBfree hSc hcov hTS hTc hTR
  · have hcov' : CoversOn B R S := fun u hu v hv huv => (hcov u hu v hv huv).symm
    obtain ⟨Q, hQS, hQc, hQ⟩ := two_color_k7_k4_of_k3 hBfree hRfree hSc hcov' hTS hTc hTB
    exact ⟨Q, hQS, hQc, hQ.symm⟩

/-- Whenever a `C_5`-free 2-colouring `(R, B)` of `S` (`|S| ≥ 7`) has an `R`-`K_4` `Q ⊆ S`,
the complement `S \ Q` is an `R`-clique! -/
private lemma two_color_k4_forces_split {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hRfree : ¬ cycleGraph 5 ⊑ R) (hBfree : ¬ cycleGraph 5 ⊑ B)
    {S Q : Finset V} (hSc : 7 ≤ S.card) (hcov : CoversOn R B S)
    (hQS : Q ⊆ S) (hQc : Q.card = 4) (hQ : IsCliqueOn R Q) :
    IsCliqueOn R (S \ Q) := by
  classical
  have hUc : 3 ≤ (S \ Q).card := by rw [Finset.card_sdiff_of_subset hQS]; omega
  have hdegB : ∀ u ∈ S \ Q, 3 ≤ (B.neighborFinset u ∩ Q).card := by
    intro u hu
    have huS : u ∈ S := Finset.sdiff_subset hu
    have huQ : u ∉ Q := (Finset.mem_sdiff.mp hu).2
    have hR1 : (R.neighborFinset u ∩ Q).card ≤ 1 := k4_ext_le_one hRfree hQc hQ huQ
    have hsub : Q \ (R.neighborFinset u ∩ Q) ⊆ B.neighborFinset u ∩ Q := by
      intro q hq
      have hq' := Finset.mem_sdiff.mp hq
      have huq : u ≠ q := fun h => huQ (h ▸ hq'.1)
      have hnotR : ¬ R.Adj u q := fun hadj =>
        hq'.2 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset R u q).mpr hadj, hq'.1⟩)
      exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset B u q).mpr ((hcov u huS q (hQS hq'.1) huq).resolve_left hnotR), hq'.1⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hQc] at h1
    omega
  intro x hx y hy hxy
  refine (hcov x (Finset.sdiff_subset hx) y (Finset.sdiff_subset hy) hxy).resolve_right ?_
  intro hBxy
  obtain ⟨z, hz, hzx, hzy⟩ := exists_third_mem hUc x y
  have hxB := hdegB x hx
  have hyB := hdegB y hy
  have hzB := hdegB z hz
  have hi_yz := card_inter_ge_of_subset (A := B.neighborFinset y ∩ Q) (B := B.neighborFinset z ∩ Q)
    Finset.inter_subset_right Finset.inter_subset_right
  have hi_xz := card_inter_ge_of_subset (A := B.neighborFinset x ∩ Q) (B := B.neighborFinset z ∩ Q)
    Finset.inter_subset_right Finset.inter_subset_right
  obtain ⟨q1, hq1⟩ := Finset.card_pos.mp (by omega : 0 < ((B.neighborFinset y ∩ Q) ∩ (B.neighborFinset z ∩ Q)).card)
  obtain ⟨q2, hq2, hq21⟩ := exists_mem_ne (by omega : 2 ≤ ((B.neighborFinset x ∩ Q) ∩ (B.neighborFinset z ∩ Q)).card) q1
  have hq1_y := (Finset.mem_inter.mp hq1).1
  have hq1_z := (Finset.mem_inter.mp hq1).2
  have hq2_x := (Finset.mem_inter.mp hq2).1
  have hq2_z := (Finset.mem_inter.mp hq2).2
  have hq1Q : q1 ∈ Q := (Finset.mem_inter.mp hq1_y).2
  have hq2Q : q2 ∈ Q := (Finset.mem_inter.mp hq2_x).2
  have hyq1 : B.Adj y q1 := (SimpleGraph.mem_neighborFinset B y q1).mp (Finset.mem_inter.mp hq1_y).1
  have hzq1 : B.Adj z q1 := (SimpleGraph.mem_neighborFinset B z q1).mp (Finset.mem_inter.mp hq1_z).1
  have hxq2 : B.Adj x q2 := (SimpleGraph.mem_neighborFinset B x q2).mp (Finset.mem_inter.mp hq2_x).1
  have hzq2 : B.Adj z q2 := (SimpleGraph.mem_neighborFinset B z q2).mp (Finset.mem_inter.mp hq2_z).1
  have hxQ := (Finset.mem_sdiff.mp hx).2
  have hyQ := (Finset.mem_sdiff.mp hy).2
  have hzQ := (Finset.mem_sdiff.mp hz).2
  exact hBfree (five_cycle_of_vertices
    hxy (fun h => hxQ (h ▸ hq1Q)) hzx.symm (fun h => hxQ (h ▸ hq2Q))
    (fun h => hyQ (h ▸ hq1Q)) hzy.symm (fun h => hyQ (h ▸ hq2Q))
    (fun (h : q1 = z) => hzQ (h ▸ hq1Q)) hq21.symm (fun h => hzQ (h ▸ hq2Q))
    hBxy hyq1 hzq1.symm hzq2 hxq2.symm)

/-- Structure of a `C_5`-free 2-colouring of a 7-set `S`: one colour contains a `K_4` `X`
and a disjoint `K_3` `Y`, with all edges between `X.erase x0` and `Y` in the other colour. -/
private lemma two_color_k7_structure {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hRfree : ¬ cycleGraph 5 ⊑ R) (hBfree : ¬ cycleGraph 5 ⊑ B)
    {S : Finset V} (hSc : S.card = 7) (hcov : CoversOn R B S) :
    (∃ X Y : Finset V, X ⊆ S ∧ Y ⊆ S ∧ Disjoint X Y ∧ X ∪ Y = S ∧
      X.card = 4 ∧ Y.card = 3 ∧ IsCliqueOn R X ∧ IsCliqueOn R Y ∧
      ∃ x0 ∈ X, ∀ x ∈ X.erase x0, ∀ y ∈ Y, B.Adj x y) ∨
    (∃ X Y : Finset V, X ⊆ S ∧ Y ⊆ S ∧ Disjoint X Y ∧ X ∪ Y = S ∧
      X.card = 4 ∧ Y.card = 3 ∧ IsCliqueOn B X ∧ IsCliqueOn B Y ∧
      ∃ x0 ∈ X, ∀ x ∈ X.erase x0, ∀ y ∈ Y, R.Adj x y) := by
  classical
  have hbuild : ∀ (G1 G2 : SimpleGraph V) [DecidableRel G1.Adj] [DecidableRel G2.Adj],
      ¬ cycleGraph 5 ⊑ G1 → ¬ cycleGraph 5 ⊑ G2 → CoversOn G1 G2 S →
      ∀ X ⊆ S, X.card = 4 → IsCliqueOn G1 X →
      ∃ Y : Finset V, Y ⊆ S ∧ Disjoint X Y ∧ X ∪ Y = S ∧ Y.card = 3 ∧ IsCliqueOn G1 Y ∧
        ∃ x0 ∈ X, ∀ x ∈ X.erase x0, ∀ y ∈ Y, G2.Adj x y := by
    intro G1 G2 _ _ h1free h2free hc12 X hXS hXc hX
    let Y := S \ X
    have hYS : Y ⊆ S := Finset.sdiff_subset
    have hXY : Disjoint X Y := Finset.disjoint_sdiff
    have hXYu : X ∪ Y = S := Finset.union_sdiff_of_subset hXS
    have hYc : Y.card = 3 := by rw [Finset.card_sdiff_of_subset hXS, hSc, hXc]
    have hY : IsCliqueOn G1 Y := two_color_k4_forces_split h1free h2free (by omega) hc12 hXS hXc hX
    have hex_x0 : ∃ x0 ∈ X, ∀ x ∈ X.erase x0, ∀ y ∈ Y, ¬ G1.Adj x y := by
      by_cases hex : ∃ x0 ∈ X, ∃ y0 ∈ Y, G1.Adj x0 y0
      · rcases hex with ⟨x0, hx0, y0, hy0, he0⟩
        refine ⟨x0, hx0, fun x hx y hy he => ?_⟩
        have hxX := Finset.mem_of_mem_erase hx
        have hxx0 := Finset.ne_of_mem_erase hx
        have hx0Y : x0 ∉ Y := Finset.disjoint_left.mp hXY hx0
        have hxY : x ∉ Y := Finset.disjoint_left.mp hXY hxX
        have hy_eq : y0 = y :=
          k3_no_cross_edge h1free hYc hY hx0Y hxY (hX x0 hx0 x hxX hxx0.symm) hy0 hy he0 he
        subst y
        have hdeg : 2 ≤ (G1.neighborFinset y0 ∩ X).card := by
          have hsub : ({x0, x} : Finset V) ⊆ G1.neighborFinset y0 ∩ X := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G1 y0 z).mpr he0.symm, hx0⟩
            · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G1 y0 z).mpr he.symm, hxX⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_pair hxx0.symm] at this
          exact this
        have hle1 := k4_ext_le_one h1free hXc hX (Finset.disjoint_right.mp hXY hy0)
        omega
      · push Not at hex
        obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
        exact ⟨x0, hx0, fun x hx y hy => hex x (Finset.mem_of_mem_erase hx) y hy⟩
    obtain ⟨x0, hx0, hno1⟩ := hex_x0
    refine ⟨Y, hYS, hXY, hXYu, hYc, hY, x0, hx0, fun x hx y hy => ?_⟩
    have hxX := Finset.mem_of_mem_erase hx
    have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hXY hxX (h ▸ hy)
    exact (hc12 x (hXS hxX) y (hYS hy) hxy).resolve_left (hno1 x hx y hy)
  obtain ⟨Q, hQS, hQc, hQ⟩ := two_color_k7_has_k4 hRfree hBfree hSc hcov
  rcases hQ with hQR | hQB
  · obtain ⟨Y, hYS, hXY, hXYu, hYc, hY, x0, hx0, hB⟩ := hbuild R B hRfree hBfree hcov Q hQS hQc hQR
    exact Or.inl ⟨Q, Y, hQS, hYS, hXY, hXYu, hQc, hYc, hQR, hY, x0, hx0, hB⟩
  · have hcov' : CoversOn B R S := fun u hu v hv huv => (hcov u hu v hv huv).symm
    obtain ⟨Y, hYS, hXY, hXYu, hYc, hY, x0, hx0, hR⟩ := hbuild B R hBfree hRfree hcov' Q hQS hQc hQB
    exact Or.inr ⟨Q, Y, hQS, hYS, hXY, hXYu, hQc, hYc, hQB, hY, x0, hx0, hR⟩

/-- Structure of a `C_5`-free 2-colouring of an 8-set `S`: one colour contains two disjoint
`K_4`s `X, Y` with at most one cross-edge of that colour between them. -/
private lemma two_color_k8_structure {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hRfree : ¬ cycleGraph 5 ⊑ R) (hBfree : ¬ cycleGraph 5 ⊑ B)
    {S : Finset V} (hSc : S.card = 8) (hcov : CoversOn R B S) :
    (∃ X Y : Finset V, X ⊆ S ∧ Y ⊆ S ∧ Disjoint X Y ∧ X ∪ Y = S ∧
      X.card = 4 ∧ Y.card = 4 ∧ IsCliqueOn R X ∧ IsCliqueOn R Y ∧ crossSum R X Y ≤ 1) ∨
    (∃ X Y : Finset V, X ⊆ S ∧ Y ⊆ S ∧ Disjoint X Y ∧ X ∪ Y = S ∧
      X.card = 4 ∧ Y.card = 4 ∧ IsCliqueOn B X ∧ IsCliqueOn B Y ∧ crossSum B X Y ≤ 1) := by
  classical
  obtain ⟨w, hwS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have h7 : (S.erase w).card = 7 := by have := Finset.card_erase_add_one hwS; omega
  have hcov7 : CoversOn R B (S.erase w) := fun u hu v hv =>
    hcov u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
  obtain ⟨Q, hQ7, hQc, hQ⟩ := two_color_k7_has_k4 hRfree hBfree h7 hcov7
  have hQS : Q ⊆ S := hQ7.trans (Finset.erase_subset w S)
  let Y := S \ Q
  have hYS : Y ⊆ S := Finset.sdiff_subset
  have hQY : Disjoint Q Y := Finset.disjoint_sdiff
  have hQYu : Q ∪ Y = S := Finset.union_sdiff_of_subset hQS
  have hYc : Y.card = 4 := by rw [Finset.card_sdiff_of_subset hQS, hSc, hQc]
  rcases hQ with hQR | hQB
  · have hYR := two_color_k4_forces_split hRfree hBfree (by omega) hcov hQS hQc hQR
    exact Or.inl ⟨Q, Y, hQS, hYS, hQY, hQYu, hQc, hYc, hQR, hYR,
      k4_disjoint_cross_le_one hRfree hQY hQc hYc hQR hYR⟩
  · have hcov' : CoversOn B R S := fun u hu v hv huv => (hcov u hu v hv huv).symm
    have hYB := two_color_k4_forces_split hBfree hRfree (by omega) hcov' hQS hQc hQB
    exact Or.inr ⟨Q, Y, hQS, hYS, hQY, hQYu, hQc, hYc, hQB, hYB,
      k4_disjoint_cross_le_one hBfree hQY hQc hYc hQB hYB⟩

/-- If `X, Y` are disjoint 4-sets with `crossSum R X Y ≤ 1` and `(R, B)` covers `X ∪ Y`,
then no vertex `w ∉ X ∪ Y` can have a `B`-neighbor in `X` AND a `B`-neighbor in `Y`. -/
private lemma k44_minus_one_no_both {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hBfree : ¬ cycleGraph 5 ⊑ B) {X Y : Finset V}
    (hXY : Disjoint X Y) (hXc : X.card = 4) (hYc : Y.card = 4)
    (hcov : CoversOn R B (X ∪ Y)) (hcross : crossSum R X Y ≤ 1)
    {w : V} (hwX : w ∉ X) (hwY : w ∉ Y)
    {x1 y1 : V} (hx1 : x1 ∈ X) (hy1 : y1 ∈ Y) (hwx1 : B.Adj w x1) (hwy1 : B.Adj w y1) :
    False := by
  classical
  have hB_xy : ∀ x ∈ X, ∀ y ∈ Y, ¬ R.Adj x y → B.Adj x y := fun x hx y hy hnot =>
    (hcov x (Finset.mem_union_left Y hx) y (Finset.mem_union_right X hy)
      (fun h => Finset.disjoint_left.mp hXY hx (h ▸ hy))).resolve_left hnot
  have hex_x2 : ∃ x2 ∈ X.erase x1, (R.neighborFinset x2 ∩ Y).card = 0 := by
    by_contra hall
    push Not at hall
    have hsum : 3 ≤ crossSum R (X.erase x1) Y := by
      calc 3 = (X.erase x1).card := by rw [Finset.card_erase_of_mem hx1, hXc]
        _ = ∑ _x ∈ X.erase x1, 1 := by simp
        _ ≤ ∑ x ∈ X.erase x1, (R.neighborFinset x ∩ Y).card :=
          Finset.sum_le_sum fun x hx => by have := hall x hx; omega
    have hle := crossSum_mono_left R (Finset.erase_subset x1 X) (C := Y)
    omega
  have hex_y2 : ∃ y2 ∈ Y.erase y1, (R.neighborFinset y2 ∩ X).card = 0 := by
    by_contra hall
    push Not at hall
    have hsum : 3 ≤ crossSum R (Y.erase y1) X := by
      calc 3 = (Y.erase y1).card := by rw [Finset.card_erase_of_mem hy1, hYc]
        _ = ∑ _y ∈ Y.erase y1, 1 := by simp
        _ ≤ ∑ y ∈ Y.erase y1, (R.neighborFinset y ∩ X).card :=
          Finset.sum_le_sum fun y hy => by have := hall y hy; omega
    have hle := crossSum_mono_left R (Finset.erase_subset y1 Y) (C := X)
    rw [crossSum_comm R Y X] at hle
    omega
  obtain ⟨x2, hx2e, hx20⟩ := hex_x2
  obtain ⟨y2, hy2e, hy20⟩ := hex_y2
  have hx2 : x2 ∈ X := Finset.mem_of_mem_erase hx2e
  have h12x : x2 ≠ x1 := Finset.ne_of_mem_erase hx2e
  have hy2 : y2 ∈ Y := Finset.mem_of_mem_erase hy2e
  have h12y : y2 ≠ y1 := Finset.ne_of_mem_erase hy2e
  have hnotR_x2 : ∀ y ∈ Y, ¬ R.Adj x2 y := by
    intro y hy hadj
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hx20
    exact hx20 y (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset R x2 y).mpr hadj, hy⟩)
  have hnotR_y2 : ∀ x ∈ X, ¬ R.Adj x y2 := by
    intro x hx hadj
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hy20
    exact hy20 x (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset R y2 x).mpr hadj.symm, hx⟩)
  have hneXY : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hXY hx (h ▸ hy)
  exact hBfree (five_cycle_of_vertices
    (fun (h : w = x1) => hwX (h ▸ hx1)) (fun (h : w = y2) => hwY (h ▸ hy2))
    (fun (h : w = x2) => hwX (h ▸ hx2)) (fun (h : w = y1) => hwY (h ▸ hy1))
    (hneXY x1 hx1 y2 hy2) h12x.symm (hneXY x1 hx1 y1 hy1)
    (hneXY x2 hx2 y2 hy2).symm h12y (hneXY x2 hx2 y1 hy1)
    hwx1 (hB_xy x1 hx1 y2 hy2 (hnotR_y2 x1 hx1))
    (hB_xy x2 hx2 y2 hy2 (hnotR_x2 y2 hy2)).symm
    (hB_xy x2 hx2 y1 hy1 (hnotR_x2 y1 hy1)) hwy1.symm)

/-- `R(C_5, C_5) ≤ 9`: no 9-set can be 2-coloured without a monochromatic `C_5`. -/
private lemma ramsey_c5_2color_9 {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hRfree : ¬ cycleGraph 5 ⊑ R) (hBfree : ¬ cycleGraph 5 ⊑ B)
    {S : Finset V} (hSc : S.card = 9) (hcov : CoversOn R B S) : False := by
  classical
  obtain ⟨w, hwS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have h8 : (S.erase w).card = 8 := by have := Finset.card_erase_add_one hwS; omega
  have hcov8 : CoversOn R B (S.erase w) := fun u hu v hv =>
    hcov u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
  have hkill : ∀ (G1 G2 : SimpleGraph V) [DecidableRel G1.Adj] [DecidableRel G2.Adj],
      ¬ cycleGraph 5 ⊑ G1 → ¬ cycleGraph 5 ⊑ G2 → CoversOn G1 G2 S →
      ∀ X Y : Finset V, X ⊆ S.erase w → Y ⊆ S.erase w → Disjoint X Y → X ∪ Y = S.erase w →
      X.card = 4 → Y.card = 4 → IsCliqueOn G1 X → IsCliqueOn G1 Y → crossSum G1 X Y ≤ 1 → False := by
    intro G1 G2 _ _ h1free h2free hc12 X Y hX8 hY8 hXY hXYu hXc hYc hX hY hcross
    have hwX : w ∉ X := fun h => Finset.notMem_erase w S (hX8 h)
    have hwY : w ∉ Y := fun h => Finset.notMem_erase w S (hY8 h)
    have h1X := k4_ext_le_one h1free hXc hX hwX
    have h1Y := k4_ext_le_one h1free hYc hY hwY
    have hexX : ∃ x1 ∈ X, G2.Adj w x1 := by
      have hpos : 0 < (X \ (G1.neighborFinset w ∩ X)).card := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_right]; omega
      obtain ⟨x1, hx1⟩ := Finset.card_pos.mp hpos
      have hx1' := Finset.mem_sdiff.mp hx1
      have hnot1 : ¬ G1.Adj w x1 := fun h =>
        hx1'.2 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G1 w x1).mpr h, hx1'.1⟩)
      exact ⟨x1, hx1'.1, (hc12 w hwS x1 (Finset.mem_of_mem_erase (hX8 hx1'.1))
        (fun h => hwX (h ▸ hx1'.1))).resolve_left hnot1⟩
    have hexY : ∃ y1 ∈ Y, G2.Adj w y1 := by
      have hpos : 0 < (Y \ (G1.neighborFinset w ∩ Y)).card := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_right]; omega
      obtain ⟨y1, hy1⟩ := Finset.card_pos.mp hpos
      have hy1' := Finset.mem_sdiff.mp hy1
      have hnot1 : ¬ G1.Adj w y1 := fun h =>
        hy1'.2 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G1 w y1).mpr h, hy1'.1⟩)
      exact ⟨y1, hy1'.1, (hc12 w hwS y1 (Finset.mem_of_mem_erase (hY8 hy1'.1))
        (fun h => hwY (h ▸ hy1'.1))).resolve_left hnot1⟩
    obtain ⟨x1, hx1, hwx1⟩ := hexX
    obtain ⟨y1, hy1, hwy1⟩ := hexY
    have hcovXY : CoversOn G1 G2 (X ∪ Y) := by
      rw [hXYu]
      exact fun u hu v hv => hc12 u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
    exact k44_minus_one_no_both h2free hXY hXc hYc hcovXY hcross hwX hwY hx1 hy1 hwx1 hwy1
  rcases two_color_k8_structure hRfree hBfree h8 hcov8 with
    ⟨X, Y, hX8, hY8, hXY, hXYu, hXc, hYc, hX, hY, hcross⟩ |
    ⟨X, Y, hX8, hY8, hXY, hXYu, hXc, hYc, hX, hY, hcross⟩
  · exact hkill R B hRfree hBfree hcov X Y hX8 hY8 hXY hXYu hXc hYc hX hY hcross
  · exact hkill B R hBfree hRfree (fun u hu v hv huv => (hcov u hu v hv huv).symm)
      X Y hX8 hY8 hXY hXYu hXc hYc hX hY hcross

/- ## Section 4: Theorem A (`e(S) ≥ 3` on 9-sets) and `α(G_i) ≤ 7` on `K_17` -/

/-- Helper: given a `C_5`-free 3-colouring `(G0, G1, G2)` of `K_V`, no 9-set `S` has `edgeCount G0 S ≤ 2`. -/
private lemma k9_minus_le2_edges_ramsey {V : Type*} [Fintype V] [DecidableEq V]
    {G0 G1 G2 : SimpleGraph V} [DecidableRel G0.Adj] [DecidableRel G1.Adj] [DecidableRel G2.Adj]
    (_h0free : ¬ cycleGraph 5 ⊑ G0) (h1free : ¬ cycleGraph 5 ⊑ G1) (h2free : ¬ cycleGraph 5 ⊑ G2)
    (hcov3 : ∀ u v : V, u ≠ v → G0.Adj u v ∨ G1.Adj u v ∨ G2.Adj u v)
    {S : Finset V} (hSc : S.card = 9) : 3 ≤ edgeCount G0 S := by
  classical
  by_contra hlt
  push Not at hlt
  have hcase1 : ∀ u ∈ S, edgeCount G0 (S.erase u) = 0 → False := by
    intro u huS he0
    have hind : IsIndepOn G0 (S.erase u) := (edgeCount_eq_zero_iff G0 (S.erase u)).mp he0
    have hcov8 : CoversOn G1 G2 (S.erase u) := fun a ha b hb hab =>
      (hcov3 a b hab).resolve_left (hind a ha b hb)
    have h8 : (S.erase u).card = 8 := by have := Finset.card_erase_add_one huS; omega
    have hdu0 : (G0.neighborFinset u ∩ S.erase u).card ≤ 2 := by
      have h1 := edgeCount_insert G0 (Finset.notMem_erase u S)
      rw [Finset.insert_erase huS, he0] at h1
      omega
    have hkill : ∀ (Ga Gb : SimpleGraph V) [DecidableRel Ga.Adj] [DecidableRel Gb.Adj],
        ¬ cycleGraph 5 ⊑ Ga → ¬ cycleGraph 5 ⊑ Gb →
        (∀ a b : V, a ≠ b → G0.Adj a b ∨ Ga.Adj a b ∨ Gb.Adj a b) →
        ∀ X Y : Finset V, X ⊆ S.erase u → Y ⊆ S.erase u → Disjoint X Y → X ∪ Y = S.erase u →
        X.card = 4 → Y.card = 4 → IsCliqueOn Ga X → IsCliqueOn Ga Y → crossSum Ga X Y ≤ 1 → False := by
      intro Ga Gb _ _ hafree hbfree hc3 X Y hX8 hY8 hXY hXYu hXc hYc hX hY hcross
      have huX : u ∉ X := fun h => Finset.notMem_erase u S (hX8 h)
      have huY : u ∉ Y := fun h => Finset.notMem_erase u S (hY8 h)
      have haX := k4_ext_le_one hafree hXc hX huX
      have haY := k4_ext_le_one hafree hYc hY huY
      have h0X : (G0.neighborFinset u ∩ X).card ≤ 2 :=
        (Finset.card_le_card (inter_mono_right hX8)).trans hdu0
      have h0Y : (G0.neighborFinset u ∩ Y).card ≤ 2 :=
        (Finset.card_le_card (inter_mono_right hY8)).trans hdu0
      have hexX : ∃ x1 ∈ X, Gb.Adj u x1 := by
        have hsub : (G0.neighborFinset u ∩ X) ∪ (Ga.neighborFinset u ∩ X) ⊆ X :=
          Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
        have hcu : ((G0.neighborFinset u ∩ X) ∪ (Ga.neighborFinset u ∩ X)).card ≤ 3 :=
          (Finset.card_union_le _ _).trans (by omega)
        have hpos : 0 < (X \ ((G0.neighborFinset u ∩ X) ∪ (Ga.neighborFinset u ∩ X))).card := by
          rw [Finset.card_sdiff_of_subset hsub]; omega
        obtain ⟨x1, hx1⟩ := Finset.card_pos.mp hpos
        have hx1' := Finset.mem_sdiff.mp hx1
        have hnot0 : ¬ G0.Adj u x1 := fun h =>
          hx1'.2 (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 u x1).mpr h, hx1'.1⟩))
        have hnota : ¬ Ga.Adj u x1 := fun h =>
          hx1'.2 (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset Ga u x1).mpr h, hx1'.1⟩))
        exact ⟨x1, hx1'.1, ((hc3 u x1 (fun h => huX (h ▸ hx1'.1))).resolve_left hnot0).resolve_left hnota⟩
      have hexY : ∃ y1 ∈ Y, Gb.Adj u y1 := by
        have hsub : (G0.neighborFinset u ∩ Y) ∪ (Ga.neighborFinset u ∩ Y) ⊆ Y :=
          Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
        have hcu : ((G0.neighborFinset u ∩ Y) ∪ (Ga.neighborFinset u ∩ Y)).card ≤ 3 :=
          (Finset.card_union_le _ _).trans (by omega)
        have hpos : 0 < (Y \ ((G0.neighborFinset u ∩ Y) ∪ (Ga.neighborFinset u ∩ Y))).card := by
          rw [Finset.card_sdiff_of_subset hsub]; omega
        obtain ⟨y1, hy1⟩ := Finset.card_pos.mp hpos
        have hy1' := Finset.mem_sdiff.mp hy1
        have hnot0 : ¬ G0.Adj u y1 := fun h =>
          hy1'.2 (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 u y1).mpr h, hy1'.1⟩))
        have hnota : ¬ Ga.Adj u y1 := fun h =>
          hy1'.2 (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset Ga u y1).mpr h, hy1'.1⟩))
        exact ⟨y1, hy1'.1, ((hc3 u y1 (fun h => huY (h ▸ hy1'.1))).resolve_left hnot0).resolve_left hnota⟩
      obtain ⟨x1, hx1, hux1⟩ := hexX
      obtain ⟨y1, hy1, huy1⟩ := hexY
      have hcovXY : CoversOn Ga Gb (X ∪ Y) := by
        rw [hXYu]; exact fun a ha b hb hab => (hc3 a b hab).resolve_left (hind a ha b hb)
      exact k44_minus_one_no_both hbfree hXY hXc hYc hcovXY hcross huX huY hx1 hy1 hux1 huy1
    rcases two_color_k8_structure h1free h2free h8 hcov8 with
      ⟨X, Y, hX8, hY8, hXY, hXYu, hXc, hYc, hX, hY, hcross⟩ |
      ⟨X, Y, hX8, hY8, hXY, hXYu, hXc, hYc, hX, hY, hcross⟩
    · exact hkill G1 G2 h1free h2free hcov3 X Y hX8 hY8 hXY hXYu hXc hYc hX hY hcross
    · exact hkill G2 G1 h2free h1free (fun a b hab => by
        rcases hcov3 a b hab with h0 | h1 | h2
        · exact Or.inl h0
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h2)) X Y hX8 hY8 hXY hXYu hXc hYc hX hY hcross
  by_cases hhit : ∃ u ∈ S, edgeCount G0 (S.erase u) = 0
  · rcases hhit with ⟨u, huS, he0⟩
    exact hcase1 u huS he0
  · push Not at hhit
    have he2 : edgeCount G0 S = 2 := by
      by_contra hne2
      obtain ⟨u, huS, hmax⟩ := S.exists_max_image (fun x => (G0.neighborFinset x ∩ S).card)
        (Finset.card_pos.mp (by omega : 0 < S.card))
      have h1 := edgeCount_insert G0 (Finset.notMem_erase u S)
      rw [Finset.insert_erase huS] at h1
      have heq_nbr : G0.neighborFinset u ∩ S.erase u = G0.neighborFinset u ∩ S := by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hux, _, hxS⟩; exact ⟨hux, hxS⟩
        · rintro ⟨hux, hxS⟩; exact ⟨hux, (G0.ne_of_adj hux).symm, hxS⟩
      rw [heq_nbr] at h1
      have hpos := hhit u huS
      by_cases h0 : edgeCount G0 S = 0
      · omega
      · have h1e : edgeCount G0 S = 1 := by omega
        have hdeg : 1 ≤ (G0.neighborFinset u ∩ S).card := by
          have h2 := two_mul_edgeCount G0 S
          unfold degSum at h2
          by_contra hd0
          push Not at hd0
          have hsum0 : ∑ x ∈ S, (G0.neighborFinset x ∩ S).card = 0 :=
            Finset.sum_eq_zero fun x hx => by have := hmax x hx; omega
          omega
        omega
    have hdeg_le1 : ∀ u ∈ S, (G0.neighborFinset u ∩ S).card ≤ 1 := by
      intro u huS
      have h1 := edgeCount_insert G0 (Finset.notMem_erase u S)
      rw [Finset.insert_erase huS] at h1
      have heq_nbr : G0.neighborFinset u ∩ S.erase u = G0.neighborFinset u ∩ S := by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hux, _, hxS⟩; exact ⟨hux, hxS⟩
        · rintro ⟨hux, hxS⟩; exact ⟨hux, (G0.ne_of_adj hux).symm, hxS⟩
      rw [heq_nbr] at h1
      have := hhit u huS
      omega
    have hex1 : ∃ u1 ∈ S, ∃ v1 ∈ S, G0.Adj u1 v1 := by
      by_contra hno; push Not at hno
      have := (edgeCount_eq_zero_iff G0 S).mpr hno; omega
    obtain ⟨u1, hu1S, v1, hv1S, he1⟩ := hex1
    have hu1v1 : u1 ≠ v1 := G0.ne_of_adj he1
    have he_rem : edgeCount G0 (S.erase u1) = 1 := by
      have h1 := edgeCount_insert G0 (Finset.notMem_erase u1 S)
      rw [Finset.insert_erase hu1S] at h1
      have hge1 : 1 ≤ (G0.neighborFinset u1 ∩ S.erase u1).card :=
        Finset.card_pos.mpr ⟨v1, Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G0 u1 v1).mpr he1, Finset.mem_erase.mpr ⟨hu1v1.symm, hv1S⟩⟩⟩
      have hle1 := (Finset.card_le_card (inter_mono_right (Finset.erase_subset u1 S))).trans (hdeg_le1 u1 hu1S)
      omega
    have hex2 : ∃ u2 ∈ S.erase u1, ∃ v2 ∈ S.erase u1, G0.Adj u2 v2 := by
      by_contra hno; push Not at hno
      have := (edgeCount_eq_zero_iff G0 (S.erase u1)).mpr hno; omega
    obtain ⟨u2, hu2e, v2, hv2e, he2'⟩ := hex2
    have hu2S : u2 ∈ S := Finset.mem_of_mem_erase hu2e
    have hv2S : v2 ∈ S := Finset.mem_of_mem_erase hv2e
    have hu12 : u1 ≠ u2 := (Finset.ne_of_mem_erase hu2e).symm
    have hu2v2 : u2 ≠ v2 := G0.ne_of_adj he2'
    have hv1_ne_u2 : v1 ≠ u2 := by
      rintro rfl
      have hsub : ({u1, v2} : Finset V) ⊆ G0.neighborFinset v1 ∩ S := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 v1 z).mpr he1.symm, hu1S⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 v1 z).mpr he2', hv2S⟩
      have h12 : u1 ≠ v2 := (Finset.ne_of_mem_erase hv2e).symm
      have := Finset.card_le_card hsub; rw [Finset.card_pair h12] at this
      have := hdeg_le1 v1 hv1S; omega
    have hv1_ne_v2 : v1 ≠ v2 := by
      rintro rfl
      have hsub : ({u1, u2} : Finset V) ⊆ G0.neighborFinset v1 ∩ S := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 v1 z).mpr he1.symm, hu1S⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 v1 z).mpr he2'.symm, hu2S⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hu12] at this
      have := hdeg_le1 v1 hv1S; omega
    let I := (S.erase u1).erase u2
    have hIc : I.card = 7 := by
      have h1 := Finset.card_erase_add_one hu1S
      have h2 : I.card + 1 = (S.erase u1).card := Finset.card_erase_add_one hu2e
      omega
    have hIe0 : edgeCount G0 I = 0 := by
      have h1 := edgeCount_insert G0 (Finset.notMem_erase u2 (S.erase u1))
      rw [Finset.insert_erase hu2e] at h1
      change edgeCount G0 (S.erase u1) = edgeCount G0 I + (G0.neighborFinset u2 ∩ I).card at h1
      have hge1 : 1 ≤ (G0.neighborFinset u2 ∩ I).card :=
        Finset.card_pos.mpr ⟨v2, Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G0 u2 v2).mpr he2',
           Finset.mem_erase.mpr ⟨hu2v2.symm, hv2e⟩⟩⟩
      omega
    have hIind : IsIndepOn G0 I := (edgeCount_eq_zero_iff G0 I).mp hIe0
    have hcov7 : CoversOn G1 G2 I := fun a ha b hb hab =>
      (hcov3 a b hab).resolve_left (hIind a ha b hb)
    have hIS : I ⊆ S := (Finset.erase_subset u2 _).trans (Finset.erase_subset u1 S)
    have hu1_only : ∀ w ∈ S, G0.Adj u1 w → w = v1 := by
      intro w hw h0
      have h1 := hdeg_le1 u1 hu1S
      exact Finset.card_le_one.mp h1 w
        (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 u1 w).mpr h0, hw⟩)
        v1 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 u1 v1).mpr he1, hv1S⟩)
    have hu2_only : ∀ w ∈ S, G0.Adj u2 w → w = v2 := by
      intro w hw h0
      have h1 := hdeg_le1 u2 hu2S
      exact Finset.card_le_one.mp h1 w
        (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 u2 w).mpr h0, hw⟩)
        v2 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 u2 v2).mpr he2', hv2S⟩)
    have hnot0_u12 : ¬ G0.Adj u1 u2 := fun h => hv1_ne_u2 (hu1_only u2 hu2S h).symm
    have hkill7 : ∀ (Ga Gb : SimpleGraph V) [DecidableRel Ga.Adj] [DecidableRel Gb.Adj],
        ¬ cycleGraph 5 ⊑ Ga → ¬ cycleGraph 5 ⊑ Gb →
        (∀ a b : V, a ≠ b → G0.Adj a b ∨ Ga.Adj a b ∨ Gb.Adj a b) →
        ∀ X Y : Finset V, X ⊆ I → Y ⊆ I → Disjoint X Y → X ∪ Y = I →
        X.card = 4 → Y.card = 3 → IsCliqueOn Ga X → IsCliqueOn Ga Y →
        ∀ x0 ∈ X, (∀ x ∈ X.erase x0, ∀ y ∈ Y, Gb.Adj x y) → False := by
      intro Ga Gb _ _ hafree hbfree hc3 X Y hXI hYI hXY hXYu hXc hYc hX hY x0 hx0 hK33
      let X' := X.erase x0
      have hX'c : X'.card = 3 := by have : X'.card + 1 = X.card := Finset.card_erase_add_one hx0; omega
      have hX'X : X' ⊆ X := Finset.erase_subset x0 X
      have hu1X : u1 ∉ X := fun h => Finset.notMem_erase u1 S (Finset.mem_of_mem_erase (hXI h))
      have hu2X : u2 ∉ X := fun h => Finset.notMem_erase u2 (S.erase u1) (hXI h)
      have hu1Y : u1 ∉ Y := fun h => Finset.notMem_erase u1 S (Finset.mem_of_mem_erase (hYI h))
      have hu2Y : u2 ∉ Y := fun h => Finset.notMem_erase u2 (S.erase u1) (hYI h)
      have hno_both_b : ∀ u : V, u ∉ X' → u ∉ Y →
          ∀ x ∈ X', ∀ y ∈ Y, ¬ (Gb.Adj u x ∧ Gb.Adj u y) := by
        intro u huX' huY' x hx y hy ⟨hux, huy⟩
        obtain ⟨x', hx', hxx'⟩ := exists_mem_ne (by omega : 2 ≤ X'.card) x
        obtain ⟨y', hy', hyy'⟩ := exists_mem_ne (by omega : 2 ≤ Y.card) y
        have hne : ∀ a ∈ X', ∀ b ∈ Y, a ≠ b := fun a ha b hb h =>
          Finset.disjoint_left.mp hXY (hX'X ha) (h ▸ hb)
        exact hbfree (five_cycle_of_vertices
          (fun (h : u = x) => huX' (h ▸ hx)) (fun (h : u = y') => huY' (h ▸ hy'))
          (fun (h : u = x') => huX' (h ▸ hx')) (fun (h : u = y) => huY' (h ▸ hy))
          (hne x hx y' hy') hxx'.symm (hne x hx y hy)
          (hne x' hx' y' hy').symm hyy' (hne x' hx' y hy)
          hux (hK33 x hx y' hy') (hK33 x' hx' y' hy').symm (hK33 x' hx' y hy) huy.symm)
      have hu_has_b : ∀ u : V, u ∈ S → u ∉ X →
          (G0.neighborFinset u ∩ X').card ≤ 1 → ∃ x ∈ X', Gb.Adj u x := by
        intro u huS' huX' h0le
        have hale : (Ga.neighborFinset u ∩ X').card ≤ 1 :=
          (Finset.card_le_card (inter_mono_right hX'X)).trans (k4_ext_le_one hafree hXc hX huX')
        have hsub : (G0.neighborFinset u ∩ X') ∪ (Ga.neighborFinset u ∩ X') ⊆ X' :=
          Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
        have hcu : ((G0.neighborFinset u ∩ X') ∪ (Ga.neighborFinset u ∩ X')).card ≤ 2 :=
          (Finset.card_union_le _ _).trans (by omega)
        have hpos : 0 < (X' \ ((G0.neighborFinset u ∩ X') ∪ (Ga.neighborFinset u ∩ X'))).card := by
          rw [Finset.card_sdiff_of_subset hsub]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        have hx' := Finset.mem_sdiff.mp hx
        have hnot0 : ¬ G0.Adj u x := fun h =>
          hx'.2 (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 u x).mpr h, hx'.1⟩))
        have hnota : ¬ Ga.Adj u x := fun h =>
          hx'.2 (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset Ga u x).mpr h, hx'.1⟩))
        exact ⟨x, hx'.1, ((hc3 u x (fun h => huX' (h ▸ hX'X hx'.1))).resolve_left hnot0).resolve_left hnota⟩
      have hu1_0X' : (G0.neighborFinset u1 ∩ X').card ≤ 1 :=
        (Finset.card_le_card (inter_mono_right (hX'X.trans (hXI.trans hIS)))).trans (hdeg_le1 u1 hu1S)
      have hu2_0X' : (G0.neighborFinset u2 ∩ X').card ≤ 1 :=
        (Finset.card_le_card (inter_mono_right (hX'X.trans (hXI.trans hIS)))).trans (hdeg_le1 u2 hu2S)
      obtain ⟨x1, hx1X', hbu1x1⟩ := hu_has_b u1 hu1S hu1X hu1_0X'
      obtain ⟨x2, hx2X', hbu2x2⟩ := hu_has_b u2 hu2S hu2X hu2_0X'
      have hu1_no_bY : ∀ y ∈ Y, ¬ Gb.Adj u1 y := fun y hy hby =>
        hno_both_b u1 (fun h => hu1X (hX'X h)) hu1Y x1 hx1X' y hy ⟨hbu1x1, hby⟩
      have hu2_no_bY : ∀ y ∈ Y, ¬ Gb.Adj u2 y := fun y hy hby =>
        hno_both_b u2 (fun h => hu2X (hX'X h)) hu2Y x2 hx2X' y hy ⟨hbu2x2, hby⟩
      have hu1_aY : ∀ y ∈ Y, y ≠ v1 → Ga.Adj u1 y := by
        intro y hy hyv1
        have hnot0 : ¬ G0.Adj u1 y := fun h0 => hyv1 (hu1_only y (hIS (hYI hy)) h0)
        exact ((hc3 u1 y (fun h => hu1Y (h ▸ hy))).resolve_left hnot0).resolve_right (hu1_no_bY y hy)
      have hu2_aY : ∀ y ∈ Y, y ≠ v2 → Ga.Adj u2 y := by
        intro y hy hyv2
        have hnot0 : ¬ G0.Adj u2 y := fun h0 => hyv2 (hu2_only y (hIS (hYI hy)) h0)
        exact ((hc3 u2 y (fun h => hu2Y (h ▸ hy))).resolve_left hnot0).resolve_right (hu2_no_bY y hy)
      rcases (hc3 u1 u2 hu12).resolve_left hnot0_u12 with hau12 | hbu12
      · -- u1 ~ u2 in Ga: pick distinct ya ∈ Y \ {v1}, yb ∈ Y \ {v2}, contradicts k3_no_cross_edge on Y!
        obtain ⟨ya, hyaY, hyav1⟩ := exists_mem_ne (by omega : 2 ≤ Y.card) v1
        obtain ⟨yb, hybY, hybv2, hybya⟩ := exists_third_mem (by omega : 3 ≤ Y.card) v2 ya
        exact hybya.symm (k3_no_cross_edge hafree hYc hY hu1Y hu2Y hau12 hyaY hybY
          (hu1_aY ya hyaY hyav1) (hu2_aY yb hybY hybv2))
      · -- u1 ~ u2 in Gb!
        by_cases hdiff : ∃ xa ∈ X', ∃ xb ∈ X', xa ≠ xb ∧ Gb.Adj u1 xa ∧ Gb.Adj u2 xb
        · rcases hdiff with ⟨xa, hxaX', xb, hxbX', hxab, hbu1a, hbu2b⟩
          obtain ⟨y, hyY⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
          have hne : ∀ a ∈ X', ∀ b ∈ Y, a ≠ b := fun a ha b hb h =>
            Finset.disjoint_left.mp hXY (hX'X ha) (h ▸ hb)
          exact hbfree (five_cycle_of_vertices
            hu12 (fun h => hu1X (h ▸ hX'X hxbX')) (fun h => hu1Y (h ▸ hyY)) (fun h => hu1X (h ▸ hX'X hxaX'))
            (fun h => hu2X (h ▸ hX'X hxbX')) (fun h => hu2Y (h ▸ hyY)) (fun h => hu2X (h ▸ hX'X hxaX'))
            (hne xb hxbX' y hyY) hxab.symm (hne xa hxaX' y hyY).symm
            hbu12 hbu2b (hK33 xb hxbX' y hyY) (hK33 xa hxaX' y hyY).symm hbu1a.symm)
        · -- Subcase 2: ALL Gb-nbrs of u1 and u2 in X' equal x1!
          push Not at hdiff
          have hu1_v1_in_X' : v1 ∈ X' := by
            by_contra hv1_not
            have hsub : X'.erase x1 ⊆ Ga.neighborFinset u1 ∩ X := by
              intro x hx
              have hxX' := Finset.mem_of_mem_erase hx
              have hxx1 := Finset.ne_of_mem_erase hx
              have hnot0 : ¬ G0.Adj u1 x := fun h0 => hv1_not ((hu1_only x (hIS (hXI (hX'X hxX'))) h0) ▸ hxX')
              have hnotb : ¬ Gb.Adj u1 x := fun hb => by
                have hx2_eq : x1 = x2 := by
                  by_contra hne; exact hdiff x1 hx1X' x2 hx2X' hne hbu1x1 hbu2x2
                subst x2
                exact hdiff x hxX' x1 hx1X' hxx1 hb hbu2x2
              exact Finset.mem_inter.mpr
                ⟨(SimpleGraph.mem_neighborFinset Ga u1 x).mpr
                  (((hc3 u1 x (fun h => hu1X (h ▸ hX'X hxX'))).resolve_left hnot0).resolve_right hnotb),
                 hX'X hxX'⟩
            have h2 := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hx1X', hX'c] at h2
            have h1 := k4_ext_le_one hafree hXc hX hu1X
            omega
          have hu2_v2_in_X' : v2 ∈ X' := by
            by_contra hv2_not
            have hsub : X'.erase x1 ⊆ Ga.neighborFinset u2 ∩ X := by
              intro x hx
              have hxX' := Finset.mem_of_mem_erase hx
              have hxx1 := Finset.ne_of_mem_erase hx
              have hnot0 : ¬ G0.Adj u2 x := fun h0 => hv2_not ((hu2_only x (hIS (hXI (hX'X hxX'))) h0) ▸ hxX')
              have hnotb : ¬ Gb.Adj u2 x := fun hb => hdiff x1 hx1X' x hxX' hxx1.symm hbu1x1 hb
              exact Finset.mem_inter.mpr
                ⟨(SimpleGraph.mem_neighborFinset Ga u2 x).mpr
                  (((hc3 u2 x (fun h => hu2X (h ▸ hX'X hxX'))).resolve_left hnot0).resolve_right hnotb),
                 hX'X hxX'⟩
            have h2 := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hx1X', hX'c] at h2
            have h1 := k4_ext_le_one hafree hXc hX hu2X
            omega
          have hv1_notY : v1 ∉ Y := Finset.disjoint_left.mp hXY (hX'X hu1_v1_in_X')
          have hv2_notY : v2 ∉ Y := Finset.disjoint_left.mp hXY (hX'X hu2_v2_in_X')
          have hQ4 : IsCliqueOn Ga (insert u1 Y) := by
            intro a ha b hb hab
            simp only [Finset.mem_insert] at ha hb
            rcases ha with rfl | haY <;> rcases hb with rfl | hbY
            · exact False.elim (hab rfl)
            · exact hu1_aY b hbY (fun h => hv1_notY (h ▸ hbY))
            · exact (hu1_aY a haY (fun h => hv1_notY (h ▸ haY))).symm
            · exact hY a haY b hbY hab
          have hQ4c : (insert u1 Y).card = 4 := by
            rw [Finset.card_insert_of_notMem hu1Y, hYc]
          have hu2_notQ : u2 ∉ insert u1 Y := by
            simp only [Finset.mem_insert, not_or]; exact ⟨hu12.symm, hu2Y⟩
          have hsub : Y ⊆ Ga.neighborFinset u2 ∩ insert u1 Y := by
            intro y hy
            exact Finset.mem_inter.mpr
              ⟨(SimpleGraph.mem_neighborFinset Ga u2 y).mpr (hu2_aY y hy (fun h => hv2_notY (h ▸ hy))),
               Finset.mem_insert_of_mem hy⟩
          have h3 := Finset.card_le_card hsub
          have h1 := k4_ext_le_one hafree hQ4c hQ4 hu2_notQ
          omega
    rcases two_color_k7_structure h1free h2free hIc hcov7 with
      ⟨X, Y, hXI, hYI, hXY, hXYu, hXc, hYc, hX, hY, x0, hx0, hK33⟩ |
      ⟨X, Y, hXI, hYI, hXY, hXYu, hXc, hYc, hX, hY, x0, hx0, hK33⟩
    · exact hkill7 G1 G2 h1free h2free hcov3 X Y hXI hYI hXY hXYu hXc hYc hX hY x0 hx0 hK33
    · exact hkill7 G2 G1 h2free h1free (fun a b hab => by
        rcases hcov3 a b hab with h0 | h1 | h2
        · exact Or.inl h0
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h2)) X Y hXI hYI hXY hXYu hXc hYc hX hY x0 hx0 hK33

/-- Independence number bound: in any `C_5`-free 3-colouring of `K_17`, no colour class has
an independent set of size 8 (equivalently `α(G_i) ≤ 7`). -/
private lemma alpha_le_seven_k17
    {G0 G1 G2 : SimpleGraph (Fin 17)} [DecidableRel G0.Adj] [DecidableRel G1.Adj] [DecidableRel G2.Adj]
    (h0free : ¬ cycleGraph 5 ⊑ G0) (h1free : ¬ cycleGraph 5 ⊑ G1) (h2free : ¬ cycleGraph 5 ⊑ G2)
    (hcov3 : ∀ u v : Fin 17, u ≠ v → G0.Adj u v ∨ G1.Adj u v ∨ G2.Adj u v)
    {I : Finset (Fin 17)} (hIc : I.card = 8) : 1 ≤ edgeCount G0 I := by
  classical
  by_contra hlt
  have hIe0 : edgeCount G0 I = 0 := by omega
  have hIind : IsIndepOn G0 I := (edgeCount_eq_zero_iff G0 I).mp hIe0
  have hcov8 : CoversOn G1 G2 I := fun a ha b hb hab =>
    (hcov3 a b hab).resolve_left (hIind a ha b hb)
  have hkill : ∀ (Ga Gb : SimpleGraph (Fin 17)) [DecidableRel Ga.Adj] [DecidableRel Gb.Adj],
      ¬ cycleGraph 5 ⊑ Ga → ¬ cycleGraph 5 ⊑ Gb →
      (∀ a b : Fin 17, a ≠ b → G0.Adj a b ∨ Ga.Adj a b ∨ Gb.Adj a b) →
      ∀ X Y : Finset (Fin 17), X ⊆ I → Y ⊆ I → Disjoint X Y → X ∪ Y = I →
      X.card = 4 → Y.card = 4 → IsCliqueOn Ga X → IsCliqueOn Ga Y → crossSum Ga X Y ≤ 1 → False := by
    intro Ga Gb _ _ hafree hbfree hc3 X Y hXI hYI hXY hXYu hXc hYc hX hY hcross
    have hcovXY : CoversOn Ga Gb (X ∪ Y) := by
      rw [hXYu]; exact fun a ha b hb hab => (hc3 a b hab).resolve_left (hIind a ha b hb)
    let W := Finset.univ \ I
    have hWc : W.card = 9 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin, hIc]
    have hw_notX : ∀ w ∈ W, w ∉ X := fun w hw h => (Finset.mem_sdiff.mp hw).2 (hXI h)
    have hw_notY : ∀ w ∈ W, w ∉ Y := fun w hw h => (Finset.mem_sdiff.mp hw).2 (hYI h)
    let WX := W.filter (fun w => (Gb.neighborFinset w ∩ X).card = 0)
    let WY := W.filter (fun w => (Gb.neighborFinset w ∩ Y).card = 0)
    have hW_cov : ∀ w ∈ W, w ∈ WX ∨ w ∈ WY := by
      intro w hw
      by_contra hnot
      push Not at hnot
      have hxpos : 0 < (Gb.neighborFinset w ∩ X).card := by
        have : (Gb.neighborFinset w ∩ X).card ≠ 0 := fun h => hnot.1 (Finset.mem_filter.mpr ⟨hw, h⟩)
        omega
      have hypos : 0 < (Gb.neighborFinset w ∩ Y).card := by
        have : (Gb.neighborFinset w ∩ Y).card ≠ 0 := fun h => hnot.2 (Finset.mem_filter.mpr ⟨hw, h⟩)
        omega
      obtain ⟨x1, hx1⟩ := Finset.card_pos.mp hxpos
      obtain ⟨y1, hy1⟩ := Finset.card_pos.mp hypos
      exact k44_minus_one_no_both hbfree hXY hXc hYc hcovXY hcross
        (hw_notX w hw) (hw_notY w hw) (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hy1).2
        ((SimpleGraph.mem_neighborFinset Gb w x1).mp (Finset.mem_inter.mp hx1).1)
        ((SimpleGraph.mem_neighborFinset Gb w y1).mp (Finset.mem_inter.mp hy1).1)
    have hdeg0_side : ∀ (Z : Finset (Fin 17)), Z ⊆ I → Z.card = 4 → IsCliqueOn Ga Z →
        ∀ w ∈ W, (Gb.neighborFinset w ∩ Z).card = 0 → 3 ≤ (G0.neighborFinset w ∩ Z).card := by
      intro Z hZI hZc hZ w hw hb0
      have hwZ : w ∉ Z := fun h => (Finset.mem_sdiff.mp hw).2 (hZI h)
      have ha1 := k4_ext_le_one hafree hZc hZ hwZ
      have hsub : Z \ (Ga.neighborFinset w ∩ Z) ⊆ G0.neighborFinset w ∩ Z := by
        intro z hz
        have hz' := Finset.mem_sdiff.mp hz
        have hnota : ¬ Ga.Adj w z := fun h =>
          hz'.2 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset Ga w z).mpr h, hz'.1⟩)
        have hnotb : ¬ Gb.Adj w z := by
          intro h
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hb0
          exact hb0 z (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset Gb w z).mpr h, hz'.1⟩)
        have h0 : G0.Adj w z := by
          rcases hc3 w z (fun h => hwZ (h ▸ hz'.1)) with h | h | h
          · exact h
          · exact False.elim (hnota h)
          · exact False.elim (hnotb h)
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 w z).mpr h0, hz'.1⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hZc] at h1
      omega
    have hind_of_3 : ∀ (Z T : Finset (Fin 17)), Z ⊆ I → Z.card = 4 → T ⊆ W → 3 ≤ T.card →
        (∀ w ∈ T, 3 ≤ (G0.neighborFinset w ∩ Z).card) → IsIndepOn G0 T := by
      intro Z T hZI hZc hTW hTc h3 w1 hw1 w2 hw2 h0w12
      have h12 := G0.ne_of_adj h0w12
      obtain ⟨w3, hw3, h31, h32⟩ := exists_third_mem hTc w1 w2
      have h13 := card_inter_ge_of_subset (A := G0.neighborFinset w1 ∩ Z) (B := G0.neighborFinset w3 ∩ Z)
        Finset.inter_subset_right Finset.inter_subset_right
      have h23 := card_inter_ge_of_subset (A := G0.neighborFinset w2 ∩ Z) (B := G0.neighborFinset w3 ∩ Z)
        Finset.inter_subset_right Finset.inter_subset_right
      have d1 := h3 w1 hw1; have d2 := h3 w2 hw2; have d3 := h3 w3 hw3
      obtain ⟨z2, hz2⟩ := Finset.card_pos.mp (by omega : 0 < ((G0.neighborFinset w2 ∩ Z) ∩ (G0.neighborFinset w3 ∩ Z)).card)
      obtain ⟨z1, hz1, hz12⟩ := exists_mem_ne (by omega : 2 ≤ ((G0.neighborFinset w1 ∩ Z) ∩ (G0.neighborFinset w3 ∩ Z)).card) z2
      have hz1Z : z1 ∈ Z := (Finset.mem_inter.mp (Finset.mem_inter.mp hz1).1).2
      have hz2Z : z2 ∈ Z := (Finset.mem_inter.mp (Finset.mem_inter.mp hz2).1).2
      have hw1z1 := (SimpleGraph.mem_neighborFinset G0 w1 z1).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hz1).1).1
      have hw3z1 := (SimpleGraph.mem_neighborFinset G0 w3 z1).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hz1).2).1
      have hw2z2 := (SimpleGraph.mem_neighborFinset G0 w2 z2).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hz2).1).1
      have hw3z2 := (SimpleGraph.mem_neighborFinset G0 w3 z2).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hz2).2).1
      have hnotZ : ∀ w ∈ T, ∀ z ∈ Z, w ≠ z := fun w hw z hz h =>
        (Finset.mem_sdiff.mp (hTW hw)).2 (hZI (h ▸ hz))
      exact h0free (five_cycle_of_vertices
        h12 (hnotZ w1 hw1 z2 hz2Z) h31.symm (hnotZ w1 hw1 z1 hz1Z)
        (hnotZ w2 hw2 z2 hz2Z) h32.symm (hnotZ w2 hw2 z1 hz1Z)
        (hnotZ w3 hw3 z2 hz2Z).symm hz12.symm (hnotZ w3 hw3 z1 hz1Z)
        h0w12 hw2z2 hw3z2.symm hw3z1 hw1z1.symm)
    have hmain : ∀ (A B : Finset (Fin 17)), A ⊆ I → B ⊆ I → Disjoint A B → A ∪ B = I →
        A.card = 4 → B.card = 4 → IsCliqueOn Ga A → IsCliqueOn Ga B → crossSum Ga A B ≤ 1 →
        let WA := W.filter (fun w => (Gb.neighborFinset w ∩ A).card = 0)
        let WB := W.filter (fun w => (Gb.neighborFinset w ∩ B).card = 0)
        (∀ w ∈ W, w ∈ WA ∨ w ∈ WB) → WB.card ≤ WA.card → False := by
      intro A B hAI hBI hAB hABu hAc hBc hA hB hABc WA WB hcovW hle
      have hWAc : 5 ≤ WA.card := by
        have hsub : W ⊆ WA ∪ WB := fun w hw => Finset.mem_union.mpr (hcovW w hw)
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le WA WB
        omega
      have hWA_W : WA ⊆ W := Finset.filter_subset _ W
      have hWB_W : WB ⊆ W := Finset.filter_subset _ W
      have hWA_deg0 : ∀ w ∈ WA, 3 ≤ (G0.neighborFinset w ∩ A).card := fun w hw =>
        hdeg0_side A hAI hAc hA w (hWA_W hw) (Finset.mem_filter.mp hw).2
      have hWB_deg0 : ∀ w ∈ WB, 3 ≤ (G0.neighborFinset w ∩ B).card := fun w hw =>
        hdeg0_side B hBI hBc hB w (hWB_W hw) (Finset.mem_filter.mp hw).2
      have hWA_ind : IsIndepOn G0 WA := hind_of_3 A WA hAI hAc hWA_W (by omega) hWA_deg0
      have hGb_sameB : ∀ w1 ∈ W, ∀ w2 ∈ W, Gb.Adj w1 w2 →
          ∀ b1 ∈ Gb.neighborFinset w1 ∩ B, ∀ b2 ∈ Gb.neighborFinset w2 ∩ B, b1 = b2 := by
        intro w1 hw1 w2 hw2 hbw12 b1 hb1 b2 hb2
        by_contra hb12
        have hb1B := (Finset.mem_inter.mp hb1).2
        have hb2B := (Finset.mem_inter.mp hb2).2
        have hbw1 := (SimpleGraph.mem_neighborFinset Gb w1 b1).mp (Finset.mem_inter.mp hb1).1
        have hbw2 := (SimpleGraph.mem_neighborFinset Gb w2 b2).mp (Finset.mem_inter.mp hb2).1
        have hex_a : ∃ a ∈ A, (Ga.neighborFinset a ∩ B).card = 0 := by
          by_contra hall
          push Not at hall
          have h4 : 4 ≤ crossSum Ga A B := by
            calc 4 = A.card := hAc.symm
              _ = ∑ _a ∈ A, 1 := by simp
              _ ≤ ∑ a ∈ A, (Ga.neighborFinset a ∩ B).card :=
                Finset.sum_le_sum fun a ha => by have := hall a ha; omega
          omega
        obtain ⟨a, haA, ha0⟩ := hex_a
        have hnotGa : ∀ b ∈ B, ¬ Ga.Adj a b := by
          intro b hb hadj
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at ha0
          exact ha0 b (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset Ga a b).mpr hadj, hb⟩)
        have hba1 : Gb.Adj a b1 :=
          ((hc3 a b1 (fun h => Finset.disjoint_left.mp hAB haA (h ▸ hb1B))).resolve_left
            (hIind a (hAI haA) b1 (hBI hb1B))).resolve_left (hnotGa b1 hb1B)
        have hba2 : Gb.Adj a b2 :=
          ((hc3 a b2 (fun h => Finset.disjoint_left.mp hAB haA (h ▸ hb2B))).resolve_left
            (hIind a (hAI haA) b2 (hBI hb2B))).resolve_left (hnotGa b2 hb2B)
        have hnotI : ∀ w ∈ W, ∀ z ∈ I, w ≠ z := fun w hw z hz h => (Finset.mem_sdiff.mp hw).2 (h ▸ hz)
        exact hbfree (five_cycle_of_vertices
          (Gb.ne_of_adj hbw12) (hnotI w1 hw1 b2 (hBI hb2B)) (hnotI w1 hw1 a (hAI haA)) (hnotI w1 hw1 b1 (hBI hb1B))
          (hnotI w2 hw2 b2 (hBI hb2B)) (hnotI w2 hw2 a (hAI haA)) (hnotI w2 hw2 b1 (hBI hb1B))
          (fun (h : b2 = a) => Finset.disjoint_left.mp hAB haA (h ▸ hb2B)) (Ne.symm hb12)
          (fun h => Finset.disjoint_left.mp hAB haA (h ▸ hb1B))
          hbw12 hbw2 hba2.symm hba1 hbw1.symm)
      by_cases hWB_le2 : WB.card ≤ 2
      · -- |WA \ WB| >= 7, G0-independent, and Gb[WA \ WB] is P4-free -> ramsey_p4_c5_7 gives Ga-C5!
        let W' := WA \ WB
        have hW'c : 7 ≤ W'.card := by
          have hsub : W \ WB ⊆ W' := by
            intro w hw
            have hw' := Finset.mem_sdiff.mp hw
            exact Finset.mem_sdiff.mpr ⟨(hcovW w hw'.1).resolve_right hw'.2, hw'.2⟩
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_sdiff_of_subset hWB_W, hWc] at h1
          omega
        obtain ⟨S7, hS7W', hS7c⟩ := Finset.exists_subset_card_eq hW'c
        have hS7_WA : S7 ⊆ WA := hS7W'.trans Finset.sdiff_subset
        have hcov7 : CoversOn Ga Gb S7 := fun u hu v hv huv =>
          (hc3 u v huv).resolve_left (hWA_ind u (hS7_WA hu) v (hS7_WA hv))
        have hP4 : P4FreeOn Gb S7 := by
          intro w1 h1 w2 h2 w3 h3 w4 h4 d12 d13 d14 d23 d24 d34 e12 e23 e34
          have hne0 : ∀ w ∈ S7, 0 < (Gb.neighborFinset w ∩ B).card := by
            intro w hw
            have hwW' := hS7W' hw
            have hnotWB := (Finset.mem_sdiff.mp hwW').2
            have hwW := hWA_W (hS7_WA hw)
            have hne : (Gb.neighborFinset w ∩ B).card ≠ 0 := fun h =>
              hnotWB (Finset.mem_filter.mpr ⟨hwW, h⟩)
            omega
          obtain ⟨b1, hb1⟩ := Finset.card_pos.mp (hne0 w1 h1)
          obtain ⟨b2, hb2⟩ := Finset.card_pos.mp (hne0 w2 h2)
          obtain ⟨b3, hb3⟩ := Finset.card_pos.mp (hne0 w3 h3)
          obtain ⟨b4, hb4⟩ := Finset.card_pos.mp (hne0 w4 h4)
          have eq12 := hGb_sameB w1 (hWA_W (hS7_WA h1)) w2 (hWA_W (hS7_WA h2)) e12 b1 hb1 b2 hb2
          have eq23 := hGb_sameB w2 (hWA_W (hS7_WA h2)) w3 (hWA_W (hS7_WA h3)) e23 b2 hb2 b3 hb3
          have eq34 := hGb_sameB w3 (hWA_W (hS7_WA h3)) w4 (hWA_W (hS7_WA h4)) e34 b3 hb3 b4 hb4
          subst eq12; subst eq23; subst eq34
          have hb1B : b1 ∈ B := (Finset.mem_inter.mp hb1).2
          have hw1b := (SimpleGraph.mem_neighborFinset Gb w1 b1).mp (Finset.mem_inter.mp hb1).1
          have hw4b := (SimpleGraph.mem_neighborFinset Gb w4 b1).mp (Finset.mem_inter.mp hb4).1
          have hnotI : ∀ w ∈ S7, b1 ≠ w := fun w hw h =>
            (Finset.mem_sdiff.mp (hWA_W (hS7_WA hw))).2 (hBI (h ▸ hb1B))
          exact hbfree (five_cycle_of_vertices
            (hnotI w1 h1) (hnotI w2 h2) (hnotI w3 h3) (hnotI w4 h4)
            d12 d13 d14 d23 d24 d34 hw1b.symm e12 e23 e34 hw4b)
        exact hafree (ramsey_p4_c5_7 hS7c hcov7 hP4)
      · -- |WB| >= 3: BOTH WA and WB are G0-independent! Show W (size 9) is G0-independent -> ramsey_c5_2color_9!
        have hWB_ge3 : 3 ≤ WB.card := by omega
        have hWB_ind : IsIndepOn G0 WB := hind_of_3 B WB hBI hBc hWB_W hWB_ge3 hWB_deg0
        have hno_cross_of_bridge : ∀ (u v w : Fin 17), u ∈ WA → v ∈ WB → w ∈ WA →
            w ≠ u → w ≠ v → 2 ≤ (G0.neighborFinset w ∩ B).card → ¬ G0.Adj u v := by
          intro u v w hu hv hw hwu hwv hdwB h0uv
          have huv := G0.ne_of_adj h0uv
          have hiA := card_inter_ge_of_subset (A := G0.neighborFinset u ∩ A) (B := G0.neighborFinset w ∩ A)
            Finset.inter_subset_right Finset.inter_subset_right
          have hiB := card_inter_ge_of_subset (A := G0.neighborFinset v ∩ B) (B := G0.neighborFinset w ∩ B)
            Finset.inter_subset_right Finset.inter_subset_right
          have duA := hWA_deg0 u hu; have dwA := hWA_deg0 w hw; have dvB := hWB_deg0 v hv
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < ((G0.neighborFinset u ∩ A) ∩ (G0.neighborFinset w ∩ A)).card)
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < ((G0.neighborFinset v ∩ B) ∩ (G0.neighborFinset w ∩ B)).card)
          have haA : a ∈ A := (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).2
          have hbB : b ∈ B := (Finset.mem_inter.mp (Finset.mem_inter.mp hb).1).2
          have hua := (SimpleGraph.mem_neighborFinset G0 u a).mp (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1
          have hwa := (SimpleGraph.mem_neighborFinset G0 w a).mp (Finset.mem_inter.mp (Finset.mem_inter.mp ha).2).1
          have hvb := (SimpleGraph.mem_neighborFinset G0 v b).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hb).1).1
          have hwb := (SimpleGraph.mem_neighborFinset G0 w b).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hb).2).1
          have hnotI : ∀ z ∈ W, ∀ t ∈ I, z ≠ t := fun z hz t ht h => (Finset.mem_sdiff.mp hz).2 (h ▸ ht)
          exact h0free (five_cycle_of_vertices
            huv (hnotI u (hWA_W hu) b (hBI hbB)) hwu.symm (hnotI u (hWA_W hu) a (hAI haA))
            (hnotI v (hWB_W hv) b (hBI hbB)) hwv.symm (hnotI v (hWB_W hv) a (hAI haA))
            (hnotI w (hWA_W hw) b (hBI hbB)).symm (fun (h : b = a) => Finset.disjoint_left.mp hAB haA (h ▸ hbB))
            (hnotI w (hWA_W hw) a (hAI haA))
            h0uv hvb hwb.symm hwa hua.symm)
        have hW_ind : IsIndepOn G0 W := by
          intro u hu v hv h0uv
          have huv := G0.ne_of_adj h0uv
          have hcross0 : ∀ p q : Fin 17, p ∈ WA → p ∉ WB → q ∈ WB → q ∉ WA → ¬ G0.Adj p q := by
            intro p q hp hpn hq hqn h0pq
            by_cases hover : (WA ∩ WB).Nonempty
            · obtain ⟨w, hw⟩ := hover
              have hwA := (Finset.mem_inter.mp hw).1
              have hwB := (Finset.mem_inter.mp hw).2
              have hwp : w ≠ p := fun h => hpn (h ▸ hwB)
              have hwq : w ≠ q := fun h => hqn (h ▸ hwA)
              exact hno_cross_of_bridge p q w hp hq hwA hwp hwq (by have := hWB_deg0 w hwB; omega) h0pq
            · -- WA ∩ WB = ∅: if Gb[WA] has no edges then WA (size >= 5) is a Ga-K5 -> Ga-C5!
              rw [Finset.not_nonempty_iff_eq_empty] at hover
              have hex_Gb : ∃ w1 ∈ WA, ∃ w2 ∈ WA, Gb.Adj w1 w2 := by
                by_contra hno
                push Not at hno
                refine no_k5_of_c5_free hafree hWAc ?_
                intro a ha b hb hab
                exact ((hc3 a b hab).resolve_left (hWA_ind a ha b hb)).resolve_right (hno a ha b hb)
              obtain ⟨w1, hw1A, w2, hw2A, hbw12⟩ := hex_Gb
              have hw12 : w1 ≠ w2 := Gb.ne_of_adj hbw12
              have hdeg0_B_ge2 : ∀ w ∈ WA, (Gb.neighborFinset w ∩ B).card ≤ 1 →
                  2 ≤ (G0.neighborFinset w ∩ B).card := by
                intro w hw hb1
                have hwB : w ∉ B := fun h => (Finset.mem_sdiff.mp (hWA_W hw)).2 (hBI h)
                have ha1 := k4_ext_le_one hafree hBc hB hwB
                have hsub : (Ga.neighborFinset w ∩ B) ∪ (Gb.neighborFinset w ∩ B) ⊆ B :=
                  Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
                have hcu : ((Ga.neighborFinset w ∩ B) ∪ (Gb.neighborFinset w ∩ B)).card ≤ 2 :=
                  (Finset.card_union_le _ _).trans (by omega)
                have hinc : B \ ((Ga.neighborFinset w ∩ B) ∪ (Gb.neighborFinset w ∩ B)) ⊆
                    G0.neighborFinset w ∩ B := by
                  intro b hb
                  have hb' := Finset.mem_sdiff.mp hb
                  have hnota : ¬ Ga.Adj w b := fun h =>
                    hb'.2 (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset Ga w b).mpr h, hb'.1⟩))
                  have hnotb : ¬ Gb.Adj w b := fun h =>
                    hb'.2 (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset Gb w b).mpr h, hb'.1⟩))
                  have h0 : G0.Adj w b := by
                    rcases hc3 w b (fun h => hwB (h ▸ hb'.1)) with h | h | h
                    · exact h
                    · exact False.elim (hnota h)
                    · exact False.elim (hnotb h)
                  exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 w b).mpr h0, hb'.1⟩
                have h1 := Finset.card_le_card hinc
                rw [Finset.card_sdiff_of_subset hsub, hBc] at h1
                omega
              have hw1_notWB : w1 ∉ WB := fun h => by
                have : w1 ∈ WA ∩ WB := Finset.mem_inter.mpr ⟨hw1A, h⟩
                rw [hover] at this; exact Finset.notMem_empty w1 this
              have hw2_notWB : w2 ∉ WB := fun h => by
                have : w2 ∈ WA ∩ WB := Finset.mem_inter.mpr ⟨hw2A, h⟩
                rw [hover] at this; exact Finset.notMem_empty w2 this
              have hb1_pos : (Gb.neighborFinset w1 ∩ B).Nonempty := Finset.card_pos.mp (by
                have : (Gb.neighborFinset w1 ∩ B).card ≠ 0 := fun h => hw1_notWB (Finset.mem_filter.mpr ⟨hWA_W hw1A, h⟩)
                omega)
              have hb2_pos : (Gb.neighborFinset w2 ∩ B).Nonempty := Finset.card_pos.mp (by
                have : (Gb.neighborFinset w2 ∩ B).card ≠ 0 := fun h => hw2_notWB (Finset.mem_filter.mpr ⟨hWA_W hw2A, h⟩)
                omega)
              obtain ⟨b1, hb1⟩ := hb1_pos
              obtain ⟨b2, hb2⟩ := hb2_pos
              have hw1_b1 : (Gb.neighborFinset w1 ∩ B).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy =>
                (hGb_sameB w1 (hWA_W hw1A) w2 (hWA_W hw2A) hbw12 x hx b2 hb2).trans
                  (hGb_sameB w1 (hWA_W hw1A) w2 (hWA_W hw2A) hbw12 y hy b2 hb2).symm
              have hw2_b1 : (Gb.neighborFinset w2 ∩ B).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy =>
                (hGb_sameB w1 (hWA_W hw1A) w2 (hWA_W hw2A) hbw12 b1 hb1 x hx).symm.trans
                  (hGb_sameB w1 (hWA_W hw1A) w2 (hWA_W hw2A) hbw12 b1 hb1 y hy)
              by_cases hw1p : w1 = p
              · exact hno_cross_of_bridge p q w2 hp hq hw2A (hw1p ▸ hw12.symm)
                  (fun h => hqn (h ▸ hw2A)) (hdeg0_B_ge2 w2 hw2A hw2_b1) h0pq
              · exact hno_cross_of_bridge p q w1 hp hq hw1A hw1p
                  (fun h => hqn (h ▸ hw1A)) (hdeg0_B_ge2 w1 hw1A hw1_b1) h0pq
          rcases hcovW u hu with huA | huB <;> rcases hcovW v hv with hvA | hvB
          · exact hWA_ind u huA v hvA h0uv
          · by_cases huB' : u ∈ WB
            · exact hWB_ind u huB' v hvB h0uv
            · by_cases hvA' : v ∈ WA
              · exact hWA_ind u huA v hvA' h0uv
              · exact hcross0 u v huA huB' hvB hvA' h0uv
          · by_cases hvB' : v ∈ WB
            · exact hWB_ind u huB v hvB' h0uv
            · by_cases huA' : u ∈ WA
              · exact hWA_ind u huA' v hvA h0uv
              · exact hcross0 v u hvA hvB' huB huA' h0uv.symm
          · exact hWB_ind u huB v hvB h0uv
        have hcovW9 : CoversOn Ga Gb W := fun a ha b hb hab =>
          (hc3 a b hab).resolve_left (hW_ind a ha b hb)
        exact ramsey_c5_2color_9 hafree hbfree hWc hcovW9
    by_cases hle : WY.card ≤ WX.card
    · exact hmain X Y hXI hYI hXY hXYu hXc hYc hX hY hcross hW_cov hle
    · have hcross' : crossSum Ga Y X ≤ 1 := by rwa [crossSum_comm]
      exact hmain Y X hYI hXI hXY.symm (Finset.union_comm X Y ▸ hXYu) hYc hXc hY hX hcross'
        (fun w hw => (hW_cov w hw).symm) (show WX.card ≤ WY.card by omega)
  rcases two_color_k8_structure h1free h2free hIc hcov8 with
    ⟨X, Y, hXI, hYI, hXY, hXYu, hXc, hYc, hX, hY, hcross⟩ |
    ⟨X, Y, hXI, hYI, hXY, hXYu, hXc, hYc, hX, hY, hcross⟩
  · exact hkill G1 G2 h1free h2free hcov3 X Y hXI hYI hXY hXYu hXc hYc hX hY hcross
  · exact hkill G2 G1 h2free h1free (fun a b hab => by
      rcases hcov3 a b hab with h0 | h1 | h2
      · exact Or.inl h0
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl h2)) X Y hXI hYI hXY hXYu hXc hYc hX hY hcross

/- ## Section 5: `ex(m, C_5)`, `B_1` Profile & Cross-Bounds, and Disjoint-Group Bound -/

private def exC5 (m : ℕ) : ℕ :=
  if m ≤ 1 then 0
  else if m = 2 then 1
  else if m = 3 then 3
  else if m = 4 then 6
  else if m = 5 then 7
  else m * m / 4

private lemma ex_c5_no_k4_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hSc : S.card = 4) (hnoK4 : ¬ IsCliqueOn G S) :
    edgeCount G S ≤ 5 := by
  have hle := two_mul_edgeCount_le G S
  rw [hSc] at hle
  by_contra hgt
  have heq : 2 * edgeCount G S = S.card * (S.card - 1) := by rw [hSc]; omega
  exact hnoK4 (clique_of_two_mul_edgeCount_eq G heq)

private lemma ex_c5_le_five {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G) {S : Finset V} (hSc : S.card = 5) :
    edgeCount G S ≤ 7 := by
  classical
  by_contra hgt
  push Not at hgt
  obtain ⟨u1, hu1S, hmin⟩ := S.exists_min_image (fun x => (G.neighborFinset x ∩ S).card)
    (Finset.card_pos.mp (by omega : 0 < S.card))
  have hsum : 16 ≤ degSum G S := by have := two_mul_edgeCount G S; omega
  have hd_le4 : ∀ x ∈ S, (G.neighborFinset x ∩ S).card ≤ 4 := by
    intro x hx
    have hsub : G.neighborFinset x ∩ S ⊆ S.erase x := fun y hy => by
      have hy' := Finset.mem_inter.mp hy
      exact Finset.mem_erase.mpr
        ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G x y).mp hy'.1)).symm, hy'.2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx, hSc] at this
    exact this
  have hdu1_le4 := hd_le4 u1 hu1S
  have he_er : edgeCount G S = edgeCount G (S.erase u1) + (G.neighborFinset u1 ∩ S.erase u1).card := by
    have := edgeCount_insert G (Finset.notMem_erase u1 S)
    rwa [Finset.insert_erase hu1S] at this
  have hnbr_eq : G.neighborFinset u1 ∩ S.erase u1 = G.neighborFinset u1 ∩ S := by
    ext x; simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (G.ne_of_adj h1).symm, h2⟩
  rw [hnbr_eq] at he_er
  have hS4c : (S.erase u1).card = 4 := by have := Finset.card_erase_add_one hu1S; omega
  have hS4e_le : edgeCount G (S.erase u1) ≤ 6 := by
    have := two_mul_edgeCount_le G (S.erase u1); rw [hS4c] at this; omega
  by_cases hd4 : (G.neighborFinset u1 ∩ S).card = 4
  · -- Every vertex has deg = 4 -> S is K_5 -> C_5!
    have hall4 : ∀ x ∈ S, (G.neighborFinset x ∩ S).card = 4 := fun x hx => by
      have := hmin x hx; have := hd_le4 x hx; omega
    have h2e : 2 * edgeCount G S = S.card * (S.card - 1) := by
      rw [two_mul_edgeCount]; unfold degSum
      rw [Finset.sum_congr rfl hall4, Finset.sum_const, smul_eq_mul, hSc]
    exact no_k5_of_c5_free hfree (by omega) (clique_of_two_mul_edgeCount_eq G h2e)
  · by_cases hd3 : (G.neighborFinset u1 ∩ S).card = 3
    · -- u1 has unique non-neighbor u2 ∈ S \ {u1}; remaining 3 vertices {a, b, c}
      have hnon : ((S.erase u1) \ (G.neighborFinset u1 ∩ S)).card = 1 := by
        have hsub : G.neighborFinset u1 ∩ S ⊆ S.erase u1 := by
          rw [← hnbr_eq]; exact Finset.inter_subset_right
        rw [Finset.card_sdiff_of_subset hsub, hS4c, hd3]
      obtain ⟨u2, hu2_eq⟩ := Finset.card_eq_one.mp hnon
      have hu2_mem : u2 ∈ (S.erase u1) \ (G.neighborFinset u1 ∩ S) := by rw [hu2_eq]; simp
      have hu2_er : u2 ∈ S.erase u1 := (Finset.mem_sdiff.mp hu2_mem).1
      have hu2S : u2 ∈ S := Finset.mem_of_mem_erase hu2_er
      have h12 : u1 ≠ u2 := (Finset.ne_of_mem_erase hu2_er).symm
      have hnot12 : ¬ G.Adj u1 u2 := fun h =>
        (Finset.mem_sdiff.mp hu2_mem).2 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u1 u2).mpr h, hu2S⟩)
      have hdu2_le3 : (G.neighborFinset u2 ∩ S).card ≤ 3 := by
        have hsub : G.neighborFinset u2 ∩ S ⊆ (S.erase u2).erase u1 := by
          intro x hx
          have hx' := Finset.mem_inter.mp hx
          have h2x := (SimpleGraph.mem_neighborFinset G u2 x).mp hx'.1
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨(G.ne_of_adj h2x).symm, hx'.2⟩⟩
          rintro rfl; exact hnot12 h2x.symm
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨h12, hu1S⟩)
        have h3 := Finset.card_erase_of_mem hu2S
        omega
      have hdu2_eq3 : (G.neighborFinset u2 ∩ S).card = 3 := by
        have := hmin u2 hu2S; omega
      let T := (S.erase u1).erase u2
      have hTc : T.card = 3 := by have : T.card + 1 = (S.erase u1).card := Finset.card_erase_add_one hu2_er; omega
      have hTS : T ⊆ S := (Finset.erase_subset u2 _).trans (Finset.erase_subset u1 S)
      have hu1_T : ∀ t ∈ T, G.Adj u1 t := by
        intro t ht
        have ht_er : t ∈ S.erase u1 := Finset.mem_of_mem_erase ht
        have htu2 : t ≠ u2 := Finset.ne_of_mem_erase ht
        by_contra hn
        have : t ∈ (S.erase u1) \ (G.neighborFinset u1 ∩ S) :=
          Finset.mem_sdiff.mpr ⟨ht_er, fun hm => hn ((SimpleGraph.mem_neighborFinset G u1 t).mp (Finset.mem_inter.mp hm).1)⟩
        rw [hu2_eq, Finset.mem_singleton] at this
        exact htu2 this
      have hu2_T : ∀ t ∈ T, G.Adj u2 t := by
        have hsub : G.neighborFinset u2 ∩ S ⊆ T := by
          intro t ht
          have ht' := Finset.mem_inter.mp ht
          have h2t := (SimpleGraph.mem_neighborFinset G u2 t).mp ht'.1
          refine Finset.mem_erase.mpr ⟨(G.ne_of_adj h2t).symm, Finset.mem_erase.mpr ⟨?_, ht'.2⟩⟩
          rintro rfl; exact hnot12 h2t.symm
        have heq : G.neighborFinset u2 ∩ S = T := Finset.eq_of_subset_of_card_le hsub (by omega)
        intro t ht
        rw [← heq] at ht
        exact (SimpleGraph.mem_neighborFinset G u2 t).mp (Finset.mem_inter.mp ht).1
      have hex_T : ∃ a ∈ T, ∃ b ∈ T, G.Adj a b := by
        by_contra hno; push Not at hno
        have hTe0 : edgeCount G T = 0 := (edgeCount_eq_zero_iff G T).mpr hno
        have hstep1 := edgeCount_insert G (Finset.notMem_erase u2 (S.erase u1))
        rw [Finset.insert_erase hu2_er] at hstep1
        change edgeCount G (S.erase u1) = edgeCount G T + (G.neighborFinset u2 ∩ T).card at hstep1
        have h2c : (G.neighborFinset u2 ∩ T).card ≤ 3 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
        omega
      obtain ⟨a, haT, b, hbT, hab⟩ := hex_T
      obtain ⟨c, hcT, hca, hcb⟩ := exists_third_mem (by omega : 3 ≤ T.card) a b
      have hne1 : ∀ t ∈ T, u1 ≠ t := fun t ht => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)).symm
      have hne2 : ∀ t ∈ T, u2 ≠ t := fun t ht => (Finset.ne_of_mem_erase ht).symm
      exact hfree (five_cycle_of_vertices
        (hne1 a haT) (hne1 b hbT) h12 (hne1 c hcT)
        (G.ne_of_adj hab) (hne2 a haT).symm hca.symm
        (hne2 b hbT).symm hcb.symm (hne2 c hcT)
        (hu1_T a haT) hab (hu2_T b hbT).symm (hu2_T c hcT) (hu1_T c hcT).symm)
    · -- deg_S(u1) <= 2: then edgeCount (S.erase u1) = 6 (a K_4!) and deg_S(u1) = 2 -> contradicts k4_ext_le_one!
      have hd2 : (G.neighborFinset u1 ∩ S).card = 2 := by omega
      have h6 : edgeCount G (S.erase u1) = 6 := by omega
      have hK4 : IsCliqueOn G (S.erase u1) :=
        clique_of_two_mul_edgeCount_eq G (by rw [hS4c, h6])
      have hle1 := k4_ext_le_one hfree hS4c hK4 (Finset.notMem_erase u1 S)
      rw [hnbr_eq] at hle1
      omega

/-- Mantel's theorem on a triangle-free induced subgraph `G[S]`. -/
private lemma mantel_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (htri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) :
    4 * edgeCount G S ≤ S.card * S.card := by
  classical
  by_cases hemp : S = ∅
  · subst hemp; simp [edgeCount_empty]
  · obtain ⟨v, hvS, hmax⟩ := S.exists_max_image (fun x => (G.neighborFinset x ∩ S).card)
      (Finset.nonempty_iff_ne_empty.mpr hemp)
    let N := G.neighborFinset v ∩ S
    let M := S \ N
    have hNS : N ⊆ S := Finset.inter_subset_right
    have hMN : Disjoint M N := Finset.disjoint_sdiff.symm
    have hMNu : M ∪ N = S := by rw [Finset.union_comm]; exact Finset.union_sdiff_of_subset hNS
    have hNind : IsIndepOn G N := by
      intro a ha b hb hab
      have ha' := Finset.mem_inter.mp ha
      have hb' := Finset.mem_inter.mp hb
      exact htri v hvS a ha'.2 b hb'.2
        ⟨(SimpleGraph.mem_neighborFinset G v a).mp ha'.1, hab,
         ((SimpleGraph.mem_neighborFinset G v b).mp hb'.1).symm⟩
    have hNe0 : edgeCount G N = 0 := (edgeCount_eq_zero_iff G N).mpr hNind
    have hsplit : edgeCount G S = edgeCount G M + crossSum G M N := by
      have := edgeCount_union G hMN
      rw [hMNu, hNe0, add_zero] at this
      exact this
    have hsumM : 2 * edgeCount G M + crossSum G M N = ∑ u ∈ M, (G.neighborFinset u ∩ S).card := by
      rw [two_mul_edgeCount]; unfold degSum crossSum
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← hMNu, inter_union_left_eq,
        Finset.card_union_of_disjoint (hMN.mono Finset.inter_subset_right Finset.inter_subset_right)]
    have hMle : ∑ u ∈ M, (G.neighborFinset u ∩ S).card ≤ M.card * N.card := by
      calc ∑ u ∈ M, (G.neighborFinset u ∩ S).card
          ≤ ∑ _u ∈ M, N.card := Finset.sum_le_sum fun u hu => hmax u (Finset.sdiff_subset hu)
        _ = M.card * N.card := by simp
    have he_le : edgeCount G S ≤ M.card * N.card := by omega
    have hMc : M.card + N.card = S.card := by
      rw [← hMNu, Finset.card_union_of_disjoint hMN]
    have h4 : 4 * (M.card * N.card) ≤ (M.card + N.card) * (M.card + N.card) := by
      zify
      nlinarith [sq_nonneg ((M.card : ℤ) - N.card)]
    rw [hMc] at h4
    omega

/-- Turán bound `ex(m, C_5)` for every `C_5`-free induced subgraph on `m ≤ 10` vertices. -/
private lemma ex_c5_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G) (S : Finset V) (hSle : S.card ≤ 10) :
    edgeCount G S ≤ exC5 S.card := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    have hn_le : n ≤ 10 := by omega
    by_cases h4 : n ≤ 4
    · have hle := two_mul_edgeCount_le G S
      rw [hn] at hle
      interval_cases n <;> simp [exC5] <;> omega
    · by_cases h5 : n = 5
      · subst h5
        simpa [exC5] using ex_c5_le_five hfree hn
      · have hge6 : 6 ≤ n := by omega
        by_cases htri : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
        · -- Check if G[S] contains a K_4
          by_cases hk4 : ∃ Q ⊆ S, Q.card = 4 ∧ IsCliqueOn G Q
          · rcases hk4 with ⟨Q, hQS, hQc, hQ⟩
            let R := S \ Q
            have hRS : R ⊆ S := Finset.sdiff_subset
            have hRc : R.card = n - 4 := by rw [Finset.card_sdiff_of_subset hQS, hn, hQc]
            have hQR : Disjoint Q R := Finset.disjoint_sdiff
            have hQRu : Q ∪ R = S := Finset.union_sdiff_of_subset hQS
            have heQ : edgeCount G Q = 6 := by
              have := two_mul_edgeCount_of_clique G hQ; rw [hQc] at this; omega
            have hcross : crossSum G Q R ≤ R.card := by
              rw [crossSum_comm]
              calc ∑ w ∈ R, (G.neighborFinset w ∩ Q).card
                  ≤ ∑ _w ∈ R, 1 := Finset.sum_le_sum fun w hw =>
                    k4_ext_le_one hfree hQc hQ (Finset.mem_sdiff.mp hw).2
                _ = R.card := by simp
            have heR := ih R.card (by omega) R (by omega) rfl
            have hsplit := edgeCount_union G hQR
            rw [hQRu, heQ] at hsplit
            rw [hRc] at heR hcross
            interval_cases n <;> simp [exC5] at heR ⊢ <;> omega
          · -- G[S] has a K_3 T and NO K_4!
            push Not at hk4
            rcases htri with ⟨a, haS, b, hbS, c, hcS, hab, hbc, hca⟩
            have hab_ne := G.ne_of_adj hab
            have hbc_ne := G.ne_of_adj hbc
            have hac_ne := (G.ne_of_adj hca).symm
            let T : Finset V := {a, b, c}
            have hTS : T ⊆ S := by
              intro x hx; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            have hTc : T.card = 3 := by
              simp only [T]
              rw [Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne]), Finset.card_pair hbc_ne]
            have hT : IsCliqueOn G T := by
              intro x hx y hy hxy
              simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx hy
              rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
                first | exact False.elim (hxy rfl) | exact hab | exact hab.symm |
                  exact hbc | exact hbc.symm | exact hca | exact hca.symm
            have heT : edgeCount G T = 3 := by
              have := two_mul_edgeCount_of_clique G hT; rw [hTc] at this; omega
            let R := S \ T
            have hRS : R ⊆ S := Finset.sdiff_subset
            have hRc : R.card = n - 3 := by rw [Finset.card_sdiff_of_subset hTS, hn, hTc]
            have hTR : Disjoint T R := Finset.disjoint_sdiff
            have hTRu : T ∪ R = S := Finset.union_sdiff_of_subset hTS
            have hdegT_le2 : ∀ w ∈ R, (G.neighborFinset w ∩ T).card ≤ 2 := by
              intro w hw
              by_contra hgt; push Not at hgt
              have heq : G.neighborFinset w ∩ T = T :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
              refine hk4 (insert w T) (Finset.insert_subset (hRS hw) hTS)
                (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hw).2, hTc]) ?_
              intro x hx y hy hxy
              simp only [Finset.mem_insert] at hx hy
              rcases hx with hxw | hxT <;> rcases hy with hyw | hyT
              · exact False.elim (hxy (hxw.trans hyw.symm))
              · rw [hxw]; have : y ∈ G.neighborFinset w ∩ T := by rw [heq]; exact hyT
                exact (SimpleGraph.mem_neighborFinset G w y).mp (Finset.mem_inter.mp this).1
              · rw [hyw]; have : x ∈ G.neighborFinset w ∩ T := by rw [heq]; exact hxT
                exact ((SimpleGraph.mem_neighborFinset G w x).mp (Finset.mem_inter.mp this).1).symm
              · exact hT x hxT y hyT hxy
            let R2 := R.filter (fun w => (G.neighborFinset w ∩ T).card = 2)
            let R1 := R.filter (fun w => (G.neighborFinset w ∩ T).card = 1)
            let R0 := R.filter (fun w => (G.neighborFinset w ∩ T).card = 0)
            have hR2R : R2 ⊆ R := Finset.filter_subset _ R
            have hR1R : R1 ⊆ R := Finset.filter_subset _ R
            have hR0R : R0 ⊆ R := Finset.filter_subset _ R
            have hRpart : R2 ∪ (R1 ∪ R0) = R := by
              ext w; simp only [R2, R1, R0, Finset.mem_union, Finset.mem_filter]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hw; have := hdegT_le2 w hw
                rcases (show (G.neighborFinset w ∩ T).card = 2 ∨ (G.neighborFinset w ∩ T).card = 1 ∨
                    (G.neighborFinset w ∩ T).card = 0 by omega) with h | h | h
                · exact Or.inl ⟨hw, h⟩
                · exact Or.inr (Or.inl ⟨hw, h⟩)
                · exact Or.inr (Or.inr ⟨hw, h⟩)
            have hd21 : Disjoint R2 R1 := by
              rw [Finset.disjoint_left]; intro w h2 h1
              have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h1).2; omega
            have hd20 : Disjoint R2 R0 := by
              rw [Finset.disjoint_left]; intro w h2 h0
              have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h0).2; omega
            have hd10 : Disjoint R1 R0 := by
              rw [Finset.disjoint_left]; intro w h1 h0
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h0).2; omega
            have hRsum : R2.card + R1.card + R0.card = n - 3 := by
              have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd21, hd20⟩)
              have h2 := Finset.card_union_of_disjoint hd10
              rw [hRpart, hRc] at h1; omega
            have hno_2_21 : ∀ u ∈ R2, ∀ v ∈ R2 ∪ R1, ¬ G.Adj u v := by
              intro u hu v hv huv
              have hdu : (G.neighborFinset u ∩ T).card = 2 := (Finset.mem_filter.mp hu).2
              have hdv : 1 ≤ (G.neighborFinset v ∩ T).card := by
                rw [Finset.mem_union] at hv
                rcases hv with h | h
                · have := (Finset.mem_filter.mp h).2; omega
                · have := (Finset.mem_filter.mp h).2; omega
              obtain ⟨t2, ht2⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ T).card)
              obtain ⟨t1, ht1, h12⟩ := exists_mem_ne (by omega : 2 ≤ (G.neighborFinset u ∩ T).card) t2
              have hvR : v ∈ R := by rw [Finset.mem_union] at hv; rcases hv with h | h; exact hR2R h; exact hR1R h
              exact h12 (k3_no_cross_edge hfree hTc hT (Finset.mem_sdiff.mp (hR2R hu)).2
                (Finset.mem_sdiff.mp hvR).2 huv (Finset.mem_inter.mp ht1).2 (Finset.mem_inter.mp ht2).2
                ((SimpleGraph.mem_neighborFinset G u t1).mp (Finset.mem_inter.mp ht1).1)
                ((SimpleGraph.mem_neighborFinset G v t2).mp (Finset.mem_inter.mp ht2).1))
            have heR2 : edgeCount G R2 = 0 :=
              (edgeCount_eq_zero_iff G R2).mpr fun u hu v hv => hno_2_21 u hu v (Finset.mem_union_left R1 hv)
            have hc21 : crossSum G R2 R1 = 0 :=
              (crossSum_eq_zero_iff G R2 R1).mpr fun u hu v hv => hno_2_21 u hu v (Finset.mem_union_right R2 hv)
            have hcrossTR : crossSum G T R = 2 * R2.card + R1.card := by
              rw [crossSum_comm, ← hRpart,
                crossSum_union_left G (Finset.disjoint_union_right.mpr ⟨hd21, hd20⟩),
                crossSum_union_left G hd10]
              unfold crossSum
              have s2 : ∑ w ∈ R2, (G.neighborFinset w ∩ T).card = 2 * R2.card := by
                rw [Finset.sum_congr rfl fun w hw => (Finset.mem_filter.mp hw).2, Finset.sum_const, smul_eq_mul, mul_comm]
              have s1 : ∑ w ∈ R1, (G.neighborFinset w ∩ T).card = R1.card := by
                rw [Finset.sum_congr rfl fun w hw => (Finset.mem_filter.mp hw).2, Finset.sum_const, smul_eq_mul, mul_one]
              have s0 : ∑ w ∈ R0, (G.neighborFinset w ∩ T).card = 0 :=
                Finset.sum_eq_zero fun w hw => (Finset.mem_filter.mp hw).2
              omega
            have heS_split : edgeCount G S = 3 + 2 * R2.card + R1.card + crossSum G R2 R0 + edgeCount G (R1 ∪ R0) := by
              have h1 := edgeCount_union G hTR
              rw [hTRu, heT, hcrossTR] at h1
              have h2 := edgeCount_union G (Finset.disjoint_union_right.mpr ⟨hd21, hd20⟩)
              rw [hRpart, heR2, crossSum_union_right G hd10, hc21, zero_add] at h2
              omega
            have hR10c : (R1 ∪ R0).card = R1.card + R0.card := Finset.card_union_of_disjoint hd10
            have hR10S : R1 ∪ R0 ⊆ S := (Finset.union_subset hR1R hR0R).trans hRS
            have heR10 : edgeCount G (R1 ∪ R0) ≤ (if R1.card + R0.card = 4 then 5 else exC5 (R1.card + R0.card)) := by
              by_cases h4' : R1.card + R0.card = 4
              · rw [if_pos h4']
                exact ex_c5_no_k4_four (by omega) (hk4 (R1 ∪ R0) hR10S (by omega))
              · rw [if_neg h4']
                rw [← hR10c]
                exact ih (R1 ∪ R0).card (by omega) (R1 ∪ R0) (by omega) rfl
            have hR10_eq : R1.card + R0.card = n - 3 - R2.card := by omega
            have hR2_ub : R2.card ≤ 7 := by omega
            rw [hR10_eq] at heR10
            have hcross20 : crossSum G R2 R0 ≤ R0.card := by
              rw [crossSum_comm]
              calc ∑ v ∈ R0, (G.neighborFinset v ∩ R2).card
                  ≤ ∑ _v ∈ R0, 1 := Finset.sum_le_sum fun v hv => by
                    refine Finset.card_le_one.mpr fun u1 hu1 u2 hu2 => ?_
                    by_contra hu12
                    have hu1R2 := (Finset.mem_inter.mp hu1).2
                    have hu2R2 := (Finset.mem_inter.mp hu2).2
                    have hv1 := (SimpleGraph.mem_neighborFinset G v u1).mp (Finset.mem_inter.mp hu1).1
                    have hv2 := (SimpleGraph.mem_neighborFinset G v u2).mp (Finset.mem_inter.mp hu2).1
                    have hd1 : (G.neighborFinset u1 ∩ T).card = 2 := (Finset.mem_filter.mp hu1R2).2
                    have hd2 : (G.neighborFinset u2 ∩ T).card = 2 := (Finset.mem_filter.mp hu2R2).2
                    obtain ⟨t1, ht1⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u1 ∩ T).card)
                    obtain ⟨t2, ht2, ht21⟩ := exists_mem_ne (by omega : 2 ≤ (G.neighborFinset u2 ∩ T).card) t1
                    have ht1T := (Finset.mem_inter.mp ht1).2
                    have ht2T := (Finset.mem_inter.mp ht2).2
                    have hu1t1 := (SimpleGraph.mem_neighborFinset G u1 t1).mp (Finset.mem_inter.mp ht1).1
                    have hu2t2 := (SimpleGraph.mem_neighborFinset G u2 t2).mp (Finset.mem_inter.mp ht2).1
                    have ht12 : G.Adj t1 t2 := hT t1 ht1T t2 ht2T ht21.symm
                    have hne_20 : ∀ u ∈ R2, u ≠ v := fun u hu h => Finset.disjoint_left.mp hd20 hu (h ▸ hv)
                    have hne_RT : ∀ r ∈ R, ∀ t ∈ T, r ≠ t := fun r hr t ht h => (Finset.mem_sdiff.mp hr).2 (h ▸ ht)
                    exact hfree (five_cycle_of_vertices
                      (hne_RT u1 (hR2R hu1R2) t1 ht1T) (hne_RT u1 (hR2R hu1R2) t2 ht2T) hu12 (hne_20 u1 hu1R2)
                      ht21.symm (hne_RT u2 (hR2R hu2R2) t1 ht1T).symm (hne_RT v (hR0R hv) t1 ht1T).symm
                      (hne_RT u2 (hR2R hu2R2) t2 ht2T).symm (hne_RT v (hR0R hv) t2 ht2T).symm (hne_20 u2 hu2R2)
                      hu1t1 ht12 hu2t2.symm hv2.symm hv1)
                _ = R0.card := by simp
            interval_cases n <;> interval_cases h2c : R2.card <;>
              simp [exC5] at heR10 ⊢ <;> omega
        · push Not at htri
          have hm := mantel_le (fun a ha b hb c hc ⟨h1, h2, h3⟩ => htri a ha b hb c hc h1 h2 h3)
          rw [hn] at hm
          interval_cases n <;> simp [exC5] <;> omega

/-- If `C ⊆ B1` shares a common neighbor `a ∈ A`, no edge `u1 ~ u2` in `B0` can touch distinct `z1, z2 ∈ C`. -/
private lemma no_cross_common_nbr {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hfree : ¬ cycleGraph 5 ⊑ G)
    {A B0 C : Finset V} (hAB0 : Disjoint A B0) (hAC : Disjoint A C) (hB0C : Disjoint B0 C)
    (hcom : ∃ a ∈ A, ∀ z ∈ C, G.Adj z a)
    {u1 u2 : V} (hu1 : u1 ∈ B0) (hu2 : u2 ∈ B0) (hu12 : G.Adj u1 u2)
    {z1 z2 : V} (hz1 : z1 ∈ C) (hz2 : z2 ∈ C) (he1 : G.Adj u1 z1) (he2 : G.Adj u2 z2) :
    z1 = z2 := by
  rcases hcom with ⟨a, haA, haC⟩
  by_contra hz12
  have hne01 : ∀ u ∈ B0, ∀ z ∈ C, u ≠ z := fun u hu z hz h => Finset.disjoint_left.mp hB0C hu (h ▸ hz)
  have hne0A : ∀ u ∈ B0, u ≠ a := fun u hu h => Finset.disjoint_right.mp hAB0 hu (h ▸ haA)
  have hne1A : ∀ z ∈ C, z ≠ a := fun z hz h => Finset.disjoint_right.mp hAC hz (h ▸ haA)
  exact hfree (five_cycle_of_vertices
    (G.ne_of_adj hu12) (hne01 u1 hu1 z2 hz2) (hne0A u1 hu1) (hne01 u1 hu1 z1 hz1)
    (hne01 u2 hu2 z2 hz2) (hne0A u2 hu2) (hne01 u2 hu2 z1 hz1)
    (hne1A z2 hz2) (Ne.symm hz12) (hne1A z1 hz1).symm
    hu12 he2 (haC z2 hz2) (haC z1 hz1).symm he1.symm)

/-- If `B0` is a `K_3` and `C` shares a common `A`-neighbor, `crossSum G B0 C ≤ max 3 C.card`. -/
private lemma k3_comp_cross_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : ¬ cycleGraph 5 ⊑ G)
    {A B0 C : Finset V} (hAB0 : Disjoint A B0) (hAC : Disjoint A C) (hB0C : Disjoint B0 C)
    (hcom : ∃ a ∈ A, ∀ z ∈ C, G.Adj z a)
    (hB0c : B0.card = 3) (hB0k : IsCliqueOn G B0) :
    crossSum G B0 C ≤ max 3 C.card := by
  classical
  by_cases h1 : ∀ u1 ∈ B0, ∀ u2 ∈ B0, ∀ z1 ∈ C, ∀ z2 ∈ C, G.Adj u1 z1 → G.Adj u2 z2 → z1 = z2
  · by_cases hex : ∃ z0 ∈ C, ∃ u0 ∈ B0, G.Adj u0 z0
    · rcases hex with ⟨z0, hz0, u0, hu0, he0⟩
      have hsub : ∀ u ∈ B0, G.neighborFinset u ∩ C ⊆ {z0} := by
        intro u hu z hz
        have hz' := Finset.mem_inter.mp hz
        rw [Finset.mem_singleton]
        exact h1 u hu u0 hu0 z hz'.2 z0 hz0 ((SimpleGraph.mem_neighborFinset G u z).mp hz'.1) he0
      have hle : crossSum G B0 C ≤ B0.card := by
        unfold crossSum
        calc ∑ u ∈ B0, (G.neighborFinset u ∩ C).card
            ≤ ∑ _u ∈ B0, 1 := Finset.sum_le_sum fun u hu => by
              have := Finset.card_le_card (hsub u hu); simpa using this
          _ = B0.card := by simp
      omega
    · push Not at hex
      have h0 := (crossSum_eq_zero_iff G B0 C).mpr fun u hu z hz => hex z hz u hu
      omega
  · push Not at h1
    rcases h1 with ⟨u1, hu1, u2, hu2, z1, hz1, z2, hz2, he1, he2, hz12⟩
    have hu12 : u1 = u2 := by
      by_contra hne
      exact hz12 (no_cross_common_nbr hfree hAB0 hAC hB0C hcom hu1 hu2 (hB0k u1 hu1 u2 hu2 hne) hz1 hz2 he1 he2)
    subst u2
    have hother0 : ∀ u ∈ B0, u ≠ u1 → (G.neighborFinset u ∩ C).card = 0 := by
      intro u hu huu1
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      have hz' := Finset.mem_inter.mp hz
      have huz := (SimpleGraph.mem_neighborFinset G u z).mp hz'.1
      by_cases hzz1 : z = z1
      · subst z
        exact hz12 (no_cross_common_nbr hfree hAB0 hAC hB0C hcom hu hu1 (hB0k u hu u1 hu1 huu1) hz1 hz2 huz he2)
      · exact hzz1 (no_cross_common_nbr hfree hAB0 hAC hB0C hcom hu hu1 (hB0k u hu u1 hu1 huu1) hz'.2 hz1 huz he1)
    have hle : crossSum G B0 C ≤ C.card := by
      unfold crossSum
      rw [← Finset.add_sum_erase _ _ hu1]
      have hrest : ∑ u ∈ B0.erase u1, (G.neighborFinset u ∩ C).card = 0 :=
        Finset.sum_eq_zero fun u hu => hother0 u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)
      rw [hrest, add_zero]
      exact Finset.card_le_card Finset.inter_subset_right
    omega

/-- Helper for `b1_profile_with_bounds`: W3 cross bound on a `K_2` component `{u, w} ⊆ B1`. -/
private lemma b1_k2_w3_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : ¬ cycleGraph 5 ⊑ G)
    {B0 B1 : Finset V} (hB01 : Disjoint B0 B1) {u w : V} (huw_ne : u ≠ w)
    (hCB1 : ({u, w} : Finset V) ⊆ B1) (huw : G.Adj u w)
    (hB02 : B0.card = 2) {bs : V} (hbs0 : bs ∉ B0) (hbs1 : bs ∉ B1)
    (hba : ∀ x ∈ B0, G.Adj x bs) :
    crossSum G B0 {u, w} ≤ 2 := by
  classical
  have hCcard2 : ({u, w} : Finset V).card = 2 := Finset.card_pair huw_ne
  obtain ⟨x, y, hxy, hB0eq⟩ := Finset.card_eq_two.mp hB02
  have hx0 : x ∈ B0 := by rw [hB0eq]; simp
  have hy0 : y ∈ B0 := by rw [hB0eq]; simp
  have hno_xw_yu : ∀ p q : V, p ∈ B0 → q ∈ B0 → p ≠ q →
      ∀ c1 c2 : V, c1 ∈ ({u, w} : Finset V) → c2 ∈ ({u, w} : Finset V) → c1 ≠ c2 →
      G.Adj c1 c2 → ¬ (G.Adj p c1 ∧ G.Adj q c2) := by
    intro p q hp hq hpq c1 c2 hc1 hc2 hc12 hcc ⟨hpc1, hqc2⟩
    have hne01 : ∀ t ∈ B0, ∀ z ∈ ({u, w} : Finset V), t ≠ z := fun t ht z hz h =>
      Finset.disjoint_left.mp hB01 ht (h ▸ hCB1 hz)
    exact hfree (five_cycle_of_vertices
      (fun (h : p = bs) => hbs0 (h ▸ hp)) hpq (hne01 p hp c2 hc2) (hne01 p hp c1 hc1)
      (fun (h : bs = q) => hbs0 (h ▸ hq)) (fun (h : bs = c2) => hbs1 (h ▸ hCB1 hc2))
      (fun (h : bs = c1) => hbs1 (h ▸ hCB1 hc1))
      (hne01 q hq c2 hc2) (hne01 q hq c1 hc1) hc12.symm
      (hba p hp) (hba q hq).symm hqc2 hcc.symm hpc1.symm)
  unfold crossSum
  rw [hB0eq, Finset.sum_pair hxy]
  have hdx_le : (G.neighborFinset x ∩ {u, w}).card ≤ 2 := by
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset x) (s₂ := {u, w}))
    rwa [hCcard2] at this
  have hdy_le : (G.neighborFinset y ∩ {u, w}).card ≤ 2 := by
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset y) (s₂ := {u, w}))
    rwa [hCcard2] at this
  by_cases hdx2 : (G.neighborFinset x ∩ {u, w}).card = 2
  · have hxu : G.Adj x u := by
      have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by omega : ({u, w} : Finset V).card ≤ (G.neighborFinset x ∩ {u, w}).card)
      have : u ∈ G.neighborFinset x ∩ {u, w} := by rw [heq]; simp
      exact (SimpleGraph.mem_neighborFinset G x u).mp (Finset.mem_inter.mp this).1
    have hxw : G.Adj x w := by
      have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by omega : ({u, w} : Finset V).card ≤ (G.neighborFinset x ∩ {u, w}).card)
      have : w ∈ G.neighborFinset x ∩ {u, w} := by rw [heq]; simp
      exact (SimpleGraph.mem_neighborFinset G x w).mp (Finset.mem_inter.mp this).1
    have hdy0 : (G.neighborFinset y ∩ {u, w}).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz; have hz' := Finset.mem_inter.mp hz
      have hyz := (SimpleGraph.mem_neighborFinset G y z).mp hz'.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz'.2 with hzu | hzw
      · rw [hzu] at hyz; exact hno_xw_yu x y hx0 hy0 hxy w u (by simp) (by simp) huw_ne.symm huw.symm ⟨hxw, hyz⟩
      · rw [hzw] at hyz; exact hno_xw_yu x y hx0 hy0 hxy u w (by simp) (by simp) huw_ne huw ⟨hxu, hyz⟩
    omega
  · by_cases hdy2 : (G.neighborFinset y ∩ {u, w}).card = 2
    · have hyu : G.Adj y u := by
        have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by omega : ({u, w} : Finset V).card ≤ (G.neighborFinset y ∩ {u, w}).card)
        have : u ∈ G.neighborFinset y ∩ {u, w} := by rw [heq]; simp
        exact (SimpleGraph.mem_neighborFinset G y u).mp (Finset.mem_inter.mp this).1
      have hyw : G.Adj y w := by
        have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by omega : ({u, w} : Finset V).card ≤ (G.neighborFinset y ∩ {u, w}).card)
        have : w ∈ G.neighborFinset y ∩ {u, w} := by rw [heq]; simp
        exact (SimpleGraph.mem_neighborFinset G y w).mp (Finset.mem_inter.mp this).1
      have hdx0 : (G.neighborFinset x ∩ {u, w}).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz; have hz' := Finset.mem_inter.mp hz
        have hxz := (SimpleGraph.mem_neighborFinset G x z).mp hz'.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
        rcases hz'.2 with hzu | hzw
        · rw [hzu] at hxz; exact hno_xw_yu y x hy0 hx0 hxy.symm w u (by simp) (by simp) huw_ne.symm huw.symm ⟨hyw, hxz⟩
        · rw [hzw] at hxz; exact hno_xw_yu y x hy0 hx0 hxy.symm u w (by simp) (by simp) huw_ne huw ⟨hyu, hxz⟩
      omega
    · omega

/-- Helper for `b1_profile_with_bounds`: W3 cross bound on a star component `C ⊆ B1` with center `u`. -/
private lemma b1_star_w3_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : ¬ cycleGraph 5 ⊑ G)
    {B0 B1 C : Finset V} (hB01 : Disjoint B0 B1) (hCB1 : C ⊆ B1)
    {u : V} (huC : u ∈ C) (hs_ge2 : 2 ≤ (C.erase u).card) (hu_adj : ∀ w ∈ C.erase u, G.Adj u w)
    (hB02 : B0.card = 2) {bs : V} (hbs0 : bs ∉ B0) (hbs1 : bs ∉ B1)
    (hba : ∀ x ∈ B0, G.Adj x bs) :
    crossSum G B0 C ≤ 2 * (C.erase u).card := by
  classical
  let L := C.erase u
  have hLS : L ⊆ B1 := (Finset.erase_subset u C).trans hCB1
  have huB1 : u ∈ B1 := hCB1 huC
  have hCeq : insert u L = C := Finset.insert_erase huC
  have huL : u ∉ L := Finset.notMem_erase u C
  obtain ⟨x, y, hxy, hB0eq⟩ := Finset.card_eq_two.mp hB02
  have hx0 : x ∈ B0 := by rw [hB0eq]; simp
  have hy0 : y ∈ B0 := by rw [hB0eq]; simp
  have hno_u_l : ∀ p q : V, p ∈ B0 → q ∈ B0 → p ≠ q →
      ∀ l ∈ L, ¬ (G.Adj p u ∧ G.Adj q l) := by
    intro p q hp hq hpq l hl ⟨hpu, hql⟩
    have hne01 : ∀ t ∈ B0, ∀ z ∈ C, t ≠ z := fun t ht z hz h =>
      Finset.disjoint_left.mp hB01 ht (h ▸ hCB1 hz)
    have hul_ne : u ≠ l := (Finset.ne_of_mem_erase hl).symm
    exact hfree (five_cycle_of_vertices
      (fun (h : p = bs) => hbs0 (h ▸ hp)) hpq (hne01 p hp l (Finset.mem_of_mem_erase hl)) (hne01 p hp u huC)
      (fun (h : bs = q) => hbs0 (h ▸ hq)) (fun (h : bs = l) => hbs1 (h ▸ hLS hl))
      (fun (h : bs = u) => hbs1 (h ▸ huB1))
      (hne01 q hq l (Finset.mem_of_mem_erase hl)) (hne01 q hq u huC) hul_ne.symm
      (hba p hp) (hba q hq).symm hql (hu_adj l hl).symm hpu.symm)
  have hsplitC : crossSum G B0 C = crossSum G B0 {u} + crossSum G B0 L := by
    have hd : Disjoint ({u} : Finset V) L := Finset.disjoint_singleton_left.mpr huL
    have hu_eq : ({u} : Finset V) ∪ L = C := by rw [Finset.singleton_union]; exact hCeq
    rw [← hu_eq, crossSum_union_right G hd]
  have hL_deg_zero : ∀ p ∈ B0, (∀ l ∈ L, ¬ G.Adj p l) → (G.neighborFinset p ∩ L).card = 0 := by
    intro p _ hno; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro l hl; have hl' := Finset.mem_inter.mp hl
    exact hno l hl'.2 ((SimpleGraph.mem_neighborFinset G p l).mp hl'.1)
  have hxu_c : (G.neighborFinset x ∩ {u}).card = if G.Adj x u then 1 else 0 := by
    by_cases h : G.Adj x u
    · rw [if_pos h]
      have : G.neighborFinset x ∩ {u} = {u} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
        constructor; exact fun hz => hz.2; rintro rfl; exact ⟨h, rfl⟩
      rw [this, Finset.card_singleton]
    · rw [if_neg h, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz; have hz' := Finset.mem_inter.mp hz
      have hzu : z = u := Finset.mem_singleton.mp hz'.2
      subst z; exact h ((SimpleGraph.mem_neighborFinset G x u).mp hz'.1)
  have hyu_c : (G.neighborFinset y ∩ {u}).card = if G.Adj y u then 1 else 0 := by
    by_cases h : G.Adj y u
    · rw [if_pos h]
      have : G.neighborFinset y ∩ {u} = {u} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
        constructor; exact fun hz => hz.2; rintro rfl; exact ⟨h, rfl⟩
      rw [this, Finset.card_singleton]
    · rw [if_neg h, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz; have hz' := Finset.mem_inter.mp hz
      have hzu : z = u := Finset.mem_singleton.mp hz'.2
      subst z; exact h ((SimpleGraph.mem_neighborFinset G y u).mp hz'.1)
  change crossSum G B0 C ≤ 2 * L.card
  rw [hsplitC]; unfold crossSum
  rw [hB0eq, Finset.sum_pair hxy, Finset.sum_pair hxy, hxu_c, hyu_c]
  have hdxL : (G.neighborFinset x ∩ L).card ≤ L.card := Finset.card_le_card Finset.inter_subset_right
  have hdyL : (G.neighborFinset y ∩ L).card ≤ L.card := Finset.card_le_card Finset.inter_subset_right
  have hLge2 : 2 ≤ L.card := hs_ge2
  by_cases hxu : G.Adj x u <;> by_cases hyu : G.Adj y u
  · have h1 := hL_deg_zero x hx0 fun l hl hxl => hno_u_l y x hy0 hx0 hxy.symm l hl ⟨hyu, hxl⟩
    have h2 := hL_deg_zero y hy0 fun l hl hyl => hno_u_l x y hx0 hy0 hxy l hl ⟨hxu, hyl⟩
    simp only [if_pos hxu, if_pos hyu]; omega
  · have h2 := hL_deg_zero y hy0 fun l hl hyl => hno_u_l x y hx0 hy0 hxy l hl ⟨hxu, hyl⟩
    simp only [if_pos hxu, if_neg hyu]; omega
  · have h1 := hL_deg_zero x hx0 fun l hl hxl => hno_u_l y x hy0 hx0 hxy.symm l hl ⟨hyu, hxl⟩
    simp only [if_neg hxu, if_pos hyu]; omega
  · simp only [if_neg hxu, if_neg hyu]; omega

private lemma card_add2_min1 (a b c d : ℕ) :
    2 + (a + b + c + d) = a + (b + 1) + c + d + min 1 (b + 1 + c) := by omega

private lemma card_add2_min1_min2 (a b c d : ℕ) :
    2 + (a + b + c + d + min 1 (b + c)) = a + (b + 1) + c + d + min 2 (b + 1 + c) := by omega

private lemma card_add2_t3_min1 (a b c d : ℕ) :
    2 + (a + b + c + d) = a + b + (c + 1) + d + min 1 (b + (c + 1)) := by omega

private lemma card_add2_t3_min2 (a b c d : ℕ) :
    2 + (a + b + c + d + min 1 (b + c)) = a + b + (c + 1) + d + min 2 (b + (c + 1)) := by omega

set_option maxHeartbeats 800000 in
/-- Peeling profile for `B_1` together with the three universal `crossSum G B0 B1` bounds! -/
private lemma b1_profile_with_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G)
    {A B0 : Finset V} (hAB0 : Disjoint A B0)
    (B1 : Finset V) (hAB1 : Disjoint A B1) (hB01 : Disjoint B0 B1)
    (hP4 : P4FreeOn G B1)
    (huniqA : ∀ z ∈ B1, ∃ a ∈ A, G.Adj z a)
    (hsameA : ∀ z1 ∈ B1, ∀ z2 ∈ B1, G.Adj z1 z2 → ∀ a1 ∈ A, ∀ a2 ∈ A, G.Adj z1 a1 → G.Adj z2 a2 → a1 = a2) :
    ∃ (b1_0 b1_k2 b1_t3 b1_sl b1_sc : ℕ) (I0 I1 I2 : Finset V),
      b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = B1.card ∧
      2 * b1_sc ≤ b1_sl ∧ b1_sl ≤ B1.card * b1_sc ∧
      edgeCount G B1 = b1_k2 + 3 * b1_t3 + b1_sl ∧
      I0 ⊆ B1 ∧ I0.card = b1_0 + b1_k2 + b1_t3 + b1_sl ∧ edgeCount G I0 = 0 ∧
      I1 ⊆ B1 ∧ I1.card = b1_0 + b1_k2 + b1_t3 + b1_sl + min 1 (b1_k2 + b1_t3) ∧ edgeCount G I1 ≤ 1 ∧
      I2 ⊆ B1 ∧ I2.card = b1_0 + b1_k2 + b1_t3 + b1_sl + min 2 (b1_k2 + b1_t3) ∧ edgeCount G I2 ≤ 2 ∧
      crossSum G B0 B1 + 2 * B0.card * b1_t3 ≤ B0.card * B1.card ∧
      ((B0.card = 3 ∧ IsCliqueOn G B0) →
        crossSum G B0 B1 ≤ 3 * b1_0 + 3 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc) ∧
      ((B0.card = 2 ∧ ∃ bstar : V, bstar ∉ B0 ∧ bstar ∉ B1 ∧ ∀ u ∈ B0, G.Adj u bstar) →
        crossSum G B0 B1 ≤ 2 * (b1_0 + b1_k2 + b1_t3 + b1_sl)) := by
  classical
  induction hn : B1.card using Nat.strong_induction_on generalizing B1 with
  | h n ih =>
    by_cases hemp : B1 = ∅
    · subst hemp
      refine ⟨0, 0, 0, 0, 0, ∅, ∅, ∅, by simp at hn; omega, by omega, by simp, by simp [edgeCount_empty],
        by simp, by simp, by simp [edgeCount_empty],
        by simp, by simp, by simp [edgeCount_empty],
        by simp, by simp, by simp [edgeCount_empty],
        by simp [crossSum], fun _ => by simp [crossSum], fun _ => by simp [crossSum]⟩
    · obtain ⟨C, hCB1, hCne, hclosed, hCtype⟩ :=
        p4_free_exists_component hP4 (Finset.nonempty_iff_ne_empty.mpr hemp)
      let R := B1 \ C
      have hRB1 : R ⊆ B1 := Finset.sdiff_subset
      have hCR : Disjoint C R := Finset.disjoint_sdiff
      have hCRu : C ∪ R = B1 := Finset.union_sdiff_of_subset hCB1
      have hRc : R.card < n := by
        have h1 : R.card = B1.card - C.card := Finset.card_sdiff_of_subset hCB1
        have h2 := Finset.card_pos.mpr hCne
        have h3 := Finset.card_le_card hCB1
        omega
      have hnoCross : ∀ c ∈ C, ∀ r ∈ R, ¬ G.Adj c r := fun c hc r hr hcr =>
        (Finset.mem_sdiff.mp hr).2 (hclosed c hc r (hRB1 hr) hcr)
      have hcross_B0 : crossSum G B0 B1 = crossSum G B0 C + crossSum G B0 R := by
        rw [← hCRu, crossSum_union_right G hCR]
      have hedge_split : edgeCount G B1 = edgeCount G C + edgeCount G R := by
        rw [← hCRu, edgeCount_union G hCR, (crossSum_eq_zero_iff G C R).mpr hnoCross, add_zero]
      have hcard_split : C.card + R.card = n := by
        rw [← hn, ← hCRu, Finset.card_union_of_disjoint hCR]
      have hR_le_n : R.card ≤ n := by omega
      obtain ⟨r0, rk2, rt3, rsl, rsc, J0, J1, J2, hRsum, hrsl_lo, hrsl_hi, heR,
        hJ0R, hJ0c, hJ0e, hJ1R, hJ1c, hJ1e, hJ2R, hJ2c, hJ2e, hW1R, hW2R, hW3R⟩ :=
        ih R.card hRc R (hAB1.mono_right hRB1) (hB01.mono_right hRB1)
          (fun a1 h1 a2 h2 a3 h3 a4 h4 => hP4 a1 (hRB1 h1) a2 (hRB1 h2) a3 (hRB1 h3) a4 (hRB1 h4))
          (fun z hz => huniqA z (hRB1 hz))
          (fun z1 h1 z2 h2 => hsameA z1 (hRB1 h1) z2 (hRB1 h2)) rfl
      have hW3R_lift : (B0.card = 2 ∧ ∃ bstar : V, bstar ∉ B0 ∧ bstar ∉ B1 ∧ ∀ u ∈ B0, G.Adj u bstar) →
          crossSum G B0 R ≤ 2 * (r0 + rk2 + rt3 + rsl) := fun ⟨h2, bs, hbs0, hbs1, hba⟩ =>
        hW3R ⟨h2, bs, hbs0, fun h => hbs1 (hRB1 h), hba⟩
      rcases hCtype with ⟨hC1, hCe0⟩ | ⟨hC2, hCe1⟩ | ⟨hC3, hCe3⟩ | ⟨u, huC, hs_ge2, hu_adj, hindL, hCeL⟩
      · -- Isolated vertex C = {u}
        obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hC1
        have huB1 : u ∈ B1 := hCB1 (Finset.mem_singleton_self u)
        have huR : u ∉ R := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self u)
        have huJ0 : u ∉ J0 := fun h => huR (hJ0R h)
        have huJ1 : u ∉ J1 := fun h => huR (hJ1R h)
        have huJ2 : u ∉ J2 := fun h => huR (hJ2R h)
        have hu_noR : ∀ T ⊆ R, (G.neighborFinset u ∩ T).card = 0 := by
          intro T hTR; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz; have hz' := Finset.mem_inter.mp hz
          exact hnoCross u (Finset.mem_singleton_self u) z (hTR hz'.2)
            ((SimpleGraph.mem_neighborFinset G u z).mp hz'.1)
        have hCcross : crossSum G B0 {u} ≤ B0.card := by
          have := crossSum_le_mul G B0 {u}; simp at this; exact this
        refine ⟨r0 + 1, rk2, rt3, rsl, rsc, insert u J0, insert u J1, insert u J2,
          by simp at hcard_split; linarith only [hRsum, hcard_split],
          hrsl_lo, hrsl_hi.trans (Nat.mul_le_mul_right rsc hR_le_n),
          by linarith only [hedge_split, hCe0, heR],
          Finset.insert_subset huB1 (hJ0R.trans hRB1), by rw [Finset.card_insert_of_notMem huJ0, hJ0c]; ring,
          by rw [edgeCount_insert G huJ0, hJ0e, hu_noR J0 hJ0R],
          Finset.insert_subset huB1 (hJ1R.trans hRB1), by rw [Finset.card_insert_of_notMem huJ1, hJ1c]; ring,
          by rw [edgeCount_insert G huJ1, hu_noR J1 hJ1R]; linarith only [hJ1e],
          Finset.insert_subset huB1 (hJ2R.trans hRB1), by rw [Finset.card_insert_of_notMem huJ2, hJ2c]; ring,
          by rw [edgeCount_insert G huJ2, hu_noR J2 hJ2R]; linarith only [hJ2e],
          by simp at hcard_split; rw [← hcard_split, mul_add, mul_one]; linarith only [hcross_B0, hCcross, hW1R],
          fun hk3 => by have h2 := hW2R hk3; linarith only [hcross_B0, hCcross, h2, hk3.1],
          fun hb2 => by have h2 := hW3R_lift hb2; linarith only [hcross_B0, hCcross, h2, hb2.1]⟩
      · -- Isolated K_2 component C = {u, w}
        obtain ⟨u, w, huw_ne, rfl⟩ := Finset.card_eq_two.mp hC2
        have hCcard2 : ({u, w} : Finset V).card = 2 := Finset.card_pair huw_ne
        have hcliqC : IsCliqueOn G {u, w} := clique_of_two_mul_edgeCount_eq G (by rw [hCcard2, hCe1])
        have huw : G.Adj u w := hcliqC u (by simp) w (by simp) huw_ne
        have huB1 : u ∈ B1 := hCB1 (by simp)
        have hwB1 : w ∈ B1 := hCB1 (by simp)
        obtain ⟨a, haA, hua⟩ := huniqA u huB1
        obtain ⟨a', ha'A, hwa'⟩ := huniqA w hwB1
        have ha_eq : a = a' := hsameA u huB1 w hwB1 huw a haA a' ha'A hua hwa'
        subst ha_eq
        have hcomC : ∃ a0 ∈ A, ∀ z ∈ ({u, w} : Finset V), G.Adj z a0 :=
          ⟨a, haA, fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact hua; exact hwa'⟩
        have hdisj_sub : ∀ T ⊆ R, Disjoint ({u, w} : Finset V) T := fun T hTR => hCR.mono_right hTR
        have hu_not_J0 : u ∉ J0 := Finset.disjoint_left.mp (hdisj_sub J0 hJ0R) (by simp)
        have hu_noR : (G.neighborFinset u ∩ J0).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz; have hz' := Finset.mem_inter.mp hz
          exact hnoCross u (by simp) z (hJ0R hz'.2) ((SimpleGraph.mem_neighborFinset G u z).mp hz'.1)
        have hCcross_W1 : crossSum G B0 {u, w} ≤ 2 * B0.card := by
          have := crossSum_le_mul G B0 {u, w}; rw [hCcard2] at this; omega
        have hCcross_W2 : (B0.card = 3 ∧ IsCliqueOn G B0) → crossSum G B0 {u, w} ≤ 3 := fun ⟨h3, hk⟩ => by
          have := k3_comp_cross_le hfree hAB0 (hAB1.mono_right hCB1) (hB01.mono_right hCB1) hcomC h3 hk
          rw [hCcard2] at this; omega
        have hCcross_W3 : (B0.card = 2 ∧ ∃ bstar : V, bstar ∉ B0 ∧ bstar ∉ B1 ∧ ∀ x ∈ B0, G.Adj x bstar) →
            crossSum G B0 {u, w} ≤ 2 := fun ⟨h2, _, hbs0, hbs1, hba⟩ =>
          b1_k2_w3_bound hfree hB01 huw_ne hCB1 huw h2 hbs0 hbs1 hba
        refine ⟨r0, rk2 + 1, rt3, rsl, rsc, insert u J0, {u, w} ∪ J0, {u, w} ∪ J1,
          by rw [hCcard2] at hcard_split; linarith only [hRsum, hcard_split],
          hrsl_lo, hrsl_hi.trans (Nat.mul_le_mul_right rsc hR_le_n),
          by linarith only [hedge_split, hCe1, heR],
          Finset.insert_subset huB1 (hJ0R.trans hRB1), by rw [Finset.card_insert_of_notMem hu_not_J0, hJ0c]; ring,
          by rw [edgeCount_insert G hu_not_J0, hJ0e, hu_noR],
          Finset.union_subset hCB1 (hJ0R.trans hRB1),
          by rw [Finset.card_union_of_disjoint (hdisj_sub J0 hJ0R), hCcard2, hJ0c]; exact card_add2_min1 r0 rk2 rt3 rsl,
          by rw [edgeCount_union G (hdisj_sub J0 hJ0R), hCe1, hJ0e,
              (crossSum_eq_zero_iff G _ _).mpr fun a ha b hb => hnoCross a ha b (hJ0R hb)],
          Finset.union_subset hCB1 (hJ1R.trans hRB1),
          by rw [Finset.card_union_of_disjoint (hdisj_sub J1 hJ1R), hCcard2, hJ1c]; exact card_add2_min1_min2 r0 rk2 rt3 rsl,
          by rw [edgeCount_union G (hdisj_sub J1 hJ1R), hCe1,
              (crossSum_eq_zero_iff G _ _).mpr fun a ha b hb => hnoCross a ha b (hJ1R hb)]; linarith only [hJ1e],
          by rw [hCcard2] at hcard_split; rw [← hcard_split, mul_add]; linarith only [hcross_B0, hCcross_W1, hW1R],
          fun hk3 => by have h1 := hCcross_W2 hk3; have h2 := hW2R hk3; linarith only [hcross_B0, h1, h2],
          fun hb2 => by have h1 := hCcross_W3 hb2; have h2 := hW3R_lift hb2; linarith only [hcross_B0, h1, h2]⟩
      · -- Isolated K_3 component C = {u, x, y}: shares common a ∈ A, forming a K_4!
        obtain ⟨u, x, y, hux_ne, huy_ne, hxy_ne, rfl⟩ := Finset.card_eq_three.mp hC3
        have hCcard3 : ({u, x, y} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hux_ne, huy_ne]), Finset.card_pair hxy_ne]
        have hcliqC : IsCliqueOn G {u, x, y} := clique_of_two_mul_edgeCount_eq G (by rw [hCcard3, hCe3])
        have hux : G.Adj u x := hcliqC u (by simp) x (by simp) hux_ne
        have huy : G.Adj u y := hcliqC u (by simp) y (by simp) huy_ne
        have hxy : G.Adj x y := hcliqC x (by simp) y (by simp) hxy_ne
        have huB1 : u ∈ B1 := hCB1 (by simp)
        have hxB1 : x ∈ B1 := hCB1 (by simp)
        have hyB1 : y ∈ B1 := hCB1 (by simp)
        obtain ⟨a, haA, hua⟩ := huniqA u huB1
        obtain ⟨ax, haxA, hxax⟩ := huniqA x hxB1
        obtain ⟨ay, hayA, hyay⟩ := huniqA y hyB1
        have hax_eq : a = ax := hsameA u huB1 x hxB1 hux a haA ax haxA hua hxax
        have hay_eq : a = ay := hsameA u huB1 y hyB1 huy a haA ay hayA hua hyay
        subst hax_eq; subst hay_eq
        have ha_notC : a ∉ ({u, x, y} : Finset V) := fun h => Finset.disjoint_left.mp hAB1 haA (hCB1 h)
        have hQ4c : (insert a ({u, x, y} : Finset V)).card = 4 := by
          rw [Finset.card_insert_of_notMem ha_notC, hCcard3]
        have hQ4 : IsCliqueOn G (insert a ({u, x, y} : Finset V)) := by
          intro p hp q hq hpq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
            first | exact False.elim (hpq rfl) | exact hua | exact hua.symm | exact hxax | exact hxax.symm |
              exact hyay | exact hyay.symm | exact hux | exact hux.symm | exact huy | exact huy.symm |
              exact hxy | exact hxy.symm
        have hCcross_le_B0 : crossSum G B0 {u, x, y} ≤ B0.card := by
          unfold crossSum
          calc ∑ v ∈ B0, (G.neighborFinset v ∩ {u, x, y}).card
              ≤ ∑ v ∈ B0, (G.neighborFinset v ∩ insert a {u, x, y}).card :=
                Finset.sum_le_sum fun v _ => Finset.card_le_card (inter_mono_right (Finset.subset_insert a _))
            _ ≤ ∑ _v ∈ B0, 1 := Finset.sum_le_sum fun v hv => by
                refine k4_ext_le_one hfree hQ4c hQ4 ?_
                intro hm
                rcases Finset.mem_insert.mp hm with rfl | hC
                · exact Finset.disjoint_right.mp hAB0 hv haA
                · exact Finset.disjoint_left.mp hB01 hv (hCB1 hC)
            _ = B0.card := by simp
        have hdisj_sub : ∀ T ⊆ R, Disjoint ({u, x, y} : Finset V) T := fun T hTR => hCR.mono_right hTR
        have hdisj_ux : ∀ T ⊆ R, Disjoint ({u, x} : Finset V) T := fun T hTR =>
          (hdisj_sub T hTR).mono_left (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp)
        have hux_sub : ({u, x} : Finset V) ⊆ B1 := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have he_ux : edgeCount G {u, x} = 1 := by
          have h2 := two_mul_edgeCount_of_clique G (S := {u, x}) (by
            intro p hp q hq hpq; simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
            rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
              first | exact False.elim (hpq rfl) | exact hux | exact hux.symm)
          rw [Finset.card_pair hux_ne] at h2; omega
        have hu_not_J0 : u ∉ J0 := Finset.disjoint_left.mp (hdisj_sub J0 hJ0R) (by simp)
        have hu_noR : (G.neighborFinset u ∩ J0).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz; have hz' := Finset.mem_inter.mp hz
          exact hnoCross u (by simp) z (hJ0R hz'.2) ((SimpleGraph.mem_neighborFinset G u z).mp hz'.1)
        refine ⟨r0, rk2, rt3 + 1, rsl, rsc, insert u J0, {u, x} ∪ J0, {u, x} ∪ J1,
          by rw [hCcard3] at hcard_split; linarith only [hRsum, hcard_split],
          hrsl_lo, hrsl_hi.trans (Nat.mul_le_mul_right rsc hR_le_n),
          by linarith only [hedge_split, hCe3, heR],
          Finset.insert_subset huB1 (hJ0R.trans hRB1), by rw [Finset.card_insert_of_notMem hu_not_J0, hJ0c]; ring,
          by rw [edgeCount_insert G hu_not_J0, hJ0e, hu_noR],
          Finset.union_subset hux_sub (hJ0R.trans hRB1),
          by rw [Finset.card_union_of_disjoint (hdisj_ux J0 hJ0R), Finset.card_pair hux_ne, hJ0c]; exact card_add2_t3_min1 r0 rk2 rt3 rsl,
          by rw [edgeCount_union G (hdisj_ux J0 hJ0R), he_ux, hJ0e,
              (crossSum_eq_zero_iff G _ _).mpr fun p hp q hq => hnoCross p (by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
                rcases hp with rfl | rfl <;> simp) q (hJ0R hq)],
          Finset.union_subset hux_sub (hJ1R.trans hRB1),
          by rw [Finset.card_union_of_disjoint (hdisj_ux J1 hJ1R), Finset.card_pair hux_ne, hJ1c]; exact card_add2_t3_min2 r0 rk2 rt3 rsl,
          by rw [edgeCount_union G (hdisj_ux J1 hJ1R), he_ux,
              (crossSum_eq_zero_iff G _ _).mpr fun p hp q hq => hnoCross p (by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
                rcases hp with rfl | rfl <;> simp) q (hJ1R hq)]; linarith only [hJ1e],
          by rw [hCcard3] at hcard_split; rw [← hcard_split, mul_add, mul_add, mul_one]; linarith only [hcross_B0, hCcross_le_B0, hW1R],
          fun hk3 => by have h2 := hW2R hk3; linarith only [hcross_B0, hCcross_le_B0, h2, hk3.1],
          fun hb2 => by have h2 := hW3R_lift hb2; linarith only [hcross_B0, hCcross_le_B0, h2, hb2.1]⟩
      · -- Star component K_{1, s} with center u and leaves L = C.erase u (|L| >= 2)
        let L := C.erase u
        change 2 ≤ L.card at hs_ge2
        change edgeCount G C = L.card at hCeL
        have hLS : L ⊆ B1 := (Finset.erase_subset u C).trans hCB1
        have huB1 : u ∈ B1 := hCB1 huC
        have hCeq : insert u L = C := Finset.insert_erase huC
        have huL : u ∉ L := Finset.notMem_erase u C
        have hCcard_L : C.card = L.card + 1 := by rw [← hCeq, Finset.card_insert_of_notMem huL]
        obtain ⟨a, haA, hua⟩ := huniqA u huB1
        have hcomC : ∃ a0 ∈ A, ∀ z ∈ C, G.Adj z a0 := by
          refine ⟨a, haA, fun z hz => ?_⟩
          by_cases hzu : z = u
          · subst z; exact hua
          · have hzL : z ∈ L := Finset.mem_erase.mpr ⟨hzu, hz⟩
            obtain ⟨az, hazA, hzaz⟩ := huniqA z (hLS hzL)
            have heq := hsameA u huB1 z (hLS hzL) (hu_adj z hzL) a haA az hazA hua hzaz
            rwa [heq]
        have hdisj_L : ∀ T ⊆ R, Disjoint L T := fun T hTR =>
          (hCR.mono_left (Finset.erase_subset u C)).mono_right hTR
        have heL0 : edgeCount G L = 0 := (edgeCount_eq_zero_iff G L).mpr hindL
        have hL_cross0 : ∀ T ⊆ R, crossSum G L T = 0 := fun T hTR =>
          (crossSum_eq_zero_iff G L T).mpr fun p hp q hq => hnoCross p (Finset.mem_of_mem_erase hp) q (hTR hq)
        have hCcross_W1 : crossSum G B0 C ≤ B0.card * C.card := crossSum_le_mul G B0 C
        have hCcross_W2 : (B0.card = 3 ∧ IsCliqueOn G B0) → crossSum G B0 C ≤ L.card + 1 := fun ⟨h3, hk⟩ => by
          have := k3_comp_cross_le hfree hAB0 (hAB1.mono_right hCB1) (hB01.mono_right hCB1) hcomC h3 hk
          rw [hCcard_L] at this; omega
        have hCcross_W3 : (B0.card = 2 ∧ ∃ bstar : V, bstar ∉ B0 ∧ bstar ∉ B1 ∧ ∀ x ∈ B0, G.Adj x bstar) →
            crossSum G B0 C ≤ 2 * L.card := fun ⟨h2, _, hbs0, hbs1, hba⟩ =>
          b1_star_w3_bound hfree hB01 hCB1 huC hs_ge2 hu_adj h2 hbs0 hbs1 hba
        refine ⟨r0, rk2, rt3, rsl + L.card, rsc + 1, L ∪ J0, L ∪ J1, L ∪ J2,
          by linarith only [hRsum, hcard_split, hCcard_L],
          by linarith only [hrsl_lo, hs_ge2],
          by
            have hL_le : L.card ≤ n := by linarith only [hcard_split, hCcard_L]
            have h1 : rsl ≤ n * rsc := hrsl_hi.trans (Nat.mul_le_mul_right rsc hR_le_n)
            have h2 : n * (rsc + 1) = n * rsc + n := Nat.mul_succ n rsc
            linarith only [h1, h2, hL_le],
          by linarith only [hedge_split, hCeL, heR],
          Finset.union_subset hLS (hJ0R.trans hRB1),
          by rw [Finset.card_union_of_disjoint (hdisj_L J0 hJ0R), hJ0c]; ring,
          by rw [edgeCount_union G (hdisj_L J0 hJ0R), heL0, hJ0e, hL_cross0 J0 hJ0R],
          Finset.union_subset hLS (hJ1R.trans hRB1),
          by rw [Finset.card_union_of_disjoint (hdisj_L J1 hJ1R), hJ1c]; ring,
          by rw [edgeCount_union G (hdisj_L J1 hJ1R), heL0, hL_cross0 J1 hJ1R]; linarith only [hJ1e],
          Finset.union_subset hLS (hJ2R.trans hRB1),
          by rw [Finset.card_union_of_disjoint (hdisj_L J2 hJ2R), hJ2c]; ring,
          by rw [edgeCount_union G (hdisj_L J2 hJ2R), heL0, hL_cross0 J2 hJ2R]; linarith only [hJ2e],
          by rw [← hcard_split, mul_add]; linarith only [hcross_B0, hCcross_W1, hW1R],
          fun hk3 => by have h1 := hCcross_W2 hk3; have h2 := hW2R hk3; linarith only [hcross_B0, h1, h2],
          fun hb2 => by have h1 := hCcross_W3 hb2; have h2 := hW3R_lift hb2; linarith only [hcross_B0, h1, h2]⟩

/-- Universal disjoint-group edge bound (used for both `B-K4` and `B-edge`!).
If `T ⊆ B2s` is partitioned into `k` nonempty pairwise-disjoint groups `grp j` (`j ∈ J`),
each of size `≤ M`, such that vertices in different groups have disjoint `A0`-neighborhoods
(and every `b ∈ T` has `≥ 2` neighbors in `A0`), then `2 * J.card ≤ A0.card` and
`crossSum G B2s A0 + T.card * A0.card + 2 * J.card * M ≤ B2s.card * A0.card + M * A0.card + 2 * T.card`. -/
private lemma disjoint_group_edge_bound {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {A0 B2s T : Finset V} (hTB2s : T ⊆ B2s)
    (hdeg2 : ∀ b ∈ T, 2 ≤ (G.neighborFinset b ∩ A0).card)
    {J : Finset ι} (grp : ι → Finset V)
    (hne : ∀ j ∈ J, (grp j).Nonempty)
    (hdisj : (J : Set ι).PairwiseDisjoint grp)
    (hcov : J.biUnion grp = T)
    (hpair_disj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ b1 ∈ grp i, ∀ b2 ∈ grp j,
      Disjoint (G.neighborFinset b1 ∩ A0) (G.neighborFinset b2 ∩ A0))
    {M : ℕ} (hM : ∀ j ∈ J, (grp j).card ≤ M) :
    2 * J.card ≤ A0.card ∧
      crossSum G B2s A0 + T.card * A0.card + 2 * J.card * M ≤
        B2s.card * A0.card + M * A0.card + 2 * T.card := by
  classical
  by_cases hJemp : J = ∅
  · subst hJemp
    have hTe : T = ∅ := by rw [← hcov]; simp
    subst hTe
    have hle : crossSum G B2s A0 ≤ B2s.card * A0.card := crossSum_le_mul G B2s A0
    simp only [Finset.card_empty, mul_zero, zero_mul, add_zero]
    omega
  · obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hJemp
    obtain ⟨v0, _⟩ := hne j0 hj0
    let rep : ι → V := fun j =>
      if hj : j ∈ J then
        ((grp j).exists_max_image (fun x => (G.neighborFinset x ∩ A0).card) (hne j hj)).choose
      else v0
    have hrep : ∀ j ∈ J, rep j ∈ grp j ∧
        ∀ b' ∈ grp j, (G.neighborFinset b' ∩ A0).card ≤ (G.neighborFinset (rep j) ∩ A0).card := fun j hj => by
      have hspec := ((grp j).exists_max_image (fun x => (G.neighborFinset x ∩ A0).card) (hne j hj)).choose_spec
      have heq : rep j = ((grp j).exists_max_image (fun x => (G.neighborFinset x ∩ A0).card) (hne j hj)).choose :=
        dif_pos hj
      exact heq.symm ▸ hspec
    let d_rep : ι → ℕ := fun j => (G.neighborFinset (rep j) ∩ A0).card
    have hd_ge2 : ∀ j ∈ J, 2 ≤ d_rep j := fun j hj =>
      hdeg2 (rep j) (hcov ▸ Finset.mem_biUnion.mpr ⟨j, hj, (hrep j hj).1⟩)
    have hdisj_nbr : (J : Set ι).PairwiseDisjoint (fun j => G.neighborFinset (rep j) ∩ A0) := by
      intro i hi j hj hij
      exact hpair_disj i hi j hj hij (rep i) (hrep i hi).1 (rep j) (hrep j hj).1
    have hsum_d_le : ∑ j ∈ J, d_rep j ≤ A0.card := by
      have hsub : J.biUnion (fun j => G.neighborFinset (rep j) ∩ A0) ⊆ A0 := by
        intro a ha
        rcases Finset.mem_biUnion.mp ha with ⟨j, _, hja⟩
        exact (Finset.mem_inter.mp hja).2
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_biUnion hdisj_nbr] at h1
      exact h1
    have h2k : 2 * J.card ≤ A0.card := by
      have h2 : 2 * J.card ≤ ∑ j ∈ J, d_rep j := by
        calc 2 * J.card = ∑ _j ∈ J, 2 := by simp [mul_comm]
          _ ≤ ∑ j ∈ J, d_rep j := Finset.sum_le_sum hd_ge2
      omega
    have hTcard : T.card = ∑ j ∈ J, (grp j).card := by
      rw [← hcov, Finset.card_biUnion hdisj]
    have hTcross : crossSum G T A0 = ∑ j ∈ J, crossSum G (grp j) A0 := by
      unfold crossSum
      rw [← hcov, Finset.sum_biUnion hdisj]
    have hstep : ∀ j ∈ J, crossSum G (grp j) A0 + 2 * M ≤ M * d_rep j + 2 * (grp j).card := by
      intro j hj
      have h1 : crossSum G (grp j) A0 ≤ (grp j).card * d_rep j := by
        unfold crossSum
        calc ∑ b ∈ grp j, (G.neighborFinset b ∩ A0).card
            ≤ ∑ _b ∈ grp j, d_rep j := Finset.sum_le_sum fun b hb => (hrep j hj).2 b hb
          _ = (grp j).card * d_rep j := by simp
      have h2 : (grp j).card ≤ M := hM j hj
      have h3 : 2 ≤ d_rep j := hd_ge2 j hj
      have h4 : (grp j).card * d_rep j + 2 * M ≤ M * d_rep j + 2 * (grp j).card := by
        zify; nlinarith
      omega
    have hTbound : crossSum G T A0 + 2 * J.card * M ≤ M * A0.card + 2 * T.card := by
      have hsum := Finset.sum_le_sum hstep
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      rw [← hTcross, ← hTcard] at hsum
      have hMA0 : M * ∑ j ∈ J, d_rep j ≤ M * A0.card := Nat.mul_le_mul_left M hsum_d_le
      have hcomm : J.card * (2 * M) = 2 * J.card * M := by ring
      omega
    have hsplit : crossSum G B2s A0 = crossSum G T A0 + crossSum G (B2s \ T) A0 := by
      have h := crossSum_union_left G (A := T) (B := B2s \ T) (C := A0) Finset.disjoint_sdiff
      rwa [Finset.union_sdiff_of_subset hTB2s] at h
    have hrest : crossSum G (B2s \ T) A0 ≤ (B2s.card - T.card) * A0.card := by
      have h := crossSum_le_mul G (B2s \ T) A0
      rwa [Finset.card_sdiff_of_subset hTB2s] at h
    have hTle : T.card ≤ B2s.card := Finset.card_le_card hTB2s
    have hmul : (B2s.card - T.card) * A0.card + T.card * A0.card = B2s.card * A0.card := by
      zify [hTle]; ring
    exact ⟨h2k, by omega⟩

/- ## Section 6: `B_0` Structure Dichotomy (`A1'`, `A2'`, `B-K4`, `B-edge`) -/

private lemma quad_abdc {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {a, b, d, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma quad_cabd {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {c, a, b, d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma quad_dabc {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {d, a, b, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma quad_bacd {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {b, a, c, d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma quad_acbd {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {a, c, b, d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma quad_badc {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {b, a, d, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Any 4-vertex induced subgraph with minimum degree `≥ 2` contains a Hamiltonian 4-cycle. -/
private lemma four_mindeg2_has_c4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hSc : S.card = 4) (hmin : ∀ u ∈ S, 2 ≤ (G.neighborFinset u ∩ S).card) :
    ∃ v1 v2 v3 v4 : V, v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 ∧
      S = {v1, v2, v3, v4} ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧ G.Adj v4 v1 := by
  classical
  obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨u2, hu2m⟩ := Finset.card_pos.mp (by have := hmin u1 hu1; omega : 0 < (G.neighborFinset u1 ∩ S).card)
  have hu2 : u2 ∈ S := (Finset.mem_inter.mp hu2m).2
  have he12 : G.Adj u1 u2 := (SimpleGraph.mem_neighborFinset G u1 u2).mp (Finset.mem_inter.mp hu2m).1
  have h12 : u1 ≠ u2 := G.ne_of_adj he12
  have hremc : ((S.erase u1).erase u2).card = 2 := by
    have h1 := Finset.card_erase_add_one hu1
    have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨h12.symm, hu2⟩)
    omega
  obtain ⟨a, b, hab, hremeq⟩ := Finset.card_eq_two.mp hremc
  have ha_er : a ∈ (S.erase u1).erase u2 := by rw [hremeq]; simp
  have hb_er : b ∈ (S.erase u1).erase u2 := by rw [hremeq]; simp
  have haS : a ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha_er)
  have hbS : b ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb_er)
  have ha1 : a ≠ u1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha_er)
  have ha2 : a ≠ u2 := Finset.ne_of_mem_erase ha_er
  have hb1 : b ≠ u1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb_er)
  have hb2 : b ≠ u2 := Finset.ne_of_mem_erase hb_er
  have hSeq : S = {u1, u2, a, b} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      by_cases hx1 : x = u1
      · simp [hx1]
      · by_cases hx2 : x = u2
        · simp [hx2]
        · have hx_er : x ∈ (S.erase u1).erase u2 :=
            Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, hx⟩⟩
          rw [hremeq] at hx_er
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_er ⊢
          rcases hx_er with rfl | rfl <;> simp
    · rw [Finset.card_insert_of_notMem (by simp [h12, ha1.symm, hb1.symm]),
        Finset.card_insert_of_notMem (by simp [ha2.symm, hb2.symm]),
        Finset.card_pair hab, hSc]
  have hdeg_other : ∀ x y1 y2 y3 : V, x ∈ S → S = {x, y1, y2, y3} →
      x ≠ y1 → x ≠ y2 → x ≠ y3 → y1 ≠ y2 → y1 ≠ y3 → y2 ≠ y3 →
      (G.Adj x y1 ∧ G.Adj x y2) ∨ (G.Adj x y1 ∧ G.Adj x y3) ∨ (G.Adj x y2 ∧ G.Adj x y3) := by
    intro x y1 y2 y3 hx hS' h1 h2 h3 _ _ _
    have hd2 := hmin x hx
    by_contra hno
    push Not at hno
    have hsub : G.neighborFinset x ∩ S ⊆ {y1, y2, y3} := by
      intro z hz; have hz' := Finset.mem_inter.mp hz
      have hxz := (SimpleGraph.mem_neighborFinset G x z).mp hz'.1
      rw [hS'] at hz'; simp only [Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
      rcases hz'.2 with rfl | rfl | rfl | rfl
      · exact False.elim (G.ne_of_adj hxz rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    obtain ⟨w1, hw1, w2, hw2, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset x ∩ S).card)
    have hm1 := hsub hw1; have hm2 := hsub hw2
    have e1 := (SimpleGraph.mem_neighborFinset G x w1).mp (Finset.mem_inter.mp hw1).1
    have e2 := (SimpleGraph.mem_neighborFinset G x w2).mp (Finset.mem_inter.mp hw2).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with rfl | rfl | rfl <;> rcases hm2 with rfl | rfl | rfl
    · exact hw12 rfl
    · exact hno.1 e1 e2
    · exact hno.2.1 e1 e2
    · exact hno.1 e2 e1
    · exact hw12 rfl
    · exact hno.2.2 e1 e2
    · exact hno.2.1 e2 e1
    · exact hno.2.2 e2 e1
    · exact hw12 rfl
  have hS_a : S = {a, u1, u2, b} := hSeq.trans (quad_cabd u1 u2 a b)
  have hS_b : S = {b, u1, u2, a} := hSeq.trans (quad_dabc u1 u2 a b)
  have hS_u2 : S = {u2, u1, a, b} := hSeq.trans (quad_bacd u1 u2 a b)
  by_cases heab : G.Adj a b
  · -- Check if G.Adj u1 a ∧ G.Adj u2 b, or G.Adj u1 b ∧ G.Adj u2 a
    have h1 := hdeg_other u1 u2 a b hu1 hSeq h12 ha1.symm hb1.symm ha2.symm hb2.symm hab
    have h2 := hdeg_other u2 u1 a b hu2 hS_u2 h12.symm ha2.symm hb2.symm ha1.symm hb1.symm hab
    have hb_deg := hdeg_other b u1 u2 a hbS hS_b hb1 hb2 hab.symm h12 ha1.symm ha2.symm
    have ha_deg := hdeg_other a u1 u2 b haS hS_a ha1 ha2 hab h12 hb1.symm hb2.symm
    by_cases h1a_2b : G.Adj u1 a ∧ G.Adj u2 b
    · exact ⟨u1, u2, b, a, h12, hb1.symm, ha1.symm, hb2.symm, ha2.symm, hab.symm,
        hSeq.trans (quad_abdc u1 u2 a b), he12, h1a_2b.2, heab.symm, h1a_2b.1.symm⟩
    · by_cases h1b_2a : G.Adj u1 b ∧ G.Adj u2 a
      · refine ⟨u1, u2, a, b, h12, ha1.symm, hb1.symm, ha2.symm, hb2.symm, hab, hSeq, he12, h1b_2a.2, heab, h1b_2a.1.symm⟩
      · -- Both fail -> contradicts h1, h2, ha_deg, hb_deg!
        exfalso
        push Not at h1a_2b h1b_2a
        rcases hb_deg with ⟨hbu1, _⟩ | ⟨hbu1, _⟩ | ⟨hbu2, _⟩
        · have hnot2a : ¬ G.Adj u2 a := h1b_2a hbu1.symm
          rcases ha_deg with ⟨hau1, hau2⟩ | ⟨hau1, _⟩ | ⟨hau2, _⟩
          · exact hnot2a hau2.symm
          · rcases h2 with ⟨_, h2a⟩ | ⟨_, h2b⟩ | ⟨h2a, _⟩
            · exact hnot2a h2a
            · exact h1a_2b hau1.symm h2b
            · exact hnot2a h2a
          · exact hnot2a hau2.symm
        · have hnot2a : ¬ G.Adj u2 a := h1b_2a hbu1.symm
          rcases ha_deg with ⟨hau1, hau2⟩ | ⟨hau1, _⟩ | ⟨hau2, _⟩
          · exact hnot2a hau2.symm
          · rcases h2 with ⟨_, h2a⟩ | ⟨_, h2b⟩ | ⟨h2a, _⟩
            · exact hnot2a h2a
            · exact h1a_2b hau1.symm h2b
            · exact hnot2a h2a
          · exact hnot2a hau2.symm
        · have hnot1a : ¬ G.Adj u1 a := fun h => h1a_2b h hbu2.symm
          rcases ha_deg with ⟨hau1, _⟩ | ⟨hau1, _⟩ | ⟨hau2, _⟩
          · exact hnot1a hau1.symm
          · exact hnot1a hau1.symm
          · rcases h1 with ⟨_, h1a⟩ | ⟨_, h1b⟩ | ⟨h1a, _⟩
            · exact hnot1a h1a
            · exact h1b_2a h1b hau2.symm
            · exact hnot1a h1a
  · -- ¬ G.Adj a b: both a and b are adjacent to BOTH u1 and u2 -> u1 - a - u2 - b - u1!
    have ha_deg := hdeg_other a u1 u2 b haS hS_a ha1 ha2 hab h12 hb1.symm hb2.symm
    have hb_deg := hdeg_other b u1 u2 a hbS hS_b hb1 hb2 hab.symm h12 ha1.symm ha2.symm
    have ha12 : G.Adj a u1 ∧ G.Adj a u2 := by
      rcases ha_deg with h | ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact False.elim (heab h)
      · exact False.elim (heab h)
    have hb12 : G.Adj b u1 ∧ G.Adj b u2 := by
      rcases hb_deg with h | ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact False.elim (heab h.symm)
      · exact False.elim (heab h.symm)
    exact ⟨u1, a, u2, b, ha1.symm, h12, hb1.symm, ha2, hab, hb2.symm,
      hSeq.trans (quad_acbd u1 u2 a b), ha12.1.symm, ha12.2, hb12.2.symm, hb12.1⟩

/-- Exact disjoint-group edge bound for a single bad edge `u1 ~ u2` in `B_0`. -/
private lemma bad_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {A0 B2s : Finset V}
    (hdeg2 : ∀ b ∈ B2s, 2 ≤ (G.neighborFinset b ∩ A0).card)
    {u1 u2 : V}
    (hdisj_edge : ∀ b1 ∈ B2s, ∀ b2 ∈ B2s, b1 ≠ b2 → G.Adj u1 b1 → G.Adj u2 b2 →
      Disjoint (G.neighborFinset b1 ∩ A0) (G.neighborFinset b2 ∩ A0))
    (hT1ne : (G.neighborFinset u1 ∩ B2s).Nonempty)
    (hT2ne : (G.neighborFinset u2 ∩ B2s).Nonempty)
    (hTge2 : 2 ≤ ((G.neighborFinset u1 ∩ B2s) ∪ (G.neighborFinset u2 ∩ B2s)).card) :
    let T1 := G.neighborFinset u1 ∩ B2s
    let T2 := G.neighborFinset u2 ∩ B2s
    let p := (T1 \ T2).card
    let qv := (T2 \ T1).card
    let r := (T1 ∩ T2).card
    let m := p + qv + r
    let k := r + (if 0 < p then 1 else 0) + (if 0 < qv then 1 else 0)
    let mx := max p (max qv 1)
    T1.card + T2.card = m + r ∧ m ≤ B2s.card ∧ 2 ≤ m ∧ 1 ≤ p + r ∧ 1 ≤ qv + r ∧
      2 ≤ k ∧ 2 * k ≤ A0.card ∧
      crossSum G B2s A0 + m * A0.card + 2 * k * mx ≤ B2s.card * A0.card + mx * A0.card + 2 * m := by
  classical
  intro T1 T2 p qv r m k mx
  let P := T1 \ T2
  let Q := T2 \ T1
  let R := T1 ∩ T2
  let T := T1 ∪ T2
  have hT1_split : P ∪ R = T1 := by
    ext x; simp only [P, R, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hT2_split : Q ∪ R = T2 := by
    ext x; simp only [Q, R, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hdPR : Disjoint P R := by
    rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hdQR : Disjoint Q R := by
    rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hdPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hT1c : T1.card = p + r := by rw [← hT1_split, Finset.card_union_of_disjoint hdPR]
  have hT2c : T2.card = qv + r := by rw [← hT2_split, Finset.card_union_of_disjoint hdQR]
  have hTsplit : P ∪ (Q ∪ R) = T := by
    ext x; simp only [P, Q, R, T, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hTc : T.card = m := by
    rw [← hTsplit, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdPQ, hdPR⟩),
      Finset.card_union_of_disjoint hdQR]
    dsimp only [P, Q, R, p, qv, r, m]
    omega
  have hTB2s : T ⊆ B2s := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hm_le : m ≤ B2s.card := by rw [← hTc]; exact Finset.card_le_card hTB2s
  have h1pr : 1 ≤ p + r := by rw [← hT1c]; exact Finset.card_pos.mpr hT1ne
  have h1qr : 1 ≤ qv + r := by rw [← hT2c]; exact Finset.card_pos.mpr hT2ne
  have hm_ge2 : 2 ≤ m := by rw [← hTc]; exact hTge2
  have hk_ge2 : 2 ≤ k := by
    dsimp only [k]
    by_cases hp : 0 < p <;> by_cases hq : 0 < qv <;> simp only [hp, hq, if_true, if_false] <;> omega
  let grp : Fin 2 ⊕ V → Finset V := fun
    | Sum.inl 0 => P
    | Sum.inl 1 => Q
    | Sum.inr b => {b}
  let J0 : Finset (Fin 2 ⊕ V) := if 0 < p then {Sum.inl 0} else ∅
  let J1 : Finset (Fin 2 ⊕ V) := if 0 < qv then {Sum.inl 1} else ∅
  let J2 : Finset (Fin 2 ⊕ V) := R.image Sum.inr
  let J : Finset (Fin 2 ⊕ V) := J0 ∪ (J1 ∪ J2)
  have hdJ01 : Disjoint J0 J1 := by
    rw [Finset.disjoint_left]; intro x h0 h1
    dsimp only [J0, J1] at h0 h1
    split_ifs at h0 h1
    · rw [Finset.mem_singleton] at h0 h1; rw [h0] at h1
      exact absurd (Sum.inl.inj h1) (by decide)
    · exact Finset.notMem_empty x h1
    · exact Finset.notMem_empty x h0
    · exact Finset.notMem_empty x h0
  have hdJ02 : Disjoint J0 J2 := by
    rw [Finset.disjoint_left]; intro x h0 h2
    dsimp only [J0, J2] at h0 h2
    split_ifs at h0
    · rw [Finset.mem_singleton] at h0; subst x
      rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩; cases hb
    · exact Finset.notMem_empty x h0
  have hdJ12 : Disjoint J1 J2 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    dsimp only [J1, J2] at h1 h2
    split_ifs at h1
    · rw [Finset.mem_singleton] at h1; subst x
      rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩; cases hb
    · exact Finset.notMem_empty x h1
  have hJc : J.card = k := by
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdJ01, hdJ02⟩)
    have h2 := Finset.card_union_of_disjoint hdJ12
    have hc0 : J0.card = if 0 < p then 1 else 0 := by dsimp only [J0]; split_ifs <;> simp
    have hc1 : J1.card = if 0 < qv then 1 else 0 := by dsimp only [J1]; split_ifs <;> simp
    have hc2 : J2.card = r := Finset.card_image_of_injective R (fun _ _ h => Sum.inr.inj h)
    dsimp only [J, k]; omega
  have hJne : ∀ j ∈ J, (grp j).Nonempty := by
    intro j hj
    simp only [J, J0, J1, J2, Finset.mem_union] at hj
    rcases hj with h0 | h1 | h2
    · split_ifs at h0 with hp
      · rw [Finset.mem_singleton] at h0; subst j; exact Finset.card_pos.mp hp
      · exact False.elim (Finset.notMem_empty j h0)
    · split_ifs at h1 with hq
      · rw [Finset.mem_singleton] at h1; subst j; exact Finset.card_pos.mp hq
      · exact False.elim (Finset.notMem_empty j h1)
    · rcases Finset.mem_image.mp h2 with ⟨b, _, rfl⟩
      exact Finset.singleton_nonempty b
  have hJdisj : (J : Set (Fin 2 ⊕ V)).PairwiseDisjoint grp := by
    intro i hi j hj hij
    have hi' : i = Sum.inl 0 ∨ i = Sum.inl 1 ∨ ∃ b ∈ R, i = Sum.inr b := by
      simp only [Finset.mem_coe, J, J0, J1, J2, Finset.mem_union] at hi
      rcases hi with h0 | h1 | h2
      · split_ifs at h0; exact Or.inl (Finset.mem_singleton.mp h0); exact False.elim (Finset.notMem_empty _ h0)
      · split_ifs at h1; exact Or.inr (Or.inl (Finset.mem_singleton.mp h1)); exact False.elim (Finset.notMem_empty _ h1)
      · rcases Finset.mem_image.mp h2 with ⟨b, hb, rfl⟩; exact Or.inr (Or.inr ⟨b, hb, rfl⟩)
    have hj' : j = Sum.inl 0 ∨ j = Sum.inl 1 ∨ ∃ b ∈ R, j = Sum.inr b := by
      simp only [Finset.mem_coe, J, J0, J1, J2, Finset.mem_union] at hj
      rcases hj with h0 | h1 | h2
      · split_ifs at h0; exact Or.inl (Finset.mem_singleton.mp h0); exact False.elim (Finset.notMem_empty _ h0)
      · split_ifs at h1; exact Or.inr (Or.inl (Finset.mem_singleton.mp h1)); exact False.elim (Finset.notMem_empty _ h1)
      · rcases Finset.mem_image.mp h2 with ⟨b, hb, rfl⟩; exact Or.inr (Or.inr ⟨b, hb, rfl⟩)
    rcases hi' with rfl | rfl | ⟨b1, hb1R, rfl⟩ <;> rcases hj' with rfl | rfl | ⟨b2, hb2R, rfl⟩
    · exact False.elim (hij rfl)
    · exact hdPQ
    · exact Finset.disjoint_singleton_right.mpr (fun h => Finset.disjoint_left.mp hdPR h hb2R)
    · exact hdPQ.symm
    · exact False.elim (hij rfl)
    · exact Finset.disjoint_singleton_right.mpr (fun h => Finset.disjoint_left.mp hdQR h hb2R)
    · exact Finset.disjoint_singleton_left.mpr (fun h => Finset.disjoint_left.mp hdPR h hb1R)
    · exact Finset.disjoint_singleton_left.mpr (fun h => Finset.disjoint_left.mp hdQR h hb1R)
    · dsimp only [grp]
      exact Finset.disjoint_singleton_left.mpr (by rw [Finset.mem_singleton]; intro h; exact hij (congrArg Sum.inr h))
  have hJcov : J.biUnion grp = T := by
    ext x
    simp only [Finset.mem_biUnion, ← hTsplit, Finset.mem_union]
    constructor
    · rintro ⟨j, hj, hxj⟩
      simp only [J, J0, J1, J2, Finset.mem_union] at hj
      rcases hj with h0 | h1 | h2
      · split_ifs at h0
        · rw [Finset.mem_singleton] at h0; subst j; exact Or.inl hxj
        · exact False.elim (Finset.notMem_empty _ h0)
      · split_ifs at h1
        · rw [Finset.mem_singleton] at h1; subst j; exact Or.inr (Or.inl hxj)
        · exact False.elim (Finset.notMem_empty _ h1)
      · rcases Finset.mem_image.mp h2 with ⟨b, hb, rfl⟩
        rw [Finset.mem_singleton] at hxj; subst x; exact Or.inr (Or.inr hb)
    · rintro (hxP | hxQ | hxR)
      · have hp : 0 < p := Finset.card_pos.mpr ⟨x, hxP⟩
        exact ⟨Sum.inl 0, Finset.mem_union_left _ (by simp [J0, hp]), hxP⟩
      · have hq : 0 < qv := Finset.card_pos.mpr ⟨x, hxQ⟩
        exact ⟨Sum.inl 1, Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [J1, hq])), hxQ⟩
      · exact ⟨Sum.inr x, Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxR)),
          Finset.mem_singleton_self x⟩
  have hJpair : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ b1 ∈ grp i, ∀ b2 ∈ grp j,
      Disjoint (G.neighborFinset b1 ∩ A0) (G.neighborFinset b2 ∩ A0) := by
    intro i hi j hj hij b1 hb1 b2 hb2
    have hb12 : b1 ≠ b2 := fun h => Finset.disjoint_left.mp (hJdisj hi hj hij) hb1 (h ▸ hb2)
    have hP1 : ∀ b ∈ P, b ∈ B2s ∧ G.Adj u1 b := fun b hb =>
      let h := Finset.mem_inter.mp (Finset.mem_sdiff.mp hb).1
      ⟨h.2, (SimpleGraph.mem_neighborFinset G u1 b).mp h.1⟩
    have hQ2 : ∀ b ∈ Q, b ∈ B2s ∧ G.Adj u2 b := fun b hb =>
      let h := Finset.mem_inter.mp (Finset.mem_sdiff.mp hb).1
      ⟨h.2, (SimpleGraph.mem_neighborFinset G u2 b).mp h.1⟩
    have hR12 : ∀ b ∈ R, b ∈ B2s ∧ G.Adj u1 b ∧ G.Adj u2 b := fun b hb =>
      let h1 := Finset.mem_inter.mp (Finset.mem_inter.mp hb).1
      let h2 := Finset.mem_inter.mp (Finset.mem_inter.mp hb).2
      ⟨h1.2, (SimpleGraph.mem_neighborFinset G u1 b).mp h1.1, (SimpleGraph.mem_neighborFinset G u2 b).mp h2.1⟩
    have hi' : i = Sum.inl 0 ∨ i = Sum.inl 1 ∨ ∃ b ∈ R, i = Sum.inr b := by
      simp only [J, J0, J1, J2, Finset.mem_union] at hi
      rcases hi with h0 | h1 | h2
      · split_ifs at h0; exact Or.inl (Finset.mem_singleton.mp h0); exact False.elim (Finset.notMem_empty _ h0)
      · split_ifs at h1; exact Or.inr (Or.inl (Finset.mem_singleton.mp h1)); exact False.elim (Finset.notMem_empty _ h1)
      · rcases Finset.mem_image.mp h2 with ⟨b, hb, rfl⟩; exact Or.inr (Or.inr ⟨b, hb, rfl⟩)
    have hj' : j = Sum.inl 0 ∨ j = Sum.inl 1 ∨ ∃ b ∈ R, j = Sum.inr b := by
      simp only [J, J0, J1, J2, Finset.mem_union] at hj
      rcases hj with h0 | h1 | h2
      · split_ifs at h0; exact Or.inl (Finset.mem_singleton.mp h0); exact False.elim (Finset.notMem_empty _ h0)
      · split_ifs at h1; exact Or.inr (Or.inl (Finset.mem_singleton.mp h1)); exact False.elim (Finset.notMem_empty _ h1)
      · rcases Finset.mem_image.mp h2 with ⟨b, hb, rfl⟩; exact Or.inr (Or.inr ⟨b, hb, rfl⟩)
    rcases hi' with rfl | rfl | ⟨c1, hc1R, rfl⟩ <;> rcases hj' with rfl | rfl | ⟨c2, hc2R, rfl⟩
    · exact False.elim (hij rfl)
    · exact hdisj_edge b1 (hP1 b1 hb1).1 b2 (hQ2 b2 hb2).1 hb12 (hP1 b1 hb1).2 (hQ2 b2 hb2).2
    · rw [Finset.mem_singleton] at hb2; subst b2
      exact hdisj_edge b1 (hP1 b1 hb1).1 c2 (hR12 c2 hc2R).1 hb12 (hP1 b1 hb1).2 (hR12 c2 hc2R).2.2
    · exact (hdisj_edge b2 (hP1 b2 hb2).1 b1 (hQ2 b1 hb1).1 hb12.symm (hP1 b2 hb2).2 (hQ2 b1 hb1).2).symm
    · exact False.elim (hij rfl)
    · rw [Finset.mem_singleton] at hb2; subst b2
      exact (hdisj_edge c2 (hR12 c2 hc2R).1 b1 (hQ2 b1 hb1).1 hb12.symm (hR12 c2 hc2R).2.1 (hQ2 b1 hb1).2).symm
    · rw [Finset.mem_singleton] at hb1; subst b1
      exact (hdisj_edge b2 (hP1 b2 hb2).1 c1 (hR12 c1 hc1R).1 hb12.symm (hP1 b2 hb2).2 (hR12 c1 hc1R).2.2).symm
    · rw [Finset.mem_singleton] at hb1; subst b1
      exact hdisj_edge c1 (hR12 c1 hc1R).1 b2 (hQ2 b2 hb2).1 hb12 (hR12 c1 hc1R).2.1 (hQ2 b2 hb2).2
    · rw [Finset.mem_singleton] at hb1 hb2; subst b1; subst b2
      exact hdisj_edge c1 (hR12 c1 hc1R).1 c2 (hR12 c2 hc2R).1 hb12 (hR12 c1 hc1R).2.1 (hR12 c2 hc2R).2.2
  have hJM : ∀ j ∈ J, (grp j).card ≤ mx := by
    intro j hj
    simp only [J, J0, J1, J2, Finset.mem_union] at hj
    rcases hj with h0 | h1 | h2
    · split_ifs at h0
      · rw [Finset.mem_singleton] at h0; subst j; dsimp only [grp, P, mx, p]; omega
      · exact False.elim (Finset.notMem_empty _ h0)
    · split_ifs at h1
      · rw [Finset.mem_singleton] at h1; subst j; dsimp only [grp, Q, mx, qv]; omega
      · exact False.elim (Finset.notMem_empty _ h1)
    · rcases Finset.mem_image.mp h2 with ⟨b, _, rfl⟩
      dsimp only [grp, mx]; simp only [Finset.card_singleton]; omega
  obtain ⟨h2k, hbound⟩ := disjoint_group_edge_bound hTB2s (fun b hb => hdeg2 b (hTB2s hb))
    grp hJne hJdisj hJcov hJpair hJM
  rw [hJc] at h2k hbound
  rw [hTc] at hbound
  exact ⟨by omega, hm_le, hm_ge2, h1pr, h1qr, hk_ge2, h2k, hbound⟩

/-- Case A1' of `b0_structure_dichotomy`: `U` (vertices of `B_0` touching `B_2^*`) is independent in `B_0`. -/
private lemma b0_case_A1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G)
    {B2s B2p B1 B0 U Q : Finset V}
    (hdisj_02s : Disjoint B0 B2s) (hdisj_001 : Disjoint B0 B1) (hdisj_2s1 : Disjoint B2s B1)
    {d : ℕ} (hdeg_B0 : ∀ u ∈ B0,
      (G.neighborFinset u ∩ B0).card + (G.neighborFinset u ∩ B2s).card +
        (G.neighborFinset u ∩ B2p).card + (G.neighborFinset u ∩ B1).card ≤ d)
    (hno_empty_B2_6 : B2s.card = 6 → B2p.card = 0 → ∀ u ∈ B0, 0 < (G.neighborFinset u ∩ B2s).card)
    (he0_pos : 1 ≤ edgeCount G B0)
    (hUB0 : U ⊆ B0) (hQB0 : Q ⊆ B0) (hUQ : Disjoint U Q) (hUQu : U ∪ Q = B0)
    (hQ_def : Q = B0 \ U)
    (hQ_y0 : ∀ q ∈ Q, (G.neighborFinset q ∩ B2s).card = 0)
    (hy_eq_U : crossSum G B0 B2s = crossSum G U B2s)
    (hUind : IsIndepOn G U) :
    let e0 := edgeCount G B0
    let y := crossSum G B0 B2s
    let z := crossSum G B0 B2p
    let w := crossSum G B0 B1
    let b2s := B2s.card
    let b2p := B2p.card
    let b1 := B1.card
    let b0 := B0.card
    ∃ u_cnt eU : ℕ, u_cnt < b0 ∧
      e0 ≤ u_cnt * (b0 - u_cnt) + (b0 - u_cnt) * (b0 - u_cnt - 1) / 2 ∧
      ¬ (b2s = 6 ∧ b2p = 0) ∧
      e0 ≤ eU + (b0 - u_cnt) * (b0 - u_cnt - 1) / 2 ∧
      y ≤ u_cnt * b2s ∧ y + eU ≤ u_cnt * d ∧
      y + z + w + eU ≤ u_cnt * d + (b0 - u_cnt) * (b2p + b1) ∧
      ((b0 = 3 ∧ e0 = 2 ∧ u_cnt = 2) → (y ≤ b2s ∨ w ≤ 2 * b1)) := by
  intro e0 y z w b2s b2p b1 b0
  have hQc : Q.card = b0 - U.card := by rw [hQ_def]; exact Finset.card_sdiff_of_subset hUB0
  have hUlt : U.card < b0 := by
    by_contra hge
    have hUeq : U = B0 := Finset.eq_of_subset_of_card_le hUB0 (by dsimp only [b0] at hge; omega)
    have h0 : e0 = 0 := (edgeCount_eq_zero_iff G B0).mpr (hUeq ▸ hUind)
    dsimp only [e0] at h0; omega
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega : 0 < Q.card)
  have hnot60 : ¬ (b2s = 6 ∧ b2p = 0) := by
    rintro ⟨h6, h0⟩
    obtain ⟨q, hq⟩ := hQne
    have := hno_empty_B2_6 h6 h0 q (hQB0 hq)
    have := hQ_y0 q hq
    omega
  have heU_eq : e0 = crossSum G U Q + edgeCount G Q := by
    dsimp only [e0]
    rw [← hUQu, edgeCount_union G hUQ, (edgeCount_eq_zero_iff G U).mpr hUind, zero_add]
    omega
  have heQ_le : edgeCount G Q ≤ (b0 - U.card) * (b0 - U.card - 1) / 2 := by
    have := two_mul_edgeCount_le G Q; rw [hQc] at this; omega
  have hcross_UQ_le : crossSum G U Q ≤ U.card * (b0 - U.card) := by
    have := crossSum_le_mul G U Q; rwa [hQc] at this
  have hy_le : y ≤ U.card * b2s := by dsimp only [y]; rw [hy_eq_U]; exact crossSum_le_mul G U B2s
  have hsumU : crossSum G U Q + y + crossSum G U B2p + crossSum G U B1 ≤ U.card * d := by
    dsimp only [y]; rw [hy_eq_U]
    have h1 : ∀ u ∈ U, (G.neighborFinset u ∩ B0).card = (G.neighborFinset u ∩ Q).card := by
      intro u hu
      congr 1; ext v
      rw [hQ_def]
      simp only [Finset.mem_inter, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨huv, hvB0⟩; exact ⟨huv, hvB0, fun hvU => hUind u hu v hvU huv⟩
      · rintro ⟨huv, hvB0, _⟩; exact ⟨huv, hvB0⟩
    unfold crossSum
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc ∑ u ∈ U, (((G.neighborFinset u ∩ Q).card + (G.neighborFinset u ∩ B2s).card) +
            (G.neighborFinset u ∩ B2p).card + (G.neighborFinset u ∩ B1).card)
        ≤ ∑ _u ∈ U, d := Finset.sum_le_sum fun u hu => by
          have := hdeg_B0 u (hUB0 hu); rw [h1 u hu] at this; omega
      _ = U.card * d := by simp
  have hQ_zw : crossSum G Q B2p + crossSum G Q B1 ≤ (b0 - U.card) * (b2p + b1) := by
    have h1 : crossSum G Q B2p ≤ Q.card * b2p := crossSum_le_mul G Q B2p
    have h2 : crossSum G Q B1 ≤ Q.card * b1 := crossSum_le_mul G Q B1
    rw [hQc] at h1 h2
    have : (b0 - U.card) * b2p + (b0 - U.card) * b1 = (b0 - U.card) * (b2p + b1) := by ring
    omega
  have hz_split : z = crossSum G U B2p + crossSum G Q B2p := by
    dsimp only [z]; rw [← hUQu, crossSum_union_left G hUQ]
  have hw_split : w = crossSum G U B1 + crossSum G Q B1 := by
    dsimp only [w]; rw [← hUQu, crossSum_union_left G hUQ]
  refine ⟨U.card, crossSum G U Q, hUlt, by omega, hnot60, by omega, hy_le, by omega, by omega, ?_⟩
  rintro ⟨hb3, he2, hUc2⟩
  obtain ⟨u1, u2, hu12, hUeq⟩ := Finset.card_eq_two.mp hUc2
  have hQc1 : Q.card = 1 := by omega
  obtain ⟨u3, hQeq⟩ := Finset.card_eq_one.mp hQc1
  have hu1U : u1 ∈ U := by rw [hUeq]; simp
  have hu2U : u2 ∈ U := by rw [hUeq]; simp
  have hu3Q : u3 ∈ Q := by rw [hQeq]; simp
  have hu13 : u1 ≠ u3 := fun h => Finset.disjoint_left.mp hUQ hu1U (h ▸ hu3Q)
  have hu23 : u2 ≠ u3 := fun h => Finset.disjoint_left.mp hUQ hu2U (h ▸ hu3Q)
  have hcross2 : crossSum G U Q = 2 := by
    have heQ0 : edgeCount G Q = 0 := by
      have := two_mul_edgeCount_le G Q; rw [hQc1] at this; omega
    omega
  have he13 : G.Adj u1 u3 := by
    by_contra hn
    have h1 : (G.neighborFinset u1 ∩ Q).card = 0 := by
      rw [hQeq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro t ht; have ht' := Finset.mem_inter.mp ht
      have htu : t = u3 := Finset.mem_singleton.mp ht'.2
      subst t; exact hn ((SimpleGraph.mem_neighborFinset G u1 u3).mp ht'.1)
    have h2 : (G.neighborFinset u2 ∩ Q).card ≤ 1 := by
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset u2) (s₂ := Q)); omega
    unfold crossSum at hcross2; rw [hUeq, Finset.sum_pair hu12] at hcross2; omega
  have he23 : G.Adj u2 u3 := by
    by_contra hn
    have h2 : (G.neighborFinset u2 ∩ Q).card = 0 := by
      rw [hQeq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro t ht; have ht' := Finset.mem_inter.mp ht
      have htu : t = u3 := Finset.mem_singleton.mp ht'.2
      subst t; exact hn ((SimpleGraph.mem_neighborFinset G u2 u3).mp ht'.1)
    have h1 : (G.neighborFinset u1 ∩ Q).card ≤ 1 := by
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset u1) (s₂ := Q)); omega
    unfold crossSum at hcross2; rw [hUeq, Finset.sum_pair hu12] at hcross2; omega
  by_cases hshare : ((G.neighborFinset u1 ∩ B2s) ∩ (G.neighborFinset u2 ∩ B2s)).Nonempty
  · right
    obtain ⟨bs, hbs⟩ := hshare
    have hbsB2s : bs ∈ B2s := (Finset.mem_inter.mp (Finset.mem_inter.mp hbs).1).2
    have h1bs := (SimpleGraph.mem_neighborFinset G u1 bs).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hbs).1).1
    have h2bs := (SimpleGraph.mem_neighborFinset G u2 bs).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hbs).2).1
    have hdeg_z : ∀ t ∈ B1, (G.neighborFinset t ∩ B0).card ≤ 2 := by
      intro t ht
      by_cases h3t : G.Adj u3 t
      · have hnot1 : ¬ G.Adj u1 t := fun h1t => by
          have hne01 : ∀ a ∈ B0, a ≠ t := fun a ha h => Finset.disjoint_left.mp hdisj_001 ha (h ▸ ht)
          have hne02 : ∀ a ∈ B0, a ≠ bs := fun a ha h => Finset.disjoint_left.mp hdisj_02s ha (h ▸ hbsB2s)
          have hne12 : t ≠ bs := fun h => Finset.disjoint_right.mp hdisj_2s1 ht (h ▸ hbsB2s)
          exact hfree (five_cycle_of_vertices
            (hne01 u3 (hQB0 hu3Q)) hu13.symm (hne02 u3 (hQB0 hu3Q)) hu23.symm
            (hne01 u1 (hUB0 hu1U)).symm hne12 (hne01 u2 (hUB0 hu2U)).symm
            (hne02 u1 (hUB0 hu1U)) hu12 (hne02 u2 (hUB0 hu2U)).symm
            h3t h1t.symm h1bs h2bs.symm he23)
        have hsub : G.neighborFinset t ∩ B0 ⊆ B0.erase u1 := fun a ha => by
          have ha' := Finset.mem_inter.mp ha
          refine Finset.mem_erase.mpr ⟨?_, ha'.2⟩
          intro h; rw [h] at ha'; exact hnot1 ((SimpleGraph.mem_neighborFinset G t u1).mp ha'.1).symm
        have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem (hUB0 hu1U)] at this
        change _ ≤ b0 - 1 at this; omega
      · have hsub : G.neighborFinset t ∩ B0 ⊆ B0.erase u3 := fun a ha => by
          have ha' := Finset.mem_inter.mp ha
          refine Finset.mem_erase.mpr ⟨?_, ha'.2⟩
          intro h; rw [h] at ha'; exact h3t ((SimpleGraph.mem_neighborFinset G t u3).mp ha'.1).symm
        have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem (hQB0 hu3Q)] at this
        change _ ≤ b0 - 1 at this; omega
    dsimp only [w]; rw [crossSum_comm]
    calc ∑ t ∈ B1, (G.neighborFinset t ∩ B0).card
        ≤ ∑ _t ∈ B1, 2 := Finset.sum_le_sum hdeg_z
      _ = 2 * b1 := by dsimp only [b1]; simp [mul_comm]
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hshare
    have hdisj12 : Disjoint (G.neighborFinset u1 ∩ B2s) (G.neighborFinset u2 ∩ B2s) :=
      Finset.disjoint_iff_inter_eq_empty.mpr hshare
    dsimp only [y]; rw [hy_eq_U]; unfold crossSum; rw [hUeq, Finset.sum_pair hu12, ← Finset.card_union_of_disjoint hdisj12]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)

/-- Case B-K4 of `b0_structure_dichotomy`: `B_0 = K_4` and `U` is not independent in `B_0`. -/
private lemma b0_case_BK4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G)
    {A0 B2s B2p B1 B0 U : Finset V}
    (hdisj_02s : Disjoint B0 B2s)
    {d : ℕ} (hdeg_B0 : ∀ u ∈ B0,
      (G.neighborFinset u ∩ B0).card + (G.neighborFinset u ∩ B2s).card +
        (G.neighborFinset u ∩ B2p).card + (G.neighborFinset u ∩ B1).card ≤ d)
    (hdeg2_B2s : ∀ b ∈ B2s, 2 ≤ (G.neighborFinset b ∩ A0).card)
    (hdisj_edge : ∀ u1 ∈ B0, ∀ u2 ∈ B0, G.Adj u1 u2 →
      ∀ b1 ∈ B2s, ∀ b2 ∈ B2s, b1 ≠ b2 → G.Adj u1 b1 → G.Adj u2 b2 →
      Disjoint (G.neighborFinset b1 ∩ A0) (G.neighborFinset b2 ∩ A0))
    (hU_def : U = B0.filter (fun u => 0 < (G.neighborFinset u ∩ B2s).card))
    (hUB0 : U ⊆ B0)
    (hy_eq_U : crossSum G B0 B2s = crossSum G U B2s)
    (hUind : ¬ IsIndepOn G U)
    (hb4 : B0.card = 4) (he6 : edgeCount G B0 = 6) :
    let e0 := edgeCount G B0
    let x := crossSum G B2s A0
    let y := crossSum G B0 B2s
    let a0 := A0.card
    let b2s := B2s.card
    let b0 := B0.card
    b0 = 4 ∧ e0 = 6 ∧ 2 ≤ y ∧ y ≤ b2s ∧
      ∃ g m1 : ℕ, 2 ≤ g ∧ g ≤ 4 ∧ 2 * g ≤ a0 ∧
      y ≤ g * (d - 3) ∧ m1 + 1 ≤ y ∧ m1 ≤ d - 3 ∧
      x + y * a0 + 2 * g * m1 ≤ b2s * a0 + m1 * a0 + 2 * y := by
  classical
  intro e0 x y a0 b2s b0
  have hB0_cliq : IsCliqueOn G B0 := clique_of_two_mul_edgeCount_eq G (by rw [hb4, he6])
  have hUc_ge2 : 2 ≤ U.card := by
    by_contra hlt; push Not at hlt
    apply hUind; intro u hu v hv huv
    have heq := Finset.card_le_one.mp (by omega : U.card ≤ 1) u hu v hv
    exact G.ne_of_adj huv heq
  have hUc_le4 : U.card ≤ 4 := (Finset.card_le_card hUB0).trans (by omega)
  have hU_pos : ∀ u ∈ U, 0 < (G.neighborFinset u ∩ B2s).card := fun u hu => by
    rw [hU_def] at hu; exact (Finset.mem_filter.mp hu).2
  have hdisj_U : (U : Set V).PairwiseDisjoint (fun u => G.neighborFinset u ∩ B2s) := by
    intro u1 hu1 u2 hu2 hu12
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro b hb1 hb2
    have hbB2s := (Finset.mem_inter.mp hb1).2
    have he1 := (SimpleGraph.mem_neighborFinset G u1 b).mp (Finset.mem_inter.mp hb1).1
    have he2 := (SimpleGraph.mem_neighborFinset G u2 b).mp (Finset.mem_inter.mp hb2).1
    have hb_not : b ∉ B0 := fun h => Finset.disjoint_left.mp hdisj_02s h hbB2s
    have hsub : ({u1, u2} : Finset V) ⊆ G.neighborFinset b ∩ B0 := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h
      · rw [h]; exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G b u1).mpr he1.symm, hUB0 hu1⟩
      · rw [h]; exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G b u2).mpr he2.symm, hUB0 hu2⟩
    have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hu12] at h2
    have h1 := k4_ext_le_one hfree hb4 hB0_cliq hb_not
    omega
  let T := U.biUnion (fun u => G.neighborFinset u ∩ B2s)
  have hTB2s : T ⊆ B2s := by
    intro b hb; rcases Finset.mem_biUnion.mp hb with ⟨u, _, hbu⟩; exact (Finset.mem_inter.mp hbu).2
  have hTc_eq_y : T.card = y := by
    dsimp only [y]; rw [Finset.card_biUnion hdisj_U, hy_eq_U]; rfl
  have hy_ge2 : 2 ≤ y := by
    dsimp only [y]; rw [hy_eq_U]; unfold crossSum
    calc 2 ≤ U.card := hUc_ge2
      _ = ∑ _u ∈ U, 1 := by simp
      _ ≤ ∑ u ∈ U, (G.neighborFinset u ∩ B2s).card := Finset.sum_le_sum fun u hu => hU_pos u hu
  have hy_le_b2s : y ≤ b2s := by rw [← hTc_eq_y]; exact Finset.card_le_card hTB2s
  have hdu_le_d3 : ∀ u ∈ U, (G.neighborFinset u ∩ B2s).card ≤ d - 3 := by
    intro u hu
    have h3 : (G.neighborFinset u ∩ B0).card = 3 := by
      have heq : G.neighborFinset u ∩ B0 = B0.erase u := by
        ext t; simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hut, ht⟩; exact ⟨(G.ne_of_adj hut).symm, ht⟩
        · rintro ⟨htu, ht⟩; exact ⟨hB0_cliq u (hUB0 hu) t ht htu.symm, ht⟩
      rw [heq, Finset.card_erase_of_mem (hUB0 hu), hb4]
    have := hdeg_B0 u (hUB0 hu)
    omega
  have hdu_lt_y : ∀ u ∈ U, (G.neighborFinset u ∩ B2s).card + 1 ≤ y := by
    intro u hu
    obtain ⟨u', hu', hu'u⟩ := exists_mem_ne hUc_ge2 u
    have hpos' : 1 ≤ (G.neighborFinset u' ∩ B2s).card := hU_pos u' hu'
    have hsub2 : ({u, u'} : Finset V) ⊆ U := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => Nat.zero_le _)
      (f := fun t => (G.neighborFinset t ∩ B2s).card)
    rw [Finset.sum_pair hu'u.symm] at hle
    dsimp only [y]; rw [hy_eq_U]; unfold crossSum; omega
  obtain ⟨u_max, hu_max, hm1_max⟩ := U.exists_max_image (fun u => (G.neighborFinset u ∩ B2s).card)
    (Finset.card_pos.mp (by omega))
  let m1 := (G.neighborFinset u_max ∩ B2s).card
  have hy_le_gd : y ≤ U.card * (d - 3) := by
    dsimp only [y]; rw [hy_eq_U]; unfold crossSum
    calc ∑ u ∈ U, (G.neighborFinset u ∩ B2s).card
        ≤ ∑ _u ∈ U, (d - 3) := Finset.sum_le_sum hdu_le_d3
      _ = U.card * (d - 3) := by simp
  have hpair_U : ∀ u1 ∈ U, ∀ u2 ∈ U, u1 ≠ u2 →
      ∀ b1 ∈ G.neighborFinset u1 ∩ B2s, ∀ b2 ∈ G.neighborFinset u2 ∩ B2s,
      Disjoint (G.neighborFinset b1 ∩ A0) (G.neighborFinset b2 ∩ A0) := by
    intro u1 hu1 u2 hu2 hu12 b1 hb1 b2 hb2
    have hb12 : b1 ≠ b2 := fun h => Finset.disjoint_left.mp (hdisj_U hu1 hu2 hu12) hb1 (h ▸ hb2)
    exact hdisj_edge u1 (hUB0 hu1) u2 (hUB0 hu2) (hB0_cliq u1 (hUB0 hu1) u2 (hUB0 hu2) hu12)
      b1 (Finset.mem_inter.mp hb1).2 b2 (Finset.mem_inter.mp hb2).2 hb12
      ((SimpleGraph.mem_neighborFinset G u1 b1).mp (Finset.mem_inter.mp hb1).1)
      ((SimpleGraph.mem_neighborFinset G u2 b2).mp (Finset.mem_inter.mp hb2).1)
  obtain ⟨h2g, hbound⟩ := disjoint_group_edge_bound hTB2s (fun b hb => hdeg2_B2s b (hTB2s hb))
    (fun u => G.neighborFinset u ∩ B2s)
    (fun u hu => Finset.card_pos.mp (hU_pos u hu)) hdisj_U rfl hpair_U hm1_max
  rw [hTc_eq_y] at hbound
  exact ⟨hb4, he6, hy_ge2, hy_le_b2s, U.card, m1, hUc_ge2, hUc_le4, h2g, hy_le_gd,
    hdu_lt_y u_max hu_max, hdu_le_d3 u_max hu_max, hbound⟩

/-- Case B-edge of `b0_structure_dichotomy`: `B_0 ≠ K_4` and there exists a bad edge in `B_0`. -/
private lemma b0_case_Bedge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {A0 B2s B0 U : Finset V}
    (hdeg2_B2s : ∀ b ∈ B2s, 2 ≤ (G.neighborFinset b ∩ A0).card)
    (hdisj_edge : ∀ u1 ∈ B0, ∀ u2 ∈ B0, G.Adj u1 u2 →
      ∀ b1 ∈ B2s, ∀ b2 ∈ B2s, b1 ≠ b2 → G.Adj u1 b1 → G.Adj u2 b2 →
      Disjoint (G.neighborFinset b1 ∩ A0) (G.neighborFinset b2 ∩ A0))
    (is_mindeg2 : Prop)
    (hmindeg2_4 : B0.card = 4 → is_mindeg2 → ∀ u ∈ B0, 2 ≤ (G.neighborFinset u ∩ B0).card)
    (hU_def : U = B0.filter (fun u => 0 < (G.neighborFinset u ∩ B2s).card))
    (hUB0 : U ⊆ B0) (hUind : ¬ IsIndepOn G U)
    (hk4 : ¬ (B0.card = 4 ∧ edgeCount G B0 = 6))
    (hbad : ∃ u1 ∈ U, ∃ u2 ∈ U, G.Adj u1 u2 ∧
      2 ≤ ((G.neighborFinset u1 ∩ B2s) ∪ (G.neighborFinset u2 ∩ B2s)).card) :
    let e0 := edgeCount G B0
    let x := crossSum G B2s A0
    let y := crossSum G B0 B2s
    let a0 := A0.card
    let b2s := B2s.card
    let b0 := B0.card
    ¬ (b0 = 4 ∧ e0 = 6) ∧ 4 ≤ a0 ∧
      ((b0 = 3 ∧ e0 = 3 ∧ y ≤ 3) ∨
       (b0 = 4 ∧ is_mindeg2 ∧ y ≤ 4) ∨
       (∃ p qv r k mx : ℕ,
         p + qv + r ≤ b2s ∧ 2 ≤ p + qv + r ∧ 1 ≤ p + r ∧ 1 ≤ qv + r ∧
         k = r + (if 0 < p then 1 else 0) + (if 0 < qv then 1 else 0) ∧
         2 ≤ k ∧ 2 * k ≤ a0 ∧ mx = max p (max qv 1) ∧
         x + (p + qv + r) * a0 + 2 * k * mx ≤ b2s * a0 + mx * a0 + 2 * (p + qv + r) ∧
         (b0 = 2 → y ≤ p + qv + r + r) ∧
         ((b0 = 3 ∧ e0 = 3) → 2 * y ≤ 3 * (p + qv + r + r)) ∧
         ((b0 = 4 ∧ is_mindeg2) → y ≤ 2 * (p + qv + r + r)) ∧
         y ≤ p + qv + r + r + (b0 - 2) * b2s)) := by
  classical
  intro e0 x y a0 b2s b0
  have hU_pos : ∀ u ∈ U, 0 < (G.neighborFinset u ∩ B2s).card := fun u hu => by
    rw [hU_def] at hu; exact (Finset.mem_filter.mp hu).2
  rcases hbad with ⟨u1_0, hu1_0, u2_0, hu2_0, he_0, hge2_0⟩
  have ha0_ge4 : 4 ≤ a0 := by
    have hb := bad_edge_bound hdeg2_B2s (hdisj_edge u1_0 (hUB0 hu1_0) u2_0 (hUB0 hu2_0) he_0)
      (Finset.card_pos.mp (hU_pos u1_0 hu1_0)) (Finset.card_pos.mp (hU_pos u2_0 hu2_0)) hge2_0
    have h1 := hb.2.2.2.2.2.1
    have h2 := hb.2.2.2.2.2.2.1
    dsimp only [a0]; omega
  refine ⟨hk4, ha0_ge4, ?_⟩
  by_cases hk3_small : b0 = 3 ∧ e0 = 3 ∧ y ≤ 3
  · exact Or.inl hk3_small
  · by_cases h4_small : b0 = 4 ∧ is_mindeg2 ∧ y ≤ 4
    · exact Or.inr (Or.inl h4_small)
    · right; right
      have hfinish : ∀ u1 ∈ B0, ∀ u2 ∈ B0, G.Adj u1 u2 →
          (G.neighborFinset u1 ∩ B2s).Nonempty → (G.neighborFinset u2 ∩ B2s).Nonempty →
          2 ≤ ((G.neighborFinset u1 ∩ B2s) ∪ (G.neighborFinset u2 ∩ B2s)).card →
          let d12 := (G.neighborFinset u1 ∩ B2s).card + (G.neighborFinset u2 ∩ B2s).card
          ((b0 = 2 → y ≤ d12) ∧ ((b0 = 3 ∧ e0 = 3) → 2 * y ≤ 3 * d12) ∧
            ((b0 = 4 ∧ is_mindeg2) → y ≤ 2 * d12) ∧ y ≤ d12 + (b0 - 2) * b2s) →
          ∃ p qv r k mx : ℕ,
            p + qv + r ≤ b2s ∧ 2 ≤ p + qv + r ∧ 1 ≤ p + r ∧ 1 ≤ qv + r ∧
            k = r + (if 0 < p then 1 else 0) + (if 0 < qv then 1 else 0) ∧
            2 ≤ k ∧ 2 * k ≤ a0 ∧ mx = max p (max qv 1) ∧
            x + (p + qv + r) * a0 + 2 * k * mx ≤ b2s * a0 + mx * a0 + 2 * (p + qv + r) ∧
            (b0 = 2 → y ≤ p + qv + r + r) ∧
            ((b0 = 3 ∧ e0 = 3) → 2 * y ≤ 3 * (p + qv + r + r)) ∧
            ((b0 = 4 ∧ is_mindeg2) → y ≤ 2 * (p + qv + r + r)) ∧
            y ≤ p + qv + r + r + (b0 - 2) * b2s := by
        intro u1 hu1 u2 hu2 hu12 h1ne h2ne hge2 d12 hyb
        have hb := bad_edge_bound hdeg2_B2s (hdisj_edge u1 hu1 u2 hu2 hu12) h1ne h2ne hge2
        let T1 := G.neighborFinset u1 ∩ B2s
        let T2 := G.neighborFinset u2 ∩ B2s
        have hsum12 : T1.card + T2.card = (T1 \ T2).card + (T2 \ T1).card + (T1 ∩ T2).card + (T1 ∩ T2).card := hb.1
        dsimp only [T1, T2] at hsum12
        refine ⟨(T1 \ T2).card, (T2 \ T1).card, (T1 ∩ T2).card,
          (T1 ∩ T2).card + (if 0 < (T1 \ T2).card then 1 else 0) + (if 0 < (T2 \ T1).card then 1 else 0),
          max (T1 \ T2).card (max (T2 \ T1).card 1),
          hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, rfl, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, rfl,
          hb.2.2.2.2.2.2.2, ?_, ?_, ?_, ?_⟩
        · intro h; have := hyb.1 h; dsimp only [d12] at this; dsimp only [T1, T2]; omega
        · intro h; have := hyb.2.1 h; dsimp only [d12] at this; dsimp only [T1, T2]; omega
        · intro h; have := hyb.2.2.1 h; dsimp only [d12] at this; dsimp only [T1, T2]; omega
        · have := hyb.2.2.2; dsimp only [d12] at this; dsimp only [T1, T2]; omega
      have hy_gen : ∀ u1 ∈ B0, ∀ u2 ∈ B0, u1 ≠ u2 →
          y ≤ (G.neighborFinset u1 ∩ B2s).card + (G.neighborFinset u2 ∩ B2s).card + (b0 - 2) * b2s := by
        intro u1 hu1 u2 hu2 hu12
        have hsub2 : ({u1, u2} : Finset V) ⊆ B0 := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> assumption
        have hsp := crossSum_union_left G (A := {u1, u2}) (B := B0 \ {u1, u2}) (C := B2s) Finset.disjoint_sdiff
        rw [Finset.union_sdiff_of_subset hsub2] at hsp
        have hleft : crossSum G {u1, u2} B2s = (G.neighborFinset u1 ∩ B2s).card + (G.neighborFinset u2 ∩ B2s).card := by
          unfold crossSum; rw [Finset.sum_pair hu12]
        have hright : crossSum G (B0 \ {u1, u2}) B2s ≤ (b0 - 2) * b2s := by
          have := crossSum_le_mul G (B0 \ {u1, u2}) B2s
          rwa [Finset.card_sdiff_of_subset hsub2, Finset.card_pair hu12] at this
        dsimp only [y]; omega
      have hge2_of_sum3 : ∀ u1 u2 : V, 3 ≤ (G.neighborFinset u1 ∩ B2s).card + (G.neighborFinset u2 ∩ B2s).card →
          2 ≤ ((G.neighborFinset u1 ∩ B2s) ∪ (G.neighborFinset u2 ∩ B2s)).card := by
        intro u1 u2 h3
        have h1 := Finset.card_le_card (Finset.subset_union_left (s₁ := G.neighborFinset u1 ∩ B2s) (s₂ := G.neighborFinset u2 ∩ B2s))
        have h2 := Finset.card_le_card (Finset.subset_union_right (s₁ := G.neighborFinset u1 ∩ B2s) (s₂ := G.neighborFinset u2 ∩ B2s))
        omega
      by_cases hk3 : b0 = 3 ∧ e0 = 3
      · have hy_ge4 : 4 ≤ y := by omega
        have hB0k : IsCliqueOn G B0 := clique_of_two_mul_edgeCount_eq G (by change 2 * e0 = b0 * (b0 - 1); rw [hk3.1, hk3.2])
        obtain ⟨v1, v2, v3, h12, h13, h23, hB0eq⟩ := Finset.card_eq_three.mp hk3.1
        have hv1 : v1 ∈ B0 := by rw [hB0eq]; simp
        have hv2 : v2 ∈ B0 := by rw [hB0eq]; simp
        have hv3 : v3 ∈ B0 := by rw [hB0eq]; simp
        have hy_sum : y = (G.neighborFinset v1 ∩ B2s).card + (G.neighborFinset v2 ∩ B2s).card + (G.neighborFinset v3 ∩ B2s).card := by
          dsimp only [y]; unfold crossSum
          rw [hB0eq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; omega
        have hpick3 : ∀ a b c : V, a ∈ B0 → b ∈ B0 → c ∈ B0 → a ≠ b → a ≠ c → b ≠ c →
            y = (G.neighborFinset a ∩ B2s).card + (G.neighborFinset b ∩ B2s).card + (G.neighborFinset c ∩ B2s).card →
            (G.neighborFinset c ∩ B2s).card ≤ (G.neighborFinset a ∩ B2s).card →
            (G.neighborFinset c ∩ B2s).card ≤ (G.neighborFinset b ∩ B2s).card →
            ∃ p qv r k mx : ℕ,
              p + qv + r ≤ b2s ∧ 2 ≤ p + qv + r ∧ 1 ≤ p + r ∧ 1 ≤ qv + r ∧
              k = r + (if 0 < p then 1 else 0) + (if 0 < qv then 1 else 0) ∧
              2 ≤ k ∧ 2 * k ≤ a0 ∧ mx = max p (max qv 1) ∧
              x + (p + qv + r) * a0 + 2 * k * mx ≤ b2s * a0 + mx * a0 + 2 * (p + qv + r) ∧
              (b0 = 2 → y ≤ p + qv + r + r) ∧ ((b0 = 3 ∧ e0 = 3) → 2 * y ≤ 3 * (p + qv + r + r)) ∧
              ((b0 = 4 ∧ is_mindeg2) → y ≤ 2 * (p + qv + r + r)) ∧ y ≤ p + qv + r + r + (b0 - 2) * b2s := by
          intro a b c ha hb hc hab hac hbc hys hca hcb
          have h2y : 2 * y ≤ 3 * ((G.neighborFinset a ∩ B2s).card + (G.neighborFinset b ∩ B2s).card) := by omega
          have h3ab : 3 ≤ (G.neighborFinset a ∩ B2s).card + (G.neighborFinset b ∩ B2s).card := by omega
          have hB0abc : B0 = {a, b, c} := by
            symm
            apply Finset.eq_of_subset_of_card_le _ (by change b0 ≤ _; rw [hk3.1, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc])
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl <;> assumption
          have ha_pos : 0 < (G.neighborFinset a ∩ B2s).card := by
            by_contra h0; have : (G.neighborFinset a ∩ B2s).card = 0 := by omega
            have : (G.neighborFinset c ∩ B2s).card = 0 := by omega
            apply hUind; intro p hp q hq hpq
            have hpB0 := hUB0 hp; have hqB0 := hUB0 hq
            have hpa : p ≠ a := fun h => by have := hU_pos p hp; rw [h] at this; omega
            have hpc : p ≠ c := fun h => by have := hU_pos p hp; rw [h] at this; omega
            have hqa : q ≠ a := fun h => by have := hU_pos q hq; rw [h] at this; omega
            have hqc : q ≠ c := fun h => by have := hU_pos q hq; rw [h] at this; omega
            rw [hB0abc] at hpB0 hqB0; simp only [Finset.mem_insert, Finset.mem_singleton] at hpB0 hqB0
            rcases hpB0 with rfl | rfl | rfl <;> rcases hqB0 with rfl | rfl | rfl <;>
              first | exact hpa rfl | exact hpc rfl | exact hqa rfl | exact hqc rfl | exact G.ne_of_adj hpq rfl
          have hb_pos : 0 < (G.neighborFinset b ∩ B2s).card := by
            by_contra h0; have : (G.neighborFinset b ∩ B2s).card = 0 := by omega
            have : (G.neighborFinset c ∩ B2s).card = 0 := by omega
            apply hUind; intro p hp q hq hpq
            have hpB0 := hUB0 hp; have hqB0 := hUB0 hq
            have hpb : p ≠ b := fun h => by have := hU_pos p hp; rw [h] at this; omega
            have hpc : p ≠ c := fun h => by have := hU_pos p hp; rw [h] at this; omega
            have hqb : q ≠ b := fun h => by have := hU_pos q hq; rw [h] at this; omega
            have hqc : q ≠ c := fun h => by have := hU_pos q hq; rw [h] at this; omega
            rw [hB0abc] at hpB0 hqB0; simp only [Finset.mem_insert, Finset.mem_singleton] at hpB0 hqB0
            rcases hpB0 with rfl | rfl | rfl <;> rcases hqB0 with rfl | rfl | rfl <;>
              first | exact hpb rfl | exact hpc rfl | exact hqb rfl | exact hqc rfl | exact G.ne_of_adj hpq rfl
          exact hfinish a ha b hb (hB0k a ha b hb hab) (Finset.card_pos.mp ha_pos) (Finset.card_pos.mp hb_pos)
            (hge2_of_sum3 a b h3ab) ⟨fun h => by omega, fun _ => h2y, fun h => by omega, hy_gen a ha b hb hab⟩
        by_cases h3le : (G.neighborFinset v3 ∩ B2s).card ≤ (G.neighborFinset v1 ∩ B2s).card ∧
            (G.neighborFinset v3 ∩ B2s).card ≤ (G.neighborFinset v2 ∩ B2s).card
        · exact hpick3 v1 v2 v3 hv1 hv2 hv3 h12 h13 h23 hy_sum h3le.1 h3le.2
        · by_cases h2le : (G.neighborFinset v2 ∩ B2s).card ≤ (G.neighborFinset v1 ∩ B2s).card ∧
              (G.neighborFinset v2 ∩ B2s).card ≤ (G.neighborFinset v3 ∩ B2s).card
          · exact hpick3 v1 v3 v2 hv1 hv3 hv2 h13 h12 h23.symm (by omega) h2le.1 h2le.2
          · exact hpick3 v2 v3 v1 hv2 hv3 hv1 h23 h12.symm h13.symm (by omega) (by omega) (by omega)
      · by_cases h4m : b0 = 4 ∧ is_mindeg2
        · have hy_ge5 : 5 ≤ y := by
            have : ¬ y ≤ 4 := fun hy => h4_small ⟨h4m.1, h4m.2, hy⟩
            omega
          obtain ⟨v1, v2, v3, v4, h12, h13, h14, h23, h24, h34, hB0eq, e12, e23, e34, e41⟩ :=
            four_mindeg2_has_c4 h4m.1 (hmindeg2_4 h4m.1 h4m.2)
          have hv1 : v1 ∈ B0 := by rw [hB0eq]; simp
          have hv2 : v2 ∈ B0 := by rw [hB0eq]; simp
          have hv3 : v3 ∈ B0 := by rw [hB0eq]; simp
          have hv4 : v4 ∈ B0 := by rw [hB0eq]; simp
          let d1 := (G.neighborFinset v1 ∩ B2s).card
          let d2 := (G.neighborFinset v2 ∩ B2s).card
          let d3 := (G.neighborFinset v3 ∩ B2s).card
          let d4 := (G.neighborFinset v4 ∩ B2s).card
          have hy_sum : y = d1 + d2 + d3 + d4 := by
            dsimp only [y, d1, d2, d3, d4]; unfold crossSum
            rw [hB0eq, Finset.sum_insert (by simp [h12, h13, h14]),
              Finset.sum_insert (by simp [h23, h24]), Finset.sum_pair h34]
            omega
          have huse : ∀ a b : V, a ∈ B0 → b ∈ B0 → G.Adj a b →
              0 < (G.neighborFinset a ∩ B2s).card → 0 < (G.neighborFinset b ∩ B2s).card →
              y ≤ 2 * ((G.neighborFinset a ∩ B2s).card + (G.neighborFinset b ∩ B2s).card) →
              ∃ p qv r k mx : ℕ,
                p + qv + r ≤ b2s ∧ 2 ≤ p + qv + r ∧ 1 ≤ p + r ∧ 1 ≤ qv + r ∧
                k = r + (if 0 < p then 1 else 0) + (if 0 < qv then 1 else 0) ∧
                2 ≤ k ∧ 2 * k ≤ a0 ∧ mx = max p (max qv 1) ∧
                x + (p + qv + r) * a0 + 2 * k * mx ≤ b2s * a0 + mx * a0 + 2 * (p + qv + r) ∧
                (b0 = 2 → y ≤ p + qv + r + r) ∧ ((b0 = 3 ∧ e0 = 3) → 2 * y ≤ 3 * (p + qv + r + r)) ∧
                ((b0 = 4 ∧ is_mindeg2) → y ≤ 2 * (p + qv + r + r)) ∧ y ≤ p + qv + r + r + (b0 - 2) * b2s := by
            intro a b ha hb hab ha_p hb_p h2y
            exact hfinish a ha b hb hab (Finset.card_pos.mp ha_p) (Finset.card_pos.mp hb_p)
              (hge2_of_sum3 a b (by omega))
              ⟨fun h => by omega, fun h => by omega, fun _ => h2y, hy_gen a ha b hb (G.ne_of_adj hab)⟩
          have hdiag : ∀ a c b1' b2' : V, a ∈ B0 → c ∈ B0 → a ≠ c →
              B0 = {a, b1', c, b2'} →
              (G.neighborFinset b1' ∩ B2s).card = 0 → (G.neighborFinset b2' ∩ B2s).card = 0 →
              y = (G.neighborFinset a ∩ B2s).card + (G.neighborFinset c ∩ B2s).card →
              ∃ p qv r k mx : ℕ,
                p + qv + r ≤ b2s ∧ 2 ≤ p + qv + r ∧ 1 ≤ p + r ∧ 1 ≤ qv + r ∧
                k = r + (if 0 < p then 1 else 0) + (if 0 < qv then 1 else 0) ∧
                2 ≤ k ∧ 2 * k ≤ a0 ∧ mx = max p (max qv 1) ∧
                x + (p + qv + r) * a0 + 2 * k * mx ≤ b2s * a0 + mx * a0 + 2 * (p + qv + r) ∧
                (b0 = 2 → y ≤ p + qv + r + r) ∧ ((b0 = 3 ∧ e0 = 3) → 2 * y ≤ 3 * (p + qv + r + r)) ∧
                ((b0 = 4 ∧ is_mindeg2) → y ≤ 2 * (p + qv + r + r)) ∧ y ≤ p + qv + r + r + (b0 - 2) * b2s := by
            intro a c b1' b2' ha hc hac hBeq h01 h02 hya
            have hsubU : U ⊆ {a, c} := by
              intro t ht
              have htB0 := hUB0 ht; have htpos := hU_pos t ht
              rw [hBeq] at htB0; simp only [Finset.mem_insert, Finset.mem_singleton] at htB0 ⊢
              rcases htB0 with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · omega
              · exact Or.inr rfl
              · omega
            have heac : G.Adj a c ∧ 0 < (G.neighborFinset a ∩ B2s).card ∧ 0 < (G.neighborFinset c ∩ B2s).card := by
              by_contra hno
              apply hUind; intro p hp q hq hpq
              have hp2 := hsubU hp; have hq2 := hsubU hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp2 hq2
              rcases hp2 with rfl | rfl <;> rcases hq2 with rfl | rfl
              · exact G.ne_of_adj hpq rfl
              · exact hno ⟨hpq, hU_pos p hp, hU_pos q hq⟩
              · exact hno ⟨hpq.symm, hU_pos q hq, hU_pos p hp⟩
              · exact G.ne_of_adj hpq rfl
            exact huse a c ha hc heac.1 heac.2.1 heac.2.2 (by omega)
          by_cases h12m : y ≤ 2 * (d1 + d2) ∧ 0 < d1 ∧ 0 < d2
          · exact huse v1 v2 hv1 hv2 e12 h12m.2.1 h12m.2.2 h12m.1
          · by_cases h23m : y ≤ 2 * (d2 + d3) ∧ 0 < d2 ∧ 0 < d3
            · exact huse v2 v3 hv2 hv3 e23 h23m.2.1 h23m.2.2 h23m.1
            · by_cases h34m : y ≤ 2 * (d3 + d4) ∧ 0 < d3 ∧ 0 < d4
              · exact huse v3 v4 hv3 hv4 e34 h34m.2.1 h34m.2.2 h34m.1
              · by_cases h41m : y ≤ 2 * (d4 + d1) ∧ 0 < d4 ∧ 0 < d1
                · exact huse v4 v1 hv4 hv1 e41 h41m.2.1 h41m.2.2 h41m.1
                · by_cases h24_0 : d2 = 0 ∧ d4 = 0
                  · exact hdiag v1 v3 v2 v4 hv1 hv3 h13 hB0eq h24_0.1 h24_0.2 (by dsimp only [d1, d2, d3, d4] at hy_sum h24_0; omega)
                  · have h13_0 : d1 = 0 ∧ d3 = 0 := by omega
                    exact hdiag v2 v4 v1 v3 hv2 hv4 h24 (hB0eq.trans (quad_badc v1 v2 v3 v4))
                      h13_0.1 h13_0.2 (by dsimp only [d1, d2, d3, d4] at hy_sum h13_0; omega)
        · refine hfinish u1_0 (hUB0 hu1_0) u2_0 (hUB0 hu2_0) he_0
            (Finset.card_pos.mp (hU_pos u1_0 hu1_0))
            (Finset.card_pos.mp (hU_pos u2_0 hu2_0)) hge2_0
            ⟨?_, fun h => False.elim (hk3 h), fun h => False.elim (h4m h),
             hy_gen u1_0 (hUB0 hu1_0) u2_0 (hUB0 hu2_0) (G.ne_of_adj he_0)⟩
          intro hb2
          have h := hy_gen u1_0 (hUB0 hu1_0) u2_0 (hUB0 hu2_0) (G.ne_of_adj he_0)
          rw [hb2] at h; simp only [Nat.sub_self, zero_mul, add_zero] at h; exact h

/-- Case A2' of `b0_structure_dichotomy`: `U` is not independent, `B_0 ≠ K_4`, and no bad edge exists in `B_0`. -/
private lemma b0_case_A2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {B2s B2p B0 U Q : Finset V}
    (hno_empty_B2_6 : B2s.card = 6 → B2p.card = 0 → ∀ u ∈ B0, 0 < (G.neighborFinset u ∩ B2s).card)
    (is_mindeg2 : Prop)
    (hmindeg2_4 : B0.card = 4 → is_mindeg2 → ∀ u ∈ B0, 2 ≤ (G.neighborFinset u ∩ B0).card)
    (hU_def : U = B0.filter (fun u => 0 < (G.neighborFinset u ∩ B2s).card))
    (hQ_def : Q = B0 \ U)
    (hUB0 : U ⊆ B0) (hQB0 : Q ⊆ B0) (hUQ : Disjoint U Q) (hUQu : U ∪ Q = B0)
    (hQ_y0 : ∀ q ∈ Q, (G.neighborFinset q ∩ B2s).card = 0)
    (hy_eq_U : crossSum G B0 B2s = crossSum G U B2s)
    (hUind : ¬ IsIndepOn G U)
    (hk4 : ¬ (B0.card = 4 ∧ edgeCount G B0 = 6))
    (hbad : ¬ ∃ u1 ∈ U, ∃ u2 ∈ U, G.Adj u1 u2 ∧
      2 ≤ ((G.neighborFinset u1 ∩ B2s) ∪ (G.neighborFinset u2 ∩ B2s)).card) :
    let e0 := edgeCount G B0
    let y := crossSum G B0 B2s
    let b2s := B2s.card
    let b2p := B2p.card
    let b0 := B0.card
    ¬ (b0 = 4 ∧ e0 = 6) ∧ 1 ≤ b2s ∧
      ∃ u1 u2 : ℕ, 2 ≤ u1 ∧ u1 + u2 ≤ b0 ∧
      e0 ≤ (b0 - u2) * (b0 - u2 - 1) / 2 + u2 * (b0 - u1 - u2) ∧
      (is_mindeg2 → b0 = 4 → u2 = 0) ∧
      (1 ≤ b0 - u1 - u2 → ¬ (b2s = 6 ∧ b2p = 0)) ∧
      y ≤ u1 + u2 * b2s := by
  classical
  intro e0 y b2s b2p b0
  have hQc : Q.card = b0 - U.card := by rw [hQ_def]; exact Finset.card_sdiff_of_subset hUB0
  have hU_pos : ∀ u ∈ U, 0 < (G.neighborFinset u ∩ B2s).card := fun u hu => by
    rw [hU_def] at hu; exact (Finset.mem_filter.mp hu).2
  push Not at hbad
  let U1 := U.filter (fun u => ∃ v ∈ U, G.Adj u v)
  let U2 := U \ U1
  have hU1U : U1 ⊆ U := Finset.filter_subset _ U
  have hU2U : U2 ⊆ U := Finset.sdiff_subset
  have hU12 : Disjoint U1 U2 := Finset.disjoint_sdiff
  have hU12u : U1 ∪ U2 = U := Finset.union_sdiff_of_subset hU1U
  have hU1_ge2 : 2 ≤ U1.card := by
    have hex : ∃ u ∈ U, ∃ v ∈ U, G.Adj u v := by
      by_contra hno; push Not at hno; exact hUind hno
    obtain ⟨u, hu, v, hv, huv⟩ := hex
    have hsub : ({u, v} : Finset V) ⊆ U1 := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hu, v, hv, huv⟩
      · exact Finset.mem_filter.mpr ⟨hv, u, hu, huv.symm⟩
    have := Finset.card_le_card hsub; rwa [Finset.card_pair (G.ne_of_adj huv)] at this
  have hU12_le : U1.card + U2.card ≤ b0 := by
    rw [← Finset.card_union_of_disjoint hU12, hU12u]
    exact Finset.card_le_card hUB0
  have hb2s_pos : 1 ≤ b2s := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < U1.card)
    have hpos := hU_pos u (hU1U hu)
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset u) (s₂ := B2s))
    dsimp only [b2s]; omega
  have hU1_deg1 : ∀ u ∈ U1, (G.neighborFinset u ∩ B2s).card = 1 := by
    intro u hu
    have hu' := Finset.mem_filter.mp hu
    obtain ⟨v, hvU, huv⟩ := hu'.2
    have hlt2 := hbad u hu'.1 v hvU huv
    have hle1 : (G.neighborFinset u ∩ B2s).card ≤ 1 := by
      have := Finset.card_le_card (Finset.subset_union_left (s₁ := G.neighborFinset u ∩ B2s) (s₂ := G.neighborFinset v ∩ B2s))
      omega
    have hge1 : 1 ≤ (G.neighborFinset u ∩ B2s).card := hU_pos u hu'.1
    omega
  have hy_le : y ≤ U1.card + U2.card * b2s := by
    dsimp only [y]; rw [hy_eq_U, ← hU12u, crossSum_union_left G hU12]
    have h1 : crossSum G U1 B2s = U1.card := by
      unfold crossSum; rw [Finset.sum_congr rfl hU1_deg1]; simp
    have h2 : crossSum G U2 B2s ≤ U2.card * b2s := crossSum_le_mul G U2 B2s
    omega
  have hU2_noU : ∀ u ∈ U2, ∀ v ∈ U, ¬ G.Adj u v := by
    intro u hu v hv huv
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨hU2U hu, v, hv, huv⟩)
  have hB0_split : (U1 ∪ Q) ∪ U2 = B0 := by
    rw [← hUQu, ← hU12u]; ext t; simp only [Finset.mem_union]; tauto
  have hd_U1Q_U2 : Disjoint (U1 ∪ Q) U2 :=
    Finset.disjoint_union_left.mpr ⟨hU12, (hUQ.mono_left hU2U).symm⟩
  have hU1Qc : (U1 ∪ Q).card = b0 - U2.card := by
    have h1 := Finset.card_union_of_disjoint hd_U1Q_U2
    rw [hB0_split] at h1; change b0 = (U1 ∪ Q).card + U2.card at h1; omega
  have hQc' : Q.card = b0 - U1.card - U2.card := by
    have := Finset.card_union_of_disjoint hU12; rw [hU12u] at this; omega
  have he0_le : e0 ≤ (b0 - U2.card) * (b0 - U2.card - 1) / 2 + U2.card * (b0 - U1.card - U2.card) := by
    have hsp := edgeCount_union G hd_U1Q_U2
    rw [hB0_split] at hsp
    have heU2 : edgeCount G U2 = 0 :=
      (edgeCount_eq_zero_iff G U2).mpr fun a ha b hb => hU2_noU a ha b (hU2U hb)
    have hcr1 : crossSum G (U1 ∪ Q) U2 = crossSum G Q U2 := by
      rw [crossSum_union_left G (hUQ.mono_left hU1U)]
      have h0 : crossSum G U1 U2 = 0 :=
        (crossSum_eq_zero_iff G U1 U2).mpr fun a ha b hb hab => hU2_noU b hb a (hU1U ha) hab.symm
      omega
    have h1 : edgeCount G (U1 ∪ Q) ≤ (b0 - U2.card) * (b0 - U2.card - 1) / 2 := by
      have := two_mul_edgeCount_le G (U1 ∪ Q); rw [hU1Qc] at this; omega
    have h2 : crossSum G Q U2 ≤ U2.card * (b0 - U1.card - U2.card) := by
      rw [crossSum_comm]; have := crossSum_le_mul G U2 Q; rwa [hQc'] at this
    dsimp only [e0]; omega
  have hu2_zero : is_mindeg2 → b0 = 4 → U2.card = 0 := by
    intro hm hb4
    by_contra hpos
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < U2.card)
    have hsub : G.neighborFinset w ∩ B0 ⊆ Q := by
      intro t ht; have ht' := Finset.mem_inter.mp ht
      have hwt := (SimpleGraph.mem_neighborFinset G w t).mp ht'.1
      rw [hQ_def]
      exact Finset.mem_sdiff.mpr ⟨ht'.2, fun htU => hU2_noU w hw t htU hwt⟩
    have h2 := (hmindeg2_4 hb4 hm w (hUB0 (hU2U hw))).trans (Finset.card_le_card hsub)
    omega
  have hq_not60 : 1 ≤ b0 - U1.card - U2.card → ¬ (b2s = 6 ∧ b2p = 0) := by
    intro hq ⟨h6, h0⟩
    obtain ⟨q, hqmem⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
    have := hno_empty_B2_6 h6 h0 q (hQB0 hqmem)
    have := hQ_y0 q hqmem
    omega
  exact ⟨hk4, hb2s_pos, U1.card, U2.card, hU1_ge2, hU12_le, he0_le, hu2_zero, hq_not60, hy_le⟩

/-- Complete 4-way structural dichotomy for `B_0` when `edgeCount G B0 ≥ 1`. -/
private lemma b0_structure_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G)
    {A0 B2s B2p B1 B0 : Finset V}
    (hdisj_02s : Disjoint B0 B2s) (hdisj_02p : Disjoint B0 B2p) (hdisj_001 : Disjoint B0 B1)
    (hdisj_2s1 : Disjoint B2s B1) (hdisj_2sA : Disjoint B2s A0) (hdisj_0A : Disjoint B0 A0)
    {d : ℕ} (hdeg_B0 : ∀ u ∈ B0,
      (G.neighborFinset u ∩ B0).card + (G.neighborFinset u ∩ B2s).card +
        (G.neighborFinset u ∩ B2p).card + (G.neighborFinset u ∩ B1).card ≤ d)
    (hdeg2_B2s : ∀ b ∈ B2s, 2 ≤ (G.neighborFinset b ∩ A0).card)
    (hno_empty_B2_6 : B2s.card = 6 → B2p.card = 0 → ∀ u ∈ B0, 0 < (G.neighborFinset u ∩ B2s).card)
    (is_mindeg2 : Prop)
    (hmindeg2_4 : B0.card = 4 → is_mindeg2 → ∀ u ∈ B0, 2 ≤ (G.neighborFinset u ∩ B0).card)
    (he0_pos : 1 ≤ edgeCount G B0) :
    let e0 := edgeCount G B0
    let x := crossSum G B2s A0
    let y := crossSum G B0 B2s
    let z := crossSum G B0 B2p
    let w := crossSum G B0 B1
    let a0 := A0.card
    let b2s := B2s.card
    let b2p := B2p.card
    let b1 := B1.card
    let b0 := B0.card
    (∃ u_cnt eU : ℕ, u_cnt < b0 ∧
      e0 ≤ u_cnt * (b0 - u_cnt) + (b0 - u_cnt) * (b0 - u_cnt - 1) / 2 ∧
      ¬ (b2s = 6 ∧ b2p = 0) ∧
      e0 ≤ eU + (b0 - u_cnt) * (b0 - u_cnt - 1) / 2 ∧
      y ≤ u_cnt * b2s ∧ y + eU ≤ u_cnt * d ∧
      y + z + w + eU ≤ u_cnt * d + (b0 - u_cnt) * (b2p + b1) ∧
      ((b0 = 3 ∧ e0 = 2 ∧ u_cnt = 2) → (y ≤ b2s ∨ w ≤ 2 * b1))) ∨
    (¬ (b0 = 4 ∧ e0 = 6) ∧ 1 ≤ b2s ∧
      ∃ u1 u2 : ℕ, 2 ≤ u1 ∧ u1 + u2 ≤ b0 ∧
      e0 ≤ (b0 - u2) * (b0 - u2 - 1) / 2 + u2 * (b0 - u1 - u2) ∧
      (is_mindeg2 → b0 = 4 → u2 = 0) ∧
      (1 ≤ b0 - u1 - u2 → ¬ (b2s = 6 ∧ b2p = 0)) ∧
      y ≤ u1 + u2 * b2s) ∨
    (b0 = 4 ∧ e0 = 6 ∧ 2 ≤ y ∧ y ≤ b2s ∧
      ∃ g m1 : ℕ, 2 ≤ g ∧ g ≤ 4 ∧ 2 * g ≤ a0 ∧
      y ≤ g * (d - 3) ∧ m1 + 1 ≤ y ∧ m1 ≤ d - 3 ∧
      x + y * a0 + 2 * g * m1 ≤ b2s * a0 + m1 * a0 + 2 * y) ∨
    (¬ (b0 = 4 ∧ e0 = 6) ∧ 4 ≤ a0 ∧
      ((b0 = 3 ∧ e0 = 3 ∧ y ≤ 3) ∨
       (b0 = 4 ∧ is_mindeg2 ∧ y ≤ 4) ∨
       (∃ p qv r k mx : ℕ,
         p + qv + r ≤ b2s ∧ 2 ≤ p + qv + r ∧ 1 ≤ p + r ∧ 1 ≤ qv + r ∧
         k = r + (if 0 < p then 1 else 0) + (if 0 < qv then 1 else 0) ∧
         2 ≤ k ∧ 2 * k ≤ a0 ∧ mx = max p (max qv 1) ∧
         x + (p + qv + r) * a0 + 2 * k * mx ≤ b2s * a0 + mx * a0 + 2 * (p + qv + r) ∧
         (b0 = 2 → y ≤ p + qv + r + r) ∧
         ((b0 = 3 ∧ e0 = 3) → 2 * y ≤ 3 * (p + qv + r + r)) ∧
         ((b0 = 4 ∧ is_mindeg2) → y ≤ 2 * (p + qv + r + r)) ∧
         y ≤ p + qv + r + r + (b0 - 2) * b2s))) := by
  classical
  have _ := hdisj_02p
  intro e0 x y z w a0 b2s b2p b1 b0
  have hdisj_edge : ∀ u1 ∈ B0, ∀ u2 ∈ B0, G.Adj u1 u2 →
      ∀ b1 ∈ B2s, ∀ b2 ∈ B2s, b1 ≠ b2 → G.Adj u1 b1 → G.Adj u2 b2 →
      Disjoint (G.neighborFinset b1 ∩ A0) (G.neighborFinset b2 ∩ A0) := by
    intro u1 hu1 u2 hu2 hu12 b1 hb1 b2 hb2 hb12 he1 he2
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    have haA := (Finset.mem_inter.mp ha1).2
    have hb1a := (SimpleGraph.mem_neighborFinset G b1 a).mp (Finset.mem_inter.mp ha1).1
    have hb2a := (SimpleGraph.mem_neighborFinset G b2 a).mp (Finset.mem_inter.mp ha2).1
    have hne02s : ∀ u ∈ B0, ∀ b ∈ B2s, u ≠ b := fun u hu b hb h => Finset.disjoint_left.mp hdisj_02s hu (h ▸ hb)
    have hne0A : ∀ u ∈ B0, u ≠ a := fun u hu h => Finset.disjoint_left.mp hdisj_0A hu (h ▸ haA)
    have hne2A : ∀ b ∈ B2s, b ≠ a := fun b hb h => Finset.disjoint_left.mp hdisj_2sA hb (h ▸ haA)
    exact hfree (five_cycle_of_vertices
      (G.ne_of_adj hu12) (hne02s u1 hu1 b2 hb2) (hne0A u1 hu1) (hne02s u1 hu1 b1 hb1)
      (hne02s u2 hu2 b2 hb2) (hne0A u2 hu2) (hne02s u2 hu2 b1 hb1)
      (hne2A b2 hb2) hb12.symm (hne2A b1 hb1).symm
      hu12 he2 hb2a hb1a.symm he1.symm)
  let U := B0.filter (fun u => 0 < (G.neighborFinset u ∩ B2s).card)
  let Q := B0 \ U
  have hUB0 : U ⊆ B0 := Finset.filter_subset _ B0
  have hQB0 : Q ⊆ B0 := Finset.sdiff_subset
  have hUQ : Disjoint U Q := Finset.disjoint_sdiff
  have hUQu : U ∪ Q = B0 := Finset.union_sdiff_of_subset hUB0
  have hQ_y0 : ∀ q ∈ Q, (G.neighborFinset q ∩ B2s).card = 0 := by
    intro q hq
    have hnot : q ∉ U := (Finset.mem_sdiff.mp hq).2
    by_contra hpos
    exact hnot (Finset.mem_filter.mpr ⟨hQB0 hq, by omega⟩)
  have hy_eq_U : crossSum G B0 B2s = crossSum G U B2s := by
    rw [← hUQu, crossSum_union_left G hUQ]
    have h0 : crossSum G Q B2s = 0 := Finset.sum_eq_zero hQ_y0
    omega
  by_cases hUind : IsIndepOn G U
  · exact Or.inl (b0_case_A1 hfree hdisj_02s hdisj_001 hdisj_2s1 hdeg_B0 hno_empty_B2_6 he0_pos
      hUB0 hQB0 hUQ hUQu rfl hQ_y0 hy_eq_U hUind)
  · by_cases hk4 : B0.card = 4 ∧ edgeCount G B0 = 6
    · exact Or.inr (Or.inr (Or.inl (b0_case_BK4 hfree hdisj_02s hdeg_B0 hdeg2_B2s hdisj_edge
        rfl hUB0 hy_eq_U hUind hk4.1 hk4.2)))
    · by_cases hbad : ∃ u1 ∈ U, ∃ u2 ∈ U, G.Adj u1 u2 ∧
          2 ≤ ((G.neighborFinset u1 ∩ B2s) ∪ (G.neighborFinset u2 ∩ B2s)).card
      · exact Or.inr (Or.inr (Or.inr (b0_case_Bedge hdeg2_B2s hdisj_edge is_mindeg2 hmindeg2_4
          rfl hUB0 hUind hk4 hbad)))
      · exact Or.inr (Or.inl (b0_case_A2 hno_empty_B2_6 is_mindeg2 hmindeg2_4
          rfl rfl hUB0 hQB0 hUQ hUQu hQ_y0 hy_eq_U hUind hk4 hbad))

/- ## Section 7: Pure Farkas-Certificate (`fc ... (by ring)`) Closure for Theorem B -/

private lemma fa {a b c d : ℕ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := Nat.add_le_add h1 h2

private lemma f3 {a1 b1 a2 b2 a3 b3 : ℕ} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) :
    a1 + a2 + a3 ≤ b1 + b2 + b3 := Nat.add_le_add (Nat.add_le_add h1 h2) h3

private lemma f4 {a1 b1 a2 b2 a3 b3 a4 b4 : ℕ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) :
    a1 + a2 + a3 + a4 ≤ b1 + b2 + b3 + b4 :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4

private lemma fm (k : ℕ) {a b : ℕ} (h : a ≤ b) : k * a ≤ k * b := Nat.mul_le_mul_left k h

private lemma fc {a b : ℕ} (s : ℕ) (h : a ≤ b) (heq : a = b + (s + 1)) : False := by omega

private lemma le_rhs {a b c : ℕ} (h : a ≤ b) (heq : b = c) : a ≤ c := heq ▸ h

private lemma eq_rhs {a b c : ℕ} (h : a = b) (heq : b = c) : a = c := h.trans heq

private lemma b0_s0_le {s0 b0 k : ℕ}
    (h : s0 + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7)
    (hk : (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) = k) : s0 + k ≤ 7 := hk ▸ h

private lemma le_45_of_not_ge_46 {n : ℕ} (h : 46 ≤ n → False) : n ≤ 45 := by
  by_contra hlt; exact h (by omega)

private lemma nat_gt_of_not_le {a m : ℕ} (h : ¬ a ≤ m) : m + 1 ≤ a := by omega

private lemma nat_eq_of_le_le {a m : ℕ} (h1 : m ≤ a) (h2 : a ≤ m) : a = m := by omega

private lemma nat_eq_of_lt_gt {a c : ℕ} (h1 : c + 1 ≤ a → False) (h2 : a + 1 ≤ c → False) : a = c := by
  by_cases hlt : a < c
  · exact False.elim (h2 (by omega))
  · by_cases hgt : c < a
    · exact False.elim (h1 (by omega))
    · omega

private lemma nat_le_five_of_le_six_ne {n : ℕ} (h1 : n ≤ 6) (h2 : n ≠ 6) : n ≤ 5 := by omega

private lemma not_six_zero {a b : ℕ} (hsum : a + b ≤ 6) (h : ¬ (a = 6 ∧ b = 0)) : a ≤ 5 ∨ 1 ≤ b := by omega

private lemma le_of_add_eq_r {a b c : ℕ} (h : a + b = c) : b ≤ c := by omega

private lemma le_of_add_le_r {a b c : ℕ} (h : a + b ≤ c) : b ≤ c := by omega

private lemma le_of_add_le_l {a b c : ℕ} (h : a + b ≤ c) : a ≤ c := by omega

private lemma le_of_two_mul_le_even {a k : ℕ} (h : 2 * a ≤ 2 * k) : a ≤ k := by omega

private lemma u2_le_of_sum {u1 u2 b0 m : ℕ} (h1 : 2 ≤ u1) (h2 : u1 + u2 ≤ b0) (hm : 2 + m = b0) : u2 ≤ m := by omega

private lemma a0_le_4_of_d12 {d a0 s0 : ℕ} (hd : 12 ≤ d) (hs0 : s0 ≤ 7) (h2a0 : 2 * a0 + d ≤ 3 * s0) :
    a0 ≤ 4 := by omega

private lemma a0_le_d_of_sum {a0 k2 t3 sl sc d : ℕ} (h : a0 + 2 * k2 + 3 * t3 + sl + sc = d) :
    a0 ≤ d := by omega

private lemma a0_le_of_profile {a0 k2 t3 sl sc s0 d s_max m : ℕ}
    (hsum : a0 + 2 * k2 + 3 * t3 + sl + sc = d) (hlo : 2 * sc ≤ sl)
    (hs0 : s0 = a0 + k2 + t3 + sl) (hle : s0 ≤ s_max) (hm : 3 * s_max ≤ d + 2 * m + 1) :
    a0 ≤ m := by omega

private lemma a_rem_eq {a0 k2 t3 sl sc d r : ℕ}
    (h : a0 + 2 * k2 + 3 * t3 + sl + sc = d) (heq : a0 + r = d) :
    2 * k2 + 3 * t3 + sl + sc = r := by omega

private lemma b1_t3_le_two {b1_0 b1_k2 b1_t3 b1_sl b1_sc b1 b2s b2p b0 r : ℕ}
    (hB1 : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hrem : b2s + b2p + b1 + b0 = r) (hr : r ≤ b0 + 8) : b1_t3 ≤ 2 := by omega

private lemma heA_add_le {eA a0 d : ℕ} (h1 : eA ≤ d - a0) (h2 : a0 ≤ d) : eA + a0 ≤ d := by omega

private lemma le_of_add_zero_mul {a b : ℕ} (h : a + 2 * 0 ≤ b) : a ≤ b := by omega

private lemma le_of_add_zero_mid {a b c : ℕ} (h : a + 0 + b ≤ c) : a + b ≤ c := by omega

private lemma le_of_le_add_zero_mul {y u b m : ℕ} (h1 : y ≤ u + 0 * b) (h2 : u ≤ m) : y ≤ m := by omega

private lemma xmul {x a m b : ℕ} (h1 : x ≤ a * b) (h2 : a ≤ m) : x ≤ m * b :=
  h1.trans (Nat.mul_le_mul_right b h2)

private lemma min_nat_eq_ite (a b : ℕ) : min a b = if a ≤ b then a else b := by split_ifs <;> omega

private lemma min2_cases (m : ℕ) :
    (m = 0 ∧ min 2 m = 0) ∨ (m = 1 ∧ min 2 m = 1) ∨ (2 ≤ m ∧ min 2 m = 2) := by omega

private lemma max3_cases (p qv : ℕ) :
    (max p (max qv 1) = p ∧ qv ≤ p ∧ 1 ≤ p) ∨
    (max p (max qv 1) = qv ∧ p ≤ qv ∧ 1 ≤ qv) ∨
    (max p (max qv 1) = 1 ∧ p ≤ 1 ∧ qv ≤ 1) := by omega

private lemma pos_or_zero (n : ℕ) :
    (1 ≤ n ∧ (if 0 < n then (1 : ℕ) else 0) = 1) ∨
    (n = 0 ∧ (if 0 < n then (1 : ℕ) else 0) = 0) := by
  by_cases h : 0 < n
  · exact Or.inl ⟨h, if_pos h⟩
  · exact Or.inr ⟨by omega, if_neg h⟩

private lemma a_profile_0 (k2 t3 sl sc : ℕ) (h : 2 * k2 + 3 * t3 + sl + sc = 0) :
    k2 = 0 ∧ t3 = 0 ∧ sl = 0 ∧ sc = 0 := by omega

private lemma a_profile_1 (k2 t3 sl sc : ℕ) (h : 2 * k2 + 3 * t3 + sl + sc = 1)
    (hlo : 2 * sc ≤ sl) (hhi : sl ≤ 16 * sc) : False := by
  have hsc : sc = 0 := by omega
  subst hsc; omega

private lemma a_profile_2 (k2 t3 sl sc : ℕ) (h : 2 * k2 + 3 * t3 + sl + sc = 2)
    (hlo : 2 * sc ≤ sl) (hhi : sl ≤ 16 * sc) :
    k2 = 1 ∧ t3 = 0 ∧ sl = 0 ∧ sc = 0 := by
  have hsc : sc = 0 := by omega
  subst hsc; omega

private lemma a_profile_3 (k2 t3 sl sc : ℕ) (h : 2 * k2 + 3 * t3 + sl + sc = 3)
    (hlo : 2 * sc ≤ sl) (hhi : sl ≤ 16 * sc) :
    (k2 = 0 ∧ t3 = 1 ∧ sl = 0 ∧ sc = 0) ∨ (k2 = 0 ∧ t3 = 0 ∧ sl = 2 ∧ sc = 1) := by
  have hsc : sc ≤ 1 := by omega
  interval_cases sc <;> omega

private lemma a_profile_4 (k2 t3 sl sc : ℕ) (h : 2 * k2 + 3 * t3 + sl + sc = 4)
    (hlo : 2 * sc ≤ sl) (hhi : sl ≤ 16 * sc) :
    (k2 = 2 ∧ t3 = 0 ∧ sl = 0 ∧ sc = 0) ∨ (k2 = 0 ∧ t3 = 0 ∧ sl = 3 ∧ sc = 1) := by
  have hsc : sc ≤ 1 := by omega
  interval_cases sc <;> omega

private lemma a_profile_6_k2 (k2 t3 sl sc : ℕ) (h : 2 * k2 + 3 * t3 + sl + sc = 6)
    (hlo : 2 * sc ≤ sl) (hhi : sl ≤ 16 * sc) :
    k2 = 0 ∨ (k2 = 1 ∧ t3 = 0 ∧ sl = 3 ∧ sc = 1) ∨ (k2 = 3 ∧ t3 = 0 ∧ sl = 0 ∧ sc = 0) := by
  have hsc : sc ≤ 2 := by omega
  interval_cases sc <;> omega

/-- For `12 ≤ d ≤ 16`, a quick degree/Turán bound immediately gives `tot ≤ 45`. -/
private lemma arith_d12_16 {d a0 s0_A eA b2s b2p b1 b0 eB1 e0 x y z w : ℕ}
    (hd_lo : 12 ≤ d) (hd_hi : d ≤ 16)
    (hs0_le : s0_A ≤ 7) (h2a0 : 2 * a0 + d ≤ 3 * s0_A) (heA : eA ≤ d - a0)
    (hrem : b2s + b2p + b1 + b0 = 16 - d)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s)
    (heB : e0 + eB1 + y + z + w ≤ exC5 (16 - d)) :
    d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  apply le_45_of_not_ge_46; intro h46
  have ha0_le : a0 ≤ 4 := a0_le_4_of_d12 hd_lo hs0_le h2a0
  have heA' : eA + a0 ≤ d := heA_add_le heA (ha0_le.trans (Nat.le_trans (by decide : 4 ≤ 12) hd_lo))
  interval_cases d
  · have heB' : e0 + eB1 + y + z + w ≤ 6 := le_rhs heB (by simp [exC5])
    have hrem' : b2s + b2p + b1 + b0 = 4 := eq_rhs hrem rfl
    by_cases ha0_m : a0 ≤ 3
    · have hx_a0m : x ≤ 3 * b2s := xmul hx_a0 ha0_m
      exact fc (3+a0+3*b0+2*b1+b2p) (fa (f4 heA' (fm 3 hrem'.le) hx_a0m heB') h46) (by ring)
    · have ha0_lo : 4 ≤ a0 := nat_gt_of_not_le ha0_m
      have ha0_eq : a0 = 4 := nat_eq_of_le_le ha0_lo ha0_le; subst ha0_eq
      exact fc (3+4*b0+3*b1+2*b2p) (fa (f4 heA' (fm 4 hrem'.le) hx_a0 heB') h46) (by ring)
  · have heB' : e0 + eB1 + y + z + w ≤ 3 := le_rhs heB (by simp [exC5])
    have hrem' : b2s + b2p + b1 + b0 = 3 := eq_rhs hrem rfl
    have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_le
    exact fc (4+a0+4*b0+3*b1+2*b2p) (fa (f4 heA' (fm 4 hrem'.le) hx_a0m heB') h46) (by ring)
  · have heB' : e0 + eB1 + y + z + w ≤ 1 := le_rhs heB (by simp [exC5])
    have hrem' : b2s + b2p + b1 + b0 = 2 := eq_rhs hrem rfl
    have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_le
    exact fc (8+a0+4*b0+3*b1+2*b2p) (fa (f4 heA' (fm 4 hrem'.le) hx_a0m heB') h46) (by ring)
  · have heB' : e0 + eB1 + y + z + w ≤ 0 := le_rhs heB (by simp [exC5])
    have hrem' : b2s + b2p + b1 + b0 = 1 := eq_rhs hrem rfl
    have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_le
    exact fc (11+a0+4*b0+3*b1+2*b2p) (fa (f4 heA' (fm 4 hrem'.le) hx_a0m heB') h46) (by ring)
  · have heB' : e0 + eB1 + y + z + w ≤ 0 := le_rhs heB (by simp [exC5])
    have hrem' : b2s + b2p + b1 + b0 = 0 := eq_rhs hrem rfl
    have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_le
    exact fc (13+a0+4*b0+3*b1+2*b2p) (fa (f4 heA' (fm 4 hrem'.le) hx_a0m heB') h46) (by ring)

/-- Helper for `arith_d9_11` at `d = 9`. -/
private lemma arith_d9 {a0 k2 t3 sl sc s0_A eA b2s b2p b1 b0
    b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 e0 x y z w : ℕ}
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = 9)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl) (hs0_le : s0_A ≤ 7)
    (hrem : b2s + b2p + b1 + b0 = 7) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl) (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7)
    (hB0_s0 : s0_A + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * 8)
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ 72) (hxy : x + y ≤ b2s * 9)
    (heB : e0 + eB1 + y + z + w ≤ 12) (he0_le : e0 ≤ exC5 b0)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hw_le : w ≤ b0 * b1) :
    9 + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  apply le_45_of_not_ge_46; intro h46
  have hb0_le : b0 ≤ 7 := le_of_add_eq_r hrem
  have ha0_le : a0 ≤ 6 := a0_le_of_profile hA_sum hsl_lo hs0A hs0_le (by decide)
  interval_cases b0
  · have he0' : e0 ≤ 0 := le_rhs he0_le (by simp [exC5])
    by_cases ha0_m : a0 ≤ 5
    · have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_m
      exact fc (5+24*b1_0+16*b1_k2+16*b1_sl+19*b2p+8*k2+3*s0_B1+8*sc) (f4 (f4 (fm 8 hA_sum.le) (fm 8 heA.le) (fm 8 hrem.le) (fm 8 heB1.le)) (f4 (fm 24 hs0B1.symm.le) (fm 27 hB1_ind) (fm 7 hx_a0m) hx_degA0) (f4 (fm 8 he0') (fm 8 hy_le) (fm 8 hz_le) (fm 8 hw_le)) (fm 8 h46)) (by ring)
    · have ha0_lo : 6 ≤ a0 := nat_gt_of_not_le ha0_m
      have ha0_eq : a0 = 6 := nat_eq_of_le_le ha0_lo ha0_le; subst ha0_eq
      rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · have ht3 : b1_t3 ≤ 2 := b1_t3_le_two hB1_sum hrem (by decide)
        interval_cases b1_t3
        · exact fc (5*b1_0+2*b1_sl+4*b2p) (f4 (f4 heA.le (fm 3 hrem.symm.le) (fm 4 hB1_sum.symm.le) (fm 2 hb1sl_lo)) (f4 heB1.le (fm 9 hs0B1.symm.le) (fm 9 hB1_ind) hx_a0) (f4 he0' hy_le hz_le hw_le) h46) (by ring)
        · exact fc (3+5*b1_0+9*b1_k2+5*b1_sc+4*b1_sl+4*b2p) (f3 (f4 heA.le (fm 6 hrem.le) (fm 5 hB1_sum.le) heB1.le) (f4 hx_a0 he0' hy_le hz_le) (fa hw_le h46)) (by ring)
        · exact fc (15+5*b1_0+9*b1_k2+5*b1_sc+4*b1_sl+4*b2p) (f3 (f4 heA.le (fm 6 hrem.le) (fm 5 hB1_sum.le) heB1.le) (f4 hx_a0 he0' hy_le hz_le) (fa hw_le h46)) (by ring)
      · exact fc 0 (fa hs0A.symm.le hs0_le) (by ring)
  · have hB0' : s0_A + 1 ≤ 7 := b0_s0_le hB0_s0 (by simp)
    have he0' : e0 ≤ 0 := le_rhs he0_le (by simp [exC5])
    by_cases ha0_m : a0 ≤ 4
    · have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_m
      exact fc (7+12*b1+8*b1_0+8*b1_k2+8*b1_sc+12*b2p+8*k2+8*sc) (f3 (f4 (fm 8 hA_sum.le) (fm 8 heA.le) (fm 36 hrem.le) (fm 8 hB1_sum.le)) (f4 (fm 8 heB1.le) (fm 7 hx_a0m) hx_degA0 (fm 8 he0')) (f4 (fm 8 hy_le) (fm 8 hz_le) (fm 8 hw_le) (fm 8 h46))) (by ring)
    · have ha0_lo : 5 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact fc (1+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 hB0')) (by ring)
      · exact fc (5+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 hB0')) (by ring)
  · have hB0' : s0_A + 1 ≤ 7 := b0_s0_le hB0_s0 (by simp)
    have he0' : e0 ≤ 1 := le_rhs he0_le (by simp [exC5])
    by_cases ha0_m : a0 ≤ 3
    · have hx_a0m : x ≤ 3 * b2s := xmul hx_a0 ha0_m
      exact fc (a0+2*b1+b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 3 hrem.le) hx_a0m) (fa heB h46)) (by ring)
    · have ha0_lo : 4 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact fc (2*b1+b1_0+b1_k2+b1_sc+2*b2p+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 6 hrem.le) hB1_sum.le) (f4 heB1.le hx_a0 he0' hy_le) (f3 hz_le hw_le h46)) (by ring)
      · exact fc (1+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 hB0')) (by ring)
      · exact fc (5+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 hB0')) (by ring)
  · have hB0' : s0_A + 1 ≤ 7 := b0_s0_le hB0_s0 (by simp)
    by_cases ha0_m : a0 ≤ 4
    · have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_m
      exact fc (15+20*b1+12*b2p+8*k2+8*sc) (fa (f4 (fm 8 hA_sum.le) (fm 8 heA.le) (fm 28 hrem.le) (fm 7 hx_a0m)) (f3 hx_degA0 (fm 8 heB) (fm 8 h46))) (by ring)
    · have ha0_lo : 5 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact fc (1+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 hB0')) (by ring)
      · exact fc (5+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 hB0')) (by ring)
  · have hx_a0m : x ≤ 6 * b2s := xmul hx_a0 ha0_le
    exact fc (1+34*b1+26*b2p+8*k2+8*sc) (fa (f4 (fm 8 hA_sum.le) (fm 8 heA.le) (fm 42 hrem.le) (fm 7 hx_a0m)) (f3 hx_degA0 (fm 8 heB) (fm 8 h46))) (by ring)
  · have hx_a0m : x ≤ 6 * b2s := xmul hx_a0 ha0_le
    exact fc (3+a0+5*b1+4*b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 6 hrem.le) hx_a0m) (fa heB h46)) (by ring)
  · have hx_a0m : x ≤ 6 * b2s := xmul hx_a0 ha0_le
    exact fc (9+a0+5*b1+4*b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 6 hrem.le) hx_a0m) (fa heB h46)) (by ring)
  · have hx_a0m : x ≤ 6 * b2s := xmul hx_a0 ha0_le
    exact fc (15+a0+5*b1+4*b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 6 hrem.le) hx_a0m) (fa heB h46)) (by ring)

/-- Helper for `arith_d9_11` at `d = 10`. -/
private lemma arith_d10 {a0 k2 t3 sl sc s0_A eA b2s b2p b1 b0
    b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 e0 x y z w : ℕ}
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = 10)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl) (hs0_le : s0_A ≤ 7)
    (hrem : b2s + b2p + b1 + b0 = 6) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl) (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7)
    (hB0_s0 : s0_A + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * 9)
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ 90) (hxy : x + y ≤ b2s * 10)
    (heB : e0 + eB1 + y + z + w ≤ 9) (he0_le : e0 ≤ exC5 b0)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hw_le : w ≤ b0 * b1) :
    10 + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  apply le_45_of_not_ge_46; intro h46
  have hb0_le : b0 ≤ 6 := le_of_add_eq_r hrem
  have ha0_le : a0 ≤ 5 := a0_le_of_profile hA_sum hsl_lo hs0A hs0_le (by decide)
  interval_cases b0
  · have he0' : e0 ≤ 0 := le_rhs he0_le (by simp [exC5])
    by_cases ha0_m : a0 ≤ 4
    · have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_m
      exact fc (1+a0+2*b1+b1_0+b1_k2+b1_sc+2*b2p+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 4 hrem.le) hB1_sum.le) (f4 heB1.le hx_a0m he0' hy_le) (f3 hz_le hw_le h46)) (by ring)
    · have ha0_lo : 5 ≤ a0 := nat_gt_of_not_le ha0_m
      have ha0_eq : a0 = 5 := nat_eq_of_le_le ha0_lo ha0_le; subst ha0_eq
      exact fc (3*b1+b1_0+b1_k2+b1_sc+3*b2p+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 5 hrem.le) hB1_sum.le) (f4 heB1.le hx_a0 he0' hy_le) (f3 hz_le hw_le h46)) (by ring)
  · have hB0' : s0_A + 1 ≤ 7 := b0_s0_le hB0_s0 (by simp)
    have he0' : e0 ≤ 0 := le_rhs he0_le (by simp [exC5])
    by_cases ha0_m : a0 ≤ 4
    · have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_m
      exact fc (28+14*b1+9*b1_0+9*b1_k2+9*b1_sc+14*b2p+9*k2+9*sc) (f3 (f4 (fm 9 hA_sum.le) (fm 9 heA.le) (fm 41 hrem.le) (fm 9 hB1_sum.le)) (f4 (fm 9 heB1.le) (fm 8 hx_a0m) hx_degA0 (fm 9 he0')) (f4 (fm 9 hy_le) (fm 9 hz_le) (fm 9 hw_le) (fm 9 h46))) (by ring)
    · have ha0_lo : 5 ≤ a0 := nat_gt_of_not_le ha0_m
      have ha0_eq : a0 = 5 := nat_eq_of_le_le ha0_lo ha0_le; subst ha0_eq
      exact fc (3+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 hB0')) (by ring)
  · have hB0' : s0_A + 1 ≤ 7 := b0_s0_le hB0_s0 (by simp)
    by_cases ha0_m : a0 ≤ 4
    · have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_m
      exact fc (a0+3*b1+2*b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 4 hrem.le) hx_a0m) (fa heB h46)) (by ring)
    · have ha0_lo : 5 ≤ a0 := nat_gt_of_not_le ha0_m
      have ha0_eq : a0 = 5 := nat_eq_of_le_le ha0_lo ha0_le; subst ha0_eq
      exact fc (3+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 hB0')) (by ring)
  · have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_le
    exact fc (1+a0+4*b1+3*b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 5 hrem.le) hx_a0m) (fa heB h46)) (by ring)
  · have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_le
    exact fc (6+a0+4*b1+3*b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 5 hrem.le) hx_a0m) (fa heB h46)) (by ring)
  · have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_le
    exact fc (11+a0+4*b1+3*b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 5 hrem.le) hx_a0m) (fa heB h46)) (by ring)
  · have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_le
    exact fc (16+a0+4*b1+3*b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 5 hrem.le) hx_a0m) (fa heB h46)) (by ring)

/-- Helper for `arith_d9_11` at `d = 11`. -/
private lemma arith_d11 {a0 k2 t3 sl sc s0_A eA b2s b2p b1 b0
    b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 e0 x y z w : ℕ}
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = 11)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl) (hs0_le : s0_A ≤ 7)
    (hrem : b2s + b2p + b1 + b0 = 5) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl) (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7)
    (hB0_s0 : s0_A + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * 10)
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ 110) (hxy : x + y ≤ b2s * 11)
    (heB : e0 + eB1 + y + z + w ≤ 7) (he0_le : e0 ≤ exC5 b0)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hw_le : w ≤ b0 * b1) :
    11 + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  apply le_45_of_not_ge_46; intro h46
  have hb0_le : b0 ≤ 5 := le_of_add_eq_r hrem
  have ha0_le : a0 ≤ 5 := a0_le_of_profile hA_sum hsl_lo hs0A hs0_le (by decide)
  interval_cases b0
  · have he0' : e0 ≤ 0 := le_rhs he0_le (by simp [exC5])
    have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_le
    exact fc (14+25*b1+10*b1_0+10*b1_k2+10*b1_sc+25*b2p+10*k2+10*sc) (f3 (f4 (fm 10 hA_sum.le) (fm 10 heA.le) (fm 45 hrem.le) (fm 10 hB1_sum.le)) (f4 (fm 10 heB1.le) (fm 9 hx_a0m) hx_degA0 (fm 10 he0')) (f4 (fm 10 hy_le) (fm 10 hz_le) (fm 10 hw_le) (fm 10 h46))) (by ring)
  · have he0' : e0 ≤ 0 := le_rhs he0_le (by simp [exC5])
    have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_le
    exact fc (19+25*b1+10*b1_0+10*b1_k2+10*b1_sc+25*b2p+10*k2+10*sc) (f3 (f4 (fm 10 hA_sum.le) (fm 10 heA.le) (fm 55 hrem.le) (fm 10 hB1_sum.le)) (f4 (fm 10 heB1.le) (fm 9 hx_a0m) hx_degA0 (fm 10 he0')) (f4 (fm 10 hy_le) (fm 10 hz_le) (fm 10 hw_le) (fm 10 h46))) (by ring)
  · have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_le
    exact fc (1+a0+4*b1+3*b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 5 hrem.le) hx_a0m) (fa heB h46)) (by ring)
  · have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_le
    exact fc (6+a0+4*b1+3*b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 5 hrem.le) hx_a0m) (fa heB h46)) (by ring)
  · have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_le
    exact fc (11+a0+4*b1+3*b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 5 hrem.le) hx_a0m) (fa heB h46)) (by ring)
  · have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_le
    exact fc (16+a0+4*b1+3*b2p+k2+sc) (fa (f4 hA_sum.le heA.le (fm 5 hrem.le) hx_a0m) (fa heB h46)) (by ring)

/-- For `9 ≤ d ≤ 11`, pure Farkas bounds after splitting on `(d, b0, a0)` give `tot ≤ 45`. -/
private lemma arith_d9_11 {d a0 k2 t3 sl sc s0_A eA b2s b2p b1 b0
    b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 e0 x y z w : ℕ}
    (hd_lo : 9 ≤ d) (hd_hi : d ≤ 11)
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = d)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs0_le : s0_A ≤ 7)
    (hrem : b2s + b2p + b1 + b0 = 16 - d) (hb2_le : b2s + b2p ≤ 6)
    (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl)
    (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7)
    (hB0_s0 : s0_A + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * (d - 1))
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ d * (d - 1))
    (hxy : x + y ≤ b2s * d)
    (heB : e0 + eB1 + y + z + w ≤ exC5 (16 - d))
    (he0_le : e0 ≤ exC5 b0)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hw_le : w ≤ b0 * b1) :
    d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  interval_cases d
  · exact arith_d9 hA_sum hsl_lo hsl_hi heA hs0A hs0_le (eq_rhs hrem rfl) hb2_le hb2p_k2
      hB1_sum hb1sl_lo hb1sl_hi heB1 hs0B1 hB1_ind hB0_s0 hx_lo hx_a0 (le_rhs hx_degA0 rfl)
      (le_rhs hx_degA rfl) hxy (le_rhs heB (by simp [exC5])) he0_le hy_le hz_le hw_le
  · exact arith_d10 hA_sum hsl_lo hsl_hi heA hs0A hs0_le (eq_rhs hrem rfl) hb2_le hb2p_k2
      hB1_sum hb1sl_lo hb1sl_hi heB1 hs0B1 hB1_ind hB0_s0 hx_lo hx_a0 (le_rhs hx_degA0 rfl)
      (le_rhs hx_degA rfl) hxy (le_rhs heB (by simp [exC5])) he0_le hy_le hz_le hw_le
  · exact arith_d11 hA_sum hsl_lo hsl_hi heA hs0A hs0_le (eq_rhs hrem rfl) hb2_le hb2p_k2
      hB1_sum hb1sl_lo hb1sl_hi heB1 hs0B1 hB1_ind hB0_s0 hx_lo hx_a0 (le_rhs hx_degA0 rfl)
      (le_rhs hx_degA rfl) hxy (le_rhs heB (by simp [exC5])) he0_le hy_le hz_le hw_le

/-- Non-tight `d = 8` elimination when `e0 = 0`. -/
private lemma arith_d8_simple_e0_zero {a0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b0 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 x y z w : ℕ}
    (hnot : ¬ (a0 = 5 ∧ b0 = 1))
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = 8)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hrem : b2s + b2p + b1 + b0 = 8) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl) (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7)
    (h0a : s0_A + b0 ≤ 7) (h0b : s1_A + b0 ≤ 8) (h0c : s2_A + b0 ≤ 8)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * 7)
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ 56) (hxy : x + y ≤ b2s * 8)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hz_deg : z ≤ b2p * 6)
    (hw_le : w ≤ b0 * b1) (hw_deg : w + b1 + 2 * eB1 ≤ b1 * 8)
    (hyzw_deg : y + z + w ≤ b0 * 8) (heB : y + z + w + eB1 ≤ 16)
    (hdeg_tot : 2 * (8 + eA + 2 * b2p + b1 + x + eB1 + y + z + w) ≤ 136) :
    8 + eA + 2 * b2p + b1 + x + eB1 + y + z + w ≤ 45 := by
  apply le_45_of_not_ge_46; intro h46
  have hb0_le : b0 ≤ 7 := le_of_add_le_r h0a
  have ha0_le : a0 ≤ 6 := a0_le_of_profile hA_sum hsl_lo hs0A (le_of_add_le_l h0a) (by decide)
  interval_cases b0
  · by_cases ha0_m : a0 ≤ 5
    · have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_m
      exact fc (35+46*b1_0+30*b1_k2+31*b1_sl+32*b2p+14*k2+14*sc) (f4 (f4 (fm 14 hA_sum.le) (fm 14 heA.le) (fm 12 hrem.le) (fm 2 hB1_sum.symm.le)) (f4 hb1sl_lo (fm 14 heB1.le) (fm 48 hs0B1.symm.le) (fm 48 hB1_ind)) (f4 (fm 12 hx_a0m) (fm 2 hx_degA0) (fm 14 hy_le) (fm 14 hz_le)) (fa (fm 14 hw_le) (fm 14 h46))) (by ring)
    · have ha0_lo : 6 ≤ a0 := nat_gt_of_not_le ha0_m
      have ha0_eq : a0 = 6 := nat_eq_of_le_le ha0_lo ha0_le; subst ha0_eq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
      exact fc (1+10*b1_0+6*b1_k2+7*b1_sl+8*b2p) (f3 (f4 (fm 2 heA.le) (fm 2 hB1_sum.symm.le) hb1sl_lo (fm 2 heB1.le)) (f4 (fm 12 hs0B1.symm.le) (fm 12 hB1_ind) (fm 2 hx_a0) (fm 2 hy_le)) (f3 (fm 2 hz_le) (fm 2 hw_le) (fm 2 h46))) (by ring)
  · by_cases ha0_m : a0 ≤ 4
    · have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_m
      exact fc (7+17*b1_0+12*b1_k2+2*b1_sc+10*b1_sl+10*b2p+7*k2+7*sc) (f4 (f4 (fm 7 hA_sum.le) (fm 7 heA.le) (fm 16 hrem.le) (fm 2 hB1_sum.le)) (f4 (fm 7 heB1.le) (fm 15 hs0B1.symm.le) (fm 15 hB1_ind) (fm 6 hx_a0m)) (f4 hx_degA0 (fm 7 hy_le) (fm 7 hz_le) (fm 7 hw_le)) (fm 7 h46)) (by ring)
    · have ha0_lo : 5 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact False.elim (hnot (by decide))
      · exact fc (3+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
  · by_cases ha0_m : a0 ≤ 3
    · have hx_a0m : x ≤ 3 * b2s := xmul hx_a0 ha0_m
      exact fc (17+4*b1+7*b1_0+7*b1_k2+7*b1_sc+4*b2p+7*k2+7*sc) (f3 (f4 (fm 7 hA_sum.le) (fm 7 heA.le) (fm 32 hrem.le) (fm 7 hB1_sum.le)) (f4 (fm 7 heB1.le) (fm 6 hx_a0m) hx_degA0 (fm 7 hy_le)) (f3 (fm 7 hz_le) (fm 7 hw_le) (fm 7 h46))) (by ring)
    · have ha0_lo : 4 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact fc (1+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
      · exact fc (5+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
      · exact fc (9+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
  · by_cases ha0_m : a0 ≤ 4
    · have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_m
      exact fc (8+23*b1_0+23*b1_k2+23*b1_sc+121*sl) (f4 (f4 (fm 26 hA_sum.symm.le) (fm 13 hsl_lo) (fm 41 heA.le) (fm 201 hs0A.symm.le)) (f4 (fm 133 hrem.le) (fm 18 hb2p_k2) (fm 23 hB1_sum.le) (fm 23 heB1.le)) (f4 (fm 16 hx_a0m) (fm 25 hx_degA0) (fm 23 hy_le) (fm 23 hz_le)) (f4 (fm 23 hw_le) (fm 201 h0a) (fm 18 heB) (fm 41 h46))) (by ring)
    · have ha0_lo : 5 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact fc (11+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
      · exact fc (15+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
  · exact fc (2+b1_0+b1_k2+b1_sc+4*k2+5*sl) (f4 (f4 (fm 2 hA_sum.symm.le) hsl_lo heA.le (fm 9 hs0A.symm.le)) (f4 (fm 6 hrem.le) hB1_sum.le heB1.le hx_lo) (f4 hx_degA0 hxy hz_le hw_le) (fa (fm 9 h0a) h46)) (by ring)
  · exact fc (3+4*a0+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
  · exact fc (9+4*a0+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
  · exact fc (15+4*a0+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)

/-- Non-tight `d = 8` elimination when `1 ≤ e0`. -/
private lemma arith_d8_simple_e0_pos {a0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b0 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 e0 x y z w : ℕ}
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = 8)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hrem : b2s + b2p + b1 + b0 = 8) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl) (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7)
    (hB0_s0 : s0_A + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7)
    (he0_lo : 1 ≤ e0) (he0_le : e0 ≤ exC5 b0)
    (hb2 : 2 ≤ b0) (hs06 : s0_A ≤ 6) (hs16 : s1_A ≤ 6) (hs27 : s2_A ≤ 7)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * 7)
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ 56) (hxy : x + y ≤ b2s * 8)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hz_deg : z ≤ b2p * 6)
    (hw_le : w ≤ b0 * b1) (hw_deg : w + b1 + 2 * eB1 ≤ b1 * 8)
    (hyzw_deg : y + z + w + 2 * e0 ≤ b0 * 8) (heB : y + z + w + e0 + eB1 ≤ 16)
    (hdeg_tot : 2 * (8 + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w) ≤ 136) :
    8 + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  apply le_45_of_not_ge_46; intro h46
  have hb0_le : b0 ≤ 8 := le_of_add_eq_r hrem
  have ha0_le : a0 ≤ 5 := a0_le_of_profile hA_sum hsl_lo hs0A hs06 (by decide)
  interval_cases b0
  · have hB0' : s0_A + 1 ≤ 7 := b0_s0_le hB0_s0 (by simp)
    have he0' : e0 ≤ 1 := le_rhs he0_le (by simp [exC5])
    by_cases ha0_m : a0 ≤ 3
    · have hx_a0m : x ≤ 3 * b2s := xmul hx_a0 ha0_m
      exact fc (10+4*b1+7*b1_0+7*b1_k2+7*b1_sc+4*b2p+7*k2+7*sc) (f3 (f4 (fm 7 hA_sum.le) (fm 7 heA.le) (fm 32 hrem.le) (fm 7 hB1_sum.le)) (f4 (fm 7 heB1.le) (fm 6 hx_a0m) hx_degA0 (fm 7 hy_le)) (f4 (fm 7 hz_le) (fm 7 hw_le) (fm 7 he0') (fm 7 h46))) (by ring)
    · have ha0_lo : 4 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · rcases a_profile_4 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
          exact fc 0 (f3 hs0A.symm.le hs16 hs1A'.symm.le) (by ring)
        · exact fc 0 (fa hs0A.symm.le hB0') (by ring)
      · rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
          exact fc 0 (f3 hs0A.symm.le hs16 hs1A'.symm.le) (by ring)
        · exact fc 0 (fa hs0A.symm.le hB0') (by ring)
  · have hB0' : s0_A + 1 ≤ 7 := b0_s0_le hB0_s0 (by simp)
    by_cases ha0_m : a0 ≤ 3
    · have hx_a0m : x ≤ 3 * b2s := xmul hx_a0 ha0_m
      exact fc (7+11*b1+4*b2p+7*k2+7*sc) (fa (f4 (fm 7 hA_sum.le) (fm 7 heA.le) (fm 18 hrem.le) (fm 6 hx_a0m)) (f3 hx_degA0 (fm 7 heB) (fm 7 h46))) (by ring)
    · have ha0_lo : 4 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · rcases a_profile_4 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
          exact fc 0 (f3 hs0A.symm.le hs16 hs1A'.symm.le) (by ring)
        · exact fc 0 (fa hs0A.symm.le hB0') (by ring)
      · rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
          exact fc 0 (f3 hs0A.symm.le hs16 hs1A'.symm.le) (by ring)
        · exact fc 0 (fa hs0A.symm.le hB0') (by ring)
  · have hB0' : s0_A + 1 ≤ 7 := b0_s0_le hB0_s0 (by simp)
    by_cases ha0_m : a0 ≤ 4
    · have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_m
      exact fc (1+17*b1+10*b2p+7*k2+7*sc) (fa (f4 (fm 7 hA_sum.le) (fm 7 heA.le) (fm 24 hrem.le) (fm 6 hx_a0m)) (f3 hx_degA0 (fm 7 heB) (fm 7 h46))) (by ring)
    · have ha0_lo : 5 ≤ a0 := nat_gt_of_not_le ha0_m
      have ha0_eq : a0 = 5 := nat_eq_of_le_le ha0_lo ha0_le; subst ha0_eq
      rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
        exact fc 0 (f3 hs0A.symm.le hs16 hs1A'.symm.le) (by ring)
      · exact fc 0 (fa hs0A.symm.le hB0') (by ring)
  · have he0' : e0 ≤ 7 := le_rhs he0_le (by simp [exC5])
    exact fc (1+4*b1+7*b1_0+7*b1_k2+7*b1_sc+4*b2p+7*k2+7*sc) (f3 (f4 (fm 7 hA_sum.le) (fm 7 heA.le) (fm 53 hrem.le) (fm 7 hB1_sum.le)) (f4 (fm 7 heB1.le) hx_degA0 (fm 6 hxy) hy_le) (f4 (fm 7 hz_le) (fm 7 hw_le) (fm 7 he0') (fm 7 h46))) (by ring)
  · have he0' : e0 ≤ 9 := le_rhs he0_le (by simp [exC5])
    exact fc (4+a0+b1_0+b1_k2+b1_sc+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 8 hrem.le) hB1_sum.le) (f4 heB1.le hxy hz_le hw_le) (fa he0' h46)) (by ring)
  · have he0' : e0 ≤ 12 := le_rhs he0_le (by simp [exC5])
    exact fc (8+a0+b1_0+b1_k2+b1_sc+b2s+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 9 hrem.le) hB1_sum.le) (f4 heB1.le hxy hz_le hw_le) (fa he0' h46)) (by ring)
  · have he0' : e0 ≤ 16 := le_rhs he0_le (by simp [exC5])
    exact fc (13+a0+b1_0+b1_k2+b1_sc+2*b2s+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 10 hrem.le) hB1_sum.le) (f4 heB1.le hxy hz_le hw_le) (fa he0' h46)) (by ring)

/-- Non-tight `d = 7` elimination when `e0 = 0`. -/
private lemma arith_d7_simple_e0_zero {a0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b0 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 x y z w : ℕ}
    (hnot : ¬ ((a0 = 5 ∧ b0 = 1) ∨ (a0 = 4 ∧ b0 = 2) ∨
      (a0 = 3 ∧ b0 = 3) ∨ (a0 = 4 ∧ b0 = 3) ∨ (a0 = 4 ∧ b0 = 4)))
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = 7)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hrem : b2s + b2p + b1 + b0 = 9) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl) (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7)
    (h0a : s0_A + b0 ≤ 7) (h0b : s1_A + b0 ≤ 8) (h0c : s2_A + b0 ≤ 8)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * 6)
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ 42) (hxy : x + y ≤ b2s * 7)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hz_deg : z ≤ b2p * 5)
    (hw_le : w ≤ b0 * b1) (hw_deg : w + b1 + 2 * eB1 ≤ b1 * 7)
    (hyzw_deg : y + z + w ≤ b0 * 7) (heB : y + z + w + eB1 ≤ 20)
    (hdeg_tot : 2 * (7 + eA + 2 * b2p + b1 + x + eB1 + y + z + w) ≤ 119) :
    7 + eA + 2 * b2p + b1 + x + eB1 + y + z + w ≤ 45 := by
  apply le_45_of_not_ge_46; intro h46
  have hb0_le : b0 ≤ 7 := le_of_add_le_r h0a
  have ha0_le : a0 ≤ 7 := a0_le_d_of_sum hA_sum
  interval_cases b0
  · by_cases ha0_m : a0 ≤ 6
    · have hx_a0m : x ≤ 6 * b2s := xmul hx_a0 ha0_m
      exact fc (5+48*b1_0+30*b1_k2+33*b1_sl+36*b2p+12*k2+12*sc) (f4 (f4 (fm 12 hA_sum.le) (fm 12 heA.le) (fm 6 hrem.le) (fm 6 hB1_sum.symm.le)) (f4 (fm 3 hb1sl_lo) (fm 12 heB1.le) (fm 54 hs0B1.symm.le) (fm 54 hB1_ind)) (f4 (fm 10 hx_a0m) (fm 2 hx_degA0) (fm 12 hy_le) (fm 12 hz_le)) (fa (fm 12 hw_le) (fm 12 h46))) (by ring)
    · have ha0_lo : 7 ≤ a0 := nat_gt_of_not_le ha0_m
      have ha0_eq : a0 = 7 := nat_eq_of_le_le ha0_lo ha0_le; subst ha0_eq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
      have hb2s_le : b2s ≤ 6 := le_of_add_le_l hb2_le
      interval_cases b2s
      · exact fc (20+b1_0+b1_k2+b1_sc) (f3 (f4 heA.le (fm 2 hrem.le) hB1_sum.le heB1.le) (f4 hx_a0 hy_le hz_le hw_le) h46) (by ring)
      · exact fc (15+b1_0+b1_k2+b1_sc) (f3 (f4 heA.le (fm 2 hrem.le) hB1_sum.le heB1.le) (f4 hx_a0 hy_le hz_le hw_le) h46) (by ring)
      · exact fc (10+b1_0+b1_k2+b1_sc) (f3 (f4 heA.le (fm 2 hrem.le) hB1_sum.le heB1.le) (f4 hx_a0 hy_le hz_le hw_le) h46) (by ring)
      · exact fc (5+b1_0+b1_k2+b1_sc) (f3 (f4 heA.le (fm 2 hrem.le) hB1_sum.le heB1.le) (f4 hx_a0 hy_le hz_le hw_le) h46) (by ring)
      · exact fc (b1_0+b1_k2+b1_sc) (f3 (f4 heA.le (fm 2 hrem.le) hB1_sum.le heB1.le) (f4 hx_a0 hy_le hz_le hw_le) h46) (by ring)
      · exact fc (1+4*b1_0+2*b1_k2+3*b1_sl+4*b2p) (fa (f4 (fm 2 hrem.symm.le) (fm 2 hB1_sum.symm.le) hb1sl_lo (fm 6 hs0B1.symm.le)) (fm 6 hB1_ind)) (by ring)
      · exact fc (5+4*b1_0+2*b1_k2+3*b1_sl+4*b2p) (fa (f4 (fm 2 hrem.symm.le) (fm 2 hB1_sum.symm.le) hb1sl_lo (fm 6 hs0B1.symm.le)) (fm 6 hB1_ind)) (by ring)
  · by_cases ha0_m : a0 ≤ 4
    · have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_m
      exact fc (7+14*b1_0+10*b1_k2+2*b1_sc+8*b1_sl+8*b2p+6*k2+6*sc) (f4 (f4 (fm 6 hA_sum.le) (fm 6 heA.le) (fm 14 hrem.le) (fm 2 hB1_sum.le)) (f4 (fm 6 heB1.le) (fm 12 hs0B1.symm.le) (fm 12 hB1_ind) (fm 5 hx_a0m)) (f4 hx_degA0 (fm 6 hy_le) (fm 6 hz_le) (fm 6 hw_le)) (fm 6 h46)) (by ring)
    · have ha0_lo : 5 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact False.elim (hnot (by decide))
      · exact fc (1+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
      · exact fc (k2+sl+t3) (fa hs0A.symm.le h0a) (by ring)
  · by_cases ha0_m : a0 ≤ 3
    · have hx_a0m : x ≤ 3 * b2s := xmul hx_a0 ha0_m
      exact fc (14+18*b1_0+15*b1_k2+9*b1_sc+6*b1_sl+6*b2p+12*k2+12*sc) (f4 (f4 (fm 12 hA_sum.le) (fm 12 heA.le) (fm 45 hrem.le) (fm 9 hB1_sum.le)) (f4 (fm 12 heB1.le) (fm 9 hs0B1.symm.le) (fm 9 hB1_ind) (fm 10 hx_a0m)) (f4 (fm 2 hx_degA0) (fm 12 hy_le) (fm 12 hz_le) (fm 12 hw_le)) (fm 12 h46)) (by ring)
    · have ha0_lo : 4 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact False.elim (hnot (by decide))
      · exact fc (3+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
      · exact fc (7+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
      · exact fc (1+k2+sl+t3) (fa hs0A.symm.le h0a) (by ring)
  · by_cases ha0_m : a0 ≤ 2
    · have hx_a0m : x ≤ 2 * b2s := xmul hx_a0 ha0_m
      exact fc (1+a0+b1_0+b1_k2+b1_sc+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 5 hrem.le) hB1_sum.le) (f4 heB1.le hx_a0m hy_le hz_le) (fa hw_le h46)) (by ring)
    · have ha0_lo : 3 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact False.elim (hnot (by decide))
      · exact False.elim (hnot (by decide))
      · exact fc (9+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
      · exact fc (1+k2+sl+t3) (fa hs0A.symm.le h0a) (by ring)
      · exact fc (2+k2+sl+t3) (fa hs0A.symm.le h0a) (by ring)
  · by_cases ha0_m : a0 ≤ 3
    · have hx_a0m : x ≤ 3 * b2s := xmul hx_a0 ha0_m
      exact fc (5+6*b1_0+6*b1_k2+6*b1_sc+9*k2+3*sc+6*sl) (f4 (f4 (fm 3 hA_sum.le) (fm 6 heA.le) (fm 9 hs0A.symm.le) (fm 36 hrem.le)) (f4 (fm 6 hB1_sum.le) (fm 6 heB1.le) (fm 4 hx_a0m) (fm 2 hx_degA0)) (f4 (fm 6 hy_le) (fm 6 hz_le) (fm 6 hw_le) (fm 9 h0a)) (fm 6 h46)) (by ring)
    · have ha0_lo : 4 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact False.elim (hnot (by decide))
      · exact fc (15+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
      · exact fc (2+k2+sl+t3) (fa hs0A.symm.le h0a) (by ring)
      · exact fc (3+k2+sl+t3) (fa hs0A.symm.le h0a) (by ring)
  · exact fc (1+4*a0+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
  · exact fc (7+4*a0+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
  · exact fc (13+4*a0+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)

/-- Non-tight `d = 7` elimination when `1 ≤ e0`. -/
private lemma arith_d7_simple_e0_pos {a0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b0 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 e0 x y z w : ℕ}
    (hnot : ¬ ((a0 = 4 ∧ b0 = 2) ∨ (a0 = 3 ∧ b0 = 3) ∨
      (a0 = 4 ∧ b0 = 3) ∨ (a0 = 4 ∧ b0 = 4)))
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = 7)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hrem : b2s + b2p + b1 + b0 = 9) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl) (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7)
    (hB0_s0 : s0_A + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7)
    (he0_lo : 1 ≤ e0) (he0_le : e0 ≤ exC5 b0)
    (hb2 : 2 ≤ b0) (hs06 : s0_A ≤ 6) (hs16 : s1_A ≤ 6) (hs27 : s2_A ≤ 7)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * 6)
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ 42) (hxy : x + y ≤ b2s * 7)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hz_deg : z ≤ b2p * 5)
    (hw_le : w ≤ b0 * b1) (hw_deg : w + b1 + 2 * eB1 ≤ b1 * 7)
    (hyzw_deg : y + z + w + 2 * e0 ≤ b0 * 7) (heB : y + z + w + e0 + eB1 ≤ 20)
    (hdeg_tot : 2 * (7 + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w) ≤ 119) :
    7 + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  apply le_45_of_not_ge_46; intro h46
  have hb0_le : b0 ≤ 9 := le_of_add_eq_r hrem
  have ha0_le : a0 ≤ 5 := a0_le_of_profile hA_sum hsl_lo hs0A hs06 (by decide)
  interval_cases b0
  · have he0' : e0 ≤ 1 := le_rhs he0_le (by simp [exC5])
    by_cases ha0_m : a0 ≤ 3
    · have hx_a0m : x ≤ 3 * b2s := xmul hx_a0 ha0_m
      exact fc (2+18*b1_0+15*b1_k2+9*b1_sc+6*b1_sl+6*b2p+12*k2+12*sc) (f4 (f4 (fm 12 hA_sum.le) (fm 12 heA.le) (fm 45 hrem.le) (fm 9 hB1_sum.le)) (f4 (fm 12 heB1.le) (fm 9 hs0B1.symm.le) (fm 9 hB1_ind) (fm 10 hx_a0m)) (f4 (fm 2 hx_degA0) (fm 12 hy_le) (fm 12 hz_le) (fm 12 hw_le)) (fa (fm 12 he0') (fm 12 h46))) (by ring)
    · have ha0_lo : 4 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact False.elim (hnot (by decide))
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
        have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
        exact fc 0 (f3 hs0A.symm.le hs16 hs1A'.symm.le) (by ring)
  · by_cases ha0_m : a0 ≤ 2
    · have hx_a0m : x ≤ 2 * b2s := xmul hx_a0 ha0_m
      exact fc (2*a0+2*b1_0+2*b1_k2+2*b1_sc+2*k2+2*sc) (f3 (f4 (fm 2 hA_sum.le) (fm 2 heA.le) (fm 7 hrem.le) (fm 2 hB1_sum.le)) (f4 (fm 2 heB1.le) (fm 2 hx_a0m) hy_le hz_le) (f3 hw_le hyzw_deg (fm 2 h46))) (by ring)
    · have ha0_lo : 3 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact False.elim (hnot (by decide))
      · exact False.elim (hnot (by decide))
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
        have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
        exact fc 0 (f3 hs0A.symm.le hs16 hs1A'.symm.le) (by ring)
  · by_cases ha0_m : a0 ≤ 2
    · have hx_a0m : x ≤ 2 * b2s := xmul hx_a0 ha0_m
      exact fc (1+a0+b1+k2+sc) (fa (f4 hA_sum.le heA.le (fm 2 hrem.le) hx_a0m) (fa heB h46)) (by ring)
    · have ha0_lo : 3 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · rcases a_profile_4 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · exact fc (1+2*b1+b2p) (fa (f4 heA.le (fm 3 hrem.le) hx_a0 heB) h46) (by ring)
        · exact fc (2*b1+b2p) (fa (f4 heA.le (fm 3 hrem.le) hx_a0 heB) h46) (by ring)
      · exact False.elim (hnot (by decide))
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
        have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
        exact fc 0 (f3 hs0A.symm.le hs16 hs1A'.symm.le) (by ring)
  · have hB0' : s0_A + 2 ≤ 7 := b0_s0_le hB0_s0 (by simp)
    have he0' : e0 ≤ 7 := le_rhs he0_le (by simp [exC5])
    by_cases ha0_m : a0 ≤ 3
    · have hx_a0m : x ≤ 3 * b2s := xmul hx_a0 ha0_m
      exact fc (11+9*b1+3*b2p+6*k2+6*sc) (fa (f4 (fm 6 hA_sum.le) (fm 6 heA.le) (fm 15 hrem.le) (fm 5 hx_a0m)) (f3 hx_degA0 (fm 6 heB) (fm 6 h46))) (by ring)
    · have ha0_lo : 4 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact fc (b1_0+b1_k2+b1_sc+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 7 hrem.le) hB1_sum.le) (f4 heB1.le hxy hz_le hw_le) (fa he0' h46)) (by ring)
      · exact fc (3+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 hB0')) (by ring)
  · have he0' : e0 ≤ 9 := le_rhs he0_le (by simp [exC5])
    exact fc (3+2*a0+2*k2+2*sc) (f3 (f4 (fm 2 hA_sum.le) (fm 2 heA.le) (fm 14 hrem.le) (fm 2 hxy)) (f4 (fm 2 hz_deg) hw_le hw_deg (fm 2 he0')) (fm 2 h46)) (by ring)
  · have he0' : e0 ≤ 12 := le_rhs he0_le (by simp [exC5])
    exact fc (1+a0+b1_0+b1_k2+b1_sc+2*b2s+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 9 hrem.le) hB1_sum.le) (f4 heB1.le hxy hz_le hw_le) (fa he0' h46)) (by ring)
  · have he0' : e0 ≤ 16 := le_rhs he0_le (by simp [exC5])
    exact fc (5+a0+b1_0+b1_k2+b1_sc+3*b2s+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 10 hrem.le) hB1_sum.le) (f4 heB1.le hxy hz_le hw_le) (fa he0' h46)) (by ring)
  · have he0' : e0 ≤ 20 := le_rhs he0_le (by simp [exC5])
    exact fc (11+a0+b1_0+b1_k2+b1_sc+4*b2s+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 11 hrem.le) hB1_sum.le) (f4 heB1.le hxy hz_le hw_le) (fa he0' h46)) (by ring)

/-- Non-tight `d = 6` elimination when `e0 = 0`. -/
private lemma arith_d6_simple_e0_zero {a0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b0 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 x y z w : ℕ}
    (hnot : ¬ ((a0 = 3 ∧ b0 = 4) ∨ (a0 = 3 ∧ b0 = 5) ∨
      (a0 = 4 ∧ b0 = 3) ∨ (a0 = 4 ∧ b0 = 4) ∨
      (a0 = 6 ∧ b0 = 2) ∨ (a0 = 6 ∧ b0 = 3) ∨ (a0 = 6 ∧ b0 = 4)))
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = 6)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hrem : b2s + b2p + b1 + b0 = 10) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl) (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7)
    (h0a : s0_A + b0 ≤ 7) (h0b : s1_A + b0 ≤ 8) (h0c : s2_A + b0 ≤ 8)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * 5)
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ 30) (hxy : x + y ≤ b2s * 6)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hz_deg : z ≤ b2p * 4)
    (hw_le : w ≤ b0 * b1) (hw_deg : w + b1 + 2 * eB1 ≤ b1 * 6)
    (hyzw_deg : y + z + w ≤ b0 * 6) (heB : y + z + w + eB1 ≤ 25)
    (hdeg_tot : 2 * (6 + eA + 2 * b2p + b1 + x + eB1 + y + z + w) ≤ 102) :
    6 + eA + 2 * b2p + b1 + x + eB1 + y + z + w ≤ 45 := by
  apply le_45_of_not_ge_46; intro h46
  have hb0_le : b0 ≤ 7 := le_of_add_le_r h0a
  have ha0_le : a0 ≤ 6 := a0_le_d_of_sum hA_sum
  interval_cases b0
  · have hx_a0m : x ≤ 6 * b2s := xmul hx_a0 ha0_le
    exact fc (13+19*b1_0+12*b1_k2+13*b1_sl+14*b2p+5*k2+5*sc) (f4 (f4 (fm 5 hA_sum.le) (fm 5 heA.le) (fm 3 hrem.le) (fm 2 hB1_sum.symm.le)) (f4 hb1sl_lo (fm 5 heB1.le) (fm 21 hs0B1.symm.le) (fm 21 hB1_ind)) (f4 (fm 4 hx_a0m) hx_degA0 (fm 5 hy_le) (fm 5 hz_le)) (fa (fm 5 hw_le) (fm 5 h46))) (by ring)
  · by_cases ha0_m : a0 ≤ 5
    · have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_m
      exact fc (4+15*b1_0+10*b1_k2+10*b1_sl+10*b2p+5*k2+5*sc) (f3 (f4 (fm 5 hA_sum.le) (fm 5 heA.le) (fm 5 hrem.le) (fm 5 heB1.le)) (f4 (fm 15 hs0B1.symm.le) (fm 15 hB1_ind) (fm 4 hx_a0m) hx_degA0) (fa (fm 5 hyzw_deg) (fm 5 h46))) (by ring)
    · have ha0_lo : 6 ≤ a0 := nat_gt_of_not_le ha0_m
      have ha0_eq : a0 = 6 := nat_eq_of_le_le ha0_lo ha0_le; subst ha0_eq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
      have hb2s_le : b2s ≤ 6 := le_of_add_le_l hb2_le
      interval_cases b2s
      · exact fc (12+b1_0+b1_k2+b1_sc) (f3 (f4 heA.le (fm 3 hrem.le) hB1_sum.le heB1.le) (f4 hx_a0 hy_le hz_le hw_le) h46) (by ring)
      · exact fc (9+b1_0+b1_k2+b1_sc) (fa (f4 heA.le (fm 3 hrem.le) hB1_sum.le heB1.le) (f4 hxy hz_le hw_le h46)) (by ring)
      · exact fc (6+b1_0+b1_k2+b1_sc) (fa (f4 heA.le (fm 3 hrem.le) hB1_sum.le heB1.le) (f4 hxy hz_le hw_le h46)) (by ring)
      · exact fc (3+b1_0+b1_k2+b1_sc) (fa (f4 heA.le (fm 3 hrem.le) hB1_sum.le heB1.le) (f4 hxy hz_le hw_le h46)) (by ring)
      · exact fc (b1_0+b1_k2+b1_sc) (fa (f4 heA.le (fm 3 hrem.le) hB1_sum.le heB1.le) (f4 hxy hz_le hw_le h46)) (by ring)
      · exact fc (1+4*b1_0+2*b1_k2+3*b1_sl+4*b2p) (fa (f4 (fm 2 hrem.symm.le) (fm 2 hB1_sum.symm.le) hb1sl_lo (fm 6 hs0B1.symm.le)) (fm 6 hB1_ind)) (by ring)
      · exact fc (5+4*b1_0+2*b1_k2+3*b1_sl+4*b2p) (fa (f4 (fm 2 hrem.symm.le) (fm 2 hB1_sum.symm.le) hb1sl_lo (fm 6 hs0B1.symm.le)) (fm 6 hB1_ind)) (by ring)
  · by_cases ha0_m : a0 ≤ 3
    · have hx_a0m : x ≤ 3 * b2s := xmul hx_a0 ha0_m
      exact fc (11+3*b1_0+3*b1_k2+3*b1_sc+3*k2+3*sc) (f3 (f4 (fm 3 hA_sum.le) (fm 3 heA.le) (fm 6 hrem.le) (fm 3 hB1_sum.le)) (f4 (fm 3 heB1.le) (fm 2 hx_a0m) hx_degA0 (fm 3 hyzw_deg)) (fa (fm 3 h46) (fm 2 ha0_m))) (by ring)
    · have ha0_lo : 4 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
        exact fc (3*b1_0+2*b1_k2+2*b1_sl+2*b2p) (fa (f4 heA.le hrem.le heB1.le (fm 3 hs0B1.symm.le)) (f4 (fm 3 hB1_ind) hx_a0 hyzw_deg h46)) (by ring)
      · exact fc (1+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
      · exact False.elim (hnot (by decide))
  · by_cases ha0_m : a0 ≤ 2
    · have hx_a0m : x ≤ 2 * b2s := xmul hx_a0 ha0_m
      exact fc (1+a0+b1_0+b1_k2+b1_sc+k2+sc) (fa (f4 hA_sum.le heA.le (fm 2 hrem.le) hB1_sum.le) (f4 heB1.le hx_a0m hyzw_deg h46)) (by ring)
    · have ha0_lo : 3 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · have ht3 : b1_t3 ≤ 2 := b1_t3_le_two hB1_sum hrem (by decide)
          interval_cases b1_t3
          · exact fc (1+16*b1_0+15*b1_k2) (f3 (f4 (fm 17 heA.le) (fm 33 hrem.le) hb2p_k2 (fm 16 hB1_sum.le)) (f4 hb1sl_hi (fm 17 heB1.le) (fm 11 hx_a0) (fm 6 hx_degA0)) (fa (fm 17 hyzw_deg) (fm 17 h46))) (by ring)
          · exact fc (2*b1_0+3*b1_k2+2*b1_sc+b1_sl+b2p) (fa (f4 heA.le (fm 3 hrem.le) (fm 2 hB1_sum.le) heB1.le) (f3 hx_a0 hyzw_deg h46)) (by ring)
          · exact fc (2*b1_0+3*b1_k2+2*b1_sc+b1_sl+b2p) (f3 (f4 heA.le (fm 6 hrem.le) (fm 2 hB1_sum.le) heB1.le) (f4 hx_a0 hy_le hz_le hw_le) h46) (by ring)
        · exact fc 0 (fa hs0A.symm.le h0a) (by ring)
      · exact False.elim (hnot (by decide))
      · exact fc (7+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
      · exact False.elim (hnot (by decide))
  · interval_cases a0
    · rcases min2_cases (k2 + t3) with ⟨h0, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2] at hs2A; exact fc (2+2*k2) (fa (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 3 hs0A.symm.le) (fm 3 h0a)) (fm 3 h0.le)) (by ring)
      · rw [h2] at hs2A; exact fc 7 (f4 (f4 (fm 4 hA_sum.symm.le) (fm 2 hsl_lo) (fm 4 heA.le) (fm 10 hs0A.symm.le)) (f4 (fm 22 hrem.le) (fm 2 hb2p_k2) hx_lo hx_a0) (f4 (fm 4 hxy) (fm 4 hz_le) (fm 2 hw_le) (fm 2 hw_deg)) (f3 (fm 10 h0a) (fm 4 h46) (fm 14 h1.le))) (by ring)
      · rw [h2] at hs2A; exact fc (3+14*sl) (f4 (f4 (fm 4 hA_sum.symm.le) (fm 2 hsl_lo) (fm 4 heA.le) (fm 24 hs0A.symm.le)) (f4 (fm 22 hrem.le) (fm 2 hb2p_k2) hx_lo hx_a0) (f4 (fm 4 hxy) (fm 4 hz_le) (fm 2 hw_le) (fm 2 hw_deg)) (f3 (fm 4 h46) (fm 24 h0c) (fm 24 hs2A.symm.le))) (by ring)
    · rcases min2_cases (k2 + t3) with ⟨h0, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2] at hs2A; exact fc (3+2*k2) (fa (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 3 hs0A.symm.le) (fm 3 h0a)) (fm 3 h0.le)) (by ring)
      · rw [h2] at hs2A; exact fc (5+eB1) (f4 (f4 (fm 3 heA.le) (fm 3 hs0A.symm.le) (fm 17 hrem.le) hb2p_k2) (f4 hx_lo hx_a0 (fm 3 hxy) (fm 3 hz_le)) (f4 hw_le (fm 2 hw_deg) (fm 3 h0a) (fm 3 h46)) (fm 6 h1.le)) (by ring)
      · rw [h2] at hs2A; exact fc (17+b1+12*sl) (f4 (f4 (fm 6 heA.le) (fm 18 hs0A.symm.le) (fm 34 hrem.le) (fm 2 hb2p_k2)) (f4 (fm 2 hx_lo) (fm 2 hx_a0) (fm 6 hxy) (fm 6 hz_le)) (f4 (fm 3 hw_le) (fm 3 hw_deg) (fm 6 h46) (fm 18 h0c)) (fm 18 hs2A.symm.le)) (by ring)
    · exact fc (1+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
    · exact False.elim (hnot (by decide))
    · exact False.elim (hnot (by decide))
    · exact fc (1+k2+sl+t3) (fa hs0A.symm.le h0a) (by ring)
    · exact False.elim (hnot (by decide))
  · by_cases ha0_m : a0 ≤ 2
    · exact fc (1+9*a0+2*b1+2*b2s+3*eB1+6*sl) (f3 (f4 (fm 3 heA.le) (fm 9 hs0A.symm.le) (fm 20 hrem.le) hb2p_k2) (f4 (fm 3 hxy) (fm 3 hz_le) (fm 3 hw_deg) (fm 9 h0a)) (fm 3 h46)) (by ring)
    · have ha0_lo : 3 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact False.elim (hnot (by decide))
      · exact fc (15+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
      · exact fc (2+k2+sl+t3) (fa hs0A.symm.le h0a) (by ring)
      · exact fc (3+k2+sl+t3) (fa hs0A.symm.le h0a) (by ring)
  · exact fc (5+4*a0+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
  · exact fc (11+4*a0+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)

/-- Non-tight `d = 6` elimination when `1 ≤ e0`. -/
private lemma arith_d6_simple_e0_pos {a0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b0 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 e0 x y z w : ℕ}
    (hnot : ¬ ((a0 = 3 ∧ b0 = 4) ∨ (a0 = 3 ∧ b0 = 5) ∨
      (a0 = 4 ∧ b0 = 3) ∨ (a0 = 4 ∧ b0 = 4) ∨
      (a0 = 6 ∧ b0 = 2) ∨ (a0 = 6 ∧ b0 = 3) ∨ (a0 = 6 ∧ b0 = 4)))
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = 6)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hrem : b2s + b2p + b1 + b0 = 10) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl) (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7)
    (hB0_s0 : s0_A + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7)
    (he0_lo : 1 ≤ e0) (he0_le : e0 ≤ exC5 b0)
    (hb2 : 2 ≤ b0) (hs06 : s0_A ≤ 6) (hs16 : s1_A ≤ 6) (hs27 : s2_A ≤ 7)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * 5)
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ 30) (hxy : x + y ≤ b2s * 6)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hz_deg : z ≤ b2p * 4)
    (hw_le : w ≤ b0 * b1) (hw_deg : w + b1 + 2 * eB1 ≤ b1 * 6)
    (hyzw_deg : y + z + w + 2 * e0 ≤ b0 * 6) (heB : y + z + w + e0 + eB1 ≤ 25)
    (hdeg_tot : 2 * (6 + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w) ≤ 102) :
    6 + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  apply le_45_of_not_ge_46; intro h46
  have hb0_le : b0 ≤ 10 := le_of_add_eq_r hrem
  have ha0_le : a0 ≤ 6 := a0_le_d_of_sum hA_sum
  interval_cases b0
  · by_cases ha0_m : a0 ≤ 4
    · have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_m
      exact fc (1+2*b1_0+2*b1_k2+2*b1_sc+2*k2+2*sc) (f3 (f4 (fm 2 hA_sum.le) (fm 2 heA.le) (fm 4 hrem.le) (fm 2 hB1_sum.le)) (f4 (fm 2 heB1.le) hx_a0m hx_degA0 (fm 2 he0_lo)) (f3 (fm 2 hyzw_deg) (fm 2 h46) (fm 3 ha0_m))) (by ring)
    · have ha0_lo : 5 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact a_profile_1 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
      · exact False.elim (hnot (by decide))
  · by_cases ha0_m : a0 ≤ 3
    · have hx_a0m : x ≤ 3 * b2s := xmul hx_a0 ha0_m
      exact fc (2+3*b1_0+3*b1_k2+3*b1_sc+3*k2+3*sc) (f3 (f4 (fm 3 hA_sum.le) (fm 3 heA.le) (fm 6 hrem.le) (fm 3 hB1_sum.le)) (f4 (fm 3 heB1.le) (fm 2 hx_a0m) hx_degA0 (fm 3 he0_lo)) (f3 (fm 3 hyzw_deg) (fm 3 h46) (fm 2 ha0_m))) (by ring)
    · have ha0_lo : 4 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact False.elim (hnot (by decide))
      · exact a_profile_1 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
      · exact False.elim (hnot (by decide))
  · interval_cases a0
    · rcases a_profile_6_k2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with rfl | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact fc (1+b2s+2*sc) (f3 (f4 (fm 2 hA_sum.le) (fm 2 heA.le) (fm 7 hrem.le) hb2p_k2) (f4 hx_a0 hxy hz_le hw_deg) (fa hyzw_deg (fm 2 h46))) (by ring)
      · exact fc (b1_0+b1_k2+b1_sc+2*b2s) (fa (f4 heA.le (fm 2 hrem.le) hB1_sum.le heB1.le) (f4 hx_a0 he0_lo hyzw_deg h46)) (by ring)
      · exact fc (1+b1_0+b1_k2+b1_sc+2*b2s) (fa (f4 heA.le (fm 2 hrem.le) hB1_sum.le heB1.le) (f4 hx_a0 he0_lo hyzw_deg h46)) (by ring)
    · exact fc (3+4*b1_0+4*b1_k2+4*b1_sc+4*b2s+6*sc) (f4 (f4 (fm 6 hA_sum.le) (fm 6 heA.le) (fm 15 hrem.le) hb2p_k2) (f4 (fm 4 hB1_sum.le) (fm 4 heB1.le) (fm 5 hx_a0) hxy) (f4 hz_le hw_deg (fm 4 he0_lo) (fm 5 hyzw_deg)) (fm 6 h46)) (by ring)
    · exact fc (b1_0+b1_k2+b1_sc+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 2 hrem.le) hB1_sum.le) (f4 heB1.le hx_a0 he0_lo hyzw_deg) h46) (by ring)
    · exact False.elim (hnot (by decide))
    · exact False.elim (hnot (by decide))
    · exact a_profile_1 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
    · exact False.elim (hnot (by decide))
  · have hB0' : s0_A + 2 ≤ 7 := b0_s0_le hB0_s0 (by simp)
    have he0' : e0 ≤ 7 := le_rhs he0_le (by simp [exC5])
    interval_cases a0
    · rcases a_profile_6_k2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with rfl | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact fc (2+b2s+2*sc) (f3 (f4 (fm 2 hA_sum.le) (fm 2 heA.le) (fm 7 hrem.le) (fm 2 hb2p_k2)) (f4 hx_a0 hxy hz_le hw_deg) (fa hyzw_deg (fm 2 h46))) (by ring)
      · exact fc (1+b1+2*b2s) (fa (f4 (fm 2 heA.le) (fm 8 hrem.le) hx_a0 hxy) (f4 hz_deg hw_deg hyzw_deg (fm 2 h46))) (by ring)
      · exact fc (3+b1+2*b2s) (fa (f4 (fm 2 heA.le) (fm 8 hrem.le) hx_a0 hxy) (f4 hz_deg hw_deg hyzw_deg (fm 2 h46))) (by ring)
    · exact fc (4+2*b1+2*b2s+6*sc) (f3 (f4 (fm 6 hA_sum.le) (fm 6 heA.le) (fm 23 hrem.le) hb2p_k2) (f4 (fm 3 hx_a0) (fm 3 hxy) (fm 3 hz_deg) (fm 3 hw_deg)) (fa (fm 3 hyzw_deg) (fm 6 h46))) (by ring)
    · exact fc (1+b1+2*k2+2*sc) (f3 (f4 (fm 2 hA_sum.le) (fm 2 heA.le) (fm 8 hrem.le) hx_a0) (f4 hxy hz_deg hw_deg hyzw_deg) (fm 2 h46)) (by ring)
    · exact False.elim (hnot (by decide))
    · exact fc (eB1+k2+sc) (fa (f4 hA_sum.le heA.le (fm 6 hrem.le) hxy) (f4 hz_deg hw_deg he0' h46)) (by ring)
    · exact fc (1+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 hB0')) (by ring)
    · exact fc (k2+sl+t3) (fa hs0A.symm.le hB0') (by ring)
  · have he0' : e0 ≤ 9 := le_rhs he0_le (by simp [exC5])
    exact fc (a0+eB1+k2+sc) (fa (f4 hA_sum.le heA.le (fm 6 hrem.le) hxy) (f4 hz_deg hw_deg he0' h46)) (by ring)
  · have he0' : e0 ≤ 12 := le_rhs he0_le (by simp [exC5])
    exact fc (3+a0+eB1+k2+sc) (fa (f4 hA_sum.le heA.le (fm 6 hrem.le) hxy) (f4 hz_deg hw_deg he0' h46)) (by ring)
  · have he0' : e0 ≤ 16 := le_rhs he0_le (by simp [exC5])
    exact fc (5+a0+eB1+k2+sc) (fa (f4 hA_sum.le heA.le (fm 6 hrem.le) hxy) (f4 hz_deg hw_deg he0' h46)) (by ring)
  · have he0' : e0 ≤ 20 := le_rhs he0_le (by simp [exC5])
    exact fc (2+a0+b1_0+b1_k2+b1_sc+5*b2s+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 11 hrem.le) hB1_sum.le) (f4 heB1.le hxy hz_le hw_le) (fa he0' h46)) (by ring)
  · have he0' : e0 ≤ 25 := le_rhs he0_le (by simp [exC5])
    exact fc (8+a0+b1_0+b1_k2+b1_sc+6*b2s+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 12 hrem.le) hB1_sum.le) (f4 heB1.le hxy hz_le hw_le) (fa he0' h46)) (by ring)

/-- Non-tight `(d, a0, b0)` elimination for `d ∈ {6, 7, 8}` using only simple bounds. -/
private lemma arith_d678_simple {d a0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b0 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 e0 x y z w : ℕ}
    (hd_lo : 6 ≤ d) (hd_hi : d ≤ 8)
    (hnot_tight : ¬ ((d = 8 ∧ a0 = 5 ∧ b0 = 1) ∨
      (d = 7 ∧ a0 = 5 ∧ b0 = 1) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 2) ∨
      (d = 7 ∧ a0 = 3 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 4) ∨
      (d = 6 ∧ a0 = 3 ∧ b0 = 4) ∨ (d = 6 ∧ a0 = 3 ∧ b0 = 5) ∨
      (d = 6 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 4 ∧ b0 = 4) ∨
      (d = 6 ∧ a0 = 6 ∧ b0 = 2) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 4)))
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = d)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hs0_le : s0_A ≤ 7) (hs2_le : s2_A ≤ 8)
    (hrem : b2s + b2p + b1 + b0 = 16 - d) (hb2_le : b2s + b2p ≤ 6)
    (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl)
    (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7)
    (hB0_s0 : s0_A + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7)
    (he0_le : e0 ≤ exC5 b0)
    (he0_zero : e0 = 0 → s0_A + b0 ≤ 7 ∧ s1_A + b0 ≤ 8 ∧ s2_A + b0 ≤ 8)
    (he0_pos : 1 ≤ e0 → 2 ≤ b0 ∧ s0_A ≤ 6 ∧ s1_A ≤ 6 ∧ s2_A ≤ 7 ∧
      (s0_A = 6 → b0 ≤ 4 ∧ (3 ≤ b0 → b0 * (b0 - 1) / 2 ≤ e0)) ∧
      (s1_A = 6 → b0 = 3 → 2 ≤ e0) ∧ (s1_A = 6 → b0 = 4 → 4 ≤ e0) ∧
      (s1_A + b0 = 9 → 2 ≤ e0) ∧ (s0_A + b0 = 9 → 3 ≤ e0))
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * (d - 1))
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ d * (d - 1))
    (hxy : x + y ≤ b2s * d)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hz_deg : z ≤ b2p * (d - 2))
    (hw_le : w ≤ b0 * b1) (hw_deg : w + b1 + 2 * eB1 ≤ b1 * d)
    (hyzw_deg : y + z + w + 2 * e0 ≤ b0 * d)
    (heB : y + z + w + e0 + eB1 ≤ exC5 (16 - d))
    (hdeg_tot : 2 * (d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w) ≤ 17 * d) :
    d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  clear hs0_le hs2_le
  interval_cases d
  · have heB' := le_rhs heB (by simp [exC5] : exC5 (16 - 6) = 25)
    have hnot6 : ¬ ((a0 = 3 ∧ b0 = 4) ∨ (a0 = 3 ∧ b0 = 5) ∨
        (a0 = 4 ∧ b0 = 3) ∨ (a0 = 4 ∧ b0 = 4) ∨
        (a0 = 6 ∧ b0 = 2) ∨ (a0 = 6 ∧ b0 = 3) ∨ (a0 = 6 ∧ b0 = 4)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
        exact hnot_tight (by simp [h1, h2])
    by_cases he0 : e0 = 0
    · obtain ⟨h0a, h0b, h0c⟩ := he0_zero he0; subst he0
      simpa using arith_d6_simple_e0_zero hnot6 hA_sum hsl_lo hsl_hi heA hs0A hs1A hs2A
        (eq_rhs hrem rfl) hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1 hs0B1 hB1_ind h0a h0b h0c
        hx_lo hx_a0 (le_rhs hx_degA0 rfl) (le_rhs hx_degA rfl) hxy hy_le hz_le (le_rhs hz_deg rfl)
        hw_le hw_deg (le_of_add_zero_mul hyzw_deg) (le_of_add_zero_mid heB')
        (by simpa using (le_rhs hdeg_tot rfl : _ ≤ 102))
    · have he0p : 1 ≤ e0 := Nat.pos_of_ne_zero he0
      obtain ⟨hb2, hs06, hs16, hs27, _⟩ := he0_pos he0p
      exact arith_d6_simple_e0_pos hnot6 hA_sum hsl_lo hsl_hi heA hs0A hs1A hs2A
        (eq_rhs hrem rfl) hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1 hs0B1 hB1_ind hB0_s0
        he0p he0_le hb2 hs06 hs16 hs27 hx_lo hx_a0 (le_rhs hx_degA0 rfl) (le_rhs hx_degA rfl) hxy
        hy_le hz_le (le_rhs hz_deg rfl) hw_le hw_deg hyzw_deg heB' (le_rhs hdeg_tot rfl)
  · have heB' := le_rhs heB (by simp [exC5] : exC5 (16 - 7) = 20)
    have hnot7 : ¬ ((a0 = 5 ∧ b0 = 1) ∨ (a0 = 4 ∧ b0 = 2) ∨
        (a0 = 3 ∧ b0 = 3) ∨ (a0 = 4 ∧ b0 = 3) ∨ (a0 = 4 ∧ b0 = 4)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
        exact hnot_tight (by simp [h1, h2])
    by_cases he0 : e0 = 0
    · obtain ⟨h0a, h0b, h0c⟩ := he0_zero he0; subst he0
      simpa using arith_d7_simple_e0_zero hnot7 hA_sum hsl_lo hsl_hi heA hs0A hs1A hs2A
        (eq_rhs hrem rfl) hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1 hs0B1 hB1_ind h0a h0b h0c
        hx_lo hx_a0 (le_rhs hx_degA0 rfl) (le_rhs hx_degA rfl) hxy hy_le hz_le (le_rhs hz_deg rfl)
        hw_le hw_deg (le_of_add_zero_mul hyzw_deg) (le_of_add_zero_mid heB')
        (by simpa using (le_rhs hdeg_tot rfl : _ ≤ 119))
    · have he0p : 1 ≤ e0 := Nat.pos_of_ne_zero he0
      obtain ⟨hb2, hs06, hs16, hs27, _⟩ := he0_pos he0p
      exact arith_d7_simple_e0_pos (fun h => hnot7 (Or.inr h)) hA_sum hsl_lo hsl_hi heA hs0A hs1A hs2A
        (eq_rhs hrem rfl) hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1 hs0B1 hB1_ind hB0_s0
        he0p he0_le hb2 hs06 hs16 hs27 hx_lo hx_a0 (le_rhs hx_degA0 rfl) (le_rhs hx_degA rfl) hxy
        hy_le hz_le (le_rhs hz_deg rfl) hw_le hw_deg hyzw_deg heB' (le_rhs hdeg_tot rfl)
  · have heB' := le_rhs heB (by simp [exC5] : exC5 (16 - 8) = 16)
    by_cases he0 : e0 = 0
    · obtain ⟨h0a, h0b, h0c⟩ := he0_zero he0; subst he0
      simpa using arith_d8_simple_e0_zero (fun ⟨h1, h2⟩ => hnot_tight (Or.inl ⟨rfl, h1, h2⟩))
        hA_sum hsl_lo hsl_hi heA hs0A hs1A hs2A
        (eq_rhs hrem rfl) hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1 hs0B1 hB1_ind h0a h0b h0c
        hx_lo hx_a0 (le_rhs hx_degA0 rfl) (le_rhs hx_degA rfl) hxy hy_le hz_le (le_rhs hz_deg rfl)
        hw_le hw_deg (le_of_add_zero_mul hyzw_deg) (le_of_add_zero_mid heB')
        (by simpa using (le_rhs hdeg_tot rfl : _ ≤ 136))
    · have he0p : 1 ≤ e0 := Nat.pos_of_ne_zero he0
      obtain ⟨hb2, hs06, hs16, hs27, _⟩ := he0_pos he0p
      exact arith_d8_simple_e0_pos hA_sum hsl_lo hsl_hi heA hs0A hs1A hs2A
        (eq_rhs hrem rfl) hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1 hs0B1 hB1_ind hB0_s0
        he0p he0_le hb2 hs06 hs16 hs27 hx_lo hx_a0 (le_rhs hx_degA0 rfl) (le_rhs hx_degA rfl) hxy
        hy_le hz_le (le_rhs hz_deg rfl) hw_le hw_deg hyzw_deg heB' (le_rhs hdeg_tot rfl)

/-- Tight pair `(d = 8, a0 = 5, b0 = 1)`: forces `k2 = 0, t3 = 1, sl = 0, sc = 0, b1 = 2, eB1 = 1, 1 ≤ w`,
and contradicts `w = 0 ∨ x + y ≤ 5 * b2s`! -/
private lemma arith_tight_8_5_1 {d a0 b0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 s2_B1 e0 x y z w : ℕ}
    (hd8 : d = 8) (ha5 : a0 = 5) (hb1 : b0 = 1)
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = d)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hs0_le : s0_A + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7) (hs2_le : s2_A ≤ 8)
    (hrem : b2s + b2p + b1 + b0 = 16 - d) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl)
    (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hs2B1 : s2_B1 = s0_B1 + min 2 (b1_k2 + b1_t3))
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7) (hB1_s2 : 1 + b2s + b2p + s2_B1 ≤ 8)
    (he0 : e0 = 0)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * (d - 1))
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ d * (d - 1))
    (hxy : x + y ≤ b2s * d)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hw_le : w + 2 * b0 * b1_t3 ≤ b0 * b1)
    (hw_deg : w + b1 + 2 * eB1 ≤ b1 * d)
    (hyzw_deg : y + z + w + 2 * e0 ≤ b0 * d) (heB : y + z + w + e0 + eB1 ≤ exC5 (16 - d))
    (hspecial : (k2 = 0 ∧ t3 = 1 ∧ sl = 0 ∧ sc = 0 ∧ b1 = 2 ∧ eB1 = 1) → (w = 0 ∨ x + y ≤ 5 * b2s)) :
    d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  clear hs1A hs2A hs2_le
  apply le_45_of_not_ge_46; intro h46
  subst hd8 ha5 hb1 he0
  have hs0_le' : s0_A + 1 ≤ 7 := b0_s0_le hs0_le (by simp)
  have hrem' : b2s + b2p + b1 + 1 = 8 := eq_rhs hrem rfl
  rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · rcases min2_cases (b1_k2 + b1_t3) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at hs2B1; exact fc (2+4*b1_0+6*b1_k2+3*b2p) (f4 (f4 heA.le (fm 4 hrem'.symm.le) (fm 6 hB1_sum.symm.le) (fm 3 hb1sl_lo)) (f4 heB1.le (fm 10 hs0B1.symm.le) (fm 10 hB1_ind) hx_a0) (f4 hy_le hz_le hw_le h46) (fm 9 h1.le)) (by ring)
    · rw [h2] at hs2B1
      have hb1_2 : b1 = 2 := nat_eq_of_lt_gt
        (fun h => by exact fc (2+b1_0+3*b2p) (f3 (f4 heA.le (fm 5 hrem'.le) heB1.le hs0B1.symm.le) (f4 hB1_ind hx_a0 hy_le hz_le) (f3 hw_le h46 (fm 3 h))) (by ring))
        (fun h => by exact fc (1+4*b1_0+2*b1_k2+3*b1_sl) (fa (f4 (fm 6 hrem'.symm.le) (fm 2 hB1_sum.symm.le) hb1sl_lo (fm 6 hs0B1.symm.le)) (fa (fm 6 hB1_ind) (fm 4 h))) (by ring))
      have he1 : eB1 = 1 := nat_eq_of_lt_gt
        (fun h => by exact fc (32*b1_0+30*b1_k2+9*b2p) (f3 (f4 (fm 3 heA.le) (fm 18 hrem'.le) (fm 32 hB1_sum.le) (fm 2 hb1sl_hi)) (f4 (fm 34 heB1.le) (fm 3 hx_a0) (fm 3 hy_le) (fm 3 hz_le)) (f4 (fm 3 hw_le) (fm 3 h46) (fm 20 hb1_2.le) (fm 31 h))) (by ring))
        (fun h => by exact fc (1+b1_sl+2*b1_t3) (fa (f4 (fm 2 hrem'.symm.le) (fm 2 hB1_sum.symm.le) hb1sl_lo (fm 2 heB1.symm.le)) (f3 (fm 2 hs0B1.symm.le) (fm 2 hB1_ind) (fm 2 h))) (by ring))
      rcases hspecial ⟨rfl, rfl, rfl, rfl, hb1_2, he1⟩ with hw0 | hxy5
      · exact fc (1+3*b2p) (f3 (f4 heA.le (fm 6 hrem'.le) hx_a0 hy_le) (f4 hz_le h46 (fm 5 hb1_2.symm.le) he1.le) hw0.le) (by ring)
      · exact fc (4+2*b1_t3+2*b2p) (fa (f4 heA.le (fm 5 hrem'.le) hz_le hw_le) (f4 h46 (fm 3 hb1_2.symm.le) he1.le hxy5)) (by ring)
    · rw [h2] at hs2B1; exact fc (2+4*b1_0+3*b1_sl+3*b2p) (f3 (f4 heA.le (fm 2 hrem'.le) heB1.le (fm 4 hs0B1.symm.le)) (f4 (fm 4 hB1_ind) hx_a0 hy_le hz_le) (f3 hw_le h46 (fm 3 h1))) (by ring)
  · exact fc 0 (fa hs0A.symm.le hs0_le') (by ring)

/-- Tight 12 pairs (`d ∈ {6, 7}`) when `e0 = 0`. -/
private lemma arith_tight_e0_zero {d a0 b0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 s2_B1 e0 x y z w : ℕ}
    (htight : (d = 7 ∧ a0 = 5 ∧ b0 = 1) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 2) ∨
      (d = 7 ∧ a0 = 3 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 4) ∨
      (d = 6 ∧ a0 = 3 ∧ b0 = 4) ∨ (d = 6 ∧ a0 = 3 ∧ b0 = 5) ∨
      (d = 6 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 4 ∧ b0 = 4) ∨
      (d = 6 ∧ a0 = 6 ∧ b0 = 2) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 4))
    (he0 : e0 = 0)
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = d)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hrem : b2s + b2p + b1 + b0 = 16 - d) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl)
    (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hs2B1 : s2_B1 = s0_B1 + min 2 (b1_k2 + b1_t3))
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7) (hB1_s2 : 1 + b2s + b2p + s2_B1 ≤ 8)
    (h0a : s0_A + b0 ≤ 7) (h0b : s1_A + b0 ≤ 8) (h0c : s2_A + b0 ≤ 8)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * (d - 1))
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ d * (d - 1))
    (hxy : x + y ≤ b2s * d)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hz_deg : z ≤ b2p * (d - 2))
    (hw_W1 : w + 2 * b0 * b1_t3 ≤ b0 * b1) (hw_deg : w + b1 + 2 * eB1 ≤ b1 * d)
    (hw_b0_2 : (b0 = 2 ∧ b2s < y) → w ≤ 2 * s0_B1)
    (hyzw_deg : y + z + w + 2 * e0 ≤ b0 * d) (heB : y + z + w + e0 + eB1 ≤ exC5 (16 - d))
    (hdeg_tot : 2 * (d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w) ≤ 17 * d) :
    d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  apply le_45_of_not_ge_46; intro h46
  subst he0
  rcases htight with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hrem' : b2s + b2p + b1 + 1 = 9 := eq_rhs hrem rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
    exact fc (3+16*b1_0+6*b1_k2+9*b1_sl+12*b2p) (f3 (f4 (fm 4 heA.le) (fm 2 hrem'.le) (fm 6 hB1_sum.symm.le) (fm 3 hb1sl_lo)) (f4 (fm 4 heB1.le) (fm 22 hs0B1.symm.le) (fm 22 hB1_ind) (fm 4 hx_a0)) (f4 (fm 4 h46) (fm 4 hy_le) (fm 4 hz_le) (fm 4 hw_W1))) (by ring)
  · have hrem' : b2s + b2p + b1 + 2 = 9 := eq_rhs hrem rfl
    rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rcases min2_cases (b1_k2 + b1_t3) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2] at hs2B1; exact fc (3*b1_0+6*b1_k2+2*b2p) (f3 (f4 heA.le (fm 3 hrem'.symm.le) (fm 4 hB1_sum.symm.le) (fm 2 hb1sl_lo)) (f4 heB1.le (fm 7 hs0B1.symm.le) (fm 7 hB1_ind) hx_a0) (f3 hyzw_deg h46 (fm 8 h1.le))) (by ring)
      · rw [h2] at hs2B1
        by_cases hyb : b2s < y
        · have hwb := hw_b0_2 ⟨rfl, hyb⟩; exact fc (3*b1_0+2*b1_sc+2*b1_sl+2*b2p) (f3 (f4 heA.le (fm 3 hrem'.le) (fm 2 hB1_sum.le) heB1.le) (f4 hs0B1.symm.le (fm 3 hB1_ind) hx_a0 h46) (f4 hy_le hz_le (fm 4 h1.symm.le) hwb)) (by ring)
        · have hyb' : y ≤ b2s := Nat.le_of_not_lt hyb; exact fc (7+4*b1_0+b1_sl+2*b1_t3+2*b2p) (f3 (f4 (fm 2 heA.le) (fm 4 hrem'.le) (fm 2 hB1_sum.symm.le) hb1sl_lo) (f4 (fm 2 heB1.le) (fm 6 hs0B1.symm.le) (fm 6 hB1_ind) (fm 2 hx_a0)) (f4 (fm 2 h46) (fm 2 hz_le) (fm 2 hw_W1) (fm 2 hyb'))) (by ring)
      · rw [h2] at hs2B1; exact fc (3+3*b1_0+3*b1_sc+2*b1_sl+5*b1_t3+2*b2p) (f3 (f4 heA.le (fm 6 hrem'.le) (fm 3 hB1_sum.le) heB1.le) (f4 hx_a0 h46 hy_le hz_le) (fa hw_W1 (fm 5 h1))) (by ring)
    · exact fc 0 (fa hs0A.symm.le h0a) (by ring)
  · rcases a_profile_4 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact fc 0 (fa hs0A.symm.le h0a) (by ring)
    · exact fc 1 (fa hs0A.symm.le h0a) (by ring)
  · rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact fc 0 (fa hs0A.symm.le h0a) (by ring)
    · exact fc 1 (fa hs0A.symm.le h0a) (by ring)
  · rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact fc 1 (fa hs0A.symm.le h0a) (by ring)
    · exact fc 2 (fa hs0A.symm.le h0a) (by ring)
  · rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact fc 0 (fa hs0A.symm.le h0a) (by ring)
    · exact fc 1 (fa hs0A.symm.le h0a) (by ring)
  · rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact fc 1 (fa hs0A.symm.le h0a) (by ring)
    · exact fc 2 (fa hs0A.symm.le h0a) (by ring)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
    exact fc 0 (fa hs0A.symm.le h0a) (by ring)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
    exact fc 1 (fa hs0A.symm.le h0a) (by ring)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
    exact fc 0 (fa hs0A.symm.le h0a) (by ring)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
    exact fc 1 (fa hs0A.symm.le h0a) (by ring)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
    exact fc 2 (fa hs0A.symm.le h0a) (by ring)

/-- Tight 11 pairs (`d ∈ {6, 7}, b0 ≥ 2`), Case A1' (`U` independent in `B_0`). -/
private lemma arith_tight_A1 {d a0 b0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 s2_B1 e0 x y z w u_cnt eU : ℕ}
    (htight : (d = 7 ∧ a0 = 4 ∧ b0 = 2) ∨
      (d = 7 ∧ a0 = 3 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 4) ∨
      (d = 6 ∧ a0 = 3 ∧ b0 = 4) ∨ (d = 6 ∧ a0 = 3 ∧ b0 = 5) ∨
      (d = 6 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 4 ∧ b0 = 4) ∨
      (d = 6 ∧ a0 = 6 ∧ b0 = 2) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 4))
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = d)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hrem : b2s + b2p + b1 + b0 = 16 - d) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl)
    (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hs2B1 : s2_B1 = s0_B1 + min 2 (b1_k2 + b1_t3))
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7) (hB1_s2 : 1 + b2s + b2p + s2_B1 ≤ 8)
    (hB0_s0 : s0_A + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7)
    (he0_pos1 : 1 ≤ e0) (he0_le : e0 ≤ exC5 b0)
    (he0_pos : 1 ≤ e0 → 2 ≤ b0 ∧ s0_A ≤ 6 ∧ s1_A ≤ 6 ∧ s2_A ≤ 7 ∧
      (s0_A = 6 → b0 ≤ 4 ∧ (3 ≤ b0 → b0 * (b0 - 1) / 2 ≤ e0)) ∧
      (s1_A = 6 → b0 = 3 → 2 ≤ e0) ∧ (s1_A = 6 → b0 = 4 → 4 ≤ e0) ∧
      (s1_A + b0 = 9 → 2 ≤ e0) ∧ (s0_A + b0 = 9 → 3 ≤ e0))
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * (d - 1))
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ d * (d - 1))
    (hxy : x + y ≤ b2s * d)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hz_deg : z ≤ b2p * (d - 2))
    (hw_W1 : w + 2 * b0 * b1_t3 ≤ b0 * b1) (hw_deg : w + b1 + 2 * eB1 ≤ b1 * d)
    (hzw_k4 : (b0 = 4 ∧ e0 = 6) → z ≤ b2p ∧ w ≤ b1)
    (hw_k3 : (b0 = 3 ∧ e0 = 3) → w ≤ 3 * b1_0 + 3 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc)
    (hw_b0_2 : (b0 = 2 ∧ b2s < y) → w ≤ 2 * s0_B1)
    (hyzw_deg : y + z + w + 2 * e0 ≤ b0 * d)
    (heB : y + z + w + e0 + eB1 ≤ exC5 (16 - d))
    (hdeg_tot : 2 * (d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w) ≤ 17 * d)
    (hu_lt : u_cnt < b0)
    (he0_u : e0 ≤ u_cnt * (b0 - u_cnt) + (b0 - u_cnt) * (b0 - u_cnt - 1) / 2)
    (hnot60 : ¬ (b2s = 6 ∧ b2p = 0))
    (heU_lo : e0 ≤ eU + (b0 - u_cnt) * (b0 - u_cnt - 1) / 2)
    (hy_u : y ≤ u_cnt * b2s) (hyU : y + eU ≤ u_cnt * d)
    (hyzwU : y + z + w + eU ≤ u_cnt * d + (b0 - u_cnt) * (b2p + b1))
    (hP3 : (b0 = 3 ∧ e0 = 2 ∧ u_cnt = 2) → (y ≤ b2s ∨ w ≤ 2 * b1)) :
    d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  clear hw_b0_2 hs2B1 hB1_s2
  apply le_45_of_not_ge_46; intro h46
  obtain ⟨_, hs06, hs16, hs27, h6a, h6b, h6c, _, _⟩ := he0_pos he0_pos1
  clear he0_pos
  have hnot60' := not_six_zero hb2_le hnot60
  rcases htight with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have he0' : e0 ≤ 1 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 2 = 9 := eq_rhs hrem rfl
    rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · interval_cases u_cnt
      · exact fc (1+2*b2p) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy_u)) (by ring)
      · exact fc (5+4*b1_0+b1_sl+2*b1_t3+2*b2p) (f4 (f4 (fm 2 heA.le) (fm 4 hrem'.le) (fm 2 hB1_sum.symm.le) hb1sl_lo) (f4 (fm 2 heB1.le) (fm 6 hs0B1.symm.le) (fm 6 hB1_ind) (fm 2 hx_a0)) (f4 (fm 2 h46) (fm 2 hz_le) (fm 2 hw_W1) (fm 2 he0')) (fm 2 hy_u)) (by ring)
    · rcases hnot60' with h60 | h60
      · exact fc (1+64*b1_0+60*b1_k2) (f4 (f4 (fm 68 heA.le) (fm 138 hrem'.le) (fm 4 hb2p_k2) (fm 64 hB1_sum.le)) (f4 (fm 4 hb1sl_hi) (fm 68 heB1.le) (fm 68 hx_a0) (fm 65 hyzw_deg)) (f4 (fm 68 h46) (fm 3 hy_le) (fm 3 hz_le) (fm 3 hw_W1)) (fa (fm 62 he0_pos1) (fm 140 h60))) (by ring)
      · exact fc 0 (fa hb2p_k2 h60) (by ring)
  · have hrem' : b2s + b2p + b1 + 3 = 9 := eq_rhs hrem rfl
    rcases a_profile_4 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
      have hs1_6 : s1_A = 6 := by rw [hs1A', hs0A]
      have he0_ge : 2 ≤ e0 := h6b hs1_6 rfl
      rcases hnot60' with h60 | h60
      · exact fc (b1_0+b1_k2+b1_sc) (f3 (f4 heA.le (fm 2 hrem'.le) hB1_sum.le heB1.le) (f4 hx_a0 hyzw_deg h46 he0_ge) h60) (by ring)
      · exact fc (b1+b1_0+b1_k2+b1_sc) (f3 (f4 heA.le (fm 3 hrem'.le) hB1_sum.le heB1.le) (f4 hx_a0 hyzw_deg h46 he0_ge) h60) (by ring)
    · have hs0_6 : s0_A = 6 := hs0A
      have he0_ge : 3 ≤ e0 := (h6a hs0_6).2 (by decide)
      rcases hnot60' with h60 | h60
      · exact fc (b1_0+b1_k2+b1_sc) (f3 (f4 heA.le (fm 2 hrem'.le) hB1_sum.le heB1.le) (f4 hx_a0 hyzw_deg h46 he0_ge) h60) (by ring)
      · exact fc 0 (fa hb2p_k2 h60) (by ring)
  · have he0' : e0 ≤ 3 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 3 = 9 := eq_rhs hrem rfl
    rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
      have hs1_6 : s1_A = 6 := by rw [hs1A', hs0A]
      have he0_ge : 2 ≤ e0 := h6b hs1_6 rfl
      interval_cases u_cnt
      · exact fc (2+b2p) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy_u)) (by ring)
      · exact fc (2+b1_0+b1_k2+b1_sc+6*b1_t3) (f3 (f4 heA.le (fm 5 hrem'.le) hB1_sum.le heB1.le) (f4 hx_a0 h46 hz_le hw_W1) (fa he0' hy_u)) (by ring)
      · have he0_u' : e0 ≤ 2 := le_rhs he0_u rfl
        have he0_2 : e0 = 2 := nat_eq_of_le_le he0_ge he0_u'
        rcases hP3 ⟨rfl, he0_2, rfl⟩ with hP | hP
        · rcases hnot60' with h60 | h60
          · exact fc (68+16*b1_0+15*b1_k2+99*b1_t3) (f4 (f4 (fm 17 heA.le) (fm 84 hrem'.le) hb2p_k2 (fm 16 hB1_sum.le)) (f4 hb1sl_hi (fm 17 heB1.le) (fm 17 hx_a0) (fm 17 h46)) (f4 (fm 17 hz_le) (fm 17 hw_W1) (fm 17 he0_u') (fm 17 hP)) h60) (by ring)
          · exact fc 0 (fa hb2p_k2 h60) (by ring)
        · rcases hnot60' with h60 | h60
          · exact fc (32*b1_0+30*b1_k2) (f4 (f4 (fm 34 heA.le) (fm 135 hrem'.le) (fm 35 hb2p_k2) (fm 32 hB1_sum.le)) (f4 (fm 2 hb1sl_hi) (fm 34 heB1.le) (fm 34 hx_a0) (fm 34 h46)) (f4 (fm 34 hz_le) hw_W1 (fm 34 he0_u') (fm 34 hy_u)) (fa (fm 33 hP) (fm 69 h60))) (by ring)
          · exact fc 0 (fa hb2p_k2 h60) (by ring)
    · have hs0_6 : s0_A = 6 := hs0A
      have he0_ge : 3 ≤ e0 := (h6a hs0_6).2 (by decide)
      interval_cases u_cnt
      · exact fc (4+b2p) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy_u)) (by ring)
      · exact fc (1+4*b2p+eB1) (f3 (f4 (fm 5 heA.le) (fm 23 hrem'.le) (fm 5 hx_a0) (fm 3 hw_deg)) (f4 (fm 2 hyzw_deg) (fm 5 h46) (fm 3 hz_le) he0') (fm 3 hy_u)) (by ring)
      · have he0_u' : e0 ≤ 2 := le_rhs he0_u rfl
        exact fc 0 (fa he0_ge he0_u') (by ring)
  · have he0' : e0 ≤ 6 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 4 = 9 := eq_rhs hrem rfl
    rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
      have hs1_6 : s1_A = 6 := by rw [hs1A', hs0A]
      have he0_ge : 4 ≤ e0 := h6c hs1_6 rfl
      interval_cases u_cnt
      · exact fc 3 (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy_u)) (by ring)
      · exact fc (2+b2p+eB1) (f3 (f4 (fm 5 heA.le) (fm 23 hrem'.le) (fm 5 hx_a0) (fm 3 hw_deg)) (f4 (fm 2 hyzw_deg) (fm 5 h46) (fm 3 hz_le) he0') (fm 3 hy_u)) (by ring)
      · have he0_u' : e0 ≤ 5 := le_rhs he0_u rfl
        exact fc (1+8*b1_t3) (f3 (f4 (fm 2 heA.le) (fm 12 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 (fm 2 h46) (fm 2 hz_le) hw_W1 (fm 2 he0_u')) (fm 2 hy_u)) (by ring)
      · have he0_u' : e0 ≤ 3 := le_rhs he0_u rfl
        exact fc 0 (fa he0_ge he0_u') (by ring)
    · have hs0_6 : s0_A = 6 := hs0A
      have he0_ge : 6 ≤ e0 := (h6a hs0_6).2 (by decide)
      interval_cases u_cnt
      · exact fc 5 (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy_u)) (by ring)
      · exact fc (7+b2p+eB1) (f3 (f4 (fm 5 heA.le) (fm 23 hrem'.le) (fm 5 hx_a0) (fm 3 hw_deg)) (f4 (fm 2 hyzw_deg) (fm 5 h46) (fm 3 hz_le) he0') (fm 3 hy_u)) (by ring)
      · have he0_u' : e0 ≤ 5 := le_rhs he0_u rfl
        exact fc 0 (fa he0_ge he0_u') (by ring)
      · have he0_u' : e0 ≤ 3 := le_rhs he0_u rfl
        exact fc 2 (fa he0_ge he0_u') (by ring)
  · have hrem' : b2s + b2p + b1 + 4 = 10 := eq_rhs hrem rfl
    rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · interval_cases u_cnt
      · exact fc (7+b2s) (f3 (f4 (fm 2 heA.le) (fm 7 hrem'.le) hb2p_k2 (fm 2 hx_a0)) (f4 hw_deg hyzw_deg (fm 2 h46) hz_le) hy_u) (by ring)
      · exact fc 7 (f3 (f4 (fm 2 heA.le) (fm 7 hrem'.le) hb2p_k2 (fm 2 hx_a0)) (f4 hw_deg hyzw_deg (fm 2 h46) hz_le) hy_u) (by ring)
      · have he0_u' : e0 ≤ 5 := le_rhs he0_u rfl
        exact fc (3+eB1) (f3 (f4 (fm 3 heA.le) (fm 13 hrem'.le) hb2p_k2 (fm 3 hx_a0)) (f4 (fm 2 hw_deg) hyzw_deg (fm 3 h46) (fm 2 hz_le)) (fa he0_u' (fm 2 hy_u))) (by ring)
      · have heU_lo' : e0 ≤ eU + 0 := le_rhs heU_lo rfl
        have hyzwU' : y + z + w + eU ≤ 18 + 1 * (b2p + b1) := le_rhs hyzwU rfl
        exact fc (b1_0+b1_k2+b1_sc) (fa (f4 heA.le (fm 3 hrem'.le) hB1_sum.le heB1.le) (f4 hx_a0 h46 heU_lo' hyzwU')) (by ring)
    · interval_cases u_cnt
      · exact fc (9+b2s) (f3 (f4 (fm 2 heA.le) (fm 7 hrem'.le) hb2p_k2 (fm 2 hx_a0)) (f4 hw_deg hyzw_deg (fm 2 h46) hz_le) hy_u) (by ring)
      · exact fc 9 (f3 (f4 (fm 2 heA.le) (fm 7 hrem'.le) hb2p_k2 (fm 2 hx_a0)) (f4 hw_deg hyzw_deg (fm 2 h46) hz_le) hy_u) (by ring)
      · exact fc (3+b1) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy_u)) (by ring)
      · have he0_u' : e0 ≤ 3 := le_rhs he0_u rfl
        have heU_lo' : e0 ≤ eU + 0 := le_rhs heU_lo rfl
        have hyzwU' : y + z + w + eU ≤ 18 + 1 * (b2p + b1) := le_rhs hyzwU rfl
        exact fc (6+w) (f3 (f4 (fm 8 heA.le) (fm 33 hrem'.le) (fm 5 hx_a0) (fm 3 hxy)) (f4 (fm 4 hw_deg) (fm 8 h46) (fm 3 hz_le) (fm 3 he0_u')) (fa (fm 5 heU_lo') (fm 5 hyzwU'))) (by ring)
  · have he0' : e0 ≤ 7 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 5 = 10 := eq_rhs hrem rfl
    rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · interval_cases u_cnt
      · exact fc (8+b2s) (f3 (f4 (fm 2 heA.le) (fm 7 hrem'.le) (fm 2 hb2p_k2) (fm 2 hx_a0)) (f4 hw_deg hyzw_deg (fm 2 h46) hz_le) hy_u) (by ring)
      · exact fc 8 (f3 (f4 (fm 2 heA.le) (fm 7 hrem'.le) (fm 2 hb2p_k2) (fm 2 hx_a0)) (f4 hw_deg hyzw_deg (fm 2 h46) hz_le) hy_u) (by ring)
      · exact fc (8+eB1) (f3 (f4 (fm 3 heA.le) (fm 13 hrem'.le) (fm 3 hb2p_k2) (fm 3 hx_a0)) (f4 (fm 2 hw_deg) hyzw_deg (fm 3 h46) (fm 2 hz_le)) (fa he0' (fm 2 hy_u))) (by ring)
      · have heU_lo' : e0 ≤ eU + 1 := le_rhs heU_lo rfl
        have hyU' : y + eU ≤ 18 := le_rhs hyU rfl
        exact fc (2+2*eB1) (f3 (f4 (fm 8 heA.le) (fm 33 hrem'.le) (fm 8 hb2p_k2) (fm 5 hx_a0)) (f4 (fm 3 hxy) (fm 5 hw_deg) (fm 3 hyzw_deg) (fm 8 h46)) (f3 (fm 5 hz_le) (fm 2 heU_lo') (fm 2 hyU'))) (by ring)
      · have he0_u' : e0 ≤ 4 := le_rhs he0_u rfl
        exact fc (2+eB1) (fa (f4 heA.le (fm 6 hrem'.le) hb2p_k2 hxy) (f4 hw_deg h46 hz_le he0_u')) (by ring)
    · exact fc eB1 (fa (f4 heA.le (fm 6 hrem'.le) hb2p_k2 hxy) (f4 hw_deg h46 hz_le he0')) (by ring)
  · have hrem' : b2s + b2p + b1 + 3 = 10 := eq_rhs hrem rfl
    have hx_degA0' : x ≤ 20 := le_rhs hx_degA0 rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
    interval_cases u_cnt
    · exact fc (3+b1+b2p) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy_u)) (by ring)
    · exact fc (2+4*b1_0+b1_sl+2*b2p) (f4 (f4 (fm 2 heA.le) (fm 3 hrem'.le) (fm 2 hB1_sum.symm.le) hb1sl_lo) (f4 (fm 2 heB1.le) (fm 6 hs0B1.symm.le) (fm 6 hB1_ind) (fm 2 hx_a0)) (f4 hyzw_deg (fm 2 h46) hz_le hw_W1) hy_u) (by ring)
    · have he0_u' : e0 ≤ 2 := le_rhs he0_u rfl
      have heU_lo' : e0 ≤ eU + 0 := le_rhs heU_lo rfl
      have hyzwU' : y + z + w + eU ≤ 12 + 1 * (b2p + b1) := le_rhs hyzwU rfl
      exact fc (7+12*b1_0) (f4 (f4 (fm 12 heA.le) (fm 32 hrem'.le) (fm 12 heB1.le) (fm 12 hs0B1.symm.le)) (f4 (fm 12 hB1_ind) (fm 5 hx_a0) (fm 3 hx_degA0') (fm 4 hxy)) (f4 (fm 12 h46) (fm 4 hz_le) (fm 4 hw_W1) (fm 4 he0_u')) (fa (fm 8 heU_lo') (fm 8 hyzwU'))) (by ring)
  · have he0' : e0 ≤ 6 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 4 = 10 := eq_rhs hrem rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
    have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
    have hs1_6 : s1_A = 6 := by rw [hs1A', hs0A]
    have he0_ge : 4 ≤ e0 := h6c hs1_6 rfl
    interval_cases u_cnt
    · exact fc (5+b1) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy_u)) (by ring)
    · exact fc (2+b1+eB1) (f3 (f4 (fm 3 heA.le) (fm 14 hrem'.le) (fm 3 hx_a0) (fm 2 hw_deg)) (f4 hyzw_deg (fm 3 h46) (fm 2 hz_le) he0') (fm 2 hy_u)) (by ring)
    · have heU_lo' : e0 ≤ eU + 1 := le_rhs heU_lo rfl
      have hyzwU' : y + z + w + eU ≤ 12 + 2 * (b2p + b1) := le_rhs hyzwU rfl
      exact fc (1+b1_0+b1_k2+b1_sc) (fa (f4 heA.le (fm 4 hrem'.le) hB1_sum.le heB1.le) (f4 hx_a0 h46 heU_lo' hyzwU')) (by ring)
    · have he0_u' : e0 ≤ 3 := le_rhs he0_u rfl
      exact fc 0 (fa he0_ge he0_u') (by ring)
  · have he0' : e0 ≤ 1 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 2 = 10 := eq_rhs hrem rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
    exact fc (3*b1_0+b1_sl+2*b2p) (f3 (f4 heA.le hrem'.le (fm 2 hB1_sum.symm.le) hb1sl_lo) (f4 heB1.le (fm 5 hs0B1.symm.le) (fm 5 hB1_ind) hxy) (f4 h46 hz_le hw_W1 he0')) (by ring)
  · have he0' : e0 ≤ 3 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 3 = 10 := eq_rhs hrem rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
    have hs0_6 : s0_A = 6 := hs0A
    have he0_ge : 3 ≤ e0 := (h6a hs0_6).2 (by decide)
    have he0_3 : e0 = 3 := nat_eq_of_le_le he0_ge he0'
    have hwk := hw_k3 ⟨rfl, he0_3⟩
    rcases hnot60' with h60 | h60
    · exact fc (b1_k2+b1_sc+2*b1_sl) (f4 (f4 (fm 2 heA.le) (fm 5 hrem'.le) (fm 2 hb2p_k2) (fm 3 hB1_sum.le)) (f4 (fm 2 heB1.le) (fm 3 hs0B1.symm.le) (fm 3 hB1_ind) (fm 2 hxy)) (f4 (fm 2 h46) (fm 2 hz_le) (fm 2 he0') (fm 2 hwk)) (fm 4 h60)) (by ring)
    · exact fc 0 (fa hb2p_k2 h60) (by ring)
  · have he0' : e0 ≤ 6 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 4 = 10 := eq_rhs hrem rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
    have hs0_6 : s0_A = 6 := hs0A
    have he0_ge : 6 ≤ e0 := (h6a hs0_6).2 (by decide)
    have he0_6 : e0 = 6 := nat_eq_of_le_le he0_ge he0'
    have hw4 := (hzw_k4 ⟨rfl, he0_6⟩).2
    rcases hnot60' with h60 | h60
    · exact fc (b1_0+b1_k2+b1_sc) (f3 (f4 heA.le (fm 3 hrem'.le) (fm 3 hb2p_k2) hB1_sum.le) (f4 heB1.le hxy h46 hz_le) (f3 he0' hw4 (fm 3 h60))) (by ring)
    · exact fc 0 (fa hb2p_k2 h60) (by ring)

private lemma u1_le_of_sum {u1 u2 b0 m : ℕ} (h : u1 + u2 ≤ b0) (hm : m + u2 = b0) : u1 ≤ m := by omega
private lemma e0_u_le_max {e0 b0 u1 u2 c : ℕ}
    (h : e0 ≤ (b0 - u2) * (b0 - u2 - 1) / 2 + u2 * (b0 - u1 - u2))
    (hu1 : 2 ≤ u1) (hc : (b0 - u2) * (b0 - u2 - 1) / 2 + u2 * (b0 - 2 - u2) = c) : e0 ≤ c := by
  have hle : b0 - u1 - u2 ≤ b0 - 2 - u2 := by omega
  have hm := Nat.mul_le_mul_left u2 hle
  omega

/-- Tight 11 pairs (`d ∈ {6, 7}, b0 ≥ 2`), Case A2' (no bad edge in `B_0`, not `K_4`). -/
private lemma arith_tight_A2 {d a0 b0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 s2_B1 e0 x y z w u1 u2 : ℕ}
    (htight : (d = 7 ∧ a0 = 4 ∧ b0 = 2) ∨
      (d = 7 ∧ a0 = 3 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 4) ∨
      (d = 6 ∧ a0 = 3 ∧ b0 = 4) ∨ (d = 6 ∧ a0 = 3 ∧ b0 = 5) ∨
      (d = 6 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 4 ∧ b0 = 4) ∨
      (d = 6 ∧ a0 = 6 ∧ b0 = 2) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 4))
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = d)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hrem : b2s + b2p + b1 + b0 = 16 - d) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl)
    (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hs2B1 : s2_B1 = s0_B1 + min 2 (b1_k2 + b1_t3))
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7) (hB1_s2 : 1 + b2s + b2p + s2_B1 ≤ 8)
    (hB0_s0 : s0_A + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7)
    (he0_pos1 : 1 ≤ e0) (he0_le : e0 ≤ exC5 b0)
    (he0_pos : 1 ≤ e0 → 2 ≤ b0 ∧ s0_A ≤ 6 ∧ s1_A ≤ 6 ∧ s2_A ≤ 7 ∧
      (s0_A = 6 → b0 ≤ 4 ∧ (3 ≤ b0 → b0 * (b0 - 1) / 2 ≤ e0)) ∧
      (s1_A = 6 → b0 = 3 → 2 ≤ e0) ∧ (s1_A = 6 → b0 = 4 → 4 ≤ e0) ∧
      (s1_A + b0 = 9 → 2 ≤ e0) ∧ (s0_A + b0 = 9 → 3 ≤ e0))
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * (d - 1))
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ d * (d - 1))
    (hxy : x + y ≤ b2s * d)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hz_deg : z ≤ b2p * (d - 2))
    (hw_W1 : w + 2 * b0 * b1_t3 ≤ b0 * b1) (hw_deg : w + b1 + 2 * eB1 ≤ b1 * d)
    (hw_k3 : (b0 = 3 ∧ e0 = 3) → w ≤ 3 * b1_0 + 3 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc)
    (hw_b0_2 : (b0 = 2 ∧ b2s < y) → w ≤ 2 * s0_B1)
    (hyzw_deg : y + z + w + 2 * e0 ≤ b0 * d)
    (heB : y + z + w + e0 + eB1 ≤ exC5 (16 - d))
    (hdeg_tot : 2 * (d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w) ≤ 17 * d)
    (hnotk4 : ¬ (b0 = 4 ∧ e0 = 6)) (hb2s_pos : 1 ≤ b2s)
    (hu1_lo : 2 ≤ u1) (hu12_le : u1 + u2 ≤ b0)
    (he0_u : e0 ≤ (b0 - u2) * (b0 - u2 - 1) / 2 + u2 * (b0 - u1 - u2))
    (hu2_min : 6 ≤ s1_A → b0 = 4 → u2 = 0)
    (hq_not60 : 1 ≤ b0 - u1 - u2 → ¬ (b2s = 6 ∧ b2p = 0))
    (hy_u : y ≤ u1 + u2 * b2s) :
    d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  clear hw_b0_2 hq_not60 hs2B1 hB1_s2
  apply le_45_of_not_ge_46; intro h46
  obtain ⟨_, hs06, hs16, hs27, h6a, _, h6c, _, _⟩ := he0_pos he0_pos1
  clear he0_pos
  have h_nk4 : b0 = 4 → e0 ≤ 5 := fun hb4 => by
    have h6 : e0 ≤ 6 := by rw [hb4] at he0_le; exact le_rhs he0_le (by simp [exC5])
    exact nat_le_five_of_le_six_ne h6 fun h => hnotk4 ⟨hb4, h⟩
  rcases htight with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have he0' : e0 ≤ 1 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 2 = 9 := eq_rhs hrem rfl
    rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hu2_hi : u2 ≤ 0 := u2_le_of_sum hu1_lo hu12_le rfl
      have hu2_0 : u2 = 0 := Nat.eq_zero_of_le_zero hu2_hi; subst hu2_0
      have hu1_hi : u1 ≤ 2 := le_of_add_le_l hu12_le
      have hy_b0 : y ≤ 2 := le_of_le_add_zero_mul hy_u hu1_hi
      exact fc (5+b1_0+2*b1_t3) (f3 (f4 heA.le (fm 3 hrem'.le) heB1.le hs0B1.symm.le) (f4 hB1_ind hx_a0 h46 hz_le) (f3 hw_W1 he0' hy_b0)) (by ring)
    · have hu2_hi : u2 ≤ 0 := u2_le_of_sum hu1_lo hu12_le rfl
      have hu2_0 : u2 = 0 := Nat.eq_zero_of_le_zero hu2_hi; subst hu2_0
      have hu1_hi : u1 ≤ 2 := le_of_add_le_l hu12_le
      have hy_b0 : y ≤ 2 := le_of_le_add_zero_mul hy_u hu1_hi
      exact fc (1+2*b2p) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy_b0)) (by ring)
  · have hrem' : b2s + b2p + b1 + 3 = 9 := eq_rhs hrem rfl
    rcases a_profile_4 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hu2_hi : u2 ≤ 1 := u2_le_of_sum hu1_lo hu12_le rfl
      interval_cases u2
      · have hu1_hi : u1 ≤ 3 := u1_le_of_sum hu12_le rfl
        have hy_um : y ≤ 3 + 0 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (3+b2p) (f3 (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le (fm 2 hb2s_pos)) hy_um) (by ring)
      · have hu1_hi : u1 ≤ 2 := u1_le_of_sum hu12_le rfl
        have he0_um : e0 ≤ 1 := e0_u_le_max he0_u hu1_lo rfl
        have hy_um : y ≤ 2 + 1 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (9+12*b1_t3+2*b2p) (f3 (f4 (fm 4 heA.le) (fm 22 hrem'.le) (fm 4 hx_a0) (fm 2 hw_deg)) (f4 (fm 4 h46) (fm 3 hy_le) (fm 4 hz_le) (fm 2 hw_W1)) (fa (fm 4 he0_um) hy_um)) (by ring)
    · have hu2_hi : u2 ≤ 1 := u2_le_of_sum hu1_lo hu12_le rfl
      interval_cases u2
      · have hu1_hi : u1 ≤ 3 := u1_le_of_sum hu12_le rfl
        have hy_um : y ≤ 3 + 0 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (1+b2p) (f3 (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le (fm 2 hb2s_pos)) hy_um) (by ring)
      · have hu1_hi : u1 ≤ 2 := u1_le_of_sum hu12_le rfl
        have he0_um : e0 ≤ 1 := e0_u_le_max he0_u hu1_lo rfl
        have hy_um : y ≤ 2 + 1 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (72+16*b1_0+15*b1_k2+99*b1_t3) (f4 (f4 (fm 17 heA.le) (fm 84 hrem'.le) hb2p_k2 (fm 16 hB1_sum.le)) (f4 hb1sl_hi (fm 17 heB1.le) (fm 17 hx_a0) (fm 17 h46)) (f4 (fm 8 hy_le) (fm 17 hz_le) (fm 17 hw_W1) (fm 17 he0_um)) (fm 9 hy_um)) (by ring)
  · have he0' : e0 ≤ 3 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 3 = 9 := eq_rhs hrem rfl
    rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hu2_hi : u2 ≤ 1 := u2_le_of_sum hu1_lo hu12_le rfl
      interval_cases u2
      · have hu1_hi : u1 ≤ 3 := u1_le_of_sum hu12_le rfl
        have hy_um : y ≤ 3 + 0 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (b1_0+b1_k2+b1_sc+6*b1_t3) (f3 (f4 heA.le (fm 5 hrem'.le) hB1_sum.le heB1.le) (f4 hx_a0 h46 hz_le hw_W1) (f3 he0' hb2s_pos hy_um)) (by ring)
      · have hu1_hi : u1 ≤ 2 := u1_le_of_sum hu12_le rfl
        have he0_um : e0 ≤ 1 := e0_u_le_max he0_u hu1_lo rfl
        have hy_um : y ≤ 2 + 1 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (2+b1_0+b1_k2+b1_sc+6*b1_t3) (f3 (f4 heA.le (fm 5 hrem'.le) hB1_sum.le heB1.le) (f4 hx_a0 h46 hz_le hw_W1) (fa he0_um hy_um)) (by ring)
    · have hu2_hi : u2 ≤ 1 := u2_le_of_sum hu1_lo hu12_le rfl
      interval_cases u2
      · have hu1_hi : u1 ≤ 3 := u1_le_of_sum hu12_le rfl
        have hy_um : y ≤ 3 + 0 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (1+b2p) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy_um)) (by ring)
      · have hu1_hi : u1 ≤ 2 := u1_le_of_sum hu12_le rfl
        have he0_um : e0 ≤ 1 := e0_u_le_max he0_u hu1_lo rfl
        have hy_um : y ≤ 2 + 1 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (3+b1_0+b1_k2+b1_sc+6*b1_t3) (f3 (f4 heA.le (fm 5 hrem'.le) hB1_sum.le heB1.le) (f4 hx_a0 h46 hz_le hw_W1) (fa he0_um hy_um)) (by ring)
  · have heB' : y + z + w + e0 + eB1 ≤ 20 := le_rhs heB (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 4 = 9 := eq_rhs hrem rfl
    have hnk := h_nk4 rfl
    rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hu2_hi : u2 ≤ 2 := u2_le_of_sum hu1_lo hu12_le rfl
      interval_cases u2
      · have hu1_hi : u1 ≤ 4 := u1_le_of_sum hu12_le rfl
        have hy_um : y ≤ 4 + 0 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (2+eB1) (f3 (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 heB' (fm 2 h46) hz_le hnk) hy_um) (by ring)
      · have hu1_hi : u1 ≤ 3 := u1_le_of_sum hu12_le rfl
        have he0_um : e0 ≤ 4 := e0_u_le_max he0_u hu1_lo rfl
        have hy_um : y ≤ 3 + 1 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (139+48*b1_0+45*b1_k2+399*b1_t3) (f4 (f4 (fm 67 heA.le) (fm 319 hrem'.le) (fm 19 hb2p_k2) (fm 48 hB1_sum.le)) (f4 (fm 3 hb1sl_hi) (fm 51 heB1.le) (fm 67 hx_a0) (fm 16 heB')) (f4 (fm 67 h46) (fm 51 hz_le) (fm 51 hw_W1) (fm 51 he0_um)) (fm 51 hy_um)) (by ring)
      · have hu1_hi : u1 ≤ 2 := u1_le_of_sum hu12_le rfl
        have he0_um : e0 ≤ 1 := e0_u_le_max he0_u hu1_lo rfl
        have hy_um : y ≤ 2 + 2 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (5+8*b1_t3) (f3 (f4 (fm 2 heA.le) (fm 12 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 (fm 2 h46) (fm 2 hz_le) hw_W1 (fm 2 he0_um)) (fm 2 hy_um)) (by ring)
    · have hu2_hi : u2 ≤ 2 := u2_le_of_sum hu1_lo hu12_le rfl
      interval_cases u2
      · have hu1_hi : u1 ≤ 4 := u1_le_of_sum hu12_le rfl
        have hy_um : y ≤ 4 + 0 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc 1 (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy_um)) (by ring)
      · have hu1_hi : u1 ≤ 3 := u1_le_of_sum hu12_le rfl
        have he0_um : e0 ≤ 4 := e0_u_le_max he0_u hu1_lo rfl
        have hy_um : y ≤ 3 + 1 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (206+48*b1_0+45*b1_k2+399*b1_t3) (f4 (f4 (fm 67 heA.le) (fm 319 hrem'.le) (fm 19 hb2p_k2) (fm 48 hB1_sum.le)) (f4 (fm 3 hb1sl_hi) (fm 51 heB1.le) (fm 67 hx_a0) (fm 16 heB')) (f4 (fm 67 h46) (fm 51 hz_le) (fm 51 hw_W1) (fm 51 he0_um)) (fm 51 hy_um)) (by ring)
      · have he0_um : e0 ≤ 1 := e0_u_le_max he0_u hu1_lo rfl
        exact fc (b2p+eB1) (fa (f4 heA.le (fm 7 hrem'.le) hxy hw_deg) (f3 h46 hz_le he0_um)) (by ring)
  · have hrem' : b2s + b2p + b1 + 4 = 10 := eq_rhs hrem rfl
    have hx_degA0' : x ≤ 15 := le_rhs hx_degA0 rfl
    rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hu2_hi : u2 ≤ 2 := u2_le_of_sum hu1_lo hu12_le rfl
      interval_cases u2
      · have hu1_hi : u1 ≤ 4 := u1_le_of_sum hu12_le rfl
        have hy_um : y ≤ 4 + 0 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc 4 (f3 (f4 (fm 2 heA.le) (fm 7 hrem'.le) hb2p_k2 (fm 2 hx_a0)) (f4 hw_deg hyzw_deg (fm 2 h46) hz_le) (fa hb2s_pos hy_um)) (by ring)
      · have hu1_hi : u1 ≤ 3 := u1_le_of_sum hu12_le rfl
        have hy_um : y ≤ 3 + 1 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc 4 (f3 (f4 (fm 2 heA.le) (fm 7 hrem'.le) hb2p_k2 (fm 2 hx_a0)) (f4 hw_deg hyzw_deg (fm 2 h46) hz_le) hy_um) (by ring)
      · have hu1_hi : u1 ≤ 2 := u1_le_of_sum hu12_le rfl
        have he0_um : e0 ≤ 1 := e0_u_le_max he0_u hu1_lo rfl
        have hy_um : y ≤ 2 + 2 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (6+32*b1_t3) (f3 (f4 (fm 8 heA.le) (fm 44 hrem'.le) (fm 4 hb2p_k2) hx_degA0') (f4 (fm 7 hxy) (fm 4 hw_deg) (fm 8 h46) (fm 8 hz_le)) (f3 (fm 4 hw_W1) (fm 8 he0_um) hy_um)) (by ring)
    · have hu2_hi : u2 ≤ 2 := u2_le_of_sum hu1_lo hu12_le rfl
      interval_cases u2
      · have hu1_hi : u1 ≤ 4 := u1_le_of_sum hu12_le rfl
        have hy_um : y ≤ 4 + 0 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc 6 (f3 (f4 (fm 2 heA.le) (fm 7 hrem'.le) hb2p_k2 (fm 2 hx_a0)) (f4 hw_deg hyzw_deg (fm 2 h46) hz_le) (fa hb2s_pos hy_um)) (by ring)
      · have hu1_hi : u1 ≤ 3 := u1_le_of_sum hu12_le rfl
        have hy_um : y ≤ 3 + 1 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (4+4*b1_0+4*b1_k2+4*b1_sc+16*b1_t3) (f3 (f4 (fm 4 heA.le) (fm 16 hrem'.le) (fm 4 hB1_sum.le) (fm 4 heB1.le)) (f4 (fm 3 hx_a0) hxy (fm 2 hyzw_deg) (fm 4 h46)) (f3 (fm 2 hz_le) (fm 2 hw_W1) hy_um)) (by ring)
      · have he0_um : e0 ≤ 1 := e0_u_le_max he0_u hu1_lo rfl
        exact fc eB1 (fa (f4 heA.le (fm 6 hrem'.le) hxy hw_deg) (f3 h46 hz_le he0_um)) (by ring)
  · have he0' : e0 ≤ 7 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 5 = 10 := eq_rhs hrem rfl
    rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hu2_hi : u2 ≤ 3 := u2_le_of_sum hu1_lo hu12_le rfl
      interval_cases u2
      · have hu1_hi : u1 ≤ 5 := u1_le_of_sum hu12_le rfl
        have hy_um : y ≤ 5 + 0 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc 4 (f3 (f4 (fm 2 heA.le) (fm 7 hrem'.le) (fm 2 hb2p_k2) (fm 2 hx_a0)) (f4 hw_deg hyzw_deg (fm 2 h46) hz_le) (fa hb2s_pos hy_um)) (by ring)
      · have hu1_hi : u1 ≤ 4 := u1_le_of_sum hu12_le rfl
        have hy_um : y ≤ 4 + 1 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc 4 (f3 (f4 (fm 2 heA.le) (fm 7 hrem'.le) (fm 2 hb2p_k2) (fm 2 hx_a0)) (f4 hw_deg hyzw_deg (fm 2 h46) hz_le) hy_um) (by ring)
      · have he0_um : e0 ≤ 5 := e0_u_le_max he0_u hu1_lo rfl
        exact fc (1+eB1) (fa (f4 heA.le (fm 6 hrem'.le) hb2p_k2 hxy) (f4 hw_deg h46 hz_le he0_um)) (by ring)
      · have he0_um : e0 ≤ 1 := e0_u_le_max he0_u hu1_lo rfl
        exact fc (5+eB1) (fa (f4 heA.le (fm 6 hrem'.le) hb2p_k2 hxy) (f4 hw_deg h46 hz_le he0_um)) (by ring)
    · exact fc eB1 (fa (f4 heA.le (fm 6 hrem'.le) hb2p_k2 hxy) (f4 hw_deg h46 hz_le he0')) (by ring)
  · have hrem' : b2s + b2p + b1 + 3 = 10 := eq_rhs hrem rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
    have hu2_hi : u2 ≤ 1 := u2_le_of_sum hu1_lo hu12_le rfl
    interval_cases u2
    · have hu1_hi : u1 ≤ 3 := u1_le_of_sum hu12_le rfl
      have hy_um : y ≤ 3 + 0 * b2s := hy_u.trans (fa hu1_hi le_rfl)
      exact fc (9+4*b1_0+2*b1_k2+3*b1_sl+4*b2p) (f3 (f4 (fm 8 heA.le) (fm 26 hrem'.le) (fm 2 hB1_sum.symm.le) hb1sl_lo) (f4 (fm 6 hs0B1.symm.le) (fm 6 hB1_ind) (fm 8 hx_a0) (fm 4 hw_deg)) (f4 (fm 4 hyzw_deg) (fm 8 h46) (fm 4 hz_le) (fm 4 hy_um))) (by ring)
    · have hu1_hi : u1 ≤ 2 := u1_le_of_sum hu12_le rfl
      have he0_um : e0 ≤ 1 := e0_u_le_max he0_u hu1_lo rfl
      have hy_um : y ≤ 2 + 1 * b2s := hy_u.trans (fa hu1_hi le_rfl)
      exact fc (b1_0+b1_k2+b1_sc+6*b1_t3) (f3 (f4 heA.le (fm 5 hrem'.le) hB1_sum.le heB1.le) (f4 hx_a0 h46 hz_le hw_W1) (fa he0_um hy_um)) (by ring)
  · have hrem' : b2s + b2p + b1 + 4 = 10 := eq_rhs hrem rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
    have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
    have hs1_6 : s1_A = 6 := by rw [hs1A', hs0A]
    have hu2_0 : u2 = 0 := hu2_min (Nat.le_of_eq hs1_6.symm) rfl
    have hy_u4 : y ≤ 4 := by rw [hu2_0] at hy_u; exact le_of_le_add_zero_mul hy_u (le_of_add_le_l hu12_le)
    exact fc (1+b1) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy_u4)) (by ring)
  · have he0' : e0 ≤ 1 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 2 = 10 := eq_rhs hrem rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
    exact fc (3*b1_0+b1_sl+2*b2p) (f3 (f4 heA.le hrem'.le (fm 2 hB1_sum.symm.le) hb1sl_lo) (f4 heB1.le (fm 5 hs0B1.symm.le) (fm 5 hB1_ind) hxy) (f4 h46 hz_le hw_W1 he0')) (by ring)
  · have he0' : e0 ≤ 3 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 3 = 10 := eq_rhs hrem rfl
    have hx_degA' : x + 2 * eA + 2 * b2p + b1 ≤ 30 := le_rhs hx_degA rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
    have hs0_6 : s0_A = 6 := hs0A
    have he0_ge : 3 ≤ e0 := (h6a hs0_6).2 (by decide)
    have he0_3 : e0 = 3 := nat_eq_of_le_le he0_ge he0'
    have hwk := hw_k3 ⟨rfl, he0_3⟩
    have hu2_hi : u2 ≤ 1 := u2_le_of_sum hu1_lo hu12_le rfl
    interval_cases u2
    · have hu1_hi : u1 ≤ 3 := u1_le_of_sum hu12_le rfl
      have hy_um : y ≤ 3 + 0 * b2s := hy_u.trans (fa hu1_hi le_rfl)
      exact fc (2+5*b1_sc+20*b1_sl) (f4 (f4 (fm 6 heA.le) (fm 63 hrem'.le) (fm 18 hb2p_k2) (fm 30 hB1_sum.le)) (f4 (fm 30 heB1.le) (fm 45 hs0B1.symm.le) (fm 45 hB1_ind) (fm 12 hx_degA')) (f4 (fm 18 hxy) (fm 30 h46) (fm 30 hz_le) (fm 5 hw_W1)) (f3 (fm 30 he0') (fm 25 hwk) (fm 12 hy_um))) (by ring)
    · have he0_um : e0 ≤ 1 := e0_u_le_max he0_u hu1_lo rfl
      exact fc 1 (fa he0_ge he0_um) (by ring)
  · have hnk := h_nk4 rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
    have hs0_6 : s0_A = 6 := hs0A
    have h6 : 6 ≤ e0 := (h6a hs0_6).2 (by decide)
    exact fc 0 (fa h6 hnk) (by ring)

/-- Tight pairs with `b0 = 4, e0 = 6` (`B-K4`). -/
private lemma arith_tight_BK4 {d a0 b0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 s2_B1 e0 x y z w g m1 : ℕ}
    (htight : (d = 7 ∧ a0 = 4) ∨ (d = 6 ∧ a0 = 4) ∨ (d = 6 ∧ a0 = 6))
    (hb4 : b0 = 4) (he6 : e0 = 6)
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = d)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hs06 : s0_A ≤ 6) (hs16 : s1_A ≤ 6) (hs27 : s2_A ≤ 7)
    (hrem : b2s + b2p + b1 + b0 = 16 - d) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl)
    (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hs2B1 : s2_B1 = s0_B1 + min 2 (b1_k2 + b1_t3))
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7) (hB1_s2 : 1 + b2s + b2p + s2_B1 ≤ 8)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * (d - 1))
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ d * (d - 1))
    (hxy : x + y ≤ b2s * d)
    (hz_k4 : z ≤ b2p) (hw_k4 : w ≤ b1) (hw_deg : w + b1 + 2 * eB1 ≤ b1 * d)
    (hyzw_deg : y + z + w + 2 * e0 ≤ b0 * d)
    (heB : y + z + w + e0 + eB1 ≤ exC5 (16 - d))
    (hdeg_tot : 2 * (d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w) ≤ 17 * d)
    (hy_lo : 2 ≤ y) (hy_hi : y ≤ b2s)
    (hg_lo : 2 ≤ g) (hg_hi : g ≤ 4) (h2g : 2 * g ≤ a0)
    (hy_gd : y ≤ g * (d - 3)) (hm1_y : m1 + 1 ≤ y) (hm1_d : m1 ≤ d - 3)
    (hx_k4 : x + y * a0 + 2 * g * m1 ≤ b2s * a0 + m1 * a0 + 2 * y) :
    d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  clear hs1A hs2A hs06 hs16 hs27 hs2B1 hB1_s2 hg_hi
  apply le_45_of_not_ge_46; intro h46
  subst hb4 he6
  rcases htight with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hrem' : b2s + b2p + b1 + 4 = 9 := eq_rhs hrem rfl
    have hg_le : g ≤ 2 := le_of_two_mul_le_even h2g
    rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hg2 : g = 2 := nat_eq_of_le_le hg_lo hg_le; subst hg2
      exact fc (11+b1+b1_0+b1_k2+b1_sc+b2p) (f3 (f4 heA.le (fm 4 hrem'.le) hB1_sum.le heB1.le) (f4 hz_k4 hw_k4 hy_lo hx_k4) h46) (by ring)
    · have hg2 : g = 2 := nat_eq_of_le_le hg_lo hg_le; subst hg2
      exact fc (12+b1+b1_0+b1_k2+b1_sc+b2p) (f3 (f4 heA.le (fm 4 hrem'.le) hB1_sum.le heB1.le) (f4 hz_k4 hw_k4 hy_lo hx_k4) h46) (by ring)
  · have hrem' : b2s + b2p + b1 + 4 = 10 := eq_rhs hrem rfl
    have hg_le : g ≤ 2 := le_of_two_mul_le_even h2g
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
    have hg2 : g = 2 := nat_eq_of_le_le hg_lo hg_le; subst hg2
    exact fc (2+2*b1+b1_0+b1_k2+b1_sc+2*b2p) (f3 (f4 heA.le (fm 5 hrem'.le) hB1_sum.le heB1.le) (f4 hx_a0 hz_k4 hw_k4 hy_hi) h46) (by ring)
  · have hrem' : b2s + b2p + b1 + 4 = 10 := eq_rhs hrem rfl
    have hg_le : g ≤ 3 := le_of_two_mul_le_even h2g
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
    interval_cases g
    · exact fc (1+3*b1+b1_0+b1_k2+b1_sc+3*b2p) (f3 (f4 heA.le (fm 6 hrem'.le) hB1_sum.le heB1.le) (f4 hz_k4 hw_k4 hy_lo (fm 2 hm1_y)) (fa hx_k4 h46)) (by ring)
    · exact fc (3+3*b1+b1_0+b1_k2+b1_sc+3*b2p) (f3 (f4 heA.le (fm 6 hrem'.le) hB1_sum.le heB1.le) (f4 hz_k4 hw_k4 (fm 3 hy_lo) hx_k4) h46) (by ring)

private lemma r_le_k {k r p qv : ℕ}
    (h : k = r + (if 0 < p then 1 else 0) + (if 0 < qv then 1 else 0)) : r ≤ k := by omega
private lemma k_le_r_add_two {k r p qv : ℕ}
    (h : k = r + (if 0 < p then 1 else 0) + (if 0 < qv then 1 else 0)) : k ≤ r + 2 := by
  split_ifs at h <;> omega
private lemma rp_le_k {k r hp qv : ℕ}
    (h : k = r + hp + (if 0 < qv then 1 else 0)) : r + hp ≤ k := by omega
private lemma k_le_rp_add_one {k r hp qv : ℕ}
    (h : k = r + hp + (if 0 < qv then 1 else 0)) : k ≤ r + (hp + 1) := by
  split_ifs at h <;> omega

/-- Tight pairs with `a0 ∈ {4, 6}` and a bad edge in `B_0` (`B-edge`, not `K_4`). -/
private lemma arith_tight_Bedge {d a0 b0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 s2_B1 e0 x y z w : ℕ}
    (htight : (d = 7 ∧ a0 = 4 ∧ b0 = 2) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 4) ∨
      (d = 6 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 4 ∧ b0 = 4) ∨
      (d = 6 ∧ a0 = 6 ∧ b0 = 2) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 4))
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = d)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hrem : b2s + b2p + b1 + b0 = 16 - d) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl)
    (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hs2B1 : s2_B1 = s0_B1 + min 2 (b1_k2 + b1_t3))
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7) (hB1_s2 : 1 + b2s + b2p + s2_B1 ≤ 8)
    (he0_pos1 : 1 ≤ e0) (he0_le : e0 ≤ exC5 b0)
    (he0_pos : 1 ≤ e0 → 2 ≤ b0 ∧ s0_A ≤ 6 ∧ s1_A ≤ 6 ∧ s2_A ≤ 7 ∧
      (s0_A = 6 → b0 ≤ 4 ∧ (3 ≤ b0 → b0 * (b0 - 1) / 2 ≤ e0)) ∧
      (s1_A = 6 → b0 = 3 → 2 ≤ e0) ∧ (s1_A = 6 → b0 = 4 → 4 ≤ e0) ∧
      (s1_A + b0 = 9 → 2 ≤ e0) ∧ (s0_A + b0 = 9 → 3 ≤ e0))
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * (d - 1))
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ d * (d - 1))
    (hxy : x + y ≤ b2s * d)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hz_deg : z ≤ b2p * (d - 2))
    (hw_W1 : w + 2 * b0 * b1_t3 ≤ b0 * b1) (hw_deg : w + b1 + 2 * eB1 ≤ b1 * d)
    (hw_k3 : (b0 = 3 ∧ e0 = 3) → w ≤ 3 * b1_0 + 3 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc)
    (hw_b0_2 : (b0 = 2 ∧ b2s < y) → w ≤ 2 * s0_B1)
    (hyzw_deg : y + z + w + 2 * e0 ≤ b0 * d)
    (heB : y + z + w + e0 + eB1 ≤ exC5 (16 - d))
    (hdeg_tot : 2 * (d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w) ≤ 17 * d)
    (hnotk4 : ¬ (b0 = 4 ∧ e0 = 6))
    (hBedge : (b0 = 3 ∧ e0 = 3 ∧ y ≤ 3) ∨ (b0 = 4 ∧ 6 ≤ s1_A ∧ y ≤ 4) ∨
      (∃ p qv r k mx : ℕ,
        p + qv + r ≤ b2s ∧ 2 ≤ p + qv + r ∧ 1 ≤ p + r ∧ 1 ≤ qv + r ∧
        k = r + (if 0 < p then 1 else 0) + (if 0 < qv then 1 else 0) ∧
        2 ≤ k ∧ 2 * k ≤ a0 ∧ mx = max p (max qv 1) ∧
        x + (p + qv + r) * a0 + 2 * k * mx ≤ b2s * a0 + mx * a0 + 2 * (p + qv + r) ∧
        (b0 = 2 → y ≤ p + qv + r + r) ∧ ((b0 = 3 ∧ e0 = 3) → 2 * y ≤ 3 * (p + qv + r + r)) ∧
        ((b0 = 4 ∧ 6 ≤ s1_A) → y ≤ 2 * (p + qv + r + r)) ∧ y ≤ p + qv + r + r + (b0 - 2) * b2s)) :
    d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  clear hw_b0_2
  apply le_45_of_not_ge_46; intro h46
  obtain ⟨_, hs06, hs16, hs27, h6a, _, h6c, _, _⟩ := he0_pos he0_pos1
  clear he0_pos
  have h_nk4 : b0 = 4 → e0 ≤ 5 := fun hb4 => by
    have h6 : e0 ≤ 6 := by rw [hb4] at he0_le; exact le_rhs he0_le (by simp [exC5])
    exact nat_le_five_of_le_six_ne h6 fun h => hnotk4 ⟨hb4, h⟩
  rcases hBedge with ⟨hb3, he3, hy3⟩ | ⟨hb4, hs1_6, hy4⟩ |
    ⟨p, qv, r, k, mx, hm_le, hm_ge2, hpr, hqr, hk_eq, hk_ge2, h2k, hmx_eq, hx_b, hy2, hy3, hy4, hygen⟩
  · have hwk := hw_k3 ⟨hb3, he3⟩
    rcases htight with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact absurd hb3 (by decide)
    · have he0' : e0 ≤ 3 := le_rhs he0_le (by simp [exC5])
      have hrem' : b2s + b2p + b1 + 3 = 9 := eq_rhs hrem rfl
      rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact fc (5+16*b1_0+15*b1_k2+99*b1_t3+16*b2s) (f3 (f4 (fm 17 heA.le) (fm 84 hrem'.le) hb2p_k2 (fm 16 hB1_sum.le)) (f4 hb1sl_hi (fm 17 heB1.le) (fm 17 hx_a0) (fm 17 h46)) (f4 (fm 17 hz_le) (fm 17 hw_W1) (fm 17 he0') (fm 17 hy3))) (by ring)
      · exact fc (1+b2p) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy3)) (by ring)
    · exact absurd hb3 (by decide)
    · have hrem' : b2s + b2p + b1 + 3 = 10 := eq_rhs hrem rfl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
      exact fc (b1+b2p) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy3)) (by ring)
    · exact absurd hb3 (by decide)
    · exact absurd hb3 (by decide)
    · have he0' : e0 ≤ 3 := le_rhs he0_le (by simp [exC5])
      have hrem' : b2s + b2p + b1 + 3 = 10 := eq_rhs hrem rfl
      have hx_degA' : x + 2 * eA + 2 * b2p + b1 ≤ 30 := le_rhs hx_degA rfl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
      exact fc (2+5*b1_sc+20*b1_sl) (f4 (f4 (fm 6 heA.le) (fm 63 hrem'.le) (fm 18 hb2p_k2) (fm 30 hB1_sum.le)) (f4 (fm 30 heB1.le) (fm 45 hs0B1.symm.le) (fm 45 hB1_ind) (fm 12 hx_degA')) (f4 (fm 18 hxy) (fm 30 h46) (fm 30 hz_le) (fm 5 hw_W1)) (f3 (fm 30 he0') (fm 12 hy3) (fm 25 hwk))) (by ring)
    · exact absurd hb3 (by decide)
  · have hnk := h_nk4 hb4
    rcases htight with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact absurd hb4 (by decide)
    · exact absurd hb4 (by decide)
    · have heB' : y + z + w + e0 + eB1 ≤ 20 := le_rhs heB (by simp [exC5])
      have hrem' : b2s + b2p + b1 + 4 = 9 := eq_rhs hrem rfl
      rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact fc (2+eB1) (f3 (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 heB' (fm 2 h46) hz_le hnk) hy4) (by ring)
      · exact fc 1 (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy4)) (by ring)
    · exact absurd hb4 (by decide)
    · have hrem' : b2s + b2p + b1 + 4 = 10 := eq_rhs hrem rfl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
      exact fc (1+b1) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy4)) (by ring)
    · exact absurd hb4 (by decide)
    · exact absurd hb4 (by decide)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
      have hs0_6 : s0_A = 6 := hs0A
      have h6 : 6 ≤ e0 := (h6a hs0_6).2 (by decide)
      exact fc 0 (fa h6 hnk) (by ring)
  · rcases htight with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have he0' : e0 ≤ 1 := le_rhs he0_le (by simp [exC5])
      have hrem' : b2s + b2p + b1 + 2 = 9 := eq_rhs hrem rfl
      have hx_degA0' : x ≤ 24 := le_rhs hx_degA0 rfl
      have hygen' : y ≤ p + qv + r + r + 0 * b2s := le_rhs hygen rfl
      rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · have hk_le : k ≤ 2 := le_of_two_mul_le_even h2k
        have hk2 : k = 2 := nat_eq_of_le_le hk_ge2 hk_le; subst hk2
        have hr_le_k : r ≤ 2 := r_le_k hk_eq
        exact fc (1+4*b1_0+b1_sl+2*b1_t3+2*b2p) (f4 (f4 (fm 2 heA.le) (fm 4 hrem'.le) (fm 2 hB1_sum.symm.le) hb1sl_lo) (f4 (fm 2 heB1.le) (fm 6 hs0B1.symm.le) (fm 6 hB1_ind) (fm 2 hx_a0)) (f4 (fm 2 h46) (fm 2 hz_le) (fm 2 hw_W1) (fm 2 he0')) (f3 (fm 2 hm_le) (fm 2 hygen') (fm 2 hr_le_k))) (by ring)
      · have hk_le : k ≤ 2 := le_of_two_mul_le_even h2k
        have hk2 : k = 2 := nat_eq_of_le_le hk_ge2 hk_le; subst hk2
        have hr_le_k : r ≤ 2 := r_le_k hk_eq
        exact fc (1+32*b1_0+30*b1_k2+130*b1_t3) (f4 (f4 (fm 34 heA.le) (fm 134 hrem'.le) (fm 2 hb2p_k2) (fm 32 hB1_sum.le)) (f4 (fm 2 hb1sl_hi) (fm 34 heB1.le) (fm 25 hx_a0) (fm 9 hx_degA0')) (f4 (fm 34 h46) (fm 34 hz_le) (fm 34 hw_W1) (fm 34 he0')) (f3 (fm 34 hm_le) (fm 34 hygen') (fm 34 hr_le_k))) (by ring)
    · have he0' : e0 ≤ 3 := le_rhs he0_le (by simp [exC5])
      have hrem' : b2s + b2p + b1 + 3 = 9 := eq_rhs hrem rfl
      have hygen' : y ≤ p + qv + r + r + 1 * b2s := le_rhs hygen rfl
      rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · have hk_le : k ≤ 2 := le_of_two_mul_le_even h2k
        have hk2 : k = 2 := nat_eq_of_le_le hk_ge2 hk_le; subst hk2
        exact fc (2+b1_0+b1_k2+b1_sc+6*b1_t3+p+qv) (f3 (f4 heA.le (fm 5 hrem'.le) hB1_sum.le heB1.le) (f4 h46 hz_le hw_W1 he0') (fa hygen' hx_b)) (by ring)
      · have hk_le : k ≤ 2 := le_of_two_mul_le_even h2k
        have hk2 : k = 2 := nat_eq_of_le_le hk_ge2 hk_le; subst hk2
        exact fc (3+b1_0+b1_k2+b1_sc+6*b1_t3+p+qv) (f3 (f4 heA.le (fm 5 hrem'.le) hB1_sum.le heB1.le) (f4 h46 hz_le hw_W1 he0') (fa hygen' hx_b)) (by ring)
    · have heB' : y + z + w + e0 + eB1 ≤ 20 := le_rhs heB (by simp [exC5])
      have hrem' : b2s + b2p + b1 + 4 = 9 := eq_rhs hrem rfl
      have hygen' : y ≤ p + qv + r + r + 2 * b2s := le_rhs hygen rfl
      have hnk := h_nk4 rfl
      rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · have hk_le : k ≤ 2 := le_of_two_mul_le_even h2k
        have hk2 : k = 2 := nat_eq_of_le_le hk_ge2 hk_le; subst hk2
        exact fc (b1_0+b1_k2+b1_sc+8*b1_t3+p+qv) (f3 (f4 heA.le (fm 6 hrem'.le) hB1_sum.le heB1.le) (f4 h46 hz_le hw_W1 hygen') (fa hnk hx_b)) (by ring)
      · have hk_le : k ≤ 2 := le_of_two_mul_le_even h2k
        have hk2 : k = 2 := nat_eq_of_le_le hk_ge2 hk_le; subst hk2
        exact fc (3*b1+2*b2p) (fa (f4 heA.le (fm 4 hrem'.le) heB' h46) (fa (fm 2 hm_ge2) hx_b)) (by ring)
    · have he0' : e0 ≤ 3 := le_rhs he0_le (by simp [exC5])
      have hrem' : b2s + b2p + b1 + 3 = 10 := eq_rhs hrem rfl
      have hygen' : y ≤ p + qv + r + r + 1 * b2s := le_rhs hygen rfl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
      have hk_le : k ≤ 2 := le_of_two_mul_le_even h2k
      have hk2 : k = 2 := nat_eq_of_le_le hk_ge2 hk_le; subst hk2
      exact fc (1+b1_0+4*b1_t3+p+qv) (f3 (f4 heA.le (fm 4 hrem'.le) heB1.le hs0B1.symm.le) (f4 hB1_ind h46 hz_le hw_W1) (f3 he0' hygen' hx_b)) (by ring)
    · have hrem' : b2s + b2p + b1 + 4 = 10 := eq_rhs hrem rfl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
      have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
      have hs1_6 : s1_A = 6 := by rw [hs1A', hs0A]
      have hhy4 := hy4 ⟨rfl, Nat.le_of_eq hs1_6.symm⟩
      have hk_le : k ≤ 2 := le_of_two_mul_le_even h2k
      have hk2 : k = 2 := nat_eq_of_le_le hk_ge2 hk_le; subst hk2
      exact fc (5+b1+2*p+2*qv) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) hw_deg hyzw_deg) (f4 (fm 2 h46) hz_le hhy4 (fm 2 hx_b))) (by ring)
    · have he0' : e0 ≤ 1 := le_rhs he0_le (by simp [exC5])
      have hrem' : b2s + b2p + b1 + 2 = 10 := eq_rhs hrem rfl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
      exact fc (3*b1_0+b1_sl+2*b2p) (f3 (f4 heA.le hrem'.le (fm 2 hB1_sum.symm.le) hb1sl_lo) (f4 heB1.le (fm 5 hs0B1.symm.le) (fm 5 hB1_ind) hxy) (f4 h46 hz_le hw_W1 he0')) (by ring)
    · have he0' : e0 ≤ 3 := le_rhs he0_le (by simp [exC5])
      have hrem' : b2s + b2p + b1 + 3 = 10 := eq_rhs hrem rfl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
      have hs0_6 : s0_A = 6 := hs0A
      have he0_ge : 3 ≤ e0 := (h6a hs0_6).2 (by decide)
      have he0_3 : e0 = 3 := nat_eq_of_le_le he0_ge he0'
      have hhy3 := hy3 ⟨rfl, he0_3⟩
      have hhw3 := hw_k3 ⟨rfl, he0_3⟩
      have hk_le : k ≤ 3 := le_of_two_mul_le_even h2k
      interval_cases k
      · rcases max3_cases p qv with ⟨hm, hma, hmb⟩ | ⟨hm, hma, hmb⟩ | ⟨hm, hma, hmb⟩
        · rw [hm] at hmx_eq
          exact fc (3+8*b1_0+6*b1_k2+11*b1_sl+4*b2p+6*qv) (f4 (f4 (fm 4 heA.le) (fm 6 hrem'.le) (fm 2 hB1_sum.le) hb1sl_lo) (f4 (fm 4 heB1.le) (fm 18 hs0B1.symm.le) (fm 18 hB1_ind) (fm 4 h46)) (f4 (fm 4 hz_le) (fm 4 he0') (fm 2 hm_ge2) (fm 2 hqr)) (f4 (fm 2 hhy3) (fm 4 hhw3) (fm 4 hx_b) (fm 8 hmx_eq.le))) (by ring)
        · rw [hm] at hmx_eq
          exact fc (11+24*b1_0+12*b1_k2+27*b1_sl+12*b2p+18*p) (f4 (f4 (fm 12 heA.le) (fm 18 hrem'.le) (fm 5 hb1sl_lo) (fm 12 heB1.le)) (f4 (fm 54 hs0B1.symm.le) (fm 54 hB1_ind) (fm 12 h46) (fm 12 hz_le)) (f4 (fm 2 hw_W1) (fm 12 he0') (fm 6 hm_ge2) (fm 6 hpr)) (f4 (fm 6 hhy3) (fm 10 hhw3) (fm 12 hx_b) (fm 24 hmx_eq.le))) (by ring)
        · rw [hm] at hmx_eq
          rcases pos_or_zero p with ⟨hp1, hpif⟩ | ⟨hp0, hpif⟩
          · exact fc (11+24*b1_0+12*b1_k2+27*b1_sl+12*b2p+18*qv) (f4 (f4 (fm 12 heA.le) (fm 18 hrem'.le) (fm 5 hb1sl_lo) (fm 12 heB1.le)) (f4 (fm 54 hs0B1.symm.le) (fm 54 hB1_ind) (fm 12 h46) (fm 12 hz_le)) (f4 (fm 2 hw_W1) (fm 12 he0') (fm 12 hm_ge2) (fm 6 hhy3)) (f4 (fm 10 hhw3) (fm 12 hx_b) (fm 24 hmx_eq.le) (fm 18 hp1))) (by ring)
          · rcases pos_or_zero qv with ⟨hq1, hqif⟩ | ⟨hq0, hqif⟩
            · rw [hpif, hqif] at hk_eq; exact fc (2*b1_0+2*b1_k2+4*b1_sl+2*b2p+5*p+2*s0_B1) (f4 (f4 (fm 2 heA.le) (fm 4 hrem'.le) (fm 2 hB1_sum.le) (fm 2 heB1.le)) (f4 (fm 6 hs0B1.symm.le) (fm 8 hB1_ind) (fm 2 h46) (fm 2 hz_le)) (f4 (fm 2 he0') hhy3 (fm 2 hhw3) (fm 2 hx_b)) (f3 (fm 4 hmx_eq.le) (fm 5 hq1) (fm 2 hk_eq.le))) (by ring)
            · rw [hpif, hqif] at hk_eq
              rcases min2_cases (b1_k2 + b1_t3) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h2] at hs2B1; exact fc (4+2*b1_0+7*b1_k2+b2p) (f4 (f4 heA.le (fm 4 hrem'.symm.le) (fm 5 hB1_sum.symm.le) (fm 3 hb1sl_lo)) (f4 heB1.le (fm 10 hs0B1.symm.le) (fm 10 hB1_ind) hxy) (f4 h46 hz_le he0' hhw3) (fm 11 h1.le)) (by ring)
              · rw [h2] at hs2B1; exact fc (2*b1_0+4*b1_sc+3*b1_sl+3*b1_t3+b2p) (f3 (f4 heA.le (fm 6 hrem'.le) (fm 5 hB1_sum.le) heB1.le) (f4 hxy h46 hz_le he0') (fa hhw3 (fm 6 h1.symm.le))) (by ring)
              · rw [h2] at hs2B1; exact fc (2*b1_0+2*b1_sc+b1_sl+6*b1_t3+b2p) (f3 (f4 heA.le (fm 6 hrem'.le) (fm 2 hB1_sum.le) heB1.le) (f4 hxy h46 hz_le hw_W1) (fa he0' (fm 3 h1))) (by ring)
      · exact fc (17+24*b1_0+12*b1_k2+27*b1_sl+12*b2p+18*p+18*qv) (f4 (f4 (fm 12 heA.le) (fm 18 hrem'.le) (fm 5 hb1sl_lo) (fm 12 heB1.le)) (f4 (fm 54 hs0B1.symm.le) (fm 54 hB1_ind) (fm 12 h46) (fm 12 hz_le)) (f4 (fm 2 hw_W1) (fm 12 he0') (fm 12 hm_ge2) (fm 6 hhy3)) (fa (fm 10 hhw3) (fm 12 hx_b))) (by ring)
    · have hnk := h_nk4 rfl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
      have hs0_6 : s0_A = 6 := hs0A
      have h6 : 6 ≤ e0 := (h6a hs0_6).2 (by decide)
      exact fc 0 (fa h6 hnk) (by ring)

/- ## Section 8: Theorem B (`|E(G)| ≤ 45`) and Final Proof of `R(C_5; 3) ≤ 17` -/

/-- Helper: given a `Finset` `S` of size `≥ k` with `edgeCount G S ≤ e`, there is a `k`-subset
with `edgeCount ≤ e`. -/
private lemma exists_card_eq_edgeCount_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {k : ℕ} (hk : k ≤ S.card) :
    ∃ T ⊆ S, T.card = k ∧ edgeCount G T ≤ edgeCount G S := by
  obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq hk
  exact ⟨T, hTS, hTc, edgeCount_mono G hTS⟩

/-- Structural properties of `B_2 = B_2^* ∪ B_2'` and `B_1` relative to the `P_4`-free neighborhood `A = N(v)`. -/
private lemma b2_b1_structural_props {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G)
    {v : V} {A B A0 A2 A3 Asl Asc B2 B1 B2s B2p : Finset V} {k2 : ℕ}
    (hv_adj : ∀ u ∈ A, G.Adj v u) (hv_notB : v ∉ B) (hAB_disj : Disjoint A B)
    (hA0A : A0 ⊆ A) (hA2A : A2 ⊆ A) (hA3A : A3 ⊆ A) (hAslA : Asl ⊆ A) (hAscA : Asc ⊆ A)
    (hA2c : A2.card = 2 * k2)
    (hp2 : ∀ u ∈ A2, ∃ u' ∈ A2, u' ≠ u ∧ G.Adj u u' ∧ ∀ z ∈ A, G.Adj u z → z = u')
    (hp3 : ∀ u ∈ A3, ∃ x ∈ A3, ∃ y ∈ A3, x ≠ u ∧ y ≠ u ∧ x ≠ y ∧ G.Adj u x ∧ G.Adj u y ∧ G.Adj x y)
    (hpsc : ∀ c ∈ Asc, 2 ≤ (G.neighborFinset c ∩ A).card)
    (hpsl : ∀ l ∈ Asl, ∃ c ∈ Asc, G.Adj l c ∧ 2 ≤ (G.neighborFinset c ∩ A).card)
    (hApart : ∀ u ∈ A, u ∈ A0 ∨ u ∈ A2 ∨ u ∈ A3 ∨ u ∈ Asl ∨ u ∈ Asc)
    (hB2B : B2 ⊆ B) (hB2_ge2 : ∀ b ∈ B2, 2 ≤ (G.neighborFinset b ∩ A).card)
    (hB1B : B1 ⊆ B) (hB1_eq1 : ∀ z ∈ B1, (G.neighborFinset z ∩ A).card = 1)
    (hB2sB2 : B2s ⊆ B2) (hB2s_sub : ∀ b ∈ B2s, G.neighborFinset b ∩ A ⊆ A0)
    (hB2pB2 : B2p ⊆ B2) (hB2p_nsub : ∀ b ∈ B2p, ¬ (G.neighborFinset b ∩ A ⊆ A0)) :
    (∀ b ∈ B2p, (G.neighborFinset b ∩ A).card = 2) ∧
    (1 ≤ B2p.card → 1 ≤ k2) ∧
    (∀ b ∈ B2s, G.neighborFinset b ∩ A = G.neighborFinset b ∩ A0) ∧
    (∀ b ∈ B2s, 2 ≤ (G.neighborFinset b ∩ A0).card) ∧
    edgeCount G B2 = 0 ∧
    crossSum G B2 B1 = 0 ∧
    (∀ z ∈ B1, ∃ a ∈ A, G.Adj z a) ∧
    (∀ z1 ∈ B1, ∀ z2 ∈ B1, G.Adj z1 z2 →
      ∀ a1 ∈ A, ∀ a2 ∈ A, G.Adj z1 a1 → G.Adj z2 a2 → a1 = a2) ∧
    P4FreeOn G B1 := by
  have hv_ne : ∀ u ∈ A, v ≠ u := fun u hu => G.ne_of_adj (hv_adj u hu)
  have hneBA : ∀ p ∈ B, ∀ a ∈ A, p ≠ a := fun p hp a ha h => Finset.disjoint_right.mp hAB_disj hp (h ▸ ha)
  have hneBv : ∀ p ∈ B, p ≠ v := fun p hp h => hv_notB (h ▸ hp)
  have hB2_no_A3 : ∀ b ∈ B2, ∀ a ∈ A3, ¬ G.Adj b a := by
    intro b hb a ha hba
    obtain ⟨w, hw, hwa⟩ := exists_mem_ne (hB2_ge2 b hb) a
    have hwA : w ∈ A := (Finset.mem_inter.mp hw).2
    have hbw : G.Adj b w := (SimpleGraph.mem_neighborFinset G b w).mp (Finset.mem_inter.mp hw).1
    obtain ⟨x, hx3, y, hy3, hxa, hya, hxy, hax, hay, _⟩ := hp3 a ha
    by_cases hwx : w = x
    · subst w
      exact hfree (five_cycle_of_vertices
        (hneBA b (hB2B hb) a (hA3A ha)) (hneBA b (hB2B hb) y (hA3A hy3)) (hneBv b (hB2B hb)) (hneBA b (hB2B hb) x (hA3A hx3))
        hya.symm (hv_ne a (hA3A ha)).symm hxa.symm
        (hv_ne y (hA3A hy3)).symm hxy.symm (hv_ne x (hA3A hx3))
        hba hay (hv_adj y (hA3A hy3)).symm (hv_adj x (hA3A hx3)) hbw.symm)
    · exact hfree (five_cycle_of_vertices
        (hneBA b (hB2B hb) a (hA3A ha)) (hneBA b (hB2B hb) x (hA3A hx3)) (hneBv b (hB2B hb)) (hneBA b (hB2B hb) w hwA)
        hxa.symm (hv_ne a (hA3A ha)).symm hwa.symm
        (hv_ne x (hA3A hx3)).symm (Ne.symm hwx) (hv_ne w hwA)
        hba hax (hv_adj x (hA3A hx3)).symm (hv_adj w hwA) hbw.symm)
  have hB2_no_Asc : ∀ b ∈ B2, ∀ c ∈ Asc, ¬ G.Adj b c := by
    intro b hb c hc hbc
    obtain ⟨w, hw, hwc⟩ := exists_mem_ne (hB2_ge2 b hb) c
    have hwA : w ∈ A := (Finset.mem_inter.mp hw).2
    have hbw : G.Adj b w := (SimpleGraph.mem_neighborFinset G b w).mp (Finset.mem_inter.mp hw).1
    obtain ⟨l, hl, hlw⟩ := exists_mem_ne (hpsc c hc) w
    have hlA : l ∈ A := (Finset.mem_inter.mp hl).2
    have hcl : G.Adj c l := (SimpleGraph.mem_neighborFinset G c l).mp (Finset.mem_inter.mp hl).1
    exact hfree (five_cycle_of_vertices
      (hneBA b (hB2B hb) c (hAscA hc)) (hneBA b (hB2B hb) l hlA) (hneBv b (hB2B hb)) (hneBA b (hB2B hb) w hwA)
      (G.ne_of_adj hcl) (hv_ne c (hAscA hc)).symm hwc.symm
      (hv_ne l hlA).symm hlw (hv_ne w hwA)
      hbc hcl (hv_adj l hlA).symm (hv_adj w hwA) hbw.symm)
  have hB2_no_Asl : ∀ b ∈ B2, ∀ l ∈ Asl, ¬ G.Adj b l := by
    intro b hb l hl hbl
    obtain ⟨c, hcAsc, hlc, _⟩ := hpsl l hl
    obtain ⟨w, hw, hwl⟩ := exists_mem_ne (hB2_ge2 b hb) l
    have hwA : w ∈ A := (Finset.mem_inter.mp hw).2
    have hbw : G.Adj b w := (SimpleGraph.mem_neighborFinset G b w).mp (Finset.mem_inter.mp hw).1
    by_cases hwc : w = c
    · subst w; exact hB2_no_Asc b hb c hcAsc hbw
    · exact hfree (five_cycle_of_vertices
        (hneBA b (hB2B hb) l (hAslA hl)) (hneBA b (hB2B hb) c (hAscA hcAsc)) (hneBv b (hB2B hb)) (hneBA b (hB2B hb) w hwA)
        (G.ne_of_adj hlc) (hv_ne l (hAslA hl)).symm hwl.symm
        (hv_ne c (hAscA hcAsc)).symm (Ne.symm hwc) (hv_ne w hwA)
        hbl hlc (hv_adj c (hAscA hcAsc)).symm (hv_adj w hwA) hbw.symm)
  have hB2_A2_pair : ∀ b ∈ B2, ∀ u ∈ A2, G.Adj b u →
      ∃ u' ∈ A2, u' ≠ u ∧ G.neighborFinset b ∩ A = {u, u'} := by
    intro b hb u hu hbu
    obtain ⟨u', hu'2, hu'u, huu', _⟩ := hp2 u hu
    have hsub : G.neighborFinset b ∩ A ⊆ {u, u'} := by
      intro w hw
      have hwA := (Finset.mem_inter.mp hw).2
      have hbw := (SimpleGraph.mem_neighborFinset G b w).mp (Finset.mem_inter.mp hw).1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot; push Not at hnot
      exact hfree (five_cycle_of_vertices
        (hneBA b (hB2B hb) u (hA2A hu)) (hneBA b (hB2B hb) u' (hA2A hu'2)) (hneBv b (hB2B hb)) (hneBA b (hB2B hb) w hwA)
        hu'u.symm (hv_ne u (hA2A hu)).symm hnot.1.symm
        (hv_ne u' (hA2A hu'2)).symm hnot.2.symm (hv_ne w hwA)
        hbu huu' (hv_adj u' (hA2A hu'2)).symm (hv_adj w hwA) hbw.symm)
    have heq : G.neighborFinset b ∩ A = {u, u'} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hu'u.symm]; exact hB2_ge2 b hb)
    exact ⟨u', hu'2, hu'u, heq⟩
  have hB2p_deg2 : ∀ b ∈ B2p, (G.neighborFinset b ∩ A).card = 2 := by
    intro b hb
    have hb2 := hB2pB2 hb
    have hex : ∃ a ∈ G.neighborFinset b ∩ A, a ∉ A0 := by
      by_contra hno; push Not at hno; exact hB2p_nsub b hb hno
    obtain ⟨a, ha, ha_not0⟩ := hex
    have haA := (Finset.mem_inter.mp ha).2
    have hba := (SimpleGraph.mem_neighborFinset G b a).mp (Finset.mem_inter.mp ha).1
    rcases hApart a haA with h0 | h2 | h3 | hsl | hsc
    · exact False.elim (ha_not0 h0)
    · obtain ⟨u', _, hu'a, heq⟩ := hB2_A2_pair b hb2 a h2 hba
      rw [heq, Finset.card_pair hu'a.symm]
    · exact False.elim (hB2_no_A3 b hb2 a h3 hba)
    · exact False.elim (hB2_no_Asl b hb2 a hsl hba)
    · exact False.elim (hB2_no_Asc b hb2 a hsc hba)
  have hB2p_k2_pos : 1 ≤ B2p.card → 1 ≤ k2 := by
    intro hpos
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B2p.card)
    have hb2 := hB2pB2 hb
    have hex : ∃ a ∈ G.neighborFinset b ∩ A, a ∉ A0 := by
      by_contra hno; push Not at hno; exact hB2p_nsub b hb hno
    obtain ⟨a, ha, ha_not0⟩ := hex
    have haA := (Finset.mem_inter.mp ha).2
    have hba := (SimpleGraph.mem_neighborFinset G b a).mp (Finset.mem_inter.mp ha).1
    rcases hApart a haA with h0 | h2 | h3 | hsl | hsc
    · exact False.elim (ha_not0 h0)
    · have : 0 < A2.card := Finset.card_pos.mpr ⟨a, h2⟩; omega
    · exact False.elim (hB2_no_A3 b hb2 a h3 hba)
    · exact False.elim (hB2_no_Asl b hb2 a hsl hba)
    · exact False.elim (hB2_no_Asc b hb2 a hsc hba)
  have hB2s_nbr_eq : ∀ b ∈ B2s, G.neighborFinset b ∩ A = G.neighborFinset b ∩ A0 := by
    intro b hb
    have hsub := hB2s_sub b hb
    ext a; simp only [Finset.mem_inter]
    constructor
    · intro h; exact ⟨h.1, hsub (Finset.mem_inter.mpr h)⟩
    · intro h; exact ⟨h.1, hA0A h.2⟩
  have hdeg2_B2s : ∀ b ∈ B2s, 2 ≤ (G.neighborFinset b ∩ A0).card := by
    intro b hb; rw [← hB2s_nbr_eq b hb]; exact hB2_ge2 b (hB2sB2 hb)
  have hB2_no_B21 : ∀ b ∈ B2, ∀ z ∈ B2 ∪ B1, ¬ G.Adj b z := by
    intro b hb z hz hbz
    have hz1 : 1 ≤ (G.neighborFinset z ∩ A).card := by
      rw [Finset.mem_union] at hz
      rcases hz with h | h
      · have := hB2_ge2 z h; omega
      · have := hB1_eq1 z h; omega
    obtain ⟨a2, ha2⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset z ∩ A).card)
    obtain ⟨a1, ha1, h12⟩ := exists_mem_ne (hB2_ge2 b hb) a2
    have ha1A := (Finset.mem_inter.mp ha1).2
    have ha2A := (Finset.mem_inter.mp ha2).2
    have hba1 := (SimpleGraph.mem_neighborFinset G b a1).mp (Finset.mem_inter.mp ha1).1
    have hza2 := (SimpleGraph.mem_neighborFinset G z a2).mp (Finset.mem_inter.mp ha2).1
    have hzB : z ∈ B := by rw [Finset.mem_union] at hz; rcases hz with h | h; exact hB2B h; exact hB1B h
    exact hfree (five_cycle_of_vertices
      (G.ne_of_adj hbz) (hneBA b (hB2B hb) a2 ha2A) (hneBv b (hB2B hb)) (hneBA b (hB2B hb) a1 ha1A)
      (hneBA z hzB a2 ha2A) (hneBv z hzB) (hneBA z hzB a1 ha1A)
      (hv_ne a2 ha2A).symm h12.symm (hv_ne a1 ha1A)
      hbz hza2 (hv_adj a2 ha2A).symm (hv_adj a1 ha1A) hba1.symm)
  have heB2 : edgeCount G B2 = 0 :=
    (edgeCount_eq_zero_iff G B2).mpr fun a ha b hb => hB2_no_B21 a ha b (Finset.mem_union_left B1 hb)
  have hcB2B1 : crossSum G B2 B1 = 0 :=
    (crossSum_eq_zero_iff G B2 B1).mpr fun a ha b hb => hB2_no_B21 a ha b (Finset.mem_union_right B2 hb)
  have hB1_uniqA : ∀ z ∈ B1, ∃ a ∈ A, G.Adj z a := by
    intro z hz
    have h1 := hB1_eq1 z hz
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset z ∩ A).card)
    exact ⟨a, (Finset.mem_inter.mp ha).2, (SimpleGraph.mem_neighborFinset G z a).mp (Finset.mem_inter.mp ha).1⟩
  have hB1_sameA : ∀ z1 ∈ B1, ∀ z2 ∈ B1, G.Adj z1 z2 →
      ∀ a1 ∈ A, ∀ a2 ∈ A, G.Adj z1 a1 → G.Adj z2 a2 → a1 = a2 := by
    intro z1 hz1 z2 hz2 hz12 a1 ha1 a2 ha2 he1 he2
    by_contra h12
    exact hfree (five_cycle_of_vertices
      (G.ne_of_adj hz12) (hneBA z1 (hB1B hz1) a2 ha2) (hneBv z1 (hB1B hz1)) (hneBA z1 (hB1B hz1) a1 ha1)
      (hneBA z2 (hB1B hz2) a2 ha2) (hneBv z2 (hB1B hz2)) (hneBA z2 (hB1B hz2) a1 ha1)
      (hv_ne a2 ha2).symm (Ne.symm h12) (hv_ne a1 ha1)
      hz12 he2 (hv_adj a2 ha2).symm (hv_adj a1 ha1) he1.symm)
  have hP4B1 : P4FreeOn G B1 := by
    intro z1 h1 z2 h2 z3 h3 z4 h4 d12 d13 d14 d23 d24 d34 e12 e23 e34
    obtain ⟨a1, ha1, hz1a⟩ := hB1_uniqA z1 h1
    obtain ⟨a2, ha2, hz2a⟩ := hB1_uniqA z2 h2
    obtain ⟨a3, ha3, hz3a⟩ := hB1_uniqA z3 h3
    obtain ⟨a4, ha4, hz4a⟩ := hB1_uniqA z4 h4
    have eq12 := hB1_sameA z1 h1 z2 h2 e12 a1 ha1 a2 ha2 hz1a hz2a
    have eq23 := hB1_sameA z2 h2 z3 h3 e23 a2 ha2 a3 ha3 hz2a hz3a
    have eq34 := hB1_sameA z3 h3 z4 h4 e34 a3 ha3 a4 ha4 hz3a hz4a
    subst eq12; subst eq23; subst eq34
    have hne : ∀ z ∈ B1, a1 ≠ z := fun z hz h => Finset.disjoint_left.mp hAB_disj ha1 (hB1B (h ▸ hz))
    exact hfree (five_cycle_of_vertices
      (hne z1 h1) (hne z2 h2) (hne z3 h3) (hne z4 h4)
      d12 d13 d14 d23 d24 d34 hz1a.symm e12 e23 e34 hz4a)
  exact ⟨hB2p_deg2, hB2p_k2_pos, hB2s_nbr_eq, hdeg2_B2s, heB2, hcB2B1, hB1_uniqA, hB1_sameA, hP4B1⟩

/-- Independence and Theorem A consequences for `B_0` (which has zero edges to `A`). -/
private lemma b0_independence_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G)
    (halpha : ∀ I : Finset V, I.card = 8 → 1 ≤ edgeCount G I)
    (hthmA : ∀ S : Finset V, S.card = 9 → 3 ≤ edgeCount G S)
    {A B0 IA0 IA1 IA2 : Finset V} {s0_A s1_A s2_A : ℕ}
    (hdisj_AB0 : ∀ S1 ⊆ A, ∀ S2 ⊆ B0, Disjoint S1 S2)
    (hcross_AB0 : ∀ S1 ⊆ A, ∀ S2 ⊆ B0, crossSum G S1 S2 = 0)
    (hIA0A : IA0 ⊆ A) (hIA0c : IA0.card = s0_A) (hIA0e : edgeCount G IA0 = 0)
    (hIA1A : IA1 ⊆ A) (hIA1c : IA1.card = s1_A) (hIA1e : edgeCount G IA1 ≤ 1)
    (hIA2A : IA2 ⊆ A) (hIA2c : IA2.card = s2_A) (hIA2e : edgeCount G IA2 ≤ 2)
    (hs0_le : s0_A ≤ 7) :
    (s0_A + (if 5 ≤ B0.card then 2 else if 1 ≤ B0.card then 1 else 0) ≤ 7) ∧
    (edgeCount G B0 = 0 → s0_A + B0.card ≤ 7 ∧ s1_A + B0.card ≤ 8 ∧ s2_A + B0.card ≤ 8) ∧
    (B0.card = 4 → 6 ≤ s1_A → ∀ u ∈ B0, 2 ≤ (G.neighborFinset u ∩ B0).card) ∧
    (1 ≤ edgeCount G B0 → 2 ≤ B0.card ∧ s0_A ≤ 6 ∧ s1_A ≤ 6 ∧ s2_A ≤ 7 ∧
      (s0_A = 6 → B0.card ≤ 4 ∧ (3 ≤ B0.card → B0.card * (B0.card - 1) / 2 ≤ edgeCount G B0)) ∧
      (s1_A = 6 → B0.card = 3 → 2 ≤ edgeCount G B0) ∧
      (s1_A = 6 → B0.card = 4 → 4 ≤ edgeCount G B0) ∧
      (s1_A + B0.card = 9 → 2 ≤ edgeCount G B0) ∧
      (s0_A + B0.card = 9 → 3 ≤ edgeCount G B0)) := by
  have hB0_s0 : s0_A + (if 5 ≤ B0.card then 2 else if 1 ≤ B0.card then 1 else 0) ≤ 7 := by
    by_cases h5 : 5 ≤ B0.card
    · rw [if_pos h5]
      obtain ⟨u1, hu1, u2, hu2, hu12, hnot12⟩ := exists_non_adj_of_five hfree h5
      have hsub2 : ({u1, u2} : Finset V) ⊆ B0 := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
      have he2 : edgeCount G {u1, u2} = 0 := (edgeCount_eq_zero_iff G _).mpr fun p hp q hq hpq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact G.ne_of_adj hpq rfl
        · exact hnot12 hpq
        · exact hnot12 hpq.symm
        · exact G.ne_of_adj hpq rfl
      have hU := edgeCount_union G (hdisj_AB0 IA0 hIA0A {u1, u2} hsub2)
      rw [hIA0e, he2, hcross_AB0 IA0 hIA0A {u1, u2} hsub2] at hU
      have hUc : (IA0 ∪ {u1, u2}).card = s0_A + 2 := by
        rw [Finset.card_union_of_disjoint (hdisj_AB0 IA0 hIA0A {u1, u2} hsub2), hIA0c, Finset.card_pair hu12]
      by_contra hgt; push Not at hgt
      obtain ⟨T, _, hTc, hTe⟩ := exists_card_eq_edgeCount_le (G := G) (S := IA0 ∪ {u1, u2}) (k := 8) (by omega)
      have := halpha T hTc; omega
    · rw [if_neg h5]
      by_cases h1 : 1 ≤ B0.card
      · rw [if_pos h1]
        obtain ⟨u, hu⟩ := Finset.card_pos.mp h1
        have hsub1 : ({u} : Finset V) ⊆ B0 := Finset.singleton_subset_iff.mpr hu
        have he1 : edgeCount G {u} = 0 := (edgeCount_eq_zero_iff G _).mpr fun p hp q hq hpq => by
          rw [Finset.mem_singleton] at hp hq; subst p; subst q; exact G.ne_of_adj hpq rfl
        have hU := edgeCount_union G (hdisj_AB0 IA0 hIA0A {u} hsub1)
        rw [hIA0e, he1, hcross_AB0 IA0 hIA0A {u} hsub1] at hU
        have hUc : (IA0 ∪ {u}).card = s0_A + 1 := by
          rw [Finset.card_union_of_disjoint (hdisj_AB0 IA0 hIA0A {u} hsub1), hIA0c, Finset.card_singleton]
        by_contra hgt; push Not at hgt
        obtain ⟨T, _, hTc, hTe⟩ := exists_card_eq_edgeCount_le (G := G) (S := IA0 ∪ {u}) (k := 8) (by omega)
        have := halpha T hTc; omega
      · rw [if_neg h1]; omega
  have he0_zero : edgeCount G B0 = 0 → s0_A + B0.card ≤ 7 ∧ s1_A + B0.card ≤ 8 ∧ s2_A + B0.card ≤ 8 := by
    intro he0z
    refine ⟨?_, ?_, ?_⟩
    · by_contra hgt; push Not at hgt
      have hU := edgeCount_union G (hdisj_AB0 IA0 hIA0A B0 Finset.Subset.rfl)
      rw [hIA0e, he0z, hcross_AB0 IA0 hIA0A B0 Finset.Subset.rfl] at hU
      have hUc : (IA0 ∪ B0).card = s0_A + B0.card := by
        rw [Finset.card_union_of_disjoint (hdisj_AB0 IA0 hIA0A B0 Finset.Subset.rfl), hIA0c]
      obtain ⟨T, _, hTc, hTe⟩ := exists_card_eq_edgeCount_le (G := G) (S := IA0 ∪ B0) (k := 8) (by omega)
      have := halpha T hTc; omega
    · by_contra hgt; push Not at hgt
      have hU := edgeCount_union G (hdisj_AB0 IA1 hIA1A B0 Finset.Subset.rfl)
      rw [he0z, hcross_AB0 IA1 hIA1A B0 Finset.Subset.rfl] at hU
      have hUc : (IA1 ∪ B0).card = s1_A + B0.card := by
        rw [Finset.card_union_of_disjoint (hdisj_AB0 IA1 hIA1A B0 Finset.Subset.rfl), hIA1c]
      obtain ⟨T, _, hTc, hTe⟩ := exists_card_eq_edgeCount_le (G := G) (S := IA1 ∪ B0) (k := 9) (by omega)
      have := hthmA T hTc; omega
    · by_contra hgt; push Not at hgt
      have hU := edgeCount_union G (hdisj_AB0 IA2 hIA2A B0 Finset.Subset.rfl)
      rw [he0z, hcross_AB0 IA2 hIA2A B0 Finset.Subset.rfl] at hU
      have hUc : (IA2 ∪ B0).card = s2_A + B0.card := by
        rw [Finset.card_union_of_disjoint (hdisj_AB0 IA2 hIA2A B0 Finset.Subset.rfl), hIA2c]
      obtain ⟨T, _, hTc, hTe⟩ := exists_card_eq_edgeCount_le (G := G) (S := IA2 ∪ B0) (k := 9) (by omega)
      have := hthmA T hTc; omega
  have hmindeg2_4 : B0.card = 4 → 6 ≤ s1_A → ∀ u ∈ B0, 2 ≤ (G.neighborFinset u ∩ B0).card := by
    intro hb4 hs1 u hu
    by_contra hlt; push Not at hlt
    let Non := (B0.erase u) \ (G.neighborFinset u ∩ B0)
    have hNonc : 2 ≤ Non.card := by
      have hsub : G.neighborFinset u ∩ B0 ⊆ B0.erase u := fun t ht => by
        have ht' := Finset.mem_inter.mp ht
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G u t).mp ht'.1)).symm, ht'.2⟩
      have h1 : Non.card = (B0.erase u).card - (G.neighborFinset u ∩ B0).card := Finset.card_sdiff_of_subset hsub
      have h2 := Finset.card_erase_add_one hu
      omega
    obtain ⟨x, hxN, y, hyN, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < Non.card)
    have hx_er := (Finset.mem_sdiff.mp hxN).1; have hy_er := (Finset.mem_sdiff.mp hyN).1
    have hxB0 := Finset.mem_of_mem_erase hx_er; have hyB0 := Finset.mem_of_mem_erase hy_er
    have hxu := Finset.ne_of_mem_erase hx_er; have hyu := Finset.ne_of_mem_erase hy_er
    have hnot_ux : ¬ G.Adj u x := fun h =>
      (Finset.mem_sdiff.mp hxN).2 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u x).mpr h, hxB0⟩)
    have hnot_uy : ¬ G.Adj u y := fun h =>
      (Finset.mem_sdiff.mp hyN).2 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u y).mpr h, hyB0⟩)
    let T3 : Finset V := {u, x, y}
    have hT3B0 : T3 ⊆ B0 := by
      intro t ht; simp only [T3, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    have hT3c : T3.card = 3 := by
      simp only [T3]; rw [Finset.card_insert_of_notMem (by simp [hxu.symm, hyu.symm]), Finset.card_pair hxy]
    have hT3e : edgeCount G T3 ≤ 1 := by
      have hu_not : u ∉ ({x, y} : Finset V) := by simp [hxu.symm, hyu.symm]
      have hsp := edgeCount_insert G (x := u) (S := {x, y}) hu_not
      have hu0 : (G.neighborFinset u ∩ {x, y}).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro t ht; have ht' := Finset.mem_inter.mp ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
        rcases ht'.2 with htx | hty
        · rw [htx] at ht'; exact hnot_ux ((SimpleGraph.mem_neighborFinset G u x).mp ht'.1)
        · rw [hty] at ht'; exact hnot_uy ((SimpleGraph.mem_neighborFinset G u y).mp ht'.1)
      have hxye : edgeCount G {x, y} ≤ 1 := by
        have := two_mul_edgeCount_le G {x, y}; rw [Finset.card_pair hxy] at this; omega
      change edgeCount G (insert u {x, y}) ≤ 1; omega
    have hU := edgeCount_union G (hdisj_AB0 IA1 hIA1A T3 hT3B0)
    rw [hcross_AB0 IA1 hIA1A T3 hT3B0] at hU
    have hUc : (IA1 ∪ T3).card = s1_A + 3 := by
      rw [Finset.card_union_of_disjoint (hdisj_AB0 IA1 hIA1A T3 hT3B0), hIA1c, hT3c]
    obtain ⟨T, _, hTc, hTe⟩ := exists_card_eq_edgeCount_le (G := G) (S := IA1 ∪ T3) (k := 9) (by omega)
    have := hthmA T hTc; omega
  have he0_pos : 1 ≤ edgeCount G B0 → 2 ≤ B0.card ∧ s0_A ≤ 6 ∧ s1_A ≤ 6 ∧ s2_A ≤ 7 ∧
      (s0_A = 6 → B0.card ≤ 4 ∧ (3 ≤ B0.card → B0.card * (B0.card - 1) / 2 ≤ edgeCount G B0)) ∧
      (s1_A = 6 → B0.card = 3 → 2 ≤ edgeCount G B0) ∧
      (s1_A = 6 → B0.card = 4 → 4 ≤ edgeCount G B0) ∧
      (s1_A + B0.card = 9 → 2 ≤ edgeCount G B0) ∧
      (s0_A + B0.card = 9 → 3 ≤ edgeCount G B0) := by
    intro h1
    have hb2 : 2 ≤ B0.card := by
      have hle := two_mul_edgeCount_le G B0
      by_contra hlt
      have hmul0 : B0.card * (B0.card - 1) = 0 := by
        rcases (show B0.card = 0 ∨ B0.card = 1 by omega) with h0 | h1'
        · rw [h0]
        · rw [h1']
      omega
    have hs06 : s0_A ≤ 6 := by
      have := hB0_s0; by_cases h5 : 5 ≤ B0.card <;> simp [h5, show 1 ≤ B0.card by omega] at this <;> omega
    have hs16 : s1_A ≤ 6 := by
      by_contra hgt; push Not at hgt
      obtain ⟨T2, hT2B0, hT2c⟩ := Finset.exists_subset_card_eq hb2
      have hT2e : edgeCount G T2 ≤ 1 := by
        have := two_mul_edgeCount_le G T2; rw [hT2c] at this; omega
      have hU := edgeCount_union G (hdisj_AB0 IA1 hIA1A T2 hT2B0)
      rw [hcross_AB0 IA1 hIA1A T2 hT2B0] at hU
      have hUc : (IA1 ∪ T2).card = s1_A + 2 := by
        rw [Finset.card_union_of_disjoint (hdisj_AB0 IA1 hIA1A T2 hT2B0), hIA1c, hT2c]
      obtain ⟨T, _, hTc, hTe⟩ := exists_card_eq_edgeCount_le (G := G) (S := IA1 ∪ T2) (k := 9) (by omega)
      have := hthmA T hTc; omega
    have hs27 : s2_A ≤ 7 := by
      by_contra hgt; push Not at hgt
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < B0.card)
      have hsub1 : ({u} : Finset V) ⊆ B0 := Finset.singleton_subset_iff.mpr hu
      have he1 : edgeCount G {u} = 0 := (edgeCount_eq_zero_iff G _).mpr fun p hp q hq hpq => by
        rw [Finset.mem_singleton] at hp hq; subst p; subst q; exact G.ne_of_adj hpq rfl
      have hU := edgeCount_union G (hdisj_AB0 IA2 hIA2A {u} hsub1)
      rw [he1, hcross_AB0 IA2 hIA2A {u} hsub1] at hU
      have hUc : (IA2 ∪ {u}).card = s2_A + 1 := by
        rw [Finset.card_union_of_disjoint (hdisj_AB0 IA2 hIA2A {u} hsub1), hIA2c, Finset.card_singleton]
      obtain ⟨T, _, hTc, hTe⟩ := exists_card_eq_edgeCount_le (G := G) (S := IA2 ∪ {u}) (k := 9) (by omega)
      have := hthmA T hTc; omega
    refine ⟨hb2, hs06, hs16, hs27, ?_, ?_, ?_, ?_, ?_⟩
    · intro hs0eq
      have hb4 : B0.card ≤ 4 := by
        by_contra hgt; have := hB0_s0; simp [show 5 ≤ B0.card by omega] at this; omega
      refine ⟨hb4, fun _ => ?_⟩
      have hcliq : IsCliqueOn G B0 := by
        intro u1 hu1 u2 hu2 hu12
        by_contra hnot
        have hsub2 : ({u1, u2} : Finset V) ⊆ B0 := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
        have he2 : edgeCount G {u1, u2} = 0 := (edgeCount_eq_zero_iff G _).mpr fun p hp q hq hpq => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          · exact G.ne_of_adj hpq rfl
          · exact hnot hpq
          · exact hnot hpq.symm
          · exact G.ne_of_adj hpq rfl
        have hU := edgeCount_union G (hdisj_AB0 IA0 hIA0A {u1, u2} hsub2)
        rw [hIA0e, he2, hcross_AB0 IA0 hIA0A {u1, u2} hsub2] at hU
        have hUc : (IA0 ∪ {u1, u2}).card = 8 := by
          rw [Finset.card_union_of_disjoint (hdisj_AB0 IA0 hIA0A {u1, u2} hsub2), hIA0c, Finset.card_pair hu12]; omega
        have := halpha (IA0 ∪ {u1, u2}) hUc; omega
      have := two_mul_edgeCount_of_clique G hcliq; omega
    · intro hs1eq hb3
      have hU := edgeCount_union G (hdisj_AB0 IA1 hIA1A B0 Finset.Subset.rfl)
      rw [hcross_AB0 IA1 hIA1A B0 Finset.Subset.rfl] at hU
      have hUc : (IA1 ∪ B0).card = 9 := by
        rw [Finset.card_union_of_disjoint (hdisj_AB0 IA1 hIA1A B0 Finset.Subset.rfl), hIA1c]; omega
      have := hthmA (IA1 ∪ B0) hUc; omega
    · intro hs1eq hb4
      have h2e := two_mul_edgeCount G B0
      unfold degSum at h2e
      have h8 : 8 ≤ ∑ u ∈ B0, (G.neighborFinset u ∩ B0).card := by
        calc 8 = B0.card * 2 := by omega
          _ = ∑ _u ∈ B0, 2 := by simp
          _ ≤ ∑ u ∈ B0, (G.neighborFinset u ∩ B0).card :=
            Finset.sum_le_sum fun u hu => hmindeg2_4 hb4 (by omega) u hu
      omega
    · intro h9
      have hU := edgeCount_union G (hdisj_AB0 IA1 hIA1A B0 Finset.Subset.rfl)
      rw [hcross_AB0 IA1 hIA1A B0 Finset.Subset.rfl] at hU
      have hUc : (IA1 ∪ B0).card = 9 := by
        rw [Finset.card_union_of_disjoint (hdisj_AB0 IA1 hIA1A B0 Finset.Subset.rfl), hIA1c]; omega
      have := hthmA (IA1 ∪ B0) hUc; omega
    · intro h9
      have hU := edgeCount_union G (hdisj_AB0 IA0 hIA0A B0 Finset.Subset.rfl)
      rw [hIA0e, hcross_AB0 IA0 hIA0A B0 Finset.Subset.rfl] at hU
      have hUc : (IA0 ∪ B0).card = 9 := by
        rw [Finset.card_union_of_disjoint (hdisj_AB0 IA0 hIA0A B0 Finset.Subset.rfl), hIA0c]; omega
      have := hthmA (IA0 ∪ B0) hUc; omega
  exact ⟨hB0_s0, he0_zero, hmindeg2_4, he0_pos⟩

/-- Special structural lemma for the tight case `(d = 8, a0 = 5, b0 = 1)` with `K_3` in `A` and `K_2` in `B_1`. -/
private lemma tight_8_5_1_special {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G)
    (hthmA : ∀ S : Finset V, S.card = 9 → 3 ≤ edgeCount G S)
    {A B A0 A2 A3 Asl Asc B2 B1 B0 B2s : Finset V}
    (hAB_disj : Disjoint A B) (hd_10 : Disjoint B1 B0) (hd_20 : Disjoint B2 B0) (hd_21 : Disjoint B2 B1)
    (hB0B : B0 ⊆ B) (hB1B : B1 ⊆ B) (hB2sB2 : B2s ⊆ B2) (hB2sB : B2s ⊆ B)
    (hA0A : A0 ⊆ A) (hA3A : A3 ⊆ A)
    (hA0c : A0.card = 5) (hA2c : A2.card = 0) (hAslc : Asl.card = 0) (hAscc : Asc.card = 0)
    (hp0 : ∀ u ∈ A0, ∀ w ∈ A, ¬ G.Adj u w)
    (hp3 : ∀ u ∈ A3, ∃ x ∈ A3, ∃ y ∈ A3, x ≠ u ∧ y ≠ u ∧ x ≠ y ∧ G.Adj u x ∧ G.Adj u y ∧ G.Adj x y)
    (hApart : ∀ u ∈ A, u ∈ A0 ∨ u ∈ A2 ∨ u ∈ A3 ∨ u ∈ Asl ∨ u ∈ Asc)
    (hB1_uniqA : ∀ z ∈ B1, ∃ a ∈ A, G.Adj z a)
    (hB1_sameA : ∀ z1 ∈ B1, ∀ z2 ∈ B1, G.Adj z1 z2 →
      ∀ a1 ∈ A, ∀ a2 ∈ A, G.Adj z1 a1 → G.Adj z2 a2 → a1 = a2)
    (hB1_eq1 : ∀ z ∈ B1, (G.neighborFinset z ∩ A).card = 1)
    (hb0_1 : B0.card = 1) (hb1_2 : B1.card = 2) (heB1_1 : edgeCount G B1 = 1) :
    crossSum G B0 B1 = 0 ∨ crossSum G B2s A0 + crossSum G B0 B2s ≤ 5 * B2s.card := by
  obtain ⟨z1, z2, hz12, hB1eq⟩ := Finset.card_eq_two.mp hb1_2
  have hB1cliq : IsCliqueOn G B1 := clique_of_two_mul_edgeCount_eq G (by rw [hb1_2, heB1_1])
  have hz1 : z1 ∈ B1 := by rw [hB1eq]; simp
  have hz2 : z2 ∈ B1 := by rw [hB1eq]; simp
  have hez12 : G.Adj z1 z2 := hB1cliq z1 hz1 z2 hz2 hz12
  obtain ⟨a, haA, hz1a⟩ := hB1_uniqA z1 hz1
  obtain ⟨a', ha'A, hz2a'⟩ := hB1_uniqA z2 hz2
  have ha_eq : a = a' := hB1_sameA z1 hz1 z2 hz2 hez12 a haA a' ha'A hz1a hz2a'
  subst ha_eq
  rcases hApart a haA with ha0 | ha2 | ha3 | hasl | hasc
  · by_cases hw0 : crossSum G B0 B1 = 0
    · exact Or.inl hw0
    · right
      obtain ⟨u, hB0eq⟩ := Finset.card_eq_one.mp hb0_1
      have huB0 : u ∈ B0 := by rw [hB0eq]; simp
      have hex_z : ∃ p ∈ B1, ∃ q ∈ B1, p ≠ q ∧ G.Adj p q ∧ G.Adj u p ∧ G.Adj p a ∧ G.Adj q a := by
        have hpos : 0 < (G.neighborFinset u ∩ B1).card := by
          unfold crossSum at hw0
          rw [hB0eq, Finset.sum_singleton] at hw0; omega
        obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
        have hpB1 := (Finset.mem_inter.mp hp).2
        have hup := (SimpleGraph.mem_neighborFinset G u p).mp (Finset.mem_inter.mp hp).1
        rw [hB1eq] at hpB1; simp only [Finset.mem_insert, Finset.mem_singleton] at hpB1
        rcases hpB1 with hp1 | hp2
        · rw [hp1] at hup; exact ⟨z1, hz1, z2, hz2, hz12, hez12, hup, hz1a, hz2a'⟩
        · rw [hp2] at hup; exact ⟨z2, hz2, z1, hz1, hz12.symm, hez12.symm, hup, hz2a', hz1a⟩
      obtain ⟨p, hpB1, q, hqB1, hpq, hepq, hup, hpa, hqa⟩ := hex_z
      have hno_ba : ∀ b ∈ B2s, G.Adj u b → ¬ G.Adj b a := by
        intro b hb hub hba
        have hne01 : ∀ t ∈ B1, u ≠ t := fun t ht h => Finset.disjoint_right.mp hd_10 huB0 (h ▸ ht)
        have hne0A : u ≠ a := fun h => Finset.disjoint_right.mp hAB_disj (hB0B huB0) (h ▸ haA)
        have hne02 : u ≠ b := fun h => Finset.disjoint_left.mp (hd_20.mono_left hB2sB2) hb (h ▸ huB0)
        have hne1A : ∀ t ∈ B1, t ≠ a := fun t ht h => Finset.disjoint_right.mp hAB_disj (hB1B ht) (h ▸ haA)
        have hne12 : ∀ t ∈ B1, t ≠ b := fun t ht h => Finset.disjoint_left.mp (hd_21.mono_left hB2sB2) hb (h ▸ ht)
        have hne2A : b ≠ a := fun h => Finset.disjoint_right.mp hAB_disj (hB2sB hb) (h ▸ haA)
        exact hfree (five_cycle_of_vertices
          (hne01 p hpB1) (hne01 q hqB1) hne0A hne02
          hpq (hne1A p hpB1) (hne12 p hpB1)
          (hne1A q hqB1) (hne12 q hqB1) hne2A.symm
          hup hepq hqa hba.symm hub.symm)
      have hstep_b : ∀ b ∈ B2s, (G.neighborFinset b ∩ A0).card + (G.neighborFinset b ∩ B0).card ≤ 5 := by
        intro b hb
        by_cases hub : G.Adj u b
        · have hsub : G.neighborFinset b ∩ A0 ⊆ A0.erase a := fun t ht => by
            have ht' := Finset.mem_inter.mp ht
            refine Finset.mem_erase.mpr ⟨?_, ht'.2⟩
            intro h; rw [h] at ht'; exact hno_ba b hb hub ((SimpleGraph.mem_neighborFinset G b a).mp ht'.1)
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem ha0, hA0c] at h1
          have h2 : (G.neighborFinset b ∩ B0).card ≤ 1 := by
            have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset b) (s₂ := B0)); omega
          omega
        · have h2 : (G.neighborFinset b ∩ B0).card = 0 := by
            rw [hB0eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro t ht; have ht' := Finset.mem_inter.mp ht
            have htu : t = u := Finset.mem_singleton.mp ht'.2
            subst t; exact hub ((SimpleGraph.mem_neighborFinset G b u).mp ht'.1).symm
          have h1 : (G.neighborFinset b ∩ A0).card ≤ 5 := by
            have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset b) (s₂ := A0)); omega
          omega
      rw [crossSum_comm G B0 B2s]; unfold crossSum
      rw [← Finset.sum_add_distrib]
      calc ∑ b ∈ B2s, ((G.neighborFinset b ∩ A0).card + (G.neighborFinset b ∩ B0).card)
          ≤ ∑ _b ∈ B2s, 5 := Finset.sum_le_sum hstep_b
        _ = 5 * B2s.card := by simp [mul_comm]
  · have : 0 < A2.card := Finset.card_pos.mpr ⟨a, ha2⟩; omega
  · exfalso
    obtain ⟨k2', hk2'3, k3', hk3'3, hk2'a, hk3'a, hk23, hak2', _, hk23_e⟩ := hp3 a ha3
    have hk2'_not0 : k2' ∉ A0 := fun h => hp0 k2' h k3' (hA3A hk3'3) hk23_e
    have hk3'_not0 : k3' ∉ A0 := fun h => hp0 k3' h k2' (hA3A hk2'3) hk23_e.symm
    let K2 : Finset V := {k2', k3'}
    have hK2A : K2 ⊆ A := by
      intro t ht; simp only [K2, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl; exact hA3A hk2'3; exact hA3A hk3'3
    have hd_A0_K2 : Disjoint A0 K2 := by
      rw [Finset.disjoint_right]; intro t ht
      simp only [K2, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl; exact hk2'_not0; exact hk3'_not0
    have hd_AK_B1 : Disjoint (A0 ∪ K2) B1 :=
      (hAB_disj.mono_right hB1B).mono_left (Finset.union_subset hA0A hK2A)
    let S9 := (A0 ∪ K2) ∪ B1
    have hS9c : S9.card = 9 := by
      dsimp only [S9, K2]
      rw [Finset.card_union_of_disjoint hd_AK_B1, Finset.card_union_of_disjoint hd_A0_K2,
        Finset.card_pair hk23, hA0c, hb1_2]
    have ha_not_A0K2 : a ∉ A0 ∪ K2 := by
      simp only [Finset.mem_union, K2, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hp0 a h k2' (hA3A hk2'3) hak2', hk2'a.symm, hk3'a.symm⟩
    have hno_B1_A0K2 : ∀ z' ∈ B1, ∀ t ∈ A0 ∪ K2, ¬ G.Adj z' t := by
      intro z' hz' t ht hzt
      have h1 := hB1_eq1 z' hz'
      have hz'a : G.Adj z' a := by
        rw [hB1eq] at hz'; simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
        rcases hz' with rfl | rfl; exact hz1a; exact hz2a'
      have htA : t ∈ A := Finset.union_subset hA0A hK2A ht
      have hteq : t = a := Finset.card_le_one.mp (by omega : (G.neighborFinset z' ∩ A).card ≤ 1)
        t (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z' t).mpr hzt, htA⟩)
        a (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z' a).mpr hz'a, haA⟩)
      exact ha_not_A0K2 (hteq ▸ ht)
    have hS9e : edgeCount G S9 ≤ 2 := by
      dsimp only [S9]
      rw [edgeCount_union G hd_AK_B1, edgeCount_union G hd_A0_K2]
      have heA0 : edgeCount G A0 = 0 := (edgeCount_eq_zero_iff G A0).mpr fun p hp q hq => hp0 p hp q (hA0A hq)
      have hcA0K2 : crossSum G A0 K2 = 0 := (crossSum_eq_zero_iff G A0 K2).mpr fun p hp q hq => hp0 p hp q (hK2A hq)
      have hcB1 : crossSum G (A0 ∪ K2) B1 = 0 := by
        rw [crossSum_comm]; exact (crossSum_eq_zero_iff G B1 (A0 ∪ K2)).mpr hno_B1_A0K2
      have heK2 : edgeCount G K2 ≤ 1 := by
        have := two_mul_edgeCount_le G K2
        dsimp only [K2] at this ⊢; rw [Finset.card_pair hk23] at this; omega
      omega
    have := hthmA S9 hS9c; omega
  · have : 0 < Asl.card := Finset.card_pos.mpr ⟨a, hasl⟩; omega
  · have : 0 < Asc.card := Finset.card_pos.mpr ⟨a, hasc⟩; omega

/-- Pure arithmetic dispatch for Theorem B (all graph quantities abstracted as opaque `ℕ`s). -/
private theorem no_c5_arith_dispatch
    {d a0 k2 t3 sl sc eA s0_A s1_A s2_A b2s b2p b1 b0
      b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 s2_B1 e0 x y z w : ℕ}
    (hd_lo : 6 ≤ d) (hd_hi : d ≤ 16)
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = d)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc) (heA_eq : eA = k2 + 3 * t3 + sl)
    (hs0A : s0_A = a0 + k2 + t3 + sl) (hs1A : s1_A = s0_A + min 1 (k2 + t3))
    (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hs0_le : s0_A ≤ 7) (hs2_le : s2_A ≤ 8)
    (hrem : b2s + b2p + b1 + b0 = 16 - d) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1_eq : eB1 = b1_k2 + 3 * b1_t3 + b1_sl)
    (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hs2B1 : s2_B1 = s0_B1 + min 2 (b1_k2 + b1_t3))
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7) (hB1_s2 : 1 + b2s + b2p + s2_B1 ≤ 8)
    (hB0_s0 : s0_A + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7)
    (he0_zero : e0 = 0 → s0_A + b0 ≤ 7 ∧ s1_A + b0 ≤ 8 ∧ s2_A + b0 ≤ 8)
    (he0_pos : 1 ≤ e0 → 2 ≤ b0 ∧ s0_A ≤ 6 ∧ s1_A ≤ 6 ∧ s2_A ≤ 7 ∧
      (s0_A = 6 → b0 ≤ 4 ∧ (3 ≤ b0 → b0 * (b0 - 1) / 2 ≤ e0)) ∧
      (s1_A = 6 → b0 = 3 → 2 ≤ e0) ∧ (s1_A = 6 → b0 = 4 → 4 ≤ e0) ∧
      (s1_A + b0 = 9 → 2 ≤ e0) ∧ (s0_A + b0 = 9 → 3 ≤ e0))
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * (d - 1))
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ d * (d - 1))
    (hxy : x + y ≤ b2s * d)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hw_le : w ≤ b0 * b1)
    (hz_deg : z ≤ b2p * (d - 2)) (hw_W1 : w + 2 * b0 * b1_t3 ≤ b0 * b1)
    (hw_deg : w + b1 + 2 * eB1 ≤ b1 * d)
    (hyzw_deg : y + z + w + 2 * e0 ≤ b0 * d)
    (heB_turan : y + z + w + e0 + eB1 ≤ exC5 (16 - d))
    (he0_turan : e0 ≤ exC5 b0)
    (hzw_k4 : (b0 = 4 ∧ e0 = 6) → z ≤ b2p ∧ w ≤ b1)
    (hw_k3 : (b0 = 3 ∧ e0 = 3) → w ≤ 3 * b1_0 + 3 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc)
    (hw_b0_2 : (b0 = 2 ∧ b2s < y) → w ≤ 2 * s0_B1)
    (htot_deg : 2 * (d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w) ≤ 17 * d)
    (hsp_851 : (d = 8 ∧ a0 = 5 ∧ b0 = 1 ∧ k2 = 0 ∧ t3 = 1 ∧ sl = 0 ∧ sc = 0 ∧ b1 = 2 ∧ eB1 = 1) →
      (w = 0 ∨ x + y ≤ 5 * b2s))
    (hdich_fn : 1 ≤ e0 →
      (∃ u_cnt eU : ℕ, u_cnt < b0 ∧
        e0 ≤ u_cnt * (b0 - u_cnt) + (b0 - u_cnt) * (b0 - u_cnt - 1) / 2 ∧
        ¬ (b2s = 6 ∧ b2p = 0) ∧
        e0 ≤ eU + (b0 - u_cnt) * (b0 - u_cnt - 1) / 2 ∧
        y ≤ u_cnt * b2s ∧ y + eU ≤ u_cnt * d ∧
        y + z + w + eU ≤ u_cnt * d + (b0 - u_cnt) * (b2p + b1) ∧
        ((b0 = 3 ∧ e0 = 2 ∧ u_cnt = 2) → (y ≤ b2s ∨ w ≤ 2 * b1))) ∨
      (¬ (b0 = 4 ∧ e0 = 6) ∧ 1 ≤ b2s ∧
        ∃ u1 u2 : ℕ, 2 ≤ u1 ∧ u1 + u2 ≤ b0 ∧
        e0 ≤ (b0 - u2) * (b0 - u2 - 1) / 2 + u2 * (b0 - u1 - u2) ∧
        (6 ≤ s1_A → b0 = 4 → u2 = 0) ∧
        (1 ≤ b0 - u1 - u2 → ¬ (b2s = 6 ∧ b2p = 0)) ∧
        y ≤ u1 + u2 * b2s) ∨
      (b0 = 4 ∧ e0 = 6 ∧ 2 ≤ y ∧ y ≤ b2s ∧
        ∃ g m1 : ℕ, 2 ≤ g ∧ g ≤ 4 ∧ 2 * g ≤ a0 ∧
        y ≤ g * (d - 3) ∧ m1 + 1 ≤ y ∧ m1 ≤ d - 3 ∧
        x + y * a0 + 2 * g * m1 ≤ b2s * a0 + m1 * a0 + 2 * y) ∨
      (¬ (b0 = 4 ∧ e0 = 6) ∧ 4 ≤ a0 ∧
        ((b0 = 3 ∧ e0 = 3 ∧ y ≤ 3) ∨
         (b0 = 4 ∧ 6 ≤ s1_A ∧ y ≤ 4) ∨
         (∃ p qv r k mx : ℕ,
           p + qv + r ≤ b2s ∧ 2 ≤ p + qv + r ∧ 1 ≤ p + r ∧ 1 ≤ qv + r ∧
           k = r + (if 0 < p then 1 else 0) + (if 0 < qv then 1 else 0) ∧
           2 ≤ k ∧ 2 * k ≤ a0 ∧ mx = max p (max qv 1) ∧
           x + (p + qv + r) * a0 + 2 * k * mx ≤ b2s * a0 + mx * a0 + 2 * (p + qv + r) ∧
           (b0 = 2 → y ≤ p + qv + r + r) ∧
           ((b0 = 3 ∧ e0 = 3) → 2 * y ≤ 3 * (p + qv + r + r)) ∧
           ((b0 = 4 ∧ 6 ≤ s1_A) → y ≤ 2 * (p + qv + r + r)) ∧
           y ≤ p + qv + r + r + (b0 - 2) * b2s)))) :
    d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  by_cases hd12 : 12 ≤ d
  · exact arith_d12_16 hd12 hd_hi hs0_le
      (by clear * - hA_sum hsl_lo hs0A; omega)
      (by clear * - hA_sum heA_eq; omega)
      hrem hx_lo hx_a0 (by clear * - heB_turan; omega)
  · by_cases hd9 : 9 ≤ d
    · exact arith_d9_11 hd9 (by clear * - hd12; omega) hA_sum hsl_lo hsl_hi heA_eq hs0A hs0_le hrem hb2_le hb2p_k2
        hB1_sum hb1sl_lo hb1sl_hi heB1_eq hs0B1 hB1_ind hB0_s0 hx_lo hx_a0 hx_degA0 hx_degA hxy
        (by clear * - heB_turan; omega) he0_turan hy_le hz_le hw_le
    · have hd_hi8 : d ≤ 8 := by clear * - hd9; omega
      by_cases htight : (d = 8 ∧ a0 = 5 ∧ b0 = 1) ∨
          (d = 7 ∧ a0 = 5 ∧ b0 = 1) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 2) ∨
          (d = 7 ∧ a0 = 3 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 4) ∨
          (d = 6 ∧ a0 = 3 ∧ b0 = 4) ∨ (d = 6 ∧ a0 = 3 ∧ b0 = 5) ∨
          (d = 6 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 4 ∧ b0 = 4) ∨
          (d = 6 ∧ a0 = 6 ∧ b0 = 2) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 4)
      · rcases htight with ⟨hd8, ha5, hb1⟩ | htight12
        · have he0_0 : e0 = 0 := by have := he0_turan; rw [hb1] at this; simpa [exC5] using this
          have hsp : (k2 = 0 ∧ t3 = 1 ∧ sl = 0 ∧ sc = 0 ∧ b1 = 2 ∧ eB1 = 1) → (w = 0 ∨ x + y ≤ 5 * b2s) :=
            fun ⟨h1, h2, h3, h4, h5, h6⟩ => hsp_851 ⟨hd8, ha5, hb1, h1, h2, h3, h4, h5, h6⟩
          exact arith_tight_8_5_1 hd8 ha5 hb1 hA_sum hsl_lo hsl_hi heA_eq hs0A hs1A hs2A hB0_s0 hs2_le
            hrem hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1_eq hs0B1 hs2B1 hB1_ind hB1_s2
            he0_0 hx_lo hx_a0 hx_degA0 hx_degA hxy hy_le hz_le hw_W1 hw_deg hyzw_deg heB_turan hsp
        · by_cases he0 : e0 = 0
          · obtain ⟨h0a, h0b, h0c⟩ := he0_zero he0
            exact arith_tight_e0_zero htight12 he0 hA_sum hsl_lo hsl_hi heA_eq hs0A hs1A hs2A
              hrem hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1_eq hs0B1 hs2B1 hB1_ind hB1_s2
              h0a h0b h0c hx_lo hx_a0 hx_degA0 hx_degA hxy hy_le hz_le hz_deg hw_W1 hw_deg
              hw_b0_2 hyzw_deg heB_turan htot_deg
          · have he0_pos1 : 1 ≤ e0 := Nat.pos_of_ne_zero he0
            have hb0_ge2 : 2 ≤ b0 := (he0_pos he0_pos1).1
            have htight11 : (d = 7 ∧ a0 = 4 ∧ b0 = 2) ∨
                (d = 7 ∧ a0 = 3 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 4) ∨
                (d = 6 ∧ a0 = 3 ∧ b0 = 4) ∨ (d = 6 ∧ a0 = 3 ∧ b0 = 5) ∨
                (d = 6 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 4 ∧ b0 = 4) ∨
                (d = 6 ∧ a0 = 6 ∧ b0 = 2) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 4) := by
              rcases htight12 with ⟨_, _, hb1⟩ | h
              · exact absurd hb0_ge2 (by rw [hb1]; decide)
              · exact h
            rcases hdich_fn he0_pos1 with
              ⟨u_cnt, eU, hu_lt, he0_u, hnot60, heU_lo, hy_u, hyU, hyzwU, hP3⟩ |
              ⟨hnotk4, hb2s_pos, u1, u2, hu1_lo, hu12_le, he0_u, hu2_min, hq_not60, hy_u⟩ |
              ⟨hb4, he6, hy_lo, hy_hi, g, m1, hg_lo, hg_hi, h2g, hy_gd, hm1_y, hm1_d, hx_k4⟩ |
              ⟨hnotk4, ha0_ge4, hBedge⟩
            · exact arith_tight_A1 htight11 hA_sum hsl_lo hsl_hi heA_eq hs0A hs1A hs2A
                hrem hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1_eq hs0B1 hs2B1 hB1_ind hB1_s2
                hB0_s0 he0_pos1 he0_turan he0_pos hx_lo hx_a0 hx_degA0 hx_degA hxy
                hy_le hz_le hz_deg hw_W1 hw_deg hzw_k4 hw_k3 hw_b0_2 hyzw_deg heB_turan htot_deg
                hu_lt he0_u hnot60 heU_lo hy_u hyU hyzwU hP3
            · exact arith_tight_A2 htight11 hA_sum hsl_lo hsl_hi heA_eq hs0A hs1A hs2A
                hrem hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1_eq hs0B1 hs2B1 hB1_ind hB1_s2
                hB0_s0 he0_pos1 he0_turan he0_pos hx_lo hx_a0 hx_degA0 hx_degA hxy
                hy_le hz_le hz_deg hw_W1 hw_deg hw_k3 hw_b0_2 hyzw_deg heB_turan htot_deg
                hnotk4 hb2s_pos hu1_lo hu12_le he0_u hu2_min hq_not60 hy_u
            · have htight_k4 : (d = 7 ∧ a0 = 4) ∨ (d = 6 ∧ a0 = 4) ∨ (d = 6 ∧ a0 = 6) := by
                rcases htight11 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
                  ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
                  ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
                · exact absurd hb4 (by rw [h3]; decide)
                · exact absurd hb4 (by rw [h3]; decide)
                · exact absurd hb4 (by rw [h3]; decide)
                · exact Or.inl ⟨h1, h2⟩
                · exfalso; clear * - hg_lo h2g h2; omega
                · exact absurd hb4 (by rw [h3]; decide)
                · exact absurd hb4 (by rw [h3]; decide)
                · exact Or.inr (Or.inl ⟨h1, h2⟩)
                · exact absurd hb4 (by rw [h3]; decide)
                · exact absurd hb4 (by rw [h3]; decide)
                · exact Or.inr (Or.inr ⟨h1, h2⟩)
              obtain ⟨_, hs06, hs16, hs27, _⟩ := he0_pos he0_pos1
              obtain ⟨hz_k4, hw_k4⟩ := hzw_k4 ⟨hb4, he6⟩
              exact arith_tight_BK4 htight_k4 hb4 he6 hA_sum hsl_lo hsl_hi heA_eq hs0A hs1A hs2A
                hs06 hs16 hs27 hrem hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1_eq hs0B1 hs2B1
                hB1_ind hB1_s2 hx_lo hx_a0 hx_degA0 hx_degA hxy hz_k4 hw_k4 hw_deg
                hyzw_deg heB_turan htot_deg hy_lo hy_hi hg_lo hg_hi h2g hy_gd hm1_y hm1_d hx_k4
            · have htight_be : (d = 7 ∧ a0 = 4 ∧ b0 = 2) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 4) ∨
                  (d = 6 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 4 ∧ b0 = 4) ∨
                  (d = 6 ∧ a0 = 6 ∧ b0 = 2) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 4) := by
                rcases htight11 with h | ⟨_, h2, _⟩ | h | h | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | h | h | h | h | h
                · exact Or.inl h
                · exact absurd ha0_ge4 (by rw [h2]; decide)
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
                · exact absurd ha0_ge4 (by rw [h2]; decide)
                · exact absurd ha0_ge4 (by rw [h2]; decide)
                · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
              exact arith_tight_Bedge htight_be hA_sum hsl_lo hsl_hi heA_eq hs0A hs1A hs2A
                hrem hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1_eq hs0B1 hs2B1 hB1_ind hB1_s2
                he0_pos1 he0_turan he0_pos hx_lo hx_a0 hx_degA0 hx_degA hxy
                hy_le hz_le hz_deg hw_W1 hw_deg hw_k3 hw_b0_2 hyzw_deg heB_turan htot_deg
                hnotk4 hBedge
      · exact arith_d678_simple hd_lo hd_hi8 htight hA_sum hsl_lo hsl_hi heA_eq hs0A hs1A hs2A
          hs0_le hs2_le hrem hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1_eq hs0B1 hB1_ind
          hB0_s0 he0_turan he0_zero he0_pos hx_lo hx_a0 hx_degA0 hx_degA hxy
          hy_le hz_le hz_deg hw_le hw_deg hyzw_deg heB_turan htot_deg

/-- Graph-to-arithmetic bridge with opaque partition sets (prevents kernel `Finset.filter` unfolding). -/
private theorem no_c5_from_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G)
    (halpha : ∀ I : Finset V, I.card = 8 → 1 ≤ edgeCount G I)
    (hthmA : ∀ S : Finset V, S.card = 9 → 3 ≤ edgeCount G S)
    (v : V) (d : ℕ) (hd_lo : 6 ≤ d) (hd_hi : d ≤ 16)
    (hdeg_le : ∀ u : V, G.degree u ≤ d)
    (htot_deg : 2 * edgeCount G Finset.univ ≤ 17 * d)
    (A B : Finset V) (hA_eq : A = G.neighborFinset v)
    (hAc : A.card = d) (hBc : B.card = 16 - d)
    (hv_notA : v ∉ A) (hv_notB : v ∉ B) (hAB_disj : Disjoint A B)
    (htot_split : edgeCount G Finset.univ = d + edgeCount G A + crossSum G A B + edgeCount G B)
    (a0 k2 t3 sl sc : ℕ) (A0 A2 A3 Asl Asc IA0 IA1 IA2 : Finset V)
    (hA0A : A0 ⊆ A) (hA2A : A2 ⊆ A) (hA3A : A3 ⊆ A) (hAslA : Asl ⊆ A) (hAscA : Asc ⊆ A)
    (hA0c : A0.card = a0) (hA2c : A2.card = 2 * k2) (hAslc : Asl.card = sl) (hAscc : Asc.card = sc)
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = d)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc) (heA_eq : edgeCount G A = k2 + 3 * t3 + sl)
    (hp0 : ∀ u ∈ A0, ∀ w ∈ A, ¬ G.Adj u w)
    (hp2 : ∀ u ∈ A2, ∃ w ∈ A2, w ≠ u ∧ G.Adj u w ∧ ∀ z ∈ A, G.Adj u z → z = w)
    (hp3 : ∀ u ∈ A3, ∃ x ∈ A3, ∃ y ∈ A3, x ≠ u ∧ y ≠ u ∧ x ≠ y ∧ G.Adj u x ∧ G.Adj u y ∧ G.Adj x y)
    (hpsc : ∀ u ∈ Asc, 2 ≤ (G.neighborFinset u ∩ A).card)
    (hpsl : ∀ u ∈ Asl, ∃ c ∈ Asc, G.Adj u c ∧ 2 ≤ (G.neighborFinset c ∩ A).card)
    (hApart : ∀ u ∈ A, u ∈ A0 ∨ u ∈ A2 ∨ u ∈ A3 ∨ u ∈ Asl ∨ u ∈ Asc)
    (hIA0A : IA0 ⊆ A) (hIA0c : IA0.card = a0 + k2 + t3 + sl) (hIA0e : edgeCount G IA0 = 0)
    (hIA1A : IA1 ⊆ A) (hIA1c : IA1.card = a0 + k2 + t3 + sl + min 1 (k2 + t3)) (hIA1e : edgeCount G IA1 ≤ 1)
    (hIA2A : IA2 ⊆ A) (hIA2c : IA2.card = a0 + k2 + t3 + sl + min 2 (k2 + t3)) (hIA2e : edgeCount G IA2 ≤ 2)
    (hs0_le : a0 + k2 + t3 + sl ≤ 7) (hs2_le : a0 + k2 + t3 + sl + min 2 (k2 + t3) ≤ 8)
    (B2 B1 B0 B2s B2p : Finset V)
    (hB2B : B2 ⊆ B) (hB1B : B1 ⊆ B) (hB0B : B0 ⊆ B)
    (hB2sB2 : B2s ⊆ B2) (hB2pB2 : B2p ⊆ B2) (hB2sB : B2s ⊆ B) (hB2pB : B2p ⊆ B)
    (hd_2s2p : Disjoint B2s B2p) (hu_2s2p : B2s ∪ B2p = B2)
    (hd_21 : Disjoint B2 B1) (hd_20 : Disjoint B2 B0) (hd_10 : Disjoint B1 B0)
    (hBpart : B2 ∪ (B1 ∪ B0) = B)
    (hB2_spec : ∀ b ∈ B2, 2 ≤ (G.neighborFinset b ∩ A).card)
    (hB1_spec : ∀ z ∈ B1, (G.neighborFinset z ∩ A).card = 1)
    (hB0_spec : ∀ u ∈ B0, (G.neighborFinset u ∩ A).card = 0)
    (hB2s_spec : ∀ b ∈ B2s, G.neighborFinset b ∩ A ⊆ A0)
    (hB2p_spec : ∀ b ∈ B2p, ¬ (G.neighborFinset b ∩ A ⊆ A0))
    (hB2c : B2.card = B2s.card + B2p.card)
    (hrem : B2s.card + B2p.card + B1.card + B0.card = 16 - d) :
    edgeCount G Finset.univ ≤ 45 := by
  have hA_adj : ∀ u ∈ A, G.Adj v u := fun u hu => (SimpleGraph.mem_neighborFinset G v u).mp (hA_eq ▸ hu)
  obtain ⟨hB2p_deg2, hB2p_k2_pos, hB2s_nbr_eq, hdeg2_B2s, heB2, hcB2B1, hB1_uniqA, hB1_sameA, hP4B1⟩ :=
    b2_b1_structural_props hfree hA_adj
      hv_notB hAB_disj hA0A hA2A hA3A hAslA hAscA hA2c hp2 hp3 hpsc hpsl hApart
      hB2B hB2_spec hB1B hB1_spec hB2sB2 hB2s_spec hB2pB2 hB2p_spec
  obtain ⟨b1_0, b1_k2, b1_t3, b1_sl, b1_sc, IB0, IB1, IB2,
    hB1_sum, hb1sl_lo, hb1sl_hi', heB1_eq,
    hIB0B1, hIB0c, hIB0e, hIB1B1, hIB1c, hIB1e, hIB2B1, hIB2c, hIB2e,
    hw_W1, hw_W2, hw_W3⟩ :=
    b1_profile_with_bounds hfree (hAB_disj.mono_right hB0B) B1 (hAB_disj.mono_right hB1B) hd_10.symm
      hP4B1 hB1_uniqA hB1_sameA
  have hb1sl_hi : b1_sl ≤ 16 * b1_sc :=
    hb1sl_hi'.trans (Nat.mul_le_mul_right b1_sc (by clear * - hrem; omega))
  let s0_A := a0 + k2 + t3 + sl
  let s1_A := s0_A + min 1 (k2 + t3)
  let s2_A := s0_A + min 2 (k2 + t3)
  let s0_B1 := b1_0 + b1_k2 + b1_t3 + b1_sl
  let s2_B1 := s0_B1 + min 2 (b1_k2 + b1_t3)
  have hcross_AB : crossSum G A B = crossSum G B2s A0 + 2 * B2p.card + B1.card := by
    rw [crossSum_comm, ← hBpart,
      crossSum_union_left G (Finset.disjoint_union_right.mpr ⟨hd_21, hd_20⟩),
      crossSum_union_left G hd_10, ← hu_2s2p, crossSum_union_left G hd_2s2p]
    have hx_eq : crossSum G B2s A = crossSum G B2s A0 :=
      Finset.sum_congr rfl fun b hb => by rw [hB2s_nbr_eq b hb]
    have h2p_eq : crossSum G B2p A = 2 * B2p.card := by
      unfold crossSum; rw [Finset.sum_congr rfl hB2p_deg2]; simp [mul_comm]
    have h1_eq : crossSum G B1 A = B1.card := by
      unfold crossSum
      rw [Finset.sum_congr rfl hB1_spec, Finset.sum_const, smul_eq_mul, mul_one]
    have h0_eq : crossSum G B0 A = 0 := Finset.sum_eq_zero hB0_spec
    rw [hx_eq, h2p_eq, h1_eq, h0_eq, add_zero, add_assoc]
  have heB_eq : edgeCount G B = edgeCount G B0 + edgeCount G B1 +
      crossSum G B0 B2s + crossSum G B0 B2p + crossSum G B0 B1 := by
    rw [← hBpart, edgeCount_union G (Finset.disjoint_union_right.mpr ⟨hd_21, hd_20⟩),
      edgeCount_union G hd_10, heB2, crossSum_union_right G hd_10, hcB2B1, zero_add, zero_add,
      crossSum_comm G B2 B0, ← hu_2s2p, crossSum_union_right G hd_2s2p, crossSum_comm G B1 B0]
    ring
  have htot_eq : edgeCount G Finset.univ = d + edgeCount G A + 2 * B2p.card + B1.card +
      crossSum G B2s A0 + edgeCount G B0 + edgeCount G B1 +
      crossSum G B0 B2s + crossSum G B0 B2p + crossSum G B0 B1 := by
    rw [htot_split, hcross_AB, heB_eq]; ring
  have hB1_ind : 1 + B2s.card + B2p.card + s0_B1 ≤ 7 := by
    let S := insert v (B2 ∪ IB0)
    have hdisj : Disjoint B2 IB0 := hd_21.mono_right hIB0B1
    have hv_not : v ∉ B2 ∪ IB0 := by
      simp only [Finset.mem_union, not_or]
      exact ⟨fun h => hv_notB (hB2B h), fun h => hv_notB (hB1B (hIB0B1 h))⟩
    have hSc : S.card = 1 + B2s.card + B2p.card + s0_B1 := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj, hB2c, hIB0c]
      dsimp only [s0_B1]; ring
    have hSe : edgeCount G S = 0 := by
      dsimp only [S]
      rw [edgeCount_insert G hv_not, edgeCount_union G hdisj, heB2, hIB0e]
      have hc0 : crossSum G B2 IB0 = 0 :=
        Nat.eq_zero_of_le_zero ((crossSum_mono_right G hIB0B1).trans hcB2B1.le)
      have hv0 : (G.neighborFinset v ∩ (B2 ∪ IB0)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro u hu; have hu' := Finset.mem_inter.mp hu
        have huA : u ∈ A := hA_eq.symm ▸ hu'.1
        have huB : u ∈ B := by
          rw [Finset.mem_union] at hu'
          rcases hu'.2 with h | h; exact hB2B h; exact hB1B (hIB0B1 h)
        exact Finset.disjoint_left.mp hAB_disj huA huB
      rw [hc0, hv0]
    by_contra hgt; push Not at hgt
    obtain ⟨T, _, hTc, hTe⟩ := exists_card_eq_edgeCount_le (G := G) (S := S) (k := 8) (by clear * - hSc hgt; omega)
    have := halpha T hTc; clear * - hSe hTe this; omega
  have hB1_s2 : 1 + B2s.card + B2p.card + s2_B1 ≤ 8 := by
    let S := insert v (B2 ∪ IB2)
    have hdisj : Disjoint B2 IB2 := hd_21.mono_right hIB2B1
    have hv_not : v ∉ B2 ∪ IB2 := by
      simp only [Finset.mem_union, not_or]
      exact ⟨fun h => hv_notB (hB2B h), fun h => hv_notB (hB1B (hIB2B1 h))⟩
    have hSc : S.card = 1 + B2s.card + B2p.card + s2_B1 := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj, hB2c, hIB2c]
      dsimp only [s2_B1, s0_B1]; ring
    have hSe : edgeCount G S ≤ 2 := by
      dsimp only [S]
      rw [edgeCount_insert G hv_not, edgeCount_union G hdisj, heB2]
      have hc0 : crossSum G B2 IB2 = 0 :=
        Nat.eq_zero_of_le_zero ((crossSum_mono_right G hIB2B1).trans hcB2B1.le)
      have hv0 : (G.neighborFinset v ∩ (B2 ∪ IB2)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro u hu; have hu' := Finset.mem_inter.mp hu
        have huA : u ∈ A := hA_eq.symm ▸ hu'.1
        have huB : u ∈ B := by
          rw [Finset.mem_union] at hu'
          rcases hu'.2 with h | h; exact hB2B h; exact hB1B (hIB2B1 h)
        exact Finset.disjoint_left.mp hAB_disj huA huB
      rw [hc0, hv0, zero_add, add_zero, add_zero]; exact hIB2e
    by_contra hgt; push Not at hgt
    obtain ⟨T, _, hTc, hTe⟩ := exists_card_eq_edgeCount_le (G := G) (S := S) (k := 9) (by clear * - hSc hgt; omega)
    have := hthmA T hTc; clear * - hSe hTe this; omega
  have hb2_le : B2s.card + B2p.card ≤ 6 := by clear * - hB1_ind; omega
  have hb2p_k2 : B2p.card ≤ 6 * k2 := by
    by_cases h0 : B2p.card = 0
    · rw [h0]; exact Nat.zero_le _
    · have := hB2p_k2_pos (Nat.pos_of_ne_zero h0); clear * - hb2_le this; omega
  have hno_AB0 : ∀ a ∈ A, ∀ u ∈ B0, ¬ G.Adj a u := by
    intro a ha u hu hau
    have h0 : (G.neighborFinset u ∩ A).card = 0 := hB0_spec u hu
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h0
    exact h0 a (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u a).mpr hau.symm, ha⟩)
  have hcross_AB0 : ∀ S1 ⊆ A, ∀ S2 ⊆ B0, crossSum G S1 S2 = 0 := fun S1 h1 S2 h2 =>
    (crossSum_eq_zero_iff G S1 S2).mpr fun a ha u hu => hno_AB0 a (h1 ha) u (h2 hu)
  have hdisj_AB0 : ∀ S1 ⊆ A, ∀ S2 ⊆ B0, Disjoint S1 S2 := fun S1 h1 S2 h2 =>
    (hAB_disj.mono_right hB0B).mono h1 h2
  obtain ⟨hB0_s0, he0_zero, hmindeg2_4, he0_pos⟩ :=
    b0_independence_bounds (s0_A := s0_A) (s1_A := s1_A) (s2_A := s2_A)
      hfree halpha hthmA hdisj_AB0 hcross_AB0
      hIA0A hIA0c hIA0e hIA1A hIA1c hIA1e hIA2A hIA2c hIA2e hs0_le
  have hno_empty_B2_6 : B2s.card = 6 → B2p.card = 0 → ∀ u ∈ B0, 0 < (G.neighborFinset u ∩ B2s).card := by
    intro h6 _ u hu
    by_contra hnot
    have hu0 : (G.neighborFinset u ∩ B2s).card = 0 := Nat.eq_zero_of_not_pos hnot
    have hu_notB2s : u ∉ B2s := fun h => Finset.disjoint_right.mp (hd_20.mono_left hB2sB2) hu h
    have hv_notuB2s : v ∉ insert u B2s := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hv_notB (h ▸ hB0B hu), fun h => hv_notB (hB2sB h)⟩
    let S := insert v (insert u B2s)
    have hSc : S.card = 8 := by
      dsimp only [S]; rw [Finset.card_insert_of_notMem hv_notuB2s, Finset.card_insert_of_notMem hu_notB2s, h6]
    have hSe : edgeCount G S = 0 := by
      dsimp only [S]
      rw [edgeCount_insert G hv_notuB2s, edgeCount_insert G hu_notB2s, hu0]
      have he2s : edgeCount G B2s = 0 := Nat.eq_zero_of_le_zero ((edgeCount_mono G hB2sB2).trans heB2.le)
      have hv0 : (G.neighborFinset v ∩ insert u B2s).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro t ht; have ht' := Finset.mem_inter.mp ht
        simp only [Finset.mem_insert] at ht'
        have htB : t ∈ B := by rcases ht'.2 with rfl | h; exact hB0B hu; exact hB2sB h
        exact Finset.disjoint_left.mp hAB_disj (hA_eq.symm ▸ ht'.1) htB
      rw [he2s, hv0]
    have := halpha S hSc; rw [hSe] at this; exact absurd this (by decide)
  have hx_lo : 2 * B2s.card ≤ crossSum G B2s A0 := by
    unfold crossSum
    calc 2 * B2s.card = ∑ _b ∈ B2s, 2 := by simp [mul_comm]
      _ ≤ ∑ b ∈ B2s, (G.neighborFinset b ∩ A0).card := Finset.sum_le_sum hdeg2_B2s
  have hx_a0 : crossSum G B2s A0 ≤ a0 * B2s.card := by
    rw [crossSum_comm, ← hA0c]; exact crossSum_le_mul G A0 B2s
  have hx_degA0 : crossSum G B2s A0 ≤ a0 * (d - 1) := by
    rw [crossSum_comm, ← hA0c]; unfold crossSum
    have h1 : ∀ a ∈ A0, (G.neighborFinset a ∩ B2s).card + 1 ≤ d := by
      intro a ha
      have hva : G.Adj a v := (hA_adj a (hA0A ha)).symm
      have hv_not : v ∉ G.neighborFinset a ∩ B2s := fun h => hv_notB (hB2sB (Finset.mem_inter.mp h).2)
      have hsub : insert v (G.neighborFinset a ∩ B2s) ⊆ G.neighborFinset a :=
        Finset.insert_subset ((SimpleGraph.mem_neighborFinset G a v).mpr hva) Finset.inter_subset_left
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hv_not, SimpleGraph.card_neighborFinset_eq_degree] at hle
      exact hle.trans (hdeg_le a)
    calc ∑ a ∈ A0, (G.neighborFinset a ∩ B2s).card
        ≤ ∑ _a ∈ A0, (d - 1) := Finset.sum_le_sum fun a ha => Nat.le_sub_of_add_le (h1 a ha)
      _ = A0.card * (d - 1) := by simp
  have hx_degA : crossSum G B2s A0 + 2 * edgeCount G A + 2 * B2p.card + B1.card ≤ d * (d - 1) := by
    have h1 : ∀ a ∈ A, (G.neighborFinset a ∩ A).card + (G.neighborFinset a ∩ B).card + 1 ≤ d := by
      intro a ha
      have hva : G.Adj a v := (hA_adj a ha).symm
      have hv_not : v ∉ (G.neighborFinset a ∩ A) ∪ (G.neighborFinset a ∩ B) := by
        simp only [Finset.mem_union, Finset.mem_inter, not_or]
        exact ⟨fun h => hv_notA h.2, fun h => hv_notB h.2⟩
      have hd : Disjoint (G.neighborFinset a ∩ A) (G.neighborFinset a ∩ B) :=
        hAB_disj.mono Finset.inter_subset_right Finset.inter_subset_right
      have hsub : insert v ((G.neighborFinset a ∩ A) ∪ (G.neighborFinset a ∩ B)) ⊆ G.neighborFinset a :=
        Finset.insert_subset ((SimpleGraph.mem_neighborFinset G a v).mpr hva)
          (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hd,
        SimpleGraph.card_neighborFinset_eq_degree] at hle
      exact hle.trans (hdeg_le a)
    have hsum : degSum G A + crossSum G A B ≤ d * (d - 1) := by
      unfold degSum crossSum
      rw [← Finset.sum_add_distrib]
      calc ∑ a ∈ A, ((G.neighborFinset a ∩ A).card + (G.neighborFinset a ∩ B).card)
          ≤ ∑ _a ∈ A, (d - 1) := Finset.sum_le_sum fun a ha => Nat.le_sub_of_add_le (h1 a ha)
        _ = d * (d - 1) := by simp [hAc]
    have h2e := two_mul_edgeCount G A
    rw [hcross_AB, ← h2e] at hsum; clear * - hsum; omega
  have hxy : crossSum G B2s A0 + crossSum G B0 B2s ≤ B2s.card * d := by
    rw [crossSum_comm G B0 B2s]; unfold crossSum
    rw [← Finset.sum_add_distrib]
    calc ∑ b ∈ B2s, ((G.neighborFinset b ∩ A0).card + (G.neighborFinset b ∩ B0).card)
        ≤ ∑ _b ∈ B2s, d := Finset.sum_le_sum fun b _ => by
          have hd : Disjoint (G.neighborFinset b ∩ A0) (G.neighborFinset b ∩ B0) :=
            (hAB_disj.mono hA0A hB0B).mono Finset.inter_subset_right Finset.inter_subset_right
          have hsub : (G.neighborFinset b ∩ A0) ∪ (G.neighborFinset b ∩ B0) ⊆ G.neighborFinset b :=
            Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hd, SimpleGraph.card_neighborFinset_eq_degree] at hle
          exact hle.trans (hdeg_le b)
      _ = B2s.card * d := by simp
  have hy_le : crossSum G B0 B2s ≤ B0.card * B2s.card := crossSum_le_mul G B0 B2s
  have hz_le : crossSum G B0 B2p ≤ B0.card * B2p.card := crossSum_le_mul G B0 B2p
  have hw_le : crossSum G B0 B1 ≤ B0.card * B1.card := crossSum_le_mul G B0 B1
  have hz_deg : crossSum G B0 B2p ≤ B2p.card * (d - 2) := by
    rw [crossSum_comm]; unfold crossSum
    calc ∑ b ∈ B2p, (G.neighborFinset b ∩ B0).card
        ≤ ∑ _b ∈ B2p, (d - 2) := Finset.sum_le_sum fun b hb => by
          have hd : Disjoint (G.neighborFinset b ∩ A) (G.neighborFinset b ∩ B0) :=
            (hAB_disj.mono_right hB0B).mono Finset.inter_subset_right Finset.inter_subset_right
          have hsub : (G.neighborFinset b ∩ A) ∪ (G.neighborFinset b ∩ B0) ⊆ G.neighborFinset b :=
            Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hd, hB2p_deg2 b hb, SimpleGraph.card_neighborFinset_eq_degree] at hle
          have hle' := hle.trans (hdeg_le b)
          exact Nat.le_sub_of_add_le (by rw [add_comm]; exact hle')
      _ = B2p.card * (d - 2) := by simp
  have hw_deg : crossSum G B0 B1 + B1.card + 2 * edgeCount G B1 ≤ B1.card * d := by
    have h2e := two_mul_edgeCount G B1
    have hsum : crossSum G B1 B0 + degSum G B1 + B1.card ≤ B1.card * d := by
      unfold crossSum degSum
      have h1 : ∑ u ∈ B1, ((G.neighborFinset u ∩ B0).card + (G.neighborFinset u ∩ B1).card + 1) ≤ B1.card * d := by
        calc ∑ u ∈ B1, ((G.neighborFinset u ∩ B0).card + (G.neighborFinset u ∩ B1).card + 1)
            ≤ ∑ _u ∈ B1, d := Finset.sum_le_sum fun u hu => by
              have hu1 : (G.neighborFinset u ∩ A).card = 1 := hB1_spec u hu
              have hd1 : Disjoint (G.neighborFinset u ∩ B0) (G.neighborFinset u ∩ B1) :=
                hd_10.symm.mono Finset.inter_subset_right Finset.inter_subset_right
              have hd2 : Disjoint ((G.neighborFinset u ∩ B0) ∪ (G.neighborFinset u ∩ B1)) (G.neighborFinset u ∩ A) :=
                Finset.disjoint_union_left.mpr
                  ⟨(hAB_disj.mono_right hB0B).symm.mono Finset.inter_subset_right Finset.inter_subset_right,
                   (hAB_disj.mono_right hB1B).symm.mono Finset.inter_subset_right Finset.inter_subset_right⟩
              have hsub : ((G.neighborFinset u ∩ B0) ∪ (G.neighborFinset u ∩ B1)) ∪ (G.neighborFinset u ∩ A) ⊆ G.neighborFinset u :=
                Finset.union_subset (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left) Finset.inter_subset_left
              have hle := Finset.card_le_card hsub
              rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hu1,
                SimpleGraph.card_neighborFinset_eq_degree] at hle
              exact hle.trans (hdeg_le u)
          _ = B1.card * d := by simp
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
      exact h1
    rw [crossSum_comm G B0 B1]; rw [← h2e] at hsum; clear * - hsum; omega
  have hdeg_B0 : ∀ u ∈ B0,
      (G.neighborFinset u ∩ B0).card + (G.neighborFinset u ∩ B2s).card +
        (G.neighborFinset u ∩ B2p).card + (G.neighborFinset u ∩ B1).card ≤ d := by
    intro u _
    have hd_0_2s : Disjoint (G.neighborFinset u ∩ B0) (G.neighborFinset u ∩ B2s) :=
      (hd_20.mono_left hB2sB2).symm.mono Finset.inter_subset_right Finset.inter_subset_right
    have hd_02s_2p : Disjoint ((G.neighborFinset u ∩ B0) ∪ (G.neighborFinset u ∩ B2s)) (G.neighborFinset u ∩ B2p) :=
      Finset.disjoint_union_left.mpr
        ⟨(hd_20.mono_left hB2pB2).symm.mono Finset.inter_subset_right Finset.inter_subset_right,
         hd_2s2p.mono Finset.inter_subset_right Finset.inter_subset_right⟩
    have hd_all_1 : Disjoint (((G.neighborFinset u ∩ B0) ∪ (G.neighborFinset u ∩ B2s)) ∪ (G.neighborFinset u ∩ B2p))
        (G.neighborFinset u ∩ B1) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨hd_10.symm.mono Finset.inter_subset_right Finset.inter_subset_right,
           (hd_21.mono_left hB2sB2).mono Finset.inter_subset_right Finset.inter_subset_right⟩,
         (hd_21.mono_left hB2pB2).mono Finset.inter_subset_right Finset.inter_subset_right⟩
    have hsub : (((G.neighborFinset u ∩ B0) ∪ (G.neighborFinset u ∩ B2s)) ∪ (G.neighborFinset u ∩ B2p)) ∪
        (G.neighborFinset u ∩ B1) ⊆ G.neighborFinset u :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
        Finset.inter_subset_left) Finset.inter_subset_left
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd_all_1, Finset.card_union_of_disjoint hd_02s_2p,
      Finset.card_union_of_disjoint hd_0_2s, SimpleGraph.card_neighborFinset_eq_degree] at hle
    exact hle.trans (hdeg_le u)
  have hyzw_deg : crossSum G B0 B2s + crossSum G B0 B2p + crossSum G B0 B1 + 2 * edgeCount G B0 ≤ B0.card * d := by
    have h2e := two_mul_edgeCount G B0
    have hsum : degSum G B0 + crossSum G B0 B2s + crossSum G B0 B2p + crossSum G B0 B1 ≤ B0.card * d := by
      unfold degSum crossSum
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      calc ∑ u ∈ B0, (((G.neighborFinset u ∩ B0).card + (G.neighborFinset u ∩ B2s).card) +
              (G.neighborFinset u ∩ B2p).card + (G.neighborFinset u ∩ B1).card)
          ≤ ∑ _u ∈ B0, d := Finset.sum_le_sum hdeg_B0
        _ = B0.card * d := by simp
    rw [← h2e] at hsum; clear * - hsum; omega
  have heB_turan : crossSum G B0 B2s + crossSum G B0 B2p + crossSum G B0 B1 + edgeCount G B0 + edgeCount G B1 ≤ exC5 (16 - d) := by
    have h := ex_c5_le hfree B (by rw [hBc]; clear * - hd_lo; omega)
    rw [hBc, heB_eq] at h; clear * - h; omega
  have he0_turan : edgeCount G B0 ≤ exC5 B0.card :=
    ex_c5_le hfree B0 (by clear * - hrem hd_lo; omega)
  have hzw_k4 : (B0.card = 4 ∧ edgeCount G B0 = 6) → crossSum G B0 B2p ≤ B2p.card ∧ crossSum G B0 B1 ≤ B1.card := by
    rintro ⟨hb4, he6⟩
    have hcliq : IsCliqueOn G B0 := clique_of_two_mul_edgeCount_eq G (by rw [hb4, he6])
    constructor
    · rw [crossSum_comm]; unfold crossSum
      calc ∑ b ∈ B2p, (G.neighborFinset b ∩ B0).card
          ≤ ∑ _b ∈ B2p, 1 := Finset.sum_le_sum fun b hb =>
            k4_ext_le_one hfree hb4 hcliq (fun h => Finset.disjoint_left.mp (hd_20.mono_left hB2pB2) hb h)
        _ = B2p.card := by simp
    · rw [crossSum_comm]; unfold crossSum
      calc ∑ u ∈ B1, (G.neighborFinset u ∩ B0).card
          ≤ ∑ _u ∈ B1, 1 := Finset.sum_le_sum fun u hu =>
            k4_ext_le_one hfree hb4 hcliq (fun h => Finset.disjoint_left.mp hd_10 hu h)
        _ = B1.card := by simp
  have hw_k3 : (B0.card = 3 ∧ edgeCount G B0 = 3) →
      crossSum G B0 B1 ≤ 3 * b1_0 + 3 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc := by
    rintro ⟨hb3, he3⟩
    exact hw_W2 ⟨hb3, clique_of_two_mul_edgeCount_eq G (by rw [hb3, he3])⟩
  have hw_b0_2 : (B0.card = 2 ∧ B2s.card < crossSum G B0 B2s) → crossSum G B0 B1 ≤ 2 * s0_B1 := by
    rintro ⟨hb2, hygt⟩
    have hex_bs : ∃ bs ∈ B2s, 2 ≤ (G.neighborFinset bs ∩ B0).card := by
      by_contra hall; push Not at hall
      have hle : crossSum G B0 B2s ≤ B2s.card := by
        rw [crossSum_comm]; unfold crossSum
        calc ∑ b ∈ B2s, (G.neighborFinset b ∩ B0).card
            ≤ ∑ _b ∈ B2s, 1 := Finset.sum_le_sum fun b hb => Nat.lt_succ_iff.mp (hall b hb)
          _ = B2s.card := by simp
      exact absurd hle (not_le_of_gt hygt)
    obtain ⟨bs, hbs, hdeg2⟩ := hex_bs
    have heq : G.neighborFinset bs ∩ B0 = B0 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hb2.symm ▸ hdeg2)
    refine hw_W3 ⟨hb2, bs, fun h => Finset.disjoint_left.mp (hd_20.mono_left hB2sB2) hbs h,
      fun h => Finset.disjoint_left.mp (hd_21.mono_left hB2sB2) hbs h, fun u hu => ?_⟩
    have : u ∈ G.neighborFinset bs ∩ B0 := by rw [heq]; exact hu
    exact ((SimpleGraph.mem_neighborFinset G bs u).mp (Finset.mem_inter.mp this).1).symm
  have hsp_851 : (d = 8 ∧ a0 = 5 ∧ B0.card = 1 ∧ k2 = 0 ∧ t3 = 1 ∧ sl = 0 ∧ sc = 0 ∧
      B1.card = 2 ∧ edgeCount G B1 = 1) →
      (crossSum G B0 B1 = 0 ∨ crossSum G B2s A0 + crossSum G B0 B2s ≤ 5 * B2s.card) := by
    rintro ⟨_, ha5, hb1, hk2_0, _, hsl_0, hsc_0, hb1_2, heB1_1⟩
    exact tight_8_5_1_special hfree hthmA hAB_disj hd_10 hd_20 hd_21
      hB0B hB1B hB2sB2 hB2sB hA0A hA3A
      (hA0c.trans ha5) (by rw [hA2c, hk2_0]) (hAslc.trans hsl_0) (hAscc.trans hsc_0)
      hp0 hp3 hApart hB1_uniqA hB1_sameA hB1_spec hb1 hb1_2 heB1_1
  have hdich_fn : 1 ≤ edgeCount G B0 →
      (∃ u_cnt eU : ℕ, u_cnt < B0.card ∧
        edgeCount G B0 ≤ u_cnt * (B0.card - u_cnt) + (B0.card - u_cnt) * (B0.card - u_cnt - 1) / 2 ∧
        ¬ (B2s.card = 6 ∧ B2p.card = 0) ∧
        edgeCount G B0 ≤ eU + (B0.card - u_cnt) * (B0.card - u_cnt - 1) / 2 ∧
        crossSum G B0 B2s ≤ u_cnt * B2s.card ∧ crossSum G B0 B2s + eU ≤ u_cnt * d ∧
        crossSum G B0 B2s + crossSum G B0 B2p + crossSum G B0 B1 + eU ≤ u_cnt * d + (B0.card - u_cnt) * (B2p.card + B1.card) ∧
        ((B0.card = 3 ∧ edgeCount G B0 = 2 ∧ u_cnt = 2) → (crossSum G B0 B2s ≤ B2s.card ∨ crossSum G B0 B1 ≤ 2 * B1.card))) ∨
      (¬ (B0.card = 4 ∧ edgeCount G B0 = 6) ∧ 1 ≤ B2s.card ∧
        ∃ u1 u2 : ℕ, 2 ≤ u1 ∧ u1 + u2 ≤ B0.card ∧
        edgeCount G B0 ≤ (B0.card - u2) * (B0.card - u2 - 1) / 2 + u2 * (B0.card - u1 - u2) ∧
        (6 ≤ s1_A → B0.card = 4 → u2 = 0) ∧
        (1 ≤ B0.card - u1 - u2 → ¬ (B2s.card = 6 ∧ B2p.card = 0)) ∧
        crossSum G B0 B2s ≤ u1 + u2 * B2s.card) ∨
      (B0.card = 4 ∧ edgeCount G B0 = 6 ∧ 2 ≤ crossSum G B0 B2s ∧ crossSum G B0 B2s ≤ B2s.card ∧
        ∃ g m1 : ℕ, 2 ≤ g ∧ g ≤ 4 ∧ 2 * g ≤ a0 ∧
        crossSum G B0 B2s ≤ g * (d - 3) ∧ m1 + 1 ≤ crossSum G B0 B2s ∧ m1 ≤ d - 3 ∧
        crossSum G B2s A0 + crossSum G B0 B2s * a0 + 2 * g * m1 ≤ B2s.card * a0 + m1 * a0 + 2 * crossSum G B0 B2s) ∨
      (¬ (B0.card = 4 ∧ edgeCount G B0 = 6) ∧ 4 ≤ a0 ∧
        ((B0.card = 3 ∧ edgeCount G B0 = 3 ∧ crossSum G B0 B2s ≤ 3) ∨
         (B0.card = 4 ∧ 6 ≤ s1_A ∧ crossSum G B0 B2s ≤ 4) ∨
         (∃ p qv r k mx : ℕ,
           p + qv + r ≤ B2s.card ∧ 2 ≤ p + qv + r ∧ 1 ≤ p + r ∧ 1 ≤ qv + r ∧
           k = r + (if 0 < p then 1 else 0) + (if 0 < qv then 1 else 0) ∧
           2 ≤ k ∧ 2 * k ≤ a0 ∧ mx = max p (max qv 1) ∧
           crossSum G B2s A0 + (p + qv + r) * a0 + 2 * k * mx ≤ B2s.card * a0 + mx * a0 + 2 * (p + qv + r) ∧
           (B0.card = 2 → crossSum G B0 B2s ≤ p + qv + r + r) ∧
           ((B0.card = 3 ∧ edgeCount G B0 = 3) → 2 * crossSum G B0 B2s ≤ 3 * (p + qv + r + r)) ∧
           ((B0.card = 4 ∧ 6 ≤ s1_A) → crossSum G B0 B2s ≤ 2 * (p + qv + r + r)) ∧
           crossSum G B0 B2s ≤ p + qv + r + r + (B0.card - 2) * B2s.card))) := fun he0_pos1 => by
    have hd := b0_structure_dichotomy hfree
      (hd_20.mono_left hB2sB2).symm (hd_20.mono_left hB2pB2).symm hd_10.symm
      (hd_21.mono_left hB2sB2) (hAB_disj.mono hA0A hB2sB).symm (hAB_disj.mono hA0A hB0B).symm
      hdeg_B0 hdeg2_B2s hno_empty_B2_6 (6 ≤ s1_A) hmindeg2_4 he0_pos1
    dsimp only at hd
    rw [hA0c] at hd
    exact hd
  rw [htot_eq]
  rw [htot_eq] at htot_deg
  exact @no_c5_arith_dispatch d a0 k2 t3 sl sc (edgeCount G A) s0_A s1_A s2_A
    B2s.card B2p.card B1.card B0.card b1_0 b1_k2 b1_t3 b1_sl b1_sc
    (edgeCount G B1) s0_B1 s2_B1 (edgeCount G B0)
    (crossSum G B2s A0) (crossSum G B0 B2s) (crossSum G B0 B2p) (crossSum G B0 B1)
    hd_lo hd_hi hA_sum hsl_lo hsl_hi heA_eq rfl rfl rfl hs0_le hs2_le
    hrem hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1_eq rfl rfl hB1_ind hB1_s2
    hB0_s0 he0_zero he0_pos hx_lo hx_a0 hx_degA0 hx_degA hxy hy_le hz_le hw_le
    hz_deg hw_W1 hw_deg hyzw_deg heB_turan he0_turan hzw_k4 hw_k3 hw_b0_2
    htot_deg hsp_851 hdich_fn

/-- Theorem B: every `C_5`-free graph `G` on `Fin 17` with `α(G) ≤ 7` and `e(S) ≥ 3` on every
9-vertex subset `S` has at most 45 edges. -/
private theorem no_c5_free_fin17_ge_46 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 17)
    (hfree : ¬ cycleGraph 5 ⊑ G)
    (halpha : ∀ I : Finset V, I.card = 8 → 1 ≤ edgeCount G I)
    (hthmA : ∀ S : Finset V, S.card = 9 → 3 ≤ edgeCount G S) :
    edgeCount G Finset.univ ≤ 45 := by
  have huniv_ne : (Finset.univ : Finset V).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ, hV]; omega)
  obtain ⟨v, _, hmax_deg⟩ := Finset.univ.exists_max_image (fun u => G.degree u) huniv_ne
  let d := G.degree v
  have hdeg_le : ∀ u : V, G.degree u ≤ d := fun u => hmax_deg u (Finset.mem_univ u)
  have htot_deg : 2 * edgeCount G Finset.univ ≤ 17 * d := by
    rw [two_mul_edgeCount]; unfold degSum
    calc ∑ u : V, (G.neighborFinset u ∩ Finset.univ).card
        = ∑ u : V, G.degree u :=
          Finset.sum_congr rfl fun u _ => by rw [Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ ∑ _u : V, d := Finset.sum_le_sum fun u _ => hdeg_le u
      _ = 17 * d := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, hV]
  by_cases hd5 : d ≤ 5
  · omega
  have hd_lo : 6 ≤ d := by omega
  have hd_hi : d ≤ 16 := by
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun u hu =>
      Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v u).mp hu)).symm, Finset.mem_univ u⟩
    have := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, hV] at this
    exact this
  let A := G.neighborFinset v
  let B := (Finset.univ.erase v) \ A
  have hAc : A.card = d := SimpleGraph.card_neighborFinset_eq_degree G v
  have hv_notA : v ∉ A := by simp [A]
  have hv_notB : v ∉ B := fun h => Finset.notMem_erase v Finset.univ (Finset.sdiff_subset h)
  have hAB_disj : Disjoint A B := Finset.disjoint_sdiff
  have hA_sub_er : A ⊆ Finset.univ.erase v := fun u hu =>
    Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v u).mp hu)).symm, Finset.mem_univ u⟩
  have hBc : B.card = 16 - d := by
    rw [Finset.card_sdiff_of_subset hA_sub_er, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, hV, hAc]
  have huniv_eq : insert v (A ∪ B) = Finset.univ := by
    ext u; simp only [Finset.mem_insert, Finset.mem_union, B, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ]
    by_cases huv : u = v
    · simp [huv]
    · by_cases huA : u ∈ A <;> simp [huv, huA]
  have hv_notAB : v ∉ A ∪ B := by simp [hv_notA, hv_notB]
  have hv_nbr_AB : (G.neighborFinset v ∩ (A ∪ B)).card = d := by
    have heq : G.neighborFinset v ∩ (A ∪ B) = A := by
      ext u; simp only [A, Finset.mem_inter, Finset.mem_union]
      exact ⟨fun h => h.1, fun h => ⟨h, Or.inl h⟩⟩
    rw [heq, hAc]
  have htot_split : edgeCount G Finset.univ = d + edgeCount G A + crossSum G A B + edgeCount G B := by
    rw [← huniv_eq, edgeCount_insert G hv_notAB, edgeCount_union G hAB_disj, hv_nbr_AB]
    ring
  have hP4A : P4FreeOn G A := p4_free_of_neighbor hfree v
  obtain ⟨a0, k2, t3, sl, sc, A0, A2, A3, Asl, Asc, IA0, IA1, IA2,
    hA0A, hA2A, hA3A, hAslA, hAscA,
    hA0c, hA2c, _hA3c, hAslc, hAscc, hA_sum, hsl_lo, hsl_hi', heA_eq,
    hp0, hp2, hp3, hpsc, hpsl, hApart,
    hIA0A, hIA0c, hIA0e, hIA1A, hIA1c, hIA1e, hIA2A, hIA2c, hIA2e⟩ := p4_free_profile A hP4A
  rw [hAc] at hA_sum hsl_hi'
  have hsl_hi : sl ≤ 16 * sc := hsl_hi'.trans (Nat.mul_le_mul_right sc hd_hi)
  have hs0_le : a0 + k2 + t3 + sl ≤ 7 := by
    by_contra hgt; push Not at hgt
    obtain ⟨T, _, hTc, hTe⟩ := exists_card_eq_edgeCount_le (G := G) (S := IA0) (k := 8) (by clear * - hIA0c hgt; omega)
    have := halpha T hTc; clear * - hIA0e hTe this; omega
  have hs2_le : a0 + k2 + t3 + sl + min 2 (k2 + t3) ≤ 8 := by
    by_contra hgt; push Not at hgt
    obtain ⟨T, _, hTc, hTe⟩ := exists_card_eq_edgeCount_le (G := G) (S := IA2) (k := 9) (by clear * - hIA2c hgt; omega)
    have := hthmA T hTc; clear * - hIA2e hTe this; omega
  let B2 := B.filter (fun b => 2 ≤ (G.neighborFinset b ∩ A).card)
  let B1 := B.filter (fun b => (G.neighborFinset b ∩ A).card = 1)
  let B0 := B.filter (fun b => (G.neighborFinset b ∩ A).card = 0)
  let B2s := B2.filter (fun b => G.neighborFinset b ∩ A ⊆ A0)
  let B2p := B2 \ B2s
  have hB2B : B2 ⊆ B := Finset.filter_subset _ B
  have hB1B : B1 ⊆ B := Finset.filter_subset _ B
  have hB0B : B0 ⊆ B := Finset.filter_subset _ B
  have hB2sB2 : B2s ⊆ B2 := Finset.filter_subset _ B2
  have hB2pB2 : B2p ⊆ B2 := Finset.sdiff_subset
  have hB2sB : B2s ⊆ B := hB2sB2.trans hB2B
  have hB2pB : B2p ⊆ B := hB2pB2.trans hB2B
  have hd_2s2p : Disjoint B2s B2p := Finset.disjoint_sdiff
  have hu_2s2p : B2s ∪ B2p = B2 := Finset.union_sdiff_of_subset hB2sB2
  have hd_21 : Disjoint B2 B1 := by
    rw [Finset.disjoint_left]; intro b h2 h1
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h1).2; omega
  have hd_20 : Disjoint B2 B0 := by
    rw [Finset.disjoint_left]; intro b h2 h0
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h0).2; omega
  have hd_10 : Disjoint B1 B0 := by
    rw [Finset.disjoint_left]; intro b h1 h0
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h0).2; omega
  have hBpart : B2 ∪ (B1 ∪ B0) = B := by
    ext b; simp only [B2, B1, B0, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hb
      rcases (show 2 ≤ (G.neighborFinset b ∩ A).card ∨ (G.neighborFinset b ∩ A).card = 1 ∨
          (G.neighborFinset b ∩ A).card = 0 by omega) with h | h | h
      · exact Or.inl ⟨hb, h⟩
      · exact Or.inr (Or.inl ⟨hb, h⟩)
      · exact Or.inr (Or.inr ⟨hb, h⟩)
  have hB2c : B2.card = B2s.card + B2p.card := by rw [← hu_2s2p, Finset.card_union_of_disjoint hd_2s2p]
  have hrem : B2s.card + B2p.card + B1.card + B0.card = 16 - d := by
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd_21, hd_20⟩)
    have h2 := Finset.card_union_of_disjoint hd_10
    rw [hBpart, hBc, hB2c] at h1; omega
  exact no_c5_from_partition G hfree halpha hthmA v d hd_lo hd_hi hdeg_le htot_deg
    A B rfl hAc hBc hv_notA hv_notB hAB_disj htot_split
    a0 k2 t3 sl sc A0 A2 A3 Asl Asc IA0 IA1 IA2
    hA0A hA2A hA3A hAslA hAscA hA0c hA2c hAslc hAscc hA_sum hsl_lo hsl_hi heA_eq
    hp0 hp2 hp3 hpsc hpsl hApart
    hIA0A hIA0c hIA0e hIA1A hIA1c hIA1e hIA2A hIA2c hIA2e hs0_le hs2_le
    B2 B1 B0 B2s B2p hB2B hB1B hB0B hB2sB2 hB2pB2 hB2sB hB2pB
    hd_2s2p hu_2s2p hd_21 hd_20 hd_10 hBpart
    (fun b hb => (Finset.mem_filter.mp hb).2)
    (fun z hz => (Finset.mem_filter.mp hz).2)
    (fun u hu => (Finset.mem_filter.mp hu).2)
    (fun b hb => (Finset.mem_filter.mp hb).2)
    (fun b hb h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨hB2pB2 hb, h⟩))
    hB2c hrem

/-- Main Ramsey theorem `R(C_5; 3) ≤ 17`. -/
private theorem ramsey_c5_17 :
    ∀ c : Fin 3 → SimpleGraph (Fin 17),
      (⊤ : SimpleGraph (Fin 17)).IsEdgeColouring c → ∃ i, cycleGraph 5 ⊑ c i := by
  intro c hc
  haveI : ∀ i : Fin 3, DecidableRel (c i).Adj := fun i => Classical.decRel (c i).Adj
  by_contra hno
  have hno' : ∀ i : Fin 3, ¬ cycleGraph 5 ⊑ c i := fun i hi => hno ⟨i, hi⟩
  have hcov_all : ∀ u v : Fin 17, u ≠ v → (c 0).Adj u v ∨ (c 1).Adj u v ∨ (c 2).Adj u v := by
    intro u v huv
    have h : (⊤ : SimpleGraph (Fin 17)).Adj u v := (SimpleGraph.top_adj u v).mpr huv
    rw [hc.1, SimpleGraph.iSup_adj] at h
    rcases h with ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  have hcover_deg : ∀ v : Fin 17, 16 ≤ ∑ i : Fin 3, (c i).degree v := by
    intro v
    have hsub : (Finset.univ.erase v : Finset (Fin 17)) ⊆
        Finset.univ.biUnion (fun i : Fin 3 => (c i).neighborFinset v) := by
      intro u hu
      have hne : v ≠ u := (Finset.ne_of_mem_erase hu).symm
      have hadj : ∃ i : Fin 3, (c i).Adj v u := by
        apply SimpleGraph.iSup_adj.mp
        rw [← hc.1]
        exact (SimpleGraph.top_adj v u).mpr hne
      rcases hadj with ⟨i, hi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (SimpleGraph.mem_neighborFinset (c i) v u).mpr hi⟩
    have hcard : 16 ≤ (Finset.univ.biUnion (fun i : Fin 3 => (c i).neighborFinset v)).card := by
      have h16 : (Finset.univ.erase v : Finset (Fin 17)).card = 16 := by simp
      rw [← h16]
      exact Finset.card_le_card hsub
    calc 16 ≤ (Finset.univ.biUnion (fun i : Fin 3 => (c i).neighborFinset v)).card := hcard
      _ ≤ ∑ i : Fin 3, ((c i).neighborFinset v).card := Finset.card_biUnion_le
      _ = ∑ i : Fin 3, (c i).degree v :=
        Finset.sum_congr rfl fun i _ => SimpleGraph.card_neighborFinset_eq_degree _ _
  have htot : 272 ≤ ∑ i : Fin 3, ∑ v : Fin 17, (c i).degree v := by
    rw [Finset.sum_comm]
    calc 272 = ∑ _v : Fin 17, 16 := by decide
      _ ≤ ∑ v : Fin 17, ∑ i : Fin 3, (c i).degree v := Finset.sum_le_sum fun v _ => hcover_deg v
  have hex : ∃ i : Fin 3, 91 ≤ ∑ v : Fin 17, (c i).degree v := by
    by_contra hall
    push Not at hall
    have hlt : ∑ i : Fin 3, ∑ v : Fin 17, (c i).degree v ≤ ∑ _i : Fin 3, 90 :=
      Finset.sum_le_sum fun i _ => by have := hall i; omega
    have h270 : ∑ _i : Fin 3, 90 = 270 := by decide
    omega
  rcases hex with ⟨i, hi⟩
  have hedge46 : 46 ≤ edgeCount (c i) Finset.univ := by
    have h2 := two_mul_edgeCount (c i) Finset.univ
    unfold degSum at h2
    have hdeg_eq : ∑ u : Fin 17, ((c i).neighborFinset u ∩ Finset.univ).card =
        ∑ v : Fin 17, (c i).degree v :=
      Finset.sum_congr rfl fun u _ => by rw [Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]
    omega
  have hkill_color : ∀ (i0 i1 i2 : Fin 3),
      (∀ u v : Fin 17, u ≠ v → (c i0).Adj u v ∨ (c i1).Adj u v ∨ (c i2).Adj u v) →
      46 ≤ edgeCount (c i0) Finset.univ → False := by
    intro i0 i1 i2 hcov_ijk hge46
    have halpha : ∀ I : Finset (Fin 17), I.card = 8 → 1 ≤ edgeCount (c i0) I := fun I hIc =>
      alpha_le_seven_k17 (hno' i0) (hno' i1) (hno' i2) hcov_ijk hIc
    have hthmA : ∀ S : Finset (Fin 17), S.card = 9 → 3 ≤ edgeCount (c i0) S := fun S hSc =>
      k9_minus_le2_edges_ramsey (hno' i0) (hno' i1) (hno' i2) hcov_ijk hSc
    have hle45 := no_c5_free_fin17_ge_46 (c i0) (Fintype.card_fin 17) (hno' i0) halpha hthmA
    omega
  fin_cases i
  · exact hkill_color 0 1 2 hcov_all hedge46
  · exact hkill_color 1 0 2 (fun u v huv => by
      rcases hcov_all u v huv with h0 | h1 | h2
      · exact Or.inr (Or.inl h0)
      · exact Or.inl h1
      · exact Or.inr (Or.inr h2)) hedge46
  · exact hkill_color 2 0 1 (fun u v huv => by
      rcases hcov_all u v huv with h0 | h1 | h2
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr h1)
      · exact Or.inl h2) hedge46

end Erdos556C5

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H2_R1.H1 :=
  Erdos556C5.ramsey_c5_17
