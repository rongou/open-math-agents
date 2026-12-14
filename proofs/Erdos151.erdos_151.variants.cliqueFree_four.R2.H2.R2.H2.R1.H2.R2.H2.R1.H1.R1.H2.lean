import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases

/-!
Erdős 151, threshold fifteen in the pure-triangle case.

An independent set of size fifteen is impossible in the 73-vertex Ramsey
witness of M. Kolodyazhny. Its closed numerical certificate is checked below
using vertex branches, degree-one and degree-two reductions, and edge covers.

For orders 74 to 76, use the pure-triangle counting setup from the parent
reduction. Swapping the center of a two-neighbor block out of a neighborhood
strengthens the local incidence estimate. Summing it contradicts the triangle
lower bound from the averaging premise.
-/


section

open Finset SimpleGraph
open scoped BigOperators Classical

namespace Threshold15

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/217517
-- The following helpers are from the merged parent reduction by hkalodner.
lemma transversal_of_free {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : Finset (Fin n))
    (hTri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hLone : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) :
    cliqueTransversalNumber G ≤ n - S.card := by
  have htrans : G.IsCliqueTransversal Sᶜ := by
    intro K ⟨hMax, hCard⟩
    by_contra hnone
    push Not at hnone
    have hKS : K ⊆ S := fun v hv => by
      have := hnone v hv
      simpa using this
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < K.card)
    have hG_ab : G.Adj a b := hMax.prop ha hb hab
    by_cases hK2 : K.card = 2
    · obtain ⟨z, hza, hzb⟩ := hLone a (hKS ha) b (hKS hb) hG_ab
      have hKeq : K = {a, b} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [hK2, card_pair hab]
      have hzK : z ∉ K := by
        rw [hKeq]
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hza.ne, hzb.ne⟩
      have hcl : G.IsClique ((insert z K : Finset (Fin n)) : Set (Fin n)) := by
        rw [hKeq]
        intro x hx y hy hxy
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hza
        · exact hzb
        · exact hza.symm
        · exact absurd rfl hxy
        · exact hG_ab
        · exact hzb.symm
        · exact hG_ab.symm
        · exact absurd rfl hxy
      have hle := hMax.le_of_ge hcl (subset_insert z K)
      exact hzK (hle (mem_insert_self z K))
    · have hK3 : 3 ≤ K.card := by omega
      have hpos : 0 < ((K.erase a).erase b).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha]
        omega
      obtain ⟨c, hc⟩ := card_pos.mp hpos
      have hcb : c ≠ b := (mem_erase.mp hc).1
      have hca : c ≠ a := (mem_erase.mp (mem_erase.mp hc).2).1
      have hcK : c ∈ K := (mem_erase.mp (mem_erase.mp hc).2).2
      exact hTri a (hKS ha) b (hKS hb) c (hKS hcK)
        ⟨hG_ab, hMax.prop ha hcK hca.symm, hMax.prop hb hcK hcb.symm⟩
  refine Nat.sInf_le ⟨Sᶜ, htrans, ?_⟩
  simp [card_compl, Fintype.card_fin]


lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ hp hnp => hnp hp))]
  congr 1
  ext x
  simp only [mem_union, mem_filter]
  tauto

lemma sum_filter_adj_even {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) :
    Even (∑ v ∈ S, (S.filter (G.Adj v)).card) := by
  let P := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
  have hcard : ∑ v ∈ S, (S.filter (G.Adj v)).card = P.card := by
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.card_filter]
  rw [hcard]
  let P1 := P.filter (fun p => p.1.val < p.2.val)
  let P2 := P.filter (fun p => p.2.val < p.1.val)
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (mem_filter.mp hp1).2
    have h2 := (mem_filter.mp hp2).2
    omega
  have hunion : P1 ∪ P2 = P := by
    ext p
    simp only [P1, P2, mem_union, mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      have hadj : G.Adj p.1 p.2 := (mem_filter.mp hp).2
      have hne : p.1.val ≠ p.2.val := fun h => hadj.ne (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
  have hbij : P1.card = P2.card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [P1, P2, P, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂; simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, by simp⟩
      simp only [P1, P2, P, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hbij]
  exact ⟨P2.card, rfl⟩

lemma no_tri_of_adj_cliqueFree4 {m : ℕ} {G : SimpleGraph (Fin m)}
    (h4 : G.CliqueFree 4) (v : Fin m) {S : Finset (Fin m)}
    (hS : ∀ x ∈ S, G.Adj v x) :
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  intro a ha b hb c hc ⟨hab, hac, hbc⟩
  have hva := hS a ha
  have hvb := hS b hb
  have hvc := hS c hc
  apply h4 {v, a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hva
    · exact hvb
    · exact hvc
    · exact hva.symm
    · exact absurd rfl hxy
    · exact hab
    · exact hac
    · exact hvb.symm
    · exact hab.symm
    · exact absurd rfl hxy
    · exact hbc
    · exact hvc.symm
    · exact hac.symm
    · exact hbc.symm
    · exact absurd rfl hxy
  · rw [card_insert_of_notMem (by simp [hva.ne, hvb.ne, hvc.ne]),
      card_insert_of_notMem (by simp [hab.ne, hac.ne]), card_pair hbc.ne]

lemma ramsey_4_1 {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m))
    (hS : 1 ≤ S.card) :
    ∃ I ⊆ S, I.card = 1 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  refine ⟨{v}, singleton_subset_iff.mpr hv, card_singleton v, ?_⟩
  intro a ha b hb
  rw [mem_singleton.mp ha, mem_singleton.mp hb]
  exact G.loopless.irrefl _

lemma ramsey_4_2 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
    (S : Finset (Fin m)) (hS : 4 ≤ S.card) :
    ∃ I ⊆ S, I.card = 2 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  by_contra hno
  push Not at hno
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
  apply h4 T
  refine ⟨?_, hTcard⟩
  intro a ha b hb hab
  by_contra hna
  have hsub : ({a, b} : Finset (Fin m)) ⊆ S := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hTS ha
    · exact hTS hb
  obtain ⟨x, hx, y, hy, hxy⟩ := hno {a, b} hsub (card_pair hab)
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact G.loopless.irrefl _ hxy
  · exact hna hxy
  · exact hna hxy.symm
  · exact G.loopless.irrefl _ hxy

lemma ramsey_3_3 {m : ℕ} {G : SimpleGraph (Fin m)} (S : Finset (Fin m))
    (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hS : 6 ≤ S.card) :
    ∃ I ⊆ S, I.card = 3 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_not, card_erase_of_mem hv]
  by_cases hN : 3 ≤ N.card
  · obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN
    refine ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIcard, ?_⟩
    intro a ha b hb hab
    have haN := mem_filter.mp (hIN ha)
    have hbN := mem_filter.mp (hIN hb)
    exact h3 v hv a (mem_of_mem_erase haN.1) b (mem_of_mem_erase hbN.1) ⟨haN.2, hbN.2, hab⟩
  · have hM : 3 ≤ M.card := by omega
    by_cases hne : ∃ a ∈ M, ∃ b ∈ M, a ≠ b ∧ ¬ G.Adj a b
    · obtain ⟨a, ha, b, hb, hab, hnab⟩ := hne
      have haM := mem_filter.mp ha
      have hbM := mem_filter.mp hb
      have hva : v ≠ a := (mem_erase.mp haM.1).1.symm
      have hvb : v ≠ b := (mem_erase.mp hbM.1).1.symm
      refine ⟨{v, a, b}, ?_, ?_, ?_⟩
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hv
        · exact mem_of_mem_erase haM.1
        · exact mem_of_mem_erase hbM.1
      · rw [card_insert_of_notMem (by simp [hva, hvb]), card_pair hab]
      · intro x hx y hy hxy
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact G.loopless.irrefl _ hxy
        · exact haM.2 hxy
        · exact hbM.2 hxy
        · exact haM.2 hxy.symm
        · exact G.loopless.irrefl _ hxy
        · exact hnab hxy
        · exact hbM.2 hxy.symm
        · exact hnab hxy.symm
        · exact G.loopless.irrefl _ hxy
    · push Not at hne
      obtain ⟨T, hTM, hTcard⟩ := Finset.exists_subset_card_eq hM
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :
          ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem ha]; omega : 0 < (T.erase a).card)
        obtain ⟨c, hc⟩ := Finset.card_pos.mp
          (by rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega : 0 < ((T.erase a).erase b).card)
        exact ⟨a, ha, b, mem_of_mem_erase hb, c, mem_of_mem_erase (mem_of_mem_erase hc),
          (mem_erase.mp hb).1.symm, (mem_erase.mp (mem_of_mem_erase hc)).1.symm,
          (mem_erase.mp hc).1.symm⟩
      have haM := hTM ha; have hbM := hTM hb; have hcM := hTM hc
      exact (h3 a (mem_of_mem_erase (mem_filter.mp haM).1)
        b (mem_of_mem_erase (mem_filter.mp hbM).1)
        c (mem_of_mem_erase (mem_filter.mp hcM).1)
        ⟨hne a haM b hbM hab, hne a haM c hcM hac, hne b hbM c hcM hbc⟩).elim

lemma ramsey_4_3 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
    (S : Finset (Fin m)) (hS : 9 ≤ S.card) :
    ∃ I ⊆ S, I.card = 3 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  by_cases hdeg6 : ∃ v ∈ S, 6 ≤ (S.filter (G.Adj v)).card
  · obtain ⟨v, _, hN6⟩ := hdeg6
    let N := S.filter (G.Adj v)
    obtain ⟨I, hIN, hIcard, hIind⟩ := ramsey_3_3 N
      (no_tri_of_adj_cliqueFree4 h4 v (fun x hx => (mem_filter.mp hx).2)) hN6
    exact ⟨I, hIN.trans (filter_subset _ _), hIcard, hIind⟩
  · push Not at hdeg6
    have hex : ∃ v ∈ S, 4 ≤ ((S.erase v).filter (fun u => ¬ G.Adj v u)).card := by
      by_cases h10 : 10 ≤ S.card
      · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hlt := hdeg6 v hv
        have hNle : ((S.erase v).filter (G.Adj v)).card ≤ (S.filter (G.Adj v)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (erase_subset _ _))
        have hNM : ((S.erase v).filter (G.Adj v)).card +
            ((S.erase v).filter (fun u => ¬ G.Adj v u)).card = S.card - 1 := by
          rw [card_filter_add_not, card_erase_of_mem hv]
        exact ⟨v, hv, by omega⟩
      · have hS9 : S.card = 9 := by omega
        by_contra hno
        push Not at hno
        have hall5 : ∀ v ∈ S, (S.filter (G.Adj v)).card = 5 := by
          intro v hv
          have hlt := hdeg6 v hv
          have hM := hno v hv
          have hNeq : (S.erase v).filter (G.Adj v) = S.filter (G.Adj v) := by
            ext u
            simp only [mem_filter, mem_erase]
            exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
          have hNM : ((S.erase v).filter (G.Adj v)).card +
              ((S.erase v).filter (fun u => ¬ G.Adj v u)).card = S.card - 1 := by
            rw [card_filter_add_not, card_erase_of_mem hv]
          rw [hNeq] at hNM
          omega
        have hsum : ∑ v ∈ S, (S.filter (G.Adj v)).card = 45 := by
          rw [Finset.sum_congr rfl hall5, Finset.sum_const, smul_eq_mul, hS9]
        obtain ⟨k, hk⟩ := sum_filter_adj_even G S
        omega
    obtain ⟨v, hv, hM4⟩ := hex
    let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_4_2 h4 M hM4
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans ((filter_subset _ _).trans (erase_subset _ _))),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

lemma ramsey_3_4 {m : ℕ} {G : SimpleGraph (Fin m)} (S : Finset (Fin m))
    (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hS : 9 ≤ S.card) :
    ∃ I ⊆ S, I.card = 4 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  by_cases hdeg4 : ∃ v ∈ S, 4 ≤ (S.filter (G.Adj v)).card
  · obtain ⟨v, hv, hN4⟩ := hdeg4
    let N := S.filter (G.Adj v)
    obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN4
    refine ⟨I, hIN.trans (filter_subset _ _), hIcard, ?_⟩
    intro a ha b hb hab
    have haN := mem_filter.mp (hIN ha)
    have hbN := mem_filter.mp (hIN hb)
    exact h3 v hv a haN.1 b hbN.1 ⟨haN.2, hbN.2, hab⟩
  · push Not at hdeg4
    have hex : ∃ v ∈ S, 6 ≤ ((S.erase v).filter (fun u => ¬ G.Adj v u)).card := by
      by_cases h10 : 10 ≤ S.card
      · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hlt := hdeg4 v hv
        have hNle : ((S.erase v).filter (G.Adj v)).card ≤ (S.filter (G.Adj v)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (erase_subset _ _))
        have hNM : ((S.erase v).filter (G.Adj v)).card +
            ((S.erase v).filter (fun u => ¬ G.Adj v u)).card = S.card - 1 := by
          rw [card_filter_add_not, card_erase_of_mem hv]
        exact ⟨v, hv, by omega⟩
      · have hS9 : S.card = 9 := by omega
        by_contra hno
        push Not at hno
        have hall3 : ∀ v ∈ S, (S.filter (G.Adj v)).card = 3 := by
          intro v hv
          have hlt := hdeg4 v hv
          have hM := hno v hv
          have hNeq : (S.erase v).filter (G.Adj v) = S.filter (G.Adj v) := by
            ext u
            simp only [mem_filter, mem_erase]
            exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
          have hNM : ((S.erase v).filter (G.Adj v)).card +
              ((S.erase v).filter (fun u => ¬ G.Adj v u)).card = S.card - 1 := by
            rw [card_filter_add_not, card_erase_of_mem hv]
          rw [hNeq] at hNM
          omega
        have hsum : ∑ v ∈ S, (S.filter (G.Adj v)).card = 27 := by
          rw [Finset.sum_congr rfl hall3, Finset.sum_const, smul_eq_mul, hS9]
        obtain ⟨k, hk⟩ := sum_filter_adj_even G S
        omega
    obtain ⟨v, hv, hM6⟩ := hex
    let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
    have hMsub : M ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_3_3 M
      (fun a ha b hb c hc => h3 a (hMsub ha) b (hMsub hb) c (hMsub hc)) hM6
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans hMsub),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

lemma ramsey_4_4 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
    (S : Finset (Fin m)) (hS : 18 ≤ S.card) :
    ∃ I ⊆ S, I.card = 4 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_not, card_erase_of_mem hv]
  by_cases hN9 : 9 ≤ N.card
  · obtain ⟨I, hIN, hIcard, hIind⟩ := ramsey_3_4 N
      (no_tri_of_adj_cliqueFree4 h4 v (fun x hx => (mem_filter.mp hx).2)) hN9
    exact ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIcard, hIind⟩
  · have hM9 : 9 ≤ M.card := by omega
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_4_3 h4 M hM9
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans ((filter_subset _ _).trans (erase_subset _ _))),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

lemma mantel_ordered_edges {m : ℕ} (G : SimpleGraph (Fin m)) (N : Finset (Fin m))
    (h3 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) :
    2 * (∑ a ∈ N, (N.filter (G.Adj a)).card) ≤ N.card ^ 2 := by
  let d : Fin m → ℕ := fun a => (N.filter (G.Adj a)).card
  let E : ℕ := ∑ a ∈ N, d a
  by_cases hE0 : E = 0
  · simp only [E, d] at hE0 ⊢; omega
  have hpair : ∀ a ∈ N, ∀ b ∈ N.filter (G.Adj a), d a + d b ≤ N.card := by
    intro a ha b hb
    have hbN := (mem_filter.mp hb).1
    have hab := (mem_filter.mp hb).2
    have hdisj : Disjoint (N.filter (G.Adj a)) (N.filter (G.Adj b)) := by
      rw [Finset.disjoint_left]
      intro c hca hcb
      exact h3 a ha b hbN c (mem_filter.mp hca).1 ⟨hab, (mem_filter.mp hca).2, (mem_filter.mp hcb).2⟩
    have hunion : N.filter (G.Adj a) ∪ N.filter (G.Adj b) ⊆ N :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    calc d a + d b
        = (N.filter (G.Adj a) ∪ N.filter (G.Adj b)).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ N.card := Finset.card_le_card hunion
  have hsum_pair : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), (d a + d b) ≤ E * N.card := by
    calc ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), (d a + d b)
        ≤ ∑ a ∈ N, ∑ _b ∈ N.filter (G.Adj a), N.card :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hpair a ha b hb
      _ = ∑ a ∈ N, d a * N.card := by
          apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_const, smul_eq_mul]
      _ = E * N.card := by rw [← Finset.sum_mul]
  have hsum_eq : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), (d a + d b) = 2 * ∑ a ∈ N, d a ^ 2 := by
    have h1 : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), d a = ∑ a ∈ N, d a ^ 2 := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_const, smul_eq_mul, sq]
    have h2 : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), d b = ∑ a ∈ N, d a ^ 2 := by
      trans (∑ a ∈ N, ∑ b ∈ N, if G.Adj a b then d b else 0)
      · apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_filter]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        have hsym : (∑ a ∈ N, if G.Adj a b then d b else 0) =
            ∑ a ∈ N.filter (G.Adj b), d b := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro a _
          by_cases h : G.Adj a b
          · simp [h, h.symm]
          · have h' : ¬ G.Adj b a := fun hba => h hba.symm
            simp [h, h']
        rw [hsym, Finset.sum_const, smul_eq_mul, sq]
    simp_rw [Finset.sum_add_distrib]
    rw [h1, h2, two_mul]
  have hcs : E ^ 2 ≤ N.card * ∑ a ∈ N, d a ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ a ∈ N, ∑ b ∈ N, ((d a : ℤ) - (d b : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ a ∈ N, ∑ b ∈ N, ((d a : ℤ) - (d b : ℤ)) ^ 2 =
        2 * (N.card : ℤ) * (∑ a ∈ N, (d a : ℤ) ^ 2) - 2 * (∑ a ∈ N, (d a : ℤ)) ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.mul_sum]
      ring
    have hle : (∑ a ∈ N, (d a : ℤ)) ^ 2 ≤ (N.card : ℤ) * ∑ a ∈ N, (d a : ℤ) ^ 2 := by linarith
    exact_mod_cast hle
  have hmul : 2 * E ^ 2 ≤ N.card ^ 2 * E := by
    calc 2 * E ^ 2
        ≤ 2 * (N.card * ∑ a ∈ N, d a ^ 2) := Nat.mul_le_mul_left 2 hcs
      _ = N.card * (2 * ∑ a ∈ N, d a ^ 2) := by ring
      _ ≤ N.card * (E * N.card) := Nat.mul_le_mul_left N.card (hsum_eq ▸ hsum_pair)
      _ = N.card ^ 2 * E := by ring
  have hEpos : 0 < E := Nat.pos_of_ne_zero hE0
  exact Nat.le_of_mul_le_mul_right (by linarith [sq E] : 2 * E * E ≤ N.card ^ 2 * E) hEpos


lemma sum_link_ordered_edges_eq_six_tri {m : ℕ} (G : SimpleGraph (Fin m)) :
    ∑ w : Fin m, ∑ a ∈ univ.filter (G.Adj w),
      ((univ.filter (G.Adj w)).filter (G.Adj a)).card =
    6 * (G.cliqueFinset 3).card := by
  let P := (univ ×ˢ univ ×ˢ univ : Finset (Fin m × Fin m × Fin m)).filter
    (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2)
  have hLHS : ∑ w : Fin m, ∑ a ∈ univ.filter (G.Adj w),
      ((univ.filter (G.Adj w)).filter (G.Adj a)).card = P.card := by
    rw [Finset.card_filter, Finset.sum_product]
    simp_rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro w _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro a _
    by_cases hwa : G.Adj w a
    · simp only [hwa, ↓reduceIte, true_and]
      rw [Finset.card_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro b _
      by_cases hwb : G.Adj w b <;> by_cases hab : G.Adj a b <;> simp [hwb, hab]
    · simp [hwa]
  rw [hLHS]
  let f : Fin m × Fin m × Fin m → Finset (Fin m) := fun t => {t.1, t.2.1, t.2.2}
  have hf : ∀ t ∈ P, f t ∈ G.cliqueFinset 3 := by
    intro t ht
    obtain ⟨h12, h13, h23⟩ := (mem_filter.mp ht).2
    rw [mem_cliqueFinset_iff]
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [f, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact h12
      · exact h13
      · exact h12.symm
      · exact absurd rfl hxy
      · exact h23
      · exact h13.symm
      · exact h23.symm
      · exact absurd rfl hxy
    · simp only [f]
      rw [card_insert_of_notMem (by simp [h12.ne, h13.ne]), card_pair h23.ne]
  have hfiber : ∀ T ∈ G.cliqueFinset 3, (P.filter (fun t => f t = T)).card = 6 := by
    intro T hT
    obtain ⟨hTcl, hTcard⟩ := mem_cliqueFinset_iff.mp hT
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :
        ∃ a b c : Fin m, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a, b, c} := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem ha]; omega : 0 < (T.erase a).card)
      obtain ⟨c, hc⟩ := Finset.card_pos.mp
        (by rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega : 0 < ((T.erase a).erase b).card)
      have hba : b ≠ a := (mem_erase.mp hb).1
      have hcb : c ≠ b := (mem_erase.mp hc).1
      have hca : c ≠ a := (mem_erase.mp (mem_of_mem_erase hc)).1
      refine ⟨a, b, c, hba.symm, hca.symm, hcb.symm, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        by_contra hnot
        have hx' : x ∈ ((T.erase a).erase b).erase c := by
          simp only [mem_erase, mem_insert, mem_singleton, not_or] at hnot ⊢
          exact ⟨hnot.2.2, hnot.2.1, hnot.1, hx⟩
        have hpos : 0 < (((T.erase a).erase b).erase c).card := Finset.card_pos.mpr ⟨x, hx'⟩
        rw [card_erase_of_mem hc, card_erase_of_mem hb, card_erase_of_mem ha, hTcard] at hpos
        omega
      · rw [card_insert_of_notMem (by simp [hba.symm, hca.symm]), card_pair hcb.symm, hTcard]
    have h_ab : G.Adj a b := hTcl (by simp) (by simp) hab
    have h_ac : G.Adj a c := hTcl (by simp) (by simp) hac
    have h_bc : G.Adj b c := hTcl (by simp) (by simp) hbc
    let S6 : Finset (Fin m × Fin m × Fin m) :=
      {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
    have hEq : P.filter (fun t => f t = {a, b, c}) = S6 := by
      ext ⟨x, y, z⟩
      simp only [S6, P, f, mem_filter, mem_product, mem_univ, true_and,
        mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hxy, hxz, hyz⟩, hset⟩
        have hx : x ∈ ({a, b, c} : Finset (Fin m)) := hset ▸ by simp
        have hy : y ∈ ({a, b, c} : Finset (Fin m)) := hset ▸ by simp
        have hz : z ∈ ({a, b, c} : Finset (Fin m)) := hset ▸ by simp
        simp only [mem_insert, mem_singleton] at hx hy hz
        rcases hx with rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hxy.ne
        | exact absurd rfl hxz.ne
        | exact absurd rfl hyz.ne
        | simp
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨⟨h_ab, h_ac, h_bc⟩, by ext u; simp⟩
        · exact ⟨⟨h_ac, h_ab, h_bc.symm⟩, by ext u; simp; tauto⟩
        · exact ⟨⟨h_ab.symm, h_bc, h_ac⟩, by ext u; simp; tauto⟩
        · exact ⟨⟨h_bc, h_ab.symm, h_ac.symm⟩, by ext u; simp; tauto⟩
        · exact ⟨⟨h_ac.symm, h_bc.symm, h_ab⟩, by ext u; simp; tauto⟩
        · exact ⟨⟨h_bc.symm, h_ac.symm, h_ab.symm⟩, by ext u; simp; tauto⟩
    rw [hEq]
    simp only [S6]
    rw [card_insert_of_notMem (by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]),
      card_insert_of_notMem (by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]),
      card_insert_of_notMem (by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]),
      card_insert_of_notMem (by simp [hab, hbc, hac.symm, hbc.symm]),
      card_pair (by simp [hab])]
  rw [Finset.card_eq_sum_card_fiberwise hf]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]


lemma ramsey_3_5 {m : ℕ} {G : SimpleGraph (Fin m)}
    (S : Finset (Fin m))
    (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hS : 14 ≤ S.card) :
    ∃ I ⊆ S, I.card = 5 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_not, card_erase_of_mem hv]
  by_cases hN5 : 5 ≤ N.card
  · obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN5
    refine ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIcard, ?_⟩
    intro a ha b hb hab
    have ha' := mem_filter.mp (hIN ha)
    have hb' := mem_filter.mp (hIN hb)
    exact h3 v hv a (mem_of_mem_erase ha'.1) b (mem_of_mem_erase hb'.1) ⟨ha'.2, hb'.2, hab⟩
  · have hM9 : 9 ≤ M.card := by omega
    have hMsub : M ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_3_4 M
      (fun a ha b hb c hc => h3 a (hMsub ha) b (hMsub hb) c (hMsub hc)) hM9
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans hMsub),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

lemma ramsey_4_5 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
    (S : Finset (Fin m)) (hS : 32 ≤ S.card) :
    ∃ I ⊆ S, I.card = 5 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_not, card_erase_of_mem hv]
  by_cases hN14 : 14 ≤ N.card
  · obtain ⟨I, hIN, hIcard, hIind⟩ := ramsey_3_5 N
      (no_tri_of_adj_cliqueFree4 h4 v (fun x hx => (mem_filter.mp hx).2)) hN14
    exact ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIcard, hIind⟩
  · have hM18 : 18 ≤ M.card := by omega
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_4_4 h4 M hM18
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans ((filter_subset _ _).trans (erase_subset _ _))),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

lemma sum_twoS_lower {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4) :
    36 * (G.cliqueFinset 3).card ≤
      (∑ w : Fin m,
        let N := univ.filter (G.Adj w)
        ∑ z ∈ (univ.erase w) \ N,
          ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
      12 * ∑ w : Fin m, (univ.filter (G.Adj w)).card := by
  let C : Fin m → Fin m → Finset (Fin m) := fun a b =>
    univ.filter (fun w => G.Adj w a ∧ G.Adj w b)
  have hsum_eq :
      (∑ w : Fin m,
        let N := univ.filter (G.Adj w)
        ∑ z ∈ (univ.erase w) \ N,
          ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) =
      ∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), (C a b).card * ((C a b).card - 1) := by
    have hL2 :
        (∑ w : Fin m,
          let N := univ.filter (G.Adj w)
          ∑ z ∈ (univ.erase w) \ N,
            ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) =
        ∑ w : Fin m, ∑ z : Fin m, ∑ a : Fin m, ∑ b : Fin m,
          if (z ≠ w ∧ G.Adj w a ∧ G.Adj z a ∧ G.Adj w b ∧ G.Adj z b ∧ G.Adj a b)
          then 1 else 0 := by
      apply Finset.sum_congr rfl; intro w _
      dsimp only
      have hRz : (univ.erase w) \ (univ.filter (G.Adj w)) =
          univ.filter (fun z => z ≠ w ∧ ¬ G.Adj w z) := by
        ext z; simp
      rw [hRz, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro z _
      have hNa : (univ.filter (G.Adj w)).filter (G.Adj z) =
          univ.filter (fun a => G.Adj w a ∧ G.Adj z a) := by
        ext a; simp
      rw [hNa, Finset.sum_filter]
      by_cases hz : z ≠ w ∧ ¬ G.Adj w z
      · rw [if_pos hz]
        apply Finset.sum_congr rfl; intro a _
        by_cases ha : G.Adj w a ∧ G.Adj z a
        · rw [if_pos ha, Finset.card_filter, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro b _
          by_cases hwbz : G.Adj w b ∧ G.Adj z b
          · rw [if_pos hwbz]
            by_cases hab : G.Adj a b
            · rw [if_pos hab, if_pos ⟨hz.1, ha.1, ha.2, hwbz.1, hwbz.2, hab⟩]
            · rw [if_neg hab, if_neg]; intro h; exact hab h.2.2.2.2.2
          · rw [if_neg hwbz, if_neg]; intro h; exact hwbz ⟨h.2.2.2.1, h.2.2.2.2.1⟩
        · rw [if_neg ha]
          symm; apply Finset.sum_eq_zero; intro b _
          rw [if_neg]; intro h; exact ha ⟨h.2.1, h.2.2.1⟩
      · rw [if_neg hz]
        symm; apply Finset.sum_eq_zero; intro a _
        apply Finset.sum_eq_zero; intro b _
        rw [if_neg]; intro h
        apply hz
        refine ⟨h.1, fun hwz => ?_⟩
        exact no_tri_of_adj_cliqueFree4 h4 w (S := univ.filter (G.Adj w))
          (fun x hx => (mem_filter.mp hx).2)
          z (mem_filter.mpr ⟨mem_univ _, hwz⟩)
          a (mem_filter.mpr ⟨mem_univ _, h.2.1⟩)
          b (mem_filter.mpr ⟨mem_univ _, h.2.2.2.1⟩)
          ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
    have hR2 :
        (∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), (C a b).card * ((C a b).card - 1)) =
        ∑ a : Fin m, ∑ b : Fin m, ∑ w : Fin m, ∑ z : Fin m,
          if (z ≠ w ∧ G.Adj w a ∧ G.Adj z a ∧ G.Adj w b ∧ G.Adj z b ∧ G.Adj a b)
          then 1 else 0 := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro b _
      by_cases hab : G.Adj a b
      · rw [if_pos hab]
        have hcc : (C a b).card * ((C a b).card - 1) =
            ∑ w ∈ C a b, ((C a b).erase w).card := by
          trans ∑ _w ∈ C a b, ((C a b).card - 1)
          · rw [Finset.sum_const, smul_eq_mul]
          · apply Finset.sum_congr rfl; intro w hw
            rw [card_erase_of_mem hw]
        rw [hcc, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro w _
        by_cases hw : G.Adj w a ∧ G.Adj w b
        · rw [if_pos hw]
          have her : ((C a b).erase w).card =
              ∑ z : Fin m, if (z ≠ w ∧ G.Adj z a ∧ G.Adj z b) then 1 else 0 := by
            rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
            congr 1; ext z; simp [C]
          rw [her]
          apply Finset.sum_congr rfl; intro z _
          by_cases hz : z ≠ w ∧ G.Adj z a ∧ G.Adj z b
          · rw [if_pos hz, if_pos ⟨hz.1, hw.1, hz.2.1, hw.2, hz.2.2, hab⟩]
          · rw [if_neg hz, if_neg]; intro h; exact hz ⟨h.1, h.2.2.1, h.2.2.2.2.1⟩
        · rw [if_neg hw]
          symm; apply Finset.sum_eq_zero; intro z _
          rw [if_neg]; intro h; exact hw ⟨h.2.1, h.2.2.2.1⟩
      · rw [if_neg hab]
        symm; apply Finset.sum_eq_zero; intro w _
        apply Finset.sum_eq_zero; intro z _
        rw [if_neg]; intro h; exact hab h.2.2.2.2.2
    rw [hL2, hR2]
    -- Swap (w, z, a, b) to (a, b, w, z)
    trans ∑ w : Fin m, ∑ a : Fin m, ∑ b : Fin m, ∑ z : Fin m,
        if (z ≠ w ∧ G.Adj w a ∧ G.Adj z a ∧ G.Adj w b ∧ G.Adj z b ∧ G.Adj a b) then 1 else 0
    · apply Finset.sum_congr rfl; intro w _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
  have hsum_c :
      (∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), (C a b).card) = 6 * (G.cliqueFinset 3).card := by
    rw [← sum_link_ordered_edges_eq_six_tri G]
    have h1 : (∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), (C a b).card) =
        ∑ a : Fin m, ∑ b : Fin m, ∑ w : Fin m,
          if (G.Adj w a ∧ G.Adj w b ∧ G.Adj a b) then 1 else 0 := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro b _
      by_cases hab : G.Adj a b
      · rw [if_pos hab, Finset.card_filter]
        apply Finset.sum_congr rfl; intro w _
        simp [hab]
      · rw [if_neg hab]
        symm; apply Finset.sum_eq_zero; intro w _
        simp [hab]
    have h2 : (∑ w : Fin m, ∑ a ∈ univ.filter (G.Adj w),
          ((univ.filter (G.Adj w)).filter (G.Adj a)).card) =
        ∑ w : Fin m, ∑ a : Fin m, ∑ b : Fin m,
          if (G.Adj w a ∧ G.Adj w b ∧ G.Adj a b) then 1 else 0 := by
      apply Finset.sum_congr rfl; intro w _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro a _
      by_cases hwa : G.Adj w a
      · rw [if_pos hwa, Finset.card_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro b _
        by_cases hwb : G.Adj w b
        · rw [if_pos hwb]
          by_cases hab : G.Adj a b
          · rw [if_pos hab, if_pos ⟨hwa, hwb, hab⟩]
          · rw [if_neg hab, if_neg]; intro h; exact hab h.2.2
        · rw [if_neg hwb, if_neg]; intro h; exact hwb h.2.1
      · rw [if_neg hwa]
        symm; apply Finset.sum_eq_zero; intro b _
        simp [hwa]
    rw [h1, h2]
    trans ∑ a : Fin m, ∑ w : Fin m, ∑ b : Fin m,
        if (G.Adj w a ∧ G.Adj w b ∧ G.Adj a b) then 1 else 0
    · apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
    · exact Finset.sum_comm
  have hpt : ∀ c : ℕ, 6 * c ≤ c * (c - 1) + 12 := by
    intro c
    rcases le_or_gt c 3 with h | h
    · interval_cases c <;> omega
    · obtain ⟨k, rfl⟩ : ∃ k, c = k + 4 := ⟨c - 4, by omega⟩
      have hsub : k + 4 - 1 = k + 3 := by omega
      rw [hsub]
      nlinarith
  have hagg :
      ∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), 6 * (C a b).card ≤
      ∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), ((C a b).card * ((C a b).card - 1) + 12) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt (C a b).card
  simp_rw [← Finset.mul_sum] at hagg
  rw [hsum_c] at hagg
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm _ 12] at hagg
  rw [← Finset.mul_sum, ← hsum_eq] at hagg
  omega


lemma local_peeling_setup_gen {m k : ℕ} {G : SimpleGraph (Fin m)}
    (hk1 : 1 ≤ k)
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ k)
    (halpha : ∀ U : Finset (Fin m), U.card = k + 1 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)
    (w : Fin m) :
    let N := univ.filter (G.Adj w)
    let R := (univ.erase w) \ N
    let twoT := ∑ a ∈ N, (N.filter (G.Adj a)).card
    let kz : Fin m → ℕ := fun z => (N.filter (G.Adj z)).card
    let twoE : Fin m → ℕ := fun z =>
      ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card
    let A := R.filter (fun z => 0 < twoE z)
    (2 * twoT ≤ N.card * N.card) ∧
    (Even twoT) ∧
    (∑ z ∈ R, twoE z = ∑ z ∈ A, twoE z) ∧
    (Even (∑ z ∈ R, twoE z)) ∧
    ((∑ z ∈ R, kz z) + twoT ≤ (k - 1) * N.card) ∧
    (∀ z ∈ A, 2 ≤ kz z) ∧
    (∀ z ∈ R, 2 * twoE z ≤ kz z * kz z) ∧
    (∀ z ∈ R, twoE z ≤ twoT) ∧
    (∀ z ∈ R, Even (twoE z)) ∧
    (∀ r4 : ℕ, (∀ S : Finset (Fin m), r4 ≤ S.card →
        ∃ I ⊆ S, I.card = (k + 1) - N.card ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) →
      m ≤ N.card + A.card + r4) := by
  intro N R twoT kz twoE A
  have hN3 := no_tri_of_adj_cliqueFree4 h4 w (S := N) (fun x hx => (mem_filter.mp hx).2)
  have hMantelT : 2 * twoT ≤ N.card * N.card := by
    simpa [sq] using mantel_ordered_edges G N hN3
  have hEvenT : Even twoT := sum_filter_adj_even G N
  have htwoS_eq : ∑ z ∈ R, twoE z = ∑ z ∈ A, twoE z := by
    symm
    refine Finset.sum_subset (filter_subset _ _) ?_
    intro z hz hnotA
    have : ¬ 0 < twoE z := fun hpos => hnotA (mem_filter.mpr ⟨hz, hpos⟩)
    omega
  have hEvenE : ∀ z ∈ R, Even (twoE z) := fun z _ => sum_filter_adj_even G (N.filter (G.Adj z))
  have hEvenS : Even (∑ z ∈ R, twoE z) := by
    have : ∀ s : Finset (Fin m), (∀ z ∈ s, Even (twoE z)) → Even (∑ z ∈ s, twoE z) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact ⟨0, by simp⟩
      | @insert x s hx ih =>
        intro hs
        rw [Finset.sum_insert hx]
        exact (hs x (mem_insert_self x s)).add (ih fun y hy => hs y (mem_insert_of_mem hy))
    exact this R hEvenE
  have hsum_k : (∑ z ∈ R, kz z) + twoT ≤ (k - 1) * N.card := by
    have hcross : ∑ z ∈ R, kz z = ∑ a ∈ N, (R.filter (G.Adj a)).card := by
      simp_rw [kz, Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro z _
      by_cases h : G.Adj z a
      · simp [h, h.symm]
      · have h' : ¬ G.Adj a z := fun hau => h hau.symm
        simp [h, h']
    rw [hcross, ← Finset.sum_add_distrib]
    calc ∑ a ∈ N, ((R.filter (G.Adj a)).card + (N.filter (G.Adj a)).card)
        ≤ ∑ _a ∈ N, (k - 1) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hwa : G.Adj w a := (mem_filter.mp ha).2
          have hNR : Disjoint (R.filter (G.Adj a)) (N.filter (G.Adj a)) :=
            Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff_self_left
          have hw_not : w ∉ (R.filter (G.Adj a)) ∪ (N.filter (G.Adj a)) := by
            simp [R, N]
          have hsub : insert w ((R.filter (G.Adj a)) ∪ (N.filter (G.Adj a))) ⊆
              univ.filter (G.Adj a) := by
            intro x hx
            rcases mem_insert.mp hx with rfl | hx'
            · exact mem_filter.mpr ⟨mem_univ _, hwa.symm⟩
            · rcases mem_union.mp hx' with hxR | hxN
              · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxR).2⟩
              · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxN).2⟩
          have hcard := Finset.card_le_card hsub
          rw [card_insert_of_notMem hw_not, card_union_of_disjoint hNR] at hcard
          have hd := hdeg a
          omega
      _ = (k - 1) * N.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hA2 : ∀ z ∈ A, 2 ≤ kz z := by
    intro z hz
    have hpos : 0 < twoE z := (mem_filter.mp hz).2
    have hex : ∃ a ∈ N.filter (G.Adj z), 0 < ((N.filter (G.Adj z)).filter (G.Adj a)).card := by
      by_contra hall
      push Not at hall
      have h0 : twoE z = 0 := Finset.sum_eq_zero fun a ha => Nat.eq_zero_of_le_zero (hall a ha)
      omega
    obtain ⟨a, ha, hpos2⟩ := hex
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos2
    have hab : G.Adj a b := (mem_filter.mp hb).2
    have hb' : b ∈ N.filter (G.Adj z) := (mem_filter.mp hb).1
    have hpair : ({a, b} : Finset (Fin m)) ⊆ N.filter (G.Adj z) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({a, b} : Finset (Fin m)).card := (card_pair hab.ne).symm
      _ ≤ kz z := Finset.card_le_card hpair
  have hMantelE : ∀ z ∈ R, 2 * twoE z ≤ kz z * kz z := fun z _ => by
    simpa [sq] using mantel_ordered_edges G (N.filter (G.Adj z))
      (fun a ha b hb c hc => hN3 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 c (mem_filter.mp hc).1)
  have hEleT : ∀ z ∈ R, twoE z ≤ twoT := by
    intro z _
    calc twoE z
        ≤ ∑ a ∈ N.filter (G.Adj z), (N.filter (G.Adj a)).card :=
          Finset.sum_le_sum fun a _ => Finset.card_le_card (filter_subset_filter _ (filter_subset _ _))
      _ ≤ twoT := Finset.sum_le_sum_of_subset (filter_subset _ _)
  have hRam : ∀ r4 : ℕ, (∀ S : Finset (Fin m), r4 ≤ S.card →
      ∃ I ⊆ S, I.card = (k + 1) - N.card ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) →
      m ≤ N.card + A.card + r4 := by
    intro r4 hram
    have hRcard : R.card + N.card + 1 = m := by
      have hsub : N ⊆ univ.erase w := fun x hx =>
        mem_erase.mpr ⟨(mem_filter.mp hx).2.ne.symm, mem_univ x⟩
      have h1 : R.card = (univ.erase w).card - N.card := card_sdiff_of_subset hsub
      have h2 : (univ.erase w).card = m - 1 := by simp [card_erase_of_mem]
      have h3 : 1 ≤ m := by have := w.isLt; omega
      have h4' : N.card ≤ m - 1 := by have := Finset.card_le_card hsub; omega
      omega
    have hRA : (R \ A).card < r4 := by
      by_contra hge
      push Not at hge
      obtain ⟨I, hIRA, hIcard, hIind⟩ := hram (R \ A) hge
      have hNI_disj : Disjoint N I :=
        Disjoint.mono_right (hIRA.trans sdiff_subset) disjoint_sdiff_self_right
      have hUcard : (N ∪ I).card = k + 1 := by
        rw [card_union_of_disjoint hNI_disj, hIcard]
        have hNw : N.card ≤ k := hdeg w
        omega
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := halpha (N ∪ I) hUcard
      have hcontra : ∀ u ∈ I, ∀ x ∈ N, ∀ y ∈ N, G.Adj x y → G.Adj u x → G.Adj u y → False := by
        intro u huI x hxN y hyN hxy hux huy
        have huR := (mem_sdiff.mp (hIRA huI)).1
        have hunotA := (mem_sdiff.mp (hIRA huI)).2
        apply hunotA
        refine mem_filter.mpr ⟨huR, ?_⟩
        have hpos1 : 1 ≤ ((N.filter (G.Adj u)).filter (G.Adj x)).card :=
          Finset.card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_filter.mpr ⟨hyN, huy⟩, hxy⟩⟩
        have hle := Finset.single_le_sum (f := fun a => ((N.filter (G.Adj u)).filter (G.Adj a)).card)
          (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hxN, hux⟩)
        change 0 < ∑ a ∈ N.filter (G.Adj u), ((N.filter (G.Adj u)).filter (G.Adj a)).card
        omega
      rcases mem_union.mp ha with haN | haI <;>
      rcases mem_union.mp hb with hbN | hbI <;>
      rcases mem_union.mp hc with hcN | hcI
      · exact hN3 a haN b hbN c hcN ⟨hab, hac, hbc⟩
      · exact hcontra c hcI a haN b hbN hab hac.symm hbc.symm
      · exact hcontra b hbI a haN c hcN hac hab.symm hbc
      · exact hIind b hbI c hcI hbc
      · exact hcontra a haI b hbN c hcN hbc hab hac
      · exact hIind a haI c hcI hac
      · exact hIind a haI b hbI hab
      · exact hIind a haI b hbI hab
    have hAs : A ⊆ R := filter_subset _ _
    have hsd : (R \ A).card = R.card - A.card := card_sdiff_of_subset hAs
    have hAle : A.card ≤ R.card := Finset.card_le_card hAs
    omega
  exact ⟨hMantelT, hEvenT, htwoS_eq, hEvenS, hsum_k, hA2, hMantelE, hEleT, hEvenE, hRam⟩


end Threshold15

end

section

open Finset SimpleGraph
open scoped BigOperators Classical

namespace Threshold15

abbrev NoTriangle {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)

abbrev AllHaveTriangle {m : ℕ} (G : SimpleGraph (Fin m)) : Prop :=
  ∀ U : Finset (Fin m), U.card = 15 →
    ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c

noncomputable abbrev twiceEdges {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) : ℕ :=
  ∑ x ∈ S, (S.filter (G.Adj x)).card

lemma card_triangle_free_le {m : ℕ} {G : SimpleGraph (Fin m)}
    {U : Finset (Fin m)} (halpha : AllHaveTriangle G) (hU : NoTriangle G U) : U.card ≤ 14 := by
  by_contra! h
  obtain ⟨V, hVU, hV⟩ := le_card_iff_exists_subset_card.mp (show 15 ≤ U.card by omega)
  obtain ⟨a, ha, b, hb, c, hc, ht⟩ := halpha V hV
  exact hU a (hVU ha) b (hVU hb) c (hVU hc) ht

lemma equal_pair_of_card_two {α : Type*} [DecidableEq α]
    {S : Finset α} {a b : α} (hcard : S.card = 2) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    S = {a,b} := by
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ha
    · simpa only [mem_singleton.mp hx] using hb
  · rw [hcard, card_pair hab]

lemma two_neighbor_swap {m : ℕ} {G : SimpleGraph (Fin m)} (hG : G.CliqueFree 4)
    {N B : Finset (Fin m)} (hN : NoTriangle G N)
    (hB : ∀ z ∈ B, (N.filter (G.Adj z)).card = 2 ∧ 0 < twiceEdges G (N.filter (G.Adj z)))
    (p : Fin m) (hpN : p ∈ N) : NoTriangle G (N.erase p ∪ B.filter (G.Adj p)) := by
  let V := N.erase p
  let W := B.filter (G.Adj p)
  have hwB : ∀ z ∈ W, z ∈ B := fun z hz => (mem_filter.mp hz).1
  have hpW : ∀ z ∈ W, G.Adj p z := fun z hz => (mem_filter.mp hz).2
  have hvN : ∀ a ∈ V, a ∈ N := fun a ha => mem_of_mem_erase ha
  have hvp : ∀ a ∈ V, a ≠ p := fun a ha => (mem_erase.mp ha).1
  intro x hx y hy z hz ht
  have hOne : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ W,
      G.Adj a b → G.Adj a c → G.Adj b c → False := by
    intro a ha b hb c hc hab hac hbc
    have hpair := equal_pair_of_card_two (hB c (hwB c hc)).1
      (mem_filter.mpr ⟨hvN a ha, hac.symm⟩) (mem_filter.mpr ⟨hvN b hb, hbc.symm⟩) hab.ne
    have hmem : p ∈ N.filter (G.Adj c) := mem_filter.mpr ⟨hpN, (hpW c hc).symm⟩
    rw [hpair] at hmem
    simp [Ne.symm (hvp a ha), Ne.symm (hvp b hb)] at hmem
  have hTwo : ∀ a ∈ V, ∀ b ∈ W, ∀ c ∈ W,
      G.Adj a b → G.Adj a c → G.Adj b c → False := by
    intro a ha b hb c hc hab hac hbc
    have hpair := equal_pair_of_card_two (hB b (hwB b hb)).1
      (mem_filter.mpr ⟨hvN a ha, hab.symm⟩)
      (mem_filter.mpr ⟨hpN, (hpW b hb).symm⟩) (hvp a ha)
    have hap : G.Adj a p := by
      have hpos := (hB b (hwB b hb)).2
      rw [hpair] at hpos
      by_contra h
      have hzero : twiceEdges G ({a,p} : Finset (Fin m)) = 0 := by
        apply sum_eq_zero
        intro u hu
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨hv, huv⟩ := mem_filter.mp hv
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact G.irrefl huv
        · exact h huv
        · exact h huv.symm
        · exact G.irrefl huv
      omega
    exact no_tri_of_adj_cliqueFree4 hG p (S := insert a W)
      (fun v hv => by
        rcases mem_insert.mp hv with rfl | hv
        · exact hap.symm
        · exact hpW v hv)
      a (mem_insert_self _ _) b (mem_insert_of_mem hb) c (mem_insert_of_mem hc) ⟨hab,hac,hbc⟩
  change x ∈ V ∪ W at hx
  change y ∈ V ∪ W at hy
  change z ∈ V ∪ W at hz
  obtain ⟨hxy, hxz, hyz⟩ := ht
  rcases mem_union.mp hx with hx | hx <;>
    rcases mem_union.mp hy with hy | hy <;>
    rcases mem_union.mp hz with hz | hz
  · exact hN x (hvN x hx) y (hvN y hy) z (hvN z hz) ⟨hxy,hxz,hyz⟩
  · exact hOne x hx y hy z hz hxy hxz hyz
  · exact hOne x hx z hz y hy hxz hxy hyz.symm
  · exact hTwo x hx y hy z hz hxy hxz hyz
  · exact hOne y hy z hz x hx hyz hxy.symm hxz.symm
  · exact hTwo y hy x hx z hz hxy.symm hyz hxz
  · exact hTwo z hz x hx y hy hxz.symm hyz.symm hxy
  · exact no_tri_of_adj_cliqueFree4 hG p hpW x hx y hy z hz ⟨hxy,hxz,hyz⟩

lemma count_two_neighbor_rows {m : ℕ} {G : SimpleGraph (Fin m)}
    (hG : G.CliqueFree 4) (halpha : AllHaveTriangle G)
    {N B : Finset (Fin m)} (hN : NoTriangle G N) (hNB : Disjoint N B)
    (hB : ∀ z ∈ B, (N.filter (G.Adj z)).card = 2 ∧ 0 < twiceEdges G (N.filter (G.Adj z))) :
    2 * B.card ≤ N.card * (15 - N.card) := by
  have hrow : ∀ p ∈ N, (B.filter (G.Adj p)).card ≤ 15 - N.card := by
    intro p hp
    have h := card_triangle_free_le halpha (two_neighbor_swap hG hN hB p hp)
    rw [card_union_of_disjoint (Disjoint.mono (erase_subset _ _) (filter_subset _ _) hNB),
      card_erase_of_mem hp] at h
    have hn : 0 < N.card := card_pos.mpr ⟨p,hp⟩
    omega
  calc
    2 * B.card = ∑ z ∈ B, (N.filter (G.Adj z)).card := by
      calc
        2 * B.card = ∑ _z ∈ B, 2 := by simp [mul_comm]
        _ = _ := sum_congr rfl (fun z hz => (hB z hz).1.symm)
    _ = ∑ p ∈ N, (B.filter (G.Adj p)).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      exact sum_congr rfl (fun p _ => sum_congr rfl (fun z _ => by
        by_cases h : G.Adj p z
        · simp [h, h.symm]
        · simp [h, show ¬ G.Adj z p from fun hzp => h hzp.symm]))
    _ ≤ N.card * (15 - N.card) := by
      simpa only [sum_const, smul_eq_mul] using sum_le_sum hrow

end Threshold15

end

section

open Finset SimpleGraph
open scoped BigOperators Classical

namespace Threshold15

lemma outsider_charge {m : ℕ} {G : SimpleGraph (Fin m)}
    (hG : G.CliqueFree 4) (halpha : AllHaveTriangle G)
    {N R A : Finset (Fin m)} (hN : NoTriangle G N) (hNR : Disjoint N R)
    (hAR : A ⊆ R)
    (hA : ∀ z ∈ A, 2 ≤ (N.filter (G.Adj z)).card ∧
      0 < twiceEdges G (N.filter (G.Adj z))) :
    2 * (3 * A.card) ≤ 2 * (∑ z ∈ R, (N.filter (G.Adj z)).card) +
      N.card * (15 - N.card) := by
  let kz : Fin m → ℕ := fun z => (N.filter (G.Adj z)).card
  let B := A.filter (fun z => kz z = 2)
  have hB : ∀ z ∈ B, kz z = 2 ∧ 0 < twiceEdges G (N.filter (G.Adj z)) := fun z hz =>
    ⟨(mem_filter.mp hz).2, (hA z (mem_filter.mp hz).1).2⟩
  have hcount := count_two_neighbor_rows hG halpha hN
    (Disjoint.mono_right ((filter_subset _ _).trans hAR) hNR) hB
  change 2 * B.card ≤ N.card * (15 - N.card) at hcount
  have hpoint : ∀ z ∈ A, 3 ≤ kz z + if kz z = 2 then 1 else 0 := by
    intro z hz
    have hmin := (hA z hz).1
    change 2 ≤ kz z at hmin
    split <;> omega
  have hsum : 3 * A.card ≤ (∑ z ∈ A, kz z) + B.card := by
    have h := sum_le_sum hpoint
    simp only [sum_const, smul_eq_mul, sum_add_distrib] at h
    rw [← card_filter] at h
    simpa [B, mul_comm] using h
  have hle : (∑ z ∈ A, kz z) ≤ ∑ z ∈ R, kz z := sum_le_sum_of_subset hAR
  dsimp only [kz] at hsum hle
  omega

lemma local_count {m : ℕ} {G : SimpleGraph (Fin m)} (hm : 74 ≤ m)
    (hG : G.CliqueFree 4) (hdegree : ∀ v, (univ.filter (G.Adj v)).card ≤ 14)
    (halpha : AllHaveTriangle G) (w : Fin m) :
    let N := univ.filter (G.Adj w)
    let T := twiceEdges G N
    let S := ∑ z ∈ (univ.erase w) \ N, twiceEdges G (N.filter (G.Adj z))
    66 * T + S + 12 * N.card ≤ 3580 := by
  have hsetup := local_peeling_setup_gen (k := 14) (by omega) hG hdegree halpha w
  dsimp only at hsetup ⊢
  let N := univ.filter (G.Adj w)
  let R := (univ.erase w) \ N
  let T := twiceEdges G N
  let E : Fin m → ℕ := fun z => twiceEdges G (N.filter (G.Adj z))
  let kz : Fin m → ℕ := fun z => (N.filter (G.Adj z)).card
  let S := ∑ z ∈ R, E z
  let A := R.filter (fun z => 0 < E z)
  let d := N.card
  change 66 * T + S + 12 * d ≤ 3580
  change (2 * T ≤ d * d) ∧ Even T ∧ (S = ∑ z ∈ A, E z) ∧ Even S ∧
    ((∑ z ∈ R, kz z) + T ≤ 13 * d) ∧ (∀ z ∈ A, 2 ≤ kz z) ∧
    (∀ z ∈ R, 2 * E z ≤ kz z * kz z) ∧ (∀ z ∈ R, E z ≤ T) ∧
    (∀ z ∈ R, Even (E z)) ∧ _ at hsetup
  obtain ⟨hMantelT, hEvenT, hS, _, hcross, hmin, hMantelE, hEt, _, hRam⟩ := hsetup
  change ∀ r4 : ℕ, (∀ U : Finset (Fin m), r4 ≤ U.card →
    ∃ I ⊆ U, I.card = (15 : ℕ) - d ∧ ∀ a ∈ I, ∀ b ∈ I, ¬G.Adj a b) →
    m ≤ d + A.card + r4 at hRam
  have hd : d ≤ 14 := hdegree w
  have hkz : ∀ z, kz z ≤ d := fun z => card_le_card (filter_subset _ _)
  by_cases hd9 : d ≤ 9
  · have hd2 : d * d ≤ 81 := Nat.mul_le_mul hd9 hd9
    have hT : T ≤ 40 := by omega
    have hpoint : ∀ z ∈ R, 2 * E z ≤ 9 * kz z := by
      intro z hz
      exact (hMantelE z hz).trans (Nat.mul_le_mul_right _ ((hkz z).trans hd9))
    have hSbound : 2 * S ≤ 9 * ∑ z ∈ R, kz z := by
      simp only [S, mul_sum]
      exact sum_le_sum hpoint
    omega
  · have hA : (d = 10 → 32 ≤ A.card) ∧ (d = 11 → 45 ≤ A.card) ∧
        (d = 12 → 53 ≤ A.card) ∧ (d = 13 → 57 ≤ A.card) ∧ (d = 14 → 59 ≤ A.card) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro he; have h := hRam 32 (fun U hU => by rw [he]; exact ramsey_4_5 hG U hU); omega
      · intro he; have h := hRam 18 (fun U hU => by rw [he]; exact ramsey_4_4 hG U hU); omega
      · intro he; have h := hRam 9 (fun U hU => by rw [he]; exact ramsey_4_3 hG U hU); omega
      · intro he; have h := hRam 4 (fun U hU => by rw [he]; exact ramsey_4_2 hG U hU); omega
      · intro he; have h := hRam 1 (fun U hU => by rw [he]; exact ramsey_4_1 G U hU); omega
    have hN : NoTriangle G N :=
      no_tri_of_adj_cliqueFree4 hG w (fun x hx => (mem_filter.mp hx).2)
    have hcharge := outsider_charge hG halpha hN disjoint_sdiff_self_right (filter_subset _ _)
      (fun z hz => ⟨hmin z hz, (mem_filter.mp hz).2⟩)
    change 2 * (3 * A.card) ≤ 2 * (∑ z ∈ R, kz z) + d * (15 - d) at hcharge
    have hTlarge : 11 ≤ d → T ≤ 30 := by
      intro he
      interval_cases d <;> simp_all <;> omega
    have hpt : ∀ z ∈ A, E z + 10 ≤ 6 * kz z := by
      intro z hz
      have hzR := (mem_filter.mp hz).1
      have hmantel := hMantelE z hzR
      have hlo := hmin z hz
      have hle := hEt z hzR
      have hkd := hkz z
      by_cases hsmall : kz z ≤ 10
      · interval_cases kz z <;> omega
      · have he := hTlarge (by omega)
        omega
    have htotal : S + 10 * A.card ≤ 6 * ∑ z ∈ R, kz z := by
      calc S + 10 * A.card = ∑ z ∈ A, (E z + 10) := by
            rw [hS, sum_add_distrib, sum_const, smul_eq_mul, mul_comm A.card 10]
        _ ≤ 6 * ∑ z ∈ A, kz z := by rw [mul_sum]; exact sum_le_sum hpt
        _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))
    by_cases he : d = 10
    · rw [he] at hMantelT hcross ⊢
      have h := hA.1 he
      omega
    · have he' := hTlarge (by omega)
      interval_cases d <;> simp_all <;> omega

lemma triangle_lower_bound {m : ℕ} {G : SimpleGraph (Fin m)} (hm : 74 ≤ m) (hn : m ≤ 76)
    (hcount : ∀ m0 t0, 3 ≤ m0 → m0 ≤ m →
      (∀ t, 20 * m0 ≤ 27 * 14 + 6 * t → t0 ≤ t) →
      t0 * m.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) :
    3580 * m < 432 * (G.cliqueFinset 3).card := by
  have h := hcount 28 31 (by omega) (by omega) (fun t ht => by omega)
  have h28 : (28 : ℕ).choose 3 = 3276 := by decide
  have h74 : (74 : ℕ).choose 3 = 64824 := by decide
  have h75 : (75 : ℕ).choose 3 = 67525 := by decide
  have h76 : (76 : ℕ).choose 3 = 70300 := by decide
  interval_cases m
  · rw [h74, h28] at h; omega
  · rw [h75, h28] at h; omega
  · rw [h76, h28] at h; omega

lemma threshold_bound {m : ℕ} {G : SimpleGraph (Fin m)} (hm : 74 ≤ m) (hn : m ≤ 76)
    (hG : G.CliqueFree 4) (hdegree : ∀ v, (univ.filter (G.Adj v)).card ≤ 14)
    (halpha : AllHaveTriangle G)
    (hcount : ∀ m0 t0, 3 ≤ m0 → m0 ≤ m →
      (∀ t, 20 * m0 ≤ 27 * 14 + 6 * t → t0 ≤ t) →
      t0 * m.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) : False := by
  have hLower := triangle_lower_bound hm hn hcount
  have hT := sum_link_ordered_edges_eq_six_tri G
  have hS := sum_twoS_lower hG
  have hUpper : (∑ w : Fin m, (66 * twiceEdges G (univ.filter (G.Adj w)) +
      (∑ z ∈ (univ.erase w) \ univ.filter (G.Adj w),
        twiceEdges G ((univ.filter (G.Adj w)).filter (G.Adj z))) +
      12 * (univ.filter (G.Adj w)).card)) ≤ 3580 * m := by
    calc _ ≤ ∑ _w : Fin m, (3580 : ℕ) := sum_le_sum fun w _ => local_count hm hG hdegree halpha w
      _ = 3580 * m := by simp [mul_comm]
  simp_rw [sum_add_distrib, ← mul_sum] at hUpper
  dsimp only [twiceEdges] at hUpper
  dsimp only at hT hS
  omega

end Threshold15

end

section

open Finset SimpleGraph
open scoped Classical

namespace Threshold15

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos151.erdos_151.variants.cliqueFree_four.R1.H1.R2.lean
lemma H_attained {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
  let sizes : Set ℕ :=
    {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}
  have hne : sizes.Nonempty := ⟨0, fun G _ => ⟨∅, by simp [isNIndepSet_iff]⟩⟩
  have hfin : sizes.Finite := by
    refine (Set.finite_Iic n).subset ?_
    intro k hk
    obtain ⟨s, hs⟩ := hk F hF
    simpa [hs.card_eq] using card_le_univ s
  exact (hne.csSup_mem hfin) F hF

end Threshold15

end

section

open Finset SimpleGraph

namespace Threshold15Witness

-- Graph: M. Kolodyazhny, 2016. Source: https://www.ramseygraphs.org/graph/3-15-73-1
-- The vertices are relabeled by a smallest-last ordering. Each row is a literal neighbor mask.
def rows : Array ℕ := #[
  0x200080429400c0812a, 0x80800a004020082855, 0x2408400820080501aa, 0x804004100090200a55, 0x1502010001010144aa, 0x800010844242101055,
  0x2004202110040205aa, 0x800080424040c08a54, 0x910001004141005245, 0x4000a000a20092588, 0x84008a408240a50, 0x4021084020211148a,
  0x148200001089004a920, 0x20180502040825202, 0x201085020214a110, 0x205200820002a5081, 0x808420210404220a14, 0x200a02808115a040,
  0x201002010204a5404, 0x20804000c5948202, 0x1110010008184a4820, 0x40080424a40c18408, 0x2420080085340081, 0x142009011a282081,
  0x2500410021a4a0110, 0x110101002825804820, 0x100a02811a490040, 0x821002010a5900404, 0x110846425901008, 0x148041015a040202,
  0x20800a0094202821a0, 0x10108445084a1008, 0x24104102aa4800110, 0x310001009501204a20, 0x44204100ad0010401, 0x200010849502301200,
  0x840840086a48040041, 0x100300021111200a404, 0x2040041090902001a2, 0x40420214a44020401, 0x2010a02a020815040, 0x408205150004220081,
  0xa40402a0890004820, 0x408203541000c08404, 0x1010840aa4501002008, 0x40008954a008050040, 0x1010824a80020282081, 0x40840b500890004820,
  0xa4050aa0202100110, 0x10108a4890044020202, 0x180452424501000008, 0x184250a10044020202, 0x10108ad000890004820, 0x184252408000c18040,
  0x4031ad141000000404, 0x184252200020282081, 0x48a4001011a04a000, 0xa035a80a0400000810, 0x1010a04808020c18040, 0x183512501000000404,
  0x48a400020a5900000, 0x28a400020084a5000, 0x4080a9044501000008, 0x10971008a0040010002, 0x428412500202100110, 0xb5200105010104a000,
  0x14a1100009400200a14, 0xa488ad040008001000, 0x14208ac000202100110, 0x14a0200004a40000045, 0xb54040aa0000001000, 0x14a02000010000101aa,
  0xb48412502000001000]

def R (v : ℕ) : ℕ := rows[v]?.getD 0

def t (i j : Fin 73) : Bool := (R i.val).testBit j.val

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma t_symm : ∀ i j : Fin 73, t i j = t j i := by decide +kernel

lemma t_irrefl : ∀ i : Fin 73, t i i = false := by decide +kernel

def G : SimpleGraph (Fin 73) where
  Adj i j := t i j = true
  symm := ⟨fun i j h => by simpa [t_symm i j] using h⟩
  loopless := ⟨fun i h => by simp [t_irrefl i] at h⟩

lemma R_adj (a b : Fin 73) : (R a.val).testBit b.val = t a b := rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma edge_rows_disjoint : ∀ a b : Fin 73, t a b = true → (R a.val &&& R b.val) = 0 := by
  decide +kernel

lemma triangle_free : G.CliqueFree 3 := by
  intro S hS
  obtain ⟨a,b,c,hab,hac,hbc,_⟩ := is3Clique_iff.mp hS
  have hz := congrArg (fun m : ℕ => m.testBit c.val) (edge_rows_disjoint a b hab)
  change (R a.val).testBit c.val = true at hac
  change (R b.val).testBit c.val = true at hbc
  simp [Nat.testBit_and, hac, hbc] at hz

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R3.H2.lean
-- The following generic mask and branching lemmas are adapted from the accepted R(3,13) certificate.
theorem tb_xor_pow {m v x : ℕ} (h : m.testBit x = true) (hx : x ≠ v) :
    (m ^^^ 2 ^ v).testBit x = true := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne (Ne.symm hx), h]
  rfl

theorem tb_clear {r q x : ℕ} (h : r.testBit x = true) (hq : q.testBit x = false) :
    (r ^^^ (r &&& q)).testBit x = true := by
  simp [Nat.testBit_xor, Nat.testBit_and, h, hq]

theorem card_le_erase_add_one {s : Finset (Fin 73)} {a : Fin 73} :
    s.card ≤ (s.erase a).card + 1 := by
  by_cases h : a ∈ s
  · exact (Finset.card_erase_add_one h).ge
  · rw [Finset.erase_eq_of_notMem h]; omega

theorem erase_val (s : Finset (Fin 73)) (v : ℕ) :
    ∃ s' ⊆ s, s.card ≤ s'.card + 1 ∧ ∀ x ∈ s', x.val ≠ v := by
  by_cases hv : v < 73
  · refine ⟨s.erase ⟨v, hv⟩, Finset.erase_subset _ _, card_le_erase_add_one, fun x hx h => ?_⟩
    exact (Finset.mem_erase.mp hx).1 (Fin.ext h)
  · exact ⟨s, subset_rfl, by omega, fun x _ h => hv (h ▸ x.isLt)⟩

/-- An independent set meets the clique `{a, b}` at most once. -/
theorem pair_erase (s : Finset (Fin 73)) (a b : ℕ) (hind : G.IsIndepSet (s : Set (Fin 73)))
    (hab : a = b ∨ (R a).testBit b = true) :
    ∃ s' ⊆ s, s.card ≤ s'.card + 1 ∧ ∀ x ∈ s', x.val ≠ a ∧ x.val ≠ b := by
  by_cases hvs : ∃ x ∈ s, x.val = a
  · obtain ⟨x, hx, hxa⟩ := hvs
    refine ⟨s.erase x, Finset.erase_subset _ _, card_le_erase_add_one, fun y hy => ?_⟩
    obtain ⟨hyx, hys⟩ := Finset.mem_erase.mp hy
    have hya : y.val ≠ a := fun h => hyx (Fin.ext (h.trans hxa.symm))
    refine ⟨hya, fun hyb => ?_⟩
    rcases hab with h | h
    · exact hya (hyb.trans h.symm)
    · have hadj : G.Adj x y := by
        show t x y = true
        rw [← R_adj, hxa, hyb]
        exact h
      exact hind hx hys (G.ne_of_adj hadj) hadj
  · push Not at hvs
    obtain ⟨s', hss, hc, hv⟩ := erase_val s b
    exact ⟨s', hss, hc, fun x hx => ⟨hvs x (hss hx), hv x hx⟩⟩

/-- `P m k`: every independent set inside the mask `m` has fewer than `k` vertices. -/
def P (m k : ℕ) : Prop :=
  ∀ s : Finset (Fin 73), (∀ x ∈ s, m.testBit x.val = true) →
    G.IsIndepSet (s : Set (Fin 73)) → s.card < k

/-- The mask `m` without vertex `v` and its neighbours, for `v` in `m`. -/
def clrv (m v : ℕ) : ℕ := (m ^^^ 2 ^ v) ^^^ ((m ^^^ 2 ^ v) &&& R v)

/-- Branch on vertex `v`: either it is in the set or it is not. -/
theorem P_step' (m v k : ℕ) (h1 : P (clrv m v) k) (h2 : P (m ^^^ 2 ^ v) (k + 1)) :
    P m (k + 1) := by
  intro s hs hind
  by_cases hvs : ∃ a ∈ s, a.val = v
  · obtain ⟨a, ha, hav⟩ := hvs
    have hsub : ∀ x ∈ s.erase a, (clrv m v).testBit x.val = true := by
      intro x hx
      obtain ⟨hxa, hxs⟩ := Finset.mem_erase.mp hx
      have hne : x.val ≠ v := fun h => hxa (Fin.ext (h.trans hav.symm))
      refine tb_clear (tb_xor_pow (hs x hxs) hne) ?_
      rw [← hav, R_adj]
      have : ¬ G.Adj a x := hind ha hxs (fun h => hxa h.symm)
      simpa [G] using this
    have := h1 _ hsub (hind.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
    have := Finset.card_erase_add_one ha
    omega
  · push Not at hvs
    have := h2 s (fun x hx => tb_xor_pow (hs x hx) (hvs x hx)) hind
    omega

/-- Remove the two entries in a singleton or edge used to cover the candidates. -/
def removePair (m a b : ℕ) : ℕ := m ^^^ (m &&& (2 ^ a ||| 2 ^ b))

/-- The highest set bit of a mask of at most 73 bits. Soundness does not depend
on the choice of pivot, so this can use a fixed sequence of shifts. -/
def top (m : ℕ) : ℕ :=
  let (a, m) := if m >>> 64 = 0 then (0, m) else (64, m >>> 64)
  let (b, m) := if m >>> 32 = 0 then (a, m) else (a + 32, m >>> 32)
  let (c, m) := if m >>> 16 = 0 then (b, m) else (b + 16, m >>> 16)
  let (d, m) := if m >>> 8 = 0 then (c, m) else (c + 8, m >>> 8)
  let (e, m) := if m >>> 4 = 0 then (d, m) else (d + 4, m >>> 4)
  let (f, m) := if m >>> 2 = 0 then (e, m) else (e + 2, m >>> 2)
  if m >>> 1 = 0 then f else f + 1

/-- For a set whose greatest vertex is `v`, other candidates have smaller labels and avoid its row. -/
def rootMask (v : ℕ) : ℕ := let m := 2 ^ v - 1; m ^^^ (m &&& R v)

lemma rootMask_bit (v x : ℕ) (h : x < v) (hn : (R v).testBit x = false) :
    (rootMask v).testBit x = true := by
  apply tb_clear _ hn
  simpa [Nat.testBit_two_pow_sub_one] using h

end Threshold15Witness

end

section

open Finset SimpleGraph
open scoped Classical

namespace Threshold15Witness

lemma indep_cap (hcert : ∀ a : Fin 73, P (rootMask a.val) 14)
    (s : Finset (Fin 73)) (hi : G.IsIndepSet (s : Set (Fin 73))) : s.card ≤ 14 := by
  by_cases hs : s.Nonempty
  · let a := s.max' hs
    have ha : a ∈ s := s.max'_mem hs
    have hsmall := hcert a (s.erase a) (fun x hx => ?_) (hi.mono (by
      exact Finset.coe_subset.mpr (erase_subset _ _)))
    · have hc := card_erase_add_one ha
      omega
    · obtain ⟨hxa,hxs⟩ := mem_erase.mp hx
      have hlt : x.val < a.val := lt_of_le_of_ne (s.le_max' x hxs) (fun he => hxa (Fin.ext he))
      have hnot : (R a.val).testBit x.val = false := by
        apply Bool.eq_false_iff.mpr
        exact hi ha hxs hxa.symm
      exact rootMask_bit a.val x.val hlt hnot
  · simp [not_nonempty_iff_eq_empty.mp hs]

lemma H_le_of_order_le_73 (hcert : ∀ a : Fin 73, P (rootMask a.val) 14)
    {n : ℕ} (hn : n ≤ 73) : Erdos151.H n ≤ 14 := by
  let e := Fin.castLEEmb hn
  let F := G.comap e
  have hF : F.CliqueFree 3 := triangle_free.comap (SimpleGraph.Embedding.comap e G).isContained
  obtain ⟨s,hI⟩ := Threshold15.H_attained F hF
  have hi : G.IsIndepSet ((s.map e : Finset (Fin 73)) : Set (Fin 73)) := by
    intro x hx y hy hne hab
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    exact hI.isIndepSet hu hv (fun h => hne (congrArg e h)) hab
  simpa [hI.card_eq] using indep_cap hcert (s.map e) hi

end Threshold15Witness

end

section

open Finset SimpleGraph

namespace Threshold15Witness

lemma mem_clrv {m v x : ℕ} (hm : m.testBit x = true) (hv : x ≠ v)
    (hn : (R v).testBit x = false) : (clrv m v).testBit x = true :=
  tb_clear (tb_xor_pow hm hv) hn

lemma not_adj_bit {s : Finset (Fin 73)} (hs : G.IsIndepSet (s : Set (Fin 73)))
    {x y : Fin 73} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    (R x.val).testBit y.val = false :=
  Bool.eq_false_iff.mpr (hs hx hy hne)

/-- The neighbors of the pivot still in the candidate set are among a and b. -/
abbrev neighborsWithin (m v a b : ℕ) : Prop :=
  let row := m &&& R v
  row = row &&& (2 ^ a ||| 2 ^ b)

lemma neighbor_mem {m v a b x : ℕ} (h : neighborsWithin m v a b)
    (hm : m.testBit x = true) (hx : (R v).testBit x = true) : x = a ∨ x = b := by
  unfold neighborsWithin at h
  have hb := congrArg (fun y : ℕ => y.testBit x) h
  by_contra! hn
  simp [Nat.testBit_and, Nat.testBit_or, hm, hx,
    Nat.testBit_two_pow_of_ne hn.1.symm, Nat.testBit_two_pow_of_ne hn.2.symm] at hb

/-- With at most one remaining neighbor, including the pivot costs no independent-set size. -/
lemma leaf_step (m v a k : ℕ) (hn : neighborsWithin m v a a) (hi : P (clrv m v) k) : P m (k+1) := by
  intro s hs hInd
  by_cases hv : ∃ u ∈ s, u.val = v
  · obtain ⟨u,hu,huv⟩ := hv
    have hmem : ∀ x ∈ s.erase u, (clrv m v).testBit x.val = true := by
      intro x hx
      obtain ⟨hxu,hxs⟩ := mem_erase.mp hx
      have hne : x.val ≠ v := fun he => hxu (Fin.ext (he.trans huv.symm))
      exact mem_clrv (hs x hxs) hne (huv ▸ not_adj_bit hInd hu hxs hxu.symm)
    have hs' := hi _ hmem (hInd.mono (coe_subset.mpr (erase_subset _ _)))
    have hc := card_erase_add_one hu
    omega
  · push Not at hv
    obtain ⟨s', hsub, hcard, hav⟩ := erase_val s a
    have hmem : ∀ x ∈ s', (clrv m v).testBit x.val = true := by
      intro x hx
      refine mem_clrv (hs x (hsub hx)) (hv x (hsub hx)) ?_
      by_contra! he
      rcases neighbor_mem hn (hs x (hsub hx)) (by simpa using he) with h | h
      all_goals exact hav x hx h
    have := hi _ hmem (hInd.mono (coe_subset.mpr hsub))
    omega

lemma fold_step_single (m v a b k : ℕ) (hn : neighborsWithin m v a b)
    (hi : P (clrv m v) (k+1)) (s : Finset (Fin 73))
    (hs : ∀ x ∈ s, m.testBit x.val = true) (hInd : G.IsIndepSet (s : Set (Fin 73)))
    (hkeep : ∀ x ∈ s, x.val ≠ b) : s.card < k+2 := by
  by_cases hv : ∃ u ∈ s, u.val = v
  · obtain ⟨u,hu,huv⟩ := hv
    have hmem : ∀ x ∈ s.erase u, (clrv m v).testBit x.val = true := by
      intro x hx
      obtain ⟨hxu,hxs⟩ := mem_erase.mp hx
      have hne : x.val ≠ v := fun he => hxu (Fin.ext (he.trans huv.symm))
      exact mem_clrv (hs x hxs) hne (huv ▸ not_adj_bit hInd hu hxs hxu.symm)
    have hs' := hi _ hmem (hInd.mono (coe_subset.mpr (erase_subset _ _)))
    have hc := card_erase_add_one hu
    omega
  · push Not at hv
    obtain ⟨s', hsub, hcard, hav⟩ := erase_val s a
    have hmem : ∀ x ∈ s', (clrv m v).testBit x.val = true := by
      intro x hx
      refine mem_clrv (hs x (hsub hx)) (hv x (hsub hx)) ?_
      by_contra! he
      rcases neighbor_mem hn (hs x (hsub hx)) (by simpa using he) with h | h
      · exact hav x hx h
      · exact hkeep x (hsub hx) h
    have := hi _ hmem (hInd.mono (coe_subset.mpr hsub))
    omega

/-- With at most two remaining neighbors, either include the pivot or include both neighbors. -/
lemma fold_step (m v a b k : ℕ) (hn : neighborsWithin m v a b)
    (hi : P (clrv m v) (k+1)) (hb : P (clrv (clrv m a) b) k) : P m (k+2) := by
  intro s hs hInd
  by_cases ha : ∃ u ∈ s, u.val = a
  · by_cases hb' : ∃ w ∈ s, w.val = b
    · obtain ⟨u,hu,hua⟩ := ha
      obtain ⟨w,hw,hwb⟩ := hb'
      let rem := (s.erase u).erase w
      have hmem : ∀ x ∈ rem, (clrv (clrv m a) b).testBit x.val = true := by
        intro x hx
        obtain ⟨hxw,hx'⟩ := mem_erase.mp hx
        obtain ⟨hxu,hxs⟩ := mem_erase.mp hx'
        have hxa : x.val ≠ a := fun he => hxu (Fin.ext (he.trans hua.symm))
        have hxb : x.val ≠ b := fun he => hxw (Fin.ext (he.trans hwb.symm))
        exact mem_clrv (mem_clrv (hs x hxs) hxa (hua ▸ not_adj_bit hInd hu hxs hxu.symm))
          hxb (hwb ▸ not_adj_bit hInd hw hxs hxw.symm)
      have hsmall := hb _ hmem (hInd.mono (coe_subset.mpr ((erase_subset _ _).trans (erase_subset _ _))))
      have hcu : s.card ≤ (s.erase u).card + 1 := Threshold15Witness.card_le_erase_add_one
      have hcw : (s.erase u).card ≤ rem.card + 1 := Threshold15Witness.card_le_erase_add_one
      omega
    · have hkeep : ∀ x ∈ s, x.val ≠ b := by simpa using hb'
      have hp := fold_step_single m v a b k hn hi s hs hInd hkeep
      exact hp
  · have hkeep : ∀ x ∈ s, x.val ≠ a := by simpa using ha
    have hsymmetric : neighborsWithin m v b a := by
      simpa [neighborsWithin, Nat.or_comm] using hn
    exact fold_step_single m v b a k hsymmetric hi s hs hInd hkeep

end Threshold15Witness

end

section

open Finset SimpleGraph

namespace Threshold15Witness

/-- A leaf gives a cover by singleton vertices and edges, packed as pairs of 7-bit labels. -/
def checkCover : ℕ → ℕ → ℕ → Bool
  | 0, _, m => m == 0
  | count + 1, code, m =>
    let a := code % 128
    let b := (code / 128) % 128
    ((a == b) || (R a).testBit b) && checkCover count (code / 16384) (removePair m a b)

lemma checkCover_sound (count code m : ℕ) (h : checkCover count code m = true) : P m (count + 1) := by
  induction count generalizing code m with
  | zero =>
    intro s hs _
    have hz : m = 0 := by simpa [checkCover] using h
    have hEmpty := eq_empty_iff_forall_notMem.mpr (fun x hx => by simpa [hz] using hs x hx)
    simp [hEmpty]
  | succ count ih =>
    intro s hs hInd
    rw [checkCover] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hpair,hcheck⟩ := h
    obtain ⟨s', hsub, hcard, hav⟩ := pair_erase s (code % 128) (code / 128 % 128) hInd hpair
    have hmem : ∀ x ∈ s', (removePair m (code % 128) (code / 128 % 128)).testBit x.val = true := by
      intro x hx
      obtain ⟨ha,hb⟩ := hav x hx
      simp [removePair, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
        hs x (hsub hx), Ne.symm ha, Ne.symm hb]
    have hsmall := ih _ _ hcheck s' hmem (hInd.mono (coe_subset.mpr hsub))
    omega

end Threshold15Witness


end

section

open Finset SimpleGraph

namespace Threshold15Witness

/-- A shallow bit count suffices for a leaf whose mask has fewer than k bits. -/
def smallMask : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, m => if m = 0 then true else smallMask k (m ^^^ 2 ^ top m)

lemma smallMask_sound (k m : ℕ) (h : smallMask k m = true) : P m k := by
  induction k generalizing m with
  | zero => simp [smallMask] at h
  | succ k ih =>
    intro s hs hInd
    by_cases hzero : m = 0
    · have he : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by simpa [hzero] using hs x hx)
      simp [he]
    · have ht : smallMask k (m ^^^ 2 ^ top m) = true := by simpa [smallMask,hzero] using h
      obtain ⟨s', hsub, hcard, hav⟩ := erase_val s (top m)
      have hm : ∀ x ∈ s', (m ^^^ 2 ^ top m).testBit x.val = true := fun x hx =>
        tb_xor_pow (hs x (hsub hx)) (hav x hx)
      have hsmall := ih _ ht s' hm (hInd.mono (coe_subset.mpr hsub))
      omega

/-- The instructions are a prefix code. Each instruction passes the unconsumed suffix to its caller. -/
inductive Instruction where
  | small : ℕ → Instruction
  | branch : ℕ → ℕ → Instruction
  | leaf : ℕ → ℕ → Instruction
  | fold : ℕ → ℕ → Instruction
  | borrow : ℕ → ℕ → Instruction
  | cover : ℕ → ℕ → ℕ → Instruction
  | invalid : Instruction

def firstInstruction (code : ℕ) : Instruction :=
  match code % 8 with
  | 0 => .small (code >>> 3)
  | 1 => .branch ((code >>> 3) % 128) (code >>> 10)
  | 2 => .leaf ((code >>> 3) % 128) (code >>> 10)
  | 3 => .fold ((code >>> 3) % 128) (code >>> 10)
  | 4 => .borrow ((code >>> 3) % 8192) (code >>> 16)
  | 5 =>
    let n := (code >>> 3) % 16
    .cover n ((code >>> 7) % (2 ^ (14*n))) (code >>> (7+14*n))
  | _ => .invalid

def firstNeighbor (m v : ℕ) : ℕ := top (m &&& R v)

def nextNeighbor (m v a : ℕ) : ℕ :=
  let row := m &&& R v
  top (row ^^^ (row &&& 2 ^ a))

/-- Force a numeral at the point where a mask or code is passed to multiple children. -/
def onNumeral {α : Type} (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | n+1 => f (n+1)

lemma onNumeral_eq {α : Type} (f : ℕ → α) (n : ℕ) : onNumeral f n = f n := by
  cases n <;> rfl

abbrev References := ℕ → Option (ℕ × ℕ)

def walk (references : References) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _ => none
  | fuel+1, code, mask, k => onNumeral (fun mask => onNumeral (fun code =>
    match firstInstruction code with
    | .small tail => if smallMask k mask then some tail else none
    | .branch v tail =>
      if 0 < k then
        match walk references fuel tail (clrv mask v) (k-1) with
        | some after => walk references fuel after (mask ^^^ 2 ^ v) k
        | none => none
      else none
    | .leaf v tail =>
      let a := firstNeighbor mask v
      if 0 < k ∧ neighborsWithin mask v a a then
        walk references fuel tail (clrv mask v) (k-1)
      else none
    | .fold v tail =>
      let a := firstNeighbor mask v
      let b := nextNeighbor mask v a
      if 1 < k ∧ neighborsWithin mask v a b then
        match walk references fuel tail (clrv mask v) (k-1) with
        | some after => walk references fuel after (clrv (clrv mask a) b) (k-2)
        | none => none
      else none
    | .borrow i tail => if references i = some (mask,k) then some tail else none
    | .cover n data tail => if n < k ∧ checkCover n data mask = true then some tail else none
    | .invalid => none) code) mask

lemma walk_sound {references : References}
    (hRef : ∀ i m k, references i = some (m,k) → P m k)
    (fuel code m k rest : ℕ) (h : walk references fuel code m k = some rest) : P m k := by
  induction fuel generalizing code m k rest with
  | zero => simp [walk] at h
  | succ fuel ih =>
    rw [walk, onNumeral_eq, onNumeral_eq] at h
    cases inst : firstInstruction code with
    | small tail =>
      simp only [inst] at h
      split at h
      · rename_i hsmall
        exact smallMask_sound k m hsmall
      · simp at h
    | branch v tail =>
      simp only [inst] at h
      split at h
      · rename_i hk
        cases hfirst : walk references fuel tail (clrv m v) (k-1) with
        | none => simp [hfirst] at h
        | some after =>
          simp only [hfirst] at h
          obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
          exact P_step' m v j (ih _ _ _ _ hfirst) (ih _ _ _ _ h)
      · simp at h
    | leaf v tail =>
      simp only [inst] at h
      split at h
      · rename_i hk
        obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
        exact leaf_step m v (firstNeighbor m v) j hk.2 (ih _ _ _ _ h)
      · simp at h
    | fold v tail =>
      simp only [inst] at h
      split at h
      · rename_i hk
        cases hfirst : walk references fuel tail (clrv m v) (k-1) with
        | none => simp [hfirst] at h
        | some after =>
          simp only [hfirst] at h
          obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
          exact fold_step m v _ _ j hk.2 (ih _ _ _ _ (by simpa using hfirst)) (ih _ _ _ _ h)
      · simp at h
    | borrow i tail =>
      simp only [inst] at h
      split at h
      · rename_i hborrow
        exact hRef i m k hborrow
      · simp at h
    | cover n data tail =>
      simp only [inst] at h
      split at h
      · rename_i hcover
        intro s hs hInd
        have hsize := checkCover_sound n data m hcover.2 s hs hInd
        omega
      · simp at h
    | invalid => simp [inst] at h

/-- The low 73 bits store the mask, the next four the bound, and the rest the instructions. -/
abbrev Chunk := ℕ

def Chunk.mask (c : Chunk) : ℕ := c % 2 ^ 73

def Chunk.bound (c : Chunk) : ℕ := (c >>> 73) % 16

def Chunk.code (c : Chunk) : ℕ := c >>> 77

/-- Every group is checked independently, without borrowing other chunks. -/
def checkGroup (group : List Chunk) : Bool :=
  group.all fun c => (walk (fun _ => none) 74 (Chunk.code c) (Chunk.mask c) (Chunk.bound c)).isSome

def GroupSound (group : List Chunk) : Prop := ∀ c ∈ group, P (Chunk.mask c) (Chunk.bound c)

lemma checkGroup_sound {group : List Chunk} (checked : checkGroup group = true) : GroupSound group := by
  intro c hc
  rw [checkGroup, List.all_eq_true] at checked
  have hp := checked c hc
  cases h : walk (fun _ => none) 74 (Chunk.code c) (Chunk.mask c) (Chunk.bound c) with
  | none => simp [h] at hp
  | some after => exact walk_sound (fun _ _ _ hbad => by simp at hbad) _ _ _ _ _ h

abbrev CertifiedGroup := {group : List Chunk // checkGroup group = true}

lemma certified_sound (group : CertifiedGroup) : GroupSound group.val := checkGroup_sound group.property

lemma groups_append {left right : List Chunk} (hleft : GroupSound left) (hright : GroupSound right) :
    GroupSound (left ++ right) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hleft c hc
  · exact hright c hc

lemma certifiedGroups_sound (groups : List CertifiedGroup) :
    GroupSound (groups.flatMap Subtype.val) := by
  induction groups with
  | nil => simp [GroupSound]
  | cons group groups ih => exact groups_append (certified_sound group) ih

def lookUp (group : List Chunk) (i : ℕ) : Option (ℕ × ℕ) :=
  group[i]?.map (fun c => (Chunk.mask c,Chunk.bound c))

lemma lookUp_sound {group : List Chunk} (sound : GroupSound group) :
    ∀ i m k, lookUp group i = some (m,k) → P m k := by
  intro i m k h
  cases he : group[i]? with
  | none => simp [lookUp,he] at h
  | some c =>
    have hc := sound c (List.mem_of_getElem? he)
    simp [lookUp,he] at h
    simpa [h.1,h.2] using hc

lemma verify_root {group : List Chunk} (sound : GroupSound group) (mask k code : ℕ)
    (checked : (walk (lookUp group) 74 code mask k).isSome = true) : P mask k := by
  cases h : walk (lookUp group) 74 code mask k with
  | none => simp [h] at checked
  | some after => exact walk_sound (lookUp_sound sound) _ _ _ _ _ h

end Threshold15Witness

end

section

namespace Threshold15Witness

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g0_0 : CertifiedGroup := ⟨[
  0x1c000000000000000000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part0 : PLift (P 0x0 14) :=
  ⟨verify_root (certifiedGroups_sound [g0_0]) 0x0 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root0 : P (rootMask 0) 14 := by
  change P 0x0 14
  exact part0.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g1_0 : CertifiedGroup := ⟨[
  0x1c000000000000000000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part1 : PLift (P 0x0 14) :=
  ⟨verify_root (certifiedGroups_sound [g1_0]) 0x0 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root1 : P (rootMask 1) 14 := by
  change P 0x0 14
  exact part1.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g2_0 : CertifiedGroup := ⟨[
  0x1c000000000000000001], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part2 : PLift (P 0x1 14) :=
  ⟨verify_root (certifiedGroups_sound [g2_0]) 0x1 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root2 : P (rootMask 2) 14 := by
  change P 0x1 14
  exact part2.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g3_0 : CertifiedGroup := ⟨[
  0x1c000000000000000002], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part3 : PLift (P 0x2 14) :=
  ⟨verify_root (certifiedGroups_sound [g3_0]) 0x2 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root3 : P (rootMask 3) 14 := by
  change P 0x2 14
  exact part3.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g4_0 : CertifiedGroup := ⟨[
  0x1c000000000000000005], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part4 : PLift (P 0x5 14) :=
  ⟨verify_root (certifiedGroups_sound [g4_0]) 0x5 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root4 : P (rootMask 4) 14 := by
  change P 0x5 14
  exact part4.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g5_0 : CertifiedGroup := ⟨[
  0x1c00000000000000000a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part5 : PLift (P 0xa 14) :=
  ⟨verify_root (certifiedGroups_sound [g5_0]) 0xa 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root5 : P (rootMask 5) 14 := by
  change P 0xa 14
  exact part5.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g6_0 : CertifiedGroup := ⟨[
  0x1c000000000000000015], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part6 : PLift (P 0x15 14) :=
  ⟨verify_root (certifiedGroups_sound [g6_0]) 0x15 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root6 : P (rootMask 6) 14 := by
  change P 0x15 14
  exact part6.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g7_0 : CertifiedGroup := ⟨[
  0x1c00000000000000002b], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part7 : PLift (P 0x2b 14) :=
  ⟨verify_root (certifiedGroups_sound [g7_0]) 0x2b 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root7 : P (rootMask 7) 14 := by
  change P 0x2b 14
  exact part7.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g8_0 : CertifiedGroup := ⟨[
  0x1c0000000000000000ba], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part8 : PLift (P 0xba 14) :=
  ⟨verify_root (certifiedGroups_sound [g8_0]) 0xba 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root8 : P (rootMask 8) 14 := by
  change P 0xba 14
  exact part8.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g9_0 : CertifiedGroup := ⟨[
  0x1c000000000000000077], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part9 : PLift (P 0x77 14) :=
  ⟨verify_root (certifiedGroups_sound [g9_0]) 0x77 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root9 : P (rootMask 9) 14 := by
  change P 0x77 14
  exact part9.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g10_0 : CertifiedGroup := ⟨[
  0x1c0000000000000001af], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part10 : PLift (P 0x1af 14) :=
  ⟨verify_root (certifiedGroups_sound [g10_0]) 0x1af 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root10 : P (rootMask 10) 14 := by
  change P 0x1af 14
  exact part10.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g11_0 : CertifiedGroup := ⟨[
  0x1c000000000000000375], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part11 : PLift (P 0x375 14) :=
  ⟨verify_root (certifiedGroups_sound [g11_0]) 0x375 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root11 : P (rootMask 11) 14 := by
  change P 0x375 14
  exact part11.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g12_0 : CertifiedGroup := ⟨[
  0x1c0000000000000006df], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part12 : PLift (P 0x6df 14) :=
  ⟨verify_root (certifiedGroups_sound [g12_0]) 0x6df 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root12 : P (rootMask 12) 14 := by
  change P 0x6df 14
  exact part12.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g13_0 : CertifiedGroup := ⟨[
  0x1c000000000000000dfd], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part13 : PLift (P 0xdfd 14) :=
  ⟨verify_root (certifiedGroups_sound [g13_0]) 0xdfd 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root13 : P (rootMask 13) 14 := by
  change P 0xdfd 14
  exact part13.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g14_0 : CertifiedGroup := ⟨[
  0x1c000000000000001eef], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part14 : PLift (P 0x1eef 14) :=
  ⟨verify_root (certifiedGroups_sound [g14_0]) 0x1eef 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root14 : P (rootMask 14) 14 := by
  change P 0x1eef 14
  exact part14.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g15_0 : CertifiedGroup := ⟨[
  0x1c000000000000002f7e], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part15 : PLift (P 0x2f7e 14) :=
  ⟨verify_root (certifiedGroups_sound [g15_0]) 0x2f7e 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root15 : P (rootMask 15) 14 := by
  change P 0x2f7e 14
  exact part15.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g16_0 : CertifiedGroup := ⟨[
  0x1c00000000000000f5eb], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part16 : PLift (P 0xf5eb 14) :=
  ⟨verify_root (certifiedGroups_sound [g16_0]) 0xf5eb 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root16 : P (rootMask 16) 14 := by
  change P 0xf5eb 14
  exact part16.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g17_0 : CertifiedGroup := ⟨[
  0x1c000000000000005fbf], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part17 : PLift (P 0x5fbf 14) :=
  ⟨verify_root (certifiedGroups_sound [g17_0]) 0x5fbf 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root17 : P (rootMask 17) 14 := by
  change P 0x5fbf 14
  exact part17.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g18_0 : CertifiedGroup := ⟨[
  0x1c00000000000001abfb], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part18 : PLift (P 0x1abfb 14) :=
  ⟨verify_root (certifiedGroups_sound [g18_0]) 0x1abfb 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root18 : P (rootMask 18) 14 := by
  change P 0x1abfb 14
  exact part18.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g19_0 : CertifiedGroup := ⟨[
  0x8103080a30107204470d16281808bc000000000000037dfd], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part19 : PLift (P 0x37dfd 14) :=
  ⟨verify_root (certifiedGroups_sound [g19_0]) 0x37dfd 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root19 : P (rootMask 19) 14 := by
  change P 0x37dfd 14
  exact part19.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g20_0 : CertifiedGroup := ⟨[
  0x1020487040c3011448210003c60d8bc00000000000005b7df], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part20 : PLift (P 0x5b7df 14) :=
  ⟨verify_root (certifiedGroups_sound [g20_0]) 0x5b7df 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root20 : P (rootMask 20) 14 := by
  change P 0x5b7df 14
  exact part20.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g21_0 : CertifiedGroup := ⟨[
  0x204408285070d2408311182c9890e10280abc0000000000001e7bf7], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part21 : PLift (P 0x1e7bf7 14) :=
  ⟨verify_root (certifiedGroups_sound [g21_0]) 0x1e7bf7 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root21 : P (rootMask 21) 14 := by
  change P 0x1e7bf7 14
  exact part21.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g22_0 : CertifiedGroup := ⟨[
  0x301124060c080c691103858a04147939bc0000000000000bff7e], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part22 : PLift (P 0xbff7e 14) :=
  ⟨verify_root (certifiedGroups_sound [g22_0]) 0xbff7e 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root22 : P (rootMask 22) 14 := by
  change P 0xbff7e 14
  exact part22.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g23_0 : CertifiedGroup := ⟨[
  0x2040c20583142460504048111e3a2967c00000000000057df7e], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part23 : PLift (P 0x57df7e 14) :=
  ⟨verify_root (certifiedGroups_sound [g23_0]) 0x57df7e 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root23 : P (rootMask 23) 14 := by
  change P 0x57df7e 14
  exact part23.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g24_0 : CertifiedGroup := ⟨[
  0x161c1822a3c68d1814301005c5121240714abc000000000000b5feef], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part24 : PLift (P 0xb5feef 14) :=
  ⟨verify_root (certifiedGroups_sound [g24_0]) 0xb5feef 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root24 : P (rootMask 24) 14 := by
  change P 0xb5feef 14
  exact part24.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g25_0 : CertifiedGroup := ⟨[
  0x489244888f0c0c1010e58a9014104001a30994bbc0000000000007fb7df], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part25 : PLift (P 0x7fb7df 14) :=
  ⟨verify_root (certifiedGroups_sound [g25_0]) 0x7fb7df 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root25 : P (rootMask 25) 14 := by
  change P 0x7fb7df 14
  exact part25.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g26_0 : CertifiedGroup := ⟨[
  0x2041c346081e1c58304485090004b950a50898bbc000000000001b6ffbf], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part26 : PLift (P 0x1b6ffbf 14) :=
  ⟨verify_root (certifiedGroups_sound [g26_0]) 0x1b6ffbf 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root26 : P (rootMask 26) 14 := by
  change P 0x1b6ffbf 14
  exact part26.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g27_0 : CertifiedGroup := ⟨[
  0x70e1e30587120c301084088d0020b15244c299bbc0000000000026ffbfb], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part27 : PLift (P 0x26ffbfb 14) :=
  ⟨verify_root (certifiedGroups_sound [g27_0]) 0x26ffbfb 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root27 : P (rootMask 27) 14 := by
  change P 0x26ffbfb 14
  exact part27.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g28_0 : CertifiedGroup := ⟨[
  0x70e1e1c8860210992123480b00202992c56a9b7c00000000000a6feff7], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part28 : PLift (P 0xa6feff7 14) :=
  ⟨verify_root (certifiedGroups_sound [g28_0]) 0xa6feff7 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root28 : P (rootMask 28) 14 := by
  change P 0xa6feff7 14
  exact part28.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g29_0 : CertifiedGroup := ⟨[
  0x78f0c182040e58a902814898005c40e060899a183458adbc000000000005fbfdfd], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part29 : PLift (P 0x5fbfdfd 14) :=
  ⟨verify_root (certifiedGroups_sound [g29_0]) 0x5fbfdfd 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root29 : P (rootMask 29) 14 := by
  change P 0x5fbfdfd 14
  exact part29.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g30_0 : CertifiedGroup := ⟨[
  0x160cd1a3860d942010916323888604040171e30509cbc00000000001fd7de5f], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part30 : PLift (P 0x1fd7de5f 14) :=
  ⟨verify_root (certifiedGroups_sound [g30_0]) 0x1fd7de5f 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root30 : P (rootMask 30) 14 := by
  change P 0x1fd7de5f 14
  exact part30.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g31_0 : CertifiedGroup := ⟨[
  0x708321408120405043a78b951a2431a3860594044800fda00d601a655873c000000000077b5eff7], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part31 : PLift (P 0x77b5eff7 14) :=
  ⟨verify_root (certifiedGroups_sound [g31_0]) 0x77b5eff7 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root31 : P (rootMask 31) 14 := by
  change P 0x77b5eff7 14
  exact part31.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g32_0 : CertifiedGroup := ⟨[
  0xa0b26487870a088982c541861a78490020061c146c719dbc00000000005b7ffeef], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part32 : PLift (P 0x5b7ffeef 14) :=
  ⟨verify_root (certifiedGroups_sound [g32_0]) 0x5b7ffeef 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root32 : P (rootMask 32) 14 := by
  change P 0x5b7ffeef 14
  exact part32.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g33_0 : CertifiedGroup := ⟨[
  0xd9a2648b870c0489f380cb14003c60d3c201100828e99dbc0000000000fedfb5df], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part33 : PLift (P 0xfedfb5df 14) :=
  ⟨verify_root (certifiedGroups_sound [g33_0]) 0xfedfb5df 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root33 : P (rootMask 33) 14 := by
  change P 0xfedfb5df 14
  exact part33.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g34_0 : CertifiedGroup := ⟨[
  0x19323841b287490d184431808141202e68b01165478313b400818165507200059a066d933c00000000012ffefbfe], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part34 : PLift (P 0x12ffefbfe 14) :=
  ⟨verify_root (certifiedGroups_sound [g34_0]) 0x12ffefbfe 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root34 : P (rootMask 34) 14 := by
  change P 0x12ffefbfe 14
  exact part34.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g35_0 : CertifiedGroup := ⟨[
  0x4c9010c0c1000a6ce9a20446841478417387cb0e1e2d0ed0290035106212161c8001d6299a67d183c0000000002fdcfedff], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part35 : PLift (P 0x2fdcfedff 14) :=
  ⟨verify_root (certifiedGroups_sound [g35_0]) 0x2fdcfedff 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root35 : P (rootMask 35) 14 := by
  change P 0x2fdcfedff 14
  exact part35.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g36_0 : CertifiedGroup := ⟨[
  0x16648092c54f911a303971e3810340684182814e81148b682c81a007240c8a44c990000658a659a06708001a675a2609043c0000000005b7fbffbe], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part36 : PLift (P 0x5b7fbffbe 14) :=
  ⟨verify_root (certifiedGroups_sound [g36_0]) 0x5b7fbffbe 14 0x4 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root36 : P (rootMask 36) 14 := by
  change P 0x5b7fbffbe 14
  exact part36.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g37_0 : CertifiedGroup := ⟨[
  0xa95422c605080d1a21c20b078a459d5a000000000e286359f9,
  0x1e3c10208003118316243940a88f921c740913054be534c00391847da364080798001e67d9268da1204893c7908b18151a210382033a0629165d163c000000000eedf75bfb], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part37 : PLift (P 0xeedff5bfb 14) :=
  ⟨verify_root (certifiedGroups_sound [g37_0]) 0xeedff5bfb 14 0x30001099 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root37 : P (rootMask 37) 14 := by
  change P 0xeedff5bfb 14
  exact part37.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g38_0 : CertifiedGroup := ⟨[
  0x3cc322428894124098f447811b005868c061a6a07a0000000007485fb65d,
  0x111a6ca0906411122c387a11631198080929d3c00b9a0db4000c30c84b3cd0108d0011b068bb3cc51000035a168d9d659133c000000002f6ddffe5d], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part38 : PLift (P 0x2f6fdffe5d 14) :=
  ⟨verify_root (certifiedGroups_sound [g38_0]) 0x2f6fdffe5d 14 0x300010c9 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root38 : P (rootMask 38) 14 := by
  change P 0x2f6fdffe5d 14
  exact part38.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g39_0 : CertifiedGroup := ⟨[
  0xb973260a14263c70d2c5460b3a250049a89a45a0000000015b3f8fa50,
  0x10cab0098f121cb122a4070d1605a856819b7a00000000118a6debf2,
  0x1233acc31a3460808807143a492a4365cc162a3c08b0624305ca0048cc32a839039000b34aceb2640263c4872c4868c2a0c3016a6da0664a27c0000000035abfdfbfa], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part39 : PLift (P 0x35bbfdfbfe 14) :=
  ⟨verify_root (certifiedGroups_sound [g39_0]) 0x35bbfdfbfe 14 0x14000c384001011 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root39 : P (rootMask 39) 14 := by
  change P 0x35bbfdfbfe 14
  exact part39.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g40_0 : CertifiedGroup := ⟨[
  0x13153c1d223062c509447c294044800f0236a9a5a000000005dc434aeaf,
  0x264c50a288c4834484d162444599003cf0d4010d82cba000000000f4e5eae1d,
  0x48e2160d01a367c5041284a1c4664b12040668f7a000000000b9e568e1f,
  0x60c0224254504407d21204207878a35995a00000000178624a79f,
  0x2461587421048910a02c5890a0e08aa33e6c28416647930022e9c6002cc7b108191ac0001966da0671893c000000001f9e6eafbf], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part40 : PLift (P 0x5fdf7eafbf 14) :=
  ⟨verify_root (certifiedGroups_sound [g40_0]) 0x5fdf7eafbf 14 0x24001c2840050f1000c4c40010c1 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root40 : P (rootMask 40) 14 := by
  change P 0x5fdf7eafbf 14
  exact part40.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g41_0 : CertifiedGroup := ⟨[
  0x46cb24cc32187ce1d2650b8d0298d8a3c20ca3245928f0c0ee907a0000000068faddb55e,
  0x65a763d04e90214291a312203050440f27088121b166408daa3d967a0000000099ca4def76,
  0x191d494c85042100e081921d36306831715124ec0081a460d10428965a00000000fd2a417d7c,
  0x998f413263c752232e5d00832146817a3d9660d105a0000000059e3d1f12e,
  0x448007596489a463d275a00000000bcaad5a83a,
  0x64999e695977a0000000060e9c5e87e,
  0x1747500918f4090c0a092a41e38a0b0c05a8965d986001ed032c8d900246598f481193800000000312bd4fa7e,
  0x2565d185600000000302394e062,
  0x1c38c98365ca164a3c60b40109028a25065800000000210bd5da5c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part41 : PLift (P 0xfffbddff7e 14) :=
  ⟨verify_root (certifiedGroups_sound [g41_0]) 0xfffbddff7e 14 0x44003c003444d3b002c464009041001c144005099000c384001109 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root41 : P (rootMask 41) 14 := by
  change P 0xfffbddff7e 14
  exact part41.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g42_0 : CertifiedGroup := ⟨[
  0x508ca00cb0482034414043064ba112181b524c7b28c050c003d966859946c8001665da1631253800000001230fd7965d,
  0x7526631001133a93314290a112203014c90103208891d4e68218aa3d947a00000000f62557975e,
  0xd4a1a64002cceb0000819865187691837a0000000153275bb18f,
  0x99004093263a7528f121c68118a09242a0e698689945a00000001762136b39f,
  0x55a4681a7689945a00000001f52035b2cf,
  0x9d395201d3224200b110c0c23d1889a00b3068da01231a9422444386263c1014c90b151a30483509ca1baa81a26000a184485a6600997c00000001f72a7fb3df], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part42 : PLift (P 0x1f76fffb7df 14) :=
  ⟨verify_root (certifiedGroups_sound [g42_0]) 0x1f76fffb7df 14 0x2c00243040070d100141440030b900044c8f1 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root42 : P (rootMask 42) 14 := by
  change P 0x1f76fffb7df 14
  exact part42.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g43_0 : CertifiedGroup := ⟨[
  0x4c800999368da5580000000268841b31d9,
  0x296419944900792661420004ad4b20c9346cdb001f649234a19a3a0000000368de1f31db,
  0x12a30804ac82068d1930a1294363890c164432009144b00d3300196252066d1c3a00000003699f175a5b,
  0x20248861c114a8009c08d0e2cc851081195264ae9b5a00000003898a2f6bf3,
  0x4c802ad2a0000818764d9566da27a000000016d2e285bbb,
  0x1122a931f46650040a50c080088d9a06545879a35925a000000004d8f3c2bbb,
  0xe9d1c38c9826486894a80a1b084058c9a191d3a6471324604254050d8c0a340c544803092b3a64708304c08b1a2420518483034094a1baa89a969d8308aa0001ccab30d134a8d10804d130c1c19f106130500a4d9d164090eaa95233c00000002edaf3d7bfb], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part43 : PLift (P 0x3efff3f7bfb 14) :=
  ⟨verify_root (certifiedGroups_sound [g43_0]) 0x3efff3f7bfb 14 0x34002c504009089001c3840050f1000c00043a509 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root43 : P (rootMask 43) 14 := by
  change P 0x3efff3f7bfb 14
  exact part43.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g44_0 : CertifiedGroup := ⟨[
  0x4ec5a00fb2089935074e172458d101e1c89f4a285819a8d8014348c3a2a40059a34a19c46c887a00000001b8bcefcf82,
  0x16292234e852992a404021ca8e0c0e10d9d0058311ca0006da16659c445283a00000005ba3a635dd5,
  0x204138a2a8ce1c4878d160c4408b3a2461f005d282ca003acfb0e400258c6951b3a00000000b8fce31ec7,
  0x486d3805094e9e2c48d062e70a8f100889f4626e845a00000001b8fce68355,
  0x55a46650328387044928f20243243a64b9510300849a51aa7a0000000430baf593d6,
  0x55a8465006580e1c49d505ca8f18205040405e9a651aa7a0000000500b6f39796,
  0x5d9a6000319665daa78000000042884d395d5,
  0x15332d43028d9a187c8942c48ba80c2880238a9199003c084ba00059976312a6949e7a0000000528ded795d7,
  0x28665aa601045800000005209e161057], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part44 : PLift (P 0x5bafeffdff7 14) :=
  ⟨verify_root (certifiedGroups_sound [g44_0]) 0x5bafeffdff7 14 0x44003c00343a50b002c484009139001c164005071000c264001029 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root44 : P (rootMask 44) 14 := by
  change P 0x5bafeffdff7 14
  exact part44.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g45_0 : CertifiedGroup := ⟨[
  0x4880a7908b4c9118c4428182027420e9a026661007d80016675a26918011b3cc124c4034291648d2123da97a000000025ee552df3e,
  0x8da66a18060b24686a000f67da63e4c0872c0079e100c11c34446c546d43001e609266308a7a0000000b48f65ab59f,
  0x4cd4304800a5a06014223c7295064c0c165803540d3304c4b00296818a499033a0000000b499752de1f,
  0x206092640040d4b0810b16344cc190e24ea006554912838082aa91a27a0000000a55277a469f,
  0x2663528611a0000699f635956a1ab7a0000000949b73a6e94], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g45_1 : CertifiedGroup := ⟨[
  0x2960d1d40052d03000081a96598b609a27a0000000b0d275aee1c,
  0x16665a26a182580000000304b67aab04,
  0xd2001566520689a8780000000305a720a78e,
  0x2c8e240942014b2c902014352a4d13304478e50750082c1c6818a0da260050cc234cf900226a18b424857a0000000305b76aefae,
  0x1c61d2862185580000000300b50a69ba], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part45 : PLift (P 0xb5ff7faffbf 14) :=
  ⟨verify_root (certifiedGroups_sound [g45_0, g45_1]) 0xb5ff7faffbf 14
    0x130011000f0a1003408523002c4c4009001001c1840050f1000c4240010b9 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root45 : P (rootMask 45) 14 := by
  change P 0xb5ff7faffbf 14
  exact part45.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g46_0 : CertifiedGroup := ⟨[
  0x918949d8f459050a9d3a11640486508cc9e10100c51e8046c050a9d3a11640486508cc9e10100c536c08405284288f659ac7a000000139bca47cf76,
  0x2c889244b0527305849034a51a44a3c7083e0ea97600f489274a583480815a00000013bd8dc7cf0a,
  0x5921400f4859f40c2208000831e90b2cd3352c0095ac6691125d9e5a0000001362cdc7cd5e,
  0x3d146252765d00792163d14405270c904a1107881a04482017a3d1465dac7a00000013b24795cf56,
  0x276a51640266050a48181254e79110120d3017aa59665d8c5a00000012f54dc31e4e,
  0x3c9331e803c933149c324447881a04484834c05e8f65d945800000001f54495964e,
  0x34591940164658059196052c6792178000000115346d3910e], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g46_1 : CertifiedGroup := ⟨[
  0x7a2880081914a196465a278000000118506d3931e,
  0xda448003d9646d9e499995800000001c44a57924e,
  0x14253668c972c509111e31a803d1444988489a84a6cd192e58a0f184431204f44a007a32c325094d9a325cb141e308862409e9e485ac61180958095864b19e485103a00000011e64ed7935e,
  0x81864250f49d225800000000f549c48354], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part46 : PLift (P 0x17ffdfd7df7e 14) :=
  ⟨verify_root (certifiedGroups_sound [g46_0, g46_1]) 0x17ffdfd7df7e 14
    0x54004c004440400f121003414400b0c154c009071001c3e4005119000c0a40010e1 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root46 : P (rootMask 46) 14 := by
  change P 0x17ffdfd7df7e 14
  exact part46.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g47_0 : CertifiedGroup := ⟨[
  0x4a11079324027421844281827a3d144000892b4cc6200042cf34cc41e42252060298103208939a0860e929a02160d1a4288f651aa7a00000026f66557975e,
  0x19485a86990014b3acd1a304c8a918a0e992c510081e1c6819a9180510f4a1a647883780000000353675ab18f,
  0xb30026659a1665835600000000536358b18b,
  0x1086a2881648101a898f121cb142234a830405aa06a199606a00156a1a065118360000000301277ab39e,
  0xd4510000c45594681997400000000012378b39e,
  0x999e10250a60e541804410c011af54300f30093200810f1e946890e754014c3091507151330c0d4a112489082a9945a0000002d666136b39f,
  0x3c204a14c1ca830088220024dea846502a54f080e98483428822000580938aa11946daa7a0000002d676a68139f], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g47_1 : CertifiedGroup := ⟨[
  0x4ac01a8ca36d53068056c6a32804ac1a00136351946daa69da27a0000002fa62a7da09a,
  0x50c6a408ca00d0002569d9548998651ab5a0000002da72b3d300b,
  0x512a4192240a242832015b0c800518d4b5a26a5a67a0000002ee60179b05d,
  0x27400646d276ada2560000002d84081c3247,
  0x946d224a500898646d03c84a00050d132ccdb54c000916689296b4a6780000002fc4485db24f,
  0x4a18002a61994679a6560000002f40485cb045,
  0x276a5924ad14580000000ec44035124b], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part47 : PLift (P 0x2ff76fffb7df 14) :=
  ⟨verify_root (certifiedGroups_sound [g47_0, g47_1]) 0x2ff76fffb7df 14
    0x6c0064005c00542a50332c0130e900440e400f041003422400b0d10024001c5ad12484005000316b1440010b9 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root47 : P (rootMask 47) 14 := by
  change P 0x2ff76fffb7df 14
  exact part47.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g48_0 : CertifiedGroup := ⟨[
  0x919c605055600000001b834254423,
  0xf246cba5c80a4e192024a40d23127828b02f4ba5cc04ec4a168a91cc00792363d2e671283800000041b874a5ce67,
  0x3064e9ca8a488c81a003c38b0a0a29d76000000019824258ce5,
  0x1418802509d21b2c5438b0015e93607246803c91b149c32420a011b4624f051605e8f6592e60024cdb1285a2a4008d9b6050541cac7a0000005199486feee7,
  0x276a9985600000005a10d002ae2,
  0x3927400e66100a980250e66127681a4602560256312a69d063800000005b12d0a7ae6,
  0x9500450c495aa7600000005202c0e5ac4,
  0x1869985091200012120e1c51b0ca13a62c61110263c103aaa9a06000a9a663da84611a3a00000005dd2d4d8ced], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g48_1 : CertifiedGroup := ⟨[
  0x256a980027689a46004ac0091986058e615837a00000015bd2d0f542b,
  0x234390129410142860b4a8150e4624d06240a298679a65a00000015696d0f5e44,
  0x2c9030680a001a4ccba05d00592060d266a99e78000000155945c3d02e,
  0x1e41024480099a0489aa6258f58000000145d4d468a2e,
  0xb20c84a16803c93330803c9334e8c58b4cb111e204428c06243018a598e695812872448003d894b19649da43800000014fc4547da6e,
  0x152000f69d89489965600000004c44047da6a,
  0x3064e9d324468850b06b0125204428c9a39165800000014fc00435c6c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part48 : PLift (P 0x55fdfdeffeef 14) :=
  ⟨verify_root (certifiedGroups_sound [g48_0, g48_1]) 0x55fdfdeffeef 14
    0x74006c00642ec017141005414573004c004011039003c1a400d000b000909144ca9001c3840050003000103958cf9 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root48 : P (rootMask 48) 14 := by
  change P 0x55fdfdeffeef 14
  exact part48.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g49_0 : CertifiedGroup := ⟨[
  0x1689a608016c002da467dac7600000110118a0c69f4,
  0x3a95203918400e6001cd2330d0360c00e9531a84100146818d4a9193600000104312b1c79f4,
  0xb6959d740000010030221449f4,
  0x1f63582560000000001b3187894,
  0x1348d9d6998258000000004bb3187c94,
  0x102030611941ca8e0c42c0c9d3e4d60d9a41007523495993238a18422c630088d51b3a4898220946d54cc01c9834696238400412a6c1a6480867a000001146bbb1d7cd4,
  0x1648926405a010a4cd1b2c8264153223e84c0b06911942c1050805147b2eceb00206918d44d16470a95a000000025fb3d8fdbc], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g49_1 : CertifiedGroup := ⟨[
  0x50a4280286469d21b166421004222a945900919649d000834ec50a42c0c8b0a193a34848210042229f6b18f4b9860804ec00918a67dac641073a000001529b8a4dedf4,
  0x276959d609a4e982000081a4635a76a98095b04152320d905a00000114bfab1d7528,
  0x290f4411440ba5c8036d720010601063d17675a3659a6780000004068aaddb55c,
  0x311640a2001b6598f465ae7600000040202add9554,
  0xc34893b5287a0004ac834ec0000b6918f69dac65d2e7a00000152b82395ed74], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g49_2 : CertifiedGroup := ⟨[
  0x48d124ecb200420016681a269d8f4b9aa5a00000056d5085db55c,
  0x224912763d0012b000f661a269d974b9aa5a00000056f52185b55c,
  0x2249daa60003da4689276b9b05800000146d40809fc6c,
  0x5a0c94a0183188304001687b52d1348d3b00266c1834410a3600000116fc0001dd7c,
  0x4ec3062040284149d324468818b04222a97400000106dc00010d7c,
  0x294182000e6a5a269da55600000116ec0001d978,
  0x8927695174b9305800000146ed0081a868], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part49 : PLift (P 0x176ffbbfdfdfd 14) :=
  ⟨verify_root (certifiedGroups_sound [g49_0, g49_1, g49_2]) 0x176ffbbfdfdfd 14
    0x94008c0084007c2eceb0074404b3006c2840190c9005c3e4015001314b424011039003c38400d169002c00245a401001c0014000c44c0010e14eca9
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root49 : P (rootMask 49) 14 := by
  change P 0x176ffbbfdfdfd 14
  exact part49.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g50_0 : CertifiedGroup := ⟨[
  0x288a4a8d9b34405060494e173e4408b2c022a37400000000289cc31e47,
  0x4e8cb15224060b0e182806a4da55400000000a8106b1ae3,
  0x3e8005d9d495a77400000000a8b0e91a05,
  0x4882a0150015276959d7400000000b8b0c814a3,
  0x128e22a9220950091a5485caa3182c507041403534ceb001661524670917600000000b8b4ea1ea7,
  0x759566991560000000008f42a1aa3,
  0x7da568dac5600000030b8a4478c02,
  0x918d47d2d400f4052c603a5a8b16244cf91562969b583478716062a36a19c603a001061da36b1253800000039b8bc6fac82,
  0x4a94d9b3459427227cb9c4848a8f8a2d2c5600000011b09ce68802,
  0x3068d9e67d255600000104aac4118b52], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g50_1 : CertifiedGroup := ⟨[
  0x699e63d21400188f342c24405064a90f1d4e448090405ab0631966a9809580758243d1f6110b3800000104bae4539f56,
  0x1d6918f4511a56000000001264529716,
  0x1c4016671284b582560000003180b46aa304,
  0x71286b180406a2c58f93223c90256b169b3c344008a71286003cc035892946c003d09471ac619273800000039a8fc6ea345,
  0x485934452f40014c6b3e90a3c9038f14295821000aa112340848a3d5890e040162a910932844682102824d000f651a1478af665a87a000000891af67ab797,
  0x30675a754000001008022589582], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g50_2 : CertifiedGroup := ⟨[
  0x194a1012800c19d6318260286051541c8608084652864513360000010180267a9796,
  0x156a19954000001018002218796,
  0xa3001469d9d6212a56000000058026798594,
  0x8401f6050015332c123cd4300166651e6a90c20284652a64513360000000508f65b9187,
  0x210051994a1aa54000000050026598185,
  0x1c4491f60103e8000b322d43368e3001664da547480711e4a184408ac780000001920fc4fa1d7], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g50_3 : CertifiedGroup := ⟨[
  0x10b4a8a2013b2692a188044510000643582611a16bdaa7a0000019ca2847bb1d5,
  0xd685a8449144028679094002000f685924a1944bdaa7a0000019d22c036b397,
  0xb342c0059a16a92f66d28580000009d0258681397,
  0x3d906859b4bd2a5800000095825809b356,
  0x858001216352b4bd9b580000009d82182131d5,
  0x12161c3a74e5481e101940942007840315632483874e9ca903c20328128400f0806292404a0883200050d0b1ac0f4851e249aa4bd947a0000009d82d835b3d7,
  0x3874e9cb153c4c80922180807a311b4a92c580000001480c86f12c3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part50 : PLift (P 0x1bdbafefffff7 14) :=
  ⟨verify_root (certifiedGroups_sound [g50_0, g50_1, g50_2, g50_3]) 0x1bdbafefffff7 14
    0xe400dc00d42640330b100c4224cb00bc34402d0e900ac4291900a4009c58d0a14402500230021001f08154d6348401d169006c0064484221640170015001309158cb90044003c00342e4430a400b0009000708100140c40030d900043c56260c71
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root50 : P (rootMask 50) 14 := by
  change P 0x1bdbafefffff7 14
  exact part50.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g51_0 : CertifiedGroup := ⟨[
  0x48c5a26982003062d8003062da467dac7400000110118a0c69f4,
  0x1230024651a06352a520000000411081c31d4,
  0xc4752a400c6391840018c7300018c7348cc340d83002461d2a63508340000010431291c79f4,
  0xc18b6959d720000010030221449f4,
  0x1b4412a6c1a65400000104401b1d7804,
  0x134393068d2c54000001100a8a0d6814,
  0x60cea4692b00216a99d411a00104c193675a5601b6110d4852a464a676000001146aab1d7814,
  0x70c0e1c85820587d5193a5098d19141d47d3048c9054000001140bb3197000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g51_1 : CertifiedGroup := ⟨[
  0x13a0a982013b00246299f6b19056000001109b8a0d6520,
  0x196919649d00030641a760060c00c18b691a7601268d2127dac74000001129b8a450d74,
  0x4080065a0691a7601b68d212a51654000001029b0a410d74,
  0x2564d274c103a8304000c1a06918d69daa600e495b0415233400000104bb2b1c7520,
  0x276959d7200000100ba22144520,
  0x2e6290f44114412a2e97200db5c8254010601063d17675a3659a6760000004068aaddb55c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g51_2 : CertifiedGroup := ⟨[
  0x190c4590248a2001b6598f465ae7400000040202add9554,
  0x2492b20d3b0c100183003062da463da76b1975600000112b80395cd74,
  0x5198691276a50f54000001029801118d74,
  0x81a46892765900123108048c009196681a269d8f4b9aa5800000056d5085db55c,
  0xc3449224ec7a00256000918f661a269d974b9aa5800000056f52185b55c,
  0x91a249daa61520153002a63da4689276b9b05600000146d40809fc6c,
  0x2a699b060d105200000116580001d12c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g51_3 : CertifiedGroup := ⟨[
  0x2216832528058983188054d82000842d0f6a5a2691a77400000116fc0001d97c,
  0x1224ec064042169124893b04123428a97200000106dc00010d7c,
  0x1c94a039304000318e6a5a269da55400000116ec0001d978,
  0x2a68927695174b9305600000146ed0081a868,
  0x41913475255600000000a22a3940d1,
  0x23611000cb2a93b10c6a38804ed2a011b08800659549d886710d4499f7800000000aaba3d69f1], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part51 : PLift (P 0x75effbbfdfdfd 14) :=
  ⟨verify_root (certifiedGroups_sound [g51_0, g51_1, g51_2, g51_3]) 0x75effbbfdfdfd 14
    0x35003306100c400bc00b400ac00a4144bb3ac0271012cc0250a1008c324021001f1733e401d001b14b424019001701b208390054004c1e97300440e4e1003c0034002c3840091010cc01001c0014000c3251300043853a2a58b
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root51 : P (rootMask 51) 14 := by
  change P 0x75effbbfdfdfd 14
  exact part51.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g52_0 : CertifiedGroup := ⟨[
  0x122001863524651277200000000b0051a31d4,
  0xda001366d99481a75200000000a10b1c3214,
  0x9451194812440206650035944000359468199691a86000499b69da53400000001b10f1e3396,
  0x690001461d20665a8720000000101271a3392,
  0x91946658449d2a5600000004b02a1c11d5,
  0xdb10800611469da27200000000862d1f1102,
  0x122508a2001366da8413a051000a350d1348d0332c14401449da26911d3400000001972f1f3502,
  0x14665206a1a2520000000107271a3102,
  0x2564d0c401216412a5600000004b22a1d1501], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g52_1 : CertifiedGroup := ⟨[
  0x50d0a328284650081894001281232c3318ca33cc0069844958c4851d3400000001236f1f3654,
  0x10a002062514479a8720000000103671a3210,
  0x6d966792163d195400000000124e568716,
  0x256851e431000d33c90b0000699e68592601e6850a23d947400000200b244579756,
  0x116311e6859652000002008240479352,
  0x649d8c4c5165400000200b200431554,
  0x22611264310069226990001a6859e499809d8140d08249947400000000c66557135a,
  0x1168526431165200000000c600431158], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g52_2 : CertifiedGroup := ⟨[
  0x42932188044c324c8489109939e4261110080c3017a49947400000000c6691d135a,
  0x1e6852640136a10009a449434cd0306c00a1a668122424965400000001c7404fb35a,
  0x1130c932128441e4e98220444008d0c0de927200000000c7400d335a,
  0x113049331a8044c124c93a10c208284c9052208801827a35aa65919580000002fd72243355c,
  0x4e843084c9052220682180609e975200000000d60581255c,
  0x1430028689a4605035200000001960685241a,
  0x1431481a3082040d124a10085a8480d105010c192e8448606d4933cd330103128003599481a4689273400000001d74785265e,
  0x3a9224074f084c91098325c6816a0d0a602060924489093200000000576380271e,
  0x892040f20020689ad699a95400000022c76701025a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g52_3 : CertifiedGroup := ⟨[
  0x10a4c8621224426428121e44282030405ea8465ad5600000025576280171e,
  0x91a249d8f40226192640920018691a249d8099834410a23d977400000000f70385955c,
  0x206892763d195200000000e702019158], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part52 : PLift (P 0x2fff76fffb7df 14) :=
  ⟨verify_root (certifiedGroups_sound [g52_0, g52_1, g52_2, g52_3]) 0x2fff76fffb7df 14
    0x3900370a354803500330031002f002d04100ac3a5531eca300a42640270025153328d9008c0084007c2ed534a57b0074006c00642ec0171415cd5258401500131535e932004011000f000d000b12954c1a5ec390024001c0014000c0c40010e954d125eca9
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root52 : P (rootMask 52) 14 := by
  change P 0x2fff76fffb7df 14
  exact part52.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g53_0 : CertifiedGroup := ⟨[
  0x26c2a228032c42000d6659f6b595540000013000822a2fb6,
  0x26c8a000d67da14b5a354000001300ac20a21a7,
  0x1368d9146d05427838b328ca891a0420800f40085a362105427838b328ca891a0420800f4fb5ad5b011b00236799f6b5044010236000001380aca2e2bb7,
  0x6d8048d934b13054000001181888280ca5,
  0x50a2408f332624dad48ac68e022cc859b600000828104a0c6e26,
  0xd2508064cd20032669246a1b062d15580000053b358d264802,
  0x14200246a1b065522560000092914092e640a,
  0x1431095a0143039254b13068d327600000d192c002e610a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g53_1 : CertifiedGroup := ⟨[
  0x56cfa64c425a800c9a36c100918002b6b59f4c9886a18176000005393ca126650a,
  0x60c00958e4b1306c99d54000005183c20206508,
  0x1f68d256ad3356000008283da90c6100,
  0x46cfb0080079a1665000236111e6019a47da876000009052ace300b93,
  0x752565500033675a36950043930760000090138ec2a4315,
  0x2566930631114a995560000010530ce325017,
  0x3491a0025631114a9844858056000001052a8e125417,
  0x1d69580cd9d4012543930740000090122ac0a4503], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g53_2 : CertifiedGroup := ⟨[
  0xcd1d4c10008a50ccb0750075004950c4c191655aa760000090532ae3a5503,
  0xcd9d4312a6850054000008051aa63a1001,
  0x508d20c921469001d0844921695ab780000052b22cd064588,
  0xada640004d1d699a54adb3780000082862e90c6d1c,
  0x56d6b3a8042804294356d6b348fb012a66c9a568d90a11a47d214ad12360000092922ec0e6c94,
  0x79b062d1a54000009292064046c04,
  0x1d64dab41d215600000829222c0e2480,
  0x154ad02a80d4001ad5b2ac004851e2512d6a182a80095956c18e36000001293260346f97], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g53_3 : CertifiedGroup := ⟨[
  0x2b601216351454000000081200342595,
  0x16b4a949243c745091a059ad04ade9476000008283060146e06,
  0x953340d224ada67600000828756908060e,
  0x12b44cea012200020e92b64cab0025689a6200940126678917600000c00756d2a068f,
  0x4c999223c74195121c0806a6991540000040045652a028b,
  0xb493312a129d36689911ad55a088aa0020635336ad125a9501b30cc48804689a456754111ac02552ad13002d6ada8401264251e3a00000d2b756d2e2315,
  0x65224992b401e499ab41124c803400085ab67926631996b5947800000028776b1c371e,
  0x4999446903290a001b601b6112166580499a87600000401630f16161f], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g53_4 : CertifiedGroup := ⟨[
  0x9900958000d6a1a4655a2669145600000001752434368f,
  0x48c0a508ca001b66528601044c9955600000401750e361017,
  0x69874210188007594469874c9a17600000400462c3e119b,
  0x12364c420e8001932ac3b0c9000326559261d80012169894635995600000400570e3e259f,
  0x32611026511a540000040056043a049d,
  0x30c3b288d20015689944000c99561d89067910800819212a1038d02f40089a069894665a8760000040147673a339b,
  0x224000c9876758c44daa580000040475292c348d], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part53 : PLift (P 0xdbf7fff3e7fbf 14) :=
  ⟨verify_root (certifiedGroups_sound [g53_0, g53_1, g53_2, g53_3, g53_4]) 0xdbf7fff3e7fbf 14
    0x134012c0124011c50c045129010c1240410c100fc3c55300f45257b00ec164039003718300d4524621c40330031002f0d364cf900b400ac00a464c03009c5240250094640230021001f1190ec01d0f1006c124019059005c24592584015001300110d3003c36400d1010ec00b0490a400900070005000305100044854364ce1
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root53 : P (rootMask 53) 14 := by
  change P 0xdbf7fff3e7fbf 14
  exact part53.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g54_0 : CertifiedGroup := ⟨[
  0x28621000196a18d64dab56000002098b022f6123,
  0xa10000e64d8b681ab560000020981020e6b73,
  0xcb3cc2a110204a33c4cc8b40100807aada856000000490b42484b33,
  0x4479124ad0912842a0108d38b321081e1a043450010481a76c500010481b169d80c59048d2123d2e659a9780000024b8b424deb73,
  0x8d0843529402a13c1c599465448d02104007aa1ab760000020b0a4220ebb3,
  0xf346d08510205870860f15465048d02022ab6491a58000000680a4734abb3,
  0x39e2ab84b102347ab00a53a110188049a4914580000026a824035a3d3,
  0x46cd23a8034c4200236699d695ab5800000228aa25356123,
  0x5a348ea061004909461a7695ab5800000228a025146b73], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g54_1 : CertifiedGroup := ⟨[
  0x16b46cea02d0f48d3140c20010461b169d80c59048d21249254b9977800000268aa6195eb72,
  0x44790075236b5ab56000000282a61146a10,
  0x544500a8004d9b69da57400000020a12d0a1ae2,
  0x84511a401845127631257000000020a0051a31d0,
  0x311b401366d19481a75000000000a10b1c3210,
  0xb5a866585a94232828465050800b5a066194605877200000021a10f1e3392,
  0x3a756a74068d9826492a822344888b200000021a12d0e2300,
  0x1d68d8540d2b56000002088c2d0b102b,
  0x1e62d236ad265600000208486d0b1a40], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g54_2 : CertifiedGroup := ⟨[
  0x1e3c2c5a3129d3013a8880518181c5000c689276c501880031b168927603160d1048c9b4b9967600000248cc69c91a6a,
  0x79266b91754000000484c60801a2a,
  0x946129689ab760000020a44414a1aab,
  0x5a94232828465050800b5a0661946058288184511a4b59d3000000021a12f1e3102,
  0x1b401b695884e00000000202a1c3102,
  0x16925094e9b344c8111a05a885200000021202d0f2102,
  0x20402e4005cd2b108b362d3a52c0025126619a360000026ba12dcea300,
  0x81a74a58f449ae740000006ba10dc68100,
  0x2e695964c58840d29560000024a2029cca10a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g54_3 : CertifiedGroup := ⟨[
  0x2500479266ad000ea44d3301134c8002500479a66a1ab6b5945600000029666196b31b,
  0x8500411264312b40226112643100022681a66a1194adad7600000029676ac8131b,
  0xca369120752540204651b6898c499ab5400000028e72a413158,
  0x248ca4091201130c8ca06125408200216b5996798c6998065124892760d083200000020e76305335a,
  0x89264112308042c323c93308927420927000000020c66105035a,
  0x9d0d4004cd0b06883081274890923d195200000000e74201b35a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g54_4 : CertifiedGroup := ⟨[
  0x2d63521411194992b5400000028434b1c2210,
  0x6d0288ba4ac32208040c7a32800819963d12451a249da95600000002e70bd59158,
  0x25675164c5864a580752d6688015b5ad41002965d256792e21126580000026b606dcea151], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part54 : PLift (P 0x12ebeffffffbfb 14) :=
  ⟨verify_root (certifiedGroups_sound [g54_0, g54_1, g54_2, g54_3, g54_4]) 0x12ebeffffffbfb 14
    0x47004500430041003f003d15b28c03b09952c03908900dc3457b68c0350033003105b44c2900bc00b400ac44d7a68c1a5683900a4009c009452c02300100840e52b1c401f001d001b03100643a57a68c0170714495a2a4015001314b00442a400f039003432400b1413e400900070005089000c2a400103936ce1
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root54 : P (rootMask 54) 14 := by
  change P 0x12ebeffffffbfb 14
  exact part54.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g55_0 : CertifiedGroup := ⟨[
  0x19b4ec920000858848da84d580213369c926c99b5800002c038bca074b72,
  0x6da8679a35000000801084a010556,
  0x6693a00050cf246d83001069d9920060c834e99936c00a1a34c18a3200000901984a010f76,
  0x6d9e48db050000001001848000e26,
  0x50cf246d83001069d9920060c834e9990028679a34848f52000009018a42018b72,
  0x65a46cda763d165400000800904a45ce66], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g55_1 : CertifiedGroup := ⟨[
  0x1833cd1b00024cf246d83000a691992012679234849f72000001001aca060f36,
  0x1f48d3050000001001888000c24,
  0x924a94a00720032669a3695b57600002403ad8d074308,
  0x2868996491835200000001940947c608,
  0x451640044d3b308007dac60007da36b1809d89488a5639977400000011bc8dc7c608,
  0x246a19f4692c5200000011388c064600,
  0x244590343d1045d2e5400002040bc88c58408,
  0x193248fa4a802c8ba44804acba002463d20689b06b9a7760000255abd89c4c100], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g55_2 : CertifiedGroup := ⟨[
  0x17a010a5ec70e46805af329540c42242037a999e66d3558000024816f4e005b1a,
  0x356792666d194bda95600002883c44b110a4a,
  0x336993566d045200002800ccc9000350,
  0x3360d35685009d800216d59e49980d58140d082bd947400002880cec911035a,
  0x236111e47d3552000020800ac0100b12,
  0xc99e4859b4bd35540000248046c810031a,
  0x356999b4a5a55600002c02e54d01024a,
  0x256b18e4c19a52000001106204404c1e,
  0xd34ccc360802c933208020c0009334d3330d8309929419214108f7400000112628545cc5e,
  0x30645165200000110420046881a,
  0x290f441174852954000000122288c58c18], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g55_3 : CertifiedGroup := ⟨[
  0xc19e495000126a1b06791a47dac560000091122cc064d16,
  0x324ed82013b0484a0000699e68592601e6850a2518f7400000900b24415cf56,
  0x126792163d1452000000001240148716,
  0x510049256193369d975400000800b04095ce46,
  0x10a2880001268514679a8669ac56000009113246144f16,
  0x33689a66590012b3c9330b13322b13273c8880906180b54ac00cda44b18a259977400000810f54dc3064e,
  0x94691e4452c5200000810304c020606,
  0x2562517479265200000000e540859204], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g55_4 : CertifiedGroup := ⟨[
  0xd5a0691224062012b00256899a65d8091a04d528205037400002001f54485960e,
  0x2463da249d975200000000f50085944c,
  0x6d8f46584401b63d1940b2012b041164c1976b1a77400000110e70ad59014,
  0x7a00256c18c459a65200000110610ad49014,
  0x6d8f465844851e5400000000a24ad59214,
  0x25631164c1a24002c9832ec1943d000206658f49196689b37600000910350ad5931e,
  0x248a200096592463d197400000000300ad59316], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g55_5 : CertifiedGroup := ⟨[
  0x6d9040d0f49904c8f2068006d9e4998448004994679266d5a86bd9958000029c1544a57960e,
  0xdb1e8cb3c90a028006d8f465a140006d8f465a1499b360d2e7800000dd0724ad4950a,
  0x1114465216b101e8b24282149504c800c1a463d9665dae7800002550760ad4951c,
  0x9431114691e4b10228ba348009597469806917495814252c679ae7800002451744cc6960e,
  0x193428f21888a00326792164914469357600002400464cd6131a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g55_6 : CertifiedGroup := ⟨[
  0x1931490a3cca234932444281b2128441e046c2017a0064cf242d32444281b2128441e04482017a51b5665287800002401564ed6971e,
  0xca50c12088032943366d2a8325cd16284478c2409e84679217600000001324ed69716,
  0x244590445d8f49d334892e5800002840f549c48354], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part55 : PLift (P 0x2ddfffdfd7df7e 14) :=
  ⟨verify_root (certifiedGroups_sound [g55_0, g55_1, g55_2, g55_3, g55_4, g55_5, g55_6]) 0x2ddfffdfd7df7e 14
    0x5f005d005b00591295ec0571810154664053081014440404f004d1734e404b0049004719b5cc310114010c01040c57b288c154c03f003d173189821c403b0039003700350bb58d733e40330031002f002d002b0892ecf35cd1900a4009c0094008c00841654b4ac01f10124c01d08956401b00190017001500131015cd8300445640b0a400f000d14358800b00090007000500031091ecb358d730004564e1
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root55 : P (rootMask 55) 14 := by
  change P 0x2ddfffdfd7df7e 14
  exact part55.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g56_0 : CertifiedGroup := ⟨[
  0x58d2a6099a018334800cda54b1306c9b562d0e5600002f38b4850a4980,
  0x1904451274a90288d2091009598451276a9a24bd8c56000002bcb4051a11d5,
  0x224952a402d61d00b580411326511a4d58c560000242cb4051a11d5,
  0x7248803ec22001467d804adb266935560000260814851a5995,
  0x28cfb4a804ac621c982007226983000c4393064da56b1b1740000071c34811859d4,
  0xc439134c1a54b132520000051c2081185894,
  0x95074310e4c1ac4c935540000251c3400005995], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g56_1 : CertifiedGroup := ⟨[
  0x2d6512f63100458039114c12c695b26d51a56000035bcb485125020,
  0x25651104a903491200d30027689a56a9834bd8c56000002bcb6051b1509,
  0x4a952010b00216adad6511a4d58c560000242cb6051b1509,
  0x3ec00b185439306c590495335600000f1c3481195128,
  0x30c0061ab69583520000012c3001125128,
  0x1834682a1cc00859f48d80024639306458a4b1b2740000053c3a81125529,
  0x1834a800918e4c18a4b132720000051c3e00005529,
  0x39244c1000246393064dac6293354000009143a81185529], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g56_2 : CertifiedGroup := ⟨[
  0x1632080089986952765d1d4c1335600000972bca1c90c08,
  0x1932292200d33a800c98b475236adb5760000240a1ca5ca0e0a,
  0x7dac60500b1a7411a001f68dac602762522205a56b9175400002c50bc85c30e0a,
  0x234cdb5661255200002800ac81010a0a,
  0x1ab0692a00276412c4c9964c1b35400002d1abc00430c08,
  0x34822069006984495aa6852f4990c56000002bc62051b1454,
  0xb5844511a4d5a14990c560000242c62051b1454,
  0x72002167d236c9824693556000026084a851a5c14], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g56_3 : CertifiedGroup := ⟨[
  0x182007226983589936a800859f48d81c8826080039104c1936b1b161925760000271c6a81195c54,
  0x23439306092c4c935540000251c6a00005c14,
  0x5aca25ec62017b0880039114c1ac695b26d51a56000035bc6085125854,
  0x4a832188b209500412568d16499a97200000016688051155c,
  0x4a93a0016489a549da97200000016bc80510c18,
  0x25419004125661266c10e52000001126081414c5c,
  0x3060d104610c405a00306a98c48986087208900b1164c1aa63186495a77400000116f481515c5c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g56_4 : CertifiedGroup := ⟨[
  0x89824990c451295200000002560150151c,
  0x489488458a1c20f1d4650084560a2b246935580000240a1a65904f16,
  0x326090444501c8ea448006129639266adb5780000240a5c65ca4314,
  0x44c22049332e8184891740a2048ba059174018451176899d699a9740000000a5665da061e,
  0x2b679216511a520000000812641a0616,
  0x451e4003475266d58a560000240a4065ca040e,
  0x699e695a350000008002844110556,
  0xb4cd27404a001a679236393060274cd8829580691e48d0e4c18a3200000900b844114f56,
  0x824a800c85a66d3b079234288e5000000800b840114e46], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g56_5 : CertifiedGroup := ⟨[
  0x723c80085a36791a4c9a55400000c022a45104b12,
  0x19b528c21c9330790e49930414a66800b1b361930439966b9177600002d5acc45c24350,
  0x2762530439224b9175400002d528405c24210,
  0xc10e45927415a5283043900b1326d5a3695b35600002d1afc00424154,
  0x4c9aa3a8044c324c94a0851e4d50448c200216d59e499a96dd94740000b402c6651b025a,
  0x75034d52249929520000a402c421090048,
  0x4492a608064b10095104b1964c1b37000000910340151025e,
  0xc18349504a93200256b1964c1b37000000910724150044a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g56_6 : CertifiedGroup := ⟨[
  0x306030689336952650000009106641500214,
  0x89266c180c18242506088a4a8060c008594695a66799a7200000910764552061e,
  0x251640d20011659a56851e7000000000b244530656,
  0x184512240d24281640184511a689a5699af5200000090f60553045c,
  0x95a1499af6451d5400000d90762002041c,
  0x95a249d964cd02092a00256cda249d80cd834410a261174b937760000a840f461c9064e,
  0xad356cd00c980a5336592e45db769521580000ac5a2224cb041a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part56 : PLift (P 0xbffefee5fb5fff 14) :=
  ⟨verify_root (certifiedGroups_sound [g56_0, g56_1, g56_2, g56_3, g56_4, g56_5, g56_6]) 0xbffefee5fb5fff 14
    0x6b00690067006500630061005f031017420405b1395cdbb2ed530164015c5ed2a564630154014c01444adbb16404f004d004b004910958d722edba3e4047004500431a31897b010416403f0f95a403d003b003911900dc10403510966cba3a98900cc00c400bc66c02d16900ac5e40291a13ac01009c0094008c60dbb00845a401f1891c8290074006c0064005c444d36ac015139004c5e40111a13a839003c0034002c00244ed9b001c5a4005179000c6840010293aca9
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root56 : P (rootMask 56) 14 := by
  change P 0xbffefee5fb5fff 14
  exact part56.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g57_0 : CertifiedGroup := ⟨[
  0x1f6090a485326652856000044010b8242c607,
  0x4a1e8b2328da001f6052863d000286051b659a34c1ac76000041110b8a47c646,
  0x3ed43001067da34c1ac54000001110a8a074644,
  0x1e8b25ccda408048d3a00244392767d956c92c4c18009244c9994a12d3800004571918a66c067,
  0x1c98358805cd1a00b31a80f4591949d206d99046db158000047508b8a6de005,
  0x52c4c98740276210f4b10468009d9961d0d4d9b16419b58000047518b8a21a1a3,
  0x14264c70e40c90b06cb18a84664a90223629b61d1358000047310b8a2b6484], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g57_1 : CertifiedGroup := ⟨[
  0x5cc1646d3660004d966b50a4c9a8621235800004671088a4ba586,
  0x8d1b40286028629246b130605165600004311998843c502,
  0x4e8724898258992091274c104894200276918e4b1306c98081274c59b4d893760000473199882b6502,
  0x290d40276c12c40204c18d4c59074000047319908012502,
  0xb180b5326590a4a1a4560000067191806aa400], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part57 : PLift (P 0x47719bca6fe7e7 13) :=
  ⟨verify_root (certifiedGroups_sound [g57_0, g57_1]) 0x47719bca6fe7e7 13
    0x170015001303b00445c42b003c42400d001002c244009031001c124005000317300045a4f1 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g58_0 : CertifiedGroup := ⟨[
  0x81a86004ec724ad620000959f49d976b1ae6c1815800004571b18de6c002,
  0x2cd430c51049d020800a1814b996629246c183580000436190096fe48a,
  0x1a400108b362ceb068324211a4016401f469b26219d62924780000460118a5eae58a,
  0x751f49d0001f69d8e495ac4c9875600000611b0ad0e6082,
  0xea2080e4452c4c99654000006112028436488,
  0x6d814950e4c92c5400000451202cc0448a,
  0x287a248fa001f639256b10095ae45d000176291d661836c590760000065120adc5e48a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g58_1 : CertifiedGroup := ⟨[
  0x7d2c40007dac6399d4c590540000065000a1c9e08a,
  0x4a98a0e941d22343ae2e6cb12344128f6206280c59646d1320d237600000241a8acefa08a,
  0x52588058d2a2098b3a806cc8a0292c4082003663526659b1675a1780000473162284365cd,
  0x7d8e495304b100b98e49504280085974b9a5699366c590580000475062e9c5e005,
  0x1431e8fa3499309903c800a19e4b13267d9a6c18a580000077142e5c2e401,
  0x99904c51d42903e9425a803ed6a00d003d9d641316d9a1780000472142ad458589], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g58_2 : CertifiedGroup := ⟨[
  0x1f669000014a19f4c99a6858a580000460142e5c2c58b,
  0x12b2e8d23c97200724ac0095974052e4799a67db0580000434160e485c48b,
  0x3cd2a001f695874c92c760000461160ec070480,
  0x6997495814b983e8ba20800a1924691f602866c814c9ac760000465120acc7848a,
  0x6997495b640d2e5400004041200cc78408,
  0x5d1e4b90001f65d01479b26b1a5560000065060ecc3048b,
  0x216698161720e1d89e2ab8d27005c8090c05e986d99256000046508265a503c3,
  0x214a10128ba24800a1996852c6b98f56000044710207858647], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g58_3 : CertifiedGroup := ⟨[
  0xc99a4a1005d12401949dac6b98f76000044719007a48047,
  0x4ec274b90f441124d9b156000046508223a5a005,
  0x5d124028602862924605084b18f56000042119207858506,
  0x329221096203d1040084b19d491b176000046101023a5a186,
  0x2d42900692c4c9884858f56000046301225058506,
  0x48c3a3494210992085314d90012330c003da142932669286b58d7800004631122725a587,
  0x4e8ba3c9c3241454389049409d20680178ac9ac5600000650b065a106c7,
  0x523ad2302517478b24b19154000004507061a2068f,
  0x912740da4a8004d9b495a76c92c7400000610b1290a02c7], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g58_4 : CertifiedGroup := ⟨[
  0x9d9d4b1934c5905400000610b1290b040b,
  0x274b1904c5975200000610f0008b044c,
  0x41276b10008b3c9330950004a4acf3041274c4ac65dae7400000650f1488b064e,
  0x316192652000002006160010644,
  0xea2e5499e0e58e89029901a000de9174000002004165ea028b,
  0x62002569d8c461147200000000b0051a31c5,
  0x14691994a1875200000001b00e1e2082,
  0x491446100e89a06d002514491a7631801d2866d12265207400000001b10f1e32c7,
  0x288009194665a75200000000b02a1c11c5,
  0xb24c8622090a0591b4a103402866d020828402860d1b69996681997400000001f32a4335cd], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g58_5 : CertifiedGroup := ⟨[
  0x958740121631105200000000b22a4115c5,
  0x148624c90a2e80f4291a40d005da642904881a001749da563190661947400000000f205d3b5cd,
  0x5d00190c495a1641145200000000b200d195c5,
  0x958c479216051640da3290a0281a00da328009583459a16991e631af76000000d1734ec0178f,
  0x2763d17441032882002866992485814bd8354000002d1b20685a48a,
  0x64c590413a208ba001a65d26479af6619254000002d0c2458512cb,
  0x290c44119402743110465204918140d2f7400000291930705340b], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g58_6 : CertifiedGroup := ⟨[
  0xb1a4402c61912441317000000210110385024e,
  0x4081a2085201432490a005250c024c0049a8681986999e7200000211534785064e,
  0x3290208112402160d0a4a1a67000000001d30705044c,
  0x9465206091e4bd2652000002904347010644,
  0x13b068820811e410a002c69db1641ae63d1954000002d1e34201b34a,
  0x99a140d0f4511a5200000000426552930a,
  0x1a40102688a429332a9838f3c34483020169440026cb3068000b3128f34cc1340107454a0665a8740000000143677ab38b,
  0x552766da57200000001a04ca182c3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g58_7 : CertifiedGroup := ⟨[
  0x5d254000412569d82c9221449b3ac00411669da546c805d01445094959e3200000000b06ceb06c7,
  0x591e5000000000104c400606], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part58 : PLift (P 0x57f5fbeffff7ef 14) :=
  ⟨verify_root (certifiedGroups_sound [g58_0, g58_1, g58_2, g58_3, g58_4, g58_5, g58_6, g58_7]) 0x57f5fbeffff7ef 14
    0x1c401bc18c06d0915895201ac01a42e57a019c0194018c0184017c4e5731ec05d039016c4a405904128c0570890154014c5ece90144013c5ec990134012c01241040470e95eca954da30114010c010400fc3a4b300f40e403b0a900e4345831887100dc00d400cc2e403113900bc5c402d03100ac1240290f1009c4a4a33e402500230021043007c0050b007430401b16900641a401701100540c4013099464011000f000d000b08900242651b001c2a58300145a4003101000412429
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root57 : P (rootMask 57) 14 := by
  change P 0x57f5fbfffff7ef 14
  exact (P_step' 0x57f5fbfffff7ef 28 13 part57.down part58.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g59_0 : CertifiedGroup := ⟨[
  0x6d2b60ca128da00fb08803ec00499f6c1a36b1a8740000011b0b8a064e16,
  0x21665824452852000000090b82024e14,
  0x658065924a59b54000000030b8a064a12,
  0x2d054811b405a409ba018358819400065ab6b5a0645954a1b5780000e17b118a264837,
  0x7d814a18548d2c54000008111988064c26,
  0x16842248fa4699a08d0001f6052168d884a1ac6024600b439b34a5a0360000081b1b8a064d36,
  0x1231689a2a99a001b6012364d02688a001b60113445a36a1ac760000081119882e6ca7], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g59_1 : CertifiedGroup := ⟨[
  0xe47d234b13354000008101988044c24,
  0x1247d234c50148fa0a10001262db14cd9f68dac602460246cd314a5a03800004a131b8a064d36,
  0x2d234a5886cd0d46d2b560000081b0b8a2029b3,
  0xb48d1b4ad886353354000008281b0a006d34,
  0x246d63002168d8840001d206ad95602b60123484ad6452876000008391b0a226db5,
  0x8dab61d284212d540000003b1a022045a0,
  0x4694b10c008d29621934b58d56000000220b8a2c69b1], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part59 : PLift (P 0xeb7b1bca2e6fb7 13) :=
  ⟨verify_root (certifiedGroups_sound [g59_0, g59_1]) 0xeb7b1bca2e6fb7 13
    0x6c0064005c00545249b004c245ab00445c400f000d1ab60400b00091816a9b9001c124005000300011bb6acf1 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g60_0 : CertifiedGroup := ⟨[
  0x2a6892040fa00054cab24c3b00226a9a6269186a1355800002a055d8d2c0cad,
  0x2060d074a12d402362d1241120020655226b5874a1ab760000082b1d8d2c0d88,
  0x102448008d8b4a5ad74000000220d892c0988,
  0x40d4b288ca4496a0103288aa32912069144000619a65195489a84b5b57800003a270587380d9c,
  0x8519451ad400848519451ab400085a36ad80469284b5b57800006a2b0a07340d95], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g60_1 : CertifiedGroup := ⟨[
  0x14b088052c222696b081224990099844023401266b5a86ad357800006a2b4d0d2c0115,
  0xa59346d05a9320991b402660266692d6a1ab6d5a15800006a2b420d0c059d,
  0x3a40d13569b2002068980007481a26ad366b594740000402c47083c059d,
  0x89001d224ad366b594520000402c440034048d,
  0x2d60d2048936665265400004020470b1c051c,
  0x3681a409124c80081a2600081a2649946a999560000000e470b3c059d,
  0x229826a81a0c13340007dac61d306d58e4e1a4580001ab7319850a418a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g60_2 : CertifiedGroup := ⟨[
  0x14b30872049234952e409a448007d2e68da54e18e4c1b378000149723d892c4988,
  0x9b228aa4481a4610025154611a6898e4e1ab560001000b1d852a4b8a,
  0x3342122401f48d33639184e1a54ad3756000188083d890c4b0a,
  0x9b2ac8a448058c3a0163002c68db76051a6953874000188103d8d2a0a8a,
  0x11300236611a6dd8152000080100d8d200a8a,
  0x6ed126681a44500451a4dda36e1a554000188012c8c2e088a,
  0x23649296958156000000032d8d064b0a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g60_3 : CertifiedGroup := ⟨[
  0x30cab28cd2000061956519a4a1ad76000000232a47344b93,
  0x26479a14451a41323c80099807929649a166da57600000023624d0e499b,
  0x2a80a44cd2002960522631204b5945400000023654434128b,
  0x42cf2289320000e8ab40d13025004991e24528720000000347403a139b,
  0x2a80a44d0305522420a85000000003474020039b,
  0x4c54f08121c18044842016a49145200000000464036139b,
  0xb5914011e425265400000022654d2a0201,
  0x950444903681a449a2001845134689a5699a956000010026f8b145918], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g60_4 : CertifiedGroup := ⟨[
  0xc19a4793740306010085ad401114691e699b8560001893342c50a4c11,
  0x4c8002d00445266799a6ad38560001000b42c50a4d9b,
  0xfa010b4c8f207d000c34cd9b52dbb0021699296cd13320000880242c50a499b,
  0x374791a47d8e500000880000c40a4883,
  0x850085264a52b6cdb7720000891a424000099b,
  0xb1814c11e4dd9a540000811042c50a018b,
  0x13252d2a000061a5699a96e1b356000109126289044d1c,
  0xf212800dd8242d09639386692c56000188113045244e87,
  0x21214ad00037685ac6008485a54acb8740001801a3203240595], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g60_5 : CertifiedGroup := ⟨[
  0x3c822001e4dd816952b60376b12142880298061954b5a432000080383241200797,
  0x7937605ab50000080180241200393,
  0xad9e485b752000080281240040716,
  0x24552d6690946138540001883a3045200205,
  0x48800c182491ac6e1b356000109123203144d14,
  0xddb8695ab48904560001883b340c2e0010,
  0x376090e4e111469305400018101304c264015,
  0x229c23496a04912045384692b41c234800451a4e1a56adb767926760001812b754d264015,
  0x2b402c455306e18e540001011a7508204015,
  0xe1a5699a94893356000109127509044114], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g60_6 : CertifiedGroup := ⟨[
  0xad8341d1344500e81a001a61d15689246e1b4580001320b16063a049a,
  0x1b6652860500a1914000e181469946ddb560044512e6d131340001ba41200e1e0492,
  0x6a80069b56e1875200013a0100061a0092,
  0x91994a1814025600091994a1816d587740001ba41300e1e0082,
  0x5122495334dd35560001b800260a1c001a,
  0x89a00256992e651387200010050600a18049d,
  0xb9a249194402e60900e8aa00264b9a2661b06e18055074953064d1b3400010150750b38049d,
  0x38461224992e5200010040750908040c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g60_7 : CertifiedGroup := ⟨[
  0x29689246000a5a2491986e1945400010002570338049d,
  0x79a164500553060106e8f2002547937625b06451a6e1aa5600018904324e3a4697,
  0x6ec224cd5a016b2881a3480009530110095aa4dd944691e699b8760001882e604e1a049f,
  0x3760da26452540001bb06c8b44c0003760d916898e495ab760000890e65422a429b,
  0x44932002b4893369994461377400008828744118461e,
  0xaa029130112012b3c9336ec0949122454aa700000802c744020068f], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g60_8 : CertifiedGroup := ⟨[
  0x44804acf24cdbb02524489152e00008000744020068f,
  0x2640264dd824a989500000802c7440200205,
  0x95a26a930720000010c740020449d,
  0x15b44d6a0004499b4cd4a6ec2a4910341c80cdaa4912245494740000882e54403a068f,
  0x386090945100e191485008599400085a566938651a6679aa5600010016774f12061e,
  0x42cd34cca23c800dd81489a04006ec0a44ca8358983b7447821842240017a69946d5aa580000b15c474f30029b], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part60 : PLift (P 0x1fb7f7fcf3e7fbf 14) :=
  ⟨verify_root (certifiedGroups_sound [g60_0, g60_1, g60_2, g60_3, g60_4, g60_5, g60_6, g60_7, g60_8]) 0x1fb7f7fcf3e7fbf 14
    0x830081007f007d007b007900770a330cd301d4525c301cc36407110901bc585ab01b401ac01a4019c4255366d8918c06500630061005f10b58d5301745a441016c0164015c01545844b014c105ab164051004f004d004b00491c334c04719928c0451816acf9010c010400fc00f400ec56dc34ac03916900dc045ab46403500330031002f002d16b32c02b0c168c029119009c3e55b6c402500230021001f07360c01d149006c5a5ab00646240170510a401500130011000f0cb50da3003446400b05900243e40071210014000c6ac29000460469
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root58 : P (rootMask 58) 14 := by
  change P 0x1fb7f7fdf3e7fbf 14
  exact (P_step' 0x1fb7f7fdf3e7fbf 28 13 part59.down part60.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g61_0 : CertifiedGroup := ⟨[
  0x26c004da868d85406a2699a0013601368523621286d5ab74000229098a022f6123,
  0x4d004652865539520002000980022f6023,
  0x396210d401e64100c99a00f2509ab6ed5b24c00dd844ad356a111320002a80900404fa153,
  0x798079924ad90500000000800404da152,
  0x79194e589403060506e800dda36110b6ad356c9a8560002e5090942684b33,
  0x7992465864ad000f32091b0c8234cd008d924a10442d356adb27600026d0909422d6a50], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g61_1 : CertifiedGroup := ⟨[
  0x9d0001e63d9048d9660b25082a00b20591043506465a7681b6760000450189426de362,
  0x249aa56c4a0d5124a10002863d166c1a36c9b7560000e50b090245ca52,
  0xcda74c93741aa00336dda7481296ad85560000ed0a8900690a62,
  0xdda042500a13560aa055046992109ab66c6b16c3341919481274a510340000ec038902212b72,
  0x3369d854c9375200008c018900012a62,
  0x2d020800c1906c9a74cd8d5400004d038902012970], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g61_2 : CertifiedGroup := ⟨[
  0x421a800210d66595602360104478a84ad008d814a100a84f07166519512340841001ea86adb6760002640b0a4220ebb3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part61 : PLift (P 0x2ed2b8bca6febf3 13) :=
  ⟨verify_root (certifiedGroups_sound [g61_0, g61_1, g61_2]) 0x2ed2b8bca6febf3 13
    0x1900170015001315b24c011071003c3c400d1c9002c004009089001c001464d1a42400300011930e4db (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g62_0 : CertifiedGroup := ⟨[
  0x3cc8242c2142135404201ab0090b1a99b0010445509203568537478ab720002a809824021a3d3,
  0x1069dab5000000008824001a352,
  0x18346c0a006a00216dda3621808d844dd1e2ad35720002a1080a4030abb3,
  0x11b008001d15651b97000020008084030aaa3,
  0x13b0a8ea1c92a075254cd008d81421008d884351d4b59a4d5ab7600022928aa24356123,
  0x154691d4027615009d854391d695b95400020028a824356023], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g62_1 : CertifiedGroup := ⟨[
  0xa8ea4681d411a00034cf346dbb2ec00dda362d1a4d48e495b2580002ac00a865a5ea63,
  0xa34ec921292b075254cd005189400842d0d475ad669356c9ab5800026c28a025146b73,
  0x46c32248f24ac234953340236790085236b584469356c9ab5800026c282a65156a50,
  0x85a36051a411a08d00691e60512661a565d365800004420aa6595e362,
  0x411869d86a99a00104cda7600b48db526180213568d2124937740000e8008a61154b72], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g62_2 : CertifiedGroup := ⟨[
  0x2d234d91d52000060000a21100930,
  0x1691a108ea00216212364937495b5540000a0202a60146b32,
  0x10461a764901691a061000a3128c34ec1e48d21249b6740000c8208a61150b72,
  0x468420021621236493772000080200a60140b32], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part62 : PLift (P 0x2ed2baa67b5ebf3 13) :=
  ⟨verify_root (certifiedGroups_sound [g62_0, g62_1, g62_2]) 0x2ed2baa67b5ebf3 13
    0x74006c52c0190017001512b52d5b004c724011001003c2a400d181002c002464c39001c001464c9234941000c000464c92288c9 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g63_0 : CertifiedGroup := ⟨[
  0x66cb24c8320990003368db26598e4c180a533615083400000d02cc45464370,
  0xe659274a5a25200000002cc05424170,
  0x72db20281a0612249d00698348d000276c996605376c18e760002cd028c2547430a,
  0x1449d2a410a5282a4c10002168da969986641b75600008506ce21555158,
  0x248a24493a00d342992002768983405376a9af560002c4868e2457001a,
  0x34c1a42933025184510069a140004596685a6679b77200028400c66553025a,
  0x448c2002167986499945000000000c66151025a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g63_1 : CertifiedGroup := ⟨[
  0xd34cc4a0591040b2001a661a6679b97200028400c46543024a,
  0x4293200214a5a66dd9e540002c502424501005a,
  0x26685144bd8341124c97a128429e16bd1a20275308080de966a5b656000244824e65500b3a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part63 : PLift (P 0x2cda6ee6557db7a 13) :=
  ⟨verify_root (certifiedGroups_sound [g63_0, g63_1]) 0x2cda6ee6557db7a 13
    0x130011000f000d000b1535ec63002410400719900140a400300011bb1652b (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g64_0 : CertifiedGroup := ⟨[
  0x224d5a66cd000634493b0004499b4cdab000c6cda249cb766dab560000e808cc69491a6a,
  0x1b6250c4990228b236806ac00459646da3699b7740002a400480d431a4b,
  0x188001d1d655b260224dda624535540002a4004c21221aab,
  0x154d5b364d325200022c0048002b1ac0,
  0x11a0023619336dd96520002a8000c004b1a48,
  0x59376310668822c93a04d0003768db564580e59649d10215b2740002ac008c006b1aea,
  0x4e99195160c835008828c0c1deb35200022800cc002118e9,
  0x1b601b62d23601265200000000480d031a4b], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g64_1 : CertifiedGroup := ⟨[
  0x3ac1a0e8009998475a37200000000c8290810eb,
  0x1a6750b49903a86200eb0a8018c00319366da7655a27400000000cc2d2a1aeb,
  0x990c445000ab002662529661a26adb6560002600a44416a1aab], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part64 : PLift (P 0x2ed2aed6d6b1aeb 13) :=
  ⟨verify_root (certifiedGroups_sound [g64_0, g64_1]) 0x2ed2aed6d6b1aeb 13
    0x54004c004420400f0f10034002c00244c400700136c0050d1000c3c58300045252b (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g65_0 : CertifiedGroup := ⟨[
  0x952b4491b4a50369021a8040dba3681b400846d124dda56ada96cda2580000cd0a25296ca370,
  0x10350c925683544906a95a00356a1306819b6dd8069004ada84d92d22526580000e52b690d468251,
  0x35415a6a8924a99b36804a95a6acda0d51241aa56800d5a84c1a066d89499a27800002d0b6d0d468370,
  0x40d331a95a00ea5ac6a04d006d0449586499ab6d9a258000068286d294ca370], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g65_1 : CertifiedGroup := ⟨[
  0x6d264c10d401366d15400061954adad6d9854a1a2580000692944096ea261,
  0x124892640ea4a8094026635284b59a4d9ab78000069296c2424a261,
  0xdb4acaa6ad9201326cd1a1a81246d254992d24cc4a84a74d9a26446b55a499895094e9b344c88d6a01154c9b56ad847a00006d296c2c6ea371,
  0xa19b4c106e9aa06d374000d5b04dd9b6a1a068981580002e52ba50d668002,
  0x424686a00186818740074698848d396a1b6560002600b0d254aa182,
  0x422283a00396c181461124a1a3560002e1092c2106a182], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g65_2 : CertifiedGroup := ⟨[
  0x4a804a95b6cd4a0e536402940294ddb56ad92603660528444a3740002e80bac004fa082,
  0x2cc6a4e802cc6a001361d356a1a2720002a80184004fa082,
  0x1d306cd8d540002690aac0001a080,
  0x5a499815094e9b344c88d6ad52b421075600022929a02c0e2182,
  0x1833a800c1924818d689006d254c1860800c1924818d689874d5aa580000250ca52b1c31d1,
  0x25689304a9034032208920812240254dd834d5224a52b651a6780000a10eed2015b0c9,
  0x4ad0a56d32002561d2b485326d593560000250c6b020d30d0], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g65_3 : CertifiedGroup := ⟨[
  0x1835480065226adb560d13560000250caf020d3108,
  0x81a269d99412a0850095834d5a66a52b600f441276a930340000250eef02018158,
  0x254c9a76192a5200000506e702010058,
  0x40d134ec008935699a94ad99740000250ecf02410158,
  0x849d8d400099b56858c4952b760000240ee60001b1d9,
  0x40912002863d2067926649145400002001e54415924a,
  0x42d333c80948104c80085a66a19e602860d014208f7000000401c74003935a,
  0x85a6679a84e00000401474000031a,
  0xc99e48592495355200002401664004931a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g65_4 : CertifiedGroup := ⟨[
  0x2240356792661123080085b567926603560503420a5649145400002000e74b15135a,
  0x248ca4091201130c8ca06125408200216b5996798c6998065124892760d083200000020e76305335a,
  0x10402068927635195000000000e702013158,
  0x9d0d4004cd0b06883081274890926d195200000020c76a01235a,
  0x1ad03328da01031a8ca06125404a000d68199649946552b7400000008212b7cb3da,
  0x204651b41023280031256619461d835200000000212b5cb1ca], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g65_5 : CertifiedGroup := ⟨[
  0x256410000d44d966419946db95400020000202a7db3d2,
  0x1323cc9201323cc1e499154c1c79e1a2418100b54324d030b50046900080d4b51a6999d3200000021616425b2cb,
  0x2640aa028074007455a86b59a700000002161242432ca,
  0xe912248001d1d6898c4959a5200000001656424328b,
  0x79964651b600c4958001664d8d60166191e2651b6c9a14a939580002440c636a5cb1cb,
  0x16b329431a9326c80108b2368ca50d0a002660266592d68503465286d9b97800024425476e54235a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g65_6 : CertifiedGroup := ⟨[
  0x4280079a163125601394062408ca3681b401e63125685004112b69936780002440c676a7c3211,
  0x421a8a23490a5682640d134850055084898d4511a4adb6760002640846047a3199,
  0x32401216d58c44d11540002240046047a1199,
  0x1932ac3b003a00421ad932ac0429933c40089a069892700000040047402e239b,
  0x9983485914e0000040043400a230a,
  0xe90344c0003a2ad0344c094012647892700000000047402e239b], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g65_7 : CertifiedGroup := ⟨[
  0xe801086b64cab010a64cf10022681a62d52b5200026408474020239b,
  0x9b2ad13085264788068f2428008584401326026685032d5aa66d11560002640c464c7a029b,
  0x124692847900a10012b309333cc93001e6c9a5444801d004c99b44cb9780002a401606d4fa0cb], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part65 : PLift (P 0x2edafef6f7fbbfb 14) :=
  ⟨verify_root (certifiedGroups_sound [g65_0, g65_1, g65_2, g65_3, g65_4, g65_5, g65_6, g65_7]) 0x2edafef6f7fbbfb 14
    0x174016c0164015c0154014c6ad5336cca50c051004f16b3a404d031012c1e4049081011c0114010c72db3288c1010400fc00f444db34e403b003900370a356db252403500330031002f0b3328db00b4305536e57b00ac00a4009c009424dbb008c0e402100136c01f0c100742a599006c0064005c005410cdb004c34401116906c00f0490a400d000b0c1002440400714900146e40030f100044e459
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root59 : P (rootMask 59) 14 := by
  change P 0x2edafeffffffbfb 14
  exact (P_step' 0x2edafeffffffbfb 28 13 part61.down (P_step' 0x2edafefeffffbfb 31 13 part62.down (P_step' 0x2edafef6ffffbfb 23 13
    part63.down (P_step' 0x2edafef6f7ffbfb 14 13 part64.down part65.down))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g66_0 : CertifiedGroup := ⟨[
  0x17a68c2232c204ad1948901a8e20892a402a689204c1b16cd937400001f9c05120c7a10,
  0xc5346112a431135200001f940400085a10,
  0xe88a01d004d91491aa600844d91409a0880840084359266daa6c9a8540000042d15080e3397,
  0x3a40c004d8c481a46a922520000000c15080c3396,
  0x748199405a128003507465a06ad9c6a11b540000091d051a002bb3,
  0x12250982091304024611194a1ac7000010111150a001195,
  0x1960196ad2d671285000010039141a0008b0], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g66_1 : CertifiedGroup := ⟨[
  0x1830e91240802465016803283a56d6b40ce250c074890031a44b130639383200010139151a0058b5,
  0xca568da408032c4200206652a691a2700000010c151a0009b5,
  0x50d124082848100a98039386b1b069191520001013d151a025020,
  0xb10c402063522491934652a5400010034150a0c3195,
  0x38491b04b100658846d1c4000318e4c1b86912c64d33760001091c101a0c7bb6], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part66 : PLift (P 0x53fbd951a0e7bf7 13) :=
  ⟨verify_root (certifiedGroups_sound [g66_0, g66_1]) 0x53fbd951a0e7bf7 13
    0x17001500130011000f000d041002c5448b26c0090916add3001c00146acca5e400300010db4e831 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g67_0 : CertifiedGroup := ⟨[
  0x5ac422290a5082048928414210800a1a2681246a9834d199560001342d970a033509,
  0xd4711b415203900a983481b069131641335600011f1c151a017128,
  0x1492260808402c4859b665287000010111170a001509,
  0x1c9020028681ab4b5835000010129110a005128,
  0x4291b38943012370872085284000a1a0691836b58a72000101391b1a005529,
  0x54c1204020402148d9c6ad9b700000010c1f1a000529,
  0x4081a002c6859b6652a5200010034170a003509,
  0x2148d1b47100024639306e18a4b1b3540001091c1a1a007521], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g67_1 : CertifiedGroup := ⟨[
  0x17a68c4232c0448008d834ad886e9b54a19b560004359d8f1a010128], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part67 : PLift (P 0x53fbd9f1a0f752b 13) :=
  ⟨verify_root (certifiedGroups_sound [g67_0, g67_1]) 0x53fbd9f1a0f752b 13 0x44003c0034002c0024001c44400515122dab74c00313900045e49b
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g68_0 : CertifiedGroup := ⟨[
  0x5250800e1a94c5800386a5316898b64d80812262d09340001060305100aef0a,
  0x13689a04102001363938689a9720001000305100a6f0a,
  0x284211c42d134e935540005240300100a690a,
  0x102449aa7481b4a11c4b1001d350cda003a6a19b4712c6b9b062d37580005a55b951846c802,
  0x3891a6a9d31094a668204a53340e24684208d1c42d124cd296e9356dd9b580005ac038d180f690a,
  0x1634e8b2668074d6214800b1a74592e6cdb76910e560004ae509c004b4c0a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g68_1 : CertifiedGroup := ⟨[
  0x13b208b21c99a019b168da468104cd164142003363d9666d236c9b7740004ae4198084fcc02,
  0x4d1646d276c5335200042a0190084d8c00,
  0x124b9374005ccb24e98b66c35405374e91126d20540004aa4191084ee002,
  0x38d1b7480089a449d96411a3680089a449d8f459ae6c5b3560005aa409c184dac0a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part68 : PLift (P 0x5af7b9d184fef0a 13) :=
  ⟨verify_root (certifiedGroups_sound [g68_0, g68_1]) 0x5af7b9d184fef0a 13
    0x130011000f000d16338c00b1c160c009159001c124005000300010b348d69 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g69_0 : CertifiedGroup := ⟨[
  0x89244d101a9020022635194d18085b848ca6609934592958000510025f1248fd1d,
  0x6482201120113049331ac2049122424b44bd196a11658000014835f52402f1e,
  0x8d1c4112b64d2852000100091e12080c1a,
  0x509020013601366528681a272000100010512085e1e,
  0x1c342cf24c8020652847900650348180028681896011e699ab74000100094f52085e1f,
  0x2b41100020689a46022499ab2659352000000085f12080d1c,
  0x134112b685914a119540001000912420a3717], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g69_1 : CertifiedGroup := ⟨[
  0x8900898249993610248912124224911341124080089a060926631a96652f560001008357420a371e,
  0x44d02002c63138691b341c218922011340800b18c4e1a46cdae4dd965600018e501518491a4e,
  0x1726299a4c8264cd009989445354ddba63120560005aa4051084a1a4e,
  0xcdb74b90079114d5376e98a4810c560005aa4059484b1402,
  0xdd0247906a8164cd00e980e9824cdb76918a720004ae4010404b0647,
  0x74dba003a601136cd82500004ae4000404a0045], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g69_2 : CertifiedGroup := ⟨[
  0x1d36e800e98044db362da3520004ae4008404b0a43,
  0xf2229ab74833404a2c8f26e973079114e93526d8c540004aa4000484b1e45,
  0x3c84a0033489354e9a6631a046d37560005a800cd58091a4a,
  0x4c952013254d83368060d1a00386290c4a9a66093a64d3358000519144b1a0d3c54,
  0x15266803cd5a5e800b1934cdb26652166d065800011d9c4b5a0c3440,
  0x2a6c18247911520000090c0a400a1e14,
  0x22428ca5489a0812a40234112b66d84095200236112b66d91479a8740000090d0b4a0e3e14], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g69_3 : CertifiedGroup := ⟨[
  0xc1a3609114792852000009010a4a0e0e14,
  0x1e66d044a1194852a540001000d024a0e3614,
  0x79a14111b4652a4992f560001009c434a0c3214,
  0x368323881b401046da66852970000001124218010d5c,
  0x204020691a76082368058c0081a2691a7602660d10428aa7000000016d71801055c,
  0x1922481274e00000010d518000044,
  0x2c691276c1aa5000000116d60001045c,
  0x8d044020489a66a58089266c09b52000001164f1a000918,
  0x24689276810368e20881046d0389020020689a469d8099834410a265a97200000106df1a010d5c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g69_4 : CertifiedGroup := ⟨[
  0x3d16499294b984520001045a4018458014,
  0x99924a11b4e9355200052403401807001a,
  0x36c8a38942588058d42368058c5200db388006da66a58f659ae7400052453401847841e,
  0x7a248da3881c4491b4e9003d1246d1c6b9a9720005245a0018458418,
  0x356c99b4a11c4792c5400052c514058468044,
  0x64591c41d2568da003a6ad1b699a14a5b35600042d0b4218410d5c,
  0x1b4791c4a12c40f2508da016300276192963d82459ae60264a53a4d59246d2b340005245bd458468044], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g69_5 : CertifiedGroup := ⟨[
  0x1b4890f40266090099824453a6a1ae5200042041d458468044,
  0x6d0f471274024459274b9a24a584540005245a9418448010,
  0x4e8e2003a6ad1b611224a5b35600042d0bd518400154,
  0x4e96201134c97a68c044d325e82147904c800b1a76cdae6dd8f7200009cd0c74009b210,
  0x81274cdae4dd0f5000008840834009a210,
  0x1134c97a09d00859e4992f6dda95200009c82c750012210,
  0xf242942368036d0a3c8084cd000db3c94342c1b479284248f659aa54000028059258479716,
  0x79214a1356051b52000020018248071312], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g69_6 : CertifiedGroup := ⟨[
  0x852a4d500ad1b4859c4cd88540000288d9218410514,
  0xf242942368036d0a3c8084cd000db3c94342c1b479284248f659ae54000428419248479716,
  0x4500a1116919652000400019208431514,
  0x40c7a488b25c8056cda1a8026cb200136ad8346da06bd3474000098c811084cb31e,
  0x2e4dd9b48133520000884811084ca102,
  0x1331487a2c972009b148b20133001e699ab66d216bd3460d2958000098ce53584cb50a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g69_7 : CertifiedGroup := ⟨[
  0x204892666d2b60040d134840081224999246d2b600c489a42ddb5540000a04857180c351c,
  0x20689a46020489a62b9375200008040571800251c,
  0x22401b4812269984281a089006d20489a664d8099a04890924596520000000057484ea71e,
  0x112408006da167926602460503420915000000000574806071e,
  0x44902001b6859e49980918140d082453a5200040080574806071e,
  0x81094491e4dd9b4d53a540004a00003480e2312], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g69_8 : CertifiedGroup := ⟨[
  0x6d22681a66d100891b4ada64000859b4ad9e499b54ddba760004b0c8574848061e,
  0x52229225880a44504e800cda76b1a4602c62502418964b9b74312a580004ac54d4404b164e], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part69 : PLift (P 0x5bfffdf5a4fff5f 14) :=
  ⟨verify_root (certifiedGroups_sound [g69_0, g69_1, g69_2, g69_3, g69_4, g69_5, g69_6, g69_7, g69_8]) 0x5bfffdf5a4fff5f 14
    0x730071006f006d006b006917b68d5350c06700651d352999018c204061005f113529390174016c6ed52584059005700551636ed91014c0144013c54cb33683132c04d004b0049004702312dbb16404500430041003f003d15900ec0c4f342dbb4640390b200dc00d400cc00c432c02f1191ecb35cd9a62402d002b0029002700251c14cdd36ac023081008462401007c0074006c0064005c18dc358c015019004c44401113960c71003c0034002c0024001c48400504122dd36ac003079000462569
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root60 : P (rootMask 60) 14 := by
  change P 0x5bfffdf5a6fffff 14
  exact (P_step' 0x5bfffdf5a6fffff 21 13 part66.down (P_step' 0x5bfffdf5a4fffff 7 13 part67.down (P_step' 0x5bfffdf5a4fff7f 5 13
    part68.down part69.down)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g70_0 : CertifiedGroup := ⟨[
  0xb47d3540aa608fa588044cba0017689984c1a74c5a4740000271a9c81a10d88,
  0xad9f4c9874213552000024081c81a00d88,
  0x1542d0247d2c40244a90013b0c85b04cbb0a92249127454984c5b35600002e14dc85a10ccd,
  0x176212460526a8005da762124602760904418b24cdaa5400003e049284a105d5,
  0x22699008526611024a98088fa0021499aa611024c5b37400001e8ec681a10015,
  0x5da7691886042428d26a80a4693540154d51a621246a9af74000028ac9284a10595], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g70_1 : CertifiedGroup := ⟨[
  0x30cba0017661a24a9b34c5245400001a8e1481a1019c,
  0x61a24912d4018691224b52f469357400003aac1485000195,
  0x690a5e80089a66692f4b53574000038a24685010199,
  0x4cd5205d0340174999a4b5af4d186a808441314cd9f3200003aa6408481018d,
  0x5e8d2002d60d2f4d1977000003aa6008481008c,
  0xa52d4bd3445d245200003aa65004800104,
  0x2b4d53240064092c4c9b36111f5400002e3a4085800155,
  0xc9884022661274a5314cda45400000f229c85010d08,
  0x4895200276190b609984c5335400000e04dc85010c4c,
  0x4893b0027621246a92f72000008a49284010554], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g70_2 : CertifiedGroup := ⟨[
  0x448044c124cc0a4690308030d124ed2308902499062a9af52000002a6d60501055c,
  0x18691276a53150000002029201010554,
  0xcd824111f5200000e224085000154], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part70 : PLift (P 0x13fbede85b1adfd 13) :=
  ⟨verify_root (certifiedGroups_sound [g70_0, g70_1, g70_2]) 0x13fbede85b1adfd 13
    0x94008c008468c01f19128c01d181006c0a401900170015001310b14c011159003c2a400d139002c644009031001c584a30014604003000119b0a5c3
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g71_0 : CertifiedGroup := ⟨[
  0xc50448c2010b048f24cc22491082bd3445180c5984910534000012805ec1100f3e,
  0x11b088123cc244149f52000000801ac0100f36,
  0x2089366c1a479024800499a679ac6a994520000081648c415055e,
  0x2491366c1a479024800499a679aa6c19852000009060c45150e5c,
  0xd2588fa6082c402a3098306100c18547d904cda4720000091618c511012e,
  0xa26693a003368d8b47d2c70000008168cc4100b40,
  0x7d104cda740f23e80540054cf334c0b002a689a74ccb070000009068cc4110a6a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g71_1 : CertifiedGroup := ⟨[
  0xcda34151f4e000008048884110822,
  0xb4030661226cd2750000009168485100a10,
  0x34cf242c930691e4850a2512a52000000049244150756,
  0x82248058c0061a2691a7602660d10428aa4512e5400000056d60115055c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part71 : PLift (P 0x19ff6dec5158f7e 13) :=
  ⟨verify_root (certifiedGroups_sound [g71_0, g71_1]) 0x19ff6dec5158f7e 13
    0x1500130011000f000d0c3002c0849300241440071310014425736ec003000114b5a47a (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g72_0 : CertifiedGroup := ⟨[
  0xc13164106e87a58800b93763d904859c4f1b35600108f5a42d101a811,
  0xf26e87b088ca02d0f4b13740aa088ca003069d0f4ddac6cd9c740000899c825221aa11,
  0x6e81540376b1b3611195200008818824221a211,
  0x274c53362d04c87a5c9ba09d0089276a98d4c5336813c7600108a54c5d121aa01,
  0x2f4892a4d1a75000001a9c8410002201,
  0x852f4d1264132549a20163548058c00b1aa6cdb76b98f7200009adec65000a201,
  0x5e9a24c8009d334ddae63d297000009acec05000a001], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g72_1 : CertifiedGroup := ⟨[
  0x2e4dd0002e6b1b16cd845200008a5a824021a211,
  0x1ba4c83143d274a5224cda05400008a4ac5c020a201,
  0x1124c9ba5c8058d720004cd7b12da300336ddac4c8aa602e4dda14cd233200009ed6ce40200a01,
  0xddb26cdac5000008e528240200201,
  0x276b9b14cd8b5200008a44ccc0200a01], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part72 : PLift (P 0x119fdecfd335aa15 13) :=
  ⟨verify_root (certifiedGroups_sound [g72_0, g72_1]) 0x119fdecfd335aa15 13
    0x17001500131e308c011000f000d000b00090a908de332c0071810014000c78d91000446493 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g73_0 : CertifiedGroup := ⟨[
  0x12c7a32922548006903328920251540003595681996912a68934760001940e150325a39e,
  0x6a3480740074619a68980818d48901a8d201d001d18669a26adad6a135560001342d1507042397,
  0x19479214a90140266851944900280099a163d196292a60d34760001940e534304a58b,
  0x49009998489b74e000084005441040017,
  0x918342104c8009198605036012679214c8b7601263532485003000008400564104259f,
  0x448024cf24cdbb09103435072e00008000544004268f], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g73_1 : CertifiedGroup := ⟨[
  0x1134cc0d40d000421ad9342c264011e4249a7000000400474700239b,
  0x85ab67926602b60503420b75200008028564100071e,
  0x89003512489a6610a068224012461226998d6026661224249a6a9285400000027574704271e], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part73 : PLift (P 0x11b42fd74735a79f 13) :=
  ⟨verify_root (certifiedGroups_sound [g73_0, g73_1]) 0x11b42fd74735a79f 13
    0x11000f000d000b0009000704934d5350dab00142040030a900044e4a2 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g74_0 : CertifiedGroup := ⟨[
  0xddae43d204a90329525c8204a900c1a043d2e6c5336f1a25600119b46050311a1a2,
  0x204892e417210800819543519689b16512a5600110256050331a396,
  0x2043d2e403861500a99543520489b07200010146058031a8a4,
  0x22329534480446500658018316d6338c7a5cc2a402261530655073200010156051221a9b4,
  0xb9ac621195000010052000221a194,
  0x4232800c18b6713c63d2c52001101140092118934,
  0xe200306f1a24818f4b93754001185560593308020,
  0x206a5bc465225400100002050331239a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g74_1 : CertifiedGroup := ⟨[
  0xf1a2481294dd00a58548902a9923280065954c91c6f188635337600108c020593312bba,
  0x1f42d00812a61d0d60204898541024480588fb0813c2150b625a472001000141595042aa7,
  0xe33ec22128012cca004b00096659c67da472001000041096140bb7,
  0x3c68122603c62103080288c234cfb0651c4813c21d8d70001000000597102bb3,
  0xf1a06898d4e001000000597102a10,
  0x740074619a6512250001000000507102393,
  0x1f402a6c10002a6c1bc6b1a4720010011c14811009b5], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g74_2 : CertifiedGroup := ⟨[
  0x351940206650d489246512a54001100341503142195,
  0x38629214122001267921669286b9aa54000102451246040797,
  0x56cc24496a0103008f24c8204020649266892e4a9a8740001006f5547040017,
  0x10b3c942002167928629024b5a6540001022d4347042494,
  0x386a58085924a12a4b9a6520001006f4307040402,
  0x48805ac6a0e9430a92440502493203500b9924a9a868198720001026f5107042182,
  0xa101401a4a1874b58850000102674006002182,
  0xca0a11e4a92e6852652000102675646002000,
  0x266c583429194a92e5400000256534304250a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g74_3 : CertifiedGroup := ⟨[
  0x91284a9034142129220026625204a1aa6dd9854001188055105042aae,
  0x40c6a50ca201e34086a003c6818d4a12d6ad83540011082d110714212a,
  0x94a100cda04a53c6492b520011080b1105040b0a,
  0x1024c99b3289200c3488040c4a025002518669a46a1aa720001080f510704031e,
  0x2b6e1044cd29500001080b5100040314,
  0x1e340c006503481a66ada8520010000b510710093c,
  0x204992a41024c820400842d38691a96f1b35400110906510314093c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g74_4 : CertifiedGroup := ⟨[
  0x2b45103081440306b19f66980163329537841940306b1bc47092500010011c4197140816,
  0x7d2c62d304e001001100195000802,
  0x7d002d266792b700010000850c1100836,
  0xf1a0699a84ad1e520011000941d7100814,
  0x32800c19c67d8328002d306719f691ac4dd28560010813510d6140836,
  0x3760376713c621235000108000099500298a,
  0xdd8340034dd1e6653c7000108000405310288b,
  0x376219f68503c93234800dd886000dd88671bc685a372001080004ad710299b], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g74_5 : CertifiedGroup := ⟨[
  0x542d1c421236f1808126660b750001080004b93102938,
  0x4c8f242c000f342c184149f669a352001000024ac51009bb,
  0xf1a1629a840901490a7891a0693040524080a401266921651aa6a1b774001181270b07140c1d,
  0xa4a92041025480200194a980649bc72001001060b03140c1d,
  0x10254820400a4853848da96f1b354001109060b03140c1c,
  0x812a6f1924b9314cd035600108b460b43142408,
  0x148e2489ba006a48ce2148074910a40376007415246299c6c1a874000089271052042caf], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g74_6 : CertifiedGroup := ⟨[
  0x2a6c18a4913352000009061012040c2c,
  0x3060d334910a4dd2e5400008b46105204242a,
  0x912a4dd2e40d0091001d03491a84a9b56e98a560004aa67104005a48f,
  0x69284c107082844900711e4a1b06b1b7601e60186351a4a1ad32000189330055042135,
  0x4258800c1ac6e1b350000109120011040134,
  0xc1924b1376712852000089310054042134,
  0x386f1a14b1074cd00f1a14b10002367da14b19e4a1824d53a7800152f350ad7112084], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g74_7 : CertifiedGroup := ⟨[
  0x3c665086918589e20a53c4000c1ac67d80b1306f0a46e1ae74001101561a931021ac,
  0x294f1084000b1bc66508691ae52001001561a93102128,
  0x2148d3c60d014024635074210035a1406a3080035a168d9a67da86e93558001524031ad710a1ae,
  0x10a469e3068054d8234821465042800c1a36719f6b1a872001101171ad7100128,
  0x78800c13c6b1b870001101161a93100000,
  0x214b11940246210018346ce258de3002a6c1834608152001009161ad310012a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g74_8 : CertifiedGroup := ⟨[
  0x12260de308519410a003068d9c67d814a1ac54001109151ad6100126,
  0x3c62100a8d2003c66588691a84e9355600142d051a97110128,
  0xf1994b1084cd0011b3ed42002367d9e4a12c4ddb5740010aa5708d6102101,
  0x8d9f679284b137520010881508d6102100], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part74 : PLift (P 0x15bf7fdfd735afbf 14) :=
  ⟨verify_root (certifiedGroups_sound [g74_0, g74_1, g74_2, g74_3, g74_4, g74_5, g74_6, g74_7, g74_8]) 0x15bf7fdfd735afbf 14
    0x1f401ec74d0a01e401dc01d401cc01c402dd35cdbb01bc5a406d006b1d36698901a400453019c0194018c6add33e91a164061005f005d005b1ab74de34040590057005500530f36add34c4051004f004d004b10101240a54324dd26a959011c0114010c010400fc3cd436edaa74c4900f400ec00e400dc28c0350296ec03303900c4605ab7491100bc00b400ac00a444c0270f106c025001008c12402116174ca268401f001d001b0019001715b5ac015161004c605436add22a4011000f1a10034002c0024001c78c0050c162d9b000c68400101948d39
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root61 : P (rootMask 61) 14 := by
  change P 0x15bfffdff7b5afff 14
  exact (P_step' 0x15bfffdff7b5afff 29 13 part70.down (P_step' 0x15bfffdfd7b5afff 23 13 part71.down (P_step' 0x15bfffdfd735afff 6 13
    part72.down (P_step' 0x15bfffdfd735afbf 47 13 part73.down part74.down))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g75_0 : CertifiedGroup := ⟨[
  0x8210800c590485946082628000d33cd0b46c14401469d892b13d72002242128a44110b72,
  0x11b002148d9a6053970000200008a44110b72,
  0x1e419007921605396d91452002240028244110352,
  0x3a91a000e6752767d29720000000288e4424370,
  0x17a1893b20803ed1a069000d31897b42cf3002f6599049c8172000000808ae4535362,
  0x276590c4bd8650000000808ae0501340,
  0x10a46c0a3e808485002d1d4212367da972000200820ae4500b32], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g75_1 : CertifiedGroup := ⟨[
  0x842d1d68d80bd0c40214bd0c67982601d63924414ad72000000b03a60005f36,
  0x256851e4312c50000000103240001716,
  0xd10c479ae4052552000010e02a60005322,
  0x3a91a62c225280075236c9ac4031613a0027675b26b1824113d6e19f5800214672b8e440c374,
  0x193589c27a88201ea149632083d4292c403d4292c64131675a37400234672b824018402,
  0xc99a4e5815200034472b004000002,
  0x2098b4ed73188b2011b09d0c441164002092b4ed3a74818525128cf1d34401017a7db26b1b97800034672b8e4411646], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g75_2 : CertifiedGroup := ⟨[
  0x4a93a085009d86431256bd84a93a208084851a401047921631256bdb974000202e2a264019352,
  0x290029a46b900212449d8108ea001e6292d68580b582411092bda972000002f29264010756,
  0x13a0c94a001a679216b12e70000002d28264010252,
  0x3cd0a148d20c500691e629216027609092b92c72000002f09264010746,
  0x79904858108ea06900291a679a1602760904424b84f5ac5400230030b264018756], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g75_3 : CertifiedGroup := ⟨[
  0x1e6c9904b103a98a6c800c988429104b1b963da156000346722260018556], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part75 : PLift (P 0x2b56f2bae457df76 13) :=
  ⟨verify_root (certifiedGroups_sound [g75_0, g75_1, g75_2, g75_3]) 0x2b56f2bae457df76 13
    0x27002500230021001f1eb70c01d1b168ca3006c1c401900170433e82900541640130011000f19370cd222400d000b00091cb001c1652b6c9d90014000c00045ccfb1e891
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g76_0 : CertifiedGroup := ⟨[
  0x2525679ac4e13a54000740103840001e26,
  0x3a188ab5a8001d1d655800074ad95675808d824011e2b5b874000b00383860201ea7,
  0xc625156b52b52000000282840201aa3,
  0x16b4698a01222698b748004d32659826803cd7133c1c28202012ba645a36b1bc760014067218e04b10a7,
  0xe8007996645b268d2c540000067018c04b00a7,
  0x9d316419b4000459e68d8000c691276258041a449d312e1bc7400130200b858031a66,
  0x3162d3852000102003850000a26,
  0x413169d9646d255400040200a8d8411a62], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g76_1 : CertifiedGroup := ⟨[
  0x552c49d3140316e90031934550001064d9669d326b1bc760014063280a06b1aa6,
  0x1547d01415274b132540000063080806b02a6,
  0x251f6192c4c90588326283a40009d96619326b1bc62d38780017063288f06a1a41,
  0x3a26cab2296a000744d9564503e800a59f68d9c4b5b6760011402228d82a1aa3,
  0x1c46d3c44d15540011000028982818a1,
  0x8d801d3967536740013400208306018a1,
  0x104752549d16403961d1040166151b4010459b84752569dac7600134012a8386118e1], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g76_2 : CertifiedGroup := ⟨[
  0x1d13655ab40236011c400059a3671b96ed9156001b000808f06a1aa3,
  0x1648d93475846882059000822cd3b025164788c66db9740003000088e86b1ae3,
  0x2d1668d936011659234789b520000000088486b0ae3,
  0xaa4ec13409a000c64da7655808d864011e26da55400000000a8f82b1ae3,
  0x7d2340fa001044d9b69da56ad3b5600080028a8f8491a62], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part76 : PLift (P 0x1f467ab8fc6b1ee7 13) :=
  ⟨verify_root (certifiedGroups_sound [g76_0, g76_1, g76_2]) 0x1f467ab8fc6b1ee7 13
    0x2700250023002112b58c01f16964c01d001b169269890064005c56dd1005404401300111c348400f000d000b0b358d710024001c70c510014000c64c001171228d1
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g77_0 : CertifiedGroup := ⟨[
  0x3c6f507a8fa0f5001eb78da332d4305900593c6e1b44308152003710010896539006,
  0x3c6f59943d1050003710000892518000,
  0x2c8f32297a009134f100016479bc645af6e1b4540017168200665a0087,
  0x7b3edcb014b749ea007b00296e93d6f1b46658d540037100208b258a185,
  0x688ca1a9e201e3048f2001e601e6bd344f19963dbd740035108008f258a106,
  0xf31ecfa001e63d8000f6518d60166091e2bd99700000008008d65aa187], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g77_1 : CertifiedGroup := ⟨[
  0x798f68d1c4e00000080085200a187,
  0x74693d40074513d469af700020008008845a0185,
  0x1d001d0d6f5bc46528520031000100461a2187,
  0x3d4e107403867d3d4007ace21e8cb3cc0b00386f18041d13320033000008f2589183,
  0x6226c001d146e59d70003300000022589181,
  0x2d4f100710d4b59f4f5b1520035026000b049a002,
  0x1eb1e8e22081c4e50003867d3d605876c980a10147d3d61d3a320037064100b44b8082,
  0x1ea0e8e2003d6f19c4a132700036060100b4488080], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part77 : PLift (P 0x3716f31af65bb1a7 13) :=
  ⟨verify_root (certifiedGroups_sound [g77_0, g77_1]) 0x3716f31af65bb1a7 13
    0x1b0019163005c524420054004c64c011000f000d000b1cb50d93002452400718900141856b000c00043cd625c50b (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g78_0 : CertifiedGroup := ⟨[
  0x51214951e4e13a52000700003240120216,
  0x8b2ccf242c00c5a449d84e82200116792166d964f1997400170200b24a530256,
  0x10a46c92028fa50800858848db84000858848d9267d284f5ba76002710013ac0168b36,
  0x346051b4000858848d9b671284f19656001710013a5a400b36,
  0x94214f0b68058a7462031008f400c5a144139610a00276213164139603a6110b27d9276000712008ac8550b72,
  0x18a4e822041314000a19e685a36019479286249270000002019a42050b76], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g78_1 : CertifiedGroup := ⟨[
  0x104c500028679a168d80651e4a1892e000002018a42010b72,
  0x410844900031641216499970000002019a42050366,
  0x9d044000a19e685926f51952002202019242050356,
  0x31609044000c5b4609046f1bd54003012001ac0100b36,
  0x2121400b4c50848da56031611064d10001969d884c58065a74249c43d967400041200aa52459b72,
  0x4100413169d8f465125200040200a242058352], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part78 : PLift (P 0x375213bade579b76 13) :=
  ⟨verify_root (certifiedGroups_sound [g78_0, g78_1]) 0x375213bade579b76 13
    0x5c005436c0130011000f000d000b1eb78ce31ec009129001c2240050d1000c0004345a218563 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g79_0 : CertifiedGroup := ⟨[
  0x346f100751f4c9ac41d3d720030169200a05800a2,
  0xfb72c6a628068c6a78800c5b46032602f4a5346f1bd63d99740032169200b258a0a2,
  0x26c8a2a97a055134f10129e200136f191455af6e1b4560017168200267a0296,
  0xab3a86a0551f40aa001461d156bd996a132740000168100b67aa0a2,
  0xa33e9d300146751f4c9b86553d540025148100a032a8b2,
  0x50c3a2a81543519400d45528465af6d1bd540025168300a220a092,
  0xbd34665044353d52002016830012402832], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g79_1 : CertifiedGroup := ⟨[
  0x168e21a98a26800659c4e9a8406a329420710740196710d4c5ba6f595740025168300126a28b2,
  0x2942d0d4c53d5200210602000020a8b0,
  0x1c4a1324f100f1ba40ca001c67dba655286f58454003714830096728810,
  0x196253c4710388012c005188475b867d3d60a200136f1b863095740033000000b2789bb6,
  0x598241100213d451154e19d72003300000022789194], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part79 : PLift (P 0x3716b380b67bbbb6 13) :=
  ⟨verify_root (certifiedGroups_sound [g79_0, g79_1]) 0x3716b380b67bbbb6 13
    0x170015193004c0044003c00341e5e3002c2840090d1001c7244300141856b000c0004704424e881 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g80_0 : CertifiedGroup := ⟨[
  0x10b0895a5a97a010b5a97a0ad2d402d6851e4e9844e1b46011458000f54b82260320297,
  0x8d9f4e983c8a200236799f4c9b86013d4112d58002714b10ae032aa11,
  0x42429ca2897a010a46c0a0021621236b13d67d326492858002a54b10ae0142b32,
  0x1086b42ca2001e68581086a000843594655808d804111e27dbb72000c10800ac0322bb3,
  0x421a800210d651956023601044789f50000000800ac0302bb3,
  0x85a36211f4c93d52002014800a803209b1], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g80_1 : CertifiedGroup := ⟨[
  0x3cd0b288000f342ca3021154149f4edb654000c54800ac0300bb3,
  0x21651814491f4953256000014012ae03603a3,
  0x2b4010c4852d4bd00852f61d2d400b4590848d842822000c4bd956adad6e1b276000b54b82a006019b5,
  0x16a3894256800592c4f19b471286c99348d0858001f44392818680b82,
  0x46c025a8e25095a011b0095a3680268b246c2340236012b6b59c4a13c6c98458001d44392858680315,
  0x329a3749e20d10c4d90389420650065346e9bc6b5ab72001d54b9281a001004], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g80_2 : CertifiedGroup := ⟨[
  0xa12f402346d2c471284f1b270001954b1281a000000,
  0x652f6d93b6011b52000854b1281a001101,
  0x62569e201da5e8b272c36403945932671994a19b74001f54b9281a401000,
  0x65344e93c41e23294206d00b53c6d18c4bdab6110056001f54b9201a001017,
  0xca6cd5b00822000258ca20a51e4ad2d418a00800a5ab6b5bc665a1760011423a224a380297,
  0x44d04281d40121441256d9ab5400134028a22a390003], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g80_3 : CertifiedGroup := ⟨[
  0x7980485254d9009db84f1294004ed4b00eb001d69da9695366ad84740013400aa26a790215,
  0x194852b4a51e520013400a0242700200,
  0x78804a9cb20c3c40254e59065927619135400130000a22a7900d5,
  0x3cd0b0092a0c80079a1610a20800591e6851066da56e5af56000200a8a26a7902d3,
  0xca1e94a001943d29685ad651345400111423826230a241,
  0x758d43d00e1894552c4c9865200010612003230aa40,
  0x46d0a1a98b011b708046c008d9e671286e98072000506030a7230aa01], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g80_4 : CertifiedGroup := ⟨[
  0xf20023679b86013250000106000a72308a01,
  0x10a528042d420096a74c0f4c50649c995200050233824220a241,
  0xa53141900e1b1402f4d1994352d685bc54001116b38a32002840,
  0x52d0b0a7838b4224aa9688c0080805ebc6f52d56003010222ac0380bb3,
  0x84850d46501086a000843599655808d804111e2711f72000010000ad2382bb3,
  0x421a800210d665956023601044789c50000010000a52202bb3,
  0x10a00216212367d9252000010000ac81c0b32,
  0x421a800210d665956023601044789c4a12d54000010230a52242bb3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g80_5 : CertifiedGroup := ⟨[
  0xe278c3a0f1000196713c6f5926558856003110002a9a3c09b1,
  0x19308832001214c900b5a14bd00bd84419004c9bc6ad3d78003014ba2a80510a53,
  0x1934e80440044bdbc6c9154ad3d78003014baa080700873,
  0x2f6ad3261100c99040aa00166d1ac4c580a5ab4d12f29d88740000169a8a006109f1,
  0x55276b132720000061a82002101d1,
  0x85a367d326212b540000168a0a803009b1,
  0x2d6bdb241d2b4f50856002014ba8a006101a0,
  0xf1bd6c9828800bdb64edb960346f53c23d8652003a549a0098108043], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g80_6 : CertifiedGroup := ⟨[
  0x3c6f5b26ad0050003854980098108001,
  0xed39405284bd0f52001a54830010008012,
  0x104a52b4491b4d93b54000a441a0088450053,
  0x368321e9da0b500b1124f5bc6a13267104560038443b2098448051,
  0x1eb2499256800c9bc63d001eb78c00adbb4d9a96b588720038462b00884c8141,
  0x3d621124c92b500038460800880c0140,
  0x19154491b4f13252003004018088648041,
  0xa5ab4d93b61913540008461a8880680141,
  0x1e37ad93568222a81f4c93d4000f1bd6c9954ad844192776003a549b8098308053,
  0x39405284bd0f54001a54830010008012,
  0x491b4d93b4052756000a441a8088640002], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g80_7 : CertifiedGroup := ⟨[
  0xbd9346d1040036d7b4e803ec006daf69d904a5ab740002008a8aa87d00b2,
  0x1d601d61d104e5a7520002000282287d0090,
  0x7d807d8549d874413954000200008aa87d00b2,
  0x234a19b4710368ca4294a017b5a90a01420a1194bda16e5bb6d99356001a56a38a3a098030,
  0x9d9047129413a3297a00236a187471326ad9254000016ab8a122580b0,
  0x4e8ca5e8008da861d1c4c9ab520000168b8a122100b0], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g80_8 : CertifiedGroup := ⟨[
  0xe2002367dad68504e8050c9206d00b5a14a1af66580b5a84712148c8772000000a38aba3d00b0,
  0x3e882002f649194a1a170000000a18aba150020,
  0x510f48500551b49d874e5995200020022822a3d8090,
  0x16b00236a1924718747d2b54000000a98ab23580b0,
  0x11b50c008da86f13d61d124713256003214018a9a7580a0,
  0xedb669539403b67d3940346d90003c6f5b26ad8d465926412158003a56982aba3d2010], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part80 : PLift (P 0x3f56bbaafe7fbbf7 14) :=
  ⟨verify_root (certifiedGroups_sound [g80_0, g80_1, g80_2, g80_3, g80_4, g80_5, g80_6, g80_7, g80_8]) 0x3f56bbaafe7fbbf7 14
    0x1fc01f401ec01e401dc01d456ddb6cc07300711eb78406f0b11ac06d006b00691db6cd2910c0670065006309332c490184017c0174016c46c6b38c22164059005700550053005108324ccb42cf1013c0134012c012426d2b3ac04704901143c5c1010c010400fc00f400ec5ad436cc0391c156dd100dc00d400cc00c45ac02f1393ec02d1797ac2204402b002900270025033008c0e57b0084745a318401f001d001b0019001700308c9b42c015059004c0a401109a3a489003c0034002c0024001c6cd435ad5b00141e40030110004184d1
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root62 : P (rootMask 62) 14 := by
  change P 0x3f56fbbafefffff7 14
  exact (P_step' 0x3f56fbbafefffff7 23 13 part75.down (P_step' 0x3f56fbbafe7ffff7 14 13 part76.down (P_step' 0x3f56fbbafe7fbff7 10
    13 part77.down (P_step' 0x3f56fbbafe7fbbf7 46 13 part78.down (P_step' 0x3f56bbbafe7fbbf7 36 13 part79.down part80.down)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g81_0 : CertifiedGroup := ⟨[
  0x91024b18c402569918402c61904e80091a76b18049a14988f6c5947200000210f20556974c,
  0x4c84a18804ad32002463da74c5947000000200f004569344,
  0x1549d9d4c58c5000000240c0242412c9,
  0x3d266290d402e609009d82400055a469d80498f4988d6c5a07200000241d12424b6cd,
  0x2e64904c972002e631246c5a07000000241710424328c,
  0x1e9331aca200166b193400d49980173049330b90f420946c599720000025140265ab18d], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g81_1 : CertifiedGroup := ⟨[
  0xb2002e659b160d19500000024100025ab08c,
  0x4a8620032189634ec2742104a862012b188aa4ed630350241921498947200000010f20078b1cd,
  0x1d154b18c5000000010720020118d,
  0x2a8154310059884352469d317200000200f0047ab144,
  0x48c048c4258caa62800b19566d1340aa4091200204899564d1b6c5ba740006021197083e3109,
  0x9a188036c6a42933628036d8a42813401b625286552c6113a740006021143083e3254], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g81_2 : CertifiedGroup := ⟨[
  0x812666dae402244922001b48126689ae6e9a85400060051570868131c,
  0x48ca31a8036c320024651ac6e5a7520006001095081c3154,
  0x4e800b1a76e58f402c61102402469d02480091ac69db963d947200060010d70854915c,
  0x1234e81b4024681276e5965000060000d70840015c,
  0x1b699006da64813963d2e52000600505508748014,
  0xb1ae611924513a54000600504600361399,
  0x316853940d0c4752654000202004625529318,
  0x4080081944e9a26992854000600014507729011], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g81_3 : CertifiedGroup := ⟨[
  0x4cdca2883940d264132068001d20689ba6519972000600004723788199,
  0x4c81a0007461a26e99450000600004601308199,
  0x22699ba6651352000600004726680099], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part81 : PLift (P 0x64275f72ffeb7dd 13) :=
  ⟨verify_root (certifiedGroups_sound [g81_0, g81_1, g81_2, g81_3]) 0x64275f72ffeb7dd 13
    0x2d002b002918b1ac02704900942e40230021001f001d173006c2a58b006422401700100540e4cb004c0044003c62dcb3a400d000b10b728510024001c00144a5cb288c1000c000472d722e553
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g82_0 : CertifiedGroup := ⟨[
  0x30c005103461a66d93b7200084000500112d93c,
  0x2168da660d0051a440fa00a21e8fb48d93002168d834988a72000844005a8112d52c,
  0x3d364ed2350000844005880028104,
  0x4c9ca02d0029264853968d8f72000240005e0000dd3c,
  0x1534898207d0008a54c1260d2358993002a6613060d2632000005145a8112d12c,
  0x54c2a409244b1b070000001145a0000d12c,
  0x1649130418200164c1a46b180c1834a92623dae54000005545a8150d12c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g82_1 : CertifiedGroup := ⟨[
  0xa23a9da015358802895300a254d9276dbb0c99b00366753b66911340008ce5448a4561140,
  0x11b0451a4753b6993652000842444824561100,
  0x2a602a6c937611334192c5400028e5448a4500050,
  0x1687260dba039264893041ca1c82341ca068724cdb30e5304312a275bb74000ac5544c20005b38,
  0xe50c439324b13052000285540420005a10,
  0x13b09d1f4e59840c24c872039184000318e659a7689808d0e4613967c9d7400020000cca5545b78,
  0x618b4190248c21c20a050860b12182c3036a89a77200020000cc81545978], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g82_2 : CertifiedGroup := ⟨[
  0xea3e96264c2a402a6112c6910168fa2482a402a6112c6912e6dda74cd8f58000a8e54bca4548838,
  0x723a92a4c9db01534880095aa6b93769d224cd9856000a8a44fc2544d020,
  0x12b5497201530480095aa6b937689336191856000a8a442c2544da44,
  0xe4598649500c800918f62d84a85a03900a982491966b1ae7200080454348144d864,
  0x1c8054c1248c0e402a609246592c7000000014348140d864,
  0x48c7b3ec00190c4a9966b1327200080454308144d064], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g82_3 : CertifiedGroup := ⟨[
  0x3b649254153742d1f54000a845020a104c824,
  0x32189624e99a0950649d009580958649da24b9894ddaa5600088e54f4a4049244], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part82 : PLift (P 0xacf74fea556df7c 13) :=
  ⟨verify_root (certifiedGroups_sound [g82_0, g82_1, g82_2, g82_3]) 0xacf74fea556df7c 13
    0x2b00290027002500231bb66d3b00844c401f01960c01d041006c006476d2a6c4017001512b34889004c0044003c08d2b42400d000b00090d33a9cb144007000500031cb0004444d33a969
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g83_0 : CertifiedGroup := ⟨[
  0xa9a4600c48124639336d53a5400042845598400d02c,
  0x15348c00a9a467531635395400020a4559a400202c,
  0x62409231c99a000747da363501c800998d4a9a06cdb57400002a4559840070ad,
  0x4cc007da3639b1520000020458840070ad,
  0x7d2466928401f491807d24675316e58d540006220151a400b08d,
  0x48942548144652a41420cd00a911469b0691ac609807133639244c10534000009155b9612512c,
  0x60d23389630812a498b352000009155b1200012c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g83_1 : CertifiedGroup := ⟨[
  0x1f4a1050833402a4451a6c182691ac54000009151a96125124,
  0xc19c691a843d2c54000003111a1610c124,
  0x18348ce258c204a92621226080018348ce258c204a92623db174000003155b1202d12c,
  0x2c6850f4a12a5200000015520000910c,
  0x2a4310007260d2358c130712443930414b154000003145b9210512c,
  0x306310015360c9a62c2d48505a82840336a930681936d53a7400062b250b261a7000,
  0x214b5b14e50d5200020b250b22002000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g83_2 : CertifiedGroup := ⟨[
  0x18a7286a32800a9b0606a001c639b06c5850800a9b36c18341d354e9937600062b2500125af0ac,
  0xa1354e9874210188ca6680c47500319d469396c9ac7400062e11002600b18d,
  0x1d1a4a1003d9a4a1324e58d5200062601002600a185,
  0x11a5a8423a8b200246211c47d2d6a132635395800020f351ab640212c,
  0x910018346ce30024621286000c1a3671286b19172000009351a12027129,
  0x42d1b0024639306b13370000009341a00027121,
  0x2d41820005491ad60d9d72000001341a32007129], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g83_3 : CertifiedGroup := ⟨[
  0xa900752a691306b1114c9395400020f351a32027000,
  0x850d4b587475234c93556000625311a200061a5], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part83 : PLift (P 0x6af755bb75af1ad 13) :=
  ⟨verify_root (certifiedGroups_sound [g83_0, g83_1, g83_2, g83_3]) 0x6af755bb75af1ad 13
    0x2d002b0029002700251d36ac3b26c0230790084007c54d0a28401d12240401b001900304931005c0054004c2cc0110f972d71003c0034002c74d736e4009000700051d3000c1e40011b960cc1
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g84_0 : CertifiedGroup := ⟨[
  0x8da6601044d5008d8847d32400847d8001f6718868db64e5bb74000e6400489658819d,
  0x590344da34d9395200024000488058819d,
  0x99364e5bb6651354000e6400402648009d,
  0x38dcb64c2349904480168e246c4350c2040d224990c2d93b74000a44015d3200593c,
  0x113000547523621b672000240005d3200093c,
  0xc91c4039681364eda854000a44015512000834,
  0xe3089923ec04c800a8c272d1b34c0b48d0847d1c2d93b74000a44005d9710093c,
  0x3e800613968db672000240005c8110093c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g84_1 : CertifiedGroup := ⟨[
  0xa330d024480d40030c2a46cd23ac204a1192e53b74000e02010d271a7120,
  0x4080065a0635286e922520004000105271a7120,
  0x351847db641d00014661a0489807100019689a061d8d6d9ba760006400015b31879b5,
  0x2688a4091200cb1086a0111a42d01680051986698081944648d689a8720000000105971a7bb4,
  0x146210d47d9a500000000000841a79b4,
  0x1430691d4000718d47da8611b2720000040101b71a7a90], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g84_2 : CertifiedGroup := ⟨[
  0x9a38942051184013465286818288ea308d23e41144d20465284708061d3b540008000101b71a73a1,
  0xc3349b20351a4a1354093a62d0056000e620100250a6815], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part84 : PLift (P 0xe66015fb77afbbd 13) :=
  ⟨verify_root (certifiedGroups_sound [g84_0, g84_1, g84_2]) 0xe66015fb77afbbd 13
    0x1f001d001b001900171d348dab0054624ab004c00446cc3a06400f000d1431a879002c0024001c22c9b2c4005000300011431ad09 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g85_0 : CertifiedGroup := ⟨[
  0x2a6650f4cd03899a3681f40054d2b66c926ac4306d3340194cdb56a90c3200002805289e569144,
  0x652a40fa002a695b3649087000000805289e161104,
  0xd50059064cd9946daa5200002805280e569040,
  0x1c4e90248da03d124062007a2ccdb54ccb6299b00286512a6e91a3400040a05289e569144,
  0x25659064c59b7200040201280e569040,
  0x95b16591b699365400004205680e569100,
  0xcd044b132403b61d0841b202100d5844cdb24ed8d4719276000e6e11203404a1d5], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g85_1 : CertifiedGroup := ⟨[
  0x6c8084035611336c93b6351254000e6e11000004a1d5,
  0x28421324ed0d4039621324a106c8084035611336c93b6359366d2358000e6e11080a4ea1d5,
  0xea0899a0c9320591b4653240da3294206d194a1084c9b96ed8d56000a0e11402e54215c,
  0xdb1a8cb0750c40da0750c495bb6c9804113356000a0e10602a5c3015,
  0x12b1880328da76d930310021114a13b6651b6e59356000a0e11602a0a311c,
  0x6d8d4cd9960336750c401b40ea1892b66c1346d194a0bb6c98054000c0c11602e1e3105], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g85_2 : CertifiedGroup := ⟨[
  0x6d194cd8d6213b52000c0801202e1e3100,
  0x188a2002c61d1346d997400000010602a1c318d,
  0x1332692a3680268da50c1a00d0059034352866da66e53b76000e0201602c4ea1d9], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part85 : PLift (P 0xeee5568be5eb1dd 13) :=
  ⟨verify_root (certifiedGroups_sound [g85_0, g85_1, g85_2]) 0xeee5568be5eb1dd 13
    0x7c0074006c006408dab005c2c4015031004c1e553004438400f000d11b3e400b0009000716308d710014000c000464d63089b9 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g86_0 : CertifiedGroup := ⟨[
  0x3069d2a4cd80d98744d00033699356a930631a57400006904e0055af1a0,
  0x4d00618d4a9b069d335200000904800158f1a0,
  0xdd2a49918449284018499a540c2489525080095264a9984c1b76d5ba76000ce145700116f1a0,
  0x54932609ba06526402a61d304d5934ed9b54000ce145500a4850a0,
  0x18a01bb189d304d3b40b2002e6e9b160376ed352999b70000ca240d0094cb080,
  0xc248800b9a44c5a76e000ca2409009480080,
  0x376e9000376e9a6649aa50000ca244d00004b080,
  0x591b465266ed0d52000c0040400b5ca0a0], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g86_1 : CertifiedGroup := ⟨[
  0x134000ddbb69db36151b54000cea4480085e00a0,
  0x6d25401344500598d46d28621bb615365600084341602d4ee1a0], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part86 : PLift (P 0xeeb45fd2f5ef1a0 13) :=
  ⟨verify_root (certifiedGroups_sound [g86_0, g86_1]) 0xeeb45fd2f5ef1a0 13
    0x130011000f000d000b000915360d9b001c22503001434400300011db3a513 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g87_0 : CertifiedGroup := ⟨[
  0xcdb5401304390069804e506a8034c00cdb5689b06a98c74000269040c055a5851,
  0x306a9224cd8652000249040c05500850,
  0x449520610b402a64d16489b06cd0654000209040c0158f851,
  0x3b625284490169da249420a93b4000a1aa6d53a68937625b076000ee1452c0014fa05,
  0xc4a9354dd224253a54000ce0452c00001a05,
  0x76c32329020491948133410250892065204019481286e9ae62537689aa58000eea45250304b255,
  0x1025491266c00c1334dda0489bb6191656000acb450d02442a50], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g87_1 : CertifiedGroup := ⟨[
  0x6cd02188b20c8004da8681000136a199481b66013b760008434529024e7241,
  0x1db2284a6ec2842537419a01426ac4a6eddb04d16419334c4aa72000caa4500004e7a40,
  0xa1934ed9670000c024100004e3240,
  0x74c4a5cc00ed91425376312a72000cea4400004e1a40,
  0x18266800cdb04d5bb64d0b54000c6b0120000e6850,
  0x37489334e900c8314cd0031354ddba689aa68130560006ab450d0000fa41], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part87 : PLift (P 0xeeb452d2f5efa55 13) :=
  ⟨verify_root (certifiedGroups_sound [g87_0, g87_1]) 0xeeb452d2f5efa55 13
    0x64005c0054004c004460d0344c00f1c900341e4db002c28400900070c33440050003000112b76ce9 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g88_0 : CertifiedGroup := ⟨[
  0xedb74151240723a80200ea1c92a76dab075314350f20254e9b74b8b36c11f56000ceb4120a404e065,
  0x3b645a540e21a9da0e9004d164ed9b4712860256ed1d2218476000c024120bc4ee171,
  0xcd854d5a5439325200002e0020844ac065,
  0xe9b74151b4006edd31c8324dd02c800d5b264d8e66db3720004ae4100884ec065,
  0x1f4d5054dd3a500004a4400080064021,
  0x6a8923e800d59366d1c4cdb25200002c0100bc4c8061], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g88_1 : CertifiedGroup := ⟨[
  0xcd006d1c4cdb56c90019b3e892003367d124d5b26dd80cdb549532474ac74000cae5120bc4ea000,
  0xe49530408a04d1b4712860d21c92a3a4004d1b47128621b66ed85560008471120bd0e6121,
  0x890b4027615007d18469874e58e60074611f4e5942953b56000a0200a4851a79f1,
  0xc41d25639306692c4c93556000a251434040859b5,
  0xb100b18b4393060060c5b0352a4000318e6c193689a4720000011434811879f4,
  0xc6393064da5500000010420801879f0], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g88_2 : CertifiedGroup := ⟨[
  0xe44d30600c439134c1a54edb252000805142081187894,
  0x3930601f439306953b61d32540008051430811071a5,
  0xc18b49131489336352756000a4f149400002974,
  0x128a2489726e80b4b12e4dd09404a169ba0e500250b4ddb26ed9267da858000ac5551481142b34,
  0x9100959f4b18b4253052000001103481021aa5,
  0x114b1004252a400d4613067d00c10942d8309820018635146a9a2691a874000001153481163bb5,
  0xc18b67d1240920a90039116c180425a572000001052080167bb1], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g88_3 : CertifiedGroup := ⟨[
  0x144611247d00491847da561d3b540008000120811673a1,
  0x286a92c40054c1248c00a982445246b1b06253a56000401153481165b34,
  0x18c732a92201530c80f4a9016800318e655a46c5a772000ca244900024f8e4,
  0x3b6490542d3750000ca0441000248824,
  0x284493b6a915520008020500002472c4,
  0x3b4000d5bb6558b4cd9254000eaa408000244ae1,
  0x509020028601154ed9f4e59256000e0241a58024b2c1,
  0x409cb368e300204e59b4718d4ed9256000a0240059a542b70], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g88_4 : CertifiedGroup := ⟨[
  0xc9520123168b260c048c22328048c00919f6c18b471ac7200000114159a540974,
  0x19403062d1c47d925000000104009a540970,
  0x91b062d036902608009196611194a9a27200000104159a540974,
  0x246591c4c1854800919f671306b1327400080554119a540064,
  0xe62d2740286350045004652861d204e59c6007465204e58c3200020001a5120279f1,
  0x20471002d22619277000020001a512000871,
  0xd481000196818768993520000000025120c79b1,
  0x8109471040800398b495a26c5277400020201a512025b70], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g88_5 : CertifiedGroup := ⟨[
  0xa1074e53b635154651256000e0241a0022423d1,
  0xe5b24ed874351252000e2e119400042090,
  0x112081074d5b3635125200022c0185000432d1,
  0x669aa74d021a8094c92c4310749aa003a6b1044cd8c691827400062e1195000432d5,
  0x19a031024913a6112252000408119500041354,
  0x244090228b200622ccdb54c0649d1640244024659276399c42db07400040105b09a465874,
  0x246651c611275200040004b09a440830,
  0x153228b2000b439276599b625305400040905900a465a64,
  0x71000246718e459b06b1275600000114b19a445164], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g88_6 : CertifiedGroup := ⟨[
  0x95074b1304c9000356c9824b180d53a603b4c9004d5874951b6c1b364d2a58000e2f14b50a0a42d5,
  0x3692b5898264803885a60c9a36803691254c6a00da04d0e4b19c62d306c5b376000a0f14259a0c6a14,
  0x76dab269526683344d0e41535405a1c89a6681341d0039134cd804d5b26b1b076000e2f1484000e4bb1,
  0x918b44d3040060c5b0183003062da467dac6e9335600060910918a0c69b5], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g88_7 : CertifiedGroup := ⟨[
  0x48c5a26982668048c5a2698201821285b0183003062da464d116a1ac7400000911118a0e6bb5,
  0xb44d30418216800c18b645136a19b5200000901008a0e6bb1,
  0x6d3b43507401346d3b61d054c1b25400080510118a0c63a4,
  0x1089a1a99a3680843500819144d246a1354e99956000c2b01910a0e2394,
  0x1821285a38922007260c002d0e4c1a566db349dac5600080915b01a025b74,
  0xa991400b4392766d3b625305400080905900a025a64], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part88 : PLift (P 0xeef55bdbf7efbf5 14) :=
  ⟨verify_root (certifiedGroups_sound [g88_0, g88_1, g88_2, g88_3, g88_4, g88_5, g88_6, g88_7]) 0xeef55bdbf7efbf5 14
    0x1ac01a464c0670065006300611d36ac05f18938c05d0da4a405b13a0c40590612ac05700550053005104b58dbb5c404f004d004b1d90124104ab32952284047004500430041003f09b76cab36db100f400ec00e400dc5cdbb66c0351b14e87900cc00c400bc00b400ac66d1340d83304029002700250023002107174dab2ac01f07934401d001b00190017001518b4ed9b004c2240111b12ace9003c0034002c0024001c38c0050e958d83000c6c40010c116d19
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root63 : P (rootMask 63) 14 := by
  change P 0xeff75ffbffefffd 14
  exact (P_step' 0xeff75ffbffefffd 52 13 part81.down (P_step' 0xeef75ffbffefffd 23 13 part82.down (P_step' 0xeef75ffbf7efffd 10 13
    part83.down (P_step' 0xeef75ffbf7efbfd 45 13 part84.down (P_step' 0xeef55ffbf7efbfd 33 13 part85.down (P_step' 0xeef55fdbf7efbfd
    3 13 part86.down (P_step' 0xeef55fdbf7efbf5 38 13 part87.down part88.down)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g89_0 : CertifiedGroup := ⟨[
  0x11b00800150f68db96712d5200020028085424aaa3,
  0x1c92b04900752d669a3615395200020028a834256023,
  0x13a388009da56250e62d2b5200020028a034046a63,
  0xb585401a4752d62d2b700002002a0034058861,
  0x396950e45d00a51c4ad82094a0410041296ada56499e720002002a207485c863,
  0x2b6190b44929500002000a201084c862,
  0x46c020005459a36e5a850000200090840684aa3,
  0x1240136552761539500002000988002d6023,
  0x1240136192762d2b500002000980000c6a63], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g89_1 : CertifiedGroup := ⟨[
  0x15b0c85a528056c2a1a80079926000798f659b9641a3720002000b88404dea63,
  0x468d24c8020690061a0499894bd3972004200884905428a0b,
  0x26d32408026df204d03499204bdb972004200804d000aaa2a,
  0xd48d034611a40074bd9148900bd8945500007455af68998669ab74004200884d052aaaab,
  0x79264812f600d60001d15689af681ab72004200884d4020aaab,
  0xd6bd9b481275000000080a10d002ae2], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g89_2 : CertifiedGroup := ⟨[
  0xea5ac3a009b0a88a00eb0a8018c00319366da76958e72000000a0a12d0a7ae2,
  0x1d64525401a475074450c495af70000000a0202c0e7ac0,
  0x3ac724a82a045000eb4ed2b09d02280075a76958c6bda272000000a0ad2d0f7022,
  0x134752540134750c495af70000000a0282c0f7000,
  0x1348183084a3c8036cf2001b6798b48da563980bd8646125479122992b56004200a8696d0f7a40,
  0x188f202872728ba08d3945d05e9ca2e82f402f65d3960d1d6999874004200884c6182fa2a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g89_3 : CertifiedGroup := ⟨[
  0x992f4793965d1852004200884c41800a2a,
  0x631cd124e80449330410031104f9a763925675ab54004000a8ed28417868,
  0x17b4493a40805ed124e800892f6998041276f89d6598f54004000a8cd29458868,
  0x2f40509479974004497b4cc22400c481226998e4ad9874004000884d61c0da2a,
  0x8200634493b1c810403e605276010402f625276f980bd86479262499b7200400080cc69055a6a,
  0x752740820062208eb4edf30023679864988e5000400080cc60015a6a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g89_4 : CertifiedGroup := ⟨[
  0x820252249daf6591b5200000080c449450a6a,
  0x8d0188f2029f3011a0311e4053e65dad6391654004000a06968c8522a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part89 : PLift (P 0x4a00abedfdeffaeb 13) :=
  ⟨verify_root (certifiedGroups_sound [g89_0, g89_1, g89_2, g89_3, g89_4]) 0x4a00abedfdeffaeb 13
    0xe400dc00d400cc56d2b00c45a402f06900b42654b00ac00a45acd1009c004025002301b568390084007c007424513568a9006c0064005c2c40150f15ad41004c00442a400f0390034224da7c8e1002c0024001c1a51b00142a40030390004505f23e5da
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g90_0 : CertifiedGroup := ⟨[
  0xb400b435a3611a1a806ec00359569185601268d37478b070000081281840242ea7,
  0x29003585491ad4e000000201840042e26,
  0x543da36b53e5000400120084024a2a3,
  0x2eceb70cd20dd3841501e8001d356e19d6cd80693860537478b0720041a920007481a0a7,
  0x176759a4b53e500040012000748100a7,
  0x46804699b7ac5a76e1ea5484878e4a9d054edc3d4a3c71204943276e1ea51e389024a1ea76e1ea51e389024a19a76258b65db05600292908b85485ca66], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g90_1 : CertifiedGroup := ⟨[
  0x154692d6053e4003acaa70cd200eb708aa01c300176e19d4cda76c1bd74006329208034a1ea82,
  0x388920490041124799768d8248e2016b16800b51a6799768dbd74002a00208874852a66,
  0x41124710d49d3d52002800008830852864,
  0x1ab008aa011b008d2069009d864cd1d6c1b86f50b56006329208874a06a41,
  0x13a7282a01d23405a0017641a36cd9d601045d3968d1e30000228008864a10ae3,
  0x168034c0246ceb02d0048d1e2e000000008864210ae3,
  0x2d0079a36ad3e50004220080840200aa3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g90_2 : CertifiedGroup := ⟨[
  0x3a4688202d00d58048db04cd9c520042290888142108e1,
  0x668eb46c23475002d002d1d68d9a4b5807585455272f9ab74004029288864a10ae3,
  0x5a1e800418f68d9d4cd3d54002828289820058c64,
  0x19a16892469da4a9db87a9478e240928b4193b70f52a4243c7250a83d4edc3d4a3c7120494331699b4ec05441234e13d428977400292808b84085ce66,
  0x384f58542d235200292008180080cc24], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part90 : PLift (P 0x6bad2bb875a5eee7 13) :=
  ⟨verify_root (certifiedGroups_sound [g90_0, g90_1, g90_2]) 0x6bad2bb875a5eee7 13
    0x8c00846ec01f0690074006c0064005c005460d2b1cddb004c044011000f1f31e400d02a48400b1b90024001c7ad1a144005000300011ab7ace250593
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g91_0 : CertifiedGroup := ⟨[
  0x1e68d8046d00f58f4dd00f58d407a00376599b69db36c18b540060890888486dea05,
  0xd6499546d00f58f4dd00558d409a003765990691b36c185540060890810086deaa6,
  0x5a005a1ad1b508054dd23405a003762da36a1356c1bd540060a909084821aaa3,
  0x1341d0e46d02c9ba0037659854cd8a4c1a35400608908184848e4a3,
  0x5a00db3c91b02d006d9e48d914d5b052002021081848428e26,
  0x2900290f6f5a34e002000080800428e07], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g91_1 : CertifiedGroup := ⟨[
  0xf59542d00f587404a000d655bd60166451329185700020000818006aaea7,
  0xa405a2a92301d13409a009b0a9232ac0b4012347891700020000018482a2ea7,
  0x2d006d8048d934c135520000a1081808680ca5,
  0xd615244122000d615246f5b57200202008104048ee26,
  0x1246d2b4250015b36c2a00048deb1ec5a66d3b05910415334910a3200202808904845ce66,
  0x2462d1649db350000028089008410c64], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g91_2 : CertifiedGroup := ⟨[
  0x2688246c050c3a059000b350d1b0143128a902c2b00286051668d1e300000000188406fe2e3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part91 : PLift (P 0x7aad2b99486feee7 13) :=
  ⟨verify_root (certifiedGroups_sound [g91_0, g91_1, g91_2]) 0x7aad2b99486feee7 13
    0x64369f264801700151bb004c5a4011000f000d000b0f15a9f300246e543001c204005091000c4e400103164de3 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g92_0 : CertifiedGroup := ⟨[
  0x2f6251564500e8aa00074bd956f5bc720038008008442a2aa3,
  0xf5bc40900451a4ed396252f72003a00800804428e07,
  0xd655af691bc5200100080180420aea7,
  0x4d96491824007469bb408a348aa000944515669a46bdb974001a008018046aaea7,
  0x46c020007455af6e5bb52001a0088084020aaa3,
  0x264a9a2481806d9e4022401b679266a9a06453774000084045d480aae2e,
  0x112001368982499a0520000040055400aa60e,
  0x4db2401e60d264812a6c11b54000005a449480aa22a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g92_1 : CertifiedGroup := ⟨[
  0xd65502a80035956a9b068900359540aa000d655aa6c1a24813c74001085a40505202eae,
  0xa9b0655224813c52001005a40500200cac,
  0x36d830082d4bd001d001d2a6c19b689a06453c56001805ac4d08222cad,
  0x1e499800f26ec1b4698300f24cd020c900dd1e499a04a9b06f1bd56003085a449450220af,
  0x4a00f26ec5a60d320252648100dd094812662d306f1bd56003085a44d45222a01], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g92_2 : CertifiedGroup := ⟨[
  0x22402f679266610017b128ab0000e8ab5ed1302d004991e261ad72000084a04c41262aab,
  0x154890003760da26bd9250000080804440262aab,
  0x1d156000dd836899b481925200008400454d26228b,
  0x3760da2681001bb16c154890003760da26a9a06c19254000085ac4d40242aab,
  0x3b679266611a40c2348927680128f3003b67926661206a9b076000805a4594d04262e], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part92 : PLift (P 0x7aa5ac5d4d6eaeaf 13) :=
  ⟨verify_root (certifiedGroups_sound [g92_0, g92_1, g92_2]) 0x7aa5ac5d4d6eaeaf 13
    0x8c0084007c0074006c34d5b76c019011005c144015099004c00447ad216ac00f000d000b18378cb10024001c00147a40030f100045656b649f1
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g93_0 : CertifiedGroup := ⟨[
  0xc1894030605094693560304cd8002f6ad3e625a766d327400422d8c840d000ae3,
  0xa9a7489304cd9b520002298c84090008e1,
  0x1ac00a98d4cdb069d001d35600035af69d3e6adb27400402d8c8500002ae3,
  0x74bdad6d50609aa0910002b6b5af6f980d5824c12a225bc74005029ac9024000ae7,
  0x6099a3a803ac0075aa6c19a4913572000029ac9024000ae6,
  0x6099a002a6c133691356893c54001029ac94010008e5], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g93_1 : CertifiedGroup := ⟨[
  0x1db8789501d36092bb70f12a03a6c1251895344800318e6913c41520083a01d0031074958e4e19d6c9b564d30580019250cb5290878e5,
  0x15360cda7880769cb1883b4952b403b4952b6312f6f9b274005b058c2528007804,
  0x306953b6312252000b018c2500005804,
  0x1d0c40136150e4c1914d502683a1887204d0743100310744d8e4c1b5645254c9bb58005a258ca5000a7aa3,
  0x60cd26a805e9cb26993017b349aa002f4f9b964d3261d3b76004a25ac94050808a5,
  0xa9b0691224d51354000021ac94000808a5], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g93_2 : CertifiedGroup := ⟨[
  0x4886200620e95b1c96b002d6bd8c412a0e86203107400c41d256c18e6759a72001001ac3024085aa7,
  0x4d854392b4b5a252000001ac0400085aa3,
  0x75074ed8c4391a4b53254000804a030240852a7,
  0x30631014250000c6758e491306e1a256000b018c3520005aa6], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part93 : PLift (P 0x7b2dacb52d0e7ae7 13) :=
  ⟨verify_root (certifiedGroups_sound [g93_0, g93_1, g93_2]) 0x7b2dacb52d0e7ae7 13
    0x1f001d001b001919270dab22c01700150eb1a40130d90044003c26d3a0c400d199002c0024001c64dc37a40050003000112b76c91 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g94_0 : CertifiedGroup := ⟨[
  0xc84a3692a01d1b4410001b6251e695af6e5b2560002048aa84c81aae3,
  0xd26a91209d3340234e581495854c183540002298cad0401202b,
  0x4a4a8f20953540094951e4e5aa6c1a6540002298c6944012a40,
  0x10404a4493b0891a40034d533c9330153129124e410402a689276ccb07000000986cc44010a6a,
  0x44800cda2699a94e000008824c44000a2a,
  0x208094892760104033689276a9b07000000986c440010a6a,
  0x9d2a481104c10f5200000184c904018068], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g94_1 : CertifiedGroup := ⟨[
  0x94793769502093a66807441000276e5906a9808d356dd0b295b0740002a98ca84001aae3,
  0x276bd906ad32540000048a884001aae3,
  0x9d034a9304cd0d520000298c840001202b,
  0x2a4c1334990208066d124ec7a0992f405a0033699b5689ab4a5b7740000a98ec44001aa6b,
  0xf6418d4cdb0520000a908004001a8e3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part94 : PLift (P 0x7aad8eed4d81aaeb 13) :=
  ⟨verify_root (certifiedGroups_sound [g94_0, g94_1]) 0x7aad8eed4d81aaeb 13
    0x170015001303940c0111f1003c0034002c0024001c2ed2b6ec005001000c0e4c300047c5db (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g95_0 : CertifiedGroup := ⟨[
  0xbd8a4b500ad85405104f1b854001100a89824012423,
  0x2f69d904ad009d8e4412540722296a002763910495bb6e59d74001b00a8b828037421,
  0xeda34150e4b51152000b00a83800025420,
  0xcd00cda24d5a4418266800ad854b59a4d59d4e19856001129ac9d25012422,
  0x78c621c88a70c0e44d1140206450081914312f6eda24adb556001b20881d250a7422,
  0x256611d4e13550000b20003c21020402,
  0x76c04e9db72883012a76c04a9db0913c2004a9db0913c289b56cd9372001b2800bd290b0402], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g95_1 : CertifiedGroup := ⟨[
  0xd5a44f1134813372001a2800952d090400,
  0x1d6953b6450c4d5225400192000a52d0b3002,
  0x2a6c13364d00cd9340724a982002d6bd8c4451a6e19d74003909ac282c0a7400,
  0x391d495304ed1352000801842828087400], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part95 : PLift (P 0x7b2dacbd2d0b742b 13) :=
  ⟨verify_root (certifiedGroups_sound [g95_0, g95_1]) 0x7b2dacbd2d0b742b 13
    0x54004c6ac011000f000d000b0d10a87360c009169001c7a41b0014000c26c0011e9649f1 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g96_0 : CertifiedGroup := ⟨[
  0xa90a40935619a3a800a9b06091e469356e19856001129ac0965012e44,
  0x204a99b4ed8789020f100753862d23639b564d30560019210c2929097c44,
  0x4a3c862408234950e44500812a64d10419396c1bb56001a218c29400b7a40,
  0xc47900950c4a9984c1394ed8656001b018c2961087440,
  0x17b1884a3c800c18b48d0e604a1880b4023609306399a479b874001901ac2964085e04,
  0xc180b5bb6691d52000801ac0924000c04,
  0x950c4a9984c13b54000801842961087204,
  0x2d6bdbc4793854001100a80864012e44], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g96_1 : CertifiedGroup := ⟨[
  0x76cd25ac8a3c825400b4952b6e184a95a000b4e19a4b591679a374001b0028286c0b1e44,
  0xed9d4e59352001a0028002c090444,
  0x292f6919d4005ecf30001497b48cd25ac0b4090625db876001100a8986481ae66,
  0x4ec0041276bd9d4e59354001a00a09828098c64,
  0x7901400c44d27641b94953b52001a0000a8400b1a62,
  0xc429114b5a4612a02900310a475a46b511601d49da5418977200100020b8608b1e66,
  0x1e40500311d49d9065d255000000020a8608b1262,
  0x14196a77690f1d20241016a5d3952001a00209068810646], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g96_2 : CertifiedGroup := ⟨[
  0x2d23639114b53b54000900a02860027a22,
  0x2a402049d2a66d3b641135400080404d92809846c,
  0x81a644500799140da0284a05d1d4191049db26953b609a001d69d974c9a43200080400f1688b064e,
  0x1d645324953b500008040020288b040a,
  0x104991e4ed000104eda76c9977200080400d16881064e,
  0x3b6792661da06800ed9e4998c639975400080004786080f62e,
  0x1db3c9331e8ba0291d4132000a491b265d8c4459676000804005165cab60e], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g96_3 : CertifiedGroup := ⟨[
  0x2511411a0450045a36c99e60018c4a64d390410031104c9a76cc8e5000000c04cc40035a6a,
  0x820252249d8c4e00000000c44001124a,
  0x62128f20890031224cda66a58e5000000c824c40025a2a,
  0x820252249d804100cda249daa6c1965200000986c440410a6a,
  0x6ac5a44902002a6892049d964c1b35400002d8ecd00410868,
  0x3568d266cd984a5bb5600282ca2cc05090868,
  0x264a9001124893b54c020d324658266c00bd82499a94b4985400000da6dc05010c6c,
  0x104c9a76c1337200000da6cc00010868], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g96_4 : CertifiedGroup := ⟨[
  0x13252993254a9da4468858a4c141827ac1337400080da65c00000c2c,
  0x449326a94a01ab169120022491276a98f4c1b374000029aed400018c6c,
  0x13252800892449daa6c13372000009a6d400010c6c,
  0x4480a4792661124a8008da567926600c625224908e70002000047c40005e2e,
  0x9400c425256798e4e000000043840005e26,
  0xc9094451e431255000200400644102120a,
  0x292463904493200224bda66f59872002004885c01025c2c,
  0x132002a679266c1376611756000085a44c61800a2a,
  0x1124c95a00224ada66e13c6393556001920885d20405c2c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g96_5 : CertifiedGroup := ⟨[
  0x266250e4892b4004495b4cc001125ed3356c0075af689242f5b874002900885d60005e2e,
  0x8982499af602660d0a48cbd52002800805c60000e2e,
  0x1e499af606200631291248c26479232393874000100805d4000de2e,
  0x52488b2000a44da4600b48dab2d53c6393856001920881860c85e26,
  0x4a1c8f26a8008935699a746405866a157a23c241a602f400d5a3499b32f5a97400202c82cc40035a6a,
  0x33499044801891266d336ac0031b368927239295200002882cc40015a6a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g96_6 : CertifiedGroup := ⟨[
  0x4c8620cd0031264cdb56898e461295400002882c441035a6a,
  0x2511411a0450045a36c99e60018c4a64d390410031104c9a76cc8e459175400002c04cc41c35a6a,
  0x19366c822c8ba00106993360f2148002911679b26593c639387600392c004041c3cc6e,
  0x1e4c98940521880031894c9a46e13c6391656001924045540c05e2e,
  0x2a61520c88266d3a2c8264a900a9a74072002a63da76cda2661207600002c04c541c1da6a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g96_7 : CertifiedGroup := ⟨[
  0xa4cda46a98669224e80019b4893b64c0089b36988c639167400202c04d440415e6e,
  0x892449db360106991e2a9bd5200200804d440410e6e,
  0x22491276cd8041a647880022491276cd8041a6478aa6f5b85400210804d44001de6e,
  0x283274c90f22202418202d47a40800ed9e4998c402249d82092a012b129124ec264790a2313865d987600392000f541c1964e,
  0x22400c48935699a540824a825400c441256c9a7602660d10428964c18e540000250efc00415c6c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g96_8 : CertifiedGroup := ⟨[
  0x22499aa4d50c520000240c740040140c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part96 : PLift (P 0x7badaefd6dcbfe6f 14) :=
  ⟨verify_root (certifiedGroups_sound [g96_0, g96_1, g96_2, g96_3, g96_4, g96_5, g96_6, g96_7, g96_8]) 0x7badaefd6dcbfe6f 14
    0x71006f19b70806d006b006900671c378c0651d9018c224061119017c7692960c05d005b00591e370d596ec0570055005300511ab30c04f09952d690134012c0124011c011430d836edaa70cd1010c01047ac03f003d003b1eb1ec0391593ac6900dc00d400cc00c400bc60cb34adbb768d900b400ac00a4009c009418c73008c1a4b360dc90084007c0074006c70c0190d91cc0170692cc0151e9649f1004c00441cc00f1e90034002c002422dab001c2040050d9000c6640011e94cc01
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root64 : P (rootMask 64) 14 := by
  change P 0x7bedaffdfdeffeef 14
  exact (P_step' 0x7bedaffdfdeffeef 54 13 part89.down (P_step' 0x7badaffdfdeffeef 31 13 part90.down (P_step' 0x7badaffd7deffeef 28
    13 part91.down (P_step' 0x7badaffd6deffeef 40 13 part92.down (P_step' 0x7badaefd6deffeef 21 13 part93.down (P_step'
    0x7badaefd6dcffeef 18 13 part94.down (P_step' 0x7badaefd6dcbfeef 7 13 part95.down part96.down)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g97_0 : CertifiedGroup := ⟨[
  0x793c6090044503c8ba00f278cb252c0247917401640164f19e609916f9b470005034024064da008f,
  0x5917499034a51e4e001004024040d0000a,
  0x791640024591e6f9914b534500040142040405b008f,
  0x1645d274a58241109489b854001124028406d3021e,
  0x11254ad354e1006d254edab412a76803692a76c1b4653c25984419a9700019200a200ed3005c,
  0xad00511a4d52b6953b6e00192008200ed30000,
  0x4a9da00da4a9db06d194f0966110642529520019000a200ad0025e], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g97_1 : CertifiedGroup := ⟨[
  0x590014b2eceb5a8078cb25280442517402212804400444dbc655916b5be72005000228424fb029e,
  0x110011136f1914552d500010002000243a0296,
  0x1d004d914552d6d13e520040142080007b028e,
  0x74c9004859440074c90048584c94a00224c94b3c90b011094c91525199700000040246663a029b,
  0x7921611004c98099a140c914e0000040246402a029b,
  0x1e48584401326026685032452d500000042246402a029b], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g97_2 : CertifiedGroup := ⟨[
  0x7917485000ba3cd0b7cc03a9134c822001e485844013e6026685032adb870004340084660a0029f,
  0x2d40ca00eb4a93b6cc214452d40113409a2290a00eb0511d40110485a56d9be7200514020a62a3b000b,
  0x191442519409a2296a04d11401447586495b6601044adbe5400534028a42a1a0257,
  0x269e32c94a5a80269e32c94a0793c401e4f1964a5a14b5be6e1045400530022c662da0251,
  0x1b47990419214ad3e500042000842681b0250], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g97_3 : CertifiedGroup := ⟨[
  0x428820750075276f984419809d3e61106410a20813401349dbe6110666dab7000400008c668d9025a,
  0x6d1e69903485164e004000004268c8020a,
  0x132068f24288a079214f90440044f9a1479144a5ab700042000a46405a021b,
  0x79214f9044b507c90a0022611266b5804d064f9a72a5ab520040002ac6404b025b,
  0x5d1e685944c000000000260b20283,
  0x3a0090a208274016419104859366d80751049d9645c80591b619104851e2e000000008268fb02c3,
  0x591e685914c0000000002407a0283], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g97_4 : CertifiedGroup := ⟨[
  0x3c90b2280228db04500451b679a1695804e00000020a26e3a0241], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part97 : PLift (P 0x5bf42af66efb17df 13) :=
  ⟨verify_root (certifiedGroups_sound [g97_0, g97_1, g97_2, g97_3, g97_4]) 0x5bf42af66efb17df 13
    0x330031002f002d0d14adcb7c802b00290027002514b008c0052b6cc021011007c2a401d15a0e401b0a25a8d168c0190017001516b76d5a6a40130011000f1a370d210034002c00244cd0a3cc0071216e40050003000116b70d0a14462
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g98_0 : CertifiedGroup := ⟨[
  0xd22e81a3ac8a4a8174752540b226800591767586495b1685347200081260222eda4249,
  0x17401645db16752d4853450000012600226da4001,
  0x191645d2e4d121495365200085040220ad04449,
  0x2d4d5824e91e48538520085b060026080400d,
  0x3a4d500d91d4edbf68906e9d201b25c9d37ec364ed00dd354ad384e99e6858472008df0480660804219,
  0x214011e4e9b44113850008530000660804211,
  0x368ca78d7209538401b4953660da329e15cd8a68c0079b66953b2e0019da40206a880400,
  0x376eda54c0009d8002062000000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g98_1 : CertifiedGroup := ⟨[
  0xf26a9d27896a0e9005917475ad4c534603c6b9334dca9700014ba620060da0001,
  0x6a8025a800ddb3651ba4e0004ba6000005a0001,
  0x4a9a26cc00cd376b938695064a596520089da622060520044,
  0x5ac8a6c89a00f34a94a016b26800dda54cda96d5ab720080e82a206a5a0041,
  0xda329e25299a5c81b4ad3c401b4f1ab4a5336d53a720095284a204a520044,
  0x5906495314025419164a5316e193500081422a20005a0045], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g98_2 : CertifiedGroup := ⟨[
  0x368ca78d4a5c98a00a23c95b0a53144d2d403f60a2051314fd804b5b6665ba720095426a204a5a0045,
  0x6d2b4f18044d3a500095000a202a180005,
  0x369e3569d20d9194e9006d254d98368ca784b20c97368c19402b619254ddbb30001df068200ad00044,
  0x689b22c836402e4d9346e9996e000cf060200ac00004,
  0x2e8ea6c8b276d2a0593b47506a9ba00ba3a8b262c374e92b4d4b8695336a5a254009dea6a2468ca0000,
  0x748026a9c20d93b40354dd384e99e6959152008de0682060820005], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g98_3 : CertifiedGroup := ⟨[
  0x95174cd374e1a941916520095ca022048c20044,
  0x1b276800ddbb695064a596520089ca222060420044,
  0x951d4e13341931412a749aa0e9001b376cda4adfb0ad114b5354e13a4f08072009d6a2a2028420045,
  0xad1b403a609384f1a950001d200a2008420044], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part98 : PLift (P 0x9ffa6a2e6edb5e5d 13) :=
  ⟨verify_root (certifiedGroups_sound [g98_0, g98_1, g98_2, g98_3]) 0x9ffa6a2e6edb5e5d 13
    0xbc00b426c02b0b900a45c40270d11c80250023002114b007c0074006c3a5a300646e40171d900542e50b08c01300111c30490a14400f000d0b30690a52881002c00244ac007051228d10014000c00046cdfb72463
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g99_0 : CertifiedGroup := ⟨[
  0x368ca78d7209538401b4953660da329e15cd8a68c0075b66953b2e0019da40202a880204,
  0x376eda54c0009d8002022000200,
  0x3a98a0511d495314d1366e00085a00202a180204,
  0x2d4d5ba425144e0004b0600020b20200,
  0x134d53a4f12d40b22e93a5c81645d005917475ad6c53460376f13a4d4a9700014ba628020fa0200,
  0x6ed720510051316d12d455ba6e0004ba6080007a0200,
  0x2a9d2002e6e9bf6313652008540480020a0139a,
  0x94dd814ad3540376d5000bb3a9b37eddb025384dd3a4b88552008de0480020a01aaa], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g99_1 : CertifiedGroup := ⟨[
  0xe93540364753b6fd8b50008de0480020a00800,
  0x34621802d054250e655354e9b852008530000020a05bba,
  0x54399d60620310e400b4150e6cdb76b93869527540009da60b020005b3a,
  0x4a1cd7203100150e6753b69536720008d0603020005b38,
  0x6270800658866d3c6ad00150e66d25400b4150e6e1244f1164b9a774001d2048b00a505938,
  0x6d3c6ad04a8384913c4592e69d8c52001d2048b00a505020,
  0x943980250e6d53b6951b54000c2040300a405b38], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g99_2 : CertifiedGroup := ⟨[
  0x1cc4b4a8da6c800f1996d10c40da4a800150e6e1244f1b36c5a97600915a02300a125b3a,
  0x39001a310d8b3680e400b4150e6cd316e1244f1a95400915a02300a005b3a,
  0x3a41a27496a329fb0fd314d100fd80fdb64652d4d1ba60274d9ab4ec8774008d7a28b022000292,
  0xd13841d202800e9b8695ab72000d7a28b022000002,
  0x2d1d4950168ea4a93a6cc0b4551d49500598540166151d4b5914d9bf740080682aa02a6208b8], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g99_3 : CertifiedGroup := ⟨[
  0x3469500d1a546d3a60ea4e92a0551940166752549db46c53f740084122aa02a6208b8,
  0x91344a53140296912d40296cd1b4ad356e9bc5400943a2a9008620098,
  0xad002d164a5854c5274cd80a85a6694a628052c0542d15445356b53a6913c7400143a2ab0206208b8,
  0x2d334c5002d334d5954e9a55200043a00a0006208b8,
  0x3c491384cd274c504a9d26a83a4006cddb3692b7ec2b4452d4d5384e93c21d8354009d6a2ab028620088,
  0x344e13c40384b5354f1ba445154ad8c56001d702ab00a625020], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part99 : PLift (P 0x9dfa6ab02efa5bfe 13) :=
  ⟨verify_root (certifiedGroups_sound [g99_0, g99_1, g99_2, g99_3]) 0x9dfa6ab02efa5bfe 13
    0xcc00c400bc00b470c02b0c900a46c40271d910c9b0094008c2ac62284021001f1d35c401d001b001919b52db9005c005452cb22e40130011000f07300346852b228d1002c0024001c345c308862488110014000c00042cd4b088624e831
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g100_0 : CertifiedGroup := ⟨[
  0x792168d0149500250031094959e63980959e48d212b1b552000020583a40005f3e,
  0x9400c425256798e602567923484ac50000000103a40005f36,
  0x210b48db24d52552000024002a00805b38,
  0xd1802123695366e50688344850011214d10c6959e60256050e414b84b13e7400c350103a40005f3e,
  0x1cddb2a8ea6480e400e675236ad0048720073000e6ada3675b24e1be7400cd64081860a04335], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g100_1 : CertifiedGroup := ⟨[
  0x8580475324017475246024455094e9844d1b84f98c5400c734001a60a05611,
  0x68c1a2e8523a80c439014e9074290128622a81743901c80e42917675b26f9b87400c734000020a057ba,
  0x768022a80e4ad00895a05d394393b6d99e4f98c5400cf74080040a05033,
  0x8d1d4c93b40384d13a6311e4012b4f9a15400cd74080a60a01101,
  0x42d1a649aa002168db640214210348db64e53f6ed80e5be4010c485343200cb74080a00205529,
  0x10a1091a0034655be6ad3850004170080a00205528], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g100_2 : CertifiedGroup := ⟨[
  0xed8c485394f90152004b54000a0000540a,
  0x10a3c8220086208d0b47502e802e85a46ceb0310945d1e239805d08475a3484b270000414000a60a05bb3,
  0x1c802000e62da36753250000404000a20205bb1,
  0x4ac220025679216e13e65d2c5400c7c0103240800716,
  0x959e485ac4e1b552008920183240800716,
  0x211d685ad4002e8423ad0b00420017629a16758029176851e2b5b872000b00383260a00797,
  0x4242808403b601216b59d50000800303220200795,
  0x1e685ad4ad3e5200c000282240200393], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part100 : PLift (P 0xcff4783ae0b25fbf 13) :=
  ⟨verify_root (certifiedGroups_sound [g100_0, g100_1, g100_2]) 0xcff4783ae0b25fbf 13
    0x94008c00847cc01f1b964c01d171006c0064709f3005c0054004c3ac3b004408400f049003448400b01100241656b001c2e9710014000c000474dc36e48b
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g101_0 : CertifiedGroup := ⟨[
  0x369e3569d20d9194e9006d254d98368ca784b22097368c19402b641254ddbb30001df068200ad10400,
  0x6d254b9344d9164e00085060200ac00400,
  0x8d294cd254ad0045134b5b84f10a416a0e8ca0dd38401144d2d6e1234f1ab685ba76009d882a3a2a1a04a2,
  0x34629134b53a403768523402148d334dd8a4b910459a97400049a6a9a004b04a2,
  0x1bb5c94a00134adb46e9a15200049a4a82004b0082,
  0x2548d174e1964b98468da4a8009527615174e1964b9904a53376008d084aba0ad30422], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g101_1 : CertifiedGroup := ⟨[
  0x8d134411d49502296a3290a00da06d0549d90495bb6d98756000d5822aa2a1b00a2,
  0x1b40da0a93b4a813485005d164851148d9d495bf6e5365600824822aa2adb00a2,
  0xd1964034659394fd93495365400865842aa024900a0,
  0x1235c99b14800d18a4b59341d3f74008158623a021804a0,
  0x9d854cd001a34a9b3729fb003469536602549d854cd104e129659177400835822ba00d904a0,
  0x366593f4e53452008258029200510400,
  0xd1874b50a402148d254d9ae4593974000750603a0ac004a0], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g101_2 : CertifiedGroup := ⟨[
  0x1b24e9720b531402e6c527495366fd965400884260b028cb0482,
  0x3695a001d6d9964a51049da5540080e82aa028cb0082,
  0x1d1b402e6c5164a51049da5540084026aa028cb0082,
  0x13429244b53c4e93541d27881d44d00b93140376e9bc629246cda9740014aa6ab020cb0482,
  0xd5ba6cd25520004aa40a0004a0080], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part101 : PLift (P 0x9ffa6aba6adb55a2 13) :=
  ⟨verify_root (certifiedGroups_sound [g101_0, g101_1, g101_2]) 0x9ffa6aba6adb55a2 13
    0x8c008470c01f1b1007476401b1c90064005c00543ac0131d100443658b003c76400d159002c6e400900071c37840051a910c003000114b1890a028f1
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g102_0 : CertifiedGroup := ⟨[
  0x4e99a088002135685ab695325400802c0aa242810352,
  0x4266d0b041254004ac2266d3b021104850a25d327200042c40b240810756,
  0xcd084d53a685a55000042800a240010352,
  0xd5b2609044cd2c5200042c509200000754,
  0x1c9236680228f3428066c7204100451e685a36e1bc72009108001a52835126,
  0x19691b34fd9c50008108001a52004126,
  0x196919c4cd04280085a36e1814453c72009108001ad2025126,
  0xc639386253c400e62d3340084cd80010639b36e1bc6592774009128008092c35b36], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g102_1 : CertifiedGroup := ⟨[
  0x731699a38800318e4e1894453c72009108000092025b36,
  0x724ad3b3680188724edc2001969d9c46d3c6592c7400190018aa9ac05160,
  0x621c93b7080065a76711b4f1965200110000aa9ac05160,
  0x1c46d3c65900959b401c46d3c6592c6c9a1540019045a2a9ac05000,
  0x78802c9627ed930c8074cda589e201d3589fa002b4d53a6f18846db36858456009c2c5a82c8420356], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g102_2 : CertifiedGroup := ⟨[
  0x1d301d33e91a66c5a019b169920c8046c8a3c8009db3619164c9bc6e1845600952c408ad0c25a50,
  0x210b48d914b100150842d3368d1f4a52b4e1b5560081285a0ac8025b32,
  0x1cc5a4699a7ec0e4001cc5a4ed9b0cd01c8f20021679a3645356ad9b74008028088ac8c25b72,
  0x3342d03c84a003368d8b63980cd8448d212591752000028008ac0c25b72,
  0x39000731699b4ec33411234849645d3854000108008ac8c05b72], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g102_3 : CertifiedGroup := ⟨[
  0x54210b4cda34d53a60042cf32291a02d0e405a00216799168d964c9ac7400042c5a8a40424b72], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part102 : PLift (P 0x9d2c5abadad35f76 13) :=
  ⟨verify_root (certifiedGroups_sound [g102_0, g102_1, g102_2, g102_3]) 0x9d2c5abadad35f76 13
    0x943680230021001f1db64c01d1d14ac01b1620440190e23240170015001319366c810044003c64d6248400d000b00090b364d621440070005000316370c0011d93e8a1
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g103_0 : CertifiedGroup := ⟨[
  0xb5b86112140236111b4ad008d8447104280085a36e1824b5bc6458056001900382a9a125e17,
  0x3a3a9fa66962002d6e188419a4a80246500959d4b1336fd846559f560089083832a2201797,
  0x1c802000e62da3607200800398b68dbb4fd9d52008900180a282059b1,
  0x4242808403b601216fd9c50009800081210201595,
  0x1c802000e62da3603a1c80e400c41d0e6ed95603b60123484bf70008900081a00205db5,
  0x398b4000398b6ada36e000000081a00204db5], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g103_1 : CertifiedGroup := ⟨[
  0x42000e62da36713f50009000000a122059b1,
  0xb59c4f185439155200190038301a205020,
  0x398b68d1d49501480845524600e62d0000e62da568d9d6b13f74008900183a32204db5,
  0xad9e485ad67d38540001082832c2001716,
  0x84ada160002913691802d236ac8e60084ada3484b872000100081a52085f36,
  0x54210b48d1c44d2b50000000080a12085930,
  0x210b4cda34ad3852000108080a40004b32], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part103 : PLift (P 0x9d0c3a3afa3a5fb7 13) :=
  ⟨verify_root (certifiedGroups_sound [g103_0, g103_1]) 0x9d0c3a3afa3a5fb7 13
    0x64005c00545ade3004c284011000f000d000b00090eb001c3256b00144a49b22c0030a100043c593 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g104_0 : CertifiedGroup := ⟨[
  0x1262c6268801083a32c194b9001d1d6c58c4d1904e5a1540007164012e2811187,
  0x386f11140900d100d1386f191459814b9a154001714400a92c35007,
  0x310e4919140068d230034691904c5ae6593954000316401aa0435126,
  0x3a2098a268314007401136453a6e13c63121540017024012224b1187,
  0x2c8720016685a3645134c93954000306001a804b51a5,
  0x9a008a269932cc7204d00c99045982c84201d0059914c993685a372000406401a004b51a7], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g104_1 : CertifiedGroup := ⟨[
  0xb21080740166453264da1500004064012004b0187,
  0x6524621014c9074411c52000006401a120141a7,
  0x1e374d0a00ba3ac42006268c9a000c4d19665d1d691b172001412001ae0d85126,
  0xc5a14e93c500014020012c0480106], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part104 : PLift (P 0x1716721af2db51a7 12) :=
  ⟨verify_root (certifiedGroups_sound [g104_0, g104_1]) 0x1716721af2db51a7 12
    0x1300111c3003c0034002c70de300243a40071a100142e40030f1000428563 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g105_0 : CertifiedGroup := ⟨[
  0x1ccfa2e80e459003980399747d9d6c9b8520011064000b0e84334,
  0xbb0110011176518c4d1807d8e441052c53852000316000080f951b4,
  0x722cc08400443134659b16b93852000316400080515336,
  0x1080a2a800b9b1631346e51952000316400082211396,
  0x21164001089b2cd9301a36289a007220c1040044c58c4d1ae659b8720001164000126953b6,
  0x422081942107405154c99c500000064000122143a6,
  0x211360720022189a30390524db86553c52001110400012285bb6], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g105_1 : CertifiedGroup := ⟨[
  0x314113a4f1001e374c00398b64d0000e62d9665d1d6c5b8740015120000b2d85b36,
  0xc8823c90b019001111679216b1386312e52000342528260031352,
  0x621c93b20810400c4391069dac4e1ae52000340528a20015970,
  0x114c900e5b64ed8209ca0410045ac4e1ae679a352000b44520860031152,
  0x41003110475a76ed3650000940408860011a62,
  0x228ea46d9258801888a3cc0a07901400c47527641b64edb972000b44508860031a62,
  0xe1324451d48d0b50000944528820020800], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g105_2 : CertifiedGroup := ⟨[
  0x3b6e58644100b938619062800edb66e588441a772000b46528260010352,
  0x236791640346016431346851d4c5a96113854000316020ae0525a10,
  0x84e9a16950018b4ec00213a685a54e1ac7400074212a242010356,
  0x3a4021601324192c6e10454000706328262200251,
  0x42800c5a16b1b8520001421a0240200393,
  0x74851040820211549dac4e19d520003401282202101d1,
  0x1047500211d655276082428f164810475000823ad4b4ec1048529478ab4d93b74000b441a82602103d3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g105_3 : CertifiedGroup := ⟨[
  0x42428007929685ab4edb652000e460a0240200393,
  0x8510475314950428ca5a82144125475314e5b67200074238a222210003,
  0x11214a51e4ad364653a720007420a0262200217,
  0x851047531619001d33c90b0b9009d1547531611066b1b8720007425a8260210253,
  0x2e6c5b94192c50000602528240200251,
  0x550b4c93840009d966c986898a26804ec009d31631346b9966e1bc72001116408af2681a01,
  0x13a09d1340154251f671b2700000064088f0681201,
  0x42c007921631346e1804113c52001110400a52285a11], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g105_4 : CertifiedGroup := ⟨[
  0x8500c521431346e1ba4f18454001512000af2485a10,
  0x2d0e408a008b1c8f346c0041a7664800cb20d3a62400459e68d212e000002008a42034b72,
  0x640044459e485994c000002008242030252,
  0x344311e40506890a000c4d1a76c5906e000012008a40035362,
  0x1c800210b4c5ba68da55200040200aa40014b72,
  0x1040104c5a761a220834431004134431276c586603163927414a56591b5400041200aada415b72], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g105_5 : CertifiedGroup := ⟨[
  0x210007316d1b02d094003cc5a46d4b0210145507201e4a5a34849f70000000020ac22a4bb3,
  0x792161100445194e0000000202422a0293,
  0x1a20e834431001d344311564d806013639154149150000010020a402a5bb3,
  0x6883a0d10c40074d10c45593601804d8e455052452d52000010220a402a5bb3,
  0x1d21401194042000e62da36719b4f11354001110002a9a2859b1,
  0x42c220088a56c2b44502c800e5b164da166536740013420a02626a0293], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g105_6 : CertifiedGroup := ⟨[
  0x7939415a0882745902c90a209cb6289b0cc214413144d3941c9b520002020a82686b02d3,
  0x5927611064c5134758045964851e300000020082606b02d3,
  0x13b08832001649d844193144d8045964851e2b19b520000021a82486b02d3,
  0x8d844452d60216191b402d61100b580b584485a3671bb72001900202a9a035a50,
  0x25685104191b50000000002a9a035240,
  0x392d400c4392566d3b4e59152001b00302a1a035200,
  0x2161925411a002168dad6711f6ad3b54000800282a9a415a52], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g105_7 : CertifiedGroup := ⟨[
  0x632296b1c804ec7236801687302d002d0e6b59f671bb7200190020a09a025873,
  0x27631254391b5000000000a09a025063,
  0xc6392566d274ad3b5400080028a09a405872,
  0x421696b46c0842d2340824a810400c43910695a766db66c5165600194228aa3a415970,
  0xb32090b021004508459a16b13c66d1c54001a003882186311d1,
  0xe4010007316d1b5680848d01c802000e62da36ad9d4ed9154001b00080a306259b1], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g105_8 : CertifiedGroup := ⟨[
  0x468b21681140100450b459a3600c4411669c8e60114211668d212e11d52000300008a286359f1,
  0x731682140054210b4459668d9b50000000008a086349f1,
  0x7439018872000c639a765580458048d21275255200000000aa382359f1,
  0x4ec323a92b002168d87401668502c8720016685a36959046db97400020020aa3a6159f1,
  0x468824a8008dad671394edb241d0856000b443aaa122141a0], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part105 : PLift (P 0x1f567abafafb5bf7 13) :=
  ⟨verify_root (certifiedGroups_sound [g105_0, g105_1, g105_2, g105_3, g105_4, g105_5, g105_6, g105_7, g105_8]) 0x1f567abafafb5bf7 13
    0x7500730071006f006d12b58c06b16901a432593019c5249b0194018c018456caa64c49017c0174016c016456c0364cf1015c0154014c6cd2b01445a46268404f004d004b004900470e35adb356dd10114010c010400fc00f438de32c8db58d7100ec00e400dc00d408c3358c1100cc00c44ac02f16900b40e402b0029002718900947452b008c0440211713eca1007c0074006c0064005c5247300544240131890044684b34acb9003c0034002c002478c0070a100142e40030e900041653b58d21
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g106_0 : CertifiedGroup := ⟨[
  0x1224ec120001cd2b1693b0950448d2127dae5200000040baa0505d74,
  0x2127455002900b988491ba6659f5200040040b2a22015d5,
  0x1c923002168d874713a70000400001a324051a5,
  0x256592762d0e5000040000b838604980,
  0x4ecb30c800e9a16032003a68d8b6959b601d6091649d243000040000ba3a601945,
  0x3a46d25431154e00040000b838201001,
  0x2d024052000e62da46e99c5000040000ba12004d74], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part106 : PLift (P 0xc0650babaf85df5 12) :=
  ⟨verify_root (certifiedGroups_sound [g106_0]) 0xc0650babaf85df5 12 0x34002c002408c00702900141449b000c2840010b962962 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root65 : P (rootMask 65) 14 := by
  change P 0xdffefafefefb5fff 14
  exact (P_step' 0xdffefafefefb5fff 47 13 part97.down (P_step' 0xdffe7afefefb5fff 38 13 part98.down (P_step' 0xdffe7abefefb5fff 34
    13 part99.down (P_step' 0xdffe7abafefb5fff 26 13 part100.down (P_step' 0xdffe7abafafb5fff 3 13 part101.down (P_step'
    0xdffe7abafafb5ff7 55 13 part102.down (P_step' 0xdf7e7abafafb5ff7 53 13 part103.down (fold_step 0xdf5e7abafafb5ff7 62 51 63 12
    (by decide +kernel) (P_step' 0x1f567abafafb5ff7 10 12 part104.down part105.down) part106.down))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g107_0 : CertifiedGroup := ⟨[
  0x1346d006d1e631256a5104e00000002206a1d3001,
  0x4d00511a6752560923680d400d451ad6652860144692d674886e00000021202e1f3103,
  0x1244114465014c00000020200a151002,
  0x2d4310268da00da3cc624ac8252c0079ad665282e00000023206e1f3000,
  0xb236802c8db1892b095004001e9732ccca36c12451254b9172c5b650000042d0206adcb001,
  0xb9316651243d144e000002c0006294a000,
  0xb236802c8db1892b095004001e9732ccca36c12451254b9172c5b950002202c0206adcb001], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g107_1 : CertifiedGroup := ⟨[
  0x286bd8d401a4a13a6b50d41d3e70004402b54066012080,
  0x32882035003528669af61722e81940194b9b164129602f6051a4a0be6e004002f7002681200a,
  0x1940194a5ad6bd034c000000e70006810008,
  0xb53e6051a4a1084e00400235000600210a,
  0xb210942229fa0991640d0d40114a19640114a18041d3e6bdb67000c042954000433189,
  0x16421114a10035316991640d3f6e00c002814000423189,
  0x74c53f40074f9801d3e641316d98c5000c042944000431189], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g107_2 : CertifiedGroup := ⟨[
  0x592d6990f40d194002c96b329431e800592d6652863d084f9af7200c002a1402e558189,
  0x1d401d4c5bf6990f40d1450008002814026518189,
  0x3d2645d034511d40a234811459194a19e408a3c94202800790f4a1816511a6f9af7200c002814066d2918b,
  0x1640164c5bf6950c4991750008002806004d39580,
  0x4914401646d8f46584a8622e81245100591b63d196c580591b63d194a0bf6e00800201204ed79400,
  0xba04914401646d994a18f6c00000001200ed78400,
  0x1b44900491b66528621014e00000001200e171502], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g107_3 : CertifiedGroup := ⟨[
  0x1940254750c4c5946fd075000800201206e171480,
  0x144690743125401a4a19444902c8da2080288d3188ba4ac114591b46528279817000000001206ed79183,
  0x951745112421104e00000000200ad59100,
  0x36972002e66da64c583465365400404260604a1c350a,
  0x4910479294bd364e002440a30040053000,
  0xa92e4fd31402e4c59244105080629fb5cc2840314fdae649366e58f7000a642e7004005b400,
  0xad3d6792f441124e00a2428c0040053000,
  0x50810402d6d9b96bd0350002640ad0000051408], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part107 : PLift (P 0xe642ff636fdfb5cb 13) :=
  ⟨verify_root (certifiedGroups_sound [g107_0, g107_1, g107_2, g107_3]) 0xe642ff636fdfb5cb 13
    0x3900370035003315906d33288031002f002d17b00ac00a4009c00944cd73008c3a41b54c0211b25a401f001d1b31a401b001900170db32c9972c015001300110431ec00f001148a27a400d000b00091cb7cc820c40070005000303b00040c5f35e9b25650b
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g108_0 : CertifiedGroup := ⟨[
  0x7c84242d1a1e800851648da660d3f4e59d5400e200024aa150d128,
  0x548d1d43d001d1f68d1d4e53f7200a6000249a01080a9,
  0x847d80a50847d3e6e93d614a108fa7a9f20f90843d00991640d136fd39675a37200e6000248b2588189,
  0x394fd9c5000a600020010488088,
  0x20499394fd935200c600024121480089,
  0x192e43d12465264a93d5200200046400304b4c9,
  0x2666d164002ccdb00124613d60d0f6992a635806d164b9a64a90c320020004440194cf4e9,
  0x3d63d2e60d26500020004040184cb448], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g108_1 : CertifiedGroup := ⟨[
  0x1721e8924c81c4000b996619266659b7200000040401b5cf0e9,
  0x21124852e43d1f402e601f43d2e6212160b202100211664d8d4859b4d9b9720022405202884ce5e1,
  0xfb001247d3d63d2e615ac500020005000884ce4e1,
  0x1767d9d603e6590001767dbe601861926275b6700040415040a9c800e9,
  0x2645900999845d2e6e0000004040a9c80068,
  0x17475264c12a4032249722e9321e8124b91743d00c87a2e80541d0a4351d67da34c1bd740020014668a094b4e9], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g108_2 : CertifiedGroup := ⟨[
  0x999d48d02e8ea4c80099974b99248da5720000004068a094b0e9,
  0x652e6290843d0588421487a00084b1ae43d92465aa65133540040085648a294a5c9,
  0xca5c87a108084b900210f63519649366513e5200404050282294a5c1,
  0x1f21091a2c812451008d808d864f9b6695ae52004040546820549548,
  0x421e9523280f46500958095864f9b66591b7200404014680a549548,
  0x7b328003dbe635234d99b5200404014680a10a1c9,
  0x3e6d98d40084f9a340321880059be68d36695937200404014680058b5c9], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g108_3 : CertifiedGroup := ⟨[
  0xc86200166f98d4d9935000404014400048b1c9,
  0x2e6290f45102e9720b9005d0f4291d68d9660d26720000004068aadcb548,
  0x1eb148eb00921e9ea3e8ba5cc2544cac6cd23540022085028a8cca488,
  0xfa4680e402a60d20629b050000001042980147429,
  0x312c629194852a50000000142382043509,
  0xa87260d1a588e20a9214210002a4687260d2b58c00718e6c12024d1b72000001142b9a0c7529,
  0x953040304610a4818c4a98350000001042b0b145408], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part108 : PLift (P 0xe649766bbbddf5e9 13) :=
  ⟨verify_root (certifiedGroups_sound [g108_0, g108_1, g108_2, g108_3]) 0xe649766bbbddf5e9 13
    0xdc00d400cc2840310c10ed9a00bc00b400ac00a43ac02709100945c40230b900843e5cb007c7a50b0074006c66cc10064005c72d1a4a8710054004c7cd1a384011000f000d183002c2859b404830024001c001442c0030c11ac0010b914969
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g109_0 : CertifiedGroup := ⟨[
  0x284d93e48d03891a065008d1c4a1a14f9b6603060d0c4a89e70004041152b52005128,
  0x40800a1a16d9834e000041052b02005008,
  0x72609fa002168d3e6052c7000c001144a4000512a,
  0x1534c9830680848d284000812a6c1a660d9b72000001156b1e005528,
  0x284a92c4142548254025639236b1b070000001152b1e005408,
  0x12b2c8824681248d0f47d02e81247d00491f6712363d906792172000000012aded5d520,
  0x1c48d924792147d2850000000010ad6140520,
  0xba4a91a09500712363d1f4499e4859052000400002adad5d120], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g109_1 : CertifiedGroup := ⟨[
  0x491f4f580491f4f5904cd8f40066c831e83a4cd0019336410f4493d67db07200a4090102c845c562,
  0xf5814791943d105200240800004a45c462,
  0x1fa4c862748c206807ec1a019b20807ec00cd9067d9865da3495b0560084091269cdc1146a,
  0x7ac7a2099a0092608c27ac7a049304610f41820c1184290c4e9bf6cda64a9835600a40907404b55946a,
  0x2880288bb4ad0a3c800c197495860800c1a56e9b34fd83499aa5600840916624fd1044a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g109_2 : CertifiedGroup := ⟨[
  0x2c48500b13067d2360084b1a140323e81f4006499a16a5a36cd9050000009164ac511016a,
  0x99034792a451214e0000001442c010010a,
  0xa900852a6b1b350000009154a02000168,
  0x7ec1a3490a0183028d201fb60800c1bf4cd9b60da372008009164acd10012a,
  0x3f6a1a140264cda14a51045d2360d0f54008009174a4281812a,
  0x851e402148d814a18f4591b54008000010bca45c162,
  0x2863d1248d04687a2481240042d1b2e92b0591b485192419e72000000012b4fd5d120], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g109_3 : CertifiedGroup := ⟨[
  0xda4291a011b308d22e92b00921e9434041b4850f4a11930000000012b0fd4d000,
  0x6123495174411e52008000002a4395c000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part109 : PLift (P 0xe6c9176bdfd7d56a 13) :=
  ⟨verify_root (certifiedGroups_sound [g109_0, g109_1, g109_2, g109_3]) 0xe6c9176bdfd7d56a 13
    0xac00a4009c02c1b00943840230021001f001d001b0bb7ac7b24c019061005c404015071004c004446963385bb003c0034002c72d63029f10024001c7ec0050003000100b36cb272c89
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g110_0 : CertifiedGroup := ⟨[
  0x1523439306142468284a9008d0e495b06019b61d1152000001052a3a4255e1,
  0xa91a1c983000548d0e4c1a566d8750000001042a3a0055a1,
  0x323690a010b0e80059a16752568db952000200002a3a4055e1,
  0x7db9401f6e506a802e8fa349cb3adfb0ac17401f6793964106300082a80000ecc300e3,
  0x2a7280541d0015074cd3f6d59f6e0082a80000c04300a3,
  0x511a4d53f4a90740ba668174e51a4fd805d1a40174693e6f59f68d887200e228040884d39181,
  0x236f91045d395000c208040880d11001], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g110_1 : CertifiedGroup := ⟨[
  0x6d0f400f4651b6a9bf40050cca36c1b401146d28471a36051e4f9b97400c28805285a839542,
  0x958c4a99e40500958c40107401b4712841d0848d814f9b97400c2a005285e801583,
  0x1099a079374051c4a13d6e00a088012054000183,
  0x508421e80389430280f4017495864419e6e53e600843d376713d441333000e2880120548181c3,
  0x84a103c9ba0280843d00190f479be641bd6e00e2a80100400181c3,
  0x841ba01cb109fb50c394791041899500082a80120420181c3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g110_2 : CertifiedGroup := ⟨[
  0x7281e40074cd3f6d5996a9145200c2a8040046910083,
  0x35401c4a18143d376291f500000a80100b4858482,
  0x7d9c4a103e87a001f6d59c4a180cd124d5a52dd805d1f469396291d300002a80120bcc68480,
  0x959247db94e000280002098c48480], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part110 : PLift (P 0xe6ad052afedfd5e3 13) :=
  ⟨verify_root (certifiedGroups_sound [g110_0, g110_1, g110_2]) 0xe6ad052afedfd5e3 13
    0x84007c7ec01d1e946801b00190017001500131a946cfb24c011089003c2c400d000b0533a50b0024001c4ad1a608710014000c000472dfb26592
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g111_0 : CertifiedGroup := ⟨[
  0x8d0e4794060505e8234391650183e91a0492f401247d237019e605906d93954010244820ae4575162,
  0x1e4994043103c932808404021499bf475a36d98346939540182c5844a6440512a,
  0xdda940d00d93960d2f40512451a1520002cc860aa054002a,
  0x364e59248d04687260802497b04900492f6d9b9679a66e0002c9864860045022,
  0x1e401e4e5b0639234c0002c9020860044000,
  0x1900191e6e5a3439304e000289840860005062,
  0x6e8320192640064c9aa4e5924792f700002cc8640e004104a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g111_1 : CertifiedGroup := ⟨[
  0x6082a468008d0e461266d98367539520002c5044aa1145128,
  0x792660d21410a7e8ea001e501814f99f68d9a4d9395401c244824ae550012a,
  0x42468fa64803c98280c0a468334991850104c8f24280099336614068da960db77201408d864ae110012a,
  0xea109927cd0a0751f4c93e401d415324f91f701a370014004804ae110012a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part111 : PLift (P 0x1eacda66ae557d56a 13) :=
  ⟨verify_root (certifiedGroups_sound [g111_0, g111_1]) 0x1eacda66ae557d56a 13
    0x1500130831e8011000f000d000b0009000701b30e03001410483000c2240011f14addb (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g112_0 : CertifiedGroup := ⟨[
  0x248f33691a00da3cd2a04d1b401b4798c495aa69980491e495b248d1f2e0000040469f90c7000,
  0x8d326791b4c000004044978002000,
  0x12a4680f4a9008d0e495b26591b6e00000404699944d000,
  0x79404811b401b501a040da3c81e401b479c06958c601a64e52f5401028c80636b5cb001,
  0x1248d254ad2940f24a80248f24ad7b079254012479256bd804e5b669940540102c88a69e014f001,
  0x101204bd2646d08091a0492f40124bda55019b499ab679295401000c8a6bda54d000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g112_1 : CertifiedGroup := ⟨[
  0x8d1c4791b411a388da07d006d2f6959247980510c4bda5474806e0000008028fa5cb001,
  0x1e47d8048d254c0000000028f8481001,
  0x791f68d25411a388da07d006d2f6959247980510c4bda5474a16e010000802afa1c7000,
  0x923cc16400f4599e6e5c046d2f500102008a004a5cf001,
  0x1012343503e8ea4692a075004d1b47123635a16012b72010000082aba5cf001], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part112 : PLift (P 0x1eacd8e6bfb5df001 13) :=
  ⟨verify_root (certifiedGroups_sound [g112_0, g112_1]) 0x1eacd8e6bfb5df001 13
    0x1500130011000f000d10b72df36cc00b1b900243040071510014000c000400dcb80981209da (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g113_0 : CertifiedGroup := ⟨[
  0x1091a3890a006a1087b4280d43d00350543dc0671236a13267d2d56010404a30af611a1a3,
  0x2030691a011a60e020005501a347d2d6c9874698d5401000da64a851021a9,
  0xc9406352d41d1a47d235201048520099500218a,
  0xd41d2d4037479b0501a34c91f52010485200bc2002183,
  0x1f4e98d4b5074512150000484a40a8010208a,
  0x468080cc24cc325013040305019840d2a6053770010485a44a8110000b,
  0x11a5a8fa0b52f40234c1c06c9804e010405a40a81100009,
  0x264793760d2a4e91450000480a4404010208b,
  0x23421008114499836dd3a52010480004b93102128], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g113_1 : CertifiedGroup := ⟨[
  0x101184812a60d05291a0852f411a101184812f40da9603247d2370130279817201000d864bd310012a,
  0x848505281f415184c14068db35001000d864a81100128,
  0x8118401a485944e9834dd1e50010480800b47102009,
  0x428a23480547123404242801090b3491b74cfb0014465ba6808d50010404800b9710212b,
  0x7d234690348a200e246cfa74d0b101184bd03480814e010404800b9710000a,
  0x2148d08401948114499836dd3a50010480004b93102128,
  0x15406350748d1c47d3252010004820ad21021a3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part113 : PLift (P 0x144adaf4bf715a5ab 13) :=
  ⟨verify_root (certifiedGroups_sound [g113_0, g113_1]) 0x144adaf4bf715a5ab 13
    0x1f001d001b001903b005c4c5436ac01500131bb0044003c0034002c3cc00904134c0070e100140a543000c3a5ab00047c453 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g114_0 : CertifiedGroup := ⟨[
  0x350843d9240420e800350843da86b59a6bd2152000000a122e605b183,
  0x2c8f30016479996b5914852f52010000a0226e4b4083,
  0x1a96a508e20491f4050268da03500351f6b5a867180691f6950e474876e0000002120bc4fe082,
  0xe2002d6719f6c00000021209c074000,
  0x352d4a11c40923680d400d47dad67128601f4692d674876e0000002120bc4fa082,
  0xd401144d966219b4a121500000002102484fa183,
  0x491e405256bd214e0000008022e2043102], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g114_1 : CertifiedGroup := ⟨[
  0x8082a4a91a0850848d1c40f22490a0bd1240124bd9e501a56059b70010000802afa0c7122,
  0x2031a932001843940631266953370010008a06a01187120,
  0x2640264cd9b48d254ddc050010088206949081022,
  0x1b449374953368d40500100882029090c2102,
  0x368926e92a8093206d25449374850248da3c9ba0493747900491b4dd1e701a0699af72010088a06b4b1c3102,
  0xdd1240334dd85501a350010088200a42046122,
  0x491e6999b4852f4e0000008043481c3102], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g114_2 : CertifiedGroup := ⟨[
  0x923697a0491b48d006d1e601b4798c4bda670180491e499a14bd142e010000804a691c5122,
  0x1346d264bd404c0100008040091c0020,
  0x10181449234e010000000a42046122,
  0x101204992f604060404811e4bd816dd8346d10540100c8a04b7a01212a,
  0xa10071284d5924c13760540520102a129221405c003,
  0xea4ad9b0a80035284b59a6092000d4a1ad66985501ab70018009292234046123,
  0x1c44900750e495854c1406e010001002230046123,
  0x33441404c1054711250018009010214050122,
  0x420e86a5683f421003507421ab4d5a864921520082a829024005a183], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g114_3 : CertifiedGroup := ⟨[
  0xa83a01507400d4150f6a1ad6694048d395401820029286415e0a3,
  0x124d5a86dd014c140500102a109020047c003,
  0x350744901e8b2035003913659b964180593960528444b04e0002a90900004fe082,
  0x134598d4e5a84c0002a80100004ea080,
  0xcd354fd8d44d074e0082280900000f2080,
  0x744d8d4a100151660004d96615a8701b9520182000900424fe0a3,
  0x308d26adba0cd1046d0308ea04500611a675b961d856e0002a800406d4b00a2,
  0xe8eb01d001d1366d916c00000000406d0b00a2,
  0x1e4990c459114e536500002600840414a10a2], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g114_4 : CertifiedGroup := ⟨[
  0xdd964999b4852a520000800c43085cb180,
  0x204dd98499aa520000800c632104b180,
  0x49254ad9b48d0075801bb36d2b0590c400f4dd9646d206992a6c140740100810c6b294cb1a0,
  0x3ac3a4a98204d1b4650d48500c1a04000c1a56dd8c699aa72000081046b2b1c31a0,
  0xda00db1892b0611e40f2008a3cd432c8da40c18401144d1663125674a67000000001616d4fb082,
  0x2846d034892001246d90695876e00000001202d4fa082,
  0xc23481246d204a1a64a91e5000000005694d061022], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g114_5 : CertifiedGroup := ⟨[
  0x2280f4611a69904c8d203d1a400f469884858d48dbf70018000804a055ab1a0,
  0x4d404016501a64312f6e010000804a015811a0,
  0x6140400d451216bd874692d52010000a06a051a31a0,
  0x8a509fa468114a12140114a1804528681406bda66593652018040856b024331a0,
  0x1010085194a1af61d1150010000816b020231a0,
  0x1a4b58f435364e5a840c2349425681246d003d184692d6a1b94d981501a3560182e029290d47a182,
  0x18501a063d284e53650010260090307529000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g114_6 : CertifiedGroup := ⟨[
  0x114590c46d06a9422480049356a19b501a060185018c49535468aa500100200d230f579000,
  0x228622c8da0a10f4490045286591b501a0614224828449185019a2e01000001230f579000,
  0x2896b3294206d1240144b5994a1b64e5a1500002602d220e170000,
  0x40681924202408006140681ad6d90f4e5a8520102602d030f558000,
  0x1a4b58f435364e58848528540002e021620d46a180,
  0x3344d1d48d254ad405001800928282c0a1000,
  0x1a4a1004d1b40a23a8624ad9b0451346d194a0aa6e00000825282e1e3000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g114_7 : CertifiedGroup := ⟨[
  0x1446902289a329435ac1b4650d4a1122c00000021202e1e3000,
  0xda0cd134750c495aa4e00000805282c0e3000,
  0x1d44d254c140409a368144750c495a14bd2a70010001842a2a1c7000,
  0x2340184810c49983602160523400308f2189034cc194850820dad74000088204bd318712a,
  0x84691f485ad4a10d50000008250387003109,
  0x204030481336a983500000092403070a4009,
  0x3ec2a469820612040e22681f46900711f6212168dad6352872000009250b970a6129,
  0x69304030461204cd8c4a98350000009050b07125008], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g114_8 : CertifiedGroup := ⟨[
  0x2040d304000c1a06a9036a1b752000081250b97125008], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part114 : PLift (P 0x1ceedaf6bff5ff5ab 14) :=
  ⟨verify_root (certifiedGroups_sound [g114_0, g114_1, g114_2, g114_3, g114_4, g114_5, g114_6, g114_7, g114_8]) 0x1ceedaf6bff5ff5ab
    14
    0x1ec01e401dc01d41840730a10edfb01c4525aa01bc01b401ac01a47ed0b019c1c5ab0e806500630061005f005d1bb016c5a4f302d7b01640a405700551cb36899014c0144013c5adb272ce90134012c012454dcb80981011c0114010c2840410c920d9900fc00f400ec60d1a4ae021c41b00e400dc00d400cc80c2b00c43c51a64cda38402f002d002b002900271ab0ec0250f146d933e40230021001f001d12b006c3241b0064005c00540a401307100443a41b6ad5b52400f000d0a120800b00090007000502b80d1b000c1840010a172db27c5db
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root66 : P (rootMask 66) 14 := by
  change P 0x1eeffff6bffdff5eb 14
  exact (P_step' 0x1eeffff6bffdff5eb 52 13 part107.down (P_step' 0x1eeefff6bffdff5eb 49 13 part108.down (P_step' 0x1eeedff6bffdff5eb
    46 13 part109.down (P_step' 0x1eeedbf6bffdff5eb 44 13 part110.down (P_step' 0x1eeedaf6bffdff5eb 23 13 part111.down (P_step'
    0x1eeedaf6bff5ff5eb 6 13 part112.down (P_step' 0x1eeedaf6bff5ff5ab 61 13 part113.down part114.down)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g115_0 : CertifiedGroup := ⟨[
  0x2b6559c6254050010400085450680225,
  0x2cd130292209913409a04d000d13659a4689800d0a459a6478af4d119720104108854526806af,
  0x128b23c93304d07454af403a2a8aa60e58f13120c0805abdc0700100108040526802ab,
  0x2449d0091a743d3d625295200240203904044c264,
  0x528056caa5096b016b0494a0792940050cab2495b055284b5242f589720020002b90406ce265,
  0xe44d294912d500020002210002c6025,
  0x134c50241ea1e800493d635c0619a9520124026b00004ce244], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g115_1 : CertifiedGroup := ⟨[
  0x2d701094992b416a8082a568080c7a2483a404063d06449a66a5a2740104026bc44024e261,
  0x713c44d2d402d6710001c6b5b66e5c0760116422840512906c4,
  0x1e4f13d4492b49900f13d6ad0d400a4f180ad3d62514479a66b528720032402940403d26c4,
  0x990a4f13d6b50d500030402040003c2484,
  0x2a96a50c0055286492b6f53c740032402900402d26c4,
  0x16b56805acb278c05ad7a1e8024c00c88224c034292d23d2f6f13d6653474013450e8000355c64c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g115_2 : CertifiedGroup := ⟨[
  0x10100ad094e9994f5bc5201344068000245c600,
  0x59194d1264bd2d40164652d4bd34605094d98f54010050e0401354860e,
  0xf1164a505280089a94adb6701a7560112424ac411690204,
  0x29689184052750102081a0ea02028314e92d40824e80089ad60540659296f1a4760116426a941169068a,
  0x164893c4a52d54011602620401480600,
  0x493c4f5a24a50f41b20ad12402b4493d6f1a24a58d4bd9954003242ca04037da204,
  0x10403d641294f18d520032400a00006da204], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g115_3 : CertifiedGroup := ⟨[
  0xd9a66510069124e82448927402449d9040d316f13d6a5995400324203d40355060e,
  0x13a091274a53d4f18152003242039000450602,
  0xb5264bd194d183402d60d00892d60d3446531691294f19356011252a3d41209842c,
  0x284b5134550741d2508aa0e80f4292d40294293a4b5994c5a46f53c760136422b90022d84a4,
  0x7a4e882068920990f4a50340aa0e95a0007455a46a12d689bd700022402bd40025848c,
  0x2b40d0055074ada24a12d6e0000002bd40021048c,
  0xa50340034a5a44f13d6892d500030402254003c048c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g115_4 : CertifiedGroup := ⟨[
  0xb58749104e8920912d402d6910f4a5bd66183540032402b94012d8488,
  0x1a274cc2448aa02031e83a4d100d13a6f1954893d691a8540136508b1413708020,
  0x1a25ecaa0f1194d12f489294ad3d720132508a0413308020], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part115 : PLift (P 0x13652ebd4537feeef 13) :=
  ⟨verify_root (certifiedGroups_sound [g115_0, g115_1, g115_2, g115_3, g115_4]) 0x13652ebd4537feeef 13
    0x3b003916b00dc00d400cc00c428d7b329a300bc38402d0b11ac02b00291a31e971009c009468d3a0c4023002102b007c0c4710074006c00644cd4b3c40170015001317b329a300441c401003c0034002c002480c00717138de31640050003000105978d425a889
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g116_0 : CertifiedGroup := ⟨[
  0x79004007421136ada34c000000080842080597,
  0xa83a1c89a0390b44d01c80840054398b64dab655802d0e48d824011e2e000000081842284fb7,
  0x24290e40ca02800a85a1cc4b48c024291e48d212c000000001a42004f36,
  0x8d874042002168d96605ad50000000600a426843a3,
  0x2a2cd1b09105405a002b62da364d80291668d1e2f1ad52001240281840680ea7,
  0x2864905a800b5a36d9b96050552002240299800256423], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g116_1 : CertifiedGroup := ⟨[
  0x4885258a0a08500852b6b5bd4a13a602c4e541655272e022640399200250400,
  0x1549d1240154912d4e9bd6c002640209200250400,
  0x58a0b6282b4b500ad2d605284f5ba6e022642390000052402,
  0xb11048d394c54150020642380800210400,
  0x2b6a12d6150d50000000299800216421,
  0x19402148dab6212d4e903284248800212168d8a4e9ac4c54172020402399a02216521,
  0x798f4a107a812001e63d964a5bc68d2d540032002318c049e027,
  0x1425a84a028026cb25283d40136592962d2d6f1855400320023808069ea26], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g116_2 : CertifiedGroup := ⟨[
  0xa8b246c29402b68d284b58b4f18d540012402b8800616865,
  0xf32091b248052c4a168234a500c800a5a36358b649ab720002002b884025ea63,
  0x294023601284b58b5000000023884020aa41,
  0x2d00350b4b5a363d295200000023884001ea66,
  0x7485a001342d2d4e9a36a5c152020400228840290a63,
  0x11a5290a055032804291b3cc0208d4274c003510665a949c9252000400238a42252b73,
  0xe904400542d234b53a6212970000400228a02210971,
  0x32c42000b43989705a950020000020002256b72], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g116_3 : CertifiedGroup := ⟨[
  0xf24291a52804291b088420390b4250088f202d001121679a36a5c16b53a72020400230a42256b73,
  0xd9ad4005491274b1b96254152020642309000000a67,
  0x5a9227ad8a109d2013a82c4a01d36282c4c5012808435244b5a84e9bd6119974022642319002042b77,
  0xe40900150e6913a62d2c5053152020402319002006975,
  0x2d3a4092c4f1934c523520016423008c0090e44,
  0x13a013a4882a62c8300820150b491276c580291068d1e2593c700016020098c0410e66,
  0xb403142d3a68d9f4e0004020088c0410a62], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g116_4 : CertifiedGroup := ⟨[
  0x542d244e93c4a53150001642021800400c24,
  0x49044b13c4f53a40527481258a0a01d304812400a4092d4e9bd6359f6c5a1540236423102c00d2c54,
  0x492c4f5284e90447d1e520236403100c0040054,
  0x9d88441006527611032922029002919691ad621a94f1965053156021642339a02412d74,
  0x1949188401949188405286c000002011a42010126,
  0x3298a4e822021104c5062842041001128679a168d8328220111947928624926e000002019a42050b76], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g116_5 : CertifiedGroup := ⟨[
  0x468522090a00ca4ec2204100411969d24621b16004465a449d092e000002009a42010f76,
  0xc5104490840826281244100090a4a19e68580491e4a1892658f50020002019a42058766,
  0x46882428104010465a7621316006465a74248f4491f52020402008ac2458b72,
  0xa85a4680a400a465a46f13d6210f4a53154003642031a82408d34], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part116 : PLift (P 0x376427b9ac26feff7 13) :=
  ⟨verify_root (certifiedGroups_sound [g116_0, g116_1, g116_2, g116_3, g116_4, g116_5]) 0x376427b9ac26feff7 13
    0x134012c0124011c0114010c1447a7ade358d73010426403f003d11b00403b003900371635cc0350018287100cc00c400bc1c4fb2a402d002b13900a4009c7ac02507178d59008c0084007c6ccfb007426401b121006414601005c00548040130011000f000d00b32c43002c804fb0e400900070005000300011095add278e0b225f2
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g117_0 : CertifiedGroup := ⟨[
  0xfa349227482a07d31401a47dba60fa3a98a07d31403144d3c6e9a46098b7000140200b0a40a0ae7,
  0x2d136153c4453a4e0014000000a40a0aa3,
  0xc5074152767da55000000220a0a40a02e3,
  0x1052540254b1385059d4c5805125475385058828007525505b6651ab4bdb4720231529820a21c2a04,
  0x254bd36500000408020a00c2204,
  0xe80b4251247d9a6ad36540003408880a40e0aa3,
  0xad8b47d3d469001d2f64500d9894e501a83a000d6152b6f59f669a8740033408910a40a2aa7,
  0xd6153c4f52b52003240880080002aa2], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g117_1 : CertifiedGroup := ⟨[
  0xe800e8a33ec42628068c42002212c0011096519f669ba700004120080a41a0bb3,
  0x6900512761d08475b44e0000100080241a0393,
  0x31401449daf4d18847507500000128080a41a03a3,
  0x3a1a842788ca569a2003a1086b3280d40074210d6519a47dab4a13a74001412998086102bb3,
  0x210d41d1a4a12f4d114520000128180861023a3,
  0xf1194d1ab4e90288d26c9a20513440144d19a4e1ab4e9c161d08540237508910861203a0,
  0x51194bd346213641d0075914bd3440144692f4d188475074d9c1740200528110a61a23a5], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g117_2 : CertifiedGroup := ⟨[
  0x91024251450501086a5095a0212444d00212b60084ad8d4f5a86f199700231420910061a2305,
  0x94ad00212b635284f59a4e022142091004002305,
  0x829c27883c445007d3d635286ad88500231420910840a2100,
  0x84ad80212b6e1416111446934520221500810041a2195,
  0x4262ca2688078c0740074519f6211d4c5b870524540233120010a2180bb6,
  0x709ea3a81240386f5af400e4953662d406ada75401215288a020146a04], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g117_3 : CertifiedGroup := ⟨[
  0xeb8082a568001d144d1ba61a25e80009144d1ba625b86913d72012550891020106aa6,
  0xd13a605094ad3650010450880000100aa2,
  0x346f5244e19d520021500030201468a4], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part117 : PLift (P 0x37752b9b4a71e6bf7 13) :=
  ⟨verify_root (certifiedGroups_sound [g117_0, g117_1, g117_2, g117_3]) 0x37752b9b4a71e6bf7 13
    0xbc00b400ac5acd300a40c4027002500230021001f1a308dd3007472401b0095ac01900171eb2440150013001116370e0a4a400f000d16b002c4a6010024001c08d3a0c40050003000116370e0a1c5f3
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g118_0 : CertifiedGroup := ⟨[
  0x274d184409164c000010008a00414815,
  0x489a3108520210a4012004242c3a14d1b74c00150e62d96491272e000410009a00414db5,
  0x844116410a20808400848590659a36c000010008a004149f1,
  0x2c8420590842921641344e0000100092004105c5,
  0x2b60d074e90850014400081c00400d88,
  0x7cc520110845902c80840084598a6f9a16bd194d180ad234f9ba4110b32014410885e02400d9d,
  0x344bd164008465214d12f61d3e70014010804a024001a9], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g118_1 : CertifiedGroup := ⟨[
  0x7300321ccb25298b46800a8734696a7480e40900150e6912d659294c5bc720014022ab820424175,
  0x254190e475164c529500014022a2020424054,
  0x2c9ca6c8824a8ea6282544136402547538611164a5a14bd34740013528aaa22414015,
  0x951d4e1964bd044d129520011528a2022404014,
  0xb2729b24a8ea6288209536403c4913865929641084bd34740013528a30224141b4,
  0xf1244e1b44213145929520011528a30224041a0,
  0x8d008d2b6e13c4e98341d0e52005740081c20404588], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g118_2 : CertifiedGroup := ⟨[
  0x709e3148b202100211662982c842021002116629b8675be6e00534008402240059d,
  0x4421164e13c4c00110000002240019c,
  0x3a4f138602b4e13c4e9874013e7000574008402040048d,
  0x4c80428427cd1b021244d104291a021002134691be629b84f19652005550005e2240453c,
  0x5697a6890a528344850840084858748d314e5be6d91d540043528a4a204041a9,
  0xd9b968d3e52004240a84800010cc4,
  0xd9854413e41f200224bda6601049dbe2d980913e6b50a2592974004240aadc00410cec], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part118 : PLift (P 0x35752bbfe22436dfd 13) :=
  ⟨verify_root (certifiedGroups_sound [g118_0, g118_1, g118_2]) 0x35752bbfe22436dfd 13
    0xa4009c004ea0094008c0084007c007442d7a68c01b02922d6b0064005c7cd390054004c7cc310044003c7cdc21660b0034002c00240a5e32296a50400700050003000103178dc362a0a7c961
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g119_0 : CertifiedGroup := ⟨[
  0x90a4008429a46f905680a0e842000088f356d0b7cc2b411004851e498ad7000400078564000079f,
  0x1214801085348df300d0a4851e498ad4e00400020564000071e,
  0x1e459014f9a14b52f50004000e0424040038b,
  0xea5e9a21095a5a8084ad214b534402b4b580ad2d68534621014e9be72004410b83e2000452b,
  0xb9ba40504a91a588008d256b12e6053a6f98e52004400783c20804f0a,
  0x3a96a5e8426882e4b102400842980210a475ad4bdb46f99752004410f00420804f1e], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g119_1 : CertifiedGroup := ⟨[
  0x2e6e9094990099a540044752665d2d4bdb472000410e86020804b1e,
  0x90a4852d4d100853461100410a468044004485a3695ae4b1ba70000410f82a00804e17,
  0x29174b52f4d1214e000010b82a00800c10,
  0x2d402e6e99e4d12150000410e82a60804400,
  0x85a36091e4e000010000e40004e1c,
  0x1080a488024290e41a202800a85a1cc4b48c024291e4d1212b13e70004010101e40004f3e,
  0x1214801085348df300d0a4851e498b44e00401000564000071e,
  0x1e4bd344851741a2428ea001e485a36b90145dbe6692554004010e06a64c043ab], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g119_2 : CertifiedGroup := ⟨[
  0x1f2008f2728000f346df302d00479262ad36600a4bd394f9a432004240885c40000eaf,
  0x2f625246f980bd824792630004000805c40000e2e], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part119 : PLift (P 0x35750f97e66c04fbf 13) :=
  ⟨verify_root (certifiedGroups_sound [g119_0, g119_1, g119_2]) 0x35750f97e66c04fbf 13
    0x1f001d0d35a801b0019001700151315cc0130011000f0f37cc00d111002c484009029001c0e4d370c005000300011d378da23260b (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g120_0 : CertifiedGroup := ⟨[
  0x244f12d4e98748d24682548d3a402549d90475316b19f4f9855400540238bca401042b,
  0xe90b46904a85a7481049506475316b19f48d3e540054023868e4010e44,
  0xb403e679236e9002d001d33cd1b3e9f3003a67923698a57200540020ece0010a6a,
  0x264c583441234c00400200584001002e,
  0x314f90b49d06282a4e806441004131615276f9808d3162d06498a56e00400200fc40010a6e,
  0xa4031615246f980c58b409262e004002005c40000e2e,
  0xd0a400b4f9854919645d3150004002005c80c00c2c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g120_1 : CertifiedGroup := ⟨[
  0x542d002d25679236e92e47d3e520044004038e0800e26,
  0x164792e45d23402a2e972000645d9d4c59048d9f4f9a55400400260e8e4c102eb,
  0x9da54ad834151d5200000028bca401042b,
  0x799f68d2d4e0000002058e001002e,
  0x4a93a0a82349500c80095a76758b67d808d8b402362d06495a63000000020fce0010a6e,
  0xb479234992d500000002868e0000e04,
  0x5d9d67d9048da55200000020e8e48102eb], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part120 : PLift (P 0x357427afce5c10eef 13) :=
  ⟨verify_root (certifiedGroups_sound [g120_0, g120_1]) 0x357427afce5c10eef 13
    0x1b0019001700150512e94b004c0e5c30044003c0034002c0024001c144b22ed7300145654b000c00400103970e0b (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g121_0 : CertifiedGroup := ⟨[
  0x4682a0295a6c80d47d234a100a803e91b56c05401f48dab675386f5ad74002340a93ca004242b,
  0x386f5ab67d05520023408830a004202a,
  0x70c0a5682d4010449ab6bdbd54002100a99800052423,
  0x1449d9f4c5104750348ea428a26882148d3a401449d904753167d2c6e1c154020752988aa4150022,
  0x105872a0a589223a98b075395052440ca82819400d449196f5ab6bd944d190540233529810a2152022,
  0x18a0752f4692d629414e022402b80024010402], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g121_1 : CertifiedGroup := ⟨[
  0xad3d6352d4bd02482d4e93d6092509ea0b528402d505b64e5af6059970022642b90026052402,
  0xe5414b10a47505aa0a002b4b5a84f5814e99a70022742390024052402,
  0xc51d4b107098a035284692d4e9bd67d0a520237023100a4012402,
  0x329ea4896b0751a4b501a892001d505ad669b66ad2f6513454023552a9b026142022,
  0x7ac00f58d4752d6692f6d11456002752a928a4152400], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part121 : PLift (P 0x37752b9bea715252b 13) :=
  ⟨verify_root (certifiedGroups_sound [g121_0, g121_1]) 0x37752b9bea715252b 13
    0x1500130011000f000d000b1c1289a342c009139001c4a5f310c005000300010d330e01 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g122_0 : CertifiedGroup := ⟨[
  0x70de27ad5b3c8002d1a4b5bd612a568002d3d6a12d6699e67d2376003340a928e4052e44,
  0x2b4b5844e93d6691e50002640b80046042414,
  0x208f25e81a47900793a6b1844e1c150020742980064050050,
  0x792f401e4ad2f6f5904191950002642980046012050,
  0xb10240104b1b96052349c20483946536402b411386692d6bd9e70000742b80066010454,
  0xa409194b500ad044692d6752f6e000402a80026010454,
  0x2b4b5844793d4e91a50002640380044042414,
  0x88f20e9044ad1e4953670002642182044012050], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g122_1 : CertifiedGroup := ⟨[
  0x2d409316750628ea4a83a4111a412a089d2041254191d4c5ac6e1c172022742382064012454,
  0x709ea002d505b66ad9a47d3a4111e540235403920c4040054,
  0x90d4f5802900d98d4e59d6513474002750202820152c44,
  0xd9254ad144d12f40344e9894ad3641a21297a000a451346e9824f5a84b59a74012750a92804150e44,
  0x5ac0148d25adeb5e8002d1a4b5bd68d4072012250a80804110c44], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part122 : PLift (P 0x37752b96ae7152e54 13) :=
  ⟨verify_root (certifiedGroups_sound [g122_0, g122_1]) 0x37752b96ae7152e54 13
    0x1900170f300546240130011000f091003450400b000920b001c244005129000c504a268d0b0004805f3 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g123_0 : CertifiedGroup := ⟨[
  0x104bda760823e8044c0a0a93b041234792620820252249daf249187200400080cce1450a6a,
  0x2f6051e44918500040008048e104022a,
  0x274bdbe65d009d2f64901285a0790025226bda665d186f5a95600724082cce1c52a04,
  0x4cc1a468000525ed237cc0089af609262b5800106bdbe691272a53d56006000a3dc40452e2e,
  0x75af689a44e0000008014a0050a2e,
  0x1a3c91a0291f4003ad130a923011b168124c4224022609266bcad70000000a05ce0050e2e], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g123_1 : CertifiedGroup := ⟨[
  0x291f4001ad130a923011b168124c4224022609266bcad50000000a05cc0042e2e,
  0x150144917402a46800998348da86b51a72000000a1c8e485222a,
  0x234d9974b500a1ad4d906c80029246a1ad6bdb974000240a39860812e26,
  0x94bd9e60002d1f68dad6003ad130a93900224b5a66bc986a53d56007000a2cce5010a6a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part123 : PLift (P 0x7340abfce5c5ae6e 13) :=
  ⟨verify_root (certifiedGroups_sound [g123_0, g123_1]) 0x7340abfce5c5ae6e 13
    0x4c0044003c0034002c00244e4ba52deb30c0071e100140c47b000c000452cba6c929 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g124_0 : CertifiedGroup := ⟨[
  0x22002224cf242cca0291440222480088934291b3cc0b44923421052691f70001010001ac6140f36,
  0x91194d1884050a4e000010001a42000726,
  0x213168d9747d3d40274c58640906293a00084c5a36959747dc14e1845402350200b8c4c48374,
  0x395059f45d10420a148820025505b965d1a47da3605085402370200b884c58702,
  0x91a47980091a479b9505a14e022302001244018106,
  0x41084c58041084c5b8505a74e022302008004018316], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g124_1 : CertifiedGroup := ⟨[
  0x2487a7ac220c808292a72c82020a4a9cb10525401243d3d6119a679a17002230200a244058356,
  0x1242131685bd4e022002001240040716,
  0x104082109224ed8b0112449d092e14150020102009242018756,
  0x95416e59040414953961c27a80095416e5816699e65d2152022702002244858556,
  0x7cc220024609044f91f6693d74007040005cc5402334,
  0x3e8d272800f91f6693d6918154007240001c8540270a,
  0x792660d2140221086a07900091e6f98a48580913e60904424bc6e00524000564000271e], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g124_2 : CertifiedGroup := ⟨[
  0x88421a81e4002479be6292160244f982411092c00400000564000271e,
  0x128f24c809489003522609266f5944e00224000544010260e,
  0x2100798a4f5a14f91a52006240000245002516,
  0xd4113e47d0006a309134cc0d421214f8b44518035084f91f48d8530004010004ec1102b3a,
  0xd4213e685b44e00401000464000231a,
  0x1f33c90b6883440fa0021699b44519e601f48d814149a72005010004ec7100b3a,
  0xd11e401e4852367d3e6051a50004010004ac710032a,
  0x174213e47d1d49131500050020018a180210a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g124_3 : CertifiedGroup := ⟨[
  0x84753165d214f90068ba3a80328f302100091e665be685944bd3472005012805ae390210e,
  0x1e37c90a091001a378c427cc3c48534498b170005012005ac110012e,
  0x3c465346f92141f21090a6883e47d00852660d34451976c58f52005112005ac390812a,
  0x2e4c5904d121416a3a98a108104002479ad4bda14d1be65d3854005112e05a6281012e,
  0x1e25c9c20e1174751f4f58105ad40ea5a800b925505976d99f68d8b5202354060b8a0c5a800,
  0x385059f4e9235002354020a880050000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g124_4 : CertifiedGroup := ⟨[
  0xe1416e907a9227882443d0095385051665d2e69db17202354268b020c4a002,
  0x2e44900b9244e1bd62d225400254068b480848802,
  0x3461a265d005d1d62100884200034619d65da26bd8f50004102c0042381a31e,
  0x88426280061b16e1a24e00410200040300231e,
  0x5a8ea0b92745d38621314113e5200450260802180a314,
  0x17262c420410840104211d6bdbe65d274d13854005112e08422810b1e,
  0x18a448a268d335c892089264c504493200346999e4adad4e1bd76002152686cc0142a0e], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g124_5 : CertifiedGroup := ⟨[
  0xe1416005ca0b6cc4262c05a9b282c00b941665366213165134720231526828c2142104,
  0x2e6e14167d1e500231406820c0040004,
  0x2d4d94161ea32800e1c16b9b16513452023152682002142a04,
  0xb53650594479214ad3454023150682e42140100,
  0x5c8324c98a0191248927404a448920191240034752d689a66bdb44518f54000112e0cce0158a4e,
  0x2d489144bd346999d52000010a0cca0150848,
  0x628320191040064c5a249db4451ae4491754000012c8cce0950a4a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g124_6 : CertifiedGroup := ⟨[
  0x1e2248ca4c90a688124193c4653440323a8fa0212d47500212d6f1194d1a16f9847200501020cea215095c,
  0x16a7c82202100b5084f9a16d19d5000401020ce22010958,
  0x8292a0c8fa01c282c4200921e9eb09538504864b99f45d31720231426820e0c48144,
  0x2487a7ac254e14127d174b90650023140482080c48044,
  0x1058095385051665d2e4c58652023142682020c48244,
  0x1d401d49dbe619384f5045002610020c660008250,
  0x22108ea07900191e6f990485809d3e61106424a54e00400020e66001035a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g124_7 : CertifiedGroup := ⟨[
  0xc882004220d3b7cc0644121479262c00400000c64001035a,
  0x108ea0b50075084b5be68580f986411092e00400020c66001035a,
  0xf91e48504c80089f33c90b5ac0021106f9a7305365002604020c64005035a,
  0x7c8120884a09900113e679216b580f99e485102e1415202410020c64201835e,
  0x3d43d0105254d99445d8840927a87a00921e9eb095385049445d844193e72027140002402d5815c,
  0x249ea1e802487a7ac254e141251176110650023140002002d5805c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g124_8 : CertifiedGroup := ⟨[
  0x20a4a9b32097201c282c4200921e9eb09538504864b9844c5974853e56026142682260858156,
  0x429f3028f26c8264611e401a3a81e4002479be6858a63d2d6bd3454024050e072e104870e,
  0x105254b9014213e47d36520240406020a104850a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part124 : PLift (P 0x27752fbfee7d5af7e 14) :=
  ⟨verify_root (certifiedGroups_sound [g124_0, g124_1, g124_2, g124_3, g124_4, g124_5, g124_6, g124_7, g124_8]) 0x27752fbfee7d5af7e
    14
    0x71006f0a32e806d006b006913b019c0194018c0184017c82db30174044bb28d7b68c05b0059005711b7cc2216405500531eb6287a1a4051004f004d0bb7acc1012c0124011c011442df308c0430c1744041003f003d003b13b289a37ad2100e400dc00d400cc62df310c2900c400bc00b400ac00a40a47b5adeb1454b009c00947ac7a008c008434dea007c0074006c00642cccb5e9a3005c0a40150591ed6b5040130011000f000d000b1210024144bb28da3001c0a4005059000c00047ac7a505727c961
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root67 : P (rootMask 67) 14 := by
  change P 0x37752fbfff7ffefff 14
  exact (P_step' 0x37752fbfff7ffefff 32 13 part115.down (P_step' 0x37752fbfef7ffefff 28 13 part116.down (P_step' 0x37752fbfee7ffefff
    21 13 part117.down (P_step' 0x37752fbfee7dfefff 19 13 part118.down (P_step' 0x37752fbfee7d7efff 17 13 part119.down (P_step'
    0x37752fbfee7d5efff 14 13 part120.down (P_step' 0x37752fbfee7d5afff 7 13 part121.down (P_step' 0x37752fbfee7d5af7f 0 13
    part122.down (P_step' 0x37752fbfee7d5af7e 64 13 part123.down part124.down)))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g125_0 : CertifiedGroup := ⟨[
  0x542d00150b435a36712d4e000000200854242aa3,
  0x2949d0540321680540064a59068d9d60064412968d1e2c000000028864210ae3,
  0x542d002d1e4a5a36a000000020840200aa3,
  0x1d1040104a58549d9c4c0000000288142108e1,
  0x2948d00a85a002a168eb46cd25ac0075a9615272e000000228864210ae3,
  0x542d00150b44da36a12d4e000000210840284aa3,
  0xa52741500c85a015001929641a36358019104a5a3478924e000000238840252ae3,
  0x2d00a50b4b5a36c0000002288002108e1,
  0x544d074072268064006479926a59068d36500000400308400f60e3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g125_1 : CertifiedGroup := ⟨[
  0x5a000a5ec4a2ac2643501a8aa006a0e8ab5ed1308d0b40126478986e004000804c41222aab,
  0x1541d2f645224c0000008044002228a9,
  0xb43581a8aa448003507455a26bda06e004000804d40202aab,
  0x26df20e80079a660d204bdb6520040408049400e20ab,
  0x368f34a81346d006d1e631256bda64a510520040008269690d7001,
  0x4a81e481264bda9441185000000082694d0120a2,
  0xda269025293200f24c94b18800e8eb06d006d1e699a9441a34958e72000000a2696d0b70a2], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g125_2 : CertifiedGroup := ⟨[
  0x451347525401144d1d431256bd8750000000a0286c0f7080,
  0x692d40094692d6bd84685a2492a02d0e40104bd86449256a5b670002140a22904054a49,
  0xb48d0e4e12d4e000100a00900004a09,
  0xa52f49501c88a0bd3d4a52d4f1b870003140a22804074200,
  0x1689b2a82a4480b41500150b4f9a361f20a8aa02d05400542d3e68d936f1b870005140004d24280aab,
  0x25154052f68981c85a4c8ea03915401541d2f6351d689ad70000000a06c20246aab,
  0x1323a81d455005507475af689ad4e000000a04c20200aab], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g125_3 : CertifiedGroup := ⟨[
  0xd900f53c6f98642d0016b5ec0e40064bd9249da04d9984892974007140a2e501244863,
  0xf13d4e100f53c60124953665518489a76150754007140a2ad012540a8,
  0x2080528825ed3b1a9ea014a1691b01d1040104a58549d8e495b644d1d74003140a2a8202d68e1,
  0xa5034bda2600644100c85a4493b52c0642d2249d152392570000000a2ec002168e9,
  0x529124e8001929689276bd8d4e00000082c4002128e9,
  0x22402d4892f699a9602f69d224549d50000000a2cc202108e9], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g125_4 : CertifiedGroup := ⟨[
  0xb5224005281a5ad135ec044805ad1a4cd4b02d27489152393872000100a2cd002168e9,
  0xa5274013401369d95609a2093a525f3002261929698a54bd365400504082e5402b42cb,
  0x7c8aa0e9e2004a2a80a44c00a51e4f9896f1bd6b543540870002264452a128b,
  0x2123692a3c8184b50d401e4612d7098348126720c40002065490c320a,
  0xf34cc1a408014251145503084a4c81541d00350745598689a06b543720c400020454d2e228b], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g125_5 : CertifiedGroup := ⟨[
  0x4d426013e601e509a626d115004400000444d2a028b,
  0x3507455a2681284b5435208400023454024228b], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part125 : PLift (P 0xd7550a3edfd2f7aeb 13) :=
  ⟨verify_root (certifiedGroups_sound [g125_0, g125_1, g125_2, g125_3, g125_4, g125_5]) 0xd7550a3edfd2f7aeb 13
    0x11c0114010c50c0411496cc03f1c100f400ec00e400dc00d43adb330c0331f100c402402f04900b400ac6ccc23440290725a889009c0094008c30d333c61b0084007c00742441b006c0c5b28440190017001500130d36cd6a86d410044003c00347ac00b08978a1b7c8e10024001c0014000c4ac730004505b37ca1a3e603
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g126_0 : CertifiedGroup := ⟨[
  0xa86a0ec92608124c10543d00350543d80350543dad4d9c06e5a35201a64160084004a4a3,
  0xa801a82a1ed1b01d0a43501a801686b2ac2a48c024290f48d1e2f5ad5000224020184024aea7,
  0x2d00499e48dbd4e002040001840040e26,
  0x246152e41221680b401260123635ba7000060040180024aea5,
  0x2484a1680542d002d12679236b98055246050541cba4f543520c2600401840248ea7,
  0x323891a8497200528491b003a00322ed1a84d2b01d1549d242758e7004000040b830a4c4e5], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g126_1 : CertifiedGroup := ⟨[
  0x274910013b1ec1301507429235089d4e0400000098202484e5,
  0xf45d854611d48d4250040000000831a0e0a1,
  0x1c800958545d2e6c19852000041703001a4c025,
  0x4ad831c8aa3081c48d009195402e6090e4712c6c1b174000043703815246225,
  0x14a0a92201d0a400b455854919a4b5809d0f4a58242d062e000000229804218ce5,
  0x10401043d29615276c0000000288002188e1,
  0x1d1247100190f6410015074692d675a36e0000002088342580e1,
  0x1d0a400b4a585491ad4f51c50002040221810240ca5], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g126_2 : CertifiedGroup := ⟨[
  0x8d256051a4b10095276411d40e25a823401549da56d981501b97001074230b834210402,
  0xe9b14712c4e010402108814210002,
  0x14a4698b1696a02900c58549184a84a1680542d002d25679236b99a4b1b872000142723854200e27,
  0xb9234c58b4712c50000002520854200a23,
  0xb49d1c40054912d46985a805400549da56d9b9639895200234020b034044a67,
  0x64753840054911d4e1bd62d275000230000b030044865,
  0x384f58141501680169eb1ec0242900090a4f58f679a3669405201234202186400ce26], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g126_3 : CertifiedGroup := ⟨[
  0x91a47980091a479b84f5a34e00230200184401c026,
  0x314410041316e13d615274e00230200800401ca26,
  0x924a9cb20802492a72c1249500490f4f58b6699e6e00230200204405c866,
  0x1249505401243d3d6190b6c00230000200004c866,
  0x644100413161527649254e00000200a84005ca62,
  0xd9054392340824e81040064958b49d8e4e1a97000234002b80401cc64,
  0x640104d98e4e5c04792352012242300840054e44,
  0x2492b0a8ba0750545d000322eceb1c92b015074291d434c06e01000240206084e4e3,
  0x490f4b901c8064490f4b9b16c00000240004004c4e3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g126_4 : CertifiedGroup := ⟨[
  0xc50740074c59c4b192500000025000550424a3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part126 : PLift (P 0xde74373b875a5eee7 13) :=
  ⟨verify_root (certifiedGroups_sound [g126_0, g126_1, g126_2, g126_3, g126_4]) 0xde74373b875a5eee7 13
    0x3d003b00390c3209cb468037003500330031002f11b00b448402b05158d7300a45a4bb009c009480ca9008c00841cdd1007c00741cc2a0e401b0019001700150eb7ae031a5f286c0130011000f000d000b16360d8b72df90024001c0014000c80e1b0004844c334941
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g127_0 : CertifiedGroup := ⟨[
  0x2a000643d2e68d426c59b500400024188082082e1,
  0x6d23509854592e40244592e603a36800c8b336a1246c0745527490934c58e720400024198086ac6e5,
  0x212368001d2465527601666d4224db1500400020190086c84e5,
  0xc5934594261520520400020109006ae2a1,
  0x18b0a89a2a90201232698a2a8048caa26815402e6151b645286b1b0740000437119082e6225,
  0x4852005a26c2a48d6a01d0a44d0005a26cab0a9230090a48d2e478ac4e9a852010400711840684ea7], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g127_1 : CertifiedGroup := ⟨[
  0x553a6912c4c500a12c4e981018035284b53a655a46f585520124023198002d6423,
  0x244e9824b1314000a923509d3015244b50015244b5287018d6f58b520124023190000c6a67,
  0x169d2049626280168125a9d30490b4a1002d024b5287019e6f5a3520124023108400d6e44,
  0xb400b4b5854918e4593150010402209800416c64,
  0x20800a9231693b0792344902483201500152469d8d62d80091e68d2d428c06e010002609840052e66], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g127_2 : CertifiedGroup := ⟨[
  0x820150b49127600242900a85a129235ac0b48d1e418c06e010002609840010e66,
  0x150b400b4499e48dba4f52e500024004018404c8e26,
  0x4d96641854e0000000000006de2e2,
  0x54a1114b580150f608a26802289b0a8b35096b001667990418a3700000002108406fe2e3,
  0x3d1649d104e00000000880045c060,
  0x190f4591040134151660b20a806400645993635803d166191e241c06e0100024100404fe0e3,
  0x2e6c5054c0000024000400c6022,
  0x7ac5a12942005036800599b6a18b425c07201240041000847ce47], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g127_3 : CertifiedGroup := ⟨[
  0xb42524409a2a8004d9661524701a852010400411008684ea7,
  0x74f502c8004d9670190615245201240241100049e0a7,
  0x1eb1a800f5a469d4061515520124020190082d6023,
  0x7ac6a001366d8650195500124020100082c6244,
  0x3d6150d455001237ac7a01231a8048c0091bd63595701a7720124024190086ce264,
  0x3d63d40415275001200040900844c020,
  0x3d1644100151660005993635805986478907019b520100024100484fe4e3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part127 : PLift (P 0xdf6437399486feee7 13) :=
  ⟨verify_root (certifiedGroups_sound [g127_0, g127_1, g127_2, g127_3]) 0xdf6437399486feee7 13
    0xcc00c400bc00b40045b00ac0e4029051009c2240250f178c02300211cb6c91a007c0074006c4e6030064005c00541e9eb004c2654b004400400f0a900340e400b08978e1b7cc009000700050003000109158d8372df9
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g128_0 : CertifiedGroup := ⟨[
  0x101b848901018d4040625384f9bc6092754015112908521042a05,
  0x3a68c6a74800e86b50800e97b075001d1d6bdb87019a6612252015512810525002aa6,
  0x316d1bc4e13e50005112000020000aa6,
  0xd10743500b1344e9bc4f9a852015412910105002a80,
  0x1c3749e308124400d6910001d6e1a469dc066122740115021195250422c7,
  0x1ad3a449e240809400d41d28681984e53650dc05609525005a50d0022c3,
  0x68c4a509d30a11a413a002762525701b96d9c35609165211a00c002ae3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g128_1 : CertifiedGroup := ⟨[
  0x3a1a80035aa69d406c11b4892056090413158508002ae3,
  0x31435206d100a84a74801ac2a000d6154069da0689c35409861201a504002ae3,
  0x143129ca0a10d41d00c50d481804e5bf7201860201a5040022c3,
  0x274a9396c5254c13f5400861305a000000ae3,
  0x39434f9a54752c50085011142420005804,
  0xd4093c40366d1394753e70005250102520006804,
  0x6d2c40256393040ea4a962075254b12a4d18c4e5bf7200d251142528007804,
  0xea4a9b200204f18c4a9a270085340042528003004,
  0x5486210d00393069538701a252098351842500005804], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g128_2 : CertifiedGroup := ⟨[
  0x50d0254825445004f9364e5935200524005a5000a3003,
  0xf9394d90349124881144d2049100693e635004d9396a1ad7200534021b5250a2003,
  0x4e922003c69da4489387000130000b5250a0003,
  0x3c6e12240394f9914a12d50da452085300259505021001,
  0x14354d026082840120400c4450e495be4d9b97200524105a500027021,
  0x10200621c92a58d8362806cd124082048904a82c4950c4a9b06c5ba7200065315a500027021,
  0x34401114b13a50000412118000027021,
  0x254f93661f2002a681224c1bc6e9915401565115a500025020], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g128_3 : CertifiedGroup := ⟨[
  0x6898a268ea5aa1a000b4b54370198404061d001d346c53a4b5436f113481a27609d6132585250808a4,
  0xc51d4f9b44e50750d2d5409c612210125080880,
  0x2d136150e50d004d8c400b44d85439434f9ac70084011340400085aa6,
  0x9b04d001d136d1ad50da24e080011240400080aa6,
  0x3193639304893852084101040500085aa6,
  0x3a4e98a268ea7e8062c12748007580759849dc06e1a2720187021085250a0286,
  0x3144d2c4fd3947507500187021000250a0280], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g128_4 : CertifiedGroup := ⟨[
  0x12a228d2709f20611a4b524401a4953e6d939701c3415095609474130b5050212a0,
  0x958946911403a189224e98a268ea72c05491134c50015256251a4453a62d3850d3e7608c70300b0240a1aa5,
  0x2d244b53844d00a9220153641d396b51144d1d501c35609074220b0240a1aa5,
  0x168018cc262d82748009d9d5018240184691d5018542d2d50db8740985032081250a1aa4,
  0x9d9d5018b50d05520984020080250a1aa0,
  0xc5a06031675074b5366fd0c540980432021250a1284], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g128_5 : CertifiedGroup := ⟨[
  0x1369100d9894693e6452d4e9435608c6403015050a0287], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part128 : PLift (P 0x9f753b5b52d0e7ae7 13) :=
  ⟨verify_root (certifiedGroups_sound [g128_0, g128_1, g128_2, g128_3, g128_4, g128_5]) 0x9f753b5b52d0e7ae7 13
    0x12c0124011c011448d13010c7c404116100fc0247300f400ec48c626095100e400dc00d470c8a74d2278403300311231a402f002d002b1fb00a48043a26cd9009c0094008c86c0210d90ee025e401f001d001b0019219005c7058b26d3a0c4015001300111b330c00f1e100347c400b17924400900070005000316b48c00103186de9
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g129_0 : CertifiedGroup := ⟨[
  0x812440d0091a0412a0c962012a0c8ba58d7318cb3002c6190f4b99230000000503129ccb0cc,
  0x5cc00619d695834e000000503129c80088,
  0x13431001732ccda40c184952e45c8350000000402129ccb0c8,
  0x12a2e972012340804ac0091a06b98e659b052000041403129cce064,
  0x62902549ca84804a98b003a66980813160d0f4e5426a9ae72040602452d0480aa49,
  0xa11a48d3a5090350040602012d04002008,
  0x54b900b9a3495314e54272040602452800008ae1], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g129_1 : CertifiedGroup := ⟨[
  0x74cd35c82e40d0f402545d2e619316e542661265404060241650d80a2c9,
  0x174619d69504a8ea095003d2e6811b659b46e000010402929c8f001,
  0x12a3a825400f4b9a046d966c000000402129c8b001,
  0x10200256b98e6593050000041402129c8e004,
  0x348074d0250c5a00256e99141420480095ba631116a9a67200040005710dc2d824,
  0x12a091174312a645165000000005300cc2d024,
  0xe9a543111689265200060001650dc29000,
  0xd198481364e92654000650014105025804], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g129_2 : CertifiedGroup := ⟨[
  0x1d1a6759149504a8723a88a0b9006d2e6950e4c596615237200000245282ccad4a1,
  0xf45d1d4c5964a90a50000002450024cad400,
  0x4d1b4950e445235200000241380c0a4025,
  0x2e45d006d2e659316990c40ba3a8005d18675b1615234393660d395600065344482dca50a9,
  0xe9ae6c5a64d90e5400044340402dca4020,
  0xb9b1659264d905c801e97362c2e400f4b9b16d1366991640d39509a058040653454d004af8a9,
  0x3098b74d7131ee941d62688981c34b007a0316392e45ca36990256000402415d25cae025], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g129_3 : CertifiedGroup := ⟨[
  0x18b269d30690040005d986c59d68da654000402014d25cae021,
  0x61316391d48d00613165d1d40284b98f41724080f400f4b9a06c5966a9a670000002454925caf0a0,
  0x2289a2c8003d1765931675a64e000002014125cab080,
  0x2e6593163100b98f4000b9a06c5966a93472000013650125caf000,
  0xd1a441d13416a68800a9b061d246613160d20560000536551050a70ac], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part129 : PLift (P 0x4065375fd2dcefeed 13) :=
  ⟨verify_root (certifiedGroups_sound [g129_0, g129_1, g129_2, g129_3]) 0x4065375fd2dcefeed 13
    0x3500330031002f18306a13149cb00b400ac60c5900a436402700252134a40230021001f21372d8258401d001b0019001711360d73124015001300111b3849cb4c98a0c400f000d000b000913330d8324400700050003000115360dcb62939
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g130_0 : CertifiedGroup := ⟨[
  0x2900d189491ae403461d0a4009401242534679ae6f5ba720024104018404e8ea7,
  0x3d2e40500490943d1e4b9b4700000104018400686a7,
  0x2e4599168d39520006104008404e80a3,
  0x1045d2e400628824ecba5cda30d1094790f4b9004100c5104d1a763d2e6f1bd7400361240a844818ae3,
  0xb9b168d2544139520006124028400180e3,
  0x413469d964b900b99148d0188b25c800191664d3164123509b9639257604161240a8404bdae3,
  0x1a4453a603144d3a4f18a491855000140200b8240b0423], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g130_1 : CertifiedGroup := ⟨[
  0x3c491054b90019256006495974b98b4c59650001002403020c90a66,
  0xe93c629114792e4e001400402044c30420,
  0xb93c615164c505c98a0b91e4453a60ba2c8ea001e4b93a669916958b70001402402064cb0c65,
  0xe93c6150b4452e4e001400400004c20826,
  0xa4912e4000c50a4e9a46b9bc602449d904c51d300014024090648106c7,
  0x18a14882041004131691276d1964b91752000012409864c10666,
  0xb91e60164191347531641a54d13954000612402064cb44c3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g130_2 : CertifiedGroup := ⟨[
  0x349d2848074cda001b63d39709814792e603a4f18a445133404360040104c4e8687,
  0x91276016419255099d4e5906c50c5404170200b0284314c5,
  0x4ad8b84c00950095c266981479ae7404310240304c061687,
  0xb9064c5905098c495395404120240a0404792c3,
  0xc98b20a1300104794265d0f4b9bd7404320240a0448182c3,
  0x18b4a8ea8480940114252567984a8824e9890191047925508964b9177204000240b064c306c7,
  0x3169da46592e700000024090404306c7], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g130_3 : CertifiedGroup := ⟨[
  0x62d3b48c104794225d2e52041002409064810646], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part130 : PLift (P 0xc771345b86ccfdee7 13) :=
  ⟨verify_root (certifiedGroups_sound [g130_0, g130_1, g130_2, g130_3]) 0xc771345b86ccfdee7 13
    0x2b002900271cb18c025091008c3640211d1007c26401d141006c0064005c0054004c00440251b003c4e400d0391cdc386c00b0d90024001c86c910014000c000478e1b505f3
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g131_0 : CertifiedGroup := ⟨[
  0x366bd424e50169127896a868010d80b5367093960d2f69996720c1241a45408400cad,
  0x740166293c70d2d500c1240200008400ca5,
  0x5a82640024998a4b5436f1a0520c504024550800048d,
  0x3c481094991e402248126601e48da6400d48920499bc6093d63dad54007040205d4546a225,
  0xf99a40266890099a24813c6f58952007040005d45060224,
  0x167019e425204993c54011400404d4046a221,
  0x1d1162939401a1a8521e802425000d0d63d3d6893c681af5200720080050542a6ae], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g131_1 : CertifiedGroup := ⟨[
  0x1d0d689001d0d689204f1bd5000700000050502268e,
  0x94893c4f501a8521e809400d63d3d6893c701a05401360040050542a68e,
  0x291e4013c4813d40521e8f20291e400d4898f4f5bc6812f501ad54013610e00d4542a601,
  0x793c4f501e8f207900898f4f5bc701a05201360040054542a601,
  0x527ac0234800a87b4685204507400144509479af669364e5c07401365080084442a6a3,
  0x394d91a425344790152003650000844008222,
  0xb2028f2000543d9268d406e53654010650c0084046a0a3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g131_2 : CertifiedGroup := ⟨[
  0x1d368c9210100c14063d1e4a98a50998520d1411e404410484a0,
  0x6dc26b906c912868006daa5099e4b9b4720c10516404490604a0,
  0x2ccda00b30592d50daf6002ccdb06100612d6d98f4792f70939720c1241a404494684a0,
  0x1646d8f4a9424e51e500c1240040449468400,
  0x248c272818403c4f5a26b54360426592a46caf5010f520d3651a40409448400,
  0x7ad6a86c3c40184d9396b5436bd406792654093651a44049060000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g131_3 : CertifiedGroup := ⟨[
  0x124991e4c13d401e4998079266b53663d395018346142560d264160404106a4ab], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part131 : PLift (P 0xd7651e45d4d4eaeaf 13) :=
  ⟨verify_root (certifiedGroups_sound [g131_0, g131_1, g131_2, g131_3]) 0xd7651e45d4d4eaeaf 13
    0x290027002500230021203007c74401d1e902c1b40c01b0019001716b86df10054004c86d32044011000f000d2035aa1b48400b0009000720386c590014000c000440e0322899
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g132_0 : CertifiedGroup := ⟨[
  0x26e032c912039404250001370186459a2699a05401040240cd404ee261,
  0x165010002e6e9854c5a3720104024088404ce260,
  0x10186459294202002770186459296f98e5401440242cc404e4261,
  0x6a269026c80248f34081e49500491e6812f6d9c06990644139560146538469400f70c0,
  0x406450c4a9204991e54014411844140065040,
  0xb9b1699a040722692a01a34a972002e68134699316a5b6740000534669400e70a2,
  0x725c98201734c800b9a64a9b06c5a0520000134641000e70a2], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g132_1 : CertifiedGroup := ⟨[
  0x3447929495364052e54001050422040065022,
  0x327cc724a803c8724ac00191e639256f9c0641364e542560552434260400be06a,
  0x7a007a3ce034c84040f21880f400f4b9b16d1a66d9b950010253c6404008f022,
  0x1370181c800b9b46c5804dc04bca96e010013c6000008f022,
  0x30501134992a4313c50011051c44000085022,
  0x78c00c1bc7018c4792652011251c6c44000d000,
  0x2030c81e402e4c5b4619105098c4e53654050252c280400b5262,
  0x3640234d9a54054060d424e5105605525384ad0001202a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part132 : PLift (P 0x55653c6ed404ffaeb 13) :=
  ⟨verify_root (certifiedGroups_sound [g132_0, g132_1]) 0x55653c6ed404ffaeb 13
    0x74006c0064005c0054004c84c8306d030044464b3003c0034002c84c1b74400900072130040050003000118378c59 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g133_0 : CertifiedGroup := ⟨[
  0x954049900c93a409121e82545d0649900192545d27689316b9a96d9435609244342ed4480a261,
  0x69255012f4e536479040952608204d900bd366951e5018644139709a6560d26538469440122c0,
  0x952e499294c5b44d900c5a34a52e41325c9020813140204992a6b9b06f5c2740c2053466d440020a2,
  0x4a8ba4c804a8ba3c93380c2350101411a8081e402e4c5a04d1a663db670010053c4694080a0a2,
  0x46a0207900b931681346998f4e010012c0494080a022], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g133_1 : CertifiedGroup := ⟨[
  0x5d25605005d25602545d2e6c5b46e53650012252c2210080a0a2,
  0x1321e9ea8082645d005d266bd406d94372092051c4600080a0a2,
  0x8082f4d1394d94363d174792654092251c6e540808000,
  0x10190435020a0210100b93141934641a763d296f54356092412c2884001aae3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part133 : PLift (P 0xd7653c6ed4581aaeb 13) :=
  ⟨verify_root (certifiedGroups_sound [g133_0, g133_1]) 0xd7653c6ed4581aaeb 13
    0x44003c0034002c0024001c72e1320c0051d106c0030010004164c3 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g134_0 : CertifiedGroup := ⟨[
  0x4d384f10248d2d40ea469c21c800793c6450e48d386092d701a6560175422069650a6244,
  0x4698a013a7cc1d401d49dbe70186459176e10e5401454240cc61c84260,
  0x244f9b84c504c91262800c5be6e1bd6b53c52007102605d41086200,
  0x384013439386f19641ea308ba70801a9031e838400e44da04f196689a670007100005d61c8e200,
  0x6a40c7a0e10039136813c659a24e007100000521c8e200,
  0x13a7cdc2788234990089276f18f4f5865000710000dd01c0c040], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g134_1 : CertifiedGroup := ⟨[
  0xc2409125a81848122403a635003d176591d4f9236b5b172014402608d21c8e200,
  0x1d401d491be6092d501174e10e54014540607c60804224], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part134 : PLift (P 0x9754362fd65cae265 13) :=
  ⟨verify_root (certifiedGroups_sound [g134_0, g134_1]) 0x9754362fd65cae265 13 0x3c0034002c0024001c5ae03001474413000c4a54b00040061a
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g135_0 : CertifiedGroup := ⟨[
  0x3090272c1218803090272c12001a4e13d6092d70daf72083341a42105025044,
  0x12a349c2069384f5024b54370083140242105021004,
  0x17a80d6a86c1234800c53a6d1ad40ea0750081316d1aa7098d62918560d1513a40965012444,
  0x1028696a10d34402350d2d6e1b14e9824291356090513a409400b7444,
  0x5e9b30c8823086200366bd8c402f4d98c49505a800d9af6319a6619d72000041a429650b7440,
  0x950c4a9104611d50000040242121093440], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g135_1 : CertifiedGroup := ⟨[
  0x810d40c2348ea0610079a06bdc06292d52010012a009650a6440,
  0x798c40184691e6392350d2d6090a540800132428450a5404,
  0x46a036c9ca268ea0203268ea04523501008d40645134f1b86292d74013752a028240b6400,
  0xbd4064113495364753952010652a020240b4400], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part135 : PLift (P 0xd7753a469650b76c4 13) :=
  ⟨verify_root (certifiedGroups_sound [g135_0, g135_1]) 0xd7753a469650b76c4 13
    0x4c004486c00f000d000b000920384dcb001c7840051e9000c000480cf212533 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g136_0 : CertifiedGroup := ⟨[
  0x689320694a8696a014a5a9a34081a091204003481244d1a94b5436f18a4f5b1580c7053265d050804ac,
  0xf98540500c5a340d184a58528c204507403161d0348122615ad74004002626d450a02aa,
  0x691e49900c5264a5a04b583520040026261450a008a,
  0x314913c40d0308d24481846900611a495a2699ae63134560030134074450a168e,
  0xf90a4150e44d2440054f9a34293141f21480a40314293e691b46f5a972006012025c400a46ae,
  0x5201d01489246d1bd50002010005c400046ae], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g136_1 : CertifiedGroup := ⟨[
  0xf98540500c5a340d184a58e52004012024c4502422a,
  0xc5244f10340c2349120611a401846925689a66b98e540010024074450a468e,
  0x68d321882e41724c98b01720b9264c5b46f59860d0a560020136640410a54aa,
  0x10d2f48926402f4a54369105296a5e81a40294b5af6994262983700c0001a6dc0401046c,
  0x5a82d4992f60d434e0c0000a0c804010068,
  0xd900d91049daf6e543500c0240a29800010464,
  0x234c1426298344139520c4241a49c00010428], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g136_2 : CertifiedGroup := ⟨[
  0x1124893b01124893b1e9eb00d2240034892d69993459294bd4374082001a6d4004984ec,
  0x3e44127675006912001a4496b4cc03489000d224b5a66813c6f58f5200704020d52149844c,
  0x104f9134752450004040209121090408,
  0xa44d16481264e510520022000041214984c8,
  0x2d4d9c24e50e46905500c2341202004014420,
  0x254412770d0543939500c0200a0a504015020,
  0x391a4c139400c4393069d1040276c1009d80891a4b5af50dbd6e1a4720c2301a4b504015420,
  0x39434b5a24913850080101a41d00005420], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g136_3 : CertifiedGroup := ⟨[
  0x39434b5914910039434d9a540721496a08d0e402343936695c2645b9720c0341a4bc00035420,
  0x274a90c44d24421a10d2440426a90c4e5906611d740c334024b521091400,
  0x34292d4e50e401a1487a5a810400649510639386a5987000234022200543c44c,
  0x394d90e45900a516439386292d6e00234022200443c400,
  0xc2729b21c81a40184a58e4e18a4b5835000634022200543c408,
  0x153e6b50a4a50e459385200410022400043446c,
  0xf99640064f9964950e4e19045d2954007340026001c1c46c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g136_4 : CertifiedGroup := ⟨[
  0x1849910401846980611a67926701834950e45d3956012202406065cbc46a,
  0x709eb1496a868084d2a188084c620d93940224f58f50dad6bda6700c2341a4740000d420,
  0x7a97a09500b5366bd8c4e5426e0c2341a4200000d400,
  0x434bd010d2d4bdb96792650082301a4544000d000,
  0x1e4d900151d4292470d8e4b539520c0340a03060005626,
  0x129ea309527080a4991850d0848622292a6c825402540d426312a661266e59e740c634004744102960e], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g136_5 : CertifiedGroup := ⟨[
  0x1e5018649903c805c98b68c1e402e4c5b46193e6d98c50014053c4406000506a,
  0x7900b9316d1a64a9034e014013c4406000002a,
  0x2640d1e4310e4d9405001405080406000542a,
  0xa900a93064540629034312652010053a44000035468,
  0x1348183429244b50069124e80269e35a82744100292d6053c6f9a44e1a97200534022b5208b060a,
  0x3c4913860d1049d295000534002b500810408,
  0xf9174952744103c9322281e401d441276f997495af72004002e0e1608b024a,
  0xf24c88a07900751049dbe65d257000400020e1608b024a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g136_6 : CertifiedGroup := ⟨[
  0x1d40d00759749527612a4e81d40d007597495276bdb472010012e0e12088424a,
  0x1f2149223a80a401d4293e691af501a95201401282546002460e,
  0x12b4493b00254413e69da94d1ae5200401146f42001444c,
  0x7510495a7613a44822401147522699a5602660d11428aa7000400006f46003064e,
  0x4e91208900451d489a66958099834450a2e00000000f46003064e,
  0x12b1293b0112008b3c9334ac114991e428aa7000400006f44003064e], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g136_7 : CertifiedGroup := ⟨[
  0x16a149f348d4a089004522699844932002d4293e691a96bdc072014013a6d40003444c,
  0x1220688202911409a009b4ed2307926418af70000002c0d0400b064e,
  0xa4450268026d3b48c1e499062e00000000d0400b064e,
  0x2660d0a44540500100020050400a060e,
  0x5a9f20890075224b5a6601d441276f8b6601d4913e6b50a2e00404020d46001064e,
  0x2522401a148f24cd6b0251e499062c00000020d44001064e,
  0x3e44127408200d22491276813c6e00504000d50081044c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g136_8 : CertifiedGroup := ⟨[
  0x410069124893b0750349101291200ea44c124cd6b0752240926418af6e000002e0d46001064e,
  0x224b59d40d244c00000020942001060a,
  0x89002910509a66003ad124893b00834c8f10291e49910508c07005000240d46001064e], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part136 : PLift (P 0xd7753e6fd65cbf6ee 14) :=
  ⟨verify_root (certifiedGroups_sound [g136_0, g136_1, g136_2, g136_3, g136_4, g136_5, g136_6, g136_7, g136_8]) 0xd7753e6fd65cbf6ee
    14
    0x1cc01c401bc68e1a52c7a2e806d006b00690bb5ed4a688067006500631a354c061005f005d005b17b80c059189015c5a4bb70c055005300511a372db118c04f004d2031ca1a0a404b00490047004512b20cbb72a112cc0430041003f003d003b0eb06cc380cba3440390037003500330031002f1333ccbb80e1b46402d002b0029002700251b1008c464c302e03068390084007c007452e1b006c0064005c0054004c7acc31eceb80c690044003c0034002c002478d6b86c00715170c005000321b1c9b100041a5d1
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root68 : P (rootMask 68) 14 := by
  change P 0xdf753fffdfdeffeef 14
  exact (P_step' 0xdf753fffdfdeffeef 43 13 part125.down (P_step' 0xdf753f7fdfdeffeef 31 13 part126.down (P_step' 0xdf753f7fd7deffeef
    28 13 part127.down (P_step' 0xdf753f7fd6deffeef 21 13 part128.down (P_step' 0xdf753f7fd6dcffeef 63 13 part129.down (P_step'
    0xd7753f7fd6dcffeef 44 13 part130.down (P_step' 0xd7753e7fd6dcffeef 40 13 part131.down (P_step' 0xd7753e6fd6dcffeef 27 13
    part132.down (P_step' 0xd7753e6fd65cffeef 18 13 part133.down (P_step' 0xd7753e6fd65cbfeef 11 13 part134.down (P_step'
    0xd7753e6fd65cbf6ef 0 13 part135.down part136.down)))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g137_0 : CertifiedGroup := ⟨[
  0x25002d136552b501a84e050400490000684a82,
  0x3d1649d01e8b203d16441426c5a94e04040203800045ca02,
  0x1098e44d00351069d29406a2483a007226c10400d441926a5a76adc0700504020b80006dea82,
  0x2131c80b425002d0d655286ad406e0504020b000020ea82,
  0x7262c9a7483a4492e4001e9732cd3a62c13455284e91122d9b500404026180086eea80,
  0xd4412746d29405a1a8aa508050a130e800412969d8d44d9b6adbe5204c0002b80886fa882], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g137_1 : CertifiedGroup := ⟨[
  0x5a2a9d22680b4a5002d296e93d6f13e635245204f40002118068ec80,
  0x2449d00910b49dbf63d2e4e04900040900809cc00,
  0x2487a5c8fa0b91f4290e4e93f6e00a4004000880dc480,
  0xb4b9ba43924409a1c92200821e97302d15401043d2e6f5a469dbc7000b4004090882dcc80,
  0x1341d3a66d07a83a4880168ab041002d156f5a469dbc6e04b4000090086d8c80,
  0x104492e4f502093a2c92200244f58f441276b9bc700434004090884dec00,
  0x2449d00910b49dbf63d2e4e049000409008098c00], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g137_2 : CertifiedGroup := ⟨[
  0xb9ba69102a93a00824e87a5cd227ade30490f4b91f401f61d3a4fdc23004b4004090882d8c80,
  0x208927a800913d63d1049dbc6e0434000090884d8c00,
  0x2924400b491bf6a13a4e049400011008404e02,
  0x6693a16922008266d3a00104cda76913d6f180491f4f580491f4f5904cdc22e04b008019088450e02,
  0x4880b4911f4cd3f6c049008001088000e02,
  0x3c40125099f4f59043d3350043408009088458c02,
  0x249d2509ea0412743d01494202900292863d96691bc6052c5204340013908847ce02], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g137_3 : CertifiedGroup := ⟨[
  0x5a2a89a6a8084c002d13655b04d5c066d325205c0a5280108680b82,
  0x18280805a9f374a23101304c90609aa0b500b53e711ba61d8a6e1144a5300100600780,
  0x1826a82d402d4f9c46e9954c114425300100600100,
  0xb44d3e400b44d802d136f944701954e1144a4000100280b82,
  0x2c4c1b54e90742913501004a5300108480580,
  0xe9134810d41ba0dd1f4b10e4e9356cdc2521404ac11118048e080,
  0x5a1a8922a9420d5124dd0b40722683a000f4dd9662d276cdbb70140ca80180006cea80], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g137_4 : CertifiedGroup := ⟨[
  0x1aa249ba16813439003d164dd8b49db36e0400a80180006cca80,
  0xa13a40284d5b24dd8942d2c501004ac11800020ea80,
  0x3e83a6ac1f4d5007d074d5c26edb24352852040c2401108068ac80,
  0xf4290d4a13d400b44d96405a1a80d400b435956f5a86913c700430000b108068ee82,
  0x109802d0d6551f4ada84e04000009008068ea82,
  0xa10d44d2b4029600b435954a13d6913c700438000b1000286e82,
  0xad4261d0d47d284f53e520470200b1080282c82], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g137_5 : CertifiedGroup := ⟨[
  0x7a007226c834ea2203d1049d01a87a03d003913641a7711a04c1a45210408d03910809ee02,
  0x32400f4ddb24c1336411b5000408d03010809e002,
  0x41274cdb743d244f1325204508c019008098c02,
  0x7a2099260a030f9445010f407a649620dd35400f511a0501b06a181701144ad13010001a182,
  0xc9406d5334c1074e11442d120100010080,
  0x5a749aa668722a80b455334d50169922a80b4550041296f94469dc06352b7211442d1b8100216980,
  0x284f9b241d0d4ad405001402d0b0100016180], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g137_6 : CertifiedGroup := ⟨[
  0x669ba6a810400d441c468127501ab501144a808810001ab02,
  0x669ba1e9920350f4c105683743d304cdb2701a75011408d18810000a182,
  0x16a021298264801686b609aa02d0d4ad002d0d600b435ab4f9c46e995701144a518010020ab82,
  0x1ba0dd0f4c14062d324e01008518010020a980,
  0x14a569aa03d104c1325018569f288a020b13e41d003d3e60304d537701b26a181701144ad1b000001a182,
  0x6a0e801686b2a9430cd0b4dd0005a1acab509ab0dd0f4cd42440b06e0440a909800021aa82], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g137_7 : CertifiedGroup := ⟨[
  0x334033509b56ad374c0400a808800001aa02,
  0x66caa6a98202544400b42515511a04c1a7501bc541154ad128180210a82,
  0x164c93e4f11341fa5883b4c900e93c6ad3e6551366da85200dce4791008680000,
  0x16b528274a5007d2d6a1154adbb6353e5200cc026b80886ca000,
  0x91007d246fdb74cd2743d2c5200f48a139088448000,
  0xed3249d00c9ad4913c4f9935000d80e239008088000,
  0x24602d4f5bc4f980f13d6492b41fa7681f403c4f5ab6b5a84d5b27000fc2e2990880c0000,
  0x91274f13d4c53e4e00780a209088040000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g137_8 : CertifiedGroup := ⟨[
  0x24401f491bf63d274c9335000b42c019088448000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part137 : PLift (P 0x15fcef7b918a6fefb2 13) :=
  ⟨verify_root (certifiedGroups_sound [g137_0, g137_1, g137_2, g137_3, g137_4, g137_5, g137_6, g137_7, g137_8]) 0x15fcef7b918a6fefb2
    13
    0x1bc01b401ac2ac0690b11ac06717101946c4063089108061005f005d19380805b00590057143015420405314978deb24c051004f1e3368990134012c7ade2488510124011c011478e032c40430041003f003d2237ce035a403b00390037003510336c03305160df900c400bc00b400ac02d2378c0291d950889009c0094008c00841ec01f089589836ed710074006c00642c563005c0054004c004484400f0b158d8300345a62362400b00090007000500031710004224db7ce236c42b
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g138_0 : CertifiedGroup := ⟨[
  0x12a2e93a5298b24800951749d294c594449b47200041203a08ed68800,
  0x4a93a528274a500a50f4b5af6ed9d52000812a2a0a4568800,
  0x2f4ed944a1154ad2d50000c10a900a0348800,
  0x3446531409a2c8da3282b40134ad9b4652f6eda770000c12a880aa5c8800,
  0x144b580512d6bd3b6652b4e000c10a8008a1c0800,
  0x3b66d134552b50000c1088002c680800,
  0x144952e49d316e00000260a024568000,
  0x5c9d20551b4e90288aa009a2ccda4ec6a62ccb0016635274c59d3000040261a02e7ea000,
  0x2d6350002d6759365580b596475172e00000021a02ceea000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g138_1 : CertifiedGroup := ⟨[
  0x3e6953840284f18091284fdaa4ddba7200d59005300ec00800,
  0x4e98a329a20dd3349d0f4652a4fd925200d49a05a002448800,
  0x3841c2629f301c22e93a62c3845d27403845d274cdb76a9947000559a058086908800,
  0x65374cd274a90f4e00009a058002808800,
  0x1447d374cd2745d3f5000c49a048084900800,
  0xb22e8194f100653c6913d63da74dd335200359a00b00ad48800,
  0x5a9927cc2f4c93e402c402c4f9b46c5a76513d7000601eb68484520800,
  0x1f4b100592a6b13349d316e00001e348484500800,
  0x6693a013b002a69d336fdb27000c00c868484520800], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g138_2 : CertifiedGroup := ⟨[
  0xa9324ed3f63d144cd275200a80c96a484108800,
  0x2b4b5994a13c603f6ed054805696b5e9e332943002d6bd9d4e0b270009d04bd342a000800,
  0xad2d665284e93c6e001500b9302a000000,
  0x2840284f1af6a9325200990495340a000800,
  0xad2d635284f580e11d4913d61fa7686a003b4fd8d4b59d67db27000ad04bd34a0042000,
  0x15a7096a0ad2d435284e9bd4e002500b93020042000,
  0x3f6492a4c9285000a804951480040000,
  0x268b3369527e82d455354510268da2a82b40144552b6b5be6bda87000c028ad80887c8000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g138_3 : CertifiedGroup := ⟨[
  0x2d455007da74cd3f6e00c028288080688000,
  0x2a649274fd33500080288c8088540800,
  0x6acea1a83746d03683746d0b495ab69d33720000a8a8a02a5ca800,
  0xe1bd62d3c60124fd80910059246fd8f465aa6b1327200b1041e348a548800,
  0xca7eca20511940194f13d6492b4a5a27000b1001e348a140800,
  0xf58f4a9324f119520030240c140a548000,
  0xcd224c51340326cd0016264d9b0ad344bc94655b85200c11e9e0480780800,
  0x1626299a7ec344bc955000c01e9e0400200800,
  0x8900a9924b13f65533520081081e04883c0800], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g138_4 : CertifiedGroup := ⟨[
  0xa5124ad3a402b4c980a5314e9a44b5be6f5145200e42e2b9000348000,
  0x1227ad522a8004d2b66d87a8aa05500553d691aa6a1af6e002402af90086c8000,
  0x244f5aa4553a4c0024000e10082c0000,
  0xad00553d6912d6a12f4e002000a990086c8000,
  0x334d5ba455224912a5000043e259400248000,
  0x3d43d294c5004d164fda24c5274cda45200e02e2a9480688000,
  0x75274c50288fa3a81447d1d4c9356cdbd455245400743e0490a0780800,
  0xaa569d30fd3a41fa015a5ed3b28c274fd2e458a5689345400cc10eaa40ef20000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g138_5 : CertifiedGroup := ⟨[
  0xada549d37415a7c804ed5a002765daa4dda56c9af5400c0a4aea40ef20000,
  0x354553a4890348aa002965db44f9af4e1a45400d5348a1406f20000,
  0x1ba01a27cd3b7883740344f9a7651254e1af540055b482a40e320000,
  0x593c4004ecbb489c301d322922012b22806ac009d97695b26fdac72009524d0b40ed20000,
  0x489e300256fd914e9a25000950090b40e120000,
  0x913c659274b93452001510c0b00ad00000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part138 : PLift (P 0xfdfeffb4aefebb00 13) :=
  ⟨verify_root (certifiedGroups_sound [g138_0, g138_1, g138_2, g138_3, g138_4, g138_5]) 0xfdfeffb4aefebb00 13
    0x184017c01746ed53016c564059169015c7640551b1014c0144013c0134012c012468d1378c0470f932c6b0114010c01043ad3b4a403f003d003b13b66db900e400dc00d400cc32c6b64dd900c400bc00b46acab288d100ac00a4009c6ac9a2ac890094008c0084007c70d233acb90074006c0064005c7ad23005436401308958d710044003c00342e5a3002c0024001c52c0050d11ac0030b900045c5f36c443
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g139_0 : CertifiedGroup := ⟨[
  0x1a74a1236942688074c621c92a8480b43925400b4a1a046d3a625224fdc47614c41001250ec05b2a,
  0x329a310a120611a40da4084a8880111a060d34689bf6e9125614c41000058f548b2a,
  0xa2108924a8ba061174954440da4aa22001b511a063d126d1837010401000218bd4d128,
  0x2c8da0491845d25711054e100000002109c4c120,
  0xda069a20f9124034603466d3e711a57010401000218b145128,
  0x24902449a20591b4d12240124d180310e459be65d25711a75210441000a58bd4d020], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g139_1 : CertifiedGroup := ⟨[
  0x2d1262522711184e9255414041000248194db28,
  0x2d154691d40ea0e81d4010475a969d8e495802d0d6552d469282e04000023a024256a82,
  0xb4251249da94c040000228024050a02,
  0x2d602d6a5426e040000222000246880,
  0x4910509a9405a2a8d21a80b4551a401a5098740525649ab700400002ba024a5a882,
  0x3b41d00a5104ad3b7098d4211252040c022b800025a382,
  0x174392562d1d405a2a9d20a13a400d4a13a4558b6b59a7110554140c0221a024b4eaa0], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g139_2 : CertifiedGroup := ⟨[
  0xd4492b41d004d1663501a801a89b56d4a5ed3b0fd3a41d134a1112e0084028b80004eb082,
  0x124a1af4052b4c008400898000061002,
  0x694a0351541d002529631014adba6e0084028b000020b28a,
  0xd400d44dab66d294bd03500000028a00085cb08a,
  0xd4491b4ad2f41d00b5a943501a8823694a0350035146b5a841d2b6bdc272040402ab80087fa082,
  0x12401d431256ad984bd345000081288212184b102,
  0x3a80308eb56d2a0351b4810268da00c23ac624ad5b0750c4612545caf6e000000882129ccf022], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g139_3 : CertifiedGroup := ⟨[
  0x4087a03513401743125675966c000000002129ccb000,
  0x1b401246d2b695af4e000000882028cca022,
  0x268da0611d4392560c22a872009a2cc6a369030610e4752545c8b6e000000002129ece888,
  0x1746183475254c000000002129e80088,
  0x353461d15461204e0000100001012878a8,
  0x256752760d345000041020a020a4a088,
  0x1d6150e50182481a5e809405002d1d6150e661406a52772018000828025565b2a,
  0x2a308ea001d61518501a970018000820025500b2a,
  0x4918495274a58140d2f52008000a2a02546920a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g139_4 : CertifiedGroup := ⟨[
  0xa12d61d1546900750c495a7406a2480035286b59a61d156ad2f6613456008c10aba12524b38a,
  0x2d6812860d0d400d6b518400b4359646d2049d296154074018010a3812d442a2a,
  0x1246101409a3680d400d461ad6a1a0601849da54311d2c00000021a12d0e3002,
  0x2688a07500611d69da56a00000020a12d0a0002,
  0x923081b40184b5a8681854c00000021a10d064020,
  0x308eb4a81346d00611d631256bda74e000000a0a1290c7022], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g139_5 : CertifiedGroup := ⟨[
  0x94491546101406a0e8aa5080940518400d46187455286b5a07000000023210d2e328a,
  0x16b22800a19b481b460d135200001021a1280a7a28,
  0x16a349430e81347502c80069ad6a18d6fd8049254ad9b49d29300080002ba02c4ea082,
  0xb59d64dbf4e00800029a02c0e2000,
  0x1d4b5b440ea2c92a00176b51d459b4711a954100410222028dcf1a0,
  0xad01400d4a1074adad6211a4bd3454000c10ab202484b182], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g139_6 : CertifiedGroup := ⟨[
  0x691d61d2b64525414a5a82544500750c4452d669874ad80a5164b58145caf72000000ab202ccef0a2,
  0x4d1b44500451a4b5a861d2b500000002b200c0e3082,
  0x14a5a800451a4b5a861d2b60164b58145caf52000000ab202ccea0a2], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part139 : PLift (P 0x15cc12eba5affffbaa 13) :=
  ⟨verify_root (certifiedGroups_sound [g139_0, g139_1, g139_2, g139_3, g139_4, g139_5, g139_6]) 0x15cc12eba5affffbaa 13
    0x570055005320388c0510a1013c62404d004b01b0a80490047004500430041003f17b0ecab80d5b00f41e62300ec2840390037003512b76cb900cc00c400bc00b40ad3b88dfa6251300ac00a4009c80e2300942841a52a122040230021001f001d001b01b36d1340da23240190017001500130011000f15b80e230adf33e400d000b0009000700050834ed8b52c003141000422571
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g140_0 : CertifiedGroup := ⟨[
  0x2ec733a82a888194513a403845d1d6510a4a5884f53e7410e500020023b0eda0,
  0xe93c44d444222409e2003c511a063d3d63580f518511b8475172e103500000123d8b100,
  0x185118d4813a4c100400000123183100,
  0x61074e9006117475a94e1c44e109500020121c80080,
  0x184fd8d4813a511055010b500000121086120,
  0x17475164e14440ba3a8b2708194f100e117475944f5886d1a952103510020022d8f1a0,
  0x393f62d24475274e00a50000b020046880], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g140_1 : CertifiedGroup := ⟨[
  0x5d0f4f51047505c9fa05d005d386413d6752469d85c922002561d426fdba3004a50040b02085ec80,
  0x41274910f40125098f441174b9bd5004250040b02085ac00,
  0x24a131e8820e900494263d104b9ac6f5085204a40052900025a580,
  0x208bb3a93a589c2041274911d43d02e972001045d9d49db8491ac6f5855404250052b020a5eca0,
  0x91274024489276fd80913d6f1044922051004d1b709bf6e9876e04b4000094085d8480,
  0x2449d16412244822491144e9bf6c049400009408510400], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g140_2 : CertifiedGroup := ⟨[
  0x9284ca27a88201eb7882440036e137edd30ec2449d3c4410f4b9163004b4004090087d8480,
  0xf10049426513d6b90f42110520434004090085db500,
  0x384f5244752a4003a92b7ec9a00c21880309231a9037ec38475184913d2a9b07000b1010431291c7120,
  0x3086200c248c6a40dfb0e11d461244f4aa4e00b1000431290c3000,
  0x1c27a9a20310e44d38400c43913491386f1c4701031100030281c5120,
  0x4493a0892745d2e6f5244e00240040b420811480], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g140_3 : CertifiedGroup := ⟨[
  0x812e60204b98a5098f402e4313a48185c80f400f4b9a0691a7489bf7004a40040b52085b480,
  0x494263d3d4212e45d105204250040b02085b500,
  0x1682a409126080549a30691204100a93460d22481bc6f58f5200f011162509818828,
  0x1b4953f401b4953f4a9b47000e011162109000028,
  0x424e900e9426613d6a93040d205204f411048509010028,
  0xb90e4593f40204b98f41721c80f400f4b9a06fd96691a25000b100503529c8e000,
  0xe100b90e4e1bc691964e003100403028c8e000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g140_4 : CertifiedGroup := ⟨[
  0x2e8c33a93a00174619d69d224fd8c50048500408429c91080,
  0x309fb1a83a4081644d0c41721e80d400f4b9986fda0600f4fd984b917289277000b500408521c9b480,
  0x350744d3a6fd204e00840040010049b080,
  0x893a61d134e1244e000500409508490480,
  0xba30cea4a93a0172309d240c03097300174619d695a7489bf7004850040b529c90480,
  0x3d46100f5184b9a0600409731e838400f4b9a04f196691a77004310040b129c8b400,
  0xf5a04913c6e003100403109083000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g140_5 : CertifiedGroup := ⟨[
  0x5c9e34893a70cb200b22ecea002e4f196431244e1a76d1905404351040b028c9d4a0,
  0xe12e4f5bc40ba1e8b23a82e4f10f4038402e4e1bc6919669d907004350040b428cda400,
  0x109ba635134e04040000b4280c2400,
  0x1fa2c80091164fd976b9a75000b50040b028cc8000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part140 : PLift (P 0x14f51976b5abfdfda8 13) :=
  ⟨verify_root (certifiedGroups_sound [g140_0, g140_1, g140_2, g140_3, g140_4, g140_5]) 0x14f51976b5abfdfda8 13
    0x124011c011452c1b0a80430041003f08300f400ec784039003712300d44a55360c1b00cc00c460d3a0a85900bc00b400ac4ed732462300a4009c0094704c206953688a1008c0084007c66d130e93a2a401d001b0019001706b0690354da232401500130011000f000d0a9309830ad9b3e400b000900070005000314b68c1b44c0010f948969
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g141_0 : CertifiedGroup := ⟨[
  0x709ea0292201c2489eb0012495bf62d3369d80490f4f580490f4f5904cdc22e04a10800b00405ce02,
  0x12509814f51a4c04a000001004040e02,
  0x12509b34410843d3d5004a408019000058702,
  0x8266d3a7082449d0049426413363d3d615175204250800b00095ce22,
  0x412745d3841d2508d20291a401049d974e1a46f5814b1055404250013b00485ce22,
  0x3a45100592463d274898249d2509ea0e92848901e8b2003a4f5a8689a46f1817004b408019408579402], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g141_1 : CertifiedGroup := ⟨[
  0x3c4910a4a107a8520092289eb84c3c4012509944f5904cd8f7004b408019008578402,
  0x124e9284213d40824e87a0292840274410843d96691bc6b10154043400139008579702,
  0x1d27a800f5ba6253c6e04340000100c468600,
  0x164310059276253c6e04140000a000479200,
  0x14862229227083d4290041276590c49138604263d3d448977004350000b004c79600,
  0xb24a80a4450041276593c691386e04150000b00cc30600,
  0x3a4a11a40384e99a429246f5345004251001b004858400], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g141_2 : CertifiedGroup := ⟨[
  0x21302d244453f61ea3081a0910061246fd8b42522681855204b00014150d060e2a,
  0x12509834053d4692a5004a00014140404040a,
  0x948924400b489246fd854813052049001141508000f2a,
  0x5258d22000b495ac6fd806d256890941e2489c200384913c68983605ba7004950010350cc00e0a,
  0xf4a99640d2049d00a9ac495003d2a60d164812249dbf7204940014a50045d828,
  0x2243d274f183449055004140000a400458828,
  0x3d2a65920489274c13c5200140116a50044d020], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g141_3 : CertifiedGroup := ⟨[
  0x12495bf65d184c100e1244f597403d46100613f63d20691b069d33689055600b50912b505c4c320,
  0x89274a9304f500893a6f50541124e8b2089274590c4a9b06e1a45200250106950045d520,
  0x4a93a2e825489044922409d37ec224910c4fd07a8820012495bf6892765daa7004a50004b50085d420,
  0x1122e93a7081048104493a0892745d38691bd6e04250000b500859400,
  0x2549d3864129415175004810006b400818420,
  0x112489c20e100494263d3d6a9974c1185204250104340194d520], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g141_4 : CertifiedGroup := ⟨[
  0x4e9527a807ac0c4391649d3c69138605305400b50104b004d4d022,
  0x5900612765d224e18c4e04050000840dc71000,
  0x493a6a1a24f1204e041400018500479000,
  0x789ea4e803093b188ba70c114593c4812821c27883c481284f5ba2c003500018105c29000,
  0x709e20e1174613d6a003100000101c09000,
  0x204a18f4613d4c002400010105818000,
  0x4e80749e3229227086301d3369e250400e9bc6913d2e00350001b00cc69000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part141 : PLift (P 0x14f59917b58fd7df2a 13) :=
  ⟨verify_root (certifiedGroups_sound [g141_0, g141_1, g141_2, g141_3, g141_4]) 0x14f59917b58fd7df2a 13
    0x10400fc00f400ec44d2300e436403712906c0a54803500330031002f002d18330c02b1e166c1b00a41640270025002318366cd900840a87260889007c0074006c60dd3505bb0064005c0054004c36401114168e23029627c400f000d000b01a40d526ecc90024001c0014000c00042ed820ad636ecf9
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g142_0 : CertifiedGroup := ⟨[
  0x19280d820c100b1306e992509b54e050425181001048700,
  0xc135416a016a7ce2374c0249836a805696b04900ad2d6f9c46e9c26e154425381001240500,
  0x3e4b524501444c114005301001040000,
  0x2b4b53e40244c180913066144701954e114425281001248100,
  0xb435156c1124c935500400a520000124ab80,
  0x426750e405a2a8724a8154001692b6ec7374dab02d12401d491c465d0f30140ca0003020a4ee80,
  0x5a48dba075002d15475a5639356e0400a0003020a4ce80,
  0xf45d1d40124dd17495bb62d3250000884103021a4e880], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g142_1 : CertifiedGroup := ⟨[
  0xed4261d354351d4c91a52040c24001024a0ac80,
  0x244e1984dd0055244e18740501684a708aa01d00293760538491b06619a720401893a1005242f82,
  0x2515400b42515491386b59a500401003a1004242e82,
  0xb425154692b40d20cd0b4a5376ad184d5b8521441a91a0005200a82,
  0x1a4c1c447503a8ba8883546900694461d1d6c1b86913d521421a922102481e082,
  0xb4758e4552b40ea0e8002d1d65538691bd5119a521429200a1024a0ea82,
  0x2d15400b455a7511a44753d50142828009024258880], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g142_2 : CertifiedGroup := ⟨[
  0x490f45d1a419a6a833441174dd8e4953b701028a800202485c082,
  0x413d4913840124953b61c2489e900924a9db0e1244f4904cdb76e10298800302005ca02,
  0xea4a81d4f5244e1446c102908003020044002,
  0x2d09495002d1d6f5244e1954e002980003020244a82,
  0x124dd254cd3b40ea888104010475c46e10e495a7701429a800a020056a02,
  0x1684a2a95a7680168eb2a95a07507405a3a817400b45d9d6e1a46f5ad70042900283020a4ee82,
  0x15a4a9da00254edab41d9d6e00290008302084e082], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g142_3 : CertifiedGroup := ⟨[
  0xba7ccd20282744117405a2a817401045da76f99d6e1246f532540461ac00b024a58c82,
  0x12509b34412c402b5098d4212508244012509a86b1814f987700440a839900025a482,
  0xcd374492b4d5424e0440a8281000042402,
  0x424d5074353344932500400ac21800024a080], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part142 : PLift (P 0x15edad3bb027b5efa2 13) :=
  ⟨verify_root (certifiedGroups_sound [g142_0, g142_1, g142_2, g142_3]) 0x15edad3bb027b5efa2 13
    0x330031002f1937ac4200b400ac00a434c0270025002300210bb4ec01f21100741a583006c5a401905130e03005c0054004c6adeb744011000f000d000b0c334d837e400900070005000303b00046e40b7acd25042b
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g143_0 : CertifiedGroup := ⟨[
  0x1b509bf44d074d528500490a0011008680482,
  0x9284ca27a88201eb7882440036e137edab0ec2449d3c4410f4dd163004b0a00090087d8480,
  0x494261d144d53d6e0430a0001008748480,
  0x164f10149137500090a0009008720002,
  0x9a7ec00913d6053c65587421285204b0000110083e1782,
  0x211540094dda0489356009481226d50108aa059084009459a0489b46b5a4700040b42c1508600788,
  0xad354ddb24211b4e0040a42c0108400188,
  0x4d034013455a2491a04a935520400b0241508280788], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g143_1 : CertifiedGroup := ⟨[
  0x2b4122549427ac154913d40923681540154f5a46a9a76d1a0500020b02f9108649000,
  0x6d00912d4f5a86e002000299008649000,
  0x44942249ba0c90508124a537681224d5ab700040a42f8500249000,
  0x4e8da76c1a54807cc823682240224a1aa60d244d13c6bd935404d81ca79408098408,
  0x1e2009284ca27ada20f500f13d649274adb24f9af5204781c8c90081c0408,
  0x16a5682b402b4b5bd6f180f13d65507a800913d6f1956a9b26e0438042c14083c0408,
  0x14401346dc260d2a4c0400002414083c0408], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g143_2 : CertifiedGroup := ⟨[
  0x3c4ad00ad426512d4f5ba4e043400a810083c0400,
  0x1346d3b4fd954892a5000b8040c14083c0008,
  0x892d691834513d4d12f52047818a09408150408,
  0x6aa1301aa84ca27ac9200244f5bc61ea00244f5bc689a863d2a60d2f54043c248f9408558408,
  0x1b509ba4d5076912089244513a4d5b76cd2a52040cb8249408580480,
  0x42402449d3c641346022459244f18369da56800ad1b4f1a7641b76a581520418b02e9408590482,
  0x14a6e8374a52b46d224f1b5500410a00e1408180480], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part143 : PLift (P 0x4fcbcbf95087fb78a 13) :=
  ⟨verify_root (certifiedGroups_sound [g143_0, g143_1, g143_2]) 0x4fcbcbf95087fb78a 13
    0x2b002917b009c7e41a0094008c0084007c0074006c5edab50c0190810ec0170b11ac430054004c004444de35e80a12400f000d000b1e30297b508890024001c0014000c66c00108910d9354961
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g144_0 : CertifiedGroup := ⟨[
  0x6ea132499a0cd1045d0f4dd00dd0a4d500553561d1d4cdb8691bd7204a1a801b024a58482,
  0x1a4953740538500081a000b004a00002,
  0x49426a13d4050841d1a5204a100013004241782,
  0x3369d3c603f613a66800cda76f1a46598109814a13d468b05204b00901900cc50f02,
  0x276913d4211750042000009004c10d00,
  0x1222e83c4000a1bc691bd605aa5404f00005902cc50602,
  0x2a952005a6ec2a609ab0c1014d500e89a01d004d854f9c4655bc7210d0b1040004280fa2,
  0x446a93f44d075010c0b10400000801a2], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g144_1 : CertifiedGroup := ⟨[
  0x1f388800f9c461d426051a521450b1040004200ba2,
  0xdd0128134213e6913c615115404d0810410080a0f22,
  0x84c0a0ea220553f4c102a93a00426cd354fdb06c9857414c4bd048000210ba2,
  0x3f41500dd32605427214c095040000000b22,
  0x19b0a8aa6083e40502a800cdb76c1854c9a7741044bd048000210ba2,
  0xea003a2a9e34ec0b4dd02a800cdb76f1b5603c69d33440b0700050a9008024a10f82,
  0x25154f13e4e005001000004200e82,
  0x3a61d3c6054450101400008024a10782], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g144_2 : CertifiedGroup := ⟨[
  0x128aa748d2488034cea00034ceb84d2b7ec1341d15491384e93c3004950000302ce80682,
  0xf196491384e001100003028c80082,
  0x37401a475074d5914fda5500080a800202ccb0482,
  0xb475956d5114c0000a0000020a20e82,
  0x2093a668b20cd0b4dd0005a26cab229ab0dd1649d33440bc6e0010a8008020eb0e82,
  0x669aa0cd274593762d254e0000a800a0006a0a80,
  0x5925402761d0001669d93675a44e1855404110000b02ceb0ca2,
  0x7e83a02d13495002d136f1244e1956150e4c1115604d10104300c2a5ea2], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part144 : PLift (P 0x14f5bd05b02cffdfa2 13) :=
  ⟨verify_root (certifiedGroups_sound [g144_0, g144_1, g144_2]) 0x14f5bd05b02cffdfa2 13
    0x2f002d002b002900270d1489c300948442a1c98364c023002108b54862889a1007c0074006c64c2b489c27a4019001700150db4ac91004c0044003c003448c8b74d41002c0024001c6ec2a64c790014000c000410d93548a1
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g145_0 : CertifiedGroup := ⟨[
  0xf5184753849144401849d8e49138412a7087200924a9db0e1244f49849d894ddb07210298922b02546c200,
  0x384390045384912d669895000290020b02446c200,
  0x33695376c93b5200088c20b424468000,
  0x76d4a0a8124953b4a904a9c200924a9db0e1244f4aa6c140661a25201a90106340155d120,
  0x2a43d3d66130501905001a00106000151d120,
  0x1a50983461375010208a24e9a200d284c1a30832421002518489a7651376a9af72154095868405110328], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g145_1 : CertifiedGroup := ⟨[
  0x5296b068c27a852025224b50129120b500292d6f9a96598c491387204610026b405439608,
  0x22402249daa60d384913d5004610026b404018408,
  0xb52f4f50a400a4b5a945900292d6a5164312f6913872042100a2b00443d620,
  0xe49504a8254312f7099650040000a0a00443d220,
  0x892760d1849100611a60d25404a44827401049db2659a44e18c7004290400b405439608,
  0x184698349501291209d0041276c996691386e04090400b405430608,
  0x3d403d4913869d9040d185004290000b401419608], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g145_2 : CertifiedGroup := ⟨[
  0x184a58061296312f625224e1245204210082140542d628,
  0x84c1a549ba0c90a402249d834a9376e1244f5af54046984a6b404018408,
  0x276310e4c185487a68818469009d809d8c4a9b0711a47210081124b00552d120,
  0x2a6c1985119a5010001124000552d120], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part145 : PLift (P 0x15e99da6b42557df2a 13) :=
  ⟨verify_root (certifiedGroups_sound [g145_0, g145_1, g145_2]) 0x15e99da6b42557df2a 13
    0x21001f11306801d001b00190017001515360dbb004c004488df180c00f000d2235e9a1002c7a87a2440b0024001c4ec1a6e9990014000c000444e030a859
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g146_0 : CertifiedGroup := ⟨[
  0x29605274e12b40154692d61d24415a848d209129402b509874692d6758d6213d740421002bb02425b782,
  0x124950035284b59a5098841d2b5204000029a02425b382,
  0xad224a5374d505295a4a912002249da44a9874d1814bd8c540024b8aeb424011482,
  0x1fa6682b403f6cdb76ed05483a348334fd2a40294ad014bdb76d53b7098c54048cb88e8424051082,
  0x12509874e90d4012509ba4d5076912089244313a4d5b76cdaa52040cb825940004b480], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g146_1 : CertifiedGroup := ⟨[
  0x49426a9284028509924112488244012509a86a98f6d181500400b02f940005a482,
  0x49426a907435354e0400a00e1400042480,
  0x35509b74a52b4052f500400a8ae8400010082,
  0xad4261d344f50d4b52f5204a830ac140000b480,
  0x384913d6a90709ea00284b5bb6ad9a4d5af405225400ad30adb504041002,
  0xea70caa0e8d26a80d41d354692840074e180753861d0a4d51a691aa720401a02d902425a482,
  0xd54261d014492b500400a00c8024250082,
  0xd5009535509924edaa520408a004b02024a480], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part146 : PLift (P 0x4edbcafb52525b78a 13) :=
  ⟨verify_root (certifiedGroups_sound [g146_0, g146_1]) 0x4edbcafb52525b78a 13
    0x19001700151eb5ec0130011000f000d000b17b7ac0091f940c00712900147041b30c00300011a35e9f1 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g147_0 : CertifiedGroup := ⟨[
  0x2a4c10f44920401d4e18749100351248180753861d244a9af71198521011898e112104a0a2,
  0x1526087a03d00a52b6bd8d511bc46d20521018898e210900a0a2,
  0x2a4c100a930635446913c4592052101889861129402022,
  0x6d376953b612a708ea00ea4a9db0e1244f093459b06e0019810a3129480080,
  0x294ad3840164c19b4813c6c0011010a3109400080,
  0x3692a028134f1004d3c6913861d446e101980003129480082,
  0x164c19b4f11348133501018090a1129480080], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g147_1 : CertifiedGroup := ⟨[
  0xea7692a5683a268078c6a009a188da4a9db0493c4f4ab41daf720039008830284cf0a2,
  0x1521e9eb30982006a1e9ea30c1841d00350f4f5186a9b0711a05210208986012148f0a2,
  0xf58d4bd9d5000200080002048f0a2,
  0x493d6f1a7403d6351d400f403841d3d691bc69daa60d2f560471008eb0284ca48a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part147 : PLift (P 0x15799d8eb1294cf5aa 13) :=
  ⟨verify_root (certifiedGroups_sound [g147_0, g147_1]) 0x15799d8eb1294cf5aa 13
    0x54004c004406c00f000d000b0009000719b1cc6300141e400309100047a41b4ee03 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g148_0 : CertifiedGroup := ⟨[
  0x16b016b1aa1350c0b49d294f101694a7880035a94f1a44b5bd7118556143804a3902c442e22,
  0x3c6910a4b5bd6352f54043000a3902c442402,
  0x284a9224f1204102449220012509a04a1aa6613d635034bd445814b000a7952d44270a,
  0x1124e99a02d2748944461244f58d5214280c009405402c08,
  0x913d6f18b4812240426f507a800913d6f1a260d20605287204380c01950d440e0a,
  0x3c4012509984f583481285004300001950d440c08,
  0x2d0d6f120489244f54452143800001521402e0a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g148_1 : CertifiedGroup := ⟨[
  0x3d40d22511244350109bd41ea00244f5bc68983481b7405287414388401952d44260a,
  0xb53240066cb300336598b4c9bb6150d5604088c25942c442c28], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part148 : PLift (P 0x15f89da7952d442f2a 13) :=
  ⟨verify_root (certifiedGroups_sound [g148_0, g148_1]) 0x15f89da7952d442f2a 13
    0x44003c0034002c00246ec0070e960c2b80c0051a1000c000480df1 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g149_0 : CertifiedGroup := ⟨[
  0x80e230292a02d054254049d32403a1a807400d61540711a84f19574151c1483a000202ba2,
  0xe86a01d003585501c46552852150414810000202ba2,
  0x29691384f18140386690741c2001d6e195469ab61540740515108b1024202ea2,
  0xe180e1954adaf41d1a52041100891024202ca2,
  0xf1874e1114bd07088a0e89a7880c439114e107400c439294e1934593c701c46912d58151514a310244a71a2], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g149_1 : CertifiedGroup := ⟨[
  0xb41509469404c900f1af41d02683a7886202d002d136f18543940711b872111d14810024085ba2,
  0x2f5010101c463100bd4040407118c61d1370110c14800000085ba2,
  0x111af41d3c46d13521118148000280809a0,
  0x5e800bdad475407119354110c10a02028087122,
  0x45134a1002d054250e4a538701446b53c56111114a380200a7b22,
  0x1849d9d4e10c4c00010000802d0e1002,
  0x6a5096a7a81346d01a801a9eb5ad43409e30f5184692d4e11d2e00310021812d0e3002,
  0x789ea4e81d40134f1a763138600d4f5bc481282c0031000181250a3002], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g149_2 : CertifiedGroup := ⟨[
  0xe1244f18c44d274e00110020b128083002,
  0x709e2013a70cc27ac384b53d4005a9eb50d0278c1846938431252ad81500031002db10d061002,
  0x1ea3083a0590035184f5874a1a06b503520020002701254a308a,
  0x2289a4094206d11401346d8d481287098341d2a5404000025350d2e3688,
  0x5a529bb66842000b435956a10169ba000b435956a1a04f1bd7000308803210d202b8a,
  0xdd802d0d455a04a1984e00008801210d202a88,
  0x25376050169ba000b435956a1a06612b500000890b210d202a8a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g149_3 : CertifiedGroup := ⟨[
  0x94dd8025376f13d605204a1405201388001210d20238a,
  0x1526682840336a9307018746d3b5401a8898d200c0021a2,
  0x6a0e8aa035002d0d6a5854adbc4f520501225601b0018e2509202aaa,
  0x550740094dd814e19a4003adc302d154350168aa000b475956e19a6c18570000189a70124202aaa,
  0xc1b840306030605386f18750001189a500240020a2,
  0x812841d0d4b58540d185200008ca301250020aa,
  0x1520e8aa60c03400b47585455306e19849122540011018e1521202aaa], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g149_4 : CertifiedGroup := ⟨[
  0xd4ad074b5034a10168aa5a81541d002d294ddb36e1a24913c61535560411a82f1404202caa,
  0x5a0a8c21c99a005a0a84a1cc0b41533400b4cd854393766da070000088a02129087a2a,
  0xcdb76150e4e000088a00000085a2a,
  0x3c48103400b44dbc400b47598495386150e70001100802129087a2a,
  0x1682a1c80c43900352f60d13711a049d3c52101188a08120087a2a,
  0x2f64d2d4033439376613568103541000a8a0012148702a,
  0x6e8da56800ddb86ad224f18341535560411a8283408082c2a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g149_5 : CertifiedGroup := ⟨[
  0xd4a9a0400d4a9a04f14064d3050019501040121087120,
  0x3f415204a100310e501b840720e10540284bda0501bc64d91700195008101250a7122,
  0x2289a409420a1004d3c6e10c445c06e0195000101250a3002,
  0xa100a12a6c19144d204f14052019101a501200a7022,
  0xf1a06310e401d4953b61c2489e100ea4a9db0e1244f08c4a98744d15720019800431292878a8,
  0x310e400d4a9874559849120500000800431092878a8,
  0x1b4f13a62d1544d0552001d800020282828a8], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g149_6 : CertifiedGroup := ⟨[
  0x75254ed87092278403a92a76c384913c2312a60d135013054019981043128087928,
  0x168b30a8722688a00c24ecaa0e86202d15400b4599349d8543930695b854000101acb0056a78a8,
  0x9500352f6b52b61d154611a52000001ac20052a78a8,
  0x114552d4d58544d3b5400082024b0046a28a8,
  0x3a4fd054b504895260824402b4b5af6f14064d2061d1554019c01ac110d2809a8,
  0xa93060d244f14044d2052019001a41108080828,
  0xa12a691204c1ba4e000c01253108005120], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g149_7 : CertifiedGroup := ⟨[
  0x5696a0a942788054983188da012260c24402b4b5af6a1a04f1c070011d01ad3108005120,
  0x5696a0a9c2015260c6209500a12f6b52b6edc06e010d01ad3000005120,
  0xda4ad8201c278c03692a76c384913c2c1c06390550019d0129310c004020,
  0x6d254ed8c401b4953b61c2489e100da4a9db0e1244f08c4a9b06e0019018d310c005020,
  0xa13c6ad054c0011000d300c000020,
  0x9a0694204d03400b44d854a1b0681244f14054019101a53108085a2a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g149_8 : CertifiedGroup := ⟨[
  0xc18949500a93062515495385118c40540561189818c3100205aaa,
  0xd23ac8a1892b01425ed6a2282f40621c80c439114b59d64dab70000009ad202c0a7022,
  0xcd9d615134e00000825202c0a2020], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part149 : PLift (P 0x15fdbdafb52d6e7faa 14) :=
  ⟨verify_root (certifiedGroups_sound [g149_0, g149_1, g149_2, g149_3, g149_4, g149_5, g149_6, g149_7, g149_8]) 0x15fdbdafb52d6e7faa
    14
    0x1c401bc80c3a6a9da01b401ac01a4019c80c0a0194018c0184017c7e49b0ecab6ac8b0174016c6ad421a40590057005522380ce9014c0144013c013480d836ad9944c04b0049004716b01146643a6ac1a48851010c010400fc00f400ec00e476dab56d1380d4900dc00d400cc00c400bc3091348dab80de900b400ac00a4009c0094008c56dd30ad136ac910084007c0074006c0064005c00544a55b0ec1b44d7b889a1004c0044003c0034002c5ac8b2ad5b002414400700052235a9e9000c000436d5a245f1
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root69 : P (rootMask 69) 14 := by
  change P 0x15fdffffb5bfffffba 14
  exact (P_step' 0x15fdffffb5bfffffba 28 13 part137.down (P_step' 0x15fdffffb5afffffba 4 13 part138.down (P_step'
    0x15fdffffb5afffffaa 54 13 part139.down (P_step' 0x15fdbfffb5afffffaa 49 13 part140.down (P_step' 0x15fdbdffb5afffffaa 46 13
    part141.down (P_step' 0x15fdbdbfb5afffffaa 31 13 part142.down (P_step' 0x15fdbdbfb52fffffaa 25 13 part143.down (P_step'
    0x15fdbdbfb52dffffaa 44 13 part144.down (P_step' 0x15fdbdafb52dffffaa 23 13 part145.down (P_step' 0x15fdbdafb52d7fffaa 20 13
    part146.down (P_step' 0x15fdbdafb52d6fffaa 16 13 part147.down (P_step' 0x15fdbdafb52d6effaa 15 13 part148.down
    part149.down))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g150_0 : CertifiedGroup := ⟨[
  0x306a1094492a402863d124a902c84a0035625286a99b4c1b7740002a105000b57ca49,
  0xb4459b6593c4dd3052081681000009430e4c,
  0x9449a863d3d40b23687a004a36c094009449bd6e9a86c13c7000340101000b57864c,
  0x2c8da02500251b659a863d194e00000001000b57864c,
  0x3d609284f10950003400010001468244,
  0x304f100c13c6493d6252a4a13a5200340105000b164e04,
  0x142128b2608da00124e99b425286b9304dd3c74083ea141000a47c600], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g150_1 : CertifiedGroup := ⟨[
  0x2a40d13405a268aa04d1540094dd266a9a26d5b04fd1b540082a104441a680aab,
  0x6d1c401b499a24dd894d530500800a1405418280225,
  0x9b2ad2200da4cc4a4482644d0129ba000744d95691a26d5aa700800b044541828068f,
  0x890025226dd81491354e0000a040141828068a,
  0x369322c8000d164998a64daa402e459a441322c8005926629936a9b07200001144501a6806ad,
  0x1c40224a9b34d58d44d15500002280584102c6029,
  0xe44d336d50b47115500002280540102c6a40], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g150_2 : CertifiedGroup := ⟨[
  0xd5124a9264dd06e8925481a0190b43500192a60064a98f4dd9669db3700000a805c0006cea68,
  0x4d96619274e0000000180006ce260,
  0x35154a106a9326e8001d1569d8d4cda26492a520002a805c40024a2c9,
  0x166151b4c1834e5275400028104801b54c0a8,
  0x5a1a8e22a80d41d05406a2a8001d0d655aa689a4605202512489376a9262e000080045410242eaf,
  0x2d15401541d2a6898d4c0000000444102028a9,
  0x2d1547100552261d05491806d22698934e000080005418280cad], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g150_3 : CertifiedGroup := ⟨[
  0x24933169ba448264352a41526e80e40074a98d455a4689b370000088055400246ead,
  0x990d404a6e8001d0d655a4689a84f52a5200a08805540024268f,
  0x1c89a369d22a801c8c25cc00a9232c800a92301900152466195635a7689b15200048240d4196ce065,
  0x36933449726e81c4012499984892e4ddba70000480405419648025,
  0x12499a24b9376e90249d22a8001524655276898d4c5337200048a41d41024a265], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g150_4 : CertifiedGroup := ⟨[
  0xda7ec927480289fb04812401346dbf4e586699995000b60000400b3d04c4,
  0x1493374802a9d3000a499ba6f5bc6e00b4000040092d04c4,
  0x49154e9bd4f119500036000000022d04c4,
  0x2a40194d1436f5924553a5408b61104401b340004,
  0x2a9d30e9220592440d0368164003459a469da26a9b05000040104d41a6104ec,
  0x448b201d000d1668927691994e00040000d4026104cc,
  0xd1640b2001a2cd234ed520552449d00016691a76a9b07000001104d01a6004ec], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g150_5 : CertifiedGroup := ⟨[
  0x15244e9a24cd0449220a93a00e2071104152469db36593c7200940800d41941066e,
  0x24671276593f5000800000d01941046c,
  0x224913a4cd3f4c5055200960a009419000022,
  0x1d2a4c133449001d2470d344007491994007491aa4c1336f1bd7008b01904100b1400e4,
  0x74491b6c13f4e08800100100a0400e4,
  0xc180653450da24f5925208321104141b140020,
  0x35194d12a4490035bc4007435bc4653450da44f5a25408b01104141b1422a6,
  0x1933441274c1374092208ca4e80549104882a019124413369db04ddbd7208208b01900a450666], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g150_6 : CertifiedGroup := ⟨[
  0x24402469d31659305000000301900a440664,
  0x3144100c53f6593960d244e00b20201500051000e,
  0x1227ade244802c923068006923019000d24659bf689b16e00b20200140855024e,
  0x12401646dbf625224c00b20000040854020c,
  0xd2469d2240324493a041000d24689276f5bc6e00b00000d40855044c,
  0x2640048d3b62c264cd03404a248244003491b369da26dd3d7000a28a01d40005064e,
  0x4100a1bc4f58140d245200320201940145060a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g150_7 : CertifiedGroup := ⟨[
  0xe91248900893a6913c4f58789ea4881b401b4fda264927665347000b61900940b150400,
  0xe9a44f13d4e003600009401050400], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part150 : PLift (P 0x8bebb45d45b7feeef 13) :=
  ⟨verify_root (certifiedGroups_sound [g150_0, g150_1, g150_2, g150_3, g150_4, g150_5, g150_6, g150_7]) 0x8bebb45d45b7feeef 13
    0x18c018454c1a62805f005d005b0059005713b0154145a332d53014c014478ce11e973013c0134012c012444c6a62d3b2a4047004500431bb5cd821c4041003f003d19b78c6a6289900ec00e400dc00d468d531a98b0040330031002f19b7ed8216402d002b0029002700251eb50de360dd26a40230021001f001d113006c004019039369837edd9005c0054004c32c011059749e3003c7654222400d000b0009000700051bb54c0030715cc0011d94ccf1
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g151_0 : CertifiedGroup := ⟨[
  0xa900a980a9a84d5b764930520002a105280094ca09,
  0x1a286c1a248012893288124009449aa6c13763d3d600b495a34c1374e10e3008239104280014ce0c,
  0x4a24ca20490025126a9b04ddbd4e082091040800140e0c,
  0x2342d38400a4a9824a13d6c13a50002501052800144e04,
  0x549826ec9208d30403450d924e5a56b91752082b9144280094c001,
  0x144492565d2e412a0e93840384e98a4f5ae68d304dd9a54082fa141280495c600,
  0xa19963d9247d2152020020052286858252,
  0x45c16599b4712152020020050298478252], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g151_1 : CertifiedGroup := ⟨[
  0x3060306493566d1c5000002100029c468812,
  0x1830c8b2368034cba3e8007d976000699f65da1705a57202002100229cc7c852,
  0x1a403566d28605305000002101200cc68052,
  0x356452349500d591495036800d59a651126a9a172020021052a0ed7c000,
  0x4168d254092608082c0049b068d9c66d80959247d21450b254020005056a9e174240,
  0x2d38400b46d9c4f1914dd3a5000158400209c020c07], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g151_2 : CertifiedGroup := ⟨[
  0xb445964713c4012228522c8024291140fa3480b400b4699f695976e1c37008178000209cc30c46,
  0x411f4001692b3edc302d3c4711b2e00130000209c030c44,
  0x2148d8447d416e11a50020101040a8c160a12,
  0x4449a1465001112685008892049002d126c1a36719f6e001001040a96140e16,
  0x4400b4c1a36713c4c001001040a12000a12,
  0x85236110247d1a4e001000000a84120e16,
  0x124e9a861100493a6a100894201100111170596685a36713752020491050a12478a52,
  0x34505914051650020011040a00470242], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g151_3 : CertifiedGroup := ⟨[
  0x691f40d22e8fa00d23ecba70a0b045164f11c4a08388fa07d1a4e1416e8826112352023501012894c68254,
  0x2234c044004445966d1974e14150020710000884d70052,
  0x749e2003a4f1b86d1824294150021710010816c00416,
  0x111266500111260044499c48d9f6a13d50023110010896140416,
  0x4449a86650002224d43002224c0011126a19c68d9f6e001010010896950456,
  0x194d1904050a4c000010010812810446,
  0x90a46980090a469944d1974e001010000884d10456], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g151_4 : CertifiedGroup := ⟨[
  0x485232942788024291a40044498002224d4332c7b289eb0011659974e12530003500012006d78456,
  0x124e9284f50789ea0a10749c20e9284493d669816a9b752003780052094c68046,
  0x8d41411384182728920e5008d844e14167d8672020301040a8c170a50,
  0x82c220a1010584485a36713c52021201050a12070a50,
  0x1a40194e5c167d2150022300050286000650,
  0x214711f402a6850a4452870020001050a96020640,
  0x46c22389e20183469c2015308800c1a3671286f1bd72023101050a96020e50], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g151_5 : CertifiedGroup := ⟨[
  0x3c665214f50650003201040a92100040,
  0xb2329ca045164014469974e5c1601a4a18f4513d21e23281446938505ba2c023700010006d38000,
  0x69174e5144a000600000004910000,
  0x124e9a84f1194c001600012002478000,
  0x2080749e31488a70a0b01d3369e250400e9bc6293d2e02350001200cc78400,
  0x3a4f18a445384dd235000178000280cc30400], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part151 : PLift (P 0xa3fb5556a9fd7ce5f 13) :=
  ⟨verify_root (certifiedGroups_sound [g151_0, g151_1, g151_2, g151_3, g151_4, g151_5]) 0xa3fb5556a9fd7ce5f 13
    0x530051004f004d004b05386da342d720124011c01147240430a104c0410d900fc4a403d003b0039003700351eb1ec0331d100c422402f12986d0b00b46e85900ac00a478cd95cc027002500231eb50c0211296e9d26a401f001d173006c6a51a8287158c019001700150013001114146c00f0c90034285936edd9002c0024001c0014000c2ed730004764d34ccc1
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g152_0 : CertifiedGroup := ⟨[
  0xaa00224a995669284d58d5000022805ac84202029,
  0x5484a4a82648d0b435284693570000228056884202a40,
  0x169126a8d202d22403961927625257000022805a484002a60,
  0x4685a0252a489266690549324480b40064a9a249db365d257000002805ec84808a68,
  0x7d0548d1a4a18f4e00000005c884008068,
  0xa83a3ed1a08d3541502e80640054d5a367d8b6cda55000022800ec84a008e9,
  0x151245d2549d395200028004a88084c0a8,
  0x224a9824dd02485a4694202d224009449224a9a86ddbf7000a180052c00046e0d], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g152_1 : CertifiedGroup := ⟨[
  0x11200fa46dbb0a872002347d0b4dd856493f70008180040c80244aab,
  0x1d0d65524405a4686a005a6ec002d0d655a46159f6022491854350740ca850000180051c80242eaf,
  0x148fa000b489b7615246e000080001c80200ead,
  0x374037600b4b9376151267db050080081404080042caf,
  0x12499a24b9376253050080081405480242225,
  0x24933129125c826435012972000743595691a26d1437008009044548024268f,
  0x25226b937605244e00008040148024268a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g152_2 : CertifiedGroup := ⟨[
  0x492643d0001a1e93314c6b54804c9531e81f41d01e8003d9f68d8a635b07200001144588034a6ad,
  0x68e1b24822491144022491854c13763d3d6023495b04dd384150e30082391043c0014c420,
  0xe1244f5b74c1054e08238100300014c020,
  0x1a286dca002a4c1376e13d691835008239104308014c028,
  0xd1436893d491384e91a5408271104b484144020,
  0x2668d00992a60d104e13d6e00a10004588001c02c,
  0x384913d615000d2a69100c85a091000d246a98f6fda26e00a10004348005c86c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g152_3 : CertifiedGroup := ⟨[
  0x12495bf62d064c00a10000200005c84c,
  0xa92203d004925699bf62d224e00a10004748004c824,
  0x7439304fd00a85a6099a01d1440074a9b04cdb84f5a27008a3190404801068a4,
  0xd1a2400e489304cdbf6e088319040480104800,
  0x1a9ea2880095bf62d1f4c1337208a119042080146884,
  0x924ad722e8320150f45d1d40924a97209517400f45d824758668d9f7000040040fca084e065,
  0x990648d008927619174b9824e00040040dca0800065,
  0x66dea1a8344a90d4e5010d808d304cda54e1906191d7408a719042820156444], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g152_4 : CertifiedGroup := ⟨[
  0x4a8727080095bf6e9b34c1235208a709002820156400,
  0x17270c1a449ea28800a9a46292e402460d054000998a48d8e6b9bf6c1337608a119447c801464ac,
  0x34fd3943d00fd80e53f60d0f491a76a9145208a30004f40011844c,
  0x9d24402449d224a9826006499a344104893a54800992a60d0a641bd6e1b05200a10104fc8011c46c,
  0x1c91a000e495a767d905000000000f88011c46c,
  0x344a900a9304cda24f58349d245208a219049c80110428], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g152_5 : CertifiedGroup := ⟨[
  0xc93a54800a9a76c180c93a2880640064a9a76c1336413d63d175408a21904ec80918068,
  0x25615304fd00fdb042d0689527e800d1436e13d609a6689975408a71104748094c824,
  0x30695007d436f5024e1ba5208a711042080144804], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part152 : PLift (P 0x8afbb45fca4b5eeef 13) :=
  ⟨verify_root (certifiedGroups_sound [g152_0, g152_1, g152_2, g152_3, g152_4, g152_5]) 0x8afbb45fca4b5eeef 13
    0x4d004b1730124011c0114010c66c0411a12eceb00fc74403d003b13300403900371fb6099a164035003300311233a93b2a58b00bc00b400ac4ec02905166cba609726e402700250023002101b34cba5cc09007c0074006c28c019059005c465d27acd250401500131eb00444a400f13134982749a90034002c0024001c6ec0050a9000c00400103924dfb609d9
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g153_0 : CertifiedGroup := ⟨[
  0xcd14401f4cda3505884c9045002000c044884560158,
  0x849d33611224a9125002000c04c484040358,
  0x6482a013a3e9930c99b045094391640321c8fa0150840064399f4cda36c9c17002000d00cc84464370,
  0xcda64c1224e00000900c404460100,
  0x3265903490a2291a00fa3481f46908485a36c9c17002000504ca84524168,
  0x6a9424c91208801e84264d0a0893542101e80840084d5a16c9846cd8d700002ac01c60020a3d9,
  0x214c9b7611b54e0002a4004600200399,
  0x1ab0880841d002135611336551d69532520002ac00a2262003d1], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g153_1 : CertifiedGroup := ⟨[
  0x194a906085a3899309d194a9054803293b38993088330c90b49d30414b37000000d05ce12000b78,
  0x150842d234a1324e000005010a00000b30,
  0x3690a5494207130401c47d23685084a1b27000000505ca9e000168,
  0x9d3240054d124ed830c9044a9212cd0d5200020d04ce00002978,
  0x9d06449154e5b04006439275058b40416010105803941601114d58b6559c720202a105a012664871,
  0xe505804552542d35500202a1012000244831,
  0xe5050b49500394142d256453566d37520200a105200e464850], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g153_2 : CertifiedGroup := ⟨[
  0x3760376193060064398b50500c85a00064398b705934559c700200810420126c69f0,
  0x190e62d41495154e0200010020002069f0,
  0x59134212a400e4dd16505854959b5002008104202a4c61a0,
  0x3a1086a248e202100153062d9241ba1680840054398b67541695a370020081002a322469b1,
  0x2100153062d8d48d124e000081000a002429b1,
  0x95b068d8050020001002a32246001,
  0x541d3268d0469321680b41500150b4c9a36d5b3695415202022d006c106208e9], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g153_3 : CertifiedGroup := ⟨[
  0xb242993328254590085236011c4c9c1611335202020d046e12602811,
  0x652a41d00e84202100153062da3671326004485194a9a62e000005044e122009b9,
  0x2a168420007485884c9a36c000004004e002009b9,
  0x25505a1402548d41685084c99150020005056a12022128,
  0x3049900150842d3268da56cd355200002d056e12000978,
  0x648aa0e8054210b400840054398b6c9a3705914953554020225046e002269b9,
  0xfa00fb4aa0b10803ed2a0a81c46d032800959467d92621a76c9395602028504aa9ad4c1a8], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part153 : PLift (P 0x282ad05eebeffebfb 13) :=
  ⟨verify_root (certifiedGroups_sound [g153_0, g153_1, g153_2, g153_3]) 0x282ad05eebeffebfb 13
    0x39003700350033002f0031002f06b66dab00b40c402b07126cdb00a4009c009466dab648f9008c0084007c36d93669390074006c006436d931240170015001300110db6ec931e400f000d000b0cb249532840090007000505b000c2840011096ed2a2e5fb
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g154_0 : CertifiedGroup := ⟨[
  0x4495084b1b44c00001010680000051e,
  0xd10849501402a1085a0d101400542d0e625a46b180390b42522495a62e000010107c00004f3e,
  0x12a5885a08d0095266890942d8e60254212c68d212e000000107e00004f3c,
  0x2c605246e1375000838010740000060e,
  0x4a9620a93a0191049504a82a00324ac5a58d3b0b10544123428b16e00000210fc00010e6e,
  0x23495814152c4c000000103800000e26,
  0x191049504a82a00324ac5a58d3b0b10544123428964e00000010fc80410c6c,
  0x911f4b10002569dac659317000000210f88440066c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g154_1 : CertifiedGroup := ⟨[
  0x255050445906402a108244005491b063d9f49d2c7002000110fc80448174,
  0xb12440900152447d2c63d306e020001107480048034,
  0xa8fa589226082747d2c402747d2c619024c1b37000000910dc84000374,
  0x4e8fa58c327a82541900212569d2c659414e1845202210010fc80448174,
  0x1c2489ea00416e5c36051f500aa381003080448002,
  0x12a82dfb0c8220490643d394041601243d3d6110670db4700aa390043080048056,
  0x910243d3f6dd2a4e008380043000008046,
  0x2544900490f4f5c36513441106520aa191042004548054], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g154_2 : CertifiedGroup := ⟨[
  0x709ea01ca82d8a86c82020b72802487a7ac0095416e5b150d9068d9f520aa38a00b884458402,
  0x9516505386025505164fdb34dda7500aa18a00b004448002,
  0x124413d6192c41fa1e8b201222c9fb000f4fd966192c69daa7200a10014fc8045844c,
  0x2347d2c63d3d50002100143c80048408,
  0x152091274a9164092c63d3f5200800014f88045844c,
  0xd201124ed230687a7a80095416e58709ea0025505b96859a60d3450d88540a239014b684058508,
  0xe5416b108441214e02230010520001810c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g154_3 : CertifiedGroup := ⟨[
  0x384f50105254e59061900e1244f5884122709ea0025505b9621106b1a77002230010f60005815c,
  0x212469d02490a02100212469dac6e58f4e00020010f60004855c,
  0xe13d441084042488084008495c16fd8449dac5002a10010b200058554,
  0x2900b188491aa412a1090a5880840124212c6858f4a9bf7202a10014768004851c,
  0x256b1b1412a2080108824ad63095104008441256b1b150db870521540a838a10620001855e,
  0x489ca0950021216293968d416693f52028301043a04404d34], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g154_4 : CertifiedGroup := ⟨[
  0x4100a85a4893b0390544101c85a021002114641a569d802110495a3484c16e02200100ba00114d74,
  0x95104c1a76c00000100b200010554,
  0x91274c182413a488005127611066099f6e000001049a80500d74,
  0x2a488084008451a47058a47d3f50028001043a8010c524], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part154 : PLift (P 0xaa39f54fea457cf7e 13) :=
  ⟨verify_root (certifiedGroups_sound [g154_0, g154_1, g154_2, g154_3, g154_4]) 0xaa39f54fea457cf7e 13
    0x10400fc00f400ec3edc366c039089588037003500330031002f002d05186da362c02b00928c0290027002519b6ed81008c008458c420a401f001d001b0a300640a53a58c49005c0054004c004466dfb6ec59003c0034002c00242ce1b70e0a1c400700050003000110970a1b82cd222573
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g155_0 : CertifiedGroup := ⟨[
  0xb28281644d41402e43d12451996e580b90f449196513d2e0233004020225ca001,
  0x2ca0a1052e402e505964f1996c02330040002258a000,
  0x4d166190d465394e0012004020024ca049,
  0x6459134e141402e4e141659000416599b619bc700231004020284ca449,
  0x192547513459384cd2352001308402828480449,
  0x4a9cb26a0b01e2329720b91640164b9994e5c162988700233004020225c85c1,
  0x788ca5c82e45900592e66539705884e023300400022588180,
  0x843d2e64999485395000120040a2024c81c1], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g155_1 : CertifiedGroup := ⟨[
  0x9539505c34c500c5434e580c5436b919417262a1a001d4c9b36e1c162988720a238e4020220485c3,
  0x3150dae46505c98a8680075326cdb870588500a238e400022008182,
  0x4a8ea3e90a46a0a01eb429e200da389e3268006d1c4f193439b068db361d31560a330f042aba0c44c0,
  0x4685210a1b2c8214212342907412a4e80e41500212168d257059644db34e1b1560a230f04ba8048c5e0], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g155_2 : CertifiedGroup := ⟨[
  0x12200276659c62103284202100193069d926710f4c93772000187449a120485e0,
  0x12402449d9963d1c4b90850000100409a120485a0,
  0x91276211943d16402766508402449d884650f459376c9b35400018f40920a4c85c2,
  0x166c9b049d1b520000074082084c01c2,
  0x19401949d9b62141402449d8540ca108084008465a766dc16593770020081009a0a4cc5e0,
  0x912761503284202100211969d9b705964e020001009a0a44c560,
  0x1949188429414592e50020000409a0244c5a0], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g155_3 : CertifiedGroup := ⟨[
  0x13a488720e80a0a803293b1080065246210a705ae4c543720a0007409a0204c5e2,
  0x423e972010b3e808402167d376c9b368d41540a008f408a804841e2,
  0x7ad3a78804893b09d0091276f5bc6652a4d180e51d429436852330083218049a2a540420,
  0x244d18a50d04e9223280091276652a6cdbc6e081218049a2a000420], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part155 : PLift (P 0xa339f54faba5ce5eb 13) :=
  ⟨verify_root (certifiedGroups_sound [g155_0, g155_1, g155_2, g155_3]) 0xa339f54faba5ce5eb 13
    0xb400ac1ec42628029002700250023002119366de338c01f001d1e354401b001919b789e9005c3a4015001004c004442cfa28400f000d000b10b86d8a685630024001c0014000c00040ce1b68d0b62931
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g156_0 : CertifiedGroup := ⟨[
  0xa47500959d44d164c5bf5208800240202c4a044d,
  0x1bb66dd278c05c98a6681340134d5b36e9bc6090b720814aa4020244a0c4d,
  0x2e4c5004d356e98b4cd25500004aa4020004a0849,
  0x6d254fdba4452e4dd0b520895a040200c420844,
  0x542d002d25601236d5008d256050540aa168254023495ae6050570dba700804a4403820200ea7,
  0x8d2561507475324e0000044038202006a5,
  0x94552749143400a491b7405248824400a491b76d5ba6453c700816a4409888620680,
  0x324dd02a800b9c36e99f6e0804a4408880620280], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g156_1 : CertifiedGroup := ⟨[
  0xd53a61524402a3e91a0151f40054919649db26cd9c5000042c40b898420264,
  0xd53a691009127459326cd824e00042c409800420264,
  0x15246710b45500a85a3a80b400b4959d6012364d33700000080038b82a0ea5,
  0xe8520150b455246cd134e0000080018002a0ea5,
  0x274e516402a0e91a6480640054e9a362d314cd936953f5400960e40a8106a0ae1,
  0x152449d1f4551c403a655074827459244b9824f1b850d8b5408970440b090620865], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g156_2 : CertifiedGroup := ⟨[
  0x2548d3a62d0059276190b402a469d200244e9956090b6f1937000140040b8a0680ce5,
  0x9d82413a488009dae6099f6e0000004098806804e5,
  0x324ad3a168ea0190b49d1541720485a01d0a400b4b985491ba6719f7000040040b8b0680ce5,
  0x5200b30a92301d00151662923675394fd9352009300003830680ca5,
  0xb93140134d5ba6cd2540062a1b5c813402e50d81445ba6f1a44e185540895aa40b02c4a00a2], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part156 : PLift (P 0xa97af50fcbc6a0eef 13) :=
  ⟨verify_root (certifiedGroups_sound [g156_0, g156_1, g156_2]) 0xa97af50fcbc6a0eef 13
    0x2500230021001f001d1c386d8b006c1240190d9005c00547ed926a401300111fb169b9003c003438c2a02400b00091c33e8d158c007000500031c300047251b4c60a
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g157_0 : CertifiedGroup := ⟨[
  0x124651c43d036a0a04900591b6a98f465bf603c42d41609382e02b10004209a548804,
  0x12401247dbf63d1c6c02b100002098448004,
  0x953f659004900591b6fd8f465aa6e02b10004200a548804,
  0x4e8aa58cea2882e4f10b45904291a2c82148d0085236011f675ac705825202300054eea0780805,
  0x268b2048eb07d1c4b9007d2e601644d1d695c16b1a1500200005062b84ca805,
  0x328e24e9720711940144759549d82505ac5002000050a23234a805,
  0x9d2e401649d935059946d2c5002000050820a6ca805], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g157_1 : CertifiedGroup := ⟨[
  0x4ed63268009d2c6b90f61124c86a00274b1ae43d9266d997000000050e62a7ca005,
  0x59274b19346d254e00000050e428680005,
  0x172588e200274b1ae43daa465925000000054ce1224a805,
  0x1124c804e8aa58dc37a8414592e4005ca0b2cd0a4cc4144d2249d152653c7002310050c62278a001,
  0x2c6b9944e00000050c600300001,
  0xda389fa0651c412a0651c4091f505bf603c6f5024e09569d2c5402b10014a09a748805], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g157_2 : CertifiedGroup := ⟨[
  0x5502a92a369534e96200b2048eb548007da56172002e66d256a9a76b1b17400000654e8b86ca205], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part157 : PLift (P 0xab39f54eeba7caa15 13) :=
  ⟨verify_root (certifiedGroups_sound [g157_0, g157_1, g157_2]) 0xab39f54eeba7caa15 13
    0x6c7e801900170015013004c0044003c54c00d0e1002c3e40091197ec0071c166d8b0014000c00044ed635c99a6e423 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g158_0 : CertifiedGroup := ⟨[
  0x3a98b2886a148134590a4350368b200b236c7a5ccca50c006d2e6c5a520da15200000241222e5ea60d,
  0x4d1d42900013475b1659837200000241202c4ea40d,
  0x7c17afe1b322c5a96344dc0d7a19a7e86a62806aca254806aca200316d143705b8601a1740aa13a040e045aa801,
  0x59314cd0d4fdaa5200a12a0408044aa001,
  0x6689a44800c5b450da1505b8540a813b040e045a0000,
  0x124f52840124a13d6511a601b4953f645004900491b6fd994a1aa6dd844b922560ab1b145240e160815], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g158_1 : CertifiedGroup := ⟨[
  0x5c9ea00416c5994f180a13d4031505934653c60980411a1540231024126061e241d,
  0xc538505934093c60104520231024120040e2015,
  0x37611214492a409a42a0a015244983248214114148d00a9224c1924ddb56cd9b740200bb440e0c1e0819,
  0xdd824290248220086a0093049044010d4d5b3665a14f52a5602a1ba45060604241d,
  0x6ad9b0890a085004d35685234cd8440938740001ba400e0a0a0c1d], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g158_2 : CertifiedGroup := ⟨[
  0x927ac220086a00126f5806d80493d61100435b56a199520021ba41000a0e241d,
  0x7a99a00334f5b76d583500021aa4100080e200c,
  0x1ea66800f58d4cd804d5b0520021ab4100080e2015,
  0x1488a4295201830491a002a6c182445376d5a8540200b1450e00062c1d,
  0x1b685194a9844822048ca000946d226652a6dda86b93c5608909b450e0a002e1c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part158 : PLift (P 0xab7bb452e2e5eae1d 13) :=
  ⟨verify_root (certifiedGroups_sound [g158_0, g158_1, g158_2]) 0xab7bb452e2e5eae1d 13
    0x7c0074006c0064005c42d530054825e3004c2840111fa4a400f000d1a386400b04974c0090007000502304ce9000c0004549a37e9c9 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g159_0 : CertifiedGroup := ⟨[
  0x60d23149cb3e808459274912a40522c82a40034a9b06592249d246cdb17400021f049e84500d3c,
  0x11144d1a249d246213152000012009e84100d3c,
  0x21009580485ac60b24a8424e82140074552549d886b1934c5b85400030210b6047a059d,
  0x1d084552249d246c5145200000200960430059d,
  0x8451274c50d455244025621074b102c93a4884200254552761d086b1934c5b97400020210b6047a259d,
  0x334f5aa403a4e98a668a202d13405a0150b44d274c5c370588720a202b0480041a09b4], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g159_1 : CertifiedGroup := ⟨[
  0x105084cd274c513500a000b0480000a0120,
  0x2c952059000d166a9b064d274c5335200002b0480047809bc,
  0x3a1480542d1549180852361102883a01d001d2168da5621c16e022001003a00300db5,
  0x1d0095074c1956c000001003200200595,
  0x950745500a842168001d216212568dc16e020001043a00200db5,
  0x54214142d2444d3350020009043000080934,
  0x150b48d25621008d8440001d14655276958867dc15202200000ba80780db5,
  0x2c85248c8a2681f469234292140a23e8d208523402148d9a47da561d08705b25402000704ba847a05a5], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g159_2 : CertifiedGroup := ⟨[
  0x91b1402a64d00a9934c5396fd874210a5608a22b049a045805a0], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part159 : PLift (P 0xaa33f14be847aadbd 13) :=
  ⟨verify_root (certifiedGroups_sound [g159_0, g159_1, g159_2]) 0xaa33f14be847aadbd 13
    0x74006c0064005c0054004c00443ed9b6ad9370d63003c0034002c2adc3489110024001c001482e1b68400300011fb1a879 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g160_0 : CertifiedGroup := ⟨[
  0x4d214952a409a6683a608aa010a46c2226807400b4c1a364d114a19c6d5bf5402903b052a122e0a90,
  0x19403144d3c6e1416019403144d3c6e14162987700231020120061e0494,
  0x493d4a10049284f594469844e023100012006160014,
  0x512140922882201d0a4012651a166528700000020122063e0694,
  0x4291a82c3045500c10b425156491f669bf52028109040a843e0a90,
  0x328e278a0a0511f4690328e206900651c67dbf6a1896e02b1080500961a0a00,
  0x1f419a2681f4cd1c4fdc16c02b1080100940a0000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g160_1 : CertifiedGroup := ⟨[
  0x3d40134fd9c4a1a34e00b1080508940a0000,
  0x1e3002367da16a13d5000b009050a96300000,
  0x46c22388fa01d0a485134f104a8fa01d0a4f113485236e1c172023100002a923c0c94,
  0x1b4452348507402a46930655004d1b4a983e8004d1b6a999685876a1bf54028001052a9e3e0684], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part160 : PLift (P 0xab73f152a9e3e2e94 13) :=
  ⟨verify_root (certifiedGroups_sound [g160_0, g160_1]) 0xab73f152a9e3e2e94 13
    0x1500130011000f000d000b0ab08c1300244a5ab001c0014000c42e1b6840010d974d62 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g161_0 : CertifiedGroup := ⟨[
  0x1644d1b445214210009a2ccdb00134599b61530671287202000101229c4e85a4,
  0x1f601f6153063d1c50020001002298448524,
  0xda4e8922a9920551b49d314d10629a23681b49d006d276153265507705887402001744828c7e03a0,
  0x1085248c7a2895200ab4898200520251544530691aa6c9a8540200154512803687a4,
  0x2763d009d24505874c99c50020006419210348480,
  0xaa48c3a26802c87a5cc05cc00b994691a76c5aa500200024592087e8480,
  0xaa4889a00134599b485a86e0200000192086e8480], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g161_1 : CertifiedGroup := ⟨[
  0x45164a12a40e22a8fa00166a9a86c9a450020014459090728000,
  0x1234e87a05500590a44d11691a84c99c520000064190986e8680,
  0xb336d42009a2cc0f4013459a469db14652a4d18854000013059a0e5c85a0,
  0x68cd24281c47d000ca38cfb48c521e9430711f403466524505a73002001001ba96568420,
  0x1c67d00651c47d27691416e02001001b096160020], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part161 : PLift (P 0xa801755ba9e7ea7ae 13) :=
  ⟨verify_root (certifiedGroups_sound [g161_0, g161_1]) 0xa801755ba9e7ea7ae 13
    0x17001517310962004c0044003c0034002c68c0090f910ccb001c344005129000c000464d1958dfb (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g162_0 : CertifiedGroup := ⟨[
  0x1630e8a2349d30892e46d3140214b980b1214b99246d316e9bf7400850250860c7e009a,
  0x892460d014b90248da4296201227ac0a006a7ac0d400d4f5a46898361dba700024005016086ea49a,
  0xe8ab011001d156f5a4635224e0020005014086ca098,
  0x4489244b900b12e60074550d489a46e9b15000040251960024a498,
  0x552c61d01491144f53a5200240050160032049a,
  0x7a83a40144e9bf665286b12e411245400b500519406728010], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g162_1 : CertifiedGroup := ⟨[
  0x44511a4b988400108535cc08400742113655914f1a4700010024032043a0796,
  0xc5134f187491084e0010024030041a0182,
  0x4421316892e4913c5000100250340008031e,
  0x5a6680b4021645436b9a35008008e408a000a0832,
  0x34a1b0e8fa003150d9f4b988681a403150d844b99f685a3700800aa400a843a08b2,
  0x519547d334e0000880000803808b2,
  0x150b4c913402a169ba0150b4007485934d5ba68db3500004ae408a006a08b0,
  0xd5374853a6111b4cd3f520084ae40820c300092,
  0x1f469007d1a4d5b26fd0b41537540085a444808c660822], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g162_2 : CertifiedGroup := ⟨[
  0xdd9b4cd3a4fd06e99a021b70d72009a6ad9a002e50d81469116e1ba61541740a85aa44800c5e00a2,
  0xaa58c3a6a9d3011224b931402c60074550d489b56e9809d0f4ddac4c8b3700004ae51840020a49a,
  0xd53a6a12c4dd044e0004a4518400208010,
  0x5880a10800210a6b1b76d53a500004a450040020079e,
  0x22509626e82c4cd00112c4dda84d5ba66508520004ae51000600a19a,
  0x4262822488ca5c81a4a1014910840524880442100210a6919a4a1ae6e9ac5400050251920624a796], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g162_3 : CertifiedGroup := ⟨[
  0xe8aa3e96200523e9630b100291f4b1b76d5ba6213346524560004ae50968620079c,
  0x1aa7ad427881f5053541aa5081f401f4d5c16fd9c62d845002b121058096428810,
  0x284f10071284d59f4f5b04e023121018094428000,
  0xb41530671354a13c50009021058012008832,
  0x24401f409246fd9c405a0a8e27880542d1a402a1680542d1c4f1bd691b07000b00104109e060836,
  0x442d1f469244e001000001084020836,
  0x44659c47d0011196713c445416913a54023500019096060836], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g162_4 : CertifiedGroup := ⟨[
  0xa98a41d022922002a168923e91b6ed63002a6dd914912230000080141e80262cb8,
  0xa90055246151f4b1874e000080141e802404a8,
  0x1620282a48800292168d2c6dd9150000080101e80220cba,
  0x1490b469637080011216492347d2c6a13d72022100111e80060c3a,
  0x44859248d1f4b1374f5285400a080151a80042c32,
  0x1d1967128403d61d001d196007465b344d41671a47002210805101a0e08b2,
  0x1d194a9801d194a9a44f5b34e00200805100a0c08b0,
  0x74659c4b14144d24500221001014120c28b0], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g162_5 : CertifiedGroup := ⟨[
  0x19671001d196714144d246b1335202210814101a0c28b2,
  0xc9376cd16408a6e813402e50d81445ba62985500804ae4080004a0cb2,
  0x229ba04d00b943605116e98a4e0804ae4000004a0492,
  0x62a1b5c813402e50d81445ba61524500804aa4090004a00a2,
  0x2900b1b54ddba69133520004ae50960000049a,
  0x2a169720150b4b916505810596400f4f5834352a465a27002200054041248a8b8,
  0x1520150b4712c6b90f4e00000054041200a8b8,
  0x244f58542d0f4712c5002200014101a448830,
  0xb1c1459194912e520220005014124480a8], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g162_6 : CertifiedGroup := ⟨[
  0x314e9124b907499a82806a9d30c900d53a705b36dd9b615234b11c560a24ae511c184ea030,
  0x6d2e417201d1346d416e9b34e0a24084000084c8490,
  0x1aa74dba088da0e93546d1140927a9d200927ac1b40124f5b56c9b7605a8700a24ac4100084e8492,
  0x124f5874e9b14cd2a5008242a0500084c8480,
  0xa1374a92e403a2280035074a1356f5aa6e983520a24aa4500004aa09a,
  0x134d53a61926e800b9436e9bd6052860134e94170d312e0a24ae4100004a8082,
  0x284dd00a1354ddba6c0004ae410000008082], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g162_7 : CertifiedGroup := ⟨[
  0xe8cb2a922029002919691832922029002919691b76d5ba6e0004a6409a02200cb0,
  0x1949d844c9374c000086408a02000830,
  0x6e9d23e9ea00274c9b76cd0055354e983e81f43d007d0f4ddb269db36fd9c7200b5ae4180946a8000,
  0x1aa7488a509ba0f53740354dd3a4f5b34e1bc7000b5ae4100044a8000,
  0x9d314cd0059274c5336fdaa5200b42a058004688800], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part162 : PLift (P 0xab5bf55be9e7eafbe 14) :=
  ⟨verify_root (certifiedGroups_sound [g162_0, g162_1, g162_2, g162_3, g162_4, g162_5, g162_6, g162_7]) 0xab5bf55be9e7eafbe 14
    0x1c401bc01b416d6348806b006920b5899a3880670065053588e2018c0184017c0174624e258d0b32c05b0590164015c0154014c48d8b66d390144013c0134012c48d6382dc10124011c0114010c58dab74ca978c041003f003d003b00391fb50dab74cd110c0370035003314300c400bc00b404d2364dbb5884900ac00a4009c0094008c008410ccb48d537aca1007c10801d001b0019001700151d3004c2c5c382c4358d290044003c003458dd370800b000900070005000314378ccb00044a44354da1
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root70 : P (rootMask 70) 14 := by
  change P 0xabfbf55ffffffefff 14
  exact (P_step' 0xabfbf55ffffffefff 32 13 part150.down (P_step' 0xabfbf55feffffefff 30 13 part151.down (P_step' 0xabfbf55febfffefff
    24 13 part152.down (P_step' 0xabfbf55febeffefff 59 13 part153.down (P_step' 0xab7bf55febeffefff 23 13 part154.down (P_step'
    0xab7bf55febe7fefff 16 13 part155.down (P_step' 0xab7bf55febe7eefff 14 13 part156.down (P_step' 0xab7bf55febe7eafff 6 13
    part157.down (P_step' 0xab7bf55febe7eafbf 38 13 part158.down (P_step' 0xab7bf55bebe7eafbf 29 13 part159.down (P_step'
    0xab7bf55be9e7eafbf 0 13 part160.down (P_step' 0xab7bf55be9e7eafbe 57 13 part161.down part162.down))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g163_0 : CertifiedGroup := ⟨[
  0x9a56c6a529f2039134c501e8b20350039136adc06a5a05119b5211c8024a01886ce210,
  0x6a249f22a992007226df2049003913711a04a59b4f1c05211788c0201882c6210,
  0x9a2cc6a6699200b3648003d37659b24c1337019b5201c08d0201886ce210,
  0x1f252a22016260c2c402c4f9c46c5ae619a6e8334dd30501b22c11408f520100002210,
  0x404c100b13e6c5446a11400f120100000000,
  0x2c4c908080d50120511b06c11400f100100002210], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g163_1 : CertifiedGroup := ⟨[
  0x7c94a8880589830b100b13e711b16b98669ba0cd374c1406c88f4e11408f52010020a210,
  0x2e40324ddb3639024b1305010008f50000024e214,
  0x7a2c80d400d44dab6bd9b4813450000812c801085cb210,
  0x924a8ba6881845d2540b23681246117495b4711b150100012002109d4da10,
  0x12401d431256ad984bd345000081288212184b210,
  0x3a80308eb56d2a0351b4810268da00c23ac624ad5b0750c4612545caf6e000000882129ccfa00,
  0x4087a03513401743125675966c000000002129ccb000,
  0x6d005d1d6590c495af4e000000882028ccba00], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g163_2 : CertifiedGroup := ⟨[
  0x2b5014442d254202169da1283b4111440405118942d1763d927011080248202294ea10,
  0x6d00490b46da560c23a92a888030a233a8006d4464920635b46c5a2521008120025ab1c7a10,
  0x1242537400d44d9b4d13c6812f500038988001081c3210,
  0x924a84a07538400d449206f5b46612f50002998802121043210,
  0x7081246d204f1804d1b401b4dd8e495bb60204dd984f4b36e1039880021290c6200,
  0x1b49509409a78818475254e1c46c101980002129080200,
  0x4d9b6f1af4e0031008020280c3200], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g163_3 : CertifiedGroup := ⟨[
  0x1ea088920753840386f5c45010b70112900002022146a10,
  0x4900e1bd601346d00511d631256ed803512465944f4af6e0039008020aa1c3a00,
  0x1d47d8b4ed254c0019000020a8081a00,
  0xcd124dd3240324c1334dd8e501a55001c08d02202104c210,
  0x7c94a8880589830b100b13e711b16b980753e6112c4c8b84e11418f520021008210,
  0x324ddb36b1304c10008f500021000200,
  0x1ba11100c5446b1304fdae6e11c08f520001000210,
  0x324cd30501bd4091d5011e80f000021040014,
  0x669ba6482c4b900b12e4c5be6f58f449045200e88e52000024a214], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g163_4 : CertifiedGroup := ⟨[
  0xed334fd8d4591b4e00981a800008603004,
  0x5c98b68de2002e4c5b4606a68800dd3b6cdbf66d926e00b89ac00008542204,
  0x3684a688314d1024513f6c00981a800008100204,
  0x2487a6e81b43100591b63d376fdb34e00b0880000087c9204,
  0x927ac7a06d1640124f58f4b9b16f13450003812c000085cb204,
  0x2e8c33ad2a061154310007a6ecb336903049184953745caa6e000080042129ecf800,
  0x124dd17495aa4c000080042020a4b000,
  0x12a2e9ba095003d376811b6598b4e000080002129ccf800], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g163_5 : CertifiedGroup := ⟨[
  0x124951740b23681246117495c06a93750010080062109f49010,
  0x622e92b5e803acb24a8007596431256bdc072010000802028fcfa10,
  0x2e9c200ba70c127ac1747502417203d003d2e681826fdb16e00a102c02120a4b204,
  0x12495bf65d2e4c00a100402100849004,
  0x12495bf6dd174cd045000a188002020a49214,
  0xb9316e100b9316090f4f5974113452002112c0202084b214,
  0x49154a9304c502a80268b336d5200927ac7a055004d1666daa4c1c06f1a05201b0138601296c8804], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g163_6 : CertifiedGroup := ⟨[
  0x134590240124f58f4a53c62d315000b0020600286c8804,
  0x1666daf4f140520130008000286c8814,
  0x203129e21e8080c4a78805ea0304d00b9316d1bc6090c4e19672013112c02028ccda04,
  0x310e44d38400c43913409386f1b1500031120020280c5a04,
  0x4a9c200384553d6f18962d2c52003100902028ec9a04,
  0x1d4953f6a931401b4813c6a9000ea4adfb001d495bf6a9346c5c4631165411911b862128605814], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g163_7 : CertifiedGroup := ⟨[
  0x7080708622cde30490f4f502a801e8b336d0278c174613843125301446252a54113190062129e49214,
  0x6203d2a4fd96415260830402a4d1bd6e1985118245d315411a11b062001e0d814,
  0xda4adfb2c80248c200b236c7a40dfb0490f45d184f4aa6e00b100042109c4d804,
  0x2487a7a80249eb1e90278c184313845d252c003100002109c49004,
  0x7080249eb1e9e305900950c4593f65daa6e00b100062008c49804,
  0x3840124f58f4f18b4c003100002008c49804], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g163_8 : CertifiedGroup := ⟨[
  0x621c9c206d00493d6a9a04f1895113052103109042109045a04,
  0x1ba2c8121883745917401b4dd96431256fd80f1b84093d2e00b180002028ec9004,
  0xdd02401b4dda54fd964c009180002028e80004], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part163 : PLift (P 0x31f9dfde25bbfcfa54 13) :=
  ⟨verify_root (certifiedGroups_sound [g163_0, g163_1, g163_2, g163_3, g163_4, g163_5, g163_6, g163_7, g163_8]) 0x31f9dfde25bbfcfa54
    13
    0x7700751536099a01cc01c401ac60c06f006d006b18388d8b5cc0690e9019c5e406509944c0630061005f14b88df10174016c016488d131a40570055005300511a33091354ca1013c0134012c0124011c60dfb66d1376404500430041003f07b00f42651354c2232403b00390037003500331eb04c0311d92ec5b3e402f002d0237c802b00290027002505b80c0230a100843251352d59007c0074006c0064005c80e23005428401317100443251352db1003c0034002c0024001c1ecb336de3001476400315900046c45a38432
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g164_0 : CertifiedGroup := ⟨[
  0x8a26d4204d0045136a1c05118042d2b52310c020900020e6a51,
  0x268b20c86a4681345906435003d2e6590648d44709a952340400420a024ce851,
  0x1e4a503c91a07923419296ad4062d4452350c004a08404a0a41,
  0x88d1b004468d924e99e50340400000a42468a10,
  0x1098021346cf30490447900491e6012479c0509a36012b70250000080a424eaa11,
  0x491e68d0042d2b4e2400000808400e2a01,
  0x165092343d1e40080a1346cf20040509a3679124adbb70150800480a424caa10], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g164_1 : CertifiedGroup := ⟨[
  0x11a3c803c91b009431684248d1e50108085a0040509a3679804a1bb70350c00030a42206a11,
  0x111c5635294e340000020a02002810,
  0xe44d315110b455004513459426a1050972001144da86553a62d447159b54340c0261000a6eea41], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part164 : PLift (P 0x35cc026b0bca6eea51 12) :=
  ⟨verify_root (certifiedGroups_sound [g164_0, g164_1]) 0x35cc026b0bca6eea51 12
    0x130011000f15b0034002c002476c00717150c005071000c6240010a936df3 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g165_0 : CertifiedGroup := ⟨[
  0x1f6fdac40725898200927ac6a0f502401346dac6f9bc7118042d3a5630f40930018a0c6855,
  0x212149d226a22005a88d1a049e2109002d446092367d3a4f5a94f98d5634f400020b8248ec15,
  0x1f4b98641723682e47d0a4e9c268d2c4fd3054249401520988480c45,
  0xfd4266d2040da40a1206d00f5a0509994a5ba7204b40102018a4c8c10,
  0x92001666dbf619000fb84dd203d124f500493d63d064113c6a5a17204b4010202884c8c55], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g165_1 : CertifiedGroup := ⟨[
  0x7ac525281240166191b4fdc27004b4000200084c8445,
  0xc10b4490648d807dc2401247d80491f62d30619236fd8f5224b401000a8a448c54,
  0x589721e832249ea00927ac7a06d0e40124f58f4b9ac6190b4f1a3542434005208884cec45,
  0x6d0b4451648d0848da4699a02d1f4cd03681f4cd42715ba6fdb0522494090008c8420e44,
  0x248da1281246d007dc26c18085236113c4092088124012509b068d9f4f59e7024b001000aca060e14], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g165_2 : CertifiedGroup := ⟨[
  0x1698346c1208d00c10b4254566dbf6e249001000a4a000e14,
  0xc10b44900491f601247d8b4c1bf68d0f5004b001000a8a448814,
  0x493d63d0642d01e8b206d00653d6e9c56cdbc5224340800004a44ce44,
  0x493a4a13d40da2c81b40124f5ba6a18b4f1a34792c542434001308c846ce44,
  0x124b100ad2d6013e6793c4e0050a03800c004a005,
  0x3544900493566d2c4f19e4e0098201800c8468004,
  0x9a00fa5ac6a76c02079004ad2d40b20496a00114599b4b19e6f1be7000d8203800c84ea005], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g165_3 : CertifiedGroup := ⟨[
  0x3547d3d67902289a008003d1f4f59e6f9ad6e00e0a03000c04aa001,
  0x12401247dbf63d0769fa003c4f5924ad80635845004b8801800884ca015,
  0x7886a5699a01bb0cd374492b5099f4f5b5520470a82800c80c2414,
  0xf51f4f9444b54041ba669aa7a807ad020f50f4353e5112d701c5743164a82009c248e000,
  0x1aa3e9eb809920d500d5b24b13f715b05221a4251009c2428000,
  0x1f246a03008444f9404f51f41ea1e9f20c91f40204e9356fd997158d7231e4240009c24aa001], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g165_4 : CertifiedGroup := ⟨[
  0x269fb0083a47d004d004e9bf711a35030a4240008c04a8001,
  0xdd1f48d2c4e9354fd30522184a5100980480001,
  0x1e8f32c96a7c816400f4f59e6a10509ba001e4f5a8601356c1b2701060ad2300404ae001,
  0xf51e4a1804d5304e1060a90100400a4001,
  0x6ed4a001e401284b5bd6d53a700024a82300404aa001,
  0x354491b5158248da56800492b66d865119e42580cd354ad4563913303020a82800484ce244,
  0x15a36800492b66d9e619444e1020002800484ce044,
  0xf24683740334ddc56d5ab502040a828084004e240], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g165_5 : CertifiedGroup := ⟨[
  0x374f500cd374493d715ab4d53c522070a82808c80c2204,
  0x451e68d024a104699a0452840114a19e48db766d30702040892108480ae244,
  0xf4250045136a14566d304e2000012100480ae244,
  0x8d0f4013515914a13e66d325020408c0108480a8244,
  0x3d376cd00452842537715b046d325220008d2109080ae250,
  0xfa01e27ae03609ba248404c1374791241ba2483e403e701824793d67da37221f8813008c8042214,
  0x1f403c4f5c0649304dd235001b881100888042014,
  0x3545449284c13d4f1405221b001210048042244], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g165_6 : CertifiedGroup := ⟨[
  0x60a021a8926480249836a805696b04900ad2d6f9c46e9894a1bc5211542d390180042254,
  0x391346d304f10268da7686a06d13439004d1b4f18d501b06c9b552019c251801880c6054,
  0xb53b401b4c1bc50180c1406ed0608da06d006d30701bc645896e0198013800880e2214,
  0x4513401144d9b4c1bc4c0090012800080e2204,
  0x1344500451366d2b6e93c4e0114003800880e2204,
  0x7d2b4f94040fa6081b4c1204f140711895011d805180188080204], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g165_7 : CertifiedGroup := ⟨[
  0xa12d7012b4c9058805696b7ad4200927ad42002d4f5a86ad40711bc70113c04390088064054,
  0x493d6f1a8501324e013c04110088064004,
  0x1827a9e201e27ac1f403c4f5c06c1b264928425355401bc2d190188064210,
  0x1da569aa003b6d53f64d4566d285420cca4390148480001,
  0x3740334fd8d5158f46d3b5420c88c33014808a040,
  0x1158d4cd3241ba669aa8a95a01f300801158f4ddac6c9bd7220ecac1b004000a041,
  0x354fd00ad334d5456ddbb50208ca80b004000a041,
  0xa12b4d53b5150d5220cc240b0100002001], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part165 : PLift (P 0x35fcaf7b0bca6eee55 13) :=
  ⟨verify_root (certifiedGroups_sound [g165_0, g165_1, g165_2, g165_3, g165_4, g165_5, g165_6, g165_7]) 0x35fcaf7b0bca6eee55 13
    0x69006700650fb24c0630b1018422405f005d005b1f30164015c0154014c64dab50c051199013c7a4ab00c04d004b004914364c79011c0114010c010464e0378cb100fc00f400ec00e440de380d4916c0370035003320346c031002f002d16b00ac6e54300a452613144027002500230021001f1b900747a42350d9346909006c0064005c0054004c74d4300441c5636ed71003c0034002c002446c0072291ac00507166c00316900042a589
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g166_0 : CertifiedGroup := ⟨[
  0x5d254a5924790308ba0c8724a812401845d064c58e495bf699c25404c4020360cdc6c840,
  0x923698b4ac12401747d124a5a56793e7200c4020360ccc68040,
  0x591b4092288ba4ac3200b23681245117495864c580e99b465282fda64d1425604c4120360ced69050,
  0x1110b495174f929403a6510440284e98b511184693f715925430c40003204794c850,
  0x284e99240284e992461446c100400012001969010], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g166_1 : CertifiedGroup := ⟨[
  0x12495044190009274d4300124e9a86814466d80e92848192511182e10040001210bd69050,
  0x6d00e98c495a9603a66d194a0845010040003200ed69010,
  0x1d322800611a65dbf48926695445230c40002654dc20040,
  0x492040b23681246117495c46d10689d27c8344e90688620493446d3a6953e711c57230441000618bd4d040], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part166 : PLift (P 0x34c412036fcfd6da50 12) :=
  ⟨verify_root (certifiedGroups_sound [g166_0, g166_1]) 0x34c412036fcfd6da50 12
    0x1114a003c0034002c0024345fa4493368c0070f912c005109000c000488d19 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g167_0 : CertifiedGroup := ⟨[
  0xd25ac6a0082b40184791a4012b6b5c07001840028004d4ea001,
  0x36802001b479804adc06950e5001840028206cc84001,
  0x124611a495004d1b495b14fd80500080022a204d0c6001,
  0x1c8ea5acc256803ac1e401b479ab6392561929700000002a206dcce041,
  0x75805d186750e495864e000000202029cce041,
  0xb5a940923c94a001e4a1ad669004adc0700104022b206484e041,
  0x1d4352940fa2480348fa248f34ac1e47d1a4a12d2012b60254191247d2967917300000002b20eccea041], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g167_1 : CertifiedGroup := ⟨[
  0x4d1d40b2001a6b5a863580b596475172e00000021202ccea041,
  0x2d635294e0000002220880c2001,
  0x4a8da0081347502c80069ad6a18d602d6591d45cbb70000c0221202ccea041,
  0x4925419144a59e4e000000222064569040,
  0xda3c8ca5282d4a11940922881b40144b5a86659e6014469a54311d2012b700000002b206e5eb041,
  0xb58d465294e00000022200a1c3001,
  0x248f25282d401a4a192479804ad94500000002b206694a041,
  0x59064c5a54311d4e000002202024569040], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g167_2 : CertifiedGroup := ⟨[
  0x368ca6286a0510c4953140a20b51340144b58d4c5996e9807000040221202e5eb041,
  0x1150d4045455286252b4ed844491454240c022b004034a251,
  0x16b52a2a0491e425294092128f24a80035286b5c54551a6adc0722104022b2064a4e241,
  0x248f21294a07925400d4a12d71515469ab702000002b2064a4a241,
  0x8a808ad4a09500a12d6011a6adbb72200c022b206484a041,
  0xea62a22168aa4a82840ba3a96a1ea130e909400d4a13a455ad62d446694574340c02212024b4ea41], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g167_3 : CertifiedGroup := ⟨[
  0x80a235e94a0c8c20040711830a220610061406edaf6a5066311d72118812820025565a50,
  0xa518401841929701446312f50110810820005565040,
  0x446611d4890888ea448084cc2089010998501bb6bda972158812820465500a10,
  0x3b6252f6a502c9da002f501a945944631426752d74150812a2202456da10,
  0xf419124352040b2268321883a40134598646d8d481c47010040020212b5cb041,
  0x5906431004d164191b635196e00040020202a5cb040,
  0x9a3682d40184b5c4635206e9225010040020252b1c3010], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g167_4 : CertifiedGroup := ⟨[
  0xea4a8b20b5204e915515934894452300400206529680041,
  0x752d63505a9d203513459004d254e99b711b4509c55434041020202a5cf850,
  0x16a2ca038486a00da80c92408006d406492063522619267225400020456b542250,
  0x184042635456512d50254000204441142210,
  0x81ad6a18d499225220000021452d442250,
  0x1646d064a52049902c8da4094a0b500a51d4b5be7158d509af5424c000a3456d442240,
  0x1144d1540c25281846915515a26950308d28a82941900a54564d3e709a54312f72244000a264052a7841], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g167_5 : CertifiedGroup := ⟨[
  0x52845469154f9a54312f50204000a26404203041,
  0x308d28a82941900a54564d3e709a54312f52244000a264052a3041,
  0x79266250268325284544500a54564d426f99b6e24400002444d2a0241,
  0x4d114890528294611e509a66c2400000244412a0201,
  0xf24cc4a3084545509406a4481e50900499986a12d70244000216441263201,
  0xb580a12d715154f9894e204000216440243201,
  0x3ca13529321091e49901a91207942401266a1ad6814052250000236540343241], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g167_6 : CertifiedGroup := ⟨[
  0x8a88a014a8ac9a84c62008a26d4244802483252c1e4012479a860142699a0702440000365402e3241,
  0x35136192960920c84a04d0045136a180455be6e2040000344402e3241,
  0x1f28ac221280d51515406a4481e50900499a06a19950244000034542203211,
  0x5a862309024c8134951b40124799b41920499c2702440002065490c3240,
  0x5ac0228623692b7cc124611e40da3c81e4018479ad6a1a0699427004400021614d2e3240,
  0x9a3688a0350035186b5a04a1954e00000021210d2e3200], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g167_7 : CertifiedGroup := ⟨[
  0x8ac4a248da00f24cc4a4081151515400d461a240184251e60126681ad6a1c45430400023654d2e2211,
  0x50cda40c0e445022800a1996819b6ed93489265634081021652a0a7a50], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part167 : PLift (P 0x35cc12ab6feffefa51 13) :=
  ⟨verify_root (certifiedGroups_sound [g167_0, g167_1, g167_2, g167_3, g167_4, g167_5, g167_6, g167_7]) 0x35cc12ab6feffefa51 13
    0x630061005f005d003016c5240590057005520336c0530c10144013c80cd176d7b0134012c4ac6280a221c40490047004520376ce956c0430041003f003d14b5eddb1e403b00390037003500332134cda37ed8900c400bc00b400ac44d2b4ccb900a4009c0094008c88c5b0084325f33e401f001d0b968801b0019001700150b95eda37ce124240130011000d1db7cc00f000d1f3002c0024001c80c0051d1000c2240011414ce2384d19
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g168_0 : CertifiedGroup := ⟨[
  0x5a86a1e83a4312e4a93f602d6350f41722482e4310a4e9aa4fdc2665345404a41866040304b445,
  0x2a4c100a9346f13d6890f4190d5204b41146040900a841,
  0xb534631134e9003d2e65906416a268b203d16403a4f58d4b5b46a5a27000241166040048fc41,
  0x54972609120290d41520310e4892e6c1ba6e00041164040000fc41,
  0xf4b9964192a4c13f5000841146000048f041,
  0x149d30486a007a5cc322c8003d2e6598646d426fdaa5204b4004604084cb445], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g168_1 : CertifiedGroup := ⟨[
  0x68a23548921a81b4c144401b401b511b46492a635bf6893a5410b41924040b1c7800,
  0x65344034511a54a93f6312c401135410d0191424020c7811,
  0x852a5098d4042485194a988490a5482a40235098e4c1a56b99670040001442e024cf811,
  0xb916431257092a4e0400004424004cb001,
  0x2e689008523602148d8f4b9844cd9650100018400e024cf810,
  0xb20590c4d1c440214d10c60344850443d964b9bc72141010402a024cd811], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g168_2 : CertifiedGroup := ⟨[
  0x345113e40ca68862588254a901a9520310e495306cda24fd957214d019162402207810,
  0xcd044f1068834511255092a4fdac7014d019162402000810,
  0x9a5a9d2000f4b9966190269d203d16403a4f58d4b5a96f9a17000640076460068b041,
  0x5500b9be6e93d4e00640056040020a000,
  0x92449325c80449325cc008526635926e9aa5020040074460024b045,
  0x2e4a93f61625c95203500a50d4b5be6f5944e9a15220e40076420058b001,
  0x8489258972428084d0a00426852e6b1ba6f5145424a40052020034a455], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g168_3 : CertifiedGroup := ⟨[
  0xb1a54c18b4e1445210d109302481081800,
  0x3c6f500950c4d1ac4e184521031103020801c3810,
  0xb4493f49533403f635444004a9fb30c04a9fb00254fd98711b46a9a27410b1193424811c3810,
  0x68c00c1c466180f5c44000d13e7118c44d3c6b1b87210f119340081187810,
  0xfa3098366c0c44d0e41527a801887226d8366c4444d0c4f9342b138601025410e119142481187815], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g168_4 : CertifiedGroup := ⟨[
  0x264a9424030509a34212308184021509a36a5a66cd81094468d1f4b13e2191752345019164e81900850,
  0x4468d00f10061426a9b3699ba52145419044a81100850,
  0x4ca12548060a13468304021509944a9a66cd8645d2e54340419544e81900851,
  0x54801490a4694b66c294b54443905a9a2002d4d1c46010a6319370102019660e00085c11,
  0x1a202d234394464d004e102010400a00085c11,
  0x6882343944615218912002148d844a5b3699ae50104019564e00085810], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g168_5 : CertifiedGroup := ⟨[
  0x11104291a08800d1c46b5a96993d52106019264e00400c50,
  0x7a2ecb27ed520a9304fd1640184c1aa41ea3080c40144f5986a5b865db37010a119060001d8f810,
  0xb5294f91645d03e8ba05d005d1f6b1b06950642d2372204001326881c81c45,
  0x17401747dac68d064953050200001306881c81441,
  0x5d003d186352661923402561918412a188ba2c8005d1863125619266a9c272240000146881c8bc45,
  0x2d234990245d1850200000144881800c45], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g168_6 : CertifiedGroup := ⟨[
  0x174e13d4002e9c32c94b4cc2643d005d2c4e1be47d3d60384f99644cc4609065410e108326081c8a055,
  0x2d4a5344f99445d0529ea1e8ba3080f45d164fd003d176593e4a52d6d144629427614e118362081d8b410,
  0x1748d384f5005d3865902e8a2035003d17659bf6a9a66e00a100164880d8b001,
  0xf529401645d8c4b1386c002100120000d8b001,
  0xbb2cda208d1f4f5008d1f4f5974e1a94f9825204e110024880d8b005], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g168_7 : CertifiedGroup := ⟨[
  0x5a94a2e9ea05d0a4b50f4017431256192a4fdc26d1265404a11026688080b445,
  0x60c52888264a900c1a3400085a36a5a66cd8111a347d2c4f8bd72106019164e81105c10,
  0x3e7110e41a20034711984898c70104019160481105810,
  0x22a189520b101158e461306cda552300019146a81105400], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part168 : PLift (P 0x34f519766fabfcfc55 13) :=
  ⟨verify_root (certifiedGroups_sound [g168_0, g168_1, g168_2, g168_3, g168_4, g168_5, g168_6, g168_7]) 0x34f519766fabfcfc55 13
    0x164015c015404dc3014c0144013c013466c120883342c04b229012446859011c01147ee2260404300411c38887100fc048324c9113ac03d003b0039003713374dc3049e100d400cc00c41e9737ac9100bc00b400ac00a47c40270718add32a402500230021001f001d01378c2368cc9006c006426c01700150013001119b7ed33003c2a43336400d000b0009000700051e304c00309188c0010a14cd01
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g169_0 : CertifiedGroup := ⟨[
  0x509533684a06d09489006d09489a84a9bf6c13a5204940105044a405e04,
  0x36832128b20e91840184e9c26cd3f6313052049409020449401e44,
  0x12842429184cd3f609200b236dfb44802c8db1283c4012509984f59e6a18f7004b408010449449644,
  0x24a1374942049224cd0249121090a431336e9bf6e04a408010440049644,
  0x124f58643d334893c50003408000449448244,
  0x224f10946d1640da12803684a44dfb009236c4a0f10049426613d679ba6a1aa5204b400070449469644], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g169_1 : CertifiedGroup := ⟨[
  0x748622883a407a2c83236e130493a4a13d40da2c81b40124f5ba6a1844f19e7004b408010048569454,
  0x3a44900493a66d3f6a1044e00b400010008569010,
  0x124e92840da2c81b401246dba6a1bf625045000b408010008569254,
  0x920883210912419214cd8f4513d52242408000240148654,
  0x493a4a13d40da2c81b40124f5ba6a1844f1a14792c54243400130248569654,
  0xa10944902492a014384d8308d0b4e1304092088124012509b068da84f59e7024a101012a40144e14], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g169_2 : CertifiedGroup := ⟨[
  0x248220490049426c1a36793d4e24a001000a40140e14,
  0x182168120951240124958b4c1bf68d175004a101002a0094c814,
  0x19a46832169c204914419004945451426cd8f4f5975224250800284094ce44,
  0x384e90049426012509a84e9bd669234792c5424250013284484ce44,
  0x124012509a16793d40124a19842503084a708124012509a16a13d679ba7004a500012641849614,
  0x3091204818489008542649256fd974e04a100002601849014,
  0x1d2014274c9200286e9c26fd9a5004a508012004849610], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g169_3 : CertifiedGroup := ⟨[
  0x384e90049426012509a84e9bd669214792c54242500132244849654,
  0x109ba403c603c6253463d3d7004341001280c808a40,
  0x1a37080b40346e13a6f18250041510010804808e44,
  0x2d236090e4e191400b46d3c604a788002d23609174e18e645967204151001280cc2de44,
  0x3201d278c12229c218c074cda78941003a6f1824f4b45000351001280cc69044,
  0xf5bc4792a40124611a4f59e4092308d21280049426611a4f59e6a9b07204b001040e4d060e14], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g169_4 : CertifiedGroup := ⟨[
  0x2a6c182400089aa6c1bf70049001040e48000e14,
  0x1526099a2e8234393044500a93d6c107a823439114c1bc6e99e4e1825404b509060a45c2d004,
  0xf5174191248d3340ba34952248c20393a40124a99845d064cda54fdb07400a409062a4dc6d040,
  0x152608c200c21691a52d9b08d0b4793040234cd8b4a5044f1ba6e10254001509060e45848a54,
  0x1b43d3c659064cd04a8622c8ba0c806403a4f182445384319e6a9845400950806284cc69054], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g169_5 : CertifiedGroup := ⟨[
  0x621c88a2c8120018469976950348c22e800611a65d8c495aa6fd895200950804200dc6da44,
  0x78c32001846997609384398b5000150000200dc6c844,
  0x8d336e1008d3366d0f4f1964190b52001508002c48c49a44,
  0x66a1200386f1ba6e041508010004848600,
  0x8a748620953a43100493a46d256cd80451a4e9a83093f7004950801200cc69600,
  0x6d3a625114fd254e00950800200cc20200,
  0xe9284f5184690348c20693d400308d32ec6270c13003a6a1bc46c897004350001200dc69644], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g169_6 : CertifiedGroup := ⟨[
  0x2c81a46100611a6312565d8049286611a4e8894e00040001200dc69244,
  0x1427488a349fa00da00da74c622292b7ec284491a4f4897004b50001200cc69600], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part169 : PLift (P 0x34f599176fcfd6de54 13) :=
  ⟨verify_root (certifiedGroups_sound [g169_0, g169_1, g169_2, g169_3, g169_4, g169_5, g169_6]) 0x34f599176fcfd6de54 13
    0x134012c01243cd33548047004500431e954d82010400fc00f444d8300ec4240391e900dc84403505100cc00c474d414cdbb00bc00b400ac7a402909188cf2589f1009c0094008c008434d33549bb28401f001d001b001900171d334d636ecf90054004c0044003c003442d6354dbb32400b00090007000518354c0030710004225bb4c901
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g170_0 : CertifiedGroup := ⟨[
  0xe90c4fd2a4dd0249527a9d26a83f4ed12402b4a53d6e9356ddc27204aca00e040004b445,
  0x9284cf25494200f284d5a24803ca131e80f402b50980479ad6a1b4700400b02f044004a645,
  0x1091e4a52d4ad354e0400a02e0440000241,
  0x49424012425226dda84a935500400b0250400043605,
  0x1e4a52d4037479114c1b56f102501410a92200414a0005,
  0xdd164893040164c19346d424ed86500418a10a0409480045,
  0x8a60c122ca22788294b52b4d505295a368294590059306191b711bc6251e721418a12a04494a0245], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g170_1 : CertifiedGroup := ⟨[
  0x1b4cd4240da44842429184cdb76c135501400a92004090a0605,
  0xf13d7010b449224a53552053c2002040b0c0841,
  0x268db848026a8424613d4010268da76800493d6f18f48986701aa5205bc200404094c8c45,
  0xb20c8da01d3003a64d9b6893c70043c200004084c8444,
  0x1b4f122501304a900c19b5090789121090a461304fd2a6e9b572059c210e040b400444,
  0x791640b2007a7acf350d6a0f5284a91e40f22c816400f4f59e6a1ad511c0701120b02700424ab001,
  0x793d601284d52a4e1020a00500400a3001], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g170_2 : CertifiedGroup := ⟨[
  0x35284d5304a93a501004b125000000b001,
  0x1144d1b5113a41ba6a9d2009b00124d5894ddbb66da270140ca00004094ea205,
  0x6d09489006d16489c46e140880000409480205,
  0x74d4300134013a635287099b500404000104084eb245,
  0x61ba711024892852100c200104014aa205,
  0x2289b50801a89b04d0035136a5ad6bd824893c52041001a704480aba44,
  0x3d0640114a1aa4c1894791b50040001870448029a40,
  0x1a89b04d0035136a5ad609224f12f52041000a704480ab244], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g170_3 : CertifiedGroup := ⟨[
  0xa100a5ab4b5ba4142014b5696b06d284028600d4192966d2b6bdc0711a254110431af040a023845,
  0x45284012d4ad2f4d54052010021af000a023041,
  0x249eb5081b40124f5a8601446a940501124a0050008069845,
  0x3d4a100492966d2b60920c9ea01427ac00b53d6a1ab601c46e1020a02f0008069045,
  0x248327a80509eb002d4f5a86ad806c0020002f0008069045,
  0xb53d601284ad354e1020a02b0008060005,
  0x284bd2b4d500a930602a4c1a84d5924ddc0500100a1af0000049841], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g170_4 : CertifiedGroup := ⟨[
  0x1830183509ab80892016b509d2016b5082840294b5af6090f501c46f13d74113c31af000b048844,
  0xd4b5284ad01a9425a80d4a1124a93f6ed995000ac08ad0003043200,
  0x2b402a4c1c0635124a13c50011409ad0003042a00,
  0x45136a19b40284bd89417a50800a12f6459366dab6e000009ad00090e7a00,
  0x1144da866d2a4c0000082500080e3200,
  0x1144da8619a2680045136a1aa6c19b4e0000092d000a0e7a00,
  0x1a8925480d400d4f5ad6ad3c6a13a5000b400ad00090e3200], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part170 : PLift (P 0x35bcb9af444b7efe45 13) :=
  ⟨verify_root (certifiedGroups_sound [g170_0, g170_1, g170_2, g170_3, g170_4]) 0x35bcb9af444b7efe45 13
    0x11c0114010c010480ddb00fc7a403d0a16ad1200ec00e400dc00d400cc80d7b00c4605e3128f300bc00b478c9900ac00a4009c88e032c402500230021001f14360d537e401d001b001917b78c121440170015001318300445646b66400f000d000b19900241460318871001c0014000c7ad7b0004664ca28533
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g171_0 : CertifiedGroup := ⟨[
  0x2c4dd9248502490a3c96200aa8ac4a07921401e485804adad6f9a8702040a839024024a245,
  0xcd456dd124ad354e2040a8280240042204,
  0xcd37400d455456a13564932502000ac21020024a241,
  0x1151544d0c4d5003d3765906406a269aa000f4dd96619216c9bb70200ca41046006cb041,
  0xc9214dd0089264dd8c4e9356e0004a410460020b041,
  0x6490a6e8008526635ba4d592502004a410460024a045,
  0x493766d224993c4e93552203ca00046081c3040,
  0x6e8f242cda06d2147937410a6e8f20037515896451b6d5a8702020a00102486e9245], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g171_1 : CertifiedGroup := ⟨[
  0x124f580493d67921601284e2020000102482e1205,
  0x8a892508aa049284d500a135515b76c989502004b4010200249245,
  0x1246d224993540da2c81b40124f5b56a18368b206d00493d6d5a8679326a989522020240f4648469244,
  0x15a5a801a9eb2a80d401144d9666d2a6a1a2500060002f04086eb200,
  0x5283218801e9eb000f4f5a86b58260294ad864f5122c0020002f0008469045,
  0x2b46d00ad2d601286a0000002f0008400045,
  0xb501e801e94b5ac122cc284a90f4f5122c0020002f0008469044], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g171_2 : CertifiedGroup := ⟨[
  0x268da03500353d6b5a86ad004e0020002900080e3245,
  0x10a00f242deb00f242c21401e485bd6b5ab60128502020002d02482e3205,
  0x7921649004c900c94562528410a3c932001e485804c9a86b5b5702040a4234640243241,
  0xc945625284dd124e200084014640042240,
  0x2289b36912009a36c6a001246d894dda2699a84a935542000b02546083e3205,
  0x1e4b53e4a100dd2c479286d53a6f5145200e4ac33004010a001,
  0x1ba0dd0c451264e9356fd2a5200a4a416400058b001], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g171_3 : CertifiedGroup := ⟨[
  0x354dd144006adbb7ec3d4793a408a26802000f4513d679af6d1a67000a4b49040405aa001,
  0x3d144f59e6bd344e0024148000405aa001,
  0x1e4f9344b52f500044b0a04040580000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part171 : PLift (P 0x24fcbcbf46c87eb655 13) :=
  ⟨verify_root (certifiedGroups_sound [g171_0, g171_1, g171_2, g171_3]) 0x24fcbcbf46c87eb655 13
    0x31002f002d15350c02b19900a43e50a009c0094008c56c021001f001d001b00190f342d33005c8a5a300546e5e35ec0130011000f19378d5258400d000b000900070db7ed53664005000300011937aca23e423
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g172_0 : CertifiedGroup := ⟨[
  0xa12a40264a12a6252f4f1965424d000974440442240,
  0x1e40136893c699064ad2f542454008864404c3240,
  0xa1804f1094bd2652041400916000461241,
  0x9a2c8026caa50a2b448224312549904a88a26a1204d1140136a1a2455456e9bf742494009164006e3241,
  0x623c8004da86553c6012f522414008120402e3241,
  0x7488a1889a58952079000b33cd435e81e4a100414a001e6a1804adaf6f9bc7400d4009f60404eb041,
  0x2e8ea188114890c4e107088a00114313864da26f182700411000124608ab644], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g172_1 : CertifiedGroup := ⟨[
  0x44862708004d22631386f1824e04110000046088b604,
  0x2943113400f45da9475426292d500411002320208ab600,
  0xea0950c4451747542515aa522400000520208a9644,
  0x622e8ea54805296b189c200f2189c3001e431386a5ad6f1a64bd825400d100b760608ab044,
  0x29422a228aa7cd5a5e804c9530480245501152b4553e6b5914e9bc72205400be6420220445,
  0x11475254b12a50200400346020020441,
  0xad154f9bc6b53a5224d400ac4400200405,
  0x3c4e911431384062229520452b431384011431386a9024f1af699805400d500bf6020023045], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g172_2 : CertifiedGroup := ⟨[
  0x124a1804b1044253a50200400112421043215,
  0x2eceb04c3a43528414274800a18f68982601d5098c494987004040001262184b615,
  0x3a64900311d45dc26e040400012020849610,
  0x12a58a128ac0055256012c6e98c50240400116420a01605,
  0x185119a401264222309124c814401044018511a2515156699d70304000024665320251,
  0x1441100614467522669264e300000004665120250,
  0x7538661225152b4e204100090421002215,
  0x1e802e9c33cc12079284010148f20890035226a18f609986e04010009066180a615], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g172_3 : CertifiedGroup := ⟨[
  0x174290f5099d6c04010009002080a610,
  0x6a309120610085426798f499a84e240000014641a0a211,
  0xf40921e8ba3cc1744902e83845d02475a2661a65004410008466184a214,
  0x7a509f25a8070d5a00802402a409386199e49980e12b4b5a251489722041002f444024a645,
  0xba048f27c81747502e81205500adc5675be7119a4b538543451002c4664a00615,
  0x4a862229c30e10049426a13d65121679004693e56347100052244361615], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part172 : PLift (P 0x34f500bf666dfeb655 13) :=
  ⟨verify_root (certifiedGroups_sound [g172_0, g172_1, g172_2, g172_3]) 0x34f500bf666dfeb655 13
    0xe400dc00d400cc00c400bc00b44cc02b0a95acd328deb00a4009c56dc2189295ec02500230021133007c2a4a3349527e401d001b001900171c318e2326401500130011000f000d1534cd7b88cb1002c0024001c00143c553000c52400107988cd9
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g173_0 : CertifiedGroup := ⟨[
  0x101016a0208d2c411326f19e52151804920a40002a10,
  0x54c223c9920c140411a00426c1bf6cd81099e4a92f2993b7205980d964e40000a10,
  0x306893c5012650059001864c00000800,
  0xa9304f14041826e84a0dd00a92f509c06edb27215d885940400002a10,
  0x4291a66804699b168926ec220492f47901887204900492f7099e701b74953b72051c88802e400c7a10,
  0x2f679000136bda26f1c050051000802c400c7a00,
  0x952f417a00136bdbc7014472151c008020000c7a10], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g173_1 : CertifiedGroup := ⟨[
  0xfdb54011341f20c8f256816419134a900ad354dd914792f631a57200c0a88d28404e3041,
  0x8a3c9420453540284d59e4ddaa700040a80508404e1041,
  0x4d2a4cd00491e6a1234ad3c60135520090a80d28400e3001,
  0x115966452842d3c404264d01887204900492f7099e619256012b4ed40762518009928406e7a51,
  0x3c91a001e68da842d3c6012b542410001928402e7a01,
  0x42479374312549900452542537608a4aa1204525401149537709c56c9b5722400a40164406e3241], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g173_2 : CertifiedGroup := ⟨[
  0x8916499004da2401345922699a8702000000144406e3241,
  0x8ad53669aa022b549926680469330990055326d5b362d3c7019356359c2c054c006c0841,
  0x46a1300963748046a13009aa011a84d320023509804c9b56edb370340c2c104c00621841,
  0xc93b63135515114e200c24104400421840,
  0x5509403b4c9424dd456cd3570340cac104400200241,
  0x451643904687208d0e44535709b24dd3b521408a4044800465a41,
  0x45625b5402369900045625b26d5c062d11543104a4144c406e0a01], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g173_3 : CertifiedGroup := ⟨[
  0x249ba0550022b6ec9364c02289b448124dd00491e60123699a84e93c62d3556201cac016c402e3a41], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part173 : PLift (P 0x35dcad9f6e406efa51 13) :=
  ⟨verify_root (certifiedGroups_sound [g173_0, g173_1, g173_2, g173_3]) 0x35dcad9f6e406efa51 13
    0x290027002500230021001f09b1cdfb4ac01d06960c01b00191db54a025e401700151937c40130011000f1db64c2242400d000b00091ab4cd5a524007000500031bb00047c4332c879
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g174_0 : CertifiedGroup := ⟨[
  0x455090a511406a52d52350804a20a00000c54,
  0x15280a137684050944403068940411a00426c1bf6cd3b619a67435880da64e00000c54,
  0x1f264800a9b0699445018252314005a44e00000c14,
  0x30711404f1024252654319881a44000080a14,
  0x80d52002f501c564d8a5221c881b40a40080400,
  0x5a8ac22002f7018002a6c1ac6dd9e4093c7421d881b40a40080e14,
  0xa9b0679024f14052059001a40840080e04,
  0x114250c4952a4ddbb4030625374190549820c81140294b5af675446090c4e1c074118989a6202002da54], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g174_1 : CertifiedGroup := ⟨[
  0x2342d2563930412a189520c80f41923412a0950c4a945709b06b13f72258901142a0000dc54,
  0x76c424ed25439406192350050900002a0000dc54,
  0x25411386450c4bd0011114e18029024e1ad4450c4bdbe72044980b42800029454,
  0x62549620a900952a6edc270040800342800029454,
  0x1093b49506431374792f52040980a02860009454,
  0x84a2b1c88a02d024042431255158e445ac4c1377424088134282002de54,
  0x3923412a0950c4a9c2675305204000124282002de44], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g174_2 : CertifiedGroup := ⟨[
  0x3043900a9306314261925402f62904685a1c80a431002d2363930645824e1c472140981a6280002de44,
  0x2131c9da000b48d824e18e4452d70040900a0280002de44,
  0x5e9f34a86222a120b53e43900bd2d4f98a4450c509c472144905a6200002dc00,
  0xdd2a43145645254e13254204184042860029a44,
  0x5a9927cd7a00294b5a24992f511c06032669524299258411489444992a501303011400db64600024450,
  0x4530699447010e4e11400d324000024050], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part174 : PLift (P 0x35d98db76e608afe54 13) :=
  ⟨verify_root (certifiedGroups_sound [g174_0, g174_1, g174_2]) 0x35d98db76e608afe54 13
    0xa4009c18c1270802500230021001f1333ce030074006c64df90064005c00543cd9342401300111936e999003c4c9112ec00d000b000921164c007111229410014000c00047c4eb26869
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g175_0 : CertifiedGroup := ⟨[
  0x2a400b48d8e4c182412a1895208d008d426958e4c19d4fd9152049109052a20225c14,
  0x23611254753850041100002a20205814,
  0xb48d8e40901480109a5639bf6c1115204d101052800225c04,
  0x310e489384951d50101098d4ed1d411a089d200235098e501bb475256cdb574151d28a02e20007850,
  0xbd4267540511ad52151d00a02020007810,
  0x40631354992d4e13c54115528a04a20007000,
  0x4a8aa70cea1888a1093b4311d4ad00ad154e19d431114b5be720459202d2020223444,
  0xe10c4450029114e10c475aa700411002d2020023444], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g175_1 : CertifiedGroup := ⟨[
  0x951d4e10c44505a862045254311d4edab4f9b2520059242d6020023044,
  0x2d234f1404b501090a4fda14b523403c70107880109bf685a34b5b26d5915615dc252c4a00222c14,
  0x310e45530501808d426390548046a131c9837ed2a76c2343938409404c10a300589010c2a00207c14,
  0x2b4e14043900fd80ad0b4e1c0439a36e058900080a00205c14,
  0x235098e501a54ed2b50050900082a00207814,
  0x3068d00953062d23439114e1c0520581012c2800027c44], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g175_2 : CertifiedGroup := ⟨[
  0x1691b1c96a000a485a34b5a64d58244538541041292c4a00227c14,
  0x80cea76c5a0e93c4ad2d41526092a3a82d4f100a9306951d501b8631916d51556119d29ad2020227810], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part175 : PLift (P 0x35dd2dbf6e20227c55 13) :=
  ⟨verify_root (certifiedGroups_sound [g175_0, g175_1, g175_2]) 0x35dd2dbf6e20227c55 13
    0x7c0074006c0064005c005466dab64ceb004c504011000f000d19380d7900c00b0009000713356d490014000c00046ad9300961 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g176_0 : CertifiedGroup := ⟨[
  0x7495a2494a4c80529ba4c9aa74c3e4c907c9620a52d499354e9b86099e720045ac3b404004a045,
  0x386093747932500001a401404004a045,
  0xb13a6dd2a4093547938520045a4bc4040000005,
  0xbd9e4a12d41120c982011b168044c0089aa6c1a8711a67210408da74c40002e40,
  0x6083048944625287010408d870400002a00,
  0x792862d124dd325220408c050840040a44,
  0x4693252c225685a0c1024b106082342d00a9b0609266ddb8722001811e4c00242c15,
  0x11515402a601024e1b0502001810c0800242c05], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g176_1 : CertifiedGroup := ⟨[
  0x374293040304032715b7701b8522105851a4400200405,
  0x22302232aa2b1285a7a82a425002d2363930511804790244538763061a1050840265e15,
  0xf50b4f9804251e4093854006181040840245a15,
  0x449326ec12129aa7081e409384252641ba079011589449b26a1356f5b0563021a5814440263645,
  0x8da6511008d80400115896c9b56a18b4ad3d563060a58b4c40202a41,
  0xb48d82479004b5018812609ba128454550942d002d236dd1e409306c9b5723040a5284c40201e05,
  0xb479264ad4450104080084c40001a04], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g176_2 : CertifiedGroup := ⟨[
  0xa502a80115be711ad6ad09523040a42a4440200645,
  0x17b04802002f609004f9c46b53d54306025a84c00200c05,
  0x1120493200f24cd5a5ac4a70823479264a5008d26602249929625386b5ab42d3d742021802f4c40263a05], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part176 : PLift (P 0x3165adbf4e4026fe55 13) :=
  ⟨verify_root (certifiedGroups_sound [g176_0, g176_1, g176_2]) 0x3165adbf4e4026fe55 13
    0x231aa0084007c0074006c22c7370c019091005c546030054004c74d610044003c003474deb6a999002c0024001c04e037a8790014000c000446deb08909
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g177_0 : CertifiedGroup := ⟨[
  0x6085a3e812009250d520a911400c43911695b06fd80425355420e1210520a0165a15,
  0x2d23609374025509a3404243125515b76fd914d5305424c1a10028e0821e05,
  0x2930609374025509a1402550930515b76fd914d52a5424c1a1042260920615,
  0x92088124012509b068d8248220490049426c1a36a1356e040121010a00948e14,
  0x49044012509a148da84c040100010a00140e14,
  0x4243d144f9174e044121000000908c10,
  0x3042d09515b744935502400a1000a20940a11,
  0xc1824dd0109a140424c1456a1376fdb5522481a1012260800615], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g177_1 : CertifiedGroup := ⟨[
  0x3042d2347d3745d02ea12428a23a800c1426493745d2367da572040081042aa0b4d815,
  0x2148d804111d47d0250000081040aa0b00815,
  0x234f50a405a46801691b1c88b049c31092347d284f5122e042100052880065e04,
  0xa911400c43911695894c000000052080065a04], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part177 : PLift (P 0x34e5ad052ae4b6de55 13) :=
  ⟨verify_root (certifiedGroups_sound [g177_0, g177_1]) 0x34e5ad052ae4b6de55 13
    0x5c00543cc02608d2004c00447ec00f000d000b000900071bb3cdeb3ec005061000c1c40010a934d93 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g178_0 : CertifiedGroup := ⟨[
  0x6a248fa649aa0b52f4c900ad2d602b4b5a64e9804d59e4f59a5400eca4ac40c404a005,
  0x62669524c9aa0d50d47d1d40124dd17495864a9336c93b74000cac2460a484b045,
  0x334a52b4dd38415a668374a9024691e4e1bd69935540061a82e60c4043005,
  0x1e8127c96a7a80569aa6ed2a0b500ad2d6013563138603e6093d45d0f2799a520069a02c206484b045,
  0x2495a00386091d6f586500029a008202084a045,
  0x1aa5a9ea00924a9db0490f4f49741937479af520029a8a8206084b044], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g178_1 : CertifiedGroup := ⟨[
  0x3a499334a935403769906e8f2549426a8354a11e401e4a18f4f92d6bd32669bd7400e4aca740e480b001,
  0x70cf25a99210900ad42679284e9ad401264d59a5604cda4296064800415], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part178 : PLift (P 0x4edacaf68e496b455 13) :=
  ⟨verify_root (certifiedGroups_sound [g178_0, g178_1]) 0x4edacaf68e496b455 13 0xf000d000b0009000717b64c0051d1000c7e400114108ca3
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g179_0 : CertifiedGroup := ⟨[
  0x54d83008f20bd0c5151d4b503a86203900a99e4ddb06d5b2723040a5a54860805001,
  0x2a699374c135503000a1254800005001,
  0x549832e82f4b500a930601356c98c47940521144a5a44860805001,
  0x17a18a2a3a96a01ba8ac624a837479254037515a54312f6adb56c93b543048a5ad6860805001,
  0x3925499374c135523000a1256800005001,
  0x1e401005d1e4f9c46032515b7422a2a800c9456ddb56ada56e3040a42c6440a00005,
  0x449320032515b76d5a54c3000a4006440a00005,
  0x89374990089264dda54adb54e2040a02c6440200005], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g179_1 : CertifiedGroup := ⟨[
  0x324dd456a93049535502000a5246400a04011,
  0x154ad404b50609ba449327e832515154b50115154c9ad4ad406edb57231cca5284440200015,
  0x953060254c1a6511804e1404390b5411c925286000804815,
  0x3a40406014468d30501184a1200860801001,
  0x75446c12a41ba3c952509aa0a93047928401e4a18079286a93063d44701bd7211a4a1a5086090b001,
  0x174754443d3041d26a86a0017475c46c1bf7011a4a121002090e000,
  0x7500792863d2347d3d7012d52212000a108e090f001,
  0x1e8ea7aa02003a6dd944f51f51598542124a00048a190f000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g179_2 : CertifiedGroup := ⟨[
  0x5d44679184991a4192009826a8174c100dd304d5b26691e67d23721040ada648e5800001,
  0x3c8d25a81e4a52d40374791a4c1b566126701040ad224065800001,
  0xdd2a4691e499184d53d520060a82640c5001001,
  0x45455094ad3b401e48d804ad00753865507080203d005d38679a3609bd6b58b52242900292860a4ea05,
  0x12515154ad08a95a2a81e40454552b6e1896b53d70202900292060a4a205,
  0x8d1e4e10079236a12d4f58042d2b52242100292840246a05], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g179_3 : CertifiedGroup := ⟨[
  0x15a007a2e84a3cdeb0792b4e101e81243d17479bd62d23511407415290008286094ea14,
  0x22a2a95b1296a34992708084c023492a5681e4ad00552b6692d62538511c0763509042a2064b00255,
  0xd48903ca12009330350b47d08486a0790079426a9a663db06e2400018c4cc020aa01,
  0x3500401e48d8f4998b4c000000804cc020aa01,
  0x2123c93202d00a942679266c1924e2400018c4cc0040a04,
  0x224dd0949906e8424037509c567d924adb5502400a02c44c0242205], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g179_4 : CertifiedGroup := ⟨[
  0x15244a2a09901151547d8b635b044935522400a1244c8034aa01,
  0x2d124c11a40d2014a5ad7b04805ea1324809402a509924c19a679a670240001a64ce4040a44,
  0xa94269906449304e240001064c80040844,
  0x212668926e9520dd00dd9f5099a515bb522408882444a4040244,
  0x8937425384f503c84a5a81249537400d4752d601426edab700429802c2460043205,
  0x75224e1007522409386f5aa4e042100242460041204,
  0x92848f25692a075224ad3840ea449c20038689ab6f5c470142980082460843204], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g179_5 : CertifiedGroup := ⟨[
  0x1d4b500351d4b5bb6ad3546922521029202c2424043200,
  0x8ac5a0132468020485b60c234992b40454551f62d0099234010242db0669c4723400292e4c84200845,
  0x1f515ab40424a5456ad124cdb5522400282e4484240005,
  0x3ea2b001547d8b6c19a4753554240029244ca4340841,
  0x7d154250b4393a40454551f625384f50189320082640454551f62d9d6ed0e501ab7425ad00084ce0305a05,
  0x79236990242d0e4e1405225a100004ce0005a04], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g179_6 : CertifiedGroup := ⟨[
  0x6e9aa60803ca230c817419005d446691e6c1b85018b4392656158da90a40e4844841,
  0xe10c401f509b3515b54dd0449320c84a16842431007d426cd456d5374ed8e501ab56350da80844e0945a40,
  0x449326ec4a01ba8ac4a075224037479426998c6399a502400880444e4245a01,
  0x124a980492a68933699374e0400880444e0045a00,
  0x175159f6250b4391a502000000444e4a05a41,
  0xa980492a689375158946935523400a8044484245a01,
  0x1124c9bb1884a022b00456dd89449bb6693554240da80044e4241241], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g179_7 : CertifiedGroup := ⟨[
  0x89374992a469094d50069446750041aa349ba05d0640175119a479a36998b4c140741104a9064ce4b00a41,
  0xea70caa009ea00284b5bb62503a96a000d4a1ad6ed95515ab702029802d2060243205,
  0x35284b5955153b4e200880212020242205,
  0x569da0a10d401e4e1ab4f5ad6011f5000a9802920e0042005,
  0x374251447d45405a3e82f451094491e4ddbd7220a880a408e0140a04,
  0x2a8ea4a9da7e8a2095174fd3b41fa003d6ad80675a342d1f7400a9800c28a0b4b805], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part179 : PLift (P 0x35edadaf6ce5b6fe55 14) :=
  ⟨verify_root (certifiedGroups_sound [g179_0, g179_1, g179_2, g179_3, g179_4, g179_5, g179_6, g179_7]) 0x35edadaf6ce5b6fe55 14
    0x6b006900670065006317b28dab34c0611c2017c0174016c0164015c6addb80d8301545240531194ac051004f1ab349690134012c01243aa037ac69011c0114010c01046acd34ce025e403f003d003b2237aa032e87900e400dc00d400cc00c424e2380deb3494130c02f002d002b0029002720364cd33edf10094008c00847ae03007c0074006c0064005c1c53330cd384c510054004c0044003c0034002c5ee0370c6312c00900072038440050003000120384c5134889
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root71 : P (rootMask 71) 14 := by
  change P 0x35fdffffeffffefe55 14
  exact (P_step' 0x35fdffffeffffefe55 39 13 part163.down (P_step' 0x35fdffff6ffffefe55 28 13 (P_step' 0x35fcef7b0bca6eee55 54 12
    part164.down part165.down) (P_step' 0x35fdffff6feffefe55 54 13 (P_step' 0x35cc12eb6feffefa51 46 12 part166.down part167.down)
    (P_step' 0x35fdbfff6feffefe55 49 13 part168.down (P_step' 0x35fdbdff6feffefe55 46 13 part169.down (P_step' 0x35fdbdbf6feffefe55
    32 13 part170.down (P_step' 0x35fdbdbf6eeffefe55 25 13 part171.down (P_step' 0x35fdbdbf6eedfefe55 52 13 part172.down (P_step'
    0x35fdadbf6eedfefe55 27 13 part173.down (P_step' 0x35fdadbf6ee5fefe55 22 13 part174.down (P_step' 0x35fdadbf6ee5befe55 19 13
    part175.down (P_step' 0x35fdadbf6ee5b6fe55 60 13 part176.down (P_step' 0x35edadbf6ee5b6fe55 44 13 part177.down (P_step'
    0x35edadaf6ee5b6fe55 33 13 part178.down part179.down))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g180_0 : CertifiedGroup := ⟨[
  0x352862d2d46905e83a1a96a005a1ac2a035001d0d6bd9249da0689ab52000200a985a4046ae3,
  0x409125ac1a0a800a8fa46cd20bd0348100151f48d9a4a192635ab52000200a98da405602b,
  0x16a1691a0a12d42d00a12d62d094819e6992b52000200a949e4056a40,
  0x4c82647900792660d236e59a4e000200804dc4002a2a,
  0xc8823e80129130282a4ec0644123479262032208064252249daf2c00000080ccc0010a6a,
  0x192f689274a00000080c400010868,
  0x94bd81479174c0000008048c080222a,
  0x7d0548d3965d1a4e000200824c84802828], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g180_1 : CertifiedGroup := ⟨[
  0x8d264112408234020489a662dad600b425204898549ca95000000022cde4010a6a,
  0x1e485234e503a91a001e485a3605396f98002f6999d6889a5052d54034200a04e64404b3a,
  0x1649d03a80b4251249d9f4f9c050014000208ca0450b0a,
  0x808b23a800c84b001d7019669daf50010000a0c020540b5a,
  0x7510401d4212d68585a8f2808490210b48d0208a20010501a36191e6499f70010000a08ae0550b52,
  0x124511e4852f4e010000a00a60550000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g180_2 : CertifiedGroup := ⟨[
  0xf923405a00ea169f346d6b001d6f98549c965000400020cce0410a6a,
  0x5e81d4152347d3e60f22897a42800792168d8147d3e705ad52034000a04ae014c32a,
  0x890a5097a08d0b4011e402f60214bd844011e7059170030000810e60126a19,
  0x1d0840074211d705a34c020000010860102193,
  0x39416010b400745188420202100154062d8d6a1802d1d61541438956e030000010860306bb3,
  0x284a2a80440074211d685c16c030000010260200393,
  0x7541445007541651084bd874e0300008100201261a2], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g180_3 : CertifiedGroup := ⟨[
  0x3c8a24297a001e501a36051f4f9a850014000814ae010232a,
  0x4084a3c81e400d489a0619296c000000030740012259,
  0xa5014006441296853e6c00400003030001025b,
  0x1125293a01d1549d00e842021002129641a16f980892861d0840c8d6e0040000387002123db,
  0xa50142100880088f252d0b7cc044851e4a5262c00400002464020039b,
  0x992047900c86a07900191e6f9a1641924e00400021c34005234a,
  0x1167903c85a04d2242d064a5ab68140520302000a0d404b0a49,
  0x4a3c902079004013489a06ada84e020200090740480219], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g180_4 : CertifiedGroup := ⟨[
  0x3ca0b4288207900352268182090a079003522681926ada96e0202000a07404da211,
  0x134ada2435204c0002000807404ca000,
  0x14a001e6a1804ad84500300000b00404ea051,
  0x2b415a4494a0697b0852340d00390b401236ad9150593520302008a0e004ae819,
  0xd449205018088420006435a0649994bd802d13615205010e2e0300008001020c6b7a,
  0x13481404013505884652f6c0300008001020c6122,
  0x4d20501004d07481994bd954e010000800102280bba,
  0xa58540074bd884551150593500300008200002a69b8], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g180_5 : CertifiedGroup := ⟨[
  0x1a90280800190d681994bd9b49d2952010000a3812a002b7a,
  0x3ca0346c0a01910501080808400650190635a760064799048d212a59650010200038a42452b72,
  0x84a59040421a800191e6a590649801d0844dc1444a34e0200000308420f21d3,
  0x454160104414a0c85a02d0019104a592701a36e030000030802074a53,
  0x840055018b620202100154062d8d649954e0100000008022e2bb3,
  0x7202100150e62d93655414e030000000802284bb3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g180_6 : CertifiedGroup := ⟨[
  0x4d0039137018540104658842020210019406418d64980411361541438a96e0300000200022d6bf2,
  0xe5058b419134c0300000000000d68d0,
  0x13415234450328f20280844d026800c8f342d1b20e0b02100194069d9044d0d2e030000018a420b6362,
  0x1d08400447929705a34c020000030842002193,
  0x39416150b402a1684a101010800aa0316c6b50cab02d0011196a5416251e2e030000030842206bb3,
  0x1e501a3605284c010000010a42002322], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g180_7 : CertifiedGroup := ⟨[
  0x9d00591049db9616a1090a021001d084452d685ab70593520302002a82006ba1d1,
  0x3913615274410268b22093a009a2cc6a00114051e659a86bdb966d4054010200ab804a4fe0a2], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part180 : PLift (P 0xb4a00abcfffffebfb 13) :=
  ⟨verify_root (certifiedGroups_sound [g180_0, g180_1, g180_2, g180_3, g180_4, g180_5, g180_6, g180_7]) 0xb4a00abcfffffebfb 13
    0x194018c0184017c01744255b016c0164015c4ec055089014c5040510f1013c4255b01341e4db38df3012c0124011c0114010c52d3b36d5b444041003f003d003b03300e4224ca5ec03707136d3100d400cc00c400bc3c402d13124d5b3297a28402b00290027002500231093edf300844c55b5a8d1007c0074006c00647cc01711100540a47b52c0130892e4011000f000d000b00090bb52c00714124c7b001400400303900042a602305da
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g181_0 : CertifiedGroup := ⟨[
  0x1a91a50c1e5010140421a80d4006479c068d906e59650010200018a42452b72,
  0x454161d02083201d001d1170593601a34e0200000108420f21d3,
  0x8a82c220450049287018b48d804e030000010802074a53,
  0x2d13400b44d8549dc14c0300000080000a0ae3,
  0x135058442d274c0300000080020c2a11,
  0x3a32c9a1080840055018b620202100154062d8d649a86e0300000180020e2bb3,
  0x13400e44dc0615074c0300000000000c61e3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g181_1 : CertifiedGroup := ⟨[
  0x13415234450328f20280844d026800c8f342d1b20e0b02100194069d9044d0d2e030000018a420b6362,
  0x2f4990011264792f6d5994e00002880485201015a,
  0x33401c42d336d5c06e01002800405001097a,
  0x224cd3541323c97a0bd22405a01325ed136ac4b02d22400b4898549db3301207001002880c552010b7a,
  0x3348d016803885a66d1b6ac0089b3615272e00002800cc50010a6a,
  0x19264792f641194e00000880485201015a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g181_2 : CertifiedGroup := ⟨[
  0xc882809025e806501204cd066800192f625c0481a269d800266cd90501a33001000880cd52010b7a,
  0x824e80b489002d226152768140601c48d3562d04201c4213568d212ad335201002888cf12410978,
  0x2684200044dd886d5c14c0202a0010040480193,
  0x105134013505904e5884c0202280100000d2103,
  0x3544928679374c0202a0010040458100,
  0x2c802ca0b3cc320d5124dd0108b202100213564d8d6cd846e0202a80100404da151,
  0x6e87a2c81247900451e659396a1aa4e0202a80500404fa000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g181_3 : CertifiedGroup := ⟨[
  0x105804c900491e4dd80e84200044dd88649b26a135700200a40140400f21db,
  0x3750596621334c0200880000006ca340,
  0x249426a8020d5124dd0108b202100213564d8d6cd8079376d541444a36e0200a80108406ea341,
  0x593340124d5a8425376a919500200a80500024eaa40,
  0x82caa64802484a6ec12425004513601156c9a84d599520200a401c4422e2341,
  0x6484a229ab328002d116713268d0e4594672400024884812434a4a,
  0x124d5a84250228b21281643d004935625286a9a66e00002005401047ca4a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g181_4 : CertifiedGroup := ⟨[
  0x5a5080b400b4a18f6599c4c00002001001047c842,
  0x25284d592499204e00002401410007024a,
  0x590f40124d5894a1a64812a5000002405411047824a,
  0x2842512481264a905084a24952608094010449a34c19c4c9c672430005854912074240,
  0x1922099a4e952008266c2a388094a92241524480640064a9a26cda7681b07000000d05cd12010b6a,
  0x549924e800192a681276c1904e00000505c912010168,
  0x992862501a8064351049db96812a5000028405c50001224a,
  0x49264d528625224e00002001c40047024a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g181_5 : CertifiedGroup := ⟨[
  0x32209321a80003a4ec831ac930016499936a1112e00000001c0006f22cb,
  0x4513401144d87455a84c0000000140002e228a,
  0x45136a11541d396e0002a00180006f2082,
  0x2683a229aa10800211341d114d5956c980d5224dda6300000a400c4002b03cb,
  0x284e58343506a91200224d5b363592609a02537489356a1112e0002a80104004f2249,
  0x11425164dd224c0000a80004004a0241,
  0xcda24dd96700002a80004004b0249,
  0x4ecaa72c0642d2743900a8925080540054a1926e5956c19c520202a1058012664863], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g181_6 : CertifiedGroup := ⟨[
  0xb41528405a0a80642d0e49d966c137500000a1058002664862,
  0xe44d1662d3049d06e8822c93a03913400e44d1669d8b4c19c4c9b35402028d048d126d6801,
  0x32a0b2a81540114a1a34c1b961d13471325402022d0509122f6880,
  0xe44d3949d01c89a04d0045136a1b961d1561420413349d0e459b72e0002a80180006f6882,
  0x722699a001144da861d356c0000a80180004e6082,
  0x722699a02d13405a005a6ec9350dab04d0045136a1874e49c4e0002a80100104f6882], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g181_7 : CertifiedGroup := ⟨[
  0xd504e8b26ec0b4cd13419a2681140104cdb7659a367132700002ac008c106b088a,
  0x2699a008a26c3a509ab0143028134350045136a139655076c988520002ac0185006f218a,
  0x9a0c80e44d074151c49db35000008800c0100c60eb,
  0x168aa02d154152264d00451362d1540920280b400b4359265585489a8700000880144102e6aab,
  0x3913455224cd0b4e0000880004102c6a00,
  0x391340133405a2680b400b4dd926a1854d59c500000a80100100f68e3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part181 : PLift (P 0x435aad8fcf526febfb 13) :=
  ⟨verify_root (certifiedGroups_sound [g181_0, g181_1, g181_2, g181_3, g181_4, g181_5, g181_6, g181_7]) 0x435aad8fcf526febfb 13
    0x1b401ac01a46ac06708140c06500630061005f005d0e340d830ac05b00101640c405700551931240530051004f153409834c6330134012c0124011c72c0451b940d5332979010c010400fc6ee332c87900f400ec00e400dc00d440d8380c0332096ecf100c400bc00b400ac4e45a389938cc2100a4009c0094008c024021039007c224e264e33329090074006c00644240170015001311900444249356dbb52400f000d000b0009031001c1c4ab00143c400310956c001079389927c5da
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g182_0 : CertifiedGroup := ⟨[
  0x59274a9b263502c93a001649db26e18e42d024f1b354001b0c04cd30616805,
  0x41166150e40b20a8164003459aa6898d481bc4913354001b0c0415306168ac,
  0x74a98d4cd001d2a60074a98d4cd95481244f1b5540019280551206268ac,
  0x6482a46852003a1480542d15491b26d58e4cd3c5400102c045820634cad,
  0x71054812462900a83a148e20a902400542d15471a4681b570000024045910610cad,
  0x1523402a41d154c9b56e0000240448006108a9,
  0x598a47101492200164998a6a9a0700008040459106004ad], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g182_1 : CertifiedGroup := ⟨[
  0x1930a9231480169934680541d0a47100150b4551c491a06f1b572001a24005930600cad,
  0x495312942489e2014254cd20150b43938402a1680542d0e4e1894f1a46c9b554001b24051534004aa7,
  0x54803893b3e993006a0e94354892039074005435074a1924719f4c9bb740008040591b50462e7,
  0x713247d844902785420c91f4690648fa00ea648fb089204f0b36358b6e00110c0105b5002a82,
  0x1d4e19a661224c00110c010525002200,
  0xa93c6c987435284e00100c050195002a80], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g182_2 : CertifiedGroup := ⟨[
  0x3a9923ec224813c2090b435335000110c0405b1042a04,
  0x648fb6685a019b30800cd9c6c91f615357200002c0085b5000ae3,
  0x8d00c938629244f1814153552001b24001d3400042b,
  0xc9386f1024250b4793552001b24004974000e04,
  0x5a01933c91b0150b42524400242900a85a1292364c0342923479262e1bc70001904005d54000e2e,
  0x90a402a1684a48d9300d0a48d1e498b84e000904005c40000e2e,
  0x326291a48d1750000804005804c0042c,
  0x76d323c9020192128f26ec01291200d0a479266dda04f1b572001aa400554440068f], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g182_3 : CertifiedGroup := ⟨[
  0x3247d1d4cd0648fa0c91f47533629356913d5200302c009ca501440a,
  0x11248c1a3080649e300ea648fb071204f08a491b36e00100c011db5040408,
  0x3a9923ec1c4813c291334c00100c0011b1040008,
  0x309030713247d234a1924e0000040189b5050008,
  0x1c4c91f4e5008100612064139629a470001a24009d95010408,
  0x5089230800f1b3629354f58d52003b2c010125052400,
  0x292a6791a400b4cd1d47d236c9b54093d5400302c0448e5014e44,
  0xb4d5024cd3d6353247d2354002a2c044885016c44,
  0x1923e91b00326f1bd6490652003a04044991044440], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g182_4 : CertifiedGroup := ⟨[
  0x992a625124ed0789024c80389923ec264813c2250b6093d4a13574003a24054995044e44,
  0xb4d5a340234c99240234c98a409356f1bd52003824044991050c44,
  0x1047d002d226152449d80291068d26208200d22491276a8974e00002004dc80810c6c,
  0x411f400b4898549127600a441a34988208034892449daa2c00000004dc80010c6c,
  0x4100898549d974e00002000cc80810868,
  0xa91049d02080542d2449d8e4e1975000090004980081ec64,
  0xa9a46290f45d185200080404588180e42c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g182_5 : CertifiedGroup := ⟨[
  0xcd2742d00c85a041002d28679a364980091e4a1a34288f4e000028019840058e66,
  0x820150b491276cd80291068d1e2c000008009840010e66,
  0xc85a041002d28679a363d124e00002801884005ca62,
  0x249527a87a44802487a7ac5a0ed10401243d3d62d1f6c99770003904040581c5c804,
  0x490f4f58b461174e003900000001c5c804,
  0x921e9eb2e83d4610240124f13d63d206998b50003904044181c4c804,
  0x5a44c2a2e8c21e80209930a9c2788054c000d2a689974618f4f5a472003904041581c5c82c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g182_6 : CertifiedGroup := ⟨[
  0x102448c21e8324e13c403c4812263d3d6918550003904041581c4c020,
  0x66c2a2e91a01aa70c2a168d20490f44117400b449802d126a1356691e68dbd7200292801184485ce26,
  0xe13c41c22e8c27ac52061174293840124f13d6810f4a9a670003900045901c4c420,
  0x1845d0a4e100493c4f5a043d2a6e003900040901c4c400,
  0x2d2363d174152449320252240094a99e4999a4a18f449187400002c054d45c4ca2a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g182_7 : CertifiedGroup := ⟨[
  0xa402a4293269180499e4122129120252240094499e499aa681a87000010c055d40040e2e,
  0x4a448920490025126a99e49980092a62522490a84e000100055c40040e2e,
  0x12912248124009449aa6792660024a989489242611a5000000c045c45040e2e,
  0xa4033615246c980cd8b409262e13c5200110c005d40800e2e,
  0x6441124ed984812a5000080005090545044c,
  0x1c4c9a442900592061500c8e20192a46120649274ed90603b4151f48d984a11a3200080405999545046c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part182 : PLift (P 0x413bac05ddf5efeeef 13) :=
  ⟨verify_root (certifiedGroups_sound [g182_0, g182_1, g182_2, g182_3, g182_4, g182_5, g182_6, g182_7]) 0x413bac05ddf5efeeef 13
    0x6d006b1311e80690067006500631e36adeb018476405f005d19b06881016c648f90164015c66d390154014c01444ed9b0c404f004d004b1eb78d92385bb0124011c0114010c010470deb30d9b3a403f003d003b0813cc0390e900dc7040100d400cc00c400bc00b46adeb1ac02b1c10ac3900a4009c0094008c6adbb008400401f0391cc890074006c0064005c00540ad236adeb004c7240110892a400f000d000b00091e366c6b001c704005111000c4e400103126632
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g183_0 : CertifiedGroup := ⟨[
  0x322c80a409002910659a16c00002000070041045d,
  0x3a149aa648324210740b2108164003459a0689a76918059276c904409062e0000240097006105dd,
  0x3241d02c80059b2685906e00000401c3006101c9,
  0x13a10922029354002cd3b10923013b048220c5930010659a1498b35200002c00d6006305dd,
  0x693261d0d4a100e8421a800e8c300074619d6e19a6007435994a120289247000010c011527042397,
  0x65206090d489334e00010c000523042214], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g183_1 : CertifiedGroup := ⟨[
  0xd41d286008435074a1994c992500000040181270423c3,
  0x909481a2491194a13552000124011502000397,
  0xb24c8f2004a448034291e499b76d53c6652854001aa001544240068f,
  0x224913c46528405034213554001b2401162600050b,
  0xa4093c46528479214c93554001b24014266000614,
  0x1214801085348d9300d0a4851e498bc465285200190401564600071e,
  0x148014d2364c0a4851e498b85000090400564000071e,
  0x326291a4851752000804005204c0050c,
  0x264a18243d0049223480249330490049266a1a063d986e00012001d107848056,
  0x354e19a609044c000120010006848056], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g183_2 : CertifiedGroup := ⟨[
  0x329bb048221e8044851d40c244812065006520689924dd8f699b35200018c00c76385a015,
  0x1d4cd8a4352140f2508007938669a162902499b55200012c014367052494,
  0x224d5a44cd0668820890089336999263d3760d19520000a801d44305a48e,
  0x1aa70cd3148124050f40044498011126a135669b268537520001a401420785841e,
  0x11248c1a1080840d03080068c348d1301112421214c8b766935520000a400560704a59e,
  0x244022491b560d194210d50000124009623052508], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g183_3 : CertifiedGroup := ⟨[
  0x210049084c9a1613a44812402449d9864103602449d904213223d177000012400d60385851c,
  0x82148000d18689a74918f4e00002400d60101851c,
  0x22491834210f45d37500001a4001601848588,
  0x191948110401a4a1a140322080940094a1a0661a6679806928605214c9082e00000401c34781234a,
  0x1a485326a10d4c000004010307012000,
  0x2840244a1b2611024c00000401d540000056,
  0x274c984409334c00000c00c740010014,
  0x10a4cc1a14824401a001264cf242c5350c000d20689b3491272e00000c01d74001051e], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g183_4 : CertifiedGroup := ⟨[
  0xb2209db4edca001649d906000e8aa449236a94309d22409062f1a072001a2401d5206104cd,
  0x3261d246d53c5000102400542060048d,
  0x2046100e182461224f5a752003b04008521042205,
  0x4a648d250807461224911a4007435a4489001d0d691224813c6a1bd72003904011525062287,
  0x74493b6811850000804001121042286,
  0x1421a9eb349ab013a72c6a408c20a10a4038601d4e19a489356613d6918374003b2401952507240b], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g183_5 : CertifiedGroup := ⟨[
  0x354293d6610148c27a8126a83b4611240124f13d625354a1a0679a654003b24014165072644,
  0x448c2489ea3480a4692440276091841da2093a00104eda6661b963d9774002b2400d405c3a44c,
  0x3265d044932089264813c6493d6250f5200390400c541c58204,
  0x913c4f5a043d224e003900001501c58000,
  0xa13c40354e19a4613d60204a18f4610509e200354e19a6613d6299e70003920011545c78400,
  0x3c4f50348124d500d5124f5bc6a19e6e003920019044c68000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g183_6 : CertifiedGroup := ⟨[
  0xa13c40354e19a4613d6291e50003120010545c28600,
  0x1235080019104493b699984818f5200080401d10545844c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part183 : PLift (P 0x413bac81d767ffa7df 13) :=
  ⟨verify_root (certifiedGroups_sound [g183_0, g183_1, g183_2, g183_3, g183_4, g183_5, g183_6]) 0x413bac81d767ffa7df 13
    0x15c0154014c0144013c4e41b02c04d0316ec04b0e901240040470390114010c6ac0410312a403f003d06b26403b003903100dc1247a329ba00d400cc1ec9200c400bc00b46ec02b03966c029141009c3c4025101008c004021031007c007444dba125eb28c01b001900171ab6ec015001004c0e401110122400f000d000b00091ab7aca32a4007000500030001131669e31a8cb26633
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g184_0 : CertifiedGroup := ⟨[
  0xd16400342916679af4c000000880440480e0d,
  0x5902425000d0a459af6c000000880010400e0f,
  0x1689a388aa015134590268b204d000d13659af689a46e000000881410680eaf,
  0x2d13400b44d85489956013489af498ab4e000000884450280aab,
  0x1d156718148044c0a48c0268b20013659a26918089824592630dbc72081aa000545068068f,
  0xcb8cc1a48819401154018501af40d0a4912d6a1c354490800a190133d0429], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g184_1 : CertifiedGroup := ⟨[
  0x910011348d430b505a9422a95b0b5034015489286492b6bdc070410000a99412250429,
  0x2d40d0055224a1924adaf4e400000a99400250409,
  0xa8e22a9e22480449230022691994f1c670411000081413340429,
  0xcd00892f655284b5357012b52410028a98412210029,
  0x15461224ad2d413a2081a00226b5bc691437010554491a20289411210428,
  0x5a789ea24800d580d5994f1bd7198d544138200800031d6c44,
  0xb502501184028425124adaf40094a180a1094492b6bd406f1bd72413200a90003154e44], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g184_2 : CertifiedGroup := ⟨[
  0x290029284b5af501bc50411200a90002010c44,
  0x3c81e461406bd284b52b52410000a900431c6a00,
  0x21b249ea78c6a0f50d400d4b5284f5c36ad3c42d4074493a282900020c6a44,
  0x1297a009b025184bdc06910091894610328000919671a4719a774410000a190131c6266,
  0x124611e4990248a20351647127665467241000080c053552204,
  0x4c8a2328f300f24cc1a5e80d49100792660d2f659406292d72410000a0505354262e,
  0x1971983435245041000080101354202a,
  0xb50a47124701165241000020d01041046c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g184_3 : CertifiedGroup := ⟨[
  0x1aa0a84a56824402b69d4364d3c62d4054491828289001080a66,
  0x2d40324e89256d7a01234e82d4a12b416a019274492b6bdc06f18952411000a99003142a66,
  0xf10542d12403c609245198d50411000081003142824,
  0x2d4d50542d404ad0d52410028a98002002860,
  0xb409266b582483212800c88224c034292d2992f63d3d70002000a8401045ce4e,
  0x2b4250025124ada64bdbd4e002000884010044e0e,
  0x1900192f689a7400b4cda2403266800192f625a269db76ad3d520820a888c41001aa6a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g184_4 : CertifiedGroup := ⟨[
  0xf4590242d1c403d6350039136590242d2270da75208208888c41049ea04,
  0x2d226150f49d00391367105400e44d85402a1680d4003435af63da26b5c370080088a0841009ee2e,
  0x2f689866800bd89689b76e000088a00410002e2e,
  0x6682f40336ddbd6d522500820a8a00400096a08,
  0x5e932449aa019264bd06685a025002d33699b5689924ddab520000a8a8c44005ea6a,
  0x192644900686a035000d0d691a768980792660d2d4288f4e00000028d44005a64e,
  0x2240094492b679266c00000008544004060e], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g184_5 : CertifiedGroup := ⟨[
  0x44801a89244d330892440e20280d400d689a4600d44922698996f1bd52003000005453542e2e,
  0x26661226251250000000004453540a2a,
  0x19689a44f10d52001800005412002c2c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part184 : PLift (P 0x493aa8abd4537feeef 13) :=
  ⟨verify_root (certifiedGroups_sound [g184_0, g184_1, g184_2, g184_3, g184_4, g184_5]) 0x493aa8abd4537feeef 13
    0x12c0124011c86c7b0114010c86d7a7a8041003f003d003b0b348c03903100dc244035003321b3c5e380d4b00c400bc00b486deb00ac1c5122a402900270025143008c0c47b00842a61a72401f001d001b00190f386c0171994cc010054004c0044003c003478e1b7ac00b1c91ac390024001c0014000c3c400113178a1b5aa0350889
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g185_0 : CertifiedGroup := ⟨[
  0x7500e1bd50dab42d2752082b08088020046a05,
  0xb400b435a86152b40ea0e82a48800a95b1681d42d002d1d6152b6e1bd70dad52082b20291020046aa7,
  0x3d6ad0542d1d500029000810200468a4,
  0x1d4e19a4b500e180753861d2d469ab70d3d520829202990240422c6,
  0x28400d4a19a4b50a491c350080800219824056402,
  0x8d1a4b5356752b402b6e11d401d4e19a4b500e18075386b51a48dab70dbd72082928299c24056402,
  0xf5436351d4b51a52082b20290024052400,
  0xb50a40284090a4b51a679c350080800210064056444], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g185_1 : CertifiedGroup := ⟨[
  0x5a9aa168ea5680b4e11d401e4e19a4b50079386b51a42d2b70dbd72082928290064056c44,
  0x2b4f5436a12d4691e50082b20290044040044,
  0x151d4910068ea07900091e67da36292d46983c812479264bd8630000000a0d8e405066e,
  0xd000d2f6918a4b51a4e000000a0588404042c,
  0x264005ed3356dc20491048d02483200322089300d0a4b4af6998f45d43720801a0a84880858e4e,
  0x340034bda46b54347503e82a2091a00d000d2f6919d4b54365d38720801a8a058a081a02e], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g185_2 : CertifiedGroup := ⟨[
  0x46d5a7080025226912763d1750d85520801a0a89c80858228,
  0x7d0b48d334ad044805e9124cd5b09922401f48d2b62d336ddb872000188a85ca0042a2c,
  0x4e82a089008d266b58242d80992d609224bc974e000000a8dc8081086c,
  0x13a0a8224023499ad6090b60264b5824892f2c000000a0dc8001086c,
  0x190b43d17489274e00000088c480808860,
  0x32208920411f400b48985491a763d175000010008dc8085886c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g185_3 : CertifiedGroup := ⟨[
  0x24291f406a005a1ad130a92300f246c5a0493102522400d48982499af23d2d50000000a85cc004ae2e,
  0x4c8f202d09411a004a5ed333cc9256c00bd89489a42e000000885cc0040e2e,
  0x3e85a469aa0cd23405a00fa1699b46dab00226cd8549cb76a52b540000a82acce4810a6a,
  0x248024d33508d20490f45d1a40ba02900498f4a19a699c3720801a001408485864f,
  0x248823e93a2e8070c00e1824759f49dc37208018800c4a0a5a205], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g185_4 : CertifiedGroup := ⟨[
  0x154e11d400d449286551a50d9f520801280140a4252684,
  0x5203500359570d9a4e0800a000000420a686,
  0x690a50d1d40aa3a80a40174291d70d9a604365d27440b8700801a8008024a1a686,
  0xe19d4000e19d70d9a6e0801a801802480a082,
  0x354343d2846922500800a801040481a208,
  0xd23c87a000d41d15669286001acab4e41a4251e43d1727d925200000001c0e4a5a2cb], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part185 : PLift (P 0x492ba8abdce4b5eeef 13) :=
  ⟨verify_root (certifiedGroups_sound [g185_0, g185_1, g185_2, g185_3, g185_4]) 0x492ba8abdce4b5eeef 13
    0xf400ec00e400dc00d4504fb48c03300100c40c402f0f17ac02d002b002921b009c0094008c008470ceb86c01f1a9007402401b05100643c54b7ac01700150bb1ea1a7240130011000f1c946d3200400d000b00091c90682b0e4007000500030d300040c4fb2a603
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g186_0 : CertifiedGroup := ⟨[
  0xe23e9db1680d4651c4490328e23e80328e2128fb82ddb003c6bdc14e084700339008000b21c6a10,
  0x7500710947dc16e0300008000b2186200,
  0x651c50502401d6014475824353d67d84500239000000b21c6814,
  0xa33ac4201d1947100e800e8a33ac4248c6a7ac0542d244e11d5050e300229000010321469b5,
  0x150e62d9c491414e0201000010120069b5,
  0x7100710d4f59f6150b500039000000b00c68a1], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g186_1 : CertifiedGroup := ⟨[
  0x3aa0b0e842003a108eb01d0840074211d6e1bd6ad8075386f504491022692f52022b008910a6002397,
  0x1a8fb0e842003a1086b01d0840074210d6f5bc6ad80353d6f104491022712852023a008910900a2397,
  0x1c40384f1ab6450388fa5081f46900f13d671286adc06150752033b008910940243a0,
  0x388fa169421a95a00ea70cd23e85a02d1f46900bd3c61d0d4a1804adc0720111008910b4002bb5], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g186_2 : CertifiedGroup := ⟨[
  0xe4005439ab62d00212f61d01c85a02100150e62dab6e19d6e001b008810300049b5,
  0xe40054ad8e42d386c000b00881000004835,
  0x1220484a7280541d00152b62d3c64d1c6e001a00881014080aa5,
  0xed0b400542d2b4edc06712850010a000910340009b5,
  0xe86a108ca101001d196210d6713c6f52b52013a00880092102bb2,
  0x3a1086b035001d08435996719f4f52852003800010096102bb3,
  0x1d0840074211d6e19a4f51f500221000100a6002396,
  0x54398b47d1a50538500221000000840a69b4], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g186_3 : CertifiedGroup := ⟨[
  0x5a26c2a22800e8cb1080d40074210d665bd6a19c500221000100120a6bb6,
  0x542d094e100150842d0d6a13d6e022100010000006bb6,
  0x38c223e8032ce200146751a67dc1700200000100b61a6a90,
  0xe86a109425e84040074210d6652f69d3c6ad3d54413000898006102bf2,
  0xb400b44dbc6154144538500311000000240a0aa6,
  0x1c27880075b86693d6e0031000100240a2286,
  0x788ca0511a4e14161101a9427a801a9eb508ca78c14469414e11d21d08700231000100261a2396,
  0x348ea229c20f100e19a4f5c06e0331000100240a2300], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g186_4 : CertifiedGroup := ⟨[
  0x196f188404200054398b44dbc6e14170023100000022186bb6,
  0x7a8225e801058942d386f1a752033100808022186a10], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part186 : PLift (P 0x4b7b2ca994b61e6bf7 13) :=
  ⟨verify_root (certifiedGroups_sound [g186_0, g186_1, g186_2, g186_3, g186_4]) 0x4b7b2ca994b61e6bf7 13
    0x37003500330031002f2015ec02d0715ad2300ac244029002700251e3008c3a40210a148c01f0910074006c0064005c005426e0b22c0131e9004402400f0c900342856b7cc00b000900070fb8cdaa6640050003000115b7cd3a0c593
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g187_0 : CertifiedGroup := ⟨[
  0x4d3c6e1414450288ca76813401a475bb64541601d4e19a4513d2212f700339008100261a6122,
  0x213c4f50d4e013800000002102120,
  0x509ea10538403344d414e1bc61588500231080100261a6122,
  0x2f4e13d421026a0a7082a108414e10035124f5994212f6adbc724331008810221c6122,
  0xe23e9db0a80d4651c4490328e23e80328e2028fb82ddb003c6bdc14e088700339008000b21c6122,
  0x1347500651c4051f621416e0300008000b2186122,
  0x194710d47d00511d67d07881447d1d4e1c169188500239000010b21c6120], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g187_1 : CertifiedGroup := ⟨[
  0x154068d1c47d0388fa46800712367d88485a84f9ab52415028890a96110121,
  0x212140055019c48d9f4a13e50414000810a96110121,
  0x7500511d6918847d01090a269e20008485a367d1d4e1c16d54654433120001ab2196121,
  0x1d401d4e1bd6211a4852f500223008112a6002103,
  0xd400d4f5bc6211c48528500232008112900a2103,
  0x13401a475b96450268722281f46900351f671286e58075386691f4f4c06e0333000100b40a6102,
  0x388fa7280709e32688a82c384751a47d3d2c0233000100b40a2000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g187_2 : CertifiedGroup := ⟨[
  0x4144500754144539669884e0333000100240a2102,
  0x35284f51f406a509ea006a7ad42389e307d1a50538474856e0231000100b61a2022,
  0x1a9427a801a9eb508e278c1f469414e11d2c0231000100b40a2002,
  0x7d1a4753848d414e0211000008b40a0000,
  0x75416211a4bd214e0200008102a6002103,
  0x422289a5090a0150021217059c410a108054008485c16759a47da370030000810ab60a6123,
  0x3a91a0021675237059f50030000000ab2186121,
  0x9d194bd904f18d4ad3d52403200898a06112022], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g187_3 : CertifiedGroup := ⟨[
  0x828827283940134f1914e14160384413c6f4856e0233000100261b2022,
  0xe5004d3c6453850580e1104f1bd2c0233000100240b2002,
  0xa2329ca04d00691d6e591505807538669144f4a44e0233000112261a2002,
  0x19403c6e1416bd1050023100800022192022,
  0x2b48d114b500ad234452d64d3c6e105520013002898240b0422], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part187 : PLift (P 0x4b7b2ca99eb61f652b 13) :=
  ⟨verify_root (certifiedGroups_sound [g187_0, g187_1, g187_2, g187_3]) 0x4b7b2ca99eb61f652b 13
    0x3500330031002f002d1238cc5300ac2444300a4009c00942856a7cc0230021001f12310c01d001b001902b46c0170c900542856a7cc01319914c011000f1eb1a8910034002c002456df32093964c00700050003000116b56dab06911
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g188_0 : CertifiedGroup := ⟨[
  0x49044f50d47d2141c27881226a0a0e14140900491c4353d67d84485a372023900000ab21c6c14,
  0x92768fa10500710d4f59f68da150023900000ab21c6000,
  0x1c401c4353d67db542d23520039200008b00d6840,
  0x2f4f1994850388fa001c48d9f685844a19e4f52b54013a00890ad6112a50,
  0x1e401e4e1bd6291a4852f500223008102e6002610,
  0x1e401e4f5bc6291c48528500232008102d00a2610,
  0x1e401c479b964503c8722281f46900791f671286e58079386691f4f4c06e0333000102f40a6000], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g188_1 : CertifiedGroup := ⟨[
  0x3c9427a803c9eb508e278c1f469414e11d2c0231000100f40a2000,
  0x38505914691e4e033300010044020010,
  0x711e6452342d000e246cfb4281c47d1e417a2281a401c48d9f679a17058470030000810af61a6a10,
  0x791f4eda340046cfb0bd008d1c4791f6edc1685ab52033b00880af2186000,
  0x248f27a9423e81c4791f4a103c9427a803c9eb508e278c1f469414e11d209a3700239000108f61e2004,
  0x7d1a40900493c4f59c4a19e4e0239000100d4060004,
  0x1e4f1914e10248d41500211000008f40a0004], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g188_2 : CertifiedGroup := ⟨[
  0x85044a12f4010485194bd864f19e4ad3d54413200890a46112a50,
  0x1e4f18b48d3850511500313000008640a0e00,
  0x39469284790288ca7281e401a479b964541601e4e19a4513d22921700333000102661a2610,
  0x414e1007911505386f1844e0331000100640a2010,
  0x78d0a08821401e485234f1844e1c170023300000a62186a10,
  0x7a90a5e801059e48d386f18652033100800a62186040], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part188 : PLift (P 0x4b7b2ca94af61f6e54 13) :=
  ⟨verify_root (certifiedGroups_sound [g188_0, g188_1, g188_2]) 0x4b7b2ca94af61f6e54 13
    0x2700250023002117b007c1c56b04c01d091006c0064005c42c230054004c0044003c003414d1b002c3240090a104d6b001c245f30014000c00046ae3366593
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g189_0 : CertifiedGroup := ⟨[
  0x1a65d00a183451215199e52410000810a46912248,
  0x4067110404068d000236859e6a1807188441272059f52010000818ad6912362,
  0x28651216050850000000018a46912122,
  0x1d69d8f401e68d0007a3a97b4ee030027705af4649672030000808af2d8e200,
  0x1d485237059650020000000a62d8e200,
  0x84002479a863d1a4852f500200008112e680a106,
  0x2479a3471005d1d62105e84202100212f6759369180652f60921478c16e030000811a72884126,
  0x84005501a4671284c010000811a32000124], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g189_1 : CertifiedGroup := ⟨[
  0xaa031e80048f307500091e685c165da34e030000011a6080e126,
  0x348ba3aa0a22803c9431e8414011479a8465966852f70030000810a66dae000,
  0x1647503a803acfb48c420211748500750079266859748d83459c172020000005af2d8e12a,
  0xb22e800719f705814f92454434000801092d0c026,
  0x27416a1090a82c414410105803941615114b5a36719652030000a18a32436160,
  0x1f40fa0750547d1a4b5a365d41520300002088f4c30262], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g189_2 : CertifiedGroup := ⟨[
  0x275019c44100794068d03891a0710071236859e6a180651c6211049c816e010000018a56912362,
  0x214211748d1a4c010000000a04902120,
  0x4121416a00ea2093b80cbb03508485194b5282e010000218262812342,
  0x194bd9e485814592d50000000a00a76c00322], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part189 : PLift (P 0x4b4804a1daf6dfe76e 13) :=
  ⟨verify_root (certifiedGroups_sound [g189_0, g189_1, g189_2]) 0x4b4804a1daf6dfe76e 13
    0x8c0084007c007424cfb1ec01b0710064265f2005c0054004c0044003c003422cb3002c285f35ac530024001c7cc120c400500031f300044c47a2461b
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g190_0 : CertifiedGroup := ⟨[
  0x274713e62d05e9c209d009d2f6e1be61141609295243410082ce12016814,
  0x2a168e27cc2f42138408210800150e62db86f9c16a5245243410082141201693c,
  0x10852489f200d0a43905e84202100150e62dbe69180213e6292f484b86e004100805e12004d3c,
  0xa400542d1c4f9a46c004000805c10000c2c,
  0x89244652f40ca5e80a400b501a46713e609802d1c4f9a4501052e014000805e12000d3c,
  0x21499a34e1035050a50020100005a12006528], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g190_1 : CertifiedGroup := ⟨[
  0x720a88200054398b69127600a441a34849c5054652430100009a12016d74,
  0x44800712161188603242d23602640054210b4c9a36e1c1645ad5403010ca34e12026938,
  0x1124c9aa00731680010b4cdab46d9b000842d2d68dbe30004028a0ce00014978,
  0x150842d234f92d4e004020a00a00004930,
  0xe62d00021641b268db35000000c00ce00034978,
  0x8900d5a3499b3601049dbe2a52b5200402caacc00410868], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part190 : PLift (P 0x4b592cabde32436d7c 13) :=
  ⟨verify_root (certifiedGroups_sound [g190_0, g190_1]) 0x4b592cabde32436d7c 13
    0x1700150013001114b56e0b003c0034002c0024001c001482d4b5ac00313900040c61b2cde3 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g191_0 : CertifiedGroup := ⟨[
  0x24290e40ca02800a85a1cc4b48c024291e48d21259434f13e54085824081a42404f36,
  0x1e4002479be6292f4c00400080486000051e,
  0x2f4211d4910048521c80e4042002a1cc5b3ad237cc0e42d002d0e48d9e609262e004000805c60004f3e,
  0x24f98a4792f4c00400080484000051e,
  0xbd08405244012148720bd01400542d0e625a46f9802d0e48d82479262e004000805c40004f3e,
  0x5a1c800a8423a85a56d1b000a475a46bc8075084adaf4849a50001000881a64004f36,
  0xc99e485b54ad2f5200402488464040031a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g191_1 : CertifiedGroup := ⟨[
  0xc90b400242900a85a1292364c0342923479262398009326291e48d212e000004005e40004f3e,
  0x242900210a691b24c000004001240000716,
  0x2d0e4000859e6c9a36e000004004e40004b3a,
  0x3242d00090a402a1684a48d9300d0a48d1e4988e60024c98a47923484b850000904005e40004f3e,
  0x168056cf246ce200121480542d094919c4f980bd82479262594372084024885c50400e2e,
  0x2500bd094c99e6d52b50004024884c40000a2a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part191 : PLift (P 0x4b59a4a95e76c04f3e 13) :=
  ⟨verify_root (certifiedGroups_sound [g191_0, g191_1]) 0x4b59a4a95e76c04f3e 13
    0x64005c78d6a0054004c0044003c70de36ac00d000b000900071090014000c424ba34e1b70c0010e15ae0b (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g192_0 : CertifiedGroup := ⟨[
  0x1d49dc3411a4c83240274c9b36ddc6659174090b5448508c0acce0c10a04,
  0x1d47d1749105402a168fa2e8024291e40024798a45d1f68dad6a543540810042a98e4c10e26,
  0x5a4483240104c9b36dd8545917519245448108c0a14a0c10a2e,
  0x26401e499c360d1645d46429235448108c0a58e0c0042a,
  0x234993c4d50169226480a4032615246d53c719b7544010a40a5ca0c00c2c,
  0x4482347926601a148ea005a3ac2a4492300d0a48d264789645da9520010000a5ce4c00e2e,
  0x2d00750b4ada36691f500010000818e4000e26], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g192_1 : CertifiedGroup := ⟨[
  0x2901684a48d930292347926200242900a85a129233e99302923479262693572001024005cc4c00e2e,
  0x3c91a02d00cd0b4d5a36ddab47d32544040ac2a88c0410a62], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part192 : PLift (P 0x4b59ac2adcf4c10e6e 13) :=
  ⟨verify_root (certifiedGroups_sound [g192_0, g192_1]) 0x4b59ac2adcf4c10e6e 13
    0x11000f000d000b21b5ac009199001c204005139000c7c400103170e0a (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g193_0 : CertifiedGroup := ⟨[
  0x234592660234592665d4160b25e81f40164bda76f9c14e11740943740a690888ce80d0a804,
  0x2148d1649982c97a1281f40164bda16793e70d9740941540a708888cec0d00a04,
  0xd4f1194bd0035276650328e20710071236859e67dbe6e00500080ced2902a00,
  0xca003c689a7603c685232c00100000ce92900800,
  0x276710002f67997499b77000408880ce52802a00,
  0x46ce23c9f30cd00851e4992f651196dd3b7208588880ced2100a00], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g193_1 : CertifiedGroup := ⟨[
  0x7c803a93266d1b1e8078c7a2491a0792347d07081e48d1c4493c6adbe50dbd7408798888c8f0c4a000,
  0x1c28281200921e9eb2e8fb0651c50502401c60194719243d3d67da770023900008a92d48804,
  0x1947141409007180651c6490f4f59f6e023900000092d48804,
  0x1449d824f51f43d3350002808008a80508804], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part193 : PLift (P 0x4b798c8acef2d5aa14 13) :=
  ⟨verify_root (certifiedGroups_sound [g193_0, g193_1]) 0x4b798c8acef2d5aa14 13
    0x130011000f19b6ec220034002c0024001c001486c927ac7b000c7040010e908d4b (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g194_0 : CertifiedGroup := ⟨[
  0x7d214d5884652b405201131093a48c1f4212144900022691276218f665bd7402292008d68285851c,
  0x4291a7081a1088278808441234e10020346c1a004060d234e1b56f1bd74033120005a92c1812c,
  0xb4004ece378c0b4e1009d2242d386593c705845403312000de92c08810,
  0xb49127602a169124e80085a34d5ab6f1c152023020089e80c10838,
  0x150b471236f13d4492b52023800081e92040838,
  0x196711f6ed002d1748981680065a26f1a44f58f72023800081492c58838], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g194_1 : CertifiedGroup := ⟨[
  0x5689207d00adc16ed9050023800080090c58018,
  0xad3c4f59040d2352003920080c00c58808,
  0x1469180912764103288204100411969d926718f6e000120009a12958c30,
  0x27400542d234d59c6c000020008a12910830,
  0x4100411969d24671414e020100009a12018c30,
  0x842d1f68d814a020210020316d134e92302110429234848f7201002008de80118d3c,
  0x104010451a74918843d1f50000020009a80118d34,
  0x4493a0a80085a34c9885198f5241000402ce00018938], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part194 : PLift (P 0x4339a40adeb2d5ad3c 13) :=
  ⟨verify_root (certifiedGroups_sound [g194_0, g194_1]) 0x4339a40adeb2d5ad3c 13
    0x6c0064005c52deb0054004c00447acfb10800f000d000b13b00246a40071c110c005011000c1440010a152dbb (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g195_0 : CertifiedGroup := ⟨[
  0x41084359940055018b420200055018b6759760104210d6711927d8f500111008000b291ab36,
  0x1a882108ca1010041196210d6713c6e011000800092112b32,
  0x2097b109c2002212c0011096bdb86f1a450001100801032810b36,
  0xea2e9c24880d465005d1d63d246513d6212f52033100881022d4a122,
  0xbd974898840423e808405000d084512f6899763d1274030000880492d58b3a,
  0x11096000884b32ce33e800884b2c9e200044259467d174e1c172023100000092d18b36], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g195_1 : CertifiedGroup := ⟨[
  0x410041196718843d1f50000000000092918b32,
  0x518847d3d4910f52002800001080518934,
  0x44bd88491174e10011084512f6910011084512f691174e1bd72032100885000d0a93c,
  0x144992f6352b50030000884000102938,
  0x1e201e350a337a8384f12940194a58f4513d6bd2d50d8442526584b31a0a35006d0aa10,
  0x99ab4bd001335ed5a529e300d084912f40034bd88491164f1a94b543764810a0aa5004d00b3a,
  0x25266a52b4bd144d537544000a0aa400050031a], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g195_2 : CertifiedGroup := ⟨[
  0x221a8424887a28803421244e100886a108ca0990099406e1ab6f1a9720111000b500690a31a,
  0x3c6250f49140500111000b100480a300,
  0x6a4cc003526665bc6a10f5200100001400690ab3a,
  0x4a4cc925095a5e8032c425080025266652f649294adbc744111008b5006140b3a,
  0x264bda94004cccb002f6254065d296dd8f56410080a3400280ab3a,
  0x1085202100154062da460421480840055018b691974e19f50010100881a8090ad34,
  0x2900292f6918845d384e000100801a00800d34,
  0x3845d0a4f5144852f50032100880a00d0a400], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g195_3 : CertifiedGroup := ⟨[
  0x2648500210b47da36352b52030000884a80102938,
  0x542d234ad0840421480840055018b69181085202100154062da465d386f59f52032900881a8090ad34,
  0x852345903421414e14342917560a2904005a80d0a528,
  0xb2828521052b402b4493d6f1996852f4a503544339008a0a02d48408,
  0x2f65d2943d000935ec7a002b6bdb84a5354f1bd740039208b0804c48e0c,
  0x889256daa7a8a202916505008a0a569aa0290011124adb54f5bc665a9720239200b0006d4841c], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g195_4 : CertifiedGroup := ⟨[
  0x20b06852001260126a1356f59a70023920010004c4841c,
  0x1ea789aa020b04800e1824f59a71984524239200b0004c48014,
  0x3c63d025010068521e90a28803429214e100685242800adc06e1bc6a5af720111008b0a06908e1c,
  0x214bd84409384f12950001100820a02800e1c,
  0xe23e81f45d385058a40927a87a3e8385050a401243d3d65d1f68da170023900001a92d48420,
  0xed14465214e023900000202140000,
  0x124719f4f5a350003900880890c48400], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g195_5 : CertifiedGroup := ⟨[
  0x1640070deb78c420f13d42902ca0a148414ad00ad124f5bc6659e485af72033900881a42d48520,
  0x2b4491947921604068d03c90a001e501a36718a43d9f70011100881ad2948520,
  0x9100912f6e1884f10a4e001100801a52800520,
  0x1058a40070c527acd30ad354f514420a148414ad35402b4d53d6f1996a5af724239208b0806d48400,
  0x386693d7190a50423120030004c08400,
  0xa52b4d53c6f5af520039208b0804c48400], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g195_6 : CertifiedGroup := ⟨[
  0x4897b109c27894a01e38081e4851440f24281e485194f1a96bd8f4f58a540331008b1a46d08520,
  0x121480542d094919f469004852005a1ac2a48c02429002d0d615246713c63d28720011008918d480ae26,
  0x350b48d1c4a10f5000000081085080aa22,
  0x16801689256cf246c0b400b4492b679236713c6a13d540039008918d4040e26,
  0xd23c90a6a80b400a4792168d8148a2010a46c22048f302908491052691f4d5c674401020881ac4d00f36], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g195_7 : CertifiedGroup := ⟨[
  0x148014d235ec0849105205228804291b088123cc0a421244149747d1a72001000881ac4d00f36,
  0x880088933c90b0291940222480088934291b3cc0b44923421052719f50001000001ad6140f36,
  0x113c4651e485124e001000000246140312,
  0x38cfb001c48d9f685044ad8850001000881a96100d34,
  0x242900210a435a460421486a00024798a485a36004465a44249c6e000000001a56102f36,
  0x90a40084290d691994c000000001242002716], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def g195_8 : CertifiedGroup := ⟨[
  0x2a1686a1091b0021621236dd466710f54404080a00a5200ab32,
  0x288008d844ed9e61da468420a41440046c2276cf30ed23421052dd4667d1a56404880a01ac4500f36,
  0x1214801085348c0242940420202100154062d8d69180091e629234849c6e010000001a52902f36,
  0x40679a36c010000000a40100b32,
  0x5684a3c80242900210a435a463d196e01010008124200a716,
  0x4852004214d2307904401214801085348d7b02908491052e1bc50001100801a52800f36], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private def part195 : PLift (P 0x4b79a4abdef6d5af3e 14) :=
  ⟨verify_root (certifiedGroups_sound [g195_0, g195_1, g195_2, g195_3, g195_4, g195_5, g195_6, g195_7, g195_8]) 0x4b79a4abdef6d5af3e
    14
    0x1c401bc01b401ac1ecfb7ad6a7c80690067006500630fb5a8061005f005d2336edab7ad43016c01646ee0a704057005500531eb5a9f3805930144013c0134012c42c436ec0a06404900471eb52804500430041003f23310d936ec0a20403d003b1eb00e400dc00d45ed0b00cc8040310816ecf24c402f002d1f200ac00a4009c00947adf386d4b5ace9008c0084007c0074006c5ed6b86deb0064005c70e090054044013001121b5296a3a511003c0034002c48dbb0024001c0014000c000448deb7ce1b52d39
    (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma root72 : P (rootMask 72) 14 := by
  change P 0x4b7bedafdfffffefff 14
  exact (P_step' 0x4b7bedafdfffffefff 54 13 part180.down (P_step' 0x4b7badafdfffffefff 27 13 part181.down (P_step'
    0x4b7badafdff7ffefff 48 13 part182.down (P_step' 0x4b7bacafdff7ffefff 42 13 part183.down (P_step' 0x4b7bacabdff7ffefff 32 13
    part184.down (P_step' 0x4b7bacabdef7ffefff 24 13 part185.down (P_step' 0x4b7bacabdef6ffefff 21 13 part186.down (P_step'
    0x4b7bacabdef6dfefff 7 13 part187.down (P_step' 0x4b7bacabdef6dfef7f 0 13 part188.down (P_step' 0x4b7bacabdef6dfef7e 57 13
    part189.down (P_step' 0x4b79acabdef6dfef7e 19 13 part190.down (P_step' 0x4b79acabdef6d7ef7e 17 13 part191.down (P_step'
    0x4b79acabdef6d5ef7e 14 13 part192.down (P_step' 0x4b79acabdef6d5af7e 6 13 part193.down (P_step' 0x4b79acabdef6d5af3e 51 13
    part194.down part195.down)))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma roots_checked (a : Fin 73) : P (rootMask a.val) 14 := by
  obtain ⟨a,ha⟩ := a
  interval_cases a
  · exact root0
  · exact root1
  · exact root2
  · exact root3
  · exact root4
  · exact root5
  · exact root6
  · exact root7
  · exact root8
  · exact root9
  · exact root10
  · exact root11
  · exact root12
  · exact root13
  · exact root14
  · exact root15
  · exact root16
  · exact root17
  · exact root18
  · exact root19
  · exact root20
  · exact root21
  · exact root22
  · exact root23
  · exact root24
  · exact root25
  · exact root26
  · exact root27
  · exact root28
  · exact root29
  · exact root30
  · exact root31
  · exact root32
  · exact root33
  · exact root34
  · exact root35
  · exact root36
  · exact root37
  · exact root38
  · exact root39
  · exact root40
  · exact root41
  · exact root42
  · exact root43
  · exact root44
  · exact root45
  · exact root46
  · exact root47
  · exact root48
  · exact root49
  · exact root50
  · exact root51
  · exact root52
  · exact root53
  · exact root54
  · exact root55
  · exact root56
  · exact root57
  · exact root58
  · exact root59
  · exact root60
  · exact root61
  · exact root62
  · exact root63
  · exact root64
  · exact root65
  · exact root66
  · exact root67
  · exact root68
  · exact root69
  · exact root70
  · exact root71
  · exact root72

end Threshold15Witness

end

section

open Finset SimpleGraph
open scoped Classical

namespace Threshold15

lemma clique_transversal
    (hcert : ∀ a : Fin 73, Threshold15Witness.P (Threshold15Witness.rootMask a.val) 14)
    {n : ℕ} (hH : Erdos151.H n = 15) (hn : n ≤ 76) {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 4) (hdegree : ∀ v, (univ.filter (G.Adj v)).card < 15)
    (hcovered : ∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v)
    (hcount : ∀ m0 t0, 3 ≤ m0 → m0 ≤ n →
      (∀ t, 20 * m0 ≤ 27 * 14 + 6 * t → t0 ≤ t) →
      t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) :
    G.cliqueTransversalNumber ≤ n - 15 := by
  have h74 : 74 ≤ n := by
    by_contra! h
    have hbound := Threshold15Witness.H_le_of_order_le_73 hcert (n := n) (by omega)
    omega
  by_contra hfail
  have halpha : AllHaveTriangle G := by
    intro U hU
    by_contra hfree
    push Not at hfree
    have htr := transversal_of_free U
      (fun a ha b hb c hc ⟨hab,hac,hbc⟩ => hfree a ha b hb c hc hab hac hbc)
      (fun a _ b _ hab => hcovered a b hab)
    rw [hU] at htr
    exact hfail htr
  exact threshold_bound h74 hn hG (fun v => by have := hdegree v; omega) halpha hcount

end Threshold15

end

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1.H2 := by
  intro n hH hn G hG hdegree _ hcovered _ _ hcount
  exact Threshold15.clique_transversal Threshold15Witness.roots_checked hH hn hG hdegree hcovered hcount
