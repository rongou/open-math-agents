import OMAStatements.S_arxiv_2609_20071
open Finset

/-!
Two members of a rectangle-free family share no 2-subset, so the 2-subsets of the members are
pairwise disjoint families of 2-subsets of `Fin 6`, of which there are `15`. Both bounds follow from
`s ≤ 1 + choose s 2` and `2 s ≤ 3 + choose s 2`. For the construction take the fifteen 2-subsets and
`q` copies of a singleton.
-/

namespace A260920071

open OMA.S_arxiv_2609_20071

theorem pairs_bound (m : ℕ) (S : Fin m → Finset (Fin 6)) (h : RectangleFree S) :
    ∑ i, (S i).card.choose 2 ≤ 15 := by
  have hcard : ∑ i, (S i).card.choose 2
      = (univ.biUnion fun i => (S i).powersetCard 2).card := by
    rw [card_biUnion]
    · refine sum_congr rfl fun i _ => ?_
      rw [card_powersetCard]
    · intro i _ j _ hij
      rw [Function.onFun, disjoint_left]
      intro T hTi hTj
      rw [mem_powersetCard] at hTi hTj
      have hsub : T ⊆ S i ∩ S j := subset_inter hTi.1 hTj.1
      have h1 := card_le_card hsub
      have h2 := h hij
      omega
  rw [hcard]
  calc (univ.biUnion fun i => (S i).powersetCard 2).card
      ≤ ((univ : Finset (Fin 6)).powersetCard 2).card := by
        apply card_le_card
        intro T hT
        rw [mem_biUnion] at hT
        obtain ⟨i, _, hTi⟩ := hT
        rw [mem_powersetCard] at hTi ⊢
        exact ⟨subset_univ _, hTi.2⟩
    _ = 15 := by
        rw [card_powersetCard]
        rfl

/-- The fifteen 2-subsets of `Fin 6`. -/
def V : Fin 15 → Finset (Fin 6) :=
  ![{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 3}, {2, 4},
    {2, 5}, {3, 4}, {3, 5}, {4, 5}]

theorem V_sum : ∑ i : Fin 15, (V i).card = 30 := by decide +kernel

theorem V_inter : ∀ a b : Fin 15, a ≠ b → (V a ∩ V b).card ≤ 1 := by decide +kernel

end A260920071

open OMA.S_arxiv_2609_20071 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20071.main := by
  constructor
  · intro m S h
    have hp := A260920071.pairs_bound m S h
    have key : ∀ s ≤ 6, s ≤ 1 + s.choose 2 ∧ 2 * s ≤ 3 + s.choose 2 := by decide
    have hs : ∀ i, (S i).card ≤ 6 := fun i => by
      have h6 := card_le_univ (S i)
      simpa using h6
    have h1 : ∑ i, (S i).card ≤ ∑ i : Fin m, (1 + (S i).card.choose 2) :=
      sum_le_sum fun i _ => (key _ (hs i)).1
    have h2 : ∑ i, 2 * (S i).card ≤ ∑ i : Fin m, (3 + (S i).card.choose 2) :=
      sum_le_sum fun i _ => (key _ (hs i)).2
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at h1
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul] at h2
    constructor <;> omega
  · intro q
    refine ⟨Fin.append A260920071.V (fun _ : Fin q => {0}), ?_, ?_⟩
    · intro i j hij
      induction i using Fin.addCases with
      | left a =>
        induction j using Fin.addCases with
        | left b =>
          rw [Fin.append_left, Fin.append_left]
          exact A260920071.V_inter a b (fun hab => hij (by rw [hab]))
        | right b =>
          rw [Fin.append_right]
          exact (card_le_card inter_subset_right).trans (by simp)
      | right a =>
        rw [Fin.append_right]
        exact (card_le_card inter_subset_left).trans (by simp)
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, A260920071.V_sum, card_singleton,
        sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega

