import OMAReductions.R_Erdos159_erdos_159_R2_H1_R1
import Mathlib

/-! A minimum-degree core supplies disjoint second-neighbor sets around a vertex. -/

-- Credit: @longvvy
-- The greedy deletion lemma is adapted from @parton69’s merged proof of
-- Erdos159.erdos_159.R2.H2.R1.H1.

open Finset SimpleGraph
open scoped Classical

private theorem degree_core {m : ℕ} (G : SimpleGraph (Fin m)) (d : ℕ) :
    ∀ n : ℕ, 1 ≤ n → ∀ U : Finset (Fin m), (∀ s ⊆ U, ¬ Gᶜ.IsNClique n s) →
      ∃ W ⊆ U, U.card ≤ W.card + n * d ∧ ∀ v ∈ W, d ≤ (W.filter (G.Adj v)).card := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ U hU
    by_cases hall : ∀ v ∈ U, d ≤ (U.filter (G.Adj v)).card
    · exact ⟨U, subset_refl _, by omega, hall⟩
    push Not at hall
    obtain ⟨v, hv, hdeg⟩ := hall
    set U' := U.filter (fun w => w ≠ v ∧ ¬ G.Adj v w) with hU'
    have hcard : U.card ≤ U'.card + d := by
      have hsub : U ⊆ U' ∪ insert v (U.filter (G.Adj v)) := by
        intro w hw
        by_cases h1 : w = v
        · simp [h1]
        by_cases h2 : G.Adj v w
        · simp [h2, hw]
        · simp [hU', hw, h1, h2]
      have h3 := card_le_card hsub
      have h4 := card_union_le U' (insert v (U.filter (G.Adj v)))
      have h5 := card_insert_le v (U.filter (G.Adj v))
      omega
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      exact absurd (isNClique_one.mpr ⟨v, rfl⟩) (hU {v} (by simpa using hv))
    · have hU'free : ∀ s ⊆ U', ¬ Gᶜ.IsNClique n s := by
        intro s hs hcl
        have hins : Gᶜ.IsNClique (n + 1) (insert v s) := hcl.insert (by
          intro b hb
          have := hs hb
          simp only [hU', mem_filter] at this
          exact (compl_adj G v b).mpr ⟨Ne.symm this.2.1, this.2.2⟩)
        apply hU (insert v s) _ hins
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hv
        · exact (mem_filter.mp (hs hx)).1
      obtain ⟨W, hWU, hcW, hdW⟩ := ih hnpos U' hU'free
      refine ⟨W, hWU.trans (filter_subset _ _), ?_, hdW⟩
      have e : (n + 1) * d = n * d + d := by ring
      rw [e]; omega

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R2_H1_R1.H1 := by
  classical
  intro n m G hn hm hcycle _ hind
  let d := (m - 1) / n
  have hb : n * d ≤ m - 1 := by
    simpa [d, Nat.mul_comm] using Nat.div_mul_le_self (m - 1) n
  have ht : m ≤ n * (d + 1) := by
    have h := Nat.mod_lt (m - 1) (by omega : 0 < n)
    have he := Nat.mod_add_div (m - 1) n
    rw [Nat.mul_add, Nat.mul_one]
    change n * d ≤ m - 1 at hb
    change (m - 1) % n + n * d = m - 1 at he
    omega
  have hfree := mt ((Gᶜ).not_cliqueFree_iff_top_isContained n).mp hind
  push Not at hfree
  obtain ⟨U, _, hU, hdeg⟩ := degree_core G d n hn univ (fun S _ => hfree S)
  rw [card_univ, Fintype.card_fin] at hU
  obtain ⟨c, hc⟩ := card_pos.mp (show 0 < U.card by omega)
  let N := U.filter (G.Adj c)
  let row (v : Fin m) := (U.filter (G.Adj v)).erase c
  let B := insert c (N ∪ N.biUnion row)
  have hdisj : (N : Set (Fin m)).PairwiseDisjoint row := by
    intro v hv w hw hvw
    apply Finset.disjoint_left.mpr
    intro z hzv hzw
    obtain ⟨hzc, hzv'⟩ := mem_erase.mp hzv
    have hcv := (mem_filter.mp (show v ∈ N from hv)).2
    have hcw := (mem_filter.mp (show w ∈ N from hw)).2
    exact hvw (OMA.R_Erdos159_erdos_159_R2.common_neighbor_unique G hcycle
      hzc.symm hcv ((mem_filter.mp hzv').2.symm) hcw ((mem_filter.mp (mem_erase.mp hzw).2).2.symm))
  have hrow (v : Fin m) (hv : v ∈ N) : d - 1 ≤ (row v).card := by
    have h := mem_filter.mp hv
    have hcv : c ∈ U.filter (G.Adj v) := mem_filter.mpr ⟨hc, h.2.symm⟩
    exact Nat.sub_le_sub_right (hdeg v h.1) 1 |>.trans_eq (card_erase_of_mem hcv).symm
  have hcount : (d - 1) ^ 2 ≤ B.card := calc
    _ ≤ N.card * (d - 1) := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.sub_le _ _) (hdeg c hc))
    _ ≤ (N.biUnion row).card := by
      rw [card_biUnion hdisj, ← sum_const_nat (m := d - 1) (by intros; rfl : ∀ x ∈ N, (d - 1) = d - 1)]
      exact sum_le_sum hrow
    _ ≤ B.card := card_le_card (subset_union_right.trans (subset_insert _ _))
  refine ⟨B, c, ⟨mem_insert_self _ _, ?_⟩, ?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact Or.inl rfl
    rcases mem_union.mp hz with hzN | hz₂
    · exact Or.inr (Or.inl (mem_filter.mp hzN).2)
    obtain ⟨v, hv, hzv⟩ := mem_biUnion.mp hz₂
    exact Or.inr (Or.inr ⟨v, mem_insert_of_mem (mem_union_left _ hv),
      (mem_filter.mp hv).2, (mem_filter.mp (mem_erase.mp hzv).2).2⟩)
  have hsquare : ((d - 1 : ℕ) : ℝ) ^ 2 ≤ (B.card : ℝ) := by exact_mod_cast hcount
  have hs := (Real.le_sqrt (by positivity) (by positivity)).mpr hsquare
  have hd : d + 1 ≤ 2 * ((d - 1) + 1) := by omega
  have hn' : (0 : ℝ) ≤ n := by positivity
  calc
    (m : ℝ) ≤ (n : ℝ) * ((d : ℝ) + 1) := by exact_mod_cast ht
    _ ≤ (n : ℝ) * (2 * (((d - 1 : ℕ) : ℝ) + 1)) := by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hn'
    _ ≤ 2 * (n : ℝ) * (Real.sqrt (B.card : ℝ) + 1) := by
      rw [← mul_assoc, mul_comm (n : ℝ) 2]
      gcongr
