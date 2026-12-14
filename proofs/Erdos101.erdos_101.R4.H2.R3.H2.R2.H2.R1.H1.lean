import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R2_H2_R1

open Finset EuclideanGeometry
open scoped Classical

private lemma ordered_count {α : Type*} (S : Finset α) (x : α → ℝ) :
    S.card ^ 2 ≤ 2 * ∑ a ∈ S, (S.filter fun b => x b ≤ x a).card := by
  classical
  have flip : (∑ a ∈ S, (S.filter fun b => x a ≤ x b).card) =
      ∑ a ∈ S, (S.filter fun b => x b ≤ x a).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun a b => x a ≤ x b)
  have bound (a : α) : S.card ≤ (S.filter fun b => x a ≤ x b).card +
      (S.filter fun b => x b ≤ x a).card := by
    apply le_trans _ (card_union_le ..)
    apply card_le_card
    intro b hb
    rcases le_total (x a) (x b) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hb,h⟩)
  simpa [sum_add_distrib, flip, sq, two_mul] using sum_le_sum (fun a (_ : a ∈ S) => bound a)

private lemma below_cut (S : Finset ℝ) (x : ℝ) :
    ∃ t < x, ∀ y ∈ S, y < x → y < t := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨x-1, by linarith, by simp⟩
  | insert a S _ ih =>
    obtain ⟨t, ht, h⟩ := ih
    by_cases ha : a < x
    · obtain ⟨u, hu, hx⟩ := exists_between (max_lt ha ht)
      exact ⟨u, hx, fun y hy hyx => (mem_insert.mp hy).elim
        (fun e => e ▸ (le_max_left _ _).trans_lt hu)
        (fun m => (h y m hyx).trans_le ((le_max_right _ _).trans hu.le))⟩
    · exact ⟨t, ht, fun y hy hyx => h y ((mem_insert.mp hy).resolve_left
        (fun e => ha (e ▸ hyx))) hyx⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R2_H2_R1.H1 := by
  classical
  intro ρ hρ
  refine ⟨ρ^2/2, by positivity, 1, ?_⟩
  intro V Q hV _ ends unique dense
  let L (q : ℝ² × ℝ² × ℝ² × ℝ²) := q.2.1
  let R (q : ℝ² × ℝ² × ℝ² × ℝ²) := q.2.2.1
  let F (a : ℝ²) := Q.filter fun q => L q = a
  let crosses (q : ℝ² × ℝ² × ℝ² × ℝ²) (v : ℝ²) := L q 0 < v 0 ∧ v 0 ≤ R q 0
  let width q := (V.filter (crosses q)).card
  let count (v : ℝ²) := (Q.filter fun q => crosses q v).card
  have localBound (a : ℝ²) : (F a).card ^ 2 ≤ 2 * ∑ q ∈ F a, width q := by
    apply (ordered_count (F a) (fun q => R q 0)).trans
    apply Nat.mul_le_mul_left
    apply sum_le_sum
    intro q hq
    obtain ⟨_, hqa⟩ := mem_filter.mp hq
    apply card_le_card_of_injOn R
    · intro r hr
      obtain ⟨hm, hle⟩ := mem_filter.mp hr
      obtain ⟨hrQ, hra⟩ := mem_filter.mp hm
      have h := ends r hrQ
      exact mem_filter.mpr ⟨h.2.1, (hqa.trans hra.symm) ▸ h.2.2, hle⟩
    · intro r hr s hs heq
      obtain ⟨hrQ, hra⟩ := mem_filter.mp (mem_filter.mp hr).1
      obtain ⟨hsQ, hsa⟩ := mem_filter.mp (mem_filter.mp hs).1
      exact unique hrQ hsQ (Prod.ext (hra.trans hsa.symm) heq)
  have maps : ∀ q ∈ Q, L q ∈ V := fun q h => (ends q h).1
  have deg : Q.card = ∑ a ∈ V, (F a).card := card_eq_sum_card_fiberwise maps
  have incidence : (∑ q ∈ Q, width q) = ∑ v ∈ V, count v :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow crosses
  have upper := sum_le_sum (fun a (_ : a ∈ V) => localBound a)
  simp only [← mul_sum] at upper
  change _ ≤ 2 * ∑ a ∈ V, ∑ q ∈ Q.filter (fun q => L q = a), width q at upper
  rw [sum_fiberwise_of_maps_to maps, incidence] at upper
  have cs : Q.card ^ 2 ≤ V.card * ∑ a ∈ V, (F a).card ^ 2 := by
    rw [deg]
    exact sq_sum_le_card_mul_sum_sq
  have total : (Q.card : ℝ)^2 ≤ V.card * (2 * ∑ v ∈ V, (count v : ℝ)) := by
    exact_mod_cast cs.trans (Nat.mul_le_mul_left _ upper)
  have pos : (0 : ℝ) < V.card := by exact_mod_cast hV
  have averaged : ∑ _v ∈ V, (ρ^2/2 * (V.card : ℝ)^2) ≤ ∑ v ∈ V, (count v : ℝ) := by
    simp only [sum_const, nsmul_eq_mul]
    apply le_of_mul_le_mul_left (a := 2 * (V.card : ℝ)) _ (by positivity)
    nlinarith [sq_le_sq' (by linarith [show 0 ≤ ρ * (V.card : ℝ)^2 by positivity]) dense]
  obtain ⟨v, _, hv⟩ := Finset.exists_le_of_sum_le (card_pos.mp hV) averaged
  obtain ⟨t, ht, below⟩ := below_cut (V.image fun p => p 0) (v 0)
  refine ⟨t, hv.trans ?_⟩
  exact_mod_cast card_le_card (show (Q.filter fun q => crosses q v) ⊆ _ from by
    intro q hq
    obtain ⟨hm, hl, hr⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hm, below _ (mem_image_of_mem _ (maps q hm)) hl, ht.trans_le hr⟩)
