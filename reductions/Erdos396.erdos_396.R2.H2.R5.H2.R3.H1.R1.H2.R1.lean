import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1

/-! Split the exceptional prime divisors of the next offset at the three-quarter power. -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1

open Finset
open scoped Classical

/-- At most half the smooth prefixes have an exceptional prime in the middle range. -/
def H1 : Prop := ∀ k M : ℕ, k + 2 < M → ∃ N : ℕ, ∀ T ≥ N,
  let n := fun t : ℕ => M * (t + 1) - 1
  let S := (range T).filter (fun t => ∀ i ≤ k, ∀ p : ℕ, p.Prime →
    p ∣ n t - i → p * p ≤ 2 * n t)
  2 * (S.filter (fun t => ∃ p : ℕ, p.Prime ∧ p ∣ n t - (k + 1) ∧
    2 * n t < p * p ∧ p ^ 4 ≤ (n t) ^ 3)).card ≤ S.card

/-- At most a third of the smooth prefixes have an exceptional prime in the upper range. -/
def H2 : Prop := ∀ k M : ℕ, k + 2 < M → ∃ N : ℕ, ∀ T ≥ N,
  let n := fun t : ℕ => M * (t + 1) - 1
  let S := (range T).filter (fun t => ∀ i ≤ k, ∀ p : ℕ, p.Prime →
    p ∣ n t - i → p * p ≤ 2 * n t)
  3 * (S.filter (fun t => ∃ p : ℕ, p.Prime ∧ p ∣ n t - (k + 1) ∧
    2 * n t < p * p ∧ (n t) ^ 3 < p ^ 4)).card ≤ S.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1.H2 := by
  classical
  intro hmid hlarge k
  refine ⟨6, by decide, fun M hM => ?_⟩
  obtain ⟨A, ha⟩ := hmid k M hM
  obtain ⟨B, hb⟩ := hlarge k M hM
  refine ⟨max A B, fun T ht => ?_⟩
  let n := fun t : ℕ => M * (t + 1) - 1
  let P := fun (i t : ℕ) => ∀ p : ℕ, p.Prime → p ∣ n t - i → p * p ≤ 2 * n t
  let S := (range T).filter (fun t => ∀ i ≤ k, P i t)
  let E := fun t p : ℕ => p.Prime ∧ p ∣ n t - (k + 1) ∧ 2 * n t < p * p
  let U := S.filter (fun t => ∃ p, E t p ∧ p ^ 4 ≤ (n t) ^ 3)
  let V := S.filter (fun t => ∃ p, E t p ∧ (n t) ^ 3 < p ^ 4)
  let J := (range T).filter (fun t => (∀ i ≤ k, P i t) ∧ P (k + 1) t)
  have hu : 2 * U.card ≤ S.card := by
    simpa [U, E, and_assoc, S, P, n] using ha T (le_trans (le_max_left _ _) ht)
  have hv : 3 * V.card ≤ S.card := by
    simpa [V, E, and_assoc, S, P, n] using hb T (le_trans (le_max_right _ _) ht)
  have cover : S ⊆ J ∪ (U ∪ V) := by
    intro t hs
    obtain ⟨hr, hpre⟩ := mem_filter.mp hs
    by_cases h : P (k + 1) t
    · exact mem_union_left _ (mem_filter.mpr ⟨hr, hpre, h⟩)
    · dsimp [P] at h
      push Not at h
      obtain ⟨p, hp, hd, hbad⟩ := h
      have he : E t p := ⟨hp, hd, hbad⟩
      apply mem_union_right
      rcases le_or_gt (p ^ 4) ((n t) ^ 3) with hm | hl
      · exact mem_union_left _ (mem_filter.mpr ⟨hs, p, he, hm⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hs, p, he, hl⟩)
  have hc := (card_le_card cover).trans (card_union_le J (U ∪ V))
  have huv := card_union_le U V
  have hj : S.card ≤ 6 * J.card := by omega
  have hsingle : ((range T).filter (P (k + 1))).card ≤ T :=
    (card_le_card (filter_subset _ _)).trans_eq (card_range T)
  calc
    S.card * ((range T).filter (P (k + 1))).card ≤ (6 * J.card) * T :=
      Nat.mul_le_mul hj hsingle
    _ = 6 * T * J.card := by ring

end OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1
