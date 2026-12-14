import OMAReductions.R_oeis_a373616_R1_H1_R1
import Mathlib

/-!
Sorted-divisor gap criterion for practical numbers (Stewart, Sierpinski).
Forward: the representation of d - 1 uses only divisors below d.
Backward: a finset whose elements never exceed one plus the sum of the
smaller elements represents every number up to its total; the total of the
divisors of p is at least p.
-/

namespace OMAW_a373616_crit

open OMA.S_oeis_a373616

/-- Every number up to the total of a complete finset is a sum of some of its elements. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a373611.R2.lean (via LTS Wiki)
lemma complete_subsetSum (S : Finset ℕ) (hS : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y)) :
    ∀ N ≤ ∑ y ∈ S, y, ∃ T ⊆ S, ∑ y ∈ T, y = N := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro N hN
    exact ⟨∅, Finset.empty_subset _, by simp at hN ⊢; omega⟩
  | insert M S hlt ih =>
    have hMS : M ∉ S := fun h => lt_irrefl _ (hlt M h)
    have hS' : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y) := by
      intro x hx
      have h1 := hS x (Finset.mem_insert_of_mem hx)
      have hxM := hlt x hx
      rwa [Finset.filter_insert, if_neg (by omega)] at h1
    have hM := hS M (Finset.mem_insert_self M S)
    rw [Finset.filter_insert, if_neg (lt_irrefl M), Finset.filter_true_of_mem hlt] at hM
    intro N hN
    rw [Finset.sum_insert hMS] at hN
    by_cases h : N ≤ ∑ y ∈ S, y
    · obtain ⟨T, hT, hsum⟩ := ih hS' N h
      exact ⟨T, hT.trans (Finset.subset_insert M S), hsum⟩
    · obtain ⟨T, hT, hsum⟩ := ih hS' (N - M) (by omega)
      refine ⟨insert M T, Finset.insert_subset_insert M hT, ?_⟩
      have hMT : M ∉ T := fun h => hMS (hT h)
      rw [Finset.sum_insert hMT, hsum]
      omega

/-- The divisors of a practical number satisfy the gap criterion. -/
theorem crit_of_practical {p : ℕ} (hp : IsPractical p) :
    ∀ x ∈ p.divisors, x ≤ (∑ y ∈ p.divisors.filter (· < x), y) + 1 := by
  intro x hx
  have hxp : x ≤ p := Nat.divisor_le hx
  have hx0 : 0 < x := Nat.pos_of_mem_divisors hx
  obtain ⟨T, hT, hsum⟩ := hp.2 (x - 1) (by omega)
  have hsub : T ⊆ p.divisors.filter (· < x) := by
    intro d hd
    rw [Finset.mem_filter]
    refine ⟨hT hd, ?_⟩
    have hdle : d ≤ ∑ i ∈ T, i :=
      Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    omega
  have h2 : ∑ i ∈ T, i ≤ ∑ y ∈ p.divisors.filter (· < x), y :=
    Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  omega

/-- The gap criterion makes a positive number practical. -/
theorem practical_of_crit {p : ℕ} (hp : 0 < p)
    (h : ∀ d ∈ p.divisors, d ≤ (∑ a ∈ p.divisors.filter (· < d), a) + 1) :
    IsPractical p := by
  refine ⟨hp, ?_⟩
  intro m hm
  have hS : ∀ x ∈ p.divisors, x ≤ 1 + ∑ y ∈ p.divisors.filter (· < x), y := by
    intro x hx
    have hx' := h x hx
    omega
  have hpS : p ≤ ∑ y ∈ p.divisors, y :=
    Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i)
      (Nat.mem_divisors_self p hp.ne')
  exact complete_subsetSum p.divisors hS m (by omega)

end OMAW_a373616_crit

theorem OMA.solution : OMA.R_oeis_a373616_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a373616_R1_H1_R1.H1
  intro p
  constructor
  · intro hp
    exact ⟨hp.1, OMAW_a373616_crit.crit_of_practical hp⟩
  · rintro ⟨hp, h⟩
    exact OMAW_a373616_crit.practical_of_crit hp h
