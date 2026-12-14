import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R1_H1_R1
open Finset

/-!
# Some translate of an initial segment meets A in its average share

Step H2 of reduction R11.H2.R1.H1.R1 of Erdős 142 (reduction by @bennybuoy): for a prime p, N ≤ p
and A ⊆ ZMod p there are t and S ⊆ {0, ..., N-1} with N |A| ≤ p |S| and t + x ∈ A for all x ∈ S.
Elementary averaging.

Proof. for each t let S_t be the set of x < N with t + x ∈ A. Summing over t and exchanging the
sums gives Σ_t |S_t| = N |A|, since t ↦ t + x is a bijection of ZMod p. If p |S_t| < N |A| for
every t, summing over the p values of t would give p N |A| < p N |A|.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R1_H1_R1.H2 := by
  intro p N hp _ A
  haveI : Fact p.Prime := ⟨hp⟩
  classical
  have hsum : ∑ t : ZMod p, ((range N).filter (fun x : ℕ => t + (x : ZMod p) ∈ A)).card
      = N * A.card := by
    simp only [card_filter]
    rw [sum_comm]
    have hx : ∀ x ∈ range N,
        (∑ t : ZMod p, if t + (x : ZMod p) ∈ A then 1 else 0) = A.card := by
      intro x _
      rw [← card_filter]
      apply card_bij (fun t _ => t + (x : ZMod p))
      · intro t ht
        exact (mem_filter.mp ht).2
      · intro a _ b _ h
        exact add_right_cancel h
      · intro b hb
        exact ⟨b - x, mem_filter.mpr ⟨mem_univ _, by simpa using hb⟩, by simp⟩
    rw [sum_congr rfl hx, sum_const, card_range, smul_eq_mul]
  by_contra hcon
  push Not at hcon
  have hlt : ∀ t : ZMod p,
      p * ((range N).filter (fun x : ℕ => t + (x : ZMod p) ∈ A)).card < N * A.card := by
    intro t
    by_contra h
    obtain ⟨x, hx, hxA⟩ := hcon t _ (filter_subset _ _) (not_lt.mp h)
    exact hxA (mem_filter.mp hx).2
  have h := sum_lt_sum_of_nonempty univ_nonempty (fun t _ => hlt t)
  rw [← mul_sum, hsum, sum_const, card_univ, ZMod.card, smul_eq_mul] at h
  exact lt_irrefl _ h
