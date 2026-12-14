import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H2_R3_H2_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R51.H2.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R51.H2.R3.H2.R1.H2.R1
-- Credit: @MatEE404
-- H1 := the sum over d in [1, N] of the squared number of 3-term progressions a, a+d, a+2d in A
-- is at most |A|^3.
-- Proof: each count c_d is at most |A|, and the sum of the c_d is at most |A|^2 (for fixed a the
-- map d -> a + d is injective into A), so the sum of c_d^2 is at most |A| * |A|^2.

open Finset

lemma OMA.st3_sum_le (N : ℕ) (A : Finset ℕ) :
    ∑ d ∈ Icc 1 N, (A.filter (fun a => a + d ∈ A ∧ a + 2 * d ∈ A)).card ≤ A.card * A.card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ _a ∈ A, A.card := by
        apply Finset.sum_le_sum
        intro a _
        rw [← Finset.card_filter]
        apply Finset.card_le_card_of_injOn (fun d => a + d)
        · intro d hd
          exact (mem_filter.mp hd).2.1
        · intro x _ y _ h
          simpa using h
    _ = A.card * A.card := by rw [sum_const, smul_eq_mul]

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R3_H2_R1_H2_R1.H1 := by
  intro N A
  have h1 : ∀ d, (A.filter (fun a => a + d ∈ A ∧ a + 2 * d ∈ A)).card ≤ A.card :=
    fun d => card_filter_le _ _
  have hn : ∑ d ∈ Icc 1 N, (A.filter (fun a => a + d ∈ A ∧ a + 2 * d ∈ A)).card ^ 2
      ≤ A.card ^ 3 := by
    calc ∑ d ∈ Icc 1 N, (A.filter (fun a => a + d ∈ A ∧ a + 2 * d ∈ A)).card ^ 2
        ≤ ∑ d ∈ Icc 1 N, A.card * (A.filter (fun a => a + d ∈ A ∧ a + 2 * d ∈ A)).card := by
          apply Finset.sum_le_sum
          intro d _
          rw [sq]
          exact Nat.mul_le_mul_right _ (h1 d)
      _ = A.card * ∑ d ∈ Icc 1 N, (A.filter (fun a => a + d ∈ A ∧ a + 2 * d ∈ A)).card := by
          rw [Finset.mul_sum]
      _ ≤ A.card * (A.card * A.card) := Nat.mul_le_mul_left _ (OMA.st3_sum_le N A)
      _ = A.card ^ 3 := by ring
  exact_mod_cast hn
