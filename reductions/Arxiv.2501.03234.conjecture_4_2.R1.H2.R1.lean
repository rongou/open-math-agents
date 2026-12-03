import OMAReductions.R_Arxiv_2501_03234_conjecture_4_2_R1
import Mathlib

/-!
Reduction Arxiv.2501.03234.conjecture_4_2.R1.H2.R1 of step
`Arxiv.2501.03234.conjecture_4_2.R1.H2`.

The step asks that, for a prime at least 100000 lying below half of the odd-harmonic main term,
the stronger bound `2p < S(p)` holds. The open core states the same implication with the
main-term comparison written explicitly as `4p < M(p)`; the proved public lemma
`odd_harmonic_gt_four` of the parent reduction, together with its proved `main_term`, supplies
that comparison. Both hypotheses are load-bearing: the core cannot be applied without the
bridged inequality, and the bridged inequality alone gives no information about `S(p)`.

Credit: @PetrouilFan
-/

namespace OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R1

open Finset

/-- Open core: the target implication under an explicit main-term comparison. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 ≤ p →
    2 * ((Arxiv.«2501.03234».S p : ℤ) : ℚ) < ∑ a ∈ (Ico 1 p).filter Odd, (p : ℚ) / a →
    4 * (p : ℚ) < ∑ a ∈ (Ico 1 p).filter Odd, (p : ℚ) / a →
      2 * (p : ℤ) < Arxiv.«2501.03234».S p

/-- Upstream-proved bridge (`odd_harmonic_gt_four`, parent R1.lean): the odd harmonic sum with
    at least `3 * 2 ^ 10` terms exceeds 4. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 * 2 ^ 10 ≤ n → (4 : ℚ) < ∑ k ∈ Finset.range n, (1 : ℚ) / (2 * (k : ℚ) + 1)

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_4_2_R1.H2 := by
  intro hcore hharm p hp hbig hex
  apply hcore p hp hbig hex
  have hpne : p ≠ 2 := by omega
  have hodd : Odd p := hp.odd_of_ne_two hpne
  rcases hodd with ⟨n, rfl⟩
  have hn : 3 * 2 ^ 10 ≤ n := by
    norm_num
    omega
  have hharm' : (4 : ℚ) < ∑ k ∈ Finset.range n, (1 : ℚ) / (2 * (k : ℚ) + 1) := hharm n hn
  have hm := OMA.R_Arxiv_2501_03234_conjecture_4_2_R1.main_term n
  have hpos : (0 : ℚ) < ((2 * n + 1 : ℕ) : ℚ) := by positivity
  have hmul := mul_lt_mul_of_pos_left hharm' hpos
  rw [hm]
  simpa [mul_comm] using hmul

end OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R1
