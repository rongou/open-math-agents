import OMAReductions.R_Erdos950_erdos_950_parts_iii_R1_H2_R1

/-!
For positive denominators, multiplication by their product preserves the inequality and
turns every reciprocal into an exact natural quotient.

Source of the statement: main reduction Erdos950.erdos_950.parts.iii.R1.H2.R1.
SPDX-License-Identifier: Apache-2.0
-/

private theorem clear_denominators (s : Finset ℕ) (hs : ∀ d ∈ s, 0 < d) (m L : ℕ) :
    (m : ℚ) * (∑ d ∈ s, (1 : ℚ) / d) ≤ L ↔
      m * (∑ d ∈ s, (∏ e ∈ s, e) / d) ≤ L * (∏ e ∈ s, e) := by
  let P := ∏ e ∈ s, e
  have hP : 0 < P := Finset.prod_pos hs
  have hPQ : 0 < (P : ℚ) := by exact_mod_cast hP
  have hsum : (∑ d ∈ s, (1 : ℚ) / d) * P = ((∑ d ∈ s, P / d : ℕ) : ℚ) := by
    rw [Finset.sum_mul, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hdiv : d ∣ P := Finset.dvd_prod_of_mem (fun e : ℕ ↦ e) hd
    rw [Nat.cast_div_charZero hdiv]
    ring
  change _ ↔ m * (∑ d ∈ s, P / d) ≤ L * P
  rw [← mul_le_mul_iff_left₀ hPQ, mul_assoc, hsum]
  exact_mod_cast Iff.rfl

theorem OMA.solution : OMA.R_Erdos950_erdos_950_parts_iii_R1_H2_R1.H1 := by
  intro h m hm
  obtain ⟨N, hN⟩ := h m hm
  refine ⟨N, fun n hn ↦ ?_⟩
  apply (clear_denominators _ _ m _).mpr (hN n hn)
  intro d hd
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
