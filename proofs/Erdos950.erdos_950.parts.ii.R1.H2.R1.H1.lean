import OMAReductions.R_Erdos950_erdos_950_parts_ii_R1_H2_R1

/-! The product of all positive prime shifts is a common denominator for their reciprocal sum. -/

open Finset

theorem OMA.solution : OMA.R_Erdos950_erdos_950_parts_ii_R1_H2_R1.H1 := by
  intro bounds M N
  obtain ⟨n, hn, h⟩ := bounds M N
  refine ⟨n, hn, ?_⟩
  let S := (Icc 1 n).filter (fun d => Nat.Prime (n - d))
  let P := ∏ d ∈ S, d
  have hP : 0 < P := Finset.prod_pos fun d hd => (mem_Icc.mp (mem_filter.mp hd).1).1
  have hPq : (0 : ℚ) < P := by exact_mod_cast hP
  change M * P ≤ ∑ d ∈ S, P / d at h
  change (M : ℚ) ≤ ∑ d ∈ S, (1 : ℚ) / d
  apply (mul_le_mul_iff_right₀ hPq).mp
  rw [Finset.mul_sum]
  calc
    (P : ℚ) * M = ((M * P : ℕ) : ℚ) := by push_cast; ring
    _ ≤ ((∑ d ∈ S, P / d : ℕ) : ℚ) := by exact_mod_cast h
    _ = ∑ d ∈ S, (P : ℚ) * (1 / (d : ℚ)) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro d hd
      have hdP : d ∣ P := Finset.dvd_prod_of_mem id hd
      rw [Nat.cast_div_charZero hdP]
      ring
