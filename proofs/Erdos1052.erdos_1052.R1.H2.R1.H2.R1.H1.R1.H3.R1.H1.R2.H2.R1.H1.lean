import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H2.R1
-- Credit: @KevinBigham
-- In every branch a repeated prime w has odd exponent v, so w + 1 divides 1 + w ^ v, which divides 2 * n.
-- Each of 15391, 15619, 16519, 18121, 21031 then pushes 13, 11 or 59 into n, against the small-prime list.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn S hS _ _ _ _ _ _ _ _ _ hsmall _ _ _ _ _ _ _ _ _ _ _ _ hbr
  exfalso
  have key : ∀ w q : ℕ, w ∈ S → Odd (n.factorization w) → q.Prime → q ≠ 2 → q ∣ w + 1 → q < 2224 →
      q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ) := by
    intro w q hw hodd hq hq2 hqw hlt
    have hwS := (hS w).mp hw
    have hwn : w ∣ n := (dvd_pow_self w (by norm_num)).trans hwS.2.2
    have hmem : w ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hwS.1, hwn, hn.2.ne'⟩
    have h1 : (1 + w ^ n.factorization w) ∣ 2 * n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
      exact Finset.dvd_prod_of_mem (fun i : ℕ => 1 + i ^ n.factorization i) hmem
    have h2 : w + 1 ∣ 1 + w ^ n.factorization w := by
      have h := Odd.nat_add_dvd_pow_add_pow w 1 hodd
      rw [one_pow] at h
      rw [Nat.add_comm 1 (w ^ n.factorization w)]
      exact h
    have h3 : q ∣ 2 * n := hqw.trans (h2.trans h1)
    have h4 : q ∣ n := by
      rcases (Nat.Prime.dvd_mul hq).mp h3 with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h) hq2
      · exact h
    exact hsmall q hq h4 hlt
  rcases hbr with ⟨_, _, _, hSeq, hodd, _⟩ | ⟨_, _, _, z0, w, hSeq, _, _, _, _, hodd, _, hw⟩
  · have hwS : 21031 ∈ S := by rw [hSeq]; simp
    exact absurd (key 21031 11 hwS hodd (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by decide)
  · have hwS : w ∈ S := by rw [hSeq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact absurd (key 15391 13 hwS hodd (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by decide)
    · exact absurd (key 15619 11 hwS hodd (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by decide)
    · exact absurd (key 16519 59 hwS hodd (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by decide)
    · exact absurd (key 18121 13 hwS hodd (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by decide)
    · exact absurd (key 21031 11 hwS hodd (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by decide)
