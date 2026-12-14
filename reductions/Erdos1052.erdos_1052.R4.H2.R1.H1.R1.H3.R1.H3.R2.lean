import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1_H3_R2

open Finset

-- Each selected prime power contributes one factor of p to the unitary sum.
def H1 : Prop :=
  ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p.Prime → 2 < p →
    ∀ S ⊆ n.primeFactors, (∀ q ∈ S,
      n.factorization q % 4 = 2 ∧ p ∣ (q ^ 2 + 1) / 2) →
      S.card ≤ n.factorization p

-- Uniformly exclude high prime powers in this congruence class.
def H2 : Prop :=
  ∃ C : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors →
    p % 4 = 1 → p ≠ 5 → n.factorization p ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1.H3 := by
  rintro h ⟨C, hc⟩
  refine ⟨C, fun n p hn hp hr => ?_⟩
  have prime := Nat.prime_of_mem_primeFactors hp
  have lower := prime.two_le
  let S := n.primeFactors.filter fun q => 11 ≤ q ∧ n.factorization q % 4 = 2 ∧
    (q % 5 = 1 ∨ q % 5 = 4) ∧ ((q ^ 2 + 1) / 2).minFac = p
  change S.card ≤ C
  by_cases hs : S.Nonempty
  · have data_q (q : ℕ) (hq : q ∈ S) := (mem_filter.mp hq).2
    have dvd_q (q : ℕ) (hq : q ∈ S) : p ∣ (q ^ 2 + 1) / 2 := by
      rw [← (data_q q hq).2.2.2]
      exact Nat.minFac_dvd _
    apply le_trans (h n p hn prime (by omega) S (filter_subset _ _) (by
      intro q hq
      exact ⟨(data_q q hq).2.1, dvd_q q hq⟩))
    apply hc n p hn hp hr
    rintro rfl
    obtain ⟨q, hq⟩ := hs
    have hd := dvd_q q hq
    have hodd := (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).eq_two_or_odd
    have hlarge := (data_q q hq).1
    have hpar : q % 2 = 1 := by rcases hodd with he | he <;> omega
    have heven : (q ^ 2 + 1) % 2 = 0 := by simp [Nat.add_mod, Nat.pow_mod q 2 2, hpar]
    have hmod : (q ^ 2 + 1) % 5 = 2 := by
      rcases (data_q q hq).2.2.1 with he | he <;>
        simp [Nat.add_mod, Nat.pow_mod q 2 5, he]
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1_H3_R2
