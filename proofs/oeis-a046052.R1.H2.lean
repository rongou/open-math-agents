import OMAReductions.R_oeis_a046052_R1
import Mathlib

-- Step oeis-a046052.R1.H2: hypothesis H2 of reduction oeis-a046052.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.AuxStep

theorem len_ge_two (k : ℕ) (h2 : 2 ≤ k) (hnp : ¬ k.Prime) :
    2 ≤ k.primeFactorsList.length := by
  have hk0 : k ≠ 0 := by omega
  have hprod : k.primeFactorsList.prod = k := Nat.prod_primeFactorsList hk0
  obtain ⟨q, rest, hlist⟩ : ∃ q rest, k.primeFactorsList = q :: rest := by
    cases h : k.primeFactorsList with
    | nil => rw [h, List.prod_nil] at hprod; omega
    | cons q rest => exact ⟨q, rest, rfl⟩
  have hq : Nat.Prime q := Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp)
  cases rest with
  | nil =>
      rw [hlist] at hprod
      simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
      exfalso
      exact hnp (hprod ▸ hq)
  | cons r rest =>
      rw [hlist]
      simp only [List.length_cons]
      omega

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a046052_R1.H2 := by
  unfold OMA.R_oeis_a046052_R1.H2 OMA.S_oeis_a046052.a OMA.S_oeis_a046052.fermat
  apply OMA.AuxStep.len_ge_two
  · norm_num
  · intro hp
    have h : (641 : ℕ) ∣ 2 ^ 2 ^ 5 + 1 := by norm_num
    rcases (Nat.dvd_prime hp).1 h with h1 | h1 <;> norm_num at h1
