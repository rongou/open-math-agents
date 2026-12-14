import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R3_H3_R1
open Finset

-- Step Erdos1052.erdos_1052.R8.H2.R3.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R8.H2.R3.H3.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R8_H2_R3_H3_R1.H1 := by
  open OMA.R_Erdos1052_erdos_1052_R8_H2_R3 in
  intro n
  constructor
  · intro h
    exact ⟨h.2, prod_unitary_eq_two_mul h⟩
  · rintro ⟨hp, hs⟩
    have key : ∑ d ∈ filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
      rw [← hs, prod_one_add]
      exact sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
        (fun d hd => mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hp.ne.symm))
        (fun S hS => ppart_mem_udiv hp.ne.symm (mem_powerset.mp hS))
        (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
        (fun S hS => primeFactors_ppart (mem_powerset.mp hS))
        (fun d hd => eq_ppart_of_mem_udiv hd)
    rw [← sum_erase_add _ _ (self_mem_udiv hp.ne.symm), ← proper_eq_erase] at key
    exact ⟨by omega, hp⟩