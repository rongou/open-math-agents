import OMAStatements.S_oeis_a394454
import Mathlib
open OMA.S_oeis_a394454
theorem OMA.solution : type_of% @OMA.S_oeis_a394454.main := by
  have d (n p : ℕ) (h : p = n+1) : p ∣ n.centralBinom := h ▸ Nat.succ_dvd_centralBinom n
  refine ⟨fun p hp => Set.infinite_of_forall_exists_gt fun B => ?_, fun B N => ?_⟩
  · have := Nat.mul_le_mul_right (B+1) hp.two_le
    exact ⟨p*(B+1)-1, ⟨by omega, (dvd_mul_right p (B+1)).trans (d _ _ (by omega))⟩, by omega⟩
  · obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (B+N+2)
    exact ⟨p-1, by omega, lt_of_lt_of_le (by simp; omega) (Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (hp.mem_primeFactors (d _ _ (by omega)) (Nat.centralBinom_pos _).ne'))⟩
