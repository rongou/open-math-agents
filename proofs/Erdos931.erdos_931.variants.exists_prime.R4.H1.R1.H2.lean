import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R4_H1_R1
import Mathlib.NumberTheory.Bertrand

/-!
# The long-window case of Erdős Problem 931
-/

open Finset

/-- In a long window, a Bertrand prime above the gap would divide only the second block. -/
theorem OMA.solution : OMA.R_Erdos931_erdos_931_variants_exists_prime_R4_H1_R1.H2 := by
  intro k n m hk hnm hwindow hsupp
  by_cases hn : n = 0
  · exact ⟨2, Nat.prime_two, by omega, by omega⟩
  obtain ⟨p, hp, hnp, hpn⟩ := Nat.exists_prime_lt_and_le_two_mul n hn
  refine ⟨p, hp, hnp.le, ?_⟩
  by_contra! hmp
  have hindex : p - m ∈ Icc 1 k := mem_Icc.mpr ⟨by omega, by omega⟩
  have hright : p ∣ ∏ j ∈ Icc 1 k, (m + j) := by
    have hdvd := dvd_prod_of_mem (fun j : ℕ => m + j) hindex
    rw [Nat.add_sub_of_le hmp.le] at hdvd
    exact hdvd
  have hleft := (hsupp p hp (by omega)).mpr hright
  obtain ⟨i, hi, hdvd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hleft
  obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
  have := Nat.le_of_dvd (by omega : 0 < n + i) hdvd
  omega
