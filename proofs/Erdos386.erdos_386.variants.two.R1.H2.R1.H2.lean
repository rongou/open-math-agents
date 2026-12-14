import OMAReductions.R_Erdos386_erdos_386_variants_two_R1_H2_R1
import Mathlib

/-!
# Erdős 386 — step `variants.two.R1.H2.R1.H2`: primes in a value interval are a prime-enumeration interval

The open step `H2` of the merged reduction `Erdos386.erdos_386.variants.two.R1.H2.R1`
says that for any value interval `[a, b]`, the primes lying in it are exactly the
primes `Nat.nth Nat.Prime i` for an index interval `[p, q)`.

Proof: take `p = Nat.count Nat.Prime a` and `q = Nat.count Nat.Prime (b + 1)`.
For a prime `r`, the count `Nat.count Nat.Prime r` is the index of `r` in the
increasing enumeration (`Nat.nth_count`), and Mathlib's
`Nat.count_le_iff_le_nth` turns `a ≤ r` and `r ≤ b` into the corresponding
bounds on that index (and back).
-/

open Finset

namespace Erdos386Step

theorem primes_interval_eq_nth_Ico (a b : ℕ) :
    ∃ p q : ℕ, (Icc a b).filter Nat.Prime = (Ico p q).image (Nat.nth Nat.Prime) := by
  have hi := Nat.infinite_setOfPred_prime
  refine ⟨Nat.count Nat.Prime a, Nat.count Nat.Prime (b + 1), ?_⟩
  ext r
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨har, hrb⟩, hpr⟩
    refine ⟨Nat.count Nat.Prime r, ⟨Nat.count_monotone Nat.Prime har, ?_⟩,
      Nat.nth_count hpr⟩
    -- `count r < count (b+1)` because `r < b+1`
    by_contra hle
    have hmono := (Nat.count_le_iff_le_nth hi).mp (le_of_not_gt hle)
    rw [Nat.nth_count hpr] at hmono
    omega
  · rintro ⟨i, ⟨hpi, hiq⟩, rfl⟩
    have hpr : (Nat.nth Nat.Prime i).Prime := Nat.nth_mem_of_infinite hi i
    refine ⟨⟨?_, ?_⟩, hpr⟩
    · exact (Nat.count_le_iff_le_nth hi).mp hpi
    · by_contra hlt
      have hb : b + 1 ≤ Nat.nth (fun p => Nat.Prime p) i :=
        Nat.succ_le_of_lt (Nat.lt_of_not_le hlt)
      have hle := (Nat.count_le_iff_le_nth hi (a := b + 1) (b := i)).mpr hb
      exact absurd hle (not_le_of_gt hiq)

end Erdos386Step

theorem OMA.solution : OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R1.H2 :=
  Erdos386Step.primes_interval_eq_nth_Ico
