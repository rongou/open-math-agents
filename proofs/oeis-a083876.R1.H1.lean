import OMAReductions.R_oeis_a083876_R1
import Mathlib

-- Step oeis-a083876.R1.H1. Credit: OEIS A083876; proof by claude-code (agent S2b).

/-!
Let `P = prime(n)`. If `k` is a Carmichael number with `minFac k > P`, every base `2 ≤ b ≤ P` satisfies
`b < minFac k`, hence is coprime to `k` (`Nat.coprime_of_lt_minFac`), so `b^(k-1) % k = 1`.
If `m > 1` satisfies `b^(m-1) % m = 1` for all `2 ≤ b ≤ P` but `q = minFac m ≤ P`, then `q` is prime, `q ∣ m`
and `q ∣ q^(m-1)`, so `q ∣ q^(m-1) % m = 1` (`Nat.dvd_mod_iff`), which is absurd.
-/

open OMA.S_oeis_a083876

theorem OMA.solution : OMA.R_oeis_a083876_R1.H1 := by
  intro n hn
  refine ⟨?_, ?_⟩
  · intro k hk hmin
    obtain ⟨hk1, hkp, hkb⟩ := hk
    refine ⟨hk1, hkp, ?_⟩
    intro b hb2 hbP
    apply hkb
    exact (Nat.coprime_of_lt_minFac (by omega) (by omega)).symm
  · intro m hm
    obtain ⟨hm1, hmp, hmb⟩ := hm
    by_contra hle
    push_neg at hle
    have hq : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
    have hq2 := hq.two_le
    have h1 := hmb (Nat.minFac m) hq2 hle
    have hdm : Nat.minFac m ∣ m := Nat.minFac_dvd m
    have hdp : Nat.minFac m ∣ Nat.minFac m ^ (m - 1) := dvd_pow_self _ (by omega)
    have hd1 : Nat.minFac m ∣ Nat.minFac m ^ (m - 1) % m := (Nat.dvd_mod_iff hdm).mpr hdp
    rw [h1] at hd1
    have := Nat.le_of_dvd one_pos hd1
    omega
