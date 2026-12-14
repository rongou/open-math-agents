import OMAReductions.R_oeis_a014092_R1_H2_R1_H2_R1

-- Step oeis-a014092.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a014092.R1.H2.R1.H2.R1
-- H1 := ∀ n : ℕ, 750 < n → n ≤ 1500 → IsNotSumOfTwoPrimes n → Odd n
-- Certificate: every even n in (750, 1500] is a sum of two primes; a Bool trial-division test
-- (divisors below 40) is proved sound for numbers below 1600 and the search runs in the kernel.

section P2GB

def p2_pb (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range 40).all (fun d => decide (d < 2) || decide (p < d * d) || p % d != 0)

theorem p2_pb_sound (p : ℕ) (hp : p < 1600) (h : p2_pb p = true) : p.Prime := by
  simp only [p2_pb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hm := Nat.minFac_sq_le_self (by omega) hnp
  have hmp := Nat.minFac_prime (show p ≠ 1 by omega)
  have hm2 := hmp.two_le
  have hdvd := Nat.minFac_dvd p
  have hlt : p.minFac < 40 := by
    by_contra hge
    push_neg at hge
    nlinarith
  rcases hall _ hlt with (h1 | h1) | h1
  · omega
  · nlinarith
  · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)

def p2_chk : Bool :=
  (List.range 1501).all (fun n => decide (n ≤ 750) || n % 2 == 1 ||
    (List.range n).any (fun p => p2_pb p && p2_pb (n - p)))

theorem p2_cert : p2_chk = true := by
  decide +kernel

end P2GB

theorem OMA.solution : OMA.R_oeis_a014092_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 hs
  have hc := p2_cert
  simp only [p2_chk, List.all_eq_true, List.mem_range] at hc
  have h := hc n (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true] at h
  rcases h with (h | h) | ⟨p, hp, hp1, hp2⟩
  · omega
  · exact Nat.odd_iff.mpr h
  · exact absurd (by omega : p + (n - p) = n)
      (hs p (n - p) (p2_pb_sound p (by omega) hp1) (p2_pb_sound _ (by omega) hp2))
