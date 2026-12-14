import OMAReductions.R_oeis_a105402_R1
open Finset
open OMA.S_oeis_a105402

theorem OMA.solution : OMA.R_oeis_a105402_R1.H1 := by
  intro k hk _ _ _ hpp
  obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
  obtain ⟨_, hsub⟩ := hk
  have hsig : ArithmeticFunction.sigma 1 (p ^ e) = ∑ i ∈ range (e + 1), p ^ i :=
    ArithmeticFunction.sigma_one_apply_prime_pow hp
  have hsplit : ∑ i ∈ range (e + 1), p ^ i = (∑ i ∈ range e, p ^ (i + 1)) + 1 := by
    rw [sum_range_succ']; simp
  have hdvd : p ∣ ∑ i ∈ range e, p ^ (i + 1) :=
    dvd_sum (fun i _ => dvd_pow_self p (Nat.succ_ne_zero i))
  have hgt : ArithmeticFunction.sigma 1 (p ^ e) ≠ 1 := by
    rw [hsig, hsplit]
    have : 0 < ∑ i ∈ range e, p ^ (i + 1) := by
      apply sum_pos (fun i _ => pow_pos hp.pos _)
      exact ⟨0, mem_range.2 he⟩
    omega
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hgt
  have hq0 : ArithmeticFunction.sigma 1 (p ^ e) ≠ 0 := by
    rw [hsig, hsplit]; omega
  have hqmem : q ∈ (p ^ e).primeFactors := hsub (Nat.mem_primeFactors.2 ⟨hq, hqd, hq0⟩)
  rw [Nat.primeFactors_prime_pow he.ne' hp, mem_singleton] at hqmem
  subst hqmem
  rw [hsig, hsplit] at hqd
  have : q ∣ 1 := (Nat.dvd_add_right hdvd).1 hqd
  exact hq.one_lt.ne' (Nat.dvd_one.1 this)
