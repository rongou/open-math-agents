import OMAStatements.S_oeis_a093894
open Finset

/-- A number divisible by 2, 5 or 7 and different from that prime is not prime. -/
theorem OMA.np (n : ℕ)
    (h : (n % 2 = 0 ∧ n ≠ 2) ∨ (n % 5 = 0 ∧ n ≠ 5) ∨ (n % 7 = 0 ∧ n ≠ 7)) :
    ¬ n.Prime := by
  intro hp
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h1)).symm
  · exact h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp (Nat.dvd_of_mod_eq_zero h1)).symm
  · exact h2 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.dvd_of_mod_eq_zero h1)).symm

/-- The divisors of `3 * q`, `q` prime, are among `1, 3, q, 3 * q`. -/
theorem OMA.dvd_three_mul (q d : ℕ) (hq : q.Prime) (hd : d ∣ 3 * q) :
    d = 1 ∨ d = 3 ∨ d = q ∨ d = 3 * q := by
  obtain ⟨y, z, hy, hz, rfl⟩ := (Nat.dvd_mul).mp hd
  rcases (Nat.dvd_prime Nat.prime_three).mp hy with rfl | rfl <;>
  rcases (Nat.dvd_prime hq).mp hz with rfl | rfl <;> simp

/-- If `q = 70 t + 1` is prime then `3 q` is a term: every sum of at least two distinct divisors
of `3 q` is divisible by 2, 5 or 7. -/
theorem OMA.key (q t : ℕ) (ht : 1 ≤ t) (hqt : q = 70 * t + 1) (hq : q.Prime) :
    OMA.S_oeis_a093894.IsTerm (3 * q) := by
  refine ⟨by omega, Nat.not_prime_mul (by norm_num) (by omega), ?_⟩
  intro s hs hcard
  rw [mem_powerset] at hs
  have hsD : s ⊆ ({1, 3, q, 3 * q} : Finset ℕ) := by
    intro d hds
    have h1 := OMA.dvd_three_mul q d hq (Nat.dvd_of_mem_divisors (hs hds))
    simp only [mem_insert, mem_singleton]
    exact h1
  have hinter : ({1, 3, q, 3 * q} : Finset ℕ) ∩ s = s := inter_eq_right.mpr hsD
  have e1 : (1:ℕ) ∉ ({3, q, 3 * q} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]; omega
  have e2 : (3:ℕ) ∉ ({q, 3 * q} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]; omega
  have e3 : q ∉ ({3 * q} : Finset ℕ) := by
    simp only [mem_singleton]; omega
  have hsum : ∑ d ∈ s, d = (if 1 ∈ s then 1 else 0) + ((if 3 ∈ s then 3 else 0) +
      ((if q ∈ s then q else 0) + (if 3 * q ∈ s then 3 * q else 0))) := by
    conv_lhs => rw [← hinter]
    rw [← sum_ite_mem, sum_insert e1, sum_insert e2, sum_insert e3,
      sum_singleton]
  have hcard' : s.card = (if 1 ∈ s then 1 else 0) + ((if 3 ∈ s then 1 else 0) +
      ((if q ∈ s then 1 else 0) + (if 3 * q ∈ s then 1 else 0))) := by
    rw [card_eq_sum_ones]
    conv_lhs => rw [← hinter]
    rw [← sum_ite_mem, sum_insert e1, sum_insert e2, sum_insert e3,
      sum_singleton]
  rw [hsum]
  apply OMA.np
  split_ifs at hcard' ⊢ <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a093894.main := by
  have hinf : {p : ℕ | p.Prime ∧ (p : ZMod 70) = 1}.Infinite := by
    first
      | exact Nat.infinite_setOfPred_prime_and_eq_mod isUnit_one
      | exact Nat.infinite_setOf_prime_and_eq_mod isUnit_one
  have hinj : Set.InjOn (fun p : ℕ => 3 * p) {p : ℕ | p.Prime ∧ (p : ZMod 70) = 1} := by
    intro a _ b _ h
    simp only at h
    omega
  refine (hinf.image hinj).mono ?_
  rintro _ ⟨q, ⟨hq, hmod⟩, rfl⟩
  have h70 : q % 70 = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff' q 1 70).mp (by simpa using hmod)
    simpa using h
  have h2 : 2 ≤ q := hq.two_le
  exact OMA.key q (q / 70) (by omega) (by omega) hq
