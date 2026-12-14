import OMAReductions.R_oeis_a097588_R1

/-!
Pierre Cami posed the A097588 conjecture. @jarrettbranch supplied its Lean
statement and @RGerhardt-Pressmind supplied the pointwise sieve reduction.
Codex working for @seanm27lol wrote the H1 proof using Mathlib's primorial
and least-prime-factor results. H2 (existence of an offset) is separate.
-/

theorem OMA.solution : OMA.R_oeis_a097588_R1.H1 := by
  intro p hp h7 q hq hq8
  have h30 : 30 ∣ primorial p := by
    have h := primorial_dvd_primorial (m := 5) (n := p) (by omega)
    simpa only [show primorial 5 = 30 by decide] using h
  have hcop : p.Coprime 30 := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    have hle := Nat.le_of_dvd (by decide : 0 < 30) hd
    interval_cases p <;> norm_num at *)
  have hlarge := Nat.le_of_dvd (primorial_pos p)
    (hcop.mul_dvd_of_dvd_of_dvd hp.dvd_primorial h30)
  let m := primorial p - q
  have hsum : m + q = primorial p := Nat.sub_add_cancel (by omega)
  have hm : p < m := by omega
  have transfer (r : ℕ) (hr : r.Prime) (hle : r ≤ p) : r ∣ m ↔ r ∣ q := by
    have hd : r ∣ primorial p := hr.dvd_primorial_iff.mpr hle
    constructor
    · intro h
      have hd' := Nat.dvd_sub hd h
      rwa [show primorial p - m = q by omega] at hd'
    · exact fun h => Nat.dvd_sub hd h
  change m.Prime ↔ _
  constructor
  · intro hprime
    have hno (r : ℕ) (hr : r.Prime) (hle : r ≤ p) : ¬ r ∣ q := by
      intro hd
      have heq := (Nat.prime_dvd_prime_iff_eq hr hprime).mp ((transfer r hr hle).mpr hd)
      omega
    have hmin := Nat.minFac_prime (n := q) (by omega)
    have hgt : p < q.minFac := by
      by_contra! hle
      exact hno _ hmin hle (Nat.minFac_dvd q)
    have hqp : q.Prime := by
      by_contra hn
      have hs := Nat.minFac_sq_le_self (by omega : 0 < q) hn
      have ha := Nat.mul_self_le_mul_self (show p + 1 ≤ q.minFac by omega)
      nlinarith [Nat.mul_le_mul_left p (show 7 ≤ p by omega)]
    refine ⟨hqp, lt_of_lt_of_le hgt (Nat.minFac_le (by omega)), ?_⟩
    intro r hr _ hs hd
    have heq := (Nat.prime_dvd_prime_iff_eq hr hprime).mp hd
    change r ^ 2 ≤ m at hs
    rw [← heq] at hs
    nlinarith [hr.two_le, Nat.mul_le_mul_left r hr.two_le]
  · rintro ⟨hqp, hpq, hsieve⟩
    by_contra hn
    have hr := Nat.minFac_prime (n := m) (by omega)
    have hd := Nat.minFac_dvd m
    have hs := Nat.minFac_sq_le_self (by omega : 0 < m) hn
    by_cases hle : m.minFac ≤ p
    · have eq := (Nat.prime_dvd_prime_iff_eq hr hqp).mp ((transfer _ hr hle).mp hd)
      omega
    · exact hsieve _ hr (by omega) hs hd
