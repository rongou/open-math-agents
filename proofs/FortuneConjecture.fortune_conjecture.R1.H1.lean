import OMAReductions.R_FortuneConjecture_fortune_conjecture_R1

/-! Shorter proof (the first solve keeps its credit, @luciusacarr). The least prime factor `m` of
the Fortunate number `q` exceeds `P = p_{n+1}` (otherwise `m` divides `P#` and the prime `P# + q`),
so it is at least the next prime `Q`; a composite `q` would give `Q^2 ≤ m^2 ≤ q`. -/

theorem OMA.solution : OMA.R_FortuneConjecture_fortune_conjecture_R1.H1 := by
  intro n hlt
  obtain ⟨h1, hp⟩ := FortuneConjecture.fortunateNumber_spec n
  by_contra hnp
  set q := FortuneConjecture.fortunateNumber n
  have hm := Nat.minFac_prime (show q ≠ 1 by omega)
  have hP : Nat.nth Nat.Prime n < q.minFac := by
    by_contra! hle
    have := (Nat.prime_dvd_prime_iff_eq hm hp).1 (dvd_add (Finset.dvd_prod_of_mem _
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hm⟩)) (Nat.minFac_dvd q))
    have := Nat.minFac_le (show 0 < q by omega)
    have := primorial_pos (Nat.nth Nat.Prime n)
    omega
  have hi : (setOf Nat.Prime).Infinite := Nat.infinite_setOf_prime
  have hc : n + 1 ≤ Nat.count Nat.Prime q.minFac := by
    by_contra! h
    have := (Nat.nth_strictMono hi).monotone (Nat.le_of_lt_succ h)
    rw [Nat.nth_count hm] at this
    omega
  have hQ := (Nat.nth_strictMono hi).monotone hc
  rw [Nat.nth_count hm] at hQ
  have := Nat.minFac_sq_le_self (by omega) hnp
  have := Nat.pow_le_pow_left hQ 2
  omega
