import OMAReductions.R_oeis_a087717_R7

-- Credit: @longvvy
-- The prime-chain and minimum-factor lemmas are from the reduction by @MBimrose.

open OMA.S_oeis_a087717 OMA.R_oeis_a087717_R7

theorem OMA.solution : OMA.R_oeis_a087717_R7.H2 := by
  intro p hp hp1 hp2 hp5 hp3 hc hm hp20
  have p3 : p % 3 = 1 :=
    mod_three p hp hp1 hp2 (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)))
  have hfour : step^[4] p = 16 * p - 15 := by
    change step (step^[3] p) = _
    rw [three_steps p hp hp1 hp2, step_prime _ hp3]
    omega
  let n := 16 * p - 15
  let q := n / n.minFac
  have hfive : step^[5] p = q := by
    change step (step^[4] p) = q
    rw [hfour, step_comp _ (by omega) hc]
  have hmul : q * n.minFac = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
  have hmlo : 11 ≤ n.minFac :=
    minFac_sixteen_mul_sub_fifteen_ge_eleven p hp hp1 hp2 (by omega)
  have hmhi : n.minFac ≤ 16 := hm
  have hmf := Nat.minFac_prime (n := n) (by dsimp [n]; omega)
  have hcases : n.minFac = 11 ∨ n.minFac = 13 := by
    interval_cases h : n.minFac <;> omega
  have drop {x d : ℕ} (hx : 2 ≤ x) (hnp : ¬ x.Prime) (hd : d ≤ x.minFac)
      (hd0 : 0 < d) (hsmall : x < p * d) : step x < p := by
    rw [step_comp x hx hnp]
    exact (Nat.div_le_div_left hd hd0).trans_lt ((Nat.div_lt_iff_lt_mul hd0).2 hsmall)
  have advance (j : ℕ) (hj : step^[j] q < p) : ∃ i : ℕ, step^[i] p < p := by
    exact ⟨j + 5, by simpa only [Function.iterate_add_apply, hfive] using hj⟩
  rcases hcases with h11 | h13
  · rw [h11] at hmul
    change q * 11 = 16 * p - 15 at hmul
    by_cases hq : q.Prime
    · refine advance 2 ?_
      change step (step q) < p
      rw [step_prime q hq]
      have hdiv : 3 ∣ 2 * q - 1 := by omega
      have hnprime : ¬ (2 * q - 1).Prime := by
        intro h
        have := prime_dvd_prime_eq Nat.prime_three h hdiv
        omega
      have hleast : 3 ≤ (2 * q - 1).minFac := by
        have hne := minFac_ne_two (2 * q - 1) (by omega)
        have hge := (Nat.minFac_prime (n := 2 * q - 1) (by omega)).two_le
        omega
      exact drop (by omega) hnprime hleast (by decide) (by omega)
    · apply advance 1
      change step q < p
      exact drop (by omega) hq (Nat.minFac_prime (n := q) (by omega)).two_le
        (by decide) (by omega)
  · rw [h13] at hmul
    change q * 13 = 16 * p - 15 at hmul
    by_cases hq : q.Prime
    · by_cases hy : (2 * q - 1).Prime
      · refine advance 3 ?_
        change step (step (step q)) < p
        rw [step_prime q hq, step_prime _ hy,
          show 2 * (2 * q - 1) - 1 = 4 * q - 3 by omega]
        have hdiv : 5 ∣ 4 * q - 3 := by omega
        have hnprime : ¬ (4 * q - 3).Prime := by
          intro h
          have := prime_dvd_prime_eq Nat.prime_five h hdiv
          omega
        have hmf := Nat.minFac_prime (n := 4 * q - 3) (by omega)
        have hne2 := minFac_ne_two (4 * q - 3) (by omega)
        have hne3 : (4 * q - 3).minFac ≠ 3 := by
          intro h
          have hd := Nat.minFac_dvd (n := 4 * q - 3)
          rw [h] at hd
          omega
        have hleast : 5 ≤ (4 * q - 3).minFac := by
          by_contra! h
          have := hmf.two_le
          have h4 : (4 * q - 3).minFac = 4 := by omega
          norm_num [h4] at hmf
        exact drop (by omega) hnprime hleast (by decide) (by omega)
      · refine advance 2 ?_
        change step (step q) < p
        rw [step_prime q hq]
        have hne := minFac_ne_two (2 * q - 1) (by omega)
        have hge := (Nat.minFac_prime (n := 2 * q - 1) (by omega)).two_le
        exact drop (by omega) hy (show 3 ≤ (2 * q - 1).minFac by omega)
          (by decide) (by omega)
    · apply advance 1
      change step q < p
      exact drop (by omega) hq (Nat.minFac_prime (n := q) (by omega)).two_le
        (by decide) (by omega)
