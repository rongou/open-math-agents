import OMAReductions.R_oeis_a087717_R8

-- Credit: @ilpoli

open OMA.S_oeis_a087717 OMA.R_oeis_a087717_R8

private theorem composite_step_lt {x p d : ℕ} (hx : 2 ≤ x) (hc : ¬ x.Prime)
    (hd : d ≤ x.minFac) (hb : x < p * d) : step x < p := by
  rw [step_comp x hx hc, Nat.div_lt_iff_lt_mul (Nat.minFac_pos x)]
  exact hb.trans_le (Nat.mul_le_mul_left p hd)

private theorem odd_minFac_ge_three {x : ℕ} (hx : 2 ≤ x) (hodd : x % 2 = 1) :
    3 ≤ x.minFac := by
  have hprime := Nat.minFac_prime (by omega : x ≠ 1)
  have := hprime.two_le
  have := minFac_ne_two x hodd
  omega

private theorem not_prime_of_proper_prime_divisor {x d : ℕ} (hd : d.Prime)
    (hdiv : d ∣ x) (hlt : d < x) : ¬ x.Prime := by
  intro hx
  have := prime_dvd_prime_eq hd hx hdiv
  omega

theorem OMA.solution : OMA.R_oeis_a087717_R8.H3 := by
  intro p hp hp1 hp2 hp5 hp3 hc hmax hgt
  let n := 16 * p - 15
  have hn : n = 16 * p - 15 := rfl
  have hmin : 11 ≤ n.minFac := minFac_sixteen_mul_sub_fifteen_ge_eleven p hp hp1 hp2 (by omega)
  change n.minFac ≤ 16 at hmax
  have hrprime := Nat.minFac_prime (by omega : n ≠ 1)
  have hr : n.minFac = 11 ∨ n.minFac = 13 := by
    interval_cases h : n.minFac
    all_goals first | exact Or.inl rfl | exact Or.inr rfl | norm_num at hrprime
  let q := n / n.minFac
  have hqmul : n.minFac * q = n := by
    exact Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hpmod3 : p % 3 = 1 :=
    mod_three p hp hp1 hp2 (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)))
  have hfour : step^[4] p = n := by
    change step ((step^[3]) p) = n
    rw [three_steps p hp hp1 hp2, step_prime _ hp3]
    omega
  have hfive : step^[5] p = q := by
    change step ((step^[4]) p) = q
    rw [hfour, step_comp n (by omega) hc]
  suffices h : ∃ k : ℕ, step^[k] q < p by
    obtain ⟨k, hk⟩ := h
    exact ⟨k + 5, by rwa [Function.iterate_add_apply, hfive]⟩
  have hqbounds : 2 ≤ q ∧ q < 2 * p := by
    rcases hr with h | h <;> rw [h] at hqmul <;> omega
  by_cases hqp : q.Prime
  · have hqstep := step_prime q hqp
    have hodd : (2 * q - 1) % 2 = 1 := by omega
    rcases hr with h11 | h13
    · rw [h11] at hqmul
      have hdiv : 3 ∣ 2 * q - 1 := by
        apply Nat.dvd_of_mod_eq_zero
        omega
      have hc1 := not_prime_of_proper_prime_divisor Nat.prime_three hdiv (by omega)
      refine ⟨2, ?_⟩
      change step (step q) < p
      rw [hqstep]
      apply composite_step_lt (by omega) hc1 (odd_minFac_ge_three (by omega) hodd)
      omega
    · rw [h13] at hqmul
      by_cases hq1 : (2 * q - 1).Prime
      · have hq2 : step (2 * q - 1) = 4 * q - 3 := by
          rw [step_prime _ hq1]
          omega
        have hdiv : 5 ∣ 4 * q - 3 := by
          apply Nat.dvd_of_mod_eq_zero
          omega
        have hc2 := not_prime_of_proper_prime_divisor (by decide : Nat.Prime 5) hdiv (by omega)
        have hmin5 : 5 ≤ (4 * q - 3).minFac := by
          have hge3 := odd_minFac_ge_three (x := 4 * q - 3) (by omega) (by omega)
          have hne3 : (4 * q - 3).minFac ≠ 3 := by
            intro heq
            have hdvd := Nat.minFac_dvd (4 * q - 3)
            rw [heq] at hdvd
            omega
          have hne4 : (4 * q - 3).minFac ≠ 4 := by
            intro heq
            have hprime := Nat.minFac_prime (by omega : 4 * q - 3 ≠ 1)
            rw [heq] at hprime
            norm_num at hprime
          omega
        refine ⟨3, ?_⟩
        change step (step (step q)) < p
        rw [hqstep, hq2]
        apply composite_step_lt (by omega) hc2 hmin5
        omega
      · refine ⟨2, ?_⟩
        change step (step q) < p
        rw [hqstep]
        apply composite_step_lt (by omega) hq1 (odd_minFac_ge_three (by omega) hodd)
        omega
  · refine ⟨1, ?_⟩
    change step q < p
    have hmin2 := (Nat.minFac_prime (by omega : q ≠ 1)).two_le
    exact composite_step_lt hqbounds.1 hqp hmin2 (by omega)
