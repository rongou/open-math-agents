import OMAStatements.S_oeis_a208277

-- Problem: oeis-a208277 (statement written in this run, statements/oeis-a208277.lean)
-- Credit: @julianibarz

namespace OMA.A208277

open OMA.S_oeis_a208277

private theorem prFrom_zero (b : ℕ) : prFrom b 0 = 1 := by
  rw [prFrom]
  simp

private theorem prFrom_step (b : ℕ) {m : ℕ} (hm : m ≠ 0) :
    prFrom b m = (m % (b + 2)) * prFrom (b + 1) (m / (b + 2)) := by
  rw [prFrom]
  simp [hm]

private theorem prFrom_digit {b d q : ℕ} (hd : 0 < d) (hlt : d < b + 2) :
    prFrom b (d + (b + 2) * q) = d * prFrom (b + 1) q := by
  rw [prFrom_step _ (by omega)]
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
    Nat.add_mul_div_left _ _ (by omega : 0 < b + 2), Nat.div_eq_of_lt hlt, zero_add]

private theorem prFrom_single {b d : ℕ} (hd : 0 < d) (hlt : d < b + 2) :
    prFrom b d = d := by
  simpa only [mul_zero, add_zero, prFrom_zero, mul_one] using
    (prFrom_digit (q := 0) hd hlt)

private theorem pr_zero : pr 0 = 1 := prFrom_zero 0

private theorem pr_one : pr 1 = 1 := prFrom_single (b := 0) (by omega) (by omega)

private theorem pr_le_one_of_even {m : ℕ} (hm : m % 2 = 0) : pr m ≤ 1 := by
  rcases eq_or_ne m 0 with rfl | hn
  · rw [pr_zero]
  · unfold pr
    rw [prFrom_step 0 hn]
    change (m % 2) * prFrom 1 (m / 2) ≤ 1
    simp [hm]

private theorem one_lt_of_one_lt_pr {m : ℕ} (h : 1 < pr m) : 1 < m := by
  by_contra! hm
  interval_cases m
  · simp [pr_zero] at h
  · simp [pr_one] at h

private theorem persistence_le {m t : ℕ} (h : pr^[t] m ≤ 1) : persistence m ≤ t :=
  Nat.sInf_le (s := {i : ℕ | pr^[i] m ≤ 1}) h

private theorem persistence_of_small {m : ℕ} (hm : m ≤ 1) : persistence m = 0 :=
  Nat.eq_zero_of_le_zero (persistence_le (t := 0) hm)

private theorem one_lt_of_persistence_pos {m : ℕ} (hp : 0 < persistence m) : 1 < m := by
  by_contra! hm
  rw [persistence_of_small hm] at hp
  omega

private theorem persistence_step {m : ℕ} (hm : 1 < m)
    (hhit : pr^[persistence (pr m)] (pr m) ≤ 1) :
    persistence m = persistence (pr m) + 1 := by
  have hsucc : pr^[(persistence (pr m) + 1)] m ≤ 1 := by
    rw [Function.iterate_succ_apply]
    exact hhit
  have hmin : pr^[persistence m] m ≤ 1 :=
    Nat.sInf_mem (s := {t : ℕ | pr^[t] m ≤ 1}) ⟨_, hsucc⟩
  apply Nat.le_antisymm (persistence_le hsucc)
  cases ht : persistence m with
  | zero =>
      rw [ht, Function.iterate_zero_apply] at hmin
      omega
  | succ t =>
      rw [ht, Function.iterate_succ_apply] at hmin
      exact Nat.succ_le_succ (persistence_le hmin)

private theorem persistence_step_of_pos {m : ℕ} (hm : 1 < m)
    (hp : 0 < persistence (pr m)) : persistence m = persistence (pr m) + 1 := by
  apply persistence_step hm
  exact Nat.sInf_mem (s := {t : ℕ | pr^[t] (pr m) ≤ 1}) (Nat.nonempty_of_pos_sInf hp)

private theorem persistence_two : persistence 2 = 1 := by
  have hp : pr 2 ≤ 1 := pr_le_one_of_even (by omega)
  have hz := persistence_of_small hp
  have hhit : pr^[persistence (pr 2)] (pr 2) ≤ 1 := by
    rwa [hz, Function.iterate_zero_apply]
  rw [persistence_step (by omega) hhit, hz]

private theorem divisible_of_persistence_gt_two {m : ℕ} (hp : 2 < persistence m) :
    4 ≤ m ∧ 3 ∣ m := by
  have hm := one_lt_of_persistence_pos (show 0 < persistence m by omega)
  have hodd : pr m % 2 ≠ 0 := by
    intro heven
    have h2 : pr^[2] m ≤ 1 := pr_le_one_of_even heven
    have := persistence_le h2
    omega
  have hprod : pr m = (m % 2) * prFrom 1 (m / 2) :=
    prFrom_step 0 (by omega)
  have hlast : m % 2 = 1 := by
    by_contra h
    have hz : m % 2 = 0 := by omega
    simp [hprod, hz] at hodd
  have hprod' : pr m = (m / 2 % 3) * prFrom 2 (m / 2 / 3) := by
    rw [hprod, hlast, one_mul]
    exact prFrom_step 1 (by omega)
  have hsecond : m / 2 % 3 = 1 := by
    by_contra h
    have hh : m / 2 % 3 = 0 ∨ m / 2 % 3 = 2 := by omega
    rcases hh with hh | hh
    · exact hodd (by simp [hprod', hh])
    · exact hodd (by rw [hprod', hh, Nat.mul_mod]; simp)
  have hdiv : 3 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
  have hm3 : m ≠ 3 := by
    intro he
    subst m
    have h3 : pr 3 = 1 := by
      change prFrom 0 (1 + (0 + 2) * 1) = 1
      rw [prFrom_digit (by omega : 0 < 1) (by omega), one_mul]
      exact prFrom_single (by omega) (by omega)
    have h1 : persistence 3 ≤ 1 := persistence_le (t := 1) h3.le
    omega
  exact ⟨by omega, hdiv⟩

-- Put a leading digit c after t digits equal to one, starting with radix b + 2.
private def fill (b : ℕ) : ℕ → ℕ → ℕ
  | 0, c => c
  | t + 1, c => 1 + (b + 2) * fill (b + 1) t c

private theorem prFrom_fill {b t c : ℕ} (hc : 0 < c) (hlt : c < b + t + 2) :
    prFrom b (fill b t c) = c := by
  induction t generalizing b with
  | zero => exact prFrom_single hc hlt
  | succ t ih =>
      rw [fill, prFrom_digit (by omega : 0 < 1) (by omega : 1 < b + 2), one_mul]
      exact ih (by omega)

private theorem fill_lt {b t c d : ℕ} (h : c < d) : fill b t c < fill b t d := by
  induction t generalizing b with
  | zero => exact h
  | succ t ih =>
      simp only [fill]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left ih (by omega)) 1

private theorem fill_factorial (b t c : ℕ) :
    (b + 1).factorial * fill b t c =
      c * (b + t + 1).factorial + ∑ j ∈ Finset.Ico (b + 1) (b + t + 1), j.factorial := by
  induction t generalizing b with
  | zero => simp [fill, mul_comm]
  | succ t ih =>
      have he : b + (t + 1) + 1 = (b + 1) + t + 1 := by omega
      rw [fill, he, Finset.sum_eq_sum_Ico_succ_bot (by omega : b + 1 < b + 1 + t + 1)]
      rw [Nat.mul_add, mul_one, ← Nat.mul_assoc, Nat.mul_comm (b + 1).factorial (b + 2),
        ← Nat.factorial_succ (b + 1), ih]
      ac_rfl

private theorem classical_eq_fill {k : ℕ} (hk : 1 ≤ k) :
    classicalBound k = fill 0 (k - 1) k := by
  have h := fill_factorial 0 (k - 1) k
  have he : k - 1 + 1 = k := by omega
  simpa only [Nat.factorial_one, one_mul, zero_add, he, classicalBound] using h.symm

private theorem sum_factorials_lt (t : ℕ) :
    ∑ j ∈ Finset.Ico 1 (t + 1), j.factorial < (t + 1).factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ t + 1), Nat.factorial_succ (t + 1)]
      have hm := Nat.mul_le_mul_right (t + 1).factorial (show 2 ≤ t + 1 + 1 by omega)
      omega

private theorem classical_lt_factorial {k : ℕ} (hk : 1 ≤ k) :
    classicalBound k < (k + 1).factorial := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  change classicalBound (t + 1) < (t + 1 + 1).factorial
  rw [classicalBound, Nat.factorial_succ (t + 1),
    Nat.add_mul (t + 1) 1 (t + 1).factorial, one_mul]
  exact Nat.add_lt_add_left (sum_factorials_lt t) _

private def improvedPreimage (k : ℕ) : ℕ :=
  1 + 2 * (1 + 3 * (3 + 4 * fill 3 (k - 4) (k / 3)))

private theorem pr_improvedPreimage {k : ℕ} (hk : 4 ≤ k) (hd : 3 ∣ k) :
    pr (improvedPreimage k) = k := by
  unfold pr improvedPreimage
  rw [prFrom_digit (b := 0) (by omega : 0 < 1) (by omega),
    prFrom_digit (b := 1) (by omega : 0 < 1) (by omega),
    prFrom_digit (b := 2) (by omega : 0 < 3) (by omega),
    one_mul, one_mul, prFrom_fill (by omega : 0 < k / 3) (by omega)]
  exact Nat.mul_div_cancel' hd

private theorem improvedPreimage_lt {k : ℕ} (hk : 4 ≤ k) :
    improvedPreimage k < classicalBound k := by
  rw [classical_eq_fill (by omega : 1 ≤ k)]
  rw [show k - 1 = (k - 4) + 1 + 1 + 1 by omega]
  change 1 + 2 * (1 + 3 * (3 + 4 * fill 3 (k - 4) (k / 3))) <
    1 + 2 * (1 + 3 * (1 + 4 * fill 3 (k - 4) k))
  have h := fill_lt (b := 3) (t := k - 4) (show k / 3 < k by omega)
  omega

private theorem pr_classical {k : ℕ} (hk : 1 ≤ k) : pr (classicalBound k) = k := by
  rw [classical_eq_fill hk]
  exact prFrom_fill (by omega) (by omega)

private theorem persistence_preimage {m k : ℕ} (hpr : pr m = k)
    (hp : 0 < persistence k) : persistence m = persistence k + 1 := by
  have hm : 1 < pr m := by rw [hpr]; exact one_lt_of_persistence_pos hp
  have hpos : 0 < persistence (pr m) := by rwa [hpr]
  rw [persistence_step_of_pos (one_lt_of_one_lt_pr hm) hpos, hpr]

private theorem exists_persistence (n : ℕ) : ∃ m : ℕ, persistence m = n := by
  induction n with
  | zero => exact ⟨0, persistence_of_small (by omega)⟩
  | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨2, persistence_two⟩
      · obtain ⟨m, hm⟩ := ih
        have hp : 0 < persistence m := by rwa [hm]
        have hlarge := one_lt_of_persistence_pos hp
        refine ⟨classicalBound m, ?_⟩
        rw [persistence_preimage (pr_classical (k := m) (by omega)) hp, hm]

private theorem a_spec (n : ℕ) : persistence (a n) = n :=
  Nat.sInf_mem (s := {m : ℕ | persistence m = n}) (exists_persistence n)

private theorem a_succ_le {n m : ℕ} (hn : 1 < n) (hm : pr m = a (n - 1)) :
    a n ≤ m := by
  have hp : 0 < persistence (a (n - 1)) := by rw [a_spec]; omega
  apply Nat.sInf_le (s := {k : ℕ | persistence k = n})
  change persistence m = n
  rw [persistence_preimage hm hp, a_spec]
  omega

private def improvedBound (k : ℕ) : ℕ :=
  if 4 ≤ k ∧ 3 ∣ k then improvedPreimage k else classicalBound k

end OMA.A208277

open OMA.S_oeis_a208277 OMA.A208277

theorem OMA.solution : type_of% @OMA.S_oeis_a208277.main := by
  refine ⟨exists_persistence, ?_, improvedBound, ?_, 4, ?_⟩
  · intro n hn
    have hk : 1 ≤ a (n - 1) := by
      have hp : 0 < persistence (a (n - 1)) := by rw [a_spec]; omega
      exact (one_lt_of_persistence_pos hp).le
    exact ⟨a_succ_le hn (pr_classical hk), classical_lt_factorial hk⟩
  · intro n hn
    by_cases h : 4 ≤ a (n - 1) ∧ 3 ∣ a (n - 1)
    · rw [improvedBound, if_pos h]
      exact ⟨a_succ_le hn (pr_improvedPreimage h.1 h.2), (improvedPreimage_lt h.1).le⟩
    · rw [improvedBound, if_neg h]
      have hp : 0 < persistence (a (n - 1)) := by rw [a_spec]; omega
      exact ⟨a_succ_le hn (pr_classical (one_lt_of_persistence_pos hp).le), le_rfl⟩
  · intro n hn
    have hp : 2 < persistence (a (n - 1)) := by rw [a_spec]; omega
    have h := divisible_of_persistence_gt_two hp
    rw [improvedBound, if_pos h]
    exact improvedPreimage_lt h.1
