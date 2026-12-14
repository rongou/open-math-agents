-- Credit: @MBimrose
import OMAReductions.R_oeis_a388012_R1

/-!
# A388012: reduction of the merged step `R1.H2`

`R1.H2` is: no odd perfect number `N = 5 * s ^ 2` with `9 ∣ s` and `5 ∤ s`.

This file splits that step by the **number of distinct prime factors** of the part `u` of `s` that is
coprime to `3 * 5`.

* `5 ∤ s` gives `σ (5 s^2) = 6 σ (s^2)`, so perfectness of `5 s^2` is equivalent to
  `3 σ (s^2) = 5 s^2`.
* Write `a = v_3 s ≥ 2` and `s = 3 ^ a * u` with `3 ∤ u` (so `u` is odd and every prime factor of
  `u` is at least `7`).  Multiplicativity of `σ` and the geometric sum `2 σ (3^(2a)) = 3^(2a+1)-1`
  turn the equation into

      `σ (u^2) * (3 ^ (2a+1) - 1) = 10 * 3 ^ (2a-1) * u^2`   (`h2_ratio`),

  i.e. `I (u^2) = 10 * 3^(2a-1) / (3^(2a+1) - 1) ∈ (10/9, 135/121]`.

The two hypotheses of `main` are

* `H1`: `u` has at least two distinct prime factors (the genuinely hard case, still open);
* `H2`: `u` has at most one distinct prime factor, i.e. `u = 1` or `u = p ^ e`.  This case is
  elementary — the local factors of `I` are bounded away from both ends of the interval above:
  for `u = 1` we have `I = 1 < 10/9`; for `u = p ^ e` with `p = 7`, `I ≥ 57/49 > 135/121`, while
  for `p ≥ 11`, `I < p/(p-1) ≤ 11/10 < 10/9`.
-/

namespace OMA.R_oeis_a388012_R1_H2_R2

open ArithmeticFunction

/-! ### Decomposition of `s` in the `H2` class -/

/-- Decompose `s = 3 ^ a * u` with `a ≥ 2`, `u` odd and `u` free of `3` and `5`. -/
theorem decomp2 {s : ℕ} (hsodd : Odd s) (h9 : 9 ∣ s) (h5 : ¬ 5 ∣ s) :
    ∃ a u : ℕ, 2 ≤ a ∧ s = 3 ^ a * u ∧ ¬ 3 ∣ u ∧ ¬ 5 ∣ u ∧ Odd u := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact h5 (dvd_zero 5)
  obtain ⟨e, u, h3u, hsu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hs0 3 (by norm_num)
  have h3s : 3 ∣ s := dvd_trans (by norm_num) h9
  have ha : 2 ≤ e := by
    rcases e with _ | _ | e
    · rw [pow_zero, one_mul] at hsu
      exact absurd (hsu ▸ h3s) h3u
    · have h : 3 * 3 ∣ 3 * u := by
        have h' : 9 ∣ 3 ^ 1 * u := hsu ▸ h9
        simpa using h'
      exact absurd ((Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3)).mp h) h3u
    · omega
  have h5u : ¬ 5 ∣ u := by
    rintro ⟨v, hv⟩
    exact h5 ⟨3 ^ e * v, by rw [hsu, hv]; ring⟩
  have huodd : Odd u := by
    have h : Odd (3 ^ e * u) := hsu ▸ hsodd
    exact (Nat.odd_mul.mp h).2
  exact ⟨e, u, ha, hsu, h3u, h5u, huodd⟩

/-! ### The abundancy equation of the `H2` class -/

/-- The abundancy equation `σ (u^2) * (3^(2a+1) - 1) = 10 * 3^(2a-1) * u^2`. -/
theorem h2_ratio {s a u : ℕ} (hsodd : Odd s) (h9 : 9 ∣ s) (h5 : ¬ 5 ∣ s)
    (hperf : sigma 1 (5 * s ^ 2) = 2 * (5 * s ^ 2)) (ha : 2 ≤ a) (hsu : s = 3 ^ a * u)
    (h3u : ¬ 3 ∣ u) (h5u : ¬ 5 ∣ u) :
    sigma 1 (u ^ 2) * (3 ^ (2 * a + 1) - 1) = 10 * 3 ^ (2 * a - 1) * u ^ 2 := by
  -- (1) `5 ∤ s` turns the perfect-number equation into `3 σ (s^2) = 5 s^2`
  have hcop5 : Nat.Coprime 5 (s ^ 2) :=
    Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5)
  have h6 : sigma 1 (5 * s ^ 2) = 6 * sigma 1 (s ^ 2) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop5, OMA.R_oeis_a388012_R1.sigma_five]
  have h3s : 3 * sigma 1 (s ^ 2) = 5 * s ^ 2 := by
    have h2 : 2 * (3 * sigma 1 (s ^ 2)) = 2 * (5 * s ^ 2) := by
      rw [show 2 * (3 * sigma 1 (s ^ 2)) = 6 * sigma 1 (s ^ 2) from by ring, ← h6]
      exact hperf
    exact Nat.mul_left_cancel (by norm_num) h2
  -- (2) `s ^ 2 = 3 ^ (2a) * u ^ 2` and multiplicativity of `σ`
  have hs2 : s ^ 2 = 3 ^ (2 * a) * u ^ 2 := by
    rw [hsu, mul_pow, ← pow_mul]
    ring
  have hcop3 : Nat.Coprime (3 ^ (2 * a)) (u ^ 2) := by
    have h1 : Nat.Coprime ((3 ^ 2) ^ a) (u ^ 2) :=
      Nat.Coprime.pow a 2
        (Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3u))
    rwa [← pow_mul] at h1
  have hsig : sigma 1 (s ^ 2) = sigma 1 (3 ^ (2 * a)) * sigma 1 (u ^ 2) := by
    rw [hs2, isMultiplicative_sigma.map_mul_of_coprime hcop3]
  have hE : 3 * (sigma 1 (3 ^ (2 * a)) * sigma 1 (u ^ 2)) = 5 * (3 ^ (2 * a) * u ^ 2) := by
    rw [← hsig, ← hs2]
    exact h3s
  -- (3) `2 σ (3^(2a)) = 3^(2a+1) - 1` (geometric sum)
  have hF : 2 * sigma 1 (3 ^ (2 * a)) = 3 ^ (2 * a + 1) - 1 := by
    have hg : (∑ i ∈ Finset.range (2 * a + 1), 3 ^ i) * 2 = 3 ^ (2 * a + 1) - 1 := by
      have h := geom_sum_mul_of_one_le (x := 3) (by norm_num : (1 : ℕ) ≤ 3) (2 * a + 1)
      simpa using h
    rw [sigma_one_apply_prime_pow Nat.prime_three]
    calc 2 * (∑ i ∈ Finset.range (2 * a + 1), 3 ^ i)
        = (∑ i ∈ Finset.range (2 * a + 1), 3 ^ i) * 2 := Nat.mul_comm _ _
      _ = 3 ^ (2 * a + 1) - 1 := hg
  -- (4) `3 ^ (2a) = 3 ^ (2a-1) * 3`
  have hpow : 3 ^ (2 * a - 1) * 3 = 3 ^ (2 * a) := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ 2 * a by omega)]
  -- (5) multiply `hE` by `2`, substitute (3) and (4), cancel the common `3`
  have hMain : 3 * (sigma 1 (u ^ 2) * (3 ^ (2 * a + 1) - 1))
      = 3 * (10 * 3 ^ (2 * a - 1) * u ^ 2) := by
    calc 3 * (sigma 1 (u ^ 2) * (3 ^ (2 * a + 1) - 1))
        = 3 * (sigma 1 (u ^ 2) * (2 * sigma 1 (3 ^ (2 * a)))) := by rw [← hF]
      _ = 2 * (3 * (sigma 1 (3 ^ (2 * a)) * sigma 1 (u ^ 2))) := by ring
      _ = 2 * (5 * (3 ^ (2 * a) * u ^ 2)) := by rw [hE]
      _ = 2 * (5 * ((3 ^ (2 * a - 1) * 3) * u ^ 2)) := by rw [← hpow]
      _ = 3 * (10 * 3 ^ (2 * a - 1) * u ^ 2) := by ring
  exact Nat.mul_left_cancel (by norm_num) hMain

/-- Every prime factor of `u` is at least `7` when `u` is odd and not divisible by `3` or `5`. -/
theorem prime_ge_seven {u : ℕ} (huodd : Odd u) (h3u : ¬ 3 ∣ u) (h5u : ¬ 5 ∣ u) :
    ∀ p : ℕ, p.Prime → p ∣ u → 7 ≤ p := by
  intro p hp hpu
  rcases Nat.lt_or_ge p 7 with hlt | hge
  · exfalso
    have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hpu
      obtain ⟨j, hj⟩ := huodd
      omega
    have hp3 : p ≠ 3 := fun h => h3u (h ▸ hpu)
    have hp5 : p ≠ 5 := fun h => h5u (h ▸ hpu)
    interval_cases p <;>
      first
        | exact hp2 rfl
        | exact h3u hpu
        | exact h5u hpu
        | (norm_num [Nat.Prime] at hp)
  · exact hge

/-! ### The two hypotheses of the reduction -/

/-- `u` has at least two distinct prime factors: the open case. -/
def H1 : Prop := ∀ (u a : ℕ), 2 ≤ a → Odd u → ¬ 3 ∣ u → ¬ 5 ∣ u →
    (∀ p : ℕ, p.Prime → p ∣ u → 7 ≤ p) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ u ∧ q ∣ u ∧ p ≠ q) →
    sigma 1 (u ^ 2) * (3 ^ (2 * a + 1) - 1) ≠ 10 * 3 ^ (2 * a - 1) * u ^ 2

/-- `u` has at most one distinct prime factor, i.e. `u = 1` or `u = p ^ e`: the elementary case. -/
def H2 : Prop := ∀ (u a : ℕ), 2 ≤ a → Odd u → ¬ 3 ∣ u → ¬ 5 ∣ u →
    (∀ p : ℕ, p.Prime → p ∣ u → 7 ≤ p) →
    ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ u ∧ q ∣ u ∧ p ≠ q) →
    sigma 1 (u ^ 2) * (3 ^ (2 * a + 1) - 1) ≠ 10 * 3 ^ (2 * a - 1) * u ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a388012_R1.H2 := by
  intro h1 h2 s hsodd h9 h5 hperf
  obtain ⟨a, u, ha, hsu, h3u, h5u, huodd⟩ := decomp2 hsodd h9 h5
  have hge7 : ∀ p : ℕ, p.Prime → p ∣ u → 7 ≤ p := prime_ge_seven huodd h3u h5u
  have hratio := h2_ratio hsodd h9 h5 hperf ha hsu h3u h5u
  by_cases hsplit : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ u ∧ q ∣ u ∧ p ≠ q
  · exact h1 u a ha huodd h3u h5u hge7 hsplit hratio
  · exact h2 u a ha huodd h3u h5u hge7 hsplit hratio

end OMA.R_oeis_a388012_R1_H2_R2
