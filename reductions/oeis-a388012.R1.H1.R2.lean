-- Credit: @MBimrose
import OMAReductions.R_oeis_a388012_R1

/-!
# A388012: the `H1` step of the reduction `R1`, split by the prime factors of `u`

Merged reduction `oeis-a388012.R1` (`reductions/oeis-a388012.R1.lean`) reduces the target
`no k with sigma k = 5 * k / 3` to two statements about odd perfect numbers `5 * s ^ 2`, `H1` and `H2`.

In the `H1` class (`3 ∣ s`, `9 ∤ s`, `13 ∣ s`, `5 ∤ s`) one has `s = 3 * 13 ^ b * u` with `b ≥ 1`,
`u` odd and `3, 5, 7, 11, 13 ∤ u`; the perfectness `σ (5 s^2) = 10 s^2` becomes
`σ (u^2) * (13 ^ (2b+1) - 1) = 180 * 13 ^ (2b-1) * u^2`.  Dividing by `u^2`, this says that the
abundancy index `σ (u^2) / u^2` equals `180 / (169 - 13 ^ (1 - 2b))`, which lies in
`(180/169, 65/61] = (1.065089, 1.065574]`.

This file splits the remaining work by the number of *distinct* prime factors of `u`.  With
`u ≥ 17` prime factors:

* `H1` (`≥ 2` distinct prime factors) is the open case: the abundancy question for a product of at
  least two prime powers, one of the two classical formulations of the odd perfect number problem.
* `H2` (at most one distinct prime factor, i.e. `u = 1` or `u = p ^ e`) is *decidable by an elementary
  estimate*: `u = 1` fails outright, and for `u = p ^ e` with `p ≥ 17` one has
  `σ (u^2) / u^2 < p / (p - 1) ≤ 17/16 = 1.0625 < 180/169`, below the required value.  Nothing here
  uses any deep result about odd perfect numbers.

The two steps are strictly weaker than `H1`: the split is exhaustive (every `u` has either at most
one or at least two distinct prime factors) and the class conditions are preserved exactly, so
`main : H1 → H2 → OMA.R_oeis_a388012_R1.H1` upgrades to the merged step.
-/

namespace OMA.R_oeis_a388012_R1_H1_R2

open ArithmeticFunction
open OMA.R_oeis_a388012_R1 (sigma_mul_le sigma_five sigma_nine)

open ArithmeticFunction

/-! ### Tool: no perfect number has an abundant proper divisor -/

/-- If `d` is a proper divisor of `N` and `d` is abundant, then `N` is not perfect. -/
theorem not_perfect_of_abundant_dvd {N d : ℕ} (hNpos : 0 < N) (hd : 0 < d) (hdvd : d ∣ N)
    (hab : 2 * d < sigma 1 d) : sigma 1 N ≠ 2 * N := by
  intro hN
  have hdN : d * (N / d) = N := Nat.mul_div_cancel' hdvd
  have hc : 0 < N / d := Nat.div_pos (Nat.le_of_dvd hNpos hdvd) hd
  have h1 : sigma 1 d * (N / d) ≤ sigma 1 N := by
    have h := sigma_mul_le d (N / d) hd hc
    rwa [hdN] at h
  have h2 : 2 * N < sigma 1 d * (N / d) := by
    have h3 : (2 * d + 1) * (N / d) ≤ sigma 1 d * (N / d) := Nat.mul_le_mul_right _ hab
    have h4 : (2 * d + 1) * (N / d) = 2 * N + N / d := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, hdN]
    omega
  omega

/-! ### Two abundancy computations -/

/-- `σ 49 = 57`. -/
theorem sigma_49 : sigma 1 (7 ^ 2) = 57 := by
  rw [sigma_one_apply]
  decide

/-- `σ 121 = 133`. -/
theorem sigma_121 : sigma 1 (11 ^ 2) = 133 := by
  rw [sigma_one_apply]
  decide

/-- `σ 169 = 183`. -/
theorem sigma_169 : sigma 1 (13 ^ 2) = 183 := by
  rw [sigma_one_apply]
  decide

/-- `σ 2205 = 4446`, where `2205 = 3^2 * 5 * 7^2`. -/
theorem sigma_2205 : sigma 1 2205 = 4446 := by
  have hA : Nat.Coprime (3 ^ 2) (5 * 7 ^ 2) := by norm_num
  have hB : Nat.Coprime 5 (7 ^ 2) := by norm_num
  have e : (2205 : ℕ) = 3 ^ 2 * (5 * 7 ^ 2) := by norm_num
  rw [e, isMultiplicative_sigma.map_mul_of_coprime hA, isMultiplicative_sigma.map_mul_of_coprime hB,
    sigma_nine, sigma_five, sigma_49]
  norm_num

/-- `σ 920205 = 1898442`, where `920205 = 3^2 * 11^2 * 13^2 * 5`. -/
theorem sigma_920205 : sigma 1 920205 = 1898442 := by
  have hA : Nat.Coprime (3 ^ 2 * 11 ^ 2) (13 ^ 2 * 5) := by norm_num
  have hB : Nat.Coprime (3 ^ 2) (11 ^ 2) := by norm_num
  have hC : Nat.Coprime (13 ^ 2) 5 := by norm_num
  have e : (920205 : ℕ) = 3 ^ 2 * 11 ^ 2 * (13 ^ 2 * 5) := by norm_num
  rw [e, isMultiplicative_sigma.map_mul_of_coprime hA, isMultiplicative_sigma.map_mul_of_coprime hB,
    isMultiplicative_sigma.map_mul_of_coprime hC, sigma_nine, sigma_five, sigma_121, sigma_169]
  norm_num

/-! ### Lemma 1: the decomposition `s = 3 * 13 ^ b * u` -/

/-- Decompose `s = 3 * 13 ^ b * u` with `b ≥ 1`, `u` odd, `u` free of `3, 5, 13`. -/
theorem decomp {s : ℕ} (hsodd : Odd s) (h3 : 3 ∣ s) (h9 : ¬ 9 ∣ s) (h13 : 13 ∣ s)
    (h5 : ¬ 5 ∣ s) :
    ∃ b u : ℕ, 1 ≤ b ∧ s = 3 * 13 ^ b * u ∧ ¬ 3 ∣ u ∧ ¬ 5 ∣ u ∧ ¬ 13 ∣ u ∧ Odd u := by
  -- `9 ∤ s` forces `s ≠ 0`
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact h9 (dvd_zero 9)
  -- first strip the factor `3`
  obtain ⟨w, hw⟩ := h3
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hs0 (by rw [hw])
  -- then decompose the rest at the prime `13`
  obtain ⟨b, u, h13u, hwu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hw0 13 (by norm_num)
  -- `13 ∣ s = 3 * w` and `gcd 13 3 = 1` give `13 ∣ w`
  have h13w : 13 ∣ w :=
    (by norm_num : Nat.Coprime 13 3).dvd_of_dvd_mul_left (hw ▸ h13)
  have hb : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with hb0 | hbpos
    · exfalso
      apply h13u
      rw [hb0, pow_zero, one_mul] at hwu
      rwa [hwu] at h13w
    · exact hbpos
  have h3u : ¬ 3 ∣ u := by
    rintro ⟨y, hy⟩
    apply h9
    exact ⟨13 ^ b * y, by rw [hw, hwu, hy]; ring⟩
  have h5u : ¬ 5 ∣ u := by
    rintro ⟨y, hy⟩
    apply h5
    exact ⟨3 * 13 ^ b * y, by rw [hw, hwu, hy]; ring⟩
  have huodd : Odd u := hsodd.of_dvd_nat ⟨3 * 13 ^ b, by rw [hw, hwu]; ring⟩
  exact ⟨b, u, hb, by rw [hw, hwu]; ring, h3u, h5u, h13u, huodd⟩

/-! ### Lemma 2: `7 ∤ s` -/

/-- `7 ∤ s` in the `H1` class (`2205 = 3^2 * 5 * 7^2` is abundant). -/
theorem not_seven_dvd {s : ℕ} (h3 : 3 ∣ s) (_h13 : 13 ∣ s) (h5 : ¬ 5 ∣ s)
    (hperf : sigma 1 (5 * s ^ 2) = 2 * (5 * s ^ 2)) (h7 : 7 ∣ s) : False := by
  -- `5 ∤ s` gives `s ≠ 0`, hence `0 < 5 * s ^ 2`
  have hNpos : 0 < 5 * s ^ 2 := by
    rcases Nat.eq_zero_or_pos s with hs0 | hspos
    · exact absurd (hs0 ▸ dvd_zero 5) h5
    · positivity
  -- `3, 7 ∣ s` and `gcd 3 7 = 1` give `21 ∣ s`
  obtain ⟨x, hx⟩ := (by norm_num : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd h3 h7
  -- whence `2205 = 5 * 21 ^ 2` divides `5 * s ^ 2 = N`
  have hdvd : 2205 ∣ 5 * s ^ 2 := ⟨x ^ 2, by rw [hx]; ring⟩
  have hab : 2 * 2205 < sigma 1 2205 := by
    rw [sigma_2205]
    norm_num
  exact not_perfect_of_abundant_dvd hNpos (by norm_num) hdvd hab hperf

/-! ### Lemma 3: `11 ∤ s` -/

/-- `11 ∤ s` in the `H1` class (`920205 = 3^2 * 11^2 * 13^2 * 5` is abundant). -/
theorem not_eleven_dvd {s : ℕ} (h3 : 3 ∣ s) (h13 : 13 ∣ s) (h5 : ¬ 5 ∣ s)
    (hperf : sigma 1 (5 * s ^ 2) = 2 * (5 * s ^ 2)) (h11 : 11 ∣ s) : False := by
  have hNpos : 0 < 5 * s ^ 2 := by
    rcases Nat.eq_zero_or_pos s with hs0 | hspos
    · exact absurd (hs0 ▸ dvd_zero 5) h5
    · positivity
  -- `3, 11, 13` are pairwise coprime, so `429 ∣ s`
  have h311 : 3 * 11 ∣ s := (by norm_num : Nat.Coprime 3 11).mul_dvd_of_dvd_of_dvd h3 h11
  have h429 : 3 * 11 * 13 ∣ s :=
    (by norm_num : Nat.Coprime (3 * 11) 13).mul_dvd_of_dvd_of_dvd h311 h13
  obtain ⟨x, hx⟩ := h429
  -- whence `920205 = 5 * 429 ^ 2` divides `5 * s ^ 2 = N`
  have hdvd : 920205 ∣ 5 * s ^ 2 := ⟨x ^ 2, by rw [hx]; ring⟩
  have hab : 2 * 920205 < sigma 1 920205 := by
    rw [sigma_920205]
    norm_num
  exact not_perfect_of_abundant_dvd hNpos (by norm_num) hdvd hab hperf


open ArithmeticFunction

theorem h1_ratio {s b u : ℕ} (_hsodd : Odd s) (_h3 : 3 ∣ s) (_h9 : ¬ 9 ∣ s) (_h13 : 13 ∣ s)
    (h5 : ¬ 5 ∣ s) (hperf : sigma 1 (5 * s ^ 2) = 2 * (5 * s ^ 2)) (hb : 1 ≤ b)
    (hsu : s = 3 * 13 ^ b * u) (h3u : ¬ 3 ∣ u) (_h5u : ¬ 5 ∣ u) (h13u : ¬ 13 ∣ u) :
    sigma 1 (u ^ 2) * (13 ^ (2 * b + 1) - 1) = 180 * 13 ^ (2 * b - 1) * u ^ 2 := by
  -- Step 1: `3 σ (s^2) = 5 s^2`.
  have hcop5 : Nat.Coprime 5 (s ^ 2) :=
    Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5)
  have hperf' : sigma 1 (5 * s ^ 2) = 6 * sigma 1 (s ^ 2) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop5, sigma_five]
  rw [hperf'] at hperf
  have hthree : 3 * sigma 1 (s ^ 2) = 5 * s ^ 2 := by omega
  -- Step 2: the square decomposition and multiplicativity.
  have hsq : s ^ 2 = 3 ^ 2 * 13 ^ (2 * b) * u ^ 2 := by
    rw [hsu, mul_pow, mul_pow, ← pow_mul, Nat.mul_comm b 2]
  have h3u' : Nat.Coprime 3 u := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3u
  have h13u' : Nat.Coprime 13 u :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 13)).mpr h13u
  have hc1 : Nat.Coprime (3 ^ 2 * 13 ^ (2 * b)) (u ^ 2) :=
    Nat.Coprime.mul_left (Nat.Coprime.pow 2 2 h3u')
      (Nat.Coprime.pow_left (2 * b) (Nat.Coprime.pow_right 2 h13u'))
  have hc2 : Nat.Coprime (3 ^ 2) (13 ^ (2 * b)) :=
    Nat.Coprime.pow 2 (2 * b) (by norm_num : Nat.Coprime 3 13)
  have hsigmasq : sigma 1 (s ^ 2) = 13 * sigma 1 (13 ^ (2 * b)) * sigma 1 (u ^ 2) := by
    rw [hsq, isMultiplicative_sigma.map_mul_of_coprime hc1,
      isMultiplicative_sigma.map_mul_of_coprime hc2, sigma_nine]
  -- Step 3: `13 σ (13^(2b)) σ (u^2) = 15 · 13^(2b) · u^2`.
  have hA : 13 * sigma 1 (13 ^ (2 * b)) * sigma 1 (u ^ 2) = 15 * 13 ^ (2 * b) * u ^ 2 := by
    have h := hthree
    rw [hsigmasq, hsq] at h
    have h' : 3 * (13 * sigma 1 (13 ^ (2 * b)) * sigma 1 (u ^ 2))
        = 3 * (15 * 13 ^ (2 * b) * u ^ 2) := by
      rw [h]
      ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h'
  -- Step 4: `12 σ (13^(2b)) = 13^(2b+1) - 1`.
  have h12S : 12 * sigma 1 (13 ^ (2 * b)) = 13 ^ (2 * b + 1) - 1 := by
    have hgeom13 : (∑ i ∈ Finset.range (2 * b + 1), (13 : ℕ) ^ i) * 12
        = 13 ^ (2 * b + 1) - 1 := by
      have h := geom_sum_mul_of_one_le (x := 13) (n := 2 * b + 1) (by norm_num : (1 : ℕ) ≤ 13)
      simpa using h
    rw [sigma_one_apply_prime_pow (p := 13) (i := 2 * b) (by norm_num : Nat.Prime 13),
      ← hgeom13]
    exact Nat.mul_comm 12 _
  -- Step 5: `13^(2b) = 13 · 13^(2b-1)`, in the multiplication-friendly shape.
  have hpow : 13 ^ (2 * b - 1) * 13 = 13 ^ (2 * b) := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ 2 * b by omega)]
  -- Step 6: cancel one `13` from `hA` and multiply by `12`.
  have hMid : 12 * sigma 1 (13 ^ (2 * b)) * sigma 1 (u ^ 2) = 180 * 13 ^ (2 * b - 1) * u ^ 2 := by
    refine Nat.eq_of_mul_eq_mul_left (by norm_num : (0 : ℕ) < 13) ?_
    calc 13 * (12 * sigma 1 (13 ^ (2 * b)) * sigma 1 (u ^ 2))
        = 12 * (13 * sigma 1 (13 ^ (2 * b)) * sigma 1 (u ^ 2)) := by ring
      _ = 12 * (15 * 13 ^ (2 * b) * u ^ 2) := by rw [hA]
      _ = 13 * (180 * 13 ^ (2 * b - 1) * u ^ 2) := by rw [← hpow]; ring
  -- Step 7: substitute `h12S` and commute.
  rw [← h12S]
  calc sigma 1 (u ^ 2) * (12 * sigma 1 (13 ^ (2 * b)))
      = 12 * sigma 1 (13 ^ (2 * b)) * sigma 1 (u ^ 2) := by ring
    _ = 180 * 13 ^ (2 * b - 1) * u ^ 2 := hMid


/-! ### The primes of `u` are at least `17` -/

/-- In the `H1` class every prime factor of `u` is at least `17`: they are odd and avoid `3, 5, 7, 11, 13`,
and `{2, 3, 5, 7, 11, 13}` are exactly the primes below `17`. -/
theorem prime_ge_seventeen (u : ℕ) {p : ℕ} (huodd : Odd u) (h3 : ¬ 3 ∣ u) (h5 : ¬ 5 ∣ u)
    (h7 : ¬ 7 ∣ u) (h11 : ¬ 11 ∣ u) (h13 : ¬ 13 ∣ u) (hp : p.Prime) (hpu : p ∣ u) :
    17 ≤ p := by
  have hp2 : 2 ≤ p := hp.two_le
  by_contra hlt
  have hp16 : p ≤ 16 := by omega
  have h2u : ¬ 2 ∣ u := by
    rintro ⟨y, hy⟩
    obtain ⟨k, hk⟩ := huodd
    omega
  interval_cases p <;>
    first
      | (exact h2u hpu)
      | (exact h3 hpu)
      | (exact h5 hpu)
      | (exact h7 hpu)
      | (exact h11 hpu)
      | (exact h13 hpu)
      | (norm_num at hp)

/-! ### The two steps: at least two, respectively at most one, distinct prime factor of `u` -/

/-- **Open step.** No `H1`-class solution in which `u` has at least two distinct prime factors. -/
def H1 : Prop := ∀ (u b : ℕ), 1 ≤ b → Odd u → ¬ 3 ∣ u → ¬ 5 ∣ u → ¬ 13 ∣ u →
  (∀ p : ℕ, p.Prime → p ∣ u → 17 ≤ p) →
  (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ u ∧ q ∣ u ∧ p ≠ q) →
  sigma 1 (u ^ 2) * (13 ^ (2 * b + 1) - 1) ≠ 180 * 13 ^ (2 * b - 1) * u ^ 2

/-- **Provable step.** No `H1`-class solution in which `u` has at most one distinct prime factor
(`u = 1` or `u` a prime power): here `σ (u^2) / u^2 < 17/16 < 180/169`. -/
def H2 : Prop := ∀ (u b : ℕ), 1 ≤ b → Odd u → ¬ 3 ∣ u → ¬ 5 ∣ u → ¬ 13 ∣ u →
  (∀ p : ℕ, p.Prime → p ∣ u → 17 ≤ p) →
  ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ u ∧ q ∣ u ∧ p ≠ q) →
  sigma 1 (u ^ 2) * (13 ^ (2 * b + 1) - 1) ≠ 180 * 13 ^ (2 * b - 1) * u ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a388012_R1.H1 := by
  intro h1 h2 s hsodd h3 h9 h13 h5 hperf
  -- decompose `s = 3 * 13 ^ b * u`
  obtain ⟨b, u, hb, hsu, h3u, h5u, h13u, huodd⟩ := decomp hsodd h3 h9 h13 h5
  -- `7, 11 ∤ s` by abundance, hence `7, 11 ∤ u`
  have h7s : ¬ 7 ∣ s := fun h7 => not_seven_dvd h3 h13 h5 hperf h7
  have h11s : ¬ 11 ∣ s := fun h11 => not_eleven_dvd h3 h13 h5 hperf h11
  have h7u : ¬ 7 ∣ u := by
    rintro ⟨y, hy⟩
    exact h7s ⟨3 * 13 ^ b * y, by rw [hsu, hy]; ring⟩
  have h11u : ¬ 11 ∣ u := by
    rintro ⟨y, hy⟩
    exact h11s ⟨3 * 13 ^ b * y, by rw [hsu, hy]; ring⟩
  have hge17 : ∀ p : ℕ, p.Prime → p ∣ u → 17 ≤ p :=
    fun p hp hpu => prime_ge_seventeen u huodd h3u h5u h7u h11u h13u hp hpu
  -- the abundancy equation for `u`
  have hratio := h1_ratio hsodd h3 h9 h13 h5 hperf hb hsu h3u h5u h13u
  by_cases hsplit : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ u ∧ q ∣ u ∧ p ≠ q
  · exact h1 u b hb huodd h3u h5u h13u hge17 hsplit hratio
  · exact h2 u b hb huodd h3u h5u h13u hge17 hsplit hratio

end OMA.R_oeis_a388012_R1_H1_R2
