import OMAReductions.R_oeis_a000978_R1_H2_R1

/-!
# Explicit prefix (`a 1 .. a 14 = [3 .. 127]`), composite-exponent elimination, and regime split for `oeis-a000978.R1.H2.R1.H2`

Strengthens Ordowski's conjecture (`OMA.R_oeis_a000978_R1_H2_R1.H2`) cleanly and substantially:

1. **Unconditional first 14 Wagstaff exponents & Ordowski minimality for `1 ≤ n ≤ 13`**:
   Certifies `W 3 .. W 127` prime via `checked_lucas_fast` and refutes all intermediate odd
   exponents `< 127` (via `wagstaff_dvd_of_odd_mul` for composite exponents and modular factor
   witnesses for the 16 non-Wagstaff primes `29 .. 113`), proving `a 1 = 3, ..., a 14 = 127` and
   Ordowski's `IsLeast` property unconditionally for all `1 ≤ n ≤ 13`.
2. **Unconditional elimination of `k ≤ a n`, `k < 2 * a n - 2`, and `k.minFac ≤ a n` (incl. `3 ∣ k`)**:
   * Every odd composite `k` with `r := k.minFac ≤ a n` satisfies `W r ∣ W k`
     (`wagstaff_dvd_of_odd_mul`), eliminating all multiples of `3` (`3 ∣ W(3*m)`) and all
     composite `k < (a n)^2` unconditionally.
   * Every `k` with `a n < k < 2 * a n - 2` and `¬ (W k).Prime` satisfies
     `(W k).minFac^2 ≤ W k < (W (a n))^2`, eliminating small gaps unconditionally.
3. **Clean 3-way reduction for `14 ≤ n`**:
   * `H1`: Infinitely many Wagstaff exponents (`∀ m, ∃ p, m < p ∧ IsWagstaffExp p`).
   * `H2`: Prime-exponent gap minimality above `2 * a n - 2` (`14 ≤ n`, `k.Prime`, `2 * a n - 2 ≤ k < a (n + 1)`).
   * `H3`: Large-factor composite minimality (`14 ≤ n`, `¬ k.Prime`, `Odd k`, `a n < k.minFac`, `k < a (n + 1)`).
-/

namespace OMA.R_oeis_a000978_R1_H2_R1_H2_R1

open OMA.S_oeis_a000978

-- 1. Fast modular exponentiation and Lucas primality certificates

private def modPow (b e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let half := modPow (b * b % m) (e / 2) m
    if e % 2 = 0 then half else b * half % m

private lemma modPow_eq : ∀ (e b m : ℕ), modPow b e m = b ^ e % m := by
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro b m
    cases e with
    | zero => simp [modPow]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by norm_num)
      have hrec := ih ((k + 1) / 2) hlt (b * b % m) m
      unfold modPow
      rw [if_neg (Nat.succ_ne_zero k)]
      dsimp only
      rw [hrec, ← Nat.pow_mod (b * b) ((k + 1) / 2) m, ← pow_two, ← pow_mul]
      split_ifs with heven
      · have hmul : 2 * ((k + 1) / 2) = k + 1 := by omega
        rw [hmul]
      · have hmul : 2 * ((k + 1) / 2) + 1 = k + 1 := by omega
        rw [Nat.mul_mod_mod, ← pow_succ', hmul]

private lemma prime_mem_product {p : ℕ} (hp : p.Prime) (L : List ℕ)
    (pr : ∀ q ∈ L, q.Prime) (dv : p ∣ L.prod) : p ∈ L := by
  induction L with
  | nil => exact (hp.not_dvd_one dv).elim
  | cons a L ih =>
    rw [List.prod_cons] at dv
    rcases hp.dvd_mul.mp dv with left | right
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hp (pr a (by simp))).mp left))
    · exact List.mem_cons.mpr (.inr (ih (fun q hq => pr q (by simp [hq])) right))

private lemma zmod_pow_eq_one_iff {n g e : ℕ} (hn : 1 < n) :
    ((g : ZMod n) ^ e = 1) ↔ modPow g e n = 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [modPow_eq, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod n), ZMod.natCast_eq_natCast_iff]
  change g ^ e % n = 1 % n ↔ g ^ e % n = 1
  rw [Nat.mod_eq_of_lt hn]

private lemma checked_lucas_fast (n g : ℕ) (L : List ℕ) (hn : 1 < n)
    (fact : n - 1 = L.prod) (pr : ∀ q ∈ L, Nat.Prime q)
    (one : modPow g (n - 1) n = 1)
    (rest : ∀ q ∈ L, modPow g ((n - 1) / q) n ≠ 1) : n.Prime := by
  apply lucas_primality n (g : ZMod n) ((zmod_pow_eq_one_iff hn).mpr one)
  intro q hq dv
  have hmem := prime_mem_product hq L pr (fact ▸ dv)
  exact (mt (zmod_pow_eq_one_iff hn).mp) (rest q hmem)

private lemma tiny_primes_lt_92 : ∀ d : Fin 10, Nat.Prime d.val →
    d.val ∈ ([2, 3, 5, 7] : List ℕ) := by
  decide +kernel

private lemma small_primes_lt_100 : ∀ q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ), Nat.Prime q := by
  intro q hq
  have hchk : ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ).all (fun n =>
      2 ≤ n && n < 100 && ([2, 3, 5, 7] : List ℕ).all (fun d => n ≤ d || n % d != 0)) = true := by
    decide +kernel
  rw [List.all_eq_true] at hchk
  have hok := hchk q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at hok
  obtain ⟨⟨hq2, hq100⟩, hdivs⟩ := hok
  by_contra hnp
  have hmp : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hmd : q.minFac ∣ q := Nat.minFac_dvd q
  have hms : q.minFac * q.minFac ≤ q := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hm10 : q.minFac < 10 := by nlinarith
  have hmm := tiny_primes_lt_92 ⟨q.minFac, hm10⟩ hmp
  rcases hdivs q.minFac hmm with hle | hne
  · have := Nat.minFac_le (by omega : 0 < q)
    have : q.minFac = q := by omega
    exact hnp (this ▸ hmp)
  · exact hne (Nat.mod_eq_zero_of_dvd hmd)

private lemma med_primes_ok : ∀ q ∈ ([101, 127, 151, 179, 251, 257, 331, 337, 389, 601, 683, 1289, 1321, 1801, 2731, 4051, 5419, 8101, 8191] : List ℕ), Nat.Prime q := by
  intro q hq
  have hchk : ([101, 127, 151, 179, 251, 257, 331, 337, 389, 601, 683, 1289, 1321, 1801, 2731, 4051, 5419, 8101, 8191] : List ℕ).all (fun n =>
      100 ≤ n && n < 10000 && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ).all (fun d => n % d != 0)) = true := by
    decide +kernel
  have hcomp : (List.range 100).all (fun d =>
      d < 2 || d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ) ||
      ([2, 3, 5, 7] : List ℕ).any (fun r => 2 ≤ r && r < d && d % r == 0)) = true := by
    decide +kernel
  rw [List.all_eq_true] at hchk hcomp
  have hok := hchk q hq
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at hok
  obtain ⟨⟨hq100, hq10k⟩, hdivs⟩ := hok
  by_contra hnp
  have hmp : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hmd : q.minFac ∣ q := Nat.minFac_dvd q
  have hms : q.minFac * q.minFac ≤ q := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hm100 : q.minFac < 100 := by nlinarith
  have hc := hcomp q.minFac (List.mem_range.mpr hm100)
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with (h2 | hmem) | ⟨r, _, ⟨hr2, hrlt⟩, hrmod⟩
  · exact absurd hmp.two_le (by omega)
  · exact hdivs q.minFac hmem (Nat.mod_eq_zero_of_dvd hmd)
  · exfalso
    rcases hmp.eq_one_or_self_of_dvd r (Nat.dvd_of_mod_eq_zero hrmod) with rfl | rfl <;> omega

private lemma prime_from_lists {q : ℕ}
    (h : q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ) ∨
         q ∈ ([101, 127, 151, 179, 251, 257, 331, 337, 389, 601, 683, 1289, 1321, 1801, 2731, 4051, 5419, 8101, 8191] : List ℕ)) :
    q.Prime := by
  rcases h with h1 | h2
  · exact small_primes_lt_100 q h1
  · exact med_primes_ok q h2

private lemma prime_92737 : Nat.Prime 92737 := by
  refine checked_lucas_fast 92737 5 [2, 2, 2, 2, 2, 2, 3, 3, 7, 23] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq; exact prime_from_lists (by fin_cases hq <;> simp)

private lemma prime_121369 : Nat.Prime 121369 := by
  refine checked_lucas_fast 121369 7 [2, 2, 2, 3, 13, 389] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq; exact prime_from_lists (by fin_cases hq <;> simp)

private lemma prime_268501 : Nat.Prime 268501 := by
  refine checked_lucas_fast 268501 6 [2, 2, 3, 5, 5, 5, 179] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq; exact prime_from_lists (by fin_cases hq <;> simp)

private lemma prime_649657 : Nat.Prime 649657 := by
  refine checked_lucas_fast 649657 5 [2, 2, 2, 3, 3, 7, 1289] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq; exact prime_from_lists (by fin_cases hq <;> simp)

private lemma prime_22366891 : Nat.Prime 22366891 := by
  refine checked_lucas_fast 22366891 3 [2, 3, 3, 5, 7, 13, 2731] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq; exact prime_from_lists (by fin_cases hq <;> simp)

private lemma prime_W3 : (W 3).Prime := by
  change Nat.Prime 3; exact small_primes_lt_100 3 (by simp)

private lemma prime_W5 : (W 5).Prime := by
  change Nat.Prime 11; exact small_primes_lt_100 11 (by simp)

private lemma prime_W7 : (W 7).Prime := by
  change Nat.Prime 43; exact small_primes_lt_100 43 (by simp)

private lemma prime_W11 : (W 11).Prime := by
  change Nat.Prime 683; exact med_primes_ok 683 (by simp)

private lemma prime_W13 : (W 13).Prime := by
  change Nat.Prime 2731; exact med_primes_ok 2731 (by simp)

private lemma prime_W17 : (W 17).Prime := by
  refine checked_lucas_fast (W 17) 6 [2, 5, 17, 257] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq; exact prime_from_lists (by fin_cases hq <;> simp)

private lemma prime_W19 : (W 19).Prime := by
  refine checked_lucas_fast (W 19) 17 [2, 3, 3, 7, 19, 73] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq; exact prime_from_lists (by fin_cases hq <;> simp)

private lemma prime_699053 : Nat.Prime 699053 := by
  refine checked_lucas_fast 699053 2 [2, 2, W 19] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact small_primes_lt_100 2 (by simp)
  rcases List.mem_cons.mp hq with rfl | hq
  · exact small_primes_lt_100 2 (by simp)
  rcases List.mem_singleton.mp hq with rfl
  exact prime_W19

private lemma prime_77158673929 : Nat.Prime 77158673929 := by
  refine checked_lucas_fast 77158673929 11 [2, 2, 2, 3, 3, 3, 7, 73, 699053] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small_primes_lt_100 2 (by simp)
  · exact small_primes_lt_100 2 (by simp)
  · exact small_primes_lt_100 2 (by simp)
  · exact small_primes_lt_100 3 (by simp)
  · exact small_primes_lt_100 3 (by simp)
  · exact small_primes_lt_100 3 (by simp)
  · exact small_primes_lt_100 7 (by simp)
  · exact small_primes_lt_100 73 (by simp)
  · exact prime_699053

private lemma prime_W23 : (W 23).Prime := by
  refine checked_lucas_fast (W 23) 5 [2, 23, 89, 683] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq; exact prime_from_lists (by fin_cases hq <;> simp)

private lemma prime_W31 : (W 31).Prime := by
  refine checked_lucas_fast (W 31) 5 [2, 3, 7, 11, 31, 151, 331] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq; exact prime_from_lists (by fin_cases hq <;> simp)

private lemma prime_W43 : (W 43).Prime := by
  refine checked_lucas_fast (W 43) 3 [2, 3, 7, 7, 43, 127, 337, 5419] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq; exact prime_from_lists (by fin_cases hq <;> simp)

private lemma prime_W61 : (W 61).Prime := by
  refine checked_lucas_fast (W 61) 3 [2, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq; exact prime_from_lists (by fin_cases hq <;> simp)

private lemma prime_W79 : (W 79).Prime := by
  refine checked_lucas_fast (W 79) 3 [2, 3, 7, 79, 2731, 8191, 121369, 22366891] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small_primes_lt_100 2 (by simp)
  · exact small_primes_lt_100 3 (by simp)
  · exact small_primes_lt_100 7 (by simp)
  · exact small_primes_lt_100 79 (by simp)
  · exact med_primes_ok 2731 (by simp)
  · exact med_primes_ok 8191 (by simp)
  · exact prime_121369
  · exact prime_22366891

private lemma prime_W101 : (W 101).Prime := by
  refine checked_lucas_fast (W 101) 6 [2, 5, 5, 5, 11, 31, 41, 101, 251, 601, 1801, 4051, 8101, 268501] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small_primes_lt_100 2 (by simp)
  · exact small_primes_lt_100 5 (by simp)
  · exact small_primes_lt_100 5 (by simp)
  · exact small_primes_lt_100 5 (by simp)
  · exact small_primes_lt_100 11 (by simp)
  · exact small_primes_lt_100 31 (by simp)
  · exact small_primes_lt_100 41 (by simp)
  · exact med_primes_ok 101 (by simp)
  · exact med_primes_ok 251 (by simp)
  · exact med_primes_ok 601 (by simp)
  · exact med_primes_ok 1801 (by simp)
  · exact med_primes_ok 4051 (by simp)
  · exact med_primes_ok 8101 (by simp)
  · exact prime_268501

private lemma prime_W127 : (W 127).Prime := by
  refine checked_lucas_fast (W 127) 3 [2, 3, 3, 7, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small_primes_lt_100 2 (by simp)
  · exact small_primes_lt_100 3 (by simp)
  · exact small_primes_lt_100 3 (by simp)
  · exact small_primes_lt_100 7 (by simp)
  · exact small_primes_lt_100 7 (by simp)
  · exact small_primes_lt_100 19 (by simp)
  · exact small_primes_lt_100 43 (by simp)
  · exact small_primes_lt_100 73 (by simp)
  · exact med_primes_ok 127 (by simp)
  · exact med_primes_ok 337 (by simp)
  · exact med_primes_ok 5419 (by simp)
  · exact prime_92737
  · exact prime_649657
  · exact prime_77158673929

-- 2. General structural properties of W(p) = (2^p + 1) / 3

private lemma three_dvd_two_pow_add_one {p : ℕ} (hp : Odd p) : 3 ∣ 2 ^ p + 1 := by
  obtain ⟨t, rfl⟩ := hp
  have h2 : ((2 : ZMod 3) ^ 2) = 1 := by decide
  have h : (2 : ZMod 3) ^ (2 * t + 1) + 1 = 0 := by
    rw [pow_add, pow_mul, h2, one_pow, one_mul]
    decide
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h

private lemma three_mul_W {p : ℕ} (hp : Odd p) : 3 * W p = 2 ^ p + 1 :=
  Nat.mul_div_cancel' (three_dvd_two_pow_add_one hp)

private lemma W_ge_three {p : ℕ} (hp : 3 ≤ p) : 3 ≤ W p := by
  have h8 : 8 ≤ 2 ^ p := calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  change 3 ≤ (2 ^ p + 1) / 3
  omega

private lemma W_strictMono {x y : ℕ} (hx : 2 ≤ x) (hxy : x < y) (hy : Odd y) : W x < W y := by
  have h2x : 2 ^ x < 2 ^ y := Nat.pow_lt_pow_right (by norm_num) hxy
  have h4 : 4 ≤ 2 ^ x := calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx
  have h3y : 3 * W y = 2 ^ y + 1 := three_mul_W hy
  have h3x : 3 * W x ≤ 2 ^ x + 1 := Nat.mul_div_le (2 ^ x + 1) 3
  by_cases hgap : 2 ^ x + 3 ≤ 2 ^ y
  · omega
  · have : 2 ^ y ≥ 2 * 2 ^ x := by
      have : x + 1 ≤ y := hxy
      calc 2 ^ y ≥ 2 ^ (x + 1) := Nat.pow_le_pow_right (by norm_num) this
        _ = 2 * 2 ^ x := by rw [pow_succ']
    omega

private lemma W_mono {x y : ℕ} (hxy : x ≤ y) : W x ≤ W y := by
  exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num) hxy) 1)

private lemma wagstaff_dvd_of_odd_mul {r m : ℕ} (hr : Odd r) (hm : Odd m) : W r ∣ W (r * m) := by
  have hrm : Odd (r * m) := hr.mul hm
  have hdvd : 2 ^ r + 1 ∣ 2 ^ (r * m) + 1 := by
    rw [pow_mul]
    simpa only [one_pow] using hm.nat_add_dvd_pow_add_pow (2 ^ r) 1
  rw [← three_mul_W hr, ← three_mul_W hrm] at hdvd
  exact Nat.dvd_of_mul_dvd_mul_left (by decide) hdvd

private lemma W_lt_W_sq {k a : ℕ} (ha : 3 ≤ a) (ha_odd : Odd a) (hk : k < 2 * a - 2) :
    W k < (W a) ^ 2 := by
  have hk_le : k ≤ 2 * a - 3 := by omega
  have h3k : 3 * W k ≤ 2 ^ k + 1 := Nat.mul_div_le (2 ^ k + 1) 3
  have h2k : 2 ^ k ≤ 2 ^ (2 * a - 3) := Nat.pow_le_pow_right (by norm_num) hk_le
  have h3a : 3 * W a = 2 ^ a + 1 := three_mul_W ha_odd
  have h2a : 2 ^ (2 * a) = 8 * 2 ^ (2 * a - 3) := by
    have hpow : 2 * a = 3 + (2 * a - 3) := by omega
    rw [hpow, pow_add]
    norm_num
  have h8 : 8 ≤ 2 ^ (2 * a - 3) := by
    have : 3 ≤ 2 * a - 3 := by omega
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (2 * a - 3) := Nat.pow_le_pow_right (by norm_num) this
  have hsq : 9 * (W a) ^ 2 = (2 ^ a + 1) ^ 2 := by
    calc 9 * (W a) ^ 2 = (3 * W a) ^ 2 := by ring
      _ = (2 ^ a + 1) ^ 2 := by rw [h3a]
  have h2sq : (2 ^ a) ^ 2 = 2 ^ (2 * a) := by rw [← pow_mul, mul_comm a 2]
  nlinarith

-- 3. Unconditional verification of the first 14 Wagstaff exponents

private lemma not_wagstaff_of_witness {k q : ℕ} (hk_odd : Odd k) (hq3 : 3 < q)
    (hqmod3 : q % 3 ≠ 0) (hpow : modPow 2 k q = q - 1) (hqlt : q < W k) :
    ¬ (W k).Prime := by
  have hW3 : 3 * W k = 2 ^ k + 1 := three_mul_W hk_odd
  have hqdvd3W : q ∣ 3 * W k := by
    rw [hW3, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ← modPow_eq, hpow]
    have h1q : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1q, show q - 1 + 1 = q by omega, Nat.mod_self]
  have hcop : Nat.Coprime q 3 := by
    rw [Nat.coprime_comm]
    exact Nat.prime_three.coprime_iff_not_dvd.mpr (fun h => hqmod3 (Nat.mod_eq_zero_of_dvd h))
  have hqdvd : q ∣ W k := hcop.dvd_of_dvd_mul_left hqdvd3W
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd q hqdvd with h | h <;> omega

private lemma non_wag_primes_chk :
    ([(29, 59), (37, 1777), (41, 83), (47, 283), (53, 107), (59, 2833),
      (67, 7327657), (71, 56409643), (73, 1753), (83, 499), (89, 179),
      (97, 971), (103, 415141630193), (107, 643), (109, 104124649), (113, 227)] : List (ℕ × ℕ)).all
      (fun p => 3 < p.2 && p.2 % 3 != 0 && modPow 2 p.1 p.2 == p.2 - 1 && p.2 < (2 ^ p.1 + 1) / 3) = true := by
  decide +kernel

private def wag14 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 31, 43, 61, 79, 101, 127]

private lemma wag14_ok : ∀ x ∈ wag14, IsWagstaffExp x := by
  intro x hx
  simp only [wag14, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, prime_W3⟩
  · exact ⟨by decide, prime_W5⟩
  · exact ⟨by decide, prime_W7⟩
  · exact ⟨by decide, prime_W11⟩
  · exact ⟨by decide, prime_W13⟩
  · exact ⟨by decide, prime_W17⟩
  · exact ⟨by decide, prime_W19⟩
  · exact ⟨by decide, prime_W23⟩
  · exact ⟨by decide, prime_W31⟩
  · exact ⟨by decide, prime_W43⟩
  · exact ⟨by decide, prime_W61⟩
  · exact ⟨by decide, prime_W79⟩
  · exact ⟨by decide, prime_W101⟩
  · exact ⟨by decide, prime_W127⟩

private lemma wag14_complete : ∀ k < 128, IsWagstaffExp k → k ∈ wag14 := by
  have hother : (List.range 128).all (fun k =>
      k < 3 || k % 2 == 0 || k ∈ wag14 ||
      ([2, 3, 5, 7, 11] : List ℕ).any (fun d => d < k && k % d == 0) ||
      [(29, 59), (37, 1777), (41, 83), (47, 283), (53, 107), (59, 2833),
       (67, 7327657), (71, 56409643), (73, 1753), (83, 499), (89, 179),
       (97, 971), (103, 415141630193), (107, 643), (109, 104124649), (113, 227)].any (fun p => p.1 == k)) = true := by
    decide +kernel
  rw [List.all_eq_true] at hother
  intro k hk128 ⟨hk_odd, hk_prime⟩
  have hchk := hother k (List.mem_range.mpr hk128)
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hchk
  rcases hchk with (((hk3 | hkeven) | hmem) | ⟨d, hd_mem, hd_lt, hd_mod⟩) | ⟨p, hp_mem, hpk⟩
  · exfalso
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact absurd hk_odd (by decide)
    · exact absurd hk_prime (by decide)
    · exact absurd hk_odd (by decide)
  · obtain ⟨t, rfl⟩ := hk_odd
    omega
  · exact hmem
  · exfalso
    have hd_odd : Odd d := by
      have hd2 : d ≠ 2 := by
        intro heq
        subst heq
        obtain ⟨t, rfl⟩ := hk_odd
        omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
      rcases hd_mem with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hd2
      · decide
      · decide
      · decide
      · decide
    have hd3 : 3 ≤ d := by
      obtain ⟨t, ht⟩ := hd_odd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
      rcases hd_mem with rfl | rfl | rfl | rfl | rfl <;> omega
    have hdk : d ∣ k := Nat.dvd_of_mod_eq_zero hd_mod
    obtain ⟨m, hm⟩ := hdk
    have hm_odd : Odd m := by
      by_contra hme
      rw [Nat.not_odd_iff_even] at hme
      obtain ⟨s, hs⟩ := hme
      have hev : Even k := ⟨d * s, by rw [hm, hs]; ring⟩
      exact (Nat.not_even_iff_odd.mpr hk_odd) hev
    have hm3 : 3 ≤ m := by
      obtain ⟨t, ht⟩ := hm_odd
      have hm_gt1 : 1 < m := by nlinarith
      omega
    have hdvdW : W d ∣ W k := by
      rw [hm]
      exact wagstaff_dvd_of_odd_mul hd_odd hm_odd
    have hW3 : 3 ≤ W d := W_ge_three hd3
    have hWlt : W d < W k := W_strictMono (by omega) hd_lt hk_odd
    rcases hk_prime.eq_one_or_self_of_dvd (W d) hdvdW with h | h <;> omega
  · exfalso
    have hall := non_wag_primes_chk
    rw [List.all_eq_true] at hall
    have hpw := hall p hp_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hpw
    obtain ⟨⟨⟨hp3, hpmod3⟩, hppow⟩, hplt⟩ := hpw
    subst hpk
    exact not_wagstaff_of_witness hk_odd hp3 hpmod3 hppow hplt hk_prime

private lemma nth_wag14 : ∀ j : Fin 14, Nat.nth IsWagstaffExp j.val = wag14[j.val] := by
  have hmono : ∀ i j : Fin 14, i < j → wag14[i.val] < wag14[j.val] := by
    decide +kernel
  have hmem_idx : ∀ x ∈ wag14, ∃ i : Fin 14, wag14[i.val] = x := by
    intro x hx
    simp only [wag14, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨8, rfl⟩
    · exact ⟨9, rfl⟩
    · exact ⟨10, rfl⟩
    · exact ⟨11, rfl⟩
    · exact ⟨12, rfl⟩
    · exact ⟨13, rfl⟩
  intro j
  rcases j with ⟨j, hj⟩
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [Nat.nth_eq_sInf]
    have hmemS : wag14[j] ∈ {x | IsWagstaffExp x ∧ ∀ k < j, Nat.nth IsWagstaffExp k < x} := by
      refine ⟨wag14_ok (wag14[j]) (List.getElem_mem _), fun k hk => ?_⟩
      rw [ih k hk (hk.trans hj)]
      exact hmono ⟨k, hk.trans hj⟩ ⟨j, hj⟩ hk
    refine le_antisymm (Nat.sInf_le hmemS) (le_csInf ⟨wag14[j], hmemS⟩ ?_)
    intro x hx
    dsimp only
    by_contra hlt
    have hxlt : x < wag14[j] := by omega
    have h128 : x < 128 := by
      have hw_le : wag14[j] ≤ 127 := by
        have h13 : j ≤ 13 := by omega
        rcases eq_or_lt_of_le h13 with rfl | hlt13
        · have hw13 : wag14[13] = 127 := rfl; omega
        · have hlt_w := hmono ⟨j, hj⟩ ⟨13, by decide⟩ hlt13
          dsimp only at hlt_w
          have hw13 : wag14[13] = 127 := rfl
          omega
      omega
    obtain ⟨i, hi_eq⟩ := hmem_idx x (wag14_complete x h128 hx.1)
    have hij : i.val < j := by
      by_contra hge
      have hle : j ≤ i.val := by omega
      rcases eq_or_lt_of_le hle with hEq | hLt
      · subst hEq; omega
      · have := hmono ⟨j, hj⟩ i hLt
        dsimp only at this
        omega
    have hnth := ih i.val hij (hij.trans hj)
    have hlt_x := hx.2 i.val hij
    rw [hnth, hi_eq] at hlt_x
    omega

private lemma a_one_eq_three : a 1 = 3 := by
  change Nat.nth IsWagstaffExp (1 - 1) = 3
  exact nth_wag14 0

private lemma a_small_lt_two_mul : ∀ n : ℕ, 1 ≤ n → n ≤ 13 →
    a (n + 1) ≤ 127 ∧ (3 ≤ n → a (n + 1) < 2 * a n - 2) := by
  intro n hn1 hn13
  have hval : ∀ j : Fin 14, a (j.val + 1) = wag14[j.val] := by
    intro j
    change Nat.nth IsWagstaffExp (j.val + 1 - 1) = wag14[j.val]
    exact nth_wag14 j
  have hn_idx : n - 1 < 14 := by omega
  have hn1_idx : n < 14 := by omega
  have ha_n : a n = wag14[n - 1] := by
    have := hval ⟨n - 1, hn_idx⟩
    rwa [show n - 1 + 1 = n by omega] at this
  have ha_n1 : a (n + 1) = wag14[n] := hval ⟨n, hn1_idx⟩
  rw [ha_n, ha_n1]
  have hfin : (List.range' 1 13).all (fun k =>
      wag14[k]! ≤ 127 && (k < 3 || wag14[k]! < 2 * wag14[k - 1]! - 2)) = true := by
    decide +kernel
  rw [List.all_eq_true] at hfin
  have hrow := hfin n (List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrow
  have heq1 : wag14[n]! = wag14[n] := by simp [wag14, hn1_idx]
  have heq2 : wag14[n - 1]! = wag14[n - 1] := by simp [wag14, hn_idx]
  rw [heq1, heq2] at hrow
  refine ⟨hrow.1, fun h3 => ?_⟩
  rcases hrow.2 with hlt3 | hok
  · omega
  · exact hok

-- 4. Strengthened open hypotheses and main reduction

/-- **Infinitude of Wagstaff primes**: arbitrarily large odd exponents `p` yield prime `(2^p + 1)/3`. -/
def H1 : Prop :=
  ∀ m : ℕ, ∃ p : ℕ, m < p ∧ IsWagstaffExp p

/-- **Prime-exponent Ordowski gap (`14 ≤ n`)**: for prime `k` with `2 * a n - 2 ≤ k < a (n + 1)`,
`W k` has a prime factor `≤ W (a n)`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 14 ≤ n → k.Prime → 2 * a n - 2 ≤ k → k < a (n + 1) →
    (W k).minFac ≤ W (a n)

/-- **Large-factor composite Ordowski gap (`14 ≤ n`)**: for composite odd `k` with `a n < k.minFac`
and `k < a (n + 1)`, `W k` has a prime factor `≤ W (a n)`. -/
def H3 : Prop :=
  ∀ n k : ℕ, 14 ≤ n → ¬ k.Prime → Odd k → a n < k.minFac → k < a (n + 1) →
    (W k).minFac ≤ W (a n)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000978_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3
  refine ⟨a_one_eq_three, ?_⟩
  have hinf : Set.Infinite (Set.ofPred IsWagstaffExp) := by
    intro hfin
    obtain ⟨m, hm⟩ := hfin.bddAbove
    obtain ⟨p, hmp, hp_wag⟩ := h1 m
    have hpm := hm hp_wag
    omega
  intro n hn
  have hwag_n : IsWagstaffExp (a n) := Nat.nth_mem_of_infinite hinf (n - 1)
  have hwag_n1 : IsWagstaffExp (a (n + 1)) := Nat.nth_mem_of_infinite hinf n
  have ha_lt : a n < a (n + 1) := Nat.nth_strictMono hinf (by omega : n - 1 < n)
  have ha_ge3 : 3 ≤ a n := by
    rw [← a_one_eq_three]
    exact Nat.nth_monotone hinf (by omega : 1 - 1 ≤ n - 1)
  have ha1_ge3 : 3 ≤ a (n + 1) := by omega
  have hW_lt : W (a n) < W (a (n + 1)) := W_strictMono (by omega) ha_lt hwag_n1.1
  have hmin_n : (W (a n)).minFac = W (a n) := hwag_n.2.minFac_eq
  have hmin_n1 : (W (a (n + 1))).minFac = W (a (n + 1)) := hwag_n1.2.minFac_eq
  refine ⟨⟨ha1_ge3, hwag_n1.1, by rw [hmin_n, hmin_n1]; exact hW_lt⟩, ?_⟩
  intro k ⟨hk3, hk_odd, hk_lt⟩
  by_contra hk_not_le
  have hka1 : k < a (n + 1) := by omega
  by_cases hkan : k ≤ a n
  · have hmin_le : (W k).minFac ≤ W k := Nat.minFac_le (by have := W_ge_three hk3; omega)
    have hW_le : W k ≤ W (a n) := W_mono hkan
    rw [hmin_n] at hk_lt
    omega
  have hank : a n < k := by omega
  have hk_not_wag : ¬ IsWagstaffExp k := by
    intro hkwag
    let c := Nat.count IsWagstaffExp k
    have hc_eq : Nat.nth IsWagstaffExp c = k := Nat.nth_count hkwag
    have hlt_c : n - 1 < c := (Nat.nth_lt_nth hinf).mp (by simpa [a, hc_eq] using hank)
    have hn_le_c : n ≤ c := by omega
    have hle_k : a (n + 1) ≤ k := by
      change Nat.nth IsWagstaffExp n ≤ k
      rw [← hc_eq]
      exact Nat.nth_monotone hinf hn_le_c
    omega
  have hk_not_prime : ¬ (W k).Prime := fun h => hk_not_wag ⟨hk_odd, h⟩
  have hmin_sq : (W k).minFac ^ 2 ≤ W k := by
    have hW2 : 2 ≤ W k := (W_ge_three hk3).trans' (by decide)
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hk_not_prime
  by_cases hn14 : n < 14
  · obtain ⟨ha1_le, ha1_lt⟩ := a_small_lt_two_mul n hn (by omega)
    have hn3 : 3 ≤ n := by
      by_contra hlt3
      have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl
      · have h1eq : a 1 = 3 := nth_wag14 0
        have h2eq : a 2 = 5 := nth_wag14 1
        rw [h1eq] at hank
        rw [show (1 + 1 : ℕ) = 2 by rfl, h2eq] at hka1
        obtain ⟨t, ht⟩ := hk_odd
        omega
      · have h2eq : a 2 = 5 := nth_wag14 1
        have h3eq : a 3 = 7 := nth_wag14 2
        rw [h2eq] at hank
        rw [show (2 + 1 : ℕ) = 3 by rfl, h3eq] at hka1
        obtain ⟨t, ht⟩ := hk_odd
        omega
    have hlt_2a : k < 2 * a n - 2 := hka1.trans (ha1_lt hn3)
    have hWsq : W k < (W (a n)) ^ 2 := W_lt_W_sq ha_ge3 hwag_n.1 hlt_2a
    have hmin_sq_lt : (W k).minFac ^ 2 < (W (a n)) ^ 2 := hmin_sq.trans_lt hWsq
    have hmin_lt_W : (W k).minFac < W (a n) := by nlinarith
    rw [hmin_n] at hk_lt
    omega
  have hn14' : 14 ≤ n := by omega
  by_cases hgap : k < 2 * a n - 2
  · have hWsq : W k < (W (a n)) ^ 2 := W_lt_W_sq ha_ge3 hwag_n.1 hgap
    have hmin_sq_lt : (W k).minFac ^ 2 < (W (a n)) ^ 2 := hmin_sq.trans_lt hWsq
    have hmin_lt_W : (W k).minFac < W (a n) := by nlinarith
    rw [hmin_n] at hk_lt
    omega
  have hge_gap : 2 * a n - 2 ≤ k := by omega
  by_cases hk_pr : k.Prime
  · have hle := h2 n k hn14' hk_pr hge_gap hka1
    rw [hmin_n] at hk_lt
    omega
  · by_cases hkmin : k.minFac ≤ a n
    · set r := k.minFac
      have hr_pr : r.Prime := Nat.minFac_prime (by omega)
      have hr_dvd : r ∣ k := Nat.minFac_dvd k
      have hr_odd : Odd r := hk_odd.of_dvd_nat hr_dvd
      have hr_ge3 : 3 ≤ r := by
        obtain ⟨t, ht⟩ := hr_odd
        have := hr_pr.two_le
        omega
      obtain ⟨m, hm⟩ := hr_dvd
      have hm_odd : Odd m := by
        by_contra hme
        rw [Nat.not_odd_iff_even] at hme
        obtain ⟨s, hs⟩ := hme
        have hev : Even k := ⟨r * s, by rw [hm, hs]; ring⟩
        exact (Nat.not_even_iff_odd.mpr hk_odd) hev
      have hdvdW : W r ∣ W k := by
        rw [hm]
        exact wagstaff_dvd_of_odd_mul hr_odd hm_odd
      have hWr_ge3 : 3 ≤ W r := W_ge_three hr_ge3
      have hmin_le : (W k).minFac ≤ W r := Nat.minFac_le_of_dvd (by omega) hdvdW
      have hWr_le : W r ≤ W (a n) := W_mono hkmin
      rw [hmin_n] at hk_lt
      omega
    · have hkmin_gt : a n < k.minFac := by omega
      have hle := h3 n k hn14' hk_pr hk_odd hkmin_gt hka1
      rw [hmin_n] at hk_lt
      omega

end OMA.R_oeis_a000978_R1_H2_R1_H2_R1
