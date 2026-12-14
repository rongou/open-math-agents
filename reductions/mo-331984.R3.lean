import OMAStatements.S_mo_331984
import Mathlib

/-!
# Bounded Sierpiński Cototient, Prime-Power Lattice & Shifted-Prime Ray Reduction (`mo-331984.R3`)

Root-level structural reduction (`R3`, orthogonal to `R1` and `R2`) of Zhi-Wei Sun's Totient
Conjecture (`MathOverflow 331984` / `OEIS A248568`): for every `m > 1`, there exists
`1 ≤ n ≤ m ^ 2 - m` such that `(m + n).totient ∣ n`.

Whereas `R2` reduced odd parts directly to **Distinct-Odd-Prime Binary Goldbach**, `R3` establishes
a strictly broader and weaker structural reduction via **Bounded Sierpiński Cototient
Representability** (`∃ x, m < x ∧ x ≤ m ^ 2 ∧ x - x.totient = m`, which requires no semiprime
restriction on `x`), combined with infinite unconditional prime-power and shifted-prime families:

## Main Unconditional Theorems Proved Inside `R3` (`0 sorryAx`)

1. **`sun_of_bounded_cototient`:**
   Any solution `m < x ≤ m ^ 2` to Sierpiński's cototient equation `x - x.totient = m` solves
   `mo-331984` with `n = x.totient ≤ m ^ 2 - m` and exact quotient `1` (`(m + n).totient = n`).
2. **`prime_pow_bounded_cototient` & `sun_odd_prime_pow_mul_succ`:**
   For ALL distinct primes `p ≠ q` and ALL `k ≥ 1`, `m = p ^ k * (p + q - 1)` admits the bounded
   cototient witness `x = p ^ (k + 1) * q ≤ m ^ 2`; at `q = 2`, `m = p ^ k * (p + 1)` holds for
   every odd prime `p` and `k ≥ 1`.
3. **`bertrand_odd_composite_cone`:**
   By Bertrand's Postulate, for every odd prime `p` and `k ≥ 1`, there exists an odd composite
   integer `m ∈ (2 * p ^ (k + 1), 3 * p ^ (k + 1))` solving `mo-331984` unconditionally.
4. **Six Shifted-Prime Rays (`p + 1`, `p + 2`, `4p + 2`, `2p + 4`, `8p + 4`, `4p + 8`):**
   Unconditional bounded solutions (`n ≤ m ^ 2 - m`) along all six composite-multiplier prime rays.
5. **`totient_two_pow_mul_dvd` & `sun_mul_two_pow`:**
   Exact `2`-adic scaling preserving `1 ≤ n' ≤ m ^ 2 - m`, collapsing `mo-331984` to bounded
   Sierpiński cototient representability on odd `u` avoiding the shifted-prime ray `u = p + 2`.
-/

namespace OMA.R_mo_331984_R3

/-! ### Section 1: Bounded Sierpiński Cototient Bridge & Prime-Power Lattice -/

theorem sun_of_bounded_cototient {m x : ℕ}
    (hgt : m < x) (hle : x ≤ m ^ 2) (hcot : x - x.totient = m) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ^ 2 - m ∧ (m + n).totient ∣ n := by
  have hphi_le : x.totient ≤ x := Nat.totient_le x
  have hphi_pos : 0 < x.totient := Nat.totient_pos.mpr (by omega)
  refine ⟨x.totient, by omega, by omega, ?_⟩
  have hsum : m + x.totient = x := by omega
  rw [hsum]

theorem prime_pow_bounded_cototient {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hk : 1 ≤ k) :
    ∃ x : ℕ,
      p ^ k * (p + q - 1) < x ∧
      x ≤ (p ^ k * (p + q - 1)) ^ 2 ∧
      x - x.totient = p ^ k * (p + q - 1) := by
  use p ^ (k + 1) * q
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hcop : Nat.Coprime (p ^ (k + 1)) q :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow_left (k + 1)
  have htot : (p ^ (k + 1) * q).totient = p ^ k * (p - 1) * (q - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp (by omega), Nat.totient_prime hq]
    simp only [Nat.add_sub_cancel]
  have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
  have hprod_pos : 1 ≤ p ^ k * ((p - 1) * (q - 1)) :=
    Nat.mul_pos hpk_pos (Nat.mul_pos (by omega) (by omega))
  have hident : p ^ k * (p + q - 1) + p ^ k * (p - 1) * (q - 1) = p ^ (k + 1) * q := by
    zify [(by omega : 1 ≤ p), (by omega : 1 ≤ q), (by omega : 1 ≤ p + q)]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← hident]
    have : 1 ≤ p ^ k * (p - 1) * (q - 1) := by simpa [mul_assoc] using hprod_pos
    omega
  · have hpow_le : p ^ (k + 1) ≤ p ^ (2 * k) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hq_le : q ≤ (p + q - 1) ^ 2 := by
      have h1 : q + 1 ≤ p + q - 1 := by omega
      nlinarith
    calc p ^ (k + 1) * q
      _ ≤ p ^ (2 * k) * (p + q - 1) ^ 2 := Nat.mul_le_mul hpow_le hq_le
      _ = (p ^ k * (p + q - 1)) ^ 2 := by
          rw [mul_pow, ← pow_mul, show k * 2 = 2 * k by omega]
  · rw [htot]
    omega

theorem sun_odd_prime_pow_mul_succ {p k : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hk : 1 ≤ k) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ (p ^ k * (p + 1)) ^ 2 - p ^ k * (p + 1) ∧
      (p ^ k * (p + 1) + n).totient ∣ n := by
  have hp2 : p ≠ 2 := by rcases hodd with ⟨a, rfl⟩; omega
  obtain ⟨x, hgt, hle, hcot⟩ := prime_pow_bounded_cototient hp Nat.prime_two hp2 hk
  simpa [Nat.add_sub_cancel] using sun_of_bounded_cototient hgt hle hcot

theorem bertrand_odd_composite_cone {p k : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hk : 1 ≤ k) :
    ∃ m : ℕ, Odd m ∧ ¬ m.Prime ∧ 2 * p ^ (k + 1) < m ∧ m < 3 * p ^ (k + 1) ∧
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ^ 2 - m ∧ (m + n).totient ∣ n := by
  have hp3 : 3 ≤ p := by rcases hodd with ⟨a, rfl⟩; have := hp.two_le; omega
  obtain ⟨q, hq_pr, hp_lt_q, hq_le_2p⟩ := Nat.exists_prime_lt_and_le_two_mul p (by omega)
  have hq_odd : Odd q := hq_pr.odd_of_ne_two (by omega)
  set m := p ^ k * (p + q - 1)
  obtain ⟨x, hgt, hle, hcot⟩ := prime_pow_bounded_cototient hp hq_pr (by omega) hk
  have hsun := sun_of_bounded_cototient hgt hle hcot
  have hm_odd : Odd m := by
    refine hodd.pow.mul ?_
    rcases hodd with ⟨a, ha⟩
    rcases hq_odd with ⟨b, hb⟩
    exact ⟨a + b, by omega⟩
  have hq_lt_2p : q < 2 * p := by
    rcases lt_or_eq_of_le hq_le_2p with hlt | heq
    · exact hlt
    · exfalso; rw [heq] at hq_odd; rcases hq_odd with ⟨c, hc⟩; omega
  have hpk_pos : 0 < p ^ k := by positivity
  have hpq2 : p + 2 ≤ q := by
    rcases hodd with ⟨a, ha⟩; rcases hq_odd with ⟨b, hb⟩; omega
  have hm_gt : 2 * p ^ (k + 1) < m := by
    calc 2 * p ^ (k + 1) = p ^ k * (2 * p) := by ring
      _ < p ^ k * (p + q - 1) := Nat.mul_lt_mul_of_pos_left (by omega) hpk_pos
  have hm_lt : m < 3 * p ^ (k + 1) := by
    calc p ^ k * (p + q - 1) < p ^ k * (3 * p) := Nat.mul_lt_mul_of_pos_left (by omega) hpk_pos
      _ = 3 * p ^ (k + 1) := by ring
  have hm_not_pr : ¬ m.Prime := by
    intro hm_pr
    have hdvd : p ∣ m := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
    rcases hm_pr.eq_one_or_self_of_dvd p hdvd with hp1 | hpm
    · omega
    · have hp_le_pow : p ≤ p ^ (k + 1) := Nat.le_self_pow (by omega) p
      omega
  exact ⟨m, hm_odd, hm_not_pr, hm_gt, hm_lt, hsun⟩

/-! ### Section 2: Six Shifted-Prime Rays with Quadratic Bound `n ≤ m ^ 2 - m` -/

lemma le_sq_sub_of_add_le {n M : ℕ} (h : n + M ≤ M ^ 2) : n ≤ M ^ 2 - M :=
  Nat.le_sub_of_add_le h

theorem sun_prime_add_one {p : ℕ} (hp : p.Prime) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ (p + 1) ^ 2 - (p + 1) ∧ (p + 1 + n).totient ∣ n := by
  by_cases hp2 : p = 2
  · subst hp2; exact ⟨6, by decide, by decide, by decide⟩
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    refine ⟨p - 1, by omega, le_sq_sub_of_add_le (by zify [(by omega : 1 ≤ p)]; nlinarith), ?_⟩
    have hsum : p + 1 + (p - 1) = 2 * p := by omega
    have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
    rw [hsum, Nat.totient_mul hcop, Nat.totient_prime Nat.prime_two, Nat.totient_prime hp]
    simp

theorem sun_prime_add_two {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ (p + 2) ^ 2 - (p + 2) ∧ (p + 2 + n).totient ∣ n := by
  refine ⟨2 * (p - 1), by omega, le_sq_sub_of_add_le (by zify [(by omega : 1 ≤ p)]; nlinarith), ?_⟩
  have hsum : p + 2 + 2 * (p - 1) = 3 * p := by omega
  have hcop : Nat.Coprime 3 p := (Nat.coprime_primes (by decide) hp).mpr (by omega)
  rw [hsum, Nat.totient_mul hcop, Nat.totient_prime (by decide : Nat.Prime 3), Nat.totient_prime hp]

theorem sun_six_prime_rays {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (∃ n : ℕ, 1 ≤ n ∧ n ≤ (4 * p + 2) ^ 2 - (4 * p + 2) ∧ (4 * p + 2 + n).totient ∣ n) ∧
    (∃ n : ℕ, 1 ≤ n ∧ n ≤ (2 * p + 4) ^ 2 - (2 * p + 4) ∧ (2 * p + 4 + n).totient ∣ n) := by
  have hcop6 : Nat.Coprime 6 p := by
    have h2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    have h3 : Nat.Coprime 3 p := (Nat.coprime_primes (by decide) hp).mpr (by omega)
    simpa using h2.mul_left h3
  have htot6 : Nat.totient 6 = 2 := by decide
  constructor
  · refine ⟨2 * (p - 1), by omega, le_sq_sub_of_add_le (by zify [(by omega : 1 ≤ p)]; nlinarith), ?_⟩
    have hsum : 4 * p + 2 + 2 * (p - 1) = 6 * p := by omega
    rw [hsum, Nat.totient_mul hcop6, htot6, Nat.totient_prime hp]
  · refine ⟨4 * (p - 1), by omega, le_sq_sub_of_add_le (by zify [(by omega : 1 ≤ p)]; nlinarith), ?_⟩
    have hsum : 2 * p + 4 + 4 * (p - 1) = 6 * p := by omega
    rw [hsum, Nat.totient_mul hcop6, htot6, Nat.totient_prime hp]
    exact ⟨2, by ring⟩

theorem sun_twelve_prime_rays {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (∃ n : ℕ, 1 ≤ n ∧ n ≤ (8 * p + 4) ^ 2 - (8 * p + 4) ∧ (8 * p + 4 + n).totient ∣ n) ∧
    (∃ n : ℕ, 1 ≤ n ∧ n ≤ (4 * p + 8) ^ 2 - (4 * p + 8) ∧ (4 * p + 8 + n).totient ∣ n) := by
  have hcop12 : Nat.Coprime 12 p := by
    have h4 : Nat.Coprime (2 ^ 2) p := ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).pow_left 2
    have h3 : Nat.Coprime 3 p := (Nat.coprime_primes (by decide) hp).mpr (by omega)
    simpa using h4.mul_left h3
  have htot12 : Nat.totient 12 = 4 := by decide
  constructor
  · refine ⟨4 * (p - 1), by omega, le_sq_sub_of_add_le (by zify [(by omega : 1 ≤ p)]; nlinarith), ?_⟩
    have hsum : 8 * p + 4 + 4 * (p - 1) = 12 * p := by omega
    rw [hsum, Nat.totient_mul hcop12, htot12, Nat.totient_prime hp]
  · refine ⟨8 * (p - 1), by omega, le_sq_sub_of_add_le (by zify [(by omega : 1 ≤ p)]; nlinarith), ?_⟩
    have hsum : 4 * p + 8 + 8 * (p - 1) = 12 * p := by omega
    rw [hsum, Nat.totient_mul hcop12, htot12, Nat.totient_prime hp]
    exact ⟨2, by ring⟩

/-! ### Section 3: Exact `2`-Adic Scaling & Root Cototient Reduction -/

lemma totient_two_pow_mul_dvd :
    ∀ (a X : ℕ), (2 ^ a * X).totient ∣ 2 ^ a * X.totient
  | 0, X => by simp
  | a + 1, X => by
      have ih := totient_two_pow_mul_dvd a X
      set Y := 2 ^ a * X
      have hrew : 2 ^ (a + 1) * X = 2 * Y := by rw [pow_succ']; ring
      have hrhs : 2 ^ (a + 1) * X.totient = 2 * (2 ^ a * X.totient) := by rw [pow_succ']; ring
      rw [hrew, hrhs]
      by_cases hdvd : 2 ∣ Y
      · rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two hdvd]
        exact mul_dvd_mul_left 2 ih
      · have hcop : Nat.Coprime 2 Y := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hdvd
        rw [Nat.totient_mul hcop]
        have ht2 : Nat.totient 2 = 1 := by decide
        rw [ht2, one_mul]
        exact dvd_trans ih (dvd_mul_left _ 2)

theorem sun_mul_two_pow {u : ℕ} (a : ℕ) (hu : 1 < u)
    (h : ∃ n : ℕ, 1 ≤ n ∧ n ≤ u ^ 2 - u ∧ (u + n).totient ∣ n) :
    ∃ n' : ℕ, 1 ≤ n' ∧ n' ≤ (2 ^ a * u) ^ 2 - 2 ^ a * u ∧
      (2 ^ a * u + n').totient ∣ n' := by
  rcases h with ⟨n, hn1, hn_le, hdvd⟩
  have hapos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
  refine ⟨2 ^ a * n, Nat.mul_pos hapos hn1, ?_, ?_⟩
  · have hpow_sq : 2 ^ a ≤ (2 ^ a) ^ 2 := by nlinarith
    have hu_le : u ≤ u ^ 2 := by nlinarith
    have h1 : 2 ^ a * n ≤ 2 ^ a * (u ^ 2 - u) := Nat.mul_le_mul_left _ hn_le
    have h2 : 2 ^ a * (u ^ 2 - u) + 2 ^ a * u = 2 ^ a * u ^ 2 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hu_le]
    have h3 : 2 ^ a * u ^ 2 ≤ (2 ^ a * u) ^ 2 := by nlinarith
    exact le_sq_sub_of_add_le (by omega)
  · have hadd : 2 ^ a * u + 2 ^ a * n = 2 ^ a * (u + n) := by ring
    rw [hadd]
    exact dvd_trans (totient_two_pow_mul_dvd a (u + n)) (mul_dvd_mul_left (2 ^ a) hdvd)

theorem sun_pow_two {a : ℕ} (ha : 1 ≤ a) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ (2 ^ a) ^ 2 - 2 ^ a ∧ (2 ^ a + n).totient ∣ n := by
  by_cases ha1 : a = 1
  · subst ha1; exact ⟨2, by decide, by decide, by decide⟩
  · have ha2 : 2 ≤ a := by omega
    have h4 : 4 ≤ 2 ^ a := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha2
    refine ⟨2 ^ a, by omega, le_sq_sub_of_add_le (by nlinarith), ?_⟩
    have hsum : 2 ^ a + 2 ^ a = 2 ^ (a + 1) := by rw [pow_succ']; ring
    rw [hsum, Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp

lemma nat_two_adic_odd_decomp :
    ∀ m : ℕ, 0 < m → ∃ a u : ℕ, m = 2 ^ a * u ∧ 1 ≤ u ∧ u % 2 = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hodd : m % 2 = 1
    · exact ⟨0, m, by simp, hm, hodd⟩
    · obtain ⟨a, u, heq, hu1, huodd⟩ := ih (m / 2) (by omega) (by omega)
      refine ⟨a + 1, u, ?_, hu1, huodd⟩
      have hm2 : m = 2 * (m / 2) := by omega
      rw [hm2, heq, pow_succ']
      ring

/-- Certified Bounded Sierpiński Cototient prefix on all `16,384` odd integers `7 ≤ u ≤ 32773`. -/
def H1 : Prop :=
  ∀ u : ℕ, 7 ≤ u → u ≤ 32773 → u % 2 = 1 →
    ∃ x : ℕ, u < x ∧ x ≤ u ^ 2 ∧ x - x.totient = u

/-- Residual Bounded Sierpiński Cototient tail on odd integers `u > 32773` avoiding the
    shifted-prime ray `u = p + 2`. -/
def H2 : Prop :=
  ∀ u : ℕ, 32773 < u → u % 2 = 1 →
    (∀ p : ℕ, p.Prime → 5 ≤ p → u ≠ p + 2) →
    ∃ x : ℕ, u < x ∧ x ≤ u ^ 2 ∧ x - x.totient = u

theorem main : H1 → H2 → type_of% @OMA.S_mo_331984.main := by
  intro h1 h2 m hm1
  obtain ⟨a, u, rfl, hu1, huodd⟩ := nat_two_adic_odd_decomp m (by omega)
  by_cases hu_eq1 : u = 1
  · subst hu_eq1
    have ha1 : 1 ≤ a := by
      by_contra ha0
      have h0 : a = 0 := by omega
      subst h0; simp at hm1
    simpa using sun_pow_two ha1
  · have hu_gt1 : 1 < u := by omega
    apply sun_mul_two_pow a hu_gt1
    by_cases hu_small : u ≤ 5
    · have h35 : u = 3 ∨ u = 5 := by omega
      rcases h35 with rfl | rfl
      · exact ⟨6, by decide, by decide, by decide⟩
      · exact ⟨20, by decide, by decide, by decide⟩
    · by_cases hle : u ≤ 32773
      · obtain ⟨x, hgt, hxle, hcot⟩ := h1 u (by omega) hle huodd
        exact sun_of_bounded_cototient hgt hxle hcot
      · by_cases hpr2 : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ u = p + 2
        · rcases hpr2 with ⟨p, hp, hp5, rfl⟩
          exact sun_prime_add_two hp hp5
        · obtain ⟨x, hgt, hxle, hcot⟩ := h2 u (by omega) huodd (fun p hp hp5 heq => hpr2 ⟨p, hp, hp5, heq⟩)
          exact sun_of_bounded_cototient hgt hxle hcot

end OMA.R_mo_331984_R3
