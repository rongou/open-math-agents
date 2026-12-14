import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H1.R1.H1.R1.H1.R1
-- of step BealConjecture.beal_conjecture.R1.H1.R1.H1.R1.H1
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Complete zero-set_option Legendre sieve (197 <= p) + full triple Barlow-Abel cofactor descent
-- for Case I of Fermat's Last Theorem (a^p + b^p = c^p, p nmid a*b*c, 6 SG primes composite):
--   1. Proves 197 <= p unconditionally via a 4-chunk zero-set_option prime sieve eliminating
--      all 42 primes 5 <= p < 197 against {2p+1, 4p+1, 8p+1, 10p+1, 14p+1, 16p+1}.
--   2. Excludes a = b, establishes full pairwise coprimality (a.Coprime b, a.Coprime c,
--      b.Coprime c) and 2 | a*b*c.
--   3. Proves ALL THREE simultaneous unramified Barlow-Abel p-th power factorizations:
--      a + b = s^p (c = s*t), c - a = u^p (b = u*x), c - b = v^p (a = v*y),
--      with universal cyclotomic prime support (2*p | q - 1), mod-(2*p) = 1, 2*p + 1 lower bounds
--      on all three cofactors (t, x, y), and Chebyshev height bounds on (s, t).
--   4. Splits cleanly on 2-adic parity into two disjoint primitive walls:
--      H1: Even c, Odd a, Odd b, 0 < b < a < c, Even s, Odd u, Odd v, 2^p | a + b.
--      H2: Odd c, normalized Even a, Odd b, Odd s, Odd u, Even v (2 <= v), 2^p | c - b.

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H1_R1

/-- Case I FLT even-`c` wall (`Even c`, `Odd a`, `Odd b`, normalized `0 < b < a < c`):
`197 ≤ p` with all six Sophie Germain / Legendre non-primality exclusions, full pairwise
coprimality, and all three simultaneous Barlow-Abel cofactor factorizations `a + b = s ^ p`,
`c = s * t`, `c - a = u ^ p`, `b = u * x`, `c - b = v ^ p`, `a = v * y` with `2 * p ∣ q - 1`
prime support, `2 ^ p ∣ a + b`, and Chebyshev height bounds. -/
def H1 : Prop :=
  ∀ p a b c s t u x v y : ℕ, p.Prime → 197 ≤ p →
    ¬ (2 * p + 1).Prime → ¬ (4 * p + 1).Prime → ¬ (8 * p + 1).Prime →
    ¬ (10 * p + 1).Prime → ¬ (14 * p + 1).Prime → ¬ (16 * p + 1).Prime →
    0 < b → b < a → a < c → a.Coprime b → a.Coprime c → b.Coprime c →
    ¬ p ∣ a * b * c → Odd a → Odd b → Even c →
    2 ≤ s → 2 * p + 1 ≤ t → Odd t → t % (2 * p) = 1 → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    0 < u → 2 * p + 1 ≤ x → Odd x → x % (2 * p) = 1 → u.Coprime x →
    (∀ q : ℕ, q.Prime → q ∣ x → 2 * p ∣ q - 1) →
    0 < v → 2 * p + 1 ≤ y → Odd y → y % (2 * p) = 1 → v.Coprime y →
    (∀ q : ℕ, q.Prime → q ∣ y → 2 * p ∣ q - 1) →
    Even s → Odd u → Odd v → 2 ^ p ∣ a + b →
    t < s ^ (p - 1) → (s ^ (p - 1)) ^ p ≤ 2 ^ (p - 1) * t ^ p →
    a + b = s ^ p → c = s * t → c - a = u ^ p → b = u * x → c - b = v ^ p → a = v * y →
    a ^ p + b ^ p ≠ c ^ p

/-- Case I FLT odd-`c` wall (`Odd c`, normalized by `a ↔ b` symmetry to `Even a`, `Odd b`):
`197 ≤ p` with all six Sophie Germain / Legendre non-primality exclusions, full pairwise
coprimality, and all three simultaneous Barlow-Abel cofactor factorizations `a + b = s ^ p`,
`c = s * t`, `c - a = u ^ p`, `b = u * x`, `c - b = v ^ p`, `a = v * y` with `2 * p ∣ q - 1`
prime support, `2 ≤ v`, `2 ^ p ∣ c - b`, and Chebyshev height bounds. -/
def H2 : Prop :=
  ∀ p a b c s t u x v y : ℕ, p.Prime → 197 ≤ p →
    ¬ (2 * p + 1).Prime → ¬ (4 * p + 1).Prime → ¬ (8 * p + 1).Prime →
    ¬ (10 * p + 1).Prime → ¬ (14 * p + 1).Prime → ¬ (16 * p + 1).Prime →
    0 < a → 0 < b → a < c → b < c → a.Coprime b → a.Coprime c → b.Coprime c →
    ¬ p ∣ a * b * c → Even a → Odd b → Odd c →
    2 ≤ s → 2 * p + 1 ≤ t → Odd t → t % (2 * p) = 1 → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    0 < u → 2 * p + 1 ≤ x → Odd x → x % (2 * p) = 1 → u.Coprime x →
    (∀ q : ℕ, q.Prime → q ∣ x → 2 * p ∣ q - 1) →
    2 ≤ v → 2 * p + 1 ≤ y → Odd y → y % (2 * p) = 1 → v.Coprime y →
    (∀ q : ℕ, q.Prime → q ∣ y → 2 * p ∣ q - 1) →
    Odd s → Odd u → Even v → 2 ^ p ∣ c - b →
    t < s ^ (p - 1) → (s ^ (p - 1)) ^ p ≤ 2 ^ (p - 1) * t ^ p →
    a + b = s ^ p → c = s * t → c - a = u ^ p → b = u * x → c - b = v ^ p → a = v * y →
    a ^ p + b ^ p ≠ c ^ p

section Helpers

private theorem equal_or_split {q p : ℕ} [Fact q.Prime] (hp : p.Prime)
    {x y : ZMod q} (hy : y ≠ 0) (he : x ^ p = y ^ p) : x = y ∨ p ∣ q - 1 := by
  have hx : x ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at he
    exact pow_ne_zero _ hy he.symm
  have h1 : (x / y) ^ p = 1 := by
    rw [div_pow, he, div_self (pow_ne_zero _ hy)]
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one h1) with h | h
  · left
    have hh := pow_orderOf_eq_one (x / y)
    rw [h, pow_one] at hh
    exact (div_eq_one_iff_eq hy).mp hh
  · right
    simpa [h] using ZMod.orderOf_dvd_card_sub_one (div_ne_zero hx hy)

private theorem coprime_mul_eq_pow {x y m n : ℕ} (hn : n ≠ 0)
    (hcop : x.Coprime y) (hmul : x * y = m ^ n) :
    ∃ a b : ℕ, x = a ^ n ∧ y = b ^ n ∧ m = a * b ∧ a.Coprime b := by
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm y x).trans hmul)
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · apply (Nat.pow_left_inj hn).mp
    rw [mul_pow, ← ha, ← hb, hmul]
  · rw [ha, hb] at hcop
    exact (hcop.coprime_dvd_left (dvd_pow_self a hn)).coprime_dvd_right (dvd_pow_self b hn)

private theorem dvd_right_of_add_eq {p a b c : ℕ} (hp : p.Prime)
    (ha : p ∣ a) (hc : p ∣ c) (heq : a + b = c) : p ∣ b := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hc
  have hxy : x ≤ y := Nat.le_of_mul_le_mul_left (show p * x ≤ p * y by omega) hp.pos
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hxy
  refine ⟨z, ?_⟩
  rw [hz, mul_add] at hy
  omega

private theorem pow_ne_two_of_ge_five {w p : ℕ} (hp : 5 ≤ p) : w ^ p ≠ 2 := by
  intro h
  by_cases hw0 : w = 0
  · rw [hw0, zero_pow (by omega)] at h
    omega
  · by_cases hw1 : w = 1
    · rw [hw1, one_pow] at h
      omega
    · have hw2 : 2 ≤ w := by omega
      have h32 : 2 ^ 5 ≤ w ^ p :=
        le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hp) (Nat.pow_le_pow_left hw2 p)
      norm_num at h32
      omega

private theorem two_mul_le_two_pow_pred : ∀ p : ℕ, 5 ≤ p → 2 * p ≤ 2 ^ (p - 1) := by
  intro p
  induction p with
  | zero =>
    intro h
    omega
  | succ n ih =>
    intro h
    by_cases hn4 : n = 4
    · subst hn4
      decide
    · have ih' := ih (by omega)
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        rw [← pow_succ', show n - 1 + 1 = n by omega]
      have hsub : n + 1 - 1 = n := by omega
      rw [hsub, hpow]
      omega

private theorem chebyshev_step (a b k : ℕ) :
    (a + b) * (a ^ k + b ^ k) ≤ 2 * (a ^ (k + 1) + b ^ (k + 1)) := by
  rcases le_total b a with h | h
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_left h k)
    have hid : 2 * (a ^ (k + 1) + b ^ (k + 1)) =
        (a + b) * (a ^ k + b ^ k) + d * e := by
      rw [pow_succ', pow_succ', he, hd]
      ring
    omega
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_left h k)
    have hid : 2 * (a ^ (k + 1) + b ^ (k + 1)) =
        (a + b) * (a ^ k + b ^ k) + d * e := by
      rw [pow_succ', pow_succ', he, hd]
      ring
    omega

private theorem chebyshev_pow (a b : ℕ) :
    ∀ k : ℕ, 1 ≤ k → (a + b) ^ k ≤ 2 ^ (k - 1) * (a ^ k + b ^ k) := by
  intro k
  induction k with
  | zero =>
    intro h
    omega
  | succ n ih =>
    intro _
    by_cases hn0 : n = 0
    · subst hn0
      simp
    · have ih' := ih (by omega)
      have h1 : (a + b) ^ (n + 1) ≤ (a + b) * (2 ^ (n - 1) * (a ^ n + b ^ n)) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left (a + b) ih'
      have h2 : 2 ^ (n - 1) * ((a + b) * (a ^ n + b ^ n)) ≤
          2 ^ (n - 1) * (2 * (a ^ (n + 1) + b ^ (n + 1))) :=
        Nat.mul_le_mul_left (2 ^ (n - 1)) (chebyshev_step a b n)
      have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
        rw [← pow_succ, show n - 1 + 1 = n by omega]
      have hsub : n + 1 - 1 = n := by omega
      rw [hsub]
      calc
        (a + b) ^ (n + 1) ≤ (a + b) * (2 ^ (n - 1) * (a ^ n + b ^ n)) := h1
        _ = 2 ^ (n - 1) * ((a + b) * (a ^ n + b ^ n)) := by ring
        _ ≤ 2 ^ (n - 1) * (2 * (a ^ (n + 1) + b ^ (n + 1))) := h2
        _ = 2 ^ n * (a ^ (n + 1) + b ^ (n + 1)) := by rw [hpow]; ring

private theorem pow_add_pow_lt_add_pow {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∀ k : ℕ, 2 ≤ k → a ^ k + b ^ k < (a + b) ^ k := by
  intro k
  induction k with
  | zero =>
    intro h
    omega
  | succ n ih =>
    intro hk
    by_cases hn1 : n = 1
    · subst hn1
      have hexp : (a + b) ^ (1 + 1) = a ^ (1 + 1) + 2 * (a * b) + b ^ (1 + 1) := by ring
      have hab_pos : 0 < a * b := Nat.mul_pos ha hb
      omega
    · have hlt := ih (by omega)
      have h1 : a ^ (n + 1) + b ^ (n + 1) ≤ (a + b) * (a ^ n + b ^ n) := by
        have heq : (a + b) * (a ^ n + b ^ n) =
            a ^ (n + 1) + b ^ (n + 1) + a * b ^ n + b * a ^ n := by
          rw [pow_succ', pow_succ']
          ring
        omega
      have h2 : (a + b) * (a ^ n + b ^ n) < (a + b) * (a + b) ^ n :=
        Nat.mul_lt_mul_of_pos_left hlt (by omega)
      rw [pow_succ' (a + b)]
      exact lt_of_le_of_lt h1 h2

private theorem int_add_pow_cofactor {D X : ℤ} {p : ℕ} (hp3 : 3 ≤ p) (hodd : Odd p) :
    (D + (-X)) ^ p + X ^ p =
      D * ((p : ℤ) * X ^ (p - 1) + D * ((p.choose 2 : ℤ) * (-X) ^ (p - 2)) +
        D ^ 2 * ∑ j ∈ Finset.range (p - 2),
          D ^ j * (-X) ^ (p - (j + 3)) * (p.choose (j + 3) : ℤ)) := by
  have hneg_even : (-X) ^ (p - 1) = X ^ (p - 1) := by
    obtain ⟨k, hk⟩ := hodd
    have h2k : p - 1 = 2 * k := by omega
    rw [h2k, pow_mul, pow_mul]
    congr 1
    ring
  have hbinom : (D + (-X)) ^ p =
      (∑ k ∈ Finset.range p, D ^ (k + 1) * (-X) ^ (p - (k + 1)) * (p.choose (k + 1) : ℤ)) +
        D ^ 0 * (-X) ^ (p - 0) * (p.choose 0 : ℤ) := by
    calc
      (D + (-X)) ^ p =
          ∑ m ∈ Finset.range (p + 1), D ^ m * (-X) ^ (p - m) * (p.choose m : ℤ) :=
        add_pow D (-X) p
      _ = _ :=
        Finset.sum_range_succ' (fun m => D ^ m * (-X) ^ (p - m) * (p.choose m : ℤ)) p
  have h0 : D ^ 0 * (-X) ^ (p - 0) * (p.choose 0 : ℤ) = -(X ^ p) := by
    rw [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, Odd.neg_pow hodd X]
    ring
  rw [h0] at hbinom
  have hrf1 : Finset.range p = Finset.range ((p - 1) + 1) := by congr 1; omega
  rw [hrf1, Finset.sum_range_succ'] at hbinom
  have h1 : D ^ (0 + 1) * (-X) ^ (p - (0 + 1)) * (p.choose (0 + 1) : ℤ) =
      D * ((p : ℤ) * X ^ (p - 1)) := by
    have h01 : 0 + 1 = 1 := rfl
    rw [h01, pow_one, Nat.choose_one_right, hneg_even]
    ring
  rw [h1] at hbinom
  have hrf2 : Finset.range (p - 1) = Finset.range ((p - 2) + 1) := by congr 1; omega
  rw [hrf2, Finset.sum_range_succ'] at hbinom
  have h2 : D ^ (0 + 1 + 1) * (-X) ^ (p - (0 + 1 + 1)) * (p.choose (0 + 1 + 1) : ℤ) =
      D * (D * ((p.choose 2 : ℤ) * (-X) ^ (p - 2))) := by
    have h02 : 0 + 1 + 1 = 2 := rfl
    rw [h02]
    ring
  rw [h2] at hbinom
  have htail :
      (∑ j ∈ Finset.range (p - 2),
        D ^ (j + 1 + 1 + 1) * (-X) ^ (p - (j + 1 + 1 + 1)) * (p.choose (j + 1 + 1 + 1) : ℤ)) =
      D * (D ^ 2 * ∑ j ∈ Finset.range (p - 2),
        D ^ j * (-X) ^ (p - (j + 3)) * (p.choose (j + 3) : ℤ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have h3 : j + 1 + 1 + 1 = j + 3 := rfl
    rw [h3, pow_add D j 3]
    ring
  rw [htail] at hbinom
  linear_combination hbinom

private theorem nat_add_pow_peel3 {D X p : ℕ} (hp3 : 3 ≤ p) :
    (D + X) ^ p = X ^ p + D * (p * X ^ (p - 1) + D * (p.choose 2 * X ^ (p - 2)) +
      D ^ 2 * ∑ j ∈ Finset.range (p - 2),
        D ^ j * X ^ (p - (j + 3)) * p.choose (j + 3)) := by
  have hbinom : (D + X) ^ p =
      (∑ k ∈ Finset.range p, D ^ (k + 1) * X ^ (p - (k + 1)) * p.choose (k + 1)) +
        D ^ 0 * X ^ (p - 0) * p.choose 0 := by
    calc
      (D + X) ^ p = ∑ m ∈ Finset.range (p + 1), D ^ m * X ^ (p - m) * p.choose m := add_pow D X p
      _ = _ := Finset.sum_range_succ' (fun m => D ^ m * X ^ (p - m) * p.choose m) p
  have h0 : D ^ 0 * X ^ (p - 0) * p.choose 0 = X ^ p := by simp
  rw [h0] at hbinom
  have hrf1 : Finset.range p = Finset.range ((p - 1) + 1) := by congr 1; omega
  rw [hrf1, Finset.sum_range_succ'] at hbinom
  have h1 : D ^ (0 + 1) * X ^ (p - (0 + 1)) * p.choose (0 + 1) = D * (p * X ^ (p - 1)) := by
    have h01 : 0 + 1 = 1 := rfl
    rw [h01, pow_one, Nat.choose_one_right]
    ring
  rw [h1] at hbinom
  have hrf2 : Finset.range (p - 1) = Finset.range ((p - 2) + 1) := by congr 1; omega
  rw [hrf2, Finset.sum_range_succ'] at hbinom
  have h2 : D ^ (0 + 1 + 1) * X ^ (p - (0 + 1 + 1)) * p.choose (0 + 1 + 1) =
      D * (D * (p.choose 2 * X ^ (p - 2))) := by
    have h02 : 0 + 1 + 1 = 2 := rfl
    rw [h02]
    ring
  rw [h2] at hbinom
  have htail :
      (∑ j ∈ Finset.range (p - 2),
        D ^ (j + 1 + 1 + 1) * X ^ (p - (j + 1 + 1 + 1)) * p.choose (j + 1 + 1 + 1)) =
      D * (D ^ 2 * ∑ j ∈ Finset.range (p - 2),
        D ^ j * X ^ (p - (j + 3)) * p.choose (j + 3)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have h3 : j + 1 + 1 + 1 = j + 3 := rfl
    rw [h3, pow_add D j 3]
    ring
  rw [htail] at hbinom
  rw [hbinom]
  ring

private theorem cofactor_binom_int {p u v : ℕ} (hp5 : 5 ≤ p) (hodd : Odd p)
    (huv_pos : 0 < u + v) :
    ∃ R : ℤ, (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) =
      (p : ℤ) * (v : ℤ) ^ (p - 1) +
      ((u : ℤ) + (v : ℤ)) * ((p.choose 2 : ℤ) * (-(v : ℤ)) ^ (p - 2)) +
      ((u : ℤ) + (v : ℤ)) ^ 2 * R := by
  let D : ℤ := (u : ℤ) + (v : ℤ)
  let R : ℤ := ∑ j ∈ Finset.range (p - 2),
    D ^ j * (-(v : ℤ)) ^ (p - (j + 3)) * (p.choose (j + 3) : ℤ)
  refine ⟨R, ?_⟩
  have hmul_nat : (u + v) * ((u ^ p + v ^ p) / (u + v)) = u ^ p + v ^ p :=
    Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow u v)
  have hmul_int : D * (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) = (u : ℤ) ^ p + (v : ℤ) ^ p := by
    have hcast : ((u + v : ℕ) : ℤ) * (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) =
        ((u ^ p + v ^ p : ℕ) : ℤ) := by exact_mod_cast hmul_nat
    push_cast at hcast
    exact hcast
  have hexp := int_add_pow_cofactor (D := D) (X := (v : ℤ)) (by omega : 3 ≤ p) hodd
  have hDu : D + -(v : ℤ) = (u : ℤ) := by dsimp [D]; ring
  rw [hDu] at hexp
  have hD_ne : D ≠ 0 := by dsimp [D]; omega
  apply mul_left_cancel₀ hD_ne
  rw [hmul_int]
  exact hexp

private theorem cofactor_odd {p u v : ℕ} (hp5 : 5 ≤ p) (hodd : Odd p)
    (hv : 0 < v) (hcop : u.Coprime v) : ((u ^ p + v ^ p) / (u + v)) % 2 = 1 := by
  let Q : ℕ := (u ^ p + v ^ p) / (u + v)
  have hmul : (u + v) * Q = u ^ p + v ^ p :=
    Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow u v)
  by_cases h2s : (u + v) % 2 = 0
  · have hv_odd : v % 2 = 1 := by
      by_contra hv0
      have hv2 : 2 ∣ v := ⟨v / 2, by omega⟩
      have hu2 : 2 ∣ u := ⟨u / 2, by omega⟩
      have hg2 : 2 ∣ u.gcd v := Nat.dvd_gcd hu2 hv2
      rw [hcop.gcd_eq_one] at hg2
      exact absurd (Nat.le_of_dvd (by decide) hg2) (by decide)
    obtain ⟨R, hR⟩ := cofactor_binom_int hp5 hodd (by omega : 0 < u + v)
    change (Q : ℤ) = _ at hR
    have h2S : (2 : ℤ) ∣ (u : ℤ) + (v : ℤ) := ⟨((u + v) / 2 : ℕ), by omega⟩
    obtain ⟨k, hk⟩ := h2S
    have hp_odd : p % 2 = 1 := by obtain ⟨m, hm⟩ := hodd; omega
    have hvp_odd : v ^ (p - 1) % 2 = 1 := by
      rw [Nat.pow_mod, hv_odd, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
    have hpv_odd : (p * v ^ (p - 1)) % 2 = 1 := by
      rw [Nat.mul_mod, hp_odd, hvp_odd]
    have hmod_int : ((Q : ℤ) - ((p * v ^ (p - 1) : ℕ) : ℤ)) % 2 = 0 := by
      have hdiff : (Q : ℤ) - ((p * v ^ (p - 1) : ℕ) : ℤ) =
          2 * (k * ((p.choose 2 : ℤ) * (-(v : ℤ)) ^ (p - 2)) + 2 * k ^ 2 * R) := by
        push_cast
        rw [hR, hk]
        ring
      rw [hdiff]
      omega
    omega
  · have hu_mod : u % 2 = 0 ∨ u % 2 = 1 := by omega
    have hv_mod : v % 2 = 0 ∨ v % 2 = 1 := by omega
    have hsum_odd : (u ^ p + v ^ p) % 2 = 1 := by
      rcases hu_mod with hu2 | hu2 <;> rcases hv_mod with hv2 | hv2
      · omega
      · have hup : u ^ p % 2 = 0 := by rw [Nat.pow_mod, hu2, zero_pow (by omega), Nat.zero_mod]
        have hvp : v ^ p % 2 = 1 := by
          rw [Nat.pow_mod, hv2, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
        rw [Nat.add_mod, hup, hvp]
      · have hup : u ^ p % 2 = 1 := by
          rw [Nat.pow_mod, hu2, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
        have hvp : v ^ p % 2 = 0 := by rw [Nat.pow_mod, hv2, zero_pow (by omega), Nat.zero_mod]
        rw [Nat.add_mod, hup, hvp]
      · omega
    by_contra hQ0
    have hQ2 : Q % 2 = 0 := by omega
    have hmul0 : ((u + v) * Q) % 2 = 0 := by rw [Nat.mul_mod, hQ2]; omega
    rw [hmul] at hmul0
    omega

private theorem cofactor_common_eq_prime {p u v q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hodd : Odd p) (hv : 0 < v) (hcop : u.Coprime v) (hq : q.Prime)
    (hqs : q ∣ u + v) (hqQ : q ∣ (u ^ p + v ^ p) / (u + v)) : q = p := by
  obtain ⟨R, hR⟩ := cofactor_binom_int hp5 hodd (by omega : 0 < u + v)
  have hqS : (q : ℤ) ∣ (u : ℤ) + (v : ℤ) := by exact_mod_cast hqs
  have hqQZ : (q : ℤ) ∣ (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) := by exact_mod_cast hqQ
  have hq_pv_Z : (q : ℤ) ∣ (p : ℤ) * (v : ℤ) ^ (p - 1) := by
    have htail : (q : ℤ) ∣ ((u : ℤ) + (v : ℤ)) * ((p.choose 2 : ℤ) * (-(v : ℤ)) ^ (p - 2)) +
        ((u : ℤ) + (v : ℤ)) ^ 2 * R := by
      refine dvd_add (dvd_mul_of_dvd_left hqS _) ?_
      exact dvd_mul_of_dvd_left (dvd_trans hqS (dvd_pow_self _ (by decide : 2 ≠ 0))) R
    have heq : (p : ℤ) * (v : ℤ) ^ (p - 1) =
        (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) -
        (((u : ℤ) + (v : ℤ)) * ((p.choose 2 : ℤ) * (-(v : ℤ)) ^ (p - 2)) +
          ((u : ℤ) + (v : ℤ)) ^ 2 * R) := by
      linear_combination -hR
    rw [heq]
    exact dvd_sub hqQZ htail
  have hq_pv : q ∣ p * v ^ (p - 1) := by exact_mod_cast hq_pv_Z
  rcases hq.dvd_mul.mp hq_pv with hqp | hqvpow
  · rcases (Nat.dvd_prime hp).mp hqp with h1 | hEq
    · exact absurd h1 hq.ne_one
    · exact hEq
  · exfalso
    have hqv : q ∣ v := hq.dvd_of_dvd_pow hqvpow
    have hqu : q ∣ u := dvd_right_of_add_eq hq hqv hqs (by ring)
    have hqg : q ∣ u.gcd v := Nat.dvd_gcd hqu hqv
    rw [hcop.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)

private theorem cofactor_prime_split {p u v q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hodd : Odd p) (hv : 0 < v) (hcop : u.Coprime v) (hq : q.Prime) (hqp : q ≠ p)
    (hqQ : q ∣ (u ^ p + v ^ p) / (u + v)) : 2 * p ∣ q - 1 := by
  have hQ_odd : ((u ^ p + v ^ p) / (u + v)) % 2 = 1 := cofactor_odd hp5 hodd hv hcop
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hqQ
    omega
  have hq_not_s : ¬ q ∣ u + v := fun hqs => hqp (cofactor_common_eq_prime hp hp5 hodd hv hcop hq hqs hqQ)
  have hq_sum : q ∣ u ^ p + v ^ p := by
    have hmul : (u + v) * ((u ^ p + v ^ p) / (u + v)) = u ^ p + v ^ p :=
      Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow u v)
    rw [← hmul]
    exact dvd_mul_of_dvd_right hqQ (u + v)
  have : Fact q.Prime := ⟨hq⟩
  have hsum0 : (u : ZMod q) ^ p + (v : ZMod q) ^ p = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (u ^ p + v ^ p) q).mpr hq_sum
    push_cast at h
    exact h
  have hv_ne : (v : ZMod q) ≠ 0 := by
    intro hv0
    rw [hv0, zero_pow hp.ne_zero, add_zero] at hsum0
    have hu0 : (u : ZMod q) = 0 := by
      by_contra hn
      exact pow_ne_zero p hn hsum0
    have hqu : q ∣ u := (ZMod.natCast_eq_zero_iff u q).mp hu0
    have hqv : q ∣ v := (ZMod.natCast_eq_zero_iff v q).mp hv0
    have hqg : q ∣ u.gcd v := Nat.dvd_gcd hqu hqv
    rw [hcop.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  have hne : (u : ZMod q) ≠ -(v : ZMod q) := by
    intro heq
    have hs0 : ((u + v : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination heq
    exact hq_not_s ((ZMod.natCast_eq_zero_iff (u + v) q).mp hs0)
  have hpow_eq : (u : ZMod q) ^ p = (-(v : ZMod q)) ^ p := by
    rw [Odd.neg_pow hodd]
    linear_combination hsum0
  have hp_dvd : p ∣ q - 1 :=
    (equal_or_split hp (neg_ne_zero.mpr hv_ne) hpow_eq).resolve_left hne
  have h2_dvd : 2 ∣ q - 1 := by
    obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq_ne2
    exact ⟨k, by omega⟩
  have h2p_cop : (2 : ℕ).Coprime p := by
    obtain ⟨m, hm⟩ := hodd
    have h2n : ¬ 2 ∣ p := by intro h2p; obtain ⟨t, ht⟩ := h2p; omega
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr h2n
  exact h2p_cop.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd

private theorem mod_two_mul_prime_eq_one {p : ℕ} (hp5 : 5 ≤ p) :
    ∀ b : ℕ, 0 < b → (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) → b % (2 * p) = 1 := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb hprimes
    by_cases hb1 : b = 1
    · rw [hb1]
      exact Nat.mod_eq_of_lt (by omega)
    · have hq : b.minFac.Prime := Nat.minFac_prime (by omega)
      have hqb : b.minFac ∣ b := Nat.minFac_dvd b
      obtain ⟨b', hb'⟩ := hqb
      have hb'_pos : 0 < b' := by
        by_contra h0
        have hz : b' = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
        rw [hz, mul_zero] at hb'
        omega
      have hq2 : 2 ≤ b.minFac := hq.two_le
      have hb'_lt : b' < b := by
        have hle : 2 * b' ≤ b.minFac * b' := Nat.mul_le_mul_right b' hq2
        omega
      have hb'_mod : b' % (2 * p) = 1 := by
        apply ih b' hb'_lt hb'_pos
        intro q hqp hqb'
        exact hprimes q hqp (dvd_trans hqb' ⟨b.minFac, by rw [mul_comm]; exact hb'⟩)
      have hq_div : 2 * p ∣ b.minFac - 1 := hprimes b.minFac hq (Nat.minFac_dvd b)
      obtain ⟨k, hk⟩ := hq_div
      have hq_eq : b.minFac = 1 + 2 * p * k := by omega
      have hq_mod : b.minFac % (2 * p) = 1 := by
        rw [hq_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      calc b % (2 * p) = (b.minFac * b') % (2 * p) := congrArg (· % (2 * p)) hb'
        _ = (b.minFac % (2 * p) * (b' % (2 * p))) % (2 * p) := Nat.mul_mod b.minFac b' (2 * p)
        _ = (1 * 1) % (2 * p) := by rw [hq_mod, hb'_mod]
        _ = 1 % (2 * p) := by norm_num
        _ = 1 := Nat.mod_eq_of_lt (by omega)

private theorem ge_two_mul_prime_succ {p b : ℕ} (hb2 : 2 ≤ b)
    (hb_mod : b % (2 * p) = 1) : 2 * p + 1 ≤ b := by
  have hdiv := Nat.div_add_mod b (2 * p)
  by_cases h0 : b / (2 * p) = 0
  · rw [h0, mul_zero, zero_add, hb_mod] at hdiv
    omega
  · have hge : 2 * p * 1 ≤ 2 * p * (b / (2 * p)) :=
      Nat.mul_le_mul_left (2 * p) (Nat.pos_of_ne_zero h0)
    omega

private theorem cofactor_gt_prime_ordered {p u v : ℕ} (hp5 : 5 ≤ p) (hodd : Odd p)
    (hv : 0 < v) (hvu : v < u) : p < (u ^ p + v ^ p) / (u + v) := by
  have hmul : (u + v) * ((u ^ p + v ^ p) / (u + v)) = u ^ p + v ^ p :=
    Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow u v)
  have hu2 : 2 ≤ u := by omega
  have h2p : 2 * p ≤ 2 ^ (p - 1) := two_mul_le_two_pow_pred p hp5
  have hpow : 2 ^ (p - 1) ≤ u ^ (p - 1) := Nat.pow_le_pow_left hu2 (p - 1)
  have hlt1 : (u + v) * p < (2 * u) * p := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hle2 : u * (2 * p) ≤ u * u ^ (p - 1) := Nat.mul_le_mul_left u (le_trans h2p hpow)
  have hup : u * u ^ (p - 1) = u ^ p := by
    rw [← pow_succ', show p - 1 + 1 = p by omega]
  have hvp_pos : 0 < v ^ p := pow_pos hv p
  have hprod_lt : (u + v) * p < (u + v) * ((u ^ p + v ^ p) / (u + v)) := by
    calc
      (u + v) * p < (2 * u) * p := hlt1
      _ = u * (2 * p) := by ring
      _ ≤ u * u ^ (p - 1) := hle2
      _ = u ^ p := hup
      _ < u ^ p + v ^ p := by omega
      _ = (u + v) * ((u ^ p + v ^ p) / (u + v)) := hmul.symm
  exact Nat.lt_of_mul_lt_mul_left hprod_lt

private theorem cofactor_gt_prime {p u v : ℕ} (hp5 : 5 ≤ p) (hodd : Odd p)
    (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) : p < (u ^ p + v ^ p) / (u + v) := by
  rcases lt_or_gt_of_ne hne with huv | hvu
  · rw [add_comm (u ^ p) (v ^ p), add_comm u v]
    exact cofactor_gt_prime_ordered hp5 hodd hu huv
  · exact cofactor_gt_prime_ordered hp5 hodd hv hvu

private theorem diff_cofactor_odd {p v d : ℕ} (hp5 : 5 ≤ p) (hodd : Odd p)
    (hcop : v.Coprime d) :
    (p * v ^ (p - 1) + d * (p.choose 2 * v ^ (p - 2)) +
      d ^ 2 * ∑ j ∈ Finset.range (p - 2),
        d ^ j * v ^ (p - (j + 3)) * p.choose (j + 3)) % 2 = 1 := by
  let R := ∑ j ∈ Finset.range (p - 2), d ^ j * v ^ (p - (j + 3)) * p.choose (j + 3)
  let Q := p * v ^ (p - 1) + d * (p.choose 2 * v ^ (p - 2)) + d ^ 2 * R
  change Q % 2 = 1
  by_cases hd2 : d % 2 = 0
  · obtain ⟨d', hd'⟩ : ∃ d', d = 2 * d' := ⟨d / 2, by omega⟩
    have hv_odd : v % 2 = 1 := by
      by_contra hv0
      have hg2 : 2 ∣ v.gcd d := Nat.dvd_gcd ⟨v / 2, by omega⟩ ⟨d', hd'⟩
      rw [hcop.gcd_eq_one] at hg2
      exact absurd (Nat.le_of_dvd (by decide) hg2) (by decide)
    have hp_odd : p % 2 = 1 := by obtain ⟨m, hm⟩ := hodd; omega
    have hvp_odd : v ^ (p - 1) % 2 = 1 := by
      rw [Nat.pow_mod, hv_odd, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
    have hpv_odd : (p * v ^ (p - 1)) % 2 = 1 := by rw [Nat.mul_mod, hp_odd, hvp_odd]
    have hQeq : Q = p * v ^ (p - 1) + 2 * (d' * (p.choose 2 * v ^ (p - 2)) + 2 * d' ^ 2 * R) := by
      dsimp only [Q]
      rw [hd']
      ring
    omega
  · have hd1 : d % 2 = 1 := by omega
    have hpeel : (d + v) ^ p = v ^ p + d * Q := nat_add_pow_peel3 (by omega : 3 ≤ p)
    have hv2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
    rcases hv2 with hv0 | hv1
    · have hvp : v ^ p % 2 = 0 := by rw [Nat.pow_mod, hv0, zero_pow (by omega), Nat.zero_mod]
      have hdv1 : (d + v) % 2 = 1 := by omega
      have hdvp : (d + v) ^ p % 2 = 1 := by
        rw [Nat.pow_mod, hdv1, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
      have hdQ : (d * Q) % 2 = 1 := by omega
      rw [Nat.mul_mod, hd1] at hdQ
      omega
    · have hvp : v ^ p % 2 = 1 := by
        rw [Nat.pow_mod, hv1, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
      have hdv0 : (d + v) % 2 = 0 := by omega
      have hdvp : (d + v) ^ p % 2 = 0 := by
        rw [Nat.pow_mod, hdv0, zero_pow (by omega), Nat.zero_mod]
      have hdQ : (d * Q) % 2 = 1 := by omega
      rw [Nat.mul_mod, hd1] at hdQ
      omega

private theorem sieve_0_50 :
    ∀ n : Fin 50,
      n.val ≤ 4 ∨
      (n.val ≠ 2 ∧ 2 ∣ n.val) ∨ (n.val ≠ 3 ∧ 3 ∣ n.val) ∨
      (n.val ≠ 5 ∧ 5 ∣ n.val) ∨ (n.val ≠ 7 ∧ 7 ∣ n.val) ∨
      (n.val ≠ 11 ∧ 11 ∣ n.val) ∨ (n.val ≠ 13 ∧ 13 ∣ n.val) ∨
      n.val ∈ ([5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by decide

private theorem sieve_50_100 :
    ∀ n : Fin 50,
      2 ∣ (n.val + 50) ∨ 3 ∣ (n.val + 50) ∨ 5 ∣ (n.val + 50) ∨
      7 ∣ (n.val + 50) ∨ 11 ∣ (n.val + 50) ∨ 13 ∣ (n.val + 50) ∨
      (n.val + 50) ∈ ([53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ) := by decide

private theorem sieve_100_150 :
    ∀ n : Fin 50,
      2 ∣ (n.val + 100) ∨ 3 ∣ (n.val + 100) ∨ 5 ∣ (n.val + 100) ∨
      7 ∣ (n.val + 100) ∨ 11 ∣ (n.val + 100) ∨ 13 ∣ (n.val + 100) ∨
      (n.val + 100) ∈ ([101, 103, 107, 109, 113, 127, 131, 137, 139, 149] : List ℕ) := by decide

private theorem sieve_150_197 :
    ∀ n : Fin 47,
      2 ∣ (n.val + 150) ∨ 3 ∣ (n.val + 150) ∨ 5 ∣ (n.val + 150) ∨
      7 ∣ (n.val + 150) ∨ 11 ∣ (n.val + 150) ∨ 13 ∣ (n.val + 150) ∨
      (n.val + 150) ∈ ([151, 157, 163, 167, 173, 179, 181, 191, 193] : List ℕ) := by decide

private theorem not_dvd_prime_of_ne {p d : ℕ} (hp : p.Prime) (hd2 : 2 ≤ d) (hneq : p ≠ d)
    (hdvd : d ∣ p) : False := by
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | hEq
  · omega
  · exact hneq hEq.symm

private theorem sg_aux_of_prime_lt_197 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp197 : p < 197) :
    (2 * p + 1).Prime ∨ (4 * p + 1).Prime ∨ (8 * p + 1).Prime ∨
    (10 * p + 1).Prime ∨ (14 * p + 1).Prime ∨ (16 * p + 1).Prime := by
  by_cases h50 : p < 50
  · have h := sieve_0_50 ⟨p, h50⟩
    dsimp only at h
    rcases h with hle | ⟨hne, hd⟩ | ⟨hne, hd⟩ | ⟨hne, hd⟩ | ⟨hne, hd⟩ |
        ⟨hne, hd⟩ | ⟨hne, hd⟩ | hmem
    · omega
    · exact (not_dvd_prime_of_ne hp (by decide) hne hd).elim
    · exact (not_dvd_prime_of_ne hp (by decide) hne hd).elim
    · exact (not_dvd_prime_of_ne hp (by decide) hne hd).elim
    · exact (not_dvd_prime_of_ne hp (by decide) hne hd).elim
    · exact (not_dvd_prime_of_ne hp (by decide) hne hd).elim
    · exact (not_dvd_prime_of_ne hp (by decide) hne hd).elim
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (by norm_num)
      · exact Or.inr (Or.inl (by norm_num))
      · exact Or.inl (by norm_num)
      · exact Or.inr (Or.inl (by norm_num))
      · exact Or.inr (Or.inr (Or.inl (by norm_num)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
      · exact Or.inr (Or.inl (by norm_num))
      · exact Or.inl (by norm_num)
      · exact Or.inr (Or.inl (by norm_num))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by norm_num)))))
  · by_cases h100 : p < 100
    · have hsub : p - 50 < 50 := by omega
      have hadd : (p - 50) + 50 = p := by omega
      have h := sieve_50_100 ⟨p - 50, hsub⟩
      dsimp only at h
      rw [hadd] at h
      rcases h with hd | hd | hd | hd | hd | hd | hmem
      · exact (not_dvd_prime_of_ne hp (by decide) (by omega) hd).elim
      · exact (not_dvd_prime_of_ne hp (by decide) (by omega) hd).elim
      · exact (not_dvd_prime_of_ne hp (by decide) (by omega) hd).elim
      · exact (not_dvd_prime_of_ne hp (by decide) (by omega) hd).elim
      · exact (not_dvd_prime_of_ne hp (by decide) (by omega) hd).elim
      · exact (not_dvd_prime_of_ne hp (by decide) (by omega) hd).elim
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (by norm_num)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by norm_num)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by norm_num)))))
        · exact Or.inr (Or.inl (by norm_num))
        · exact Or.inr (Or.inr (Or.inl (by norm_num)))
        · exact Or.inr (Or.inl (by norm_num))
        · exact Or.inr (Or.inl (by norm_num))
        · exact Or.inl (by norm_num)
        · exact Or.inl (by norm_num)
        · exact Or.inr (Or.inl (by norm_num))
    · by_cases h150 : p < 150
      · have hsub : p - 100 < 50 := by omega
        have hadd : (p - 100) + 100 = p := by omega
        have h := sieve_100_150 ⟨p - 100, hsub⟩
        dsimp only at h
        rw [hadd] at h
        rcases h with hd | hd | hd | hd | hd | hd | hmem
        · exact (not_dvd_prime_of_ne hp (by decide) (by omega) hd).elim
        · exact (not_dvd_prime_of_ne hp (by decide) (by omega) hd).elim
        · exact (not_dvd_prime_of_ne hp (by decide) (by omega) hd).elim
        · exact (not_dvd_prime_of_ne hp (by decide) (by omega) hd).elim
        · exact (not_dvd_prime_of_ne hp (by decide) (by omega) hd).elim
        · exact (not_dvd_prime_of_ne hp (by decide) (by omega) hd).elim
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inl (by norm_num)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
          · exact Or.inr (Or.inr (Or.inl (by norm_num)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
          · exact Or.inl (by norm_num)
          · exact Or.inr (Or.inl (by norm_num))
          · exact Or.inl (by norm_num)
          · exact Or.inr (Or.inr (Or.inl (by norm_num)))
          · exact Or.inr (Or.inl (by norm_num))
          · exact Or.inr (Or.inr (Or.inl (by norm_num)))
      · have hsub : p - 150 < 47 := by omega
        have hadd : (p - 150) + 150 = p := by omega
        have h := sieve_150_197 ⟨p - 150, hsub⟩
        dsimp only at h
        rw [hadd] at h
        rcases h with hd | hd | hd | hd | hd | hd | hmem
        · exact (not_dvd_prime_of_ne hp (by decide) (by omega) hd).elim
        · exact (not_dvd_prime_of_ne hp (by decide) (by omega) hd).elim
        · exact (not_dvd_prime_of_ne hp (by decide) (by omega) hd).elim
        · exact (not_dvd_prime_of_ne hp (by decide) (by omega) hd).elim
        · exact (not_dvd_prime_of_ne hp (by decide) (by omega) hd).elim
        · exact (not_dvd_prime_of_ne hp (by decide) (by omega) hd).elim
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
          · exact Or.inr (Or.inl (by norm_num))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by norm_num)))))
          · exact Or.inl (by norm_num)
          · exact Or.inl (by norm_num)
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
          · exact Or.inl (by norm_num)
          · exact Or.inr (Or.inl (by norm_num))

private theorem abel_sum_unram {p a b c : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (hcop : a.Coprime b)
    (hnp : ¬ p ∣ c) (heq : a ^ p + b ^ p = c ^ p) :
    ∃ s t : ℕ, 2 ≤ s ∧ 2 * p + 1 ≤ t ∧ Odd t ∧ t % (2 * p) = 1 ∧ s.Coprime t ∧
      (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) ∧
      t < s ^ (p - 1) ∧ (s ^ (p - 1)) ^ p ≤ 2 ^ (p - 1) * t ^ p ∧
      a + b = s ^ p ∧ c = s * t := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  let S : ℕ := a + b
  let Q : ℕ := (a ^ p + b ^ p) / (a + b)
  have hprod : S * Q = c ^ p := by
    have hmul : S * Q = a ^ p + b ^ p := Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow a b)
    rw [hmul, heq]
  have hnpS : ¬ p ∣ S := fun hpS => hnp (hp.dvd_of_dvd_pow (by rw [← hprod]; exact dvd_mul_of_dvd_left hpS Q))
  have hQ_gt_p : p < Q := cofactor_gt_prime hp5 hodd ha hb hne
  have hSQ_cop : S.Coprime Q := by
    by_contra hnot
    obtain ⟨q, hq, hqS, hqQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hqp : q = p := cofactor_common_eq_prime hp hp5 hodd hb hcop hq hqS hqQ
    exact hnpS (hqp ▸ hqS)
  obtain ⟨s, t, hs, ht, hc_eq, hst_cop⟩ := coprime_mul_eq_pow hp.ne_zero hSQ_cop hprod
  have hs2 : 2 ≤ s := by
    by_contra hlt
    have hs01 : s = 0 ∨ s = 1 := by omega
    rcases hs01 with rfl | rfl
    · rw [zero_pow hp.ne_zero] at hs; dsimp [S] at hs; omega
    · rw [one_pow] at hs; dsimp [S] at hs; omega
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have ht01 : t = 0 ∨ t = 1 := by omega
    rcases ht01 with rfl | rfl
    · rw [zero_pow hp.ne_zero] at ht; omega
    · rw [one_pow] at ht; omega
  have hnot_pt : ¬ p ∣ t := fun h => hnp (hc_eq ▸ dvd_mul_of_dvd_right h s)
  have ht_primes : ∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1 := by
    intro q hq hqt
    have hqp : q ≠ p := fun h => hnot_pt (h ▸ hqt)
    have hqQ : q ∣ Q := by rw [ht]; exact dvd_trans hqt (dvd_pow_self t hp.ne_zero)
    exact cofactor_prime_split hp hp5 hodd hb hcop hq hqp hqQ
  have ht_mod : t % (2 * p) = 1 := mod_two_mul_prime_eq_one hp5 t (by omega) ht_primes
  have ht_ge : 2 * p + 1 ≤ t := ge_two_mul_prime_succ ht2 ht_mod
  have ht_odd : Odd t := by
    refine ⟨p * (t / (2 * p)), ?_⟩
    have hdiv := Nat.div_add_mod t (2 * p)
    rw [ht_mod] at hdiv
    calc t = 2 * p * (t / (2 * p)) + 1 := hdiv.symm
      _ = 2 * (p * (t / (2 * p))) + 1 := by ring
  have ht_lt : t < s ^ (p - 1) := by
    have hlt_p : t ^ p < (s ^ (p - 1)) ^ p := by
      have hmul_lt : S * Q < S * S ^ (p - 1) := by
        calc S * Q = a ^ p + b ^ p := Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow a b)
          _ < S ^ p := pow_add_pow_lt_add_pow ha hb p (by omega)
          _ = S * S ^ (p - 1) := by rw [← pow_succ', show p - 1 + 1 = p by omega]
      have hQ_lt : Q < S ^ (p - 1) := Nat.lt_of_mul_lt_mul_left hmul_lt
      rw [ht, hs] at hQ_lt
      calc t ^ p < (s ^ p) ^ (p - 1) := hQ_lt
        _ = (s ^ (p - 1)) ^ p := by rw [← pow_mul, ← pow_mul, mul_comm]
    exact (Nat.pow_lt_pow_iff_left hp.ne_zero).mp hlt_p
  have hcheb : (s ^ (p - 1)) ^ p ≤ 2 ^ (p - 1) * t ^ p := by
    have hmul_le : S * S ^ (p - 1) ≤ S * (2 ^ (p - 1) * Q) := by
      calc S * S ^ (p - 1) = S ^ p := by rw [← pow_succ', show p - 1 + 1 = p by omega]
        _ ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := chebyshev_pow a b p (by omega)
        _ = 2 ^ (p - 1) * (S * Q) := by
            rw [Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow a b)]
        _ = S * (2 ^ (p - 1) * Q) := by ring
    have hle : S ^ (p - 1) ≤ 2 ^ (p - 1) * Q := Nat.le_of_mul_le_mul_left hmul_le (by dsimp [S]; omega)
    rw [hs, ht] at hle
    calc (s ^ (p - 1)) ^ p = (s ^ p) ^ (p - 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ 2 ^ (p - 1) * t ^ p := hle
  exact ⟨s, t, hs2, ht_ge, ht_odd, ht_mod, hst_cop, ht_primes, ht_lt, hcheb, hs, hc_eq⟩

private theorem abel_diff_unram {p a b c : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha : 0 < a) (hb : 0 < b) (hcop_ac : a.Coprime c) (hnp_b : ¬ p ∣ b)
    (heq : a ^ p + b ^ p = c ^ p) :
    a < c ∧ ∃ u x : ℕ, 0 < u ∧ 2 * p + 1 ≤ x ∧ Odd x ∧ x % (2 * p) = 1 ∧ u.Coprime x ∧
      (∀ q : ℕ, q.Prime → q ∣ x → 2 * p ∣ q - 1) ∧ c - a = u ^ p ∧ b = u * x := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hac : a < c := by
    have hbp : 0 < b ^ p := pow_pos hb p
    have hlt : a ^ p < c ^ p := by omega
    exact (Nat.pow_lt_pow_iff_left hp.ne_zero).mp hlt
  refine ⟨hac, ?_⟩
  set d := c - a
  have hdpos : 0 < d := by omega
  have hc_eq : c = d + a := by omega
  have had : a.Coprime d := by
    refine Nat.coprime_of_dvd ?_
    intro q hq hqa hqd
    have hqc : q ∣ c := by rw [hc_eq]; exact dvd_add hqd hqa
    exact hq.ne_one (Nat.eq_one_of_dvd_one (hcop_ac.gcd_eq_one ▸ Nat.dvd_gcd hqa hqc))
  let R := ∑ j ∈ Finset.range (p - 2), d ^ j * a ^ (p - (j + 3)) * p.choose (j + 3)
  let Q := p * a ^ (p - 1) + d * (p.choose 2 * a ^ (p - 2)) + d ^ 2 * R
  have hpeel : (d + a) ^ p = a ^ p + d * Q := nat_add_pow_peel3 (by omega : 3 ≤ p)
  have hfac : d * Q = b ^ p := by
    rw [hc_eq, hpeel] at heq
    omega
  have hnpd : ¬ p ∣ d := fun hpd => hnp_b (hp.dvd_of_dvd_pow (by rw [← hfac]; exact dvd_mul_of_dvd_left hpd Q))
  have hQ_odd : Q % 2 = 1 := diff_cofactor_odd hp5 hodd had
  have hQ_gt_p : p < Q := by
    have h1' : 1 ≤ a ^ (p - 1) := pow_pos ha (p - 1)
    have h2' : 1 ≤ a ^ (p - 2) := pow_pos ha (p - 2)
    have h3' : 1 ≤ p.choose 2 := Nat.choose_pos (by omega : 2 ≤ p)
    have h4' : 1 ≤ d * (p.choose 2 * a ^ (p - 2)) := Nat.mul_pos hdpos (Nat.mul_pos h3' h2')
    have h5' : p * 1 ≤ p * a ^ (p - 1) := Nat.mul_le_mul_left p h1'
    dsimp only [Q]
    omega
  have hcommon : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ Q → q = p := by
    intro q hq hqd hqQ
    have hq_tail : q ∣ d * (p.choose 2 * a ^ (p - 2)) + d ^ 2 * R :=
      dvd_add (dvd_mul_of_dvd_left hqd _)
        (dvd_mul_of_dvd_left (dvd_trans hqd (dvd_pow_self d (by decide : 2 ≠ 0))) R)
    have hq_pa : q ∣ p * a ^ (p - 1) := by
      have hsplit : Q = p * a ^ (p - 1) + (d * (p.choose 2 * a ^ (p - 2)) + d ^ 2 * R) := by
        dsimp only [Q]; ring
      rw [hsplit] at hqQ
      exact (Nat.dvd_add_left hq_tail).mp hqQ
    rcases hq.dvd_mul.mp hq_pa with hqp | hqapow
    · rcases (Nat.dvd_prime hp).mp hqp with h1' | hEq
      · exact absurd h1' hq.ne_one
      · exact hEq
    · exfalso
      have hqa : q ∣ a := hq.dvd_of_dvd_pow hqapow
      exact hq.ne_one (Nat.eq_one_of_dvd_one (had.gcd_eq_one ▸ Nat.dvd_gcd hqa hqd))
  have hcop_dQ : d.Coprime Q := by
    refine Nat.coprime_of_dvd ?_
    intro q hq hqd hqQ
    have hqp := hcommon q hq hqd hqQ
    subst hqp
    exact hnpd hqd
  obtain ⟨u, x, hu, hx, hb_eq, hux⟩ := coprime_mul_eq_pow hp.ne_zero hcop_dQ hfac
  have hupos : 0 < u := by
    by_contra h0
    have hu0 : u = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
    rw [hu0, zero_pow hp.ne_zero] at hu
    omega
  have hx2 : 2 ≤ x := by
    by_contra hlt
    have hx01 : x = 0 ∨ x = 1 := by omega
    rcases hx01 with rfl | rfl
    · rw [zero_pow hp.ne_zero] at hx; omega
    · rw [one_pow] at hx; omega
  have hnot_px : ¬ p ∣ x := fun h => hnp_b (hb_eq ▸ dvd_mul_of_dvd_right h u)
  have hx_primes : ∀ q : ℕ, q.Prime → q ∣ x → 2 * p ∣ q - 1 := by
    intro q hq hqx
    have hqp : q ≠ p := by rintro rfl; exact hnot_px hqx
    have hqQ : q ∣ Q := by rw [hx]; exact dvd_pow hqx hp.ne_zero
    have hq2 : q ≠ 2 := by rintro rfl; obtain ⟨m, hm⟩ := hqQ; omega
    have hq_not_d : ¬ q ∣ d := fun hqd => hqp (hcommon q hq hqd hqQ)
    have : Fact q.Prime := ⟨hq⟩
    have hQ0 : (Q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff Q q).mpr hqQ
    have hpow_eq : ((d : ZMod q) + (a : ZMod q)) ^ p = (a : ZMod q) ^ p := by
      have hZ := congrArg (fun n : ℕ => (n : ZMod q)) hpeel
      push_cast at hZ
      rw [hQ0, mul_zero, add_zero] at hZ
      exact hZ
    have ha_ne : (a : ZMod q) ≠ 0 := by
      intro ha0
      rw [ha0, add_zero, zero_pow hp.ne_zero] at hpow_eq
      have hd0 : (d : ZMod q) = 0 := by
        by_contra hn
        exact pow_ne_zero p hn hpow_eq
      exact hq_not_d ((ZMod.natCast_eq_zero_iff d q).mp hd0)
    have hne : (d : ZMod q) + (a : ZMod q) ≠ (a : ZMod q) := by
      intro h
      have hd0 : (d : ZMod q) = 0 := by linear_combination h
      exact hq_not_d ((ZMod.natCast_eq_zero_iff d q).mp hd0)
    have hp_dvd : p ∣ q - 1 := (equal_or_split hp ha_ne hpow_eq).resolve_left hne
    have h2_dvd : 2 ∣ q - 1 := by
      obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq2
      exact ⟨k, by omega⟩
    have h2p_cop : (2 : ℕ).Coprime p := by
      obtain ⟨m, hm⟩ := hodd
      have h2n : ¬ 2 ∣ p := by intro h2p; obtain ⟨t, ht⟩ := h2p; omega
      exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr h2n
    exact h2p_cop.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  have hx_mod : x % (2 * p) = 1 := mod_two_mul_prime_eq_one hp5 x (by omega) hx_primes
  have hx_ge : 2 * p + 1 ≤ x := ge_two_mul_prime_succ hx2 hx_mod
  have hx_odd : Odd x := by
    refine ⟨p * (x / (2 * p)), ?_⟩
    have hdiv := Nat.div_add_mod x (2 * p)
    rw [hx_mod] at hdiv
    calc x = 2 * p * (x / (2 * p)) + 1 := hdiv.symm
      _ = 2 * (p * (x / (2 * p))) + 1 := by ring
  exact ⟨u, x, hupos, hx_ge, hx_odd, hx_mod, hux, hx_primes, hu, hb_eq⟩

private theorem coprime_third {a b c p : ℕ} (hp : p ≠ 0) (hab : a.Coprime b)
    (heq : a ^ p + b ^ p = c ^ p) : a.Coprime c ∧ b.Coprime c := by
  constructor
  · refine Nat.coprime_of_dvd ?_
    intro q hq hqa hqc
    have hqb : q ∣ b := hq.dvd_of_dvd_pow
      ((Nat.dvd_add_right (dvd_pow hqa hp)).mp (by rw [heq]; exact dvd_pow hqc hp))
    exact hq.ne_one (Nat.eq_one_of_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hqa hqb))
  · refine Nat.coprime_of_dvd ?_
    intro q hq hqb hqc
    have hqa : q ∣ a := hq.dvd_of_dvd_pow
      ((Nat.dvd_add_left (dvd_pow hqb hp)).mp (by rw [heq]; exact dvd_pow hqc hp))
    exact hq.ne_one (Nat.eq_one_of_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hqa hqb))

private theorem even_pow_iff {x p : ℕ} (hp : p ≠ 0) : x ^ p % 2 = 0 ↔ x % 2 = 0 := by
  constructor
  · intro h
    by_contra hx1
    have hx_odd : x % 2 = 1 := by omega
    have h1 : x ^ p % 2 = 1 := by
      rw [Nat.pow_mod, hx_odd, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
    omega
  · intro hx0
    rw [Nat.pow_mod, hx0, zero_pow hp, Nat.zero_mod]

private theorem solve_even_a_case (h2 : H2) {p a b c : ℕ}
    (hp : p.Prime) (hp197 : 197 ≤ p)
    (hg2 : ¬ (2 * p + 1).Prime) (hg4 : ¬ (4 * p + 1).Prime) (hg8 : ¬ (8 * p + 1).Prime)
    (hg10 : ¬ (10 * p + 1).Prime) (hg14 : ¬ (14 * p + 1).Prime) (hg16 : ¬ (16 * p + 1).Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (hnp : ¬ p ∣ a * b * c) (ha0 : a % 2 = 0) (hb1 : b % 2 = 1) (hc1 : c % 2 = 1)
    (heq : a ^ p + b ^ p = c ^ p) : False := by
  have hp5 : 5 ≤ p := by omega
  have hne : a ≠ b := by omega
  have hnp_a : ¬ p ∣ a := fun h => hnp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h b) c)
  have hnp_b : ¬ p ∣ b := fun h => hnp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h a) c)
  have hnp_c : ¬ p ∣ c := fun h => hnp (dvd_mul_of_dvd_right h (a * b))
  obtain ⟨s, t, hs2, ht_ge, ht_odd, ht_mod, hst, ht_pr, ht_lt, hcheb, hs_eq, hc_eq⟩ :=
    abel_sum_unram hp hp5 ha hb hne hab hnp_c heq
  obtain ⟨ha_lt_c, u, x, hupos, hx_ge, hx_odd, hx_mod, hux, hx_pr, hu_eq, hb_eq⟩ :=
    abel_diff_unram hp hp5 ha hb hac hnp_b heq
  obtain ⟨hb_lt_c, v, y, hvpos, hy_ge, hy_odd, hy_mod, hvy, hy_pr, hv_eq, ha_eq⟩ :=
    abel_diff_unram hp hp5 hb ha hbc hnp_a (by rw [add_comm]; exact heq)
  have hs_odd : Odd s := by
    have hsp : s ^ p % 2 = 1 := by rw [← hs_eq]; omega
    have hs1 : s % 2 = 1 := by
      by_contra h
      have := (even_pow_iff hp.ne_zero).mpr (show s % 2 = 0 by omega)
      omega
    exact ⟨s / 2, by omega⟩
  have hu_odd : Odd u := by
    have hup : u ^ p % 2 = 1 := by rw [← hu_eq]; omega
    have hu1 : u % 2 = 1 := by
      by_contra h
      have := (even_pow_iff hp.ne_zero).mpr (show u % 2 = 0 by omega)
      omega
    exact ⟨u / 2, by omega⟩
  have hv0 : v % 2 = 0 := (even_pow_iff hp.ne_zero).mp (by rw [← hv_eq]; omega)
  have hv2 : 2 ≤ v := by omega
  have hv_even : Even v := ⟨v / 2, by omega⟩
  have h2p_cb : 2 ^ p ∣ c - b := by
    obtain ⟨m, hm⟩ : ∃ m, v = 2 * m := ⟨v / 2, by omega⟩
    rw [hv_eq, hm, mul_pow]
    exact dvd_mul_right (2 ^ p) (m ^ p)
  exact h2 p a b c s t u x v y hp hp197 hg2 hg4 hg8 hg10 hg14 hg16 ha hb ha_lt_c hb_lt_c
    hab hac hbc hnp ⟨a / 2, by omega⟩ ⟨b / 2, by omega⟩ ⟨c / 2, by omega⟩
    hs2 ht_ge ht_odd ht_mod hst ht_pr hupos hx_ge hx_odd hx_mod hux hx_pr
    hv2 hy_ge hy_odd hy_mod hvy hy_pr hs_odd hu_odd hv_even h2p_cb ht_lt hcheb
    hs_eq hc_eq hu_eq hb_eq hv_eq ha_eq heq

end Helpers

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 p a b c hp hp5 hg2 hg4 hg8 hg10 hg14 hg16 ha hb _hc hab hnp heq
  have hp197 : 197 ≤ p := by
    by_contra hlt
    have haux := sg_aux_of_prime_lt_197 hp hp5 (by omega)
    rcases haux with h | h | h | h | h | h
    · exact hg2 h
    · exact hg4 h
    · exact hg8 h
    · exact hg10 h
    · exact hg14 h
    · exact hg16 h
  obtain ⟨hac, hbc⟩ := coprime_third hp.ne_zero hab heq
  have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha2 with ha0 | ha1 <;> rcases hb2 with hb0 | hb1
  · have hg := Nat.dvd_gcd (show 2 ∣ a by omega) (show 2 ∣ b by omega)
    rw [hab.gcd_eq_one] at hg
    exact absurd (Nat.le_of_dvd (by decide) hg) (by decide)
  · have hc1 : c % 2 = 1 := by
      have hap : a ^ p % 2 = 0 := (even_pow_iff hp.ne_zero).mpr ha0
      have hbp : b ^ p % 2 = 1 := by
        rw [Nat.pow_mod, hb1, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
      by_contra h
      have hcp : c ^ p % 2 = 0 := (even_pow_iff hp.ne_zero).mpr (by omega)
      omega
    exact solve_even_a_case h2 hp hp197 hg2 hg4 hg8 hg10 hg14 hg16 ha hb hab hac hbc hnp
      ha0 hb1 hc1 heq
  · have hc1 : c % 2 = 1 := by
      have hap : a ^ p % 2 = 1 := by
        rw [Nat.pow_mod, ha1, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
      have hbp : b ^ p % 2 = 0 := (even_pow_iff hp.ne_zero).mpr hb0
      by_contra h
      have hcp : c ^ p % 2 = 0 := (even_pow_iff hp.ne_zero).mpr (by omega)
      omega
    have hnp' : ¬ p ∣ b * a * c := by
      intro h
      exact hnp (by rwa [mul_comm b a] at h)
    exact solve_even_a_case h2 hp hp197 hg2 hg4 hg8 hg10 hg14 hg16 hb ha hab.symm hbc hac hnp'
      hb0 ha1 hc1 (by rw [add_comm]; exact heq)
  · have hc0 : c % 2 = 0 := by
      have hap : a ^ p % 2 = 1 := by
        rw [Nat.pow_mod, ha1, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
      have hbp : b ^ p % 2 = 1 := by
        rw [Nat.pow_mod, hb1, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
      exact (even_pow_iff hp.ne_zero).mp (by omega)
    have hne : a ≠ b := by
      rintro rfl
      have ha1' : a = 1 := by
        have hg := hab.gcd_eq_one
        rw [Nat.gcd_self] at hg
        exact hg
      rw [ha1', one_pow] at heq
      exact pow_ne_two_of_ge_five hp5 heq.symm
    have hsolve_ord : ∀ a' b' : ℕ, 0 < b' → b' < a' → a'.Coprime b' → a'.Coprime c →
        b'.Coprime c → ¬ p ∣ a' * b' * c → a' % 2 = 1 → b' % 2 = 1 →
        a' ^ p + b' ^ p = c ^ p → False := by
      intro a' b' hb' hba' hab' hac' hbc' hnp' ha1' hb1' heq'
      have ha' : 0 < a' := by omega
      have hnp_a' : ¬ p ∣ a' := fun h => hnp' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h b') c)
      have hnp_b' : ¬ p ∣ b' := fun h => hnp' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h a') c)
      have hnp_c' : ¬ p ∣ c := fun h => hnp' (dvd_mul_of_dvd_right h (a' * b'))
      obtain ⟨s, t, hs2, ht_ge, ht_odd, ht_mod, hst, ht_pr, ht_lt, hcheb, hs_eq, hc_eq⟩ :=
        abel_sum_unram hp hp5 ha' hb' (by omega) hab' hnp_c' heq'
      obtain ⟨ha_lt_c, u, x, hupos, hx_ge, hx_odd, hx_mod, hux, hx_pr, hu_eq, hb_eq⟩ :=
        abel_diff_unram hp hp5 ha' hb' hac' hnp_b' heq'
      obtain ⟨_, v, y, hvpos, hy_ge, hy_odd, hy_mod, hvy, hy_pr, hv_eq, ha_eq⟩ :=
        abel_diff_unram hp hp5 hb' ha' hbc' hnp_a' (by rw [add_comm]; exact heq')
      have hs0 : s % 2 = 0 := (even_pow_iff hp.ne_zero).mp (by rw [← hs_eq]; omega)
      have hs_even : Even s := ⟨s / 2, by omega⟩
      have hu_odd : Odd u := by
        have hup : u ^ p % 2 = 1 := by rw [← hu_eq]; omega
        have hu1 : u % 2 = 1 := by
          by_contra h
          have := (even_pow_iff hp.ne_zero).mpr (show u % 2 = 0 by omega)
          omega
        exact ⟨u / 2, by omega⟩
      have hv_odd : Odd v := by
        have hvp : v ^ p % 2 = 1 := by rw [← hv_eq]; omega
        have hv1 : v % 2 = 1 := by
          by_contra h
          have := (even_pow_iff hp.ne_zero).mpr (show v % 2 = 0 by omega)
          omega
        exact ⟨v / 2, by omega⟩
      have h2p_ab : 2 ^ p ∣ a' + b' := by
        obtain ⟨m, hm⟩ : ∃ m, s = 2 * m := ⟨s / 2, by omega⟩
        rw [hs_eq, hm, mul_pow]
        exact dvd_mul_right (2 ^ p) (m ^ p)
      exact h1 p a' b' c s t u x v y hp hp197 hg2 hg4 hg8 hg10 hg14 hg16 hb' hba' ha_lt_c
        hab' hac' hbc' hnp' ⟨a' / 2, by omega⟩ ⟨b' / 2, by omega⟩ ⟨c / 2, by omega⟩
        hs2 ht_ge ht_odd ht_mod hst ht_pr hupos hx_ge hx_odd hx_mod hux hx_pr
        hvpos hy_ge hy_odd hy_mod hvy hy_pr hs_even hu_odd hv_odd h2p_ab ht_lt hcheb
        hs_eq hc_eq hu_eq hb_eq hv_eq ha_eq heq'
    rcases lt_or_gt_of_ne hne with hab_lt | hba_lt
    · have hnp' : ¬ p ∣ b * a * c := by intro h; exact hnp (by rwa [mul_comm b a] at h)
      exact hsolve_ord b a ha hab_lt hab.symm hbc hac hnp' hb1 ha1 (by rw [add_comm]; exact heq)
    · exact hsolve_ord a b hb hba_lt hab hac hbc hnp ha1 hb1 heq

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H1_R1
