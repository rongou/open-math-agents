import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H1.R2.H2.R1
-- of step BealConjecture.beal_conjecture.R1.H1.R2.H2
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Complete clean-room Barlow-Abel p-adic descent, cyclotomic prime-support, Chebyshev height,
-- and 2-adic parity reduction of signature (p, p, 3) over Z (p >= 5 prime):
--   1. Strips common divisors by contradiction to primitive a.natAbs.Coprime b.natAbs.
--   2. Normalizes signs to pure N sum (u^p + v^p = w^3, 0 < v < u) or difference
--      (u^p = v^p + w^3, 0 < v < u), excluding u = v via w^3 != 2.
--   3. Splits both branches on p-adic ramification via exact binomial cofactor peeling:
--      H1: Sum unramified (p nmid u + v): u + v = s^3, Q = t^3, 2 <= s, 2*p + 1 <= t,
--          t % (2*p) = 1, 2*p | q - 1 for all q | t, Chebyshev height & 2-adic parity walls.
--      H2: Sum ramified (p | u + v): u + v = p^2 * s^3, Q = p * t^3, 2*p + 1 <= t,
--          t % (2*p) = 1, 2*p | q - 1 for all q | t, Chebyshev height & 2-adic parity walls.
--      H3: Difference unramified (p nmid u - v): u = v + s^3, w = s * t, 2*p + 1 <= t,
--          t % (2*p) = 1, 2*p | q - 1 for all q | t, 2-adic parity wall.
--      H4: Difference ramified (p | u - v): u = v + p^2 * s^3, w = p * s * t, 2*p + 1 <= t,
--          t % (2*p) = 1, 2*p | q - 1 for all q | t, 2-adic parity wall.

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1

/-- Sum-branch unramified wall (`¬ p ∣ u + v`): `u + v = s ^ 3`, `w = s * t`, `2 ≤ s`,
`2 * p + 1 ≤ t`, `t % (2 * p) = 1`, cyclotomic `2 * p ∣ q - 1` prime support on `t`, Chebyshev
height bounds, and 2-adic parity dichotomy (`8 ∣ u + v` vs `Odd s`). -/
def H1 : Prop :=
  ∀ p u v w s t : ℕ, p.Prime → 5 ≤ p → 0 < v → v < u → u.Coprime v →
    ¬ p ∣ u + v → 2 ≤ s → 2 * p + 1 ≤ t → Odd t → t % (2 * p) = 1 →
    s.Coprime t → u.Coprime s → v.Coprime s → ¬ p ∣ s → ¬ p ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    t ^ 3 < (s ^ 3) ^ (p - 1) → (s ^ 3) ^ (p - 1) ≤ 2 ^ (p - 1) * t ^ 3 →
    ((Odd u ∧ Odd v ∧ Even s ∧ 8 ∣ u + v) ∨
     (Odd s ∧ ((Even u ∧ Odd v) ∨ (Odd u ∧ Even v)))) →
    u + v = s ^ 3 → w = s * t → (u ^ p + v ^ p) / (u + v) ≠ t ^ 3

/-- Sum-branch ramified wall (`p ∣ u + v`): `u + v = p ^ 2 * s ^ 3`, `w = p * s * t`,
`2 * p + 1 ≤ t`, `t % (2 * p) = 1`, cyclotomic `2 * p ∣ q - 1` prime support on `t`, Chebyshev
height bounds, and 2-adic parity dichotomy (`8 ∣ u + v` vs `Odd s`). -/
def H2 : Prop :=
  ∀ p u v w s t : ℕ, p.Prime → 5 ≤ p → 0 < v → v < u → u.Coprime v →
    p ∣ u + v → ¬ p ∣ u → ¬ p ∣ v → 0 < s → 2 * p + 1 ≤ t → Odd t → t % (2 * p) = 1 →
    s.Coprime t → u.Coprime s → v.Coprime s → ¬ p ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    p * t ^ 3 < (p ^ 2 * s ^ 3) ^ (p - 1) →
    (p ^ 2 * s ^ 3) ^ (p - 1) ≤ 2 ^ (p - 1) * (p * t ^ 3) →
    ((Odd u ∧ Odd v ∧ Even s ∧ 8 ∣ u + v) ∨
     (Odd s ∧ ((Even u ∧ Odd v) ∨ (Odd u ∧ Even v)))) →
    u + v = p ^ 2 * s ^ 3 → w = p * s * t → (u ^ p + v ^ p) / (u + v) ≠ p * t ^ 3

/-- Difference-branch unramified wall (`¬ p ∣ u - v`): `u = v + s ^ 3`, `w = s * t`, `0 < s`,
`2 * p + 1 ≤ t`, `t % (2 * p) = 1`, pairwise coprimality, cyclotomic `2 * p ∣ q - 1` prime support
on `t`, and 2-adic parity dichotomy. -/
def H3 : Prop :=
  ∀ p v s t : ℕ, p.Prime → 5 ≤ p → 0 < v → 0 < s → 2 * p + 1 ≤ t →
    Odd t → t % (2 * p) = 1 → v.Coprime s → s.Coprime t → v.Coprime t →
    ¬ p ∣ s → ¬ p ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    ((Odd (v + s ^ 3) ∧ Odd v ∧ Even s ∧ 8 ∣ s ^ 3) ∨
     (Odd s ∧ ((Even (v + s ^ 3) ∧ Odd v) ∨ (Odd (v + s ^ 3) ∧ Even v)))) →
    (v + s ^ 3) ^ p ≠ v ^ p + (s * t) ^ 3

/-- Difference-branch ramified wall (`p ∣ u - v`): `u = v + p ^ 2 * s ^ 3`, `w = p * s * t`,
`0 < s`, `2 * p + 1 ≤ t`, `t % (2 * p) = 1`, pairwise coprimality, cyclotomic `2 * p ∣ q - 1`
prime support on `t`, and 2-adic parity dichotomy. -/
def H4 : Prop :=
  ∀ p v s t : ℕ, p.Prime → 5 ≤ p → 0 < v → 0 < s → 2 * p + 1 ≤ t →
    Odd t → t % (2 * p) = 1 → v.Coprime s → s.Coprime t → v.Coprime t →
    ¬ p ∣ v → ¬ p ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    ((Odd (v + p ^ 2 * s ^ 3) ∧ Odd v ∧ Even s ∧ 8 ∣ p ^ 2 * s ^ 3) ∨
     (Odd s ∧ ((Even (v + p ^ 2 * s ^ 3) ∧ Odd v) ∨ (Odd (v + p ^ 2 * s ^ 3) ∧ Even v)))) →
    (v + p ^ 2 * s ^ 3) ^ p ≠ v ^ p + (p * s * t) ^ 3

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

private theorem pow_ne_two_cube {w : ℕ} : w ^ 3 ≠ 2 := by
  intro h
  by_cases hw : w ≤ 1
  · interval_cases w <;> norm_num at h
  · have h8 : 2 ^ 3 ≤ w ^ 3 := Nat.pow_le_pow_left (by omega : 2 ≤ w) 3
    norm_num at h8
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

private theorem cofactor_exact_prime_dvd {p u v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hodd : Odd p) (hv : 0 < v) (hcop : u.Coprime v) (hps : p ∣ u + v) :
    p ∣ (u ^ p + v ^ p) / (u + v) ∧ ¬ p ^ 2 ∣ (u ^ p + v ^ p) / (u + v) ∧
      ¬ p ∣ u ∧ ¬ p ∣ v := by
  have hnot_v : ¬ p ∣ v := by
    intro hpv
    have hpu : p ∣ u := dvd_right_of_add_eq hp hpv hps (by ring)
    have hpg : p ∣ u.gcd v := Nat.dvd_gcd hpu hpv
    rw [hcop.gcd_eq_one] at hpg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  have hnot_u : ¬ p ∣ u := by
    intro hpu
    exact hnot_v (dvd_right_of_add_eq hp hpu hps (by ring))
  obtain ⟨R, hR⟩ := cofactor_binom_int hp5 hodd (by omega : 0 < u + v)
  have hpS : (p : ℤ) ∣ (u : ℤ) + (v : ℤ) := by exact_mod_cast hps
  have hp_choose2 : (p : ℤ) ∣ (p.choose 2 : ℤ) := by
    exact_mod_cast hp.dvd_choose_self (by decide : 2 ≠ 0) (by omega)
  have hp2_tail : (p : ℤ) ^ 2 ∣
      ((u : ℤ) + (v : ℤ)) * ((p.choose 2 : ℤ) * (-(v : ℤ)) ^ (p - 2)) +
      ((u : ℤ) + (v : ℤ)) ^ 2 * R := by
    refine dvd_add ?_ ?_
    · obtain ⟨s0, hs0⟩ := hpS
      obtain ⟨c0, hc0⟩ := hp_choose2
      exact ⟨s0 * c0 * (-(v : ℤ)) ^ (p - 2), by rw [hs0, hc0]; ring⟩
    · obtain ⟨s0, hs0⟩ := hpS
      exact ⟨s0 ^ 2 * R, by rw [hs0]; ring⟩
  have hpQ_Z : (p : ℤ) ∣ (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) := by
    rw [hR, add_assoc]
    exact dvd_add (dvd_mul_right (p : ℤ) _)
      (dvd_trans (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)) hp2_tail)
  have hpQ : p ∣ (u ^ p + v ^ p) / (u + v) := by exact_mod_cast hpQ_Z
  have hnot_p2Q : ¬ p ^ 2 ∣ (u ^ p + v ^ p) / (u + v) := by
    intro hp2Q
    have hp2Q_Z : (p : ℤ) ^ 2 ∣ (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) := by exact_mod_cast hp2Q
    have hp2_pv_Z : (p : ℤ) ^ 2 ∣ (p : ℤ) * (v : ℤ) ^ (p - 1) := by
      have heq : (p : ℤ) * (v : ℤ) ^ (p - 1) =
          (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) -
          (((u : ℤ) + (v : ℤ)) * ((p.choose 2 : ℤ) * (-(v : ℤ)) ^ (p - 2)) +
            ((u : ℤ) + (v : ℤ)) ^ 2 * R) := by
        linear_combination -hR
      rw [heq]
      exact dvd_sub hp2Q_Z hp2_tail
    have hp2_pv : p ^ 2 ∣ p * v ^ (p - 1) := by exact_mod_cast hp2_pv_Z
    obtain ⟨k, hk⟩ := hp2_pv
    have hpvpow : p ∣ v ^ (p - 1) := by
      refine ⟨k, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      calc
        p * v ^ (p - 1) = p ^ 2 * k := hk
        _ = p * (p * k) := by ring
    exact hnot_v (hp.dvd_of_dvd_pow hpvpow)
  exact ⟨hpQ, hnot_p2Q, hnot_u, hnot_v⟩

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

private theorem coprime_of_dvd_add {a b s : ℕ} (hcop : a.Coprime b) (hs : s ∣ a + b) :
    a.Coprime s ∧ b.Coprime s := by
  constructor
  · by_contra hnot
    obtain ⟨q, hq, hqa, hqs⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hqb : q ∣ b := dvd_right_of_add_eq hq hqa (dvd_trans hqs hs) rfl
    have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
    rw [hcop.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  · by_contra hnot
    obtain ⟨q, hq, hqb, hqs⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hqa : q ∣ a := dvd_right_of_add_eq hq hqb (dvd_trans hqs hs) (by ring)
    have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
    rw [hcop.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)

private theorem parity_cube_sum {a b s : ℕ} (hcop : a.Coprime b) (hs3 : s ^ 3 ∣ a + b)
    (heven_iff : (a + b) % 2 = 0 ↔ s % 2 = 0) :
    (Odd a ∧ Odd b ∧ Even s ∧ 8 ∣ a + b) ∨
    (Odd s ∧ ((Even a ∧ Odd b) ∨ (Odd a ∧ Even b))) := by
  have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha2 with ha2' | ha2' <;> rcases hb2 with hb2' | hb2'
  · exfalso
    have h2g : 2 ∣ a.gcd b := Nat.dvd_gcd ⟨a / 2, by omega⟩ ⟨b / 2, by omega⟩
    rw [hcop.gcd_eq_one] at h2g
    exact absurd (Nat.le_of_dvd (by decide) h2g) (by decide)
  · right
    have hs1 : s % 2 = 1 := by
      by_contra h
      have hs0 : s % 2 = 0 := by omega
      have h0 := heven_iff.mpr hs0
      omega
    exact ⟨⟨s / 2, by omega⟩, Or.inl ⟨⟨a / 2, by omega⟩, ⟨b / 2, by omega⟩⟩⟩
  · right
    have hs1 : s % 2 = 1 := by
      by_contra h
      have hs0 : s % 2 = 0 := by omega
      have h0 := heven_iff.mpr hs0
      omega
    exact ⟨⟨s / 2, by omega⟩, Or.inr ⟨⟨a / 2, by omega⟩, ⟨b / 2, by omega⟩⟩⟩
  · left
    have hs0 : s % 2 = 0 := heven_iff.mp (by omega)
    obtain ⟨m, hm⟩ : ∃ m, s = 2 * m := ⟨s / 2, by omega⟩
    have h8s : 8 ∣ s ^ 3 := ⟨m ^ 3, by rw [hm]; ring⟩
    exact ⟨⟨a / 2, by omega⟩, ⟨b / 2, by omega⟩, ⟨m, by omega⟩, dvd_trans h8s hs3⟩

private theorem solve_sum_pp3 (h1 : H1) (h2 : H2) {p u v w : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hv : 0 < v) (hvu : v < u) (hcop : u.Coprime v)
    (heq : u ^ p + v ^ p = w ^ 3) : False := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hu : 0 < u := by omega
  let Q : ℕ := (u ^ p + v ^ p) / (u + v)
  have hmul : (u + v) * Q = w ^ 3 := by
    have h1' : (u + v) * Q = u ^ p + v ^ p := Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow u v)
    rw [h1', heq]
  have hQ_gt_p : p < Q := cofactor_gt_prime_ordered hp5 hodd hv hvu
  have hQ_lt : Q < (u + v) ^ (p - 1) := by
    have hlt : (u + v) * Q < (u + v) * (u + v) ^ (p - 1) := by
      calc (u + v) * Q = u ^ p + v ^ p := Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow u v)
        _ < (u + v) ^ p := pow_add_pow_lt_add_pow hu hv p (by omega)
        _ = (u + v) * (u + v) ^ (p - 1) := by rw [← pow_succ', show p - 1 + 1 = p by omega]
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hQ_cheb : (u + v) ^ (p - 1) ≤ 2 ^ (p - 1) * Q := by
    have hle : (u + v) * (u + v) ^ (p - 1) ≤ (u + v) * (2 ^ (p - 1) * Q) := by
      calc (u + v) * (u + v) ^ (p - 1) = (u + v) ^ p := by rw [← pow_succ', show p - 1 + 1 = p by omega]
        _ ≤ 2 ^ (p - 1) * (u ^ p + v ^ p) := chebyshev_pow u v p (by omega)
        _ = 2 ^ (p - 1) * ((u + v) * Q) := by
            rw [Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow u v)]
        _ = (u + v) * (2 ^ (p - 1) * Q) := by ring
    exact Nat.le_of_mul_le_mul_left hle (by omega)
  by_cases hps : p ∣ u + v
  · obtain ⟨hpQ, hnot_p2Q, hnot_pu, hnot_pv⟩ := cofactor_exact_prime_dvd hp hp5 hodd hv hcop hps
    obtain ⟨Q1, hQ1⟩ := hpQ
    have hnot_pQ1 : ¬ p ∣ Q1 := by
      intro h
      obtain ⟨m, hm⟩ := h
      exact hnot_p2Q ⟨m, by rw [hQ1, hm]; ring⟩
    have hcop_pSQ1 : (p * (u + v)).Coprime Q1 := by
      refine Nat.coprime_of_dvd ?_
      intro q hq hqpS hqQ1
      have hqQ : q ∣ Q := by dsimp only [Q]; rw [hQ1]; exact dvd_mul_of_dvd_right hqQ1 p
      rcases hq.dvd_mul.mp hqpS with hqp | hqS
      · rcases (Nat.dvd_prime hp).mp hqp with h1' | hEq
        · exact hq.ne_one h1'
        · subst hEq
          exact hnot_pQ1 hqQ1
      · have hqp' := cofactor_common_eq_prime hp hp5 hodd hv hcop hq hqS hqQ
        subst hqp'
        exact hnot_pQ1 hqQ1
    have hfac' : (p * (u + v)) * Q1 = w ^ 3 := by
      calc (p * (u + v)) * Q1 = (u + v) * (p * Q1) := by ring
        _ = (u + v) * Q := by rw [← hQ1]
        _ = w ^ 3 := hmul
    obtain ⟨c1, t, hc1, ht, hw_eq, hc1t⟩ := coprime_mul_eq_pow (by decide : 3 ≠ 0) hcop_pSQ1 hfac'
    have hpc1 : p ∣ c1 := hp.dvd_of_dvd_pow (by rw [← hc1]; exact dvd_mul_right p (u + v))
    obtain ⟨s, hs⟩ := hpc1
    have hS_eq : u + v = p ^ 2 * s ^ 3 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      calc p * (u + v) = c1 ^ 3 := hc1
        _ = (p * s) ^ 3 := by rw [hs]
        _ = p * (p ^ 2 * s ^ 3) := by ring
    have hspos : 0 < s := by
      by_contra h0
      have hs0 : s = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
      rw [hs0] at hS_eq
      norm_num at hS_eq
      omega
    have hQ_eq : Q = p * t ^ 3 := by dsimp only [Q]; rw [hQ1, ht]
    have hw_eq' : w = p * s * t := by rw [hw_eq, hs]
    have hst : s.Coprime t := by
      rw [hs] at hc1t
      exact hc1t.coprime_dvd_left ⟨p, by ring⟩
    obtain ⟨hus, hvs⟩ := coprime_of_dvd_add (s := s) hcop ⟨p ^ 2 * s ^ 2, by rw [hS_eq]; ring⟩
    have hnot_pt : ¬ p ∣ t := fun h => hnot_pQ1 (by rw [ht]; exact dvd_pow h (by decide : 3 ≠ 0))
    have ht_primes : ∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1 := by
      intro q hq hqt
      have hqp : q ≠ p := by rintro rfl; exact hnot_pt hqt
      have hqQ : q ∣ Q := by rw [hQ_eq]; exact dvd_mul_of_dvd_right (dvd_pow hqt (by decide : 3 ≠ 0)) p
      exact cofactor_prime_split hp hp5 hodd hv hcop hq hqp hqQ
    have ht_gt1 : 1 < t := by
      by_contra hle
      have ht01 : t = 0 ∨ t = 1 := by omega
      rcases ht01 with ht0 | ht1
      · rw [ht0, show (0 : ℕ) ^ 3 = 0 by decide, mul_zero] at hQ_eq; omega
      · rw [ht1, show (1 : ℕ) ^ 3 = 1 by decide, mul_one] at hQ_eq; omega
    have ht_mod : t % (2 * p) = 1 := mod_two_mul_prime_eq_one hp5 t (by omega) ht_primes
    have ht_ge : 2 * p + 1 ≤ t := ge_two_mul_prime_succ (by omega) ht_mod
    have ht_odd : Odd t := by
      refine ⟨p * (t / (2 * p)), ?_⟩
      have hdiv := Nat.div_add_mod t (2 * p)
      rw [ht_mod] at hdiv
      calc t = 2 * p * (t / (2 * p)) + 1 := hdiv.symm
        _ = 2 * (p * (t / (2 * p))) + 1 := by ring
    have heven_iff : (u + v) % 2 = 0 ↔ s % 2 = 0 := by
      have hp_odd : p % 2 = 1 := by obtain ⟨m, hm⟩ := hodd; omega
      have hp2_odd : p ^ 2 % 2 = 1 := by
        rw [Nat.pow_mod, hp_odd, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
      constructor
      · intro h0
        by_contra hs1
        have hs_odd : s % 2 = 1 := by omega
        have hs3_odd : s ^ 3 % 2 = 1 := by
          rw [Nat.pow_mod, hs_odd, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
        have h1' : (p ^ 2 * s ^ 3) % 2 = 1 := by rw [Nat.mul_mod, hp2_odd, hs3_odd]
        rw [← hS_eq] at h1'
        omega
      · intro hs0
        have hs3_0 : s ^ 3 % 2 = 0 := by
          rw [Nat.pow_mod, hs0, zero_pow (by decide : 3 ≠ 0), Nat.zero_mod]
        rw [hS_eq, Nat.mul_mod, hs3_0, mul_zero, Nat.zero_mod]
    have hpar := parity_cube_sum hcop ⟨p ^ 2, by rw [hS_eq]; ring⟩ heven_iff
    rw [hS_eq, hQ_eq] at hQ_lt hQ_cheb
    exact h2 p u v w s t hp hp5 hv hvu hcop hps hnot_pu hnot_pv hspos ht_ge ht_odd ht_mod
      hst hus hvs hnot_pt ht_primes hQ_lt hQ_cheb hpar hS_eq hw_eq' hQ_eq
  · have hcop_SQ : (u + v).Coprime Q := by
      refine Nat.coprime_of_dvd ?_
      intro q hq hqS hqQ
      have hqp := cofactor_common_eq_prime hp hp5 hodd hv hcop hq hqS hqQ
      subst hqp
      exact hps hqS
    obtain ⟨s, t, hs, ht, hw_eq, hst⟩ := coprime_mul_eq_pow (by decide : 3 ≠ 0) hcop_SQ hmul
    have hs2 : 2 ≤ s := by
      by_contra hlt
      have hs01 : s = 0 ∨ s = 1 := by omega
      rcases hs01 with hs0 | hs1
      · rw [hs0, show (0 : ℕ) ^ 3 = 0 by decide] at hs; omega
      · rw [hs1, show (1 : ℕ) ^ 3 = 1 by decide] at hs; omega
    obtain ⟨hus, hvs⟩ := coprime_of_dvd_add (s := s) hcop ⟨s ^ 2, by rw [hs]; ring⟩
    have hnot_ps : ¬ p ∣ s := fun h => hps (by rw [hs]; exact dvd_pow h (by decide : 3 ≠ 0))
    have hnot_pt : ¬ p ∣ t := by
      intro hpt
      have hpQ : p ∣ Q := by rw [ht]; exact dvd_pow hpt (by decide : 3 ≠ 0)
      have hp_uv : p ∣ u ^ p + v ^ p := by
        rw [← Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow u v)]
        exact dvd_mul_of_dvd_right hpQ (u + v)
      have : Fact p.Prime := ⟨hp⟩
      have hZ : (u : ZMod p) ^ p + (v : ZMod p) ^ p = 0 := by
        have h := (ZMod.natCast_eq_zero_iff (u ^ p + v ^ p) p).mpr hp_uv
        push_cast at h
        exact h
      rw [ZMod.pow_card, ZMod.pow_card] at hZ
      have hs0 : ((u + v : ℕ) : ZMod p) = 0 := by push_cast; exact hZ
      exact hps ((ZMod.natCast_eq_zero_iff (u + v) p).mp hs0)
    have ht_primes : ∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1 := by
      intro q hq hqt
      have hqp : q ≠ p := by rintro rfl; exact hnot_pt hqt
      have hqQ : q ∣ Q := by rw [ht]; exact dvd_pow hqt (by decide : 3 ≠ 0)
      exact cofactor_prime_split hp hp5 hodd hv hcop hq hqp hqQ
    have ht_gt1 : 1 < t := by
      by_contra hle
      have ht01 : t = 0 ∨ t = 1 := by omega
      rcases ht01 with ht0 | ht1
      · rw [ht0, show (0 : ℕ) ^ 3 = 0 by decide] at ht; omega
      · rw [ht1, show (1 : ℕ) ^ 3 = 1 by decide] at ht; omega
    have ht_mod : t % (2 * p) = 1 := mod_two_mul_prime_eq_one hp5 t (by omega) ht_primes
    have ht_ge : 2 * p + 1 ≤ t := ge_two_mul_prime_succ (by omega) ht_mod
    have ht_odd : Odd t := by
      refine ⟨p * (t / (2 * p)), ?_⟩
      have hdiv := Nat.div_add_mod t (2 * p)
      rw [ht_mod] at hdiv
      calc t = 2 * p * (t / (2 * p)) + 1 := hdiv.symm
        _ = 2 * (p * (t / (2 * p))) + 1 := by ring
    have heven_iff : (u + v) % 2 = 0 ↔ s % 2 = 0 := by
      constructor
      · intro h0
        by_contra hs1
        have hs_odd : s % 2 = 1 := by omega
        have hs3_odd : s ^ 3 % 2 = 1 := by
          rw [Nat.pow_mod, hs_odd, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
        rw [← hs] at hs3_odd
        omega
      · intro hs0
        rw [hs, Nat.pow_mod, hs0, zero_pow (by decide : 3 ≠ 0), Nat.zero_mod]
    have hpar := parity_cube_sum hcop (by rw [hs]) heven_iff
    rw [hs, ht] at hQ_lt hQ_cheb
    exact h1 p u v w s t hp hp5 hv hvu hcop hps hs2 ht_ge ht_odd ht_mod
      hst hus hvs hnot_ps hnot_pt ht_primes hQ_lt hQ_cheb hpar hs hw_eq ht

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

private theorem solve_diff_pp3 (h3 : H3) (h4 : H4) {p u v w : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hv : 0 < v) (hvu : v < u) (hcop : u.Coprime v)
    (heq : u ^ p = v ^ p + w ^ 3) : False := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  set d := u - v
  have hdpos : 0 < d := by omega
  have huv : u = d + v := by omega
  have hvd : v.Coprime d := by
    refine Nat.coprime_of_dvd ?_
    intro q hq hqv hqd
    have hqu : q ∣ u := by rw [huv]; exact dvd_add hqd hqv
    exact hq.ne_one (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqu hqv))
  let R := ∑ j ∈ Finset.range (p - 2), d ^ j * v ^ (p - (j + 3)) * p.choose (j + 3)
  let Q := p * v ^ (p - 1) + d * (p.choose 2 * v ^ (p - 2)) + d ^ 2 * R
  have hpeel : (d + v) ^ p = v ^ p + d * Q := nat_add_pow_peel3 (by omega : 3 ≤ p)
  have hfac : d * Q = w ^ 3 := by
    rw [huv, hpeel] at heq
    omega
  have hQ_odd : Q % 2 = 1 := diff_cofactor_odd hp5 hodd hvd
  have hQ_gt_p : p < Q := by
    have h1' : 1 ≤ v ^ (p - 1) := pow_pos hv (p - 1)
    have h2' : 1 ≤ v ^ (p - 2) := pow_pos hv (p - 2)
    have h3' : 1 ≤ p.choose 2 := Nat.choose_pos (by omega : 2 ≤ p)
    have h4' : 1 ≤ d * (p.choose 2 * v ^ (p - 2)) := Nat.mul_pos hdpos (Nat.mul_pos h3' h2')
    have h5' : p * 1 ≤ p * v ^ (p - 1) := Nat.mul_le_mul_left p h1'
    dsimp only [Q]
    omega
  have hcommon : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ Q → q = p := by
    intro q hq hqd hqQ
    have hq_tail : q ∣ d * (p.choose 2 * v ^ (p - 2)) + d ^ 2 * R :=
      dvd_add (dvd_mul_of_dvd_left hqd _)
        (dvd_mul_of_dvd_left (dvd_trans hqd (dvd_pow_self d (by decide : 2 ≠ 0))) R)
    have hq_pv : q ∣ p * v ^ (p - 1) := by
      have hsplit : Q = p * v ^ (p - 1) + (d * (p.choose 2 * v ^ (p - 2)) + d ^ 2 * R) := by
        dsimp only [Q]; ring
      rw [hsplit] at hqQ
      exact (Nat.dvd_add_left hq_tail).mp hqQ
    rcases hq.dvd_mul.mp hq_pv with hqp | hqvpow
    · rcases (Nat.dvd_prime hp).mp hqp with h1' | hEq
      · exact absurd h1' hq.ne_one
      · exact hEq
    · exfalso
      have hqv : q ∣ v := hq.dvd_of_dvd_pow hqvpow
      exact hq.ne_one (Nat.eq_one_of_dvd_one (hvd.gcd_eq_one ▸ Nat.dvd_gcd hqv hqd))
  have hprime_split : ∀ q : ℕ, q.Prime → q ≠ p → q ∣ Q → 2 * p ∣ q - 1 := by
    intro q hq hqp hqQ
    have hq2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨m, hm⟩ := hqQ
      omega
    have hq_not_d : ¬ q ∣ d := fun hqd => hqp (hcommon q hq hqd hqQ)
    have : Fact q.Prime := ⟨hq⟩
    have hQ0 : (Q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff Q q).mpr hqQ
    have hpow_eq : ((d : ZMod q) + (v : ZMod q)) ^ p = (v : ZMod q) ^ p := by
      have hZ := congrArg (fun n : ℕ => (n : ZMod q)) hpeel
      push_cast at hZ
      rw [hQ0, mul_zero, add_zero] at hZ
      exact hZ
    have hv_ne : (v : ZMod q) ≠ 0 := by
      intro hv0
      rw [hv0, add_zero, zero_pow hp.ne_zero] at hpow_eq
      have hd0 : (d : ZMod q) = 0 := by
        by_contra hn
        exact pow_ne_zero p hn hpow_eq
      exact hq_not_d ((ZMod.natCast_eq_zero_iff d q).mp hd0)
    have hne : (d : ZMod q) + (v : ZMod q) ≠ (v : ZMod q) := by
      intro h
      have hd0 : (d : ZMod q) = 0 := by linear_combination h
      exact hq_not_d ((ZMod.natCast_eq_zero_iff d q).mp hd0)
    have hp_dvd : p ∣ q - 1 := (equal_or_split hp hv_ne hpow_eq).resolve_left hne
    have h2_dvd : 2 ∣ q - 1 := by
      obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq2
      exact ⟨k, by omega⟩
    have h2p_cop : (2 : ℕ).Coprime p := by
      obtain ⟨m, hm⟩ := hodd
      have h2n : ¬ 2 ∣ p := by intro h2p; obtain ⟨t, ht⟩ := h2p; omega
      exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr h2n
    exact h2p_cop.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  by_cases hpd : p ∣ d
  · have hnot_pv : ¬ p ∣ v := by
      intro hpv
      exact hp.ne_one (Nat.eq_one_of_dvd_one (hvd.gcd_eq_one ▸ Nat.dvd_gcd hpv hpd))
    have hp_c2 : p ∣ p.choose 2 := hp.dvd_choose_self (by decide : 2 ≠ 0) (by omega)
    have hp2_tail : p ^ 2 ∣ d * (p.choose 2 * v ^ (p - 2)) + d ^ 2 * R := by
      obtain ⟨d0, hd0⟩ := hpd
      obtain ⟨c0, hc0⟩ := hp_c2
      refine dvd_add ?_ ?_
      · exact ⟨d0 * c0 * v ^ (p - 2), by rw [hd0, hc0]; ring⟩
      · exact ⟨d0 ^ 2 * R, by rw [hd0]; ring⟩
    have hpQ : p ∣ Q := by
      dsimp only [Q]
      rw [add_assoc]
      exact dvd_add (dvd_mul_right p _) (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2_tail)
    have hnot_p2Q : ¬ p ^ 2 ∣ Q := by
      intro hp2Q
      have hp2_pv : p ^ 2 ∣ p * v ^ (p - 1) := by
        have hsplit : Q = p * v ^ (p - 1) + (d * (p.choose 2 * v ^ (p - 2)) + d ^ 2 * R) := by
          dsimp only [Q]; ring
        rw [hsplit] at hp2Q
        exact (Nat.dvd_add_left hp2_tail).mp hp2Q
      obtain ⟨k, hk⟩ := hp2_pv
      have hpvpow : p ∣ v ^ (p - 1) := by
        refine ⟨k, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        calc p * v ^ (p - 1) = p ^ 2 * k := hk
          _ = p * (p * k) := by ring
      exact hnot_pv (hp.dvd_of_dvd_pow hpvpow)
    obtain ⟨Q1, hQ1⟩ := hpQ
    have hnot_pQ1 : ¬ p ∣ Q1 := by
      intro h
      obtain ⟨m, hm⟩ := h
      exact hnot_p2Q ⟨m, by rw [hQ1, hm]; ring⟩
    have hcop_pdQ1 : (p * d).Coprime Q1 := by
      refine Nat.coprime_of_dvd ?_
      intro q hq hqpd hqQ1
      have hqQ : q ∣ Q := by rw [hQ1]; exact dvd_mul_of_dvd_right hqQ1 p
      rcases hq.dvd_mul.mp hqpd with hqp | hqd
      · rcases (Nat.dvd_prime hp).mp hqp with h1' | hEq
        · exact hq.ne_one h1'
        · subst hEq
          exact hnot_pQ1 hqQ1
      · have hqp' := hcommon q hq hqd hqQ
        subst hqp'
        exact hnot_pQ1 hqQ1
    have hfac' : (p * d) * Q1 = w ^ 3 := by
      calc (p * d) * Q1 = d * (p * Q1) := by ring
        _ = d * Q := by rw [← hQ1]
        _ = w ^ 3 := hfac
    obtain ⟨c1, t, hc1, ht, hw_eq, hc1t⟩ := coprime_mul_eq_pow (by decide : 3 ≠ 0) hcop_pdQ1 hfac'
    have hpc1 : p ∣ c1 := hp.dvd_of_dvd_pow (by rw [← hc1]; exact dvd_mul_right p d)
    obtain ⟨s, hs⟩ := hpc1
    have hd_eq : d = p ^ 2 * s ^ 3 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      calc p * d = c1 ^ 3 := hc1
        _ = (p * s) ^ 3 := by rw [hs]
        _ = p * (p ^ 2 * s ^ 3) := by ring
    have hspos : 0 < s := by
      by_contra h0
      have hs0 : s = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
      rw [hs0] at hd_eq
      norm_num at hd_eq
      omega
    have hQ_eq : Q = p * t ^ 3 := by rw [hQ1, ht]
    have hst : s.Coprime t := by
      rw [hs] at hc1t
      exact hc1t.coprime_dvd_left ⟨p, by ring⟩
    have hvs : v.Coprime s := by
      rw [hd_eq] at hvd
      exact hvd.coprime_dvd_right ⟨p ^ 2 * s ^ 2, by ring⟩
    have hnot_pt : ¬ p ∣ t := fun h => hnot_pQ1 (by rw [ht]; exact dvd_pow h (by decide : 3 ≠ 0))
    have hvt : v.Coprime t := by
      refine Nat.coprime_of_dvd ?_
      intro q hq hqv hqt
      have hqQ : q ∣ Q := by rw [hQ_eq]; exact dvd_mul_of_dvd_right (dvd_pow hqt (by decide : 3 ≠ 0)) p
      have hqd_pow : q ∣ d ^ p := by
        have : Fact q.Prime := ⟨hq⟩
        have hZ := congrArg (fun n : ℕ => (n : ZMod q)) hpeel
        push_cast at hZ
        have hqv0 : (v : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff v q).mpr hqv
        have hqQ0 : (Q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff Q q).mpr hqQ
        rw [hqv0, hqQ0, add_zero, zero_pow hp.ne_zero, mul_zero, add_zero] at hZ
        exact (ZMod.natCast_eq_zero_iff (d ^ p) q).mp (by push_cast; exact hZ)
      have hqd : q ∣ d := hq.dvd_of_dvd_pow hqd_pow
      exact hq.ne_one (Nat.eq_one_of_dvd_one (hvd.gcd_eq_one ▸ Nat.dvd_gcd hqv hqd))
    have ht_primes : ∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1 := by
      intro q hq hqt
      have hqp : q ≠ p := by rintro rfl; exact hnot_pt hqt
      have hqQ : q ∣ Q := by rw [hQ_eq]; exact dvd_mul_of_dvd_right (dvd_pow hqt (by decide : 3 ≠ 0)) p
      exact hprime_split q hq hqp hqQ
    have ht_gt1 : 1 < t := by
      by_contra hle
      have ht01 : t = 0 ∨ t = 1 := by omega
      rcases ht01 with ht0 | ht1
      · rw [ht0, show (0 : ℕ) ^ 3 = 0 by decide, mul_zero] at hQ_eq; omega
      · rw [ht1, show (1 : ℕ) ^ 3 = 1 by decide, mul_one] at hQ_eq; omega
    have ht_mod : t % (2 * p) = 1 := mod_two_mul_prime_eq_one hp5 t (by omega) ht_primes
    have ht_ge : 2 * p + 1 ≤ t := ge_two_mul_prime_succ (by omega) ht_mod
    have ht_odd : Odd t := by
      refine ⟨p * (t / (2 * p)), ?_⟩
      have hdiv := Nat.div_add_mod t (2 * p)
      rw [ht_mod] at hdiv
      calc t = 2 * p * (t / (2 * p)) + 1 := hdiv.symm
        _ = 2 * (p * (t / (2 * p))) + 1 := by ring
    have hpar :
        (Odd (v + p ^ 2 * s ^ 3) ∧ Odd v ∧ Even s ∧ 8 ∣ p ^ 2 * s ^ 3) ∨
        (Odd s ∧ ((Even (v + p ^ 2 * s ^ 3) ∧ Odd v) ∨ (Odd (v + p ^ 2 * s ^ 3) ∧ Even v))) := by
      have hp_odd : p % 2 = 1 := by obtain ⟨m, hm⟩ := hodd; omega
      have hp2_odd : p ^ 2 % 2 = 1 := by
        rw [Nat.pow_mod, hp_odd, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
      have hs2 : s % 2 = 0 ∨ s % 2 = 1 := by omega
      rcases hs2 with hs0 | hs1
      · left
        have hv1 : v % 2 = 1 := by
          by_contra hv0
          have hg2 : 2 ∣ v.gcd s := Nat.dvd_gcd ⟨v / 2, by omega⟩ ⟨s / 2, by omega⟩
          rw [hvs.gcd_eq_one] at hg2
          exact absurd (Nat.le_of_dvd (by decide) hg2) (by decide)
        obtain ⟨m, hm⟩ : ∃ m, s = 2 * m := ⟨s / 2, by omega⟩
        have h8 : 8 ∣ p ^ 2 * s ^ 3 := ⟨p ^ 2 * m ^ 3, by rw [hm]; ring⟩
        have hd0 : (p ^ 2 * s ^ 3) % 2 = 0 := by
          obtain ⟨k, hk⟩ := h8
          omega
        exact ⟨⟨(v + p ^ 2 * s ^ 3) / 2, by omega⟩, ⟨v / 2, by omega⟩, ⟨m, by omega⟩, h8⟩
      · right
        have hs3_1 : s ^ 3 % 2 = 1 := by
          rw [Nat.pow_mod, hs1, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
        have hd1 : (p ^ 2 * s ^ 3) % 2 = 1 := by rw [Nat.mul_mod, hp2_odd, hs3_1]
        have hv2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
        rcases hv2 with hv0 | hv1
        · exact ⟨⟨s / 2, by omega⟩, Or.inr ⟨⟨(v + p ^ 2 * s ^ 3) / 2, by omega⟩, ⟨v / 2, by omega⟩⟩⟩
        · exact ⟨⟨s / 2, by omega⟩, Or.inl ⟨⟨(v + p ^ 2 * s ^ 3) / 2, by omega⟩, ⟨v / 2, by omega⟩⟩⟩
    have hfinal : (v + p ^ 2 * s ^ 3) ^ p = v ^ p + (p * s * t) ^ 3 := by
      have hu_eq : u = v + p ^ 2 * s ^ 3 := by rw [huv, hd_eq, add_comm]
      have hw_eq' : w = p * s * t := by rw [hw_eq, hs]
      rw [← hu_eq, ← hw_eq']
      exact heq
    exact h4 p v s t hp hp5 hv hspos ht_ge ht_odd ht_mod hvs hst hvt hnot_pv hnot_pt
      ht_primes hpar hfinal
  · have hcop_dQ : d.Coprime Q := by
      refine Nat.coprime_of_dvd ?_
      intro q hq hqd hqQ
      have hqp := hcommon q hq hqd hqQ
      subst hqp
      exact hpd hqd
    obtain ⟨s, t, hs, ht, hw_eq, hst⟩ := coprime_mul_eq_pow (by decide : 3 ≠ 0) hcop_dQ hfac
    have hspos : 0 < s := by
      by_contra h0
      have hs0 : s = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
      rw [hs0] at hs
      norm_num at hs
      omega
    have hvs : v.Coprime s := by
      rw [hs] at hvd
      exact hvd.coprime_dvd_right (dvd_pow_self s (by decide : 3 ≠ 0))
    have hnot_ps : ¬ p ∣ s := fun h => hpd (by rw [hs]; exact dvd_pow h (by decide : 3 ≠ 0))
    have hnot_pt : ¬ p ∣ t := by
      intro hpt
      have hpQ : p ∣ Q := by rw [ht]; exact dvd_pow hpt (by decide : 3 ≠ 0)
      have : Fact p.Prime := ⟨hp⟩
      have hQ0 : (Q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff Q p).mpr hpQ
      have hZ := congrArg (fun n : ℕ => (n : ZMod p)) hpeel
      push_cast at hZ
      rw [hQ0, mul_zero, add_zero, ZMod.pow_card, ZMod.pow_card] at hZ
      have hd0 : (d : ZMod p) = 0 := by linear_combination hZ
      exact hpd ((ZMod.natCast_eq_zero_iff d p).mp hd0)
    have hvt : v.Coprime t := by
      refine Nat.coprime_of_dvd ?_
      intro q hq hqv hqt
      have hqQ : q ∣ Q := by rw [ht]; exact dvd_pow hqt (by decide : 3 ≠ 0)
      have hqd_pow : q ∣ d ^ p := by
        have : Fact q.Prime := ⟨hq⟩
        have hZ := congrArg (fun n : ℕ => (n : ZMod q)) hpeel
        push_cast at hZ
        have hqv0 : (v : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff v q).mpr hqv
        have hqQ0 : (Q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff Q q).mpr hqQ
        rw [hqv0, hqQ0, add_zero, zero_pow hp.ne_zero, mul_zero, add_zero] at hZ
        exact (ZMod.natCast_eq_zero_iff (d ^ p) q).mp (by push_cast; exact hZ)
      have hqd : q ∣ d := hq.dvd_of_dvd_pow hqd_pow
      exact hq.ne_one (Nat.eq_one_of_dvd_one (hvd.gcd_eq_one ▸ Nat.dvd_gcd hqv hqd))
    have ht_primes : ∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1 := by
      intro q hq hqt
      have hqp : q ≠ p := by rintro rfl; exact hnot_pt hqt
      have hqQ : q ∣ Q := by rw [ht]; exact dvd_pow hqt (by decide : 3 ≠ 0)
      exact hprime_split q hq hqp hqQ
    have ht_gt1 : 1 < t := by
      by_contra hle
      have ht01 : t = 0 ∨ t = 1 := by omega
      rcases ht01 with ht0 | ht1
      · rw [ht0, show (0 : ℕ) ^ 3 = 0 by decide] at ht; omega
      · rw [ht1, show (1 : ℕ) ^ 3 = 1 by decide] at ht; omega
    have ht_mod : t % (2 * p) = 1 := mod_two_mul_prime_eq_one hp5 t (by omega) ht_primes
    have ht_ge : 2 * p + 1 ≤ t := ge_two_mul_prime_succ (by omega) ht_mod
    have ht_odd : Odd t := by
      refine ⟨p * (t / (2 * p)), ?_⟩
      have hdiv := Nat.div_add_mod t (2 * p)
      rw [ht_mod] at hdiv
      calc t = 2 * p * (t / (2 * p)) + 1 := hdiv.symm
        _ = 2 * (p * (t / (2 * p))) + 1 := by ring
    have hpar :
        (Odd (v + s ^ 3) ∧ Odd v ∧ Even s ∧ 8 ∣ s ^ 3) ∨
        (Odd s ∧ ((Even (v + s ^ 3) ∧ Odd v) ∨ (Odd (v + s ^ 3) ∧ Even v))) := by
      have hs2 : s % 2 = 0 ∨ s % 2 = 1 := by omega
      rcases hs2 with hs0 | hs1
      · left
        have hv1 : v % 2 = 1 := by
          by_contra hv0
          have hg2 : 2 ∣ v.gcd s := Nat.dvd_gcd ⟨v / 2, by omega⟩ ⟨s / 2, by omega⟩
          rw [hvs.gcd_eq_one] at hg2
          exact absurd (Nat.le_of_dvd (by decide) hg2) (by decide)
        obtain ⟨m, hm⟩ : ∃ m, s = 2 * m := ⟨s / 2, by omega⟩
        have h8 : 8 ∣ s ^ 3 := ⟨m ^ 3, by rw [hm]; ring⟩
        have hs3_0 : s ^ 3 % 2 = 0 := by obtain ⟨k, hk⟩ := h8; omega
        exact ⟨⟨(v + s ^ 3) / 2, by omega⟩, ⟨v / 2, by omega⟩, ⟨m, by omega⟩, h8⟩
      · right
        have hs3_1 : s ^ 3 % 2 = 1 := by
          rw [Nat.pow_mod, hs1, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
        have hv2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
        rcases hv2 with hv0 | hv1
        · exact ⟨⟨s / 2, by omega⟩, Or.inr ⟨⟨(v + s ^ 3) / 2, by omega⟩, ⟨v / 2, by omega⟩⟩⟩
        · exact ⟨⟨s / 2, by omega⟩, Or.inl ⟨⟨(v + s ^ 3) / 2, by omega⟩, ⟨v / 2, by omega⟩⟩⟩
    have hfinal : (v + s ^ 3) ^ p = v ^ p + (s * t) ^ 3 := by
      have hu_eq : u = v + s ^ 3 := by rw [huv, hs, add_comm]
      rw [← hu_eq, ← hw_eq]
      exact heq
    exact h3 p v s t hp hp5 hv hspos ht_ge ht_odd ht_mod hvs hst hvt hnot_ps hnot_pt
      ht_primes hpar hfinal

private theorem int_pow_neg_of_neg {p : ℕ} (hodd : Odd p) {x : ℤ} (hx : x < 0) : x ^ p < 0 := by
  have hpos : 0 < -x := by omega
  have hpow : 0 < (-x) ^ p := pow_pos hpos p
  rw [Odd.neg_pow hodd] at hpow
  omega

private theorem solve_pp3_int_pos_c (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {p : ℕ} {a b c : ℤ} (hp : p.Prime) (hp5 : 5 ≤ p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : 0 < c) (hcop : a.natAbs.Coprime b.natAbs) (heq : a ^ p + b ^ p = c ^ 3) : False := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  set w : ℕ := c.natAbs
  have hw_eq : (w : ℤ) = c := by dsimp only [w]; rw [Int.natCast_natAbs, abs_of_pos hc]
  have hwpos : 0 < w := by omega
  have ha_sign : 0 < a ∨ a < 0 := lt_or_gt_of_ne ha.symm
  have hb_sign : 0 < b ∨ b < 0 := lt_or_gt_of_ne hb.symm
  rcases ha_sign with ha_pos | ha_neg <;> rcases hb_sign with hb_pos | hb_neg
  · set u : ℕ := a.natAbs
    set v : ℕ := b.natAbs
    have hu_eq : (u : ℤ) = a := by dsimp only [u]; rw [Int.natCast_natAbs, abs_of_pos ha_pos]
    have hv_eq : (v : ℤ) = b := by dsimp only [v]; rw [Int.natCast_natAbs, abs_of_pos hb_pos]
    have hupos : 0 < u := by omega
    have hvpos : 0 < v := by omega
    have hnat : u ^ p + v ^ p = w ^ 3 := by
      have hZ : (u : ℤ) ^ p + (v : ℤ) ^ p = (w : ℤ) ^ 3 := by rw [hu_eq, hv_eq, hw_eq]; exact heq
      exact_mod_cast hZ
    by_cases huv_eq : u = v
    · have hu1 : u = 1 := by
        have hg : u.gcd v = 1 := hcop.gcd_eq_one
        rw [← huv_eq, Nat.gcd_self] at hg
        exact hg
      rw [← huv_eq, hu1, one_pow] at hnat
      exact pow_ne_two_cube (show w ^ 3 = 2 by omega)
    · rcases lt_or_gt_of_ne huv_eq with huv | hvu
      · exact solve_sum_pp3 h1 h2 hp hp5 hupos huv hcop.symm (by rw [add_comm]; exact hnat)
      · exact solve_sum_pp3 h1 h2 hp hp5 hvpos hvu hcop hnat
  · set u : ℕ := a.natAbs
    set v : ℕ := b.natAbs
    have hu_eq : (u : ℤ) = a := by dsimp only [u]; rw [Int.natCast_natAbs, abs_of_pos ha_pos]
    have hv_eq : -(v : ℤ) = b := by
      have : (v : ℤ) = -b := by dsimp only [v]; rw [Int.natCast_natAbs, abs_of_neg hb_neg]
      omega
    have hvpos : 0 < v := by omega
    have hnat : u ^ p = v ^ p + w ^ 3 := by
      have hZ : (u : ℤ) ^ p = (v : ℤ) ^ p + (w : ℤ) ^ 3 := by
        rw [← hu_eq, ← hv_eq, ← hw_eq, Odd.neg_pow hodd] at heq
        linarith only [heq]
      exact_mod_cast hZ
    have hvu : v < u := by
      have hw3 : 0 < w ^ 3 := pow_pos hwpos 3
      have hlt : v ^ p < u ^ p := by omega
      exact (Nat.pow_lt_pow_iff_left hp.ne_zero).mp hlt
    exact solve_diff_pp3 h3 h4 hp hp5 hvpos hvu hcop hnat
  · set u : ℕ := b.natAbs
    set v : ℕ := a.natAbs
    have hu_eq : (u : ℤ) = b := by dsimp only [u]; rw [Int.natCast_natAbs, abs_of_pos hb_pos]
    have hv_eq : -(v : ℤ) = a := by
      have : (v : ℤ) = -a := by dsimp only [v]; rw [Int.natCast_natAbs, abs_of_neg ha_neg]
      omega
    have hvpos : 0 < v := by omega
    have hnat : u ^ p = v ^ p + w ^ 3 := by
      have hZ : (u : ℤ) ^ p = (v : ℤ) ^ p + (w : ℤ) ^ 3 := by
        rw [← hv_eq, ← hu_eq, ← hw_eq, Odd.neg_pow hodd] at heq
        linarith only [heq]
      exact_mod_cast hZ
    have hvu : v < u := by
      have hw3 : 0 < w ^ 3 := pow_pos hwpos 3
      have hlt : v ^ p < u ^ p := by omega
      exact (Nat.pow_lt_pow_iff_left hp.ne_zero).mp hlt
    exact solve_diff_pp3 h3 h4 hp hp5 hvpos hvu hcop.symm hnat
  · have hap : a ^ p < 0 := int_pow_neg_of_neg hodd ha_neg
    have hbp : b ^ p < 0 := int_pow_neg_of_neg hodd hb_neg
    have hc3 : 0 < c ^ 3 := pow_pos hc 3
    linarith only [hap, hbp, hc3, heq]

private theorem solve_pp3_int (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {p : ℕ} {a b c : ℤ} (hp : p.Prime) (hp5 : 5 ≤ p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hcop : a.natAbs.Coprime b.natAbs) (heq : a ^ p + b ^ p = c ^ 3) : False := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  rcases lt_or_gt_of_ne hc.symm with hc_pos | hc_neg
  · exact solve_pp3_int_pos_c h1 h2 h3 h4 hp hp5 ha hb hc_pos hcop heq
  · have hneg_eq : (-a) ^ p + (-b) ^ p = (-c) ^ 3 := by
      rw [Odd.neg_pow hodd, Odd.neg_pow hodd, Odd.neg_pow (by decide : Odd 3)]
      linarith only [heq]
    have hcop_neg : (-a).natAbs.Coprime (-b).natAbs := by
      simpa only [Int.natAbs_neg] using hcop
    exact solve_pp3_int_pos_c h1 h2 h3 h4 hp hp5 (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hb)
      (by omega) hcop_neg hneg_eq

end Helpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_BealConjecture_beal_conjecture_R1_H1_R2.H2 := by
  intro h1 h2 h3 h4 p a b c hp hp5 ha hb hc heq
  by_contra hnone
  have hcop : a.natAbs.Coprime b.natAbs := by
    refine Nat.coprime_of_dvd ?_
    intro q hq hqa hqb
    have hqaZ : (q : ℤ) ∣ a := Int.natCast_dvd.mpr hqa
    have hqbZ : (q : ℤ) ∣ b := Int.natCast_dvd.mpr hqb
    have hqc3 : (q : ℤ) ∣ c ^ 3 := by
      rw [← heq]
      exact dvd_add (dvd_pow hqaZ hp.ne_zero) (dvd_pow hqbZ hp.ne_zero)
    have hqc : (q : ℤ) ∣ c := (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hqc3
    exact hnone ⟨q, hq, hqaZ, hqbZ, hqc⟩
  exact solve_pp3_int h1 h2 h3 h4 hp hp5 ha hb hc hcop heq

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1
