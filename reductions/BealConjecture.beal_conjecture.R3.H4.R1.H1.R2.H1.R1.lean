import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1_H1_R2
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H4.R1.H1.R2.H1.R1
-- of step BealConjecture.beal_conjecture.R3.H4.R1.H1.R2.H1
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Full Ramified & Unramified Barlow-Abel, Cyclotomic, Chebyshev & 2-Adic Reduction of Case II FLT
Reduction of `BealConjecture.beal_conjecture.R3.H4.R1.H1.R2.H1`

Proves unconditionally inside `main` for primitive Case II FLT (`p.Prime`, `11 ≤ p`, `p ∣ a*b*c`,
`2 ∣ a*b*c`, `a, b, c` pairwise coprime positive naturals, `a^p + b^p = c^p`):
1. **Case IIa (`H1`, `p ∣ c` — full ramified Barlow-Abel descent):**
   Normalizes `0 < b < a < c`, proves `p ∣ a + b`, `p ∥ (a^p + b^p)/(a + b)` via `cofactor_binom_int`,
   and factors `a + b = p^(p-1) * s^p`, `(a^p + b^p)/(a + b) = p * t^p`, `c = p * s * t` with
   `1 ≤ s`, `2*p + 1 ≤ t`, `Odd t`, `t % (2*p) = 1`, `s.Coprime t`, `a.Coprime s`, `b.Coprime s`,
   `¬ p ∣ t`, universal cyclotomic prime support `∀ q.Prime ∣ t → 2*p ∣ q - 1`, sharp upper and
   Chebyshev lower bounds, and exact 2-adic parity dichotomy.
2. **Case IIb (`H2`, `p ∣ b`, `¬ p ∣ c` — full unramified Barlow-Abel descent):**
   Normalizes by `a, b`-symmetry to `p ∣ b`, proves `¬ p ∣ a`, `¬ p ∣ a + b`, `p ∣ c - a`, and
   factors `a + b = s^p`, `(a^p + b^p)/(a + b) = t^p`, `c = s * t` with `2 ≤ s`, `2*p + 1 ≤ t`,
   `Odd t`, `t % (2*p) = 1`, `s.Coprime t`, `a.Coprime s`, `b.Coprime s`, `¬ p ∣ s`, `¬ p ∣ t`,
   universal cyclotomic prime support `∀ q.Prime ∣ t → 2*p ∣ q - 1`, `t < s^(p-1)`, Chebyshev
   lower bound `(s^(p-1))^p ≤ 2^(p-1) * t^p`, and exact 2-adic parity dichotomy.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H1_R2_H1_R1

/-- Case IIa (`p ∣ c`, `11 ≤ p`) after full ramified Barlow-Abel, cyclotomic, Chebyshev, and
2-adic descent: `a + b = p^(p-1) * s^p`, `c = p * s * t`, `(a^p + b^p)/(a + b) = p * t^p`. -/
def H1 : Prop :=
  ∀ p a b c s t : ℕ, p.Prime → 11 ≤ p → 0 < b → b < a → a < c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p ∣ c → p ∣ a + b → ¬ p ∣ a → ¬ p ∣ b →
    1 ≤ s → 2 * p + 1 ≤ t → Odd t → t % (2 * p) = 1 →
    s.Coprime t → a.Coprime s → b.Coprime s → ¬ p ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    p * t ^ p < (p ^ (p - 1) * s ^ p) ^ (p - 1) →
    (p ^ (p - 1) * s ^ p) ^ (p - 1) ≤ 2 ^ (p - 1) * (p * t ^ p) →
    ((Odd a ∧ Odd b ∧ Even s ∧ 2 ^ p ∣ a + b) ∨
     (Odd s ∧ ((Even a ∧ Odd b) ∨ (Odd a ∧ Even b)))) →
    a + b = p ^ (p - 1) * s ^ p → c = p * s * t → (a ^ p + b ^ p) / (a + b) ≠ p * t ^ p

/-- Case IIb (`p ∣ b`, `¬ p ∣ c`, `11 ≤ p`) after full unramified Barlow-Abel, cyclotomic,
Chebyshev, and 2-adic descent: `a + b = s^p`, `c = s * t`, `(a^p + b^p)/(a + b) = t^p`. -/
def H2 : Prop :=
  ∀ p a b c s t : ℕ, p.Prime → 11 ≤ p → 0 < a → 0 < b → a ≠ b → a < c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p ∣ b → ¬ p ∣ a → ¬ p ∣ c → ¬ p ∣ a + b → p ∣ c - a →
    2 ≤ s → 2 * p + 1 ≤ t → Odd t → t % (2 * p) = 1 →
    s.Coprime t → a.Coprime s → b.Coprime s → ¬ p ∣ s → ¬ p ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    t < s ^ (p - 1) → (s ^ (p - 1)) ^ p ≤ 2 ^ (p - 1) * t ^ p →
    ((Odd a ∧ Odd b ∧ Even s ∧ 2 ^ p ∣ a + b) ∨
     (Odd s ∧ ((Even a ∧ Odd b) ∨ (Odd a ∧ Even b)))) →
    a + b = s ^ p → c = s * t → (a ^ p + b ^ p) / (a + b) ≠ t ^ p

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
      have h1 : 2 = 1 := Nat.eq_one_of_dvd_one hg2
      omega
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
        have hz : b' = 0 := by omega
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
      rw [hb', Nat.mul_mod, hq_mod, hb'_mod, one_mul, Nat.mod_eq_of_lt (by omega)]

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

private theorem parity_pow_p {p a b s : ℕ} (hp5 : 5 ≤ p) (_hodd : Odd p)
    (hcop : a.Coprime b) (hsp_dvd : s ^ p ∣ a + b)
    (heven_iff : (a + b) % 2 = 0 ↔ s % 2 = 0) :
    (Odd a ∧ Odd b ∧ Even s ∧ 2 ^ p ∣ a + b ∧ 32 ∣ a + b) ∨
    (Odd s ∧ ((Even a ∧ Odd b) ∨ (Odd a ∧ Even b))) := by
  have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha2 with ha2' | ha2' <;> rcases hb2 with hb2' | hb2'
  · exfalso
    have h2g : 2 ∣ a.gcd b := Nat.dvd_gcd ⟨a / 2, by omega⟩ ⟨b / 2, by omega⟩
    rw [hcop.gcd_eq_one] at h2g
    have h1' : 2 = 1 := Nat.eq_one_of_dvd_one h2g
    omega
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
    have h2p_s : 2 ^ p ∣ s ^ p := ⟨m ^ p, by rw [hm, mul_pow]⟩
    have h2p_ab : 2 ^ p ∣ a + b := dvd_trans h2p_s hsp_dvd
    have h32_ab : 32 ∣ a + b := dvd_trans (pow_dvd_pow 2 hp5) h2p_ab
    exact ⟨⟨a / 2, by omega⟩, ⟨b / 2, by omega⟩, ⟨m, by omega⟩, h2p_ab, h32_ab⟩


private theorem abel_descent_unram {p a b c : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (hcop : a.Coprime b)
    (hnp : ¬ p ∣ a + b) (heq : a ^ p + b ^ p = c ^ p) :
    ∃ s t : ℕ, 2 ≤ s ∧ 2 * p + 1 ≤ t ∧ Odd t ∧ t % (2 * p) = 1 ∧
      s.Coprime t ∧ a.Coprime s ∧ b.Coprime s ∧ ¬ p ∣ s ∧ ¬ p ∣ t ∧ ¬ p ∣ c ∧
      (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) ∧
      t < s ^ (p - 1) ∧ (s ^ (p - 1)) ^ p ≤ 2 ^ (p - 1) * t ^ p ∧
      ((Odd a ∧ Odd b ∧ Even s ∧ 2 ^ p ∣ a + b ∧ 32 ∣ a + b) ∨
       (Odd s ∧ ((Even a ∧ Odd b) ∨ (Odd a ∧ Even b)))) ∧
      a + b = s ^ p ∧ c = s * t ∧ (a ^ p + b ^ p) / (a + b) = t ^ p := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  let S : ℕ := a + b
  let Q : ℕ := (a ^ p + b ^ p) / (a + b)
  have hprod : S * Q = c ^ p := by
    have hmul : S * Q = a ^ p + b ^ p := Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow a b)
    rw [hmul, heq]
  have hQ_gt_p : p < Q := cofactor_gt_prime hp5 hodd ha hb hne
  have hSQ_cop : S.Coprime Q := by
    by_contra hnot
    obtain ⟨q, hq, hqS, hqQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hqp : q = p := cofactor_common_eq_prime hp hp5 hodd hb hcop hq hqS hqQ
    exact hnp (hqp ▸ hqS)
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
  have hnot_pc : ¬ p ∣ c := by
    intro hpc
    have hp_sum : p ∣ a ^ p + b ^ p := by
      rw [heq]; exact dvd_trans hpc (dvd_pow_self c hp.ne_zero)
    have : Fact p.Prime := ⟨hp⟩
    have h0 : ((a ^ p + b ^ p : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_sum
    push_cast at h0
    rw [ZMod.pow_card, ZMod.pow_card] at h0
    have hs0 : ((a + b : ℕ) : ZMod p) = 0 := by push_cast; exact h0
    exact hnp ((ZMod.natCast_eq_zero_iff (a + b) p).mp hs0)
  have hnot_ps : ¬ p ∣ s := fun h => hnot_pc (hc_eq ▸ dvd_mul_of_dvd_left h t)
  have hnot_pt : ¬ p ∣ t := fun h => hnot_pc (hc_eq ▸ dvd_mul_of_dvd_right h s)
  have ht_primes : ∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1 := by
    intro q hq hqt
    have hqp : q ≠ p := fun h => hnot_pt (h ▸ hqt)
    have hqQ : q ∣ Q := by rw [ht]; exact dvd_trans hqt (dvd_pow_self t hp.ne_zero)
    exact cofactor_prime_split hp hp5 hodd hb hcop hq hqp hqQ
  have ht_mod : t % (2 * p) = 1 := mod_two_mul_prime_eq_one hp5 t (by omega) ht_primes
  have ht_ge : 2 * p + 1 ≤ t := ge_two_mul_prime_succ ht2 ht_mod
  have ht_odd : Odd t := by
    have hdiv : 2 * p * (t / (2 * p)) + 1 = t := by
      have h := Nat.div_add_mod t (2 * p)
      rw [ht_mod] at h
      exact h
    exact ⟨p * (t / (2 * p)), by
      calc
        t = 2 * p * (t / (2 * p)) + 1 := hdiv.symm
        _ = 2 * (p * (t / (2 * p))) + 1 := by ring⟩
  have hs_dvd : s ∣ a + b := by change s ∣ S; rw [hs]; exact dvd_pow_self s hp.ne_zero
  obtain ⟨has, hbs⟩ := coprime_of_dvd_add hcop hs_dvd
  have hQ_lt : Q < S ^ (p - 1) := by
    have hlt := pow_add_pow_lt_add_pow ha hb p (by omega)
    have hsp : S * S ^ (p - 1) = S ^ p := by rw [← pow_succ', show p - 1 + 1 = p by omega]
    have hmul : S * Q = a ^ p + b ^ p := Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow a b)
    have hprod_lt : S * Q < S * S ^ (p - 1) := by rw [hmul, hsp]; exact hlt
    exact Nat.lt_of_mul_lt_mul_left hprod_lt
  have ht_lt : t < s ^ (p - 1) := by
    have hpow_lt : t ^ p < (s ^ (p - 1)) ^ p := by
      have hrew : (s ^ (p - 1)) ^ p = (s ^ p) ^ (p - 1) := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      rw [hrew, ← hs, ← ht]
      exact hQ_lt
    exact (Nat.pow_lt_pow_iff_left hp.ne_zero).mp hpow_lt
  have hcheb : (s ^ (p - 1)) ^ p ≤ 2 ^ (p - 1) * t ^ p := by
    have hle := chebyshev_pow a b p (by omega)
    have hsp : S * S ^ (p - 1) = S ^ p := by rw [← pow_succ', show p - 1 + 1 = p by omega]
    have hmul : S * Q = a ^ p + b ^ p := Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow a b)
    have hprod_le : S * S ^ (p - 1) ≤ S * (2 ^ (p - 1) * Q) := by
      calc
        S * S ^ (p - 1) = S ^ p := hsp
        _ ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := hle
        _ = 2 ^ (p - 1) * (S * Q) := by rw [← hmul]
        _ = S * (2 ^ (p - 1) * Q) := by ring
    have hS_le : S ^ (p - 1) ≤ 2 ^ (p - 1) * Q := Nat.le_of_mul_le_mul_left hprod_le (by dsimp [S]; omega)
    have hrew : (s ^ (p - 1)) ^ p = (s ^ p) ^ (p - 1) := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [hrew, ← hs, ← ht]
    exact hS_le
  have hpar := parity_pow_p hp5 hodd hcop (s := s) ⟨1, by change S = _; rw [hs]; ring⟩ (by
    change S % 2 = 0 ↔ s % 2 = 0
    rw [hs]
    constructor
    · intro h0
      by_contra h1'
      have hs1 : s % 2 = 1 := by omega
      have hsp1 : s ^ p % 2 = 1 := by
        rw [Nat.pow_mod, hs1, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
      omega
    · intro hs0
      rw [Nat.pow_mod, hs0, zero_pow hp.ne_zero, Nat.zero_mod])
  exact ⟨s, t, hs2, ht_ge, ht_odd, ht_mod, hst_cop, has, hbs, hnot_ps, hnot_pt, hnot_pc,
    ht_primes, ht_lt, hcheb, hpar, hs, hc_eq, ht⟩


private theorem abel_descent_ram {p a b c : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (hcop : a.Coprime b)
    (hpc : p ∣ c) (hpab : p ∣ a + b) (hnb : ¬ p ∣ b) (heq : a ^ p + b ^ p = c ^ p) :
    ∃ s t : ℕ, 1 ≤ s ∧ 2 * p + 1 ≤ t ∧ Odd t ∧ t % (2 * p) = 1 ∧
      s.Coprime t ∧ a.Coprime s ∧ b.Coprime s ∧ ¬ p ∣ t ∧
      (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) ∧
      p * t ^ p < (p ^ (p - 1) * s ^ p) ^ (p - 1) ∧
      (p ^ (p - 1) * s ^ p) ^ (p - 1) ≤ 2 ^ (p - 1) * (p * t ^ p) ∧
      ((Odd a ∧ Odd b ∧ Even s ∧ 2 ^ p ∣ a + b) ∨
       (Odd s ∧ ((Even a ∧ Odd b) ∨ (Odd a ∧ Even b)))) ∧
      a + b = p ^ (p - 1) * s ^ p ∧ c = p * s * t ∧ (a ^ p + b ^ p) / (a + b) = p * t ^ p := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  let S : ℕ := a + b
  let Q : ℕ := (a ^ p + b ^ p) / (a + b)
  have hmul : S * Q = a ^ p + b ^ p := Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow a b)
  have hprod : S * Q = c ^ p := hmul.trans heq
  have hQ_gt_p : p < Q := cofactor_gt_prime hp5 hodd ha hb hne
  obtain ⟨R, hR⟩ := cofactor_binom_int hp5 hodd (by omega : 0 < a + b)
  change (Q : ℤ) = (p : ℤ) * (b : ℤ) ^ (p - 1) +
    ((a : ℤ) + (b : ℤ)) * ((p.choose 2 : ℤ) * (-(b : ℤ)) ^ (p - 2)) +
    ((a : ℤ) + (b : ℤ)) ^ 2 * R at hR
  have hpS_Z : (p : ℤ) ∣ (a : ℤ) + (b : ℤ) := by exact_mod_cast hpab
  have hpc2_Z : (p : ℤ) ∣ (p.choose 2 : ℤ) :=
    Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by decide) (by omega))
  have hp2_tail : (p : ℤ) ^ 2 ∣
      ((a : ℤ) + (b : ℤ)) * ((p.choose 2 : ℤ) * (-(b : ℤ)) ^ (p - 2)) +
      ((a : ℤ) + (b : ℤ)) ^ 2 * R := by
    refine dvd_add ?_ (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpS_Z 2) R)
    have h1 : (p : ℤ) ^ 2 ∣ ((a : ℤ) + (b : ℤ)) * (p.choose 2 : ℤ) := by
      rw [sq]; exact mul_dvd_mul hpS_Z hpc2_Z
    have h2 : (p : ℤ) ^ 2 ∣ ((a : ℤ) + (b : ℤ)) * (p.choose 2 : ℤ) * (-(b : ℤ)) ^ (p - 2) :=
      dvd_mul_of_dvd_left h1 _
    simpa only [mul_assoc] using h2
  have hpQ : p ∣ Q := by
    have h1 : (p : ℤ) ∣ (Q : ℤ) := by
      rw [hR, add_assoc]
      exact dvd_add (dvd_mul_right (p : ℤ) _)
        (dvd_trans (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)) hp2_tail)
    exact Int.natCast_dvd_natCast.mp h1
  obtain ⟨Q', hQ'⟩ := hpQ
  have hnot_pQ' : ¬ p ∣ Q' := fun ⟨Q'', hQ''⟩ => by
    have hp2Q_Z : (p : ℤ) ^ 2 ∣ (Q : ℤ) := by
      have : p ^ 2 ∣ Q := ⟨Q'', by rw [hQ', hQ'']; ring⟩
      exact_mod_cast this
    have hp2_pb_Z : (p : ℤ) ^ 2 ∣ (p : ℤ) * (b : ℤ) ^ (p - 1) := by
      have heqZ : (p : ℤ) * (b : ℤ) ^ (p - 1) = (Q : ℤ) -
          (((a : ℤ) + (b : ℤ)) * ((p.choose 2 : ℤ) * (-(b : ℤ)) ^ (p - 2)) +
            ((a : ℤ) + (b : ℤ)) ^ 2 * R) := by linear_combination -hR
      rw [heqZ]; exact dvd_sub hp2Q_Z hp2_tail
    have hp2_pb : p ^ 2 ∣ p * b ^ (p - 1) := by exact_mod_cast hp2_pb_Z
    obtain ⟨m, hm⟩ := hp2_pb
    have hpb_pow : p ∣ b ^ (p - 1) := ⟨m, by
      have h1 : p * b ^ (p - 1) = p * (p * m) := by rw [hm]; ring
      exact Nat.eq_of_mul_eq_mul_left hp.pos h1⟩
    exact hnb (hp.dvd_of_dvd_pow hpb_pow)
  obtain ⟨c', hc'⟩ := hpc
  have hSQ' : S * Q' = p ^ (p - 1) * c' ^ p := by
    have h1 : p * (S * Q') = p * (p ^ (p - 1) * c' ^ p) := by
      calc p * (S * Q') = S * (p * Q') := by ring
        _ = S * Q := by rw [hQ']
        _ = c ^ p := hprod
        _ = (p * c') ^ p := by rw [hc']
        _ = p ^ p * c' ^ p := mul_pow p c' p
        _ = (p * p ^ (p - 1)) * c' ^ p := by rw [← pow_succ', show p - 1 + 1 = p by omega]
        _ = p * (p ^ (p - 1) * c' ^ p) := by ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos h1
  have hcop_pp_Q' : (p ^ (p - 1)).Coprime Q' :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnot_pQ').pow_left (p - 1)
  obtain ⟨S', hS'⟩ : p ^ (p - 1) ∣ S := hcop_pp_Q'.dvd_of_dvd_mul_right ⟨c' ^ p, hSQ'⟩
  have hS'Q' : S' * Q' = c' ^ p := by
    have h1 : p ^ (p - 1) * (S' * Q') = p ^ (p - 1) * c' ^ p := by
      rw [← mul_assoc, ← hS']; exact hSQ'
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (p - 1)) h1
  have hS'Q'_cop : S'.Coprime Q' := Nat.coprime_of_dvd fun q hq hqS' hqQ' => by
    have hqS : q ∣ a + b := by change q ∣ S; rw [hS']; exact dvd_mul_of_dvd_right hqS' _
    have hqQ : q ∣ (a ^ p + b ^ p) / (a + b) := by
      change q ∣ Q; rw [hQ']; exact dvd_mul_of_dvd_right hqQ' _
    have hqp : q = p := cofactor_common_eq_prime hp hp5 hodd hb hcop hq hqS hqQ
    exact hnot_pQ' (hqp ▸ hqQ')
  obtain ⟨s, t, hs, ht, hc'_eq, hst_cop⟩ := coprime_mul_eq_pow hp.ne_zero hS'Q'_cop hS'Q'
  have hS_eq : a + b = p ^ (p - 1) * s ^ p := by change S = _; rw [hS', hs]
  have hQ_eq : (a ^ p + b ^ p) / (a + b) = p * t ^ p := by change Q = _; rw [hQ', ht]
  have hc_eq : c = p * s * t := by rw [hc', hc'_eq]; ring
  have hs1 : 1 ≤ s := by
    by_contra h0; have : s = 0 := by omega
    rw [this, zero_pow hp.ne_zero, mul_zero] at hS_eq; omega
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have ht01 : t = 0 ∨ t = 1 := by omega
    rcases ht01 with rfl | rfl
    · rw [zero_pow hp.ne_zero] at ht; rw [ht, mul_zero] at hQ'; omega
    · rw [one_pow] at ht; rw [ht, mul_one] at hQ'; omega
  have hnot_pt : ¬ p ∣ t := fun h => hnot_pQ' (ht ▸ dvd_pow h hp.ne_zero)
  have ht_primes : ∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1 := by
    intro q hq hqt
    have hqp : q ≠ p := fun h => hnot_pt (h ▸ hqt)
    have hqQ : q ∣ Q := by rw [hQ', ht]; exact dvd_mul_of_dvd_right (dvd_pow hqt hp.ne_zero) p
    exact cofactor_prime_split hp hp5 hodd hb hcop hq hqp hqQ
  have ht_mod : t % (2 * p) = 1 := mod_two_mul_prime_eq_one hp5 t (by omega) ht_primes
  have ht_ge : 2 * p + 1 ≤ t := ge_two_mul_prime_succ ht2 ht_mod
  have ht_odd : Odd t := by
    have hdiv : 2 * p * (t / (2 * p)) + 1 = t := by
      have h := Nat.div_add_mod t (2 * p); rwa [ht_mod] at h
    exact ⟨p * (t / (2 * p)), by
      calc t = 2 * p * (t / (2 * p)) + 1 := hdiv.symm
        _ = 2 * (p * (t / (2 * p))) + 1 := by ring⟩
  have hs_dvd : s ∣ a + b := by rw [hS_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self s hp.ne_zero) _
  obtain ⟨has, hbs⟩ := coprime_of_dvd_add hcop hs_dvd
  have hQ_lt : p * t ^ p < (p ^ (p - 1) * s ^ p) ^ (p - 1) := by
    have hlt := pow_add_pow_lt_add_pow ha hb p (by omega)
    have hsp : S * S ^ (p - 1) = S ^ p := by rw [← pow_succ', show p - 1 + 1 = p by omega]
    have hprod_lt : S * Q < S * S ^ (p - 1) := by rw [hmul, hsp]; exact hlt
    have h1 : Q < S ^ (p - 1) := Nat.lt_of_mul_lt_mul_left hprod_lt
    simpa only [S, Q, hS_eq, hQ_eq] using h1
  have hcheb : (p ^ (p - 1) * s ^ p) ^ (p - 1) ≤ 2 ^ (p - 1) * (p * t ^ p) := by
    have hle := chebyshev_pow a b p (by omega)
    have hsp : S * S ^ (p - 1) = S ^ p := by rw [← pow_succ', show p - 1 + 1 = p by omega]
    have hprod_le : S * S ^ (p - 1) ≤ S * (2 ^ (p - 1) * Q) := by
      calc S * S ^ (p - 1) = S ^ p := hsp
        _ ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := hle
        _ = 2 ^ (p - 1) * (S * Q) := by rw [← hmul]
        _ = S * (2 ^ (p - 1) * Q) := by ring
    have h1 : S ^ (p - 1) ≤ 2 ^ (p - 1) * Q :=
      Nat.le_of_mul_le_mul_left hprod_le (by dsimp [S]; omega)
    simpa only [S, Q, hS_eq, hQ_eq] using h1
  have hpar_full := parity_pow_p hp5 hodd hcop (s := s) ⟨p ^ (p - 1), by rw [hS_eq]; ring⟩ (by
    have hpp_odd : p ^ (p - 1) % 2 = 1 := Nat.odd_iff.mp (hodd.pow (n := p - 1))
    rw [hS_eq, Nat.mul_mod, hpp_odd, one_mul, Nat.mod_mod]
    constructor
    · intro h0
      by_contra h1'
      have hs1' : s % 2 = 1 := by omega
      have hsp1 : s ^ p % 2 = 1 := by
        rw [Nat.pow_mod, hs1', one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
      omega
    · intro hs0
      rw [Nat.pow_mod, hs0, zero_pow hp.ne_zero, Nat.zero_mod])
  have hpar : (Odd a ∧ Odd b ∧ Even s ∧ 2 ^ p ∣ a + b) ∨
      (Odd s ∧ ((Even a ∧ Odd b) ∨ (Odd a ∧ Even b))) := by
    rcases hpar_full with ⟨h1, h2, h3, h4, _⟩ | h2
    · exact Or.inl ⟨h1, h2, h3, h4⟩
    · exact Or.inr h2
  exact ⟨s, t, hs1, ht_ge, ht_odd, ht_mod, hst_cop, has, hbs, hnot_pt,
    ht_primes, hQ_lt, hcheb, hpar, hS_eq, hc_eq, hQ_eq⟩

end Helpers

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H1_R2.H1 := by
  intro h1 h2 p a b c hp hp11 ha hb _hc hab hac hbc _h2abc hpabc heq
  have hp5 : 5 ≤ p := by omega
  have hne : a ≠ b := by
    intro hEq
    subst hEq
    have ha1 : a = 1 := by simpa using hab.gcd_eq_one
    rw [ha1, one_pow] at heq
    change 2 = c ^ p at heq
    exact pow_ne_two_of_ge_five hp5 heq.symm
  have hac_lt : a < c := (Nat.pow_lt_pow_iff_left hp.ne_zero).mp
    (by have := pow_pos hb p; omega)
  have hbc_lt : b < c := (Nat.pow_lt_pow_iff_left hp.ne_zero).mp
    (by have := pow_pos ha p; omega)
  have hnot_dvd_of_cop : ∀ {u v : ℕ}, u.Coprime v → p ∣ u → ¬ p ∣ v :=
    fun {u v} huv hpu hpv => by
      have hpg : p ∣ u.gcd v := Nat.dvd_gcd hpu hpv
      rw [huv.gcd_eq_one] at hpg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  have : Fact p.Prime := ⟨hp⟩
  by_cases hpc : p ∣ c
  · have hna : ¬ p ∣ a := hnot_dvd_of_cop hac.symm hpc
    have hnb : ¬ p ∣ b := hnot_dvd_of_cop hbc.symm hpc
    have hpab : p ∣ a + b := by
      have hcp0 : ((c ^ p : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).mpr (dvd_trans hpc (dvd_pow_self c hp.ne_zero))
      have hcast := congrArg (fun n : ℕ => (n : ZMod p)) heq
      push_cast at hcast hcp0
      rw [hcp0, ZMod.pow_card, ZMod.pow_card] at hcast
      have hsum0 : ((a + b : ℕ) : ZMod p) = 0 := by push_cast; exact hcast
      exact (ZMod.natCast_eq_zero_iff (a + b) p).mp hsum0
    rcases lt_or_gt_of_ne hne with hab_lt | hba_lt
    · have hpba : p ∣ b + a := by rwa [add_comm]
      have heq' : b ^ p + a ^ p = c ^ p := by rwa [add_comm]
      obtain ⟨s, t, hs1, ht_ge, ht_odd, ht_mod, hst, hbs, has, hnt, ht_pr, hlt, hch, hpar, hS, hc_eq, hQ⟩ :=
        abel_descent_ram hp hp5 hb ha hne.symm hab.symm hpc hpba hna heq'
      exact h1 p b a c s t hp hp11 ha hab_lt hbc_lt hab.symm hbc hac hpc hpba hnb hna
        hs1 ht_ge ht_odd ht_mod hst hbs has hnt ht_pr hlt hch hpar hS hc_eq hQ
    · obtain ⟨s, t, hs1, ht_ge, ht_odd, ht_mod, hst, has, hbs, hnt, ht_pr, hlt, hch, hpar, hS, hc_eq, hQ⟩ :=
        abel_descent_ram hp hp5 ha hb hne hab hpc hpab hnb heq
      exact h1 p a b c s t hp hp11 hb hba_lt hac_lt hab hac hbc hpc hpab hna hnb
        hs1 ht_ge ht_odd ht_mod hst has hbs hnt ht_pr hlt hch hpar hS hc_eq hQ
  · have hpab_mul : p ∣ a * b := (hp.dvd_mul.mp hpabc).resolve_right hpc
    have hcase2b : ∀ {u v : ℕ}, 0 < u → 0 < v → u ≠ v → u < c →
        u.Coprime v → u.Coprime c → v.Coprime c →
        p ∣ v → u ^ p + v ^ p = c ^ p → False :=
      fun {u v} hu hv huv_ne huc huv huc_cop hvc_cop hpv heq' => by
        have hnu : ¬ p ∣ u := hnot_dvd_of_cop huv.symm hpv
        have hn_add : ¬ p ∣ u + v := fun hadd => by
          obtain ⟨k, hk⟩ := hpv
          obtain ⟨m, hm⟩ := hadd
          have hku : k ≤ m := Nat.le_of_mul_le_mul_left (show p * k ≤ p * m by omega) hp.pos
          obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hku
          rw [hz, mul_add] at hm
          exact hnu ⟨z, by omega⟩
        have hp_sub : p ∣ c - u := by
          have hvp0 : ((v ^ p : ℕ) : ZMod p) = 0 :=
            (ZMod.natCast_eq_zero_iff _ p).mpr (dvd_trans hpv (dvd_pow_self v hp.ne_zero))
          have hcast := congrArg (fun n : ℕ => (n : ZMod p)) heq'
          push_cast at hcast hvp0
          rw [hvp0, add_zero, ZMod.pow_card, ZMod.pow_card] at hcast
          have hc_eq : c = (c - u) + u := by omega
          have hcast2 := congrArg (fun n : ℕ => (n : ZMod p)) hc_eq
          push_cast at hcast2
          have hsub0 : ((c - u : ℕ) : ZMod p) = 0 := by linear_combination -hcast - hcast2
          exact (ZMod.natCast_eq_zero_iff (c - u) p).mp hsub0
        obtain ⟨s, t, hs2, ht_ge, ht_odd, ht_mod, hst, hus, hvs, hns, hnt, _hnc,
            ht_pr, hlt, hch, hpar_full, hS, hc_eq, hQ⟩ :=
          abel_descent_unram hp hp5 hu hv huv_ne huv hn_add heq'
        have hpar : (Odd u ∧ Odd v ∧ Even s ∧ 2 ^ p ∣ u + v) ∨
            (Odd s ∧ ((Even u ∧ Odd v) ∨ (Odd u ∧ Even v))) := by
          rcases hpar_full with ⟨h1', h2', h3', h4', _⟩ | h2'
          · exact Or.inl ⟨h1', h2', h3', h4'⟩
          · exact Or.inr h2'
        exact h2 p u v c s t hp hp11 hu hv huv_ne huc huv huc_cop hvc_cop hpv hnu hpc
          hn_add hp_sub hs2 ht_ge ht_odd ht_mod hst hus hvs hns hnt ht_pr hlt hch hpar hS hc_eq hQ
    rcases hp.dvd_mul.mp hpab_mul with hpa | hpb
    · exact hcase2b hb ha hne.symm hbc_lt hab.symm hbc hac hpa (by rwa [add_comm])
    · exact hcase2b ha hb hne hac_lt hab hac hbc hpb heq

end OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H1_R2_H1_R1
