import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H3.R2.H2.R1.H2.R1
-- of step BealConjecture.beal_conjecture.R3.H3.R2.H2.R1.H2
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Universal Mod-8/Mod-9/`p^2`-Adic Locks, Gauss/Quintic Norm Identities, and Small-`a` Eliminations for Ramified `(p, p, 3)`
Reduction of `BealConjecture.beal_conjecture.R3.H3.R2.H2.R1.H2`

Proves unconditionally in `main` for the ramified `(p, p, 3)` branch `u + v = p^2 * a^3`,
`(u^p + v^p)/(u + v) = p * b^3` (`p ≥ 5` prime, `0 < a`, `2*p + 1 ≤ b`):
1. **Universal mod-8 parity lock (all `p ≥ 5`):** `Even a → b % 8 = 1`.
2. **Universal mod-9 cubic-reciprocity lock (all `p ≥ 5`):** `3 ∣ a → b % 3 = 1`.
3. **Universal `p^2`-adic congruence (all `p ≥ 5`):**
   `(p : ℤ) ^ 2 ∣ (b : ℤ) ^ 3 - (v : ℤ) ^ (p - 1)`.
4. **`H1` (`p = 5`):** Exact quintic norm `4 * b^3 + 78125 * a^12 = (u^2 + v^2)^2`,
   `Even a → b % 40 = 1`, `3 ∣ a → b % 30 = 1`, `25 ∣ b^3 - v^4`, kills `a = 1, 2`
   ⇒ **`3 ≤ a`**, **`1381 ≤ b`**.
5. **`H2` (`p = 7`):** Exact Gauss norm
   `4 * b^3 = (u*v*(u - v))^2 + 7 * (7 * a^3 * (2*u^2 - 3*u*v + 2*v^2))^2` over `ℤ`,
   `Even a → b % 56 = 1`, `3 ∣ a → b % 42 = 1`, `49 ∣ b^3 - v^6`, and **`337 ≤ b`**.
6. **`H3` (`11 ≤ p`):** **`284000 ≤ b`** (`5^10 * 11^9 ≤ b^3`) + universal locks.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H2_R1

/-- `p = 5` ramified `(5, 5, 3)` branch with exact norm identity
`4 * b ^ 3 + 78125 * a ^ 12 = (u ^ 2 + v ^ 2) ^ 2`, floors `3 ≤ a` and `1381 ≤ b`,
and modular locks `Even a → b % 40 = 1`, `3 ∣ a → b % 30 = 1`, `25 ∣ b^3 - v^4`. -/
def H1 : Prop :=
  ∀ u v a b : ℕ, 0 < v → v < u → u.Coprime v →
    ¬ 5 ∣ u → ¬ 5 ∣ v → 3 ≤ a → 1381 ≤ b → Odd b → b % 10 = 1 →
    a.Coprime b → u.Coprime a → v.Coprime a → ¬ 5 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 10 ∣ q - 1) →
    b ^ 3 < 78125 * a ^ 12 → 78125 * a ^ 12 ≤ 16 * b ^ 3 →
    u + v = 25 * a ^ 3 →
    4 * b ^ 3 + 78125 * a ^ 12 = (u ^ 2 + v ^ 2) ^ 2 →
    (Even a → b % 40 = 1) →
    (3 ∣ a → b % 30 = 1) →
    (25 : ℤ) ∣ (b : ℤ) ^ 3 - (v : ℤ) ^ 4 →
    (u ^ 5 + v ^ 5) / (u + v) ≠ 5 * b ^ 3

/-- `p = 7` ramified `(7, 7, 3)` branch with exact Gauss norm identity
`4 * b^3 = (u*v*(u - v))^2 + 7 * (7 * a^3 * (2*u^2 - 3*u*v + 2*v^2))^2`,
floor `337 ≤ b`, and modular locks `Even a → b % 56 = 1`, `3 ∣ a → b % 42 = 1`, `49 ∣ b^3 - v^6`. -/
def H2 : Prop :=
  ∀ u v a b : ℕ, 0 < v → v < u → u.Coprime v →
    ¬ 7 ∣ u → ¬ 7 ∣ v → 0 < a → 337 ≤ b → Odd b → b % 14 = 1 →
    a.Coprime b → u.Coprime a → v.Coprime a → ¬ 7 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 14 ∣ q - 1) →
    b ^ 3 < 7 ^ 11 * a ^ 18 → 7 ^ 11 * a ^ 18 ≤ 64 * b ^ 3 →
    u + v = 49 * a ^ 3 →
    4 * (b : ℤ) ^ 3 =
      ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2 +
      7 * (7 * (a : ℤ) ^ 3 * (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 →
    (Even a → b % 56 = 1) →
    (3 ∣ a → b % 42 = 1) →
    (49 : ℤ) ∣ (b : ℤ) ^ 3 - (v : ℤ) ^ 6 →
    (u ^ 7 + v ^ 7) / (u + v) ≠ 7 * b ^ 3

/-- `11 ≤ p` ramified `(p, p, 3)` branch with floor `284000 ≤ b`,
universal mod-8 lock `Even a → b % 8 = 1`, universal mod-9 lock `3 ∣ a → b % 3 = 1`,
and `p^2`-adic congruence `(p : ℤ) ^ 2 ∣ (b : ℤ) ^ 3 - (v : ℤ) ^ (p - 1)`. -/
def H3 : Prop :=
  ∀ p u v a b : ℕ, p.Prime → 11 ≤ p → 0 < v → v < u → u.Coprime v →
    ¬ p ∣ u → ¬ p ∣ v → 0 < a → 2 * p + 1 ≤ b → 284000 ≤ b → Odd b → b % (2 * p) = 1 →
    a.Coprime b → u.Coprime a → v.Coprime a → ¬ p ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) →
    p * b ^ 3 < (p ^ 2 * a ^ 3) ^ (p - 1) →
    (p ^ 2 * a ^ 3) ^ (p - 1) ≤ 2 ^ (p - 1) * (p * b ^ 3) →
    u + v = p ^ 2 * a ^ 3 →
    (Even a → b % 8 = 1) →
    (3 ∣ a → b % 3 = 1) →
    (p : ℤ) ^ 2 ∣ (b : ℤ) ^ 3 - (v : ℤ) ^ (p - 1) →
    (u ^ p + v ^ p) / (u + v) ≠ p * b ^ 3

section Helpers

private theorem alt_phi_mul_add (u v : ℕ) {p : ℕ} (hpodd : Odd p) :
    ((u : ℤ) + (v : ℤ)) * (∑ k ∈ Finset.range p, (u : ℤ) ^ k * (-(v : ℤ)) ^ (p - 1 - k)) =
    (u : ℤ) ^ p + (v : ℤ) ^ p := by
  have hp1 : 1 ≤ p := by obtain ⟨m, rfl⟩ := hpodd; omega
  have hgen : ∀ n : ℕ, 1 ≤ n →
      ((u : ℤ) + (v : ℤ)) * (∑ k ∈ Finset.range n, (u : ℤ) ^ k * (-(v : ℤ)) ^ (n - 1 - k)) =
      (u : ℤ) ^ n - (-(v : ℤ)) ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero,
          mul_one, pow_one]
        ring
      · have ih' := ih (by omega)
        have hstep : (∑ k ∈ Finset.range (m + 1), (u : ℤ) ^ k * (-(v : ℤ)) ^ (m - k)) =
            (-(v : ℤ)) * (∑ k ∈ Finset.range m, (u : ℤ) ^ k * (-(v : ℤ)) ^ (m - 1 - k)) +
            (u : ℤ) ^ m := by
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          have hkm : k < m := Finset.mem_range.mp hk
          rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ]
          ring
        rw [show m + 1 - 1 = m by omega, hstep]
        linear_combination (-(v : ℤ)) * ih'
  have h1 := hgen p hp1
  rw [hpodd.neg_pow] at h1
  linear_combination h1

private theorem cofactor_zmod_eq {p u v m : ℕ} (hpodd : Odd p) (huv_pos : 0 < u + v)
    (hm : m ∣ u + v) :
    (((u ^ p + v ^ p) / (u + v) : ℕ) : ZMod m) = (p : ZMod m) * (v : ZMod m) ^ (p - 1) := by
  have hmul_nat : (u + v) * ((u ^ p + v ^ p) / (u + v)) = u ^ p + v ^ p :=
    Nat.mul_div_cancel' (hpodd.nat_add_dvd_pow_add_pow u v)
  have hQ_int : (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) =
      ∑ k ∈ Finset.range p, (u : ℤ) ^ k * (-(v : ℤ)) ^ (p - 1 - k) := by
    apply mul_left_cancel₀ (by omega : ((u : ℤ) + (v : ℤ)) ≠ 0)
    have hmul_int : ((u : ℤ) + (v : ℤ)) * (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) =
        (u : ℤ) ^ p + (v : ℤ) ^ p := by
      have hcast : ((u + v : ℕ) : ℤ) * (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) =
          ((u ^ p + v ^ p : ℕ) : ℤ) := by exact_mod_cast hmul_nat
      push_cast at hcast
      exact hcast
    rw [hmul_int, alt_phi_mul_add u v hpodd]
  have hQ_Z : (((u ^ p + v ^ p) / (u + v) : ℕ) : ZMod m) =
      ∑ k ∈ Finset.range p, (u : ZMod m) ^ k * (-(v : ZMod m)) ^ (p - 1 - k) := by
    have h := congrArg (Int.castRingHom (ZMod m)) hQ_int
    simp only [map_natCast, map_sum, map_mul, map_pow, map_neg] at h
    exact h
  have huvZ : (u : ZMod m) = -(v : ZMod m) := by
    have h0 : ((u + v : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff (u + v) m).mpr hm
    push_cast at h0
    linear_combination h0
  have hneg_even : (-(v : ZMod m)) ^ (p - 1) = (v : ZMod m) ^ (p - 1) := by
    obtain ⟨k, hk⟩ := hpodd
    rw [show p - 1 = 2 * k by omega, pow_mul, pow_mul,
      show (-(v : ZMod m)) ^ 2 = (v : ZMod m) ^ 2 by ring]
  rw [hQ_Z]
  have hcongr : (∑ k ∈ Finset.range p, (u : ZMod m) ^ k * (-(v : ZMod m)) ^ (p - 1 - k)) =
      ∑ _k ∈ Finset.range p, (v : ZMod m) ^ (p - 1) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkp : k < p := Finset.mem_range.mp hk
    rw [huvZ, ← pow_add, show k + (p - 1 - k) = p - 1 by omega, hneg_even]
  rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem cofactor_p2_congr {p u v a b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hpodd : Odd p)
    (hv_pos : 0 < v) (hS : u + v = p ^ 2 * a ^ 3)
    (hQ : (u ^ p + v ^ p) / (u + v) = p * b ^ 3) :
    (p : ℤ) ^ 2 ∣ (b : ℤ) ^ 3 - (v : ℤ) ^ (p - 1) := by
  set d : ℤ := (u : ℤ) + (v : ℤ)
  have hd_ne : d ≠ 0 := by dsimp only [d]; omega
  have hu_eq : (u : ℤ) = d + (-(v : ℤ)) := by dsimp only [d]; ring
  have hbin : (u : ℤ) ^ p =
      ∑ r ∈ Finset.range (p + 1), d ^ r * (-(v : ℤ)) ^ (p - r) * (p.choose r : ℤ) := by
    rw [hu_eq]; exact add_pow d (-(v : ℤ)) p
  have hpeel1 : (u : ℤ) ^ p + (v : ℤ) ^ p =
      ∑ r ∈ Finset.range p, d ^ (r + 1) * (-(v : ℤ)) ^ (p - (r + 1)) * (p.choose (r + 1) : ℤ) := by
    rw [hbin, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right,
      Nat.cast_one, mul_one, hpodd.neg_pow]
    ring
  have hnv_even : (-(v : ℤ)) ^ (p - 1) = (v : ℤ) ^ (p - 1) := by
    obtain ⟨k, hk⟩ := hpodd
    rw [show p - 1 = 2 * k by omega, pow_mul, pow_mul,
      show (-(v : ℤ)) ^ 2 = (v : ℤ) ^ 2 by ring]
  have hpeel2 :
      (∑ r ∈ Finset.range p, d ^ (r + 1) * (-(v : ℤ)) ^ (p - (r + 1)) * (p.choose (r + 1) : ℤ)) =
      (∑ r ∈ Finset.range (p - 1), d ^ (r + 2) * (-(v : ℤ)) ^ (p - (r + 2)) * (p.choose (r + 2) : ℤ)) +
      d * ((p : ℤ) * (v : ℤ) ^ (p - 1)) := by
    have hrg : Finset.range p = Finset.range ((p - 1) + 1) := by congr 1; omega
    rw [hrg, Finset.sum_range_succ', pow_one, Nat.choose_one_right, hnv_even]
    ring
  set T : ℤ := ∑ r ∈ Finset.range (p - 1), d ^ r * (-(v : ℤ)) ^ (p - (r + 2)) * (p.choose (r + 2) : ℤ)
  have htail :
      (∑ r ∈ Finset.range (p - 1), d ^ (r + 2) * (-(v : ℤ)) ^ (p - (r + 2)) * (p.choose (r + 2) : ℤ)) =
      d * (d * T) := by
    dsimp only [T]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [show r + 2 = r + 1 + 1 by omega, pow_succ, pow_succ]
    ring
  have hmul_nat : (u + v) * (p * b ^ 3) = u ^ p + v ^ p := by
    rw [← hQ]; exact Nat.mul_div_cancel' (hpodd.nat_add_dvd_pow_add_pow u v)
  have hmul_int : d * ((p : ℤ) * (b : ℤ) ^ 3) = (u : ℤ) ^ p + (v : ℤ) ^ p := by
    dsimp only [d]; exact_mod_cast hmul_nat
  have hQ_eq : (p : ℤ) * (b : ℤ) ^ 3 = (p : ℤ) * (v : ℤ) ^ (p - 1) + d * T := by
    apply mul_left_cancel₀ hd_ne
    rw [hmul_int, hpeel1, hpeel2, htail]
    ring
  have hp2_d : (p : ℤ) ^ 2 ∣ d := ⟨(a : ℤ) ^ 3, by dsimp only [d]; exact_mod_cast hS⟩
  have hp_d : (p : ℤ) ∣ d := dvd_trans (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)) hp2_d
  have hp_T : (p : ℤ) ∣ T := by
    apply Finset.dvd_sum
    intro r hr
    have hr_lt : r < p - 1 := Finset.mem_range.mp hr
    by_cases hlast : r + 2 < p
    · exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (hp.dvd_choose_self (by omega) hlast)) _
    · have hr_pos : 1 ≤ r := by omega
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hp_d (Nat.ne_of_gt hr_pos)) _) _
  obtain ⟨k1, hk1⟩ := hp2_d
  obtain ⟨k2, hk2⟩ := hp_T
  refine ⟨k1 * k2, ?_⟩
  apply mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0)
  rw [hk1, hk2] at hQ_eq
  linear_combination hQ_eq

private theorem even_a_mod8 {p u v a b : ℕ} (hpodd : Odd p) (hv_pos : 0 < v)
    (hva : v.Coprime a) (hb_odd : Odd b) (hS : u + v = p ^ 2 * a ^ 3)
    (hQ : (u ^ p + v ^ p) / (u + v) = p * b ^ 3) (hae : Even a) : b % 8 = 1 := by
  obtain ⟨k, hk⟩ := hae
  have h8 : 8 ∣ u + v := ⟨p ^ 2 * k ^ 3, by rw [hS, hk]; ring⟩
  have hv_odd : Odd v := by
    by_contra hne
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hne
    have h2g : 2 ∣ v.gcd a := Nat.dvd_gcd ⟨m, by omega⟩ ⟨k, by omega⟩
    rw [hva.gcd_eq_one] at h2g; omega
  have hZ := cofactor_zmod_eq (m := 8) hpodd (by omega) h8
  rw [hQ, Nat.cast_mul, Nat.cast_pow] at hZ
  have hv2 : (v : ZMod 8) ^ 2 = 1 := by
    rw [← ZMod.natCast_mod v 8]
    have hvm : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 := by
      obtain ⟨m, hm⟩ := hv_odd; omega
    rcases hvm with h | h | h | h <;> rw [h] <;> decide
  have hvp : (v : ZMod 8) ^ (p - 1) = 1 := by
    obtain ⟨m, hm⟩ := hpodd
    rw [show p - 1 = 2 * m by omega, pow_mul, hv2, one_pow]
  have hb3 : (b : ZMod 8) ^ 3 = (b : ZMod 8) := by
    rw [← ZMod.natCast_mod b 8]
    have hbm : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by
      obtain ⟨m, hm⟩ := hb_odd; omega
    rcases hbm with h | h | h | h <;> rw [h] <;> decide
  rw [hvp, mul_one, hb3, ← ZMod.natCast_mod p 8, ← ZMod.natCast_mod b 8] at hZ
  have hpm : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    obtain ⟨m, hm⟩ := hpodd; omega
  have hbm : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by
    obtain ⟨m, hm⟩ := hb_odd; omega
  rcases hbm with hb1 | hb | hb | hb
  · exact hb1
  · exfalso; rcases hpm with hp8 | hp8 | hp8 | hp8 <;> rw [hp8, hb] at hZ <;> exact absurd hZ (by decide)
  · exfalso; rcases hpm with hp8 | hp8 | hp8 | hp8 <;> rw [hp8, hb] at hZ <;> exact absurd hZ (by decide)
  · exfalso; rcases hpm with hp8 | hp8 | hp8 | hp8 <;> rw [hp8, hb] at hZ <;> exact absurd hZ (by decide)

private theorem zmod9_even_pow_mem {x : ZMod 9} (hx : x = 1 ∨ x = 4 ∨ x = 7) :
    ∀ k : ℕ, x ^ k = 1 ∨ x ^ k = 4 ∨ x ^ k = 7 := by
  intro k
  induction k with
  | zero => left; simp
  | succ m ih =>
    rw [pow_succ]
    rcases ih with hm | hm | hm <;> rcases hx with h | h | h <;> rw [hm, h] <;> decide

private theorem dvd3_a_mod9 {p u v a b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hv_pos : 0 < v)
    (hab : a.Coprime b) (hva : v.Coprime a) (hS : u + v = p ^ 2 * a ^ 3)
    (hQ : (u ^ p + v ^ p) / (u + v) = p * b ^ 3) (h3a : 3 ∣ a) : b % 3 = 1 := by
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨ka, hka⟩ := h3a
  have h9 : 9 ∣ u + v := ⟨3 * p ^ 2 * ka ^ 3, by rw [hS, hka]; ring⟩
  have hnot3v : ¬ 3 ∣ v := fun h3v => by
    have h3g : 3 ∣ v.gcd a := Nat.dvd_gcd h3v ⟨ka, hka⟩
    rw [hva.gcd_eq_one] at h3g; omega
  have hnot3b : ¬ 3 ∣ b := fun h3b => by
    have h3g : 3 ∣ a.gcd b := Nat.dvd_gcd ⟨ka, hka⟩ h3b
    rw [hab.gcd_eq_one] at h3g; omega
  have hnot3p : ¬ 3 ∣ p := fun h3p => by
    rcases (Nat.dvd_prime hp).mp h3p with h1 | h3 <;> omega
  have hZ := cofactor_zmod_eq (m := 9) hpodd (by omega) h9
  rw [hQ, Nat.cast_mul, Nat.cast_pow] at hZ
  have hv2_mem : (v : ZMod 9) ^ 2 = 1 ∨ (v : ZMod 9) ^ 2 = 4 ∨ (v : ZMod 9) ^ 2 = 7 := by
    rw [← ZMod.natCast_mod v 9]
    have hvm : v % 9 = 1 ∨ v % 9 = 2 ∨ v % 9 = 4 ∨ v % 9 = 5 ∨ v % 9 = 7 ∨ v % 9 = 8 := by omega
    rcases hvm with h | h | h | h | h | h <;> rw [h] <;> decide
  have hvp_mem : (v : ZMod 9) ^ (p - 1) = 1 ∨ (v : ZMod 9) ^ (p - 1) = 4 ∨
      (v : ZMod 9) ^ (p - 1) = 7 := by
    obtain ⟨m, hm⟩ := hpodd
    rw [show p - 1 = 2 * m by omega, pow_mul]
    exact zmod9_even_pow_mem hv2_mem m
  have hb3_cases : (b % 3 = 1 ∧ (b : ZMod 9) ^ 3 = 1) ∨ (b % 3 = 2 ∧ (b : ZMod 9) ^ 3 = 8) := by
    have hbm : b % 9 = 1 ∨ b % 9 = 2 ∨ b % 9 = 4 ∨ b % 9 = 5 ∨ b % 9 = 7 ∨ b % 9 = 8 := by omega
    rcases hbm with h | h | h | h | h | h
    · left; refine ⟨by omega, ?_⟩; rw [← ZMod.natCast_mod b 9, h]; decide
    · right; refine ⟨by omega, ?_⟩; rw [← ZMod.natCast_mod b 9, h]; decide
    · left; refine ⟨by omega, ?_⟩; rw [← ZMod.natCast_mod b 9, h]; decide
    · right; refine ⟨by omega, ?_⟩; rw [← ZMod.natCast_mod b 9, h]; decide
    · left; refine ⟨by omega, ?_⟩; rw [← ZMod.natCast_mod b 9, h]; decide
    · right; refine ⟨by omega, ?_⟩; rw [← ZMod.natCast_mod b 9, h]; decide
  rcases hb3_cases with ⟨hb1, _⟩ | ⟨_, hb8⟩
  · exact hb1
  · exfalso
    rw [hb8, ← ZMod.natCast_mod p 9] at hZ
    have hpm : p % 9 = 1 ∨ p % 9 = 2 ∨ p % 9 = 4 ∨ p % 9 = 5 ∨ p % 9 = 7 ∨ p % 9 = 8 := by omega
    rcases hpm with hp9 | hp9 | hp9 | hp9 | hp9 | hp9 <;>
      rcases hvp_mem with hv | hv | hv <;> rw [hp9, hv] at hZ <;> exact absurd hZ (by decide)

private theorem not_sq_between {k r m : ℕ} (hk : k = m ^ 2)
    (hlo : r ^ 2 < k) (hhi : k < (r + 1) ^ 2) : False := by
  rcases le_or_gt m r with hle | hgt
  · have : m ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  · have : (r + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hgt 2
    omega

private theorem kill_p5_small_a {u v a b : ℕ} (ha_pos : 0 < a) (ha_lt : a < 3)
    (hb10 : b % 10 = 1) (hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → 10 ∣ q - 1)
    (hb_lt : b ^ 3 < 78125 * a ^ 12) (hcheb : 78125 * a ^ 12 ≤ 16 * b ^ 3)
    (hnorm : 4 * b ^ 3 + 78125 * a ^ 12 = (u ^ 2 + v ^ 2) ^ 2)
    (hmod40 : Even a → b % 40 = 1) : False := by
  interval_cases a
  · have hb17 : 17 ≤ b := by
      by_contra hlt
      have : b ^ 3 ≤ 16 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      norm_num at hcheb this; omega
    have hb42 : b ≤ 42 := by
      by_contra hgt
      have : 43 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (by omega) 3
      norm_num at hb_lt this; omega
    have hb_cases : b = 21 ∨ b = 31 ∨ b = 41 := by omega
    rcases hb_cases with rfl | rfl | rfl
    · exact absurd (hb_primes 3 (by decide) (by decide)) (by decide)
    · exact not_sq_between hnorm (r := 444) (by norm_num) (by norm_num)
    · exact not_sq_between hnorm (r := 594) (by norm_num) (by norm_num)
  · have h40 : b % 40 = 1 := hmod40 ⟨1, rfl⟩
    have hb272 : 272 ≤ b := by
      by_contra hlt
      have : b ^ 3 ≤ 271 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      norm_num at hcheb this; omega
    have hb683 : b ≤ 683 := by
      by_contra hgt
      have : 684 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (by omega) 3
      norm_num at hb_lt this; omega
    have hb_cases : b = 281 ∨ b = 321 ∨ b = 361 ∨ b = 401 ∨ b = 441 ∨ b = 481 ∨
        b = 521 ∨ b = 561 ∨ b = 601 ∨ b = 641 ∨ b = 681 := by omega
    rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_sq_between hnorm (r := 20217) (by norm_num) (by norm_num)
    · exact absurd (hb_primes 3 (by decide) (by decide)) (by decide)
    · exact absurd (hb_primes 19 (by decide) (by decide)) (by decide)
    · exact not_sq_between hnorm (r := 24040) (by norm_num) (by norm_num)
    · exact absurd (hb_primes 3 (by decide) (by decide)) (by decide)
    · exact absurd (hb_primes 13 (by decide) (by decide)) (by decide)
    · exact not_sq_between hnorm (r := 29760) (by norm_num) (by norm_num)
    · exact absurd (hb_primes 3 (by decide) (by decide)) (by decide)
    · exact not_sq_between hnorm (r := 34472) (by norm_num) (by norm_num)
    · exact not_sq_between hnorm (r := 37060) (by norm_num) (by norm_num)
    · exact absurd (hb_primes 3 (by decide) (by decide)) (by decide)

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1.H2 := by
  intro h1 h2 h3 p u v a b hp hp5 hv hvu hcop ha_pos hb_ge hb_odd hb_mod
    hab hua hva hnot_pu hnot_pv hnot_pb hb_primes hb_lt3 hcheb _hpar hS hQ
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hmod8 : Even a → b % 8 = 1 := even_a_mod8 hpodd hv hva hb_odd hS hQ
  have hmod9 : 3 ∣ a → b % 3 = 1 := dvd3_a_mod9 hp hp5 hv hab hva hS hQ
  have hp2 : (p : ℤ) ^ 2 ∣ (b : ℤ) ^ 3 - (v : ℤ) ^ (p - 1) :=
    cofactor_p2_congr hp hp5 hpodd hv hS hQ
  have hp_cases : p = 5 ∨ p = 7 ∨ 11 ≤ p := by
    by_cases h11 : 11 ≤ p
    · exact Or.inr (Or.inr h11)
    · interval_cases p
      · exact Or.inl rfl
      · exfalso; exact absurd hp (by decide)
      · exact Or.inr (Or.inl rfl)
      · exfalso; exact absurd hp (by decide)
      · exfalso; exact absurd hp (by decide)
      · exfalso; exact absurd hp (by decide)
  rcases hp_cases with rfl | rfl | hp11
  · have hb_lt5 : b ^ 3 < 78125 * a ^ 12 := by
      have h1' : 5 * b ^ 3 < 5 * (78125 * a ^ 12) := by
        simpa only [show (5 ^ 2 * a ^ 3) ^ (5 - 1) = 5 * (78125 * a ^ 12) by ring] using hb_lt3
      exact Nat.lt_of_mul_lt_mul_left h1'
    have hcheb5 : 78125 * a ^ 12 ≤ 16 * b ^ 3 := by
      have h1' : 5 * (78125 * a ^ 12) ≤ 5 * (16 * b ^ 3) := by
        simpa only [show (5 ^ 2 * a ^ 3) ^ (5 - 1) = 5 * (78125 * a ^ 12) by ring,
          show 2 ^ (5 - 1) * (5 * b ^ 3) = 5 * (16 * b ^ 3) by ring] using hcheb
      exact Nat.le_of_mul_le_mul_left h1' (by decide)
    have hS5 : u + v = 25 * a ^ 3 := by simpa only [show (5 : ℕ) ^ 2 = 25 by decide] using hS
    have hmul5 : (u + v) * (5 * b ^ 3) = u ^ 5 + v ^ 5 := by
      rw [← hQ]
      exact Nat.mul_div_cancel' (hpodd.nat_add_dvd_pow_add_pow u v)
    have hnorm5 : 4 * b ^ 3 + 78125 * a ^ 12 = (u ^ 2 + v ^ 2) ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 5 * (u + v))
      calc 5 * (u + v) * (4 * b ^ 3 + 78125 * a ^ 12)
          = 4 * ((u + v) * (5 * b ^ 3)) + (u + v) * (25 * a ^ 3) ^ 4 := by ring
        _ = 4 * (u ^ 5 + v ^ 5) + (u + v) * (u + v) ^ 4 := by rw [hmul5, hS5]
        _ = 5 * (u + v) * (u ^ 2 + v ^ 2) ^ 2 := by ring
    have hmod40 : Even a → b % 40 = 1 := fun hae => by
      have h8 := hmod8 hae; omega
    have hmod30 : 3 ∣ a → b % 30 = 1 := fun h3a => by
      have h3 := hmod9 h3a; omega
    have ha3 : 3 ≤ a := by
      by_contra ha_lt
      exact kill_p5_small_a ha_pos (by omega) hb_mod hb_primes hb_lt5 hcheb5 hnorm5 hmod40
    have hb1381 : 1381 ≤ b := by
      have h3pow : 3 ^ 12 ≤ a ^ 12 := Nat.pow_le_pow_left ha3 12
      have hb1375 : 1375 ≤ b := by
        by_contra hlt
        have : b ^ 3 ≤ 1374 ^ 3 := Nat.pow_le_pow_left (by omega) 3
        norm_num at h3pow this; omega
      omega
    have hp2_5 : (25 : ℤ) ∣ (b : ℤ) ^ 3 - (v : ℤ) ^ 4 := by
      simpa only [show ((5 : ℕ) : ℤ) ^ 2 = (25 : ℤ) by norm_num] using hp2
    exact h1 u v a b hv hvu hcop hnot_pu hnot_pv ha3 hb1381 hb_odd hb_mod hab hua hva hnot_pb
      hb_primes hb_lt5 hcheb5 hS5 hnorm5 hmod40 hmod30 hp2_5 hQ
  · have hb_lt7 : b ^ 3 < 7 ^ 11 * a ^ 18 := by
      have h1' : 7 * b ^ 3 < 7 * (7 ^ 11 * a ^ 18) := by
        simpa only [show (7 ^ 2 * a ^ 3) ^ (7 - 1) = 7 * (7 ^ 11 * a ^ 18) by ring] using hb_lt3
      exact Nat.lt_of_mul_lt_mul_left h1'
    have hcheb7 : 7 ^ 11 * a ^ 18 ≤ 64 * b ^ 3 := by
      have h1' : 7 * (7 ^ 11 * a ^ 18) ≤ 7 * (64 * b ^ 3) := by
        simpa only [show (7 ^ 2 * a ^ 3) ^ (7 - 1) = 7 * (7 ^ 11 * a ^ 18) by ring,
          show 2 ^ (7 - 1) * (7 * b ^ 3) = 7 * (64 * b ^ 3) by ring] using hcheb
      exact Nat.le_of_mul_le_mul_left h1' (by decide)
    have hS7 : u + v = 49 * a ^ 3 := by simpa only [show (7 : ℕ) ^ 2 = 49 by decide] using hS
    have hmod56 : Even a → b % 56 = 1 := fun hae => by
      have h8 := hmod8 hae; omega
    have hmod42 : 3 ∣ a → b % 42 = 1 := fun h3a => by
      have h3 := hmod9 h3a; omega
    have hb337 : 337 ≤ b := by
      have ha18 : 0 < a ^ 18 := pow_pos ha_pos 18
      have hb314 : 314 ≤ b := by
        by_contra hlt
        have : b ^ 3 ≤ 313 ^ 3 := Nat.pow_le_pow_left (by omega) 3
        have h711 : 7 ^ 11 ≤ 64 * b ^ 3 := le_trans (Nat.le_mul_of_pos_right _ ha18) hcheb7
        norm_num at h711 this; omega
      have hb323 : 323 ≤ b := by omega
      by_cases h323 : b = 323
      · subst h323
        exact absurd (hb_primes 17 (by decide) (by decide)) (by decide)
      · omega
    have hmul7 : (u + v) * (7 * b ^ 3) = u ^ 7 + v ^ 7 := by
      rw [← hQ]
      exact Nat.mul_div_cancel' (hpodd.nat_add_dvd_pow_add_pow u v)
    have hmul7Z : ((u : ℤ) + (v : ℤ)) * (7 * (b : ℤ) ^ 3) = (u : ℤ) ^ 7 + (v : ℤ) ^ 7 := by
      exact_mod_cast hmul7
    have hSZ : (u : ℤ) + (v : ℤ) = 49 * (a : ℤ) ^ 3 := by exact_mod_cast hS7
    have hgauss7 : 4 * (b : ℤ) ^ 3 =
        ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2 +
        7 * (7 * (a : ℤ) ^ 3 * (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 := by
      apply mul_left_cancel₀ (by omega : 7 * ((u : ℤ) + (v : ℤ)) ≠ 0)
      calc 7 * ((u : ℤ) + (v : ℤ)) * (4 * (b : ℤ) ^ 3)
          = 4 * (((u : ℤ) + (v : ℤ)) * (7 * (b : ℤ) ^ 3)) := by ring
        _ = 4 * ((u : ℤ) ^ 7 + (v : ℤ) ^ 7) := by rw [hmul7Z]
        _ = ((u : ℤ) + (v : ℤ)) * ((((u : ℤ) + (v : ℤ)) *
              (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 +
              7 * ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2) := by ring
        _ = 7 * ((u : ℤ) + (v : ℤ)) * (((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2 +
              7 * (7 * (a : ℤ) ^ 3 * (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2) := by
          rw [hSZ]; ring
    have hp2_7 : (49 : ℤ) ∣ (b : ℤ) ^ 3 - (v : ℤ) ^ 6 := by
      simpa only [show ((7 : ℕ) : ℤ) ^ 2 = (49 : ℤ) by norm_num] using hp2
    exact h2 u v a b hv hvu hcop hnot_pu hnot_pv ha_pos hb337 hb_odd hb_mod hab hua hva hnot_pb
      hb_primes hb_lt7 hcheb7 hS7 hgauss7 hmod56 hmod42 hp2_7 hQ
  · have hb284000 : 284000 ≤ b := by
      have ha3_pos : 0 < a ^ 3 := pow_pos ha_pos 3
      have hp2_le : (p ^ 2) ^ (p - 1) ≤ (p ^ 2 * a ^ 3) ^ (p - 1) :=
        Nat.pow_le_pow_left (Nat.le_mul_of_pos_right (p ^ 2) ha3_pos) (p - 1)
      have hp_sq_split : (p ^ 2) ^ (p - 1) = p ^ (p - 1) * p ^ (p - 1) := by
        rw [sq, mul_pow]
      have h10_le : 2 ^ (p - 1) * 5 ^ (p - 1) ≤ p ^ (p - 1) := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left (by omega : 2 * 5 ≤ p) (p - 1)
      have h11_le : p * 11 ^ 9 ≤ p ^ (p - 1) := by
        have hpeq : p ^ (p - 1) = p * p ^ (p - 2) := by
          rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
        rw [hpeq]
        exact Nat.mul_le_mul_left p
          (le_trans (Nat.pow_le_pow_right (by decide : 0 < 11) (by omega : 9 ≤ p - 2))
            (Nat.pow_le_pow_left hp11 (p - 2)))
      have hprod_le : (2 ^ (p - 1) * p) * (5 ^ (p - 1) * 11 ^ 9) ≤ (2 ^ (p - 1) * p) * b ^ 3 := by
        calc (2 ^ (p - 1) * p) * (5 ^ (p - 1) * 11 ^ 9)
            = (2 ^ (p - 1) * 5 ^ (p - 1)) * (p * 11 ^ 9) := by ring
          _ ≤ p ^ (p - 1) * p ^ (p - 1) := Nat.mul_le_mul h10_le h11_le
          _ = (p ^ 2) ^ (p - 1) := hp_sq_split.symm
          _ ≤ (p ^ 2 * a ^ 3) ^ (p - 1) := hp2_le
          _ ≤ 2 ^ (p - 1) * (p * b ^ 3) := hcheb
          _ = (2 ^ (p - 1) * p) * b ^ 3 := by ring
      have h511_le : 5 ^ 10 * 11 ^ 9 ≤ b ^ 3 := by
        have hstep := Nat.le_of_mul_le_mul_left hprod_le
          (Nat.mul_pos (pow_pos (by decide : 0 < 2) (p - 1)) hp.pos)
        exact le_trans (Nat.mul_le_mul_right (11 ^ 9)
          (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 10 ≤ p - 1))) hstep
      by_contra hlt
      have : b ^ 3 ≤ 283999 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      norm_num at h511_le this; omega
    exact h3 p u v a b hp hp11 hv hvu hcop hnot_pu hnot_pv ha_pos hb_ge hb284000 hb_odd hb_mod
      hab hua hva hnot_pb hb_primes hb_lt3 hcheb hS hmod8 hmod9 hp2 hQ

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H2_R1
