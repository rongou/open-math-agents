import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H3.R2.H2.R1.H3.R1
-- of step BealConjecture.beal_conjecture.R3.H3.R2.H2.R1.H3
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Universal Mod-16 Kill (`Even a → p % 16 = 1`), Mod-9 Lock, Gauss/Quintic Norm Identities, and Small-`a` Eliminations for Unramified `(p, p, 4)`
Reduction of `BealConjecture.beal_conjecture.R3.H3.R2.H2.R1.H3`

Proves unconditionally in `main` for the unramified `(p, p, 4)` branch `u + v = a^4`,
`(u^p + v^p)/(u + v) = b^4` (`p ≥ 5` prime, `2 ≤ a`, `2*p + 1 ≤ b`):
1. **Universal mod-16 kill of `Even a` (all `p ≥ 5`):**
   Whenever `Even a`, `16 ∣ u + v` forces `1 ≡ b^4 ≡ p * v^(p-1) (mod 16)` with `v^(p-1) ∈ {1, 9}`,
   forcing **`p % 16 = 1`**! This unconditionally kills `Even a` for `p = 5`, `p = 7`, and every
   prime `p % 16 ≠ 1`.
2. **Universal mod-9 lock on `3 ∣ a` (all `p ≥ 5`):**
   Whenever `3 ∣ a`, `9 ∣ u + v` forces `b^4 ≡ p * v^(p-1) (mod 9)` with `b^4, v^(p-1) ∈ {1, 4, 7}`,
   forcing **`p % 3 = 1`** (unconditionally killing `3 ∣ a` for `p = 5` and every `p % 3 = 2`!)
   and **`b^4 % 9 = p % 9`**.
3. **`H1` (`p = 5`):** Unconditional `Odd a` and `¬ 3 ∣ a` (with `¬ 5 ∣ a`) give **`7 ≤ a`**
   and **`1201 ≤ b`**, sharpened 2-way mod-16 dichotomy, and exact quintic norm
   **`4 * b^4 + a^16 = 5 * (u^2 + v^2)^2`**.
4. **`H2` (`p = 7`):** Unconditional `Odd a`, 4-pair elimination of `a = 3` (`(80,1),(65,16),(64,17),(49,32)`)
   ⇒ **`5 ≤ a`** and **`5531 ≤ b`**, mod-9 lock `3 ∣ a → b % 9 = 2 ∨ b % 9 = 7`, sharpened 2-way
   mod-16 dichotomy, and exact Gauss norm
   **`4 * b^4 = (a^4 * (2*u^2 - 3*u*v + 2*v^2))^2 + 7 * (u*v*(u - v))^2`** over `ℤ`.
5. **`H3` (`11 ≤ p`):** **`182 ≤ b`** (`8^(p-1) ≤ b^4`) + universal mod-16 kill & mod-9 lock.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H3_R1

/-- `p = 5` unramified `(5, 5, 4)` branch with unconditional `Odd a`, `¬ 3 ∣ a`,
floors `7 ≤ a` and `1201 ≤ b`, 2-way mod-16 lock, and exact quintic norm
`4 * b ^ 4 + a ^ 16 = 5 * (u ^ 2 + v ^ 2) ^ 2`. -/
def H1 : Prop :=
  ∀ u v a b : ℕ, 0 < v → v < u → u.Coprime v →
    7 ≤ a → Odd a → 1201 ≤ b → Odd b → b % 10 = 1 →
    a.Coprime b → u.Coprime a → v.Coprime a → ¬ 3 ∣ a → ¬ 5 ∣ a → ¬ 5 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 10 ∣ q - 1) →
    b < a ^ 4 → a ^ 16 ≤ 16 * b ^ 4 →
    ((Even u ∧ Odd v ∧ 16 ∣ u ∧ v % 16 = 1) ∨
     (Odd u ∧ Even v ∧ 16 ∣ v ∧ u % 16 = 1)) →
    u + v = a ^ 4 →
    4 * b ^ 4 + a ^ 16 = 5 * (u ^ 2 + v ^ 2) ^ 2 →
    (u ^ 5 + v ^ 5) / (u + v) ≠ b ^ 4

/-- `p = 7` unramified `(7, 7, 4)` branch with unconditional `Odd a`, floors `5 ≤ a`
and `5531 ≤ b`, 2-way mod-16 lock, mod-9 lock `3 ∣ a → b % 9 = 2 ∨ b % 9 = 7`,
and exact Gauss norm identity over `ℤ`. -/
def H2 : Prop :=
  ∀ u v a b : ℕ, 0 < v → v < u → u.Coprime v →
    5 ≤ a → Odd a → 5531 ≤ b → Odd b → b % 14 = 1 →
    a.Coprime b → u.Coprime a → v.Coprime a → ¬ 7 ∣ a → ¬ 7 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 14 ∣ q - 1) →
    b < a ^ 6 → a ^ 24 ≤ 64 * b ^ 4 →
    ((Even u ∧ Odd v ∧ 16 ∣ u ∧ v % 16 = 1) ∨
     (Odd u ∧ Even v ∧ 16 ∣ v ∧ u % 16 = 1)) →
    u + v = a ^ 4 →
    4 * (b : ℤ) ^ 4 =
      ((a : ℤ) ^ 4 * (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 +
      7 * ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2 →
    (3 ∣ a → b % 9 = 2 ∨ b % 9 = 7) →
    (u ^ 7 + v ^ 7) / (u + v) ≠ b ^ 4

/-- `11 ≤ p` unramified `(p, p, 4)` branch with floor `182 ≤ b`, universal mod-16
kill `Even a → p % 16 = 1`, and universal mod-9 lock `3 ∣ a → p % 3 = 1 ∧ b^4 % 9 = p % 9`. -/
def H3 : Prop :=
  ∀ p u v a b : ℕ, p.Prime → 11 ≤ p → 0 < v → v < u → u.Coprime v →
    2 ≤ a → 2 * p + 1 ≤ b → 182 ≤ b → Odd b → b % (2 * p) = 1 →
    a.Coprime b → u.Coprime a → v.Coprime a → ¬ p ∣ a → ¬ p ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) →
    b < a ^ (p - 1) → (a ^ (p - 1)) ^ 4 ≤ 2 ^ (p - 1) * b ^ 4 →
    ((Odd u ∧ Odd v ∧ Even a ∧ 16 ∣ u + v) ∨
     (Even u ∧ Odd v ∧ Odd a ∧ 16 ∣ u ∧ v % 16 = 1) ∨
     (Odd u ∧ Even v ∧ Odd a ∧ 16 ∣ v ∧ u % 16 = 1)) →
    u + v = a ^ 4 →
    (Even a → p % 16 = 1) →
    (3 ∣ a → p % 3 = 1 ∧ b ^ 4 % 9 = p % 9) →
    (u ^ p + v ^ p) / (u + v) ≠ b ^ 4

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

private theorem zmod16_pow_19 {x : ZMod 16} (hx : x = 1 ∨ x = 9) :
    ∀ k : ℕ, x ^ k = 1 ∨ x ^ k = 9 := by
  intro k
  induction k with
  | zero => left; simp
  | succ m ih =>
    rw [pow_succ]
    rcases ih with hm | hm <;> rcases hx with h | h <;> rw [hm, h] <;> decide

private theorem even_a_mod16_kill {p u v a b : ℕ} (hpodd : Odd p) (hv_pos : 0 < v)
    (hva : v.Coprime a) (hb_odd : Odd b) (hS : u + v = a ^ 4)
    (hQ : (u ^ p + v ^ p) / (u + v) = b ^ 4) (hae : Even a) : p % 16 = 1 := by
  obtain ⟨k, hk⟩ := hae
  have h16 : 16 ∣ u + v := ⟨k ^ 4, by rw [hS, hk]; ring⟩
  have hv_odd : Odd v := by
    by_contra hne
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hne
    have h2g : 2 ∣ v.gcd a := Nat.dvd_gcd ⟨m, by omega⟩ ⟨k, by omega⟩
    rw [hva.gcd_eq_one] at h2g; omega
  have hZ := cofactor_zmod_eq (m := 16) hpodd (by omega) h16
  rw [hQ, Nat.cast_pow] at hZ
  have hb4 : (b : ZMod 16) ^ 4 = 1 := by
    rw [← ZMod.natCast_mod b 16]
    have hbm : b % 16 = 1 ∨ b % 16 = 3 ∨ b % 16 = 5 ∨ b % 16 = 7 ∨
        b % 16 = 9 ∨ b % 16 = 11 ∨ b % 16 = 13 ∨ b % 16 = 15 := by
      obtain ⟨m, hm⟩ := hb_odd; omega
    rcases hbm with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  have hv2_mem : (v : ZMod 16) ^ 2 = 1 ∨ (v : ZMod 16) ^ 2 = 9 := by
    rw [← ZMod.natCast_mod v 16]
    have hvm : v % 16 = 1 ∨ v % 16 = 3 ∨ v % 16 = 5 ∨ v % 16 = 7 ∨
        v % 16 = 9 ∨ v % 16 = 11 ∨ v % 16 = 13 ∨ v % 16 = 15 := by
      obtain ⟨m, hm⟩ := hv_odd; omega
    rcases hvm with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  have hv4 : (v : ZMod 16) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    rcases hv2_mem with h | h <;> rw [h] <;> decide
  have hvp_mem : (v : ZMod 16) ^ (p - 1) = 1 ∨ (v : ZMod 16) ^ (p - 1) = 9 := by
    obtain ⟨m, hm⟩ := hpodd
    rw [show p - 1 = 2 * m by omega, pow_mul]
    exact zmod16_pow_19 hv2_mem m
  rw [hb4, ← ZMod.natCast_mod p 16] at hZ
  have hpm : p % 16 = 1 ∨ p % 16 = 3 ∨ p % 16 = 5 ∨ p % 16 = 7 ∨
      p % 16 = 9 ∨ p % 16 = 11 ∨ p % 16 = 13 ∨ p % 16 = 15 := by
    obtain ⟨m, hm⟩ := hpodd; omega
  rcases hpm with hp1 | hp3 | hp5 | hp7 | hp9 | hp11 | hp13 | hp15
  · exact hp1
  · exfalso; rcases hvp_mem with hv | hv <;> rw [hp3, hv] at hZ <;> exact absurd hZ (by decide)
  · exfalso; rcases hvp_mem with hv | hv <;> rw [hp5, hv] at hZ <;> exact absurd hZ (by decide)
  · exfalso; rcases hvp_mem with hv | hv <;> rw [hp7, hv] at hZ <;> exact absurd hZ (by decide)
  · exfalso
    have hvp1 : (v : ZMod 16) ^ (p - 1) = 1 := by
      have h4 : p - 1 = 4 * ((p - 1) / 4) := by omega
      rw [h4, pow_mul, hv4, one_pow]
    rw [hp9, hvp1] at hZ; exact absurd hZ (by decide)
  · exfalso; rcases hvp_mem with hv | hv <;> rw [hp11, hv] at hZ <;> exact absurd hZ (by decide)
  · exfalso; rcases hvp_mem with hv | hv <;> rw [hp13, hv] at hZ <;> exact absurd hZ (by decide)
  · exfalso; rcases hvp_mem with hv | hv <;> rw [hp15, hv] at hZ <;> exact absurd hZ (by decide)

private theorem zmod9_even_pow_mem {x : ZMod 9} (hx : x = 1 ∨ x = 4 ∨ x = 7) :
    ∀ k : ℕ, x ^ k = 1 ∨ x ^ k = 4 ∨ x ^ k = 7 := by
  intro k
  induction k with
  | zero => left; simp
  | succ m ih =>
    rw [pow_succ]
    rcases ih with hm | hm | hm <;> rcases hx with h | h | h <;> rw [hm, h] <;> decide

private theorem dvd3_a_mod9 {p u v a b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hv_pos : 0 < v)
    (hab : a.Coprime b) (hva : v.Coprime a) (hS : u + v = a ^ 4)
    (hQ : (u ^ p + v ^ p) / (u + v) = b ^ 4) (h3a : 3 ∣ a) :
    p % 3 = 1 ∧ b ^ 4 % 9 = p % 9 := by
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨ka, hka⟩ := h3a
  have h9 : 9 ∣ u + v := ⟨9 * ka ^ 4, by rw [hS, hka]; ring⟩
  have hnot3v : ¬ 3 ∣ v := fun h3v => by
    have h3g : 3 ∣ v.gcd a := Nat.dvd_gcd h3v ⟨ka, hka⟩
    rw [hva.gcd_eq_one] at h3g; omega
  have hnot3b : ¬ 3 ∣ b := fun h3b => by
    have h3g : 3 ∣ a.gcd b := Nat.dvd_gcd ⟨ka, hka⟩ h3b
    rw [hab.gcd_eq_one] at h3g; omega
  have hnot3p : ¬ 3 ∣ p := fun h3p => by
    rcases (Nat.dvd_prime hp).mp h3p with h1 | h3 <;> omega
  have hZ := cofactor_zmod_eq (m := 9) hpodd (by omega) h9
  rw [hQ, Nat.cast_pow] at hZ
  have hv2_mem : (v : ZMod 9) ^ 2 = 1 ∨ (v : ZMod 9) ^ 2 = 4 ∨ (v : ZMod 9) ^ 2 = 7 := by
    rw [← ZMod.natCast_mod v 9]
    have hvm : v % 9 = 1 ∨ v % 9 = 2 ∨ v % 9 = 4 ∨ v % 9 = 5 ∨ v % 9 = 7 ∨ v % 9 = 8 := by omega
    rcases hvm with h | h | h | h | h | h <;> rw [h] <;> decide
  have hv6 : (v : ZMod 9) ^ 6 = 1 := by
    rw [← ZMod.natCast_mod v 9]
    have hvm : v % 9 = 1 ∨ v % 9 = 2 ∨ v % 9 = 4 ∨ v % 9 = 5 ∨ v % 9 = 7 ∨ v % 9 = 8 := by omega
    rcases hvm with h | h | h | h | h | h <;> rw [h] <;> decide
  have hvp_mem : (v : ZMod 9) ^ (p - 1) = 1 ∨ (v : ZMod 9) ^ (p - 1) = 4 ∨
      (v : ZMod 9) ^ (p - 1) = 7 := by
    obtain ⟨m, hm⟩ := hpodd
    rw [show p - 1 = 2 * m by omega, pow_mul]
    exact zmod9_even_pow_mem hv2_mem m
  have hb4_mem : (b : ZMod 9) ^ 4 = 1 ∨ (b : ZMod 9) ^ 4 = 4 ∨ (b : ZMod 9) ^ 4 = 7 := by
    rw [← ZMod.natCast_mod b 9]
    have hbm : b % 9 = 1 ∨ b % 9 = 2 ∨ b % 9 = 4 ∨ b % 9 = 5 ∨ b % 9 = 7 ∨ b % 9 = 8 := by omega
    rcases hbm with h | h | h | h | h | h <;> rw [h] <;> decide
  have hp31 : p % 3 = 1 := by
    by_contra hne
    have hpm : p % 9 = 2 ∨ p % 9 = 5 ∨ p % 9 = 8 := by omega
    rw [← ZMod.natCast_mod p 9] at hZ
    rcases hb4_mem with hb | hb | hb <;> rcases hpm with hp9 | hp9 | hp9 <;>
      rcases hvp_mem with hv | hv | hv <;> rw [hb, hp9, hv] at hZ <;> exact absurd hZ (by decide)
  have hvp1 : (v : ZMod 9) ^ (p - 1) = 1 := by
    obtain ⟨m, hm⟩ := hpodd
    have h6 : p - 1 = 6 * (m / 3) := by omega
    rw [h6, pow_mul, hv6, one_pow]
  rw [hvp1, mul_one, ← Nat.cast_pow] at hZ
  have hval := congrArg ZMod.val hZ
  exact ⟨hp31, by simpa only [ZMod.val_natCast] using hval⟩

private theorem not_pow4_between {k r m : ℕ} (hk : k = m ^ 4)
    (hlo : r ^ 4 < k) (hhi : k < (r + 1) ^ 4) : False := by
  rcases le_or_gt m r with hle | hgt
  · have : m ^ 4 ≤ r ^ 4 := Nat.pow_le_pow_left hle 4
    omega
  · have : (r + 1) ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hgt 4
    omega

private theorem kill_p7_a3 {u v b : ℕ} (hv : 0 < v) (hvu : v < u) (hcop : u.Coprime v)
    (hpar : (Even u ∧ Odd v ∧ 16 ∣ u ∧ v % 16 = 1) ∨
      (Odd u ∧ Even v ∧ 16 ∣ v ∧ u % 16 = 1))
    (hS : u + v = 3 ^ 4) (hQ : (u ^ 7 + v ^ 7) / (u + v) = b ^ 4) : False := by
  have hS81 : u + v = 81 := by norm_num at hS; exact hS
  rcases hpar with ⟨_, _, h16u, _⟩ | ⟨_, _, h16v, _⟩
  · obtain ⟨k, hk⟩ := h16u
    have hu_cases : u = 48 ∨ u = 64 ∨ u = 80 := by omega
    rcases hu_cases with rfl | rfl | rfl
    · have hv33 : v = 33 := by omega
      subst hv33
      have h3g : 3 ∣ Nat.gcd 48 33 := Nat.dvd_gcd (by decide) (by decide)
      rw [hcop.gcd_eq_one] at h3g; omega
    · have hv17 : v = 17 := by omega
      subst hv17
      exact not_pow4_between hQ (r := 482) (by norm_num) (by norm_num)
    · have hv1 : v = 1 := by omega
      subst hv1
      exact not_pow4_between hQ (r := 713) (by norm_num) (by norm_num)
  · obtain ⟨k, hk⟩ := h16v
    have hv_cases : v = 16 ∨ v = 32 := by omega
    rcases hv_cases with rfl | rfl
    · have hu65 : u = 65 := by omega
      subst hu65
      exact not_pow4_between hQ (r := 496) (by norm_num) (by norm_num)
    · have hu49 : u = 49 := by omega
      subst hu49
      exact not_pow4_between hQ (r := 306) (by norm_num) (by norm_num)

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1.H3 := by
  intro h1 h2 h3 p u v a b hp hp5 hv hvu hcop ha2 hb_ge hb_odd hb_mod
    hab hua hva hnot_pa hnot_pb hb_primes hb_lt hcheb hpar hS hQ
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hmod16 : Even a → p % 16 = 1 := even_a_mod16_kill hpodd hv hva hb_odd hS hQ
  have hmod9 : 3 ∣ a → p % 3 = 1 ∧ b ^ 4 % 9 = p % 9 := dvd3_a_mod9 hp hp5 hv hab hva hS hQ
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
  · have ha_odd : Odd a := by
      by_contra hne
      have h16 := hmod16 (Nat.not_odd_iff_even.mp hne)
      omega
    have hnot3a : ¬ 3 ∣ a := fun h3a => by
      have h3 := (hmod9 h3a).1; omega
    have hpar2 : (Even u ∧ Odd v ∧ 16 ∣ u ∧ v % 16 = 1) ∨
        (Odd u ∧ Even v ∧ 16 ∣ v ∧ u % 16 = 1) := by
      rcases hpar with ⟨_, _, hae, _⟩ | h2'
      · exfalso; obtain ⟨k, hk⟩ := hae; obtain ⟨m, hm⟩ := ha_odd; omega
      · rcases h2' with ⟨hu, hv', _, h16u, hv1⟩ | ⟨hu, hv', _, h16v, hu1⟩
        · exact Or.inl ⟨hu, hv', h16u, hv1⟩
        · exact Or.inr ⟨hu, hv', h16v, hu1⟩
    have ha7 : 7 ≤ a := by
      obtain ⟨k, hk⟩ := ha_odd
      have h3ne : a ≠ 3 := fun h => hnot3a (by rw [h])
      have h5ne : a ≠ 5 := fun h => hnot_pa (by rw [h])
      omega
    have hcheb5 : a ^ 16 ≤ 16 * b ^ 4 := by
      simpa only [show (a ^ (5 - 1)) ^ 4 = a ^ 16 by ring,
        show (2 : ℕ) ^ (5 - 1) = 16 by decide] using hcheb
    have hb1201 : 1201 ≤ b := by
      have h7pow : 7 ^ 16 ≤ a ^ 16 := Nat.pow_le_pow_left ha7 16
      by_contra hlt
      have : b ^ 4 ≤ 1200 ^ 4 := Nat.pow_le_pow_left (by omega) 4
      norm_num at h7pow this; omega
    have hmul5 : (u + v) * b ^ 4 = u ^ 5 + v ^ 5 := by
      rw [← hQ]
      exact Nat.mul_div_cancel' (hpodd.nat_add_dvd_pow_add_pow u v)
    have hnorm5 : 4 * b ^ 4 + a ^ 16 = 5 * (u ^ 2 + v ^ 2) ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < u + v)
      calc (u + v) * (4 * b ^ 4 + a ^ 16)
          = 4 * ((u + v) * b ^ 4) + (u + v) * (a ^ 4) ^ 4 := by ring
        _ = 4 * (u ^ 5 + v ^ 5) + (u + v) * (u + v) ^ 4 := by rw [hmul5, hS]
        _ = (u + v) * (5 * (u ^ 2 + v ^ 2) ^ 2) := by ring
    exact h1 u v a b hv hvu hcop ha7 ha_odd hb1201 hb_odd hb_mod hab hua hva hnot3a hnot_pa hnot_pb
      hb_primes hb_lt hcheb5 hpar2 hS hnorm5 hQ
  · have ha_odd : Odd a := by
      by_contra hne
      have h16 := hmod16 (Nat.not_odd_iff_even.mp hne)
      omega
    have hpar2 : (Even u ∧ Odd v ∧ 16 ∣ u ∧ v % 16 = 1) ∨
        (Odd u ∧ Even v ∧ 16 ∣ v ∧ u % 16 = 1) := by
      rcases hpar with ⟨_, _, hae, _⟩ | h2'
      · exfalso; obtain ⟨k, hk⟩ := hae; obtain ⟨m, hm⟩ := ha_odd; omega
      · rcases h2' with ⟨hu, hv', _, h16u, hv1⟩ | ⟨hu, hv', _, h16v, hu1⟩
        · exact Or.inl ⟨hu, hv', h16u, hv1⟩
        · exact Or.inr ⟨hu, hv', h16v, hu1⟩
    have ha5 : 5 ≤ a := by
      obtain ⟨k, hk⟩ := ha_odd
      by_cases ha3 : a = 3
      · subst ha3; exfalso; exact kill_p7_a3 hv hvu hcop hpar2 hS hQ
      · omega
    have hcheb7 : a ^ 24 ≤ 64 * b ^ 4 := by
      simpa only [show (a ^ (7 - 1)) ^ 4 = a ^ 24 by ring,
        show (2 : ℕ) ^ (7 - 1) = 64 by decide] using hcheb
    have hb5531 : 5531 ≤ b := by
      have h5pow : 5 ^ 24 ≤ a ^ 24 := Nat.pow_le_pow_left ha5 24
      have hb5525 : 5525 ≤ b := by
        by_contra hlt
        have : b ^ 4 ≤ 5524 ^ 4 := Nat.pow_le_pow_left (by omega) 4
        norm_num at h5pow this; omega
      omega
    have hmul7 : (u + v) * b ^ 4 = u ^ 7 + v ^ 7 := by
      rw [← hQ]
      exact Nat.mul_div_cancel' (hpodd.nat_add_dvd_pow_add_pow u v)
    have hmul7Z : ((u : ℤ) + (v : ℤ)) * (b : ℤ) ^ 4 = (u : ℤ) ^ 7 + (v : ℤ) ^ 7 := by
      exact_mod_cast hmul7
    have hSZ : (u : ℤ) + (v : ℤ) = (a : ℤ) ^ 4 := by exact_mod_cast hS
    have hgauss7 : 4 * (b : ℤ) ^ 4 =
        ((a : ℤ) ^ 4 * (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 +
        7 * ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2 := by
      apply mul_left_cancel₀ (by omega : ((u : ℤ) + (v : ℤ)) ≠ 0)
      calc ((u : ℤ) + (v : ℤ)) * (4 * (b : ℤ) ^ 4)
          = 4 * (((u : ℤ) + (v : ℤ)) * (b : ℤ) ^ 4) := by ring
        _ = 4 * ((u : ℤ) ^ 7 + (v : ℤ) ^ 7) := by rw [hmul7Z]
        _ = ((u : ℤ) + (v : ℤ)) * ((((u : ℤ) + (v : ℤ)) *
              (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 +
              7 * ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2) := by ring
        _ = ((u : ℤ) + (v : ℤ)) * (((a : ℤ) ^ 4 *
              (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 +
              7 * ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2) := by rw [hSZ]
    have hmod9_7 : 3 ∣ a → b % 9 = 2 ∨ b % 9 = 7 := fun h3a => by
      have hb4 := (hmod9 h3a).2
      have hbm : b % 9 = 0 ∨ b % 9 = 1 ∨ b % 9 = 2 ∨ b % 9 = 3 ∨ b % 9 = 4 ∨
          b % 9 = 5 ∨ b % 9 = 6 ∨ b % 9 = 7 ∨ b % 9 = 8 := by omega
      have hpow : (b % 9) ^ 4 % 9 = 7 := by rw [← Nat.pow_mod]; exact hb4
      rcases hbm with h | h | h | h | h | h | h | h | h
      · rw [h] at hpow; norm_num at hpow
      · rw [h] at hpow; norm_num at hpow
      · exact Or.inl h
      · rw [h] at hpow; norm_num at hpow
      · rw [h] at hpow; norm_num at hpow
      · rw [h] at hpow; norm_num at hpow
      · rw [h] at hpow; norm_num at hpow
      · exact Or.inr h
      · rw [h] at hpow; norm_num at hpow
    exact h2 u v a b hv hvu hcop ha5 ha_odd hb5531 hb_odd hb_mod hab hua hva hnot_pa hnot_pb
      hb_primes hb_lt hcheb7 hpar2 hS hgauss7 hmod9_7 hQ
  · have hb182 : 182 ≤ b := by
      have h2a : (2 ^ (p - 1)) ^ 4 ≤ (a ^ (p - 1)) ^ 4 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left ha2 (p - 1)) 4
      have hsplit : (2 ^ (p - 1)) ^ 4 = 2 ^ (p - 1) * 8 ^ (p - 1) := by
        rw [← pow_mul, Nat.mul_comm (p - 1) 4, pow_mul, show (2 : ℕ) ^ 4 = 2 * 8 by decide, mul_pow]
      have h8le : 8 ^ (p - 1) ≤ b ^ 4 :=
        Nat.le_of_mul_le_mul_left (by rw [← hsplit]; exact le_trans h2a hcheb)
          (pow_pos (by decide : 0 < 2) (p - 1))
      have h810 : 8 ^ 10 ≤ 8 ^ (p - 1) := Nat.pow_le_pow_right (by decide : 0 < 8) (by omega)
      by_contra hlt
      have : b ^ 4 ≤ 181 ^ 4 := Nat.pow_le_pow_left (by omega) 4
      norm_num at h810 this; omega
    exact h3 p u v a b hp hp11 hv hvu hcop ha2 hb_ge hb182 hb_odd hb_mod
      hab hua hva hnot_pa hnot_pb hb_primes hb_lt hcheb hpar hS hmod16 hmod9 hQ

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H3_R1
