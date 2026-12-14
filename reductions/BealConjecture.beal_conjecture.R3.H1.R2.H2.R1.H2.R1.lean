import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H1.R2.H2.R1.H2.R1
-- of step BealConjecture.beal_conjecture.R3.H1.R2.H2.R1.H2
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Cubic Barlow–Abel Descent + Mod-4 Even-`b` Kill, `(3, 4, 5)` Small-Base Kills, and Mod-9/27/32 Locks for `(3, 4, r)`
Reduction of `BealConjecture.beal_conjecture.R3.H1.R2.H2.R1.H2`

Proves universal mod-9 and mod-27 congruence locks across all odd prime `r`
(`3 ∣ c → a % 3 = 2 ∧ (b % 9 = 1 ∨ b % 9 = 8) ∧ 27 ∣ a^3 + b^4`, `3 ∣ b → 81 ∣ b^4 ∧ a^3 % 27 = c^r % 27`,
`3 ∣ a → 27 ∣ a^3 ∧ b^4 % 27 = c^r % 27`), then splits `(3, 4, r)` into three sharp walls (`H1`–`H3`):
1. **`H1` (`r = 3`: `a^3 + b^4 ≠ (u * t^12)^3`):**
   Factors `c^3 - a^3 = (c - a) * (c^2 + c*a + a^2) = b^4` (`Odd (c^2 + c*a + a^2)`), proves
   the **unconditional mod-4 kill `Even b → 3 ∣ b`** (since `16 ∣ c - a` forces
   `c^2 + c*a + a^2 ≡ 3 ≢ 1 ≡ y^4 (mod 4)`), upgrades `Even b` to `6 ∣ b ∧ 432 ∣ c - a ∧ a % 16 = c % 16`,
   proves `7 ≤ b`, `14 ≤ c`, universal mod-6 prime-factor law on `y` (`7 ≤ y`), and full
   Barlow–Abel unramified (`Odd b`, `3*(c+a)^2 + x^8 = 4*y^4`, plus mod-9 lock when `3 ∤ a*c`)
   vs ramified (`3 ∣ b`, `21 ≤ b`, `58 ≤ c`, `(c+a)^2 + 243*x^8 = 4*y^4`) descent.
2. **`H2` (`r = 5`: `a^3 + b^4 ≠ (u * t^12)^5`):**
   Unconditionally eliminates `u * t^12 ∈ {2, 3, 4, 5, 6}` (**`7 ≤ u * t^12`**), proves exact
   mod-5 (`¬ 5 ∣ b → (a^3 + 1) % 5 = c % 5`, `5 ∣ b → a^3 % 5 = c % 5 ∧ 625 ∣ c^5 - a^3`),
   mod-9 (`3 ∣ b → c % 9 = 1 ∨ c % 9 = 8`), mod-27, and mod-32 (`Even c → 32 ∣ a^3 + b^4 ∧ 15 ≤ a`) locks.
3. **`H3` (`7 ≤ r`: `a^3 + b^4 ≠ (u * t^12)^r`):**
   Proves universal mod-9 / mod-27 locks and upgrades `Even c` to `128 ∣ a^3 + b^4 ∧ 15 ≤ a ∧
   3376 ≤ c^r ∧ (c = 2 → 13 ≤ r)`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H2_R1

/-- `(3, 4, 3)` branch (`a^3 + b^4 ≠ (u * t^12)^3`) with full cubic Barlow–Abel descent,
unconditional mod-4 kill `Even b → 3 ∣ b ∧ 6 ∣ b ∧ 432 ∣ c - a`, `7 ≤ b`, `14 ≤ c`, universal
mod-6 prime law (`7 ≤ y`), and exact unramified/ramified quartic norm equations. -/
def H1 : Prop :=
  ∀ a b u t x y : ℕ, 0 < a → 0 < b → 0 < u → 0 < t → 0 < x → 0 < y →
    a < u * t ^ 12 → 7 ≤ b → 14 ≤ u * t ^ 12 →
    a.Coprime b → a.Coprime (u * t ^ 12) → b.Coprime (u * t ^ 12) →
    (∀ v : ℕ, 1 < v → ¬ v ^ 12 ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ 12)) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ 12)) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ 12))) →
    (Even a → (u * t ^ 12) % 8 = 1) →
    (Even b → 3 ∣ b ∧ 6 ∣ b ∧ 432 ∣ u * t ^ 12 - a ∧ a % 16 = (u * t ^ 12) % 16) →
    (Even (u * t ^ 12) → a % 8 = 7) →
    (3 ∣ u * t ^ 12 → a % 3 = 2 ∧ (b % 9 = 1 ∨ b % 9 = 8) ∧ 27 ∣ a ^ 3 + b ^ 4) →
    (3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ 4 % 27 = (u * t ^ 12) ^ 3 % 27) →
    x.Coprime y → Odd y → ¬ 3 ∣ y → 7 ≤ y →
    (∀ q : ℕ, q.Prime → q ∣ y → q % 6 = 1) → y % 6 = 1 →
    ((¬ 3 ∣ b ∧ Odd b ∧ Odd x ∧ b = x * y ∧ u * t ^ 12 - a = x ^ 4 ∧
        (u * t ^ 12) ^ 2 + (u * t ^ 12) * a + a ^ 2 = y ^ 4 ∧
        3 * (u * t ^ 12 + a) ^ 2 + x ^ 8 = 4 * y ^ 4 ∧
        (¬ 3 ∣ a → ¬ 3 ∣ u * t ^ 12 → a % 3 = 1 ∧ (u * t ^ 12) % 3 = 2 ∧
          (b % 9 = 2 ∨ b % 9 = 7))) ∨
      (3 ∣ b ∧ 21 ≤ b ∧ 58 ≤ u * t ^ 12 ∧ b = 3 * x * y ∧
        u * t ^ 12 - a = 27 * x ^ 4 ∧
        (u * t ^ 12) ^ 2 + (u * t ^ 12) * a + a ^ 2 = 3 * y ^ 4 ∧
        (u * t ^ 12 + a) ^ 2 + 243 * x ^ 8 = 4 * y ^ 4 ∧
        (Even b → 2 ∣ x))) →
    a ^ 3 + b ^ 4 ≠ (u * t ^ 12) ^ 3

/-- `(3, 4, 5)` branch (`a^3 + b^4 ≠ (u * t^12)^5`) with `7 ≤ u * t^12`, exact mod-5, mod-9,
mod-27, and mod-32 congruence locks. -/
def H2 : Prop :=
  ∀ a b u t : ℕ, 0 < a → 0 < b → 0 < u → 0 < t →
    a.Coprime b → a.Coprime (u * t ^ 12) → b.Coprime (u * t ^ 12) →
    7 ≤ u * t ^ 12 → 2 ≤ max a b → (∀ v : ℕ, 1 < v → ¬ v ^ 12 ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ 12)) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ 12)) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ 12))) →
    (Even a → (u * t ^ 12) % 8 = 1) →
    (Even b → a % 8 = (u * t ^ 12) % 8 ∧ a ^ 3 % 16 = (u * t ^ 12) ^ 5 % 16) →
    (Even (u * t ^ 12) → a % 16 = 15 ∧ 15 ≤ a ∧ 32 ∣ a ^ 3 + b ^ 4) →
    (3 ∣ u * t ^ 12 → a % 3 = 2 ∧ (b % 9 = 1 ∨ b % 9 = 8) ∧ 27 ∣ a ^ 3 + b ^ 4) →
    (3 ∣ b → 81 ∣ b ^ 4 ∧ a ^ 3 % 27 = (u * t ^ 12) ^ 5 % 27 ∧
      ((u * t ^ 12) % 9 = 1 ∨ (u * t ^ 12) % 9 = 8)) →
    (3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ 4 % 27 = (u * t ^ 12) ^ 5 % 27) →
    (¬ 5 ∣ b → (a ^ 3 + 1) % 5 = (u * t ^ 12) % 5) →
    (5 ∣ b → a ^ 3 % 5 = (u * t ^ 12) % 5 ∧ 625 ∣ (u * t ^ 12) ^ 5 - a ^ 3) →
    (5 ∣ u * t ^ 12 → 3125 ∣ a ^ 3 + b ^ 4) →
    a ^ 3 + b ^ 4 ≠ (u * t ^ 12) ^ 5

/-- `(3, 4, r)` branch for odd prime `7 ≤ r` with universal mod-9 / mod-27 locks and sharp even-`c`
upgrades (`128 ∣ a^3 + b^4`, `15 ≤ a`, `3376 ≤ c^r`, `c = 2 → 13 ≤ r`). -/
def H3 : Prop :=
  ∀ a b u t r : ℕ, 0 < a → 0 < b → 0 < u → 0 < t →
    r.Prime → Odd r → 7 ≤ r →
    a.Coprime b → a.Coprime (u * t ^ 12) → b.Coprime (u * t ^ 12) →
    2 ≤ u * t ^ 12 → 2 ≤ max a b → (∀ v : ℕ, 1 < v → ¬ v ^ 12 ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ 12)) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ 12)) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ 12))) →
    (Even a → (u * t ^ 12) % 8 = 1) →
    (Even b → a % 8 = (u * t ^ 12) % 8 ∧ a ^ 3 % 16 = (u * t ^ 12) ^ r % 16) →
    (Even (u * t ^ 12) → a % 16 = 15 ∧ 15 ≤ a ∧ 128 ∣ a ^ 3 + b ^ 4 ∧
      3376 ≤ (u * t ^ 12) ^ r ∧ (u * t ^ 12 = 2 → 13 ≤ r)) →
    (3 ∣ u * t ^ 12 → a % 3 = 2 ∧ (b % 9 = 1 ∨ b % 9 = 8) ∧ 27 ∣ a ^ 3 + b ^ 4) →
    (3 ∣ b → 81 ∣ b ^ 4 ∧ a ^ 3 % 27 = (u * t ^ 12) ^ r % 27) →
    (3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ 4 % 27 = (u * t ^ 12) ^ r % 27) →
    a ^ 3 + b ^ 4 ≠ (u * t ^ 12) ^ r

section Helpers

private theorem coprime_mul_eq_pow4 {a b c : ℕ} (hcop : a.Coprime b)
    (hmul : a * b = c ^ 4) : ∃ x y : ℕ, a = x ^ 4 ∧ b = y ^ 4 := by
  obtain ⟨x, hx⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm b a).trans hmul)
  exact ⟨x, y, hx, hy⟩

private theorem mod_eq_one_of_prime_dvd_mod_eq_one {m : ℕ} (hm : 2 ≤ m) :
    ∀ v : ℕ, 0 < v → (∀ q : ℕ, q.Prime → q ∣ v → q % m = 1) → v % m = 1 := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv hpr
    by_cases hv1 : v = 1
    · rw [hv1]; exact Nat.mod_eq_of_lt (by omega)
    · set q := v.minFac
      have hqp : q.Prime := Nat.minFac_prime hv1
      have hqv : q ∣ v := Nat.minFac_dvd v
      obtain ⟨d, hd⟩ := hqv
      have hd_pos : 0 < d := by
        by_contra h0; have : d = 0 := by omega
        rw [this, mul_zero] at hd; omega
      have hd_lt : d < v := by
        have hq2 : 2 ≤ q := hqp.two_le
        nlinarith only [hd, hd_pos, hq2]
      have hq1 : q % m = 1 := hpr q hqp ⟨d, hd⟩
      have hd1 : d % m = 1 :=
        ih d hd_lt hd_pos (fun l hl hld => hpr l hl (dvd_trans hld ⟨q, by rw [hd, mul_comm]⟩))
      rw [hd, Nat.mul_mod, hq1, hd1, mul_one]
      exact Nat.mod_eq_of_lt (by omega)

private theorem lb_of_gt_one_mod {m v : ℕ} (_hm : 2 ≤ m) (hv1 : 1 < v) (hvmod : v % m = 1) :
    m + 1 ≤ v := by
  have hdiv : m * (v / m) + v % m = v := Nat.div_add_mod v m
  rw [hvmod] at hdiv
  have hq : 1 ≤ v / m := by
    by_contra h0
    have hz : v / m = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
    rw [hz, mul_zero, zero_add] at hdiv
    omega
  nlinarith only [hdiv, hq]

private theorem mod9_dvd3_c {a b c r : ℕ} (hr3 : 3 ≤ r)
    (hac : a.Coprime c) (hbc : b.Coprime c) (h3c : 3 ∣ c) (heq : a ^ 3 + b ^ 4 = c ^ r) :
    a % 3 = 2 ∧ (b % 9 = 1 ∨ b % 9 = 8) ∧ 27 ∣ a ^ 3 + b ^ 4 := by
  have h27 : 27 ∣ a ^ 3 + b ^ 4 := by
    rw [heq]
    exact dvd_trans (pow_dvd_pow 3 hr3) (pow_dvd_pow_of_dvd h3c r)
  have h9 : 9 ∣ a ^ 3 + b ^ 4 := dvd_trans (by decide : 9 ∣ 27) h27
  have h3na : ¬ 3 ∣ a := fun h => (by decide : ¬ 3 ∣ 1) (hac.gcd_eq_one ▸ Nat.dvd_gcd h h3c)
  have h3nb : ¬ 3 ∣ b := fun h => (by decide : ¬ 3 ∣ 1) (hbc.gcd_eq_one ▸ Nat.dvd_gcd h h3c)
  have hZ : (a : ZMod 9) ^ 3 + (b : ZMod 9) ^ 4 = 0 := by
    have h0 := (ZMod.natCast_eq_zero_iff (a ^ 3 + b ^ 4) 9).mpr h9
    simpa only [Nat.cast_add, Nat.cast_pow] using h0
  have hlock := (by decide : ∀ x y : ZMod 9, x.val % 3 ≠ 0 → y.val % 3 ≠ 0 →
      x ^ 3 + y ^ 4 = 0 → x.val % 3 = 2 ∧ (y.val = 1 ∨ y.val = 8)) a b
    (by rw [ZMod.val_natCast]; omega) (by rw [ZMod.val_natCast]; omega) hZ
  rw [ZMod.val_natCast, ZMod.val_natCast] at hlock
  exact ⟨by omega, by omega, h27⟩

private theorem mod27_dvd3_b {a b c r : ℕ} (h3b : 3 ∣ b) (heq : a ^ 3 + b ^ 4 = c ^ r) :
    81 ∣ b ^ 4 ∧ a ^ 3 % 27 = c ^ r % 27 := by
  have h81 : 81 ∣ b ^ 4 := dvd_trans (by decide : 81 ∣ 3 ^ 4) (pow_dvd_pow_of_dvd h3b 4)
  have h27 : 27 ∣ b ^ 4 := dvd_trans (by decide : 27 ∣ 81) h81
  have hmod : a ^ 3 % 27 = c ^ r % 27 := by
    have h := congrArg (· % 27) heq
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h27, add_zero, Nat.mod_mod] at h
    exact h
  exact ⟨h81, hmod⟩

private theorem mod27_dvd3_a {a b c r : ℕ} (h3a : 3 ∣ a) (heq : a ^ 3 + b ^ 4 = c ^ r) :
    27 ∣ a ^ 3 ∧ b ^ 4 % 27 = c ^ r % 27 := by
  have h27 : 27 ∣ a ^ 3 := dvd_trans (by decide : 27 ∣ 3 ^ 3) (pow_dvd_pow_of_dvd h3a 3)
  have hmod : b ^ 4 % 27 = c ^ r % 27 := by
    have h := congrArg (· % 27) heq
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h27, zero_add, Nat.mod_mod] at h
    exact h
  exact ⟨h27, hmod⟩

private theorem prime_dvd_cubic_diff_mod6 {a c q : ℕ} (hac_lt : a < c)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqa : ¬ q ∣ a) (hqc : ¬ q ∣ c) (hqca : ¬ q ∣ c - a)
    (hd : q ∣ c ^ 3 - a ^ 3) : q % 6 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have ha0 : (a : ZMod q) ≠ 0 := fun h0 => hqa ((ZMod.natCast_eq_zero_iff a q).mp h0)
  have hc0 : (c : ZMod q) ≠ 0 := fun h0 => hqc ((ZMod.natCast_eq_zero_iff c q).mp h0)
  have hpow_eq : (c : ZMod q) ^ 3 = (a : ZMod q) ^ 3 := by
    have h0 := (ZMod.natCast_eq_zero_iff (c ^ 3 - a ^ 3) q).mpr hd
    have hle : a ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left hac_lt.le 3
    have hnat : (c ^ 3 - a ^ 3) + a ^ 3 = c ^ 3 := Nat.sub_add_cancel hle
    have hcast := congrArg (Nat.cast : ℕ → ZMod q) hnat
    rw [Nat.cast_add, h0, zero_add, Nat.cast_pow, Nat.cast_pow] at hcast
    exact hcast.symm
  set w : ZMod q := (c : ZMod q) / (a : ZMod q)
  have hw0 : w ≠ 0 := div_ne_zero hc0 ha0
  have hw1 : w ≠ 1 := fun h1 => by
    have hcaZ : (c : ZMod q) = (a : ZMod q) := (div_eq_one_iff_eq ha0).mp h1
    have hnat : (c - a) + a = c := Nat.sub_add_cancel hac_lt.le
    have hcast := congrArg (Nat.cast : ℕ → ZMod q) hnat
    rw [Nat.cast_add, hcaZ] at hcast
    have h0 : ((c - a : ℕ) : ZMod q) = 0 := by linear_combination hcast
    exact hqca ((ZMod.natCast_eq_zero_iff (c - a) q).mp h0)
  have hw3 : w ^ 3 = 1 := by
    dsimp only [w]
    rw [div_pow, hpow_eq]
    exact div_self (pow_ne_zero 3 ha0)
  have hord : orderOf w = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hw3) with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hw1
    · exact h
  have h3_dvd : 3 ∣ q - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hw0
  have h2_dvd : 2 ∣ q - 1 := by
    obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq2
    exact ⟨k, by omega⟩
  have h6_dvd : 6 ∣ q - 1 := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2_dvd h3_dvd
  obtain ⟨k, hk⟩ := h6_dvd
  have hq2_le : 2 ≤ q := hq.two_le
  omega

private theorem mod9_r3_unram {a b c : ℕ} (h3na : ¬ 3 ∣ a) (h3nb : ¬ 3 ∣ b) (h3nc : ¬ 3 ∣ c)
    (heq : a ^ 3 + b ^ 4 = c ^ 3) : a % 3 = 1 ∧ c % 3 = 2 ∧ (b % 9 = 2 ∨ b % 9 = 7) := by
  have hZ : (a : ZMod 9) ^ 3 + (b : ZMod 9) ^ 4 = (c : ZMod 9) ^ 3 := by
    have hc := congrArg (Nat.cast : ℕ → ZMod 9) heq
    simpa only [Nat.cast_add, Nat.cast_pow] using hc
  have hlock := (by decide : ∀ x y z : ZMod 9,
      x.val % 3 ≠ 0 → y.val % 3 ≠ 0 → z.val % 3 ≠ 0 →
      x ^ 3 + y ^ 4 = z ^ 3 → x.val % 3 = 1 ∧ z.val % 3 = 2 ∧ (y.val = 2 ∨ y.val = 7)) a b c
    (by rw [ZMod.val_natCast]; omega) (by rw [ZMod.val_natCast]; omega)
    (by rw [ZMod.val_natCast]; omega) hZ
  rw [ZMod.val_natCast, ZMod.val_natCast, ZMod.val_natCast] at hlock
  omega

private theorem solve_r3 (h1 : H1) {a b u t : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (ht : 0 < t)
    (hab : a.Coprime b) (hac : a.Coprime (u * t ^ 12)) (hbc : b.Coprime (u * t ^ 12))
    (hu_pf : ∀ v : ℕ, 1 < v → ¬ v ^ 12 ∣ u)
    (hpar : (Even a ∧ Odd b ∧ Odd (u * t ^ 12)) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ 12)) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ 12)))
    (hev_a : Even a → (u * t ^ 12) % 8 = 1)
    (hev_c : Even (u * t ^ 12) → a % 8 = 7)
    (heq : a ^ 3 + b ^ 4 = (u * t ^ 12) ^ 3) : False := by
  set c : ℕ := u * t ^ 12
  have hb4_pos : 0 < b ^ 4 := by positivity
  have hac_lt : a < c := by
    by_contra hle
    have : c ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  set d : ℕ := c - a
  set Q : ℕ := c ^ 2 + c * a + a ^ 2
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hmul : d * Q = b ^ 4 := by
    have hZ : ((d * Q : ℕ) : ℤ) = ((b ^ 4 : ℕ) : ℤ) := by
      have hc_eq : (d : ℤ) = (c : ℤ) - (a : ℤ) := by
        dsimp only [d]; exact Nat.cast_sub hac_lt.le
      have heqZ : (a : ℤ) ^ 3 + (b : ℤ) ^ 4 = (c : ℤ) ^ 3 := by exact_mod_cast heq
      dsimp only [Q]
      push_cast
      rw [hc_eq]
      linear_combination -heqZ
    exact_mod_cast hZ
  have hQ_odd : Odd Q := by
    have hQ2 : Q % 2 = 1 := by
      dsimp only [Q]
      rcases hpar with ⟨⟨ka, hka⟩, ⟨kb, hkb⟩, ⟨kc, hkc⟩⟩ |
        ⟨⟨ka, hka⟩, ⟨kb, hkb⟩, ⟨kc, hkc⟩⟩ | ⟨⟨ka, hka⟩, ⟨kb, hkb⟩, ⟨kc, hkc⟩⟩
      · have h1a : c ^ 2 + c * a + a ^ 2 =
            2 * (2 * kc ^ 2 + 2 * kc + 2 * kc * ka + ka + 2 * ka ^ 2) + 1 := by
          rw [hka, hkc]; ring
        omega
      · have h1a : c ^ 2 + c * a + a ^ 2 =
            2 * (2 * kc ^ 2 + 2 * kc + 2 * kc * ka + kc + ka + 2 * ka ^ 2 + 2 * ka + 1) + 1 := by
          rw [hka, hkc]; ring
        omega
      · have h1a : c ^ 2 + c * a + a ^ 2 =
            2 * (2 * kc ^ 2 + 2 * kc * ka + kc + 2 * ka ^ 2 + 2 * ka) + 1 := by
          rw [hka, hkc]; ring
        omega
    exact Nat.odd_iff.mpr hQ2
  have hQ_binom : Q = 3 * a ^ 2 + d * (3 * a + d) := by
    have hc_eq : c = a + d := by dsimp only [d]; omega
    dsimp only [Q]; rw [hc_eq]; ring
  have h3Q_iff : 3 ∣ Q ↔ 3 ∣ d := by
    have hsplit : Q = (3 * a ^ 2 + 3 * a * d) + d ^ 2 := by rw [hQ_binom]; ring
    have hpref : 3 ∣ 3 * a ^ 2 + 3 * a * d := ⟨a ^ 2 + a * d, by ring⟩
    constructor
    · intro h3Q
      rw [hsplit] at h3Q
      exact Nat.prime_three.dvd_of_dvd_pow ((Nat.dvd_add_right hpref).mp h3Q)
    · intro h3d
      rw [hsplit]
      exact dvd_add hpref (dvd_pow h3d (by decide))
  have hgcd_dvd : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ Q → q = 3 := by
    intro q hq hqd hqQ
    have hq_term : q ∣ 3 * a ^ 2 :=
      (Nat.dvd_add_left (dvd_mul_of_dvd_left hqd (3 * a + d))).mp (hQ_binom ▸ hqQ)
    rcases hq.dvd_mul.mp hq_term with hq3 | hqa2
    · exact ((Nat.prime_three.dvd_iff_eq hq.ne_one).mp hq3).symm
    · have hqa : q ∣ a := hq.dvd_of_dvd_pow hqa2
      have hqc : q ∣ c := by
        have hsum : d + a = c := Nat.sub_add_cancel hac_lt.le
        rw [← hsum]; exact dvd_add hqd hqa
      exact absurd (hac.gcd_eq_one ▸ Nat.dvd_gcd hqa hqc) hq.not_dvd_one
  have hQ_pr : ∀ q : ℕ, q.Prime → q ∣ Q → q ≠ 3 → q % 6 = 1 := by
    intro q hq hqQ hq3
    have hq2 : q ≠ 2 := fun h2 => by
      subst h2; obtain ⟨k, hk⟩ := hQ_odd; obtain ⟨m, hm⟩ := hqQ; omega
    have hqd_n : ¬ q ∣ d := fun hqd => hq3 (hgcd_dvd q hq hqd hqQ)
    have hq_sub : q ∣ c ^ 3 - a ^ 3 := by
      have hsub : c ^ 3 - a ^ 3 = d * Q := by omega
      rw [hsub]; exact dvd_mul_of_dvd_right hqQ d
    have hqb : q ∣ b := hq.dvd_of_dvd_pow (hmul ▸ dvd_mul_of_dvd_right hqQ d)
    have hqa_n : ¬ q ∣ a := fun hqa =>
      hq.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hqa hqb)
    have hqc_n : ¬ q ∣ c := fun hqc =>
      hq.not_dvd_one (hbc.gcd_eq_one ▸ Nat.dvd_gcd hqb hqc)
    exact prime_dvd_cubic_diff_mod6 hac_lt hq hq2 hqa_n hqc_n hqd_n hq_sub
  have hev_b_16 : Even b → 16 ∣ d := fun hevb => by
    have h2b : 2 ∣ b := by obtain ⟨k, hk⟩ := hevb; exact ⟨k, by omega⟩
    have h16_b4 : 16 ∣ d * Q := by
      rw [hmul]; exact dvd_trans (by decide : 16 ∣ 2 ^ 4) (pow_dvd_pow_of_dvd h2b 4)
    have hcop16 : (16 : ℕ).Coprime Q := by
      simpa only [show (2 : ℕ) ^ 4 = 16 by decide] using (Nat.coprime_two_left.mpr hQ_odd).pow_left 4
    exact hcop16.dvd_of_dvd_mul_right h16_b4
  have hev_b_mod16 : Even b → a % 16 = c % 16 := fun hevb => by
    obtain ⟨k, hk⟩ := hev_b_16 hevb
    have hc_eq : c = a + 16 * k := by dsimp only [d] at hk; omega
    omega
  have hmod3c : 3 ∣ c → a % 3 = 2 ∧ (b % 9 = 1 ∨ b % 9 = 8) ∧ 27 ∣ a ^ 3 + b ^ 4 :=
    fun h3c => mod9_dvd3_c (by decide) hac hbc h3c heq
  have hmod3a : 3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ 4 % 27 = c ^ 3 % 27 :=
    fun h3a => mod27_dvd3_a h3a heq
  by_cases h3b : 3 ∣ b
  · have h3_dQ : 3 ∣ d * Q := hmul ▸ dvd_pow h3b (by decide)
    have h3d : 3 ∣ d := by
      rcases Nat.prime_three.dvd_mul.mp h3_dQ with h | h
      · exact h
      · exact h3Q_iff.mp h
    have h3Q : 3 ∣ Q := h3Q_iff.mpr h3d
    have h3na : ¬ 3 ∣ a := fun h3a =>
      Nat.prime_three.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd h3a h3b)
    have h9nQ : ¬ 9 ∣ Q := fun h9Q => by
      have h9_tail : 9 ∣ d * (3 * a + d) := by
        obtain ⟨k, hk⟩ := h3d
        exact ⟨k * (a + k), by rw [hk]; ring⟩
      have h9_3a2 : 9 ∣ 3 * a ^ 2 := (Nat.dvd_add_left h9_tail).mp (hQ_binom ▸ h9Q)
      have h3_a2 : 3 ∣ a ^ 2 := by
        obtain ⟨k, hk⟩ := h9_3a2
        exact ⟨k, by omega⟩
      exact h3na (Nat.prime_three.dvd_of_dvd_pow h3_a2)
    obtain ⟨Q1, hQ1⟩ := h3Q
    have h3nQ1 : ¬ 3 ∣ Q1 := fun h => h9nQ (by obtain ⟨k, hk⟩ := h; exact ⟨k, by rw [hQ1, hk]; ring⟩)
    obtain ⟨b1, hb1⟩ := h3b
    have hb1_pos : 0 < b1 := by
      by_contra h0; have : b1 = 0 := by omega
      rw [this, mul_zero] at hb1; omega
    have hmul1 : d * Q1 = 27 * b1 ^ 4 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      have h1a : 3 * (d * Q1) = d * Q := by rw [hQ1]; ring
      have h2a : 3 * (27 * b1 ^ 4) = (3 * b1) ^ 4 := by ring
      rw [h1a, h2a, ← hb1, hmul]
    have h27_cop : (27 : ℕ).Coprime Q1 := by
      simpa only [show (3 : ℕ) ^ 3 = 27 by decide] using
        (Nat.prime_three.coprime_iff_not_dvd.mpr h3nQ1).pow_left 3
    have h27_dvd : 27 ∣ d := h27_cop.dvd_of_dvd_mul_right ⟨b1 ^ 4, hmul1⟩
    obtain ⟨d1, hd1⟩ := h27_dvd
    have hmul2 : d1 * Q1 = b1 ^ 4 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 27)
      have h1a : 27 * (d1 * Q1) = d * Q1 := by rw [hd1]; ring
      rw [h1a, hmul1]
    have hcop2 : d1.Coprime Q1 := by
      refine Nat.coprime_of_dvd fun q hq hqd1 hqQ1 => ?_
      have hqd : q ∣ d := dvd_trans hqd1 ⟨27, by rw [hd1, mul_comm]⟩
      have hqQ : q ∣ Q := dvd_trans hqQ1 ⟨3, by rw [hQ1, mul_comm]⟩
      exact h3nQ1 ((hgcd_dvd q hq hqd hqQ) ▸ hqQ1)
    obtain ⟨x, y, hx, hy⟩ := coprime_mul_eq_pow4 hcop2 hmul2
    have hxy_pow : (x * y) ^ 4 = b1 ^ 4 := by rw [mul_pow, ← hx, ← hy, hmul2]
    have hxy_eq : x * y = b1 := Nat.pow_left_injective (by decide : 4 ≠ 0) hxy_pow
    have hx_pos : 0 < x := by
      by_contra h0; have : x = 0 := by omega
      rw [this, zero_mul] at hxy_eq; omega
    have hy_pos : 0 < y := by
      by_contra h0; have : y = 0 := by omega
      rw [this, mul_zero] at hxy_eq; omega
    have hcop_xy : x.Coprime y := by
      refine Nat.coprime_of_dvd fun q hq hqx hqy => ?_
      exact hq.not_dvd_one (hcop2.gcd_eq_one ▸
        Nat.dvd_gcd (hx ▸ dvd_pow hqx (by decide)) (hy ▸ dvd_pow hqy (by decide)))
    have hy_odd : Odd y := by
      by_contra hne
      have h2y : 2 ∣ y := ⟨y / 2, by rw [Nat.odd_iff] at hne; omega⟩
      have h2Q : 2 ∣ Q := by rw [hQ1, hy]; exact dvd_mul_of_dvd_right (dvd_pow h2y (by decide)) 3
      obtain ⟨k, hk⟩ := hQ_odd; obtain ⟨m, hm⟩ := h2Q; omega
    have h3ny : ¬ 3 ∣ y := fun h3y => h3nQ1 (hy ▸ dvd_pow h3y (by decide))
    have hy_pr : ∀ q : ℕ, q.Prime → q ∣ y → q % 6 = 1 := fun q hq hqy => by
      have hqQ : q ∣ Q := by rw [hQ1, hy]; exact dvd_mul_of_dvd_right (dvd_pow hqy (by decide)) 3
      have hq3 : q ≠ 3 := fun h => h3ny (h ▸ hqy)
      exact hQ_pr q hq hqQ hq3
    have hy_mod6 : y % 6 = 1 := mod_eq_one_of_prime_dvd_mod_eq_one (by decide) y hy_pos hy_pr
    have hy_gt1 : 1 < y := by
      by_contra hle
      have hy1 : y = 1 := by omega
      rw [hy1, one_pow] at hy
      rw [hy, mul_one] at hQ1
      have hc28 : 28 ≤ c := by
        have h27le : 27 ≤ d := Nat.le_of_dvd hd_pos ⟨d1, hd1⟩
        dsimp only [d] at h27le; omega
      have : 28 ^ 2 ≤ Q := by dsimp only [Q]; nlinarith only [hc28]
      omega
    have hy7 : 7 ≤ y := lb_of_gt_one_mod (by decide) hy_gt1 hy_mod6
    have hb_eq : b = 3 * x * y := by rw [hb1, ← hxy_eq]; ring
    have hb21 : 21 ≤ b := by nlinarith only [hb_eq, hx_pos, hy7]
    have hb7 : 7 ≤ b := by omega
    have hc58 : 58 ≤ c := by
      by_contra hlt
      have hc_pow : c ^ 3 ≤ 57 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hb_pow : 21 ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left hb21 4
      omega
    have hc14 : 14 ≤ c := by omega
    have hd_eq : c - a = 27 * x ^ 4 := by dsimp only [d] at hd1; rw [hd1, hx]
    have hQ_eq3 : c ^ 2 + c * a + a ^ 2 = 3 * y ^ 4 := by dsimp only [Q] at hQ1; rw [hQ1, hy]
    have hnorm : (c + a) ^ 2 + 243 * x ^ 8 = 4 * y ^ 4 := by
      have h1a : 3 * ((c + a) ^ 2 + 243 * x ^ 8) = 3 * (4 * y ^ 4) := by
        have hca : (c : ℤ) - (a : ℤ) = 27 * (x : ℤ) ^ 4 := by
          have : (c - a : ℕ) = 27 * x ^ 4 := hd_eq
          have hsub := Nat.cast_sub hac_lt.le (R := ℤ)
          rw [this] at hsub
          push_cast at hsub
          exact hsub.symm
        have hQZ : (c : ℤ) ^ 2 + (c : ℤ) * (a : ℤ) + (a : ℤ) ^ 2 = 3 * (y : ℤ) ^ 4 := by
          exact_mod_cast hQ_eq3
        have hZ : 3 * (((c : ℤ) + (a : ℤ)) ^ 2 + 243 * (x : ℤ) ^ 8) = 3 * (4 * (y : ℤ) ^ 4) := by
          have hsq : ((c : ℤ) - (a : ℤ)) ^ 2 = 729 * (x : ℤ) ^ 8 := by rw [hca]; ring
          linear_combination 4 * hQZ - hsq
        exact_mod_cast hZ
      omega
    have hev_b_2x : Even b → 2 ∣ x := fun hevb => by
      have h2b : 2 ∣ 3 * x * y := by
        obtain ⟨k, hk⟩ := hevb; exact ⟨k, by rw [← hb_eq]; omega⟩
      have h2_3x : 2 ∣ 3 * x := (Nat.coprime_two_left.mpr hy_odd).dvd_of_dvd_mul_right h2b
      exact (by decide : Nat.Coprime 2 3).dvd_of_dvd_mul_left h2_3x
    have hev_b_full : Even b → 3 ∣ b ∧ 6 ∣ b ∧ 432 ∣ c - a ∧ a % 16 = c % 16 := fun hevb => by
      have h2b : 2 ∣ b := by obtain ⟨k, hk⟩ := hevb; exact ⟨k, by omega⟩
      have h6b : 6 ∣ b := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2b ⟨b1, hb1⟩
      have h2x : 2 ∣ x := hev_b_2x hevb
      have h16x : 16 ∣ x ^ 4 := dvd_trans (by decide : 16 ∣ 2 ^ 4) (pow_dvd_pow_of_dvd h2x 4)
      have h432 : 432 ∣ c - a := by
        rw [hd_eq]
        obtain ⟨k, hk⟩ := h16x
        exact ⟨k, by rw [hk]; ring⟩
      exact ⟨⟨b1, hb1⟩, h6b, h432, hev_b_mod16 hevb⟩
    exact h1 a b u t x y ha hb hu ht hx_pos hy_pos hac_lt hb7 hc14 hab hac hbc hu_pf hpar
      hev_a hev_b_full hev_c hmod3c hmod3a hcop_xy hy_odd h3ny hy7 hy_pr hy_mod6
      (Or.inr ⟨⟨b1, hb1⟩, hb21, hc58, hb_eq, hd_eq, hQ_eq3, hnorm, hev_b_2x⟩) heq
  · have h3nd : ¬ 3 ∣ d := fun h3d =>
      h3b (Nat.prime_three.dvd_of_dvd_pow (hmul ▸ dvd_mul_of_dvd_left h3d Q))
    have hcop0 : d.Coprime Q := by
      refine Nat.coprime_of_dvd fun q hq hqd hqQ => ?_
      exact h3nd ((hgcd_dvd q hq hqd hqQ) ▸ hqd)
    obtain ⟨x, y, hx, hy⟩ := coprime_mul_eq_pow4 hcop0 hmul
    have hxy_pow : (x * y) ^ 4 = b ^ 4 := by rw [mul_pow, ← hx, ← hy, hmul]
    have hxy_eq : x * y = b := Nat.pow_left_injective (by decide : 4 ≠ 0) hxy_pow
    have hx_pos : 0 < x := by
      by_contra h0; have : x = 0 := by omega
      rw [this, zero_mul] at hxy_eq; omega
    have hy_pos : 0 < y := by
      by_contra h0; have : y = 0 := by omega
      rw [this, mul_zero] at hxy_eq; omega
    have hcop_xy : x.Coprime y := by
      refine Nat.coprime_of_dvd fun q hq hqx hqy => ?_
      exact hq.not_dvd_one (hcop0.gcd_eq_one ▸
        Nat.dvd_gcd (hx ▸ dvd_pow hqx (by decide)) (hy ▸ dvd_pow hqy (by decide)))
    have hy_odd : Odd y := by
      by_contra hne
      have h2y : 2 ∣ y := ⟨y / 2, by rw [Nat.odd_iff] at hne; omega⟩
      have h2Q : 2 ∣ Q := hy ▸ dvd_pow h2y (by decide)
      obtain ⟨k, hk⟩ := hQ_odd; obtain ⟨m, hm⟩ := h2Q; omega
    have hnot_evb : ¬ Even b := fun hevb => by
      have h16d : 16 ∣ d := hev_b_16 hevb
      have h4d : 4 ∣ d := dvd_trans (by decide : 4 ∣ 16) h16d
      have ha_odd : Odd a := by
        rcases hpar with ⟨_, hbo, _⟩ | ⟨hao, _, _⟩ | ⟨_, hbo, _⟩
        · obtain ⟨k, hk⟩ := hevb; obtain ⟨m, hm⟩ := hbo; omega
        · exact hao
        · obtain ⟨k, hk⟩ := hevb; obtain ⟨m, hm⟩ := hbo; omega
      have hQ_mod4_3 : Q % 4 = 3 := by
        obtain ⟨ka, hka⟩ := ha_odd
        obtain ⟨kd, hkd⟩ := h4d
        have h1a : Q = 4 * (3 * ka ^ 2 + 3 * ka + 3 * kd * (2 * ka + 1) + 4 * kd ^ 2) + 3 := by
          rw [hQ_binom, hka, hkd]; ring
        omega
      have hQ_mod4_1 : Q % 4 = 1 := by
        obtain ⟨ky, hky⟩ := hy_odd
        have h1a : y ^ 4 = 4 * (4 * ky ^ 4 + 8 * ky ^ 3 + 6 * ky ^ 2 + 2 * ky) + 1 := by
          rw [hky]; ring
        rw [hy, h1a]; omega
      omega
    have hb_odd : Odd b := Nat.not_even_iff_odd.mp hnot_evb
    have hx_odd : Odd x := by
      by_contra hne
      have h2x : 2 ∣ x := ⟨x / 2, by rw [Nat.odd_iff] at hne; omega⟩
      have h2b : 2 ∣ b := hxy_eq ▸ dvd_mul_of_dvd_left h2x y
      obtain ⟨k, hk⟩ := hb_odd; obtain ⟨m, hm⟩ := h2b; omega
    have h3ny : ¬ 3 ∣ y := fun h3y => h3b (hxy_eq ▸ dvd_mul_of_dvd_right h3y x)
    have hy_pr : ∀ q : ℕ, q.Prime → q ∣ y → q % 6 = 1 := fun q hq hqy => by
      have hqQ : q ∣ Q := hy ▸ dvd_pow hqy (by decide)
      have hq3 : q ≠ 3 := fun h => h3ny (h ▸ hqy)
      exact hQ_pr q hq hqQ hq3
    have hy_mod6 : y % 6 = 1 := mod_eq_one_of_prime_dvd_mod_eq_one (by decide) y hy_pos hy_pr
    have hy_gt1 : 1 < y := by
      by_contra hle
      have hy1 : y = 1 := by omega
      rw [hy1, one_pow] at hy
      have : 7 ≤ Q := by dsimp only [Q]; nlinarith only [ha, hac_lt]
      omega
    have hy7 : 7 ≤ y := lb_of_gt_one_mod (by decide) hy_gt1 hy_mod6
    have hb7 : 7 ≤ b := by nlinarith only [hxy_eq, hx_pos, hy7]
    have hc14 : 14 ≤ c := by
      by_contra hlt
      have hc_pow : c ^ 3 ≤ 13 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hb_pow : 7 ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left hb7 4
      omega
    have hnorm : 3 * (c + a) ^ 2 + x ^ 8 = 4 * y ^ 4 := by
      have hca : (c : ℤ) - (a : ℤ) = (x : ℤ) ^ 4 := by
        have hsub := Nat.cast_sub hac_lt.le (R := ℤ)
        dsimp only [d] at hx
        rw [hx] at hsub
        push_cast at hsub
        exact hsub.symm
      have hQZ : (c : ℤ) ^ 2 + (c : ℤ) * (a : ℤ) + (a : ℤ) ^ 2 = (y : ℤ) ^ 4 := by
        dsimp only [Q] at hy; exact_mod_cast hy
      have hZ : 3 * ((c : ℤ) + (a : ℤ)) ^ 2 + (x : ℤ) ^ 8 = 4 * (y : ℤ) ^ 4 := by
        have hsq : ((c : ℤ) - (a : ℤ)) ^ 2 = (x : ℤ) ^ 8 := by rw [hca]; ring
        linear_combination 4 * hQZ - hsq
      exact_mod_cast hZ
    have hev_b_full : Even b → 3 ∣ b ∧ 6 ∣ b ∧ 432 ∣ c - a ∧ a % 16 = c % 16 :=
      fun hevb => absurd hevb hnot_evb
    have hmod9_unram : ¬ 3 ∣ a → ¬ 3 ∣ c → a % 3 = 1 ∧ c % 3 = 2 ∧ (b % 9 = 2 ∨ b % 9 = 7) :=
      fun h3na h3nc => mod9_r3_unram h3na h3b h3nc heq
    exact h1 a b u t x y ha hb hu ht hx_pos hy_pos hac_lt hb7 hc14 hab hac hbc hu_pf hpar
      hev_a hev_b_full hev_c hmod3c hmod3a hcop_xy hy_odd h3ny hy7 hy_pr hy_mod6
      (Or.inl ⟨h3b, hb_odd, hx_odd, hxy_eq.symm, hx, hy, hnorm, hmod9_unram⟩) heq

private theorem solve_r5 (h2 : H2) {a b u t : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (ht : 0 < t)
    (hab : a.Coprime b) (hac : a.Coprime (u * t ^ 12)) (hbc : b.Coprime (u * t ^ 12))
    (hc2 : 2 ≤ u * t ^ 12) (hmax : 2 ≤ max a b) (hu_pf : ∀ v : ℕ, 1 < v → ¬ v ^ 12 ∣ u)
    (hpar : (Even a ∧ Odd b ∧ Odd (u * t ^ 12)) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ 12)) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ 12)))
    (hev_a : Even a → (u * t ^ 12) % 8 = 1)
    (hev_b : Even b → a % 8 = (u * t ^ 12) % 8 ∧ a ^ 3 % 16 = (u * t ^ 12) ^ 5 % 16)
    (hev_c : Even (u * t ^ 12) → a % 8 = 7 ∧ (5 ≤ 5 → a % 16 = 15))
    (heq : a ^ 3 + b ^ 4 = (u * t ^ 12) ^ 5) : False := by
  set c : ℕ := u * t ^ 12
  have hev_c_up : Even c → a % 16 = 15 ∧ 15 ≤ a ∧ 32 ∣ a ^ 3 + b ^ 4 := fun hevc => by
    have ha16 : a % 16 = 15 := (hev_c hevc).2 (by decide)
    have h2c : 2 ∣ c := by obtain ⟨k, hk⟩ := hevc; exact ⟨k, by omega⟩
    have h32 : 32 ∣ a ^ 3 + b ^ 4 := by
      rw [heq]; exact dvd_trans (by decide : 32 ∣ 2 ^ 5) (pow_dvd_pow_of_dvd h2c 5)
    exact ⟨ha16, by omega, h32⟩
  have hc7 : 7 ≤ c := by
    by_contra hlt
    rcases (by omega : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) with hc | hc | hc | hc | hc
    · have ha15 : 15 ≤ a := (hev_c_up ⟨1, by omega⟩).2.1
      have ha3 : 15 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left ha15 3
      rw [hc] at heq; omega
    · rw [hc] at heq
      have ha_lt : a < 7 := by
        by_contra h; have : 7 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3; omega
      have hb_lt : b < 4 := by
        by_contra h; have : 4 ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega
      exact (by decide : ∀ x : Fin 7, ∀ y : Fin 4, x.1 ^ 3 + y.1 ^ 4 ≠ 243)
        ⟨a, ha_lt⟩ ⟨b, hb_lt⟩ heq
    · have ha15 : 15 ≤ a := (hev_c_up ⟨2, by omega⟩).2.1
      have ha3 : 15 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left ha15 3
      rw [hc] at heq; omega
    · rw [hc] at heq
      have ha_lt : a < 16 := by
        by_contra h; have : 16 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3; omega
      have hb_lt : b < 8 := by
        by_contra h; have : 8 ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega
      exact (by decide : ∀ x : Fin 16, ∀ y : Fin 8, x.1 ^ 3 + y.1 ^ 4 ≠ 3125)
        ⟨a, ha_lt⟩ ⟨b, hb_lt⟩ heq
    · have ⟨ha16, ha15, _⟩ := hev_c_up ⟨3, by omega⟩
      rw [hc] at heq
      have ha_eq : a = 15 := by
        by_contra hne
        have ha31 : 31 ≤ a := by omega
        have : 31 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left ha31 3
        omega
      rw [ha_eq] at heq
      have hb_le8 : b ≤ 8 := by
        by_contra h; have : 9 ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega
      have hb_pow : b ^ 4 ≤ 8 ^ 4 := Nat.pow_le_pow_left hb_le8 4
      omega
  have hmod3c : 3 ∣ c → a % 3 = 2 ∧ (b % 9 = 1 ∨ b % 9 = 8) ∧ 27 ∣ a ^ 3 + b ^ 4 :=
    fun h3c => mod9_dvd3_c (by decide) hac hbc h3c heq
  have hmod3b : 3 ∣ b → 81 ∣ b ^ 4 ∧ a ^ 3 % 27 = c ^ 5 % 27 ∧ (c % 9 = 1 ∨ c % 9 = 8) :=
    fun h3b => by
      obtain ⟨h81, h27⟩ := mod27_dvd3_b h3b heq
      have h3na : ¬ 3 ∣ a := fun h =>
        Nat.prime_three.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd h h3b)
      have h3nc : ¬ 3 ∣ c := fun h =>
        Nat.prime_three.not_dvd_one (hbc.gcd_eq_one ▸ Nat.dvd_gcd h3b h)
      have hZ : (a : ZMod 9) ^ 3 = (c : ZMod 9) ^ 5 := by
        have hZ0 := congrArg (Nat.cast : ℕ → ZMod 9) heq
        have hb9 : ((b ^ 4 : ℕ) : ZMod 9) = 0 :=
          (ZMod.natCast_eq_zero_iff (b ^ 4) 9).mpr (dvd_trans (by decide : 9 ∣ 81) h81)
        rw [Nat.cast_add, hb9, add_zero, Nat.cast_pow, Nat.cast_pow] at hZ0
        exact hZ0
      have hc9 := (by decide : ∀ x z : ZMod 9, x.val % 3 ≠ 0 → z.val % 3 ≠ 0 →
          x ^ 3 = z ^ 5 → z.val = 1 ∨ z.val = 8) a c
        (by rw [ZMod.val_natCast]; omega) (by rw [ZMod.val_natCast]; omega) hZ
      rw [ZMod.val_natCast] at hc9
      exact ⟨h81, h27, hc9⟩
  have hmod3a : 3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ 4 % 27 = c ^ 5 % 27 :=
    fun h3a => mod27_dvd3_a h3a heq
  have hc5_mod5 : c ^ 5 % 5 = c % 5 := by
    have hZ : (c : ZMod 5) ^ 5 = (c : ZMod 5) :=
      (by decide : ∀ x : ZMod 5, x ^ 5 = x) c
    have hv := congrArg ZMod.val hZ
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_natCast] at hv
    exact hv
  have h5nb : ¬ 5 ∣ b → (a ^ 3 + 1) % 5 = c % 5 := fun h5b => by
    have hb4_1 : b ^ 4 % 5 = 1 := by
      have hZ : (b : ZMod 5) ^ 4 = 1 :=
        (by decide : ∀ x : ZMod 5, x.val ≠ 0 → x ^ 4 = 1) b
          (by rw [ZMod.val_natCast]; omega)
      have hv := congrArg ZMod.val hZ
      rw [← Nat.cast_pow, ZMod.val_natCast] at hv
      exact hv.trans (by decide)
    have h := congrArg (· % 5) heq
    rw [Nat.add_mod, hb4_1, hc5_mod5] at h
    omega
  have h5b : 5 ∣ b → a ^ 3 % 5 = c % 5 ∧ 625 ∣ c ^ 5 - a ^ 3 := fun h5b => by
    have h625 : 625 ∣ c ^ 5 - a ^ 3 := by
      have hsub : c ^ 5 - a ^ 3 = b ^ 4 := by omega
      rw [hsub]
      exact dvd_trans (by decide : 625 ∣ 5 ^ 4) (pow_dvd_pow_of_dvd h5b 4)
    have hb0 : b ^ 4 % 5 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow h5b (by decide))
    have h := congrArg (· % 5) heq
    rw [Nat.add_mod, hb0, add_zero, Nat.mod_mod, hc5_mod5] at h
    exact ⟨h, h625⟩
  have h5c : 5 ∣ c → 3125 ∣ a ^ 3 + b ^ 4 := fun h5c => by
    rw [heq]; exact dvd_trans (by decide : 3125 ∣ 5 ^ 5) (pow_dvd_pow_of_dvd h5c 5)
  exact h2 a b u t ha hb hu ht hab hac hbc hc7 hmax hu_pf hpar hev_a hev_b hev_c_up
    hmod3c hmod3b hmod3a h5nb h5b h5c heq

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1.H2 := by
  intro h1 h2 h3 a b u t r ha hb hu ht hr hrodd hab hac hbc hc2 hmax hu_pf hpar
    hev_a hev_b hev_c heq
  have hr3 : 3 ≤ r := by
    have := hr.two_le; obtain ⟨k, hk⟩ := hrodd; omega
  by_cases hr3eq : r = 3
  · subst hr3eq
    exact solve_r3 h1 ha hb hu ht hab hac hbc hu_pf hpar hev_a (fun h => (hev_c h).1) heq
  · by_cases hr5eq : r = 5
    · subst hr5eq
      exact solve_r5 h2 ha hb hu ht hab hac hbc hc2 hmax hu_pf hpar hev_a hev_b hev_c heq
    · have hr7 : 7 ≤ r := by
        obtain ⟨k, hk⟩ := hrodd; omega
      have hev_c_up : Even (u * t ^ 12) → a % 16 = 15 ∧ 15 ≤ a ∧ 128 ∣ a ^ 3 + b ^ 4 ∧
          3376 ≤ (u * t ^ 12) ^ r ∧ (u * t ^ 12 = 2 → 13 ≤ r) := fun hevc => by
        have ha16 : a % 16 = 15 := (hev_c hevc).2 (by omega)
        have ha15 : 15 ≤ a := by omega
        have h2c : 2 ∣ u * t ^ 12 := by obtain ⟨k, hk⟩ := hevc; exact ⟨k, by omega⟩
        have h128 : 128 ∣ a ^ 3 + b ^ 4 := by
          rw [heq]
          exact dvd_trans (pow_dvd_pow 2 hr7) (pow_dvd_pow_of_dvd h2c r)
        have ha3 : 3375 ≤ a ^ 3 := by
          have : 15 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left ha15 3
          omega
        have hb4 : 1 ≤ b ^ 4 := Nat.one_le_pow 4 b hb
        have h3376 : 3376 ≤ (u * t ^ 12) ^ r := by omega
        have hc2_r13 : u * t ^ 12 = 2 → 13 ≤ r := fun hc2eq => by
          rw [hc2eq] at h3376
          by_contra hlt
          have hr_le11 : r ≤ 11 := by obtain ⟨k, hk⟩ := hrodd; omega
          have hpow : 2 ^ r ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) hr_le11
          omega
        exact ⟨ha16, ha15, h128, h3376, hc2_r13⟩
      have hmod3c : 3 ∣ u * t ^ 12 → a % 3 = 2 ∧ (b % 9 = 1 ∨ b % 9 = 8) ∧ 27 ∣ a ^ 3 + b ^ 4 :=
        fun h3c => mod9_dvd3_c hr3 hac hbc h3c heq
      have hmod3b : 3 ∣ b → 81 ∣ b ^ 4 ∧ a ^ 3 % 27 = (u * t ^ 12) ^ r % 27 :=
        fun h3b => mod27_dvd3_b h3b heq
      have hmod3a : 3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ 4 % 27 = (u * t ^ 12) ^ r % 27 :=
        fun h3a => mod27_dvd3_a h3a heq
      exact h3 a b u t r ha hb hu ht hr hrodd hr7 hab hac hbc hc2 hmax hu_pf hpar
        hev_a hev_b hev_c_up hmod3c hmod3b hmod3a heq

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H2_R1
