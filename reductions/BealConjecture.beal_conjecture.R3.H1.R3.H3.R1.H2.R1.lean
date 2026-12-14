import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H1.R3.H3.R1.H2.R1
-- of step BealConjecture.beal_conjecture.R3.H1.R3.H3.R1.H2
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Quartic Mod-16/Prime-Support Descent, `(3, 4, 5)` Eliminations, and Mod-9/27/32 Locks for `(3, 4, r)`
Reduction of `BealConjecture.beal_conjecture.R3.H1.R3.H3.R1.H2`

Decomposes the combined `(3, 4, r)` branch into four sharpened walls (`H1`–`H4`):
1. **`H1` (Unramified `(3, 4, 3)` quartic `4 * v^4 ≠ u^8 + 3 * t^2`):**
   Unconditionally kills `Even u` modulo 16 (**`Odd u ∧ Odd t`**), proves the sharp mod-8 lock
   **`t % 8 = 1 ∨ t % 8 = 7`**, proves via `ZMod q` cube roots of unity that every prime `q ∣ v`
   satisfies **`q % 6 = 1`**, and deduces **`v % 6 = 1`** and **`7 ≤ v`**.
2. **`H2` (Ramified `(3, 4, 3)` quartic `4 * v^4 ≠ 243 * u^8 + t^2`):**
   Proves **`∀ q.Prime ∣ v → q % 6 = 1`**, **`v % 6 = 1`**, **`7 ≤ v`**, and exact parity/mod-8
   locks (`Odd u → Odd t ∧ (t % 8 = 1 ∨ t % 8 = 7)`,
   `Even u → t % 4 = 2 ∧ ((t / 2) % 8 = 1 ∨ (t / 2) % 8 = 7)`).
3. **`H3` (`(3, 4, 5)`: `a^3 + b^4 ≠ c^5`):**
   Unconditionally eliminates `c ∈ {2, 3, 4, 5, 6}` (**`7 ≤ c`**) and proves exact mod-5, mod-9
   (`3 ∣ b → c % 9 ∈ {1, 8}`), mod-27, and mod-32 (`Even c → 15 ≤ a ∧ 32 ∣ a^3 + b^4`) locks.
4. **`H4` (`(3, 4, r)`, `7 ≤ r`: `a^3 + b^4 ≠ c^r`):**
   Proves universal mod-9 / mod-27 locks and upgrades `Even c` to `128 ∣ a^3 + b^4 ∧ 15 ≤ a ∧
   3376 ≤ c^r ∧ (c = 2 → 13 ≤ r)`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H2_R1

/-- Unramified `(3, 4, 3)` quartic `4 * v^4 ≠ u^8 + 3 * t^2` with unconditional mod-16 oddness
(`Odd u ∧ Odd t`), `t % 8 = 1 ∨ t % 8 = 7`, `7 ≤ v`, `v % 6 = 1`, and mod-6 prime support on `v`. -/
def H1 : Prop :=
  ∀ u v t : ℕ, 0 < u → 0 < v → 7 ≤ v → u ^ 4 < t →
    Odd u → Odd t → Odd v → ¬ 3 ∣ u → ¬ 3 ∣ v → u.Coprime v →
    (t % 8 = 1 ∨ t % 8 = 7) →
    (∀ q : ℕ, q.Prime → q ∣ v → q % 6 = 1) → v % 6 = 1 →
    4 * v ^ 4 ≠ u ^ 8 + 3 * t ^ 2

/-- Ramified `(3, 4, 3)` quartic `4 * v^4 ≠ 243 * u^8 + t^2` with `7 ≤ v`, `v % 6 = 1`, mod-6
prime support on `v`, and exact parity/mod-8 locks on `t`. -/
def H2 : Prop :=
  ∀ u v t : ℕ, 0 < u → 0 < v → 7 ≤ v → 27 * u ^ 4 < t →
    Odd v → ¬ 3 ∣ v → ¬ 3 ∣ t → u.Coprime v → t % 2 = u % 2 →
    (Odd u → Odd t ∧ (t % 8 = 1 ∨ t % 8 = 7)) →
    (Even u → t % 4 = 2 ∧ ((t / 2) % 8 = 1 ∨ (t / 2) % 8 = 7)) →
    (∀ q : ℕ, q.Prime → q ∣ v → q % 6 = 1) → v % 6 = 1 →
    4 * v ^ 4 ≠ 243 * u ^ 8 + t ^ 2

/-- `(3, 4, 5)` branch (`a^3 + b^4 ≠ c^5`) with `7 ≤ c` and exact mod-5, mod-9, mod-27, and mod-32
congruence locks. -/
def H3 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    7 ≤ c → 2 ≤ max a b →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → c % 8 = 1) →
    (Even b → a % 8 = c % 8 ∧ a ^ 3 % 16 = c ^ 5 % 16) →
    (Even c → a % 16 = 15 ∧ 15 ≤ a ∧ 32 ∣ a ^ 3 + b ^ 4) →
    (3 ∣ c → a % 3 = 2 ∧ (b % 9 = 1 ∨ b % 9 = 8) ∧ 27 ∣ a ^ 3 + b ^ 4) →
    (3 ∣ b → 81 ∣ b ^ 4 ∧ a ^ 3 % 27 = c ^ 5 % 27 ∧ (c % 9 = 1 ∨ c % 9 = 8)) →
    (3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ 4 % 27 = c ^ 5 % 27) →
    (¬ 5 ∣ b → (a ^ 3 + 1) % 5 = c % 5) →
    (5 ∣ b → a ^ 3 % 5 = c % 5 ∧ 625 ∣ c ^ 5 - a ^ 3) →
    (5 ∣ c → 3125 ∣ a ^ 3 + b ^ 4) →
    a ^ 3 + b ^ 4 ≠ c ^ 5

/-- `(3, 4, r)` branch for odd prime `7 ≤ r` with universal mod-9 / mod-27 locks and sharp even-`c`
upgrades (`128 ∣ a^3 + b^4`, `15 ≤ a`, `3376 ≤ c^r`, `c = 2 → 13 ≤ r`). -/
def H4 : Prop :=
  ∀ a b c r : ℕ, 0 < a → 0 < b → 0 < c →
    r.Prime → Odd r → 7 ≤ r →
    a.Coprime b → a.Coprime c → b.Coprime c →
    2 ≤ c → 2 ≤ max a b →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → c % 8 = 1) →
    (Even b → a % 8 = c % 8 ∧ a ^ 3 % 16 = c ^ r % 16) →
    (Even c → a % 16 = 15 ∧ 15 ≤ a ∧ 128 ∣ a ^ 3 + b ^ 4 ∧
      3376 ≤ c ^ r ∧ (c = 2 → 13 ≤ r)) →
    (3 ∣ c → a % 3 = 2 ∧ (b % 9 = 1 ∨ b % 9 = 8) ∧ 27 ∣ a ^ 3 + b ^ 4) →
    (3 ∣ b → 81 ∣ b ^ 4 ∧ a ^ 3 % 27 = c ^ r % 27) →
    (3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ 4 % 27 = c ^ r % 27) →
    a ^ 3 + b ^ 4 ≠ c ^ r

section Helpers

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

private theorem prime_mod6_of_sq_eq_neg_three {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    {z : ZMod q} (hz : z ^ 2 = -3) : q % 6 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h20 : (2 : ZMod q) ≠ 0 := fun h0 => by
    have hq_dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa only [Nat.cast_ofNat] using h0)
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hq_dvd
    have hge : 2 ≤ q := hq.two_le
    omega
  have h30 : (3 : ZMod q) ≠ 0 := fun h0 => by
    have hq_dvd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa only [Nat.cast_ofNat] using h0)
    exact hq3 ((Nat.prime_three.dvd_iff_eq hq.ne_one).mp hq_dvd).symm
  set w : ZMod q := (-1 + z) / 2
  have h2w : 2 * w = -1 + z := mul_div_cancel₀ (-1 + z) h20
  have h4q : (2 * 2 : ZMod q) * (w ^ 2 + w + 1) = 0 := by
    linear_combination (2 * w + 1 + z) * h2w + hz
  have hquad : w ^ 2 + w + 1 = 0 :=
    (mul_eq_zero.mp h4q).resolve_left (mul_ne_zero h20 h20)
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hquad
  have hw0 : w ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by decide)] at hw3
    exact one_ne_zero hw3.symm
  have hw1 : w ≠ 1 := fun h1 => by
    rw [h1] at hquad
    exact h30 (by linear_combination hquad)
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

private theorem solve_quartic_unram (h1 : H1) {u v t : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hvodd : Odd v) (h3v : ¬ 3 ∣ v)
    (huv : u.Coprime v) (htu : t % 2 = u % 2)
    (hu4t : u ^ 4 < t) (h3u : ¬ 3 ∣ u) (heq : 4 * v ^ 4 = u ^ 8 + 3 * t ^ 2) : False := by
  have hZ16 : 4 * (v : ZMod 16) ^ 4 = (u : ZMod 16) ^ 8 + 3 * (t : ZMod 16) ^ 2 := by
    have hc := congrArg (Nat.cast : ℕ → ZMod 16) heq
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
  have hmod16 := (by decide : ∀ x y z : ZMod 16, y.val % 2 = 1 → z.val % 2 = x.val % 2 →
      4 * y ^ 4 = x ^ 8 + 3 * z ^ 2 → x.val % 2 = 1 ∧ (z.val % 8 = 1 ∨ z.val % 8 = 7)) u v t
    (by rw [ZMod.val_natCast]; have := Nat.odd_iff.mp hvodd; omega)
    (by rw [ZMod.val_natCast, ZMod.val_natCast]; omega) hZ16
  rw [ZMod.val_natCast, ZMod.val_natCast] at hmod16
  have hu_odd : Odd u := Nat.odd_iff.mpr (by omega)
  have ht_odd : Odd t := Nat.odd_iff.mpr (by omega)
  have ht8 : t % 8 = 1 ∨ t % 8 = 7 := by omega
  have hv_pr : ∀ q : ℕ, q.Prime → q ∣ v → q % 6 = 1 := fun q hq hqv => by
    have : Fact q.Prime := ⟨hq⟩
    have hq2 : q ≠ 2 := fun h2 => by
      subst h2; obtain ⟨k, hk⟩ := hvodd; obtain ⟨m, hm⟩ := hqv; omega
    have hq3 : q ≠ 3 := fun h3 => h3v (h3 ▸ hqv)
    have hqu : ¬ q ∣ u := fun h => hq.not_dvd_one (huv.gcd_eq_one ▸ Nat.dvd_gcd h hqv)
    have hu0 : (u : ZMod q) ≠ 0 := fun h0 => hqu ((ZMod.natCast_eq_zero_iff u q).mp h0)
    have hsumZ : (u : ZMod q) ^ 8 + 3 * (t : ZMod q) ^ 2 = 0 := by
      have hc := congrArg (Nat.cast : ℕ → ZMod q) heq
      have hv0 : (v : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff v q).mpr hqv
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hv0,
        zero_pow (by decide : 4 ≠ 0), mul_zero] at hc
      exact hc.symm
    have ht0 : (t : ZMod q) ≠ 0 := fun h0 => by
      rw [h0, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hsumZ
      exact pow_ne_zero 8 hu0 hsumZ
    set z : ZMod q := (u : ZMod q) ^ 4 / (t : ZMod q)
    have hz2 : z ^ 2 = -3 := by
      dsimp only [z]
      rw [div_pow, ← pow_mul, show 4 * 2 = 8 by decide]
      have hu8 : (u : ZMod q) ^ 8 = -3 * (t : ZMod q) ^ 2 := by linear_combination hsumZ
      rw [hu8, mul_div_cancel_right₀ _ (pow_ne_zero 2 ht0)]
    exact prime_mod6_of_sq_eq_neg_three hq hq2 hq3 hz2
  have hv_mod6 : v % 6 = 1 := mod_eq_one_of_prime_dvd_mod_eq_one (by decide) v hv hv_pr
  have hv_gt1 : 1 < v := by
    by_contra hle
    have hv1 : v = 1 := by omega
    have hu4_ge : 1 ≤ u ^ 4 := Nat.one_le_pow 4 u hu
    have ht2 : 2 ≤ t := by omega
    have ht_sq : 4 ≤ t ^ 2 := by nlinarith only [ht2]
    rw [hv1] at heq
    omega
  have hv7 : 7 ≤ v := lb_of_gt_one_mod (by decide) hv_gt1 hv_mod6
  exact h1 u v t hu hv hv7 hu4t hu_odd ht_odd hvodd h3u h3v huv ht8 hv_pr hv_mod6 heq

private theorem solve_quartic_ram (h2 : H2) {u v t : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hvodd : Odd v) (h3v : ¬ 3 ∣ v)
    (huv : u.Coprime v) (htu : t % 2 = u % 2)
    (h27 : 27 * u ^ 4 < t) (h3t : ¬ 3 ∣ t) (heq : 4 * v ^ 4 = 243 * u ^ 8 + t ^ 2) : False := by
  have hodd_u : Odd u → Odd t ∧ (t % 8 = 1 ∨ t % 8 = 7) := fun huodd => by
    have hZ16 : 4 * (v : ZMod 16) ^ 4 = 243 * (u : ZMod 16) ^ 8 + (t : ZMod 16) ^ 2 := by
      have hc := congrArg (Nat.cast : ℕ → ZMod 16) heq
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
    have hmod16 := (by decide : ∀ x y z : ZMod 16, x.val % 2 = 1 → y.val % 2 = 1 →
        4 * y ^ 4 = 243 * x ^ 8 + z ^ 2 → z.val % 8 = 1 ∨ z.val % 8 = 7) u v t
      (by rw [ZMod.val_natCast]; have := Nat.odd_iff.mp huodd; omega)
      (by rw [ZMod.val_natCast]; have := Nat.odd_iff.mp hvodd; omega) hZ16
    rw [ZMod.val_natCast] at hmod16
    exact ⟨Nat.odd_iff.mpr (by omega), by omega⟩
  have hev_u : Even u → t % 4 = 2 ∧ ((t / 2) % 8 = 1 ∨ (t / 2) % 8 = 7) := fun huev => by
    obtain ⟨u1, hu1⟩ := huev
    have hu_eq : u = 2 * u1 := by omega
    have ht_ev : t % 2 = 0 := by omega
    set t1 : ℕ := t / 2
    have ht_eq : t = 2 * t1 := by dsimp only [t1]; omega
    have hdiv4 : v ^ 4 = 15552 * u1 ^ 8 + t1 ^ 2 := by
      have h1a : 4 * v ^ 4 = 4 * (15552 * u1 ^ 8 + t1 ^ 2) := by
        rw [heq, hu_eq, ht_eq]; ring
      omega
    have hZ16 : (v : ZMod 16) ^ 4 = (t1 : ZMod 16) ^ 2 := by
      have hc := congrArg (Nat.cast : ℕ → ZMod 16) hdiv4
      have h15552 : ((15552 : ℕ) : ZMod 16) = 0 := by decide
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, h15552, zero_mul, zero_add] using hc
    have hmod16 := (by decide : ∀ y z : ZMod 16, y.val % 2 = 1 → y ^ 4 = z ^ 2 →
        z.val % 8 = 1 ∨ z.val % 8 = 7) v t1
      (by rw [ZMod.val_natCast]; have := Nat.odd_iff.mp hvodd; omega) hZ16
    rw [ZMod.val_natCast] at hmod16
    exact ⟨by omega, by omega⟩
  have hv_pr : ∀ q : ℕ, q.Prime → q ∣ v → q % 6 = 1 := fun q hq hqv => by
    have : Fact q.Prime := ⟨hq⟩
    have hq2 : q ≠ 2 := fun h2 => by
      subst h2; obtain ⟨k, hk⟩ := hvodd; obtain ⟨m, hm⟩ := hqv; omega
    have hq3 : q ≠ 3 := fun h3 => h3v (h3 ▸ hqv)
    have hqu : ¬ q ∣ u := fun h => hq.not_dvd_one (huv.gcd_eq_one ▸ Nat.dvd_gcd h hqv)
    have hu0 : (u : ZMod q) ≠ 0 := fun h0 => hqu ((ZMod.natCast_eq_zero_iff u q).mp h0)
    have h90 : (9 : ZMod q) ≠ 0 := fun h0 => by
      have hq9 : q ∣ 9 := (ZMod.natCast_eq_zero_iff 9 q).mp (by simpa only [Nat.cast_ofNat] using h0)
      have hq3' : q ∣ 3 := hq.dvd_of_dvd_pow (show q ∣ 3 ^ 2 from hq9)
      exact hq3 ((Nat.prime_three.dvd_iff_eq hq.ne_one).mp hq3').symm
    have hden0 : 9 * (u : ZMod q) ^ 4 ≠ 0 := mul_ne_zero h90 (pow_ne_zero 4 hu0)
    have hsumZ : 243 * (u : ZMod q) ^ 8 + (t : ZMod q) ^ 2 = 0 := by
      have hc := congrArg (Nat.cast : ℕ → ZMod q) heq
      have hv0 : (v : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff v q).mpr hqv
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hv0,
        zero_pow (by decide : 4 ≠ 0), mul_zero] at hc
      exact hc.symm
    set z : ZMod q := (t : ZMod q) / (9 * (u : ZMod q) ^ 4)
    have hz2 : z ^ 2 = -3 := by
      dsimp only [z]
      rw [div_pow]
      have ht2 : (t : ZMod q) ^ 2 = -3 * (9 * (u : ZMod q) ^ 4) ^ 2 := by
        linear_combination hsumZ
      rw [ht2, mul_div_cancel_right₀ _ (pow_ne_zero 2 hden0)]
    exact prime_mod6_of_sq_eq_neg_three hq hq2 hq3 hz2
  have hv_mod6 : v % 6 = 1 := mod_eq_one_of_prime_dvd_mod_eq_one (by decide) v hv hv_pr
  have hv_gt1 : 1 < v := by
    by_contra hle
    have hv1 : v = 1 := by omega
    have hu8_ge : 1 ≤ u ^ 8 := Nat.one_le_pow 8 u hu
    rw [hv1] at heq
    omega
  have hv7 : 7 ≤ v := lb_of_gt_one_mod (by decide) hv_gt1 hv_mod6
  exact h2 u v t hu hv hv7 h27 hvodd h3v h3t huv htu hodd_u hev_u hv_pr hv_mod6 heq

private theorem solve_r5 (h3 : H3) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (hc2 : 2 ≤ c) (hmax : 2 ≤ max a b)
    (hpar : (Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c))
    (hev_a : Even a → c % 8 = 1)
    (hev_b : Even b → a % 8 = c % 8 ∧ a ^ 3 % 16 = c ^ 5 % 16)
    (hev_c : Even c → a % 16 = 15)
    (heq : a ^ 3 + b ^ 4 = c ^ 5) : False := by
  have hev_c_up : Even c → a % 16 = 15 ∧ 15 ≤ a ∧ 32 ∣ a ^ 3 + b ^ 4 := fun hevc => by
    have ha16 : a % 16 = 15 := hev_c hevc
    have h2c : 2 ∣ c := by obtain ⟨k, hk⟩ := hevc; exact ⟨k, by omega⟩
    have h32 : 32 ∣ a ^ 3 + b ^ 4 := by
      rw [heq]; exact dvd_trans (by decide : 32 ∣ 2 ^ 5) (pow_dvd_pow_of_dvd h2c 5)
    exact ⟨ha16, by omega, h32⟩
  have hc7 : 7 ≤ c := by
    by_contra hlt
    rcases (by omega : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) with hc' | hc' | hc' | hc' | hc'
    · have ha15 : 15 ≤ a := (hev_c_up ⟨1, by omega⟩).2.1
      have ha3 : 15 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left ha15 3
      rw [hc'] at heq; omega
    · rw [hc'] at heq
      have ha_lt : a < 7 := by
        by_contra h; have : 7 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3; omega
      have hb_lt : b < 4 := by
        by_contra h; have : 4 ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega
      exact (by decide : ∀ x : Fin 7, ∀ y : Fin 4, x.1 ^ 3 + y.1 ^ 4 ≠ 243)
        ⟨a, ha_lt⟩ ⟨b, hb_lt⟩ heq
    · have ha15 : 15 ≤ a := (hev_c_up ⟨2, by omega⟩).2.1
      have ha3 : 15 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left ha15 3
      rw [hc'] at heq; omega
    · rw [hc'] at heq
      have ha_lt : a < 16 := by
        by_contra h; have : 16 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3; omega
      have hb_lt : b < 8 := by
        by_contra h; have : 8 ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega
      exact (by decide : ∀ x : Fin 16, ∀ y : Fin 8, x.1 ^ 3 + y.1 ^ 4 ≠ 3125)
        ⟨a, ha_lt⟩ ⟨b, hb_lt⟩ heq
    · have ⟨ha16, ha15, _⟩ := hev_c_up ⟨3, by omega⟩
      rw [hc'] at heq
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
    have hZ : (c : ZMod 5) ^ 5 = (c : ZMod 5) := (by decide : ∀ x : ZMod 5, x ^ 5 = x) c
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
  exact h3 a b c ha hb hc hab hac hbc hc7 hmax hpar hev_a hev_b hev_c_up
    hmod3c hmod3b hmod3a h5nb h5b h5c heq

end Helpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1.H2 := by
  intro h1 h2 h3 h4
  refine ⟨?_, ?_⟩
  · intro u v t hu hv hvodd h3v huv htu hdisj
    rcases hdisj with ⟨hu4t, h3u, heq⟩ | ⟨h27, h3t, heq⟩
    · exact solve_quartic_unram h1 hu hv hvodd h3v huv htu hu4t h3u heq
    · exact solve_quartic_ram h2 hu hv hvodd h3v huv htu h27 h3t heq
  · intro a b c r ha hb hc hab hac hbc hr hrodd hr5 hc2 hmax hpar hev_a hev_b hev_c heq
    by_cases hr5eq : r = 5
    · subst hr5eq
      exact solve_r5 h3 ha hb hc hab hac hbc hc2 hmax hpar hev_a hev_b hev_c heq
    · have hr7 : 7 ≤ r := by obtain ⟨k, hk⟩ := hrodd; omega
      have hev_c_up : Even c → a % 16 = 15 ∧ 15 ≤ a ∧ 128 ∣ a ^ 3 + b ^ 4 ∧
          3376 ≤ c ^ r ∧ (c = 2 → 13 ≤ r) := fun hevc => by
        have ha16 : a % 16 = 15 := hev_c hevc
        have ha15 : 15 ≤ a := by omega
        have h2c : 2 ∣ c := by obtain ⟨k, hk⟩ := hevc; exact ⟨k, by omega⟩
        have h128 : 128 ∣ a ^ 3 + b ^ 4 := by
          rw [heq]
          exact dvd_trans (pow_dvd_pow 2 hr7) (pow_dvd_pow_of_dvd h2c r)
        have ha3 : 3375 ≤ a ^ 3 := by
          have : 15 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left ha15 3
          omega
        have hb4 : 1 ≤ b ^ 4 := Nat.one_le_pow 4 b hb
        have h3376 : 3376 ≤ c ^ r := by omega
        have hc2_r13 : c = 2 → 13 ≤ r := fun hc2eq => by
          rw [hc2eq] at h3376
          by_contra hlt
          have hr_le11 : r ≤ 11 := by obtain ⟨k, hk⟩ := hrodd; omega
          have hpow : 2 ^ r ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) hr_le11
          omega
        exact ⟨ha16, ha15, h128, h3376, hc2_r13⟩
      have hmod3c : 3 ∣ c → a % 3 = 2 ∧ (b % 9 = 1 ∨ b % 9 = 8) ∧ 27 ∣ a ^ 3 + b ^ 4 :=
        fun h3c => mod9_dvd3_c (Nat.le_trans (by decide : 3 ≤ 5) hr5) hac hbc h3c heq
      have hmod3b : 3 ∣ b → 81 ∣ b ^ 4 ∧ a ^ 3 % 27 = c ^ r % 27 :=
        fun h3b => mod27_dvd3_b h3b heq
      have hmod3a : 3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ 4 % 27 = c ^ r % 27 :=
        fun h3a => mod27_dvd3_a h3a heq
      exact h4 a b c r ha hb hc hr hrodd hr7 hab hac hbc hc2 hmax hpar
        hev_a hev_b hev_c_up hmod3c hmod3b hmod3a heq

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H2_R1
