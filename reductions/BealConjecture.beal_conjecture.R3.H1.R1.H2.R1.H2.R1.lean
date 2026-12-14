import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H1.R1.H2.R1.H2.R1
-- of step BealConjecture.beal_conjecture.R3.H1.R1.H2.R1.H2
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Cubic & Cyclotomic Barlow-Abel Descents and Mod-16 Sharp Obstructions for Left 4th Powers
Reduction of `BealConjecture.beal_conjecture.R3.H1.R1.H2.R1.H2`

Proves unconditionally in `main` for `a^i + b^j = c^r` (`r` odd prime, `(i, j) = (3, 4)` or
`i = 4` with odd prime `j ≥ 5`, `a, b, c` pairwise coprime):
1. **`H1` (equal-exponent `(3, 4, 3)`: `a^3 + b^4 = c^3`, Barlow-Abel cubic factoring of `c^3 - a^3 = b^4`):**
   * Unramified (`¬ 3 ∣ b`): `c - a = u^4`, `c^2 + c*a + a^2 = v^4` ⇒ `4*v^4 = u^8 + 3*t^2`
     (`t = a + c > u^4`, `Odd v`, `¬ 3 ∣ u`, `¬ 3 ∣ v`, `u.Coprime v`, `t % 2 = u % 2`).
   * Ramified (`3 ∣ b`): `c - a = 27*u^4`, `c^2 + c*a + a^2 = 3*v^4` ⇒ `4*v^4 = 243*u^8 + t^2`
     (`t = a + c > 27*u^4`, `Odd v`, `¬ 3 ∣ v`, `¬ 3 ∣ t`, `u.Coprime v`, `t % 2 = u % 2`).
2. **`H2` (distinct `(3, 4, r)`, odd prime `5 ≤ r`):** Enriched with sharp mod-8 and mod-16 laws:
   `Even a → c % 8 = 1`, `Even b → a % 8 = c % 8 ∧ a^3 % 16 = c^r % 16`, and `Even c → a % 16 = 15`.
3. **`H3` (equal-exponent `(4, j, j)`, odd prime `5 ≤ j`):** Full general Barlow-Abel cyclotomic
   descent on `a^4 = c^j - b^j = (c - b) * Φ_j(c, b)` proving exact `j ∥ Φ_j(c, b)` via `add_pow`
   and factoring into `(c - b = u^4 ∧ Φ_j = v^4)` (`¬ j ∣ a`) or `(c - b = j^3*u^4 ∧ Φ_j = j*v^4)`
   (`j ∣ a`), plus all mod-8 / mod-16 laws (`Even b → c % 16 = 1`, `Even c → b % 16 = 15`).
4. **`H4` (distinct `(4, j, r)`, odd primes `5 ≤ j`, `r ≠ j`):** Enriched with sharp mod-8 and
   mod-16 laws: `Even a → b % 8 = c % 8 ∧ b^j % 16 = c^r % 16`, `Even b → c % 16 = 1`, and
   `Even c → 5 ≤ r → b % 16 = 15`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1

/-- Equal-exponent `(3, 4, 3)` branch after cubic Barlow-Abel descent on `c^3 - a^3 = b^4`,
combining the unramified (`4*v^4 = u^8 + 3*t^2`) and ramified (`4*v^4 = 243*u^8 + t^2`) walls. -/
def H1 : Prop :=
  ∀ u v t : ℕ, 0 < u → 0 < v → Odd v → ¬ 3 ∣ v → u.Coprime v → t % 2 = u % 2 →
    ¬ ((u ^ 4 < t ∧ ¬ 3 ∣ u ∧ 4 * v ^ 4 = u ^ 8 + 3 * t ^ 2) ∨
      (27 * u ^ 4 < t ∧ ¬ 3 ∣ t ∧ 4 * v ^ 4 = 243 * u ^ 8 + t ^ 2))

/-- Distinct `(3, 4, r)` branch (`r` odd prime, `5 ≤ r`), enriched with mod-8 and mod-16 laws. -/
def H2 : Prop :=
  ∀ a b c r : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b →
    r.Prime → Odd r → 5 ≤ r →
    (a.Coprime c ∧ b.Coprime c) →
    (2 ≤ c ∧ 2 ≤ max a b) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → c % 8 = 1) →
    (Even b → a % 8 = c % 8 ∧ a ^ 3 % 16 = c ^ r % 16) →
    (Even c → a % 16 = 15) →
    a ^ 3 + b ^ 4 ≠ c ^ r

/-- Equal-exponent `(4, j, j)` branch (`j` odd prime, `5 ≤ j`) after full cyclotomic Barlow-Abel
descent on `a^4 = (c - b) * Φ_j(c, b)` and mod-16 sharpenings. -/
def H3 : Prop :=
  ∀ a b c j u v : ℕ, 0 < a → 0 < b → b < c → a.Coprime b → a.Coprime c → b.Coprime c →
    j.Prime → Odd j → 5 ≤ j →
    0 < u → 0 < v → Odd v → ¬ j ∣ v → u.Coprime v →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → b % 8 = c % 8 ∧ b ^ j % 16 = c ^ j % 16) →
    (Even b → c % 16 = 1) →
    (Even c → b % 16 = 15) →
    ((¬ j ∣ a ∧ u * v = a ∧ c - b = u ^ 4 ∧
        (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) = v ^ 4) ∨
      (j ∣ a ∧ j * u * v = a ∧ c - b = j ^ 3 * u ^ 4 ∧
        (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) = j * v ^ 4)) →
    a ^ 4 + b ^ j ≠ c ^ j

/-- Distinct `(4, j, r)` branch (`j, r` odd primes, `5 ≤ j`, `r ≠ j`), enriched with mod-8 and
mod-16 laws. -/
def H4 : Prop :=
  ∀ a b c j r : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b →
    j.Prime → Odd j → 5 ≤ j → r.Prime → Odd r → r ≠ j →
    (a.Coprime c ∧ b.Coprime c) →
    (2 ≤ c ∧ 2 ≤ max a b) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → b % 8 = c % 8 ∧ b ^ j % 16 = c ^ r % 16) →
    (Even b → c % 16 = 1) →
    (Even c → b % 8 = 7) →
    (Even c → 5 ≤ r → b % 16 = 15) →
    a ^ 4 + b ^ j ≠ c ^ r

section Helpers

private theorem coprime_mul_eq_pow_both {a b c e : ℕ} (hcop : a.Coprime b)
    (hmul : a * b = c ^ e) : ∃ u v : ℕ, a = u ^ e ∧ b = v ^ e := by
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm b a).trans hmul)
  exact ⟨u, v, hu, hv⟩

private theorem pow_eq_pow_imp_eq {a b n : ℕ} (hn : n ≠ 0) (h : a ^ n = b ^ n) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim ((Nat.pow_lt_pow_left hlt hn).ne h)
  · exact heq
  · exact False.elim ((Nat.pow_lt_pow_left hgt hn).ne h.symm)

private theorem odd_sq_mod8 {x : ℕ} (hx : Odd x) : x ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := hx
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h0 | h1
  · obtain ⟨t, ht⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
    have : (2 * k + 1) ^ 2 = 8 * (2 * t ^ 2 + t) + 1 := by rw [ht]; ring
    omega
  · obtain ⟨t, ht⟩ : ∃ t, k = 2 * t + 1 := ⟨k / 2, by omega⟩
    have : (2 * k + 1) ^ 2 = 8 * (2 * t ^ 2 + 3 * t + 1) + 1 := by rw [ht]; ring
    omega

private theorem odd_pow4_mod16 {x : ℕ} (hx : Odd x) : x ^ 4 % 16 = 1 := by
  have h8 : x ^ 2 % 8 = 1 := odd_sq_mod8 hx
  obtain ⟨q, hq⟩ : ∃ q, x ^ 2 = 8 * q + 1 := ⟨x ^ 2 / 8, by omega⟩
  have h16 : x ^ 4 = 16 * (4 * q ^ 2 + q) + 1 := by
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (8 * q + 1) ^ 2 := by rw [hq]
      _ = 16 * (4 * q ^ 2 + q) + 1 := by ring
  omega

private theorem odd_pow_odd_mod8 {x e : ℕ} (hx : Odd x) (he : Odd e) : x ^ e % 8 = x % 8 := by
  obtain ⟨m, rfl⟩ := he
  have hsq : x ^ 2 % 8 = 1 := odd_sq_mod8 hx
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, Nat.mul_mod, ih, hsq, mul_one]
    omega

private theorem sq_mod16_of_mod8 {x : ℕ} (hx : x % 8 = 1 ∨ x % 8 = 7) : x ^ 2 % 16 = 1 := by
  rcases hx with h1 | h7
  · obtain ⟨q, hq⟩ : ∃ q, x = 8 * q + 1 := ⟨x / 8, by omega⟩
    have : x ^ 2 = 16 * (4 * q ^ 2 + q) + 1 := by rw [hq]; ring
    omega
  · obtain ⟨q, hq⟩ : ∃ q, x = 8 * q + 7 := ⟨x / 8, by omega⟩
    have : x ^ 2 = 16 * (4 * q ^ 2 + 7 * q + 3) + 1 := by rw [hq]; ring
    omega

private theorem pow_odd_mod16_of_mod8 {x e : ℕ} (hx : x % 8 = 1 ∨ x % 8 = 7) (he : Odd e) :
    x ^ e % 16 = x % 16 := by
  obtain ⟨m, rfl⟩ := he
  have hsq : x ^ 2 % 16 = 1 := sq_mod16_of_mod8 hx
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, Nat.mul_mod, ih, hsq, mul_one]
    omega

private theorem even_pow_mod8 {x e : ℕ} (hx : Even x) (he : 3 ≤ e) : x ^ e % 8 = 0 := by
  have h8 : 8 ∣ x ^ e :=
    (show 8 ∣ 2 ^ e from (show 8 = 2 ^ 3 by decide) ▸ Nat.pow_dvd_pow 2 he).trans
      (pow_dvd_pow_of_dvd hx.two_dvd e)
  obtain ⟨q, hq⟩ := h8
  omega

private theorem even_pow_mod16 {x e : ℕ} (hx : Even x) (he : 4 ≤ e) : x ^ e % 16 = 0 := by
  have h16 : 16 ∣ x ^ e :=
    (show 16 ∣ 2 ^ e from (show 16 = 2 ^ 4 by decide) ▸ Nat.pow_dvd_pow 2 he).trans
      (pow_dvd_pow_of_dvd hx.two_dvd e)
  obtain ⟨q, hq⟩ := h16
  omega

private theorem not_even_and_odd {n : ℕ} (he : Even n) (ho : Odd n) : False := by
  obtain ⟨k, hk⟩ := he; obtain ⟨m, hm⟩ := ho; omega

private theorem descent_343 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hac : a.Coprime c) (heq : a ^ 3 + b ^ 4 = c ^ 3) :
    (∃ u v t : ℕ, 0 < u ∧ 0 < v ∧ u ^ 4 < t ∧ Odd v ∧
      ¬ 3 ∣ u ∧ ¬ 3 ∣ v ∧ u.Coprime v ∧ t % 2 = u % 2 ∧
      4 * v ^ 4 = u ^ 8 + 3 * t ^ 2) ∨
    (∃ u v t : ℕ, 0 < u ∧ 0 < v ∧ 27 * u ^ 4 < t ∧ Odd v ∧
      ¬ 3 ∣ v ∧ ¬ 3 ∣ t ∧ u.Coprime v ∧ t % 2 = u % 2 ∧
      4 * v ^ 4 = 243 * u ^ 8 + t ^ 2) := by
  have hlt : a < c := by
    by_contra hge
    have : c ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have : 0 < b ^ 4 := pow_pos hb 4
    omega
  set d : ℕ := c - a
  set Q : ℕ := c ^ 2 + c * a + a ^ 2
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hQ_pos : 0 < Q := by dsimp only [Q]; nlinarith
  have hprod : d * Q = b ^ 4 := by
    have hZ : ((c : ℤ) - (a : ℤ)) * ((c : ℤ) ^ 2 + (c : ℤ) * (a : ℤ) + (a : ℤ) ^ 2) = (b : ℤ) ^ 4 := by
      have h1 : (a : ℤ) ^ 3 + (b : ℤ) ^ 4 = (c : ℤ) ^ 3 := by exact_mod_cast heq
      linear_combination -h1
    rw [← Nat.cast_sub hlt.le] at hZ
    exact_mod_cast hZ
  have hQ_id : Q = d ^ 2 + 3 * (c * a) := by
    have hZ : (Q : ℤ) = (d : ℤ) ^ 2 + 3 * ((c : ℤ) * (a : ℤ)) := by
      have hdZ : (d : ℤ) = (c : ℤ) - (a : ℤ) := Nat.cast_sub hlt.le
      dsimp only [Q]; push_cast; rw [hdZ]; ring
    exact_mod_cast hZ
  have hQ_odd : Odd Q := by
    have hnot_both : ¬ (a % 2 = 0 ∧ c % 2 = 0) := fun ⟨ha2, hc2⟩ => by
      have h2g : 2 ∣ Nat.gcd a c := Nat.dvd_gcd ⟨a / 2, by omega⟩ ⟨c / 2, by omega⟩
      rw [hac] at h2g; omega
    have hQ_mod : Q % 2 = 1 := by
      dsimp only [Q]
      rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha2 | ha2 <;>
        rcases (by omega : c % 2 = 0 ∨ c % 2 = 1) with hc2 | hc2
      · omega
      · obtain ⟨ka, hka⟩ : ∃ ka, a = 2 * ka := ⟨a / 2, by omega⟩
        obtain ⟨kc, hkc⟩ : ∃ kc, c = 2 * kc + 1 := ⟨c / 2, by omega⟩
        have : c ^ 2 + c * a + a ^ 2 = 2 * (2 * kc ^ 2 + 2 * kc + (2 * kc + 1) * ka + 2 * ka ^ 2) + 1 := by
          rw [hka, hkc]; ring
        omega
      · obtain ⟨ka, hka⟩ : ∃ ka, a = 2 * ka + 1 := ⟨a / 2, by omega⟩
        obtain ⟨kc, hkc⟩ : ∃ kc, c = 2 * kc := ⟨c / 2, by omega⟩
        have : c ^ 2 + c * a + a ^ 2 = 2 * (2 * kc ^ 2 + kc * (2 * ka + 1) + 2 * ka ^ 2 + 2 * ka) + 1 := by
          rw [hka, hkc]; ring
        omega
      · obtain ⟨ka, hka⟩ : ∃ ka, a = 2 * ka + 1 := ⟨a / 2, by omega⟩
        obtain ⟨kc, hkc⟩ : ∃ kc, c = 2 * kc + 1 := ⟨c / 2, by omega⟩
        have : c ^ 2 + c * a + a ^ 2 =
            2 * (2 * kc ^ 2 + 2 * kc + 2 * kc * ka + kc + ka + 2 * ka ^ 2 + 2 * ka + 1) + 1 := by
          rw [hka, hkc]; ring
        omega
    exact Nat.odd_iff.mpr hQ_mod
  have h4Q : 4 * Q = d ^ 2 + 3 * (a + c) ^ 2 := by
    have hZ : 4 * (Q : ℤ) = (d : ℤ) ^ 2 + 3 * ((a : ℤ) + (c : ℤ)) ^ 2 := by
      have hdZ : (d : ℤ) = (c : ℤ) - (a : ℤ) := Nat.cast_sub hlt.le
      dsimp only [Q]; push_cast; rw [hdZ]; ring
    exact_mod_cast hZ
  have hprime_dvd : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ Q → q = 3 := by
    intro q hq hqd hqQ
    have hq3ca : q ∣ 3 * (c * a) := by
      have h1 : 3 * (c * a) = Q - d ^ 2 := by omega
      rw [h1]; exact Nat.dvd_sub hqQ (dvd_pow hqd (by decide))
    rcases hq.dvd_mul.mp hq3ca with hq3 | hqca
    · exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3
    · exfalso
      rcases hq.dvd_mul.mp hqca with hqc | hqa
      · have hqa' : q ∣ a := by
          have : a = c - d := by dsimp only [d]; omega
          rw [this]; exact Nat.dvd_sub hqc hqd
        exact hq.ne_one (Nat.eq_one_of_dvd_one (hac ▸ Nat.dvd_gcd hqa' hqc))
      · have hqc' : q ∣ c := by
          have : c = a + d := by dsimp only [d]; omega
          rw [this]; exact Nat.dvd_add hqa hqd
        exact hq.ne_one (Nat.eq_one_of_dvd_one (hac ▸ Nat.dvd_gcd hqa hqc'))
  by_cases h3b : 3 ∣ b
  · right
    have h3_not_a : ¬ 3 ∣ a := fun h3a => by
      have h3g : 3 ∣ Nat.gcd a b := Nat.dvd_gcd h3a h3b
      rw [hab] at h3g; omega
    have h3_not_c : ¬ 3 ∣ c := fun h3c => by
      have h3a3 : 3 ∣ a ^ 3 := by
        have h1 : a ^ 3 = c ^ 3 - b ^ 4 := by omega
        rw [h1]; exact Nat.dvd_sub (dvd_pow h3c (by decide)) (dvd_pow h3b (by decide))
      exact h3_not_a (Nat.prime_three.dvd_of_dvd_pow h3a3)
    have h3d : 3 ∣ d := by
      have h3b4 : 3 ∣ d * Q := by rw [hprod]; exact dvd_pow h3b (by decide)
      rcases Nat.prime_three.dvd_mul.mp h3b4 with h | h
      · exact h
      · have h3d2 : 3 ∣ d ^ 2 := by
          have : d ^ 2 = Q - 3 * (c * a) := by omega
          rw [this]; exact Nat.dvd_sub h (dvd_mul_right 3 (c * a))
        exact Nat.prime_three.dvd_of_dvd_pow h3d2
    have h3Q : 3 ∣ Q := by
      rw [hQ_id]; exact Nat.dvd_add (dvd_pow h3d (by decide)) (dvd_mul_right 3 (c * a))
    obtain ⟨Q₁, hQ₁⟩ := h3Q
    have h3_not_Q₁ : ¬ 3 ∣ Q₁ := fun ⟨Q₂, hQ₂⟩ => by
      have h9Q : 9 ∣ Q := ⟨Q₂, by rw [hQ₁, hQ₂]; ring⟩
      have h9d2 : 9 ∣ d ^ 2 := by
        obtain ⟨d₁, hd₁⟩ := h3d; exact ⟨d₁ ^ 2, by rw [hd₁]; ring⟩
      have h9_3ca : 9 ∣ 3 * (c * a) := by
        have : 3 * (c * a) = Q - d ^ 2 := by omega
        rw [this]; exact Nat.dvd_sub h9Q h9d2
      obtain ⟨m, hm⟩ := h9_3ca
      have h3ca : 3 ∣ c * a := ⟨m, by omega⟩
      rcases Nat.prime_three.dvd_mul.mp h3ca with h3c | h3a
      · exact h3_not_c h3c
      · exact h3_not_a h3a
    obtain ⟨b₁, hb₁⟩ := h3b
    have hdQ₁ : d * Q₁ = 27 * b₁ ^ 4 := by
      have : 3 * (d * Q₁) = 3 * (27 * b₁ ^ 4) := by
        calc 3 * (d * Q₁) = d * (3 * Q₁) := by ring
          _ = d * Q := by rw [hQ₁]
          _ = b ^ 4 := hprod
          _ = (3 * b₁) ^ 4 := by rw [hb₁]
          _ = 3 * (27 * b₁ ^ 4) := by ring
      omega
    have hcop_27_Q₁ : (27 : ℕ).Coprime Q₁ :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3_not_Q₁).pow_left 3
    have h27_d : 27 ∣ d := hcop_27_Q₁.dvd_of_dvd_mul_right ⟨b₁ ^ 4, hdQ₁⟩
    obtain ⟨P, hP⟩ := h27_d
    have hPQ₁ : P * Q₁ = b₁ ^ 4 := by
      have : 27 * (P * Q₁) = 27 * b₁ ^ 4 := by
        rw [← mul_assoc, ← hP]; exact hdQ₁
      omega
    have hcop_PQ₁ : P.Coprime Q₁ := Nat.coprime_of_dvd fun q hq hqP hqQ₁ => by
      have hqd : q ∣ d := by rw [hP]; exact dvd_mul_of_dvd_right hqP 27
      have hqQ : q ∣ Q := by rw [hQ₁]; exact dvd_mul_of_dvd_right hqQ₁ 3
      have hq3 : q = 3 := hprime_dvd q hq hqd hqQ
      rw [hq3] at hqQ₁
      exact h3_not_Q₁ hqQ₁
    obtain ⟨u, v, hu_eq, hv_eq⟩ := coprime_mul_eq_pow_both hcop_PQ₁ hPQ₁
    have hu_pos : 0 < u := by
      by_contra h0; have : u = 0 := by omega
      rw [this] at hu_eq; rw [hu_eq] at hP; omega
    have hv_pos : 0 < v := by
      by_contra h0; have : v = 0 := by omega
      rw [this] at hv_eq; rw [hv_eq] at hQ₁; omega
    have hv_odd : Odd v := by
      by_contra hne
      have h1 : Even (v ^ 4) := (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by decide)
      obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := hQ_odd
      rw [hv_eq] at hQ₁; omega
    have h3_not_v : ¬ 3 ∣ v := fun h => h3_not_Q₁ (by rw [hv_eq]; exact dvd_pow h (by decide))
    have hcop_uv : u.Coprime v := Nat.coprime_of_dvd fun q hq hqu hqv =>
      hq.ne_one (Nat.eq_one_of_dvd_one (hcop_PQ₁ ▸
        Nat.dvd_gcd (hu_eq ▸ dvd_pow hqu (by decide)) (hv_eq ▸ dvd_pow hqv (by decide))))
    have h3_not_t : ¬ 3 ∣ a + c := fun h3t => by
      have h3_2a : 3 ∣ 2 * a := by
        have : 2 * a = (a + c) - d := by dsimp only [d]; omega
        rw [this]; exact Nat.dvd_sub h3t h3d
      rcases Nat.prime_three.dvd_mul.mp h3_2a with h32 | h3a
      · omega
      · exact h3_not_a h3a
    have hpar_tu : (a + c) % 2 = u % 2 := by
      have hd_par : (a + c) % 2 = d % 2 := by dsimp only [d]; omega
      have hdu : d = 27 * u ^ 4 := by rw [hP, hu_eq]
      have hu4 : u ^ 4 % 2 = u % 2 := by
        rcases (by omega : u % 2 = 0 ∨ u % 2 = 1) with h0 | h1
        · obtain ⟨k, hk⟩ : ∃ k, u = 2 * k := ⟨u / 2, by omega⟩
          have : u ^ 4 = 2 * (8 * k ^ 4) := by rw [hk]; ring
          omega
        · have := odd_pow4_mod16 (Nat.odd_iff.mpr h1); omega
      omega
    have hlt_t : 27 * u ^ 4 < a + c := by
      have : d = 27 * u ^ 4 := by rw [hP, hu_eq]
      dsimp only [d] at this; omega
    have heq_f : 4 * v ^ 4 = 243 * u ^ 8 + (a + c) ^ 2 := by
      have h3 : 3 * (4 * v ^ 4) = 3 * (243 * u ^ 8 + (a + c) ^ 2) := by
        calc 3 * (4 * v ^ 4) = 4 * (3 * v ^ 4) := by ring
          _ = 4 * Q := by rw [hv_eq] at hQ₁; rw [hQ₁]
          _ = d ^ 2 + 3 * (a + c) ^ 2 := h4Q
          _ = (27 * u ^ 4) ^ 2 + 3 * (a + c) ^ 2 := by rw [hP, hu_eq]
          _ = 3 * (243 * u ^ 8 + (a + c) ^ 2) := by ring
      omega
    exact ⟨u, v, a + c, hu_pos, hv_pos, hlt_t, hv_odd, h3_not_v, h3_not_t, hcop_uv, hpar_tu, heq_f⟩
  · left
    have hcop_dQ : d.Coprime Q := Nat.coprime_of_dvd fun q hq hqd hqQ => by
      have hq3 : q = 3 := hprime_dvd q hq hqd hqQ
      rw [hq3] at hqd
      have h3b4 : 3 ∣ b ^ 4 := by rw [← hprod]; exact dvd_mul_of_dvd_left hqd Q
      exact h3b (Nat.prime_three.dvd_of_dvd_pow h3b4)
    obtain ⟨u, v, hu_eq, hv_eq⟩ := coprime_mul_eq_pow_both hcop_dQ hprod
    have hu_pos : 0 < u := by
      by_contra h0; have : u = 0 := by omega
      rw [this] at hu_eq; omega
    have hv_pos : 0 < v := by
      by_contra h0; have : v = 0 := by omega
      rw [this] at hv_eq; omega
    have hv_odd : Odd v := by
      by_contra hne
      have h1 : Even (v ^ 4) := (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by decide)
      rw [← hv_eq] at h1
      obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := hQ_odd; omega
    have h3_not_u : ¬ 3 ∣ u := fun h => h3b (Nat.prime_three.dvd_of_dvd_pow
      (by rw [← hprod, hu_eq]; exact dvd_mul_of_dvd_left (dvd_pow h (by decide)) Q))
    have h3_not_v : ¬ 3 ∣ v := fun h => h3b (Nat.prime_three.dvd_of_dvd_pow
      (by rw [← hprod, hv_eq]; exact dvd_mul_of_dvd_right (dvd_pow h (by decide)) d))
    have hcop_uv : u.Coprime v := Nat.coprime_of_dvd fun q hq hqu hqv =>
      hq.ne_one (Nat.eq_one_of_dvd_one (hcop_dQ ▸
        Nat.dvd_gcd (hu_eq ▸ dvd_pow hqu (by decide)) (hv_eq ▸ dvd_pow hqv (by decide))))
    have hpar_tu : (a + c) % 2 = u % 2 := by
      have hd_par : (a + c) % 2 = d % 2 := by dsimp only [d]; omega
      have hu4 : u ^ 4 % 2 = u % 2 := by
        rcases (by omega : u % 2 = 0 ∨ u % 2 = 1) with h0 | h1
        · obtain ⟨k, hk⟩ : ∃ k, u = 2 * k := ⟨u / 2, by omega⟩
          have : u ^ 4 = 2 * (8 * k ^ 4) := by rw [hk]; ring
          omega
        · have := odd_pow4_mod16 (Nat.odd_iff.mpr h1); omega
      rw [hu_eq] at hd_par; omega
    have hlt_t : u ^ 4 < a + c := by dsimp only [d] at hu_eq; omega
    have heq_f : 4 * v ^ 4 = u ^ 8 + 3 * (a + c) ^ 2 := by
      rw [← hv_eq, h4Q, hu_eq]; ring
    exact ⟨u, v, a + c, hu_pos, hv_pos, hlt_t, hv_odd, h3_not_u, h3_not_v, hcop_uv, hpar_tu, heq_f⟩

private theorem phi_mul_sub (c b : ℕ) (hlt : b < c) :
    ∀ n : ℕ, 1 ≤ n →
      (c - b) * (∑ k ∈ Finset.range n, c ^ k * b ^ (n - 1 - k)) = c ^ n - b ^ n := by
  intro n hn
  have hZ : ((c : ℤ) - (b : ℤ)) * (∑ k ∈ Finset.range n, (c : ℤ) ^ k * (b : ℤ) ^ (n - 1 - k)) =
      (c : ℤ) ^ n - (b : ℤ) ^ n := by
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have ih' := ih (by omega)
        have hstep : (∑ k ∈ Finset.range (m + 1), (c : ℤ) ^ k * (b : ℤ) ^ (m - k)) =
            (b : ℤ) * (∑ k ∈ Finset.range m, (c : ℤ) ^ k * (b : ℤ) ^ (m - 1 - k)) + (c : ℤ) ^ m := by
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          have hkm : k < m := Finset.mem_range.mp hk
          rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ]
          ring
        rw [show m + 1 - 1 = m by omega, hstep]
        linear_combination (b : ℤ) * ih'
  have hle_pow : b ^ n ≤ c ^ n := Nat.pow_le_pow_left hlt.le n
  have hZ2 : ((c - b : ℕ) : ℤ) * ((∑ k ∈ Finset.range n, c ^ k * b ^ (n - 1 - k) : ℕ) : ℤ) =
      ((c ^ n - b ^ n : ℕ) : ℤ) := by
    rw [Nat.cast_sub hlt.le, Nat.cast_sub hle_pow]
    push_cast
    exact hZ
  exact_mod_cast hZ2

private theorem phi_binom_expansion {b c j : ℕ} (hlt : b < c) (hj : j.Prime) (hj5 : 5 ≤ j) :
    ∃ T : ℕ,
      (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) = j * b ^ (j - 1) + (c - b) * T ∧
      (j ∣ c - b → j ∣ T) ∧
      (j ∣ (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) ↔ j ∣ c - b) := by
  set d : ℕ := c - b
  set Phi : ℕ := ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hc_eq : c = d + b := by dsimp only [d]; omega
  have hbin : c ^ j = ∑ r ∈ Finset.range (j + 1), d ^ r * b ^ (j - r) * j.choose r := by
    rw [hc_eq]; exact add_pow d b j
  have hpeel1 : c ^ j =
      (∑ r ∈ Finset.range j, d ^ (r + 1) * b ^ (j - (r + 1)) * j.choose (r + 1)) + b ^ j := by
    rw [hbin, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, mul_one]
  have hpeel2 :
      (∑ r ∈ Finset.range j, d ^ (r + 1) * b ^ (j - (r + 1)) * j.choose (r + 1)) =
      (∑ r ∈ Finset.range (j - 1), d ^ (r + 2) * b ^ (j - (r + 2)) * j.choose (r + 2)) +
      d * (j * b ^ (j - 1)) := by
    have hrg : Finset.range j = Finset.range ((j - 1) + 1) := by congr 1; omega
    rw [hrg, Finset.sum_range_succ', pow_one, Nat.choose_one_right]
    ring
  set T : ℕ := ∑ r ∈ Finset.range (j - 1), d ^ r * b ^ (j - (r + 2)) * j.choose (r + 2)
  have htail :
      (∑ r ∈ Finset.range (j - 1), d ^ (r + 2) * b ^ (j - (r + 2)) * j.choose (r + 2)) =
      d * (d * T) := by
    dsimp only [T]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [show r + 2 = r + 1 + 1 by omega, pow_succ, pow_succ]
    ring
  have hdiff_eq : c ^ j - b ^ j = d * (j * b ^ (j - 1) + d * T) := by
    have h1 : c ^ j = d * (j * b ^ (j - 1) + d * T) + b ^ j := by
      rw [hpeel1, hpeel2, htail]; ring
    omega
  have hPhi_mul : d * Phi = c ^ j - b ^ j := phi_mul_sub c b hlt j (by omega)
  have hPhi_eq : Phi = j * b ^ (j - 1) + d * T :=
    Nat.eq_of_mul_eq_mul_left hd_pos (hPhi_mul.trans hdiff_eq)
  have hT_dvd : j ∣ d → j ∣ T := fun hjd => by
    apply Finset.dvd_sum
    intro r hr
    have hr_lt : r < j - 1 := Finset.mem_range.mp hr
    by_cases hlast : r + 2 < j
    · exact dvd_mul_of_dvd_right (hj.dvd_choose_self (by omega) hlast) _
    · have hr_pos : 1 ≤ r := by omega
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hjd (by omega)) _) _
  have hPhi_iff : j ∣ Phi ↔ j ∣ d := by
    set Smid : ℕ := ∑ r ∈ Finset.range (j - 2), d ^ r * b ^ (j - (r + 2)) * j.choose (r + 2)
    have hSmid_dvd : j ∣ Smid := by
      apply Finset.dvd_sum
      intro r hr
      have hr_lt : r < j - 2 := Finset.mem_range.mp hr
      exact dvd_mul_of_dvd_right (hj.dvd_choose_self (by omega) (by omega)) _
    have hT_peel : T = Smid + d ^ (j - 2) := by
      dsimp only [T, Smid]
      have hrg : Finset.range (j - 1) = Finset.range ((j - 2) + 1) := by congr 1; omega
      rw [hrg, Finset.sum_range_succ, show j - 2 + 2 = j by omega,
        Nat.sub_self, pow_zero, mul_one, Nat.choose_self, mul_one]
    have hPhi_split : Phi = j * b ^ (j - 1) + d * Smid + d ^ (j - 1) := by
      have hd_pow : d * d ^ (j - 2) = d ^ (j - 1) := by
        rw [Nat.mul_comm, ← pow_succ, show j - 2 + 1 = j - 1 by omega]
      rw [hPhi_eq, hT_peel, Nat.mul_add, hd_pow, Nat.add_assoc]
    have hpref_dvd : j ∣ j * b ^ (j - 1) + d * Smid :=
      Nat.dvd_add (dvd_mul_right j _) (dvd_mul_of_dvd_right hSmid_dvd d)
    constructor
    · intro hjPhi
      have hjd_pow : j ∣ d ^ (j - 1) := by
        have hsub : d ^ (j - 1) = Phi - (j * b ^ (j - 1) + d * Smid) := by omega
        rw [hsub]; exact Nat.dvd_sub hjPhi hpref_dvd
      exact hj.dvd_of_dvd_pow hjd_pow
    · intro hjd
      rw [hPhi_split]
      exact Nat.dvd_add hpref_dvd (dvd_pow hjd (by omega))
  exact ⟨T, hPhi_eq, hT_dvd, hPhi_iff⟩

private theorem phi_odd {b c j : ℕ} (hbc : b.Coprime c) (hj_odd : Odd j) :
    Odd (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) := by
  have hstep_gen : ∀ m : ℕ,
      (∑ k ∈ Finset.range (m + 1), c ^ k * b ^ (m - k)) =
      b * (∑ k ∈ Finset.range m, c ^ k * b ^ (m - 1 - k)) + c ^ m := by
    intro m
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ]
    ring
  have hj1 : 1 ≤ j := by obtain ⟨m, rfl⟩ := hj_odd; omega
  have hj2 : j % 2 = 1 := Nat.odd_iff.mp hj_odd
  have hnot_both : ¬ (b % 2 = 0 ∧ c % 2 = 0) := fun ⟨hb2, hc2⟩ => by
    have h2g : 2 ∣ Nat.gcd b c := Nat.dvd_gcd ⟨b / 2, by omega⟩ ⟨c / 2, by omega⟩
    rw [hbc] at h2g; omega
  apply Nat.odd_iff.mpr
  rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb2 | hb2 <;>
    rcases (by omega : c % 2 = 0 ∨ c % 2 = 1) with hc2 | hc2
  · omega
  · have haux : ∀ n : ℕ, 1 ≤ n → (∑ k ∈ Finset.range n, c ^ k * b ^ (n - 1 - k)) % 2 = 1 := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hcm : c ^ m % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr hc2).pow (n := m))
          have hih := ih (by omega)
          rw [show m + 1 - 1 = m by omega, hstep_gen m, Nat.add_mod, Nat.mul_mod, hb2, hih, hcm]
    exact haux j hj1
  · have haux : ∀ n : ℕ, 1 ≤ n → (∑ k ∈ Finset.range n, c ^ k * b ^ (n - 1 - k)) % 2 = 1 := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hcm : c ^ m % 2 = 0 := by
            obtain ⟨q, hq⟩ : ∃ q, c = 2 * q := ⟨c / 2, by omega⟩
            obtain ⟨t, ht⟩ : 2 ∣ c ^ m := dvd_pow ⟨q, hq⟩ hm0
            omega
          have hih := ih (by omega)
          rw [show m + 1 - 1 = m by omega, hstep_gen m, Nat.add_mod, Nat.mul_mod, hb2, hih, hcm]
    exact haux j hj1
  · have haux : ∀ n : ℕ, (∑ k ∈ Finset.range n, c ^ k * b ^ (n - 1 - k)) % 2 = n % 2 := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hcm : c ^ m % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr hc2).pow (n := m))
          rw [show m + 1 - 1 = m by omega, hstep_gen m, Nat.add_mod, Nat.mul_mod, hb2, ih, hcm]
          omega
    rw [haux j, hj2]

private theorem descent_4jj {a b c j : ℕ} (ha : 0 < a) (_hb : 0 < b) (hab : a.Coprime b)
    (hbc : b.Coprime c) (hj : j.Prime) (hj_odd : Odd j) (hj5 : 5 ≤ j)
    (heq : a ^ 4 + b ^ j = c ^ j) :
    b < c ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Odd v ∧ ¬ j ∣ v ∧ u.Coprime v ∧
      ((¬ j ∣ a ∧ u * v = a ∧ c - b = u ^ 4 ∧
          (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) = v ^ 4) ∨
        (j ∣ a ∧ j * u * v = a ∧ c - b = j ^ 3 * u ^ 4 ∧
          (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) = j * v ^ 4)) := by
  have hlt : b < c := by
    by_contra hge
    have : c ^ j ≤ b ^ j := Nat.pow_le_pow_left (by omega) j
    have : 0 < a ^ 4 := pow_pos ha 4
    omega
  refine ⟨hlt, ?_⟩
  set d : ℕ := c - b
  set Phi : ℕ := ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hprod : d * Phi = a ^ 4 := by
    have h1 := phi_mul_sub c b hlt j (by omega)
    have h2 : c ^ j - b ^ j = a ^ 4 := by omega
    exact h1.trans h2
  have hPhi_pos : 0 < Phi := by
    by_contra h0; have : Phi = 0 := by omega
    rw [this, mul_zero] at hprod
    have : 0 < a ^ 4 := pow_pos ha 4
    omega
  have hPhi_odd : Odd Phi := phi_odd hbc hj_odd
  obtain ⟨T, hPhi_eq, hT_dvd, hPhi_iff⟩ := phi_binom_expansion hlt hj hj5
  change Phi = j * b ^ (j - 1) + d * T at hPhi_eq
  change j ∣ d → j ∣ T at hT_dvd
  change j ∣ Phi ↔ j ∣ d at hPhi_iff
  have hprime_dvd : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ Phi → q = j := by
    intro q hq hqd hqPhi
    have hq_jb : q ∣ j * b ^ (j - 1) := by
      have h1 : j * b ^ (j - 1) = Phi - d * T := by omega
      rw [h1]; exact Nat.dvd_sub hqPhi (dvd_mul_of_dvd_left hqd T)
    rcases hq.dvd_mul.mp hq_jb with hqj | hqb
    · exact (Nat.prime_dvd_prime_iff_eq hq hj).mp hqj
    · exfalso
      have hqb' : q ∣ b := hq.dvd_of_dvd_pow hqb
      have hqc' : q ∣ c := by
        have : c = b + d := by dsimp only [d]; omega
        rw [this]; exact Nat.dvd_add hqb' hqd
      exact hq.ne_one (Nat.eq_one_of_dvd_one (hbc ▸ Nat.dvd_gcd hqb' hqc'))
  by_cases hja : j ∣ a
  · have hj_not_b : ¬ j ∣ b := fun hjb => by
      have hjg : j ∣ Nat.gcd a b := Nat.dvd_gcd hja hjb
      rw [hab] at hjg
      exact hj.ne_one (Nat.eq_one_of_dvd_one hjg)
    have hjd : j ∣ d := by
      have hja4 : j ∣ d * Phi := by rw [hprod]; exact dvd_pow hja (by decide)
      rcases hj.dvd_mul.mp hja4 with h | h
      · exact h
      · exact hPhi_iff.mp h
    have hjPhi : j ∣ Phi := hPhi_iff.mpr hjd
    obtain ⟨Q, hQ⟩ := hjPhi
    have hj_not_Q : ¬ j ∣ Q := fun ⟨Q₂, hQ₂⟩ => by
      have hj2Phi : j ^ 2 ∣ Phi := ⟨Q₂, by rw [hQ, hQ₂]; ring⟩
      have hj2_dT : j ^ 2 ∣ d * T := by
        rw [sq]; exact mul_dvd_mul hjd (hT_dvd hjd)
      have hj2_jb : j ^ 2 ∣ j * b ^ (j - 1) := by
        have : j * b ^ (j - 1) = Phi - d * T := by omega
        rw [this]; exact Nat.dvd_sub hj2Phi hj2_dT
      obtain ⟨m, hm⟩ := hj2_jb
      have hjb_pow : j ∣ b ^ (j - 1) := ⟨m, by
        have h1 : j * b ^ (j - 1) = j * (j * m) := by rw [hm]; ring
        exact Nat.eq_of_mul_eq_mul_left hj.pos h1⟩
      exact hj_not_b (hj.dvd_of_dvd_pow hjb_pow)
    obtain ⟨a₁, ha₁⟩ := hja
    have hdQ : d * Q = j ^ 3 * a₁ ^ 4 := by
      have h1 : j * (d * Q) = j * (j ^ 3 * a₁ ^ 4) := by
        calc j * (d * Q) = d * (j * Q) := by ring
          _ = d * Phi := by rw [hQ]
          _ = a ^ 4 := hprod
          _ = (j * a₁) ^ 4 := by rw [ha₁]
          _ = j * (j ^ 3 * a₁ ^ 4) := by ring
      exact Nat.eq_of_mul_eq_mul_left hj.pos h1
    have hcop_j3_Q : (j ^ 3).Coprime Q :=
      ((Nat.Prime.coprime_iff_not_dvd hj).mpr hj_not_Q).pow_left 3
    have hj3_d : j ^ 3 ∣ d := hcop_j3_Q.dvd_of_dvd_mul_right ⟨a₁ ^ 4, hdQ⟩
    obtain ⟨P, hP⟩ := hj3_d
    have hPQ : P * Q = a₁ ^ 4 := by
      have h1 : j ^ 3 * (P * Q) = j ^ 3 * a₁ ^ 4 := by
        rw [← mul_assoc, ← hP]; exact hdQ
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hj.pos 3) h1
    have hcop_PQ : P.Coprime Q := Nat.coprime_of_dvd fun q hq hqP hqQ => by
      have hqd : q ∣ d := by rw [hP]; exact dvd_mul_of_dvd_right hqP (j ^ 3)
      have hqPhi : q ∣ Phi := by rw [hQ]; exact dvd_mul_of_dvd_right hqQ j
      have hqj : q = j := hprime_dvd q hq hqd hqPhi
      rw [hqj] at hqQ
      exact hj_not_Q hqQ
    obtain ⟨u, v, hu_eq, hv_eq⟩ := coprime_mul_eq_pow_both hcop_PQ hPQ
    have hu_pos : 0 < u := by
      by_contra h0; have : u = 0 := by omega
      rw [this] at hu_eq; rw [hu_eq] at hP
      simp only [zero_pow (by decide : 4 ≠ 0), mul_zero] at hP; omega
    have hv_pos : 0 < v := by
      by_contra h0; have : v = 0 := by omega
      rw [this] at hv_eq; rw [hv_eq] at hQ
      simp only [zero_pow (by decide : 4 ≠ 0), mul_zero] at hQ; omega
    have hv_odd : Odd v := by
      by_contra hne
      have h1 : Even (v ^ 4) := (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by decide)
      obtain ⟨t, ht⟩ := h1
      have h2 : Even Phi := ⟨j * t, by rw [hQ, hv_eq, ht]; ring⟩
      exact not_even_and_odd h2 hPhi_odd
    have hj_not_v : ¬ j ∣ v := fun h => hj_not_Q (by rw [hv_eq]; exact dvd_pow h (by decide))
    have hcop_uv : u.Coprime v := Nat.coprime_of_dvd fun q hq hqu hqv =>
      hq.ne_one (Nat.eq_one_of_dvd_one (hcop_PQ ▸
        Nat.dvd_gcd (hu_eq ▸ dvd_pow hqu (by decide)) (hv_eq ▸ dvd_pow hqv (by decide))))
    have hprod_a : j * u * v = a := by
      have hpow : (u * v) ^ 4 = a₁ ^ 4 := by rw [mul_pow, ← hu_eq, ← hv_eq, hPQ]
      have huv_a₁ : u * v = a₁ := pow_eq_pow_imp_eq (by decide) hpow
      rw [ha₁, ← huv_a₁]; ring
    exact ⟨u, v, hu_pos, hv_pos, hv_odd, hj_not_v, hcop_uv,
      Or.inr ⟨⟨a₁, ha₁⟩, hprod_a, by rw [← hu_eq]; exact hP, by rw [← hv_eq]; exact hQ⟩⟩
  · have hcop_dPhi : d.Coprime Phi := Nat.coprime_of_dvd fun q hq hqd hqPhi => by
      have hqj : q = j := hprime_dvd q hq hqd hqPhi
      rw [hqj] at hqd
      have hja4 : j ∣ a ^ 4 := by rw [← hprod]; exact dvd_mul_of_dvd_left hqd Phi
      exact hja (hj.dvd_of_dvd_pow hja4)
    obtain ⟨u, v, hu_eq, hv_eq⟩ := coprime_mul_eq_pow_both hcop_dPhi hprod
    have hu_pos : 0 < u := by
      by_contra h0; have : u = 0 := by omega
      rw [this] at hu_eq; omega
    have hv_pos : 0 < v := by
      by_contra h0; have : v = 0 := by omega
      rw [this] at hv_eq; omega
    have hv_odd : Odd v := by
      by_contra hne
      have h1 : Even (v ^ 4) := (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by decide)
      exact not_even_and_odd (hv_eq ▸ h1) hPhi_odd
    have hj_not_v : ¬ j ∣ v := fun h => hja (hj.dvd_of_dvd_pow
      (by rw [← hprod, hv_eq]; exact dvd_mul_of_dvd_right (dvd_pow h (by decide)) d))
    have hcop_uv : u.Coprime v := Nat.coprime_of_dvd fun q hq hqu hqv =>
      hq.ne_one (Nat.eq_one_of_dvd_one (hcop_dPhi ▸
        Nat.dvd_gcd (hu_eq ▸ dvd_pow hqu (by decide)) (hv_eq ▸ dvd_pow hqv (by decide))))
    have hprod_a : u * v = a :=
      pow_eq_pow_imp_eq (n := 4) (by decide) (by rw [mul_pow, ← hu_eq, ← hv_eq, hprod])
    exact ⟨u, v, hu_pos, hv_pos, hv_odd, hj_not_v, hcop_uv,
      Or.inl ⟨hja, hprod_a, hu_eq, hv_eq⟩⟩

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 a b c i j r ha hb hc hab hexp ⟨hrp, hrodd⟩ hcop hsz hpar hmodc heq
  rcases hexp with ⟨rfl, rfl⟩ | ⟨rfl, hjp, hjodd, hj5⟩
  · by_cases hr3 : r = 3
    · subst hr3
      rcases descent_343 ha hb hab hcop.1 heq with
        ⟨u, v, t, hu, hv, hlt, hv_odd, h3u, h3v, huv, htu, heq1⟩ |
        ⟨u, v, t, hu, hv, hlt, hv_odd, h3v, h3t, huv, htu, heq2⟩
      · exact h1 u v t hu hv hv_odd h3v huv htu (Or.inl ⟨hlt, h3u, heq1⟩)
      · exact h1 u v t hu hv hv_odd h3v huv htu (Or.inr ⟨hlt, h3t, heq2⟩)
    · have hr5 : 5 ≤ r := by
        have hr2 : 2 ≤ r := hrp.two_le
        obtain ⟨k, hk⟩ := hrodd
        omega
      have ha_c8 : Even a → c % 8 = 1 := fun heva => by
        have hbc_odd : Odd b ∧ Odd c := by
          rcases hpar with ⟨_, hbo, hco⟩ | ⟨hao, _, _⟩ | ⟨hao, _, _⟩
          · exact ⟨hbo, hco⟩
          · exact False.elim (not_even_and_odd heva hao)
          · exact False.elim (not_even_and_odd heva hao)
        have ha8 : a ^ 3 % 8 = 0 := even_pow_mod8 heva (by omega)
        have hb8 : b ^ 4 % 8 = 1 := by
          have := odd_pow4_mod16 hbc_odd.1; omega
        have hc8 : c ^ r % 8 = c % 8 := odd_pow_odd_mod8 hbc_odd.2 hrodd
        have h := congrArg (fun x => x % 8) heq
        rw [Nat.add_mod, ha8, hb8, hc8] at h
        omega
      have hb_ac : Even b → a % 8 = c % 8 ∧ a ^ 3 % 16 = c ^ r % 16 := fun hevb => by
        have hac_odd : Odd a ∧ Odd c := by
          rcases hpar with ⟨_, hbo, _⟩ | ⟨hao, _, hco⟩ | ⟨_, hbo, _⟩
          · exact False.elim (not_even_and_odd hevb hbo)
          · exact ⟨hao, hco⟩
          · exact False.elim (not_even_and_odd hevb hbo)
        have hb16 : b ^ 4 % 16 = 0 := even_pow_mod16 hevb (by omega)
        have h16 := congrArg (fun x => x % 16) heq
        rw [Nat.add_mod, hb16, add_zero] at h16
        have h16' : a ^ 3 % 16 = c ^ r % 16 := by omega
        have h8 : a ^ 3 % 8 = c ^ r % 8 := by omega
        rw [odd_pow_odd_mod8 hac_odd.1 (by decide : Odd 3), odd_pow_odd_mod8 hac_odd.2 hrodd] at h8
        exact ⟨h8, h16'⟩
      have hc_a16 : Even c → a % 16 = 15 := fun hevc => by
        have hab_odd : Odd a ∧ Odd b := by
          rcases hpar with ⟨_, _, hco⟩ | ⟨_, _, hco⟩ | ⟨hao, hbo, _⟩
          · exact False.elim (not_even_and_odd hevc hco)
          · exact False.elim (not_even_and_odd hevc hco)
          · exact ⟨hao, hbo⟩
        have ha8 : a % 8 = 7 := (hmodc hevc).2 rfl
        have ha16 : a ^ 3 % 16 = a % 16 := pow_odd_mod16_of_mod8 (Or.inr ha8) (by decide : Odd 3)
        have hb16 : b ^ 4 % 16 = 1 := odd_pow4_mod16 hab_odd.2
        have hc16 : c ^ r % 16 = 0 := even_pow_mod16 hevc (by omega)
        have h := congrArg (fun x => x % 16) heq
        rw [Nat.add_mod, ha16, hb16, hc16] at h
        omega
      exact h2 a b c r ha hb hc hab hrp hrodd hr5 hcop hsz hpar ha_c8 hb_ac hc_a16 heq
  · have ha_bc : Even a → b % 8 = c % 8 ∧ b ^ j % 16 = c ^ r % 16 := fun heva => by
      have hbc_odd : Odd b ∧ Odd c := by
        rcases hpar with ⟨_, hbo, hco⟩ | ⟨hao, _, _⟩ | ⟨hao, _, _⟩
        · exact ⟨hbo, hco⟩
        · exact False.elim (not_even_and_odd heva hao)
        · exact False.elim (not_even_and_odd heva hao)
      have ha16 : a ^ 4 % 16 = 0 := even_pow_mod16 heva (by omega)
      have h16 := congrArg (fun x => x % 16) heq
      rw [Nat.add_mod, ha16, zero_add] at h16
      have h16' : b ^ j % 16 = c ^ r % 16 := by omega
      have h8 : b ^ j % 8 = c ^ r % 8 := by omega
      rw [odd_pow_odd_mod8 hbc_odd.1 hjodd, odd_pow_odd_mod8 hbc_odd.2 hrodd] at h8
      exact ⟨h8, h16'⟩
    have hb_c16 : Even b → c % 16 = 1 := fun hevb => by
      have hac_odd : Odd a ∧ Odd c := by
        rcases hpar with ⟨_, hbo, _⟩ | ⟨hao, _, hco⟩ | ⟨_, hbo, _⟩
        · exact False.elim (not_even_and_odd hevb hbo)
        · exact ⟨hao, hco⟩
        · exact False.elim (not_even_and_odd hevb hbo)
      have ha16 : a ^ 4 % 16 = 1 := odd_pow4_mod16 hac_odd.1
      have hb16 : b ^ j % 16 = 0 := even_pow_mod16 hevb (by omega)
      have h16 := congrArg (fun x => x % 16) heq
      rw [Nat.add_mod, ha16, hb16, add_zero] at h16
      have hcr16 : c ^ r % 16 = 1 := by omega
      have hc8 : c % 8 = 1 := by
        have : c ^ r % 8 = 1 := by omega
        rwa [odd_pow_odd_mod8 hac_odd.2 hrodd] at this
      have hcr16' : c ^ r % 16 = c % 16 := pow_odd_mod16_of_mod8 (Or.inl hc8) hrodd
      omega
    have hc_b8 : Even c → b % 8 = 7 := fun hevc => (hmodc hevc).1 rfl
    have hc_b16 : Even c → 5 ≤ r → b % 16 = 15 := fun hevc hr5 => by
      have hab_odd : Odd a ∧ Odd b := by
        rcases hpar with ⟨_, _, hco⟩ | ⟨_, _, hco⟩ | ⟨hao, hbo, _⟩
        · exact False.elim (not_even_and_odd hevc hco)
        · exact False.elim (not_even_and_odd hevc hco)
        · exact ⟨hao, hbo⟩
      have ha16 : a ^ 4 % 16 = 1 := odd_pow4_mod16 hab_odd.1
      have hb16 : b ^ j % 16 = b % 16 := pow_odd_mod16_of_mod8 (Or.inr (hc_b8 hevc)) hjodd
      have hc16 : c ^ r % 16 = 0 := even_pow_mod16 hevc (by omega)
      have h := congrArg (fun x => x % 16) heq
      rw [Nat.add_mod, ha16, hb16, hc16] at h
      omega
    by_cases hrj : r = j
    · subst hrj
      obtain ⟨hlt, u, v, hu, hv, hv_odd, hjv, huv, hcases⟩ :=
        descent_4jj ha hb hab hcop.2 hjp hjodd hj5 heq
      exact h3 a b c r u v ha hb hlt hab hcop.1 hcop.2 hjp hjodd hj5 hu hv hv_odd hjv huv
        hpar ha_bc hb_c16 (fun hevc => hc_b16 hevc hj5) hcases heq
    · exact h4 a b c j r ha hb hc hab hjp hjodd hj5 hrp hrodd hrj hcop hsz hpar
        ha_bc hb_c16 hc_b8 hc_b16 heq

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1

