import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H1.R2.H3.R1.H1.R1.H1.R1 of step BealConjecture.beal_conjecture.R1.H1.R2.H3.R1.H1.R1.H1
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
Complete Clean-Room 5-Adic Fifth-Power Descent, Cyclotomic `Zsqrtd (-3)` Prime-Factor Law,
and Local Obstruction Reduction of `BealConjecture.beal_conjecture.R1.H1.R2.H3.R1.H1.R1.H1`
(Poonen unramified `(3, 3, 5)` quintic wall:
`(a : ℤ) ^ 5 = (2 * u - v) * (u ^ 4 - 2 * u ^ 3 * v - 6 * u ^ 2 * v ^ 2 + 7 * u * v ^ 3 + v ^ 4)`).

Proves unconditionally inside `Helpers`:
1. **Exact quartic/norm identities:** With `s := 2 * u - v` and
   `Q := u ^ 4 - 2 * u ^ 3 * v - 6 * u ^ 2 * v ^ 2 + 7 * u * v ^ 3 + v ^ 4`:
   * `4 * b = s ^ 2 + 3 * v ^ 2`,
   * `Q = b ^ 2 - 9 * b * v ^ 2 + 9 * v ^ 4 = s ^ 4 - 5 * b * s ^ 2 + 5 * b ^ 2`,
   * `4 * Q = (2 * b - 9 * v ^ 2) ^ 2 - 5 * (3 * v ^ 2) ^ 2`,
   * `16 * Q = s ^ 4 - 30 * s ^ 2 * v ^ 2 + 45 * v ^ 4`,
   * `t = v * (5 * b ^ 2 - 15 * b * v ^ 2 + 9 * v ^ 4)`,
   * `(s * Q) ^ 2 + 3 * t ^ 2 = 4 * b ^ 5`,
   * `5 * b ^ 2 - Q = s ^ 2 * (b + 3 * v ^ 2)` and `4 * Q + 5 * b ^ 2 = (3 * b - 6 * v ^ 2) ^ 2`.
2. **Self-contained `Zsqrtd (-3)` Frobenius cyclotomic prime-factor law:** Every prime
   `q ≠ 5` dividing `Q` satisfies `q % 30 = 1 ∨ q % 30 = 29` (proved purely via binomial
   Frobenius in `Zsqrtd (-3)` mod `q` on `⟨-1, 1⟩` and `⟨s, v⟩ ^ 2`, with zero field extensions).
3. **Exact 5-adic valuation and `ℤ` fifth-power coprime descent** via
   `Int.eq_pow_of_mul_eq_pow_odd_left`, splitting cleanly into three sharpened walls:
   * `H1` (`¬ 5 ∣ a`, unit quartic `Q = 1`): kills `Even a` (via `Q % 8 = 5`) and `a = 1`
     (via `15 * (3 * v ^ 2 + 1) * (v ^ 2 - 1) = 0`), proving `7 ≤ a`, `Odd a`, `70618813 ≤ b`,
     `b % 72 = 1`, `b % 5 ∈ {1, 4}`, `b % 11 ∈ {1, 3}`, and Pell equation
     `(2 * b - 9 * v ^ 2) ^ 2 - 5 * (3 * v ^ 2) ^ 2 = 4`.
   * `H2` (`¬ 5 ∣ a`, nontrivial quartic `Q = d ^ 5`, `d ≠ 1`): exact fifth-power descent
     `2 * u - v = c ^ 5`, `Q = d ^ 5`, `a = c * d`, `d % 30 = 1`, `d ^ 5 % 11 = 1`,
     `29 ≤ d.natAbs`, `2393 ≤ b`, cyclotomic prime law on `d`, and even-`a` lock
     (`2 ∣ a → 32 ∣ 2 * u - v ∧ b % 24 = 19 ∧ d % 8 = 5`).
   * `H3` (`5 ∣ a`, ramified `5 ∥ Q`): exact 5-adic fifth-power descent `2 * u - v = 625 * c ^ 5`,
     `Q = 5 * d ^ 5`, `a = 5 * c * d`, `d % 30 = 29`, `d ^ 5 % 11 = 1`, `59 ≤ d.natAbs`,
     `97657 ≤ b`, `b % 150 ∈ {7, 43}`, `b % 11 ∈ {1, 4}`, `v % 25 ∈ {1, 7, 18, 24}`,
     cyclotomic prime law on `d`, and even-`a` lock
     (`2 ∣ a → 20000 ∣ 2 * u - v ∧ b % 24 = 19 ∧ d % 8 = 1`).
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H1_R1

/-- Unramified unit-quartic wall (`¬ 5 ∣ a`, `Q = 1`): `2 * u - v = a ^ 5`, `a` odd with
`7 ≤ a`, `70618813 ≤ b`, `b % 72 = 1`, `b % 5 ∈ {1, 4}`, `b % 11 ∈ {1, 3}`, and Pell
equation `(2 * b - 9 * v ^ 2) ^ 2 - 5 * (3 * v ^ 2) ^ 2 = 4`. -/
def H1 : Prop :=
  ∀ a b t : ℕ, ∀ u v : ℤ,
    7 ≤ a → Odd a → ¬ 3 ∣ a → ¬ 5 ∣ a → 70618813 ≤ b →
    b % 72 = 1 → (b % 5 = 1 ∨ b % 5 = 4) → (b % 11 = 1 ∨ b % 11 = 3) → 0 < t →
    a.Coprime b → (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    IsCoprime u v → u ^ 2 - u * v + v ^ 2 = (b : ℤ) →
    4 * (b : ℤ) = (a : ℤ) ^ 10 + 3 * v ^ 2 →
    2 * u - v = (a : ℤ) ^ 5 → v ≠ 0 → v % 2 = 1 →
    (2 * (b : ℤ) - 9 * v ^ 2) ^ 2 - 5 * (3 * v ^ 2) ^ 2 = 4 →
    (a : ℤ) ^ 10 + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 5 →
    (t : ℤ) = v * (5 * (b : ℤ) ^ 2 - 15 * (b : ℤ) * v ^ 2 + 9 * v ^ 4) →
    (b : ℤ) ^ 2 - 9 * (b : ℤ) * v ^ 2 + 9 * v ^ 4 ≠ 1

/-- Unramified nontrivial-quartic wall (`¬ 5 ∣ a`, `Q = d ^ 5`, `29 ≤ d.natAbs`): exact
fifth-power descent `2 * u - v = c ^ 5`, `a = c * d`, `2393 ≤ b`, `b % 5 ∈ {1, 4}`,
`b % 11 ∈ {1, 3}`, `d % 30 = 1`, `d ^ 5 % 11 = 1`, cyclotomic prime law on `d`, and
even-`a` lock. -/
def H2 : Prop :=
  ∀ a b t : ℕ, ∀ u v c d : ℤ,
    0 < a → 2393 ≤ b → b % 6 = 1 → (b % 5 = 1 ∨ b % 5 = 4) → (b % 11 = 1 ∨ b % 11 = 3) → 0 < t →
    a.Coprime b → ¬ 3 ∣ a → ¬ 5 ∣ a →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    IsCoprime u v → u ^ 2 - u * v + v ^ 2 = (b : ℤ) →
    IsCoprime c d → c ≠ 0 → 29 ≤ d.natAbs →
    (a : ℤ) = c * d → 2 * u - v = c ^ 5 →
    ¬ (3 : ℤ) ∣ c → ¬ (5 : ℤ) ∣ c → d % 30 = 1 → d ^ 5 % 11 = 1 →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ d → q % 30 = 1 ∨ q % 30 = 29) →
    (2 ∣ a → (32 : ℤ) ∣ 2 * u - v ∧ b % 24 = 19 ∧ d % 8 = 5) →
    (a : ℤ) ^ 10 + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 5 →
    (t : ℤ) = v * (5 * (b : ℤ) ^ 2 - 15 * (b : ℤ) * v ^ 2 + 9 * v ^ 4) →
    (b : ℤ) ^ 2 - 9 * (b : ℤ) * v ^ 2 + 9 * v ^ 4 ≠ d ^ 5

/-- Ramified-at-5 wall (`5 ∣ a`, `5 ∥ Q`): exact 5-adic fifth-power descent
`2 * u - v = 625 * c ^ 5`, `Q = 5 * d ^ 5`, `a = 5 * c * d`, `59 ≤ d.natAbs`, `97657 ≤ b`,
`b % 150 ∈ {7, 43}`, `b % 11 ∈ {1, 4}`, `v % 25 ∈ {1, 7, 18, 24}`, `d % 30 = 29`,
`d ^ 5 % 11 = 1`, cyclotomic prime law on `d`, and even-`a` lock. -/
def H3 : Prop :=
  ∀ a b t : ℕ, ∀ u v c d : ℤ,
    0 < a → 5 ∣ a → 97657 ≤ b → (b % 150 = 7 ∨ b % 150 = 43) → (b % 11 = 1 ∨ b % 11 = 4) → 0 < t →
    a.Coprime b → ¬ 3 ∣ a →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    IsCoprime u v → u ^ 2 - u * v + v ^ 2 = (b : ℤ) →
    IsCoprime (5 * c) d → c ≠ 0 → 59 ≤ d.natAbs →
    (a : ℤ) = 5 * c * d → 2 * u - v = 625 * c ^ 5 →
    ¬ (3 : ℤ) ∣ c → d % 30 = 29 → d ^ 5 % 11 = 1 →
    (v % 25 = 1 ∨ v % 25 = 7 ∨ v % 25 = 18 ∨ v % 25 = 24) →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ d → q % 30 = 1 ∨ q % 30 = 29) →
    (2 ∣ a → (20000 : ℤ) ∣ 2 * u - v ∧ b % 24 = 19 ∧ d % 8 = 1) →
    (a : ℤ) ^ 10 + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 5 →
    (t : ℤ) = v * (5 * (b : ℤ) ^ 2 - 15 * (b : ℤ) * v ^ 2 + 9 * v ^ 4) →
    (b : ℤ) ^ 2 - 9 * (b : ℤ) * v ^ 2 + 9 * v ^ 4 ≠ 5 * d ^ 5

section Helpers

private theorem pow5_inj_int {x y : ℤ} (h : x ^ 5 = y ^ 5) : x = y := by
  have hfac : (x - y) * (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hfac with h0 | h4
  · omega
  · have hsos : 16 * (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4) =
        (4 * x ^ 2 + 2 * x * y + y ^ 2) ^ 2 + (2 * x * y + 3 * y ^ 2) ^ 2 + 6 * y ^ 4 := by
      ring
    have hy4 : y ^ 4 = 0 := by
      nlinarith only [h4, hsos, sq_nonneg (4 * x ^ 2 + 2 * x * y + y ^ 2),
        sq_nonneg (2 * x * y + 3 * y ^ 2), sq_nonneg (y ^ 2)]
    have hy0 : y = 0 := eq_zero_of_pow_eq_zero hy4
    subst hy0
    have hx0 : x ^ 4 = 0 := by linear_combination h4
    have : x = 0 := eq_zero_of_pow_eq_zero hx0
    omega

private theorem isCoprime_int_of_no_common_prime {x y : ℤ}
    (h : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ x → (q : ℤ) ∣ y → False) : IsCoprime x y := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
  apply Nat.coprime_of_dvd
  intro q hq hqx hqy
  exact h q hq (Int.natCast_dvd.mpr hqx) (Int.natCast_dvd.mpr hqy)

private theorem not_dvd_b_of_mod6_ne_one {b q : ℕ}
    (hb_primes : ∀ l : ℕ, l.Prime → l ∣ b → l % 6 = 1) (hq : q.Prime) (hq6 : q % 6 ≠ 1) :
    ¬ q ∣ b := fun hdvd => hq6 (hb_primes q hq hdvd)

private theorem emod_mul_succ_two (m : ℤ) : (m * (m + 1)) % 2 = 0 := by
  have h : (m : ZMod 2) * ((m : ZMod 2) + 1) = 0 := by
    have hchk : ∀ x : ZMod 2, x * (x + 1) = 0 := by decide
    exact hchk (m : ZMod 2)
  have hdvd : (2 : ℤ) ∣ m * (m + 1) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (m * (m + 1)) 2).mp
    push_cast; exact h
  obtain ⟨k, hk⟩ := hdvd; omega

private theorem odd_sq_emod8 {x : ℤ} (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, x = 2 * m + 1 := ⟨x / 2, by omega⟩
  have hme := emod_mul_succ_two m
  have hsq : x ^ 2 = 4 * (m * (m + 1)) + 1 := by rw [hm]; ring
  omega

private theorem pow5_emod3 (x : ℤ) : x ^ 5 % 3 = x % 3 := by
  have h : (x : ZMod 3) ^ 5 = (x : ZMod 3) := by
    have hchk : ∀ z : ZMod 3, z ^ 5 = z := by decide
    exact hchk (x : ZMod 3)
  have hdvd : (3 : ℤ) ∣ x ^ 5 - x := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 5 - x) 3).mp
    push_cast; rw [h, sub_self]
  obtain ⟨k, hk⟩ := hdvd; omega

private theorem pow5_emod5 (x : ℤ) : x ^ 5 % 5 = x % 5 := by
  have h : (x : ZMod 5) ^ 5 = (x : ZMod 5) := by
    have hchk : ∀ z : ZMod 5, z ^ 5 = z := by decide
    exact hchk (x : ZMod 5)
  have hdvd : (5 : ℤ) ∣ x ^ 5 - x := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 5 - x) 5).mp
    push_cast; rw [h, sub_self]
  obtain ⟨k, hk⟩ := hdvd; omega

private theorem pow4_emod5_of_not_dvd {x : ℤ} (hx : x % 5 ≠ 0) : x ^ 4 % 5 = 1 := by
  have hne : (x : ZMod 5) ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 5).mp h0
    omega
  have h : (x : ZMod 5) ^ 4 = 1 := by
    have hchk : ∀ z : ZMod 5, z ≠ 0 → z ^ 4 = 1 := by decide
    exact hchk (x : ZMod 5) hne
  have hdvd : (5 : ℤ) ∣ x ^ 4 - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 4 - 1) 5).mp
    push_cast; rw [h, sub_self]
  obtain ⟨k, hk⟩ := hdvd; omega

private theorem pow5_emod8_of_odd {x : ℤ} (hx : x % 2 = 1) : x ^ 5 % 8 = x % 8 := by
  have hsq := odd_sq_emod8 hx
  obtain ⟨k, hk⟩ : ∃ k : ℤ, x ^ 2 = 8 * k + 1 := ⟨x ^ 2 / 8, by omega⟩
  have hdiff : x ^ 5 - x = 8 * (x * (8 * k ^ 2 + 2 * k)) := by
    have : x ^ 5 - x = x * ((x ^ 2) ^ 2 - 1) := by ring
    rw [this, hk]; ring
  omega

private theorem alg_identities {b t : ℕ} {u v s Q : ℤ}
    (hs : s = 2 * u - v)
    (hQ : Q = u ^ 4 - 2 * u ^ 3 * v - 6 * u ^ 2 * v ^ 2 + 7 * u * v ^ 3 + v ^ 4)
    (hb_eq : u ^ 2 - u * v + v ^ 2 = (b : ℤ))
    (ht_eq : (t : ℤ) = v * (5 * u ^ 4 - 10 * u ^ 3 * v + 5 * u * v ^ 3 - v ^ 4)) :
    4 * (b : ℤ) = s ^ 2 + 3 * v ^ 2 ∧
    Q = (b : ℤ) ^ 2 - 9 * (b : ℤ) * v ^ 2 + 9 * v ^ 4 ∧
    Q = s ^ 4 - 5 * (b : ℤ) * s ^ 2 + 5 * (b : ℤ) ^ 2 ∧
    4 * Q = (2 * (b : ℤ) - 9 * v ^ 2) ^ 2 - 5 * (3 * v ^ 2) ^ 2 ∧
    16 * Q = s ^ 4 - 30 * s ^ 2 * v ^ 2 + 45 * v ^ 4 ∧
    (t : ℤ) = v * (5 * (b : ℤ) ^ 2 - 15 * (b : ℤ) * v ^ 2 + 9 * v ^ 4) ∧
    16 * (t : ℤ) = v * (5 * s ^ 4 - 30 * s ^ 2 * v ^ 2 + 9 * v ^ 4) ∧
    (s * Q) ^ 2 + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 5 ∧
    5 * (b : ℤ) ^ 2 - Q = s ^ 2 * ((b : ℤ) + 3 * v ^ 2) ∧
    4 * Q + 5 * (b : ℤ) ^ 2 = (3 * (b : ℤ) - 6 * v ^ 2) ^ 2 := by
  subst hs; subst hQ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hb_eq]; ring
  · rw [← hb_eq]; ring
  · rw [← hb_eq]; ring
  · rw [← hb_eq]; ring
  · ring
  · rw [ht_eq, ← hb_eq]; ring
  · rw [ht_eq]; ring
  · rw [ht_eq, ← hb_eq]; ring
  · rw [← hb_eq]; ring
  · rw [← hb_eq]; ring

private theorem Q_mod2_mod3 {b : ℕ} {v Q : ℤ} (hb6 : b % 6 = 1)
    (hQbv : Q = (b : ℤ) ^ 2 - 9 * (b : ℤ) * v ^ 2 + 9 * v ^ 4) :
    Q % 2 = 1 ∧ Q % 3 = 1 := by
  have h2 : (Q : ZMod 2) = 1 := by
    have hb2 : (b : ZMod 2) = 1 := by
      rw [← ZMod.natCast_mod b 2, show b % 2 = 1 by omega]; decide
    have hcast := congrArg (Int.cast (R := ZMod 2)) hQbv
    push_cast at hcast; rw [hcast, hb2]
    have hchk : ∀ x : ZMod 2, (1 : ZMod 2) ^ 2 - 9 * 1 * x ^ 2 + 9 * x ^ 4 = 1 := by decide
    exact hchk (v : ZMod 2)
  have h3 : (Q : ZMod 3) = 1 := by
    have hb3 : (b : ZMod 3) = 1 := by
      rw [← ZMod.natCast_mod b 3, show b % 3 = 1 by omega]; decide
    have hcast := congrArg (Int.cast (R := ZMod 3)) hQbv
    push_cast at hcast; rw [hcast, hb3]
    have hchk : ∀ x : ZMod 3, (1 : ZMod 3) ^ 2 - 9 * 1 * x ^ 2 + 9 * x ^ 4 = 1 := by decide
    exact hchk (v : ZMod 3)
  constructor
  · have hdvd : (2 : ℤ) ∣ Q - 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (Q - 1) 2).mp
      push_cast; rw [h2, sub_self]
    obtain ⟨k, hk⟩ := hdvd; omega
  · have hdvd : (3 : ℤ) ∣ Q - 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (Q - 1) 3).mp
      push_cast; rw [h3, sub_self]
    obtain ⟨k, hk⟩ := hdvd; omega

private theorem z3_mul (a b c d : ℤ) :
    (⟨a, b⟩ : Zsqrtd (-3)) * ⟨c, d⟩ = ⟨a * c - 3 * b * d, a * d + b * c⟩ := by
  apply Zsqrtd.ext
  · simp only [Zsqrtd.re_mul]; ring
  · simp only [Zsqrtd.im_mul]

private theorem z3_natCast (n : ℕ) : ((n : ℕ) : Zsqrtd (-3)) = ⟨(n : ℤ), 0⟩ := by
  induction n with
  | zero => apply Zsqrtd.ext <;> simp
  | succ k ih =>
    rw [Nat.cast_succ, ih]
    apply Zsqrtd.ext <;> simp

private theorem z3_re_pow_of_im_zero (a : ℤ) (n : ℕ) :
    ((⟨a, 0⟩ : Zsqrtd (-3)) ^ n) = ⟨a ^ n, 0⟩ := by
  induction n with
  | zero => apply Zsqrtd.ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih, z3_mul]
    apply Zsqrtd.ext <;> dsimp only <;> ring

private theorem z3_im_unit_pow_odd (m : ℕ) :
    ((⟨0, 1⟩ : Zsqrtd (-3)) ^ (2 * m + 1)) = ⟨0, (-3) ^ m⟩ := by
  induction m with
  | zero => apply Zsqrtd.ext <;> simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, ih, sq, z3_mul, z3_mul]
    apply Zsqrtd.ext <;> dsimp only <;> ring

private theorem z3_re_sum {ι : Type*} (s : Finset ι) (f : ι → Zsqrtd (-3)) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem z3_im_sum {ι : Type*} (s : Finset ι) (f : ι → Zsqrtd (-3)) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem z3_mul_mod_congr {q : ℕ} {x₁ y₁ x₂ y₂ : Zsqrtd (-3)}
    (hr1 : (x₁.re : ZMod q) = (y₁.re : ZMod q)) (hi1 : (x₁.im : ZMod q) = (y₁.im : ZMod q))
    (hr2 : (x₂.re : ZMod q) = (y₂.re : ZMod q)) (hi2 : (x₂.im : ZMod q) = (y₂.im : ZMod q)) :
    (((x₁ * x₂).re : ℤ) : ZMod q) = (((y₁ * y₂).re : ℤ) : ZMod q) ∧
    (((x₁ * x₂).im : ℤ) : ZMod q) = (((y₁ * y₂).im : ℤ) : ZMod q) := by
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
  push_cast
  rw [hr1, hi1, hr2, hi2]
  exact ⟨rfl, rfl⟩

private theorem z3_pow_mod_congr {q : ℕ} {x y : Zsqrtd (-3)}
    (hre : (x.re : ZMod q) = (y.re : ZMod q)) (him : (x.im : ZMod q) = (y.im : ZMod q))
    (n : ℕ) :
    (((x ^ n).re : ℤ) : ZMod q) = (((y ^ n).re : ℤ) : ZMod q) ∧
    (((x ^ n).im : ℤ) : ZMod q) = (((y ^ n).im : ℤ) : ZMod q) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact z3_mul_mod_congr ih.1 ih.2 hre him

private theorem sum_range_succ_eq_endpoints {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 0 < n)
    (f : ℕ → M) (hf : ∀ k, 0 < k → k < n → f k = 0) :
    ∑ k ∈ Finset.range (n + 1), f k = f 0 + f n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hzero : ∑ k ∈ Finset.range m, f (k + 1) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    exact hf (k + 1) (by omega) (by omega)
  rw [hzero, zero_add]

private theorem z3_frobenius {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (a b : ℤ) :
    ((((⟨a, b⟩ : Zsqrtd (-3)) ^ q).re : ℤ) : ZMod q) = (a : ZMod q) ∧
    ((((⟨a, b⟩ : Zsqrtd (-3)) ^ q).im : ℤ) : ZMod q) =
      ((-3 : ZMod q) ^ ((q - 1) / 2)) * (b : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have hq_odd : q = 2 * ((q - 1) / 2) + 1 := by
    rcases hq.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hq2
    · omega
  have hq_pos : 0 < q := hq.pos
  have hsplit : (⟨a, b⟩ : Zsqrtd (-3)) = ⟨a, 0⟩ + ⟨0, b⟩ := by
    apply Zsqrtd.ext <;> simp
  have hexp : (⟨a, b⟩ : Zsqrtd (-3)) ^ q =
      ∑ k ∈ Finset.range (q + 1),
        (⟨a, 0⟩ : Zsqrtd (-3)) ^ k * (⟨0, b⟩ : Zsqrtd (-3)) ^ (q - k) *
          ((q.choose k : ℕ) : Zsqrtd (-3)) := by
    rw [hsplit, add_pow]
  have hterm_re : ∀ k, 0 < k → k < q →
      ((((⟨a, 0⟩ : Zsqrtd (-3)) ^ k * (⟨0, b⟩ : Zsqrtd (-3)) ^ (q - k) *
          ((q.choose k : ℕ) : Zsqrtd (-3))).re : ℤ) : ZMod q) = 0 := by
    intro k hk0 hkq
    rw [z3_natCast, Zsqrtd.re_mul]
    simp only [mul_zero, add_zero]
    push_cast
    rw [(ZMod.natCast_eq_zero_iff (q.choose k) q).mpr (hq.dvd_choose_self (by omega) hkq), mul_zero]
  have hterm_im : ∀ k, 0 < k → k < q →
      ((((⟨a, 0⟩ : Zsqrtd (-3)) ^ k * (⟨0, b⟩ : Zsqrtd (-3)) ^ (q - k) *
          ((q.choose k : ℕ) : Zsqrtd (-3))).im : ℤ) : ZMod q) = 0 := by
    intro k hk0 hkq
    rw [z3_natCast, Zsqrtd.im_mul]
    simp only [mul_zero, zero_add]
    push_cast
    rw [(ZMod.natCast_eq_zero_iff (q.choose k) q).mpr (hq.dvd_choose_self (by omega) hkq), mul_zero]
  have hbq : (⟨0, b⟩ : Zsqrtd (-3)) ^ q = ⟨0, (-3) ^ ((q - 1) / 2) * b ^ q⟩ := by
    have hfac : (⟨0, b⟩ : Zsqrtd (-3)) = ⟨b, 0⟩ * ⟨0, 1⟩ := by
      rw [z3_mul]; apply Zsqrtd.ext <;> dsimp only <;> ring
    have hiq : (⟨0, 1⟩ : Zsqrtd (-3)) ^ q = ⟨0, (-3) ^ ((q - 1) / 2)⟩ := by
      conv_lhs => rw [hq_odd]
      exact z3_im_unit_pow_odd ((q - 1) / 2)
    rw [hfac, mul_pow, z3_re_pow_of_im_zero, hiq, z3_mul]
    apply Zsqrtd.ext <;> dsimp only <;> ring
  constructor
  · rw [hexp, z3_re_sum]
    push_cast
    rw [sum_range_succ_eq_endpoints hq_pos _ hterm_re]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.sub_self, mul_one,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
    rw [hbq, z3_re_pow_of_im_zero]
    dsimp only
    push_cast
    rw [zero_add, ZMod.pow_card]
  · rw [hexp, z3_im_sum]
    push_cast
    rw [sum_range_succ_eq_endpoints hq_pos _ hterm_im]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.sub_self, mul_one,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
    rw [hbq, z3_re_pow_of_im_zero]
    dsimp only
    push_cast
    rw [add_zero, ZMod.pow_card]

private theorem prime_dvd_Q_mod30 {a b t q : ℕ} {u v : ℤ}
    (hb6 : b % 6 = 1) (hcop : a.Coprime b)
    (hb_eq : u ^ 2 - u * v + v ^ 2 = (b : ℤ))
    (hq5_common : ∀ l : ℕ, l.Prime → (l : ℤ) ∣ 2 * u - v →
      (l : ℤ) ∣ u ^ 4 - 2 * u ^ 3 * v - 6 * u ^ 2 * v ^ 2 + 7 * u * v ^ 3 + v ^ 4 → l = 5)
    (ht_eq : (t : ℤ) = v * (5 * u ^ 4 - 10 * u ^ 3 * v + 5 * u * v ^ 3 - v ^ 4))
    (heq : (a : ℤ) ^ 5 = (2 * u - v) *
      (u ^ 4 - 2 * u ^ 3 * v - 6 * u ^ 2 * v ^ 2 + 7 * u * v ^ 3 + v ^ 4))
    (hq : q.Prime) (hqQ : (q : ℤ) ∣ u ^ 4 - 2 * u ^ 3 * v - 6 * u ^ 2 * v ^ 2 + 7 * u * v ^ 3 + v ^ 4)
    (hq_ne5 : q ≠ 5) :
    q % 30 = 1 ∨ q % 30 = 29 := by
  set s : ℤ := 2 * u - v
  set Q : ℤ := u ^ 4 - 2 * u ^ 3 * v - 6 * u ^ 2 * v ^ 2 + 7 * u * v ^ 3 + v ^ 4
  obtain ⟨h4b, hQbv, _, _, h16Q, _, h16t, hnorm, _, _⟩ :=
    alg_identities (s := s) (Q := Q) rfl rfl hb_eq ht_eq
  obtain ⟨hQ2, hQ3⟩ := Q_mod2_mod3 hb6 hQbv
  have hq_ne2 : q ≠ 2 := by
    intro h2; subst h2; obtain ⟨k, hk⟩ := hqQ; omega
  have hq_ne3 : q ≠ 3 := by
    intro h3; subst h3; obtain ⟨k, hk⟩ := hqQ; omega
  have hqa : q ∣ a := by
    have h1 : (q : ℤ) ∣ (a : ℤ) ^ 5 := heq ▸ dvd_mul_of_dvd_right hqQ s
    have h2 : q ∣ a ^ 5 := Int.natCast_dvd_natCast.mp (by simpa using h1)
    exact hq.dvd_of_dvd_pow h2
  have hnqb : ¬ q ∣ b := by
    intro hqb
    have hg := Nat.dvd_gcd hqa hqb
    rw [hcop.gcd_eq_one] at hg
    have := hq.two_le
    have := Nat.le_of_dvd (by omega) hg
    omega
  have hnqs : ¬ (q : ℤ) ∣ s := fun hqs => hq_ne5 (hq5_common q hq hqs hqQ)
  have hnqv : ¬ (q : ℤ) ∣ v := by
    intro hqv
    have hqb2 : (q : ℤ) ∣ (b : ℤ) ^ 2 := by
      have h1 : (q : ℤ) ∣ 9 * (b : ℤ) * v ^ 2 :=
        dvd_mul_of_dvd_right (dvd_pow hqv (by omega)) _
      have h2 : (q : ℤ) ∣ 9 * v ^ 4 :=
        dvd_mul_of_dvd_right (dvd_pow hqv (by omega)) _
      have h3 : (b : ℤ) ^ 2 = Q + 9 * (b : ℤ) * v ^ 2 - 9 * v ^ 4 := by linear_combination -hQbv
      rw [h3]
      exact dvd_sub (dvd_add hqQ h1) h2
    have hqb_nat : q ∣ b ^ 2 := Int.natCast_dvd_natCast.mp (by simpa using hqb2)
    exact hnqb (hq.dvd_of_dvd_pow hqb_nat)
  have hq_ge7 : 7 ≤ q := by
    have h2 := hq.two_le
    have : q ≠ 4 := fun h => by subst h; exact absurd hq (by decide)
    have : q ≠ 6 := fun h => by subst h; exact absurd hq (by decide)
    omega
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have := Nat.le_of_dvd (by omega) hd
    omega
  have h3ne : (3 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h)
    have := Nat.le_of_dvd (by omega) hd
    omega
  have h4ne : (4 : ZMod q) ≠ 0 := by
    rw [show (4 : ZMod q) = 2 * 2 by ring]; exact mul_ne_zero h2ne h2ne
  have h16ne : (16 : ZMod q) ≠ 0 := by
    rw [show (16 : ZMod q) = 2 ^ 4 by ring]; exact pow_ne_zero 4 h2ne
  have h256ne : (256 : ZMod q) ≠ 0 := by
    rw [show (256 : ZMod q) = 2 ^ 8 by ring]; exact pow_ne_zero 8 h2ne
  have h36ne : (36 : ZMod q) ≠ 0 := by
    rw [show (36 : ZMod q) = 2 ^ 2 * 3 ^ 2 by ring]
    exact mul_ne_zero (pow_ne_zero 2 h2ne) (pow_ne_zero 2 h3ne)
  have h144ne : (144 : ZMod q) ≠ 0 := by
    rw [show (144 : ZMod q) = 2 ^ 4 * 3 ^ 2 by ring]
    exact mul_ne_zero (pow_ne_zero 4 h2ne) (pow_ne_zero 2 h3ne)
  have hbne : (b : ZMod q) ≠ 0 := fun h => hnqb ((ZMod.natCast_eq_zero_iff b q).mp h)
  have hsne : (s : ZMod q) ≠ 0 := fun h => hnqs ((ZMod.intCast_zmod_eq_zero_iff_dvd s q).mp h)
  have hvne : (v : ZMod q) ≠ 0 := fun h => hnqv ((ZMod.intCast_zmod_eq_zero_iff_dvd v q).mp h)
  have hQ0 : (Q : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Q q).mpr hqQ
  have h16Q0 : (s : ZMod q) ^ 4 - 30 * (s : ZMod q) ^ 2 * (v : ZMod q) ^ 2 +
      45 * (v : ZMod q) ^ 4 = 0 := by
    have h := congrArg (Int.cast (R := ZMod q)) h16Q
    push_cast at h
    rw [hQ0, mul_zero] at h
    exact h.symm
  have h3t2 : (3 : ZMod q) * (t : ZMod q) ^ 2 = 4 * (b : ZMod q) ^ 5 := by
    have h := congrArg (Int.cast (R := ZMod q)) hnorm
    push_cast at h
    rw [hQ0, mul_zero, zero_pow (by omega), zero_add] at h
    exact h
  have h3t2_ne : (3 : ZMod q) * (t : ZMod q) ^ 2 ≠ 0 := by
    rw [h3t2]
    exact mul_ne_zero h4ne (pow_ne_zero 5 hbne)
  have htne : (t : ZMod q) ≠ 0 := by
    intro ht0
    rw [ht0, zero_pow (by omega), mul_zero] at h3t2_ne
    exact h3t2_ne rfl
  let z : Zsqrtd (-3) := ⟨s, v⟩
  let w : Zsqrtd (-3) := z * z
  let wbar : Zsqrtd (-3) := ⟨s ^ 2 - 3 * v ^ 2, -(2 * s * v)⟩
  have hw_eq : w = ⟨s ^ 2 - 3 * v ^ 2, 2 * s * v⟩ := by
    dsimp only [w, z]
    rw [z3_mul]
    apply Zsqrtd.ext <;> dsimp only <;> ring
  have hw_mul_bar : w * wbar = ⟨(4 * (b : ℤ)) ^ 2, 0⟩ := by
    rw [hw_eq, z3_mul]
    apply Zsqrtd.ext <;> dsimp only
    · rw [h4b]; ring
    · ring
  have hz5 : z ^ 5 = ⟨16 * s * Q, 16 * (t : ℤ)⟩ := by
    have hp : z ^ 5 = (z * z) * (z * z) * z := by ring
    rw [hp]
    dsimp only [z]
    rw [z3_mul, z3_mul, z3_mul]
    apply Zsqrtd.ext <;> dsimp only
    · linear_combination -s * h16Q
    · linear_combination -h16t
  have hz5_mod : ((z ^ 5).re : ZMod q) = ((⟨0, 16 * (t : ℤ)⟩ : Zsqrtd (-3)).re : ZMod q) ∧
      ((z ^ 5).im : ZMod q) = ((⟨0, 16 * (t : ℤ)⟩ : Zsqrtd (-3)).im : ZMod q) := by
    rw [hz5]
    dsimp only
    push_cast
    rw [hQ0, mul_zero]
    exact ⟨rfl, rfl⟩
  let lam : ℤ := -3 * (16 * (t : ℤ)) ^ 2
  have hlam_ne : (lam : ZMod q) ≠ 0 := by
    dsimp only [lam]
    push_cast
    have : -(3 : ZMod q) * (16 * (t : ZMod q)) ^ 2 = -(256 * ((3 : ZMod q) * (t : ZMod q) ^ 2)) := by
      ring
    rw [this]
    exact neg_ne_zero.mpr (mul_ne_zero h256ne h3t2_ne)
  have hw5_mod : (((w ^ 5).re : ℤ) : ZMod q) = ((⟨lam, 0⟩ : Zsqrtd (-3)).re : ZMod q) ∧
      (((w ^ 5).im : ℤ) : ZMod q) = ((⟨lam, 0⟩ : Zsqrtd (-3)).im : ZMod q) := by
    have hw5 : w ^ 5 = z ^ 5 * z ^ 5 := by dsimp only [w]; ring
    rw [hw5]
    have hm := z3_mul_mod_congr hz5_mod.1 hz5_mod.2 hz5_mod.1 hz5_mod.2
    constructor
    · refine hm.1.trans ?_
      rw [z3_mul]; dsimp only [lam]; push_cast; ring
    · refine hm.2.trans ?_
      rw [z3_mul]; dsimp only; push_cast; ring
  have h5_dvd_of_im_zero : ∀ m : ℕ, (((w ^ m).im : ℤ) : ZMod q) = 0 → m % 5 = 0 := by
    intro m hm0
    have hsplit : w ^ m = (w ^ 5) ^ (m / 5) * w ^ (m % 5) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    have hpow5 := z3_pow_mod_congr hw5_mod.1 hw5_mod.2 (m / 5)
    rw [z3_re_pow_of_im_zero] at hpow5
    have hmul := z3_mul_mod_congr hpow5.1 hpow5.2
      (rfl : ((w ^ (m % 5)).re : ZMod q) = _) (rfl : ((w ^ (m % 5)).im : ZMod q) = _)
    rw [← hsplit, hm0] at hmul
    have him_eq : (((⟨lam ^ (m / 5), 0⟩ : Zsqrtd (-3)) * w ^ (m % 5)).im : ℤ) =
        lam ^ (m / 5) * (w ^ (m % 5)).im := by
      simp only [Zsqrtd.im_mul]; ring
    rw [him_eq] at hmul
    push_cast at hmul
    have hrm0 : (((w ^ (m % 5)).im : ℤ) : ZMod q) = 0 := by
      rcases mul_eq_zero.mp hmul.2.symm with h | h
      · exact absurd h (pow_ne_zero (m / 5) hlam_ne)
      · exact h
    have hr_lt : m % 5 < 5 := Nat.mod_lt m (by omega)
    have hr_cases : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
    rcases hr_cases with h0 | h1 | h2 | h3 | h4
    · exact h0
    · rw [h1, pow_one, hw_eq] at hrm0
      dsimp only at hrm0; push_cast at hrm0
      exact absurd hrm0 (mul_ne_zero (mul_ne_zero h2ne hsne) hvne)
    · rw [h2, sq, hw_eq, z3_mul] at hrm0
      dsimp only at hrm0; push_cast at hrm0
      have hf : (4 : ZMod q) * (s : ZMod q) * (v : ZMod q) *
          ((s : ZMod q) ^ 2 - 3 * (v : ZMod q) ^ 2) = 0 := by linear_combination hrm0
      have hs2 : (s : ZMod q) ^ 2 = 3 * (v : ZMod q) ^ 2 := by
        rcases mul_eq_zero.mp hf with h | h
        · exact absurd h (mul_ne_zero (mul_ne_zero h4ne hsne) hvne)
        · linear_combination h
      have hbad : (36 : ZMod q) * (v : ZMod q) ^ 4 = 0 := by
        have hsq : (s : ZMod q) ^ 4 = 9 * (v : ZMod q) ^ 4 := by
          rw [show (s : ZMod q) ^ 4 = ((s : ZMod q) ^ 2) ^ 2 by ring, hs2]; ring
        linear_combination -h16Q0 + hsq - 30 * (v : ZMod q) ^ 2 * hs2
      exact absurd hbad (mul_ne_zero h36ne (pow_ne_zero 4 hvne))
    · have hw3 : w ^ 3 = z ^ 5 * z := by dsimp only [w]; ring
      rw [h3, hw3] at hrm0
      have hm3 := z3_mul_mod_congr hz5_mod.1 hz5_mod.2 (rfl : (z.re : ZMod q) = _)
        (rfl : (z.im : ZMod q) = _)
      rw [hrm0] at hm3
      have him3 : ((⟨0, 16 * (t : ℤ)⟩ : Zsqrtd (-3)) * z).im = 16 * (t : ℤ) * s := by
        dsimp only [z]; rw [z3_mul]; dsimp only; ring
      rw [him3] at hm3
      push_cast at hm3
      exact absurd hm3.2.symm (mul_ne_zero (mul_ne_zero h16ne htne) hsne)
    · have hw4 : w ^ 4 = z ^ 5 * (z * z * z) := by dsimp only [w]; ring
      rw [h4, hw4] at hrm0
      have hz3 : z * z * z = ⟨s * (s ^ 2 - 9 * v ^ 2), v * (3 * s ^ 2 - 3 * v ^ 2)⟩ := by
        dsimp only [z]; rw [z3_mul, z3_mul]; apply Zsqrtd.ext <;> dsimp only <;> ring
      have hm4 := z3_mul_mod_congr hz5_mod.1 hz5_mod.2 (rfl : ((z * z * z).re : ZMod q) = _)
        (rfl : ((z * z * z).im : ZMod q) = _)
      rw [hrm0, hz3] at hm4
      have him4 : ((⟨0, 16 * (t : ℤ)⟩ : Zsqrtd (-3)) *
          ⟨s * (s ^ 2 - 9 * v ^ 2), v * (3 * s ^ 2 - 3 * v ^ 2)⟩).im =
          16 * (t : ℤ) * s * (s ^ 2 - 9 * v ^ 2) := by
        rw [z3_mul]; dsimp only; ring
      rw [him4] at hm4
      push_cast at hm4
      have hs2 : (s : ZMod q) ^ 2 = 9 * (v : ZMod q) ^ 2 := by
        rcases mul_eq_zero.mp hm4.2.symm with h | h
        · exact absurd h (mul_ne_zero (mul_ne_zero h16ne htne) hsne)
        · linear_combination h
      have hbad : (144 : ZMod q) * (v : ZMod q) ^ 4 = 0 := by
        have hsq : (s : ZMod q) ^ 4 = 81 * (v : ZMod q) ^ 4 := by
          rw [show (s : ZMod q) ^ 4 = ((s : ZMod q) ^ 2) ^ 2 by ring, hs2]; ring
        linear_combination -h16Q0 + hsq - 30 * (v : ZMod q) ^ 2 * hs2
      exact absurd hbad (mul_ne_zero h144ne (pow_ne_zero 4 hvne))
  have hq_odd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hq_ne2
    · exact hodd
  have hq3_ne0 : q % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    rcases hq.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have heps_sq : ((-3 : ZMod q) ^ ((q - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show (q - 1) / 2 * 2 = q - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr h3ne)
  have heps_pm : (-3 : ZMod q) ^ ((q - 1) / 2) = 1 ∨ (-3 : ZMod q) ^ ((q - 1) / 2) = -1 := by
    have hfac : ((-3 : ZMod q) ^ ((q - 1) / 2) - 1) * ((-3 : ZMod q) ^ ((q - 1) / 2) + 1) = 0 := by
      linear_combination heps_sq
    rcases mul_eq_zero.mp hfac with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hzeta3 : (⟨-1, 1⟩ : Zsqrtd (-3)) ^ 3 = ⟨8, 0⟩ := by
    rw [show (⟨-1, 1⟩ : Zsqrtd (-3)) ^ 3 = ⟨-1, 1⟩ * ⟨-1, 1⟩ * ⟨-1, 1⟩ by ring, z3_mul, z3_mul]
    apply Zsqrtd.ext <;> dsimp only <;> ring
  have hzeta_frob := z3_frobenius hq hq_ne2 (-1) 1
  have hw_frob := z3_frobenius hq hq_ne2 (s ^ 2 - 3 * v ^ 2) (2 * s * v)
  rw [← hw_eq] at hw_frob
  rcases heps_pm with heps1 | hepsm1
  · have hq3 : q % 3 = 1 := by
      by_contra hne
      have hq32 : q % 3 = 2 := by omega
      have hzp : (⟨-1, 1⟩ : Zsqrtd (-3)) ^ q =
          ⟨8 ^ (q / 3), 0⟩ * (⟨-1, 1⟩ * ⟨-1, 1⟩) := by
        rw [← z3_re_pow_of_im_zero, ← hzeta3, ← pow_mul, ← sq, ← pow_add,
          show 3 * (q / 3) + 2 = q by omega]
      rw [z3_mul, z3_mul] at hzp
      have hre := congrArg (fun x : Zsqrtd (-3) => (x.re : ZMod q)) hzp
      have him := congrArg (fun x : Zsqrtd (-3) => (x.im : ZMod q)) hzp
      dsimp only at hre him
      rw [hzeta_frob.1] at hre
      rw [hzeta_frob.2, heps1] at him
      have h2eq : (2 : ZMod q) = 0 := by
        push_cast at hre him
        linear_combination him - hre
      exact h2ne h2eq
    have hw_im0 : (((w ^ (q - 1)).im : ℤ) : ZMod q) = 0 := by
      have hm := z3_mul_mod_congr (x₁ := w ^ q) (y₁ := w) (x₂ := wbar) (y₂ := wbar)
        (by rw [hw_frob.1, hw_eq]) (by rw [hw_frob.2, heps1, one_mul, hw_eq]) rfl rfl
      have hstep : w ^ q * wbar = w ^ (q - 1) * (w * wbar) := by
        rw [← mul_assoc, ← pow_succ, show q - 1 + 1 = q by omega]
      rw [hstep, hw_mul_bar] at hm
      have him_lhs : ((w ^ (q - 1) * ⟨(4 * (b : ℤ)) ^ 2, 0⟩).im : ℤ) =
          (w ^ (q - 1)).im * (4 * (b : ℤ)) ^ 2 := by
        simp only [Zsqrtd.im_mul]; ring
      have hm2 := hm.2
      rw [him_lhs] at hm2
      dsimp only at hm2
      push_cast at hm2
      rcases mul_eq_zero.mp hm2 with h | h
      · exact h
      · exact absurd h (pow_ne_zero 2 (mul_ne_zero h4ne hbne))
    have hq5 := h5_dvd_of_im_zero (q - 1) hw_im0
    left; omega
  · have hq3 : q % 3 = 2 := by
      by_contra hne
      have hq31 : q % 3 = 1 := by omega
      have hzp : (⟨-1, 1⟩ : Zsqrtd (-3)) ^ q = ⟨8 ^ (q / 3), 0⟩ * ⟨-1, 1⟩ := by
        rw [← z3_re_pow_of_im_zero, ← hzeta3, ← pow_mul, ← pow_succ,
          show 3 * (q / 3) + 1 = q by omega]
      rw [z3_mul] at hzp
      have hre := congrArg (fun x : Zsqrtd (-3) => (x.re : ZMod q)) hzp
      have him := congrArg (fun x : Zsqrtd (-3) => (x.im : ZMod q)) hzp
      dsimp only at hre him
      rw [hzeta_frob.1] at hre
      rw [hzeta_frob.2, hepsm1] at him
      have h2eq : (2 : ZMod q) = 0 := by
        push_cast at hre him
        linear_combination -hre - him
      exact h2ne h2eq
    have hw_im0 : (((w ^ (q + 1)).im : ℤ) : ZMod q) = 0 := by
      have hm := z3_mul_mod_congr (x₁ := w ^ q) (y₁ := wbar) (x₂ := w) (y₂ := w)
        hw_frob.1 (by rw [hw_frob.2, hepsm1]; dsimp only [wbar]; push_cast; ring) rfl rfl
      rw [← pow_succ, mul_comm wbar w, hw_mul_bar] at hm
      simpa using hm.2
    have hq5 := h5_dvd_of_im_zero (q + 1) hw_im0
    right; omega

private theorem zmod5_mul_eq_zero_left {x z : ZMod 5} (hx : x ≠ 0) (h : x * z = 0) : z = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (mul_eq_zero.mp h).resolve_left hx

private theorem zmod5_sq_vals : ∀ y : ZMod 5, y ≠ 0 → y ^ 2 = 1 ∨ y ^ 2 = 4 := by decide

private theorem zmod11_pow5_vals : ∀ x : ZMod 11, x ^ 5 = 0 ∨ x ^ 5 = 1 ∨ x ^ 5 = 10 := by decide

private theorem zmod11_unram_check (s : ZMod 11) (hs : s = 0 ∨ s = 1 ∨ s = 10) :
    ∀ v : ZMod 11,
      3 * (s ^ 2 + 3 * v ^ 2) ≠ 0 →
      (s ^ 4 - 5 * (3 * (s ^ 2 + 3 * v ^ 2)) * s ^ 2 + 5 * (3 * (s ^ 2 + 3 * v ^ 2)) ^ 2 = 0 ∨
       s ^ 4 - 5 * (3 * (s ^ 2 + 3 * v ^ 2)) * s ^ 2 + 5 * (3 * (s ^ 2 + 3 * v ^ 2)) ^ 2 = 1 ∨
       s ^ 4 - 5 * (3 * (s ^ 2 + 3 * v ^ 2)) * s ^ 2 + 5 * (3 * (s ^ 2 + 3 * v ^ 2)) ^ 2 = 10) →
      ¬ (s = 0 ∧ s ^ 4 - 5 * (3 * (s ^ 2 + 3 * v ^ 2)) * s ^ 2 + 5 * (3 * (s ^ 2 + 3 * v ^ 2)) ^ 2 = 0) →
      s ^ 4 - 5 * (3 * (s ^ 2 + 3 * v ^ 2)) * s ^ 2 + 5 * (3 * (s ^ 2 + 3 * v ^ 2)) ^ 2 = 1 ∧
      (3 * (s ^ 2 + 3 * v ^ 2) = 1 ∨ 3 * (s ^ 2 + 3 * v ^ 2) = 3) := by
  rcases hs with rfl | rfl | rfl <;> decide

private theorem zmod11_ram_check (s : ZMod 11) (hs : s = 0 ∨ s = 2 ∨ s = 9) :
    ∀ v : ZMod 11,
      3 * (s ^ 2 + 3 * v ^ 2) ≠ 0 →
      (s ^ 4 - 5 * (3 * (s ^ 2 + 3 * v ^ 2)) * s ^ 2 + 5 * (3 * (s ^ 2 + 3 * v ^ 2)) ^ 2 = 0 ∨
       s ^ 4 - 5 * (3 * (s ^ 2 + 3 * v ^ 2)) * s ^ 2 + 5 * (3 * (s ^ 2 + 3 * v ^ 2)) ^ 2 = 5 ∨
       s ^ 4 - 5 * (3 * (s ^ 2 + 3 * v ^ 2)) * s ^ 2 + 5 * (3 * (s ^ 2 + 3 * v ^ 2)) ^ 2 = 6) →
      ¬ (s = 0 ∧ s ^ 4 - 5 * (3 * (s ^ 2 + 3 * v ^ 2)) * s ^ 2 + 5 * (3 * (s ^ 2 + 3 * v ^ 2)) ^ 2 = 0) →
      s ^ 4 - 5 * (3 * (s ^ 2 + 3 * v ^ 2)) * s ^ 2 + 5 * (3 * (s ^ 2 + 3 * v ^ 2)) ^ 2 = 5 ∧
      (3 * (s ^ 2 + 3 * v ^ 2) = 1 ∨ 3 * (s ^ 2 + 3 * v ^ 2) = 4) := by
  rcases hs with rfl | rfl | rfl <;> decide

private theorem mod11_unram {b : ℕ} {s v c d : ℤ}
    (hn11b : ¬ 11 ∣ b) (hcop_cd : IsCoprime c d)
    (hs_eq : s = c ^ 5) (h4b : 4 * (b : ℤ) = s ^ 2 + 3 * v ^ 2)
    (hQ_eq : d ^ 5 = s ^ 4 - 5 * (b : ℤ) * s ^ 2 + 5 * (b : ℤ) ^ 2) :
    d ^ 5 % 11 = 1 ∧ (b % 11 = 1 ∨ b % 11 = 3) := by
  have hb11_ne : (b : ZMod 11) ≠ 0 := fun h => hn11b ((ZMod.natCast_eq_zero_iff b 11).mp h)
  have h4b11 : (4 : ZMod 11) * (b : ZMod 11) = (s : ZMod 11) ^ 2 + 3 * (v : ZMod 11) ^ 2 := by
    have h := congrArg (Int.cast (R := ZMod 11)) h4b
    push_cast at h; exact h
  have hb11_expr : (b : ZMod 11) = 3 * ((s : ZMod 11) ^ 2 + 3 * (v : ZMod 11) ^ 2) := by
    have h12 : (12 : ZMod 11) = 1 := by decide
    calc (b : ZMod 11) = 12 * (b : ZMod 11) := by rw [h12, one_mul]
      _ = 3 * (4 * (b : ZMod 11)) := by ring
      _ = 3 * ((s : ZMod 11) ^ 2 + 3 * (v : ZMod 11) ^ 2) := by rw [h4b11]
  have hs11 : (s : ZMod 11) = 0 ∨ (s : ZMod 11) = 1 ∨ (s : ZMod 11) = 10 := by
    have h := congrArg (Int.cast (R := ZMod 11)) hs_eq
    push_cast at h; rw [h]; exact zmod11_pow5_vals (c : ZMod 11)
  have hq11_eq : (d : ZMod 11) ^ 5 =
      (s : ZMod 11) ^ 4 - 5 * (b : ZMod 11) * (s : ZMod 11) ^ 2 + 5 * (b : ZMod 11) ^ 2 := by
    have h := congrArg (Int.cast (R := ZMod 11)) hQ_eq
    push_cast at h; exact h
  have hq11_vals : (d : ZMod 11) ^ 5 = 0 ∨ (d : ZMod 11) ^ 5 = 1 ∨ (d : ZMod 11) ^ 5 = 10 :=
    zmod11_pow5_vals (d : ZMod 11)
  have hnot00 : ¬ ((s : ZMod 11) = 0 ∧ (d : ZMod 11) ^ 5 = 0) := by
    rintro ⟨hs0, hd0⟩
    have h11s : (11 : ℤ) ∣ c ^ 5 := hs_eq ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd s 11).mp hs0
    have h11d : (11 : ℤ) ∣ d ^ 5 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (d ^ 5) 11).mp (by push_cast; exact hd0)
    have h11c_nat : 11 ∣ c.natAbs :=
      (by decide : Nat.Prime 11).dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natCast_dvd.mp h11s)
    have h11d_nat : 11 ∣ d.natAbs :=
      (by decide : Nat.Prime 11).dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natCast_dvd.mp h11d)
    have hcop_nat : c.natAbs.Coprime d.natAbs := Int.isCoprime_iff_gcd_eq_one.mp hcop_cd
    have hg := Nat.dvd_gcd h11c_nat h11d_nat
    rw [hcop_nat.gcd_eq_one] at hg
    exact absurd hg (by decide)
  have hres := zmod11_unram_check (s : ZMod 11) hs11 (v : ZMod 11)
    (by rw [← hb11_expr]; exact hb11_ne)
    (by rw [← hb11_expr, ← hq11_eq]; exact hq11_vals)
    (by rw [← hb11_expr, ← hq11_eq]; exact hnot00)
  rw [← hb11_expr, ← hq11_eq] at hres
  constructor
  · have hdvd : (11 : ℤ) ∣ d ^ 5 - 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (d ^ 5 - 1) 11).mp
      push_cast; rw [hres.1, sub_self]
    obtain ⟨k, hk⟩ := hdvd; omega
  · rcases hres.2 with h1 | h3
    · left
      have hdvd : (11 : ℤ) ∣ (b : ℤ) - 1 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((b : ℤ) - 1) 11).mp
        push_cast; rw [h1, sub_self]
      obtain ⟨k, hk⟩ := hdvd; omega
    · right
      have hdvd : (11 : ℤ) ∣ (b : ℤ) - 3 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((b : ℤ) - 3) 11).mp
        push_cast; rw [h3, sub_self]
      obtain ⟨k, hk⟩ := hdvd; omega

private theorem mod11_ram {b : ℕ} {s v c d : ℤ}
    (hn11b : ¬ 11 ∣ b) (hcop_cd : IsCoprime c d)
    (hs_eq : s = 625 * c ^ 5) (h4b : 4 * (b : ℤ) = s ^ 2 + 3 * v ^ 2)
    (hQ_eq : 5 * d ^ 5 = s ^ 4 - 5 * (b : ℤ) * s ^ 2 + 5 * (b : ℤ) ^ 2) :
    d ^ 5 % 11 = 1 ∧ (b % 11 = 1 ∨ b % 11 = 4) := by
  have hb11_ne : (b : ZMod 11) ≠ 0 := fun h => hn11b ((ZMod.natCast_eq_zero_iff b 11).mp h)
  have h4b11 : (4 : ZMod 11) * (b : ZMod 11) = (s : ZMod 11) ^ 2 + 3 * (v : ZMod 11) ^ 2 := by
    have h := congrArg (Int.cast (R := ZMod 11)) h4b
    push_cast at h; exact h
  have hb11_expr : (b : ZMod 11) = 3 * ((s : ZMod 11) ^ 2 + 3 * (v : ZMod 11) ^ 2) := by
    have h12 : (12 : ZMod 11) = 1 := by decide
    calc (b : ZMod 11) = 12 * (b : ZMod 11) := by rw [h12, one_mul]
      _ = 3 * (4 * (b : ZMod 11)) := by ring
      _ = 3 * ((s : ZMod 11) ^ 2 + 3 * (v : ZMod 11) ^ 2) := by rw [h4b11]
  have hs11 : (s : ZMod 11) = 0 ∨ (s : ZMod 11) = 2 ∨ (s : ZMod 11) = 9 := by
    have h := congrArg (Int.cast (R := ZMod 11)) hs_eq
    push_cast at h; rw [h]
    rcases zmod11_pow5_vals (c : ZMod 11) with hc | hc | hc
    · left; rw [hc, mul_zero]
    · right; right; rw [hc, mul_one]; decide
    · right; left; rw [hc]; decide
  have hq11_eq : (5 : ZMod 11) * (d : ZMod 11) ^ 5 =
      (s : ZMod 11) ^ 4 - 5 * (b : ZMod 11) * (s : ZMod 11) ^ 2 + 5 * (b : ZMod 11) ^ 2 := by
    have h := congrArg (Int.cast (R := ZMod 11)) hQ_eq
    push_cast at h; exact h
  have hq11_vals : (5 : ZMod 11) * (d : ZMod 11) ^ 5 = 0 ∨
      (5 : ZMod 11) * (d : ZMod 11) ^ 5 = 5 ∨ (5 : ZMod 11) * (d : ZMod 11) ^ 5 = 6 := by
    rcases zmod11_pow5_vals (d : ZMod 11) with hd | hd | hd
    · left; rw [hd, mul_zero]
    · right; left; rw [hd, mul_one]
    · right; right; rw [hd]; decide
  have hnot00 : ¬ ((s : ZMod 11) = 0 ∧ (5 : ZMod 11) * (d : ZMod 11) ^ 5 = 0) := by
    rintro ⟨hs0, hd0⟩
    have h11s : (11 : ℤ) ∣ 625 * c ^ 5 := hs_eq ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd s 11).mp hs0
    have h11d : (11 : ℤ) ∣ 5 * d ^ 5 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (5 * d ^ 5) 11).mp (by push_cast; exact hd0)
    have h11c_pow : 11 ∣ c.natAbs ^ 5 := by
      have h1 : 11 ∣ 625 * c.natAbs ^ 5 := by
        simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natCast_dvd.mp h11s
      exact ((by decide : Nat.Coprime 11 625)).dvd_of_dvd_mul_left h1
    have h11d_pow : 11 ∣ d.natAbs ^ 5 := by
      have h1 : 11 ∣ 5 * d.natAbs ^ 5 := by
        simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natCast_dvd.mp h11d
      exact ((by decide : Nat.Coprime 11 5)).dvd_of_dvd_mul_left h1
    have h11c_nat : 11 ∣ c.natAbs := (by decide : Nat.Prime 11).dvd_of_dvd_pow h11c_pow
    have h11d_nat : 11 ∣ d.natAbs := (by decide : Nat.Prime 11).dvd_of_dvd_pow h11d_pow
    have hcop_nat : c.natAbs.Coprime d.natAbs := Int.isCoprime_iff_gcd_eq_one.mp hcop_cd
    have hg := Nat.dvd_gcd h11c_nat h11d_nat
    rw [hcop_nat.gcd_eq_one] at hg
    exact absurd hg (by decide)
  have hres := zmod11_ram_check (s : ZMod 11) hs11 (v : ZMod 11)
    (by rw [← hb11_expr]; exact hb11_ne)
    (by rw [← hb11_expr, ← hq11_eq]; exact hq11_vals)
    (by rw [← hb11_expr, ← hq11_eq]; exact hnot00)
  rw [← hb11_expr, ← hq11_eq] at hres
  have hd5_11 : (d : ZMod 11) ^ 5 = 1 := by
    have h45 : (45 : ZMod 11) = 1 := by decide
    calc (d : ZMod 11) ^ 5 = 45 * (d : ZMod 11) ^ 5 := by rw [h45, one_mul]
      _ = 9 * ((5 : ZMod 11) * (d : ZMod 11) ^ 5) := by ring
      _ = 9 * 5 := by rw [hres.1]
      _ = 1 := by decide
  constructor
  · have hdvd : (11 : ℤ) ∣ d ^ 5 - 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (d ^ 5 - 1) 11).mp
      push_cast; rw [hd5_11, sub_self]
    obtain ⟨k, hk⟩ := hdvd; omega
  · rcases hres.2 with h1 | h4
    · left
      have hdvd : (11 : ℤ) ∣ (b : ℤ) - 1 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((b : ℤ) - 1) 11).mp
        push_cast; rw [h1, sub_self]
      obtain ⟨k, hk⟩ := hdvd; omega
    · right
      have hdvd : (11 : ℤ) ∣ (b : ℤ) - 4 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((b : ℤ) - 4) 11).mp
        push_cast; rw [h4, sub_self]
      obtain ⟨k, hk⟩ := hdvd; omega

private theorem even_a_lock {a b : ℕ} {u v s Q : ℤ}
    (hs_def : s = 2 * u - v) (hb6 : b % 6 = 1) (huv : IsCoprime u v)
    (hpar : v % 2 = (a : ℤ) % 2)
    (h4b : 4 * (b : ℤ) = s ^ 2 + 3 * v ^ 2)
    (hQbv : Q = (b : ℤ) ^ 2 - 9 * (b : ℤ) * v ^ 2 + 9 * v ^ 4)
    (heq : (a : ℤ) ^ 5 = s * Q)
    (h2a : 2 ∣ a) :
    (32 : ℤ) ∣ s ∧ b % 24 = 19 ∧ Q % 8 = 5 := by
  have hv_even : (2 : ℤ) ∣ v := ⟨v / 2, by obtain ⟨k, hk⟩ := h2a; omega⟩
  obtain ⟨v0, hv0⟩ := hv_even
  have hu_odd : u % 2 = 1 := by
    by_contra hu_ne
    have h2u : 2 ∣ u.natAbs := Int.natCast_dvd.mp (show ((2 : ℕ) : ℤ) ∣ u from ⟨u / 2, by omega⟩)
    have h2v : 2 ∣ v.natAbs := Int.natCast_dvd.mp (show ((2 : ℕ) : ℤ) ∣ v from ⟨v / 2, by omega⟩)
    have hcop_nat : u.natAbs.Coprime v.natAbs := Int.isCoprime_iff_gcd_eq_one.mp huv
    have hg := Nat.dvd_gcd h2u h2v
    rw [hcop_nat.gcd_eq_one] at hg
    exact absurd hg (by decide)
  have hQ_odd : Q % 2 = 1 := (Q_mod2_mod3 hb6 hQbv).1
  have h32s : (32 : ℤ) ∣ s := by
    obtain ⟨a0, ha0⟩ := h2a
    have h32_prod : (32 : ℤ) ∣ s * Q := by
      refine ⟨(a0 : ℤ) ^ 5, ?_⟩
      rw [← heq, ha0]; push_cast; ring
    have h32_nat : 32 ∣ s.natAbs * Q.natAbs := by
      simpa [Int.natAbs_mul] using Int.natCast_dvd.mp h32_prod
    have hcop_32Q : Nat.Coprime 32 Q.natAbs := by
      apply Nat.coprime_of_dvd
      intro p hp hp32 hpQ
      have hp2 : p = 2 := by
        have h2p := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 5 from by simpa using hp32)
        exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp h2p
      subst hp2
      obtain ⟨m, hm⟩ := Int.natCast_dvd.mpr hpQ
      omega
    exact Int.natCast_dvd.mpr (hcop_32Q.dvd_of_dvd_mul_right h32_nat)
  obtain ⟨k, hk⟩ := h32s
  have hv0_odd : v0 % 2 = 1 := by
    have : 2 * u - 2 * v0 = 32 * k := by linear_combination -hs_def + hv0 + hk
    omega
  have hv0_sq8 : v0 ^ 2 % 8 = 1 := odd_sq_emod8 hv0_odd
  have hb_eq_k : (b : ℤ) = 256 * k ^ 2 + 3 * v0 ^ 2 := by
    have h1 : 4 * (b : ℤ) = 4 * (256 * k ^ 2 + 3 * v0 ^ 2) := by
      rw [h4b, hk, hv0]; ring
    omega
  have hb8 : b % 8 = 3 := by omega
  have hb24 : b % 24 = 19 := by omega
  have hQ8 : Q % 8 = 5 := by
    have h1 : Q = (b : ℤ) ^ 2 - 36 * (b : ℤ) * v0 ^ 2 + 144 * v0 ^ 4 := by
      rw [hQbv, hv0]; ring
    have hb2_8 : (b : ℤ) ^ 2 % 8 = 1 := by
      have hb8z : (b : ℤ) % 8 = 3 := by omega
      rw [sq, Int.mul_emod, hb8z]; norm_num
    have hbv0_8 : (36 * (b : ℤ) * v0 ^ 2) % 8 = 4 := by
      have h36b : (36 * (b : ℤ)) % 8 = 4 := by omega
      rw [Int.mul_emod, h36b, hv0_sq8]; norm_num
    have h144_8 : (144 * v0 ^ 4) % 8 = 0 := by
      have : 144 * v0 ^ 4 = 8 * (18 * v0 ^ 4) := by ring
      omega
    omega
  exact ⟨⟨k, hk⟩, hb24, hQ8⟩

private theorem unramified_mod_invariants {b : ℕ} {v s Q c d : ℤ}
    (hn5b : ¬ 5 ∣ b) (hn11b : ¬ 11 ∣ b)
    (hcop_cd : IsCoprime c d) (hn5c : ¬ (5 : ℤ) ∣ c)
    (hc : s = c ^ 5) (hd : Q = d ^ 5)
    (h4b : 4 * (b : ℤ) = s ^ 2 + 3 * v ^ 2)
    (hQsb : Q = s ^ 4 - 5 * (b : ℤ) * s ^ 2 + 5 * (b : ℤ) ^ 2)
    (hQ2 : Q % 2 = 1) (hQ3 : Q % 3 = 1) :
    d % 30 = 1 ∧ (b % 5 = 1 ∨ b % 5 = 4) ∧ d ^ 5 % 11 = 1 ∧ (b % 11 = 1 ∨ b % 11 = 3) := by
  have hd_odd : d % 2 = 1 := by
    by_contra hne
    have h2d : (2 : ℤ) ∣ d := ⟨d / 2, by omega⟩
    obtain ⟨m, hm⟩ := hd ▸ dvd_pow h2d (by omega : 5 ≠ 0)
    omega
  have hd3 : d % 3 = 1 := by
    have h1 := pow5_emod3 d
    rw [hd] at hQ3
    omega
  have hc_ne0_5 : c % 5 ≠ 0 := fun h => hn5c ⟨c / 5, by omega⟩
  have hs_ne0_5 : s % 5 ≠ 0 := by
    have h1 := pow5_emod5 c
    rw [hc]; omega
  have hs4_5 : s ^ 4 % 5 = 1 := pow4_emod5_of_not_dvd hs_ne0_5
  have hd5 : d % 5 = 1 := by
    have hQ5 : Q % 5 = 1 := by
      have : Q = s ^ 4 + 5 * ((b : ℤ) ^ 2 - (b : ℤ) * s ^ 2) := by linear_combination hQsb
      omega
    have h1 := pow5_emod5 d
    rw [hd] at hQ5
    omega
  have hd30 : d % 30 = 1 := by omega
  have hb5 : b % 5 = 1 ∨ b % 5 = 4 := by
    have hd5_25 : d ^ 5 % 25 = 1 := by
      obtain ⟨k, hk⟩ : ∃ k : ℤ, d = 5 * k + 1 := ⟨d / 5, by omega⟩
      have : d ^ 5 = 25 * (125 * k ^ 5 + 125 * k ^ 4 + 50 * k ^ 3 + 10 * k ^ 2 + k) + 1 := by
        rw [hk]; ring
      omega
    have hs4_25 : s ^ 4 % 25 = 1 := by
      have hc4_5 : c ^ 4 % 5 = 1 := pow4_emod5_of_not_dvd hc_ne0_5
      obtain ⟨k, hk⟩ : ∃ k : ℤ, c ^ 4 = 5 * k + 1 := ⟨c ^ 4 / 5, by omega⟩
      have : s ^ 4 = 25 * (125 * k ^ 5 + 125 * k ^ 4 + 50 * k ^ 3 + 10 * k ^ 2 + k) + 1 := by
        rw [hc, show (c ^ 5) ^ 4 = (c ^ 4) ^ 5 by ring, hk]; ring
      omega
    have hdiv5 : (5 : ℤ) ∣ (b : ℤ) * ((b : ℤ) - s ^ 2) := by
      have h5eq : 5 * ((b : ℤ) * ((b : ℤ) - s ^ 2)) = d ^ 5 - s ^ 4 := by
        linear_combination hd - hQsb
      exact ⟨(d ^ 5 - s ^ 4) / 25, by omega⟩
    have hb5z : (b : ZMod 5) ≠ 0 := fun h => hn5b ((ZMod.natCast_eq_zero_iff b 5).mp h)
    have hs5z : (s : ZMod 5) ≠ 0 := by
      intro hs0z
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd s 5).mp hs0z
      omega
    have hprod5 : (b : ZMod 5) * ((b : ZMod 5) - (s : ZMod 5) ^ 2) = 0 := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ((b : ℤ) * ((b : ℤ) - s ^ 2)) 5).mpr hdiv5
      push_cast at h; exact h
    have hb_eq_s2_5 : (b : ZMod 5) = (s : ZMod 5) ^ 2 := by
      have hsub := zmod5_mul_eq_zero_left hb5z hprod5
      linear_combination hsub
    have hb14 : (b : ZMod 5) = 1 ∨ (b : ZMod 5) = 4 := hb_eq_s2_5 ▸ zmod5_sq_vals (s : ZMod 5) hs5z
    rcases hb14 with h1 | h4
    · left
      have hdv : (5 : ℤ) ∣ (b : ℤ) - 1 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((b : ℤ) - 1) 5).mp
        push_cast; rw [h1, sub_self]
      obtain ⟨k, hk⟩ := hdv; omega
    · right
      have hdv : (5 : ℤ) ∣ (b : ℤ) - 4 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((b : ℤ) - 4) 5).mp
        push_cast; rw [h4, sub_self]
      obtain ⟨k, hk⟩ := hdv; omega
  have hmod11 := mod11_unram hn11b hcop_cd hc h4b (hd ▸ hQsb)
  exact ⟨hd30, hb5, hmod11.1, hmod11.2⟩

private theorem unramified_unit_case (hH1 : H1)
    {a b t : ℕ} {u v s Q : ℤ}
    (hs_def : s = 2 * u - v)
    (hb7 : 7 ≤ b) (hb6 : b % 6 = 1) (ht : 0 < t)
    (hcop : a.Coprime b) (h3a : ¬ 3 ∣ a) (hn5a : ¬ 5 ∣ a)
    (hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1)
    (huv : IsCoprime u v) (hb_eq : u ^ 2 - u * v + v ^ 2 = (b : ℤ))
    (hv0 : v ≠ 0) (hpar : v % 2 = (a : ℤ) % 2)
    (h4b : 4 * (b : ℤ) = s ^ 2 + 3 * v ^ 2)
    (hQbv : Q = (b : ℤ) ^ 2 - 9 * (b : ℤ) * v ^ 2 + 9 * v ^ 4)
    (h4Q : 4 * Q = (2 * (b : ℤ) - 9 * v ^ 2) ^ 2 - 5 * (3 * v ^ 2) ^ 2)
    (h16Q : 16 * Q = s ^ 4 - 30 * s ^ 2 * v ^ 2 + 45 * v ^ 4)
    (htbv : (t : ℤ) = v * (5 * (b : ℤ) ^ 2 - 15 * (b : ℤ) * v ^ 2 + 9 * v ^ 4))
    (hnorm_a : (a : ℤ) ^ 10 + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 5)
    (hb5 : b % 5 = 1 ∨ b % 5 = 4) (hb11 : b % 11 = 1 ∨ b % 11 = 3)
    (heven_Q : 2 ∣ a → Q % 8 = 5)
    (hs_a5 : s = (a : ℤ) ^ 5) (hQ1 : Q = 1) : False := by
  have ha_odd : Odd a := by
    by_contra hnot
    have h2a : 2 ∣ a := (Nat.not_odd_iff_even.mp hnot).two_dvd
    have h5 := heven_Q h2a
    omega
  have hv_odd : v % 2 = 1 := by
    obtain ⟨k, hk⟩ := ha_odd
    omega
  have hb8 : b % 8 = 1 := by
    have hchk8 : ∀ x y : ZMod 8,
        (x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) → (y = 1 ∨ y = 3 ∨ y = 5 ∨ y = 7) →
        x ^ 2 - 9 * x * y ^ 2 + 9 * y ^ 4 = 1 → x = 1 := by
      intro x y hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> decide
    have hb_m8 : (b : ZMod 8) = 1 ∨ (b : ZMod 8) = 3 ∨ (b : ZMod 8) = 5 ∨ (b : ZMod 8) = 7 := by
      have h : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
      rw [← ZMod.natCast_mod b 8]
      rcases h with h | h | h | h <;> rw [h] <;> simp
    have hv_m8 : (v : ZMod 8) = 1 ∨ (v : ZMod 8) = 3 ∨ (v : ZMod 8) = 5 ∨ (v : ZMod 8) = 7 := by
      have h : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 := by omega
      rcases h with h | h | h | h
      · left
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (v - 1) 8).mpr ⟨(v - 1) / 8, by omega⟩
        push_cast at hz; linear_combination hz
      · right; left
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (v - 3) 8).mpr ⟨(v - 3) / 8, by omega⟩
        push_cast at hz; linear_combination hz
      · right; right; left
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (v - 5) 8).mpr ⟨(v - 5) / 8, by omega⟩
        push_cast at hz; linear_combination hz
      · right; right; right
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (v - 7) 8).mpr ⟨(v - 7) / 8, by omega⟩
        push_cast at hz; linear_combination hz
    have hq8 : (b : ZMod 8) ^ 2 - 9 * (b : ZMod 8) * (v : ZMod 8) ^ 2 + 9 * (v : ZMod 8) ^ 4 = 1 := by
      have h := congrArg (Int.cast (R := ZMod 8)) (hQ1.symm.trans hQbv)
      push_cast at h; exact h.symm
    have hb1_8 := hchk8 (b : ZMod 8) (v : ZMod 8) hb_m8 hv_m8 hq8
    have hdv : (8 : ℤ) ∣ (b : ℤ) - 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((b : ℤ) - 1) 8).mp
      push_cast; rw [hb1_8, sub_self]
    obtain ⟨k, hk⟩ := hdv; omega
  have hb9 : b % 9 = 1 := by
    have hchk9 : ∀ x : ZMod 9, (x = 1 ∨ x = 4 ∨ x = 7) → x ^ 2 = 1 → x = 1 := by decide
    have hb_m9 : (b : ZMod 9) = 1 ∨ (b : ZMod 9) = 4 ∨ (b : ZMod 9) = 7 := by
      have h : b % 9 = 1 ∨ b % 9 = 4 ∨ b % 9 = 7 := by omega
      rw [← ZMod.natCast_mod b 9]
      rcases h with h | h | h <;> rw [h] <;> simp
    have hsq9 : (b : ZMod 9) ^ 2 = 1 := by
      have hdv : (9 : ℤ) ∣ (b : ℤ) ^ 2 - 1 := by
        refine ⟨(b : ℤ) * v ^ 2 - v ^ 4, ?_⟩
        linear_combination hQ1 - hQbv
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((b : ℤ) ^ 2 - 1) 9).mpr hdv
      push_cast at hz; linear_combination hz
    have hb1_9 := hchk9 (b : ZMod 9) hb_m9 hsq9
    have hdv : (9 : ℤ) ∣ (b : ℤ) - 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((b : ℤ) - 1) 9).mp
      push_cast; rw [hb1_9, sub_self]
    obtain ⟨k, hk⟩ := hdv; omega
  have hb72 : b % 72 = 1 := by omega
  have ha_ne1 : a ≠ 1 := by
    intro h1
    subst h1
    have hs1 : s = 1 := by simpa using hs_a5
    have hfac : 15 * (3 * v ^ 2 + 1) * (v ^ 2 - 1) = 0 := by
      have h16 : (16 : ℤ) = 1 - 30 * v ^ 2 + 45 * v ^ 4 := by
        rw [hQ1, hs1] at h16Q; linear_combination h16Q
      linear_combination -h16
    have hv2_1 : v ^ 2 = 1 := by
      rcases mul_eq_zero.mp hfac with h0 | h1'
      · exfalso; nlinarith only [h0, sq_nonneg v]
      · linarith only [h1']
    have hb1 : 4 * (b : ℤ) = 4 := by rw [h4b, hs1, hv2_1]; ring
    omega
  have ha7 : 7 ≤ a := by
    have ha3 : a ≠ 3 := fun h => h3a (by subst h; exact dvd_refl 3)
    have ha5 : a ≠ 5 := fun h => hn5a (by subst h; exact dvd_refl 5)
    obtain ⟨k, hk⟩ := ha_odd
    omega
  have h4b_a10 : 4 * (b : ℤ) = (a : ℤ) ^ 10 + 3 * v ^ 2 := by
    rw [h4b, hs_a5]; ring
  have hb_big : 70618813 ≤ b := by
    have ha10 : (7 : ℤ) ^ 10 ≤ (a : ℤ) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast ha7) 10
    have hv1 : (1 : ℤ) ≤ v ^ 2 := by
      rcases (by omega : v ≤ -1 ∨ 1 ≤ v) with h | h <;> nlinarith only [h]
    have h710 : (7 : ℤ) ^ 10 = 282475249 := by norm_num
    have hbz : (70618813 : ℤ) ≤ (b : ℤ) := by linarith only [h4b_a10, ha10, hv1, h710]
    exact_mod_cast hbz
  have hpell : (2 * (b : ℤ) - 9 * v ^ 2) ^ 2 - 5 * (3 * v ^ 2) ^ 2 = 4 := by
    linear_combination -h4Q + 4 * hQ1
  exact hH1 a b t u v ha7 ha_odd h3a hn5a hb_big hb72 hb5 hb11 ht hcop hb_primes
    huv hb_eq h4b_a10 (hs_def.symm.trans hs_a5) hv0 hv_odd hpell hnorm_a htbv (by rw [← hQbv, hQ1])

private theorem unramified_nontriv_b_bound {b : ℕ} {v s Q d : ℤ}
    (hb7 : 7 ≤ b) (hs0 : s ≠ 0) (hd : Q = d ^ 5) (hd30 : d % 30 = 1) (hd1 : d ≠ 1)
    (h5bQ : 5 * (b : ℤ) ^ 2 - Q = s ^ 2 * ((b : ℤ) + 3 * v ^ 2))
    (h4Q5b : 4 * Q + 5 * (b : ℤ) ^ 2 = (3 * (b : ℤ) - 6 * v ^ 2) ^ 2) :
    29 ≤ d.natAbs ∧ 2393 ≤ b := by
  have hd_abs : 29 ≤ d.natAbs := by omega
  have hb0 : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b
  have hb_big_z : (2393 : ℤ) ≤ (b : ℤ) := by
    by_cases hd_pos : 0 < d
    · have hd31 : (31 : ℤ) ≤ d := by omega
      have hd5_ge : (31 : ℤ) ^ 5 ≤ d ^ 5 :=
        pow_le_pow_left₀ (by norm_num) hd31 5
      have hs2_pos : (1 : ℤ) ≤ s ^ 2 := by
        rcases (by omega : s ≤ -1 ∨ 1 ≤ s) with h | h <;> nlinarith only [h]
      have hb7z : (7 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb7
      have hQ_lt : Q < 5 * (b : ℤ) ^ 2 := by
        have : 0 < s ^ 2 * ((b : ℤ) + 3 * v ^ 2) := by
          nlinarith only [hs2_pos, hb7z, sq_nonneg v]
        linarith only [h5bQ, this]
      have h315 : (31 : ℤ) ^ 5 = 28629151 := by norm_num
      nlinarith only [hd5_ge, hd, hQ_lt, h315, hb0]
    · have hd_neg : (29 : ℤ) ≤ -d := by omega
      have hd5_ge : (29 : ℤ) ^ 5 ≤ (-d) ^ 5 :=
        pow_le_pow_left₀ (by norm_num) hd_neg 5
      have hnegQ : -Q = (-d) ^ 5 := by rw [hd]; ring
      have h4Q_ge : 4 * (-Q) ≤ 5 * (b : ℤ) ^ 2 := by
        nlinarith only [h4Q5b, sq_nonneg (3 * (b : ℤ) - 6 * v ^ 2)]
      have h295 : (29 : ℤ) ^ 5 = 20511149 := by norm_num
      nlinarith only [hd5_ge, hnegQ, h4Q_ge, h295, hb0]
  exact ⟨hd_abs, by exact_mod_cast hb_big_z⟩

private theorem unramified_branch (hH1 : H1) (hH2 : H2)
    {a b t : ℕ} {u v : ℤ}
    (ha : 0 < a) (hn5a : ¬ 5 ∣ a) (hb7 : 7 ≤ b) (hb6 : b % 6 = 1) (ht : 0 < t)
    (hcop : a.Coprime b) (h3a : ¬ 3 ∣ a) (hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1)
    (huv : IsCoprime u v) (hb_eq : u ^ 2 - u * v + v ^ 2 = (b : ℤ))
    (h3s : ¬ (3 : ℤ) ∣ 2 * u - v) (hs0 : 2 * u - v ≠ 0) (hv0 : v ≠ 0)
    (hpar : v % 2 = (a : ℤ) % 2)
    (hq5 : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ 2 * u - v →
      (q : ℤ) ∣ u ^ 4 - 2 * u ^ 3 * v - 6 * u ^ 2 * v ^ 2 + 7 * u * v ^ 3 + v ^ 4 → q = 5)
    (ht_eq : (t : ℤ) = v * (5 * u ^ 4 - 10 * u ^ 3 * v + 5 * u * v ^ 3 - v ^ 4))
    (heq : (a : ℤ) ^ 5 = (2 * u - v) *
      (u ^ 4 - 2 * u ^ 3 * v - 6 * u ^ 2 * v ^ 2 + 7 * u * v ^ 3 + v ^ 4)) : False := by
  set s : ℤ := 2 * u - v
  set Q : ℤ := u ^ 4 - 2 * u ^ 3 * v - 6 * u ^ 2 * v ^ 2 + 7 * u * v ^ 3 + v ^ 4
  obtain ⟨h4b, hQbv, hQsb, h4Q, h16Q, htbv, _, hnorm, h5bQ, h4Q5b⟩ :=
    alg_identities (s := s) (Q := Q) rfl rfl hb_eq ht_eq
  obtain ⟨hQ2, hQ3⟩ := Q_mod2_mod3 hb6 hQbv
  have hn5b : ¬ 5 ∣ b := not_dvd_b_of_mod6_ne_one hb_primes (by decide) (by decide)
  have hn11b : ¬ 11 ∣ b := not_dvd_b_of_mod6_ne_one hb_primes (by decide) (by decide)
  have hcop_sQ : IsCoprime s Q := by
    apply isCoprime_int_of_no_common_prime
    intro q hq hqs hqQ
    have hq_eq5 : q = 5 := hq5 q hq hqs hqQ
    subst hq_eq5
    have h5a5 : (5 : ℤ) ∣ (a : ℤ) ^ 5 := heq ▸ dvd_mul_of_dvd_left hqs Q
    have h5a_nat : 5 ∣ a ^ 5 := Int.natCast_dvd_natCast.mp (by simpa using h5a5)
    exact hn5a ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5a_nat)
  obtain ⟨c, hc⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop_sQ (by decide : Odd 5) heq.symm
  obtain ⟨d, hd⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop_sQ.symm (by decide : Odd 5)
    ((mul_comm Q s).trans heq.symm)
  have ha_cd : (a : ℤ) = c * d := by
    apply pow5_inj_int
    rw [heq, hc, hd]; ring
  have hcop_cd : IsCoprime c d := by
    apply isCoprime_int_of_no_common_prime
    intro q hq hqc hqd
    have hqs : (q : ℤ) ∣ s := hc ▸ dvd_pow hqc (by omega)
    have hqQ : (q : ℤ) ∣ Q := hd ▸ dvd_pow hqd (by omega)
    have hcop_nat : s.natAbs.Coprime Q.natAbs := Int.isCoprime_iff_gcd_eq_one.mp hcop_sQ
    have hg := Nat.dvd_gcd (Int.natCast_dvd.mp hqs) (Int.natCast_dvd.mp hqQ)
    rw [hcop_nat.gcd_eq_one] at hg
    have := hq.two_le
    have := Nat.le_of_dvd (by omega) hg
    omega
  have hc0 : c ≠ 0 := by intro h; subst h; simp at hc; exact hs0 hc
  have hn3c : ¬ (3 : ℤ) ∣ c := fun h3c => h3s (hc ▸ dvd_pow h3c (by omega))
  have hn5c : ¬ (5 : ℤ) ∣ c := by
    intro h5c
    have h5a : (5 : ℤ) ∣ (a : ℤ) := ha_cd ▸ dvd_mul_of_dvd_left h5c d
    exact hn5a (Int.natCast_dvd_natCast.mp (by simpa using h5a))
  obtain ⟨hd30, hb5, hd5_11, hb11⟩ :=
    unramified_mod_invariants hn5b hn11b hcop_cd hn5c hc hd h4b hQsb hQ2 hQ3
  have hnorm_a : (a : ℤ) ^ 10 + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 5 := by
    linear_combination hnorm + (s * Q + (a : ℤ) ^ 5) * heq
  have hd_primes : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ d → q % 30 = 1 ∨ q % 30 = 29 := by
    intro q hq hqd
    have hqQ : (q : ℤ) ∣ Q := hd ▸ dvd_pow hqd (by omega)
    have hq_ne5 : q ≠ 5 := by intro h5; subst h5; obtain ⟨m, hm⟩ := hqd; omega
    exact prime_dvd_Q_mod30 hb6 hcop hb_eq hq5 ht_eq heq hq hqQ hq_ne5
  have heven : 2 ∣ a → (32 : ℤ) ∣ s ∧ b % 24 = 19 ∧ d % 8 = 5 := by
    intro h2a
    obtain ⟨h32s, hb24, hQ8⟩ := even_a_lock rfl hb6 huv hpar h4b hQbv heq h2a
    have hd_odd : d % 2 = 1 := by omega
    have hd5_8 := pow5_emod8_of_odd hd_odd
    rw [hd] at hQ8
    exact ⟨h32s, hb24, hd5_8.symm.trans hQ8⟩
  by_cases hd1 : d = 1
  · subst hd1
    have hQ1 : Q = 1 := by simpa using hd
    have ha_c : c = (a : ℤ) := by omega
    have hs_a5 : s = (a : ℤ) ^ 5 := by rw [hc, ha_c]
    exact unramified_unit_case hH1 rfl hb7 hb6 ht hcop h3a hn5a hb_primes huv hb_eq hv0 hpar
      h4b hQbv h4Q h16Q htbv hnorm_a hb5 hb11
      (fun h2a => (even_a_lock rfl hb6 huv hpar h4b hQbv heq h2a).2.2) hs_a5 hQ1
  · obtain ⟨hd_abs, hb_big⟩ := unramified_nontriv_b_bound hb7 hs0 hd hd30 hd1 h5bQ h4Q5b
    exact hH2 a b t u v c d ha hb_big hb6 hb5 hb11 ht hcop h3a hn5a hb_primes
      huv hb_eq hcop_cd hc0 hd_abs ha_cd hc hn3c hn5c hd30 hd5_11 hd_primes heven
      hnorm_a htbv (by rw [← hQbv, hd])

private theorem ramified_5adic_descent {a b : ℕ} {s Q : ℤ}
    (h5a : 5 ∣ a) (hn5b : ¬ 5 ∣ b)
    (hQsb : Q = s ^ 4 - 5 * (b : ℤ) * s ^ 2 + 5 * (b : ℤ) ^ 2)
    (hq5 : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ s → (q : ℤ) ∣ Q → q = 5)
    (heq : (a : ℤ) ^ 5 = s * Q) :
    ∃ c d : ℤ, s = 625 * c ^ 5 ∧ Q = 5 * d ^ 5 ∧ (a : ℤ) = 5 * c * d ∧
      IsCoprime c d ∧ ¬ (5 : ℤ) ∣ d ∧ (25 : ℤ) ∣ d ^ 5 - (b : ℤ) ^ 2 := by
  obtain ⟨a1, ha1⟩ := h5a
  have h5s : (5 : ℤ) ∣ s := by
    have h5_prod : (5 : ℤ) ∣ s * Q := by
      refine ⟨625 * (a1 : ℤ) ^ 5, ?_⟩
      rw [← heq, ha1]; push_cast; ring
    have h5_nat : 5 ∣ s.natAbs * Q.natAbs := by
      simpa [Int.natAbs_mul] using Int.natCast_dvd.mp h5_prod
    rcases (by decide : Nat.Prime 5).dvd_mul.mp h5_nat with h | h
    · exact Int.natCast_dvd.mpr h
    · have h5Q : (5 : ℤ) ∣ Q := Int.natCast_dvd.mpr h
      have h5s4 : (5 : ℤ) ∣ s ^ 4 := by
        have : s ^ 4 = Q + 5 * ((b : ℤ) * s ^ 2 - (b : ℤ) ^ 2) := by linear_combination -hQsb
        rw [this]
        exact dvd_add h5Q (dvd_mul_right 5 _)
      have h5s_nat : 5 ∣ s.natAbs ^ 4 := by
        simpa [Int.natAbs_pow] using Int.natCast_dvd.mp h5s4
      exact Int.natCast_dvd.mpr ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5s_nat)
  obtain ⟨s1, hs1⟩ := h5s
  have h5Q : (5 : ℤ) ∣ Q := by
    refine ⟨125 * s1 ^ 4 - 25 * (b : ℤ) * s1 ^ 2 + (b : ℤ) ^ 2, ?_⟩
    rw [hQsb, hs1]; ring
  obtain ⟨Q1, hQ1⟩ := h5Q
  have hQ1_eq : Q1 = 125 * s1 ^ 4 - 25 * (b : ℤ) * s1 ^ 2 + (b : ℤ) ^ 2 := by
    have : 5 * Q1 = 5 * (125 * s1 ^ 4 - 25 * (b : ℤ) * s1 ^ 2 + (b : ℤ) ^ 2) := by
      rw [← hQ1, hQsb, hs1]; ring
    omega
  have hn5Q1 : ¬ (5 : ℤ) ∣ Q1 := by
    intro h5Q1
    have h5b2 : (5 : ℤ) ∣ (b : ℤ) ^ 2 := by
      have : (b : ℤ) ^ 2 = Q1 - 5 * (25 * s1 ^ 4 - 5 * (b : ℤ) * s1 ^ 2) := by
        linear_combination -hQ1_eq
      rw [this]
      exact dvd_sub h5Q1 (dvd_mul_right 5 _)
    have h5b_nat : 5 ∣ b ^ 2 := Int.natCast_dvd_natCast.mp (by simpa using h5b2)
    exact hn5b ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5b_nat)
  have h125_eq : 125 * (a1 : ℤ) ^ 5 = s1 * Q1 := by
    have h25 : 25 * (125 * (a1 : ℤ) ^ 5) = 25 * (s1 * Q1) := by
      calc 25 * (125 * (a1 : ℤ) ^ 5) = (5 * (a1 : ℤ)) ^ 5 := by ring
        _ = (a : ℤ) ^ 5 := by rw [ha1]; push_cast; ring
        _ = s * Q := heq
        _ = (5 * s1) * (5 * Q1) := by rw [hs1, hQ1]
        _ = 25 * (s1 * Q1) := by ring
    omega
  have h125_s1 : (125 : ℤ) ∣ s1 := by
    have h125_nat : 125 ∣ s1.natAbs * Q1.natAbs := by
      have : (125 : ℤ) ∣ s1 * Q1 := ⟨(a1 : ℤ) ^ 5, h125_eq.symm⟩
      simpa [Int.natAbs_mul] using Int.natCast_dvd.mp this
    have hcop_125 : Nat.Coprime 125 Q1.natAbs := by
      apply Nat.coprime_of_dvd
      intro p hp hp125 hpQ1
      have hp5 : p = 5 := by
        have h5p := hp.dvd_of_dvd_pow (show p ∣ 5 ^ 3 from by simpa using hp125)
        exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5p
      subst hp5
      exact hn5Q1 (Int.natCast_dvd.mpr hpQ1)
    exact Int.natCast_dvd.mpr (hcop_125.dvd_of_dvd_mul_right h125_nat)
  obtain ⟨s2, hs2⟩ := h125_s1
  have ha1_eq : s2 * Q1 = (a1 : ℤ) ^ 5 := by
    have : 125 * (s2 * Q1) = 125 * (a1 : ℤ) ^ 5 := by
      rw [h125_eq, hs2]; ring
    omega
  have hcop_s2Q1 : IsCoprime s2 Q1 := by
    apply isCoprime_int_of_no_common_prime
    intro q hq hqs2 hqQ1
    have hqs : (q : ℤ) ∣ s := by
      rw [hs1, hs2]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hqs2 125) 5
    have hqQ : (q : ℤ) ∣ Q := hQ1 ▸ dvd_mul_of_dvd_right hqQ1 5
    have hq_eq5 : q = 5 := hq5 q hq hqs hqQ
    subst hq_eq5
    exact hn5Q1 hqQ1
  obtain ⟨c, hc⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop_s2Q1 (by decide : Odd 5) ha1_eq
  obtain ⟨d, hd⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop_s2Q1.symm (by decide : Odd 5)
    ((mul_comm Q1 s2).trans ha1_eq)
  have hs_625 : s = 625 * c ^ 5 := by rw [hs1, hs2, hc]; ring
  have hQ_5d : Q = 5 * d ^ 5 := by rw [hQ1, hd]
  have ha_5cd : (a : ℤ) = 5 * c * d := by
    apply pow5_inj_int
    rw [heq, hs_625, hQ_5d]; ring
  have hcop_cd : IsCoprime c d := by
    apply isCoprime_int_of_no_common_prime
    intro q hq hqc hqd
    have hqs2 : (q : ℤ) ∣ s2 := hc ▸ dvd_pow hqc (by omega)
    have hqQ1 : (q : ℤ) ∣ Q1 := hd ▸ dvd_pow hqd (by omega)
    have hcop_nat : s2.natAbs.Coprime Q1.natAbs := Int.isCoprime_iff_gcd_eq_one.mp hcop_s2Q1
    have hg := Nat.dvd_gcd (Int.natCast_dvd.mp hqs2) (Int.natCast_dvd.mp hqQ1)
    rw [hcop_nat.gcd_eq_one] at hg
    have := hq.two_le
    have := Nat.le_of_dvd (by omega) hg
    omega
  have hn5d : ¬ (5 : ℤ) ∣ d := fun h5d => hn5Q1 (hd ▸ dvd_pow h5d (by omega))
  have h25_diff : (25 : ℤ) ∣ d ^ 5 - (b : ℤ) ^ 2 :=
    ⟨5 * s1 ^ 4 - (b : ℤ) * s1 ^ 2, by linear_combination -hd + hQ1_eq⟩
  exact ⟨c, d, hs_625, hQ_5d, ha_5cd, hcop_cd, hn5d, h25_diff⟩

private theorem ramified_mod_invariants {b : ℕ} {v s Q c d : ℤ}
    (hb6 : b % 6 = 1) (hn5b : ¬ 5 ∣ b) (hn11b : ¬ 11 ∣ b)
    (hcop_cd : IsCoprime c d) (hs_625 : s = 625 * c ^ 5) (hQ_5d : Q = 5 * d ^ 5)
    (h25_diff : (25 : ℤ) ∣ d ^ 5 - (b : ℤ) ^ 2)
    (h4b : 4 * (b : ℤ) = s ^ 2 + 3 * v ^ 2)
    (hQsb : Q = s ^ 4 - 5 * (b : ℤ) * s ^ 2 + 5 * (b : ℤ) ^ 2)
    (hQ2 : Q % 2 = 1) (hQ3 : Q % 3 = 1) :
    d % 30 = 29 ∧ (b % 150 = 7 ∨ b % 150 = 43) ∧
      (v % 25 = 1 ∨ v % 25 = 7 ∨ v % 25 = 18 ∨ v % 25 = 24) ∧
      d ^ 5 % 11 = 1 ∧ (b % 11 = 1 ∨ b % 11 = 4) ∧ 59 ≤ d.natAbs := by
  have hd_odd : d % 2 = 1 := by
    by_contra hne
    have h2d : (2 : ℤ) ∣ d := ⟨d / 2, by omega⟩
    obtain ⟨m, hm⟩ := hQ_5d ▸ dvd_mul_of_dvd_right (dvd_pow h2d (by omega : 5 ≠ 0)) 5
    omega
  have hd3 : d % 3 = 2 := by
    have h1 := pow5_emod3 d
    obtain ⟨k, hk⟩ : ∃ k : ℤ, d ^ 5 = d + 3 * k := ⟨(d ^ 5 - d) / 3, by omega⟩
    have h5d5 : 5 * d ^ 5 = 2 * d + 3 * (d + 5 * k) := by rw [hk]; ring
    rw [hQ_5d] at hQ3
    omega
  have hb_ne0_5 : b % 5 ≠ 0 := fun h => hn5b (Nat.dvd_of_mod_eq_zero h)
  have h4b_25 : (25 : ℤ) ∣ 4 * (b : ℤ) - 3 * v ^ 2 :=
    ⟨15625 * (c ^ 5) ^ 2, by rw [h4b, hs_625]; ring⟩
  have hd5 : d % 5 = 4 := by
    have hb5z : (b : ZMod 5) ≠ 0 := fun h => hn5b ((ZMod.natCast_eq_zero_iff b 5).mp h)
    have h4b5 : (4 : ZMod 5) * (b : ZMod 5) = 3 * (v : ZMod 5) ^ 2 := by
      have h5 : (5 : ℤ) ∣ 4 * (b : ℤ) - 3 * v ^ 2 := dvd_trans (by decide : (5 : ℤ) ∣ 25) h4b_25
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (4 * (b : ℤ) - 3 * v ^ 2) 5).mpr h5
      push_cast at hz; linear_combination hz
    have hb2_5 : (b : ZMod 5) ^ 2 = 4 := by
      have hchk : ∀ x y : ZMod 5, x ≠ 0 → 4 * x = 3 * y ^ 2 → x ^ 2 = 4 := by
        intro x y hx hxy
        have hvy : y ≠ 0 := by
          intro hy0; rw [hy0] at hxy
          have h4x : (4 : ZMod 5) * x = 0 := by simpa using hxy
          have h4ne : (4 : ZMod 5) ≠ 0 := by decide
          exact hx (zmod5_mul_eq_zero_left h4ne h4x)
        rcases zmod5_sq_vals y hvy with h1 | h4
        · rw [h1] at hxy
          have h1' : ∀ z : ZMod 5, 4 * z = 3 * 1 → z ^ 2 = 4 := by decide
          exact h1' x hxy
        · rw [h4] at hxy
          have h4' : ∀ z : ZMod 5, 4 * z = 3 * 4 → z ^ 2 = 4 := by decide
          exact h4' x hxy
      exact hchk (b : ZMod 5) (v : ZMod 5) hb5z h4b5
    have hd5z : (d : ZMod 5) ^ 5 = 4 := by
      have h5 : (5 : ℤ) ∣ d ^ 5 - (b : ℤ) ^ 2 := dvd_trans (by decide : (5 : ℤ) ∣ 25) h25_diff
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (d ^ 5 - (b : ℤ) ^ 2) 5).mpr h5
      push_cast at hz; linear_combination hz + hb2_5
    have hdv : (5 : ℤ) ∣ d ^ 5 - 4 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (d ^ 5 - 4) 5).mp
      push_cast; rw [hd5z, sub_self]
    have h1 := pow5_emod5 d
    obtain ⟨k, hk⟩ := hdv; omega
  have hd30 : d % 30 = 29 := by omega
  have hb25 : b % 25 = 7 ∨ b % 25 = 18 := by
    have hd5_25 : d ^ 5 % 25 = 24 := by
      obtain ⟨k, hk⟩ : ∃ k : ℤ, d = 5 * k - 1 := ⟨(d + 1) / 5, by omega⟩
      have hq25 : d ^ 5 = 25 * (125 * k ^ 5 - 125 * k ^ 4 + 50 * k ^ 3 - 10 * k ^ 2 + k) - 1 := by
        rw [hk]; ring
      have haux : ∀ z q : ℤ, z = 25 * q - 1 → z % 25 = 24 := fun z q h => by omega
      exact haux _ _ hq25
    obtain ⟨m, hm⟩ := h25_diff
    have hb2_25 : (b : ℤ) ^ 2 % 25 = 24 := by omega
    have hchk : ∀ x : ZMod 25, x ^ 2 = 24 → x = 7 ∨ x = 18 := by decide
    have hx : (b : ZMod 25) ^ 2 = 24 := by
      have hdv : (25 : ℤ) ∣ (b : ℤ) ^ 2 - 24 := ⟨((b : ℤ) ^ 2 - 24) / 25, by omega⟩
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((b : ℤ) ^ 2 - 24) 25).mpr hdv
      push_cast at hz
      linear_combination hz
    rcases hchk (b : ZMod 25) hx with h7 | h18
    · left
      have hdv : (25 : ℤ) ∣ (b : ℤ) - 7 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((b : ℤ) - 7) 25).mp
        push_cast; rw [h7, sub_self]
      obtain ⟨k, hk⟩ := hdv; omega
    · right
      have hdv : (25 : ℤ) ∣ (b : ℤ) - 18 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((b : ℤ) - 18) 25).mp
        push_cast; rw [h18, sub_self]
      obtain ⟨k, hk⟩ := hdv; omega
  have hb150 : b % 150 = 7 ∨ b % 150 = 43 := by omega
  have hv25 : v % 25 = 1 ∨ v % 25 = 7 ∨ v % 25 = 18 ∨ v % 25 = 24 := by
    obtain ⟨m, hm⟩ := h4b_25
    have hchk : ∀ x : ZMod 25, (3 * x ^ 2 = 3 ∨ 3 * x ^ 2 = 22) →
        x = 1 ∨ x = 7 ∨ x = 18 ∨ x = 24 := by decide
    have h3v2 : (3 : ZMod 25) * (v : ZMod 25) ^ 2 = 3 ∨
        (3 : ZMod 25) * (v : ZMod 25) ^ 2 = 22 := by
      rcases hb25 with h7 | h18
      · left
        have hdv : (25 : ℤ) ∣ 3 * v ^ 2 - 3 := ⟨(3 * v ^ 2 - 3) / 25, by omega⟩
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (3 * v ^ 2 - 3) 25).mpr hdv
        push_cast at hz; linear_combination hz
      · right
        have hdv : (25 : ℤ) ∣ 3 * v ^ 2 - 22 := ⟨(3 * v ^ 2 - 22) / 25, by omega⟩
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (3 * v ^ 2 - 22) 25).mpr hdv
        push_cast at hz; linear_combination hz
    rcases hchk (v : ZMod 25) h3v2 with h1 | h7 | h18 | h24
    · left
      have hdv : (25 : ℤ) ∣ v - 1 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd (v - 1) 25).mp
        push_cast; rw [h1, sub_self]
      obtain ⟨k, hk⟩ := hdv; omega
    · right; left
      have hdv : (25 : ℤ) ∣ v - 7 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd (v - 7) 25).mp
        push_cast; rw [h7, sub_self]
      obtain ⟨k, hk⟩ := hdv; omega
    · right; right; left
      have hdv : (25 : ℤ) ∣ v - 18 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd (v - 18) 25).mp
        push_cast; rw [h18, sub_self]
      obtain ⟨k, hk⟩ := hdv; omega
    · right; right; right
      have hdv : (25 : ℤ) ∣ v - 24 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd (v - 24) 25).mp
        push_cast; rw [h24, sub_self]
      obtain ⟨k, hk⟩ := hdv; omega
  have hmod11 := mod11_ram hn11b hcop_cd hs_625 h4b (hQ_5d ▸ hQsb)
  have hd_abs : 59 ≤ d.natAbs := by
    by_contra hlt
    have hcases : d = -31 ∨ d = -1 ∨ d = 29 := by omega
    rcases hcases with rfl | rfl | rfl <;> norm_num at hmod11
  exact ⟨hd30, hb150, hv25, hmod11.1, hmod11.2, hd_abs⟩

private theorem ramified_d_mod8 {z : ℤ} (h30 : z % 30 = 29) (h5 : (5 * z ^ 5) % 8 = 5) :
    z % 8 = 1 := by
  have ho : z % 2 = 1 := by omega
  have h58 := pow5_emod8_of_odd ho
  obtain ⟨m, hm⟩ : ∃ m : ℤ, z ^ 5 = z + 8 * m := ⟨(z ^ 5 - z) / 8, by omega⟩
  have h5d5 : 5 * z ^ 5 = 5 * z + 8 * (5 * m) := by rw [hm]; ring
  omega

private theorem ramified_even_lock {a b : ℕ} {u v s Q c d : ℤ}
    (hs : s = 2 * u - v) (hb6 : b % 6 = 1) (huv : IsCoprime u v)
    (hpar : v % 2 = (a : ℤ) % 2)
    (h4b : 4 * (b : ℤ) = s ^ 2 + 3 * v ^ 2)
    (hQbv : Q = (b : ℤ) ^ 2 - 9 * (b : ℤ) * v ^ 2 + 9 * v ^ 4)
    (heq : (a : ℤ) ^ 5 = s * Q) (hs_625 : s = 625 * c ^ 5)
    (hQ_5d : Q = 5 * d ^ 5) (hd30 : d % 30 = 29) (h2a : 2 ∣ a) :
    (20000 : ℤ) ∣ s ∧ b % 24 = 19 ∧ d % 8 = 1 := by
  obtain ⟨h32s, hb24, hQ8⟩ := even_a_lock hs hb6 huv hpar h4b hQbv heq h2a
  have h20000 : (20000 : ℤ) ∣ s := by
    have h32_c5 : (32 : ℤ) ∣ 625 * c ^ 5 := hs_625 ▸ h32s
    have h32_nat : 32 ∣ 625 * c.natAbs ^ 5 := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natCast_dvd.mp h32_c5
    have h32_c5_nat : 32 ∣ c.natAbs ^ 5 :=
      ((by decide : Nat.Coprime 32 625)).dvd_of_dvd_mul_left h32_nat
    have h32_c5_int : (32 : ℤ) ∣ c ^ 5 :=
      Int.natCast_dvd.mpr (by rwa [Int.natAbs_pow])
    obtain ⟨m, hm⟩ := h32_c5_int
    exact ⟨m, by rw [hs_625, hm]; ring⟩
  exact ⟨h20000, hb24, ramified_d_mod8 hd30 (hQ_5d ▸ hQ8)⟩

private theorem ramified_b_bound {b : ℕ} {v s c : ℤ}
    (hc0 : c ≠ 0) (hv0 : v ≠ 0) (h4b : 4 * (b : ℤ) = s ^ 2 + 3 * v ^ 2)
    (hs_625 : s = 625 * c ^ 5) : 97657 ≤ b := by
  have hsq1 : ∀ z : ℤ, z ≠ 0 → (1 : ℤ) ≤ z ^ 2 := fun z hz => by
    rcases (by omega : z ≤ -1 ∨ 1 ≤ z) with h | h <;> nlinarith only [h]
  have hc10 : (1 : ℤ) ≤ (c ^ 5) ^ 2 := hsq1 (c ^ 5) (pow_ne_zero 5 hc0)
  have hv1 : (1 : ℤ) ≤ v ^ 2 := hsq1 v hv0
  have h4b_ge : (390628 : ℤ) ≤ 4 * (b : ℤ) := by
    have : 4 * (b : ℤ) = 390625 * (c ^ 5) ^ 2 + 3 * v ^ 2 := by rw [h4b, hs_625]; ring
    nlinarith only [this, hc10, hv1]
  have hbz : (97657 : ℤ) ≤ (b : ℤ) := by linarith only [h4b_ge]
  exact_mod_cast hbz

private theorem ramified_branch (hH3 : H3)
    {a b t : ℕ} {u v : ℤ}
    (ha : 0 < a) (h5a : 5 ∣ a) (hb6 : b % 6 = 1) (ht : 0 < t)
    (hcop : a.Coprime b) (h3a : ¬ 3 ∣ a) (hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1)
    (huv : IsCoprime u v) (hb_eq : u ^ 2 - u * v + v ^ 2 = (b : ℤ))
    (h3s : ¬ (3 : ℤ) ∣ 2 * u - v) (hs0 : 2 * u - v ≠ 0) (hv0 : v ≠ 0)
    (hpar : v % 2 = (a : ℤ) % 2)
    (hq5 : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ 2 * u - v →
      (q : ℤ) ∣ u ^ 4 - 2 * u ^ 3 * v - 6 * u ^ 2 * v ^ 2 + 7 * u * v ^ 3 + v ^ 4 → q = 5)
    (ht_eq : (t : ℤ) = v * (5 * u ^ 4 - 10 * u ^ 3 * v + 5 * u * v ^ 3 - v ^ 4))
    (heq : (a : ℤ) ^ 5 = (2 * u - v) *
      (u ^ 4 - 2 * u ^ 3 * v - 6 * u ^ 2 * v ^ 2 + 7 * u * v ^ 3 + v ^ 4)) : False := by
  set s : ℤ := 2 * u - v
  set Q : ℤ := u ^ 4 - 2 * u ^ 3 * v - 6 * u ^ 2 * v ^ 2 + 7 * u * v ^ 3 + v ^ 4
  obtain ⟨h4b, hQbv, hQsb, _, _, htbv, _, hnorm, _, _⟩ :=
    alg_identities (s := s) (Q := Q) rfl rfl hb_eq ht_eq
  obtain ⟨hQ2, hQ3⟩ := Q_mod2_mod3 hb6 hQbv
  have hn5b : ¬ 5 ∣ b := not_dvd_b_of_mod6_ne_one hb_primes (by decide) (by decide)
  have hn11b : ¬ 11 ∣ b := not_dvd_b_of_mod6_ne_one hb_primes (by decide) (by decide)
  obtain ⟨c, d, hs_625, hQ_5d, ha_5cd, hcop_cd, hn5d, h25_diff⟩ :=
    ramified_5adic_descent h5a hn5b hQsb hq5 heq
  obtain ⟨hd30, hb150, hv25, hd5_11, hb11, hd_abs⟩ :=
    ramified_mod_invariants hb6 hn5b hn11b hcop_cd hs_625 hQ_5d h25_diff h4b hQsb hQ2 hQ3
  have hcop_5cd : IsCoprime (5 * c) d := by
    apply isCoprime_int_of_no_common_prime
    intro q hq hq5c hqd
    have h5c_nat : q ∣ 5 * c.natAbs := by
      simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hq5c
    rcases hq.dvd_mul.mp h5c_nat with hq5' | hqc'
    · have hq_eq5 : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp hq5'
      subst hq_eq5
      exact hn5d hqd
    · have hcop_nat : c.natAbs.Coprime d.natAbs := Int.isCoprime_iff_gcd_eq_one.mp hcop_cd
      have hg := Nat.dvd_gcd hqc' (Int.natCast_dvd.mp hqd)
      rw [hcop_nat.gcd_eq_one] at hg
      have := hq.two_le
      have := Nat.le_of_dvd (by omega) hg
      omega
  have hc0 : c ≠ 0 := by intro h; subst h; simp at hs_625; exact hs0 hs_625
  have hn3c : ¬ (3 : ℤ) ∣ c := fun h3c =>
    h3s (hs_625 ▸ dvd_mul_of_dvd_right (dvd_pow h3c (by omega)) 625)
  have hb_big : 97657 ≤ b := ramified_b_bound hc0 hv0 h4b hs_625
  have hnorm_a : (a : ℤ) ^ 10 + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 5 := by
    linear_combination hnorm + (s * Q + (a : ℤ) ^ 5) * heq
  have hd_primes : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ d → q % 30 = 1 ∨ q % 30 = 29 := by
    intro q hq hqd
    have hqQ : (q : ℤ) ∣ Q := hQ_5d ▸ dvd_mul_of_dvd_right (dvd_pow hqd (by omega)) 5
    have hq_ne5 : q ≠ 5 := by intro h5; subst h5; exact hn5d hqd
    exact prime_dvd_Q_mod30 hb6 hcop hb_eq hq5 ht_eq heq hq hqQ hq_ne5
  have heven : 2 ∣ a → (20000 : ℤ) ∣ s ∧ b % 24 = 19 ∧ d % 8 = 1 :=
    ramified_even_lock rfl hb6 huv hpar h4b hQbv heq hs_625 hQ_5d hd30
  exact hH3 a b t u v c d ha h5a hb_big hb150 hb11 ht hcop h3a hb_primes
    huv hb_eq hcop_5cd hc0 hd_abs ha_5cd hs_625 hn3c hd30 hd5_11 hv25 hd_primes heven
    hnorm_a htbv (by rw [← hQbv, hQ_5d])

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1.H1 := by
  intro hH1 hH2 hH3 a b t u v ha hb7 ht _ht_ne hcop _htcop h3a _h3b hb6 _hbO hb_primes _h2adic huv hb_eq _h3uv h3s hs0 hv0 hpar hq5 ht_eq heq
  by_cases h5a : 5 ∣ a
  · exact ramified_branch hH3 ha h5a hb6 ht hcop h3a hb_primes huv hb_eq h3s hs0 hv0 hpar hq5 ht_eq heq
  · exact unramified_branch hH1 hH2 ha h5a hb7 hb6 ht hcop h3a hb_primes huv hb_eq h3s hs0 hv0 hpar hq5 ht_eq heq

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H1_R1
