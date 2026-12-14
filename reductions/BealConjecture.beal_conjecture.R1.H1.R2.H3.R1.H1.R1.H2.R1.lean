import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H1.R2.H3.R1.H1.R1.H2.R1 of step BealConjecture.beal_conjecture.R1.H1.R2.H3.R1.H1.R1.H2
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
Complete Clean-Room `p = 7` 7-Adic Seventh-Power Descent, Universal `Zsqrtd (-3)` Frobenius
Cyclotomic Prime-Factor Law (`q % (6 * p) ∈ {1, 6 * p - 1}`), and General Prime `11 ≤ p`
Reduction of `BealConjecture.beal_conjecture.R1.H1.R2.H3.R1.H1.R1.H2`
(unramified `(3, 3, p)` Eisenstein descent for primes `7 ≤ p`:
`(⟨2 * u - v, v⟩ : Zsqrtd (-3)) ^ p ≠ ⟨2 ^ (p - 1) * a ^ p, 2 ^ (p - 1) * t⟩`).

Proves unconditionally inside `Helpers`:
1. **Universal `Zsqrtd (-3)` odd-power binomial induction & norm identity (all primes `7 ≤ p`):**
   * `(a : ℤ) ^ (2 * p) + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ p` and `4 * b = s ^ 2 + 3 * v ^ 2`
     (`s := 2 * u - v`).
   * Exact cofactor factorization `(a : ℤ) ^ p = s * Q` with `Odd Q`,
     `s ^ 2 ∣ 2 ^ (p - 1) * Q - p * (-3 * v ^ 2) ^ ((p - 1) / 2)`, common-prime bound `q = p`,
     unconditional `p`-adic lift `p ∣ a → (p : ℤ) ^ (p - 1) ∣ s`, and unconditional even-`a` lock
     `Even a → (2 ^ p : ℤ) ∣ s ∧ b % 24 = 19`.
2. **Self-contained general-`p` `Zsqrtd (-3)` Frobenius cyclotomic prime-factor law:**
   Every prime `q ≠ p` dividing `Q` satisfies `q % (6 * p) = 1 ∨ q % (6 * p) = 6 * p - 1`
   (in particular `q % 42 ∈ {1, 41}` for `p = 7`).
3. **Clean 4-way split (`p = 7` into 3 sharpened seventh-power walls + `11 ≤ p` general wall):**
   * `H1` (`p = 7`, `¬ 7 ∣ a`, unit sextic `Q_6 = 1`): kills `Even a` (`Q_6 % 8 = 3 ≠ 1`) and
     `a = 1` (`-7 * b * (b - 1) ^ 2 = 0`), proving `5 ≤ a`, `Odd a`, `¬ 29 ∣ a`,
     `1525878907 ≤ b`, `b % 12 = 1`, `b % 29 = 1`, and `v % 29 ∈ {1, 28}`.
   * `H2` (`p = 7`, `¬ 7 ∣ a`, nontrivial sextic `Q_6 = d ^ 7`): proves `2 * u - v = c ^ 7`,
     `a = c * d`, `d % 126 = 1`, `127 ≤ d.natAbs`, `∀ q.Prime ∣ d → q % 42 ∈ {1, 41}`, and
     `Even a → 128 ∣ 2 * u - v ∧ b % 24 = 19 ∧ d % 8 = 3`.
   * `H3` (`p = 7`, `7 ∣ a`, ramified `7 ∥ Q_6`): proves `2 * u - v = 117649 * c ^ 7`,
     `Q_6 = 7 * d ^ 7`, `a = 7 * c * d`, `3460321801 ≤ b`, `b % 294 ∈ {19, 31, 97}`,
     `v % 49 ∈ {3, 5, 8, 41, 44, 46}`, `d % 126 = 85`, `41 ≤ d.natAbs`,
     `∀ q.Prime ∣ d → q % 42 ∈ {1, 41}`, and `Even a → 15059072 ∣ 2 * u - v ∧ b % 24 = 19 ∧ d % 8 = 5`.
   * `H4` (prime `11 ≤ p`): general Eisenstein `p`-th power wall enriched with the exact
     norm equation, cofactor `Q` (`Odd Q`, common-prime bound `q = p`, cyclotomic prime law
     `q % (6 * p) ∈ {1, 6 * p - 1}`), even-`a` lock (`2 ^ p ∣ 2 * u - v`, `2048 ∣ 2 * u - v`,
     `b % 24 = 19`, `1048579 ≤ b`), and `p`-adic lift `p ∣ a → p ^ (p - 1) ∣ 2 * u - v`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H2_R1

/-- Unramified `(3, 3, 7)` unit-sextic wall (`¬ 7 ∣ a`, `Q_6 = 1`): kills `Even a` and `a = 1`,
proving `5 ≤ a`, `Odd a`, `¬ 29 ∣ a`, `1525878907 ≤ b`, `b % 12 = 1`, `b % 29 = 1`, and
`v % 29 ∈ {1, 28}`. -/
def H1 : Prop :=
  ∀ a b t : ℕ, ∀ u v : ℤ,
    5 ≤ a → Odd a → ¬ 3 ∣ a → ¬ 7 ∣ a → ¬ 29 ∣ a →
    1525878907 ≤ b → b % 12 = 1 → b % 29 = 1 → 0 < t →
    a.Coprime b → (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    IsCoprime u v → u ^ 2 - u * v + v ^ 2 = (b : ℤ) →
    4 * (b : ℤ) = (a : ℤ) ^ 14 + 3 * v ^ 2 →
    2 * u - v = (a : ℤ) ^ 7 → v ≠ 0 → v % 2 = 1 → (v % 29 = 1 ∨ v % 29 = 28) →
    (a : ℤ) ^ 14 + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 7 →
    (t : ℤ) = v * (7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * v ^ 2 +
      63 * (b : ℤ) * v ^ 4 - 27 * v ^ 6) →
    (b : ℤ) ^ 3 - 18 * (b : ℤ) ^ 2 * v ^ 2 + 45 * (b : ℤ) * v ^ 4 - 27 * v ^ 6 ≠ 1

/-- Unramified `(3, 3, 7)` nontrivial-sextic wall (`¬ 7 ∣ a`, `Q_6 = d ^ 7`, `127 ≤ d.natAbs`):
exact seventh-power descent `2 * u - v = c ^ 7`, `a = c * d`, `d % 126 = 1`, cyclotomic prime
law `q % 42 ∈ {1, 41}` on `d`, and even-`a` lock (`128 ∣ 2 * u - v ∧ b % 24 = 19 ∧ d % 8 = 3`). -/
def H2 : Prop :=
  ∀ a b t : ℕ, ∀ u v c d : ℤ,
    0 < a → 7 ≤ b → b % 6 = 1 → 0 < t →
    a.Coprime b → ¬ 3 ∣ a → ¬ 7 ∣ a →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    IsCoprime u v → u ^ 2 - u * v + v ^ 2 = (b : ℤ) →
    IsCoprime c d → c ≠ 0 → 127 ≤ d.natAbs →
    (a : ℤ) = c * d → 2 * u - v = c ^ 7 →
    ¬ (3 : ℤ) ∣ c → ¬ (7 : ℤ) ∣ c → d % 126 = 1 →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ d → q % 42 = 1 ∨ q % 42 = 41) →
    (Even a → (128 : ℤ) ∣ 2 * u - v ∧ b % 24 = 19 ∧ d % 8 = 3) →
    (a : ℤ) ^ 14 + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 7 →
    (t : ℤ) = v * (7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * v ^ 2 +
      63 * (b : ℤ) * v ^ 4 - 27 * v ^ 6) →
    (b : ℤ) ^ 3 - 18 * (b : ℤ) ^ 2 * v ^ 2 + 45 * (b : ℤ) * v ^ 4 - 27 * v ^ 6 ≠ d ^ 7

/-- Ramified-at-7 `(3, 3, 7)` wall (`7 ∣ a`, `7 ∥ Q_6`, `117649 ∣ 2 * u - v`): exact 7-adic
seventh-power descent `2 * u - v = 117649 * c ^ 7`, `Q_6 = 7 * d ^ 7`, `a = 7 * c * d`,
`3460321801 ≤ b`, `b % 294 ∈ {19, 31, 97}`, `v % 49 ∈ {3, 5, 8, 41, 44, 46}`, `d % 126 = 85`,
`41 ≤ d.natAbs`, cyclotomic prime law `q % 42 ∈ {1, 41}` on `d`, and even-`a` lock. -/
def H3 : Prop :=
  ∀ a b t : ℕ, ∀ u v c d : ℤ,
    0 < a → 7 ∣ a → 3460321801 ≤ b →
    (b % 294 = 19 ∨ b % 294 = 31 ∨ b % 294 = 97) → 0 < t →
    a.Coprime b → ¬ 3 ∣ a →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    IsCoprime u v → u ^ 2 - u * v + v ^ 2 = (b : ℤ) →
    IsCoprime (7 * c) d → c ≠ 0 → 41 ≤ d.natAbs →
    (a : ℤ) = 7 * c * d → 2 * u - v = 117649 * c ^ 7 →
    ¬ (3 : ℤ) ∣ c → d % 126 = 85 →
    (v % 49 = 3 ∨ v % 49 = 5 ∨ v % 49 = 8 ∨ v % 49 = 41 ∨ v % 49 = 44 ∨ v % 49 = 46) →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ d → q % 42 = 1 ∨ q % 42 = 41) →
    (Even a → (15059072 : ℤ) ∣ 2 * u - v ∧ b % 24 = 19 ∧ d % 8 = 5) →
    (a : ℤ) ^ 14 + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 7 →
    (t : ℤ) = v * (7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * v ^ 2 +
      63 * (b : ℤ) * v ^ 4 - 27 * v ^ 6) →
    (b : ℤ) ^ 3 - 18 * (b : ℤ) ^ 2 * v ^ 2 + 45 * (b : ℤ) * v ^ 4 - 27 * v ^ 6 ≠ 7 * d ^ 7

/-- General unramified `(3, 3, p)` wall for primes `11 ≤ p`: enriched with exact norm equation,
odd cofactor `Q` (`a ^ p = (2 * u - v) * Q`, common-prime bound `q = p`, universal Frobenius
cyclotomic prime law `q % (6 * p) ∈ {1, 6 * p - 1}`), even-`a` 2-adic lock
(`2 ^ p ∣ 2 * u - v`, `2048 ∣ 2 * u - v`, `b % 24 = 19`, `1048579 ≤ b`), and `p`-adic lift
`p ∣ a → p ^ (p - 1) ∣ 2 * u - v`. -/
def H4 : Prop :=
  ∀ p a b t : ℕ, ∀ u v : ℤ,
    p.Prime → 11 ≤ p → 0 < a → 7 ≤ b → 0 < t → t ≠ a ^ p →
    a.Coprime b → t.Coprime b → ¬ 3 ∣ a → ¬ 3 ∣ b → b % 6 = 1 → Odd b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    IsCoprime u v → u ^ 2 - u * v + v ^ 2 = (b : ℤ) →
    4 * (b : ℤ) = (2 * u - v) ^ 2 + 3 * v ^ 2 →
    ¬ (3 : ℤ) ∣ u + v → ¬ (3 : ℤ) ∣ 2 * u - v →
    2 * u - v ≠ 0 → v ≠ 0 → v % 2 = (a : ℤ) % 2 →
    (a : ℤ) ^ (2 * p) + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ p →
    (∃ Q : ℤ, (a : ℤ) ^ p = (2 * u - v) * Q ∧ Odd Q ∧
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ 2 * u - v → (q : ℤ) ∣ Q → q = p) ∧
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ Q → q ≠ p → q % (6 * p) = 1 ∨ q % (6 * p) = 6 * p - 1)) →
    (Even a → (2 ^ p : ℤ) ∣ 2 * u - v ∧ (2048 : ℤ) ∣ 2 * u - v ∧ b % 24 = 19 ∧ 1048579 ≤ b) →
    (p ∣ a → ((p : ℤ) ^ (p - 1)) ∣ 2 * u - v) →
    (⟨2 * u - v, v⟩ : Zsqrtd (-3)) ^ p ≠ ⟨2 ^ (p - 1) * (a : ℤ) ^ p, 2 ^ (p - 1) * (t : ℤ)⟩

section Helpers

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

private theorem z3_norm_pow (x : Zsqrtd (-3)) (n : ℕ) :
    (x ^ n).re ^ 2 + 3 * (x ^ n).im ^ 2 = (x.re ^ 2 + 3 * x.im ^ 2) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ x k, pow_succ _ k, Zsqrtd.re_mul, Zsqrtd.im_mul]
    linear_combination (x.re ^ 2 + 3 * x.im ^ 2) * ih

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

private theorem z3_odd_pow_congr (s v : ℤ) :
    ∀ m : ℕ, ∃ R T : ℤ,
      ((⟨s, v⟩ : Zsqrtd (-3)) ^ (2 * m + 1)).re = s * R ∧
      ((⟨s, v⟩ : Zsqrtd (-3)) ^ (2 * m + 1)).im = v * T ∧
      s ^ 2 ∣ R - (2 * (m : ℤ) + 1) * (-3 * v ^ 2) ^ m ∧
      s ^ 2 ∣ T - (-3 * v ^ 2) ^ m := by
  intro m
  induction m with
  | zero =>
    refine ⟨1, 1, by simp, by simp, ⟨0, by ring⟩, ⟨0, by ring⟩⟩
  | succ k ih =>
    obtain ⟨R, T, hR, hT, ⟨kr, hkr⟩, ⟨kt, hkt⟩⟩ := ih
    have hstep : (⟨s, v⟩ : Zsqrtd (-3)) ^ (2 * (k + 1) + 1) =
        (⟨s, v⟩ : Zsqrtd (-3)) ^ (2 * k + 1) * ((⟨s, v⟩ : Zsqrtd (-3)) * ⟨s, v⟩) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, sq]
    refine ⟨R * (s ^ 2 - 3 * v ^ 2) - 6 * v ^ 2 * T,
      2 * s ^ 2 * R + (s ^ 2 - 3 * v ^ 2) * T, ?_, ?_, ?_, ?_⟩
    · rw [hstep, Zsqrtd.re_mul, Zsqrtd.re_mul, Zsqrtd.im_mul, hR, hT]; dsimp only; ring
    · rw [hstep, Zsqrtd.im_mul, Zsqrtd.re_mul, Zsqrtd.im_mul, hR, hT]; dsimp only; ring
    · refine ⟨R + (-3 * v ^ 2) * (kr + 2 * kt), ?_⟩
      push_cast
      rw [pow_succ]
      linear_combination (-3 * v ^ 2) * hkr + (-6 * v ^ 2) * hkt
    · refine ⟨2 * R + T + (-3 * v ^ 2) * kt, ?_⟩
      rw [pow_succ]
      linear_combination (-3 * v ^ 2) * hkt

private theorem exists_mul_mod_eq_one {p m : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) :
    ∃ e k : ℕ, m * e = p * k + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hm0 : (m : ZMod p) ≠ 0 := fun h => hnd ((ZMod.natCast_eq_zero_iff m p).mp h)
  let e : ℕ := ((m : ZMod p)⁻¹).val
  have hme : (m : ZMod p) * (e : ZMod p) = 1 := by
    dsimp only [e]
    rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ hm0]
  have hdvd : (p : ℤ) ∣ ((m * e : ℕ) : ℤ) - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [hme, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hk0 : 0 ≤ k := by
    have hme0 : (0 : ℤ) ≤ ((m * e : ℕ) : ℤ) := Int.natCast_nonneg _
    by_contra hlt
    have hk1 : k ≤ -1 := by omega
    nlinarith only [hk, hp2, hme0, hk1]
  refine ⟨e, k.toNat, ?_⟩
  have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
  zify
  rw [hk_eq]
  push_cast at hk
  linarith only [hk]

private theorem norm_eq_of_z3_pow {p a b t : ℕ} {s v : ℤ}
    (hp : 1 ≤ p) (h4b : 4 * (b : ℤ) = s ^ 2 + 3 * v ^ 2)
    (hpow : (⟨s, v⟩ : Zsqrtd (-3)) ^ p = ⟨2 ^ (p - 1) * (a : ℤ) ^ p, 2 ^ (p - 1) * (t : ℤ)⟩) :
    (a : ℤ) ^ (2 * p) + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ p := by
  have hn := z3_norm_pow (⟨s, v⟩ : Zsqrtd (-3)) p
  rw [hpow] at hn
  dsimp only at hn
  rw [← h4b] at hn
  have hlhs : (2 ^ (p - 1) * (a : ℤ) ^ p) ^ 2 + 3 * (2 ^ (p - 1) * (t : ℤ)) ^ 2 =
      (2 : ℤ) ^ (2 * (p - 1)) * ((a : ℤ) ^ (2 * p) + 3 * (t : ℤ) ^ 2) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    have h1 : (p - 1) * 2 = 2 * (p - 1) := by omega
    have h2 : p * 2 = 2 * p := by omega
    rw [h1, h2]; ring
  have hrhs : (4 * (b : ℤ)) ^ p = (2 : ℤ) ^ (2 * (p - 1)) * (4 * (b : ℤ) ^ p) := by
    rw [mul_pow, show (4 : ℤ) = 2 ^ 2 by ring, ← pow_mul,
      show 2 * p = 2 * (p - 1) + 2 by omega, pow_add]
    ring
  rw [hlhs, hrhs] at hn
  exact mul_left_cancel₀ (pow_ne_zero (2 * (p - 1)) (by decide : (2 : ℤ) ≠ 0)) hn

private theorem odd_cofactor_and_lifts {p a b t : ℕ} {u v : ℤ}
    (hp : p.Prime) (hp7 : 7 ≤ p) (hcop : a.Coprime b) (_h3a : ¬ 3 ∣ a)
    (hb6 : b % 6 = 1) (hbO : Odd b)
    (h2adic : (Even a ∧ t % 4 = 2 ∧ 2 ^ p ∣ a ^ p ∧ 32 ∣ a ^ p) ∨ (Odd a ∧ Odd t))
    (hb_eq : u ^ 2 - u * v + v ^ 2 = (b : ℤ))
    (h3s : ¬ (3 : ℤ) ∣ 2 * u - v) (hs0 : 2 * u - v ≠ 0) (hpar : v % 2 = (a : ℤ) % 2)
    (hs_dvd : (2 * u - v) ∣ (a : ℤ) ^ p)
    (hpow : (⟨2 * u - v, v⟩ : Zsqrtd (-3)) ^ p = ⟨2 ^ (p - 1) * (a : ℤ) ^ p, 2 ^ (p - 1) * (t : ℤ)⟩) :
    ∃ Q : ℤ, (a : ℤ) ^ p = (2 * u - v) * Q ∧ Odd Q ∧
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ 2 * u - v → (q : ℤ) ∣ Q → q = p) ∧
      (Even a → (2 ^ p : ℤ) ∣ 2 * u - v ∧ b % 24 = 19 ∧ 4 ^ (p - 1) + 3 ≤ b) ∧
      (p ∣ a → ((p : ℤ) ^ (p - 1)) ∣ 2 * u - v) := by
  set s : ℤ := 2 * u - v
  have h4b : 4 * (b : ℤ) = s ^ 2 + 3 * v ^ 2 := by dsimp only [s]; rw [← hb_eq]; ring
  have hp_odd : p = 2 * ((p - 1) / 2) + 1 := by
    have := hp.eq_two_or_odd.resolve_left (by omega)
    omega
  obtain ⟨Q, hQ⟩ := hs_dvd
  obtain ⟨R, T, hR, hT, hR_congr, _⟩ := z3_odd_pow_congr s v ((p - 1) / 2)
  rw [← hp_odd, hpow] at hR hT
  dsimp only at hR hT
  have hR_eq : R = 2 ^ (p - 1) * Q := by
    have hmul : s * R = s * (2 ^ (p - 1) * Q) := by
      rw [← hR, hQ]; ring
    exact mul_left_cancel₀ hs0 hmul
  have hp_cast : (2 * (((p - 1) / 2 : ℕ) : ℤ) + 1) = (p : ℤ) := by omega
  rw [hR_eq, hp_cast] at hR_congr
  have hQ_odd_and_even : Odd Q ∧ (Even a → (2 ^ p : ℤ) ∣ s ∧ b % 24 = 19 ∧ 4 ^ (p - 1) + 3 ≤ b) := by
    rcases h2adic with ⟨hEa, ht4, h2p_a, _⟩ | ⟨hOa, _⟩
    · obtain ⟨a0, ha0⟩ := hEa
      have hs2_dvd : (2 : ℤ) ∣ s := by
        have hv2 : v % 2 = 0 := by rw [hpar, ha0]; push_cast; omega
        dsimp only [s]; omega
      have hv2_dvd : (2 : ℤ) ∣ v := by
        have hv2 : v % 2 = 0 := by rw [hpar, ha0]; push_cast; omega
        exact ⟨v / 2, by omega⟩
      obtain ⟨s1, hs1⟩ := hs2_dvd
      obtain ⟨v1, hv1⟩ := hv2_dvd
      have hb_s1v1 : (b : ℤ) = s1 ^ 2 + 3 * v1 ^ 2 := by
        have h4 : 4 * (b : ℤ) = 4 * (s1 ^ 2 + 3 * v1 ^ 2) := by rw [h4b, hs1, hv1]; ring
        linarith only [h4]
      obtain ⟨R1, T1, hR1, hT1, hR1_congr, _⟩ := z3_odd_pow_congr s1 v1 ((p - 1) / 2)
      have hscale : (⟨s, v⟩ : Zsqrtd (-3)) ^ p = ⟨2 ^ p, 0⟩ * (⟨s1, v1⟩ : Zsqrtd (-3)) ^ p := by
        have h1 : (⟨s, v⟩ : Zsqrtd (-3)) = ⟨2, 0⟩ * ⟨s1, v1⟩ := by
          rw [z3_mul, hs1, hv1]; apply Zsqrtd.ext <;> dsimp only <;> ring
        rw [h1, mul_pow, z3_re_pow_of_im_zero]
      rw [hpow] at hscale
      have hre_s := congrArg Zsqrtd.re hscale
      have him_s := congrArg Zsqrtd.im hscale
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, zero_mul, add_zero, mul_zero] at hre_s him_s
      rw [← hp_odd] at hR1 hT1
      rw [hR1] at hre_s
      rw [hT1] at him_s
      have hR1_eq : R1 = Q := by
        have hpow_eq : (2 : ℤ) ^ p = 2 ^ (p - 1) * 2 := by
          conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
        have hmul : (2 : ℤ) ^ (p - 1) * s * R1 = (2 : ℤ) ^ (p - 1) * s * Q := by
          have h1 : (2 : ℤ) ^ (p - 1) * (a : ℤ) ^ p = (2 : ℤ) ^ (p - 1) * s * Q := by rw [hQ]; ring
          have h2 : (2 : ℤ) ^ p * (s1 * R1) = (2 : ℤ) ^ (p - 1) * s * R1 := by
            rw [hpow_eq, hs1]; ring
          linarith only [hre_s, h1, h2]
        exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (p - 1) (by decide : (2 : ℤ) ≠ 0)) hs0) hmul
      have ht_eq2 : (t : ℤ) = 2 * v1 * T1 := by
        have hpow_eq : (2 : ℤ) ^ p = 2 ^ (p - 1) * 2 := by
          conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
        have hmul : (2 : ℤ) ^ (p - 1) * (t : ℤ) = (2 : ℤ) ^ (p - 1) * (2 * v1 * T1) := by
          rw [him_s, hpow_eq]; ring
        exact mul_left_cancel₀ (pow_ne_zero (p - 1) (by decide : (2 : ℤ) ≠ 0)) hmul
      have hv1_odd : v1 % 2 = 1 := by
        by_contra hv1e
        have hv1_2 : v1 % 2 = 0 := by omega
        obtain ⟨k, hk⟩ : ∃ k : ℤ, v1 = 2 * k := ⟨v1 / 2, by omega⟩
        have h4t : (t : ℤ) = 4 * (k * T1) := by rw [ht_eq2, hk]; ring
        omega
      have hs1_even : (2 : ℤ) ∣ s1 := by
        obtain ⟨k, hk⟩ := hbO
        obtain ⟨j, hj⟩ : ∃ j : ℤ, v1 = 2 * j + 1 := ⟨v1 / 2, by omega⟩
        by_contra hns1
        obtain ⟨i, hi⟩ : ∃ i : ℤ, s1 = 2 * i + 1 := ⟨s1 / 2, by omega⟩
        have hmod : (b : ℤ) = 2 * (2 * i ^ 2 + 2 * i + 6 * j ^ 2 + 6 * j + 2) := by
          rw [hb_s1v1, hi, hj]; ring
        omega
      have hQ_odd : Odd Q := by
        rw [hR1_eq] at hR1_congr
        obtain ⟨k, hk⟩ := hR1_congr
        obtain ⟨j, hj⟩ := hs1_even
        have hodd_rhs : ((2 * (((p - 1) / 2 : ℕ) : ℤ) + 1) * (-3 * v1 ^ 2) ^ ((p - 1) / 2)) % 2 = 1 := by
          have hp_cast : (2 * (((p - 1) / 2 : ℕ) : ℤ) + 1) = (p : ℤ) := by omega
          rw [hp_cast]
          have h2p : ((p : ℤ) : ZMod 2) = 1 := by
            rw [show ((p : ℤ) : ZMod 2) = (p : ZMod 2) by simp, ← ZMod.natCast_mod p 2,
              show p % 2 = 1 by omega]; decide
          have h2v : ((-3 * v1 ^ 2 : ℤ) : ZMod 2) = 1 := by
            have hv1z : (v1 : ZMod 2) = 1 := by
              have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (v1 - 1) 2).mpr ⟨(v1 - 1) / 2, by omega⟩
              push_cast at hz; linear_combination hz
            push_cast; rw [hv1z]; decide
          have hprod : (((p : ℤ) * (-3 * v1 ^ 2) ^ ((p - 1) / 2) : ℤ) : ZMod 2) = 1 := by
            rw [Int.cast_mul, Int.cast_pow, h2p, h2v, one_pow, mul_one]
          obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
            (show (((p : ℤ) * (-3 * v1 ^ 2) ^ ((p - 1) / 2) - 1 : ℤ) : ZMod 2) = 0 by
              rw [Int.cast_sub, Int.cast_one, hprod, sub_self])
          omega
        have hQ2 : Q - (2 * (((p - 1) / 2 : ℕ) : ℤ) + 1) * (-3 * v1 ^ 2) ^ ((p - 1) / 2) =
            2 * (2 * j ^ 2 * k) := by rw [hk, hj]; ring
        exact ⟨Q / 2, by omega⟩
      have h2p_s : (2 ^ p : ℤ) ∣ s := by
        have h2p_sq : (2 ^ p : ℤ) ∣ s * Q := by
          rw [← hQ]
          exact_mod_cast h2p_a
        have h2p_nat : 2 ^ p ∣ s.natAbs * Q.natAbs := by
          rw [← Int.natAbs_mul]
          have h1 : (((2 ^ p : ℕ) : ℤ)) ∣ s * Q := by simpa using h2p_sq
          exact Int.natCast_dvd.mp h1
        have hcop_Q : Nat.Coprime (2 ^ p) Q.natAbs := by
          apply Nat.Coprime.pow_left
          apply Nat.coprime_of_dvd
          intro q hq hq2 hqQ
          have hq_eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)).mp hq2
          subst hq_eq
          obtain ⟨r, hr⟩ : (2 : ℤ) ∣ Q := Int.natCast_dvd.mpr hqQ
          obtain ⟨j, hj⟩ := hQ_odd
          omega
        have h2p_snat : 2 ^ p ∣ s.natAbs := hcop_Q.dvd_of_dvd_mul_right h2p_nat
        have h1 : (((2 ^ p : ℕ) : ℤ)) ∣ s := Int.natCast_dvd.mpr h2p_snat
        simpa using h1
      have h2pm1_s1 : (2 ^ (p - 1) : ℤ) ∣ s1 := by
        obtain ⟨k, hk⟩ := h2p_s
        have hpow_eq : (2 : ℤ) ^ p = 2 * 2 ^ (p - 1) := by
          conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ, mul_comm]
        exact ⟨k, by rw [hs1, hpow_eq] at hk; linarith only [hk]⟩
      have hb24 : b % 24 = 19 := by
        have h4s1 : (4 : ℤ) ∣ s1 := dvd_trans
          (by rw [show (4 : ℤ) = 2 ^ 2 by decide]; exact pow_dvd_pow 2 (by omega)) h2pm1_s1
        obtain ⟨k, hk⟩ := h4s1
        obtain ⟨j, hj⟩ : ∃ j : ℤ, v1 = 2 * j + 1 := ⟨v1 / 2, by omega⟩
        have hev : (2 : ℤ) ∣ j * (j + 1) := by
          by_cases hj2 : j % 2 = 0
          · refine ⟨(j / 2) * (j + 1), ?_⟩
            have hj' : j = 2 * (j / 2) := by omega
            linear_combination (j + 1) * hj'
          · refine ⟨j * ((j + 1) / 2), ?_⟩
            have hj' : j + 1 = 2 * ((j + 1) / 2) := by omega
            linear_combination j * hj'
        obtain ⟨m, hm⟩ := hev
        have hb8 : (b : ℤ) - 3 = 8 * (2 * k ^ 2 + 3 * m) := by
          rw [hb_s1v1, hk, hj]; linear_combination 12 * hm
        omega
      have hb_low : 4 ^ (p - 1) + 3 ≤ b := by
        have hs1_ne : s1 ≠ 0 := fun h => hs0 (by rw [hs1, h]; ring)
        have h2pm1_nat : 2 ^ (p - 1) ∣ s1.natAbs := by
          have h1 : (((2 ^ (p - 1) : ℕ) : ℤ)) ∣ s1 := by simpa using h2pm1_s1
          exact Int.natCast_dvd.mp h1
        have hs1_ge : 2 ^ (p - 1) ≤ s1.natAbs :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr hs1_ne) h2pm1_nat
        have hv1_ge : 1 ≤ v1.natAbs := by
          have hv1_ne : v1 ≠ 0 := by omega
          exact Int.natAbs_pos.mpr hv1_ne
        have hsq1 : (4 ^ (p - 1) : ℤ) ≤ s1 ^ 2 := by
          have h1 : (2 ^ (p - 1)) ^ 2 ≤ s1.natAbs ^ 2 := Nat.pow_le_pow_left hs1_ge 2
          have h2 : (4 ^ (p - 1) : ℕ) ≤ s1.natAbs ^ 2 := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm 2, pow_mul]; exact h1
          have h3 : (4 ^ (p - 1) : ℤ) ≤ (s1.natAbs : ℤ) ^ 2 := by exact_mod_cast h2
          rwa [Int.natAbs_sq] at h3
        have hsq2 : (1 : ℤ) ≤ v1 ^ 2 := by
          have h1 : (1 : ℤ) ≤ (v1.natAbs : ℤ) ^ 2 := by
            have : 1 ≤ v1.natAbs ^ 2 := by nlinarith only [hv1_ge]
            exact_mod_cast this
          rwa [Int.natAbs_sq] at h1
        have hbz : (4 ^ (p - 1) + 3 : ℤ) ≤ (b : ℤ) := by linarith only [hb_s1v1, hsq1, hsq2]
        exact_mod_cast hbz
      exact ⟨hQ_odd, fun _ => ⟨h2p_s, hb24, hb_low⟩⟩
    · have hQ_odd : Odd Q := by
        obtain ⟨k, hk⟩ := hOa
        have ha_odd : (a : ℤ) ^ p % 2 = 1 := by
          have h2a : (a : ZMod 2) = 1 := by
            rw [← ZMod.natCast_mod a 2, show a % 2 = 1 by omega]; decide
          have hp2 : (a : ZMod 2) ^ p = 1 := by rw [h2a, one_pow]
          obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
            (show (((a : ℤ) ^ p - 1 : ℤ) : ZMod 2) = 0 by push_cast; rw [hp2, sub_self])
          omega
        by_cases hQ2 : Q % 2 = 1
        · exact ⟨Q / 2, by omega⟩
        · exfalso
          have h2Q : Q = 2 * (Q / 2) := by omega
          have h2a : (a : ℤ) ^ p = 2 * (s * (Q / 2)) := by linear_combination hQ + s * h2Q
          omega
      exact ⟨hQ_odd, fun hEa => absurd hOa (Nat.not_odd_iff_even.mpr hEa)⟩
  have hq_common : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ s → (q : ℤ) ∣ Q → q = p := by
    intro q hq hqs hqQ
    have hq_ne2 : q ≠ 2 := by
      intro h2; subst h2; obtain ⟨k, hk⟩ := hqQ; obtain ⟨j, hj⟩ := hQ_odd_and_even.1; omega
    have hq_ne3 : q ≠ 3 := by
      intro h3; subst h3; exact h3s hqs
    have hqa : q ∣ a := by
      have h1 : (q : ℤ) ∣ (a : ℤ) ^ p := hQ ▸ dvd_mul_of_dvd_right hqQ s
      exact hq.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by simpa using h1))
    have hnqv : ¬ (q : ℤ) ∣ v := by
      intro hqv
      have hq4b : (q : ℤ) ∣ 4 * (b : ℤ) :=
        h4b ▸ dvd_add (dvd_pow hqs (by omega)) (dvd_mul_of_dvd_right (dvd_pow hqv (by omega)) 3)
      have hq4b_nat : q ∣ 4 * b := Int.natCast_dvd_natCast.mp (by simpa using hq4b)
      have hcop4 : q.Coprime 4 := by
        apply Nat.coprime_of_dvd
        intro r hr hrq hr4
        have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 2)).mp
          (hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 from by simpa using hr4))
        subst hr2
        have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hq).mp hrq
        exact hq_ne2 this.symm
      have hqb : q ∣ b := hcop4.dvd_of_dvd_mul_left hq4b_nat
      have hg := Nat.dvd_gcd hqa hqb
      rw [hcop.gcd_eq_one] at hg
      have := hq.two_le; have := Nat.le_of_dvd (by omega) hg; omega
    have hq_rhs : (q : ℤ) ∣ (p : ℤ) * (-3 * v ^ 2) ^ ((p - 1) / 2) := by
      have hq_s2 : (q : ℤ) ∣ s ^ 2 := dvd_pow hqs (by omega)
      have hq_sub : (q : ℤ) ∣ 2 ^ (p - 1) * Q - (p : ℤ) * (-3 * v ^ 2) ^ ((p - 1) / 2) :=
        dvd_trans hq_s2 hR_congr
      have hq_lhs : (q : ℤ) ∣ 2 ^ (p - 1) * Q := dvd_mul_of_dvd_right hqQ _
      have h1 : (p : ℤ) * (-3 * v ^ 2) ^ ((p - 1) / 2) =
          2 ^ (p - 1) * Q - (2 ^ (p - 1) * Q - (p : ℤ) * (-3 * v ^ 2) ^ ((p - 1) / 2)) := by ring
      rw [h1]
      exact dvd_sub hq_lhs hq_sub
    have hq_int : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
    rcases hq_int.dvd_or_dvd hq_rhs with hqp | hq3v
    · exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd_natCast.mp hqp)
    · exfalso
      have hq3v1 : (q : ℤ) ∣ -3 * v ^ 2 := hq_int.dvd_of_dvd_pow hq3v
      rcases hq_int.dvd_or_dvd hq3v1 with hq3 | hqv2
      · have hq3' : (q : ℤ) ∣ 3 := dvd_neg.mp hq3
        have hq3n : q ∣ 3 := Int.natCast_dvd_natCast.mp hq3'
        exact hq_ne3 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp hq3n)
      · exact hnqv (hq_int.dvd_of_dvd_pow hqv2)
  have hp_lift : p ∣ a → ((p : ℤ) ^ (p - 1)) ∣ s := by
    intro hpa
    have hps : (p : ℤ) ∣ s := by
      have hf := (z3_frobenius hp (by omega) s v).1
      rw [hpow] at hf
      dsimp only at hf
      have hpa_z : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr hpa
      push_cast at hf
      rw [hpa_z, zero_pow (by omega), mul_zero] at hf
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp hf.symm
    have hp_ne3 : p ≠ 3 := by omega
    have hnpv : ¬ (p : ℤ) ∣ v := by
      intro hpv
      have hp4b : (p : ℤ) ∣ 4 * (b : ℤ) :=
        h4b ▸ dvd_add (dvd_pow hps (by omega)) (dvd_mul_of_dvd_right (dvd_pow hpv (by omega)) 3)
      have hp4b_nat : p ∣ 4 * b := Int.natCast_dvd_natCast.mp (by simpa using hp4b)
      have hcop4 : p.Coprime 4 := by
        apply Nat.coprime_of_dvd
        intro r hr hrp hr4
        have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 2)).mp
          (hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 from by simpa using hr4))
        subst hr2
        have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp hrp
        omega
      have hpb : p ∣ b := hcop4.dvd_of_dvd_mul_left hp4b_nat
      have hg := Nat.dvd_gcd hpa hpb
      rw [hcop.gcd_eq_one] at hg
      have := hp.two_le; have := Nat.le_of_dvd (by omega) hg; omega
    have hp2_sub : (p : ℤ) ^ 2 ∣ 2 ^ (p - 1) * Q - (p : ℤ) * (-3 * v ^ 2) ^ ((p - 1) / 2) :=
      dvd_trans (pow_dvd_pow_of_dvd hps 2) hR_congr
    have hpQ : (p : ℤ) ∣ Q := by
      have hp_2Q : (p : ℤ) ∣ 2 ^ (p - 1) * Q := by
        have h1 : (p : ℤ) ∣ 2 ^ (p - 1) * Q - (p : ℤ) * (-3 * v ^ 2) ^ ((p - 1) / 2) :=
          dvd_trans (dvd_pow_self (p : ℤ) (by decide : (2 : ℕ) ≠ 0)) hp2_sub
        have h2 : (p : ℤ) ∣ (p : ℤ) * (-3 * v ^ 2) ^ ((p - 1) / 2) := dvd_mul_right _ _
        have h3 : 2 ^ (p - 1) * Q =
            (2 ^ (p - 1) * Q - (p : ℤ) * (-3 * v ^ 2) ^ ((p - 1) / 2)) +
              (p : ℤ) * (-3 * v ^ 2) ^ ((p - 1) / 2) := by ring
        rw [h3]; exact dvd_add h1 h2
      have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
      rcases hp_int.dvd_or_dvd hp_2Q with hp2 | hpQ'
      · exfalso
        have hp2' : (p : ℤ) ∣ 2 := hp_int.dvd_of_dvd_pow hp2
        have : p ∣ 2 := Int.natCast_dvd_natCast.mp hp2'
        have := Nat.le_of_dvd (by omega) this; omega
      · exact hpQ'
    obtain ⟨Q', hQ'⟩ := hpQ
    have hnpQ' : ¬ (p : ℤ) ∣ Q' := by
      intro hpQ'
      have hp2Q : (p : ℤ) ^ 2 ∣ 2 ^ (p - 1) * Q := by
        obtain ⟨k, hk⟩ := hpQ'
        exact ⟨2 ^ (p - 1) * k, by rw [hQ', hk]; ring⟩
      have hp2_rhs : (p : ℤ) ^ 2 ∣ (p : ℤ) * (-3 * v ^ 2) ^ ((p - 1) / 2) := by
        have h1 : (p : ℤ) * (-3 * v ^ 2) ^ ((p - 1) / 2) =
            2 ^ (p - 1) * Q - (2 ^ (p - 1) * Q - (p : ℤ) * (-3 * v ^ 2) ^ ((p - 1) / 2)) := by ring
        rw [h1]; exact dvd_sub hp2Q hp2_sub
      obtain ⟨k, hk⟩ := hp2_rhs
      have hp_rhs : (p : ℤ) ∣ (-3 * v ^ 2) ^ ((p - 1) / 2) :=
        ⟨k, mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) (by linear_combination hk)⟩
      have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
      have hp3v : (p : ℤ) ∣ -3 * v ^ 2 := hp_int.dvd_of_dvd_pow hp_rhs
      rcases hp_int.dvd_or_dvd hp3v with hp3 | hpv2
      · have hp3n : p ∣ 3 := Int.natCast_dvd_natCast.mp (dvd_neg.mp hp3)
        have := Nat.le_of_dvd (by omega) hp3n; omega
      · exact hnpv (hp_int.dvd_of_dvd_pow hpv2)
    have hpp_mul : (p : ℤ) ^ (p - 1) ∣ s * Q' := by
      have hpp : (p : ℤ) ^ p ∣ s * Q := hQ ▸ pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hpa) p
      obtain ⟨k, hk⟩ := hpp
      rw [hQ', show (p : ℤ) ^ p = (p : ℤ) * (p : ℤ) ^ (p - 1) by
        rw [← pow_succ', show p - 1 + 1 = p by omega]] at hk
      exact ⟨k, mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) (by linear_combination hk)⟩
    have hcop_pQ' : Nat.Coprime (p ^ (p - 1)) Q'.natAbs := by
      apply Nat.Coprime.pow_left
      exact hp.coprime_iff_not_dvd.mpr (fun h => hnpQ' (Int.natCast_dvd.mpr h))
    have hnat : p ^ (p - 1) ∣ s.natAbs * Q'.natAbs := by
      rw [← Int.natAbs_mul]
      exact Int.natCast_dvd.mp (show ((p ^ (p - 1) : ℕ) : ℤ) ∣ s * Q' by simpa using hpp_mul)
    have hsnat : p ^ (p - 1) ∣ s.natAbs := hcop_pQ'.dvd_of_dvd_mul_right hnat
    simpa using (Int.natCast_dvd.mpr hsnat : ((p ^ (p - 1) : ℕ) : ℤ) ∣ s)
  exact ⟨Q, hQ, hQ_odd_and_even.1, hq_common, hQ_odd_and_even.2, hp_lift⟩

private theorem prime_dvd_Q_mod_6p {p a b t q : ℕ} {s v Q : ℤ}
    (hp : p.Prime) (hp7 : 7 ≤ p) (hcop : a.Coprime b)
    (h4b : 4 * (b : ℤ) = s ^ 2 + 3 * v ^ 2)
    (hQ : (a : ℤ) ^ p = s * Q) (hQ_odd : Odd Q)
    (h3s : ¬ (3 : ℤ) ∣ s)
    (hq_common : ∀ l : ℕ, l.Prime → (l : ℤ) ∣ s → (l : ℤ) ∣ Q → l = p)
    (hpow : (⟨s, v⟩ : Zsqrtd (-3)) ^ p = ⟨2 ^ (p - 1) * (a : ℤ) ^ p, 2 ^ (p - 1) * (t : ℤ)⟩)
    (hq : q.Prime) (hqQ : (q : ℤ) ∣ Q) (hq_nep : q ≠ p) :
    q % (6 * p) = 1 ∨ q % (6 * p) = 6 * p - 1 := by
  have hnorm : (a : ℤ) ^ (2 * p) + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ p :=
    norm_eq_of_z3_pow (by omega) h4b hpow
  have hq_ne2 : q ≠ 2 := by
    intro h2; subst h2; obtain ⟨k, hk⟩ := hqQ; obtain ⟨j, hj⟩ := hQ_odd; omega
  have hqa : q ∣ a := by
    have h1 : (q : ℤ) ∣ (a : ℤ) ^ p := hQ ▸ dvd_mul_of_dvd_right hqQ s
    exact hq.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by simpa using h1))
  have hq_ne3 : q ≠ 3 := by
    intro h3; subst h3
    have h3a : (3 : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr hqa
    have h3_s : (3 : ℤ) ∣ s := by
      have hf := (z3_frobenius (by decide : Nat.Prime 3) (by decide) s v).1
      have h3Q : (3 : ℤ) ∣ Q := hqQ
      have h4b3 : (s ^ 2 + 3 * v ^ 2 : ℤ) = 4 * (b : ℤ) := h4b.symm
      have h3t2 : (3 : ℤ) ∣ 4 * (b : ℤ) ^ p := by
        have h1 : (3 : ℤ) ∣ (a : ℤ) ^ (2 * p) := dvd_pow h3a (by omega)
        have h2 : (3 : ℤ) ∣ 3 * (t : ℤ) ^ 2 := dvd_mul_right _ _
        rw [← hnorm]; exact dvd_add h1 h2
      have h3b_nat : 3 ∣ 4 * b ^ p := Int.natCast_dvd_natCast.mp (by simpa using h3t2)
      have h3b : 3 ∣ b := (by decide : Nat.Prime 3).dvd_of_dvd_pow
        (((by decide : Nat.Coprime 3 4)).dvd_of_dvd_mul_left h3b_nat)
      have hg := Nat.dvd_gcd hqa h3b
      rw [hcop.gcd_eq_one] at hg
      exact absurd hg (by decide)
    exact h3s h3_s
  have hnqb : ¬ q ∣ b := by
    intro hqb
    have hg := Nat.dvd_gcd hqa hqb
    rw [hcop.gcd_eq_one] at hg
    have := hq.two_le; have := Nat.le_of_dvd (by omega) hg; omega
  have hnqs : ¬ (q : ℤ) ∣ s := fun hqs => hq_nep (hq_common q hq hqs hqQ)
  have hnqv : ¬ (q : ℤ) ∣ v := by
    intro hqv
    have hq_im : ((((⟨s, v⟩ : Zsqrtd (-3)) ^ p).im : ℤ) : ZMod q) = 0 := by
      obtain ⟨_, T, _, hT, _, _⟩ := z3_odd_pow_congr s v ((p - 1) / 2)
      have hp_odd : p = 2 * ((p - 1) / 2) + 1 := by
        have := hp.eq_two_or_odd.resolve_left (by omega); omega
      rw [← hp_odd] at hT
      rw [hT]
      push_cast
      rw [(ZMod.intCast_zmod_eq_zero_iff_dvd v q).mpr hqv, zero_mul]
    rw [hpow] at hq_im
    dsimp only at hq_im
    have hqt : (q : ℤ) ∣ (t : ℤ) := by
      have : Fact q.Prime := ⟨hq⟩
      have h2ne : (2 : ZMod q) ≠ 0 := by
        intro h
        have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
        have := Nat.le_of_dvd (by omega) hd; have := hq.two_le; omega
      push_cast at hq_im
      have ht0 : (t : ZMod q) = 0 := (mul_eq_zero.mp hq_im).resolve_left (pow_ne_zero (p - 1) h2ne)
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (t : ℤ) q).mp (by simpa using ht0)
    have hq4bp : (q : ℤ) ∣ 4 * (b : ℤ) ^ p := by
      rw [← hnorm]
      exact dvd_add (dvd_pow (Int.natCast_dvd_natCast.mpr hqa) (by omega))
        (dvd_mul_of_dvd_right (dvd_pow hqt (by omega)) 3)
    have hq4bp_nat : q ∣ 4 * b ^ p := Int.natCast_dvd_natCast.mp (by simpa using hq4bp)
    have hcop4 : q.Coprime 4 := by
      apply Nat.coprime_of_dvd
      intro r hr hrq hr4
      have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 2)).mp
        (hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 from by simpa using hr4))
      subst hr2
      exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hq).mp hrq).symm
    exact hnqb (hq.dvd_of_dvd_pow (hcop4.dvd_of_dvd_mul_left hq4bp_nat))
  have hq_ge5 : 5 ≤ q := by
    have h2 := hq.two_le
    have : q ≠ 4 := fun h => by subst h; exact absurd hq (by decide)
    omega
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h; have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have := Nat.le_of_dvd (by omega) hd; omega
  have h3ne : (3 : ZMod q) ≠ 0 := by
    intro h; have hd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h)
    have := Nat.le_of_dvd (by omega) hd; omega
  have h4ne : (4 : ZMod q) ≠ 0 := by
    rw [show (4 : ZMod q) = 2 * 2 by ring]; exact mul_ne_zero h2ne h2ne
  have hbne : (b : ZMod q) ≠ 0 := fun h => hnqb ((ZMod.natCast_eq_zero_iff b q).mp h)
  have hsne : (s : ZMod q) ≠ 0 := fun h => hnqs ((ZMod.intCast_zmod_eq_zero_iff_dvd s q).mp h)
  have hvne : (v : ZMod q) ≠ 0 := fun h => hnqv ((ZMod.intCast_zmod_eq_zero_iff_dvd v q).mp h)
  have ha0 : ((a : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a : ℤ) q).mpr (Int.natCast_dvd_natCast.mpr hqa)
  have h3t2 : (3 : ZMod q) * (t : ZMod q) ^ 2 = 4 * (b : ZMod q) ^ p := by
    have h := congrArg (Int.cast (R := ZMod q)) hnorm
    push_cast at h
    have ha0' : (a : ZMod q) = 0 := by simpa using ha0
    rw [ha0', zero_pow (by omega), zero_add] at h
    exact h
  have h3t2_ne : (3 : ZMod q) * (t : ZMod q) ^ 2 ≠ 0 := by
    rw [h3t2]; exact mul_ne_zero h4ne (pow_ne_zero p hbne)
  let z : Zsqrtd (-3) := ⟨s, v⟩
  let w : Zsqrtd (-3) := z * z
  let wbar : Zsqrtd (-3) := ⟨s ^ 2 - 3 * v ^ 2, -(2 * s * v)⟩
  have hw_eq : w = ⟨s ^ 2 - 3 * v ^ 2, 2 * s * v⟩ := by
    dsimp only [w, z]; rw [z3_mul]; apply Zsqrtd.ext <;> dsimp only <;> ring
  have hw_mul_bar : w * wbar = ⟨(4 * (b : ℤ)) ^ 2, 0⟩ := by
    rw [hw_eq, z3_mul]; apply Zsqrtd.ext <;> dsimp only
    · rw [h4b]; ring
    · ring
  have hzp_mod : ((z ^ p).re : ZMod q) = ((⟨0, 2 ^ (p - 1) * (t : ℤ)⟩ : Zsqrtd (-3)).re : ZMod q) ∧
      ((z ^ p).im : ZMod q) = ((⟨0, 2 ^ (p - 1) * (t : ℤ)⟩ : Zsqrtd (-3)).im : ZMod q) := by
    dsimp only [z]
    rw [hpow]; dsimp only; push_cast
    have ha0' : (a : ZMod q) = 0 := by simpa using ha0
    rw [ha0', zero_pow (by omega), mul_zero]
    exact ⟨rfl, rfl⟩
  let lam : ℤ := -3 * (2 ^ (p - 1) * (t : ℤ)) ^ 2
  have hlam_ne : (lam : ZMod q) ≠ 0 := by
    dsimp only [lam]; push_cast
    have : -(3 : ZMod q) * ((2 : ZMod q) ^ (p - 1) * (t : ZMod q)) ^ 2 =
        -(((2 : ZMod q) ^ (p - 1)) ^ 2 * ((3 : ZMod q) * (t : ZMod q) ^ 2)) := by ring
    rw [this]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 (pow_ne_zero (p - 1) h2ne)) h3t2_ne)
  have hwp_mod : (((w ^ p).re : ℤ) : ZMod q) = ((⟨lam, 0⟩ : Zsqrtd (-3)).re : ZMod q) ∧
      (((w ^ p).im : ℤ) : ZMod q) = ((⟨lam, 0⟩ : Zsqrtd (-3)).im : ZMod q) := by
    have hwp : w ^ p = z ^ p * z ^ p := by dsimp only [w]; rw [← mul_pow]
    rw [hwp]
    have hm := z3_mul_mod_congr hzp_mod.1 hzp_mod.2 hzp_mod.1 hzp_mod.2
    constructor
    · refine hm.1.trans ?_
      rw [z3_mul]; dsimp only [lam]; push_cast; ring
    · refine hm.2.trans ?_
      rw [z3_mul]; dsimp only; push_cast; ring
  have hp_dvd_of_im_zero : ∀ m : ℕ, (((w ^ m).im : ℤ) : ZMod q) = 0 → p ∣ m := by
    intro m hm0
    by_contra hndvd
    obtain ⟨e, k, hmek⟩ := exists_mul_mod_eq_one hp hndvd
    have hwm_real : ((w ^ m).re : ZMod q) = ((⟨(w ^ m).re, 0⟩ : Zsqrtd (-3)).re : ZMod q) ∧
        ((w ^ m).im : ZMod q) = ((⟨(w ^ m).re, 0⟩ : Zsqrtd (-3)).im : ZMod q) := ⟨rfl, by simpa using hm0⟩
    have hme_im0 : (((w ^ (m * e)).im : ℤ) : ZMod q) = 0 := by
      have hp1 := z3_pow_mod_congr hwm_real.1 hwm_real.2 e
      rw [← pow_mul, z3_re_pow_of_im_zero] at hp1
      simpa using hp1.2
    have hme_split : w ^ (m * e) = (w ^ p) ^ k * w := by
      rw [hmek, pow_add, pow_mul, pow_one]
    have hpowp := z3_pow_mod_congr hwp_mod.1 hwp_mod.2 k
    rw [z3_re_pow_of_im_zero] at hpowp
    have hmul := z3_mul_mod_congr hpowp.1 hpowp.2
      (rfl : (w.re : ZMod q) = _) (rfl : (w.im : ZMod q) = _)
    rw [← hme_split, hme_im0] at hmul
    have him_eq : (((⟨lam ^ k, 0⟩ : Zsqrtd (-3)) * w).im : ℤ) = lam ^ k * (2 * s * v) := by
      rw [hw_eq, z3_mul]; dsimp only; ring
    rw [him_eq] at hmul
    push_cast at hmul
    exact mul_ne_zero (pow_ne_zero k hlam_ne) (mul_ne_zero (mul_ne_zero h2ne hsne) hvne) hmul.2.symm
  have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq_ne2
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
  have hcop6p : Nat.Coprime 6 p := by
    apply Nat.coprime_of_dvd
    intro r hr hr6 hrp
    have hr_eq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
    subst hr_eq
    have := Nat.le_of_dvd (by omega) hr6; omega
  rcases heps_pm with heps1 | hepsm1
  · have hq3 : q % 3 = 1 := by
      by_contra hne
      have hq32 : q % 3 = 2 := by omega
      have hzp : (⟨-1, 1⟩ : Zsqrtd (-3)) ^ q = ⟨8 ^ (q / 3), 0⟩ * (⟨-1, 1⟩ * ⟨-1, 1⟩) := by
        rw [← z3_re_pow_of_im_zero, ← hzeta3, ← pow_mul, ← sq, ← pow_add,
          show 3 * (q / 3) + 2 = q by omega]
      rw [z3_mul, z3_mul] at hzp
      have hre := congrArg (fun x : Zsqrtd (-3) => (x.re : ZMod q)) hzp
      have him := congrArg (fun x : Zsqrtd (-3) => (x.im : ZMod q)) hzp
      dsimp only at hre him
      rw [hzeta_frob.1] at hre
      rw [hzeta_frob.2, heps1] at him
      have h2eq : (2 : ZMod q) = 0 := by push_cast at hre him; linear_combination him - hre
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
    have hqp : p ∣ q - 1 := hp_dvd_of_im_zero (q - 1) hw_im0
    have h6p : 6 * p ∣ q - 1 := hcop6p.mul_dvd_of_dvd_of_dvd ⟨(q - 1) / 6, by omega⟩ hqp
    obtain ⟨k, hk⟩ := h6p
    left
    have hq_eq : q = 6 * p * k + 1 := by omega
    rw [hq_eq, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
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
      have h2eq : (2 : ZMod q) = 0 := by push_cast at hre him; linear_combination -hre - him
      exact h2ne h2eq
    have hw_im0 : (((w ^ (q + 1)).im : ℤ) : ZMod q) = 0 := by
      have hm := z3_mul_mod_congr (x₁ := w ^ q) (y₁ := wbar) (x₂ := w) (y₂ := w)
        hw_frob.1 (by rw [hw_frob.2, hepsm1]; dsimp only [wbar]; push_cast; ring) rfl rfl
      rw [← pow_succ, mul_comm wbar w, hw_mul_bar] at hm
      simpa using hm.2
    have hqp : p ∣ q + 1 := hp_dvd_of_im_zero (q + 1) hw_im0
    have h6p : 6 * p ∣ q + 1 := hcop6p.mul_dvd_of_dvd_of_dvd ⟨(q + 1) / 6, by omega⟩ hqp
    obtain ⟨k, hk⟩ := h6p
    right
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      rw [this, mul_zero] at hk; omega
    have hq_eq : q = 6 * p * (k - 1) + (6 * p - 1) := by
      have : 6 * p * k = 6 * p * (k - 1) + 6 * p := by
        rw [← mul_add_one, show k - 1 + 1 = k by omega]
      omega
    rw [hq_eq, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)

private theorem pow7_inj_int {a b : ℤ} (h : a ^ 7 = b ^ 7) : a = b := by
  have habs : a.natAbs = b.natAbs := (Nat.pow_left_inj (by decide : 7 ≠ 0)).mp (by
    have h1 := congrArg Int.natAbs h
    simpa only [Int.natAbs_pow] using h1)
  rcases Int.natAbs_eq a with ha | ha <;> rcases Int.natAbs_eq b with hb | hb
  · rw [ha, hb, habs]
  · rw [ha, hb, habs] at h
    have h0 : (b.natAbs : ℤ) ^ 7 = 0 := by
      have : (-(b.natAbs : ℤ)) ^ 7 = -((b.natAbs : ℤ) ^ 7) := by ring
      linarith only [h, this]
    have hb0 : (b.natAbs : ℤ) = 0 := eq_zero_of_pow_eq_zero h0
    rw [ha, hb, habs, hb0]; ring
  · rw [ha, hb, habs] at h
    have h0 : (b.natAbs : ℤ) ^ 7 = 0 := by
      have : (-(b.natAbs : ℤ)) ^ 7 = -((b.natAbs : ℤ) ^ 7) := by ring
      linarith only [h, this]
    have hb0 : (b.natAbs : ℤ) = 0 := eq_zero_of_pow_eq_zero h0
    rw [ha, hb, habs, hb0]; ring
  · rw [ha, hb, habs]

private theorem int_coprime_mul_eq_pow7 {A B C : ℤ} (hcop : IsCoprime A B)
    (hmul : A * B = C ^ 7) : ∃ x y : ℤ, A = x ^ 7 ∧ B = y ^ 7 := by
  have hcop_nat : A.natAbs.Coprime B.natAbs := Int.isCoprime_iff_gcd_eq_one.mp hcop
  have hmul_nat : A.natAbs * B.natAbs = C.natAbs ^ 7 := by
    rw [← Int.natAbs_mul, hmul, Int.natAbs_pow]
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop_nat.gcd_eq_one) hmul_nat
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop_nat.symm.gcd_eq_one)
    ((Nat.mul_comm _ _).trans hmul_nat)
  rcases Int.natAbs_eq A with hA | hA <;> rcases Int.natAbs_eq B with hB | hB
  · exact ⟨(u : ℤ), (v : ℤ), by rw [hA, hu]; push_cast; rfl, by rw [hB, hv]; push_cast; rfl⟩
  · exact ⟨(u : ℤ), -(v : ℤ), by rw [hA, hu]; push_cast; rfl, by rw [hB, hv]; push_cast; ring⟩
  · exact ⟨-(u : ℤ), (v : ℤ), by rw [hA, hu]; push_cast; ring, by rw [hB, hv]; push_cast; rfl⟩
  · exact ⟨-(u : ℤ), -(v : ℤ), by rw [hA, hu]; push_cast; ring, by rw [hB, hv]; push_cast; ring⟩

private theorem isCoprime_int_of_no_common_prime {x y : ℤ}
    (h : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ x → (q : ℤ) ∣ y → False) : IsCoprime x y := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  apply Nat.coprime_of_dvd
  intro q hq hqx hqy
  exact h q hq (Int.natCast_dvd.mpr hqx) (Int.natCast_dvd.mpr hqy)

private theorem p7_identities {a b t : ℕ} {u v s Q : ℤ}
    (hs : s = 2 * u - v) (hQ : Q = (b : ℤ) ^ 3 - 18 * (b : ℤ) ^ 2 * v ^ 2 +
      45 * (b : ℤ) * v ^ 4 - 27 * v ^ 6)
    (hb_eq : u ^ 2 - u * v + v ^ 2 = (b : ℤ))
    (hpow : (⟨2 * u - v, v⟩ : Zsqrtd (-3)) ^ 7 = ⟨2 ^ 6 * (a : ℤ) ^ 7, 2 ^ 6 * (t : ℤ)⟩) :
    4 * (b : ℤ) = s ^ 2 + 3 * v ^ 2 ∧
    Q = s ^ 6 - 7 * (b : ℤ) * s ^ 4 + 14 * (b : ℤ) ^ 2 * s ^ 2 - 7 * (b : ℤ) ^ 3 ∧
    (a : ℤ) ^ 7 = s * Q ∧
    (t : ℤ) = v * (7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * v ^ 2 +
      63 * (b : ℤ) * v ^ 4 - 27 * v ^ 6) ∧
    (a : ℤ) ^ 14 + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 7 := by
  have h4b : 4 * (b : ℤ) = s ^ 2 + 3 * v ^ 2 := by rw [hs, ← hb_eq]; ring
  have hQsb : Q = s ^ 6 - 7 * (b : ℤ) * s ^ 4 + 14 * (b : ℤ) ^ 2 * s ^ 2 - 7 * (b : ℤ) ^ 3 := by
    have h64 : 64 * Q = 64 * (s ^ 6 - 7 * (b : ℤ) * s ^ 4 + 14 * (b : ℤ) ^ 2 * s ^ 2 -
        7 * (b : ℤ) ^ 3) := by
      rw [hQ, hs, ← hb_eq]; ring
    linarith only [h64]
  have hz7 : (⟨s, v⟩ : Zsqrtd (-3)) ^ 7 =
      ⟨s * (s ^ 6 - 63 * s ^ 4 * v ^ 2 + 315 * s ^ 2 * v ^ 4 - 189 * v ^ 6),
       v * (7 * s ^ 6 - 105 * s ^ 4 * v ^ 2 + 189 * s ^ 2 * v ^ 4 - 27 * v ^ 6)⟩ := by
    have hp : (⟨s, v⟩ : Zsqrtd (-3)) ^ 7 =
        ((⟨s, v⟩ * ⟨s, v⟩) * (⟨s, v⟩ * ⟨s, v⟩)) * (⟨s, v⟩ * ⟨s, v⟩) * ⟨s, v⟩ := by ring
    simp only [hp, z3_mul]
    apply Zsqrtd.ext <;> dsimp only <;> ring
  rw [← hs] at hpow
  have hnorm : (a : ℤ) ^ 14 + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 7 :=
    norm_eq_of_z3_pow (by omega) h4b hpow
  rw [hz7] at hpow
  have hre := congrArg Zsqrtd.re hpow
  have him := congrArg Zsqrtd.im hpow
  dsimp only at hre him
  have ha7 : (a : ℤ) ^ 7 = s * Q := by
    have h64 : 64 * (a : ℤ) ^ 7 = 64 * (s * Q) := by
      rw [hs] at hre
      rw [hQ, hs, ← hb_eq]
      linear_combination -hre
    linarith only [h64]
  have ht7 : (t : ℤ) = v * (7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * v ^ 2 +
      63 * (b : ℤ) * v ^ 4 - 27 * v ^ 6) := by
    have h64 : 64 * (t : ℤ) = 64 * (v * (7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * v ^ 2 +
        63 * (b : ℤ) * v ^ 4 - 27 * v ^ 6)) := by
      rw [hs] at him
      rw [← hb_eq]
      linear_combination -him
    linarith only [h64]
  exact ⟨h4b, hQsb, ha7, ht7, hnorm⟩

private theorem Q6_mod9_and_even_mod8 {b : ℕ} {v Q : ℤ}
    (hb6 : b % 6 = 1)
    (hQbv : Q = (b : ℤ) ^ 3 - 18 * (b : ℤ) ^ 2 * v ^ 2 + 45 * (b : ℤ) * v ^ 4 - 27 * v ^ 6) :
    Q % 9 = 1 ∧ (b % 24 = 19 → (2 : ℤ) ∣ v → Q % 8 = 3) := by
  have hQ9 : Q % 9 = 1 := by
    have hb3 : (b : ℤ) % 3 = 1 := by omega
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (b : ℤ) = 3 * k + 1 := ⟨(b : ℤ) / 3, by omega⟩
    have hdiff : Q - 1 = 9 * (3 * k ^ 3 + 3 * k ^ 2 + k - 2 * (3 * k + 1) ^ 2 * v ^ 2 +
        5 * (3 * k + 1) * v ^ 4 - 3 * v ^ 6) := by
      rw [hQbv, hk]; ring
    omega
  have hQ8 : b % 24 = 19 → (2 : ℤ) ∣ v → Q % 8 = 3 := by
    intro hb24 ⟨v1, hv1⟩
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (b : ℤ) = 8 * k + 3 := ⟨(b : ℤ) / 8, by omega⟩
    have hdiff : Q - 3 = 8 * (64 * k ^ 3 + 72 * k ^ 2 + 27 * k + 3 -
        9 * (8 * k + 3) ^ 2 * v1 ^ 2 + 90 * (8 * k + 3) * v1 ^ 4 - 216 * v1 ^ 6) := by
      rw [hQbv, hv1, hk]; ring
    omega
  exact ⟨hQ9, hQ8⟩

private theorem zmod29_unit_check :
    ∀ a v : ZMod 29,
      let s := a ^ 7
      let b := 22 * (s ^ 2 + 3 * v ^ 2)
      b ≠ 0 →
      b ^ 3 - 18 * b ^ 2 * v ^ 2 + 45 * b * v ^ 4 - 27 * v ^ 6 = 1 →
      b = 1 ∧ a ≠ 0 ∧ (v = 1 ∨ v = 28) := by decide

private theorem zmod49_ram7_check :
    ∀ b v : ZMod 49,
      b ^ 3 + 1 = 0 → 4 * b = 3 * v ^ 2 →
      (b = 19 ∨ b = 31 ∨ b = 48) ∧ (v = 3 ∨ v = 5 ∨ v = 8 ∨ v = 41 ∨ v = 44 ∨ v = 46) := by decide

private theorem p7_unit_case (hH1 : H1)
    {a b t : ℕ} {u v s Q : ℤ}
    (ha : 0 < a) (hb7 : 7 ≤ b) (hb6 : b % 6 = 1) (ht : 0 < t)
    (hcop : a.Coprime b) (h3a : ¬ 3 ∣ a) (hn7a : ¬ 7 ∣ a)
    (hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1)
    (huv : IsCoprime u v) (hb_eq : u ^ 2 - u * v + v ^ 2 = (b : ℤ))
    (hv0 : v ≠ 0) (hpar : v % 2 = (a : ℤ) % 2)
    (hs_eq : s = 2 * u - v) (h4b : 4 * (b : ℤ) = s ^ 2 + 3 * v ^ 2)
    (hQbv : Q = (b : ℤ) ^ 3 - 18 * (b : ℤ) ^ 2 * v ^ 2 + 45 * (b : ℤ) * v ^ 4 - 27 * v ^ 6)
    (hQsb : Q = s ^ 6 - 7 * (b : ℤ) * s ^ 4 + 14 * (b : ℤ) ^ 2 * s ^ 2 - 7 * (b : ℤ) ^ 3)
    (ha7 : (a : ℤ) ^ 7 = s * Q)
    (htbv : (t : ℤ) = v * (7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * v ^ 2 +
      63 * (b : ℤ) * v ^ 4 - 27 * v ^ 6))
    (hnorm : (a : ℤ) ^ 14 + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 7)
    (heven_b24 : Even a → b % 24 = 19)
    (hQ1 : Q = 1) : False := by
  have hs_a7 : s = (a : ℤ) ^ 7 := by rw [hQ1, mul_one] at ha7; exact ha7.symm
  have ha_odd : Odd a := by
    by_contra hnot
    have hEa : Even a := Nat.not_odd_iff_even.mp hnot
    have hb24 : b % 24 = 19 := heven_b24 hEa
    have hv2 : (2 : ℤ) ∣ v := by
      obtain ⟨k, hk⟩ := hEa
      have : v % 2 = 0 := by rw [hpar, hk]; push_cast; omega
      exact ⟨v / 2, by omega⟩
    have hQ8 : Q % 8 = 3 := (Q6_mod9_and_even_mod8 hb6 hQbv).2 hb24 hv2
    omega
  have ha_ne1 : a ≠ 1 := by
    intro h1
    have hs1 : s = 1 := by rw [hs_a7, h1]; ring
    rw [hQ1, hs1] at hQsb
    have hfac : -7 * (b : ℤ) * ((b : ℤ) - 1) ^ 2 = 0 := by linear_combination -hQsb
    have hbz : (7 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb7
    nlinarith only [hfac, hbz]
  have ha5 : 5 ≤ a := by
    obtain ⟨k, hk⟩ := ha_odd
    have : a ≠ 3 := fun h3 => h3a (by rw [h3])
    omega
  have hv_odd : v % 2 = 1 := by
    obtain ⟨k, hk⟩ := ha_odd; rw [hpar, hk]; push_cast; omega
  have h4b_a : 4 * (b : ℤ) = (a : ℤ) ^ 14 + 3 * v ^ 2 := by
    rw [h4b, hs_a7]; ring
  have hb_big : 1525878907 ≤ b := by
    have haz : (5 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha5
    have ha14 : (5 : ℤ) ^ 14 ≤ (a : ℤ) ^ 14 := pow_le_pow_left₀ (by decide) haz 14
    have hv2 : (1 : ℤ) ≤ v ^ 2 := by
      have : 1 ≤ v.natAbs := Int.natAbs_pos.mpr hv0
      have h1 : (1 : ℤ) ≤ (v.natAbs : ℤ) ^ 2 := by
        have : 1 ≤ v.natAbs ^ 2 := by nlinarith only [this]
        exact_mod_cast this
      rwa [Int.natAbs_sq] at h1
    have hbz : 4 * (1525878907 : ℤ) ≤ 4 * (b : ℤ) := by
      rw [h4b_a]; linarith only [ha14, hv2]
    have : (1525878907 : ℤ) ≤ (b : ℤ) := by linarith only [hbz]
    exact_mod_cast this
  have hb12 : b % 12 = 1 := by
    have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by omega
    rcases hb4 with h1 | h3
    · omega
    · exfalso
      have hv8z : (v : ZMod 8) ^ 2 = 1 := by
        have hv8 : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 := by omega
        rcases hv8 with h | h | h | h
        · have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (v - 1) 8).mpr ⟨(v - 1) / 8, by omega⟩
          push_cast at hz
          have hvz : (v : ZMod 8) = 1 := by linear_combination hz
          rw [hvz]; decide
        · have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (v - 3) 8).mpr ⟨(v - 3) / 8, by omega⟩
          push_cast at hz
          have hvz : (v : ZMod 8) = 3 := by linear_combination hz
          rw [hvz]; decide
        · have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (v - 5) 8).mpr ⟨(v - 5) / 8, by omega⟩
          push_cast at hz
          have hvz : (v : ZMod 8) = 5 := by linear_combination hz
          rw [hvz]; decide
        · have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (v - 7) 8).mpr ⟨(v - 7) / 8, by omega⟩
          push_cast at hz
          have hvz : (v : ZMod 8) = 7 := by linear_combination hz
          rw [hvz]; decide
      have hq8 := congrArg (Int.cast (R := ZMod 8)) hQbv
      rw [hQ1] at hq8
      push_cast at hq8
      rw [show (v : ZMod 8) ^ 4 = ((v : ZMod 8) ^ 2) ^ 2 by ring,
        show (v : ZMod 8) ^ 6 = ((v : ZMod 8) ^ 2) ^ 3 by ring, hv8z] at hq8
      have hb8 : b % 8 = 3 ∨ b % 8 = 7 := by omega
      rcases hb8 with h3' | h7'
      · have hb8z : (b : ZMod 8) = 3 := by rw [← ZMod.natCast_mod b 8, h3']; decide
        rw [hb8z] at hq8
        exact absurd hq8 (by decide)
      · have hb8z : (b : ZMod 8) = 7 := by rw [← ZMod.natCast_mod b 8, h7']; decide
        rw [hb8z] at hq8
        exact absurd hq8 (by decide)
  have hmod29 : b % 29 = 1 ∧ ¬ 29 ∣ a ∧ (v % 29 = 1 ∨ v % 29 = 28) := by
    have hn29b : ¬ 29 ∣ b := fun hd => (by decide : 29 % 6 ≠ 1) (hb_primes 29 (by decide) hd)
    have hb29_ne : (b : ZMod 29) ≠ 0 := fun h => hn29b ((ZMod.natCast_eq_zero_iff b 29).mp h)
    have hb29_eq : (b : ZMod 29) = 22 * (((a : ZMod 29) ^ 7) ^ 2 + 3 * (v : ZMod 29) ^ 2) := by
      have h := congrArg (Int.cast (R := ZMod 29)) h4b_a
      push_cast at h
      have h88 : (22 : ZMod 29) * 4 = 1 := by decide
      calc (b : ZMod 29) = (22 * 4) * (b : ZMod 29) := by rw [h88, one_mul]
        _ = 22 * (4 * (b : ZMod 29)) := by ring
        _ = 22 * (((a : ZMod 29) ^ 7) ^ 2 + 3 * (v : ZMod 29) ^ 2) := by
          rw [h]; ring
    have hq29 : (b : ZMod 29) ^ 3 - 18 * (b : ZMod 29) ^ 2 * (v : ZMod 29) ^ 2 +
        45 * (b : ZMod 29) * (v : ZMod 29) ^ 4 - 27 * (v : ZMod 29) ^ 6 = 1 := by
      have h := congrArg (Int.cast (R := ZMod 29)) hQbv
      push_cast at h
      rw [hQ1] at h
      simpa using h.symm
    have hchk := zmod29_unit_check (a : ZMod 29) (v : ZMod 29)
      (by rw [← hb29_eq]; exact hb29_ne) (by rw [← hb29_eq]; exact hq29)
    rw [← hb29_eq] at hchk
    obtain ⟨hb1, ha_ne, hv_pm⟩ := hchk
    have hb_m : b % 29 = 1 := by
      have hd : (29 : ℤ) ∣ (b : ℤ) - 1 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
        push_cast; rw [hb1, sub_self]
      obtain ⟨k, hk⟩ := hd; omega
    have hn29a : ¬ 29 ∣ a := fun hd => ha_ne ((ZMod.natCast_eq_zero_iff a 29).mpr hd)
    have hv_m : v % 29 = 1 ∨ v % 29 = 28 := by
      rcases hv_pm with h1 | h28
      · left
        have hd : (29 : ℤ) ∣ v - 1 := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
          push_cast; rw [h1, sub_self]
        obtain ⟨k, hk⟩ := hd; omega
      · right
        have hd : (29 : ℤ) ∣ v - 28 := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
          push_cast; rw [h28, sub_self]
        obtain ⟨k, hk⟩ := hd; omega
    exact ⟨hb_m, hn29a, hv_m⟩
  exact hH1 a b t u v ha5 ha_odd h3a hn7a hmod29.2.1 hb_big hb12 hmod29.1 ht hcop hb_primes
    huv hb_eq h4b_a (hs_eq ▸ hs_a7) hv0 hv_odd hmod29.2.2 hnorm htbv (hQbv ▸ hQ1)

private theorem d_mod126_of_pow7 {Q' d' : ℤ} (hQ_d7' : Q' = d' ^ 7)
    (hQ_odd' : Odd Q') (hQ9' : Q' % 9 = 1) (hQ7' : Q' % 7 = 1) : d' % 126 = 1 := by
  have hd_odd : d' % 2 = 1 := by
    by_contra hne
    obtain ⟨d0, hd0⟩ : ∃ d0 : ℤ, d' = 2 * d0 := ⟨d' / 2, by omega⟩
    have h2Q : Q' = 2 * (64 * d0 ^ 7) := by rw [hQ_d7', hd0]; ring
    obtain ⟨j, hj⟩ := hQ_odd'; omega
  have hd9 : d' % 9 = 1 := by
    have h9 : (d' : ZMod 9) ^ 7 = 1 := by
      have h := congrArg (Int.cast (R := ZMod 9)) hQ_d7'
      push_cast at h
      have hq9z : (Q' : ZMod 9) = 1 := by
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (Q' - 1) 9).mpr ⟨(Q' - 1) / 9, by omega⟩
        push_cast at hz; linear_combination hz
      rw [hq9z] at h; exact h.symm
    have hchk : ∀ x : ZMod 9, x ^ 7 = 1 → x = 1 := by decide
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (d' - 1) 9).mp
      (by push_cast; rw [hchk (d' : ZMod 9) h9, sub_self])
    omega
  have hd7 : d' % 7 = 1 := by
    have h7 : (d' : ZMod 7) ^ 7 = 1 := by
      have h := congrArg (Int.cast (R := ZMod 7)) hQ_d7'
      push_cast at h
      have hq7z : (Q' : ZMod 7) = 1 := by
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (Q' - 1) 7).mpr ⟨(Q' - 1) / 7, by omega⟩
        push_cast at hz; linear_combination hz
      rw [hq7z] at h; exact h.symm
    have hchk : ∀ x : ZMod 7, x ^ 7 = 1 → x = 1 := by decide
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (d' - 1) 7).mp
      (by push_cast; rw [hchk (d' : ZMod 7) h7, sub_self])
    omega
  omega

private theorem p7_unram_branch (hH1 : H1) (hH2 : H2)
    {a b t : ℕ} {u v : ℤ}
    (ha : 0 < a) (hb7 : 7 ≤ b) (hb6 : b % 6 = 1) (hbO : Odd b) (ht : 0 < t)
    (hcop : a.Coprime b) (h3a : ¬ 3 ∣ a) (hn7a : ¬ 7 ∣ a)
    (hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1)
    (h2adic : (Even a ∧ t % 4 = 2 ∧ 2 ^ 7 ∣ a ^ 7 ∧ 32 ∣ a ^ 7) ∨ (Odd a ∧ Odd t))
    (huv : IsCoprime u v) (hb_eq : u ^ 2 - u * v + v ^ 2 = (b : ℤ))
    (h3s : ¬ (3 : ℤ) ∣ 2 * u - v) (hs0 : 2 * u - v ≠ 0) (hv0 : v ≠ 0) (hpar : v % 2 = (a : ℤ) % 2)
    (hs_dvd : (2 * u - v) ∣ (a : ℤ) ^ 7)
    (hpow : (⟨2 * u - v, v⟩ : Zsqrtd (-3)) ^ 7 = ⟨2 ^ 6 * (a : ℤ) ^ 7, 2 ^ 6 * (t : ℤ)⟩) :
    False := by
  set s : ℤ := 2 * u - v
  set Q : ℤ := (b : ℤ) ^ 3 - 18 * (b : ℤ) ^ 2 * v ^ 2 + 45 * (b : ℤ) * v ^ 4 - 27 * v ^ 6
  obtain ⟨h4b, hQsb, ha7, htbv, hnorm⟩ := p7_identities (s := s) (Q := Q) rfl rfl hb_eq hpow
  obtain ⟨Q', hQ', hQ'_odd, hq_common', heven_lock, _⟩ :=
    odd_cofactor_and_lifts (by decide : Nat.Prime 7) (by omega) hcop h3a hb6 hbO h2adic hb_eq
      h3s hs0 hpar hs_dvd hpow
  have hQ_eq : Q' = Q := mul_left_cancel₀ hs0 (by rw [← hQ', ha7])
  subst hQ_eq
  have hn7s : ¬ (7 : ℤ) ∣ s := fun h7s => hn7a ((by decide : Nat.Prime 7).dvd_of_dvd_pow
    (Int.natCast_dvd_natCast.mp (by simpa using (ha7 ▸ dvd_mul_of_dvd_left h7s Q))))
  have hcop_sQ : IsCoprime s Q := isCoprime_int_of_no_common_prime fun q hq hqs hqQ => by
    have hq7 := hq_common' q hq hqs hqQ; subst hq7; exact hn7s hqs
  obtain ⟨c, d, hs_c7, hQ_d7⟩ := int_coprime_mul_eq_pow7 hcop_sQ ha7.symm
  have ha_cd : (a : ℤ) = c * d := pow7_inj_int (by rw [mul_pow, ← hs_c7, ← hQ_d7, ha7])
  have hc0 : c ≠ 0 := fun h => hs0 (by rw [hs_c7, h]; ring)
  have hcop_cd : IsCoprime c d := isCoprime_int_of_no_common_prime fun q hq hqc hqd => by
    have hqs : (q : ℤ) ∣ s := hs_c7 ▸ dvd_pow hqc (by omega)
    have hqQ : (q : ℤ) ∣ Q := hQ_d7 ▸ dvd_pow hqd (by omega)
    have hq7 := hq_common' q hq hqs hqQ; subst hq7; exact hn7s hqs
  have hQ9 : Q % 9 = 1 := (Q6_mod9_and_even_mod8 hb6 rfl).1
  have hQ7 : Q % 7 = 1 := by
    have hs7 : (s : ZMod 7) ≠ 0 := fun h => hn7s ((ZMod.intCast_zmod_eq_zero_iff_dvd s 7).mp h)
    have hq7 : (Q : ZMod 7) = 1 := by
      have h := congrArg (Int.cast (R := ZMod 7)) hQsb
      push_cast at h
      have h70 : (7 : ZMod 7) = 0 := by decide
      have h140 : (14 : ZMod 7) = 0 := by decide
      rw [h70, h140] at h
      have h1 : (Q : ZMod 7) = (s : ZMod 7) ^ 6 := by linear_combination h
      have hchk : ∀ x : ZMod 7, x ≠ 0 → x ^ 6 = 1 := by decide
      rw [h1, hchk (s : ZMod 7) hs7]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (Q - 1) 7).mp
      (by push_cast; rw [hq7, sub_self])
    omega
  have hd126 : d % 126 = 1 := d_mod126_of_pow7 hQ_d7 hQ'_odd hQ9 hQ7
  by_cases hd1 : d = 1
  · exact p7_unit_case hH1 ha hb7 hb6 ht hcop h3a hn7a hb_primes huv hb_eq hv0 hpar rfl h4b rfl
      hQsb ha7 htbv hnorm (fun hEa => (heven_lock hEa).2.1) (by change Q = 1; rw [hQ_d7, hd1]; ring)
  · have hd_primes : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ d → q % 42 = 1 ∨ q % 42 = 41 := by
      intro q hq hqd
      have hqQ : (q : ℤ) ∣ Q := hQ_d7 ▸ dvd_pow hqd (by omega)
      have hq_ne7 : q ≠ 7 := by
        intro h7; subst h7; obtain ⟨k, hk⟩ := hqd; omega
      exact prime_dvd_Q_mod_6p (by decide : Nat.Prime 7) (by omega) hcop h4b ha7 hQ'_odd h3s
        hq_common' hpow hq hqQ hq_ne7
    have hd_abs : 127 ≤ d.natAbs := by
      by_contra hlt
      have hd_125 : d = -125 := by omega
      have h5d : (5 : ℤ) ∣ d := ⟨-25, by rw [hd_125]; ring⟩
      have hbad := hd_primes 5 (by decide) h5d
      omega
    have hn3c : ¬ (3 : ℤ) ∣ c := fun h3c => h3s (hs_c7 ▸ dvd_pow h3c (by omega))
    have hn7c : ¬ (7 : ℤ) ∣ c := fun h7c => hn7s (hs_c7 ▸ dvd_pow h7c (by omega))
    have heven : Even a → (128 : ℤ) ∣ s ∧ b % 24 = 19 ∧ d % 8 = 3 := by
      intro hEa
      obtain ⟨h128, hb24, _⟩ := heven_lock hEa
      rw [show (2 : ℤ) ^ 7 = 128 by decide] at h128
      have hv2 : (2 : ℤ) ∣ v := by
        obtain ⟨k, hk⟩ := hEa
        have : v % 2 = 0 := by rw [hpar, hk]; push_cast; omega
        exact ⟨v / 2, by omega⟩
      have hQ8 : Q % 8 = 3 := (Q6_mod9_and_even_mod8 hb6 rfl).2 hb24 hv2
      have hd8 : d % 8 = 3 := by
        have h8 : (d : ZMod 8) ^ 7 = 3 := by
          have h := congrArg (Int.cast (R := ZMod 8)) hQ_d7
          push_cast at h
          have hq8z : (Q : ZMod 8) = 3 := by
            have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (Q - 3) 8).mpr ⟨(Q - 3) / 8, by omega⟩
            push_cast at hz; linear_combination hz
          rw [hq8z] at h; exact h.symm
        have hchk : ∀ x : ZMod 8, x ^ 7 = 3 → x = 3 := by decide
        obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (d - 3) 8).mp
          (by push_cast; rw [hchk (d : ZMod 8) h8, sub_self])
        omega
      exact ⟨h128, hb24, hd8⟩
    exact hH2 a b t u v c d ha hb7 hb6 ht hcop h3a hn7a hb_primes huv hb_eq hcop_cd hc0 hd_abs
      ha_cd hs_c7 hn3c hn7c hd126 hd_primes heven hnorm htbv hQ_d7

private theorem p7_ram_mod49_and_126 {b : ℕ} {s v Q Q1 c d : ℤ}
    (hb6 : b % 6 = 1) (hn7b : ¬ 7 ∣ b) (hQ_odd : Odd Q)
    (h4b : 4 * (b : ℤ) = s ^ 2 + 3 * v ^ 2)
    (hQ_def : Q = (b : ℤ) ^ 3 - 18 * (b : ℤ) ^ 2 * v ^ 2 + 45 * (b : ℤ) * v ^ 4 - 27 * v ^ 6)
    (h7s : (7 : ℤ) ∣ s) (hs_117649 : s = 117649 * c ^ 7)
    (hQ_7d7 : Q = 7 * d ^ 7)
    (hQ1_mod49 : (Q1 : ZMod 49) = -((b : ZMod 49) ^ 3))
    (hQ1_d7 : Q1 = d ^ 7) :
    (b % 294 = 19 ∨ b % 294 = 31 ∨ b % 294 = 97) ∧
    (v % 49 = 3 ∨ v % 49 = 5 ∨ v % 49 = 8 ∨ v % 49 = 41 ∨ v % 49 = 44 ∨ v % 49 = 46) ∧
    d % 126 = 85 := by
  have h4b_mod49 : (4 : ZMod 49) * (b : ZMod 49) = 3 * (v : ZMod 49) ^ 2 := by
    have h := congrArg (Int.cast (R := ZMod 49)) h4b
    push_cast at h
    have hs49 : (s : ZMod 49) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd s 49).mpr (by push_cast; exact ⟨2401 * c ^ 7, by rw [hs_117649]; ring⟩)
    rw [hs49] at h; linear_combination h
  have hd7 : d % 7 = 1 := by
    have hb7_ne : (b : ZMod 7) ≠ 0 := fun h => hn7b ((ZMod.natCast_eq_zero_iff b 7).mp h)
    have hv7_ne : (v : ZMod 7) ≠ 0 := by
      intro hv0'
      have h4b7 : (4 : ZMod 7) * (b : ZMod 7) = 3 * (v : ZMod 7) ^ 2 := by
        have h := congrArg (Int.cast (R := ZMod 7)) h4b
        push_cast at h
        have hs7 : (s : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd s 7).mpr h7s
        rw [hs7] at h; linear_combination h
      rw [hv0'] at h4b7
      have hchk : ∀ x : ZMod 7, x ≠ 0 → (4 : ZMod 7) * x ≠ 3 * 0 ^ 2 := by decide
      exact hchk (b : ZMod 7) hb7_ne h4b7
    have hb3_7 : (b : ZMod 7) ^ 3 = 6 := by
      have h4b7 : (4 : ZMod 7) * (b : ZMod 7) = 3 * (v : ZMod 7) ^ 2 := by
        have h := congrArg (Int.cast (R := ZMod 7)) h4b
        push_cast at h
        have hs7 : (s : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd s 7).mpr h7s
        rw [hs7] at h; linear_combination h
      have hchk : ∀ x y : ZMod 7, x ≠ 0 → y ≠ 0 → 4 * x = 3 * y ^ 2 → x ^ 3 = 6 := by decide
      exact hchk (b : ZMod 7) (v : ZMod 7) hb7_ne hv7_ne h4b7
    have hd7z : (d : ZMod 7) ^ 7 = 1 := by
      have hq1_7 : (Q1 : ZMod 7) = -((b : ZMod 7) ^ 3) := by
        have h1 : (49 : ℤ) ∣ Q1 + (b : ℤ) ^ 3 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 49).mp (by push_cast; rw [hQ1_mod49]; ring)
        have h7 : (7 : ℤ) ∣ Q1 + (b : ℤ) ^ 3 := dvd_trans (by decide : (7 : ℤ) ∣ 49) h1
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr h7
        push_cast at hz; linear_combination hz
      have h := congrArg (Int.cast (R := ZMod 7)) hQ1_d7
      push_cast at h
      rw [hq1_7, hb3_7] at h
      have hneg6 : -(6 : ZMod 7) = 1 := by decide
      rw [hneg6] at h; exact h.symm
    have hchk : ∀ x : ZMod 7, x ^ 7 = 1 → x = 1 := by decide
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (d - 1) 7).mp
      (by push_cast; rw [hchk (d : ZMod 7) hd7z, sub_self])
    omega
  have hb3_49 : (b : ZMod 49) ^ 3 + 1 = 0 := by
    have hd49 : (d : ZMod 49) ^ 7 = 1 := by
      obtain ⟨k, hk⟩ : ∃ k : ℤ, d = 7 * k + 1 := ⟨d / 7, by omega⟩
      have h1 : d ^ 7 - 1 = 49 * (16807 * k ^ 7 + 16807 * k ^ 6 + 7203 * k ^ 5 +
          1715 * k ^ 4 + 245 * k ^ 3 + 21 * k ^ 2 + k) := by rw [hk]; ring
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 49).mpr ⟨_, h1⟩
      push_cast at hz; linear_combination hz
    have h := congrArg (Int.cast (R := ZMod 49)) hQ1_d7
    push_cast at h
    rw [hQ1_mod49, hd49] at h
    linear_combination -h
  have hmod49 := zmod49_ram7_check (b : ZMod 49) (v : ZMod 49) hb3_49 h4b_mod49
  have hb294 : b % 294 = 19 ∨ b % 294 = 31 ∨ b % 294 = 97 := by
    rcases hmod49.1 with h | h | h
    · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((b : ℤ) - 19) 49).mp
        (by push_cast; rw [h, sub_self]); omega
    · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((b : ℤ) - 31) 49).mp
        (by push_cast; rw [h, sub_self]); omega
    · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((b : ℤ) - 48) 49).mp
        (by push_cast; rw [h, sub_self]); omega
  have hv49 : v % 49 = 3 ∨ v % 49 = 5 ∨ v % 49 = 8 ∨ v % 49 = 41 ∨ v % 49 = 44 ∨ v % 49 = 46 := by
    rcases hmod49.2 with h | h | h | h | h | h
    · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (v - 3) 49).mp (by push_cast; rw [h, sub_self]); omega
    · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (v - 5) 49).mp (by push_cast; rw [h, sub_self]); omega
    · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (v - 8) 49).mp (by push_cast; rw [h, sub_self]); omega
    · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (v - 41) 49).mp (by push_cast; rw [h, sub_self]); omega
    · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (v - 44) 49).mp (by push_cast; rw [h, sub_self]); omega
    · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (v - 46) 49).mp (by push_cast; rw [h, sub_self]); omega
  have hd126 : d % 126 = 85 := by
    have hd_odd : d % 2 = 1 := by
      by_contra hne
      obtain ⟨d0, hd0⟩ : ∃ d0 : ℤ, d = 2 * d0 := ⟨d / 2, by omega⟩
      have h2Q : Q = 2 * (448 * d0 ^ 7) := by rw [hQ_7d7, hd0]; ring
      obtain ⟨j, hj⟩ := hQ_odd; omega
    have hd9 : d % 9 = 4 := by
      have hQ9 : Q % 9 = 1 := (Q6_mod9_and_even_mod8 hb6 hQ_def).1
      have h9 : (7 : ZMod 9) * (d : ZMod 9) ^ 7 = 1 := by
        have h := congrArg (Int.cast (R := ZMod 9)) hQ_7d7
        push_cast at h
        have hq9z : (Q : ZMod 9) = 1 := by
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (Q - 1) 9).mpr ⟨(Q - 1) / 9, by omega⟩
          push_cast at hz; linear_combination hz
        rw [hq9z] at h; exact h.symm
      have hchk : ∀ x : ZMod 9, (7 : ZMod 9) * x ^ 7 = 1 → x = 4 := by decide
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (d - 4) 9).mp
        (by push_cast; rw [hchk (d : ZMod 9) h9, sub_self])
      omega
    omega
  exact ⟨hb294, hv49, hd126⟩

private theorem p7_ram_even_lock_helper {a b : ℕ} {s v Q c d : ℤ}
    (hb6 : b % 6 = 1) (hpar : v % 2 = (a : ℤ) % 2)
    (hQ_def : Q = (b : ℤ) ^ 3 - 18 * (b : ℤ) ^ 2 * v ^ 2 + 45 * (b : ℤ) * v ^ 4 - 27 * v ^ 6)
    (hs_117649 : s = 117649 * c ^ 7) (hQ_7d7 : Q = 7 * d ^ 7)
    (heven_lock : Even a → (2 : ℤ) ^ 7 ∣ s ∧ b % 24 = 19) :
    Even a → (15059072 : ℤ) ∣ s ∧ b % 24 = 19 ∧ d % 8 = 5 := by
  intro hEa
  obtain ⟨h128, hb24⟩ := heven_lock hEa
  rw [show (2 : ℤ) ^ 7 = 128 by decide] at h128
  have h2c : (2 : ℤ) ∣ c := by
    have h2s : (2 : ℤ) ∣ s := dvd_trans (by decide : (2 : ℤ) ∣ 128) h128
    by_cases hc2 : c % 2 = 0
    · exact ⟨c / 2, by omega⟩
    · exfalso
      have hc_odd : (c : ZMod 2) = 1 := by
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (c - 1) 2).mpr ⟨(c - 1) / 2, by omega⟩
        push_cast at hz; linear_combination hz
      have hs2 : (s : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd s 2).mpr h2s
      have h := congrArg (Int.cast (R := ZMod 2)) hs_117649
      push_cast at h
      rw [hs2, hc_odd] at h
      exact absurd h (by decide)
  have h15059072 : (15059072 : ℤ) ∣ s := by
    obtain ⟨c0, hc0'⟩ := h2c
    exact ⟨c0 ^ 7, by rw [hs_117649, hc0']; ring⟩
  have hv2 : (2 : ℤ) ∣ v := by
    obtain ⟨k, hk⟩ := hEa
    have : v % 2 = 0 := by rw [hpar, hk]; push_cast; omega
    exact ⟨v / 2, by omega⟩
  have hQ8 : Q % 8 = 3 := (Q6_mod9_and_even_mod8 hb6 hQ_def).2 hb24 hv2
  have hd8 : d % 8 = 5 := by
    have h8 : (7 : ZMod 8) * (d : ZMod 8) ^ 7 = 3 := by
      have h := congrArg (Int.cast (R := ZMod 8)) hQ_7d7
      push_cast at h
      have hq8z : (Q : ZMod 8) = 3 := by
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (Q - 3) 8).mpr ⟨(Q - 3) / 8, by omega⟩
        push_cast at hz; linear_combination hz
      rw [hq8z] at h; exact h.symm
    have hchk : ∀ x : ZMod 8, (7 : ZMod 8) * x ^ 7 = 3 → x = 5 := by decide
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (d - 5) 8).mp
      (by push_cast; rw [hchk (d : ZMod 8) h8, sub_self])
    omega
  exact ⟨h15059072, hb24, hd8⟩

private theorem p7_ram_branch (hH3 : H3)
    {a b t : ℕ} {u v : ℤ}
    (ha : 0 < a) (h7a : 7 ∣ a) (hb6 : b % 6 = 1) (hbO : Odd b) (ht : 0 < t)
    (hcop : a.Coprime b) (h3a : ¬ 3 ∣ a)
    (hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1)
    (h2adic : (Even a ∧ t % 4 = 2 ∧ 2 ^ 7 ∣ a ^ 7 ∧ 32 ∣ a ^ 7) ∨ (Odd a ∧ Odd t))
    (huv : IsCoprime u v) (hb_eq : u ^ 2 - u * v + v ^ 2 = (b : ℤ))
    (h3s : ¬ (3 : ℤ) ∣ 2 * u - v) (hs0 : 2 * u - v ≠ 0) (hv0 : v ≠ 0) (hpar : v % 2 = (a : ℤ) % 2)
    (hs_dvd : (2 * u - v) ∣ (a : ℤ) ^ 7)
    (hpow : (⟨2 * u - v, v⟩ : Zsqrtd (-3)) ^ 7 = ⟨2 ^ 6 * (a : ℤ) ^ 7, 2 ^ 6 * (t : ℤ)⟩) :
    False := by
  obtain ⟨Q, hQ, hQ_odd, hq_common', heven_lock, hp_lift⟩ :=
    odd_cofactor_and_lifts (by decide : Nat.Prime 7) (by omega) hcop h3a hb6 hbO h2adic hb_eq
      h3s hs0 hpar hs_dvd hpow
  obtain ⟨h4b, hQsb_raw, ha7_raw, htbv, hnorm⟩ :=
    p7_identities (s := 2 * u - v)
      (Q := (b : ℤ) ^ 3 - 18 * (b : ℤ) ^ 2 * v ^ 2 + 45 * (b : ℤ) * v ^ 4 - 27 * v ^ 6)
      rfl rfl hb_eq hpow
  have hQ_def : Q = (b : ℤ) ^ 3 - 18 * (b : ℤ) ^ 2 * v ^ 2 + 45 * (b : ℤ) * v ^ 4 - 27 * v ^ 6 :=
    mul_left_cancel₀ hs0 (by rw [← hQ, ha7_raw])
  have hQsb : Q = (2 * u - v) ^ 6 - 7 * (b : ℤ) * (2 * u - v) ^ 4 +
      14 * (b : ℤ) ^ 2 * (2 * u - v) ^ 2 - 7 * (b : ℤ) ^ 3 := by
    rw [hQ_def]; exact hQsb_raw
  have h76_s : (117649 : ℤ) ∣ 2 * u - v := by
    rw [show (117649 : ℤ) = (7 : ℤ) ^ (7 - 1) by decide]
    exact hp_lift h7a
  obtain ⟨S, hS⟩ := h76_s
  have h7s : (7 : ℤ) ∣ 2 * u - v := ⟨16807 * S, by rw [hS]; ring⟩
  have h7Q : (7 : ℤ) ∣ Q := by
    obtain ⟨k, hk⟩ := h7s
    refine ⟨16807 * k ^ 6 - (b : ℤ) * (7 * k) ^ 4 + 2 * (b : ℤ) ^ 2 * (7 * k) ^ 2 - (b : ℤ) ^ 3, ?_⟩
    rw [hQsb, hk]; ring
  obtain ⟨Q1, hQ1⟩ := h7Q
  obtain ⟨a1, ha1⟩ := h7a
  have hSQ1 : S * Q1 = (a1 : ℤ) ^ 7 := by
    have hmul : 823543 * (S * Q1) = 823543 * (a1 : ℤ) ^ 7 := by
      have ha_z : (a : ℤ) = 7 * (a1 : ℤ) := by exact_mod_cast ha1
      rw [ha_z, hS, hQ1] at hQ
      linear_combination -hQ
    linarith only [hmul]
  have hn7b : ¬ 7 ∣ b := by
    intro h7b
    have hg := Nat.dvd_gcd ⟨a1, ha1⟩ h7b
    rw [hcop.gcd_eq_one] at hg
    exact absurd hg (by decide)
  have hQ1_mod49 : (Q1 : ZMod 49) = -((b : ZMod 49) ^ 3) := by
    have h343 : 7 * Q1 = -7 * (b : ℤ) ^ 3 +
        343 * (343 * 117649 ^ 5 * S ^ 6 - 2401 * 117649 ^ 3 * (b : ℤ) * S ^ 4 +
          4802 * 117649 * (b : ℤ) ^ 2 * S ^ 2) := by
      rw [← hQ1, hQsb, hS]; ring
    have h49 : Q1 + (b : ℤ) ^ 3 = 49 * (343 * 117649 ^ 5 * S ^ 6 -
        2401 * 117649 ^ 3 * (b : ℤ) * S ^ 4 + 4802 * 117649 * (b : ℤ) ^ 2 * S ^ 2) := by
      linarith only [h343]
    have h := congrArg (Int.cast (R := ZMod 49)) h49
    push_cast at h
    have h49z : (49 : ZMod 49) = 0 := by decide
    rw [h49z, zero_mul] at h
    linear_combination h
  have hn7Q1 : ¬ (7 : ℤ) ∣ Q1 := by
    intro h7Q1
    have h7b3 : (7 : ℤ) ∣ (b : ℤ) ^ 3 := by
      have h1 : (((Q1 + (b : ℤ) ^ 3 : ℤ) : ZMod 49)) = 0 := by push_cast; rw [hQ1_mod49]; ring
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (Q1 + (b : ℤ) ^ 3) 49).mp h1
      obtain ⟨j, hj⟩ := h7Q1
      exact ⟨7 * k - j, by push_cast at hk; linarith only [hk, hj]⟩
    exact hn7b ((by decide : Nat.Prime 7).dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by simpa using h7b3)))
  have hcop_SQ1 : IsCoprime S Q1 := isCoprime_int_of_no_common_prime fun q hq hqS hqQ1 => by
    have hqs : (q : ℤ) ∣ 2 * u - v := hS ▸ dvd_mul_of_dvd_right hqS 117649
    have hqQ : (q : ℤ) ∣ Q := hQ1 ▸ dvd_mul_of_dvd_right hqQ1 7
    have hq7 : q = 7 := hq_common' q hq hqs hqQ
    subst hq7; exact hn7Q1 hqQ1
  obtain ⟨c, d, hS_c7, hQ1_d7⟩ := int_coprime_mul_eq_pow7 hcop_SQ1 hSQ1
  have hs_117649 : 2 * u - v = 117649 * c ^ 7 := by rw [hS, hS_c7]
  have hQ_7d7 : Q = 7 * d ^ 7 := by rw [hQ1, hQ1_d7]
  have ha_7cd : (a : ℤ) = 7 * c * d := by
    have hcd : c * d = (a1 : ℤ) := pow7_inj_int (by rw [mul_pow, ← hS_c7, ← hQ1_d7, hSQ1])
    have ha_z : (a : ℤ) = 7 * (a1 : ℤ) := by exact_mod_cast ha1
    rw [ha_z, ← hcd]; ring
  have hc0 : c ≠ 0 := fun h => hs0 (by rw [hs_117649, h]; ring)
  have hcop_7cd : IsCoprime (7 * c) d := isCoprime_int_of_no_common_prime fun q hq hq7c hqd => by
    have hqQ1 : (q : ℤ) ∣ Q1 := hQ1_d7 ▸ dvd_pow hqd (by omega)
    have hq_int : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
    rcases hq_int.dvd_or_dvd hq7c with hq7 | hqc
    · have hq7_eq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp
        (Int.natCast_dvd_natCast.mp hq7)
      subst hq7_eq; exact hn7Q1 hqQ1
    · have hqS : (q : ℤ) ∣ S := hS_c7 ▸ dvd_pow hqc (by omega)
      have hqs : (q : ℤ) ∣ 2 * u - v := hS ▸ dvd_mul_of_dvd_right hqS 117649
      have hqQ : (q : ℤ) ∣ Q := hQ1 ▸ dvd_mul_of_dvd_right hqQ1 7
      have hq7 : q = 7 := hq_common' q hq hqs hqQ
      subst hq7; exact hn7Q1 hqQ1
  obtain ⟨hb294, hv49, hd126⟩ :=
    p7_ram_mod49_and_126 hb6 hn7b hQ_odd h4b hQ_def h7s hs_117649 hQ_7d7 hQ1_mod49 hQ1_d7
  have hd_abs : 41 ≤ d.natAbs := by omega
  have hb_big : 3460321801 ≤ b := by
    have hc1 : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc0
    have hc14 : (1 : ℤ) ≤ c ^ 14 := by
      have h1 : (1 : ℤ) ≤ (c.natAbs : ℤ) ^ 2 := by
        have : 1 ≤ c.natAbs ^ 2 := by nlinarith only [hc1]
        exact_mod_cast this
      rw [Int.natAbs_sq] at h1
      have h7 : (1 : ℤ) ≤ (c ^ 2) ^ 7 := one_le_pow₀ h1
      simpa [← pow_mul] using h7
    have hv2 : (1 : ℤ) ≤ v ^ 2 := by
      have h1 : (1 : ℤ) ≤ (v.natAbs : ℤ) ^ 2 := by
        have : 1 ≤ v.natAbs := Int.natAbs_pos.mpr hv0
        have : 1 ≤ v.natAbs ^ 2 := by nlinarith only [this]
        exact_mod_cast this
      rwa [Int.natAbs_sq] at h1
    have h4bz : 4 * (3460321801 : ℤ) ≤ 4 * (b : ℤ) := by
      rw [h4b, hs_117649]
      have hsq : (117649 * c ^ 7) ^ 2 = 13841287201 * c ^ 14 := by ring
      rw [hsq]
      linarith only [hc14, hv2]
    have : (3460321801 : ℤ) ≤ (b : ℤ) := by linarith only [h4bz]
    exact_mod_cast this
  have hn3c : ¬ (3 : ℤ) ∣ c := fun h3c =>
    h3s (hs_117649 ▸ dvd_mul_of_dvd_right (dvd_pow h3c (by omega)) 117649)
  have hd_primes : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ d → q % 42 = 1 ∨ q % 42 = 41 := by
    intro q hq hqd
    have hqQ : (q : ℤ) ∣ Q := hQ_7d7 ▸ dvd_mul_of_dvd_right (dvd_pow hqd (by omega)) 7
    have hq_ne7 : q ≠ 7 := by
      intro h7; subst h7; obtain ⟨k, hk⟩ := hqd; omega
    exact prime_dvd_Q_mod_6p (by decide : Nat.Prime 7) (by omega) hcop h4b hQ hQ_odd h3s
      hq_common' hpow hq hqQ hq_ne7
  have heven : Even a → (15059072 : ℤ) ∣ 2 * u - v ∧ b % 24 = 19 ∧ d % 8 = 5 :=
    p7_ram_even_lock_helper hb6 hpar hQ_def hs_117649 hQ_7d7
      (fun hEa => ⟨(heven_lock hEa).1, (heven_lock hEa).2.1⟩)
  exact hH3 a b t u v c d ha ⟨a1, ha1⟩ hb_big hb294 ht hcop h3a hb_primes huv hb_eq hcop_7cd hc0
    hd_abs ha_7cd hs_117649 hn3c hd126 hv49 hd_primes heven hnorm htbv (by rw [← hQ_def]; exact hQ_7d7)

private theorem p_ge11_branch (hH4 : H4)
    {p a b t : ℕ} {u v : ℤ}
    (hp : p.Prime) (hp7 : 7 ≤ p) (hp_ne7 : p ≠ 7)
    (ha : 0 < a) (hb7 : 7 ≤ b) (ht : 0 < t) (ht_ne : t ≠ a ^ p)
    (hcop : a.Coprime b) (htcop : t.Coprime b) (h3a : ¬ 3 ∣ a) (h3b : ¬ 3 ∣ b)
    (hb6 : b % 6 = 1) (hbO : Odd b)
    (hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1)
    (h2adic : (Even a ∧ t % 4 = 2 ∧ 2 ^ p ∣ a ^ p ∧ 32 ∣ a ^ p) ∨ (Odd a ∧ Odd t))
    (huv : IsCoprime u v) (hb_eq : u ^ 2 - u * v + v ^ 2 = (b : ℤ))
    (h3uv : ¬ (3 : ℤ) ∣ u + v) (h3s : ¬ (3 : ℤ) ∣ 2 * u - v)
    (hs0 : 2 * u - v ≠ 0) (hv0 : v ≠ 0) (hpar : v % 2 = (a : ℤ) % 2)
    (hs_dvd : (2 * u - v) ∣ (a : ℤ) ^ p)
    (hpow : (⟨2 * u - v, v⟩ : Zsqrtd (-3)) ^ p = ⟨2 ^ (p - 1) * (a : ℤ) ^ p, 2 ^ (p - 1) * (t : ℤ)⟩) :
    False := by
  have hp11 : 11 ≤ p := by
    have : p ≠ 8 := fun h => by subst h; exact absurd hp (by decide)
    have : p ≠ 9 := fun h => by subst h; exact absurd hp (by decide)
    have : p ≠ 10 := fun h => by subst h; exact absurd hp (by decide)
    omega
  have h4b : 4 * (b : ℤ) = (2 * u - v) ^ 2 + 3 * v ^ 2 := by rw [← hb_eq]; ring
  have hnorm : (a : ℤ) ^ (2 * p) + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ p :=
    norm_eq_of_z3_pow (by omega) h4b hpow
  obtain ⟨Q, hQ, hQ_odd, hq_common, heven_lock, hp_lift⟩ :=
    odd_cofactor_and_lifts hp hp7 hcop h3a hb6 hbO h2adic hb_eq h3s hs0 hpar hs_dvd hpow
  have hQ_pack : ∃ Q : ℤ, (a : ℤ) ^ p = (2 * u - v) * Q ∧ Odd Q ∧
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ 2 * u - v → (q : ℤ) ∣ Q → q = p) ∧
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ Q → q ≠ p → q % (6 * p) = 1 ∨ q % (6 * p) = 6 * p - 1) :=
    ⟨Q, hQ, hQ_odd, hq_common, fun q hq hqQ hqnep =>
      prime_dvd_Q_mod_6p hp hp7 hcop h4b hQ hQ_odd h3s hq_common hpow hq hqQ hqnep⟩
  have heven11 : Even a → (2 ^ p : ℤ) ∣ 2 * u - v ∧ (2048 : ℤ) ∣ 2 * u - v ∧ b % 24 = 19 ∧ 1048579 ≤ b := by
    intro hEa
    obtain ⟨h2p, hb24, hblow⟩ := heven_lock hEa
    have h2048 : (2048 : ℤ) ∣ 2 * u - v :=
      dvd_trans (by rw [show (2048 : ℤ) = 2 ^ 11 by decide]; exact pow_dvd_pow 2 hp11) h2p
    have hb_big : 1048579 ≤ b := by
      have h4p : 1048576 ≤ 4 ^ (p - 1) := by
        rw [show (1048576 : ℕ) = 4 ^ 10 by decide]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact ⟨h2p, h2048, hb24, hb_big⟩
  exact hH4 p a b t u v hp hp11 ha hb7 ht ht_ne hcop htcop h3a h3b hb6 hbO hb_primes
    huv hb_eq h4b h3uv h3s hs0 hv0 hpar hnorm hQ_pack heven11 hp_lift hpow

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1.H2 := by
  intro hH1 hH2 hH3 hH4 p a b t u v hp hp7 ha hb7 ht ht_ne hcop htcop h3a h3b hb6 hbO
    hb_primes h2adic huv hb_eq h3uv h3s hs0 hv0 hpar hs_dvd _ht_dvd hpow
  by_cases hp_eq7 : p = 7
  · subst hp_eq7
    by_cases h7a : 7 ∣ a
    · exact p7_ram_branch hH3 ha h7a hb6 hbO ht hcop h3a hb_primes h2adic huv hb_eq h3s hs0 hv0
        hpar hs_dvd hpow
    · exact p7_unram_branch hH1 hH2 ha hb7 hb6 hbO ht hcop h3a h7a hb_primes h2adic huv hb_eq
        h3s hs0 hv0 hpar hs_dvd hpow
  · exact p_ge11_branch hH4 hp hp7 hp_eq7 ha hb7 ht ht_ne hcop htcop h3a h3b hb6 hbO
      hb_primes h2adic huv hb_eq h3uv h3s hs0 hv0 hpar hs_dvd hpow

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H2_R1
