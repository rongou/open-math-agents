import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H1.R2.H3.R1.H2.R1.H2.R1 of step BealConjecture.beal_conjecture.R1.H1.R2.H3.R1.H2.R1.H2
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
Complete Clean-Room Mod-49 Unramified Elimination (`7 ∤ w` KILLED), `p = 7` 7-Adic Collapse
(`117649 ∣ w`), Universal `Zsqrtd (-3)` Frobenius Cyclotomic Prime Law, and General Prime
`11 ≤ p` Reduction of `BealConjecture.beal_conjecture.R1.H1.R2.H3.R1.H2.R1.H2`
(ramified `(3, 3, p)` Eisenstein descent for primes `7 ≤ p`:
`⟨2 * u - 3 ^ (p - 2) * w, 3 ^ (p - 2) * w⟩ ^ p ≠ ⟨2 ^ (p - 1) * t, 2 ^ (p - 1) * (3 ^ (p - 2) * a ^ p)⟩`).

Proves unconditionally inside `Helpers`:
1. **Universal `7 ≤ p` Eisenstein parity & `Zsqrtd (-3)` imaginary-cofactor engine:**
   * Exact norm identity `3 ^ (2 * p - 3) * (a : ℤ) ^ (2 * p) + (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ p`.
   * Exact Eisenstein mod-2 periodicity proving `w % 2 = (a : ℤ) % 2` for every prime `7 ≤ p`.
   * Exact cofactor `(a : ℤ) ^ p = w * Q` with `Odd Q`, `¬ (3 : ℤ) ∣ Q`, common-prime bound
     `q = p`, universal Frobenius cyclotomic prime law `q % (6 * p) ∈ {1, 6 * p - 1}`,
     even-`a` lock `Even a → (2 ^ p : ℤ) ∣ w ∧ b % 24 = 1`, and `p`-adic lift
     `(p : ℤ) ∣ w → ((p : ℤ) ^ (p - 1)) ∣ w`.
2. **Unconditional Mod-49 Elimination of `¬ (7 : ℤ) ∣ w` at `p = 7`:**
   * If `¬ (7 : ℤ) ∣ w`, then `IsCoprime w Q` yields `w = x ^ 7`, `Q = y ^ 7` (`7 ∤ x`).
   * Exhaustive `ZMod 49` check (`0` hits across all `6 * 49 = 294` pairs `(w, u)`) kills
     `¬ (7 : ℤ) ∣ w` completely, forcing **`(7 : ℤ) ∣ w`**, **`(117649 : ℤ) ∣ w`**,
     `w = 117649 * x ^ 7`, `Q = 7 * y ^ 7`, `a = 7 * x * y`, `b % 294 ∈ {1, 67, 79}`,
     `u % 49 ∈ {1, 18, 19, 30, 31, 48}`, `y % 126 = 1`, and `∀ q.Prime ∣ y → q % 42 ∈ {1, 41}`.
3. **Clean 3-way split (`p = 7` Even-`x` / Odd-`x` + `11 ≤ p` general wall):**
   * `H1` (`p = 7`, `(2 : ℤ) ∣ x`, i.e., `Even a`): proves `u % 2 = 1`, `b % 24 = 1`,
     `10043156495546560513 ≤ b`, and `y % 504 = 1`.
   * `H2` (`p = 7`, `x % 2 = 1`, i.e., `Odd a`): proves `612985625948887 ≤ b`, **`y % 252 = 127`**
     (eliminating `y = 1` unconditionally!), `(b % 4 = 1 → y % 504 = 127)`,
     `(b % 4 = 3 → y % 504 = 379)`, and **`127 ≤ y.natAbs`**.
   * `H3` (prime `11 ≤ p`): general ramified Eisenstein `p`-th power wall enriched with
     `290565367 ≤ b`, exact norm equation, odd cofactor `Q` + universal `q % (6 * p) ∈ {1, 6 * p - 1}`
     prime law, even-`a` lock (`2 ^ p ∣ w`, `2048 ∣ w`, `b % 24 = 1`), and `p`-adic lift
     `(p : ℤ) ∣ w → p ^ (p - 1) ∣ w`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1_H2_R1

/-- Ramified `(3, 3, 7)` even-`x` (`Even a`) wall after unconditional mod-49 kill of `7 ∤ w`
and `w = 117649 * x ^ 7`, `Q = 7 * y ^ 7` collapse: `10043156495546560513 ≤ b`, `b % 24 = 1`,
`b % 294 ∈ {1, 67, 79}`, `u % 49 ∈ {1, 18, 19, 30, 31, 48}`, `y % 504 = 1`, and cyclotomic prime
law `q % 42 ∈ {1, 41}` on `y`. -/
def H1 : Prop :=
  ∀ a b t : ℕ, ∀ u x y : ℤ,
    0 < a → 7 ∣ a → 10043156495546560513 ≤ b → 0 < t →
    a.Coprime b → t.Coprime b → ¬ 3 ∣ b → ¬ 3 ∣ t → b % 24 = 1 →
    (b % 294 = 1 ∨ b % 294 = 67 ∨ b % 294 = 79) →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    (a : ℤ) = 7 * x * y → x ≠ 0 → (2 : ℤ) ∣ x → u % 2 = 1 →
    IsCoprime u x → IsCoprime (7 * x) y → ¬ (3 : ℤ) ∣ u →
    (u % 49 = 1 ∨ u % 49 = 18 ∨ u % 49 = 19 ∨ u % 49 = 30 ∨ u % 49 = 31 ∨ u % 49 = 48) →
    y % 504 = 1 →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ y → q % 42 = 1 ∨ q % 42 = 41) →
    3 ^ 11 * (a : ℤ) ^ 14 + (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 7 →
    (b : ℤ) = u ^ 2 - 28588707 * u * x ^ 7 + 817314167931849 * x ^ 14 →
    7 * y ^ 7 ≠ 7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * (28588707 * x ^ 7) ^ 2 +
      63 * (b : ℤ) * (28588707 * x ^ 7) ^ 4 - 27 * (28588707 * x ^ 7) ^ 6

/-- Ramified `(3, 3, 7)` odd-`x` (`Odd a`) wall after unconditional mod-49 kill of `7 ∤ w`
and `w = 117649 * x ^ 7`, `Q = 7 * y ^ 7` collapse: `612985625948887 ≤ b`,
`b % 294 ∈ {1, 67, 79}`, `u % 49 ∈ {1, 18, 19, 30, 31, 48}`, `y % 252 = 127` (ruling out
`y = 1` unconditionally), `127 ≤ y.natAbs`, sharp mod-504 lock on `y`, and cyclotomic prime
law `q % 42 ∈ {1, 41}` on `y`. -/
def H2 : Prop :=
  ∀ a b t : ℕ, ∀ u x y : ℤ,
    0 < a → 7 ∣ a → 612985625948887 ≤ b → 0 < t →
    a.Coprime b → t.Coprime b → ¬ 3 ∣ b → ¬ 3 ∣ t → b % 6 = 1 →
    (b % 294 = 1 ∨ b % 294 = 67 ∨ b % 294 = 79) →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    (a : ℤ) = 7 * x * y → x ≠ 0 → x % 2 = 1 →
    IsCoprime u x → IsCoprime (7 * x) y → ¬ (3 : ℤ) ∣ u →
    (u % 49 = 1 ∨ u % 49 = 18 ∨ u % 49 = 19 ∨ u % 49 = 30 ∨ u % 49 = 31 ∨ u % 49 = 48) →
    y % 252 = 127 → 127 ≤ y.natAbs →
    (b % 4 = 1 → y % 504 = 127) → (b % 4 = 3 → y % 504 = 379) →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ y → q % 42 = 1 ∨ q % 42 = 41) →
    3 ^ 11 * (a : ℤ) ^ 14 + (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 7 →
    (b : ℤ) = u ^ 2 - 28588707 * u * x ^ 7 + 817314167931849 * x ^ 14 →
    7 * y ^ 7 ≠ 7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * (28588707 * x ^ 7) ^ 2 +
      63 * (b : ℤ) * (28588707 * x ^ 7) ^ 4 - 27 * (28588707 * x ^ 7) ^ 6

/-- General ramified `(3, 3, p)` wall for primes `11 ≤ p`: enriched with `290565367 ≤ b`,
exact norm equation `3 ^ (2 * p - 3) * a ^ (2 * p) + t ^ 2 = 4 * b ^ p`, odd cofactor `Q`
(`a ^ p = w * Q`, `¬ 3 ∣ Q`, common-prime bound `q = p`, universal Frobenius cyclotomic prime
law `q % (6 * p) ∈ {1, 6 * p - 1}`), even-`a` lock (`2 ^ p ∣ w`, `2048 ∣ w`, `b % 24 = 1`),
and `p`-adic lift `(p : ℤ) ∣ w → p ^ (p - 1) ∣ w`. -/
def H3 : Prop :=
  ∀ p a b t : ℕ, ∀ u w : ℤ,
    p.Prime → 11 ≤ p → 0 < a → 290565367 ≤ b → 0 < t → t ≠ 3 ^ (p - 1) * a ^ p →
    a.Coprime b → t.Coprime b → ¬ 3 ∣ b → ¬ 3 ∣ t → b % 6 = 1 → Odd b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    IsCoprime u w → ¬ (3 : ℤ) ∣ u → w ≠ 0 → w ∣ (a : ℤ) ^ p →
    (b : ℤ) = u ^ 2 - 3 ^ (p - 2) * u * w + 3 ^ (2 * p - 4) * w ^ 2 →
    3 ^ (2 * p - 3) * (a : ℤ) ^ (2 * p) + (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ p →
    (∃ Q : ℤ, (a : ℤ) ^ p = w * Q ∧ Odd Q ∧ ¬ (3 : ℤ) ∣ Q ∧
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ w → (q : ℤ) ∣ Q → q = p) ∧
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ Q → q ≠ p → q % (6 * p) = 1 ∨ q % (6 * p) = 6 * p - 1)) →
    (Even a → (2 ^ p : ℤ) ∣ w ∧ (2048 : ℤ) ∣ w ∧ b % 24 = 1) →
    ((p : ℤ) ∣ w → ((p : ℤ) ^ (p - 1)) ∣ w) →
    (⟨2 * u - 3 ^ (p - 2) * w, 3 ^ (p - 2) * w⟩ : Zsqrtd (-3)) ^ p ≠
      ⟨2 ^ (p - 1) * (t : ℤ), 2 ^ (p - 1) * (3 ^ (p - 2) * (a : ℤ) ^ p)⟩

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

private theorem z3_odd_pow_congr_im (s v : ℤ) :
    ∀ m : ℕ, ∃ R T : ℤ,
      ((⟨s, v⟩ : Zsqrtd (-3)) ^ (2 * m + 1)).re = s * R ∧
      ((⟨s, v⟩ : Zsqrtd (-3)) ^ (2 * m + 1)).im = v * T ∧
      v ^ 2 ∣ R - s ^ (2 * m) ∧
      v ^ 2 ∣ T - (2 * (m : ℤ) + 1) * s ^ (2 * m) := by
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
    · refine ⟨s ^ 2 * kr - 3 * R - 6 * T, ?_⟩
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      linear_combination s ^ 2 * hkr
    · refine ⟨s ^ 2 * (2 * kr + kt) - 3 * T, ?_⟩
      push_cast
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      linear_combination 2 * s ^ 2 * hkr + s ^ 2 * hkt

private theorem eis_im_mod2_period {u v : ℤ} (hb_odd : (u ^ 2 - u * v + v ^ 2) % 2 = 1) :
    ∀ n : ℕ, 1 ≤ n → n % 3 ≠ 0 →
      ∃ A B : ℤ,
        (⟨2 * u - v, v⟩ : Zsqrtd (-3)) ^ n = ⟨2 ^ (n - 1) * (2 * A - B), 2 ^ (n - 1) * B⟩ ∧
        B % 2 = v % 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1 hn3
    by_cases h1 : n = 1
    · subst h1
      exact ⟨u, v, by simp, rfl⟩
    · by_cases h2 : n = 2
      · subst h2
        refine ⟨u ^ 2 - v ^ 2, 2 * u * v - v ^ 2, ?_, ?_⟩
        · rw [sq, z3_mul]; apply Zsqrtd.ext <;> dsimp only <;> ring
        · by_cases h : v % 2 = 0
          · have hv' : v = 2 * (v / 2) := by omega
            have h1 : 2 * u * v - v ^ 2 = 2 * (u * v - 2 * (v / 2) ^ 2) := by
              linear_combination -(v + 2 * (v / 2)) * hv'
            omega
          · have hv' : v = 2 * (v / 2) + 1 := by omega
            have h1 : 2 * u * v - v ^ 2 = 2 * (u * v - 2 * (v / 2) ^ 2 - 2 * (v / 2) - 1) + 1 := by
              linear_combination -(v + 2 * (v / 2) + 1) * hv'
            omega
      · have hn4 : 4 ≤ n := by omega
        obtain ⟨A, B, hpow_sub, hB2⟩ := ih (n - 3) (by omega) (by omega) (by omega)
        set A3 : ℤ := u ^ 3 - 3 * u * v ^ 2 + v ^ 3
        set B3 : ℤ := 3 * u ^ 2 * v - 3 * u * v ^ 2
        have hz3 : (⟨2 * u - v, v⟩ : Zsqrtd (-3)) ^ 3 = ⟨4 * (2 * A3 - B3), 4 * B3⟩ := by
          rw [show (⟨2 * u - v, v⟩ : Zsqrtd (-3)) ^ 3 =
            ⟨2 * u - v, v⟩ * ⟨2 * u - v, v⟩ * ⟨2 * u - v, v⟩ by ring, z3_mul, z3_mul]
          dsimp only [A3, B3]
          apply Zsqrtd.ext <;> dsimp only <;> ring
        have hB3_even : B3 % 2 = 0 := by
          have hev : (2 : ℤ) ∣ u * (u - 1) := by
            by_cases hu2 : u % 2 = 0
            · refine ⟨(u / 2) * (u - 1), ?_⟩
              have hu' : u = 2 * (u / 2) := by omega
              linear_combination (u - 1) * hu'
            · refine ⟨u * ((u - 1) / 2), ?_⟩
              have hu' : u - 1 = 2 * ((u - 1) / 2) := by omega
              linear_combination u * hu'
          obtain ⟨k, hk⟩ := hev
          have h1' : B3 = 2 * (3 * v * k - 3 * u * v * (v - 1) / 2) := by
            have hev2 : (2 : ℤ) ∣ v * (v - 1) := by
              by_cases hv2 : v % 2 = 0
              · refine ⟨(v / 2) * (v - 1), ?_⟩
                have hv' : v = 2 * (v / 2) := by omega
                linear_combination (v - 1) * hv'
              · refine ⟨v * ((v - 1) / 2), ?_⟩
                have hv' : v - 1 = 2 * ((v - 1) / 2) := by omega
                linear_combination v * hv'
            obtain ⟨j, hj⟩ := hev2
            have h2' : B3 = 2 * (3 * v * k - 3 * u * j) := by
              dsimp only [B3]; linear_combination 3 * v * hk - 3 * u * hj
            have hdiv : (3 * u * v * (v - 1)) / 2 = 3 * u * j := by
              have : 3 * u * v * (v - 1) = 2 * (3 * u * j) := by linear_combination 3 * u * hj
              omega
            rw [hdiv]; exact h2'
          omega
        have hA3_odd : A3 % 2 = 1 := by
          have hu2 : (u : ZMod 2) ^ 2 - (u : ZMod 2) * (v : ZMod 2) + (v : ZMod 2) ^ 2 = 1 := by
            have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (u ^ 2 - u * v + v ^ 2 - 1) 2).mpr
              ⟨(u ^ 2 - u * v + v ^ 2 - 1) / 2, by omega⟩
            push_cast at hd; linear_combination hd
          have hA3z : (A3 : ZMod 2) = 1 := by
            dsimp only [A3]; push_cast
            have hchk : ∀ x y : ZMod 2, x ^ 2 - x * y + y ^ 2 = 1 →
                x ^ 3 - 3 * x * y ^ 2 + y ^ 3 = 1 := by decide
            exact hchk (u : ZMod 2) (v : ZMod 2) hu2
          obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (A3 - 1) 2).mp
            (by push_cast; rw [hA3z, sub_self])
          omega
        refine ⟨A * A3 - B * B3, A * B3 + B * A3 - B * B3, ?_, ?_⟩
        · have hsplit : (⟨2 * u - v, v⟩ : Zsqrtd (-3)) ^ n =
              (⟨2 * u - v, v⟩ : Zsqrtd (-3)) ^ (n - 3) * (⟨2 * u - v, v⟩ : Zsqrtd (-3)) ^ 3 := by
            rw [← pow_add, show n - 3 + 3 = n by omega]
          rw [hsplit, hpow_sub, hz3, z3_mul]
          have hp2 : (2 : ℤ) ^ (n - 1) = 2 ^ (n - 3 - 1) * 8 := by
            rw [show n - 1 = (n - 3 - 1) + 3 by omega, pow_add]; ring
          apply Zsqrtd.ext <;> dsimp only <;> rw [hp2] <;> ring
        · obtain ⟨k1, hk1⟩ : ∃ k1 : ℤ, B3 = 2 * k1 := ⟨B3 / 2, by omega⟩
          obtain ⟨k2, hk2⟩ : ∃ k2 : ℤ, A3 = 2 * k2 + 1 := ⟨A3 / 2, by omega⟩
          have hdiff : A * B3 + B * A3 - B * B3 - B = 2 * (A * k1 + B * k2 - B * k1) := by
            rw [hk1, hk2]; ring
          omega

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

private theorem ram_norm_eq {p a b t : ℕ} {u w : ℤ}
    (hp7 : 7 ≤ p)
    (hb_eq : (b : ℤ) = u ^ 2 - 3 ^ (p - 2) * u * w + 3 ^ (2 * p - 4) * w ^ 2)
    (hpow : (⟨2 * u - 3 ^ (p - 2) * w, 3 ^ (p - 2) * w⟩ : Zsqrtd (-3)) ^ p =
      ⟨2 ^ (p - 1) * (t : ℤ), 2 ^ (p - 1) * (3 ^ (p - 2) * (a : ℤ) ^ p)⟩) :
    3 ^ (2 * p - 3) * (a : ℤ) ^ (2 * p) + (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ p := by
  have h4b : 4 * (b : ℤ) = (2 * u - 3 ^ (p - 2) * w) ^ 2 + 3 * (3 ^ (p - 2) * w) ^ 2 := by
    have h3sq : ((3 : ℤ) ^ (p - 2)) ^ 2 = (3 : ℤ) ^ (2 * p - 4) := by
      rw [← pow_mul, show (p - 2) * 2 = 2 * p - 4 by omega]
    rw [hb_eq, ← h3sq]; ring
  have hn := z3_norm_pow (⟨2 * u - 3 ^ (p - 2) * w, 3 ^ (p - 2) * w⟩ : Zsqrtd (-3)) p
  rw [hpow] at hn
  dsimp only at hn
  rw [← h4b] at hn
  have hlhs : (2 ^ (p - 1) * (t : ℤ)) ^ 2 + 3 * (2 ^ (p - 1) * (3 ^ (p - 2) * (a : ℤ) ^ p)) ^ 2 =
      (2 : ℤ) ^ (2 * (p - 1)) * (3 ^ (2 * p - 3) * (a : ℤ) ^ (2 * p) + (t : ℤ) ^ 2) := by
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    have h1 : (p - 1) * 2 = 2 * (p - 1) := by omega
    have h2 : p * 2 = 2 * p := by omega
    have h3 : (3 : ℤ) * 3 ^ ((p - 2) * 2) = 3 ^ (2 * p - 3) := by
      rw [show 2 * p - 3 = (p - 2) * 2 + 1 by omega, pow_succ]; ring
    rw [h1, h2]
    linear_combination (2 : ℤ) ^ (2 * (p - 1)) * (a : ℤ) ^ (2 * p) * h3
  have hrhs : (4 * (b : ℤ)) ^ p = (2 : ℤ) ^ (2 * (p - 1)) * (4 * (b : ℤ) ^ p) := by
    rw [mul_pow, show (4 : ℤ) = 2 ^ 2 by ring, ← pow_mul,
      show 2 * p = 2 * (p - 1) + 2 by omega, pow_add]; ring
  rw [hlhs, hrhs] at hn
  exact mul_left_cancel₀ (pow_ne_zero (2 * (p - 1)) (by decide : (2 : ℤ) ≠ 0)) hn

private theorem ram_cofactor_and_lifts {p a b t : ℕ} {u w : ℤ}
    (hp : p.Prime) (hp7 : 7 ≤ p) (_ht : 0 < t)
    (hcop : a.Coprime b) (hb6 : b % 6 = 1) (hbO : Odd b)
    (h2adic : (Even a ∧ t % 4 = 2 ∧ 2 ^ p ∣ a ^ p ∧ 32 ∣ a ^ p) ∨ (Odd a ∧ Odd t))
    (h3u : ¬ (3 : ℤ) ∣ u) (hw0 : w ≠ 0) (hw_dvd : w ∣ (a : ℤ) ^ p)
    (hb_eq : (b : ℤ) = u ^ 2 - 3 ^ (p - 2) * u * w + 3 ^ (2 * p - 4) * w ^ 2)
    (hpow : (⟨2 * u - 3 ^ (p - 2) * w, 3 ^ (p - 2) * w⟩ : Zsqrtd (-3)) ^ p =
      ⟨2 ^ (p - 1) * (t : ℤ), 2 ^ (p - 1) * (3 ^ (p - 2) * (a : ℤ) ^ p)⟩) :
    ∃ Q : ℤ, (a : ℤ) ^ p = w * Q ∧ Odd Q ∧ ¬ (3 : ℤ) ∣ Q ∧
      w % 2 = (a : ℤ) % 2 ∧
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ w → (q : ℤ) ∣ Q → q = p) ∧
      (Even a → (2 ^ p : ℤ) ∣ w ∧ b % 24 = 1) ∧
      ((p : ℤ) ∣ w → ((p : ℤ) ^ (p - 1)) ∣ w) := by
  set v : ℤ := 3 ^ (p - 2) * w
  set s : ℤ := 2 * u - v
  have h3sq : ((3 : ℤ) ^ (p - 2)) ^ 2 = (3 : ℤ) ^ (2 * p - 4) := by
    rw [← pow_mul, show (p - 2) * 2 = 2 * p - 4 by omega]
  have h4b : 4 * (b : ℤ) = s ^ 2 + 3 * v ^ 2 := by
    dsimp only [s, v]; rw [hb_eq, ← h3sq]; ring
  have hb_uv : u ^ 2 - u * v + v ^ 2 = (b : ℤ) := by
    dsimp only [v]; rw [hb_eq, ← h3sq]; ring
  have hp_odd : p = 2 * ((p - 1) / 2) + 1 := by
    have := hp.eq_two_or_odd.resolve_left (by omega); omega
  have hp_cast : (2 * (((p - 1) / 2 : ℕ) : ℤ) + 1) = (p : ℤ) := by omega
  obtain ⟨Q, hQ⟩ := hw_dvd
  obtain ⟨R, T, hR, hT, _, hT_congr⟩ := z3_odd_pow_congr_im s v ((p - 1) / 2)
  rw [← hp_odd, hpow] at hR hT
  dsimp only at hR hT
  have h3pow_ne : (3 : ℤ) ^ (p - 2) ≠ 0 := pow_ne_zero (p - 2) (by decide)
  have hv_ne : v ≠ 0 := mul_ne_zero h3pow_ne hw0
  have hT_eq : T = 2 ^ (p - 1) * Q := by
    have hmul : v * T = v * (2 ^ (p - 1) * Q) := by
      rw [← hT]; dsimp only [v]; rw [hQ]; ring
    exact mul_left_cancel₀ hv_ne hmul
  rw [hT_eq, hp_cast] at hT_congr
  have h3_not_s : ¬ (3 : ℤ) ∣ s := by
    intro h3s
    have h3v : (3 : ℤ) ∣ v := by
      dsimp only [v]
      exact dvd_mul_of_dvd_left (dvd_pow_self (3 : ℤ) (by omega)) w
    have h3_2u : (3 : ℤ) ∣ 2 * u := by
      have : 2 * u = s + v := by dsimp only [s]; ring
      rw [this]; exact dvd_add h3s h3v
    obtain ⟨k, hk⟩ := h3_2u
    exact h3u ⟨u - k, by omega⟩
  have h3_not_Q : ¬ (3 : ℤ) ∣ Q := by
    intro h3Q
    have h3v : (3 : ℤ) ∣ v := dvd_mul_of_dvd_left (dvd_pow_self (3 : ℤ) (by omega : p - 2 ≠ 0)) w
    have h3_sub : (3 : ℤ) ∣ 2 ^ (p - 1) * Q - (p : ℤ) * s ^ (2 * ((p - 1) / 2)) :=
      dvd_trans (dvd_trans h3v (dvd_pow_self v (by decide : (2 : ℕ) ≠ 0))) hT_congr
    have h3_lhs : (3 : ℤ) ∣ 2 ^ (p - 1) * Q := dvd_mul_of_dvd_right h3Q _
    have h3_rhs : (3 : ℤ) ∣ (p : ℤ) * s ^ (2 * ((p - 1) / 2)) := by
      have : (p : ℤ) * s ^ (2 * ((p - 1) / 2)) =
          2 ^ (p - 1) * Q - (2 ^ (p - 1) * Q - (p : ℤ) * s ^ (2 * ((p - 1) / 2))) := by ring
      rw [this]; exact dvd_sub h3_lhs h3_sub
    have h3p : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime 3)
    rcases h3p.dvd_or_dvd h3_rhs with h3_p | h3_sp
    · have : 3 ∣ p := Int.natCast_dvd_natCast.mp h3_p
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp this
      omega
    · exact h3_not_s (h3p.dvd_of_dvd_pow h3_sp)
  have hw_par : w % 2 = (a : ℤ) % 2 := by
    have hp3 : p % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd
      omega
    have hb_mod2 : (u ^ 2 - u * v + v ^ 2) % 2 = 1 := by
      rw [hb_uv]; obtain ⟨k, hk⟩ := hbO; omega
    obtain ⟨A, B, hAB, hB2⟩ := eis_im_mod2_period hb_mod2 p (by omega) hp3
    rw [hpow] at hAB
    have him := congrArg Zsqrtd.im hAB
    dsimp only at him
    have hB_eq : B = 3 ^ (p - 2) * (a : ℤ) ^ p :=
      mul_left_cancel₀ (pow_ne_zero (p - 1) (by decide : (2 : ℤ) ≠ 0)) him.symm
    have hpar_z : (w : ZMod 2) = (a : ZMod 2) := by
      have h1 : (B : ZMod 2) = (v : ZMod 2) := by
        have hd : (2 : ℤ) ∣ B - v := ⟨(B - v) / 2, by omega⟩
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (B - v) 2).mpr hd
        push_cast at hz; linear_combination hz
      rw [hB_eq] at h1
      dsimp only [v] at h1
      push_cast at h1
      have h32 : (3 : ZMod 2) = 1 := by decide
      rw [h32, one_pow, one_mul, one_mul] at h1
      have ha_pow : ((a : ZMod 2) ^ p) = (a : ZMod 2) := by
        have hchk : ∀ x : ZMod 2, x ^ p = x := fun x => by
          fin_cases x
          · exact zero_pow (by omega)
          · exact one_pow p
        exact hchk (a : ZMod 2)
      rw [ha_pow] at h1
      exact h1.symm
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (w - (a : ℤ)) 2).mp
      (by push_cast; rw [hpar_z, sub_self])
    omega
  have hQ_odd_and_even : Odd Q ∧ (Even a → (2 ^ p : ℤ) ∣ w ∧ b % 24 = 1) := by
    rcases h2adic with ⟨hEa, ht4, h2p_a, _⟩ | ⟨hOa, _⟩
    · obtain ⟨a0, ha0⟩ := hEa
      have hw2 : (2 : ℤ) ∣ w := by
        have : w % 2 = 0 := by rw [hw_par, ha0]; push_cast; omega
        exact ⟨w / 2, by omega⟩
      have hv2 : (2 : ℤ) ∣ v := dvd_mul_of_dvd_right hw2 _
      have hs2 : (2 : ℤ) ∣ s := by
        obtain ⟨k, hk⟩ := hv2; exact ⟨u - k, by dsimp only [s]; rw [hk]; ring⟩
      obtain ⟨s1, hs1⟩ := hs2
      obtain ⟨v1, hv1⟩ := hv2
      have hb_s1v1 : (b : ℤ) = s1 ^ 2 + 3 * v1 ^ 2 := by
        have h4 : 4 * (b : ℤ) = 4 * (s1 ^ 2 + 3 * v1 ^ 2) := by rw [h4b, hs1, hv1]; ring
        linarith only [h4]
      obtain ⟨R1, T1, hR1, hT1, _, hT1_congr⟩ := z3_odd_pow_congr_im s1 v1 ((p - 1) / 2)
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
      have hpow_eq : (2 : ℤ) ^ p = 2 ^ (p - 1) * 2 := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
      have ht_eq2 : (t : ℤ) = 2 * s1 * R1 := by
        have hmul : (2 : ℤ) ^ (p - 1) * (t : ℤ) = (2 : ℤ) ^ (p - 1) * (2 * s1 * R1) := by
          rw [hre_s, hpow_eq]; ring
        exact mul_left_cancel₀ (pow_ne_zero (p - 1) (by decide : (2 : ℤ) ≠ 0)) hmul
      have hT1_eq : T1 = Q := by
        have hmul : (2 : ℤ) ^ (p - 1) * v * T1 = (2 : ℤ) ^ (p - 1) * v * Q := by
          have h1 : (2 : ℤ) ^ (p - 1) * (3 ^ (p - 2) * (a : ℤ) ^ p) = (2 : ℤ) ^ (p - 1) * v * Q := by
            dsimp only [v]; rw [hQ]; ring
          have h2 : (2 : ℤ) ^ p * (v1 * T1) = (2 : ℤ) ^ (p - 1) * v * T1 := by
            rw [hpow_eq, hv1]; ring
          linarith only [him_s, h1, h2]
        exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (p - 1) (by decide : (2 : ℤ) ≠ 0)) hv_ne) hmul
      have hs1_odd : s1 % 2 = 1 := by
        by_contra hs1e
        obtain ⟨k, hk⟩ : ∃ k : ℤ, s1 = 2 * k := ⟨s1 / 2, by omega⟩
        have h4t : (t : ℤ) = 4 * (k * R1) := by rw [ht_eq2, hk]; ring
        omega
      have hv1_even : (2 : ℤ) ∣ v1 := by
        obtain ⟨k, hk⟩ := hbO
        obtain ⟨j, hj⟩ : ∃ j : ℤ, s1 = 2 * j + 1 := ⟨s1 / 2, by omega⟩
        by_contra hnv1
        obtain ⟨i, hi⟩ : ∃ i : ℤ, v1 = 2 * i + 1 := ⟨v1 / 2, by omega⟩
        have hmod : (b : ℤ) = 2 * (2 * j ^ 2 + 2 * j + 6 * i ^ 2 + 6 * i + 2) := by
          rw [hb_s1v1, hi, hj]; ring
        omega
      have hQ_odd : Odd Q := by
        rw [hT1_eq, hp_cast] at hT1_congr
        obtain ⟨k, hk⟩ := hT1_congr
        obtain ⟨j, hj⟩ := hv1_even
        have hodd_rhs : ((p : ℤ) * s1 ^ (2 * ((p - 1) / 2))) % 2 = 1 := by
          have h2p : ((p : ℤ) : ZMod 2) = 1 := by
            rw [show ((p : ℤ) : ZMod 2) = (p : ZMod 2) by simp, ← ZMod.natCast_mod p 2,
              show p % 2 = 1 by omega]; decide
          have hs1z : (s1 : ZMod 2) = 1 := by
            have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (s1 - 1) 2).mpr ⟨(s1 - 1) / 2, by omega⟩
            push_cast at hz; linear_combination hz
          have hprod : (((p : ℤ) * s1 ^ (2 * ((p - 1) / 2)) : ℤ) : ZMod 2) = 1 := by
            rw [Int.cast_mul, Int.cast_pow, h2p, hs1z, one_pow, mul_one]
          obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
            (show (((p : ℤ) * s1 ^ (2 * ((p - 1) / 2)) - 1 : ℤ) : ZMod 2) = 0 by
              rw [Int.cast_sub, Int.cast_one, hprod, sub_self])
          omega
        have hQ2 : Q - (p : ℤ) * s1 ^ (2 * ((p - 1) / 2)) = 2 * (2 * j ^ 2 * k) := by
          rw [hk, hj]; ring
        exact ⟨Q / 2, by omega⟩
      have h2p_w : (2 ^ p : ℤ) ∣ w := by
        have h2p_wq : (2 ^ p : ℤ) ∣ w * Q := by rw [← hQ]; exact_mod_cast h2p_a
        have h2p_nat : 2 ^ p ∣ w.natAbs * Q.natAbs := by
          rw [← Int.natAbs_mul]
          exact Int.natCast_dvd.mp (show ((2 ^ p : ℕ) : ℤ) ∣ w * Q by simpa using h2p_wq)
        have hcop_Q : Nat.Coprime (2 ^ p) Q.natAbs := by
          apply Nat.Coprime.pow_left
          apply Nat.coprime_of_dvd
          intro q hq hq2 hqQ
          have hq_eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)).mp hq2
          subst hq_eq
          obtain ⟨r, hr⟩ : (2 : ℤ) ∣ Q := Int.natCast_dvd.mpr hqQ
          obtain ⟨j, hj⟩ := hQ_odd; omega
        have h2p_wnat : 2 ^ p ∣ w.natAbs := hcop_Q.dvd_of_dvd_mul_right h2p_nat
        simpa using (Int.natCast_dvd.mpr h2p_wnat : ((2 ^ p : ℕ) : ℤ) ∣ w)
      have hb24 : b % 24 = 1 := by
        have h2pm1_v1 : (2 ^ (p - 1) : ℤ) ∣ v1 := by
          obtain ⟨k, hk⟩ := h2p_w
          exact ⟨3 ^ (p - 2) * k, by
            have h1 : 2 * v1 = 3 ^ (p - 2) * w := hv1.symm
            rw [hk, hpow_eq] at h1; linarith only [h1]⟩
        have h4v1 : (4 : ℤ) ∣ v1 := dvd_trans
          (by rw [show (4 : ℤ) = 2 ^ 2 by decide]; exact pow_dvd_pow 2 (by omega)) h2pm1_v1
        obtain ⟨k, hk⟩ := h4v1
        obtain ⟨j, hj⟩ : ∃ j : ℤ, s1 = 2 * j + 1 := ⟨s1 / 2, by omega⟩
        have hev : (2 : ℤ) ∣ j * (j + 1) := by
          by_cases hj2 : j % 2 = 0
          · refine ⟨(j / 2) * (j + 1), ?_⟩
            have hj' : j = 2 * (j / 2) := by omega
            linear_combination (j + 1) * hj'
          · refine ⟨j * ((j + 1) / 2), ?_⟩
            have hj' : j + 1 = 2 * ((j + 1) / 2) := by omega
            linear_combination j * hj'
        obtain ⟨m, hm⟩ := hev
        have hb8 : (b : ℤ) - 1 = 8 * (m + 6 * k ^ 2) := by
          rw [hb_s1v1, hk, hj]; linear_combination 4 * hm
        omega
      exact ⟨hQ_odd, fun _ => ⟨h2p_w, hb24⟩⟩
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
          have h2a : (a : ℤ) ^ p = 2 * (w * (Q / 2)) := by linear_combination hQ + w * h2Q
          omega
      exact ⟨hQ_odd, fun hEa => absurd hOa (Nat.not_odd_iff_even.mpr hEa)⟩
  have hq_common : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ w → (q : ℤ) ∣ Q → q = p := by
    intro q hq hqw hqQ
    have hq_ne2 : q ≠ 2 := by
      intro h2; subst h2; obtain ⟨k, hk⟩ := hqQ; obtain ⟨j, hj⟩ := hQ_odd_and_even.1; omega
    have hq_ne3 : q ≠ 3 := by intro h3; subst h3; exact h3_not_Q hqQ
    have hqa : q ∣ a := by
      have h1 : (q : ℤ) ∣ (a : ℤ) ^ p := hQ ▸ dvd_mul_of_dvd_right hqQ w
      exact hq.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by simpa using h1))
    have hqv : (q : ℤ) ∣ v := dvd_mul_of_dvd_right hqw _
    have hnqs : ¬ (q : ℤ) ∣ s := by
      intro hqs
      have hq4b : (q : ℤ) ∣ 4 * (b : ℤ) :=
        h4b ▸ dvd_add (dvd_pow hqs (by omega)) (dvd_mul_of_dvd_right (dvd_pow hqv (by omega)) 3)
      have hq4b_nat : q ∣ 4 * b := Int.natCast_dvd_natCast.mp (by simpa using hq4b)
      have hcop4 : q.Coprime 4 := by
        apply Nat.coprime_of_dvd
        intro r hr hrq hr4
        have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 2)).mp
          (hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 from by simpa using hr4))
        subst hr2
        exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hq).mp hrq).symm
      have hqb : q ∣ b := hcop4.dvd_of_dvd_mul_left hq4b_nat
      have hg := Nat.dvd_gcd hqa hqb
      rw [hcop.gcd_eq_one] at hg
      have := hq.two_le; have := Nat.le_of_dvd (by omega) hg; omega
    have hq_rhs : (q : ℤ) ∣ (p : ℤ) * s ^ (2 * ((p - 1) / 2)) := by
      have hq_sub : (q : ℤ) ∣ 2 ^ (p - 1) * Q - (p : ℤ) * s ^ (2 * ((p - 1) / 2)) :=
        dvd_trans (dvd_pow hqv (by decide : (2 : ℕ) ≠ 0)) hT_congr
      have hq_lhs : (q : ℤ) ∣ 2 ^ (p - 1) * Q := dvd_mul_of_dvd_right hqQ _
      have h1 : (p : ℤ) * s ^ (2 * ((p - 1) / 2)) =
          2 ^ (p - 1) * Q - (2 ^ (p - 1) * Q - (p : ℤ) * s ^ (2 * ((p - 1) / 2))) := by ring
      rw [h1]; exact dvd_sub hq_lhs hq_sub
    have hq_int : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
    rcases hq_int.dvd_or_dvd hq_rhs with hqp | hqsp
    · exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd_natCast.mp hqp)
    · exact absurd (hq_int.dvd_of_dvd_pow hqsp) hnqs
  have hp_lift : (p : ℤ) ∣ w → ((p : ℤ) ^ (p - 1)) ∣ w := by
    intro hpw
    have hpv : (p : ℤ) ∣ v := dvd_mul_of_dvd_right hpw _
    have hpa : p ∣ a := by
      have h1 : (p : ℤ) ∣ (a : ℤ) ^ p := hQ ▸ dvd_mul_of_dvd_left hpw Q
      exact hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by simpa using h1))
    have hnps : ¬ (p : ℤ) ∣ s := by
      intro hps
      have hp4b : (p : ℤ) ∣ 4 * (b : ℤ) :=
        h4b ▸ dvd_add (dvd_pow hps (by omega)) (dvd_mul_of_dvd_right (dvd_pow hpv (by omega)) 3)
      have hp4b_nat : p ∣ 4 * b := Int.natCast_dvd_natCast.mp (by simpa using hp4b)
      have hcop4 : p.Coprime 4 := by
        apply Nat.coprime_of_dvd
        intro r hr hrp hr4
        have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 2)).mp
          (hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 from by simpa using hr4))
        subst hr2
        have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp hrp; omega
      have hpb : p ∣ b := hcop4.dvd_of_dvd_mul_left hp4b_nat
      have hg := Nat.dvd_gcd hpa hpb
      rw [hcop.gcd_eq_one] at hg
      have := hp.two_le; have := Nat.le_of_dvd (by omega) hg; omega
    have hp2_sub : (p : ℤ) ^ 2 ∣ 2 ^ (p - 1) * Q - (p : ℤ) * s ^ (2 * ((p - 1) / 2)) :=
      dvd_trans (pow_dvd_pow_of_dvd hpv 2) hT_congr
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hpQ : (p : ℤ) ∣ Q := by
      have hp_2Q : (p : ℤ) ∣ 2 ^ (p - 1) * Q := by
        have h1 : (p : ℤ) ∣ 2 ^ (p - 1) * Q - (p : ℤ) * s ^ (2 * ((p - 1) / 2)) :=
          dvd_trans (dvd_pow_self (p : ℤ) (by decide : (2 : ℕ) ≠ 0)) hp2_sub
        have h2 : (p : ℤ) ∣ (p : ℤ) * s ^ (2 * ((p - 1) / 2)) := dvd_mul_right _ _
        have h3 : 2 ^ (p - 1) * Q =
            (2 ^ (p - 1) * Q - (p : ℤ) * s ^ (2 * ((p - 1) / 2))) +
              (p : ℤ) * s ^ (2 * ((p - 1) / 2)) := by ring
        rw [h3]; exact dvd_add h1 h2
      rcases hp_int.dvd_or_dvd hp_2Q with hp2 | hpQ'
      · exfalso
        have hp2' : p ∣ 2 := Int.natCast_dvd_natCast.mp (hp_int.dvd_of_dvd_pow hp2)
        have := Nat.le_of_dvd (by omega) hp2'; omega
      · exact hpQ'
    obtain ⟨Q', hQ'⟩ := hpQ
    have hnpQ' : ¬ (p : ℤ) ∣ Q' := by
      intro hpQ'
      have hp2Q : (p : ℤ) ^ 2 ∣ 2 ^ (p - 1) * Q := by
        obtain ⟨k, hk⟩ := hpQ'; exact ⟨2 ^ (p - 1) * k, by rw [hQ', hk]; ring⟩
      have hp2_rhs : (p : ℤ) ^ 2 ∣ (p : ℤ) * s ^ (2 * ((p - 1) / 2)) := by
        have h1 : (p : ℤ) * s ^ (2 * ((p - 1) / 2)) =
            2 ^ (p - 1) * Q - (2 ^ (p - 1) * Q - (p : ℤ) * s ^ (2 * ((p - 1) / 2))) := by ring
        rw [h1]; exact dvd_sub hp2Q hp2_sub
      obtain ⟨k, hk⟩ := hp2_rhs
      have hp_rhs : (p : ℤ) ∣ s ^ (2 * ((p - 1) / 2)) :=
        ⟨k, mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) (by linear_combination hk)⟩
      exact hnps (hp_int.dvd_of_dvd_pow hp_rhs)
    have hpp_mul : (p : ℤ) ^ (p - 1) ∣ w * Q' := by
      have hpp : (p : ℤ) ^ p ∣ w * Q := hQ ▸ pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hpa) p
      obtain ⟨k, hk⟩ := hpp
      rw [hQ', show (p : ℤ) ^ p = (p : ℤ) * (p : ℤ) ^ (p - 1) by
        rw [← pow_succ', show p - 1 + 1 = p by omega]] at hk
      exact ⟨k, mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) (by linear_combination hk)⟩
    have hcop_pQ' : Nat.Coprime (p ^ (p - 1)) Q'.natAbs := by
      apply Nat.Coprime.pow_left
      exact hp.coprime_iff_not_dvd.mpr (fun h => hnpQ' (Int.natCast_dvd.mpr h))
    have hnat : p ^ (p - 1) ∣ w.natAbs * Q'.natAbs := by
      rw [← Int.natAbs_mul]
      exact Int.natCast_dvd.mp (show ((p ^ (p - 1) : ℕ) : ℤ) ∣ w * Q' by simpa using hpp_mul)
    have hwnat : p ^ (p - 1) ∣ w.natAbs := hcop_pQ'.dvd_of_dvd_mul_right hnat
    simpa using (Int.natCast_dvd.mpr hwnat : ((p ^ (p - 1) : ℕ) : ℤ) ∣ w)
  exact ⟨Q, hQ, hQ_odd_and_even.1, h3_not_Q, hw_par, hq_common, hQ_odd_and_even.2, hp_lift⟩

private theorem ram_prime_dvd_Q_mod_6p {p a b t q : ℕ} {u w Q : ℤ}
    (hp : p.Prime) (hp7 : 7 ≤ p) (hcop : a.Coprime b)
    (hb_eq : (b : ℤ) = u ^ 2 - 3 ^ (p - 2) * u * w + 3 ^ (2 * p - 4) * w ^ 2)
    (hQ : (a : ℤ) ^ p = w * Q) (hQ_odd : Odd Q) (h3_not_Q : ¬ (3 : ℤ) ∣ Q)
    (hq_common : ∀ l : ℕ, l.Prime → (l : ℤ) ∣ w → (l : ℤ) ∣ Q → l = p)
    (hpow : (⟨2 * u - 3 ^ (p - 2) * w, 3 ^ (p - 2) * w⟩ : Zsqrtd (-3)) ^ p =
      ⟨2 ^ (p - 1) * (t : ℤ), 2 ^ (p - 1) * (3 ^ (p - 2) * (a : ℤ) ^ p)⟩)
    (hq : q.Prime) (hqQ : (q : ℤ) ∣ Q) (hq_nep : q ≠ p) :
    q % (6 * p) = 1 ∨ q % (6 * p) = 6 * p - 1 := by
  set v : ℤ := 3 ^ (p - 2) * w
  set s : ℤ := 2 * u - v
  have h4b : 4 * (b : ℤ) = s ^ 2 + 3 * v ^ 2 := by
    have h3sq : ((3 : ℤ) ^ (p - 2)) ^ 2 = (3 : ℤ) ^ (2 * p - 4) := by
      rw [← pow_mul, show (p - 2) * 2 = 2 * p - 4 by omega]
    dsimp only [s, v]; rw [hb_eq, ← h3sq]; ring
  have hnorm : 3 ^ (2 * p - 3) * (a : ℤ) ^ (2 * p) + (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ p :=
    ram_norm_eq hp7 hb_eq hpow
  have hq_ne2 : q ≠ 2 := by
    intro h2; subst h2; obtain ⟨k, hk⟩ := hqQ; obtain ⟨j, hj⟩ := hQ_odd; omega
  have hq_ne3 : q ≠ 3 := by intro h3; subst h3; exact h3_not_Q hqQ
  have hqa : q ∣ a := by
    have h1 : (q : ℤ) ∣ (a : ℤ) ^ p := hQ ▸ dvd_mul_of_dvd_right hqQ w
    exact hq.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by simpa using h1))
  have hnqb : ¬ q ∣ b := by
    intro hqb
    have hg := Nat.dvd_gcd hqa hqb
    rw [hcop.gcd_eq_one] at hg
    have := hq.two_le; have := Nat.le_of_dvd (by omega) hg; omega
  have hnqw : ¬ (q : ℤ) ∣ w := fun hqw => hq_nep (hq_common q hq hqw hqQ)
  have hnqv : ¬ (q : ℤ) ∣ v := by
    intro hqv
    have hq_int : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
    rcases hq_int.dvd_or_dvd hqv with hq3p | hqw
    · have hq3 : q ∣ 3 := Int.natCast_dvd_natCast.mp (hq_int.dvd_of_dvd_pow hq3p)
      exact hq_ne3 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp hq3)
    · exact hnqw hqw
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
  have hvne : (v : ZMod q) ≠ 0 := fun h => hnqv ((ZMod.intCast_zmod_eq_zero_iff_dvd v q).mp h)
  have ha0 : (a : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff a q).mpr hqa
  have ht2 : (t : ZMod q) ^ 2 = 4 * (b : ZMod q) ^ p := by
    have h := congrArg (Int.cast (R := ZMod q)) hnorm
    push_cast at h
    rw [ha0, zero_pow (by omega), mul_zero, zero_add] at h
    exact h
  have htne : (t : ZMod q) ≠ 0 := by
    intro ht0
    rw [ht0, zero_pow (by omega)] at ht2
    exact mul_ne_zero h4ne (pow_ne_zero p hbne) ht2.symm
  have hsne : (s : ZMod q) ≠ 0 := by
    intro hs0
    obtain ⟨R, _, hR, _, _, _⟩ := z3_odd_pow_congr_im s v ((p - 1) / 2)
    have hp_odd : p = 2 * ((p - 1) / 2) + 1 := by
      have := hp.eq_two_or_odd.resolve_left (by omega); omega
    rw [← hp_odd, hpow] at hR
    dsimp only at hR
    have h := congrArg (Int.cast (R := ZMod q)) hR
    push_cast at h
    rw [hs0, zero_mul] at h
    exact mul_ne_zero (pow_ne_zero (p - 1) h2ne) htne h
  let z : Zsqrtd (-3) := ⟨s, v⟩
  let w' : Zsqrtd (-3) := z * z
  let wbar : Zsqrtd (-3) := ⟨s ^ 2 - 3 * v ^ 2, -(2 * s * v)⟩
  have hw_eq : w' = ⟨s ^ 2 - 3 * v ^ 2, 2 * s * v⟩ := by
    dsimp only [w', z]; rw [z3_mul]; apply Zsqrtd.ext <;> dsimp only <;> ring
  have hw_mul_bar : w' * wbar = ⟨(4 * (b : ℤ)) ^ 2, 0⟩ := by
    rw [hw_eq, z3_mul]; apply Zsqrtd.ext <;> dsimp only
    · rw [h4b]; ring
    · ring
  have hzp_mod : ((z ^ p).re : ZMod q) = ((⟨2 ^ (p - 1) * (t : ℤ), 0⟩ : Zsqrtd (-3)).re : ZMod q) ∧
      ((z ^ p).im : ZMod q) = ((⟨2 ^ (p - 1) * (t : ℤ), 0⟩ : Zsqrtd (-3)).im : ZMod q) := by
    dsimp only [z, s, v]
    rw [hpow]; dsimp only; push_cast
    rw [ha0, zero_pow (by omega), mul_zero, mul_zero]
    exact ⟨rfl, rfl⟩
  let lam : ℤ := (2 ^ (p - 1) * (t : ℤ)) ^ 2
  have hlam_ne : (lam : ZMod q) ≠ 0 := by
    dsimp only [lam]; push_cast
    exact pow_ne_zero 2 (mul_ne_zero (pow_ne_zero (p - 1) h2ne) htne)
  have hwp_mod : (((w' ^ p).re : ℤ) : ZMod q) = ((⟨lam, 0⟩ : Zsqrtd (-3)).re : ZMod q) ∧
      (((w' ^ p).im : ℤ) : ZMod q) = ((⟨lam, 0⟩ : Zsqrtd (-3)).im : ZMod q) := by
    have hwp : w' ^ p = z ^ p * z ^ p := by dsimp only [w']; rw [← mul_pow]
    rw [hwp]
    have hm := z3_mul_mod_congr hzp_mod.1 hzp_mod.2 hzp_mod.1 hzp_mod.2
    constructor
    · refine hm.1.trans ?_
      rw [z3_mul]; dsimp only [lam]; push_cast; ring
    · refine hm.2.trans ?_
      rw [z3_mul]; dsimp only; push_cast; ring
  have hp_dvd_of_im_zero : ∀ m : ℕ, (((w' ^ m).im : ℤ) : ZMod q) = 0 → p ∣ m := by
    intro m hm0
    by_contra hndvd
    obtain ⟨e, k, hmek⟩ := exists_mul_mod_eq_one hp hndvd
    have hwm_real : ((w' ^ m).re : ZMod q) = ((⟨(w' ^ m).re, 0⟩ : Zsqrtd (-3)).re : ZMod q) ∧
        ((w' ^ m).im : ZMod q) = ((⟨(w' ^ m).re, 0⟩ : Zsqrtd (-3)).im : ZMod q) := ⟨rfl, by simpa using hm0⟩
    have hme_im0 : (((w' ^ (m * e)).im : ℤ) : ZMod q) = 0 := by
      have hp1 := z3_pow_mod_congr hwm_real.1 hwm_real.2 e
      rw [← pow_mul, z3_re_pow_of_im_zero] at hp1
      simpa using hp1.2
    have hme_split : w' ^ (m * e) = (w' ^ p) ^ k * w' := by
      rw [hmek, pow_add, pow_mul, pow_one]
    have hpowp := z3_pow_mod_congr hwp_mod.1 hwp_mod.2 k
    rw [z3_re_pow_of_im_zero] at hpowp
    have hmul := z3_mul_mod_congr hpowp.1 hpowp.2
      (rfl : (w'.re : ZMod q) = _) (rfl : (w'.im : ZMod q) = _)
    rw [← hme_split, hme_im0] at hmul
    have him_eq : (((⟨lam ^ k, 0⟩ : Zsqrtd (-3)) * w').im : ℤ) = lam ^ k * (2 * s * v) := by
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
    have hw_im0 : (((w' ^ (q - 1)).im : ℤ) : ZMod q) = 0 := by
      have hm := z3_mul_mod_congr (x₁ := w' ^ q) (y₁ := w') (x₂ := wbar) (y₂ := wbar)
        (by rw [hw_frob.1, hw_eq]) (by rw [hw_frob.2, heps1, one_mul, hw_eq]) rfl rfl
      have hstep : w' ^ q * wbar = w' ^ (q - 1) * (w' * wbar) := by
        rw [← mul_assoc, ← pow_succ, show q - 1 + 1 = q by omega]
      rw [hstep, hw_mul_bar] at hm
      have him_lhs : ((w' ^ (q - 1) * ⟨(4 * (b : ℤ)) ^ 2, 0⟩).im : ℤ) =
          (w' ^ (q - 1)).im * (4 * (b : ℤ)) ^ 2 := by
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
    have hw_im0 : (((w' ^ (q + 1)).im : ℤ) : ZMod q) = 0 := by
      have hm := z3_mul_mod_congr (x₁ := w' ^ q) (y₁ := wbar) (x₂ := w') (y₂ := w')
        hw_frob.1 (by rw [hw_frob.2, hepsm1]; dsimp only [wbar]; push_cast; ring) rfl rfl
      rw [← pow_succ, mul_comm wbar w', hw_mul_bar] at hm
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

private theorem zmod49_pow7_vals :
    ∀ x : ZMod 49, x ^ 7 = 0 ∨ x ^ 7 = 1 ∨ x ^ 7 = 18 ∨ x ^ 7 = 19 ∨
      x ^ 7 = 30 ∨ x ^ 7 = 31 ∨ x ^ 7 = 48 := by decide

private theorem zmod49_kill_unram (w : ZMod 49)
    (hw : w = 1 ∨ w = 18 ∨ w = 19 ∨ w = 30 ∨ w = 31 ∨ w = 48) :
    ∀ u : ZMod 49,
      let v : ZMod 49 := 243 * w
      let b : ZMod 49 := u ^ 2 - u * v + v ^ 2
      let q : ZMod 49 := 7 * b ^ 3 - 42 * b ^ 2 * v ^ 2 + 63 * b * v ^ 4 - 27 * v ^ 6
      q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 18 ∧ q ≠ 19 ∧ q ≠ 30 ∧ q ≠ 31 ∧ q ≠ 48 := by
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem zmod49_ram_bu_check :
    ∀ b u : ZMod 49,
      b ^ 3 = 1 → b = u ^ 2 →
      (b = 1 ∨ b = 18 ∨ b = 30) ∧
      (u = 1 ∨ u = 18 ∨ u = 19 ∨ u = 30 ∨ u = 31 ∨ u = 48) := by decide

private theorem p7_ram_sextic {a b t : ℕ} {u w : ℤ}
    (hb_eq : (b : ℤ) = u ^ 2 - 243 * u * w + 59049 * w ^ 2)
    (hpow : (⟨2 * u - 243 * w, 243 * w⟩ : Zsqrtd (-3)) ^ 7 =
      ⟨2 ^ 6 * (t : ℤ), 2 ^ 6 * (243 * (a : ℤ) ^ 7)⟩) :
    (a : ℤ) ^ 7 = w * (7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * (243 * w) ^ 2 +
      63 * (b : ℤ) * (243 * w) ^ 4 - 27 * (243 * w) ^ 6) ∧
    (t : ℤ) = (2 * u - 243 * w) * ((b : ℤ) ^ 3 - 18 * (b : ℤ) ^ 2 * (243 * w) ^ 2 +
      45 * (b : ℤ) * (243 * w) ^ 4 - 27 * (243 * w) ^ 6) := by
  set v : ℤ := 243 * w
  set s : ℤ := 2 * u - v
  have hz7 : (⟨s, v⟩ : Zsqrtd (-3)) ^ 7 =
      ⟨s * (s ^ 6 - 63 * s ^ 4 * v ^ 2 + 315 * s ^ 2 * v ^ 4 - 189 * v ^ 6),
       v * (7 * s ^ 6 - 105 * s ^ 4 * v ^ 2 + 189 * s ^ 2 * v ^ 4 - 27 * v ^ 6)⟩ := by
    have hp : (⟨s, v⟩ : Zsqrtd (-3)) ^ 7 =
        ((⟨s, v⟩ * ⟨s, v⟩) * (⟨s, v⟩ * ⟨s, v⟩)) * (⟨s, v⟩ * ⟨s, v⟩) * ⟨s, v⟩ := by ring
    simp only [hp, z3_mul]
    apply Zsqrtd.ext <;> dsimp only <;> ring
  have hpow' : (⟨s, v⟩ : Zsqrtd (-3)) ^ 7 = ⟨64 * (t : ℤ), 64 * (243 * (a : ℤ) ^ 7)⟩ := by
    simpa [s, v, show (2 : ℤ) ^ 6 = 64 by decide] using hpow
  rw [hz7] at hpow'
  have hre := congrArg Zsqrtd.re hpow'
  have him := congrArg Zsqrtd.im hpow'
  dsimp only at hre him
  have h4b : 4 * (b : ℤ) = s ^ 2 + 3 * v ^ 2 := by dsimp only [s, v]; rw [hb_eq]; ring
  constructor
  · have hmul : 15552 * (a : ℤ) ^ 7 =
        15552 * (w * (7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * v ^ 2 +
          63 * (b : ℤ) * v ^ 4 - 27 * v ^ 6)) := by
      have h64 : 64 * (7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * v ^ 2 +
          63 * (b : ℤ) * v ^ 4 - 27 * v ^ 6) =
          7 * s ^ 6 - 105 * s ^ 4 * v ^ 2 + 189 * s ^ 2 * v ^ 4 - 27 * v ^ 6 := by
        have h4b3 : (4 * (b : ℤ)) ^ 3 = (s ^ 2 + 3 * v ^ 2) ^ 3 := by rw [h4b]
        have h4b2 : (4 * (b : ℤ)) ^ 2 = (s ^ 2 + 3 * v ^ 2) ^ 2 := by rw [h4b]
        linear_combination 7 * h4b3 - 168 * v ^ 2 * h4b2 + 1008 * v ^ 4 * h4b
      dsimp only [v] at him h64 ⊢
      linear_combination -him - 243 * w * h64
    linarith only [hmul]
  · have h64 : 64 * (t : ℤ) =
        64 * (s * ((b : ℤ) ^ 3 - 18 * (b : ℤ) ^ 2 * v ^ 2 +
          45 * (b : ℤ) * v ^ 4 - 27 * v ^ 6)) := by
      have h64q : 64 * ((b : ℤ) ^ 3 - 18 * (b : ℤ) ^ 2 * v ^ 2 +
          45 * (b : ℤ) * v ^ 4 - 27 * v ^ 6) =
          s ^ 6 - 63 * s ^ 4 * v ^ 2 + 315 * s ^ 2 * v ^ 4 - 189 * v ^ 6 := by
        have h4b3 : (4 * (b : ℤ)) ^ 3 = (s ^ 2 + 3 * v ^ 2) ^ 3 := by rw [h4b]
        have h4b2 : (4 * (b : ℤ)) ^ 2 = (s ^ 2 + 3 * v ^ 2) ^ 2 := by rw [h4b]
        linear_combination h4b3 - 72 * v ^ 2 * h4b2 + 720 * v ^ 4 * h4b
      linear_combination -hre - s * h64q
    linarith only [h64]

private theorem p7_ram_force_dvd7 {a b : ℕ} {u w Q : ℤ}
    (hb_eq : (b : ℤ) = u ^ 2 - 243 * u * w + 59049 * w ^ 2)
    (hQ_def : Q = 7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * (243 * w) ^ 2 +
      63 * (b : ℤ) * (243 * w) ^ 4 - 27 * (243 * w) ^ 6)
    (ha7 : (a : ℤ) ^ 7 = w * Q)
    (hq_common : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ w → (q : ℤ) ∣ Q → q = 7) :
    (7 : ℤ) ∣ w := by
  by_contra hn7w
  have hcop_wQ : IsCoprime w Q := isCoprime_int_of_no_common_prime fun q hq hqw hqQ => by
    have hq7 := hq_common q hq hqw hqQ; subst hq7; exact hn7w hqw
  obtain ⟨x, y, hw_x7, hQ_y7⟩ := int_coprime_mul_eq_pow7 hcop_wQ ha7.symm
  have hw49_ne0 : (w : ZMod 49) ≠ 0 := by
    intro h0
    have h49 : (49 : ℤ) ∣ w := (ZMod.intCast_zmod_eq_zero_iff_dvd w 49).mp h0
    exact hn7w (dvd_trans (by decide : (7 : ℤ) ∣ 49) h49)
  have hw49_vals : (w : ZMod 49) = 1 ∨ (w : ZMod 49) = 18 ∨ (w : ZMod 49) = 19 ∨
      (w : ZMod 49) = 30 ∨ (w : ZMod 49) = 31 ∨ (w : ZMod 49) = 48 := by
    have hx := zmod49_pow7_vals (x : ZMod 49)
    have h := congrArg (Int.cast (R := ZMod 49)) hw_x7
    push_cast at h
    rw [← h] at hx
    rcases hx with h0 | hrest
    · exact absurd h0 hw49_ne0
    · exact hrest
  have hkill := zmod49_kill_unram (w : ZMod 49) hw49_vals (u : ZMod 49)
  have hb49 : (b : ZMod 49) = (u : ZMod 49) ^ 2 - (u : ZMod 49) * (243 * (w : ZMod 49)) +
      (243 * (w : ZMod 49)) ^ 2 := by
    have h := congrArg (Int.cast (R := ZMod 49)) hb_eq
    push_cast at h
    rw [h]; ring
  have hQ49 : (Q : ZMod 49) = 7 * (b : ZMod 49) ^ 3 -
      42 * (b : ZMod 49) ^ 2 * (243 * (w : ZMod 49)) ^ 2 +
      63 * (b : ZMod 49) * (243 * (w : ZMod 49)) ^ 4 - 27 * (243 * (w : ZMod 49)) ^ 6 := by
    have h := congrArg (Int.cast (R := ZMod 49)) hQ_def
    push_cast at h; exact h
  dsimp only at hkill
  rw [← hb49, ← hQ49] at hkill
  have hy := zmod49_pow7_vals (y : ZMod 49)
  have h := congrArg (Int.cast (R := ZMod 49)) hQ_y7
  push_cast at h
  rw [← h] at hy
  rcases hy with h0 | h1 | h18 | h19 | h30 | h31 | h48
  · exact hkill.1 h0
  · exact hkill.2.1 h1
  · exact hkill.2.2.1 h18
  · exact hkill.2.2.2.1 h19
  · exact hkill.2.2.2.2.1 h30
  · exact hkill.2.2.2.2.2.1 h31
  · exact hkill.2.2.2.2.2.2 h48

private theorem p7_ram_mod126_and_49 {b : ℕ} {u w Q Q1 x y : ℤ}
    (hb6 : b % 6 = 1) (hn7b : ¬ 7 ∣ b) (hQ_odd : Odd Q)
    (hb_eq' : (b : ℤ) = u ^ 2 - 243 * u * w + 59049 * w ^ 2)
    (h7w : (7 : ℤ) ∣ w) (hw_x : w = 117649 * x ^ 7)
    (hQ_y : Q = 7 * y ^ 7)
    (hQ_def : Q = 7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * (243 * w) ^ 2 +
      63 * (b : ℤ) * (243 * w) ^ 4 - 27 * (243 * w) ^ 6)
    (hQ1_mod49 : (Q1 : ZMod 49) = (b : ZMod 49) ^ 3)
    (hQ1_y7 : Q1 = y ^ 7) :
    y % 126 = 1 ∧ (b % 294 = 1 ∨ b % 294 = 67 ∨ b % 294 = 79) ∧
    (u % 49 = 1 ∨ u % 49 = 18 ∨ u % 49 = 19 ∨ u % 49 = 30 ∨ u % 49 = 31 ∨ u % 49 = 48) := by
  have hy_odd : y % 2 = 1 := by
    by_contra hne
    obtain ⟨y0, hy0⟩ : ∃ y0 : ℤ, y = 2 * y0 := ⟨y / 2, by omega⟩
    have h2Q : Q = 2 * (448 * y0 ^ 7) := by rw [hQ_y, hy0]; ring
    obtain ⟨j, hj⟩ := hQ_odd; omega
  have hy9 : y % 9 = 1 := by
    have hQ9 : (Q : ZMod 9) = 7 := by
      have hb3 : (b : ZMod 9) ^ 3 = 1 := by
        obtain ⟨k, hk⟩ : ∃ k : ℤ, (b : ℤ) = 3 * k + 1 := ⟨(b : ℤ) / 3, by omega⟩
        have h1 : (b : ℤ) ^ 3 - 1 = 9 * (3 * k ^ 3 + 3 * k ^ 2 + k) := by rw [hk]; ring
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr ⟨_, h1⟩
        push_cast at hz; linear_combination hz
      have h := congrArg (Int.cast (R := ZMod 9)) hQ_def
      push_cast at h
      have h243 : (243 : ZMod 9) = 0 := by decide
      rw [h243, zero_mul, hb3] at h
      linear_combination h
    have h9 : (7 : ZMod 9) * (y : ZMod 9) ^ 7 = 7 := by
      have h := congrArg (Int.cast (R := ZMod 9)) hQ_y
      push_cast at h; rw [hQ9] at h; exact h.symm
    have hchk : ∀ z : ZMod 9, (7 : ZMod 9) * z ^ 7 = 7 → z = 1 := by decide
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (y - 1) 9).mp
      (by push_cast; rw [hchk (y : ZMod 9) h9, sub_self])
    omega
  have hb49_eq_u2 : (b : ZMod 49) = (u : ZMod 49) ^ 2 := by
    have h := congrArg (Int.cast (R := ZMod 49)) hb_eq'
    push_cast at h
    have hw49 : (w : ZMod 49) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd w 49).mpr (by push_cast; exact ⟨2401 * x ^ 7, by rw [hw_x]; ring⟩)
    rw [hw49] at h; linear_combination h
  have hy7 : y % 7 = 1 := by
    have hu7_ne : (u : ZMod 7) ≠ 0 := by
      intro hu0
      have hb7 : (b : ZMod 7) = 0 := by
        have h := congrArg (Int.cast (R := ZMod 7)) hb_eq'
        push_cast at h
        have hw7 : (w : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd w 7).mpr h7w
        rw [hu0, hw7] at h; linear_combination h
      exact hn7b ((ZMod.natCast_eq_zero_iff b 7).mp hb7)
    have hq1_7 : (Q1 : ZMod 7) = (u : ZMod 7) ^ 6 := by
      have h1 : (49 : ℤ) ∣ Q1 - (b : ℤ) ^ 3 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 49).mp (by push_cast; rw [hQ1_mod49]; ring)
      have h7 : (7 : ℤ) ∣ Q1 - (b : ℤ) ^ 3 := dvd_trans (by decide : (7 : ℤ) ∣ 49) h1
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr h7
      push_cast at hz
      have hb7u : (b : ZMod 7) = (u : ZMod 7) ^ 2 := by
        have h := congrArg (Int.cast (R := ZMod 7)) hb_eq'
        push_cast at h
        have hw7 : (w : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd w 7).mpr h7w
        rw [hw7] at h; linear_combination h
      rw [hb7u] at hz; linear_combination hz
    have hy7z : (y : ZMod 7) ^ 7 = 1 := by
      have h := congrArg (Int.cast (R := ZMod 7)) hQ1_y7
      push_cast at h; rw [hq1_7] at h
      have hchk : ∀ z : ZMod 7, z ≠ 0 → z ^ 6 = 1 := by decide
      rw [hchk (u : ZMod 7) hu7_ne] at h; exact h.symm
    have hchk : ∀ z : ZMod 7, z ^ 7 = 1 → z = 1 := by decide
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (y - 1) 7).mp
      (by push_cast; rw [hchk (y : ZMod 7) hy7z, sub_self])
    omega
  have hy126 : y % 126 = 1 := by omega
  have hb3_49 : (b : ZMod 49) ^ 3 = 1 := by
    have hy49 : (y : ZMod 49) ^ 7 = 1 := by
      obtain ⟨k, hk⟩ : ∃ k : ℤ, y = 7 * k + 1 := ⟨y / 7, by omega⟩
      have h1 : y ^ 7 - 1 = 49 * (16807 * k ^ 7 + 16807 * k ^ 6 + 7203 * k ^ 5 +
          1715 * k ^ 4 + 245 * k ^ 3 + 21 * k ^ 2 + k) := by rw [hk]; ring
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 49).mpr ⟨_, h1⟩
      push_cast at hz; linear_combination hz
    have h := congrArg (Int.cast (R := ZMod 49)) hQ1_y7
    push_cast at h
    rw [hQ1_mod49, hy49] at h
    exact h
  have hbu49 := zmod49_ram_bu_check (b : ZMod 49) (u : ZMod 49) hb3_49 hb49_eq_u2
  have hb294 : b % 294 = 1 ∨ b % 294 = 67 ∨ b % 294 = 79 := by
    rcases hbu49.1 with h | h | h
    · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((b : ℤ) - 1) 49).mp (by push_cast; rw [h, sub_self]); omega
    · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((b : ℤ) - 18) 49).mp (by push_cast; rw [h, sub_self]); omega
    · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((b : ℤ) - 30) 49).mp (by push_cast; rw [h, sub_self]); omega
  have hu49 : u % 49 = 1 ∨ u % 49 = 18 ∨ u % 49 = 19 ∨ u % 49 = 30 ∨ u % 49 = 31 ∨ u % 49 = 48 := by
    rcases hbu49.2 with h | h | h | h | h | h
    · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (u - 1) 49).mp (by push_cast; rw [h, sub_self]); omega
    · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (u - 18) 49).mp (by push_cast; rw [h, sub_self]); omega
    · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (u - 19) 49).mp (by push_cast; rw [h, sub_self]); omega
    · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (u - 30) 49).mp (by push_cast; rw [h, sub_self]); omega
    · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (u - 31) 49).mp (by push_cast; rw [h, sub_self]); omega
    · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (u - 48) 49).mp (by push_cast; rw [h, sub_self]); omega
  exact ⟨hy126, hb294, hu49⟩

private theorem p7_ram_even_x_case (hH1 : H1)
    {a b t : ℕ} {u w x y : ℤ}
    (ha : 0 < a) (h7a : 7 ∣ a) (ht : 0 < t)
    (hcop : a.Coprime b) (htcop : t.Coprime b) (h3b : ¬ 3 ∣ b) (h3t : ¬ 3 ∣ t)
    (hbO : Odd b) (hb294 : b % 294 = 1 ∨ b % 294 = 67 ∨ b % 294 = 79)
    (hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1)
    (ha_xy : (a : ℤ) = 7 * x * y) (hx0 : x ≠ 0) (hx_even : (2 : ℤ) ∣ x)
    (hcop_ux : IsCoprime u x) (hcop_7xy : IsCoprime (7 * x) y) (h3u : ¬ (3 : ℤ) ∣ u)
    (hu49 : u % 49 = 1 ∨ u % 49 = 18 ∨ u % 49 = 19 ∨ u % 49 = 30 ∨ u % 49 = 31 ∨ u % 49 = 48)
    (hy126 : y % 126 = 1)
    (hy_primes : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ y → q % 42 = 1 ∨ q % 42 = 41)
    (hnorm : 3 ^ 11 * (a : ℤ) ^ 14 + (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 7)
    (hb_quad : (b : ℤ) = u ^ 2 - 28588707 * u * x ^ 7 + 817314167931849 * x ^ 14)
    (hsextic : 7 * y ^ 7 = 7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * (28588707 * x ^ 7) ^ 2 +
      63 * (b : ℤ) * (28588707 * x ^ 7) ^ 4 - 27 * (28588707 * x ^ 7) ^ 6)
    (hw_x : w = 117649 * x ^ 7) (hs_ne0 : 2 * u - 243 * w ≠ 0)
    (heven_b24 : Even a → b % 24 = 1) : False := by
  have hEa : Even a := by
    obtain ⟨x0, hx0'⟩ := hx_even
    have h2a : (2 : ℤ) ∣ (a : ℤ) := ⟨7 * x0 * y, by rw [ha_xy, hx0']; ring⟩
    have h2an : 2 ∣ a := Int.natCast_dvd_natCast.mp h2a
    exact even_iff_two_dvd.mpr h2an
  have hb24 : b % 24 = 1 := heven_b24 hEa
  have hu_odd : u % 2 = 1 := by
    obtain ⟨x0, hx0'⟩ := hx_even
    by_contra hue
    obtain ⟨u0, hu0⟩ : ∃ u0 : ℤ, u = 2 * u0 := ⟨u / 2, by omega⟩
    have h2b : (b : ℤ) = 2 * (2 * u0 ^ 2 - 28588707 * u0 * (2 * x0) ^ 7 +
        817314167931849 * 8192 * x0 ^ 14) := by rw [hb_quad, hu0, hx0']; ring
    obtain ⟨j, hj⟩ := hbO; omega
  have hy504 : y % 504 = 1 := by
    have hy8 : y % 8 = 1 := by
      have h := congrArg (Int.cast (R := ZMod 8)) hsextic
      push_cast at h
      have hb8 : (b : ZMod 8) = 1 := by
        rw [← ZMod.natCast_mod b 8, show b % 8 = 1 by omega]; decide
      have hx2 : ((28588707 * x ^ 7 : ℤ) : ZMod 8) = 0 := by
        obtain ⟨x0, hx0'⟩ := hx_even
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr
          (by push_cast; exact ⟨28588707 * 16 * x0 ^ 7, by rw [hx0']; ring⟩)
      have hx2' : (28588707 : ZMod 8) * (x : ZMod 8) ^ 7 = 0 := by simpa using hx2
      rw [hb8, hx2'] at h
      have h8 : (7 : ZMod 8) * (y : ZMod 8) ^ 7 = 7 := by linear_combination h
      have hchk : ∀ z : ZMod 8, (7 : ZMod 8) * z ^ 7 = 7 → z = 1 := by decide
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (y - 1) 8).mp
        (by push_cast; rw [hchk (y : ZMod 8) h8, sub_self])
      omega
    omega
  have hb_big : 10043156495546560513 ≤ b := by
    obtain ⟨x0, hx0'⟩ := hx_even
    have hx0_ne : x0 ≠ 0 := fun h => hx0 (by rw [hx0', h]; ring)
    have hx0_14 : (1 : ℤ) ≤ x0 ^ 14 := by
      have h1 : (1 : ℤ) ≤ (x0.natAbs : ℤ) ^ 2 := by
        have : 1 ≤ x0.natAbs := Int.natAbs_pos.mpr hx0_ne
        have : 1 ≤ x0.natAbs ^ 2 := by nlinarith only [this]
        exact_mod_cast this
      rw [Int.natAbs_sq] at h1
      have h7 : (1 : ℤ) ≤ (x0 ^ 2) ^ 7 := one_le_pow₀ h1
      simpa [← pow_mul] using h7
    have hs1_ne : u - 1829677248 * x0 ^ 7 ≠ 0 := by
      intro h0
      apply hs_ne0
      rw [hw_x, hx0']; linear_combination 2 * h0
    have hs1_sq : (1 : ℤ) ≤ (u - 1829677248 * x0 ^ 7) ^ 2 := by
      have h1 : (1 : ℤ) ≤ ((u - 1829677248 * x0 ^ 7).natAbs : ℤ) ^ 2 := by
        have : 1 ≤ (u - 1829677248 * x0 ^ 7).natAbs := Int.natAbs_pos.mpr hs1_ne
        have : 1 ≤ (u - 1829677248 * x0 ^ 7).natAbs ^ 2 := by nlinarith only [this]
        exact_mod_cast this
      rwa [Int.natAbs_sq] at h1
    have hb_id : (b : ℤ) = (u - 1829677248 * x0 ^ 7) ^ 2 + 3 * (1829677248 ^ 2) * x0 ^ 14 := by
      rw [hb_quad, hx0']; ring
    have hbz : (10043156495546560513 : ℤ) ≤ (b : ℤ) := by
      rw [hb_id]; linarith only [hs1_sq, hx0_14]
    exact_mod_cast hbz
  exact hH1 a b t u x y ha h7a hb_big ht hcop htcop h3b h3t hb24 hb294 hb_primes
    ha_xy hx0 hx_even hu_odd hcop_ux hcop_7xy h3u hu49 hy504 hy_primes hnorm hb_quad hsextic

private theorem p7_ram_odd_x_case (hH2 : H2)
    {a b t : ℕ} {u w x y : ℤ}
    (ha : 0 < a) (h7a : 7 ∣ a) (ht : 0 < t)
    (hcop : a.Coprime b) (htcop : t.Coprime b) (h3b : ¬ 3 ∣ b) (h3t : ¬ 3 ∣ t)
    (hb6 : b % 6 = 1) (hb294 : b % 294 = 1 ∨ b % 294 = 67 ∨ b % 294 = 79)
    (hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1)
    (ha_xy : (a : ℤ) = 7 * x * y) (hx0 : x ≠ 0) (hx_not_even : ¬ (2 : ℤ) ∣ x)
    (hcop_ux : IsCoprime u x) (hcop_7xy : IsCoprime (7 * x) y) (h3u : ¬ (3 : ℤ) ∣ u)
    (hu49 : u % 49 = 1 ∨ u % 49 = 18 ∨ u % 49 = 19 ∨ u % 49 = 30 ∨ u % 49 = 31 ∨ u % 49 = 48)
    (hy126 : y % 126 = 1)
    (hy_primes : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ y → q % 42 = 1 ∨ q % 42 = 41)
    (hnorm : 3 ^ 11 * (a : ℤ) ^ 14 + (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 7)
    (hb_eq' : (b : ℤ) = u ^ 2 - 243 * u * w + 59049 * w ^ 2)
    (hb_quad : (b : ℤ) = u ^ 2 - 28588707 * u * x ^ 7 + 817314167931849 * x ^ 14)
    (hsextic : 7 * y ^ 7 = 7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * (28588707 * x ^ 7) ^ 2 +
      63 * (b : ℤ) * (28588707 * x ^ 7) ^ 4 - 27 * (28588707 * x ^ 7) ^ 6)
    (hw_x : w = 117649 * x ^ 7) (hs_ne0 : 2 * u - 243 * w ≠ 0) : False := by
  have hx_odd : x % 2 = 1 := by
    by_contra hne; exact hx_not_even ⟨x / 2, by omega⟩
  have hx_mod8 : ((28588707 * x ^ 7 : ℤ) : ZMod 8) ^ 2 = 1 := by
    have hxz : (x : ZMod 8) ^ 2 = 1 := by
      obtain ⟨k, hk⟩ : ∃ k : ℤ, x = 2 * k + 1 := ⟨x / 2, by omega⟩
      have hev : (2 : ℤ) ∣ k * (k + 1) := by
        rcases Int.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨r * (k + 1), by linear_combination (k + 1) * hr⟩
        · exact ⟨k * (r + 1), by linear_combination k * hr⟩
      obtain ⟨m, hm'⟩ := hev
      have hsq : (8 : ℤ) ∣ x ^ 2 - 1 := ⟨m, by rw [hk]; linear_combination 4 * hm'⟩
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hsq
      push_cast at hz; linear_combination hz
    push_cast
    have hc : (28588707 : ZMod 8) ^ 2 = 1 := by decide
    calc ((28588707 : ZMod 8) * (x : ZMod 8) ^ 7) ^ 2
        = (28588707 : ZMod 8) ^ 2 * ((x : ZMod 8) ^ 2) ^ 7 := by ring
      _ = 1 := by rw [hc, hxz, one_pow, mul_one]
  have hy8_law : (b % 4 = 1 → y % 8 = 7) ∧ (b % 4 = 3 → y % 8 = 3) := by
    have h := congrArg (Int.cast (R := ZMod 8)) hsextic
    push_cast at h
    have hv2 : ((28588707 : ZMod 8) * (x : ZMod 8) ^ 7) ^ 2 = 1 := by simpa using hx_mod8
    have hv4 : ((28588707 : ZMod 8) * (x : ZMod 8) ^ 7) ^ 4 = 1 := by
      rw [show ((28588707 : ZMod 8) * (x : ZMod 8) ^ 7) ^ 4 =
        (((28588707 : ZMod 8) * (x : ZMod 8) ^ 7) ^ 2) ^ 2 by ring, hv2, one_pow]
    have hv6 : ((28588707 : ZMod 8) * (x : ZMod 8) ^ 7) ^ 6 = 1 := by
      rw [show ((28588707 : ZMod 8) * (x : ZMod 8) ^ 7) ^ 6 =
        (((28588707 : ZMod 8) * (x : ZMod 8) ^ 7) ^ 2) ^ 3 by ring, hv2, one_pow]
    rw [hv2, hv4, hv6] at h
    constructor
    · intro hb4
      have hb8 : b % 8 = 1 ∨ b % 8 = 5 := by omega
      have hy8z : (y : ZMod 8) = 7 := by
        rcases hb8 with h1 | h5
        · have hbz : (b : ZMod 8) = 1 := by rw [← ZMod.natCast_mod b 8, h1]; decide
          rw [hbz] at h
          have hchk : ∀ z : ZMod 8, 7 * z ^ 7 = 7 * 1 ^ 3 - 42 * 1 ^ 2 * 1 + 63 * 1 * 1 - 27 * 1 → z = 7 := by decide
          exact hchk (y : ZMod 8) h
        · have hbz : (b : ZMod 8) = 5 := by rw [← ZMod.natCast_mod b 8, h5]; decide
          rw [hbz] at h
          have hchk : ∀ z : ZMod 8, 7 * z ^ 7 = 7 * 5 ^ 3 - 42 * 5 ^ 2 * 1 + 63 * 5 * 1 - 27 * 1 → z = 7 := by decide
          exact hchk (y : ZMod 8) h
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (y - 7) 8).mp
        (by push_cast; rw [hy8z, sub_self])
      omega
    · intro hb4
      have hb8 : b % 8 = 3 ∨ b % 8 = 7 := by omega
      have hy8z : (y : ZMod 8) = 3 := by
        rcases hb8 with h3 | h7
        · have hbz : (b : ZMod 8) = 3 := by rw [← ZMod.natCast_mod b 8, h3]; decide
          rw [hbz] at h
          have hchk : ∀ z : ZMod 8, 7 * z ^ 7 = 7 * 3 ^ 3 - 42 * 3 ^ 2 * 1 + 63 * 3 * 1 - 27 * 1 → z = 3 := by decide
          exact hchk (y : ZMod 8) h
        · have hbz : (b : ZMod 8) = 7 := by rw [← ZMod.natCast_mod b 8, h7]; decide
          rw [hbz] at h
          have hchk : ∀ z : ZMod 8, 7 * z ^ 7 = 7 * 7 ^ 3 - 42 * 7 ^ 2 * 1 + 63 * 7 * 1 - 27 * 1 → z = 3 := by decide
          exact hchk (y : ZMod 8) h
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (y - 3) 8).mp
        (by push_cast; rw [hy8z, sub_self])
      omega
  have hy252 : y % 252 = 127 :=
    (show ∀ b' : ℕ, ∀ y' : ℤ, b' % 2 = 1 → y' % 126 = 1 →
      ((b' % 4 = 1 → y' % 8 = 7) ∧ (b' % 4 = 3 → y' % 8 = 3)) → y' % 252 = 127 from by
      intro b' y' hbO' hy126' hlaw'
      have hb4 : b' % 4 = 1 ∨ b' % 4 = 3 := by omega
      rcases hb4 with h1 | h3
      · have := hlaw'.1 h1; omega
      · have := hlaw'.2 h3; omega) b y (by omega) hy126 hy8_law
  have hy504_1 : b % 4 = 1 → y % 504 = 127 := fun h1 => by
    have := hy8_law.1 h1
    exact (show ∀ y' : ℤ, y' % 126 = 1 → y' % 8 = 7 → y' % 504 = 127 from by intro y' _ _; omega) y hy126 this
  have hy504_3 : b % 4 = 3 → y % 504 = 379 := fun h3 => by have := hy8_law.2 h3; omega
  have hy_abs : 127 ≤ y.natAbs := by
    by_contra hlt
    have hy_125 : y = -125 := by omega
    have h5y : (5 : ℤ) ∣ y := ⟨-25, by rw [hy_125]; ring⟩
    have hbad := hy_primes 5 (by decide) h5y
    omega
  have hb_big : 612985625948887 ≤ b := by
    have hx14 : (1 : ℤ) ≤ x ^ 14 := by
      have h1 : (1 : ℤ) ≤ (x.natAbs : ℤ) ^ 2 := by
        have : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx0
        have : 1 ≤ x.natAbs ^ 2 := by nlinarith only [this]
        exact_mod_cast this
      rw [Int.natAbs_sq] at h1
      have h7 : (1 : ℤ) ≤ (x ^ 2) ^ 7 := one_le_pow₀ h1
      simpa [← pow_mul] using h7
    have hs_sq : (1 : ℤ) ≤ (2 * u - 243 * w) ^ 2 := by
      have h1 : (1 : ℤ) ≤ ((2 * u - 243 * w).natAbs : ℤ) ^ 2 := by
        have : 1 ≤ (2 * u - 243 * w).natAbs := Int.natAbs_pos.mpr hs_ne0
        have : 1 ≤ (2 * u - 243 * w).natAbs ^ 2 := by nlinarith only [this]
        exact_mod_cast this
      rwa [Int.natAbs_sq] at h1
    have h4b_id : 4 * (b : ℤ) = (2 * u - 243 * w) ^ 2 + 3 * 28588707 ^ 2 * x ^ 14 := by
      rw [hb_eq', hw_x]; ring
    have h4bz : 4 * (612985625948887 : ℤ) ≤ 4 * (b : ℤ) := by
      rw [h4b_id]; linarith only [hs_sq, hx14]
    have : (612985625948887 : ℤ) ≤ (b : ℤ) := by linarith only [h4bz]
    exact_mod_cast this
  exact hH2 a b t u x y ha h7a hb_big ht hcop htcop h3b h3t hb6 hb294 hb_primes
    ha_xy hx0 hx_odd hcop_ux hcop_7xy h3u hu49 hy252 hy_abs hy504_1 hy504_3 hy_primes
    hnorm hb_quad hsextic

private theorem p7_ram_branch (hH1 : H1) (hH2 : H2)
    {a b t : ℕ} {u w : ℤ}
    (ha : 0 < a) (ht : 0 < t)
    (hcop : a.Coprime b) (htcop : t.Coprime b) (h3b : ¬ 3 ∣ b) (h3t : ¬ 3 ∣ t)
    (hb6 : b % 6 = 1) (hbO : Odd b)
    (hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1)
    (h2adic : (Even a ∧ t % 4 = 2 ∧ 2 ^ 7 ∣ a ^ 7 ∧ 32 ∣ a ^ 7) ∨ (Odd a ∧ Odd t))
    (huw : IsCoprime u w) (h3u : ¬ (3 : ℤ) ∣ u) (hw0 : w ≠ 0) (hw_dvd : w ∣ (a : ℤ) ^ 7)
    (hb_eq : (b : ℤ) = u ^ 2 - 3 ^ 5 * u * w + 3 ^ 10 * w ^ 2)
    (hpow : (⟨2 * u - 3 ^ 5 * w, 3 ^ 5 * w⟩ : Zsqrtd (-3)) ^ 7 =
      ⟨2 ^ 6 * (t : ℤ), 2 ^ 6 * (3 ^ 5 * (a : ℤ) ^ 7)⟩) :
    False := by
  have hb_eq' : (b : ℤ) = u ^ 2 - 243 * u * w + 59049 * w ^ 2 := by
    rw [hb_eq]; ring
  have hpow' : (⟨2 * u - 243 * w, 243 * w⟩ : Zsqrtd (-3)) ^ 7 =
      ⟨2 ^ 6 * (t : ℤ), 2 ^ 6 * (243 * (a : ℤ) ^ 7)⟩ := by
    simpa [show (3 : ℤ) ^ 5 = 243 by decide] using hpow
  obtain ⟨ha7, ht7⟩ := p7_ram_sextic hb_eq' hpow'
  obtain ⟨Q, hQ, hQ_odd, h3_not_Q, _, hq_common', heven_lock, hp_lift⟩ :=
    ram_cofactor_and_lifts (by decide : Nat.Prime 7) (by omega) ht hcop hb6 hbO h2adic h3u hw0
      hw_dvd hb_eq hpow
  have hQ_def : Q = 7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * (243 * w) ^ 2 +
      63 * (b : ℤ) * (243 * w) ^ 4 - 27 * (243 * w) ^ 6 :=
    mul_left_cancel₀ hw0 (by rw [← hQ, ha7])
  have hnorm : 3 ^ 11 * (a : ℤ) ^ 14 + (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 7 :=
    ram_norm_eq (p := 7) (by omega) hb_eq hpow
  have h7w : (7 : ℤ) ∣ w := p7_ram_force_dvd7 hb_eq' hQ_def hQ hq_common'
  have h76_w : (117649 : ℤ) ∣ w := by
    rw [show (117649 : ℤ) = (7 : ℤ) ^ (7 - 1) by decide]
    exact hp_lift h7w
  obtain ⟨W, hW⟩ := h76_w
  have h7a : 7 ∣ a := (by decide : Nat.Prime 7).dvd_of_dvd_pow
    (Int.natCast_dvd_natCast.mp (by simpa using (hQ ▸ dvd_mul_of_dvd_left h7w Q)))
  obtain ⟨a1, ha1⟩ := h7a
  have h7Q : (7 : ℤ) ∣ Q := by
    refine ⟨(b : ℤ) ^ 3 - 6 * (b : ℤ) ^ 2 * (243 * w) ^ 2 + 9 * (b : ℤ) * (243 * w) ^ 4 -
      27 * 243 ^ 6 * 16807 * 117649 ^ 5 * W ^ 6, ?_⟩
    rw [hQ_def, hW]; ring
  obtain ⟨Q1, hQ1⟩ := h7Q
  have hWQ1 : W * Q1 = (a1 : ℤ) ^ 7 := by
    have hmul : 823543 * (W * Q1) = 823543 * (a1 : ℤ) ^ 7 := by
      have ha_z : (a : ℤ) = 7 * (a1 : ℤ) := by exact_mod_cast ha1
      rw [ha_z, hW, hQ1] at hQ; linear_combination -hQ
    linarith only [hmul]
  have hn7b : ¬ 7 ∣ b := by
    intro h7b
    have hg := Nat.dvd_gcd ⟨a1, ha1⟩ h7b
    rw [hcop.gcd_eq_one] at hg
    exact absurd hg (by decide)
  have hQ1_mod49 : (Q1 : ZMod 49) = (b : ZMod 49) ^ 3 := by
    have h343 : 7 * Q1 = 7 * (b : ℤ) ^ 3 +
        343 * (-14406 * 243 ^ 2 * 117649 * (b : ℤ) ^ 2 * W ^ 2 +
          21609 * 243 ^ 4 * 117649 ^ 3 * (b : ℤ) * W ^ 4 -
          27 * 243 ^ 6 * 343 * 117649 ^ 5 * W ^ 6) := by
      rw [← hQ1, hQ_def, hW]; ring
    have h49 : Q1 - (b : ℤ) ^ 3 = 49 * (-14406 * 243 ^ 2 * 117649 * (b : ℤ) ^ 2 * W ^ 2 +
        21609 * 243 ^ 4 * 117649 ^ 3 * (b : ℤ) * W ^ 4 -
        27 * 243 ^ 6 * 343 * 117649 ^ 5 * W ^ 6) := by
      linarith only [h343]
    have h := congrArg (Int.cast (R := ZMod 49)) h49
    push_cast at h
    have h49z : (49 : ZMod 49) = 0 := by decide
    rw [h49z, zero_mul] at h
    linear_combination h
  have hn7Q1 : ¬ (7 : ℤ) ∣ Q1 := by
    intro h7Q1
    have h7b3 : (7 : ℤ) ∣ (b : ℤ) ^ 3 := by
      have h1 : (((Q1 - (b : ℤ) ^ 3 : ℤ) : ZMod 49)) = 0 := by push_cast; rw [hQ1_mod49]; ring
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (Q1 - (b : ℤ) ^ 3) 49).mp h1
      obtain ⟨j, hj⟩ := h7Q1
      exact ⟨j - 7 * k, by push_cast at hk; linarith only [hk, hj]⟩
    exact hn7b ((by decide : Nat.Prime 7).dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by simpa using h7b3)))
  have hcop_WQ1 : IsCoprime W Q1 := isCoprime_int_of_no_common_prime fun q hq hqW hqQ1 => by
    have hqw : (q : ℤ) ∣ w := hW ▸ dvd_mul_of_dvd_right hqW 117649
    have hqQ : (q : ℤ) ∣ Q := hQ1 ▸ dvd_mul_of_dvd_right hqQ1 7
    have hq7 : q = 7 := hq_common' q hq hqw hqQ
    subst hq7; exact hn7Q1 hqQ1
  obtain ⟨x, y, hW_x7, hQ1_y7⟩ := int_coprime_mul_eq_pow7 hcop_WQ1 hWQ1
  have hw_x : w = 117649 * x ^ 7 := by rw [hW, hW_x7]
  have hQ_y : Q = 7 * y ^ 7 := by rw [hQ1, hQ1_y7]
  have ha_xy : (a : ℤ) = 7 * x * y := by
    have hxy : x * y = (a1 : ℤ) := pow7_inj_int (by rw [mul_pow, ← hW_x7, ← hQ1_y7, hWQ1])
    have ha_z : (a : ℤ) = 7 * (a1 : ℤ) := by exact_mod_cast ha1
    rw [ha_z, ← hxy]; ring
  have hx0 : x ≠ 0 := fun h => hw0 (by rw [hw_x, h]; ring)
  have hcop_ux : IsCoprime u x := by
    obtain ⟨r1, r2, hr⟩ := hw_x ▸ huw
    exact ⟨r1, r2 * 117649 * x ^ 6, by linear_combination hr⟩
  have hcop_7xy : IsCoprime (7 * x) y := isCoprime_int_of_no_common_prime fun q hq hq7x hqy => by
    have hqQ1 : (q : ℤ) ∣ Q1 := hQ1_y7 ▸ dvd_pow hqy (by omega)
    have hq_int : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
    rcases hq_int.dvd_or_dvd hq7x with hq7 | hqx
    · have hq7_eq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp
        (Int.natCast_dvd_natCast.mp hq7)
      subst hq7_eq; exact hn7Q1 hqQ1
    · have hqW : (q : ℤ) ∣ W := hW_x7 ▸ dvd_pow hqx (by omega)
      have hqw : (q : ℤ) ∣ w := hW ▸ dvd_mul_of_dvd_right hqW 117649
      have hqQ : (q : ℤ) ∣ Q := hQ1 ▸ dvd_mul_of_dvd_right hqQ1 7
      have hq7 : q = 7 := hq_common' q hq hqw hqQ
      subst hq7; exact hn7Q1 hqQ1
  have hb_quad : (b : ℤ) = u ^ 2 - 28588707 * u * x ^ 7 + 817314167931849 * x ^ 14 := by
    rw [hb_eq', hw_x]; ring
  have hsextic : 7 * y ^ 7 = 7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * (28588707 * x ^ 7) ^ 2 +
      63 * (b : ℤ) * (28588707 * x ^ 7) ^ 4 - 27 * (28588707 * x ^ 7) ^ 6 := by
    rw [← hQ_y, hQ_def, hw_x]; ring
  obtain ⟨hy126, hb294, hu49⟩ :=
    p7_ram_mod126_and_49 hb6 hn7b hQ_odd hb_eq' h7w hw_x hQ_y hQ_def hQ1_mod49 hQ1_y7
  have hy_primes : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ y → q % 42 = 1 ∨ q % 42 = 41 := by
    intro q hq hqy
    have hqQ : (q : ℤ) ∣ Q := hQ_y ▸ dvd_mul_of_dvd_right (dvd_pow hqy (by omega)) 7
    have hq_ne7 : q ≠ 7 := by intro h7; subst h7; obtain ⟨k, hk⟩ := hqy; omega
    exact ram_prime_dvd_Q_mod_6p (by decide : Nat.Prime 7) (by omega) hcop hb_eq hQ hQ_odd
      h3_not_Q hq_common' hpow hq hqQ hq_ne7
  have hs_ne0 : 2 * u - 243 * w ≠ 0 := by
    intro hs0
    rw [hs0, zero_mul] at ht7
    omega
  by_cases hx_even : (2 : ℤ) ∣ x
  · exact p7_ram_even_x_case hH1 ha ⟨a1, ha1⟩ ht hcop htcop h3b h3t hbO hb294 hb_primes
      ha_xy hx0 hx_even hcop_ux hcop_7xy h3u hu49 hy126 hy_primes hnorm hb_quad hsextic
      hw_x hs_ne0 (fun hEa => (heven_lock hEa).2)
  · exact p7_ram_odd_x_case hH2 ha ⟨a1, ha1⟩ ht hcop htcop h3b h3t hb6 hb294 hb_primes
      ha_xy hx0 hx_even hcop_ux hcop_7xy h3u hu49 hy126 hy_primes hnorm hb_eq' hb_quad hsextic
      hw_x hs_ne0

private theorem p_ge11_ram_branch (hH3 : H3)
    {p a b t : ℕ} {u w : ℤ}
    (hp : p.Prime) (hp7 : 7 ≤ p) (hp_ne7 : p ≠ 7)
    (ha : 0 < a) (ht : 0 < t) (ht_ne : t ≠ 3 ^ (p - 1) * a ^ p)
    (hcop : a.Coprime b) (htcop : t.Coprime b) (h3b : ¬ 3 ∣ b) (h3t : ¬ 3 ∣ t)
    (hb6 : b % 6 = 1) (hbO : Odd b)
    (hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1)
    (h2adic : (Even a ∧ t % 4 = 2 ∧ 2 ^ p ∣ a ^ p ∧ 32 ∣ a ^ p) ∨ (Odd a ∧ Odd t))
    (huw : IsCoprime u w) (h3u : ¬ (3 : ℤ) ∣ u) (hw0 : w ≠ 0) (hw_dvd : w ∣ (a : ℤ) ^ p)
    (hb_eq : (b : ℤ) = u ^ 2 - 3 ^ (p - 2) * u * w + 3 ^ (2 * p - 4) * w ^ 2)
    (hpow : (⟨2 * u - 3 ^ (p - 2) * w, 3 ^ (p - 2) * w⟩ : Zsqrtd (-3)) ^ p =
      ⟨2 ^ (p - 1) * (t : ℤ), 2 ^ (p - 1) * (3 ^ (p - 2) * (a : ℤ) ^ p)⟩) :
    False := by
  have hp11 : 11 ≤ p := by
    have : p ≠ 8 := fun h => by subst h; exact absurd hp (by decide)
    have : p ≠ 9 := fun h => by subst h; exact absurd hp (by decide)
    have : p ≠ 10 := fun h => by subst h; exact absurd hp (by decide)
    omega
  have hnorm : 3 ^ (2 * p - 3) * (a : ℤ) ^ (2 * p) + (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ p :=
    ram_norm_eq hp7 hb_eq hpow
  obtain ⟨Q, hQ, hQ_odd, h3_not_Q, _, hq_common, heven_lock, hp_lift⟩ :=
    ram_cofactor_and_lifts hp hp7 ht hcop hb6 hbO h2adic h3u hw0 hw_dvd hb_eq hpow
  have hQ_pack : ∃ Q : ℤ, (a : ℤ) ^ p = w * Q ∧ Odd Q ∧ ¬ (3 : ℤ) ∣ Q ∧
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ w → (q : ℤ) ∣ Q → q = p) ∧
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ Q → q ≠ p → q % (6 * p) = 1 ∨ q % (6 * p) = 6 * p - 1) :=
    ⟨Q, hQ, hQ_odd, h3_not_Q, hq_common, fun q hq hqQ hqnep =>
      ram_prime_dvd_Q_mod_6p hp hp7 hcop hb_eq hQ hQ_odd h3_not_Q hq_common hpow hq hqQ hqnep⟩
  have heven11 : Even a → (2 ^ p : ℤ) ∣ w ∧ (2048 : ℤ) ∣ w ∧ b % 24 = 1 := by
    intro hEa
    obtain ⟨h2p, hb24⟩ := heven_lock hEa
    have h2048 : (2048 : ℤ) ∣ w :=
      dvd_trans (by rw [show (2048 : ℤ) = 2 ^ 11 by decide]; exact pow_dvd_pow 2 hp11) h2p
    exact ⟨h2p, h2048, hb24⟩
  have hb_big : 290565367 ≤ b := by
    have h4b : 4 * (b : ℤ) = (2 * u - 3 ^ (p - 2) * w) ^ 2 + 3 * (3 ^ (p - 2) * w) ^ 2 := by
      have h3sq : ((3 : ℤ) ^ (p - 2)) ^ 2 = (3 : ℤ) ^ (2 * p - 4) := by
        rw [← pow_mul, show (p - 2) * 2 = 2 * p - 4 by omega]
      rw [hb_eq, ← h3sq]; ring
    have hs_ne0 : 2 * u - 3 ^ (p - 2) * w ≠ 0 := by
      intro hs0
      obtain ⟨R, _, hR, _, _, _⟩ := z3_odd_pow_congr_im (2 * u - 3 ^ (p - 2) * w) (3 ^ (p - 2) * w) ((p - 1) / 2)
      have hp_odd : p = 2 * ((p - 1) / 2) + 1 := by
        have := hp.eq_two_or_odd.resolve_left (by omega); omega
      rw [← hp_odd, hpow] at hR
      dsimp only at hR
      rw [hs0, zero_mul] at hR
      have hpos : (0 : ℤ) < 2 ^ (p - 1) * (t : ℤ) :=
        mul_pos (pow_pos (by decide) _) (Int.natCast_pos.mpr ht)
      linarith only [hR, hpos]
    have hs_sq : (1 : ℤ) ≤ (2 * u - 3 ^ (p - 2) * w) ^ 2 := by
      have h1 : (1 : ℤ) ≤ ((2 * u - 3 ^ (p - 2) * w).natAbs : ℤ) ^ 2 := by
        have : 1 ≤ (2 * u - 3 ^ (p - 2) * w).natAbs := Int.natAbs_pos.mpr hs_ne0
        have : 1 ≤ (2 * u - 3 ^ (p - 2) * w).natAbs ^ 2 := by nlinarith only [this]
        exact_mod_cast this
      rwa [Int.natAbs_sq] at h1
    have hw_sq : (1 : ℤ) ≤ w ^ 2 := by
      have h1 : (1 : ℤ) ≤ (w.natAbs : ℤ) ^ 2 := by
        have : 1 ≤ w.natAbs := Int.natAbs_pos.mpr hw0
        have : 1 ≤ w.natAbs ^ 2 := by nlinarith only [this]
        exact_mod_cast this
      rwa [Int.natAbs_sq] at h1
    have h3p : (19683 : ℤ) ^ 2 ≤ ((3 : ℤ) ^ (p - 2)) ^ 2 := by
      have h1 : (19683 : ℤ) ≤ (3 : ℤ) ^ (p - 2) := by
        rw [show (19683 : ℤ) = (3 : ℤ) ^ 9 by decide]
        exact pow_le_pow_right₀ (by decide) (by omega)
      exact pow_le_pow_left₀ (by decide) h1 2
    have hv_sq : (19683 : ℤ) ^ 2 ≤ (3 ^ (p - 2) * w) ^ 2 := by
      rw [mul_pow]
      nlinarith only [h3p, hw_sq]
    have h4bz : 4 * (290565367 : ℤ) ≤ 4 * (b : ℤ) := by
      rw [h4b]; linarith only [hs_sq, hv_sq]
    have : (290565367 : ℤ) ≤ (b : ℤ) := by linarith only [h4bz]
    exact_mod_cast this
  exact hH3 p a b t u w hp hp11 ha hb_big ht ht_ne hcop htcop h3b h3t hb6 hbO hb_primes
    huw h3u hw0 hw_dvd hb_eq hnorm hQ_pack heven11 hp_lift hpow

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1.H2 := by
  intro hH1 hH2 hH3 p a b t u w hp hp7 ha _hb7 ht ht_ne hcop htcop h3b h3t hb6 hbO
    hb_primes h2adic huw h3u hw0 hw_dvd hb_eq hpow
  by_cases hp_eq7 : p = 7
  · subst hp_eq7
    exact p7_ram_branch hH1 hH2 ha ht hcop htcop h3b h3t hb6 hbO hb_primes h2adic huw h3u hw0
      hw_dvd hb_eq hpow
  · exact p_ge11_ram_branch hH3 hp hp7 hp_eq7 ha ht ht_ne hcop htcop h3b h3t hb6 hbO hb_primes
      h2adic huw h3u hw0 hw_dvd hb_eq hpow

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1_H2_R1
