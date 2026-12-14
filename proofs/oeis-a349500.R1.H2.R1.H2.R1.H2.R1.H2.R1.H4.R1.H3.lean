import OMAReductions.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Step oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3
-- Credit: @chinwas

/-!
# No odd harmonic number has the form `p^a q^b r` with `a, b ≥ 18`

Step `H3` of the reduction
`oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1`: if
`p, q, r` are distinct odd primes and `a, b ≥ 18`, then `n = p^a q^b r` is not harmonic, that is,
`σ(n) ∤ n τ(n)`. Other steps under the reduction `oeis-a349500.R1.H2.R1.H2.R1` cover
`p^a q^k r` for `k = 2, …, 17`; this step covers all larger exponents at once.

## Method

Write `A = σ(p^a)`, `B = σ(q^b)`, `T = τ(n) = 2 (a + 1)(b + 1)` and suppose
`A B (r + 1) H = p^a q^b r T` (`Ctx`), so `0 < H < T`. No computer search is used.

* The identity (`core`): with `X = p^(a+1)`, `Y = q^(b+1)` and
  `D = p q (r + 1) H - (p - 1)(q - 1) r T`, we have `X Y D = p q (X + Y - 1)(r + 1) H`. So `D ≥ 1`,
  and `X < Y` gives `X D < 2 p q (r + 1) H`. With `E = p q H - (p - 1)(q - 1) T`,
  `D = (r + 1) E + (p - 1)(q - 1) T`. If `E = 0` then `X Y = (X + Y - 1)(r + 1)`, odd against even;
  if `E ≥ 1` then `p^a < 2 q H`; if `E ≤ -1` then `r + 1 < (p - 1)(q - 1) T` (`key`).
* The bounds (`bounds`), for `X < Y`: `p^a < 2 p q² T²` and `q^b < 21 p² q³ T⁴`. If `E ≤ -1`, then
  `q^b < B` and `B ∣ p^a r T`. If `E ≥ 1` and `r ∤ B`, then `B ∣ p^a T`. If `E ≥ 1` and `r ∣ B`, write
  `B = r B₁`: `G = gcd(q^b, r + 1)` divides `(q - 1) B₁ - 1`, so `G² ≤ q^(b+1)`, while `q^b ∣ G A H`
  and `A < 3 q H`; hence `q^b ≤ 9 q³ T⁴` (`rB_bound`).
* The size (`size`): the fifteenth power of the first bound times the square of the second gives
  `p^(15 a - 19) q^(2 b - 36) < 2¹⁵ · 441 · T³⁸`, while `2¹⁵ · 441 · T³⁸ ≤ 3^(15 a - 19) 3^(2 b - 36)`
  for `a, b ≥ 18` (`numeric`, by induction from `(x + 20)³⁸ ≤ 9 (x + 19)³⁸`).
* `X ≠ Y` since `p ≠ q`, and the case `Y < X` is the same with `p` and `q` exchanged
  (`swap`, `elim`).
-/

namespace OreTail

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-! ## Geometric sums -/

/-- `gs x k = 1 + x + ⋯ + x ^ k`, in Horner form. -/
def gs (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => gs x k * x + 1

theorem gs_eq_sum (x : ℕ) : ∀ k, gs x k = ∑ i ∈ range (k + 1), x ^ i
  | 0 => by simp [gs]
  | k + 1 => by
    rw [gs, gs_eq_sum x k, Finset.sum_range_succ' _ (k + 1), Finset.sum_mul]
    simp [pow_succ]

theorem gs_geom (x : ℕ) (hx : 1 ≤ x) : ∀ k, (x - 1) * gs x k + 1 = x ^ (k + 1)
  | 0 => by
    show (x - 1) * 1 + 1 = x ^ (0 + 1)
    rw [mul_one, zero_add, pow_one]
    omega
  | k + 1 => by
    have ih := gs_geom x hx k
    obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
    rw [Nat.add_sub_cancel] at ih ⊢
    rw [gs, pow_succ, ← ih]
    ring

theorem gs_coprime (x : ℕ) : ∀ k, Nat.Coprime (gs x k) x
  | 0 => Nat.coprime_one_left x
  | k + 1 => (Nat.coprime_mul_right_add_left 1 x (gs x k)).2 (Nat.coprime_one_left x)

theorem pow_le_gs (x : ℕ) : ∀ k, x ^ k ≤ gs x k
  | 0 => by simp [gs]
  | k + 1 => by
    have h := Nat.mul_le_mul_right x (pow_le_gs x k)
    rw [gs, pow_succ]
    omega

theorem pow_lt_gs (x k : ℕ) (hk : 1 ≤ k) : x ^ k < gs x k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := Nat.mul_le_mul_right x (pow_le_gs x j)
  rw [gs, pow_succ]
  omega

theorem gs_lt_three_halves (p a : ℕ) (hp : 3 ≤ p) : 2 * gs p a < 3 * p ^ a := by
  have h := gs_geom p (by omega) a
  rw [pow_succ] at h
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 3 := ⟨p - 3, by omega⟩
  rw [show r + 3 - 1 = r + 2 by omega] at h
  by_contra hc
  have hc := not_lt.mp hc
  nlinarith [Nat.mul_le_mul_left (r + 2) hc, Nat.zero_le (r * (r + 3) ^ a)]

/-! ## Divisibility helpers -/

/-- If `g ∣ q + c` and `g ∣ m q A₁ + 1`, then `g ∣ m c A₁ - 1`. -/
theorem cong1 {g q c m A1 : ℕ} (hq : g ∣ q + c) (h : g ∣ m * (q * A1) + 1)
    (h1 : 1 ≤ m * c * A1) : g ∣ m * c * A1 - 1 := by
  have e : m * (q * A1) + 1 + (m * c * A1 - 1) = m * A1 * (q + c) := by
    have : m * (q * A1) + m * c * A1 = m * A1 * (q + c) := by ring
    omega
  exact (Nat.dvd_add_right h).1 (by rw [e]; exact Dvd.dvd.mul_left hq _)

/-- `D ∣ r + 1` and `D ∣ s - 1` (`s ≥ 2`) give `D² ≤ r s + 1`. -/
theorem sq_le {D r s : ℕ} (hs : 2 ≤ s) (h1 : D ∣ r + 1) (h2 : D ∣ s - 1) : D * D ≤ r * s + 1 := by
  obtain ⟨c, hc⟩ := h1
  obtain ⟨k, hk⟩ := h2
  have hs' : s = D * k + 1 := by omega
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · simp at hc
    · exact h
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · omega
    · exact h
  have e : r * s + 1 + D * k = D * (D * c * k + c) := by
    calc r * s + 1 + D * k = (r + 1) * (D * k + 1) := by rw [hs']; ring
      _ = D * c * (D * k + 1) := by rw [hc]
      _ = D * (D * c * k + c) := by ring
  have h3 : D + k ≤ D * c * k + c := by
    have h4 : D * k * 1 ≤ D * k * c := Nat.mul_le_mul_left (D * k) hc1
    nlinarith
  have h5 : D * (D + k) ≤ D * (D * c * k + c) := Nat.mul_le_mul_left D h3
  nlinarith

/-! ## The identity

Write `X = p^(a+1)`, `Y = q^(b+1)`, so `(p - 1) A = X - 1` and `(q - 1) B = Y - 1`. Multiplying
`A B (r + 1) H = p^a q^b r T` by `p q (p - 1)(q - 1)` gives `p q (r + 1) H (X - 1)(Y - 1) =
X Y (p - 1)(q - 1) r T`, that is, `X Y D = p q (r + 1) H (X + Y - 1)` with
`D = p q (r + 1) H - (p - 1)(q - 1) r T`. So `D ≥ 1`, and `X < Y` gives `X D < 2 p q (r + 1) H`.
With `E = p q H - (p - 1)(q - 1) T` we have `D = (r + 1) E + (p - 1)(q - 1) T`:
* `E = 0`: then `D = p q H` and `X Y = (X + Y - 1)(r + 1)`, odd against even;
* `E ≥ 1`: then `D > r + 1`, so `X < 2 p q H`, that is, `p^a < 2 q H`;
* `E ≤ -1`: then `D ≥ 1` forces `r + 1 < (p - 1)(q - 1) T`. -/

/-- The identity and the sign of `E`, over `ℤ`, with `P = p^a`, `Q = q^b` and `P p < Q q`. -/
theorem core {p q r H T A B P Q : ℤ} (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 0 < r) (hH : 0 < H)
    (hT : 0 < T) (hP : 1 ≤ P) (hQ : 1 ≤ Q) (zA : (p - 1) * A + 1 = P * p)
    (zB : (q - 1) * B + 1 = Q * q) (zN : P * Q * r * T = A * B * (r + 1) * H)
    (hXY : P * p < Q * q) (hr2 : ∃ m, r + 1 = 2 * m) (hodd : ∀ k, P * p * (Q * q) ≠ 2 * k) :
    P < 2 * q * (r + 1) * H ∧ (P < 2 * q * H ∨ r + 1 < (p - 1) * (q - 1) * T) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr1 : 0 < r + 1 := by linarith
  have hX : 0 < P * p := mul_pos (by linarith) hp0
  have hY : 0 < Q * q := mul_pos (by linarith) hq0
  have hpq1 : 0 < (p - 1) * (q - 1) * T := mul_pos (mul_pos (by linarith) (by linarith)) hT
  have hK : 0 < p * q * (r + 1) * H := mul_pos (mul_pos (mul_pos hp0 hq0) hr1) hH
  have iden : P * p * (Q * q) * (p * q * (r + 1) * H - (p - 1) * (q - 1) * r * T) =
      p * q * (r + 1) * H * (P * p + Q * q - 1) := by
    linear_combination (-(p * q * (r + 1) * H * (q - 1) * B)) * zA
      + (-(p * q * (r + 1) * H * (P * p - 1))) * zB + (-(p * q * (p - 1) * (q - 1))) * zN
  obtain ⟨D, hDdef⟩ : ∃ D, p * q * (r + 1) * H - (p - 1) * (q - 1) * r * T = D := ⟨_, rfl⟩
  rw [hDdef] at iden
  have hD : 1 ≤ D := by
    by_contra hc
    have h1 : P * p * (Q * q) * D ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt (mul_pos hX hY)) (by linarith)
    have h2 : 0 < p * q * (r + 1) * H * (P * p + Q * q - 1) := mul_pos hK (by linarith)
    linarith
  have hXD : P * p * D < 2 * (p * q * (r + 1) * H) := by
    have h1 : Q * q * (P * p * D) < Q * q * (2 * (p * q * (r + 1) * H)) := by
      calc Q * q * (P * p * D) = p * q * (r + 1) * H * (P * p + Q * q - 1) := by
            linear_combination iden
        _ < p * q * (r + 1) * H * (2 * (Q * q)) := mul_lt_mul_of_pos_left (by linarith) hK
        _ = Q * q * (2 * (p * q * (r + 1) * H)) := by ring
    exact lt_of_mul_lt_mul_left h1 (le_of_lt hY)
  have c1 : P < 2 * q * (r + 1) * H := by
    have h1 : P * p * 1 ≤ P * p * D := mul_le_mul_of_nonneg_left hD (le_of_lt hX)
    have h2 : P * p < 2 * q * (r + 1) * H * p := by linarith
    exact lt_of_mul_lt_mul_right h2 (le_of_lt hp0)
  refine ⟨c1, ?_⟩
  rcases lt_trichotomy (p * q * H) ((p - 1) * (q - 1) * T) with h | h | h
  · right
    have h1 : p * q * H + 1 ≤ (p - 1) * (q - 1) * T := by linarith
    have h2 : (r + 1) * (p * q * H + 1) ≤ (r + 1) * ((p - 1) * (q - 1) * T) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hr1)
    rw [← hDdef] at hD
    linarith
  · exfalso
    have e1 : D = p * q * H := by rw [← hDdef]; linear_combination r * h
    have hpqH : 0 < p * q * H := mul_pos (mul_pos hp0 hq0) hH
    have e2 : p * q * H * (P * p * (Q * q)) = p * q * H * ((P * p + Q * q - 1) * (r + 1)) := by
      linear_combination iden - P * p * (Q * q) * e1
    have e3 := mul_left_cancel₀ (ne_of_gt hpqH) e2
    obtain ⟨m, hm⟩ := hr2
    exact hodd ((P * p + Q * q - 1) * m) (by rw [e3, hm]; ring)
  · left
    have h1 : (p - 1) * (q - 1) * T + 1 ≤ p * q * H := by linarith
    have h2 : (r + 1) * ((p - 1) * (q - 1) * T + 1) ≤ (r + 1) * (p * q * H) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hr1)
    have h3 : r + 1 < D := by rw [← hDdef]; linarith
    have h4 : P * p * (r + 1) < P * p * D := mul_lt_mul_of_pos_left h3 hX
    have h5 : P * (p * (r + 1)) < 2 * q * H * (p * (r + 1)) := by linarith
    exact lt_of_mul_lt_mul_right h5 (le_of_lt (mul_pos hp0 hr1))

/-! ## Size

`p^a < 2 p q² T²` and `q^b < 21 p² q³ T⁴` with `a, b ≥ 18` and `T = 2 (a + 1)(b + 1)` are
incompatible: the fifteenth power of the first times the square of the second gives
`p^(15 a - 19) q^(2 b - 36) < 2¹⁵ · 441 · T³⁸`, against `2¹⁵ · 441 · T³⁸ ≤ 3^(15 a - 19 + 2 b - 36)`
(`numeric`, from `(x + 20)³⁸ ≤ 9 (x + 19)³⁸`). -/

theorem step38 (x : ℕ) : (x + 20) ^ 38 ≤ 9 * (x + 19) ^ 38 := by
  have h1 : (19 * (x + 20)) ^ 38 ≤ (20 * (x + 19)) ^ 38 := Nat.pow_le_pow_left (by omega) 38
  have h2 : (20 : ℕ) ^ 38 ≤ 9 * 19 ^ 38 := by norm_num
  rw [mul_pow, mul_pow] at h1
  have h3 : 19 ^ 38 * (x + 20) ^ 38 ≤ 19 ^ 38 * (9 * (x + 19) ^ 38) := by
    calc 19 ^ 38 * (x + 20) ^ 38 ≤ 20 ^ 38 * (x + 19) ^ 38 := h1
      _ ≤ 9 * 19 ^ 38 * (x + 19) ^ 38 := Nat.mul_le_mul_right _ h2
      _ = 19 ^ 38 * (9 * (x + 19) ^ 38) := by rw [Nat.mul_comm 9 (19 ^ 38), Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_left h3 (by norm_num)

theorem grow : ∀ x : ℕ, (x + 19) ^ 38 ≤ 19 ^ 38 * 9 ^ x
  | 0 => by norm_num
  | n + 1 => by
    have ih := grow n
    calc (n + 1 + 19) ^ 38 = (n + 20) ^ 38 := by rw [show n + 1 + 19 = n + 20 by omega]
      _ ≤ 9 * (n + 19) ^ 38 := step38 n
      _ ≤ 9 * (19 ^ 38 * 9 ^ n) := Nat.mul_le_mul_left _ ih
      _ = 19 ^ 38 * 9 ^ (n + 1) := by rw [pow_succ]; ring

theorem numeric (x y : ℕ) :
    2 ^ 15 * 441 * (2 * (x + 18 + 1) * (y + 18 + 1)) ^ 38 ≤ 3 ^ 251 * (3 ^ 15) ^ x * (3 ^ 2) ^ y := by
  have hx := grow x
  have hy := grow y
  have h9x : 9 ^ x ≤ (3 ^ 15) ^ x := Nat.pow_le_pow_left (by norm_num) x
  have h9y : 9 ^ y ≤ (3 ^ 2) ^ y := Nat.pow_le_pow_left (by norm_num) y
  have hc : 2 ^ 15 * 441 * 2 ^ 38 * (19 ^ 38 * 19 ^ 38) ≤ 3 ^ 251 := by norm_num
  rw [show x + 18 + 1 = x + 19 by omega, show y + 18 + 1 = y + 19 by omega, mul_pow, mul_pow]
  calc 2 ^ 15 * 441 * (2 ^ 38 * (x + 19) ^ 38 * (y + 19) ^ 38)
      ≤ 2 ^ 15 * 441 * (2 ^ 38 * (19 ^ 38 * 9 ^ x) * (19 ^ 38 * 9 ^ y)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) hy)
    _ = 2 ^ 15 * 441 * 2 ^ 38 * (19 ^ 38 * 19 ^ 38) * 9 ^ x * 9 ^ y := by ring
    _ ≤ 3 ^ 251 * (3 ^ 15) ^ x * (3 ^ 2) ^ y := Nat.mul_le_mul (Nat.mul_le_mul hc h9x) h9y

theorem size {p q a b : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (ha : 18 ≤ a) (hb : 18 ≤ b)
    (h1 : p ^ a < 2 * p * q ^ 2 * (2 * (a + 1) * (b + 1)) ^ 2)
    (h2 : q ^ b < 21 * p ^ 2 * q ^ 3 * (2 * (a + 1) * (b + 1)) ^ 4) : False := by
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 18 := ⟨a - 18, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = y + 18 := ⟨b - 18, by omega⟩
  have num := numeric x y
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * (x + 18 + 1) * (y + 18 + 1) := ⟨_, rfl⟩
  rw [← hT] at h1 h2 num
  have e1 : p ^ (x + 17) < 2 * q ^ 2 * T ^ 2 := by
    have h : p ^ (x + 17) * p < 2 * q ^ 2 * T ^ 2 * p := by
      calc p ^ (x + 17) * p = p ^ (x + 18) := by ring
        _ < 2 * p * q ^ 2 * T ^ 2 := h1
        _ = 2 * q ^ 2 * T ^ 2 * p := by ring
    exact Nat.lt_of_mul_lt_mul_right h
  have e2 : q ^ (y + 15) < 21 * p ^ 2 * T ^ 4 := by
    have h : q ^ (y + 15) * q ^ 3 < 21 * p ^ 2 * T ^ 4 * q ^ 3 := by
      calc q ^ (y + 15) * q ^ 3 = q ^ (y + 18) := by ring
        _ < 21 * p ^ 2 * q ^ 3 * T ^ 4 := h2
        _ = 21 * p ^ 2 * T ^ 4 * q ^ 3 := by ring
    exact Nat.lt_of_mul_lt_mul_right h
  have f := Nat.mul_lt_mul'' (Nat.pow_lt_pow_left e1 (by norm_num : (15 : ℕ) ≠ 0))
    (Nat.pow_lt_pow_left e2 (by norm_num : (2 : ℕ) ≠ 0))
  have g : p ^ 251 * (p ^ 15) ^ x * (q ^ 2) ^ y * (p ^ 4 * q ^ 30) <
      2 ^ 15 * 441 * T ^ 38 * (p ^ 4 * q ^ 30) := by
    calc p ^ 251 * (p ^ 15) ^ x * (q ^ 2) ^ y * (p ^ 4 * q ^ 30)
        = (p ^ (x + 17)) ^ 15 * (q ^ (y + 15)) ^ 2 := by ring
      _ < (2 * q ^ 2 * T ^ 2) ^ 15 * (21 * p ^ 2 * T ^ 4) ^ 2 := f
      _ = 2 ^ 15 * 441 * T ^ 38 * (p ^ 4 * q ^ 30) := by ring
  have g2 := Nat.lt_of_mul_lt_mul_right g
  have l : 3 ^ 251 * (3 ^ 15) ^ x * (3 ^ 2) ^ y ≤ p ^ 251 * (p ^ 15) ^ x * (q ^ 2) ^ y :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hp 251)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left hp 15) x))
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left hq 2) y)
  exact absurd (lt_of_lt_of_le g2 (le_trans num l)) (lt_irrefl _)

/-! ## The setting -/

/-- `p^a q^b r` (odd, distinct primes, `a, b ≥ 18`) with `A B (r + 1) H = p^a q^b r T`. -/
structure Ctx (p q r a b T A B H : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  hr : r.Prime
  hpq : p ≠ q
  hpr : p ≠ r
  hqr : q ≠ r
  hpo : p % 2 = 1
  hqo : q % 2 = 1
  hro : r % 2 = 1
  ha : 18 ≤ a
  hb : 18 ≤ b
  hT : T = 2 * (a + 1) * (b + 1)
  hA : A = gs p a
  hB : B = gs q b
  hN : p ^ a * q ^ b * r * T = A * B * (r + 1) * H

namespace Ctx

variable {p q r a b T A B H : ℕ} (c : Ctx p q r a b T A B H)
include c

theorem p3 : 3 ≤ p := by have := c.hp.two_le; have := c.hpo; omega
theorem q3 : 3 ≤ q := by have := c.hq.two_le; have := c.hqo; omega
theorem Tpos : 0 < T := by rw [c.hT]; positivity

theorem geomA : (p - 1) * A + 1 = p ^ (a + 1) := by
  rw [c.hA]; exact gs_geom p (by have := c.p3; omega) a
theorem geomB : (q - 1) * B + 1 = q ^ (b + 1) := by
  rw [c.hB]; exact gs_geom q (by have := c.q3; omega) b
theorem Alt : p ^ a < A := by rw [c.hA]; exact pow_lt_gs p a (by have := c.ha; omega)
theorem Blt : q ^ b < B := by rw [c.hB]; exact pow_lt_gs q b (by have := c.hb; omega)
theorem Apos : 0 < A := lt_of_le_of_lt (Nat.zero_le _) c.Alt
theorem Bpos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) c.Blt
theorem A32 : 2 * A < 3 * p ^ a := by rw [c.hA]; exact gs_lt_three_halves p a c.p3
theorem qbB : Nat.Coprime (q ^ b) B := by
  rw [c.hB]; exact Nat.Coprime.pow_left b (gs_coprime q b).symm

theorem Hpos : 0 < H := by
  rcases Nat.eq_zero_or_pos H with h | h
  · exfalso
    have e := c.hN
    rw [h, mul_zero] at e
    have : 0 < p ^ a * q ^ b * r * T := by
      have := c.hp.pos; have := c.hq.pos; have := c.hr.pos; have := c.Tpos; positivity
    omega
  · exact h

theorem HT : H < T := by
  by_contra hc
  have hc := not_lt.1 hc
  have h1 : p ^ a * q ^ b * r < A * B * (r + 1) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' c.Alt c.Blt) (by omega)
  have h2 := Nat.mul_lt_mul_of_pos_right h1 c.Tpos
  have h3 : A * B * (r + 1) * T ≤ A * B * (r + 1) * H := Nat.mul_le_mul_left _ hc
  have := c.hN
  omega

/-- `B ∣ p^a r T`. -/
theorem B_dvd : B ∣ p ^ a * r * T := by
  refine c.qbB.symm.dvd_of_dvd_mul_left (⟨A * (r + 1) * H, ?_⟩ : B ∣ q ^ b * (p ^ a * r * T))
  rw [show q ^ b * (p ^ a * r * T) = p ^ a * q ^ b * r * T by ring, c.hN]
  ring

/-- `q^b ∣ (r + 1) A H`. -/
theorem qb_dvd : q ^ b ∣ (r + 1) * (A * H) := by
  refine c.qbB.dvd_of_dvd_mul_left (⟨p ^ a * r * T, ?_⟩ : q ^ b ∣ B * ((r + 1) * (A * H)))
  rw [show B * ((r + 1) * (A * H)) = A * B * (r + 1) * H by ring, ← c.hN]
  ring

/-- The setting is symmetric in `(p, a, A)` and `(q, b, B)`. -/
theorem swap : Ctx q p r b a T B A H :=
  ⟨c.hq, c.hp, c.hr, c.hpq.symm, c.hqr, c.hpr, c.hqo, c.hpo, c.hro, c.hb, c.ha,
    by rw [c.hT]; ring, c.hB, c.hA,
    by rw [show q ^ b * p ^ a * r * T = p ^ a * q ^ b * r * T by ring, c.hN]; ring⟩

/-- `p^(a+1) < q^(b+1)`: `p^a < 2 q (r + 1) H`, and `p^a < 2 q H` or `r + 1 < (p - 1)(q - 1) T`
(`core`). -/
theorem key (hXY : p ^ (a + 1) < q ^ (b + 1)) :
    p ^ a < 2 * q * (r + 1) * H ∧ (p ^ a < 2 * q * H ∨ r + 1 < (p - 1) * (q - 1) * T) := by
  have hp3 := c.p3
  have hq3 := c.q3
  have gA := c.geomA
  have gB := c.geomB
  rw [pow_succ p a] at gA hXY
  rw [pow_succ q b] at gB hXY
  have zA : ((p : ℤ) - 1) * A + 1 = (p : ℤ) ^ a * p := by
    have h : (((p - 1) * A + 1 : ℕ) : ℤ) = ((p ^ a * p : ℕ) : ℤ) := by rw [gA]
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at h
    exact h
  have zB : ((q : ℤ) - 1) * B + 1 = (q : ℤ) ^ b * q := by
    have h : (((q - 1) * B + 1 : ℕ) : ℤ) = ((q ^ b * q : ℕ) : ℤ) := by rw [gB]
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at h
    exact h
  have zN : (p : ℤ) ^ a * (q : ℤ) ^ b * r * T = A * B * (r + 1) * H := by exact_mod_cast c.hN
  have zXY : (p : ℤ) ^ a * p < (q : ℤ) ^ b * q := by exact_mod_cast hXY
  have hodd : ∀ k : ℤ, (p : ℤ) ^ a * p * ((q : ℤ) ^ b * q) ≠ 2 * k := by
    intro k hk
    have op : Odd (p : ℤ) := Int.odd_iff.2 (by have := c.hpo; omega)
    have oq : Odd (q : ℤ) := Int.odd_iff.2 (by have := c.hqo; omega)
    have h3 : Odd ((p : ℤ) ^ a * p * ((q : ℤ) ^ b * q)) := (op.pow.mul op).mul (oq.pow.mul oq)
    obtain ⟨j, hj⟩ := h3
    omega
  have hr2 : ∃ m : ℤ, (r : ℤ) + 1 = 2 * m := ⟨((r : ℤ) + 1) / 2, by have := c.hro; omega⟩
  obtain ⟨k1, k2⟩ := core (p := p) (q := q) (r := r) (H := H) (T := T) (A := A) (B := B)
    (P := (p : ℤ) ^ a) (Q := (q : ℤ) ^ b) (by exact_mod_cast hp3) (by exact_mod_cast hq3)
    (by exact_mod_cast c.hr.pos) (by exact_mod_cast c.Hpos) (by exact_mod_cast c.Tpos)
    (by exact_mod_cast Nat.one_le_pow a p c.hp.pos)
    (by exact_mod_cast Nat.one_le_pow b q c.hq.pos) zA zB zN zXY hr2 hodd
  refine ⟨by exact_mod_cast k1, ?_⟩
  rcases k2 with k2 | k2
  · left
    exact_mod_cast k2
  · right
    have h : ((r + 1 : ℕ) : ℤ) < (((p - 1) * (q - 1) * T : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ q)]
      exact k2
    exact_mod_cast h

/-- `p^a < 2 q H` and `r ∣ B`: `q^b ≤ 9 q³ T⁴`. Write `B = r B₁` and `G = gcd(q^b, r + 1)`. Then
`G ∣ (q - 1) B₁ - 1` (`cong1`), so `G² ≤ r (q - 1) B₁ + 1 = q^(b+1)` (`sq_le`), while
`q^b ∣ G A H` and `A < 3 q H`. -/
theorem rB_bound (hP : p ^ a < 2 * q * H) (hrB : r ∣ B) : q ^ b ≤ 9 * q ^ 3 * T ^ 4 := by
  obtain ⟨B1, hB1⟩ := hrB
  have hq3 := c.q3
  have hB10 : 1 ≤ B1 := by
    rcases Nat.eq_zero_or_pos B1 with h | h
    · have := c.Bpos; rw [hB1, h, mul_zero] at this; omega
    · exact h
  have hs : 2 ≤ (q - 1) * B1 :=
    le_trans (by omega : 2 ≤ (q - 1) * 1) (Nat.mul_le_mul_left _ hB10)
  have hGd : Nat.gcd (q ^ b) (r + 1) ∣ (q - 1) * (r * B1) + 1 := by
    rw [← hB1, c.geomB]
    exact (Nat.gcd_dvd_left _ _).trans (pow_dvd_pow q (Nat.le_succ b))
  have h2 := cong1 (g := Nat.gcd (q ^ b) (r + 1)) (q := r) (c := 1) (m := q - 1) (A1 := B1)
    (Nat.gcd_dvd_right _ _) hGd (by rw [mul_one]; omega)
  rw [mul_one] at h2
  have h3 := sq_le hs (Nat.gcd_dvd_right (q ^ b) (r + 1)) h2
  obtain ⟨G, hG⟩ : ∃ G, G = Nat.gcd (q ^ b) (r + 1) := ⟨_, rfl⟩
  rw [← hG] at h3
  have hGG : G * G ≤ q * q ^ b := by
    calc G * G ≤ r * ((q - 1) * B1) + 1 := h3
      _ = (q - 1) * (r * B1) + 1 := by ring
      _ = q ^ (b + 1) := by rw [← hB1]; exact c.geomB
      _ = q * q ^ b := by ring
  have hdvd : q ^ b ∣ G * (A * H) := by rw [hG]; exact Nat.dvd_gcd_mul_iff_dvd_mul.2 c.qb_dvd
  have hG0 : 0 < G := by rw [hG]; exact Nat.gcd_pos_of_pos_left _ (pow_pos c.hq.pos b)
  have hle : q ^ b ≤ G * (A * H) :=
    Nat.le_of_dvd (Nat.mul_pos hG0 (Nat.mul_pos c.Apos c.Hpos)) hdvd
  have hA3 : A ≤ 3 * q * H := by have := c.A32; linarith
  have hAH : A * H ≤ 3 * q * (T * T) := by
    calc A * H ≤ 3 * q * H * H := Nat.mul_le_mul_right _ hA3
      _ = 3 * q * (H * H) := by ring
      _ ≤ 3 * q * (T * T) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (le_of_lt c.HT) (le_of_lt c.HT))
  have hQ : q ^ b ≤ G * (3 * q * (T * T)) := le_trans hle (Nat.mul_le_mul_left _ hAH)
  have hsq : q ^ b * q ^ b ≤ q ^ b * (q * (3 * q * (T * T)) * (3 * q * (T * T))) := by
    calc q ^ b * q ^ b ≤ (G * (3 * q * (T * T))) * (G * (3 * q * (T * T))) :=
          Nat.mul_le_mul hQ hQ
      _ = G * G * ((3 * q * (T * T)) * (3 * q * (T * T))) := by ring
      _ ≤ q * q ^ b * ((3 * q * (T * T)) * (3 * q * (T * T))) := Nat.mul_le_mul_right _ hGG
      _ = q ^ b * (q * (3 * q * (T * T)) * (3 * q * (T * T))) := by ring
  calc q ^ b ≤ q * (3 * q * (T * T)) * (3 * q * (T * T)) :=
        Nat.le_of_mul_le_mul_left hsq (pow_pos c.hq.pos b)
    _ = 9 * q ^ 3 * T ^ 4 := by ring

/-- `p^(a+1) < q^(b+1)` gives `p^a < 2 p q² T²` and `q^b < 21 p² q³ T⁴`. -/
theorem bounds (hXY : p ^ (a + 1) < q ^ (b + 1)) :
    p ^ a < 2 * p * q ^ 2 * T ^ 2 ∧ q ^ b < 21 * p ^ 2 * q ^ 3 * T ^ 4 := by
  obtain ⟨k1, k2⟩ := c.key hXY
  have hp0 : 0 < p := c.hp.pos
  have hq0 : 0 < q := c.hq.pos
  have hT0 := c.Tpos
  have hHT := c.HT
  have hpqT : 0 < p * q * T := Nat.mul_pos (Nat.mul_pos hp0 hq0) hT0
  have hpos : 0 < p ^ 2 * q ^ 3 * T ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp0 2) (pow_pos hq0 3)) (pow_pos hT0 4)
  rcases k2 with k2 | k2
  · -- `E ≥ 1`: `p^a < 2 q H < 2 q T`
    have hA1 : p ^ a < 2 * q * T := lt_of_lt_of_le k2 (Nat.mul_le_mul_left _ (le_of_lt hHT))
    refine ⟨?_, ?_⟩
    · calc p ^ a < 2 * q * T := hA1
        _ = 2 * q * T * 1 := by ring
        _ ≤ 2 * q * T * (p * q * T) := Nat.mul_le_mul_left _ hpqT
        _ = 2 * p * q ^ 2 * T ^ 2 := by ring
    · by_cases hrB : r ∣ B
      · have h9 := c.rB_bound k2 hrB
        have hp9 : 9 ≤ p ^ 2 := by
          calc 9 = 3 ^ 2 := by norm_num
            _ ≤ p ^ 2 := Nat.pow_le_pow_left c.p3 2
        calc q ^ b ≤ 9 * q ^ 3 * T ^ 4 := h9
          _ < 21 * p ^ 2 * q ^ 3 * T ^ 4 := by nlinarith
      · have cop : Nat.Coprime B r := ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrB).symm
        have hBd : B ∣ p ^ a * T :=
          cop.dvd_of_dvd_mul_right (by rw [show p ^ a * T * r = p ^ a * r * T by ring]; exact c.B_dvd)
        calc q ^ b < B := c.Blt
          _ ≤ p ^ a * T := Nat.le_of_dvd (Nat.mul_pos (pow_pos hp0 a) hT0) hBd
          _ ≤ 2 * q * T * T := Nat.mul_le_mul_right _ (le_of_lt hA1)
          _ = 2 * q * T * T * 1 := by ring
          _ ≤ 2 * q * T * T * ((p * q * T) * (p * q * T)) :=
            Nat.mul_le_mul_left _ (Nat.mul_pos hpqT hpqT)
          _ = 2 * (p ^ 2 * q ^ 3 * T ^ 4) := by ring
          _ ≤ 21 * p ^ 2 * q ^ 3 * T ^ 4 := by nlinarith
  · -- `E ≤ -1`: `r + 1 < (p - 1)(q - 1) T ≤ p q T`
    have hr1 : r + 1 ≤ p * q * T :=
      le_trans (le_of_lt k2)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le q 1)))
    have hpa : p ^ a < 2 * q * (p * q * T) * T :=
      lt_of_lt_of_le k1 (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr1) (le_of_lt hHT))
    refine ⟨lt_of_lt_of_le hpa (le_of_eq (by ring)), ?_⟩
    calc q ^ b < B := c.Blt
      _ ≤ p ^ a * r * T :=
        Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (pow_pos hp0 a) c.hr.pos) hT0) c.B_dvd
      _ ≤ (2 * q * (p * q * T) * T) * (p * q * T) * T :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_of_lt hpa) (by omega))
      _ = 2 * (p ^ 2 * q ^ 3 * T ^ 4) := by ring
      _ < 21 * p ^ 2 * q ^ 3 * T ^ 4 := by nlinarith

theorem lt_case (hXY : p ^ (a + 1) < q ^ (b + 1)) : False := by
  obtain ⟨h1, h2⟩ := c.bounds hXY
  rw [c.hT] at h1 h2
  exact size c.p3 c.q3 c.ha c.hb h1 h2

/-- `p^(a+1) ≠ q^(b+1)`, so one of the two cases of `lt_case` applies. -/
theorem elim : False := by
  rcases lt_trichotomy (p ^ (a + 1)) (q ^ (b + 1)) with h | h | h
  · exact c.lt_case h
  · have h' : p ∣ q ^ (b + 1) := by rw [← h]; exact dvd_pow_self p (by omega)
    exact c.hpq ((Nat.prime_dvd_prime_iff_eq c.hp c.hq).1 (c.hp.dvd_of_dvd_pow h'))
  · exact c.swap.lt_case h

end Ctx

/-! ## From `σ(n) ∣ n τ(n)` to the setting -/

theorem harmonic_dvd {p q r a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hn : OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ b * r)) :
    gs p a * gs q b * (r + 1) ∣ p ^ a * q ^ b * r * (2 * (a + 1) * (b + 1)) := by
  have hdvd : σ 1 (p ^ a * q ^ b * r) ∣ p ^ a * q ^ b * r * σ 0 (p ^ a * q ^ b * r) := by
    have h' := hn.2
    rwa [← sigma_one_apply, ← sigma_zero_apply] at h'
  have c1 : Nat.Coprime (p ^ a) (q ^ b) := Nat.Coprime.pow a b ((Nat.coprime_primes hp hq).2 hpq)
  have c2 : Nat.Coprime (p ^ a * q ^ b) r :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a ((Nat.coprime_primes hp hr).2 hpr))
      (Nat.Coprime.pow_left b ((Nat.coprime_primes hq hr).2 hqr))
  have s1 : ∀ x : ℕ, x.Prime → σ 1 x = x + 1 := fun x hx => by
    have := sigma_one_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    rw [this, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]
  have s0 : ∀ x : ℕ, x.Prime → σ 0 x = 2 := fun x hx => by
    have := sigma_zero_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    exact this
  rw [isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    sigma_one_apply_prime_pow hp, ← gs_eq_sum, sigma_one_apply_prime_pow hq, ← gs_eq_sum,
    sigma_zero_apply_prime_pow hp, sigma_zero_apply_prime_pow hq, s1 r hr, s0 r hr] at hdvd
  rw [show p ^ a * q ^ b * r * (2 * (a + 1) * (b + 1)) = p ^ a * q ^ b * r * ((a + 1) * (b + 1) * 2)
    by ring]
  exact hdvd

/-- The step: no odd `p^a q^b r` (distinct primes, `a, b ≥ 18`) is harmonic. -/
theorem step_H2 : ∀ p q r a b : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    18 ≤ a → 18 ≤ b → Odd (p ^ a * q ^ b * r) →
      ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ b * r) := by
  intro p q r a b hp hq hr hpq hpr hqr ha hb hodd hn
  obtain ⟨H, hH⟩ := harmonic_dvd hp hq hr hpq hpr hqr hn
  have hpodd : p % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat ((dvd_pow_self p (by omega)).mul_right (q ^ b) |>.mul_right r))
  have hqodd : q % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat (((dvd_pow_self q (by omega)).mul_left (p ^ a)).mul_right r))
  have hrodd : r % 2 = 1 := Nat.odd_iff.1 (hodd.of_dvd_nat (Dvd.intro_left _ rfl))
  exact (Ctx.mk hp hq hr hpq hpr hqr hpodd hqodd hrodd ha hb rfl rfl rfl hH).elim

end OreTail

theorem OMA.solution : OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := OreTail.step_H2
