import OMAReductions.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Step oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2
-- Credit: @chinwas

/-!
# No odd harmonic number has the form `p^a q¹³ r`

Step `H2` of the reduction
`oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1`: if
`p, q, r` are distinct odd primes and `a ≥ 13`, then `n = p^a q¹³ r` is not harmonic, that is,
`σ(n) ∤ n τ(n)`.

## Method

Write `A = σ(p^a) = 1 + p + ⋯ + p^a`, `B = σ(q¹³) = (q + 1) Φ₇(q) Φ₁₄(q)` with
`Φ₇(q) = q⁶ + q⁵ + ⋯ + 1` and `Φ₁₄(q) = q⁶ - q⁵ + ⋯ + 1`, `C = r + 1` and `T = τ(n) = 28(a + 1)`, and
suppose `A B C H = p^a q¹³ r T` (`Ctx`). Then `0 < H < T`, and a prime above `T` is prime to `H`
and to `T`. No prime equals `T`, so each of `p, q, r` is below or above `T`; `Ctx.elim` treats the
cases. No prime divides both `q + 1` and `Φ₇(q)` (`QF`), no odd prime divides both `Φ₇(q)` and
`Φ₁₄(q)` (`FE`), a prime dividing `q + 1` and `Φ₁₄(q)` is `7` (`QE`), `49` divides neither
`Φ₇(q)` nor `Φ₁₄(q)`, and a prime other than `7` dividing `Φ₇(q) Φ₁₄(q) = Φ₇(q²)` is `1` modulo `7`
(`p_mod7`).

* `q > T` (`cfg_qb`): `q + 1`, `Φ₇(q)` and `Φ₁₄(q)` exceed `T` and divide `p^a r T`, so each is
  divisible by `p` or `r`. The prime dividing `Φ₇(q)` divides neither of the others, so the other
  prime divides `q + 1` and `Φ₁₄(q)` and is `7`; then `Φ₁₄(q) ≤ 7 T < 7 q < Φ₁₄(q)` (`qb_core`).
* `p > T > q`:
  * `r < T`: `p^a ∣ B < T¹³ < p¹³` (`cfg_bss`).
  * `r > T`, `r ∣ A`: `gcd(p^a, B)` divides `Φ₇(q)` or `Φ₁₄(q)`, so it is at most `p⁵`, and
    `p^a ≤ p gcd(p^a, B)² H² < p¹³` (`pa_le_G`, `bsb_rA`).
  * `r > T`, `r ∣ B`: `A ∣ q¹³ T < p¹⁴` forces `a = 13` and `p ≤ 617`, and `σ(p¹³) ∤ 392 q¹³`
    (`ok13ii_true`).
* `p, q < T` (`cfg_pq`):
  * `r ∣ A` (`pq_rA`): `p^a ≤ p G² H²` with `G = gcd(p^a, B)`. If `p ∤ Φ₇(q) Φ₁₄(q)`, then
    `G ∣ q + 1` and `p^a < p T⁴`. Otherwise `p = 7` or `p ≡ 1 (mod 14)`, `G < T⁶` and
    `p^a < p T¹⁴`. The kernel runs over the odd `q < T` (`okPQ`): `A / gcd(A, q¹³ T)` is `r` or `1`;
    in the second case `r < T`.
  * `r ∤ A` (`pq_rB`): `A ∣ q¹³ T`, so `p^a < T¹⁴` and `A / gcd(A, T) = q^α` with `1 ≤ α ≤ 13`
    (`M_pow`); the kernel extracts `q`, then `r = B / gcd(B, p^a T)` if `r > T`, and every `r < T`
    is tried.

The searches together cover `13 ≤ a ≤ 101` (`srch`). Roots in the kernel use Newton's method
(`iroot`) and every result is checked (`rootOK`).
-/
namespace OreQ13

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

/-- Removing a factor with a gcd: `y u / gcd(y u, K) = y` when `u ∣ K` and `y` is prime to `K`. -/
theorem div_gcd_of {x y u K : ℕ} (hx : x = y * u) (hu : u ∣ K) (hy : Nat.Coprime y K)
    (hu0 : 0 < u) : x / Nat.gcd x K = y := by
  rw [hx, Nat.Coprime.gcd_mul_left_cancel u hy, Nat.gcd_eq_left hu, Nat.mul_div_cancel y hu0]

/-- `x ∣ y K` gives `x / gcd(x, K) ∣ y`. -/
theorem div_gcd_dvd {x y K : ℕ} (hx : 0 < x) (h : x ∣ y * K) : x / Nat.gcd x K ∣ y := by
  have hg : 0 < Nat.gcd x K := Nat.gcd_pos_of_pos_left K hx
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have e1 : x / Nat.gcd x K * Nat.gcd x K = x := Nat.div_mul_cancel (Nat.gcd_dvd_left x K)
  have e2 : K / Nat.gcd x K * Nat.gcd x K = K := Nat.div_mul_cancel (Nat.gcd_dvd_right x K)
  have h3 : x / Nat.gcd x K * Nat.gcd x K ∣ y * (K / Nat.gcd x K) * Nat.gcd x K := by
    rw [e1, mul_assoc, e2]
    exact h
  exact hc.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_right hg h3)

/-- `x ∣ P K` gives `x ≤ gcd(x, P) K`. -/
theorem le_gcd_mul {x P K : ℕ} (hK : 0 < K) (hP : 0 < P) (h : x ∣ P * K) :
    x ≤ Nat.gcd x P * K :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right x hP) hK) (Nat.dvd_gcd_mul_iff_dvd_mul.2 h)

/-- `P ∣ B C H` gives `P ∣ gcd(P, B) gcd(P, C) H`. -/
theorem dvd_gcd_gcd {P B C H : ℕ} (h : P ∣ B * C * H) :
    P ∣ Nat.gcd P B * Nat.gcd P C * H := by
  have h1 : P ∣ Nat.gcd P B * (C * H) :=
    Nat.dvd_gcd_mul_iff_dvd_mul.2 (by rw [← mul_assoc]; exact h)
  have h2 : P ∣ Nat.gcd P C * (Nat.gcd P B * H) := Nat.dvd_gcd_mul_iff_dvd_mul.2 (by
    rw [show C * (Nat.gcd P B * H) = Nat.gcd P B * (C * H) by ring]
    exact h1)
  rw [show Nat.gcd P B * Nat.gcd P C * H = Nat.gcd P C * (Nat.gcd P B * H) by ring]
  exact h2

/-- A prime above `m > 0` is prime to `m`. -/
theorem big_cop {t m : ℕ} (ht : t.Prime) (hm : 0 < m) (hlt : m < t) : Nat.Coprime t m :=
  (Nat.Prime.coprime_iff_not_dvd ht).2 fun h => absurd (Nat.le_of_dvd hm h) (by omega)

/-! ## More helpers -/

/-- Removing a prime factor `y` with a gcd. -/
theorem strip {x y K : ℕ} (hy : 0 < y) (hyx : y ∣ x) (hx : x ∣ y * K) (hc : Nat.Coprime y K)
    (hx0 : 0 < x) : x / Nat.gcd x K = y := by
  obtain ⟨u, rfl⟩ := hyx
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hx0)
  exact div_gcd_of rfl (Nat.dvd_of_mul_dvd_mul_left hy hx) hc hu0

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

/-! ## `B = σ(q¹³) = (q + 1)(q⁶ + q⁵ + ⋯ + 1)(q⁶ - q⁵ + ⋯ + 1)` -/

def B14 (q : ℕ) : ℕ :=
  q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q + q * q * q * q * q * q * q + q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1

theorem B14_cop (q : ℕ) : Nat.Coprime (B14 q) q := by
  rw [show B14 q = (q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q + q * q * q * q * q * q * q + q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1) * q + 1 by rw [B14]; ring]
  exact (Nat.coprime_mul_right_add_left 1 q _).2 (Nat.coprime_one_left q)

theorem B14_gt (q : ℕ) : q * q * q * q * q * q * q * q * q * q * q * q * q < B14 q := by rw [B14]; omega

theorem B14_pos (q : ℕ) : 0 < B14 q := by rw [B14]; omega

theorem B14_lt {q : ℕ} (hq : 1 ≤ q) : B14 q < (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) := by
  have e : (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) = B14 q + (12 * (q * q * q * q * q * q * q * q * q * q * q * q) + 77 * (q * q * q * q * q * q * q * q * q * q * q) + 285 * (q * q * q * q * q * q * q * q * q * q) + 714 * (q * q * q * q * q * q * q * q * q) + 1286 * (q * q * q * q * q * q * q * q) + 1715 * (q * q * q * q * q * q * q) + 1715 * (q * q * q * q * q * q) + 1286 * (q * q * q * q * q) + 714 * (q * q * q * q) + 285 * (q * q * q) + 77 * (q * q) + 12 * q) := by rw [B14]; ring
  omega

/-- `Φ₇(q) = q⁶ + q⁵ + q⁴ + q³ + q² + q + 1`. -/
def F7 (q : ℕ) : ℕ := q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1

/-- `Φ₁₄(q) = q⁶ - q⁵ + q⁴ - q³ + q² - q + 1`, written without subtraction below `q`. -/
def E14 (q : ℕ) : ℕ := q * q * q * q * q * (q - 1) + q * q * q * (q - 1) + q * (q - 1) + 1

theorem B14_fac {q : ℕ} (hq : 1 ≤ q) : B14 q = (q + 1) * F7 q * E14 q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [B14, F7, E14, Nat.add_sub_cancel]
  ring

/-- `E14 q` as an integer polynomial. -/
theorem E14_int {q : ℕ} (hq : 1 ≤ q) :
    (E14 q : ℤ) = (q : ℤ) ^ 6 - (q : ℤ) ^ 5 + (q : ℤ) ^ 4 - (q : ℤ) ^ 3 + (q : ℤ) ^ 2 - (q : ℤ) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [E14, Nat.add_sub_cancel]
  push_cast
  ring

/-- `Φ₇(q) = Φ₁₄(q) + 2 (q⁵ + q³ + q)`. -/
theorem F7_E14 {q : ℕ} (hq : 1 ≤ q) : F7 q = E14 q + 2 * (q * q * q * q * q + q * q * q + q) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [F7, E14, Nat.add_sub_cancel]
  ring

theorem E14_le_F7 {q : ℕ} (hq : 1 ≤ q) : E14 q ≤ F7 q := by
  rw [F7_E14 hq]; omega

theorem E14_pos (q : ℕ) : 0 < E14 q := by rw [E14]; omega

theorem F7_pos (q : ℕ) : 0 < F7 q := by rw [F7]; omega

theorem E14_big {q : ℕ} (hq : 2 ≤ q) : 7 * q < E14 q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
  rw [E14, show k + 2 - 1 = k + 1 by omega]
  ring_nf
  omega

theorem F7_lt {q : ℕ} (hq : 1 ≤ q) : F7 q < (q + 1) ^ 6 := by
  have e : (q + 1) ^ 6 = F7 q + (5 * (q * q * q * q * q) + 14 * (q * q * q * q) + 19 * (q * q * q) + 14 * (q * q) + 5 * q) := by
    rw [F7]; ring
  omega

/-- No prime divides both `q + 1` and `Φ₇(q) = (q + 1)(q⁵ + q³ + q) + 1`. -/
theorem QF {t q : ℕ} (ht : t.Prime) (h1 : t ∣ q + 1) (h2 : t ∣ F7 q) : False := by
  have e : F7 q = (q + 1) * (q * q * q * q * q + q * q * q + q) + 1 := by rw [F7]; ring
  rw [e] at h2
  have : t ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.mul_right h1 _)).1 h2
  exact ht.one_lt.ne' (Nat.dvd_one.1 this)

/-- A prime dividing `q + 1` and `Φ₁₄(q)` is `7`:
`Φ₁₄(q) = (q + 1)(q⁵ - 2q⁴ + 3q³ - 4q² + 5q - 6) + 7`. -/
theorem QE {t q : ℕ} (ht : t.Prime) (hq : 1 ≤ q) (h1 : t ∣ q + 1) (h2 : t ∣ E14 q) : t = 7 := by
  have i1 : (t : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by exact_mod_cast h1
  have i2 : (t : ℤ) ∣ (E14 q : ℤ) := by exact_mod_cast h2
  have i3 : (t : ℤ) ∣ 7 := by
    have e : (7 : ℤ) = (E14 q : ℤ) - ((q + 1 : ℕ) : ℤ) * ((q : ℤ) ^ 5 - 2 * (q : ℤ) ^ 4 +
        3 * (q : ℤ) ^ 3 - 4 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 6) := by
      rw [E14_int hq]; push_cast; ring
    rw [e]
    exact dvd_sub i2 (Dvd.dvd.mul_right i1 _)
  have : t ∣ 7 := by exact_mod_cast i3
  exact (Nat.prime_dvd_prime_iff_eq ht (by norm_num)).1 this

/-- No odd prime divides both `Φ₇(q)` and `Φ₁₄(q)`: `2 q = Φ₇(q) (q - q²) + Φ₁₄(q) (q² + q)`. -/
theorem FE {t q : ℕ} (ht : t.Prime) (ht2 : t ≠ 2) (hq : 1 ≤ q) (h1 : t ∣ F7 q)
    (h2 : t ∣ E14 q) : False := by
  have i1 : (t : ℤ) ∣ (F7 q : ℤ) := by exact_mod_cast h1
  have i2 : (t : ℤ) ∣ (E14 q : ℤ) := by exact_mod_cast h2
  have i3 : (t : ℤ) ∣ 2 * (q : ℤ) := by
    have e : 2 * (q : ℤ) = (F7 q : ℤ) * ((q : ℤ) - (q : ℤ) * q) +
        (E14 q : ℤ) * ((q : ℤ) * q + q) := by
      rw [E14_int hq, F7]; push_cast; ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_right i1 _) (Dvd.dvd.mul_right i2 _)
  have i4 : t ∣ 2 * q := by exact_mod_cast i3
  rcases (Nat.Prime.dvd_mul ht).1 i4 with h | h
  · exact ht2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).1 h)
  · have e : F7 q = q * (q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1) + 1 := by rw [F7]; ring
    rw [e] at h1
    have : t ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.mul_right h _)).1 h1
    exact ht.one_lt.ne' (Nat.dvd_one.1 this)

theorem F7_not49 (q : ℕ) : ¬ 49 ∣ F7 q := by
  intro h
  have key : ∀ x : ZMod 49, x * x * x * x * x * x + x * x * x * x * x + x * x * x * x + x * x * x + x * x + x + 1 ≠ 0 := by decide +kernel
  apply key (q : ZMod 49)
  have h0 := (ZMod.natCast_eq_zero_iff (F7 q) 49).2 h
  rw [F7] at h0
  push_cast at h0
  exact h0

theorem E14_not49 {q : ℕ} (hq : 1 ≤ q) : ¬ 49 ∣ E14 q := by
  intro h
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have key : ∀ x : ZMod 49,
      (x + 1) * (x + 1) * (x + 1) * (x + 1) * (x + 1) * x + (x + 1) * (x + 1) * (x + 1) * x + (x + 1) * x + 1 ≠ 0 := by decide +kernel
  apply key (k : ZMod 49)
  have h0 := (ZMod.natCast_eq_zero_iff (E14 (k + 1)) 49).2 h
  rw [E14, Nat.add_sub_cancel] at h0
  push_cast at h0
  exact h0

/-- `gcd(k, m n) ∣ gcd(k, m) gcd(k, n)`. -/
theorem gcd_mul_dvd (k m n : ℕ) : Nat.gcd k (m * n) ∣ Nat.gcd k m * Nat.gcd k n := by
  have h1 : Nat.gcd k (m * n) ∣ Nat.gcd (Nat.gcd k (m * n)) m * Nat.gcd (Nat.gcd k (m * n)) n :=
    Nat.dvd_gcd_mul_gcd_iff_dvd_mul.2 (Nat.gcd_dvd_right _ _)
  exact h1.trans (Nat.mul_dvd_mul (Nat.gcd_dvd_gcd_of_dvd_left _ (Nat.gcd_dvd_left _ _))
    (Nat.gcd_dvd_gcd_of_dvd_left _ (Nat.gcd_dvd_left _ _)))

/-- `gcd(7^a, x) ≤ 7` when `49 ∤ x`. -/
theorem gcd7_le {a x : ℕ} (h : ¬ 49 ∣ x) : Nat.gcd (7 ^ a) x ≤ 7 := by
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 7)).1 (Nat.gcd_dvd_left (7 ^ a) x)
  have hj1 : j ≤ 1 := by
    by_contra hc
    apply h
    have h49 : 49 ∣ Nat.gcd (7 ^ a) x := by
      rw [hj, show (49 : ℕ) = 7 ^ 2 by norm_num]
      exact pow_dvd_pow 7 (by omega)
    exact h49.trans (Nat.gcd_dvd_right _ _)
  rw [hj]
  calc 7 ^ j ≤ 7 ^ 1 := Nat.pow_le_pow_right (by norm_num) hj1
    _ = 7 := by norm_num

/-- A prime `t ≠ 7` dividing `Φ₇(q) Φ₁₄(q) = Φ₇(q²)` is `1` modulo `7` (`q²` has order `7`
modulo `t`). -/
theorem p_mod7 {t q : ℕ} (ht : t.Prime) (ht7 : t ≠ 7) (hq : 1 ≤ q) (hd : t ∣ F7 q * E14 q) :
    t % 7 = 1 := by
  have := Fact.mk ht
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have h0 : ((F7 (k + 1) * E14 (k + 1) : ℕ) : ZMod t) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  obtain ⟨y, hy⟩ : ∃ y : ZMod t, y = ((k : ZMod t) + 1) ^ 2 := ⟨_, rfl⟩
  have hB : y ^ 6 + y ^ 5 + y ^ 4 + y ^ 3 + y ^ 2 + y + 1 = 0 := by
    rw [F7, E14, Nat.add_sub_cancel] at h0
    push_cast at h0
    rw [hy]
    linear_combination h0
  have hy7 : y ^ 7 = 1 := by linear_combination (y - 1) * hB
  have hy1 : y ≠ 1 := by
    intro h1
    rw [h1] at hB
    have h7 : ((7 : ℕ) : ZMod t) = 0 := by push_cast; linear_combination hB
    have : t ∣ 7 := (ZMod.natCast_eq_zero_iff _ _).1 h7
    exact ht7 ((Nat.prime_dvd_prime_iff_eq ht (by norm_num)).1 this)
  have hy0 : y ≠ 0 := by
    intro h
    rw [h] at hy7
    simp at hy7
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hord : orderOf y = 7 := orderOf_eq_prime hy7 hy1
  have hdvd : orderOf y ∣ t - 1 := ZMod.orderOf_dvd_card_sub_one hy0
  rw [hord] at hdvd
  have := ht.two_le
  omega

/-- `3^a > 28 (a + 1)` for `a ≥ 13`. -/
theorem pow3_big : ∀ a, 13 ≤ a → 28 * (a + 1) < 3 ^ a := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    rw [pow_succ]
    omega

/-! ## The finite search

The search runs in the kernel. Integer roots are computed by Newton's method (`iroot`) and every
use is guarded by a check (`rootOK`), so none of these needs a proof. -/

/-- `f x && f (x + 2) && ⋯` (`n` terms). -/
def allOdd (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | x, n + 1 => f x && allOdd f (x + 2) n

/-- `f 0 && f 1 && ⋯ && f (n - 1)`. -/
def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allBelow f n && f n

/-- Newton's iteration for the integer `k`-th root, with fuel. -/
def nwt (k n : ℕ) : ℕ → ℕ → ℕ
  | 0, g => g
  | f + 1, g =>
    if ((k - 1) * g + n / g ^ (k - 1)) / k < g then
      nwt k n f (((k - 1) * g + n / g ^ (k - 1)) / k)
    else g

/-- An integer `k`-th root, used only through `rootOK`. -/
def iroot (k n : ℕ) : ℕ := if n ≤ 1 then n else nwt k n 200 (1 <<< (Nat.log2 n / k + 1))

/-- `y` is the integer `k`-th root of `n`. -/
def rootOK (k n y : ℕ) : Bool := y ^ k ≤ n && n < (y + 1) ^ k

/-- `(q, r)` is not admissible, or `A B (r + 1) ∤ p^a q¹³ r T` (`Pa` stands for `p^a`). -/
def chk (p Pa A T q r : ℕ) : Bool :=
  q % 2 == 0 || r % 2 == 0 || q < 3 || r < 3 || q == r || q == p || r == p ||
    Pa * (q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T % (A * B14 q * (r + 1)) != 0

/-- `p, q < T`: `A / gcd(A, q¹³ T)` is `r`, or it is `1` and then `r < T` or
`r = B / gcd(B, p^a T)`. -/
def okPQ (p Pa A T : ℕ) : Bool :=
  allOdd (fun q => if A / Nat.gcd A (q * q * q * q * q * q * q * q * q * q * q * q * q * T) == 1 then
      allOdd (fun r => chk p Pa A T q r) 3 (T / 2 - 1) &&
        chk p Pa A T q (B14 q / Nat.gcd (B14 q) (Pa * T))
    else chk p Pa A T q (A / Nat.gcd A (q * q * q * q * q * q * q * q * q * q * q * q * q * T))) 3 (T / 2 - 1)

/-- `q = y`, `r ∣ B`: `r = B / gcd(B, p^a T)`. -/
def okR (p Pa A T y : ℕ) : Bool := chk p Pa A T y (B14 y / Nat.gcd (B14 y) (Pa * T))

/-- `q = y`, `r ∤ A`: `r = B / gcd(B, p^a T)` if `r > T`, and every `r < T` when `y < T`. -/
def okY (p Pa A T y : ℕ) : Bool :=
  okR p Pa A T y && (decide (T < y) || allOdd (fun r => chk p Pa A T y r) 3 (T / 2 - 1))

/-- `r ∤ A`: `M = A / gcd(A, T)` is `q^α` with `1 ≤ α ≤ 13`. -/
def okRoots (p Pa A T M : ℕ) : Bool :=
  allBelow (fun k => rootOK (k + 1) M (iroot (k + 1) M) &&
    (iroot (k + 1) M ^ (k + 1) != M || okY p Pa A T (iroot (k + 1) M))) 13

/-- Some `d ∈ [x, x + n)` with `d * d ≤ p` divides `p` (so `p` is not prime). -/
def anyDiv (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | x, n + 1 => (decide (x * x ≤ p) && p % x == 0) || anyDiv p (x + 1) n

/-- One pair `(p, a)` with `p < T = 28 (a + 1)`: the loop over `q < T` unless `p^a ≥ p T⁴` and
(`p ≠ 7` and `p ≢ 1 (mod 14)`, or `p^a ≥ p T¹⁴`, or `p` has a small divisor); the roots unless
`p^a ≥ T¹⁴`. -/
def okAP (p a : ℕ) : Bool :=
  ((decide (p * (28 * (a + 1)) ^ 4 ≤ p ^ a) &&
      ((p != 7 && p % 14 != 1) || decide (p * (28 * (a + 1)) ^ 14 ≤ p ^ a) || anyDiv p 2 31)) ||
    okPQ p (p ^ a) (gs p a) (28 * (a + 1))) &&
  (decide ((28 * (a + 1)) ^ 14 ≤ p ^ a) ||
    okRoots p (p ^ a) (gs p a) (28 * (a + 1)) (gs p a / Nat.gcd (gs p a) (28 * (a + 1))))

/-- The odd `p ∈ [x, x + 2n)`, for one `a`. -/
def okAr (a x n : ℕ) : Bool := allOdd (fun p => okAP p a) x n

/-- The odd `p < T = 28 (a + 1)`, for one `a`. -/
def okA (a : ℕ) : Bool := okAr a 3 (14 * (a + 1) - 1)

def okAll (a0 : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => okA a0 && okAll (a0 + 1) k

/-! ### What the search covers -/

theorem allOdd_spec {f : ℕ → Bool} : ∀ {x n : ℕ}, allOdd f x n = true →
    ∀ y, x ≤ y → y < x + 2 * n → y % 2 = x % 2 → f y = true
  | x, 0, _, y, h1, h2, _ => by omega
  | x, n + 1, h, y, h1, h2, h3 => by
    simp only [allOdd, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact allOdd_spec h.2 y (by omega) (by omega) (by omega)

theorem allBelow_spec {f : ℕ → Bool} : ∀ {n : ℕ}, allBelow f n = true → ∀ i, i < n → f i = true
  | 0, _, i, hi => by omega
  | n + 1, h, i, hi => by
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
    · exact allBelow_spec h.1 i hlt
    · exact h.2

theorem anyDiv_prime {p : ℕ} (hp : p.Prime) : ∀ {x n : ℕ}, 2 ≤ x → anyDiv p x n = false
  | _, 0, _ => rfl
  | x, n + 1, hx => by
    have h1 : (decide (x * x ≤ p) && p % x == 0) = false := by
      by_contra hc
      simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hp.eq_one_or_self_of_dvd x (Nat.dvd_of_mod_eq_zero hc.2) with h | h
      · omega
      · rw [h] at hc
        have := hp.two_le
        nlinarith [hc.1]
    rw [anyDiv, h1, Bool.false_or]
    exact anyDiv_prime hp (by omega)

theorem rootOK_eq {k n y x : ℕ} (hk : k ≠ 0) (h : rootOK k n y = true) (hx : x ^ k = n) :
    y = x := by
  simp only [rootOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have a1 : y < x + 1 := by
    by_contra hc
    have h3 : (x + 1) ^ k ≤ y ^ k := Nat.pow_le_pow_left (not_lt.1 hc) k
    have h4 : x ^ k < (x + 1) ^ k := Nat.pow_lt_pow_left (Nat.lt_succ_self x) hk
    omega
  have a2 : x < y + 1 := by
    by_contra hc
    have h3 : (y + 1) ^ k ≤ x ^ k := Nat.pow_le_pow_left (not_lt.1 hc) k
    omega
  omega

theorem chk_sound {p Pa A T q r : ℕ} (hq : q % 2 = 1) (hr : r % 2 = 1) (hq3 : 3 ≤ q)
    (hr3 : 3 ≤ r) (hqr : q ≠ r) (hpq : p ≠ q) (hpr : p ≠ r)
    (hd : A * B14 q * (r + 1) ∣ Pa * (q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T)
    (hc : chk p Pa A T q r = true) : False := by
  simp only [chk, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
  rcases hc with ((((((hc | hc) | hc) | hc) | hc) | hc) | hc) | hc
  · omega
  · omega
  · omega
  · omega
  · exact hqr hc
  · exact hpq hc.symm
  · exact hpr hc.symm
  · exact hc (Nat.mod_eq_zero_of_dvd hd)

/-- `M = q^(k+1)` (`k < 13`): `okY` ran for `q`. -/
theorem okRoots_k {p Pa A T M q k : ℕ} (h : okRoots p Pa A T M = true) (hk : k < 13)
    (hM : M = q ^ (k + 1)) : okY p Pa A T q = true := by
  have h1 := allBelow_spec h k hk
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h1
  obtain ⟨hr, h2⟩ := h1
  have hy : iroot (k + 1) M = q := rootOK_eq (by omega) hr hM.symm
  rw [hy] at h2
  rcases h2 with h2 | h2
  · exact absurd hM.symm h2
  · exact h2

theorem okAll_spec : ∀ {a0 k : ℕ}, okAll a0 k = true → ∀ a, a0 ≤ a → a < a0 + k → okA a = true
  | a0, 0, _, a, h1, h2 => by omega
  | a0, k + 1, h, a, h1, h2 => by
    simp only [okAll, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact okAll_spec h.2 a (by omega) (by omega)

/-! ### Bounds on the exponent -/

theorem pow_big1 : ∀ M, 102 ≤ M → (28 * (M + 1)) ^ 14 ≤ 3 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : (28 * (M + 1 + 1)) ^ 14 ≤ 3 * (28 * (M + 1)) ^ 14 := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 102 := ⟨M - 102, by omega⟩
      ring_nf
      omega
    have e : 3 ^ (M + 1) = 3 * 3 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

/-- `p ≥ 3` and `p^a < T¹⁴` give `a ≤ 101`. -/
theorem a_le1 {p a : ℕ} (hp : 3 ≤ p) (h : p ^ a < (28 * (a + 1)) ^ 14) : a ≤ 101 := by
  by_contra hc
  have h2 : 3 ^ a ≤ p ^ a := Nat.pow_le_pow_left hp a
  have h3 := pow_big1 a (by omega)
  omega

theorem pow_big2 : ∀ M, 53 ≤ M → (28 * (M + 2)) ^ 14 ≤ 7 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : (28 * (M + 1 + 2)) ^ 14 ≤ 7 * (28 * (M + 2)) ^ 14 := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 53 := ⟨M - 53, by omega⟩
      ring_nf
      omega
    have e : 7 ^ (M + 1) = 7 * 7 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

/-- `p ≥ 7` and `p^a < p T¹⁴` give `a ≤ 53`. -/
theorem a_le2 {p a : ℕ} (hp : 7 ≤ p) (h : p ^ a < p * (28 * (a + 1)) ^ 14) : a ≤ 53 := by
  by_contra hc
  obtain ⟨M, rfl⟩ : ∃ M, a = M + 1 := ⟨a - 1, by omega⟩
  rw [show p ^ (M + 1) = p * p ^ M by ring, show M + 1 + 1 = M + 2 by ring] at h
  have h1 : p ^ M < (28 * (M + 2)) ^ 14 := Nat.lt_of_mul_lt_mul_left h
  have h2 : 7 ^ M ≤ p ^ M := Nat.pow_le_pow_left hp M
  have h3 := pow_big2 M (by omega)
  omega

/-! ### The kernel searches -/
/-- `13 ≤ a ≤ 15`. -/
theorem srchA {a p : ℕ} (hlo : 13 ≤ a) (hhi : a ≤ 15) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 28 * (a + 1)) : okAP p a = true := by
  have c1 : okAr 13 3 101 = true := by decide +kernel
  have c2 : okAr 13 205 94 = true := by decide +kernel
  have c3 : okAr 14 3 97 = true := by decide +kernel
  have c4 : okAr 14 197 112 = true := by decide +kernel
  have c5 : okAr 15 3 97 = true := by decide +kernel
  have c6 : okAr 15 197 126 = true := by decide +kernel
  rcases Nat.lt_or_ge a 14 with h1 | h1
  · obtain rfl : a = 13 := by omega
    rcases Nat.lt_or_ge p 205 with g1 | g1
    · exact allOdd_spec c1 p hp3 (by omega) (by omega)
    exact allOdd_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge a 15 with h3 | h3
  · obtain rfl : a = 14 := by omega
    rcases Nat.lt_or_ge p 197 with g3 | g3
    · exact allOdd_spec c3 p hp3 (by omega) (by omega)
    exact allOdd_spec c4 p g3 (by omega) (by omega)
  obtain rfl : a = 15 := by omega
  rcases Nat.lt_or_ge p 197 with g5 | g5
  · exact allOdd_spec c5 p hp3 (by omega) (by omega)
  exact allOdd_spec c6 p g5 (by omega) (by omega)

/-- `16 ≤ a ≤ 20`. -/
theorem srchB {a p : ℕ} (hlo : 16 ≤ a) (hhi : a ≤ 20) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 28 * (a + 1)) : okAP p a = true := by
  have c1 : okAr 16 3 89 = true := by decide +kernel
  have c2 : okAr 16 181 148 = true := by decide +kernel
  have c3 : okAr 17 3 97 = true := by decide +kernel
  have c4 : okAr 17 197 154 = true := by decide +kernel
  have c5 : okAll 18 1 = true := by decide +kernel
  have c6 : okAll 19 1 = true := by decide +kernel
  have c7 : okAll 20 1 = true := by decide +kernel
  rcases Nat.lt_or_ge a 17 with h1 | h1
  · obtain rfl : a = 16 := by omega
    rcases Nat.lt_or_ge p 181 with g1 | g1
    · exact allOdd_spec c1 p hp3 (by omega) (by omega)
    exact allOdd_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge a 18 with h3 | h3
  · obtain rfl : a = 17 := by omega
    rcases Nat.lt_or_ge p 197 with g3 | g3
    · exact allOdd_spec c3 p hp3 (by omega) (by omega)
    exact allOdd_spec c4 p g3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 19 with h5 | h5
  · exact allOdd_spec (okAll_spec c5 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 20 with h6 | h6
  · exact allOdd_spec (okAll_spec c6 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c7 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- `21 ≤ a ≤ 33`. -/
theorem srchC {a p : ℕ} (hlo : 21 ≤ a) (hhi : a ≤ 33) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 28 * (a + 1)) : okAP p a = true := by
  have c1 : okAll 21 1 = true := by decide +kernel
  have c2 : okAll 22 1 = true := by decide +kernel
  have c3 : okAll 23 1 = true := by decide +kernel
  have c4 : okAll 24 1 = true := by decide +kernel
  have c5 : okAll 25 2 = true := by decide +kernel
  have c6 : okAll 27 3 = true := by decide +kernel
  have c7 : okAll 30 4 = true := by decide +kernel
  rcases Nat.lt_or_ge a 22 with h1 | h1
  · exact allOdd_spec (okAll_spec c1 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 23 with h2 | h2
  · exact allOdd_spec (okAll_spec c2 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 24 with h3 | h3
  · exact allOdd_spec (okAll_spec c3 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 25 with h4 | h4
  · exact allOdd_spec (okAll_spec c4 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 27 with h5 | h5
  · exact allOdd_spec (okAll_spec c5 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 30 with h6 | h6
  · exact allOdd_spec (okAll_spec c6 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c7 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- `34 ≤ a ≤ 49`. -/
theorem srchD {a p : ℕ} (hlo : 34 ≤ a) (hhi : a ≤ 49) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 28 * (a + 1)) : okAP p a = true := by
  have c1 : okAll 34 4 = true := by decide +kernel
  have c2 : okAll 38 3 = true := by decide +kernel
  have c3 : okAll 41 3 = true := by decide +kernel
  have c4 : okAll 44 3 = true := by decide +kernel
  have c5 : okAll 47 3 = true := by decide +kernel
  rcases Nat.lt_or_ge a 38 with h1 | h1
  · exact allOdd_spec (okAll_spec c1 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 41 with h2 | h2
  · exact allOdd_spec (okAll_spec c2 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 44 with h3 | h3
  · exact allOdd_spec (okAll_spec c3 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 47 with h4 | h4
  · exact allOdd_spec (okAll_spec c4 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c5 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- `50 ≤ a ≤ 87`. -/
theorem srchE {a p : ℕ} (hlo : 50 ≤ a) (hhi : a ≤ 87) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 28 * (a + 1)) : okAP p a = true := by
  have c1 : okAll 50 3 = true := by decide +kernel
  have c2 : okAll 53 8 = true := by decide +kernel
  have c3 : okAll 61 10 = true := by decide +kernel
  have c4 : okAll 71 9 = true := by decide +kernel
  have c5 : okAll 80 8 = true := by decide +kernel
  rcases Nat.lt_or_ge a 53 with h1 | h1
  · exact allOdd_spec (okAll_spec c1 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 61 with h2 | h2
  · exact allOdd_spec (okAll_spec c2 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 71 with h3 | h3
  · exact allOdd_spec (okAll_spec c3 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 80 with h4 | h4
  · exact allOdd_spec (okAll_spec c4 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c5 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- `88 ≤ a ≤ 101`. -/
theorem srchF {a p : ℕ} (hlo : 88 ≤ a) (hhi : a ≤ 101) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 28 * (a + 1)) : okAP p a = true := by
  have c1 : okAll 88 7 = true := by decide +kernel
  have c2 : okAll 95 7 = true := by decide +kernel
  rcases Nat.lt_or_ge a 95 with h1 | h1
  · exact allOdd_spec (okAll_spec c1 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c2 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- Every pair `(p, a)` with odd `p < T` and `13 ≤ a ≤ 101`. -/
theorem srch {a p : ℕ} (hlo : 13 ≤ a) (hhi : a ≤ 101) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 28 * (a + 1)) : okAP p a = true := by
  rcases Nat.lt_or_ge a 16 with h | h
  · exact srchA (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 21 with h | h
  · exact srchB (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 34 with h | h
  · exact srchC (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 50 with h | h
  · exact srchD (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 88 with h | h
  · exact srchE (by omega) (by omega) hp3 hpo hpT
  exact srchF (by omega) (by omega) hp3 hpo hpT

/-- The loop over `q` ran for `(p, a)` (`p` prime): `p^a < p T⁴`, or `p = 7` or `p ≡ 1 (mod 14)`
with `p^a < p T¹⁴`. -/
theorem okPQ_of {p a : ℕ} (hp : p.Prime) (ha : 13 ≤ a) (hpo : p % 2 = 1) (hpT : p < 28 * (a + 1))
    (hb : p ^ a < p * (28 * (a + 1)) ^ 4 ∨
      ((p = 7 ∨ p % 14 = 1) ∧ p ^ a < p * (28 * (a + 1)) ^ 14)) :
    okPQ p (p ^ a) (gs p a) (28 * (a + 1)) = true := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha1 : a ≤ 101 := by
    rcases hb with hb | ⟨h7, hb⟩
    · apply a_le1 hp3
      calc p ^ a < p * (28 * (a + 1)) ^ 4 := hb
        _ ≤ (28 * (a + 1)) * (28 * (a + 1)) ^ 4 := Nat.mul_le_mul_right _ hpT.le
        _ = (28 * (a + 1)) ^ 5 := by ring
        _ ≤ (28 * (a + 1)) ^ 14 := Nat.pow_le_pow_right (by omega) (by norm_num)
    · have h7' : 7 ≤ p := by rcases h7 with h | h <;> omega
      have := a_le2 h7' hb
      omega
  have h := srch ha ha1 hp3 hpo hpT
  simp only [okAP, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h.1 with ⟨h1, (h2 | h2) | h2⟩ | h1
  · rcases hb with hb | ⟨h7, hb⟩
    · exact absurd h1 (not_le.2 hb)
    · omega
  · rcases hb with hb | ⟨h7, hb⟩
    · exact absurd h1 (not_le.2 hb)
    · exact absurd h2 (not_le.2 hb)
  · rw [anyDiv_prime hp le_rfl] at h2
    cases h2
  · exact h1

theorem okRoots_of {p a : ℕ} (ha : 13 ≤ a) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 28 * (a + 1)) (hb : p ^ a < (28 * (a + 1)) ^ 14) :
    okRoots p (p ^ a) (gs p a) (28 * (a + 1)) (gs p a / Nat.gcd (gs p a) (28 * (a + 1))) =
      true := by
  have h := srch ha (a_le1 hp3 hb) hp3 hpo hpT
  simp only [okAP, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.2 with h1 | h1
  · exact absurd h1 (not_le.2 hb)
  · exact h1

/-- `a = 13`, `p > T = 392 > q`, `r ∣ B`: `σ(p¹³) ∤ 392 q¹³` for odd `p ∈ [393, 617]`. -/
theorem ok13ii_true {p : ℕ} (h1 : 393 ≤ p) (h2 : p ≤ 617) (hpo : p % 2 = 1) :
    allOdd (fun q => q * q * q * q * q * q * q * q * q * q * q * q * q * 392 % gs p 13 != 0) 3 195 = true := by
  have c1 : allOdd (fun p => allOdd (fun q => q * q * q * q * q * q * q * q * q * q * q * q * q * 392 % gs p 13 != 0) 3 195) 393 38 = true := by
    decide +kernel
  have c2 : allOdd (fun p => allOdd (fun q => q * q * q * q * q * q * q * q * q * q * q * q * q * 392 % gs p 13 != 0) 3 195) 469 38 = true := by
    decide +kernel
  have c3 : allOdd (fun p => allOdd (fun q => q * q * q * q * q * q * q * q * q * q * q * q * q * 392 % gs p 13 != 0) 3 195) 545 37 = true := by
    decide +kernel
  rcases Nat.lt_or_ge p 469 with h | h
  · exact allOdd_spec c1 p h1 (by omega) (by omega)
  rcases Nat.lt_or_ge p 545 with h' | h'
  · exact allOdd_spec c2 p h (by omega) (by omega)
  · exact allOdd_spec c3 p h' (by omega) (by omega)

/-! ## The setting: `A B C H = p^a q¹³ r T` -/

/-- `x ⊥ n` gives `x¹³ ⊥ n`. -/
theorem cop13 {x n : ℕ} (h : Nat.Coprime x n) :
    Nat.Coprime (x * x * x * x * x * x * x * x * x * x * x * x * x) n := by
  rw [show x * x * x * x * x * x * x * x * x * x * x * x * x = x ^ 13 by ring]
  exact Nat.Coprime.pow_left 13 h

/-- `n ⊥ x` gives `n ⊥ x¹³`. -/
theorem cop13r {x n : ℕ} (h : Nat.Coprime n x) :
    Nat.Coprime n (x * x * x * x * x * x * x * x * x * x * x * x * x) := by
  rw [show x * x * x * x * x * x * x * x * x * x * x * x * x = x ^ 13 by ring]
  exact Nat.Coprime.pow_right 13 h

/-- `p^a q¹³ r` (odd, distinct primes, `a ≥ 13`) with `A B (r + 1) H = p^a q¹³ r T`. -/
structure Ctx (p q r a T A H : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  hr : r.Prime
  hpq : p ≠ q
  hpr : p ≠ r
  hqr : q ≠ r
  hpo : p % 2 = 1
  hqo : q % 2 = 1
  hro : r % 2 = 1
  ha : 13 ≤ a
  hT : T = 28 * (a + 1)
  hA : A = gs p a
  hN : p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T = A * B14 q * (r + 1) * H

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

theorem p3 : 3 ≤ p := by have := c.hp.two_le; have := c.hpo; omega
theorem q3 : 3 ≤ q := by have := c.hq.two_le; have := c.hqo; omega
theorem r3 : 3 ≤ r := by have := c.hr.two_le; have := c.hro; omega
theorem T392 : 392 ≤ T := by have := c.ha; rw [c.hT]; omega
theorem Tev : T % 2 = 0 := by rw [c.hT]; omega
theorem Tpos : 0 < T := by have := c.T392; omega

theorem geom : (p - 1) * A + 1 = p ^ (a + 1) := by
  rw [c.hA]; exact gs_geom p (by have := c.p3; omega) a
theorem Alt : p ^ a < A := by rw [c.hA]; exact pow_lt_gs p a (by have := c.ha; omega)
theorem Apos : 0 < A := lt_of_le_of_lt (Nat.zero_le _) c.Alt
theorem pA : Nat.Coprime p A := by rw [c.hA]; exact (gs_coprime p a).symm
theorem paA : Nat.Coprime (p ^ a) A := Nat.Coprime.pow_left a c.pA

omit c in
theorem q13B : Nat.Coprime (q * q * q * q * q * q * q * q * q * q * q * q * q) (B14 q) := cop13 (B14_cop q).symm
omit c in
theorem rC : Nat.Coprime r (r + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right r)

theorem E1 : p ^ a ∣ B14 q * (r + 1) * H := by
  refine c.paA.dvd_of_dvd_mul_left
    (⟨q * q * q * q * q * q * q * q * q * q * q * q * q * r * T, ?_⟩ : p ^ a ∣ A * (B14 q * (r + 1) * H))
  rw [show A * (B14 q * (r + 1) * H) = A * B14 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem E3 : r ∣ A * B14 q * H := by
  refine rC.dvd_of_dvd_mul_left
    (⟨p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q) * T, ?_⟩ : r ∣ (r + 1) * (A * B14 q * H))
  rw [show (r + 1) * (A * B14 q * H) = A * B14 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem D1 : A ∣ r * (q * q * q * q * q * q * q * q * q * q * q * q * q * T) := by
  refine c.paA.symm.dvd_of_dvd_mul_left
    (⟨B14 q * (r + 1) * H, ?_⟩ : A ∣ p ^ a * (r * (q * q * q * q * q * q * q * q * q * q * q * q * q * T)))
  rw [show p ^ a * (r * (q * q * q * q * q * q * q * q * q * q * q * q * q * T)) = p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T by
    ring, c.hN]
  ring

theorem D2 : B14 q ∣ r * (p ^ a * T) := by
  refine q13B.symm.dvd_of_dvd_mul_left
    (⟨A * (r + 1) * H, ?_⟩ : B14 q ∣ q * q * q * q * q * q * q * q * q * q * q * q * q * (r * (p ^ a * T)))
  rw [show q * q * q * q * q * q * q * q * q * q * q * q * q * (r * (p ^ a * T)) = p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T by
    ring, c.hN]
  ring

theorem Hpos : 0 < H := by
  rcases Nat.eq_zero_or_pos H with h | h
  · exfalso
    have e := c.hN
    rw [h, mul_zero] at e
    have : 0 < p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T := by
      have := c.hp.pos; have := c.hq.pos; have := c.hr.pos; have := c.Tpos; positivity
    omega
  · exact h

theorem HT : H < T := by
  by_contra hc
  have hc := not_lt.1 hc
  have h1 : p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q) * r < A * B14 q * (r + 1) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' c.Alt (B14_gt q)) (by omega)
  have h2 := Nat.mul_lt_mul_of_pos_right h1 c.Tpos
  have h3 : A * B14 q * (r + 1) * T ≤ A * B14 q * (r + 1) * H := Nat.mul_le_mul_left _ hc
  have := c.hN
  omega

theorem bigH {t : ℕ} (ht : t.Prime) (htT : T < t) : Nat.Coprime t H :=
  big_cop ht c.Hpos (by have := c.HT; omega)
theorem bigT {t : ℕ} (ht : t.Prime) (htT : T < t) : Nat.Coprime t T := big_cop ht c.Tpos htT
omit c in
theorem bigle {t m : ℕ} (ht : t.Prime) (htT : T < t) (hm : 0 < m) (hmT : m ≤ T) :
    Nat.Coprime t m := big_cop ht hm (by omega)

theorem ne_T {t : ℕ} (ht : t % 2 = 1) : t < T ∨ T < t := by have := c.Tev; omega

/-- A prime `t > T`, `t ≠ p`, is prime to `p^a T`. -/
theorem cop_paT {t : ℕ} (ht : t.Prime) (htp : t ≠ p) (htT : T < t) :
    Nat.Coprime t (p ^ a * T) :=
  Nat.Coprime.mul_right (Nat.Coprime.pow_right a ((Nat.coprime_primes ht c.hp).2 htp))
    (c.bigT ht htT)

/-- A prime `t > T`, `t ≠ q`, is prime to `q¹³ T`. -/
theorem cop_qT {t : ℕ} (ht : t.Prime) (htq : t ≠ q) (htT : T < t) :
    Nat.Coprime t (q * q * q * q * q * q * q * q * q * q * q * q * q * T) :=
  Nat.Coprime.mul_right (cop13r ((Nat.coprime_primes ht c.hq).2 htq)) (c.bigT ht htT)

theorem chkF (h : chk p (p ^ a) A T q r = true) : False :=
  chk_sound c.hqo c.hro c.q3 c.r3 c.hqr c.hpq c.hpr ⟨H, c.hN⟩ h

theorem pa_gt_T : T < p ^ a := by
  have h1 := pow3_big a c.ha
  have h2 : 3 ^ a ≤ p ^ a := Nat.pow_le_pow_left c.p3 a
  rw [c.hT]; omega

theorem A_gt_T : T < A := lt_trans c.pa_gt_T c.Alt

/-- A prime `r > T` divides `A` or `B`. -/
theorem rAB (hrT : T < r) : r ∣ A ∨ r ∣ B14 q :=
  (Nat.Prime.dvd_mul c.hr).1 ((c.bigH c.hr hrT).dvd_of_dvd_mul_right c.E3)

/-- A prime `r > T` does not divide both `A` and `B`. -/
theorem not_both (hrT : T < r) (h1 : r ∣ A) (h2 : r ∣ B14 q) : False := by
  have h3 : r * r ∣ A * B14 q * (r + 1) * H :=
    Dvd.dvd.mul_right (Dvd.dvd.mul_right (Nat.mul_dvd_mul h1 h2) _) _
  rw [← c.hN, show p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T =
    r * (p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q) * T) by ring] at h3
  have h5 : r ∣ p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q) * T := Nat.dvd_of_mul_dvd_mul_left c.hr.pos h3
  have hc : Nat.Coprime r (p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q) * T) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right a ((Nat.coprime_primes c.hr c.hp).2 c.hpr.symm))
      (cop13r ((Nat.coprime_primes c.hr c.hq).2 c.hqr.symm))) (c.bigT c.hr hrT)
  exact c.hr.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc h5)

/-- `r ∣ A`: `A = r A₁` with `A₁ ∣ q¹³ T`. -/
theorem rA_split (hrA : r ∣ A) :
    ∃ A1, A = r * A1 ∧ A1 ∣ q * q * q * q * q * q * q * q * q * q * q * q * q * T ∧ 1 ≤ A1 := by
  obtain ⟨A1, hA1⟩ := hrA
  refine ⟨A1, hA1, ?_, ?_⟩
  · have h := c.D1
    rw [hA1] at h
    exact Nat.dvd_of_mul_dvd_mul_left c.hr.pos h
  · rcases Nat.eq_zero_or_pos A1 with h | h
    · have := c.Apos; rw [hA1, h, mul_zero] at this; omega
    · exact h

/-- `r ∣ A`: `gcd(p^a, r + 1) ∣ (p - 1) A₁ - 1` and `gcd(p^a, r + 1)² ≤ p^(a+1)`. -/
theorem rA_D {A1 : ℕ} (hA1 : A = r * A1) (h1 : 1 ≤ A1) :
    Nat.gcd (p ^ a) (r + 1) ∣ (p - 1) * A1 - 1 ∧
      Nat.gcd (p ^ a) (r + 1) * Nat.gcd (p ^ a) (r + 1) ≤ p ^ (a + 1) := by
  have hpA : 1 ≤ (p - 1) * A1 := le_trans (by have := c.p3; omega : 1 ≤ (p - 1) * 1)
    (Nat.mul_le_mul_left _ h1)
  have hd : Nat.gcd (p ^ a) (r + 1) ∣ (p - 1) * (r * A1) + 1 := by
    rw [← hA1, c.geom]
    exact (Nat.gcd_dvd_left _ _).trans (pow_dvd_pow p (Nat.le_succ a))
  have h2 := cong1 (g := Nat.gcd (p ^ a) (r + 1)) (q := r) (c := 1) (m := p - 1) (A1 := A1)
    (Nat.gcd_dvd_right _ _) hd (by rw [mul_one]; exact hpA)
  rw [mul_one] at h2
  refine ⟨h2, ?_⟩
  have h3 := sq_le (D := Nat.gcd (p ^ a) (r + 1)) (r := r) (s := (p - 1) * A1)
    (le_trans (by have := c.p3; omega : 2 ≤ (p - 1) * 1) (Nat.mul_le_mul_left _ h1))
    (Nat.gcd_dvd_right _ _) h2
  rw [← c.geom, hA1]
  calc Nat.gcd (p ^ a) (r + 1) * Nat.gcd (p ^ a) (r + 1) ≤ r * ((p - 1) * A1) + 1 := h3
    _ = (p - 1) * (r * A1) + 1 := by ring

/-- `p^a ∣ gcd(p^a, B) gcd(p^a, r + 1) H`. -/
theorem E1g : p ^ a ∣ Nat.gcd (p ^ a) (B14 q) * Nat.gcd (p ^ a) (r + 1) * H := dvd_gcd_gcd c.E1

/-- `r ∣ A`: `p^a ≤ p G² H²` with `G = gcd(p^a, B)`, from `p^a ∣ G D H` and `D² ≤ p^(a+1)`. -/
theorem pa_le_G (hrA : r ∣ A) :
    p ^ a ≤ p * (Nat.gcd (p ^ a) (B14 q) * Nat.gcd (p ^ a) (B14 q)) * (H * H) := by
  obtain ⟨A1, hA1, -, h1⟩ := c.rA_split hrA
  obtain ⟨-, hD2⟩ := c.rA_D hA1 h1
  obtain ⟨G, hG⟩ : ∃ G, G = Nat.gcd (p ^ a) (B14 q) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = Nat.gcd (p ^ a) (r + 1) := ⟨_, rfl⟩
  rw [← hG]
  rw [← hD, pow_succ'] at hD2
  have hE := c.E1g
  rw [← hG, ← hD] at hE
  have hG0 : 0 < G := by rw [hG]; exact Nat.gcd_pos_of_pos_left _ (pow_pos c.hp.pos a)
  have hD0 : 0 < D := by rw [hD]; exact Nat.gcd_pos_of_pos_left _ (pow_pos c.hp.pos a)
  have hP : p ^ a ≤ G * D * H := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hG0 hD0) c.Hpos) hE
  have hP3 : p ^ a * p ^ a ≤ (p * (G * G) * (H * H)) * p ^ a := by
    calc p ^ a * p ^ a ≤ (G * D * H) * (G * D * H) := Nat.mul_le_mul hP hP
      _ = (G * G) * (H * H) * (D * D) := by ring
      _ ≤ (G * G) * (H * H) * (p * p ^ a) := Nat.mul_le_mul_left _ hD2
      _ = (p * (G * G) * (H * H)) * p ^ a := by ring
  exact Nat.le_of_mul_le_mul_right hP3 (pow_pos c.hp.pos a)

/-- `r ∤ A`: `A ∣ q¹³ T`. -/
theorem A_dvd (hrA : ¬ r ∣ A) : A ∣ q * q * q * q * q * q * q * q * q * q * q * q * q * T :=
  ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrA).symm.dvd_of_dvd_mul_left c.D1

/-- `A ∣ q¹³ T`: `A / gcd(A, T) = q^(k+1)` with `k < 13`. -/
theorem M_pow (hAd : A ∣ q * q * q * q * q * q * q * q * q * q * q * q * q * T) : ∃ k, k < 13 ∧ A / Nat.gcd A T = q ^ (k + 1) := by
  have hg0 : 0 < Nat.gcd A T := Nat.gcd_pos_of_pos_left _ c.Apos
  have hcop : Nat.Coprime (A / Nat.gcd A T) (T / Nat.gcd A T) := Nat.coprime_div_gcd_div_gcd hg0
  have hMd : A / Nat.gcd A T ∣ q ^ 13 * (T / Nat.gcd A T) := by
    have h1 : A / Nat.gcd A T * Nat.gcd A T ∣ q ^ 13 * (T / Nat.gcd A T) * Nat.gcd A T := by
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left A T), mul_assoc,
        Nat.div_mul_cancel (Nat.gcd_dvd_right A T), show q ^ 13 = q * q * q * q * q * q * q * q * q * q * q * q * q by ring]
      exact hAd
    exact Nat.dvd_of_mul_dvd_mul_right hg0 h1
  have hM13 : A / Nat.gcd A T ∣ q ^ 13 := hcop.dvd_of_dvd_mul_right hMd
  obtain ⟨α, hα, hMα⟩ := (Nat.dvd_prime_pow c.hq).1 hM13
  have hα1 : 1 ≤ α := by
    by_contra h0
    have hα0 : α = 0 := by omega
    rw [hα0, pow_zero] at hMα
    have h1 : Nat.gcd A T = A := by
      have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_left A T)
      rw [hMα, one_mul] at h2
      exact h2
    have h2 : Nat.gcd A T ≤ T := Nat.le_of_dvd c.Tpos (Nat.gcd_dvd_right A T)
    have h3 := c.A_gt_T
    omega
  exact ⟨α - 1, by omega, by rw [hMα]; congr 1; omega⟩

theorem okPQ' (hpT : p < T)
    (hb : p ^ a < p * T ^ 4 ∨ ((p = 7 ∨ p % 14 = 1) ∧ p ^ a < p * T ^ 14)) :
    okPQ p (p ^ a) A T = true := by
  rw [c.hT] at hb hpT
  have h := okPQ_of c.hp c.ha c.hpo hpT hb
  rw [← c.hT, ← c.hA] at h
  exact h

theorem okRoots' (hpT : p < T) (hb : p ^ a < T ^ 14) :
    okRoots p (p ^ a) A T (A / Nat.gcd A T) = true := by
  have h := okRoots_of c.ha c.p3 c.hpo (by rw [← c.hT]; exact hpT) (by rw [← c.hT]; exact hb)
  rw [← c.hT, ← c.hA] at h
  exact h

end Ctx

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

/-! ### `q > T` is impossible -/

/-- `q > T`, a prime `t` divides `q + 1` and `Φ₁₄(q)`, and `Φ₁₄(q) ∣ t^m T`: impossible. Then `t = 7`
(`QE`), and `49 ∤ Φ₁₄(q)` gives `Φ₁₄(q) ≤ 7 T < 7 q < Φ₁₄(q)`. -/
theorem qb_core (hqT : T < q) {t m : ℕ} (ht : t.Prime) (h1 : t ∣ q + 1) (h3 : t ∣ E14 q)
    (hE : E14 q ∣ t ^ m * T) : False := by
  have hq1 : 1 ≤ q := by have := c.q3; omega
  have h7 : t = 7 := QE ht hq1 h1 h3
  rw [h7] at hE
  have hE0 := E14_pos q
  have hd : E14 q ∣ Nat.gcd (E14 q) (7 ^ m) * Nat.gcd (E14 q) T :=
    Nat.dvd_gcd_mul_gcd_iff_dvd_mul.2 hE
  have hg1 : Nat.gcd (E14 q) (7 ^ m) ≤ 7 := by
    rw [Nat.gcd_comm]; exact gcd7_le (E14_not49 hq1)
  have hg2 : Nat.gcd (E14 q) T ≤ T := Nat.le_of_dvd c.Tpos (Nat.gcd_dvd_right _ _)
  have h4 : E14 q ≤ Nat.gcd (E14 q) (7 ^ m) * Nat.gcd (E14 q) T :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hE0) (Nat.gcd_pos_of_pos_left _ hE0)) hd
  have h6 : Nat.gcd (E14 q) (7 ^ m) * Nat.gcd (E14 q) T ≤ 7 * T := Nat.mul_le_mul hg1 hg2
  have h8 := E14_big (q := q) (by have := c.q3; omega)
  omega

/-- `q > T`: `q + 1`, `Φ₇(q)` and `Φ₁₄(q)` all exceed `T` and divide `p^a r T`, so each is divisible
by `p` or `r`. No prime divides `q + 1` and `Φ₇(q)` (`QF`), and no odd prime divides `Φ₇(q)` and
`Φ₁₄(q)` (`FE`). So the prime dividing `Φ₇(q)` divides neither of the others, and the other prime
divides `q + 1` and `Φ₁₄(q)`, while `Φ₁₄(q)` divides its power times `T` (`qb_core`). -/
theorem cfg_qb (hqT : T < q) : False := by
  have hq1 : 1 ≤ q := by have := c.q3; omega
  have hD : B14 q ∣ p ^ a * r * T := by
    have h := c.D2
    rwa [show r * (p ^ a * T) = p ^ a * r * T by ring] at h
  have hp2 : p ≠ 2 := by have := c.hpo; omega
  have hr2 : r ≠ 2 := by have := c.hro; omega
  have hF : ∀ F, F ∣ B14 q → T < F → p ∣ F ∨ r ∣ F := by
    intro F hFB hTF
    by_contra hc
    have hpF : ¬ p ∣ F := fun h => hc (Or.inl h)
    have hrF : ¬ r ∣ F := fun h => hc (Or.inr h)
    have c1 : Nat.Coprime F (p ^ a * r) :=
      Nat.Coprime.mul_right
        (Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hpF).symm)
        ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrF).symm
    have h2 : F ∣ T := c1.dvd_of_dvd_mul_left (hFB.trans hD)
    have := Nat.le_of_dvd c.Tpos h2
    omega
  have e := B14_fac hq1
  have hEB : E14 q ∣ B14 q := Dvd.intro_left _ e.symm
  have hEp : ¬ r ∣ E14 q → E14 q ∣ p ^ a * T := by
    intro h
    have h2 : E14 q ∣ r * (p ^ a * T) := hEB.trans c.D2
    exact ((Nat.Prime.coprime_iff_not_dvd c.hr).2 h).symm.dvd_of_dvd_mul_left h2
  have hEr : ¬ p ∣ E14 q → E14 q ∣ r ^ 1 * T := by
    intro h
    have h2 : E14 q ∣ p ^ a * (r * T) := by
      have h3 := hEB.trans c.D2
      rwa [show r * (p ^ a * T) = p ^ a * (r * T) by ring] at h3
    rw [pow_one]
    exact (Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 h).symm).dvd_of_dvd_mul_left h2
  have hEq : q < E14 q := by have := E14_big (q := q) (by have := c.q3; omega); omega
  have hFq : q < F7 q := by have := E14_le_F7 hq1; omega
  have h1 := hF (q + 1) ⟨F7 q * E14 q, by rw [e]; ring⟩ (by omega)
  have h2 := hF (F7 q) ⟨(q + 1) * E14 q, by rw [e]; ring⟩ (by omega)
  have h3 := hF (E14 q) ⟨(q + 1) * F7 q, by rw [e]; ring⟩ (by omega)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    first
    | exact QF c.hp h1 h2
    | exact QF c.hr h1 h2
    | exact FE c.hp hp2 hq1 h2 h3
    | exact FE c.hr hr2 hq1 h2 h3
    | exact c.qb_core hqT c.hp h1 h3 (hEp (fun h => FE c.hr hr2 hq1 h2 h))
    | exact c.qb_core hqT c.hr h1 h3 (hEr (fun h => FE c.hp hp2 hq1 h2 h))

/-! ### `p > T > q` -/

/-- `p > T > r`: `p^a ∣ B`. -/
theorem pa_dvd_B (hpT : T < p) (hrT : r < T) : p ^ a ∣ B14 q := by
  have hCT : r + 1 ≤ T := by have := c.Tev; have := c.hro; omega
  have hc : Nat.Coprime (p ^ a) ((r + 1) * H) :=
    Nat.Coprime.pow_left a (Nat.Coprime.mul_right (bigle c.hp hpT (by omega) hCT)
      (c.bigH c.hp hpT))
  have h := c.E1
  rw [show B14 q * (r + 1) * H = B14 q * ((r + 1) * H) by ring] at h
  exact hc.dvd_of_dvd_mul_right h

/-- `q < T`: `B < T¹³`. -/
theorem B_lt_T13 (hqT : q < T) : B14 q < T ^ 13 := by
  have h2 := B14_lt (q := q) (by have := c.q3; omega)
  have hq1 : q + 1 ≤ T := by have := c.Tev; have := c.hqo; omega
  have h3 : (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) ≤ T ^ 13 := by
    calc (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) = (q + 1) ^ 13 := by ring
      _ ≤ T ^ 13 := Nat.pow_le_pow_left hq1 13
  omega

/-- `p > T`, `q, r < T`: `p^a ∣ B < T¹³ < p¹³`. -/
theorem cfg_bss (hpT : T < p) (hqT : q < T) (hrT : r < T) : False := by
  have h1 := Nat.le_of_dvd (B14_pos q) (c.pa_dvd_B hpT hrT)
  have h2 := c.B_lt_T13 hqT
  have h3 : T ^ 13 < p ^ 13 := Nat.pow_lt_pow_left hpT (by norm_num)
  have h4 : p ^ 13 ≤ p ^ a := Nat.pow_le_pow_right c.hp.pos c.ha
  omega

/-- `p > T > q`, `r ∣ A`: `G = gcd(p^a, B)` divides `Φ₇(q)` or `Φ₁₄(q)` (`p ∤ q + 1 ≤ T`, and no odd
prime divides both), so `G < (q + 1)⁶ ≤ T⁶ < p⁶`, `G ≤ p⁵`, and `p^a ≤ p G² H² < p¹¹ T² < p¹³`. -/
theorem bsb_rA (hpT : T < p) (hqT : q < T) (hrA : r ∣ A) : False := by
  have hq1 : 1 ≤ q := by have := c.q3; omega
  have hp2 : p ≠ 2 := by have := c.hpo; omega
  have hq1T : q + 1 ≤ T := by have := c.Tev; have := c.hqo; omega
  have hpq1 : ¬ p ∣ q + 1 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  obtain ⟨G, hG⟩ : ∃ G, G = Nat.gcd (p ^ a) (B14 q) := ⟨_, rfl⟩
  have hGp : G ∣ p ^ a := by rw [hG]; exact Nat.gcd_dvd_left _ _
  have hGF : G ≤ F7 q := by
    have e := B14_fac hq1
    have hc1 : Nat.Coprime G (q + 1) := Nat.Coprime.coprime_dvd_left hGp
      (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hpq1))
    have hG1 : G ∣ F7 q * E14 q := by
      have h1 : G ∣ (q + 1) * (F7 q * E14 q) := by
        rw [show (q + 1) * (F7 q * E14 q) = B14 q by rw [e]; ring, hG]
        exact Nat.gcd_dvd_right _ _
      exact hc1.dvd_of_dvd_mul_left h1
    by_cases hpF : p ∣ F7 q
    · have hpE : ¬ p ∣ E14 q := fun h => FE c.hp hp2 hq1 hpF h
      have h3 : Nat.Coprime G (E14 q) := Nat.Coprime.coprime_dvd_left hGp
        (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hpE))
      exact Nat.le_of_dvd (F7_pos q) (h3.dvd_of_dvd_mul_right hG1)
    · have h3 : Nat.Coprime G (F7 q) := Nat.Coprime.coprime_dvd_left hGp
        (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hpF))
      exact le_trans (Nat.le_of_dvd (E14_pos q) (h3.dvd_of_dvd_mul_left hG1)) (E14_le_F7 hq1)
  have hF6 : F7 q < p ^ 6 := by
    have h1 := F7_lt hq1
    have h2 : (q + 1) ^ 6 ≤ T ^ 6 := Nat.pow_le_pow_left hq1T 6
    have h3 : T ^ 6 < p ^ 6 := Nat.pow_lt_pow_left hpT (by norm_num)
    omega
  obtain ⟨j, -, hGj⟩ := (Nat.dvd_prime_pow c.hp).1 hGp
  have hj : j ≤ 5 := by
    by_contra hj
    have : p ^ 6 ≤ p ^ j := Nat.pow_le_pow_right c.hp.pos (by omega)
    omega
  have hG5 : G ≤ p ^ 5 := by rw [hGj]; exact Nat.pow_le_pow_right c.hp.pos hj
  have h := c.pa_le_G hrA
  rw [← hG] at h
  have hHp : H < p := by have := c.HT; omega
  have hHH : H * H < p * p := Nat.mul_lt_mul'' hHp hHp
  have h13 : p ^ 13 ≤ p ^ a := Nat.pow_le_pow_right c.hp.pos c.ha
  have hGG : G * G ≤ p ^ 5 * p ^ 5 := Nat.mul_le_mul hG5 hG5
  have h4 : p * (G * G) * (H * H) < p ^ 13 := by
    calc p * (G * G) * (H * H) ≤ p * (p ^ 5 * p ^ 5) * (H * H) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hGG)
      _ < p * (p ^ 5 * p ^ 5) * (p * p) :=
          Nat.mul_lt_mul_of_pos_left hHH (by have := c.hp.pos; positivity)
      _ = p ^ 13 := by ring
  omega

/-- `p > T > q`, `r > T`, `r ∣ B`: `A ∣ q¹³ T < T¹⁴` forces `a = 13` and `p ≤ 617`, and
`σ(p¹³) ∤ 392 q¹³` (kernel search `ok13ii`). -/
theorem bsb_rB (hpT : T < p) (hqT : q < T) (hrA : ¬ r ∣ A) : False := by
  have hAd := c.A_dvd hrA
  have hA_le : A ≤ q * q * q * q * q * q * q * q * q * q * q * q * q * T :=
    Nat.le_of_dvd (by have := c.q3; have := c.Tpos; positivity) hAd
  have hq13 : q * q * q * q * q * q * q * q * q * q * q * q * q * T < T ^ 14 := by
    calc q * q * q * q * q * q * q * q * q * q * q * q * q * T = q ^ 13 * T := by ring
      _ < T ^ 13 * T := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hqT (by norm_num)) c.Tpos
      _ = T ^ 14 := by ring
  have hAlt := c.Alt
  have ha13 : a = 13 := by
    by_contra h
    have h1 : p ^ 14 ≤ p ^ a := Nat.pow_le_pow_right c.hp.pos (by have := c.ha; omega)
    have h2 : T ^ 14 < p ^ 14 := Nat.pow_lt_pow_left hpT (by norm_num)
    omega
  have hT392 : T = 392 := by rw [c.hT, ha13]
  have hp617 : p ≤ 617 := by
    by_contra h
    have hp619 : 619 ≤ p := by have := c.hpo; omega
    have h1 : 1958747419203649579805180304743832859 ≤ p ^ 13 := by
      have := Nat.pow_le_pow_left hp619 13
      norm_num at this
      exact this
    rw [ha13] at hAlt
    have hq391 : q ≤ 391 := by omega
    have h3 : q * q * q * q * q * q * q * q * q * q * q * q * q ≤ 391 * 391 * 391 * 391 * 391 * 391 * 391 * 391 * 391 * 391 * 391 * 391 * 391 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq391 hq391) hq391) hq391) hq391) hq391) hq391) hq391) hq391) hq391) hq391) hq391) hq391
    rw [hT392] at hA_le
    omega
  have hs := ok13ii_true (by omega) hp617 c.hpo
  have hs2 := allOdd_spec hs q c.q3 (by omega) (by have := c.hqo; omega)
  simp only [bne_iff_ne, ne_eq] at hs2
  apply hs2
  rw [show gs p 13 = A by rw [c.hA, ha13], show (392 : ℕ) = T by rw [hT392]]
  exact Nat.mod_eq_zero_of_dvd hAd

/-- `p > T > q`, `r > T`. -/
theorem cfg_bsb (hpT : T < p) (hqT : q < T) (hrT : T < r) : False := by
  rcases c.rAB hrT with hrA | hrB
  · exact c.bsb_rA hpT hqT hrA
  · exact c.bsb_rB hpT hqT (fun h => c.not_both hrT h hrB)

end Ctx

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

/-! ### `p, q < T` -/

/-- `p, q < T`, `r ∣ A`: `p^a ≤ p G² H²` with `G = gcd(p^a, B)`. If `p ∤ Φ₇(q) Φ₁₄(q)`, then
`G ∣ q + 1` and `p^a < p T⁴`. Otherwise `p = 7` or `p ≡ 1 (mod 14)` (`p_mod7`), and `G < T⁶`:
for `p ≠ 7`, `p` divides only one of `q + 1`, `Φ₇(q)`, `Φ₁₄(q)`, each below `T⁶`; for `p = 7`,
`G ≤ 49 (q + 1)`. So `p^a < p T¹⁴`. The search `okPQ` ran: `A / gcd(A, q¹³ T)` divides `r`; if it
is `r` the search tried `(q, r)`; if it is `1`, then `r < T` (tried), since a prime `r > T` dividing
`A` would be `A / gcd(A, q¹³ T)`. -/
theorem pq_rA (hpT : p < T) (hqT : q < T) (hrA : r ∣ A) : False := by
  have hq1 : 1 ≤ q := by have := c.q3; omega
  have hp2 : p ≠ 2 := by have := c.hpo; omega
  have hq1T : q + 1 ≤ T := by have := c.Tev; have := c.hqo; omega
  obtain ⟨G, hG⟩ : ∃ G, G = Nat.gcd (p ^ a) (B14 q) := ⟨_, rfl⟩
  have h := c.pa_le_G hrA
  rw [← hG] at h
  have hHH : H * H < T * T := Nat.mul_lt_mul'' c.HT c.HT
  have e := B14_fac hq1
  have hGp : G ∣ p ^ a := by rw [hG]; exact Nat.gcd_dvd_left _ _
  have hGB : G ∣ (q + 1) * (F7 q * E14 q) := by
    rw [show (q + 1) * (F7 q * E14 q) = B14 q by rw [e]; ring, hG]
    exact Nat.gcd_dvd_right _ _
  have hb : p ^ a < p * T ^ 4 ∨ ((p = 7 ∨ p % 14 = 1) ∧ p ^ a < p * T ^ 14) := by
    by_cases hpFE : p ∣ F7 q * E14 q
    · right
      refine ⟨?_, ?_⟩
      · by_cases h7 : p = 7
        · exact Or.inl h7
        · have := p_mod7 c.hp h7 hq1 hpFE
          have := c.hpo
          right
          omega
      · have hG3 : G ∣ Nat.gcd (p ^ a) (q + 1) *
            (Nat.gcd (p ^ a) (F7 q) * Nat.gcd (p ^ a) (E14 q)) := by
          have h1 : G ∣ Nat.gcd (p ^ a) (q + 1) * Nat.gcd (p ^ a) (F7 q * E14 q) := by
            rw [hG, show B14 q = (q + 1) * (F7 q * E14 q) by rw [e]; ring]
            exact gcd_mul_dvd _ _ _
          exact h1.trans (Nat.mul_dvd_mul_left _ (gcd_mul_dvd _ _ _))
        have hpa0 : 0 < p ^ a := pow_pos c.hp.pos a
        have hpos : 0 < Nat.gcd (p ^ a) (q + 1) *
            (Nat.gcd (p ^ a) (F7 q) * Nat.gcd (p ^ a) (E14 q)) :=
          Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hpa0)
            (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hpa0) (Nat.gcd_pos_of_pos_left _ hpa0))
        have hle := Nat.le_of_dvd hpos hG3
        have g1 : Nat.gcd (p ^ a) (q + 1) ≤ q + 1 :=
          Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
        have g2 : Nat.gcd (p ^ a) (F7 q) ≤ F7 q := Nat.le_of_dvd (F7_pos q) (Nat.gcd_dvd_right _ _)
        have g3 : Nat.gcd (p ^ a) (E14 q) ≤ E14 q :=
          Nat.le_of_dvd (E14_pos q) (Nat.gcd_dvd_right _ _)
        have hF6 : F7 q < T ^ 6 := lt_of_lt_of_le (F7_lt hq1) (Nat.pow_le_pow_left hq1T 6)
        have hEF := E14_le_F7 hq1
        have hG6 : G ≤ T ^ 6 := by
          by_cases h7 : p = 7
          · have k2 : Nat.gcd (p ^ a) (F7 q) ≤ 7 := by rw [h7]; exact gcd7_le (F7_not49 q)
            have k3 : Nat.gcd (p ^ a) (E14 q) ≤ 7 := by rw [h7]; exact gcd7_le (E14_not49 hq1)
            have k4 : Nat.gcd (p ^ a) (q + 1) *
                (Nat.gcd (p ^ a) (F7 q) * Nat.gcd (p ^ a) (E14 q)) ≤ T * (7 * 7) :=
              Nat.mul_le_mul (le_trans g1 hq1T) (Nat.mul_le_mul k2 k3)
            have k5 : T * (7 * 7) ≤ T ^ 6 := by
              have h1 : 7 * 7 ≤ T ^ 5 :=
                le_trans (by have := c.T392; omega : 7 * 7 ≤ T) (Nat.le_self_pow (by norm_num) T)
              calc T * (7 * 7) ≤ T * T ^ 5 := Nat.mul_le_mul_left T h1
                _ = T ^ 6 := by ring
            omega
          · have k1 : Nat.gcd (p ^ a) (q + 1) = 1 := by
              apply Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 ?_)
              intro hpq
              rcases (Nat.Prime.dvd_mul c.hp).1 hpFE with hF | hE
              · exact QF c.hp hpq hF
              · exact h7 (QE c.hp hq1 hpq hE)
            rcases (Nat.Prime.dvd_mul c.hp).1 hpFE with hF | hE
            · have k3 : Nat.gcd (p ^ a) (E14 q) = 1 :=
                Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2
                  (fun h => FE c.hp hp2 hq1 hF h))
              rw [k1, k3] at hle
              omega
            · have k2 : Nat.gcd (p ^ a) (F7 q) = 1 :=
                Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2
                  (fun h => FE c.hp hp2 hq1 h hE))
              rw [k1, k2] at hle
              omega
        calc p ^ a ≤ p * (G * G) * (H * H) := h
          _ ≤ p * (T ^ 6 * T ^ 6) * (H * H) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hG6 hG6))
          _ < p * (T ^ 6 * T ^ 6) * (T * T) :=
              Nat.mul_lt_mul_of_pos_left hHH (by have := c.hp.pos; have := c.Tpos; positivity)
          _ = p * T ^ 14 := by ring
    · left
      have hc : Nat.Coprime G (F7 q * E14 q) := Nat.Coprime.coprime_dvd_left hGp
        (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hpFE))
      have hG1 : G ≤ T := le_trans (Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_right hGB)) hq1T
      calc p ^ a ≤ p * (G * G) * (H * H) := h
        _ ≤ p * (T * T) * (H * H) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hG1 hG1))
        _ < p * (T * T) * (T * T) :=
            Nat.mul_lt_mul_of_pos_left hHH (by have := c.hp.pos; have := c.Tpos; positivity)
        _ = p * T ^ 4 := by ring
  have hP := c.okPQ' hpT hb
  have hs := allOdd_spec hP q c.q3 (by have := c.Tev; omega) (by have := c.hqo; omega)
  have hA2 : A / Nat.gcd A (q * q * q * q * q * q * q * q * q * q * q * q * q * T) ∣ r := div_gcd_dvd c.Apos c.D1
  split at hs
  · rename_i h1
    simp only [beq_iff_eq] at h1
    simp only [Bool.and_eq_true] at hs
    rcases c.ne_T c.hro with hrT | hrT
    · exact c.chkF (allOdd_spec hs.1 r c.r3 (by have := c.Tev; omega) (by have := c.hro; omega))
    · have e := strip c.hr.pos hrA c.D1 (c.cop_qT c.hr c.hqr.symm hrT) c.Apos
      rw [h1] at e
      exact c.hr.one_lt.ne e
  · rename_i h1
    simp only [beq_iff_eq] at h1
    rcases (Nat.dvd_prime c.hr).1 hA2 with h | h
    · exact absurd h h1
    · rw [h] at hs
      exact c.chkF hs

/-- `p, q < T`, `r ∤ A`: `A ∣ q¹³ T`, so `p^a < T¹⁴` and `A / gcd(A, T) = q^α` with
`1 ≤ α ≤ 13`; the roots search tried `q`: `r = B / gcd(B, p^a T)` if `r > T`, every `r < T`
otherwise. -/
theorem pq_rB (hpT : p < T) (hqT : q < T) (hrA : ¬ r ∣ A) : False := by
  have hAd := c.A_dvd hrA
  have hb : p ^ a < T ^ 14 := by
    have h1 : A ≤ q * q * q * q * q * q * q * q * q * q * q * q * q * T := Nat.le_of_dvd (by have := c.q3; have := c.Tpos; positivity) hAd
    have h2 : q * q * q * q * q * q * q * q * q * q * q * q * q * T < T ^ 14 := by
      calc q * q * q * q * q * q * q * q * q * q * q * q * q * T = q ^ 13 * T := by ring
        _ < T ^ 13 * T := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hqT (by norm_num)) c.Tpos
        _ = T ^ 14 := by ring
    have h4 := c.Alt
    omega
  have hR := c.okRoots' hpT hb
  obtain ⟨k, hk, hM⟩ := c.M_pow hAd
  have hY := okRoots_k hR hk hM
  simp only [okY, okR, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hY
  obtain ⟨hY1, hY2⟩ := hY
  rcases c.ne_T c.hro with hrT | hrT
  · rcases hY2 with h | h
    · omega
    · exact c.chkF (allOdd_spec h r c.r3 (by have := c.Tev; omega) (by have := c.hro; omega))
  · have hrB : r ∣ B14 q := by
      rcases c.rAB hrT with h | h
      · exact absurd h hrA
      · exact h
    rw [strip c.hr.pos hrB c.D2 (c.cop_paT c.hr c.hpr.symm hrT) (B14_pos q)] at hY1
    exact c.chkF hY1

/-- `p, q < T`. -/
theorem cfg_pq (hpT : p < T) (hqT : q < T) : False := by
  by_cases hrA : r ∣ A
  · exact c.pq_rA hpT hqT hrA
  · exact c.pq_rB hpT hqT hrA

/-- Every configuration of `p, q, r` around `T` is impossible. -/
theorem elim : False := by
  rcases c.ne_T c.hqo with hqT | hqT
  · rcases c.ne_T c.hpo with hpT | hpT
    · exact c.cfg_pq hpT hqT
    · rcases c.ne_T c.hro with hrT | hrT
      · exact c.cfg_bss hpT hqT hrT
      · exact c.cfg_bsb hpT hqT hrT
  · exact c.cfg_qb hqT

end Ctx

/-! ## From `σ(n) ∣ n τ(n)` to the setting -/

theorem harmonic_dvd {p q r a : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hn : OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 13 * r)) :
    gs p a * B14 q * (r + 1) ∣ p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q) * r * (28 * (a + 1)) := by
  have hdvd : σ 1 (p ^ a * q ^ 13 * r) ∣ p ^ a * q ^ 13 * r * σ 0 (p ^ a * q ^ 13 * r) := by
    have h' := hn.2
    rwa [← sigma_one_apply, ← sigma_zero_apply] at h'
  have c1 : Nat.Coprime (p ^ a) (q ^ 13) := Nat.Coprime.pow a 13 ((Nat.coprime_primes hp hq).2 hpq)
  have c2 : Nat.Coprime (p ^ a * q ^ 13) r :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a ((Nat.coprime_primes hp hr).2 hpr))
      (Nat.Coprime.pow_left 13 ((Nat.coprime_primes hq hr).2 hqr))
  have s1 : ∀ x : ℕ, x.Prime → σ 1 x = x + 1 := fun x hx => by
    have := sigma_one_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    rw [this, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]
  have s0 : ∀ x : ℕ, x.Prime → σ 0 x = 2 := fun x hx => by
    have := sigma_zero_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    exact this
  have sq1 : σ 1 (q ^ 13) = B14 q := by
    rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, B14]
    ring
  rw [isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    sigma_one_apply_prime_pow hp, ← gs_eq_sum, sigma_zero_apply_prime_pow hp, sq1,
    sigma_zero_apply_prime_pow hq, s1 r hr, s0 r hr] at hdvd
  rw [show p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q) * r * (28 * (a + 1)) =
    p ^ a * q ^ 13 * r * ((a + 1) * (13 + 1) * 2) by ring]
  exact hdvd

/-- The step: no odd `p^a q¹³ r` (distinct primes, `a ≥ 13`) is harmonic. -/
theorem step_H1 : ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 13 ≤ a →
    Odd (p ^ a * q ^ 13 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 13 * r) := by
  intro p q r a hp hq hr hpq hpr hqr ha hodd hn
  obtain ⟨H, hH⟩ := harmonic_dvd hp hq hr hpq hpr hqr hn
  have hpodd : p % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat ((dvd_pow_self p (by omega)).mul_right (q ^ 13) |>.mul_right r))
  have hqodd : q % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat (((dvd_pow_self q (by norm_num)).mul_left (p ^ a)).mul_right r))
  have hrodd : r % 2 = 1 := Nat.odd_iff.1 (hodd.of_dvd_nat (Dvd.intro_left _ rfl))
  exact (Ctx.mk hp hq hr hpq hpr hqr hpodd hqodd hrodd ha rfl rfl hH).elim

end OreQ13

theorem OMA.solution : OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := OreQ13.step_H1
