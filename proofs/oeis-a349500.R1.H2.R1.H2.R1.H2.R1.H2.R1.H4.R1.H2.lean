import OMAReductions.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Step oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2
-- Credit: @chinwas

/-!
# No odd harmonic number has the form `p^a q¹⁷ r`

Step `H2` of the reduction
`oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1`: if
`p, q, r` are distinct odd primes and `a ≥ 17`, then `n = p^a q¹⁷ r` is not harmonic, that is,
`σ(n) ∤ n τ(n)`.

## Method

Write `A = σ(p^a) = 1 + p + ⋯ + p^a`, `B = σ(q¹⁷) = q¹⁷ + q¹⁶ + ⋯ + 1`, `C = r + 1` and
`T = τ(n) = 36(a + 1)`, and suppose `A B C H = p^a q¹⁷ r T` (`Ctx`). Then `0 < H < T`. Here
`B = (q + 1)(q² + q + 1)(q² - q + 1)(q⁶ + q³ + 1)(q⁶ - q³ + 1)` (`B18_fac`). A prime dividing two of the
five factors is `3`, and the two are among `q + 1`, `q² - q + 1`, `q⁶ - q³ + 1` or they are
`q² + q + 1` and `q⁶ + q³ + 1` (`cop1`, `cop3`, `cop2q`); `9` divides none of the last four
(`F3_not9`, `F6_not9`, `F9_not9`, `F18_not9`).

* `q² - q + 1 ≤ T` (`qF6`): the last four factors divide `B ∣ p^a r T`, so one of them is prime to `p`
  and to `r`, and divides `T`. Hence `q² < 2 T` and `(q - 1)² < T` (`qT`, `q1T`).
* `gcd(p^a, B) ≤ q⁶ + q³ + 1 < T⁴` (`G_le`): `p ≠ 3` divides at most one of the factors, and
  `gcd(3^a, B) ≤ 3⁴ (q + 1)`.
* `p^a < p T¹¹` (`pq_bound`). If `r < T`, `p^a ∣ gcd(p^a, B) gcd(p^a, r + 1) H`. If `r ∣ A`,
  `gcd(p^a, r + 1)² ≤ p^(a+1)` gives `p^a ≤ p gcd(p^a, B)² H²` (`pa_le_G`). Otherwise `A ∣ q¹⁷ T`.
  Hence `p < T` (`p_lt_T`) and `a ≤ 81`.
* The kernel runs over the odd `p < T` and the odd `q ≤ √T + 1` (`okPQ`, `srch`): `A / gcd(A, q¹⁷ T)`
  is `r` or `1`, and in the second case `r < T` or `r = B / gcd(B, p^a T)` (`elim`). The square
  root is computed by Newton's method (`iroot`) and checked (`rootOK`).
-/

namespace OreQ17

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

/-! ## `B = σ(q¹⁷) = (q + 1)(q² + q + 1)(q² - q + 1)(q⁶ + q³ + 1)(q⁶ - q³ + 1)`

The five factors are the cyclotomic polynomials `Φ₂, Φ₃, Φ₆, Φ₉, Φ₁₈` at `q`. Two of them have no
common prime factor other than `2` and `3`: one is `1` or `3` more than a multiple of the other
(`cop1`, `cop3`), or they differ by `2 q` or `2 q³` (`cop2q`). Also `9` divides none of the last four
(`F3_not9`, ...). -/

def B18 (q : ℕ) : ℕ :=
  q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q + q * q * q * q * q * q * q + q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1

theorem B18_cop (q : ℕ) : Nat.Coprime (B18 q) q := by
  rw [show B18 q = (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q + q * q * q * q * q * q * q + q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1) * q + 1 by rw [B18]; ring]
  exact (Nat.coprime_mul_right_add_left 1 q _).2 (Nat.coprime_one_left q)

theorem B18_gt (q : ℕ) : q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q < B18 q := by rw [B18]; omega

theorem B18_pos (q : ℕ) : 0 < B18 q := by rw [B18]; omega

/-- `q² + q + 1`. -/
def F3 (q : ℕ) : ℕ := q * q + q + 1

/-- `q² - q + 1`. -/
def F6 (q : ℕ) : ℕ := q * q - q + 1

/-- `q⁶ + q³ + 1`. -/
def F9 (q : ℕ) : ℕ := q * q * q * (q * q * q) + q * q * q + 1

/-- `q⁶ - q³ + 1`. -/
def F18 (q : ℕ) : ℕ := q * q * q * (q * q * q) - q * q * q + 1

theorem F6_cast {R : Type*} [CommRing R] (q : ℕ) : (F6 q : R) = (q : R) * q - q + 1 := by
  unfold F6
  rw [Nat.cast_add, Nat.cast_sub (Nat.le_mul_self q), Nat.cast_mul, Nat.cast_one]

theorem F18_cast {R : Type*} [CommRing R] (q : ℕ) :
    (F18 q : R) = (q : R) * q * q * (q * q * q) - q * q * q + 1 := by
  unfold F18
  rw [Nat.cast_add, Nat.cast_sub (Nat.le_mul_self (q * q * q))]
  push_cast
  ring

theorem B18_fac (q : ℕ) : B18 q = (q + 1) * F3 q * F6 q * F9 q * F18 q := by
  have h6 : (F6 q : ℤ) = (q : ℤ) * q - q + 1 := F6_cast q
  have h18 : (F18 q : ℤ) = (q : ℤ) * q * q * (q * q * q) - q * q * q + 1 := F18_cast q
  have e : ((B18 q : ℕ) : ℤ) = (((q + 1) * F3 q * F6 q * F9 q * F18 q : ℕ) : ℤ) := by
    push_cast
    rw [h6, h18]
    unfold B18 F3 F9
    push_cast
    ring
  exact_mod_cast e

/-- A prime dividing `x` and `x z + 1` divides `1`. -/
theorem cop1 {t x y : ℕ} (ht : t.Prime) (hx : t ∣ x) (hy : t ∣ y) (h : ∃ z, y = x * z + 1) :
    False := by
  obtain ⟨z, rfl⟩ := h
  have : t ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.mul_right hx z)).1 hy
  exact ht.one_lt.ne' (Nat.dvd_one.1 this)

/-- A prime other than `3` dividing `x` and `x z + 3` divides `3`. -/
theorem cop3 {t x y : ℕ} (ht : t.Prime) (ht3 : t ≠ 3) (hx : t ∣ x) (hy : t ∣ y)
    (h : ∃ z, y = x * z + 3) : False := by
  obtain ⟨z, rfl⟩ := h
  have : t ∣ 3 := (Nat.dvd_add_right (Dvd.dvd.mul_right hx z)).1 hy
  exact ht3 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_three).1 this)

/-- An odd prime dividing `x` and `y = x + 2 m`, with `y = m z + 1`, divides `1`. -/
theorem cop2q {t x y m : ℕ} (ht : t.Prime) (ht2 : t ≠ 2) (hx : t ∣ x) (hy : t ∣ y)
    (e : y = x + 2 * m) (h : ∃ z, y = m * z + 1) : False := by
  have h2m : t ∣ 2 * m := (Nat.dvd_add_right hx).1 (by rw [← e]; exact hy)
  have hm : t ∣ m := by
    rcases (Nat.Prime.dvd_mul ht).1 h2m with h' | h'
    · exact absurd ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).1 h') ht2
    · exact h'
  exact cop1 ht hm hy h

theorem e2_3 (q : ℕ) : ∃ z, F3 q = (q + 1) * z + 1 := ⟨q, by unfold F3; ring⟩

theorem e2_6 {q : ℕ} (hq : 2 ≤ q) : ∃ z, F6 q = (q + 1) * z + 3 := by
  refine ⟨q - 2, ?_⟩
  have h : (F6 q : ℤ) = (q : ℤ) * q - q + 1 := F6_cast q
  zify [hq]
  rw [h]
  ring

theorem e2_9 (q : ℕ) : ∃ z, F9 q = (q + 1) * z + 1 := by
  refine ⟨q * q * q * F6 q, ?_⟩
  have h : (F6 q : ℤ) = (q : ℤ) * q - q + 1 := F6_cast q
  zify
  rw [h]
  unfold F9
  push_cast
  ring

theorem cube2 {q : ℕ} (hq : 2 ≤ q) : 2 ≤ q * q * q := by
  have h1 : q ≤ q * q := Nat.le_mul_self q
  have h2 : q * q ≤ q * q * q := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem e2_18 {q : ℕ} (hq : 2 ≤ q) : ∃ z, F18 q = (q + 1) * z + 3 := by
  refine ⟨F6 q * (q * q * q - 2), ?_⟩
  have h6 : (F6 q : ℤ) = (q : ℤ) * q - q + 1 := F6_cast q
  have h18 : (F18 q : ℤ) = (q : ℤ) * q * q * (q * q * q) - q * q * q + 1 := F18_cast q
  zify [cube2 hq]
  rw [h6, h18]
  ring

theorem e3_9 {q : ℕ} (hq : 1 ≤ q) : ∃ z, F9 q = F3 q * z + 3 := by
  refine ⟨(q - 1) * (q * q * q + 2), ?_⟩
  zify [hq]
  unfold F9 F3
  push_cast
  ring

theorem e3_18 {q : ℕ} (hq : 1 ≤ q) : ∃ z, F18 q = F3 q * z + 1 := by
  refine ⟨q * q * q * (q - 1), ?_⟩
  have h18 : (F18 q : ℤ) = (q : ℤ) * q * q * (q * q * q) - q * q * q + 1 := F18_cast q
  zify [hq]
  rw [h18]
  unfold F3
  push_cast
  ring

theorem e6_9 (q : ℕ) : ∃ z, F9 q = F6 q * z + 1 := by
  refine ⟨q * q * q * (q + 1), ?_⟩
  have h6 : (F6 q : ℤ) = (q : ℤ) * q - q + 1 := F6_cast q
  zify
  rw [h6]
  unfold F9
  push_cast
  ring

theorem e6_18 {q : ℕ} (hq : 2 ≤ q) : ∃ z, F18 q = F6 q * z + 3 := by
  refine ⟨(q + 1) * (q * q * q - 2), ?_⟩
  have h6 : (F6 q : ℤ) = (q : ℤ) * q - q + 1 := F6_cast q
  have h18 : (F18 q : ℤ) = (q : ℤ) * q * q * (q * q * q) - q * q * q + 1 := F18_cast q
  zify [cube2 hq]
  rw [h6, h18]
  ring

theorem d3_6 (q : ℕ) : F3 q = F6 q + 2 * q := by
  have h6 : (F6 q : ℤ) = (q : ℤ) * q - q + 1 := F6_cast q
  zify
  rw [h6]
  unfold F3
  push_cast
  ring

theorem f3q (q : ℕ) : ∃ z, F3 q = q * z + 1 := ⟨q + 1, by unfold F3; ring⟩

theorem d9_18 (q : ℕ) : F9 q = F18 q + 2 * (q * q * q) := by
  have h18 : (F18 q : ℤ) = (q : ℤ) * q * q * (q * q * q) - q * q * q + 1 := F18_cast q
  zify
  rw [h18]
  unfold F9
  push_cast
  ring

theorem f9q (q : ℕ) : ∃ z, F9 q = q * q * q * z + 1 := ⟨q * q * q + 1, by unfold F9; ring⟩

theorem F6_le_F3 (q : ℕ) : F6 q ≤ F3 q := by rw [d3_6 q]; omega

theorem F3_le_F9 {q : ℕ} (hq : 1 ≤ q) : F3 q ≤ F9 q := by
  have h1 : q ≤ q * q := Nat.le_mul_self q
  have h2 : q * q ≤ q * q * q := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : q * q * q ≤ q * q * q * (q * q * q) := Nat.le_mul_self (q * q * q)
  unfold F3 F9
  omega

theorem F6_le_F18 {q : ℕ} (hq : 1 ≤ q) : F6 q ≤ F18 q := by
  have h1 : q * q ≤ q * q * q := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : q ≤ q * q := Nat.le_mul_self q
  have h3 : 1 ≤ q * q * q := by omega
  have h4 : q * q * q * 1 ≤ q * q * q * (q * q * q) := Nat.mul_le_mul_left _ h3
  have h5 : q * q * q * 2 ≤ q * q * q * (q * q * q) ∨ q * q * q = 1 := by
    rcases Nat.lt_or_ge (q * q * q) 2 with h | h
    · right; omega
    · left; exact Nat.mul_le_mul_left _ h
  unfold F6 F18
  omega

theorem F18_le_F9 (q : ℕ) : F18 q ≤ F9 q := by rw [d9_18 q]; omega

theorem F2_le_F9 (q : ℕ) : q + 1 ≤ F9 q := by
  have h1 : q ≤ q * q * q * (q * q * q) + q * q * q ∨ q = 0 := by
    rcases Nat.eq_zero_or_pos q with h | h
    · right; exact h
    · left
      have h2 : q ≤ q * q := Nat.le_mul_self q
      have h3 : q * q ≤ q * q * q := Nat.le_mul_of_pos_right _ h
      omega
  unfold F9
  omega

theorem F3_not9 (q : ℕ) : ¬ 9 ∣ F3 q := by
  intro h
  have key : ∀ x : ZMod 9, x * x + x + 1 ≠ 0 := by decide +kernel
  apply key (q : ZMod 9)
  have h0 := (ZMod.natCast_eq_zero_iff (F3 q) 9).2 h
  rw [F3] at h0
  push_cast at h0
  linear_combination h0

theorem F6_not9 (q : ℕ) : ¬ 9 ∣ F6 q := by
  intro h
  have key : ∀ x : ZMod 9, x * x - x + 1 ≠ 0 := by decide +kernel
  apply key (q : ZMod 9)
  have h0 := (ZMod.natCast_eq_zero_iff (F6 q) 9).2 h
  rw [F6_cast] at h0
  linear_combination h0

theorem F9_not9 (q : ℕ) : ¬ 9 ∣ F9 q := by
  intro h
  have key : ∀ x : ZMod 9, x * x * x * (x * x * x) + x * x * x + 1 ≠ 0 := by decide +kernel
  apply key (q : ZMod 9)
  have h0 := (ZMod.natCast_eq_zero_iff (F9 q) 9).2 h
  rw [F9] at h0
  push_cast at h0
  linear_combination h0

theorem F18_not9 (q : ℕ) : ¬ 9 ∣ F18 q := by
  intro h
  have key : ∀ x : ZMod 9, x * x * x * (x * x * x) - x * x * x + 1 ≠ 0 := by decide +kernel
  apply key (q : ZMod 9)
  have h0 := (ZMod.natCast_eq_zero_iff (F18 q) 9).2 h
  rw [F18_cast] at h0
  linear_combination h0

/-! ## The finite search

The search runs in the kernel. The integer square root is computed by Newton's method (`iroot`) and
checked (`rootOK`), so it needs no proof. -/

/-- `f x && f (x + 2) && ⋯` (`n` terms). -/
def allOdd (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | x, n + 1 => f x && allOdd f (x + 2) n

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

/-- `(q, r)` is not admissible, or `A B (r + 1) ∤ p^a q¹⁷ r T` (`Pa` stands for `p^a`). -/
def chk (p Pa A T q r : ℕ) : Bool :=
  q % 2 == 0 || r % 2 == 0 || q < 3 || r < 3 || q == r || q == p || r == p ||
    Pa * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T % (A * B18 q * (r + 1)) != 0

/-- The odd `q < 3 + 2 n`: `A / gcd(A, q¹⁷ T)` is `r`, or it is `1` and then `r < T` or
`r = B / gcd(B, p^a T)`. -/
def okQ (p Pa A T n : ℕ) : Bool :=
  allOdd (fun q => if A / Nat.gcd A (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T) == 1 then
      allOdd (fun r => chk p Pa A T q r) 3 (T / 2 - 1) &&
        chk p Pa A T q (B18 q / Nat.gcd (B18 q) (Pa * T))
    else chk p Pa A T q (A / Nat.gcd A (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T))) 3 n

/-- `p < T`: the loop over the odd `q ≤ √T + 1`. -/
def okPQ (p Pa A T : ℕ) : Bool := rootOK 2 T (iroot 2 T) && okQ p Pa A T (iroot 2 T / 2 + 1)

/-- One pair `(p, a)` with `p < T = 36 (a + 1)`: the loop over `q` unless `p^a ≥ p T¹¹`. -/
def okAP (p a : ℕ) : Bool :=
  decide (p * (36 * (a + 1)) ^ 11 ≤ p ^ a) || okPQ p (p ^ a) (gs p a) (36 * (a + 1))

/-- The odd `p ∈ [x, x + 2n)`, for one `a`. -/
def okAr (a x n : ℕ) : Bool := allOdd (fun p => okAP p a) x n

/-- The odd `p < T = 36 (a + 1)`, for one `a`. -/
def okA (a : ℕ) : Bool := okAr a 3 (18 * (a + 1) - 1)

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

/-- `rootOK 2 T y` and `(q - 1)² < T` give `q ≤ y + 1`. -/
theorem le_root1 {T y q : ℕ} (h : rootOK 2 T y = true) (hq : (q - 1) * (q - 1) < T) : q ≤ y + 1 := by
  simp only [rootOK, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hc
  have h1 : (y + 1) ^ 2 ≤ (q - 1) * (q - 1) := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

theorem chk_sound {p Pa A T q r : ℕ} (hq : q % 2 = 1) (hr : r % 2 = 1) (hq3 : 3 ≤ q)
    (hr3 : 3 ≤ r) (hqr : q ≠ r) (hpq : p ≠ q) (hpr : p ≠ r)
    (hd : A * B18 q * (r + 1) ∣ Pa * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T)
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

theorem okAll_spec : ∀ {a0 k : ℕ}, okAll a0 k = true → ∀ a, a0 ≤ a → a < a0 + k → okA a = true
  | a0, 0, _, a, h1, h2 => by omega
  | a0, k + 1, h, a, h1, h2 => by
    simp only [okAll, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact okAll_spec h.2 a (by omega) (by omega)

/-! ### Bounds on the exponent -/

theorem pow_big1 : ∀ M, 81 ≤ M → (36 * (M + 2)) ^ 11 ≤ 3 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : (36 * (M + 1 + 2)) ^ 11 ≤ 3 * (36 * (M + 2)) ^ 11 := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 81 := ⟨M - 81, by omega⟩
      ring_nf
      omega
    have e : 3 ^ (M + 1) = 3 * 3 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

/-- `p ≥ 3` and `p^a < p T¹¹` give `a ≤ 81`. -/
theorem a_le1 {p a : ℕ} (hp : 3 ≤ p) (h : p ^ a < p * (36 * (a + 1)) ^ 11) : a ≤ 81 := by
  by_contra hc
  obtain ⟨M, rfl⟩ : ∃ M, a = M + 1 := ⟨a - 1, by omega⟩
  rw [show p ^ (M + 1) = p * p ^ M by ring, show M + 1 + 1 = M + 2 by ring] at h
  have h1 : p ^ M < (36 * (M + 2)) ^ 11 := Nat.lt_of_mul_lt_mul_left h
  have h2 : 3 ^ M ≤ p ^ M := Nat.pow_le_pow_left hp M
  have h3 := pow_big1 M (by omega)
  omega

/-! ### Running the search -/

/-- The pairs `(p, a)` with odd `p < T` and `17 ≤ a ≤ 60`. -/
theorem srch1 {a p : ℕ} (hlo : 17 ≤ a) (hhi : a ≤ 60) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 36 * (a + 1)) : okAP p a = true := by
  have c1 : okAll 17 6 = true := by decide +kernel
  have c2 : okAll 23 10 = true := by decide +kernel
  have c3 : okAll 33 10 = true := by decide +kernel
  have c4 : okAll 43 9 = true := by decide +kernel
  have c5 : okAll 52 9 = true := by decide +kernel
  rcases Nat.lt_or_ge a 23 with h1 | h1
  · exact allOdd_spec (okAll_spec c1 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 33 with h2 | h2
  · exact allOdd_spec (okAll_spec c2 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 43 with h3 | h3
  · exact allOdd_spec (okAll_spec c3 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 52 with h4 | h4
  · exact allOdd_spec (okAll_spec c4 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c5 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- The pairs `(p, a)` with odd `p < T` and `61 ≤ a ≤ 81`. -/
theorem srch2 {a p : ℕ} (hlo : 61 ≤ a) (hhi : a ≤ 81) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 36 * (a + 1)) : okAP p a = true := by
  have c1 : okAll 61 7 = true := by decide +kernel
  have c2 : okAll 68 7 = true := by decide +kernel
  have c3 : okAll 75 6 = true := by decide +kernel
  have c4 : okAll 81 1 = true := by decide +kernel
  rcases Nat.lt_or_ge a 68 with h1 | h1
  · exact allOdd_spec (okAll_spec c1 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 75 with h2 | h2
  · exact allOdd_spec (okAll_spec c2 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 81 with h3 | h3
  · exact allOdd_spec (okAll_spec c3 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c4 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- Every pair `(p, a)` with odd `p < T` and `17 ≤ a ≤ 81`. -/
theorem srch {a p : ℕ} (hlo : 17 ≤ a) (hhi : a ≤ 81) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 36 * (a + 1)) : okAP p a = true := by
  rcases Nat.lt_or_ge a 61 with h1 | h1
  · exact srch1 (by omega) (by omega) hp3 hpo hpT
  exact srch2 (by omega) (by omega) hp3 hpo hpT

theorem okPQ_of {p a : ℕ} (ha : 17 ≤ a) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 36 * (a + 1)) (hb : p ^ a < p * (36 * (a + 1)) ^ 11) :
    okPQ p (p ^ a) (gs p a) (36 * (a + 1)) = true := by
  have h := srch ha (a_le1 hp3 hb) hp3 hpo hpT
  simp only [okAP, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h1 | h1
  · omega
  · exact h1

/-! ## The setting: `A B C H = p^a q¹⁷ r T` -/

/-- `x ⊥ n` gives `x¹⁷ ⊥ n`. -/
theorem cop17 {x n : ℕ} (h : Nat.Coprime x n) :
    Nat.Coprime (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x) n := by
  rw [show x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x = x ^ 17 by ring]
  exact Nat.Coprime.pow_left 17 h

/-- `n ⊥ x` gives `n ⊥ x¹⁷`. -/
theorem cop17r {x n : ℕ} (h : Nat.Coprime n x) :
    Nat.Coprime n (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x) := by
  rw [show x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x = x ^ 17 by ring]
  exact Nat.Coprime.pow_right 17 h

/-- `p^a q¹⁷ r` (odd, distinct primes, `a ≥ 17`) with `A B (r + 1) H = p^a q¹⁷ r T`. -/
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
  ha : 17 ≤ a
  hT : T = 36 * (a + 1)
  hA : A = gs p a
  hN : p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T = A * B18 q * (r + 1) * H

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

theorem p3 : 3 ≤ p := by have := c.hp.two_le; have := c.hpo; omega
theorem q3 : 3 ≤ q := by have := c.hq.two_le; have := c.hqo; omega
theorem r3 : 3 ≤ r := by have := c.hr.two_le; have := c.hro; omega
theorem T648 : 648 ≤ T := by have := c.ha; rw [c.hT]; omega
theorem Tev : T % 2 = 0 := by rw [c.hT]; omega
theorem Tpos : 0 < T := by have := c.T648; omega

theorem geom : (p - 1) * A + 1 = p ^ (a + 1) := by
  rw [c.hA]; exact gs_geom p (by have := c.p3; omega) a
theorem Alt : p ^ a < A := by rw [c.hA]; exact pow_lt_gs p a (by have := c.ha; omega)
theorem Apos : 0 < A := lt_of_le_of_lt (Nat.zero_le _) c.Alt
theorem pA : Nat.Coprime p A := by rw [c.hA]; exact (gs_coprime p a).symm
theorem paA : Nat.Coprime (p ^ a) A := Nat.Coprime.pow_left a c.pA

omit c in
theorem q17B : Nat.Coprime (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) (B18 q) := cop17 (B18_cop q).symm
omit c in
theorem rC : Nat.Coprime r (r + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right r)

theorem E1 : p ^ a ∣ B18 q * (r + 1) * H := by
  refine c.paA.dvd_of_dvd_mul_left
    (⟨q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * r * T, ?_⟩ : p ^ a ∣ A * (B18 q * (r + 1) * H))
  rw [show A * (B18 q * (r + 1) * H) = A * B18 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem E3 : r ∣ A * B18 q * H := by
  refine rC.dvd_of_dvd_mul_left
    (⟨p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * T, ?_⟩ : r ∣ (r + 1) * (A * B18 q * H))
  rw [show (r + 1) * (A * B18 q * H) = A * B18 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem D1 : A ∣ r * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T) := by
  refine c.paA.symm.dvd_of_dvd_mul_left
    (⟨B18 q * (r + 1) * H, ?_⟩ : A ∣ p ^ a * (r * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T)))
  rw [show p ^ a * (r * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T)) = p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T by ring, c.hN]
  ring

theorem D2 : B18 q ∣ r * (p ^ a * T) := by
  refine q17B.symm.dvd_of_dvd_mul_left
    (⟨A * (r + 1) * H, ?_⟩ : B18 q ∣ q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * (r * (p ^ a * T)))
  rw [show q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * (r * (p ^ a * T)) = p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T by ring, c.hN]
  ring

theorem Hpos : 0 < H := by
  rcases Nat.eq_zero_or_pos H with h | h
  · exfalso
    have e := c.hN
    rw [h, mul_zero] at e
    have : 0 < p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T := by
      have := c.hp.pos; have := c.hq.pos; have := c.hr.pos; have := c.Tpos; positivity
    omega
  · exact h

theorem HT : H < T := by
  by_contra hc
  have hc := not_lt.1 hc
  have h1 : p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r < A * B18 q * (r + 1) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' c.Alt (B18_gt q)) (by omega)
  have h2 := Nat.mul_lt_mul_of_pos_right h1 c.Tpos
  have h3 : A * B18 q * (r + 1) * T ≤ A * B18 q * (r + 1) * H := Nat.mul_le_mul_left _ hc
  have := c.hN
  omega

theorem bigH {t : ℕ} (ht : t.Prime) (htT : T < t) : Nat.Coprime t H :=
  big_cop ht c.Hpos (by have := c.HT; omega)
theorem bigT {t : ℕ} (ht : t.Prime) (htT : T < t) : Nat.Coprime t T := big_cop ht c.Tpos htT

theorem ne_T {t : ℕ} (ht : t % 2 = 1) : t < T ∨ T < t := by have := c.Tev; omega

/-- A prime `t > T`, `t ≠ p`, is prime to `p^a T`. -/
theorem cop_paT {t : ℕ} (ht : t.Prime) (htp : t ≠ p) (htT : T < t) :
    Nat.Coprime t (p ^ a * T) :=
  Nat.Coprime.mul_right (Nat.Coprime.pow_right a ((Nat.coprime_primes ht c.hp).2 htp))
    (c.bigT ht htT)

/-- A prime `t > T`, `t ≠ q`, is prime to `q¹⁷ T`. -/
theorem cop_qT {t : ℕ} (ht : t.Prime) (htq : t ≠ q) (htT : T < t) :
    Nat.Coprime t (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T) :=
  Nat.Coprime.mul_right (cop17r ((Nat.coprime_primes ht c.hq).2 htq)) (c.bigT ht htT)

theorem chkF (h : chk p (p ^ a) A T q r = true) : False :=
  chk_sound c.hqo c.hro c.q3 c.r3 c.hqr c.hpq c.hpr ⟨H, c.hN⟩ h

/-- A prime `r > T` divides `A` or `B`. -/
theorem rAB (hrT : T < r) : r ∣ A ∨ r ∣ B18 q :=
  (Nat.Prime.dvd_mul c.hr).1 ((c.bigH c.hr hrT).dvd_of_dvd_mul_right c.E3)

/-- `r ∣ A`: `A = r A₁` with `A₁ ∣ q¹⁷ T`. -/
theorem rA_split (hrA : r ∣ A) :
    ∃ A1, A = r * A1 ∧ A1 ∣ q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T ∧ 1 ≤ A1 := by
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
theorem E1g : p ^ a ∣ Nat.gcd (p ^ a) (B18 q) * Nat.gcd (p ^ a) (r + 1) * H := dvd_gcd_gcd c.E1

/-- `r ∣ A`: `p^a ≤ p G² H²` with `G = gcd(p^a, B)`, from `p^a ∣ G D H` and `D² ≤ p^(a+1)`. -/
theorem pa_le_G (hrA : r ∣ A) :
    p ^ a ≤ p * (Nat.gcd (p ^ a) (B18 q) * Nat.gcd (p ^ a) (B18 q)) * (H * H) := by
  obtain ⟨A1, hA1, -, h1⟩ := c.rA_split hrA
  obtain ⟨-, hD2⟩ := c.rA_D hA1 h1
  obtain ⟨G, hG⟩ : ∃ G, G = Nat.gcd (p ^ a) (B18 q) := ⟨_, rfl⟩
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

/-- `r ∤ A`: `A ∣ q¹⁷ T`. -/
theorem A_dvd (hrA : ¬ r ∣ A) : A ∣ q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T :=
  ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrA).symm.dvd_of_dvd_mul_left c.D1

theorem okPQ' (hpT : p < T) (hb : p ^ a < p * T ^ 11) : okPQ p (p ^ a) A T = true := by
  have h := okPQ_of c.ha c.p3 c.hpo (by rw [← c.hT]; exact hpT) (by rw [← c.hT]; exact hb)
  rw [← c.hT, ← c.hA] at h
  exact h

end Ctx

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

/-! ### `q² < 2 T` and `p^a < p T¹¹` -/

/-- `q² - q + 1 ≤ T`. The factors `q² + q + 1`, `q² - q + 1`, `q⁶ + q³ + 1`, `q⁶ - q³ + 1` divide
`B ∣ p^a r T`. A prime dividing `q² + q + 1` or `q⁶ + q³ + 1` divides neither `q² - q + 1` nor
`q⁶ - q³ + 1`, and a prime other than `3` dividing two factors of one pair does not exist
(`cop1`, `cop3`, `cop2q`). As `p ≠ r`, one of the four factors is prime to `p` and to `r`, so it
divides `T`; the smallest of them is `q² - q + 1`. -/
theorem qF6 : F6 q ≤ T := by
  have hq1 : 1 ≤ q := by have := c.q3; omega
  have hq2 : 2 ≤ q := by have := c.q3; omega
  have hp2 : p ≠ 2 := by have := c.hpo; omega
  have hr2 : r ≠ 2 := by have := c.hro; omega
  have hD : B18 q ∣ p ^ a * r * T := by
    have h := c.D2
    rwa [show r * (p ^ a * T) = p ^ a * r * T by ring] at h
  have hF : ∀ F, F ∣ B18 q → ¬ p ∣ F → ¬ r ∣ F → F ≤ T := by
    intro F hFB hpF hrF
    have c1 : Nat.Coprime F (p ^ a * r) :=
      Nat.Coprime.mul_right
        (Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hpF).symm)
        ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrF).symm
    exact Nat.le_of_dvd c.Tpos (c1.dvd_of_dvd_mul_left (hFB.trans hD))
  have hfac := B18_fac q
  have h3B : F3 q ∣ B18 q := ⟨(q + 1) * F6 q * F9 q * F18 q, by rw [hfac]; ring⟩
  have h6B : F6 q ∣ B18 q := ⟨(q + 1) * F3 q * F9 q * F18 q, by rw [hfac]; ring⟩
  have h9B : F9 q ∣ B18 q := ⟨(q + 1) * F3 q * F6 q * F18 q, by rw [hfac]; ring⟩
  have h18B : F18 q ∣ B18 q := ⟨(q + 1) * F3 q * F6 q * F9 q, by rw [hfac]; ring⟩
  have l3 := F6_le_F3 q
  have l9 : F6 q ≤ F9 q := le_trans l3 (F3_le_F9 hq1)
  have l18 := F6_le_F18 hq1
  have X1 : ∀ t, t.Prime → t ≠ 2 → t ∣ F3 q → t ∣ F6 q → False :=
    fun t ht ht2 h3 h6 => cop2q ht ht2 h6 h3 (d3_6 q) (f3q q)
  have X2 : ∀ t, t.Prime → t ∣ F3 q → t ∣ F18 q → False :=
    fun t ht h3 h18 => cop1 ht h3 h18 (e3_18 hq1)
  have X3 : ∀ t, t.Prime → t ∣ F9 q → t ∣ F6 q → False :=
    fun t ht h9 h6 => cop1 ht h6 h9 (e6_9 q)
  have X4 : ∀ t, t.Prime → t ≠ 2 → t ∣ F9 q → t ∣ F18 q → False :=
    fun t ht ht2 h9 h18 => cop2q ht ht2 h18 h9 (d9_18 q) (f9q q)
  have W1 : ∀ t, t.Prime → t ≠ 3 → t ∣ F3 q → t ∣ F9 q → False :=
    fun t ht ht3 h3 h9 => cop3 ht ht3 h3 h9 (e3_9 hq1)
  have W2 : ∀ t, t.Prime → t ≠ 3 → t ∣ F6 q → t ∣ F18 q → False :=
    fun t ht ht3 h6 h18 => cop3 ht ht3 h6 h18 (e6_18 hq2)
  have Y6 : ∀ t, t.Prime → t ≠ 2 → (t ∣ F3 q ∨ t ∣ F9 q) → ¬ t ∣ F6 q :=
    fun t ht ht2 h h6 => h.elim (fun h3 => X1 t ht ht2 h3 h6) (fun h9 => X3 t ht h9 h6)
  have Y18 : ∀ t, t.Prime → t ≠ 2 → (t ∣ F3 q ∨ t ∣ F9 q) → ¬ t ∣ F18 q :=
    fun t ht ht2 h h18 => h.elim (fun h3 => X2 t ht h3 h18) (fun h9 => X4 t ht ht2 h9 h18)
  by_cases hp1 : p ∣ F3 q ∨ p ∣ F9 q
  · have hp6 := Y6 p c.hp hp2 hp1
    have hp18 := Y18 p c.hp hp2 hp1
    by_cases hr1 : r ∣ F3 q ∨ r ∣ F9 q
    · exact hF (F6 q) h6B hp6 (Y6 r c.hr hr2 hr1)
    · have hr3 : ¬ r ∣ F3 q := fun h => hr1 (Or.inl h)
      have hr9 : ¬ r ∣ F9 q := fun h => hr1 (Or.inr h)
      by_cases hp3 : p = 3
      · have hr3' : r ≠ 3 := fun h => c.hpr (hp3.trans h.symm)
        by_cases hr6 : r ∣ F6 q
        · have := hF (F18 q) h18B hp18 (fun h => W2 r c.hr hr3' hr6 h)
          omega
        · exact hF (F6 q) h6B hp6 hr6
      · by_cases hp3' : p ∣ F3 q
        · have := hF (F9 q) h9B (fun h => W1 p c.hp hp3 hp3' h) hr9
          omega
        · have := hF (F3 q) h3B hp3' hr3
          omega
  · have hp3 : ¬ p ∣ F3 q := fun h => hp1 (Or.inl h)
    have hp9 : ¬ p ∣ F9 q := fun h => hp1 (Or.inr h)
    by_cases hr3 : r ∣ F3 q
    · by_cases hr3' : r = 3
      · have hp3'' : p ≠ 3 := fun h => c.hpr (h.trans hr3'.symm)
        have hr6 := Y6 r c.hr hr2 (Or.inl hr3)
        have hr18 := Y18 r c.hr hr2 (Or.inl hr3)
        by_cases hp6 : p ∣ F6 q
        · have := hF (F18 q) h18B (fun h => W2 p c.hp hp3'' hp6 h) hr18
          omega
        · exact hF (F6 q) h6B hp6 hr6
      · have := hF (F9 q) h9B hp9 (fun h => W1 r c.hr hr3' hr3 h)
        omega
    · have := hF (F3 q) h3B hp3 hr3
      omega

/-- `q² < 2 T`, from `q² - q + 1 ≤ T` (`qF6`) and `q ≥ 3`. -/
theorem qT : q * q < 2 * T := by
  have h := c.qF6
  have h1 : q ≤ q * q := Nat.le_mul_self q
  have h3 : 3 * q ≤ q * q := Nat.mul_le_mul_right q c.q3
  unfold F6 at h
  omega

/-- `(q - 1)² < T`, from `q² - q + 1 ≤ T` (`qF6`). -/
theorem q1T : (q - 1) * (q - 1) < T := by
  have h := c.qF6
  have h1 : q ≤ q * q := Nat.le_mul_self q
  have hq1 : 1 ≤ q := by have := c.q3; omega
  have e : (q - 1) * (q - 1) + 2 * q = q * q + 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  unfold F6 at h
  omega

/-- `gcd(p^a, B) ≤ q⁶ + q³ + 1`. If `p ≠ 3`, `p` divides at most one of the five factors, and the
gcd divides that one (or the last); `q⁶ + q³ + 1` is the largest. If `p = 3`, `9` divides none of
the last four factors, so the gcd is at most `3⁴ (q + 1)`. -/
theorem G_le : Nat.gcd (p ^ a) (B18 q) ≤ F9 q := by
  have hq1 : 1 ≤ q := by have := c.q3; omega
  have hq2 : 2 ≤ q := by have := c.q3; omega
  have hp2 : p ≠ 2 := by have := c.hpo; omega
  have hfac := B18_fac q
  have l2 := F2_le_F9 q
  have l3 := F3_le_F9 hq1
  have l6 : F6 q ≤ F9 q := le_trans (F6_le_F3 q) l3
  have l18 := F18_le_F9 q
  by_cases hp3 : p = 3
  · subst hp3
    have hg : ∀ F, ¬ 9 ∣ F → Nat.gcd (3 ^ a) F ≤ 3 := by
      intro F hF
      obtain ⟨i, -, he⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 (Nat.gcd_dvd_left (3 ^ a) F)
      have hi : i ≤ 1 := by
        by_contra h
        apply hF
        have h9 : 9 ∣ 3 ^ i := by
          rw [show (9 : ℕ) = 3 ^ 2 by norm_num]
          exact pow_dvd_pow 3 (by omega)
        rw [← he] at h9
        exact h9.trans (Nat.gcd_dvd_right _ _)
      rw [he]
      calc 3 ^ i ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) hi
        _ = 3 := by norm_num
    have hd : Nat.gcd (3 ^ a) (B18 q) ∣ Nat.gcd (3 ^ a) (q + 1) * Nat.gcd (3 ^ a) (F3 q) *
        Nat.gcd (3 ^ a) (F6 q) * Nat.gcd (3 ^ a) (F9 q) * Nat.gcd (3 ^ a) (F18 q) := by
      rw [hfac]
      refine (Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans (mul_dvd_mul_right ?_ _)
      refine (Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans (mul_dvd_mul_right ?_ _)
      refine (Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans (mul_dvd_mul_right ?_ _)
      exact Nat.gcd_mul_right_dvd_mul_gcd _ _ _
    have gp : ∀ F, 0 < Nat.gcd (3 ^ a) F := fun F => Nat.gcd_pos_of_pos_left _ (by positivity)
    have h0 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (gp (q + 1)) (gp (F3 q)))
      (gp (F6 q))) (gp (F9 q))) (gp (F18 q))
    have hle := Nat.le_of_dvd h0 hd
    have g2 : Nat.gcd (3 ^ a) (q + 1) ≤ q + 1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
    have g3 := hg _ (F3_not9 q)
    have g6 := hg _ (F6_not9 q)
    have g9 := hg _ (F9_not9 q)
    have g18 := hg _ (F18_not9 q)
    have f1 : 9 * q ≤ q * q * q := by
      have : 3 * 3 ≤ q * q := Nat.mul_le_mul c.q3 c.q3
      calc 9 * q = 3 * 3 * q := by norm_num
        _ ≤ q * q * q := Nat.mul_le_mul_right q this
    have f2 : 27 * (q * q * q) ≤ q * q * q * (q * q * q) := by
      have : 27 ≤ q * q * q := by have := c.q3; omega
      exact Nat.mul_le_mul_right _ this
    have h81 : (q + 1) * 3 * 3 * 3 * 3 ≤ F9 q := by
      unfold F9
      have := c.q3
      omega
    calc Nat.gcd (3 ^ a) (B18 q) ≤ Nat.gcd (3 ^ a) (q + 1) * Nat.gcd (3 ^ a) (F3 q) *
          Nat.gcd (3 ^ a) (F6 q) * Nat.gcd (3 ^ a) (F9 q) * Nat.gcd (3 ^ a) (F18 q) := hle
      _ ≤ (q + 1) * 3 * 3 * 3 * 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul g2 g3) g6) g9) g18
      _ ≤ F9 q := h81
  · have key : ∀ X Y : ℕ, B18 q = X * Y → 0 < X → ¬ p ∣ Y → Nat.gcd (p ^ a) (B18 q) ≤ X := by
      intro X Y e hX hY
      have hc : Nat.Coprime (Nat.gcd (p ^ a) (B18 q)) Y :=
        Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _)
          (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hY))
      have hd : Nat.gcd (p ^ a) (B18 q) ∣ X * Y := by rw [← e]; exact Nat.gcd_dvd_right _ _
      exact Nat.le_of_dvd hX (hc.dvd_of_dvd_mul_right hd)
    have nd4 : ∀ w x y z : ℕ, ¬ p ∣ w → ¬ p ∣ x → ¬ p ∣ y → ¬ p ∣ z → ¬ p ∣ w * x * y * z := by
      intro w x y z hw hx hy hz h
      rcases (Nat.Prime.dvd_mul c.hp).1 h with k1 | k1
      · rcases (Nat.Prime.dvd_mul c.hp).1 k1 with k2 | k2
        · rcases (Nat.Prime.dvd_mul c.hp).1 k2 with k3 | k3
          · exact hw k3
          · exact hx k3
        · exact hy k2
      · exact hz k1
    by_cases h2 : p ∣ q + 1
    · have := key (q + 1) (F3 q * F6 q * F9 q * F18 q) (by rw [hfac]; ring) (by omega)
        (nd4 _ _ _ _ (fun h => cop1 c.hp h2 h (e2_3 q)) (fun h => cop3 c.hp hp3 h2 h (e2_6 hq2))
          (fun h => cop1 c.hp h2 h (e2_9 q)) (fun h => cop3 c.hp hp3 h2 h (e2_18 hq2)))
      omega
    by_cases h3 : p ∣ F3 q
    · have := key (F3 q) ((q + 1) * F6 q * F9 q * F18 q) (by rw [hfac]; ring) (by unfold F3; omega)
        (nd4 _ _ _ _ h2 (fun h => cop2q c.hp hp2 h h3 (d3_6 q) (f3q q))
          (fun h => cop3 c.hp hp3 h3 h (e3_9 hq1)) (fun h => cop1 c.hp h3 h (e3_18 hq1)))
      omega
    by_cases h6 : p ∣ F6 q
    · have := key (F6 q) ((q + 1) * F3 q * F9 q * F18 q) (by rw [hfac]; ring) (by unfold F6; omega)
        (nd4 _ _ _ _ h2 h3 (fun h => cop1 c.hp h6 h (e6_9 q)) (fun h => cop3 c.hp hp3 h6 h (e6_18 hq2)))
      omega
    by_cases h9 : p ∣ F9 q
    · exact key (F9 q) ((q + 1) * F3 q * F6 q * F18 q) (by rw [hfac]; ring) (by unfold F9; omega)
        (nd4 _ _ _ _ h2 h3 h6 (fun h => cop2q c.hp hp2 h h9 (d9_18 q) (f9q q)))
    · have := key (F18 q) ((q + 1) * F3 q * F6 q * F9 q) (by rw [hfac]; ring) (by unfold F18; omega)
        (nd4 _ _ _ _ h2 h3 h6 h9)
      omega

/-- `p^a < p T¹¹`. With `q² < 2 T` (`qT`) and `G = gcd(p^a, B) ≤ q⁶ + q³ + 1 < T⁴` (`G_le`): if
`r < T`, `p^a ≤ G (r + 1) H < T⁶` (`E1g`); if `r ∣ A`, `p^a ≤ p G² H² < p T¹⁰` (`pa_le_G`); otherwise
`p^a < A ≤ q¹⁷ T < 2⁸ T¹⁰` (`A_dvd`). -/
theorem pq_bound : p ^ a < p * T ^ 11 := by
  have hQ := c.qT
  have hT0 := c.Tpos
  have hT6 := c.T648
  have hH := c.HT
  have hq3 := c.q3
  have hp3 := c.p3
  have hqT : q < T := by
    have h3 : 3 * q ≤ q * q := Nat.mul_le_mul_right q c.q3
    omega
  have hG : Nat.gcd (p ^ a) (B18 q) ≤ T ^ 4 := by
    have h1 := c.G_le
    have e : F9 q = (q * q) ^ 3 + q * (q * q) + 1 := by unfold F9; ring
    have h2 : (q * q) ^ 3 < (2 * T) ^ 3 := Nat.pow_lt_pow_left hQ (by norm_num)
    have h3 : q * (q * q) ≤ (q * q) ^ 3 := by
      have a1 : q ≤ q * q := Nat.le_mul_self q
      calc q * (q * q) ≤ (q * q) * (q * q) := Nat.mul_le_mul_right _ a1
        _ ≤ (q * q) * (q * q) * (q * q) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
        _ = (q * q) ^ 3 := by ring
    have h4 : (2 * T) ^ 3 = 8 * T ^ 3 := by ring
    have h5 : T ^ 3 * 648 ≤ T ^ 4 := by
      rw [show T ^ 4 = T ^ 3 * T by ring]
      exact Nat.mul_le_mul_left _ hT6
    omega
  have hpT : T ^ 10 ≤ p * T ^ 11 := by
    calc T ^ 10 = 1 * T ^ 10 := (one_mul _).symm
      _ ≤ p * T ^ 11 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hT0 (by norm_num))
  rcases c.ne_T c.hro with hrT | hrT
  · -- `r < T`
    have hpa : 0 < p ^ a := pow_pos c.hp.pos a
    have hD : Nat.gcd (p ^ a) (r + 1) ≤ T :=
      le_trans (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) (by have := c.Tev; have := c.hro; omega)
    have hE := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hpa)
      (Nat.gcd_pos_of_pos_left _ hpa)) c.Hpos) c.E1g
    have h1 : Nat.gcd (p ^ a) (B18 q) * Nat.gcd (p ^ a) (r + 1) * H ≤ T ^ 4 * T * H :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hG hD)
    have h2 : T ^ 4 * T * H < T ^ 4 * T * T :=
      Nat.mul_lt_mul_of_pos_left hH (Nat.mul_pos (pow_pos hT0 4) hT0)
    have h3 : T ^ 4 * T * T ≤ T ^ 10 := by
      calc T ^ 4 * T * T = T ^ 6 := by ring
        _ ≤ T ^ 10 := Nat.pow_le_pow_right hT0 (by norm_num)
    omega
  by_cases hrA : r ∣ A
  · -- `r ∣ A`
    have h := c.pa_le_G hrA
    have hGG : Nat.gcd (p ^ a) (B18 q) * Nat.gcd (p ^ a) (B18 q) ≤ T ^ 8 := by
      have h1 := Nat.mul_le_mul hG hG
      have e : T ^ 4 * T ^ 4 = T ^ 8 := by ring
      omega
    have hHH : H * H < T * T := Nat.mul_lt_mul'' hH hH
    have hpos : 0 < p * T ^ 8 := Nat.mul_pos (by omega) (pow_pos hT0 8)
    calc p ^ a ≤ p * (Nat.gcd (p ^ a) (B18 q) * Nat.gcd (p ^ a) (B18 q)) * (H * H) := h
      _ ≤ p * T ^ 8 * (H * H) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left p hGG)
      _ < p * T ^ 8 * (T * T) := Nat.mul_lt_mul_of_pos_left hHH hpos
      _ = p * T ^ 10 := by ring
      _ ≤ p * T ^ 11 := Nat.mul_le_mul_left p (Nat.pow_le_pow_right hT0 (by norm_num))
  · -- `r ∤ A`: `A ∣ q¹⁷ T`
    have h1 : A ≤ q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T := Nat.le_of_dvd (by have := c.Tpos; positivity) (c.A_dvd hrA)
    have h2 := c.Alt
    have h17 : q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T < 256 * T ^ 10 := by
      calc q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T = (q * q) ^ 8 * q * T := by ring
        _ < (2 * T) ^ 8 * T * T := Nat.mul_lt_mul_of_pos_right
            (Nat.mul_lt_mul'' (Nat.pow_lt_pow_left hQ (by norm_num)) hqT) hT0
        _ = 256 * T ^ 10 := by ring
    have h3 : 256 * T ^ 10 ≤ p * T ^ 11 := by
      calc 256 * T ^ 10 ≤ T * T ^ 10 := Nat.mul_le_mul_right _ (by omega)
        _ = 1 * T ^ 11 := by ring
        _ ≤ p * T ^ 11 := Nat.mul_le_mul_right _ (by omega)
    omega

/-- `p < T`: otherwise `p^a ≥ p¹² ≥ p T¹¹`. -/
theorem p_lt_T : p < T := by
  rcases c.ne_T c.hpo with h | h
  · exact h
  · exfalso
    have h1 := c.pq_bound
    have h2 : p * T ^ 11 ≤ p ^ a := by
      calc p * T ^ 11 ≤ p * p ^ 11 := Nat.mul_le_mul_left p (Nat.pow_le_pow_left h.le 11)
        _ = p ^ 12 := by ring
        _ ≤ p ^ a := Nat.pow_le_pow_right c.hp.pos (by have := c.ha; omega)
    omega

/-- The search `okPQ`: `A / gcd(A, q¹⁷ T)` divides `r`; if it is `r` the search tried `(q, r)`;
if it is `1`, then `r < T` (tried) or `r ∣ B` and `r = B / gcd(B, p^a T)` (tried). -/
theorem elim : False := by
  have hP := c.okPQ' c.p_lt_T c.pq_bound
  simp only [okPQ, Bool.and_eq_true] at hP
  obtain ⟨hR, hP⟩ := hP
  have hqy := le_root1 hR c.q1T
  have hs := allOdd_spec hP q c.q3 (by omega) (by have := c.hqo; omega)
  have hA2 : A / Nat.gcd A (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T) ∣ r := div_gcd_dvd c.Apos c.D1
  split at hs
  · rename_i h1
    simp only [beq_iff_eq] at h1
    simp only [Bool.and_eq_true] at hs
    rcases c.ne_T c.hro with hrT | hrT
    · exact c.chkF (allOdd_spec hs.1 r c.r3 (by have := c.Tev; omega) (by have := c.hro; omega))
    · rcases c.rAB hrT with hrA | hrB
      · have e := strip c.hr.pos hrA c.D1 (c.cop_qT c.hr c.hqr.symm hrT) c.Apos
        rw [h1] at e
        exact c.hr.one_lt.ne e
      · have e := strip c.hr.pos hrB c.D2 (c.cop_paT c.hr c.hpr.symm hrT) (B18_pos q)
        rw [e] at hs
        exact c.chkF hs.2
  · rename_i h1
    simp only [beq_iff_eq] at h1
    rcases (Nat.dvd_prime c.hr).1 hA2 with h | h
    · exact absurd h h1
    · rw [h] at hs
      exact c.chkF hs

end Ctx

/-! ## From `σ(n) ∣ n τ(n)` to the setting -/

theorem harmonic_dvd {p q r a : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hn : OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 17 * r)) :
    gs p a * B18 q * (r + 1) ∣ p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * (36 * (a + 1)) := by
  have hdvd : σ 1 (p ^ a * q ^ 17 * r) ∣ p ^ a * q ^ 17 * r * σ 0 (p ^ a * q ^ 17 * r) := by
    have h' := hn.2
    rwa [← sigma_one_apply, ← sigma_zero_apply] at h'
  have c1 : Nat.Coprime (p ^ a) (q ^ 17) := Nat.Coprime.pow a 17 ((Nat.coprime_primes hp hq).2 hpq)
  have c2 : Nat.Coprime (p ^ a * q ^ 17) r :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a ((Nat.coprime_primes hp hr).2 hpr))
      (Nat.Coprime.pow_left 17 ((Nat.coprime_primes hq hr).2 hqr))
  have s1 : ∀ x : ℕ, x.Prime → σ 1 x = x + 1 := fun x hx => by
    have := sigma_one_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    rw [this, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]
  have s0 : ∀ x : ℕ, x.Prime → σ 0 x = 2 := fun x hx => by
    have := sigma_zero_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    exact this
  have sq1 : σ 1 (q ^ 17) = B18 q := by
    rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, B18]
    ring
  rw [isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    sigma_one_apply_prime_pow hp, ← gs_eq_sum, sigma_zero_apply_prime_pow hp, sq1,
    sigma_zero_apply_prime_pow hq, s1 r hr, s0 r hr] at hdvd
  rw [show p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * (36 * (a + 1)) =
    p ^ a * q ^ 17 * r * ((a + 1) * (17 + 1) * 2) by ring]
  exact hdvd

/-- The step: no odd `p^a q¹⁷ r` (distinct primes, `a ≥ 17`) is harmonic. -/
theorem step_H1 : ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 17 ≤ a →
    Odd (p ^ a * q ^ 17 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 17 * r) := by
  intro p q r a hp hq hr hpq hpr hqr ha hodd hn
  obtain ⟨H, hH⟩ := harmonic_dvd hp hq hr hpq hpr hqr hn
  have hpodd : p % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat ((dvd_pow_self p (by omega)).mul_right (q ^ 17) |>.mul_right r))
  have hqodd : q % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat (((dvd_pow_self q (by norm_num)).mul_left (p ^ a)).mul_right r))
  have hrodd : r % 2 = 1 := Nat.odd_iff.1 (hodd.of_dvd_nat (Dvd.intro_left _ rfl))
  exact (Ctx.mk hp hq hr hpq hpr hqr hpodd hqodd hrodd ha rfl rfl hH).elim

end OreQ17

theorem OMA.solution : OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := OreQ17.step_H1
