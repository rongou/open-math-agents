import OMAReductions.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @chinwas

/-!
# No odd harmonic number has the form `p^a q⁹ r`

Step `H2` of the reduction `oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1`:
if `p, q, r` are distinct odd primes and `a ≥ 9`, then `n = p^a q⁹ r` is not harmonic, that is,
`σ(n) ∤ n τ(n)`.

## Method

Write `A = σ(p^a) = 1 + p + ⋯ + p^a`, `B = σ(q⁹) = (q + 1) Φ₅(q) Φ₁₀(q)` with
`Φ₅(q) = q⁴ + q³ + q² + q + 1` and `Φ₁₀(q) = q⁴ - q³ + q² - q + 1`, `C = r + 1` and
`T = τ(n) = 20(a + 1)`, and suppose `A B C H = p^a q⁹ r T` (`Ctx`). Then `0 < H < T`, and a prime
above `T` is prime to `H` and to `T`. No prime equals `T`, so each of `p, q, r` is below or above
`T`; `Ctx.elim` treats the cases. No prime divides `q + 1` and `Φ₅(q)` (`QF`), no odd prime divides
`Φ₅(q)` and `Φ₁₀(q)` (`FE`), a prime dividing `q + 1` and `Φ₁₀(q)` is `5` (`QE`), and `25` divides
neither `Φ₅(q)` nor `Φ₁₀(q)`.

* `q > T` (`cfg_qb`): the three factors of `B` exceed `T` and divide `p^a r T`, so each is divisible
  by `p` or `r`. Then one of `p, r` divides `q + 1` and `Φ₁₀(q)`, so it is `5`, and
  `Φ₁₀(q) ≤ 5 T < 5 q < Φ₁₀(q)` (`qb_core`). No search.
* `p > T > q`:
  * `r < T` (`cfg_bss`): `p^a ∣ B < T⁹ < p⁹`.
  * `r > T`, `r ∣ A` (`bsb_rA`): `a ≤ 17` and `B / gcd(B, T) = p^j` with `4 ≤ j ≤ 8`; the kernel
    tries these (`ok9i`).
  * `r > T`, `r ∣ B` (`bsb_rB`): `A ∣ q⁹ T < T¹⁰` forces `a = 9` and `p ≤ 357`, and
    `σ(p⁹) ∤ 200 q⁹` (`ok9ii_true`).
* `p, q < T` (`cfg_pq`): `gcd(p^a, B) ≤ T⁴` (`G_le`), so `p^a < T¹¹` (`pq_bound`), and the kernel
  runs over the odd `q < T` (`okPQ`): `A / gcd(A, q⁹ T)` is `r` or `1`; in the second case `r < T`
  or `r = B / gcd(B, p^a T)`.

The search covers `9 ≤ a ≤ 73` (`srch`). Roots in the kernel use Newton's method (`iroot`) and
every result is checked (`rootOK`).
-/
namespace OreQ9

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

/-! ## `B = σ(q⁹) = (q + 1)(q⁴ + q³ + q² + q + 1)(q⁴ - q³ + q² - q + 1)` -/

def B10 (q : ℕ) : ℕ :=
  q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q +
    q * q * q * q * q * q * q + q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1

theorem B10_geom {q : ℕ} (hq : 1 ≤ q) :
    (q - 1) * B10 q + 1 = q * q * q * q * q * q * q * q * q * q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel, B10]
  ring

theorem B10_cop (q : ℕ) : Nat.Coprime (B10 q) q := by
  rw [show B10 q = (q * q * q * q * q * q * q * q + q * q * q * q * q * q * q +
    q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1) * q + 1 by rw [B10]; ring]
  exact (Nat.coprime_mul_right_add_left 1 q _).2 (Nat.coprime_one_left q)

theorem B10_gt (q : ℕ) : q * q * q * q * q * q * q * q * q < B10 q := by rw [B10]; omega

theorem B10_pos (q : ℕ) : 0 < B10 q := by rw [B10]; omega

theorem B10_lt {q : ℕ} (hq : 1 ≤ q) :
    B10 q < (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) *
      (q + 1) := by
  have e : (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) =
      B10 q + (8 * (q * q * q * q * q * q * q * q) + 35 * (q * q * q * q * q * q * q) +
        83 * (q * q * q * q * q * q) + 125 * (q * q * q * q * q) + 125 * (q * q * q * q) +
        83 * (q * q * q) + 35 * (q * q) + 8 * q) := by rw [B10]; ring
  omega

/-- `Φ₅(q) = q⁴ + q³ + q² + q + 1`. -/
def F5 (q : ℕ) : ℕ := q * q * q * q + q * q * q + q * q + q + 1

/-- `Φ₁₀(q) = q⁴ - q³ + q² - q + 1`, written without subtraction below `q`. -/
def E10 (q : ℕ) : ℕ := q * q * q * (q - 1) + q * (q - 1) + 1

theorem B10_fac {q : ℕ} (hq : 1 ≤ q) : B10 q = (q + 1) * F5 q * E10 q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [B10, F5, E10, Nat.add_sub_cancel]
  ring

/-- `E10 q` as an integer polynomial. -/
theorem E10_int {q : ℕ} (hq : 1 ≤ q) :
    (E10 q : ℤ) = (q : ℤ) ^ 4 - (q : ℤ) ^ 3 + (q : ℤ) ^ 2 - (q : ℤ) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [E10, Nat.add_sub_cancel]
  push_cast
  ring

theorem E10_le_F5 {q : ℕ} (hq : 1 ≤ q) : E10 q ≤ F5 q := by
  have h : (E10 q : ℤ) ≤ (F5 q : ℤ) := by
    rw [E10_int hq, F5]
    push_cast
    have h0 : (0 : ℤ) ≤ q := by positivity
    nlinarith [mul_nonneg (mul_nonneg h0 h0) h0]
  exact_mod_cast h

theorem E10_big {q : ℕ} (hq : 2 ≤ q) : 5 * q < E10 q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
  rw [E10, show k + 2 - 1 = k + 1 by omega]
  ring_nf
  omega

theorem F5_lt {q : ℕ} (hq : 1 ≤ q) : F5 q < (q + 1) ^ 4 := by
  have e : (q + 1) ^ 4 = F5 q + (3 * (q * q * q) + 5 * (q * q) + 3 * q) := by rw [F5]; ring
  omega

/-- No prime divides both `q + 1` and `Φ₅(q) = (q + 1)(q³ + q) + 1`. -/
theorem QF {t q : ℕ} (ht : t.Prime) (h1 : t ∣ q + 1) (h2 : t ∣ F5 q) : False := by
  have e : F5 q = (q + 1) * (q * q * q + q) + 1 := by rw [F5]; ring
  rw [e] at h2
  have : t ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.mul_right h1 _)).1 h2
  exact ht.one_lt.ne' (Nat.dvd_one.1 this)

/-- A prime dividing `q + 1` and `Φ₁₀(q)` is `5`: `Φ₁₀(q) = (q + 1)(q³ - 2q² + 3q - 4) + 5`. -/
theorem QE {t q : ℕ} (ht : t.Prime) (hq : 1 ≤ q) (h1 : t ∣ q + 1) (h2 : t ∣ E10 q) : t = 5 := by
  have i1 : (t : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by exact_mod_cast h1
  have i2 : (t : ℤ) ∣ (E10 q : ℤ) := by exact_mod_cast h2
  have i3 : (t : ℤ) ∣ 5 := by
    have e : (5 : ℤ) = (E10 q : ℤ) - ((q + 1 : ℕ) : ℤ) *
        ((q : ℤ) ^ 3 - 2 * (q : ℤ) ^ 2 + 3 * (q : ℤ) - 4) := by
      rw [E10_int hq]; push_cast; ring
    rw [e]
    exact dvd_sub i2 (Dvd.dvd.mul_right i1 _)
  have : t ∣ 5 := by exact_mod_cast i3
  exact (Nat.prime_dvd_prime_iff_eq ht (by norm_num)).1 this

/-- No odd prime divides both `Φ₅(q)` and `Φ₁₀(q)`: `2 q = Φ₅(q) (q - q²) + Φ₁₀(q) (q² + q)`. -/
theorem FE {t q : ℕ} (ht : t.Prime) (ht2 : t ≠ 2) (hq : 1 ≤ q) (h1 : t ∣ F5 q)
    (h2 : t ∣ E10 q) : False := by
  have i1 : (t : ℤ) ∣ (F5 q : ℤ) := by exact_mod_cast h1
  have i2 : (t : ℤ) ∣ (E10 q : ℤ) := by exact_mod_cast h2
  have i3 : (t : ℤ) ∣ 2 * (q : ℤ) := by
    have e : 2 * (q : ℤ) = (F5 q : ℤ) * ((q : ℤ) - (q : ℤ) * q) +
        (E10 q : ℤ) * ((q : ℤ) * q + q) := by
      rw [E10_int hq, F5]; push_cast; ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_right i1 _) (Dvd.dvd.mul_right i2 _)
  have i4 : t ∣ 2 * q := by exact_mod_cast i3
  rcases (Nat.Prime.dvd_mul ht).1 i4 with h | h
  · exact ht2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).1 h)
  · have e : F5 q = q * (q * q * q + q * q + q + 1) + 1 := by rw [F5]; ring
    rw [e] at h1
    have : t ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.mul_right h _)).1 h1
    exact ht.one_lt.ne' (Nat.dvd_one.1 this)

theorem F5_not25 (q : ℕ) : ¬ 25 ∣ F5 q := by
  intro h
  have key : ∀ x : ZMod 25, x * x * x * x + x * x * x + x * x + x + 1 ≠ 0 := by decide +kernel
  apply key (q : ZMod 25)
  have h0 := (ZMod.natCast_eq_zero_iff (F5 q) 25).2 h
  rw [F5] at h0
  push_cast at h0
  exact h0

theorem E10_not25 {q : ℕ} (hq : 1 ≤ q) : ¬ 25 ∣ E10 q := by
  intro h
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have key : ∀ x : ZMod 25,
      (x + 1) * (x + 1) * (x + 1) * x + (x + 1) * x + 1 ≠ 0 := by decide +kernel
  apply key (k : ZMod 25)
  have h0 := (ZMod.natCast_eq_zero_iff (E10 (k + 1)) 25).2 h
  rw [E10, Nat.add_sub_cancel] at h0
  push_cast at h0
  exact h0

/-- `gcd(k, m n) ∣ gcd(k, m) gcd(k, n)`. -/
theorem gcd_mul_dvd (k m n : ℕ) : Nat.gcd k (m * n) ∣ Nat.gcd k m * Nat.gcd k n := by
  have h1 : Nat.gcd k (m * n) ∣ Nat.gcd (Nat.gcd k (m * n)) m * Nat.gcd (Nat.gcd k (m * n)) n :=
    Nat.dvd_gcd_mul_gcd_iff_dvd_mul.2 (Nat.gcd_dvd_right _ _)
  exact h1.trans (Nat.mul_dvd_mul (Nat.gcd_dvd_gcd_of_dvd_left _ (Nat.gcd_dvd_left _ _))
    (Nat.gcd_dvd_gcd_of_dvd_left _ (Nat.gcd_dvd_left _ _)))

/-- `gcd(5^a, x) ≤ 5` when `25 ∤ x`. -/
theorem gcd5_le {a x : ℕ} (h : ¬ 25 ∣ x) : Nat.gcd (5 ^ a) x ≤ 5 := by
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).1 (Nat.gcd_dvd_left (5 ^ a) x)
  have hj1 : j ≤ 1 := by
    by_contra hc
    apply h
    have h25 : 25 ∣ Nat.gcd (5 ^ a) x := by
      rw [hj, show (25 : ℕ) = 5 ^ 2 by norm_num]
      exact pow_dvd_pow 5 (by omega)
    exact h25.trans (Nat.gcd_dvd_right _ _)
  rw [hj]
  calc 5 ^ j ≤ 5 ^ 1 := Nat.pow_le_pow_right (by norm_num) hj1
    _ = 5 := by norm_num

/-- `3^a > 20 (a + 1)` for `a ≥ 9`. -/
theorem pow3_big : ∀ a, 9 ≤ a → 20 * (a + 1) < 3 ^ a := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    rw [pow_succ]
    omega

/-! ## The finite search

The search runs in the kernel. Integer roots are computed by Newton's method (`iroot`) and every
use is guarded by a check (`rootOK`), so none of them needs a proof. -/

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

/-- `(q, r)` is not admissible, or `A B (r + 1) ∤ p^a q⁹ r T` (`Pa` stands for `p^a`). -/
def chk (p Pa A T q r : ℕ) : Bool :=
  q % 2 == 0 || r % 2 == 0 || q < 3 || r < 3 || q == r || q == p || r == p ||
    Pa * (q * q * q * q * q * q * q * q * q) * r * T % (A * B10 q * (r + 1)) != 0

/-- `p, q < T`: `A / gcd(A, q⁹ T)` is `r`, or it is `1` and then `r < T` or
`r = B / gcd(B, p^a T)`. -/
def okPQ (p Pa A T : ℕ) : Bool :=
  allOdd (fun q => if A / Nat.gcd A (q * q * q * q * q * q * q * q * q * T) == 1 then
      allOdd (fun r => chk p Pa A T q r) 3 (T / 2 - 1) &&
        chk p Pa A T q (B10 q / Nat.gcd (B10 q) (Pa * T))
    else chk p Pa A T q (A / Nat.gcd A (q * q * q * q * q * q * q * q * q * T))) 3 (T / 2 - 1)

/-- One pair `(p, a)` with `p < T = 20 (a + 1)`: the loop over `q < T` unless `p^a ≥ T¹¹`. -/
def okAP (p a : ℕ) : Bool :=
  decide ((20 * (a + 1)) ^ 11 ≤ p ^ a) || okPQ p (p ^ a) (gs p a) (20 * (a + 1))

/-- The odd `p ∈ [x, x + 2n)`, for one `a`. -/
def okAr (a x n : ℕ) : Bool := allOdd (fun p => okAP p a) x n

/-- The odd `p < T = 20 (a + 1)`, for one `a`. -/
def okA (a : ℕ) : Bool := okAr a 3 (10 * (a + 1) - 1)

def okAll (a0 : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => okA a0 && okAll (a0 + 1) k

/-- `p > T > q`, `r ∣ A`: `p^j = B / gcd(B, T)` with `j ∈ {4, …, 8}` and `r = A / gcd(A, q⁹ T)`. -/
def ok9iP (a q p : ℕ) : Bool :=
  chk p (p ^ a) (gs p a) (20 * (a + 1)) q
    (gs p a / Nat.gcd (gs p a) (q * q * q * q * q * q * q * q * q * (20 * (a + 1))))

def ok9iM (a q M : ℕ) : Bool :=
  allBelow (fun k => rootOK (k + 4) M (iroot (k + 4) M) &&
    (iroot (k + 4) M ^ (k + 4) != M || ok9iP a q (iroot (k + 4) M))) 5

def ok9i (a : ℕ) : Bool :=
  allOdd (fun q => ok9iM a q (B10 q / Nat.gcd (B10 q) (20 * (a + 1)))) 3 (10 * (a + 1) - 1)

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
    (hd : A * B10 q * (r + 1) ∣ Pa * (q * q * q * q * q * q * q * q * q) * r * T)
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

/-- `M = y^(j+4)` (`j < 5`): `ok9iP` ran for `y`. -/
theorem ok9iM_spec {a q M y j : ℕ} (h : ok9iM a q M = true) (hj : j < 5)
    (hM : M = y ^ (j + 4)) : ok9iP a q y = true := by
  have h1 := allBelow_spec h j hj
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h1
  obtain ⟨hr, h2⟩ := h1
  have hy : iroot (j + 4) M = y := rootOK_eq (by omega) hr hM.symm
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

theorem pow_big1 : ∀ M, 74 ≤ M → (20 * (M + 1)) ^ 11 ≤ 3 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : (20 * (M + 1 + 1)) ^ 11 ≤ 3 * (20 * (M + 1)) ^ 11 := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 74 := ⟨M - 74, by omega⟩
      ring_nf
      omega
    have e : 3 ^ (M + 1) = 3 * 3 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

/-- `p^a < T¹¹` gives `a ≤ 73`. -/
theorem a_le1 {p a : ℕ} (hp3 : 3 ≤ p) (h : p ^ a < (20 * (a + 1)) ^ 11) : a ≤ 73 := by
  by_contra hc
  have h2 : 3 ^ a ≤ p ^ a := Nat.pow_le_pow_left hp3 a
  have h3 := pow_big1 a (by omega)
  omega

/-! ### Running the search

Each `decide +kernel` checks its part in an auxiliary lemma at once, so the kernel runs the parts
one after another and its peak memory is that of one part. The kernel's work counts against the
heartbeats of the enclosing theorem, so the parts are spread over several theorems. -/

/-- `9 ≤ a ≤ 9`. -/
theorem srchA {a p : ℕ} (hlo : 9 ≤ a) (hhi : a ≤ 9) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 20 * (a + 1)) : okAP p a = true := by
  have c1 : okAr 9 3 30 = true := by decide +kernel
  have c2 : okAr 9 63 30 = true := by decide +kernel
  have c3 : okAr 9 123 30 = true := by decide +kernel
  have c4 : okAr 9 183 9 = true := by decide +kernel
  obtain rfl : a = 9 := by omega
  rcases Nat.lt_or_ge p 63 with g1 | g1
  · exact allOdd_spec c1 p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge p 123 with g2 | g2
  · exact allOdd_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge p 183 with g3 | g3
  · exact allOdd_spec c3 p g2 (by omega) (by omega)
  exact allOdd_spec c4 p g3 (by omega) (by omega)

/-- `10 ≤ a ≤ 10`. -/
theorem srchB {a p : ℕ} (hlo : 10 ≤ a) (hhi : a ≤ 10) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 20 * (a + 1)) : okAP p a = true := by
  have c1 : okAr 10 3 27 = true := by decide +kernel
  have c2 : okAr 10 57 27 = true := by decide +kernel
  have c3 : okAr 10 111 27 = true := by decide +kernel
  have c4 : okAr 10 165 27 = true := by decide +kernel
  have c5 : okAr 10 219 1 = true := by decide +kernel
  obtain rfl : a = 10 := by omega
  rcases Nat.lt_or_ge p 57 with g1 | g1
  · exact allOdd_spec c1 p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge p 111 with g2 | g2
  · exact allOdd_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge p 165 with g3 | g3
  · exact allOdd_spec c3 p g2 (by omega) (by omega)
  rcases Nat.lt_or_ge p 219 with g4 | g4
  · exact allOdd_spec c4 p g3 (by omega) (by omega)
  exact allOdd_spec c5 p g4 (by omega) (by omega)

/-- `11 ≤ a ≤ 11`. -/
theorem srchC {a p : ℕ} (hlo : 11 ≤ a) (hhi : a ≤ 11) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 20 * (a + 1)) : okAP p a = true := by
  have c1 : okAr 11 3 25 = true := by decide +kernel
  have c2 : okAr 11 53 25 = true := by decide +kernel
  have c3 : okAr 11 103 25 = true := by decide +kernel
  have c4 : okAr 11 153 25 = true := by decide +kernel
  have c5 : okAr 11 203 19 = true := by decide +kernel
  obtain rfl : a = 11 := by omega
  rcases Nat.lt_or_ge p 53 with g1 | g1
  · exact allOdd_spec c1 p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge p 103 with g2 | g2
  · exact allOdd_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge p 153 with g3 | g3
  · exact allOdd_spec c3 p g2 (by omega) (by omega)
  rcases Nat.lt_or_ge p 203 with g4 | g4
  · exact allOdd_spec c4 p g3 (by omega) (by omega)
  exact allOdd_spec c5 p g4 (by omega) (by omega)

/-- `12 ≤ a ≤ 12`. -/
theorem srchD {a p : ℕ} (hlo : 12 ≤ a) (hhi : a ≤ 12) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 20 * (a + 1)) : okAP p a = true := by
  have c1 : okAr 12 3 23 = true := by decide +kernel
  have c2 : okAr 12 49 23 = true := by decide +kernel
  have c3 : okAr 12 95 23 = true := by decide +kernel
  have c4 : okAr 12 141 60 = true := by decide +kernel
  obtain rfl : a = 12 := by omega
  rcases Nat.lt_or_ge p 49 with g1 | g1
  · exact allOdd_spec c1 p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge p 95 with g2 | g2
  · exact allOdd_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge p 141 with g3 | g3
  · exact allOdd_spec c3 p g2 (by omega) (by omega)
  exact allOdd_spec c4 p g3 (by omega) (by omega)

/-- `13 ≤ a ≤ 14`. -/
theorem srchE {a p : ℕ} (hlo : 13 ≤ a) (hhi : a ≤ 14) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 20 * (a + 1)) : okAP p a = true := by
  have c1 : okAr 13 3 21 = true := by decide +kernel
  have c2 : okAr 13 45 21 = true := by decide +kernel
  have c3 : okAr 13 87 97 = true := by decide +kernel
  have c4 : okAr 14 3 20 = true := by decide +kernel
  have c5 : okAr 14 43 20 = true := by decide +kernel
  have c6 : okAr 14 83 109 = true := by decide +kernel
  rcases Nat.lt_or_ge a 14 with h1 | h1
  · obtain rfl : a = 13 := by omega
    rcases Nat.lt_or_ge p 45 with g1 | g1
    · exact allOdd_spec c1 p hp3 (by omega) (by omega)
    rcases Nat.lt_or_ge p 87 with g2 | g2
    · exact allOdd_spec c2 p g1 (by omega) (by omega)
    exact allOdd_spec c3 p g2 (by omega) (by omega)
  obtain rfl : a = 14 := by omega
  rcases Nat.lt_or_ge p 43 with g4 | g4
  · exact allOdd_spec c4 p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge p 83 with g5 | g5
  · exact allOdd_spec c5 p g4 (by omega) (by omega)
  exact allOdd_spec c6 p g5 (by omega) (by omega)

/-- `15 ≤ a ≤ 17`. -/
theorem srchF {a p : ℕ} (hlo : 15 ≤ a) (hhi : a ≤ 17) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 20 * (a + 1)) : okAP p a = true := by
  have c1 : okAr 15 3 18 = true := by decide +kernel
  have c2 : okAr 15 39 141 = true := by decide +kernel
  have c3 : okAr 16 3 17 = true := by decide +kernel
  have c4 : okAr 16 37 152 = true := by decide +kernel
  have c5 : okAr 17 3 16 = true := by decide +kernel
  have c6 : okAr 17 35 163 = true := by decide +kernel
  rcases Nat.lt_or_ge a 16 with h1 | h1
  · obtain rfl : a = 15 := by omega
    rcases Nat.lt_or_ge p 39 with g1 | g1
    · exact allOdd_spec c1 p hp3 (by omega) (by omega)
    exact allOdd_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge a 17 with h3 | h3
  · obtain rfl : a = 16 := by omega
    rcases Nat.lt_or_ge p 37 with g3 | g3
    · exact allOdd_spec c3 p hp3 (by omega) (by omega)
    exact allOdd_spec c4 p g3 (by omega) (by omega)
  obtain rfl : a = 17 := by omega
  rcases Nat.lt_or_ge p 35 with g5 | g5
  · exact allOdd_spec c5 p hp3 (by omega) (by omega)
  exact allOdd_spec c6 p g5 (by omega) (by omega)

/-- `18 ≤ a ≤ 22`. -/
theorem srchG {a p : ℕ} (hlo : 18 ≤ a) (hhi : a ≤ 22) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 20 * (a + 1)) : okAP p a = true := by
  have c1 : okAr 18 3 15 = true := by decide +kernel
  have c2 : okAr 18 33 174 = true := by decide +kernel
  have c3 : okAr 19 3 49 = true := by decide +kernel
  have c4 : okAr 19 101 150 = true := by decide +kernel
  have c5 : okAll 20 1 = true := by decide +kernel
  have c6 : okAll 21 1 = true := by decide +kernel
  have c7 : okAll 22 1 = true := by decide +kernel
  rcases Nat.lt_or_ge a 19 with h1 | h1
  · obtain rfl : a = 18 := by omega
    rcases Nat.lt_or_ge p 33 with g1 | g1
    · exact allOdd_spec c1 p hp3 (by omega) (by omega)
    exact allOdd_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge a 20 with h3 | h3
  · obtain rfl : a = 19 := by omega
    rcases Nat.lt_or_ge p 101 with g3 | g3
    · exact allOdd_spec c3 p hp3 (by omega) (by omega)
    exact allOdd_spec c4 p g3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 21 with h5 | h5
  · exact allOdd_spec (okAll_spec c5 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 22 with h6 | h6
  · exact allOdd_spec (okAll_spec c6 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c7 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- `23 ≤ a ≤ 30`. -/
theorem srchH {a p : ℕ} (hlo : 23 ≤ a) (hhi : a ≤ 30) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 20 * (a + 1)) : okAP p a = true := by
  have c1 : okAll 23 1 = true := by decide +kernel
  have c2 : okAll 24 1 = true := by decide +kernel
  have c3 : okAll 25 1 = true := by decide +kernel
  have c4 : okAll 26 1 = true := by decide +kernel
  have c5 : okAll 27 1 = true := by decide +kernel
  have c6 : okAll 28 1 = true := by decide +kernel
  have c7 : okAll 29 2 = true := by decide +kernel
  rcases Nat.lt_or_ge a 24 with h1 | h1
  · exact allOdd_spec (okAll_spec c1 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 25 with h2 | h2
  · exact allOdd_spec (okAll_spec c2 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 26 with h3 | h3
  · exact allOdd_spec (okAll_spec c3 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 27 with h4 | h4
  · exact allOdd_spec (okAll_spec c4 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 28 with h5 | h5
  · exact allOdd_spec (okAll_spec c5 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 29 with h6 | h6
  · exact allOdd_spec (okAll_spec c6 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c7 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- `31 ≤ a ≤ 43`. -/
theorem srchI {a p : ℕ} (hlo : 31 ≤ a) (hhi : a ≤ 43) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 20 * (a + 1)) : okAP p a = true := by
  have c1 : okAll 31 2 = true := by decide +kernel
  have c2 : okAll 33 2 = true := by decide +kernel
  have c3 : okAll 35 2 = true := by decide +kernel
  have c4 : okAll 37 2 = true := by decide +kernel
  have c5 : okAll 39 3 = true := by decide +kernel
  have c6 : okAll 42 2 = true := by decide +kernel
  rcases Nat.lt_or_ge a 33 with h1 | h1
  · exact allOdd_spec (okAll_spec c1 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 35 with h2 | h2
  · exact allOdd_spec (okAll_spec c2 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 37 with h3 | h3
  · exact allOdd_spec (okAll_spec c3 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 39 with h4 | h4
  · exact allOdd_spec (okAll_spec c4 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 42 with h5 | h5
  · exact allOdd_spec (okAll_spec c5 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c6 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- `44 ≤ a ≤ 63`. -/
theorem srchJ {a p : ℕ} (hlo : 44 ≤ a) (hhi : a ≤ 63) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 20 * (a + 1)) : okAP p a = true := by
  have c1 : okAll 44 2 = true := by decide +kernel
  have c2 : okAll 46 4 = true := by decide +kernel
  have c3 : okAll 50 4 = true := by decide +kernel
  have c4 : okAll 54 4 = true := by decide +kernel
  have c5 : okAll 58 3 = true := by decide +kernel
  have c6 : okAll 61 3 = true := by decide +kernel
  rcases Nat.lt_or_ge a 46 with h1 | h1
  · exact allOdd_spec (okAll_spec c1 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 50 with h2 | h2
  · exact allOdd_spec (okAll_spec c2 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 54 with h3 | h3
  · exact allOdd_spec (okAll_spec c3 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 58 with h4 | h4
  · exact allOdd_spec (okAll_spec c4 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 61 with h5 | h5
  · exact allOdd_spec (okAll_spec c5 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c6 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- `64 ≤ a ≤ 73`. -/
theorem srchK {a p : ℕ} (hlo : 64 ≤ a) (hhi : a ≤ 73) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 20 * (a + 1)) : okAP p a = true := by
  have c1 : okAll 64 3 = true := by decide +kernel
  have c2 : okAll 67 3 = true := by decide +kernel
  have c3 : okAll 70 3 = true := by decide +kernel
  have c4 : okAll 73 1 = true := by decide +kernel
  rcases Nat.lt_or_ge a 67 with h1 | h1
  · exact allOdd_spec (okAll_spec c1 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 70 with h2 | h2
  · exact allOdd_spec (okAll_spec c2 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 73 with h3 | h3
  · exact allOdd_spec (okAll_spec c3 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c4 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- Every pair `(p, a)` with odd `p < T` and `9 ≤ a ≤ 73`. -/
theorem srch {a p : ℕ} (hlo : 9 ≤ a) (hhi : a ≤ 73) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 20 * (a + 1)) : okAP p a = true := by
  rcases Nat.lt_or_ge a 10 with h | h
  · exact srchA (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 11 with h | h
  · exact srchB (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 12 with h | h
  · exact srchC (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 13 with h | h
  · exact srchD (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 15 with h | h
  · exact srchE (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 18 with h | h
  · exact srchF (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 23 with h | h
  · exact srchG (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 31 with h | h
  · exact srchH (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 44 with h | h
  · exact srchI (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 64 with h | h
  · exact srchJ (by omega) (by omega) hp3 hpo hpT
  exact srchK (by omega) (by omega) hp3 hpo hpT

theorem okPQ_of {p a : ℕ} (ha : 9 ≤ a) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 20 * (a + 1)) (hb : p ^ a < (20 * (a + 1)) ^ 11) :
    okPQ p (p ^ a) (gs p a) (20 * (a + 1)) = true := by
  have h := srch ha (a_le1 hp3 hb) hp3 hpo hpT
  simp only [okAP, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h1 | h1
  · omega
  · exact h1

theorem ok9i_true {a : ℕ} (h9 : 9 ≤ a) (h17 : a ≤ 17) : ok9i a = true := by
  have c1 : (ok9i 9 && ok9i 10 && ok9i 11) = true := by decide +kernel
  have c2 : (ok9i 12 && ok9i 13 && ok9i 14) = true := by decide +kernel
  have c3 : (ok9i 15 && ok9i 16 && ok9i 17) = true := by decide +kernel
  simp only [Bool.and_eq_true] at c1 c2 c3
  interval_cases a
  · exact c1.1.1
  · exact c1.1.2
  · exact c1.2
  · exact c2.1.1
  · exact c2.1.2
  · exact c2.2
  · exact c3.1.1
  · exact c3.1.2
  · exact c3.2

/-- `a = 9`, `p > T = 200 > q`, `r ∣ B`: `σ(p⁹) ∤ 200 q⁹` for odd `p ∈ [201, 357]`. -/
theorem ok9ii_true {p : ℕ} (h1 : 201 ≤ p) (h2 : p ≤ 357) (hpo : p % 2 = 1) :
    allOdd (fun q => q * q * q * q * q * q * q * q * q * 200 % gs p 9 != 0) 3 99 = true := by
  have c1 : allOdd (fun p => allOdd (fun q => q * q * q * q * q * q * q * q * q * 200 % gs p 9 != 0)
    3 99) 201 26 = true := by decide +kernel
  have c2 : allOdd (fun p => allOdd (fun q => q * q * q * q * q * q * q * q * q * 200 % gs p 9 != 0)
    3 99) 253 26 = true := by decide +kernel
  have c3 : allOdd (fun p => allOdd (fun q => q * q * q * q * q * q * q * q * q * 200 % gs p 9 != 0)
    3 99) 305 27 = true := by decide +kernel
  rcases Nat.lt_or_ge p 253 with h | h
  · exact allOdd_spec c1 p h1 (by omega) (by omega)
  rcases Nat.lt_or_ge p 305 with h' | h'
  · exact allOdd_spec c2 p h (by omega) (by omega)
  · exact allOdd_spec c3 p h' (by omega) (by omega)

/-! ## The setting: `A B C H = p^a q⁹ r T` -/

/-- `x ⊥ n` gives `x⁹ ⊥ n`. -/
theorem cop9 {x n : ℕ} (h : Nat.Coprime x n) :
    Nat.Coprime (x * x * x * x * x * x * x * x * x) n :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left h h)
      h) h) h) h) h) h) h

/-- `n ⊥ x` gives `n ⊥ x⁹`. -/
theorem cop9r {x n : ℕ} (h : Nat.Coprime n x) :
    Nat.Coprime n (x * x * x * x * x * x * x * x * x) :=
  Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
    (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      h h) h) h) h) h) h) h) h

/-- `p^a q⁹ r` (odd, distinct primes, `a ≥ 9`) with `A B (r + 1) H = p^a q⁹ r T`. -/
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
  ha : 9 ≤ a
  hT : T = 20 * (a + 1)
  hA : A = gs p a
  hN : p ^ a * (q * q * q * q * q * q * q * q * q) * r * T = A * B10 q * (r + 1) * H

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

theorem p3 : 3 ≤ p := by have := c.hp.two_le; have := c.hpo; omega
theorem q3 : 3 ≤ q := by have := c.hq.two_le; have := c.hqo; omega
theorem r3 : 3 ≤ r := by have := c.hr.two_le; have := c.hro; omega
theorem T200 : 200 ≤ T := by have := c.ha; rw [c.hT]; omega
theorem Tev : T % 2 = 0 := by rw [c.hT]; omega
theorem Tpos : 0 < T := by have := c.T200; omega

theorem geom : (p - 1) * A + 1 = p ^ (a + 1) := by
  rw [c.hA]; exact gs_geom p (by have := c.p3; omega) a
theorem geom' : (p - 1) * A + 1 = p * p ^ a := by rw [c.geom, pow_succ, mul_comm]
theorem Alt : p ^ a < A := by rw [c.hA]; exact pow_lt_gs p a (by have := c.ha; omega)
theorem Apos : 0 < A := lt_of_le_of_lt (Nat.zero_le _) c.Alt
theorem pA : Nat.Coprime p A := by rw [c.hA]; exact (gs_coprime p a).symm
theorem paA : Nat.Coprime (p ^ a) A := Nat.Coprime.pow_left a c.pA

omit c in
theorem q9B : Nat.Coprime (q * q * q * q * q * q * q * q * q) (B10 q) := cop9 (B10_cop q).symm
omit c in
theorem rC : Nat.Coprime r (r + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right r)

theorem E1 : p ^ a ∣ B10 q * (r + 1) * H := by
  refine c.paA.dvd_of_dvd_mul_left
    (⟨q * q * q * q * q * q * q * q * q * r * T, ?_⟩ : p ^ a ∣ A * (B10 q * (r + 1) * H))
  rw [show A * (B10 q * (r + 1) * H) = A * B10 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem E2 : q * q * q * q * q * q * q * q * q ∣ A * (r + 1) * H := by
  refine q9B.dvd_of_dvd_mul_left
    (⟨p ^ a * r * T, ?_⟩ : q * q * q * q * q * q * q * q * q ∣ B10 q * (A * (r + 1) * H))
  rw [show B10 q * (A * (r + 1) * H) = A * B10 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem E3 : r ∣ A * B10 q * H := by
  refine rC.dvd_of_dvd_mul_left
    (⟨p ^ a * (q * q * q * q * q * q * q * q * q) * T, ?_⟩ : r ∣ (r + 1) * (A * B10 q * H))
  rw [show (r + 1) * (A * B10 q * H) = A * B10 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem D1 : A ∣ r * (q * q * q * q * q * q * q * q * q * T) := by
  refine c.paA.symm.dvd_of_dvd_mul_left
    (⟨B10 q * (r + 1) * H, ?_⟩ : A ∣ p ^ a * (r * (q * q * q * q * q * q * q * q * q * T)))
  rw [show p ^ a * (r * (q * q * q * q * q * q * q * q * q * T)) = p ^ a * (q * q * q * q * q * q * q * q * q) * r * T by
    ring, c.hN]
  ring

theorem D2 : B10 q ∣ r * (p ^ a * T) := by
  refine q9B.symm.dvd_of_dvd_mul_left
    (⟨A * (r + 1) * H, ?_⟩ : B10 q ∣ q * q * q * q * q * q * q * q * q * (r * (p ^ a * T)))
  rw [show q * q * q * q * q * q * q * q * q * (r * (p ^ a * T)) = p ^ a * (q * q * q * q * q * q * q * q * q) * r * T by
    ring, c.hN]
  ring

theorem Hpos : 0 < H := by
  rcases Nat.eq_zero_or_pos H with h | h
  · exfalso
    have e := c.hN
    rw [h, mul_zero] at e
    have : 0 < p ^ a * (q * q * q * q * q * q * q * q * q) * r * T := by
      have := c.hp.pos; have := c.hq.pos; have := c.hr.pos; have := c.Tpos; positivity
    omega
  · exact h

theorem HT : H < T := by
  by_contra hc
  have hc := not_lt.1 hc
  have h1 : p ^ a * (q * q * q * q * q * q * q * q * q) * r < A * B10 q * (r + 1) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' c.Alt (B10_gt q)) (by omega)
  have h2 := Nat.mul_lt_mul_of_pos_right h1 c.Tpos
  have h3 : A * B10 q * (r + 1) * T ≤ A * B10 q * (r + 1) * H := Nat.mul_le_mul_left _ hc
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

/-- A prime `t > T`, `t ≠ q`, is prime to `q⁹ T`. -/
theorem cop_qT {t : ℕ} (ht : t.Prime) (htq : t ≠ q) (htT : T < t) :
    Nat.Coprime t (q * q * q * q * q * q * q * q * q * T) :=
  Nat.Coprime.mul_right (cop9r ((Nat.coprime_primes ht c.hq).2 htq)) (c.bigT ht htT)

theorem chkF (h : chk p (p ^ a) A T q r = true) : False :=
  chk_sound c.hqo c.hro c.q3 c.r3 c.hqr c.hpq c.hpr ⟨H, c.hN⟩ h

/-- `p^a ∣ X Y H` with `X ≤ U`, `Y ≤ V`: `p^a < U V T`. -/
theorem pa_lt {X Y U V : ℕ} (h : p ^ a ∣ X * Y * H) (hX : X ≤ U) (hY : Y ≤ V) (hX0 : 0 < X)
    (hY0 : 0 < Y) : p ^ a < U * V * T := by
  calc p ^ a ≤ X * Y * H := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hX0 hY0) c.Hpos) h
    _ ≤ U * V * H := Nat.mul_le_mul_right H (Nat.mul_le_mul hX hY)
    _ < U * V * T := Nat.mul_lt_mul_of_pos_left c.HT
        (Nat.mul_pos (lt_of_lt_of_le hX0 hX) (lt_of_lt_of_le hY0 hY))

theorem pa_gt_T : T < p ^ a := by
  have h1 := pow3_big a c.ha
  have h2 : 3 ^ a ≤ p ^ a := Nat.pow_le_pow_left c.p3 a
  rw [c.hT]; omega

theorem A_gt_T : T < A := lt_trans c.pa_gt_T c.Alt

/-- A prime `r > T` divides `A` or `B`. -/
theorem rAB (hrT : T < r) : r ∣ A ∨ r ∣ B10 q :=
  (Nat.Prime.dvd_mul c.hr).1 ((c.bigH c.hr hrT).dvd_of_dvd_mul_right c.E3)

/-- A prime `r > T` does not divide both `A` and `B`. -/
theorem not_both (hrT : T < r) (h1 : r ∣ A) (h2 : r ∣ B10 q) : False := by
  have h3 : r * r ∣ A * B10 q * (r + 1) * H :=
    Dvd.dvd.mul_right (Dvd.dvd.mul_right (Nat.mul_dvd_mul h1 h2) _) _
  rw [← c.hN, show p ^ a * (q * q * q * q * q * q * q * q * q) * r * T =
    r * (p ^ a * (q * q * q * q * q * q * q * q * q) * T) by ring] at h3
  have h5 : r ∣ p ^ a * (q * q * q * q * q * q * q * q * q) * T := Nat.dvd_of_mul_dvd_mul_left c.hr.pos h3
  have hc : Nat.Coprime r (p ^ a * (q * q * q * q * q * q * q * q * q) * T) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right a ((Nat.coprime_primes c.hr c.hp).2 c.hpr.symm))
      (cop9r ((Nat.coprime_primes c.hr c.hq).2 c.hqr.symm))) (c.bigT c.hr hrT)
  exact c.hr.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc h5)

/-- `r ∣ A`: `A = r A₁` with `A₁ ∣ q⁹ T`. -/
theorem rA_split (hrA : r ∣ A) :
    ∃ A1, A = r * A1 ∧ A1 ∣ q * q * q * q * q * q * q * q * q * T ∧ 1 ≤ A1 := by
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
theorem E1g : p ^ a ∣ Nat.gcd (p ^ a) (B10 q) * Nat.gcd (p ^ a) (r + 1) * H := dvd_gcd_gcd c.E1

/-- `r ∣ A`: `p^a ≤ p G² H²` with `G = gcd(p^a, B)`, from `p^a ∣ G D H` and `D² ≤ p^(a+1)`. -/
theorem pa_le_G (hrA : r ∣ A) :
    p ^ a ≤ p * (Nat.gcd (p ^ a) (B10 q) * Nat.gcd (p ^ a) (B10 q)) * (H * H) := by
  obtain ⟨A1, hA1, -, h1⟩ := c.rA_split hrA
  obtain ⟨-, hD2⟩ := c.rA_D hA1 h1
  obtain ⟨G, hG⟩ : ∃ G, G = Nat.gcd (p ^ a) (B10 q) := ⟨_, rfl⟩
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

/-- `r ∤ A`: `A ∣ q⁹ T`. -/
theorem A_dvd (hrA : ¬ r ∣ A) : A ∣ q * q * q * q * q * q * q * q * q * T :=
  ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrA).symm.dvd_of_dvd_mul_left c.D1

/-- `r ∤ B`: `B ∣ p^a T`. -/
theorem B_dvd (hrB : ¬ r ∣ B10 q) : B10 q ∣ p ^ a * T :=
  ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrB).symm.dvd_of_dvd_mul_left c.D2

theorem okPQ' (hpT : p < T) (hb : p ^ a < T ^ 11) : okPQ p (p ^ a) A T = true := by
  have h := okPQ_of c.ha c.p3 c.hpo (by rw [← c.hT]; exact hpT) (by rw [← c.hT]; exact hb)
  rw [← c.hT, ← c.hA] at h
  exact h

end Ctx

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

/-! ### `q > T` is impossible -/

/-- `q > T`, a prime `t` divides `q + 1` and `Φ₁₀(q)`, and `Φ₁₀(q) ∣ t^m T`: impossible. Then `t = 5`
(`QE`), and `25 ∤ Φ₁₀(q)` gives `Φ₁₀(q) ≤ 5 T < 5 q < Φ₁₀(q)`. -/
theorem qb_core (hqT : T < q) {t m : ℕ} (ht : t.Prime) (h1 : t ∣ q + 1) (h3 : t ∣ E10 q)
    (hE : E10 q ∣ t ^ m * T) : False := by
  have hq1 : 1 ≤ q := by have := c.q3; omega
  have h5 : t = 5 := QE ht hq1 h1 h3
  rw [h5] at hE
  have hE0 : 0 < E10 q := by unfold E10; omega
  have hd : E10 q ∣ Nat.gcd (E10 q) (5 ^ m) * Nat.gcd (E10 q) T :=
    Nat.dvd_gcd_mul_gcd_iff_dvd_mul.2 hE
  have hg1 : Nat.gcd (E10 q) (5 ^ m) ≤ 5 := by
    rw [Nat.gcd_comm]; exact gcd5_le (E10_not25 hq1)
  have hg2 : Nat.gcd (E10 q) T ≤ T := Nat.le_of_dvd c.Tpos (Nat.gcd_dvd_right _ _)
  have h4 : E10 q ≤ Nat.gcd (E10 q) (5 ^ m) * Nat.gcd (E10 q) T :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hE0) (Nat.gcd_pos_of_pos_left _ hE0)) hd
  have h6 : Nat.gcd (E10 q) (5 ^ m) * Nat.gcd (E10 q) T ≤ 5 * T := Nat.mul_le_mul hg1 hg2
  have h7 := E10_big (q := q) (by have := c.q3; omega)
  omega

/-- `q > T`: `q + 1`, `Φ₅(q)` and `Φ₁₀(q)` all exceed `T` and divide `p^a r T`, so each is divisible
by `p` or `r`. No prime divides `q + 1` and `Φ₅(q)` (`QF`), and no odd prime divides `Φ₅(q)` and
`Φ₁₀(q)` (`FE`). So the prime dividing `Φ₅(q)` divides neither of the others, and the other prime
divides `q + 1` and `Φ₁₀(q)`, while `Φ₁₀(q)` divides its power times `T` (`qb_core`). -/
theorem cfg_qb (hqT : T < q) : False := by
  have hq1 : 1 ≤ q := by have := c.q3; omega
  have hD : B10 q ∣ p ^ a * r * T := by
    have h := c.D2
    rwa [show r * (p ^ a * T) = p ^ a * r * T by ring] at h
  have hp2 : p ≠ 2 := by have := c.hpo; omega
  have hr2 : r ≠ 2 := by have := c.hro; omega
  have hF : ∀ F, F ∣ B10 q → T < F → p ∣ F ∨ r ∣ F := by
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
  have e := B10_fac hq1
  have hEB : E10 q ∣ B10 q := Dvd.intro_left _ e.symm
  have hEp : ¬ r ∣ E10 q → E10 q ∣ p ^ a * T := by
    intro h
    have h2 : E10 q ∣ r * (p ^ a * T) := hEB.trans c.D2
    exact ((Nat.Prime.coprime_iff_not_dvd c.hr).2 h).symm.dvd_of_dvd_mul_left h2
  have hEr : ¬ p ∣ E10 q → E10 q ∣ r ^ 1 * T := by
    intro h
    have h2 : E10 q ∣ p ^ a * (r * T) := by
      have h3 := hEB.trans c.D2
      rwa [show r * (p ^ a * T) = p ^ a * (r * T) by ring] at h3
    rw [pow_one]
    exact (Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 h).symm).dvd_of_dvd_mul_left h2
  have hFq : q < F5 q := by unfold F5; nlinarith
  have hEq : q < E10 q := by have := E10_big (q := q) (by have := c.q3; omega); omega
  have h1 := hF (q + 1) ⟨F5 q * E10 q, by rw [e]; ring⟩ (by omega)
  have h2 := hF (F5 q) ⟨(q + 1) * E10 q, by rw [e]; ring⟩ (by omega)
  have h3 := hF (E10 q) ⟨(q + 1) * F5 q, by rw [e]; ring⟩ (by omega)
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
theorem pa_dvd_B (hpT : T < p) (hrT : r < T) : p ^ a ∣ B10 q := by
  have hCT : r + 1 ≤ T := by have := c.Tev; have := c.hro; omega
  have hc : Nat.Coprime (p ^ a) ((r + 1) * H) :=
    Nat.Coprime.pow_left a (Nat.Coprime.mul_right (bigle c.hp hpT (by omega) hCT)
      (c.bigH c.hp hpT))
  have h := c.E1
  rw [show B10 q * (r + 1) * H = B10 q * ((r + 1) * H) by ring] at h
  exact hc.dvd_of_dvd_mul_right h

/-- `q < T`: `B < T⁹`. -/
theorem B_lt_T9 (hqT : q < T) : B10 q < T ^ 9 := by
  have h2 := B10_lt (q := q) (by have := c.q3; omega)
  have hq1 : q + 1 ≤ T := by have := c.Tev; have := c.hqo; omega
  have h3 : (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) ≤ T ^ 9 := by
    calc (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) = (q + 1) ^ 9 := by
          ring
      _ ≤ T ^ 9 := Nat.pow_le_pow_left hq1 9
  omega

/-- `p > T`, `q, r < T`: `p^a ∣ B < T⁹ < p⁹`. -/
theorem cfg_bss (hpT : T < p) (hqT : q < T) (hrT : r < T) : False := by
  have h1 := Nat.le_of_dvd (B10_pos q) (c.pa_dvd_B hpT hrT)
  have h2 := c.B_lt_T9 hqT
  have h3 : T ^ 9 < p ^ 9 := Nat.pow_lt_pow_left hpT (by norm_num)
  have h4 : p ^ 9 ≤ p ^ a := Nat.pow_le_pow_right c.hp.pos c.ha
  omega

/-- `p > T > q`, `r > T`, `r ∣ A`: `gcd(p^a, B) ∈ {p⁴, …, p⁸}` equals `B / gcd(B, T)` and
`a ≤ 17`; the kernel search `ok9i` finishes. -/
theorem bsb_rA (hpT : T < p) (hqT : q < T) (hrT : T < r) (hrA : r ∣ A) : False := by
  have hrB : ¬ r ∣ B10 q := fun h => c.not_both hrT hrA h
  have hBd := c.B_dvd hrB
  obtain ⟨A1, hA1, -, h1⟩ := c.rA_split hrA
  obtain ⟨-, hD2⟩ := c.rA_D hA1 h1
  have hPGD : p ^ a ∣ Nat.gcd (p ^ a) (B10 q) * Nat.gcd (p ^ a) (r + 1) :=
    (Nat.Coprime.pow_left a (c.bigH c.hp hpT)).dvd_of_dvd_mul_right c.E1g
  have hG9 : Nat.gcd (p ^ a) (B10 q) < p ^ 9 := by
    have h1 : Nat.gcd (p ^ a) (B10 q) ≤ B10 q := Nat.le_of_dvd (B10_pos q) (Nat.gcd_dvd_right _ _)
    have h2 := c.B_lt_T9 hqT
    have h3 : T ^ 9 < p ^ 9 := Nat.pow_lt_pow_left hpT (by norm_num)
    omega
  obtain ⟨j, -, hGj⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_left (p ^ a) (B10 q))
  obtain ⟨i, -, hDi⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_left (p ^ a) (r + 1))
  have hj8 : j ≤ 8 := by
    by_contra h
    have : p ^ 9 ≤ p ^ j := Nat.pow_le_pow_right c.hp.pos (by omega)
    omega
  have hai : a ≤ i + j := by
    rw [hGj, hDi, ← pow_add] at hPGD
    have := (Nat.pow_dvd_pow_iff_le_right c.hp.one_lt).1 hPGD
    omega
  have h2i : 2 * i ≤ a + 1 := by
    rw [hDi, ← pow_add] at hD2
    by_contra h
    have := Nat.pow_lt_pow_right c.hp.one_lt (show a + 1 < i + i by omega)
    omega
  have ha17 : a ≤ 17 := by omega
  have hj4 : 4 ≤ j := by have := c.ha; omega
  have hBG : B10 q / Nat.gcd (B10 q) T = p ^ j := by
    have hcopT : Nat.Coprime (p ^ a) T := Nat.Coprime.pow_left a (c.bigT c.hp hpT)
    have e1 : Nat.gcd (B10 q) (p ^ a * T) = Nat.gcd (B10 q) (p ^ a) * Nat.gcd (B10 q) T :=
      Nat.Coprime.gcd_mul (B10 q) hcopT
    rw [Nat.gcd_eq_left hBd] at e1
    have hgT : 0 < Nat.gcd (B10 q) T := Nat.gcd_pos_of_pos_left _ (B10_pos q)
    rw [← hGj, Nat.gcd_comm (p ^ a) (B10 q)]
    calc B10 q / Nat.gcd (B10 q) T =
          Nat.gcd (B10 q) (p ^ a) * Nat.gcd (B10 q) T / Nat.gcd (B10 q) T := by rw [← e1]
      _ = Nat.gcd (B10 q) (p ^ a) := Nat.mul_div_cancel _ hgT
  have hr : A / Nat.gcd A (q * q * q * q * q * q * q * q * q * T) = r :=
    strip c.hr.pos hrA c.D1 (c.cop_qT c.hr c.hqr.symm hrT) c.Apos
  have hs : ok9iM a q (B10 q / Nat.gcd (B10 q) (20 * (a + 1))) = true :=
    allOdd_spec (ok9i_true c.ha ha17) q c.q3 (by have := c.hT; omega) (by have := c.hqo; omega)
  rw [← c.hT, hBG] at hs
  have hP : ok9iP a q p = true → False := by
    intro h
    simp only [ok9iP] at h
    rw [← c.hT, ← c.hA, hr] at h
    exact c.chkF h
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 4 := ⟨j - 4, by omega⟩
  exact hP (ok9iM_spec hs (by omega) rfl)

/-- `p > T > q`, `r > T`, `r ∣ B`: `A ∣ q⁹ T < T¹⁰` forces `a = 9` and `p ≤ 357`, and
`σ(p⁹) ∤ 200 q⁹` (kernel search `ok9ii`). -/
theorem bsb_rB (hpT : T < p) (hqT : q < T) (hrA : ¬ r ∣ A) : False := by
  have hAd := c.A_dvd hrA
  have hA_le : A ≤ q * q * q * q * q * q * q * q * q * T :=
    Nat.le_of_dvd (by have := c.q3; have := c.Tpos; positivity) hAd
  have hq9 : q * q * q * q * q * q * q * q * q * T < T ^ 10 := by
    calc q * q * q * q * q * q * q * q * q * T = q ^ 9 * T := by ring
      _ < T ^ 9 * T := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hqT (by norm_num)) c.Tpos
      _ = T ^ 10 := by ring
  have hAlt := c.Alt
  have ha9 : a = 9 := by
    by_contra h
    have h1 : p ^ 10 ≤ p ^ a := Nat.pow_le_pow_right c.hp.pos (by have := c.ha; omega)
    have h2 : T ^ 10 < p ^ 10 := Nat.pow_lt_pow_left hpT (by norm_num)
    omega
  have hT200 : T = 200 := by rw [c.hT, ha9]
  have hp357 : p ≤ 357 := by
    by_contra h
    have hp359 : 359 ≤ p := by have := c.hpo; omega
    have h1 : 99048986760825351881639 ≤ p ^ 9 := by
      have := Nat.pow_le_pow_left hp359 9
      norm_num at this
      exact this
    rw [ha9] at hAlt
    have hq199 : q ≤ 199 := by omega
    have h3 : q * q * q * q * q * q * q * q * q ≤ 199 * 199 * 199 * 199 * 199 * 199 * 199 * 199 * 199 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq199 hq199) hq199) hq199) hq199) hq199)
          hq199) hq199) hq199
    rw [hT200] at hA_le
    omega
  have hs := ok9ii_true (by omega) hp357 c.hpo
  have hs2 := allOdd_spec hs q c.q3 (by omega) (by have := c.hqo; omega)
  simp only [bne_iff_ne, ne_eq] at hs2
  apply hs2
  rw [show gs p 9 = A by rw [c.hA, ha9], show (200 : ℕ) = T by rw [hT200]]
  exact Nat.mod_eq_zero_of_dvd hAd

/-- `p > T > q`, `r > T`. -/
theorem cfg_bsb (hpT : T < p) (hqT : q < T) (hrT : T < r) : False := by
  rcases c.rAB hrT with hrA | hrB
  · exact c.bsb_rA hpT hqT hrT hrA
  · exact c.bsb_rB hpT hqT (fun h => c.not_both hrT h hrB)

end Ctx

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

/-! ### `p, q < T` -/

/-- `q < T`: `gcd(p^a, B) ≤ T⁴`. If `p = 5`, then `gcd(5^a, Φ₅(q)) ≤ 5` and `gcd(5^a, Φ₁₀(q)) ≤ 5`, so
the gcd is at most `25 (q + 1)`. Otherwise `p` divides at most one of `q + 1`, `Φ₅(q)`, `Φ₁₀(q)`
(`QF`, `FE`, `QE`), and the gcd divides that factor, which is below `(q + 1)⁴ ≤ T⁴`. -/
theorem G_le (hqT : q < T) : Nat.gcd (p ^ a) (B10 q) ≤ T ^ 4 := by
  have hq1 : 1 ≤ q := by have := c.q3; omega
  have hqT1 : q + 1 ≤ T := by have := c.Tev; have := c.hqo; omega
  have hT200 := c.T200
  have hfac := B10_fac hq1
  have hF := F5_lt hq1
  have hEF := E10_le_F5 hq1
  have hq4 : (q + 1) ^ 4 ≤ T ^ 4 := Nat.pow_le_pow_left hqT1 4
  have hT4 : 25 * T ≤ T ^ 4 := by
    have h1 : 25 ≤ T * T * T :=
      le_trans (by norm_num : 25 ≤ 200 * 200 * 200) (Nat.mul_le_mul (Nat.mul_le_mul hT200 hT200) hT200)
    calc 25 * T ≤ T * T * T * T := Nat.mul_le_mul_right T h1
      _ = T ^ 4 := by ring
  have hF0 : 0 < F5 q := by unfold F5; omega
  have hE0 : 0 < E10 q := by unfold E10; omega
  by_cases hp5 : p = 5
  · rw [hp5]
    have h5a : 0 < 5 ^ a := by positivity
    have hd1 : Nat.gcd (5 ^ a) (B10 q) ∣
        Nat.gcd (5 ^ a) (q + 1) * Nat.gcd (5 ^ a) (F5 q) * Nat.gcd (5 ^ a) (E10 q) := by
      rw [hfac]
      exact (gcd_mul_dvd _ _ _).trans (mul_dvd_mul_right (gcd_mul_dvd _ _ _) _)
    have hg1 : Nat.gcd (5 ^ a) (q + 1) ≤ q + 1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
    have hg2 : Nat.gcd (5 ^ a) (F5 q) ≤ 5 := gcd5_le (F5_not25 q)
    have hg3 : Nat.gcd (5 ^ a) (E10 q) ≤ 5 := gcd5_le (E10_not25 hq1)
    have hpos : 0 < Nat.gcd (5 ^ a) (q + 1) * Nat.gcd (5 ^ a) (F5 q) * Nat.gcd (5 ^ a) (E10 q) :=
      Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ h5a) (Nat.gcd_pos_of_pos_left _ h5a))
        (Nat.gcd_pos_of_pos_left _ h5a)
    have hle := Nat.le_of_dvd hpos hd1
    have hm : Nat.gcd (5 ^ a) (q + 1) * Nat.gcd (5 ^ a) (F5 q) * Nat.gcd (5 ^ a) (E10 q) ≤
        (q + 1) * 5 * 5 := Nat.mul_le_mul (Nat.mul_le_mul hg1 hg2) hg3
    omega
  · have key : ∀ X Y : ℕ, B10 q = X * Y → 0 < X → ¬ p ∣ Y → Nat.gcd (p ^ a) (B10 q) ≤ X := by
      intro X Y e hX hY
      have hc : Nat.Coprime (Nat.gcd (p ^ a) (B10 q)) Y :=
        Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _)
          (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hY))
      have hd : Nat.gcd (p ^ a) (B10 q) ∣ X * Y := by rw [← e]; exact Nat.gcd_dvd_right _ _
      exact Nat.le_of_dvd hX (hc.dvd_of_dvd_mul_right hd)
    have nd : ∀ Y1 Y2 : ℕ, ¬ p ∣ Y1 → ¬ p ∣ Y2 → ¬ p ∣ Y1 * Y2 := by
      intro Y1 Y2 h1 h2 h
      rcases (Nat.Prime.dvd_mul c.hp).1 h with h' | h'
      · exact h1 h'
      · exact h2 h'
    have hp2 : p ≠ 2 := by have := c.hpo; omega
    by_cases h1 : p ∣ F5 q
    · have hn1 : ¬ p ∣ q + 1 := fun h => QF c.hp h h1
      have hn3 : ¬ p ∣ E10 q := fun h => FE c.hp hp2 hq1 h1 h
      have := key (F5 q) ((q + 1) * E10 q) (by rw [hfac]; ring) hF0 (nd _ _ hn1 hn3)
      omega
    by_cases h3 : p ∣ E10 q
    · have hn1 : ¬ p ∣ q + 1 := fun h => hp5 (QE c.hp hq1 h h3)
      have := key (E10 q) ((q + 1) * F5 q) (by rw [hfac]; ring) hE0 (nd _ _ hn1 h1)
      omega
    · have := key (q + 1) (F5 q * E10 q) (by rw [hfac]; ring) (by omega) (nd _ _ h1 h3)
      have hT1 : T ≤ T ^ 4 := le_trans (Nat.le_mul_of_pos_left T (by omega)) hT4
      omega

/-- `p, q < T`: `p^a < T¹¹`. If `r < T`, `p^a < A ≤ r q⁹ T`; if `r ∣ B`, `p^a < A ≤ q⁹ T`; if `r ∣ A`,
`p^a ≤ p G² H²` with `G = gcd(p^a, B) ≤ T⁴` (`G_le`). -/
theorem pq_bound (hpT : p < T) (hqT : q < T) : p ^ a < T ^ 11 := by
  have hT0 := c.Tpos
  have hT200 := c.T200
  have hq9 : q * q * q * q * q * q * q * q * q ≤ T ^ 9 := by
    calc q * q * q * q * q * q * q * q * q = q ^ 9 := by ring
      _ ≤ T ^ 9 := Nat.pow_le_pow_left hqT.le 9
  have hq9T : q * q * q * q * q * q * q * q * q * T ≤ T ^ 10 := by
    calc q * q * q * q * q * q * q * q * q * T ≤ T ^ 9 * T := Nat.mul_le_mul_right T hq9
      _ = T ^ 10 := by ring
  have hT1011 : T ^ 10 < T ^ 11 := Nat.pow_lt_pow_right (by omega) (by norm_num)
  have hH := c.HT
  rcases c.ne_T c.hro with hrT | hrT
  · -- `r < T`: `A ∣ r q⁹ T`
    have h1 : A ≤ r * (q * q * q * q * q * q * q * q * q * T) :=
      Nat.le_of_dvd (by have := c.hr.pos; have := c.q3; positivity) c.D1
    have h2 : r * (q * q * q * q * q * q * q * q * q * T) ≤ T * T ^ 10 := Nat.mul_le_mul hrT.le hq9T
    have h3 : T * T ^ 10 = T ^ 11 := by ring
    have h4 := c.Alt
    omega
  rcases c.rAB hrT with hrA | hrB
  · -- `r ∣ A`: `p^a ≤ p G² H²`
    have h := c.pa_le_G hrA
    have hHH : H * H < T * T := Nat.mul_lt_mul'' hH hH
    have hG := c.G_le hqT
    have hGG := Nat.mul_le_mul hG hG
    have hT4 : 0 < T ^ 4 := pow_pos hT0 4
    calc p ^ a ≤ p * (Nat.gcd (p ^ a) (B10 q) * Nat.gcd (p ^ a) (B10 q)) * (H * H) := h
      _ ≤ T * (T ^ 4 * T ^ 4) * (H * H) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hpT.le hGG)
      _ < T * (T ^ 4 * T ^ 4) * (T * T) :=
          Nat.mul_lt_mul_of_pos_left hHH (Nat.mul_pos hT0 (Nat.mul_pos hT4 hT4))
      _ = T ^ 11 := by ring
  · -- `r ∣ B`: `A ∣ q⁹ T`
    have h1 : A ≤ q * q * q * q * q * q * q * q * q * T :=
      Nat.le_of_dvd (by have := c.q3; positivity) (c.A_dvd (fun h => c.not_both hrT h hrB))
    have h4 := c.Alt
    omega

/-- `p, q < T`: the search `okPQ`. `A / gcd(A, q⁹ T)` divides `r`; if it is `r` the search
tried `(q, r)`; if it is `1`, then `r < T` (tried) or `r ∣ B` and `r = B / gcd(B, p^a T)` (tried). -/
theorem cfg_pq (hpT : p < T) (hqT : q < T) : False := by
  have hP := c.okPQ' hpT (c.pq_bound hpT hqT)
  have hs := allOdd_spec hP q c.q3 (by have := c.Tev; omega) (by have := c.hqo; omega)
  have hA2 : A / Nat.gcd A (q * q * q * q * q * q * q * q * q * T) ∣ r := div_gcd_dvd c.Apos c.D1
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
      · have e := strip c.hr.pos hrB c.D2 (c.cop_paT c.hr c.hpr.symm hrT) (B10_pos q)
        rw [e] at hs
        exact c.chkF hs.2
  · rename_i h1
    simp only [beq_iff_eq] at h1
    rcases (Nat.dvd_prime c.hr).1 hA2 with h | h
    · exact absurd h h1
    · rw [h] at hs
      exact c.chkF hs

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
    (hpr : p ≠ r) (hqr : q ≠ r) (hn : OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 9 * r)) :
    gs p a * B10 q * (r + 1) ∣ p ^ a * (q * q * q * q * q * q * q * q * q) * r * (20 * (a + 1)) := by
  have hdvd : σ 1 (p ^ a * q ^ 9 * r) ∣ p ^ a * q ^ 9 * r * σ 0 (p ^ a * q ^ 9 * r) := by
    have h' := hn.2
    rwa [← sigma_one_apply, ← sigma_zero_apply] at h'
  have c1 : Nat.Coprime (p ^ a) (q ^ 9) := Nat.Coprime.pow a 9 ((Nat.coprime_primes hp hq).2 hpq)
  have c2 : Nat.Coprime (p ^ a * q ^ 9) r :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a ((Nat.coprime_primes hp hr).2 hpr))
      (Nat.Coprime.pow_left 9 ((Nat.coprime_primes hq hr).2 hqr))
  have s1 : ∀ x : ℕ, x.Prime → σ 1 x = x + 1 := fun x hx => by
    have := sigma_one_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    rw [this, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]
  have s0 : ∀ x : ℕ, x.Prime → σ 0 x = 2 := fun x hx => by
    have := sigma_zero_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    exact this
  have sq1 : σ 1 (q ^ 9) = B10 q := by
    rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, B10]
    ring
  rw [isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    sigma_one_apply_prime_pow hp, ← gs_eq_sum, sigma_zero_apply_prime_pow hp, sq1,
    sigma_zero_apply_prime_pow hq, s1 r hr, s0 r hr] at hdvd
  rw [show p ^ a * (q * q * q * q * q * q * q * q * q) * r * (20 * (a + 1)) =
    p ^ a * q ^ 9 * r * ((a + 1) * (9 + 1) * 2) by ring]
  exact hdvd

/-- The step: no odd `p^a q⁹ r` (distinct primes, `a ≥ 9`) is harmonic. -/
theorem step_H1 : ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 9 ≤ a →
    Odd (p ^ a * q ^ 9 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 9 * r) := by
  intro p q r a hp hq hr hpq hpr hqr ha hodd hn
  obtain ⟨H, hH⟩ := harmonic_dvd hp hq hr hpq hpr hqr hn
  have hpodd : p % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat ((dvd_pow_self p (by omega)).mul_right (q ^ 9) |>.mul_right r))
  have hqodd : q % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat (((dvd_pow_self q (by norm_num)).mul_left (p ^ a)).mul_right r))
  have hrodd : r % 2 = 1 := Nat.odd_iff.1 (hodd.of_dvd_nat (Dvd.intro_left _ rfl))
  exact (Ctx.mk hp hq hr hpq hpr hqr hpodd hqodd hrodd ha rfl rfl hH).elim

end OreQ9

theorem OMA.solution : OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := OreQ9.step_H1
