import OMAReductions.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4
-- Credit: @chinwas

/-!
# No odd harmonic number has the form `p^a q¹¹ r`

Step `H4` of the reduction
`oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1`: if `p, q, r` are
distinct odd primes and `a ≥ 11`, then `n = p^a q¹¹ r` is not harmonic, that is, `σ(n) ∤ n τ(n)`.

## Method

Write `A = σ(p^a) = 1 + p + ⋯ + p^a`, `B = σ(q¹¹) = q¹¹ + q¹⁰ + ⋯ + 1`, `C = r + 1` and
`T = τ(n) = 24(a + 1)`, and suppose `A B C H = p^a q¹¹ r T` (`Ctx`). Then `0 < H < T`. Here
`B = σ(q⁵) (q⁶ + 1)`, `σ(q⁵) = (q + 1)(q² + q + 1)(q² - q + 1)` and
`q⁶ + 1 = Φ₄(q) Φ₁₂(q) = (q² + 1)(q⁴ - q² + 1)`; also `Φ₃(q) = q² + q + 1` divides `σ(q⁵)`.

* `q² < T` (`q2T`): `Φ₃(q)`, `Φ₄(q)` and `Φ₁₂(q)` divide `B ∣ p^a r T`, and no prime divides two of
  them (`c34`, `c3_12`, `c4_12`). So one of them is prime to `p` and to `r`, divides `T`, and
  exceeds `q²`.
* `gcd(p^a, B) ≤ σ(q⁵) ≤ 2 q⁵` (`G_le`), since no odd prime divides `σ(q⁵)` and `q⁶ + 1` (`SP`).
* `p^a < 4 p T⁷` (`pq_bound`). If `r < T`, `p^a ∣ gcd(p^a, B) gcd(p^a, r + 1) H`. If `r ∣ A`,
  `gcd(p^a, r + 1)² ≤ p^(a+1)` gives `p^a ≤ p gcd(p^a, B)² H²` (`pa_le_G`). Otherwise `A ∣ q¹¹ T`.
  Hence `p < T` (`p_lt_T`), `p^a < 4 T⁸` and `a ≤ 53`.
* The kernel runs over the odd `p < T` and the odd `q ≤ √T` (`okPQ`, `srch`): `A / gcd(A, q¹¹ T)`
  is `r` or `1`, and in the second case `r < T` or `r = B / gcd(B, p^a T)` (`elim`). The square
  root is computed by Newton's method (`iroot`) and checked (`rootOK`).
-/
namespace OreQ11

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

/-! ## `B = σ(q¹¹) = σ(q⁵) (q⁶ + 1)`

Here `σ(q⁵) = (q + 1)(q² + q + 1)(q² - q + 1)` and `q⁶ + 1 = Φ₄(q) Φ₁₂(q) = (q² + 1)(q⁴ - q² + 1)`. -/

def B12 (q : ℕ) : ℕ :=
  q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q + q * q * q * q * q * q * q + q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1

theorem B12_cop (q : ℕ) : Nat.Coprime (B12 q) q := by
  rw [show B12 q = (q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q + q * q * q * q * q * q * q + q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1) * q + 1 by rw [B12]; ring]
  exact (Nat.coprime_mul_right_add_left 1 q _).2 (Nat.coprime_one_left q)

theorem B12_gt (q : ℕ) : q * q * q * q * q * q * q * q * q * q * q < B12 q := by rw [B12]; omega

theorem B12_pos (q : ℕ) : 0 < B12 q := by rw [B12]; omega

/-- `σ(q⁵) = q⁵ + q⁴ + q³ + q² + q + 1`. -/
def S6 (q : ℕ) : ℕ := q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1

/-- `Φ₃(q) = q² + q + 1`. -/
def F3 (q : ℕ) : ℕ := q * q + q + 1

/-- `Φ₄(q) = q² + 1`. -/
def F4 (q : ℕ) : ℕ := q * q + 1

/-- `Φ₁₂(q) = q⁴ - q² + 1`, written without subtraction below `q²`. -/
def F12 (q : ℕ) : ℕ := q * q * (q * q - 1) + 1

theorem S6_F3 (q : ℕ) : S6 q = F3 q * (q * q * q + 1) := by unfold S6 F3; ring

theorem B12_fac {q : ℕ} (hq : 1 ≤ q) : B12 q = S6 q * (F4 q * F12 q) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [B12, S6, F4, F12,
    show (k + 1) * (k + 1) - 1 = k * (k + 2) from Nat.sub_eq_of_eq_add (by ring)]
  ring

/-- `q⁶ + 1 = (q - 1) σ(q⁵) + 2`. -/
theorem P6_eq {q : ℕ} (hq : 1 ≤ q) : F4 q * F12 q = (q - 1) * S6 q + 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [F4, F12, S6, Nat.add_sub_cancel,
    show (k + 1) * (k + 1) - 1 = k * (k + 2) from Nat.sub_eq_of_eq_add (by ring)]
  ring

/-- `Φ₁₂(q)` as an integer polynomial. -/
theorem F12_int {q : ℕ} (hq : 1 ≤ q) : (F12 q : ℤ) = (q : ℤ) ^ 4 - (q : ℤ) ^ 2 + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [F12, show (k + 1) * (k + 1) - 1 = k * (k + 2) from Nat.sub_eq_of_eq_add (by ring)]
  push_cast
  ring

theorem sq_lt_F3 (q : ℕ) : q * q < F3 q := by unfold F3; omega

theorem sq_lt_F4 (q : ℕ) : q * q < F4 q := by unfold F4; omega

theorem sq_lt_F12 {q : ℕ} (hq : 2 ≤ q) : q * q < F12 q := by
  have h1 : 4 ≤ q * q := Nat.mul_le_mul hq hq
  have h2 : q * q * 1 ≤ q * q * (q * q - 1) := Nat.mul_le_mul_left _ (by omega)
  unfold F12
  omega

theorem F4_le_S6 (q : ℕ) : F4 q ≤ S6 q := by unfold F4 S6; omega

theorem F12_le_S6 (q : ℕ) : F12 q ≤ S6 q := by
  have h : q * q * (q * q - 1) ≤ q * q * (q * q) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have e : q * q * (q * q) = q * q * q * q := by ring
  unfold F12 S6
  omega

theorem S6_le {q : ℕ} (hq : 2 ≤ q) : S6 q ≤ 2 * (q * q * q * q * q) := by
  have h1 : q * 2 ≤ q * q := Nat.mul_le_mul_left q hq
  have h2 : q * q * 2 ≤ q * q * q := Nat.mul_le_mul_left (q * q) hq
  have h3 : q * q * q * 2 ≤ q * q * q * q := Nat.mul_le_mul_left (q * q * q) hq
  have h4 : q * q * q * q * 2 ≤ q * q * q * q * q := Nat.mul_le_mul_left (q * q * q * q) hq
  unfold S6
  omega

/-! ### Which primes divide two factors -/

/-- No prime divides `Φ₃(q) = Φ₄(q) + q` and `Φ₄(q) = q² + 1`. -/
theorem c34 {t q : ℕ} (ht : t.Prime) (h3 : t ∣ F3 q) (h4 : t ∣ F4 q) : False := by
  have hq : t ∣ q := by
    have e : F3 q = F4 q + q := by unfold F3 F4; ring
    rw [e] at h3
    exact (Nat.dvd_add_right h4).1 h3
  have e : F4 q = q * q + 1 := rfl
  rw [e] at h4
  have : t ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.mul_left hq q)).1 h4
  exact ht.one_lt.ne' (Nat.dvd_one.1 this)

/-- No odd prime divides `Φ₃(q)` and `Φ₁₂(q)`: `2 (q + 1) = Φ₁₂(q) - Φ₃(q) (q² - q - 1)`. -/
theorem c3_12 {t q : ℕ} (ht : t.Prime) (ht2 : t ≠ 2) (hq : 1 ≤ q) (h3 : t ∣ F3 q)
    (h12 : t ∣ F12 q) : False := by
  have i1 : (t : ℤ) ∣ (F3 q : ℤ) := by exact_mod_cast h3
  have i2 : (t : ℤ) ∣ (F12 q : ℤ) := by exact_mod_cast h12
  have i3 : (t : ℤ) ∣ 2 * ((q : ℤ) + 1) := by
    have e : 2 * ((q : ℤ) + 1) = (F12 q : ℤ) - (F3 q : ℤ) * ((q : ℤ) * q - q - 1) := by
      rw [F12_int hq, F3]; push_cast; ring
    rw [e]
    exact dvd_sub i2 (Dvd.dvd.mul_right i1 _)
  have i4 : t ∣ 2 * (q + 1) := by exact_mod_cast i3
  rcases (Nat.Prime.dvd_mul ht).1 i4 with h | h
  · exact ht2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).1 h)
  · have e : F3 q = q * (q + 1) + 1 := by unfold F3; ring
    rw [e] at h3
    have : t ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.mul_left h q)).1 h3
    exact ht.one_lt.ne' (Nat.dvd_one.1 this)

theorem F4_not3 (q : ℕ) : ¬ 3 ∣ F4 q := by
  intro h
  have key : ∀ x : ZMod 3, x * x + 1 ≠ 0 := by decide +kernel
  apply key (q : ZMod 3)
  have h0 := (ZMod.natCast_eq_zero_iff (F4 q) 3).2 h
  rw [F4] at h0
  push_cast at h0
  exact h0

/-- No prime divides `Φ₄(q)` and `Φ₁₂(q) = Φ₄(q)² - 3 q²`, as `3 ∤ q² + 1`. -/
theorem c4_12 {t q : ℕ} (ht : t.Prime) (hq : 1 ≤ q) (h4 : t ∣ F4 q) (h12 : t ∣ F12 q) : False := by
  have i1 : (t : ℤ) ∣ (F4 q : ℤ) := by exact_mod_cast h4
  have i2 : (t : ℤ) ∣ (F12 q : ℤ) := by exact_mod_cast h12
  have i3 : (t : ℤ) ∣ 3 * ((q : ℤ) * q) := by
    have e : 3 * ((q : ℤ) * q) = (F4 q : ℤ) * (F4 q : ℤ) - (F12 q : ℤ) := by
      rw [F12_int hq, F4]; push_cast; ring
    rw [e]
    exact dvd_sub (Dvd.dvd.mul_right i1 _) i2
  have i4 : t ∣ 3 * (q * q) := by exact_mod_cast i3
  rcases (Nat.Prime.dvd_mul ht).1 i4 with h | h
  · have h3 : t = 3 := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_three).1 h
    rw [h3] at h4
    exact F4_not3 q h4
  · have hq' : t ∣ q := ((Nat.Prime.dvd_mul ht).1 h).elim id id
    have e : F4 q = q * q + 1 := rfl
    rw [e] at h4
    have : t ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.mul_left hq' q)).1 h4
    exact ht.one_lt.ne' (Nat.dvd_one.1 this)

/-- No odd prime divides `σ(q⁵)` and `q⁶ + 1 = (q - 1) σ(q⁵) + 2`. -/
theorem SP {t q : ℕ} (ht : t.Prime) (ht2 : t ≠ 2) (hq : 1 ≤ q) (h1 : t ∣ S6 q)
    (h2 : t ∣ F4 q * F12 q) : False := by
  rw [P6_eq hq] at h2
  have : t ∣ 2 := (Nat.dvd_add_right (Dvd.dvd.mul_left h1 _)).1 h2
  exact ht2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).1 this)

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

/-- `(q, r)` is not admissible, or `A B (r + 1) ∤ p^a q¹¹ r T` (`Pa` stands for `p^a`). -/
def chk (p Pa A T q r : ℕ) : Bool :=
  q % 2 == 0 || r % 2 == 0 || q < 3 || r < 3 || q == r || q == p || r == p ||
    Pa * (q * q * q * q * q * q * q * q * q * q * q) * r * T % (A * B12 q * (r + 1)) != 0

/-- The odd `q < 3 + 2 n`: `A / gcd(A, q¹¹ T)` is `r`, or it is `1` and then `r < T` or
`r = B / gcd(B, p^a T)`. -/
def okQ (p Pa A T n : ℕ) : Bool :=
  allOdd (fun q => if A / Nat.gcd A (q * q * q * q * q * q * q * q * q * q * q * T) == 1 then
      allOdd (fun r => chk p Pa A T q r) 3 (T / 2 - 1) &&
        chk p Pa A T q (B12 q / Nat.gcd (B12 q) (Pa * T))
    else chk p Pa A T q (A / Nat.gcd A (q * q * q * q * q * q * q * q * q * q * q * T))) 3 n

/-- `p < T`: the loop over the odd `q ≤ √T`. -/
def okPQ (p Pa A T : ℕ) : Bool := rootOK 2 T (iroot 2 T) && okQ p Pa A T (iroot 2 T / 2)

/-- One pair `(p, a)` with `p < T = 24 (a + 1)`: the loop over `q` unless `p^a ≥ 4 T⁸`. -/
def okAP (p a : ℕ) : Bool :=
  decide (4 * (24 * (a + 1)) ^ 8 ≤ p ^ a) || okPQ p (p ^ a) (gs p a) (24 * (a + 1))

/-- The odd `p ∈ [x, x + 2n)`, for one `a`. -/
def okAr (a x n : ℕ) : Bool := allOdd (fun p => okAP p a) x n

/-- The odd `p < T = 24 (a + 1)`, for one `a`. -/
def okA (a : ℕ) : Bool := okAr a 3 (12 * (a + 1) - 1)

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

/-- `rootOK 2 T y` and `q² < T` give `q ≤ y`. -/
theorem le_root {T y q : ℕ} (h : rootOK 2 T y = true) (hq : q * q < T) : q ≤ y := by
  simp only [rootOK, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hc
  have h1 : (y + 1) ^ 2 ≤ q * q := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

theorem chk_sound {p Pa A T q r : ℕ} (hq : q % 2 = 1) (hr : r % 2 = 1) (hq3 : 3 ≤ q)
    (hr3 : 3 ≤ r) (hqr : q ≠ r) (hpq : p ≠ q) (hpr : p ≠ r)
    (hd : A * B12 q * (r + 1) ∣ Pa * (q * q * q * q * q * q * q * q * q * q * q) * r * T)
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

theorem pow_big1 : ∀ M, 54 ≤ M → 4 * (24 * (M + 1)) ^ 8 ≤ 3 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : (24 * (M + 1 + 1)) ^ 8 ≤ 3 * (24 * (M + 1)) ^ 8 := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 54 := ⟨M - 54, by omega⟩
      ring_nf
      omega
    have e : 3 ^ (M + 1) = 3 * 3 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

/-- `p^a < 4 T⁸` gives `a ≤ 53`. -/
theorem a_le1 {p a : ℕ} (hp3 : 3 ≤ p) (h : p ^ a < 4 * (24 * (a + 1)) ^ 8) : a ≤ 53 := by
  by_contra hc
  have h2 : 3 ^ a ≤ p ^ a := Nat.pow_le_pow_left hp3 a
  have h3 := pow_big1 a (by omega)
  omega

/-! ### Running the search -/

/-- Every pair `(p, a)` with odd `p < T` and `11 ≤ a ≤ 53`. -/
theorem srch {a p : ℕ} (hlo : 11 ≤ a) (hhi : a ≤ 53) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 24 * (a + 1)) : okAP p a = true := by
  have c1 : okAll 11 18 = true := by decide +kernel
  have c2 : okAll 29 18 = true := by decide +kernel
  have c3 : okAll 47 7 = true := by decide +kernel
  rcases Nat.lt_or_ge a 29 with h1 | h1
  · exact allOdd_spec (okAll_spec c1 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 47 with h2 | h2
  · exact allOdd_spec (okAll_spec c2 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c3 a (by omega) (by omega)) p hp3 (by omega) (by omega)

theorem okPQ_of {p a : ℕ} (ha : 11 ≤ a) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 24 * (a + 1)) (hb : p ^ a < 4 * (24 * (a + 1)) ^ 8) :
    okPQ p (p ^ a) (gs p a) (24 * (a + 1)) = true := by
  have h := srch ha (a_le1 hp3 hb) hp3 hpo hpT
  simp only [okAP, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h1 | h1
  · omega
  · exact h1

/-! ## The setting: `A B C H = p^a q¹¹ r T` -/

/-- `x ⊥ n` gives `x¹¹ ⊥ n`. -/
theorem cop11 {x n : ℕ} (h : Nat.Coprime x n) :
    Nat.Coprime (x * x * x * x * x * x * x * x * x * x * x) n := by
  rw [show x * x * x * x * x * x * x * x * x * x * x = x ^ 11 by ring]
  exact Nat.Coprime.pow_left 11 h

/-- `n ⊥ x` gives `n ⊥ x¹¹`. -/
theorem cop11r {x n : ℕ} (h : Nat.Coprime n x) :
    Nat.Coprime n (x * x * x * x * x * x * x * x * x * x * x) := by
  rw [show x * x * x * x * x * x * x * x * x * x * x = x ^ 11 by ring]
  exact Nat.Coprime.pow_right 11 h

/-- `p^a q¹¹ r` (odd, distinct primes, `a ≥ 11`) with `A B (r + 1) H = p^a q¹¹ r T`. -/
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
  ha : 11 ≤ a
  hT : T = 24 * (a + 1)
  hA : A = gs p a
  hN : p ^ a * (q * q * q * q * q * q * q * q * q * q * q) * r * T = A * B12 q * (r + 1) * H

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

theorem p3 : 3 ≤ p := by have := c.hp.two_le; have := c.hpo; omega
theorem q3 : 3 ≤ q := by have := c.hq.two_le; have := c.hqo; omega
theorem r3 : 3 ≤ r := by have := c.hr.two_le; have := c.hro; omega
theorem T288 : 288 ≤ T := by have := c.ha; rw [c.hT]; omega
theorem Tev : T % 2 = 0 := by rw [c.hT]; omega
theorem Tpos : 0 < T := by have := c.T288; omega

theorem geom : (p - 1) * A + 1 = p ^ (a + 1) := by
  rw [c.hA]; exact gs_geom p (by have := c.p3; omega) a
theorem Alt : p ^ a < A := by rw [c.hA]; exact pow_lt_gs p a (by have := c.ha; omega)
theorem Apos : 0 < A := lt_of_le_of_lt (Nat.zero_le _) c.Alt
theorem pA : Nat.Coprime p A := by rw [c.hA]; exact (gs_coprime p a).symm
theorem paA : Nat.Coprime (p ^ a) A := Nat.Coprime.pow_left a c.pA

omit c in
theorem q11B : Nat.Coprime (q * q * q * q * q * q * q * q * q * q * q) (B12 q) := cop11 (B12_cop q).symm
omit c in
theorem rC : Nat.Coprime r (r + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right r)

theorem E1 : p ^ a ∣ B12 q * (r + 1) * H := by
  refine c.paA.dvd_of_dvd_mul_left
    (⟨q * q * q * q * q * q * q * q * q * q * q * r * T, ?_⟩ : p ^ a ∣ A * (B12 q * (r + 1) * H))
  rw [show A * (B12 q * (r + 1) * H) = A * B12 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem E3 : r ∣ A * B12 q * H := by
  refine rC.dvd_of_dvd_mul_left
    (⟨p ^ a * (q * q * q * q * q * q * q * q * q * q * q) * T, ?_⟩ : r ∣ (r + 1) * (A * B12 q * H))
  rw [show (r + 1) * (A * B12 q * H) = A * B12 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem D1 : A ∣ r * (q * q * q * q * q * q * q * q * q * q * q * T) := by
  refine c.paA.symm.dvd_of_dvd_mul_left
    (⟨B12 q * (r + 1) * H, ?_⟩ : A ∣ p ^ a * (r * (q * q * q * q * q * q * q * q * q * q * q * T)))
  rw [show p ^ a * (r * (q * q * q * q * q * q * q * q * q * q * q * T)) = p ^ a * (q * q * q * q * q * q * q * q * q * q * q) * r * T by ring, c.hN]
  ring

theorem D2 : B12 q ∣ r * (p ^ a * T) := by
  refine q11B.symm.dvd_of_dvd_mul_left
    (⟨A * (r + 1) * H, ?_⟩ : B12 q ∣ q * q * q * q * q * q * q * q * q * q * q * (r * (p ^ a * T)))
  rw [show q * q * q * q * q * q * q * q * q * q * q * (r * (p ^ a * T)) = p ^ a * (q * q * q * q * q * q * q * q * q * q * q) * r * T by ring, c.hN]
  ring

theorem Hpos : 0 < H := by
  rcases Nat.eq_zero_or_pos H with h | h
  · exfalso
    have e := c.hN
    rw [h, mul_zero] at e
    have : 0 < p ^ a * (q * q * q * q * q * q * q * q * q * q * q) * r * T := by
      have := c.hp.pos; have := c.hq.pos; have := c.hr.pos; have := c.Tpos; positivity
    omega
  · exact h

theorem HT : H < T := by
  by_contra hc
  have hc := not_lt.1 hc
  have h1 : p ^ a * (q * q * q * q * q * q * q * q * q * q * q) * r < A * B12 q * (r + 1) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' c.Alt (B12_gt q)) (by omega)
  have h2 := Nat.mul_lt_mul_of_pos_right h1 c.Tpos
  have h3 : A * B12 q * (r + 1) * T ≤ A * B12 q * (r + 1) * H := Nat.mul_le_mul_left _ hc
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

/-- A prime `t > T`, `t ≠ q`, is prime to `q¹¹ T`. -/
theorem cop_qT {t : ℕ} (ht : t.Prime) (htq : t ≠ q) (htT : T < t) :
    Nat.Coprime t (q * q * q * q * q * q * q * q * q * q * q * T) :=
  Nat.Coprime.mul_right (cop11r ((Nat.coprime_primes ht c.hq).2 htq)) (c.bigT ht htT)

theorem chkF (h : chk p (p ^ a) A T q r = true) : False :=
  chk_sound c.hqo c.hro c.q3 c.r3 c.hqr c.hpq c.hpr ⟨H, c.hN⟩ h

/-- A prime `r > T` divides `A` or `B`. -/
theorem rAB (hrT : T < r) : r ∣ A ∨ r ∣ B12 q :=
  (Nat.Prime.dvd_mul c.hr).1 ((c.bigH c.hr hrT).dvd_of_dvd_mul_right c.E3)

/-- `r ∣ A`: `A = r A₁` with `A₁ ∣ q¹¹ T`. -/
theorem rA_split (hrA : r ∣ A) :
    ∃ A1, A = r * A1 ∧ A1 ∣ q * q * q * q * q * q * q * q * q * q * q * T ∧ 1 ≤ A1 := by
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
theorem E1g : p ^ a ∣ Nat.gcd (p ^ a) (B12 q) * Nat.gcd (p ^ a) (r + 1) * H := dvd_gcd_gcd c.E1

/-- `r ∣ A`: `p^a ≤ p G² H²` with `G = gcd(p^a, B)`, from `p^a ∣ G D H` and `D² ≤ p^(a+1)`. -/
theorem pa_le_G (hrA : r ∣ A) :
    p ^ a ≤ p * (Nat.gcd (p ^ a) (B12 q) * Nat.gcd (p ^ a) (B12 q)) * (H * H) := by
  obtain ⟨A1, hA1, -, h1⟩ := c.rA_split hrA
  obtain ⟨-, hD2⟩ := c.rA_D hA1 h1
  obtain ⟨G, hG⟩ : ∃ G, G = Nat.gcd (p ^ a) (B12 q) := ⟨_, rfl⟩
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

/-- `r ∤ A`: `A ∣ q¹¹ T`. -/
theorem A_dvd (hrA : ¬ r ∣ A) : A ∣ q * q * q * q * q * q * q * q * q * q * q * T :=
  ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrA).symm.dvd_of_dvd_mul_left c.D1

theorem okPQ' (hpT : p < T) (hb : p ^ a < 4 * T ^ 8) : okPQ p (p ^ a) A T = true := by
  have h := okPQ_of c.ha c.p3 c.hpo (by rw [← c.hT]; exact hpT) (by rw [← c.hT]; exact hb)
  rw [← c.hT, ← c.hA] at h
  exact h

end Ctx

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

/-! ### `q² < T` and `p^a < 4 p T⁷` -/

/-- `q² < T`: `Φ₃(q)`, `Φ₄(q)` and `Φ₁₂(q)` divide `B ∣ p^a r T`, and no prime divides two of them
(`c34`, `c3_12`, `c4_12`). So one of them is prime to `p` and to `r`, and divides `T`; each of
them exceeds `q²`. -/
theorem q2T : q * q < T := by
  have hq1 : 1 ≤ q := by have := c.q3; omega
  have hq2 : 2 ≤ q := by have := c.q3; omega
  have hD : B12 q ∣ p ^ a * r * T := by
    have h := c.D2
    rwa [show r * (p ^ a * T) = p ^ a * r * T by ring] at h
  have hp2 : p ≠ 2 := by have := c.hpo; omega
  have hr2 : r ≠ 2 := by have := c.hro; omega
  have hF : ∀ F, F ∣ B12 q → ¬ p ∣ F → ¬ r ∣ F → F ≤ T := by
    intro F hFB hpF hrF
    have c1 : Nat.Coprime F (p ^ a * r) :=
      Nat.Coprime.mul_right
        (Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hpF).symm)
        ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrF).symm
    exact Nat.le_of_dvd c.Tpos (c1.dvd_of_dvd_mul_left (hFB.trans hD))
  have hfac := B12_fac hq1
  have h3B : F3 q ∣ B12 q := ⟨(q * q * q + 1) * (F4 q * F12 q), by rw [hfac, S6_F3]; ring⟩
  have h4B : F4 q ∣ B12 q := ⟨S6 q * F12 q, by rw [hfac]; ring⟩
  have h12B : F12 q ∣ B12 q := ⟨S6 q * F4 q, by rw [hfac]; ring⟩
  have l3 := sq_lt_F3 q
  have l4 := sq_lt_F4 q
  have l12 := sq_lt_F12 hq2
  by_cases hp4 : p ∣ F4 q
  · by_cases hr3 : r ∣ F3 q
    · have := hF (F12 q) h12B (fun h => c4_12 c.hp hq1 hp4 h) (fun h => c3_12 c.hr hr2 hq1 hr3 h)
      omega
    · have := hF (F3 q) h3B (fun h => c34 c.hp h hp4) hr3
      omega
  · by_cases hr4 : r ∣ F4 q
    · by_cases hp3 : p ∣ F3 q
      · have := hF (F12 q) h12B (fun h => c3_12 c.hp hp2 hq1 hp3 h)
          (fun h => c4_12 c.hr hq1 hr4 h)
        omega
      · have := hF (F3 q) h3B hp3 (fun h => c34 c.hr h hr4)
        omega
    · have := hF (F4 q) h4B hp4 hr4
      omega

/-- `gcd(p^a, B) ≤ σ(q⁵)`. If `p ∤ q⁶ + 1 = Φ₄(q) Φ₁₂(q)`, the gcd divides `σ(q⁵)`. Otherwise
`p ∤ σ(q⁵)` (`SP`) and `p` divides just one of `Φ₄(q)`, `Φ₁₂(q)` (`c4_12`), and the gcd divides
that one, which is at most `σ(q⁵)`. -/
theorem G_le : Nat.gcd (p ^ a) (B12 q) ≤ S6 q := by
  have hq1 : 1 ≤ q := by have := c.q3; omega
  have hp2 : p ≠ 2 := by have := c.hpo; omega
  have hfac := B12_fac hq1
  have key : ∀ X Y : ℕ, B12 q = X * Y → 0 < X → ¬ p ∣ Y → Nat.gcd (p ^ a) (B12 q) ≤ X := by
    intro X Y e hX hY
    have hc : Nat.Coprime (Nat.gcd (p ^ a) (B12 q)) Y :=
      Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _)
        (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hY))
    have hd : Nat.gcd (p ^ a) (B12 q) ∣ X * Y := by rw [← e]; exact Nat.gcd_dvd_right _ _
    exact Nat.le_of_dvd hX (hc.dvd_of_dvd_mul_right hd)
  have hS0 : 0 < S6 q := by unfold S6; omega
  by_cases hP : p ∣ F4 q * F12 q
  · have hS : ¬ p ∣ S6 q := fun h => SP c.hp hp2 hq1 h hP
    rcases (Nat.Prime.dvd_mul c.hp).1 hP with h4 | h12
    · have hn : ¬ p ∣ S6 q * F12 q := by
        intro h
        rcases (Nat.Prime.dvd_mul c.hp).1 h with h' | h'
        · exact hS h'
        · exact c4_12 c.hp hq1 h4 h'
      have h1 := key (F4 q) (S6 q * F12 q) (by rw [hfac]; ring) (by unfold F4; omega) hn
      have h2 := F4_le_S6 q
      omega
    · have hn : ¬ p ∣ S6 q * F4 q := by
        intro h
        rcases (Nat.Prime.dvd_mul c.hp).1 h with h' | h'
        · exact hS h'
        · exact c4_12 c.hp hq1 h' h12
      have h1 := key (F12 q) (S6 q * F4 q) (by rw [hfac]; ring) (by unfold F12; omega) hn
      have h2 := F12_le_S6 q
      omega
  · exact key (S6 q) (F4 q * F12 q) hfac hS0 hP

/-- `p^a < 4 p T⁷`. With `q² < T` (`q2T`) and `G = gcd(p^a, B) ≤ σ(q⁵) ≤ 2 q⁵` (`G_le`): if
`r < T`, `p^a ≤ G (r + 1) H < 2 q⁵ T²` (`E1g`); if `r ∣ A`, `p^a ≤ p G² H² < 4 p q¹⁰ T²`
(`pa_le_G`); otherwise `p^a < A ≤ q¹¹ T` (`A_dvd`). -/
theorem pq_bound : p ^ a < 4 * p * T ^ 7 := by
  have hQ := c.q2T
  have hT0 := c.Tpos
  have hH := c.HT
  have hq3 := c.q3
  have hp3 := c.p3
  have hqT : q < T := lt_of_le_of_lt (Nat.le_mul_self q) hQ
  have h5 : q * q * q * q * q < T ^ 3 := by
    calc q * q * q * q * q = q * q * (q * q) * q := by ring
      _ < T * T * T := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hQ hQ) hqT
      _ = T ^ 3 := by ring
  have h10 : q * q * q * q * q * (q * q * q * q * q) < T ^ 5 := by
    calc q * q * q * q * q * (q * q * q * q * q) = (q * q) ^ 5 := by ring
      _ < T ^ 5 := Nat.pow_lt_pow_left hQ (by norm_num)
  have hG : Nat.gcd (p ^ a) (B12 q) ≤ 2 * (q * q * q * q * q) := le_trans c.G_le (S6_le (by omega))
  have hT57 : 2 * T ^ 5 ≤ 4 * p * T ^ 7 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hT0 (by norm_num))
  rcases c.ne_T c.hro with hrT | hrT
  · -- `r < T`
    have hpa : 0 < p ^ a := pow_pos c.hp.pos a
    have hD : Nat.gcd (p ^ a) (r + 1) ≤ T :=
      le_trans (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) (by have := c.Tev; have := c.hro; omega)
    have hE := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hpa)
      (Nat.gcd_pos_of_pos_left _ hpa)) c.Hpos) c.E1g
    have h1 : Nat.gcd (p ^ a) (B12 q) * Nat.gcd (p ^ a) (r + 1) * H ≤
        2 * (q * q * q * q * q) * T * T := Nat.mul_le_mul (Nat.mul_le_mul hG hD) hH.le
    have h2 : 2 * (q * q * q * q * q) * T * T < 2 * T ^ 3 * T * T :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by omega) hT0) hT0
    have h3 : 2 * T ^ 3 * T * T = 2 * T ^ 5 := by ring
    omega
  by_cases hrA : r ∣ A
  · -- `r ∣ A`
    have h := c.pa_le_G hrA
    have hGG : Nat.gcd (p ^ a) (B12 q) * Nat.gcd (p ^ a) (B12 q) ≤ 4 * T ^ 5 := by
      have h1 := Nat.mul_le_mul hG hG
      have e : 2 * (q * q * q * q * q) * (2 * (q * q * q * q * q)) =
          4 * (q * q * q * q * q * (q * q * q * q * q)) := by ring
      omega
    have hHH : H * H < T * T := Nat.mul_lt_mul'' hH hH
    have hpos : 0 < p * (4 * T ^ 5) := Nat.mul_pos (by omega) (Nat.mul_pos (by norm_num) (pow_pos hT0 5))
    calc p ^ a ≤ p * (Nat.gcd (p ^ a) (B12 q) * Nat.gcd (p ^ a) (B12 q)) * (H * H) := h
      _ ≤ p * (4 * T ^ 5) * (H * H) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left p hGG)
      _ < p * (4 * T ^ 5) * (T * T) := Nat.mul_lt_mul_of_pos_left hHH hpos
      _ = 4 * p * T ^ 7 := by ring
  · -- `r ∤ A`: `A ∣ q¹¹ T`
    have h1 : A ≤ q * q * q * q * q * q * q * q * q * q * q * T := Nat.le_of_dvd (by have := c.Tpos; positivity) (c.A_dvd hrA)
    have h2 := c.Alt
    have h11 : q * q * q * q * q * q * q * q * q * q * q * T < T ^ 7 := by
      calc q * q * q * q * q * q * q * q * q * q * q * T = (q * q) ^ 5 * q * T := by ring
        _ < T ^ 5 * T * T := Nat.mul_lt_mul_of_pos_right
            (Nat.mul_lt_mul'' (Nat.pow_lt_pow_left hQ (by norm_num)) hqT) hT0
        _ = T ^ 7 := by ring
    have h3 : T ^ 7 ≤ 4 * p * T ^ 7 := by
      calc T ^ 7 = 1 * T ^ 7 := (one_mul _).symm
        _ ≤ 4 * p * T ^ 7 := Nat.mul_le_mul_right _ (by omega)
    omega

/-- `p < T`: otherwise `p^a ≥ p¹¹ > p T¹⁰ ≥ 4 p T⁷`. -/
theorem p_lt_T : p < T := by
  rcases c.ne_T c.hpo with h | h
  · exact h
  · exfalso
    have h1 := c.pq_bound
    have h2 : p * T ^ 10 ≤ p ^ a := by
      calc p * T ^ 10 ≤ p * p ^ 10 := Nat.mul_le_mul_left p (Nat.pow_le_pow_left h.le 10)
        _ = p ^ 11 := by ring
        _ ≤ p ^ a := Nat.pow_le_pow_right c.hp.pos c.ha
    have h4 : 4 ≤ T ^ 3 := le_trans (by norm_num : 4 ≤ 288 ^ 3) (Nat.pow_le_pow_left c.T288 3)
    have h3 : 4 * p * T ^ 7 ≤ p * T ^ 10 := by
      calc 4 * p * T ^ 7 ≤ T ^ 3 * p * T ^ 7 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4)
        _ = p * T ^ 10 := by ring
    omega

theorem pa_bound : p ^ a < 4 * T ^ 8 := by
  calc p ^ a < 4 * p * T ^ 7 := c.pq_bound
    _ ≤ 4 * T * T ^ 7 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 c.p_lt_T.le)
    _ = 4 * T ^ 8 := by ring

/-- The search `okPQ`: `A / gcd(A, q¹¹ T)` divides `r`; if it is `r` the search tried `(q, r)`;
if it is `1`, then `r < T` (tried) or `r ∣ B` and `r = B / gcd(B, p^a T)` (tried). -/
theorem elim : False := by
  have hP := c.okPQ' c.p_lt_T c.pa_bound
  simp only [okPQ, Bool.and_eq_true] at hP
  obtain ⟨hR, hP⟩ := hP
  have hqy := le_root hR c.q2T
  have hs := allOdd_spec hP q c.q3 (by omega) (by have := c.hqo; omega)
  have hA2 : A / Nat.gcd A (q * q * q * q * q * q * q * q * q * q * q * T) ∣ r := div_gcd_dvd c.Apos c.D1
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
      · have e := strip c.hr.pos hrB c.D2 (c.cop_paT c.hr c.hpr.symm hrT) (B12_pos q)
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
    (hpr : p ≠ r) (hqr : q ≠ r) (hn : OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 11 * r)) :
    gs p a * B12 q * (r + 1) ∣ p ^ a * (q * q * q * q * q * q * q * q * q * q * q) * r * (24 * (a + 1)) := by
  have hdvd : σ 1 (p ^ a * q ^ 11 * r) ∣ p ^ a * q ^ 11 * r * σ 0 (p ^ a * q ^ 11 * r) := by
    have h' := hn.2
    rwa [← sigma_one_apply, ← sigma_zero_apply] at h'
  have c1 : Nat.Coprime (p ^ a) (q ^ 11) := Nat.Coprime.pow a 11 ((Nat.coprime_primes hp hq).2 hpq)
  have c2 : Nat.Coprime (p ^ a * q ^ 11) r :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a ((Nat.coprime_primes hp hr).2 hpr))
      (Nat.Coprime.pow_left 11 ((Nat.coprime_primes hq hr).2 hqr))
  have s1 : ∀ x : ℕ, x.Prime → σ 1 x = x + 1 := fun x hx => by
    have := sigma_one_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    rw [this, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]
  have s0 : ∀ x : ℕ, x.Prime → σ 0 x = 2 := fun x hx => by
    have := sigma_zero_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    exact this
  have sq1 : σ 1 (q ^ 11) = B12 q := by
    rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, B12]
    ring
  rw [isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    sigma_one_apply_prime_pow hp, ← gs_eq_sum, sigma_zero_apply_prime_pow hp, sq1,
    sigma_zero_apply_prime_pow hq, s1 r hr, s0 r hr] at hdvd
  rw [show p ^ a * (q * q * q * q * q * q * q * q * q * q * q) * r * (24 * (a + 1)) =
    p ^ a * q ^ 11 * r * ((a + 1) * (11 + 1) * 2) by ring]
  exact hdvd

/-- The step: no odd `p^a q¹¹ r` (distinct primes, `a ≥ 11`) is harmonic. -/
theorem step_H1 : ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 11 ≤ a →
    Odd (p ^ a * q ^ 11 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 11 * r) := by
  intro p q r a hp hq hr hpq hpr hqr ha hodd hn
  obtain ⟨H, hH⟩ := harmonic_dvd hp hq hr hpq hpr hqr hn
  have hpodd : p % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat ((dvd_pow_self p (by omega)).mul_right (q ^ 11) |>.mul_right r))
  have hqodd : q % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat (((dvd_pow_self q (by norm_num)).mul_left (p ^ a)).mul_right r))
  have hrodd : r % 2 = 1 := Nat.odd_iff.1 (hodd.of_dvd_nat (Dvd.intro_left _ rfl))
  exact (Ctx.mk hp hq hr hpq hpr hqr hpodd hqodd hrodd ha rfl rfl hH).elim

end OreQ11

theorem OMA.solution : OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := OreQ11.step_H1
