import OMAReductions.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Step oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3
-- Credit: @chinwas

/-!
# No odd harmonic number has the form `p^a q¹⁴ r`

Step `H3` of the reduction
`oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1`: if
`p, q, r` are distinct odd primes and `a ≥ 14`, then `n = p^a q¹⁴ r` is not harmonic, that is,
`σ(n) ∤ n τ(n)`.

## Method

Write `A = σ(p^a) = 1 + p + ⋯ + p^a`, `B = σ(q¹⁴) = q¹⁴ + q¹³ + ⋯ + 1`, `C = r + 1` and
`T = τ(n) = 30(a + 1)`, and suppose `A B C H = p^a q¹⁴ r T` (`Ctx`). Then `0 < H < T`. Here
`B = Φ₃(q) Φ₅(q) Φ₁₅(q)` with `Φ₃(q) = q² + q + 1`, `Φ₅(q) = q⁴ + q³ + q² + q + 1` and
`Φ₁₅(q) = q⁸ - q⁷ + q⁵ - q⁴ + q³ - q + 1`, and no prime divides two of the three (`c35`, `c3_15`,
`c5_15`: integer combinations of them are `1`, `5` and `3`, and `5 ∤ Φ₃(q)`, `3 ∤ Φ₅(q)`).

* `q² < T` (`q2T`): the three factors divide `B ∣ p^a r T`, so one of them is prime to `p` and to `r`,
  divides `T`, and exceeds `q²`.
* `gcd(p^a, B) ≤ Φ₁₅(q) ≤ q⁸` (`G_le`), since `p` divides at most one of the factors.
* `p^a < p T¹⁰` (`pq_bound`). If `r < T`, `p^a ∣ gcd(p^a, B) gcd(p^a, r + 1) H`. If `r ∣ A`,
  `gcd(p^a, r + 1)² ≤ p^(a+1)` gives `p^a ≤ p gcd(p^a, B)² H²` (`pa_le_G`). Otherwise `A ∣ q¹⁴ T`.
  Hence `p < T` (`p_lt_T`) and `a ≤ 70`.
* The kernel runs over the odd `p < T` and the odd `q ≤ √T` (`okPQ`, `srch`): `A / gcd(A, q¹⁴ T)`
  is `r` or `1`, and in the second case `r < T` or `r = B / gcd(B, p^a T)` (`elim`). The square
  root is computed by Newton's method (`iroot`) and checked (`rootOK`).
-/
namespace OreQ14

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

/-! ## `B = σ(q¹⁴) = Φ₃(q) Φ₅(q) Φ₁₅(q)`

Here `Φ₃(q) = q² + q + 1`, `Φ₅(q) = q⁴ + q³ + q² + q + 1` and
`Φ₁₅(q) = q⁸ - q⁷ + q⁵ - q⁴ + q³ - q + 1`. -/

def B15 (q : ℕ) : ℕ :=
  q * q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q + q * q * q * q * q * q * q + q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1

theorem B15_cop (q : ℕ) : Nat.Coprime (B15 q) q := by
  rw [show B15 q = (q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q + q * q * q * q * q * q * q + q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1) * q + 1 by rw [B15]; ring]
  exact (Nat.coprime_mul_right_add_left 1 q _).2 (Nat.coprime_one_left q)

theorem B15_gt (q : ℕ) : q * q * q * q * q * q * q * q * q * q * q * q * q * q < B15 q := by rw [B15]; omega

theorem B15_pos (q : ℕ) : 0 < B15 q := by rw [B15]; omega

/-- `Φ₃(q) = q² + q + 1`. -/
def F3 (q : ℕ) : ℕ := q * q + q + 1

/-- `Φ₅(q) = q⁴ + q³ + q² + q + 1`. -/
def F5 (q : ℕ) : ℕ := q * q * q * q + q * q * q + q * q + q + 1

/-- `Φ₁₅(q) = q⁸ - q⁷ + q⁵ - q⁴ + q³ - q + 1`, written without subtraction except `q - 1`. -/
def F15 (q : ℕ) : ℕ :=
  q * q * q * q * q * q * q * (q - 1) + q * q * q * q * (q - 1) + q * (q - 1) * (q + 1) + 1

theorem B15_fac {q : ℕ} (hq : 1 ≤ q) : B15 q = F3 q * F5 q * F15 q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [B15, F3, F5, F15, Nat.add_sub_cancel]
  ring

/-- `Φ₁₅(q)` as an integer polynomial. -/
theorem F15_int {q : ℕ} (hq : 1 ≤ q) :
    (F15 q : ℤ) = (q : ℤ) ^ 8 - (q : ℤ) ^ 7 + (q : ℤ) ^ 5 - (q : ℤ) ^ 4 + (q : ℤ) ^ 3 - q + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [F15, Nat.add_sub_cancel]
  push_cast
  ring

theorem sq_lt_F3 (q : ℕ) : q * q < F3 q := by unfold F3; omega

theorem sq_lt_F5 (q : ℕ) : q * q < F5 q := by unfold F5; omega

theorem sq_lt_F15 {q : ℕ} (hq : 2 ≤ q) : q * q < F15 q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
  have e : F15 (k + 2) = (k + 2) * (k + 2) + 1 + (146 + 631 * k + 1181 * (k * k) + 1265 * (k * k * k) + 849 * (k * k * k * k) + 365 * (k * k * k * k * k) + 98 * (k * k * k * k * k * k) + 15 * (k * k * k * k * k * k * k) + (k * k * k * k * k * k * k * k)) := by
    rw [F15, show k + 2 - 1 = k + 1 by omega]
    ring
  omega

theorem F3_le_F5 (q : ℕ) : F3 q ≤ F5 q := by unfold F3 F5; omega

theorem F5_le_F15 {q : ℕ} (hq : 2 ≤ q) : F5 q ≤ F15 q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
  have e : F15 (k + 2) = F5 (k + 2) + (120 + 586 * k + 1151 * (k * k) + 1256 * (k * k * k) + 848 * (k * k * k * k) + 365 * (k * k * k * k * k) + 98 * (k * k * k * k * k * k) + 15 * (k * k * k * k * k * k * k) + (k * k * k * k * k * k * k * k)) := by
    rw [F15, F5, show k + 2 - 1 = k + 1 by omega]
    ring
  omega

theorem F15_le {q : ℕ} (hq : 1 ≤ q) : F15 q ≤ (q * q) ^ 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have e : ((k + 1) * (k + 1)) ^ 4 = F15 (k + 1) + (4 * k + 14 * (k * k) + 28 * (k * k * k) + 31 * (k * k * k * k) + 20 * (k * k * k * k * k) + 7 * (k * k * k * k * k * k) + (k * k * k * k * k * k * k)) := by
    rw [F15, Nat.add_sub_cancel]
    ring
  omega

/-! ### No prime divides two of the factors -/

/-- No prime divides `Φ₃(q)` and `Φ₅(q)`: `(q³ + 1) Φ₃(q) = q Φ₅(q) + 1`. -/
theorem c35 {t q : ℕ} (ht : t.Prime) (h3 : t ∣ F3 q) (h5 : t ∣ F5 q) : False := by
  have e : (q * q * q + 1) * F3 q = q * F5 q + 1 := by unfold F3 F5; ring
  have h1 : t ∣ q * F5 q + 1 := by rw [← e]; exact Dvd.dvd.mul_left h3 _
  have : t ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.mul_left h5 q)).1 h1
  exact ht.one_lt.ne' (Nat.dvd_one.1 this)

theorem F3_not5 (q : ℕ) : ¬ 5 ∣ F3 q := by
  intro h
  have key : ∀ x : ZMod 5, x * x + x + 1 ≠ 0 := by decide +kernel
  apply key (q : ZMod 5)
  have h0 := (ZMod.natCast_eq_zero_iff (F3 q) 5).2 h
  rw [F3] at h0
  push_cast at h0
  exact h0

/-- No prime divides `Φ₃(q)` and `Φ₁₅(q)`: an integer combination of them is `5`, and
`5 ∤ Φ₃(q)`. -/
theorem c3_15 {t q : ℕ} (ht : t.Prime) (hq : 1 ≤ q) (h3 : t ∣ F3 q) (h15 : t ∣ F15 q) : False := by
  have i1 : (t : ℤ) ∣ (F3 q : ℤ) := by exact_mod_cast h3
  have i2 : (t : ℤ) ∣ (F15 q : ℤ) := by exact_mod_cast h15
  have i3 : (t : ℤ) ∣ 5 := by
    have e : (5 : ℤ) = (F3 q : ℤ) * (4 - 4 * (q : ℤ) + (q : ℤ) ^ 2 + 2 * (q : ℤ) ^ 3 - 3 * (q : ℤ) ^ 4
        + (q : ℤ) ^ 5 + (q : ℤ) ^ 6 - (q : ℤ) ^ 7) + (F15 q : ℤ) * (1 + (q : ℤ)) := by
      rw [F15_int hq, F3]; push_cast; ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_right i1 _) (Dvd.dvd.mul_right i2 _)
  have i4 : t ∣ 5 := by exact_mod_cast i3
  have h5 : t = 5 := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_five).1 i4
  rw [h5] at h3
  exact F3_not5 q h3

theorem F5_not3 (q : ℕ) : ¬ 3 ∣ F5 q := by
  intro h
  have key : ∀ x : ZMod 3, x * x * x * x + x * x * x + x * x + x + 1 ≠ 0 := by decide +kernel
  apply key (q : ZMod 3)
  have h0 := (ZMod.natCast_eq_zero_iff (F5 q) 3).2 h
  rw [F5] at h0
  push_cast at h0
  exact h0

/-- No prime divides `Φ₅(q)` and `Φ₁₅(q)`: an integer combination of them is `3`, and
`3 ∤ Φ₅(q)`. -/
theorem c5_15 {t q : ℕ} (ht : t.Prime) (hq : 1 ≤ q) (h5 : t ∣ F5 q) (h15 : t ∣ F15 q) : False := by
  have i1 : (t : ℤ) ∣ (F5 q : ℤ) := by exact_mod_cast h5
  have i2 : (t : ℤ) ∣ (F15 q : ℤ) := by exact_mod_cast h15
  have i3 : (t : ℤ) ∣ 3 := by
    have e : (3 : ℤ) = (F5 q : ℤ) * (2 - 2 * (q : ℤ) + (q : ℤ) ^ 5 - (q : ℤ) ^ 6)
        + (F15 q : ℤ) * (1 + (q : ℤ) + (q : ℤ) ^ 2) := by
      rw [F15_int hq, F5]; push_cast; ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_right i1 _) (Dvd.dvd.mul_right i2 _)
  have i4 : t ∣ 3 := by exact_mod_cast i3
  have h3 : t = 3 := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_three).1 i4
  rw [h3] at h5
  exact F5_not3 q h5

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

/-- `(q, r)` is not admissible, or `A B (r + 1) ∤ p^a q¹⁴ r T` (`Pa` stands for `p^a`). -/
def chk (p Pa A T q r : ℕ) : Bool :=
  q % 2 == 0 || r % 2 == 0 || q < 3 || r < 3 || q == r || q == p || r == p ||
    Pa * (q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T % (A * B15 q * (r + 1)) != 0

/-- The odd `q < 3 + 2 n`: `A / gcd(A, q¹⁴ T)` is `r`, or it is `1` and then `r < T` or
`r = B / gcd(B, p^a T)`. -/
def okQ (p Pa A T n : ℕ) : Bool :=
  allOdd (fun q => if A / Nat.gcd A (q * q * q * q * q * q * q * q * q * q * q * q * q * q * T) == 1 then
      allOdd (fun r => chk p Pa A T q r) 3 (T / 2 - 1) &&
        chk p Pa A T q (B15 q / Nat.gcd (B15 q) (Pa * T))
    else chk p Pa A T q (A / Nat.gcd A (q * q * q * q * q * q * q * q * q * q * q * q * q * q * T))) 3 n

/-- `p < T`: the loop over the odd `q ≤ √T`. -/
def okPQ (p Pa A T : ℕ) : Bool := rootOK 2 T (iroot 2 T) && okQ p Pa A T (iroot 2 T / 2)

/-- One pair `(p, a)` with `p < T = 30 (a + 1)`: the loop over `q` unless `p^a ≥ p T¹⁰`. -/
def okAP (p a : ℕ) : Bool :=
  decide (p * (30 * (a + 1)) ^ 10 ≤ p ^ a) || okPQ p (p ^ a) (gs p a) (30 * (a + 1))

/-- The odd `p ∈ [x, x + 2n)`, for one `a`. -/
def okAr (a x n : ℕ) : Bool := allOdd (fun p => okAP p a) x n

/-- The odd `p < T = 30 (a + 1)`, for one `a`. -/
def okA (a : ℕ) : Bool := okAr a 3 (15 * (a + 1) - 1)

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
    (hd : A * B15 q * (r + 1) ∣ Pa * (q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T)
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

theorem pow_big1 : ∀ M, 70 ≤ M → (30 * (M + 2)) ^ 10 ≤ 3 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : (30 * (M + 1 + 2)) ^ 10 ≤ 3 * (30 * (M + 2)) ^ 10 := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 70 := ⟨M - 70, by omega⟩
      ring_nf
      omega
    have e : 3 ^ (M + 1) = 3 * 3 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

/-- `p ≥ 3` and `p^a < p T¹⁰` give `a ≤ 70`. -/
theorem a_le1 {p a : ℕ} (hp : 3 ≤ p) (h : p ^ a < p * (30 * (a + 1)) ^ 10) : a ≤ 70 := by
  by_contra hc
  obtain ⟨M, rfl⟩ : ∃ M, a = M + 1 := ⟨a - 1, by omega⟩
  rw [show p ^ (M + 1) = p * p ^ M by ring, show M + 1 + 1 = M + 2 by ring] at h
  have h1 : p ^ M < (30 * (M + 2)) ^ 10 := Nat.lt_of_mul_lt_mul_left h
  have h2 : 3 ^ M ≤ p ^ M := Nat.pow_le_pow_left hp M
  have h3 := pow_big1 M (by omega)
  omega

/-! ### Running the search -/

/-- Every pair `(p, a)` with odd `p < T` and `14 ≤ a ≤ 70`. -/
theorem srch {a p : ℕ} (hlo : 14 ≤ a) (hhi : a ≤ 70) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 30 * (a + 1)) : okAP p a = true := by
  have c1 : okAll 14 8 = true := by decide +kernel
  have c2 : okAll 22 14 = true := by decide +kernel
  have c3 : okAll 36 13 = true := by decide +kernel
  have c4 : okAll 49 11 = true := by decide +kernel
  have c5 : okAll 60 9 = true := by decide +kernel
  have c6 : okAll 69 2 = true := by decide +kernel
  rcases Nat.lt_or_ge a 22 with h1 | h1
  · exact allOdd_spec (okAll_spec c1 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 36 with h2 | h2
  · exact allOdd_spec (okAll_spec c2 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 49 with h3 | h3
  · exact allOdd_spec (okAll_spec c3 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 60 with h4 | h4
  · exact allOdd_spec (okAll_spec c4 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 69 with h5 | h5
  · exact allOdd_spec (okAll_spec c5 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c6 a (by omega) (by omega)) p hp3 (by omega) (by omega)

theorem okPQ_of {p a : ℕ} (ha : 14 ≤ a) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 30 * (a + 1)) (hb : p ^ a < p * (30 * (a + 1)) ^ 10) :
    okPQ p (p ^ a) (gs p a) (30 * (a + 1)) = true := by
  have h := srch ha (a_le1 hp3 hb) hp3 hpo hpT
  simp only [okAP, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h1 | h1
  · omega
  · exact h1

/-! ## The setting: `A B C H = p^a q¹⁴ r T` -/

/-- `x ⊥ n` gives `x¹⁴ ⊥ n`. -/
theorem cop14 {x n : ℕ} (h : Nat.Coprime x n) :
    Nat.Coprime (x * x * x * x * x * x * x * x * x * x * x * x * x * x) n := by
  rw [show x * x * x * x * x * x * x * x * x * x * x * x * x * x = x ^ 14 by ring]
  exact Nat.Coprime.pow_left 14 h

/-- `n ⊥ x` gives `n ⊥ x¹⁴`. -/
theorem cop14r {x n : ℕ} (h : Nat.Coprime n x) :
    Nat.Coprime n (x * x * x * x * x * x * x * x * x * x * x * x * x * x) := by
  rw [show x * x * x * x * x * x * x * x * x * x * x * x * x * x = x ^ 14 by ring]
  exact Nat.Coprime.pow_right 14 h

/-- `p^a q¹⁴ r` (odd, distinct primes, `a ≥ 14`) with `A B (r + 1) H = p^a q¹⁴ r T`. -/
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
  ha : 14 ≤ a
  hT : T = 30 * (a + 1)
  hA : A = gs p a
  hN : p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T = A * B15 q * (r + 1) * H

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

theorem p3 : 3 ≤ p := by have := c.hp.two_le; have := c.hpo; omega
theorem q3 : 3 ≤ q := by have := c.hq.two_le; have := c.hqo; omega
theorem r3 : 3 ≤ r := by have := c.hr.two_le; have := c.hro; omega
theorem T450 : 450 ≤ T := by have := c.ha; rw [c.hT]; omega
theorem Tev : T % 2 = 0 := by rw [c.hT]; omega
theorem Tpos : 0 < T := by have := c.T450; omega

theorem geom : (p - 1) * A + 1 = p ^ (a + 1) := by
  rw [c.hA]; exact gs_geom p (by have := c.p3; omega) a
theorem Alt : p ^ a < A := by rw [c.hA]; exact pow_lt_gs p a (by have := c.ha; omega)
theorem Apos : 0 < A := lt_of_le_of_lt (Nat.zero_le _) c.Alt
theorem pA : Nat.Coprime p A := by rw [c.hA]; exact (gs_coprime p a).symm
theorem paA : Nat.Coprime (p ^ a) A := Nat.Coprime.pow_left a c.pA

omit c in
theorem q14B : Nat.Coprime (q * q * q * q * q * q * q * q * q * q * q * q * q * q) (B15 q) := cop14 (B15_cop q).symm
omit c in
theorem rC : Nat.Coprime r (r + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right r)

theorem E1 : p ^ a ∣ B15 q * (r + 1) * H := by
  refine c.paA.dvd_of_dvd_mul_left
    (⟨q * q * q * q * q * q * q * q * q * q * q * q * q * q * r * T, ?_⟩ : p ^ a ∣ A * (B15 q * (r + 1) * H))
  rw [show A * (B15 q * (r + 1) * H) = A * B15 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem E3 : r ∣ A * B15 q * H := by
  refine rC.dvd_of_dvd_mul_left
    (⟨p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q) * T, ?_⟩ : r ∣ (r + 1) * (A * B15 q * H))
  rw [show (r + 1) * (A * B15 q * H) = A * B15 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem D1 : A ∣ r * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * T) := by
  refine c.paA.symm.dvd_of_dvd_mul_left
    (⟨B15 q * (r + 1) * H, ?_⟩ : A ∣ p ^ a * (r * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * T)))
  rw [show p ^ a * (r * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * T)) = p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T by ring, c.hN]
  ring

theorem D2 : B15 q ∣ r * (p ^ a * T) := by
  refine q14B.symm.dvd_of_dvd_mul_left
    (⟨A * (r + 1) * H, ?_⟩ : B15 q ∣ q * q * q * q * q * q * q * q * q * q * q * q * q * q * (r * (p ^ a * T)))
  rw [show q * q * q * q * q * q * q * q * q * q * q * q * q * q * (r * (p ^ a * T)) = p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T by ring, c.hN]
  ring

theorem Hpos : 0 < H := by
  rcases Nat.eq_zero_or_pos H with h | h
  · exfalso
    have e := c.hN
    rw [h, mul_zero] at e
    have : 0 < p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T := by
      have := c.hp.pos; have := c.hq.pos; have := c.hr.pos; have := c.Tpos; positivity
    omega
  · exact h

theorem HT : H < T := by
  by_contra hc
  have hc := not_lt.1 hc
  have h1 : p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r < A * B15 q * (r + 1) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' c.Alt (B15_gt q)) (by omega)
  have h2 := Nat.mul_lt_mul_of_pos_right h1 c.Tpos
  have h3 : A * B15 q * (r + 1) * T ≤ A * B15 q * (r + 1) * H := Nat.mul_le_mul_left _ hc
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

/-- A prime `t > T`, `t ≠ q`, is prime to `q¹⁴ T`. -/
theorem cop_qT {t : ℕ} (ht : t.Prime) (htq : t ≠ q) (htT : T < t) :
    Nat.Coprime t (q * q * q * q * q * q * q * q * q * q * q * q * q * q * T) :=
  Nat.Coprime.mul_right (cop14r ((Nat.coprime_primes ht c.hq).2 htq)) (c.bigT ht htT)

theorem chkF (h : chk p (p ^ a) A T q r = true) : False :=
  chk_sound c.hqo c.hro c.q3 c.r3 c.hqr c.hpq c.hpr ⟨H, c.hN⟩ h

/-- A prime `r > T` divides `A` or `B`. -/
theorem rAB (hrT : T < r) : r ∣ A ∨ r ∣ B15 q :=
  (Nat.Prime.dvd_mul c.hr).1 ((c.bigH c.hr hrT).dvd_of_dvd_mul_right c.E3)

/-- `r ∣ A`: `A = r A₁` with `A₁ ∣ q¹⁴ T`. -/
theorem rA_split (hrA : r ∣ A) :
    ∃ A1, A = r * A1 ∧ A1 ∣ q * q * q * q * q * q * q * q * q * q * q * q * q * q * T ∧ 1 ≤ A1 := by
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
theorem E1g : p ^ a ∣ Nat.gcd (p ^ a) (B15 q) * Nat.gcd (p ^ a) (r + 1) * H := dvd_gcd_gcd c.E1

/-- `r ∣ A`: `p^a ≤ p G² H²` with `G = gcd(p^a, B)`, from `p^a ∣ G D H` and `D² ≤ p^(a+1)`. -/
theorem pa_le_G (hrA : r ∣ A) :
    p ^ a ≤ p * (Nat.gcd (p ^ a) (B15 q) * Nat.gcd (p ^ a) (B15 q)) * (H * H) := by
  obtain ⟨A1, hA1, -, h1⟩ := c.rA_split hrA
  obtain ⟨-, hD2⟩ := c.rA_D hA1 h1
  obtain ⟨G, hG⟩ : ∃ G, G = Nat.gcd (p ^ a) (B15 q) := ⟨_, rfl⟩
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

/-- `r ∤ A`: `A ∣ q¹⁴ T`. -/
theorem A_dvd (hrA : ¬ r ∣ A) : A ∣ q * q * q * q * q * q * q * q * q * q * q * q * q * q * T :=
  ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrA).symm.dvd_of_dvd_mul_left c.D1

theorem okPQ' (hpT : p < T) (hb : p ^ a < p * T ^ 10) : okPQ p (p ^ a) A T = true := by
  have h := okPQ_of c.ha c.p3 c.hpo (by rw [← c.hT]; exact hpT) (by rw [← c.hT]; exact hb)
  rw [← c.hT, ← c.hA] at h
  exact h

end Ctx

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

/-! ### `q² < T` and `p^a < p T¹⁰` -/

/-- `q² < T`: `Φ₃(q)`, `Φ₅(q)` and `Φ₁₅(q)` divide `B ∣ p^a r T`, and no prime divides two of them
(`c35`, `c3_15`, `c5_15`). So one of them is prime to `p` and to `r`, and divides `T`; each of
them exceeds `q²`. -/
theorem q2T : q * q < T := by
  have hq1 : 1 ≤ q := by have := c.q3; omega
  have hq2 : 2 ≤ q := by have := c.q3; omega
  have hD : B15 q ∣ p ^ a * r * T := by
    have h := c.D2
    rwa [show r * (p ^ a * T) = p ^ a * r * T by ring] at h
  have hF : ∀ F, F ∣ B15 q → ¬ p ∣ F → ¬ r ∣ F → F ≤ T := by
    intro F hFB hpF hrF
    have c1 : Nat.Coprime F (p ^ a * r) :=
      Nat.Coprime.mul_right
        (Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hpF).symm)
        ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrF).symm
    exact Nat.le_of_dvd c.Tpos (c1.dvd_of_dvd_mul_left (hFB.trans hD))
  have hfac := B15_fac hq1
  have h3B : F3 q ∣ B15 q := ⟨F5 q * F15 q, by rw [hfac]; ring⟩
  have h5B : F5 q ∣ B15 q := ⟨F3 q * F15 q, by rw [hfac]; ring⟩
  have h15B : F15 q ∣ B15 q := ⟨F3 q * F5 q, by rw [hfac]; ring⟩
  have l3 := sq_lt_F3 q
  have l5 := sq_lt_F5 q
  have l15 := sq_lt_F15 hq2
  by_cases hp3 : p ∣ F3 q
  · by_cases hr5 : r ∣ F5 q
    · have := hF (F15 q) h15B (fun h => c3_15 c.hp hq1 hp3 h) (fun h => c5_15 c.hr hq1 hr5 h)
      omega
    · have := hF (F5 q) h5B (fun h => c35 c.hp hp3 h) hr5
      omega
  · by_cases hr3 : r ∣ F3 q
    · by_cases hp5 : p ∣ F5 q
      · have := hF (F15 q) h15B (fun h => c5_15 c.hp hq1 hp5 h) (fun h => c3_15 c.hr hq1 hr3 h)
        omega
      · have := hF (F5 q) h5B hp5 (fun h => c35 c.hr hr3 h)
        omega
    · have := hF (F3 q) h3B hp3 hr3
      omega

/-- `gcd(p^a, B) ≤ Φ₁₅(q)`: `p` divides at most one of `Φ₃(q)`, `Φ₅(q)`, `Φ₁₅(q)`, the gcd divides
that one (or the last), and `Φ₃(q) ≤ Φ₅(q) ≤ Φ₁₅(q)`. -/
theorem G_le : Nat.gcd (p ^ a) (B15 q) ≤ F15 q := by
  have hq1 : 1 ≤ q := by have := c.q3; omega
  have hq2 : 2 ≤ q := by have := c.q3; omega
  have hfac := B15_fac hq1
  have key : ∀ X Y : ℕ, B15 q = X * Y → 0 < X → ¬ p ∣ Y → Nat.gcd (p ^ a) (B15 q) ≤ X := by
    intro X Y e hX hY
    have hc : Nat.Coprime (Nat.gcd (p ^ a) (B15 q)) Y :=
      Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _)
        (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hY))
    have hd : Nat.gcd (p ^ a) (B15 q) ∣ X * Y := by rw [← e]; exact Nat.gcd_dvd_right _ _
    exact Nat.le_of_dvd hX (hc.dvd_of_dvd_mul_right hd)
  have l35 := F3_le_F5 q
  have l515 := F5_le_F15 hq2
  have h3p : 0 < F3 q := by unfold F3; omega
  have h5p : 0 < F5 q := by unfold F5; omega
  have h15p : 0 < F15 q := by unfold F15; omega
  by_cases hp3 : p ∣ F3 q
  · have hn : ¬ p ∣ F5 q * F15 q := by
      intro h
      rcases (Nat.Prime.dvd_mul c.hp).1 h with h' | h'
      · exact c35 c.hp hp3 h'
      · exact c3_15 c.hp hq1 hp3 h'
    have h1 := key (F3 q) (F5 q * F15 q) (by rw [hfac]; ring) h3p hn
    omega
  · by_cases hp5 : p ∣ F5 q
    · have hn : ¬ p ∣ F3 q * F15 q := by
        intro h
        rcases (Nat.Prime.dvd_mul c.hp).1 h with h' | h'
        · exact hp3 h'
        · exact c5_15 c.hp hq1 hp5 h'
      have h1 := key (F5 q) (F3 q * F15 q) (by rw [hfac]; ring) h5p hn
      omega
    · have hn : ¬ p ∣ F3 q * F5 q := by
        intro h
        rcases (Nat.Prime.dvd_mul c.hp).1 h with h' | h'
        · exact hp3 h'
        · exact hp5 h'
      exact key (F15 q) (F3 q * F5 q) (by rw [hfac]; ring) h15p hn

/-- `p^a < p T¹⁰`. With `q² < T` (`q2T`) and `G = gcd(p^a, B) ≤ Φ₁₅(q) ≤ q⁸ < T⁴` (`G_le`): if
`r < T`, `p^a ≤ G (r + 1) H < T⁶` (`E1g`); if `r ∣ A`, `p^a ≤ p G² H² < p T¹⁰` (`pa_le_G`);
otherwise `p^a < A ≤ q¹⁴ T < T⁸` (`A_dvd`). -/
theorem pq_bound : p ^ a < p * T ^ 10 := by
  have hQ := c.q2T
  have hT0 := c.Tpos
  have hH := c.HT
  have hq3 := c.q3
  have hp3 := c.p3
  have hG : Nat.gcd (p ^ a) (B15 q) ≤ (q * q) ^ 4 := le_trans c.G_le (F15_le (by omega))
  have hQ4 : (q * q) ^ 4 < T ^ 4 := Nat.pow_lt_pow_left hQ (by norm_num)
  have hpT : T ^ 8 ≤ p * T ^ 10 := by
    calc T ^ 8 = 1 * T ^ 8 := (one_mul _).symm
      _ ≤ p * T ^ 10 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hT0 (by norm_num))
  rcases c.ne_T c.hro with hrT | hrT
  · -- `r < T`
    have hpa : 0 < p ^ a := pow_pos c.hp.pos a
    have hD : Nat.gcd (p ^ a) (r + 1) ≤ T :=
      le_trans (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) (by have := c.Tev; have := c.hro; omega)
    have hE := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hpa)
      (Nat.gcd_pos_of_pos_left _ hpa)) c.Hpos) c.E1g
    have h1 : Nat.gcd (p ^ a) (B15 q) * Nat.gcd (p ^ a) (r + 1) * H ≤ (q * q) ^ 4 * T * T :=
      Nat.mul_le_mul (Nat.mul_le_mul hG hD) hH.le
    have h2 : (q * q) ^ 4 * T * T < T ^ 4 * T * T :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hQ4 hT0) hT0
    have h3 : T ^ 4 * T * T ≤ T ^ 8 := by
      calc T ^ 4 * T * T = T ^ 6 := by ring
        _ ≤ T ^ 8 := Nat.pow_le_pow_right hT0 (by norm_num)
    omega
  by_cases hrA : r ∣ A
  · -- `r ∣ A`
    have h := c.pa_le_G hrA
    have hGG : Nat.gcd (p ^ a) (B15 q) * Nat.gcd (p ^ a) (B15 q) ≤ T ^ 8 := by
      have h1 := Nat.mul_le_mul hG hG
      have h2 : (q * q) ^ 4 * (q * q) ^ 4 ≤ T ^ 4 * T ^ 4 := Nat.mul_le_mul hQ4.le hQ4.le
      have e : T ^ 4 * T ^ 4 = T ^ 8 := by ring
      omega
    have hHH : H * H < T * T := Nat.mul_lt_mul'' hH hH
    have hpos : 0 < p * T ^ 8 := Nat.mul_pos (by omega) (pow_pos hT0 8)
    calc p ^ a ≤ p * (Nat.gcd (p ^ a) (B15 q) * Nat.gcd (p ^ a) (B15 q)) * (H * H) := h
      _ ≤ p * T ^ 8 * (H * H) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left p hGG)
      _ < p * T ^ 8 * (T * T) := Nat.mul_lt_mul_of_pos_left hHH hpos
      _ = p * T ^ 10 := by ring
  · -- `r ∤ A`: `A ∣ q¹⁴ T`
    have h1 : A ≤ q * q * q * q * q * q * q * q * q * q * q * q * q * q * T := Nat.le_of_dvd (by have := c.Tpos; positivity) (c.A_dvd hrA)
    have h2 := c.Alt
    have h14 : q * q * q * q * q * q * q * q * q * q * q * q * q * q * T < T ^ 8 := by
      calc q * q * q * q * q * q * q * q * q * q * q * q * q * q * T = (q * q) ^ 7 * T := by ring
        _ < T ^ 7 * T := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hQ (by norm_num)) hT0
        _ = T ^ 8 := by ring
    omega

/-- `p < T`: otherwise `p^a ≥ p¹¹ ≥ p T¹⁰`. -/
theorem p_lt_T : p < T := by
  rcases c.ne_T c.hpo with h | h
  · exact h
  · exfalso
    have h1 := c.pq_bound
    have h2 : p * T ^ 10 ≤ p ^ a := by
      calc p * T ^ 10 ≤ p * p ^ 10 := Nat.mul_le_mul_left p (Nat.pow_le_pow_left h.le 10)
        _ = p ^ 11 := by ring
        _ ≤ p ^ a := Nat.pow_le_pow_right c.hp.pos (by have := c.ha; omega)
    omega

/-- The search `okPQ`: `A / gcd(A, q¹⁴ T)` divides `r`; if it is `r` the search tried `(q, r)`;
if it is `1`, then `r < T` (tried) or `r ∣ B` and `r = B / gcd(B, p^a T)` (tried). -/
theorem elim : False := by
  have hP := c.okPQ' c.p_lt_T c.pq_bound
  simp only [okPQ, Bool.and_eq_true] at hP
  obtain ⟨hR, hP⟩ := hP
  have hqy := le_root hR c.q2T
  have hs := allOdd_spec hP q c.q3 (by omega) (by have := c.hqo; omega)
  have hA2 : A / Nat.gcd A (q * q * q * q * q * q * q * q * q * q * q * q * q * q * T) ∣ r := div_gcd_dvd c.Apos c.D1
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
      · have e := strip c.hr.pos hrB c.D2 (c.cop_paT c.hr c.hpr.symm hrT) (B15_pos q)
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
    (hpr : p ≠ r) (hqr : q ≠ r) (hn : OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 14 * r)) :
    gs p a * B15 q * (r + 1) ∣ p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * (30 * (a + 1)) := by
  have hdvd : σ 1 (p ^ a * q ^ 14 * r) ∣ p ^ a * q ^ 14 * r * σ 0 (p ^ a * q ^ 14 * r) := by
    have h' := hn.2
    rwa [← sigma_one_apply, ← sigma_zero_apply] at h'
  have c1 : Nat.Coprime (p ^ a) (q ^ 14) := Nat.Coprime.pow a 14 ((Nat.coprime_primes hp hq).2 hpq)
  have c2 : Nat.Coprime (p ^ a * q ^ 14) r :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a ((Nat.coprime_primes hp hr).2 hpr))
      (Nat.Coprime.pow_left 14 ((Nat.coprime_primes hq hr).2 hqr))
  have s1 : ∀ x : ℕ, x.Prime → σ 1 x = x + 1 := fun x hx => by
    have := sigma_one_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    rw [this, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]
  have s0 : ∀ x : ℕ, x.Prime → σ 0 x = 2 := fun x hx => by
    have := sigma_zero_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    exact this
  have sq1 : σ 1 (q ^ 14) = B15 q := by
    rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, B15]
    ring
  rw [isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    sigma_one_apply_prime_pow hp, ← gs_eq_sum, sigma_zero_apply_prime_pow hp, sq1,
    sigma_zero_apply_prime_pow hq, s1 r hr, s0 r hr] at hdvd
  rw [show p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * (30 * (a + 1)) =
    p ^ a * q ^ 14 * r * ((a + 1) * (14 + 1) * 2) by ring]
  exact hdvd

/-- The step: no odd `p^a q¹⁴ r` (distinct primes, `a ≥ 14`) is harmonic. -/
theorem step_H1 : ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 14 ≤ a →
    Odd (p ^ a * q ^ 14 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 14 * r) := by
  intro p q r a hp hq hr hpq hpr hqr ha hodd hn
  obtain ⟨H, hH⟩ := harmonic_dvd hp hq hr hpq hpr hqr hn
  have hpodd : p % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat ((dvd_pow_self p (by omega)).mul_right (q ^ 14) |>.mul_right r))
  have hqodd : q % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat (((dvd_pow_self q (by norm_num)).mul_left (p ^ a)).mul_right r))
  have hrodd : r % 2 = 1 := Nat.odd_iff.1 (hodd.of_dvd_nat (Dvd.intro_left _ rfl))
  exact (Ctx.mk hp hq hr hpq hpr hqr hpodd hqodd hrodd ha rfl rfl hH).elim

end OreQ14

theorem OMA.solution : OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := OreQ14.step_H1
