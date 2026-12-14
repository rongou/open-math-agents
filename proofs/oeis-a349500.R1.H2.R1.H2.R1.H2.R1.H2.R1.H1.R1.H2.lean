import OMAReductions.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @chinwas

/-!
# No odd harmonic number has the form `p^a q⁵ r`

Step `H2` of the reduction `oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1`: if `p, q, r` are
distinct odd primes and `a ≥ 5`, then `n = p^a q⁵ r` is not harmonic, that is, `σ(n) ∤ n τ(n)`.

## Method

Write `A = σ(p^a) = 1 + p + ⋯ + p^a`, `B = σ(q⁵) = (q + 1)(q² + q + 1)(q² - q + 1)`, `C = r + 1`
and `T = τ(n) = 12(a + 1)`, and suppose `A B C H = p^a q⁵ r T` (`Ctx`). Then `0 < H < T`, and a
prime above `T` is prime to `H` and to `T`. No prime equals `T`, so each of `p, q, r` is below or
above `T`; `Ctx.elim` treats the cases.

* `q > T` (`cfg_qb`): `B ∣ r p^a T`, and each of the three factors of `B` exceeds `T`, so `p` or
  `r` divides it. The prime dividing `q² + q + 1` divides neither of the other factors, so the
  other prime divides `q + 1` and `q² - q + 1` and is `3`. Then `q² - q + 1` divides `3^e T` and
  `9 ∤ q² - q + 1`, so `q² - q + 1 ≤ 3 T`, which is false.
* `p > T > q`:
  * `r < T`: `p^a ∣ B < T⁵ < p⁵` (`cfg_bss`).
  * `r > T`, `r ∣ A`: `gcd(p^a, r + 1)² ≤ p^(a+1)` gives `a ≤ 9` and `B / gcd(B, T) = p^j` with
    `j ∈ {2, 3, 4}`, and the kernel tries these (`ok5i`).
  * `r > T`, `r ∣ B`: `A ∣ q⁵ T < p⁶` forces `a = 5` and `p ≤ 167`, and `σ(p⁵) ∤ 72 q⁵`
    (`ok5ii`).
* `p, q < T` (`cfg_pq`): `p^a < 2 p T¹²` (`pq_bound`), so `a ≤ 76`, and the kernel runs over the
  pairs `(p, a)` and the odd `q < T` (`srchA`): `A / gcd(A, q⁵ T)` is `r` or `1`; in the second
  case `r < T` or `r = B / gcd(B, p^a T)`.

Roots in the kernel use Newton's method (`isq`, `icb`, `iqt`) and every result is checked (`sqOK`,
`cbOK`, `qtOK`).
-/

namespace OreQ5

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

/-! ## `B = σ(q⁵) = (q + 1)(q² + q + 1)(q² - q + 1)` -/

def B6 (q : ℕ) : ℕ := q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1

/-- `q² - q + 1`, written as `q (q - 1) + 1`. -/
def F3 (q : ℕ) : ℕ := q * (q - 1) + 1

theorem B6_geom {q : ℕ} (hq : 1 ≤ q) : (q - 1) * B6 q + 1 = q * q * q * q * q * q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel, B6]
  ring

theorem B6_cop (q : ℕ) : Nat.Coprime (B6 q) q := by
  rw [show B6 q = (q * q * q * q + q * q * q + q * q + q + 1) * q + 1 by rw [B6]; ring]
  exact (Nat.coprime_mul_right_add_left 1 q _).2 (Nat.coprime_one_left q)

theorem B6_gt (q : ℕ) : q * q * q * q * q < B6 q := by rw [B6]; omega

theorem B6_pos (q : ℕ) : 0 < B6 q := by rw [B6]; omega

theorem B6_le {q : ℕ} (hq : 2 ≤ q) : B6 q ≤ 2 * (q * q * q * q * q) := by
  have h1 : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq
  have h2 : 2 * (q * q) ≤ q * q * q := by
    calc 2 * (q * q) ≤ q * (q * q) := Nat.mul_le_mul_right (q * q) hq
      _ = q * q * q := by ring
  have h3 : 2 * (q * q * q) ≤ q * q * q * q := by
    calc 2 * (q * q * q) ≤ q * (q * q * q) := Nat.mul_le_mul_right (q * q * q) hq
      _ = q * q * q * q := by ring
  have h4 : 2 * (q * q * q * q) ≤ q * q * q * q * q := by
    calc 2 * (q * q * q * q) ≤ q * (q * q * q * q) := Nat.mul_le_mul_right (q * q * q * q) hq
      _ = q * q * q * q * q := by ring
  rw [B6]
  omega

theorem B6_lt {q : ℕ} (hq : 1 ≤ q) :
    B6 q < (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) := by
  have e : (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) =
      B6 q + (4 * (q * q * q * q) + 9 * (q * q * q) + 9 * (q * q) + 4 * q) := by rw [B6]; ring
  omega

theorem B6_fac {q : ℕ} (hq : 1 ≤ q) : B6 q = (q + 1) * (q * q + q + 1) * F3 q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [B6, F3, Nat.add_sub_cancel]
  ring

/-- A prime does not divide both `q + 1` and `q² + q + 1`. -/
theorem F12 {t q : ℕ} (ht : t.Prime) (h1 : t ∣ q + 1) (h2 : t ∣ q * q + q + 1) : False := by
  rw [show q * q + q + 1 = q * (q + 1) + 1 by ring] at h2
  have h3 : t ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.mul_left h1 q)).1 h2
  exact ht.one_lt.ne' (Nat.dvd_one.1 h3)

/-- A prime does not divide both `q² + q + 1` and `q² - q + 1`. -/
theorem F23 {t q : ℕ} (ht : t.Prime) (h2 : t ∣ q * q + q + 1) (h3 : t ∣ F3 q) : False := by
  have e : q * q + q + 1 = F3 q + 2 * q := by
    rw [F3]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      ring
  have h4 : t ∣ 2 * q := (Nat.dvd_add_right h3).1 (e ▸ h2)
  rcases (Nat.Prime.dvd_mul ht).1 h4 with h5 | h5
  · have ht2 : t = 2 := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).1 h5
    rw [ht2] at h2
    have hev : Even (q * (q + 1)) := Nat.even_mul_succ_self q
    rw [show q * q + q + 1 = q * (q + 1) + 1 by ring] at h2
    obtain ⟨m, hm⟩ := hev
    omega
  · rw [show q * q + q + 1 = q * (q + 1) + 1 by ring] at h2
    have h6 : t ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.mul_right h5 (q + 1))).1 h2
    exact ht.one_lt.ne' (Nat.dvd_one.1 h6)

/-- A prime dividing `q + 1` and `q² - q + 1` is `3`. -/
theorem F13 {t q : ℕ} (ht : t.Prime) (h1 : t ∣ q + 1) (h3 : t ∣ F3 q) : t = 3 := by
  have e : (q + 1) * (q + 1) = F3 q + 3 * q := by
    rw [F3]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      ring
  have h4 : t ∣ F3 q + 3 * q := by rw [← e]; exact Dvd.dvd.mul_left h1 (q + 1)
  rcases (Nat.Prime.dvd_mul ht).1 ((Nat.dvd_add_right h3).1 h4) with h5 | h5
  · exact (Nat.prime_dvd_prime_iff_eq ht Nat.prime_three).1 h5
  · exfalso
    have h6 : t ∣ 1 := (Nat.dvd_add_right h5).1 h1
    exact ht.one_lt.ne' (Nat.dvd_one.1 h6)

/-- `9 ∤ q² - q + 1`. -/
theorem F3_not9 (q : ℕ) : ¬ 9 ∣ F3 q := by
  intro h
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · norm_num [F3] at h
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have key : ∀ x : ZMod 9, (x + 1) * x + 1 ≠ 0 := by decide
  apply key (k : ZMod 9)
  have h0 := (ZMod.natCast_eq_zero_iff (F3 (k + 1)) 9).2 h
  rw [F3, Nat.add_sub_cancel] at h0
  push_cast at h0
  exact h0

/-- `3^a > 12 (a + 1)` for `a ≥ 5`. -/
theorem pow3_big : ∀ a, 5 ≤ a → 12 * (a + 1) < 3 ^ a := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    rw [pow_succ]
    omega

/-! ## The finite search

The search runs in the kernel. Roots are computed by Newton's method (`isq`, `icb`, `iqt`) and
every use is guarded by a check (`sqOK`, `cbOK`, `qtOK`), so none of these needs a proof. -/

/-- `f x && f (x + 2) && ⋯` (`n` terms). -/
def allOdd (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | x, n + 1 => f x && allOdd f (x + 2) n

/-- Newton's iteration for the integer square root, with fuel. -/
def nwt2 (n : ℕ) : ℕ → ℕ → ℕ
  | 0, g => g
  | f + 1, g => if (g + n / g) / 2 < g then nwt2 n f ((g + n / g) / 2) else g

/-- An integer square root, used only through `sqOK`. -/
def isq (n : ℕ) : ℕ := if n ≤ 1 then n else nwt2 n 200 (1 <<< (Nat.log2 n / 2 + 1))

/-- Newton's iteration for the integer cube root, with fuel. -/
def nwt3 (n : ℕ) : ℕ → ℕ → ℕ
  | 0, g => g
  | f + 1, g =>
    if (2 * g + n / (g * g)) / 3 < g then nwt3 n f ((2 * g + n / (g * g)) / 3) else g

/-- An integer cube root, used only through `cbOK`. -/
def icb (n : ℕ) : ℕ := if n ≤ 1 then n else nwt3 n 200 (1 <<< (Nat.log2 n / 3 + 1))

/-- An integer fourth root, used only through `qtOK`. -/
def iqt (n : ℕ) : ℕ := isq (isq n)

def sqOK (n y : ℕ) : Bool := y * y ≤ n && n < (y + 1) * (y + 1)
def cbOK (n y : ℕ) : Bool := y * y * y ≤ n && n < (y + 1) * (y + 1) * (y + 1)
def qtOK (n y : ℕ) : Bool :=
  y * y * y * y ≤ n && n < (y + 1) * (y + 1) * (y + 1) * (y + 1)

/-- `(q, r)` is not admissible, or `A B (r + 1) ∤ p^a q⁵ r T` (`Pa` stands for `p^a`). -/
def chk (p Pa A T q r : ℕ) : Bool :=
  q % 2 == 0 || r % 2 == 0 || q < 3 || r < 3 || q == r || q == p || r == p ||
    Pa * (q * q * q * q * q) * r * T % (A * B6 q * (r + 1)) != 0

/-- `p, q < T`: `A / gcd(A, q⁵ T)` is `r`, or it is `1` and then `r < T` or
`r = B / gcd(B, p^a T)`. -/
def okPQ (p Pa A T : ℕ) : Bool :=
  allOdd (fun q => if A / Nat.gcd A (q * q * q * q * q * T) == 1 then
      allOdd (fun r => chk p Pa A T q r) 3 (T / 2 - 1) &&
        chk p Pa A T q (B6 q / Nat.gcd (B6 q) (Pa * T))
    else chk p Pa A T q (A / Nat.gcd A (q * q * q * q * q * T))) 3 (T / 2 - 1)

/-- `p < T`: `p^a ≥ 2 p T¹²`, or the search `okPQ` passes. -/
def okAP (p a : ℕ) : Bool :=
  decide (2 * p * (12 * (a + 1)) ^ 12 ≤ p ^ a) || okPQ p (p ^ a) (gs p a) (12 * (a + 1))

/-- The odd `p ∈ [x, x + 2 n)`, for one `a`. -/
def okAr (a x n : ℕ) : Bool := allOdd (fun p => okAP p a) x n

/-- The odd `p < T = 12 (a + 1)`, for one `a`. -/
def okA (a : ℕ) : Bool := okAr a 3 (6 * (a + 1) - 1)

def okAll (a0 : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => okA a0 && okAll (a0 + 1) k

/-- `p > T > q`, `r ∣ A`: `p^j = B / gcd(B, T)` with `j ∈ {2, 3, 4}` and `r = A / gcd(A, q⁵ T)`. -/
def ok5iP (a q p : ℕ) : Bool :=
  chk p (p ^ a) (gs p a) (12 * (a + 1)) q
    (gs p a / Nat.gcd (gs p a) (q * q * q * q * q * (12 * (a + 1))))

def ok5iM (a q M : ℕ) : Bool :=
  (sqOK M (isq M) && (isq M * isq M != M || ok5iP a q (isq M))) &&
    (cbOK M (icb M) && (icb M * icb M * icb M != M || ok5iP a q (icb M))) &&
    (qtOK M (iqt M) && (iqt M * iqt M * iqt M * iqt M != M || ok5iP a q (iqt M)))

def ok5i (a : ℕ) : Bool :=
  allOdd (fun q => ok5iM a q (B6 q / Nat.gcd (B6 q) (12 * (a + 1)))) 3 (6 * (a + 1) - 1)

/-- `a = 5`, `p > T = 72 > q`, `r ∣ B`: `σ(p⁵) ∤ 72 q⁵` for odd `p ∈ [73, 167]`. -/
def ok5ii : Bool :=
  allOdd (fun p => allOdd (fun q => q * q * q * q * q * 72 % gs p 5 != 0) 3 35) 73 48

/-! ### What the search covers -/

theorem allOdd_spec {f : ℕ → Bool} : ∀ {x n : ℕ}, allOdd f x n = true →
    ∀ y, x ≤ y → y < x + 2 * n → y % 2 = x % 2 → f y = true
  | x, 0, _, y, h1, h2, _ => by omega
  | x, n + 1, h, y, h1, h2, h3 => by
    simp only [allOdd, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact allOdd_spec h.2 y (by omega) (by omega) (by omega)

theorem sqOK_eq {n y k : ℕ} (h : sqOK n y = true) (h1 : k * k ≤ n) (h2 : n < (k + 1) * (k + 1)) :
    y = k := by
  simp only [sqOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have a1 : y < k + 1 := by
    by_contra hc
    have := Nat.mul_le_mul (not_lt.1 hc) (not_lt.1 hc)
    omega
  have a2 : k < y + 1 := by
    by_contra hc
    have := Nat.mul_le_mul (not_lt.1 hc) (not_lt.1 hc)
    omega
  omega

theorem cbOK_eq {n y k : ℕ} (h : cbOK n y = true) (h1 : k * k * k ≤ n)
    (h2 : n < (k + 1) * (k + 1) * (k + 1)) : y = k := by
  simp only [cbOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have a1 : y < k + 1 := by
    by_contra hc
    have := Nat.mul_le_mul (Nat.mul_le_mul (not_lt.1 hc) (not_lt.1 hc)) (not_lt.1 hc)
    omega
  have a2 : k < y + 1 := by
    by_contra hc
    have := Nat.mul_le_mul (Nat.mul_le_mul (not_lt.1 hc) (not_lt.1 hc)) (not_lt.1 hc)
    omega
  omega

theorem qtOK_eq {n y k : ℕ} (h : qtOK n y = true) (h1 : k * k * k * k ≤ n)
    (h2 : n < (k + 1) * (k + 1) * (k + 1) * (k + 1)) : y = k := by
  simp only [qtOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have a1 : y < k + 1 := by
    by_contra hc
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (not_lt.1 hc) (not_lt.1 hc))
      (not_lt.1 hc)) (not_lt.1 hc)
    omega
  have a2 : k < y + 1 := by
    by_contra hc
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (not_lt.1 hc) (not_lt.1 hc))
      (not_lt.1 hc)) (not_lt.1 hc)
    omega
  omega

theorem lt_succ_sq (k : ℕ) : k * k < (k + 1) * (k + 1) :=
  Nat.mul_lt_mul'' (Nat.lt_succ_self k) (Nat.lt_succ_self k)

theorem lt_succ_cb (k : ℕ) : k * k * k < (k + 1) * (k + 1) * (k + 1) :=
  Nat.mul_lt_mul'' (lt_succ_sq k) (Nat.lt_succ_self k)

theorem lt_succ_qt (k : ℕ) : k * k * k * k < (k + 1) * (k + 1) * (k + 1) * (k + 1) :=
  Nat.mul_lt_mul'' (lt_succ_cb k) (Nat.lt_succ_self k)

theorem chk_sound {p Pa A T q r : ℕ} (hq : q % 2 = 1) (hr : r % 2 = 1) (hq3 : 3 ≤ q)
    (hr3 : 3 ≤ r) (hqr : q ≠ r) (hpq : p ≠ q) (hpr : p ≠ r)
    (hd : A * B6 q * (r + 1) ∣ Pa * (q * q * q * q * q) * r * T)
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

/-- `M = y^j` (`2 ≤ j ≤ 4`): `ok5iP` ran for `y`. -/
theorem ok5iM_spec {a q M y : ℕ} (h : ok5iM a q M = true)
    (hM : M = y * y ∨ M = y * y * y ∨ M = y * y * y * y) : ok5iP a q y = true := by
  simp only [ok5iM, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨hsq, hs2⟩, hcb, hc2⟩, hqt, hq2⟩ := h
  rcases hM with rfl | rfl | rfl
  · have hy : isq (y * y) = y := sqOK_eq hsq le_rfl (lt_succ_sq y)
    rw [hy] at hs2
    rcases hs2 with h | h
    · exact absurd rfl h
    · exact h
  · have hy : icb (y * y * y) = y := cbOK_eq hcb le_rfl (lt_succ_cb y)
    rw [hy] at hc2
    rcases hc2 with h | h
    · exact absurd rfl h
    · exact h
  · have hy : iqt (y * y * y * y) = y := qtOK_eq hqt le_rfl (lt_succ_qt y)
    rw [hy] at hq2
    rcases hq2 with h | h
    · exact absurd rfl h
    · exact h

theorem okAll_spec : ∀ {a0 k : ℕ}, okAll a0 k = true → ∀ a, a0 ≤ a → a < a0 + k → okA a = true
  | a0, 0, _, a, h1, h2 => by omega
  | a0, k + 1, h, a, h1, h2 => by
    simp only [okAll, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact okAll_spec h.2 a (by omega) (by omega)

/-! ### The exponent is at most `76` -/

theorem pow_big1 : ∀ M, 76 ≤ M → 2 * (12 * (M + 2)) ^ 12 ≤ 3 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : 2 * (12 * (M + 1 + 2)) ^ 12 ≤ 3 * (2 * (12 * (M + 2)) ^ 12) := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 76 := ⟨M - 76, by omega⟩
      ring_nf
      omega
    have e : 3 ^ (M + 1) = 3 * 3 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

theorem a_le1 {p a : ℕ} (hp3 : 3 ≤ p) (h : p ^ a < 2 * p * (12 * (a + 1)) ^ 12) : a ≤ 76 := by
  by_contra hc
  obtain ⟨M, rfl⟩ : ∃ M, a = M + 1 := ⟨a - 1, by omega⟩
  rw [pow_succ, show M + 1 + 1 = M + 2 by ring,
    show 2 * p * (12 * (M + 2)) ^ 12 = p * (2 * (12 * (M + 2)) ^ 12) by ring, mul_comm] at h
  have h1 : p ^ M < 2 * (12 * (M + 2)) ^ 12 := Nat.lt_of_mul_lt_mul_left h
  have h2 : 3 ^ M ≤ p ^ M := Nat.pow_le_pow_left hp3 M
  have h3 := pow_big1 M (by omega)
  omega

/-! ### Running the search -/

/-- The search for `p < T`, `5 ≤ a ≤ 15`. Each `decide +kernel` checks its part in an auxiliary
lemma at once, so the kernel runs the parts one after another and its peak memory is that of one
part. The exponents `10 ≤ a ≤ 15` are split by the range of `p`. -/
theorem srchLo {a p : ℕ} (h5 : 5 ≤ a) (h15 : a ≤ 15) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 12 * (a + 1)) : okAP p a = true := by
  have c1 : okAll 5 2 = true := by decide +kernel
  have c2 : okAll 7 1 = true := by decide +kernel
  have c3 : okAll 8 1 = true := by decide +kernel
  have c4 : okAll 9 1 = true := by decide +kernel
  have c5 : okAr 10 3 32 = true := by decide +kernel
  have c6 : okAr 10 67 33 = true := by decide +kernel
  have c7 : okAr 11 3 35 = true := by decide +kernel
  have c8 : okAr 11 73 36 = true := by decide +kernel
  have c9 : okAr 12 3 38 = true := by decide +kernel
  have c10 : okAr 12 79 39 = true := by decide +kernel
  have c11 : okAr 13 3 41 = true := by decide +kernel
  have c12 : okAr 13 85 42 = true := by decide +kernel
  have c13 : okAr 14 3 31 = true := by decide +kernel
  have c14 : okAr 14 65 58 = true := by decide +kernel
  have c15 : okAr 15 3 23 = true := by decide +kernel
  have c16 : okAr 15 49 72 = true := by decide +kernel
  rcases (show a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a < 10 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | ha
  · rcases Nat.lt_or_ge p 67 with h | h
    · exact allOdd_spec c5 p hp3 (by omega) (by omega)
    · exact allOdd_spec c6 p h (by omega) (by omega)
  · rcases Nat.lt_or_ge p 73 with h | h
    · exact allOdd_spec c7 p hp3 (by omega) (by omega)
    · exact allOdd_spec c8 p h (by omega) (by omega)
  · rcases Nat.lt_or_ge p 79 with h | h
    · exact allOdd_spec c9 p hp3 (by omega) (by omega)
    · exact allOdd_spec c10 p h (by omega) (by omega)
  · rcases Nat.lt_or_ge p 85 with h | h
    · exact allOdd_spec c11 p hp3 (by omega) (by omega)
    · exact allOdd_spec c12 p h (by omega) (by omega)
  · rcases Nat.lt_or_ge p 65 with h | h
    · exact allOdd_spec c13 p hp3 (by omega) (by omega)
    · exact allOdd_spec c14 p h (by omega) (by omega)
  · rcases Nat.lt_or_ge p 49 with h | h
    · exact allOdd_spec c15 p hp3 (by omega) (by omega)
    · exact allOdd_spec c16 p h (by omega) (by omega)
  · have hA : okA a = true := by
      rcases Nat.lt_or_ge a 7 with h1 | h1
      · exact okAll_spec c1 a h5 h1
      rcases Nat.lt_or_ge a 8 with h2 | h2
      · exact okAll_spec c2 a h1 h2
      rcases Nat.lt_or_ge a 9 with h3 | h3
      · exact okAll_spec c3 a h2 h3
      · exact okAll_spec c4 a h3 (by omega)
    exact allOdd_spec hA p hp3 (by omega) (by omega)

/-- The search for `p < T`, `16 ≤ a ≤ 76` (a separate theorem, so that the two halves of the
search have their own heartbeat budgets). -/
theorem srchHi {a : ℕ} (h16 : 16 ≤ a) (h76 : a ≤ 76) : okA a = true := by
  have c17 : okAll 16 1 = true := by decide +kernel
  have c18 : okAll 17 1 = true := by decide +kernel
  have c19 : okAll 18 1 = true := by decide +kernel
  have c20 : okAll 19 1 = true := by decide +kernel
  have c21 : okAll 20 2 = true := by decide +kernel
  have c22 : okAll 22 2 = true := by decide +kernel
  have c23 : okAll 24 3 = true := by decide +kernel
  have c24 : okAll 27 3 = true := by decide +kernel
  have c25 : okAll 30 4 = true := by decide +kernel
  have c26 : okAll 34 5 = true := by decide +kernel
  have c27 : okAll 39 7 = true := by decide +kernel
  have c28 : okAll 46 8 = true := by decide +kernel
  have c29 : okAll 54 10 = true := by decide +kernel
  have c30 : okAll 64 9 = true := by decide +kernel
  have c31 : okAll 73 4 = true := by decide +kernel
  rcases Nat.lt_or_ge a 17 with h1 | h1
  · exact okAll_spec c17 a h16 h1
  rcases Nat.lt_or_ge a 18 with h2 | h2
  · exact okAll_spec c18 a h1 h2
  rcases Nat.lt_or_ge a 19 with h3 | h3
  · exact okAll_spec c19 a h2 h3
  rcases Nat.lt_or_ge a 20 with h4 | h4
  · exact okAll_spec c20 a h3 h4
  rcases Nat.lt_or_ge a 22 with h6 | h6
  · exact okAll_spec c21 a h4 h6
  rcases Nat.lt_or_ge a 24 with h7 | h7
  · exact okAll_spec c22 a h6 h7
  rcases Nat.lt_or_ge a 27 with h8 | h8
  · exact okAll_spec c23 a h7 h8
  rcases Nat.lt_or_ge a 30 with h9 | h9
  · exact okAll_spec c24 a h8 h9
  rcases Nat.lt_or_ge a 34 with h10 | h10
  · exact okAll_spec c25 a h9 h10
  rcases Nat.lt_or_ge a 39 with h11 | h11
  · exact okAll_spec c26 a h10 h11
  rcases Nat.lt_or_ge a 46 with h12 | h12
  · exact okAll_spec c27 a h11 h12
  rcases Nat.lt_or_ge a 54 with h13 | h13
  · exact okAll_spec c28 a h12 h13
  rcases Nat.lt_or_ge a 64 with h14 | h14
  · exact okAll_spec c29 a h13 h14
  rcases Nat.lt_or_ge a 73 with h15 | h15
  · exact okAll_spec c30 a h14 h15
  · exact okAll_spec c31 a h15 (by omega)

/-- The search for `p < T`, `5 ≤ a ≤ 76`. -/
theorem srchA {a p : ℕ} (h5 : 5 ≤ a) (h76 : a ≤ 76) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 12 * (a + 1)) : okAP p a = true := by
  rcases Nat.lt_or_ge a 16 with h | h
  · exact srchLo h5 (by omega) hp3 hpo hpT
  · exact allOdd_spec (srchHi h h76) p hp3 (by omega) (by omega)

/-- `p < T` with `p^a < 2 p T¹²`: the search `okPQ` passed. -/
theorem okPQ_of {p a : ℕ} (h5 : 5 ≤ a) (hp3 : 3 ≤ p) (hpo : p % 2 = 1) (hpT : p < 12 * (a + 1))
    (hb : p ^ a < 2 * p * (12 * (a + 1)) ^ 12) :
    okPQ p (p ^ a) (gs p a) (12 * (a + 1)) = true := by
  have h := srchA h5 (a_le1 hp3 hb) hp3 hpo hpT
  simp only [okAP, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact absurd hb (not_lt.2 h)
  · exact h

theorem ok5i_true {a : ℕ} (h5 : 5 ≤ a) (h9 : a ≤ 9) : ok5i a = true := by
  have c : ok5i 5 && ok5i 6 && ok5i 7 && ok5i 8 && ok5i 9 = true := by decide +kernel
  simp only [Bool.and_eq_true] at c
  interval_cases a
  · exact c.1.1.1.1
  · exact c.1.1.1.2
  · exact c.1.1.2
  · exact c.1.2
  · exact c.2

theorem ok5ii_true : ok5ii = true := by decide +kernel

/-! ## The setting: `A B C H = p^a q⁵ r T` -/

/-- `x ⊥ n` gives `x⁵ ⊥ n`. -/
theorem cop5 {x n : ℕ} (h : Nat.Coprime x n) : Nat.Coprime (x * x * x * x * x) n :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left h h) h) h) h

/-- `n ⊥ x` gives `n ⊥ x⁵`. -/
theorem cop5r {x n : ℕ} (h : Nat.Coprime n x) : Nat.Coprime n (x * x * x * x * x) :=
  Nat.Coprime.mul_right
    (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right h h) h) h) h

/-- `p^a q⁵ r` (odd, distinct primes, `a ≥ 5`) with `A B (r + 1) H = p^a q⁵ r T`. -/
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
  ha : 5 ≤ a
  hT : T = 12 * (a + 1)
  hA : A = gs p a
  hN : p ^ a * (q * q * q * q * q) * r * T = A * B6 q * (r + 1) * H

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

theorem p3 : 3 ≤ p := by have := c.hp.two_le; have := c.hpo; omega
theorem q3 : 3 ≤ q := by have := c.hq.two_le; have := c.hqo; omega
theorem r3 : 3 ≤ r := by have := c.hr.two_le; have := c.hro; omega
theorem T72 : 72 ≤ T := by have := c.ha; rw [c.hT]; omega
theorem Tev : T % 2 = 0 := by rw [c.hT]; omega
theorem Tpos : 0 < T := by have := c.T72; omega

theorem geom : (p - 1) * A + 1 = p ^ (a + 1) := by
  rw [c.hA]; exact gs_geom p (by have := c.p3; omega) a
theorem Alt : p ^ a < A := by rw [c.hA]; exact pow_lt_gs p a (by have := c.ha; omega)
theorem Apos : 0 < A := lt_of_le_of_lt (Nat.zero_le _) c.Alt
theorem pA : Nat.Coprime p A := by rw [c.hA]; exact (gs_coprime p a).symm
theorem paA : Nat.Coprime (p ^ a) A := Nat.Coprime.pow_left a c.pA

omit c in
theorem q5B : Nat.Coprime (q * q * q * q * q) (B6 q) := cop5 (B6_cop q).symm
omit c in
theorem rC : Nat.Coprime r (r + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right r)

theorem E1 : p ^ a ∣ B6 q * (r + 1) * H := by
  refine c.paA.dvd_of_dvd_mul_left
    (⟨q * q * q * q * q * r * T, ?_⟩ : p ^ a ∣ A * (B6 q * (r + 1) * H))
  rw [show A * (B6 q * (r + 1) * H) = A * B6 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem E3 : r ∣ A * B6 q * H := by
  refine rC.dvd_of_dvd_mul_left
    (⟨p ^ a * (q * q * q * q * q) * T, ?_⟩ : r ∣ (r + 1) * (A * B6 q * H))
  rw [show (r + 1) * (A * B6 q * H) = A * B6 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem D1 : A ∣ r * (q * q * q * q * q * T) := by
  refine c.paA.symm.dvd_of_dvd_mul_left
    (⟨B6 q * (r + 1) * H, ?_⟩ : A ∣ p ^ a * (r * (q * q * q * q * q * T)))
  rw [show p ^ a * (r * (q * q * q * q * q * T)) = p ^ a * (q * q * q * q * q) * r * T by ring,
    c.hN]
  ring

theorem D2 : B6 q ∣ r * (p ^ a * T) := by
  refine q5B.symm.dvd_of_dvd_mul_left
    (⟨A * (r + 1) * H, ?_⟩ : B6 q ∣ q * q * q * q * q * (r * (p ^ a * T)))
  rw [show q * q * q * q * q * (r * (p ^ a * T)) = p ^ a * (q * q * q * q * q) * r * T by ring,
    c.hN]
  ring

theorem Hpos : 0 < H := by
  rcases Nat.eq_zero_or_pos H with h | h
  · exfalso
    have e := c.hN
    rw [h, mul_zero] at e
    have : 0 < p ^ a * (q * q * q * q * q) * r * T := by
      have := c.hp.pos; have := c.hq.pos; have := c.hr.pos; have := c.Tpos; positivity
    omega
  · exact h

theorem HT : H < T := by
  by_contra hc
  have hc := not_lt.1 hc
  have h1 : p ^ a * (q * q * q * q * q) * r < A * B6 q * (r + 1) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' c.Alt (B6_gt q)) (by omega)
  have h2 := Nat.mul_lt_mul_of_pos_right h1 c.Tpos
  have h3 : A * B6 q * (r + 1) * T ≤ A * B6 q * (r + 1) * H := Nat.mul_le_mul_left _ hc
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

/-- A prime `t > T`, `t ≠ q`, is prime to `q⁵ T`. -/
theorem cop_qT {t : ℕ} (ht : t.Prime) (htq : t ≠ q) (htT : T < t) :
    Nat.Coprime t (q * q * q * q * q * T) :=
  Nat.Coprime.mul_right (cop5r ((Nat.coprime_primes ht c.hq).2 htq)) (c.bigT ht htT)

theorem chkF (h : chk p (p ^ a) A T q r = true) : False :=
  chk_sound c.hqo c.hro c.q3 c.r3 c.hqr c.hpq c.hpr ⟨H, c.hN⟩ h

/-- `p^a ∣ X Y H` with `X ≤ U`, `Y ≤ V`: `p^a < U V T`. -/
theorem pa_lt {X Y U V : ℕ} (h : p ^ a ∣ X * Y * H) (hX : X ≤ U) (hY : Y ≤ V) (hX0 : 0 < X)
    (hY0 : 0 < Y) : p ^ a < U * V * T := by
  calc p ^ a ≤ X * Y * H := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hX0 hY0) c.Hpos) h
    _ ≤ U * V * H := Nat.mul_le_mul_right H (Nat.mul_le_mul hX hY)
    _ < U * V * T := Nat.mul_lt_mul_of_pos_left c.HT
        (Nat.mul_pos (lt_of_lt_of_le hX0 hX) (lt_of_lt_of_le hY0 hY))

/-- A prime `r > T` divides `A` or `B`. -/
theorem rAB (hrT : T < r) : r ∣ A ∨ r ∣ B6 q :=
  (Nat.Prime.dvd_mul c.hr).1 ((c.bigH c.hr hrT).dvd_of_dvd_mul_right c.E3)

/-- A prime `r > T` does not divide both `A` and `B`. -/
theorem not_both (hrT : T < r) (h1 : r ∣ A) (h2 : r ∣ B6 q) : False := by
  have h3 : r * r ∣ A * B6 q * (r + 1) * H :=
    Dvd.dvd.mul_right (Dvd.dvd.mul_right (Nat.mul_dvd_mul h1 h2) _) _
  rw [← c.hN,
    show p ^ a * (q * q * q * q * q) * r * T = r * (p ^ a * (q * q * q * q * q) * T) by ring] at h3
  have h5 : r ∣ p ^ a * (q * q * q * q * q) * T := Nat.dvd_of_mul_dvd_mul_left c.hr.pos h3
  have hc : Nat.Coprime r (p ^ a * (q * q * q * q * q) * T) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right a ((Nat.coprime_primes c.hr c.hp).2 c.hpr.symm))
      (cop5r ((Nat.coprime_primes c.hr c.hq).2 c.hqr.symm))) (c.bigT c.hr hrT)
  exact c.hr.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc h5)

/-- `r ∣ A`: `A = r A₁` with `A₁ ∣ q⁵ T`. -/
theorem rA_split (hrA : r ∣ A) : ∃ A1, A = r * A1 ∧ A1 ∣ q * q * q * q * q * T ∧ 1 ≤ A1 := by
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
theorem E1g : p ^ a ∣ Nat.gcd (p ^ a) (B6 q) * Nat.gcd (p ^ a) (r + 1) * H := dvd_gcd_gcd c.E1

/-- `r ∤ A`: `A ∣ q⁵ T`. -/
theorem A_dvd (hrA : ¬ r ∣ A) : A ∣ q * q * q * q * q * T :=
  ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrA).symm.dvd_of_dvd_mul_left c.D1

/-- `r ∤ B`: `B ∣ p^a T`. -/
theorem B_dvd (hrB : ¬ r ∣ B6 q) : B6 q ∣ p ^ a * T :=
  ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrB).symm.dvd_of_dvd_mul_left c.D2

theorem okPQ' (hpT : p < T) (hb : p ^ a < 2 * p * T ^ 12) : okPQ p (p ^ a) A T = true := by
  have h := okPQ_of c.ha c.p3 c.hpo (by rw [← c.hT]; exact hpT) (by rw [← c.hT]; exact hb)
  rw [← c.hT, ← c.hA] at h
  exact h

end Ctx

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

/-! ### `q > T` is impossible -/

/-- A divisor `F > T` of `r p^a T` is divisible by `p` or by `r`. -/
theorem big_fac {F : ℕ} (hF : T < F) (hd : F ∣ r * (p ^ a * T)) : p ∣ F ∨ r ∣ F := by
  by_cases hp : p ∣ F
  · exact Or.inl hp
  by_cases hr : r ∣ F
  · exact Or.inr hr
  exfalso
  have h1 : Nat.Coprime F r := ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hr).symm
  have h2 : Nat.Coprime F (p ^ a) :=
    Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hp).symm
  have h3 : F ∣ T := h2.dvd_of_dvd_mul_left (h1.dvd_of_dvd_mul_left hd)
  have := Nat.le_of_dvd c.Tpos h3
  omega

/-- `q > T`: `q² - q + 1 > 3 T`. -/
theorem F3_big (hqT : T < q) : 3 * T < F3 q := by
  have h7 : q * 3 ≤ q * (q - 1) := Nat.mul_le_mul_left q (by have := c.T72; omega)
  rw [F3]
  omega

/-- `q > T` is impossible: `B = (q + 1)(q² + q + 1)(q² - q + 1)` divides `r p^a T`, and each factor
exceeds `T`, so `p` or `r` divides it. The prime dividing `q² + q + 1` divides neither other factor,
so the other prime divides `q + 1` and `q² - q + 1`, hence is `3`; then `q² - q + 1` divides `3 T`
(as `9 ∤ q² - q + 1`), which is too small. -/
theorem cfg_qb (hqT : T < q) : False := by
  have hq1 : 1 ≤ q := by have := c.q3; omega
  have hD := c.D2
  rw [B6_fac hq1] at hD
  have d1 : q + 1 ∣ r * (p ^ a * T) :=
    (dvd_mul_of_dvd_left (dvd_mul_right (q + 1) (q * q + q + 1)) (F3 q)).trans hD
  have d2 : q * q + q + 1 ∣ r * (p ^ a * T) :=
    (dvd_mul_of_dvd_left (dvd_mul_left (q * q + q + 1) (q + 1)) (F3 q)).trans hD
  have d3 : F3 q ∣ r * (p ^ a * T) := (dvd_mul_left (F3 q) ((q + 1) * (q * q + q + 1))).trans hD
  have hF3 := c.F3_big hqT
  rcases c.big_fac (F := q * q + q + 1) (by omega) d2 with h2 | h2
  · -- `p ∣ q² + q + 1`: `r = 3` and `q² - q + 1 ∣ 3 T`
    have h1 : r ∣ q + 1 := by
      rcases c.big_fac (by omega) d1 with h | h
      · exact (F12 c.hp h h2).elim
      · exact h
    have h3 : r ∣ F3 q := by
      rcases c.big_fac (by omega) d3 with h | h
      · exact (F23 c.hp h2 h).elim
      · exact h
    have hr3 : r = 3 := F13 c.hr h1 h3
    have hc : Nat.Coprime (F3 q) (p ^ a) :=
      Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 fun h => F23 c.hp h2 h).symm
    have d3' : F3 q ∣ p ^ a * (r * T) := by
      rw [show p ^ a * (r * T) = r * (p ^ a * T) by ring]; exact d3
    have h4 := Nat.le_of_dvd (Nat.mul_pos c.hr.pos c.Tpos) (hc.dvd_of_dvd_mul_left d3')
    rw [hr3] at h4
    omega
  · -- `r ∣ q² + q + 1`: `p = 3` and `q² - q + 1 ≤ gcd(q² - q + 1, 3^a) T ≤ 3 T`
    have h1 : p ∣ q + 1 := by
      rcases c.big_fac (by omega) d1 with h | h
      · exact h
      · exact (F12 c.hr h h2).elim
    have h3 : p ∣ F3 q := by
      rcases c.big_fac (by omega) d3 with h | h
      · exact h
      · exact (F23 c.hr h2 h).elim
    have hp3 : p = 3 := F13 c.hp h1 h3
    have hc : Nat.Coprime (F3 q) r :=
      ((Nat.Prime.coprime_iff_not_dvd c.hr).2 fun h => F23 c.hr h2 h).symm
    have h4 : F3 q ∣ p ^ a * T := hc.dvd_of_dvd_mul_left d3
    have h5 : F3 q ≤ Nat.gcd (F3 q) (p ^ a) * T := le_gcd_mul c.Tpos (pow_pos c.hp.pos a) h4
    have h6 : Nat.gcd (F3 q) (p ^ a) ≤ 3 := by
      obtain ⟨k, -, hgk⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_right (F3 q) (p ^ a))
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · rw [hgk, hp3]
        interval_cases k <;> norm_num
      · exfalso
        apply F3_not9 q
        have e1 : p ^ k ∣ F3 q := by rw [← hgk]; exact Nat.gcd_dvd_left _ _
        have e2 : p ^ 2 ∣ F3 q := (pow_dvd_pow p hk2).trans e1
        rw [hp3] at e2
        norm_num at e2
        exact e2
    have h7 : F3 q ≤ 3 * T := le_trans h5 (Nat.mul_le_mul_right T h6)
    omega

/-! ### `p > T > q` -/

/-- `p > T > r`: `p^a ∣ B`. -/
theorem pa_dvd_B (hpT : T < p) (hrT : r < T) : p ^ a ∣ B6 q := by
  have hCT : r + 1 ≤ T := by have := c.Tev; have := c.hro; omega
  have hc : Nat.Coprime (p ^ a) ((r + 1) * H) :=
    Nat.Coprime.pow_left a (Nat.Coprime.mul_right (bigle c.hp hpT (by omega) hCT)
      (c.bigH c.hp hpT))
  have h := c.E1
  rw [show B6 q * (r + 1) * H = B6 q * ((r + 1) * H) by ring] at h
  exact hc.dvd_of_dvd_mul_right h

/-- `q < T`: `B < T⁵`. -/
theorem B_lt_T5 (hqT : q < T) : B6 q < T * T * T * T * T := by
  have h2 := B6_lt (q := q) (by have := c.q3; omega)
  have hq1 : q + 1 ≤ T := by have := c.Tev; have := c.hqo; omega
  have h3 : (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) ≤ T * T * T * T * T :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq1 hq1) hq1) hq1) hq1
  omega

omit c in
theorem T5_lt (hpT : T < p) : T * T * T * T * T < p ^ 5 := by
  calc T * T * T * T * T < p * p * p * p * p :=
        Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hpT hpT) hpT) hpT)
          hpT
    _ = p ^ 5 := by ring

/-- `p > T`, `q, r < T`: `p^a ∣ B < T⁵ < p⁵`. -/
theorem cfg_bss (hpT : T < p) (hqT : q < T) (hrT : r < T) : False := by
  have h1 := Nat.le_of_dvd (B6_pos q) (c.pa_dvd_B hpT hrT)
  have h2 := c.B_lt_T5 hqT
  have h3 := T5_lt hpT
  have h4 : p ^ 5 ≤ p ^ a := Nat.pow_le_pow_right c.hp.pos c.ha
  omega

/-- `p > T > q`, `r > T`, `r ∣ A`: `gcd(p^a, B) = p^j` (`2 ≤ j ≤ 4`) equals `B / gcd(B, T)` and
`a ≤ 9`; the kernel search `ok5i` finishes. -/
theorem bsb_rA (hpT : T < p) (hqT : q < T) (hrT : T < r) (hrA : r ∣ A) : False := by
  have hrB : ¬ r ∣ B6 q := fun h => c.not_both hrT hrA h
  have hBd := c.B_dvd hrB
  obtain ⟨A1, hA1, -, h1⟩ := c.rA_split hrA
  obtain ⟨-, hD2⟩ := c.rA_D hA1 h1
  have hPGD : p ^ a ∣ Nat.gcd (p ^ a) (B6 q) * Nat.gcd (p ^ a) (r + 1) :=
    (Nat.Coprime.pow_left a (c.bigH c.hp hpT)).dvd_of_dvd_mul_right c.E1g
  have hG5 : Nat.gcd (p ^ a) (B6 q) < p ^ 5 := by
    have h1 : Nat.gcd (p ^ a) (B6 q) ≤ B6 q := Nat.le_of_dvd (B6_pos q) (Nat.gcd_dvd_right _ _)
    have h2 := c.B_lt_T5 hqT
    have h3 := T5_lt hpT
    omega
  obtain ⟨j, -, hGj⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_left (p ^ a) (B6 q))
  obtain ⟨i, -, hDi⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_left (p ^ a) (r + 1))
  have hj4 : j ≤ 4 := by
    by_contra h
    have : p ^ 5 ≤ p ^ j := Nat.pow_le_pow_right c.hp.pos (by omega)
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
  have ha9 : a ≤ 9 := by omega
  have hj2 : 2 ≤ j := by have := c.ha; omega
  have hBG : B6 q / Nat.gcd (B6 q) T = p ^ j := by
    have hcopT : Nat.Coprime (p ^ a) T := Nat.Coprime.pow_left a (c.bigT c.hp hpT)
    have e1 : Nat.gcd (B6 q) (p ^ a * T) = Nat.gcd (B6 q) (p ^ a) * Nat.gcd (B6 q) T :=
      Nat.Coprime.gcd_mul (B6 q) hcopT
    rw [Nat.gcd_eq_left hBd] at e1
    have hgT : 0 < Nat.gcd (B6 q) T := Nat.gcd_pos_of_pos_left _ (B6_pos q)
    rw [← hGj, Nat.gcd_comm (p ^ a) (B6 q)]
    calc B6 q / Nat.gcd (B6 q) T
        = Nat.gcd (B6 q) (p ^ a) * Nat.gcd (B6 q) T / Nat.gcd (B6 q) T := by rw [← e1]
      _ = Nat.gcd (B6 q) (p ^ a) := Nat.mul_div_cancel _ hgT
  have hr : A / Nat.gcd A (q * q * q * q * q * T) = r :=
    strip c.hr.pos hrA c.D1 (c.cop_qT c.hr c.hqr.symm hrT) c.Apos
  have hs := allOdd_spec (ok5i_true c.ha ha9) q c.q3 (by have := c.hT; omega)
    (by have := c.hqo; omega)
  rw [← c.hT, hBG] at hs
  have hP : ok5iP a q p = true → False := by
    intro h
    simp only [ok5iP] at h
    rw [← c.hT, ← c.hA, hr] at h
    exact c.chkF h
  rcases (show j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl
  · exact hP (ok5iM_spec hs (Or.inl (by ring)))
  · exact hP (ok5iM_spec hs (Or.inr (Or.inl (by ring))))
  · exact hP (ok5iM_spec hs (Or.inr (Or.inr (by ring))))

/-- `p > T > q`, `r > T`, `r ∣ B`: `A ∣ q⁵ T < T⁶` forces `a = 5` and `p ≤ 167`, and
`σ(p⁵) ∤ 72 q⁵` (kernel search `ok5ii`). -/
theorem bsb_rB (hpT : T < p) (hqT : q < T) (hrA : ¬ r ∣ A) : False := by
  have hAd := c.A_dvd hrA
  have hA_le : A ≤ q * q * q * q * q * T :=
    Nat.le_of_dvd (by have := c.q3; have := c.Tpos; positivity) hAd
  have hq5 : q * q * q * q * q < T * T * T * T * T :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hqT hqT) hqT) hqT) hqT
  have h6 : q * q * q * q * q * T < T * T * T * T * T * T := Nat.mul_lt_mul_of_pos_right hq5 c.Tpos
  have hAlt := c.Alt
  have ha5 : a = 5 := by
    by_contra h
    have h1 : p ^ 6 ≤ p ^ a := Nat.pow_le_pow_right c.hp.pos (by have := c.ha; omega)
    have h2 : T * T * T * T * T * T < p ^ 6 := by
      calc T * T * T * T * T * T < p * p * p * p * p * p :=
            Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul''
              (Nat.mul_lt_mul'' hpT hpT) hpT) hpT) hpT) hpT
        _ = p ^ 6 := by ring
    omega
  have hT72 : T = 72 := by rw [c.hT, ha5]
  have hp167 : p ≤ 167 := by
    by_contra h
    have hp169 : 169 ≤ p := by have := c.hpo; omega
    have h1 : 137858491849 ≤ p ^ 5 := by
      have := Nat.pow_le_pow_left hp169 5
      norm_num at this
      exact this
    rw [ha5] at hAlt
    have hq71 : q ≤ 71 := by omega
    have h3 : q * q * q * q * q ≤ 71 * 71 * 71 * 71 * 71 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq71 hq71) hq71) hq71) hq71
    rw [hT72] at hA_le
    omega
  have h0 : allOdd (fun p => allOdd (fun q => q * q * q * q * q * 72 % gs p 5 != 0) 3 35) 73 48 =
    true := ok5ii_true
  have hs := allOdd_spec h0 p (by omega) (by omega) (by have := c.hpo; omega)
  have hs2 := allOdd_spec hs q c.q3 (by omega) (by have := c.hqo; omega)
  simp only [bne_iff_ne, ne_eq] at hs2
  apply hs2
  rw [show gs p 5 = A by rw [c.hA, ha5], show (72 : ℕ) = T by rw [hT72]]
  exact Nat.mod_eq_zero_of_dvd hAd

/-- `p > T > q`, `r > T`. -/
theorem cfg_bsb (hpT : T < p) (hqT : q < T) (hrT : T < r) : False := by
  rcases c.rAB hrT with hrA | hrB
  · exact c.bsb_rA hpT hqT hrT hrA
  · exact c.bsb_rB hpT hqT (fun h => c.not_both hrT h hrB)

end Ctx

theorem T7_le {p T : ℕ} (hp : 1 ≤ p) (hT : 1 ≤ T) :
    T * T * T * T * T * T * T ≤ 2 * p * T ^ 12 := by
  calc T * T * T * T * T * T * T = 1 * 1 * T ^ 7 := by ring
    _ ≤ 2 * p * T ^ 12 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hp) (Nat.pow_le_pow_right hT (by norm_num))

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

/-! ### `p, q < T` -/

/-- `p, q < T`: `p^a < 2 p T¹²`. -/
theorem pq_bound (hqT : q < T) : p ^ a < 2 * p * T ^ 12 := by
  have hT0 := c.Tpos
  have h7 := T7_le (p := p) (T := T) c.hp.one_lt.le (by omega)
  have hq5 : q * q * q * q * q ≤ T * T * T * T * T :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hqT.le hqT.le) hqT.le) hqT.le)
      hqT.le
  have hq5T : q * q * q * q * q * T ≤ T * T * T * T * T * T := Nat.mul_le_mul_right T hq5
  have hA_lt : A ≤ q * q * q * q * q * T → p ^ a < 2 * p * T ^ 12 := by
    intro h
    have h1 := c.Alt
    have h2 : T * T * T * T * T * T ≤ T * T * T * T * T * T * T := Nat.le_mul_of_pos_right _ hT0
    omega
  rcases c.ne_T c.hro with hrT | hrT
  · -- `r < T`: `A ∣ r q⁵ T`
    have h1 : A ≤ r * (q * q * q * q * q * T) :=
      Nat.le_of_dvd (by have := c.hr.pos; have := c.q3; positivity) c.D1
    have h2 : r * (q * q * q * q * q * T) ≤ T * (T * T * T * T * T * T) :=
      Nat.mul_le_mul hrT.le hq5T
    have h3 : T * (T * T * T * T * T * T) = T * T * T * T * T * T * T := by ring
    have h4 := c.Alt
    omega
  · rcases c.rAB hrT with hrA | hrB
    · -- `r ∣ A`: `p^a ∣ G D H` with `G ≤ B ≤ 2 q⁵` and `D ≤ (p - 1) A₁ ≤ p q⁵ T`
      obtain ⟨A1, hA1, hA1d, h1⟩ := c.rA_split hrA
      obtain ⟨hD1, -⟩ := c.rA_D hA1 h1
      have hA1le : A1 ≤ T * T * T * T * T * T :=
        le_trans (Nat.le_of_dvd (by have := c.q3; positivity) hA1d) hq5T
      have hpA1 : 2 ≤ (p - 1) * A1 :=
        le_trans (by have := c.p3; omega : 2 ≤ (p - 1) * 1) (Nat.mul_le_mul_left _ h1)
      have hD : Nat.gcd (p ^ a) (r + 1) ≤ p * (T * T * T * T * T * T) := by
        have e1 := Nat.le_of_dvd (by omega) hD1
        have e2 : (p - 1) * A1 ≤ p * (T * T * T * T * T * T) :=
          Nat.mul_le_mul (Nat.sub_le p 1) hA1le
        omega
      have hG : Nat.gcd (p ^ a) (B6 q) ≤ 2 * (T * T * T * T * T) := by
        have e1 : Nat.gcd (p ^ a) (B6 q) ≤ B6 q := Nat.le_of_dvd (B6_pos q) (Nat.gcd_dvd_right _ _)
        have e2 := B6_le (q := q) (by have := c.q3; omega)
        omega
      have hpa := c.pa_lt c.E1g hG hD (Nat.gcd_pos_of_pos_left _ (pow_pos c.hp.pos a))
        (Nat.gcd_pos_of_pos_left _ (pow_pos c.hp.pos a))
      calc p ^ a < 2 * (T * T * T * T * T) * (p * (T * T * T * T * T * T)) * T := hpa
        _ = 2 * p * T ^ 12 := by ring
    · -- `r ∣ B`: `A ∣ q⁵ T`
      exact hA_lt (Nat.le_of_dvd (by have := c.q3; positivity)
        (c.A_dvd (fun h => c.not_both hrT h hrB)))

/-- `p, q < T`: the search `okPQ`. `A / gcd(A, q⁵ T)` divides `r`; if it is `r` the search
tried `(q, r)`; if it is `1`, then `r < T` (tried) or `r ∣ B` and `r = B / gcd(B, p^a T)` (tried). -/
theorem cfg_pq (hpT : p < T) (hqT : q < T) : False := by
  have hP := c.okPQ' hpT (c.pq_bound hqT)
  have hs := allOdd_spec hP q c.q3 (by have := c.Tev; omega) (by have := c.hqo; omega)
  have hA2 : A / Nat.gcd A (q * q * q * q * q * T) ∣ r := div_gcd_dvd c.Apos c.D1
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
      · have e := strip c.hr.pos hrB c.D2 (c.cop_paT c.hr c.hpr.symm hrT) (B6_pos q)
        rw [e] at hs
        exact c.chkF hs.2
  · rename_i h1
    simp only [beq_iff_eq] at h1
    rcases (Nat.dvd_prime c.hr).1 hA2 with h | h
    · exact absurd h h1
    · rw [h] at hs
      exact c.chkF hs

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
    (hpr : p ≠ r) (hqr : q ≠ r) (hn : OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 5 * r)) :
    gs p a * B6 q * (r + 1) ∣ p ^ a * (q * q * q * q * q) * r * (12 * (a + 1)) := by
  have hdvd : σ 1 (p ^ a * q ^ 5 * r) ∣ p ^ a * q ^ 5 * r * σ 0 (p ^ a * q ^ 5 * r) := by
    have h' := hn.2
    rwa [← sigma_one_apply, ← sigma_zero_apply] at h'
  have c1 : Nat.Coprime (p ^ a) (q ^ 5) := Nat.Coprime.pow a 5 ((Nat.coprime_primes hp hq).2 hpq)
  have c2 : Nat.Coprime (p ^ a * q ^ 5) r :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a ((Nat.coprime_primes hp hr).2 hpr))
      (Nat.Coprime.pow_left 5 ((Nat.coprime_primes hq hr).2 hqr))
  have s1 : ∀ x : ℕ, x.Prime → σ 1 x = x + 1 := fun x hx => by
    have := sigma_one_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    rw [this, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]
  have s0 : ∀ x : ℕ, x.Prime → σ 0 x = 2 := fun x hx => by
    have := sigma_zero_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    exact this
  have sq1 : σ 1 (q ^ 5) = B6 q := by
    rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, B6]
    ring
  rw [isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    sigma_one_apply_prime_pow hp, ← gs_eq_sum, sigma_zero_apply_prime_pow hp, sq1,
    sigma_zero_apply_prime_pow hq, s1 r hr, s0 r hr] at hdvd
  rw [show p ^ a * (q * q * q * q * q) * r * (12 * (a + 1)) =
    p ^ a * q ^ 5 * r * ((a + 1) * (5 + 1) * 2) by ring]
  exact hdvd

/-- The step: no odd `p^a q⁵ r` (distinct primes, `a ≥ 5`) is harmonic. -/
theorem step_H1 : ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 5 ≤ a →
    Odd (p ^ a * q ^ 5 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 5 * r) := by
  intro p q r a hp hq hr hpq hpr hqr ha hodd hn
  obtain ⟨H, hH⟩ := harmonic_dvd hp hq hr hpq hpr hqr hn
  have hpodd : p % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat ((dvd_pow_self p (by omega)).mul_right (q ^ 5) |>.mul_right r))
  have hqodd : q % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat (((dvd_pow_self q (by norm_num)).mul_left (p ^ a)).mul_right r))
  have hrodd : r % 2 = 1 := Nat.odd_iff.1 (hodd.of_dvd_nat (Dvd.intro_left _ rfl))
  exact (Ctx.mk hp hq hr hpq hpr hqr hpodd hqodd hrodd ha rfl rfl hH).elim

end OreQ5

theorem OMA.solution : OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := OreQ5.step_H1
