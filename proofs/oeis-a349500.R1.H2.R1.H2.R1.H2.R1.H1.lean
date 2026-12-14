import OMAReductions.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @chinwas

/-!
# No odd harmonic number has the form `p^a q³ r`

Step `H1` of the reduction `oeis-a349500.R1.H2.R1.H2.R1.H2.R1`: if `p, q, r` are distinct odd
primes and `a ≥ 3`, then `n = p^a q³ r` is not harmonic, that is, `σ(n) ∤ n τ(n)`.

## Method

Write `A = σ(p^a) = 1 + p + ⋯ + p^a`, `B = σ(q³) = (q + 1)(q² + 1)`, `C = r + 1` and
`T = τ(n) = 8(a + 1)`, and suppose `A B C H = p^a q³ r T` (`Ctx`). Then `0 < H < T`, and a prime
above `T` is prime to `H` and to `T`. No prime equals `T`, so each of `p, q, r` is below or above
`T`; `Ctx.elim` treats the cases.

* `q > T` (any `p`, `qb_cases`): `q + 1` and `q² + 1` exceed `T` and divide `p^a r T`, and an odd
  prime divides at most one of them, so `p ∣ q + 1`, `r ∣ q² + 1` (case `α`) or `r ∣ q + 1`,
  `p ∣ q² + 1` (case `β`). Then `q ∤ r + 1` (`qb_nC`), so `A = q³ u` with `u ∣ r T` (`qb_u`).
* `p > T`: `q, r < T` gives `p^a ∣ q² + 1 < p²` (`cfg_bss`). If `q < T < r` then either
  `r ∣ q² + 1` and `p^a ∣ r + 1 ≤ q² + 2` (`cfg_bsb`), or `r ∣ A` and `p^(a-1) ∣ r + 1`, which
  `(p - 1) A + 1 = p^(a+1)` rules out (`no_rA`). If `q > T` then `q³ ≤ A < 3 p^a / 2` while
  `p^a` divides `(q + 1)(r + 1)` or `(q² + 1)(r + 1)` with `2 r ≤ q² + 1` or `2 r ≤ q + 1`
  (`cfg_bb`).
* `p < T`. Each case gives `p^a < p² T⁸` (`pq_bound`, `qb_bound`), hence `a ≤ 45` (`a_le`), and
  the kernel runs over the pairs `(p, a)` (`srchA`), computing the candidates with gcds:
  * `q < T` (`cfg_pq`): `A / gcd(A, q³ T)` is `r` or `1`; in the second case `r < T` or
    `r = B / gcd(B, p^a T)`;
  * `q > T` (`cfg_qb`): `q³ = A / gcd(A, T!)`, and `r` is `(q² + 1) / gcd(q² + 1, T)` (case `α`),
    `(q + 1) / gcd(q + 1, T)` or below `T` (case `β`).

  The bounds use `(p - 1) A + 1 = p^(a+1)` with the congruences `cong1`, `cube_cong`, `sq_cong` and
  `t2_cong`.

Cube roots in the kernel use Newton's method (`icb`), and every result is checked (`cbOK`).
-/
namespace OreP3Q3R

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

/-- A common divisor of `q + 1` and `q² + 1` divides `2`. -/
theorem two_dvd_of {t q : ℕ} (hq : 1 ≤ q) (h1 : t ∣ q + 1) (h2 : t ∣ q * q + 1) : t ∣ 2 := by
  have e : q * q + 1 = (q - 1) * (q + 1) + 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  rw [e] at h2
  exact (Nat.dvd_add_right (Dvd.dvd.mul_left h1 _)).1 h2

/-- An odd divisor `r` of an even `x > 0` has `2 r ≤ x`. -/
theorem half_le {r x : ℕ} (hro : r % 2 = 1) (hx : x % 2 = 0) (hx0 : 0 < x) (h : r ∣ x) :
    2 * r ≤ x := by
  obtain ⟨t, rfl⟩ := h
  have ht : 2 ≤ t := by
    by_contra hc
    interval_cases t
    · simp at hx0
    · rw [mul_one] at hx
      omega
  calc 2 * r ≤ t * r := Nat.mul_le_mul_right r ht
    _ = r * t := Nat.mul_comm t r

/-- Two divisors of `p ^ a` (`p` prime): one of them divides the other. -/
theorem pp_cases {p a x y : ℕ} (hp : p.Prime) (hx : x ∣ p ^ a) (hy : y ∣ p ^ a) :
    x ∣ y ∨ y ∣ x := by
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hx
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hy
  rcases le_total i j with h | h
  · exact Or.inl (pow_dvd_pow p h)
  · exact Or.inr (pow_dvd_pow p h)

/-- `g ∣ q + 1` and `g ∣ m q³ + 1` give `g ∣ m - 1`. -/
theorem cube_cong {g q m : ℕ} (hm : 1 ≤ m) (h1 : g ∣ q + 1) (h2 : g ∣ m * (q * q * q) + 1) :
    g ∣ m - 1 := by
  have i1 : (g : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast h1
  have i2 : (g : ℤ) ∣ (m : ℤ) * (q * q * q) + 1 := by exact_mod_cast h2
  have i3 : (g : ℤ) ∣ (m : ℤ) - 1 := by
    have e : (m : ℤ) - 1 =
        (m : ℤ) * (q * q - q + 1) * (q + 1) - ((m : ℤ) * (q * q * q) + 1) := by ring
    rw [e]
    exact dvd_sub (Dvd.dvd.mul_left i1 _) i2
  have e2 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  rw [← e2] at i3
  exact_mod_cast i3

/-- `g ∣ q² + 1` and `g ∣ m q³ + 1` give `g ∣ q + m`. -/
theorem sq_cong {g q m : ℕ} (h1 : g ∣ q * q + 1) (h2 : g ∣ m * (q * q * q) + 1) : g ∣ q + m := by
  have i1 : (g : ℤ) ∣ (q : ℤ) * q + 1 := by exact_mod_cast h1
  have i2 : (g : ℤ) ∣ (m : ℤ) * (q * q * q) + 1 := by exact_mod_cast h2
  have i3 : (g : ℤ) ∣ (q : ℤ) + m := by
    have e : (q : ℤ) + m =
        q * ((m : ℤ) * (q * q * q) + 1) - (m : ℤ) * (q * q - 1) * (q * q + 1) := by ring
    rw [e]
    exact dvd_sub (Dvd.dvd.mul_left i2 _) (Dvd.dvd.mul_left i1 _)
  exact_mod_cast i3

/-- A common divisor of `q + 1` and `r + 1`, where `r t = q² + 1`, divides `t + 2`. -/
theorem t2_cong {d q r t : ℕ} (hq : 1 ≤ q) (h1 : d ∣ q + 1) (h2 : d ∣ r + 1)
    (ht : r * t = q * q + 1) : d ∣ t + 2 := by
  have e : (r + 1) * t = t + 2 + (q + 1) * (q - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel, add_mul, one_mul, ht]
    ring
  have h3 : d ∣ t + 2 + (q + 1) * (q - 1) := e ▸ Dvd.dvd.mul_right h2 t
  exact (Nat.dvd_add_left (Dvd.dvd.mul_right h1 _)).1 h3

/-- `r ∣ q² + 1` and `q ∣ r + 1` are incompatible (`q ≥ 5` odd, `r` odd). -/
theorem nC_alpha {q r : ℕ} (hq : 5 ≤ q) (hqo : q % 2 = 1) (hro : r % 2 = 1) (h1 : r ∣ q * q + 1)
    (h2 : q ∣ r + 1) : False := by
  obtain ⟨k, hk⟩ := h2
  obtain ⟨m, hm⟩ := h1
  have e1 : q * (k * m) = q * q + (m + 1) := by
    have : q * (k * m) = (r + 1) * m := by rw [hk]; ring
    rw [this, add_mul, ← hm]
    ring
  have hj : q ∣ m + 1 := by
    have : q ∣ q * q + (m + 1) := ⟨k * m, e1.symm⟩
    exact (Nat.dvd_add_right (dvd_mul_right q q)).1 this
  obtain ⟨j, hj⟩ := hj
  have e2 : k * m = q + j := by
    have : q * (k * m) = q * (q + j) := by rw [e1, hj]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hk2 : 2 ≤ k := by
    by_contra hc
    interval_cases k <;> omega
  have hj1 : 1 ≤ j := by
    by_contra hc
    interval_cases j
    omega
  nlinarith [Nat.mul_le_mul_right m hk2]

/-- With `(p - 1) A + 1 = p^(a+1)` (`p ≥ 5`, `a ≥ 3`), no `r ∣ A` has `p^(a-1) ∣ r + 1`. -/
theorem no_rA {p a r A : ℕ} (hp : 5 ≤ p) (ha : 3 ≤ a) (hgeom : (p - 1) * A + 1 = p ^ (a + 1))
    (hrA : r ∣ A) (hA0 : 0 < A) (hC : p ^ (a - 1) ∣ r + 1) : False := by
  obtain ⟨A1, rfl⟩ := hrA
  have hA1 : 1 ≤ A1 := Nat.pos_of_ne_zero (by rintro rfl; simp at hA0)
  obtain ⟨P, hP⟩ : ∃ P, P = p ^ (a - 1) := ⟨_, rfl⟩
  have hpa : p ^ (a + 1) = P * (p * p) := by
    rw [hP, ← pow_two, ← pow_add]
    congr 1
    omega
  have hPp : p * p ≤ P := by
    rw [hP, ← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  rw [← hP] at hC
  obtain ⟨s, hs⟩ : ∃ s, s = (p - 1) * A1 := ⟨_, rfl⟩
  have hs4 : 4 ≤ s := by
    rw [hs]
    exact le_trans (by omega : 4 ≤ (p - 1) * 1) (Nat.mul_le_mul_left _ hA1)
  have hrs : r * s + 1 = P * (p * p) := by rw [← hpa, ← hgeom, hs]; ring
  have hc : P ∣ s - 1 := by
    have h := cong1 (g := P) (q := r) (c := 1) (m := p - 1) (A1 := A1) hC
      (by rw [show (p - 1) * (r * A1) + 1 = P * (p * p) by rw [← hrs, hs]; ring]
          exact dvd_mul_right P _)
      (by rw [mul_one, ← hs]; omega)
    rwa [mul_one, ← hs] at h
  obtain ⟨k, hk⟩ := hC
  obtain ⟨m, hm⟩ := hc
  have hs' : s = P * m + 1 := by omega
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hPp
  have e1 : P * (k * s) = P * (p * p + m) := by
    have h1 : (r + 1) * s = r * s + s := by ring
    rw [hk] at h1
    nlinarith
  have e2 : k * s = p * p + m := Nat.eq_of_mul_eq_mul_left hP0 e1
  have hm1 : 1 ≤ m := by
    by_contra hc
    interval_cases m
    omega
  have hk1 : 1 ≤ k := by
    by_contra hc
    interval_cases k
    simp at hk
  have hm2 : m = 1 := by
    by_contra hc
    have h2 : 2 ≤ m := by omega
    rw [hs'] at e2
    nlinarith [Nat.mul_le_mul_right (P * m + 1) hk1, Nat.mul_le_mul_right m hPp]
  subst hm2
  have hP2 : P = p * p := by
    rw [hs'] at e2
    nlinarith [Nat.mul_le_mul_right (P * 1 + 1) hk1]
  have hd : p - 1 ∣ p * p + 1 := by
    rw [show p * p + 1 = s by rw [hs', hP2]; ring, hs]
    exact dvd_mul_right _ _
  have e : p * p + 1 = (p - 1) * (p + 1) + 2 := by
    obtain ⟨j, rfl⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  rw [e] at hd
  have h2 : p - 1 ∣ 2 := (Nat.dvd_add_right (dvd_mul_right _ _)).1 hd
  have := Nat.le_of_dvd (by norm_num) h2
  omega

/-! ## The finite search

The search runs in the kernel. Cube roots are computed by Newton's method (`icb`) and every
use is guarded by `cbOK`, which checks the answer, so `icb` needs no correctness proof. -/

/-- `f x && f (x + 2) && ⋯` (`n` terms). -/
def allOdd (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | x, n + 1 => f x && allOdd f (x + 2) n

/-- Newton's iteration for the integer cube root, with fuel. -/
def nwt3 (n : ℕ) : ℕ → ℕ → ℕ
  | 0, g => g
  | f + 1, g =>
    if (2 * g + n / (g * g)) / 3 < g then nwt3 n f ((2 * g + n / (g * g)) / 3) else g

/-- An integer cube root, used only through `cbOK`. -/
def icb (n : ℕ) : ℕ := if n ≤ 1 then n else nwt3 n 200 (1 <<< (Nat.log2 n / 3 + 1))

/-- `y` is the integer cube root of `n`. -/
def cbOK (n y : ℕ) : Bool := y * y * y ≤ n && n < (y + 1) * (y + 1) * (y + 1)

/-- `(q, r)` is not admissible, or `A (q + 1)(q² + 1)(r + 1) ∤ P^a q³ r T` (`Pa` stands for
`p^a`). -/
def chk (p Pa A T q r : ℕ) : Bool :=
  q % 2 == 0 || r % 2 == 0 || q < 3 || r < 3 || q == r || q == p || r == p ||
    Pa * (q * q * q) * r * T % (A * ((q + 1) * (q * q + 1)) * (r + 1)) != 0

/-- `p, q < T`: `A / gcd(A, q³ T)` is `r`, or it is `1` and then `r < T` or
`r = B / gcd(B, p^a T)` with `B = (q + 1)(q² + 1)`. -/
def okPQ (p Pa A T : ℕ) : Bool :=
  allOdd (fun q => if A / Nat.gcd A (q * q * q * T) == 1 then
      allOdd (fun r => chk p Pa A T q r) 3 (T / 2 - 1) &&
        chk p Pa A T q ((q + 1) * (q * q + 1) / Nat.gcd ((q + 1) * (q * q + 1)) (Pa * T))
    else chk p Pa A T q (A / Nat.gcd A (q * q * q * T))) 3 (T / 2 - 1)

/-- The candidates for `r` once `q = y` is known (`q > T`): `(q² + 1) / gcd(q² + 1, T)`,
`(q + 1) / gcd(q + 1, T)` and `r < T`. -/
def okQb2 (p Pa A T M y : ℕ) : Bool :=
  cbOK M y && (y * y * y != M ||
    (chk p Pa A T y ((y * y + 1) / Nat.gcd (y * y + 1) T) &&
      chk p Pa A T y ((y + 1) / Nat.gcd (y + 1) T) &&
      allOdd (fun r => chk p Pa A T y r) 3 (T / 2 - 1)))

/-- `q > T`: `q³ = A / gcd(A, T!)`. -/
def okQb (p Pa A T F : ℕ) : Bool := okQb2 p Pa A T (A / Nat.gcd A F) (icb (A / Nat.gcd A F))

def okAP (p Pa A T F : ℕ) : Bool := okPQ p Pa A T && okQb p Pa A T F

/-- The odd `p` in `[lo, lo + 2 n)` with `p^a < p² T⁸`, for one `a` (`T = 8(a + 1)`). -/
def okA (a lo n : ℕ) : Bool :=
  allOdd (fun p => p * p * (8 * (a + 1)) ^ 8 ≤ p ^ a ||
    okAP p (p ^ a) (gs p a) (8 * (a + 1)) (Nat.factorial (8 * (a + 1)))) lo n

def okAll (a0 : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => okA a0 3 (4 * (a0 + 1) - 1) && okAll (a0 + 1) k

/-! ### What the search covers -/

theorem allOdd_spec {f : ℕ → Bool} : ∀ {x n : ℕ}, allOdd f x n = true →
    ∀ y, x ≤ y → y < x + 2 * n → y % 2 = x % 2 → f y = true
  | x, 0, _, y, h1, h2, _ => by omega
  | x, n + 1, h, y, h1, h2, h3 => by
    simp only [allOdd, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact allOdd_spec h.2 y (by omega) (by omega) (by omega)

theorem cube_mono {x y : ℕ} (h : x ≤ y) : x * x * x ≤ y * y * y :=
  Nat.mul_le_mul (Nat.mul_le_mul h h) h

theorem cbOK_eq {n y k : ℕ} (h : cbOK n y = true) (h1 : k * k * k ≤ n)
    (h2 : n < (k + 1) * (k + 1) * (k + 1)) : y = k := by
  simp only [cbOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have a1 : y < k + 1 := by
    by_contra hc
    have := cube_mono (not_lt.1 hc)
    omega
  have a2 : k < y + 1 := by
    by_contra hc
    have := cube_mono (not_lt.1 hc)
    omega
  omega

theorem cbOK_cube {y k : ℕ} (h : cbOK (k * k * k) y = true) : y = k :=
  cbOK_eq h le_rfl (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.lt_succ_self k) (Nat.lt_succ_self k))
    (Nat.lt_succ_self k))

theorem chk_sound {p Pa A T q r : ℕ} (hq : q % 2 = 1) (hr : r % 2 = 1) (hq3 : 3 ≤ q)
    (hr3 : 3 ≤ r) (hqr : q ≠ r) (hpq : p ≠ q) (hpr : p ≠ r)
    (hd : A * ((q + 1) * (q * q + 1)) * (r + 1) ∣ Pa * (q * q * q) * r * T)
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

theorem okAll_spec : ∀ {a0 k : ℕ}, okAll a0 k = true → ∀ a, a0 ≤ a → a < a0 + k →
    okA a 3 (4 * (a + 1) - 1) = true
  | a0, 0, _, a, h1, h2 => by omega
  | a0, k + 1, h, a, h1, h2 => by
    simp only [okAll, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact okAll_spec h.2 a (by omega) (by omega)

/-! ### The exponent is at most `45` -/

theorem pow_big : ∀ M, 44 ≤ M → (8 * (M + 3)) ^ 8 ≤ 3 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : (8 * (M + 1 + 3)) ^ 8 ≤ 3 * (8 * (M + 3)) ^ 8 := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 44 := ⟨M - 44, by omega⟩
      ring_nf
      omega
    have e : 3 ^ (M + 1) = 3 * 3 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

theorem a_le {p a : ℕ} (hp3 : 3 ≤ p) (h : p ^ a < p * p * (8 * (a + 1)) ^ 8) : a ≤ 45 := by
  by_contra hc
  obtain ⟨M, rfl⟩ : ∃ M, a = M + 2 := ⟨a - 2, by omega⟩
  rw [pow_add, pow_two, mul_comm (p ^ M), show M + 2 + 1 = M + 3 by ring] at h
  have h1 : p ^ M < (8 * (M + 3)) ^ 8 := Nat.lt_of_mul_lt_mul_left h
  have h2 : 3 ^ M ≤ p ^ M := Nat.pow_le_pow_left hp3 M
  have h3 := pow_big M (by omega)
  omega

/-- The search for `p < T`, `3 ≤ a ≤ 45`. -/
theorem srchA {a : ℕ} (h3 : 3 ≤ a) (h45 : a ≤ 45) : okA a 3 (4 * (a + 1) - 1) = true := by
  have c1 : okAll 3 43 = true := by decide +kernel
  exact okAll_spec c1 a h3 (by omega)

theorem okAP_of {p a : ℕ} (ha : 3 ≤ a) (hp3 : 3 ≤ p) (hpo : p % 2 = 1) (hpT : p < 8 * (a + 1))
    (hb : p ^ a < p * p * (8 * (a + 1)) ^ 8) :
    okAP p (p ^ a) (gs p a) (8 * (a + 1)) (Nat.factorial (8 * (a + 1))) = true := by
  have ha45 := a_le hp3 hb
  have hA := srchA ha ha45
  have h := allOdd_spec hA p hp3 (by omega) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · exact h

/-! ## The setting: `A B C H = p^a q³ r T` -/

/-- `p^a q³ r` (odd, distinct primes, `a ≥ 3`) with `A (q + 1)(q² + 1)(r + 1) H = p^a q³ r T`. -/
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
  ha : 3 ≤ a
  hT : T = 8 * (a + 1)
  hA : A = gs p a
  hN : p ^ a * (q * q * q) * r * T = A * ((q + 1) * (q * q + 1)) * (r + 1) * H

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

theorem p3 : 3 ≤ p := by have := c.hp.two_le; have := c.hpo; omega
theorem q3 : 3 ≤ q := by have := c.hq.two_le; have := c.hqo; omega
theorem r3 : 3 ≤ r := by have := c.hr.two_le; have := c.hro; omega
theorem T32 : 32 ≤ T := by have := c.ha; rw [c.hT]; omega
theorem Tev : T % 2 = 0 := by rw [c.hT]; omega
theorem Tpos : 0 < T := by have := c.T32; omega

theorem geom : (p - 1) * A + 1 = p ^ (a + 1) := by
  rw [c.hA]; exact gs_geom p (by have := c.p3; omega) a
theorem Alt : p ^ a < A := by rw [c.hA]; exact pow_lt_gs p a (by have := c.ha; omega)
theorem Aup : 2 * A < 3 * p ^ a := by rw [c.hA]; exact gs_lt_three_halves p a c.p3
theorem Apos : 0 < A := lt_of_le_of_lt (Nat.zero_le _) c.Alt
theorem pA : Nat.Coprime p A := by rw [c.hA]; exact (gs_coprime p a).symm
theorem paA : Nat.Coprime (p ^ a) A := Nat.Coprime.pow_left a c.pA

omit c in
theorem Bq' (q : ℕ) : Nat.Coprime ((q + 1) * (q * q + 1)) q := by
  rw [show (q + 1) * (q * q + 1) = (q * q + q + 1) * q + 1 by ring]
  exact (Nat.coprime_mul_right_add_left 1 q (q * q + q + 1)).2 (Nat.coprime_one_left q)
omit c in
theorem qqqB : Nat.Coprime (q * q * q) ((q + 1) * (q * q + 1)) :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left (Bq' q).symm (Bq' q).symm) (Bq' q).symm
omit c in
theorem rC : Nat.Coprime r (r + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right r)

theorem E1 : p ^ a ∣ (q + 1) * (q * q + 1) * (r + 1) * H := by
  refine c.paA.dvd_of_dvd_mul_left
    (⟨q * q * q * r * T, ?_⟩ : p ^ a ∣ A * ((q + 1) * (q * q + 1) * (r + 1) * H))
  rw [show A * ((q + 1) * (q * q + 1) * (r + 1) * H) =
    A * ((q + 1) * (q * q + 1)) * (r + 1) * H by ring, ← c.hN]
  ring

theorem E2 : q * q * q ∣ A * (r + 1) * H := by
  refine qqqB.dvd_of_dvd_mul_left
    (⟨p ^ a * r * T, ?_⟩ : q * q * q ∣ (q + 1) * (q * q + 1) * (A * (r + 1) * H))
  rw [show (q + 1) * (q * q + 1) * (A * (r + 1) * H) =
    A * ((q + 1) * (q * q + 1)) * (r + 1) * H by ring, ← c.hN]
  ring

theorem E3 : r ∣ A * ((q + 1) * (q * q + 1)) * H := by
  refine rC.dvd_of_dvd_mul_left
    (⟨p ^ a * (q * q * q) * T, ?_⟩ : r ∣ (r + 1) * (A * ((q + 1) * (q * q + 1)) * H))
  rw [show (r + 1) * (A * ((q + 1) * (q * q + 1)) * H) =
    A * ((q + 1) * (q * q + 1)) * (r + 1) * H by ring, ← c.hN]
  ring

theorem D1 : A ∣ q * q * q * r * T := by
  refine c.paA.symm.dvd_of_dvd_mul_left
    (⟨(q + 1) * (q * q + 1) * (r + 1) * H, ?_⟩ : A ∣ p ^ a * (q * q * q * r * T))
  rw [show p ^ a * (q * q * q * r * T) = p ^ a * (q * q * q) * r * T by ring, c.hN]
  ring

theorem D2 : (q + 1) * (q * q + 1) ∣ p ^ a * r * T := by
  refine qqqB.symm.dvd_of_dvd_mul_left
    (⟨A * (r + 1) * H, ?_⟩ : (q + 1) * (q * q + 1) ∣ q * q * q * (p ^ a * r * T))
  rw [show q * q * q * (p ^ a * r * T) = p ^ a * (q * q * q) * r * T by ring, c.hN]
  ring

theorem D3 : r + 1 ∣ p ^ a * (q * q * q) * T := by
  refine rC.symm.dvd_of_dvd_mul_left
    (⟨A * ((q + 1) * (q * q + 1)) * H, ?_⟩ : r + 1 ∣ r * (p ^ a * (q * q * q) * T))
  rw [show r * (p ^ a * (q * q * q) * T) = p ^ a * (q * q * q) * r * T by ring, c.hN]
  ring

theorem F1dvd : q + 1 ∣ p ^ a * r * T := (dvd_mul_right (q + 1) (q * q + 1)).trans c.D2
theorem F2dvd : q * q + 1 ∣ p ^ a * r * T := (dvd_mul_left (q * q + 1) (q + 1)).trans c.D2

theorem Hpos : 0 < H := by
  rcases Nat.eq_zero_or_pos H with h | h
  · exfalso
    have e := c.hN
    rw [h, mul_zero] at e
    have : 0 < p ^ a * (q * q * q) * r * T := by
      have := c.hp.pos; have := c.hq.pos; have := c.hr.pos; have := c.Tpos; positivity
    omega
  · exact h

theorem HT : H < T := by
  by_contra hc
  have hc := not_lt.1 hc
  have hB : q * q * q < (q + 1) * (q * q + 1) := by
    have : (q + 1) * (q * q + 1) = q * q * q + (q * q + q + 1) := by ring
    omega
  have h1 : p ^ a * (q * q * q) * r < A * ((q + 1) * (q * q + 1)) * (r + 1) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' c.Alt hB) (by omega)
  have h2 := Nat.mul_lt_mul_of_pos_right h1 c.Tpos
  have h3 : A * ((q + 1) * (q * q + 1)) * (r + 1) * T ≤
      A * ((q + 1) * (q * q + 1)) * (r + 1) * H := Nat.mul_le_mul_left _ hc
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

/-- A prime `t > T`, `t ≠ q`, is prime to `q³ T`. -/
theorem cop_qqqT {t : ℕ} (ht : t.Prime) (htq : t ≠ q) (htT : T < t) :
    Nat.Coprime t (q * q * q * T) := by
  have h := (Nat.coprime_primes ht c.hq).2 htq
  exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right h h) h)
    (c.bigT ht htT)

theorem cop_pr : Nat.Coprime p r := (Nat.coprime_primes c.hp c.hr).2 c.hpr

theorem chkF (h : chk p (p ^ a) A T q r = true) : False :=
  chk_sound c.hqo c.hro c.q3 c.r3 c.hqr c.hpq c.hpr ⟨H, c.hN⟩ h

theorem okAP' (hpT : p < T) (hb : p ^ a < p * p * T ^ 8) :
    okAP p (p ^ a) A T (Nat.factorial T) = true := by
  have h := okAP_of c.ha c.p3 c.hpo (by rw [← c.hT]; exact hpT) (by rw [← c.hT]; exact hb)
  rw [← c.hT, ← c.hA] at h
  exact h

theorem F2ev : (q * q + 1) % 2 = 0 := by
  have h : q * q % 2 = 1 := by rw [Nat.mul_mod, c.hqo]
  omega

theorem F1ev : (q + 1) % 2 = 0 := by have := c.hqo; omega

/-- `p^a ∣ X Y H` with `X = gcd(p^a, ·) ≤ U`, `Y ≤ V`: `p^a < U V T`. -/
theorem pa_lt {X Y U V : ℕ} (h : p ^ a ∣ X * Y * H) (hX : X ≤ U) (hY : Y ≤ V) (hX0 : 0 < X)
    (hY0 : 0 < Y) : p ^ a < U * V * T := by
  calc p ^ a ≤ X * Y * H := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hX0 hY0) c.Hpos) h
    _ ≤ U * V * H := Nat.mul_le_mul_right H (Nat.mul_le_mul hX hY)
    _ < U * V * T := Nat.mul_lt_mul_of_pos_left c.HT
        (Nat.mul_pos (lt_of_lt_of_le hX0 hX) (lt_of_lt_of_le hY0 hY))

end Ctx

theorem B_le {q T : ℕ} (h : q < T) : (q + 1) * (q * q + 1) ≤ T * T * T := by
  have h1 : q + 1 ≤ T := h
  have h2 : q * q + 1 ≤ T * T := by
    have : (q + 1) * (q + 1) ≤ T * T := Nat.mul_le_mul h1 h1
    nlinarith
  calc (q + 1) * (q * q + 1) ≤ T * (T * T) := Nat.mul_le_mul h1 h2
    _ = T * T * T := by ring

theorem dvd_of_div_gcd_one {x K : ℕ} (h : x / Nat.gcd x K = 1) : x ∣ K := by
  have e := Nat.div_mul_cancel (Nat.gcd_dvd_left x K)
  rw [h, one_mul] at e
  rw [← e]
  exact Nat.gcd_dvd_right _ _

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

/-! ### `p, q < T` -/

theorem pq_A2 : A / Nat.gcd A (q * q * q * T) ∣ r :=
  div_gcd_dvd c.Apos
    (by have := c.D1; rwa [show q * q * q * r * T = r * (q * q * q * T) by ring] at this)

theorem pq_bound (hqT : q < T) : p ^ a < p * p * T ^ 8 := by
  have hT0 := c.Tpos
  have hq0 := c.hq.pos
  have hB := B_le hqT
  have hqq : q * q * q * T ≤ T ^ 4 := by
    calc q * q * q * T ≤ T * T * T * T :=
          Nat.mul_le_mul_right T (Nat.mul_le_mul (Nat.mul_le_mul hqT.le hqT.le) hqT.le)
      _ = T ^ 4 := by ring
  have hp1 : p ≤ p * p := Nat.le_mul_of_pos_left p c.hp.pos
  rcases (Nat.dvd_prime c.hr).1 c.pq_A2 with h1 | h1
  · have hAd : A ∣ q * q * q * T := dvd_of_div_gcd_one h1
    have h2 : A ≤ q * q * q * T := Nat.le_of_dvd (by positivity) hAd
    have h3 : T ^ 4 ≤ T ^ 8 := Nat.pow_le_pow_right hT0 (by norm_num)
    have h4 : T ^ 8 ≤ p * p * T ^ 8 := Nat.le_mul_of_pos_left _ (by have := c.p3; positivity)
    have := c.Alt
    omega
  · obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd A (q * q * q * T) := ⟨_, rfl⟩
    have e : r * g = A := by
      have e := Nat.div_mul_cancel (Nat.gcd_dvd_left A (q * q * q * T))
      rw [h1, ← hg] at e
      exact e
    have hg0 : 0 < g := by rw [hg]; exact Nat.gcd_pos_of_pos_left _ c.Apos
    have hgle : g ≤ T ^ 4 := by
      rw [hg]
      exact le_trans (Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_right _ _)) hqq
    have hdv : p ^ a ∣ Nat.gcd (p ^ a) (r + 1) * ((q + 1) * (q * q + 1) * H) :=
      Nat.dvd_gcd_mul_iff_dvd_mul.2 (by
        have := c.E1
        rwa [show (q + 1) * (q * q + 1) * (r + 1) * H = (r + 1) * ((q + 1) * (q * q + 1) * H) by
          ring] at this)
    have hdK : Nat.gcd (p ^ a) (r + 1) ∣ (p - 1) * (r * g) + 1 := by
      rw [e, c.geom]
      exact (Nat.gcd_dvd_left _ _).trans (pow_dvd_pow p (Nat.le_succ a))
    have hp2 : 2 ≤ p - 1 := by have := c.p3; omega
    have hpg : 2 ≤ (p - 1) * g := le_trans (by norm_num) (Nat.mul_le_mul hp2 hg0)
    have hc1 := cong1 (Nat.gcd_dvd_right (p ^ a) (r + 1)) hdK (by rw [mul_one]; omega)
    rw [mul_one] at hc1
    have hdle := Nat.le_of_dvd (by omega) hc1
    have hd2 : Nat.gcd (p ^ a) (r + 1) < p * T ^ 4 := by
      have e1 : (p - 1) * g ≤ (p - 1) * T ^ 4 := Nat.mul_le_mul_left _ hgle
      have e4 : (p - 1) * T ^ 4 < p * T ^ 4 :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      omega
    have hBH : (q + 1) * (q * q + 1) * H < T ^ 4 := by
      calc (q + 1) * (q * q + 1) * H < (q + 1) * (q * q + 1) * T :=
            Nat.mul_lt_mul_of_pos_left c.HT (by positivity)
        _ ≤ T * T * T * T := Nat.mul_le_mul_right T hB
        _ = T ^ 4 := by ring
    calc p ^ a ≤ Nat.gcd (p ^ a) (r + 1) * ((q + 1) * (q * q + 1) * H) :=
          Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (pow_pos c.hp.pos a))
            (by have := c.Hpos; positivity)) hdv
      _ ≤ Nat.gcd (p ^ a) (r + 1) * T ^ 4 := Nat.mul_le_mul_left _ (le_of_lt hBH)
      _ < p * T ^ 4 * T ^ 4 := Nat.mul_lt_mul_of_pos_right hd2 (by positivity)
      _ = p * T ^ 8 := by ring
      _ ≤ p * p * T ^ 8 := Nat.mul_le_mul_right _ hp1

theorem cfg_pq (hqT : q < T) (hok : okPQ p (p ^ a) A T = true) : False := by
  have hT32 := c.T32
  have hTe := c.Tev
  have h := allOdd_spec hok q c.q3 (by omega) (by have := c.hqo; omega)
  rcases (Nat.dvd_prime c.hr).1 c.pq_A2 with h1 | h1
  · have hAd : A ∣ q * q * q * T := dvd_of_div_gcd_one h1
    rw [h1, if_pos (show (1 == 1) = true from rfl), Bool.and_eq_true] at h
    rcases c.ne_T c.hro with hr | hr
    · exact c.chkF (allOdd_spec h.1 r c.r3 (by omega) (by have := c.hro; omega))
    · have hrA : ¬ r ∣ A := fun hra => by
        have h5 := Nat.Coprime.eq_one_of_dvd
          (Nat.Coprime.coprime_dvd_right hAd (c.cop_qqqT c.hr c.hqr.symm hr)) hra
        have := c.r3
        omega
      have hrB : r ∣ (q + 1) * (q * q + 1) := by
        have h4 : r ∣ A * ((q + 1) * (q * q + 1)) := (c.bigH c.hr hr).dvd_of_dvd_mul_right c.E3
        rcases (Nat.Prime.dvd_mul c.hr).1 h4 with h5 | h5
        · exact absurd h5 hrA
        · exact h5
      have hs : (q + 1) * (q * q + 1) / Nat.gcd ((q + 1) * (q * q + 1)) (p ^ a * T) = r :=
        strip c.hr.pos hrB
          (by have := c.D2; rwa [show p ^ a * r * T = r * (p ^ a * T) by ring] at this)
          (c.cop_paT c.hr c.hpr.symm hr) (by positivity)
      rw [hs] at h
      exact c.chkF h.2
  · rw [h1, if_neg (by simp only [beq_iff_eq]; have := c.r3; omega)] at h
    exact c.chkF h

/-! ### `p > T` and `q < T` -/

theorem cfg_bss (hpT : T < p) (hqT : q < T) (hrT : r < T) : False := by
  have h1 : Nat.Coprime (p ^ a) (q + 1) :=
    Nat.Coprime.pow_left a (bigle c.hp hpT (by omega) (by omega))
  have h2 : Nat.Coprime (p ^ a) (r + 1) :=
    Nat.Coprime.pow_left a (bigle c.hp hpT (by omega) (by omega))
  have h3 : Nat.Coprime (p ^ a) H := Nat.Coprime.pow_left a (c.bigH c.hp hpT)
  have h4 : p ^ a ∣ q * q + 1 :=
    h1.dvd_of_dvd_mul_left (h2.dvd_of_dvd_mul_right (h3.dvd_of_dvd_mul_right c.E1))
  have h5 := Nat.le_of_dvd (by positivity) h4
  have h6 : p * p ≤ p ^ a := by
    calc p * p = p ^ 2 := by ring
      _ ≤ p ^ a := Nat.pow_le_pow_right c.hp.pos (by have := c.ha; omega)
  have h7 : (q + 1) * (q + 1) ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

theorem cfg_bsb (hpT : T < p) (hqT : q < T) (hrT : T < r) : False := by
  have hpH : Nat.Coprime (p ^ a) H := Nat.Coprime.pow_left a (c.bigH c.hp hpT)
  have hpF1 : Nat.Coprime (p ^ a) (q + 1) :=
    Nat.Coprime.pow_left a (bigle c.hp hpT (by omega) (by omega))
  have hE : p ^ a ∣ (q * q + 1) * (r + 1) := by
    have h := hpH.dvd_of_dvd_mul_right c.E1
    rw [mul_assoc] at h
    exact hpF1.dvd_of_dvd_mul_left h
  have hqp : (q + 1) * (q + 1) ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
  have hpp : p * p ≤ p ^ a := by
    calc p * p = p ^ 2 := by ring
      _ ≤ p ^ a := Nat.pow_le_pow_right c.hp.pos (by have := c.ha; omega)
  have hE3 : r ∣ A * ((q + 1) * (q * q + 1)) := (c.bigH c.hr hrT).dvd_of_dvd_mul_right c.E3
  rcases (Nat.Prime.dvd_mul c.hr).1 hE3 with hrA | hrB
  · have hG : Nat.gcd (p ^ a) (q * q + 1) ∣ p := by
      obtain ⟨i, -, hGi⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_left (p ^ a) (q * q + 1))
      have hle := Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_right (p ^ a) (q * q + 1))
      rw [hGi] at hle ⊢
      have hi : i ≤ 1 := by
        by_contra h
        have : p ^ 2 ≤ p ^ i := Nat.pow_le_pow_right c.hp.pos (by omega)
        nlinarith
      calc p ^ i ∣ p ^ 1 := pow_dvd_pow p hi
        _ = p := pow_one p
    have h1 : p ^ a ∣ Nat.gcd (p ^ a) (q * q + 1) * (r + 1) := Nat.dvd_gcd_mul_iff_dvd_mul.2 hE
    have h2 : p ^ a ∣ p * (r + 1) := h1.trans (Nat.mul_dvd_mul_right hG _)
    have hC : p ^ (a - 1) ∣ r + 1 := by
      rw [show p ^ a = p * p ^ (a - 1) by
        rw [← pow_succ']
        congr 1
        have := c.ha
        omega] at h2
      exact Nat.dvd_of_mul_dvd_mul_left c.hp.pos h2
    exact no_rA (by have := c.T32; omega) c.ha c.geom hrA c.Apos hC
  · have hrF1 : ¬ r ∣ q + 1 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have hrF2 : r ∣ q * q + 1 := by
      rcases (Nat.Prime.dvd_mul c.hr).1 hrB with h | h
      · exact absurd h hrF1
      · exact h
    have hpF2 : ¬ p ∣ q * q + 1 := fun h => by
      have h1 : p * r ∣ q * q + 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd c.cop_pr h hrF2
      have h2 := Nat.le_of_dvd (by positivity) h1
      have h3 : T * T < p * r := Nat.mul_lt_mul'' hpT hrT
      have h4 : (q + 1) * (q + 1) ≤ T * T := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have h1 : p ^ a ∣ r + 1 :=
      (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hpF2)).dvd_of_dvd_mul_left hE
    have h2 := Nat.le_of_dvd (by omega) h1
    have h3 := Nat.le_of_dvd (by positivity) hrF2
    nlinarith

/-! ### `q > T`: the shape of `(q + 1)(q² + 1)` -/

theorem qb_F1 (hqT : T < q) : p ∣ q + 1 ∨ r ∣ q + 1 := by
  by_contra hc
  rw [not_or] at hc
  have h1 : Nat.Coprime (q + 1) (p ^ a * r) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hc.1).symm)
      ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hc.2).symm
  have h3 : q + 1 ∣ T := h1.dvd_of_dvd_mul_left c.F1dvd
  have := Nat.le_of_dvd c.Tpos h3
  omega

theorem qb_F2 (hqT : T < q) : p ∣ q * q + 1 ∨ r ∣ q * q + 1 := by
  by_contra hc
  rw [not_or] at hc
  have h1 : Nat.Coprime (q * q + 1) (p ^ a * r) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hc.1).symm)
      ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hc.2).symm
  have h3 : q * q + 1 ∣ T := h1.dvd_of_dvd_mul_left c.F2dvd
  have := Nat.le_of_dvd c.Tpos h3
  have : q ≤ q * q := Nat.le_mul_self q
  omega

/-- `q > T`: either `p ∣ q + 1` and `r ∣ q² + 1` (`α`) or `r ∣ q + 1` and `p ∣ q² + 1` (`β`). -/
theorem qb_cases (hqT : T < q) :
    (p ∣ q + 1 ∧ r ∣ q * q + 1 ∧ ¬ p ∣ q * q + 1 ∧ ¬ r ∣ q + 1) ∨
      (r ∣ q + 1 ∧ p ∣ q * q + 1 ∧ ¬ p ∣ q + 1 ∧ ¬ r ∣ q * q + 1) := by
  have hn : ∀ t, 3 ≤ t → t ∣ q + 1 → t ∣ q * q + 1 → False := fun t ht h1 h2 => by
    have := Nat.le_of_dvd (by norm_num) (two_dvd_of (by have := c.q3; omega) h1 h2)
    omega
  rcases c.qb_F1 hqT with h1 | h1
  · have hpF2 : ¬ p ∣ q * q + 1 := fun h => hn p c.p3 h1 h
    have hrF2 : r ∣ q * q + 1 := by
      rcases c.qb_F2 hqT with h2 | h2
      · exact absurd h2 hpF2
      · exact h2
    exact Or.inl ⟨h1, hrF2, hpF2, fun h => hn r c.r3 h hrF2⟩
  · have hrF2 : ¬ r ∣ q * q + 1 := fun h => hn r c.r3 h1 h
    have hpF2 : p ∣ q * q + 1 := by
      rcases c.qb_F2 hqT with h2 | h2
      · exact h2
      · exact absurd h2 hrF2
    exact Or.inr ⟨h1, hpF2, fun h => hn p c.p3 h hpF2, hrF2⟩

theorem qb_nC (hqT : T < q) : ¬ q ∣ r + 1 := by
  intro hqC
  rcases c.qb_cases hqT with ⟨-, hr2, -, -⟩ | ⟨hr1, -, -, -⟩
  · exact nC_alpha (by have := c.T32; omega) c.hqo c.hro hr2 hqC
  · have h := half_le c.hro c.F1ev (by omega) hr1
    have := Nat.le_of_dvd (by omega) hqC
    have := c.r3
    omega

theorem qb_A (hqT : T < q) : q * q * q ∣ A := by
  have hH := c.bigH c.hq hqT
  have hC : Nat.Coprime q (r + 1) := (Nat.Prime.coprime_iff_not_dvd c.hq).2 (c.qb_nC hqT)
  have h1 : Nat.Coprime (q * q * q) H := Nat.Coprime.mul_left (Nat.Coprime.mul_left hH hH) hH
  have h2 : Nat.Coprime (q * q * q) (r + 1) :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left hC hC) hC
  exact h2.dvd_of_dvd_mul_right (h1.dvd_of_dvd_mul_right c.E2)

/-- `q > T`: `A = q³ u` with `u ∣ r T`. -/
theorem qb_u (hqT : T < q) : ∃ u, A = q * q * q * u ∧ u ∣ r * T ∧ 0 < u := by
  obtain ⟨u, hu⟩ := c.qb_A hqT
  refine ⟨u, hu, ?_, Nat.pos_of_ne_zero ?_⟩
  · have h := c.D1
    rw [hu, show q * q * q * r * T = q * q * q * (r * T) by ring] at h
    exact Nat.dvd_of_mul_dvd_mul_left (by have := c.hq.pos; positivity) h
  · rintro rfl
    have := c.Apos
    rw [hu, mul_zero] at this
    omega

theorem al_F2 (hp2 : ¬ p ∣ q * q + 1) : q * q + 1 ∣ r * T := by
  have h := c.F2dvd
  rw [mul_assoc] at h
  exact (Nat.Coprime.pow_right a
    ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hp2).symm).dvd_of_dvd_mul_left h

theorem al_rT (hqT : T < q) (hp2 : ¬ p ∣ q * q + 1) : T < r := by
  by_contra h
  have h1 := Nat.le_of_dvd (Nat.mul_pos c.hr.pos c.Tpos) (c.al_F2 hp2)
  have h2 : r * T ≤ T * T := Nat.mul_le_mul_right T (not_lt.1 h)
  have h3 : T * T ≤ q * q := Nat.mul_le_mul hqT.le hqT.le
  omega

theorem be_F1 (hp1 : ¬ p ∣ q + 1) : q + 1 ∣ r * T := by
  have h := c.F1dvd
  rw [mul_assoc] at h
  exact (Nat.Coprime.pow_right a
    ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hp1).symm).dvd_of_dvd_mul_left h

theorem qqqr (hqT : T < q) (hrA : r ∣ A) : q * q * q * r ≤ A := by
  have h := (Nat.coprime_primes c.hq c.hr).2 c.hqr
  exact Nat.le_of_dvd c.Apos
    ((Nat.Coprime.mul_left (Nat.Coprime.mul_left h h) h).mul_dvd_of_dvd_of_dvd (c.qb_A hqT) hrA)

/-- In case `α`, `r ∤ A`. -/
theorem rA_alpha (hqT : T < q) (hp2 : ¬ p ∣ q * q + 1) (hrA : r ∣ A) : False := by
  have h1 := c.qqqr hqT hrA
  have hE : p ^ a ∣ (q + 1) * (r + 1) * H :=
    (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hp2)).dvd_of_dvd_mul_left
      (by
        have := c.E1
        rwa [show (q + 1) * (q * q + 1) * (r + 1) * H = (q * q + 1) * ((q + 1) * (r + 1) * H) by
          ring] at this)
  have h2 := Nat.le_of_dvd (by have := c.Hpos; positivity) hE
  have h3 := c.Aup
  have hq33 : 33 ≤ q := by have := c.T32; omega
  have hr3 := c.r3
  have hmid : (q + 1) * (r + 1) * H < (q + 1) * (r + 1) * q :=
    Nat.mul_lt_mul_of_pos_left (lt_trans c.HT hqT) (by positivity)
  have k1 : 33 * (q * q * r) ≤ q * q * q * r := by
    rw [show q * q * q * r = q * (q * q * r) by ring]
    exact Nat.mul_le_mul_right _ hq33
  have k2 : 3 * (q * q) ≤ q * q * r := by
    rw [show q * q * r = r * (q * q) by ring]
    exact Nat.mul_le_mul_right _ hr3
  have k3 : 33 * (q * r) ≤ q * q * r := by
    rw [show q * q * r = q * (q * r) by ring]
    exact Nat.mul_le_mul_right _ hq33
  have k4 : 33 * q ≤ q * q := Nat.mul_le_mul_right _ hq33
  nlinarith

/-- In case `β` with `r > T`, `r ∤ A`. -/
theorem rA_beta (hqT : T < q) (hrT : T < r) (hp1 : ¬ p ∣ q + 1) (hr1 : r ∣ q + 1)
    (hrA : r ∣ A) : False := by
  have h1 := c.qqqr hqT hrA
  have hE : p ^ a ∣ (q * q + 1) * (r + 1) * H :=
    (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hp1)).dvd_of_dvd_mul_left
      (by
        have := c.E1
        rwa [show (q + 1) * (q * q + 1) * (r + 1) * H = (q + 1) * ((q * q + 1) * (r + 1) * H) by
          ring] at this)
  have h2 := Nat.le_of_dvd (by have := c.Hpos; positivity) hE
  have h3 := c.Aup
  have hq33 : 33 ≤ q := by have := c.T32; omega
  have h4 := half_le c.hro c.F1ev (by omega) hr1
  have hmid : (q * q + 1) * (r + 1) * H < (q * q + 1) * (r + 1) * r :=
    Nat.mul_lt_mul_of_pos_left (lt_trans c.HT hrT) (by positivity)
  have k1 : 2 * r * (q * q * r) ≤ (q + 1) * (q * q * r) := Nat.mul_le_mul_right _ h4
  have k2 : 33 * (q * q * r) ≤ q * q * q * r := by
    rw [show q * q * q * r = q * (q * q * r) by ring]
    exact Nat.mul_le_mul_right _ hq33
  have k3 : 2 * r * r ≤ (q + 1) * r := Nat.mul_le_mul_right _ h4
  have k4 : 33 * (q * r) ≤ q * q * r := by
    rw [show q * q * r = q * (q * r) by ring]
    exact Nat.mul_le_mul_right _ hq33
  have k5 : 33 * r ≤ q * r := Nat.mul_le_mul_right _ hq33
  nlinarith

/-! ### `p > T`, `q > T` -/

theorem cfg_bb (hpT : T < p) (hqT : T < q) : False := by
  have hpH : Nat.Coprime (p ^ a) H := Nat.Coprime.pow_left a (c.bigH c.hp hpT)
  have hE := hpH.dvd_of_dvd_mul_right c.E1
  have hqA := Nat.le_of_dvd c.Apos (c.qb_A hqT)
  have hA := c.Aup
  have hq33 : 33 ≤ q := by have := c.T32; omega
  have k6 : 33 * (q * q) ≤ q * (q * q) := Nat.mul_le_mul_right _ hq33
  have k7 : 33 * q ≤ q * q := Nat.mul_le_mul_right _ hq33
  rcases c.qb_cases hqT with ⟨-, hr2, hp2, -⟩ | ⟨hr1, -, hp1, -⟩
  · have h1 : p ^ a ∣ (q + 1) * (r + 1) :=
      (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hp2)).dvd_of_dvd_mul_left
        (by rwa [show (q + 1) * (q * q + 1) * (r + 1) = (q * q + 1) * ((q + 1) * (r + 1)) by
          ring] at hE)
    have h3 := Nat.le_of_dvd (by positivity) h1
    have h4 := half_le c.hro c.F2ev (by positivity) hr2
    have k1 : q * (2 * r) ≤ q * (q * q + 1) := Nat.mul_le_mul_left q h4
    nlinarith
  · have h1 : p ^ a ∣ (q * q + 1) * (r + 1) :=
      (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hp1)).dvd_of_dvd_mul_left
        (by rwa [mul_assoc] at hE)
    have h3 := Nat.le_of_dvd (by positivity) h1
    have h4 := half_le c.hro c.F1ev (by omega) hr1
    have k1 : q * q * (2 * r) ≤ q * q * (q + 1) := Nat.mul_le_mul_left (q * q) h4
    nlinarith

end Ctx

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

/-! ### `p < T < q` -/

/-- `q > T`, `A = q³ u`: `u ∣ T!` (`r < T`, or `r ∤ A` and then `u ∣ T`). -/
theorem qb_uT (hqT : T < q) {u : ℕ} (hu : A = q * q * q * u) (huT : u ∣ r * T) :
    u ∣ Nat.factorial T := by
  rcases c.ne_T c.hro with hrT | hrT
  · refine huT.trans ?_
    rw [← Nat.mul_factorial_pred (by have := c.Tpos; omega : T ≠ 0), mul_comm r T]
    exact Nat.mul_dvd_mul_left T (Nat.dvd_factorial c.hr.pos (by omega))
  · have hrA : ¬ r ∣ A := by
      intro h
      rcases c.qb_cases hqT with ⟨-, -, hp2, -⟩ | ⟨hr1, -, hp1, -⟩
      · exact c.rA_alpha hqT hp2 h
      · exact c.rA_beta hqT hrT hp1 hr1 h
    have hru : Nat.Coprime r u := (Nat.Prime.coprime_iff_not_dvd c.hr).2
      (fun h => hrA (by rw [hu]; exact Dvd.dvd.mul_left h _))
    exact (hru.symm.dvd_of_dvd_mul_left huT).trans (Nat.dvd_factorial c.Tpos le_rfl)

/-- `p < T < q`: `p^a < p² T⁸`. -/
theorem qb_bound (hqT : T < q) : p ^ a < p * p * T ^ 8 := by
  obtain ⟨u, hu, huT, hu0⟩ := c.qb_u hqT
  have hT32 := c.T32
  have hT0 := c.Tpos
  have hp3 := c.p3
  have hq0 := c.hq.pos
  have hp0 := c.hp.pos
  have hpa0 : 0 < p ^ a := pow_pos c.hp.pos a
  have hpp : 9 ≤ p * p := Nat.mul_le_mul hp3 hp3
  have hP : p ^ a ∣ (p - 1) * u * (q * q * q) + 1 := by
    rw [show (p - 1) * u * (q * q * q) + 1 = p ^ (a + 1) by rw [← c.geom, hu]; ring]
    exact pow_dvd_pow p (Nat.le_succ a)
  have hpu : 2 ≤ (p - 1) * u := le_trans (by omega : 2 ≤ (p - 1) * 1) (Nat.mul_le_mul_left _ hu0)
  rcases c.qb_cases hqT with ⟨hp1, hr2, hp2, hr1⟩ | ⟨hr1, hp2, hp1, hr2⟩
  · -- `α`: `p ∣ q + 1`, `r ∣ q² + 1`
    have hrT := c.al_rT hqT hp2
    have hrA : ¬ r ∣ A := fun h => c.rA_alpha hqT hp2 h
    have hru : Nat.Coprime r u := (Nat.Prime.coprime_iff_not_dvd c.hr).2
      (fun h => hrA (by rw [hu]; exact Dvd.dvd.mul_left h _))
    have huTle : u ≤ T := Nat.le_of_dvd hT0 (hru.symm.dvd_of_dvd_mul_left huT)
    obtain ⟨t2, ht2⟩ := hr2
    have ht2T : t2 ≤ T := by
      have h := c.al_F2 hp2
      rw [ht2] at h
      exact Nat.le_of_dvd hT0 (Nat.dvd_of_mul_dvd_mul_left c.hr.pos h)
    have hrF2 : r ≤ q * q + 1 := Nat.le_of_dvd (by positivity) ⟨t2, ht2⟩
    have hE : p ^ a ∣ (q + 1) * (r + 1) * H :=
      (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hp2)).dvd_of_dvd_mul_left
        (by
          have := c.E1
          rwa [show (q + 1) * (q * q + 1) * (r + 1) * H = (q * q + 1) * ((q + 1) * (r + 1) * H) by
            ring] at this)
    have hG := dvd_gcd_gcd hE
    have hG10 : 0 < Nat.gcd (p ^ a) (q + 1) := Nat.gcd_pos_of_pos_left _ hpa0
    have hG20 : 0 < Nat.gcd (p ^ a) (r + 1) := Nat.gcd_pos_of_pos_left _ hpa0
    have hG1c : Nat.gcd (p ^ a) (q + 1) ∣ (p - 1) * u - 1 :=
      cube_cong (by omega) (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left _ _).trans hP)
    have hG1le : Nat.gcd (p ^ a) (q + 1) ≤ p * T := by
      have h1 := Nat.le_of_dvd (by omega) hG1c
      have h2 : (p - 1) * u ≤ p * T := Nat.mul_le_mul (Nat.sub_le p 1) huTle
      omega
    have hF1 : q + 1 ∣ p ^ a * T := by
      have h := c.F1dvd
      rw [show p ^ a * r * T = r * (p ^ a * T) by ring] at h
      exact ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hr1).symm.dvd_of_dvd_mul_left h
    have hq1 : q + 1 ≤ Nat.gcd (p ^ a) (q + 1) * T := by
      have := le_gcd_mul hT0 hpa0 hF1
      rwa [Nat.gcd_comm] at this
    rcases pp_cases c.hp (Nat.gcd_dvd_left (p ^ a) (q + 1)) (Nat.gcd_dvd_left (p ^ a) (r + 1))
      with h12 | h21
    · have hd : Nat.gcd (p ^ a) (q + 1) ∣ t2 + 2 :=
        t2_cong (by omega) (Nat.gcd_dvd_right _ _) (h12.trans (Nat.gcd_dvd_right _ _)) ht2.symm
      have hG1t : Nat.gcd (p ^ a) (q + 1) ≤ T + 2 :=
        le_trans (Nat.le_of_dvd (by omega) hd) (by omega)
      have hG2 : Nat.gcd (p ^ a) (r + 1) ≤ q * q + 2 :=
        le_trans (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) (by omega)
      have hlt := c.pa_lt hG hG1t hG2 hG10 hG20
      have hq' : q ≤ 2 * (T * T) := by
        have := Nat.mul_le_mul_right T hG1t
        nlinarith
      have e3 : q * q + 2 ≤ 5 * (T * T * (T * T)) := by
        have := Nat.mul_le_mul hq' hq'
        have : 0 < T * T * (T * T) := by positivity
        nlinarith
      have e4 : (T + 2) * (q * q + 2) * T ≤ 2 * T * (5 * (T * T * (T * T))) * T :=
        Nat.mul_le_mul_right T (Nat.mul_le_mul (by omega) e3)
      have e5 : 2 * T * (5 * (T * T * (T * T))) * T ≤ p * p * T ^ 8 := by
        have k : 2 * T ^ 6 ≤ T ^ 6 * (T * T) := by
          rw [mul_comm 2]
          exact Nat.mul_le_mul_left _ (by nlinarith)
        calc 2 * T * (5 * (T * T * (T * T))) * T = 10 * T ^ 6 := by ring
          _ ≤ 9 * T ^ 8 := by nlinarith
          _ ≤ p * p * T ^ 8 := Nat.mul_le_mul_right _ hpp
      omega
    · have hd : Nat.gcd (p ^ a) (r + 1) ∣ t2 + 2 :=
        t2_cong (by omega) (h21.trans (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _) ht2.symm
      have hG2t : Nat.gcd (p ^ a) (r + 1) ≤ T + 2 :=
        le_trans (Nat.le_of_dvd (by omega) hd) (by omega)
      have hlt := c.pa_lt hG hG1le hG2t hG10 hG20
      have e4 : p * T * (T + 2) * T ≤ p * p * T ^ 8 := by
        have k1 : p * T * (T + 2) * T ≤ p * T * (2 * T) * T :=
          Nat.mul_le_mul_right T (Nat.mul_le_mul_left _ (by omega))
        have k2 : p * T * (2 * T) * T = 2 * p * T ^ 3 := by ring
        have k3 : 2 * p * T ^ 3 ≤ p * p * T ^ 8 := by
          have : T ^ 3 ≤ T ^ 8 := Nat.pow_le_pow_right hT0 (by norm_num)
          have : 2 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
          exact Nat.mul_le_mul (by assumption) (by assumption)
        omega
      omega
  · -- `β`: `r ∣ q + 1`, `p ∣ q² + 1`
    have hE : p ^ a ∣ (q * q + 1) * (r + 1) * H :=
      (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hp1)).dvd_of_dvd_mul_left
        (by
          have := c.E1
          rwa [show (q + 1) * (q * q + 1) * (r + 1) * H = (q + 1) * ((q * q + 1) * (r + 1) * H) by
            ring] at this)
    have hG := dvd_gcd_gcd hE
    have hG10 : 0 < Nat.gcd (p ^ a) (q * q + 1) := Nat.gcd_pos_of_pos_left _ hpa0
    have hG20 : 0 < Nat.gcd (p ^ a) (r + 1) := Nat.gcd_pos_of_pos_left _ hpa0
    have huTT : u ≤ T * T := by
      rcases c.ne_T c.hro with hrT | hrT
      · exact le_trans (Nat.le_of_dvd (by have := c.hr.pos; positivity) huT)
          (Nat.mul_le_mul_right T hrT.le)
      · have hrA : ¬ r ∣ A := fun h => c.rA_beta hqT hrT hp1 hr1 h
        have hru : Nat.Coprime r u := (Nat.Prime.coprime_iff_not_dvd c.hr).2
          (fun h => hrA (by rw [hu]; exact Dvd.dvd.mul_left h _))
        exact le_trans (Nat.le_of_dvd hT0 (hru.symm.dvd_of_dvd_mul_left huT))
          (Nat.le_mul_of_pos_left T hT0)
    have hG1c : Nat.gcd (p ^ a) (q * q + 1) ∣ q + (p - 1) * u :=
      sq_cong (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left _ _).trans hP)
    have hG1le : Nat.gcd (p ^ a) (q * q + 1) ≤ q + (p - 1) * u := Nat.le_of_dvd (by omega) hG1c
    have hF2 : q * q + 1 ∣ p ^ a * T := by
      have h := c.F2dvd
      rw [show p ^ a * r * T = r * (p ^ a * T) by ring] at h
      exact ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hr2).symm.dvd_of_dvd_mul_left h
    have hq2 : q * q + 1 ≤ Nat.gcd (p ^ a) (q * q + 1) * T := by
      have := le_gcd_mul hT0 hpa0 hF2
      rwa [Nat.gcd_comm] at this
    have hqm : q < (p - 1) * u * T := by
      by_contra h
      have h' := not_lt.1 h
      have h1 : Nat.gcd (p ^ a) (q * q + 1) * T ≤ (q + (p - 1) * u) * T :=
        Nat.mul_le_mul_right T hG1le
      have h2 : q * (T + 1) ≤ q * q := Nat.mul_le_mul_left q (by omega)
      nlinarith
    have hr1le := Nat.le_of_dvd (by omega) hr1
    have hG2le : Nat.gcd (p ^ a) (r + 1) ≤ q + 2 :=
      le_trans (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) (by omega)
    have hlt := c.pa_lt hG hG1le hG2le hG10 hG20
    have hm : (p - 1) * u ≤ p * (T * T) := Nat.mul_le_mul (Nat.sub_le p 1) huTT
    have hq' : q ≤ p * (T * T) * T := by
      have := Nat.mul_le_mul_right T hm
      omega
    have hW : p * (T * T) ≤ p * (T * T) * T := Nat.le_mul_of_pos_right _ hT0
    have h0 : 0 < p * (T * T) := by positivity
    have hW2 : 2 ≤ p * (T * T) * T :=
      le_trans (by omega : 2 ≤ 1 * T) (Nat.mul_le_mul_right T (by omega : 1 ≤ p * (T * T)))
    have e1 : q + (p - 1) * u ≤ 2 * (p * (T * T) * T) := by omega
    have e2 : q + 2 ≤ 2 * (p * (T * T) * T) := by omega
    have e3 : (q + (p - 1) * u) * (q + 2) * T ≤
        2 * (p * (T * T) * T) * (2 * (p * (T * T) * T)) * T :=
      Nat.mul_le_mul_right T (Nat.mul_le_mul e1 e2)
    have e4 : 2 * (p * (T * T) * T) * (2 * (p * (T * T) * T)) * T ≤ p * p * T ^ 8 := by
      calc 2 * (p * (T * T) * T) * (2 * (p * (T * T) * T)) * T = 4 * (p * p) * T ^ 7 := by ring
        _ ≤ T * (p * p) * T ^ 7 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ = p * p * T ^ 8 := by ring
    omega

theorem cfg_qb (hqT : T < q) (hok : okQb p (p ^ a) A T (Nat.factorial T) = true) : False := by
  obtain ⟨u, hu, huT, hu0⟩ := c.qb_u hqT
  have hcop : Nat.Coprime (q * q * q) (Nat.factorial T) := by
    have h : Nat.Coprime q (Nat.factorial T) := (Nat.Prime.coprime_iff_not_dvd c.hq).2 (fun h => by
      have := (Nat.Prime.dvd_factorial c.hq).1 h
      omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left h h) h
  have hM : A / Nat.gcd A (Nat.factorial T) = q * q * q :=
    div_gcd_of hu (c.qb_uT hqT hu huT) hcop hu0
  unfold okQb at hok
  rw [hM] at hok
  unfold okQb2 at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hok
  have hy := cbOK_cube hok.1
  rw [hy] at hok
  rcases hok.2 with h | ⟨⟨h1, h2⟩, h3⟩
  · exact h rfl
  · have hT32 := c.T32
    have hTe := c.Tev
    rcases c.qb_cases hqT with ⟨-, hr2, hp2, -⟩ | ⟨hr1, -, hp1, -⟩
    · have hrT := c.al_rT hqT hp2
      have hs : (q * q + 1) / Nat.gcd (q * q + 1) T = r :=
        strip c.hr.pos hr2 (c.al_F2 hp2) (c.bigT c.hr hrT) (by positivity)
      rw [hs] at h1
      exact c.chkF h1
    · rcases c.ne_T c.hro with hrT | hrT
      · exact c.chkF (allOdd_spec h3 r c.r3 (by omega) (by have := c.hro; omega))
      · have hs : (q + 1) / Nat.gcd (q + 1) T = r :=
          strip c.hr.pos hr1 (c.be_F1 hp1) (c.bigT c.hr hrT) (by omega)
        rw [hs] at h2
        exact c.chkF h2

/-! ### All cases -/

theorem elim : False := by
  rcases c.ne_T c.hpo with hpT | hpT
  · rcases c.ne_T c.hqo with hqT | hqT
    · have h := c.okAP' hpT (c.pq_bound hqT)
      simp only [okAP, Bool.and_eq_true] at h
      exact c.cfg_pq hqT h.1
    · have h := c.okAP' hpT (c.qb_bound hqT)
      simp only [okAP, Bool.and_eq_true] at h
      exact c.cfg_qb hqT h.2
  · rcases c.ne_T c.hqo with hqT | hqT
    · rcases c.ne_T c.hro with hrT | hrT
      · exact c.cfg_bss hpT hqT hrT
      · exact c.cfg_bsb hpT hqT hrT
    · exact c.cfg_bb hpT hqT

end Ctx

/-! ## From `σ(n) ∣ n τ(n)` to the setting -/

theorem harmonic_dvd {p q r a : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hn : OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 3 * r)) :
    gs p a * ((q + 1) * (q * q + 1)) * (r + 1) ∣ p ^ a * (q * q * q) * r * (8 * (a + 1)) := by
  have hdvd : σ 1 (p ^ a * q ^ 3 * r) ∣ p ^ a * q ^ 3 * r * σ 0 (p ^ a * q ^ 3 * r) := by
    have h' := hn.2
    rwa [← sigma_one_apply, ← sigma_zero_apply] at h'
  have c1 : Nat.Coprime (p ^ a) (q ^ 3) := Nat.Coprime.pow a 3 ((Nat.coprime_primes hp hq).2 hpq)
  have c2 : Nat.Coprime (p ^ a * q ^ 3) r :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a ((Nat.coprime_primes hp hr).2 hpr))
      (Nat.Coprime.pow_left 3 ((Nat.coprime_primes hq hr).2 hqr))
  have s1 : ∀ x : ℕ, x.Prime → σ 1 x = x + 1 := fun x hx => by
    have := sigma_one_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    rw [this, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]
  have s0 : ∀ x : ℕ, x.Prime → σ 0 x = 2 := fun x hx => by
    have := sigma_zero_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    exact this
  have sq1 : σ 1 (q ^ 3) = (q + 1) * (q * q + 1) := by
    rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    ring
  rw [isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    sigma_one_apply_prime_pow hp, ← gs_eq_sum, sigma_zero_apply_prime_pow hp, sq1,
    sigma_zero_apply_prime_pow hq, s1 r hr, s0 r hr] at hdvd
  rw [show p ^ a * (q * q * q) * r * (8 * (a + 1)) = p ^ a * q ^ 3 * r * ((a + 1) * (3 + 1) * 2) by
    ring]
  exact hdvd

/-- The step: no odd `p^a q³ r` (distinct primes, `a ≥ 3`) is harmonic. -/
theorem step_H1 : ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 3 ≤ a →
    Odd (p ^ a * q ^ 3 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 3 * r) := by
  intro p q r a hp hq hr hpq hpr hqr ha hodd hn
  obtain ⟨H, hH⟩ := harmonic_dvd hp hq hr hpq hpr hqr hn
  have hpodd : p % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat ((dvd_pow_self p (by omega)).mul_right (q ^ 3) |>.mul_right r))
  have hqodd : q % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat (((dvd_pow_self q (by norm_num)).mul_left (p ^ a)).mul_right r))
  have hrodd : r % 2 = 1 := Nat.odd_iff.1 (hodd.of_dvd_nat (Dvd.intro_left _ rfl))
  exact (Ctx.mk hp hq hr hpq hpr hqr hpodd hqodd hrodd ha rfl rfl hH).elim

end OreP3Q3R

theorem OMA.solution : OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1.H1 := OreP3Q3R.step_H1
