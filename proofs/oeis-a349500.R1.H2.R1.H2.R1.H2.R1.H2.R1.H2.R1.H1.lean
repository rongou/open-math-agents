import OMAReductions.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @chinwas

/-!
# No odd harmonic number has the form `p^a q⁸ r`

Step `H1` of the reduction `oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1`: if
`p, q, r` are distinct odd primes and `a ≥ 8`, then `n = p^a q⁸ r` is not harmonic, that is,
`σ(n) ∤ n τ(n)`.

## Method

Write `A = σ(p^a) = 1 + p + ⋯ + p^a`, `B = σ(q⁸) = (q² + q + 1)(q⁶ + q³ + 1)`, `C = r + 1` and
`T = τ(n) = 18(a + 1)`, and suppose `A B C H = p^a q⁸ r T` (`Ctx`). Then `0 < H < T`, and a prime
above `T` is prime to `H` and to `T`. No prime equals `T`, so each of `p, q, r` is below or above
`T`; `Ctx.elim` treats the cases. A prime dividing both factors of `B` is `3` (`F39`), `27 ∤ B`
(`B9_not27`), and a prime `p ≠ 3` dividing `q⁶ + q³ + 1` is `1` modulo `9` (`p_mod9`).

* `p > T`:
  * `q, r > T` (`cfg_bbb`): `H ∣ T`, so `σ(n) ≥ 2 n`, against `σ(n) / n < (51/50)² (52/51)`.
  * `q > T > r` (`cfg_bbs`): `A = q⁸ u` and `B = p^a v`, and the abundancy forces `u = v = 1`.
  * `q, r < T` (`cfg_bss`): `p^a ∣ B < T⁸ < p⁸`.
  * `q < T < r`, `r ∣ A` (`bsb_rA`): `a ≤ 15` and `B / gcd(B, T) = p^j` with `4 ≤ j ≤ 7`; the
    kernel tries these (`ok8i`). `r ∣ B` (`bsb_rB`): `A ∣ q⁸ T < T⁹` forces `a = 8` and
    `p ≤ 303`, and `σ(p⁸) ∤ 162 q⁸` (`ok8ii_true`).
* `p < T < q`:
  * `r < T` (`cfg_qbs`): `A = q⁸ u`, and `gcd(B, p^a) ∣ q + (p - 1) u` (`oct_cong`) leaves `B`
    too small.
  * `r > T`, `r ∣ A` (`bb_rA`): `B ∣ p^a T`, so a factor of `B` prime to `p` divides `T`, which
    is impossible; `p = 3` gives `B ≤ 9 T`.
  * `r > T`, `r ∣ B` (`bb_rB`): `q < r` and `q < 3 p T` (`abund6`), `A / gcd(A, T) = q^α` with
    `1 ≤ α ≤ 8`, and `p^a < 6561 p⁸ T⁹`; the kernel takes the roots (`okRoots`).
* `p, q < T` (`cfg_pq`): `p^a < T¹⁰`, or `p ≡ 1 (mod 9)` and `p^a < p T¹⁴` (`pq_bound`), and the
  kernel runs over the odd `q < T` (`okPQ`): `A / gcd(A, q⁸ T)` is `r` or `1`; in the second case
  `r < T` or `r = B / gcd(B, p^a T)`.

The search covers `8 ≤ a ≤ 75` (`srch`). Roots in the kernel use Newton's method (`iroot`) and
every result is checked (`rootOK`).
-/
namespace OreQ8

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

/-! ## `B = σ(q⁸) = (q² + q + 1)(q⁶ + q³ + 1)` -/

def B9 (q : ℕ) : ℕ :=
  q * q * q * q * q * q * q * q + q * q * q * q * q * q * q + q * q * q * q * q * q +
    q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1

theorem B9_geom {q : ℕ} (hq : 1 ≤ q) :
    (q - 1) * B9 q + 1 = q * q * q * q * q * q * q * q * q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel, B9]
  ring

theorem B9_cop (q : ℕ) : Nat.Coprime (B9 q) q := by
  rw [show B9 q = (q * q * q * q * q * q * q + q * q * q * q * q * q + q * q * q * q * q +
    q * q * q * q + q * q * q + q * q + q + 1) * q + 1 by rw [B9]; ring]
  exact (Nat.coprime_mul_right_add_left 1 q _).2 (Nat.coprime_one_left q)

theorem B9_gt (q : ℕ) : q * q * q * q * q * q * q * q < B9 q := by rw [B9]; omega

theorem B9_pos (q : ℕ) : 0 < B9 q := by rw [B9]; omega

theorem B9_lt {q : ℕ} (hq : 1 ≤ q) :
    B9 q < (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) := by
  have e : (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) =
      B9 q + (7 * (q * q * q * q * q * q * q) + 27 * (q * q * q * q * q * q) +
        55 * (q * q * q * q * q) + 69 * (q * q * q * q) + 55 * (q * q * q) + 27 * (q * q) +
        7 * q) := by rw [B9]; ring
  omega

theorem B9_fac (q : ℕ) : B9 q = (q * q + q + 1) * (q * q * q * q * q * q + q * q * q + 1) := by
  rw [B9]; ring

theorem B9_not27 (q : ℕ) : ¬ 27 ∣ B9 q := by
  intro h
  have key : ∀ x : ZMod 27, x * x * x * x * x * x * x * x + x * x * x * x * x * x * x +
      x * x * x * x * x * x + x * x * x * x * x + x * x * x * x + x * x * x + x * x + x + 1 ≠ 0 := by
    decide +kernel
  apply key (q : ZMod 27)
  have h0 := (ZMod.natCast_eq_zero_iff (B9 q) 27).2 h
  rw [B9] at h0
  push_cast at h0
  exact h0

/-- A prime dividing both `q² + q + 1` and `q⁶ + q³ + 1` is `3`. -/
theorem F39 {t q : ℕ} (ht : t.Prime) (h1 : t ∣ q * q + q + 1)
    (h2 : t ∣ q * q * q * q * q * q + q * q * q + 1) : t = 3 := by
  have i1 : (t : ℤ) ∣ ((q * q + q + 1 : ℕ) : ℤ) := by exact_mod_cast h1
  have i2 : (t : ℤ) ∣ ((q * q * q * q * q * q + q * q * q + 1 : ℕ) : ℤ) := by exact_mod_cast h2
  have i3 : (t : ℤ) ∣ 3 := by
    have e : (3 : ℤ) = ((q * q * q * q * q * q + q * q * q + 1 : ℕ) : ℤ) -
        ((q * q + q + 1 : ℕ) : ℤ) * (((q : ℤ) - 1) * ((q : ℤ) * q * q + 2)) := by
      push_cast; ring
    rw [e]
    exact dvd_sub i2 (Dvd.dvd.mul_right i1 _)
  have : t ∣ 3 := by exact_mod_cast i3
  exact (Nat.prime_dvd_prime_iff_eq ht Nat.prime_three).1 this

/-- `g ∣ B` and `g ∣ m q⁸ + 1` give `g ∣ q + m`. -/
theorem oct_cong {g q m : ℕ} (h1 : g ∣ B9 q) (h2 : g ∣ m * (q * q * q * q * q * q * q * q) + 1) :
    g ∣ q + m := by
  have i1 : (g : ℤ) ∣ (B9 q : ℤ) := by exact_mod_cast h1
  have i2 : (g : ℤ) ∣ (m : ℤ) * (q * q * q * q * q * q * q * q) + 1 := by exact_mod_cast h2
  have i3 : (g : ℤ) ∣ (q : ℤ) + m := by
    have e : (q : ℤ) + m =
        q * ((m : ℤ) * (q * q * q * q * q * q * q * q) + 1) - (m : ℤ) * (q - 1) * (B9 q : ℤ) := by
      rw [B9]; push_cast; ring
    rw [e]
    exact dvd_sub (Dvd.dvd.mul_left i2 _) (Dvd.dvd.mul_left i1 _)
  exact_mod_cast i3

/-- A prime `p ≠ 3` dividing `q⁶ + q³ + 1` is `1` modulo `9` (`q` has order `9` modulo `p`). -/
theorem p_mod9 {p q : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hd : p ∣ q * q * q * q * q * q + q * q * q + 1) : p % 9 = 1 := by
  have := Fact.mk hp
  have h0 : (((q * q * q * q * q * q + q * q * q + 1 : ℕ)) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at h0
  have hx9 : (q : ZMod p) ^ 3 ^ (1 + 1) = 1 := by
    have e : (q : ZMod p) ^ 3 ^ (1 + 1) - 1 =
        ((q : ZMod p) * q * q - 1) * ((q : ZMod p) * q * q * q * q * q + q * q * q + 1) := by ring
    rw [h0, mul_zero, sub_eq_zero] at e
    exact e
  have hx3 : ¬ (q : ZMod p) ^ 3 ^ 1 = 1 := by
    intro h1
    have e : (q : ZMod p) ^ 3 ^ 1 = (q : ZMod p) * q * q := by ring
    rw [e] at h1
    have h2 : ((3 : ℕ) : ZMod p) = 0 := by
      push_cast
      have e2 : (q : ZMod p) * q * q * q * q * q = ((q : ZMod p) * q * q) * ((q : ZMod p) * q * q) := by
        ring
      rw [e2, h1] at h0
      linear_combination h0
    have : p ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).1 h2
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 this)
  have hx0 : (q : ZMod p) ≠ 0 := by
    intro h
    rw [h] at hx9
    simp at hx9
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hord : orderOf (q : ZMod p) = 3 ^ (1 + 1) := orderOf_eq_prime_pow hx3 hx9
  have hdvd : orderOf (q : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hx0
  rw [hord] at hdvd
  norm_num at hdvd
  have := hp.two_le
  omega

/-- A prime that is `1` modulo `9` is at least `19`. -/
theorem p19 {p : ℕ} (hp : p.Prime) (h9 : p % 9 = 1) : 19 ≤ p := by
  by_contra hc
  have hp2 := hp.two_le
  have : p = 10 := by omega
  rw [this] at hp
  norm_num at hp

/-- `3^a > 18 (a + 1)` for `a ≥ 8`. -/
theorem pow3_big : ∀ a, 8 ≤ a → 18 * (a + 1) < 3 ^ a := by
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

/-- `(q, r)` is not admissible, or `A B (r + 1) ∤ p^a q⁸ r T` (`Pa` stands for `p^a`). -/
def chk (p Pa A T q r : ℕ) : Bool :=
  q % 2 == 0 || r % 2 == 0 || q < 3 || r < 3 || q == r || q == p || r == p ||
    Pa * (q * q * q * q * q * q * q * q) * r * T % (A * B9 q * (r + 1)) != 0

/-- `p, q < T`: `A / gcd(A, q⁸ T)` is `r`, or it is `1` and then `r < T` or
`r = B / gcd(B, p^a T)`. -/
def okPQ (p Pa A T : ℕ) : Bool :=
  allOdd (fun q => if A / Nat.gcd A (q * q * q * q * q * q * q * q * T) == 1 then
      allOdd (fun r => chk p Pa A T q r) 3 (T / 2 - 1) &&
        chk p Pa A T q (B9 q / Nat.gcd (B9 q) (Pa * T))
    else chk p Pa A T q (A / Nat.gcd A (q * q * q * q * q * q * q * q * T))) 3 (T / 2 - 1)

/-- `q = y`, `r ∣ B`: `r = B / gcd(B, p^a T)`. -/
def okR (p Pa A T y : ℕ) : Bool := chk p Pa A T y (B9 y / Nat.gcd (B9 y) (Pa * T))

/-- `q > T`, `r ∣ B`: `M = A / gcd(A, T)` is `q^α` with `1 ≤ α ≤ 8`. -/
def okRoots (p Pa A T M : ℕ) : Bool :=
  allBelow (fun k => rootOK (k + 1) M (iroot (k + 1) M) &&
    (iroot (k + 1) M ^ (k + 1) != M || okR p Pa A T (iroot (k + 1) M))) 8

/-- One pair `(p, a)` with `p < T = 18 (a + 1)`: the loop over `q < T` unless `p^a ≥ T¹⁰` and
(`p ≢ 1 (mod 9)` or `p^a ≥ p T¹⁴`), and the roots unless `p^a ≥ 6561 p⁸ T⁹`. -/
def okAP (p a : ℕ) : Bool :=
  ((decide ((18 * (a + 1)) ^ 10 ≤ p ^ a) &&
      (p % 9 != 1 || decide (p * (18 * (a + 1)) ^ 14 ≤ p ^ a))) ||
    okPQ p (p ^ a) (gs p a) (18 * (a + 1))) &&
  (decide (6561 * p ^ 8 * (18 * (a + 1)) ^ 9 ≤ p ^ a) ||
    okRoots p (p ^ a) (gs p a) (18 * (a + 1)) (gs p a / Nat.gcd (gs p a) (18 * (a + 1))))

/-- The odd `p ∈ [x, x + 2n)`, for one `a`. -/
def okAr (a x n : ℕ) : Bool := allOdd (fun p => okAP p a) x n

/-- The odd `p < T = 18 (a + 1)`, for one `a`. -/
def okA (a : ℕ) : Bool := okAr a 3 (9 * (a + 1) - 1)

def okAll (a0 : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => okA a0 && okAll (a0 + 1) k

/-- `p > T > q`, `r ∣ A`: `p^j = B / gcd(B, T)` with `4 ≤ j ≤ 7` and `r = A / gcd(A, q⁸ T)`. -/
def ok8iP (a q p : ℕ) : Bool :=
  chk p (p ^ a) (gs p a) (18 * (a + 1)) q
    (gs p a / Nat.gcd (gs p a) (q * q * q * q * q * q * q * q * (18 * (a + 1))))

def ok8iM (a q M : ℕ) : Bool :=
  allBelow (fun k => rootOK (k + 4) M (iroot (k + 4) M) &&
    (iroot (k + 4) M ^ (k + 4) != M || ok8iP a q (iroot (k + 4) M))) 4

def ok8i (a : ℕ) : Bool :=
  allOdd (fun q => ok8iM a q (B9 q / Nat.gcd (B9 q) (18 * (a + 1)))) 3 (9 * (a + 1) - 1)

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
    (hd : A * B9 q * (r + 1) ∣ Pa * (q * q * q * q * q * q * q * q) * r * T)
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

/-- `M = q^(k+1)` (`k < 8`): `okR` ran for `q`. -/
theorem okRoots_k {p Pa A T M q k : ℕ} (h : okRoots p Pa A T M = true) (hk : k < 8)
    (hM : M = q ^ (k + 1)) : okR p Pa A T q = true := by
  have h1 := allBelow_spec h k hk
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h1
  obtain ⟨hr, h2⟩ := h1
  have hy : iroot (k + 1) M = q := rootOK_eq (by omega) hr hM.symm
  rw [hy] at h2
  rcases h2 with h2 | h2
  · exact absurd hM.symm h2
  · exact h2

/-- `M = y^(j+4)` (`j < 4`): `ok8iP` ran for `y`. -/
theorem ok8iM_spec {a q M y j : ℕ} (h : ok8iM a q M = true) (hj : j < 4)
    (hM : M = y ^ (j + 4)) : ok8iP a q y = true := by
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

theorem pow_big1 : ∀ M, 65 ≤ M → (18 * (M + 1)) ^ 10 ≤ 3 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : (18 * (M + 1 + 1)) ^ 10 ≤ 3 * (18 * (M + 1)) ^ 10 := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 65 := ⟨M - 65, by omega⟩
      ring_nf
      omega
    have e : 3 ^ (M + 1) = 3 * 3 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

/-- `p^a < T¹⁰` gives `a ≤ 64`. -/
theorem a_le1 {p a : ℕ} (hp3 : 3 ≤ p) (h : p ^ a < (18 * (a + 1)) ^ 10) : a ≤ 64 := by
  by_contra hc
  have h2 : 3 ^ a ≤ p ^ a := Nat.pow_le_pow_left hp3 a
  have h3 := pow_big1 a (by omega)
  omega

theorem pow_big2 : ∀ M, 31 ≤ M → (18 * (M + 2)) ^ 14 ≤ 19 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : (18 * (M + 1 + 2)) ^ 14 ≤ 19 * (18 * (M + 2)) ^ 14 := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 31 := ⟨M - 31, by omega⟩
      ring_nf
      omega
    have e : 19 ^ (M + 1) = 19 * 19 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

/-- `p ≥ 19` and `p^a < p T¹⁴` give `a ≤ 31`. -/
theorem a_le2 {p a : ℕ} (hp : 19 ≤ p) (h : p ^ a < p * (18 * (a + 1)) ^ 14) : a ≤ 31 := by
  by_contra hc
  obtain ⟨M, rfl⟩ : ∃ M, a = M + 1 := ⟨a - 1, by omega⟩
  have e1 : p ^ (M + 1) = p * p ^ M := by ring
  rw [e1, show M + 1 + 1 = M + 2 by ring] at h
  have h1 : p ^ M < (18 * (M + 2)) ^ 14 := Nat.lt_of_mul_lt_mul_left h
  have h2 : 19 ^ M ≤ p ^ M := Nat.pow_le_pow_left hp M
  have h3 := pow_big2 M (by omega)
  omega

theorem pow_big3 : ∀ M, 68 ≤ M → 6561 * (18 * (M + 9)) ^ 9 ≤ 3 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : 6561 * (18 * (M + 1 + 9)) ^ 9 ≤ 3 * (6561 * (18 * (M + 9)) ^ 9) := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 68 := ⟨M - 68, by omega⟩
      ring_nf
      omega
    have e : 3 ^ (M + 1) = 3 * 3 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

/-- `p^a < 6561 p⁸ T⁹` gives `a ≤ 75`. -/
theorem a_le3 {p a : ℕ} (hp3 : 3 ≤ p) (h : p ^ a < 6561 * p ^ 8 * (18 * (a + 1)) ^ 9) :
    a ≤ 75 := by
  by_contra hc
  obtain ⟨M, rfl⟩ : ∃ M, a = M + 8 := ⟨a - 8, by omega⟩
  rw [pow_add, show M + 8 + 1 = M + 9 by ring,
    show 6561 * p ^ 8 * (18 * (M + 9)) ^ 9 = p ^ 8 * (6561 * (18 * (M + 9)) ^ 9) by ring,
    mul_comm] at h
  have h1 : p ^ M < 6561 * (18 * (M + 9)) ^ 9 := Nat.lt_of_mul_lt_mul_left h
  have h2 : 3 ^ M ≤ p ^ M := Nat.pow_le_pow_left hp3 M
  have h3 := pow_big3 M (by omega)
  omega

/-! ### Running the search

Each `decide +kernel` checks its part in an auxiliary lemma at once, so the kernel runs the parts
one after another and its peak memory is that of one part. The kernel's work counts against the
heartbeats of the enclosing theorem, so the parts are spread over several theorems. -/

/-- `8 ≤ a ≤ 9`. -/
theorem srchA {a p : ℕ} (hlo : 8 ≤ a) (hhi : a ≤ 9) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 18 * (a + 1)) : okAP p a = true := by
  have c1 : okAr 8 3 34 = true := by decide +kernel
  have c2 : okAr 8 71 34 = true := by decide +kernel
  have c3 : okAr 8 139 12 = true := by decide +kernel
  have c4 : okAr 9 3 31 = true := by decide +kernel
  have c5 : okAr 9 65 31 = true := by decide +kernel
  have c6 : okAr 9 127 27 = true := by decide +kernel
  rcases Nat.lt_or_ge a 9 with h1 | h1
  · obtain rfl : a = 8 := by omega
    rcases Nat.lt_or_ge p 71 with g1 | g1
    · exact allOdd_spec c1 p hp3 (by omega) (by omega)
    rcases Nat.lt_or_ge p 139 with g2 | g2
    · exact allOdd_spec c2 p g1 (by omega) (by omega)
    exact allOdd_spec c3 p g2 (by omega) (by omega)
  obtain rfl : a = 9 := by omega
  rcases Nat.lt_or_ge p 65 with g4 | g4
  · exact allOdd_spec c4 p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge p 127 with g5 | g5
  · exact allOdd_spec c5 p g4 (by omega) (by omega)
  exact allOdd_spec c6 p g5 (by omega) (by omega)

/-- `10 ≤ a ≤ 10`. -/
theorem srchB {a p : ℕ} (hlo : 10 ≤ a) (hhi : a ≤ 10) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 18 * (a + 1)) : okAP p a = true := by
  have c1 : okAr 10 3 28 = true := by decide +kernel
  have c2 : okAr 10 59 28 = true := by decide +kernel
  have c3 : okAr 10 115 28 = true := by decide +kernel
  have c4 : okAr 10 171 14 = true := by decide +kernel
  obtain rfl : a = 10 := by omega
  rcases Nat.lt_or_ge p 59 with g1 | g1
  · exact allOdd_spec c1 p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge p 115 with g2 | g2
  · exact allOdd_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge p 171 with g3 | g3
  · exact allOdd_spec c3 p g2 (by omega) (by omega)
  exact allOdd_spec c4 p g3 (by omega) (by omega)

/-- `11 ≤ a ≤ 12`. -/
theorem srchC {a p : ℕ} (hlo : 11 ≤ a) (hhi : a ≤ 12) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 18 * (a + 1)) : okAP p a = true := by
  have c1 : okAr 11 3 26 = true := by decide +kernel
  have c2 : okAr 11 55 26 = true := by decide +kernel
  have c3 : okAr 11 107 55 = true := by decide +kernel
  have c4 : okAr 12 3 24 = true := by decide +kernel
  have c5 : okAr 12 51 38 = true := by decide +kernel
  have c6 : okAr 12 127 54 = true := by decide +kernel
  rcases Nat.lt_or_ge a 12 with h1 | h1
  · obtain rfl : a = 11 := by omega
    rcases Nat.lt_or_ge p 55 with g1 | g1
    · exact allOdd_spec c1 p hp3 (by omega) (by omega)
    rcases Nat.lt_or_ge p 107 with g2 | g2
    · exact allOdd_spec c2 p g1 (by omega) (by omega)
    exact allOdd_spec c3 p g2 (by omega) (by omega)
  obtain rfl : a = 12 := by omega
  rcases Nat.lt_or_ge p 51 with g4 | g4
  · exact allOdd_spec c4 p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge p 127 with g5 | g5
  · exact allOdd_spec c5 p g4 (by omega) (by omega)
  exact allOdd_spec c6 p g5 (by omega) (by omega)

/-- `13 ≤ a ≤ 14`. -/
theorem srchD {a p : ℕ} (hlo : 13 ≤ a) (hhi : a ≤ 14) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 18 * (a + 1)) : okAP p a = true := by
  have c1 : okAr 13 3 22 = true := by decide +kernel
  have c2 : okAr 13 47 76 = true := by decide +kernel
  have c3 : okAr 13 199 27 = true := by decide +kernel
  have c4 : okAr 14 3 21 = true := by decide +kernel
  have c5 : okAr 14 45 104 = true := by decide +kernel
  have c6 : okAr 14 253 9 = true := by decide +kernel
  rcases Nat.lt_or_ge a 14 with h1 | h1
  · obtain rfl : a = 13 := by omega
    rcases Nat.lt_or_ge p 47 with g1 | g1
    · exact allOdd_spec c1 p hp3 (by omega) (by omega)
    rcases Nat.lt_or_ge p 199 with g2 | g2
    · exact allOdd_spec c2 p g1 (by omega) (by omega)
    exact allOdd_spec c3 p g2 (by omega) (by omega)
  obtain rfl : a = 14 := by omega
  rcases Nat.lt_or_ge p 45 with g4 | g4
  · exact allOdd_spec c4 p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge p 253 with g5 | g5
  · exact allOdd_spec c5 p g4 (by omega) (by omega)
  exact allOdd_spec c6 p g5 (by omega) (by omega)

/-- `15 ≤ a ≤ 17`. -/
theorem srchE {a p : ℕ} (hlo : 15 ≤ a) (hhi : a ≤ 17) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 18 * (a + 1)) : okAP p a = true := by
  have c1 : okAr 15 3 19 = true := by decide +kernel
  have c2 : okAr 15 41 117 = true := by decide +kernel
  have c3 : okAr 15 275 7 = true := by decide +kernel
  have c4 : okAr 16 3 26 = true := by decide +kernel
  have c5 : okAr 16 55 126 = true := by decide +kernel
  have c6 : okAr 17 3 36 = true := by decide +kernel
  have c7 : okAr 17 75 125 = true := by decide +kernel
  rcases Nat.lt_or_ge a 16 with h1 | h1
  · obtain rfl : a = 15 := by omega
    rcases Nat.lt_or_ge p 41 with g1 | g1
    · exact allOdd_spec c1 p hp3 (by omega) (by omega)
    rcases Nat.lt_or_ge p 275 with g2 | g2
    · exact allOdd_spec c2 p g1 (by omega) (by omega)
    exact allOdd_spec c3 p g2 (by omega) (by omega)
  rcases Nat.lt_or_ge a 17 with h4 | h4
  · obtain rfl : a = 16 := by omega
    rcases Nat.lt_or_ge p 55 with g4 | g4
    · exact allOdd_spec c4 p hp3 (by omega) (by omega)
    exact allOdd_spec c5 p g4 (by omega) (by omega)
  obtain rfl : a = 17 := by omega
  rcases Nat.lt_or_ge p 75 with g6 | g6
  · exact allOdd_spec c6 p hp3 (by omega) (by omega)
  exact allOdd_spec c7 p g6 (by omega) (by omega)

/-- `18 ≤ a ≤ 22`. -/
theorem srchF {a p : ℕ} (hlo : 18 ≤ a) (hhi : a ≤ 22) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 18 * (a + 1)) : okAP p a = true := by
  have c1 : okAr 18 3 44 = true := by decide +kernel
  have c2 : okAr 18 91 126 = true := by decide +kernel
  have c3 : okAr 19 3 67 = true := by decide +kernel
  have c4 : okAr 19 137 112 = true := by decide +kernel
  have c5 : okAll 20 1 = true := by decide +kernel
  have c6 : okAll 21 1 = true := by decide +kernel
  have c7 : okAll 22 1 = true := by decide +kernel
  rcases Nat.lt_or_ge a 19 with h1 | h1
  · obtain rfl : a = 18 := by omega
    rcases Nat.lt_or_ge p 91 with g1 | g1
    · exact allOdd_spec c1 p hp3 (by omega) (by omega)
    exact allOdd_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge a 20 with h3 | h3
  · obtain rfl : a = 19 := by omega
    rcases Nat.lt_or_ge p 137 with g3 | g3
    · exact allOdd_spec c3 p hp3 (by omega) (by omega)
    exact allOdd_spec c4 p g3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 21 with h5 | h5
  · exact allOdd_spec (okAll_spec c5 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 22 with h6 | h6
  · exact allOdd_spec (okAll_spec c6 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c7 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- `23 ≤ a ≤ 31`. -/
theorem srchG {a p : ℕ} (hlo : 23 ≤ a) (hhi : a ≤ 31) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 18 * (a + 1)) : okAP p a = true := by
  have c1 : okAll 23 1 = true := by decide +kernel
  have c2 : okAll 24 1 = true := by decide +kernel
  have c3 : okAll 25 1 = true := by decide +kernel
  have c4 : okAll 26 2 = true := by decide +kernel
  have c5 : okAll 28 2 = true := by decide +kernel
  have c6 : okAll 30 2 = true := by decide +kernel
  rcases Nat.lt_or_ge a 24 with h1 | h1
  · exact allOdd_spec (okAll_spec c1 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 25 with h2 | h2
  · exact allOdd_spec (okAll_spec c2 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 26 with h3 | h3
  · exact allOdd_spec (okAll_spec c3 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 28 with h4 | h4
  · exact allOdd_spec (okAll_spec c4 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 30 with h5 | h5
  · exact allOdd_spec (okAll_spec c5 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c6 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- `32 ≤ a ≤ 53`. -/
theorem srchH {a p : ℕ} (hlo : 32 ≤ a) (hhi : a ≤ 53) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 18 * (a + 1)) : okAP p a = true := by
  have c1 : okAll 32 3 = true := by decide +kernel
  have c2 : okAll 35 3 = true := by decide +kernel
  have c3 : okAll 38 3 = true := by decide +kernel
  have c4 : okAll 41 4 = true := by decide +kernel
  have c5 : okAll 45 5 = true := by decide +kernel
  have c6 : okAll 50 4 = true := by decide +kernel
  rcases Nat.lt_or_ge a 35 with h1 | h1
  · exact allOdd_spec (okAll_spec c1 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 38 with h2 | h2
  · exact allOdd_spec (okAll_spec c2 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 41 with h3 | h3
  · exact allOdd_spec (okAll_spec c3 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 45 with h4 | h4
  · exact allOdd_spec (okAll_spec c4 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 50 with h5 | h5
  · exact allOdd_spec (okAll_spec c5 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c6 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- `54 ≤ a ≤ 75`. -/
theorem srchI {a p : ℕ} (hlo : 54 ≤ a) (hhi : a ≤ 75) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 18 * (a + 1)) : okAP p a = true := by
  have c1 : okAll 54 4 = true := by decide +kernel
  have c2 : okAll 58 4 = true := by decide +kernel
  have c3 : okAll 62 6 = true := by decide +kernel
  have c4 : okAll 68 8 = true := by decide +kernel
  rcases Nat.lt_or_ge a 58 with h1 | h1
  · exact allOdd_spec (okAll_spec c1 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 62 with h2 | h2
  · exact allOdd_spec (okAll_spec c2 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 68 with h3 | h3
  · exact allOdd_spec (okAll_spec c3 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c4 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- Every pair `(p, a)` with odd `p < T` and `8 ≤ a ≤ 75`. -/
theorem srch {a p : ℕ} (hlo : 8 ≤ a) (hhi : a ≤ 75) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 18 * (a + 1)) : okAP p a = true := by
  rcases Nat.lt_or_ge a 10 with h | h
  · exact srchA (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 11 with h | h
  · exact srchB (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 13 with h | h
  · exact srchC (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 15 with h | h
  · exact srchD (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 18 with h | h
  · exact srchE (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 23 with h | h
  · exact srchF (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 32 with h | h
  · exact srchG (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 54 with h | h
  · exact srchH (by omega) (by omega) hp3 hpo hpT
  exact srchI (by omega) (by omega) hp3 hpo hpT

theorem okPQ_of {p a : ℕ} (ha : 8 ≤ a) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 18 * (a + 1))
    (hb : p ^ a < (18 * (a + 1)) ^ 10 ∨
      (p % 9 = 1 ∧ 19 ≤ p ∧ p ^ a < p * (18 * (a + 1)) ^ 14)) :
    okPQ p (p ^ a) (gs p a) (18 * (a + 1)) = true := by
  have ha75 : a ≤ 75 := by
    rcases hb with hb | ⟨-, h19, hb⟩
    · have := a_le1 hp3 hb; omega
    · have := a_le2 h19 hb; omega
  have h := srch ha ha75 hp3 hpo hpT
  simp only [okAP, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne,
    ne_eq] at h
  rcases h.1 with ⟨h1, h2⟩ | h1
  · exfalso
    rcases hb with hb | ⟨h9, -, hb⟩
    · omega
    · rcases h2 with h2 | h2
      · exact h2 h9
      · omega
  · exact h1

theorem okRoots_of {p a : ℕ} (ha : 8 ≤ a) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 18 * (a + 1)) (hb : p ^ a < 6561 * p ^ 8 * (18 * (a + 1)) ^ 9) :
    okRoots p (p ^ a) (gs p a) (18 * (a + 1)) (gs p a / Nat.gcd (gs p a) (18 * (a + 1))) =
      true := by
  have h := srch ha (a_le3 hp3 hb) hp3 hpo hpT
  simp only [okAP, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.2 with h1 | h1
  · omega
  · exact h1

theorem ok8i_true {a : ℕ} (h8 : 8 ≤ a) (h15 : a ≤ 15) : ok8i a = true := by
  have c1 : (ok8i 8 && ok8i 9 && ok8i 10 && ok8i 11) = true := by decide +kernel
  have c2 : (ok8i 12 && ok8i 13 && ok8i 14 && ok8i 15) = true := by decide +kernel
  simp only [Bool.and_eq_true] at c1 c2
  interval_cases a
  · exact c1.1.1.1
  · exact c1.1.1.2
  · exact c1.1.2
  · exact c1.2
  · exact c2.1.1.1
  · exact c2.1.1.2
  · exact c2.1.2
  · exact c2.2

/-- `a = 8`, `p > T = 162 > q`, `r ∣ B`: `σ(p⁸) ∤ 162 q⁸` for odd `p ∈ [163, 303]`. -/
theorem ok8ii_true {p : ℕ} (h1 : 163 ≤ p) (h2 : p ≤ 303) (hpo : p % 2 = 1) :
    allOdd (fun q => q * q * q * q * q * q * q * q * 162 % gs p 8 != 0) 3 80 = true := by
  have c1 : allOdd (fun p => allOdd (fun q => q * q * q * q * q * q * q * q * 162 % gs p 8 != 0)
    3 80) 163 36 = true := by decide +kernel
  have c2 : allOdd (fun p => allOdd (fun q => q * q * q * q * q * q * q * q * 162 % gs p 8 != 0)
    3 80) 235 35 = true := by decide +kernel
  rcases Nat.lt_or_ge p 235 with h | h
  · exact allOdd_spec c1 p h1 (by omega) (by omega)
  · exact allOdd_spec c2 p h (by omega) (by omega)

/-! ## The setting: `A B C H = p^a q⁸ r T` -/

/-- `x ⊥ n` gives `x⁸ ⊥ n`. -/
theorem cop8 {x n : ℕ} (h : Nat.Coprime x n) : Nat.Coprime (x * x * x * x * x * x * x * x) n :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left h h) h) h) h) h) h) h

/-- `n ⊥ x` gives `n ⊥ x⁸`. -/
theorem cop8r {x n : ℕ} (h : Nat.Coprime n x) : Nat.Coprime n (x * x * x * x * x * x * x * x) :=
  Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
    (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right h h) h) h) h) h) h) h

/-- `50 A < 51 P` when `(x - 1) A + 1 = x P` and `x ≥ 51`. -/
theorem abund_le {x A P : ℕ} (hx : 51 ≤ x) (g : (x - 1) * A + 1 = x * P) : 50 * A < 51 * P := by
  obtain ⟨s, rfl⟩ : ∃ s, x = s + 1 := ⟨x - 1, by omega⟩
  rw [Nat.add_sub_cancel] at g
  by_contra hc
  have hc := not_lt.1 hc
  have h1 := Nat.mul_le_mul_left s hc
  have h2 : 50 * P ≤ s * P := Nat.mul_le_mul_right P (by omega)
  nlinarith

/-- `p^a q⁸ r` (odd, distinct primes, `a ≥ 8`) with `A B (r + 1) H = p^a q⁸ r T`. -/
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
  ha : 8 ≤ a
  hT : T = 18 * (a + 1)
  hA : A = gs p a
  hN : p ^ a * (q * q * q * q * q * q * q * q) * r * T = A * B9 q * (r + 1) * H

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

theorem p3 : 3 ≤ p := by have := c.hp.two_le; have := c.hpo; omega
theorem q3 : 3 ≤ q := by have := c.hq.two_le; have := c.hqo; omega
theorem r3 : 3 ≤ r := by have := c.hr.two_le; have := c.hro; omega
theorem T162 : 162 ≤ T := by have := c.ha; rw [c.hT]; omega
theorem Tev : T % 2 = 0 := by rw [c.hT]; omega
theorem Tpos : 0 < T := by have := c.T162; omega

theorem geom : (p - 1) * A + 1 = p ^ (a + 1) := by
  rw [c.hA]; exact gs_geom p (by have := c.p3; omega) a
theorem geom' : (p - 1) * A + 1 = p * p ^ a := by rw [c.geom, pow_succ, mul_comm]
theorem Alt : p ^ a < A := by rw [c.hA]; exact pow_lt_gs p a (by have := c.ha; omega)
theorem Apos : 0 < A := lt_of_le_of_lt (Nat.zero_le _) c.Alt
theorem pA : Nat.Coprime p A := by rw [c.hA]; exact (gs_coprime p a).symm
theorem paA : Nat.Coprime (p ^ a) A := Nat.Coprime.pow_left a c.pA

omit c in
theorem q8B : Nat.Coprime (q * q * q * q * q * q * q * q) (B9 q) := cop8 (B9_cop q).symm
omit c in
theorem rC : Nat.Coprime r (r + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right r)

theorem E1 : p ^ a ∣ B9 q * (r + 1) * H := by
  refine c.paA.dvd_of_dvd_mul_left
    (⟨q * q * q * q * q * q * q * q * r * T, ?_⟩ : p ^ a ∣ A * (B9 q * (r + 1) * H))
  rw [show A * (B9 q * (r + 1) * H) = A * B9 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem E2 : q * q * q * q * q * q * q * q ∣ A * (r + 1) * H := by
  refine q8B.dvd_of_dvd_mul_left
    (⟨p ^ a * r * T, ?_⟩ : q * q * q * q * q * q * q * q ∣ B9 q * (A * (r + 1) * H))
  rw [show B9 q * (A * (r + 1) * H) = A * B9 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem E3 : r ∣ A * B9 q * H := by
  refine rC.dvd_of_dvd_mul_left
    (⟨p ^ a * (q * q * q * q * q * q * q * q) * T, ?_⟩ : r ∣ (r + 1) * (A * B9 q * H))
  rw [show (r + 1) * (A * B9 q * H) = A * B9 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem D1 : A ∣ r * (q * q * q * q * q * q * q * q * T) := by
  refine c.paA.symm.dvd_of_dvd_mul_left
    (⟨B9 q * (r + 1) * H, ?_⟩ : A ∣ p ^ a * (r * (q * q * q * q * q * q * q * q * T)))
  rw [show p ^ a * (r * (q * q * q * q * q * q * q * q * T)) = p ^ a * (q * q * q * q * q * q * q * q) * r * T by
    ring, c.hN]
  ring

theorem D2 : B9 q ∣ r * (p ^ a * T) := by
  refine q8B.symm.dvd_of_dvd_mul_left
    (⟨A * (r + 1) * H, ?_⟩ : B9 q ∣ q * q * q * q * q * q * q * q * (r * (p ^ a * T)))
  rw [show q * q * q * q * q * q * q * q * (r * (p ^ a * T)) = p ^ a * (q * q * q * q * q * q * q * q) * r * T by
    ring, c.hN]
  ring

theorem Hpos : 0 < H := by
  rcases Nat.eq_zero_or_pos H with h | h
  · exfalso
    have e := c.hN
    rw [h, mul_zero] at e
    have : 0 < p ^ a * (q * q * q * q * q * q * q * q) * r * T := by
      have := c.hp.pos; have := c.hq.pos; have := c.hr.pos; have := c.Tpos; positivity
    omega
  · exact h

theorem HT : H < T := by
  by_contra hc
  have hc := not_lt.1 hc
  have h1 : p ^ a * (q * q * q * q * q * q * q * q) * r < A * B9 q * (r + 1) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' c.Alt (B9_gt q)) (by omega)
  have h2 := Nat.mul_lt_mul_of_pos_right h1 c.Tpos
  have h3 : A * B9 q * (r + 1) * T ≤ A * B9 q * (r + 1) * H := Nat.mul_le_mul_left _ hc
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

/-- A prime `t > T`, `t ≠ q`, is prime to `q⁸ T`. -/
theorem cop_qT {t : ℕ} (ht : t.Prime) (htq : t ≠ q) (htT : T < t) :
    Nat.Coprime t (q * q * q * q * q * q * q * q * T) :=
  Nat.Coprime.mul_right (cop8r ((Nat.coprime_primes ht c.hq).2 htq)) (c.bigT ht htT)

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
theorem rAB (hrT : T < r) : r ∣ A ∨ r ∣ B9 q :=
  (Nat.Prime.dvd_mul c.hr).1 ((c.bigH c.hr hrT).dvd_of_dvd_mul_right c.E3)

/-- A prime `r > T` does not divide both `A` and `B`. -/
theorem not_both (hrT : T < r) (h1 : r ∣ A) (h2 : r ∣ B9 q) : False := by
  have h3 : r * r ∣ A * B9 q * (r + 1) * H :=
    Dvd.dvd.mul_right (Dvd.dvd.mul_right (Nat.mul_dvd_mul h1 h2) _) _
  rw [← c.hN, show p ^ a * (q * q * q * q * q * q * q * q) * r * T =
    r * (p ^ a * (q * q * q * q * q * q * q * q) * T) by ring] at h3
  have h5 : r ∣ p ^ a * (q * q * q * q * q * q * q * q) * T := Nat.dvd_of_mul_dvd_mul_left c.hr.pos h3
  have hc : Nat.Coprime r (p ^ a * (q * q * q * q * q * q * q * q) * T) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right a ((Nat.coprime_primes c.hr c.hp).2 c.hpr.symm))
      (cop8r ((Nat.coprime_primes c.hr c.hq).2 c.hqr.symm))) (c.bigT c.hr hrT)
  exact c.hr.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc h5)

/-- `r ∣ A`: `A = r A₁` with `A₁ ∣ q⁸ T`. -/
theorem rA_split (hrA : r ∣ A) :
    ∃ A1, A = r * A1 ∧ A1 ∣ q * q * q * q * q * q * q * q * T ∧ 1 ≤ A1 := by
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
theorem E1g : p ^ a ∣ Nat.gcd (p ^ a) (B9 q) * Nat.gcd (p ^ a) (r + 1) * H := dvd_gcd_gcd c.E1

/-- `r ∣ A`: `p^a ≤ p G² H²` with `G = gcd(p^a, B)`, from `p^a ∣ G D H` and `D² ≤ p^(a+1)`. -/
theorem pa_le_G (hrA : r ∣ A) :
    p ^ a ≤ p * (Nat.gcd (p ^ a) (B9 q) * Nat.gcd (p ^ a) (B9 q)) * (H * H) := by
  obtain ⟨A1, hA1, -, h1⟩ := c.rA_split hrA
  obtain ⟨-, hD2⟩ := c.rA_D hA1 h1
  obtain ⟨G, hG⟩ : ∃ G, G = Nat.gcd (p ^ a) (B9 q) := ⟨_, rfl⟩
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

/-- `q > T` and `q ∤ r + 1`: `A = q⁸ u` with `u ∣ r T`. -/
theorem qA_split (hqT : T < q) (hqC : ¬ q ∣ r + 1) :
    ∃ u, A = q * q * q * q * q * q * q * q * u ∧ u ∣ r * T ∧ 1 ≤ u := by
  have hc : Nat.Coprime (q * q * q * q * q * q * q * q) ((r + 1) * H) :=
    cop8 (Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd c.hq).2 hqC) (c.bigH c.hq hqT))
  have h := c.E2
  rw [show A * (r + 1) * H = A * ((r + 1) * H) by ring] at h
  obtain ⟨u, hu⟩ := hc.dvd_of_dvd_mul_right h
  refine ⟨u, hu, ?_, ?_⟩
  · have h2 := c.D1
    rw [hu, show r * (q * q * q * q * q * q * q * q * T) = q * q * q * q * q * q * q * q * (r * T) by ring] at h2
    exact Nat.dvd_of_mul_dvd_mul_left (by have := c.hq.pos; positivity) h2
  · rcases Nat.eq_zero_or_pos u with h0 | h0
    · have := c.Apos; rw [hu, h0, mul_zero] at this; omega
    · exact h0

/-- `A = q⁸ u`: `gcd(B, p^a) ∣ q + (p - 1) u`. -/
theorem qA_G {u : ℕ} (hu : A = q * q * q * q * q * q * q * q * u) :
    Nat.gcd (B9 q) (p ^ a) ∣ q + (p - 1) * u := by
  apply oct_cong (Nat.gcd_dvd_left _ _)
  have h1 : Nat.gcd (B9 q) (p ^ a) ∣ p ^ (a + 1) :=
    (Nat.gcd_dvd_right _ _).trans (pow_dvd_pow p (Nat.le_succ a))
  rw [← c.geom, hu] at h1
  rw [show (p - 1) * u * (q * q * q * q * q * q * q * q) + 1 =
    (p - 1) * (q * q * q * q * q * q * q * q * u) + 1 by ring]
  exact h1

/-- `r ∤ A`: `A ∣ q⁸ T`. -/
theorem A_dvd (hrA : ¬ r ∣ A) : A ∣ q * q * q * q * q * q * q * q * T :=
  ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrA).symm.dvd_of_dvd_mul_left c.D1

/-- `r ∤ B`: `B ∣ p^a T`. -/
theorem B_dvd (hrB : ¬ r ∣ B9 q) : B9 q ∣ p ^ a * T :=
  ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrB).symm.dvd_of_dvd_mul_left c.D2

theorem okPQ' (hpT : p < T)
    (hb : p ^ a < T ^ 10 ∨ (p % 9 = 1 ∧ 19 ≤ p ∧ p ^ a < p * T ^ 14)) :
    okPQ p (p ^ a) A T = true := by
  have h := okPQ_of c.ha c.p3 c.hpo (by rw [← c.hT]; exact hpT) (by rw [← c.hT]; exact hb)
  rw [← c.hT, ← c.hA] at h
  exact h

theorem okRoots' (hpT : p < T) (hb : p ^ a < 6561 * p ^ 8 * T ^ 9) :
    okRoots p (p ^ a) A T (A / Nat.gcd A T) = true := by
  have h := okRoots_of c.ha c.p3 c.hpo (by rw [← c.hT]; exact hpT) (by rw [← c.hT]; exact hb)
  rw [← c.hT, ← c.hA] at h
  exact h

end Ctx

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

/-! ### `p > T` -/

/-- `p > T > r`: `p^a ∣ B`. -/
theorem pa_dvd_B (hpT : T < p) (hrT : r < T) : p ^ a ∣ B9 q := by
  have hCT : r + 1 ≤ T := by have := c.Tev; have := c.hro; omega
  have hc : Nat.Coprime (p ^ a) ((r + 1) * H) :=
    Nat.Coprime.pow_left a (Nat.Coprime.mul_right (bigle c.hp hpT (by omega) hCT)
      (c.bigH c.hp hpT))
  have h := c.E1
  rw [show B9 q * (r + 1) * H = B9 q * ((r + 1) * H) by ring] at h
  exact hc.dvd_of_dvd_mul_right h

/-- `q < T`: `B < T⁸`. -/
theorem B_lt_T8 (hqT : q < T) : B9 q < T ^ 8 := by
  have h2 := B9_lt (q := q) (by have := c.q3; omega)
  have hq1 : q + 1 ≤ T := by have := c.Tev; have := c.hqo; omega
  have h3 : (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) ≤
      T ^ 8 := by
    calc (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) =
          (q + 1) ^ 8 := by ring
      _ ≤ T ^ 8 := Nat.pow_le_pow_left hq1 8
  omega

/-- `p > T`, `q, r < T`: `p^a ∣ B < T⁸ < p⁸`. -/
theorem cfg_bss (hpT : T < p) (hqT : q < T) (hrT : r < T) : False := by
  have h1 := Nat.le_of_dvd (B9_pos q) (c.pa_dvd_B hpT hrT)
  have h2 := c.B_lt_T8 hqT
  have h3 : T ^ 8 < p ^ 8 := Nat.pow_lt_pow_left hpT (by norm_num)
  have h4 : p ^ 8 ≤ p ^ a := Nat.pow_le_pow_right c.hp.pos c.ha
  omega

/-- `p, q > T > r`: `A = q⁸ u`, `B = p^a v`, and `50 A < 51 p^a`, `50 B < 51 q⁸`. -/
theorem cfg_bbs (hpT : T < p) (hqT : T < q) (hrT : r < T) : False := by
  have hCT : r + 1 ≤ T := by have := c.Tev; have := c.hro; omega
  have hqC : ¬ q ∣ r + 1 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  obtain ⟨u, hu, -, hu1⟩ := c.qA_split hqT hqC
  obtain ⟨v, hv⟩ := c.pa_dvd_B hpT hrT
  have hv1 : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · have := B9_pos q; rw [hv, h, mul_zero] at this; omega
    · exact h
  have hp51 : 51 ≤ p := by have := c.T162; omega
  have hq51 : 51 ≤ q := by have := c.T162; omega
  have hA := abund_le hp51 c.geom'
  have hB := abund_le hq51
    (show (q - 1) * B9 q + 1 = q * (q * q * q * q * q * q * q * q) by rw [B9_geom (by omega)]; ring)
  rw [hu] at hA
  rw [hv] at hB
  have e2 : p ^ a * 1 ≤ p ^ a * v := Nat.mul_le_mul_left _ hv1
  rcases Nat.lt_or_ge u 2 with hu2 | hu2
  · rcases Nat.lt_or_ge v 2 with hv2 | hv2
    · obtain rfl : u = 1 := by omega
      obtain rfl : v = 1 := by omega
      have h1 := c.Alt
      have h2 := B9_gt q
      rw [hu] at h1
      rw [hv] at h2
      omega
    · have e3 : p ^ a * 2 ≤ p ^ a * v := Nat.mul_le_mul_left _ hv2
      have e1 : q * q * q * q * q * q * q * q * 1 ≤ q * q * q * q * q * q * q * q * u :=
        Nat.mul_le_mul_left _ (by omega)
      omega
  · have e3 : q * q * q * q * q * q * q * q * 2 ≤ q * q * q * q * q * q * q * q * u := Nat.mul_le_mul_left _ hu2
    omega

/-- `p, q, r > T`: `H ∣ T`, so `σ(n) ≥ 2 n`, against `σ(n) / n < (51/50)² (52/51)`. -/
theorem cfg_bbb (hpT : T < p) (hqT : T < q) (hrT : T < r) : False := by
  have hcop : Nat.Coprime H (p ^ a * (q * q * q * q * q * q * q * q) * r) :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left a (c.bigH c.hp hpT))
      (cop8 (c.bigH c.hq hqT))) (c.bigH c.hr hrT)).symm
  have hHT : H ∣ T := hcop.dvd_of_dvd_mul_left ⟨A * B9 q * (r + 1), by rw [c.hN]; ring⟩
  obtain ⟨k, hk⟩ := hHT
  have hk2 : 2 ≤ k := by
    have h1 := c.HT
    have h2 := c.Tpos
    by_contra h
    interval_cases k <;> omega
  have hXY : A * B9 q * (r + 1) = p ^ a * (q * q * q * q * q * q * q * q) * r * k := by
    have e := c.hN
    rw [hk] at e
    have e2 : (p ^ a * (q * q * q * q * q * q * q * q) * r * k) * H = (A * B9 q * (r + 1)) * H := by
      rw [← e]; ring
    exact (Nat.eq_of_mul_eq_mul_right c.Hpos e2).symm
  have hp51 : 51 ≤ p := by have := c.T162; omega
  have hq51 : 51 ≤ q := by have := c.T162; omega
  have hr51 : 51 ≤ r := by have := c.T162; omega
  have hA := abund_le hp51 c.geom'
  have hB := abund_le hq51
    (show (q - 1) * B9 q + 1 = q * (q * q * q * q * q * q * q * q) by rw [B9_geom (by omega)]; ring)
  have hC : 51 * (r + 1) ≤ 52 * r := by omega
  have key : 127500 * (A * B9 q * (r + 1)) <
      135252 * (p ^ a * (q * q * q * q * q * q * q * q) * r) := by
    calc 127500 * (A * B9 q * (r + 1)) = (50 * A) * (50 * B9 q) * (51 * (r + 1)) := by ring
      _ ≤ (50 * A) * (50 * B9 q) * (52 * r) := Nat.mul_le_mul_left _ hC
      _ < (51 * p ^ a) * (51 * (q * q * q * q * q * q * q * q)) * (52 * r) :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' hA hB) (by omega)
      _ = 135252 * (p ^ a * (q * q * q * q * q * q * q * q) * r) := by ring
  rw [hXY] at key
  have e3 : p ^ a * (q * q * q * q * q * q * q * q) * r * 2 ≤ p ^ a * (q * q * q * q * q * q * q * q) * r * k :=
    Nat.mul_le_mul_left _ hk2
  omega

/-- `p > T > q`, `r > T`, `r ∣ A`: `gcd(p^a, B) ∈ {p⁴, p⁵, p⁶, p⁷}` equals `B / gcd(B, T)` and
`a ≤ 15`; the kernel search `ok8i` finishes. -/
theorem bsb_rA (hpT : T < p) (hqT : q < T) (hrT : T < r) (hrA : r ∣ A) : False := by
  have hrB : ¬ r ∣ B9 q := fun h => c.not_both hrT hrA h
  have hBd := c.B_dvd hrB
  obtain ⟨A1, hA1, -, h1⟩ := c.rA_split hrA
  obtain ⟨-, hD2⟩ := c.rA_D hA1 h1
  have hPGD : p ^ a ∣ Nat.gcd (p ^ a) (B9 q) * Nat.gcd (p ^ a) (r + 1) :=
    (Nat.Coprime.pow_left a (c.bigH c.hp hpT)).dvd_of_dvd_mul_right c.E1g
  have hG8 : Nat.gcd (p ^ a) (B9 q) < p ^ 8 := by
    have h1 : Nat.gcd (p ^ a) (B9 q) ≤ B9 q := Nat.le_of_dvd (B9_pos q) (Nat.gcd_dvd_right _ _)
    have h2 := c.B_lt_T8 hqT
    have h3 : T ^ 8 < p ^ 8 := Nat.pow_lt_pow_left hpT (by norm_num)
    omega
  obtain ⟨j, -, hGj⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_left (p ^ a) (B9 q))
  obtain ⟨i, -, hDi⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_left (p ^ a) (r + 1))
  have hj7 : j ≤ 7 := by
    by_contra h
    have : p ^ 8 ≤ p ^ j := Nat.pow_le_pow_right c.hp.pos (by omega)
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
  have ha15 : a ≤ 15 := by omega
  have hj4 : 4 ≤ j := by have := c.ha; omega
  have hBG : B9 q / Nat.gcd (B9 q) T = p ^ j := by
    have hcopT : Nat.Coprime (p ^ a) T := Nat.Coprime.pow_left a (c.bigT c.hp hpT)
    have e1 : Nat.gcd (B9 q) (p ^ a * T) = Nat.gcd (B9 q) (p ^ a) * Nat.gcd (B9 q) T :=
      Nat.Coprime.gcd_mul (B9 q) hcopT
    rw [Nat.gcd_eq_left hBd] at e1
    have hgT : 0 < Nat.gcd (B9 q) T := Nat.gcd_pos_of_pos_left _ (B9_pos q)
    rw [← hGj, Nat.gcd_comm (p ^ a) (B9 q)]
    calc B9 q / Nat.gcd (B9 q) T =
          Nat.gcd (B9 q) (p ^ a) * Nat.gcd (B9 q) T / Nat.gcd (B9 q) T := by rw [← e1]
      _ = Nat.gcd (B9 q) (p ^ a) := Nat.mul_div_cancel _ hgT
  have hr : A / Nat.gcd A (q * q * q * q * q * q * q * q * T) = r :=
    strip c.hr.pos hrA c.D1 (c.cop_qT c.hr c.hqr.symm hrT) c.Apos
  have hs : ok8iM a q (B9 q / Nat.gcd (B9 q) (18 * (a + 1))) = true :=
    allOdd_spec (ok8i_true c.ha ha15) q c.q3 (by have := c.hT; omega) (by have := c.hqo; omega)
  rw [← c.hT, hBG] at hs
  have hP : ok8iP a q p = true → False := by
    intro h
    simp only [ok8iP] at h
    rw [← c.hT, ← c.hA, hr] at h
    exact c.chkF h
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 4 := ⟨j - 4, by omega⟩
  exact hP (ok8iM_spec hs (by omega) rfl)

/-- `p > T > q`, `r > T`, `r ∣ B`: `A ∣ q⁸ T < T⁹` forces `a = 8` and `p ≤ 303`, and
`σ(p⁸) ∤ 162 q⁸` (kernel search `ok8ii_true`). -/
theorem bsb_rB (hpT : T < p) (hqT : q < T) (hrA : ¬ r ∣ A) : False := by
  have hAd := c.A_dvd hrA
  have hA_le : A ≤ q * q * q * q * q * q * q * q * T :=
    Nat.le_of_dvd (by have := c.q3; have := c.Tpos; positivity) hAd
  have hq8 : q * q * q * q * q * q * q * q * T < T ^ 9 := by
    calc q * q * q * q * q * q * q * q * T = q ^ 8 * T := by ring
      _ < T ^ 8 * T := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hqT (by norm_num)) c.Tpos
      _ = T ^ 9 := by ring
  have hAlt := c.Alt
  have ha8 : a = 8 := by
    by_contra h
    have h1 : p ^ 9 ≤ p ^ a := Nat.pow_le_pow_right c.hp.pos (by have := c.ha; omega)
    have h2 : T ^ 9 < p ^ 9 := Nat.pow_lt_pow_left hpT (by norm_num)
    omega
  have hT162 : T = 162 := by rw [c.hT, ha8]
  have hp303 : p ≤ 303 := by
    by_contra h
    have hp305 : 305 ≤ p := by have := c.hpo; omega
    have h1 : 74885669139562890625 ≤ p ^ 8 := by
      have := Nat.pow_le_pow_left hp305 8
      norm_num at this
      exact this
    rw [ha8] at hAlt
    have hq161 : q ≤ 161 := by omega
    have h3 : q * q * q * q * q * q * q * q ≤ 161 * 161 * 161 * 161 * 161 * 161 * 161 * 161 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul hq161 hq161) hq161) hq161) hq161) hq161) hq161) hq161
    rw [hT162] at hA_le
    omega
  have hs := ok8ii_true (p := p) (by omega) hp303 c.hpo
  have hs2 := allOdd_spec hs q c.q3 (by omega) (by have := c.hqo; omega)
  simp only [bne_iff_ne, ne_eq] at hs2
  apply hs2
  rw [show gs p 8 = A by rw [c.hA, ha8], show (162 : ℕ) = T by rw [hT162]]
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

/-! ### `p < T` -/

/-- `p, q < T`: `p^a < T¹⁰`, or `p ≡ 1 (mod 9)` and `p^a < p T¹⁴`. In the case `r ∣ A`,
`p^a ≤ p G² H²` with `G = gcd(p^a, B)`: `G = 1` when `p ∤ B`, `G ≤ 9` when `p = 3` (`27 ∤ B`),
`G ∣ q² + q + 1 < T²` when `p ∤ q⁶ + q³ + 1`, and otherwise `p ≡ 1 (mod 9)` and
`G ∣ q⁶ + q³ + 1 < T⁶` (`F39`). -/
theorem pq_bound (hpT : p < T) (hqT : q < T) :
    p ^ a < T ^ 10 ∨ (p % 9 = 1 ∧ 19 ≤ p ∧ p ^ a < p * T ^ 14) := by
  have hT0 := c.Tpos
  have hT162 := c.T162
  have hq8 : q * q * q * q * q * q * q * q ≤ T ^ 8 := by
    calc q * q * q * q * q * q * q * q = q ^ 8 := by ring
      _ ≤ T ^ 8 := Nat.pow_le_pow_left hqT.le 8
  have hq8T : q * q * q * q * q * q * q * q * T ≤ T ^ 9 := by
    calc q * q * q * q * q * q * q * q * T ≤ T ^ 8 * T := Nat.mul_le_mul_right T hq8
      _ = T ^ 9 := by ring
  have hT910 : T ^ 9 < T ^ 10 := Nat.pow_lt_pow_right (by omega) (by norm_num)
  have hH := c.HT
  rcases c.ne_T c.hro with hrT | hrT
  · -- `r < T`: `A ∣ r q⁸ T`
    left
    have h1 : A ≤ r * (q * q * q * q * q * q * q * q * T) :=
      Nat.le_of_dvd (by have := c.hr.pos; have := c.q3; positivity) c.D1
    have h2 : r * (q * q * q * q * q * q * q * q * T) ≤ T * T ^ 9 := Nat.mul_le_mul hrT.le hq8T
    have h3 : T * T ^ 9 = T ^ 10 := by ring
    have h4 := c.Alt
    omega
  rcases c.rAB hrT with hrA | hrB
  · -- `r ∣ A`: `p^a ≤ p G² H²`
    have h := c.pa_le_G hrA
    have hHH : H * H < T * T := Nat.mul_lt_mul'' hH hH
    have hfac := B9_fac q
    have hq1 : q + 1 ≤ T := by have := c.Tev; have := c.hqo; omega
    have hq0 : 0 < q := by have := c.q3; omega
    by_cases hpB : p ∣ B9 q
    · by_cases hp3 : p = 3
      · left
        have hG9 : Nat.gcd (p ^ a) (B9 q) ≤ 9 := by
          obtain ⟨j, -, hGj⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_left (p ^ a) (B9 q))
          have hj2 : j ≤ 2 := by
            by_contra hj
            apply B9_not27 q
            have h27 : 27 ∣ Nat.gcd (p ^ a) (B9 q) := by
              rw [hGj, hp3, show (27 : ℕ) = 3 ^ 3 by norm_num]
              exact pow_dvd_pow 3 (by omega)
            exact h27.trans (Nat.gcd_dvd_right _ _)
          rw [hGj, hp3]
          calc 3 ^ j ≤ 3 ^ 2 := Nat.pow_le_pow_right (by norm_num) hj2
            _ = 9 := by norm_num
        have hGG := Nat.mul_le_mul hG9 hG9
        have hT8 : 243 < T ^ 8 := by
          have := Nat.pow_le_pow_left c.T162 8
          norm_num at this
          omega
        calc p ^ a ≤ p * (Nat.gcd (p ^ a) (B9 q) * Nat.gcd (p ^ a) (B9 q)) * (H * H) := h
          _ ≤ 3 * (9 * 9) * (T * T) :=
              Nat.mul_le_mul (Nat.mul_le_mul (le_of_eq hp3) hGG) hHH.le
          _ = 243 * (T * T) := by ring
          _ < T ^ 8 * (T * T) := Nat.mul_lt_mul_of_pos_right hT8 (Nat.mul_pos hT0 hT0)
          _ = T ^ 10 := by ring
      · by_cases hp9 : p ∣ q * q * q * q * q * q + q * q * q + 1
        · right
          have h9 := p_mod9 c.hp hp3 hp9
          refine ⟨h9, p19 c.hp h9, ?_⟩
          have hp3' : ¬ p ∣ q * q + q + 1 := fun h' => hp3 (F39 c.hp h' hp9)
          have hG : Nat.gcd (p ^ a) (B9 q) ∣ q * q * q * q * q * q + q * q * q + 1 := by
            have hc : Nat.Coprime (Nat.gcd (p ^ a) (B9 q)) (q * q + q + 1) :=
              Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _)
                (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hp3'))
            have hd : Nat.gcd (p ^ a) (B9 q) ∣ (q * q + q + 1) * (q * q * q * q * q * q + q * q * q + 1) :=
              (Nat.gcd_dvd_right (p ^ a) (B9 q)).trans (dvd_of_eq hfac)
            exact hc.dvd_of_dvd_mul_left hd
          have hGle : Nat.gcd (p ^ a) (B9 q) < T ^ 6 := by
            have e1 := Nat.le_of_dvd (by positivity) hG
            have f1 : (q + 1) ^ 6 ≤ T ^ 6 := Nat.pow_le_pow_left hq1 6
            have f2 : (q + 1) ^ 6 = q * q * q * q * q * q + 6 * (q * q * q * q * q) +
                15 * (q * q * q * q) + 20 * (q * q * q) + 15 * (q * q) + 6 * q + 1 := by ring
            omega
          have hGG : Nat.gcd (p ^ a) (B9 q) * Nat.gcd (p ^ a) (B9 q) < T ^ 6 * T ^ 6 :=
            Nat.mul_lt_mul'' hGle hGle
          calc p ^ a ≤ p * (Nat.gcd (p ^ a) (B9 q) * Nat.gcd (p ^ a) (B9 q)) * (H * H) := h
            _ ≤ p * (T ^ 6 * T ^ 6) * (H * H) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hGG.le)
            _ < p * (T ^ 6 * T ^ 6) * (T * T) :=
                Nat.mul_lt_mul_of_pos_left hHH
                  (Nat.mul_pos c.hp.pos (Nat.mul_pos (pow_pos hT0 6) (pow_pos hT0 6)))
            _ = p * T ^ 14 := by ring
        · left
          have hG : Nat.gcd (p ^ a) (B9 q) ∣ q * q + q + 1 := by
            have hc : Nat.Coprime (Nat.gcd (p ^ a) (B9 q)) (q * q * q * q * q * q + q * q * q + 1) :=
              Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _)
                (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hp9))
            have hd : Nat.gcd (p ^ a) (B9 q) ∣ (q * q * q * q * q * q + q * q * q + 1) * (q * q + q + 1) :=
              (Nat.gcd_dvd_right (p ^ a) (B9 q)).trans (dvd_of_eq (by rw [hfac]; ring))
            exact hc.dvd_of_dvd_mul_left hd
          have hGle : Nat.gcd (p ^ a) (B9 q) < T * T := by
            have e1 := Nat.le_of_dvd (by positivity) hG
            have f1 : (q + 1) * (q + 1) ≤ T * T := Nat.mul_le_mul hq1 hq1
            have f2 : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by ring
            omega
          have hGG : Nat.gcd (p ^ a) (B9 q) * Nat.gcd (p ^ a) (B9 q) ≤ (T * T) * (T * T) :=
            Nat.mul_le_mul hGle.le hGle.le
          have hT7 : T * ((T * T) * (T * T)) * (T * T) < T ^ 10 := by
            calc T * ((T * T) * (T * T)) * (T * T) = T ^ 7 := by ring
              _ < T ^ 10 := Nat.pow_lt_pow_right (by omega) (by norm_num)
          calc p ^ a ≤ p * (Nat.gcd (p ^ a) (B9 q) * Nat.gcd (p ^ a) (B9 q)) * (H * H) := h
            _ ≤ T * ((T * T) * (T * T)) * (T * T) :=
                Nat.mul_le_mul (Nat.mul_le_mul hpT.le hGG) hHH.le
            _ < T ^ 10 := hT7
    · left
      have hG1 : Nat.gcd (p ^ a) (B9 q) = 1 :=
        Nat.Coprime.gcd_eq_one
          (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hpB))
      rw [hG1] at h
      have hT3 : T * T * T < T ^ 10 := by
        calc T * T * T = T ^ 3 := by ring
          _ < T ^ 10 := Nat.pow_lt_pow_right (by omega) (by norm_num)
      calc p ^ a ≤ p * (1 * 1) * (H * H) := h
        _ ≤ T * (1 * 1) * (T * T) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hpT.le) hHH.le
        _ = T * T * T := by ring
        _ < T ^ 10 := hT3
  · -- `r ∣ B`: `A ∣ q⁸ T`
    left
    have h1 : A ≤ q * q * q * q * q * q * q * q * T :=
      Nat.le_of_dvd (by have := c.q3; positivity) (c.A_dvd (fun h => c.not_both hrT h hrB))
    have h4 := c.Alt
    omega

/-- `p, q < T`: the search `okPQ`. `A / gcd(A, q⁸ T)` divides `r`; if it is `r` the search
tried `(q, r)`; if it is `1`, then `r < T` (tried) or `r ∣ B` and `r = B / gcd(B, p^a T)` (tried). -/
theorem cfg_pq (hpT : p < T) (hqT : q < T) : False := by
  have hP := c.okPQ' hpT (c.pq_bound hpT hqT)
  have hs := allOdd_spec hP q c.q3 (by have := c.Tev; omega) (by have := c.hqo; omega)
  have hA2 : A / Nat.gcd A (q * q * q * q * q * q * q * q * T) ∣ r := div_gcd_dvd c.Apos c.D1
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
      · have e := strip c.hr.pos hrB c.D2 (c.cop_paT c.hr c.hpr.symm hrT) (B9_pos q)
        rw [e] at hs
        exact c.chkF hs.2
  · rename_i h1
    simp only [beq_iff_eq] at h1
    rcases (Nat.dvd_prime c.hr).1 hA2 with h | h
    · exact absurd h h1
    · rw [h] at hs
      exact c.chkF hs

/-- `p < T < q`, `r < T`: impossible. `A = q⁸ u` with `u ∣ r T`, and
`q⁸ < B ≤ gcd(B, p^a) r T ≤ (q + (p - 1) u) T² ≤ (q + T³) T² < q⁸`. -/
theorem cfg_qbs (hpT : p < T) (hqT : T < q) (hrT : r < T) : False := by
  have hCT : r + 1 ≤ T := by have := c.Tev; have := c.hro; omega
  have hqC : ¬ q ∣ r + 1 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  obtain ⟨u, hu, hurT, -⟩ := c.qA_split hqT hqC
  have hrT0 : 0 < r * T := Nat.mul_pos c.hr.pos c.Tpos
  have hule : u ≤ r * T := Nat.le_of_dvd hrT0 hurT
  have hG2 : Nat.gcd (B9 q) (p ^ a) ≤ q + (p - 1) * u :=
    Nat.le_of_dvd (by have := c.q3; omega) (c.qA_G hu)
  have hB : B9 q ≤ Nat.gcd (B9 q) (p ^ a) * (r * T) :=
    le_gcd_mul hrT0 (pow_pos c.hp.pos a)
      (by have h := c.D2; rw [show r * (p ^ a * T) = p ^ a * (r * T) by ring] at h; exact h)
  have hrT2 : r * T ≤ T * T := Nat.mul_le_mul_right T hrT.le
  have hpu : (p - 1) * u ≤ T * (T * T) := Nat.mul_le_mul (by omega) (le_trans hule hrT2)
  have hQ : q * q * q * q * q * q * q * q < (q + T * (T * T)) * (T * T) := by
    calc q * q * q * q * q * q * q * q < B9 q := B9_gt q
      _ ≤ Nat.gcd (B9 q) (p ^ a) * (r * T) := hB
      _ ≤ (q + T * (T * T)) * (T * T) := Nat.mul_le_mul (by omega) hrT2
  have f1 : T * (T * T) ≤ q * (q * q) := Nat.mul_le_mul hqT.le (Nat.mul_le_mul hqT.le hqT.le)
  have f2 : T * T ≤ q * q := Nat.mul_le_mul hqT.le hqT.le
  have f3 : (q + T * (T * T)) * (T * T) ≤ (q + q * (q * q)) * (q * q) :=
    Nat.mul_le_mul (by omega) f2
  have f4 : (q + q * (q * q)) * (q * q) = q * q * q + q * q * q * q * q := by ring
  have g1 : q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q :=
    Nat.mul_le_mul_left _ c.q3
  have g2 : q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
  have g3 : q * q * q * q * q * 3 ≤ q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
  have g4 : q * q * q * q * 3 ≤ q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
  have g5 : q * q * q * 3 ≤ q * q * q * q := Nat.mul_le_mul_left _ c.q3
  have g6 : 0 < q * q * q := by have := c.q3; positivity
  omega

end Ctx

/-- The abundancy argument for `p < T < q, r`. From `(p - 1) A + 1 = p P` and `P Z T = A (Z + X) H`:
`(p - 1) P Z T + (Z + X) H = p P (Z + X) H`. If `p H > (p - 1) T` this forces `H ≥ P`; if
`p H = (p - 1) T` then `p P Z = (p - 1) A (Z + X)` is odd and even; so `p H < (p - 1) T`, and then
`Z < p H X`. -/
theorem abund6 {p P A Z X T H : ℕ} (hg : (p - 1) * A + 1 = p * P)
    (hN : P * Z * T = A * (Z + X) * H) (hHP : H < P) (hH0 : 0 < H) (hT0 : 0 < T) (hZ0 : 0 < Z)
    (hodd : p * P * Z % 2 = 1) (hpo : p % 2 = 1) : Z < p * H * X := by
  have k : (p - 1) * (P * Z * T) + (Z + X) * H = p * P * (Z + X) * H := by
    rw [hN, ← hg]; ring
  rcases lt_trichotomy (p * H) ((p - 1) * T) with h | h | h
  · have e1 : (p * H + 1) * (P * Z) ≤ (p - 1) * T * (P * Z) := Nat.mul_le_mul_right _ h
    have e2 : (p - 1) * (P * Z * T) = (p - 1) * T * (P * Z) := by ring
    have e3 : p * P * (Z + X) * H = P * (p * H * X) + p * H * (P * Z) := by ring
    have e4 : (p * H + 1) * (P * Z) = p * H * (P * Z) + P * Z := by ring
    have e5 : 0 < (Z + X) * H := Nat.mul_pos (by omega) hH0
    have e6 : P * Z < P * (p * H * X) := by omega
    exact Nat.lt_of_mul_lt_mul_left e6
  · exfalso
    have e0 : p * P * Z * T = A * (Z + X) * (p - 1) * T := by
      calc p * P * Z * T = p * (P * Z * T) := by ring
        _ = p * (A * (Z + X) * H) := by rw [hN]
        _ = A * (Z + X) * (p * H) := by ring
        _ = A * (Z + X) * ((p - 1) * T) := by rw [h]
        _ = A * (Z + X) * (p - 1) * T := by ring
    have e := Nat.eq_of_mul_eq_mul_right hT0 e0
    have h2 : 2 ∣ A * (Z + X) * (p - 1) := Dvd.dvd.mul_left (by omega) _
    omega
  · exfalso
    have f1 : P * (Z + X) * ((p - 1) * T + 1) ≤ P * (Z + X) * (p * H) := Nat.mul_le_mul_left _ h
    have f2 : P * (Z + X) * ((p - 1) * T + 1) =
        (p - 1) * T * (P * Z) + (p - 1) * T * (P * X) + (Z + X) * P := by ring
    have f3 : p * P * (Z + X) * H = P * (Z + X) * (p * H) := by ring
    have f4 : (p - 1) * (P * Z * T) = (p - 1) * T * (P * Z) := by ring
    have f5 : (Z + X) * P ≤ (Z + X) * H := by omega
    have f6 : P ≤ H := Nat.le_of_mul_le_mul_left f5 (by omega)
    omega

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

/-! ### `p < T < q, r` -/

/-- `p < T < q, r`: `q < r`. Otherwise `q ∤ r + 1` (parity), so `A = q⁸ u`, and
`q⁸ < B ≤ gcd(B, p^a) r T` (or `≤ gcd(B, p^a) T`) with `gcd(B, p^a) ≤ q + (p - 1) u` is too small. -/
theorem r_gt_q (hpT : p < T) (hqT : T < q) (hrT : T < r) : q < r := by
  rcases lt_trichotomy q r with h | h | h
  · exact h
  · exact absurd h c.hqr
  · exfalso
    have hqC : ¬ q ∣ r + 1 := fun hd => by
      have := Nat.le_of_dvd (by omega) hd
      have := c.hqo; have := c.hro
      omega
    obtain ⟨u, hu, hurT, -⟩ := c.qA_split hqT hqC
    have hG2 : Nat.gcd (B9 q) (p ^ a) ≤ q + (p - 1) * u :=
      Nat.le_of_dvd (by have := c.q3; omega) (c.qA_G hu)
    have hp1 : p - 1 ≤ T := by omega
    have g1 : q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have g2 : q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have g3 : q * q * q * q * q * 3 ≤ q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have g4 : q * q * q * q * 3 ≤ q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have g5 : q * q * q * 3 ≤ q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have g6 : q * q * 3 ≤ q * q * q := Nat.mul_le_mul_left _ c.q3
    have g7 : 0 < q * q := by have := c.q3; positivity
    by_cases hrB : r ∣ B9 q
    · -- `r ∤ A`, so `u ∣ T`
      have hrA : ¬ r ∣ A := fun h' => c.not_both hrT h' hrB
      have huT : u ∣ T := by
        have hru : Nat.Coprime u r := ((Nat.Prime.coprime_iff_not_dvd c.hr).2 fun h' =>
          hrA (by rw [hu]; exact Dvd.dvd.mul_left h' _)).symm
        exact hru.dvd_of_dvd_mul_left hurT
      have huT' : u ≤ T := Nat.le_of_dvd c.Tpos huT
      have hB : B9 q ≤ Nat.gcd (B9 q) (p ^ a) * (r * T) :=
        le_gcd_mul (Nat.mul_pos c.hr.pos c.Tpos) (pow_pos c.hp.pos a)
          (by have h' := c.D2; rw [show r * (p ^ a * T) = p ^ a * (r * T) by ring] at h'; exact h')
      have hpu : (p - 1) * u ≤ T * T := Nat.mul_le_mul hp1 huT'
      have hrq : r * T ≤ q * T := Nat.mul_le_mul_right T h.le
      have hQ : q * q * q * q * q * q * q * q < (q + T * T) * (q * T) := by
        calc q * q * q * q * q * q * q * q < B9 q := B9_gt q
          _ ≤ Nat.gcd (B9 q) (p ^ a) * (r * T) := hB
          _ ≤ (q + T * T) * (q * T) := Nat.mul_le_mul (by omega) hrq
      have f1 : T * T ≤ q * q := Nat.mul_le_mul hqT.le hqT.le
      have f2 : q * T ≤ q * q := Nat.mul_le_mul_left q hqT.le
      have f3 : (q + T * T) * (q * T) ≤ (q + q * q) * (q * q) := Nat.mul_le_mul (by omega) f2
      have f4 : (q + q * q) * (q * q) = q * q * q + q * q * q * q := by ring
      omega
    · -- `B ∣ p^a T`
      have hB : B9 q ≤ Nat.gcd (B9 q) (p ^ a) * T :=
        le_gcd_mul c.Tpos (pow_pos c.hp.pos a) (c.B_dvd hrB)
      have hule : u ≤ q * T := le_trans (Nat.le_of_dvd (Nat.mul_pos c.hr.pos c.Tpos) hurT)
        (Nat.mul_le_mul_right T h.le)
      have hpu : (p - 1) * u ≤ T * (q * T) := Nat.mul_le_mul hp1 hule
      have hQ : q * q * q * q * q * q * q * q < (q + T * (q * T)) * T := by
        calc q * q * q * q * q * q * q * q < B9 q := B9_gt q
          _ ≤ Nat.gcd (B9 q) (p ^ a) * T := hB
          _ ≤ (q + T * (q * T)) * T := Nat.mul_le_mul_right T (by omega)
      have f1 : (q + T * (q * T)) * T = q * T + q * (T * T * T) := by ring
      have f2 : q * T ≤ q * q := Nat.mul_le_mul_left q hqT.le
      have f3 : T * T * T ≤ q * q * q := Nat.mul_le_mul (Nat.mul_le_mul hqT.le hqT.le) hqT.le
      have f4 : q * (T * T * T) ≤ q * (q * q * q) := Nat.mul_le_mul_left q f3
      have f5 : q * (q * q * q) = q * q * q * q := by ring
      omega

/-- `q < r`: `q < 3 p T`, from `abund6` with `Z = q⁸ r`,
`X = (q⁷ + q⁶ + ⋯ + q + 1) r + B`. -/
theorem q_lt_3pT (hqr : q < r) : q < 3 * p * T := by
  obtain ⟨X, hX⟩ : ∃ X, X = (q * q * q * q * q * q * q + q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1) * r + B9 q := ⟨_, rfl⟩
  have eB : B9 q * (r + 1) = q * q * q * q * q * q * q * q * r + X := by rw [hX, B9]; ring
  have hN' : p ^ a * (q * q * q * q * q * q * q * q * r) * T = A * (q * q * q * q * q * q * q * q * r + X) * H := by
    rw [← eB]
    calc p ^ a * (q * q * q * q * q * q * q * q * r) * T = p ^ a * (q * q * q * q * q * q * q * q) * r * T := by ring
      _ = A * B9 q * (r + 1) * H := c.hN
      _ = A * (B9 q * (r + 1)) * H := by ring
  have hodd : p * p ^ a * (q * q * q * q * q * q * q * q * r) % 2 = 1 := by
    have hp' : Odd p := Nat.odd_iff.2 c.hpo
    have hq' : Odd q := Nat.odd_iff.2 c.hqo
    have hr' : Odd r := Nat.odd_iff.2 c.hro
    exact Nat.odd_iff.1 ((hp'.mul hp'.pow).mul
      ((((((((hq'.mul hq').mul hq').mul hq').mul hq').mul hq').mul hq').mul hq').mul hr'))
  have hZ := abund6 c.geom' hN' (lt_trans c.HT c.pa_gt_T) c.Hpos c.Tpos
    (by have := c.hq.pos; have := c.hr.pos; positivity) hodd c.hpo
  have hq3 := c.q3
  have hK : q < 3 * (p * H) := by
    by_contra hc
    have hc := not_lt.1 hc
    have g2 : 3 * (p * H * X) ≤ q * X := by
      calc 3 * (p * H * X) = 3 * (p * H) * X := by ring
        _ ≤ q * X := Nat.mul_le_mul_right _ hc
    have g3 : q * B9 q < r * B9 q := Nat.mul_lt_mul_of_pos_right hqr (B9_pos q)
    have g4 : q * X = q * ((q * q * q * q * q * q * q + q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1) * r) + q * B9 q := by rw [hX]; ring
    have g5 : q * ((q * q * q * q * q * q * q + q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1) * r) + r * B9 q = r * (2 * (q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q) +
        2 * (q * q * q * q * q * q) + 2 * (q * q * q * q * q) + 2 * (q * q * q * q) +
        2 * (q * q * q) + 2 * (q * q) + 2 * q + 1) := by rw [B9]; ring
    have i1 : q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have i2 : q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have i3 : q * q * q * q * q * 3 ≤ q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have i4 : q * q * q * q * 3 ≤ q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have i5 : q * q * q * 3 ≤ q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have i6 : q * q * 3 ≤ q * q * q := Nat.mul_le_mul_left _ c.q3
    have i7 : q * 3 ≤ q * q := Nat.mul_le_mul_left _ c.q3
    have g6 : 2 * (q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q) + 2 * (q * q * q * q * q) +
        2 * (q * q * q * q) + 2 * (q * q * q) + 2 * (q * q) + 2 * q + 1 ≤ 3 * (q * q * q * q * q * q * q * q) := by omega
    have g7 := Nat.mul_le_mul_left r g6
    have g8 : r * (3 * (q * q * q * q * q * q * q * q)) = 3 * (q * q * q * q * q * q * q * q * r) := by ring
    omega
  have hpH : p * H < p * T := Nat.mul_lt_mul_of_pos_left c.HT c.hp.pos
  have e : 3 * p * T = 3 * (p * T) := by ring
  omega

/-- `p < T < q, r`, `r ∣ B` (so `r ∤ A`): `A ∣ q⁸ T`, so `A / gcd(A, T) = gcd(A, q⁸) = q^α` with
`1 ≤ α ≤ 8`, and `r = B / gcd(B, p^a T)`; `p^a < A ≤ q⁸ T < 6561 p⁸ T⁹`. -/
theorem bb_rB (hpT : p < T) (hqT : T < q) (hrT : T < r) (hqr : q < r) (hrB : r ∣ B9 q) :
    False := by
  have hrA : ¬ r ∣ A := fun h => c.not_both hrT h hrB
  have hAd := c.A_dvd hrA
  have h3 := c.q_lt_3pT hqr
  have hb : p ^ a < 6561 * p ^ 8 * T ^ 9 := by
    have h1 : A ≤ q * q * q * q * q * q * q * q * T :=
      Nat.le_of_dvd (by have := c.q3; have := c.Tpos; positivity) hAd
    have h2 : q * q * q * q * q * q * q * q * T < (3 * p * T) ^ 8 * T := by
      calc q * q * q * q * q * q * q * q * T = q ^ 8 * T := by ring
        _ < (3 * p * T) ^ 8 * T :=
            Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h3 (by norm_num)) c.Tpos
    have h5 : (3 * p * T) ^ 8 * T = 6561 * p ^ 8 * T ^ 9 := by ring
    have h6 := c.Alt
    omega
  have hR := c.okRoots' hpT hb
  -- `A / gcd(A, T) = q^α`
  have hg8 : Nat.gcd A (q * q * q * q * q * q * q * q) ∣ q ^ 8 :=
    (Nat.gcd_dvd_right A _).trans (dvd_of_eq (by ring))
  obtain ⟨α, hα8, hgα⟩ := (Nat.dvd_prime_pow c.hq).1 hg8
  have hAd' : A ∣ T * (q * q * q * q * q * q * q * q) := by rw [mul_comm T]; exact hAd
  have hu : A / Nat.gcd A (q * q * q * q * q * q * q * q) ∣ T := div_gcd_dvd c.Apos hAd'
  have hA_eq : A = Nat.gcd A (q * q * q * q * q * q * q * q) * (A / Nat.gcd A (q * q * q * q * q * q * q * q)) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hu0 : 0 < A / Nat.gcd A (q * q * q * q * q * q * q * q) :=
    Nat.div_pos (Nat.le_of_dvd c.Apos (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ c.Apos)
  have hcopT : Nat.Coprime (Nat.gcd A (q * q * q * q * q * q * q * q)) T := by
    rw [hgα]
    exact Nat.Coprime.pow_left α (c.bigT c.hq hqT)
  have hM : A / Nat.gcd A T = q ^ α := by
    rw [← hgα]; exact div_gcd_of hA_eq hu hcopT hu0
  have hα1 : 1 ≤ α := by
    by_contra h0
    have hα0 : α = 0 := by omega
    rw [hα0, pow_zero] at hgα
    rw [hgα, Nat.div_one] at hu
    have := Nat.le_of_dvd c.Tpos hu
    have := c.A_gt_T
    omega
  obtain ⟨k, rfl⟩ : ∃ k, α = k + 1 := ⟨α - 1, by omega⟩
  have hk := okRoots_k hR (by omega) hM
  simp only [okR] at hk
  rw [strip c.hr.pos hrB c.D2 (c.cop_paT c.hr c.hpr.symm hrT) (B9_pos q)] at hk
  exact c.chkF hk

/-- `q, r > T`, `r ∣ A` (so `r ∤ B`): impossible. `B = (q² + q + 1)(q⁶ + q³ + 1)` divides
`p^a T`. If `p = 3`, then `gcd(B, 3^a) ∣ 9` (`27 ∤ B`) and `q⁸ < B ≤ 9 T`. Otherwise `p` is prime
to one of the two factors (`F39`), so that factor divides `T`, although it exceeds `q > T`. -/
theorem bb_rA (hqT : T < q) (hrT : T < r) (hrA : r ∣ A) : False := by
  have hrB : ¬ r ∣ B9 q := fun h => c.not_both hrT hrA h
  have hBd := c.B_dvd hrB
  have hq3 := c.q3
  have hT162 := c.T162
  have hfac := B9_fac q
  by_cases hp3 : p = 3
  · have hBG : B9 q ≤ Nat.gcd (B9 q) (p ^ a) * T := le_gcd_mul c.Tpos (pow_pos c.hp.pos a) hBd
    obtain ⟨j, -, hGj⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_right (B9 q) (p ^ a))
    have hj2 : j ≤ 2 := by
      by_contra hj
      apply B9_not27 q
      have h27 : 27 ∣ Nat.gcd (B9 q) (p ^ a) := by
        rw [hGj, hp3, show (27 : ℕ) = 3 ^ 3 by norm_num]
        exact pow_dvd_pow 3 (by omega)
      exact h27.trans (Nat.gcd_dvd_left _ _)
    have hG9 : Nat.gcd (B9 q) (p ^ a) ≤ 9 := by
      rw [hGj, hp3]
      calc 3 ^ j ≤ 3 ^ 2 := Nat.pow_le_pow_right (by norm_num) hj2
        _ = 9 := by norm_num
    have h1 := B9_gt q
    have h2 : T * 9 < q * q := Nat.mul_lt_mul'' hqT (by omega)
    have h3 : q * q ≤ q * q * q * q * q * q * q * q := by
      calc q * q = q * q * 1 := (mul_one _).symm
        _ ≤ q * q * (q * q * q * q * q * q) :=
            Nat.mul_le_mul_left _ (by have h0 : 0 < q * q * q * q * q * q := (by positivity); omega)
        _ = q * q * q * q * q * q * q * q := by ring
    have h4 : Nat.gcd (B9 q) (p ^ a) * T ≤ 9 * T := Nat.mul_le_mul_right T hG9
    omega
  · have hF : ¬ p ∣ q * q + q + 1 ∨ ¬ p ∣ q * q * q * q * q * q + q * q * q + 1 := by
      by_cases h1 : p ∣ q * q + q + 1
      · exact Or.inr fun h2 => hp3 (F39 c.hp h1 h2)
      · exact Or.inl h1
    rcases hF with h | h
    · have hc : Nat.Coprime (q * q + q + 1) (p ^ a) :=
        (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 h)).symm
      have hd : q * q + q + 1 ∣ p ^ a * T :=
        (Dvd.intro _ hfac.symm).trans hBd
      have h1 := Nat.le_of_dvd c.Tpos (hc.dvd_of_dvd_mul_left hd)
      have h2 : q ≤ q * q := Nat.le_mul_self q
      omega
    · have hc : Nat.Coprime (q * q * q * q * q * q + q * q * q + 1) (p ^ a) :=
        (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 h)).symm
      have hd : q * q * q * q * q * q + q * q * q + 1 ∣ p ^ a * T :=
        (Dvd.intro_left _ hfac.symm).trans hBd
      have h1 := Nat.le_of_dvd c.Tpos (hc.dvd_of_dvd_mul_left hd)
      have h2 : q ≤ q * q * q * q * q * q := by
        calc q = q * 1 := (mul_one q).symm
          _ ≤ q * (q * q * q * q * q) :=
              Nat.mul_le_mul_left q (by have h0 : 0 < q * q * q * q * q := (by positivity); omega)
          _ = q * q * q * q * q * q := by ring
      omega

/-- `p < T < q, r`. -/
theorem cfg_qbb (hpT : p < T) (hqT : T < q) (hrT : T < r) : False := by
  rcases c.rAB hrT with hrA | hrB
  · exact c.bb_rA hqT hrT hrA
  · exact c.bb_rB hpT hqT hrT (c.r_gt_q hpT hqT hrT) hrB

/-- Every configuration of `p, q, r` around `T` is impossible. -/
theorem elim : False := by
  rcases c.ne_T c.hpo with hpT | hpT
  · rcases c.ne_T c.hqo with hqT | hqT
    · exact c.cfg_pq hpT hqT
    · rcases c.ne_T c.hro with hrT | hrT
      · exact c.cfg_qbs hpT hqT hrT
      · exact c.cfg_qbb hpT hqT hrT
  · rcases c.ne_T c.hqo with hqT | hqT
    · rcases c.ne_T c.hro with hrT | hrT
      · exact c.cfg_bss hpT hqT hrT
      · exact c.cfg_bsb hpT hqT hrT
    · rcases c.ne_T c.hro with hrT | hrT
      · exact c.cfg_bbs hpT hqT hrT
      · exact c.cfg_bbb hpT hqT hrT

end Ctx

/-! ## From `σ(n) ∣ n τ(n)` to the setting -/

theorem harmonic_dvd {p q r a : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hn : OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 8 * r)) :
    gs p a * B9 q * (r + 1) ∣ p ^ a * (q * q * q * q * q * q * q * q) * r * (18 * (a + 1)) := by
  have hdvd : σ 1 (p ^ a * q ^ 8 * r) ∣ p ^ a * q ^ 8 * r * σ 0 (p ^ a * q ^ 8 * r) := by
    have h' := hn.2
    rwa [← sigma_one_apply, ← sigma_zero_apply] at h'
  have c1 : Nat.Coprime (p ^ a) (q ^ 8) := Nat.Coprime.pow a 8 ((Nat.coprime_primes hp hq).2 hpq)
  have c2 : Nat.Coprime (p ^ a * q ^ 8) r :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a ((Nat.coprime_primes hp hr).2 hpr))
      (Nat.Coprime.pow_left 8 ((Nat.coprime_primes hq hr).2 hqr))
  have s1 : ∀ x : ℕ, x.Prime → σ 1 x = x + 1 := fun x hx => by
    have := sigma_one_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    rw [this, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]
  have s0 : ∀ x : ℕ, x.Prime → σ 0 x = 2 := fun x hx => by
    have := sigma_zero_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    exact this
  have sq1 : σ 1 (q ^ 8) = B9 q := by
    rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, B9]
    ring
  rw [isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    sigma_one_apply_prime_pow hp, ← gs_eq_sum, sigma_zero_apply_prime_pow hp, sq1,
    sigma_zero_apply_prime_pow hq, s1 r hr, s0 r hr] at hdvd
  rw [show p ^ a * (q * q * q * q * q * q * q * q) * r * (18 * (a + 1)) =
    p ^ a * q ^ 8 * r * ((a + 1) * (8 + 1) * 2) by ring]
  exact hdvd

/-- The step: no odd `p^a q⁸ r` (distinct primes, `a ≥ 8`) is harmonic. -/
theorem step_H1 : ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 8 ≤ a →
    Odd (p ^ a * q ^ 8 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 8 * r) := by
  intro p q r a hp hq hr hpq hpr hqr ha hodd hn
  obtain ⟨H, hH⟩ := harmonic_dvd hp hq hr hpq hpr hqr hn
  have hpodd : p % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat ((dvd_pow_self p (by omega)).mul_right (q ^ 8) |>.mul_right r))
  have hqodd : q % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat (((dvd_pow_self q (by norm_num)).mul_left (p ^ a)).mul_right r))
  have hrodd : r % 2 = 1 := Nat.odd_iff.1 (hodd.of_dvd_nat (Dvd.intro_left _ rfl))
  exact (Ctx.mk hp hq hr hpq hpr hqr hpodd hqodd hrodd ha rfl rfl hH).elim

end OreQ8

theorem OMA.solution : OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := OreQ8.step_H1
