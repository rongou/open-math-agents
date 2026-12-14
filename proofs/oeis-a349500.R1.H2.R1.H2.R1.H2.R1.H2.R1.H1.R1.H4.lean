import OMAReductions.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4
-- Credit: @chinwas

/-!
# No odd harmonic number has the form `p^a q⁷ r`

Step `H4` of the reduction `oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1`: if
`p, q, r` are distinct odd primes and `a ≥ 7`, then `n = p^a q⁷ r` is not harmonic, that is,
`σ(n) ∤ n τ(n)`.

## Method

Write `A = σ(p^a) = 1 + p + ⋯ + p^a`, `B = σ(q⁷) = (q + 1)(q² + 1)(q⁴ + 1)`, `C = r + 1` and
`T = τ(n) = 16(a + 1)`, and suppose `A B C H = p^a q⁷ r T` (`Ctx`). Then `0 < H < T`, and a prime
above `T` is prime to `H` and to `T`. No prime equals `T`, so each of `p, q, r` is below or above
`T`; `Ctx.elim` treats the cases. An odd prime divides at most one of `q + 1`, `q² + 1`, `q⁴ + 1`
(`G12`, `G13`, `G23`: each pair differs from a multiple of the other by `2`), and an odd prime
dividing `q⁴ + 1` is `1` modulo `8` (`p_mod8`).

* `q > T` (`cfg_qb`): the three factors of `B` exceed `T` and divide `p^a r T`; one of them is
  prime to `p r`, so it divides `T`, which is impossible.
* `p > T > q`:
  * `r < T`: `p^a ∣ B < T⁷ < p⁷` (`cfg_bss`).
  * `r > T`, `r ∣ A`: `gcd(p^a, r + 1)² ≤ p^(a+1)` gives `a ≤ 13` and `B / gcd(B, T) = p^j`
    with `3 ≤ j ≤ 6`, and the kernel tries these (`ok7i`). `r ∣ B`: `A ∣ q⁷ T < p⁸` forces
    `a = 7` and `p ≤ 253`, and `σ(p⁷) ∤ 128 q⁷` (`ok7ii`).
* `p, q < T` (`cfg_pq`): `p^a < T⁹`, or `p ≡ 1 (mod 8)` and `p^a < p T¹⁰` (`pq_bound`), and the
  kernel runs over the odd `q < T` (`okPQ`): `A / gcd(A, q⁷ T)` is `r` or `1`; in the second case
  `r < T` or `r = B / gcd(B, p^a T)`.

The search covers `7 ≤ a ≤ 55` (`srch`). Roots in the kernel use Newton's method (`iroot`) and
every result is checked (`rootOK`).
-/
namespace OreQ7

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

/-! ## `B = σ(q⁷) = (q + 1)(q² + 1)(q⁴ + 1)` -/

def B8 (q : ℕ) : ℕ :=
  q * q * q * q * q * q * q + q * q * q * q * q * q + q * q * q * q * q + q * q * q * q +
    q * q * q + q * q + q + 1

theorem B8_geom {q : ℕ} (hq : 1 ≤ q) :
    (q - 1) * B8 q + 1 = q * q * q * q * q * q * q * q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel, B8]
  ring

theorem B8_cop (q : ℕ) : Nat.Coprime (B8 q) q := by
  rw [show B8 q = (q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q +
    q * q + q + 1) * q + 1 by rw [B8]; ring]
  exact (Nat.coprime_mul_right_add_left 1 q _).2 (Nat.coprime_one_left q)

theorem B8_gt (q : ℕ) : q * q * q * q * q * q * q < B8 q := by rw [B8]; omega

theorem B8_pos (q : ℕ) : 0 < B8 q := by rw [B8]; omega

theorem B8_lt {q : ℕ} (hq : 1 ≤ q) :
    B8 q < (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) := by
  have e : (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) =
      B8 q + (6 * (q * q * q * q * q * q) + 20 * (q * q * q * q * q) + 34 * (q * q * q * q) +
        34 * (q * q * q) + 20 * (q * q) + 6 * q) := by rw [B8]; ring
  omega

theorem B8_fac (q : ℕ) : B8 q = (q + 1) * (q * q + 1) * (q * q * q * q + 1) := by
  rw [B8]; ring

/-- An odd prime divides at most one of `q + 1`, `q² + 1`, `q⁴ + 1`: each pair differs from a
multiple of the other by `2`. -/
theorem two_of {t X Y : ℕ} (ht : t.Prime) (ht2 : t ≠ 2) (hX : t ∣ X) (hY : t ∣ Y)
    (h : ∃ Z : ℤ, (2 : ℤ) = (Y : ℤ) - (X : ℤ) * Z) : False := by
  obtain ⟨Z, hZ⟩ := h
  have i1 : (t : ℤ) ∣ (X : ℤ) := by exact_mod_cast hX
  have i2 : (t : ℤ) ∣ (Y : ℤ) := by exact_mod_cast hY
  have i3 : (t : ℤ) ∣ 2 := by rw [hZ]; exact dvd_sub i2 (Dvd.dvd.mul_right i1 _)
  have : t ∣ 2 := by exact_mod_cast i3
  exact ht2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).1 this)

theorem G12 {t q : ℕ} (ht : t.Prime) (ht2 : t ≠ 2) (h1 : t ∣ q + 1) (h2 : t ∣ q * q + 1) :
    False :=
  two_of ht ht2 h1 h2 ⟨(q : ℤ) - 1, by push_cast; ring⟩

theorem G13 {t q : ℕ} (ht : t.Prime) (ht2 : t ≠ 2) (h1 : t ∣ q + 1)
    (h3 : t ∣ q * q * q * q + 1) : False :=
  two_of ht ht2 h1 h3 ⟨(q : ℤ) * q * q - q * q + q - 1, by push_cast; ring⟩

theorem G23 {t q : ℕ} (ht : t.Prime) (ht2 : t ≠ 2) (h2 : t ∣ q * q + 1)
    (h3 : t ∣ q * q * q * q + 1) : False :=
  two_of ht ht2 h2 h3 ⟨(q : ℤ) * q - 1, by push_cast; ring⟩

/-- An odd prime dividing `q⁴ + 1` is `1` modulo `8` (`q` has order `8` modulo it). -/
theorem p_mod8 {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ q * q * q * q + 1) :
    p % 8 = 1 := by
  have := Fact.mk hp
  have h0 : (((q * q * q * q + 1 : ℕ)) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at h0
  have hx8 : (q : ZMod p) ^ 2 ^ (2 + 1) = 1 := by
    have e : (q : ZMod p) ^ 2 ^ (2 + 1) = ((q : ZMod p) * q * q * q) ^ 2 := by ring
    rw [e, show (q : ZMod p) * q * q * q = -1 by linear_combination h0]
    ring
  have hx4 : ¬ (q : ZMod p) ^ 2 ^ 2 = 1 := by
    intro h1
    have e : (q : ZMod p) ^ 2 ^ 2 = (q : ZMod p) * q * q * q := by ring
    rw [e] at h1
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination h0 - h1
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).1 h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  have hx0 : (q : ZMod p) ≠ 0 := by
    intro h
    rw [h] at hx8
    simp at hx8
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hord : orderOf (q : ZMod p) = 2 ^ (2 + 1) := orderOf_eq_prime_pow hx4 hx8
  have hdvd : orderOf (q : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hx0
  rw [hord] at hdvd
  norm_num at hdvd
  have := hp.two_le
  omega

/-- A prime that is `1` modulo `8` is at least `17`. -/
theorem p17 {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 1) : 17 ≤ p := by
  by_contra hc
  have hp2 := hp.two_le
  have : p = 9 := by omega
  rw [this] at hp
  norm_num at hp

/-- `3^a > 16 (a + 1)` for `a ≥ 7`. -/
theorem pow3_big : ∀ a, 7 ≤ a → 16 * (a + 1) < 3 ^ a := by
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

/-- `(q, r)` is not admissible, or `A B (r + 1) ∤ p^a q⁷ r T` (`Pa` stands for `p^a`). -/
def chk (p Pa A T q r : ℕ) : Bool :=
  q % 2 == 0 || r % 2 == 0 || q < 3 || r < 3 || q == r || q == p || r == p ||
    Pa * (q * q * q * q * q * q * q) * r * T % (A * B8 q * (r + 1)) != 0

/-- `p, q < T`: `A / gcd(A, q⁷ T)` is `r`, or it is `1` and then `r < T` or
`r = B / gcd(B, p^a T)`. -/
def okPQ (p Pa A T : ℕ) : Bool :=
  allOdd (fun q => if A / Nat.gcd A (q * q * q * q * q * q * q * T) == 1 then
      allOdd (fun r => chk p Pa A T q r) 3 (T / 2 - 1) &&
        chk p Pa A T q (B8 q / Nat.gcd (B8 q) (Pa * T))
    else chk p Pa A T q (A / Nat.gcd A (q * q * q * q * q * q * q * T))) 3 (T / 2 - 1)

/-- One pair `(p, a)` with `p < T = 16 (a + 1)`: the loop over `q < T` unless `p^a ≥ T⁹` and
(`p ≢ 1 (mod 8)`, or `p < 17`, or `p^a ≥ p T¹⁰`). -/
def okAP (p a : ℕ) : Bool :=
  (decide ((16 * (a + 1)) ^ 9 ≤ p ^ a) &&
      (p % 8 != 1 || decide (p < 17) || decide (p * (16 * (a + 1)) ^ 10 ≤ p ^ a))) ||
    okPQ p (p ^ a) (gs p a) (16 * (a + 1))

/-- The odd `p ∈ [x, x + 2n)`, for one `a`. -/
def okAr (a x n : ℕ) : Bool := allOdd (fun p => okAP p a) x n

/-- The odd `p < T = 16 (a + 1)`, for one `a`. -/
def okA (a : ℕ) : Bool := okAr a 3 (8 * (a + 1) - 1)

def okAll (a0 : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => okA a0 && okAll (a0 + 1) k

/-- `p > T > q`, `r ∣ A`: `p^j = B / gcd(B, T)` with `j ∈ {3, 4, 5, 6}` and `r = A / gcd(A, q⁷ T)`. -/
def ok7iP (a q p : ℕ) : Bool :=
  chk p (p ^ a) (gs p a) (16 * (a + 1)) q
    (gs p a / Nat.gcd (gs p a) (q * q * q * q * q * q * q * (16 * (a + 1))))

def ok7iM (a q M : ℕ) : Bool :=
  allBelow (fun k => rootOK (k + 3) M (iroot (k + 3) M) &&
    (iroot (k + 3) M ^ (k + 3) != M || ok7iP a q (iroot (k + 3) M))) 4

def ok7i (a : ℕ) : Bool :=
  allOdd (fun q => ok7iM a q (B8 q / Nat.gcd (B8 q) (16 * (a + 1)))) 3 (8 * (a + 1) - 1)

/-- `a = 7`, `p > T = 128 > q`, `r ∣ B`: `σ(p⁷) ∤ 128 q⁷` for odd `p ∈ [129, 253]`. -/
def ok7ii : Bool :=
  allOdd (fun p => allOdd (fun q => q * q * q * q * q * q * q * 128 % gs p 7 != 0) 3 63) 129 63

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
    (hd : A * B8 q * (r + 1) ∣ Pa * (q * q * q * q * q * q * q) * r * T)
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

/-- `M = y^(j+3)` (`j < 4`): `ok7iP` ran for `y`. -/
theorem ok7iM_spec {a q M y j : ℕ} (h : ok7iM a q M = true) (hj : j < 4)
    (hM : M = y ^ (j + 3)) : ok7iP a q y = true := by
  have h1 := allBelow_spec h j hj
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h1
  obtain ⟨hr, h2⟩ := h1
  have hy : iroot (j + 3) M = y := rootOK_eq (by omega) hr hM.symm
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

theorem pow_big1 : ∀ M, 56 ≤ M → (16 * (M + 1)) ^ 9 ≤ 3 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : (16 * (M + 1 + 1)) ^ 9 ≤ 3 * (16 * (M + 1)) ^ 9 := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 56 := ⟨M - 56, by omega⟩
      ring_nf
      omega
    have e : 3 ^ (M + 1) = 3 * 3 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

/-- `p^a < T⁹` gives `a ≤ 55`. -/
theorem a_le1 {p a : ℕ} (hp3 : 3 ≤ p) (h : p ^ a < (16 * (a + 1)) ^ 9) : a ≤ 55 := by
  by_contra hc
  have h2 : 3 ^ a ≤ p ^ a := Nat.pow_le_pow_left hp3 a
  have h3 := pow_big1 a (by omega)
  omega

theorem pow_big2 : ∀ M, 21 ≤ M → (16 * (M + 2)) ^ 10 ≤ 17 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : (16 * (M + 1 + 2)) ^ 10 ≤ 17 * (16 * (M + 2)) ^ 10 := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 21 := ⟨M - 21, by omega⟩
      ring_nf
      omega
    have e : 17 ^ (M + 1) = 17 * 17 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

/-- `p ≥ 17` and `p^a < p T¹⁰` give `a ≤ 21`. -/
theorem a_le2 {p a : ℕ} (hp : 17 ≤ p) (h : p ^ a < p * (16 * (a + 1)) ^ 10) : a ≤ 21 := by
  by_contra hc
  obtain ⟨M, rfl⟩ : ∃ M, a = M + 1 := ⟨a - 1, by omega⟩
  have e1 : p ^ (M + 1) = p * p ^ M := by ring
  have e2 : M + 1 + 1 = M + 2 := by ring
  rw [e1, e2] at h
  have h1 : p ^ M < (16 * (M + 2)) ^ 10 := Nat.lt_of_mul_lt_mul_left h
  have h2 : 17 ^ M ≤ p ^ M := Nat.pow_le_pow_left hp M
  have h3 := pow_big2 M (by omega)
  omega

/-! ### Running the search

Each `decide +kernel` checks its part in an auxiliary lemma at once, so the kernel runs the parts
one after another and its peak memory is that of one part. The kernel's work counts against the
heartbeats of the enclosing theorem, so the parts are spread over several theorems. -/

/-- `7 ≤ a ≤ 9`. -/
theorem srchA {a p : ℕ} (hlo : 7 ≤ a) (hhi : a ≤ 9) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 16 * (a + 1)) : okAP p a = true := by
  have c1 : okAr 7 3 47 = true := by decide +kernel
  have c2 : okAr 7 97 16 = true := by decide +kernel
  have c3 : okAr 8 3 42 = true := by decide +kernel
  have c4 : okAr 8 87 29 = true := by decide +kernel
  have c5 : okAr 9 3 37 = true := by decide +kernel
  have c6 : okAr 9 77 37 = true := by decide +kernel
  have c7 : okAr 9 151 5 = true := by decide +kernel
  rcases Nat.lt_or_ge a 8 with h1 | h1
  · obtain rfl : a = 7 := by omega
    rcases Nat.lt_or_ge p 97 with g1 | g1
    · exact allOdd_spec c1 p hp3 (by omega) (by omega)
    exact allOdd_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge a 9 with h3 | h3
  · obtain rfl : a = 8 := by omega
    rcases Nat.lt_or_ge p 87 with g3 | g3
    · exact allOdd_spec c3 p hp3 (by omega) (by omega)
    exact allOdd_spec c4 p g3 (by omega) (by omega)
  obtain rfl : a = 9 := by omega
  rcases Nat.lt_or_ge p 77 with g5 | g5
  · exact allOdd_spec c5 p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge p 151 with g6 | g6
  · exact allOdd_spec c6 p g5 (by omega) (by omega)
  exact allOdd_spec c7 p g6 (by omega) (by omega)

/-- `10 ≤ a ≤ 12`. -/
theorem srchB {a p : ℕ} (hlo : 10 ≤ a) (hhi : a ≤ 12) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 16 * (a + 1)) : okAP p a = true := by
  have c1 : okAr 10 3 34 = true := by decide +kernel
  have c2 : okAr 10 71 53 = true := by decide +kernel
  have c3 : okAr 11 3 31 = true := by decide +kernel
  have c4 : okAr 11 65 64 = true := by decide +kernel
  have c5 : okAr 12 3 39 = true := by decide +kernel
  have c6 : okAr 12 81 64 = true := by decide +kernel
  rcases Nat.lt_or_ge a 11 with h1 | h1
  · obtain rfl : a = 10 := by omega
    rcases Nat.lt_or_ge p 71 with g1 | g1
    · exact allOdd_spec c1 p hp3 (by omega) (by omega)
    exact allOdd_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge a 12 with h3 | h3
  · obtain rfl : a = 11 := by omega
    rcases Nat.lt_or_ge p 65 with g3 | g3
    · exact allOdd_spec c3 p hp3 (by omega) (by omega)
    exact allOdd_spec c4 p g3 (by omega) (by omega)
  obtain rfl : a = 12 := by omega
  rcases Nat.lt_or_ge p 81 with g5 | g5
  · exact allOdd_spec c5 p hp3 (by omega) (by omega)
  exact allOdd_spec c6 p g5 (by omega) (by omega)

/-- `13 ≤ a ≤ 21`. -/
theorem srchC {a p : ℕ} (hlo : 13 ≤ a) (hhi : a ≤ 21) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 16 * (a + 1)) : okAP p a = true := by
  have c1 : okAll 13 1 = true := by decide +kernel
  have c2 : okAll 14 1 = true := by decide +kernel
  have c3 : okAll 15 1 = true := by decide +kernel
  have c4 : okAll 16 1 = true := by decide +kernel
  have c5 : okAll 17 1 = true := by decide +kernel
  have c6 : okAll 18 2 = true := by decide +kernel
  have c7 : okAll 20 2 = true := by decide +kernel
  rcases Nat.lt_or_ge a 14 with h1 | h1
  · exact allOdd_spec (okAll_spec c1 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 15 with h2 | h2
  · exact allOdd_spec (okAll_spec c2 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 16 with h3 | h3
  · exact allOdd_spec (okAll_spec c3 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 17 with h4 | h4
  · exact allOdd_spec (okAll_spec c4 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 18 with h5 | h5
  · exact allOdd_spec (okAll_spec c5 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 20 with h6 | h6
  · exact allOdd_spec (okAll_spec c6 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c7 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- `22 ≤ a ≤ 45`. -/
theorem srchD {a p : ℕ} (hlo : 22 ≤ a) (hhi : a ≤ 45) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 16 * (a + 1)) : okAP p a = true := by
  have c1 : okAll 22 3 = true := by decide +kernel
  have c2 : okAll 25 4 = true := by decide +kernel
  have c3 : okAll 29 5 = true := by decide +kernel
  have c4 : okAll 34 6 = true := by decide +kernel
  have c5 : okAll 40 6 = true := by decide +kernel
  rcases Nat.lt_or_ge a 25 with h1 | h1
  · exact allOdd_spec (okAll_spec c1 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 29 with h2 | h2
  · exact allOdd_spec (okAll_spec c2 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 34 with h3 | h3
  · exact allOdd_spec (okAll_spec c3 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 40 with h4 | h4
  · exact allOdd_spec (okAll_spec c4 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c5 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- `46 ≤ a ≤ 55`. -/
theorem srchE {a p : ℕ} (hlo : 46 ≤ a) (hhi : a ≤ 55) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 16 * (a + 1)) : okAP p a = true := by
  have c1 : okAll 46 5 = true := by decide +kernel
  have c2 : okAll 51 5 = true := by decide +kernel
  rcases Nat.lt_or_ge a 51 with h1 | h1
  · exact allOdd_spec (okAll_spec c1 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c2 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- Every pair `(p, a)` with odd `p < T` and `7 ≤ a ≤ 55`. -/
theorem srch {a p : ℕ} (h7 : 7 ≤ a) (h55 : a ≤ 55) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 16 * (a + 1)) : okAP p a = true := by
  rcases Nat.lt_or_ge a 10 with h | h
  · exact srchA (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 13 with h | h
  · exact srchB (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 22 with h | h
  · exact srchC (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 46 with h | h
  · exact srchD (by omega) (by omega) hp3 hpo hpT
  exact srchE (by omega) (by omega) hp3 hpo hpT

theorem okPQ_of {p a : ℕ} (ha : 7 ≤ a) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 16 * (a + 1))
    (hb : p ^ a < (16 * (a + 1)) ^ 9 ∨
      (p % 8 = 1 ∧ 17 ≤ p ∧ p ^ a < p * (16 * (a + 1)) ^ 10)) :
    okPQ p (p ^ a) (gs p a) (16 * (a + 1)) = true := by
  have ha55 : a ≤ 55 := by
    rcases hb with hb | ⟨-, h17, hb⟩
    · exact a_le1 hp3 hb
    · have := a_le2 h17 hb; omega
  have h := srch ha ha55 hp3 hpo hpT
  simp only [okAP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    ne_eq] at h
  rcases h with ⟨h1, h2⟩ | h1
  · exfalso
    rcases hb with hb | ⟨h8, h17, hb⟩
    · omega
    · rcases h2 with (h2 | h2) | h2
      · exact h2 h8
      · omega
      · omega
  · exact h1

theorem ok7i_true {a : ℕ} (h7 : 7 ≤ a) (h13 : a ≤ 13) : ok7i a = true := by
  have c : (ok7i 7 && ok7i 8 && ok7i 9 && ok7i 10 && ok7i 11 && ok7i 12 && ok7i 13) = true := by
    decide +kernel
  simp only [Bool.and_eq_true] at c
  interval_cases a
  · exact c.1.1.1.1.1.1
  · exact c.1.1.1.1.1.2
  · exact c.1.1.1.1.2
  · exact c.1.1.1.2
  · exact c.1.1.2
  · exact c.1.2
  · exact c.2

theorem ok7ii_true : ok7ii = true := by decide +kernel

/-! ## The setting: `A B C H = p^a q⁷ r T` -/

/-- `x ⊥ n` gives `x⁷ ⊥ n`. -/
theorem cop7 {x n : ℕ} (h : Nat.Coprime x n) : Nat.Coprime (x * x * x * x * x * x * x) n :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left h h) h) h) h) h) h

/-- `n ⊥ x` gives `n ⊥ x⁷`. -/
theorem cop7r {x n : ℕ} (h : Nat.Coprime n x) : Nat.Coprime n (x * x * x * x * x * x * x) :=
  Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
    (Nat.Coprime.mul_right (Nat.Coprime.mul_right h h) h) h) h) h) h

/-- `p^a q⁷ r` (odd, distinct primes, `a ≥ 7`) with `A B (r + 1) H = p^a q⁷ r T`. -/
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
  ha : 7 ≤ a
  hT : T = 16 * (a + 1)
  hA : A = gs p a
  hN : p ^ a * (q * q * q * q * q * q * q) * r * T = A * B8 q * (r + 1) * H

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

theorem p3 : 3 ≤ p := by have := c.hp.two_le; have := c.hpo; omega
theorem q3 : 3 ≤ q := by have := c.hq.two_le; have := c.hqo; omega
theorem r3 : 3 ≤ r := by have := c.hr.two_le; have := c.hro; omega
theorem T128 : 128 ≤ T := by have := c.ha; rw [c.hT]; omega
theorem Tev : T % 2 = 0 := by rw [c.hT]; omega
theorem Tpos : 0 < T := by have := c.T128; omega

theorem geom : (p - 1) * A + 1 = p ^ (a + 1) := by
  rw [c.hA]; exact gs_geom p (by have := c.p3; omega) a
theorem geom' : (p - 1) * A + 1 = p * p ^ a := by rw [c.geom, pow_succ, mul_comm]
theorem Alt : p ^ a < A := by rw [c.hA]; exact pow_lt_gs p a (by have := c.ha; omega)
theorem Apos : 0 < A := lt_of_le_of_lt (Nat.zero_le _) c.Alt
theorem pA : Nat.Coprime p A := by rw [c.hA]; exact (gs_coprime p a).symm
theorem paA : Nat.Coprime (p ^ a) A := Nat.Coprime.pow_left a c.pA

omit c in
theorem q7B : Nat.Coprime (q * q * q * q * q * q * q) (B8 q) := cop7 (B8_cop q).symm
omit c in
theorem rC : Nat.Coprime r (r + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right r)

theorem E1 : p ^ a ∣ B8 q * (r + 1) * H := by
  refine c.paA.dvd_of_dvd_mul_left
    (⟨q * q * q * q * q * q * q * r * T, ?_⟩ : p ^ a ∣ A * (B8 q * (r + 1) * H))
  rw [show A * (B8 q * (r + 1) * H) = A * B8 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem E2 : q * q * q * q * q * q * q ∣ A * (r + 1) * H := by
  refine q7B.dvd_of_dvd_mul_left
    (⟨p ^ a * r * T, ?_⟩ : q * q * q * q * q * q * q ∣ B8 q * (A * (r + 1) * H))
  rw [show B8 q * (A * (r + 1) * H) = A * B8 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem E3 : r ∣ A * B8 q * H := by
  refine rC.dvd_of_dvd_mul_left
    (⟨p ^ a * (q * q * q * q * q * q * q) * T, ?_⟩ : r ∣ (r + 1) * (A * B8 q * H))
  rw [show (r + 1) * (A * B8 q * H) = A * B8 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem D1 : A ∣ r * (q * q * q * q * q * q * q * T) := by
  refine c.paA.symm.dvd_of_dvd_mul_left
    (⟨B8 q * (r + 1) * H, ?_⟩ : A ∣ p ^ a * (r * (q * q * q * q * q * q * q * T)))
  rw [show p ^ a * (r * (q * q * q * q * q * q * q * T)) = p ^ a * (q * q * q * q * q * q * q) * r * T by
    ring, c.hN]
  ring

theorem D2 : B8 q ∣ r * (p ^ a * T) := by
  refine q7B.symm.dvd_of_dvd_mul_left
    (⟨A * (r + 1) * H, ?_⟩ : B8 q ∣ q * q * q * q * q * q * q * (r * (p ^ a * T)))
  rw [show q * q * q * q * q * q * q * (r * (p ^ a * T)) = p ^ a * (q * q * q * q * q * q * q) * r * T by
    ring, c.hN]
  ring

theorem Hpos : 0 < H := by
  rcases Nat.eq_zero_or_pos H with h | h
  · exfalso
    have e := c.hN
    rw [h, mul_zero] at e
    have : 0 < p ^ a * (q * q * q * q * q * q * q) * r * T := by
      have := c.hp.pos; have := c.hq.pos; have := c.hr.pos; have := c.Tpos; positivity
    omega
  · exact h

theorem HT : H < T := by
  by_contra hc
  have hc := not_lt.1 hc
  have h1 : p ^ a * (q * q * q * q * q * q * q) * r < A * B8 q * (r + 1) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' c.Alt (B8_gt q)) (by omega)
  have h2 := Nat.mul_lt_mul_of_pos_right h1 c.Tpos
  have h3 : A * B8 q * (r + 1) * T ≤ A * B8 q * (r + 1) * H := Nat.mul_le_mul_left _ hc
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

/-- A prime `t > T`, `t ≠ q`, is prime to `q⁷ T`. -/
theorem cop_qT {t : ℕ} (ht : t.Prime) (htq : t ≠ q) (htT : T < t) :
    Nat.Coprime t (q * q * q * q * q * q * q * T) :=
  Nat.Coprime.mul_right (cop7r ((Nat.coprime_primes ht c.hq).2 htq)) (c.bigT ht htT)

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
theorem rAB (hrT : T < r) : r ∣ A ∨ r ∣ B8 q :=
  (Nat.Prime.dvd_mul c.hr).1 ((c.bigH c.hr hrT).dvd_of_dvd_mul_right c.E3)

/-- A prime `r > T` does not divide both `A` and `B`. -/
theorem not_both (hrT : T < r) (h1 : r ∣ A) (h2 : r ∣ B8 q) : False := by
  have h3 : r * r ∣ A * B8 q * (r + 1) * H :=
    Dvd.dvd.mul_right (Dvd.dvd.mul_right (Nat.mul_dvd_mul h1 h2) _) _
  rw [← c.hN, show p ^ a * (q * q * q * q * q * q * q) * r * T =
    r * (p ^ a * (q * q * q * q * q * q * q) * T) by ring] at h3
  have h5 : r ∣ p ^ a * (q * q * q * q * q * q * q) * T := Nat.dvd_of_mul_dvd_mul_left c.hr.pos h3
  have hc : Nat.Coprime r (p ^ a * (q * q * q * q * q * q * q) * T) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right a ((Nat.coprime_primes c.hr c.hp).2 c.hpr.symm))
      (cop7r ((Nat.coprime_primes c.hr c.hq).2 c.hqr.symm))) (c.bigT c.hr hrT)
  exact c.hr.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc h5)

/-- `r ∣ A`: `A = r A₁` with `A₁ ∣ q⁷ T`. -/
theorem rA_split (hrA : r ∣ A) :
    ∃ A1, A = r * A1 ∧ A1 ∣ q * q * q * q * q * q * q * T ∧ 1 ≤ A1 := by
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
theorem E1g : p ^ a ∣ Nat.gcd (p ^ a) (B8 q) * Nat.gcd (p ^ a) (r + 1) * H := dvd_gcd_gcd c.E1

/-- `r ∣ A`: `p^a ≤ p G² H²` with `G = gcd(p^a, B)`, from `p^a ∣ G D H` and `D² ≤ p^(a+1)`. -/
theorem pa_le_G (hrA : r ∣ A) :
    p ^ a ≤ p * (Nat.gcd (p ^ a) (B8 q) * Nat.gcd (p ^ a) (B8 q)) * (H * H) := by
  obtain ⟨A1, hA1, -, h1⟩ := c.rA_split hrA
  obtain ⟨-, hD2⟩ := c.rA_D hA1 h1
  obtain ⟨G, hG⟩ : ∃ G, G = Nat.gcd (p ^ a) (B8 q) := ⟨_, rfl⟩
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

/-- `r ∤ A`: `A ∣ q⁷ T`. -/
theorem A_dvd (hrA : ¬ r ∣ A) : A ∣ q * q * q * q * q * q * q * T :=
  ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrA).symm.dvd_of_dvd_mul_left c.D1

/-- `r ∤ B`: `B ∣ p^a T`. -/
theorem B_dvd (hrB : ¬ r ∣ B8 q) : B8 q ∣ p ^ a * T :=
  ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrB).symm.dvd_of_dvd_mul_left c.D2

theorem okPQ' (hpT : p < T)
    (hb : p ^ a < T ^ 9 ∨ (p % 8 = 1 ∧ 17 ≤ p ∧ p ^ a < p * T ^ 10)) :
    okPQ p (p ^ a) A T = true := by
  have h := okPQ_of c.ha c.p3 c.hpo (by rw [← c.hT]; exact hpT) (by rw [← c.hT]; exact hb)
  rw [← c.hT, ← c.hA] at h
  exact h

end Ctx

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

/-! ### `q > T` is impossible -/

/-- `q > T`: `q + 1`, `q² + 1` and `q⁴ + 1` all exceed `T` and divide `p^a r T`. An odd prime
divides at most one of them, so one of them is prime to `p r`, hence divides `T`. -/
theorem cfg_qb (hqT : T < q) : False := by
  have hD : B8 q ∣ p ^ a * r * T := by
    have h := c.D2
    rwa [show r * (p ^ a * T) = p ^ a * r * T by ring] at h
  have hp2 : p ≠ 2 := by have := c.hpo; omega
  have hr2 : r ≠ 2 := by have := c.hro; omega
  have hF : ∀ F, F ∣ B8 q → T < F → p ∣ F ∨ r ∣ F := by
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
  have e := B8_fac q
  have hq1 : q ≤ q * q := Nat.le_mul_self q
  have hq2 : q * q ≤ q * q * q * q := by
    calc q * q ≤ q * q * (q * q) := Nat.le_mul_self (q * q)
      _ = q * q * q * q := by ring
  have h1 := hF (q + 1) ⟨(q * q + 1) * (q * q * q * q + 1), by rw [e]; ring⟩ (by omega)
  have h2 := hF (q * q + 1) ⟨(q + 1) * (q * q * q * q + 1), by rw [e]; ring⟩ (by omega)
  have h3 := hF (q * q * q * q + 1) ⟨(q + 1) * (q * q + 1), by rw [e]; ring⟩ (by omega)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    first
    | exact G12 c.hp hp2 h1 h2
    | exact G13 c.hp hp2 h1 h3
    | exact G23 c.hp hp2 h2 h3
    | exact G12 c.hr hr2 h1 h2
    | exact G13 c.hr hr2 h1 h3
    | exact G23 c.hr hr2 h2 h3

/-! ### `p > T > q` -/

/-- `p > T > r`: `p^a ∣ B`. -/
theorem pa_dvd_B (hpT : T < p) (hrT : r < T) : p ^ a ∣ B8 q := by
  have hCT : r + 1 ≤ T := by have := c.Tev; have := c.hro; omega
  have hc : Nat.Coprime (p ^ a) ((r + 1) * H) :=
    Nat.Coprime.pow_left a (Nat.Coprime.mul_right (bigle c.hp hpT (by omega) hCT)
      (c.bigH c.hp hpT))
  have h := c.E1
  rw [show B8 q * (r + 1) * H = B8 q * ((r + 1) * H) by ring] at h
  exact hc.dvd_of_dvd_mul_right h

/-- `q < T`: `B < T⁷`. -/
theorem B_lt_T7 (hqT : q < T) : B8 q < T ^ 7 := by
  have h2 := B8_lt (q := q) (by have := c.q3; omega)
  have hq1 : q + 1 ≤ T := by have := c.Tev; have := c.hqo; omega
  have h3 : (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) ≤ T ^ 7 := by
    calc (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) = (q + 1) ^ 7 := by
          ring
      _ ≤ T ^ 7 := Nat.pow_le_pow_left hq1 7
  omega

/-- `p > T`, `q, r < T`: `p^a ∣ B < T⁷ < p⁷`. -/
theorem cfg_bss (hpT : T < p) (hqT : q < T) (hrT : r < T) : False := by
  have h1 := Nat.le_of_dvd (B8_pos q) (c.pa_dvd_B hpT hrT)
  have h2 := c.B_lt_T7 hqT
  have h3 : T ^ 7 < p ^ 7 := Nat.pow_lt_pow_left hpT (by norm_num)
  have h4 : p ^ 7 ≤ p ^ a := Nat.pow_le_pow_right c.hp.pos c.ha
  omega

/-- `p > T > q`, `r > T`, `r ∣ A`: `gcd(p^a, B) ∈ {p³, …, p⁶}` equals `B / gcd(B, T)` and
`a ≤ 13`; the kernel search `ok7i` finishes. -/
theorem bsb_rA (hpT : T < p) (hqT : q < T) (hrT : T < r) (hrA : r ∣ A) : False := by
  have hrB : ¬ r ∣ B8 q := fun h => c.not_both hrT hrA h
  have hBd := c.B_dvd hrB
  obtain ⟨A1, hA1, -, h1⟩ := c.rA_split hrA
  obtain ⟨-, hD2⟩ := c.rA_D hA1 h1
  have hPGD : p ^ a ∣ Nat.gcd (p ^ a) (B8 q) * Nat.gcd (p ^ a) (r + 1) :=
    (Nat.Coprime.pow_left a (c.bigH c.hp hpT)).dvd_of_dvd_mul_right c.E1g
  have hG7 : Nat.gcd (p ^ a) (B8 q) < p ^ 7 := by
    have h1 : Nat.gcd (p ^ a) (B8 q) ≤ B8 q := Nat.le_of_dvd (B8_pos q) (Nat.gcd_dvd_right _ _)
    have h2 := c.B_lt_T7 hqT
    have h3 : T ^ 7 < p ^ 7 := Nat.pow_lt_pow_left hpT (by norm_num)
    omega
  obtain ⟨j, -, hGj⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_left (p ^ a) (B8 q))
  obtain ⟨i, -, hDi⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_left (p ^ a) (r + 1))
  have hj6 : j ≤ 6 := by
    by_contra h
    have : p ^ 7 ≤ p ^ j := Nat.pow_le_pow_right c.hp.pos (by omega)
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
  have ha13 : a ≤ 13 := by omega
  have hj3 : 3 ≤ j := by have := c.ha; omega
  have hBG : B8 q / Nat.gcd (B8 q) T = p ^ j := by
    have hcopT : Nat.Coprime (p ^ a) T := Nat.Coprime.pow_left a (c.bigT c.hp hpT)
    have e1 : Nat.gcd (B8 q) (p ^ a * T) = Nat.gcd (B8 q) (p ^ a) * Nat.gcd (B8 q) T :=
      Nat.Coprime.gcd_mul (B8 q) hcopT
    rw [Nat.gcd_eq_left hBd] at e1
    have hgT : 0 < Nat.gcd (B8 q) T := Nat.gcd_pos_of_pos_left _ (B8_pos q)
    rw [← hGj, Nat.gcd_comm (p ^ a) (B8 q)]
    calc B8 q / Nat.gcd (B8 q) T =
          Nat.gcd (B8 q) (p ^ a) * Nat.gcd (B8 q) T / Nat.gcd (B8 q) T := by rw [← e1]
      _ = Nat.gcd (B8 q) (p ^ a) := Nat.mul_div_cancel _ hgT
  have hr : A / Nat.gcd A (q * q * q * q * q * q * q * T) = r :=
    strip c.hr.pos hrA c.D1 (c.cop_qT c.hr c.hqr.symm hrT) c.Apos
  have hs : ok7iM a q (B8 q / Nat.gcd (B8 q) (16 * (a + 1))) = true :=
    allOdd_spec (ok7i_true c.ha ha13) q c.q3 (by have := c.hT; omega) (by have := c.hqo; omega)
  rw [← c.hT, hBG] at hs
  have hP : ok7iP a q p = true → False := by
    intro h
    simp only [ok7iP] at h
    rw [← c.hT, ← c.hA, hr] at h
    exact c.chkF h
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 3 := ⟨j - 3, by omega⟩
  exact hP (ok7iM_spec hs (by omega) rfl)

/-- `p > T > q`, `r > T`, `r ∣ B`: `A ∣ q⁷ T < T⁸` forces `a = 7` and `p ≤ 253`, and
`σ(p⁷) ∤ 128 q⁷` (kernel search `ok7ii`). -/
theorem bsb_rB (hpT : T < p) (hqT : q < T) (hrA : ¬ r ∣ A) : False := by
  have hAd := c.A_dvd hrA
  have hA_le : A ≤ q * q * q * q * q * q * q * T :=
    Nat.le_of_dvd (by have := c.q3; have := c.Tpos; positivity) hAd
  have hq7 : q * q * q * q * q * q * q * T < T ^ 8 := by
    calc q * q * q * q * q * q * q * T = q ^ 7 * T := by ring
      _ < T ^ 7 * T := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hqT (by norm_num)) c.Tpos
      _ = T ^ 8 := by ring
  have hAlt := c.Alt
  have ha7 : a = 7 := by
    by_contra h
    have h1 : p ^ 8 ≤ p ^ a := Nat.pow_le_pow_right c.hp.pos (by have := c.ha; omega)
    have h2 : T ^ 8 < p ^ 8 := Nat.pow_lt_pow_left hpT (by norm_num)
    omega
  have hT128 : T = 128 := by rw [c.hT, ha7]
  have hp253 : p ≤ 253 := by
    by_contra h
    have hp255 : 255 ≤ p := by have := c.hpo; omega
    have h1 : 70110209207109375 ≤ p ^ 7 := by
      have := Nat.pow_le_pow_left hp255 7
      norm_num at this
      exact this
    rw [ha7] at hAlt
    have hq127 : q ≤ 127 := by omega
    have h3 : q * q * q * q * q * q * q ≤ 127 * 127 * 127 * 127 * 127 * 127 * 127 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hq127 hq127) hq127) hq127) hq127) hq127) hq127
    rw [hT128] at hA_le
    omega
  have h0 : allOdd (fun p => allOdd (fun q => q * q * q * q * q * q * q * 128 % gs p 7 != 0) 3 63)
    129 63 = true := ok7ii_true
  have hs := allOdd_spec h0 p (by omega) (by omega) (by have := c.hpo; omega)
  have hs2 := allOdd_spec hs q c.q3 (by omega) (by have := c.hqo; omega)
  simp only [bne_iff_ne, ne_eq] at hs2
  apply hs2
  rw [show gs p 7 = A by rw [c.hA, ha7], show (128 : ℕ) = T by rw [hT128]]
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

/-- `p, q < T`: `p^a < T⁹`, or `p ≡ 1 (mod 8)` and `p^a < p T¹⁰`. In the case `r ∣ A`,
`p^a ≤ p G² H²` with `G = gcd(p^a, B)`. An odd prime divides at most one of `q + 1`, `q² + 1`,
`q⁴ + 1`; if `p ∣ q⁴ + 1` then `p ≡ 1 (mod 8)` and `G ∣ q⁴ + 1`, so `G < T⁴`; otherwise
`G ∣ (q + 1)(q² + 1)`, so `G ≤ T³`. -/
theorem pq_bound (hpT : p < T) (hqT : q < T) :
    p ^ a < T ^ 9 ∨ (p % 8 = 1 ∧ 17 ≤ p ∧ p ^ a < p * T ^ 10) := by
  have hT0 := c.Tpos
  have hT128 := c.T128
  have hq7 : q * q * q * q * q * q * q ≤ T ^ 7 := by
    calc q * q * q * q * q * q * q = q ^ 7 := by ring
      _ ≤ T ^ 7 := Nat.pow_le_pow_left hqT.le 7
  have hq7T : q * q * q * q * q * q * q * T ≤ T ^ 8 := by
    calc q * q * q * q * q * q * q * T ≤ T ^ 7 * T := Nat.mul_le_mul_right T hq7
      _ = T ^ 8 := by ring
  have hT89 : T ^ 8 < T ^ 9 := Nat.pow_lt_pow_right (by omega) (by norm_num)
  have hH := c.HT
  rcases c.ne_T c.hro with hrT | hrT
  · -- `r < T`: `A ∣ r q⁷ T`
    left
    have h1 : A ≤ r * (q * q * q * q * q * q * q * T) :=
      Nat.le_of_dvd (by have := c.hr.pos; have := c.q3; positivity) c.D1
    have h2 : r * (q * q * q * q * q * q * q * T) ≤ T * T ^ 8 := Nat.mul_le_mul hrT.le hq7T
    have h3 : T * T ^ 8 = T ^ 9 := by ring
    have h4 := c.Alt
    omega
  rcases c.rAB hrT with hrA | hrB
  · -- `r ∣ A`: `p^a ≤ p G² H²`
    have h := c.pa_le_G hrA
    have hHH : H * H < T * T := Nat.mul_lt_mul'' hH hH
    have hp2 : p ≠ 2 := by have := c.hpo; omega
    have hq1 : q + 1 ≤ T := by have := c.Tev; have := c.hqo; omega
    have hfac : Nat.gcd (p ^ a) (B8 q) ∣ (q + 1) * (q * q + 1) * (q * q * q * q + 1) := by
      rw [← B8_fac]; exact Nat.gcd_dvd_right _ _
    by_cases hp4 : p ∣ q * q * q * q + 1
    · right
      have h8 := p_mod8 c.hp hp2 hp4
      refine ⟨h8, p17 c.hp h8, ?_⟩
      have hc : Nat.Coprime (p ^ a) ((q + 1) * (q * q + 1)) := by
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd c.hp]
        intro hd
        rcases (Nat.Prime.dvd_mul c.hp).1 hd with hd | hd
        · exact G13 c.hp hp2 hd hp4
        · exact G23 c.hp hp2 hd hp4
      have hc' : Nat.Coprime (Nat.gcd (p ^ a) (B8 q)) ((q + 1) * (q * q + 1)) :=
        Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) hc
      have hG : Nat.gcd (p ^ a) (B8 q) ≤ q * q * q * q + 1 :=
        Nat.le_of_dvd (by positivity) (hc'.dvd_of_dvd_mul_left hfac)
      have hq4 : q * q * q * q + 1 ≤ T ^ 4 := by
        have e1 : (q + 1) ^ 4 = q * q * q * q + 1 + (4 * (q * q * q) + 6 * (q * q) + 4 * q) := by
          ring
        have e2 : (q + 1) ^ 4 ≤ T ^ 4 := Nat.pow_le_pow_left hq1 4
        omega
      have hG4 : Nat.gcd (p ^ a) (B8 q) ≤ T ^ 4 := le_trans hG hq4
      have hGG := Nat.mul_le_mul hG4 hG4
      have hT4 : 0 < T ^ 4 := pow_pos hT0 4
      calc p ^ a ≤ p * (Nat.gcd (p ^ a) (B8 q) * Nat.gcd (p ^ a) (B8 q)) * (H * H) := h
        _ ≤ p * (T ^ 4 * T ^ 4) * (H * H) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hGG)
        _ < p * (T ^ 4 * T ^ 4) * (T * T) :=
            Nat.mul_lt_mul_of_pos_left hHH (Nat.mul_pos c.hp.pos (Nat.mul_pos hT4 hT4))
        _ = p * T ^ 10 := by ring
    · left
      have hc : Nat.Coprime (p ^ a) (q * q * q * q + 1) :=
        Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hp4)
      have hc' : Nat.Coprime (Nat.gcd (p ^ a) (B8 q)) (q * q * q * q + 1) :=
        Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) hc
      have hG : Nat.gcd (p ^ a) (B8 q) ≤ (q + 1) * (q * q + 1) :=
        Nat.le_of_dvd (by positivity) (hc'.dvd_of_dvd_mul_right hfac)
      have hq2 : q * q + 1 ≤ T * T := by
        have e1 : (q + 1) * (q + 1) = q * q + 1 + 2 * q := by ring
        have e2 := Nat.mul_le_mul hq1 hq1
        omega
      have hG3 : Nat.gcd (p ^ a) (B8 q) ≤ T * (T * T) := le_trans hG (Nat.mul_le_mul hq1 hq2)
      have hGG := Nat.mul_le_mul hG3 hG3
      calc p ^ a ≤ p * (Nat.gcd (p ^ a) (B8 q) * Nat.gcd (p ^ a) (B8 q)) * (H * H) := h
        _ ≤ T * ((T * (T * T)) * (T * (T * T))) * (H * H) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hpT.le hGG)
        _ < T * ((T * (T * T)) * (T * (T * T))) * (T * T) :=
            Nat.mul_lt_mul_of_pos_left hHH (by positivity)
        _ = T ^ 9 := by ring
  · -- `r ∣ B`: `A ∣ q⁷ T`
    left
    have h1 : A ≤ q * q * q * q * q * q * q * T :=
      Nat.le_of_dvd (by have := c.q3; positivity) (c.A_dvd (fun h => c.not_both hrT h hrB))
    have h4 := c.Alt
    omega

/-- `p, q < T`: the search `okPQ`. `A / gcd(A, q⁷ T)` divides `r`; if it is `r` the search
tried `(q, r)`; if it is `1`, then `r < T` (tried) or `r ∣ B` and `r = B / gcd(B, p^a T)` (tried). -/
theorem cfg_pq (hpT : p < T) (hqT : q < T) : False := by
  have hP := c.okPQ' hpT (c.pq_bound hpT hqT)
  have hs := allOdd_spec hP q c.q3 (by have := c.Tev; omega) (by have := c.hqo; omega)
  have hA2 : A / Nat.gcd A (q * q * q * q * q * q * q * T) ∣ r := div_gcd_dvd c.Apos c.D1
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
      · have e := strip c.hr.pos hrB c.D2 (c.cop_paT c.hr c.hpr.symm hrT) (B8_pos q)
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
    (hpr : p ≠ r) (hqr : q ≠ r) (hn : OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 7 * r)) :
    gs p a * B8 q * (r + 1) ∣ p ^ a * (q * q * q * q * q * q * q) * r * (16 * (a + 1)) := by
  have hdvd : σ 1 (p ^ a * q ^ 7 * r) ∣ p ^ a * q ^ 7 * r * σ 0 (p ^ a * q ^ 7 * r) := by
    have h' := hn.2
    rwa [← sigma_one_apply, ← sigma_zero_apply] at h'
  have c1 : Nat.Coprime (p ^ a) (q ^ 7) := Nat.Coprime.pow a 7 ((Nat.coprime_primes hp hq).2 hpq)
  have c2 : Nat.Coprime (p ^ a * q ^ 7) r :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a ((Nat.coprime_primes hp hr).2 hpr))
      (Nat.Coprime.pow_left 7 ((Nat.coprime_primes hq hr).2 hqr))
  have s1 : ∀ x : ℕ, x.Prime → σ 1 x = x + 1 := fun x hx => by
    have := sigma_one_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    rw [this, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]
  have s0 : ∀ x : ℕ, x.Prime → σ 0 x = 2 := fun x hx => by
    have := sigma_zero_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    exact this
  have sq1 : σ 1 (q ^ 7) = B8 q := by
    rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, B8]
    ring
  rw [isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    sigma_one_apply_prime_pow hp, ← gs_eq_sum, sigma_zero_apply_prime_pow hp, sq1,
    sigma_zero_apply_prime_pow hq, s1 r hr, s0 r hr] at hdvd
  rw [show p ^ a * (q * q * q * q * q * q * q) * r * (16 * (a + 1)) =
    p ^ a * q ^ 7 * r * ((a + 1) * (7 + 1) * 2) by ring]
  exact hdvd

/-- The step: no odd `p^a q⁷ r` (distinct primes, `a ≥ 7`) is harmonic. -/
theorem step_H1 : ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 7 ≤ a →
    Odd (p ^ a * q ^ 7 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 7 * r) := by
  intro p q r a hp hq hr hpq hpr hqr ha hodd hn
  obtain ⟨H, hH⟩ := harmonic_dvd hp hq hr hpq hpr hqr hn
  have hpodd : p % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat ((dvd_pow_self p (by omega)).mul_right (q ^ 7) |>.mul_right r))
  have hqodd : q % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat (((dvd_pow_self q (by norm_num)).mul_left (p ^ a)).mul_right r))
  have hrodd : r % 2 = 1 := Nat.odd_iff.1 (hodd.of_dvd_nat (Dvd.intro_left _ rfl))
  exact (Ctx.mk hp hq hr hpq hpr hqr hpodd hqodd hrodd ha rfl rfl hH).elim

end OreQ7

theorem OMA.solution : OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := OreQ7.step_H1
