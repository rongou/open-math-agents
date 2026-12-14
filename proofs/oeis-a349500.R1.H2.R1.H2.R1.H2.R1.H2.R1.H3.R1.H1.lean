import OMAReductions.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Step oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1
-- Credit: @chinwas

/-!
# No odd harmonic number has the form `p^a q¹² r`

Step `H1` of the reduction
`oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1`: if `p, q, r`
are distinct odd primes and `a ≥ 12`, then `n = p^a q¹² r` is not harmonic, that is,
`σ(n) ∤ n τ(n)`.

## Method

Write `A = σ(p^a) = 1 + p + ⋯ + p^a`, `B = σ(q¹²) = q¹² + q¹¹ + ⋯ + 1`, `C = r + 1` and
`T = τ(n) = 26(a + 1)`, and suppose `A B C H = p^a q¹² r T` (`Ctx`). Then `0 < H < T`, and a prime
above `T` is prime to `H` and to `T`. No prime equals `T`, so each of `p, q, r` is below or above
`T`; `Ctx.elim` treats the cases. A prime dividing `B` is `13` or `1` modulo `13` (`p_mod13`), and
`169 ∤ B` (`B13_not169`).

* `p > T`:
  * `q, r > T`: `H ∣ T`, so `σ(n) ≥ 2 n`, but `σ(n) / n < 2` (`cfg_bbb`).
  * `q > T > r`: `A = q¹² u`, `B = p^a v`, and the abundancies force `u = v = 1`, which is
    impossible (`cfg_bbs`).
  * `q, r < T`: `p^a ∣ B < T¹² < p¹²` (`cfg_bss`).
  * `q < T < r`, `r ∣ A`: `gcd(p^a, r + 1)² ≤ p^(a+1)` gives `a ≤ 23` and `B / gcd(B, T) = p^j`
    with `6 ≤ j ≤ 11`, and the kernel tries these (`ok12i`). `r ∣ B`: `A ∣ q¹² T < p¹³` forces
    `a = 12` and `p ≤ 547`, and `σ(p¹²) ∤ 338 q¹²` (`ok12ii_true`).
* `p < T < q`:
  * `r < T`: `A = q¹² u` with `u ∣ r T`, and `gcd(B, p^a) ∣ q + (p - 1) u` (`undec_cong`) makes
    `B ≤ gcd(B, p^a) r T` too small (`cfg_qbs`).
  * `r > T`: then `r > q` (`r_gt_q`), and the abundancy identity gives `q < 3 p T`
    (`q_lt_3pT`). If `r ∣ B`, `A / gcd(A, T) = q^α` with `1 ≤ α ≤ 12` (`M_pow`), the kernel
    extracts `q`, and `r = B / gcd(B, p^a T)` (`bb_rB`). If `r ∣ A`, `gcd(B, p^a) > T¹¹ > 3 p T`
    (`bb_rA`), and `lift_case` applies.
* `p, q < T` (`cfg_pq`):
  * `r ∣ A` (`pq_rA`): `p ∣ B`, since otherwise `p^a ≤ p H² < p T²` (`pa_le_G`); so `p = 13` or
    `p ≡ 1 (mod 26)`. If `r > T` and `gcd(p^a, B) > 3 p T`, `lift_case` applies. Otherwise
    `p^a < T¹⁴` (`pq_bound`), and the kernel runs over the odd `q < T` (`okPQ`):
    `A / gcd(A, q¹² T)` is `r` or `1`; in the second case `r < T`.
  * `r ∤ A` (`pq_rB`): `A ∣ q¹² T`, so `A / gcd(A, T) = q^α` with `1 ≤ α ≤ 12` (`M_pow`), and the
    kernel extracts `q`; then `r = B / gcd(B, p^a T)` if `r > T`, and every `r < T` is tried.

`lift_case`: `r ∣ A`, `q < 3 p T` and `gcd(B, p^a) > 3 p T` give `p ≠ 13`, `p ≡ 1 (mod 13)` and
`q¹³ ≡ 1` modulo a power `p^k > 3 p T`, so `q` is the lift of a thirteenth root of `1` modulo `p`
(`lift_unique`), and `r = A / gcd(A, q¹² T)`. Here `p^a < 3²⁴ p²⁵ T²⁶` (`rA_bound`), so `a ≤ 81`
and `p < 2132`; the kernel computes the lifts for every `p ≡ 1 (mod 26)` in that range with no
divisor `d ≤ √p` (`lift_all`).

The searches together cover `12 ≤ a ≤ 119` (`srch`). Roots in the kernel use Newton's method
(`iroot`) and every result is checked (`rootOK`); lifts use repeated squaring (`powMod`) and are
checked too.
-/
namespace OreQ12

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

/-! ## `B = σ(q¹²) = q¹² + q¹¹ + ⋯ + q + 1` -/

def B13 (q : ℕ) : ℕ :=
  q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q + q * q * q * q * q * q * q + q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1

theorem B13_geom {q : ℕ} (hq : 1 ≤ q) : (q - 1) * B13 q + 1 = q * q * q * q * q * q * q * q * q * q * q * q * q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel, B13]
  ring

theorem B13_cop (q : ℕ) : Nat.Coprime (B13 q) q := by
  rw [show B13 q = (q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q + q * q * q * q * q * q * q + q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1) * q + 1 by
    rw [B13]; ring]
  exact (Nat.coprime_mul_right_add_left 1 q _).2 (Nat.coprime_one_left q)

theorem B13_gt (q : ℕ) : q * q * q * q * q * q * q * q * q * q * q * q < B13 q := by rw [B13]; omega

theorem B13_pos (q : ℕ) : 0 < B13 q := by rw [B13]; omega

theorem B13_le {q : ℕ} (hq : 2 ≤ q) : B13 q ≤ 2 * (q * q * q * q * q * q * q * q * q * q * q * q) := by
  have h1 : q * 2 ≤ q * q := Nat.mul_le_mul_left (q) hq
  have h2 : q * q * 2 ≤ q * q * q := Nat.mul_le_mul_left (q * q) hq
  have h3 : q * q * q * 2 ≤ q * q * q * q := Nat.mul_le_mul_left (q * q * q) hq
  have h4 : q * q * q * q * 2 ≤ q * q * q * q * q := Nat.mul_le_mul_left (q * q * q * q) hq
  have h5 : q * q * q * q * q * 2 ≤ q * q * q * q * q * q := Nat.mul_le_mul_left (q * q * q * q * q) hq
  have h6 : q * q * q * q * q * q * 2 ≤ q * q * q * q * q * q * q := Nat.mul_le_mul_left (q * q * q * q * q * q) hq
  have h7 : q * q * q * q * q * q * q * 2 ≤ q * q * q * q * q * q * q * q := Nat.mul_le_mul_left (q * q * q * q * q * q * q) hq
  have h8 : q * q * q * q * q * q * q * q * 2 ≤ q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left (q * q * q * q * q * q * q * q) hq
  have h9 : q * q * q * q * q * q * q * q * q * 2 ≤ q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left (q * q * q * q * q * q * q * q * q) hq
  have h10 : q * q * q * q * q * q * q * q * q * q * 2 ≤ q * q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left (q * q * q * q * q * q * q * q * q * q) hq
  have h11 : q * q * q * q * q * q * q * q * q * q * q * 2 ≤ q * q * q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left (q * q * q * q * q * q * q * q * q * q * q) hq
  rw [B13]
  omega

theorem B13_lt {q : ℕ} (hq : 1 ≤ q) : B13 q < (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) := by
  have e : (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) =
      B13 q + (11 * (q * q * q * q * q * q * q * q * q * q * q) + 65 * (q * q * q * q * q * q * q * q * q * q) + 219 * (q * q * q * q * q * q * q * q * q) + 494 * (q * q * q * q * q * q * q * q) + 791 * (q * q * q * q * q * q * q) + 923 * (q * q * q * q * q * q) + 791 * (q * q * q * q * q) + 494 * (q * q * q * q) + 219 * (q * q * q) + 65 * (q * q) + 11 * q) := by rw [B13]; ring
  omega

theorem B13_not169 (q : ℕ) : ¬ 169 ∣ B13 q := by
  intro h
  have key : ∀ x : ZMod 169, x * x * x * x * x * x * x * x * x * x * x * x + x * x * x * x * x * x * x * x * x * x * x + x * x * x * x * x * x * x * x * x * x + x * x * x * x * x * x * x * x * x + x * x * x * x * x * x * x * x + x * x * x * x * x * x * x + x * x * x * x * x * x + x * x * x * x * x + x * x * x * x + x * x * x + x * x + x + 1 ≠ 0 := by
    decide +kernel
  apply key (q : ZMod 169)
  have h0 := (ZMod.natCast_eq_zero_iff (B13 q) 169).2 h
  rw [B13] at h0
  push_cast at h0
  exact h0

/-- `g ∣ B` and `g ∣ m q¹² + 1` give `g ∣ q + m`. -/
theorem undec_cong {g q m : ℕ} (h1 : g ∣ B13 q) (h2 : g ∣ m * (q * q * q * q * q * q * q * q * q * q * q * q) + 1) :
    g ∣ q + m := by
  have i1 : (g : ℤ) ∣ (B13 q : ℤ) := by exact_mod_cast h1
  have i2 : (g : ℤ) ∣ (m : ℤ) * (q * q * q * q * q * q * q * q * q * q * q * q) + 1 := by exact_mod_cast h2
  have i3 : (g : ℤ) ∣ (q : ℤ) + m := by
    have e : (q : ℤ) + m =
        q * ((m : ℤ) * (q * q * q * q * q * q * q * q * q * q * q * q) + 1) - (m : ℤ) * (q - 1) * (B13 q : ℤ) := by
      rw [B13]; push_cast; ring
    rw [e]
    exact dvd_sub (Dvd.dvd.mul_left i2 _) (Dvd.dvd.mul_left i1 _)
  exact_mod_cast i3

/-- Thirteenth roots of `1` modulo `p^k` (`p ≠ 13` prime) are fixed by their residue modulo `p`. -/
theorem lift_unique {p k : ℕ} {x w : ℤ} (hp : p.Prime) (hp13 : p ≠ 13)
    (hx : (p : ℤ) ^ k ∣ x ^ 13 - 1) (hw : (p : ℤ) ^ k ∣ w ^ 13 - 1) (hxw : (p : ℤ) ∣ x - w)
    (hpx : ¬ (p : ℤ) ∣ x) : (p : ℤ) ^ k ∣ x - w := by
  obtain ⟨S, hS⟩ : ∃ S : ℤ, S = x ^ 12 + x ^ 11 * w + x ^ 10 * w ^ 2 + x ^ 9 * w ^ 3 + x ^ 8 * w ^ 4 + x ^ 7 * w ^ 5 + x ^ 6 * w ^ 6 + x ^ 5 * w ^ 7 + x ^ 4 * w ^ 8 + x ^ 3 * w ^ 9 + x ^ 2 * w ^ 10 + x * w ^ 11 + w ^ 12 := ⟨_, rfl⟩
  have e1 : (x - w) * S = (x ^ 13 - 1) - (w ^ 13 - 1) := by rw [hS]; ring
  have e2 : 13 * x ^ 12 = S + (x - w) * (12 * x ^ 11 + 11 * x ^ 10 * w + 10 * x ^ 9 * w ^ 2 + 9 * x ^ 8 * w ^ 3 + 8 * x ^ 7 * w ^ 4 + 7 * x ^ 6 * w ^ 5 + 6 * x ^ 5 * w ^ 6 + 5 * x ^ 4 * w ^ 7 + 4 * x ^ 3 * w ^ 8 + 3 * x ^ 2 * w ^ 9 + 2 * x * w ^ 10 + w ^ 11) := by
    rw [hS]; ring
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpS : ¬ (p : ℤ) ∣ S := by
    intro h
    have h13 : (p : ℤ) ∣ 13 * x ^ 12 := by rw [e2]; exact dvd_add h (Dvd.dvd.mul_right hxw _)
    rcases hpp.dvd_or_dvd h13 with h | h
    · have : p ∣ 13 := by exact_mod_cast h
      exact hp13 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 this)
    · exact hpx (hpp.dvd_of_dvd_pow h)
  have hcop : IsCoprime ((p : ℤ) ^ k) S := by
    have : IsCoprime (p : ℤ) S := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
      exact (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => hpS (Int.ofNat_dvd_left.2 h))
    exact this.pow_left
  have h3 : (p : ℤ) ^ k ∣ (x - w) * S := by
    rw [e1]; exact dvd_sub hx hw
  exact hcop.dvd_of_dvd_mul_right h3

/-- A prime `p ≠ 13` dividing `B` is `1` modulo `13` (`q` has order `13` modulo `p`). -/
theorem p_mod13 {p q : ℕ} (hp : p.Prime) (hp13 : p ≠ 13) (hd : p ∣ B13 q) : p % 13 = 1 := by
  have := Fact.mk hp
  have h0 : ((B13 q : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  have hB : (q : ZMod p) ^ 12 + (q : ZMod p) ^ 11 + (q : ZMod p) ^ 10 + (q : ZMod p) ^ 9 + (q : ZMod p) ^ 8 + (q : ZMod p) ^ 7 + (q : ZMod p) ^ 6 + (q : ZMod p) ^ 5 + (q : ZMod p) ^ 4 + (q : ZMod p) ^ 3 + (q : ZMod p) ^ 2 + (q : ZMod p) + 1 = 0 := by
    rw [B13] at h0
    push_cast at h0
    linear_combination h0
  have hx13 : (q : ZMod p) ^ 13 = 1 := by linear_combination ((q : ZMod p) - 1) * hB
  have hx1 : (q : ZMod p) ≠ 1 := by
    intro h1
    rw [h1] at hB
    have h13 : ((13 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination hB
    have : p ∣ 13 := (ZMod.natCast_eq_zero_iff _ _).1 h13
    exact hp13 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 this)
  have hx0 : (q : ZMod p) ≠ 0 := by
    intro h
    rw [h] at hx13
    simp at hx13
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hord : orderOf (q : ZMod p) = 13 := orderOf_eq_prime hx13 hx1
  have hdvd : orderOf (q : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hx0
  rw [hord] at hdvd
  have := hp.two_le
  omega

/-- A prime that is `1` modulo `13` is at least `53`. -/
theorem p53 {p : ℕ} (hp : p.Prime) (h13 : p % 13 = 1) : 53 ≤ p := by
  by_contra hc
  have hp2 := hp.two_le
  have : p = 14 ∨ p = 27 ∨ p = 40 := by omega
  rcases this with rfl | rfl | rfl <;> norm_num at hp

/-- `3^a > 26 (a + 1)` for `a ≥ 12`. -/
theorem pow3_big : ∀ a, 12 ≤ a → 26 * (a + 1) < 3 ^ a := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    rw [pow_succ]
    omega

/-! ## The finite search

The search runs in the kernel. Integer roots are computed by Newton's method (`iroot`) and every
use is guarded by a check (`rootOK`); lifts of thirteenth roots of `1` are computed by repeated
squaring (`powMod`) and checked too, so none of these needs a proof. -/

/-- `f x && f (x + 2) && ⋯` (`n` terms). -/
def allOdd (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | x, n + 1 => f x && allOdd f (x + 2) n

/-- `f x && f (x + 1) && ⋯` (`n` terms). -/
def allFrom (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | x, n + 1 => f x && allFrom f (x + 1) n

/-- `f x && f (x + 26) && ⋯` (`n` terms). -/
def all26 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | x, n + 1 => f x && all26 f (x + 26) n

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

/-- `(q, r)` is not admissible, or `A B (r + 1) ∤ p^a q¹² r T` (`Pa` stands for `p^a`). -/
def chk (p Pa A T q r : ℕ) : Bool :=
  q % 2 == 0 || r % 2 == 0 || q < 3 || r < 3 || q == r || q == p || r == p ||
    Pa * (q * q * q * q * q * q * q * q * q * q * q * q) * r * T % (A * B13 q * (r + 1)) != 0

/-- `p, q < T`, `r ∣ A`: `A / gcd(A, q¹² T)` is `r`, or it is `1` and then `r < T` or
`r = B / gcd(B, p^a T)`. -/
def okPQ (p Pa A T : ℕ) : Bool :=
  allOdd (fun q => if A / Nat.gcd A (q * q * q * q * q * q * q * q * q * q * q * q * T) == 1 then
      allOdd (fun r => chk p Pa A T q r) 3 (T / 2 - 1) &&
        chk p Pa A T q (B13 q / Nat.gcd (B13 q) (Pa * T))
    else chk p Pa A T q (A / Nat.gcd A (q * q * q * q * q * q * q * q * q * q * q * q * T))) 3 (T / 2 - 1)

/-- `q = y`, `r ∣ B`: `r = B / gcd(B, p^a T)`. -/
def okR (p Pa A T y : ℕ) : Bool := chk p Pa A T y (B13 y / Nat.gcd (B13 y) (Pa * T))

/-- `q = y`, `r ∤ A`: `r = B / gcd(B, p^a T)` if `r > T`, and every `r < T` when `y < T`. -/
def okY (p Pa A T y : ℕ) : Bool :=
  okR p Pa A T y && (decide (T < y) || allOdd (fun r => chk p Pa A T y r) 3 (T / 2 - 1))

/-- `r ∤ A`: `M = A / gcd(A, T)` is `q^α` with `1 ≤ α ≤ 12`. -/
def okRoots (p Pa A T M : ℕ) : Bool :=
  allBelow (fun k => rootOK (k + 1) M (iroot (k + 1) M) &&
    (iroot (k + 1) M ^ (k + 1) != M || okY p Pa A T (iroot (k + 1) M))) 12

/-- `b^e % m` by repeated squaring, with fuel (used only through checks). -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f + 1, b, e, acc =>
    if e == 0 then acc else
      powMod m f (b * b % m) (e / 2) (if e % 2 == 1 then acc * b % m else acc)

/-- The least `k' ≥ k` with `p^k' > t` (fuel `f`). -/
def lexp (p t : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | f + 1, k => if p ^ k ≤ t then lexp p t f (k + 1) else k

/-- `w` is a thirteenth root of `1` modulo `pk` with `w ≡ z₀ (mod p)`, and `(w, A / gcd(A, w¹² T))`
is not a solution. -/
def okW (p Pa A T pk z0 w : ℕ) : Bool :=
  w ^ 13 % pk == 1 && w % p == z0 && w < pk &&
    chk p Pa A T w (A / Nat.gcd A (w * w * w * w * w * w * w * w * w * w * w * w * T))

/-- The lift of `z₀` modulo `p^k`, where `p^(k-1) ≤ 3 p T < p^k`. -/
def okLiftK (p z0 a T k : ℕ) : Bool :=
  decide (3 * p * T < p ^ k) && decide (p ^ (k - 1) ≤ 3 * p * T) &&
    okW p (p ^ a) (gs p a) T (p ^ k) z0 (powMod (p ^ k) 64 z0 (p ^ (k - 1)) 1)

/-- One `a` for the root `z₀`: nothing to do unless `p < T = 26 (a + 1)` and
`p^a < 3²⁴ p²⁵ T²⁶`. -/
def okLiftA (p z0 a : ℕ) : Bool :=
  decide (26 * (a + 1) ≤ p) || decide (282429536481 * p ^ 25 * (26 * (a + 1)) ^ 26 ≤ p ^ a) ||
    okLiftK p z0 a (26 * (a + 1)) (lexp p (3 * p * (26 * (a + 1))) 64 1)

/-- The `a ∈ [a₀, a₀ + n)` for the root `z₀`. -/
def okLiftZ (p z0 : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | a, n + 1 => okLiftA p z0 a && okLiftZ p z0 (a + 1) n

/-- `q < 3 p T < r`, `r ∣ A`, `p ≡ 1 (mod 13)`: `q` is the lift modulo `p^k` of a thirteenth root
`z₀` of `1` modulo `p`. Every `z₀ < p` and every `12 ≤ a ≤ 81`. -/
def okLiftP (p : ℕ) : Bool :=
  allFrom (fun z0 => z0 ^ 13 % p != 1 || okLiftZ p z0 12 70) 0 p

/-- Some `d ∈ [x, x + n)` with `d * d ≤ p` divides `p` (so `p` is not prime). -/
def anyDiv (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | x, n + 1 => (decide (x * x ≤ p) && p % x == 0) || anyDiv p (x + 1) n

/-- The lift table entry for `p`: `p` has a small divisor, or `okLiftP p`. -/
def okLiftT (p : ℕ) : Bool := anyDiv p 2 45 || okLiftP p

/-- One pair `(p, a)` with `p < T = 26 (a + 1)`: the loop over `q < T` when `p = 13` or
`p ≡ 1 (mod 26)`, unless `p^a ≥ T¹⁴`; the roots unless `p^a ≥ 3¹² p¹² T¹³`. -/
def okAP (p a : ℕ) : Bool :=
  (decide ((26 * (a + 1)) ^ 14 ≤ p ^ a) || (p != 13 && p % 26 != 1) ||
    okPQ p (p ^ a) (gs p a) (26 * (a + 1))) &&
  (decide (531441 * p ^ 12 * (26 * (a + 1)) ^ 13 ≤ p ^ a) ||
    okRoots p (p ^ a) (gs p a) (26 * (a + 1)) (gs p a / Nat.gcd (gs p a) (26 * (a + 1))))

/-- The odd `p ∈ [x, x + 2n)`, for one `a`. -/
def okAr (a x n : ℕ) : Bool := allOdd (fun p => okAP p a) x n

/-- The odd `p < T = 26 (a + 1)`, for one `a`. -/
def okA (a : ℕ) : Bool := okAr a 3 (13 * (a + 1) - 1)

def okAll (a0 : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => okA a0 && okAll (a0 + 1) k

/-- `p > T > q`, `r ∣ A`: `p^j = B / gcd(B, T)` with `j ∈ {6, …, 11}` and `r = A / gcd(A, q¹² T)`. -/
def ok12iP (a q p : ℕ) : Bool :=
  chk p (p ^ a) (gs p a) (26 * (a + 1)) q
    (gs p a / Nat.gcd (gs p a) (q * q * q * q * q * q * q * q * q * q * q * q * (26 * (a + 1))))

def ok12iM (a q M : ℕ) : Bool :=
  allBelow (fun k => rootOK (k + 6) M (iroot (k + 6) M) &&
    (iroot (k + 6) M ^ (k + 6) != M || ok12iP a q (iroot (k + 6) M))) 6

def ok12i (a : ℕ) : Bool :=
  allOdd (fun q => ok12iM a q (B13 q / Nat.gcd (B13 q) (26 * (a + 1)))) 3 (13 * (a + 1) - 1)

/-! ### What the search covers -/

theorem allOdd_spec {f : ℕ → Bool} : ∀ {x n : ℕ}, allOdd f x n = true →
    ∀ y, x ≤ y → y < x + 2 * n → y % 2 = x % 2 → f y = true
  | x, 0, _, y, h1, h2, _ => by omega
  | x, n + 1, h, y, h1, h2, h3 => by
    simp only [allOdd, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact allOdd_spec h.2 y (by omega) (by omega) (by omega)

theorem allFrom_spec {f : ℕ → Bool} : ∀ {x n : ℕ}, allFrom f x n = true →
    ∀ y, x ≤ y → y < x + n → f y = true
  | x, 0, _, y, h1, h2 => by omega
  | x, n + 1, h, y, h1, h2 => by
    simp only [allFrom, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact allFrom_spec h.2 y (by omega) (by omega)

theorem all26_spec {f : ℕ → Bool} : ∀ {x n : ℕ}, all26 f x n = true →
    ∀ y, x ≤ y → y < x + 26 * n → y % 26 = x % 26 → f y = true
  | x, 0, _, y, h1, h2, _ => by omega
  | x, n + 1, h, y, h1, h2, h3 => by
    simp only [all26, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact all26_spec h.2 y (by omega) (by omega) (by omega)

theorem allBelow_spec {f : ℕ → Bool} : ∀ {n : ℕ}, allBelow f n = true → ∀ i, i < n → f i = true
  | 0, _, i, hi => by omega
  | n + 1, h, i, hi => by
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
    · exact allBelow_spec h.1 i hlt
    · exact h.2

theorem okLiftZ_spec {p z0 : ℕ} : ∀ {a0 n : ℕ}, okLiftZ p z0 a0 n = true →
    ∀ a, a0 ≤ a → a < a0 + n → okLiftA p z0 a = true
  | a0, 0, _, a, h1, h2 => by omega
  | a0, n + 1, h, a, h1, h2 => by
    simp only [okLiftZ, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact okLiftZ_spec h.2 a (by omega) (by omega)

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
    (hd : A * B13 q * (r + 1) ∣ Pa * (q * q * q * q * q * q * q * q * q * q * q * q) * r * T)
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

/-- `M = q^(k+1)` (`k < 12`): `okY` ran for `q`. -/
theorem okRoots_k {p Pa A T M q k : ℕ} (h : okRoots p Pa A T M = true) (hk : k < 12)
    (hM : M = q ^ (k + 1)) : okY p Pa A T q = true := by
  have h1 := allBelow_spec h k hk
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h1
  obtain ⟨hr, h2⟩ := h1
  have hy : iroot (k + 1) M = q := rootOK_eq (by omega) hr hM.symm
  rw [hy] at h2
  rcases h2 with h2 | h2
  · exact absurd hM.symm h2
  · exact h2

/-- `M = y^(j+6)` (`j < 6`): `ok12iP` ran for `y`. -/
theorem ok12iM_spec {a q M y j : ℕ} (h : ok12iM a q M = true) (hj : j < 6)
    (hM : M = y ^ (j + 6)) : ok12iP a q y = true := by
  have h1 := allBelow_spec h j hj
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h1
  obtain ⟨hr, h2⟩ := h1
  have hy : iroot (j + 6) M = y := rootOK_eq (by omega) hr hM.symm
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

theorem pow_big0 : ∀ M, 11 ≤ M → (26 * (M + 2)) ^ 2 ≤ 3 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : (26 * (M + 1 + 2)) ^ 2 ≤ 3 * (26 * (M + 2)) ^ 2 := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 11 := ⟨M - 11, by omega⟩
      ring_nf
      omega
    have e : 3 ^ (M + 1) = 3 * 3 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

theorem pow_big1 : ∀ M, 38 ≤ M → (26 * (M + 1)) ^ 14 ≤ 13 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : (26 * (M + 1 + 1)) ^ 14 ≤ 13 * (26 * (M + 1)) ^ 14 := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 38 := ⟨M - 38, by omega⟩
      ring_nf
      omega
    have e : 13 ^ (M + 1) = 13 * 13 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

/-- `p ≥ 13` and `p^a < T¹⁴` give `a ≤ 37`. -/
theorem a_le1 {p a : ℕ} (hp : 13 ≤ p) (h : p ^ a < (26 * (a + 1)) ^ 14) : a ≤ 37 := by
  by_contra hc
  have h2 : 13 ^ a ≤ p ^ a := Nat.pow_le_pow_left hp a
  have h3 := pow_big1 a (by omega)
  omega

theorem pow_big3 : ∀ M, 108 ≤ M → 531441 * (26 * (M + 13)) ^ 13 ≤ 3 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : 531441 * (26 * (M + 1 + 13)) ^ 13 ≤ 3 * (531441 * (26 * (M + 13)) ^ 13) := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 108 := ⟨M - 108, by omega⟩
      ring_nf
      omega
    have e : 3 ^ (M + 1) = 3 * 3 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

/-- `p^a < 3¹² p¹² T¹³` gives `a ≤ 119`. -/
theorem a_le3 {p a : ℕ} (hp3 : 3 ≤ p) (h : p ^ a < 531441 * p ^ 12 * (26 * (a + 1)) ^ 13) :
    a ≤ 119 := by
  by_contra hc
  obtain ⟨M, rfl⟩ : ∃ M, a = M + 12 := ⟨a - 12, by omega⟩
  rw [pow_add, show M + 12 + 1 = M + 13 by ring,
    show 531441 * p ^ 12 * (26 * (M + 13)) ^ 13 = p ^ 12 * (531441 * (26 * (M + 13)) ^ 13) by ring,
    mul_comm] at h
  have h1 : p ^ M < 531441 * (26 * (M + 13)) ^ 13 := Nat.lt_of_mul_lt_mul_left h
  have h2 : 3 ^ M ≤ p ^ M := Nat.pow_le_pow_left hp3 M
  have h3 := pow_big3 M (by omega)
  omega

theorem pow_big4 : ∀ M, 57 ≤ M → 282429536481 * (26 * (M + 26)) ^ 26 ≤ 53 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : 282429536481 * (26 * (M + 1 + 26)) ^ 26 ≤ 53 * (282429536481 * (26 * (M + 26)) ^ 26) := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 57 := ⟨M - 57, by omega⟩
      ring_nf
      omega
    have e : 53 ^ (M + 1) = 53 * 53 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

/-- `p ≥ 53` and `p^a < 3²⁴ p²⁵ T²⁶` give `a ≤ 81`. -/
theorem a_le4 {p a : ℕ} (hp : 53 ≤ p) (h : p ^ a < 282429536481 * p ^ 25 * (26 * (a + 1)) ^ 26) :
    a ≤ 81 := by
  by_contra hc
  obtain ⟨M, rfl⟩ : ∃ M, a = M + 25 := ⟨a - 25, by omega⟩
  rw [pow_add, show M + 25 + 1 = M + 26 by ring,
    show 282429536481 * p ^ 25 * (26 * (M + 26)) ^ 26 = p ^ 25 * (282429536481 * (26 * (M + 26)) ^ 26) by
      ring] at h
  have h1 : p ^ M < 282429536481 * (26 * (M + 26)) ^ 26 :=
    Nat.lt_of_mul_lt_mul_left (by rw [mul_comm] at h; exact h)
  have h2 : 53 ^ M ≤ p ^ M := Nat.pow_le_pow_left hp M
  have h3 := pow_big4 M (by omega)
  omega

/-! ### The kernel searches -/

/-- `12 ≤ a ≤ 14`. -/
theorem srchA {a p : ℕ} (hlo : 12 ≤ a) (hhi : a ≤ 14) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 26 * (a + 1)) : okAP p a = true := by
  have c1 : okAr 12 3 116 = true := by decide +kernel
  have c2 : okAr 12 235 52 = true := by decide +kernel
  have c3 : okAr 13 3 111 = true := by decide +kernel
  have c4 : okAr 13 225 70 = true := by decide +kernel
  have c5 : okAr 14 3 103 = true := by decide +kernel
  have c6 : okAr 14 209 91 = true := by decide +kernel
  rcases Nat.lt_or_ge a 13 with h1 | h1
  · obtain rfl : a = 12 := by omega
    rcases Nat.lt_or_ge p 235 with g1 | g1
    · exact allOdd_spec c1 p hp3 (by omega) (by omega)
    exact allOdd_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge a 14 with h3 | h3
  · obtain rfl : a = 13 := by omega
    rcases Nat.lt_or_ge p 225 with g3 | g3
    · exact allOdd_spec c3 p hp3 (by omega) (by omega)
    exact allOdd_spec c4 p g3 (by omega) (by omega)
  obtain rfl : a = 14 := by omega
  rcases Nat.lt_or_ge p 209 with g5 | g5
  · exact allOdd_spec c5 p hp3 (by omega) (by omega)
  exact allOdd_spec c6 p g5 (by omega) (by omega)

/-- `15 ≤ a ≤ 17`. -/
theorem srchB {a p : ℕ} (hlo : 15 ≤ a) (hhi : a ≤ 17) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 26 * (a + 1)) : okAP p a = true := by
  have c1 : okAr 15 3 103 = true := by decide +kernel
  have c2 : okAr 15 209 104 = true := by decide +kernel
  have c3 : okAr 16 3 100 = true := by decide +kernel
  have c4 : okAr 16 203 120 = true := by decide +kernel
  have c5 : okAr 17 3 111 = true := by decide +kernel
  have c6 : okAr 17 225 122 = true := by decide +kernel
  rcases Nat.lt_or_ge a 16 with h1 | h1
  · obtain rfl : a = 15 := by omega
    rcases Nat.lt_or_ge p 209 with g1 | g1
    · exact allOdd_spec c1 p hp3 (by omega) (by omega)
    exact allOdd_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge a 17 with h3 | h3
  · obtain rfl : a = 16 := by omega
    rcases Nat.lt_or_ge p 203 with g3 | g3
    · exact allOdd_spec c3 p hp3 (by omega) (by omega)
    exact allOdd_spec c4 p g3 (by omega) (by omega)
  obtain rfl : a = 17 := by omega
  rcases Nat.lt_or_ge p 225 with g5 | g5
  · exact allOdd_spec c5 p hp3 (by omega) (by omega)
  exact allOdd_spec c6 p g5 (by omega) (by omega)

/-- `18 ≤ a ≤ 20`. -/
theorem srchC {a p : ℕ} (hlo : 18 ≤ a) (hhi : a ≤ 20) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 26 * (a + 1)) : okAP p a = true := by
  have c1 : okAr 18 3 143 = true := by decide +kernel
  have c2 : okAr 18 289 103 = true := by decide +kernel
  have c3 : okAr 19 3 159 = true := by decide +kernel
  have c4 : okAr 19 321 100 = true := by decide +kernel
  have c5 : okAr 20 3 155 = true := by decide +kernel
  have c6 : okAr 20 313 117 = true := by decide +kernel
  rcases Nat.lt_or_ge a 19 with h1 | h1
  · obtain rfl : a = 18 := by omega
    rcases Nat.lt_or_ge p 289 with g1 | g1
    · exact allOdd_spec c1 p hp3 (by omega) (by omega)
    exact allOdd_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge a 20 with h3 | h3
  · obtain rfl : a = 19 := by omega
    rcases Nat.lt_or_ge p 321 with g3 | g3
    · exact allOdd_spec c3 p hp3 (by omega) (by omega)
    exact allOdd_spec c4 p g3 (by omega) (by omega)
  obtain rfl : a = 20 := by omega
  rcases Nat.lt_or_ge p 313 with g5 | g5
  · exact allOdd_spec c5 p hp3 (by omega) (by omega)
  exact allOdd_spec c6 p g5 (by omega) (by omega)

/-- `21 ≤ a ≤ 23`. -/
theorem srchD {a p : ℕ} (hlo : 21 ≤ a) (hhi : a ≤ 23) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 26 * (a + 1)) : okAP p a = true := by
  have c1 : okAr 21 3 174 = true := by decide +kernel
  have c2 : okAr 21 351 111 = true := by decide +kernel
  have c3 : okAr 22 3 171 = true := by decide +kernel
  have c4 : okAr 22 345 127 = true := by decide +kernel
  have c5 : okAr 23 3 193 = true := by decide +kernel
  have c6 : okAr 23 389 118 = true := by decide +kernel
  rcases Nat.lt_or_ge a 22 with h1 | h1
  · obtain rfl : a = 21 := by omega
    rcases Nat.lt_or_ge p 351 with g1 | g1
    · exact allOdd_spec c1 p hp3 (by omega) (by omega)
    exact allOdd_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge a 23 with h3 | h3
  · obtain rfl : a = 22 := by omega
    rcases Nat.lt_or_ge p 345 with g3 | g3
    · exact allOdd_spec c3 p hp3 (by omega) (by omega)
    exact allOdd_spec c4 p g3 (by omega) (by omega)
  obtain rfl : a = 23 := by omega
  rcases Nat.lt_or_ge p 389 with g5 | g5
  · exact allOdd_spec c5 p hp3 (by omega) (by omega)
  exact allOdd_spec c6 p g5 (by omega) (by omega)

/-- `24 ≤ a ≤ 26`. -/
theorem srchE {a p : ℕ} (hlo : 24 ≤ a) (hhi : a ≤ 26) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 26 * (a + 1)) : okAP p a = true := by
  have c1 : okAr 24 3 191 = true := by decide +kernel
  have c2 : okAr 24 385 133 = true := by decide +kernel
  have c3 : okAr 25 3 189 = true := by decide +kernel
  have c4 : okAr 25 381 148 = true := by decide +kernel
  have c5 : okAr 26 3 186 = true := by decide +kernel
  have c6 : okAr 26 375 164 = true := by decide +kernel
  rcases Nat.lt_or_ge a 25 with h1 | h1
  · obtain rfl : a = 24 := by omega
    rcases Nat.lt_or_ge p 385 with g1 | g1
    · exact allOdd_spec c1 p hp3 (by omega) (by omega)
    exact allOdd_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge a 26 with h3 | h3
  · obtain rfl : a = 25 := by omega
    rcases Nat.lt_or_ge p 381 with g3 | g3
    · exact allOdd_spec c3 p hp3 (by omega) (by omega)
    exact allOdd_spec c4 p g3 (by omega) (by omega)
  obtain rfl : a = 26 := by omega
  rcases Nat.lt_or_ge p 375 with g5 | g5
  · exact allOdd_spec c5 p hp3 (by omega) (by omega)
  exact allOdd_spec c6 p g5 (by omega) (by omega)

/-- `27 ≤ a ≤ 31`. -/
theorem srchF {a p : ℕ} (hlo : 27 ≤ a) (hhi : a ≤ 31) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 26 * (a + 1)) : okAP p a = true := by
  have c1 : okAr 27 3 184 = true := by decide +kernel
  have c2 : okAr 27 371 179 = true := by decide +kernel
  have c3 : okAr 28 3 182 = true := by decide +kernel
  have c4 : okAr 28 367 194 = true := by decide +kernel
  have c5 : okAll 29 1 = true := by decide +kernel
  have c6 : okAll 30 1 = true := by decide +kernel
  have c7 : okAll 31 1 = true := by decide +kernel
  rcases Nat.lt_or_ge a 28 with h1 | h1
  · obtain rfl : a = 27 := by omega
    rcases Nat.lt_or_ge p 371 with g1 | g1
    · exact allOdd_spec c1 p hp3 (by omega) (by omega)
    exact allOdd_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge a 29 with h3 | h3
  · obtain rfl : a = 28 := by omega
    rcases Nat.lt_or_ge p 367 with g3 | g3
    · exact allOdd_spec c3 p hp3 (by omega) (by omega)
    exact allOdd_spec c4 p g3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 30 with h5 | h5
  · exact allOdd_spec (okAll_spec c5 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 31 with h6 | h6
  · exact allOdd_spec (okAll_spec c6 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c7 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- `32 ≤ a ≤ 58`. -/
theorem srchG {a p : ℕ} (hlo : 32 ≤ a) (hhi : a ≤ 58) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 26 * (a + 1)) : okAP p a = true := by
  have c1 : okAll 32 2 = true := by decide +kernel
  have c2 : okAll 34 2 = true := by decide +kernel
  have c3 : okAll 36 4 = true := by decide +kernel
  have c4 : okAll 40 9 = true := by decide +kernel
  have c5 : okAll 49 10 = true := by decide +kernel
  rcases Nat.lt_or_ge a 34 with h1 | h1
  · exact allOdd_spec (okAll_spec c1 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 36 with h2 | h2
  · exact allOdd_spec (okAll_spec c2 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 40 with h3 | h3
  · exact allOdd_spec (okAll_spec c3 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 49 with h4 | h4
  · exact allOdd_spec (okAll_spec c4 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c5 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- `59 ≤ a ≤ 100`. -/
theorem srchH {a p : ℕ} (hlo : 59 ≤ a) (hhi : a ≤ 100) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 26 * (a + 1)) : okAP p a = true := by
  have c1 : okAll 59 10 = true := by decide +kernel
  have c2 : okAll 69 9 = true := by decide +kernel
  have c3 : okAll 78 8 = true := by decide +kernel
  have c4 : okAll 86 8 = true := by decide +kernel
  have c5 : okAll 94 7 = true := by decide +kernel
  rcases Nat.lt_or_ge a 69 with h1 | h1
  · exact allOdd_spec (okAll_spec c1 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 78 with h2 | h2
  · exact allOdd_spec (okAll_spec c2 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 86 with h3 | h3
  · exact allOdd_spec (okAll_spec c3 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 94 with h4 | h4
  · exact allOdd_spec (okAll_spec c4 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c5 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- `101 ≤ a ≤ 119`. -/
theorem srchI {a p : ℕ} (hlo : 101 ≤ a) (hhi : a ≤ 119) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 26 * (a + 1)) : okAP p a = true := by
  have c1 : okAll 101 7 = true := by decide +kernel
  have c2 : okAll 108 6 = true := by decide +kernel
  have c3 : okAll 114 6 = true := by decide +kernel
  rcases Nat.lt_or_ge a 108 with h1 | h1
  · exact allOdd_spec (okAll_spec c1 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 114 with h2 | h2
  · exact allOdd_spec (okAll_spec c2 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact allOdd_spec (okAll_spec c3 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- Every pair `(p, a)` with odd `p < T` and `12 ≤ a ≤ 119`. -/
theorem srch {a p : ℕ} (hlo : 12 ≤ a) (hhi : a ≤ 119) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 26 * (a + 1)) : okAP p a = true := by
  rcases Nat.lt_or_ge a 15 with h | h
  · exact srchA (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 18 with h | h
  · exact srchB (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 21 with h | h
  · exact srchC (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 24 with h | h
  · exact srchD (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 27 with h | h
  · exact srchE (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 32 with h | h
  · exact srchF (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 59 with h | h
  · exact srchG (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 101 with h | h
  · exact srchH (by omega) (by omega) hp3 hpo hpT
  exact srchI (by omega) (by omega) hp3 hpo hpT

/-- The lift table for `53 ≤ p < 131`. -/
theorem liftTA {p : ℕ} (hlo : 53 ≤ p) (hhi : p < 131) (h26 : p % 26 = 1) :
    okLiftT p = true := by
  have c1 : all26 okLiftT 53 1 = true := by decide +kernel
  have c2 : all26 okLiftT 79 1 = true := by decide +kernel
  have c3 : all26 okLiftT 105 1 = true := by decide +kernel
  rcases Nat.lt_or_ge p 79 with g1 | g1
  · exact all26_spec c1 p hlo (by omega) (by omega)
  rcases Nat.lt_or_ge p 105 with g2 | g2
  · exact all26_spec c2 p g1 (by omega) (by omega)
  exact all26_spec c3 p g2 (by omega) (by omega)

/-- The lift table for `131 ≤ p < 313`. -/
theorem liftTB {p : ℕ} (hlo : 131 ≤ p) (hhi : p < 313) (h26 : p % 26 = 1) :
    okLiftT p = true := by
  have c1 : all26 okLiftT 131 1 = true := by decide +kernel
  have c2 : all26 okLiftT 157 1 = true := by decide +kernel
  have c3 : all26 okLiftT 183 5 = true := by decide +kernel
  rcases Nat.lt_or_ge p 157 with g1 | g1
  · exact all26_spec c1 p hlo (by omega) (by omega)
  rcases Nat.lt_or_ge p 183 with g2 | g2
  · exact all26_spec c2 p g1 (by omega) (by omega)
  exact all26_spec c3 p g2 (by omega) (by omega)

/-- The lift table for `313 ≤ p < 521`. -/
theorem liftTC {p : ℕ} (hlo : 313 ≤ p) (hhi : p < 521) (h26 : p % 26 = 1) :
    okLiftT p = true := by
  have c1 : all26 okLiftT 313 1 = true := by decide +kernel
  have c2 : all26 okLiftT 339 4 = true := by decide +kernel
  have c3 : all26 okLiftT 443 1 = true := by decide +kernel
  have c4 : all26 okLiftT 469 2 = true := by decide +kernel
  rcases Nat.lt_or_ge p 339 with g1 | g1
  · exact all26_spec c1 p hlo (by omega) (by omega)
  rcases Nat.lt_or_ge p 443 with g2 | g2
  · exact all26_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge p 469 with g3 | g3
  · exact all26_spec c3 p g2 (by omega) (by omega)
  exact all26_spec c4 p g3 (by omega) (by omega)

/-- The lift table for `521 ≤ p < 677`. -/
theorem liftTD {p : ℕ} (hlo : 521 ≤ p) (hhi : p < 677) (h26 : p % 26 = 1) :
    okLiftT p = true := by
  have c1 : all26 okLiftT 521 1 = true := by decide +kernel
  have c2 : all26 okLiftT 547 1 = true := by decide +kernel
  have c3 : all26 okLiftT 573 1 = true := by decide +kernel
  have c4 : all26 okLiftT 599 1 = true := by decide +kernel
  have c5 : all26 okLiftT 625 2 = true := by decide +kernel
  rcases Nat.lt_or_ge p 547 with g1 | g1
  · exact all26_spec c1 p hlo (by omega) (by omega)
  rcases Nat.lt_or_ge p 573 with g2 | g2
  · exact all26_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge p 599 with g3 | g3
  · exact all26_spec c3 p g2 (by omega) (by omega)
  rcases Nat.lt_or_ge p 625 with g4 | g4
  · exact all26_spec c4 p g3 (by omega) (by omega)
  exact all26_spec c5 p g4 (by omega) (by omega)

/-- The lift table for `677 ≤ p < 1041`. -/
theorem liftTE {p : ℕ} (hlo : 677 ≤ p) (hhi : p < 1041) (h26 : p % 26 = 1) :
    okLiftT p = true := by
  have c1 : all26 okLiftT 677 1 = true := by decide +kernel
  have c2 : all26 okLiftT 703 6 = true := by decide +kernel
  have c3 : all26 okLiftT 859 1 = true := by decide +kernel
  have c4 : all26 okLiftT 885 1 = true := by decide +kernel
  have c5 : all26 okLiftT 911 1 = true := by decide +kernel
  have c6 : all26 okLiftT 937 4 = true := by decide +kernel
  rcases Nat.lt_or_ge p 703 with g1 | g1
  · exact all26_spec c1 p hlo (by omega) (by omega)
  rcases Nat.lt_or_ge p 859 with g2 | g2
  · exact all26_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge p 885 with g3 | g3
  · exact all26_spec c3 p g2 (by omega) (by omega)
  rcases Nat.lt_or_ge p 911 with g4 | g4
  · exact all26_spec c4 p g3 (by omega) (by omega)
  rcases Nat.lt_or_ge p 937 with g5 | g5
  · exact all26_spec c5 p g4 (by omega) (by omega)
  exact all26_spec c6 p g5 (by omega) (by omega)

/-- The lift table for `1041 ≤ p < 2003`. -/
theorem liftTF {p : ℕ} (hlo : 1041 ≤ p) (hhi : p < 2003) (h26 : p % 26 = 1) :
    okLiftT p = true := by
  have c1 : all26 okLiftT 1041 5 = true := by decide +kernel
  have c2 : all26 okLiftT 1171 2 = true := by decide +kernel
  have c3 : all26 okLiftT 1223 1 = true := by decide +kernel
  have c4 : all26 okLiftT 1249 3 = true := by decide +kernel
  have c5 : all26 okLiftT 1327 20 = true := by decide +kernel
  have c6 : all26 okLiftT 1847 6 = true := by decide +kernel
  rcases Nat.lt_or_ge p 1171 with g1 | g1
  · exact all26_spec c1 p hlo (by omega) (by omega)
  rcases Nat.lt_or_ge p 1223 with g2 | g2
  · exact all26_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge p 1249 with g3 | g3
  · exact all26_spec c3 p g2 (by omega) (by omega)
  rcases Nat.lt_or_ge p 1327 with g4 | g4
  · exact all26_spec c4 p g3 (by omega) (by omega)
  rcases Nat.lt_or_ge p 1847 with g5 | g5
  · exact all26_spec c5 p g4 (by omega) (by omega)
  exact all26_spec c6 p g5 (by omega) (by omega)

/-- The lift table for `2003 ≤ p < 2133`. -/
theorem liftTG {p : ℕ} (hlo : 2003 ≤ p) (hhi : p < 2133) (h26 : p % 26 = 1) :
    okLiftT p = true := by
  have c1 : all26 okLiftT 2003 5 = true := by decide +kernel
  exact all26_spec c1 p hlo (by omega) (by omega)

/-- The lift table: every `p ≡ 1 (mod 26)` with `53 ≤ p < 2132`. -/
theorem lift_all {p : ℕ} (hlo : 53 ≤ p) (hhi : p < 2132) (h26 : p % 26 = 1) :
    okLiftT p = true := by
  rcases Nat.lt_or_ge p 131 with g1 | g1
  · exact liftTA hlo g1 h26
  rcases Nat.lt_or_ge p 313 with g2 | g2
  · exact liftTB g1 g2 h26
  rcases Nat.lt_or_ge p 521 with g3 | g3
  · exact liftTC g2 g3 h26
  rcases Nat.lt_or_ge p 677 with g4 | g4
  · exact liftTD g3 g4 h26
  rcases Nat.lt_or_ge p 1041 with g5 | g5
  · exact liftTE g4 g5 h26
  rcases Nat.lt_or_ge p 2003 with g6 | g6
  · exact liftTF g5 g6 h26
  exact liftTG g6 (by omega) h26

/-- `ok12i a` for `12 ≤ a ≤ 14`. -/
theorem ok12iA {a : ℕ} (hlo : 12 ≤ a) (hhi : a ≤ 14) : ok12i a = true := by
  have c1 : ok12i 12 = true := by decide +kernel
  have c2 : ok12i 13 = true := by decide +kernel
  have c3 : ok12i 14 = true := by decide +kernel
  interval_cases a
  · exact c1
  · exact c2
  · exact c3

/-- `ok12i a` for `15 ≤ a ≤ 17`. -/
theorem ok12iB {a : ℕ} (hlo : 15 ≤ a) (hhi : a ≤ 17) : ok12i a = true := by
  have c1 : ok12i 15 = true := by decide +kernel
  have c2 : ok12i 16 = true := by decide +kernel
  have c3 : ok12i 17 = true := by decide +kernel
  interval_cases a
  · exact c1
  · exact c2
  · exact c3

/-- `ok12i a` for `18 ≤ a ≤ 20`. -/
theorem ok12iC {a : ℕ} (hlo : 18 ≤ a) (hhi : a ≤ 20) : ok12i a = true := by
  have c1 : ok12i 18 = true := by decide +kernel
  have c2 : ok12i 19 = true := by decide +kernel
  have c3 : ok12i 20 = true := by decide +kernel
  interval_cases a
  · exact c1
  · exact c2
  · exact c3

/-- `ok12i a` for `21 ≤ a ≤ 23`. -/
theorem ok12iD {a : ℕ} (hlo : 21 ≤ a) (hhi : a ≤ 23) : ok12i a = true := by
  have c1 : ok12i 21 = true := by decide +kernel
  have c2 : ok12i 22 = true := by decide +kernel
  have c3 : ok12i 23 = true := by decide +kernel
  interval_cases a
  · exact c1
  · exact c2
  · exact c3

theorem ok12i_true {a : ℕ} (h12 : 12 ≤ a) (h23 : a ≤ 23) : ok12i a = true := by
  rcases Nat.lt_or_ge a 15 with h1 | h1
  · exact ok12iA (by omega) (by omega)
  rcases Nat.lt_or_ge a 18 with h2 | h2
  · exact ok12iB (by omega) (by omega)
  rcases Nat.lt_or_ge a 21 with h3 | h3
  · exact ok12iC (by omega) (by omega)
  exact ok12iD (by omega) h23

theorem okPQ_of {p a : ℕ} (ha : 12 ≤ a) (hp3 : 3 ≤ p) (hpo : p % 2 = 1) (hp13 : p = 13 ∨ p % 26 = 1)
    (hpT : p < 26 * (a + 1)) (hb : p ^ a < (26 * (a + 1)) ^ 14) :
    okPQ p (p ^ a) (gs p a) (26 * (a + 1)) = true := by
  have h := srch ha (le_trans (a_le1 (by omega) hb) (by norm_num)) hp3 hpo hpT
  simp only [okAP, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h.1 with (h1 | h1) | h1
  · exact absurd h1 (not_le.2 hb)
  · omega
  · exact h1

theorem okRoots_of {p a : ℕ} (ha : 12 ≤ a) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 26 * (a + 1)) (hb : p ^ a < 531441 * p ^ 12 * (26 * (a + 1)) ^ 13) :
    okRoots p (p ^ a) (gs p a) (26 * (a + 1)) (gs p a / Nat.gcd (gs p a) (26 * (a + 1))) =
      true := by
  have h := srch ha (a_le3 hp3 hb) hp3 hpo hpT
  simp only [okAP, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.2 with h1 | h1
  · exact absurd h1 (not_le.2 hb)
  · exact h1

/-- The lift table at `(p, a)`: with `p^(k-1) ≤ 3 p T < p^k`, every thirteenth root `z₀` of `1`
modulo `p` lifts to a thirteenth root `w` of `1` modulo `p^k` for which `(w, A / gcd(A, w¹² T))` is
not a solution. -/
theorem okLift_of {p a : ℕ} (hp : p.Prime) (ha : 12 ≤ a) (h53 : 53 ≤ p) (h26 : p % 26 = 1)
    (hpT : p < 26 * (a + 1)) (hb : p ^ a < 282429536481 * p ^ 25 * (26 * (a + 1)) ^ 26) :
    ∃ k, 3 * p * (26 * (a + 1)) < p ^ k ∧ p ^ (k - 1) ≤ 3 * p * (26 * (a + 1)) ∧
      ∀ z0, z0 < p → z0 ^ 13 % p = 1 → ∃ w, w ^ 13 % p ^ k = 1 ∧ w % p = z0 ∧ w < p ^ k ∧
        chk p (p ^ a) (gs p a) (26 * (a + 1)) w
          (gs p a / Nat.gcd (gs p a) (w * w * w * w * w * w * w * w * w * w * w * w * (26 * (a + 1)))) =
            true := by
  have ha81 := a_le4 h53 hb
  have hL : okLiftP p = true := by
    have h := lift_all h53 (by omega) h26
    rw [okLiftT, anyDiv_prime hp le_rfl, Bool.false_or] at h
    exact h
  have hz : ∀ z0, z0 < p → z0 ^ 13 % p = 1 → okLiftA p z0 a = true := by
    intro z0 hz0 hz1
    have h1 := allFrom_spec hL z0 (Nat.zero_le _) (by omega)
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at h1
    rcases h1 with h1 | h1
    · exact absurd hz1 h1
    · exact okLiftZ_spec h1 a ha (by omega)
  have key : ∀ z0, okLiftA p z0 a = true →
      okLiftK p z0 a (26 * (a + 1)) (lexp p (3 * p * (26 * (a + 1))) 64 1) = true := by
    intro z0 h
    simp only [okLiftA, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · omega
    · exact absurd h (not_le.2 hb)
    · exact h
  have h1 := key 1 (hz 1 (by omega) (by rw [one_pow]; exact Nat.mod_eq_of_lt (by omega)))
  simp only [okLiftK, Bool.and_eq_true, decide_eq_true_eq] at h1
  refine ⟨_, h1.1.1, h1.1.2, fun z0 hz0 hz1 => ?_⟩
  have h2 := key z0 (hz z0 hz0 hz1)
  simp only [okLiftK, okW, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
  exact ⟨_, h2.2.1.1.1, h2.2.1.1.2, h2.2.1.2, h2.2.2⟩

/-- `a = 12`, `p > T = 338 > q`, `r ∣ B`: `σ(p¹²) ∤ 338 q¹²` for odd `p ∈ [339, 547]`. -/
theorem ok12ii_true {p : ℕ} (h1 : 339 ≤ p) (h2 : p ≤ 547) (hpo : p % 2 = 1) :
    allOdd (fun q => q * q * q * q * q * q * q * q * q * q * q * q * 338 % gs p 12 != 0) 3 168 = true := by
  have c1 : allOdd (fun p => allOdd (fun q => q * q * q * q * q * q * q * q * q * q * q * q * 338 % gs p 12
    != 0) 3 168) 339 53 = true := by decide +kernel
  have c2 : allOdd (fun p => allOdd (fun q => q * q * q * q * q * q * q * q * q * q * q * q * 338 % gs p 12
    != 0) 3 168) 445 52 = true := by decide +kernel
  rcases Nat.lt_or_ge p 445 with h | h
  · exact allOdd_spec c1 p h1 (by omega) (by omega)
  · exact allOdd_spec c2 p h (by omega) (by omega)

/-! ## The setting: `A B C H = p^a q¹² r T` -/

/-- `x ⊥ n` gives `x¹² ⊥ n`. -/
theorem cop12 {x n : ℕ} (h : Nat.Coprime x n) :
    Nat.Coprime (x * x * x * x * x * x * x * x * x * x * x * x) n := by
  rw [show x * x * x * x * x * x * x * x * x * x * x * x = x ^ 12 by ring]
  exact Nat.Coprime.pow_left 12 h

/-- `n ⊥ x` gives `n ⊥ x¹²`. -/
theorem cop12r {x n : ℕ} (h : Nat.Coprime n x) :
    Nat.Coprime n (x * x * x * x * x * x * x * x * x * x * x * x) := by
  rw [show x * x * x * x * x * x * x * x * x * x * x * x = x ^ 12 by ring]
  exact Nat.Coprime.pow_right 12 h

/-- `50 A < 51 P` when `(x - 1) A + 1 = x P` and `x ≥ 51`. -/
theorem abund_le {x A P : ℕ} (hx : 51 ≤ x) (g : (x - 1) * A + 1 = x * P) : 50 * A < 51 * P := by
  obtain ⟨s, rfl⟩ : ∃ s, x = s + 1 := ⟨x - 1, by omega⟩
  rw [Nat.add_sub_cancel] at g
  by_contra hc
  have hc := not_lt.1 hc
  have h1 := Nat.mul_le_mul_left s hc
  have h2 : 50 * P ≤ s * P := Nat.mul_le_mul_right P (by omega)
  nlinarith

/-- `q < 3 p T` and `P < B q¹² p T²`: `P < 3²⁴ p²⁵ T²⁶`, as `B < (q + 1)¹²`. -/
theorem lift_bound {p q T P : ℕ} (hq : 1 ≤ q) (h3 : q < 3 * p * T)
    (h : P < B13 q * (p * (q * q * q * q * q * q * q * q * q * q * q * q * T)) * T) : P < 282429536481 * p ^ 25 * T ^ 26 := by
  have e1 : B13 q ≤ (3 * p * T) ^ 12 := by
    have h1 := B13_lt hq
    have h2 : (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) = (q + 1) ^ 12 := by ring
    have h4 : (q + 1) ^ 12 ≤ (3 * p * T) ^ 12 := Nat.pow_le_pow_left (Nat.succ_le_of_lt h3) 12
    omega
  have e2 : q * q * q * q * q * q * q * q * q * q * q * q ≤ (3 * p * T) ^ 12 := by
    have h1 : q * q * q * q * q * q * q * q * q * q * q * q = q ^ 12 := by ring
    rw [h1]
    exact Nat.pow_le_pow_left h3.le 12
  calc P < B13 q * (p * (q * q * q * q * q * q * q * q * q * q * q * q * T)) * T := h
    _ = p * T * T * (B13 q * (q * q * q * q * q * q * q * q * q * q * q * q)) := by ring
    _ ≤ p * T * T * ((3 * p * T) ^ 12 * (3 * p * T) ^ 12) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul e1 e2)
    _ = 282429536481 * p ^ 25 * T ^ 26 := by ring

/-- `p^a q¹² r` (odd, distinct primes, `a ≥ 12`) with `A B (r + 1) H = p^a q¹² r T`. -/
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
  ha : 12 ≤ a
  hT : T = 26 * (a + 1)
  hA : A = gs p a
  hN : p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q) * r * T = A * B13 q * (r + 1) * H

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

theorem p3 : 3 ≤ p := by have := c.hp.two_le; have := c.hpo; omega
theorem q3 : 3 ≤ q := by have := c.hq.two_le; have := c.hqo; omega
theorem r3 : 3 ≤ r := by have := c.hr.two_le; have := c.hro; omega
theorem T338 : 338 ≤ T := by have := c.ha; rw [c.hT]; omega
theorem Tev : T % 2 = 0 := by rw [c.hT]; omega
theorem Tpos : 0 < T := by have := c.T338; omega

theorem geom : (p - 1) * A + 1 = p ^ (a + 1) := by
  rw [c.hA]; exact gs_geom p (by have := c.p3; omega) a
theorem geom' : (p - 1) * A + 1 = p * p ^ a := by rw [c.geom, pow_succ, mul_comm]
theorem Alt : p ^ a < A := by rw [c.hA]; exact pow_lt_gs p a (by have := c.ha; omega)
theorem Apos : 0 < A := lt_of_le_of_lt (Nat.zero_le _) c.Alt
theorem pA : Nat.Coprime p A := by rw [c.hA]; exact (gs_coprime p a).symm
theorem paA : Nat.Coprime (p ^ a) A := Nat.Coprime.pow_left a c.pA

omit c in
theorem q12B : Nat.Coprime (q * q * q * q * q * q * q * q * q * q * q * q) (B13 q) := cop12 (B13_cop q).symm
omit c in
theorem rC : Nat.Coprime r (r + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right r)

theorem E1 : p ^ a ∣ B13 q * (r + 1) * H := by
  refine c.paA.dvd_of_dvd_mul_left
    (⟨q * q * q * q * q * q * q * q * q * q * q * q * r * T, ?_⟩ : p ^ a ∣ A * (B13 q * (r + 1) * H))
  rw [show A * (B13 q * (r + 1) * H) = A * B13 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem E2 : q * q * q * q * q * q * q * q * q * q * q * q ∣ A * (r + 1) * H := by
  refine q12B.dvd_of_dvd_mul_left
    (⟨p ^ a * r * T, ?_⟩ : q * q * q * q * q * q * q * q * q * q * q * q ∣ B13 q * (A * (r + 1) * H))
  rw [show B13 q * (A * (r + 1) * H) = A * B13 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem E3 : r ∣ A * B13 q * H := by
  refine rC.dvd_of_dvd_mul_left
    (⟨p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q) * T, ?_⟩ : r ∣ (r + 1) * (A * B13 q * H))
  rw [show (r + 1) * (A * B13 q * H) = A * B13 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem D1 : A ∣ r * (q * q * q * q * q * q * q * q * q * q * q * q * T) := by
  refine c.paA.symm.dvd_of_dvd_mul_left
    (⟨B13 q * (r + 1) * H, ?_⟩ : A ∣ p ^ a * (r * (q * q * q * q * q * q * q * q * q * q * q * q * T)))
  rw [show p ^ a * (r * (q * q * q * q * q * q * q * q * q * q * q * q * T)) = p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q) * r * T by
    ring, c.hN]
  ring

theorem D2 : B13 q ∣ r * (p ^ a * T) := by
  refine q12B.symm.dvd_of_dvd_mul_left
    (⟨A * (r + 1) * H, ?_⟩ : B13 q ∣ q * q * q * q * q * q * q * q * q * q * q * q * (r * (p ^ a * T)))
  rw [show q * q * q * q * q * q * q * q * q * q * q * q * (r * (p ^ a * T)) = p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q) * r * T by
    ring, c.hN]
  ring

theorem Hpos : 0 < H := by
  rcases Nat.eq_zero_or_pos H with h | h
  · exfalso
    have e := c.hN
    rw [h, mul_zero] at e
    have : 0 < p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q) * r * T := by
      have := c.hp.pos; have := c.hq.pos; have := c.hr.pos; have := c.Tpos; positivity
    omega
  · exact h

theorem HT : H < T := by
  by_contra hc
  have hc := not_lt.1 hc
  have h1 : p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q) * r < A * B13 q * (r + 1) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' c.Alt (B13_gt q)) (by omega)
  have h2 := Nat.mul_lt_mul_of_pos_right h1 c.Tpos
  have h3 : A * B13 q * (r + 1) * T ≤ A * B13 q * (r + 1) * H := Nat.mul_le_mul_left _ hc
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

/-- A prime `t > T`, `t ≠ q`, is prime to `q¹² T`. -/
theorem cop_qT {t : ℕ} (ht : t.Prime) (htq : t ≠ q) (htT : T < t) :
    Nat.Coprime t (q * q * q * q * q * q * q * q * q * q * q * q * T) :=
  Nat.Coprime.mul_right (cop12r ((Nat.coprime_primes ht c.hq).2 htq)) (c.bigT ht htT)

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
theorem rAB (hrT : T < r) : r ∣ A ∨ r ∣ B13 q :=
  (Nat.Prime.dvd_mul c.hr).1 ((c.bigH c.hr hrT).dvd_of_dvd_mul_right c.E3)

/-- A prime `r > T` does not divide both `A` and `B`. -/
theorem not_both (hrT : T < r) (h1 : r ∣ A) (h2 : r ∣ B13 q) : False := by
  have h3 : r * r ∣ A * B13 q * (r + 1) * H :=
    Dvd.dvd.mul_right (Dvd.dvd.mul_right (Nat.mul_dvd_mul h1 h2) _) _
  rw [← c.hN, show p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q) * r * T =
    r * (p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q) * T) by ring] at h3
  have h5 : r ∣ p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q) * T := Nat.dvd_of_mul_dvd_mul_left c.hr.pos h3
  have hc : Nat.Coprime r (p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q) * T) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right a ((Nat.coprime_primes c.hr c.hp).2 c.hpr.symm))
      (cop12r ((Nat.coprime_primes c.hr c.hq).2 c.hqr.symm))) (c.bigT c.hr hrT)
  exact c.hr.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc h5)

/-- `r ∣ A`: `A = r A₁` with `A₁ ∣ q¹² T`. -/
theorem rA_split (hrA : r ∣ A) :
    ∃ A1, A = r * A1 ∧ A1 ∣ q * q * q * q * q * q * q * q * q * q * q * q * T ∧ 1 ≤ A1 := by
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
theorem E1g : p ^ a ∣ Nat.gcd (p ^ a) (B13 q) * Nat.gcd (p ^ a) (r + 1) * H := dvd_gcd_gcd c.E1

/-- `r ∣ A`: `p^a ≤ p G² H²` with `G = gcd(p^a, B)`, from `p^a ∣ G D H` and `D² ≤ p^(a+1)`. -/
theorem pa_le_G (hrA : r ∣ A) :
    p ^ a ≤ p * (Nat.gcd (p ^ a) (B13 q) * Nat.gcd (p ^ a) (B13 q)) * (H * H) := by
  obtain ⟨A1, hA1, -, h1⟩ := c.rA_split hrA
  obtain ⟨-, hD2⟩ := c.rA_D hA1 h1
  obtain ⟨G, hG⟩ : ∃ G, G = Nat.gcd (p ^ a) (B13 q) := ⟨_, rfl⟩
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

/-- `q > T` and `q ∤ r + 1`: `A = q¹² u` with `u ∣ r T`. -/
theorem qA_split (hqT : T < q) (hqC : ¬ q ∣ r + 1) :
    ∃ u, A = q * q * q * q * q * q * q * q * q * q * q * q * u ∧ u ∣ r * T ∧ 1 ≤ u := by
  have hc : Nat.Coprime (q * q * q * q * q * q * q * q * q * q * q * q) ((r + 1) * H) :=
    cop12 (Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd c.hq).2 hqC) (c.bigH c.hq hqT))
  have h := c.E2
  rw [show A * (r + 1) * H = A * ((r + 1) * H) by ring] at h
  obtain ⟨u, hu⟩ := hc.dvd_of_dvd_mul_right h
  refine ⟨u, hu, ?_, ?_⟩
  · have h2 := c.D1
    rw [hu, show r * (q * q * q * q * q * q * q * q * q * q * q * q * T) = q * q * q * q * q * q * q * q * q * q * q * q * (r * T) by ring] at h2
    exact Nat.dvd_of_mul_dvd_mul_left (by have := c.hq.pos; positivity) h2
  · rcases Nat.eq_zero_or_pos u with h0 | h0
    · have := c.Apos; rw [hu, h0, mul_zero] at this; omega
    · exact h0

/-- `A = q¹² u`: `gcd(B, p^a) ∣ q + (p - 1) u`. -/
theorem qA_G {u : ℕ} (hu : A = q * q * q * q * q * q * q * q * q * q * q * q * u) :
    Nat.gcd (B13 q) (p ^ a) ∣ q + (p - 1) * u := by
  apply undec_cong (Nat.gcd_dvd_left _ _)
  have h1 : Nat.gcd (B13 q) (p ^ a) ∣ p ^ (a + 1) :=
    (Nat.gcd_dvd_right _ _).trans (pow_dvd_pow p (Nat.le_succ a))
  rw [← c.geom, hu] at h1
  rw [show (p - 1) * u * (q * q * q * q * q * q * q * q * q * q * q * q) + 1 =
    (p - 1) * (q * q * q * q * q * q * q * q * q * q * q * q * u) + 1 by ring]
  exact h1

/-- `r ∤ A`: `A ∣ q¹² T`. -/
theorem A_dvd (hrA : ¬ r ∣ A) : A ∣ q * q * q * q * q * q * q * q * q * q * q * q * T :=
  ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrA).symm.dvd_of_dvd_mul_left c.D1

/-- `r ∤ B`: `B ∣ p^a T`. -/
theorem B_dvd (hrB : ¬ r ∣ B13 q) : B13 q ∣ p ^ a * T :=
  ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrB).symm.dvd_of_dvd_mul_left c.D2

/-- `A ∣ q¹² T`: `A / gcd(A, T) = q^(k+1)` with `k < 12`. -/
theorem M_pow (hAd : A ∣ q * q * q * q * q * q * q * q * q * q * q * q * T) : ∃ k, k < 12 ∧ A / Nat.gcd A T = q ^ (k + 1) := by
  have hg0 : 0 < Nat.gcd A T := Nat.gcd_pos_of_pos_left _ c.Apos
  have hcop : Nat.Coprime (A / Nat.gcd A T) (T / Nat.gcd A T) := Nat.coprime_div_gcd_div_gcd hg0
  have hMd : A / Nat.gcd A T ∣ q ^ 12 * (T / Nat.gcd A T) := by
    have h1 : A / Nat.gcd A T * Nat.gcd A T ∣ q ^ 12 * (T / Nat.gcd A T) * Nat.gcd A T := by
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left A T), mul_assoc,
        Nat.div_mul_cancel (Nat.gcd_dvd_right A T), show q ^ 12 = q * q * q * q * q * q * q * q * q * q * q * q by ring]
      exact hAd
    exact Nat.dvd_of_mul_dvd_mul_right hg0 h1
  have hM12 : A / Nat.gcd A T ∣ q ^ 12 := hcop.dvd_of_dvd_mul_right hMd
  obtain ⟨α, hα, hMα⟩ := (Nat.dvd_prime_pow c.hq).1 hM12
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

theorem okPQ' (hpT : p < T) (hp13 : p = 13 ∨ p % 26 = 1) (hb : p ^ a < T ^ 14) :
    okPQ p (p ^ a) A T = true := by
  have h := okPQ_of c.ha c.p3 c.hpo hp13 (by rw [← c.hT]; exact hpT) (by rw [← c.hT]; exact hb)
  rw [← c.hT, ← c.hA] at h
  exact h

theorem okRoots' (hpT : p < T) (hb : p ^ a < 531441 * p ^ 12 * T ^ 13) :
    okRoots p (p ^ a) A T (A / Nat.gcd A T) = true := by
  have h := okRoots_of c.ha c.p3 c.hpo (by rw [← c.hT]; exact hpT) (by rw [← c.hT]; exact hb)
  rw [← c.hT, ← c.hA] at h
  exact h

theorem okLift' (hpT : p < T) (h13 : p % 13 = 1) (hb : p ^ a < 282429536481 * p ^ 25 * T ^ 26) :
    ∃ k, 3 * p * T < p ^ k ∧ p ^ (k - 1) ≤ 3 * p * T ∧
      ∀ z0, z0 < p → z0 ^ 13 % p = 1 → ∃ w, w ^ 13 % p ^ k = 1 ∧ w % p = z0 ∧ w < p ^ k ∧
        chk p (p ^ a) A T w (A / Nat.gcd A (w * w * w * w * w * w * w * w * w * w * w * w * T)) = true := by
  have h := okLift_of c.hp c.ha (p53 c.hp h13) (by have := c.hpo; omega)
    (by rw [← c.hT]; exact hpT) (by rw [← c.hT]; exact hb)
  rw [← c.hT, ← c.hA] at h
  exact h

/-- `r ∣ A`, `q < 3 p T`: `p^a < 3²⁴ p²⁵ T²⁶`, from `p^a ∣ gcd(p^a, B) gcd(p^a, r + 1) H` with
`gcd(p^a, r + 1) ≤ p A₁ ≤ p q¹² T`. -/
theorem rA_bound (hrA : r ∣ A) (h3 : q < 3 * p * T) : p ^ a < 282429536481 * p ^ 25 * T ^ 26 := by
  obtain ⟨A1, hA1, hA1d, hA11⟩ := c.rA_split hrA
  obtain ⟨hD1, -⟩ := c.rA_D hA1 hA11
  have hq12T0 : 0 < q * q * q * q * q * q * q * q * q * q * q * q * T := by have := c.q3; have := c.Tpos; positivity
  have hA1le : A1 ≤ q * q * q * q * q * q * q * q * q * q * q * q * T := Nat.le_of_dvd hq12T0 hA1d
  have hpA1 : 2 ≤ (p - 1) * A1 :=
    le_trans (by have := c.p3; omega : 2 ≤ (p - 1) * 1) (Nat.mul_le_mul_left _ hA11)
  have hD : Nat.gcd (p ^ a) (r + 1) ≤ p * (q * q * q * q * q * q * q * q * q * q * q * q * T) := by
    have e1 := Nat.le_of_dvd (by omega) hD1
    have e2 : (p - 1) * A1 ≤ p * (q * q * q * q * q * q * q * q * q * q * q * q * T) := Nat.mul_le_mul (Nat.sub_le p 1) hA1le
    omega
  have hG : Nat.gcd (p ^ a) (B13 q) ≤ B13 q := Nat.le_of_dvd (B13_pos q) (Nat.gcd_dvd_right _ _)
  have hpa := c.pa_lt c.E1g hG hD (Nat.gcd_pos_of_pos_left _ (pow_pos c.hp.pos a))
    (Nat.gcd_pos_of_pos_left _ (pow_pos c.hp.pos a))
  exact lift_bound (by have := c.q3; omega) h3 hpa

/-- The lift case: `p < T`, `r > T`, `r ∣ A`, `q < 3 p T` and `gcd(B, p^a) > 3 p T` are
impossible. `gcd(B, p^a) = p^j` with `p ≠ 13` (`169 ∤ B`), so `p ∣ B` and `p ≡ 1 (mod 13)`. With
`p^(k-1) ≤ 3 p T < p^k`, `p^k ∣ B ∣ q¹³ - 1`, and `q < p^k` is the lift of `q mod p`
(`lift_unique`); `r = A / gcd(A, q¹² T)`. -/
theorem lift_case (hpT : p < T) (hrT : T < r) (hrA : r ∣ A) (hq3 : q < 3 * p * T)
    (hG : 3 * p * T < Nat.gcd (B13 q) (p ^ a)) : False := by
  have hb := c.rA_bound hrA hq3
  have h3pT : 3 * 3 * 338 ≤ 3 * p * T := Nat.mul_le_mul (Nat.mul_le_mul_left 3 c.p3) c.T338
  obtain ⟨j, -, hGj⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_right (B13 q) (p ^ a))
  have hp13 : p ≠ 13 := by
    intro h13
    have hj1 : j ≤ 1 := by
      by_contra hj
      apply B13_not169 q
      have h169 : 169 ∣ Nat.gcd (B13 q) (p ^ a) := by
        rw [hGj, h13, show (169 : ℕ) = 13 ^ 2 by norm_num]
        exact pow_dvd_pow 13 (by omega)
      exact h169.trans (Nat.gcd_dvd_left _ _)
    have hG13 : Nat.gcd (B13 q) (p ^ a) ≤ 13 := by
      rw [hGj, h13]
      calc 13 ^ j ≤ 13 ^ 1 := Nat.pow_le_pow_right (by norm_num) hj1
        _ = 13 := by norm_num
    omega
  have hj0 : 1 ≤ j := by
    by_contra h0
    have hj : j = 0 := by omega
    rw [hj, pow_zero] at hGj
    omega
  have hpB : p ∣ B13 q := by
    have h1 : p ∣ Nat.gcd (B13 q) (p ^ a) := by rw [hGj]; exact dvd_pow_self p (by omega)
    exact h1.trans (Nat.gcd_dvd_left _ _)
  have h13 := p_mod13 c.hp hp13 hpB
  obtain ⟨k, hk1, hk2, hk3⟩ := c.okLift' hpT h13 hb
  have hkj : k ≤ j := by
    by_contra hc
    have h1 : p ^ j ≤ p ^ (k - 1) := Nat.pow_le_pow_right c.hp.pos (by omega)
    omega
  have hpkB : p ^ k ∣ B13 q := by
    have h1 : p ^ k ∣ Nat.gcd (B13 q) (p ^ a) := by rw [hGj]; exact pow_dvd_pow p hkj
    exact h1.trans (Nat.gcd_dvd_left _ _)
  have hqB : (q : ℤ) ^ 13 - 1 = ((q : ℤ) - 1) * (B13 q : ℤ) := by
    have e := B13_geom (q := q) (by have := c.q3; omega)
    zify [show 1 ≤ q by have := c.q3; omega] at e
    linear_combination -e
  have hx : (p : ℤ) ^ k ∣ (q : ℤ) ^ 13 - 1 := by
    rw [hqB]
    exact Dvd.dvd.mul_left (by exact_mod_cast hpkB) _
  have hq13 : q ^ 13 % p = 1 := by
    obtain ⟨m, hm⟩ := id hpB
    have e := B13_geom (q := q) (by have := c.q3; omega)
    have e2 : q ^ 13 = 1 + p * ((q - 1) * m) := by
      calc q ^ 13 = q * q * q * q * q * q * q * q * q * q * q * q * q := by ring
        _ = (q - 1) * B13 q + 1 := e.symm
        _ = 1 + p * ((q - 1) * m) := by rw [hm]; ring
    rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.hp.one_lt]
  have hz : (q % p) ^ 13 % p = 1 := by rw [← Nat.pow_mod]; exact hq13
  obtain ⟨w, hw1, hw2, hw3, hw4⟩ := hk3 (q % p) (Nat.mod_lt q c.hp.pos) hz
  have hw : (p : ℤ) ^ k ∣ (w : ℤ) ^ 13 - 1 := by
    obtain ⟨m, hm⟩ : ∃ m, m = w ^ 13 / p ^ k := ⟨_, rfl⟩
    have e := Nat.div_add_mod (w ^ 13) (p ^ k)
    rw [hw1, ← hm] at e
    refine ⟨(m : ℤ), ?_⟩
    have e2 : ((p ^ k * m + 1 : ℕ) : ℤ) = ((w ^ 13 : ℕ) : ℤ) := by rw [e]
    push_cast at e2
    linarith
  have hxw : (p : ℤ) ∣ (q : ℤ) - (w : ℤ) := Nat.modEq_iff_dvd.1 hw2
  have hpx : ¬ (p : ℤ) ∣ (q : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    exact fun h => c.hpq ((Nat.prime_dvd_prime_iff_eq c.hp c.hq).1 h)
  have hl := lift_unique c.hp hp13 hx hw hxw hpx
  have hqw : q = w := by
    have hm : Nat.ModEq (p ^ k) w q := by
      apply Nat.modEq_iff_dvd.2
      rw [Nat.cast_pow]
      exact hl
    have hqk : q < p ^ k := lt_trans hq3 hk1
    unfold Nat.ModEq at hm
    rw [Nat.mod_eq_of_lt hw3, Nat.mod_eq_of_lt hqk] at hm
    exact hm.symm
  rw [← hqw] at hw4
  rw [strip c.hr.pos hrA c.D1 (c.cop_qT c.hr c.hqr.symm hrT) c.Apos] at hw4
  exact c.chkF hw4

end Ctx

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

/-! ### `p > T` -/

/-- `p > T > r`: `p^a ∣ B`. -/
theorem pa_dvd_B (hpT : T < p) (hrT : r < T) : p ^ a ∣ B13 q := by
  have hCT : r + 1 ≤ T := by have := c.Tev; have := c.hro; omega
  have hc : Nat.Coprime (p ^ a) ((r + 1) * H) :=
    Nat.Coprime.pow_left a (Nat.Coprime.mul_right (bigle c.hp hpT (by omega) hCT)
      (c.bigH c.hp hpT))
  have h := c.E1
  rw [show B13 q * (r + 1) * H = B13 q * ((r + 1) * H) by ring] at h
  exact hc.dvd_of_dvd_mul_right h

/-- `q < T`: `B < T¹²`. -/
theorem B_lt_T12 (hqT : q < T) : B13 q < T ^ 12 := by
  have h2 := B13_lt (q := q) (by have := c.q3; omega)
  have hq1 : q + 1 ≤ T := by have := c.Tev; have := c.hqo; omega
  have h3 : (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) ≤ T ^ 12 := by
    calc (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) = (q + 1) ^ 12 := by ring
      _ ≤ T ^ 12 := Nat.pow_le_pow_left hq1 12
  omega

/-- `p > T`, `q, r < T`: `p^a ∣ B < T¹² < p¹²`. -/
theorem cfg_bss (hpT : T < p) (hqT : q < T) (hrT : r < T) : False := by
  have h1 := Nat.le_of_dvd (B13_pos q) (c.pa_dvd_B hpT hrT)
  have h2 := c.B_lt_T12 hqT
  have h3 : T ^ 12 < p ^ 12 := Nat.pow_lt_pow_left hpT (by norm_num)
  have h4 : p ^ 12 ≤ p ^ a := Nat.pow_le_pow_right c.hp.pos c.ha
  omega

/-- `p, q > T > r`: `A = q¹² u`, `B = p^a v`, and `50 A < 51 p^a`, `50 B < 51 q¹²`. -/
theorem cfg_bbs (hpT : T < p) (hqT : T < q) (hrT : r < T) : False := by
  have hCT : r + 1 ≤ T := by have := c.Tev; have := c.hro; omega
  have hqC : ¬ q ∣ r + 1 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  obtain ⟨u, hu, -, hu1⟩ := c.qA_split hqT hqC
  obtain ⟨v, hv⟩ := c.pa_dvd_B hpT hrT
  have hv1 : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · have := B13_pos q; rw [hv, h, mul_zero] at this; omega
    · exact h
  have hp51 : 51 ≤ p := by have := c.T338; omega
  have hq51 : 51 ≤ q := by have := c.T338; omega
  have hA := abund_le hp51 c.geom'
  have hB := abund_le hq51
    (show (q - 1) * B13 q + 1 = q * (q * q * q * q * q * q * q * q * q * q * q * q) by rw [B13_geom (by omega)]; ring)
  rw [hu] at hA
  rw [hv] at hB
  have e2 : p ^ a * 1 ≤ p ^ a * v := Nat.mul_le_mul_left _ hv1
  rcases Nat.lt_or_ge u 2 with hu2 | hu2
  · rcases Nat.lt_or_ge v 2 with hv2 | hv2
    · obtain rfl : u = 1 := by omega
      obtain rfl : v = 1 := by omega
      have h1 := c.Alt
      have h2 := B13_gt q
      rw [hu] at h1
      rw [hv] at h2
      omega
    · have e3 : p ^ a * 2 ≤ p ^ a * v := Nat.mul_le_mul_left _ hv2
      have e1 : q * q * q * q * q * q * q * q * q * q * q * q * 1 ≤ q * q * q * q * q * q * q * q * q * q * q * q * u :=
        Nat.mul_le_mul_left _ (by omega)
      omega
  · have e3 : q * q * q * q * q * q * q * q * q * q * q * q * 2 ≤ q * q * q * q * q * q * q * q * q * q * q * q * u := Nat.mul_le_mul_left _ hu2
    omega

/-- `p, q, r > T`: `H ∣ T`, so `σ(n) ≥ 2 n`, against `σ(n) / n < (51/50)² (52/51)`. -/
theorem cfg_bbb (hpT : T < p) (hqT : T < q) (hrT : T < r) : False := by
  have hcop : Nat.Coprime H (p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q) * r) :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left a (c.bigH c.hp hpT))
      (cop12 (c.bigH c.hq hqT))) (c.bigH c.hr hrT)).symm
  have hHT : H ∣ T := hcop.dvd_of_dvd_mul_left ⟨A * B13 q * (r + 1), by rw [c.hN]; ring⟩
  obtain ⟨k, hk⟩ := hHT
  have hk2 : 2 ≤ k := by
    have h1 := c.HT
    have h2 := c.Tpos
    by_contra h
    interval_cases k <;> omega
  have hXY : A * B13 q * (r + 1) = p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q) * r * k := by
    have e := c.hN
    rw [hk] at e
    have e2 : (p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q) * r * k) * H = (A * B13 q * (r + 1)) * H := by
      rw [← e]; ring
    exact (Nat.eq_of_mul_eq_mul_right c.Hpos e2).symm
  have hp51 : 51 ≤ p := by have := c.T338; omega
  have hq51 : 51 ≤ q := by have := c.T338; omega
  have hr51 : 51 ≤ r := by have := c.T338; omega
  have hA := abund_le hp51 c.geom'
  have hB := abund_le hq51
    (show (q - 1) * B13 q + 1 = q * (q * q * q * q * q * q * q * q * q * q * q * q) by rw [B13_geom (by omega)]; ring)
  have hC : 51 * (r + 1) ≤ 52 * r := by omega
  have key : 127500 * (A * B13 q * (r + 1)) <
      135252 * (p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q) * r) := by
    calc 127500 * (A * B13 q * (r + 1)) = (50 * A) * (50 * B13 q) * (51 * (r + 1)) := by ring
      _ ≤ (50 * A) * (50 * B13 q) * (52 * r) := Nat.mul_le_mul_left _ hC
      _ < (51 * p ^ a) * (51 * (q * q * q * q * q * q * q * q * q * q * q * q)) * (52 * r) :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' hA hB) (by omega)
      _ = 135252 * (p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q) * r) := by ring
  rw [hXY] at key
  have e3 : p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q) * r * 2 ≤ p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q) * r * k :=
    Nat.mul_le_mul_left _ hk2
  omega

/-- `p > T > q`, `r > T`, `r ∣ A`: `gcd(p^a, B) ∈ {p⁶, …, p¹¹}` equals `B / gcd(B, T)` and
`a ≤ 23`; the kernel search `ok12i` finishes. -/
theorem bsb_rA (hpT : T < p) (hqT : q < T) (hrT : T < r) (hrA : r ∣ A) : False := by
  have hrB : ¬ r ∣ B13 q := fun h => c.not_both hrT hrA h
  have hBd := c.B_dvd hrB
  obtain ⟨A1, hA1, -, h1⟩ := c.rA_split hrA
  obtain ⟨-, hD2⟩ := c.rA_D hA1 h1
  have hPGD : p ^ a ∣ Nat.gcd (p ^ a) (B13 q) * Nat.gcd (p ^ a) (r + 1) :=
    (Nat.Coprime.pow_left a (c.bigH c.hp hpT)).dvd_of_dvd_mul_right c.E1g
  have hG12 : Nat.gcd (p ^ a) (B13 q) < p ^ 12 := by
    have h1 : Nat.gcd (p ^ a) (B13 q) ≤ B13 q := Nat.le_of_dvd (B13_pos q) (Nat.gcd_dvd_right _ _)
    have h2 := c.B_lt_T12 hqT
    have h3 : T ^ 12 < p ^ 12 := Nat.pow_lt_pow_left hpT (by norm_num)
    omega
  obtain ⟨j, -, hGj⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_left (p ^ a) (B13 q))
  obtain ⟨i, -, hDi⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_left (p ^ a) (r + 1))
  have hj11 : j ≤ 11 := by
    by_contra h
    have : p ^ 12 ≤ p ^ j := Nat.pow_le_pow_right c.hp.pos (by omega)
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
  have ha23 : a ≤ 23 := by omega
  have hj6 : 6 ≤ j := by have := c.ha; omega
  have hBG : B13 q / Nat.gcd (B13 q) T = p ^ j := by
    have hcopT : Nat.Coprime (p ^ a) T := Nat.Coprime.pow_left a (c.bigT c.hp hpT)
    have e1 : Nat.gcd (B13 q) (p ^ a * T) = Nat.gcd (B13 q) (p ^ a) * Nat.gcd (B13 q) T :=
      Nat.Coprime.gcd_mul (B13 q) hcopT
    rw [Nat.gcd_eq_left hBd] at e1
    have hgT : 0 < Nat.gcd (B13 q) T := Nat.gcd_pos_of_pos_left _ (B13_pos q)
    rw [← hGj, Nat.gcd_comm (p ^ a) (B13 q)]
    calc B13 q / Nat.gcd (B13 q) T =
          Nat.gcd (B13 q) (p ^ a) * Nat.gcd (B13 q) T / Nat.gcd (B13 q) T := by rw [← e1]
      _ = Nat.gcd (B13 q) (p ^ a) := Nat.mul_div_cancel _ hgT
  have hr : A / Nat.gcd A (q * q * q * q * q * q * q * q * q * q * q * q * T) = r :=
    strip c.hr.pos hrA c.D1 (c.cop_qT c.hr c.hqr.symm hrT) c.Apos
  have hs : ok12iM a q (B13 q / Nat.gcd (B13 q) (26 * (a + 1))) = true :=
    allOdd_spec (ok12i_true c.ha ha23) q c.q3 (by have := c.hT; omega) (by have := c.hqo; omega)
  rw [← c.hT, hBG] at hs
  have hP : ok12iP a q p = true → False := by
    intro h
    simp only [ok12iP] at h
    rw [← c.hT, ← c.hA, hr] at h
    exact c.chkF h
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 6 := ⟨j - 6, by omega⟩
  exact hP (ok12iM_spec hs (by omega) rfl)

/-- `p > T > q`, `r > T`, `r ∣ B`: `A ∣ q¹² T < T¹³` forces `a = 12` and `p ≤ 547`, and
`σ(p¹²) ∤ 338 q¹²` (kernel search `ok12ii`). -/
theorem bsb_rB (hpT : T < p) (hqT : q < T) (hrA : ¬ r ∣ A) : False := by
  have hAd := c.A_dvd hrA
  have hA_le : A ≤ q * q * q * q * q * q * q * q * q * q * q * q * T :=
    Nat.le_of_dvd (by have := c.q3; have := c.Tpos; positivity) hAd
  have hq12 : q * q * q * q * q * q * q * q * q * q * q * q * T < T ^ 13 := by
    calc q * q * q * q * q * q * q * q * q * q * q * q * T = q ^ 12 * T := by ring
      _ < T ^ 12 * T := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hqT (by norm_num)) c.Tpos
      _ = T ^ 13 := by ring
  have hAlt := c.Alt
  have ha12 : a = 12 := by
    by_contra h
    have h1 : p ^ 13 ≤ p ^ a := Nat.pow_le_pow_right c.hp.pos (by have := c.ha; omega)
    have h2 : T ^ 13 < p ^ 13 := Nat.pow_lt_pow_left hpT (by norm_num)
    omega
  have hT338 : T = 338 := by rw [c.hT, ha12]
  have hp547 : p ≤ 547 := by
    by_contra h
    have hp549 : 549 ≤ p := by have := c.hpo; omega
    have h1 : 749666550469685041251761511208401 ≤ p ^ 12 := by
      have := Nat.pow_le_pow_left hp549 12
      norm_num at this
      exact this
    rw [ha12] at hAlt
    have hq337 : q ≤ 337 := by omega
    have h3 : q * q * q * q * q * q * q * q * q * q * q * q ≤ 337 * 337 * 337 * 337 * 337 * 337 * 337 * 337 * 337 * 337 * 337 * 337 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq337 hq337) hq337) hq337) hq337) hq337) hq337) hq337) hq337) hq337) hq337) hq337
    rw [hT338] at hA_le
    omega
  have hs := ok12ii_true (by omega) hp547 c.hpo
  have hs2 := allOdd_spec hs q c.q3 (by omega) (by have := c.hqo; omega)
  simp only [bne_iff_ne, ne_eq] at hs2
  apply hs2
  rw [show gs p 12 = A by rw [c.hA, ha12], show (338 : ℕ) = T by rw [hT338]]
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

/-- `p, q < T`: `p^a < T¹⁴`, given `gcd(p^a, B) ≤ 3 p T` when a prime `r > T` divides `A` (the
other case is `lift_case`). If `r < T` or `r ∣ B`, then `p^a < A ≤ r q¹² T`; if `r ∣ A`, then
`p^a ≤ p G² H² < 9 p³ T⁴` with `G = gcd(p^a, B)`. -/
theorem pq_bound (hpT : p < T) (hqT : q < T)
    (hG : T < r → r ∣ A → Nat.gcd (p ^ a) (B13 q) ≤ 3 * p * T) : p ^ a < T ^ 14 := by
  have hT0 := c.Tpos
  have hT338 := c.T338
  have hq12 : q * q * q * q * q * q * q * q * q * q * q * q ≤ T ^ 12 := by
    calc q * q * q * q * q * q * q * q * q * q * q * q = q ^ 12 := by ring
      _ ≤ T ^ 12 := Nat.pow_le_pow_left hqT.le 12
  have hq12T : q * q * q * q * q * q * q * q * q * q * q * q * T ≤ T ^ 13 := by
    calc q * q * q * q * q * q * q * q * q * q * q * q * T ≤ T ^ 12 * T := Nat.mul_le_mul_right T hq12
      _ = T ^ 13 := by ring
  have hT1314 : T ^ 13 < T ^ 14 := Nat.pow_lt_pow_right (by omega) (by norm_num)
  have hH := c.HT
  rcases c.ne_T c.hro with hrT | hrT
  · -- `r < T`: `A ∣ r q¹² T`
    have h1 : A ≤ r * (q * q * q * q * q * q * q * q * q * q * q * q * T) :=
      Nat.le_of_dvd (by have := c.hr.pos; have := c.q3; positivity) c.D1
    have h2 : r * (q * q * q * q * q * q * q * q * q * q * q * q * T) ≤ T * T ^ 13 := Nat.mul_le_mul hrT.le hq12T
    have h3 : T * T ^ 13 = T ^ 14 := by ring
    have h4 := c.Alt
    omega
  rcases c.rAB hrT with hrA | hrB
  · -- `r ∣ A`: `p^a ≤ p G² H²`
    have h := c.pa_le_G hrA
    have hG3 := hG hrT hrA
    have hGG := Nat.mul_le_mul hG3 hG3
    have hHH : H * H < T * T := Nat.mul_lt_mul'' hH hH
    have hp3 : p * p * p < T * T * T := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hpT hpT) hpT
    have hT7 : 9 ≤ T ^ 7 := le_trans (by omega : 9 ≤ T) (Nat.le_self_pow (by norm_num) T)
    calc p ^ a ≤ p * (Nat.gcd (p ^ a) (B13 q) * Nat.gcd (p ^ a) (B13 q)) * (H * H) := h
      _ ≤ p * ((3 * p * T) * (3 * p * T)) * (H * H) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hGG)
      _ < p * ((3 * p * T) * (3 * p * T)) * (T * T) :=
          Nat.mul_lt_mul_of_pos_left hHH (by have := c.hp.pos; positivity)
      _ = 9 * (p * p * p) * T ^ 4 := by ring
      _ < 9 * (T * T * T) * T ^ 4 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp3 (by norm_num))
            (by positivity)
      _ = 9 * T ^ 7 := by ring
      _ ≤ T ^ 7 * T ^ 7 := Nat.mul_le_mul_right _ hT7
      _ = T ^ 14 := by ring
  · -- `r ∣ B`: `A ∣ q¹² T`
    have h1 : A ≤ q * q * q * q * q * q * q * q * q * q * q * q * T :=
      Nat.le_of_dvd (by have := c.q3; positivity) (c.A_dvd (fun h => c.not_both hrT h hrB))
    have h4 := c.Alt
    omega

/-- `p, q < T`, `r ∣ A`: then `p ∣ B` (otherwise `p^a ≤ p H² < p T²`), so `p = 13` or
`p ≡ 1 (mod 26)`. After `lift_case`, `p^a < T¹⁴` and the search `okPQ` ran: `A / gcd(A, q¹² T)`
divides `r`; if it is `r` the search tried `(q, r)`; if it is `1`, then `r < T` (tried), since a
prime `r > T` dividing `A` would be `A / gcd(A, q¹² T)`. -/
theorem pq_rA (hpT : p < T) (hqT : q < T) (hrA : r ∣ A) : False := by
  have hpB : p ∣ B13 q := by
    by_contra hpB
    have hG1 : Nat.gcd (p ^ a) (B13 q) = 1 :=
      Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hpB)
    have h := c.pa_le_G hrA
    rw [hG1] at h
    have hHH : H * H < T * T := Nat.mul_lt_mul'' c.HT c.HT
    obtain ⟨M, hM⟩ : ∃ M, a = M + 1 := ⟨a - 1, by have := c.ha; omega⟩
    have h1 : p * p ^ M < p * (T * T) := by
      calc p * p ^ M = p ^ a := by rw [hM, pow_succ]; ring
        _ ≤ p * (1 * 1) * (H * H) := h
        _ = p * (H * H) := by ring
        _ < p * (T * T) := Nat.mul_lt_mul_of_pos_left hHH c.hp.pos
    have h2 : p ^ M < T * T := Nat.lt_of_mul_lt_mul_left h1
    have h3 : 3 ^ M ≤ p ^ M := Nat.pow_le_pow_left c.p3 M
    have h4 := pow_big0 M (by have := c.ha; omega)
    have h5 : T * T = (26 * (M + 2)) ^ 2 := by rw [c.hT, hM]; ring
    omega
  have hp13 : p = 13 ∨ p % 26 = 1 := by
    by_cases h13 : p = 13
    · exact Or.inl h13
    · have := p_mod13 c.hp h13 hpB
      have := c.hpo
      right
      omega
  have hT3 : T ≤ 3 * p * T := by
    have h := Nat.mul_le_mul_right T (show 1 ≤ 3 * p by have := c.p3; omega)
    rwa [one_mul] at h
  have hG : T < r → r ∣ A → Nat.gcd (p ^ a) (B13 q) ≤ 3 * p * T := by
    intro hrT hrA'
    by_contra hc
    rw [Nat.gcd_comm] at hc
    exact c.lift_case hpT hrT hrA' (by omega) (not_le.1 hc)
  have hP := c.okPQ' hpT hp13 (c.pq_bound hpT hqT hG)
  have hs := allOdd_spec hP q c.q3 (by have := c.Tev; omega) (by have := c.hqo; omega)
  have hA2 : A / Nat.gcd A (q * q * q * q * q * q * q * q * q * q * q * q * T) ∣ r := div_gcd_dvd c.Apos c.D1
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

/-- `p, q < T`, `r ∤ A`: `A ∣ q¹² T`, so `p^a < T¹³` and `A / gcd(A, T) = q^α` with
`1 ≤ α ≤ 12`; the roots search tried `q`: `r = B / gcd(B, p^a T)` if `r > T`, every `r < T`
otherwise. -/
theorem pq_rB (hpT : p < T) (hqT : q < T) (hrA : ¬ r ∣ A) : False := by
  have hAd := c.A_dvd hrA
  have hb : p ^ a < 531441 * p ^ 12 * T ^ 13 := by
    have h1 : A ≤ q * q * q * q * q * q * q * q * q * q * q * q * T := Nat.le_of_dvd (by have := c.q3; have := c.Tpos; positivity) hAd
    have h2 : q * q * q * q * q * q * q * q * q * q * q * q * T < T ^ 13 := by
      calc q * q * q * q * q * q * q * q * q * q * q * q * T = q ^ 12 * T := by ring
        _ < T ^ 12 * T := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hqT (by norm_num)) c.Tpos
        _ = T ^ 13 := by ring
    have h3 : 1 * T ^ 13 ≤ 531441 * p ^ 12 * T ^ 13 :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (by have := c.hp.pos; positivity))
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
  · have hrB : r ∣ B13 q := by
      rcases c.rAB hrT with h | h
      · exact absurd h hrA
      · exact h
    rw [strip c.hr.pos hrB c.D2 (c.cop_paT c.hr c.hpr.symm hrT) (B13_pos q)] at hY1
    exact c.chkF hY1

/-- `p, q < T`. -/
theorem cfg_pq (hpT : p < T) (hqT : q < T) : False := by
  by_cases hrA : r ∣ A
  · exact c.pq_rA hpT hqT hrA
  · exact c.pq_rB hpT hqT hrA

/-- `p < T < q`, `r < T`: impossible. `A = q¹² u` with `u ∣ r T`, and
`q¹² < B ≤ gcd(B, p^a) r T ≤ (q + (p - 1) u) T² ≤ (q + T³) T² < q¹²`. -/
theorem cfg_qbs (hpT : p < T) (hqT : T < q) (hrT : r < T) : False := by
  have hCT : r + 1 ≤ T := by have := c.Tev; have := c.hro; omega
  have hqC : ¬ q ∣ r + 1 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  obtain ⟨u, hu, hurT, -⟩ := c.qA_split hqT hqC
  have hrT0 : 0 < r * T := Nat.mul_pos c.hr.pos c.Tpos
  have hule : u ≤ r * T := Nat.le_of_dvd hrT0 hurT
  have hG2 : Nat.gcd (B13 q) (p ^ a) ≤ q + (p - 1) * u :=
    Nat.le_of_dvd (by have := c.q3; omega) (c.qA_G hu)
  have hB : B13 q ≤ Nat.gcd (B13 q) (p ^ a) * (r * T) :=
    le_gcd_mul hrT0 (pow_pos c.hp.pos a)
      (by have h := c.D2; rw [show r * (p ^ a * T) = p ^ a * (r * T) by ring] at h; exact h)
  have hrT2 : r * T ≤ T * T := Nat.mul_le_mul_right T hrT.le
  have hpu : (p - 1) * u ≤ T * (T * T) := Nat.mul_le_mul (by omega) (le_trans hule hrT2)
  have hQ : q * q * q * q * q * q * q * q * q * q * q * q < (q + T * (T * T)) * (T * T) := by
    calc q * q * q * q * q * q * q * q * q * q * q * q < B13 q := B13_gt q
      _ ≤ Nat.gcd (B13 q) (p ^ a) * (r * T) := hB
      _ ≤ (q + T * (T * T)) * (T * T) := Nat.mul_le_mul (by omega) hrT2
  have f1 : T * (T * T) ≤ q * (q * q) := Nat.mul_le_mul hqT.le (Nat.mul_le_mul hqT.le hqT.le)
  have f2 : T * T ≤ q * q := Nat.mul_le_mul hqT.le hqT.le
  have f3 : (q + T * (T * T)) * (T * T) ≤ (q + q * (q * q)) * (q * q) :=
    Nat.mul_le_mul (by omega) f2
  have f4 : (q + q * (q * q)) * (q * q) = q * q * q + q * q * q * q * q := by ring
  have g3 : q * q * q * 3 ≤ q * q * q * q := Nat.mul_le_mul_left _ c.q3
  have g4 : q * q * q * q * 3 ≤ q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
  have g5 : q * q * q * q * q * 3 ≤ q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
  have g6 : q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
  have g7 : q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
  have g8 : q * q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
  have g9 : q * q * q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
  have g10 : q * q * q * q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
  have g11 : q * q * q * q * q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
  have g0 : 0 < q * q * q := by have := c.q3; positivity
  omega

end Ctx

/-- The abundancy argument of case 6. From `(p - 1) A + 1 = p P` and `P Z T = A (Z + X) H`:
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

/-! ### `p < T < q, r` (case 6) -/

/-- `p < T < q, r`: `q < r`. Otherwise `q ∤ r + 1` (parity), so `A = q¹² u`, and
`q¹² < B ≤ gcd(B, p^a) r T` (or `≤ gcd(B, p^a) T`) with `gcd(B, p^a) ≤ q + (p - 1) u` is too
small. -/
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
    have hG2 : Nat.gcd (B13 q) (p ^ a) ≤ q + (p - 1) * u :=
      Nat.le_of_dvd (by have := c.q3; omega) (c.qA_G hu)
    have hp1 : p - 1 ≤ T := by omega
    have g2 : q * q * 3 ≤ q * q * q := Nat.mul_le_mul_left _ c.q3
    have g3 : q * q * q * 3 ≤ q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have g4 : q * q * q * q * 3 ≤ q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have g5 : q * q * q * q * q * 3 ≤ q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have g6 : q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have g7 : q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have g8 : q * q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have g9 : q * q * q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have g10 : q * q * q * q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have g11 : q * q * q * q * q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have g0 : 0 < q * q := by have := c.q3; positivity
    by_cases hrB : r ∣ B13 q
    · -- `r ∤ A`, so `u ∣ T`
      have hrA : ¬ r ∣ A := fun h' => c.not_both hrT h' hrB
      have huT : u ∣ T := by
        have hru : Nat.Coprime u r := ((Nat.Prime.coprime_iff_not_dvd c.hr).2 fun h' =>
          hrA (by rw [hu]; exact Dvd.dvd.mul_left h' _)).symm
        exact hru.dvd_of_dvd_mul_left hurT
      have huT' : u ≤ T := Nat.le_of_dvd c.Tpos huT
      have hB : B13 q ≤ Nat.gcd (B13 q) (p ^ a) * (r * T) :=
        le_gcd_mul (Nat.mul_pos c.hr.pos c.Tpos) (pow_pos c.hp.pos a)
          (by have h' := c.D2; rw [show r * (p ^ a * T) = p ^ a * (r * T) by ring] at h'; exact h')
      have hpu : (p - 1) * u ≤ T * T := Nat.mul_le_mul hp1 huT'
      have hrq : r * T ≤ q * T := Nat.mul_le_mul_right T h.le
      have hQ : q * q * q * q * q * q * q * q * q * q * q * q < (q + T * T) * (q * T) := by
        calc q * q * q * q * q * q * q * q * q * q * q * q < B13 q := B13_gt q
          _ ≤ Nat.gcd (B13 q) (p ^ a) * (r * T) := hB
          _ ≤ (q + T * T) * (q * T) := Nat.mul_le_mul (by omega) hrq
      have f1 : T * T ≤ q * q := Nat.mul_le_mul hqT.le hqT.le
      have f2 : q * T ≤ q * q := Nat.mul_le_mul_left q hqT.le
      have f3 : (q + T * T) * (q * T) ≤ (q + q * q) * (q * q) := Nat.mul_le_mul (by omega) f2
      have f4 : (q + q * q) * (q * q) = q * q * q + q * q * q * q := by ring
      omega
    · -- `B ∣ p^a T`
      have hB : B13 q ≤ Nat.gcd (B13 q) (p ^ a) * T :=
        le_gcd_mul c.Tpos (pow_pos c.hp.pos a) (c.B_dvd hrB)
      have hule : u ≤ q * T := le_trans (Nat.le_of_dvd (Nat.mul_pos c.hr.pos c.Tpos) hurT)
        (Nat.mul_le_mul_right T h.le)
      have hpu : (p - 1) * u ≤ T * (q * T) := Nat.mul_le_mul hp1 hule
      have hQ : q * q * q * q * q * q * q * q * q * q * q * q < (q + T * (q * T)) * T := by
        calc q * q * q * q * q * q * q * q * q * q * q * q < B13 q := B13_gt q
          _ ≤ Nat.gcd (B13 q) (p ^ a) * T := hB
          _ ≤ (q + T * (q * T)) * T := Nat.mul_le_mul_right T (by omega)
      have f1 : (q + T * (q * T)) * T = q * T + q * (T * T * T) := by ring
      have f2 : q * T ≤ q * q := Nat.mul_le_mul_left q hqT.le
      have f3 : T * T * T ≤ q * q * q := Nat.mul_le_mul (Nat.mul_le_mul hqT.le hqT.le) hqT.le
      have f4 : q * (T * T * T) ≤ q * (q * q * q) := Nat.mul_le_mul_left q f3
      have f5 : q * (q * q * q) = q * q * q * q := by ring
      omega

/-- `q < r`: `q < 3 p T`, from `abund6` with `Z = q¹² r`, `X = (q¹¹ + ⋯ + q + 1) r + B`. -/
theorem q_lt_3pT (hqr : q < r) : q < 3 * p * T := by
  obtain ⟨X, hX⟩ : ∃ X, X = (q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q + q * q * q * q * q * q * q + q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1) * r + B13 q := ⟨_, rfl⟩
  have eB : B13 q * (r + 1) = q * q * q * q * q * q * q * q * q * q * q * q * r + X := by rw [hX, B13]; ring
  have hN' : p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * r) * T = A * (q * q * q * q * q * q * q * q * q * q * q * q * r + X) * H := by
    rw [← eB]
    calc p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * r) * T = p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q) * r * T := by ring
      _ = A * B13 q * (r + 1) * H := c.hN
      _ = A * (B13 q * (r + 1)) * H := by ring
  have hodd : p * p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * r) % 2 = 1 := by
    have hp' : Odd p := Nat.odd_iff.2 c.hpo
    have hq' : Odd q := Nat.odd_iff.2 c.hqo
    have hr' : Odd r := Nat.odd_iff.2 c.hro
    exact Nat.odd_iff.1 ((hp'.mul hp'.pow).mul ((((((((((((hq'.mul hq').mul hq').mul hq').mul hq').mul hq').mul hq').mul hq').mul hq').mul hq').mul hq').mul hq').mul hr'))
  have hZ := abund6 c.geom' hN' (lt_trans c.HT c.pa_gt_T) c.Hpos c.Tpos
    (by have := c.hq.pos; have := c.hr.pos; positivity) hodd c.hpo
  have hq3 := c.q3
  have hK : q < 3 * (p * H) := by
    by_contra hc
    have hc := not_lt.1 hc
    have g2 : 3 * (p * H * X) ≤ q * X := by
      calc 3 * (p * H * X) = 3 * (p * H) * X := by ring
        _ ≤ q * X := Nat.mul_le_mul_right _ hc
    have g3 : q * B13 q < r * B13 q := Nat.mul_lt_mul_of_pos_right hqr (B13_pos q)
    have g4 : q * X = q * ((q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q + q * q * q * q * q * q * q + q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1) * r) + q * B13 q := by rw [hX]; ring
    have g5 : q * ((q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q + q * q * q * q * q * q * q + q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1) * r) + r * B13 q = r * (2 * (q * q * q * q * q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q) + 2 * (q * q * q * q * q) + 2 * (q * q * q * q) + 2 * (q * q * q) + 2 * (q * q) + 2 * q + 1) := by rw [B13]; ring
    have i1 : q * 3 ≤ q * q := Nat.mul_le_mul_left _ c.q3
    have i2 : q * q * 3 ≤ q * q * q := Nat.mul_le_mul_left _ c.q3
    have i3 : q * q * q * 3 ≤ q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have i4 : q * q * q * q * 3 ≤ q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have i5 : q * q * q * q * q * 3 ≤ q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have i6 : q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have i7 : q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have i8 : q * q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have i9 : q * q * q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have i10 : q * q * q * q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have i11 : q * q * q * q * q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have g6 : 2 * (q * q * q * q * q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q) + 2 * (q * q * q * q * q) + 2 * (q * q * q * q) + 2 * (q * q * q) + 2 * (q * q) + 2 * q + 1 ≤ 3 * (q * q * q * q * q * q * q * q * q * q * q * q) := by omega
    have g7 := Nat.mul_le_mul_left r g6
    have g8 : r * (3 * (q * q * q * q * q * q * q * q * q * q * q * q)) = 3 * (q * q * q * q * q * q * q * q * q * q * q * q * r) := by ring
    omega
  have hpH : p * H < p * T := Nat.mul_lt_mul_of_pos_left c.HT c.hp.pos
  have e : 3 * p * T = 3 * (p * T) := by ring
  omega

/-- Case 6, `r ∣ B` (so `r ∤ A`): `A ∣ q¹² T`, so `A / gcd(A, T) = q^α` with `1 ≤ α ≤ 12`, and
`r = B / gcd(B, p^a T)`; `p^a < A ≤ q¹² T < 3¹² p¹² T¹³`. -/
theorem bb_rB (hpT : p < T) (_hqT : T < q) (hrT : T < r) (hqr : q < r) (hrB : r ∣ B13 q) :
    False := by
  have hrA : ¬ r ∣ A := fun h => c.not_both hrT h hrB
  have hAd := c.A_dvd hrA
  have h3 := c.q_lt_3pT hqr
  have hb : p ^ a < 531441 * p ^ 12 * T ^ 13 := by
    have h1 : A ≤ q * q * q * q * q * q * q * q * q * q * q * q * T :=
      Nat.le_of_dvd (by have := c.q3; have := c.Tpos; positivity) hAd
    have h2 : q * q * q * q * q * q * q * q * q * q * q * q * T < (3 * p * T) ^ 12 * T := by
      calc q * q * q * q * q * q * q * q * q * q * q * q * T = q ^ 12 * T := by ring
        _ < (3 * p * T) ^ 12 * T :=
            Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h3 (by norm_num)) c.Tpos
    have h5 : (3 * p * T) ^ 12 * T = 531441 * p ^ 12 * T ^ 13 := by ring
    have h6 := c.Alt
    omega
  have hR := c.okRoots' hpT hb
  obtain ⟨k, hk, hM⟩ := c.M_pow hAd
  have hY := okRoots_k hR hk hM
  simp only [okY, okR, Bool.and_eq_true] at hY
  have hk1 := hY.1
  rw [strip c.hr.pos hrB c.D2 (c.cop_paT c.hr c.hpr.symm hrT) (B13_pos q)] at hk1
  exact c.chkF hk1

/-- Case 6, `r ∣ A` (so `r ∤ B`): `B ∣ p^a T` gives `gcd(B, p^a) ≥ B / T > T¹¹ > 3 p T`, and
`lift_case` applies (`q < 3 p T`). -/
theorem bb_rA (hpT : p < T) (hqT : T < q) (hrT : T < r) (hqr : q < r) (hrA : r ∣ A) : False := by
  have hrB : ¬ r ∣ B13 q := fun h => c.not_both hrT hrA h
  have hBd := c.B_dvd hrB
  have h3 := c.q_lt_3pT hqr
  have hT338 := c.T338
  have hBG : B13 q ≤ Nat.gcd (B13 q) (p ^ a) * T := le_gcd_mul c.Tpos (pow_pos c.hp.pos a) hBd
  have hT12 : T ^ 12 < B13 q := by
    have h1 : T ^ 12 < q ^ 12 := Nat.pow_lt_pow_left hqT (by norm_num)
    have h2 := B13_gt q
    have e : q ^ 12 = q * q * q * q * q * q * q * q * q * q * q * q := by ring
    omega
  have hG11 : T ^ 11 < Nat.gcd (B13 q) (p ^ a) := by
    by_contra hc
    have hc := not_lt.1 hc
    have h1 := Nat.mul_le_mul_right T hc
    have e : T ^ 11 * T = T ^ 12 := by ring
    omega
  have h3T : 3 * p * T < T ^ 11 := by
    have e1 : 3 * T ≤ T * T := Nat.mul_le_mul_right T (by omega)
    have e2 : 3 * p < T * T := by omega
    calc 3 * p * T < T * T * T := Nat.mul_lt_mul_of_pos_right e2 c.Tpos
      _ = T ^ 3 := by ring
      _ ≤ T ^ 11 := Nat.pow_le_pow_right c.Tpos (by norm_num)
  exact c.lift_case hpT hrT hrA h3 (lt_trans h3T hG11)

/-- `p < T < q, r` (case 6). -/
theorem cfg_qbb (hpT : p < T) (hqT : T < q) (hrT : T < r) : False := by
  have hqr := c.r_gt_q hpT hqT hrT
  rcases c.rAB hrT with hrA | hrB
  · exact c.bb_rA hpT hqT hrT hqr hrA
  · exact c.bb_rB hpT hqT hrT hqr hrB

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
    (hpr : p ≠ r) (hqr : q ≠ r) (hn : OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 12 * r)) :
    gs p a * B13 q * (r + 1) ∣ p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q) * r * (26 * (a + 1)) := by
  have hdvd : σ 1 (p ^ a * q ^ 12 * r) ∣ p ^ a * q ^ 12 * r * σ 0 (p ^ a * q ^ 12 * r) := by
    have h' := hn.2
    rwa [← sigma_one_apply, ← sigma_zero_apply] at h'
  have c1 : Nat.Coprime (p ^ a) (q ^ 12) := Nat.Coprime.pow a 12 ((Nat.coprime_primes hp hq).2 hpq)
  have c2 : Nat.Coprime (p ^ a * q ^ 12) r :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a ((Nat.coprime_primes hp hr).2 hpr))
      (Nat.Coprime.pow_left 12 ((Nat.coprime_primes hq hr).2 hqr))
  have s1 : ∀ x : ℕ, x.Prime → σ 1 x = x + 1 := fun x hx => by
    have := sigma_one_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    rw [this, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]
  have s0 : ∀ x : ℕ, x.Prime → σ 0 x = 2 := fun x hx => by
    have := sigma_zero_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    exact this
  have sq1 : σ 1 (q ^ 12) = B13 q := by
    rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, B13]
    ring
  rw [isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    sigma_one_apply_prime_pow hp, ← gs_eq_sum, sigma_zero_apply_prime_pow hp, sq1,
    sigma_zero_apply_prime_pow hq, s1 r hr, s0 r hr] at hdvd
  rw [show p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q) * r * (26 * (a + 1)) =
    p ^ a * q ^ 12 * r * ((a + 1) * (12 + 1) * 2) by ring]
  exact hdvd

/-- The step: no odd `p^a q¹² r` (distinct primes, `a ≥ 12`) is harmonic. -/
theorem step_H1 : ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 12 ≤ a →
    Odd (p ^ a * q ^ 12 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 12 * r) := by
  intro p q r a hp hq hr hpq hpr hqr ha hodd hn
  obtain ⟨H, hH⟩ := harmonic_dvd hp hq hr hpq hpr hqr hn
  have hpodd : p % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat ((dvd_pow_self p (by omega)).mul_right (q ^ 12) |>.mul_right r))
  have hqodd : q % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat (((dvd_pow_self q (by norm_num)).mul_left (p ^ a)).mul_right r))
  have hrodd : r % 2 = 1 := Nat.odd_iff.1 (hodd.of_dvd_nat (Dvd.intro_left _ rfl))
  exact (Ctx.mk hp hq hr hpq hpr hqr hpodd hqodd hrodd ha rfl rfl hH).elim

end OreQ12

theorem OMA.solution : OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := OreQ12.step_H1
