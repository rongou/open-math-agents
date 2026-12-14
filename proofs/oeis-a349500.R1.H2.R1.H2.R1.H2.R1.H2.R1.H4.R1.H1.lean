import OMAReductions.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Step oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1
-- Credit: @chinwas

/-!
# No odd harmonic number has the form `p^a q¹⁶ r`

Step `H1` of the reduction
`oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1`: if
`p, q, r` are distinct odd primes and `a ≥ 16`, then `n = p^a q¹⁶ r` is not harmonic, that is,
`σ(n) ∤ n τ(n)`.

## Method

Write `A = σ(p^a) = 1 + p + ⋯ + p^a`, `B = σ(q¹⁶) = q¹⁶ + q¹⁵ + ⋯ + 1`, `C = r + 1` and
`T = τ(n) = 34(a + 1)`, and suppose `A B C H = p^a q¹⁶ r T` (`Ctx`). Then `0 < H < T`, and a prime
above `T` is prime to `H` and to `T`. No prime equals `T`, so each of `p, q, r` is below or above
`T`; `Ctx.elim` treats the cases. A prime dividing `B` is `17` or `1` modulo `17` (`p_mod17`), and
`289 ∤ B` (`B17_not289`).

* `p > T`:
  * `q, r > T`: `H ∣ T`, so `σ(n) ≥ 2 n`, but `σ(n) / n < 2` (`cfg_bbb`).
  * `q > T > r`: `A = q¹⁶ u`, `B = p^a v`, and the abundancies force `u = v = 1`, which is
    impossible (`cfg_bbs`).
  * `q, r < T`: `p^a ∣ B < T¹⁶ < p¹⁶` (`cfg_bss`).
  * `q < T < r`, `r ∣ A`: `gcd(p^a, r + 1)² ≤ p^(a+1)` gives `a ≤ 31` and `B / gcd(B, T) = p^j`
    with `a / 2 ≤ j ≤ 15`, and the kernel rules these out (`ok16i`). `r ∤ A`: `A ∣ q¹⁶ T < p¹⁷`
    forces `a = 16` and `p ≤ 857`, and `σ(p¹⁶) / gcd(σ(p¹⁶), 578)` is not a sixteenth power
    (`ok16ii_true`).
* `p < T < q`:
  * `r < T`: `A = q¹⁶ u` with `u ∣ r T`, and `gcd(B, p^a) ∣ q + (p - 1) u` (`undec_cong`) makes
    `B ≤ gcd(B, p^a) r T` too small (`cfg_qbs`).
  * `r > T`: then `r > q` (`r_gt_q`), and the abundancy identity gives `q < 3 p T`
    (`q_lt_3pT`). If `r ∣ A`, `rA_lift` applies (`bb_rA`); otherwise `roots_case` (`bb_rB`).
* `p, q < T` (`cfg_pq`): if `r ∣ A`, `rA_lift` applies (`pq_rA`); otherwise `A ≤ q¹⁶ T < T¹⁷`
  and `roots_case` (`pq_rB`).

`roots_case`: `r ∤ A`, `p < T`, `q < 3 p T` and `p^a < 3¹⁶ p¹⁶ T¹⁷` are impossible. Here `A ∣ q¹⁶ T`,
so `A / gcd(A, T) = q^α` with `1 ≤ α ≤ 16` (`M_pow`), and `a ≤ 165` (`a_le3`). The kernel runs
over the odd `p < T` (`srch`) and checks, for each `α`, that `(3 p T)^α T ≤ p^a`, impossible as
`p^a < A ≤ q^α T`, or that `A / gcd(A, T)` is not an `α`-th power (`okRoots`).

`rA_lift`: `r ∣ A`, `p < T` and `q < 3 p T` are impossible. Here `p^a ≤ p G² H²` with
`G = gcd(p^a, B) = p^j` (`pa_le_G`), too small unless `p ∣ B` and `p ≠ 17`; then
`p ≡ 1 (mod 34)`, `p ≥ 103` (`p103`) and `p^a < 3³² p³³ T³⁴` (`rA_bound`), so `a ≤ 100` and
`p < T ≤ 3434`. `q mod p` is a seventeenth root of `1` other than `1` (`q_mod_ne_one`), and the
kernel lifts every such root to a seventeenth root `w` of `1` modulo `p⁶` with `10302 p ≤ w < p⁶`,
for every `p ≡ 1 (mod 34)` in that range with no divisor `d ≤ √p` (`lift_all`). If `j ≥ 6`, then
`q ≡ w (mod p⁶)` (`lift_unique`), impossible as `q < 3 p T ≤ 10302 p`; so `j ≤ 5`, and
`p^a ≤ p¹¹ H² < p¹⁵`.

Roots in the kernel use Newton's method (`iroot`) and every result is checked (`rootOK`); lifts use
repeated squaring (`powMod`) and are checked too.
-/
namespace OreQ16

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

/-! ## `B = σ(q¹⁶) = q¹⁶ + q¹⁵ + ⋯ + q + 1` -/

def B17 (q : ℕ) : ℕ :=
  q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q + q * q * q * q * q * q * q + q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1

theorem B17_geom {q : ℕ} (hq : 1 ≤ q) : (q - 1) * B17 q + 1 = q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel, B17]
  ring

theorem B17_cop (q : ℕ) : Nat.Coprime (B17 q) q := by
  rw [show B17 q = (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q + q * q * q * q * q * q * q + q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1) * q + 1 by
    rw [B17]; ring]
  exact (Nat.coprime_mul_right_add_left 1 q _).2 (Nat.coprime_one_left q)

theorem B17_gt (q : ℕ) : q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q < B17 q := by rw [B17]; omega

theorem B17_pos (q : ℕ) : 0 < B17 q := by rw [B17]; omega

theorem B17_le {q : ℕ} (hq : 2 ≤ q) : B17 q ≤ 2 * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) := by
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
  have h12 : q * q * q * q * q * q * q * q * q * q * q * q * 2 ≤ q * q * q * q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left (q * q * q * q * q * q * q * q * q * q * q * q) hq
  have h13 : q * q * q * q * q * q * q * q * q * q * q * q * q * 2 ≤ q * q * q * q * q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left (q * q * q * q * q * q * q * q * q * q * q * q * q) hq
  have h14 : q * q * q * q * q * q * q * q * q * q * q * q * q * q * 2 ≤ q * q * q * q * q * q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left (q * q * q * q * q * q * q * q * q * q * q * q * q * q) hq
  have h15 : q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * 2 ≤ q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) hq
  rw [B17]
  omega

theorem B17_lt {q : ℕ} (hq : 1 ≤ q) : B17 q < (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) := by
  have e : (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) =
      B17 q + (15 * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) + 119 * (q * q * q * q * q * q * q * q * q * q * q * q * q * q) + 559 * (q * q * q * q * q * q * q * q * q * q * q * q * q) + 1819 * (q * q * q * q * q * q * q * q * q * q * q * q) + 4367 * (q * q * q * q * q * q * q * q * q * q * q) + 8007 * (q * q * q * q * q * q * q * q * q * q) + 11439 * (q * q * q * q * q * q * q * q * q) + 12869 * (q * q * q * q * q * q * q * q) + 11439 * (q * q * q * q * q * q * q) + 8007 * (q * q * q * q * q * q) + 4367 * (q * q * q * q * q) + 1819 * (q * q * q * q) + 559 * (q * q * q) + 119 * (q * q) + 15 * q) := by rw [B17]; ring
  omega

theorem B17_not289 (q : ℕ) : ¬ 289 ∣ B17 q := by
  intro h
  have key : ∀ x : ZMod 289, (((((((((((((((x + 1) * x + 1) * x + 1) * x + 1) * x + 1) * x + 1) * x + 1) * x + 1) * x + 1) * x + 1) * x + 1) * x + 1) * x + 1) * x + 1) * x + 1) * x + 1 ≠ 0 := by
    decide +kernel
  apply key (q : ZMod 289)
  have h0 := (ZMod.natCast_eq_zero_iff (B17 q) 289).2 h
  rw [B17] at h0
  push_cast at h0
  linear_combination h0

/-- `g ∣ B` and `g ∣ m q¹⁶ + 1` give `g ∣ q + m`. -/
theorem undec_cong {g q m : ℕ} (h1 : g ∣ B17 q) (h2 : g ∣ m * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) + 1) :
    g ∣ q + m := by
  have i1 : (g : ℤ) ∣ (B17 q : ℤ) := by exact_mod_cast h1
  have i2 : (g : ℤ) ∣ (m : ℤ) * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) + 1 := by exact_mod_cast h2
  have i3 : (g : ℤ) ∣ (q : ℤ) + m := by
    have e : (q : ℤ) + m =
        q * ((m : ℤ) * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) + 1) - (m : ℤ) * (q - 1) * (B17 q : ℤ) := by
      rw [B17]; push_cast; ring
    rw [e]
    exact dvd_sub (Dvd.dvd.mul_left i2 _) (Dvd.dvd.mul_left i1 _)
  exact_mod_cast i3

/-- Seventeenth roots of `1` modulo `p^k` (`p ≠ 17` prime) are fixed by their residue modulo `p`. -/
theorem lift_unique {p k : ℕ} {x w : ℤ} (hp : p.Prime) (hp17 : p ≠ 17)
    (hx : (p : ℤ) ^ k ∣ x ^ 17 - 1) (hw : (p : ℤ) ^ k ∣ w ^ 17 - 1) (hxw : (p : ℤ) ∣ x - w)
    (hpx : ¬ (p : ℤ) ∣ x) : (p : ℤ) ^ k ∣ x - w := by
  obtain ⟨S, hS⟩ : ∃ S : ℤ, S = x ^ 16 + x ^ 15 * w + x ^ 14 * w ^ 2 + x ^ 13 * w ^ 3 + x ^ 12 * w ^ 4 + x ^ 11 * w ^ 5 + x ^ 10 * w ^ 6 + x ^ 9 * w ^ 7 + x ^ 8 * w ^ 8 + x ^ 7 * w ^ 9 + x ^ 6 * w ^ 10 + x ^ 5 * w ^ 11 + x ^ 4 * w ^ 12 + x ^ 3 * w ^ 13 + x ^ 2 * w ^ 14 + x * w ^ 15 + w ^ 16 := ⟨_, rfl⟩
  have e1 : (x - w) * S = (x ^ 17 - 1) - (w ^ 17 - 1) := by rw [hS]; ring
  have e2 : 17 * x ^ 16 = S + (x - w) * (16 * x ^ 15 + 15 * x ^ 14 * w + 14 * x ^ 13 * w ^ 2 + 13 * x ^ 12 * w ^ 3 + 12 * x ^ 11 * w ^ 4 + 11 * x ^ 10 * w ^ 5 + 10 * x ^ 9 * w ^ 6 + 9 * x ^ 8 * w ^ 7 + 8 * x ^ 7 * w ^ 8 + 7 * x ^ 6 * w ^ 9 + 6 * x ^ 5 * w ^ 10 + 5 * x ^ 4 * w ^ 11 + 4 * x ^ 3 * w ^ 12 + 3 * x ^ 2 * w ^ 13 + 2 * x * w ^ 14 + w ^ 15) := by
    rw [hS]; ring
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpS : ¬ (p : ℤ) ∣ S := by
    intro h
    have h17 : (p : ℤ) ∣ 17 * x ^ 16 := by rw [e2]; exact dvd_add h (Dvd.dvd.mul_right hxw _)
    rcases hpp.dvd_or_dvd h17 with h | h
    · have : p ∣ 17 := by exact_mod_cast h
      exact hp17 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 this)
    · exact hpx (hpp.dvd_of_dvd_pow h)
  have hcop : IsCoprime ((p : ℤ) ^ k) S := by
    have : IsCoprime (p : ℤ) S := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
      exact (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => hpS (Int.ofNat_dvd_left.2 h))
    exact this.pow_left
  have h3 : (p : ℤ) ^ k ∣ (x - w) * S := by
    rw [e1]; exact dvd_sub hx hw
  exact hcop.dvd_of_dvd_mul_right h3

/-- A prime `p ≠ 17` dividing `B` does not divide `q - 1`: `q ≢ 1 (mod p)`. -/
theorem zq_ne_one {p q : ℕ} (hp : p.Prime) (hp17 : p ≠ 17) (hd : p ∣ B17 q) : (q : ZMod p) ≠ 1 := by
  have := Fact.mk hp
  have h0 : ((B17 q : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  intro h1
  rw [B17] at h0
  push_cast at h0
  rw [h1] at h0
  have h17 : ((17 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h0
  have : p ∣ 17 := (ZMod.natCast_eq_zero_iff _ _).1 h17
  exact hp17 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 this)

/-- The same, for the residue `q % p`. -/
theorem q_mod_ne_one {p q : ℕ} (hp : p.Prime) (hp17 : p ≠ 17) (hd : p ∣ B17 q) : q % p ≠ 1 := by
  intro h
  apply zq_ne_one hp hp17 hd
  rw [← ZMod.natCast_mod q p, h, Nat.cast_one]

/-- A prime `p ≠ 17` dividing `B` is `1` modulo `17` (`q` has order `17` modulo `p`). -/
theorem p_mod17 {p q : ℕ} (hp : p.Prime) (hp17 : p ≠ 17) (hd : p ∣ B17 q) : p % 17 = 1 := by
  have := Fact.mk hp
  have h0 : ((B17 q : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  have hB : (q : ZMod p) ^ 16 + (q : ZMod p) ^ 15 + (q : ZMod p) ^ 14 + (q : ZMod p) ^ 13 + (q : ZMod p) ^ 12 + (q : ZMod p) ^ 11 + (q : ZMod p) ^ 10 + (q : ZMod p) ^ 9 + (q : ZMod p) ^ 8 + (q : ZMod p) ^ 7 + (q : ZMod p) ^ 6 + (q : ZMod p) ^ 5 + (q : ZMod p) ^ 4 + (q : ZMod p) ^ 3 + (q : ZMod p) ^ 2 + (q : ZMod p) + 1 = 0 := by
    rw [B17] at h0
    push_cast at h0
    linear_combination h0
  have hx17 : (q : ZMod p) ^ 17 = 1 := by linear_combination ((q : ZMod p) - 1) * hB
  have hx1 := zq_ne_one hp hp17 hd
  have hx0 : (q : ZMod p) ≠ 0 := by
    intro h
    rw [h] at hx17
    simp at hx17
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hord : orderOf (q : ZMod p) = 17 := orderOf_eq_prime hx17 hx1
  have hdvd : orderOf (q : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hx0
  rw [hord] at hdvd
  have := hp.two_le
  omega

/-- A prime that is `1` modulo `17` is at least `103`. -/
theorem p103 {p : ℕ} (hp : p.Prime) (h17 : p % 17 = 1) : 103 ≤ p := by
  by_contra hc
  have hp2 := hp.two_le
  have : p = 18 ∨ p = 35 ∨ p = 52 ∨ p = 69 ∨ p = 86 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num at hp

/-- `3^a > 34 (a + 1)` for `a ≥ 16`. -/
theorem pow3_big : ∀ a, 16 ≤ a → 34 * (a + 1) < 3 ^ a := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    rw [pow_succ]
    omega

/-! ## The finite search

The search runs in the kernel. Integer roots are computed by Newton's method (`iroot`) and every
use is guarded by a check (`rootOK`); lifts of seventeenth roots of `1` are computed by repeated
squaring (`powMod`) and checked too, so none of these needs a proof. -/

/-- `f x && f (x + 2) && ⋯` (`n` terms). -/
def allOdd (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | x, n + 1 => f x && allOdd f (x + 2) n

/-- `f x && f (x + 1) && ⋯` (`n` terms). -/
def allFrom (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | x, n + 1 => f x && allFrom f (x + 1) n

/-- `f x && f (x + 34) && ⋯` (`n` terms). -/
def all34 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | x, n + 1 => f x && all34 f (x + 34) n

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

/-- `M` is not a `k`-th power: its integer `k`-th root is checked and its `k`-th power is not `M`. -/
def notPow (k M : ℕ) : Bool := rootOK k M (iroot k M) && iroot k M ^ k != M

/-- `r ∤ A`: `M = A / gcd(A, T)` is not `q^α` with `1 ≤ α ≤ 16` and `q < 3 p T`. An `α` with
`(3 p T)^α T ≤ p^a` is impossible, as `p^a < A ≤ M T` (`Pa` stands for `p^a`). -/
def okRoots (p Pa T M : ℕ) : Bool :=
  allBelow (fun k => decide ((3 * p * T) ^ (k + 1) * T ≤ Pa) || notPow (k + 1) M) 16

/-- `b^e % m` by repeated squaring, with fuel (used only through checks). -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f + 1, b, e, acc =>
    if e == 0 then acc else
      powMod m f (b * b % m) (e / 2) (if e % 2 == 1 then acc * b % m else acc)

/-- `w` is a seventeenth root of `1` modulo `p⁶` with `w ≡ z₀ (mod p)`, `w < p⁶` and `w ≥ 10302 p`. -/
def okW6 (p z0 w : ℕ) : Bool :=
  w ^ 17 % p ^ 6 == 1 && w % p == z0 && decide (w < p ^ 6) && decide (10302 * p ≤ w)

/-- Every seventeenth root `z₀ ≠ 1` of `1` modulo `p` lifts modulo `p⁶` to some `w ≥ 10302 p`. -/
def okLiftP (p : ℕ) : Bool :=
  allFrom (fun z0 => z0 ^ 17 % p != 1 || z0 == 1 || okW6 p z0 (powMod (p ^ 6) 64 z0 (p ^ 5) 1)) 0 p

/-- Some `d ∈ [x, x + n)` with `d * d ≤ p` divides `p` (so `p` is not prime). -/
def anyDiv (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | x, n + 1 => (decide (x * x ≤ p) && p % x == 0) || anyDiv p (x + 1) n

/-- The lift table entry for `p`: `p` has a small divisor, or `okLiftP p`. -/
def okLiftT (p : ℕ) : Bool := anyDiv p 2 60 || okLiftP p

/-- One pair `(p, a)` with `p < T = 34 (a + 1)`: the roots. -/
def okAP (p a : ℕ) : Bool :=
  okRoots p (p ^ a) (34 * (a + 1)) (gs p a / Nat.gcd (gs p a) (34 * (a + 1)))

/-- `okAP`, or `3¹⁶ T¹⁷ ≤ p^(a - 16)` (then `p^a ≥ 3¹⁶ p¹⁶ T¹⁷` and the roots are not needed). -/
def okAPb (p a : ℕ) : Bool :=
  decide (43046721 * (34 * (a + 1)) ^ 17 ≤ p ^ (a - 16)) || okAP p a

/-- The odd `p ∈ [x, x + 2n)`, for one `a`; it stops at the first `p` with `3¹⁶ T¹⁷ ≤ p^(a - 16)`,
as every larger `p` has it too. -/
def okAr (a : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | x, n + 1 => decide (43046721 * (34 * (a + 1)) ^ 17 ≤ x ^ (a - 16)) || (okAP x a && okAr a (x + 2) n)

/-- The odd `p < T = 34 (a + 1)`, for one `a`. -/
def okA (a : ℕ) : Bool := okAr a 3 (17 * (a + 1) - 1)

def okAll (a0 : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => okA a0 && okAll (a0 + 1) k

/-- `p > T > q`, `r ∣ A`: `M = B / gcd(B, T)` is not `p^j` with `p > T` and `a / 2 ≤ j ≤ 15`
(a `j` with `M ≤ T^j` is impossible). -/
def ok16iM (a M : ℕ) : Bool :=
  allBelow (fun k => decide (M ≤ (34 * (a + 1)) ^ (k + a / 2)) || notPow (k + a / 2) M) (16 - a / 2)

def ok16i (a : ℕ) : Bool :=
  allOdd (fun q => ok16iM a (B17 q / Nat.gcd (B17 q) (34 * (a + 1)))) 3 (17 * (a + 1) - 1)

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

theorem all34_spec {f : ℕ → Bool} : ∀ {x n : ℕ}, all34 f x n = true →
    ∀ y, x ≤ y → y < x + 34 * n → y % 34 = x % 34 → f y = true
  | x, 0, _, y, h1, h2, _ => by omega
  | x, n + 1, h, y, h1, h2, h3 => by
    simp only [all34, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact all34_spec h.2 y (by omega) (by omega) (by omega)

theorem allBelow_spec {f : ℕ → Bool} : ∀ {n : ℕ}, allBelow f n = true → ∀ i, i < n → f i = true
  | 0, _, i, hi => by omega
  | n + 1, h, i, hi => by
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
    · exact allBelow_spec h.1 i hlt
    · exact h.2

theorem okAr_spec {a x n : ℕ} (h : okAr a x n = true) :
    ∀ y, x ≤ y → y < x + 2 * n → y % 2 = x % 2 → okAPb y a = true := by
  induction n generalizing x with
  | zero => intro y h1 h2 _; omega
  | succ n ih =>
    intro y h1 h2 h3
    rw [okAr.eq_2] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h, h'⟩
    · simp only [okAPb, Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inl (le_trans h (Nat.pow_le_pow_left h1 _))
    · rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · simp only [okAPb, Bool.or_eq_true]
        exact Or.inr h
      · exact ih h' y (by omega) (by omega) (by omega)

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

/-- `notPow k M` rules out `M = x^k`. -/
theorem notPow_spec {k M x : ℕ} (hk : k ≠ 0) (h : notPow k M = true) (hx : M = x ^ k) : False := by
  simp only [notPow, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  have hy : iroot k M = x := rootOK_eq hk h.1 hx.symm
  rw [hy] at h
  exact h.2 hx.symm

/-- `M = q^(k+1)` (`k < 16`) with `q < 3 p T` and `p^a < M T` is impossible. -/
theorem okRoots_k {p Pa T M q k : ℕ} (h : okRoots p Pa T M = true) (hk : k < 16)
    (hM : M = q ^ (k + 1)) (hq3 : q < 3 * p * T) (hPa : Pa < M * T) : False := by
  have h1 := allBelow_spec h k hk
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with h1 | h1
  · have hT : 0 < T := by
      rcases Nat.eq_zero_or_pos T with h0 | h0
      · rw [h0, mul_zero] at hPa; omega
      · exact h0
    have h2 : q ^ (k + 1) < (3 * p * T) ^ (k + 1) := Nat.pow_lt_pow_left hq3 (by omega)
    have h3 : M * T < (3 * p * T) ^ (k + 1) * T := by
      rw [hM]; exact Nat.mul_lt_mul_of_pos_right h2 hT
    omega
  · exact notPow_spec (by omega) h1 hM

/-- `M = y^j` with `a / 2 ≤ j ≤ 15` and `y > T` is impossible. -/
theorem ok16iM_spec {a M y j : ℕ} (h : ok16iM a M = true) (hj1 : a / 2 ≤ j) (hj2 : j ≤ 15)
    (hj0 : 1 ≤ j) (hM : M = y ^ j) (hy : 34 * (a + 1) < y) : False := by
  have h1 := allBelow_spec h (j - a / 2) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  rw [show j - a / 2 + a / 2 = j by omega] at h1
  rcases h1 with h1 | h1
  · have h2 : (34 * (a + 1)) ^ j < y ^ j := Nat.pow_lt_pow_left hy (by omega)
    omega
  · exact notPow_spec (by omega) h1 hM

theorem okAll_spec {a0 k : ℕ} (h : okAll a0 k = true) :
    ∀ a, a0 ≤ a → a < a0 + k → okA a = true := by
  induction k generalizing a0 with
  | zero => intro a h1 h2; omega
  | succ k ih =>
    intro a h1 h2
    rw [okAll.eq_2, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih h.2 a (by omega) (by omega)

/-! ### Bounds on the exponent -/

theorem pow_big0 : ∀ M, 15 ≤ M → (34 * (M + 2)) ^ 2 ≤ 3 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : (34 * (M + 1 + 2)) ^ 2 ≤ 3 * (34 * (M + 2)) ^ 2 := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 15 := ⟨M - 15, by omega⟩
      ring_nf
      omega
    have e : 3 ^ (M + 1) = 3 * 3 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

theorem pow_big17 : ∀ M, 13 ≤ M → (34 * (M + 4)) ^ 2 ≤ 17 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : (34 * (M + 1 + 4)) ^ 2 ≤ 17 * (34 * (M + 4)) ^ 2 := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 13 := ⟨M - 13, by omega⟩
      ring_nf
      omega
    have e : 17 ^ (M + 1) = 17 * 17 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

theorem pow_big3 : ∀ M, 150 ≤ M → 43046721 * (34 * (M + 17)) ^ 17 ≤ 3 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : 43046721 * (34 * (M + 1 + 17)) ^ 17 ≤ 3 * (43046721 * (34 * (M + 17)) ^ 17) := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 150 := ⟨M - 150, by omega⟩
      ring_nf
      omega
    have e : 3 ^ (M + 1) = 3 * 3 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

/-- `p^a < 3¹⁶ p¹⁶ T¹⁷` gives `a ≤ 165`. -/
theorem a_le3 {p a : ℕ} (hp3 : 3 ≤ p) (h : p ^ a < 43046721 * p ^ 16 * (34 * (a + 1)) ^ 17) :
    a ≤ 165 := by
  by_contra hc
  obtain ⟨M, rfl⟩ : ∃ M, a = M + 16 := ⟨a - 16, by omega⟩
  rw [pow_add, show M + 16 + 1 = M + 17 by ring,
    show 43046721 * p ^ 16 * (34 * (M + 17)) ^ 17 = p ^ 16 * (43046721 * (34 * (M + 17)) ^ 17) by ring,
    mul_comm] at h
  have h1 : p ^ M < 43046721 * (34 * (M + 17)) ^ 17 := Nat.lt_of_mul_lt_mul_left h
  have h2 : 3 ^ M ≤ p ^ M := Nat.pow_le_pow_left hp3 M
  have h3 := pow_big3 M (by omega)
  omega

theorem pow_big4 : ∀ M, 68 ≤ M → 1853020188851841 * (34 * (M + 34)) ^ 34 ≤ 103 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : 1853020188851841 * (34 * (M + 1 + 34)) ^ 34 ≤
        103 * (1853020188851841 * (34 * (M + 34)) ^ 34) := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 68 := ⟨M - 68, by omega⟩
      ring_nf
      omega
    have e : 103 ^ (M + 1) = 103 * 103 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

/-- `p ≥ 103` and `p^a < 3³² p³³ T³⁴` give `a ≤ 100`. -/
theorem a_le4 {p a : ℕ} (hp : 103 ≤ p)
    (h : p ^ a < 1853020188851841 * p ^ 33 * (34 * (a + 1)) ^ 34) : a ≤ 100 := by
  by_contra hc
  obtain ⟨M, rfl⟩ : ∃ M, a = M + 33 := ⟨a - 33, by omega⟩
  rw [pow_add, show M + 33 + 1 = M + 34 by ring,
    show 1853020188851841 * p ^ 33 * (34 * (M + 34)) ^ 34 =
      p ^ 33 * (1853020188851841 * (34 * (M + 34)) ^ 34) by ring] at h
  have h1 : p ^ M < 1853020188851841 * (34 * (M + 34)) ^ 34 :=
    Nat.lt_of_mul_lt_mul_left (by rw [mul_comm] at h; exact h)
  have h2 : 103 ^ M ≤ p ^ M := Nat.pow_le_pow_left hp M
  have h3 := pow_big4 M (by omega)
  omega

/-! ### The kernel searches -/

/-- `16 ≤ a ≤ 19`. -/
theorem srchA {a p : ℕ} (hlo : 16 ≤ a) (hhi : a ≤ 19) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 34 * (a + 1)) : okAPb p a = true := by
  have c1 : okAr 16 3 235 = true := by decide +kernel
  have c2 : okAr 16 473 53 = true := by decide +kernel
  have c3 : okAr 17 3 242 = true := by decide +kernel
  have c4 : okAr 17 487 63 = true := by decide +kernel
  have c5 : okAr 18 3 249 = true := by decide +kernel
  have c6 : okAr 18 501 73 = true := by decide +kernel
  have c7 : okAr 19 3 255 = true := by decide +kernel
  have c8 : okAr 19 513 84 = true := by decide +kernel
  rcases Nat.lt_or_ge a 17 with h1 | h1
  · obtain rfl : a = 16 := by omega
    rcases Nat.lt_or_ge p 473 with g1 | g1
    · exact okAr_spec c1 p hp3 (by omega) (by omega)
    exact okAr_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge a 18 with h3 | h3
  · obtain rfl : a = 17 := by omega
    rcases Nat.lt_or_ge p 487 with g3 | g3
    · exact okAr_spec c3 p hp3 (by omega) (by omega)
    exact okAr_spec c4 p g3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 19 with h5 | h5
  · obtain rfl : a = 18 := by omega
    rcases Nat.lt_or_ge p 501 with g5 | g5
    · exact okAr_spec c5 p hp3 (by omega) (by omega)
    exact okAr_spec c6 p g5 (by omega) (by omega)
  obtain rfl : a = 19 := by omega
  rcases Nat.lt_or_ge p 513 with g7 | g7
  · exact okAr_spec c7 p hp3 (by omega) (by omega)
  exact okAr_spec c8 p g7 (by omega) (by omega)

/-- `20 ≤ a ≤ 22`. -/
theorem srchB {a p : ℕ} (hlo : 20 ≤ a) (hhi : a ≤ 22) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 34 * (a + 1)) : okAPb p a = true := by
  have c1 : okAr 20 3 264 = true := by decide +kernel
  have c2 : okAr 20 531 92 = true := by decide +kernel
  have c3 : okAr 21 3 270 = true := by decide +kernel
  have c4 : okAr 21 543 103 = true := by decide +kernel
  have c5 : okAr 22 3 281 = true := by decide +kernel
  have c6 : okAr 22 565 109 = true := by decide +kernel
  rcases Nat.lt_or_ge a 21 with h1 | h1
  · obtain rfl : a = 20 := by omega
    rcases Nat.lt_or_ge p 531 with g1 | g1
    · exact okAr_spec c1 p hp3 (by omega) (by omega)
    exact okAr_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge a 22 with h3 | h3
  · obtain rfl : a = 21 := by omega
    rcases Nat.lt_or_ge p 543 with g3 | g3
    · exact okAr_spec c3 p hp3 (by omega) (by omega)
    exact okAr_spec c4 p g3 (by omega) (by omega)
  obtain rfl : a = 22 := by omega
  rcases Nat.lt_or_ge p 565 with g5 | g5
  · exact okAr_spec c5 p hp3 (by omega) (by omega)
  exact okAr_spec c6 p g5 (by omega) (by omega)

/-- `23 ≤ a ≤ 25`. -/
theorem srchC {a p : ℕ} (hlo : 23 ≤ a) (hhi : a ≤ 25) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 34 * (a + 1)) : okAPb p a = true := by
  have c1 : okAr 23 3 289 = true := by decide +kernel
  have c2 : okAr 23 581 118 = true := by decide +kernel
  have c3 : okAr 24 3 301 = true := by decide +kernel
  have c4 : okAr 24 605 123 = true := by decide +kernel
  have c5 : okAr 25 3 311 = true := by decide +kernel
  have c6 : okAr 25 625 130 = true := by decide +kernel
  rcases Nat.lt_or_ge a 24 with h1 | h1
  · obtain rfl : a = 23 := by omega
    rcases Nat.lt_or_ge p 581 with g1 | g1
    · exact okAr_spec c1 p hp3 (by omega) (by omega)
    exact okAr_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge a 25 with h3 | h3
  · obtain rfl : a = 24 := by omega
    rcases Nat.lt_or_ge p 605 with g3 | g3
    · exact okAr_spec c3 p hp3 (by omega) (by omega)
    exact okAr_spec c4 p g3 (by omega) (by omega)
  obtain rfl : a = 25 := by omega
  rcases Nat.lt_or_ge p 625 with g5 | g5
  · exact okAr_spec c5 p hp3 (by omega) (by omega)
  exact okAr_spec c6 p g5 (by omega) (by omega)

/-- `26 ≤ a ≤ 28`. -/
theorem srchD {a p : ℕ} (hlo : 26 ≤ a) (hhi : a ≤ 28) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 34 * (a + 1)) : okAPb p a = true := by
  have c1 : okAr 26 3 323 = true := by decide +kernel
  have c2 : okAr 26 649 135 = true := by decide +kernel
  have c3 : okAr 27 3 336 = true := by decide +kernel
  have c4 : okAr 27 675 139 = true := by decide +kernel
  have c5 : okAr 28 3 349 = true := by decide +kernel
  have c6 : okAr 28 701 143 = true := by decide +kernel
  rcases Nat.lt_or_ge a 27 with h1 | h1
  · obtain rfl : a = 26 := by omega
    rcases Nat.lt_or_ge p 649 with g1 | g1
    · exact okAr_spec c1 p hp3 (by omega) (by omega)
    exact okAr_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge a 28 with h3 | h3
  · obtain rfl : a = 27 := by omega
    rcases Nat.lt_or_ge p 675 with g3 | g3
    · exact okAr_spec c3 p hp3 (by omega) (by omega)
    exact okAr_spec c4 p g3 (by omega) (by omega)
  obtain rfl : a = 28 := by omega
  rcases Nat.lt_or_ge p 701 with g5 | g5
  · exact okAr_spec c5 p hp3 (by omega) (by omega)
  exact okAr_spec c6 p g5 (by omega) (by omega)

/-- `29 ≤ a ≤ 32`. -/
theorem srchE {a p : ℕ} (hlo : 29 ≤ a) (hhi : a ≤ 32) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 34 * (a + 1)) : okAPb p a = true := by
  have c1 : okAr 29 3 367 = true := by decide +kernel
  have c2 : okAr 29 737 142 = true := by decide +kernel
  have c3 : okAr 30 3 381 = true := by decide +kernel
  have c4 : okAr 30 765 145 = true := by decide +kernel
  have c5 : okAr 31 3 404 = true := by decide +kernel
  have c6 : okAr 31 811 139 = true := by decide +kernel
  have c7 : okAr 32 3 422 = true := by decide +kernel
  have c8 : okAr 32 847 138 = true := by decide +kernel
  rcases Nat.lt_or_ge a 30 with h1 | h1
  · obtain rfl : a = 29 := by omega
    rcases Nat.lt_or_ge p 737 with g1 | g1
    · exact okAr_spec c1 p hp3 (by omega) (by omega)
    exact okAr_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge a 31 with h3 | h3
  · obtain rfl : a = 30 := by omega
    rcases Nat.lt_or_ge p 765 with g3 | g3
    · exact okAr_spec c3 p hp3 (by omega) (by omega)
    exact okAr_spec c4 p g3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 32 with h5 | h5
  · obtain rfl : a = 31 := by omega
    rcases Nat.lt_or_ge p 811 with g5 | g5
    · exact okAr_spec c5 p hp3 (by omega) (by omega)
    exact okAr_spec c6 p g5 (by omega) (by omega)
  obtain rfl : a = 32 := by omega
  rcases Nat.lt_or_ge p 847 with g7 | g7
  · exact okAr_spec c7 p hp3 (by omega) (by omega)
  exact okAr_spec c8 p g7 (by omega) (by omega)

/-- `33 ≤ a ≤ 37`. -/
theorem srchF {a p : ℕ} (hlo : 33 ≤ a) (hhi : a ≤ 37) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 34 * (a + 1)) : okAPb p a = true := by
  have c1 : okAr 33 3 452 = true := by decide +kernel
  have c2 : okAr 33 907 125 = true := by decide +kernel
  have c3 : okAr 34 3 475 = true := by decide +kernel
  have c4 : okAr 34 953 119 = true := by decide +kernel
  have c5 : okAr 35 3 516 = true := by decide +kernel
  have c6 : okAr 35 1035 95 = true := by decide +kernel
  have c7 : okAll 36 1 = true := by decide +kernel
  have c8 : okAll 37 1 = true := by decide +kernel
  rcases Nat.lt_or_ge a 34 with h1 | h1
  · obtain rfl : a = 33 := by omega
    rcases Nat.lt_or_ge p 907 with g1 | g1
    · exact okAr_spec c1 p hp3 (by omega) (by omega)
    exact okAr_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge a 35 with h3 | h3
  · obtain rfl : a = 34 := by omega
    rcases Nat.lt_or_ge p 953 with g3 | g3
    · exact okAr_spec c3 p hp3 (by omega) (by omega)
    exact okAr_spec c4 p g3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 36 with h5 | h5
  · obtain rfl : a = 35 := by omega
    rcases Nat.lt_or_ge p 1035 with g5 | g5
    · exact okAr_spec c5 p hp3 (by omega) (by omega)
    exact okAr_spec c6 p g5 (by omega) (by omega)
  rcases Nat.lt_or_ge a 37 with h7 | h7
  · exact okAr_spec (okAll_spec c7 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact okAr_spec (okAll_spec c8 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- `38 ≤ a ≤ 165`. -/
theorem srchG {a p : ℕ} (hlo : 38 ≤ a) (hhi : a ≤ 165) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 34 * (a + 1)) : okAPb p a = true := by
  have c1 : okAll 38 2 = true := by decide +kernel
  have c2 : okAll 40 3 = true := by decide +kernel
  have c3 : okAll 43 8 = true := by decide +kernel
  have c4 : okAll 51 57 = true := by decide +kernel
  have c5 : okAll 108 58 = true := by decide +kernel
  rcases Nat.lt_or_ge a 40 with h1 | h1
  · exact okAr_spec (okAll_spec c1 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 43 with h2 | h2
  · exact okAr_spec (okAll_spec c2 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 51 with h3 | h3
  · exact okAr_spec (okAll_spec c3 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  rcases Nat.lt_or_ge a 108 with h4 | h4
  · exact okAr_spec (okAll_spec c4 a (by omega) (by omega)) p hp3 (by omega) (by omega)
  exact okAr_spec (okAll_spec c5 a (by omega) (by omega)) p hp3 (by omega) (by omega)

/-- Every pair `(p, a)` with odd `p < T` and `16 ≤ a ≤ 165`. -/
theorem srch {a p : ℕ} (hlo : 16 ≤ a) (hhi : a ≤ 165) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 34 * (a + 1)) : okAPb p a = true := by
  rcases Nat.lt_or_ge a 20 with h | h
  · exact srchA (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 23 with h | h
  · exact srchB (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 26 with h | h
  · exact srchC (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 29 with h | h
  · exact srchD (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 33 with h | h
  · exact srchE (by omega) (by omega) hp3 hpo hpT
  rcases Nat.lt_or_ge a 38 with h | h
  · exact srchF (by omega) (by omega) hp3 hpo hpT
  exact srchG (by omega) (by omega) hp3 hpo hpT

/-- The lift table for `103 ≤ p < 3435`. -/
theorem liftTA {p : ℕ} (hlo : 103 ≤ p) (hhi : p < 3435) (h34 : p % 34 = 1) :
    okLiftT p = true := by
  have c1 : all34 okLiftT 103 34 = true := by decide +kernel
  have c2 : all34 okLiftT 1259 18 = true := by decide +kernel
  have c3 : all34 okLiftT 1871 15 = true := by decide +kernel
  have c4 : all34 okLiftT 2381 14 = true := by decide +kernel
  have c5 : all34 okLiftT 2857 13 = true := by decide +kernel
  have c6 : all34 okLiftT 3299 4 = true := by decide +kernel
  rcases Nat.lt_or_ge p 1259 with g1 | g1
  · exact all34_spec c1 p hlo (by omega) (by omega)
  rcases Nat.lt_or_ge p 1871 with g2 | g2
  · exact all34_spec c2 p g1 (by omega) (by omega)
  rcases Nat.lt_or_ge p 2381 with g3 | g3
  · exact all34_spec c3 p g2 (by omega) (by omega)
  rcases Nat.lt_or_ge p 2857 with g4 | g4
  · exact all34_spec c4 p g3 (by omega) (by omega)
  rcases Nat.lt_or_ge p 3299 with g5 | g5
  · exact all34_spec c5 p g4 (by omega) (by omega)
  exact all34_spec c6 p g5 (by omega) (by omega)

/-- The lift table: every `p ≡ 1 (mod 34)` with `103 ≤ p < 3434`. -/
theorem lift_all {p : ℕ} (hlo : 103 ≤ p) (hhi : p < 3434) (h34 : p % 34 = 1) :
    okLiftT p = true := by
  exact liftTA hlo (by omega) h34

/-- `ok16i a` for `16 ≤ a ≤ 22`. -/
theorem ok16iA {a : ℕ} (hlo : 16 ≤ a) (hhi : a ≤ 22) : ok16i a = true := by
  have c1 : ok16i 16 = true := by decide +kernel
  have c2 : ok16i 17 = true := by decide +kernel
  have c3 : ok16i 18 = true := by decide +kernel
  have c4 : ok16i 19 = true := by decide +kernel
  have c5 : ok16i 20 = true := by decide +kernel
  have c6 : ok16i 21 = true := by decide +kernel
  have c7 : ok16i 22 = true := by decide +kernel
  interval_cases a
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7

/-- `ok16i a` for `23 ≤ a ≤ 31`. -/
theorem ok16iB {a : ℕ} (hlo : 23 ≤ a) (hhi : a ≤ 31) : ok16i a = true := by
  have c1 : ok16i 23 = true := by decide +kernel
  have c2 : ok16i 24 = true := by decide +kernel
  have c3 : ok16i 25 = true := by decide +kernel
  have c4 : ok16i 26 = true := by decide +kernel
  have c5 : ok16i 27 = true := by decide +kernel
  have c6 : ok16i 28 = true := by decide +kernel
  have c7 : ok16i 29 = true := by decide +kernel
  have c8 : ok16i 30 = true := by decide +kernel
  have c9 : ok16i 31 = true := by decide +kernel
  interval_cases a
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9

theorem ok16i_true {a : ℕ} (h16 : 16 ≤ a) (h31 : a ≤ 31) : ok16i a = true := by
  rcases Nat.lt_or_ge a 23 with h1 | h1
  · exact ok16iA (by omega) (by omega)
  exact ok16iB (by omega) h31

/-- The roots search at `(p, a)`, for odd `p < T` with `p^a < 3¹⁶ p¹⁶ T¹⁷`. -/
theorem okRoots_of {p a : ℕ} (ha : 16 ≤ a) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 34 * (a + 1)) (hb : p ^ a < 43046721 * p ^ 16 * (34 * (a + 1)) ^ 17) :
    okRoots p (p ^ a) (34 * (a + 1)) (gs p a / Nat.gcd (gs p a) (34 * (a + 1))) = true := by
  have h := srch ha (a_le3 hp3 hb) hp3 hpo hpT
  simp only [okAPb, okAP, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h1 | h1
  · exfalso
    have e : p ^ a = p ^ 16 * p ^ (a - 16) := by rw [← pow_add]; congr 1; omega
    have h2 : 43046721 * p ^ 16 * (34 * (a + 1)) ^ 17 ≤ p ^ a := by
      rw [e, show 43046721 * p ^ 16 * (34 * (a + 1)) ^ 17 = p ^ 16 * (43046721 * (34 * (a + 1)) ^ 17) by
        ring]
      exact Nat.mul_le_mul_left _ h1
    exact absurd hb (not_lt.2 h2)
  · exact h1

/-- The lift table at a prime `p ≡ 1 (mod 34)` with `103 ≤ p < 3434`: every seventeenth root
`z₀ ≠ 1` of `1` modulo `p` lifts to a seventeenth root `w` of `1` modulo `p⁶` with
`10302 p ≤ w < p⁶`. -/
theorem okLift_of {p : ℕ} (hp : p.Prime) (h103 : 103 ≤ p) (h34 : p % 34 = 1) (hpT : p < 3434) :
    ∀ z0, z0 < p → z0 ^ 17 % p = 1 → z0 ≠ 1 → ∃ w, w ^ 17 % p ^ 6 = 1 ∧ w % p = z0 ∧
      w < p ^ 6 ∧ 10302 * p ≤ w := by
  have hL : okLiftP p = true := by
    have h := lift_all h103 hpT h34
    rw [okLiftT, anyDiv_prime hp le_rfl, Bool.false_or] at h
    exact h
  intro z0 hz0 hz1 hz2
  have h1 := allFrom_spec hL z0 (Nat.zero_le _) (by omega)
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h1
  rcases h1 with (h1 | h1) | h1
  · exact absurd hz1 h1
  · exact absurd h1 hz2
  · simp only [okW6, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    exact ⟨_, h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

/-- `a = 16`, `p > T = 578 > q`, `r ∤ A`: `σ(p¹⁶) / gcd(σ(p¹⁶), 578)` is not a sixteenth power for
odd `p ∈ [579, 857]`. -/
theorem ok16ii_true : allOdd (fun p => notPow 16 (gs p 16 / Nat.gcd (gs p 16) 578)) 579 140 = true := by
  decide +kernel

/-! ## The setting: `A B C H = p^a q¹⁶ r T` -/

/-- `x ⊥ n` gives `x¹⁶ ⊥ n`. -/
theorem cop16 {x n : ℕ} (h : Nat.Coprime x n) :
    Nat.Coprime (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x) n := by
  rw [show x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x = x ^ 16 by ring]
  exact Nat.Coprime.pow_left 16 h

/-- `n ⊥ x` gives `n ⊥ x¹⁶`. -/
theorem cop16r {x n : ℕ} (h : Nat.Coprime n x) :
    Nat.Coprime n (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x) := by
  rw [show x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x = x ^ 16 by ring]
  exact Nat.Coprime.pow_right 16 h

/-- `50 A < 51 P` when `(x - 1) A + 1 = x P` and `x ≥ 51`. -/
theorem abund_le {x A P : ℕ} (hx : 51 ≤ x) (g : (x - 1) * A + 1 = x * P) : 50 * A < 51 * P := by
  obtain ⟨s, rfl⟩ : ∃ s, x = s + 1 := ⟨x - 1, by omega⟩
  rw [Nat.add_sub_cancel] at g
  by_contra hc
  have hc := not_lt.1 hc
  have h1 := Nat.mul_le_mul_left s hc
  have h2 : 50 * P ≤ s * P := Nat.mul_le_mul_right P (by omega)
  nlinarith

/-- `q < 3 p T` and `P < B q¹⁶ p T²`: `P < 3³² p³³ T³⁴`, as `B < (q + 1)¹⁶`. -/
theorem lift_bound {p q T P : ℕ} (hq : 1 ≤ q) (h3 : q < 3 * p * T)
    (h : P < B17 q * (p * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T)) * T) : P < 1853020188851841 * p ^ 33 * T ^ 34 := by
  have e1 : B17 q ≤ (3 * p * T) ^ 16 := by
    have h1 := B17_lt hq
    have h2 : (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) = (q + 1) ^ 16 := by ring
    have h4 : (q + 1) ^ 16 ≤ (3 * p * T) ^ 16 := Nat.pow_le_pow_left (Nat.succ_le_of_lt h3) 16
    omega
  have e2 : q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q ≤ (3 * p * T) ^ 16 := by
    have h1 : q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q = q ^ 16 := by ring
    rw [h1]
    exact Nat.pow_le_pow_left h3.le 16
  calc P < B17 q * (p * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T)) * T := h
    _ = p * T * T * (B17 q * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q)) := by ring
    _ ≤ p * T * T * ((3 * p * T) ^ 16 * (3 * p * T) ^ 16) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul e1 e2)
    _ = 1853020188851841 * p ^ 33 * T ^ 34 := by ring

/-- `p^a q¹⁶ r` (odd, distinct primes, `a ≥ 16`) with `A B (r + 1) H = p^a q¹⁶ r T`. -/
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
  ha : 16 ≤ a
  hT : T = 34 * (a + 1)
  hA : A = gs p a
  hN : p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T = A * B17 q * (r + 1) * H

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

theorem p3 : 3 ≤ p := by have := c.hp.two_le; have := c.hpo; omega
theorem q3 : 3 ≤ q := by have := c.hq.two_le; have := c.hqo; omega
theorem r3 : 3 ≤ r := by have := c.hr.two_le; have := c.hro; omega
theorem T578 : 578 ≤ T := by have := c.ha; rw [c.hT]; omega
theorem Tev : T % 2 = 0 := by rw [c.hT]; omega
theorem Tpos : 0 < T := by have := c.T578; omega

theorem geom : (p - 1) * A + 1 = p ^ (a + 1) := by
  rw [c.hA]; exact gs_geom p (by have := c.p3; omega) a
theorem geom' : (p - 1) * A + 1 = p * p ^ a := by rw [c.geom, pow_succ, mul_comm]
theorem Alt : p ^ a < A := by rw [c.hA]; exact pow_lt_gs p a (by have := c.ha; omega)
theorem Apos : 0 < A := lt_of_le_of_lt (Nat.zero_le _) c.Alt
theorem pA : Nat.Coprime p A := by rw [c.hA]; exact (gs_coprime p a).symm
theorem paA : Nat.Coprime (p ^ a) A := Nat.Coprime.pow_left a c.pA

omit c in
theorem q16B : Nat.Coprime (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) (B17 q) := cop16 (B17_cop q).symm
omit c in
theorem rC : Nat.Coprime r (r + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right r)

theorem E1 : p ^ a ∣ B17 q * (r + 1) * H := by
  refine c.paA.dvd_of_dvd_mul_left
    (⟨q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * r * T, ?_⟩ : p ^ a ∣ A * (B17 q * (r + 1) * H))
  rw [show A * (B17 q * (r + 1) * H) = A * B17 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem E2 : q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q ∣ A * (r + 1) * H := by
  refine q16B.dvd_of_dvd_mul_left
    (⟨p ^ a * r * T, ?_⟩ : q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q ∣ B17 q * (A * (r + 1) * H))
  rw [show B17 q * (A * (r + 1) * H) = A * B17 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem E3 : r ∣ A * B17 q * H := by
  refine rC.dvd_of_dvd_mul_left
    (⟨p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * T, ?_⟩ : r ∣ (r + 1) * (A * B17 q * H))
  rw [show (r + 1) * (A * B17 q * H) = A * B17 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem D1 : A ∣ r * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T) := by
  refine c.paA.symm.dvd_of_dvd_mul_left
    (⟨B17 q * (r + 1) * H, ?_⟩ : A ∣ p ^ a * (r * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T)))
  rw [show p ^ a * (r * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T)) = p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T by
    ring, c.hN]
  ring

theorem D2 : B17 q ∣ r * (p ^ a * T) := by
  refine q16B.symm.dvd_of_dvd_mul_left
    (⟨A * (r + 1) * H, ?_⟩ : B17 q ∣ q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * (r * (p ^ a * T)))
  rw [show q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * (r * (p ^ a * T)) = p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T by
    ring, c.hN]
  ring

theorem Hpos : 0 < H := by
  rcases Nat.eq_zero_or_pos H with h | h
  · exfalso
    have e := c.hN
    rw [h, mul_zero] at e
    have : 0 < p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T := by
      have := c.hp.pos; have := c.hq.pos; have := c.hr.pos; have := c.Tpos; positivity
    omega
  · exact h

theorem HT : H < T := by
  by_contra hc
  have hc := not_lt.1 hc
  have h1 : p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r < A * B17 q * (r + 1) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' c.Alt (B17_gt q)) (by omega)
  have h2 := Nat.mul_lt_mul_of_pos_right h1 c.Tpos
  have h3 : A * B17 q * (r + 1) * T ≤ A * B17 q * (r + 1) * H := Nat.mul_le_mul_left _ hc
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

/-- A prime `t > T`, `t ≠ q`, is prime to `q¹⁶ T`. -/
theorem cop_qT {t : ℕ} (ht : t.Prime) (htq : t ≠ q) (htT : T < t) :
    Nat.Coprime t (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T) :=
  Nat.Coprime.mul_right (cop16r ((Nat.coprime_primes ht c.hq).2 htq)) (c.bigT ht htT)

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
theorem rAB (hrT : T < r) : r ∣ A ∨ r ∣ B17 q :=
  (Nat.Prime.dvd_mul c.hr).1 ((c.bigH c.hr hrT).dvd_of_dvd_mul_right c.E3)

/-- A prime `r > T` does not divide both `A` and `B`. -/
theorem not_both (hrT : T < r) (h1 : r ∣ A) (h2 : r ∣ B17 q) : False := by
  have h3 : r * r ∣ A * B17 q * (r + 1) * H :=
    Dvd.dvd.mul_right (Dvd.dvd.mul_right (Nat.mul_dvd_mul h1 h2) _) _
  rw [← c.hN, show p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T =
    r * (p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * T) by ring] at h3
  have h5 : r ∣ p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * T := Nat.dvd_of_mul_dvd_mul_left c.hr.pos h3
  have hc : Nat.Coprime r (p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * T) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right a ((Nat.coprime_primes c.hr c.hp).2 c.hpr.symm))
      (cop16r ((Nat.coprime_primes c.hr c.hq).2 c.hqr.symm))) (c.bigT c.hr hrT)
  exact c.hr.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc h5)

/-- `r ∣ A`: `A = r A₁` with `A₁ ∣ q¹⁶ T`. -/
theorem rA_split (hrA : r ∣ A) :
    ∃ A1, A = r * A1 ∧ A1 ∣ q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T ∧ 1 ≤ A1 := by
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
theorem E1g : p ^ a ∣ Nat.gcd (p ^ a) (B17 q) * Nat.gcd (p ^ a) (r + 1) * H := dvd_gcd_gcd c.E1

/-- `r ∣ A`: `p^a ≤ p G² H²` with `G = gcd(p^a, B)`, from `p^a ∣ G D H` and `D² ≤ p^(a+1)`. -/
theorem pa_le_G (hrA : r ∣ A) :
    p ^ a ≤ p * (Nat.gcd (p ^ a) (B17 q) * Nat.gcd (p ^ a) (B17 q)) * (H * H) := by
  obtain ⟨A1, hA1, -, h1⟩ := c.rA_split hrA
  obtain ⟨-, hD2⟩ := c.rA_D hA1 h1
  obtain ⟨G, hG⟩ : ∃ G, G = Nat.gcd (p ^ a) (B17 q) := ⟨_, rfl⟩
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

/-- `q > T` and `q ∤ r + 1`: `A = q¹⁶ u` with `u ∣ r T`. -/
theorem qA_split (hqT : T < q) (hqC : ¬ q ∣ r + 1) :
    ∃ u, A = q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * u ∧ u ∣ r * T ∧ 1 ≤ u := by
  have hc : Nat.Coprime (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) ((r + 1) * H) :=
    cop16 (Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd c.hq).2 hqC) (c.bigH c.hq hqT))
  have h := c.E2
  rw [show A * (r + 1) * H = A * ((r + 1) * H) by ring] at h
  obtain ⟨u, hu⟩ := hc.dvd_of_dvd_mul_right h
  refine ⟨u, hu, ?_, ?_⟩
  · have h2 := c.D1
    rw [hu, show r * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T) = q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * (r * T) by ring] at h2
    exact Nat.dvd_of_mul_dvd_mul_left (by have := c.hq.pos; positivity) h2
  · rcases Nat.eq_zero_or_pos u with h0 | h0
    · have := c.Apos; rw [hu, h0, mul_zero] at this; omega
    · exact h0

/-- `A = q¹⁶ u`: `gcd(B, p^a) ∣ q + (p - 1) u`. -/
theorem qA_G {u : ℕ} (hu : A = q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * u) :
    Nat.gcd (B17 q) (p ^ a) ∣ q + (p - 1) * u := by
  apply undec_cong (Nat.gcd_dvd_left _ _)
  have h1 : Nat.gcd (B17 q) (p ^ a) ∣ p ^ (a + 1) :=
    (Nat.gcd_dvd_right _ _).trans (pow_dvd_pow p (Nat.le_succ a))
  rw [← c.geom, hu] at h1
  rw [show (p - 1) * u * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) + 1 =
    (p - 1) * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * u) + 1 by ring]
  exact h1

/-- `r ∤ A`: `A ∣ q¹⁶ T`. -/
theorem A_dvd (hrA : ¬ r ∣ A) : A ∣ q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T :=
  ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrA).symm.dvd_of_dvd_mul_left c.D1

/-- `r ∤ B`: `B ∣ p^a T`. -/
theorem B_dvd (hrB : ¬ r ∣ B17 q) : B17 q ∣ p ^ a * T :=
  ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrB).symm.dvd_of_dvd_mul_left c.D2

/-- `A ∣ q¹⁶ T`: `A / gcd(A, T) = q^(k+1)` with `k < 16`. -/
theorem M_pow (hAd : A ∣ q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T) : ∃ k, k < 16 ∧ A / Nat.gcd A T = q ^ (k + 1) := by
  have hg0 : 0 < Nat.gcd A T := Nat.gcd_pos_of_pos_left _ c.Apos
  have hcop : Nat.Coprime (A / Nat.gcd A T) (T / Nat.gcd A T) := Nat.coprime_div_gcd_div_gcd hg0
  have hMd : A / Nat.gcd A T ∣ q ^ 16 * (T / Nat.gcd A T) := by
    have h1 : A / Nat.gcd A T * Nat.gcd A T ∣ q ^ 16 * (T / Nat.gcd A T) * Nat.gcd A T := by
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left A T), mul_assoc,
        Nat.div_mul_cancel (Nat.gcd_dvd_right A T), show q ^ 16 = q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q by ring]
      exact hAd
    exact Nat.dvd_of_mul_dvd_mul_right hg0 h1
  have hM12 : A / Nat.gcd A T ∣ q ^ 16 := hcop.dvd_of_dvd_mul_right hMd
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

/-- `A ≤ (A / gcd(A, T)) T`. -/
theorem A_le_MT : A ≤ A / Nat.gcd A T * T := by
  have e := Nat.div_mul_cancel (Nat.gcd_dvd_left A T)
  have h : Nat.gcd A T ≤ T := Nat.le_of_dvd c.Tpos (Nat.gcd_dvd_right A T)
  calc A = A / Nat.gcd A T * Nat.gcd A T := e.symm
    _ ≤ A / Nat.gcd A T * T := Nat.mul_le_mul_left _ h

theorem okRoots' (hpT : p < T) (hb : p ^ a < 43046721 * p ^ 16 * T ^ 17) :
    okRoots p (p ^ a) T (A / Nat.gcd A T) = true := by
  have h := okRoots_of c.ha c.p3 c.hpo (by rw [← c.hT]; exact hpT) (by rw [← c.hT]; exact hb)
  rw [← c.hT, ← c.hA] at h
  exact h

/-- `p < T`, `r ∤ A`, `q < 3 p T` and `p^a < 3¹⁶ p¹⁶ T¹⁷` are impossible: `A ∣ q¹⁶ T`, so
`A / gcd(A, T) = q^α` with `1 ≤ α ≤ 16` (`M_pow`), and the roots search rules this out. -/
theorem roots_case (hpT : p < T) (hrA : ¬ r ∣ A) (hq3 : q < 3 * p * T)
    (hb : p ^ a < 43046721 * p ^ 16 * T ^ 17) : False := by
  have hR := c.okRoots' hpT hb
  obtain ⟨k, hk, hM⟩ := c.M_pow (c.A_dvd hrA)
  exact okRoots_k hR hk hM hq3 (lt_of_lt_of_le c.Alt c.A_le_MT)

theorem okLift' (h103 : 103 ≤ p) (hp34 : p % 34 = 1) (hp3434 : p < 3434) :
    ∀ z0, z0 < p → z0 ^ 17 % p = 1 → z0 ≠ 1 → ∃ w, w ^ 17 % p ^ 6 = 1 ∧ w % p = z0 ∧
      w < p ^ 6 ∧ 10302 * p ≤ w :=
  okLift_of c.hp h103 hp34 hp3434

/-- `r ∣ A`, `q < 3 p T`: `p^a < 3³² p³³ T³⁴`, from `p^a ∣ gcd(p^a, B) gcd(p^a, r + 1) H` with
`gcd(p^a, r + 1) ≤ p A₁ ≤ p q¹⁶ T`. -/
theorem rA_bound (hrA : r ∣ A) (h3 : q < 3 * p * T) : p ^ a < 1853020188851841 * p ^ 33 * T ^ 34 := by
  obtain ⟨A1, hA1, hA1d, hA11⟩ := c.rA_split hrA
  obtain ⟨hD1, -⟩ := c.rA_D hA1 hA11
  have hq16T0 : 0 < q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T := by have := c.q3; have := c.Tpos; positivity
  have hA1le : A1 ≤ q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T := Nat.le_of_dvd hq16T0 hA1d
  have hpA1 : 2 ≤ (p - 1) * A1 :=
    le_trans (by have := c.p3; omega : 2 ≤ (p - 1) * 1) (Nat.mul_le_mul_left _ hA11)
  have hD : Nat.gcd (p ^ a) (r + 1) ≤ p * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T) := by
    have e1 := Nat.le_of_dvd (by omega) hD1
    have e2 : (p - 1) * A1 ≤ p * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T) := Nat.mul_le_mul (Nat.sub_le p 1) hA1le
    omega
  have hG : Nat.gcd (p ^ a) (B17 q) ≤ B17 q := Nat.le_of_dvd (B17_pos q) (Nat.gcd_dvd_right _ _)
  have hpa := c.pa_lt c.E1g hG hD (Nat.gcd_pos_of_pos_left _ (pow_pos c.hp.pos a))
    (Nat.gcd_pos_of_pos_left _ (pow_pos c.hp.pos a))
  exact lift_bound (by have := c.q3; omega) h3 hpa

/-- `r ∣ A`, `p ∤ B`: `G = gcd(p^a, B) = 1`, and `p^a ≤ p H² < p T²` is too small. -/
theorem rA_nB (hrA : r ∣ A) (hpB : ¬ p ∣ B17 q) : False := by
  have hP := c.pa_le_G hrA
  have hHH : H * H < T * T := Nat.mul_lt_mul'' c.HT c.HT
  obtain ⟨j, -, hGj⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_left (p ^ a) (B17 q))
  have hj0 : j = 0 := by
    by_contra hj
    apply hpB
    have h1 : p ∣ Nat.gcd (p ^ a) (B17 q) := by rw [hGj]; exact dvd_pow_self p hj
    exact h1.trans (Nat.gcd_dvd_right _ _)
  rw [hGj, hj0, pow_zero] at hP
  obtain ⟨M, hM⟩ : ∃ M, a = M + 1 := ⟨a - 1, by have := c.ha; omega⟩
  have h1 : p * p ^ M < p * (T * T) := by
    calc p * p ^ M = p ^ a := by rw [hM, pow_succ]; ring
      _ ≤ p * (1 * 1) * (H * H) := hP
      _ = p * (H * H) := by ring
      _ < p * (T * T) := Nat.mul_lt_mul_of_pos_left hHH c.hp.pos
  have h2 : p ^ M < T * T := Nat.lt_of_mul_lt_mul_left h1
  have h3 : 3 ^ M ≤ p ^ M := Nat.pow_le_pow_left c.p3 M
  have h4 := pow_big0 M (by have := c.ha; omega)
  have h5 : T * T = (34 * (M + 2)) ^ 2 := by rw [c.hT, hM]; ring
  omega

/-- `r ∣ A`, `p = 17`: `G = gcd(p^a, B) ≤ 17` (`289 ∤ B`), and `p^a ≤ 17³ H² < 17³ T²` is too
small. -/
theorem rA_17 (hrA : r ∣ A) (h17 : p = 17) : False := by
  have hP := c.pa_le_G hrA
  have hHH : H * H < T * T := Nat.mul_lt_mul'' c.HT c.HT
  obtain ⟨j, -, hGj⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_left (p ^ a) (B17 q))
  have hj1 : j ≤ 1 := by
    by_contra hj
    apply B17_not289 q
    have h289 : 289 ∣ Nat.gcd (p ^ a) (B17 q) := by
      rw [hGj, h17, show (289 : ℕ) = 17 ^ 2 by norm_num]
      exact pow_dvd_pow 17 (by omega)
    exact h289.trans (Nat.gcd_dvd_right _ _)
  have hG : Nat.gcd (p ^ a) (B17 q) ≤ 17 := by
    rw [hGj, h17]
    calc 17 ^ j ≤ 17 ^ 1 := Nat.pow_le_pow_right (by norm_num) hj1
      _ = 17 := by norm_num
  have hGG := Nat.mul_le_mul hG hG
  have h1 : p ^ a < p * (17 * 17) * (T * T) := by
    calc p ^ a ≤ p * (Nat.gcd (p ^ a) (B17 q) * Nat.gcd (p ^ a) (B17 q)) * (H * H) := hP
      _ ≤ p * (17 * 17) * (H * H) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hGG)
      _ < p * (17 * 17) * (T * T) :=
          Nat.mul_lt_mul_of_pos_left hHH (by have := c.hp.pos; positivity)
  obtain ⟨M, hM⟩ : ∃ M, a = M + 3 := ⟨a - 3, by have := c.ha; omega⟩
  rw [h17, hM, show 17 ^ (M + 3) = 17 * (17 * 17) * 17 ^ M by ring] at h1
  have h2 : 17 ^ M < T * T := Nat.lt_of_mul_lt_mul_left h1
  have h4 := pow_big17 M (by have := c.ha; omega)
  have h5 : T * T = (34 * (M + 4)) ^ 2 := by rw [c.hT, hM]; ring
  omega

/-- `r ∣ A`, `p < T`, `q < 3 p T`, `p ∣ B`, `p ≠ 17`: then `p ≡ 1 (mod 34)`, `p ≥ 103`, and
`p^a < 3³² p³³ T³⁴` (`rA_bound`) gives `a ≤ 100`, so `T ≤ 3434` and `q < 10302 p`; and `p⁶ ∤ B`.
Otherwise `q` is congruent modulo `p⁶` to the lift `w` of `q % p` from the table (`lift_unique`),
so `q = w ≥ 10302 p`, which is false. -/
theorem rA_p6 (hpT : p < T) (hrA : r ∣ A) (hq3 : q < 3 * p * T) (h17 : p ≠ 17) (hpB : p ∣ B17 q) :
    103 ≤ p ∧ T ≤ 3434 ∧ ¬ p ^ 6 ∣ B17 q := by
  have h17' := p_mod17 c.hp h17 hpB
  have h103 := p103 c.hp h17'
  have hp34 : p % 34 = 1 := by have := c.hpo; omega
  have hb := c.rA_bound hrA hq3
  rw [c.hT] at hb
  have ha100 := a_le4 h103 hb
  have hT3434 : T ≤ 3434 := by rw [c.hT]; omega
  refine ⟨h103, hT3434, fun hp6B => ?_⟩
  have hq10302 : q < 10302 * p := by
    calc q < 3 * p * T := hq3
      _ ≤ 3 * p * 3434 := Nat.mul_le_mul_left _ hT3434
      _ = 10302 * p := by ring
  have hq17 : q ^ 17 % p = 1 := by
    obtain ⟨m, hm⟩ := id hpB
    have e := B17_geom (q := q) (by have := c.q3; omega)
    have e2 : q ^ 17 = 1 + p * ((q - 1) * m) := by
      calc q ^ 17 = q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q := by ring
        _ = (q - 1) * B17 q + 1 := e.symm
        _ = 1 + p * ((q - 1) * m) := by rw [hm]; ring
    rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.hp.one_lt]
  have hz : (q % p) ^ 17 % p = 1 := by rw [← Nat.pow_mod]; exact hq17
  obtain ⟨w, hw1, hw2, hw3, hw4⟩ := c.okLift' h103 hp34 (lt_of_lt_of_le hpT hT3434)
    (q % p) (Nat.mod_lt q c.hp.pos) hz (q_mod_ne_one c.hp h17 hpB)
  have hqB : (q : ℤ) ^ 17 - 1 = ((q : ℤ) - 1) * (B17 q : ℤ) := by
    have e := B17_geom (q := q) (by have := c.q3; omega)
    zify [show 1 ≤ q by have := c.q3; omega] at e
    linear_combination -e
  have hx : (p : ℤ) ^ 6 ∣ (q : ℤ) ^ 17 - 1 := by
    rw [hqB]
    exact Dvd.dvd.mul_left (by exact_mod_cast hp6B) _
  have hw : (p : ℤ) ^ 6 ∣ (w : ℤ) ^ 17 - 1 := by
    obtain ⟨m, hm⟩ : ∃ m, m = w ^ 17 / p ^ 6 := ⟨_, rfl⟩
    have e := Nat.div_add_mod (w ^ 17) (p ^ 6)
    rw [hw1, ← hm] at e
    refine ⟨(m : ℤ), ?_⟩
    have e2 : ((p ^ 6 * m + 1 : ℕ) : ℤ) = ((w ^ 17 : ℕ) : ℤ) := by rw [e]
    push_cast at e2
    linarith
  have hxw : (p : ℤ) ∣ (q : ℤ) - (w : ℤ) := Nat.modEq_iff_dvd.1 hw2
  have hpx : ¬ (p : ℤ) ∣ (q : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    exact fun h => c.hpq ((Nat.prime_dvd_prime_iff_eq c.hp c.hq).1 h)
  have hl := lift_unique c.hp h17 hx hw hxw hpx
  have hq6 : q < p ^ 6 := by
    have h5 : 10302 ≤ p ^ 5 := le_trans (by norm_num) (Nat.pow_le_pow_left h103 5)
    calc q < 10302 * p := hq10302
      _ ≤ p ^ 5 * p := Nat.mul_le_mul_right p h5
      _ = p ^ 6 := by ring
  have hm : Nat.ModEq (p ^ 6) w q := by
    apply Nat.modEq_iff_dvd.2
    rw [Nat.cast_pow]
    exact hl
  unfold Nat.ModEq at hm
  rw [Nat.mod_eq_of_lt hw3, Nat.mod_eq_of_lt hq6] at hm
  omega

/-- `p < T`, `r ∣ A` and `q < 3 p T` are impossible. With `G = gcd(p^a, B) = p^j`,
`p^a ≤ p G² H²` (`pa_le_G`). If `p ∤ B` or `p = 17`, this is too small (`rA_nB`, `rA_17`).
Otherwise `p ≥ 103`, `T ≤ 3434 < p²` and `p⁶ ∤ B` (`rA_p6`), so `j ≤ 5` and
`p^a ≤ p¹¹ H² < p¹¹ T² < p¹⁵`. -/
theorem rA_lift (hpT : p < T) (hrA : r ∣ A) (hq3 : q < 3 * p * T) : False := by
  by_cases hpB : p ∣ B17 q
  swap
  · exact c.rA_nB hrA hpB
  by_cases h17 : p = 17
  · exact c.rA_17 hrA h17
  obtain ⟨h103, hT3434, hp6⟩ := c.rA_p6 hpT hrA hq3 h17 hpB
  have hP := c.pa_le_G hrA
  have hHH : H * H < T * T := Nat.mul_lt_mul'' c.HT c.HT
  obtain ⟨j, -, hGj⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_left (p ^ a) (B17 q))
  have hj5 : j ≤ 5 := by
    by_contra hj
    apply hp6
    have h1 : p ^ 6 ∣ Nat.gcd (p ^ a) (B17 q) := by rw [hGj]; exact pow_dvd_pow p (by omega)
    exact h1.trans (Nat.gcd_dvd_right _ _)
  have hG5 : Nat.gcd (p ^ a) (B17 q) ≤ p ^ 5 := by
    rw [hGj]; exact Nat.pow_le_pow_right c.hp.pos hj5
  have hGG := Nat.mul_le_mul hG5 hG5
  have hTp : T * T < p ^ 2 * p ^ 2 := by
    have h1 : T < p ^ 2 := lt_of_le_of_lt hT3434
      (lt_of_lt_of_le (by norm_num : 3434 < 103 ^ 2) (Nat.pow_le_pow_left h103 2))
    exact Nat.mul_lt_mul'' h1 h1
  have h16 : p ^ 16 ≤ p ^ a := Nat.pow_le_pow_right c.hp.pos c.ha
  have hfin : p ^ a < p ^ 16 := by
    calc p ^ a ≤ p * (Nat.gcd (p ^ a) (B17 q) * Nat.gcd (p ^ a) (B17 q)) * (H * H) := hP
      _ ≤ p * (p ^ 5 * p ^ 5) * (H * H) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hGG)
      _ ≤ p * (p ^ 5 * p ^ 5) * (T * T) := Nat.mul_le_mul_left _ hHH.le
      _ < p * (p ^ 5 * p ^ 5) * (p ^ 2 * p ^ 2) :=
          Nat.mul_lt_mul_of_pos_left hTp (by have := c.hp.pos; positivity)
      _ = p ^ 15 := by ring
      _ < p ^ 16 := Nat.pow_lt_pow_right c.hp.one_lt (by norm_num)
  omega

end Ctx

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

/-! ### `p > T` -/

/-- `p > T > r`: `p^a ∣ B`. -/
theorem pa_dvd_B (hpT : T < p) (hrT : r < T) : p ^ a ∣ B17 q := by
  have hCT : r + 1 ≤ T := by have := c.Tev; have := c.hro; omega
  have hc : Nat.Coprime (p ^ a) ((r + 1) * H) :=
    Nat.Coprime.pow_left a (Nat.Coprime.mul_right (bigle c.hp hpT (by omega) hCT)
      (c.bigH c.hp hpT))
  have h := c.E1
  rw [show B17 q * (r + 1) * H = B17 q * ((r + 1) * H) by ring] at h
  exact hc.dvd_of_dvd_mul_right h

/-- `q < T`: `B < T¹⁶`. -/
theorem B_lt_T16 (hqT : q < T) : B17 q < T ^ 16 := by
  have h2 := B17_lt (q := q) (by have := c.q3; omega)
  have hq1 : q + 1 ≤ T := by have := c.Tev; have := c.hqo; omega
  have h3 : (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) ≤ T ^ 16 := by
    calc (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) = (q + 1) ^ 16 := by ring
      _ ≤ T ^ 16 := Nat.pow_le_pow_left hq1 16
  omega

/-- `p > T`, `q, r < T`: `p^a ∣ B < T¹⁶ < p¹⁶`. -/
theorem cfg_bss (hpT : T < p) (hqT : q < T) (hrT : r < T) : False := by
  have h1 := Nat.le_of_dvd (B17_pos q) (c.pa_dvd_B hpT hrT)
  have h2 := c.B_lt_T16 hqT
  have h3 : T ^ 16 < p ^ 16 := Nat.pow_lt_pow_left hpT (by norm_num)
  have h4 : p ^ 16 ≤ p ^ a := Nat.pow_le_pow_right c.hp.pos c.ha
  omega

/-- `p, q > T > r`: `A = q¹⁶ u`, `B = p^a v`, and `50 A < 51 p^a`, `50 B < 51 q¹⁶`. -/
theorem cfg_bbs (hpT : T < p) (hqT : T < q) (hrT : r < T) : False := by
  have hCT : r + 1 ≤ T := by have := c.Tev; have := c.hro; omega
  have hqC : ¬ q ∣ r + 1 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  obtain ⟨u, hu, -, hu1⟩ := c.qA_split hqT hqC
  obtain ⟨v, hv⟩ := c.pa_dvd_B hpT hrT
  have hv1 : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · have := B17_pos q; rw [hv, h, mul_zero] at this; omega
    · exact h
  have hp51 : 51 ≤ p := by have := c.T578; omega
  have hq51 : 51 ≤ q := by have := c.T578; omega
  have hA := abund_le hp51 c.geom'
  have hB := abund_le hq51
    (show (q - 1) * B17 q + 1 = q * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) by rw [B17_geom (by omega)]; ring)
  rw [hu] at hA
  rw [hv] at hB
  have e2 : p ^ a * 1 ≤ p ^ a * v := Nat.mul_le_mul_left _ hv1
  rcases Nat.lt_or_ge u 2 with hu2 | hu2
  · rcases Nat.lt_or_ge v 2 with hv2 | hv2
    · obtain rfl : u = 1 := by omega
      obtain rfl : v = 1 := by omega
      have h1 := c.Alt
      have h2 := B17_gt q
      rw [hu] at h1
      rw [hv] at h2
      omega
    · have e3 : p ^ a * 2 ≤ p ^ a * v := Nat.mul_le_mul_left _ hv2
      have e1 : q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * 1 ≤ q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * u :=
        Nat.mul_le_mul_left _ (by omega)
      omega
  · have e3 : q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * 2 ≤ q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * u := Nat.mul_le_mul_left _ hu2
    omega

/-- `p, q, r > T`: `H ∣ T`, so `σ(n) ≥ 2 n`, against `σ(n) / n < (51/50)² (52/51)`. -/
theorem cfg_bbb (hpT : T < p) (hqT : T < q) (hrT : T < r) : False := by
  have hcop : Nat.Coprime H (p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r) :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left a (c.bigH c.hp hpT))
      (cop16 (c.bigH c.hq hqT))) (c.bigH c.hr hrT)).symm
  have hHT : H ∣ T := hcop.dvd_of_dvd_mul_left ⟨A * B17 q * (r + 1), by rw [c.hN]; ring⟩
  obtain ⟨k, hk⟩ := hHT
  have hk2 : 2 ≤ k := by
    have h1 := c.HT
    have h2 := c.Tpos
    by_contra h
    interval_cases k <;> omega
  have hXY : A * B17 q * (r + 1) = p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * k := by
    have e := c.hN
    rw [hk] at e
    have e2 : (p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * k) * H = (A * B17 q * (r + 1)) * H := by
      rw [← e]; ring
    exact (Nat.eq_of_mul_eq_mul_right c.Hpos e2).symm
  have hp51 : 51 ≤ p := by have := c.T578; omega
  have hq51 : 51 ≤ q := by have := c.T578; omega
  have hr51 : 51 ≤ r := by have := c.T578; omega
  have hA := abund_le hp51 c.geom'
  have hB := abund_le hq51
    (show (q - 1) * B17 q + 1 = q * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) by rw [B17_geom (by omega)]; ring)
  have hC : 51 * (r + 1) ≤ 52 * r := by omega
  have key : 127500 * (A * B17 q * (r + 1)) <
      135252 * (p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r) := by
    calc 127500 * (A * B17 q * (r + 1)) = (50 * A) * (50 * B17 q) * (51 * (r + 1)) := by ring
      _ ≤ (50 * A) * (50 * B17 q) * (52 * r) := Nat.mul_le_mul_left _ hC
      _ < (51 * p ^ a) * (51 * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q)) * (52 * r) :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' hA hB) (by omega)
      _ = 135252 * (p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r) := by ring
  rw [hXY] at key
  have e3 : p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * 2 ≤ p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * k :=
    Nat.mul_le_mul_left _ hk2
  omega

/-- `p > T > q`, `r > T`, `r ∣ A`: `gcd(p^a, B) = p^j` with `a / 2 ≤ j ≤ 15` equals `B / gcd(B, T)`,
so `a ≤ 31`; the kernel search `ok16i` rules this out. -/
theorem bsb_rA (hpT : T < p) (hqT : q < T) (hrT : T < r) (hrA : r ∣ A) : False := by
  have hrB : ¬ r ∣ B17 q := fun h => c.not_both hrT hrA h
  have hBd := c.B_dvd hrB
  obtain ⟨A1, hA1, -, h1⟩ := c.rA_split hrA
  obtain ⟨-, hD2⟩ := c.rA_D hA1 h1
  have hPGD : p ^ a ∣ Nat.gcd (p ^ a) (B17 q) * Nat.gcd (p ^ a) (r + 1) :=
    (Nat.Coprime.pow_left a (c.bigH c.hp hpT)).dvd_of_dvd_mul_right c.E1g
  have hG16 : Nat.gcd (p ^ a) (B17 q) < p ^ 16 := by
    have h1 : Nat.gcd (p ^ a) (B17 q) ≤ B17 q := Nat.le_of_dvd (B17_pos q) (Nat.gcd_dvd_right _ _)
    have h2 := c.B_lt_T16 hqT
    have h3 : T ^ 16 < p ^ 16 := Nat.pow_lt_pow_left hpT (by norm_num)
    omega
  obtain ⟨j, -, hGj⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_left (p ^ a) (B17 q))
  obtain ⟨i, -, hDi⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_left (p ^ a) (r + 1))
  have hj15 : j ≤ 15 := by
    by_contra h
    have : p ^ 16 ≤ p ^ j := Nat.pow_le_pow_right c.hp.pos (by omega)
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
  have ha31 : a ≤ 31 := by omega
  have hBG : B17 q / Nat.gcd (B17 q) T = p ^ j := by
    have hcopT : Nat.Coprime (p ^ a) T := Nat.Coprime.pow_left a (c.bigT c.hp hpT)
    have e1 : Nat.gcd (B17 q) (p ^ a * T) = Nat.gcd (B17 q) (p ^ a) * Nat.gcd (B17 q) T :=
      Nat.Coprime.gcd_mul (B17 q) hcopT
    rw [Nat.gcd_eq_left hBd] at e1
    have hgT : 0 < Nat.gcd (B17 q) T := Nat.gcd_pos_of_pos_left _ (B17_pos q)
    rw [← hGj, Nat.gcd_comm (p ^ a) (B17 q)]
    calc B17 q / Nat.gcd (B17 q) T =
          Nat.gcd (B17 q) (p ^ a) * Nat.gcd (B17 q) T / Nat.gcd (B17 q) T := by rw [← e1]
      _ = Nat.gcd (B17 q) (p ^ a) := Nat.mul_div_cancel _ hgT
  have hs : ok16iM a (B17 q / Nat.gcd (B17 q) (34 * (a + 1))) = true :=
    allOdd_spec (ok16i_true c.ha ha31) q c.q3 (by have := c.hT; omega) (by have := c.hqo; omega)
  rw [← c.hT, hBG] at hs
  exact ok16iM_spec hs (by omega) hj15 (by have := c.ha; omega) rfl (by rw [← c.hT]; exact hpT)

/-- `p > T > q`, `r ∤ A`: `A ∣ q¹⁶ T < T¹⁷` forces `a = 16`, `T = 578` and `p ≤ 857`; then
`A / gcd(A, 578) = q^α` (`M_pow`) with `A / gcd(A, 578) > 578¹⁵ > q¹⁵`, so `α = 16`, and the kernel
search rules out sixteenth powers (`ok16ii_true`). -/
theorem bsb_rB (hpT : T < p) (hqT : q < T) (hrA : ¬ r ∣ A) : False := by
  have hAd := c.A_dvd hrA
  have hA_le : A ≤ q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T :=
    Nat.le_of_dvd (by have := c.q3; have := c.Tpos; positivity) hAd
  have hq16 : q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T < T ^ 17 := by
    calc q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T = q ^ 16 * T := by ring
      _ < T ^ 16 * T := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hqT (by norm_num)) c.Tpos
      _ = T ^ 17 := by ring
  have hAlt := c.Alt
  have ha16 : a = 16 := by
    by_contra h
    have h1 : p ^ 17 ≤ p ^ a := Nat.pow_le_pow_right c.hp.pos (by have := c.ha; omega)
    have h2 : T ^ 17 < p ^ 17 := Nat.pow_lt_pow_left hpT (by norm_num)
    omega
  have hT578 : T = 578 := by rw [c.hT, ha16]
  have hq577 : q ≤ 577 := by omega
  have hQ : q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q ≤ 577 ^ 16 := by
    rw [show q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q = q ^ 16 by ring]
    exact Nat.pow_le_pow_left hq577 16
  rw [ha16] at hAlt
  have hp857 : p ≤ 857 := by
    by_contra h
    have hp859 : 859 ≤ p := by have := c.hpo; omega
    rw [hT578] at hA_le
    have hlt : A < A :=
      calc A ≤ q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * 578 := hA_le
        _ ≤ 577 ^ 16 * 578 := Nat.mul_le_mul_right 578 hQ
        _ < 859 ^ 16 := by norm_num
        _ ≤ p ^ 16 := Nat.pow_le_pow_left hp859 16
        _ < A := hAlt
    exact lt_irrefl A hlt
  obtain ⟨k, hk, hM⟩ := c.M_pow hAd
  have hk15 : k = 15 := by
    by_contra h
    have hMT := c.A_le_MT
    rw [hM, hT578] at hMT
    have h1 : q ^ (k + 1) ≤ q ^ 15 := Nat.pow_le_pow_right c.hq.pos (by omega)
    have h2 : q ^ 15 ≤ 577 ^ 15 := Nat.pow_le_pow_left hq577 15
    have h3 : 578 ^ 16 < p ^ 16 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    have hlt : A < A :=
      calc A ≤ q ^ (k + 1) * 578 := hMT
        _ ≤ 577 ^ 15 * 578 := Nat.mul_le_mul_right 578 (le_trans h1 h2)
        _ < 578 ^ 16 := by norm_num
        _ < p ^ 16 := h3
        _ < A := hAlt
    exact lt_irrefl A hlt
  have hM16 : A / Nat.gcd A T = q ^ 16 := by rw [hM, hk15]
  have hs : notPow 16 (gs p 16 / Nat.gcd (gs p 16) 578) = true :=
    allOdd_spec ok16ii_true p (by omega) (by omega) (by have := c.hpo; omega)
  rw [show gs p 16 = A by rw [c.hA, ha16], show (578 : ℕ) = T by rw [hT578], hM16] at hs
  exact notPow_spec (by norm_num) hs rfl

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

/-- `p, q < T`, `r ∣ A`: `rA_lift` (here `q < T ≤ 3 p T`). -/
theorem pq_rA (hpT : p < T) (hqT : q < T) (hrA : r ∣ A) : False := by
  have hT3 : T ≤ 3 * p * T := by
    have h := Nat.mul_le_mul_right T (show 1 ≤ 3 * p by have := c.p3; omega)
    rwa [one_mul] at h
  exact c.rA_lift hpT hrA (by omega)

/-- `p, q < T`, `r ∤ A`: `A ∣ q¹⁶ T`, so `p^a < A ≤ q¹⁶ T < T¹⁷`, and `roots_case` applies. -/
theorem pq_rB (hpT : p < T) (hqT : q < T) (hrA : ¬ r ∣ A) : False := by
  have hAd := c.A_dvd hrA
  have hb : p ^ a < 43046721 * p ^ 16 * T ^ 17 := by
    have h1 : A ≤ q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T := Nat.le_of_dvd (by have := c.q3; have := c.Tpos; positivity) hAd
    have h2 : q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T < T ^ 17 := by
      calc q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T = q ^ 16 * T := by ring
        _ < T ^ 16 * T := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hqT (by norm_num)) c.Tpos
        _ = T ^ 17 := by ring
    have h3 : 1 * T ^ 17 ≤ 43046721 * p ^ 16 * T ^ 17 :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (by have := c.hp.pos; positivity))
    have h4 := c.Alt
    omega
  have hT3 : T ≤ 3 * p * T := by
    have h := Nat.mul_le_mul_right T (show 1 ≤ 3 * p by have := c.p3; omega)
    rwa [one_mul] at h
  exact c.roots_case hpT hrA (by omega) hb

/-- `p, q < T`. -/
theorem cfg_pq (hpT : p < T) (hqT : q < T) : False := by
  by_cases hrA : r ∣ A
  · exact c.pq_rA hpT hqT hrA
  · exact c.pq_rB hpT hqT hrA

/-- `p < T < q`, `r < T`: impossible. `A = q¹⁶ u` with `u ∣ r T`, and
`q¹⁶ < B ≤ gcd(B, p^a) r T ≤ (q + (p - 1) u) T² ≤ (q + T³) T² < q¹⁶`. -/
theorem cfg_qbs (hpT : p < T) (hqT : T < q) (hrT : r < T) : False := by
  have hCT : r + 1 ≤ T := by have := c.Tev; have := c.hro; omega
  have hqC : ¬ q ∣ r + 1 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  obtain ⟨u, hu, hurT, -⟩ := c.qA_split hqT hqC
  have hrT0 : 0 < r * T := Nat.mul_pos c.hr.pos c.Tpos
  have hule : u ≤ r * T := Nat.le_of_dvd hrT0 hurT
  have hG2 : Nat.gcd (B17 q) (p ^ a) ≤ q + (p - 1) * u :=
    Nat.le_of_dvd (by have := c.q3; omega) (c.qA_G hu)
  have hB : B17 q ≤ Nat.gcd (B17 q) (p ^ a) * (r * T) :=
    le_gcd_mul hrT0 (pow_pos c.hp.pos a)
      (by have h := c.D2; rw [show r * (p ^ a * T) = p ^ a * (r * T) by ring] at h; exact h)
  have hrT2 : r * T ≤ T * T := Nat.mul_le_mul_right T hrT.le
  have hpu : (p - 1) * u ≤ T * (T * T) := Nat.mul_le_mul (by omega) (le_trans hule hrT2)
  have hQ : q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q < (q + T * (T * T)) * (T * T) := by
    calc q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q < B17 q := B17_gt q
      _ ≤ Nat.gcd (B17 q) (p ^ a) * (r * T) := hB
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
  have g12 : q * q * q * q * q * q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
  have g13 : q * q * q * q * q * q * q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
  have g14 : q * q * q * q * q * q * q * q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
  have g15 : q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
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

/-- `p < T < q, r`: `q < r`. Otherwise `q ∤ r + 1` (parity), so `A = q¹⁶ u`, and
`q¹⁶ < B ≤ gcd(B, p^a) r T` (or `≤ gcd(B, p^a) T`) with `gcd(B, p^a) ≤ q + (p - 1) u` is too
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
    have hG2 : Nat.gcd (B17 q) (p ^ a) ≤ q + (p - 1) * u :=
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
    have g12 : q * q * q * q * q * q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have g13 : q * q * q * q * q * q * q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have g14 : q * q * q * q * q * q * q * q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have g15 : q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have g0 : 0 < q * q := by have := c.q3; positivity
    by_cases hrB : r ∣ B17 q
    · -- `r ∤ A`, so `u ∣ T`
      have hrA : ¬ r ∣ A := fun h' => c.not_both hrT h' hrB
      have huT : u ∣ T := by
        have hru : Nat.Coprime u r := ((Nat.Prime.coprime_iff_not_dvd c.hr).2 fun h' =>
          hrA (by rw [hu]; exact Dvd.dvd.mul_left h' _)).symm
        exact hru.dvd_of_dvd_mul_left hurT
      have huT' : u ≤ T := Nat.le_of_dvd c.Tpos huT
      have hB : B17 q ≤ Nat.gcd (B17 q) (p ^ a) * (r * T) :=
        le_gcd_mul (Nat.mul_pos c.hr.pos c.Tpos) (pow_pos c.hp.pos a)
          (by have h' := c.D2; rw [show r * (p ^ a * T) = p ^ a * (r * T) by ring] at h'; exact h')
      have hpu : (p - 1) * u ≤ T * T := Nat.mul_le_mul hp1 huT'
      have hrq : r * T ≤ q * T := Nat.mul_le_mul_right T h.le
      have hQ : q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q < (q + T * T) * (q * T) := by
        calc q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q < B17 q := B17_gt q
          _ ≤ Nat.gcd (B17 q) (p ^ a) * (r * T) := hB
          _ ≤ (q + T * T) * (q * T) := Nat.mul_le_mul (by omega) hrq
      have f1 : T * T ≤ q * q := Nat.mul_le_mul hqT.le hqT.le
      have f2 : q * T ≤ q * q := Nat.mul_le_mul_left q hqT.le
      have f3 : (q + T * T) * (q * T) ≤ (q + q * q) * (q * q) := Nat.mul_le_mul (by omega) f2
      have f4 : (q + q * q) * (q * q) = q * q * q + q * q * q * q := by ring
      omega
    · -- `B ∣ p^a T`
      have hB : B17 q ≤ Nat.gcd (B17 q) (p ^ a) * T :=
        le_gcd_mul c.Tpos (pow_pos c.hp.pos a) (c.B_dvd hrB)
      have hule : u ≤ q * T := le_trans (Nat.le_of_dvd (Nat.mul_pos c.hr.pos c.Tpos) hurT)
        (Nat.mul_le_mul_right T h.le)
      have hpu : (p - 1) * u ≤ T * (q * T) := Nat.mul_le_mul hp1 hule
      have hQ : q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q < (q + T * (q * T)) * T := by
        calc q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q < B17 q := B17_gt q
          _ ≤ Nat.gcd (B17 q) (p ^ a) * T := hB
          _ ≤ (q + T * (q * T)) * T := Nat.mul_le_mul_right T (by omega)
      have f1 : (q + T * (q * T)) * T = q * T + q * (T * T * T) := by ring
      have f2 : q * T ≤ q * q := Nat.mul_le_mul_left q hqT.le
      have f3 : T * T * T ≤ q * q * q := Nat.mul_le_mul (Nat.mul_le_mul hqT.le hqT.le) hqT.le
      have f4 : q * (T * T * T) ≤ q * (q * q * q) := Nat.mul_le_mul_left q f3
      have f5 : q * (q * q * q) = q * q * q * q := by ring
      omega

/-- `q < r`: `q < 3 p T`, from `abund6` with `Z = q¹⁶ r`, `X = (q¹⁵ + ⋯ + q + 1) r + B`. -/
theorem q_lt_3pT (hqr : q < r) : q < 3 * p * T := by
  obtain ⟨X, hX⟩ : ∃ X, X = (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q + q * q * q * q * q * q * q + q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1) * r + B17 q := ⟨_, rfl⟩
  have eB : B17 q * (r + 1) = q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * r + X := by rw [hX, B17]; ring
  have hN' : p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * r) * T = A * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * r + X) * H := by
    rw [← eB]
    calc p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * r) * T = p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * T := by ring
      _ = A * B17 q * (r + 1) * H := c.hN
      _ = A * (B17 q * (r + 1)) * H := by ring
  have hodd : p * p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * r) % 2 = 1 := by
    have hp' : Odd p := Nat.odd_iff.2 c.hpo
    have hq' : Odd q := Nat.odd_iff.2 c.hqo
    have hr' : Odd r := Nat.odd_iff.2 c.hro
    exact Nat.odd_iff.1 ((hp'.mul hp'.pow).mul ((((((((((((((((hq'.mul hq').mul hq').mul hq').mul hq').mul hq').mul hq').mul hq').mul hq').mul hq').mul hq').mul hq').mul hq').mul hq').mul hq').mul hq').mul hr'))
  have hZ := abund6 c.geom' hN' (lt_trans c.HT c.pa_gt_T) c.Hpos c.Tpos
    (by have := c.hq.pos; have := c.hr.pos; positivity) hodd c.hpo
  have hq3 := c.q3
  have hK : q < 3 * (p * H) := by
    by_contra hc
    have hc := not_lt.1 hc
    have g2 : 3 * (p * H * X) ≤ q * X := by
      calc 3 * (p * H * X) = 3 * (p * H) * X := by ring
        _ ≤ q * X := Nat.mul_le_mul_right _ hc
    have g3 : q * B17 q < r * B17 q := Nat.mul_lt_mul_of_pos_right hqr (B17_pos q)
    have g4 : q * X = q * ((q * q * q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q + q * q * q * q * q * q * q + q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1) * r) + q * B17 q := by rw [hX]; ring
    have g5 : q * ((q * q * q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q * q + q * q * q * q * q * q * q * q + q * q * q * q * q * q * q + q * q * q * q * q * q + q * q * q * q * q + q * q * q * q + q * q * q + q * q + q + 1) * r) + r * B17 q = r * (2 * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q) + 2 * (q * q * q * q * q) + 2 * (q * q * q * q) + 2 * (q * q * q) + 2 * (q * q) + 2 * q + 1) := by rw [B17]; ring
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
    have i12 : q * q * q * q * q * q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have i13 : q * q * q * q * q * q * q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have i14 : q * q * q * q * q * q * q * q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have i15 : q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * 3 ≤ q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have g6 : 2 * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q * q) + 2 * (q * q * q * q * q * q) + 2 * (q * q * q * q * q) + 2 * (q * q * q * q) + 2 * (q * q * q) + 2 * (q * q) + 2 * q + 1 ≤ 3 * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) := by omega
    have g7 := Nat.mul_le_mul_left r g6
    have g8 : r * (3 * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q)) = 3 * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * r) := by ring
    omega
  have hpH : p * H < p * T := Nat.mul_lt_mul_of_pos_left c.HT c.hp.pos
  have e : 3 * p * T = 3 * (p * T) := by ring
  omega

/-- Case 6, `r ∣ B` (so `r ∤ A`): `A ∣ q¹⁶ T`, so `p^a < A ≤ q¹⁶ T < 3¹⁶ p¹⁶ T¹⁷`, and `roots_case`
applies. -/
theorem bb_rB (hpT : p < T) (_hqT : T < q) (hrT : T < r) (hqr : q < r) (hrB : r ∣ B17 q) :
    False := by
  have hrA : ¬ r ∣ A := fun h => c.not_both hrT h hrB
  have hAd := c.A_dvd hrA
  have h3 := c.q_lt_3pT hqr
  have hb : p ^ a < 43046721 * p ^ 16 * T ^ 17 := by
    have h1 : A ≤ q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T :=
      Nat.le_of_dvd (by have := c.q3; have := c.Tpos; positivity) hAd
    have h2 : q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T < (3 * p * T) ^ 16 * T := by
      calc q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * T = q ^ 16 * T := by ring
        _ < (3 * p * T) ^ 16 * T :=
            Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h3 (by norm_num)) c.Tpos
    have h5 : (3 * p * T) ^ 16 * T = 43046721 * p ^ 16 * T ^ 17 := by ring
    have h6 := c.Alt
    omega
  exact c.roots_case hpT hrA h3 hb

/-- Case 6, `r ∣ A`: `rA_lift` (`q < 3 p T` by `q_lt_3pT`). -/
theorem bb_rA (hpT : p < T) (_hqT : T < q) (_hrT : T < r) (hqr : q < r) (hrA : r ∣ A) : False :=
  c.rA_lift hpT hrA (c.q_lt_3pT hqr)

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
    (hpr : p ≠ r) (hqr : q ≠ r) (hn : OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 16 * r)) :
    gs p a * B17 q * (r + 1) ∣ p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * (34 * (a + 1)) := by
  have hdvd : σ 1 (p ^ a * q ^ 16 * r) ∣ p ^ a * q ^ 16 * r * σ 0 (p ^ a * q ^ 16 * r) := by
    have h' := hn.2
    rwa [← sigma_one_apply, ← sigma_zero_apply] at h'
  have c1 : Nat.Coprime (p ^ a) (q ^ 16) := Nat.Coprime.pow a 16 ((Nat.coprime_primes hp hq).2 hpq)
  have c2 : Nat.Coprime (p ^ a * q ^ 16) r :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a ((Nat.coprime_primes hp hr).2 hpr))
      (Nat.Coprime.pow_left 16 ((Nat.coprime_primes hq hr).2 hqr))
  have s1 : ∀ x : ℕ, x.Prime → σ 1 x = x + 1 := fun x hx => by
    have := sigma_one_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    rw [this, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]
  have s0 : ∀ x : ℕ, x.Prime → σ 0 x = 2 := fun x hx => by
    have := sigma_zero_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    exact this
  have sq1 : σ 1 (q ^ 16) = B17 q := by
    rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, B17]
    ring
  rw [isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    sigma_one_apply_prime_pow hp, ← gs_eq_sum, sigma_zero_apply_prime_pow hp, sq1,
    sigma_zero_apply_prime_pow hq, s1 r hr, s0 r hr] at hdvd
  rw [show p ^ a * (q * q * q * q * q * q * q * q * q * q * q * q * q * q * q * q) * r * (34 * (a + 1)) =
    p ^ a * q ^ 16 * r * ((a + 1) * (16 + 1) * 2) by ring]
  exact hdvd

/-- The step: no odd `p^a q¹⁶ r` (distinct primes, `a ≥ 16`) is harmonic. -/
theorem step_H1 : ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 16 ≤ a →
    Odd (p ^ a * q ^ 16 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 16 * r) := by
  intro p q r a hp hq hr hpq hpr hqr ha hodd hn
  obtain ⟨H, hH⟩ := harmonic_dvd hp hq hr hpq hpr hqr hn
  have hpodd : p % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat ((dvd_pow_self p (by omega)).mul_right (q ^ 16) |>.mul_right r))
  have hqodd : q % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat (((dvd_pow_self q (by norm_num)).mul_left (p ^ a)).mul_right r))
  have hrodd : r % 2 = 1 := Nat.odd_iff.1 (hodd.of_dvd_nat (Dvd.intro_left _ rfl))
  exact (Ctx.mk hp hq hr hpq hpr hqr hpodd hqodd hrodd ha rfl rfl hH).elim

end OreQ16

theorem OMA.solution : OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := OreQ16.step_H1
