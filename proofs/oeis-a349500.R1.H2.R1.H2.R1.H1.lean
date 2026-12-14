import OMAReductions.R_oeis_a349500_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a349500.R1.H2.R1.H2.R1.H1
-- Credit: @chinwas

/-!
# No odd harmonic number has the form `p^a q² r`

Step `H1` of the reduction `oeis-a349500.R1.H2.R1.H2.R1`: if `p, q, r` are distinct odd primes and
`a ≥ 2`, then `n = p^a q² r` is not harmonic, that is, `σ(n) ∤ n τ(n)`.

## Method

Write `A = σ(p^a) = 1 + p + ⋯ + p^a`, `B = q² + q + 1`, `C = r + 1` and `T = τ(n) = 6(a + 1)`, and
suppose `A B C H = p^a q² r T` (`Ctx`). Then `0 < H < T`, and a prime above `T` is prime to `H` and
to `T`. No prime equals `T`, so each of `p, q, r` is below or above `T`; `Ctx.elim` treats the
eight cases.

* `p < T`. Each case gives `p^a < 8 p^8 T^11`, hence `a ≤ 70` (`a_le`), and the kernel runs over
  the pairs `(p, a)` (`srchA`, in ten parts), computing the candidates for `q` and `r` with gcds:
  * `q < T` (`cfg_pq`): `A / gcd(A, q² T)` is `r` or `1`; in the second case `r < T` or
    `r = B / gcd(B, p^a T)`;
  * `q > T > r` (`cfg_qb`): `q² = A / gcd(A, T!)`;
  * `q, r > T` and `r ∣ A` (`cfg_6A`): `A / gcd(A, T) = r q^α` with `α ≤ 2`; if `α = 0` then
    `q² = (r + 1) / gcd(r + 1, p^a T)`, and otherwise `B = p^i W` with `i ≤ a` and `W` an odd
    divisor of `T`;
  * `q, r > T` and `r ∤ A` (`cfg_6B`): `A / gcd(A, T)` is `q` or `q²`, and
    `r = B / gcd(B, p^a T)`.

  The bounds use `(p - 1) A + 1 = p^(a+1)` (`gs_geom`, `cong1`) and the elimination of `q` between
  `B` and a linear form in `q` (`res_dvd` and the `res_*` lemmas, `core6A`).
* `p > T`: `q, r < T` is impossible (`cfg_bss`) and so is `q, r, p > T` (`cfg_bbb`, where
  `n < A B C < 2 n` and `n ∣ A B C`). If `q < T < r` then `a ≤ 4` and `p = B / gcd(B, T)`
  (`cfg_bsb`); if `r < T < q` then `p ≤ T²` and `a ≤ 3` (`cfg_bbs`). These cases are run by
  `srchB`.

Square roots in the kernel use Newton's method (`isq`), and every result is checked (`sqOK`).
-/

namespace OrePQ2R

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

/-- The elimination used throughout: from `d ∣ q² + q + Y` and `d ∣ c₁ q + c₀`. -/
theorem res_dvd {d q c1 c0 Y : ℤ} (h1 : d ∣ q ^ 2 + q + Y) (h2 : d ∣ c1 * q + c0) :
    d ∣ c1 ^ 2 * Y - c0 * c1 + c0 ^ 2 := by
  have e : c1 ^ 2 * Y - c0 * c1 + c0 ^ 2 =
      c1 ^ 2 * (q ^ 2 + q + Y) - (c1 * q + c0) * (c1 * q + c1 - c0) := by ring
  rw [e]
  exact dvd_sub (Dvd.dvd.mul_left h1 _) (Dvd.dvd.mul_right h2 _)

/-- A prime above `m > 0` is prime to `m`. -/
theorem big_cop {t m : ℕ} (ht : t.Prime) (hm : 0 < m) (hlt : m < t) : Nat.Coprime t m :=
  (Nat.Prime.coprime_iff_not_dvd ht).2 fun h => absurd (Nat.le_of_dvd hm h) (by omega)

/-! ## The finite search

The search runs in the kernel. Square roots are computed by Newton's method (`isq`) and every
use is guarded by `sqOK`, which checks the answer, so `isq` needs no correctness proof. -/

/-- Newton's iteration for the integer square root, with fuel. -/
def nwt (n : ℕ) : ℕ → ℕ → ℕ
  | 0, g => g
  | f + 1, g => if (g + n / g) / 2 < g then nwt n f ((g + n / g) / 2) else g

/-- An integer square root, used only through `sqOK`. -/
def isq (n : ℕ) : ℕ := if n ≤ 1 then n else nwt n 64 (1 <<< (Nat.log2 n / 2 + 1))

/-- `y` is the integer square root of `n`. -/
def sqOK (n y : ℕ) : Bool := y * y ≤ n && n < (y + 1) * (y + 1)

/-- `f x && f (x + 2) && ⋯` (`n` terms). -/
def allOdd (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | x, n + 1 => f x && allOdd f (x + 2) n

/-- `(q, r)` is not admissible, or `A (q² + q + 1)(r + 1) ∤ P^a q² r T` (`Pa` stands for `p^a`). -/
def chk (p Pa A T q r : ℕ) : Bool :=
  q % 2 == 0 || r % 2 == 0 || q < 3 || r < 3 || q == r || q == p || r == p ||
    Pa * (q * q) * r * T % (A * (q * q + q + 1) * (r + 1)) != 0

/-- `p, q < T`: `A / gcd(A, q² T)` is `r`, or it is `1` and then `r < T` or `r ∣ q² + q + 1`. -/
def okPQ (p Pa A T : ℕ) : Bool :=
  allOdd (fun q => if A / Nat.gcd A (q * q * T) == 1 then
      allOdd (fun r => chk p Pa A T q r) 3 (T / 2 - 1) &&
        chk p Pa A T q ((q * q + q + 1) / Nat.gcd (q * q + q + 1) (Pa * T))
    else chk p Pa A T q (A / Nat.gcd A (q * q * T))) 3 (T / 2 - 1)

def okQb2 (p Pa A T M y : ℕ) : Bool :=
  sqOK M y && (y * y != M || allOdd (fun r => chk p Pa A T y r) 3 (T / 2 - 1))

/-- `q > T > r`: `q² = A / gcd(A, T!)`. -/
def okQb (p Pa A T F : ℕ) : Bool := okQb2 p Pa A T (A / Nat.gcd A F) (isq (A / Nat.gcd A F))

/-- `q, r > T`, `A / gcd(A, T) = r`: `q² = (r + 1) / gcd(r + 1, p^a T)`. -/
def ok6A0 (p Pa A T M s : ℕ) : Bool :=
  sqOK s (isq s) && (isq s * isq s != s || chk p Pa A T (isq s) M)

def ok6Ay (p Pa A T M y : ℕ) : Bool :=
  (M % y != 0 || chk p Pa A T y (M / y)) && (M % (y * y) != 0 || chk p Pa A T y (M / (y * y)))

/-- The candidate `q² + q + 1 = Bc` (when `A / gcd(A, T) = q r` or `q² r`). -/
def ok6Ab (p Pa A T M Bc : ℕ) : Bool :=
  Bc ≤ T * T || Nat.gcd (Bc - 1) M ≤ T || (sqOK Bc (isq Bc) && ok6Ay p Pa A T M (isq Bc))

/-- All `Bc = pb p^i W`, `i < n`, `W ∈ ds`. -/
def ok6AB (p Pa A T M : ℕ) (ds : List ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | pb, n + 1 => ds.all (fun W => ok6Ab p Pa A T M (pb * W)) && ok6AB p Pa A T M ds (pb * p) n

def ok6Bq (p Pa A T q : ℕ) : Bool :=
  chk p Pa A T q ((q * q + q + 1) / Nat.gcd (q * q + q + 1) (Pa * T))

/-- `q, r > T`, `r ∤ A`: `A / gcd(A, T)` is `q` or `q²`. -/
def ok6B (p Pa A T M : ℕ) : Bool :=
  ok6Bq p Pa A T M && sqOK M (isq M) && (isq M * isq M != M || ok6Bq p Pa A T (isq M))

def ok6 (p a Pa A T M : ℕ) (ds : List ℕ) : Bool :=
  ok6A0 p Pa A T M ((M + 1) / Nat.gcd (M + 1) (Pa * T)) && ok6AB p Pa A T M ds 1 (a + 1) &&
    ok6B p Pa A T M

def okAP0 (p a Pa A T F : ℕ) (ds : List ℕ) : Bool :=
  T % A != 0 && (p * T ^ 6 ≤ Pa || okPQ p Pa A T) && (p * p * T ^ 6 ≤ Pa || okQb p Pa A T F) &&
    ok6 p a Pa A T (A / Nat.gcd A T) ds

def okAP (p a T F : ℕ) (ds : List ℕ) : Bool := okAP0 p a (p ^ a) (gs p a) T F ds

/-- The odd divisors of `T`. -/
def oddDivs (T : ℕ) : List ℕ := (List.range (T + 1)).filter fun d => d % 2 == 1 && T % d == 0

/-- The odd `p` in `[lo, lo + 2 n)` with `p^a < 8 p^8 T^11`, for one `a`. -/
def okA (a lo n : ℕ) : Bool :=
  allOdd (fun p => 8 * p ^ 8 * (6 * (a + 1)) ^ 11 ≤ p ^ a ||
    okAP p a (6 * (a + 1)) (Nat.factorial (6 * (a + 1))) (oddDivs (6 * (a + 1)))) lo n

def okAll (a0 : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => okA a0 3 (3 * (a0 + 1) - 1) && okAll (a0 + 1) k

/-- `p > T`, `q > T > r`, `T < p ≤ T²`. -/
def okBbs (a : ℕ) : Bool :=
  allOdd (fun p => okQb p (p ^ a) (gs p a) (6 * (a + 1)) (Nat.factorial (6 * (a + 1))))
    (6 * (a + 1) + 1) (6 * (a + 1) * (6 * (a + 1)) / 2)

def okBsb1 (a T q p : ℕ) : Bool :=
  p ≤ T || chk p (p ^ a) (gs p a) T q (gs p a / Nat.gcd (gs p a) (q * q * T))

/-- `p, r > T > q`: `p = (q² + q + 1) / gcd(q² + q + 1, T)`. -/
def okBsb (a : ℕ) : Bool :=
  allOdd (fun q => okBsb1 a (6 * (a + 1)) q
    ((q * q + q + 1) / Nat.gcd (q * q + q + 1) (6 * (a + 1)))) 3 (3 * (a + 1) - 1)

/-- The search for `p > T` (the cases `cfg_bbs` and `cfg_bsb`). -/
theorem srchB : (okBbs 2 && okBbs 3 && okBsb 2 && okBsb 3 && okBsb 4) = true := by decide +kernel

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
  have a1 : y < k + 1 := Nat.mul_self_lt_mul_self_iff.1 (lt_of_le_of_lt h.1 h2)
  have a2 : k < y + 1 := Nat.mul_self_lt_mul_self_iff.1 (lt_of_le_of_lt h1 h.2)
  omega

theorem sqOK_sq {y k : ℕ} (h : sqOK (k * k) y = true) : y = k :=
  sqOK_eq h le_rfl (Nat.mul_self_lt_mul_self (Nat.lt_succ_self k))

theorem chk_sound {p Pa A T q r : ℕ} (hq : q % 2 = 1) (hr : r % 2 = 1) (hq3 : 3 ≤ q)
    (hr3 : 3 ≤ r) (hqr : q ≠ r) (hpq : p ≠ q) (hpr : p ≠ r)
    (hd : A * (q * q + q + 1) * (r + 1) ∣ Pa * (q * q) * r * T) (hc : chk p Pa A T q r = true) :
    False := by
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

theorem okAP0_parts {p a Pa A T F : ℕ} {ds : List ℕ} (h : okAP0 p a Pa A T F ds = true) :
    T % A ≠ 0 ∧ (Pa < p * T ^ 6 → okPQ p Pa A T = true) ∧
      (Pa < p * p * T ^ 6 → okQb p Pa A T F = true) ∧
        ok6 p a Pa A T (A / Nat.gcd A T) ds = true := by
  simp only [okAP0, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at h
  refine ⟨h.1.1.1, fun h1 => ?_, fun h1 => ?_, h.2⟩
  · rcases h.1.1.2 with h2 | h2
    · omega
    · exact h2
  · rcases h.1.2 with h2 | h2
    · omega
    · exact h2

theorem ok6_parts {p a Pa A T M : ℕ} {ds : List ℕ} (h : ok6 p a Pa A T M ds = true) :
    ok6A0 p Pa A T M ((M + 1) / Nat.gcd (M + 1) (Pa * T)) = true ∧
      ok6AB p Pa A T M ds 1 (a + 1) = true ∧ ok6B p Pa A T M = true := by
  simp only [ok6, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem okAll_spec : ∀ {a0 k : ℕ}, okAll a0 k = true → ∀ a, a0 ≤ a → a < a0 + k →
    okA a 3 (3 * (a + 1) - 1) = true
  | a0, 0, _, a, h1, h2 => by omega
  | a0, k + 1, h, a, h1, h2 => by
    simp only [okAll, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact okAll_spec h.2 a (by omega) (by omega)

theorem mem_oddDivs {T d : ℕ} (hT : 0 < T) (hd : d ∣ T) (ho : d % 2 = 1) : d ∈ oddDivs T := by
  simp only [oddDivs, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  exact ⟨by have := Nat.le_of_dvd hT hd; omega, ho, Nat.mod_eq_zero_of_dvd hd⟩

theorem ok6AB_spec {p Pa A T M : ℕ} {ds : List ℕ} : ∀ {pb n : ℕ},
    ok6AB p Pa A T M ds pb n = true → ∀ i, i < n → ∀ W ∈ ds,
      ok6Ab p Pa A T M (pb * p ^ i * W) = true
  | pb, 0, _, i, hi, _, _ => by omega
  | pb, n + 1, h, i, hi, W, hW => by
    simp only [ok6AB, Bool.and_eq_true, List.all_eq_true] at h
    rcases i with _ | i
    · simpa using h.1 W hW
    · have := ok6AB_spec h.2 i (by omega) W hW
      rwa [show pb * p * p ^ i = pb * p ^ (i + 1) by ring] at this

/-! ### The exponent is at most `70` -/

theorem pow_big : ∀ M, 63 ≤ M → 8 * (6 * (M + 9)) ^ 11 ≤ 3 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : 8 * (6 * (M + 1 + 9)) ^ 11 ≤ 3 * (8 * (6 * (M + 9)) ^ 11) := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 63 := ⟨M - 63, by omega⟩
      ring_nf
      omega
    have e : 3 ^ (M + 1) = 3 * 3 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

theorem a_le {p a : ℕ} (hp3 : 3 ≤ p) (h : p ^ a < 8 * p ^ 8 * (6 * (a + 1)) ^ 11) : a ≤ 70 := by
  by_contra hc
  obtain ⟨M, rfl⟩ : ∃ M, a = M + 8 := ⟨a - 8, by omega⟩
  rw [pow_add, mul_comm (p ^ M),
    show 8 * p ^ 8 * (6 * (M + 8 + 1)) ^ 11 = p ^ 8 * (8 * (6 * (M + 9)) ^ 11) by ring] at h
  have h1 : p ^ M < 8 * (6 * (M + 9)) ^ 11 := Nat.lt_of_mul_lt_mul_left h
  have h2 : 3 ^ M ≤ p ^ M := Nat.pow_le_pow_left hp3 M
  have h3 := pow_big M (by omega)
  omega

/-- The search for `p < T`, `2 ≤ a ≤ 70`. Each `decide +kernel` checks its part in an auxiliary
lemma at once, so the kernel runs the ten parts one after another and its peak memory is that of
one part. -/
theorem srchA {a : ℕ} (h2 : 2 ≤ a) (h70 : a ≤ 70) : okA a 3 (3 * (a + 1) - 1) = true := by
  have c1 : okAll 2 8 = true := by decide +kernel
  have c2 : okAll 10 4 = true := by decide +kernel
  have c3 : okAll 14 2 = true := by decide +kernel
  have c4 : okAll 16 2 = true := by decide +kernel
  have c5 : okAll 18 2 = true := by decide +kernel
  have c6 : okAll 20 1 = true := by decide +kernel
  have c7 : okAll 21 2 = true := by decide +kernel
  have c8 : okAll 23 3 = true := by decide +kernel
  have c9 : okAll 26 10 = true := by decide +kernel
  have c10 : okAll 36 35 = true := by decide +kernel
  by_cases h1 : a < 10
  · exact okAll_spec c1 a (by omega) (by omega)
  by_cases h2 : a < 14
  · exact okAll_spec c2 a (by omega) (by omega)
  by_cases h3 : a < 16
  · exact okAll_spec c3 a (by omega) (by omega)
  by_cases h4 : a < 18
  · exact okAll_spec c4 a (by omega) (by omega)
  by_cases h5 : a < 20
  · exact okAll_spec c5 a (by omega) (by omega)
  by_cases h6 : a < 21
  · exact okAll_spec c6 a (by omega) (by omega)
  by_cases h7 : a < 23
  · exact okAll_spec c7 a (by omega) (by omega)
  by_cases h8 : a < 26
  · exact okAll_spec c8 a (by omega) (by omega)
  by_cases h9 : a < 36
  · exact okAll_spec c9 a (by omega) (by omega)
  exact okAll_spec c10 a (by omega) (by omega)

theorem okAP_of {p a : ℕ} (ha : 2 ≤ a) (hp3 : 3 ≤ p) (hpo : p % 2 = 1) (hpT : p < 6 * (a + 1))
    (hb : p ^ a < 8 * p ^ 8 * (6 * (a + 1)) ^ 11) :
    okAP p a (6 * (a + 1)) (Nat.factorial (6 * (a + 1))) (oddDivs (6 * (a + 1))) = true := by
  have ha70 := a_le hp3 hb
  have hA := srchA ha ha70
  have h := allOdd_spec hA p hp3 (by omega) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · exact h

/-! ## Eliminations in `ℤ` -/

theorem zdvd {d n : ℕ} (h : d ∣ n) : (d : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.2 h

theorem dvd_eq {a b c : ℤ} (h : a ∣ b) (e : b = c) : a ∣ c := e ▸ h

theorem zB {d q Y : ℕ} (h : d ∣ q * q + q + Y) : (d : ℤ) ∣ (q : ℤ) ^ 2 + q + Y := by
  have := zdvd h
  push_cast at this
  convert this using 1
  ring

theorem odd_of_dvd_odd {d n : ℕ} (h : d ∣ n) (hn : n % 2 = 1) : d % 2 = 1 := by
  obtain ⟨k, rfl⟩ := h
  rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
  · rw [Nat.mul_mod, h0, zero_mul] at hn
    simp at hn
  · exact h1

/-- `d ∣ q² + q + Y` and `d ∣ X q² + 1`. -/
theorem res_c {d q X Y : ℕ} (hX : 1 ≤ X) (hXY : 1 ≤ X * Y) (h1 : d ∣ q * q + q + Y)
    (h2 : d ∣ X * (q * q) + 1) : d ≤ X + (X * Y - 1) * (X * Y - 1) := by
  have i1 := zB h1
  have i2 : (d : ℤ) ∣ (X : ℤ) * q + (X * Y - 1) := by
    have h2' : (d : ℤ) ∣ (X : ℤ) * q ^ 2 + 1 := by
      have := zdvd h2
      push_cast at this
      convert this using 1
      ring
    exact dvd_eq (dvd_sub (Dvd.dvd.mul_left i1 (X : ℤ)) h2') (by ring)
  have i3 : (d : ℤ) ∣ ((X + (X * Y - 1) * (X * Y - 1) : ℕ) : ℤ) :=
    dvd_eq (res_dvd i1 i2) (by push_cast [Nat.cast_sub hXY]; ring)
  exact_mod_cast Int.le_of_dvd (Nat.cast_pos.2 (by omega)) i3

/-- `d ∣ q² + q + 1` and `d ∣ X q² + 1` give `d ≤ X²`. -/
theorem res_a {d q X : ℕ} (hX : 1 ≤ X) (h1 : d ∣ q * q + q + 1) (h2 : d ∣ X * (q * q) + 1) :
    d ≤ X * X := by
  have h := res_c (Y := 1) hX (by omega) h1 h2
  obtain ⟨Z, rfl⟩ : ∃ Z, X = Z + 1 := ⟨X - 1, by omega⟩
  rw [mul_one, Nat.add_sub_cancel] at h
  nlinarith

/-- `d ∣ q² + q + Y` and `d ∣ X q + 1`. -/
theorem res_d {d q X Y : ℕ} (hX : 1 ≤ X) (hY : 1 ≤ Y) (h1 : d ∣ q * q + q + Y)
    (h2 : d ∣ X * q + 1) : d ≤ X * X * Y - X + 1 := by
  have i1 := zB h1
  have i2 : (d : ℤ) ∣ (X : ℤ) * q + 1 := by
    have := zdvd h2
    push_cast at this
    exact this
  have hXY : X ≤ X * X * Y := by nlinarith
  have i3 : (d : ℤ) ∣ ((X * X * Y - X + 1 : ℕ) : ℤ) :=
    dvd_eq (res_dvd i1 i2) (by push_cast [Nat.cast_sub hXY]; ring)
  exact_mod_cast Int.le_of_dvd (by positivity) i3

/-- `d ∣ q² + q + 1` and `d ∣ X q - 1`. -/
theorem res_e {d q X : ℕ} (h1 : d ∣ q * q + q + 1) (h2 : (d : ℤ) ∣ (X : ℤ) * q - 1) :
    d ≤ X * X + X + 1 := by
  have i1 := zB h1
  have i2 : (d : ℤ) ∣ (X : ℤ) * q + (-1) := dvd_eq h2 (by ring)
  have i3 : (d : ℤ) ∣ ((X * X + X + 1 : ℕ) : ℤ) := dvd_eq (res_dvd i1 i2) (by push_cast; ring)
  exact_mod_cast Int.le_of_dvd (by positivity) i3

/-- `d ∣ q² + q + 1` and `d ∣ X q² - 1`. -/
theorem res_f {d q X : ℕ} (h1 : d ∣ q * q + q + 1) (h2 : (d : ℤ) ∣ (X : ℤ) * q ^ 2 - 1) :
    d ≤ X * X + X + 1 := by
  have i1 := zB h1
  have i2 : (d : ℤ) ∣ (X : ℤ) * q + (X + 1) :=
    dvd_eq (dvd_sub (Dvd.dvd.mul_left i1 (X : ℤ)) h2) (by push_cast; ring)
  have i3 : (d : ℤ) ∣ ((X * X + X + 1 : ℕ) : ℤ) := dvd_eq (res_dvd i1 i2) (by push_cast; ring)
  exact_mod_cast Int.le_of_dvd (by positivity) i3

/-- `d ∣ q² + q + 1` and `d ∣ X c q² - X + 1`. -/
theorem res_g0 {d q X c : ℕ} (hX : 1 ≤ X) (hc : 1 ≤ c) (h1 : d ∣ q * q + q + 1)
    (h2 : (d : ℤ) ∣ (X : ℤ) * c * q ^ 2 - X + 1) :
    d ≤ 2 * (X * (c + 1) * (X * (c + 1))) := by
  have i1 := zB h1
  have i2 : (d : ℤ) ∣ ((X : ℤ) * c) * q + (X * c + X - 1) :=
    dvd_eq (dvd_sub (Dvd.dvd.mul_left i1 ((X : ℤ) * c)) h2) (by push_cast; ring)
  have i3 : (d : ℤ) ∣ ((X : ℤ) * c) ^ 2 * 1 - (X * c + X - 1) * (X * c) + (X * c + X - 1) ^ 2 :=
    dvd_eq (res_dvd i1 i2) (by push_cast; ring)
  have hX' : (1 : ℤ) ≤ X := by exact_mod_cast hX
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have hu : (1 : ℤ) ≤ X * c := by nlinarith
  have hpos : (0 : ℤ) < ((X : ℤ) * c) ^ 2 * 1 - (X * c + X - 1) * (X * c) + (X * c + X - 1) ^ 2 := by
    nlinarith
  have hle : ((X : ℤ) * c) ^ 2 * 1 - (X * c + X - 1) * (X * c) + (X * c + X - 1) ^ 2 ≤
      ((2 * (X * (c + 1) * (X * (c + 1))) : ℕ) : ℤ) := by
    push_cast
    nlinarith
  exact_mod_cast (Int.le_of_dvd hpos i3).trans hle

/-- `d ∣ q² + q + 1` and `d ∣ X c q² - X q + 1`. -/
theorem res_g1 {d q X c : ℕ} (hX : 1 ≤ X) (hc : 1 ≤ c) (h1 : d ∣ q * q + q + 1)
    (h2 : (d : ℤ) ∣ (X : ℤ) * c * q ^ 2 - X * q + 1) :
    d ≤ 2 * (X * (c + 1) * (X * (c + 1))) := by
  have i1 := zB h1
  have i2 : (d : ℤ) ∣ ((X : ℤ) * (c + 1)) * q + (X * c - 1) :=
    dvd_eq (dvd_sub (Dvd.dvd.mul_left i1 ((X : ℤ) * c)) h2) (by push_cast; ring)
  have i3 : (d : ℤ) ∣ ((X : ℤ) * (c + 1)) ^ 2 * 1 - (X * c - 1) * (X * (c + 1)) +
      (X * c - 1) ^ 2 := dvd_eq (res_dvd i1 i2) (by push_cast; ring)
  have hX' : (1 : ℤ) ≤ X := by exact_mod_cast hX
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have hu : (1 : ℤ) ≤ X * c := by nlinarith
  have hpos : (0 : ℤ) < ((X : ℤ) * (c + 1)) ^ 2 * 1 - (X * c - 1) * (X * (c + 1)) +
      (X * c - 1) ^ 2 := by nlinarith
  have hle : ((X : ℤ) * (c + 1)) ^ 2 * 1 - (X * c - 1) * (X * (c + 1)) + (X * c - 1) ^ 2 ≤
      ((2 * (X * (c + 1) * (X * (c + 1))) : ℕ) : ℤ) := by
    push_cast
    nlinarith
  exact_mod_cast (Int.le_of_dvd hpos i3).trans hle

/-! ## Polynomial bounds -/

theorem le8 {p T : ℕ} (hp : 1 ≤ p) (hT : 1 ≤ T) : p * p * T ^ 6 ≤ 8 * p ^ 8 * T ^ 11 := by
  have h1 : p * p ≤ p ^ 8 := by
    calc p * p = p ^ 2 := by ring
      _ ≤ p ^ 8 := Nat.pow_le_pow_right hp (by norm_num)
  have h2 : T ^ 6 ≤ T ^ 11 := Nat.pow_le_pow_right hT (by norm_num)
  calc p * p * T ^ 6 ≤ p ^ 8 * T ^ 11 := Nat.mul_le_mul h1 h2
    _ ≤ 8 * p ^ 8 * T ^ 11 := by
      rw [mul_assoc 8]
      exact Nat.le_mul_of_pos_left _ (by norm_num)

theorem poly6A {p T X : ℕ} (hp : 1 ≤ p) (hT : 1 ≤ T) (hX : X + T ≤ p * T) :
    2 * (X * ((X * X + X + 1) * T + 1) * (X * ((X * X + X + 1) * T + 1))) * (X * X + X + 1) * T
      ≤ 8 * p ^ 8 * T ^ 11 := by
  have hXp : X ≤ p * T := by omega
  have hsq : (X + T) * (X + T) ≤ p * T * (p * T) := Nat.mul_le_mul hX hX
  have hR : X * X + X + 1 ≤ p * T * (p * T) := by nlinarith
  have hpT : 1 ≤ p * T * (p * T) * T := by
    have : 1 ≤ p * T := Nat.mul_pos hp hT
    nlinarith
  have hRT : (X * X + X + 1) * T + 1 ≤ 2 * (p * T * (p * T) * T) := by
    have := Nat.mul_le_mul_right T hR
    omega
  calc 2 * (X * ((X * X + X + 1) * T + 1) * (X * ((X * X + X + 1) * T + 1))) *
        (X * X + X + 1) * T
      ≤ 2 * (p * T * (2 * (p * T * (p * T) * T)) * (p * T * (2 * (p * T * (p * T) * T)))) *
        (p * T * (p * T)) * T := by gcongr
    _ = 8 * p ^ 8 * T ^ 11 := by ring

theorem poly6B {p T X Y : ℕ} (hp : 1 ≤ p) (hT : 1 ≤ T) (hX : X + T ≤ p * T)
    (hY : Y ≤ 1 + X * X * T) : (X * X * (Y * Y) + X) * T ≤ 8 * p ^ 8 * T ^ 11 := by
  have hXp : X ≤ p * T := by omega
  have hpT : 1 ≤ p * T * (p * T) * T := by
    have : 1 ≤ p * T := Nat.mul_pos hp hT
    nlinarith
  have hY2 : Y ≤ 2 * (p * T * (p * T) * T) := by
    have : X * X * T ≤ p * T * (p * T) * T := Nat.mul_le_mul_right T (Nat.mul_le_mul hXp hXp)
    omega
  have e1 : p ^ 6 * T ^ 9 ≤ p ^ 8 * T ^ 11 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hp (by norm_num)) (Nat.pow_le_pow_right hT (by norm_num))
  have e2 : p * T ^ 2 ≤ p ^ 8 * T ^ 11 :=
    Nat.mul_le_mul (by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 8 by norm_num))
      (Nat.pow_le_pow_right hT (by norm_num))
  calc (X * X * (Y * Y) + X) * T
      ≤ (p * T * (p * T) * (2 * (p * T * (p * T) * T) * (2 * (p * T * (p * T) * T))) + p * T) *
        T := by gcongr
    _ = 4 * (p ^ 6 * T ^ 9) + p * T ^ 2 := by ring
    _ ≤ 8 * (p ^ 8 * T ^ 11) := by omega
    _ = 8 * p ^ 8 * T ^ 11 := by ring

/-- The core of case `6A` (see the module docstring). -/
theorem core6A {P a B C H T X R c : ℕ} (hP : P.Prime) (hT : 0 < T) (hX : 1 ≤ X)
    (hdiv : P ^ a ∣ B * C * H) (hH : H < T) (hH0 : 0 < H) (hB0 : 0 < B) (hC0 : 0 < C)
    (hB : B ∣ P ^ a * T) (hc : c ∣ P ^ a * T) (hcC : c ∣ C)
    (h1 : ∀ d, d ∣ B → d ∣ C → d ∣ P ^ (a + 1) → d ≤ R)
    (h2 : ∀ d, d ∣ B → d ∣ P ^ (a + 1) → d ≤ 2 * (X * (c + 1) * (X * (c + 1))))
    (h3 : ∀ d, d ∣ C → d ∣ P ^ (a + 1) → d ≤ X * B) :
    P ^ a < 2 * (X * (R * T + 1) * (X * (R * T + 1))) * R * T := by
  have hPa : P ^ a ∣ P ^ (a + 1) := pow_dvd_pow P (Nat.le_succ a)
  have hd : P ^ a ∣ Nat.gcd (P ^ (a + 1)) B * Nat.gcd (P ^ (a + 1)) C * H :=
    (dvd_gcd_gcd hdiv).trans (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul
      (Nat.gcd_dvd_gcd_of_dvd_left _ hPa) (Nat.gcd_dvd_gcd_of_dvd_left _ hPa)) H)
  have hdB0 : 0 < Nat.gcd (P ^ (a + 1)) B := Nat.gcd_pos_of_pos_right _ hB0
  have hdC0 : 0 < Nat.gcd (P ^ (a + 1)) C := Nat.gcd_pos_of_pos_right _ hC0
  have hpa : P ^ a ≤ Nat.gcd (P ^ (a + 1)) B * Nat.gcd (P ^ (a + 1)) C * H :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hdB0 hdC0) hH0) hd
  have hBle : B ≤ Nat.gcd (P ^ (a + 1)) B * T := by
    have h := le_gcd_mul hT (pow_pos hP.pos a) hB
    have : Nat.gcd B (P ^ a) ≤ Nat.gcd (P ^ (a + 1)) B :=
      Nat.le_of_dvd hdB0 (Nat.dvd_gcd ((Nat.gcd_dvd_right B _).trans hPa) (Nat.gcd_dvd_left B _))
    exact h.trans (Nat.mul_le_mul_right T this)
  have hcle : c ≤ Nat.gcd (P ^ (a + 1)) C * T := by
    have h := le_gcd_mul hT (pow_pos hP.pos a) hc
    have : Nat.gcd c (P ^ a) ≤ Nat.gcd (P ^ (a + 1)) C :=
      Nat.le_of_dvd hdC0 (Nat.dvd_gcd ((Nat.gcd_dvd_right c _).trans hPa)
        ((Nat.gcd_dvd_left c _).trans hcC))
    exact h.trans (Nat.mul_le_mul_right T this)
  obtain ⟨i, -, hdBi⟩ := (Nat.dvd_prime_pow hP).1 (Nat.gcd_dvd_left (P ^ (a + 1)) B)
  obtain ⟨j, -, hdCj⟩ := (Nat.dvd_prime_pow hP).1 (Nat.gcd_dvd_left (P ^ (a + 1)) C)
  rcases le_total j i with hji | hij
  · have hCB : Nat.gcd (P ^ (a + 1)) C ∣ Nat.gcd (P ^ (a + 1)) B := by
      rw [hdBi, hdCj]
      exact pow_dvd_pow P hji
    have hdCR : Nat.gcd (P ^ (a + 1)) C ≤ R :=
      h1 _ (hCB.trans (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hdB2 := h2 _ (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hc2 : c + 1 ≤ R * T + 1 := by
      have := Nat.mul_le_mul_right T hdCR
      omega
    have hX2 : X * (c + 1) ≤ X * (R * T + 1) := Nat.mul_le_mul_left X hc2
    have e1 : Nat.gcd (P ^ (a + 1)) B ≤ 2 * (X * (R * T + 1) * (X * (R * T + 1))) :=
      hdB2.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hX2 hX2))
    have hR0 : 0 < R := lt_of_lt_of_le hdC0 hdCR
    calc P ^ a ≤ Nat.gcd (P ^ (a + 1)) B * Nat.gcd (P ^ (a + 1)) C * H := hpa
      _ ≤ 2 * (X * (R * T + 1) * (X * (R * T + 1))) * R * H :=
        Nat.mul_le_mul_right H (Nat.mul_le_mul e1 hdCR)
      _ < 2 * (X * (R * T + 1) * (X * (R * T + 1))) * R * T :=
        Nat.mul_lt_mul_of_pos_left hH (Nat.mul_pos (Nat.mul_pos (by norm_num)
          (Nat.mul_pos (Nat.mul_pos hX (by omega)) (Nat.mul_pos hX (by omega)))) hR0)
  · have hBC : Nat.gcd (P ^ (a + 1)) B ∣ Nat.gcd (P ^ (a + 1)) C := by
      rw [hdBi, hdCj]
      exact pow_dvd_pow P hij
    have hdBR : Nat.gcd (P ^ (a + 1)) B ≤ R :=
      h1 _ (Nat.gcd_dvd_right _ _) (hBC.trans (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_left _ _)
    have hdC3 := h3 _ (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hdCle : Nat.gcd (P ^ (a + 1)) C ≤ X * (R * T) :=
      hdC3.trans (Nat.mul_le_mul_left X (hBle.trans (Nat.mul_le_mul_right T hdBR)))
    have hR0 : 0 < R := lt_of_lt_of_le hdB0 hdBR
    calc P ^ a ≤ Nat.gcd (P ^ (a + 1)) B * Nat.gcd (P ^ (a + 1)) C * H := hpa
      _ ≤ R * (X * (R * T)) * H := Nat.mul_le_mul_right H (Nat.mul_le_mul hdBR hdCle)
      _ < R * (X * (R * T)) * T :=
        Nat.mul_lt_mul_of_pos_left hH (Nat.mul_pos hR0 (Nat.mul_pos hX (Nat.mul_pos hR0 hT)))
      _ ≤ 2 * (X * (R * T + 1) * (X * (R * T + 1))) * R * T := by
        have k1 : X * (R * T) ≤ X * (R * T + 1) * (X * (R * T + 1)) := by
          have : 1 ≤ X * (R * T + 1) := Nat.mul_pos hX (by omega)
          calc X * (R * T) ≤ X * (R * T + 1) := Nat.mul_le_mul_left X (by omega)
            _ = X * (R * T + 1) * 1 := by ring
            _ ≤ X * (R * T + 1) * (X * (R * T + 1)) := Nat.mul_le_mul_left _ this
        calc R * (X * (R * T)) * T = X * (R * T) * R * T := by ring
          _ ≤ (X * (R * T + 1) * (X * (R * T + 1))) * R * T :=
            Nat.mul_le_mul_right T (Nat.mul_le_mul_right R k1)
          _ ≤ 2 * (X * (R * T + 1) * (X * (R * T + 1))) * R * T := by
            apply Nat.mul_le_mul_right T
            apply Nat.mul_le_mul_right R
            omega

/-- Removing a prime factor `y` with a gcd. -/
theorem strip {x y K : ℕ} (hy : 0 < y) (hyx : y ∣ x) (hx : x ∣ y * K) (hc : Nat.Coprime y K)
    (hx0 : 0 < x) : x / Nat.gcd x K = y := by
  obtain ⟨u, rfl⟩ := hyx
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hx0)
  exact div_gcd_of rfl (Nat.dvd_of_mul_dvd_mul_left hy hx) hc hu0

theorem B_le {q T : ℕ} (h : q < T) : q * q + q + 1 ≤ T * T := by
  have h1 := Nat.mul_le_mul (by omega : q + 1 ≤ T) (by omega : q + 1 ≤ T)
  have e : (q + 1) * (q + 1) = q * q + q + 1 + q := by ring
  omega

theorem le8' {p T : ℕ} (hp : 1 ≤ p) (hT : 1 ≤ T) : p * T ^ 6 ≤ 8 * p ^ 8 * T ^ 11 :=
  le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right p hp)) (le8 hp hT)

theorem T_le8 {p T : ℕ} (hp : 1 ≤ p) (hT : 1 ≤ T) : T ≤ 8 * p ^ 8 * T ^ 11 := by
  have h1 : T ≤ T ^ 6 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 6 := Nat.pow_le_pow_right hT (by norm_num)
  have h2 : T ^ 6 ≤ p * T ^ 6 := Nat.le_mul_of_pos_left _ hp
  exact le_trans h1 (le_trans h2 (le8' hp hT))

/-! ## The setting: `A B C H = p^a q² r T` -/

/-- `p^a q² r` (odd, distinct primes, `a ≥ 2`) with `A (q² + q + 1)(r + 1) H = p^a q² r T`. -/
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
  ha : 2 ≤ a
  hT : T = 6 * (a + 1)
  hA : A = gs p a
  hN : p ^ a * (q * q) * r * T = A * (q * q + q + 1) * (r + 1) * H

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

theorem p3 : 3 ≤ p := by have := c.hp.two_le; have := c.hpo; omega
theorem q3 : 3 ≤ q := by have := c.hq.two_le; have := c.hqo; omega
theorem r3 : 3 ≤ r := by have := c.hr.two_le; have := c.hro; omega
theorem T18 : 18 ≤ T := by have := c.ha; rw [c.hT]; omega
theorem Tev : T % 2 = 0 := by rw [c.hT]; omega
theorem Tpos : 0 < T := by have := c.T18; omega

theorem geom : (p - 1) * A + 1 = p ^ (a + 1) := by
  rw [c.hA]; exact gs_geom p (by have := c.p3; omega) a
theorem Alt : p ^ a < A := by rw [c.hA]; exact pow_lt_gs p a (by have := c.ha; omega)
theorem Aup : 2 * A < 3 * p ^ a := by rw [c.hA]; exact gs_lt_three_halves p a c.p3
theorem Apos : 0 < A := lt_of_le_of_lt (Nat.zero_le _) c.Alt
theorem pA : Nat.Coprime p A := by rw [c.hA]; exact (gs_coprime p a).symm
theorem paA : Nat.Coprime (p ^ a) A := Nat.Coprime.pow_left a c.pA
theorem paodd : p ^ a % 2 = 1 := Nat.odd_iff.1 (Odd.pow (Nat.odd_iff.2 c.hpo))

omit c in
theorem Bq' (q : ℕ) : Nat.Coprime (q * q + q + 1) q := by
  rw [show q * q + q + 1 = (q + 1) * q + 1 by ring]
  exact (Nat.coprime_mul_right_add_left 1 q (q + 1)).2 (Nat.coprime_one_left q)
theorem Bq : Nat.Coprime (q * q + q + 1) q := Bq' q
theorem qqB : Nat.Coprime (q * q) (q * q + q + 1) := Nat.Coprime.mul_left c.Bq.symm c.Bq.symm
theorem rC : Nat.Coprime r (r + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right r)
theorem Bodd : (q * q + q + 1) % 2 = 1 := by
  have h : q * q % 2 = 1 := by rw [Nat.mul_mod, c.hqo]
  have := c.hqo
  omega

theorem E1 : p ^ a ∣ (q * q + q + 1) * (r + 1) * H := by
  refine c.paA.dvd_of_dvd_mul_left (⟨q * q * r * T, ?_⟩ : p ^ a ∣ A * ((q * q + q + 1) * (r + 1) * H))
  rw [show A * ((q * q + q + 1) * (r + 1) * H) = A * (q * q + q + 1) * (r + 1) * H by ring, ← c.hN]
  ring

theorem E2 : q * q ∣ A * (r + 1) * H := by
  refine c.qqB.dvd_of_dvd_mul_left
    (⟨p ^ a * r * T, ?_⟩ : q * q ∣ (q * q + q + 1) * (A * (r + 1) * H))
  rw [show (q * q + q + 1) * (A * (r + 1) * H) = A * (q * q + q + 1) * (r + 1) * H by ring, ← c.hN]
  ring

theorem E3 : r ∣ A * (q * q + q + 1) * H := by
  refine c.rC.dvd_of_dvd_mul_left
    (⟨p ^ a * (q * q) * T, ?_⟩ : r ∣ (r + 1) * (A * (q * q + q + 1) * H))
  rw [show (r + 1) * (A * (q * q + q + 1) * H) = A * (q * q + q + 1) * (r + 1) * H by ring, ← c.hN]
  ring

theorem D1 : A ∣ q * q * r * T := by
  refine c.paA.symm.dvd_of_dvd_mul_left
    (⟨(q * q + q + 1) * (r + 1) * H, ?_⟩ : A ∣ p ^ a * (q * q * r * T))
  rw [show p ^ a * (q * q * r * T) = p ^ a * (q * q) * r * T by ring, c.hN]
  ring

theorem D2 : q * q + q + 1 ∣ p ^ a * r * T := by
  refine c.qqB.symm.dvd_of_dvd_mul_left
    (⟨A * (r + 1) * H, ?_⟩ : q * q + q + 1 ∣ q * q * (p ^ a * r * T))
  rw [show q * q * (p ^ a * r * T) = p ^ a * (q * q) * r * T by ring, c.hN]
  ring

theorem D3 : r + 1 ∣ p ^ a * (q * q) * T := by
  refine c.rC.symm.dvd_of_dvd_mul_left
    (⟨A * (q * q + q + 1) * H, ?_⟩ : r + 1 ∣ r * (p ^ a * (q * q) * T))
  rw [show r * (p ^ a * (q * q) * T) = p ^ a * (q * q) * r * T by ring, c.hN]
  ring

theorem Hpos : 0 < H := by
  rcases Nat.eq_zero_or_pos H with h | h
  · exfalso
    have e := c.hN
    rw [h, mul_zero] at e
    have : 0 < p ^ a * (q * q) * r * T := by
      have := c.hp.pos; have := c.hq.pos; have := c.hr.pos; have := c.Tpos; positivity
    omega
  · exact h

theorem HT : H < T := by
  by_contra hc
  push Not at hc
  have h1 : p ^ a * (q * q) * r < A * (q * q + q + 1) * (r + 1) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' c.Alt (by omega)) (by omega)
  have h2 := Nat.mul_lt_mul_of_pos_right h1 c.Tpos
  have h3 : A * (q * q + q + 1) * (r + 1) * T ≤ A * (q * q + q + 1) * (r + 1) * H :=
    Nat.mul_le_mul_left _ hc
  have := c.hN
  omega

theorem bigH {t : ℕ} (ht : t.Prime) (htT : T < t) : Nat.Coprime t H :=
  big_cop ht c.Hpos (by have := c.HT; omega)
theorem bigT {t : ℕ} (ht : t.Prime) (htT : T < t) : Nat.Coprime t T := big_cop ht c.Tpos htT
theorem bigle {t m : ℕ} (ht : t.Prime) (htT : T < t) (hm : 0 < m) (hmT : m ≤ T) :
    Nat.Coprime t m := big_cop ht hm (by omega)

theorem ne_T {t : ℕ} (ht : t % 2 = 1) : t < T ∨ T < t := by have := c.Tev; omega

/-- A prime `t > T`, `t ≠ p`, is prime to `p^a T`. -/
theorem cop_paT {t : ℕ} (ht : t.Prime) (htp : t ≠ p) (htT : T < t) : Nat.Coprime t (p ^ a * T) :=
  Nat.Coprime.mul_right (Nat.Coprime.pow_right a ((Nat.coprime_primes ht c.hp).2 htp))
    (c.bigT ht htT)

/-- A prime `t > T`, `t ≠ q`, is prime to `q² T`. -/
theorem cop_qqT {t : ℕ} (ht : t.Prime) (htq : t ≠ q) (htT : T < t) :
    Nat.Coprime t (q * q * T) := by
  have h := (Nat.coprime_primes ht c.hq).2 htq
  exact Nat.Coprime.mul_right (Nat.Coprime.mul_right h h) (c.bigT ht htT)

theorem chkF (h : chk p (p ^ a) A T q r = true) : False :=
  chk_sound c.hqo c.hro c.q3 c.r3 c.hqr c.hpq c.hpr ⟨H, c.hN⟩ h

theorem okAP' (hpT : p < T) (hb : p ^ a < 8 * p ^ 8 * T ^ 11) :
    okAP0 p a (p ^ a) A T (Nat.factorial T) (oddDivs T) = true := by
  have h := okAP_of c.ha c.p3 c.hpo (by rw [← c.hT]; exact hpT) (by rw [← c.hT]; exact hb)
  rw [← c.hT] at h
  unfold okAP at h
  rw [← c.hA] at h
  exact h

/-! ### `p, q < T` -/

theorem pq_A2 : A / Nat.gcd A (q * q * T) ∣ r :=
  div_gcd_dvd c.Apos (by have := c.D1; rwa [show q * q * r * T = r * (q * q * T) by ring] at this)

theorem dvd_of_div_gcd_one {x K : ℕ} (h : x / Nat.gcd x K = 1) : x ∣ K := by
  have e := Nat.div_mul_cancel (Nat.gcd_dvd_left x K)
  rw [h, one_mul] at e
  rw [← e]
  exact Nat.gcd_dvd_right _ _

theorem pq_bound (hqT : q < T) : p ^ a < p * T ^ 6 := by
  have hT0 := c.Tpos
  have hB := B_le hqT
  have hqq : q * q * T ≤ T ^ 3 := by
    calc q * q * T ≤ T * T * T :=
          Nat.mul_le_mul_right T (Nat.mul_le_mul (le_of_lt hqT) (le_of_lt hqT))
      _ = T ^ 3 := by ring
  rcases (Nat.dvd_prime c.hr).1 c.pq_A2 with h1 | h1
  · have hAd : A ∣ q * q * T := c.dvd_of_div_gcd_one h1
    have h2 : A ≤ q * q * T :=
      Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos c.hq.pos c.hq.pos) hT0) hAd
    have h3 : T ^ 3 ≤ T ^ 6 := Nat.pow_le_pow_right hT0 (by norm_num)
    have h4 : T ^ 6 ≤ p * T ^ 6 := Nat.le_mul_of_pos_left _ (by have := c.p3; omega)
    have := c.Alt
    omega
  · have e := Nat.div_mul_cancel (Nat.gcd_dvd_left A (q * q * T))
    rw [h1] at e
    obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd A (q * q * T) := ⟨_, rfl⟩
    rw [← hg] at e
    have hg0 : 0 < g := by rw [hg]; exact Nat.gcd_pos_of_pos_left _ c.Apos
    have hgle : g ≤ q * q * T := by
      rw [hg]
      exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos c.hq.pos c.hq.pos) hT0) (Nat.gcd_dvd_right _ _)
    have hdv : p ^ a ∣ Nat.gcd (p ^ a) (r + 1) * ((q * q + q + 1) * H) :=
      Nat.dvd_gcd_mul_iff_dvd_mul.2 (by
        have := c.E1
        rwa [show (q * q + q + 1) * (r + 1) * H = (r + 1) * ((q * q + q + 1) * H) by ring] at this)
    have hdK : Nat.gcd (p ^ a) (r + 1) ∣ (p - 1) * (r * g) + 1 := by
      rw [show r * g = A from e, c.geom]
      exact (Nat.gcd_dvd_left _ _).trans (pow_dvd_pow p (Nat.le_succ a))
    have hp2 : 2 ≤ p - 1 := by have := c.p3; omega
    have hpg : 2 ≤ (p - 1) * g := le_trans (by norm_num) (Nat.mul_le_mul hp2 hg0)
    have hc1 := cong1 (Nat.gcd_dvd_right (p ^ a) (r + 1)) hdK (by rw [mul_one]; omega)
    rw [mul_one] at hc1
    have hdle := Nat.le_of_dvd (by omega) hc1
    have hd2 : Nat.gcd (p ^ a) (r + 1) < p * T ^ 3 := by
      have e1 : (p - 1) * g ≤ (p - 1) * T ^ 3 := Nat.mul_le_mul_left _ (le_trans hgle hqq)
      have e4 : (p - 1) * T ^ 3 < p * T ^ 3 :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      omega
    have hBH : (q * q + q + 1) * H < T ^ 3 := by
      calc (q * q + q + 1) * H < (q * q + q + 1) * T :=
            Nat.mul_lt_mul_of_pos_left c.HT (by omega)
        _ ≤ T * T * T := Nat.mul_le_mul_right T hB
        _ = T ^ 3 := by ring
    calc p ^ a ≤ Nat.gcd (p ^ a) (r + 1) * ((q * q + q + 1) * H) :=
          Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (pow_pos c.hp.pos a))
            (Nat.mul_pos (by omega) c.Hpos)) hdv
      _ ≤ Nat.gcd (p ^ a) (r + 1) * T ^ 3 := Nat.mul_le_mul_left _ (le_of_lt hBH)
      _ < p * T ^ 3 * T ^ 3 := Nat.mul_lt_mul_of_pos_right hd2 (by positivity)
      _ = p * T ^ 6 := by ring

theorem cfg_pq (hqT : q < T) (hok : okPQ p (p ^ a) A T = true) : False := by
  have hT18 := c.T18
  have hTe := c.Tev
  have h := allOdd_spec hok q c.q3 (by omega) (by have := c.hqo; omega)
  rcases (Nat.dvd_prime c.hr).1 c.pq_A2 with h1 | h1
  · have hAd : A ∣ q * q * T := c.dvd_of_div_gcd_one h1
    rw [h1, if_pos (show (1 == 1) = true from rfl), Bool.and_eq_true] at h
    rcases c.ne_T c.hro with hr | hr
    · exact c.chkF (allOdd_spec h.1 r c.r3 (by omega) (by have := c.hro; omega))
    · have hrA : ¬ r ∣ A := fun hra => by
        have h5 := Nat.Coprime.eq_one_of_dvd
          (Nat.Coprime.coprime_dvd_right hAd (c.cop_qqT c.hr c.hqr.symm hr)) hra
        have := c.r3
        omega
      have hrB : r ∣ q * q + q + 1 := by
        have h4 : r ∣ A * (q * q + q + 1) := (c.bigH c.hr hr).dvd_of_dvd_mul_right c.E3
        rcases (Nat.Prime.dvd_mul c.hr).1 h4 with h5 | h5
        · exact absurd h5 hrA
        · exact h5
      have hs : (q * q + q + 1) / Nat.gcd (q * q + q + 1) (p ^ a * T) = r :=
        strip c.hr.pos hrB
          (by have := c.D2; rwa [show p ^ a * r * T = r * (p ^ a * T) by ring] at this)
          (c.cop_paT c.hr c.hpr.symm hr) (by positivity)
      rw [hs] at h
      exact c.chkF h.2
  · rw [h1, if_neg (by simp only [beq_iff_eq]; have := c.r3; omega)] at h
    exact c.chkF h

/-! ### `q > T > r` (any `p`) -/

theorem qqA (hqT : T < q) (hrT : r < T) : q * q ∣ A := by
  have hH := c.bigH c.hq hqT
  have h1 : q * q ∣ A * (r + 1) := (Nat.Coprime.mul_left hH hH).dvd_of_dvd_mul_right c.E2
  have h := c.bigle c.hq hqT (by omega) (by omega : r + 1 ≤ T)
  exact (Nat.Coprime.mul_left h h).dvd_of_dvd_mul_right h1

theorem qb_struct (hqT : T < q) (hrT : r < T) : A / Nat.gcd A (Nat.factorial T) = q * q := by
  have hqF : Nat.Coprime q (Nat.factorial T) := (Nat.Prime.coprime_iff_not_dvd c.hq).2 (fun h => by
    have := (Nat.Prime.dvd_factorial c.hq).1 h
    omega)
  have hq0 : 0 < q := c.hq.pos
  refine strip (Nat.mul_pos hq0 hq0) (c.qqA hqT hrT) ?_ (Nat.Coprime.mul_left hqF hqF) c.Apos
  have h2 : r * T ∣ Nat.factorial T := by
    rw [← Nat.mul_factorial_pred (by have := c.Tpos; omega : T ≠ 0), mul_comm r T]
    exact Nat.mul_dvd_mul_left T (Nat.dvd_factorial c.hr.pos (by omega))
  exact c.D1.trans (by rw [mul_assoc (q * q)]; exact Nat.mul_dvd_mul_left (q * q) h2)

theorem cfg_qb (hqT : T < q) (hrT : r < T) (hok : okQb p (p ^ a) A T (Nat.factorial T) = true) :
    False := by
  unfold okQb at hok
  rw [c.qb_struct hqT hrT] at hok
  unfold okQb2 at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hok
  have hy := sqOK_sq hok.1
  rw [hy] at hok
  rcases hok.2 with h | h
  · exact h rfl
  · have := c.Tev
    have := c.T18
    exact c.chkF (allOdd_spec h r c.r3 (by omega) (by have := c.hro; omega))

theorem qb_bound (hqT : T < q) (hrT : r < T) : p ^ a < p * p * T ^ 6 := by
  obtain ⟨u, hu⟩ := c.qqA hqT hrT
  have hq0 := c.hq.pos
  have hT0 := c.Tpos
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; have := c.Apos; simp at hu; omega)
  have huT : u ∣ r * T := by
    have h := c.D1
    rw [hu, show q * q * r * T = q * q * (r * T) by ring] at h
    exact Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hq0 hq0) h
  have hule : u ≤ r * T := Nat.le_of_dvd (Nat.mul_pos c.hr.pos hT0) huT
  obtain ⟨X, hX⟩ : ∃ X, X = (p - 1) * u := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [hX]; exact Nat.mul_pos (by have := c.p3; omega) hu0
  have hK : p ^ (a + 1) = X * (q * q) + 1 := by rw [← c.geom, hu, hX]; ring
  have hdB : Nat.gcd (p ^ a) (q * q + q + 1) ≤ X * X :=
    res_a hX1 (Nat.gcd_dvd_right _ _)
      ((Nat.gcd_dvd_left _ _).trans (by rw [← hK]; exact pow_dvd_pow p (Nat.le_succ a)))
  have hpa : p ^ a ≤ Nat.gcd (p ^ a) (q * q + q + 1) * ((r + 1) * H) :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (pow_pos c.hp.pos a))
      (Nat.mul_pos (by omega) c.Hpos))
      (Nat.dvd_gcd_mul_iff_dvd_mul.2 (by have := c.E1; rwa [mul_assoc] at this))
  have hXle : X ≤ p * (T * T) := by
    rw [hX]
    calc (p - 1) * u ≤ p * (r * T) := Nat.mul_le_mul (Nat.sub_le p 1) hule
      _ ≤ p * (T * T) := Nat.mul_le_mul_left p (Nat.mul_le_mul_right T (le_of_lt hrT))
  have hCH : (r + 1) * H < T * T := by
    calc (r + 1) * H < (r + 1) * T := Nat.mul_lt_mul_of_pos_left c.HT (by omega)
      _ ≤ T * T := Nat.mul_le_mul_right T (by omega)
  calc p ^ a ≤ Nat.gcd (p ^ a) (q * q + q + 1) * ((r + 1) * H) := hpa
    _ ≤ X * X * ((r + 1) * H) := Nat.mul_le_mul_right _ hdB
    _ < X * X * (T * T) := Nat.mul_lt_mul_of_pos_left hCH (Nat.mul_pos hX1 hX1)
    _ ≤ p * (T * T) * (p * (T * T)) * (T * T) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hXle hXle)
    _ = p * p * T ^ 6 := by ring

end Ctx

/-! ### `p < T < q, r` -/

/-- `d ∣ r + 1` and `d ∣ Y r + 1` give `d ∣ Y - 1` (in `ℤ`). -/
theorem zcong {d r Y : ℕ} (hC : d ∣ r + 1) (hK : d ∣ Y * r + 1) : (d : ℤ) ∣ (Y : ℤ) - 1 := by
  have i1 := zdvd hC
  have i2 := zdvd hK
  push_cast at i1 i2
  exact dvd_eq (dvd_sub (Dvd.dvd.mul_left i1 (Y : ℤ)) i2) (by ring)

theorem h1_lem {d q r X α : ℕ} (hα : α ≤ 2) (hX : 2 ≤ X) (hB : d ∣ q * q + q + 1)
    (hC : d ∣ r + 1) (hK : d ∣ X * q ^ α * r + 1) : d ≤ X * X + X + 1 := by
  have h := zcong hC hK
  interval_cases α
  · have h' : d ∣ X - 1 := Int.natCast_dvd_natCast.1
      (dvd_eq h (by push_cast [Nat.cast_sub (by omega : 1 ≤ X)]; ring))
    have := Nat.le_of_dvd (by omega) h'
    omega
  · exact res_e hB (dvd_eq h (by push_cast; ring))
  · exact res_f hB (dvd_eq h (by push_cast; ring))

theorem h3_lem {d q r X α : ℕ} (hα : α ≤ 2) (hX : 2 ≤ X) (hq : 1 ≤ q) (hC : d ∣ r + 1)
    (hK : d ∣ X * q ^ α * r + 1) : d ≤ X * (q * q + q + 1) := by
  have h := zcong hC hK
  have hqa : 1 ≤ q ^ α := Nat.one_le_pow _ _ hq
  have h2 : 2 ≤ X * q ^ α := le_trans hX (Nat.le_mul_of_pos_right X hqa)
  have h' : d ∣ X * q ^ α - 1 := Int.natCast_dvd_natCast.1
    (dvd_eq h (by push_cast [Nat.cast_sub (by omega : 1 ≤ X * q ^ α)]; ring))
  have h3 := Nat.le_of_dvd (by omega) h'
  have h4 : q ^ α ≤ q * q + q + 1 := by
    have : q ^ α ≤ q ^ 2 := Nat.pow_le_pow_right hq hα
    rw [sq] at this
    omega
  have h5 := Nat.mul_le_mul_left X h4
  omega

theorem h2_lem {d q r X α c : ℕ} (hα : α ≤ 2) (hX : 1 ≤ X) (hc : 1 ≤ c) (hr : 1 ≤ r)
    (hB : d ∣ q * q + q + 1) (hK : d ∣ X * q ^ α * r + 1) (hrc : r + 1 = q ^ (2 - α) * c) :
    d ≤ 2 * (X * (c + 1) * (X * (c + 1))) := by
  have i := zdvd hK
  push_cast at i
  interval_cases α
  · norm_num at hrc
    have hr' : (r : ℤ) = (q : ℤ) ^ 2 * c - 1 := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hrc
      push_cast at this
      linarith
    exact res_g0 hX hc hB (dvd_eq i (by rw [hr']; ring))
  · norm_num at hrc
    have hr' : (r : ℤ) = (q : ℤ) * c - 1 := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hrc
      push_cast at this
      linarith
    exact res_g1 hX hc hB (dvd_eq i (by rw [hr']; ring))
  · norm_num at hrc
    have hX' : 1 ≤ X * (c - 1) := Nat.mul_pos hX (by omega)
    have hd : d ∣ X * (c - 1) * (q * q) + 1 := by
      have e : X * q ^ 2 * r + 1 = X * (c - 1) * (q * q) + 1 := by
        rw [show c - 1 = r by omega]
        ring
      rw [← e]
      exact hK
    have h := res_a hX' hB hd
    have h1 : X * (c - 1) ≤ X * (c + 1) := Nat.mul_le_mul_left X (by omega)
    have h2 := Nat.mul_le_mul h1 h1
    omega

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

theorem six_M : A / Nat.gcd A T ∣ q * q * r := div_gcd_dvd c.Apos c.D1

theorem sixA_rB (hrT : T < r) (hrA : r ∣ A) : ¬ r ∣ q * q + q + 1 := by
  intro hrB
  have h2 : A * (q * q + q + 1) ∣ p ^ a * (q * q) * r * T := ⟨(r + 1) * H, by rw [c.hN]; ring⟩
  have h3 : r * r ∣ r * (p ^ a * (q * q) * T) := by
    have := (Nat.mul_dvd_mul hrA hrB).trans h2
    rwa [show p ^ a * (q * q) * r * T = r * (p ^ a * (q * q) * T) by ring] at this
  have h4 : r ∣ p ^ a * (q * q) * T := Nat.dvd_of_mul_dvd_mul_left c.hr.pos h3
  have hrq := (Nat.coprime_primes c.hr c.hq).2 c.hqr.symm
  have hc : Nat.Coprime r (p ^ a * (q * q) * T) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right a ((Nat.coprime_primes c.hr c.hp).2 c.hpr.symm))
      (Nat.Coprime.mul_right hrq hrq)) (c.bigT c.hr hrT)
  have := Nat.Coprime.eq_one_of_dvd hc h4
  have := c.r3
  omega

theorem sixA_BpT (hrT : T < r) (hrA : r ∣ A) : q * q + q + 1 ∣ p ^ a * T := by
  have hc : Nat.Coprime (q * q + q + 1) r :=
    ((Nat.Prime.coprime_iff_not_dvd c.hr).2 (c.sixA_rB hrT hrA)).symm
  have h := c.D2
  rw [show p ^ a * r * T = r * (p ^ a * T) by ring] at h
  exact hc.dvd_of_dvd_mul_left h

theorem q3_ndvd (hqT : T < q) : ¬ q * q * q ∣ A * (r + 1) := by
  intro h
  have h2 : A * (r + 1) ∣ p ^ a * (q * q) * r * T := ⟨(q * q + q + 1) * H, by rw [c.hN]; ring⟩
  have h3 : q * q * q ∣ q * q * (p ^ a * r * T) := by
    have := h.trans h2
    rwa [show p ^ a * (q * q) * r * T = q * q * (p ^ a * r * T) by ring] at this
  have h4 : q ∣ p ^ a * r * T := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos c.hq.pos c.hq.pos) h3
  have hc : Nat.Coprime q (p ^ a * r * T) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right a ((Nat.coprime_primes c.hq c.hp).2 c.hpq.symm))
      ((Nat.coprime_primes c.hq c.hr).2 c.hqr)) (c.bigT c.hq hqT)
  have := Nat.Coprime.eq_one_of_dvd hc h4
  have := c.q3
  omega

/-- With `A = W r q^α`: `r + 1 = q^(2 - α) e` with `e ∣ p^a T`. -/
theorem sixA_C (hqT : T < q) {W α : ℕ} (hWT : W ∣ T) (hα : α ≤ 2) (hA : A = W * (r * q ^ α)) :
    ∃ e, r + 1 = q ^ (2 - α) * e ∧ e ∣ p ^ a * T := by
  have hQQ : q ^ α * q ^ (2 - α) = q * q := by
    rw [← pow_add, show α + (2 - α) = 2 by omega, sq]
  have hA' : A = q ^ α * (W * r) := by rw [hA]; ring
  have hqW : Nat.Coprime q (W * r) :=
    Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_right hWT (c.bigT c.hq hqT))
      ((Nat.coprime_primes c.hq c.hr).2 c.hqr)
  have hH := c.bigH c.hq hqT
  have h1 : q * q ∣ A * (r + 1) := (Nat.Coprime.mul_left hH hH).dvd_of_dvd_mul_right c.E2
  have h2 : q ^ (2 - α) ∣ W * r * (r + 1) := by
    rw [← hQQ, hA', mul_assoc] at h1
    exact Nat.dvd_of_mul_dvd_mul_left (pow_pos c.hq.pos α) h1
  obtain ⟨e, he⟩ := (Nat.Coprime.pow_left _ hqW).dvd_of_dvd_mul_left h2
  refine ⟨e, he, ?_⟩
  have hqe : ¬ q ∣ e := by
    rintro ⟨f, rfl⟩
    apply c.q3_ndvd hqT
    refine ⟨W * r * f, ?_⟩
    rw [he, hA']
    calc q ^ α * (W * r) * (q ^ (2 - α) * (q * f))
        = (q ^ α * q ^ (2 - α)) * q * (W * r * f) := by ring
      _ = q * q * q * (W * r * f) := by rw [hQQ]
  have h4 : r + 1 ∣ q ^ (2 - α) * (q ^ α * (p ^ a * T)) :=
    c.D3.trans (dvd_of_eq (by rw [← hQQ]; ring))
  rw [he] at h4
  have h5 : e ∣ q ^ α * (p ^ a * T) := Nat.dvd_of_mul_dvd_mul_left (pow_pos c.hq.pos _) h4
  exact (Nat.Coprime.pow_right α
    ((Nat.Prime.coprime_iff_not_dvd c.hq).2 hqe).symm).dvd_of_dvd_mul_left h5

theorem sixA_bound (hqT : T < q) {W α : ℕ} (hWT : W ∣ T) (hα : α ≤ 2)
    (hA : A = W * (r * q ^ α)) (hBd : q * q + q + 1 ∣ p ^ a * T) :
    p ^ a < 8 * p ^ 8 * T ^ 11 := by
  obtain ⟨e, he, hed⟩ := c.sixA_C hqT hWT hα hA
  have hT0 := c.Tpos
  have hW0 : 0 < W := Nat.pos_of_ne_zero (by rintro rfl; have := c.Apos; simp at hA; omega)
  have hX : 2 ≤ (p - 1) * W :=
    le_trans (by norm_num) (Nat.mul_le_mul (by have := c.p3; omega : 2 ≤ p - 1) hW0)
  have hK : p ^ (a + 1) = (p - 1) * W * q ^ α * r + 1 := by rw [← c.geom, hA]; ring
  have he1 : 1 ≤ e := Nat.pos_of_ne_zero (by rintro rfl; simp at he)
  have hXT : (p - 1) * W + T ≤ p * T := by
    have h1 := Nat.mul_le_mul_left (p - 1) (Nat.le_of_dvd hT0 hWT)
    have h2 : (p - 1) * T = p * T - T := by rw [Nat.sub_mul, one_mul]
    have h3 : T ≤ p * T := Nat.le_mul_of_pos_left T c.hp.pos
    omega
  have key := core6A (P := p) (a := a) (B := q * q + q + 1) (C := r + 1) (H := H) (T := T)
    (X := (p - 1) * W) (R := (p - 1) * W * ((p - 1) * W) + (p - 1) * W + 1) (c := e)
    c.hp hT0 (by omega) c.E1 c.HT c.Hpos (by positivity) (by omega) hBd hed
    (Dvd.intro_left _ he.symm)
    (fun d h1 h2 h3 => h1_lem hα hX h1 h2 (by rw [← hK]; exact h3))
    (fun d h1 h3 => h2_lem hα (by omega) he1 (by have := c.r3; omega) h1
      (by rw [← hK]; exact h3) he)
    (fun d h2 h3 => h3_lem hα hX c.hq.pos h2 (by rw [← hK]; exact h3))
  exact lt_of_lt_of_le key (poly6A (by have := c.p3; omega) (by omega) hXT)

theorem B_split (hBd : q * q + q + 1 ∣ p ^ a * T) :
    ∃ i, i ≤ a ∧ ∃ Wq ∈ oddDivs T, q * q + q + 1 = p ^ i * Wq := by
  obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_right (q * q + q + 1) (p ^ a))
  refine ⟨i, hi, (q * q + q + 1) / Nat.gcd (q * q + q + 1) (p ^ a), ?_, ?_⟩
  · apply mem_oddDivs c.Tpos
    · exact div_gcd_dvd (by positivity) (by rw [mul_comm T]; exact hBd)
    · exact odd_of_dvd_odd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) c.Bodd
  · rw [← he, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

theorem six_AB (hqT : T < q) {M : ℕ} (hBd : q * q + q + 1 ∣ p ^ a * T) (hqM : q ∣ M)
    (hMpos : 0 < M) (hy : ok6Ay p (p ^ a) A T M q = true → False)
    (hB : ok6AB p (p ^ a) A T M (oddDivs T) 1 (a + 1) = true) : False := by
  obtain ⟨i, hi, Wq, hWq, hBe⟩ := c.B_split hBd
  have h := ok6AB_spec hB i (by omega) Wq hWq
  rw [one_mul, ← hBe] at h
  unfold ok6Ab at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
  rcases h with (h | h) | h
  · have : T * T < q * q := Nat.mul_self_lt_mul_self hqT
    omega
  · have hq1 : q ∣ Nat.gcd (q * q + q + 1 - 1) M :=
      Nat.dvd_gcd ⟨q + 1, by rw [Nat.add_sub_cancel]; ring⟩ hqM
    have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hMpos) hq1
    omega
  · have hy' := sqOK_eq h.1 (k := q) (by omega)
      (by have e : (q + 1) * (q + 1) = q * q + q + 1 + q := by ring
          have := c.q3
          omega)
    rw [hy'] at h
    exact hy h.2

theorem cfg_6A (hqT : T < q) {W α : ℕ} (hWT : W ∣ T) (hα : α ≤ 2)
    (hA : A = W * (r * q ^ α)) (hBd : q * q + q + 1 ∣ p ^ a * T)
    (hok : ok6 p a (p ^ a) A T (r * q ^ α) (oddDivs T) = true) : False := by
  obtain ⟨h0, hB, -⟩ := ok6_parts hok
  have hq0 := c.hq.pos
  obtain ⟨e, he, -⟩ := c.sixA_C hqT hWT hα hA
  interval_cases α
  · norm_num at he
    have hs : (r * q ^ 0 + 1) / Nat.gcd (r * q ^ 0 + 1) (p ^ a * T) = q * q := by
      rw [pow_zero, mul_one]
      refine strip (Nat.mul_pos hq0 hq0) ⟨e, by rw [he]; ring⟩ ?_ ?_ (by omega)
      · exact c.D3.trans (dvd_of_eq (by ring))
      · have h := c.cop_paT c.hq c.hpq.symm hqT
        exact Nat.Coprime.mul_left h h
    rw [hs] at h0
    unfold ok6A0 at h0
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h0
    have hy := sqOK_sq h0.1
    rw [hy] at h0
    rcases h0.2 with h | h
    · exact h rfl
    · exact c.chkF (by rwa [pow_zero, mul_one] at h)
  · refine c.six_AB hqT hBd ⟨r, by ring⟩ (Nat.mul_pos c.hr.pos (pow_pos hq0 1))
      (fun hy => ?_) hB
    unfold ok6Ay at hy
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hy
    rcases hy.1 with h | h
    · exact h (Nat.mod_eq_zero_of_dvd ⟨r, by ring⟩)
    · rw [show r * q ^ 1 / q = r by rw [pow_one]; exact Nat.mul_div_cancel r hq0] at h
      exact c.chkF h
  · refine c.six_AB hqT hBd ⟨r * q, by ring⟩ (Nat.mul_pos c.hr.pos (pow_pos hq0 2))
      (fun hy => ?_) hB
    unfold ok6Ay at hy
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hy
    rcases hy.2 with h | h
    · exact h (Nat.mod_eq_zero_of_dvd ⟨r, by ring⟩)
    · rw [show r * q ^ 2 / (q * q) = r by
        rw [sq]; exact Nat.mul_div_cancel r (Nat.mul_pos hq0 hq0)] at h
      exact c.chkF h

theorem sixB_struct (hrT : T < r) (hrA : ¬ r ∣ A) : r ∣ q * q + q + 1 ∧ A ∣ q * q * T := by
  constructor
  · have h := (c.bigH c.hr hrT).dvd_of_dvd_mul_right c.E3
    rcases (Nat.Prime.dvd_mul c.hr).1 h with h | h
    · exact absurd h hrA
    · exact h
  · have hc : Nat.Coprime A r := ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrA).symm
    have h := c.D1
    rw [show q * q * r * T = r * (q * q * T) by ring] at h
    exact hc.dvd_of_dvd_mul_left h

theorem sixB_bound {W α : ℕ} (hWT : W ∣ T) (hα1 : 1 ≤ α)
    (hα : α ≤ 2) (hA : A = W * q ^ α) (hrB : r ∣ q * q + q + 1) :
    p ^ a < 8 * p ^ 8 * T ^ 11 := by
  obtain ⟨B1, hB1⟩ := hrB
  have hT0 := c.Tpos
  have hW0 : 0 < W := Nat.pos_of_ne_zero (by rintro rfl; have := c.Apos; simp at hA; omega)
  obtain ⟨X, hXd⟩ : ∃ X, X = (p - 1) * W := ⟨_, rfl⟩
  have hX : 1 ≤ X := by rw [hXd]; exact Nat.mul_pos (by have := c.p3; omega) hW0
  have hK : p ^ (a + 1) = X * q ^ α + 1 := by rw [← c.geom, hA, hXd]; ring
  have hB1d : B1 ∣ p ^ a * T := by
    have h := c.D2
    rw [hB1, show p ^ a * r * T = r * (p ^ a * T) by ring] at h
    exact Nat.dvd_of_mul_dvd_mul_left c.hr.pos h
  have hd1 : ∀ d, d ∣ q * q + q + 1 → d ∣ p ^ (a + 1) → d ≤ X * X := by
    intro d h1 h2
    rw [hK] at h2
    interval_cases α
    · have h := res_d (Y := 1) hX le_rfl h1 (by rwa [pow_one] at h2)
      rw [mul_one] at h
      have : X ≤ X * X := Nat.le_mul_of_pos_left X hX
      omega
    · exact res_a hX h1 (by rwa [sq] at h2)
  have hB1le : B1 ≤ X * X * T := by
    have h1 := le_gcd_mul hT0 (pow_pos c.hp.pos a) hB1d
    have h2 : Nat.gcd B1 (p ^ a) ≤ X * X :=
      hd1 _ ((Nat.gcd_dvd_left _ _).trans (Dvd.intro_left r hB1.symm))
        ((Nat.gcd_dvd_right _ _).trans (pow_dvd_pow p (Nat.le_succ a)))
    exact le_trans h1 (Nat.mul_le_mul_right T h2)
  have hG : B1 * (r + 1) = q * q + q + (1 + B1) := by
    rw [mul_add, mul_one, mul_comm B1 r, ← hB1]
    ring
  have hd2 : ∀ d, d ∣ B1 * (r + 1) → d ∣ p ^ (a + 1) →
      d ≤ X * X * ((1 + B1) * (1 + B1)) + X := by
    intro d h1 h2
    rw [hG] at h1
    rw [hK] at h2
    have hY : X * X * (1 + B1) ≤ X * X * ((1 + B1) * (1 + B1)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    interval_cases α
    · have h := res_d hX (by omega) h1 (by rwa [pow_one] at h2)
      omega
    · have h := res_c hX (Nat.mul_pos hX (by omega)) h1 (by rwa [sq] at h2)
      have h3 : (X * (1 + B1) - 1) * (X * (1 + B1) - 1) ≤ X * (1 + B1) * (X * (1 + B1)) :=
        Nat.mul_le_mul (Nat.sub_le _ 1) (Nat.sub_le _ 1)
      have e : X * (1 + B1) * (X * (1 + B1)) = X * X * ((1 + B1) * (1 + B1)) := by ring
      omega
  have hpa : p ^ a ∣ B1 * (r + 1) * H := by
    have h := c.E1
    rw [hB1, show r * B1 * (r + 1) * H = r * (B1 * (r + 1) * H) by ring] at h
    exact (Nat.Coprime.pow_left a ((Nat.coprime_primes c.hp c.hr).2 c.hpr)).dvd_of_dvd_mul_left h
  have hpa2 : p ^ a ≤ Nat.gcd (p ^ a) (B1 * (r + 1)) * H :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (pow_pos c.hp.pos a)) c.Hpos)
      (Nat.dvd_gcd_mul_iff_dvd_mul.2 hpa)
  have hg := hd2 _ (Nat.gcd_dvd_right _ _)
    ((Nat.gcd_dvd_left _ _).trans (pow_dvd_pow p (Nat.le_succ a)))
  have hXT : X + T ≤ p * T := by
    have h1 := Nat.mul_le_mul_left (p - 1) (Nat.le_of_dvd hT0 hWT)
    have h2 : (p - 1) * T = p * T - T := by rw [Nat.sub_mul, one_mul]
    have h3 : T ≤ p * T := Nat.le_mul_of_pos_left T c.hp.pos
    omega
  calc p ^ a ≤ Nat.gcd (p ^ a) (B1 * (r + 1)) * H := hpa2
    _ ≤ (X * X * ((1 + B1) * (1 + B1)) + X) * H := Nat.mul_le_mul_right H hg
    _ < (X * X * ((1 + B1) * (1 + B1)) + X) * T := Nat.mul_lt_mul_of_pos_left c.HT (by omega)
    _ ≤ 8 * p ^ 8 * T ^ 11 := poly6B (by have := c.p3; omega) (by omega) hXT (by omega)

theorem cfg_6B (hrT : T < r) {α : ℕ} (hα1 : 1 ≤ α) (hα : α ≤ 2) (hrB : r ∣ q * q + q + 1)
    (hok : ok6 p a (p ^ a) A T (q ^ α) (oddDivs T) = true) : False := by
  obtain ⟨-, -, h⟩ := ok6_parts hok
  have hs : (q * q + q + 1) / Nat.gcd (q * q + q + 1) (p ^ a * T) = r :=
    strip c.hr.pos hrB
      (by have := c.D2; rwa [show p ^ a * r * T = r * (p ^ a * T) by ring] at this)
      (c.cop_paT c.hr c.hpr.symm hrT) (by positivity)
  unfold ok6B ok6Bq at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  interval_cases α
  · rw [pow_one, hs] at h
    exact c.chkF h.1.1
  · rw [sq] at h
    have hy := sqOK_sq h.1.2
    rw [hy, hs] at h
    rcases h.2 with h2 | h2
    · exact h2 rfl
    · exact c.chkF h2

theorem cfg_six (hpT : p < T) (hqT : T < q) (hrT : T < r) : False := by
  obtain ⟨W, hW⟩ : ∃ W, W = Nat.gcd A T := ⟨_, rfl⟩
  have hWT : W ∣ T := by rw [hW]; exact Nat.gcd_dvd_right A T
  have hAW : A = W * (A / W) := by rw [hW]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left A T)).symm
  have hMd : A / W ∣ q * q * r := by rw [hW]; exact c.six_M
  by_cases hrA : r ∣ A
  · have hBd := c.sixA_BpT hrT hrA
    have hrM : r ∣ A / W := by
      have h := hrA
      rw [hAW] at h
      exact (Nat.Coprime.coprime_dvd_right hWT (c.bigT c.hr hrT)).dvd_of_dvd_mul_left h
    obtain ⟨M', hM'⟩ := hrM
    have hM'q : M' ∣ q ^ 2 := by
      have h := hMd
      rw [hM', show q * q * r = r * q ^ 2 by ring] at h
      exact Nat.dvd_of_mul_dvd_mul_left c.hr.pos h
    obtain ⟨α, hα, hαe⟩ := (Nat.dvd_prime_pow c.hq).1 hM'q
    have hM : A / W = r * q ^ α := by rw [hM', hαe]
    have hA : A = W * (r * q ^ α) := by rw [← hM]; exact hAW
    have hb := c.sixA_bound hqT hWT hα hA hBd
    obtain ⟨-, -, -, h6⟩ := okAP0_parts (c.okAP' hpT hb)
    rw [← hW, hM] at h6
    exact c.cfg_6A hqT hWT hα hA hBd h6
  · obtain ⟨hrB, hAq⟩ := c.sixB_struct hrT hrA
    have hMq : A / W ∣ q ^ 2 := by
      rw [hW]
      exact div_gcd_dvd c.Apos (by rwa [← sq] at hAq)
    obtain ⟨α, hα, hM⟩ := (Nat.dvd_prime_pow c.hq).1 hMq
    have hA : A = W * q ^ α := by rw [← hM]; exact hAW
    rcases Nat.eq_zero_or_pos α with h0 | h0
    · subst h0
      have hAT : A ∣ T := by rw [hA, pow_zero, mul_one]; exact hWT
      have hb : p ^ a < 8 * p ^ 8 * T ^ 11 :=
        lt_of_lt_of_le (lt_of_lt_of_le c.Alt (Nat.le_of_dvd c.Tpos hAT))
          (T_le8 c.hp.pos c.Tpos)
      obtain ⟨h1, -, -, -⟩ := okAP0_parts (c.okAP' hpT hb)
      exact h1 (Nat.mod_eq_zero_of_dvd hAT)
    · have hb := c.sixB_bound hWT h0 hα hA hrB
      obtain ⟨-, -, -, h6⟩ := okAP0_parts (c.okAP' hpT hb)
      rw [← hW, hM] at h6
      exact c.cfg_6B hrT h0 hα hrB h6

end Ctx

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

/-! ### `p > T` -/

theorem cfg_bss (hpT : T < p) (hqT : q < T) (hrT : r < T) : False := by
  have h1 : p ^ a ∣ q * q + q + 1 := by
    have hcop : Nat.Coprime (p ^ a) ((r + 1) * H) := Nat.Coprime.pow_left a
      (Nat.Coprime.mul_right (c.bigle c.hp hpT (by omega) (by omega)) (c.bigH c.hp hpT))
    have h := c.E1
    rw [mul_assoc] at h
    exact hcop.dvd_of_dvd_mul_right h
  have h2 := Nat.le_of_dvd (by positivity) h1
  have h3 := B_le hqT
  have h4 : p * p ≤ p ^ a := by rw [← sq]; exact Nat.pow_le_pow_right c.hp.pos c.ha
  have h5 : T * T < p * p := Nat.mul_self_lt_mul_self hpT
  omega

theorem cfg_bsb (hpT : T < p) (hqT : q < T) (hrT : T < r) : False := by
  have hT0 := c.Tpos
  have hp0 := c.hp.pos
  have hpBC : p ^ a ∣ (q * q + q + 1) * (r + 1) :=
    (Nat.Coprime.pow_left a (c.bigH c.hp hpT)).dvd_of_dvd_mul_right c.E1
  have hB := B_le hqT
  have hTp : T * T < p * p := Nat.mul_self_lt_mul_self hpT
  have hpp : p * p ≤ p ^ a := by rw [← sq]; exact Nat.pow_le_pow_right hp0 c.ha
  have hppB : ¬ p * p ∣ q * q + q + 1 := fun h => by
    have := Nat.le_of_dvd (by positivity) h
    omega
  have hrB : ¬ r ∣ q * q + q + 1 := by
    intro hrB
    have hrle := Nat.le_of_dvd (by positivity) hrB
    by_cases hpB : p ∣ q * q + q + 1
    · have h1 : p * r ∣ q * q + q + 1 :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes c.hp c.hr).2 c.hpr) hpB hrB
      have h2 := Nat.le_of_dvd (by positivity) h1
      have h3 : T * T < p * r := Nat.mul_lt_mul'' hpT hrT
      omega
    · have hcop : Nat.Coprime (p ^ a) (q * q + q + 1) :=
        Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hpB)
      have h1 := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left hpBC)
      have h4 : (T + 1) * (T + 1) ≤ p * p := Nat.mul_le_mul hpT hpT
      have e : (T + 1) * (T + 1) = T * T + 2 * T + 1 := by ring
      omega
  have hrA : r ∣ A := by
    have h := (c.bigH c.hr hrT).dvd_of_dvd_mul_right c.E3
    rcases (Nat.Prime.dvd_mul c.hr).1 h with h | h
    · exact h
    · exact absurd h hrB
  obtain ⟨A1, hA1⟩ := hrA
  have hA10 : 0 < A1 := Nat.pos_of_ne_zero (by rintro rfl; have := c.Apos; simp at hA1; omega)
  have hA1d : A1 ∣ q * q * T := by
    have h := c.D1
    rw [hA1, show q * q * r * T = r * (q * q * T) by ring] at h
    exact Nat.dvd_of_mul_dvd_mul_left c.hr.pos h
  by_cases hpB : p ∣ q * q + q + 1
  · obtain ⟨B1, hB1⟩ := hpB
    have hcB1 : Nat.Coprime p B1 := (Nat.Prime.coprime_iff_not_dvd c.hp).2 (fun ⟨e, he⟩ =>
      hppB ⟨e, by rw [hB1, he]; ring⟩)
    have hBd : q * q + q + 1 ∣ p ^ a * T := by
      have hc : Nat.Coprime (q * q + q + 1) r :=
        ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrB).symm
      have h := c.D2
      rw [show p ^ a * r * T = r * (p ^ a * T) by ring] at h
      exact hc.dvd_of_dvd_mul_left h
    obtain ⟨k, hk⟩ : ∃ k, a = k + 1 := ⟨a - 1, by have := c.ha; omega⟩
    have hB1T : B1 ∣ T := by
      rw [hB1, hk, pow_succ, mul_comm (p ^ k) p, mul_assoc] at hBd
      exact (Nat.Coprime.pow_right k hcB1.symm).dvd_of_dvd_mul_left
        (Nat.dvd_of_mul_dvd_mul_left hp0 hBd)
    have hs : (q * q + q + 1) / Nat.gcd (q * q + q + 1) T = p :=
      strip hp0 ⟨B1, hB1⟩ (by rw [hB1]; exact Nat.mul_dvd_mul_left p hB1T) (c.bigT c.hp hpT)
        (by positivity)
    have ha4 : a ≤ 4 := by
      have h1 : p ^ k ∣ r + 1 := by
        have h := hpBC
        rw [hB1, hk, pow_succ, mul_comm (p ^ k) p, mul_assoc] at h
        exact (Nat.Coprime.pow_left k hcB1).dvd_of_dvd_mul_left
          (Nat.dvd_of_mul_dvd_mul_left hp0 h)
      have h2 : p ^ k ∣ (p - 1) * (r * A1) + 1 := by
        rw [← hA1, c.geom]
        exact pow_dvd_pow p (by omega)
      have hpA : 2 ≤ (p - 1) * A1 :=
        le_trans (by norm_num) (Nat.mul_le_mul (by have := c.p3; omega : 2 ≤ p - 1) hA10)
      have h3 := cong1 h1 h2 (by rw [mul_one]; omega)
      rw [mul_one] at h3
      have h5 := Nat.le_of_dvd (by omega) h3
      have h6 : A1 ≤ q * q * T :=
        Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos c.hq.pos c.hq.pos) hT0) hA1d
      have h7 : q * q * T < T * T * T :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_self_lt_mul_self hqT) hT0
      have h8 : (p - 1) * A1 < p * (T * T * T) := by
        calc (p - 1) * A1 ≤ (p - 1) * (q * q * T) := Nat.mul_le_mul_left _ h6
          _ ≤ (p - 1) * (T * T * T) := Nat.mul_le_mul_left _ (le_of_lt h7)
          _ < p * (T * T * T) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      have h9 : p * (T * T * T) < p ^ 4 := by
        have : T * T * T < p * p * p := Nat.mul_lt_mul'' (Nat.mul_self_lt_mul_self hpT) hpT
        calc p * (T * T * T) < p * (p * p * p) := Nat.mul_lt_mul_of_pos_left this hp0
          _ = p ^ 4 := by ring
      by_contra hc
      have : p ^ 4 ≤ p ^ k := Nat.pow_le_pow_right hp0 (by omega)
      omega
    have hsr := srchB
    simp only [Bool.and_eq_true] at hsr
    have hb : okBsb a = true := by
      rcases (by have := c.ha; omega : a = 2 ∨ a = 3 ∨ a = 4) with h | h | h <;> rw [h]
      · exact hsr.1.1.2
      · exact hsr.1.2
      · exact hsr.2
    unfold okBsb at hb
    have h := allOdd_spec hb q c.q3 (by have := c.hT; omega) (by have := c.hqo; omega)
    rw [← c.hT, hs] at h
    unfold okBsb1 at h
    rw [← c.hA] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · omega
    · have hs2 : A / Nat.gcd A (q * q * T) = r :=
        strip c.hr.pos ⟨A1, hA1⟩
          (by have := c.D1; rwa [show q * q * r * T = r * (q * q * T) by ring] at this)
          (c.cop_qqT c.hr c.hqr.symm hrT) c.Apos
      rw [hs2] at h
      exact c.chkF h
  · have hcop : Nat.Coprime (p ^ a) (q * q + q + 1) :=
      Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd c.hp).2 hpB)
    obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_left hpBC
    have hrA' : r ≤ A := by rw [hA1]; exact Nat.le_mul_of_pos_right r hA10
    have hAup := c.Aup
    have hodd := c.paodd
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk
    rcases (by omega : k = 1 ∨ 2 ≤ k) with h | h
    · subst h
      rw [mul_one] at hk
      have := c.hro
      omega
    · have := Nat.mul_le_mul_left (p ^ a) h
      have := c.r3
      omega

theorem cfg_bbs (hpT : T < p) (hqT : T < q) (hrT : r < T) : False := by
  have hT0 := c.Tpos
  have hp0 := c.hp.pos
  have hq0 := c.hq.pos
  have hpB : p ^ a ∣ q * q + q + 1 := by
    have hcop : Nat.Coprime (p ^ a) ((r + 1) * H) := Nat.Coprime.pow_left a
      (Nat.Coprime.mul_right (c.bigle c.hp hpT (by omega) (by omega)) (c.bigH c.hp hpT))
    have h := c.E1
    rw [mul_assoc] at h
    exact hcop.dvd_of_dvd_mul_right h
  obtain ⟨u2, hu2⟩ := hpB
  obtain ⟨u1, hu1⟩ := c.qqA hqT hrT
  have hrT' : r * T < T * T := Nat.mul_lt_mul_of_pos_right hrT hT0
  have hu1d : u1 ∣ r * T := by
    have h := c.D1
    rw [hu1, show q * q * r * T = q * q * (r * T) by ring] at h
    exact Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hq0 hq0) h
  have hu2d : u2 ∣ r * T := by
    have h := c.D2
    rw [hu2, mul_assoc] at h
    exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp0 a) h
  have hu1le : u1 < T * T :=
    lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos c.hr.pos hT0) hu1d) hrT'
  have hu2le : u2 < T * T :=
    lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos c.hr.pos hT0) hu2d) hrT'
  have hK : p * p ^ a = (p - 1) * u1 * (q * q) + 1 := by
    rw [← pow_succ', ← c.geom, hu1]
    ring
  have zh1 : ((q * q + q + 1 : ℕ) : ℤ) = ((p ^ a * u2 : ℕ) : ℤ) := by rw [hu2]
  have zh2 : ((p * p ^ a : ℕ) : ℤ) = (((p - 1) * u1 * (q * q) + 1 : ℕ) : ℤ) := by rw [hK]
  push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at zh1 zh2
  have CC1 : p ^ a ∣ q + (p - 1) * u1 := by
    have e : ((q + (p - 1) * u1 : ℕ) : ℤ) =
        ((p ^ a : ℕ) : ℤ) * (q * p - (p - 1) * u1 * (q - 1) * u2) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
      linear_combination (-(q : ℤ)) * zh2 + (-(((p : ℤ) - 1) * u1) * ((q : ℤ) - 1)) * zh1
    exact Int.natCast_dvd_natCast.1 (Dvd.intro _ e.symm)
  have CC2 : q * q ∣ (q - 1) * u2 + p := by
    have e : (((q - 1) * u2 + p : ℕ) : ℤ) =
        ((q * q : ℕ) : ℤ) * (p * q - (q - 1) * u2 * (p - 1) * u1) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
      linear_combination (-(p : ℤ) * ((q : ℤ) - 1)) * zh1 + (-((q : ℤ) - 1) * u2) * zh2
    exact Int.natCast_dvd_natCast.1 (Dvd.intro _ e.symm)
  have hA1 : p ^ a ≤ q + (p - 1) * u1 := Nat.le_of_dvd (by omega) CC1
  have hA2 : q * q ≤ (q - 1) * u2 + p := Nat.le_of_dvd (by omega) CC2
  have hTT0 : 0 < T * T := Nat.mul_pos hT0 hT0
  have hpq2 : p < T * T ∧ q < T * T := by
    rcases lt_or_gt_of_ne c.hpq with h | h
    · have e1 : (q - 1) * u2 + p ≤ (q - 1) * (u2 + 1) := by rw [mul_add, mul_one]; omega
      have e2 : (q - 1) * (u2 + 1) ≤ (q - 1) * (T * T) := Nat.mul_le_mul_left _ (by omega)
      have e3 : (q - 1) * (T * T) < q * (T * T) := Nat.mul_lt_mul_of_pos_right (by omega) hTT0
      have e4 : q * q < q * (T * T) := by omega
      have e5 := Nat.lt_of_mul_lt_mul_left e4
      omega
    · have hpp : p * p ≤ p ^ a := by rw [← sq]; exact Nat.pow_le_pow_right hp0 c.ha
      have e1 : q + (p - 1) * u1 ≤ (p - 1) * (u1 + 1) := by rw [mul_add, mul_one]; omega
      have e2 : (p - 1) * (u1 + 1) ≤ (p - 1) * (T * T) := Nat.mul_le_mul_left _ (by omega)
      have e3 : (p - 1) * (T * T) < p * (T * T) := Nat.mul_lt_mul_of_pos_right (by omega) hTT0
      have e4 : p * p < p * (T * T) := by omega
      have e5 := Nat.lt_of_mul_lt_mul_left e4
      omega
  have ha3 : a ≤ 3 := by
    by_contra hc
    have h1 : p ^ 4 ≤ p ^ a := Nat.pow_le_pow_right hp0 (by omega)
    have h2 : (T + 1) * (T + 1) ≤ p * p := Nat.mul_le_mul hpT hpT
    have h4 := Nat.mul_le_mul h2 h2
    have h3 : p ^ 4 = p * p * (p * p) := by ring
    have h5 : (p - 1) * u1 ≤ p * (T * T) := Nat.mul_le_mul (Nat.sub_le p 1) (le_of_lt hu1le)
    have h6 : p * (T * T) < T * T * (T * T) := Nat.mul_lt_mul_of_pos_right hpq2.1 hTT0
    have h7 : T * T + T * T * (T * T) < (T + 1) * (T + 1) * ((T + 1) * (T + 1)) := by
      ring_nf
      omega
    omega
  have hsr := srchB
  simp only [Bool.and_eq_true] at hsr
  have hb : okBbs a = true := by
    rcases (by have := c.ha; omega : a = 2 ∨ a = 3) with h | h <;> rw [h]
    · exact hsr.1.1.1.1
    · exact hsr.1.1.1.2
  unfold okBbs at hb
  have hTT : T * T % 2 = 0 := by rw [Nat.mul_mod, c.Tev]
  have h := allOdd_spec hb p (by rw [← c.hT]; omega) (by rw [← c.hT]; omega)
    (by rw [← c.hT]; have := c.Tev; have := c.hpo; omega)
  rw [← c.hT, ← c.hA] at h
  exact c.cfg_qb hqT hrT h

theorem cfg_bbb (hpT : T < p) (hqT : T < q) (hrT : T < r) : False := by
  have g1 : p ^ a ∣ A * (q * q + q + 1) * (r + 1) := by
    have h := (Nat.Coprime.pow_left a (c.bigH c.hp hpT)).dvd_of_dvd_mul_right c.E1
    exact h.trans ⟨A, by ring⟩
  have g2 : q * q ∣ A * (q * q + q + 1) * (r + 1) := by
    have hH := c.bigH c.hq hqT
    have h := (Nat.Coprime.mul_left hH hH).dvd_of_dvd_mul_right c.E2
    exact h.trans ⟨q * q + q + 1, by ring⟩
  have g3 : r ∣ A * (q * q + q + 1) * (r + 1) := by
    have h := (c.bigH c.hr hrT).dvd_of_dvd_mul_right c.E3
    exact h.trans ⟨r + 1, by ring⟩
  have hpq := (Nat.coprime_primes c.hp c.hq).2 c.hpq
  have hpr := (Nat.coprime_primes c.hp c.hr).2 c.hpr
  have hqr := (Nat.coprime_primes c.hq c.hr).2 c.hqr
  have cpq : Nat.Coprime (p ^ a) (q * q) :=
    Nat.Coprime.pow_left a (Nat.Coprime.mul_right hpq hpq)
  have cpqr : Nat.Coprime (p ^ a * (q * q)) r :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a hpr) (Nat.Coprime.mul_left hqr hqr)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd cpqr
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd cpq g1 g2) g3
  have hlo : p ^ a * (q * q) * r < A * (q * q + q + 1) * (r + 1) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' c.Alt (by omega)) (by omega)
  have hq19 : 19 ≤ q := by have := c.T18; omega
  have hr19 : 19 ≤ r := by have := c.T18; omega
  have b2 : 18 * (q * q + q + 1) < 19 * (q * q) := by
    have := Nat.mul_le_mul_right q hq19
    omega
  have b3 : 19 * (r + 1) ≤ 20 * r := by omega
  have b4 : 2 * A * (18 * (q * q + q + 1)) < 3 * p ^ a * (19 * (q * q)) :=
    calc 2 * A * (18 * (q * q + q + 1)) < 3 * p ^ a * (18 * (q * q + q + 1)) :=
          Nat.mul_lt_mul_of_pos_right c.Aup (by omega)
      _ ≤ 3 * p ^ a * (19 * (q * q)) := Nat.mul_le_mul_left _ (le_of_lt b2)
  have b5 : 2 * A * (18 * (q * q + q + 1)) * (19 * (r + 1)) <
      3 * p ^ a * (19 * (q * q)) * (20 * r) :=
    calc 2 * A * (18 * (q * q + q + 1)) * (19 * (r + 1))
        ≤ 2 * A * (18 * (q * q + q + 1)) * (20 * r) := Nat.mul_le_mul_left _ b3
      _ < 3 * p ^ a * (19 * (q * q)) * (20 * r) := Nat.mul_lt_mul_of_pos_right b4 (by omega)
  have e1 : 2 * A * (18 * (q * q + q + 1)) * (19 * (r + 1)) =
      684 * (A * (q * q + q + 1) * (r + 1)) := by ring
  have e2 : 3 * p ^ a * (19 * (q * q)) * (20 * r) = 1140 * (p ^ a * (q * q) * r) := by ring
  rw [hk] at hlo e1
  rcases k with _ | _ | k
  · simp at hlo
  · simp at hlo
  · have : p ^ a * (q * q) * r * 2 ≤ p ^ a * (q * q) * r * (k + 1 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- No configuration is possible. -/
theorem elim : False := by
  rcases c.ne_T c.hpo with hpT | hpT
  · rcases c.ne_T c.hqo with hqT | hqT
    · have hb := c.pq_bound hqT
      obtain ⟨-, h1, -, -⟩ :=
        okAP0_parts (c.okAP' hpT (lt_of_lt_of_le hb (le8' c.hp.pos c.Tpos)))
      exact c.cfg_pq hqT (h1 hb)
    · rcases c.ne_T c.hro with hrT | hrT
      · have hb := c.qb_bound hqT hrT
        obtain ⟨-, -, h2, -⟩ :=
          okAP0_parts (c.okAP' hpT (lt_of_lt_of_le hb (le8 c.hp.pos c.Tpos)))
        exact c.cfg_qb hqT hrT (h2 hb)
      · exact c.cfg_six hpT hqT hrT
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
    (hpr : p ≠ r) (hqr : q ≠ r) (hn : OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 2 * r)) :
    gs p a * (q * q + q + 1) * (r + 1) ∣ p ^ a * (q * q) * r * (6 * (a + 1)) := by
  have hdvd : σ 1 (p ^ a * q ^ 2 * r) ∣ p ^ a * q ^ 2 * r * σ 0 (p ^ a * q ^ 2 * r) := by
    have h' := hn.2
    rwa [← sigma_one_apply, ← sigma_zero_apply] at h'
  have c1 : Nat.Coprime (p ^ a) (q ^ 2) := Nat.Coprime.pow a 2 ((Nat.coprime_primes hp hq).2 hpq)
  have c2 : Nat.Coprime (p ^ a * q ^ 2) r :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a ((Nat.coprime_primes hp hr).2 hpr))
      (Nat.Coprime.pow_left 2 ((Nat.coprime_primes hq hr).2 hqr))
  have s1 : ∀ x : ℕ, x.Prime → σ 1 x = x + 1 := fun x hx => by
    have := sigma_one_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    rw [this, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]
  have s0 : ∀ x : ℕ, x.Prime → σ 0 x = 2 := fun x hx => by
    have := sigma_zero_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    exact this
  have sq1 : σ 1 (q ^ 2) = q * q + q + 1 := by
    rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    ring
  rw [isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    sigma_one_apply_prime_pow hp, ← gs_eq_sum, sigma_zero_apply_prime_pow hp, sq1,
    sigma_zero_apply_prime_pow hq, s1 r hr, s0 r hr] at hdvd
  rw [show p ^ a * (q * q) * r * (6 * (a + 1)) = p ^ a * q ^ 2 * r * ((a + 1) * (2 + 1) * 2) by
    ring]
  exact hdvd

/-- The step: no odd `p^a q² r` (distinct primes, `a ≥ 2`) is harmonic. -/
theorem step_H1 : ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 2 ≤ a →
    Odd (p ^ a * q ^ 2 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 2 * r) := by
  intro p q r a hp hq hr hpq hpr hqr ha hodd hn
  obtain ⟨H, hH⟩ := harmonic_dvd hp hq hr hpq hpr hqr hn
  have hpodd : p % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat ((dvd_pow_self p (by omega)).mul_right (q ^ 2) |>.mul_right r))
  have hqodd : q % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat (((dvd_pow_self q two_ne_zero).mul_left (p ^ a)).mul_right r))
  have hrodd : r % 2 = 1 := Nat.odd_iff.1 (hodd.of_dvd_nat (Dvd.intro_left _ rfl))
  exact (Ctx.mk hp hq hr hpq hpr hqr hpodd hqodd hrodd ha rfl rfl hH).elim

end OrePQ2R

theorem OMA.solution : OMA.R_oeis_a349500_R1_H2_R1_H2_R1.H1 := OrePQ2R.step_H1
