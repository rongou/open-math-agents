import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H1.R3.H1.R1
-- of step BealConjecture.beal_conjecture.R3.H1.R3.H1
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Exact Square-Denominator Descent, Real Lower Bound, and 3-Adic / 5-Adic Valuation Collapse
Reduction of `BealConjecture.beal_conjecture.R3.H1.R3.H1`

Proves unconditionally in `main`:
1. **Primitive integer clearing:** Assuming `T ≠ 1` with `T = 1 + 4 * m0 / n0` (`Odd n0`) and
   `V^2 = 300*T^5 - 600*T^3 + 540*T^2 - 180*T + 21`, normalizes to coprime `m ≠ 0`, `n > 0` odd
   (`IsCoprime m n`) and extracts an integer `W : ℤ` with
   `W^2 = n * (81*n^5 + 2400*m*n^4 + 27840*m^2*n^3 + 153600*m^3*n^2 + 384000*m^4*n + 307200*m^5)`.
2. **Real lower bound (`-7 * n < 10 * m`, i.e., `T > -9/5`):** Proved via the exact all-negative
   shifted Taylor identity in `D = -7 * n - 10 * m`:
   `3125 * G(m, n) = -234075*n^5 - 9738000*D*n^4 - 6858000*D^2*n^3 - 1824000*D^3*n^2 - 216000*D^4*n - 9600*D^5`.
3. **Mod-9 elimination of `¬ 3 ∣ m ∧ ¬ 3 ∣ n`:** Direct congruence check shows `n * G(m, n)` is
   never a square mod 9 when `3 ∤ m` and `3 ∤ n`.
4. **Exact prime-valuation collapse (`307200 = 2^12 * 3 * 5^2`):**
   * **Branch A (`3 ∣ m`, `¬ 3 ∣ n`):** Writes `m = 3 * m₁`, factors out `9`, and resolves both
     `¬ 5 ∣ n` and `5 ∣ n` (where `25 ∥ H_A`) via coprime square-factoring to prove `n = s^2`
     (`Odd s`, `¬ 3 ∣ s`), `m₁ % 3 = 0 ∨ m₁ % 3 = 2`, `(5 ∣ s → m₁ % 5 = 1 ∨ m₁ % 5 = 4)`, and
     `Y^2 = 9*s^10 + 800*m₁*s^8 + 27840*m₁^2*s^6 + 460800*m₁^3*s^4 + 3456000*m₁^4*s^2 + 8294400*m₁^5`.
   * **Branch B (`3 ∣ n`, `¬ 3 ∣ m`):** Writes `n = 3 * n₁`, factors out `9` from `n * G`, and
     resolves both `¬ 5 ∣ n₁` and `5 ∣ n₁` (where `25 ∥ H_B`) to prove `n = 3 * s^2` (`Odd s`),
     `m % 3 = 1` unconditionally, `(5 ∣ s → m % 5 = 1 ∨ m % 5 = 4)`, and
     `Y^2 = 6561*s^10 + 64800*m*s^8 + 250560*m^2*s^6 + 460800*m^3*s^4 + 384000*m^4*s^2 + 102400*m^5`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1

/-- Branch A (`3 ∣ m`, `¬ 3 ∣ n`, `n = s^2`, `m = 3 * m₁`) of `R3.H1.R3.H1`: excludes integer
solutions to `Y^2 = 9*s^10 + 800*m₁*s^8 + 27840*m₁^2*s^6 + 460800*m₁^3*s^4 + 3456000*m₁^4*s^2 + 8294400*m₁^5`
with `0 < s`, `Odd s`, `¬ 3 ∣ s`, `m₁ ≠ 0`, `IsCoprime m₁ s`, `-7 * s^2 < 30 * m₁`,
`m₁ % 3 = 0 ∨ m₁ % 3 = 2`, and `5 ∣ s → m₁ % 5 = 1 ∨ m₁ % 5 = 4`. -/
def H1 : Prop :=
  ∀ s : ℕ, ∀ m₁ Y : ℤ,
    0 < s → Odd s → ¬ 3 ∣ s → m₁ ≠ 0 → IsCoprime m₁ (s : ℤ) →
    -7 * (s : ℤ) ^ 2 < 30 * m₁ →
    (m₁ % 3 = 0 ∨ m₁ % 3 = 2) →
    (5 ∣ s → m₁ % 5 = 1 ∨ m₁ % 5 = 4) →
    Y ^ 2 ≠ 9 * (s : ℤ) ^ 10 + 800 * m₁ * (s : ℤ) ^ 8 + 27840 * m₁ ^ 2 * (s : ℤ) ^ 6 +
      460800 * m₁ ^ 3 * (s : ℤ) ^ 4 + 3456000 * m₁ ^ 4 * (s : ℤ) ^ 2 + 8294400 * m₁ ^ 5

/-- Branch B (`3 ∣ n`, `¬ 3 ∣ m`, `n = 3 * s^2`) of `R3.H1.R3.H1`: excludes integer solutions to
`Y^2 = 6561*s^10 + 64800*m*s^8 + 250560*m^2*s^6 + 460800*m^3*s^4 + 384000*m^4*s^2 + 102400*m^5`
with `0 < s`, `Odd s`, `m ≠ 0`, `IsCoprime m (3 * s)`, `-21 * s^2 < 10 * m`, `m % 3 = 1`,
and `5 ∣ s → m % 5 = 1 ∨ m % 5 = 4`. -/
def H2 : Prop :=
  ∀ s : ℕ, ∀ m Y : ℤ,
    0 < s → Odd s → m ≠ 0 → IsCoprime m (3 * (s : ℤ)) →
    -21 * (s : ℤ) ^ 2 < 10 * m →
    m % 3 = 1 →
    (5 ∣ s → m % 5 = 1 ∨ m % 5 = 4) →
    Y ^ 2 ≠ 6561 * (s : ℤ) ^ 10 + 64800 * m * (s : ℤ) ^ 8 + 250560 * m ^ 2 * (s : ℤ) ^ 6 +
      460800 * m ^ 3 * (s : ℤ) ^ 4 + 384000 * m ^ 4 * (s : ℤ) ^ 2 + 102400 * m ^ 5

section Helpers

private theorem coprime_mul_eq_sq_both {a b c : ℕ} (hcop : a.Coprime b)
    (hmul : a * b = c ^ 2) : ∃ x y : ℕ, a = x ^ 2 ∧ b = y ^ 2 := by
  obtain ⟨x, hx⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm b a).trans hmul)
  exact ⟨x, y, hx, hy⟩

private theorem rat_sq_eq_int_exists_int_sq {q : ℚ} {K : ℤ} (h : q ^ 2 = (K : ℚ)) :
    ∃ W : ℤ, W ^ 2 = K := by
  have hqnum : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  have hQ : ((q.num : ℤ) ^ 2 : ℚ) = (K * (q.den : ℤ) ^ 2 : ℚ) := by
    calc ((q.num : ℤ) ^ 2 : ℚ) = (q * (q.den : ℚ)) ^ 2 := by rw [hqnum]
      _ = q ^ 2 * (q.den : ℚ) ^ 2 := by ring
      _ = (K : ℚ) * (q.den : ℚ) ^ 2 := by rw [h]
      _ = (K * (q.den : ℤ) ^ 2 : ℚ) := by push_cast; rfl
  have hZ : q.num ^ 2 = K * (q.den : ℤ) ^ 2 := by exact_mod_cast hQ
  have hnat : q.num.natAbs ^ 2 = K.natAbs * q.den ^ 2 := by
    have h1 := congrArg Int.natAbs hZ
    simpa only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] using h1
  have hd_dvd : q.den ∣ q.num.natAbs ^ 2 := ⟨K.natAbs * q.den, by rw [hnat]; ring⟩
  have hcop : q.den.Coprime (q.num.natAbs ^ 2) := q.reduced.symm.pow_right 2
  have hd1 : q.den = 1 := Nat.eq_one_of_dvd_one (by
    have := Nat.dvd_gcd (dvd_refl q.den) hd_dvd
    rwa [hcop.gcd_eq_one] at this)
  rw [hd1] at hZ
  exact ⟨q.num, by simp only [Nat.cast_one, one_pow, mul_one] at hZ; exact hZ⟩

private theorem normalize_odd_rat {m0 n0 : ℤ} (hn0 : Odd n0) :
    ∃ (m : ℤ) (n : ℕ), 0 < n ∧ Odd n ∧ IsCoprime m (n : ℤ) ∧
      (m0 : ℚ) / (n0 : ℚ) = (m : ℚ) / (n : ℚ) := by
  have hn0_ne : n0 ≠ 0 := by obtain ⟨k, rfl⟩ := hn0; omega
  let m1 : ℤ := if 0 < n0 then m0 else -m0
  let n1 : ℕ := n0.natAbs
  have hn1_pos : 0 < n1 := Int.natAbs_pos.mpr hn0_ne
  have hn1_odd : Odd n1 := by
    obtain ⟨k, hk⟩ := hn0
    rcases Int.natAbs_eq n0 with h | h <;> exact Nat.odd_iff.mpr (by dsimp only [n1]; omega)
  have hq1 : (m0 : ℚ) / (n0 : ℚ) = (m1 : ℚ) / (n1 : ℚ) := by
    dsimp only [m1, n1]
    split_ifs with hpos
    · have h : (n0.natAbs : ℤ) = n0 := Int.natAbs_of_nonneg hpos.le
      have hQ : ((n0.natAbs : ℕ) : ℚ) = (n0 : ℚ) := by simpa using congrArg (Int.cast (R := ℚ)) h
      rw [hQ]
    · have h : (n0.natAbs : ℤ) = -n0 := by
        rcases Int.natAbs_eq n0 with h1 | h1 <;> omega
      have hQ : ((n0.natAbs : ℕ) : ℚ) = -(n0 : ℚ) := by simpa using congrArg (Int.cast (R := ℚ)) h
      rw [hQ]; push_cast; rw [neg_div_neg_eq]
  set g : ℕ := Int.gcd m1 (n1 : ℤ)
  have hg_dvd_n1 : g ∣ n1 := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right m1 (n1 : ℤ))
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_n1 hn1_pos
  obtain ⟨m, hm⟩ : (g : ℤ) ∣ m1 := Int.gcd_dvd_left m1 (n1 : ℤ)
  obtain ⟨n, hn⟩ := hg_dvd_n1
  have hn_pos : 0 < n := by
    by_contra h0; have : n = 0 := by omega
    rw [this, mul_zero] at hn; omega
  have hn_odd : Odd n := by
    obtain ⟨k, hk⟩ := hn1_odd
    by_contra h0
    have hne : n % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp h0)
    obtain ⟨n', rfl⟩ : ∃ n', n = 2 * n' := ⟨n / 2, by omega⟩
    rw [show g * (2 * n') = 2 * (g * n') by ring] at hn
    omega
  have hcop : IsCoprime m (n : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hgcd_mul : Int.gcd m1 (n1 : ℤ) = g * Int.gcd m (n : ℤ) := by
      have h2 : (n1 : ℤ) = (g : ℤ) * (n : ℤ) := by exact_mod_cast hn
      rw [hm, h2]
      simp only [Int.gcd, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
    have h1 : g * 1 = g * Int.gcd m (n : ℤ) := by rw [mul_one]; exact hgcd_mul
    exact (Nat.eq_of_mul_eq_mul_left hg_pos h1).symm
  have hq2 : (m1 : ℚ) / (n1 : ℚ) = (m : ℚ) / (n : ℚ) := by
    have hmQ : (m1 : ℚ) = (g : ℚ) * (m : ℚ) := by exact_mod_cast hm
    have hnQ : (n1 : ℚ) = (g : ℚ) * (n : ℚ) := by exact_mod_cast hn
    have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    rw [hmQ, hnQ, mul_div_mul_left _ _ hgQ]
  exact ⟨m, n, hn_pos, hn_odd, hcop, hq1.trans hq2⟩

private theorem lower_bound_real {m W : ℤ} {n : ℕ} (hn : 0 < n)
    (hW : W ^ 2 = (n : ℤ) * (81 * (n : ℤ) ^ 5 + 2400 * m * (n : ℤ) ^ 4 +
      27840 * m ^ 2 * (n : ℤ) ^ 3 + 153600 * m ^ 3 * (n : ℤ) ^ 2 +
      384000 * m ^ 4 * (n : ℤ) + 307200 * m ^ 5)) :
    -7 * (n : ℤ) < 10 * m := by
  by_contra hle
  set D : ℤ := -7 * (n : ℤ) - 10 * m
  have hD : 0 ≤ D := by dsimp only [D]; omega
  have hnZ : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have hG_nn : 0 ≤ 81 * (n : ℤ) ^ 5 + 2400 * m * (n : ℤ) ^ 4 +
      27840 * m ^ 2 * (n : ℤ) ^ 3 + 153600 * m ^ 3 * (n : ℤ) ^ 2 +
      384000 * m ^ 4 * (n : ℤ) + 307200 * m ^ 5 := by
    have hWnn : 0 ≤ W ^ 2 := sq_nonneg W
    rw [hW] at hWnn
    exact nonneg_of_mul_nonneg_right hWnn hnZ
  have hid : 3125 * (81 * (n : ℤ) ^ 5 + 2400 * m * (n : ℤ) ^ 4 +
      27840 * m ^ 2 * (n : ℤ) ^ 3 + 153600 * m ^ 3 * (n : ℤ) ^ 2 +
      384000 * m ^ 4 * (n : ℤ) + 307200 * m ^ 5) =
      -(234075 * (n : ℤ) ^ 5 + 9738000 * D * (n : ℤ) ^ 4 + 6858000 * D ^ 2 * (n : ℤ) ^ 3 +
        1824000 * D ^ 3 * (n : ℤ) ^ 2 + 216000 * D ^ 4 * (n : ℤ) + 9600 * D ^ 5) := by
    dsimp only [D]; ring
  have h0 : 0 < (n : ℤ) ^ 5 := pow_pos hnZ 5
  have h1 : 0 ≤ D * (n : ℤ) ^ 4 := mul_nonneg hD (pow_nonneg hnZ.le 4)
  have h2 : 0 ≤ D ^ 2 * (n : ℤ) ^ 3 := mul_nonneg (pow_nonneg hD 2) (pow_nonneg hnZ.le 3)
  have h3 : 0 ≤ D ^ 3 * (n : ℤ) ^ 2 := mul_nonneg (pow_nonneg hD 3) (pow_nonneg hnZ.le 2)
  have h4 : 0 ≤ D ^ 4 * (n : ℤ) := mul_nonneg (pow_nonneg hD 4) hnZ.le
  have h5 : 0 ≤ D ^ 5 := pow_nonneg hD 5
  linarith

private theorem mod3_poly_ne_zero :
    ∀ x y : ZMod 3, x ≠ 0 → y ≠ 0 →
      x * y * (2 * x ^ 4 + x ^ 3 * y + 2 * x ^ 2 * y ^ 2 + 2 * x * y ^ 3 + y ^ 4) ≠ 0 := by
  decide

private theorem mod9_kill_not3 {m W : ℤ} {n : ℕ} (h3m : ¬ (3 : ℤ) ∣ m) (h3n : ¬ 3 ∣ n)
    (hW : W ^ 2 = (n : ℤ) * (81 * (n : ℤ) ^ 5 + 2400 * m * (n : ℤ) ^ 4 +
      27840 * m ^ 2 * (n : ℤ) ^ 3 + 153600 * m ^ 3 * (n : ℤ) ^ 2 +
      384000 * m ^ 4 * (n : ℤ) + 307200 * m ^ 5)) : False := by
  have hp3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_three
  have h3_dvd : (3 : ℤ) ∣ W ^ 2 := by
    rw [hW]
    refine ⟨(n : ℤ) * (27 * (n : ℤ) ^ 5 + 800 * m * (n : ℤ) ^ 4 +
      9280 * m ^ 2 * (n : ℤ) ^ 3 + 51200 * m ^ 3 * (n : ℤ) ^ 2 +
      128000 * m ^ 4 * (n : ℤ) + 102400 * m ^ 5), by ring⟩
  obtain ⟨W₀, rfl⟩ : (3 : ℤ) ∣ W := hp3.dvd_of_dvd_pow (n := 2) h3_dvd
  have h9_poly : (9 : ℤ) ∣ 3 * ((n : ℤ) * m * (2 * (n : ℤ) ^ 4 + (n : ℤ) ^ 3 * m +
      2 * (n : ℤ) ^ 2 * m ^ 2 + 2 * (n : ℤ) * m ^ 3 + m ^ 4)) := by
    refine ⟨W₀ ^ 2 - (n : ℤ) * (9 * (n : ℤ) ^ 5 + 266 * m * (n : ℤ) ^ 4 +
      3093 * m ^ 2 * (n : ℤ) ^ 3 + 17066 * m ^ 3 * (n : ℤ) ^ 2 +
      42666 * m ^ 4 * (n : ℤ) + 34133 * m ^ 5), ?_⟩
    linear_combination -hW
  obtain ⟨k, hk⟩ := h9_poly
  have h3_poly : (3 : ℤ) ∣ (n : ℤ) * m * (2 * (n : ℤ) ^ 4 + (n : ℤ) ^ 3 * m +
      2 * (n : ℤ) ^ 2 * m ^ 2 + 2 * (n : ℤ) * m ^ 3 + m ^ 4) := ⟨k, by linarith⟩
  have h3z : (((n : ℤ) * m * (2 * (n : ℤ) ^ 4 + (n : ℤ) ^ 3 * m +
      2 * (n : ℤ) ^ 2 * m ^ 2 + 2 * (n : ℤ) * m ^ 3 + m ^ 4) : ℤ) : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h3_poly
  push_cast at h3z
  have hn_ne : (n : ZMod 3) ≠ 0 := fun h0 => h3n ((ZMod.natCast_eq_zero_iff n 3).mp h0)
  have hm_ne : (m : ZMod 3) ≠ 0 := fun h0 => h3m ((ZMod.intCast_zmod_eq_zero_iff_dvd m 3).mp h0)
  exact mod3_poly_ne_zero (n : ZMod 3) (m : ZMod 3) hn_ne hm_ne h3z

private theorem sq_mod3_cases (Y : ℤ) : Y ^ 2 % 3 = 0 ∨ Y ^ 2 % 3 = 1 := by
  obtain ⟨q, hq⟩ : ∃ q : ℤ, Y = 3 * q + Y % 3 := ⟨Y / 3, by omega⟩
  rcases (by omega : Y % 3 = 0 ∨ Y % 3 = 1 ∨ Y % 3 = 2) with h | h | h
  · left; have : Y ^ 2 = 3 * (3 * q ^ 2) := by rw [hq, h]; ring
    omega
  · right; have : Y ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 := by rw [hq, h]; ring
    omega
  · right; have : Y ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 := by rw [hq, h]; ring
    omega

private theorem sq_mod5_cases (Y : ℤ) : Y ^ 2 % 5 = 0 ∨ Y ^ 2 % 5 = 1 ∨ Y ^ 2 % 5 = 4 := by
  obtain ⟨q, hq⟩ : ∃ q : ℤ, Y = 5 * q + Y % 5 := ⟨Y / 5, by omega⟩
  rcases (by omega : Y % 5 = 0 ∨ Y % 5 = 1 ∨ Y % 5 = 2 ∨ Y % 5 = 3 ∨ Y % 5 = 4) with h | h | h | h | h
  · left; have : Y ^ 2 = 5 * (5 * q ^ 2) := by rw [hq, h]; ring
    omega
  · right; left; have : Y ^ 2 = 5 * (5 * q ^ 2 + 2 * q) + 1 := by rw [hq, h]; ring
    omega
  · right; right; have : Y ^ 2 = 5 * (5 * q ^ 2 + 4 * q) + 4 := by rw [hq, h]; ring
    omega
  · right; right; have : Y ^ 2 = 5 * (5 * q ^ 2 + 6 * q + 1) + 4 := by rw [hq, h]; ring
    omega
  · right; left; have : Y ^ 2 = 5 * (5 * q ^ 2 + 8 * q + 3) + 1 := by rw [hq, h]; ring
    omega

private theorem pow5_mod5 (x : ℤ) : x ^ 5 % 5 = x % 5 := by
  obtain ⟨q, hq⟩ : ∃ q : ℤ, x = 5 * q + x % 5 := ⟨x / 5, by omega⟩
  rcases (by omega : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4) with h | h | h | h | h <;>
    (rw [hq, h];
     have h1 : ∀ a b : ℤ, (5 * a + b) ^ 5 =
         5 * (625 * a ^ 5 + 625 * a ^ 4 * b + 250 * a ^ 3 * b ^ 2 + 50 * a ^ 2 * b ^ 3 +
           5 * a * b ^ 4) + b ^ 5 := fun _ _ => by ring;
     rw [h1]; omega)

private theorem branch_A_descent {n : ℕ} {m₁ W : ℤ} (hn_pos : 0 < n) (hn_odd : Odd n)
    (h3n : ¬ 3 ∣ n) (hcop : IsCoprime m₁ (n : ℤ))
    (hW : W ^ 2 = (n : ℤ) * (81 * (n : ℤ) ^ 5 + 2400 * (3 * m₁) * (n : ℤ) ^ 4 +
      27840 * (3 * m₁) ^ 2 * (n : ℤ) ^ 3 + 153600 * (3 * m₁) ^ 3 * (n : ℤ) ^ 2 +
      384000 * (3 * m₁) ^ 4 * (n : ℤ) + 307200 * (3 * m₁) ^ 5)) :
    ∃ (s : ℕ) (Y : ℤ), 0 < s ∧ Odd s ∧ ¬ 3 ∣ s ∧ n = s ^ 2 ∧
      IsCoprime m₁ (s : ℤ) ∧
      (m₁ % 3 = 0 ∨ m₁ % 3 = 2) ∧
      (5 ∣ s → m₁ % 5 = 1 ∨ m₁ % 5 = 4) ∧
      Y ^ 2 = 9 * (s : ℤ) ^ 10 + 800 * m₁ * (s : ℤ) ^ 8 + 27840 * m₁ ^ 2 * (s : ℤ) ^ 6 +
        460800 * m₁ ^ 3 * (s : ℤ) ^ 4 + 3456000 * m₁ ^ 4 * (s : ℤ) ^ 2 + 8294400 * m₁ ^ 5 := by
  set HA : ℤ := 9 * (n : ℤ) ^ 5 + 800 * m₁ * (n : ℤ) ^ 4 + 27840 * m₁ ^ 2 * (n : ℤ) ^ 3 +
    460800 * m₁ ^ 3 * (n : ℤ) ^ 2 + 3456000 * m₁ ^ 4 * (n : ℤ) + 8294400 * m₁ ^ 5
  have hW9 : W ^ 2 = 9 * ((n : ℤ) * HA) := by dsimp only [HA]; linear_combination hW
  have hp3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_three
  have h3W : (3 : ℤ) ∣ W := hp3.dvd_of_dvd_pow (n := 2) ⟨3 * ((n : ℤ) * HA), by linear_combination hW9⟩
  obtain ⟨W₁, rfl⟩ := h3W
  have hW₁ : W₁ ^ 2 = (n : ℤ) * HA := by
    have : 9 * W₁ ^ 2 = 9 * ((n : ℤ) * HA) := by linear_combination hW9
    linarith
  have hHA_nn : 0 ≤ HA := nonneg_of_mul_nonneg_right (hW₁ ▸ sq_nonneg W₁) (Int.natCast_pos.mpr hn_pos)
  have hnsq_ex : ∃ (s : ℕ) (Y : ℤ), n = s ^ 2 ∧ Y ^ 2 = HA := by
    by_cases h5n : 5 ∣ n
    · obtain ⟨n₀, hn₀⟩ := h5n
      set K : ℤ := 9 * 125 * (n₀ : ℤ) ^ 5 + 800 * 25 * m₁ * (n₀ : ℤ) ^ 4 +
        27840 * 5 * m₁ ^ 2 * (n₀ : ℤ) ^ 3 + 460800 * m₁ ^ 3 * (n₀ : ℤ) ^ 2 +
        691200 * m₁ ^ 4 * (n₀ : ℤ) + 331776 * m₁ ^ 5
      have hHA25 : HA = 25 * K := by
        have hnZ : (n : ℤ) = 5 * (n₀ : ℤ) := by exact_mod_cast hn₀
        dsimp only [HA, K]; rw [hnZ]; ring
      have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime 5)
      have h5W₁ : (5 : ℤ) ∣ W₁ := hp5.dvd_of_dvd_pow (n := 2)
        ⟨5 * ((n : ℤ) * K), by rw [hHA25] at hW₁; linear_combination hW₁⟩
      obtain ⟨W₂, rfl⟩ := h5W₁
      have hW₂ : W₂ ^ 2 = (n : ℤ) * K := by
        have : 25 * W₂ ^ 2 = 25 * ((n : ℤ) * K) := by rw [hHA25] at hW₁; linear_combination hW₁
        linarith
      have hK_nn : 0 ≤ K := nonneg_of_mul_nonneg_right (hW₂ ▸ sq_nonneg W₂) (Int.natCast_pos.mpr hn_pos)
      have h5_not_m₁ : ¬ (5 : ℤ) ∣ m₁ := fun h5m => by
        have h5g : 5 ∣ Int.gcd m₁ (n : ℤ) := Int.dvd_gcd h5m (Int.natCast_dvd_natCast.mpr ⟨n₀, hn₀⟩)
        rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at h5g; omega
      have h5_not_K : ¬ (5 : ℤ) ∣ K := fun ⟨c, hc⟩ => by
        have h5_term : (5 : ℤ) ∣ 331776 * m₁ ^ 5 := by
          refine ⟨c - (9 * 25 * (n₀ : ℤ) ^ 5 + 800 * 5 * m₁ * (n₀ : ℤ) ^ 4 +
            27840 * m₁ ^ 2 * (n₀ : ℤ) ^ 3 + 92160 * m₁ ^ 3 * (n₀ : ℤ) ^ 2 +
            138240 * m₁ ^ 4 * (n₀ : ℤ)), ?_⟩
          dsimp only [K] at hc; linear_combination hc
        rcases hp5.dvd_mul.mp h5_term with h33 | hm5
        · have : (5 : ℕ) ∣ 331776 := Int.natCast_dvd_natCast.mp h33
          omega
        · exact h5_not_m₁ (hp5.dvd_of_dvd_pow hm5)
      have hcop_nK : n.Coprime K.natAbs := Nat.coprime_of_dvd fun q hq hqn hqK => by
        have hq_ne2 : q ≠ 2 := by rintro rfl; obtain ⟨t, ht⟩ := hn_odd; obtain ⟨j, hj⟩ := hqn; omega
        have hq_ne3 : q ≠ 3 := by rintro rfl; exact h3n hqn
        have hq_ne5 : q ≠ 5 := by rintro rfl; exact h5_not_K (Int.natCast_dvd.mpr hqK)
        have hqHA : (q : ℤ) ∣ HA := by rw [hHA25]; exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hqK) 25
        have hq_not_m₁ : ¬ (q : ℤ) ∣ m₁ := fun hqm => by
          have hqg : q ∣ Int.gcd m₁ (n : ℤ) := Int.dvd_gcd hqm (Int.natCast_dvd_natCast.mpr hqn)
          rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at hqg
          exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
        have hq_last : (q : ℤ) ∣ 8294400 * m₁ ^ 5 := by
          obtain ⟨j, hj⟩ := Int.natCast_dvd_natCast.mpr hqn
          obtain ⟨c, hc⟩ := hqHA
          refine ⟨c - j * (9 * (n : ℤ) ^ 4 + 800 * m₁ * (n : ℤ) ^ 3 + 27840 * m₁ ^ 2 * (n : ℤ) ^ 2 +
            460800 * m₁ ^ 3 * (n : ℤ) + 3456000 * m₁ ^ 4), ?_⟩
          dsimp only [HA] at hc; linear_combination hc -
            (9 * (n : ℤ) ^ 4 + 800 * m₁ * (n : ℤ) ^ 3 + 27840 * m₁ ^ 2 * (n : ℤ) ^ 2 +
              460800 * m₁ ^ 3 * (n : ℤ) + 3456000 * m₁ ^ 4) * hj
        have hq_int : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
        rcases hq_int.dvd_mul.mp hq_last with h829 | hm5
        · have hq_nat : q ∣ 2 ^ 12 * (3 ^ 4 * 5 ^ 2) := by
            have hq829 : q ∣ 8294400 := Int.natCast_dvd_natCast.mp h829
            rwa [show (8294400 : ℕ) = 2 ^ 12 * (3 ^ 4 * 5 ^ 2) by decide] at hq829
          rcases hq.dvd_mul.mp hq_nat with h2 | h35
          · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2))
          · rcases hq.dvd_mul.mp h35 with h3 | h5
            · exact hq_ne3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3))
            · exact hq_ne5 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow h5))
        · exact hq_not_m₁ (hq_int.dvd_of_dvd_pow hm5)
      have hnat_mul : n * K.natAbs = W₂.natAbs ^ 2 := by
        have h1 := congrArg Int.natAbs hW₂
        simpa only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] using h1.symm
      obtain ⟨s, Y₂, hs, hY₂⟩ := coprime_mul_eq_sq_both hcop_nK hnat_mul
      refine ⟨s, 5 * (Y₂ : ℤ), hs, ?_⟩
      have hK_eq : K = (Y₂ : ℤ) ^ 2 := by
        have := Int.natAbs_of_nonneg hK_nn; rw [hY₂] at this; simpa only [Nat.cast_pow] using this.symm
      rw [hHA25, hK_eq]; ring
    · have hcop_nHA : n.Coprime HA.natAbs := Nat.coprime_of_dvd fun q hq hqn hqHA_nat => by
        have hq_ne2 : q ≠ 2 := by rintro rfl; obtain ⟨t, ht⟩ := hn_odd; obtain ⟨j, hj⟩ := hqn; omega
        have hq_ne3 : q ≠ 3 := by rintro rfl; exact h3n hqn
        have hq_ne5 : q ≠ 5 := by rintro rfl; exact h5n hqn
        have hqHA : (q : ℤ) ∣ HA := Int.natCast_dvd.mpr hqHA_nat
        have hq_not_m₁ : ¬ (q : ℤ) ∣ m₁ := fun hqm => by
          have hqg : q ∣ Int.gcd m₁ (n : ℤ) := Int.dvd_gcd hqm (Int.natCast_dvd_natCast.mpr hqn)
          rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at hqg
          exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
        have hq_last : (q : ℤ) ∣ 8294400 * m₁ ^ 5 := by
          obtain ⟨j, hj⟩ := Int.natCast_dvd_natCast.mpr hqn
          obtain ⟨c, hc⟩ := hqHA
          refine ⟨c - j * (9 * (n : ℤ) ^ 4 + 800 * m₁ * (n : ℤ) ^ 3 + 27840 * m₁ ^ 2 * (n : ℤ) ^ 2 +
            460800 * m₁ ^ 3 * (n : ℤ) + 3456000 * m₁ ^ 4), ?_⟩
          dsimp only [HA] at hc; linear_combination hc -
            (9 * (n : ℤ) ^ 4 + 800 * m₁ * (n : ℤ) ^ 3 + 27840 * m₁ ^ 2 * (n : ℤ) ^ 2 +
              460800 * m₁ ^ 3 * (n : ℤ) + 3456000 * m₁ ^ 4) * hj
        have hq_int : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
        rcases hq_int.dvd_mul.mp hq_last with h829 | hm5
        · have hq_nat : q ∣ 2 ^ 12 * (3 ^ 4 * 5 ^ 2) := by
            have hq829 : q ∣ 8294400 := Int.natCast_dvd_natCast.mp h829
            rwa [show (8294400 : ℕ) = 2 ^ 12 * (3 ^ 4 * 5 ^ 2) by decide] at hq829
          rcases hq.dvd_mul.mp hq_nat with h2 | h35
          · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2))
          · rcases hq.dvd_mul.mp h35 with h3 | h5
            · exact hq_ne3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3))
            · exact hq_ne5 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow h5))
        · exact hq_not_m₁ (hq_int.dvd_of_dvd_pow hm5)
      have hnat_mul : n * HA.natAbs = W₁.natAbs ^ 2 := by
        have h1 := congrArg Int.natAbs hW₁
        simpa only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] using h1.symm
      obtain ⟨s, Y, hs, hY⟩ := coprime_mul_eq_sq_both hcop_nHA hnat_mul
      refine ⟨s, (Y : ℤ), hs, ?_⟩
      have hHA_eq : HA = (Y : ℤ) ^ 2 := by
        have := Int.natAbs_of_nonneg hHA_nn; rw [hY] at this; simpa only [Nat.cast_pow] using this.symm
      exact hHA_eq.symm
  obtain ⟨s, Y, hs_eq, hY_eq⟩ := hnsq_ex
  have hs_pos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · simp only [zero_pow (by decide : 2 ≠ 0)] at hs_eq; omega
    · exact hpos
  have hs_odd : Odd s := by
    obtain ⟨k, hk⟩ := hn_odd
    by_contra h0
    have hse : s % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp h0)
    obtain ⟨s', rfl⟩ : ∃ s', s = 2 * s' := ⟨s / 2, by omega⟩
    rw [show (2 * s') ^ 2 = 2 * (2 * s' ^ 2) by ring] at hs_eq; omega
  have h3s : ¬ 3 ∣ s := fun h => h3n (by rw [hs_eq]; exact dvd_pow h (by decide))
  have hcop_ms : IsCoprime m₁ (s : ℤ) := by
    obtain ⟨c1, c2, hc⟩ := hcop
    have hns : (n : ℤ) = (s : ℤ) ^ 2 := by exact_mod_cast hs_eq
    rw [hns] at hc
    exact ⟨c1, c2 * (s : ℤ), by linear_combination hc⟩
  have hY_poly : Y ^ 2 = 9 * (s : ℤ) ^ 10 + 800 * m₁ * (s : ℤ) ^ 8 + 27840 * m₁ ^ 2 * (s : ℤ) ^ 6 +
      460800 * m₁ ^ 3 * (s : ℤ) ^ 4 + 3456000 * m₁ ^ 4 * (s : ℤ) ^ 2 + 8294400 * m₁ ^ 5 := by
    have hns : (n : ℤ) = (s : ℤ) ^ 2 := by exact_mod_cast hs_eq
    dsimp only [HA] at hY_eq; rw [hns] at hY_eq; linear_combination hY_eq
  have hm₁_mod3 : m₁ % 3 = 0 ∨ m₁ % 3 = 2 := by
    have hY3 := sq_mod3_cases Y
    have hs2_mod3 : (s : ℤ) ^ 2 % 3 = 1 := by
      have hs_nz : s % 3 ≠ 0 := fun h0 => h3s ⟨s / 3, by omega⟩
      obtain ⟨q, hq⟩ : ∃ q : ℤ, (s : ℤ) = 3 * q + (s : ℤ) % 3 := ⟨(s : ℤ) / 3, by omega⟩
      have hsr : (s : ℤ) % 3 = 1 ∨ (s : ℤ) % 3 = 2 := by omega
      have hsq : ∀ a b : ℤ, (3 * a + b) ^ 2 = 3 * (3 * a ^ 2 + 2 * a * b) + b ^ 2 := fun _ _ => by ring
      rcases hsr with h1 | h1 <;> (rw [hq, h1, hsq]; omega)
    have hs8_mod3 : (s : ℤ) ^ 8 % 3 = 1 := by
      obtain ⟨q, hq⟩ : ∃ q : ℤ, (s : ℤ) ^ 2 = 3 * q + 1 := ⟨(s : ℤ) ^ 2 / 3, by omega⟩
      have : (s : ℤ) ^ 8 = 3 * (27 * q ^ 4 + 36 * q ^ 3 + 18 * q ^ 2 + 4 * q) + 1 := by
        rw [show (s : ℤ) ^ 8 = ((s : ℤ) ^ 2) ^ 4 by ring, hq]; ring
      omega
    obtain ⟨q8, hq8⟩ : ∃ q8 : ℤ, (s : ℤ) ^ 8 = 3 * q8 + 1 := ⟨(s : ℤ) ^ 8 / 3, by omega⟩
    have h3rel : Y ^ 2 = 3 * (3 * (s : ℤ) ^ 10 + 266 * m₁ * (s : ℤ) ^ 8 + 2 * m₁ * q8 +
        9280 * m₁ ^ 2 * (s : ℤ) ^ 6 + 153600 * m₁ ^ 3 * (s : ℤ) ^ 4 +
        1152000 * m₁ ^ 4 * (s : ℤ) ^ 2 + 2764800 * m₁ ^ 5) + 2 * m₁ := by
      rw [hY_poly]; linear_combination 2 * m₁ * hq8
    omega
  have hm₁_mod5 : 5 ∣ s → m₁ % 5 = 1 ∨ m₁ % 5 = 4 := by
    rintro ⟨s₀, rfl⟩
    have hsZ : ((5 * s₀ : ℕ) : ℤ) = 5 * (s₀ : ℤ) := by push_cast; rfl
    have hY25 : Y ^ 2 = 25 * (3515625 * (s₀ : ℤ) ^ 10 + 12500000 * m₁ * (s₀ : ℤ) ^ 8 +
        17400000 * m₁ ^ 2 * (s₀ : ℤ) ^ 6 + 11520000 * m₁ ^ 3 * (s₀ : ℤ) ^ 4 +
        3456000 * m₁ ^ 4 * (s₀ : ℤ) ^ 2 + 331776 * m₁ ^ 5) := by
      rw [hY_poly, hsZ]; ring
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime 5)
    have h5Y : (5 : ℤ) ∣ Y := hp5.dvd_of_dvd_pow (n := 2)
      ⟨5 * (3515625 * (s₀ : ℤ) ^ 10 + 12500000 * m₁ * (s₀ : ℤ) ^ 8 +
        17400000 * m₁ ^ 2 * (s₀ : ℤ) ^ 6 + 11520000 * m₁ ^ 3 * (s₀ : ℤ) ^ 4 +
        3456000 * m₁ ^ 4 * (s₀ : ℤ) ^ 2 + 331776 * m₁ ^ 5), by linear_combination hY25⟩
    obtain ⟨Y₀, rfl⟩ := h5Y
    have hY₀ : Y₀ ^ 2 = 5 * (703125 * (s₀ : ℤ) ^ 10 + 2500000 * m₁ * (s₀ : ℤ) ^ 8 +
        3480000 * m₁ ^ 2 * (s₀ : ℤ) ^ 6 + 2304000 * m₁ ^ 3 * (s₀ : ℤ) ^ 4 +
        691200 * m₁ ^ 4 * (s₀ : ℤ) ^ 2 + 66355 * m₁ ^ 5) + m₁ ^ 5 := by
      have : 25 * Y₀ ^ 2 = 25 * (5 * (703125 * (s₀ : ℤ) ^ 10 + 2500000 * m₁ * (s₀ : ℤ) ^ 8 +
          3480000 * m₁ ^ 2 * (s₀ : ℤ) ^ 6 + 2304000 * m₁ ^ 3 * (s₀ : ℤ) ^ 4 +
          691200 * m₁ ^ 4 * (s₀ : ℤ) ^ 2 + 66355 * m₁ ^ 5) + m₁ ^ 5) := by
        linear_combination hY25
      linarith
    have h5_not_m₁ : ¬ (5 : ℤ) ∣ m₁ := fun h5m => by
      have h5g : 5 ∣ Int.gcd m₁ ((5 * s₀ : ℕ) : ℤ) :=
        Int.dvd_gcd h5m (Int.natCast_dvd_natCast.mpr (dvd_mul_right 5 s₀))
      rw [Int.isCoprime_iff_gcd_eq_one.mp hcop_ms] at h5g; omega
    have hY5 := sq_mod5_cases Y₀
    have hm5 := pow5_mod5 m₁
    have hm_ne0 : m₁ % 5 ≠ 0 := fun h0 => h5_not_m₁ ⟨m₁ / 5, by omega⟩
    omega
  exact ⟨s, Y, hs_pos, hs_odd, h3s, hs_eq, hcop_ms, hm₁_mod3, hm₁_mod5, hY_poly⟩

private theorem branch_B_descent {n₁ : ℕ} {m W : ℤ} (hn₁_pos : 0 < n₁) (hn₁_odd : Odd n₁)
    (hcop : IsCoprime m (3 * (n₁ : ℤ)))
    (hW : W ^ 2 = (3 * (n₁ : ℤ)) * (81 * (3 * (n₁ : ℤ)) ^ 5 + 2400 * m * (3 * (n₁ : ℤ)) ^ 4 +
      27840 * m ^ 2 * (3 * (n₁ : ℤ)) ^ 3 + 153600 * m ^ 3 * (3 * (n₁ : ℤ)) ^ 2 +
      384000 * m ^ 4 * (3 * (n₁ : ℤ)) + 307200 * m ^ 5)) :
    ∃ (s : ℕ) (Y : ℤ), 0 < s ∧ Odd s ∧ n₁ = s ^ 2 ∧
      IsCoprime m (3 * (s : ℤ)) ∧
      m % 3 = 1 ∧
      (5 ∣ s → m % 5 = 1 ∨ m % 5 = 4) ∧
      Y ^ 2 = 6561 * (s : ℤ) ^ 10 + 64800 * m * (s : ℤ) ^ 8 + 250560 * m ^ 2 * (s : ℤ) ^ 6 +
        460800 * m ^ 3 * (s : ℤ) ^ 4 + 384000 * m ^ 4 * (s : ℤ) ^ 2 + 102400 * m ^ 5 := by
  set HB : ℤ := 6561 * (n₁ : ℤ) ^ 5 + 64800 * m * (n₁ : ℤ) ^ 4 + 250560 * m ^ 2 * (n₁ : ℤ) ^ 3 +
    460800 * m ^ 3 * (n₁ : ℤ) ^ 2 + 384000 * m ^ 4 * (n₁ : ℤ) + 102400 * m ^ 5
  have hW9 : W ^ 2 = 9 * ((n₁ : ℤ) * HB) := by dsimp only [HB]; linear_combination hW
  have hp3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_three
  have h3W : (3 : ℤ) ∣ W := hp3.dvd_of_dvd_pow (n := 2) ⟨3 * ((n₁ : ℤ) * HB), by linear_combination hW9⟩
  obtain ⟨W₁, rfl⟩ := h3W
  have hW₁ : W₁ ^ 2 = (n₁ : ℤ) * HB := by
    have : 9 * W₁ ^ 2 = 9 * ((n₁ : ℤ) * HB) := by linear_combination hW9
    linarith
  have hHB_nn : 0 ≤ HB := nonneg_of_mul_nonneg_right (hW₁ ▸ sq_nonneg W₁) (Int.natCast_pos.mpr hn₁_pos)
  have hcop_mn₁ : IsCoprime m (n₁ : ℤ) := by
    obtain ⟨c1, c2, hc⟩ := hcop; exact ⟨c1, c2 * 3, by linear_combination hc⟩
  have hnsq_ex : ∃ (s : ℕ) (Y : ℤ), n₁ = s ^ 2 ∧ Y ^ 2 = HB := by
    by_cases h5n : 5 ∣ n₁
    · obtain ⟨n₀, hn₀⟩ := h5n
      set K : ℤ := 6561 * 125 * (n₀ : ℤ) ^ 5 + 64800 * 25 * m * (n₀ : ℤ) ^ 4 +
        250560 * 5 * m ^ 2 * (n₀ : ℤ) ^ 3 + 460800 * m ^ 3 * (n₀ : ℤ) ^ 2 +
        76800 * m ^ 4 * (n₀ : ℤ) + 4096 * m ^ 5
      have hHB25 : HB = 25 * K := by
        have hnZ : (n₁ : ℤ) = 5 * (n₀ : ℤ) := by exact_mod_cast hn₀
        dsimp only [HB, K]; rw [hnZ]; ring
      have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime 5)
      have h5W₁ : (5 : ℤ) ∣ W₁ := hp5.dvd_of_dvd_pow (n := 2)
        ⟨5 * ((n₁ : ℤ) * K), by rw [hHB25] at hW₁; linear_combination hW₁⟩
      obtain ⟨W₂, rfl⟩ := h5W₁
      have hW₂ : W₂ ^ 2 = (n₁ : ℤ) * K := by
        have : 25 * W₂ ^ 2 = 25 * ((n₁ : ℤ) * K) := by rw [hHB25] at hW₁; linear_combination hW₁
        linarith
      have hK_nn : 0 ≤ K := nonneg_of_mul_nonneg_right (hW₂ ▸ sq_nonneg W₂) (Int.natCast_pos.mpr hn₁_pos)
      have h5_not_m : ¬ (5 : ℤ) ∣ m := fun h5m => by
        have h5g : 5 ∣ Int.gcd m (n₁ : ℤ) := Int.dvd_gcd h5m (Int.natCast_dvd_natCast.mpr ⟨n₀, hn₀⟩)
        rw [Int.isCoprime_iff_gcd_eq_one.mp hcop_mn₁] at h5g; omega
      have h5_not_K : ¬ (5 : ℤ) ∣ K := fun ⟨c, hc⟩ => by
        have h5_term : (5 : ℤ) ∣ 4096 * m ^ 5 := by
          refine ⟨c - (6561 * 25 * (n₀ : ℤ) ^ 5 + 64800 * 5 * m * (n₀ : ℤ) ^ 4 +
            250560 * m ^ 2 * (n₀ : ℤ) ^ 3 + 92160 * m ^ 3 * (n₀ : ℤ) ^ 2 +
            15360 * m ^ 4 * (n₀ : ℤ)), ?_⟩
          dsimp only [K] at hc; linear_combination hc
        rcases hp5.dvd_mul.mp h5_term with h4096 | hm5
        · have : (5 : ℕ) ∣ 4096 := Int.natCast_dvd_natCast.mp h4096; omega
        · exact h5_not_m (hp5.dvd_of_dvd_pow hm5)
      have hcop_nK : n₁.Coprime K.natAbs := Nat.coprime_of_dvd fun q hq hqn hqK => by
        have hq_ne2 : q ≠ 2 := by rintro rfl; obtain ⟨t, ht⟩ := hn₁_odd; obtain ⟨j, hj⟩ := hqn; omega
        have hq_ne5 : q ≠ 5 := by rintro rfl; exact h5_not_K (Int.natCast_dvd.mpr hqK)
        have hqHB : (q : ℤ) ∣ HB := by rw [hHB25]; exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hqK) 25
        have hq_not_m : ¬ (q : ℤ) ∣ m := fun hqm => by
          have hqg : q ∣ Int.gcd m (n₁ : ℤ) := Int.dvd_gcd hqm (Int.natCast_dvd_natCast.mpr hqn)
          rw [Int.isCoprime_iff_gcd_eq_one.mp hcop_mn₁] at hqg
          exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
        have hq_last : (q : ℤ) ∣ 102400 * m ^ 5 := by
          obtain ⟨j, hj⟩ := Int.natCast_dvd_natCast.mpr hqn
          obtain ⟨c, hc⟩ := hqHB
          refine ⟨c - j * (6561 * (n₁ : ℤ) ^ 4 + 64800 * m * (n₁ : ℤ) ^ 3 +
            250560 * m ^ 2 * (n₁ : ℤ) ^ 2 + 460800 * m ^ 3 * (n₁ : ℤ) + 384000 * m ^ 4), ?_⟩
          dsimp only [HB] at hc; linear_combination hc -
            (6561 * (n₁ : ℤ) ^ 4 + 64800 * m * (n₁ : ℤ) ^ 3 +
              250560 * m ^ 2 * (n₁ : ℤ) ^ 2 + 460800 * m ^ 3 * (n₁ : ℤ) + 384000 * m ^ 4) * hj
        have hq_int : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
        rcases hq_int.dvd_mul.mp hq_last with h102 | hm5
        · have hq_nat : q ∣ 2 ^ 12 * 5 ^ 2 := by
            have hq102 : q ∣ 102400 := Int.natCast_dvd_natCast.mp h102
            rwa [show (102400 : ℕ) = 2 ^ 12 * 5 ^ 2 by decide] at hq102
          rcases hq.dvd_mul.mp hq_nat with h2 | h5
          · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2))
          · exact hq_ne5 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow h5))
        · exact hq_not_m (hq_int.dvd_of_dvd_pow hm5)
      have hnat_mul : n₁ * K.natAbs = W₂.natAbs ^ 2 := by
        have h1 := congrArg Int.natAbs hW₂
        simpa only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] using h1.symm
      obtain ⟨s, Y₂, hs, hY₂⟩ := coprime_mul_eq_sq_both hcop_nK hnat_mul
      refine ⟨s, 5 * (Y₂ : ℤ), hs, ?_⟩
      have hK_eq : K = (Y₂ : ℤ) ^ 2 := by
        have := Int.natAbs_of_nonneg hK_nn; rw [hY₂] at this; simpa only [Nat.cast_pow] using this.symm
      rw [hHB25, hK_eq]; ring
    · have hcop_nHB : n₁.Coprime HB.natAbs := Nat.coprime_of_dvd fun q hq hqn hqHB_nat => by
        have hq_ne2 : q ≠ 2 := by rintro rfl; obtain ⟨t, ht⟩ := hn₁_odd; obtain ⟨j, hj⟩ := hqn; omega
        have hq_ne5 : q ≠ 5 := by rintro rfl; exact h5n hqn
        have hqHB : (q : ℤ) ∣ HB := Int.natCast_dvd.mpr hqHB_nat
        have hq_not_m : ¬ (q : ℤ) ∣ m := fun hqm => by
          have hqg : q ∣ Int.gcd m (n₁ : ℤ) := Int.dvd_gcd hqm (Int.natCast_dvd_natCast.mpr hqn)
          rw [Int.isCoprime_iff_gcd_eq_one.mp hcop_mn₁] at hqg
          exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
        have hq_last : (q : ℤ) ∣ 102400 * m ^ 5 := by
          obtain ⟨j, hj⟩ := Int.natCast_dvd_natCast.mpr hqn
          obtain ⟨c, hc⟩ := hqHB
          refine ⟨c - j * (6561 * (n₁ : ℤ) ^ 4 + 64800 * m * (n₁ : ℤ) ^ 3 +
            250560 * m ^ 2 * (n₁ : ℤ) ^ 2 + 460800 * m ^ 3 * (n₁ : ℤ) + 384000 * m ^ 4), ?_⟩
          dsimp only [HB] at hc; linear_combination hc -
            (6561 * (n₁ : ℤ) ^ 4 + 64800 * m * (n₁ : ℤ) ^ 3 +
              250560 * m ^ 2 * (n₁ : ℤ) ^ 2 + 460800 * m ^ 3 * (n₁ : ℤ) + 384000 * m ^ 4) * hj
        have hq_int : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
        rcases hq_int.dvd_mul.mp hq_last with h102 | hm5
        · have hq_nat : q ∣ 2 ^ 12 * 5 ^ 2 := by
            have hq102 : q ∣ 102400 := Int.natCast_dvd_natCast.mp h102
            rwa [show (102400 : ℕ) = 2 ^ 12 * 5 ^ 2 by decide] at hq102
          rcases hq.dvd_mul.mp hq_nat with h2 | h5
          · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2))
          · exact hq_ne5 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow h5))
        · exact hq_not_m (hq_int.dvd_of_dvd_pow hm5)
      have hnat_mul : n₁ * HB.natAbs = W₁.natAbs ^ 2 := by
        have h1 := congrArg Int.natAbs hW₁
        simpa only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] using h1.symm
      obtain ⟨s, Y, hs, hY⟩ := coprime_mul_eq_sq_both hcop_nHB hnat_mul
      refine ⟨s, (Y : ℤ), hs, ?_⟩
      have hHB_eq : HB = (Y : ℤ) ^ 2 := by
        have := Int.natAbs_of_nonneg hHB_nn; rw [hY] at this; simpa only [Nat.cast_pow] using this.symm
      exact hHB_eq.symm
  obtain ⟨s, Y, hs_eq, hY_eq⟩ := hnsq_ex
  have hs_pos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · simp only [zero_pow (by decide : 2 ≠ 0)] at hs_eq; omega
    · exact hpos
  have hs_odd : Odd s := by
    obtain ⟨k, hk⟩ := hn₁_odd
    by_contra h0
    have hse : s % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp h0)
    obtain ⟨s', rfl⟩ : ∃ s', s = 2 * s' := ⟨s / 2, by omega⟩
    rw [show (2 * s') ^ 2 = 2 * (2 * s' ^ 2) by ring] at hs_eq; omega
  have hcop_m3s : IsCoprime m (3 * (s : ℤ)) := by
    obtain ⟨c1, c2, hc⟩ := hcop
    have hns : (n₁ : ℤ) = (s : ℤ) ^ 2 := by exact_mod_cast hs_eq
    rw [hns] at hc
    exact ⟨c1, c2 * (s : ℤ), by linear_combination hc⟩
  have hY_poly : Y ^ 2 = 6561 * (s : ℤ) ^ 10 + 64800 * m * (s : ℤ) ^ 8 +
      250560 * m ^ 2 * (s : ℤ) ^ 6 + 460800 * m ^ 3 * (s : ℤ) ^ 4 +
      384000 * m ^ 4 * (s : ℤ) ^ 2 + 102400 * m ^ 5 := by
    have hns : (n₁ : ℤ) = (s : ℤ) ^ 2 := by exact_mod_cast hs_eq
    dsimp only [HB] at hY_eq; rw [hns] at hY_eq; linear_combination hY_eq
  have hm_mod3 : m % 3 = 1 := by
    have h3_not_m : ¬ (3 : ℤ) ∣ m := fun h3m => by
      have h3g : 3 ∣ Int.gcd m (3 * (s : ℤ)) := Int.dvd_gcd h3m (dvd_mul_right 3 (s : ℤ))
      rw [Int.isCoprime_iff_gcd_eq_one.mp hcop_m3s] at h3g; omega
    have hY3 := sq_mod3_cases Y
    have h3rel : Y ^ 2 = 3 * (2187 * (s : ℤ) ^ 10 + 21600 * m * (s : ℤ) ^ 8 +
        83520 * m ^ 2 * (s : ℤ) ^ 6 + 153600 * m ^ 3 * (s : ℤ) ^ 4 +
        128000 * m ^ 4 * (s : ℤ) ^ 2 + 34133 * m ^ 5) + m ^ 5 := by
      rw [hY_poly]; ring
    have hm_r : m % 3 = 1 ∨ m % 3 = 2 := by
      by_contra h; exact h3_not_m ⟨m / 3, by omega⟩
    rcases hm_r with h1 | h2
    · exact h1
    · exfalso
      obtain ⟨q, hq⟩ : ∃ q : ℤ, m = 3 * q + 2 := ⟨m / 3, by omega⟩
      have hm5 : m ^ 5 = 3 * (81 * q ^ 5 + 270 * q ^ 4 + 360 * q ^ 3 + 240 * q ^ 2 + 80 * q + 10) + 2 := by
        rw [hq]; ring
      omega
  have hm_mod5 : 5 ∣ s → m % 5 = 1 ∨ m % 5 = 4 := by
    rintro ⟨s₀, rfl⟩
    have hsZ : ((5 * s₀ : ℕ) : ℤ) = 5 * (s₀ : ℤ) := by push_cast; rfl
    have hY25 : Y ^ 2 = 25 * (2562890625 * (s₀ : ℤ) ^ 10 + 1012500000 * m * (s₀ : ℤ) ^ 8 +
        156600000 * m ^ 2 * (s₀ : ℤ) ^ 6 + 11520000 * m ^ 3 * (s₀ : ℤ) ^ 4 +
        384000 * m ^ 4 * (s₀ : ℤ) ^ 2 + 4096 * m ^ 5) := by
      rw [hY_poly, hsZ]; ring
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime 5)
    have h5Y : (5 : ℤ) ∣ Y := hp5.dvd_of_dvd_pow (n := 2)
      ⟨5 * (2562890625 * (s₀ : ℤ) ^ 10 + 1012500000 * m * (s₀ : ℤ) ^ 8 +
        156600000 * m ^ 2 * (s₀ : ℤ) ^ 6 + 11520000 * m ^ 3 * (s₀ : ℤ) ^ 4 +
        384000 * m ^ 4 * (s₀ : ℤ) ^ 2 + 4096 * m ^ 5), by linear_combination hY25⟩
    obtain ⟨Y₀, rfl⟩ := h5Y
    have hY₀ : Y₀ ^ 2 = 5 * (512578125 * (s₀ : ℤ) ^ 10 + 202500000 * m * (s₀ : ℤ) ^ 8 +
        31320000 * m ^ 2 * (s₀ : ℤ) ^ 6 + 2304000 * m ^ 3 * (s₀ : ℤ) ^ 4 +
        76800 * m ^ 4 * (s₀ : ℤ) ^ 2 + 819 * m ^ 5) + m ^ 5 := by
      have : 25 * Y₀ ^ 2 = 25 * (5 * (512578125 * (s₀ : ℤ) ^ 10 + 202500000 * m * (s₀ : ℤ) ^ 8 +
          31320000 * m ^ 2 * (s₀ : ℤ) ^ 6 + 2304000 * m ^ 3 * (s₀ : ℤ) ^ 4 +
          76800 * m ^ 4 * (s₀ : ℤ) ^ 2 + 819 * m ^ 5) + m ^ 5) := by
        linear_combination hY25
      linarith
    have h5_not_m : ¬ (5 : ℤ) ∣ m := fun h5m => by
      have h5g : 5 ∣ Int.gcd m (3 * ((5 * s₀ : ℕ) : ℤ)) :=
        Int.dvd_gcd h5m (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (dvd_mul_right 5 s₀)) 3)
      rw [Int.isCoprime_iff_gcd_eq_one.mp hcop_m3s] at h5g; omega
    have hY5 := sq_mod5_cases Y₀
    have hm5 := pow5_mod5 m
    have hm_ne0 : m % 5 ≠ 0 := fun h0 => h5_not_m ⟨m / 5, by omega⟩
    omega
  exact ⟨s, Y, hs_pos, hs_odd, hs_eq, hcop_m3s, hm_mod3, hm_mod5, hY_poly⟩

end Helpers

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R3.H1 := by
  intro h1 h2 T V hV hnear
  by_contra hT_ne1
  obtain ⟨m0, n0, hn0_odd, hT0⟩ := hnear
  obtain ⟨m, n, hn_pos, hn_odd, hcop, hfrac⟩ := normalize_odd_rat hn0_odd
  have hT : T = 1 + 4 * (m : ℚ) / (n : ℚ) := by
    rw [hT0, mul_div_assoc, hfrac, ← mul_div_assoc]
  have hm_ne0 : m ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, mul_zero, zero_div, add_zero] at hT
    exact hT_ne1 hT
  have hQ_sq : (V * (n : ℚ) ^ 3) ^ 2 = (((n : ℤ) * (81 * (n : ℤ) ^ 5 + 2400 * m * (n : ℤ) ^ 4 +
      27840 * m ^ 2 * (n : ℤ) ^ 3 + 153600 * m ^ 3 * (n : ℤ) ^ 2 +
      384000 * m ^ 4 * (n : ℤ) + 307200 * m ^ 5) : ℤ) : ℚ) := by
    have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    calc (V * (n : ℚ) ^ 3) ^ 2 = V ^ 2 * (n : ℚ) ^ 6 := by ring
      _ = (300 * T ^ 5 - 600 * T ^ 3 + 540 * T ^ 2 - 180 * T + 21) * (n : ℚ) ^ 6 := by rw [hV]
      _ = (300 * (1 + 4 * (m : ℚ) / (n : ℚ)) ^ 5 - 600 * (1 + 4 * (m : ℚ) / (n : ℚ)) ^ 3 +
          540 * (1 + 4 * (m : ℚ) / (n : ℚ)) ^ 2 - 180 * (1 + 4 * (m : ℚ) / (n : ℚ)) + 21) *
          (n : ℚ) ^ 6 := by rw [hT]
      _ = (((n : ℤ) * (81 * (n : ℤ) ^ 5 + 2400 * m * (n : ℤ) ^ 4 +
          27840 * m ^ 2 * (n : ℤ) ^ 3 + 153600 * m ^ 3 * (n : ℤ) ^ 2 +
          384000 * m ^ 4 * (n : ℤ) + 307200 * m ^ 5) : ℤ) : ℚ) := by
        push_cast; field_simp; ring
  obtain ⟨W, hW⟩ := rat_sq_eq_int_exists_int_sq hQ_sq
  have hlb : -7 * (n : ℤ) < 10 * m := lower_bound_real hn_pos hW
  by_cases h3m : (3 : ℤ) ∣ m
  · obtain ⟨m₁, rfl⟩ := h3m
    have hm₁_ne0 : m₁ ≠ 0 := fun h0 => hm_ne0 (by rw [h0, mul_zero])
    have h3n : ¬ 3 ∣ n := fun h3n' => by
      have h3g : 3 ∣ Int.gcd (3 * m₁) (n : ℤ) :=
        Int.dvd_gcd (dvd_mul_right 3 m₁) (Int.natCast_dvd_natCast.mpr h3n')
      rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at h3g; omega
    have hcop₁ : IsCoprime m₁ (n : ℤ) := by
      obtain ⟨c1, c2, hc⟩ := hcop; exact ⟨c1 * 3, c2, by linear_combination hc⟩
    obtain ⟨s, Y, hs_pos, hs_odd, h3s, hn_sq, hcop_ms, hm₁_mod3, hm₁_mod5, hY_poly⟩ :=
      branch_A_descent hn_pos hn_odd h3n hcop₁ hW
    have hlb₁ : -7 * (s : ℤ) ^ 2 < 30 * m₁ := by
      have hns : (n : ℤ) = (s : ℤ) ^ 2 := by exact_mod_cast hn_sq
      rw [hns] at hlb; linarith
    exact h1 s m₁ Y hs_pos hs_odd h3s hm₁_ne0 hcop_ms hlb₁ hm₁_mod3 hm₁_mod5 hY_poly
  · by_cases h3n : 3 ∣ n
    · obtain ⟨n₁, rfl⟩ := h3n
      have hn₁_pos : 0 < n₁ := by
        by_contra h0; have : n₁ = 0 := by omega
        rw [this, mul_zero] at hn_pos; omega
      have hn₁_odd : Odd n₁ := by
        obtain ⟨k, hk⟩ := hn_odd
        by_contra h0
        have he : n₁ % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp h0)
        omega
      have hcop₁ : IsCoprime m (3 * (n₁ : ℤ)) := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcop
      have hW' : W ^ 2 = (3 * (n₁ : ℤ)) * (81 * (3 * (n₁ : ℤ)) ^ 5 + 2400 * m * (3 * (n₁ : ℤ)) ^ 4 +
          27840 * m ^ 2 * (3 * (n₁ : ℤ)) ^ 3 + 153600 * m ^ 3 * (3 * (n₁ : ℤ)) ^ 2 +
          384000 * m ^ 4 * (3 * (n₁ : ℤ)) + 307200 * m ^ 5) := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hW
      obtain ⟨s, Y, hs_pos, hs_odd, hn₁_sq, hcop_m3s, hm_mod3, hm_mod5, hY_poly⟩ :=
        branch_B_descent hn₁_pos hn₁_odd hcop₁ hW'
      have hlb₂ : -21 * (s : ℤ) ^ 2 < 10 * m := by
        have hns : ((3 * n₁ : ℕ) : ℤ) = 3 * (s : ℤ) ^ 2 := by
          rw [hn₁_sq]; push_cast; rfl
        rw [hns] at hlb; linarith
      exact h2 s m Y hs_pos hs_odd hm_ne0 hcop_m3s hlb₂ hm_mod3 hm_mod5 hY_poly
    · exact mod9_kill_not3 h3m h3n hW

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1
