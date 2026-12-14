import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1
import Mathlib

-- Proof of step BealConjecture.beal_conjecture.R2.H1.R1.H1.R2.H1.R1.H1
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Unconditional Proof of `1 + u^4 ≠ c^z` (`2 ∣ u`, `z` odd prime) via `ℤ[i]` Factoring & 2-Adic Valuation
Proof of `BealConjecture.beal_conjecture.R2.H1.R1.H1.R2.H1.R1.H1`

Proves unconditionally that `1 + u^4 ≠ c^z` for every even `u ≥ 6`, odd `c`, and odd prime `z`:
1. **Gaussian-integer `z`-th power factoring:**
   In UFD `GaussianInt = Zsqrtd (-1)`, `⟨u^2, 1⟩ * ⟨u^2, -1⟩ = c^z` with
   `IsCoprime ⟨u^2, 1⟩ ⟨u^2, -1⟩` (since `Odd c`). Every unit `{±1, ±i}` is an odd `z`-th power,
   so `⟨u^2, 1⟩ = ⟨a, b⟩^z` for integers `a, b` with `a^2 + b^2 = c`.
2. **Parity and unit-imaginary lock:**
   `b ∣ Im(⟨a, b⟩^z) = 1` forces `b ∈ {1, -1}`; `a^2 + b^2 = c` odd forces `2 ∣ a`; and
   `a ∣ Re(⟨a, b⟩^z) = u^2 > 0` forces `a ≠ 0`.
3. **Exact binomial imaginary-part expansion & mod-4 sign lock:**
   With `z = 2*k + 1`, expanding `(a + b*i)^(2*k + 1)` gives
   `1 = b * ((-1)^k + ∑_{r=1}^k (-1)^(k - r) * a^(2*r) * C(z, 2*r))`.
   Reducing modulo `4` (since `4 ∣ a^2`) forces `b * (-1)^k = 1`, cancelling `1` and yielding
   `0 = ∑_{r=1}^k (-1)^(k - r) * a^(2*r) * C(z, 2*r)`.
4. **2-adic valuation contradiction:**
   Writing `a.natAbs = 2^t * m` (`t ≥ 1`, `Odd m`) and `C(z, 2) = 2^s * c₀` (`Odd c₀`), the `r = 1`
   term `± a^2 * C(z, 2)` is NOT divisible by `2^(2*t + s + 1)`. Conversely, the exact identity
   `r * (2*r - 1) * C(z, 2*r) = C(z, 2) * C(z - 2, 2*r - 2)` together with `v_2(r) + 1 ≤ 2*r - 2`
   (for every `r ≥ 2`) proves `2^(2*t + s + 1) ∣ a^(2*r) * C(z, 2*r)` for ALL `2 ≤ r ≤ k` —
   contradiction!
-/

section Helpers

private theorem z1_norm_pow (w : GaussianInt) : ∀ n : ℕ, (w ^ n).norm = w.norm ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ m ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]

private theorem z1_odd_pow_dvd (X Y : ℤ) : ∀ k : ℕ,
    X ∣ ((⟨X, Y⟩ : GaussianInt) ^ (2 * k + 1)).re ∧
    Y ∣ ((⟨X, Y⟩ : GaussianInt) ^ (2 * k + 1)).im := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨⟨r, hr⟩, ⟨i, hi⟩⟩ := ih
    have hpow : (⟨X, Y⟩ : GaussianInt) ^ (2 * (k + 1) + 1) =
        (⟨X, Y⟩ : GaussianInt) ^ (2 * k + 1) * ((⟨X, Y⟩ : GaussianInt) * ⟨X, Y⟩) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, sq]
    rw [hpow]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    rw [hr, hi]
    exact ⟨⟨r * (X * X - Y * Y) - 2 * Y * Y * i, by ring⟩,
      ⟨2 * X * X * r + i * (X * X - Y * Y), by ring⟩⟩

private theorem gaussian_unit_cases {u : GaussianInt} (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have h1 : u.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) u).mpr hu
  have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by rw [Zsqrtd.norm_def] at h1; linarith
  have hre : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by
    by_contra h
    have hge : u.re ≤ -2 ∨ 2 ≤ u.re := by omega
    rcases hge with h' | h' <;> nlinarith [sq_nonneg u.im]
  have him : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by
    by_contra h
    have hge : u.im ≤ -2 ∨ 2 ≤ u.im := by omega
    rcases hge with h' | h' <;> nlinarith [sq_nonneg u.re]
  rcases hre with hr | hr | hr <;> rcases him with hi | hi | hi
  · rw [hr, hi] at hsq; norm_num at hsq
  · right; left; apply Zsqrtd.ext
    · simp only [Zsqrtd.re_neg, Zsqrtd.re_one, hr]
    · simp only [Zsqrtd.im_neg, Zsqrtd.im_one, hi]; ring
  · rw [hr, hi] at hsq; norm_num at hsq
  · right; right; right; apply Zsqrtd.ext <;> simp only [hr, hi]
  · rw [hr, hi] at hsq; norm_num at hsq
  · right; right; left; apply Zsqrtd.ext <;> simp only [hr, hi]
  · rw [hr, hi] at hsq; norm_num at hsq
  · left; apply Zsqrtd.ext
    · simp only [Zsqrtd.re_one, hr]
    · simp only [Zsqrtd.im_one, hi]
  · rw [hr, hi] at hsq; norm_num at hsq

private theorem gaussian_unit_is_odd_pow {e : GaussianInt}
    (he : e = 1 ∨ e = -1 ∨ e = ⟨0, 1⟩ ∨ e = ⟨0, -1⟩) {z : ℕ} (hz : Odd z) :
    ∃ u₀ : GaussianInt, u₀ ^ z = e := by
  have hi2 : (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 := by
    apply Zsqrtd.ext
    · simp only [sq, Zsqrtd.re_mul, Zsqrtd.re_neg, Zsqrtd.re_one]; ring
    · simp only [sq, Zsqrtd.im_mul, Zsqrtd.im_neg, Zsqrtd.im_one]; ring
  have hmi2 : (⟨0, -1⟩ : GaussianInt) ^ 2 = -1 := by
    apply Zsqrtd.ext
    · simp only [sq, Zsqrtd.re_mul, Zsqrtd.re_neg, Zsqrtd.re_one]; ring
    · simp only [sq, Zsqrtd.im_mul, Zsqrtd.im_neg, Zsqrtd.im_one]; ring
  have hi4 : (⟨0, 1⟩ : GaussianInt) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hi2]; ring
  have hmi4 : (⟨0, -1⟩ : GaussianInt) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hmi2]; ring
  have hz4 : z % 4 = 1 ∨ z % 4 = 3 := by obtain ⟨k, rfl⟩ := hz; omega
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨1, one_pow z⟩
  · exact ⟨-1, by rw [hz.neg_pow, one_pow]⟩
  · rcases hz4 with h1 | h3
    · refine ⟨⟨0, 1⟩, ?_⟩
      rw [show z = 4 * (z / 4) + 1 by omega, pow_succ, pow_mul, hi4, one_pow, one_mul]
    · refine ⟨⟨0, -1⟩, ?_⟩
      rw [show z = 4 * (z / 4) + 3 by omega, pow_add, pow_mul, hmi4, one_pow, one_mul,
        show (3 : ℕ) = 2 + 1 by decide, pow_add, hmi2, pow_one]
      apply Zsqrtd.ext
      · simp only [Zsqrtd.re_mul, Zsqrtd.re_neg, Zsqrtd.re_one, Zsqrtd.im_neg, Zsqrtd.im_one]; ring
      · simp only [Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.re_one, Zsqrtd.im_neg, Zsqrtd.im_one]; ring
  · rcases hz4 with h1 | h3
    · refine ⟨⟨0, -1⟩, ?_⟩
      rw [show z = 4 * (z / 4) + 1 by omega, pow_succ, pow_mul, hmi4, one_pow, one_mul]
    · refine ⟨⟨0, 1⟩, ?_⟩
      rw [show z = 4 * (z / 4) + 3 by omega, pow_add, pow_mul, hi4, one_pow, one_mul,
        show (3 : ℕ) = 2 + 1 by decide, pow_add, hi2, pow_one]
      apply Zsqrtd.ext
      · simp only [Zsqrtd.re_mul, Zsqrtd.re_neg, Zsqrtd.re_one, Zsqrtd.im_neg, Zsqrtd.im_one]; ring
      · simp only [Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.re_one, Zsqrtd.im_neg, Zsqrtd.im_one]; ring

private theorem z1_im_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Zsqrtd.im_add, ih, Finset.sum_insert ha]

private theorem z1_im_intCast_mul (c : ℤ) (w : GaussianInt) :
    ((c : GaussianInt) * w).im = c * w.im := by
  rw [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]; ring

private theorem z1_I_pow_even_im : ∀ m : ℕ, ((⟨0, 1⟩ : GaussianInt) ^ (2 * m)).im = 0 := by
  have hi2 : (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 := by
    apply Zsqrtd.ext
    · simp only [sq, Zsqrtd.re_mul, Zsqrtd.re_neg, Zsqrtd.re_one]; ring
    · simp only [sq, Zsqrtd.im_mul, Zsqrtd.im_neg, Zsqrtd.im_one]; ring
  intro m
  rw [pow_mul, hi2]
  have hcast : ((-1 : GaussianInt) ^ m) = (((-1 : ℤ) ^ m : ℤ) : GaussianInt) := by
    push_cast; rfl
  rw [hcast, Zsqrtd.im_intCast]

private theorem z1_I_pow_odd_im : ∀ m : ℕ, ((⟨0, 1⟩ : GaussianInt) ^ (2 * m + 1)).im = (-1) ^ m := by
  have hi2 : (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 := by
    apply Zsqrtd.ext
    · simp only [sq, Zsqrtd.re_mul, Zsqrtd.re_neg, Zsqrtd.re_one]; ring
    · simp only [sq, Zsqrtd.im_mul, Zsqrtd.im_neg, Zsqrtd.im_one]; ring
  intro m
  rw [pow_succ, pow_mul, hi2]
  have hcast : ((-1 : GaussianInt) ^ m) = (((-1 : ℤ) ^ m : ℤ) : GaussianInt) := by
    push_cast; rfl
  rw [hcast, z1_im_intCast_mul]; ring

private theorem sum_range_two_mul (f : ℕ → ℤ) :
    ∀ n : ℕ, (∑ j ∈ Finset.range (2 * n), f j) =
      ∑ r ∈ Finset.range n, (f (2 * r) + f (2 * r + 1)) := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, add_assoc]

private theorem z1_im_odd_pow_unit_b {a b : ℤ} (hb2 : b ^ 2 = 1) (k : ℕ) :
    ((⟨a, b⟩ : GaussianInt) ^ (2 * k + 1)).im =
      b * ∑ r ∈ Finset.range (k + 1),
        (-1) ^ (k - r) * a ^ (2 * r) * (((2 * k + 1).choose (2 * r) : ℕ) : ℤ) := by
  have hsplit : (⟨a, b⟩ : GaussianInt) = (a : GaussianInt) + (b : GaussianInt) * ⟨0, 1⟩ := by
    apply Zsqrtd.ext
    · simp only [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]; ring
    · simp only [Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]; ring
  rw [hsplit, add_pow, z1_im_sum]
  have hrg : Finset.range (2 * k + 1 + 1) = Finset.range (2 * (k + 1)) := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
  rw [hrg, sum_range_two_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hrk : r < k + 1 := Finset.mem_range.mp hr
  have hterm : ∀ j : ℕ,
      ((a : GaussianInt) ^ j * ((b : GaussianInt) * ⟨0, 1⟩) ^ (2 * k + 1 - j) *
        (((2 * k + 1).choose j : ℕ) : GaussianInt)).im =
      a ^ j * b ^ (2 * k + 1 - j) * (((2 * k + 1).choose j : ℕ) : ℤ) *
        ((⟨0, 1⟩ : GaussianInt) ^ (2 * k + 1 - j)).im := by
    intro j
    have heq : (a : GaussianInt) ^ j * ((b : GaussianInt) * ⟨0, 1⟩) ^ (2 * k + 1 - j) *
          (((2 * k + 1).choose j : ℕ) : GaussianInt) =
        (((a ^ j * b ^ (2 * k + 1 - j) * (((2 * k + 1).choose j : ℕ) : ℤ)) : ℤ) : GaussianInt) *
          (⟨0, 1⟩ : GaussianInt) ^ (2 * k + 1 - j) := by
      rw [mul_pow]; push_cast; ring
    rw [heq, z1_im_intCast_mul]
  rw [hterm (2 * r), hterm (2 * r + 1)]
  have hsub_odd : 2 * k + 1 - (2 * r + 1) = 2 * (k - r) := by omega
  have hsub_even : 2 * k + 1 - 2 * r = 2 * (k - r) + 1 := by omega
  rw [hsub_odd, z1_I_pow_even_im, mul_zero, add_zero, hsub_even, z1_I_pow_odd_im]
  have hb_odd : b ^ (2 * (k - r) + 1) = b := by
    rw [pow_succ, pow_mul, hb2, one_pow, one_mul]
  rw [hb_odd]
  ring

private theorem succ_mul_choose_eq :
    ∀ n k : ℕ, (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => simp
    | succ m => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < m + 1 + 1)]
  | succ m ih =>
    intro k
    cases k with
    | zero => simp [Nat.choose_one_right]
    | succ j =>
      rw [Nat.choose_succ_succ (m + 1) (j + 1)]
      have hpas : (m + 1).choose (j + 1) = m.choose j + m.choose (j + 1) := Nat.choose_succ_succ m j
      have h1 := ih j
      have h2 := ih (j + 1)
      have hadd : (m + 1) * (m + 1).choose (j + 1) =
          (m + 1).choose (j + 1) * (j + 1) + (m + 1).choose (j + 2) * (j + 2) := by
        calc (m + 1) * (m + 1).choose (j + 1)
            = (m + 1) * (m.choose j + m.choose (j + 1)) := by rw [hpas]
          _ = (m + 1) * m.choose j + (m + 1) * m.choose (j + 1) := mul_add _ _ _
          _ = (m + 1).choose (j + 1) * (j + 1) + (m + 1).choose (j + 2) * (j + 2) := by rw [h1, h2]
      calc (m + 1 + 1) * (m + 1).choose (j + 1)
          = (m + 1) * (m + 1).choose (j + 1) + (m + 1).choose (j + 1) := by ring
        _ = (m + 1).choose (j + 1) * (j + 1) + (m + 1).choose (j + 2) * (j + 2) +
              (m + 1).choose (j + 1) := by rw [hadd]
        _ = ((m + 1).choose (j + 1) + (m + 1).choose (j + 2)) * (j + 1 + 1) := by ring

private theorem choose_even_rel {z r : ℕ} (hz : 2 ≤ z) (hr : 2 ≤ r) :
    z.choose (2 * r) * (r * (2 * r - 1)) = z.choose 2 * (z - 2).choose (2 * r - 2) := by
  have h1 : z * (z - 1).choose (2 * r - 1) = z.choose (2 * r) * (2 * r) := by
    have h := succ_mul_choose_eq (z - 1) (2 * r - 1)
    rwa [show z - 1 + 1 = z by omega, show 2 * r - 1 + 1 = 2 * r by omega] at h
  have h2 : (z - 1) * (z - 2).choose (2 * r - 2) = (z - 1).choose (2 * r - 1) * (2 * r - 1) := by
    have h := succ_mul_choose_eq (z - 2) (2 * r - 2)
    rwa [show z - 2 + 1 = z - 1 by omega, show 2 * r - 2 + 1 = 2 * r - 1 by omega] at h
  have h3 : z * (z - 1) = 2 * z.choose 2 := by
    have h := succ_mul_choose_eq (z - 1) 1
    rw [show z - 1 + 1 = z by omega, Nat.choose_one_right] at h
    linarith
  have h4 : 2 * (z.choose (2 * r) * (r * (2 * r - 1))) =
      2 * (z.choose 2 * (z - 2).choose (2 * r - 2)) := by
    calc 2 * (z.choose (2 * r) * (r * (2 * r - 1)))
        = z.choose (2 * r) * (2 * r) * (2 * r - 1) := by ring
      _ = z * (z - 1).choose (2 * r - 1) * (2 * r - 1) := by rw [← h1]
      _ = z * ((z - 1).choose (2 * r - 1) * (2 * r - 1)) := by ring
      _ = z * ((z - 1) * (z - 2).choose (2 * r - 2)) := by rw [← h2]
      _ = z * (z - 1) * (z - 2).choose (2 * r - 2) := by ring
      _ = (2 * z.choose 2) * (z - 2).choose (2 * r - 2) := by rw [h3]
      _ = 2 * (z.choose 2 * (z - 2).choose (2 * r - 2)) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h4

private theorem exists_pow2_mul_odd : ∀ n : ℕ, 0 < n → ∃ e m : ℕ, Odd m ∧ n = 2 ^ e * m := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h2 : n % 2 = 0
    · have hhalf_pos : 0 < n / 2 := by omega
      have hhalf_lt : n / 2 < n := by omega
      obtain ⟨e, m, hm, heq⟩ := ih (n / 2) hhalf_lt hhalf_pos
      refine ⟨e + 1, m, hm, ?_⟩
      rw [pow_succ', mul_assoc, ← heq]; omega
    · exact ⟨0, n, ⟨n / 2, by omega⟩, by simp⟩

private theorem succ_le_two_pow : ∀ e : ℕ, e + 1 ≤ 2 ^ e := by
  intro e
  induction e with
  | zero => decide
  | succ m ih => rw [pow_succ]; omega

private theorem two_adic_higher_term {z t s r : ℕ} (hz : 2 ≤ z) (ht : 1 ≤ t) (hr : 2 ≤ r)
    (hs_dvd : 2 ^ s ∣ z.choose 2) :
    2 ^ (2 * t + s + 1) ∣ 2 ^ (2 * r * t) * z.choose (2 * r) := by
  obtain ⟨e, r', hr'_odd, hr_eq⟩ := exists_pow2_mul_odd r (by omega)
  have h2e_le_r : 2 ^ e ≤ r := by
    have hr'_pos : 1 ≤ r' := by obtain ⟨k, hk⟩ := hr'_odd; omega
    calc 2 ^ e = 2 ^ e * 1 := by ring
      _ ≤ 2 ^ e * r' := Nat.mul_le_mul_left _ hr'_pos
      _ = r := hr_eq.symm
  have he_bound : e + 1 ≤ 2 * r - 2 := by
    have h1 := succ_le_two_pow e
    omega
  have hrel := choose_even_rel hz hr
  have h2s_prod : 2 ^ s ∣ z.choose (2 * r) * (r * (2 * r - 1)) := by
    rw [hrel]; exact dvd_mul_of_dvd_left hs_dvd _
  have hodd_fac : Odd (r' * (2 * r - 1)) := by
    refine hr'_odd.mul ⟨r - 1, by omega⟩
  have h2s_cop : (2 ^ s).Coprime (r' * (2 * r - 1)) :=
    (Nat.coprime_two_left.mpr hodd_fac).pow_left s
  have h2s_rearr : 2 ^ s ∣ (z.choose (2 * r) * 2 ^ e) * (r' * (2 * r - 1)) := by
    have h1 : z.choose (2 * r) * (r * (2 * r - 1)) =
        (z.choose (2 * r) * 2 ^ e) * (r' * (2 * r - 1)) := by rw [hr_eq]; ring
    rwa [← h1]
  have h2s_ch : 2 ^ s ∣ z.choose (2 * r) * 2 ^ e := h2s_cop.dvd_of_dvd_mul_right h2s_rearr
  have hexp : 2 * t + 1 + e ≤ 2 * r * t := by
    have h1 : (2 * r - 2) * 1 ≤ (2 * r - 2) * t := Nat.mul_le_mul_left (2 * r - 2) ht
    have h2 : 2 * t + (2 * r - 2) * t = 2 * r * t := by
      have h3 : 2 + (2 * r - 2) = 2 * r := by omega
      calc 2 * t + (2 * r - 2) * t = (2 + (2 * r - 2)) * t := by ring
        _ = 2 * r * t := by rw [h3]
    omega
  have hpow_dvd : 2 ^ (2 * t + 1 + e) ∣ 2 ^ (2 * r * t) := pow_dvd_pow 2 hexp
  have hmul_dvd : 2 ^ (2 * t + s + 1 + e) ∣ 2 ^ e * (2 ^ (2 * r * t) * z.choose (2 * r)) := by
    have h1 : 2 ^ (2 * t + s + 1 + e) = 2 ^ (2 * t + 1 + e) * 2 ^ s := by
      rw [← pow_add]; congr 1; omega
    have h2 : 2 ^ e * (2 ^ (2 * r * t) * z.choose (2 * r)) =
        2 ^ (2 * r * t) * (z.choose (2 * r) * 2 ^ e) := by ring
    rw [h1, h2]
    exact mul_dvd_mul hpow_dvd h2s_ch
  have hmul_dvd' : 2 ^ e * 2 ^ (2 * t + s + 1) ∣ 2 ^ e * (2 ^ (2 * r * t) * z.choose (2 * r)) := by
    have h1 : 2 ^ e * 2 ^ (2 * t + s + 1) = 2 ^ (2 * t + s + 1 + e) := by
      rw [← pow_add]; congr 1; omega
    rwa [h1]
  exact (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 2) e)).mp hmul_dvd'

end Helpers

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1.H1 := by
  intro u c z _p _q hu6 _hc697 hz_prime hz_odd _huc _hu2 hc_odd _hc16 _hr _hp _hq _hpq _hpc _hqc
    _hmod8 _hz3 heq
  obtain ⟨k, hk⟩ := hz_odd
  have hk1 : 1 ≤ k := by
    have hz2 : 2 ≤ z := hz_prime.two_le
    omega
  -- Step 1: Gaussian integer coprime z-th power factoring of ⟨u^2, 1⟩ * ⟨u^2, -1⟩ = c^z
  let α : GaussianInt := ⟨(u : ℤ) ^ 2, 1⟩
  have hnorm : α.norm = (c : ℤ) ^ z := by
    rw [Zsqrtd.norm_def]; dsimp only [α]
    have hZ : 1 + (u : ℤ) ^ 4 = (c : ℤ) ^ z := by exact_mod_cast heq
    linear_combination hZ
  have hprod : α * star α = (c : GaussianInt) ^ z := by
    rw [← Zsqrtd.norm_eq_mul_conj, hnorm, Int.cast_pow, Int.cast_natCast]
  have hcop_α : IsCoprime α (star α) := by
    have h2 : (α - star α) * (⟨0, -1⟩ : GaussianInt) = (2 : GaussianInt) := by
      apply Zsqrtd.ext
      · simp only [Zsqrtd.re_mul, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_star, Zsqrtd.im_star,
          Zsqrtd.re_ofNat, α]; ring
      · simp only [Zsqrtd.im_mul, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_star, Zsqrtd.im_star,
          Zsqrtd.im_ofNat, α]; ring
    have hcop2c : IsCoprime (2 : ℤ) ((c : ℤ) ^ z) := by
      have h1 := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_two_left.mpr hc_odd).pow_right z)
      simpa only [Nat.cast_ofNat, Nat.cast_pow] using h1
    obtain ⟨c1, c2, hc⟩ := hcop2c
    have hcG : (c1 : GaussianInt) * (2 : GaussianInt) +
        (c2 : GaussianInt) * (c : GaussianInt) ^ z = 1 := by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat,
        Int.cast_one] using congrArg (Int.cast (R := GaussianInt)) hc
    rw [← h2, ← hprod] at hcG
    exact ⟨(c1 : GaussianInt) * ⟨0, -1⟩ + (c2 : GaussianInt) * star α,
      -((c1 : GaussianInt) * ⟨0, -1⟩), by linear_combination hcG⟩
  let _ := IsBezout.toGCDDomain GaussianInt
  obtain ⟨w, e, he⟩ := exists_associated_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr hcop_α.isRelPrime) hprod
  obtain ⟨u₀, hu₀⟩ := gaussian_unit_is_odd_pow (gaussian_unit_cases e.isUnit) ⟨k, hk⟩
  let w₁ : GaussianInt := w * u₀
  have hw₁_pow : w₁ ^ z = α := by
    dsimp only [w₁]; rw [mul_pow, hu₀]; exact he
  set a : ℤ := w₁.re
  set b : ℤ := w₁.im
  have hw₁_eq : w₁ = ⟨a, b⟩ := by apply Zsqrtd.ext <;> rfl
  rw [hw₁_eq] at hw₁_pow
  -- Step 2: b ∈ {1, -1}, 2 ∣ a, and a ≠ 0
  have hdvd_ab := z1_odd_pow_dvd a b k
  rw [← hk, hw₁_pow] at hdvd_ab
  have ha_dvd : a ∣ (u : ℤ) ^ 2 := hdvd_ab.1
  have hb_dvd : b ∣ 1 := hdvd_ab.2
  have hb2 : b ^ 2 = 1 := by
    obtain ⟨q, hq⟩ := hb_dvd
    have : b = 1 ∨ b = -1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hq.symm with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    rcases this with h | h <;> rw [h] <;> norm_num
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0] at ha_dvd
    obtain ⟨q, hq⟩ := ha_dvd
    rw [zero_mul] at hq
    have hu_pos : (0 : ℤ) < (u : ℤ) := by omega
    have : (0 : ℤ) < (u : ℤ) ^ 2 := pow_pos hu_pos 2
    omega
  have ha_even : 2 ∣ a := by
    have hwnorm : (⟨a, b⟩ : GaussianInt).norm ^ z = (c : ℤ) ^ z := by
      rw [← z1_norm_pow, hw₁_pow, hnorm]
    have hnn := Zsqrtd.norm_nonneg (by decide : (-1 : ℤ) ≤ 0) (⟨a, b⟩ : GaussianInt)
    have hnat : (⟨a, b⟩ : GaussianInt).norm.natAbs ^ z = c ^ z := by
      have h1 := congrArg Int.natAbs hwnorm
      simpa only [Int.natAbs_pow, Int.natAbs_natCast] using h1
    have habs : (⟨a, b⟩ : GaussianInt).norm.natAbs = c :=
      (Nat.pow_left_inj (by omega : z ≠ 0)).mp hnat
    have hsq : a ^ 2 + b ^ 2 = (c : ℤ) := by
      have h1 : (⟨a, b⟩ : GaussianInt).norm = (c : ℤ) := by rw [← Int.natAbs_of_nonneg hnn, habs]
      rw [Zsqrtd.norm_def] at h1; linear_combination h1
    have hc_mod : (c : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hc_odd
    have ha2_mod : a ^ 2 % 2 = 0 := by omega
    have ha_mod : a % 2 = 0 := by
      by_contra hne
      have h1 : a % 2 = 1 := by omega
      have h2 := Int.mul_emod a a 2
      rw [h1] at h2
      rw [sq] at ha2_mod
      omega
    exact ⟨a / 2, by omega⟩
  -- Step 3: Exact imaginary-part binomial expansion & mod-4 sign lock
  have him_eq : (1 : ℤ) =
      b * ∑ r ∈ Finset.range (k + 1),
        (-1) ^ (k - r) * a ^ (2 * r) * (((2 * k + 1).choose (2 * r) : ℕ) : ℤ) := by
    have h1 := congrArg Zsqrtd.im hw₁_pow
    rw [hk, z1_im_odd_pow_unit_b hb2 k] at h1
    exact h1.symm
  have hpeel0 :
      (∑ r ∈ Finset.range (k + 1),
        (-1) ^ (k - r) * a ^ (2 * r) * (((2 * k + 1).choose (2 * r) : ℕ) : ℤ)) =
      (∑ r ∈ Finset.range k,
        (-1) ^ (k - (r + 1)) * a ^ (2 * (r + 1)) * (((2 * k + 1).choose (2 * (r + 1)) : ℕ) : ℤ)) +
      (-1) ^ k := by
    rw [Finset.sum_range_succ', Nat.sub_zero, mul_zero, pow_zero, mul_one,
      Nat.choose_zero_right, Nat.cast_one, mul_one]
  set S_tail : ℤ := ∑ r ∈ Finset.range k,
    (-1) ^ (k - (r + 1)) * a ^ (2 * (r + 1)) * (((2 * k + 1).choose (2 * (r + 1)) : ℕ) : ℤ)
  have h4_tail : (4 : ℤ) ∣ S_tail := by
    apply Finset.dvd_sum
    intro r _
    obtain ⟨a₀, ha₀⟩ := ha_even
    have h4a : (4 : ℤ) ∣ a ^ (2 * (r + 1)) := by
      rw [show 2 * (r + 1) = 2 + 2 * r by omega, pow_add, ha₀]
      exact ⟨a₀ ^ 2 * (2 * a₀) ^ (2 * r), by ring⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h4a _) _
  have hb_sign : b * (-1) ^ k = 1 := by
    have h1 : b * (-1) ^ k = 1 ∨ b * (-1) ^ k = -1 := by
      have hsq : (b * (-1) ^ k) ^ 2 = 1 := by
        rw [mul_pow, hb2, one_mul, ← pow_mul, mul_comm k 2, pow_mul,
          show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow]
      have hfac : (b * (-1) ^ k - 1) * (b * (-1) ^ k + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hfac with h | h <;> [left; right] <;> omega
    rcases h1 with h | h
    · exact h
    · exfalso
      obtain ⟨q, hq⟩ := h4_tail
      rw [hpeel0, mul_add] at him_eq
      change (1 : ℤ) = b * S_tail + b * (-1) ^ k at him_eq
      rw [h, hq] at him_eq
      have h4 : (2 : ℤ) = 4 * (b * q) := by linarith
      omega
  have hS_zero : S_tail = 0 := by
    rw [hpeel0, mul_add] at him_eq
    change (1 : ℤ) = b * S_tail + b * (-1) ^ k at him_eq
    rw [hb_sign] at him_eq
    have hb_ne : b ≠ 0 := by intro hb0; rw [hb0, zero_mul] at hb_sign; omega
    apply mul_left_cancel₀ hb_ne
    linarith
  -- Step 4: 2-adic valuation contradiction on S_tail = 0
  obtain ⟨t, m, hm_odd, ha_abs⟩ := exists_pow2_mul_odd a.natAbs (Int.natAbs_pos.mpr ha_ne)
  have ht1 : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, pow_zero, one_mul] at ha_abs
    obtain ⟨a₀, ha₀⟩ := ha_even
    have h2abs : 2 ∣ a.natAbs := ⟨a₀.natAbs, by rw [ha₀, Int.natAbs_mul]; rfl⟩
    rw [ha_abs] at h2abs
    obtain ⟨q, hq⟩ := h2abs
    obtain ⟨j, hj⟩ := hm_odd
    omega
  have hch2_pos : 0 < z.choose 2 := by
    have h3 : z * (z - 1) = 2 * z.choose 2 := by
      have h := succ_mul_choose_eq (z - 1) 1
      rw [show z - 1 + 1 = z by omega, Nat.choose_one_right] at h
      linarith
    have hge : 2 ≤ z * (z - 1) :=
      le_trans (by decide : 2 ≤ 3 * 2) (Nat.mul_le_mul (by omega) (by omega))
    omega
  obtain ⟨s, c₀, hc₀_odd, hch2_eq⟩ := exists_pow2_mul_odd (z.choose 2) hch2_pos
  set S_hi : ℤ := ∑ r ∈ Finset.range (k - 1),
    (-1) ^ (k - (r + 2)) * a ^ (2 * (r + 2)) * (((2 * k + 1).choose (2 * (r + 2)) : ℕ) : ℤ)
  have hpeel1 : S_tail =
      S_hi + (-1) ^ (k - 1) * a ^ 2 * (((2 * k + 1).choose 2 : ℕ) : ℤ) := by
    dsimp only [S_tail, S_hi]
    have hrg : Finset.range k = Finset.range ((k - 1) + 1) := by congr 1; omega
    rw [hrg, Finset.sum_range_succ']
  have h2_hi : (2 : ℤ) ^ (2 * t + s + 1) ∣ S_hi := by
    apply Finset.dvd_sum
    intro r _
    have h2t_a : (2 : ℤ) ^ t ∣ a := by
      have h1 : 2 ^ t ∣ a.natAbs := ⟨m, ha_abs⟩
      exact Int.ofNat_dvd_left.mpr h1
    have h2rt_a : (2 : ℤ) ^ (2 * (r + 2) * t) ∣ a ^ (2 * (r + 2)) := by
      rw [mul_comm (2 * (r + 2)) t, pow_mul]
      exact pow_dvd_pow_of_dvd h2t_a (2 * (r + 2))
    have hnat_dvd : 2 ^ (2 * t + s + 1) ∣ 2 ^ (2 * (r + 2) * t) * z.choose (2 * (r + 2)) :=
      two_adic_higher_term (by omega) ht1 (by omega) ⟨c₀, hch2_eq⟩
    have hint_dvd : (2 : ℤ) ^ (2 * t + s + 1) ∣
        (2 : ℤ) ^ (2 * (r + 2) * t) * ((z.choose (2 * (r + 2)) : ℕ) : ℤ) := by
      exact_mod_cast hnat_dvd
    have hterm_dvd : (2 : ℤ) ^ (2 * t + s + 1) ∣
        a ^ (2 * (r + 2)) * ((z.choose (2 * (r + 2)) : ℕ) : ℤ) :=
      dvd_trans hint_dvd (mul_dvd_mul_right h2rt_a _)
    rw [← hk]
    have hrearr : (-1) ^ (k - (r + 2)) * a ^ (2 * (r + 2)) * ((z.choose (2 * (r + 2)) : ℕ) : ℤ) =
        (-1) ^ (k - (r + 2)) * (a ^ (2 * (r + 2)) * ((z.choose (2 * (r + 2)) : ℕ) : ℤ)) := by ring
    rw [hrearr]
    exact dvd_mul_of_dvd_right hterm_dvd _
  have h2_lead : (2 : ℤ) ^ (2 * t + s + 1) ∣
      (-1) ^ (k - 1) * a ^ 2 * (((2 * k + 1).choose 2 : ℕ) : ℤ) := by
    have hneg : (-1) ^ (k - 1) * a ^ 2 * (((2 * k + 1).choose 2 : ℕ) : ℤ) = -S_hi := by
      linarith [hS_zero, hpeel1]
    rw [hneg]
    exact dvd_neg.mpr h2_hi
  have h2_lead_nat : 2 ^ (2 * t + s + 1) ∣ a.natAbs ^ 2 * z.choose 2 := by
    have h1 := Int.ofNat_dvd_left.mp h2_lead
    have habs : ((-1 : ℤ) ^ (k - 1) * a ^ 2 * (((2 * k + 1).choose 2 : ℕ) : ℤ)).natAbs =
        a.natAbs ^ 2 * z.choose 2 := by
      rw [← hk, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
        show (-1 : ℤ).natAbs = 1 by decide, one_pow, one_mul, Int.natAbs_natCast]
    rwa [habs] at h1
  have hval_eq : a.natAbs ^ 2 * z.choose 2 = 2 ^ (2 * t + s) * (m ^ 2 * c₀) := by
    rw [ha_abs, hch2_eq, mul_pow, ← pow_mul, pow_add, show t * 2 = 2 * t by omega]
    ring
  rw [hval_eq, pow_succ] at h2_lead_nat
  have h2_odd : 2 ∣ m ^ 2 * c₀ := (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 2) (2 * t + s))).mp h2_lead_nat
  have hodd_prod : Odd (m ^ 2 * c₀) := (hm_odd.pow).mul hc₀_odd
  obtain ⟨q, hq⟩ := h2_odd
  obtain ⟨j, hj⟩ := hodd_prod
  omega
