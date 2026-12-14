import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H1.R1.H2.R1.H2.R1
-- of step BealConjecture.beal_conjecture.R2.H1.R1.H2.R1.H2
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Gaussian Integer `ℤ[i]` Odd-`k` Descent & 2-Adic Exponent Split Reduction of
`BealConjecture.beal_conjecture.R2.H1.R1.H2.R1.H2`

Proves unconditionally in `main`:
1. Since `0 < t` and `Nat.gcd x y = 2 ^ t`, writes `x = 2 * i`, `y = 2 * j` (`2 ≤ i, 2 ≤ j`,
   `Nat.gcd i j = 2 ^ (t - 1)`) and specializes the 2-adic congruence at `s = 1` to obtain
   `p % 8 = 1` unconditionally.
2. Applies Mathlib's `EuclideanDomain GaussianInt` (`Zsqrtd (-1)`) with zero-obstruction
   4-unit absorption (since `Odd k`, every unit `u ∈ {±1, ±i}` satisfies `u ^ 4 = 1`, hence
   `u = u ^ k` for `k % 4 = 1` and `u = (u ^ 3) ^ k` for `k % 4 = 3`) to factor
   `(a ^ i) ^ 2 + (b ^ j) ^ 2 = p ^ k` into coprime Gaussian coordinates `(u, v : ℤ)` with:
   * `IsCoprime u v`, `u ^ 2 + v ^ 2 = (p : ℤ)`,
   * `(⟨u, v⟩ : Zsqrtd (-1)) ^ k = ⟨(a : ℤ) ^ i, (b : ℤ) ^ j⟩`,
   * `u ∣ (a : ℤ) ^ i`, `v ∣ (b : ℤ) ^ j`, `u ≠ 0`, `v ≠ 0`,
   * `v % 2 = 1` (since `v ∣ b ^ j` and `Odd b`) and `(4 : ℤ) ∣ u` (since `p % 8 = 1` and
     `v ^ 2 % 8 = 1` forces `u ^ 2 % 8 = 0`).
3. Splits cleanly along the 2-adic exponent valuation `t`:
   * `H1` (`t = 1`, `Nat.Coprime i j`, `p % 8 = 1`): exact odd-`k` Gaussian `ℤ[i]` descent
     `(⟨u, v⟩ : Zsqrtd (-1)) ^ k ≠ ⟨(a : ℤ) ^ i, (b : ℤ) ^ j⟩` with `(4 : ℤ) ∣ u`, `v % 2 = 1`.
   * `H2` (`2 ≤ t`, `4 ∣ x ∧ 4 ∣ y`, `x = 4 * i'`, `y = 4 * j'`, `p % 16 = 1` from `s = 2`):
     exact odd-`k` fourth-power Gaussian `ℤ[i]` descent
     `(⟨u, v⟩ : Zsqrtd (-1)) ^ k ≠ ⟨((a : ℤ) ^ i') ^ 2, ((b : ℤ) ^ j') ^ 2⟩` with `p % 16 = 1`,
     `(4 : ℤ) ∣ u`, `v % 2 = 1`, `u ∣ ((a : ℤ) ^ i') ^ 2`, `v ∣ ((b : ℤ) ^ j') ^ 2`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H2_R1

/-- `t = 1` (`Nat.gcd x y = 2`, `Nat.Coprime i j`) branch of `R2.H1.R1.H2.R1.H2`:
unconditional `p % 8 = 1` and zero-unit odd-`k` Gaussian `ℤ[i]` descent
`(⟨u, v⟩ : Zsqrtd (-1)) ^ k ≠ ⟨(a : ℤ) ^ i, (b : ℤ) ^ j⟩` with `u^2 + v^2 = p`,
`(4 : ℤ) ∣ u`, `v % 2 = 1`, `u ∣ a^i`, and `v ∣ b^j`. -/
def H1 : Prop :=
  ∀ a b i j p k : ℕ, ∀ u v : ℤ,
    0 < a → 0 < b → 2 ≤ i → 2 ≤ j → 2 < k → Odd k →
    Nat.Coprime a b → Even a → Odd b →
    (¬ ∃ s : ℕ, 0 < s ∧ a = 2 ^ s) → (¬ ∃ s : ℕ, 0 < s ∧ b = 2 ^ s) →
    2 < p → p.Prime → p % 8 = 1 → Nat.Coprime i j →
    (∀ s : ℕ, 1 ≤ s → s + 2 ≤ 2 * i → 2 ^ s ∣ 2 * j → Nat.ModEq (2 ^ (s + 2)) p 1) →
    IsCoprime u v → u ^ 2 + v ^ 2 = (p : ℤ) → (4 : ℤ) ∣ u → v % 2 = 1 →
    u ≠ 0 → v ≠ 0 → u ∣ (a : ℤ) ^ i → v ∣ (b : ℤ) ^ j →
    (⟨u, v⟩ : Zsqrtd (-1)) ^ k ≠ ⟨(a : ℤ) ^ i, (b : ℤ) ^ j⟩

/-- `2 ≤ t` (`4 ∣ x ∧ 4 ∣ y`, `x = 4 * i'`, `y = 4 * j'`) branch of `R2.H1.R1.H2.R1.H2`:
unconditional `p % 16 = 1` (from `s = 2`) and zero-unit odd-`k` fourth-power Gaussian `ℤ[i]`
descent `(⟨u, v⟩ : Zsqrtd (-1)) ^ k ≠ ⟨((a : ℤ) ^ i') ^ 2, ((b : ℤ) ^ j') ^ 2⟩` with
`u^2 + v^2 = p`, `(4 : ℤ) ∣ u`, `v % 2 = 1`, `u ∣ (a^i')^2`, and `v ∣ (b^j')^2`. -/
def H2 : Prop :=
  ∀ a b i' j' p k t : ℕ, ∀ u v : ℤ,
    0 < a → 0 < b → 1 ≤ i' → 1 ≤ j' → 2 < k → Odd k → 2 ≤ t →
    Nat.Coprime a b → Even a → Odd b →
    (¬ ∃ s : ℕ, 0 < s ∧ a = 2 ^ s) → (¬ ∃ s : ℕ, 0 < s ∧ b = 2 ^ s) →
    2 < p → p.Prime → p % 16 = 1 → Nat.gcd i' j' = 2 ^ (t - 2) →
    (∀ s : ℕ, 1 ≤ s → s + 2 ≤ 4 * i' → 2 ^ s ∣ 4 * j' → Nat.ModEq (2 ^ (s + 2)) p 1) →
    IsCoprime u v → u ^ 2 + v ^ 2 = (p : ℤ) → (4 : ℤ) ∣ u → v % 2 = 1 →
    u ≠ 0 → v ≠ 0 → u ∣ ((a : ℤ) ^ i') ^ 2 → v ∣ ((b : ℤ) ^ j') ^ 2 →
    (⟨u, v⟩ : Zsqrtd (-1)) ^ k ≠ ⟨((a : ℤ) ^ i') ^ 2, ((b : ℤ) ^ j') ^ 2⟩

section Helpers

private theorem z1_norm_pow (w : GaussianInt) : ∀ n : ℕ, (w ^ n).norm = w.norm ^ n := by
  intro n
  induction n with
  | zero => rw [pow_zero, pow_zero, Zsqrtd.norm_one]
  | succ k ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]

private theorem z1_odd_pow_dvd (X Y : ℤ) : ∀ k : ℕ,
    X ∣ ((⟨X, Y⟩ : Zsqrtd (-1)) ^ (2 * k + 1)).re ∧
    Y ∣ ((⟨X, Y⟩ : Zsqrtd (-1)) ^ (2 * k + 1)).im := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨⟨rx, hrx⟩, ⟨ry, hry⟩⟩ := ih
    set R : ℤ := ((⟨X, Y⟩ : Zsqrtd (-1)) ^ (2 * k + 1)).re
    set I : ℤ := ((⟨X, Y⟩ : Zsqrtd (-1)) ^ (2 * k + 1)).im
    have hpow : (⟨X, Y⟩ : Zsqrtd (-1)) ^ (2 * (k + 1) + 1) =
        (⟨X, Y⟩ : Zsqrtd (-1)) ^ (2 * k + 1) * ((⟨X, Y⟩ : Zsqrtd (-1)) * ⟨X, Y⟩) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, sq]
    rw [hpow]
    constructor
    · refine ⟨rx * (X ^ 2 - Y ^ 2) - 2 * I * Y, ?_⟩
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
      dsimp only [R, I] at hrx ⊢
      linear_combination (X ^ 2 - Y ^ 2) * hrx
    · refine ⟨2 * R * X + ry * (X ^ 2 - Y ^ 2), ?_⟩
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
      dsimp only [R, I] at hry ⊢
      linear_combination (X ^ 2 - Y ^ 2) * hry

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

private theorem gaussian_unit_pow4 {u : GaussianInt}
    (hu : u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) : u ^ 4 = 1 := by
  have h4 : u ^ 4 = (u * u) * (u * u) := by ring
  rw [h4]
  rcases hu with rfl | rfl | rfl | rfl
  · ring
  · ring
  · apply Zsqrtd.ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_one]; ring
    · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.im_one]; ring
  · apply Zsqrtd.ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_one]; ring
    · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.im_one]; ring

private theorem gaussian_odd_pow_descent {M N p k : ℕ} (hp_prime : p.Prime) (hp : Odd p)
    (hk_odd : Odd k) (hcop : M.Coprime N) (heq : M ^ 2 + N ^ 2 = p ^ k) :
    ∃ u v : ℤ, IsCoprime u v ∧ u ^ 2 + v ^ 2 = (p : ℤ) ∧
      u ∣ (M : ℤ) ∧ v ∣ (N : ℤ) ∧
      (⟨u, v⟩ : Zsqrtd (-1)) ^ k = ⟨(M : ℤ), (N : ℤ)⟩ := by
  have hk_pos : 0 < k := hk_odd.pos
  let z : GaussianInt := ⟨(M : ℤ), (N : ℤ)⟩
  have hnorm : z.norm = (p : ℤ) ^ k := by
    rw [Zsqrtd.norm_def]; dsimp only [z]
    have hZ : (M : ℤ) ^ 2 + (N : ℤ) ^ 2 = (p : ℤ) ^ k := by exact_mod_cast heq
    linarith
  have hprod : z * star z = (p : GaussianInt) ^ k := by
    rw [← Zsqrtd.norm_eq_mul_conj, hnorm, Int.cast_pow, Int.cast_natCast]
  have hcop_z : IsCoprime z (star z) := by
    have h2m : z + star z = ((2 * (M : ℤ) : ℤ) : GaussianInt) := by
      apply Zsqrtd.ext
      · simp only [Zsqrtd.re_add, Zsqrtd.re_star, Zsqrtd.re_intCast, z]; ring
      · simp only [Zsqrtd.im_add, Zsqrtd.im_star, Zsqrtd.im_intCast, z]; ring
    have h2n : (z - star z) * (⟨0, -1⟩ : GaussianInt) = ((2 * (N : ℤ) : ℤ) : GaussianInt) := by
      apply Zsqrtd.ext
      · simp only [Zsqrtd.re_mul, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_star, Zsqrtd.im_star,
          Zsqrtd.re_intCast, z]; ring
      · simp only [Zsqrtd.im_mul, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_star, Zsqrtd.im_star,
          Zsqrtd.im_intCast, z]; ring
    obtain ⟨a1, a2, ha⟩ := Nat.isCoprime_iff_coprime.mpr hcop
    have h2_lin : ((a1 : GaussianInt) + (a2 : GaussianInt) * ⟨0, -1⟩) * z +
        ((a1 : GaussianInt) - (a2 : GaussianInt) * ⟨0, -1⟩) * star z = (2 : GaussianInt) := by
      have h1 : (a1 : GaussianInt) * ((2 * (M : ℤ) : ℤ) : GaussianInt) +
          (a2 : GaussianInt) * ((2 * (N : ℤ) : ℤ) : GaussianInt) = (2 : GaussianInt) := by
        have hZ : a1 * (2 * (M : ℤ)) + a2 * (2 * (N : ℤ)) = 2 := by linear_combination 2 * ha
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using
          congrArg (Int.cast (R := GaussianInt)) hZ
      rw [← h2m, ← h2n] at h1
      linear_combination h1
    have hcop2p : IsCoprime (2 : ℤ) ((p : ℤ) ^ k) := by
      have h1 := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_two_left.mpr hp).pow_right k)
      simpa only [Nat.cast_ofNat, Nat.cast_pow] using h1
    obtain ⟨c1, c2, hc⟩ := hcop2p
    have hcG : (c1 : GaussianInt) * (2 : GaussianInt) +
        (c2 : GaussianInt) * (p : GaussianInt) ^ k = 1 := by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat,
        Int.cast_one] using congrArg (Int.cast (R := GaussianInt)) hc
    rw [← h2_lin, ← hprod] at hcG
    exact ⟨(c1 : GaussianInt) * ((a1 : GaussianInt) + (a2 : GaussianInt) * ⟨0, -1⟩) +
      (c2 : GaussianInt) * star z,
      (c1 : GaussianInt) * ((a1 : GaussianInt) - (a2 : GaussianInt) * ⟨0, -1⟩), by
        linear_combination hcG⟩
  let _ := IsBezout.toGCDDomain GaussianInt
  obtain ⟨w0, eu, heu⟩ := exists_associated_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr hcop_z.isRelPrime) hprod
  have he := gaussian_unit_cases eu.isUnit
  have he4 := gaussian_unit_pow4 he
  have heN : (eu : GaussianInt).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) (eu : GaussianInt)).mpr eu.isUnit
  have hw0N : w0.norm = (p : ℤ) := by
    have h1 := congrArg Zsqrtd.norm heu
    rw [Zsqrtd.norm_mul, z1_norm_pow, heN, mul_one, hnorm] at h1
    have hnat : w0.norm.natAbs ^ k = p ^ k := by
      have h2 := congrArg Int.natAbs h1
      simpa only [Int.natAbs_pow, Int.natAbs_natCast] using h2
    have habs : w0.norm.natAbs = p := (Nat.pow_left_inj hk_pos.ne').mp hnat
    have hnn := Zsqrtd.norm_nonneg (by decide : (-1 : ℤ) ≤ 0) w0
    omega
  have he_abs : ∃ e0 : GaussianInt, e0.norm = 1 ∧ e0 ^ k = (eu : GaussianInt) := by
    have hk4 : k % 4 = 1 ∨ k % 4 = 3 := by obtain ⟨m, rfl⟩ := hk_odd; omega
    rcases hk4 with h1 | h3
    · refine ⟨(eu : GaussianInt), heN, ?_⟩
      have hk_eq : k = 4 * (k / 4) + 1 := by omega
      rw [hk_eq, pow_add, pow_mul, he4, one_pow, one_mul, pow_one]
    · refine ⟨(eu : GaussianInt) ^ 3, by rw [z1_norm_pow, heN, one_pow], ?_⟩
      have h3k : 3 * k = 4 * (3 * (k / 4) + 2) + 1 := by omega
      rw [← pow_mul, h3k, pow_add, pow_mul, he4, one_pow, one_mul, pow_one]
  obtain ⟨e0, he0N, he0_pow⟩ := he_abs
  set w : GaussianInt := w0 * e0
  have hw_pow : w ^ k = ⟨(M : ℤ), (N : ℤ)⟩ := by
    dsimp only [w]; rw [mul_pow, he0_pow]; exact heu
  have hsq : w.re ^ 2 + w.im ^ 2 = (p : ℤ) := by
    have h1 : w.norm = (p : ℤ) := by
      dsimp only [w]; rw [Zsqrtd.norm_mul, hw0N, he0N, mul_one]
    rw [Zsqrtd.norm_def] at h1; linarith
  have hcop_w : IsCoprime w.re w.im := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqr : (q : ℤ) ∣ w.re := dvd_trans (Int.ofNat_dvd.mpr hqd) (Int.gcd_dvd_left _ _)
    have hqi : (q : ℤ) ∣ w.im := dvd_trans (Int.ofNat_dvd.mpr hqd) (Int.gcd_dvd_right _ _)
    obtain ⟨kr, hkr⟩ := hqr
    obtain ⟨ki, hki⟩ := hqi
    have hqp : (q : ℤ) ^ 2 ∣ (p : ℤ) := ⟨kr ^ 2 + ki ^ 2, by rw [← hsq, hkr, hki]; ring⟩
    have hq2p : q ^ 2 ∣ p := Int.natCast_dvd_natCast.mp (by simpa only [Nat.cast_pow] using hqp)
    have hq_eq_p : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp (dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hq2p)
    rw [hq_eq_p] at hq2p
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp_prime.pos hq2p
    have hp2 := hp_prime.two_le
    nlinarith
  have hw_eq : (⟨w.re, w.im⟩ : Zsqrtd (-1)) = w := by apply Zsqrtd.ext <;> rfl
  have hdvd := z1_odd_pow_dvd w.re w.im (k / 2)
  have hk_eq : 2 * (k / 2) + 1 = k := by obtain ⟨m, rfl⟩ := hk_odd; omega
  rw [hk_eq, hw_eq, hw_pow] at hdvd
  exact ⟨w.re, w.im, hcop_w, hsq, hdvd.1, hdvd.2, by rw [hw_eq]; exact hw_pow⟩

private theorem four_dvd_of_sq_add_odd_sq_mod8 {u v : ℤ} {p : ℕ}
    (hp8 : p % 8 = 1) (hv_odd : v % 2 = 1) (hsq : u ^ 2 + v ^ 2 = (p : ℤ)) : (4 : ℤ) ∣ u := by
  have hv8 : v ^ 2 % 8 = 1 := by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, v = 2 * m + 1 := ⟨v / 2, by omega⟩
    obtain ⟨q, hq | hq⟩ : ∃ q : ℤ, m = 2 * q ∨ m = 2 * q + 1 := ⟨m / 2, by omega⟩
    · have h1 : v ^ 2 = 8 * (2 * q ^ 2 + q) + 1 := by rw [hm, hq]; ring
      omega
    · have h1 : v ^ 2 = 8 * (2 * q ^ 2 + 3 * q + 1) + 1 := by rw [hm, hq]; ring
      omega
  have hu4 : u % 4 = 0 := by
    obtain ⟨q, hq⟩ : ∃ q : ℤ, u = 4 * q + u % 4 := ⟨u / 4, by omega⟩
    have hr : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
    rcases hr with h | h | h | h
    · exact h
    · exfalso; have h1 : u ^ 2 = 8 * (2 * q ^ 2 + q) + 1 := by rw [hq, h]; ring
      omega
    · exfalso; have h1 : u ^ 2 = 8 * (2 * q ^ 2 + 2 * q) + 4 := by rw [hq, h]; ring
      omega
    · exfalso; have h1 : u ^ 2 = 8 * (2 * q ^ 2 + 3 * q + 1) + 1 := by rw [hq, h]; ring
      omega
  exact ⟨u / 4, by omega⟩

end Helpers

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 a b x y p k t ha hb hx hy hk hab ha_ev hb_odd hna hnb hp2 hp_prime ht hgcd hk_odd
    hmod heq
  have h2_gcd : 2 ∣ Nat.gcd x y := by
    rw [hgcd]
    exact dvd_pow_self 2 (by omega)
  obtain ⟨i, hx_eq⟩ := h2_gcd.trans (Nat.gcd_dvd_left x y)
  obtain ⟨j, hy_eq⟩ := h2_gcd.trans (Nat.gcd_dvd_right x y)
  have hi2 : 2 ≤ i := by omega
  have hj2 : 2 ≤ j := by omega
  have hgcd_ij : Nat.gcd i j = 2 ^ (t - 1) := by
    have h1 : 2 * Nat.gcd i j = 2 * 2 ^ (t - 1) := by
      rw [← Nat.gcd_mul_left, ← hx_eq, ← hy_eq, hgcd, ← pow_succ', show t - 1 + 1 = t by omega]
    omega
  have hp8 : p % 8 = 1 := by
    have h := hmod 1 (le_refl 1) (by omega) (by rw [pow_one, hy_eq]; exact dvd_mul_right 2 j)
    change p % 8 = 1 % 8 at h
    omega
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  have hsq_eq : (a ^ i) ^ 2 + (b ^ j) ^ 2 = p ^ k := by
    rw [← pow_mul, ← pow_mul, show i * 2 = x by omega, show j * 2 = y by omega]
    exact heq
  obtain ⟨u, v, huv_cop, huv_sq, hu_dvd, hv_dvd, heqG⟩ :=
    gaussian_odd_pow_descent hp_prime hp_odd hk_odd (hab.pow i j) hsq_eq
  have hu_ne0 : u ≠ 0 := by
    intro h0; rw [h0, zero_dvd_iff] at hu_dvd
    have : 0 < a ^ i := pow_pos ha i
    omega
  have hv_ne0 : v ≠ 0 := by
    intro h0; rw [h0, zero_dvd_iff] at hv_dvd
    have : 0 < b ^ j := pow_pos hb j
    omega
  have hv_odd : v % 2 = 1 := by
    obtain ⟨c, hc⟩ := hv_dvd
    have hbj_odd : ((b ^ j : ℕ) : ℤ) % 2 = 1 := by
      exact_mod_cast Nat.odd_iff.mp hb_odd.pow
    by_contra h0
    have hv0 : v % 2 = 0 := by omega
    obtain ⟨v0, hv0'⟩ : ∃ v0 : ℤ, v = 2 * v0 := ⟨v / 2, by omega⟩
    rw [hv0'] at hc
    have : ((b ^ j : ℕ) : ℤ) = 2 * (v0 * c) := by linear_combination hc
    omega
  have h4u : (4 : ℤ) ∣ u := four_dvd_of_sq_add_odd_sq_mod8 hp8 hv_odd huv_sq
  have hu_dvd' : u ∣ (a : ℤ) ^ i := by simpa only [Nat.cast_pow] using hu_dvd
  have hv_dvd' : v ∣ (b : ℤ) ^ j := by simpa only [Nat.cast_pow] using hv_dvd
  have heqG' : (⟨u, v⟩ : Zsqrtd (-1)) ^ k = ⟨(a : ℤ) ^ i, (b : ℤ) ^ j⟩ := by
    simpa only [Nat.cast_pow] using heqG
  by_cases ht1 : t = 1
  · have hij_cop : Nat.Coprime i j := by
      change Nat.gcd i j = 1
      rw [hgcd_ij, ht1]; rfl
    rw [hx_eq, hy_eq] at hmod
    exact h1 a b i j p k u v ha hb hi2 hj2 hk hk_odd hab ha_ev hb_odd hna hnb hp2 hp_prime hp8
      hij_cop hmod huv_cop huv_sq h4u hv_odd hu_ne0 hv_ne0 hu_dvd' hv_dvd' heqG'
  · have ht2 : 2 ≤ t := by omega
    have h2_ij : 2 ∣ Nat.gcd i j := by
      rw [hgcd_ij]
      exact dvd_pow_self 2 (by omega)
    obtain ⟨i', hi'_eq⟩ := h2_ij.trans (Nat.gcd_dvd_left i j)
    obtain ⟨j', hj'_eq⟩ := h2_ij.trans (Nat.gcd_dvd_right i j)
    have hi'1 : 1 ≤ i' := by omega
    have hj'1 : 1 ≤ j' := by omega
    have hx4 : x = 4 * i' := by omega
    have hy4 : y = 4 * j' := by omega
    have hgcd_i'j' : Nat.gcd i' j' = 2 ^ (t - 2) := by
      have h1 : 2 * Nat.gcd i' j' = 2 * 2 ^ (t - 2) := by
        rw [← Nat.gcd_mul_left, ← hi'_eq, ← hj'_eq, hgcd_ij, ← pow_succ',
          show t - 2 + 1 = t - 1 by omega]
      omega
    have hp16 : p % 16 = 1 := by
      have h := hmod 2 (by decide) (by omega) (by rw [hy4]; exact ⟨j', by ring⟩)
      change p % 16 = 1 % 16 at h
      omega
    have ha_sq : (a : ℤ) ^ i = ((a : ℤ) ^ i') ^ 2 := by
      rw [hi'_eq, mul_comm, pow_mul]
    have hb_sq : (b : ℤ) ^ j = ((b : ℤ) ^ j') ^ 2 := by
      rw [hj'_eq, mul_comm, pow_mul]
    rw [hx4, hy4] at hmod
    rw [ha_sq] at hu_dvd' heqG'
    rw [hb_sq] at hv_dvd' heqG'
    exact h2 a b i' j' p k t u v ha hb hi'1 hj'1 hk hk_odd ht2 hab ha_ev hb_odd hna hnb hp2
      hp_prime hp16 hgcd_i'j' hmod huv_cop huv_sq h4u hv_odd hu_ne0 hv_ne0 hu_dvd' hv_dvd' heqG'

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H2_R1
