import OMAReductions.R_arxiv_2404_04085_R1_H1_R2
import Mathlib

-- Step arxiv-2404.04085.R1.H1.R2.H2: modular-forms bridge for candidateFour (depth 1).
-- Complete self-contained formal power series proof in Q[[q]]:
-- 1. Ramanujan ODEs for E_2, E_4, E_6 via a single finite-sum bijection on a*x + b*y = n.
-- 2. Logarithmic derivative theta(hauptmodul) = hauptmodul * phiZero from finite partial products.
-- 3. Algebraic identities linking E_4, E_4(q^2), E_6, E_6(q^2), phiZero, hauptmodul via 4x4
--    differential closure of the Ramanujan ODE system (det(n I - M_0) = n^2 (n - 1) (n - 2)).
-- 4. Clausen/hypergeometric identity (F(w))^2 = phiZero for w = t/(1 + 64 t) via the 2nd-order
--    hypergeometric ODE and Wronskian uniqueness (2 * phiZero * theta(W) = 3 * theta(phiZero) * W).
-- 5. Integrality of P(w) over Z[[q]] from the pairwise binomial divisibility hypothesis h1,
--    giving theta(P(w)) = candidateFour and hence HasMagneticDepth 1 candidateFour with D = 1.

namespace OMA.A2404H2

open OMA.S_arxiv_2404_04085
open Finset

/-! ### Section 1: The formal derivation `theta = X * d/dX` on `QSeries` -/

noncomputable def theta (f : QSeries) : QSeries :=
  PowerSeries.X * PowerSeries.derivative ℚ f

lemma coeff_theta (f : QSeries) (n : ℕ) :
    PowerSeries.coeff n (theta f) = (n : ℚ) * PowerSeries.coeff n f := by
  cases n with
  | zero =>
    simp [theta]
  | succ n =>
    rw [theta, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

@[simp] lemma constantCoeff_theta (f : QSeries) :
    PowerSeries.constantCoeff (theta f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_theta]
  simp

lemma theta_zero : theta 0 = 0 := by
  simp [theta]

lemma theta_one : theta 1 = 0 := by
  simp [theta, PowerSeries.derivative_one]

lemma theta_C (c : ℚ) : theta (PowerSeries.C c) = 0 := by
  simp [theta, PowerSeries.derivative_C]

lemma theta_X : theta (PowerSeries.X : QSeries) = PowerSeries.X := by
  simp [theta, PowerSeries.derivative_X]

lemma theta_add (f g : QSeries) : theta (f + g) = theta f + theta g := by
  simp [theta, map_add, mul_add]

lemma theta_sub (f g : QSeries) : theta (f - g) = theta f - theta g := by
  simp [theta, map_sub, mul_sub]

lemma theta_neg (f : QSeries) : theta (-f) = -theta f := by
  simp [theta, map_neg]

lemma theta_smul (c : ℚ) (f : QSeries) : theta (c • f) = c • theta f := by
  simp [theta, map_smul, mul_smul_comm]

lemma ofNat_eq_C (k : ℕ) [k.AtLeastTwo] :
    (OfNat.ofNat k : QSeries) = PowerSeries.C (OfNat.ofNat k : ℚ) :=
  (map_ofNat (PowerSeries.C : ℚ →+* QSeries) k).symm

lemma theta_ofNat (k : ℕ) [k.AtLeastTwo] : theta (OfNat.ofNat k : QSeries) = 0 := by
  rw [ofNat_eq_C k, theta_C]

lemma theta_natCast_mul (k : ℕ) (f : QSeries) : theta ((k : QSeries) * f) = (k : QSeries) * theta f := by
  have hk : (k : QSeries) = PowerSeries.C (k : ℚ) := (map_natCast (PowerSeries.C : ℚ →+* QSeries) k).symm
  rw [hk, theta, Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul, theta]
  ring

lemma theta_ofNat_mul (k : ℕ) [k.AtLeastTwo] (f : QSeries) :
    theta (OfNat.ofNat k * f) = OfNat.ofNat k * theta f := by
  rw [ofNat_eq_C k, theta, Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul, theta]
  ring

lemma theta_intCast_mul (k : ℤ) (f : QSeries) : theta ((k : QSeries) * f) = (k : QSeries) * theta f := by
  have hk : (k : QSeries) = PowerSeries.C (k : ℚ) := (map_intCast (PowerSeries.C : ℚ →+* QSeries) k).symm
  rw [hk, theta, Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul, theta]
  ring

lemma theta_mul (f g : QSeries) : theta (f * g) = theta f * g + f * theta g := by
  rw [theta, Derivation.leibniz, smul_eq_mul, smul_eq_mul, theta, theta]
  ring

lemma theta_pow (f : QSeries) (k : ℕ) :
    theta (f ^ k) = (k : QSeries) * f ^ (k - 1) * theta f := by
  rw [theta, PowerSeries.derivative_pow, theta]
  ring

lemma theta_inv (f : QSeries) : theta f⁻¹ = -(f⁻¹) ^ 2 * theta f := by
  rw [theta, PowerSeries.derivative_inv', theta]
  ring

lemma theta_subst {f g : QSeries} (hg : PowerSeries.HasSubst g) :
    theta (f.subst g) = (PowerSeries.derivative ℚ f).subst g * theta g := by
  rw [theta, PowerSeries.derivative_subst hg, theta]
  ring

noncomputable def exp2 (f : QSeries) : QSeries :=
  PowerSeries.expand 2 (by decide) f

lemma coeff_exp2 (f : QSeries) (n : ℕ) :
    PowerSeries.coeff n (exp2 f) = if 2 ∣ n then PowerSeries.coeff (n / 2) f else 0 :=
  PowerSeries.coeff_expand 2 (by decide) f

lemma constantCoeff_exp2 (f : QSeries) :
    PowerSeries.constantCoeff (exp2 f) = PowerSeries.constantCoeff f :=
  PowerSeries.constantCoeff_expand 2 (by decide) f

lemma exp2_add (f g : QSeries) : exp2 (f + g) = exp2 f + exp2 g := map_add _ _ _
lemma exp2_sub (f g : QSeries) : exp2 (f - g) = exp2 f - exp2 g := map_sub _ _ _
lemma exp2_mul (f g : QSeries) : exp2 (f * g) = exp2 f * exp2 g := map_mul _ _ _
lemma exp2_pow (f : QSeries) (k : ℕ) : exp2 (f ^ k) = (exp2 f) ^ k := map_pow _ _ _
lemma exp2_natCast_mul (k : ℕ) (f : QSeries) : exp2 ((k : QSeries) * f) = (k : QSeries) * exp2 f := by
  simp [exp2]

lemma exp2_ofNat_mul (k : ℕ) [k.AtLeastTwo] (f : QSeries) :
    exp2 (OfNat.ofNat k * f) = OfNat.ofNat k * exp2 f := by
  rw [exp2, map_mul, map_ofNat]
  rfl

lemma theta_exp2 (f : QSeries) : theta (exp2 f) = 2 * exp2 (theta f) := by
  ext n
  rw [coeff_theta, coeff_exp2]
  have h2 : PowerSeries.coeff n (2 * exp2 (theta f)) = 2 * PowerSeries.coeff n (exp2 (theta f)) := by
    rw [ofNat_eq_C 2, PowerSeries.coeff_C_mul]
  rw [h2, coeff_exp2]
  split_ifs with hd
  · rw [coeff_theta]
    obtain ⟨m, rfl⟩ := hd
    simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    push_cast
    ring
  · ring

lemma coeff_mul_of_lt_zero (f g : QSeries) (n : ℕ)
    (hg : ∀ k < n, PowerSeries.coeff k g = 0) :
    PowerSeries.coeff n (f * g) = PowerSeries.constantCoeff f * PowerSeries.coeff n g := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, n)]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hj : j < n := by
      rcases eq_or_ne j n with rfl | hjn
      · exfalso; apply hne; ext <;> omega
      · omega
    rw [hg j hj, mul_zero]
  · intro h0
    exfalso
    exact h0 (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n))

lemma coeff_mul_eq_zero_of_lt_zero (f g : QSeries) (n : ℕ) (hn : 0 < n)
    (hf : ∀ k < n, PowerSeries.coeff k f = 0)
    (hg : ∀ k < n, PowerSeries.coeff k g = 0) :
    PowerSeries.coeff n (f * g) = 0 := by
  rw [coeff_mul_of_lt_zero f g n hg, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    hf 0 hn, zero_mul]

lemma coeff_theta_mul_of_lt_zero (f g : QSeries) (n : ℕ)
    (hg : ∀ k < n, PowerSeries.coeff k g = 0) :
    PowerSeries.coeff n (f * theta g) =
      PowerSeries.constantCoeff f * (n : ℚ) * PowerSeries.coeff n g := by
  rw [coeff_mul_of_lt_zero f (theta g) n (fun k hk => by rw [coeff_theta, hg k hk, mul_zero]),
    coeff_theta]
  ring

/-! ### Section 2: Elementary Faulhaber sums, HOSW bijection, and Ramanujan ODEs -/

lemma sum_range_pow_1 (d : ℕ) :
    ∑ x ∈ Finset.range d, (x : ℚ) = (d : ℚ) * ((d : ℚ) - 1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_pow_2 (d : ℕ) :
    ∑ x ∈ Finset.range d, (x : ℚ) ^ 2 = (d : ℚ) * ((d : ℚ) - 1) * (2 * (d : ℚ) - 1) / 6 := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_pow_3 (d : ℕ) :
    ∑ x ∈ Finset.range d, (x : ℚ) ^ 3 = (d : ℚ) ^ 2 * ((d : ℚ) - 1) ^ 2 / 4 := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_pow_4 (d : ℕ) :
    ∑ x ∈ Finset.range d, (x : ℚ) ^ 4 =
      (d : ℚ) * ((d : ℚ) - 1) * (2 * (d : ℚ) - 1) * (3 * (d : ℚ) ^ 2 - 3 * (d : ℚ) - 1) / 30 := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_pow_5 (d : ℕ) :
    ∑ x ∈ Finset.range d, (x : ℚ) ^ 5 =
      (d : ℚ) ^ 2 * ((d : ℚ) - 1) ^ 2 * (2 * (d : ℚ) ^ 2 - 2 * (d : ℚ) - 1) / 12 := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_pow_6 (d : ℕ) :
    ∑ x ∈ Finset.range d, (x : ℚ) ^ 6 =
      (d : ℚ) * ((d : ℚ) - 1) * (2 * (d : ℚ) - 1) *
        (3 * (d : ℚ) ^ 4 - 6 * (d : ℚ) ^ 3 + 3 * (d : ℚ) + 1) / 42 := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma range_eq_insert_Ioo (d : ℕ) (hd : 0 < d) :
    Finset.range d = insert 0 (Finset.Ioo 0 d) := by
  ext x
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
  omega

lemma sum_Ioo_pow_eq_range (d k : ℕ) (hd : 0 < d) (hk : 0 < k) :
    ∑ x ∈ Finset.Ioo 0 d, (x : ℚ) ^ k = ∑ x ∈ Finset.range d, (x : ℚ) ^ k := by
  rw [range_eq_insert_Ioo d hd, Finset.sum_insert (by simp)]
  simp [Nat.ne_of_gt hk]

lemma sum_Ioo_const (d : ℕ) (hd : 0 < d) (c : ℚ) :
    ∑ _x ∈ Finset.Ioo 0 d, c = ((d : ℚ) - 1) * c := by
  rw [Finset.sum_const, Nat.card_Ioo, Nat.sub_zero, nsmul_eq_mul]
  have : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  rw [this]

lemma sum_Ioo_f2 (d : ℕ) (hd : 0 < d) :
    ∑ x ∈ Finset.Ioo 0 d,
      ((x : ℚ) ^ 2 + (x : ℚ) * ((d - x : ℕ) : ℚ) + ((d - x : ℕ) : ℚ) ^ 2) =
      (5 * (d : ℚ) ^ 3 - 6 * (d : ℚ) ^ 2 + (d : ℚ)) / 6 := by
  have hrew : ∀ x ∈ Finset.Ioo 0 d,
      (x : ℚ) ^ 2 + (x : ℚ) * ((d - x : ℕ) : ℚ) + ((d - x : ℕ) : ℚ) ^ 2 =
        (d : ℚ) ^ 2 - (d : ℚ) * (x : ℚ) + (x : ℚ) ^ 2 := by
    intro x hx
    rw [Finset.mem_Ioo] at hx
    rw [Nat.cast_sub (le_of_lt hx.2)]
    ring
  rw [Finset.sum_congr rfl hrew]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_Ioo_const d hd,
    show ∑ x ∈ Finset.Ioo 0 d, (x : ℚ) = ∑ x ∈ Finset.Ioo 0 d, (x : ℚ) ^ 1 by simp,
    sum_Ioo_pow_eq_range d 1 hd one_pos,
    sum_Ioo_pow_eq_range d 2 hd (by decide)]
  simp only [pow_one]
  rw [sum_range_pow_1, sum_range_pow_2]
  ring

lemma sum_Ioo_f4 (d : ℕ) (hd : 0 < d) :
    ∑ x ∈ Finset.Ioo 0 d,
      ((x : ℚ) ^ 2 + (x : ℚ) * ((d - x : ℕ) : ℚ) + ((d - x : ℕ) : ℚ) ^ 2) ^ 2 =
      (21 * (d : ℚ) ^ 5 - 30 * (d : ℚ) ^ 4 + 10 * (d : ℚ) ^ 3 - (d : ℚ)) / 30 := by
  have hrew : ∀ x ∈ Finset.Ioo 0 d,
      ((x : ℚ) ^ 2 + (x : ℚ) * ((d - x : ℕ) : ℚ) + ((d - x : ℕ) : ℚ) ^ 2) ^ 2 =
        (d : ℚ) ^ 4 - 2 * (d : ℚ) ^ 3 * (x : ℚ) + 3 * (d : ℚ) ^ 2 * (x : ℚ) ^ 2 -
          2 * (d : ℚ) * (x : ℚ) ^ 3 + (x : ℚ) ^ 4 := by
    intro x hx
    rw [Finset.mem_Ioo] at hx
    rw [Nat.cast_sub (le_of_lt hx.2)]
    ring
  rw [Finset.sum_congr rfl hrew]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_Ioo_const d hd,
    show ∑ x ∈ Finset.Ioo 0 d, (x : ℚ) = ∑ x ∈ Finset.Ioo 0 d, (x : ℚ) ^ 1 by simp,
    sum_Ioo_pow_eq_range d 1 hd one_pos,
    sum_Ioo_pow_eq_range d 2 hd (by decide),
    sum_Ioo_pow_eq_range d 3 hd (by decide),
    sum_Ioo_pow_eq_range d 4 hd (by decide)]
  simp only [pow_one]
  rw [sum_range_pow_1, sum_range_pow_2, sum_range_pow_3, sum_range_pow_4]
  ring

lemma sum_Ioo_f6a (d : ℕ) (hd : 0 < d) :
    ∑ x ∈ Finset.Ioo 0 d,
      (x : ℚ) ^ 2 * ((d - x : ℕ) : ℚ) ^ 2 * ((x : ℚ) + ((d - x : ℕ) : ℚ)) ^ 2 =
      ((d : ℚ) ^ 7 - (d : ℚ) ^ 3) / 30 := by
  have hrew : ∀ x ∈ Finset.Ioo 0 d,
      (x : ℚ) ^ 2 * ((d - x : ℕ) : ℚ) ^ 2 * ((x : ℚ) + ((d - x : ℕ) : ℚ)) ^ 2 =
        (d : ℚ) ^ 4 * (x : ℚ) ^ 2 - 2 * (d : ℚ) ^ 3 * (x : ℚ) ^ 3 +
          (d : ℚ) ^ 2 * (x : ℚ) ^ 4 := by
    intro x hx
    rw [Finset.mem_Ioo] at hx
    rw [Nat.cast_sub (le_of_lt hx.2)]
    ring
  rw [Finset.sum_congr rfl hrew]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_Ioo_pow_eq_range d 2 hd (by decide),
    sum_Ioo_pow_eq_range d 3 hd (by decide),
    sum_Ioo_pow_eq_range d 4 hd (by decide),
    sum_range_pow_2, sum_range_pow_3, sum_range_pow_4]
  ring

lemma sum_Ioo_f6b (d : ℕ) (hd : 0 < d) :
    ∑ x ∈ Finset.Ioo 0 d,
      ((x : ℚ) ^ 2 + (x : ℚ) * ((d - x : ℕ) : ℚ) + ((d - x : ℕ) : ℚ) ^ 2) ^ 3 =
      (249 * (d : ℚ) ^ 7 - 420 * (d : ℚ) ^ 6 + 210 * (d : ℚ) ^ 5 -
        49 * (d : ℚ) ^ 3 + 10 * (d : ℚ)) / 420 := by
  have hrew : ∀ x ∈ Finset.Ioo 0 d,
      ((x : ℚ) ^ 2 + (x : ℚ) * ((d - x : ℕ) : ℚ) + ((d - x : ℕ) : ℚ) ^ 2) ^ 3 =
        (d : ℚ) ^ 6 - 3 * (d : ℚ) ^ 5 * (x : ℚ) + 6 * (d : ℚ) ^ 4 * (x : ℚ) ^ 2 -
          7 * (d : ℚ) ^ 3 * (x : ℚ) ^ 3 + 6 * (d : ℚ) ^ 2 * (x : ℚ) ^ 4 -
          3 * (d : ℚ) * (x : ℚ) ^ 5 + (x : ℚ) ^ 6 := by
    intro x hx
    rw [Finset.mem_Ioo] at hx
    rw [Nat.cast_sub (le_of_lt hx.2)]
    ring
  rw [Finset.sum_congr rfl hrew]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_Ioo_const d hd,
    show ∑ x ∈ Finset.Ioo 0 d, (x : ℚ) = ∑ x ∈ Finset.Ioo 0 d, (x : ℚ) ^ 1 by simp,
    sum_Ioo_pow_eq_range d 1 hd one_pos,
    sum_Ioo_pow_eq_range d 2 hd (by decide),
    sum_Ioo_pow_eq_range d 3 hd (by decide),
    sum_Ioo_pow_eq_range d 4 hd (by decide),
    sum_Ioo_pow_eq_range d 5 hd (by decide),
    sum_Ioo_pow_eq_range d 6 hd (by decide)]
  simp only [pow_one]
  rw [sum_range_pow_1, sum_range_pow_2, sum_range_pow_3, sum_range_pow_4,
    sum_range_pow_5, sum_range_pow_6]
  ring

def quadSet (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 n) ×ˢ ((Finset.Icc 1 n) ×ˢ ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)))).filter
    (fun p => p.1 * p.2.2.1 + p.2.1 * p.2.2.2 = n)

lemma mem_quadSet {n a b x y : ℕ} :
    (a, b, x, y) ∈ quadSet n ↔
      1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ x ∧ 1 ≤ y ∧ a * x + b * y = n := by
  simp only [quadSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩, ⟨hx1, _⟩, ⟨hy1, _⟩⟩, h⟩
    exact ⟨ha1, hb1, hx1, hy1, h⟩
  · rintro ⟨ha1, hb1, hx1, hy1, h⟩
    have hax : a * x ≤ n := by omega
    have hby : b * y ≤ n := by omega
    have ha : a ≤ n := le_trans (Nat.le_mul_of_pos_right a (by omega)) hax
    have hx : x ≤ n := le_trans (Nat.le_mul_of_pos_left x (by omega)) hax
    have hb : b ≤ n := le_trans (Nat.le_mul_of_pos_right b (by omega)) hby
    have hy : y ≤ n := le_trans (Nat.le_mul_of_pos_left y (by omega)) hby
    exact ⟨⟨⟨ha1, ha⟩, ⟨hb1, hb⟩, ⟨hx1, hx⟩, ⟨hy1, hy⟩⟩, h⟩

lemma sum_quadSet_mul_pow (n r s : ℕ) :
    ∑ p ∈ quadSet n, (p.2.2.1 : ℚ) ^ r * (p.2.2.2 : ℚ) ^ s =
      ∑ k ∈ Finset.Ioo 0 n, divisorPowerSum r k * divisorPowerSum s (n - k) := by
  have hsigma :
      ∑ k ∈ Finset.Ioo 0 n, divisorPowerSum r k * divisorPowerSum s (n - k) =
        ∑ q ∈ (Finset.Ioo 0 n).sigma (fun k => k.divisors ×ˢ (n - k).divisors),
          (q.2.1 : ℚ) ^ r * (q.2.2 : ℚ) ^ s := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [divisorPowerSum, divisorPowerSum, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hsigma]
  refine Finset.sum_bij
    (fun p _ => ⟨p.1 * p.2.2.1, (p.2.2.1, p.2.2.2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, x, y⟩ hp
    rw [mem_quadSet] at hp
    rcases hp with ⟨ha, hb, hx, hy, heq⟩
    simp only [Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_product, Nat.mem_divisors]
    have hax : 0 < a * x := Nat.mul_pos (by omega) (by omega)
    have hby : 0 < b * y := Nat.mul_pos (by omega) (by omega)
    have hsub : n - a * x = b * y := by omega
    refine ⟨⟨hax, by omega⟩, ⟨⟨⟨a, mul_comm a x⟩, Nat.ne_of_gt hax⟩, ?_⟩⟩
    rw [hsub]
    exact ⟨⟨b, mul_comm b y⟩, Nat.ne_of_gt hby⟩
  · rintro ⟨a1, b1, x1, y1⟩ hp1 ⟨a2, b2, x2, y2⟩ hp2 h
    rw [mem_quadSet] at hp1 hp2
    have h1 : a1 * x1 = a2 * x2 := congrArg Sigma.fst h
    have h2 : (x1, y1) = (x2, y2) := by
      have := eq_of_heq (Sigma.mk.inj h).2
      exact this
    have hx : x1 = x2 := congrArg Prod.fst h2
    have hy : y1 = y2 := congrArg Prod.snd h2
    subst hx; subst hy
    have ha : a1 = a2 := Nat.eq_of_mul_eq_mul_right (by omega) h1
    have hb : b1 = b2 := Nat.eq_of_mul_eq_mul_right (by omega) (by linarith : b1 * y1 = b2 * y1)
    subst ha; subst hb; rfl
  · rintro ⟨k, ⟨x, y⟩⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_product, Nat.mem_divisors] at hq
    rcases hq with ⟨⟨hk0, hkn⟩, ⟨⟨hxd, _⟩, ⟨hyd, _⟩⟩⟩
    obtain ⟨a, ha⟩ := hxd
    obtain ⟨b, hb⟩ := hyd
    have hx0 : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; simp at ha; omega)
    have hy0 : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; omega)
    have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at ha; omega)
    have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; omega)
    have hax : a * x = k := by rw [mul_comm]; exact ha.symm
    have hby : b * y = n - k := by rw [mul_comm]; exact hb.symm
    refine ⟨(a, b, x, y), mem_quadSet.mpr ⟨ha0, hb0, hx0, hy0, by omega⟩, ?_⟩
    simp only [Sigma.mk.inj_iff]
    exact ⟨hax, heq_of_eq rfl⟩
  · rintro ⟨a, b, x, y⟩ _
    rfl

lemma hosw_bijection (n : ℕ) (f : ℤ → ℤ → ℚ) :
    ∑ p ∈ (quadSet n).filter (fun p => p.2.1 < p.1), f (p.2.2.1 : ℤ) (p.2.2.2 : ℤ) =
      ∑ p ∈ (quadSet n).filter (fun p => p.2.2.1 < p.2.2.2),
        f (p.2.2.1 : ℤ) ((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ)) := by
  refine Finset.sum_bij
    (fun p _ => (p.1 - p.2.1, p.2.1, p.2.2.1, p.2.2.1 + p.2.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, x, y⟩ hp
    simp only [Finset.mem_filter, mem_quadSet] at hp ⊢
    rcases hp with ⟨⟨ha, hb, hx, hy, heq⟩, hba⟩
    refine ⟨⟨by omega, hb, hx, by omega, ?_⟩, by omega⟩
    have hmul : (a - b) * x + b * (x + y) = a * x + b * y := by
      have : (a - b) * x + b * x = a * x := by
        rw [← add_mul, Nat.sub_add_cancel (le_of_lt hba)]
      linarith
    omega
  · rintro ⟨a1, b1, x1, y1⟩ hp1 ⟨a2, b2, x2, y2⟩ hp2 h
    simp only [Finset.mem_filter, mem_quadSet] at hp1 hp2
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hab, hb, hx, hxy⟩
    subst hb; subst hx
    have hy : y1 = y2 := by omega
    have ha : a1 = a2 := by omega
    subst ha; subst hy; rfl
  · rintro ⟨a, b, x, y⟩ hp
    simp only [Finset.mem_filter, mem_quadSet] at hp
    rcases hp with ⟨⟨ha, hb, hx, hy, heq⟩, hxy⟩
    refine ⟨(a + b, b, x, y - x), ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_quadSet]
      refine ⟨⟨by omega, hb, hx, by omega, ?_⟩, by omega⟩
      have hmul : (a + b) * x + b * (y - x) = a * x + b * y := by
        have : b * x + b * (y - x) = b * y := by
          rw [← mul_add, Nat.add_sub_cancel' (le_of_lt hxy)]
        linarith
      omega
    · simp only [Prod.mk.injEq]
      exact ⟨by omega, trivial, trivial, by omega⟩
  · rintro ⟨a, b, x, y⟩ _
    push_cast
    ring_nf

lemma sum_quadSet_symm (n : ℕ) (g : ℕ × ℕ × ℕ × ℕ → ℚ) :
    ∑ p ∈ (quadSet n).filter (fun p => p.1 < p.2.1), g p =
      ∑ p ∈ (quadSet n).filter (fun p => p.2.1 < p.1), g (p.2.1, p.1, p.2.2.2, p.2.2.1) := by
  refine Finset.sum_bij (fun p _ => (p.2.1, p.1, p.2.2.2, p.2.2.1)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, x, y⟩ hp
    simp only [Finset.mem_filter, mem_quadSet] at hp ⊢
    rcases hp with ⟨⟨ha, hb, hx, hy, heq⟩, hlt⟩
    exact ⟨⟨hb, ha, hy, hx, by linarith⟩, hlt⟩
  · rintro ⟨a1, b1, x1, y1⟩ _ ⟨a2, b2, x2, y2⟩ _ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
  · rintro ⟨a, b, x, y⟩ hp
    simp only [Finset.mem_filter, mem_quadSet] at hp
    rcases hp with ⟨⟨ha, hb, hx, hy, heq⟩, hlt⟩
    refine ⟨(b, a, y, x), ?_, rfl⟩
    simp only [Finset.mem_filter, mem_quadSet]
    exact ⟨⟨hb, ha, hy, hx, by linarith⟩, hlt⟩
  · rintro ⟨a, b, x, y⟩ _; rfl

lemma sum_quadSet_symm_xy (n : ℕ) (g : ℕ × ℕ × ℕ × ℕ → ℚ) :
    ∑ p ∈ (quadSet n).filter (fun p => p.2.2.2 < p.2.2.1), g p =
      ∑ p ∈ (quadSet n).filter (fun p => p.2.2.1 < p.2.2.2), g (p.2.1, p.1, p.2.2.2, p.2.2.1) := by
  refine Finset.sum_bij (fun p _ => (p.2.1, p.1, p.2.2.2, p.2.2.1)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, x, y⟩ hp
    simp only [Finset.mem_filter, mem_quadSet] at hp ⊢
    rcases hp with ⟨⟨ha, hb, hx, hy, heq⟩, hlt⟩
    exact ⟨⟨hb, ha, hy, hx, by linarith⟩, hlt⟩
  · rintro ⟨a1, b1, x1, y1⟩ _ ⟨a2, b2, x2, y2⟩ _ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
  · rintro ⟨a, b, x, y⟩ hp
    simp only [Finset.mem_filter, mem_quadSet] at hp
    rcases hp with ⟨⟨ha, hb, hx, hy, heq⟩, hlt⟩
    refine ⟨(b, a, y, x), ?_, rfl⟩
    simp only [Finset.mem_filter, mem_quadSet]
    exact ⟨⟨hb, ha, hy, hx, by linarith⟩, hlt⟩
  · rintro ⟨a, b, x, y⟩ _; rfl

lemma sum_quadSet_eq_ab (n : ℕ) (f : ℤ → ℤ → ℚ) :
    ∑ p ∈ (quadSet n).filter (fun p => p.1 = p.2.1), f (p.2.2.1 : ℤ) (p.2.2.2 : ℤ) =
      ∑ d ∈ n.divisors, ∑ x ∈ Finset.Ioo 0 d, f (x : ℤ) ((d - x : ℕ) : ℤ) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p _ => ⟨p.2.2.1 + p.2.2.2, p.2.2.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, x, y⟩ hp
    simp only [Finset.mem_filter, mem_quadSet] at hp
    rcases hp with ⟨⟨ha, hb, hx, hy, heq⟩, rfl⟩
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_Ioo]
    have hn0 : n ≠ 0 := by nlinarith
    refine ⟨⟨⟨a, by linarith⟩, hn0⟩, ⟨by omega, by omega⟩⟩
  · rintro ⟨a1, b1, x1, y1⟩ hp1 ⟨a2, b2, x2, y2⟩ hp2 h
    simp only [Finset.mem_filter, mem_quadSet] at hp1 hp2
    rcases hp1 with ⟨⟨ha1, _, hx1, hy1, heq1⟩, rfl⟩
    rcases hp2 with ⟨⟨ha2, _, hx2, hy2, heq2⟩, rfl⟩
    have hd : x1 + y1 = x2 + y2 := congrArg Sigma.fst h
    have hx : x1 = x2 := eq_of_heq (Sigma.mk.inj h).2
    subst hx
    have hy : y1 = y2 := by omega
    subst hy
    have ha : a1 = a2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < x1 + y1) (by linarith)
    subst ha; rfl
  · rintro ⟨d, x⟩ hq
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_Ioo] at hq
    rcases hq with ⟨⟨⟨a, ha⟩, hn0⟩, ⟨hx0, hxd⟩⟩
    have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at ha; omega)
    refine ⟨(a, a, x, d - x), ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_quadSet]
      refine ⟨⟨ha0, ha0, hx0, by omega, ?_⟩, trivial⟩
      have : a * x + a * (d - x) = a * d := by
        rw [← mul_add, Nat.add_sub_cancel' (le_of_lt hxd)]
      linarith
    · simp only [Sigma.mk.inj_iff]
      exact ⟨by omega, heq_of_eq rfl⟩
  · rintro ⟨a, b, x, y⟩ _
    simp only [Nat.add_sub_cancel_left]

lemma sum_quadSet_eq_xy (n : ℕ) (f : ℤ → ℤ → ℚ) :
    ∑ p ∈ (quadSet n).filter (fun p => p.2.2.1 = p.2.2.2), f (p.2.2.1 : ℤ) 0 =
      ∑ e ∈ n.divisors, ((n / e - 1 : ℕ) : ℚ) * f (e : ℤ) 0 := by
  have hrhs :
      ∑ e ∈ n.divisors, ((n / e - 1 : ℕ) : ℚ) * f (e : ℤ) 0 =
        ∑ q ∈ n.divisors.sigma (fun e => Finset.Ioo 0 (n / e)), f (q.1 : ℤ) 0 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only
    rw [Finset.sum_const, Nat.card_Ioo, Nat.sub_zero, nsmul_eq_mul]
  rw [hrhs]
  refine Finset.sum_bij (fun p _ => ⟨p.2.2.1, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, x, y⟩ hp
    simp only [Finset.mem_filter, mem_quadSet] at hp
    rcases hp with ⟨⟨ha, hb, hx, hy, heq⟩, rfl⟩
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_Ioo]
    have hn0 : n ≠ 0 := by nlinarith
    have hdiv : n / x = a + b := by
      have : (a + b) * x = n := by linarith
      rw [← this, Nat.mul_div_cancel _ (by omega)]
    exact ⟨⟨⟨a + b, by linarith⟩, hn0⟩, ⟨by omega, by omega⟩⟩
  · rintro ⟨a1, b1, x1, y1⟩ hp1 ⟨a2, b2, x2, y2⟩ hp2 h
    simp only [Finset.mem_filter, mem_quadSet] at hp1 hp2
    rcases hp1 with ⟨⟨ha1, hb1, hx1, hy1, heq1⟩, rfl⟩
    rcases hp2 with ⟨⟨ha2, hb2, hx2, hy2, heq2⟩, rfl⟩
    have hx : x1 = x2 := congrArg Sigma.fst h
    have ha : a1 = a2 := eq_of_heq (Sigma.mk.inj h).2
    subst hx; subst ha
    have hb : b1 = b2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < x1) (by linarith)
    subst hb; rfl
  · rintro ⟨e, a⟩ hq
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_Ioo] at hq
    rcases hq with ⟨⟨hdvd, hn0⟩, ⟨ha0, hae⟩⟩
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hdvd; omega)
    have hne : (n / e) * e = n := Nat.div_mul_cancel hdvd
    refine ⟨(a, n / e - a, e, e), ?_, rfl⟩
    simp only [Finset.mem_filter, mem_quadSet]
    refine ⟨⟨ha0, by omega, he0, he0, ?_⟩, trivial⟩
    have : a * e + (n / e - a) * e = (n / e) * e := by
      rw [← add_mul, Nat.add_sub_cancel' (le_of_lt hae)]
    linarith
  · rintro ⟨a, b, x, y⟩ _; rfl

lemma sum_filter_trichotomy {α : Type*} (s : Finset α) (u v : α → ℕ) (h : α → ℚ) :
    ∑ p ∈ s, h p =
      (∑ p ∈ s.filter (fun p => v p < u p), h p) +
      (∑ p ∈ s.filter (fun p => u p = v p), h p) +
      (∑ p ∈ s.filter (fun p => u p < v p), h p) := by
  have h1 : ∑ p ∈ s, h p =
      (∑ p ∈ s.filter (fun p => u p < v p), h p) +
      (∑ p ∈ s.filter (fun p => ¬ u p < v p), h p) :=
    (Finset.sum_filter_add_sum_filter_not s (fun p => u p < v p) h).symm
  have h2 : ∑ p ∈ s.filter (fun p => ¬ u p < v p), h p =
      (∑ p ∈ (s.filter (fun p => ¬ u p < v p)).filter (fun p => u p = v p), h p) +
      (∑ p ∈ (s.filter (fun p => ¬ u p < v p)).filter (fun p => ¬ u p = v p), h p) :=
    (Finset.sum_filter_add_sum_filter_not _ (fun p => u p = v p) h).symm
  have hf1 : (s.filter (fun p => ¬ u p < v p)).filter (fun p => u p = v p) =
      s.filter (fun p => u p = v p) := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
  have hf2 : (s.filter (fun p => ¬ u p < v p)).filter (fun p => ¬ u p = v p) =
      s.filter (fun p => v p < u p) := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, by omega⟩, fun h => ⟨⟨h.1, by omega⟩, by omega⟩⟩
  rw [h1, h2, hf1, hf2]
  ring

lemma hosw_master (n : ℕ) (f : ℤ → ℤ → ℚ)
    (hsym : ∀ x y : ℤ, f y x = f x y)
    (hdiff : ∀ x y : ℤ, f x (y - x) = f y (x - y)) :
    ∑ p ∈ quadSet n, (f (p.2.2.1 : ℤ) (p.2.2.2 : ℤ) -
        f (p.2.2.1 : ℤ) ((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ))) =
      (∑ d ∈ n.divisors, ∑ x ∈ Finset.Ioo 0 d, f (x : ℤ) ((d - x : ℕ) : ℤ)) -
      (∑ e ∈ n.divisors, ((n / e - 1 : ℕ) : ℚ) * f (e : ℤ) 0) := by
  rw [Finset.sum_sub_distrib]
  have hL : ∑ p ∈ quadSet n, f (p.2.2.1 : ℤ) (p.2.2.2 : ℤ) =
      2 * (∑ p ∈ (quadSet n).filter (fun p => p.2.1 < p.1), f (p.2.2.1 : ℤ) (p.2.2.2 : ℤ)) +
      (∑ p ∈ (quadSet n).filter (fun p => p.1 = p.2.1), f (p.2.2.1 : ℤ) (p.2.2.2 : ℤ)) := by
    rw [sum_filter_trichotomy (quadSet n) (fun p => p.1) (fun p => p.2.1)]
    have hlt := sum_quadSet_symm n (fun p => f (p.2.2.1 : ℤ) (p.2.2.2 : ℤ))
    have hcongr :
        ∑ p ∈ (quadSet n).filter (fun p => p.2.1 < p.1), f (p.2.2.2 : ℤ) (p.2.2.1 : ℤ) =
          ∑ p ∈ (quadSet n).filter (fun p => p.2.1 < p.1), f (p.2.2.1 : ℤ) (p.2.2.2 : ℤ) :=
      Finset.sum_congr rfl fun p _ => hsym _ _
    rw [hlt, hcongr]
    ring
  have hR : ∑ p ∈ quadSet n, f (p.2.2.1 : ℤ) ((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ)) =
      2 * (∑ p ∈ (quadSet n).filter (fun p => p.2.2.1 < p.2.2.2),
            f (p.2.2.1 : ℤ) ((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ))) +
      (∑ p ∈ (quadSet n).filter (fun p => p.2.2.1 = p.2.2.2), f (p.2.2.1 : ℤ) 0) := by
    rw [sum_filter_trichotomy (quadSet n) (fun p => p.2.2.2) (fun p => p.2.2.1)]
    have hgt := sum_quadSet_symm_xy n (fun p => f (p.2.2.1 : ℤ) ((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ)))
    have hcongr :
        ∑ p ∈ (quadSet n).filter (fun p => p.2.2.1 < p.2.2.2),
            f (p.2.2.2 : ℤ) ((p.2.2.1 : ℤ) - (p.2.2.2 : ℤ)) =
          ∑ p ∈ (quadSet n).filter (fun p => p.2.2.1 < p.2.2.2),
            f (p.2.2.1 : ℤ) ((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ)) :=
      Finset.sum_congr rfl fun p _ => (hdiff _ _).symm
    have heq_f :
        (quadSet n).filter (fun p => p.2.2.2 = p.2.2.1) =
          (quadSet n).filter (fun p => p.2.2.1 = p.2.2.2) := by
      ext p; simp only [Finset.mem_filter, eq_comm]
    have heq_s :
        ∑ p ∈ (quadSet n).filter (fun p => p.2.2.1 = p.2.2.2),
            f (p.2.2.1 : ℤ) ((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ)) =
          ∑ p ∈ (quadSet n).filter (fun p => p.2.2.1 = p.2.2.2), f (p.2.2.1 : ℤ) 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_filter] at hp
      rw [hp.2, sub_self]
    rw [hgt, hcongr, heq_f, heq_s]
    ring
  rw [hL, hR, hosw_bijection n f, sum_quadSet_eq_ab n f, sum_quadSet_eq_xy n f]
  ring

lemma sum_divisors_quot_sub_one (n k : ℕ) (hk : 1 ≤ k) :
    ∑ e ∈ n.divisors, ((n / e - 1 : ℕ) : ℚ) * (e : ℚ) ^ k =
      (n : ℚ) * divisorPowerSum (k - 1) n - divisorPowerSum k n := by
  rw [divisorPowerSum, divisorPowerSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Nat.mem_divisors] at he
  have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at he)
  have hne_pos : 1 ≤ n / e := by
    have : 0 < n := Nat.pos_of_ne_zero he.2
    exact Nat.div_pos (Nat.le_of_dvd this he.1) he0
  have hmul : ((n / e : ℕ) : ℚ) * (e : ℚ) = (n : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel he.1
  rw [Nat.cast_sub hne_pos, Nat.cast_one]
  have hpow : (e : ℚ) ^ k = (e : ℚ) * (e : ℚ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.add_sub_of_le hk, pow_add, pow_one]
  rw [sub_mul, one_mul, hpow, ← mul_assoc, hmul]

lemma conv_1_1 (n : ℕ) :
    12 * ∑ k ∈ Finset.Ioo 0 n, divisorPowerSum 1 k * divisorPowerSum 1 (n - k) =
      5 * divisorPowerSum 3 n + (1 - 6 * (n : ℚ)) * divisorPowerSum 1 n := by
  have hm := hosw_master n (fun x y : ℤ => ((x : ℚ) ^ 2 + (x : ℚ) * (y : ℚ) + (y : ℚ) ^ 2))
    (fun x y => by ring) (fun x y => by push_cast; ring)
  have hL :
      ∑ p ∈ quadSet n,
        (((p.2.2.1 : ℚ) ^ 2 + (p.2.2.1 : ℚ) * (p.2.2.2 : ℚ) + (p.2.2.2 : ℚ) ^ 2) -
         ((p.2.2.1 : ℚ) ^ 2 + (p.2.2.1 : ℚ) * (((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ) : ℤ) : ℚ) +
          (((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ) : ℤ) : ℚ) ^ 2)) =
      2 * ∑ k ∈ Finset.Ioo 0 n, divisorPowerSum 1 k * divisorPowerSum 1 (n - k) := by
    rw [← sum_quadSet_mul_pow n 1 1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast; ring
  have hR1 :
      ∑ d ∈ n.divisors, ∑ x ∈ Finset.Ioo 0 d,
        ((x : ℚ) ^ 2 + (x : ℚ) * ((d - x : ℕ) : ℚ) + ((d - x : ℕ) : ℚ) ^ 2) =
      (5 * divisorPowerSum 3 n - 6 * divisorPowerSum 2 n + divisorPowerSum 1 n) / 6 := by
    have hcongr :
        ∑ d ∈ n.divisors, ∑ x ∈ Finset.Ioo 0 d,
          ((x : ℚ) ^ 2 + (x : ℚ) * ((d - x : ℕ) : ℚ) + ((d - x : ℕ) : ℚ) ^ 2) =
        ∑ d ∈ n.divisors, (5 * (d : ℚ) ^ 3 - 6 * (d : ℚ) ^ 2 + (d : ℚ)) / 6 :=
      Finset.sum_congr rfl fun d hd =>
        sum_Ioo_f2 d (Nat.pos_of_mem_divisors hd)
    rw [hcongr, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    simp [divisorPowerSum]
  have hR2 :
      ∑ e ∈ n.divisors, ((n / e - 1 : ℕ) : ℚ) * ((e : ℚ) ^ 2 + (e : ℚ) * 0 + 0 ^ 2) =
        (n : ℚ) * divisorPowerSum 1 n - divisorPowerSum 2 n := by
    have h := sum_divisors_quot_sub_one n 2 (by decide)
    simpa [add_zero, mul_zero, zero_pow (by decide : 2 ≠ 0)] using h
  have hcast : ∀ p : ℕ × ℕ × ℕ × ℕ,
      (((p.2.2.1 : ℤ) : ℚ) ^ 2 + ((p.2.2.1 : ℤ) : ℚ) * ((p.2.2.2 : ℤ) : ℚ) + ((p.2.2.2 : ℤ) : ℚ) ^ 2) =
        ((p.2.2.1 : ℚ) ^ 2 + (p.2.2.1 : ℚ) * (p.2.2.2 : ℚ) + (p.2.2.2 : ℚ) ^ 2) := fun _ => by simp
  simp only [Int.cast_natCast, Int.cast_zero] at hm
  rw [hL, hR1, hR2] at hm
  linarith

lemma conv_symm (n r s : ℕ) :
    ∑ k ∈ Finset.Ioo 0 n, divisorPowerSum r k * divisorPowerSum s (n - k) =
      ∑ k ∈ Finset.Ioo 0 n, divisorPowerSum s k * divisorPowerSum r (n - k) := by
  refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Ioo] at hk ⊢; omega
  · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Ioo] at hk1 hk2; omega
  · intro k hk; rw [Finset.mem_Ioo] at hk; exact ⟨n - k, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk; rw [Finset.mem_Ioo] at hk; rw [Nat.sub_sub_self (le_of_lt hk.2), mul_comm]

lemma conv_1_3 (n : ℕ) :
    240 * ∑ k ∈ Finset.Ioo 0 n, divisorPowerSum 1 k * divisorPowerSum 3 (n - k) =
      21 * divisorPowerSum 5 n + 10 * (1 - 3 * (n : ℚ)) * divisorPowerSum 3 n -
        divisorPowerSum 1 n := by
  have hm := hosw_master n (fun x y : ℤ => ((x : ℚ) ^ 2 + (x : ℚ) * (y : ℚ) + (y : ℚ) ^ 2) ^ 2)
    (fun x y => by ring) (fun x y => by push_cast; ring)
  have hL :
      ∑ p ∈ quadSet n,
        (((p.2.2.1 : ℚ) ^ 2 + (p.2.2.1 : ℚ) * (p.2.2.2 : ℚ) + (p.2.2.2 : ℚ) ^ 2) ^ 2 -
         ((p.2.2.1 : ℚ) ^ 2 + (p.2.2.1 : ℚ) * (((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ) : ℤ) : ℚ) +
          (((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ) : ℤ) : ℚ) ^ 2) ^ 2) =
      8 * ∑ k ∈ Finset.Ioo 0 n, divisorPowerSum 1 k * divisorPowerSum 3 (n - k) := by
    have hsplit :
        ∑ p ∈ quadSet n,
          (((p.2.2.1 : ℚ) ^ 2 + (p.2.2.1 : ℚ) * (p.2.2.2 : ℚ) + (p.2.2.2 : ℚ) ^ 2) ^ 2 -
           ((p.2.2.1 : ℚ) ^ 2 + (p.2.2.1 : ℚ) * (((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ) : ℤ) : ℚ) +
            (((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ) : ℤ) : ℚ) ^ 2) ^ 2) =
        4 * (∑ p ∈ quadSet n, (p.2.2.1 : ℚ) ^ 3 * (p.2.2.2 : ℚ) ^ 1) +
        4 * (∑ p ∈ quadSet n, (p.2.2.1 : ℚ) ^ 1 * (p.2.2.2 : ℚ) ^ 3) := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      push_cast; ring
    rw [hsplit, sum_quadSet_mul_pow n 3 1, sum_quadSet_mul_pow n 1 3, conv_symm n 3 1]
    ring
  have hR1 :
      ∑ d ∈ n.divisors, ∑ x ∈ Finset.Ioo 0 d,
        ((x : ℚ) ^ 2 + (x : ℚ) * ((d - x : ℕ) : ℚ) + ((d - x : ℕ) : ℚ) ^ 2) ^ 2 =
      (21 * divisorPowerSum 5 n - 30 * divisorPowerSum 4 n +
        10 * divisorPowerSum 3 n - divisorPowerSum 1 n) / 30 := by
    have hcongr :
        ∑ d ∈ n.divisors, ∑ x ∈ Finset.Ioo 0 d,
          ((x : ℚ) ^ 2 + (x : ℚ) * ((d - x : ℕ) : ℚ) + ((d - x : ℕ) : ℚ) ^ 2) ^ 2 =
        ∑ d ∈ n.divisors,
          (21 * (d : ℚ) ^ 5 - 30 * (d : ℚ) ^ 4 + 10 * (d : ℚ) ^ 3 - (d : ℚ)) / 30 :=
      Finset.sum_congr rfl fun d hd =>
        sum_Ioo_f4 d (Nat.pos_of_mem_divisors hd)
    rw [hcongr, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    simp [divisorPowerSum]
  have hR2 :
      ∑ e ∈ n.divisors, ((n / e - 1 : ℕ) : ℚ) * ((e : ℚ) ^ 2 + (e : ℚ) * 0 + 0 ^ 2) ^ 2 =
        (n : ℚ) * divisorPowerSum 3 n - divisorPowerSum 4 n := by
    have h := sum_divisors_quot_sub_one n 4 (by decide)
    convert h using 2
    ring
  simp only [Int.cast_natCast, Int.cast_zero] at hm
  rw [hL, hR1, hR2] at hm
  linarith

lemma conv_3_3 (n : ℕ) :
    120 * ∑ k ∈ Finset.Ioo 0 n, divisorPowerSum 3 k * divisorPowerSum 3 (n - k) =
      divisorPowerSum 7 n - divisorPowerSum 3 n := by
  have hm := hosw_master n
    (fun x y : ℤ => (x : ℚ) ^ 2 * (y : ℚ) ^ 2 * ((x : ℚ) + (y : ℚ)) ^ 2)
    (fun x y => by ring) (fun x y => by push_cast; ring)
  have hL :
      ∑ p ∈ quadSet n,
        ((p.2.2.1 : ℚ) ^ 2 * (p.2.2.2 : ℚ) ^ 2 * ((p.2.2.1 : ℚ) + (p.2.2.2 : ℚ)) ^ 2 -
         (p.2.2.1 : ℚ) ^ 2 * (((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ) : ℤ) : ℚ) ^ 2 *
          ((p.2.2.1 : ℚ) + (((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ) : ℤ) : ℚ)) ^ 2) =
      4 * ∑ k ∈ Finset.Ioo 0 n, divisorPowerSum 3 k * divisorPowerSum 3 (n - k) := by
    rw [← sum_quadSet_mul_pow n 3 3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast; ring
  have hR1 :
      ∑ d ∈ n.divisors, ∑ x ∈ Finset.Ioo 0 d,
        (x : ℚ) ^ 2 * ((d - x : ℕ) : ℚ) ^ 2 * ((x : ℚ) + ((d - x : ℕ) : ℚ)) ^ 2 =
      (divisorPowerSum 7 n - divisorPowerSum 3 n) / 30 := by
    have hcongr :
        ∑ d ∈ n.divisors, ∑ x ∈ Finset.Ioo 0 d,
          (x : ℚ) ^ 2 * ((d - x : ℕ) : ℚ) ^ 2 * ((x : ℚ) + ((d - x : ℕ) : ℚ)) ^ 2 =
        ∑ d ∈ n.divisors, ((d : ℚ) ^ 7 - (d : ℚ) ^ 3) / 30 :=
      Finset.sum_congr rfl fun d hd =>
        sum_Ioo_f6a d (Nat.pos_of_mem_divisors hd)
    rw [hcongr, ← Finset.sum_div, Finset.sum_sub_distrib]
    simp [divisorPowerSum]
  have hR2 :
      ∑ e ∈ n.divisors, ((n / e - 1 : ℕ) : ℚ) * ((e : ℚ) ^ 2 * 0 ^ 2 * ((e : ℚ) + 0) ^ 2) = 0 := by
    simp
  simp only [Int.cast_natCast, Int.cast_zero] at hm
  rw [hL, hR1, hR2] at hm
  linarith

lemma conv_1_5_comb (n : ℕ) :
    12096 * (∑ k ∈ Finset.Ioo 0 n, divisorPowerSum 1 k * divisorPowerSum 5 (n - k)) -
      57600 * (∑ k ∈ Finset.Ioo 0 n, divisorPowerSum 3 k * divisorPowerSum 3 (n - k)) =
      (504 - 1008 * (n : ℚ)) * divisorPowerSum 5 n +
        480 * divisorPowerSum 3 n + 24 * divisorPowerSum 1 n := by
  have hm := hosw_master n (fun x y : ℤ => ((x : ℚ) ^ 2 + (x : ℚ) * (y : ℚ) + (y : ℚ) ^ 2) ^ 3)
    (fun x y => by ring) (fun x y => by push_cast; ring)
  have hL :
      ∑ p ∈ quadSet n,
        (((p.2.2.1 : ℚ) ^ 2 + (p.2.2.1 : ℚ) * (p.2.2.2 : ℚ) + (p.2.2.2 : ℚ) ^ 2) ^ 3 -
         ((p.2.2.1 : ℚ) ^ 2 + (p.2.2.1 : ℚ) * (((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ) : ℤ) : ℚ) +
          (((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ) : ℤ) : ℚ) ^ 2) ^ 3) =
      12 * (∑ k ∈ Finset.Ioo 0 n, divisorPowerSum 1 k * divisorPowerSum 5 (n - k)) +
        14 * (∑ k ∈ Finset.Ioo 0 n, divisorPowerSum 3 k * divisorPowerSum 3 (n - k)) := by
    have hsplit :
        ∑ p ∈ quadSet n,
          (((p.2.2.1 : ℚ) ^ 2 + (p.2.2.1 : ℚ) * (p.2.2.2 : ℚ) + (p.2.2.2 : ℚ) ^ 2) ^ 3 -
           ((p.2.2.1 : ℚ) ^ 2 + (p.2.2.1 : ℚ) * (((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ) : ℤ) : ℚ) +
            (((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ) : ℤ) : ℚ) ^ 2) ^ 3) =
        6 * (∑ p ∈ quadSet n, (p.2.2.1 : ℚ) ^ 5 * (p.2.2.2 : ℚ) ^ 1) +
        6 * (∑ p ∈ quadSet n, (p.2.2.1 : ℚ) ^ 1 * (p.2.2.2 : ℚ) ^ 5) +
        14 * (∑ p ∈ quadSet n, (p.2.2.1 : ℚ) ^ 3 * (p.2.2.2 : ℚ) ^ 3) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      push_cast; ring
    rw [hsplit, sum_quadSet_mul_pow n 5 1, sum_quadSet_mul_pow n 1 5,
      sum_quadSet_mul_pow n 3 3, conv_symm n 5 1]
    ring
  have hR1 :
      ∑ d ∈ n.divisors, ∑ x ∈ Finset.Ioo 0 d,
        ((x : ℚ) ^ 2 + (x : ℚ) * ((d - x : ℕ) : ℚ) + ((d - x : ℕ) : ℚ) ^ 2) ^ 3 =
      (249 * divisorPowerSum 7 n - 420 * divisorPowerSum 6 n + 210 * divisorPowerSum 5 n -
        49 * divisorPowerSum 3 n + 10 * divisorPowerSum 1 n) / 420 := by
    have hcongr :
        ∑ d ∈ n.divisors, ∑ x ∈ Finset.Ioo 0 d,
          ((x : ℚ) ^ 2 + (x : ℚ) * ((d - x : ℕ) : ℚ) + ((d - x : ℕ) : ℚ) ^ 2) ^ 3 =
        ∑ d ∈ n.divisors,
          (249 * (d : ℚ) ^ 7 - 420 * (d : ℚ) ^ 6 + 210 * (d : ℚ) ^ 5 -
            49 * (d : ℚ) ^ 3 + 10 * (d : ℚ)) / 420 :=
      Finset.sum_congr rfl fun d hd =>
        sum_Ioo_f6b d (Nat.pos_of_mem_divisors hd)
    rw [hcongr, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    simp [divisorPowerSum]
  have hR2 :
      ∑ e ∈ n.divisors, ((n / e - 1 : ℕ) : ℚ) * ((e : ℚ) ^ 2 + (e : ℚ) * 0 + 0 ^ 2) ^ 3 =
        (n : ℚ) * divisorPowerSum 5 n - divisorPowerSum 6 n := by
    have h := sum_divisors_quot_sub_one n 6 (by decide)
    convert h using 2
    ring
  simp only [Int.cast_natCast, Int.cast_zero] at hm
  rw [hL, hR1, hR2] at hm
  have h33 := conv_3_3 n
  linarith

noncomputable def eisensteinTwo : QSeries :=
  PowerSeries.mk fun n => if n = 0 then 1 else -24 * divisorPowerSum 1 n

lemma coeff_mul_eisenstein (c1 c2 : ℚ) (r1 r2 n : ℕ) (hn : 0 < n) :
    PowerSeries.coeff n
      ((PowerSeries.mk fun k => if k = 0 then 1 else c1 * divisorPowerSum r1 k) *
       (PowerSeries.mk fun k => if k = 0 then 1 else c2 * divisorPowerSum r2 k)) =
      c1 * divisorPowerSum r1 n + c2 * divisorPowerSum r2 n +
        c1 * c2 * ∑ k ∈ Finset.Ioo 0 n, divisorPowerSum r1 k * divisorPowerSum r2 (n - k) := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s =>
      PowerSeries.coeff r (PowerSeries.mk fun k => if k = 0 then 1 else c1 * divisorPowerSum r1 k) *
      PowerSeries.coeff s (PowerSeries.mk fun k => if k = 0 then 1 else c2 * divisorPowerSum r2 k))]
  simp only [PowerSeries.coeff_mk]
  have hsplit :
      Finset.range (n + 1) = insert 0 (insert n (Finset.Ioo 0 n)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
  simp only [Nat.ne_of_gt hn, ↓reduceIte, Nat.sub_zero, Nat.sub_self, one_mul, mul_one]
  have hmid :
      ∑ k ∈ Finset.Ioo 0 n,
        (if k = 0 then (1 : ℚ) else c1 * divisorPowerSum r1 k) *
        (if n - k = 0 then (1 : ℚ) else c2 * divisorPowerSum r2 (n - k)) =
      c1 * c2 * ∑ k ∈ Finset.Ioo 0 n, divisorPowerSum r1 k * divisorPowerSum r2 (n - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ioo] at hk
    have hk0 : k ≠ 0 := by omega
    have hnk0 : n - k ≠ 0 := by omega
    simp only [hk0, hnk0, ↓reduceIte]
    ring
  rw [hmid]
  ring

lemma ode_E2 :
    12 * theta eisensteinTwo = eisensteinTwo ^ 2 - eisensteinFour := by
  ext n
  have h12 : PowerSeries.coeff n (12 * theta eisensteinTwo) =
      12 * PowerSeries.coeff n (theta eisensteinTwo) := by
    rw [ofNat_eq_C 12, PowerSeries.coeff_C_mul]
  rw [h12, coeff_theta, map_sub, sq]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [eisensteinTwo, eisensteinFour]
  | succ m =>
    have hn : 0 < m + 1 := Nat.succ_pos m
    rw [eisensteinTwo, coeff_mul_eisenstein (-24) (-24) 1 1 (m + 1) hn]
    simp only [eisensteinFour, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
    have h := conv_1_1 (m + 1)
    linarith

lemma ode_E4 :
    3 * theta eisensteinFour = eisensteinTwo * eisensteinFour - eisensteinSix := by
  ext n
  have h3 : PowerSeries.coeff n (3 * theta eisensteinFour) =
      3 * PowerSeries.coeff n (theta eisensteinFour) := by
    rw [ofNat_eq_C 3, PowerSeries.coeff_C_mul]
  rw [h3, coeff_theta, map_sub]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [eisensteinTwo, eisensteinFour, eisensteinSix]
  | succ m =>
    have hn : 0 < m + 1 := Nat.succ_pos m
    rw [eisensteinTwo, eisensteinFour, coeff_mul_eisenstein (-24) 240 1 3 (m + 1) hn]
    simp only [eisensteinSix, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
    have h := conv_1_3 (m + 1)
    linarith

lemma ode_E6 :
    2 * theta eisensteinSix = eisensteinTwo * eisensteinSix - eisensteinFour ^ 2 := by
  ext n
  have h2 : PowerSeries.coeff n (2 * theta eisensteinSix) =
      2 * PowerSeries.coeff n (theta eisensteinSix) := by
    rw [ofNat_eq_C 2, PowerSeries.coeff_C_mul]
  rw [h2, coeff_theta, map_sub, sq]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]
    simp [eisensteinTwo, eisensteinFour, eisensteinSix]
  | succ m =>
    have hn : 0 < m + 1 := Nat.succ_pos m
    rw [eisensteinTwo, eisensteinSix, eisensteinFour,
      coeff_mul_eisenstein (-24) (-504) 1 5 (m + 1) hn,
      coeff_mul_eisenstein 240 240 3 3 (m + 1) hn]
    simp only [PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
    have h := conv_1_5_comb (m + 1)
    linarith

lemma phiZero_eq : phiZero = 2 * exp2 eisensteinTwo - eisensteinTwo := by
  ext n
  rw [map_sub]
  have h2 : PowerSeries.coeff n (2 * exp2 eisensteinTwo) =
      2 * PowerSeries.coeff n (exp2 eisensteinTwo) := by
    rw [ofNat_eq_C 2, PowerSeries.coeff_C_mul]
  rw [h2, coeff_exp2]
  cases n with
  | zero =>
    simp [phiZero, eisensteinTwo]
    norm_num
  | succ m =>
    simp only [phiZero, eisensteinTwo, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
    by_cases hev : (m + 1) % 2 = 0
    · have hd : 2 ∣ m + 1 := Nat.dvd_of_mod_eq_zero hev
      have hdiv0 : (m + 1) / 2 ≠ 0 := by omega
      simp only [hev, hd, hdiv0, ↓reduceIte]
      ring
    · have hd : ¬ 2 ∣ m + 1 := fun h => hev (Nat.mod_eq_zero_of_dvd h)
      simp only [hev, hd, ↓reduceIte]
      ring

lemma ode_E2_2 :
    6 * theta (exp2 eisensteinTwo) = (exp2 eisensteinTwo) ^ 2 - exp2 eisensteinFour := by
  have h := congrArg exp2 ode_E2
  rw [exp2_ofNat_mul, exp2_sub, exp2_pow] at h
  have ht := theta_exp2 eisensteinTwo
  linear_combination h + 6 * ht

lemma ode_E4_2 :
    3 * theta (exp2 eisensteinFour) =
      2 * (exp2 eisensteinTwo * exp2 eisensteinFour - exp2 eisensteinSix) := by
  have h := congrArg exp2 ode_E4
  rw [exp2_ofNat_mul, exp2_sub, exp2_mul] at h
  have ht := theta_exp2 eisensteinFour
  linear_combination 2 * h + 3 * ht

lemma ode_E6_2 :
    theta (exp2 eisensteinSix) =
      exp2 eisensteinTwo * exp2 eisensteinSix - (exp2 eisensteinFour) ^ 2 := by
  have h := congrArg exp2 ode_E6
  rw [exp2_ofNat_mul, exp2_sub, exp2_mul, exp2_pow] at h
  have ht := theta_exp2 eisensteinSix
  linear_combination h + ht

lemma ode_phiZero :
    12 * theta phiZero =
      phiZero ^ 2 + 2 * phiZero * eisensteinTwo + eisensteinFour - 4 * exp2 eisensteinFour := by
  have h1 := ode_E2
  have h2 := ode_E2_2
  have hp := phiZero_eq
  have htp : theta phiZero = 2 * theta (exp2 eisensteinTwo) - theta eisensteinTwo := by
    rw [hp, theta_sub, theta_ofNat_mul]
  linear_combination 12 * htp + 4 * h2 - h1 -
    (2 * exp2 eisensteinTwo + phiZero + eisensteinTwo) * hp

/-! ### Section 3: Logarithmic derivative `theta hauptmodul = hauptmodul * phiZero` -/

noncomputable def partialProd (N : ℕ) : QSeries :=
  (PowerSeries.X : QSeries) *
    ∏ m ∈ Finset.range N, (1 + (PowerSeries.X : QSeries) ^ (m + 1)) ^ 24

lemma coeff_mul_one_add_X_pow_of_lt (f : QSeries) (k n : ℕ) (hn : n < k) :
    PowerSeries.coeff n (f * (1 + (PowerSeries.X : QSeries) ^ k)) = PowerSeries.coeff n f := by
  rw [mul_add, mul_one, map_add, PowerSeries.coeff_mul_X_pow', if_neg (not_le.mpr hn), add_zero]

lemma coeff_mul_one_add_X_pow_pow_of_lt (f : QSeries) (k r n : ℕ) (hn : n < k) :
    PowerSeries.coeff n (f * (1 + (PowerSeries.X : QSeries) ^ k) ^ r) = PowerSeries.coeff n f := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, coeff_mul_one_add_X_pow_of_lt _ k n hn, ih]

lemma coeff_partialProd_eq_hauptmodul (N n : ℕ) (hle : n ≤ N) :
    PowerSeries.coeff n (partialProd N) = PowerSeries.coeff n hauptmodul := by
  induction N with
  | zero =>
    have hn0 : n = 0 := Nat.le_zero.mp hle
    subst hn0
    simp [partialProd, hauptmodul]
  | succ N ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp [partialProd, hauptmodul]
    · have hle' : n ≤ N := Nat.lt_succ_iff.mp hlt
      have hprod : partialProd (N + 1) =
          partialProd N * (1 + (PowerSeries.X : QSeries) ^ (N + 1)) ^ 24 := by
        simp only [partialProd, Finset.prod_range_succ, mul_assoc]
      rw [hprod, coeff_mul_one_add_X_pow_pow_of_lt _ (N + 1) 24 n hlt, ih hle']

noncomputable def altGeom (k : ℕ) : QSeries :=
  PowerSeries.mk fun n => if k ∣ n then (-1 : ℚ) ^ (n / k) else 0

lemma one_add_X_pow_mul_altGeom (k : ℕ) (hk : 0 < k) :
    (1 + (PowerSeries.X : QSeries) ^ k) * altGeom k = 1 := by
  ext n
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  simp only [altGeom, PowerSeries.coeff_mk]
  by_cases hkn : k ≤ n
  · have hn0 : n ≠ 0 := by omega
    rw [if_pos hkn, if_neg hn0]
    have hdvd : k ∣ n ↔ k ∣ n - k := by
      constructor
      · intro h; exact (Nat.dvd_add_left (dvd_refl k)).mp (by rwa [Nat.sub_add_cancel hkn])
      · intro h; rw [← Nat.sub_add_cancel hkn]; exact dvd_add h (dvd_refl k)
    by_cases h : k ∣ n
    · have h' : k ∣ n - k := hdvd.mp h
      rw [if_pos h, if_pos h']
      have hq : n / k = (n - k) / k + 1 := by
        obtain ⟨q, hq⟩ := h'
        have hn_eq : n = k * (q + 1) := by
          have : k * (q + 1) = k * q + k := by ring
          omega
        rw [hq, hn_eq, Nat.mul_div_cancel_left (q + 1) hk, Nat.mul_div_cancel_left q hk]
      rw [hq, pow_succ]
      ring
    · have h' : ¬ k ∣ n - k := fun hc => h (hdvd.mpr hc)
      rw [if_neg h, if_neg h', add_zero]
  · rw [if_neg hkn, add_zero]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [if_neg hn0]
      have hndvd : ¬ k ∣ n := fun h => hkn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h)
      rw [if_neg hndvd]

lemma inv_one_add_X_pow (k : ℕ) (hk : 0 < k) :
    (1 + (PowerSeries.X : QSeries) ^ k)⁻¹ = altGeom k := by
  have hcc : PowerSeries.constantCoeff (1 + (PowerSeries.X : QSeries) ^ k) ≠ 0 := by
    rw [map_add, PowerSeries.constantCoeff_one, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (Nat.ne_of_gt hk), add_zero]
    norm_num
  rw [PowerSeries.inv_eq_iff_mul_eq_one hcc, mul_comm]
  exact one_add_X_pow_mul_altGeom k hk

lemma coeff_X_pow_mul_inv_one_add (k n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    PowerSeries.coeff n ((PowerSeries.X : QSeries) ^ k * (1 + (PowerSeries.X : QSeries) ^ k)⁻¹) =
      if k ∣ n then (-1 : ℚ) ^ (n / k - 1) else 0 := by
  rw [inv_one_add_X_pow k hk, PowerSeries.coeff_X_pow_mul']
  simp only [altGeom, PowerSeries.coeff_mk]
  by_cases hkn : k ≤ n
  · rw [if_pos hkn]
    have hdvd : k ∣ n - k ↔ k ∣ n := by
      constructor
      · intro h; rw [← Nat.sub_add_cancel hkn]; exact dvd_add h (dvd_refl k)
      · intro h; exact (Nat.dvd_add_left (dvd_refl k)).mp (by rwa [Nat.sub_add_cancel hkn])
    by_cases h : k ∣ n
    · have h' : k ∣ n - k := hdvd.mpr h
      rw [if_pos h', if_pos h]
      have hq : (n - k) / k = n / k - 1 := by
        obtain ⟨q, hq⟩ := h'
        have hn_eq : n = k * (q + 1) := by
          have : k * (q + 1) = k * q + k := by ring
          omega
        rw [hq, hn_eq, Nat.mul_div_cancel_left q hk, Nat.mul_div_cancel_left (q + 1) hk]
        omega
      rw [hq]
    · have h' : ¬ k ∣ n - k := fun hc => h (hdvd.mp hc)
      rw [if_neg h', if_neg h]
  · rw [if_neg hkn]
    have hndvd : ¬ k ∣ n := fun h => hkn (Nat.le_of_dvd hn h)
    rw [if_neg hndvd]

noncomputable def logDeriv (N : ℕ) : QSeries :=
  1 + 24 * ∑ m ∈ Finset.range N,
    ((m + 1 : QSeries) * ((PowerSeries.X : QSeries) ^ (m + 1) *
      (1 + (PowerSeries.X : QSeries) ^ (m + 1))⁻¹))

lemma theta_partialProd (N : ℕ) :
    theta (partialProd N) = partialProd N * logDeriv N := by
  induction N with
  | zero =>
    simp [partialProd, logDeriv, theta_X]
  | succ N ih =>
    set k := N + 1 with hk_def
    have hk : 0 < k := Nat.succ_pos N
    set g : QSeries := 1 + (PowerSeries.X : QSeries) ^ k
    have hcc : PowerSeries.constantCoeff g ≠ 0 := by
      simp only [g, map_add, PowerSeries.constantCoeff_one, map_pow, PowerSeries.constantCoeff_X,
        zero_pow (Nat.ne_of_gt hk), add_zero]
      norm_num
    have hgg : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel g hcc
    have htg : theta g = (k : QSeries) * (PowerSeries.X : QSeries) ^ k := by
      simp only [g, theta_add, theta_one, theta_pow, theta_X, zero_add]
      have : (PowerSeries.X : QSeries) ^ (k - 1) * PowerSeries.X = (PowerSeries.X : QSeries) ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      rw [mul_assoc, this]
    have htg24 : theta (g ^ 24) =
        g ^ 24 * (24 * ((k : QSeries) * ((PowerSeries.X : QSeries) ^ k * g⁻¹))) := by
      rw [theta_pow, htg]
      have h24 : g ^ 24 * g⁻¹ = g ^ 23 := by
        calc g ^ 24 * g⁻¹ = g ^ 23 * (g * g⁻¹) := by ring
          _ = g ^ 23 := by rw [hgg, mul_one]
      calc (24 : QSeries) * g ^ (24 - 1) * ((k : QSeries) * (PowerSeries.X : QSeries) ^ k)
          = (24 : QSeries) * (g ^ 24 * g⁻¹) * ((k : QSeries) * (PowerSeries.X : QSeries) ^ k) := by
            rw [show 24 - 1 = 23 by decide, h24]
        _ = g ^ 24 * (24 * ((k : QSeries) * ((PowerSeries.X : QSeries) ^ k * g⁻¹))) := by ring
    have hpp : partialProd (N + 1) = partialProd N * g ^ 24 := by
      simp only [partialProd, Finset.prod_range_succ, mul_assoc, g, hk_def]
    have hld : logDeriv (N + 1) =
        logDeriv N + 24 * ((k : QSeries) * ((PowerSeries.X : QSeries) ^ k * g⁻¹)) := by
      simp only [logDeriv, Finset.sum_range_succ, g, hk_def]
      push_cast
      ring
    rw [hpp, theta_mul, ih, htg24, hld]
    ring

lemma coeff_logDeriv_eq_phiZero (N n : ℕ) (hle : n ≤ N) :
    PowerSeries.coeff n (logDeriv N) = PowerSeries.coeff n phiZero := by
  have h24 : PowerSeries.coeff n (logDeriv N) =
      PowerSeries.coeff n (1 : QSeries) +
        24 * ∑ m ∈ Finset.range N,
          ((m + 1 : ℚ) * PowerSeries.coeff n
            ((PowerSeries.X : QSeries) ^ (m + 1) *
              (1 + (PowerSeries.X : QSeries) ^ (m + 1))⁻¹)) := by
    simp only [logDeriv, map_add, map_sum]
    have h24c : (24 : QSeries) = PowerSeries.C (24 : ℚ) := ofNat_eq_C 24
    rw [h24c, PowerSeries.coeff_C_mul, map_sum]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    have hmc' : ((m : QSeries) + 1) = PowerSeries.C ((m : ℚ) + 1) := by
      rw [map_add, map_natCast, map_one]
    rw [hmc', PowerSeries.coeff_C_mul]
  rw [h24]
  cases n with
  | zero =>
    simp only [PowerSeries.coeff_zero_one, phiZero, PowerSeries.coeff_mk, ↓reduceIte]
    have hzero : ∀ m ∈ Finset.range N,
        PowerSeries.coeff 0
          ((PowerSeries.X : QSeries) ^ (m + 1) *
            (1 + (PowerSeries.X : QSeries) ^ (m + 1))⁻¹) = 0 := by
      intro m _
      rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
    rw [Finset.sum_eq_zero (fun m hm => by rw [hzero m hm, mul_zero])]
    ring
  | succ r =>
    set n := r + 1 with hn_def
    have hn : 0 < n := Nat.succ_pos r
    have hn0 : n ≠ 0 := Nat.ne_of_gt hn
    simp only [PowerSeries.coeff_one, hn0, ↓reduceIte, zero_add,
      phiZero, PowerSeries.coeff_mk]
    have hsum1 :
        ∑ m ∈ Finset.range N,
          ((m : ℚ) + 1) * PowerSeries.coeff n
            ((PowerSeries.X : QSeries) ^ (m + 1) *
              (1 + (PowerSeries.X : QSeries) ^ (m + 1))⁻¹) =
        ∑ d ∈ n.divisors, (d : ℚ) * (-1 : ℚ) ^ (n / d - 1) := by
      have hstep :
          ∑ m ∈ Finset.range N,
            ((m : ℚ) + 1) * PowerSeries.coeff n
              ((PowerSeries.X : QSeries) ^ (m + 1) *
                (1 + (PowerSeries.X : QSeries) ^ (m + 1))⁻¹) =
          ∑ m ∈ (Finset.range N).filter (fun m => (m + 1) ∣ n),
            ((m + 1 : ℕ) : ℚ) * (-1 : ℚ) ^ (n / (m + 1) - 1) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [coeff_X_pow_mul_inv_one_add (m + 1) n (Nat.succ_pos m) hn]
        split_ifs <;> simp
      rw [hstep]
      refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm
        exact Nat.mem_divisors.mpr ⟨hm.2, Nat.ne_of_gt hn⟩
      · intro m1 _ m2 _ h; omega
      · intro d hd
        rw [Nat.mem_divisors] at hd
        have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
        have hdn : d ≤ n := Nat.le_of_dvd hn hd.1
        refine ⟨d - 1, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by simpa [Nat.sub_add_cancel hd1] using hd.1⟩
      · intro m _; rfl
    rw [hsum1]
    have hsplit_par :
        ∑ d ∈ n.divisors, (d : ℚ) * (-1 : ℚ) ^ (n / d - 1) =
          divisorPowerSum 1 n -
            2 * ∑ d ∈ n.divisors.filter (fun d => 2 ∣ n / d), (d : ℚ) := by
      have hterm : ∀ d ∈ n.divisors,
          (d : ℚ) * (-1 : ℚ) ^ (n / d - 1) =
            (d : ℚ) - (if 2 ∣ n / d then 2 * (d : ℚ) else 0) := by
        intro d hd
        rw [Nat.mem_divisors] at hd
        have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
        have hq : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn hd.1) hd0
        by_cases hev : 2 ∣ n / d
        · rw [if_pos hev]
          obtain ⟨t, ht⟩ := hev
          have ht1 : 1 ≤ t := by omega
          have hpow : (-1 : ℚ) ^ (n / d - 1) = -1 := by
            rw [ht, show 2 * t - 1 = 2 * (t - 1) + 1 by omega, pow_add, pow_mul]
            norm_num
          rw [hpow]; ring
        · rw [if_neg hev]
          have hmod : (n / d) % 2 = 1 := by omega
          have hpow : (-1 : ℚ) ^ (n / d - 1) = 1 := by
            have : n / d - 1 = 2 * ((n / d) / 2) := by omega
            rw [this, pow_mul]
            norm_num
          rw [hpow]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_filter,
        ← Finset.mul_sum]
      simp [divisorPowerSum]
    rw [hsplit_par]
    have hfilt :
        (∑ d ∈ n.divisors.filter (fun d => 2 ∣ n / d), (d : ℚ)) =
          if n % 2 = 0 then divisorPowerSum 1 (n / 2) else 0 := by
      by_cases hev : n % 2 = 0
      · rw [if_pos hev, divisorPowerSum]
        have hset : n.divisors.filter (fun d => 2 ∣ n / d) = (n / 2).divisors := by
          ext d
          simp only [Finset.mem_filter, Nat.mem_divisors]
          have hn2 : n / 2 ≠ 0 := by omega
          constructor
          · rintro ⟨⟨hdn, _⟩, ⟨t, ht⟩⟩
            refine ⟨⟨t, ?_⟩, hn2⟩
            have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
            have hn2t : n = 2 * (d * t) := by rw [← hmul, ht]; ring
            omega
          · rintro ⟨⟨t, ht⟩, _⟩
            have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at ht; omega)
            have hdn : n = d * (2 * t) := by
              have : d * (2 * t) = 2 * (d * t) := by ring
              omega
            refine ⟨⟨⟨2 * t, hdn⟩, Nat.ne_of_gt hn⟩, ⟨t, ?_⟩⟩
            rw [hdn, Nat.mul_div_cancel_left _ hd0]
        rw [hset]
        simp
      · rw [if_neg hev]
        refine Finset.sum_eq_zero fun d hd => ?_
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        exfalso
        obtain ⟨t, ht⟩ := hd.2
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd.1.1
        have hn2t : n = 2 * (d * t) := by rw [← hmul, ht]; ring
        omega
    rw [hfilt]
    split_ifs <;> first | omega | contradiction | ring

lemma theta_hauptmodul : theta hauptmodul = hauptmodul * phiZero := by
  ext n
  have h1 : PowerSeries.coeff n (theta hauptmodul) =
      PowerSeries.coeff n (theta (partialProd n)) := by
    rw [coeff_theta, coeff_theta, coeff_partialProd_eq_hauptmodul n n le_rfl]
  rw [h1, theta_partialProd, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [coeff_partialProd_eq_hauptmodul n p.1 (by omega),
    coeff_logDeriv_eq_phiZero n p.2 (by omega)]

/-! ### Section 4: Algebraic identities via 4x4 differential closure -/

lemma coeff_E2_0 : PowerSeries.coeff 0 eisensteinTwo = 1 := by simp [eisensteinTwo]
lemma coeff_E2_1 : PowerSeries.coeff 1 eisensteinTwo = -24 := by
  simp [eisensteinTwo, divisorPowerSum]
lemma coeff_E2_2 : PowerSeries.coeff 2 eisensteinTwo = -72 := by
  simp only [eisensteinTwo, PowerSeries.coeff_mk, OfNat.ofNat_ne_zero, ↓reduceIte,
    divisorPowerSum]
  have hd : Nat.divisors 2 = {1, 2} := by decide
  rw [hd]; norm_num

lemma coeff_E4_0 : PowerSeries.coeff 0 eisensteinFour = 1 := by simp [eisensteinFour]
lemma coeff_E4_1 : PowerSeries.coeff 1 eisensteinFour = 240 := by
  simp [eisensteinFour, divisorPowerSum]
lemma coeff_E4_2 : PowerSeries.coeff 2 eisensteinFour = 2160 := by
  simp only [eisensteinFour, PowerSeries.coeff_mk, OfNat.ofNat_ne_zero, ↓reduceIte,
    divisorPowerSum]
  have hd : Nat.divisors 2 = {1, 2} := by decide
  rw [hd]; norm_num

lemma coeff_E6_0 : PowerSeries.coeff 0 eisensteinSix = 1 := by simp [eisensteinSix]
lemma coeff_E6_1 : PowerSeries.coeff 1 eisensteinSix = -504 := by
  simp [eisensteinSix, divisorPowerSum]
lemma coeff_E6_2 : PowerSeries.coeff 2 eisensteinSix = -16632 := by
  simp only [eisensteinSix, PowerSeries.coeff_mk, OfNat.ofNat_ne_zero, ↓reduceIte,
    divisorPowerSum]
  have hd : Nat.divisors 2 = {1, 2} := by decide
  rw [hd]; norm_num

lemma coeff_E4_2_0 : PowerSeries.coeff 0 (exp2 eisensteinFour) = 1 := by
  rw [coeff_exp2]; simp [coeff_E4_0]
lemma coeff_E4_2_1 : PowerSeries.coeff 1 (exp2 eisensteinFour) = 0 := by
  rw [coeff_exp2]; simp
lemma coeff_E4_2_2 : PowerSeries.coeff 2 (exp2 eisensteinFour) = 240 := by
  rw [coeff_exp2]; simp [coeff_E4_1]

lemma coeff_E6_2_0 : PowerSeries.coeff 0 (exp2 eisensteinSix) = 1 := by
  rw [coeff_exp2]; simp [coeff_E6_0]
lemma coeff_E6_2_1 : PowerSeries.coeff 1 (exp2 eisensteinSix) = 0 := by
  rw [coeff_exp2]; simp
lemma coeff_E6_2_2 : PowerSeries.coeff 2 (exp2 eisensteinSix) = -504 := by
  rw [coeff_exp2]; simp [coeff_E6_1]

lemma coeff_phiZero_0 : PowerSeries.coeff 0 phiZero = 1 := by simp [phiZero]
lemma coeff_phiZero_1 : PowerSeries.coeff 1 phiZero = 24 := by
  simp [phiZero, divisorPowerSum]
lemma coeff_phiZero_2 : PowerSeries.coeff 2 phiZero = 24 := by
  simp only [phiZero, PowerSeries.coeff_mk, OfNat.ofNat_ne_zero, ↓reduceIte,
    divisorPowerSum]
  have hd : Nat.divisors 2 = {1, 2} := by decide
  rw [hd]; norm_num

lemma coeff_hauptmodul_0 : PowerSeries.coeff 0 hauptmodul = 0 := by
  simp [hauptmodul]

lemma coeff_hauptmodul_1 : PowerSeries.coeff 1 hauptmodul = 1 := by
  simp only [hauptmodul, PowerSeries.coeff_mk, Finset.prod_range_one,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_pow, map_add, PowerSeries.constantCoeff_one, pow_one, PowerSeries.constantCoeff_X]
  norm_num

lemma coeff_hauptmodul_2 : PowerSeries.coeff 2 hauptmodul = 24 := by
  have hp : PowerSeries.coeff 2 hauptmodul =
      PowerSeries.coeff 1 ((1 + (PowerSeries.X : QSeries)) ^ 24 *
        (1 + (PowerSeries.X : QSeries) ^ 2) ^ 24) := by
    simp only [hauptmodul, PowerSeries.coeff_mk, Finset.prod_range_succ, Finset.prod_range_zero,
      one_mul, zero_add, show (1 + 1 : ℕ) = 2 from rfl, pow_one, PowerSeries.coeff_succ_X_mul]
  rw [hp, coeff_mul_one_add_X_pow_pow_of_lt _ 2 24 1 (by decide), PowerSeries.coeff_one_pow]
  simp only [map_add, PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X,
    PowerSeries.coeff_one, PowerSeries.coeff_one_X]
  norm_num

lemma constantCoeff_E2 : PowerSeries.constantCoeff eisensteinTwo = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact coeff_E2_0
lemma constantCoeff_phiZero : PowerSeries.constantCoeff phiZero = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact coeff_phiZero_0
lemma constantCoeff_hauptmodul : PowerSeries.constantCoeff hauptmodul = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact coeff_hauptmodul_0

noncomputable def Hser : QSeries := 1 + 64 * hauptmodul
noncomputable def errA : QSeries := Hser * eisensteinFour - phiZero ^ 2 * (1 + 256 * hauptmodul)
noncomputable def errB : QSeries := Hser * exp2 eisensteinFour - phiZero ^ 2 * (1 + 16 * hauptmodul)
noncomputable def errC : QSeries := Hser * eisensteinSix - phiZero ^ 3 * (1 - 512 * hauptmodul)
noncomputable def errG : QSeries := Hser * exp2 eisensteinSix - phiZero ^ 3 * (1 - 8 * hauptmodul)

lemma constantCoeff_Hser : PowerSeries.constantCoeff Hser = 1 := by
  simp [Hser, constantCoeff_hauptmodul]

lemma theta_Hser : theta Hser = 64 * hauptmodul * phiZero := by
  rw [Hser, theta_add, theta_one, zero_add, theta_ofNat_mul, theta_hauptmodul]
  ring

lemma ode_errA' :
    12 * Hser * theta errA =
      ((-2) * phiZero + 256 * phiZero * hauptmodul +
        4 * eisensteinTwo + 256 * eisensteinTwo * hauptmodul) * errA +
      (8 * phiZero + 2048 * phiZero * hauptmodul) * errB +
      (-4 - 256 * hauptmodul) * errC := by
  have hthA : theta errA =
      theta Hser * eisensteinFour + Hser * theta eisensteinFour -
        (2 * phiZero * theta phiZero * (1 + 256 * hauptmodul) +
          phiZero ^ 2 * (256 * theta hauptmodul)) := by
    rw [errA, theta_sub, theta_mul, theta_mul, theta_pow, theta_add, theta_one,
      theta_ofNat_mul]
    simp only [show (2 : ℕ) - 1 = 1 by decide, pow_one, Nat.cast_ofNat]
    ring
  have h1 := ode_E4
  have h2 := ode_phiZero
  have h3 := theta_hauptmodul
  have h4 := theta_Hser
  have hA : Hser * eisensteinFour = phiZero ^ 2 * (1 + 256 * hauptmodul) + errA := by simp [errA]
  have hB : Hser * exp2 eisensteinFour = phiZero ^ 2 * (1 + 16 * hauptmodul) + errB := by simp [errB]
  have hC : Hser * eisensteinSix = phiZero ^ 3 * (1 - 512 * hauptmodul) + errC := by simp [errC]
  have step1 : 12 * Hser * theta errA =
      12 * theta Hser * (Hser * eisensteinFour) +
      4 * Hser * (eisensteinTwo * (Hser * eisensteinFour) - Hser * eisensteinSix) -
      2 * phiZero * (1 + 256 * hauptmodul) *
        (Hser * (phiZero ^ 2 + 2 * phiZero * eisensteinTwo) +
          Hser * eisensteinFour - 4 * (Hser * exp2 eisensteinFour)) -
      3072 * Hser * phiZero ^ 2 * theta hauptmodul := by
    linear_combination 12 * Hser * hthA + 4 * Hser ^ 2 * h1 -
      2 * Hser * phiZero * (1 + 256 * hauptmodul) * h2
  rw [step1, h4, h3, hA, hB, hC, Hser]
  ring

lemma ode_errB :
    12 * Hser * theta errB =
      (-2 * phiZero - 32 * phiZero * hauptmodul) * errA +
      (12 * phiZero + 1152 * phiZero * hauptmodul +
        4 * eisensteinTwo + 256 * eisensteinTwo * hauptmodul) * errB +
      (-8 - 512 * hauptmodul) * errG := by
  have hthB : theta errB =
      theta Hser * exp2 eisensteinFour + Hser * theta (exp2 eisensteinFour) -
        (2 * phiZero * theta phiZero * (1 + 16 * hauptmodul) +
          phiZero ^ 2 * (16 * theta hauptmodul)) := by
    rw [errB, theta_sub, theta_mul, theta_mul, theta_pow, theta_add, theta_one,
      theta_ofNat_mul]
    simp only [show (2 : ℕ) - 1 = 1 by decide, pow_one, Nat.cast_ofNat]
    ring
  have h1 := ode_E4_2
  have h2 := ode_phiZero
  have h3 := theta_hauptmodul
  have h4 := theta_Hser
  have hp : 2 * exp2 eisensteinTwo = phiZero + eisensteinTwo := by
    linear_combination -phiZero_eq
  have hA : Hser * eisensteinFour = phiZero ^ 2 * (1 + 256 * hauptmodul) + errA := by simp [errA]
  have hB : Hser * exp2 eisensteinFour = phiZero ^ 2 * (1 + 16 * hauptmodul) + errB := by simp [errB]
  have hG : Hser * exp2 eisensteinSix = phiZero ^ 3 * (1 - 8 * hauptmodul) + errG := by simp [errG]
  have step1 : 12 * Hser * theta errB =
      12 * theta Hser * (Hser * exp2 eisensteinFour) +
      4 * Hser * ((2 * exp2 eisensteinTwo) * (Hser * exp2 eisensteinFour) -
        2 * (Hser * exp2 eisensteinSix)) -
      2 * phiZero * (1 + 16 * hauptmodul) *
        (Hser * (phiZero ^ 2 + 2 * phiZero * eisensteinTwo) +
          Hser * eisensteinFour - 4 * (Hser * exp2 eisensteinFour)) -
      192 * Hser * phiZero ^ 2 * theta hauptmodul := by
    linear_combination 12 * Hser * hthB + 4 * Hser ^ 2 * h1 -
      2 * Hser * phiZero * (1 + 16 * hauptmodul) * h2
  rw [step1, h4, h3, hp, hA, hB, hG, Hser]
  ring

lemma ode_errC :
    12 * Hser * theta errC =
      (-15 * phiZero ^ 2 - 1536 * phiZero ^ 2 * hauptmodul) * errA +
      (12 * phiZero ^ 2 - 6144 * phiZero ^ 2 * hauptmodul) * errB +
      (768 * phiZero * hauptmodul + 6 * eisensteinTwo + 384 * eisensteinTwo * hauptmodul) * errC -
      6 * errA ^ 2 := by
  have hthC : theta errC =
      theta Hser * eisensteinSix + Hser * theta eisensteinSix -
        (3 * phiZero ^ 2 * theta phiZero * (1 - 512 * hauptmodul) -
          phiZero ^ 3 * (512 * theta hauptmodul)) := by
    rw [errC, theta_sub, theta_mul, theta_mul, theta_pow, theta_sub, theta_one,
      theta_ofNat_mul]
    simp only [show (3 : ℕ) - 1 = 2 by decide, Nat.cast_ofNat]
    ring
  have h1 := ode_E6
  have h2 := ode_phiZero
  have h3 := theta_hauptmodul
  have h4 := theta_Hser
  have hA : Hser * eisensteinFour = phiZero ^ 2 * (1 + 256 * hauptmodul) + errA := by simp [errA]
  have hB : Hser * exp2 eisensteinFour = phiZero ^ 2 * (1 + 16 * hauptmodul) + errB := by simp [errB]
  have hC : Hser * eisensteinSix = phiZero ^ 3 * (1 - 512 * hauptmodul) + errC := by simp [errC]
  have step1 : 12 * Hser * theta errC =
      12 * theta Hser * (Hser * eisensteinSix) +
      6 * (Hser * eisensteinTwo * (Hser * eisensteinSix) - (Hser * eisensteinFour) ^ 2) -
      3 * phiZero ^ 2 * (1 - 512 * hauptmodul) *
        (Hser * (phiZero ^ 2 + 2 * phiZero * eisensteinTwo) +
          Hser * eisensteinFour - 4 * (Hser * exp2 eisensteinFour)) +
      6144 * Hser * phiZero ^ 3 * theta hauptmodul := by
    linear_combination 12 * Hser * hthC + 6 * Hser ^ 2 * h1 -
      3 * Hser * phiZero ^ 2 * (1 - 512 * hauptmodul) * h2
  rw [step1, h4, h3, hA, hB, hC, Hser]
  ring

lemma ode_errG :
    12 * Hser * theta errG =
      (-3 * phiZero ^ 2 + 24 * phiZero ^ 2 * hauptmodul) * errA +
      (-12 * phiZero ^ 2 - 480 * phiZero ^ 2 * hauptmodul) * errB +
      (6 * phiZero + 1152 * phiZero * hauptmodul +
        6 * eisensteinTwo + 384 * eisensteinTwo * hauptmodul) * errG -
      12 * errB ^ 2 := by
  have hthG : theta errG =
      theta Hser * exp2 eisensteinSix + Hser * theta (exp2 eisensteinSix) -
        (3 * phiZero ^ 2 * theta phiZero * (1 - 8 * hauptmodul) -
          phiZero ^ 3 * (8 * theta hauptmodul)) := by
    rw [errG, theta_sub, theta_mul, theta_mul, theta_pow, theta_sub, theta_one,
      theta_ofNat_mul]
    simp only [show (3 : ℕ) - 1 = 2 by decide, Nat.cast_ofNat]
    ring
  have h1 := ode_E6_2
  have h2 := ode_phiZero
  have h3 := theta_hauptmodul
  have h4 := theta_Hser
  have hp : 2 * exp2 eisensteinTwo = phiZero + eisensteinTwo := by
    linear_combination -phiZero_eq
  have hA : Hser * eisensteinFour = phiZero ^ 2 * (1 + 256 * hauptmodul) + errA := by simp [errA]
  have hB : Hser * exp2 eisensteinFour = phiZero ^ 2 * (1 + 16 * hauptmodul) + errB := by simp [errB]
  have hG : Hser * exp2 eisensteinSix = phiZero ^ 3 * (1 - 8 * hauptmodul) + errG := by simp [errG]
  have step1 : 12 * Hser * theta errG =
      12 * theta Hser * (Hser * exp2 eisensteinSix) +
      6 * (Hser * (2 * exp2 eisensteinTwo) * (Hser * exp2 eisensteinSix) -
        2 * (Hser * exp2 eisensteinFour) ^ 2) -
      3 * phiZero ^ 2 * (1 - 8 * hauptmodul) *
        (Hser * (phiZero ^ 2 + 2 * phiZero * eisensteinTwo) +
          Hser * eisensteinFour - 4 * (Hser * exp2 eisensteinFour)) +
      96 * Hser * phiZero ^ 3 * theta hauptmodul := by
    linear_combination 12 * Hser * hthG + 12 * Hser ^ 2 * h1 -
      3 * Hser * phiZero ^ 2 * (1 - 8 * hauptmodul) * h2
  rw [step1, h4, h3, hp, hA, hB, hG, Hser]
  ring

lemma coeff_mul_0 (f g : QSeries) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

lemma coeff_mul_1 (f g : QSeries) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s => PowerSeries.coeff r f * PowerSeries.coeff s g),
    Finset.sum_range_succ, Finset.sum_range_one]

lemma coeff_mul_2 (f g : QSeries) :
    PowerSeries.coeff 2 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 2 g +
      PowerSeries.coeff 1 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 2 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s => PowerSeries.coeff r f * PowerSeries.coeff s g),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

lemma coeff_natCast_mul (k n : ℕ) (f : QSeries) :
    PowerSeries.coeff n ((k : QSeries) * f) = (k : ℚ) * PowerSeries.coeff n f := by
  have hk : (k : QSeries) = PowerSeries.C (k : ℚ) := (map_natCast (PowerSeries.C : ℚ →+* QSeries) k).symm
  rw [hk, PowerSeries.coeff_C_mul]

lemma coeff_ofNat_mul (k : ℕ) [k.AtLeastTwo] (n : ℕ) (f : QSeries) :
    PowerSeries.coeff n (OfNat.ofNat k * f) = OfNat.ofNat k * PowerSeries.coeff n f := by
  rw [ofNat_eq_C k, PowerSeries.coeff_C_mul]

lemma coeff_intCast_mul (k : ℤ) (n : ℕ) (f : QSeries) :
    PowerSeries.coeff n ((k : QSeries) * f) = (k : ℚ) * PowerSeries.coeff n f := by
  have hk : (k : QSeries) = PowerSeries.C (k : ℚ) := (map_intCast (PowerSeries.C : ℚ →+* QSeries) k).symm
  rw [hk, PowerSeries.coeff_C_mul]

lemma coeff_err_012 :
    (PowerSeries.coeff 0 errA = 0 ∧ PowerSeries.coeff 0 errB = 0 ∧
     PowerSeries.coeff 0 errC = 0 ∧ PowerSeries.coeff 0 errG = 0) ∧
    (PowerSeries.coeff 1 errA = 0 ∧ PowerSeries.coeff 1 errB = 0 ∧
     PowerSeries.coeff 1 errC = 0 ∧ PowerSeries.coeff 1 errG = 0) ∧
    (PowerSeries.coeff 2 errA = 0 ∧ PowerSeries.coeff 2 errB = 0 ∧
     PowerSeries.coeff 2 errC = 0 ∧ PowerSeries.coeff 2 errG = 0) := by
  have hH0 : PowerSeries.coeff 0 Hser = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_Hser
  have hH1 : PowerSeries.coeff 1 Hser = 64 := by
    simp [Hser, coeff_ofNat_mul 64, coeff_hauptmodul_1]
  have hH2 : PowerSeries.coeff 2 Hser = 1536 := by
    simp [Hser, coeff_ofNat_mul 64, coeff_hauptmodul_2]; norm_num
  have hp2_0 : PowerSeries.coeff 0 (phiZero ^ 2) = 1 := by
    rw [sq, coeff_mul_0, coeff_phiZero_0]; norm_num
  have hp2_1 : PowerSeries.coeff 1 (phiZero ^ 2) = 48 := by
    rw [sq, coeff_mul_1, coeff_phiZero_0, coeff_phiZero_1]; norm_num
  have hp2_2 : PowerSeries.coeff 2 (phiZero ^ 2) = 624 := by
    rw [sq, coeff_mul_2, coeff_phiZero_0, coeff_phiZero_1, coeff_phiZero_2]; norm_num
  have hp3_0 : PowerSeries.coeff 0 (phiZero ^ 3) = 1 := by
    rw [pow_succ, coeff_mul_0, hp2_0, coeff_phiZero_0]; norm_num
  have hp3_1 : PowerSeries.coeff 1 (phiZero ^ 3) = 72 := by
    rw [pow_succ, coeff_mul_1, hp2_0, hp2_1, coeff_phiZero_0, coeff_phiZero_1]; norm_num
  have hp3_2 : PowerSeries.coeff 2 (phiZero ^ 3) = 1800 := by
    rw [pow_succ, coeff_mul_2, hp2_0, hp2_1, hp2_2, coeff_phiZero_0, coeff_phiZero_1,
      coeff_phiZero_2]
    norm_num
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals
    simp only [errA, errB, errC, errG, map_sub, map_add, coeff_mul_0, coeff_mul_1, coeff_mul_2,
      coeff_ofNat_mul 64, coeff_ofNat_mul 256, coeff_ofNat_mul 16, coeff_ofNat_mul 512,
      coeff_ofNat_mul 8, PowerSeries.coeff_one, hH0, hH1, hH2, hp2_0, hp2_1, hp2_2,
      hp3_0, hp3_1, hp3_2, coeff_E4_0, coeff_E4_1, coeff_E4_2,
      coeff_E4_2_0, coeff_E4_2_1, coeff_E4_2_2,
      coeff_E6_0, coeff_E6_1, coeff_E6_2,
      coeff_E6_2_0, coeff_E6_2_1, coeff_E6_2_2,
      coeff_hauptmodul_0, coeff_hauptmodul_1, coeff_hauptmodul_2]
    norm_num

lemma coeff_err_zero_all :
    ∀ n : ℕ,
      PowerSeries.coeff n errA = 0 ∧
      PowerSeries.coeff n errB = 0 ∧
      PowerSeries.coeff n errC = 0 ∧
      PowerSeries.coeff n errG = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | m
    · exact coeff_err_012.1
    · exact coeff_err_012.2.1
    · exact coeff_err_012.2.2
    · set n := m + 3 with hn_def
      have hn3 : (3 : ℚ) ≤ (n : ℚ) := by
        rw [hn_def]; push_cast; linarith
      have hn0 : 0 < n := by omega
      have hA_lt : ∀ k < n, PowerSeries.coeff k errA = 0 := fun k hk => (ih k hk).1
      have hB_lt : ∀ k < n, PowerSeries.coeff k errB = 0 := fun k hk => (ih k hk).2.1
      have hC_lt : ∀ k < n, PowerSeries.coeff k errC = 0 := fun k hk => (ih k hk).2.2.1
      have hG_lt : ∀ k < n, PowerSeries.coeff k errG = 0 := fun k hk => (ih k hk).2.2.2
      set a := PowerSeries.coeff n errA
      set b := PowerSeries.coeff n errB
      set c := PowerSeries.coeff n errC
      set g := PowerSeries.coeff n errG
      have hcc_common :
          PowerSeries.constantCoeff phiZero = 1 ∧
          PowerSeries.constantCoeff eisensteinTwo = 1 ∧
          PowerSeries.constantCoeff hauptmodul = 0 ∧
          PowerSeries.constantCoeff Hser = 1 :=
        ⟨constantCoeff_phiZero, constantCoeff_E2, constantCoeff_hauptmodul, constantCoeff_Hser⟩
      have eqA : 12 * (n : ℚ) * a = 2 * a + 8 * b - 4 * c := by
        have h := congrArg (PowerSeries.coeff n) ode_errA'
        rw [mul_assoc (12 : QSeries), coeff_ofNat_mul, coeff_theta_mul_of_lt_zero _ _ n hA_lt,
          map_add, map_add,
          coeff_mul_of_lt_zero _ _ n hA_lt,
          coeff_mul_of_lt_zero _ _ n hB_lt,
          coeff_mul_of_lt_zero _ _ n hC_lt] at h
        simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, map_one,
          hcc_common.1, hcc_common.2.1, hcc_common.2.2.1, hcc_common.2.2.2] at h
        linarith
      have eqB : 12 * (n : ℚ) * b = -2 * a + 16 * b - 8 * g := by
        have h := congrArg (PowerSeries.coeff n) ode_errB
        rw [mul_assoc (12 : QSeries), coeff_ofNat_mul, coeff_theta_mul_of_lt_zero _ _ n hB_lt,
          map_add, map_add,
          coeff_mul_of_lt_zero _ _ n hA_lt,
          coeff_mul_of_lt_zero _ _ n hB_lt,
          coeff_mul_of_lt_zero _ _ n hG_lt] at h
        simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, map_one,
          hcc_common.1, hcc_common.2.1, hcc_common.2.2.1, hcc_common.2.2.2] at h
        linarith
      have eqC : 12 * (n : ℚ) * c = -15 * a + 12 * b + 6 * c := by
        have herrA2 : PowerSeries.coeff n (errA ^ 2) = 0 := by
          rw [sq]; exact coeff_mul_eq_zero_of_lt_zero _ _ n hn0 hA_lt hA_lt
        have h := congrArg (PowerSeries.coeff n) ode_errC
        rw [mul_assoc (12 : QSeries), coeff_ofNat_mul 12, coeff_theta_mul_of_lt_zero _ _ n hC_lt,
          map_sub, map_add, map_add,
          coeff_mul_of_lt_zero _ _ n hA_lt,
          coeff_mul_of_lt_zero _ _ n hB_lt,
          coeff_mul_of_lt_zero _ _ n hC_lt,
          coeff_ofNat_mul 6, herrA2] at h
        simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_one,
          hcc_common.1, hcc_common.2.1, hcc_common.2.2.1, hcc_common.2.2.2] at h
        linarith
      have eqG : 12 * (n : ℚ) * g = -3 * a - 12 * b + 12 * g := by
        have herrB2 : PowerSeries.coeff n (errB ^ 2) = 0 := by
          rw [sq]; exact coeff_mul_eq_zero_of_lt_zero _ _ n hn0 hB_lt hB_lt
        have h := congrArg (PowerSeries.coeff n) ode_errG
        rw [mul_assoc (12 : QSeries), coeff_ofNat_mul 12, coeff_theta_mul_of_lt_zero _ _ n hG_lt,
          map_sub, map_add, map_add,
          coeff_mul_of_lt_zero _ _ n hA_lt,
          coeff_mul_of_lt_zero _ _ n hB_lt,
          coeff_mul_of_lt_zero _ _ n hG_lt,
          coeff_ofNat_mul 12, herrB2] at h
        simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_one,
          hcc_common.1, hcc_common.2.1, hcc_common.2.2.1, hcc_common.2.2.2] at h
        linarith
      -- Explicit elimination: det(n I - M_0) = n^2 * (n - 1) * (n - 2) != 0 for n >= 3.
      have hrel1 : ((n : ℚ) - 2) * (a + (6 * (n : ℚ) - 2) * b) = 0 := by
        linear_combination ((n : ℚ) - 1) * (eqB / 2) - eqG / 3
      have ha_eq : a = -(6 * (n : ℚ) - 2) * b := by
        have hn2 : (n : ℚ) - 2 ≠ 0 := by linarith
        have h0 := (mul_eq_zero.mp hrel1).resolve_left hn2
        linarith
      have hrel2 : 72 * (n : ℚ) ^ 2 * ((n : ℚ) - 1) * b = 0 := by
        linear_combination -(2 * (n : ℚ) - 1) * (eqA / 2) + eqC / 3 +
          (12 * (n : ℚ) ^ 2 - 8 * (n : ℚ) - 4) * ha_eq
      have hnz : 72 * (n : ℚ) ^ 2 * ((n : ℚ) - 1) ≠ 0 := by
        have hn1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
        positivity
      have hb0 : b = 0 := (mul_eq_zero.mp hrel2).resolve_left hnz
      have ha0 : a = 0 := by rw [ha_eq, hb0, mul_zero]
      have hc0 : c = 0 := by rw [ha0, hb0] at eqA; linarith
      have hg0 : g = 0 := by rw [ha0, hb0] at eqB; linarith
      exact ⟨ha0, hb0, hc0, hg0⟩

lemma E4_alg : Hser * eisensteinFour = phiZero ^ 2 * (1 + 256 * hauptmodul) := by
  have h : errA = 0 := by ext n; exact (coeff_err_zero_all n).1
  exact sub_eq_zero.mp h

lemma E4_2_alg : Hser * exp2 eisensteinFour = phiZero ^ 2 * (1 + 16 * hauptmodul) := by
  have h : errB = 0 := by ext n; exact (coeff_err_zero_all n).2.1
  exact sub_eq_zero.mp h

noncomputable def wSer : QSeries := hauptmodul * Hser⁻¹

lemma Hser_mul_inv : Hser * Hser⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel Hser (by rw [constantCoeff_Hser]; norm_num)

lemma Hser_mul_wSer : Hser * wSer = hauptmodul := by
  rw [wSer]
  calc Hser * (hauptmodul * Hser⁻¹) = hauptmodul * (Hser * Hser⁻¹) := by ring
    _ = hauptmodul := by rw [Hser_mul_inv, mul_one]

lemma one_sub_64_wSer : 1 - 64 * wSer = Hser⁻¹ := by
  have hcc : PowerSeries.constantCoeff Hser ≠ 0 := by rw [constantCoeff_Hser]; norm_num
  rw [PowerSeries.eq_inv_iff_mul_eq_one hcc]
  calc (1 - 64 * wSer) * Hser = Hser - 64 * (Hser * wSer) := by ring
    _ = (1 + 64 * hauptmodul) - 64 * hauptmodul := by rw [Hser_mul_wSer, Hser]
    _ = 1 := by ring

lemma constantCoeff_wSer : PowerSeries.constantCoeff wSer = 0 := by
  rw [wSer, map_mul, constantCoeff_hauptmodul, zero_mul]

lemma hasSubst_wSer : PowerSeries.HasSubst wSer :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_wSer

lemma E4_in_wSer : eisensteinFour = phiZero ^ 2 * (1 + 192 * wSer) := by
  have h1 := E4_alg
  have h2 : Hser * eisensteinFour * Hser⁻¹ = phiZero ^ 2 * (1 + 256 * hauptmodul) * Hser⁻¹ :=
    congrArg (· * Hser⁻¹) h1
  have hL : Hser * eisensteinFour * Hser⁻¹ = eisensteinFour := by
    calc Hser * eisensteinFour * Hser⁻¹ = eisensteinFour * (Hser * Hser⁻¹) := by ring
      _ = eisensteinFour := by rw [Hser_mul_inv, mul_one]
  have hR : (1 + 256 * hauptmodul) * Hser⁻¹ = 1 + 192 * wSer := by
    have hsplit : (1 + 256 * hauptmodul) * Hser⁻¹ = Hser⁻¹ + 256 * wSer := by
      rw [wSer]; ring
    rw [hsplit, ← one_sub_64_wSer]; ring
  rw [hL, mul_assoc, hR] at h2
  exact h2

lemma E4_2_in_wSer : exp2 eisensteinFour = phiZero ^ 2 * (1 - 48 * wSer) := by
  have h1 := E4_2_alg
  have h2 : Hser * exp2 eisensteinFour * Hser⁻¹ = phiZero ^ 2 * (1 + 16 * hauptmodul) * Hser⁻¹ :=
    congrArg (· * Hser⁻¹) h1
  have hL : Hser * exp2 eisensteinFour * Hser⁻¹ = exp2 eisensteinFour := by
    calc Hser * exp2 eisensteinFour * Hser⁻¹ = exp2 eisensteinFour * (Hser * Hser⁻¹) := by ring
      _ = exp2 eisensteinFour := by rw [Hser_mul_inv, mul_one]
  have hR : (1 + 16 * hauptmodul) * Hser⁻¹ = 1 - 48 * wSer := by
    have hsplit : (1 + 16 * hauptmodul) * Hser⁻¹ = Hser⁻¹ + 16 * wSer := by
      rw [wSer]; ring
    rw [hsplit, ← one_sub_64_wSer]; ring
  rw [hL, mul_assoc, hR] at h2
  exact h2

lemma theta_wSer : theta wSer = wSer * (1 - 64 * wSer) * phiZero := by
  rw [wSer, theta_mul, theta_inv, theta_hauptmodul, theta_Hser]
  calc hauptmodul * phiZero * Hser⁻¹ +
      hauptmodul * (-(Hser⁻¹) ^ 2 * (64 * hauptmodul * phiZero))
      = (hauptmodul * Hser⁻¹) * (1 - 64 * (hauptmodul * Hser⁻¹)) * phiZero := by ring
    _ = wSer * (1 - 64 * wSer) * phiZero := rfl

lemma eq_of_C_mul_eq (c : ℚ) (hc : c ≠ 0) {f g : QSeries}
    (h : PowerSeries.C c * f = PowerSeries.C c * g) : f = g := by
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hn
  exact mul_left_cancel₀ hc hn

lemma candidateFour_eq : candidateFour = theta wSer * phiZero := by
  rw [candidateFour, theta_wSer]
  have h3H : PowerSeries.constantCoeff (3 * Hser) ≠ 0 := by
    rw [map_mul, map_ofNat, constantCoeff_Hser]; norm_num
  have h3H_inv : (3 * Hser)⁻¹ = PowerSeries.C (3 : ℚ)⁻¹ * Hser⁻¹ := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one h3H]
    have h3c : (3 : QSeries) = PowerSeries.C (3 : ℚ) := ofNat_eq_C 3
    calc PowerSeries.C (3 : ℚ)⁻¹ * Hser⁻¹ * (3 * Hser)
        = PowerSeries.C ((3 : ℚ)⁻¹ * 3) * (Hser * Hser⁻¹) := by rw [h3c, map_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), map_one, Hser_mul_inv, mul_one]
  have h4 : 4 * phiZero ^ 2 - eisensteinFour = 3 * phiZero ^ 2 * (1 - 64 * wSer) := by
    rw [E4_in_wSer]; ring
  change hauptmodul * (4 * phiZero ^ 2 - eisensteinFour) * (3 * Hser)⁻¹ =
    wSer * (1 - 64 * wSer) * phiZero * phiZero
  rw [h4, h3H_inv]
  have h3c : (3 : QSeries) = PowerSeries.C (3 : ℚ) := ofNat_eq_C 3
  calc hauptmodul * (3 * phiZero ^ 2 * (1 - 64 * wSer)) * (PowerSeries.C (3 : ℚ)⁻¹ * Hser⁻¹)
      = (PowerSeries.C ((3 : ℚ) * (3 : ℚ)⁻¹)) * (hauptmodul * Hser⁻¹) * (1 - 64 * wSer) *
          phiZero * phiZero := by rw [map_mul, ← h3c]; ring
    _ = wSer * (1 - 64 * wSer) * phiZero * phiZero := by
          rw [mul_inv_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), map_one, one_mul]; rfl

lemma six_theta_phiZero :
    6 * theta phiZero = phiZero * (eisensteinTwo - phiZero * (1 - 192 * wSer)) := by
  have h1 := ode_phiZero
  rw [E4_2_in_wSer, E4_in_wSer] at h1
  apply eq_of_C_mul_eq 2 (by norm_num)
  rw [← ofNat_eq_C 2]
  linear_combination h1

lemma phiZero_second_ode :
    2 * phiZero * theta (theta phiZero) - 3 * (theta phiZero) ^ 2 =
      48 * wSer * (1 - 64 * wSer) * phiZero ^ 4 := by
  have h1 := six_theta_phiZero
  have hth : theta (6 * theta phiZero) =
      theta (phiZero * (eisensteinTwo - phiZero * (1 - 192 * wSer))) :=
    congrArg theta h1
  rw [theta_ofNat_mul, theta_mul, theta_sub, theta_mul, theta_sub, theta_one,
    theta_ofNat_mul] at hth
  have hE2 := ode_E2
  rw [E4_in_wSer] at hE2
  have hw := theta_wSer
  have h72 : 72 * phiZero * theta (theta phiZero) =
      108 * (theta phiZero) ^ 2 + 1728 * wSer * (1 - 64 * wSer) * phiZero ^ 4 := by
    linear_combination 12 * phiZero * hth + phiZero ^ 2 * hE2 +
      2304 * phiZero ^ 3 * hw +
      (18 * theta phiZero + phiZero * eisensteinTwo + phiZero ^ 2 * (1 - 192 * wSer)) * (-h1)
  apply eq_of_C_mul_eq 36 (by norm_num)
  rw [← ofNat_eq_C 36]
  linear_combination h72

/-! ### Section 5: Hypergeometric ODE & Wronskian proof of `(F.subst wSer) ^ 2 = phiZero` -/

def uCoeff (m : ℕ) : ℕ :=
  (4 * m).choose (2 * m) * (2 * m).choose m

lemma uCoeff_zero : uCoeff 0 = 1 := by simp [uCoeff]

lemma uCoeff_succ (m : ℕ) :
    (m + 1) ^ 2 * uCoeff (m + 1) = 4 * (4 * m + 1) * (4 * m + 3) * uCoeff m := by
  have h1 : (m + 1) * (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
    simpa [Nat.centralBinom_eq_two_mul_choose] using Nat.succ_mul_centralBinom_succ m
  have h2 : (2 * m + 1) * (2 * (2 * m + 1)).choose (2 * m + 1) =
      2 * (4 * m + 1) * (4 * m).choose (2 * m) := by
    have := Nat.succ_mul_centralBinom_succ (2 * m)
    simp only [Nat.centralBinom_eq_two_mul_choose] at this
    convert this using 2 <;> ring
  have h3 : (2 * m + 2) * (2 * (2 * m + 2)).choose (2 * m + 2) =
      2 * (4 * m + 3) * (2 * (2 * m + 1)).choose (2 * m + 1) := by
    have := Nat.succ_mul_centralBinom_succ (2 * m + 1)
    simp only [Nat.centralBinom_eq_two_mul_choose] at this
    convert this using 2 <;> ring
  have h23 : (2 * m + 2) * (2 * m + 1) * (4 * (m + 1)).choose (2 * (m + 1)) =
      4 * (4 * m + 1) * (4 * m + 3) * (4 * m).choose (2 * m) := by
    have h4m : 2 * (2 * m + 2) = 4 * (m + 1) := by ring
    have h2m : 2 * m + 2 = 2 * (m + 1) := by ring
    calc (2 * m + 2) * (2 * m + 1) * (4 * (m + 1)).choose (2 * (m + 1))
        = (2 * m + 1) * ((2 * m + 2) * (2 * (2 * m + 2)).choose (2 * m + 2)) := by
          rw [h4m, ← h2m]; ring
      _ = (2 * m + 1) * (2 * (4 * m + 3) * (2 * (2 * m + 1)).choose (2 * m + 1)) := by rw [h3]
      _ = 2 * (4 * m + 3) * ((2 * m + 1) * (2 * (2 * m + 1)).choose (2 * m + 1)) := by ring
      _ = 2 * (4 * m + 3) * (2 * (4 * m + 1) * (4 * m).choose (2 * m)) := by rw [h2]
      _ = 4 * (4 * m + 1) * (4 * m + 3) * (4 * m).choose (2 * m) := by ring
  have hmul : 2 * (2 * m + 1) * ((m + 1) ^ 2 * uCoeff (m + 1)) =
      2 * (2 * m + 1) * (4 * (4 * m + 1) * (4 * m + 3) * uCoeff m) := by
    calc 2 * (2 * m + 1) * ((m + 1) ^ 2 * uCoeff (m + 1))
        = ((2 * m + 2) * (2 * m + 1) * (4 * (m + 1)).choose (2 * (m + 1))) *
            ((m + 1) * (2 * (m + 1)).choose (m + 1)) := by
          simp only [uCoeff]; ring
      _ = (4 * (4 * m + 1) * (4 * m + 3) * (4 * m).choose (2 * m)) *
            (2 * (2 * m + 1) * (2 * m).choose m) := by rw [h23, h1]
      _ = 2 * (2 * m + 1) * (4 * (4 * m + 1) * (4 * m + 3) * uCoeff m) := by
          simp only [uCoeff]; ring
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * (2 * m + 1)) hmul

noncomputable def Fser : QSeries :=
  PowerSeries.mk fun m => (uCoeff m : ℚ)

lemma constantCoeff_Fser : PowerSeries.constantCoeff Fser = 1 := by
  simp [Fser, uCoeff_zero]

lemma Fser_ode :
    (PowerSeries.X : QSeries) * (1 - 64 * (PowerSeries.X : QSeries)) *
        PowerSeries.derivative ℚ (PowerSeries.derivative ℚ Fser) +
      (1 - 128 * (PowerSeries.X : QSeries)) * PowerSeries.derivative ℚ Fser -
      12 * Fser = 0 := by
  ext m
  have hexp :
      (PowerSeries.X : QSeries) * (1 - 64 * (PowerSeries.X : QSeries)) *
          PowerSeries.derivative ℚ (PowerSeries.derivative ℚ Fser) +
        (1 - 128 * (PowerSeries.X : QSeries)) * PowerSeries.derivative ℚ Fser -
        12 * Fser =
      (PowerSeries.X : QSeries) * PowerSeries.derivative ℚ (PowerSeries.derivative ℚ Fser) -
        64 * ((PowerSeries.X : QSeries) ^ 2 *
          PowerSeries.derivative ℚ (PowerSeries.derivative ℚ Fser)) +
        PowerSeries.derivative ℚ Fser -
        128 * ((PowerSeries.X : QSeries) * PowerSeries.derivative ℚ Fser) -
        12 * Fser := by ring
  rw [hexp]
  simp only [map_sub, map_add, coeff_ofNat_mul 64, coeff_ofNat_mul 128, coeff_ofNat_mul 12, map_zero]
  have hcF : PowerSeries.coeff m Fser = (uCoeff m : ℚ) := by simp [Fser]
  have hcF1 : PowerSeries.coeff m (PowerSeries.derivative ℚ Fser) =
      (uCoeff (m + 1) : ℚ) * ((m : ℚ) + 1) := by
    rw [PowerSeries.coeff_derivative]; simp [Fser]
  have hcXF1 : PowerSeries.coeff m ((PowerSeries.X : QSeries) * PowerSeries.derivative ℚ Fser) =
      (m : ℚ) * (uCoeff m : ℚ) := by
    cases m with
    | zero => simp
    | succ r =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      simp only [Fser, PowerSeries.coeff_mk]
      push_cast; ring
  have hcXF2 :
      PowerSeries.coeff m
        ((PowerSeries.X : QSeries) * PowerSeries.derivative ℚ (PowerSeries.derivative ℚ Fser)) =
      (m : ℚ) * ((m : ℚ) + 1) * (uCoeff (m + 1) : ℚ) := by
    cases m with
    | zero => simp
    | succ r =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
      simp only [Fser, PowerSeries.coeff_mk]
      push_cast; ring
  have hcX2F2 :
      PowerSeries.coeff m
        ((PowerSeries.X : QSeries) ^ 2 * PowerSeries.derivative ℚ (PowerSeries.derivative ℚ Fser)) =
      (m : ℚ) * ((m : ℚ) - 1) * (uCoeff m : ℚ) := by
    rcases m with _ | _ | r
    · rw [PowerSeries.coeff_X_pow_mul', if_neg (by decide)]; simp
    · rw [PowerSeries.coeff_X_pow_mul', if_neg (by decide)]; simp
    · rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega),
        show r + 2 - 2 = r by omega,
        PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
      simp only [Fser, PowerSeries.coeff_mk]
      push_cast; ring
  rw [hcF, hcF1, hcXF1, hcXF2, hcX2F2]
  have hrec : (((m + 1 : ℕ) : ℚ) ^ 2) * (uCoeff (m + 1) : ℚ) =
      4 * (4 * (m : ℚ) + 1) * (4 * (m : ℚ) + 3) * (uCoeff m : ℚ) := by
    exact_mod_cast uCoeff_succ m
  push_cast at hrec
  linarith

noncomputable def Gser : QSeries := Fser.subst wSer

lemma constantCoeff_Gser : PowerSeries.constantCoeff Gser = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Gser,
    PowerSeries.coeff_subst' hasSubst_wSer, finsum_eq_single _ 0]
  · simp [Fser, uCoeff_zero]
  · intro d hd
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_wSer,
      zero_pow hd, smul_zero]

lemma Gser_second_ode :
    phiZero * theta (theta Gser) - theta phiZero * theta Gser =
      12 * wSer * (1 - 64 * wSer) * phiZero ^ 3 * Gser := by
  set F1 : QSeries := PowerSeries.derivative ℚ Fser
  set F2 : QSeries := PowerSeries.derivative ℚ F1
  have hG1 : theta Gser = F1.subst wSer * (wSer * (1 - 64 * wSer) * phiZero) := by
    rw [Gser, theta_subst hasSubst_wSer, theta_wSer]
  have hG2 : theta (theta Gser) =
      (F2.subst wSer * (wSer * (1 - 64 * wSer) * phiZero)) *
        (wSer * (1 - 64 * wSer) * phiZero) +
      F1.subst wSer *
        ((1 - 128 * wSer) * (wSer * (1 - 64 * wSer) * phiZero) * phiZero +
          wSer * (1 - 64 * wSer) * theta phiZero) := by
    rw [hG1, theta_mul, theta_subst hasSubst_wSer, theta_wSer]
    have hmid : theta (wSer * (1 - 64 * wSer) * phiZero) =
        (1 - 128 * wSer) * (wSer * (1 - 64 * wSer) * phiZero) * phiZero +
          wSer * (1 - 64 * wSer) * theta phiZero := by
      rw [theta_mul, theta_mul, theta_sub, theta_one, theta_ofNat_mul, theta_wSer]
      ring
    rw [hmid]
  have hFode :
      wSer * (1 - 64 * wSer) * F2.subst wSer + (1 - 128 * wSer) * F1.subst wSer =
        12 * Gser := by
    have h0 := congrArg (PowerSeries.subst wSer) Fser_ode
    have hhs := hasSubst_wSer
    have hsub : PowerSeries.subst wSer
        ((PowerSeries.X : QSeries) * (1 - 64 * (PowerSeries.X : QSeries)) * F2 +
          (1 - 128 * (PowerSeries.X : QSeries)) * F1 - 12 * Fser) =
        wSer * (1 - 64 * wSer) * F2.subst wSer + (1 - 128 * wSer) * F1.subst wSer -
          12 * Gser := by
      have h12 : (12 : QSeries) = PowerSeries.C (12 : ℚ) := ofNat_eq_C 12
      have h64 : (64 : QSeries) = PowerSeries.C (64 : ℚ) := ofNat_eq_C 64
      have h128 : (128 : QSeries) = PowerSeries.C (128 : ℚ) := ofNat_eq_C 128
      have h1 : (1 : QSeries) = PowerSeries.C (1 : ℚ) := (map_one (PowerSeries.C : ℚ →+* QSeries)).symm
      rw [PowerSeries.subst_sub hhs, PowerSeries.subst_add hhs,
        PowerSeries.subst_mul hhs, PowerSeries.subst_mul hhs, PowerSeries.subst_mul hhs,
        PowerSeries.subst_sub hhs, PowerSeries.subst_sub hhs,
        PowerSeries.subst_mul hhs, PowerSeries.subst_mul hhs, PowerSeries.subst_mul hhs,
        PowerSeries.subst_X hhs, h1, h64, h128, h12,
        PowerSeries.subst_C, PowerSeries.subst_C, PowerSeries.subst_C, PowerSeries.subst_C]
      rfl
    have hzero : PowerSeries.subst wSer (0 : QSeries) = 0 := by
      rw [← map_zero PowerSeries.C, PowerSeries.subst_C]
      simp
    rw [hsub, hzero] at h0
    exact sub_eq_zero.mp h0
  linear_combination phiZero * hG2 - theta phiZero * hG1 +
    wSer * (1 - 64 * wSer) * phiZero ^ 3 * hFode

lemma zero_of_first_order_ode (Y : QSeries) (a b : ℕ) (ha : 0 < a)
    (h0 : PowerSeries.coeff 0 Y = 0)
    (hode : (a : QSeries) * phiZero * theta Y = (b : QSeries) * theta phiZero * Y) : Y = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h0
    | succ m =>
      have hlt : ∀ k < m + 1, PowerSeries.coeff k Y = 0 := ih
      have h := congrArg (PowerSeries.coeff (m + 1)) hode
      rw [mul_assoc (a : QSeries), mul_assoc (b : QSeries), coeff_natCast_mul, coeff_natCast_mul,
        coeff_theta_mul_of_lt_zero phiZero Y (m + 1) hlt,
        constantCoeff_phiZero,
        coeff_mul_of_lt_zero (theta phiZero) Y (m + 1) hlt, constantCoeff_theta] at h
      have hnz : (a : ℚ) * ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hprod : (a : ℚ) * ((m + 1 : ℕ) : ℚ) * PowerSeries.coeff (m + 1) Y = 0 := by
        linarith
      exact (mul_eq_zero.mp hprod).resolve_left hnz

lemma wronskian_eq_zero : 2 * phiZero * theta Gser - Gser * theta phiZero = 0 := by
  set W : QSeries := 2 * phiZero * theta Gser - Gser * theta phiZero
  have hW0 : PowerSeries.coeff 0 W = 0 := by
    dsimp only [W]
    rw [map_sub, mul_assoc (2 : QSeries), coeff_ofNat_mul 2, coeff_mul_0, coeff_mul_0,
      coeff_theta, coeff_theta]
    ring
  have hthW : theta W =
      2 * (phiZero * theta (theta Gser) - theta phiZero * theta Gser) +
        3 * theta phiZero * theta Gser - Gser * theta (theta phiZero) := by
    dsimp only [W]
    rw [theta_sub, mul_assoc (2 : QSeries), theta_ofNat_mul 2, theta_mul, theta_mul]
    ring
  have hW_ode : (2 : QSeries) * phiZero * theta W = (3 : QSeries) * theta phiZero * W := by
    have h1 := Gser_second_ode
    have h2 := phiZero_second_ode
    change (2 : QSeries) * phiZero * theta W =
      (3 : QSeries) * theta phiZero * (2 * phiZero * theta Gser - Gser * theta phiZero)
    linear_combination 2 * phiZero * hthW + 4 * phiZero * h1 - Gser * h2
  exact zero_of_first_order_ode W 2 3 (by decide) hW0 hW_ode

lemma Gser_sq_eq_phiZero : Gser ^ 2 = phiZero := by
  set Y : QSeries := Gser ^ 2 - phiZero
  have hY0 : PowerSeries.coeff 0 Y = 0 := by
    dsimp only [Y]
    rw [map_sub, sq, coeff_mul_0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_Gser, constantCoeff_phiZero]
    norm_num
  have hthY : theta Y = 2 * Gser * theta Gser - theta phiZero := by
    simp only [Y, theta_sub, theta_pow]
    simp only [show (2 : ℕ) - 1 = 1 by decide, pow_one, Nat.cast_ofNat]
  have hY_ode : (1 : QSeries) * phiZero * theta Y = (1 : QSeries) * theta phiZero * Y := by
    have hW := wronskian_eq_zero
    change (1 : QSeries) * phiZero * theta Y = (1 : QSeries) * theta phiZero * (Gser ^ 2 - phiZero)
    linear_combination phiZero * hthY + Gser * hW
  exact sub_eq_zero.mp (zero_of_first_order_ode Y 1 1 one_pos hY0 hY_ode)

/-! ### Section 6: Integer power series composition and magnetic depth one -/

noncomputable def hauptmodulInt : PowerSeries ℤ :=
  PowerSeries.mk fun n => PowerSeries.coeff n
    ((PowerSeries.X : PowerSeries ℤ) *
      ∏ m ∈ Finset.range n, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) ^ 24)

lemma map_hauptmodulInt :
    hauptmodulInt.map (Int.castRingHom ℚ) = hauptmodul := by
  ext n
  rw [PowerSeries.coeff_map]
  simp only [hauptmodulInt, hauptmodul, PowerSeries.coeff_mk]
  rw [← PowerSeries.coeff_map (Int.castRingHom ℚ)]
  congr 1
  simp only [map_mul, PowerSeries.map_X, map_prod, map_pow, map_add, map_one]

lemma constantCoeff_hauptmodulInt : PowerSeries.constantCoeff hauptmodulInt = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [hauptmodulInt]

noncomputable def HserInt : PowerSeries ℤ := 1 + 64 * hauptmodulInt

lemma constantCoeff_HserInt : PowerSeries.constantCoeff HserInt = (1 : ℤˣ) := by
  simp [HserInt, constantCoeff_hauptmodulInt]

lemma map_HserInt : HserInt.map (Int.castRingHom ℚ) = Hser := by
  simp only [HserInt, Hser, map_add, map_one, map_mul, map_ofNat, map_hauptmodulInt]

noncomputable def wSerInt : PowerSeries ℤ :=
  hauptmodulInt * PowerSeries.invOfUnit HserInt (1 : ℤˣ)

lemma map_wSerInt : wSerInt.map (Int.castRingHom ℚ) = wSer := by
  have hmul : HserInt * PowerSeries.invOfUnit HserInt (1 : ℤˣ) = 1 :=
    PowerSeries.mul_invOfUnit HserInt (1 : ℤˣ) constantCoeff_HserInt
  have hmap_mul := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hmul
  rw [map_mul, map_one, map_HserInt] at hmap_mul
  have hinv : (PowerSeries.invOfUnit HserInt (1 : ℤˣ)).map (Int.castRingHom ℚ) = Hser⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by rw [constantCoeff_Hser]; norm_num), mul_comm]
    exact hmap_mul
  rw [wSerInt, map_mul, map_hauptmodulInt, hinv, wSer]

lemma constantCoeff_wSerInt : PowerSeries.constantCoeff wSerInt = 0 := by
  rw [wSerInt, map_mul, constantCoeff_hauptmodulInt, zero_mul]

lemma hasSubst_wSerInt : PowerSeries.HasSubst wSerInt :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_wSerInt

def packetSum (n : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (n + 1), uCoeff r * uCoeff (n - r)

lemma dvd_packetSum
    (h1 : ∀ r s : ℕ,
      r + s + 1 ∣ (4 * r).choose (2 * r) * (2 * r).choose r *
        ((4 * s).choose (2 * s) * (2 * s).choose s))
    (n : ℕ) : n + 1 ∣ packetSum n := by
  refine Finset.dvd_sum fun r hr => ?_
  rw [Finset.mem_range] at hr
  have hrs : r + (n - r) + 1 = n + 1 := by omega
  simpa only [uCoeff, hrs] using h1 r (n - r)

noncomputable def PserInt : PowerSeries ℤ :=
  PowerSeries.mk fun k => if k = 0 then 0 else ((packetSum (k - 1) / k : ℕ) : ℤ)

lemma derivative_map_PserInt
    (h1 : ∀ r s : ℕ,
      r + s + 1 ∣ (4 * r).choose (2 * r) * (2 * r).choose r *
        ((4 * s).choose (2 * s) * (2 * s).choose s)) :
    PowerSeries.derivative ℚ (PserInt.map (Int.castRingHom ℚ)) = Fser ^ 2 := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_map, sq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s => PowerSeries.coeff r Fser * PowerSeries.coeff s Fser)]
  simp only [PserInt, Fser, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte,
    Nat.add_sub_cancel, eq_intCast, Int.cast_natCast]
  have hdvd : n + 1 ∣ packetSum n := dvd_packetSum h1 n
  have hmul : (packetSum n / (n + 1) : ℕ) * (n + 1) = packetSum n :=
    Nat.div_mul_cancel hdvd
  have hmulQ : ((packetSum n / (n + 1) : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ) = (packetSum n : ℚ) := by
    exact_mod_cast hmul
  have hsumQ : (packetSum n : ℚ) =
      ∑ r ∈ Finset.range (n + 1), (uCoeff r : ℚ) * (uCoeff (n - r) : ℚ) := by
    simp only [packetSum, Nat.cast_sum, Nat.cast_mul]
  rw [← hsumQ]
  simpa [Nat.cast_add, Nat.cast_one] using hmulQ

lemma magnetic_depth_one_candidateFour
    (h1 : ∀ r s : ℕ,
      r + s + 1 ∣ (4 * r).choose (2 * r) * (2 * r).choose r *
        ((4 * s).choose (2 * s) * (2 * s).choose s)) :
    HasMagneticDepth 1 candidateFour := by
  set QInt : PowerSeries ℤ := PserInt.subst wSerInt
  have hthetaQ : theta (QInt.map (Int.castRingHom ℚ)) = candidateFour := by
    have hmap : QInt.map (Int.castRingHom ℚ) = (PserInt.map (Int.castRingHom ℚ)).subst wSer := by
      rw [← map_wSerInt]
      exact PowerSeries.map_subst hasSubst_wSerInt PserInt
    rw [hmap, theta_subst hasSubst_wSer, derivative_map_PserInt h1,
      PowerSeries.subst_pow hasSubst_wSer, ← Gser, Gser_sq_eq_phiZero, candidateFour_eq, mul_comm]
  refine ⟨?_, 1, one_pos, ?_⟩
  · rw [← hthetaQ, coeff_theta]; simp
  · intro n _
    refine ⟨PowerSeries.coeff n QInt, ?_⟩
    rw [← hthetaQ, coeff_theta, PowerSeries.coeff_map]
    simp only [Nat.cast_one, one_mul, pow_one, eq_intCast]
    ring

end OMA.A2404H2

theorem OMA.solution : OMA.R_arxiv_2404_04085_R1_H1_R2.H2 := by
  intro h1
  exact OMA.A2404H2.magnetic_depth_one_candidateFour h1
