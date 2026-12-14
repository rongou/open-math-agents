import OMAStatements.S_oeis_a230961
open PowerSeries
namespace OMA.P_oeis_a230961

open OMA.S_oeis_a230961
open PowerSeries

/-- Coefficients `c(k, n)` of `0F1(; 2*k - 1/2; -t/16)` as a series in `t = X^2`. -/
private def f01Coeff (k : ℕ) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
      f01Coeff k n * (-1 / (8 * ((n + 1 : ℕ) : ℚ) * (4 * (k : ℚ) + 2 * (n : ℚ) - 1)))

/-- Even power series `F01 k = ∑_{n ≥ 0} f01Coeff k n * X^(2n)`. -/
private noncomputable def F01 (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => if m % 2 = 0 then f01Coeff k (m / 2) else 0

private lemma F01_coeff0 (k : ℕ) : coeff 0 (F01 k) = 1 := by
  simp [F01, f01Coeff]

private lemma F01_isUnit (k : ℕ) : IsUnit (F01 k) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff, F01_coeff0]
  exact isUnit_one

private noncomputable def invF01 (k : ℕ) : PowerSeries ℚ :=
  (((F01_isUnit k).unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)

private lemma F01_mul_invF01 (k : ℕ) : F01 k * invF01 k = 1 := by
  change ((F01_isUnit k).unit : PowerSeries ℚ) *
    (((F01_isUnit k).unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = 1
  exact Units.mul_inv (F01_isUnit k).unit

private lemma invF01_coeff0 (k : ℕ) : coeff 0 (invF01 k) = 1 := by
  have h0 := congrArg (coeff 0) (F01_mul_invF01 k)
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      F01_coeff0, one_mul, PowerSeries.coeff_one, if_pos rfl] at h0
  exact h0

private lemma odd_lin_ne_zero (a : ℤ) (h : a % 2 ≠ 0) : (a : ℚ) ≠ 0 := by
  intro hq
  have hz : a = 0 := by exact_mod_cast hq
  omega

private lemma f01_den_ne (k n : ℕ) : (4 * (k : ℚ) + 2 * (n : ℚ) - 1) ≠ 0 := by
  have h := odd_lin_ne_zero (4 * (k : ℤ) + 2 * (n : ℤ) - 1) (by omega)
  push_cast at h
  exact h

/-- Key shift identity:
`64 * (n + 1) * (n + 2) * (4*k - 1) * (4*k + 1) * f01Coeff k (n + 2) = f01Coeff (k + 1) n`. -/
private lemma f01Coeff_shift2 (k n : ℕ) :
    64 * ((n + 1 : ℕ) : ℚ) * ((n + 2 : ℕ) : ℚ) * (4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 1) *
        f01Coeff k (n + 2) =
      f01Coeff (k + 1) n := by
  induction n with
  | zero =>
      simp only [f01Coeff]
      have hd0 : (4 * (k : ℚ) - 1) ≠ 0 := by
        intro hc; exact f01_den_ne k 0 (by push_cast; linarith)
      have hd1 : (4 * (k : ℚ) + 1) ≠ 0 := by positivity
      have h0 : (4 * (k : ℚ) + 2 * ((0 : ℕ) : ℚ) - 1) = 4 * (k : ℚ) - 1 := by push_cast; ring
      have h1 : (4 * (k : ℚ) + 2 * ((1 : ℕ) : ℚ) - 1) = 4 * (k : ℚ) + 1 := by push_cast; ring
      rw [h0, h1]
      field_simp [hd0, hd1]
      norm_num
  | succ n ih =>
      have hL : f01Coeff k (n + 3) =
          f01Coeff k (n + 2) * (-1 / (8 * ((n + 3 : ℕ) : ℚ) * (4 * (k : ℚ) + 2 * ((n + 2 : ℕ) : ℚ) - 1))) := rfl
      have hR : f01Coeff (k + 1) (n + 1) =
          f01Coeff (k + 1) n * (-1 / (8 * ((n + 1 : ℕ) : ℚ) * (4 * ((k + 1 : ℕ) : ℚ) + 2 * (n : ℚ) - 1))) := rfl
      rw [show n + 1 + 2 = n + 3 from rfl, hL, hR, ← ih]
      have h1 : (4 * ((k + 1 : ℕ) : ℚ) + 2 * (n : ℚ) - 1) =
          (4 * (k : ℚ) + 2 * ((n + 2 : ℕ) : ℚ) - 1) := by push_cast; ring
      have hd : (4 * (k : ℚ) + 2 * ((n + 2 : ℕ) : ℚ) - 1) ≠ 0 := f01_den_ne k (n + 2)
      have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hn3 : ((n + 3 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [h1]
      field_simp [hd, hn1, hn3]

/-- Contiguous identity on `f01Coeff` at index `n` (degree `2n` in `X`). -/
private lemma f01Coeff_contiguous (k n : ℕ) :
    16 * (4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3) ^ 2 *
        (4 * (k : ℚ) + 5) * (4 * (k : ℚ) + 7) * f01Coeff k n =
      16 * (4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3) ^ 2 *
          (4 * (k : ℚ) + 5) * (4 * (k : ℚ) + 7) * f01Coeff (k + 1) n -
        8 * (4 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3) * (4 * (k : ℚ) + 5) * (4 * (k : ℚ) + 7) *
          (if n = 0 then 0 else f01Coeff (k + 1) (n - 1)) -
        (4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 7) *
          (if n < 2 then 0 else f01Coeff (k + 2) (n - 2)) := by
  cases n with
  | zero =>
      simp [f01Coeff]
  | succ m =>
      cases m with
      | zero =>
          simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, show (1 : ℕ) < 2 by omega, if_true]
          simp only [f01Coeff]
          have hd0 : (4 * (k : ℚ) + 2 * ((0 : ℕ) : ℚ) - 1) ≠ 0 := f01_den_ne k 0
          have hd1 : (4 * ((k + 1 : ℕ) : ℚ) + 2 * ((0 : ℕ) : ℚ) - 1) ≠ 0 := f01_den_ne (k + 1) 0
          push_cast at hd0 hd1 ⊢
          field_simp [hd0, hd1]
          ring
      | succ m =>
          simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel,
            show ¬ (m + 2 < 2) by omega]
          rw [show m + 2 - 2 = m from by omega]
          have hs0 := f01Coeff_shift2 k m
          have hs1 := f01Coeff_shift2 (k + 1) m
          have hstep1 : f01Coeff (k + 1) (m + 1) =
              f01Coeff (k + 1) m * (-1 / (8 * ((m + 1 : ℕ) : ℚ) * (4 * ((k + 1 : ℕ) : ℚ) + 2 * (m : ℚ) - 1))) := rfl
          have hstep2 : f01Coeff (k + 1) (m + 2) =
              f01Coeff (k + 1) (m + 1) * (-1 / (8 * ((m + 2 : ℕ) : ℚ) * (4 * ((k + 1 : ℕ) : ℚ) + 2 * ((m + 1 : ℕ) : ℚ) - 1))) := rfl
          have hk1 : (4 * (k : ℚ) - 1) ≠ 0 := by
            intro hc; exact f01_den_ne k 0 (by push_cast; linarith)
          have hk2 : (4 * (k : ℚ) + 1) ≠ 0 := by positivity
          have hd1 : (4 * (k : ℚ) + 2 * (m : ℚ) + 3) ≠ 0 := by positivity
          have hd2 : (4 * (k : ℚ) + 2 * (m : ℚ) + 5) ≠ 0 := by positivity
          have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have hm2 : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
          have hden0 : 64 * ((m + 1 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) * (4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 1) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hm1) hm2) hk1) hk2
          have hf0 : f01Coeff k (m + 2) =
              f01Coeff (k + 1) m /
                (64 * ((m + 1 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) * (4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 1)) := by
            rw [eq_div_iff hden0, mul_comm]; exact hs0
          have hs1' : f01Coeff (k + 2) m =
              64 * ((m + 1 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) * (4 * ((k + 1 : ℕ) : ℚ) - 1) *
                (4 * ((k + 1 : ℕ) : ℚ) + 1) * f01Coeff (k + 1) (m + 2) := hs1.symm
          have hnorm1 : (4 * ((k + 1 : ℕ) : ℚ) + 2 * (m : ℚ) - 1) = 4 * (k : ℚ) + 2 * (m : ℚ) + 3 := by
            push_cast; ring
          have hnorm2 : (4 * ((k + 1 : ℕ) : ℚ) + 2 * ((m + 1 : ℕ) : ℚ) - 1) = 4 * (k : ℚ) + 2 * (m : ℚ) + 5 := by
            push_cast; ring
          rw [hf0, hs1', hstep2, hstep1, hnorm1, hnorm2]
          push_cast
          field_simp [hk1, hk2, hd1, hd2, hm1, hm2]
          ring

/-- Constant factor `c0 k = 4*(4k-1)*(4k+1)*(4k+3) = 2*(4k+1)*(32k^2+16k-6)`. -/
private def c0 (k : ℕ) : ℚ :=
  4 * (4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3)

private lemma c0_eq (k : ℕ) :
    c0 k = 2 * (4 * (k : ℚ) + 1) * (32 * (k : ℚ) ^ 2 + 16 * (k : ℚ) - 6) := by
  unfold c0; ring

private lemma c0_ne_zero (k : ℕ) : c0 k ≠ 0 := by
  unfold c0
  have hk1 : (4 * (k : ℚ) - 1) ≠ 0 := by
    intro hc; exact f01_den_ne k 0 (by push_cast; linarith)
  have hk2 : (4 * (k : ℚ) + 1) ≠ 0 := by positivity
  have hk3 : (4 * (k : ℚ) + 3) ≠ 0 := by positivity
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hk1) hk2) hk3

/-- Power series contiguous identity for `F01`. -/
private lemma F01_contiguous (k : ℕ) :
    C (c0 k * c0 (k + 1)) * F01 k =
      (C (2 * (4 * (k : ℚ) + 1)) *
        (C (32 * (k : ℚ) ^ 2 + 16 * (k : ℚ) - 6) - X ^ 2)) *
        (C (c0 (k + 1)) * F01 (k + 1)) -
      C ((4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 7)) * X ^ 4 * F01 (k + 2) := by
  apply PowerSeries.ext; intro m
  have hR_rew :
      (C (2 * (4 * (k : ℚ) + 1)) *
        (C (32 * (k : ℚ) ^ 2 + 16 * (k : ℚ) - 6) - X ^ 2)) *
        (C (c0 (k + 1)) * F01 (k + 1)) =
      C (c0 k * c0 (k + 1)) * F01 (k + 1) -
        C (2 * (4 * (k : ℚ) + 1) * c0 (k + 1)) * (X ^ 2 * F01 (k + 1)) := by
    have hc := c0_eq k
    have hmul1 : C (c0 k * c0 (k + 1)) =
        C (2 * (4 * (k : ℚ) + 1)) *
          C (32 * (k : ℚ) ^ 2 + 16 * (k : ℚ) - 6) *
          C (c0 (k + 1)) := by
      rw [← map_mul, ← map_mul, hc]
    have hmul2 : C (2 * (4 * (k : ℚ) + 1) * c0 (k + 1)) =
        C (2 * (4 * (k : ℚ) + 1)) * C (c0 (k + 1)) := map_mul _ _ _
    rw [hmul1, hmul2]; ring
  rw [hR_rew, map_sub, map_sub]
  simp only [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hm : m % 2 = 0
  · obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n := ⟨m / 2, by omega⟩
    have he0 : (2 * n) % 2 = 0 := by omega
    have hd0 : (2 * n) / 2 = n := by omega
    have hF0 : coeff (2 * n) (F01 k) = f01Coeff k n := by simp [F01, he0, hd0]
    have hF1 : coeff (2 * n) (F01 (k + 1)) = f01Coeff (k + 1) n := by simp [F01, he0, hd0]
    have hF1s : (if 2 ≤ 2 * n then coeff (2 * n - 2) (F01 (k + 1)) else 0) =
        if n = 0 then 0 else f01Coeff (k + 1) (n - 1) := by
      by_cases hn : n = 0
      · subst hn; simp
      · have hge : 2 ≤ 2 * n := by omega
        have he1 : (2 * n - 2) % 2 = 0 := by omega
        have hd1 : (2 * n - 2) / 2 = n - 1 := by omega
        simp [hn, hge, F01, he1, hd1]
    have hF2s : (if 4 ≤ 2 * n then coeff (2 * n - 4) (F01 (k + 2)) else 0) =
        if n < 2 then 0 else f01Coeff (k + 2) (n - 2) := by
      by_cases hn : n < 2
      · have hlt : ¬ (4 ≤ 2 * n) := by omega
        simp [hn, hlt]
      · have hge : 4 ≤ 2 * n := by omega
        have he2 : (2 * n - 4) % 2 = 0 := by omega
        have hd2 : (2 * n - 4) / 2 = n - 2 := by omega
        simp [hn, hge, F01, he2, hd2]
    rw [hF0, hF1, hF1s, hF2s]
    have hcc : c0 k * c0 (k + 1) =
        16 * (4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3) ^ 2 *
          (4 * (k : ℚ) + 5) * (4 * (k : ℚ) + 7) := by
      unfold c0; push_cast; ring
    have hc1 : 2 * (4 * (k : ℚ) + 1) * c0 (k + 1) =
        8 * (4 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3) * (4 * (k : ℚ) + 5) * (4 * (k : ℚ) + 7) := by
      unfold c0; push_cast; ring
    simp only [← mul_assoc]
    rw [hcc, hc1]
    exact f01Coeff_contiguous k n
  · have hF0 : coeff m (F01 k) = 0 := by simp [F01, hm]
    have hF1 : coeff m (F01 (k + 1)) = 0 := by simp [F01, hm]
    have hF1s : (if 2 ≤ m then coeff (m - 2) (F01 (k + 1)) else 0) = 0 := by
      by_cases h2 : 2 ≤ m
      · have hm2 : (m - 2) % 2 ≠ 0 := by omega
        simp [h2, F01, hm2]
      · simp [h2]
    have hF2s : (if 4 ≤ m then coeff (m - 4) (F01 (k + 2)) else 0) = 0 := by
      by_cases h4 : 4 ≤ m
      · have hm4 : (m - 4) % 2 ≠ 0 := by omega
        simp [h4, F01, hm4]
      · simp [h4]
    rw [hF0, hF1, hF1s, hF2s]; ring

/-- Explicit solution `Q_sol k = c0 k * F01 k / F01 (k + 1)`. -/
private noncomputable def Q_sol (k : ℕ) : PowerSeries ℚ :=
  C (c0 k) * F01 k * invF01 (k + 1)

private lemma Q_sol_coeff0 (k : ℕ) : coeff 0 (Q_sol k) = c0 k := by
  rw [Q_sol, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul,
      PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff,
      F01_coeff0, invF01_coeff0]
  ring

private lemma Q_sol_isCF : IsCF230961 Q_sol := by
  intro k
  refine ⟨by rw [Q_sol_coeff0, c0_eq], ?_⟩
  have hmul := congrArg (· * invF01 (k + 2)) (F01_contiguous k)
  have hL : Q_sol k * Q_sol (k + 1) =
      C (c0 k * c0 (k + 1)) * F01 k * invF01 (k + 2) := by
    rw [Q_sol, Q_sol]
    calc C (c0 k) * F01 k * invF01 (k + 1) *
          (C (c0 (k + 1)) * F01 (k + 1) * invF01 (k + 2))
        = (C (c0 k) * C (c0 (k + 1))) * F01 k *
            (F01 (k + 1) * invF01 (k + 1)) * invF01 (k + 2) := by ring
      _ = C (c0 k * c0 (k + 1)) * F01 k * 1 * invF01 (k + 2) := by
            rw [← map_mul, F01_mul_invF01]
      _ = C (c0 k * c0 (k + 1)) * F01 k * invF01 (k + 2) := by ring
  rw [hL, hmul]
  calc ((C (2 * (4 * (k : ℚ) + 1)) *
          (C (32 * (k : ℚ) ^ 2 + 16 * (k : ℚ) - 6) - X ^ 2)) *
          (C (c0 (k + 1)) * F01 (k + 1)) -
        C ((4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 7)) * X ^ 4 * F01 (k + 2)) *
          invF01 (k + 2)
      = (C (2 * (4 * (k : ℚ) + 1)) *
          (C (32 * (k : ℚ) ^ 2 + 16 * (k : ℚ) - 6) - X ^ 2)) *
          (C (c0 (k + 1)) * F01 (k + 1) * invF01 (k + 2)) -
        C ((4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 7)) * X ^ 4 *
          (F01 (k + 2) * invF01 (k + 2)) := by ring
    _ = (C (2 * (4 * (k : ℚ) + 1)) *
          (C (32 * (k : ℚ) ^ 2 + 16 * (k : ℚ) - 6) - X ^ 2)) *
          Q_sol (k + 1) -
        C ((4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 7)) * X ^ 4 := by
          rw [Q_sol, F01_mul_invF01, mul_one]

/-- Uniqueness of `IsCF230961`. -/
private lemma cf_unique {Q1 Q2 : ℕ → PowerSeries ℚ}
    (h1 : IsCF230961 Q1) (h2 : IsCF230961 Q2) :
    ∀ n k, coeff n (Q1 k) = coeff n (Q2 k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro k
      cases n with
      | zero =>
          rw [(h1 k).1, (h2 k).1]
      | succ n =>
          have hdiff : ∀ Q : ℕ → PowerSeries ℚ, IsCF230961 Q →
              (Q k - C (c0 k)) * Q (k + 1) =
                -(C (2 * (4 * (k : ℚ) + 1)) * X ^ 2 * Q (k + 1)) -
                C ((4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 7)) * X ^ 4 := by
            intro Q hQ
            have h := (hQ k).2
            have hc : C (c0 k) =
                C (2 * (4 * (k : ℚ) + 1)) *
                  C (32 * (k : ℚ) ^ 2 + 16 * (k : ℚ) - 6) := by
              rw [← map_mul, c0_eq]
            calc (Q k - C (c0 k)) * Q (k + 1)
                = Q k * Q (k + 1) - C (c0 k) * Q (k + 1) := by ring
              _ = (C (2 * (4 * (k : ℚ) + 1)) *
                    (C (32 * (k : ℚ) ^ 2 + 16 * (k : ℚ) - 6) - X ^ 2)) *
                    Q (k + 1) -
                  C ((4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 7)) * X ^ 4 -
                  C (c0 k) * Q (k + 1) := by rw [h]
              _ = -(C (2 * (4 * (k : ℚ) + 1)) * X ^ 2 * Q (k + 1)) -
                  C ((4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 7)) * X ^ 4 := by
                    rw [hc]; ring
          have hc1 := congrArg (coeff (n + 1)) (hdiff Q1 h1)
          have hc2 := congrArg (coeff (n + 1)) (hdiff Q2 h2)
          rw [map_sub, map_neg, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at hc1 hc2
          have hrhs :
              -(2 * (4 * (k : ℚ) + 1) *
                  if 2 ≤ n + 1 then coeff (n + 1 - 2) (Q1 (k + 1)) else 0) -
                coeff (n + 1)
                  (C ((4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 7)) * X ^ 4) =
              -(2 * (4 * (k : ℚ) + 1) *
                  if 2 ≤ n + 1 then coeff (n + 1 - 2) (Q2 (k + 1)) else 0) -
                coeff (n + 1)
                  (C ((4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 7)) * X ^ 4) := by
            by_cases h2n : 2 ≤ n + 1
            · simp only [if_pos h2n]
              rw [ih (n + 1 - 2) (by omega) (k + 1)]
            · simp only [if_neg h2n]
          have hlhs : coeff (n + 1) ((Q1 k - C (c0 k)) * Q1 (k + 1)) =
              coeff (n + 1) ((Q2 k - C (c0 k)) * Q2 (k + 1)) := by
            rw [hc1, hc2, hrhs]
          have hsplit : ∀ Q : ℕ → PowerSeries ℚ, IsCF230961 Q →
              coeff (n + 1) ((Q k - C (c0 k)) * Q (k + 1)) =
                coeff (n + 1) (Q k) * c0 (k + 1) +
                ∑ i ∈ Finset.range n,
                  coeff (i + 1) (Q k) * coeff (n - i) (Q (k + 1)) := by
            intro Q hQ
            rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun i j => coeff i (Q k - C (c0 k)) *
                    coeff j (Q (k + 1))) (n + 1),
                Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_self]
            have h0 : coeff 0 (Q k - C (c0 k)) = 0 := by
              rw [map_sub, (hQ k).1, PowerSeries.coeff_zero_C, c0_eq, sub_self]
            have hlast : coeff (n + 1) (Q k - C (c0 k)) *
                coeff 0 (Q (k + 1)) = coeff (n + 1) (Q k) * c0 (k + 1) := by
              rw [map_sub, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero n), sub_zero,
                  (hQ (k + 1)).1, ← c0_eq]
            rw [h0, zero_mul, add_zero, hlast, add_comm]
            congr 1
            apply Finset.sum_congr rfl; intro i _
            rw [map_sub, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero i), sub_zero]
            have hsub : n + 1 - (i + 1) = n - i := by omega
            rw [hsub]
          rw [hsplit Q1 h1, hsplit Q2 h2] at hlhs
          have hsum_eq :
              ∑ i ∈ Finset.range n,
                coeff (i + 1) (Q1 k) * coeff (n - i) (Q1 (k + 1)) =
              ∑ i ∈ Finset.range n,
                coeff (i + 1) (Q2 k) * coeff (n - i) (Q2 (k + 1)) := by
            apply Finset.sum_congr rfl; intro i hi
            have hi' : i < n := Finset.mem_range.mp hi
            rw [ih (i + 1) (by omega) k, ih (n - i) (by omega) (k + 1)]
          rw [hsum_eq] at hlhs
          exact mul_right_cancel₀ (c0_ne_zero (k + 1)) (add_right_cancel hlhs)

/-- `cos(X/2)` and `sin(X/2)` as formal power series. -/
private noncomputable def cosHalf : PowerSeries ℚ := PowerSeries.rescale ((1 : ℚ) / 2) cosPS
private noncomputable def sinHalf : PowerSeries ℚ := PowerSeries.rescale ((1 : ℚ) / 2) sinPS

/-- `X * F01 1 = 2 * sin(X/2)`. -/
private lemma X_mul_F01_one : X * F01 1 = C 2 * sinHalf := by
  have hf1 : ∀ n, f01Coeff 1 n = ((-1 : ℚ) ^ n) / (4 ^ n * ((Nat.factorial (2 * n + 1) : ℕ) : ℚ)) := by
    intro n
    induction n with
    | zero => simp [f01Coeff]
    | succ n ih =>
        simp only [f01Coeff, ih]
        have hfac : Nat.factorial (2 * (n + 1) + 1) = (2 * n + 3) * (2 * n + 2) * Nat.factorial (2 * n + 1) := by
          rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
        have hf0 : ((Nat.factorial (2 * n + 1) : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hd : (2 * (n : ℚ) + 3) ≠ 0 := by positivity
        have hnorm : (4 * ((1 : ℕ) : ℚ) + 2 * (n : ℚ) - 1) = 2 * (n : ℚ) + 3 := by push_cast; ring
        rw [hfac, pow_succ, pow_succ, hnorm]
        push_cast
        field_simp [hf0, hn1, hd]
        ring
  apply PowerSeries.ext; intro m
  cases m with
  | zero =>
      rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul]
      simp [sinHalf, sinPS]
  | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, sinHalf, PowerSeries.coeff_rescale]
      by_cases hm : m % 2 = 0
      · obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n := ⟨m / 2, by omega⟩
        have he0 : (2 * n) % 2 = 0 := by omega
        have ho1 : (2 * n + 1) % 2 = 1 := by omega
        have hd0 : (2 * n) / 2 = n := by omega
        have hd1 : (2 * n + 1) / 2 = n := by omega
        simp only [F01, sinPS, PowerSeries.coeff_mk, he0, ho1, if_true, hd0, hd1, hf1]
        have hpow : ((1 : ℚ) / 2) ^ (2 * n + 1) = 1 / (2 * 4 ^ n) := by
          rw [pow_succ, one_div_pow, show (2 : ℚ) ^ (2 * n) = 4 ^ n by rw [pow_mul]; norm_num]
          ring
        rw [hpow]
        have hf0 : ((Nat.factorial (2 * n + 1) : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h4 : (4 : ℚ) ^ n ≠ 0 := by positivity
        field_simp [hf0, h4]
      · have ho1 : (m + 1) % 2 = 0 := by omega
        simp [F01, sinPS, hm, ho1]

/-- `F01 0 = cos(X/2) + (X/2) * sin(X/2)`. -/
private lemma F01_zero_eq : F01 0 = cosHalf + C ((1 : ℚ) / 2) * X * sinHalf := by
  have hf0 : ∀ n, f01Coeff 0 n =
      ((-1 : ℚ) ^ n) * (1 - 2 * (n : ℚ)) / (4 ^ n * ((Nat.factorial (2 * n) : ℕ) : ℚ)) := by
    intro n
    induction n with
    | zero => simp [f01Coeff]
    | succ n ih =>
        simp only [f01Coeff, ih]
        have hfac : Nat.factorial (2 * (n + 1)) = (2 * n + 2) * (2 * n + 1) * Nat.factorial (2 * n) := by
          rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
        have hfn : ((Nat.factorial (2 * n) : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hd : (2 * (n : ℚ) - 1) ≠ 0 := by
          intro hc; exact f01_den_ne 0 n (by push_cast; linarith)
        have hnorm : (4 * ((0 : ℕ) : ℚ) + 2 * (n : ℚ) - 1) = 2 * (n : ℚ) - 1 := by push_cast; ring
        rw [hfac, pow_succ, pow_succ, hnorm]
        push_cast
        field_simp [hfn, hn1, hd]
        ring
  apply PowerSeries.ext; intro m
  rw [map_add, mul_assoc, PowerSeries.coeff_C_mul]
  by_cases hm : m % 2 = 0
  · obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n := ⟨m / 2, by omega⟩
    cases n with
    | zero =>
        simp [F01, f01Coeff, cosHalf, cosPS, PowerSeries.coeff_zero_X_mul]
    | succ n =>
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
            cosHalf, sinHalf, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]
        have he0 : ((2 * n + 1) + 1) % 2 = 0 := by omega
        have hd0 : ((2 * n + 1) + 1) / 2 = n + 1 := by omega
        have ho1 : (2 * n + 1) % 2 = 1 := by omega
        have hd1 : (2 * n + 1) / 2 = n := by omega
        simp only [F01, cosPS, sinPS, PowerSeries.coeff_mk, he0, ho1, if_true, hd0, hd1, hf0]
        have hfac : Nat.factorial (2 * (n + 1)) = (2 * n + 2) * Nat.factorial (2 * n + 1) := by
          rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ]
        have hpow2 : ((1 : ℚ) / 2) ^ (2 * n + 1 + 1) = 1 / (4 * 4 ^ n) := by
          rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, one_div_pow,
              show (2 : ℚ) ^ (2 * (n + 1)) = 4 ^ (n + 1) by rw [pow_mul]; norm_num, pow_succ]
          ring
        have hpow1 : ((1 : ℚ) / 2) ^ (2 * n + 1) = 1 / (2 * 4 ^ n) := by
          rw [pow_succ, one_div_pow, show (2 : ℚ) ^ (2 * n) = 4 ^ n by rw [pow_mul]; norm_num]
          ring
        have hfn : ((Nat.factorial (2 * n + 1) : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h4 : (4 : ℚ) ^ n ≠ 0 := by positivity
        rw [hpow2, hpow1, show (2 * n + 1 + 1) = 2 * (n + 1) by omega, hfac, pow_succ, pow_succ]
        push_cast
        field_simp [hfn, h4]
        ring
  · have hF0 : coeff m (F01 0) = 0 := by simp [F01, hm]
    have hC0 : coeff m cosHalf = 0 := by simp [cosHalf, cosPS, hm]
    cases m with
    | zero => omega
    | succ m =>
        have hme : m % 2 = 0 := by omega
        have hS0 : coeff m sinHalf = 0 := by
          simp [sinHalf, sinPS, show m % 2 ≠ 1 by omega]
        rw [hF0, hC0, PowerSeries.coeff_succ_X_mul, hS0]; ring

/-- Double-angle identities for `cosPS` and `sinPS`:
`cosHalf^2 + sinHalf^2 = 1`, `cosHalf^2 - sinHalf^2 = cosPS`, `2 * sinHalf * cosHalf = sinPS`. -/
private lemma deriv_cosPS : PowerSeries.derivative ℚ cosPS = -sinPS := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_derivative, map_neg]
  simp only [cosPS, sinPS, PowerSeries.coeff_mk]
  by_cases h : n % 2 = 1
  · have h1 : (n + 1) % 2 = 0 := by omega
    have hd : (n + 1) / 2 = n / 2 + 1 := by omega
    simp only [h, h1, if_true, hd, pow_succ, Nat.factorial_succ]
    have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hfn : ((Nat.factorial n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast; field_simp [hn1, hfn]
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h1]

private lemma deriv_sinPS : PowerSeries.derivative ℚ sinPS = cosPS := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_derivative]
  simp only [cosPS, sinPS, PowerSeries.coeff_mk]
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 = 1 := by omega
    have hd : (n + 1) / 2 = n / 2 := by omega
    simp only [h, h1, if_true, hd, Nat.factorial_succ]
    have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hfn : ((Nat.factorial n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast; field_simp [hn1, hfn]
  · have h1 : (n + 1) % 2 ≠ 1 := by omega
    simp [h, h1]

private lemma deriv_rescale (a : ℚ) (f : PowerSeries ℚ) :
    PowerSeries.derivative ℚ (PowerSeries.rescale a f) =
      C a * PowerSeries.rescale a (PowerSeries.derivative ℚ f) := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_rescale, PowerSeries.coeff_derivative, pow_succ]
  ring

private lemma eq_of_deriv_zero {f : PowerSeries ℚ}
    (h0 : coeff 0 f = 0) (hd : PowerSeries.derivative ℚ f = 0) : f = 0 := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero => rw [h0, map_zero]
  | succ n =>
      have hc := congrArg (coeff n) hd
      rw [PowerSeries.coeff_derivative, map_zero] at hc
      have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
      rw [(mul_eq_zero.mp hc).resolve_right hn1, map_zero]

private lemma double_angle_identities :
    cosHalf ^ 2 + sinHalf ^ 2 = 1 ∧
    cosHalf ^ 2 - sinHalf ^ 2 = cosPS ∧
    C 2 * sinHalf * cosHalf = sinPS := by
  have hdC : PowerSeries.derivative ℚ cosHalf = -(C ((1 : ℚ) / 2) * sinHalf) := by
    rw [cosHalf, deriv_rescale, deriv_cosPS, map_neg, mul_neg]; rfl
  have hdS : PowerSeries.derivative ℚ sinHalf = C ((1 : ℚ) / 2) * cosHalf := by
    rw [sinHalf, deriv_rescale, deriv_sinPS]; rfl
  have hch0 : PowerSeries.constantCoeff cosHalf = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, cosHalf, PowerSeries.coeff_rescale]
    simp [cosPS]
  have hsh0 : PowerSeries.constantCoeff sinHalf = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, sinHalf, PowerSeries.coeff_rescale]
    simp [sinPS]
  have hc0 : PowerSeries.constantCoeff cosPS = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [cosPS]
  have hs0 : PowerSeries.constantCoeff sinPS = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [sinPS]
  have h1 : cosHalf ^ 2 + sinHalf ^ 2 = 1 := by
    apply sub_eq_zero.mp
    apply eq_of_deriv_zero
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_add, map_pow, map_pow, map_one, hch0, hsh0]
      norm_num
    · rw [map_sub, Derivation.map_one_eq_zero, sub_zero, map_add,
          Derivation.leibniz_pow, Derivation.leibniz_pow, hdC, hdS]
      simp only [Nat.cast_ofNat, smul_eq_mul, nsmul_eq_mul]; ring
  -- For D1 = cosHalf^2 - sinHalf^2 - cosPS and D2 = 2*sinHalf*cosHalf - sinPS,
  -- D1' = -D2 and D2' = D1 with D1(0) = D2(0) = 0, so D1 = 0 and D2 = 0!
  let D1 : PowerSeries ℚ := cosHalf ^ 2 - sinHalf ^ 2 - cosPS
  let D2 : PowerSeries ℚ := C 2 * sinHalf * cosHalf - sinPS
  have hdD1 : PowerSeries.derivative ℚ D1 = -D2 := by
    dsimp only [D1, D2]
    rw [map_sub, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow, hdC, hdS, deriv_cosPS]
    simp only [Nat.cast_ofNat, smul_eq_mul, nsmul_eq_mul]
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, pow_one]
    have h2 : (2 : PowerSeries ℚ) * C ((1 : ℚ) / 2) = 1 := by
      have : (2 : PowerSeries ℚ) = C 2 := rfl
      rw [this, ← map_mul]; norm_num
    have hC2 : C (2 : ℚ) = (2 : PowerSeries ℚ) := rfl
    calc 2 * (cosHalf * -(C (1 / 2) * sinHalf)) -
            2 * (sinHalf * (C (1 / 2) * cosHalf)) - -sinPS
        = -((2 * C (1 / 2)) * (2 * sinHalf * cosHalf)) + sinPS := by ring
      _ = -(C 2 * sinHalf * cosHalf - sinPS) := by rw [h2, one_mul, hC2]; ring
  have hdD2 : PowerSeries.derivative ℚ D2 = D1 := by
    dsimp only [D1, D2]
    rw [map_sub, Derivation.leibniz, Derivation.leibniz, PowerSeries.derivative_C, hdS, hdC, deriv_sinPS]
    simp only [smul_eq_mul, mul_zero, add_zero]
    have h2 : C (2 : ℚ) * C ((1 : ℚ) / 2) = 1 := by
      rw [← map_mul]; norm_num
    calc C 2 * sinHalf * -(C (1 / 2) * sinHalf) +
            cosHalf * (C 2 * (C (1 / 2) * cosHalf)) - cosPS
        = (C 2 * C (1 / 2)) * (cosHalf ^ 2 - sinHalf ^ 2) - cosPS := by ring
      _ = cosHalf ^ 2 - sinHalf ^ 2 - cosPS := by rw [h2, one_mul]
  have hD_zero : ∀ n, coeff n D1 = 0 ∧ coeff n D2 = 0 := by
    intro n
    induction n with
    | zero =>
        constructor
        · dsimp only [D1]
          rw [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_sub, map_pow, map_pow,
              hch0, hsh0, hc0]
          norm_num
        · dsimp only [D2]
          rw [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_mul, map_mul,
              PowerSeries.constantCoeff_C, hsh0, hch0, hs0]
          norm_num
    | succ n ih =>
        have h1' := congrArg (coeff n) hdD1
        have h2' := congrArg (coeff n) hdD2
        rw [PowerSeries.coeff_derivative, map_neg, ih.2, neg_zero] at h1'
        rw [PowerSeries.coeff_derivative, ih.1] at h2'
        have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
        exact ⟨(mul_eq_zero.mp h1').resolve_right hn1, (mul_eq_zero.mp h2').resolve_right hn1⟩
  exact ⟨h1, sub_eq_zero.mp (PowerSeries.ext fun n => (hD_zero n).1),
    sub_eq_zero.mp (PowerSeries.ext fun n => (hD_zero n).2)⟩

/-- Core algebraic identity:
`cosPS * (Q_sol 0 + 6*X + 3*X^2 - 12*X) = (1 + sinPS) * (Q_sol 0 + 6*X + 3*X^2)`. -/
private lemma cosPS_mul_Q0_eq :
    cosPS * (Q_sol 0 + C 6 * X + C 3 * X ^ 2 -
        C 12 * X) =
      (1 + sinPS) * (Q_sol 0 + C 6 * X + C 3 * X ^ 2) := by
  have hQ0 : Q_sol 0 * F01 1 = -(C 12) * F01 0 := by
    rw [Q_sol]
    have hc0 : c0 0 = -12 := by unfold c0; norm_num
    rw [hc0, map_neg]
    calc -(C 12) * F01 0 * invF01 1 * F01 1
        = -(C 12) * F01 0 * (F01 1 * invF01 1) := by ring
      _ = -(C 12) * F01 0 := by rw [F01_mul_invF01, mul_one]
  -- Multiply by X * F01 1 = 2 * sinHalf:
  have hXQ0 : X * F01 1 *
      (Q_sol 0 + C 6 * X + C 3 * X ^ 2) =
      -(C 12) * X * (cosHalf - sinHalf) := by
    calc X * F01 1 *
          (Q_sol 0 + C 6 * X + C 3 * X ^ 2)
        = X * (Q_sol 0 * F01 1) +
          (C 6 * X + C 3 * X ^ 2) *
            (X * F01 1) := by ring
      _ = X * (-(C 12) * F01 0) +
          (C 6 * X + C 3 * X ^ 2) *
            (C 2 * sinHalf) := by rw [hQ0, X_mul_F01_one]
      _ = -(C 12) * X *
            (cosHalf + C ((1 : ℚ) / 2) * X * sinHalf) +
          (C 6 * X + C 3 * X ^ 2) *
            (C 2 * sinHalf) := by rw [F01_zero_eq]; ring
      _ = -(C 12) * X * (cosHalf - sinHalf) := by
            have h12 : C (12 : ℚ) * C ((1 : ℚ) / 2) = C 6 := by
              rw [← map_mul]; norm_num
            have h62 : C (6 : ℚ) * C 2 = C 12 := by
              rw [← map_mul]; norm_num
            have h32 : C (3 : ℚ) * C 2 = C 6 := by
              rw [← map_mul]; norm_num
            calc -(C 12) * X *
                    (cosHalf + C ((1 : ℚ) / 2) * X * sinHalf) +
                  (C 6 * X + C 3 * X ^ 2) *
                    (C 2 * sinHalf)
                = -(C 12) * X * cosHalf -
                  (C 12 * C (1 / 2)) * X ^ 2 * sinHalf +
                  (C 6 * C 2) * X * sinHalf +
                  (C 3 * C 2) * X ^ 2 * sinHalf := by ring
              _ = -(C 12) * X * (cosHalf - sinHalf) := by
                    rw [h12, h62, h32]; ring
  rcases double_angle_identities with ⟨hpyth, hcos, hsin⟩
  have hmul_X : X * F01 1 *
      (cosPS * (Q_sol 0 + C 6 * X + C 3 * X ^ 2 -
          C 12 * X) -
        (1 + sinPS) * (Q_sol 0 + C 6 * X + C 3 * X ^ 2)) = 0 := by
    have hL : X * F01 1 *
        (cosPS * (Q_sol 0 + C 6 * X + C 3 * X ^ 2 -
            C 12 * X)) =
        cosPS * (-(C 12) * X * (cosHalf - sinHalf) -
          C 12 * X * (C 2 * sinHalf)) := by
      calc X * F01 1 *
            (cosPS * (Q_sol 0 + C 6 * X + C 3 * X ^ 2 -
                C 12 * X))
          = cosPS * (X * F01 1 *
              (Q_sol 0 + C 6 * X + C 3 * X ^ 2) -
              C 12 * X * (X * F01 1)) := by ring
        _ = cosPS * (-(C 12) * X * (cosHalf - sinHalf) -
              C 12 * X * (C 2 * sinHalf)) := by
              rw [hXQ0, X_mul_F01_one]
    have hR : X * F01 1 *
        ((1 + sinPS) * (Q_sol 0 + C 6 * X + C 3 * X ^ 2)) =
        (1 + sinPS) * (-(C 12) * X * (cosHalf - sinHalf)) := by
      calc X * F01 1 *
            ((1 + sinPS) * (Q_sol 0 + C 6 * X + C 3 * X ^ 2))
          = (1 + sinPS) * (X * F01 1 *
              (Q_sol 0 + C 6 * X + C 3 * X ^ 2)) := by ring
        _ = (1 + sinPS) * (-(C 12) * X * (cosHalf - sinHalf)) := by rw [hXQ0]
    rw [mul_sub, hL, hR, ← hcos, ← hsin, ← hpyth]
    have hC2 : C (2 : ℚ) = (2 : PowerSeries ℚ) := rfl
    rw [hC2]; ring
  -- Cancel F01 1 (unit) and X!
  let W : PowerSeries ℚ :=
    cosPS * (Q_sol 0 + C 6 * X + C 3 * X ^ 2 -
        C 12 * X) -
      (1 + sinPS) * (Q_sol 0 + C 6 * X + C 3 * X ^ 2)
  have hmul_X' : X * W = 0 := by
    have h := congrArg (· * invF01 1) hmul_X
    rw [zero_mul] at h
    calc X * W
        = X * (F01 1 * invF01 1) * W := by rw [F01_mul_invF01, mul_one]
      _ = (X * F01 1 * W) * invF01 1 := by ring
      _ = 0 := h
  apply sub_eq_zero.mp
  apply PowerSeries.ext; intro n
  have hc := congrArg (coeff (n + 1)) hmul_X'
  rw [PowerSeries.coeff_succ_X_mul, map_zero] at hc
  exact hc

end OMA.P_oeis_a230961

theorem OMA.solution : type_of% @OMA.S_oeis_a230961.main := by
  intro Q E hQ hE
  have hQ0 : Q 0 = OMA.P_oeis_a230961.Q_sol 0 := by
    apply PowerSeries.ext; intro n
    exact OMA.P_oeis_a230961.cf_unique hQ OMA.P_oeis_a230961.Q_sol_isCF n 0
  rw [hQ0]
  have hcos_unit : IsUnit OMA.S_oeis_a230961.cosPS := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [OMA.S_oeis_a230961.cosPS]
  have hmul : OMA.S_oeis_a230961.cosPS *
      ((1 - X) ^ 2 *
        (OMA.P_oeis_a230961.Q_sol 0 + C 6 * X +
          C 3 * X ^ 2) * E -
      (OMA.P_oeis_a230961.Q_sol 0 + C 6 * X +
        C 3 * X ^ 2 - C 12 * X)) = 0 := by
    have h1 := OMA.P_oeis_a230961.cosPS_mul_Q0_eq
    calc OMA.S_oeis_a230961.cosPS *
          ((1 - X) ^ 2 *
            (OMA.P_oeis_a230961.Q_sol 0 + C 6 * X +
              C 3 * X ^ 2) * E -
          (OMA.P_oeis_a230961.Q_sol 0 + C 6 * X +
            C 3 * X ^ 2 - C 12 * X))
        = (OMA.P_oeis_a230961.Q_sol 0 + C 6 * X +
            C 3 * X ^ 2) *
            ((1 - X) ^ 2 * OMA.S_oeis_a230961.cosPS * E) -
          OMA.S_oeis_a230961.cosPS *
            (OMA.P_oeis_a230961.Q_sol 0 + C 6 * X +
              C 3 * X ^ 2 - C 12 * X) := by ring
      _ = (OMA.P_oeis_a230961.Q_sol 0 + C 6 * X +
            C 3 * X ^ 2) * (1 + OMA.S_oeis_a230961.sinPS) -
          (1 + OMA.S_oeis_a230961.sinPS) *
            (OMA.P_oeis_a230961.Q_sol 0 + C 6 * X +
              C 3 * X ^ 2) := by rw [hE, h1]
      _ = 0 := by ring
  exact sub_eq_zero.mp (hcos_unit.mul_right_eq_zero.mp hmul)
