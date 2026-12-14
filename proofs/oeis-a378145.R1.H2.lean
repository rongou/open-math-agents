import OMAReductions.R_oeis_a378145_R1

-- Step oeis-a378145.R1.H2: hypothesis H2 of reduction oeis-a378145.R1
-- Credit: @moopmopper
-- H2 := ∀ n, ∑_{k ≤ n} (1 + floor(k/2)) T(n, k) = catalan (n+1)
-- (second conjecture of Werner Schulte in OEIS A378145, T(n,k) = [x^n] (1 + x C)(x C)^k).
-- Proof. Write a N m for the coefficient of x^N in C^m, C the Catalan series, so that
--   T(k+N, k) = a N k + a (N-1) (k+1)   (second term absent for N = 0),
-- with a 0 m = 1, a (N+1) (m+1) = a (N+1) m + a N (m+2) and the hockey-stick identity
-- a N (k+1) = sum_{p<=N} a (N-p) (k+p). Put W N j = sum_{k<=N} (1 + floor(k/2)) a (N-k) (k+j).
-- Since 1 + floor((k+2)/2) = (1 + floor(k/2)) + 1, peeling k = 0, 1 gives
--   W (N+2) j = a (N+2) (j+1) + W N (j+2),
-- and then W (N+1) j + W N (j+1) = a (N+1) (j+2) by induction in steps of two. The row sum is
-- W n 0 + W (n-1) 1 = a n 2 = catalan (n+1), because C = 1 + x C^2.

namespace OMA.P_oeis_a378145_R1_H2

open Finset PowerSeries OMA.S_oeis_a378145

/-- The coefficient of `x^n` in the `m`-th power of the Catalan series. -/
noncomputable def a (n m : ℕ) : ℤ := PowerSeries.coeff n (Cx ^ m)

theorem Cx_map : Cx = PowerSeries.map (Nat.castRingHom ℤ) catalanSeries := by
  ext n
  simp [Cx, PowerSeries.coeff_map, PowerSeries.catalanSeries_coeff]

theorem Cx_eq : Cx = 1 + X * Cx ^ 2 := by
  have h2 : PowerSeries.map (Nat.castRingHom ℤ) (catalanSeries ^ 2 * X + 1)
      = PowerSeries.map (Nat.castRingHom ℤ) catalanSeries := by
    rw [catalanSeries_sq_mul_X_add_one]
  simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] at h2
  rw [← Cx_map] at h2
  calc Cx = Cx ^ 2 * X + 1 := h2.symm
    _ = 1 + X * Cx ^ 2 := by ring

theorem const_one : PowerSeries.constantCoeff Cx = 1 := by
  have h := congrArg PowerSeries.constantCoeff Cx_eq
  simp only [map_add, map_one, map_mul, PowerSeries.constantCoeff_X, zero_mul, add_zero] at h
  exact h

theorem a_zero (m : ℕ) : a 0 m = 1 := by
  unfold a
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, const_one, one_pow]

theorem a_succ_zero (n : ℕ) : a (n + 1) 0 = 0 := by
  unfold a
  rw [pow_zero, PowerSeries.coeff_one]
  simp

theorem a_rec (n m : ℕ) : a (n + 1) (m + 1) = a (n + 1) m + a n (m + 1 + 1) := by
  have hp : Cx ^ (m + 1) = Cx ^ m + X * Cx ^ (m + 1 + 1) := by
    calc Cx ^ (m + 1) = Cx ^ m * Cx := pow_succ _ _
      _ = Cx ^ m * (1 + X * Cx ^ 2) := congrArg (fun t => Cx ^ m * t) Cx_eq
      _ = Cx ^ m + X * Cx ^ (m + 1 + 1) := by ring
  unfold a
  rw [hp, map_add, PowerSeries.coeff_succ_X_mul]

theorem hockey : ∀ n k : ℕ, a n (k + 1) = ∑ p ∈ range (n + 1), a (n - p) (k + p) := by
  intro n
  induction n with
  | zero =>
    intro k
    simp [a_zero]
  | succ n ih =>
    intro k
    rw [a_rec, ih (k + 1), Finset.sum_range_succ' _ (n + 1)]
    have hs : ∑ p ∈ range (n + 1), a (n + 1 - (p + 1)) (k + (p + 1))
        = ∑ p ∈ range (n + 1), a (n - p) (k + 1 + p) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Nat.add_sub_add_right, show k + (p + 1) = k + 1 + p by omega]
    rw [hs]
    simp only [Nat.sub_zero, Nat.add_zero]
    ring

/-- `T (k + N) k` in terms of the coefficients `a`. -/
theorem T_add (N k : ℕ) :
    T (k + N) k = a N k + (if 0 < N then a (N - 1) (k + 1) else 0) := by
  have h : (1 + X * Cx) * (X * Cx) ^ k = X ^ k * Cx ^ k + X ^ (k + 1) * Cx ^ (k + 1) := by ring
  unfold T a
  rw [h, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
    if_pos (Nat.le_add_right k N), Nat.add_sub_cancel_left]
  congr 1
  by_cases hN : 0 < N
  · rw [if_pos hN, if_pos (by omega), show k + N - (k + 1) = N - 1 by omega]
  · rw [if_neg hN, if_neg (by omega)]

theorem c_step (k : ℕ) : ((1 + (k + 1 + 1) / 2 : ℕ) : ℤ) = ((1 + k / 2 : ℕ) : ℤ) + 1 := by
  have h : (k + 1 + 1) / 2 = k / 2 + 1 := by omega
  rw [h]
  push_cast
  ring

theorem peel2 (f : ℕ → ℤ) (n : ℕ) :
    ∑ k ∈ range (n + 1 + 1 + 1), f k = ∑ k ∈ range (n + 1), f (k + 1 + 1) + f (0 + 1) + f 0 := by
  rw [Finset.sum_range_succ' f (n + 1 + 1), Finset.sum_range_succ' (fun k => f (k + 1)) (n + 1)]

/-- The weighted sum `∑_{k ≤ n} (1 + ⌊k/2⌋) a (n - k) (k + j)`. -/
noncomputable def W (n j : ℕ) : ℤ :=
  ∑ k ∈ range (n + 1), ((1 + k / 2 : ℕ) : ℤ) * a (n - k) (k + j)

theorem W_zero (j : ℕ) : W 0 j = 1 := by
  unfold W
  simp [a_zero]

theorem W_one (j : ℕ) : W (0 + 1) j = a (0 + 1) (j + 1) := by
  rw [a_rec 0 j, a_zero]
  unfold W
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp [a_zero]

theorem W_rec (n j : ℕ) : W (n + 1 + 1) j = a (n + 1 + 1) (j + 1) + W n (j + 1 + 1) := by
  have eW : W (n + 1 + 1) j
      = ∑ k ∈ range (n + 1),
          ((1 + (k + 1 + 1) / 2 : ℕ) : ℤ) * a (n + 1 + 1 - (k + 1 + 1)) (k + 1 + 1 + j)
        + ((1 + (0 + 1) / 2 : ℕ) : ℤ) * a (n + 1 + 1 - (0 + 1)) (0 + 1 + j)
        + ((1 + 0 / 2 : ℕ) : ℤ) * a (n + 1 + 1 - 0) (0 + j) :=
    peel2 (fun k => ((1 + k / 2 : ℕ) : ℤ) * a (n + 1 + 1 - k) (k + j)) n
  have eH : a (n + 1 + 1) (j + 1)
      = ∑ p ∈ range (n + 1), a (n + 1 + 1 - (p + 1 + 1)) (j + (p + 1 + 1))
        + a (n + 1 + 1 - (0 + 1)) (j + (0 + 1)) + a (n + 1 + 1 - 0) (j + 0) := by
    rw [hockey (n + 1 + 1) j]
    exact peel2 (fun p => a (n + 1 + 1 - p) (j + p)) n
  have eS : ∑ k ∈ range (n + 1),
        ((1 + (k + 1 + 1) / 2 : ℕ) : ℤ) * a (n + 1 + 1 - (k + 1 + 1)) (k + 1 + 1 + j)
      = ∑ p ∈ range (n + 1), a (n + 1 + 1 - (p + 1 + 1)) (j + (p + 1 + 1)) + W n (j + 1 + 1) := by
    unfold W
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [c_step, Nat.add_sub_add_right, Nat.add_sub_add_right,
      show k + 1 + 1 + j = k + (j + 1 + 1) by omega, show j + (k + 1 + 1) = k + (j + 1 + 1) by omega]
    ring
  have b1 : ((1 + (0 + 1) / 2 : ℕ) : ℤ) = 1 := by norm_num
  have b0 : ((1 + 0 / 2 : ℕ) : ℤ) = 1 := by norm_num
  rw [eW, eH, eS]
  simp only [b1, b0, one_mul]
  rw [show 0 + 1 + j = j + (0 + 1) by omega, show 0 + j = j + 0 by omega]
  ring

theorem V_aux : ∀ n : ℕ, (∀ j : ℕ, W (n + 1) j + W n (j + 1) = a (n + 1) (j + 1 + 1)) ∧
    (∀ j : ℕ, W (n + 1 + 1) j + W (n + 1) (j + 1) = a (n + 1 + 1) (j + 1 + 1)) := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro j
      rw [W_one, W_zero, a_rec 0 (j + 1), a_zero]
    · intro j
      rw [W_rec 0 j, W_zero, W_one, a_rec (0 + 1) (j + 1), a_rec 0 (j + 1 + 1), a_zero]
      ring
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    intro j
    have h := ih.1 (j + 1 + 1)
    rw [W_rec (n + 1) j, W_rec n (j + 1), a_rec (n + 1 + 1) (j + 1), a_rec (n + 1) (j + 1 + 1)]
    linarith

theorem a_two (n : ℕ) : a n (0 + 1 + 1) = (catalan (n + 1) : ℤ) := by
  have h := congrArg (PowerSeries.coeff (n + 1)) Cx_eq
  rw [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n),
    zero_add] at h
  unfold a
  rw [show 0 + 1 + 1 = 2 by norm_num, ← h]
  simp [Cx]

end OMA.P_oeis_a378145_R1_H2

open OMA.P_oeis_a378145_R1_H2 OMA.S_oeis_a378145 Finset in
theorem OMA.solution : OMA.R_oeis_a378145_R1.H2 := by
  intro n
  have hterm : ∀ k ∈ range (n + 1), ((1 + k / 2 : ℕ) : ℤ) * T n k
      = ((1 + k / 2 : ℕ) : ℤ) * a (n - k) k
        + ((1 + k / 2 : ℕ) : ℤ) * (if 0 < n - k then a (n - k - 1) (k + 1) else 0) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have e1 : T n k = a (n - k) k + (if 0 < n - k then a (n - k - 1) (k + 1) else 0) := by
      have h := T_add (n - k) k
      rwa [Nat.add_sub_cancel' hkn] at h
    rw [e1, mul_add]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hW : ∑ k ∈ range (n + 1), ((1 + k / 2 : ℕ) : ℤ) * a (n - k) k = W n 0 := by
    unfold W
    apply Finset.sum_congr rfl
    intro k _
    simp
  rw [hW]
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp [W, a_zero]
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have h2 : ∑ k ∈ range (n' + 1 + 1),
          ((1 + k / 2 : ℕ) : ℤ) * (if 0 < n' + 1 - k then a (n' + 1 - k - 1) (k + 1) else 0)
        = W n' (0 + 1) := by
      rw [Finset.sum_range_succ]
      have hlast : ((1 + (n' + 1) / 2 : ℕ) : ℤ) *
          (if 0 < n' + 1 - (n' + 1) then a (n' + 1 - (n' + 1) - 1) (n' + 1 + 1) else 0) = 0 := by
        rw [if_neg (by omega), mul_zero]
      rw [hlast, add_zero]
      unfold W
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [if_pos (by omega), show n' + 1 - k - 1 = n' - k by omega,
        show k + 1 = k + (0 + 1) by omega]
    rw [h2, (V_aux n').1 0, a_two]
