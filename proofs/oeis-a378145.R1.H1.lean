import OMAReductions.R_oeis_a378145_R1

-- Step oeis-a378145.R1.H1: hypothesis H1 of reduction oeis-a378145.R1
-- Credit: @moopmopper
-- H1 := ∀ n k m, k ≤ n → 0 < m → ∑_{i ≤ n-k} C(i+m-1, i) T(n, i+k) = T(n+m, m+k)
-- (first conjecture of Werner Schulte in OEIS A378145, T(n,k) = [x^n] (1 + x C)(x C)^k).
-- Proof. Write a N m for the coefficient of x^N in C^m, C the Catalan series, so that
--   T(k+N, k) = a N k + a (N-1) (k+1)   (second term absent for N = 0).
-- From C = 1 + x C^2:  a 0 m = 1,  a (N+1) 0 = 0,  a (N+1) (m+1) = a (N+1) m + a N (m+2), hence
-- (induction on j, then N, with Pascal's rule)
--   sum_{p<=N} C(j+p, p) a (N-p) (p+k) = a N (j+k+1),
-- the coefficient form of C^k (1 - x C)^-(j+1) = C^(j+k+1). Applying it with j = m-1 to both parts
-- of T gives a N (m+k) + a (N-1) (m+k+1) = T(n+m, m+k) for N = n-k.

namespace OMA.P_oeis_a378145_R1_H1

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

theorem R_eq : ∀ j n k : ℕ,
    ∑ p ∈ range (n + 1), ((j + p).choose p : ℤ) * a (n - p) (p + k) = a n (j + k + 1) := by
  intro j
  induction j with
  | zero =>
    intro n k
    rw [show 0 + k + 1 = k + 1 by omega, hockey n k]
    apply Finset.sum_congr rfl
    intro p _
    rw [Nat.zero_add, Nat.choose_self, Nat.cast_one, one_mul, Nat.add_comm p k]
  | succ j ihj =>
    intro n
    induction n with
    | zero =>
      intro k
      simp [a_zero]
    | succ n ihn =>
      intro k
      rw [Finset.sum_range_succ' _ (n + 1)]
      have h1 : ∑ p ∈ range (n + 1),
            ((j + 1 + (p + 1)).choose (p + 1) : ℤ) * a (n + 1 - (p + 1)) (p + 1 + k)
          = ∑ p ∈ range (n + 1), ((j + 1 + p).choose p : ℤ) * a (n - p) (p + (k + 1))
            + ∑ p ∈ range (n + 1),
                ((j + (p + 1)).choose (p + 1) : ℤ) * a (n + 1 - (p + 1)) (p + 1 + k) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        have hc : (j + 1 + (p + 1)).choose (p + 1)
            = (j + 1 + p).choose p + (j + (p + 1)).choose (p + 1) := by
          have e1 : j + 1 + (p + 1) = (j + 1 + p) + 1 := by omega
          have e2 : j + (p + 1) = j + 1 + p := by omega
          rw [e1, e2, Nat.choose_succ_succ']
        rw [hc, Nat.add_sub_add_right, show p + 1 + k = p + (k + 1) by omega]
        push_cast
        ring
      have hA : ∑ p ∈ range (n + 1), ((j + 1 + p).choose p : ℤ) * a (n - p) (p + (k + 1))
          = a n (j + 1 + (k + 1) + 1) := ihn (k + 1)
      have hB : ∑ p ∈ range (n + 1),
            ((j + (p + 1)).choose (p + 1) : ℤ) * a (n + 1 - (p + 1)) (p + 1 + k)
          + ((j + 0).choose 0 : ℤ) * a (n + 1 - 0) (0 + k) = a (n + 1) (j + k + 1) := by
        have h := ihj (n + 1) k
        rw [Finset.sum_range_succ' _ (n + 1)] at h
        exact h
      have hrec := a_rec n (j + k + 1)
      have e0 : ((j + 1 + 0).choose 0 : ℤ) = ((j + 0).choose 0 : ℤ) := by simp
      rw [h1, hA, e0, show j + 1 + k + 1 = j + k + 1 + 1 by omega, hrec,
        show j + 1 + (k + 1) + 1 = j + k + 1 + 1 + 1 by omega]
      linarith [hB]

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

end OMA.P_oeis_a378145_R1_H1

open OMA.P_oeis_a378145_R1_H1 OMA.S_oeis_a378145 Finset in
theorem OMA.solution : OMA.R_oeis_a378145_R1.H1 := by
  intro n k m hk hm
  obtain ⟨N, rfl⟩ : ∃ N, n = k + N := ⟨n - k, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have hterm : ∀ i ∈ range (N + 1), ((i + (j + 1) - 1).choose i : ℤ) * T (k + N) (i + k)
      = ((j + i).choose i : ℤ) * a (N - i) (i + k)
        + ((j + i).choose i : ℤ) * (if 0 < N - i then a (N - i - 1) (i + k + 1) else 0) := by
    intro i hi
    have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have e1 : k + N = (i + k) + (N - i) := by omega
    have e2 : i + (j + 1) - 1 = j + i := by omega
    rw [e1, T_add, e2, mul_add]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have h1 : ∑ i ∈ range (N + 1), ((j + i).choose i : ℤ) * a (N - i) (i + k) = a N (j + k + 1) :=
    R_eq j N k
  have h2 : ∑ i ∈ range (N + 1),
        ((j + i).choose i : ℤ) * (if 0 < N - i then a (N - i - 1) (i + k + 1) else 0)
      = (if 0 < N then a (N - 1) (j + (k + 1) + 1) else 0) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0
      simp
    · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      rw [Finset.sum_range_succ, if_pos (Nat.succ_pos N')]
      have hlast : ((j + (N' + 1)).choose (N' + 1) : ℤ) *
          (if 0 < N' + 1 - (N' + 1) then a (N' + 1 - (N' + 1) - 1) (N' + 1 + k + 1) else 0)
            = 0 := by
        rw [if_neg (by omega), mul_zero]
      rw [hlast, add_zero, Nat.add_sub_cancel, ← R_eq j N' (k + 1)]
      apply Finset.sum_congr rfl
      intro i hi
      have hiN : i ≤ N' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [if_pos (by omega), show N' + 1 - i - 1 = N' - i by omega,
        show i + k + 1 = i + (k + 1) by omega]
  rw [h1, h2]
  have e3 : k + N + (j + 1) = (j + 1 + k) + N := by omega
  rw [e3, T_add]
  have e4 : j + k + 1 = j + 1 + k := by omega
  have e5 : j + (k + 1) + 1 = j + 1 + k + 1 := by omega
  rw [e4, e5]
