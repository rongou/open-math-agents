import OMAStatements.S_oeis_a102086
import Mathlib
open Finset Polynomial

/-!
# OEIS A102086: the n-th row polynomial of the matrix-square triangle is P(n+1, n)

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Write R_n = P(n+1,n), and let Phi be the linear map on polynomials sending x^i to R_i. (1) deg
P(m,K) <= K for K <= m, by induction on the recurrence. (2) P(m+1,K) = Phi(P(m,K)) for all K <= m:
both sides satisfy the same recurrence in (m,K), because the weight (K+1) does not depend on m, and
they agree on the two boundaries: P(m+1,0) = 1 = R_0 = Phi(1), and P(m+1,m) = R_m = Phi(x^m). (3)
Hence R_n = P(n+1,n-1) + (n+1)*P(n,n) = Phi(P(n,n-1)) + (n+1)*x^n = Phi(R_(n-1)) + (n+1)*x^n.
Writing R_(n-1) = sum_i q(n-1,i) x^i this says R_n = sum_i q(n-1,i) R_i + (n+1) x^n, so the
coefficients q(n,k) of R_n satisfy q(n,n) = n+1 (the x^n coefficient of R_i vanishes for i < n by
(1)) and q(n,k) = sum_i q(n-1,i) q(i,k) for k < n, which is the definition of T. Strong induction on
n gives q = T.
-/

open OMA.S_oeis_a102086

namespace OMA.A102086Proof

open Polynomial

lemma P_zero (m : ℕ) : P m 0 = 1 := by
  simp [P]

lemma P_diag (m : ℕ) : P m m = X ^ m := by
  cases m <;> simp [P]

lemma P_step (m k : ℕ) (h : k < m) :
    P (m + 1) (k + 1) =
      P (m + 1) k + C ((k : ℤ) + 2) * P m (k + 1) := by
  rw [P]
  simp [Nat.ne_of_lt h, h]

lemma coeff_above (m K r : ℕ) (hK : K ≤ m) (hr : K < r) :
    (P m K).coeff r = 0 := by
  induction m generalizing K r with
  | zero =>
      have : K = 0 := by omega
      subst K
      simp [P_zero, coeff_one, show r ≠ 0 by omega]
  | succ m ih =>
      induction K with
      | zero =>
          simp [P_zero, coeff_one, show r ≠ 0 by omega]
      | succ k ihk =>
          by_cases hk : k = m
          · subst k
            rw [P_diag]
            simp [coeff_X_pow, show r ≠ m + 1 by omega]
          · have hkm : k < m := by omega
            rw [P_step m k hkm, coeff_add, coeff_C_mul]
            rw [ihk (by omega) (by omega), ih (k + 1) r (by omega) hr]
            simp

-- A fixed range makes the coefficient transform linear throughout both inductions.
lemma P_shift (m K N : ℕ) (hK : K ≤ m) (hN : K < N) :
    P (m + 1) K =
      ∑ i ∈ range N, C ((P m K).coeff i) * P (i + 1) i := by
  induction m generalizing K with
  | zero =>
      have : K = 0 := by omega
      subst K
      simp [P_zero, coeff_one, show 0 < N by omega]
  | succ m ih =>
      induction K with
      | zero =>
          simp [P_zero, coeff_one, show 0 < N by omega]
      | succ k ihk =>
          by_cases hk : k = m
          · subst k
            rw [P_diag]
            simp [coeff_X_pow, show m + 1 < N by omega]
          · have hkm : k < m := by omega
            rw [P_step (m + 1) k (by omega)]
            conv_lhs => rw [ihk (by omega) (by omega), ih (k + 1) (by omega) hN]
            rw [P_step m k hkm]
            simp only [coeff_add, coeff_C_mul, map_add, map_mul,
              add_mul, sum_add_distrib, mul_sum, mul_assoc]

lemma row_step (n : ℕ) :
    P (n + 2) (n + 1) =
      (∑ i ∈ range (n + 1),
        C ((P (n + 1) n).coeff i) * P (i + 1) i) +
      C ((n : ℤ) + 2) * X ^ (n + 1) := by
  rw [P_step (n + 1) n (by omega), P_diag,
    P_shift (n + 1) n (n + 1) (by omega) (by omega)]

lemma coeff_row_diag (n : ℕ) :
    (P (n + 1) n).coeff n = (n : ℤ) + 1 := by
  cases n with
  | zero => simp [P_zero]
  | succ n =>
      rw [P_step (n + 1) n (by omega), coeff_add,
        coeff_C_mul, P_diag, coeff_X_pow_self,
        coeff_above (n + 2) n (n + 1) (by omega) (by omega)]
      push_cast
      ring

lemma coeff_row_below (n k : ℕ) (hk : k ≤ n) :
    (P (n + 2) (n + 1)).coeff k =
      ∑ i ∈ range (n + 1), (P (n + 1) n).coeff i * (P (i + 1) i).coeff k := by
  rw [row_step, coeff_add, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow,
    if_neg (show k ≠ n + 1 by omega), mul_zero, add_zero]

lemma T_diag (n : ℕ) : T n n = n + 1 := by
  rw [T]
  simp

lemma T_above (n k : ℕ) (hk : n < k) : T n k = 0 := by
  rw [T]
  simp [show k ≠ n by omega, show ¬ k < n by omega]

lemma T_below (n k : ℕ) (hk : k ≤ n) :
    T (n + 1) k = ∑ i ∈ range (n + 1), T n i * T i k := by
  rw [T]
  simp only [if_neg (show k ≠ n + 1 by omega), dif_pos (show k < n + 1 by omega),
    Nat.add_sub_cancel]
  exact Fin.sum_univ_eq_sum_range (fun i => T n i * T i k) (n + 1)

lemma coeff_eq_T (n k : ℕ) : (P (n + 1) n).coeff k = (T n k : ℤ) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
      rcases lt_trichotomy k n with hkn | rfl | hnk
      · cases n with
        | zero => omega
        | succ n =>
            rw [coeff_row_below n k (by omega), T_below n k (by omega)]
            push_cast
            apply sum_congr rfl
            intro i hi
            rw [ih n (by omega) i, ih i (by simpa using hi) k]
      · rw [coeff_row_diag, T_diag]
        push_cast
        rfl
      · rw [coeff_above (n + 1) n k (by omega) hnk, T_above n k hnk]
        rfl

end OMA.A102086Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a102086.main := by
  intro n
  apply Polynomial.ext
  intro k
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hk : k < n + 1
  · simpa [mem_range, hk] using (OMA.A102086Proof.coeff_eq_T n k).symm
  · simp [mem_range, hk,
      OMA.A102086Proof.coeff_above (n + 1) n k (by omega) (by omega)]
