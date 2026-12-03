import OMAStatements.S_oeis_a064089
import Mathlib

/-!
OEIS A064089: generalized Catalan numbers with parameter q = 6. Same argument as the earlier proof:
the ballot numbers t(n,m) = (n-m)/n * C(n-1+m, m) satisfy t(n+1,m+1) - t(n+1,m) = t(n,m+1), so
summation by parts gives (1-q) a(n+1) - a(n) = -C(2n,n)/(n+1) * q^(n+1), and eliminating the Catalan
numbers with (n+1) C(2n+2,n+1) = 2 (2n+1) C(2n,n) gives Mathar's recurrence.
-/

open Finset

namespace OMA

open S_oeis_a064089

def t (N m : ℕ) : ℚ := ((N : ℚ) + 1 - m) * (N + m).choose m / (N + 1)

lemma As (N : ℕ) : a (N + 1) = ∑ m ∈ range (N + 1), t N m * 6 ^ m := by
  simp only [a, t, if_neg N.succ_ne_zero, sum_div, Nat.add_sub_cancel]
  push_cast
  exact sum_congr rfl fun _ _ => by ring

lemma tr (K m : ℕ) : t (K + 1) (m + 1) - t (K + 1) m = t K (m + 1) := by
  have h : ((K + 1 + m).choose (m + 1) : ℚ) * (m + 1) = (K + 1 + m).choose m * (K + 1) := by
    exact_mod_cast (Nat.choose_succ_right_eq _ m).trans (by rw [show K + 1 + m - m = K + 1 by omega])
  simp only [t, show K + 1 + (m + 1) = K + 1 + m + 1 by ring, show K + (m + 1) = K + 1 + m by ring,
    Nat.choose_succ_succ]
  push_cast
  field_simp
  linear_combination h

lemma ab (c : ℕ → ℚ) (q : ℚ) (N : ℕ) : (1 - q) * ∑ m ∈ range (N + 1), c m * q ^ m =
    c 0 + ∑ m ∈ range N, (c (m + 1) - c m) * q ^ (m + 1) - c N * q ^ (N + 1) := by
  induction N with
  | zero => simp; ring
  | succ N ih => rw [sum_range_succ, mul_add, ih, sum_range_succ]; ring

lemma e (N : ℕ) : (1 - 6) * a (N + 1) - a N = -(N.centralBinom / ((N : ℚ) + 1)) * 6 ^ (N + 1) := by
  rcases N with _ | K
  · simp [a]
  rw [As, As, ab]
  simp only [tr]
  rw [sum_range_succ (fun m => t K (m + 1) * 6 ^ (m + 1)), sum_range_succ' (fun m => t K m * 6 ^ m)]
  have h0 : ∀ N, t N 0 = 1 := fun N => by simp [t]; exact N.cast_add_one_ne_zero
  rw [h0, h0, show t K (K + 1) = 0 by simp [t], show t (K + 1) (K + 1) = (K + 1).centralBinom / ((K + 1 : ℕ) + 1 : ℚ) by
    simp [t, Nat.centralBinom_eq_two_mul_choose, two_mul]]
  ring

end OMA

open OMA S_oeis_a064089 in
theorem OMA.solution : type_of% @OMA.S_oeis_a064089.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  have hc : ((N + 1).centralBinom : ℚ) = 2 * (2 * N + 1) * N.centralBinom / (N + 1) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (mul_comm _ _).trans N.succ_mul_centralBinom_succ
  have key : (N + 2) * ((1 - 6) * a (N + 2) - a (N + 1)) = 6 * (4 * N + 2) * ((1 - 6) * a (N + 1) - a N) := by
    rw [e (N + 1), e N, hc]
    push_cast
    field_simp
    ring
  rw [show N + 2 - 1 = N + 1 from rfl, show N + 2 - 2 = N from rfl]
  push_cast
  linear_combination -key
