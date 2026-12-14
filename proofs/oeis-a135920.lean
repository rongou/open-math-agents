import OMAStatements.S_oeis_a135920

open Finset

namespace OMA.S_oeis_a135920

private def T (n k : ℕ) := S (n + 1) (k + 1)

private theorem t_zero (k : ℕ) : T 0 k = if k = 0 then 1 else 0 := by
  cases k <;> simp [T, S]

private theorem t_succ_zero (n : ℕ) : T (n + 1) 0 = T n 0 := by
  simp [T, S]

private theorem t_succ_succ (n k : ℕ) :
    T (n + 1) (k + 1) = T n k + (k + 2)^2 * T n (k + 1) := by
  simp [T, S]

private theorem t_outside (n k : ℕ) (h : n < k) : T n k = 0 := by
  induction n generalizing k with
  | zero => rw [t_zero, if_neg (Nat.ne_of_gt h)]
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [t_succ_succ, ih k (by omega), ih (k + 1) (by omega)]

private def weighted (n : ℕ) (f : ℕ → ℕ) := ∑ m ∈ range (n + 1), T n m * f m

private theorem step (n : ℕ) (f : ℕ → ℕ) :
    weighted (n + 1) f = weighted n (fun m => (m + 1)^2 * f m + f (m + 1)) := by
  have hz := t_outside n (n + 1) (by omega)
  have reorder (m : ℕ) :
      (m + 2)^2 * T n (m + 1) * f (m + 1) = T n (m + 1) * ((m + 2)^2 * f (m + 1)) := by ring
  unfold weighted
  rw [sum_range_succ' (fun m => T (n + 1) m * f m)]
  simp only [t_succ_zero, t_succ_succ, add_mul, mul_add, reorder, sum_add_distrib]
  rw [sum_range_succ (fun m => T n (m + 1) * ((m + 2)^2 * f (m + 1))) n,
    sum_range_succ' (fun m => T n m * ((m + 1)^2 * f m)) n, hz]
  simp [add_comm, add_left_comm]

private theorem weightedA (n k : ℕ) : weighted n (A369527 k) = A369527 (n + k) 0 := by
  induction n generalizing k with
  | zero => simp [weighted, t_zero]
  | succ n ih =>
    rw [step]
    change weighted n (A369527 (k + 1)) = _
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (k + 1)

private theorem weightedB (n k : ℕ) : A369595 n k = weighted n (fun m => (m + 1)^k) := by
  induction n generalizing k with
  | zero => simp [A369595, weighted, t_zero]
  | succ n ih =>
    rw [A369595, ih (k + 2), step]
    simp_rw [ih, weighted, mul_sum]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl (fun m _ => ?_)
    have binomial : (m + 2)^k = ∑ j ∈ range (k + 1), k.choose j * (m + 1)^j := by
      rw [show m + 2 = (m + 1) + 1 by omega, add_pow]
      simp [mul_comm]
    rw [binomial, mul_add, mul_sum]
    congr 1
    · rw [pow_add]
      ring
    · exact sum_congr rfl (fun j _ => by ring)

theorem result (n : ℕ) : a (n + 1) = A369527 n 0 ∧ a (n + 1) = A369595 n 0 := by
  have ha : a (n + 1) = weighted n (fun _ => 1) := by
    unfold a weighted
    rw [sum_range_succ' _ (n + 1)]
    simp [S, T]
  have hA := weightedA n 0
  have hB := weightedB n 0
  exact ⟨ha.trans (by simpa [A369527] using hA), ha.trans (by simpa using hB.symm)⟩

end OMA.S_oeis_a135920

theorem OMA.solution : type_of% @OMA.S_oeis_a135920.main := by
  intro n hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using OMA.S_oeis_a135920.result n
