import OMAReductions.R_oeis_a144406_R1

/-!
# Proof of oeis-a144406.R1.H2
Reduction oeis-a144406.R1 by @eltociear.
With `P_n = ∑ A(n,k) X^k` and `S_n = X + ... + X^n`, the definition gives `P_n (1 - S_n) = 1`,
hence `P_{n+1} - P_n = X^(n+1) P_n P_{n+1}`. The series of total counts of parts `1` is
`Q_N = X P_N^2`. Comparing coefficients, both sides of H2 equal
`∑_{a+b=j} c(a) c(b)`, where `c(i) = A(N,i)` does not depend on `N ≥ i`.
-/

namespace OMA.R_oeis_a144406_R1.ProofH2
open OMA.S_oeis_a144406 Finset PowerSeries

lemma bc_zero (n : ℕ) : boundedComps n 0 = {[]} := by rw [boundedComps]

lemma bc_succ (n k : ℕ) : boundedComps n (k + 1) = (Icc 1 (min n (k + 1))).biUnion fun p =>
    if _ : 1 ≤ p then (boundedComps n (k + 1 - p)).image (p :: ·) else ∅ := by
  rw [boundedComps]

lemma sum_succ (n k : ℕ) (g : List ℕ → ℚ) :
    ∑ l ∈ boundedComps n (k + 1), g l =
      ∑ p ∈ Icc 1 (min n (k + 1)), ∑ l ∈ boundedComps n (k + 1 - p), g (p :: l) := by
  rw [bc_succ, sum_biUnion]
  · apply sum_congr rfl
    intro p hp
    rw [dif_pos (mem_Icc.mp hp).1, sum_image (fun _ _ _ _ h => List.cons_injective h)]
  · intro x _ y _ hxy
    simp only [Function.onFun]
    split_ifs
    · rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_image] at ha hb
      obtain ⟨l, -, rfl⟩ := ha
      obtain ⟨l', -, h⟩ := hb
      exact hxy (List.cons.inj h).1.symm
    all_goals simp

/-- `A(n,k)` as a rational number. -/
noncomputable def A (n k : ℕ) : ℚ := (a144406Array n k : ℚ)

/-- Total number of parts `1`, as a rational number. -/
noncomputable def T (n k : ℕ) : ℚ := ∑ l ∈ boundedComps n k, ((l.count 1 : ℕ) : ℚ)

lemma A_eq_sum (n k : ℕ) : A n k = ∑ _l ∈ boundedComps n k, (1 : ℚ) := by
  simp [A, a144406Array]

lemma A_zero (n : ℕ) : A n 0 = 1 := by simp [A_eq_sum, bc_zero]

lemma A_succ (n k : ℕ) : A n (k + 1) = ∑ p ∈ Icc 1 (min n (k + 1)), A n (k + 1 - p) := by
  rw [A_eq_sum, sum_succ]
  simp only [A_eq_sum]

lemma T_zero (n : ℕ) : T n 0 = 0 := by simp [T, bc_zero]

lemma T_succ (n k : ℕ) : T n (k + 1) =
    ∑ p ∈ Icc 1 (min n (k + 1)), (T n (k + 1 - p) + if p = 1 then A n (k + 1 - p) else 0) := by
  rw [T, sum_succ]
  apply sum_congr rfl
  intro p _
  rw [T, A_eq_sum]
  split_ifs with h
  · subst h
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    simp
  · rw [add_zero]
    apply sum_congr rfl
    intro l _
    simp [h]

/-- Rows agree below the bound. -/
lemma A_indep (k : ℕ) : ∀ n m : ℕ, k ≤ n → k ≤ m → A n k = A m k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n m hn hm
    cases k with
    | zero => rw [A_zero, A_zero]
    | succ k =>
      rw [A_succ, A_succ, show min n (k + 1) = k + 1 by omega, show min m (k + 1) = k + 1 by omega]
      apply sum_congr rfl
      intro p hp
      have := (mem_Icc.mp hp).1
      exact ih _ (by omega) n m (by omega) (by omega)

noncomputable def P (n : ℕ) : ℚ⟦X⟧ := mk fun k => A n k
noncomputable def Q (n : ℕ) : ℚ⟦X⟧ := mk fun k => T n k
noncomputable def S (n : ℕ) : ℚ⟦X⟧ := ∑ p ∈ Icc 1 n, X ^ p

lemma coeff_mul_S (f : ℚ⟦X⟧) (n k : ℕ) :
    coeff k (f * S n) = ∑ p ∈ Icc 1 (min n k), coeff (k - p) f := by
  rw [S, mul_sum, map_sum]
  simp_rw [coeff_mul_X_pow']
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [mem_filter, mem_Icc]
  omega

lemma P_mul (n : ℕ) : P n * (1 - S n) = 1 := by
  ext k
  rw [mul_sub, mul_one, map_sub, coeff_mul_S]
  cases k with
  | zero => simp [P, A_zero]
  | succ k =>
    simp only [P, coeff_mk, coeff_one, A_succ]
    simp

lemma Q_mul (n : ℕ) (hn : 1 ≤ n) : Q n * (1 - S n) = X * P n := by
  ext k
  rw [mul_sub, mul_one, map_sub, coeff_mul_S]
  cases k with
  | zero => simp [Q, T_zero]
  | succ k =>
    simp only [Q, P, coeff_mk, coeff_succ_X_mul, T_succ, sum_add_distrib]
    rw [sum_ite_eq' (Icc 1 (min n (k + 1))) 1, if_pos (by simp; omega)]
    simp

lemma S_succ (n : ℕ) : S (n + 1) = S n + X ^ (n + 1) := by
  rw [S, S, sum_Icc_succ_top (by omega)]

lemma P_diff (n : ℕ) : P (n + 1) - P n = X ^ (n + 1) * (P n * P (n + 1)) := by
  linear_combination (-P (n + 1)) * P_mul n + P n * P_mul (n + 1) + (P n * P (n + 1)) * S_succ n

lemma Q_eq (n : ℕ) (hn : 1 ≤ n) : Q n = X * (P n * P n) := by
  have h1 := P_mul n
  have h2 := Q_mul n hn
  linear_combination (-Q n) * h1 + P n * h2

theorem solution : H2 := by
  intro j n _ hj
  have hdiff : A (n + 1) (n + 1 + j) - A n (n + 1 + j) =
      ∑ x ∈ antidiagonal j, A (j + 1) x.1 * A (j + 1) x.2 := by
    have h := congrArg (coeff (n + 1 + j)) (P_diff n)
    rw [map_sub, coeff_X_pow_mul', if_pos (by omega), show n + 1 + j - (n + 1) = j by omega,
      coeff_mul] at h
    simp only [P, coeff_mk] at h
    rw [h]
    apply sum_congr rfl
    intro x hx
    have hx' := mem_antidiagonal.mp hx
    rw [A_indep x.1 n (j + 1) (by omega) (by omega), A_indep x.2 (n + 1) (j + 1) (by omega) (by omega)]
  have hT : (a045623 j : ℚ) = ∑ x ∈ antidiagonal j, A (j + 1) x.1 * A (j + 1) x.2 := by
    have h := congrArg (coeff (j + 1)) (Q_eq (j + 1) (by omega))
    rw [coeff_succ_X_mul, coeff_mul] at h
    simp only [Q, P, coeff_mk] at h
    rw [← h, T, a045623]
    push_cast
    rfl
  have hq : A (n + 1) (n + 1 + j) - A n (n + 1 + j) = (a045623 j : ℚ) := by rw [hdiff, hT]
  have hle : a144406Array n (n + 1 + j) ≤ a144406Array (n + 1) (n + 1 + j) := by
    have h0 : (0 : ℚ) ≤ a045623 j := Nat.cast_nonneg _
    have : (a144406Array n (n + 1 + j) : ℚ) ≤ a144406Array (n + 1) (n + 1 + j) := by
      simp only [A] at hq; linarith
    exact_mod_cast this
  rw [← Nat.cast_inj (R := ℚ), Nat.cast_sub hle]
  exact hq

end OMA.R_oeis_a144406_R1.ProofH2

theorem OMA.solution : OMA.R_oeis_a144406_R1.H2 := OMA.R_oeis_a144406_R1.ProofH2.solution
