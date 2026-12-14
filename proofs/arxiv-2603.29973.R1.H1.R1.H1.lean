import OMAReductions.R_arxiv_2603_29973_R1_H1_R1

-- Step arxiv-2603.29973.R1.H1.R1.H1: hypothesis H1 of reduction arxiv-2603.29973.R1.H1.R1
-- Credit: @shayan621993
-- H1 := ∀ k : ℕ, |(trinomial k 1 (-12) : ℝ)| ≤ 8 ^ k

open Polynomial

lemma coeff_pow_abs_le (p q : ℤ[X]) (h : ∀ i, |p.coeff i| ≤ q.coeff i) :
    ∀ (m j : ℕ), |(p ^ m).coeff j| ≤ (q ^ m).coeff j := by
  intro m
  induction m with
  | zero =>
    intro j
    simp only [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ m ih =>
    intro j
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (ih x.1) (h x.2) (abs_nonneg _) ((abs_nonneg _).trans (ih x.1))

lemma coeff_mul_pow_le_eval (Q : ℤ[X]) (hQ : ∀ i, 0 ≤ Q.coeff i) (t : ℤ) (ht : 0 ≤ t)
    (j : ℕ) : Q.coeff j * t ^ j ≤ Q.eval t := by
  rw [eval_eq_sum_range' (n := max (Q.natDegree + 1) (j + 1)) (by omega)]
  exact Finset.single_le_sum (f := fun i => Q.coeff i * t ^ i)
    (fun i _ => mul_nonneg (hQ i) (pow_nonneg ht i)) (Finset.mem_range.2 (by omega))

theorem OMA.solution : OMA.R_arxiv_2603_29973_R1_H1_R1.H1 := by
  intro k
  set p : ℤ[X] := X ^ 2 + C 1 * X + C (-12)
  set q : ℤ[X] := X ^ 2 + C 1 * X + C 12
  have hpq : ∀ i, |p.coeff i| ≤ q.coeff i := by
    intro i
    simp only [p, q, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rcases i with _ | _ | _ | i <;> simp
  have hb := coeff_pow_abs_le p q hpq k k
  have hev := coeff_mul_pow_le_eval (q ^ k) (fun i => (abs_nonneg _).trans
    (coeff_pow_abs_le p q hpq k i)) 3 (by norm_num) k
  have hq3 : (q ^ k).eval 3 = 8 ^ k * 3 ^ k := by
    rw [eval_pow, ← mul_pow]; simp [q]
  have hz : |OMA.S_arxiv_2603_29973.trinomial k 1 (-12)| ≤ 8 ^ k := by
    have h3 : (0 : ℤ) < 3 ^ k := by positivity
    have : |OMA.S_arxiv_2603_29973.trinomial k 1 (-12)| * 3 ^ k ≤ 8 ^ k * 3 ^ k :=
      (mul_le_mul_of_nonneg_right hb h3.le).trans (hev.trans hq3.le)
    exact le_of_mul_le_mul_right this h3
  have : ((|OMA.S_arxiv_2603_29973.trinomial k 1 (-12)| : ℤ) : ℝ) ≤ ((8 ^ k : ℤ) : ℝ) := by
    exact_mod_cast hz
  simpa using this
