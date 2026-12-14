import OMAStatements.S_oeis_a267538

namespace OMA.S_oeis_a267538

lemma U (l c r : Bool) : rule l c r = true ↔ (l = true → c = true ∧ r = true) := by
  cases l <;> cases c <;> cases r <;> decide

lemma T (t : ℕ) (i : ℤ) : state (t + 2) i = true ↔ i ≠ -t ∧ i ≠ 1 - t := by
  induction t generalizing i with
  | zero => simp only [state, U, decide_eq_true_eq]; omega
  | succ t ih => rw [state, U]; simp only [ih]; omega

lemma S (n : ℕ) : a (n + 4) = 10 * a (n + 3) + 1 := by
  unfold a
  rw [Finset.sum_range_succ, Finset.mul_sum, if_pos ((T (n + 2) 0).2 (by omega)),
    Nat.sub_self]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Nat.succ_sub (Finset.mem_range_succ_iff.mp ht), pow_succ']
  split_ifs <;> rfl

end OMA.S_oeis_a267538

open OMA.S_oeis_a267538 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267538.main := by
  have R (n) : (a (n + 5) : ℤ) = 11 * a (n + 4) - 10 * a (n + 3) := by
    have : a (n + 5) = 10 * a (n + 4) + 1 := S (n + 1)
    have := S n
    omega
  refine ⟨fun n hn => ?_, ?_, fun n => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    exact R m
  · have e : ∀ B : ℚ⟦X⟧, B * ((1 - X) * (1 - 10 * X)) =
        B - C 11 * (B * X ^ 1) + C 10 * (B * X ^ 2) := fun B => by simp only [map_ofNat]; ring
    have key : mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 10 * X)) = 1 - X ^ 2 + X ^ 4 := by
      rw [e]
      ext n
      simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_one, coeff_mk]
      rcases n with _ | _ | _ | _ | _ | n <;> try decide +kernel
      simp [show (a (n + 5) : ℚ) = 11 * a (n + 4) - 10 * a (n + 3) by exact_mod_cast R n]
    rw [← key, mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), mul_one]
  · rcases n with _ | _ | _ | n <;> try decide
    have H : 9 * a (n + 3) + 1 = 9901 * 10 ^ n := by
      induction n with
      | zero => decide
      | succ n ih => rw [S, pow_succ]; omega
    show a (n + 3) = 9901 * 10 ^ (n + 3) / 9000
    rw [pow_succ, pow_succ, pow_succ]
    omega
