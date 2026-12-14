import OMAStatements.S_mo_254941

open OMA.S_mo_254941

namespace OMA.P_mo_254941

lemma key (n a : ℕ) : laguerre n a 1 = (laguerreNumerator n a : ℝ) / (n.factorial : ℝ) := by
  unfold laguerre laguerreNumerator
  have h : (fun t : ℝ => Real.exp ((-1) * t) * t ^ (n + a)) =
      (fun t : ℝ => Real.exp ((-1) * t)) * (fun t : ℝ => t ^ (n + a)) := rfl
  have h1 : ContDiffAt ℝ n (fun t : ℝ => Real.exp ((-1) * t)) 1 := by fun_prop
  have h2 : ContDiffAt ℝ n (fun t : ℝ => t ^ (n + a)) 1 := by fun_prop
  rw [h, iteratedDeriv_mul h1 h2]
  simp only [iteratedDeriv_exp_const_mul, iteratedDeriv_pow, one_pow, mul_one]
  push_cast
  have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : Real.exp 1 * (((n.choose j : ℝ)) * ((-1) ^ j * Real.exp (-1)) *
      ((n + a).descFactorial (n - j) : ℝ)) =
      (Real.exp 1 * Real.exp (-1)) * ((n.choose j : ℝ) * (-1) ^ j *
      ((n + a).descFactorial (n - j) : ℝ)) := by ring
  rw [this, he, one_mul]

end OMA.P_mo_254941

theorem OMA.solution : type_of% @OMA.S_mo_254941.main := by
  intro n a _
  have hf : ∀ m : ℕ, (m.factorial : ℝ) ≠ 0 := fun m => by positivity
  refine ⟨?_, fun hN => ?_⟩
  · rw [OMA.P_mo_254941.key, div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · exact_mod_cast h
      · exact absurd h (hf n)
    · intro h; left; exact_mod_cast h
  · rw [OMA.P_mo_254941.key, OMA.P_mo_254941.key, Nat.factorial_succ]
    have hN' : (laguerreNumerator n a : ℝ) ≠ 0 := by exact_mod_cast hN
    have := hf n
    push_cast
    field_simp
