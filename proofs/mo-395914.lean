import OMAStatements.S_mo_395914
import Mathlib
-- Credit: @pankajarm

open Polynomial Polynomial.Chebyshev

theorem OMA.x197w5_pell (n : ℤ) :
    (T ℂ n) ^ 2 - 1 = (X ^ 2 - 1) * (U ℂ (n - 1)) ^ 2 := by
  apply Polynomial.funext
  intro r
  obtain ⟨θ, rfl⟩ := Complex.cos_surjective r
  have h1 := T_complex_cos θ n
  have h2 := U_complex_cos θ (n - 1)
  simp only [eval_sub, eval_pow, eval_one, eval_mul, eval_X] at *
  rw [h1]
  have e : ((((n - 1 : ℤ) : ℂ)) + 1) = (n : ℂ) := by push_cast; ring
  rw [e] at h2
  have hs := Complex.sin_sq_add_cos_sq θ
  have hs2 := Complex.sin_sq_add_cos_sq ((n : ℂ) * θ)
  have : (Complex.cos θ ^ 2 - 1) * (eval (Complex.cos θ) (U ℂ (n - 1))) ^ 2
      = - ((eval (Complex.cos θ) (U ℂ (n - 1))) * Complex.sin θ) ^ 2 := by
    linear_combination (eval (Complex.cos θ) (U ℂ (n - 1))) ^ 2 * hs
  rw [this, h2]
  linear_combination hs2

theorem OMA.x197w5_eval_cos (n k : ℕ) (hn : 1 ≤ n) :
    (T ℂ n).eval (Real.cos ((k : ℝ) * Real.pi / n) : ℂ) = (-1 : ℂ) ^ k := by
  rw [← complex_ofReal_eval_T, T_real_cos]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have : ((n : ℤ) : ℝ) * ((k : ℝ) * Real.pi / n) = k * Real.pi := by
    push_cast; field_simp
  rw [this, Real.cos_nat_mul_pi]
  push_cast; rfl

theorem OMA.x197w5_roots (m : ℕ) :
    (U ℂ m).roots = ((Finset.range m).image
      (fun (k : ℕ) => Real.cos ((k + 1) * Real.pi / (m + 1)))).val.map Complex.ofReal := by
  rw [← roots_U_real, ← map_U Complex.ofRealHom]
  rw [← roots_map_of_injective_of_card_eq_natDegree Complex.ofReal_injective]
  · rfl
  · rw [roots_U_real, natDegree_U_natCast, Finset.card_val, Finset.card_image_of_injOn,
      Finset.card_range]
    exact (Finset.range m).nodup_map_iff_injOn.mp (roots_U_real_nodup m)

theorem OMA.x197w5_crit (n : ℕ) (hn : 1 ≤ n) (z : ℂ) :
    (T ℂ n).derivative.eval z = 0 ↔
      ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ z = (Real.cos ((k : ℝ) * Real.pi / n) : ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hd : (T ℂ ((m + 1 : ℕ) : ℤ)).derivative = ((m + 1 : ℕ) : ℂ[X]) * U ℂ (m : ℤ) := by
    rw [T_derivative_eq_U]
    push_cast
    ring_nf
  rw [hd, eval_mul, eval_natCast, mul_eq_zero]
  have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
  simp only [hne, false_or]
  have hU : U ℂ (m : ℤ) ≠ 0 := U_ne_zero ℂ _ (by omega)
  rw [← IsRoot.def, ← mem_roots hU, OMA.x197w5_roots]
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨r, ⟨k, hk, rfl⟩, rfl⟩
    refine ⟨k + 1, by omega, by omega, ?_⟩
    push_cast; rfl
  · rintro ⟨k, hk1, hk2, rfl⟩
    refine ⟨_, ⟨k - 1, by omega, rfl⟩, ?_⟩
    have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      rw [Nat.cast_sub hk1]; push_cast; ring
    rw [this]; push_cast; rfl

theorem OMA.solution : type_of% @OMA.S_mo_395914.main := by
  intro n hn
  refine ⟨OMA.x197w5_pell n, ?_, OMA.x197w5_crit n hn, fun k _ _ => OMA.x197w5_eval_cos n k hn⟩
  intro z hz
  obtain ⟨k, -, -, rfl⟩ := (OMA.x197w5_crit n hn z).1 hz
  rw [OMA.x197w5_eval_cos n k hn]
  rcases neg_one_pow_eq_or ℂ k with h | h <;> simp [h]
