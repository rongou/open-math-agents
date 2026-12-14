import OMAStatements.S_mo_208854
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_208854.main := by
  intro θ hθ0 hθ1 r p
  have hr : r = 2 / (2 - θ) := rfl
  have hp : p = 2 / θ := rfl
  have h2θ : 0 < 2 - θ := by linarith
  have hrpos : 0 < r := by rw [hr]; positivity
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hr, lt_div_iff₀ h2θ]; linarith
  · rw [hr, div_lt_iff₀ h2θ]; linarith
  · rw [hp, lt_div_iff₀ hθ0]; linarith
  · rw [hr]; field_simp; ring
  · rw [hr, hp]; field_simp; ring
  · intro k chi f fhat
    have hcard : (Fintype.card ((Fin k → Bool) × (Fin k → Bool)) : ℝ) = (4:ℝ)^k := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast
      rw [← mul_pow]; norm_num
    have hs : ∀ b : Bool, |(if b then (-1:ℝ) else 1)| = 1 := by intro b; cases b <;> simp
    have hf1 : ∀ q, |f q| = 1 := by
      intro q
      simp only [f, chi, Finset.abs_prod, hs, Finset.prod_const_one]
    have hsum : ∀ ξ : (Fin k → Bool) × (Fin k → Bool),
        ∑ q : (Fin k → Bool) × (Fin k → Bool), f q * chi ξ.1 q.1 * chi ξ.2 q.2 =
        ∏ i : Fin k, ∑ c : Bool × Bool, (if (c.1 && c.2) then (-1:ℝ) else 1) *
          (if (ξ.1 i && c.1) then (-1:ℝ) else 1) * (if (ξ.2 i && c.2) then (-1:ℝ) else 1) := by
      intro ξ
      rw [Fintype.prod_sum]
      symm
      refine Fintype.sum_equiv
        (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Bool) (fun _ => Bool)) _ _ ?_
      intro g
      simp only [f, chi, Equiv.arrowProdEquivProdArrow_apply, ← Finset.prod_mul_distrib]
    have hc : ∀ u v : Bool, |∑ c : Bool × Bool, (if (c.1 && c.2) then (-1:ℝ) else 1) *
          (if (u && c.1) then (-1:ℝ) else 1) * (if (v && c.2) then (-1:ℝ) else 1)| = 2 := by
      intro u v
      cases u <;> cases v <;> simp [Fintype.sum_prod_type] <;> norm_num
    have hfhat : ∀ ξ, |fhat ξ| = ((2:ℝ)^k)⁻¹ := by
      intro ξ
      show |((4:ℝ)^k)⁻¹ * ∑ q : (Fin k → Bool) × (Fin k → Bool), f q * chi ξ.1 q.1 * chi ξ.2 q.2| = _
      rw [hsum ξ, abs_mul, Finset.abs_prod]
      simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [abs_of_pos (by positivity)]
      rw [show (4:ℝ)^k = 2^k * 2^k by rw [← mul_pow]; norm_num]
      field_simp
    refine ⟨?_, ?_, ?_⟩
    · simp only [hf1, Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        hcard]
      rw [inv_mul_cancel₀ (by positivity), Real.one_rpow]
    · simp only [hfhat, hf1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, one_pow,
        mul_one]
      rw [show (4:ℝ)^k = 2^k * 2^k by rw [← mul_pow]; norm_num]
      field_simp
    · simp only [hfhat, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      have e1 : ((2:ℝ)^k)⁻¹ = (2:ℝ)^(-(k:ℝ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      have e2 : (4:ℝ)^k = (2:ℝ)^(2*(k:ℝ)) := by
        rw [Real.rpow_mul (by norm_num), Real.rpow_two, Real.rpow_natCast]; norm_num
      rw [e1, e2, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
        ← Real.rpow_mul (by norm_num)]
      congr 1
      rw [hr]
      field_simp
      ring
  · intro C
    have hb : (1:ℝ) < (2:ℝ)^(1-θ) := Real.one_lt_rpow (by norm_num) (by linarith)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hb
    refine ⟨n, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hn
    rwa [mul_comm]
