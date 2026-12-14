import OMAStatements.S_arxiv_2307_03144
namespace W2307
open HurwitzZeta Complex

lemma refl (a : ℝ) (ha : 0 < a) (ha1 : a < 1) (k : ℕ) :
    hurwitzZeta ((1 - a : ℝ) : UnitAddCircle) (-(k : ℂ)) =
      (-1) ^ (k + 1) * hurwitzZeta (a : UnitAddCircle) (-(k : ℂ)) := by
  have hcast : ((1 - a : ℝ) : UnitAddCircle) = -(a : UnitAddCircle) := by
    rw [AddCircle.coe_sub, AddCircle.coe_period, zero_sub]
  have ha0 : (a : UnitAddCircle) ≠ 0 := by
    intro h
    have := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ)) ⟨ha.le, ha1⟩).mp h
    linarith
  rw [hcast]
  unfold hurwitzZeta
  rw [hurwitzZetaEven_neg, hurwitzZetaOdd_neg]
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · have hE : hurwitzZetaEven (a : UnitAddCircle) (-((2 * n : ℕ) : ℂ)) = 0 := by
      cases n with
      | zero => simp [hurwitzZetaEven_apply_zero, ha0]
      | succ m =>
        have := hurwitzZetaEven_neg_two_mul_nat_add_one (a : UnitAddCircle) m
        convert this using 2
        push_cast; ring
    rw [hE, pow_succ, pow_mul]
    simp
  · have hO : hurwitzZetaOdd (a : UnitAddCircle) (-((2 * n + 1 : ℕ) : ℂ)) = 0 := by
      have := hurwitzZetaOdd_neg_two_mul_nat_sub_one (a : UnitAddCircle) n
      convert this using 2
      push_cast; ring
    rw [hO, show 2 * n + 1 + 1 = 2 * (n + 1) by ring, pow_mul]
    simp

lemma flip (F : ℂ → ℂ) (c : ℂ) (hc : c ≠ 0) (hF : ∀ z, F (-z) = c⁻¹ * F z) (a : ℂ) :
    ∑' m : ℤ, F ((m : ℂ) + a) = c * ∑' m : ℤ, F ((m : ℂ) - a) := by
  have h1 : ∑' m : ℤ, F ((m : ℂ) - a) = ∑' m : ℤ, F (((-m : ℤ) : ℂ) - a) :=
    ((Equiv.neg ℤ).tsum_eq (fun m : ℤ => F ((m : ℂ) - a))).symm
  have h2 : ∀ m : ℤ, F (((-m : ℤ) : ℂ) - a) = c⁻¹ * F ((m : ℂ) + a) := by
    intro m
    rw [← hF]; congr 1; push_cast; ring
  rw [h1]
  simp_rw [h2]
  rw [tsum_mul_left, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

lemma negpow (κ : ℤ) (z : ℂ) : (-z) ^ (-κ) = ((-1 : ℂ) ^ κ)⁻¹ * z ^ (-κ) := by
  rw [show -z = (-1) * z by ring, mul_zpow, zpow_neg]

end W2307

open HurwitzZeta Complex in
theorem OMA.solution : type_of% @OMA.S_arxiv_2307_03144.main := by
  refine ⟨W2307.refl, ?_, ?_, ?_⟩
  · intro a _ κ _
    exact W2307.flip (fun z => z ^ (-κ)) ((-1) ^ κ) (zpow_ne_zero _ (by norm_num))
      (fun z => W2307.negpow κ z) a
  · intro a _ κ _
    exact W2307.flip (fun z => z ^ (-κ) * Real.log ‖z‖) ((-1) ^ κ) (zpow_ne_zero _ (by norm_num))
      (fun z => by simp only [W2307.negpow, norm_neg]; ring) a
  · intro a ha ha1 k
    rw [W2307.refl a ha ha1 k]
    have he : Complex.exp (Real.pi * I * (-(k : ℂ))) = (-1) ^ k := by
      rw [show (Real.pi : ℂ) * I * (-(k : ℂ)) = (k : ℂ) * (-(Real.pi * I)) by ring,
        Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [he, pow_succ]
    have h2 : ((-1 : ℂ) ^ k * (-1) ^ k) = 1 := by rw [← mul_pow]; simp
    linear_combination (-hurwitzZeta (a : UnitAddCircle) (-(k : ℂ))) * h2
