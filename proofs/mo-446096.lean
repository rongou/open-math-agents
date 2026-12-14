import OMAStatements.S_mo_446096

-- p*(d x - e x) = φ x - ψ x; both laws follow by cancelling p (inj) and reducing with q p = 0.
-- For δ on ℤ: one linear_combination gives 2^p = 2^1, contradicting 1 < p.
theorem OMA.solution : type_of% @OMA.S_mo_446096.main := by
 refine fun p hp => ⟨fun A B _ _ q hq inj φ ψ d e hd he => ?_, fun δ h ha => (pow_lt_pow_right₀ (one_lt_two (α := ℤ)) hp.one_lt).ne' (by linear_combination 2 * h 1 - h (1+1) - p * ha 1 1)⟩
 have h x : (p:A) * (d x - e x) = φ x - ψ x := by rw [hd, he]; ring
 exact ⟨fun x y => by rw [← map_add]; exact congrArg q (inj (by simp only [mul_add, h, map_add]; ring)), fun x y => by
   beta_reduce; rw [inj (show (p:A) * (d (x*y) - e (x*y)) = p * (φ x * (d y - e y) + ψ y * (d x - e x)) by simp only [mul_add, mul_left_comm (p:A), h, map_mul]; ring)]; simp [hd, he, hq]⟩
