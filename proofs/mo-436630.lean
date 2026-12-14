import OMAStatements.S_mo_436630

-- With p = 4m + 3, g^(2m+1) = -1 (its square is 1 and the order is 4m + 2), so (g^(2k))^(m+1) = (-g)^k;
-- the three claims are the cases k = 2n, 2n + 1 and n.
theorem OMA.solution : type_of% @OMA.S_mo_436630.main := fun p _ hp g hg n _ _ => by
  obtain ⟨m, rfl⟩ : ∃ m, p = 4 * m + 3 := ⟨p / 4, by omega⟩
  have hneg : g ^ (2 * m + 1) = -1 := (mul_self_eq_one_iff.1 (by rw [← pow_add, show 2*m+1+(2*m+1) = orderOf g by omega]; exact pow_orderOf_eq_one g)).resolve_left (pow_ne_one_of_lt_orderOf (by omega) (by omega))
  have h (k : ℕ) : (g ^ (2 * k)) ^ ((4*m+3+1)/4) = (-g) ^ k := by
    rw [show (4*m+3+1)/4 = m+1 by omega, ← pow_mul, show 2*k*(m+1) = (2*m+1)*k + k by ring, pow_add, pow_mul, hneg, neg_pow g]
  unfold OMA.S_mo_436630.canonicalRoot
  simpa [mul_add, ← mul_assoc, pow_add, pow_mul] using
    And.intro (h (2 * n)) (And.intro (h (2 * n + 1)) (h n))
