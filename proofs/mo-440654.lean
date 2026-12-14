import OMAStatements.S_mo_440654

theorem OMA.solution : type_of% @OMA.S_mo_440654.main := by
  intro H _ _ _ f x P hconv hprox s hs t ht hst
  rw [Set.mem_Ici] at hs ht
  rcases hconv with ⟨hne_bot, ⟨z, c⟩, _⟩
  rcases eq_or_lt_of_le hs with rfl | b
  · have h0 := hprox 0 le_rfl x
    simp only [OMA.S_mo_440654.objective, EReal.coe_zero, zero_mul, add_zero, sub_self,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
    exact le_trans h0 (sq_nonneg _)
  · rcases eq_or_lt_of_le hst with rfl | hst_lt
    · exact le_rfl
    · have a : 0 < t := lt_trans b hst_lt
      have n : ∀ r : ℝ, 0 < r → f (P r) ≠ ⊤ := by
        intro r hr htop
        have l := hprox r (le_of_lt hr) z
        unfold OMA.S_mo_440654.objective at l
        rw [htop, EReal.coe_mul_top_of_pos hr, EReal.coe_add_top] at l
        rw [← EReal.coe_toReal c (hne_bot z), ← EReal.coe_mul, ← EReal.coe_add] at l
        exact EReal.coe_ne_top _ (top_le_iff.mp l)
      have h1 := hprox s hs (P t)
      have h2 := hprox t ht (P s)
      unfold OMA.S_mo_440654.objective at h1 h2
      rw [← EReal.coe_toReal (n s b) (hne_bot (P s)), ← EReal.coe_toReal (n t a) (hne_bot (P t))] at h1 h2
      simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
      have : (f (P t)).toReal ≤ (f (P s)).toReal := by nlinarith
      nlinarith

