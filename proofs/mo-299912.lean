import OMAStatements.S_mo_299912

-- Explicit equivalence Points K ≃ K: none ↦ 1, (x,y) ↦ y/x (or -1 at the node); inverse t ↦ (t²-1, t(t²-1)).
-- The extension statement follows from the first via Module.card_eq_pow_finrank.
theorem OMA.solution : type_of% @OMA.S_mo_299912.main := by
  refine ⟨?c, fun k K _ _ _ _ _ h2 => (?c K h2).trans Module.card_eq_pow_finrank⟩
  intro K _ _ h2
  classical
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr ⟨fun p => p.elim 1 fun q => if q.1.1 = 0 then -1 else q.1.2 / q.1.1, fun t => if t = 1 then none else some ⟨(t^2-1, t*(t^2-1)), by ring⟩, ?_, fun t => ?_⟩
  · rintro (_ | ⟨⟨x, y⟩, h⟩)
    · simp
    · by_cases hx : x = 0
      · subst hx; simp at h; subst h; simp [show (-1:K) ≠ 1 from fun h => h2 (by linear_combination -h)]
      · have e : (y/x)^2 - 1 = x := by field_simp; linear_combination h
        simp [hx, show y/x ≠ 1 from fun h1 => hx (by rw [← e, h1]; ring), e, div_mul_cancel₀ y hx]
  · by_cases ht : t = 1 <;> simp [ht]
    split_ifs with h <;> simp_all [sub_eq_zero]
