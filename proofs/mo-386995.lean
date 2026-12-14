import OMAStatements.S_mo_386995

open OMA.S_mo_386995

theorem OMA.solution : type_of% @OMA.S_mo_386995.main := by
  constructor
  · intro G H _ _ f
    have h : f 1 = 1 := by
      apply mul_left_cancel (a := f 1)
      rw [mul_one, ← map_mul, mul_one]
    refine ⟨h, ?_⟩
    intro x
    apply mul_left_cancel (a := f x)
    rw [← map_mul, mul_inv_cancel, h, mul_inv_cancel]
  · intro S _ _ L R
    let a : S := Classical.choice ‹Nonempty S›
    obtain ⟨e, he⟩ := (L a).2 a
    change a * e = a at he
    have le : ∀ x : S, e * x = x := by
      intro x
      apply (L a).1
      change a * (e * x) = a * x
      rw [← mul_assoc, he]
    have re : ∀ x : S, x * e = x := by
      intro x
      apply (R a).1
      change (x * e) * a = x * a
      rw [mul_assoc, le]
    refine ⟨e, fun x => ⟨le x, re x⟩, ?_⟩
    intro x
    obtain ⟨y, hy⟩ := (L x).2 e
    change x * y = e at hy
    refine ⟨y, hy, ?_⟩
    apply (L x).1
    change x * (y * x) = x * e
    rw [← mul_assoc, hy, le, re]
