import OMAStatements.S_mo_426463

namespace OMA.Helpers

theorem mo426463_two {R : Type} [NonUnitalRing R] (h : ∀ x y : R, x * y = -(y * x))
    (x y z : R) : x * y * z + x * y * z = 0 := by
  have e1 : x * y * z = -(y * (x * z)) := by rw [h x y, neg_mul, mul_assoc]
  have e2 : y * (x * z) = -(y * (z * x)) := by rw [h x z, mul_neg]
  have e3 : y * (z * x) = -(x * (y * z)) := by rw [← mul_assoc, h (y * z) x]
  have e4 : x * (y * z) = x * y * z := (mul_assoc x y z).symm
  have : x * y * z = -(x * (y * z)) := by
    rw [e1, e2, neg_neg, e3]
  rw [e4] at this
  nth_rewrite 2 [this]
  exact add_neg_cancel _

theorem mo426463_fold {R : Type} [NonUnitalRing R] (l : List R) :
    l.foldl (· * ·) (0 : R) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons, zero_mul, ih]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_426463.main := by
  refine ⟨fun R _ h => ⟨OMA.Helpers.mo426463_two h, fun h2 x y z l => ?_⟩, fun R _ h => ?_⟩
  · rw [h2 _ (OMA.Helpers.mo426463_two h x y z)]
    exact OMA.Helpers.mo426463_fold l
  · have h1 : (1 : R) * 1 = -(1 * 1) := h 1 1
    simp only [mul_one] at h1
    have h2 : (2 : R) = 0 := by
      rw [← one_add_one_eq_two]
      nth_rewrite 1 [h1]
      exact neg_add_cancel 1
    refine ⟨h2, fun x y => ?_⟩
    have hn : ∀ a : R, -a = a := by
      intro a
      have : a + a = 0 := by rw [← two_mul, h2, zero_mul]
      exact (neg_eq_of_add_eq_zero_right this)
    rw [h x y, hn]
