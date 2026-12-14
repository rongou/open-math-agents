import OMAStatements.S_mo_18124

open OMA.S_mo_18124 in
theorem OMA.solution : type_of% @OMA.S_mo_18124.main := by
  have part1 : ∀ (n : ℕ), 0 < n → ∀ f : ZMod n → ZMod n,
      FirstRow f ↔ f 0 = 0 ∧ Function.Involutive f ∧ ∀ y, f y = y + f (-y) := by
    intro n _ f
    constructor
    · rintro ⟨L, h0, hxx, hsym, hinv, htr⟩
      refine ⟨by rw [← h0, hxx], fun y => by rw [← h0, ← h0, hinv], fun y => ?_⟩
      have := htr y (-y) 0
      rw [add_neg_cancel, add_zero, h0, hsym, h0] at this
      exact this
    · rintro ⟨h0, hinv, hrel⟩
      refine ⟨fun x y => x + f (y - x), fun y => by simp, fun x => by simp [h0],
        fun x y => ?_, fun x y => ?_, fun t x y => ?_⟩
      · show x + f (y - x) = y + f (x - y)
        have := hrel (y - x)
        rw [neg_sub] at this
        rw [this]; abel
      · show x + f ((x + f (y - x)) - x) = y
        rw [add_sub_cancel_left, hinv (y - x)]; abel
      · show (t + x) + f ((t + y) - (t + x)) = t + (x + f (y - x))
        rw [add_sub_add_left_eq_sub]; abel
  refine ⟨part1, fun y => -y, fun y => neg_neg y, by decide, by decide, ?_⟩
  rw [part1 7 (by norm_num)]
  rintro ⟨-, -, h⟩
  have := h 1
  revert this
  decide
