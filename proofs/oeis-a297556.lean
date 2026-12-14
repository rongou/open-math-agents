import OMAStatements.S_oeis_a297556

-- Original Lean proof: @bnb9001.
-- Two appended digits increase the variation by at most 3. Appending 03 attains 3,
-- and any suffix that attains 3 has numerical value at least 3.
-- Shortened: one-digit step lemma s, a single decide table t, functional induction on b,
-- and omega closes every arithmetic step.

open OMA.S_oeis_a297556

def b : ℕ → ℕ
  | 0 => 1
  | 1 => 6
  | 2 => 7
  | n + 3 => 16 * b n + 3

theorem OMA.solution : type_of% @OMA.S_oeis_a297556.main := by
  have s x (h : 3 < x) : uv x = x % 4 - x / 4 % 4 + uv (x / 4) := by
    unfold uv
    rw [Nat.digits_def', Nat.digits_def'] <;> first | rfl | omega
  have t : ∀ x < 16, uv x < 3 ∧ uv x ≤ x / 6 + x / 7 := by decide
  have c n : (0 < b n ∧ uv (b n) = n) ∧ ∀ x, 0 < x → n ≤ uv x → b n ≤ x := by
    induction n using b.induct with
    | case4 n i =>
      have e y (h : y = b n) : uv y = n := h ▸ i.1.2
      have k x : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨s x, s (x / 4), e (x / 4 / 4), i.2 (x / 4 / 4), t x⟩
      unfold b
      exact ⟨by have := k (16 * b n + 3); omega, fun x _ _ => by have := k x; omega⟩
    | _ => exact ⟨by decide, fun x _ _ => by have := t x; unfold b; omega⟩
  have d n : a n = b n := by induction n using a.induct <;> simp [a, b, *] <;> omega
  exact fun n => d n ▸ ⟨(c n).1, fun x h => (c n).2 x h.1 h.2.ge⟩

