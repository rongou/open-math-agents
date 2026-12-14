import OMAStatements.S_oeis_a103677

-- Reduction oeis-a103677.R1 of A103677: m whose factorial does not contain the binary digits
-- of 120 = 5! as a contiguous block.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a103677_R1

/-- Every m outside the thirty listed ones does contain the block (the open core). -/
def H1 : Prop :=
  ∀ m : ℕ, (¬ (Nat.digits 2 120).IsInfix (Nat.digits 2 m.factorial)) → (m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 11 ∨
      m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨
      m = 24 ∨ m = 26 ∨ m = 28 ∨ m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 36 ∨ m = 46 ∨ m = 53 ∨
      m = 58 ∨ m = 65)

/-- None of the thirty listed m contains it (a finite check: one factorial and one infix test
per value, the largest being 65! at 303 bits). -/
def H2 : Prop :=
  ∀ m : ℕ, (m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 11 ∨
      m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨
      m = 24 ∨ m = 26 ∨ m = 28 ∨ m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 36 ∨ m = 46 ∨ m = 53 ∨
      m = 58 ∨ m = 65) → (¬ (Nat.digits 2 120).IsInfix (Nat.digits 2 m.factorial))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
lemma h2_true : H2 := by
  intro m hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a103677.main := by
  intro h1 h2
  ext m
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 m h, fun h => h2 m h⟩

end OMA.R_oeis_a103677_R1
