import OMAStatements.S_oeis_a000959

-- Reduction oeis-a000959.R4 of A000959: Lucky numbers.
-- Credit: @joe-salamy
-- The triangle of the modified lucky sequence collapses: row 200 of gilbreath (b 2)
-- is binary (every positive column is 0 or 2). Once a row is binary with head 1,
-- every deeper row is binary with head 1, so the whole tail follows. The remaining
-- finite part is that the first 200 heads are 1, a finite computation.

namespace OMA.R_oeis_a000959_R4

open OMA.S_oeis_a000959

/-- The heads up to depth 200 are 1. A finite computation on `b 2`; the same rows
serve `b 4` from depth 1 on. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 200 → gilbreath (b 2) k 0 = 1

/-- Row 200 is binary: every positive column is 0 or 2. -/
def H2 : Prop :=
  ∀ i : ℕ, 1 ≤ i → gilbreath (b 2) 200 i = 0 ∨ gilbreath (b 2) 200 i = 2

lemma same_rows (n i : ℕ) :
    gilbreath (b 4) (n + 1) i = gilbreath (b 2) (n + 1) i := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => decide
    | succ i => simp [gilbreath, b]
  | succ n ih =>
    change |gilbreath (b 4) (n + 1) (i + 1) - gilbreath (b 4) (n + 1) i| =
      |gilbreath (b 2) (n + 1) (i + 1) - gilbreath (b 2) (n + 1) i|
    rw [ih, ih]

/-- A binary row with head 1 produces a binary row with head 1. -/
lemma step (t : ℕ) (h1 : gilbreath (b 2) t 0 = 1)
    (h2 : ∀ i : ℕ, 1 ≤ i → gilbreath (b 2) t i = 0 ∨ gilbreath (b 2) t i = 2) :
    gilbreath (b 2) (t + 1) 0 = 1 ∧
      ∀ i : ℕ, 1 ≤ i →
        gilbreath (b 2) (t + 1) i = 0 ∨ gilbreath (b 2) (t + 1) i = 2 := by
  constructor
  · change |gilbreath (b 2) t 1 - gilbreath (b 2) t 0| = 1
    rw [h1]
    rcases h2 1 le_rfl with h | h <;> rw [h] <;> decide
  · intro i hi
    have hl := h2 i hi
    have hr := h2 (i + 1) (by omega)
    change |gilbreath (b 2) t (i + 1) - gilbreath (b 2) t i| = 0 ∨
      |gilbreath (b 2) t (i + 1) - gilbreath (b 2) t i| = 2
    rcases hl with h | h <;> rcases hr with g | g <;> rw [h, g] <;> decide

/-- A binary row with head 1 has head 1 at every deeper row. -/
lemma binary_persists (t : ℕ) (h1 : gilbreath (b 2) t 0 = 1)
    (h2 : ∀ i : ℕ, 1 ≤ i → gilbreath (b 2) t i = 0 ∨ gilbreath (b 2) t i = 2) :
    ∀ d : ℕ, gilbreath (b 2) (t + d) 0 = 1 := by
  have hp : ∀ d : ℕ, gilbreath (b 2) (t + d) 0 = 1 ∧
      ∀ i : ℕ, 1 ≤ i →
        gilbreath (b 2) (t + d) i = 0 ∨ gilbreath (b 2) (t + d) i = 2 := by
    intro d
    induction d with
    | zero => exact ⟨by simpa using h1, by simpa using h2⟩
    | succ d ih =>
      have hs := step (t + d) ih.1 ih.2
      rw [Nat.add_succ]
      exact hs
  intro d
  exact (hp d).1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000959.main := by
  intro head200 binary200
  have key : ∀ k : ℕ, 1 ≤ k → gilbreath (b 2) k 0 = 1 := by
    intro k hk
    by_cases small : k ≤ 200
    · exact head200 k hk small
    · obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = 200 + d := ⟨k - 200, by omega⟩
      exact binary_persists 200 (head200 200 (by omega) le_rfl) binary200 d
  intro c hc k hk
  rcases (show c = 2 ∨ c = 4 from hc) with rfl | rfl
  · exact key k hk
  · have h4 : gilbreath (b 4) k 0 = gilbreath (b 2) k 0 := by
      rw [← show (k - 1) + 1 = k by omega]
      rw [same_rows (k - 1) 0]
    rw [h4]
    exact key k hk

end OMA.R_oeis_a000959_R4
