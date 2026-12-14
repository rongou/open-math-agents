import OMAStatements.S_oeis_a152483

-- Reduction oeis-a152483.R1 of A152483: even numbers that are not a sum of two odd semiprimes.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a152483_R1

/-- Every even number outside the sixteen listed ones is a sum of two odd semiprimes
(the open core). -/
def H1 : Prop :=
  ∀ n : ℕ, (0 < n ∧ Even n ∧ ¬ ∃ a b : ℕ, _root_.OMA.S_oeis_a152483.IsOddSemiprime a ∧ _root_.OMA.S_oeis_a152483.IsOddSemiprime b ∧ n = a + b) →
      (n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16 ∨ n = 20 ∨ n = 22 ∨
      n = 26 ∨ n = 28 ∨ n = 32 ∨ n = 38 ∨ n = 52 ∨ n = 62)

/-- None of the sixteen listed numbers is such a sum (a finite check: the first summand is at
most n, and the second is then determined). -/
def H2 : Prop :=
  ∀ n : ℕ,
      (n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16 ∨ n = 20 ∨ n = 22 ∨
      n = 26 ∨ n = 28 ∨ n = 32 ∨ n = 38 ∨ n = 52 ∨ n = 62) →
    (0 < n ∧ Even n ∧ ¬ ∃ a b : ℕ, _root_.OMA.S_oeis_a152483.IsOddSemiprime a ∧ _root_.OMA.S_oeis_a152483.IsOddSemiprime b ∧ n = a + b)

/-- The second summand is determined by the first, so the search needs only one variable. -/
lemma bridge {n : ℕ}
    (hb : ∀ a : ℕ, a ≤ n → ¬ (_root_.OMA.S_oeis_a152483.IsOddSemiprime a ∧ _root_.OMA.S_oeis_a152483.IsOddSemiprime (n - a))) :
    ¬ ∃ a b : ℕ, _root_.OMA.S_oeis_a152483.IsOddSemiprime a ∧ _root_.OMA.S_oeis_a152483.IsOddSemiprime b ∧ n = a + b := by
  rintro ⟨a, b, ha, hb2, h⟩
  have hle : a ≤ n := by omega
  have hsub : n - a = b := by omega
  exact hb a hle ⟨ha, by rw [hsub]; exact hb2⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
lemma h2_true : H2 := by
  intro n hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro a ha
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a152483.IsOddSemiprime] <;> decide +kernel
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro a ha
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a152483.IsOddSemiprime] <;> decide +kernel
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro a ha
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a152483.IsOddSemiprime] <;> decide +kernel
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro a ha
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a152483.IsOddSemiprime] <;> decide +kernel
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro a ha
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a152483.IsOddSemiprime] <;> decide +kernel
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro a ha
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a152483.IsOddSemiprime] <;> decide +kernel
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro a ha
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a152483.IsOddSemiprime] <;> decide +kernel
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro a ha
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a152483.IsOddSemiprime] <;> decide +kernel
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro a ha
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a152483.IsOddSemiprime] <;> decide +kernel
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro a ha
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a152483.IsOddSemiprime] <;> decide +kernel
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro a ha
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a152483.IsOddSemiprime] <;> decide +kernel
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro a ha
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a152483.IsOddSemiprime] <;> decide +kernel
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro a ha
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a152483.IsOddSemiprime] <;> decide +kernel
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro a ha
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a152483.IsOddSemiprime] <;> decide +kernel
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro a ha
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a152483.IsOddSemiprime] <;> decide +kernel
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro a ha
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a152483.IsOddSemiprime] <;> decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a152483.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a152483_R1
