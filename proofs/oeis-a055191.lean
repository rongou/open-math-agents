import OMAStatements.S_oeis_a055191
import Mathlib

/-!
# Disproof of OEIS A055191

As literally stated, `main` asserts that every `k : ℕ` (including `k = 0`) appears in `stage n`
for some `n`. However, `stage 0 = [5]` has only strictly positive entries, and `nextSegment xs`
only appends `[xs.count x, x]` for `x ∈ xs`, both of which are strictly positive whenever all
elements of `xs` are strictly positive. By induction on `n`, every element of `stage n` is
positive, so `0 ∉ stage n` for every `n`.
-/

open OMA.S_oeis_a055191

private lemma a (n : ℕ) : ∀ y ∈ stage n, 0 < y := by
  induction n with
  | zero =>
    intro y d
    simp only [stage, List.mem_singleton] at d
    omega
  | succ n b =>
    intro y d
    simp only [stage, List.mem_append, nextSegment, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at d
    rcases d with d | ⟨x, e, rfl | rfl⟩
    · exact b y d
    · exact List.count_pos_iff.mpr (List.mem_eraseDups.mp e)
    · exact b y (List.mem_eraseDups.mp e)


theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a055191.main) := by
  intro h
  obtain ⟨n, c⟩ := h 0
  exact Nat.lt_irrefl 0 (a n 0 c)

