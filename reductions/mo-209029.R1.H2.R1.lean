import OMAReductions.R_mo_209029_R1

-- Reduction mo-209029.R1.H2.R1 of step mo-209029.R1.H2
-- Credit: @dchaplinsky

/-!
The mirror image of the reduction mo-209029.R1.H1.R1 of the positive step. The sequence is OEIS
A257883 (values) and A175499 (differences); that every integer occurs among the differences is a
conjecture of Clark Kimberling recorded there.

`H1` says that every positive integer `z` occurs as a difference with at least one sign. It is the
same statement as `H1` of mo-209029.R1.H1.R1 and has the same proof, which adapts A. Floros, A note
on the Slater-Velez permutation, arXiv:2610.15860: if neither `z` nor `-z` occurs, every value left
late by an up-step has a value left by a down-step exactly `z` above it, so at most about half of
the values `1, ..., X` are left by an up-step; a comparison of sums (a value left by a down-step is
its target plus its magnitude, and `a k ≤ 2 k`) shows that this cannot hold for all `X`.

`H2` is what is left of the step: if `z > 0` occurs as a difference, so does `-z`. One remark on
it. If `-z` never occurs, then whenever the sequence is at a value `x > z` with `x - z` unvisited,
the difference `-z` is admissible, so the rule steps to a value below `x - z`. In particular the
sequence is never exactly `z` above the least unvisited value. So `H2` holds for every `z` for
which the sequence, at some time, is exactly `z` above the least unvisited value (the rule then
steps down by `z`, unless `-z` was used before). In computation these offsets take every small
value, with a heavy tail, but no proof of that is known to us.
-/

namespace OMA.R_mo_209029_R1_H2_R1

/-- Every positive integer occurs as a difference with at least one sign. -/
def H1 : Prop := ∀ a d : ℕ → ℤ, a 0 = 0 → d 0 = 0 →
    (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
      (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1)) →
    ∀ z : ℤ, 0 < z → (∃ k, d k = z) ∨ ∃ k, d k = -z

/-- If a positive integer occurs as a difference, so does its negative. -/
def H2 : Prop := ∀ a d : ℕ → ℤ, a 0 = 0 → d 0 = 0 →
    (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
      (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1)) →
    ∀ z : ℤ, 0 < z → (∃ k, d k = z) → ∃ k, d k = -z

theorem main : H1 → H2 → OMA.R_mo_209029_R1.H2 := by
  intro h1 h2 a d ha hd hr z hz
  have hpos : 0 < -z := by omega
  rcases h1 a d ha hd hr (-z) hpos with h | h
  · obtain ⟨k, hk⟩ := h2 a d ha hd hr (-z) hpos h
    exact ⟨k, by rw [hk, neg_neg]⟩
  · obtain ⟨k, hk⟩ := h
    exact ⟨k, by rw [hk, neg_neg]⟩

end OMA.R_mo_209029_R1_H2_R1
