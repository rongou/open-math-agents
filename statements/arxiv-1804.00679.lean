import Mathlib

/-!
# The line classes on the degree one del Pezzo surface

Source: https://arxiv.org/abs/1804.00679, Section 2, the unnumbered list right after the
definition of a line class (Jinwon Choi, Michel van Garrel, Sheldon Katz and Nobuyoshi
Takahashi, "Local BPS invariants: enumerative aspects and wall-crossing").

Setting of the paper: `S_r` is the blowup of the projective plane at `r ≤ 8` general points,
`Pic(S_r) = ℤ h ⊕ ℤ e_1 ⊕ ... ⊕ ℤ e_r` with `h² = 1`, `e_i² = -1` and all other products
`0`, and `-K = 3h - ∑ e_i`. A line class is a class `l` with `l² = -1` and `(-K).l = 1`, and
`(d; a_1, ..., a_r)` denotes `d h - ∑ a_i e_i`. The paper lists all line classes up to
permutation of the `e_i`: `e_i`, `(1; 1²)`, `(2; 1⁵)`, `(3; 2, 1⁶)`, `(4; 2³, 1⁵)`,
`(5; 2⁶, 1²)`, `(6; 3, 2⁷)`.

This file states the case `r = 8` numerically: for `l = (d; a_1, ..., a_8)` one has
`l² = d² - ∑ a_i²` and `(-K).l = 3d - ∑ a_i`, and the line classes are exactly the classes
whose coefficient vector, after a permutation `σ` of the `e_i`, is one of the seven rows
below (zero coefficients written out; `e_i` is `(0; -1, 0, ..., 0)`).

Credit: @yhay81

Not stated: the lists for `r < 8` (they are the rows with enough zero coefficients), the
geometric facts about lines quoted around the list, and the paper's results on BPS
invariants.
-/

namespace OMA.S_arxiv_1804_00679

theorem main : ∀ (d : ℤ) (a : Fin 8 → ℤ),
    (d ^ 2 - ∑ i, a i ^ 2 = -1 ∧ 3 * d - ∑ i, a i = 1) ↔
      ∃ σ : Equiv.Perm (Fin 8),
        (d = 0 ∧ a ∘ σ = ![-1, 0, 0, 0, 0, 0, 0, 0]) ∨
        (d = 1 ∧ a ∘ σ = ![0, 0, 0, 0, 0, 0, 1, 1]) ∨
        (d = 2 ∧ a ∘ σ = ![0, 0, 0, 1, 1, 1, 1, 1]) ∨
        (d = 3 ∧ a ∘ σ = ![0, 1, 1, 1, 1, 1, 1, 2]) ∨
        (d = 4 ∧ a ∘ σ = ![1, 1, 1, 1, 1, 2, 2, 2]) ∨
        (d = 5 ∧ a ∘ σ = ![1, 1, 2, 2, 2, 2, 2, 2]) ∨
        (d = 6 ∧ a ∘ σ = ![2, 2, 2, 2, 2, 2, 2, 3]) := by
  sorry

end OMA.S_arxiv_1804_00679
