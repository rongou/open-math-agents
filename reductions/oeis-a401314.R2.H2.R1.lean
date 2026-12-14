import OMAReductions.R_oeis_a401314_R2

/-!
# Split of step `oeis-a401314.R2.H2` (A401314, integers congruent to 15 modulo 16)

The parent step asks for convergence from the even state `2 * n` for every `n = 16 * j + 15`.
The first seven steps from such a state are forced:

`2 * (16 * j + 15) -> 8 * j + 7 -> 48 * j + 46 -> 12 * j + 11 -> 72 * j + 70 -> 18 * j + 17
  -> 108 * j + 106 -> 27 * j + 26`.

* If `j = 2 * i` is even (`n = 32 * i + 15`), the state `27 * j + 26 = 2 * (27 * i + 13)` is again
  the even state of an integer, and that integer is smaller than `n`.
* If `j = 2 * i + 1` is odd (`n = 32 * i + 31`), the state `27 * j + 26 = 54 * i + 53` is odd and
  one more forced step gives `324 * i + 322 = 2 * (162 * i + 161)`.

So the class `n ≡ 15 (mod 16)` (density `1/16`) follows from convergence on the two classes
`n ≡ 13 (mod 27)` and `n ≡ 161 (mod 162)` (total density `7/162`). Both hypotheses are instances
of the root conjecture. The step is narrowed, not closed: in the odd branch the new integer is
larger than `n`, and the even branch descends only inside an induction on the root statement,
which this standalone step does not have.
-/

-- Credit: @DevinWatson

namespace OMA.R_oeis_a401314_R2_H2_R1

open OMA.S_oeis_a401314

private theorem atTwoModuloFour (q : ℕ) : step (4 * q + 2) = q := by
  unfold step
  split
  · omega
  · split <;> omega

private theorem atOdd (q : ℕ) : step (2 * q + 1) = 12 * q + 10 := by
  unfold step
  split <;> omega

private theorem fromFifteenModuloThirtyTwo (i : ℕ) :
    step^[7] (2 * (32 * i + 15)) = 2 * (27 * i + 13) := by
  change step (step (step (step (step (step (step (2 * (32 * i + 15)))))))) = _
  rw [show 2 * (32 * i + 15) = 4 * (16 * i + 7) + 2 by omega, atTwoModuloFour,
    show 16 * i + 7 = 2 * (8 * i + 3) + 1 by omega, atOdd,
    show 12 * (8 * i + 3) + 10 = 4 * (24 * i + 11) + 2 by omega, atTwoModuloFour,
    show 24 * i + 11 = 2 * (12 * i + 5) + 1 by omega, atOdd,
    show 12 * (12 * i + 5) + 10 = 4 * (36 * i + 17) + 2 by omega, atTwoModuloFour,
    show 36 * i + 17 = 2 * (18 * i + 8) + 1 by omega, atOdd,
    show 12 * (18 * i + 8) + 10 = 4 * (54 * i + 26) + 2 by omega, atTwoModuloFour]
  omega

private theorem fromThirtyOneModuloThirtyTwo (i : ℕ) :
    step^[8] (2 * (32 * i + 31)) = 2 * (162 * i + 161) := by
  change step (step (step (step (step (step (step (step (2 * (32 * i + 31))))))))) = _
  rw [show 2 * (32 * i + 31) = 4 * (16 * i + 15) + 2 by omega, atTwoModuloFour,
    show 16 * i + 15 = 2 * (8 * i + 7) + 1 by omega, atOdd,
    show 12 * (8 * i + 7) + 10 = 4 * (24 * i + 23) + 2 by omega, atTwoModuloFour,
    show 24 * i + 23 = 2 * (12 * i + 11) + 1 by omega, atOdd,
    show 12 * (12 * i + 11) + 10 = 4 * (36 * i + 35) + 2 by omega, atTwoModuloFour,
    show 36 * i + 35 = 2 * (18 * i + 17) + 1 by omega, atOdd,
    show 12 * (18 * i + 17) + 10 = 4 * (54 * i + 53) + 2 by omega, atTwoModuloFour,
    show 54 * i + 53 = 2 * (27 * i + 26) + 1 by omega, atOdd]
  omega

/-- Convergence from integers congruent to `13` modulo `27`: the images of `n ≡ 15 (mod 32)`. -/
def H1 : Prop := ∀ i : ℕ, ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2

/-- Convergence from integers congruent to `161` modulo `162`: the images of
`n ≡ 31 (mod 32)`. -/
def H2 : Prop := ∀ i : ℕ, ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2.H2 := by
  intro hEven hOdd j
  by_cases hj : j % 2 = 0
  · obtain ⟨t, ht⟩ := hEven (j / 2)
    refine ⟨t + 7, ?_⟩
    rw [Function.iterate_add_apply, show 16 * j + 15 = 32 * (j / 2) + 15 by omega,
      fromFifteenModuloThirtyTwo, ht]
  · obtain ⟨t, ht⟩ := hOdd (j / 2)
    refine ⟨t + 8, ?_⟩
    rw [Function.iterate_add_apply, show 16 * j + 15 = 32 * (j / 2) + 31 by omega,
      fromThirtyOneModuloThirtyTwo, ht]

end OMA.R_oeis_a401314_R2_H2_R1
