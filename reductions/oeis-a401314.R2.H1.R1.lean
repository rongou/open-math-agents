import OMAReductions.R_oeis_a401314_R2

/-!
# Split of step `oeis-a401314.R2.H1` (A401314, integers congruent to 2 modulo 4)

The parent step asks for convergence from the even state `2 * n` for every `n = 4 * j + 2`.
The first four steps from such a state are forced:

`2 * (4 * j + 2) -> 24 * j + 14 -> 6 * j + 3 -> 36 * j + 22 -> 9 * j + 5`.

* If `j = 2 * i + 1` is odd (`n = 8 * i + 6`), the state `9 * j + 5 = 2 * (9 * i + 7)` is again
  the even state of an integer.
* If `j = 2 * i` is even (`n = 8 * i + 2`), the state `9 * j + 5 = 18 * i + 5` is odd and one more
  forced step gives `108 * i + 34 = 2 * (54 * i + 17)`.

So the class `n ≡ 2 (mod 4)` (density `1/4`) follows from convergence on the two classes
`n ≡ 7 (mod 9)` and `n ≡ 17 (mod 54)` (total density `7/54`). Both hypotheses are instances of
the root conjecture. No descent is claimed: the new integers are larger than `n`.
-/

-- Credit: @DevinWatson

namespace OMA.R_oeis_a401314_R2_H1_R1

open OMA.S_oeis_a401314

private theorem atMultipleOfFour (q : ℕ) : step (4 * q) = 12 * q + 2 := by
  unfold step
  split
  · omega
  · split <;> omega

private theorem atTwoModuloFour (q : ℕ) : step (4 * q + 2) = q := by
  unfold step
  split
  · omega
  · split <;> omega

private theorem atOdd (q : ℕ) : step (2 * q + 1) = 12 * q + 10 := by
  unfold step
  split <;> omega

private theorem fromSixModuloEight (i : ℕ) :
    step^[4] (2 * (8 * i + 6)) = 2 * (9 * i + 7) := by
  change step (step (step (step (2 * (8 * i + 6))))) = _
  rw [show 2 * (8 * i + 6) = 4 * (4 * i + 3) by omega, atMultipleOfFour,
    show 12 * (4 * i + 3) + 2 = 4 * (12 * i + 9) + 2 by omega, atTwoModuloFour,
    show 12 * i + 9 = 2 * (6 * i + 4) + 1 by omega, atOdd,
    show 12 * (6 * i + 4) + 10 = 4 * (18 * i + 14) + 2 by omega, atTwoModuloFour]
  omega

private theorem fromTwoModuloEight (i : ℕ) :
    step^[5] (2 * (8 * i + 2)) = 2 * (54 * i + 17) := by
  change step (step (step (step (step (2 * (8 * i + 2)))))) = _
  rw [show 2 * (8 * i + 2) = 4 * (4 * i + 1) by omega, atMultipleOfFour,
    show 12 * (4 * i + 1) + 2 = 4 * (12 * i + 3) + 2 by omega, atTwoModuloFour,
    show 12 * i + 3 = 2 * (6 * i + 1) + 1 by omega, atOdd,
    show 12 * (6 * i + 1) + 10 = 4 * (18 * i + 5) + 2 by omega, atTwoModuloFour,
    show 18 * i + 5 = 2 * (9 * i + 2) + 1 by omega, atOdd]
  omega

/-- Convergence from integers congruent to `7` modulo `9`: the images of `n ≡ 6 (mod 8)`. -/
def H1 : Prop := ∀ i : ℕ, ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2

/-- Convergence from integers congruent to `17` modulo `54`: the images of `n ≡ 2 (mod 8)`. -/
def H2 : Prop := ∀ i : ℕ, ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2.H1 := by
  intro hSix hTwo j
  by_cases hj : j % 2 = 0
  · obtain ⟨t, ht⟩ := hTwo (j / 2)
    refine ⟨t + 5, ?_⟩
    rw [Function.iterate_add_apply, show 4 * j + 2 = 8 * (j / 2) + 2 by omega,
      fromTwoModuloEight, ht]
  · obtain ⟨t, ht⟩ := hSix (j / 2)
    refine ⟨t + 4, ?_⟩
    rw [Function.iterate_add_apply, show 4 * j + 2 = 8 * (j / 2) + 6 by omega,
      fromSixModuloEight, ht]

end OMA.R_oeis_a401314_R2_H1_R1
