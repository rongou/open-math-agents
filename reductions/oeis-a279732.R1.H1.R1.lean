import OMAReductions.R_oeis_a279732_R1

-- Reduction oeis-a279732.R1.H1.R1 of step oeis-a279732.R1.H1
-- Credit: @EN1AK

/-!
The realization follows by induction from a one-stage greedy statement.  At
an `n` with `partialSum n + r*j! + 1 = (j+1)!`, the next stage has a strictly
later index and an explicit sum increment.  The second, completely arithmetic
statement turns that increment into the next saturated equality.
-/

namespace OMA.R_oeis_a279732_R1_H1_R1

open OMA.S_oeis_a279732

/-- One explicit step of the greedy factorial-base process. -/
def H1 : Prop :=
  ∀ A C r : ℕ → ℕ, A 0 = 0 → C 0 = 0 → r 0 = 0 →
    (∀ b u : ℕ, 0 < b → u ≤ b →
      let x := b * (b + 1) / 2 + u
      A x = b + A u ∧ C x = b + C u + A u) →
    (hstep : ∀ j : ℕ, ∃ h : ℕ, j + 1 = h * (h + 1) / 2 + C (r j) + r (j + 1) ∧
      r (j + 1) ≤ h) →
    ∀ j n : ℕ, partialSum n + r j * j.factorial + 1 = (j + 1).factorial →
      ∃ n' : ℕ, n < n' ∧
        let h := Classical.choose (hstep j)
        partialSum n' = partialSum n +
          (((h * (h + 1) / 2) + C (r j)) * (j + 1) + r j) * j.factorial

/-- The arithmetic transition between two saturated partial sums. -/
def H2 : Prop :=
  ∀ (j T c r r' s : ℕ), j + 1 = T + c + r' →
    s + r * j.factorial + 1 = (j + 1).factorial →
    s + ((T + c) * (j + 1) + r) * j.factorial +
      r' * (j + 1).factorial + 1 = (j + 2).factorial

theorem main : H1 → H2 → OMA.R_oeis_a279732_R1.H1 := by
  intro hgreedy harith A C r hA hC hr hrec hstep
  unfold H1 at hgreedy
  unfold H2 at harith
  have stages : ∀ j : ℕ, ∃ n : ℕ, j ≤ n ∧
      partialSum n + r j * j.factorial + 1 = (j + 1).factorial := by
    intro j
    induction j with
    | zero =>
        refine ⟨0, le_rfl, ?_⟩
        simp [partialSum, state, hr]
    | succ j ih =>
        obtain ⟨n, hn, hsum⟩ := ih
        obtain ⟨n', hn', hnext⟩ := hgreedy A C r hA hC hr hrec hstep j n hsum
        refine ⟨n', by omega, ?_⟩
        rw [hnext]
        apply harith j ((Classical.choose (hstep j)) *
          (Classical.choose (hstep j) + 1) / 2) (C (r j)) (r j) (r (j + 1))
        · exact (Classical.choose_spec (hstep j)).1
        · exact hsum
  intro j _
  exact stages j

end OMA.R_oeis_a279732_R1_H1_R1
