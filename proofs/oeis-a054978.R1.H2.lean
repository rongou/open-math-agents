import OMAReductions.R_oeis_a054978_R1
import Mathlib

namespace OMA.A054978H2

open OMA.S_oeis_a054978

lemma sieve_odd : ∀ s k : ℕ, luckySieve s k % 2 = 1
  | 0, k => by simp [luckySieve]
  | s + 1, k => by
    simp only [luckySieve]
    exact sieve_odd s _

lemma row_even : ∀ k j : ℕ, gilbreathRow (k + 1) j % 2 = 0
  | 0, j => by
    simp only [gilbreathRow]
    have h1 := sieve_odd (j + 1) (j + 1)
    have h2 := sieve_odd j j
    unfold lucky
    omega
  | k + 1, j => by
    have h1 := row_even k (j + 1)
    have h2 := row_even k j
    rw [gilbreathRow]
    omega

end OMA.A054978H2

theorem OMA.solution : OMA.R_oeis_a054978_R1.H2 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact OMA.A054978H2.row_even m 0
