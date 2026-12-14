import FormalConjectures.ErdosProblems.«1026»

/-!
# Reduction of Erdős Problem 1026

`Erdos1026.erdos_1026` says that `1` is the greatest admissible constant, that is,
`IsGreatest admissibleConstants 1` where `admissibleConstants` is the set of real `c` for which
every sequence admits a monotonic subsequence sum of size at least `(c - ε)/sqrt n` times the
total sum, eventually. A greatest element of this set has two halves: `1` is admissible, which is
a construction, and nothing larger is admissible, which is the sharpness argument by Cambie. The
two are independent obligations.
-/

namespace OMA.R_Erdos1026_erdos_1026_R1

open Erdos1026

/-- Attainment: the constant `1` is admissible. -/
def H1 : Prop := (1 : ℝ) ∈ admissibleConstants

/-- Sharpness: no admissible constant exceeds `1`. -/
def H2 : Prop := ∀ c : ℝ, c ∈ admissibleConstants → c ≤ 1

theorem main : H1 → H2 → type_of% @Erdos1026.erdos_1026 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_Erdos1026_erdos_1026_R1
