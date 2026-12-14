import Mathlib

namespace OMA.S_mo_403010

/-- Binary strings representing programs, inputs, and outputs. -/
abbrev BitString := List Bool

/-- A partial machine mapping (program, auxiliary input) to an optional output string. -/
abbrev Machine := BitString → BitString → Option BitString

/-- Machine U simulates machine U₀ with constant additive program-length overhead,
preserving universality whenever U₀ is universal. -/
def Simulates (U U₀ : Machine) : Prop :=
  ∃ c : ℕ, ∀ p : BitString, ∃ q : BitString,
    q.length ≤ p.length + c ∧ ∀ y : BitString, U q y = U₀ p y

/-- Conditional Kolmogorov complexity K_U(x | y): minimum length of a program
that takes y as auxiliary input and outputs x. -/
noncomputable def condK (U : Machine) (x y : BitString) : ℕ :=
  sInf {n : ℕ | ∃ p : BitString, p.length = n ∧ U p y = some x}

/-- Plain Kolmogorov complexity K_U(x) = K_U(x | ε). -/
noncomputable def plainK (U : Machine) (x : BitString) : ℕ :=
  condK U x []

/--
Faithful formalization of MO 403010 (Relative Kolmogorov complexity):
For any reference machine U₀, there exists a machine U simulating U₀ with constant
additive overhead (hence universal whenever U₀ is universal) and strings m, n such that
(K_U(m) + K_U(n | m)) / (K_U(n) + K_U(m | n)) = 2.
-/
theorem main :
    ∀ U₀ : Machine, ∃ U : Machine, Simulates U U₀ ∧
      ∃ m n : BitString,
        ((plainK U m + condK U n m : ℕ) : ℝ) /
          ((plainK U n + condK U m n : ℕ) : ℝ) = 2 := by
  sorry

end OMA.S_mo_403010
