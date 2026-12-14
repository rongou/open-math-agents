import OMAStatements.S_oeis_a157616

namespace OMA.R_oeis_a157616_R1

open OMA.S_oeis_a157616

/-- The proposed corner walk length is attained for every positive `n`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → wf n ∈ cornerLengths n

/-- Every corner walk length is bounded by the proposed length for every positive `n`. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ m ∈ cornerLengths n, m ≤ wf n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a157616.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a157616_R1
