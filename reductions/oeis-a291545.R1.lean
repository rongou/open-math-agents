import OMAStatements.S_oeis_a291545

namespace OMA.R_oeis_a291545_R1

open OMA.S_oeis_a291545

/-- The proposed least value belongs to the defining set. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 < n → (A104138 ((n + 1) / 2) + (n + 1) / 2) ∈ {k : ℕ | Admissible n k}

/-- Every element of the defining set is bounded below by the proposed least value. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 < n → ∀ m ∈ {k : ℕ | Admissible n k}, (A104138 ((n + 1) / 2) + (n + 1) / 2) ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a291545.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a291545_R1
