import OMAStatements.S_oeis_a342100

/-!
Split the record membership, upper bound, and exact cardinality statements in OEIS A342100 into H1, H2, and H3.
-/

namespace OMA.R_oeis_a342100_R1

def H1 : Prop :=
  7254 ∈ OMA.S_oeis_a342100.records

def H2 : Prop :=
  ∀ k ∈ OMA.S_oeis_a342100.records, k ≤ 7254

def H3 : Prop :=
  OMA.S_oeis_a342100.records.ncard = 115

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a342100.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a342100_R1
