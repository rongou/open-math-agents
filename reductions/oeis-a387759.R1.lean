import OMAStatements.S_oeis_a387759

/-!
Split the image set equality in OEIS A387759 into mutual inclusions H1 and H2.
-/

namespace OMA.R_oeis_a387759_R1

def H1 : Prop :=
  OMA.S_oeis_a387759.a '' {n : ℕ | 1 ≤ n} ⊆ {m : ℕ | 1 ≤ m ∧ ¬ m.Prime}

def H2 : Prop :=
  {m : ℕ | 1 ≤ m ∧ ¬ m.Prime} ⊆ OMA.S_oeis_a387759.a '' {n : ℕ | 1 ≤ n}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387759.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a387759_R1
