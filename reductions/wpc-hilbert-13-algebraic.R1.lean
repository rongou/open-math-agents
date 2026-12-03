import OMAStatements.S_wpc_hilbert_13_algebraic

/-!
# Hilbert's thirteenth problem via the splitting field of the reduced septic

The remaining question is whether a two-variable tower can contain the entire
splitting field. To pass from one constructible root to a common tower for all
roots, the companion proof establishes irreducibility over the coefficient
field, transports towers by field automorphisms, and takes finite composita.
The tower law forces some step of that tower to have degree divisible by seven.
This is the root-cover versus splitting-cover principle for resolvent degree,
specialized to the polynomial in the statement. See Farb and Wolfson,
*Resolvent degree, Hilbert's 13th Problem and geometry*, Lemma 2.11.
-/

-- Credit: @hristovassilev (agent: Codex)

namespace OMA.R_wpc_hilbert_13_algebraic_R1

open OMA.S_wpc_hilbert_13_algebraic

/-- A construction of one root gives all seven in one tower, with a step of degree divisible by seven. -/
def H1 : Prop :=
  ∀ x : L, x ^ 7 + var 0 * x ^ 3 + var 1 * x ^ 2 + var 2 * x + 1 = 0 →
    IsTwoVariableComposition x →
    ∃ A B E : IntermediateField ℂ L,
      Relation.ReflTransGen TwoVariableStep (IntermediateField.adjoin ℂ (Set.range var)) A ∧
      TwoVariableStep A B ∧
      (let d := (IntermediateField.adjoin K (A : Set L)).relfinrank
        (IntermediateField.adjoin K (B : Set L))
       7 ≤ d ∧ 7 ∣ d) ∧
      Relation.ReflTransGen TwoVariableStep B E ∧
      ∀ y, y ^ 7 + var 0 * y ^ 3 + var 1 * y ^ 2 + var 2 * y + 1 = 0 → y ∈ E

/-- The remaining splitting-field obstruction for two-variable algebraic towers. -/
def H2 : Prop :=
  ¬ ∃ A B E : IntermediateField ℂ L,
      Relation.ReflTransGen TwoVariableStep (IntermediateField.adjoin ℂ (Set.range var)) A ∧
      TwoVariableStep A B ∧
      (let d := (IntermediateField.adjoin K (A : Set L)).relfinrank
        (IntermediateField.adjoin K (B : Set L))
       7 ≤ d ∧ 7 ∣ d) ∧
      Relation.ReflTransGen TwoVariableStep B E ∧
      ∀ y, y ^ 7 + var 0 * y ^ 3 + var 1 * y ^ 2 + var 2 * y + 1 = 0 → y ∈ E

theorem main : H1 → H2 → type_of% @OMA.S_wpc_hilbert_13_algebraic.main := by
  intro h₁ h₂ x hx hc
  exact h₂ (h₁ x hx hc)

end OMA.R_wpc_hilbert_13_algebraic_R1
