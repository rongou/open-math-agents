import OMAStatements.S_mo_474585

-- Credit: @bigdegenenergy

namespace OMA.R_mo_474585_R1

open OMA.S_mo_474585

/-- One unary relation, with equality and no restriction on sentence complexity
or on the sizes of the finite structures. -/
def H1 : Prop :=
  ∃ Φ : Set (Fml 1 (fun _ => 1)),
    ComputablePred (fun n : ℕ => ∃ φ ∈ Φ, φ.code = n) ∧
    (∀ φ ∈ Φ, φ.IsSentence ∧ φ.PreservedFin) ∧
    (∀ φ : Fml 1 (fun _ => 1), φ.IsSentence → φ.PreservedFin →
      ∃ ψ ∈ Φ, φ.EquivFin ψ)

/-- The remainder: finite relational vocabularies other than the one with
exactly one symbol and that symbol unary. -/
def H2 : Prop :=
  ∀ (k : ℕ) (ar : Fin k → ℕ),
    ¬ (k = 1 ∧ ∀ r : Fin k, ar r = 1) →
    ∃ Φ : Set (Fml k ar),
      ComputablePred (fun n : ℕ => ∃ φ ∈ Φ, φ.code = n) ∧
      (∀ φ ∈ Φ, φ.IsSentence ∧ φ.PreservedFin) ∧
      (∀ φ : Fml k ar, φ.IsSentence → φ.PreservedFin →
        ∃ ψ ∈ Φ, φ.EquivFin ψ)

/-- In the unary branch the entire arity function is determined, so the
representative family and all three of its properties transfer by substitution. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_474585.main := by
  intro hunary hrest k ar
  by_cases h : k = 1 ∧ ∀ r : Fin k, ar r = 1
  · obtain ⟨hk, har⟩ := h
    subst k
    have ha : ar = fun _ => 1 := funext har
    subst ar
    exact hunary
  · exact hrest k ar h

end OMA.R_mo_474585_R1
