import Mathlib

/-!
# MathOverflow 173128: Forcing, cuts, and Dedekind-finite cardinalities

Question URL: https://mathoverflow.net/questions/173128
Answer URL: https://mathoverflow.net/a/173137

Attribution: Based on the MathOverflow answer by user (answer 173137).

Let `Seq(X)` denote the type of injective finite sequences in `X`.
Then `X` is Dedekind-finite if and only if `Seq(X)` is Dedekind-finite.
-/

namespace OMA.S_mo_173128

/-- A type `X` is Dedekind-finite if there is no injection from `ℕ` into `X`. -/
def DedekindFinite (X : Type) : Prop := ¬ Nonempty (ℕ ↪ X)

/-- The type of injective finite sequences in `X`. -/
abbrev InjSeq (X : Type) : Type := Σ n : ℕ, Fin n ↪ X

theorem main : ∀ (X : Type), DedekindFinite X ↔ DedekindFinite (InjSeq X) := by
  sorry

end OMA.S_mo_173128
