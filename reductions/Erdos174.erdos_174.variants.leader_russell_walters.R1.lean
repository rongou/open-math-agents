import FormalConjectures.ErdosProblems.«174»

/-!
# Reduction of the Leader–Russell–Walters characterisation (Erdős Problem 174)

`Erdos174.erdos_174.variants.leader_russell_walters` states that a finite set of points in
Euclidean space is Ramsey exactly when it is subtransitive. The two directions are proved by
different means: subtransitivity gives a finite list of congruence classes to check, while Ramsey
forces that list to be closed under the relevant operations. Neither direction implies the other.
-/

namespace OMA.R_Erdos174_erdos_174_variants_leader_russell_walters_R1

open Erdos174

/-- Ramsey implies subtransitive. -/
def H1 : Prop := ∀ (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))), A.Finite →
  IsRamsey A → IsSubtransitive A

/-- Subtransitive implies Ramsey. -/
def H2 : Prop := ∀ (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))), A.Finite →
  IsSubtransitive A → IsRamsey A

theorem main : H1 → H2 → type_of% @Erdos174.erdos_174.variants.leader_russell_walters := by
  intro h1 h2
  intro n A hA
  exact ⟨h1 n A hA, h2 n A hA⟩

end OMA.R_Erdos174_erdos_174_variants_leader_russell_walters_R1
