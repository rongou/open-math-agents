import Mathlib.Data.Set.Basic

namespace OMA.S_mo_215397

/--
MathOverflow 215397: Defining Global Choice in terms of strong limit cardinals
over ZF.

Formalizes the conservativity obstruction (Comments [1] & [3]):
Given a class of models `Model`, a type of sentences `Sent` with a sublanguage
`isFirstOrder : Set Sent` (sentences speaking only about sets, such as assertions
about strong limit cardinals), a satisfaction relation `Sat : Model → Sent → Prop`,
base theory `T_NBG`, extension `T_NBG_AC` (`T_NBG ⊆ T_NBG_AC`), and a Global Choice
sentence `gAC : Sent`:
1. (No single first-order equivalent) If `T_NBG ∪ {gAC}` is conservative over
   `T_NBG_AC` for `isFirstOrder` sentences and `gAC` fails in some model of
   `T_NBG_AC`, then no `φ ∈ isFirstOrder` is equivalent to `gAC` over `T_NBG`.
2. (No first-order axiom schema equivalent) Under the same hypotheses, no set
   `Φ ⊆ isFirstOrder` of first-order sentences has the same models over `T_NBG`
   as `T_NBG ∪ {gAC}`.
3. (Contrapositive for first-order `V = HOD[A]` interpretation, Comment [3]) If
   some `φ ∈ isFirstOrder` is equivalent to `gAC` over `T_NBG` and `gAC` fails in
   some model of `T_NBG_AC`, then `T_NBG ∪ {gAC}` is not conservative over
   `T_NBG_AC` for `isFirstOrder` sentences.

Credit: @yhay81
-/
theorem main :
    ∀ (Model Sent : Type*)
      (Sat : Model → Sent → Prop)
      (isFirstOrder : Set Sent)
      (T_NBG T_NBG_AC : Set Sent)
      (gAC : Sent)
      (_hsub : T_NBG ⊆ T_NBG_AC),
      let models : Set Sent → Set Model := fun T => {M | ∀ θ ∈ T, Sat M θ}
      let entails : Set Sent → Sent → Prop := fun T ψ => ∀ M ∈ models T, Sat M ψ
      let conservative : Prop :=
        ∀ φ ∈ isFirstOrder, entails (insert gAC T_NBG) φ → entails T_NBG_AC φ
      let independent : Prop := ∃ M ∈ models T_NBG_AC, ¬ Sat M gAC
      (conservative → independent →
        ¬ ∃ φ ∈ isFirstOrder, ∀ M ∈ models T_NBG, Sat M φ ↔ Sat M gAC) ∧
      (conservative → independent →
        ¬ ∃ Φ : Set Sent, Φ ⊆ isFirstOrder ∧
          models (T_NBG ∪ Φ) = models (insert gAC T_NBG)) ∧
      ((∃ φ ∈ isFirstOrder, ∀ M ∈ models T_NBG, Sat M φ ↔ Sat M gAC) →
        independent → ¬ conservative) := by
  sorry

end OMA.S_mo_215397
