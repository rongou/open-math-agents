import OMAStatements.S_mo_60979
import Mathlib

/-!
A function on models that is constant on orbits descends uniquely to the quotient (via
`Quotient.lift`), and conversely a function factoring through the quotient is constant on
orbits. The j-invariant is invariant under changes of variables, so it descends uniquely.
-/

theorem OMA.solution : type_of% @OMA.S_mo_60979.main := by
  intro K _
  have L : ∀ f : OMA.S_mo_60979.Model K → K,
      (∀ (W V : OMA.S_mo_60979.Model K) (C : WeierstrassCurve.VariableChange K),
        C • W.val = V.val → f W = f V) →
      ∃! g : OMA.S_mo_60979.Classes K → K, ∀ W, g (OMA.S_mo_60979.classOf W) = f W := by
    intro f hf
    refine ⟨Quotient.lift f (fun W V h => ?_), fun W => rfl, fun g' hg' => ?_⟩
    · obtain ⟨C, hC⟩ := (h : ∃ C : WeierstrassCurve.VariableChange K, C • W.val = V.val)
      exact hf W V C hC
    · funext q
      induction q using Quotient.inductionOn with
      | h W => exact hg' W
  refine ⟨fun f => ⟨L f, ?_⟩, L _ ?_⟩
  · rintro ⟨g, hg, -⟩ W V C hC
    rw [← hg W, ← hg V]
    exact congrArg g (Quotient.sound ⟨C, hC⟩)
  · intro W V C hC
    obtain ⟨w, hw⟩ := W
    obtain ⟨v, hv⟩ := V
    simp only at hC
    subst hC
    exact (WeierstrassCurve.variableChange_j w C).symm
