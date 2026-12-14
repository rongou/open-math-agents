import OMAStatements.S_mo_286430
import Mathlib
open OMA.S_mo_286430
theorem OMA.solution : type_of% @OMA.S_mo_286430.main := by
  intro d hd R A _ _ _ H j L stable
  exact ⟨{ smul g := Quotient.map (fun x => ⟨g.1.1 * x.1, stable g x⟩) fun x y ⟨u, hu⟩ => ⟨u, by beta_reduce at hu ⊢; simp [← hu, Units.smul_def]⟩, one_smul := Quotient.ind fun x => congrArg _ (Subtype.ext (by simp)), mul_smul g h := Quotient.ind fun x => congrArg _ (Subtype.ext (Matrix.mul_assoc _ _ _)) }, fun _ _ => rfl⟩

