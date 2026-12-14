import OMAStatements.S_mo_384313
import Mathlib
open CategoryTheory OMA.S_mo_384313
theorem OMA.solution : type_of% @OMA.S_mo_384313.main := by
  refine ⟨fun X n => FreeMonoid.lift fun x => .ofList (List.ofFn fun i : Fin (n + 2) => X.δ i x), fun X n w => ?_, fun f n => ?_, fun X x i j h => by simpa using congrArg (fun w => w.toList.length) h⟩
  · induction w using FreeMonoid.inductionOn <;> simp_all
  ext x
  apply FreeMonoid.toList.injective
  simp [List.map_ofFn, Function.comp_def, SSet.δ_naturality_apply]
