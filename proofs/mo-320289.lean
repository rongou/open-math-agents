import OMAStatements.S_mo_320289
import Mathlib
open OMA.S_mo_320289
private def shifted (c : ℝ) : PairMap :=
  ⟨⟨fun z => (z.1,(z.2,c)), by fun_prop⟩, by simp⟩
theorem OMA.solution : type_of% @OMA.S_mo_320289.main := by
  rintro ⟨a, ha⟩
  have hv : Vert (a (shifted 0)) (a (shifted 1)) :=
    ⟨⟨Prod.fst, continuous_fst⟩, fun b => ((a (shifted 0)).property b).symm,
      fun b => ((a (shifted 1)).property b).symm, fun _ _ => rfl⟩
  obtain ⟨f, _, _, hf⟩ := (ha _ _).mpr hv
  have h := congrArg (fun z : F => z.2.2) (hf (0,0))
  change (1 : ℝ) = 0 at h
  norm_num at h
