import OMAStatements.S_mo_272830

open scoped ContDiff Manifold

theorem OMA.solution : type_of% @OMA.S_mo_272830.main := by
  intro n M _ _ _ _ _ _
  refine ⟨⟨fun f => ⟨fun x => Real.exp (f.val x), ?_, ?_⟩,
      fun g => ⟨fun x => Real.log (g.val x), ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact Real.contDiff_exp.contMDiff.comp f.2
  · intro x; exact Real.exp_pos _
  · intro x
    exact ((Real.contDiffAt_log.mpr (g.2.2 x).ne').contMDiffAt).comp x (g.2.1 x)
  · intro f; ext x; exact Real.log_exp _
  · intro g; ext x; exact Real.exp_log (g.2.2 x)
  · intro f x; rfl
  · intro c hc
    exact Real.contDiff_exp.contMDiff.comp hc
  · intro c hc p
    exact ((Real.contDiffAt_log.mpr ((c p.1).2.2 p.2).ne').contMDiffAt).comp p (hc p)
