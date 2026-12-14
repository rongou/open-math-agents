import OMAStatements.S_mo_344874

theorem OMA.solution : type_of% @OMA.S_mo_344874.main := by
  constructor
  · intro A B C D hD
    rcases A with ⟨ax, ay⟩
    rcases B with ⟨bx, by_⟩
    rcases C with ⟨cx, cy⟩
    rcases D with ⟨dx, dy, dz⟩
    rcases hD with ⟨hAB, hBC, hCA⟩
    simp only [OMA.S_mo_344874.dot3, OMA.S_mo_344874.sub3, OMA.S_mo_344874.embed] at hAB hBC hCA
    simp only [OMA.S_mo_344874.IsOrthocenter, OMA.S_mo_344874.dot2, OMA.S_mo_344874.sub2,
      OMA.S_mo_344874.footpoint]
    refine ⟨?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
  · intro A B C H hH hneg
    rcases A with ⟨ax, ay⟩
    rcases B with ⟨bx, by_⟩
    rcases C with ⟨cx, cy⟩
    rcases H with ⟨hx, hy⟩
    rcases hH with ⟨hA, hB, hC⟩
    simp only [OMA.S_mo_344874.dot2, OMA.S_mo_344874.sub2] at hA hB hC hneg
    refine ⟨Real.sqrt (-((ax - hx) * (bx - hx) + (ay - hy) * (by_ - hy))), ?_, ?_⟩
    · exact Real.sqrt_pos.mpr (by linarith)
    · have hsq : Real.sqrt (-((ax - hx) * (bx - hx) + (ay - hy) * (by_ - hy))) ^ 2 =
          -((ax - hx) * (bx - hx) + (ay - hy) * (by_ - hy)) :=
        Real.sq_sqrt (by linarith)
      simp only [OMA.S_mo_344874.IsRightAngleApex, OMA.S_mo_344874.dot3,
        OMA.S_mo_344874.sub3, OMA.S_mo_344874.embed]
      refine ⟨?_, ?_, ?_⟩
      · nlinarith
      · nlinarith
      · nlinarith
