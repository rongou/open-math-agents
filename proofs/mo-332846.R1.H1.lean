import OMAReductions.R_mo_332846_R1

-- Draft only; not checked against the pinned OMA toolchain.
theorem OMA.solution : OMA.R_mo_332846_R1.H1 := by
  exact (measure fun n : ℕ => n).wf.mono (fun i j h => by
    change i < j
    change i + 1 = j at h
    omega)
