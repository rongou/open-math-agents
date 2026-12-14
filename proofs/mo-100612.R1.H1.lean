import OMAReductions.R_mo_100612_R1
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Contractible

/-!
# Step H1 of reduction R1 for mo-100612

Credit: @bigdegenenergy

A bounded convex open nonempty subset of `ℝⁿ` is homeomorphic to `ℝⁿ`: an ambient
homeomorphism sends it onto the open unit ball, which is homeomorphic to the whole space.
The function `f` is not used.
-/

theorem OMA.solution : OMA.R_mo_100612_R1.H1 := by
  intro n U hU hC hconv hb f _ _ _
  obtain ⟨x⟩ := (inferInstance : Nonempty U)
  have hne : (interior U).Nonempty := by
    rw [hU.interior_eq]; exact ⟨x.1, x.2⟩
  obtain ⟨h, hint, -, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne hb
  rw [hU.interior_eq] at hint
  exact ⟨((h.image U).trans (Homeomorph.setCongr hint)).trans Homeomorph.unitBall.symm⟩
