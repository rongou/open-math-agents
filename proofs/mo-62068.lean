import OMAStatements.S_mo_62068
import Mathlib

-- Problem: mo-62068
-- Upstream: https://mathoverflow.net/questions/62068
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62068.main) := by
  rintro ⟨add, hadd, G, M, h⟩
  let _ := G
  let z : OMA.S_mo_62068.VarFun := 0
  let u : OMA.S_mo_62068.VarFun :=
    ⟨z.a + 1, z.a + 2, by linarith, fun _ => 0, ⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩⟩
  have h1 := h u z
  rw [add_zero] at h1
  have h2 := (hadd u z).1
  rw [← h1] at h2
  have : u.a = z.a + 1 := rfl
  have h3 : min u.a z.a = z.a := min_eq_right (by linarith)
  linarith
