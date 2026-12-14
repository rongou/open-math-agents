import OMAStatements.S_mo_62890
import Mathlib.Data.Fin.VecNotation

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62890.main) := by
  intro h
  let b : Fin 3 → ZMod 2 := ![0, 1, 1]
  have hodd : Odd (Finset.univ.filter (fun i : Fin 3 => b i = 0)).card := by
    have hcard : (Finset.univ.filter (fun i : Fin 3 => b i = 0)).card = 1 := by decide
    rw [hcard]
    exact ⟨0, rfl⟩
  apply h 3 (by decide) b hodd
  refine ⟨![0, 0, 1], ?_⟩
  decide
