import OMAStatements.S_mo_460685
import Mathlib

open OMA.S_mo_460685

theorem OMA.solution : type_of% @OMA.S_mo_460685.main := by
  intro c hc p a h
  obtain ⟨hn, hu, hd⟩ := h
  have opts (o : Option (Fin 2)) :
      o = none ∨ o = some 0 ∨ o = some 1 := by
    cases o with
    | none => exact Or.inl rfl
    | some i => fin_cases i <;> decide
  have hall : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hne0 : ({0} : Finset (Fin 2)) ≠ {0, 1} := by decide
  have hne1 : ({1} : Finset (Fin 2)) ≠ {0, 1} := by decide
  have hne : (∅ : Finset (Fin 2)) ≠ {0, 1} := by decide
  have hn01 : (0 : Fin 2) ≠ 1 := by decide
  have hn10 : (1 : Fin 2) ≠ 0 := by decide
  have d0 := hd 0 Finset.univ
  have e0 := hd 0 ∅
  have e1 := hd 1 ∅
  have s10 := hd 1 {0}
  have s11 := hd 1 {1}
  have p0 := hu 0
  have p1 := hu 1
  have n0 := hn 0
  have n1 := hn 1
  rcases opts (a 0) with (h0 | h0 | h0) <;>
    rcases opts (a 1) with (h1 | h1 | h1) <;>
    simp [val, hired, hall, h0, h1, hne0, hne1, hne, hn01, hn10, Finset.filter_insert,
      Finset.filter_singleton, Finset.sum_insert] at d0 e0 e1 s10 s11 p0 p1 <;>
    linarith
