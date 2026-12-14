import OMAStatements.S_mo_173139
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mo_173139

namespace OMA.P_mo_173139

def cyc : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

def y : Flag where
  p := ![1, 1, 0]
  l := ![1, -1, 0]
  p_ne := by
    intro h
    have := congrFun h 0
    simp at this
  l_ne := by
    intro h
    have := congrFun h 0
    simp at this
  incident := by
    simp [Fin.sum_univ_three]

def z : Flag where
  p := ![0, 1, 0]
  l := ![1, 0, 0]
  p_ne := by
    intro h
    have := congrFun h 1
    simp at this
  l_ne := by
    intro h
    have := congrFun h 0
    simp at this
  incident := by
    simp [Fin.sum_univ_three]

end OMA.P_mo_173139

open OMA.P_mo_173139

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173139.main) := by
  intro h
  obtain ⟨s, t, -, hst⟩ := h (Equiv.swap 1 2) 1 cyc ⟨by decide, by decide⟩
  have hy : translate (Equiv.swap 1 2) y ∈ richardson s t := by
    rw [← hst]
    refine ⟨y, ⟨?_, ?_⟩, rfl⟩
    · intro i hi
      fin_cases i
      · simp [cyc] at hi
      · simp [cyc] at hi
      · simp [y]
    · intro i hi
      fin_cases i
      · simp [cyc] at hi
      · simp [cyc] at hi
      · simp [cyc] at hi
  obtain ⟨hp, hl⟩ := hy
  have h0 : ¬ (0 < s 0 ∨ t 0 < 0) := fun hc => by
    have := hp 0 hc
    simp [translate, y, Equiv.swap_apply_of_ne_of_ne] at this
  have h2 : ¬ (2 < s 0 ∨ t 0 < 2) := fun hc => by
    have := hp 2 hc
    simp [translate, y] at this
  have k0 : ¬ (0 < t 2 ∨ s 2 < 0) := fun hc => by
    have := hl 0 hc
    simp [translate, y, Equiv.swap_apply_of_ne_of_ne] at this
  have k2 : ¬ (2 < t 2 ∨ s 2 < 2) := fun hc => by
    have := hl 2 hc
    simp [translate, y] at this
  have hz : z ∈ richardson s t := by
    refine ⟨?_, ?_⟩
    · intro i hi
      exfalso
      have := i.isLt
      simp only [Fin.lt_def, not_or, not_lt] at h0 h2 hi
      simp at h0 h2
      omega
    · intro i hi
      exfalso
      have := i.isLt
      simp only [Fin.lt_def, not_or, not_lt] at k0 k2 hi
      simp at k0 k2
      omega
  rw [← hst] at hz
  obtain ⟨x, ⟨hxp, -⟩, hx⟩ := hz
  have e := congrArg (fun f : Flag => f.p 1) hx
  simp [translate, z] at e
  have := hxp 2 (Or.inr (by simp [cyc]))
  rw [this] at e
  simp at e
