import OMAStatements.S_mo_181934
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181934.main := by
  intro X Y _ _ _ _ T D h E
  constructor
  · intro L hL
    refine ⟨(L + E).comp D, ?_, ?_⟩
    · intro v
      have hz : T (v - D (T v)) = 0 := by rw [map_sub, h, sub_self]
      have hh := hL _ hz
      simp only [map_sub] at hh
      change L (D (T v)) + E (D (T v)) = L v + E v
      linarith
    · intro N hn
      ext ψ
      have hh := hn (D ψ)
      rw [h] at hh
      exact hh
  · intro N
    refine ⟨N.comp T - E, ?_, ?_⟩
    · intro v hv
      change N (T v) - E v = -E v
      rw [hv, map_zero, zero_sub]
    · intro ψ
      change N (T (D ψ)) - E (D ψ) + E (D ψ) = N ψ
      rw [h, sub_add_cancel]
