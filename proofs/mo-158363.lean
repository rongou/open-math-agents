import OMAStatements.S_mo_158363
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Projection

theorem OMA.solution : type_of% @OMA.S_mo_158363.main := by
  intro R M _ _ _ hdual P Q hPne hproj hcompl
  have hexp : ∃ p : P, p ≠ 0 := by
    by_contra h
    push Not at h
    apply hPne
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact congrArg Subtype.val (h ⟨x, hx⟩)
  obtain ⟨p, hp0⟩ := hexp
  obtain ⟨s, hs⟩ := Module.projective_def.mp hproj
  have hsp0 : s p ≠ 0 := by
    intro h0
    have := hs p
    rw [h0, map_zero] at this
    exact hp0 this.symm
  have hex_i : ∃ i : P, s p i ≠ 0 := by
    by_contra h
    push Not at h
    apply hsp0
    ext i
    exact h i
  obtain ⟨i, hi⟩ := hex_i
  let π : M →ₗ[R] P := Submodule.projectionOnto P Q hcompl
  let f : M →ₗ[R] R := (Finsupp.lapply i).comp (s.comp π)
  have hf0 := hdual f
  have hfp : f p.1 = s p i := by
    simp only [f, LinearMap.comp_apply, Finsupp.lapply_apply, π]
    rw [Submodule.projectionOnto_apply_left hcompl p]
  rw [hf0, LinearMap.zero_apply] at hfp
  exact hi hfp.symm
