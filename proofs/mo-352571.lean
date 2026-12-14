import OMAStatements.S_mo_352571
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Algebra.Module.Submodule.Map

open OMA.S_mo_352571

theorem OMA.solution : type_of% @OMA.S_mo_352571.main := by
  intro R M N _ _ _ _ _ r φ α
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · simp only [divFiltration, Ordinal.limitRecOn_zero]
    exact le_top
  · intro a ih
    simp only [divFiltration, Ordinal.limitRecOn_add_one] at ih ⊢
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨m, hm, rfl⟩ := hx
    refine ⟨φ m, ih ⟨m, hm, rfl⟩, ?_⟩
    simp only [mulBy, LinearMap.coe_mk, AddHom.coe_mk, map_smul]
  · intro l hl ih
    simp only [divFiltration, Ordinal.limitRecOn_limit _ _ _ _ hl]
    refine le_iInf fun b => ?_
    rintro y ⟨x, hx, rfl⟩
    have hxb : x ∈ divFiltration R M r b.1 := SetLike.le_def.mp (iInf_le _ b) hx
    exact ih b.1 b.2 ⟨x, hxb, rfl⟩
