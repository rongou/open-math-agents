import OMAStatements.S_mo_117083
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_117083.main := by
  intro X H _ _ _ eval k hev hk f V A
  have hmem : ∀ x, k (f x) ∈ V := fun x =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩)
  refine ⟨?_, ?_, ⟨fun x => ⟨k (f x), hmem x⟩, fun x => rfl, ?_, ?_, ?_⟩⟩
  · -- injectivity
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro h hA
    have h0 : ∀ x, inner ℝ (k (f x)) (h : H) = 0 := by
      intro x
      have := congrFun hA x
      simp only [A, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      rw [← hev]; exact this
    have horth : (h : H) ∈ (Submodule.span ℝ (Set.range (k ∘ f)))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction (p := fun u _ => inner ℝ u (h : H) = 0) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨x, rfl⟩; exact h0 x
      · simp
      · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
      · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
    have horth' : (h : H) ∈ Vᗮ := by
      rw [Submodule.orthogonal_closure]; exact horth
    have := Submodule.inner_right_of_mem_orthogonal h.2 horth'
    ext
    simpa [inner_self_eq_zero] using this
  · exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  · intro x y
    simp only [A, LinearMap.coe_mk, AddHom.coe_mk]
    exact hk (f x) (f y)
  · intro h x
    simp only [A, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hev]; rfl
  · intro x
    have : (fun h : V => A h x) = fun h : V => inner ℝ (k (f x)) (h : H) := by
      funext h; simp only [A, LinearMap.coe_mk, AddHom.coe_mk]; rw [hev]
    rw [this]
    exact continuous_const.inner continuous_subtype_val
