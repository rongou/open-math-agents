import OMAStatements.S_mo_439215

open OMA.S_mo_439215

theorem OMA.solution : type_of% @OMA.S_mo_439215.main := by
  intro V _ _ R s hRfin hspan himg _ _ G _ _ hex
  obtain ⟨f, hf⟩ := hex
  have key : ∀ g ∈ Subgroup.closure (Set.range s), (g : V → V) '' R = R := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact himg a
    | one =>
      have h1 : ((1 : V ≃ₗ[ℝ] V) : V → V) = id := rfl
      rw [h1, Set.image_id]
    | mul x y _ _ hx hy =>
      have h1 : ((x * y : V ≃ₗ[ℝ] V) : V → V) = x ∘ y := rfl
      rw [h1, Set.image_comp, hy, hx]
    | inv x _ hx =>
      have h1 : ((x⁻¹ : V ≃ₗ[ℝ] V) : V → V) = x.symm := rfl
      rw [h1]
      conv_lhs => rw [← hx]
      rw [Set.image_image]
      simp
  haveI : Finite R := hRfin.to_subtype
  let φ : Subgroup.closure (Set.range s) → (R → R) := fun g r =>
    ⟨g.1 r, (key g.1 g.2).subset (Set.mem_image_of_mem _ r.2)⟩
  have hinj : Function.Injective φ := by
    intro g h hgh
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.ext_on hspan
    intro v hv
    have := congrArg Subtype.val (congrFun hgh ⟨v, hv⟩)
    simpa [φ] using this
  have : Finite (Subgroup.closure (Set.range s)) := Finite.of_injective φ hinj
  have : Finite G := Finite.of_surjective f hf
  exact not_finite G
