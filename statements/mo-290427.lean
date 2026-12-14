import Mathlib

namespace OMA.S_mo_290427

open CategoryTheory Opposite

/-- The underlying quiver of a simplicial set `X`, whose vertices are 0-simplices
and whose arrows from `x` to `y` are 1-simplices with `d₁ e = x` and `d₀ e = y`. -/
def SSetQuiver (X : SSet.{0}) : Type :=
  X.obj (op (SimplexCategory.mk 0))

instance (X : SSet.{0}) : Quiver (SSetQuiver X) where
  Hom x y :=
    { e : X.obj (op (SimplexCategory.mk 1)) //
      X.map (SimplexCategory.δ 1).op e = x ∧ X.map (SimplexCategory.δ 0).op e = y }

/-- The homotopy relation on paths in the 1-skeleton of a simplicial set `X`,
identifying degenerate 1-simplices with identity paths and `d₂ σ ≫ d₀ σ` with `d₁ σ`
for every 2-simplex `σ`. -/
inductive SSetHomRel (X : SSet.{0}) : HomRel (Paths (SSetQuiver X))
  | deg (x : SSetQuiver X) :
      SSetHomRel X
        (Quiver.Hom.toPath (V := SSetQuiver X) ⟨X.map (SimplexCategory.σ 0).op x, by
          constructor
          · change (X.map (SimplexCategory.σ 0).op ≫ X.map (SimplexCategory.δ 1).op) x = x
            rw [← Functor.map_comp, ← op_comp]
            have h : SimplexCategory.δ (n := 0) 1 ≫ SimplexCategory.σ (n := 0) 0 = 𝟙 _ := by
              ext i; fin_cases i; rfl
            rw [h]; simp; rfl
          · change (X.map (SimplexCategory.σ 0).op ≫ X.map (SimplexCategory.δ 0).op) x = x
            rw [← Functor.map_comp, ← op_comp]
            have h : SimplexCategory.δ (n := 0) 0 ≫ SimplexCategory.σ (n := 0) 0 = 𝟙 _ := by
              ext i; fin_cases i; rfl
            rw [h]; simp; rfl⟩)
        (𝟙 (show Paths (SSetQuiver X) from x))
  | comp (σ : X.obj (op (SimplexCategory.mk 2))) :
      SSetHomRel X
        (Quiver.Hom.toPath (V := SSetQuiver X) ⟨X.map (SimplexCategory.δ 2).op σ, by
          constructor
          · change (X.map (SimplexCategory.δ 2).op ≫ X.map (SimplexCategory.δ 1).op) σ =
              (X.map (SimplexCategory.δ 1).op ≫ X.map (SimplexCategory.δ 1).op) σ
            rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
            have h : SimplexCategory.δ (n := 0) 1 ≫ SimplexCategory.δ (n := 1) 2 =
                SimplexCategory.δ (n := 0) 1 ≫ SimplexCategory.δ (n := 1) 1 := by
              ext i; fin_cases i; rfl
            rw [h]
          · rfl⟩ ≫
         Quiver.Hom.toPath (V := SSetQuiver X) ⟨X.map (SimplexCategory.δ 0).op σ, by
          constructor
          · change (X.map (SimplexCategory.δ 0).op ≫ X.map (SimplexCategory.δ 1).op) σ =
              (X.map (SimplexCategory.δ 2).op ≫ X.map (SimplexCategory.δ 0).op) σ
            rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
            have h : SimplexCategory.δ (n := 0) 1 ≫ SimplexCategory.δ (n := 1) 0 =
                SimplexCategory.δ (n := 0) 0 ≫ SimplexCategory.δ (n := 1) 2 := by
              ext i; fin_cases i; rfl
            rw [h]
          · change (X.map (SimplexCategory.δ 0).op ≫ X.map (SimplexCategory.δ 0).op) σ =
              (X.map (SimplexCategory.δ 1).op ≫ X.map (SimplexCategory.δ 0).op) σ
            rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
            have h : SimplexCategory.δ (n := 0) 0 ≫ SimplexCategory.δ (n := 1) 0 =
                SimplexCategory.δ (n := 0) 0 ≫ SimplexCategory.δ (n := 1) 1 := by
              ext i; fin_cases i; rfl
            rw [h]⟩)
        (Quiver.Hom.toPath (V := SSetQuiver X) ⟨X.map (SimplexCategory.δ 1).op σ, rfl, rfl⟩)

/-- The fundamental (homotopy) category of a simplicial set `X`. -/
abbrev FundamentalCategory (X : SSet.{0}) : Type :=
  CategoryTheory.Quotient (SSetHomRel X)

/-- Every small category `C` is equivalent to the fundamental category of its nerve `nerve C`. -/
theorem main :
    ∀ (C : Type) [SmallCategory C],
      Nonempty (FundamentalCategory (nerve C) ≌ C) := by
  sorry

end OMA.S_mo_290427
