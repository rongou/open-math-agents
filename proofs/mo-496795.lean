import OMAStatements.S_mo_496795
import Mathlib
open CategoryTheory Simplicial MonoidalCategory MonoidalClosed

-- F m = the m-simplices of the mapping object that come from a map Δ[n] ⊗ Δ[m] ⟶ X; closed under
-- the simplicial operators by whiskering.
theorem OMA.solution : type_of% @OMA.S_mo_496795.main := by
  intro X n k
  let D := SSet.stdSimplex.obj (SimplexCategory.mk n)
  let i : (SSet.horn n k).toSSet ⟶ D := (SSet.horn n k).ι
  refine ⟨{ obj := fun m => {x | ∃ f : D ⊗ SSet.stdSimplex.obj m.unop ⟶ X,
    SSet.yonedaEquiv (curry (i ▷ SSet.stdSimplex.obj m.unop ≫ f)) = x}
            map := fun {a b} α x ⟨f, hf⟩ => ⟨D ◁ SSet.stdSimplex.map α.unop ≫ f, ?_⟩ },
    fun m h => ⟨fun ⟨f, hf⟩ => ⟨f, curry_injective (SSet.yonedaEquiv.injective hf)⟩,
      fun ⟨f, e⟩ => ⟨f, by rw [e]⟩⟩⟩
  subst hf
  change SSet.yonedaEquiv (curry (i ▷ SSet.stdSimplex.obj b.unop ≫
    (D ◁ SSet.stdSimplex.map α.unop ≫ f))) =
    SSet.yonedaEquiv (SSet.stdSimplex.map α.unop ≫ curry (i ▷ SSet.stdSimplex.obj a.unop ≫ f))
  refine congrArg _ (uncurry_injective ?_)
  simp only [uncurry_natural_left, uncurry_curry]
  rw [← Category.assoc, ← whisker_exchange, Category.assoc]
