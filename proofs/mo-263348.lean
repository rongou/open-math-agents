import OMAStatements.S_mo_263348
import Mathlib
-- Credit: @pankajarm


open CategoryTheory

universe v u w

theorem OMA.helper263348 {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
    (A : C ⥤ D) (F : Cᵒᵖ ⥤ Type v) (X : C) (e : F ≅ yoneda.obj X) :
    ∃ η : F ⟶ A.op ⋙ yoneda.obj (A.obj X), ∀ G : Dᵒᵖ ⥤ Type v,
      Function.Bijective (fun φ : yoneda.obj (A.obj X) ⟶ G => η ≫ Functor.whiskerLeft A.op φ) := by
  let μ : yoneda.obj X ⟶ A.op ⋙ yoneda.obj (A.obj X) :=
    { app := fun c => TypeCat.ofHom fun (f : c.unop ⟶ X) => A.map f
      naturality := by
        intro c c' g
        ext f
        simp [yoneda] }
  refine ⟨e.hom ≫ μ, fun G => ⟨?_, ?_⟩⟩
  · intro φ ψ hφψ
    apply yonedaEquiv.injective
    have := ConcreteCategory.congr_hom
      (NatTrans.congr_app hφψ (Opposite.op X)) (e.inv.app _ (𝟙 X))
    simpa [μ, yonedaEquiv] using this
  · intro θ
    refine ⟨yonedaEquiv.symm (θ.app (Opposite.op X) (e.inv.app _ (𝟙 X))), ?_⟩
    ext c s
    obtain ⟨f, rfl⟩ : ∃ f, e.inv.app c f = s := ⟨e.hom.app c s, by simp⟩
    have h1 := θ.naturality_apply f.op (e.inv.app _ (𝟙 X))
    have h2 := e.inv.naturality_apply f.op (𝟙 X)
    simp [μ, yonedaEquiv, yoneda] at h2 ⊢
    rw [h2]
    exact h1.symm

theorem OMA.solution : type_of% @OMA.S_mo_263348.main := by
  intro C D _ _ A F X e
  exact OMA.helper263348 A F X e
