import OMAStatements.S_mo_36576

open OMA.S_mo_36576
open CategoryTheory Simplicial Opposite

namespace OMA.P_mo_36576
open CategoryTheory Simplicial Opposite
universe u

lemma key {X Y : SSet.{u}} (p : X ⟶ Y)
    (H : ∀ (b : SimplexCategory) (y : Y.obj (op b)) (i : Fin (b.len+1)),
      Function.Bijective (restrict p (SimplexCategory.const ⦋0⦌ b i) (y := y)))
    (b : SimplexCategory) (h : ⦋0⦌ ⟶ b) (y : Y.obj (op b)) :
    Function.Bijective (restrict p h (y := y)) := by
  obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero h
  exact H b y i

end OMA.P_mo_36576

theorem OMA.solution : type_of% @OMA.S_mo_36576.main := by
  intro X Y p
  constructor
  · intro h b y i
    exact h _ y
  · intro H a b f y
    have K := OMA.P_mo_36576.key p H
    let g : SimplexCategory.mk 0 ⟶ a := SimplexCategory.const (SimplexCategory.mk 0) a 0
    have hY : ∀ y' : Y.obj (Opposite.op b),
        Y.map (g ≫ f).op y' = Y.map g.op (Y.map f.op y') := by
      intro y'
      rw [CategoryTheory.op_comp, CategoryTheory.FunctorToTypes.map_comp_apply]
    have hX : ∀ x' : X.obj (Opposite.op b),
        X.map (g ≫ f).op x' = X.map g.op (X.map f.op x') := by
      intro x'
      rw [CategoryTheory.op_comp, CategoryTheory.FunctorToTypes.map_comp_apply]
    constructor
    · intro x1 x2 hx
      have h1 := congrArg Subtype.val hx
      simp only [restrict] at h1
      apply (K b (g ≫ f) y).1
      apply Subtype.ext
      simp only [restrict]
      rw [hX, hX, h1]
    · intro z
      obtain ⟨x, hx⟩ := (K b (g ≫ f) y).2 ⟨X.map g.op z.val, by
        rw [hY, p.naturality_apply, z.property]⟩
      refine ⟨x, ?_⟩
      apply (K a g (Y.map f.op y)).1
      apply Subtype.ext
      have h1 := congrArg Subtype.val hx
      simp only [restrict] at h1 ⊢
      rw [← hX, h1]
