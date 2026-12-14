import OMAStatements.S_mo_47622
import Mathlib
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_47622

theorem OMA.solution : type_of% @OMA.S_mo_47622.main := by
  intro P _ _
  constructor
  · intro h Y X f e he
    have hp := (h (𝟙 X) (𝟙 X) (𝟙 X) f (by simp) (by simp) (P.id_mem X) (P.id_mem X)).2
    let a := pullback.lift (𝟙 Y) f (by simp : 𝟙 Y ≫ f = f ≫ 𝟙 X)
    let b := pullback.lift a (f ≫ e) (by rw [← Category.assoc, pullback.lift_snd, Category.assoc, he] : a ≫ (pullback.snd f (𝟙 X) ≫ 𝟙 X) = (f ≫ e) ≫ f)
    let u := leftLeg (𝟙 X) (𝟙 X) f
    have bu : b ≫ u = 𝟙 Y := by dsimp only [u, leftLeg]; rw [← Category.assoc, pullback.lift_fst, pullback.lift_fst]
    have uf : u ≫ f = rightLeg (𝟙 X) (𝟙 X) f ≫ f := by
      dsimp only [u, leftLeg, rightLeg]; rw [Category.assoc, pullback.condition]; exact pullback.condition
    apply P.of_isPullback (f' := b) (f := e) _ hp
    refine IsPullback.mk' (pullback.lift_snd ..) ?_ ?_
    · intro T v w hv _; simpa [Category.assoc, bu] using congrArg (fun k => k ≫ u) hv
    · intro T c d hc
      have cf : (c ≫ u) ≫ f = d := by rw [Category.assoc, uf, ← Category.assoc, hc, Category.assoc, he, Category.comp_id]
      refine ⟨c ≫ u, ?_, cf⟩
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · simp only [Category.assoc, b, a, pullback.lift_fst_assoc, pullback.lift_fst, Category.comp_id, u, leftLeg]
        · rw [← cancel_mono (𝟙 X)]; simp only [Category.comp_id]; simp only [Category.assoc, b, a, pullback.lift_fst_assoc, pullback.lift_snd]; rw [← Category.assoc, cf]; rw [← cf, Category.assoc]; dsimp only [u,leftLeg]; rw [Category.assoc, pullback.condition]; simp
      · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, cf]; exact hc.symm
  · intro h A X Y s t e f hs ht _ _
    let a := pullback.lift (𝟙 Y) (f ≫ e) (by simp [Category.assoc, hs] : 𝟙 Y ≫ f = (f ≫ e) ≫ s)
    let b := pullback.lift a (𝟙 Y) (by rw [← Category.assoc, pullback.lift_snd, Category.assoc, ht]; simp : a ≫ (pullback.snd f s ≫ t) = 𝟙 Y ≫ f)
    exact ⟨h _ b (by rw [leftLeg, ← Category.assoc, pullback.lift_fst, pullback.lift_fst]), h _ b (pullback.lift_snd ..)⟩
