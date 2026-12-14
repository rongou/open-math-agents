import OMAStatements.S_mo_44771
import Mathlib

open CategoryTheory CategoryTheory.Limits

universe v u

private noncomputable def kerDesc {C : Type u} [Category.{v} C] [Abelian C]
    {M N A : C} (f : M ⟶ A) (g : N ⟶ A) :
    IsLimit (KernelFork.ofι (biprod.lift (pullback.fst f g) (-pullback.snd f g))
      (by simp [pullback.condition]) : KernelFork (biprod.desc f g)) :=
  KernelFork.IsLimit.ofι _ _
    (fun k hk => pullback.lift (k ≫ biprod.fst) (-(k ≫ biprod.snd)) (by
      have h2 : k ≫ biprod.desc f g = k ≫ biprod.fst ≫ f + k ≫ biprod.snd ≫ g := by
        rw [← Preadditive.comp_add]; congr 1; ext <;> simp
      rw [hk] at h2
      simp only [Preadditive.neg_comp, Category.assoc]
      rw [eq_neg_iff_add_eq_zero]; exact h2.symm))
    (fun k hk => by
      ext <;> simp [Category.assoc, Preadditive.comp_neg, pullback.lift_fst, pullback.lift_snd])
    (fun k hk m hm => by
      apply pullback.hom_ext
      · erw [pullback.lift_fst]; rw [← hm]; simp
      · erw [pullback.lift_snd]; rw [← hm]; simp)

theorem OMA.solution : type_of% @OMA.S_mo_44771.main := by
  intro C _ _ M N A f g _ _
  set p := factorThruImage (biprod.desc f g) with hp
  have sq : CommSq (pullback.fst f g) (pullback.snd f g) (biprod.inl ≫ p) (biprod.inr ≫ p) :=
    ⟨by rw [← cancel_mono (image.ι (biprod.desc f g))]; simp [hp, pullback.condition]⟩
  have e : biprod.desc (biprod.inl ≫ p) (biprod.inr ≫ p) = p := by ext <;> simp
  have hfg : biprod.desc (biprod.inl ≫ p) (biprod.inr ≫ p) ≫ image.ι (biprod.desc f g) =
      biprod.desc f g := by ext <;> simp [hp]
  have hz : (KernelFork.ofι (biprod.lift (pullback.fst f g) (-pullback.snd f g))
      (by simp [pullback.condition]) : KernelFork (biprod.desc f g)).ι ≫
      biprod.desc (biprod.inl ≫ p) (biprod.inr ≫ p) = 0 := by
    rw [← cancel_mono (image.ι (biprod.desc f g)), Category.assoc, hfg]
    simp [pullback.condition]
  have hk := isKernelOfComp _ _ (kerDesc f g) hz hfg
  have : Epi (biprod.desc (biprod.inl ≫ p) (biprod.inr ≫ p)) := by rw [e]; infer_instance
  have hc := Abelian.epiIsCokernelOfKernel _ hk
  exact ⟨sq, ⟨sq.isColimitEquivIsColimitCokernelCofork.symm hc⟩⟩

