import OMAStatements.S_mo_449731

open OMA.S_mo_449731

namespace OMA.P_mo_449731

open CategoryTheory

abbrev B0 : Cat.{0, 0} := Cat.of (Codiscrete Unit)

def P : Codiscrete Bool ⥤ B0 where
  obj _ := ⟨()⟩
  map _ := ⟨⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev X0 : BasedCategory.{0, 0} B0 := BasedCategory.ofFunctor P

lemma homLift {R S : B0} {a b : Codiscrete Bool} (f : R ⟶ S) (φ : a ⟶ b) :
    P.IsHomLift f φ :=
  IsHomLift.of_fac P f φ rfl rfl rfl

lemma sc {R S : B0} {a b : Codiscrete Bool} (f : R ⟶ S) (φ : a ⟶ b) :
    P.IsStronglyCartesian f φ := by
  have := homLift f φ
  have : IsIso φ := (Codiscrete.iso a b).isIso_hom
  exact Functor.IsStronglyCartesian.of_isIso P f φ

end OMA.P_mo_449731

open CategoryTheory OMA.P_mo_449731 in
theorem OMA.solution : type_of% @OMA.S_mo_449731.main := by
  refine ⟨B0, X0, X0, fun a b f => ⟨a, 𝟙 a, sc _ _⟩,
    fun a b f => ⟨(Codiscrete.mk (!a.as)), (Codiscrete.iso (Codiscrete.mk (!a.as)) a).hom,
      sc _ _⟩, CategoryTheory.BasedFunctor.id X0, ?_, ?_, ?_, ⟨⟨false⟩, ⟨()⟩, ⟨⟩, ?_⟩⟩
  · exact CategoryTheory.Functor.IsFibered.of_exists_isStronglyCartesian
      (fun a R f => ⟨a, 𝟙 a, sc _ _⟩)
  · exact CategoryTheory.Functor.IsFibered.of_exists_isStronglyCartesian
      (fun a R f => ⟨a, 𝟙 a, sc _ _⟩)
  · intro a a' b b' f g _
    have := sc f g
    exact CategoryTheory.Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian P f g
  · intro h
    have h2 := congrArg (fun A => A.left.as) h
    exact absurd h2 (by decide)
