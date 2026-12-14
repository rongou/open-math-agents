import OMAStatements.S_mo_501265
open CategoryTheory CategoryTheory.MonoidalCategory

namespace TwoExceptions

lemma u {D : Type*} [Category D] [MonoidalCategory D]
    (f g : 𝟙_ D ⟶ 𝟙_ D) : f ≫ g = g ≫ f := by
  have a : (λ_ (𝟙_ D)).inv ≫ (f ⊗ₘ g) ≫ (ρ_ (𝟙_ D)).hom = g ≫ f := by
    rw [leftUnitor_inv_comp_tensorHom_assoc]
    simp [unitors_inv_equal]
  have b : (ρ_ (𝟙_ D)).inv ≫ (f ⊗ₘ g) ≫ (λ_ (𝟙_ D)).hom = f ≫ g := by
    rw [rightUnitor_inv_comp_tensorHom_assoc]
    simp [← unitors_inv_equal]
  rw [unitors_inv_equal, ← unitors_equal] at a
  exact b.symm.trans a

abbrev T := ofTypeMonad (Except Bool : Type → Type)

def c (X : Type) (t : Bool) : T.free.obj X ⟶ T.free.obj X where
  f := ↾(fun z : Except Bool X => match z with
    | .error b => Except.error b
    | .ok _ => Except.error t)
  h := by
    ext z
    change Except Bool (Except Bool X) at z
    cases z with
    | error b => rfl
    | ok z => cases z <;> rfl

theorem i [MonoidalCategory T.Algebra] [T.free.Monoidal] : False := by
  let X := 𝟙_ (Type)
  let e := Functor.Monoidal.εIso T.free
  let f := c X false
  let g := c X true
  have h := u (e.hom ≫ f ≫ e.inv) (e.hom ≫ g ≫ e.inv)
  have H : f ≫ g = g ≫ f := by
    simpa using congrArg (fun t => e.inv ≫ t ≫ e.hom) h
  have d := congrArg (fun k => k.f (Except.ok PUnit.unit)) H
  change Except.error false = (Except.error true : Except Bool X) at d
  cases d

end TwoExceptions

theorem OMA.solution : type_of% @OMA.S_mo_501265.main := by
  let T := TwoExceptions.T
  refine ⟨Type,T.Algebra,inferInstance,inferInstance,inferInstance,inferInstance,
    T.free,T.forget,T.adj,MonadicRightAdjoint.eqv (R := T.forget),?_⟩
  rintro ⟨m,s,⟨b⟩⟩
  exact @TwoExceptions.i m b.toMonoidal
