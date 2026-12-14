import OMAStatements.S_mo_297753
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_297753.main := by
  intro X Y Z f g hs hsurj h
  letI := hs
  letI := hsurj
  haveI : EffectiveEpi f := by infer_instance
  have hg : ∀ {T : Scheme} (a b : T ⟶ X), a ≫ f = b ≫ f → a ≫ g = b ≫ g := by
    intro T a b hab
    simpa only [← Category.assoc, pullback.lift_fst, pullback.lift_snd] using
      congrArg (fun k => pullback.lift a b hab ≫ k) h
  refine ⟨EffectiveEpi.desc f g hg, EffectiveEpi.fac f g hg, ?_⟩
  intro k hk
  exact (EffectiveEpi.uniq f g hg k hk)
