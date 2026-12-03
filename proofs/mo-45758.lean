import OMAStatements.S_mo_45758
import Mathlib
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_45758

theorem OMA.solution : type_of% @OMA.S_mo_45758.main := by
  intro X Y f S
  let h := prod.map f f
  let A := pullback S.endpoints h
  let e : A ⟶ X ⨯ X := pullback.snd _ _
  letI := S.closed
  have he : IsClosedImmersion e := by dsimp [e]; infer_instance
  have iffRel (T : Scheme.{0}) (a b : T ⟶ X) : (∃ u : T ⟶ A, u ≫ e = prod.lift a b) ↔ ∃ v : T ⟶ S.arrows, v ≫ S.endpoints = prod.lift (a ≫ f) (b ≫ f) := by
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u ≫ pullback.fst _ _, ?_⟩
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      change (u ≫ e) ≫ h = _
      rw [hu]; simp [h]
    · rintro ⟨v, hv⟩
      have eqn : v ≫ S.endpoints = prod.lift a b ≫ h := by simpa [h] using hv
      exact ⟨pullback.lift v (prod.lift a b) eqn, pullback.lift_snd _ _ _⟩
  let R : Rel X := ⟨A,e,he,fun T => ⟨fun a => (iffRel T a a).2 ((S.laws T).refl _), fun {a b} p => (iffRel T b a).2 ((S.laws T).symm ((iffRel T a b).1 p)), fun {a b c} p q => (iffRel T a c).2 ((S.laws T).trans ((iffRel T a b).1 p) ((iffRel T b c).1 q))⟩⟩
  refine ⟨R, fun T a b => (iffRel T a b).1, ?_⟩
  intro Z Q g hg T a b hab
  apply (iffRel T _ _).2
  simpa only [Category.assoc] using hg T a b hab
