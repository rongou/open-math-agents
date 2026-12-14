import OMAStatements.S_mo_513430
import Mathlib
open CategoryTheory CategoryTheory.Limits
theorem OMA.solution : type_of% @OMA.S_mo_513430.main := by
  intro D _ _ U _ hs R A B C a b p h hc j _ hf
  obtain ⟨hc⟩ := hc
  let i := pullback.fst p j
  let q := pullback.snd p j
  have sq : i ≫ p = q ≫ j := pullback.condition
  have ev {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) (x : U.obj X) : U.map (f ≫ g) x = U.map g (U.map f x) := by simp
  have s (z : U.obj (pullback p j)) : U.map p (U.map i z) = U.map j (U.map q z) := by rw [← ev, sq, ev]
  haveI : Mono q := ⟨by
    intro X f g e
    apply pullback.hom_ext _ e
    apply U.map_injective
    apply ConcreteCategory.hom_ext
    intro x
    rw [ev, ev]
    apply hf (U.map q (U.map g x)) _ _
    · calc
        _ = U.map j (U.map q (U.map f x)) := s _
        _ = U.map j (U.map (f ≫ q) x) := by rw [ev]
        _ = U.map j (U.map (g ≫ q) x) := by rw [e]
        _ = _ := by rw [ev]
    · exact s _ ⟩
  have ep : IsRegularEpi p := ⟨⟨{W := R, left := a, right := b, w := h, isColimit := hc}⟩⟩
  haveI : IsRegularEpi q := hs i q p j (IsPullback.of_hasPullback p j) ep
  haveI : IsIso q := isIso_of_mono_of_strongEpi q
  exact ⟨inv q ≫ i, by rw [Category.assoc, sq, IsIso.inv_hom_id_assoc]⟩
