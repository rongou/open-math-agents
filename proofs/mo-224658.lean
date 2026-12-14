import OMAStatements.S_mo_224658

open OMA.S_mo_224658
open CategoryTheory

namespace OMA.P_mo_224658
end OMA.P_mo_224658

theorem OMA.solution : type_of% @OMA.S_mo_224658.main := by
  intro C D _ _ R f g e
  refine ⟨fun a => (e ≪≫ R.mapIso (a : g ≅ g) ≪≫ e.symm : f ≅ f), fun a => ⟨?_, ?_⟩, ?_, ?_⟩
  · change (e.hom ≫ R.map (a : g ≅ g).hom ≫ e.inv) ≫ e.hom = e.hom ≫ R.map (a : g ≅ g).hom
    simp
  · intro b hb
    change b.hom ≫ e.hom = e.hom ≫ R.map (a : g ≅ g).hom at hb
    apply Iso.ext
    change b.hom = e.hom ≫ R.map (a : g ≅ g).hom ≫ e.inv
    rw [← Category.assoc, ← hb]
    simp
  · apply Iso.ext
    change e.hom ≫ R.map (𝟙 g) ≫ e.inv = 𝟙 f
    simp
  · intro a b
    apply Iso.ext
    change e.hom ≫ R.map ((a : g ≅ g).hom ≫ (b : g ≅ g).hom) ≫ e.inv =
      (e.hom ≫ R.map (a : g ≅ g).hom ≫ e.inv) ≫ (e.hom ≫ R.map (b : g ≅ g).hom ≫ e.inv)
    simp
