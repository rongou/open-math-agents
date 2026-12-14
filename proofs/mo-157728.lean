import OMAStatements.S_mo_157728

namespace OMA.Helper157728
open CategoryTheory

theorem key (Ω : Join Type Type) (f : (Join.right PUnit : Join Type Type) ⟶ Ω)
    (a b : (Join.left PUnit : Join Type Type) ⟶ Ω) : a = b := by
  cases Ω with
  | left W => exact (f : PEmpty).elim
  | right W => rfl

end OMA.Helper157728

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_157728.main := by
  rintro ⟨⟨c⟩⟩
  let m1 : (Join.left PEmpty : Join Type Type) ⟶ Join.left PUnit :=
    ULift.up (TypeCat.ofHom (fun x => x.elim))
  have : Mono m1 := ⟨fun {Z} g h _ => by
    cases Z with
    | left z =>
      change ULift (z ⟶ PEmpty) at g h
      change g = h
      apply ULift.ext; ext x; exact (g.down x).elim
    | right z => exact (g : PEmpty).elim⟩
  have h1 := c.isPullback m1
  have h2 := c.isPullback (𝟙 (Join.left PUnit : Join Type Type))
  have e := OMA.Helper157728.key c.Ω (c.χ (𝟙 (Join.right PUnit : Join Type Type)))
    (c.χ m1) (c.χ (𝟙 _))
  have l := h1.lift (𝟙 _) (c.χ₀ _) (by rw [e]; simpa using h2.w)
  exact ((show ULift (PUnit ⟶ PEmpty) from l).down PUnit.unit).elim
