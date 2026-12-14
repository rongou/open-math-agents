import OMAStatements.S_mo_410359

open CategoryTheory ConcreteCategory OMA.S_mo_410359
open scoped MonoidalCategory

private abbrev W := ofTypeMonad (Writer (Multiplicative ℕ))
private def pack {A : Type} (a : A) (n : ℕ) := (a, Multiplicative.ofAdd n)

private def lax : (W : Type ⥤ Type).LaxMonoidal where
  ε := ↾fun _ => pack PUnit.unit 0
  μ X Y := ↾fun p => pack (p.1.1, p.2.1) (p.1.2.toAdd + p.2.2.toAdd)
  μ_natural_left _ _ := rfl
  μ_natural_right _ _ := rfl
  associativity X Y Z := by
    apply hom_ext
    rintro ⟨⟨⟨x,a⟩,⟨y,b⟩⟩,⟨z,c⟩⟩
    change pack (x,(y,z)) ((a.toAdd+b.toAdd)+c.toAdd) = pack (x,(y,z)) (a.toAdd+(b.toAdd+c.toAdd))
    congr 1
    omega
  left_unitality X := by
    apply hom_ext
    rintro ⟨_,x,a⟩
    change pack x a.toAdd = pack x (0+a.toAdd)
    congr 1
    omega
  right_unitality X := by
    apply hom_ext
    rintro ⟨⟨x,a⟩,_⟩
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_410359.main := by
  constructor
  · exact ⟨fun _ => ↾fun _ => PUnit.unit, fun _ => ↾fun x => (x,x),
      fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  refine ⟨W, lax, ?_⟩
  letI := lax
  refine ⟨⟨rfl, fun _ _ => rfl⟩, ⟨rfl, ?_⟩, ?_⟩
  · intro X Y
    apply hom_ext
    rintro ⟨⟨⟨x,a⟩,b⟩,⟨⟨y,c⟩,d⟩⟩
    change pack (x,y) ((b.toAdd+d.toAdd)+(a.toAdd+c.toAdd)) =
      pack (x,y) ((b.toAdd+a.toAdd)+(d.toAdd+c.toAdd))
    congr 1
    omega
  · rintro ⟨m, _, del, _, nat, _⟩
    let U := Kleisli.mk W Unit
    let t : U ⟶ U := ⟨↾fun _ => pack () 1⟩
    let q := ((del U).of ()).2.toAdd
    have h := congrArg (fun f : U ⟶ @MonoidalCategory.tensorUnit _ _ m.toMonoidalCategoryStruct =>
      ((f.of ()).2).toAdd) (nat U U t)
    change 1 + q = q at h
    omega
