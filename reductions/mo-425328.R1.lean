import OMAStatements.S_mo_425328

namespace OMA.R_mo_425328_R1

open OMA.S_mo_425328

-- Credit: @bigdegenenergy.

/-- The walking arrow is thin, but its funny tensor square has two distinct
arrows from the lower corner to the upper corner. The Bool labels and the
forward and reverse hom conditions specify the walking arrow. -/
def H1 : Prop :=
  ∃ (A : SmallCat) (e : A.Obj ≃ Bool),
    (∀ x y : A.Obj, Subsingleton (A.Hom x y)) ∧
    Nonempty (A.Hom (e.symm false) (e.symm true)) ∧
    IsEmpty (A.Hom (e.symm true) (e.symm false)) ∧
    ∃ f g : (funnyProd A A).Hom
      (e.symm false, e.symm false) (e.symm true, e.symm true), f ≠ g

/-- Construct the two monoidal biclosed structures, including their adjunctions. -/
def H2 : Prop :=
  ∃ (M_cart M_funny : MonoidalBiclosedCat),
    (∀ A B, M_cart.tensor A B = cartProd A B) ∧
    (∀ A B, M_funny.tensor A B = funnyProd A B)

/-- Every monoidal biclosed structure has terminal unit. -/
def H3 : Prop :=
  ∀ M : MonoidalBiclosedCat, Nonempty (CatIso M.unit terminalCat)

/-- With the unit identified as terminal and the two models supplied,
classify the structure up to strong monoidal isomorphism over the identity. -/
def H4 : Prop :=
  ∀ (M_cart M_funny : MonoidalBiclosedCat),
    (∀ A B, M_cart.tensor A B = cartProd A B) →
    (∀ A B, M_funny.tensor A B = funnyProd A B) →
    ∀ M : MonoidalBiclosedCat, Nonempty (CatIso M.unit terminalCat) →
      Nonempty (StrongMonoidalIsoId M M_cart) ∨ Nonempty (StrongMonoidalIsoId M M_funny)

private theorem hom_subsingleton_of_iso {A B : SmallCat} (i : CatIso A B)
    (h : ∀ x y : A.Obj, Subsingleton (A.Hom x y)) (x y : B.Obj) :
    Subsingleton (B.Hom x y) := by
  constructor
  intro f g
  have he : i.invFun.map f = i.invFun.map g := (h _ _).elim _ _
  have hc : (CatFunctor.comp i.invFun i.toFun).map f =
      (CatFunctor.comp i.invFun i.toFun).map g :=
    congrArg (fun k => i.toFun.map k) he
  exact (congrArg (fun F : CatFunctor B B => F.map f = F.map g) i.right_inv).mp hc

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_425328.main := by
  intro square models unit_terminal classify
  obtain ⟨A, e, thin, _, _, f, g, distinct⟩ := square
  obtain ⟨M_cart, M_funny, hcart, hfunny⟩ := models
  refine ⟨M_cart, M_funny, hcart, hfunny, ⟨?_⟩, ?_⟩
  · intro i
    have squareIso := i.tensorIso A A
    rw [hcart A A, hfunny A A] at squareIso
    have prodThin (p q : (cartProd A A).Obj) : Subsingleton ((cartProd A A).Hom p q) :=
      ⟨fun u v => Prod.ext ((thin p.1 q.1).elim u.1 v.1) ((thin p.2 q.2).elim u.2 v.2)⟩
    exact distinct ((hom_subsingleton_of_iso squareIso prodThin _ _).elim f g)
  · intro M
    exact ⟨unit_terminal M, classify M_cart M_funny hcart hfunny M (unit_terminal M)⟩

end OMA.R_mo_425328_R1
