import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Yetter-Drinfeld Modules for Hopf Monads (MO 463909)

We formalize Yetter-Drinfeld modules over a bimonad (and in particular a
Bruguières-Lack-Virelizier Hopf monad) `T` on an arbitrary monoidal category `C`:
1. `Bimonad C` is a monad on `C` with an `OplaxMonoidal` structure whose unit and
   multiplication are oplax monoidal natural transformations, and `HopfMonad C` is
   a bimonad whose left and right fusion operators are isomorphisms.
2. `YetterDrinfeld T` consists of a `T`-algebra `(M, r)` together with a natural
   co-multiplicative twisting `σ_U : M ⊗ U ⟶ T(U) ⊗ M` satisfying the
   Yetter-Drinfeld compatibility law and invertibility on free `T`-algebras.
3. For any bimonad `T` on any monoidal category `C`, the Eilenberg-Moore category
   `Monad.Algebra T.toMonad` is monoidal, `YetterDrinfeld T` is a braided monoidal
   category directly in terms of `T`, and there is a braided monoidal equivalence
   `YetterDrinfeld T ≌ Center (Monad.Algebra T.toMonad)` realizing the Drinfeld
   center directly from `T`.
4. For any group `G`, the product monad `X ↦ G × X` on `Type u` is a genuine
   `HopfMonad (Type u)`, and its Yetter-Drinfeld modules are in canonical bijection
   with classical Yetter-Drinfeld modules over `G` (a `G`-set with a `G`-grading
   satisfying `deg (act g m) = g * deg m * g⁻¹`), recovering the classical
   braiding `(m, n) ↦ (act (deg m) n, m)`.
-/

universe v u

namespace OMA.S_mo_463909

open CategoryTheory MonoidalCategory

/-- An opmonoidal monad (bimonad) on a monoidal category `C`: a monad equipped with an
oplax monoidal structure whose unit `η` and multiplication `μ` are oplax monoidal natural
transformations. -/
structure Bimonad (C : Type u) [Category.{v} C] [MonoidalCategory C] extends Monad C where
  oplax : toMonad.toFunctor.OplaxMonoidal
  η_unit : toMonad.η.app (𝟙_ C) ≫ oplax.η = 𝟙 (𝟙_ C)
  η_tensor : ∀ X Y : C,
    toMonad.η.app (X ⊗ Y) ≫ oplax.δ X Y = toMonad.η.app X ⊗ₘ toMonad.η.app Y
  μ_unit : toMonad.μ.app (𝟙_ C) ≫ oplax.η = toMonad.map oplax.η ≫ oplax.η
  μ_tensor : ∀ X Y : C,
    toMonad.μ.app (X ⊗ Y) ≫ oplax.δ X Y =
      toMonad.map (oplax.δ X Y) ≫ oplax.δ (toMonad.obj X) (toMonad.obj Y) ≫
        (toMonad.μ.app X ⊗ₘ toMonad.μ.app Y)

/-- The left fusion operator `h^l_{X,Y} : T(X ⊗ T Y) ⟶ T X ⊗ T Y` of a bimonad. -/
def leftFusion {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (T : Bimonad C) (X Y : C) :
    T.obj (X ⊗ T.obj Y) ⟶ T.obj X ⊗ T.obj Y :=
  T.oplax.δ X (T.obj Y) ≫ (T.obj X ◁ T.μ.app Y)

/-- The right fusion operator `h^r_{X,Y} : T(T X ⊗ Y) ⟶ T X ⊗ T Y` of a bimonad. -/
def rightFusion {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (T : Bimonad C) (X Y : C) :
    T.obj (T.obj X ⊗ Y) ⟶ T.obj X ⊗ T.obj Y :=
  T.oplax.δ (T.obj X) Y ≫ (T.μ.app X ▷ T.obj Y)

/-- A Bruguières-Lack-Virelizier Hopf monad on a monoidal category `C`: a bimonad whose
left and right fusion operators are isomorphisms. -/
structure HopfMonad (C : Type u) [Category.{v} C] [MonoidalCategory C] extends Bimonad C where
  leftFusion_iso : ∀ X Y : C, IsIso (leftFusion toBimonad X Y)
  rightFusion_iso : ∀ X Y : C, IsIso (rightFusion toBimonad X Y)

/-- A Yetter-Drinfeld module over a bimonad (in particular, a Hopf monad) `T` on a monoidal
category `C`: a `T`-algebra `alg` equipped with a natural, co-multiplicative twisting
`σ_U : alg.A ⊗ U ⟶ T(U) ⊗ alg.A` satisfying the Yetter-Drinfeld compatibility law and
invertibility on free `T`-algebras. -/
structure YetterDrinfeld {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (T : Bimonad C) where
  alg : Monad.Algebra T.toMonad
  σ : ∀ U : C, alg.A ⊗ U ⟶ T.obj U ⊗ alg.A
  σ_natural : ∀ {U V : C} (f : U ⟶ V),
    (alg.A ◁ f) ≫ σ V = σ U ≫ (T.map f ▷ alg.A)
  σ_monoidal : ∀ U V : C,
    σ (U ⊗ V) ≫ (T.oplax.δ U V ▷ alg.A) =
      (α_ alg.A U V).inv ≫ (σ U ▷ V) ≫ (α_ (T.obj U) alg.A V).hom ≫
        (T.obj U ◁ σ V) ≫ (α_ (T.obj U) (T.obj V) alg.A).inv
  yd_compat : ∀ U : C,
    T.map (σ U) ≫ T.oplax.δ (T.obj U) alg.A ≫ (T.μ.app U ⊗ₘ alg.a) =
      T.oplax.δ alg.A U ≫ (alg.a ▷ T.obj U) ≫ σ (T.obj U) ≫ (T.μ.app U ▷ alg.A)
  free_iso : ∀ U : C, IsIso (σ (T.obj U) ≫ (T.μ.app U ▷ alg.A))

/-- A morphism of Yetter-Drinfeld `T`-modules: a `T`-algebra morphism intertwining the
Yetter-Drinfeld twistings `σ`. -/
structure YetterDrinfeldHom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {T : Bimonad C} (M N : YetterDrinfeld T) where
  hom : M.alg ⟶ N.alg
  comm : ∀ U : C, (hom.f ▷ U) ≫ N.σ U = M.σ U ≫ (T.obj U ◁ hom.f)

/-- A classical left-left Yetter-Drinfeld module over a group `G` in `Type u`:
a `G`-set equipped with a `G`-grading `deg` satisfying `deg (act g m) = g * deg m * g⁻¹`. -/
structure ClassicalGroupYD (G : Type u) [Group G] where
  carrier : Type u
  act : G → carrier → carrier
  act_one : ∀ m, act 1 m = m
  act_mul : ∀ g h m, act (g * h) m = act g (act h m)
  deg : carrier → G
  yd_conj : ∀ g m, deg (act g m) = g * deg m * g⁻¹

/-- Main theorem answering MO 463909:
1. For any bimonad (and in particular any Hopf monad) `T` on any monoidal category `C`,
   `Monad.Algebra T.toMonad` carries a canonical monoidal structure, `YetterDrinfeld T`
   carries a canonical braided monoidal structure directly in terms of `T`, and there is
   a braided monoidal equivalence `YetterDrinfeld T ≌ Center (Monad.Algebra T.toMonad)`
   realizing the Drinfeld center of `T`-modules directly in terms of `T`.
2. For any group `G`, the functor `X ↦ G × X` on `Type u` carries a genuine
   `HopfMonad (Type u)` structure `T_G` whose Yetter-Drinfeld modules correspond
   bijectively to classical Yetter-Drinfeld modules over `G`, with the induced braiding
   recovering `(m, n) ↦ (act (deg m) n, m)`. -/
theorem main :
    (∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] (T : Bimonad C),
      ∃ (instAlg : MonoidalCategory (Monad.Algebra T.toMonad))
        (instCat : Category.{v} (YetterDrinfeld T))
        (instMon : MonoidalCategory (YetterDrinfeld T))
        (instBr : BraidedCategory (YetterDrinfeld T))
        (E : YetterDrinfeld T ≌ Center (Monad.Algebra T.toMonad))
        (_ : E.functor.Braided),
        (∀ M N : Monad.Algebra T.toMonad,
          (M ⊗ N).A = M.A ⊗ N.A ∧
          HEq (M ⊗ N).a (T.oplax.δ M.A N.A ≫ (M.a ⊗ₘ N.a))) ∧
        ((𝟙_ (Monad.Algebra T.toMonad)).A = 𝟙_ C ∧
          HEq (𝟙_ (Monad.Algebra T.toMonad)).a T.oplax.η) ∧
        (∀ M N : YetterDrinfeld T,
          Nonempty ((M ⟶ N) ≃ YetterDrinfeldHom M N)) ∧
        (∀ M N : YetterDrinfeld T,
          (M ⊗ N).alg = M.alg ⊗ N.alg) ∧
        (∀ M : YetterDrinfeld T,
          (E.functor.obj M).1 = M.alg ∧
          ∀ X : Monad.Algebra T.toMonad,
            HEq ((E.functor.obj M).2.β X).hom.f (M.σ X.A ≫ (X.a ▷ M.alg.A))) ∧
        (∀ M N : YetterDrinfeld T,
          HEq (E.functor.map (BraidedCategory.braiding M N).hom).f.f
            (M.σ N.alg.A ≫ (N.alg.a ▷ M.alg.A)))) ∧
    (∀ (G : Type u) [Group G],
      ∃ (T : HopfMonad (Type u))
        (eT : ∀ X : Type u, T.obj X ≃ (G × X))
        (toYD : ClassicalGroupYD G → YetterDrinfeld T.toBimonad)
        (ofYD : YetterDrinfeld T.toBimonad → ClassicalGroupYD G)
        (eM : ∀ M : ClassicalGroupYD G, (toYD M).alg.A ≃ M.carrier),
        (∀ M, ofYD (toYD M) = M) ∧
        (∀ M, toYD (ofYD M) = M) ∧
        (∀ (M : ClassicalGroupYD G) (g : G) (m : M.carrier),
          eM M ((toYD M).alg.a ((eT _).symm (g, (eM M).symm m))) = M.act g m) ∧
        (∀ (M : ClassicalGroupYD G) (U : Type u) (m : M.carrier) (u : U),
          Prod.map (eT U) (eM M) ((toYD M).σ U ((eM M).symm m, u)) = ((M.deg m, u), m)) ∧
        (∀ (M N : ClassicalGroupYD G) (m : M.carrier) (n : N.carrier),
          Prod.map (eM N) (eM M)
            (((toYD M).σ (toYD N).alg.A ≫ ((toYD N).alg.a ▷ (toYD M).alg.A))
              ((eM M).symm m, (eM N).symm n)) =
            (N.act (M.deg m) n, m))) := by
  sorry

end OMA.S_mo_463909
