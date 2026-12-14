import OMAStatements.S_mo_303715

/-!
Reduction of MO 303715 (monads inside the Kleisli 2-category of a 2-monad).
Credit: @bigdegenenergy.

The target is a conjunction of two parts:
* the general part: for every strict 2-category `C`, strict 2-monad `T` and 0-cell `A`,
  monads on `A` in `Kl(T)` correspond to monads on the free algebra `(TA, μ_A)` in `EM(T)`.
  The maps are `s ↦ μ_A ∘ T s` and `M ↦ M ∘ η_A`;
* the concrete part: in `Preord` with the downset 2-monad `D`, whose Kleisli 2-category
  is poset profunctors, Kleisli monads on `A` are coarsening preorders (promonads) on `A`.

H1 is the concrete Poset-Prof case and can be proved now. A Kleisli monad there is
a monotone map `s : A → D A` with `η ≤ s` and `s • s ≤ s`. This is the same thing as a
relation `R y x :↔ y ∈ s x` that extends `≤` and is transitive. All 2-cells are
`PLift` of propositions, so the 2-cell equations hold by proof irrelevance.

H2 is the general free-algebra correspondence, which remains open here. Its proof
uses the 2-universal property of free algebras: `M = μ ∘ T (M ∘ η)` and algebra
2-cells satisfy `α = μ * T (α * η)`.

How they combine: the target is exactly `H2 ∧ H1`.
-/

namespace OMA.R_mo_303715_R1

/-- H1: the concrete Poset-Prof special case (downset 2-monad on preorders). -/
def H1 : Prop :=
  ∀ (A : OMA.S_mo_303715.PreordObj),
    ∃ e : OMA.S_mo_303715.KleisliMonad OMA.S_mo_303715.downsetMonad A ≃
        OMA.S_mo_303715.CoarseningPreorder A,
      ∀ (m : OMA.S_mo_303715.KleisliMonad OMA.S_mo_303715.downsetMonad A) (x y : A.carrier),
        (e m).rel x y ↔ (m.endo.toFun y).mem x

/-- H2: the general correspondence between Kleisli monads and monads on free algebras in EM(T). -/
def H2 : Prop :=
  ∀ (C : OMA.S_mo_303715.Strict2Cat) (T : OMA.S_mo_303715.Strict2Monad C) (A : C.Obj),
    ∃ e : OMA.S_mo_303715.KleisliMonad T A ≃ OMA.S_mo_303715.EMFreeMonad T A,
      (∀ m : OMA.S_mo_303715.KleisliMonad T A,
        (e m).monad.endo = C.comp1 (T.mu A) (T.map1 m.endo)) ∧
      (∀ n : OMA.S_mo_303715.EMFreeMonad T A,
        (e.symm n).endo = C.comp1 n.monad.endo (T.eta A))

theorem main : H1 → H2 → type_of% @OMA.S_mo_303715.main := by
  intro h1 h2
  exact ⟨h2, h1⟩

end OMA.R_mo_303715_R1
