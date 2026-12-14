import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.CategoryTheory.EqToHom

/-!
# Coproducts of discrete opfibrations are discrete opfibrations

Source: https://mathoverflow.net/questions/500399 (question body:
"to show that discrete opfibrations satisfy 'descent' along a class of colimits it suffices to show
that if $\gamma : D' \Rightarrow D$ is a cartesian natural transformation between diagrams with
$\gamma_i$ a discrete opfibration for all $i$, then
$\mathsf{colim}\,\gamma : \mathsf{colim}_i D'_i \to \mathsf{colim}_i D_i$ is a discrete
opfibration. ... It is easy to show that it holds for coproducts, since they are disjoint.")

In Mathlib, the coproduct (disjoint union) of a family of small categories `C : I → Type` is the
category `Σ i, C i` (`Mathlib.CategoryTheory.Sigma.Basic`), and the coproduct of a family of
functors `γ : ∀ i, D' i ⥤ D i` is `CategoryTheory.Functor.sigma γ : (Σ i, D' i) ⥤ (Σ i, D i)`.
`IsDiscreteOpfibration F` states that for every object `x` in the domain and every morphism
`g : F.obj x ⟶ y` in the codomain, there is a unique lift `(x', f : x ⟶ x')` with `F.obj x' = y`
and `F.map f ≫ eqToHom h = g`. The theorem states that if each `γ i` is a discrete opfibration,
then `Functor.sigma γ` is a discrete opfibration.

Credit: @yhay81

Not stated here: filtered colimits of discrete opfibrations, pseudo-codescent objects, or the
main question for truncated simplicial diagrams $\Delta_{\le 3}^{\mathrm{op}} \to \mathsf{Cat}$.
-/

namespace OMA.S_mo_500399

open CategoryTheory

/-- A functor `F : C ⥤ D` is a discrete opfibration if every morphism `g : F.obj x ⟶ y` out of
`F.obj x` has a unique lift `f : x ⟶ x'` with `F.obj x' = y` and `F.map f ≫ eqToHom _ = g`. -/
def IsDiscreteOpfibration {C D : Type} [Category.{0} C] [Category.{0} D] (F : C ⥤ D) : Prop :=
  ∀ (x : C) (y : D) (g : F.obj x ⟶ y),
    ∃! p : { p : (x' : C) × (x ⟶ x') // F.obj p.1 = y },
      F.map p.1.2 ≫ eqToHom p.2 = g

/-- If every functor `γ i : D' i ⥤ D i` in a family is a discrete opfibration, then their
coproduct `Functor.sigma γ : (Σ i, D' i) ⥤ (Σ i, D i)` is a discrete opfibration. -/
theorem main :
    ∀ (I : Type) (D' D : I → Type) [∀ i, Category.{0} (D' i)] [∀ i, Category.{0} (D i)]
      (γ : ∀ i, D' i ⥤ D i),
      (∀ i, IsDiscreteOpfibration (γ i)) →
      IsDiscreteOpfibration (Sigma.Functor.sigma γ) := by
  sorry

end OMA.S_mo_500399
