import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Canonical oplax linearity structure on the left adjoint of an `S`-linear functor

Source: https://mathoverflow.net/questions/365592 (comment 2 on the question).
In discussing `S`-linear functors and their adjoints, comment 2 notes that for a left adjoint
`φ^L ⊣ φ` of an `S`-linear functor `φ`, one obtains canonical oplax structure maps
`ψ_{c, s} : φ^L(c ⊗ s) ⟶ φ^L(c) ⊗ s` adjoint to the composite
`c ⊗ s ⟶ φ(φ^L(c)) ⊗ s ⟶ φ(φ^L(c) ⊗ s)` built from the adjunction unit and the linearity
structure of `φ`. We formalize the construction and bifunctorial naturality of `ψ` for any
categories `C, D, S`, right actions `actC : C ⥤ S ⥤ C` and `actD : D ⥤ S ⥤ D`, adjunction
`adj : phiL ⊣ phi`, and dinatural/bifunctorial linearity morphisms
`σ d s : (actC.obj (phi.obj d)).obj s ⟶ phi.obj ((actD.obj d).obj s)`: the mate
`oplaxMap adj σ c s : phiL.obj ((actC.obj c).obj s) ⟶ (actD.obj (phiL.obj c)).obj s` is
natural in both `c : C` and `s : S`.
Credit: @yhay81

Not stated here: homotopy-coherent oplax structure maps for `∞`-categories via cocartesian
fibrations or upgrading the oplax maps to equivalences.
-/

namespace OMA.S_mo_365592

open CategoryTheory

def oplaxMap {C D S : Type} [Category C] [Category D] [Category S]
    {actC : C ⥤ S ⥤ C} {actD : D ⥤ S ⥤ D}
    {phi : D ⥤ C} {phiL : C ⥤ D} (adj : phiL ⊣ phi)
    (σ : ∀ (d : D) (s : S), (actC.obj (phi.obj d)).obj s ⟶ phi.obj ((actD.obj d).obj s))
    (c : C) (s : S) :
    phiL.obj ((actC.obj c).obj s) ⟶ (actD.obj (phiL.obj c)).obj s :=
  (adj.homEquiv ((actC.obj c).obj s) ((actD.obj (phiL.obj c)).obj s)).symm
    ((actC.map (adj.unit.app c)).app s ≫ σ (phiL.obj c) s)

theorem main :
    ∀ (C D S : Type) [Category C] [Category D] [Category S]
      (actC : C ⥤ S ⥤ C) (actD : D ⥤ S ⥤ D)
      (phi : D ⥤ C) (phiL : C ⥤ D) (adj : phiL ⊣ phi)
      (σ : ∀ (d : D) (s : S), (actC.obj (phi.obj d)).obj s ⟶ phi.obj ((actD.obj d).obj s)),
      (∀ {d₁ d₂ : D} (h : d₁ ⟶ d₂) (s : S),
        (actC.map (phi.map h)).app s ≫ σ d₂ s = σ d₁ s ≫ phi.map ((actD.map h).app s)) →
      (∀ (d : D) {s₁ s₂ : S} (g : s₁ ⟶ s₂),
        (actC.obj (phi.obj d)).map g ≫ σ d s₂ = σ d s₁ ≫ phi.map ((actD.obj d).map g)) →
      (∀ {c₁ c₂ : C} (f : c₁ ⟶ c₂) (s : S),
        phiL.map ((actC.map f).app s) ≫ oplaxMap adj σ c₂ s =
          oplaxMap adj σ c₁ s ≫ (actD.map (phiL.map f)).app s) ∧
      (∀ (c : C) {s₁ s₂ : S} (g : s₁ ⟶ s₂),
        phiL.map ((actC.obj c).map g) ≫ oplaxMap adj σ c s₂ =
          oplaxMap adj σ c s₁ ≫ (actD.obj (phiL.obj c)).map g) := by
  sorry

end OMA.S_mo_365592
