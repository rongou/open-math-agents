import Mathlib

namespace OMA.S_mo_506801

open CategoryTheory

/-- A morphism `α : d' ⟶ d` is locally `q`-Cartesian if every morphism `g : d₁ ⟶ d`
whose image under `q` equals `q(α)` (up to `eqToHom`) factors uniquely through `α`
via a vertical morphism `u : d₁ ⟶ d'`. -/
def IsLocallyCartesian {D E : Type} [SmallCategory D] [SmallCategory E]
    (q : D ⥤ E) {d' d : D} (α : d' ⟶ d) : Prop :=
  ∀ (d₁ : D) (h₁ : q.obj d₁ = q.obj d') (g : d₁ ⟶ d),
    q.map g = eqToHom h₁ ≫ q.map α →
    ∃! u : d₁ ⟶ d', q.map u = eqToHom h₁ ∧ u ≫ α = g

/-- A functor `q : D ⥤ E` is a locally Cartesian fibration if every morphism
`f : Z₁ ⟶ q(d)` in `E` admits a locally `q`-Cartesian lift `α : d' ⟶ d`. -/
def IsLocallyCartesianFibration {D E : Type} [SmallCategory D] [SmallCategory E]
    (q : D ⥤ E) : Prop :=
  ∀ (Z₁ : E) (d : D) (f : Z₁ ⟶ q.obj d),
    ∃ (d' : D) (h' : q.obj d' = Z₁) (α : d' ⟶ d),
      IsLocallyCartesian q α ∧ q.map α = eqToHom h' ≫ f

/-- 1-categorical version of HTT Corollary 2.4.4.4 (MO 506801):
If `p : C ⥤ D` and `q : D ⥤ E` are functors such that `q` and `p ⋙ q` are locally
Cartesian fibrations, `p` preserves locally Cartesian morphisms, and `p` induces an
equivalence on every fiber over `E`, then `p` is an equivalence of categories. -/
theorem main :
    ∀ {C D E : Type} [SmallCategory C] [SmallCategory D] [SmallCategory E]
      (p : C ⥤ D) (q : D ⥤ E),
      IsLocallyCartesianFibration q →
      IsLocallyCartesianFibration (p ⋙ q) →
      (∀ {c' c : C} (α : c' ⟶ c),
        IsLocallyCartesian (p ⋙ q) α → IsLocallyCartesian q (p.map α)) →
      (∀ d : D, ∃ c : C, Nonempty (p.obj c ≅ d)) →
      (∀ {c₁ c₂ : C} (h : q.obj (p.obj c₁) = q.obj (p.obj c₂))
        (v : p.obj c₁ ⟶ p.obj c₂), q.map v = eqToHom h →
        ∃! u : c₁ ⟶ c₂, p.map u = v) →
      p.IsEquivalence := by
  sorry

end OMA.S_mo_506801
