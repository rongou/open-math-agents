import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Free Action of A on (A × Y) / G and Obstruction to A-Equivariant Projections

Source: https://mathoverflow.net/questions/207603 (first comment on the question).
To construct varieties `X` with a faithful (in fact free) action of an abelian variety `A`
that are not products `A × Z`, the comment takes a subgroup `G ≤ A` acting freely on `Y`,
forms the quotient `X = (A × Y) / G` by the diagonal `G`-action, and notes that:
1. `G` acts freely on `A × Y` by the diagonal action `g • (a, y) = (g * a, g • y)`.
2. Left translation by `A` on the first factor commutes with the diagonal `G`-action and
   descends to a free `A`-action on `X = (A × Y) / G`.
3. If `G` is nontrivial and `Y` is nonempty, then no `A`-equivariant map `φ : X → A` can have
   a constant restriction `y ↦ φ [(1, y)]` on `Y`.

Conventions: `A` is a `CommGroup`, `G : Subgroup A` acts on `Y` via `[MulAction G Y]`, and
the quotient `(A × Y) / G` is `Quot (fun p q : A × Y => ∃ g : G, (g.1 * p.1, g • p.2) = q)`.

Credit: @yhay81

Not stated here: projective algebraic geometry and constancy of morphisms from rational
varieties `Y` to abelian varieties `A`.
-/

namespace OMA.S_mo_207603

/-- The orbit relation for the diagonal action of `G ≤ A` on `A × Y`. -/
def DiagRel {A Y : Type*} [CommGroup A] (G : Subgroup A) [MulAction G Y]
    (p q : A × Y) : Prop :=
  ∃ g : G, (g.1 * p.1, g • p.2) = q

/-- For `G ≤ A` acting freely on `Y`, the diagonal `G`-action on `A × Y` is free, `A` acts
freely on `(A × Y) / G` by left translation on the first factor, and if `G` is nontrivial and
`Y` is nonempty then no `A`-equivariant map `(A × Y) / G → A` is constant on `{1} × Y`. -/
theorem main :
    ∀ (A Y : Type*) [CommGroup A] (G : Subgroup A) [MulAction G Y],
      (∀ (g : G) (y : Y), g • y = y → g = 1) →
        (∀ (g : G) (p : A × Y), (g.1 * p.1, g • p.2) = p → g = 1) ∧
        (∃ act : A → Quot (DiagRel G (Y := Y)) → Quot (DiagRel G (Y := Y)),
          (∀ a b y, act a (Quot.mk _ (b, y)) = Quot.mk _ (a * b, y)) ∧
          (∀ a x, act a x = x → a = 1) ∧
          ((∃ g : G, g ≠ 1) → Nonempty Y →
            ∀ φ : Quot (DiagRel G (Y := Y)) → A,
              (∀ a x, φ (act a x) = a * φ x) →
              ¬ ∃ c : A, ∀ y : Y, φ (Quot.mk _ (1, y)) = c)) := by
  sorry

end OMA.S_mo_207603
