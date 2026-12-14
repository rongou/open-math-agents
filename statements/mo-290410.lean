import Mathlib.Algebra.Group.Hom.Defs

/-! # When is the etale cohomology of a surface free? (short exact sequence torsion-freeness)
Source: https://mathoverflow.net/questions/290410
Credit: @yhay81

In the discussion of dévissage via long exact sequences for torsion-freeness of
cohomology groups on MO 290410, it is remarked that in a short exact sequence of
abelian groups `0 → A → B → C → 0`, torsion-freeness does not satisfy the
two-out-of-three property: `A` and `B` being torsion-free does not imply that
`C` is torsion-free.

We state the false two-out-of-three claim (to be disproved): if `f : A →+ B` is
injective, `g : B →+ C` is surjective, `ker g = im f`, and both `A` and `B` are
torsion-free, then `C` is torsion-free.
-/
namespace OMA.S_mo_290410

theorem main :
    ∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      (f : A →+ B) (g : B →+ C),
      Function.Injective f →
      Function.Surjective g →
      (∀ b : B, g b = 0 ↔ ∃ a : A, f a = b) →
      (∀ (n : ℕ), n ≠ 0 → ∀ x : A, n • x = 0 → x = 0) →
      (∀ (n : ℕ), n ≠ 0 → ∀ x : B, n • x = 0 → x = 0) →
      (∀ (n : ℕ), n ≠ 0 → ∀ x : C, n • x = 0 → x = 0) := by
  sorry

end OMA.S_mo_290410
