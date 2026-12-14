import Mathlib.RepresentationTheory.Maschke

/-!
# Semisimplicity of the group algebra `F[G]` when `|G| ≠ 0` in `F` (Maschke's theorem)

Source: https://mathoverflow.net/questions/380877, third comment on the question ("For
semisimple algebras over a field $\mathbb F$, like $\mathbb F[G]$ (at least when the
order of $G$ is nonzero in $F$)").

In Mathlib, the group algebra of a finite group `G` over a field `F` is `MonoidAlgebra F G`,
and semisimplicity is `IsSemisimpleRing (MonoidAlgebra F G)`. We state that whenever
`(Fintype.card G : F) ≠ 0`, `MonoidAlgebra F G` is a semisimple ring.

Credit: @yhay81

Not stated here: Artin–Wedderburn structure theory over non-algebraically-closed fields,
Brauer groups, or a general road map beyond Artin–Wedderburn.
-/

namespace OMA.S_mo_380877

theorem main :
    ∀ (F G : Type) [Field F] [Group G] [Fintype G],
      (Fintype.card G : F) ≠ 0 →
        IsSemisimpleRing (MonoidAlgebra F G) := by
  sorry

end OMA.S_mo_380877
