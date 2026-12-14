import Mathlib

/-!
# Proper and flat morphism implies finitely presented?

Source: https://mathoverflow.net/questions/330626
Credit: @pankajarm

What is stated: it is NOT true that every proper flat morphism of schemes f : X ⟶ S is
(locally) of finite presentation. The Lean statement negates the universal claim, quantified over
all schemes X, S and morphisms f with IsProper f and Flat f.
Reading choices: schemes and morphisms are those of Mathlib (no separatedness or noetherian
assumption on S); finitely presented is Mathlib LocallyOfFinitePresentation, which for a proper,
hence quasi-compact and quasi-separated, morphism is the same as finitely presented. Universe 0.
Asks left out: the question about the EGA convention for the word scheme, and whether the extra
conditions on geometric fibres of a stable curve (or integral curve fibres) force finite
presentation; only the general title question is stated.
How it is settled: refuted in the proof file by the closed immersion Spec (R ⧸ I) ⟶ Spec R with
R the product of countably many copies of ZMod 2 and I the ideal of finitely supported sequences:
it is a flat localization, proper as a closed immersion, but I is not finitely generated.
-/

namespace OMA.S_mo_330626

open AlgebraicGeometry CategoryTheory

theorem main : ¬ ∀ (X S : Scheme.{0}) (f : X ⟶ S),
    IsProper f → Flat f → LocallyOfFinitePresentation f := by sorry

end OMA.S_mo_330626
