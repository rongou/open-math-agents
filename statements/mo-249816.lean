import Mathlib

open scoped TensorProduct

noncomputable section

namespace OMA.S_mo_249816

abbrev O := PowerSeries ℂ
abbrev F := LaurentSeries ℂ

scoped instance : Module ℂ F := Algebra.toModule

/-- The loop Lie algebra of a complex Lie algebra, with its usual scalar-extended bracket. -/
abbrev Loop (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] := F ⊗[ℂ] 𝔤

noncomputable scoped instance {V : Type*} [AddCommGroup V] [Module F V] :
    Module O V := Module.restrictScalars O F V

scoped instance {V : Type*} [LieRing V] [LieAlgebra F V] :
    LieAlgebra O V := LieAlgebra.RestrictScalars.lieAlgebra O F V

/-- The Lie subalgebra generated after allowing Laurent series coefficients. -/
def fieldSpan {V : Type*} [LieRing V] [LieAlgebra F V] (S : LieSubalgebra O V) :
    LieSubalgebra F V :=
  LieSubalgebra.lieSpan F V (S : Set V)

/--
MathOverflow 249816. Ordinary solvability is preserved under extension from power series
to Laurent series. A finitely generated power series Lie subalgebra is maximal solvable
only when the ambient loop Lie algebra is zero. In that case all subalgebras agree, and
conjugacy is realized by the identity. This statement applies to every complex Lie algebra,
in particular to the Lie algebra of any complex semisimple algebraic group.

Maximality can equivalently be tested against solvable subalgebras over the Laurent
series field. Such subalgebras are also complex Lie subalgebras.

The last clause covers the Iwahori obstruction. The inverse image of a Borel under reduction
modulo the uniformizer contains the principal congruence Lie algebra, hence contains every
pure tensor of the uniformizer with an element of the complex Lie algebra. Already this
containment forces its solvability to be equivalent to solvability of the generic fiber.
-/
theorem main :
    ∀ (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℂ 𝔤],
    (∀ S : LieSubalgebra O (Loop 𝔤),
      (fieldSpan S).toSubmodule = Submodule.span F (S : Set (Loop 𝔤)) ∧
      (LieAlgebra.IsSolvable (fieldSpan S) ↔ LieAlgebra.IsSolvable S) ∧
      (Maximal (fun T : LieSubalgebra O (Loop 𝔤) => LieAlgebra.IsSolvable T) S ↔
        LieAlgebra.IsSolvable S ∧
          ∀ T : LieSubalgebra F (Loop 𝔤), LieAlgebra.IsSolvable T →
            (S : Set (Loop 𝔤)) ⊆ T → (T : Set (Loop 𝔤)) ⊆ S) ∧
      (Module.Finite O S →
        (Maximal (fun T : LieSubalgebra O (Loop 𝔤) => LieAlgebra.IsSolvable T) S ↔
          Subsingleton (Loop 𝔤)) ∧
        (Maximal (fun T : LieSubalgebra O (Loop 𝔤) => LieAlgebra.IsSolvable T) S →
          ∀ T : LieSubalgebra O (Loop 𝔤), S = T))) ∧
    (∀ I : LieSubalgebra O (Loop 𝔤),
      (∀ x : 𝔤, (algebraMap O F PowerSeries.X ⊗ₜ[ℂ] x : Loop 𝔤) ∈ I) →
      (LieAlgebra.IsSolvable I ↔ LieAlgebra.IsSolvable (Loop 𝔤))) := by sorry

end OMA.S_mo_249816

end
