import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Cyclic subgroup of GL_2(Z/pZ) isomorphic to F_{p^2}^x

Source: https://mathoverflow.net/questions/487643 (question body on the unanswered question).
Credit: @yhay81

The question quotes Serre's result that the image of the inertia representation in
$\mathrm{GL}_2(\mathbb{Z}/p\mathbb{Z})$ is a cyclic subgroup isomorphic to
$\mathbb{F}_{p^2}^\times$. This statement formalizes the underlying finite-field and
linear-algebra fact: for every prime $p$, the multiplicative group `(GaloisField p 2)ˣ` is
cyclic of order $p^2 - 1$ and admits an injective group homomorphism into
`Matrix.GeneralLinearGroup (Fin 2) (ZMod p)`.

Not stated here: Serre's inertia representation $\rho_p$ for elliptic curves with good
supersingular reduction, or the question's main query about $\rho_{p^n}$ for $n > 1$.
-/

namespace OMA.S_mo_487643

/-- For any prime `p`, `(GaloisField p 2)ˣ` is cyclic of order `p ^ 2 - 1` and embeds into
`GL_2(ZMod p)`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      IsCyclic (GaloisField p 2)ˣ ∧
      Nat.card (GaloisField p 2)ˣ = p ^ 2 - 1 ∧
      ∃ φ : (GaloisField p 2)ˣ →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p),
        Function.Injective φ := by
  sorry

end OMA.S_mo_487643
