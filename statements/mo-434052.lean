import Mathlib.LinearAlgebra.Trace
import Mathlib.Data.Rat.Defs

/-!
# Lefschetz trace formula for a finite `G`-set

Source: https://mathoverflow.net/questions/434052 (question body).
The question recalls that for a finite `G`-CW complex `X`, the trace of `g ∈ G` on rational
cohomology `H^*(X, ℚ)` equals the Euler characteristic of the fixed-point subspace `X^g`,
and asks for a larger homotopy class of `G`-spaces where this equality holds.

Conventions: For a 0-dimensional finite `G`-space (a finite set `X` with `Fintype X` and
`MulAction G X`), `H^0(X, ℚ) = (X → ℚ)` with induced operator `(f ↦ fun x => f (g • x))`,
and the Euler characteristic of the fixed-point set `X^g` is its cardinality
`(Finset.univ.filter (fun x : X => g • x = x)).card`.

Credit: @yhay81

Not stated: higher-dimensional finite `G`-CW complexes, counterexamples such as `EG`, and
the question's open query about larger homotopy classes of `G`-spaces.
-/

namespace OMA.S_mo_434052

theorem main :
    ∀ (G X : Type) [Group G] [Fintype X] [DecidableEq X] [MulAction G X] (g : G),
      LinearMap.trace ℚ (X → ℚ)
        { toFun := fun f x => f (g • x)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl } =
      ((Finset.univ.filter fun x : X => g • x = x).card : ℚ) := by
  sorry

end OMA.S_mo_434052
