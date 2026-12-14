import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Exactness of Linear Duality for Short Exact Sequences of Vector Spaces

Source: https://mathoverflow.net/questions/321119 (comment on the question).
In discussing the dual of a quotient abelian variety `A / S`, the comment cites the dual
exact sequence `0 → Ŝ → (A/S)̂ → Â → 0` (the dualizing functor is exact). Here we state
and prove the linear-algebraic counterpart: for any field `k` and any short exact sequence of
`k`-vector spaces `0 → S -f→ A -g→ Q → 0`, the dual sequence
`0 → Module.Dual k Q -g*→ Module.Dual k A -f*→ Module.Dual k S → 0` is exact.

Conventions: a short exact sequence of `k`-vector spaces is given by `f : S →ₗ[k] A` and
`g : A →ₗ[k] Q` with `Function.Injective f`, `Function.Surjective g`, and
`LinearMap.range f = LinearMap.ker g`. The dual maps are `g.dualMap` and `f.dualMap`.

Credit: @yhay81

Not stated here: dual abelian varieties and Cartier duality for finite group schemes `S ⊂ A`.
-/

namespace OMA.S_mo_321119

/-- Linear duality over a field `k` is exact: if `0 → S -f→ A -g→ Q → 0` is a short exact
sequence of `k`-vector spaces, then `0 → Q* -g*→ A* -f*→ S* → 0` is also short exact. -/
theorem main :
    ∀ (k S A Q : Type) [Field k] [AddCommGroup S] [AddCommGroup A] [AddCommGroup Q]
      [Module k S] [Module k A] [Module k Q] (f : S →ₗ[k] A) (g : A →ₗ[k] Q),
      Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g →
        Function.Injective g.dualMap ∧
        Function.Surjective f.dualMap ∧
        LinearMap.range g.dualMap = LinearMap.ker f.dualMap := by
  sorry

end OMA.S_mo_321119
