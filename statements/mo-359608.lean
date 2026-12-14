import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Alternating and permutation-sign properties of the exterior algebra

Source: https://mathoverflow.net/questions/359608 (question body: the description of the
derived symmetric algebra `Sym(V[1])` as the free exterior algebra on `V`, whose top degree
yields the determinant via its alternating multilinear product).

Conventions: for a commutative ring `k` and a `k`-module `V`, `ExteriorAlgebra k V` is the
exterior algebra on `V` with canonical linear map `ExteriorAlgebra.ι k : V →ₗ[k] ExteriorAlgebra k V`.
We state the fundamental alternating identities (`ι k v * ι k v = 0` and
`ι k v * ι k w = -(ι k w * ι k v)`) together with the permutation-sign law for products of `n`
generators `(List.ofFn (fun i => ι k (v (σ i)))).prod = (Equiv.Perm.sign σ : ℤ) • (List.ofFn (fun i => ι k (v i))).prod`.

Credit: @yhay81

Not stated here: the main question asking for an alternative generalization of derived symmetric
powers `Sym(E[1])` and graded determinants for perfect complexes `E` on a scheme `X`.
-/

namespace OMA.S_mo_359608

/-- In `ExteriorAlgebra k V`, generators square to zero, anticommute, and ordered products of
`n` generators transform by the sign of a permutation `σ : Equiv.Perm (Fin n)`. -/
theorem main :
    ∀ (k V : Type) [CommRing k] [AddCommGroup V] [Module k V],
      (∀ v : V, ExteriorAlgebra.ι k v * ExteriorAlgebra.ι k v = 0) ∧
      (∀ v w : V, ExteriorAlgebra.ι k v * ExteriorAlgebra.ι k w =
        -(ExteriorAlgebra.ι k w * ExteriorAlgebra.ι k v)) ∧
      (∀ (n : ℕ) (v : Fin n → V) (σ : Equiv.Perm (Fin n)),
        (List.ofFn (fun i => ExteriorAlgebra.ι k (v (σ i)))).prod =
          (Equiv.Perm.sign σ : ℤ) • (List.ofFn (fun i => ExteriorAlgebra.ι k (v i))).prod) := by
  sorry

end OMA.S_mo_359608
