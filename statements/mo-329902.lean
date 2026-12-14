import Mathlib

/-!
# Open subschemes of the spectrum of a Noetherian factorial domain
Source: https://mathoverflow.net/questions/329902

The asker wants conditions on an integral affine Noetherian scheme `X = Spec R` under which every
open subscheme has a Noetherian ring of sections, and (for `X` of finite type over a field)
a finitely generated algebra of sections; they guess that factoriality suffices.
Claim: if `R` is a Noetherian unique factorization domain, then for every open set `U` of `Spec R`
there is `f : R` with `U ⊆ D(f)` such that the restriction map `Γ(D(f), 𝒪) → Γ(U, 𝒪)` is surjective
(here `Γ(D(f), 𝒪) = R_f`), and `Γ(U, 𝒪)` is a Noetherian ring. In particular, when `R` is a finitely
generated `k`-algebra, `Γ(U, 𝒪)` is a quotient of `R_f`, hence finitely generated over `k`.
(The proof is the Hartogs argument in codimension one.)
-/

namespace OMA.S_mo_329902

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [UniqueFactorizationMonoid R] (U : Opens (PrimeSpectrum.Top R)),
    IsNoetherianRing ((Spec.structureSheaf R).1.obj (op U)) ∧
    ∃ (f : R) (h : U ≤ PrimeSpectrum.basicOpen f),
      Function.Surjective ((Spec.structureSheaf R).1.map (homOfLE h).op) := by
  sorry

end OMA.S_mo_329902
