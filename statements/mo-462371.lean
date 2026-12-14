import Mathlib.Algebra.Module.Submodule.Range

/-!
# Equidistribution of Hecke points and Steinitz classes

Source: https://mathoverflow.net/questions/462371 (question body).
Credit: @yhay81

In the setup of the question, given the surjective reduction map
`π_P : O_K^n → (O_K / P)^n`, the author parametrizes sublattices `Λ ⊆ O_K^n` containing
`ker π_P = P O_K^n` as preimages `Λ = π_P⁻¹(S)` of subspaces `S ⊆ (O_K / P)^n`.

We state this general correspondence theorem for submodules under any surjective `R`-linear
map `π : M →ₗ[R] N`: `S ↦ S.comap π` and `L ↦ L.1.map π` form an order isomorphism
`Submodule R N ≃o {L : Submodule R M // LinearMap.ker π ≤ L}`.

Not stated here: equidistribution of the Hecke points `L(P, m)` and their Steinitz classes.
-/

namespace OMA.S_mo_462371

/-- Correspondence theorem for submodules: a surjective `R`-linear map `π : M →ₗ[R] N`
induces an order isomorphism between `Submodule R N` and `{L : Submodule R M // ker π ≤ L}`
via `comap π` and `map π`. -/
theorem main :
    ∀ (R M N : Type) [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      (π : M →ₗ[R] N),
      Function.Surjective π →
      ∃ e : Submodule R N ≃o {L : Submodule R M // LinearMap.ker π ≤ L},
        (∀ S, (e S).1 = S.comap π) ∧ (∀ L, e.symm L = L.1.map π) := by
  sorry

end OMA.S_mo_462371
