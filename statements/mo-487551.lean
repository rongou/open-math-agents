import Mathlib.RingTheory.Trace.Defs

/-!
# Moral/geometric interpretation of Tate's ramification calculations

Source: https://mathoverflow.net/questions/487551 (question body: the trace projection
decomposition `x = Tr_{L/K}(x) / deg(L/K) + (x - Tr_{L/K}(x) / deg(L/K))` into the base field `K`
and the traceless subspace).
Credit: @yhay81

For a finite field extension `L / K` (`[Field K] [Field L] [Algebra K L] [Module.Finite K L]`)
whose degree `d := Module.finrank K L` is nonzero in `K` (`(d : K) ≠ 0`), define the `K`-linear
map `traceProj K L : L →ₗ[K] L` by `x ↦ algebraMap K L ((d : K)⁻¹ * Algebra.trace K L x)`. We
state that:
1. `traceProj K L` is idempotent (`P ∘ₗ P = P`),
2. `LinearMap.range (traceProj K L) = (1 : Subalgebra K L).toSubmodule`,
3. `LinearMap.ker (traceProj K L) = LinearMap.ker (Algebra.trace K L)`,
4. `IsCompl (1 : Subalgebra K L).toSubmodule (LinearMap.ker (Algebra.trace K L))`.

Not stated here: the p-adic ramification estimates in the Ax-Sen-Tate theorem and the question's
request for a conceptual interpretation.
-/

namespace OMA.S_mo_487551

/-- The trace projection `x ↦ (deg(L/K))⁻¹ * Tr_{L/K}(x)` onto the base field `K ⊆ L`. -/
noncomputable def traceProj (K L : Type) [Field K] [Field L] [Algebra K L] : L →ₗ[K] L :=
  (Algebra.linearMap K L).comp
    (((Module.finrank K L : K)⁻¹) • Algebra.trace K L)

theorem main :
    ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [Module.Finite K L],
      (Module.finrank K L : K) ≠ 0 →
      (traceProj K L).comp (traceProj K L) = traceProj K L ∧
      LinearMap.range (traceProj K L) = LinearMap.range (Algebra.linearMap K L) ∧
      LinearMap.ker (traceProj K L) = LinearMap.ker (Algebra.trace K L) ∧
      IsCompl (LinearMap.range (Algebra.linearMap K L)) (LinearMap.ker (Algebra.trace K L)) := by
  sorry

end OMA.S_mo_487551
