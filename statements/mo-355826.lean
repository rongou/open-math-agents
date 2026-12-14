import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Fin

/-!
# Vanishing of the curvature commutator in the double divergence of a (1,1)-tensor on a Kähler manifold

Source: https://mathoverflow.net/questions/355826
Credit: @yhay81

In the extremal Kähler metric calculation
`∫_M (-2 S R^{k̄ j}) ∂_j ∂_{k̄} φ = ∫_M φ ∇_j ∇_{k̄} (-2 S R^{k̄ j})`,
integrating by parts in the opposite order produces `∇_{k̄} ∇_j (-2 S R^{k̄ j})`, and the
question asks why the curvature error term from commuting `∇_j` and `∇_{k̄}` vanishes.

By the Ricci identity for a `(1, 1)`-contravariant tensor `T^{k̄ j}` on a Kähler manifold,
`(∇_j ∇_{k̄} - ∇_{k̄} ∇_j) T^{k̄ j} = ∑_{j,k,p} R_{j k̄ p}^j T^{k̄ p} - ∑_{j,k,q} R_{j k̄}^{k̄}_{q̄} T^{q̄ j}`.
Using the Kähler curvature trace identities `∑_j R_{j k̄ p}^j = Ric_{p k̄}` and
`∑_k R_{j k̄}^{k̄}_{q̄} = Ric_{j q̄}`, the two contracted sums cancel identically:
`∑_{j,k,p} R_{j k̄ p}^j T^{k̄ p} - ∑_{j,k,q} R_{j k̄}^{k̄}_{q̄} T^{q̄ j} = 0`,
so `∇_j ∇_{k̄} T^{k̄ j} = ∇_{k̄} ∇_j T^{k̄ j}` (in particular for `T^{k̄ j} = -2 S R^{k̄ j}`).
-/

namespace OMA.S_mo_355826

/-- On a Kähler manifold, the Ricci-identity curvature commutator for the double divergence
of any `(1, 1)`-contravariant tensor `T^{k̄ j}` vanishes identically, so both orders of
double integration by parts yield the exact same divergence `∇_j ∇_{k̄} T^{k̄ j} = ∇_{k̄} ∇_j T^{k̄ j}`. -/
theorem main :
    ∀ (n : ℕ)
      (R1 R2 : Fin n → Fin n → Fin n → Fin n → ℂ)
      (Ric : Fin n → Fin n → ℂ)
      (T : Fin n → Fin n → ℂ),
      (∀ k p : Fin n, ∑ j : Fin n, R1 j k p j = Ric p k) →
      (∀ j q : Fin n, ∑ k : Fin n, R2 j k k q = Ric j q) →
      (∑ j : Fin n, ∑ k : Fin n, ∑ p : Fin n, R1 j k p j * T k p) -
        (∑ j : Fin n, ∑ k : Fin n, ∑ q : Fin n, R2 j k k q * T q j) = 0 := by
  sorry

end OMA.S_mo_355826
