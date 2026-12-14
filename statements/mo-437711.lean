import Mathlib.Topology.Constructions
import Mathlib.GroupTheory.Perm.Basic

/-!
# Symmetric group permutation action on a product and freeness of the Borel diagonal action

Source: https://mathoverflow.net/questions/437711 (question body).

In setting up the Borel construction `(X^n × E S_n) / S_n` for the coordinate-permutation
action of the symmetric group `S_n` on the `n`-fold product `X^n`, the question uses that
`S_n` acts continuously on `X^n` by permuting coordinates (`(σ • x)_i = x_{σ⁻¹ i}`) and that
when `S_n` acts freely on a space `E` (such as `E S_n`), the diagonal action on `X^n × E` is
also free (and continuous when the action on `E` is continuous).

Credit: @yhay81

Not stated: expressing the Borel equivariant cohomology `H^*_{S_n}(X^n)` in terms of the
topology of `X`.
-/

namespace OMA.S_mo_437711

/-- Coordinate permutation action of `Equiv.Perm (Fin n)` on `Fin n → X`. -/
def permAction {n : ℕ} {X : Type} (σ : Equiv.Perm (Fin n)) (x : Fin n → X) : Fin n → X :=
  fun i => x (σ⁻¹ i)

/-- The coordinate permutation action of `Equiv.Perm (Fin n)` on `Fin n → X` is a continuous
group action (each `σ` acts continuously), and if `Equiv.Perm (Fin n)` acts freely on `E` then
the diagonal action on `(Fin n → X) × E` is free (and continuous for each `σ` when the action
on `E` is continuous). -/
theorem main :
    ∀ (n : ℕ) (X E : Type) [TopologicalSpace X] [TopologicalSpace E]
      [MulAction (Equiv.Perm (Fin n)) E],
      (∀ x : Fin n → X, permAction 1 x = x) ∧
      (∀ (σ τ : Equiv.Perm (Fin n)) (x : Fin n → X),
        permAction (σ * τ) x = permAction σ (permAction τ x)) ∧
      (∀ σ : Equiv.Perm (Fin n), Continuous (permAction (X := X) σ)) ∧
      ((∀ (σ : Equiv.Perm (Fin n)) (e : E), σ • e = e → σ = 1) →
        ∀ (σ : Equiv.Perm (Fin n)) (p : (Fin n → X) × E),
          (permAction σ p.1, σ • p.2) = p → σ = 1) ∧
      ((∀ σ : Equiv.Perm (Fin n), Continuous (fun e : E => σ • e)) →
        ∀ σ : Equiv.Perm (Fin n),
          Continuous (fun p : (Fin n → X) × E => (permAction σ p.1, σ • p.2))) := by
  sorry

end OMA.S_mo_437711
