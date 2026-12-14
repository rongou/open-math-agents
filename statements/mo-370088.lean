import Mathlib

/-!
# Maximal connected subgroup of an orthogonal group

Source: https://mathoverflow.net/questions/370088
Credit: @gearashi

A choice of basis identifies the finite-dimensional quadratic space with `kⁿ`.
The Zariski topology on its linear automorphisms is induced by their matrix entries.
-/

namespace OMA.S_mo_370088

abbrev Automorphism (k : Type*) [Field k] (n : ℕ) :=
  (Fin n → k) ≃ₗ[k] (Fin n → k)

/-- Principal opens in the matrix entries generate the Zariski topology on GL. -/
abbrev zariski (k : Type*) [Field k] (n : ℕ) : TopologicalSpace (Automorphism k n) :=
  TopologicalSpace.generateFrom (Set.range fun p : MvPolynomial (Fin n × Fin n) k =>
    {g : Automorphism k n |
      MvPolynomial.eval (fun ij => g (Pi.single ij.2 1) ij.1) p ≠ 0})

/-- The determinant-one linear automorphisms preserving the quadratic form. -/
def specialOrthogonal {k : Type*} [Field k] {n : ℕ} (Q : QuadraticForm k (Fin n → k)) :
    Set (Automorphism k n) :=
  {g | (∀ v, Q (g v) = Q v) ∧ LinearMap.det g.toLinearMap = 1}

/-- Elements of the special orthogonal group carrying the subspace into itself. -/
def stabilizer {k : Type*} [Field k] {n : ℕ} (Q : QuadraticForm k (Fin n → k))
    (L : Submodule k (Fin n → k)) : Set (Automorphism k n) :=
  {g | g ∈ specialOrthogonal Q ∧ ∀ v ∈ L, g v ∈ L}

theorem main :
    ∀ (k : Type*) [Field k] [IsAlgClosed k] (n : ℕ), 3 ≤ n →
      ∀ (Q : QuadraticForm k (Fin n → k)) (L : Submodule k (Fin n → k)), L ≠ ⊤ →
        ∀ M : Subgroup (Automorphism k n),
          (M : Set (Automorphism k n)) ⊆ specialOrthogonal Q →
          @IsConnected _ (zariski k n) (M : Set (Automorphism k n)) →
          stabilizer Q L ⊆ (M : Set (Automorphism k n)) →
          (M : Set (Automorphism k n)) = stabilizer Q L ∨
            (M : Set (Automorphism k n)) = specialOrthogonal Q := by
  sorry

end OMA.S_mo_370088
