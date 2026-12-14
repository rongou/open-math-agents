import Mathlib

/-!
# Explicit tensor product coordinates for PSL(2,q)
Source: https://mathoverflow.net/questions/366810

The construction works for every finite group, in particular for
Matrix.ProjectiveSpecialLinearGroup (Fin 2) F over any finite field F.
Use the full character table supplied in the question. Only its standard
column orthogonality against the identity column is needed.

For each output row k solve the simultaneous linear equations
T (U_i(g) ⊗ U_j(g)) = U_k(g) T for the entries of T. Take any nullspace
basis, for instance by row reduction. The output vectors are T x, one
per basis element. The finite product over k and the basis index is the
coordinate model of the direct sum of multiplicity spaces tensored with
U_k, with the group acting on the vector entries only.
-/

open Representation Module
open scoped DirectSum TensorProduct
namespace OMA.S_mo_366810

variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I]
  {V : I → Type} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
  [∀ k, FiniteDimensional ℂ (V k)]

theorem main :
    ∀ (U : ∀ k, Representation ℂ G (V k)) [∀ k, IsIrreducible (U k)]
    (table : ∀ g : G, ∑ k, (finrank ℂ (V k) : ℂ) * (U k).character g =
      if g = 1 then (Nat.card G : ℂ) else 0)
    (i j : I),
    let X := tprod (U i) (U j)
    let n := fun k => finrank ℂ (IntertwiningMap X (U k))
    let C := (DirectSum.linearEquivFunOnFintype ℂ I
      (fun k => (Fin (n k) → ℂ) ⊗[ℂ] V k)).trans
        (LinearEquiv.piCongrRight fun k =>
          (TensorProduct.comm ℂ (Fin (n k) → ℂ) (V k)).trans
            (TensorProduct.piScalarRight ℂ ℂ (V k) (Fin (n k))))
    (∀ k, (n k : ℂ) = (Nat.card G : ℂ)⁻¹ *
      ∑ g : G, (U k).character g * ((U i).character g⁻¹ * (U j).character g⁻¹)) ∧
    Nonempty (∀ k, Basis (Fin (n k)) ℂ (IntertwiningMap X (U k))) ∧
    ∀ b : ∀ k, Basis (Fin (n k)) ℂ (IntertwiningMap X (U k)),
      ∃ Φ : TensorProduct ℂ (V i) (V j) ≃ₗ[ℂ] (⨁ k, (Fin (n k) → ℂ) ⊗[ℂ] V k),
        (∀ x k a, C (Φ x) k a = b k a x) ∧
        ∀ g x k a, C (Φ (X g x)) k a = U k g (C (Φ x) k a) := by
  sorry

end OMA.S_mo_366810
