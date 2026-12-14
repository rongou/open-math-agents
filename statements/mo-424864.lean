import Mathlib

/-!
# Maximal generalized symmetric groups and the tensor product

Source: https://mathoverflow.net/questions/424864
Credit: @bry789123-star

The post describes the standard unitary representation of the generalized symmetric group
`S(m,n)`: the products of an `n × n` permutation matrix and an `n × n` diagonal matrix with
`m`-th roots of unity as entries, and says that for `m ≥ 1` and `n > 1` "all such unitary
matrices form a finite subgroup of `U(n)` of size `n! m^n`".  That fact is what is stated here.
The post's actual question (whether maximality of `M(m,n₁)` and `M(m,n₂)` implies maximality
of `M(m,n₁n₂)`) is not what is stated.
-/

namespace OMA.S_mo_424864

/-- The set `M(m,n)` of the post: products of an `n × n` permutation matrix and a diagonal
matrix whose diagonal entries are `m`-th roots of unity. -/
def M (m n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {U | ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ),
    (∀ i, d i ^ m = 1) ∧ U = σ.permMatrix ℂ * Matrix.diagonal d}

theorem main : ∀ m n : ℕ, 1 ≤ m → 1 < n →
    ∃ H : Subgroup (Matrix.unitaryGroup (Fin n) ℂ),
      (∀ U : Matrix.unitaryGroup (Fin n) ℂ,
        U ∈ H ↔ (U : Matrix (Fin n) (Fin n) ℂ) ∈ M m n) ∧
      (∀ U ∈ M m n, U ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
      Nat.card H = n.factorial * m ^ n := by
  sorry

end OMA.S_mo_424864
