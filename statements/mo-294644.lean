import Mathlib

/-! # Interpretation of Hilbert/Frobenius series shift
https://mathoverflow.net/questions/294644

In characteristic zero, encode each homogeneous representation by its Schur
multiplicities, indexed by partitions of the size of the symmetric group.
For degrees below `D`, construct the new degree `k` piece as the direct sum,
over `i < D`, of one copy of the old degree `i` piece per `k`-subset of
`Fin i`. The first assertion verifies its Frobenius series, Schur coordinate
by Schur coordinate. The second assertion rules out an unrestricted shift,
even in the single trivial Schur coordinate of S₁. A formal infinite sum
requires coefficientwise stabilization of its partial sums.
-/
namespace OMA.S_mo_294644
open Polynomial

theorem main :
    (∀ (r D : ℕ) (a : ℕ → Nat.Partition r → ℕ) (lam : Nat.Partition r) (k : ℕ),
      (∑ i ∈ Finset.range D, C (a i lam) * ((X : ℕ[X]) + 1)^i).coeff k =
      ∑ i ∈ Finset.range D, a i lam * i.choose k) ∧
    ¬ (∀ a : ℕ → ℕ, ∃ b : ℕ → ℕ, ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      (∑ i ∈ Finset.range n, C (a i) * ((X : ℕ[X]) + 1)^i).coeff k = b k) := by sorry
end OMA.S_mo_294644
