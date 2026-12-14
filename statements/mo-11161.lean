import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.Perm

/-! # Unitarity, group closure, and order of the complex reflection group G(l, 1, n)
Source: https://mathoverflow.net/questions/11161 (question body, second paragraph)

The question introduces the complex reflection group `S_n ≀ C_ℓ` (also denoted
`G(ℓ, 1, n)`) as the group of `n × n` monomial matrices whose nonzero entries
are `ℓ`-th roots of unity in `ℂ`.

We define `monomialMat d σ` for `d : Fin n → rootsOfUnity ℓ ℂ` and
`σ : Equiv.Perm (Fin n)` by `(monomialMat d σ) i j = if j = σ i then d i else 0`,
and let `monomialGroup ℓ n` be the set of all such `n × n` complex matrices.
For any positive `ℓ` (`[NeZero ℓ]`) and any `n : ℕ`, we prove:
1. Every `A ∈ monomialGroup ℓ n` is unitary (`Aᴴ * A = 1 ∧ A * Aᴴ = 1`).
2. `monomialGroup ℓ n` contains `1` and is closed under matrix multiplication
   and conjugate transpose (inverse).
3. `Nat.card (monomialGroup ℓ n) = ℓ ^ n * n.factorial`.

Credit: @yhay81

Not stated: Ariki-Koike algebras, cyclotomic q-Schur algebras, or decomposition
of projective modules.
-/
namespace OMA.S_mo_11161

def monomialMat {ℓ n : ℕ} (d : Fin n → rootsOfUnity ℓ ℂ) (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if j = σ i then ((d i : ℂˣ) : ℂ) else 0

def monomialGroup (ℓ n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | ∃ (d : Fin n → rootsOfUnity ℓ ℂ) (σ : Equiv.Perm (Fin n)), A = monomialMat d σ}

theorem main :
    ∀ (ℓ n : ℕ) [NeZero ℓ],
      (∀ A ∈ monomialGroup ℓ n, A.conjTranspose * A = 1 ∧ A * A.conjTranspose = 1) ∧
      (1 ∈ monomialGroup ℓ n) ∧
      (∀ A ∈ monomialGroup ℓ n, ∀ B ∈ monomialGroup ℓ n, A * B ∈ monomialGroup ℓ n) ∧
      (∀ A ∈ monomialGroup ℓ n, A.conjTranspose ∈ monomialGroup ℓ n) ∧
      Nat.card (monomialGroup ℓ n) = ℓ ^ n * n.factorial := by
  sorry

end OMA.S_mo_11161
