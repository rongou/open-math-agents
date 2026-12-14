import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Disconnectedness of `Spec(R ⊗_K K̄)` when `R` contains a nontrivial finite separable extension of `K`

Source: https://mathoverflow.net/questions/295856

Credit: @yhay81

The question asks why Ofer Gabber remarked during Tsuji's talk that the residue field `k`
must be algebraically closed for `Spec(A ⊗_{𝒪_K} 𝒪_{K̄})` (and its generic fiber
`Spec(A[1/π] ⊗_K K̄)`) to be connected so that the geometric fundamental group makes sense.

As explained in the accepted comment: if `k` is not algebraically closed, one can take a
nontrivial finite separable (unramified) extension `K'/K` inside `R = A[1/π]`, and then
scalar extension to an algebraically closed field `L` over `K` (such as `K̄`) contains
`L ⊗_K K'`, which splits off a nontrivial idempotent and forces `Spec(L ⊗_K R)` to be
disconnected.

We prove this in full generality: for any field `K`, nontrivial finite separable field
extension `K'/K` (`2 ≤ Module.finrank K K'`), algebraically closed extension `L/K`, and
nontrivial commutative `K'`-algebra `R`, the base change `L ⊗[K] R` has disconnected prime
spectrum (`¬ ConnectedSpace (PrimeSpectrum (L ⊗[K] R))`).
-/

namespace OMA.S_mo_295856

open scoped TensorProduct

theorem main :
    ∀ (K K' L R : Type)
      [Field K] [Field K'] [Algebra K K'] [Module.Finite K K'] [Algebra.IsSeparable K K']
      [Field L] [Algebra K L] [IsAlgClosed L]
      [CommRing R] [Nontrivial R] [Algebra K' R] [Algebra K R] [IsScalarTower K K' R],
      2 ≤ Module.finrank K K' →
      ¬ ConnectedSpace (PrimeSpectrum (L ⊗[K] R)) := by
  sorry

end OMA.S_mo_295856
