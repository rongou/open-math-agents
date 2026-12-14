import Mathlib

/-!
# Closedness of subgroup corresponding to semi-simple real Lie subalgebra

Source: https://mathoverflow.net/questions/422122
Asked by asv.

The question asks whether every semisimple real Lie subalgebra of
`gl(n, ℝ)` is the Lie algebra of a connected closed subgroup of `GL(n, ℝ)`.

The sentence beginning with «for any semi-simple (real) Lie subalgebra»
uses real square matrices of size `n`. We index them by `Fin n` for
`n : ℕ` and equip them with the commutator bracket. Semisimplicity is
Mathlib's `LieAlgebra.IsSemisimple`. The question specifies no lower
bound on `n`.

The phrase «connected closed Lie subgroup» uses the usual real topology
on the invertible matrices, represented by Mathlib's topology on
matrix units. Inversion is continuous in the matrix entries on this
locus. A closed subgroup is an embedded matrix Lie subgroup by the
closed subgroup theorem. In «Lie(K) = k», the Lie algebra is taken
inside the matrix algebra. Its standard characterization is that a
matrix `X` belongs to it exactly when `exp(t • X)` lies in `K` for
every real `t`.

Numerical controls used the 40th-order matrix exponential series at
`t = 0, ±0.3, ±1`. In sizes zero and one, the zero matrix gave the
identity, and the scalar matrix `[1]` left the identity subgroup for
the sampled nonzero times. In size two, four trace-zero matrices gave
determinants within `5 × 10⁻¹⁶` of one, while the exponential of
`t • diag(1, 0)` gave determinant `exp(t)` to the tested precision.

Not stated here: the request for a reference, which is bibliographical.
-/

namespace OMA.S_mo_422122

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

instance (n : ℕ) : LieRing (Mat n) := LieRing.ofAssociativeRing

abbrev GLn (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℝ

/-- The Lie algebra of a closed matrix subgroup, viewed as a set of matrices. -/
def lieAlgebra {n : ℕ} (K : Subgroup (GLn n)) : Set (Mat n) :=
  {X | ∀ t : ℝ, NormedSpace.exp (t • X) ∈
    (fun g : GLn n => (g : Mat n)) '' (K : Set (GLn n))}

theorem main :
    ∀ (n : ℕ) (k : LieSubalgebra ℝ (Mat n)),
      LieAlgebra.IsSemisimple ℝ k →
        ∃ K : Subgroup (GLn n),
          IsConnected (K : Set (GLn n)) ∧ IsClosed (K : Set (GLn n)) ∧
            lieAlgebra K = (k : Set (Mat n)) := by
  sorry

end OMA.S_mo_422122
