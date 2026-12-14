import Mathlib

/-!
# Is the determinant of cohomology a TQFT?

Source: https://mathoverflow.net/questions/241807

The question asks whether the top exterior power of total complex cohomology extends to an
oriented TQFT. We use the ordinary category of complex vector spaces, with its usual tensor
symmetry, and require the restriction to diffeomorphisms to act by the induced maps on
determinant lines.

We state the necessary symmetry condition on two copies of one manifold. In cohomology
coordinates, a manifold with total Betti number `n` has vector space `Fin n → ℂ`, and its
double has vector space `(Fin 2 × Fin n) → ℂ`. The map for the cylinder of the diffeomorphism
that interchanges the copies must be the exterior power of the block swap. A symmetric
monoidal extension therefore requires an isomorphism from the tensor square of the
determinant line to the determinant line of the double under which this map acts as the
ordinary tensor flip. In particular the condition must hold for `n = 3`, the total Betti
number of the question's example `ℂP²`.
-/

namespace OMA.S_mo_241807

open scoped TensorProduct

/-- The top exterior power of a complex vector space with coordinates indexed by `I`. -/
abbrev DetLine (I : Type) [Fintype I] :=
  ⋀[ℂ]^(Fintype.card I) (I → ℂ)

/-- The permutation of cohomology coordinates interchanging two identical components. -/
def swapComponents (n : ℕ) : Equiv.Perm (Fin 2 × Fin n) :=
  Equiv.prodCongrLeft fun _ => Equiv.swap 0 1

/-- Pullback by the component swap on total cohomology, passed to the determinant line. -/
noncomputable def detSwap (n : ℕ) :
    DetLine (Fin 2 × Fin n) →ₗ[ℂ] DetLine (Fin 2 × Fin n) :=
  exteriorPower.map (Fintype.card (Fin 2 × Fin n))
    (LinearMap.funLeft ℂ ℂ (swapComponents n))

theorem main :
    ∀ n : ℕ, ∃ μ : DetLine (Fin n) ⊗[ℂ] DetLine (Fin n) ≃ₗ[ℂ] DetLine (Fin 2 × Fin n),
      ∀ x y : DetLine (Fin n),
        detSwap n (μ (x ⊗ₜ[ℂ] y)) = μ (y ⊗ₜ[ℂ] x) := by
  sorry

end OMA.S_mo_241807
