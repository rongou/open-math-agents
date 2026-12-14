import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Trace of a nilpotent matrix over a commutative ring is nilpotent

Source: https://mathoverflow.net/questions/408862 (question body, second question, specialized
to an ordinary commutative ring $R$ and a finitely generated free $R$-module $P = R^n$:
"Suppose $f$ is nilpotent as an endomorphism of $P$. Is $\operatorname{tr}(f)$ nilpotent?")

For a commutative ring `R`, `n : ℕ`, and an `n × n` matrix `M : Matrix (Fin n) (Fin n) R`,
`IsNilpotent M` means $M^k = 0$ for some $k \in \mathbb{N}$, and `Matrix.trace M` is the ordinary
trace $\sum_i M_{i,i} \in R$. The theorem states that if `M` is nilpotent, then `Matrix.trace M`
is nilpotent in `R`.

Credit: @yhay81

Not stated here: general commutative ring spectra ($E_2$ or $E_\infty$), topological Hochschild
homology $\mathrm{THH}(R)$, perfect module spectra, or the first question of the post.
-/

namespace OMA.S_mo_408862

/-- Over any commutative ring `R`, the trace of a nilpotent `n × n` matrix is nilpotent. -/
theorem main :
    ∀ (R : Type) [CommRing R] (n : ℕ) (M : Matrix (Fin n) (Fin n) R),
      IsNilpotent M → IsNilpotent (Matrix.trace M) := by
  sorry

end OMA.S_mo_408862
