import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Unique rational point (the vertex) on the projective cone over a pointless hypersurface
Source: https://mathoverflow.net/questions/209013

The question asks for a variety `X / ℚ` with `X(ℚ) ≠ ∅` that is unirational over
`ℝ` and all finite fields but not over `ℚ`. As noted in the comments, the
projective cone `X = V(f) ⊂ ℙ⁴` over a smooth cubic surface `S = V(f) ⊂ ℙ³`
violating the Hasse principle (`S(ℚ) = ∅`) has the vertex `[0 : 0 : 0 : 0 : 1]`
as its unique `ℚ`-rational point (so `X(ℚ)` is nonempty yet finite, hence `X`
cannot be unirational over `ℚ`).

Answering the author's follow-up ("why would there be no other ℚ-points?"), we
prove for any field `k`, `n : ℕ`, and homogeneous polynomial
`f : MvPolynomial (Fin n) k` of degree `d ≥ 1` with no nontrivial `k`-zero
(`∀ v, eval v f = 0 → v = 0`), that in projective space
`ℙ^n(k) = Projectivization k (Fin (n + 1) → k)`, the cone vanishing locus
`{ p | MvPolynomial.eval (p.rep ∘ Fin.castSucc) f = 0 }` consists solely of the
vertex `[0 : ... : 0 : 1]`.

Credit: @yhay81
-/

namespace OMA.S_mo_209013

/-- The cone vertex `(0, ..., 0, 1) ∈ k^{n+1}`. -/
def coneVertex (k : Type) [Field k] (n : ℕ) : Fin (n + 1) → k :=
  fun i => if i = Fin.last n then 1 else 0

/-- The projective cone vertex `[0 : ... : 0 : 1] ∈ ℙ^n(k)`. -/
def coneVertexPt (k : Type) [Field k] (n : ℕ) : Projectivization k (Fin (n + 1) → k) :=
  Projectivization.mk k (coneVertex k n) (by
    intro h
    have h1 := congrFun h (Fin.last n)
    simp [coneVertex] at h1)

theorem main :
    ∀ (k : Type) [Field k] (n d : ℕ),
      1 ≤ d →
      ∀ (f : MvPolynomial (Fin n) k),
        f.IsHomogeneous d →
        (∀ v : Fin n → k, MvPolynomial.eval v f = 0 → v = 0) →
        ∀ (p : Projectivization k (Fin (n + 1) → k)),
          MvPolynomial.eval (p.rep ∘ Fin.castSucc) f = 0 ↔
            p = coneVertexPt k n := by
  sorry

end OMA.S_mo_209013
