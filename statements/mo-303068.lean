import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Class group of a 3-dimensional hypersurface singularity

Source: https://mathoverflow.net/questions/303068
Credit: @yhay81

The question considers the affine threefold `X = V(xy + f(z, w)) ⊂ 𝔸⁴` and
observes that by computing partial derivatives, the singular locus of `X`
consists precisely of the points `(0, 0, z, w)` where `(z, w)` is a singular
point of the plane curve `V(f(z, w))`.
We formalize this exact Jacobian characterization over any commutative ring `k`:
for `f : MvPolynomial (Fin 2) k` and
`F = X 0 * X 1 + MvPolynomial.rename (fun i : Fin 2 => Fin.natAdd 2 i) f`,
a point `p : Fin 4 → k` satisfies `F.eval p = 0` and `(pderiv i F).eval p = 0`
for all `i : Fin 4` if and only if `p 0 = 0`, `p 1 = 0`,
`f.eval (fun j => p (Fin.natAdd 2 j)) = 0`, and
`(pderiv j f).eval (fun j => p (Fin.natAdd 2 j)) = 0` for all `j : Fin 2`.
-/

namespace OMA.S_mo_303068

theorem main :
    ∀ (k : Type) [CommRing k] (f : MvPolynomial (Fin 2) k) (p : Fin 4 → k),
      let emb : Fin 2 → Fin 4 := Fin.natAdd 2
      let F : MvPolynomial (Fin 4) k := MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.rename emb f
      (MvPolynomial.eval p F = 0 ∧ ∀ i : Fin 4, MvPolynomial.eval p (MvPolynomial.pderiv i F) = 0) ↔
      (p 0 = 0 ∧ p 1 = 0 ∧
        MvPolynomial.eval (p ∘ emb) f = 0 ∧
        ∀ j : Fin 2, MvPolynomial.eval (p ∘ emb) (MvPolynomial.pderiv j f) = 0) := by
  sorry

end OMA.S_mo_303068
