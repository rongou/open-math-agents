import Mathlib.Data.Complex.Basic

/-!
# Divisors in moduli spaces of pointed rational curves

Source: https://mathoverflow.net/questions/449410, comments of Jason Starr on the question
(the question has no answer). For `x` in `M_{0,n}` and the forgetful maps
`π_{i,j,k,l} : M̄_{0,n} → M̄_{0,4} = ℙ¹`, put `D_{i,j,k,l} = π_{i,j,k,l}⁻¹ (π_{i,j,k,l} x)`.
Starr's comment: for every three-element set `{i,j,k}`, the intersection over all
`l ∉ {i,j,k}` of `D_{i,j,k,l}` is exactly the singleton `{x}`; there are no other points of
`M_{0,n}` in it, and none of the boundary `M̄_{0,n} ∖ M_{0,n}`.
Credit: @yhay81

Conventions. A point of `M_{0,n}` is a configuration of `n` distinct points of `ℙ¹` modulo
Möbius transformations. Here the configurations are taken in the affine chart `ℂ`:
`p q : Fin n → ℂ` injective. The map `π_{i,j,k,l}` on `M_{0,n}` is the cross-ratio
`cr (p i) (p j) (p k) (p l)` with `cr a b c d = ((a - c) * (b - d)) / ((a - d) * (b - c))`.
So `q` lies on `D_{i,j,k,l}` of the point `x = [p]` exactly when the two cross-ratios agree.
Statement: if `i, j, k` are distinct and `cr` of `p` and of `q` agree at every `l ∉ {i,j,k}`,
then a Möbius transformation `z ↦ (a z + b) / (c z + d)` with `a d - b c ≠ 0`, defined at
every `p l`, sends each `p l` to `q l`; that is, `[q] = [p]` in `M_{0,n}`.

Not stated here: the boundary part of the comment (no point of `M̄_{0,n} ∖ M_{0,n}` lies in
the intersection), configurations with a marked point at `∞`, and the other questions of
the post (transversality and dimension of `D_{i,j,k,l} ∩ D_{i',j',k',l'}`).
-/

namespace OMA.S_mo_449410

/-- The cross-ratio `((a - c)(b - d)) / ((a - d)(b - c))`. -/
noncomputable def cr (a b c d : ℂ) : ℂ :=
  ((a - c) * (b - d)) / ((a - d) * (b - c))

/-- Interior part of Starr's comment: equal cross-ratios `cr (p i) (p j) (p k) (p l)` for all
`l ∉ {i, j, k}` force `q` to be the image of `p` under a Möbius transformation. -/
theorem main :
    ∀ (n : ℕ) (p q : Fin n → ℂ), Function.Injective p → Function.Injective q →
      ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
        (∀ l, l ≠ i → l ≠ j → l ≠ k →
          cr (p i) (p j) (p k) (p l) = cr (q i) (q j) (q k) (q l)) →
        ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
          ∀ l, c * p l + d ≠ 0 ∧ q l = (a * p l + b) / (c * p l + d) := by
  sorry

end OMA.S_mo_449410
