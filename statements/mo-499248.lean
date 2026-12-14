import Mathlib.Algebra.Polynomial.Basic

/-! # Disproof of the depth formula for proper morphisms via 𝒪_{ℙ¹}(-1)
Source: https://mathoverflow.net/questions/499248

The question asks whether the depth formula for finite morphisms extends to
proper morphisms `f : X → Y` and coherent sheaves `ℱ`:
`inf_{x ∈ f⁻¹(y)} depth_{𝒪_{X,x}}(ℱ_x) = depth_{𝒪_{Y,y}}((f_* ℱ)_y)`.

As pointed out in the comments and accepted by the author, this fails for the
proper morphism `f : ℙ¹_k → Spec k` and the line bundle `ℱ = 𝒪_{ℙ¹_k}(-1)`:
every stalk of `𝒪(-1)` on the affine chart `U₀ = Spec k[t]` is nonzero and has
finite depth (`0` at the generic point, `1` at closed points), whereas the
pushforward `f_* 𝒪(-1) = H⁰(ℙ¹_k, 𝒪(-1))` vanishes (`0`), hence has infinite
depth over `k` (a `k`-vector space has finite depth if and only if it is nonzero).

Modeling `H⁰(ℙ¹_k, 𝒪(-1))` on the standard two-chart cover `U₀ = Spec k[t]`,
`U₁ = Spec k[u]` (`u = t⁻¹`) by pairs `(p, q) ∈ k[t] × k[u]` satisfying the
gluing relation `p(t) = t⁻¹ q(t⁻¹)` in `k[t, t⁻¹]` (comparing the `t^n`
coefficients for every `n : ℤ`), the depth formula would imply that
`H⁰(ℙ¹_k, 𝒪(-1))` is nontrivial whenever `𝒪(-1)(U₀) ≅ k[t]` is nontrivial.
This statement is false and is disproved in `OMA.disproof`.

Credit: @yhay81
-/

namespace OMA.S_mo_499248

/-- Global sections `H⁰(ℙ¹_k, 𝒪(-1))` on the standard affine cover `U₀ = Spec k[t]`,
`U₁ = Spec k[t⁻¹]`, given by pairs `(p, q) ∈ k[t] × k[t⁻¹]` satisfying `p(t) = t⁻¹ q(t⁻¹)`
at every Laurent degree `n : ℤ`. -/
def GlobalSectionsO_neg1 (k : Type) [Field k] : Type :=
  { pq : Polynomial k × Polynomial k //
    ∀ n : ℤ,
      (if 0 ≤ n then pq.1.coeff n.toNat else 0) =
      (if n ≤ -1 then pq.2.coeff (-1 - n).toNat else 0) }

theorem main :
    ∀ (k : Type) [Field k],
      Nontrivial (Polynomial k) →
      Nontrivial (GlobalSectionsO_neg1 k) := by
  sorry

end OMA.S_mo_499248
