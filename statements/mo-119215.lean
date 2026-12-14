import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.Fin

/-!
# Dual of a weighted projective space

Source: https://mathoverflow.net/questions/119215

Classical projective duality between `ℙ(V)` and `ℙ(V^∨)` relies on the bi-equivariance
of the canonical bilinear pairing `⟨v, ξ⟩ = ∑ᵢ vᵢ ξᵢ` under the diagonal `𝔾_m`-action
`λ(t)(vᵢ) = t^(aᵢ) vᵢ`. Over any infinite field `k`, the zero locus `{⟨v, ξ⟩ = 0}` is
preserved by the weighted `𝔾_m`-action `λ(t)` (so that dual points define well-defined
hyperplanes on the weighted projective space `ℙ(a₀, …, a_{n-1})`) if and only if all
weights are equal (`aᵢ = aⱼ` for all `i, j`), i.e., the action `λ` is central (unweighted
projective space).

Credit: @yhay81
-/

namespace OMA.S_mo_119215

/-- Over any infinite field `k`, the zero locus of the canonical pairing `⟨v, ξ⟩ = ∑ᵢ vᵢ ξᵢ`
on `kⁿ × (kⁿ)^∨` is invariant under the diagonal `𝔾_m`-action `λ(t)(vᵢ) = t^(aᵢ) vᵢ` if
and only if all weights `aᵢ` are equal (i.e. `λ` is central). -/
theorem main :
    ∀ (k : Type) [Field k] [Infinite k] (n : ℕ) (a : Fin n → ℕ),
      (∀ (t : k), t ≠ 0 → ∀ (v ξ : Fin n → k),
        (∑ i : Fin n, v i * ξ i = 0) →
        ∑ i : Fin n, (t ^ a i * v i) * ξ i = 0) ↔
      (∀ i j : Fin n, a i = a j) := by
  sorry

end OMA.S_mo_119215
