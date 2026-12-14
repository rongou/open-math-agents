import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Twisted left-regular operator preserves the ℓ² inner product

Source: https://mathoverflow.net/questions/393712 (question body: the assertion that for each
`k ∈ G`, the twisted left-regular operator `λ_v(k)` defined by
`(λ_v(k) ξ)(l) = v(l⁻¹, k) ξ(k⁻¹ l)` is a unitary operator).

Conventions: we specialize to the case of a finite group `G` and `M = ℂ` acting on `ℋ = ℂ`
(so `ℓ²(G, ℂ)` is `G → ℂ` with inner product `∑ l : G, star (ξ l) * η l`, and a unitary-valued
map `v : G × G → ℂ` satisfies `‖v (a, b)‖ = 1` for all `a, b ∈ G`). We state that `λ_v k`
preserves this inner product for all `k : G` and `ξ, η : G → ℂ`.

Credit: @yhay81

Not stated here: the main question about factoriality or center of the twisted crossed product
von Neumann algebra `M ⋊_(σ, v) G` for an infinite discrete group `G` and general tracial von
Neumann algebra `M`.
-/

namespace OMA.S_mo_393712

/-- The twisted left-regular operator `(λ_v k ξ) l = v (l⁻¹, k) * ξ (k⁻¹ * l)`. -/
def twistedLeftReg {G : Type} [Group G] (v : G × G → ℂ) (k : G) (ξ : G → ℂ) (l : G) : ℂ :=
  v (l⁻¹, k) * ξ (k⁻¹ * l)

/-- For any finite group `G` and unit-modulus function `v : G × G → ℂ`, the twisted left-regular
operator `twistedLeftReg v k` preserves the standard `ℓ²(G)` inner product. -/
theorem main :
    ∀ (G : Type) [Group G] [Fintype G] (v : G × G → ℂ),
      (∀ a b : G, ‖v (a, b)‖ = 1) →
        ∀ (k : G) (ξ η : G → ℂ),
          ∑ l : G, star (twistedLeftReg v k ξ l) * twistedLeftReg v k η l =
            ∑ l : G, star (ξ l) * η l := by
  sorry

end OMA.S_mo_393712
