import Mathlib.Topology.Instances.CantorSet
import Mathlib.Analysis.Complex.Basic

/-! # Openness and density of the complement of the Cantor set in R and C
Source: https://mathoverflow.net/questions/332915 (second comment on the question)

The question asks whether every compact complex manifold admits a dense Stein
open subset as the complement of a divisor; the second comment gives the
example of the complement of the middle-thirds Cantor set `K ⊂ [0, 1]` as a
dense open subset whose complement is not analytic.

We formalize the topological properties of `cantorSet ⊆ ℝ` and its image
`Complex.ofReal '' cantorSet ⊆ ℂ`:
1. `IsClosed cantorSet` and `interior cantorSet = ∅`.
2. `IsOpen cantorSetᶜ` and `Dense cantorSetᶜ` in `ℝ`.
3. `IsOpen ((Complex.ofReal '' cantorSet)ᶜ)` and `Dense ((Complex.ofReal '' cantorSet)ᶜ)` in `ℂ`.

Credit: @yhay81

Not stated: Stein manifold structure, connectedness of `ℙ¹(ℂ) \ K`, or
non-analyticity of `K`.
-/
namespace OMA.S_mo_332915

theorem main :
    (IsClosed cantorSet ∧ interior cantorSet = ∅) ∧
    (IsOpen cantorSetᶜ ∧ Dense cantorSetᶜ) ∧
    (IsOpen (Complex.ofReal '' cantorSet)ᶜ ∧ Dense (Complex.ofReal '' cantorSet)ᶜ) := by
  sorry

end OMA.S_mo_332915
