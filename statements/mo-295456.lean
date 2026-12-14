import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Connected.Basic

/-! # Propagation of Singularities: local-to-global connectedness step along a bicharacteristic
Source: https://mathoverflow.net/questions/295456
Credit: @yhay81

In Hörmander's Propagation of Singularities Theorem (e.g., Raymond p. 83),
one shows that the intersection `F = {t ∈ I | γ(t) ∈ WF(u)}` of the closed
wavefront set with a connected bicharacteristic curve `γ : I → T*M \ 0` is
either empty or all of `I`.

The local contradiction/time-reversal step shows that for every `t₀ ∈ I`,
there is a local radius `δ > 0` such that if ANY point `s ∈ I` with
`|s - t₀| < δ` lies outside `F` (`γ(s) ∉ WF(u)`), then `t₀ ∉ F`
(`γ(t₀) ∉ WF(u)`).

We formalize this local-to-global propagation step on any connected subset
`I ⊆ ℝ` (and in fact any connected subset `I` of a metric space `X`): if
`F ⊆ X` is closed in `X` and satisfies the local regularity-propagation
condition `∀ t₀ ∈ I, ∃ δ > 0, ∀ s ∈ I, dist s t₀ < δ → s ∉ F → t₀ ∉ F`, then:
1. `F ∩ I` is relatively open (hence clopen) in `I`.
2. Either `F ∩ I = ∅` or `I ⊆ F`.
3. In particular, if `∃ s ∈ I, s ∉ F` then `Disjoint F I`, and if
   `∃ t₀ ∈ I, t₀ ∈ F` then `I ⊆ F`.
-/

namespace OMA.S_mo_295456

theorem main :
    ∀ {X : Type*} [MetricSpace X] (I F : Set X),
      IsPreconnected I →
      IsClosed F →
      (∀ t₀ ∈ I, ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ I, dist s t₀ < δ → s ∉ F → t₀ ∉ F) →
      (∃ U : Set X, IsOpen U ∧ F ∩ I = U ∩ I) ∧
      (F ∩ I = ∅ ∨ I ⊆ F) ∧
      ((∃ s ∈ I, s ∉ F) → Disjoint F I) ∧
      ((∃ t₀ ∈ I, t₀ ∈ F) → I ⊆ F) := by
  sorry

end OMA.S_mo_295456
