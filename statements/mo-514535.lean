import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Non-coincidence of condensed/Banach Ext with Helemskii's Ext (Phillips's theorem)

Source: https://mathoverflow.net/questions/514535

No: condensed / Banach-space `Ext` does not recover Helemskii's `Ext`, even over the base
Banach algebra `A = ℝ`. In Helemskii's framework every admissible short exact sequence is
continuously split so every Banach space is projective (`Ext¹_Hel = 0`), whereas there exist
non-split short exact sequences of real Banach spaces. In particular, by Phillips's theorem
(proved via Whitley's uncountable almost-disjoint family argument), the closed subspace `c₀(ℕ)`
of sequences tending to `0` is not complemented in `ℓ^∞(ℕ) = (ℕ →ᵇ ℝ)`: there exists no
continuous linear projection `P : (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ)` with range `c₀(ℕ)`.

Credit: @yhay81
-/

open scoped BoundedContinuousFunction

namespace OMA.S_mo_514535

theorem main :
    ¬ ∃ P : (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ),
        (∀ f : ℕ →ᵇ ℝ, Filter.Tendsto (P f) Filter.atTop (nhds 0)) ∧
        (∀ f : ℕ →ᵇ ℝ, Filter.Tendsto f Filter.atTop (nhds 0) → P f = f) := by
  sorry

end OMA.S_mo_514535
