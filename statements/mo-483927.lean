import Mathlib

/-!
# Continuous automorphisms of the complex field

Source: https://mathoverflow.net/questions/483927, the comment by Ali Enayat listing three
facts, fact (2): "If f is a continuous automorphism of the complex field, then f is either the
identity map or the complex-conjugation map".

Conventions: an automorphism of the complex field is a ring isomorphism `ℂ ≃+* ℂ`;
continuity is for the usual topology on `ℂ`; complex conjugation is `starRingEnd ℂ`.

Credit: @yhay81

Not stated: the question itself (a field in `L(ℝ)` isomorphic to `ℂ` with countably infinite
automorphism group), and the comment's facts (1) and (3), the latter needing large cardinals.
This is a side fact used in the comment's argument.
-/

namespace OMA.S_mo_483927

theorem main : ∀ f : ℂ ≃+* ℂ, Continuous f →
    (∀ z, f z = z) ∨ (∀ z, f z = starRingEnd ℂ z) := by
  sorry

end OMA.S_mo_483927
