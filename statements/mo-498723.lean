import Mathlib

/-! # Two microneighbourhoods are the same (Smooth Infinitesimal Analysis)
Source: https://mathoverflow.net/questions/498723

We use Bell's strict comparison and define the weak comparison negatively:
`weak x y := ¬ strict y x`. No linear-order structure is assumed.
Bell's sign dichotomy for denial-inequality at zero, together with strict
irreflexivity, suffices for the asserted equality of M₂ and M₃.
-/
namespace OMA.S_mo_498723

theorem main :
    ∀ (R : Type*) (zero : R) (strict : R → R → Prop),
      (∀ x, ¬ strict x x) →
      (∀ x, x ≠ zero → strict zero x ∨ strict x zero) →
      {x : R | ¬ (x ≠ zero)} =
        {x : R | (¬ strict x zero) ∧ (¬ strict zero x)} := by
  sorry

end OMA.S_mo_498723
