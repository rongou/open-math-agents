import Mathlib

namespace OMA.S_mo_501071

/-- For a trivial `Γ`-action on the classifying groupoid `BG` (with `Γ = G = ZMod 2`),
the descent-data (homotopy fixed point) groupoid `(BG)^{hΓ}` has objects `Γ →* G` with
isomorphisms given by conjugation by `G`, whereas the quotient groupoid `[BG / Γ]` has a
single isomorphism class of objects. The two cannot be equivalent, as their sets of
isomorphism classes are not in bijection. -/
theorem main :
    let G := Multiplicative (ZMod 2)
    let r : (G →* G) → (G →* G) → Prop :=
      fun φ₁ φ₂ => ∃ g : G, ∀ γ : G, g * φ₁ γ = φ₂ γ * g
    ¬ Nonempty (Quot r ≃ Unit) := by
  sorry

end OMA.S_mo_501071
