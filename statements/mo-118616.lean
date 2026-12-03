import Mathlib

/-!
# Left and right cocycles on an abelian group
The question asks whether square-summability of all right differences of f
implies square-summability of all left differences. For an abelian group it
does: the left difference at g is the right difference at g⁻¹. The sums of
squared complex norms express the ℓ₂ conditions.

Source: https://mathoverflow.net/questions/118616
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_118616

theorem main : ∀ (G : Type*) [CommGroup G] (f : G → ℂ),
    (∀ g, Summable fun x : G => ‖f (x*g)-f x‖^2) →
    ∀ g, Summable fun x : G => ‖f (g⁻¹*x)-f x‖^2 := by sorry

end OMA.S_mo_118616