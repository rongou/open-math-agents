import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Free involution defining the 5-dimensional Dold manifold

Source: https://mathoverflow.net/questions/377691 (question body).

The question defines the 5-dimensional Dold manifold as the quotient `(ℂP² × S¹) / ℤ₂` under
the involution `(z, x) ↦ (z̄, -x)`. We formalize the underlying map on `ℂ³ × S¹` (where
`S¹ = {x : ℂ | ‖x‖ = 1}`): `doldInvolution (z, x) = (fun i => star (z i), -x)` is well-defined
on `ℂ³ × S¹`, continuous, an involution (`τ (τ p) = p`), fixed-point-free (`τ p ≠ p`), and
compatible with complex scaling on the `ℂ³` factor (`star (c • z) = star c • star z`) so it
descends to a fixed-point-free involution on `ℂP² × S¹`.

Credit: @yhay81

Not stated: an explicit 6-dimensional oriented cobordism between the 5-dimensional Dold
manifold and the Wu manifold `SU(3) / SO(3)`.
-/

namespace OMA.S_mo_377691

/-- The unit circle `S¹ ⊂ ℂ`. -/
abbrev S1 : Type := {x : ℂ // ‖x‖ = 1}

/-- The Dold involution `(z, x) ↦ (z̄, -x)` on `ℂ³ × S¹`. -/
def doldInvolution (p : (Fin 3 → ℂ) × S1) : (Fin 3 → ℂ) × S1 :=
  (fun i => star (p.1 i), ⟨-p.2.1, by rw [norm_neg]; exact p.2.2⟩)

/-- The Dold involution on `ℂ³ × S¹` is continuous, an involution, fixed-point-free, and
antilinearly equivariant in the `ℂ³` factor (hence descends to `ℂP² × S¹`). -/
theorem main :
    Continuous doldInvolution ∧
    (∀ p, doldInvolution (doldInvolution p) = p) ∧
    (∀ p, doldInvolution p ≠ p) ∧
    (∀ (c : ℂ) (z : Fin 3 → ℂ) (x : S1),
      (doldInvolution (c • z, x)).1 = star c • (doldInvolution (z, x)).1) := by
  sorry

end OMA.S_mo_377691
