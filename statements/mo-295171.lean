import Mathlib

namespace OMA.S_mo_295171

open Polynomial

/-- For a prime `p`, the scheme-theoretic `p`-torsion kernel `𝔾_a[p]` of the additive
group scheme over `ℤ` (modeling the identity component of the Néron model of an
elliptic curve with additive reduction) has coordinate ring `ℤ[X] / (p X)`.
Its special fiber `(ZMod p)[X] / (p X)` is not finite over `ZMod p` (so `𝔾_a[p]` is not
quasi-finite), and `ℤ[X] / (p X)` has nontrivial `p`-torsion (so `𝔾_a[p]` is not flat
over `ℤ`), whereas its generic fiber `ℚ[X] / (p X)` is 1-dimensional over `ℚ`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      let A := Polynomial ℤ ⧸ Ideal.span {(p : Polynomial ℤ) * X}
      let A_s := Polynomial (ZMod p) ⧸ Ideal.span {(p : Polynomial (ZMod p)) * X}
      let A_η := Polynomial ℚ ⧸ Ideal.span {(p : Polynomial ℚ) * X}
      (¬ Module.Finite (ZMod p) A_s) ∧
      (∃ x : A, x ≠ 0 ∧ (p : ℤ) • x = 0) ∧
      Nonempty (A_η ≃ₐ[ℚ] ℚ) := by
  sorry

end OMA.S_mo_295171
