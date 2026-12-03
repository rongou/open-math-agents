import Mathlib

/-!
# Cancellation over moduli in a degree-four Kloosterman sum

Source: https://mathoverflow.net/questions/510780

Here c ∼ C denotes the dyadic interval C ≤ c < 2C. For each fixed positive
integer n the saving and the implied constant may depend on n.
-/

namespace OMA.S_mo_510780

open scoped BigOperators

noncomputable def additiveCharacter (c : ℕ) (a : ZMod c) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (c : ℂ))

noncomputable def sumFour (n c : ℕ) [NeZero c] : ℂ :=
  ∑ x : (ZMod c)ˣ, ∑ y : (ZMod c)ˣ, ∑ z : (ZMod c)ˣ,
    additiveCharacter c ((n : ZMod c) * x.val + y.val + z.val + ((x * y * z)⁻¹).val)

noncomputable def dyadicSum (n C : ℕ) : ℂ :=
  ∑ c ∈ Finset.Ico C (2 * C),
    if hc : c = 0 then 0 else @sumFour n c ⟨hc⟩

theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
        ∀ C : ℕ, 1 ≤ C → ‖dyadicSum n C‖ ≤ K * (C : ℝ) ^ (2 - ε) := by
  sorry

end OMA.S_mo_510780
