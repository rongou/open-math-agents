import Mathlib.Topology.Connected.PathConnected

/-!
# The standard `ℝP² ⊂ ℝP³` does not separate `ℝP³` (disproof of the unoriented claim)

Source: https://mathoverflow.net/questions/442381 (question body and first comment).
Credit: @yhay81

The question asks for a proof of the claim that every closed surface divides a closed
3-manifold `X` into two parts if and only if `H_1(X; ℤ)` is finite. The first comment
refutes this without an orientability hypothesis using the standard embedding
`ℝP² ⊂ ℝP³` (since `H_1(ℝP³; ℤ) ≅ ℤ/2ℤ` is finite, yet `ℝP³ \ ℝP² ≅ ℝ³` is connected).

Here we model `ℝP³` as the quotient of `{x : Fin 4 → ℝ // x ≠ 0}` by nonzero real
scaling with the quotient topology, and `ℝP² ⊂ ℝP³` as the image of the hyperplane
`x 3 = 0`. The statement `main` asserts that `ℝP²` disconnects `ℝP³` (i.e. `¬ IsConnected
RP2Subᶜ`), which is false and refuted by `OMA.disproof`.

Not stated here: the positive theorem for oriented closed surfaces and the homology
characterization `H_1(X; ℤ)` finite.
-/

namespace OMA.S_mo_442381

/-- Nonzero scalar-multiple equivalence on `ℝ⁴ \ {0}`. -/
def projSetoid : Setoid {x : Fin 4 → ℝ // x ≠ 0} where
  r x y := ∃ c : ℝ, c ≠ 0 ∧ x.val = c • y.val
  iseqv :=
    ⟨fun _ => ⟨1, one_ne_zero, by simp⟩,
     fun ⟨c, hc, hxy⟩ => ⟨c⁻¹, inv_ne_zero hc, by rw [hxy, inv_smul_smul₀ hc]⟩,
     fun ⟨c₁, hc₁, hxy⟩ ⟨c₂, hc₂, hyz⟩ =>
       ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, by rw [hxy, hyz, mul_smul]⟩⟩

/-- Real projective 3-space `ℝP³` as the quotient of `ℝ⁴ \ {0}` by nonzero scaling. -/
abbrev RP3 : Type := Quotient projSetoid

/-- The standard hyperplane `ℝP² ⊂ ℝP³` defined by `x 3 = 0`. -/
def RP2Sub : Set RP3 :=
  {p | ∃ x : {v : Fin 4 → ℝ // v ≠ 0}, x.val 3 = 0 ∧ p = Quotient.mk projSetoid x}

theorem main : ¬ IsConnected (RP2Subᶜ : Set RP3) := by
  sorry

end OMA.S_mo_442381
