import Mathlib

/-!
# Equivalence of negative Sobolev norm of derivative to $L^2$-norm

Source: https://mathoverflow.net/questions/156168
Credit: @ogaarden

Setting of the source. `S = (0,1)^2` is the open unit square and
`M = {u ∈ L^2(S) | ∫_S u = 0}`. On `M` one has the `L^2(S)` norm and the norm
`v ↦ ‖Dv‖_{W^{-1,2}(S)}`, where `W^{-1,2}(S)` is the dual of `W^{1,2}_0(S)`:

  `‖Dv‖_{W^{-1,2}(S)} = sup { ⟨Dv, φ⟩ | φ ∈ W^{1,2}_0(S, ℝ²), ‖φ‖_{W^{1,2}(S, ℝ²)} ≤ 1 }`,
  `⟨Dv, φ⟩ = -∫_S v div φ`.

Question: are these two norms equivalent on `M`? (The source notes that the bound
`‖Dv‖_{W^{-1,2}} ≤ C ‖v‖_{L^2}` is easy; the question is the reverse bound.)

Translation notes.

* `W^{1,2}_0(S, ℝ²)` is by definition the closure of `C_c^∞(S, ℝ²)` in `W^{1,2}`, and
  `φ ↦ -∫_S v div φ` is continuous for the `W^{1,2}` norm when `v ∈ L^2(S)`; hence the
  supremum may be taken over smooth vector fields `φ` with compact support inside `S`,
  which is what `testFields` is.
* `‖φ‖_{W^{1,2}}^2 = ∫_S |φ|^2 + Σ_i |∂_i φ|^2` (all first partial derivatives of both
  components), the usual norm. The supremum is a real `sSup`; the set is nonempty
  (`φ = 0`) and, by the easy bound, bounded above.
* "The two norms are equivalent" is stated as: there are constants `0 < c, C` with
  `c ‖v‖_{L^2} ≤ ‖Dv‖_{W^{-1,2}} ≤ C ‖v‖_{L^2}` for every `v ∈ M`. Functions are
  real valued, as in the source.
-/

namespace OMA.S_mo_156168

open MeasureTheory

/-- The plane `ℝ²`. -/
abbrev E := EuclideanSpace ℝ (Fin 2)

/-- The open unit square `S = (0,1)^2`. -/
def S : Set E := {x | ∀ i, 0 < x i ∧ x i < 1}

/-- The space `M`: real `L^2(S)` functions with mean value zero. -/
def M : Set (E → ℝ) :=
  {v | MemLp v 2 (volume.restrict S) ∧ ∫ x in S, v x = 0}

/-- Smooth vector fields with compact support inside `S` (dense in `W^{1,2}_0(S, ℝ²)`). -/
def testFields : Set (E → E) :=
  {φ | ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ S}

/-- `∂_i φ`, the partial derivative of `φ` in the `i`-th coordinate direction. -/
noncomputable def partialDeriv (φ : E → E) (i : Fin 2) (x : E) : E :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- `div φ = Σ_i ∂_i φ_i`. -/
noncomputable def div (φ : E → E) (x : E) : ℝ :=
  ∑ i, partialDeriv φ i x i

/-- `‖φ‖_{W^{1,2}(S, ℝ²)}`. -/
noncomputable def h1Norm (φ : E → E) : ℝ :=
  Real.sqrt (∫ x in S, (‖φ x‖ ^ 2 + ∑ i, ‖partialDeriv φ i x‖ ^ 2))

/-- `‖v‖_{L^2(S)}`. -/
noncomputable def l2Norm (v : E → ℝ) : ℝ :=
  Real.sqrt (∫ x in S, v x ^ 2)

/-- `‖Dv‖_{W^{-1,2}(S)} = sup { -∫_S v div φ | φ ∈ W^{1,2}_0(S,ℝ²), ‖φ‖_{W^{1,2}} ≤ 1 }`. -/
noncomputable def negNorm (v : E → ℝ) : ℝ :=
  sSup {t | ∃ φ ∈ testFields, h1Norm φ ≤ 1 ∧ t = -∫ x in S, v x * div φ x}

/-- The source's question: on `M`, the norms `v ↦ ‖Dv‖_{W^{-1,2}(S)}` and `‖·‖_{L^2(S)}`
are equivalent. -/
theorem main : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ v ∈ M, c * l2Norm v ≤ negNorm v ∧ negNorm v ≤ C * l2Norm v := by
  sorry

end OMA.S_mo_156168
