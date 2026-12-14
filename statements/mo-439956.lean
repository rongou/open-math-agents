import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Explicit Killing spinor on `S^6 = G_2 / SU(3)` in the `Λ^{0,•}_J` decomposition

Source: https://mathoverflow.net/questions/439956
Credit: @yhay81

On `S^6 = G_2 / SU(3)` with its `G_2`-invariant almost complex structure `J`, the spinor
representation splits as `S = S_+ ⊕ S_-` with `S_+ = Λ^{0,0} ⊕ Λ^{0,2}` (`ℂ × (Fin 3 → ℂ)`)
and `S_- = Λ^{0,1} ⊕ Λ^{0,3}` (`(Fin 3 → ℂ) × ℂ`).

We formalize the explicit algebraic model of the Clifford action and Killing spinor
structure answering both the question and follow-up comment:
1. **Explicit Clifford representation:** defining `c(v) = ε(v) - ι(v̄)` on
   `S = (ℂ × (Fin 3 → ℂ)) × ((Fin 3 → ℂ) × ℂ)`, `c(v)` exchanges `S_+` and `S_-` and
   satisfies the exact Clifford relation `c(v) (c(v) ψ) = -(∑ i, ‖v i‖^2) • ψ`.
2. **`SU(3)` invariance of `Λ^{0,0} ⊕ Λ^{0,3}`:** for every `A ∈ SU(3)` (`A ∈ specialUnitaryGroup (Fin 3) ℂ`),
   `A.det = 1`, so `SU(3)` fixes both `1 ∈ Λ^{0,0}` and `Ω^{0,3} = d z̄_0 ∧ d z̄_1 ∧ d z̄_2 ∈ Λ^{0,3}`,
   yielding the 2-dimensional `SU(3)`-invariant spinor space `a · 1 + b · Ω^{0,3}`.
3. **Both chiral components must be nonzero:** if a nonzero spinor `ψ = (ψ_+, ψ_-)` satisfies
   the Killing spinor equation `∇_v ψ = λ c(v) ψ` (`λ ≠ 0`) for a chirality-preserving
   connection `∇_v` (preserving `S_+` and `S_-`), then both `ψ_+ ≠ 0` and `ψ_- ≠ 0`.
-/

namespace OMA.S_mo_439956

/-- Explicit Clifford action on `S_+ ⊕ S_- = (Λ^{0,0} ⊕ Λ^{0,2}) ⊕ (Λ^{0,1} ⊕ Λ^{0,3})`,
`SU(3)`-invariance of `Λ^{0,0} ⊕ Λ^{0,3}`, and necessity of both `S_+` and `S_-` components
for any nonzero Killing spinor. -/
theorem main :
    let cross : (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun u w i =>
      match i with
      | ⟨0, _⟩ => u 1 * w 2 - u 2 * w 1
      | ⟨1, _⟩ => u 2 * w 0 - u 0 * w 2
      | ⟨2, _⟩ => u 0 * w 1 - u 1 * w 0
    let conjVec : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun v i => star (v i)
    let dot : (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ := fun u w =>
      u 0 * w 0 + u 1 * w 1 + u 2 * w 2
    let cliff : (Fin 3 → ℂ) →
        ((ℂ × (Fin 3 → ℂ)) × ((Fin 3 → ℂ) × ℂ)) →
        ((ℂ × (Fin 3 → ℂ)) × ((Fin 3 → ℂ) × ℂ)) :=
      fun v ⟨⟨α0, α2⟩, ⟨α1, α3⟩⟩ =>
        ⟨⟨-(dot (conjVec v) α1), fun i => cross v α1 i - α3 * conjVec v i⟩,
         ⟨fun i => α0 * v i + cross (conjVec v) α2 i, dot v α2⟩⟩
    (∀ (v : Fin 3 → ℂ) (ψ : (ℂ × (Fin 3 → ℂ)) × ((Fin 3 → ℂ) × ℂ)),
      cliff v (cliff v ψ) =
        (-(dot (conjVec v) v)) • ψ) ∧
    (∀ (v : Fin 3 → ℂ) (ψp : ℂ × (Fin 3 → ℂ)) (ψm : (Fin 3 → ℂ) × ℂ),
      (cliff v (ψp, 0)).1 = 0 ∧ (cliff v (0, ψm)).2 = 0) ∧
    (∀ (A : Matrix.specialUnitaryGroup (Fin 3) ℂ), A.1.det = 1) ∧
    (∀ (D : (Fin 3 → ℂ) →
        ((ℂ × (Fin 3 → ℂ)) × ((Fin 3 → ℂ) × ℂ)) →
        ((ℂ × (Fin 3 → ℂ)) × ((Fin 3 → ℂ) × ℂ)))
      (lam : ℂ) (ψ : (ℂ × (Fin 3 → ℂ)) × ((Fin 3 → ℂ) × ℂ)),
      lam ≠ 0 →
      ψ ≠ 0 →
      (∀ v ψp, (D v (ψp, 0)).2 = 0) →
      (∀ v ψm, (D v (0, ψm)).1 = 0) →
      (∀ v, D v ψ = lam • cliff v ψ) →
      ψ.1 ≠ 0 ∧ ψ.2 ≠ 0) := by
  sorry

end OMA.S_mo_439956
