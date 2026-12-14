import Mathlib

namespace OMA.S_mo_387105

/-- A subfield `K ⊆ ℂ` is an algebraic copy of `ℝ` if `K ≃+* ℝ` and `ℂ = K(i)`. -/
def IsAlgRealCopy (K : Subfield ℂ) : Prop :=
  Nonempty (ℝ ≃+* K) ∧ ∀ z : ℂ, ∃ a b : K, z = (a : ℂ) + (b : ℂ) * Complex.I

/-- The image of `ℝ ⊆ ℂ` under a field automorphism `σ : ℂ ≃+* ℂ`. -/
noncomputable def realImage (σ : ℂ ≃+* ℂ) : Subfield ℂ :=
  (σ.toRingHom.comp (algebraMap ℝ ℂ)).fieldRange

/-- Every algebraic copy of `ℝ` in `ℂ` is the image of `ℝ` under a field automorphism of `ℂ`,
and two automorphisms give the same copy iff they differ by precomposition with complex
conjugation. In particular, if `ℂ` has only one nontrivial automorphism, then `ℝ` is the
unique algebraic copy of `ℝ` in `ℂ`. -/
theorem main :
    (∀ K : Subfield ℂ, IsAlgRealCopy K ↔ ∃ σ : ℂ ≃+* ℂ, realImage σ = K) ∧
    (∀ σ₁ σ₂ : ℂ ≃+* ℂ,
      realImage σ₁ = realImage σ₂ ↔
        σ₂ = σ₁ ∨ σ₂ = Complex.conjAe.toRingEquiv.trans σ₁) ∧
    ((∀ σ : ℂ ≃+* ℂ, σ = RingEquiv.refl ℂ ∨ σ = Complex.conjAe.toRingEquiv) →
      ∀ K : Subfield ℂ, IsAlgRealCopy K → K = (algebraMap ℝ ℂ).fieldRange) := by
  sorry

end OMA.S_mo_387105
