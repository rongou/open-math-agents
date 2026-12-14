import Mathlib

namespace OMA.S_mo_154605

/-- The complex Stiefel manifold `V_k(ℂ^n)` of orthonormal `k`-frames in `ℂ^n`. -/
def Stiefel (n k : ℕ) : Type :=
  { A : Matrix (Fin n) (Fin k) ℂ // A.conjTranspose * A = 1 }

/-- The equivalence relation on `V_k(ℂ^n)` induced by the scalar action of the unit circle `𝕋`. -/
def stiefelSetoid (n k : ℕ) : Setoid (Stiefel n k) where
  r A B := ∃ z : ℂ, ‖z‖ = 1 ∧ B.1 = z • A.1
  iseqv := by
    refine ⟨fun A => ⟨1, by simp, by simp⟩, ?_, ?_⟩
    · rintro A B ⟨z, hz, hB⟩
      refine ⟨z⁻¹, by simp [hz], ?_⟩
      have hz0 : z ≠ 0 := by intro h; simp [h] at hz
      rw [hB, smul_smul, inv_mul_cancel₀ hz0, one_smul]
    · rintro A B C ⟨z, hz, hB⟩ ⟨w, hw, hC⟩
      refine ⟨w * z, by simp [hz, hw], ?_⟩
      rw [hC, hB, smul_smul]

/-- The complex projective Stiefel manifold `PV_k(ℂ^n) = V_k(ℂ^n) / 𝕋`. -/
def ProjStiefel (n k : ℕ) : Type :=
  Quotient (stiefelSetoid n k)

noncomputable instance (n k : ℕ) : TopologicalSpace (Stiefel n k) :=
  instTopologicalSpaceSubtype

noncomputable instance (n k : ℕ) : TopologicalSpace (ProjStiefel n k) :=
  instTopologicalSpaceQuotient

/-- For `1 ≤ k ≤ n`, the complex projective Stiefel manifold `PV_k(ℂ^n)` admits a
topological embedding into `ℝ^(2 * k * n^2)`. -/
theorem main : ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
    ∃ f : ProjStiefel n k → (Fin (2 * k * n ^ 2) → ℝ), Topology.IsEmbedding f := by
  sorry

end OMA.S_mo_154605
