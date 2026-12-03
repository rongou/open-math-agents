import Mathlib

/-!
# Separation of the two lowest infinite Chern bands

Source: https://arxiv.org/html/2610.21462, Conjecture 1.

The lattice formula is the Fourier representation of the Bloch fiber
after the unitary conjugation in (3.2). Because the diagonal grows to
infinity and the hopping term is bounded, the fiber has discrete spectrum.
Thus a strict gap between its two lowest eigenvalues counted with
multiplicity is equivalent to simplicity of the lowest eigenvalue.
-/

namespace OMA.S_arxiv_2610_21462

abbrev Lattice := ℤ × ℤ

noncomputable def fiber (B h k₁ k₂ : ℝ) (u : Lattice → ℂ) (j : Lattice) : ℂ :=
  let (m, n) := j
  let phase := Complex.exp (((B * (n : ℝ) : ℝ) : ℂ) * Complex.I)
  ((h ^ 2 * (((m : ℝ) - k₁) ^ 2 + ((n : ℝ) - k₂) ^ 2) : ℝ) : ℂ) * u j +
    (u (m, n - 1) + u (m, n + 1) +
      phase * u (m - 1, n) + (starRingEnd ℂ) phase * u (m + 1, n)) / 2

def IsEigenvector (B h k₁ k₂ E : ℝ) (u : Lattice → ℂ) : Prop :=
  u ≠ 0 ∧ Summable (fun j => ‖u j‖ ^ 2) ∧ ∀ j, fiber B h k₁ k₂ u j = (E : ℂ) * u j

theorem main :
    ∀ B h : ℝ, 0 ≤ B → B < Real.pi → 0 < h →
      ∀ k₁ k₂ : ℝ,
        ∃ (E : ℝ) (u : Lattice → ℂ), IsEigenvector B h k₁ k₂ E u ∧
          (∀ E' v, IsEigenvector B h k₁ k₂ E' v → E ≤ E') ∧
          ∀ v, IsEigenvector B h k₁ k₂ E v → ∃ c : ℂ, ∀ j, v j = c * u j := by
  sorry

end OMA.S_arxiv_2610_21462
