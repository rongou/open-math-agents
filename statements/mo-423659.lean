import Mathlib

/-!
# Weakly square-integrable families need not admit a weak operator Fourier transform

Source: Ken Wong, https://mathoverflow.net/questions/423659.
Use the complex Hilbert space ℓ²(ℤ) with its entire space as common domain.
The transform of each scalar matrix element is the Plancherel Fourier transform.
The proposed representation already fails for a family of bounded linear operators.
-/
namespace OMA.S_mo_423659
open MeasureTheory FourierTransform
noncomputable section

abbrev H := lp (fun _ : ℤ => ℂ) 2

theorem main : ∃ (T : ℝ → H →L[ℂ] H)
    (h : ∀ u v : H, MemLp (fun t => inner ℂ v (T t u)) 2 volume),
    ¬ ∃ S : ℝ → H →ₗ[ℂ] H, ∀ u v : H,
      (fun k => inner ℂ v (S k u)) =ᵐ[volume]
        (𝓕 ((h u v).toLp (fun t => inner ℂ v (T t u))) : Lp ℂ 2 (volume : Measure ℝ)) := by
  sorry

end
end OMA.S_mo_423659
