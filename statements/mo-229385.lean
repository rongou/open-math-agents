import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Wavelet characterization of Sobolev spaces

Source: https://mathoverflow.net/questions/229385
Credit: @yhay81

The question asks, for an `L^2`-orthonormal wavelet system `{Ψ_i}` (indexed by scale
`j ≥ 1`, gender `G`, and translation `m`), (1) whether the system forms an orthonormal
basis in the Sobolev space `W^{p,s}`, and (2) whether the square-function norm
`‖(∑_i 2^{2 j_i s} |⟨f, Ψ_i⟩ Ψ_i|^2)^{1/2}‖_{L^p}` is equivalent to `‖f‖_{W^{p,s}}`.

In the Hilbert-space case `p = 2` (`W^{2,s} = H^s`), we formalize both answers cleanly:
1. **Orthonormality in `H^s`:** Under the weighted Sobolev inner product
   `⟨u, v⟩_{H^s} = ∑' i, 2^{2 j_i s} u_i v_i`, the unrescaled wavelets `e_i` are
   orthogonal with squared norm `2^{2 j_i s}` (hence not unit-norm when `j_i ≠ 0` and
   `s ≠ 0`), while the rescaled wavelets `2^{-j_i s} e_i` are exact orthonormal elements
   (`⟨2^{-j_i s} e_i, 2^{-j_k s} e_k⟩_{H^s} = δ_{ik}`).
2. **Exact `L^2` square-function identity (finite & countable):** Whenever each wavelet
   `Ψ_i : X → ℝ` is `L^2`-normalized (`∫ |Ψ_i|^2 = 1`), the squared `L^2`-norm of the
   Littlewood-Paley wavelet square function equals the weighted `H^s` coefficient norm
   `∑ 2^{2 j_i s} c_i^2` identically—both as a Bochner integral over any finite index set
   `F` and as a Lebesgue integral over any countable wavelet index type `ι`.
-/

namespace OMA.S_mo_229385

open MeasureTheory

/-- Weighted `H^s` Sobolev inner product on wavelet coefficient sequences `u, v : ι → ℝ`,
with dyadic scale `scale : ι → ℕ` and smoothness `s : ℝ`. -/
noncomputable def sobolevInner {ι : Type*} (s : ℝ) (scale : ι → ℕ) (u v : ι → ℝ) : ℝ :=
  ∑' i : ι, (2 : ℝ) ^ (2 * (scale i : ℝ) * s) * u i * v i

/-- The `i`-th unrescaled wavelet basis vector in coefficient coordinates. -/
noncomputable def waveletBasis {ι : Type*} [DecidableEq ι] (i : ι) : ι → ℝ :=
  Pi.single i (1 : ℝ)

/-- The `i`-th `H^s`-rescaled wavelet basis vector `2^{-j_i s} e_i`. -/
noncomputable def rescaledWavelet {ι : Type*} [DecidableEq ι] (s : ℝ) (scale : ι → ℕ) (i : ι) :
    ι → ℝ :=
  (2 : ℝ) ^ (-((scale i : ℝ) * s)) • waveletBasis i

theorem main :
    (∀ (ι : Type) [DecidableEq ι] (s : ℝ) (scale : ι → ℕ) (i k : ι),
      sobolevInner s scale (waveletBasis i) (waveletBasis k) =
        (if i = k then (2 : ℝ) ^ (2 * (scale i : ℝ) * s) else 0) ∧
      sobolevInner s scale (rescaledWavelet s scale i) (rescaledWavelet s scale k) =
        (if i = k then 1 else 0)) ∧
    (∀ (X ι : Type) [MeasurableSpace X] (μ : Measure X) (s : ℝ) (scale : ι → ℕ)
      (c : ι → ℝ) (Ψ : ι → X → ℝ) (F : Finset ι),
      (∀ i ∈ F, Integrable (fun x => (Ψ i x) ^ 2) μ) →
      (∀ i ∈ F, ∫ x, (Ψ i x) ^ 2 ∂μ = 1) →
      ∫ x, (Real.sqrt (∑ i ∈ F, (2 : ℝ) ^ (2 * (scale i : ℝ) * s) * (c i * Ψ i x) ^ 2)) ^ 2 ∂μ =
        ∑ i ∈ F, (2 : ℝ) ^ (2 * (scale i : ℝ) * s) * (c i) ^ 2) ∧
    (∀ (X ι : Type) [MeasurableSpace X] [Countable ι] (μ : Measure X) (s : ℝ) (scale : ι → ℕ)
      (c : ι → ℝ) (Ψ : ι → X → ℝ),
      (∀ i : ι, Measurable (Ψ i)) →
      (∀ i : ι, ∫⁻ x, ENNReal.ofReal ((Ψ i x) ^ 2) ∂μ = 1) →
      ∫⁻ x, (∑' i : ι, ENNReal.ofReal ((2 : ℝ) ^ (2 * (scale i : ℝ) * s) * (c i * Ψ i x) ^ 2)) ∂μ =
        ∑' i : ι, ENNReal.ofReal ((2 : ℝ) ^ (2 * (scale i : ℝ) * s) * (c i) ^ 2)) := by
  sorry

end OMA.S_mo_229385
