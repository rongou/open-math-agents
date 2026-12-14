import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Orthonormal basis of eigenfunctions from a symmetric injective inverse A⁻¹

Source: https://mathoverflow.net/questions/59448
Credit: @yhay81

The question asks whether the Laplace operator `A = Δ : H²_w(Ω) → L²_w(Ω)` on
a concave polygon admits an orthonormal basis of eigenfunctions in `L²_w(Ω)`
when its inverse `T = A⁻¹ : L²_w(Ω) → L²_w(Ω)` is compact and self-adjoint
(comment 1).

We formalize:
1. **Spectral inversion in arbitrary Hilbert spaces:** if `D ≤ H` is the
   domain of `A : D →ₗ[ℝ] H`, `T : H →ₗ[ℝ] H` is an injective inverse
   (`T x ∈ D` and `A ⟨T x, _⟩ = x`), and `b : OrthonormalBasis ι ℝ H` consists
   of eigenvectors of `T` (`T (b i) = μ i • b i`), then every eigenvalue `μ i`
   is nonzero, every `b i` lies in `D`, and `A ⟨b i, _⟩ = (μ i)⁻¹ • b i`.
2. **Existence for symmetric injective inverses in finite dimension:** for any
   `n`-dimensional real inner product space `E` and symmetric injective inverse
   `T : E →ₗ[ℝ] E` of `A : D →ₗ[ℝ] E`, there exists an orthonormal basis
   `b : OrthonormalBasis (Fin n) ℝ E` of eigenvectors of `A` lying in `D`.
-/

namespace OMA.S_mo_59448

theorem main :
    (∀ (H ι : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (D : Submodule ℝ H) (A : D →ₗ[ℝ] H) (T : H →ₗ[ℝ] H)
      (hTD : ∀ x : H, T x ∈ D),
      Function.Injective T →
      (∀ x : H, A ⟨T x, hTD x⟩ = x) →
      ∀ (e : ι → H) (μ : ι → ℝ),
        Orthonormal ℝ e →
        (∀ i : ι, T (e i) = μ i • e i) →
        ∀ i : ι, μ i ≠ 0 ∧ ∃ (hi : e i ∈ D), A ⟨e i, hi⟩ = (μ i)⁻¹ • e i) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (n : ℕ) (D : Submodule ℝ E) (A : D →ₗ[ℝ] E) (T : E →ₗ[ℝ] E)
      (hTD : ∀ x : E, T x ∈ D),
      Module.finrank ℝ E = n →
      T.IsSymmetric →
      Function.Injective T →
      (∀ x : E, A ⟨T x, hTD x⟩ = x) →
      ∃ (b : OrthonormalBasis (Fin n) ℝ E) (lam : Fin n → ℝ),
        ∀ i : Fin n, ∃ (hi : b i ∈ D), A ⟨b i, hi⟩ = lam i • b i) := by
  sorry

end OMA.S_mo_59448
