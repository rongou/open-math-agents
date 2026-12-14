import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Definition clarification: "regular directed distributions"

Source: https://mathoverflow.net/questions/426112
Credit: @yhay81

When defining the wave front set of a distribution `T ∈ D'(ℝ)`, one multiplies `T` by a
compactly supported smooth test function `f ∈ C_c^∞(ℝ)` and takes the Fourier transform
`F(fT)`. As explained in the accepted comment, because `f` has compact support `K`, the
product `fT` defined by `⟨fT, φ⟩ = ⟨T, f · φ⟩` has support contained in `K`, extends
continuously to all smooth (in particular Schwartz) functions `φ`, and its Fourier transform
`F(fT)(ξ) = ⟨T, x ↦ f(x) exp(-i x ξ)⟩` satisfies the Paley-Wiener-Schwartz polynomial
growth bound `|F(fT)(ξ)| ≤ C' (1 + |ξ|)^m`.
-/

namespace OMA.S_mo_426112

theorem main :
    ∀ (K : Set ℝ) (m : ℕ) (C B : ℝ)
      (T : (ℝ → ℂ) →ₗ[ℂ] ℂ) (f : ℝ → ℂ),
      0 ≤ C →
      0 ≤ B →
      ContDiff ℝ (⊤ : ℕ∞) f →
      (∀ x, x ∉ K → f x = 0) →
      (∀ k ≤ m, ∀ x ∈ K, ‖iteratedDeriv k f x‖ ≤ B) →
      (∀ (φ : ℝ → ℂ) (M : ℝ), 0 ≤ M → ContDiff ℝ (⊤ : ℕ∞) φ →
        (∀ x, x ∉ K → φ x = 0) →
        (∀ k ≤ m, ∀ x ∈ K, ‖iteratedDeriv k φ x‖ ≤ M) →
        ‖T φ‖ ≤ C * M) →
      -- (1) Support of fT is contained in K
      (∀ φ : ℝ → ℂ, (∀ x ∈ K, φ x = 0) → T (fun x => f x * φ x) = 0) ∧
      -- (2) fT extends continuously to all smooth (and hence Schwartz) functions φ
      (∀ (φ : ℝ → ℂ) (M : ℝ), 0 ≤ M → ContDiff ℝ (⊤ : ℕ∞) φ →
        (∀ k ≤ m, ∀ x ∈ K, ‖iteratedDeriv k φ x‖ ≤ M) →
        ‖T (fun x => f x * φ x)‖ ≤ (C * 2 ^ m * B) * M) ∧
      -- (3) Paley-Wiener-Schwartz polynomial bound on the Fourier transform F(fT)(ξ)
      (∀ ξ : ℝ,
        ‖T (fun x => f x * Complex.exp (-Complex.I * ((x : ℂ) * (ξ : ℂ))))‖ ≤
          (C * 2 ^ m * B) * (1 + |ξ|) ^ m) := by
  sorry

end OMA.S_mo_426112
