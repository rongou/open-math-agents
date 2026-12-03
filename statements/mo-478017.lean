import Mathlib

/-!
# Nonlinear random matrix equations

Source: Paul Deerock, MathOverflow question 478017 (2 September 2024),
https://mathoverflow.net/questions/478017 . Formalization: AndrewG179.

The question asks for some deterministic matrix `C` and column `v` for which
both displayed residuals vanish up to quadratic error in the symmetric,
centered perturbation `D`. We ask for witnesses with both displayed residuals
exactly zero, which in particular works up to the requested error without any
choice of asymptotic scaling or matrix norm. No nonzero, rank or normalization
condition on the unknowns is stated. Matrix dimensions are independent wherever
the products allow, and expectations are taken entry by entry.
-/
namespace OMA.S_mo_478017

open MeasureTheory Matrix

noncomputable def meanM {Ω 𝕜 i j : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (μ : Measure Ω) (F : Ω → Matrix i j 𝕜) : Matrix i j 𝕜 :=
  fun a b => ∫ ω, F ω a b ∂μ

theorem main : ∀ {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m n r : ℕ)
    (P : Ω → Matrix (Fin r) (Fin m) 𝕜) (D : Ω → Matrix (Fin n) (Fin n) 𝕜)
    (x : Ω → Matrix (Fin r) (Fin 1) 𝕜)
    (hP : ∀ i j, Measurable (fun ω => P ω i j)) (hD : ∀ i j, Measurable (fun ω => D ω i j))
    (hx : ∀ i j, Measurable (fun ω => x ω i j))
    (hE : ∀ i j, Integrable (fun ω => ((P ω).transpose * x ω) i j) μ)
    (hED : ∀ i j, Integrable (fun ω => D ω i j) μ)
    (hcenter : meanM μ D = 0) (hsymm : ∀ᵐ ω ∂μ, (D ω).transpose = D ω),
    ∃ (C : Matrix (Fin m) (Fin n) 𝕜) (v : Matrix (Fin n) (Fin 1) 𝕜),
      C * v * v.transpose - meanM μ (fun ω => (P ω).transpose * x ω) * v.transpose -
        meanM μ (fun ω => (P ω).transpose * x ω * v.transpose * D ω) = 0 ∧
      C.transpose * C * v - C.transpose * meanM μ (fun ω => (P ω).transpose * x ω) -
        meanM μ (fun ω => D ω * C.transpose * (P ω).transpose * x ω) = 0 := by
  sorry

end OMA.S_mo_478017
