import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Hilbert-space Kunita-Watanabe adjoint identity and covariation inequality

Source: https://mathoverflow.net/questions/286972

Given real Hilbert spaces `U, H`, a `U`-valued martingale `M`, an `H`-valued martingale `N`, and
an operator-valued predictable process `Φ : U →L[ℝ] H`, the asker asks how the Kunita-Watanabe
identity for the scalar covariation `[Φ · M, N]` and the tensor covariation `⟦Φ · M, N⟧`
generalize to Hilbert-space stochastic integration.

This statement formalizes the discrete-time Hilbert-space Kunita-Watanabe identities and
Cauchy-Schwarz bound for increments `ΔM : Fin n → U`, `ΔN : Fin n → H`, and bounded linear
operators `Φ : Fin n → U →L[ℝ] H`:
1. Scalar covariation adjoint identity:
   `[Φ · M, N] = ∑_k ⟪Φ_k ΔM_k, ΔN_k⟫_H = ∑_k ⟪ΔM_k, Φ_k^* ΔN_k⟫_U = [M, Φ^* · N]`.
2. Tensor covariation adjoint identity: for all `h₁, h₂ ∈ H`,
   `∑_k ⟪Φ_k ΔM_k, h₁⟫_H * ⟪ΔN_k, h₂⟫_H = ∑_k ⟪ΔM_k, Φ_k^* h₁⟫_U * ⟪ΔN_k, h₂⟫_H`.
3. Kunita-Watanabe inequality (both total-variation and signed forms):
   `(∑_k |⟪Φ_k ΔM_k, ΔN_k⟫_H|)² ≤ [Φ · M] * [N]` and
   `|[Φ · M, N]|² ≤ [Φ · M] * [N]`.

Credit: @yhay81

Not stated: continuous-time Itō stochastic integral construction and nuclear-operator Bochner
integration for the martingale covariance `Q_s`.
-/

namespace OMA.S_mo_286972

open scoped InnerProductSpace

def quadCovar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (X Y : Fin n → E) : ℝ :=
  ∑ k : Fin n, ⟪X k, Y k⟫_ℝ

def quadVar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (X : Fin n → E) : ℝ :=
  ∑ k : Fin n, ‖X k‖ ^ 2

theorem main :
    ∀ (U H : Type)
      [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (n : ℕ) (Φ : Fin n → U →L[ℝ] H) (ΔM : Fin n → U) (ΔN : Fin n → H),
      quadCovar (fun k => Φ k (ΔM k)) ΔN =
        quadCovar ΔM (fun k => (Φ k).adjoint (ΔN k)) ∧
      (∀ h₁ h₂ : H,
        (∑ k : Fin n, ⟪Φ k (ΔM k), h₁⟫_ℝ * ⟪ΔN k, h₂⟫_ℝ) =
          ∑ k : Fin n, ⟪ΔM k, (Φ k).adjoint h₁⟫_ℝ * ⟪ΔN k, h₂⟫_ℝ) ∧
      (∑ k : Fin n, |⟪Φ k (ΔM k), ΔN k⟫_ℝ|) ^ 2 ≤
        quadVar (fun k => Φ k (ΔM k)) * quadVar ΔN ∧
      |quadCovar (fun k => Φ k (ΔM k)) ΔN| ^ 2 ≤
        quadVar (fun k => Φ k (ΔM k)) * quadVar ΔN := by
  sorry

end OMA.S_mo_286972
