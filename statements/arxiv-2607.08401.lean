import Mathlib

/-!
# Square-root growth of phase modulation for periodic KdV waves

Source: https://arxiv.org/html/2607.08401, the proposed improvement to (1.22).
The localized part of the solution is represented in the moving frame.
The modulation and both of its derivatives are measured in the laboratory
frame, as in the stated bound.
-/

namespace OMA.S_arxiv_2607_08401

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology

def WeakDerivatives (k : ℕ) (f : ℝ → ℝ) (g : Fin (k + 1) → ℝ → ℝ) : Prop :=
  g 0 = f ∧ (∀ j, MemLp (g j) 2 volume) ∧
    ∀ j : Fin k, ∀ ψ : ℝ → ℝ, ContDiff ℝ ⊤ ψ → HasCompactSupport ψ →
      (∫ x, g j.castSucc x * deriv ψ x) = -(∫ x, g j.succ x * ψ x)

noncomputable def sobolevNorm {k : ℕ} (g : Fin (k + 1) → ℝ → ℝ) : ℝ :=
  Real.sqrt (∑ j, (∫ x, g j x ^ 2))

def MovingSolution (c : ℝ) (w : ℝ → ℝ) (g : ℝ → Fin 4 → ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, WeakDerivatives 3 (g t 0) (g t)) ∧
  (∀ (j : Fin 4) (t : ℝ), 0 ≤ t → Tendsto (fun s => eLpNorm (g s j - g t j) 2 volume)
      (𝓝[Set.Ici (0 : ℝ)] t) (𝓝 0)) ∧
  ∀ t ≥ 0,
    let rhs := fun x =>
      c * g t 1 x - w x * g t 1 x - g t 0 x * deriv w x -
        g t 0 x * g t 1 x - g t 3 x
    Tendsto (fun s => eLpNorm (fun x => (g s 0 x - g t 0 x) / (s - t) - rhs x) 2 volume)
      (𝓝[Set.Ici (0 : ℝ) \ {t}] t) (𝓝 0)

theorem main :
    ∀ (w : ℝ → ℝ) (c ℓ a : ℝ), 0 < ℓ → ContDiff ℝ ⊤ w →
      Function.Periodic w ℓ → (∃ x y, w x ≠ w y) →
      (∀ x, c * w x - w x ^ 2 / 2 - deriv (deriv w) x + a = 0) →
      ∀ k : ℕ, ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧
        ∀ (v₀ : ℝ → ℝ) (g₀ : Fin 4 → ℝ → ℝ), WeakDerivatives 3 v₀ g₀ →
          let E₀ := sobolevNorm (fun j : Fin 3 => g₀ j.castSucc)
          E₀ ≤ δ →
          ∃ (g : ℝ → Fin 4 → ℝ → ℝ) (φ : ℝ × ℝ → ℝ),
            g 0 0 =ᵐ[volume] v₀ ∧ MovingSolution c w g ∧
            ContDiffOn ℝ ⊤ φ {xt | 0 ≤ xt.2} ∧
            ∀ t ≥ 0,
              let z := fun x => w (x - c * t) + g t 0 (x - c * t) -
                w (x - c * t + φ (x, t))
              let φx := fun x => deriv (fun y => φ (y, t)) x
              let φt := fun x => derivWithin (fun s => φ (x, s)) (Set.Ici 0) t
              ∃ (gz : Fin 3 → ℝ → ℝ) (gx gt : Fin (k + 1) → ℝ → ℝ),
                WeakDerivatives 2 z gz ∧ WeakDerivatives k φx gx ∧
                WeakDerivatives k φt gt ∧ MemLp (fun x => φ (x, t)) 2 volume ∧
                sobolevNorm gz +
                    Real.sqrt (sobolevNorm gx ^ 2 + sobolevNorm gt ^ 2) +
                    Real.sqrt (∫ x, φ (x, t) ^ 2) / Real.sqrt (1 + t) ≤ M * E₀ := by
  sorry

end OMA.S_arxiv_2607_08401
