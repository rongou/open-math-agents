import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Problem mo-236521: Modify Process to a Semimartingale

Given an exponential family of positive likelihood ratios
`L t θ ω = exp (∑ j, γ t θ j * B t ω j + φ t θ)` on a filtered space,
where each log-likelihood `log (L · θ ·)` and deterministic normalizing process `φ · θ`
belong to a real vector space `S` of stochastic processes (such as the space of
semimartingales), we formalize three core structural results:

1. **Minimal semimartingale modification (time-independent `γ`)**: There exist `k ≤ m`,
   deterministic `γ' : Θ → Fin k → ℝ`, and a modified `k`-dimensional process `B'` whose
   coordinates all lie in `S`, preserving the exact exponential family representation
   `L t θ ω = exp (∑ i, γ' θ i * B' t ω i + φ t θ)` with minimal (full-span) parameter
   vectors `Submodule.span ℝ (Set.range γ') = ⊤`.
2. **Full-rank criterion**: If `γ` already spans `Fin m → ℝ`, then every coordinate of
   the original process `B` already lies in `S`.
3. **Time-dependent `γ_t(θ)` modification**: Whenever a finite family `θ₀ : Fin k → Θ`
   globally spans `{γ t θ | θ : Θ}` at every time `t`, there exist deterministic
   `γ' : T → Θ → Fin k → ℝ` and a `k`-dimensional process `B'` with all coordinates in `S`
   preserving `L t θ ω = exp (∑ i, γ' t θ i * B' t ω i + φ t θ)`.
-/

namespace OMA.S_mo_236521

theorem main :
    (∀ {T Ω Θ : Type} {m : ℕ} (S : Submodule ℝ (T → Ω → ℝ))
      (γ : Θ → Fin m → ℝ) (B : T → Ω → Fin m → ℝ) (φ : T → Θ → ℝ)
      (L : T → Θ → Ω → ℝ),
      (∀ t θ ω, L t θ ω = Real.exp ((∑ j : Fin m, γ θ j * B t ω j) + φ t θ)) →
      (∀ θ, (fun t ω => Real.log (L t θ ω)) ∈ S) →
      (∀ θ, (fun t (_ : Ω) => φ t θ) ∈ S) →
      ∃ (k : ℕ) (_ : k ≤ m) (γ' : Θ → Fin k → ℝ) (B' : T → Ω → Fin k → ℝ),
        (∀ t θ ω, L t θ ω = Real.exp ((∑ i : Fin k, γ' θ i * B' t ω i) + φ t θ)) ∧
        (∀ i : Fin k, (fun t ω => B' t ω i) ∈ S) ∧
        Submodule.span ℝ (Set.range γ') = ⊤) ∧
    (∀ {T Ω Θ : Type} {m : ℕ} (S : Submodule ℝ (T → Ω → ℝ))
      (γ : Θ → Fin m → ℝ) (B : T → Ω → Fin m → ℝ) (φ : T → Θ → ℝ)
      (L : T → Θ → Ω → ℝ),
      (∀ t θ ω, L t θ ω = Real.exp ((∑ j : Fin m, γ θ j * B t ω j) + φ t θ)) →
      (∀ θ, (fun t ω => Real.log (L t θ ω)) ∈ S) →
      (∀ θ, (fun t (_ : Ω) => φ t θ) ∈ S) →
      Submodule.span ℝ (Set.range γ) = ⊤ →
      ∀ j : Fin m, (fun t ω => B t ω j) ∈ S) ∧
    (∀ {T Ω Θ : Type} {m k : ℕ} (S : Submodule ℝ (T → Ω → ℝ))
      (γ : T → Θ → Fin m → ℝ) (B : T → Ω → Fin m → ℝ) (φ : T → Θ → ℝ)
      (L : T → Θ → Ω → ℝ) (θ₀ : Fin k → Θ),
      (∀ t θ ω, L t θ ω = Real.exp ((∑ j : Fin m, γ t θ j * B t ω j) + φ t θ)) →
      (∀ θ, (fun t ω => Real.log (L t θ ω)) ∈ S) →
      (∀ θ, (fun t (_ : Ω) => φ t θ) ∈ S) →
      (∀ t θ, γ t θ ∈ Submodule.span ℝ (Set.range (fun i : Fin k => γ t (θ₀ i)))) →
      ∃ (γ' : T → Θ → Fin k → ℝ) (B' : T → Ω → Fin k → ℝ),
        (∀ t θ ω, L t θ ω = Real.exp ((∑ i : Fin k, γ' t θ i * B' t ω i) + φ t θ)) ∧
        (∀ i : Fin k, (fun t ω => B' t ω i) ∈ S)) := by
  sorry

end OMA.S_mo_236521
