import Mathlib

namespace OMA.S_arxiv_2508_09609

open Filter MeasureTheory
open scoped BigOperators ContDiff Topology

abbrev Space := Fin 3 → ℝ

noncomputable def coordDeriv (i : Fin 3) (f : Space → Space) (x : Space) : Space :=
  fderiv ℝ f x (Pi.single i 1)

noncomputable def mixedDeriv (indices : List (Fin 3)) (f : Space → Space) :
    Space → Space :=
  indices.foldr coordDeriv f

def SpatiallySquareIntegrable (n : ℕ) (u : Space → Space) : Prop :=
  ∀ (k : ℕ), k ≤ n → ∀ indices : Fin k → Fin 3,
    MemLp (mixedDeriv (List.ofFn indices) u) 2 volume

/-- Sum of squared L² norms of the ordered coordinate derivatives through
order three, an equivalent squared H³ norm. -/
noncomputable def h3Energy (u : Space → Space) : ℝ :=
  ∑ k : Fin 4, ∑ indices : Fin k.val → Fin 3,
    ∫ x, ∑ j : Fin 3, (mixedDeriv (List.ofFn indices) u x j)^2

noncomputable def divergence (u : Space → Space) (x : Space) : ℝ :=
  ∑ i, coordDeriv i u x i

noncomputable def pressureGrad (p : Space → ℝ) (x : Space) : Space :=
  fun i => fderiv ℝ p x (Pi.single i 1)

def IsGlobalSolution (initial : Space → Space)
    (u : ℝ → Space → Space) (p : ℝ → Space → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ × Space => u z.1 z.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
  ContDiffOn ℝ ∞ (fun z : ℝ × Space => p z.1 z.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
  (∀ t > 0, SpatiallySquareIntegrable 3 (u t)) ∧
  (∀ T > 0, ∃ C : ℝ, ∀ t ∈ Set.Ioc 0 T, h3Energy (u t) ≤ C) ∧
  Tendsto (fun t => ∫ x, ∑ i : Fin 3, (u t x i - initial x i)^2)
    (𝓝[Set.Ioi 0] 0) (𝓝 0) ∧
  ∀ t > 0, ∀ x : Space, divergence (u t) x = 0 ∧
    deriv (fun s => u s x) t +
      (∑ i : Fin 3, (u t x i) • coordDeriv i (u t) x) -
      coordDeriv 0 (coordDeriv 0 (u t)) x + pressureGrad (p t) x = 0

/-- Small-data global existence on ℝ³ for the one-directional Navier–Stokes
equation (1.4) in https://arxiv.org/abs/2508.09609. This is the global
existence problem preceding the vanishing-viscosity question, posed for
smooth initial velocities with square-integrable spatial derivatives. See
also Lin, Wu and Zhu, https://doi.org/10.1137/22M1471274. -/
theorem main : ∃ ε : ℝ, 0 < ε ∧ ∀ initial : Space → Space,
    ContDiff ℝ ∞ initial → (∀ n, SpatiallySquareIntegrable n initial) →
    (∀ x, divergence initial x = 0) → h3Energy initial < ε^2 →
    ∃ (u : ℝ → Space → Space) (p : ℝ → Space → ℝ),
      IsGlobalSolution initial u p := by
  sorry

end OMA.S_arxiv_2508_09609
