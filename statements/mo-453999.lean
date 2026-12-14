import Mathlib

/-! # What can one say about the Dirichlet problem for Schrödinger equation with negative potential?
https://mathoverflow.net/questions/453999

Uniqueness question, specialized to the analytic simply-connected unit disk.
-/
namespace OMA.S_mo_453999

abbrev Plane := ℝ × ℝ
def disk : Set Plane := {p | p.1 ^ 2 + p.2 ^ 2 < 1}
def circle : Set Plane := {p | p.1 ^ 2 + p.2 ^ 2 = 1}
noncomputable def lap (u : Plane → ℝ) (p : Plane) : ℝ :=
  deriv (deriv (fun x => u (x,p.2))) p.1 + deriv (deriv (fun y => u (p.1,y))) p.2

def Solves (c g u : Plane → ℝ) : Prop :=
  ContinuousOn u (disk ∪ circle) ∧ ContDiffOn ℝ 2 u disk ∧
  (∀ p ∈ disk, lap u p + c p * u p = 0) ∧ Set.EqOn u g circle

theorem main : ∀ (c : Plane → ℝ), (∀ p, 0 < c p) → AnalyticOnNhd ℝ c Set.univ →
    ∀ g : Plane → ℝ, ContinuousOn g circle → ∀ u v, Solves c g u → Solves c g v →
    Set.EqOn u v disk := by sorry
end OMA.S_mo_453999
