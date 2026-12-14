import Mathlib

/-!
# Solving a Certain Constrained Isoperimetric Approximation-Problem
https://mathoverflow.net/questions/204471

Use periodic lifts and the pointwise derivative in the question. The fixed
time factor drops out. For N positive, solve a finite convex least squares
problem on nodes 0 through N with a closing edge and speed inequalities.
Only those N+1 entries of a node array are used. An additive mesh error
is allowed. Shrink the nodes slightly and interpolate at exact speed.
The limit of the nodes determines the only possible optimizer. The
pointwise tangent test on this single limit distinguishes attainment
from nonattainment, without searching over feasible curves.
-/
noncomputable section
namespace OMA.S_mo_204471
open Real Set Filter Topology
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
def T : ℝ := 2 * π
variable {n : ℕ}
def Loop (r : ℝ) (y : ℝ → V n) : Prop :=
  Function.Periodic y T ∧ Differentiable ℝ y ∧ ∀ t, ‖deriv y t‖ = r
def cost (x y : ℝ → V n) : ℝ := ∫ t in (0 : ℝ)..T, dist (x t) (y t) ^ 2
def mesh (N : ℕ) := T / N
def time (N i : ℕ) := (i : ℝ) * mesh N
def box (x : ℝ → V n) := 2 * (‖x 0‖ + T) + T + 1
def Nodes (x : ℝ → V n) (r : ℝ) (N : ℕ) (p : ℕ → V n) : Prop :=
  p N = p 0 ∧ ‖p 0‖ ≤ box x ∧ ∀ i < N, dist (p (i+1)) (p i) ≤ r * mesh N
def score (x : ℝ → V n) (N : ℕ) (p : ℕ → V n) :=
  ∑ i ∈ Finset.range N, mesh N * dist (x (time N i)) (p i) ^ 2
def Fit (x : ℝ → V n) (r : ℝ) (N : ℕ) (p : ℕ → V n) : Prop :=
  Nodes x r N p ∧ ∀ q, Nodes x r N q → score x N p ≤ score x N q + mesh N
def Realizes (r : ℝ) (N : ℕ) (p : ℕ → V n) (z : ℝ → V n) : Prop :=
  Loop r z ∧ ∀ i ≤ N, z (time N i) = (1 - (N : ℝ)⁻¹) • p i
def Optimal (x : ℝ → V n) (r : ℝ) (y : ℝ → V n) :=
  Loop r y ∧ ∀ w, Loop r w → cost x y ≤ cost x w
def B (x : ℝ → V n) := box x + T
def K (x : ℝ → V n) := 4 * B x * (2 + B x / T)
def err (x : ℝ → V n) (N : ℕ) := (2*T*K x + 1) * mesh N

/-- Read a position directly from a finite fit, without an interpolation oracle. -/
def readNode (N : ℕ) (p : ℕ → V n) (t : ℝ) :=
  (1 - (N : ℝ)⁻¹) • p ⌊t / mesh N⌋₊

/-- The two-sided velocity test is performed on just the recovered limit. -/
def Tangents (r : ℝ) (y : ℝ → V n) :=
  ∀ t, ∃ v, ‖v‖ = r ∧ Tendsto (fun h : ℝ => h⁻¹ • (y (t+h) - y t)) (𝓝[≠] 0) (𝓝 v)

/-- A pointwise separation of ε persists over at least this much
squared integral error, with a safety factor of eight. -/
def threshold (ε : ℝ) := min T (ε / 4) * (ε / 2)^2 / 8

theorem main : ∀ (n : ℕ) (s : ℝ) (x : ℝ → V n), s ∈ Icc 0 T → Loop 1 x →
    let r := 1 - s / T
    (∀ N > 0, ∃ p, Fit x r N p) ∧
    (∀ N > 0, ∀ p, Fit x r N p → ∃ z, Realizes r N p z) ∧
    (∀ ε > 0, 0 < threshold ε) ∧ Tendsto mesh atTop (𝓝 0) ∧
    Tendsto (err x) atTop (𝓝 0) ∧
    ∃ y : ℝ → V n, Function.Periodic y T ∧
      (∀ t u, dist (y t) (y u) ≤ r * dist t u) ∧
      (∀ N > 0, ∀ p, Fit x r N p → ∀ z, Realizes r N p z →
        cost x y ≤ cost x z ∧ cost x z ≤ cost x y + err x N) ∧
      (∀ ε > 0, ∀ N > 0, mesh N < ε/2 → err x N < threshold (ε/2) →
        ∀ p, Fit x r N p →
        (∀ t ∈ Icc 0 T, dist (readNode N p t) (y t) < ε) ∧
        ∀ z, Realizes r N p z → ∀ t, dist (z t) (y t) < ε) ∧
      (∀ w, Loop r w → cost x y ≤ cost x w) ∧
      ((∃ w, Optimal x r w) ↔ Tangents r y) ∧
      ∀ w, Optimal x r w ↔ w = y ∧ Tangents r y := by sorry

end OMA.S_mo_204471
