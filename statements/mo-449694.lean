import Mathlib.Analysis.SpecificLimits.Basic

namespace OMA.S_mo_449694

/-!
# The Canonical Path Method for Continuous-Time Markov Chains on a Countable State Space

This formalization establishes that the weighted canonical path (congestion ratio) method
extends verbatim to continuous-time reversible Markov chains on countably infinite state spaces,
and resolves the unweighted vs. weighted dichotomy on the infinite half-line:

1. (Countable-State-Space Weighted Canonical Path Poincare Inequality) For any state space `S`
   with stationary measure `pi`, conductances `c`, simple finite canonical paths `gamma`, and
   positive finite edge weights `w`, a uniform congestion bound
   `weightedCongestion pi gamma w e <= C * w e * c e` implies the global Poincare inequality
   `varianceSum pi f <= C * dirichletSum c f` for every real-valued function `f : S -> R`.
2. (M/M/1 Birth-Death Chain on `N`) The geometric stationary measure `mm1Pi n = (3/4) * (1/4)^n`
   is a probability measure on `N` and `mm1Cond` is symmetric.
3. (Unweighted Congestion Blow-Up on `N`) With constant edge weight `w = 1`, the canonical path
   congestion along geodesic paths on `N` is unbounded (no finite `C` bounds it).
4. (Uniformly Finite Weighted Congestion and Explicit Poincare Inequality on `N`) With
   exponential edge weight `mm1Weight (u, v) = 2^(min u v)`, the weighted congestion is uniformly
   bounded by `3/4` on all directed edges of `N`, yielding the explicit Poincare inequality
   `varianceSum mm1Pi f <= (3/4) * dirichletSum mm1Cond f` on the countably infinite state space.
-/

/-- A finite list of directed edges forming a path from `x` to `y`. -/
def IsPath {S : Type*} (x y : S) : List (S × S) → Prop
  | [] => x = y
  | (u, v) :: rest => u = x ∧ IsPath v y rest

/-- Total edge weight of a finite directed path. -/
def pathWeight {S : Type*} (w : S × S → ENNReal) (γ : List (S × S)) : ENNReal :=
  (γ.map w).sum

/-- Weighted canonical path congestion through a directed edge `e`. -/
noncomputable def weightedCongestion {S : Type*} (π : S → ENNReal)
    (γ : S → S → List (S × S)) (w : S × S → ENNReal) (e : S × S) : ENNReal :=
  open Classical in
  ∑' x : S, ∑' y : S, if e ∈ γ x y then π x * π y * pathWeight w (γ x y) else 0

/-- Twice the Dirichlet energy `sum_{u,v} c(u,v) (f(u) - f(v))^2` in `ENNReal`. -/
noncomputable def dirichletSum {S : Type*} (c : S × S → ENNReal) (f : S → ℝ) : ENNReal :=
  ∑' u : S, ∑' v : S, c (u, v) * ENNReal.ofReal ((f u - f v) ^ 2)

/-- Twice the stationary variance `sum_{x,y} pi(x) pi(y) (f(x) - f(y))^2` in `ENNReal`. -/
noncomputable def varianceSum {S : Type*} (π : S → ENNReal) (f : S → ℝ) : ENNReal :=
  ∑' x : S, ∑' y : S, π x * π y * ENNReal.ofReal ((f x - f y) ^ 2)

/-- Geometric stationary distribution `pi(n) = (3/4) * (1/4)^n` of an M/M/1 queue on `N`. -/
noncomputable def mm1Pi (n : ℕ) : ENNReal :=
  (3 / 4 : ENNReal) * (1 / 4 : ENNReal) ^ n

/-- Symmetric birth-death conductances `c(k, k+1) = c(k+1, k) = (1/4)^k` on `N`. -/
noncomputable def mm1Cond (e : ℕ × ℕ) : ENNReal :=
  if e.2 = e.1 + 1 then (1 / 4 : ENNReal) ^ e.1
  else if e.1 = e.2 + 1 then (1 / 4 : ENNReal) ^ e.2
  else 0

/-- Unique geodesic directed path from `x` to `y` on `N`. -/
def natGeodesic (x y : ℕ) : List (ℕ × ℕ) :=
  if x ≤ y then
    (List.range (y - x)).map (fun i => (x + i, x + i + 1))
  else
    (List.range (x - y)).map (fun i => (x - i, x - i - 1))

/-- Exponential edge weight `w(u, v) = 2^(min u v)` balancing path length against geometric decay. -/
noncomputable def mm1Weight (e : ℕ × ℕ) : ENNReal :=
  (2 : ENNReal) ^ (min e.1 e.2)

theorem main :
    (∀ (S : Type) (π : S → ENNReal) (c : S × S → ENNReal)
      (γ : S → S → List (S × S)) (w : S × S → ENNReal) (C : ENNReal),
      (∀ x y, IsPath x y (γ x y) ∧ (γ x y).Nodup) →
      (∀ e, 0 < w e ∧ w e ≠ ⊤) →
      (∀ e, weightedCongestion π γ w e ≤ C * w e * c e) →
      ∀ f : S → ℝ, varianceSum π f ≤ C * dirichletSum c f) ∧
    ((∑' n : ℕ, mm1Pi n) = 1 ∧ ∀ u v : ℕ, mm1Cond (u, v) = mm1Cond (v, u)) ∧
    (∀ C : ENNReal, C ≠ ⊤ →
      ∃ k : ℕ, C * mm1Cond (k, k + 1) <
        weightedCongestion mm1Pi natGeodesic (fun _ => 1) (k, k + 1)) ∧
    ((∀ e : ℕ × ℕ, weightedCongestion mm1Pi natGeodesic mm1Weight e ≤
        (3 / 4 : ENNReal) * mm1Weight e * mm1Cond e) ∧
      ∀ f : ℕ → ℝ, varianceSum mm1Pi f ≤ (3 / 4 : ENNReal) * dirichletSum mm1Cond f) := by
  sorry

end OMA.S_mo_449694
