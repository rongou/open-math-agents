import Mathlib

/-!
# Counter-examples to the higher dimensional statement of the half-space theorem

Source: https://mathoverflow.net/questions/307380
Credit: @Eloitor

The question asks for an example in some dimension n > 2. We read the subset
Σ ⊂ ℝ^(n+1) as a smooth embedded hypersurface without boundary. As suggested by
the proposed gluing of planes by necks, we take Σ to be connected, since a
disjoint stack of parallel planes at positive integer heights would otherwise
suffice. Properness occurs only in the introductory theorem in dimension two.
-/

namespace OMA.S_mo_307380

open Filter
open scoped ENNReal Topology ContDiff RealInnerProductSpace

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

variable {n : ℕ}

/-- Local regular level sets give embedded hypersurface charts. At each point
the divergence of the local unit normal vanishes. This trace is the sum of
the principal curvatures up to sign, since the normal has constant length one
near the point. The defining function can vary from chart to chart. -/
def IsMinimalHypersurface (S : Set (Ambient n)) : Prop :=
  ∀ x ∈ S, ∃ (U : Set (Ambient n)) (f : Ambient n → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
    (∀ y ∈ U, y ∈ S ↔ f y = 0) ∧
    (∀ y ∈ U, gradient f y ≠ 0) ∧
    LinearMap.trace ℝ (Ambient n)
      (fderiv ℝ (fun y => ‖gradient f y‖⁻¹ • gradient f y) x).toLinearMap = 0

/-- Intrinsic distance on S. Paths stay in S and their lengths are their
total variations for the induced Euclidean metric. -/
noncomputable def intrinsicEDist (S : Set (Ambient n)) (x y : S) : ℝ≥0∞ :=
  ⨅ γ : Path x y, eVariationOn γ Set.univ

/-- Every sequence that is Cauchy for the path distance converges in that distance. -/
def IntrinsicallyComplete (S : Set (Ambient n)) : Prop :=
  ∀ u : ℕ → S,
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, intrinsicEDist S (u i) (u j) < ε) →
    ∃ x : S, Tendsto (fun i => intrinsicEDist S (u i) x) atTop (𝓝 0)

/-- A slab bounds the projection onto its normal from both sides. -/
def InSlab (S : Set (Ambient n)) : Prop :=
  ∃ (v : Ambient n) (a b : ℝ), v ≠ 0 ∧ a < b ∧ ∀ x ∈ S, ⟪v, x⟫ ∈ Set.Icc a b

theorem main :
    ∃ n : ℕ, 2 < n ∧ ∃ S : Set (Ambient n),
      IsConnected S ∧ IsMinimalHypersurface S ∧ IntrinsicallyComplete S ∧
      (∃ (v : Ambient n) (a : ℝ), v ≠ 0 ∧ ∀ x ∈ S, a ≤ ⟪v, x⟫) ∧
      ¬ InSlab S := by
  sorry

end OMA.S_mo_307380

