import Mathlib
/-! # Boundary regularity of solution of linear elliptic PDE
https://mathoverflow.net/questions/71203 -/
namespace OMA.S_mo_71203
open MeasureTheory Set Filter Topology
abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)
noncomputable def δ {N} (Ω : Set (E N)) (x : E N) := Metric.infDist x (frontier Ω)
noncomputable def kernel {N} (Ω : Set (E N)) (a : ℝ) (x y : E N) :=
  (δ Ω x)^(a/2) * (δ Ω y)^(a/2) / (dist x y ^ ((N:ℝ)-a) * (max (dist x y ^ 2) (δ Ω x * δ Ω y))^(a/2))
theorem main : ∀ (N : ℕ) (_ : 0 < N) (Ω : Set (E N)) (_ : IsOpen Ω) (p : E N) (_ : p ∈ frontier Ω)
  (a : ℝ) (_ : 0 < a) (_ : a < 2) (G : E N → E N → ℝ) (c : ℝ) (_ : 0 < c)
  (_ : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → c * kernel Ω a x y ≤ G x y)
  (f u : E N → ℝ) (_ : ContDiff ℝ ⊤ f) (_ : ∀ y ∈ Ω, 0 ≤ f y)
  (_ : ∃ ε > 0, ∀ y ∈ Ω, δ Ω y < ε → f y = 0)
  (K : Set (E N)) (_ : IsCompact K) (_ : K ⊆ Ω) (_ : 0 < ∫ y in K, f y)
  (_ : ∀ x ∈ Ω, IntegrableOn (fun y => G x y * f y) Ω volume)
  (_ : ∀ x ∈ Ω, u x = ∫ y in Ω, G x y * f y) (_ : u p = 0)
  (X : ℕ → E N) (_ : ∀ n, X n ∈ Ω) (_ : Tendsto X atTop (𝓝 p))
  (_ : ∀ n, δ Ω (X n) = dist (X n) p) (t : ℝ) (_ : a/2 < t),
  ¬ ∃ C : ℝ, ∀ᶠ n in atTop, |u (X n) - u p| ≤ C * dist (X n) p ^ t := by sorry
end OMA.S_mo_71203
