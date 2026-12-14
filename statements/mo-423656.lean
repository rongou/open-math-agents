import Mathlib
/-! Combinatorial approximation to the integral of a form? https://mathoverflow.net/questions/423656
On the positively oriented unit circle use angular coordinates modulo 2π. An increasing partition of one full turn gives the oriented arcs of a triangulation. For c dθ the preferred unit tangent evaluation is c, while the length-weighted evaluation multiplies it by the angular increment. -/
namespace OMA.S_mo_423656
open Filter Topology

theorem main : ∀ (c : ℝ) (N : ℕ → ℕ) (p : ℕ → ℕ → ℝ), 0 < c →
    (∀ n, 3 ≤ N n) → (∀ n, p n 0 = 0) → (∀ n, p n (N n) = 2 * Real.pi) →
    (∀ n i, i < N n → p n i < p n (i+1)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i < N n, p n (i+1) - p n i < ε) →
    Tendsto (fun n => ∑ _i ∈ Finset.range (N n), c) atTop atTop ∧
    Tendsto (fun n => ∑ i ∈ Finset.range (N n), c * (p n (i+1) - p n i)) atTop
      (𝓝 (∫ _θ in (0 : ℝ)..2 * Real.pi, c)) := by sorry
end OMA.S_mo_423656
