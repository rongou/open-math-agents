import Mathlib

/-!
# Stable sets need not converge under pointwise convergence

Andreea M., MathOverflow 489640, https://mathoverflow.net/questions/489640
(2025-03-18). We use the question's definition by convergence of iterates.
Pietro Majer suggested alternating linear multipliers, and Jaap Eldering
proposed alternating stable dimensions in the same thread. Here the limit
really is discontinuous: it is smooth on each of the two open half-planes
and the separating line. The even and odd stable sets differ in every
neighborhood of the common unique fixed point, not just in dimension.
-/
namespace OMA.S_mo_489640
open Filter Topology
open scoped ContDiff
abbrev Plane := ℝ × ℝ

def stable (f : Plane → Plane) : Set Plane := {p | Tendsto (fun k : ℕ => f^[k] p) atTop (𝓝 0)}

noncomputable def limitMap (p : Plane) : Plane := (-p.1, if p.1 = 0 then 0 else 1)

theorem main : ∃ f : ℕ → Plane → Plane, (∀ n, ContDiff ℝ ∞ (f n)) ∧
    (∀ p, Tendsto (fun n => f n p) atTop (𝓝 (limitMap p))) ∧
    ¬ContinuousAt limitMap 0 ∧ (∀ p, limitMap p = p ↔ p = 0) ∧
    (∀ n p, f n p = p ↔ p = 0) ∧
    (∀ n, stable (f (2*n)) = Set.univ) ∧
    (∀ n, stable (f (2*n+1)) = {p | p.1 = 0}) := by
  sorry
end OMA.S_mo_489640
