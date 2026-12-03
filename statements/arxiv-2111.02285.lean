import Mathlib

/-!
# Uniform convergence and holomorphy of the boundary-flux series

Guang Lin, Zecheng Zhang, and Zhidong Zhang,
*Theoretical and numerical studies of inverse source problem for the linear
parabolic equation with sparse boundary measurements*, Lemma 3.3 (a)–(c).
https://arxiv.org/abs/2111.02285

At a boundary point satisfying Assumption 2.4, the coefficient products are
absolutely summable within and across time intervals. The inner series
converges uniformly on each origin-centered disk away from the spectral
poles and is holomorphic away from those poles. The sum of the time-weighted
inner series is analytic on the right half-plane. The interval index type can
be finite or countably infinite.
-/

namespace OMA.S_arxiv_2111_02285

open Filter Set
open scoped Topology

noncomputable def spectralTerm {I : Type*} (eigenvalue : ℕ → ℝ) (a : I → ℕ → ℝ)
    (k : I) (n : ℕ) (s : ℂ) : ℂ :=
  (a k n : ℂ) * ((eigenvalue n : ℂ) / (s + (eigenvalue n : ℂ)))

def poleFree (eigenvalue : ℕ → ℝ) : Set ℂ := (range fun n => -(eigenvalue n : ℂ))ᶜ

theorem main : ∀ {I : Type*} [Countable I] (eigenvalue : ℕ → ℝ) (a : I → ℕ → ℝ)
    (left right : I → ℝ), (∀ n, 0 < eigenvalue n) → Tendsto eigenvalue atTop atTop →
    (∀ k, 0 ≤ left k ∧ 0 ≤ right k) →
    (∀ k, Summable (fun n => ‖a k n‖)) →
    Summable (fun k => ∑' n, ‖a k n‖) →
    (∀ k (R : ℝ), 0 < R →
      TendstoUniformlyOn (fun N s => ∑ n ∈ Finset.range N, spectralTerm eigenvalue a k n s)
        (fun s => ∑' n, spectralTerm eigenvalue a k n s) atTop (Metric.ball 0 R ∩ poleFree eigenvalue)) ∧
    (∀ k, DifferentiableOn ℂ (fun s => ∑' n, spectralTerm eigenvalue a k n s) (poleFree eigenvalue)) ∧
    AnalyticOnNhd ℂ (fun s => ∑' k,
      (Complex.exp (-(left k : ℂ) * s) - Complex.exp (-(right k : ℂ) * s)) *
        (∑' n, spectralTerm eigenvalue a k n s)) {s | 0 < s.re} := by
  sorry

end OMA.S_arxiv_2111_02285
