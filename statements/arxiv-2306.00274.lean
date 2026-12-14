import Mathlib

/-!
# Monotonicity of the dyadic load bound ρ^n (Appendix C)

Source: https://arxiv.org/abs/2306.00274 (Zhisheng Zhao and Debankur Mukherjee, "Optimal Rate-Matrix
Pruning For Large-Scale Heterogeneous Systems"), Appendix C, "Find a Desired Partition (w, v)",
Algorithm "To find a subcritical regime" and the lemma on the monotonicity of ρ^n and ρ̄^n.

Setting. λ(·) is the arrival-rate density on [0, 1] and f(·,·) is the service-rate function on
[0, 1]²; ξ > 0 is the normalising constant. At step n the algorithm cuts [0, 1) into the 2^n dyadic
cells and sets λ_h = (1/ξ) ∫ over the h-th cell of λ, μ*_{h,m} = min of f over the cell (h, m), and
ρ^n_m(p) = Σ_h p_{h,m} λ_h / (μ*_{h,m} / 2^n). P^n_2 is the set of p ∈ [0, 1)^{2^n × 2^n} with unit
row sums and ρ^n_m(p) < 1 for every m. Finally ρ^n = min over P^n_2 of max_m ρ^n_m(p) if P^n_2 ≠ ∅,
and ρ^n = 1 otherwise.

Formalised statement (`main`): if ξ > 0, λ is interval-integrable and nonnegative on [0, 1], and f
is continuous and positive on [0, 1]², then ρ^{n+1} ≤ ρ^n for every n ∈ ℕ.

Modelling notes.
- Cells are indexed from 0: cell h is [h/2^n, (h+1)/2^n), so the paper's [(h−1)/2^n, h/2^n) with
  h ∈ [2^n] is our h − 1. Matrices are functions ℕ → ℕ → ℝ, and only entries with indices < 2^n are
  constrained or used.
- The paper's "min" of f over a half-open cell and "min" over P^n_2 (an open polyhedron) are read
  as infima (`sInf`); the infima need not be attained.
- The paper's standing assumptions on f (positive, Lipschitz) are weakened to continuity and
  positivity on [0, 1]².

Not formalised: the companion claim ρ̄^n ≤ ρ̄^{n+1}, for which the paper only says the proof is
"similar". The ρ argument refines a matrix by halving, which keeps entries inside [0, 1). The ρ̄
direction would need to coarsen a matrix instead, and coarsening can produce an entry equal to 1,
which the strict box [0, 1) excludes. So that half does not follow by the same argument.
-/

namespace OMA.S_arxiv_2306_00274

open MeasureTheory Finset

/-- `λ_h = (1/ξ) ∫_{h/2^n}^{(h+1)/2^n} λ(x) dx` (cells indexed from `0`). -/
noncomputable def cellLam (ξ : ℝ) (lam : ℝ → ℝ) (n h : ℕ) : ℝ :=
  (1 / ξ) * ∫ x in ((h : ℝ) / 2 ^ n)..(((h : ℝ) + 1) / 2 ^ n), lam x

/-- The dyadic cell `[h/2^n, (h+1)/2^n) × [m/2^n, (m+1)/2^n)`. -/
def dcell (n h m : ℕ) : Set (ℝ × ℝ) :=
  Set.Ico ((h : ℝ) / 2 ^ n) (((h : ℝ) + 1) / 2 ^ n) ×ˢ Set.Ico ((m : ℝ) / 2 ^ n) (((m : ℝ) + 1) / 2 ^ n)

/-- `μ*_{h,m} = min` of `f` over the cell. -/
noncomputable def muStar (f : ℝ → ℝ → ℝ) (n h m : ℕ) : ℝ :=
  sInf ((fun q : ℝ × ℝ => f q.1 q.2) '' dcell n h m)

/-- `ρ^n_m(p) = ∑_h p_{h,m} λ_h / (μ*_{h,m} / 2^n)`. -/
noncomputable def rhoM (ξ : ℝ) (lam : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (n : ℕ) (p : ℕ → ℕ → ℝ) (m : ℕ) :
    ℝ :=
  ∑ h ∈ range (2 ^ n), p h m * cellLam ξ lam n h / (muStar f n h m / 2 ^ n)

/-- The polyhedron `P^n_2` of the algorithm. -/
def P2 (ξ : ℝ) (lam : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (n : ℕ) : Set (ℕ → ℕ → ℝ) :=
  {p | (∀ h < 2 ^ n, ∀ m < 2 ^ n, 0 ≤ p h m ∧ p h m < 1) ∧
    (∀ h < 2 ^ n, ∑ m ∈ range (2 ^ n), p h m = 1) ∧ (∀ m < 2 ^ n, rhoM ξ lam f n p m < 1)}

/-- `ρ^n`: `min_{p ∈ P^n_2} max_m ρ^n_m(p)` if `P^n_2 ≠ ∅`, and `1` otherwise. -/
noncomputable def rhoN (ξ : ℝ) (lam : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (n : ℕ) : ℝ :=
  open Classical in
  if (P2 ξ lam f n).Nonempty then
    sInf ((fun p => (range (2 ^ n)).sup' (nonempty_range_iff.mpr (by positivity)) (rhoM ξ lam f n p)) '' P2 ξ lam f n)
  else 1

theorem main :
    ∀ (ξ : ℝ) (lam : ℝ → ℝ) (f : ℝ → ℝ → ℝ), 0 < ξ → IntervalIntegrable lam volume 0 1 →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lam x) →
      ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < f x y) →
      ∀ n : ℕ, rhoN ξ lam f (n + 1) ≤ rhoN ξ lam f n := by
  sorry

end OMA.S_arxiv_2306_00274
