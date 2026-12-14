import Mathlib

/-!
# Random Walks on Graphs: Cover Time and Time to Visit Every Vertex `π_v C` Times

Problem: `mo-50137`
Reference: https://mathoverflow.net/questions/50137

For a simple random walk on a finite connected graph `G = (V, E)` with stationary
distribution `π_v = deg(v) / ∑_u deg(u)` and cover time `C`, Winkler and Zuckerman
remarked that the blanket time bound `B_δ = O(C)` implies that the expected first time
at which every vertex `v` has been visited at least `π_v C` times is `O(C)`.
-/

namespace OMA.S_mo_50137

open scoped Classical

/-- Whether `w : Fin (t + 1) → Fin n` is a valid walk of length `t` in `G` starting at `v₀`. -/
def IsValidWalk {n t : ℕ} (G : SimpleGraph (Fin n)) (v₀ : Fin n) (w : Fin (t + 1) → Fin n) :
    Prop :=
  w 0 = v₀ ∧ ∀ i : Fin t, G.Adj (w i.castSucc) (w i.succ)

/-- Probability of a walk `w` of length `t` starting at `v₀` under the simple random walk on `G`. -/
noncomputable def walkProb {n t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v₀ : Fin n) (w : Fin (t + 1) → Fin n) : ℝ :=
  if IsValidWalk G v₀ w then
    ∏ i : Fin t, ((G.degree (w i.castSucc) : ℝ)⁻¹)
  else
    0

/-- Number of times vertex `v` is visited by the walk `w` up to step `t`. -/
def visitCount {n t : ℕ} (w : Fin (t + 1) → Fin n) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin (t + 1) => w i = v).card

/-- Stationary distribution `π_v = deg(v) / ∑_u deg(u)` of the simple random walk on `G`. -/
noncomputable def stationaryDist {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : ℝ :=
  (G.degree v : ℝ) / ∑ u : Fin n, (G.degree u : ℝ)

/-- Expected cover time of `G` starting from vertex `v₀`, computed via the tail-sum formula
`∑_{t = 0}^∞ P(τ_cov > t)`. -/
noncomputable def coverTimeFrom {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v₀ : Fin n) : ℝ :=
  ∑' t : ℕ, ∑ w : Fin (t + 1) → Fin n,
    if ∃ v : Fin n, visitCount w v = 0 then walkProb G v₀ w else 0

/-- The cover time `C(G) = max_{v₀} E_{v₀}[τ_cov]` of a nonempty finite graph `G`. -/
noncomputable def coverTime {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  ⨆ v₀ : Fin n, coverTimeFrom G v₀

/-- Expected first time starting from `v₀` that every vertex `v` has been visited at least
`π_v * C` times, computed via the tail-sum formula. -/
noncomputable def expectedProportionalVisitTime {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v₀ : Fin n) (C : ℝ) : ℝ :=
  ∑' t : ℕ, ∑ w : Fin (t + 1) → Fin n,
    if ∃ v : Fin n, (visitCount w v : ℝ) < stationaryDist G v * C then walkProb G v₀ w else 0

theorem main :
    ∃ K : ℝ, 0 < K ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        2 ≤ n →
        G.Connected →
        ∀ v₀ : Fin n,
          expectedProportionalVisitTime G v₀ (coverTime G) ≤ K * coverTime G := by
  sorry

end OMA.S_mo_50137
