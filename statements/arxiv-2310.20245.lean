import Mathlib

/-!
# The edge constraint reduction preserves factor feasibility

Yuni Iwamasa, Yusuke Kobayashi and Kenjiro Takazawa,
*Finding a Maximum Restricted t-Matching via Boolean Edge-CSP*, Claim 3.3.
https://arxiv.org/abs/2310.20245

The edge-disjoint forbidden subgraphs are represented by separate edge
types, with a residual type for all other edges. The reduction replaces
each forbidden block by a star with t parallel edges per block vertex.
An allowed degree vector at a star center is one realized by a proper
subset of the replaced edges respecting the vertex bounds. A feasible
selection in the reduced graph exists exactly when the original graph
has a forbidden-subgraph-free b-factor.
-/

namespace OMA.S_arxiv_2310_20245

def degree {V E : Type*} (incident : E → V → Bool) (F : Finset E) (v : V) : ℕ :=
  (F.filter fun e => incident e v).card

def starDegree {V : Type*} {t : ℕ} (inside : V → Bool)
    (star : {v : V // inside v = true} → Finset (Fin t)) (v : V) : ℕ :=
  if h : inside v = true then (star ⟨v, h⟩).card else 0

theorem main : ∀ {V D K : Type*} {E : K → Type*} [Fintype K] [∀ k, Fintype (E k)]
    (t : ℕ) (b : V → ℕ) (inside : K → V → Bool) (residual : D → V → Bool)
    (incident : (k : K) → E k → V → Bool)
    (supported : ∀ k e v, incident k e v = true → inside k v = true)
    (bounded : ∀ v, b v ≤ t),
    (∃ (d : Finset D) (star : (k : K) → {v : V // inside k v = true} → Finset (Fin t)),
      (∀ v, degree residual d v + ∑ k, starDegree (inside k) (star k) v = b v) ∧
      (∀ k, ∃ F : Finset (E k), F ≠ Finset.univ ∧
        (∀ v, degree (incident k) F v ≤ b v) ∧
        (∀ v, degree (incident k) F v = starDegree (inside k) (star k) v))) ↔
    (∃ (d : Finset D) (F : (k : K) → Finset (E k)),
      (∀ k, F k ≠ Finset.univ) ∧
      (∀ v, degree residual d v + ∑ k, degree (incident k) (F k) v = b v)) := by
  sorry

end OMA.S_arxiv_2310_20245
