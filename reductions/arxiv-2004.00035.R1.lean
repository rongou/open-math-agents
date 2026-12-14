-- Credit: @MBimrose
-- Reduction arxiv-2004.00035.R1 of "Dense induced subgraphs of dense bipartite graphs"
-- (Rose McCarty, arXiv:2004.00035, Conjecture 4).
--
-- The target is: there is `f : ℕ → ℕ → ℕ` so that every bipartite graph of average degree at least
-- `f t k` contains a `K_{t,t}`-subgraph or an induced subgraph of average degree at least `t` and
-- girth at least `k`.
--
-- This reduction splits the target at the seam where the literature stops:
--   H1: the finite window `4 ≤ k ≤ 6`. Its `k = 6` case is Theorem 1 of the paper (proved there,
--       with an explicit but enormous `f`); `k = 4, 5` are the intermediate girth windows that the
--       same dense-subgraph argument is expected to reach. Nothing here is claimed to be new.
--   H2: the tail `7 ≤ k`, which is the genuinely open content of Conjecture 4 (the paper proves
--       Conjecture 4 only for approximately regular graphs, Theorem 2, and that regular case is NOT
--       assumed here).
-- The assembly below is proved outright: from a window function and a tail function one takes
-- `f t k = f₁ t k + f₂ t k` and splits on `k ≤ 6`. So this reduction is a strict weakening of the
-- target and claims nothing about either half.
--
-- Reused work, by path: `OMAStatements/S_arxiv_2004_00035.lean` (the statement and `avgDegree`);
-- the split point `k = 6` is Theorem 1 of arXiv:2004.00035.

import OMAStatements.S_arxiv_2004_00035

namespace OMA.R_arxiv_2004_00035_R1

open OMA.S_arxiv_2004_00035

/-- The degenerate `t = 0` case of Conjecture 4: an empty `K_{0,0}` is contained in every graph,
so the first disjunct always holds. This discharges the `t = 0` half of the target outright. -/
theorem zero_trivial (V : Type) (G : SimpleGraph V) :
    (completeBipartiteGraph (Fin 0) (Fin 0)).IsContained G := by
  refine ⟨⟨Sum.elim (fun x => x.elim0) (fun x => x.elim0), ?_⟩, ?_⟩
  · rintro (a | a) (b | b) hab <;> exact a.elim0
  · rintro (a | a) <;> exact a.elim0

/-- H1: Conjecture 4 in the finite window `k ≤ 6` for `1 ≤ t`. Its `k = 6` case is Theorem 1 of
arXiv:2004.00035 (proved there); the smaller `k` are the trivial girth windows. -/
def H1 : Prop :=
  ∃ f : ℕ → ℕ → ℕ, ∀ t k : ℕ, 1 ≤ t → k ≤ 6 → ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    G.IsBipartite → (f t k : ℚ) ≤ avgDegree G →
      (completeBipartiteGraph (Fin t) (Fin t)).IsContained G ∨
        ∃ s : Set V, (t : ℚ) ≤ avgDegree (G.induce s) ∧
          (k : ℕ∞) ≤ (G.induce s).egirth

/-- H2: Conjecture 4 in the girth tail `7 ≤ k`; this is the open content of the paper. -/
def H2 : Prop :=
  ∃ f : ℕ → ℕ → ℕ, ∀ t k : ℕ, 7 ≤ k → ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    G.IsBipartite → (f t k : ℚ) ≤ avgDegree G →
      (completeBipartiteGraph (Fin t) (Fin t)).IsContained G ∨
        ∃ s : Set V, (t : ℚ) ≤ avgDegree (G.induce s) ∧
          (k : ℕ∞) ≤ (G.induce s).egirth

/-- Assembly: the window function, the tail function and the proved `t = 0` case give the target. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2004_00035.main := by
  rintro ⟨f₁, h₁⟩ ⟨f₂, h₂⟩
  refine ⟨fun t k => if t = 0 then 0 else f₁ t k + f₂ t k, ?_⟩
  intro t k V _ G hb h
  rcases t with _ | t
  · exact Or.inl (zero_trivial V G)
  · have h₁' : (f₁ (t + 1) k : ℚ) ≤ ((if t + 1 = 0 then 0 else f₁ (t + 1) k + f₂ (t + 1) k : ℕ) : ℚ) := by
      simp only [Nat.succ_ne_zero, if_false]
      have := Nat.le_add_right (f₁ (t + 1) k) (f₂ (t + 1) k)
      push_cast
      linarith
    have h₂' : (f₂ (t + 1) k : ℚ) ≤ ((if t + 1 = 0 then 0 else f₁ (t + 1) k + f₂ (t + 1) k : ℕ) : ℚ) := by
      simp only [Nat.succ_ne_zero, if_false]
      have := Nat.le_add_left (f₂ (t + 1) k) (f₁ (t + 1) k)
      push_cast
      linarith
    by_cases hk : k ≤ 6
    · exact h₁ (t + 1) k (Nat.succ_le_succ (Nat.zero_le t)) hk V G hb (le_trans h₁' h)
    · exact h₂ (t + 1) k (by omega) V G hb (le_trans h₂' h)

end OMA.R_arxiv_2004_00035_R1
