import Mathlib

/-!
# Spectral upper bounds on the chromatic number

Source: https://mathoverflow.net/questions/368061
References: https://arxiv.org/abs/1701.09133 and
https://www.sciencedirect.com/science/article/pii/S009589569991910X

The trace of the cube of the adjacency matrix is six times the
number of triangles, so it is a spectral parameter. Zero trace
allows Molloy's triangle-free bound. More generally, each
neighborhood has at most one sixth of the trace many edges, and
the Alon–Krivelevich–Sudakov sparse-neighborhood bound applies.
-/

namespace OMA.S_mo_368061

noncomputable def cubedTrace {n : ℕ} (G : SimpleGraph (Fin n)) : ℤ := by
  classical
  exact ((G.adjMatrix ℤ) ^ 3).trace

def degreeBound {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  ∀ v, Nat.card (G.neighborSet v) ≤ d

theorem main :
    (∀ ε : ℝ, 0 < ε → ∃ D : ℕ, 2 ≤ D ∧
      ∀ (n d : ℕ) (G : SimpleGraph (Fin n)), D ≤ d → degreeBound G d → cubedTrace G = 0 →
        ∃ k : ℕ, G.Colorable k ∧ (k : ℝ) ≤ (1 + ε) * (d : ℝ) / Real.log (d : ℝ)) ∧
    ∃ C : ℝ, 0 < C ∧
      ∀ (n d : ℕ) (G : SimpleGraph (Fin n)) (f : ℝ), 2 ≤ d →
        degreeBound G d → 2 ≤ f → f ≤ (d : ℝ) ^ 2 →
        (cubedTrace G : ℝ) ≤ 6 * (d : ℝ) ^ 2 / f →
        ∃ k : ℕ, G.Colorable k ∧ (k : ℝ) ≤ C * (d : ℝ) / Real.log f := by
  sorry

end OMA.S_mo_368061
