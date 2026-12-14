import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Existence, uniqueness, contraction, and self-adjointness of orthogonal projection onto a closed subspace

Source: https://mathoverflow.net/questions/508331 (Step 1 of the proof in the unanswered question).
Credit: @yhay81

In the opening and Step 1 of the proof in the question, the author takes a closed subspace $V$
of a Hilbert space $H$ (specifically $V = H^1_0(\Omega) \cap \ker(\mathrm{div}) \subseteq
(H^1(\Omega))^3$) and defines the orthogonal projection $P : H \to V$ as the unique map
satisfying $\langle P u, v \rangle = \langle u, v \rangle$ for all $u \in H$ and $v \in V$,
noting that $P$ is bounded. This statement formalizes the abstract Hilbert-space theorem: for
any closed subspace $V$ of a real Hilbert space $H$, there exists a unique function $P : H \to V$
satisfying $\langle P u, v \rangle = \langle u, v \rangle$ for all $u \in H$ and $v \in V$,
and this map is idempotent, contractive ($\|P u\| \le \|u\|$), and symmetric
($\langle P u, w \rangle = \langle u, P w \rangle$).

Not stated here: Sobolev $H^k$-regularity estimates for $P$ via the Stokes problem.
-/

namespace OMA.S_mo_508331

/-- For any closed subspace `V` of a real Hilbert space `H`, there exists a unique map
`P : H → V` satisfying `⟪P u, v⟫ = ⟪u, v⟫` for all `u : H, v : V`, and it is idempotent,
contractive, and symmetric. -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (V : Submodule ℝ H), IsClosed (V : Set H) →
        ∃ P : H → V,
          (∀ u : H, ∀ v : V, @inner ℝ H _ (P u : H) (v : H) = @inner ℝ H _ u (v : H)) ∧
          (∀ Q : H → V, (∀ u : H, ∀ v : V, @inner ℝ H _ (Q u : H) (v : H) = @inner ℝ H _ u (v : H)) →
            Q = P) ∧
          (∀ u : H, P (P u : H) = P u) ∧
          (∀ u : H, ‖(P u : H)‖ ≤ ‖u‖) ∧
          (∀ u w : H, @inner ℝ H _ (P u : H) w = @inner ℝ H _ u (P w : H)) := by
  sorry

end OMA.S_mo_508331
