import OMAStatements.S_opg_double_critical_graph_conjecture

/-!
# Double-critical graph conjecture: reduction R2

Credit: @bigdegenenergy

Split on the chromatic number.

* H1 (classical, provable now): every finite double-critical graph with `χ(G) ≤ 3` is complete.
  If `χ = 3`, deleting the ends of any edge leaves an edgeless graph, so any two edges meet.
  Pairwise-intersecting edges form a star or a triangle. A star is 2-colourable, so the edges
  form a triangle, and connectivity gives `G = K₃`. The cases `χ ≤ 2` give `K₁` or `K₂`.
* H2 (open remainder): every finite double-critical graph with `χ(G) ≥ 4` is complete.
  The cases `χ = 4, 5` are known (Mozhan, Stiebitz, Kawarabayashi–Pedersen–Toft), but the
  general case is the Erdős–Lovász conjecture.

Combination: `χ(G) ≤ 3` or `3 < χ(G)`, i.e. `4 ≤ χ(G)` in `ℕ∞`.
-/

namespace OMA.R_opg_double_critical_graph_conjecture_R2

open OMA.S_opg_double_critical_graph_conjecture

/-- H1: double-critical graphs with chromatic number at most 3 are complete. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsDoubleCritical G → G.chromaticNumber ≤ 3 → G = ⊤

/-- H2: double-critical graphs with chromatic number at least 4 are complete (open). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsDoubleCritical G → 4 ≤ G.chromaticNumber → G = ⊤

theorem main : H1 → H2 → type_of% @OMA.S_opg_double_critical_graph_conjecture.main := by
  intro h1 h2 V _ G hG
  rcases le_or_gt G.chromaticNumber 3 with h | h
  · exact h1 V G hG h
  · exact h2 V G hG (Order.add_one_le_of_lt h)

end OMA.R_opg_double_critical_graph_conjecture_R2
