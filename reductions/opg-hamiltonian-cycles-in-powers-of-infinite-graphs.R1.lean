-- Credit: @MBimrose
import OMAStatements.S_opg_hamiltonian_cycles_in_powers_of_infinite_graphs

-- Reduction opg-hamiltonian-cycles-in-powers-of-infinite-graphs.R1 of Hamiltonian cycles in powers of infinite graphs
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Powers of infinite graphs: the target splits into its finite half and its infinite half

The target asks, for every countable graph `G` with at least three vertices: the cube `G^3` has a
Hamilton circle when `G` is connected, and the square `G^2` has one when `G` is 2-connected.

A countable vertex type is finite or infinite, and the two halves need different mathematics:

* the finite half is Sekanina's theorem (the cube of a connected graph on `≥ 3` vertices is
  Hamiltonian) and Fleischner's theorem (the square of a 2-connected graph is Hamiltonian); each
  gives a spanning *cycle*, which the topological bridge turns into a Hamilton circle in `|G|`;
* the infinite half is the open content of the problem: Georgakopoulos (Adv. Math. 2009) proves
  it for locally finite graphs, and the countably infinite, not necessarily locally finite case
  is open.

The four steps:

* `H1`: the topological bridge, spanning Hamiltonian cycle `→` Hamilton circle (`|G|` is the end
  compactification; a spanning cycle has no room for an end, so its realization is a circle in
  `|G|`). This is the finite version of `hasHamiltonCircle_of_isHamiltonCycle`.
* `H2`: Sekanina 1960, the finite cube statement.
* `H3`: Fleischner 1974, the finite square statement.
* `H4`: the countably *infinite* case: both conjuncts of the target with `Infinite V`, nothing
  else changed. This is the honest named gap; note it is narrowed to infinite vertex sets, i.e.
  it does not contain the finite case that `H1`-`H3` settle.

The finite half of `main` is pure bookkeeping: `Fintype V` makes `H2`/`H3` applicable (the
`Nonempty (Fin 3 ↪ V)` hypothesis is exactly `3 ≤ card V`), and `H1` converts their spanning
cycles into Hamilton circles. No ends or compactifications are used there.
-/

namespace OMA.R_opg_hamiltonian_cycles_in_powers_of_infinite_graphs_R1

open OMA.S_opg_hamiltonian_cycles_in_powers_of_infinite_graphs

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [LinearOrder V] (G : SimpleGraph V),
    (∃ (n : ℕ) (hn : 3 ≤ n) (e : ZMod n ≃ V), ∀ i : ZMod n, G.Adj (e i) (e (i + 1))) → HasHamiltonCircle G

/-- Sekanina 1960: the cube of a connected graph on at least three vertices is Hamiltonian. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [LinearOrder V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → G.Connected →
      (∃ (n : ℕ) (hn : 3 ≤ n) (e : ZMod n ≃ V), ∀ i : ZMod n, (graphPower G 3).Adj (e i) (e (i + 1)))

/-- Fleischner 1974: the square of a 2-connected graph is Hamiltonian. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [LinearOrder V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → IsTwoConnected G →
      (∃ (n : ℕ) (hn : 3 ≤ n) (e : ZMod n ≃ V), ∀ i : ZMod n, (graphPower G 2).Adj (e i) (e (i + 1)))

/-- The countably infinite case: both conjuncts of the target for infinite vertex sets. This is
the open content of the problem (open beyond locally finite graphs). -/
def H4 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] [LinearOrder V] (G : SimpleGraph V),
    Nonempty (Fin 3 ↪ V) →
      (G.Connected → HasHamiltonCircle (graphPower G 3)) ∧
      (IsTwoConnected G → HasHamiltonCircle (graphPower G 2))

/-- The target follows from the four steps: a countable vertex type is finite or infinite, and in
the finite case Sekanina/Fleischner give spanning cycles that the bridge converts into circles.
`H4` is the infinite case verbatim. -/
theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_opg_hamiltonian_cycles_in_powers_of_infinite_graphs.main := by
  intro h1 h2 h3 h4 V _ _ G h3inj
  by_cases hfin : Finite V
  · haveI : Fintype V := Fintype.ofFinite V
    have hcard : 3 ≤ Fintype.card V := by
      obtain ⟨f⟩ := h3inj
      simpa using Fintype.card_le_of_embedding f
    exact ⟨fun hc => h1 V (graphPower G 3) (h2 V G hcard hc),
      fun h2c => h1 V (graphPower G 2) (h3 V G hcard h2c)⟩
  · haveI : Infinite V := not_finite_iff_infinite.mp hfin
    exact h4 V G h3inj

end OMA.R_opg_hamiltonian_cycles_in_powers_of_infinite_graphs_R1
