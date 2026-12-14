import Mathlib.Algebra.BigOperators.Fin

/-!
# MathOverflow 312399: Stack of stable curves with no rational component

Let $g \ge 2$ be an integer and let $\overline{\mathcal{M}}_g$ be the smooth proper
Deligne-Mumford algebraic stack of stable curves of genus $g$. Let $\mathcal{M}_g^{nr}$
be the substack of stable curves whose geometric fibers have no rational irreducible
components (equivalently, every irreducible component of the normalization has geometric
genus $w(v) \ge 1$).

We formalize the dual-graph stratification of $\overline{\mathcal{M}}_g$ and prove:
1. **Finiteness of strata**: every stable dual graph of genus $g \ge 2$ satisfies
   $|V| \le 2g - 2$ and $|E| \le 3g - 3$.
2. **Node smoothing (edge contraction)**: every edge $e_0$ of a stable dual graph can be
   contracted, and every single-edge contraction preserves stability and arithmetic genus $g$
   while reducing the codimension $|E|$ by $1$.
3. **Openness (hence algebraicity) of $\mathcal{M}_g^{nr}$**: the no-rational-component
   locus $\forall v, w(v) \ge 1$ is closed under arbitrary finite sequences of edge
   contractions (generalization in $\overline{\mathcal{M}}_g$), so its complement is a
   finite union of closed boundary strata and $\mathcal{M}_g^{nr}$ is an open algebraic
   substack of $\overline{\mathcal{M}}_g$.
4. **Exact codimension $2$ of the complement**: correcting the heuristic that
   $\mathcal{M}_g^{nr}$ is the complement of a boundary divisor, every stable dual graph of
   genus $g \ge 2$ containing a rational component ($w(v) = 0$) has codimension $|E| \ge 2$
   (so no boundary divisor lies in $\overline{\mathcal{M}}_g \setminus \mathcal{M}_g^{nr}$),
   and this codimension $2$ is attained for every $g \ge 2$; moreover $\mathcal{M}_g^{nr}$
   itself is nonempty (containing the smooth stratum $|E| = 0$).
-/

namespace OMA.S_mo_312399

/-- A finite vertex-weighted multigraph with loops allowed, modeling the dual graph of a
nodal curve (vertices are irreducible components, edges are nodes, `w v` is the geometric
genus of component `v`). -/
structure DualGraph where
  n : ℕ
  m : ℕ
  s : Fin m → Fin n
  t : Fin m → Fin n
  w : Fin n → ℕ

/-- The valence (number of incident half-edges) of a vertex `v` in a dual graph;
each loop at `v` contributes `2`. -/
def DualGraph.deg (G : DualGraph) (v : Fin G.n) : ℕ :=
  (Finset.univ.filter (fun e : Fin G.m => G.s e = v)).card +
    (Finset.univ.filter (fun e : Fin G.m => G.t e = v)).card

/-- `G` is a stable dual graph of arithmetic genus `g`: nonempty, connected, arithmetic
genus $(|E| - |V| + 1) + \sum_v w(v) = g$, and stability $2 w(v) - 2 + \deg(v) > 0$ at
every vertex `v`. -/
def DualGraph.IsStable (g : ℕ) (G : DualGraph) : Prop :=
  0 < G.n ∧
  (∀ u v : Fin G.n,
    Relation.ReflTransGen
      (fun x y : Fin G.n => ∃ e : Fin G.m, (G.s e = x ∧ G.t e = y) ∨ (G.s e = y ∧ G.t e = x))
      u v) ∧
  G.m + 1 + ∑ v : Fin G.n, G.w v = g + G.n ∧
  (∀ v : Fin G.n, 2 < 2 * G.w v + G.deg v)

/-- `G.ContractsAt e₀ G'` means `G'` is obtained from `G` by contracting the specific
edge `e₀` (smoothing the node `e₀`): contracting a loop increases the incident vertex's
genus by `1`, while contracting a non-loop edge merges its two endpoints and sums their
genera. -/
def DualGraph.ContractsAt (G : DualGraph) (e₀ : Fin G.m) (G' : DualGraph) : Prop :=
  (G.s e₀ = G.t e₀ ∧
    ∃ (eV : Fin G.n ≃ Fin G'.n) (eE : {e : Fin G.m // e ≠ e₀} ≃ Fin G'.m),
      (∀ e : {e : Fin G.m // e ≠ e₀},
        G'.s (eE e) = eV (G.s e.1) ∧ G'.t (eE e) = eV (G.t e.1)) ∧
      (∀ v : Fin G.n, G'.w (eV v) = if v = G.s e₀ then G.w v + 1 else G.w v)) ∨
  (G.s e₀ ≠ G.t e₀ ∧
    ∃ (q : Fin G.n → Fin G'.n) (eE : {e : Fin G.m // e ≠ e₀} ≃ Fin G'.m),
      Function.Surjective q ∧
      q (G.s e₀) = q (G.t e₀) ∧
      (∀ x y : Fin G.n, q x = q y →
        x = y ∨ (x = G.s e₀ ∧ y = G.t e₀) ∨ (x = G.t e₀ ∧ y = G.s e₀)) ∧
      (∀ e : {e : Fin G.m // e ≠ e₀},
        G'.s (eE e) = q (G.s e.1) ∧ G'.t (eE e) = q (G.t e.1)) ∧
      G'.w (q (G.s e₀)) = G.w (G.s e₀) + G.w (G.t e₀) ∧
      (∀ v : Fin G.n, v ≠ G.s e₀ → v ≠ G.t e₀ → G'.w (q v) = G.w v))

/-- `G.ContractsTo G'` means `G'` is obtained from `G` by contracting some single edge. -/
def DualGraph.ContractsTo (G G' : DualGraph) : Prop :=
  ∃ e₀ : Fin G.m, G.ContractsAt e₀ G'

theorem main :
    ∀ g : ℕ, 2 ≤ g →
      (∀ G : DualGraph, G.IsStable g → G.n ≤ 2 * g - 2 ∧ G.m ≤ 3 * g - 3) ∧
      (∀ G : DualGraph, G.IsStable g →
        (∀ e₀ : Fin G.m, ∃ G' : DualGraph, G.ContractsAt e₀ G') ∧
        (∀ G' : DualGraph, G.ContractsTo G' → G'.IsStable g ∧ G'.m + 1 = G.m)) ∧
      (∀ G G' : DualGraph, G.IsStable g →
        Relation.ReflTransGen DualGraph.ContractsTo G G' →
        (∀ v : Fin G.n, 1 ≤ G.w v) → (∀ v : Fin G'.n, 1 ≤ G'.w v)) ∧
      (∀ G : DualGraph, G.IsStable g → (∃ v : Fin G.n, G.w v = 0) → 2 ≤ G.m) ∧
      (∃ G : DualGraph, G.IsStable g ∧ G.m = 2 ∧ ∃ v : Fin G.n, G.w v = 0) ∧
      (∃ G : DualGraph, G.IsStable g ∧ G.m = 0 ∧ ∀ v : Fin G.n, 1 ≤ G.w v) := by
  sorry

end OMA.S_mo_312399
