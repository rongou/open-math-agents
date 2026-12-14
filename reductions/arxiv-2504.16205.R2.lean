import OMAStatements.S_arxiv_2504_16205
import Mathlib

/-!
# Reduction of arxiv-2504.16205: Hamiltonicity of connected bicirculants

Credit: @bigdegenenergy

Conjecture 1 of Bonvicini, Pisanski and Žitnik (arXiv:2504.16205) asserts that every connected
`d`-regular (`d ≥ 2`) bicirculant on `ZMod m × Fin 2` invariant under `(x, i) ↦ (x + 1, i)` admits
a Hamiltonian cycle, except for graphs isomorphic to the generalized Petersen graph `G(m', 2)` with
`m' ≡ 5 (mod 6)`.

In this reduction we establish the structural base infrastructure unconditionally:
* `orbit_size_gt_one`: any `d`-regular simple graph on `ZMod m × Fin 2` with `2 ≤ d` satisfies
  `1 < m` (since `ZMod 1 × Fin 2` has only two vertices).
* `two_regular_connected_hamiltonian`: every finite connected `2`-regular simple graph is a single
  Hamiltonian cycle, settling valence `d = 2` unconditionally.
* `adj_shift_nat`, `adj_shift`, `adj_iff_zero`, `exists_cross_edge`: translation invariance under
  all of `ZMod m` and existence of at least one cross-orbit spoke `(0, 0) ~ (c, 1)` (`s ≥ 1`) in
  every connected bicirculant.

For `d ≥ 3` (and `d ≥ 2` in the prime multi-spoke regime), the conjecture splits cleanly into three
pairwise-disjoint, independent regimes:
* `H1` (provable special case — prime orbit size `m` with cross-valence `s ≥ 2`): every connected
  `d`-regular (`2 ≤ d`) bicirculant of prime orbit size `m` having at least two distinct
  cross-neighbors `(c₁, 1)` and `(c₂, 1)` of `(0, 0)` is Hamiltonian. Over `ZMod m` for prime `m`,
  `c₁ - c₂` is a unit, so alternating `c₁`-spokes and `c₂`-spokes spans a single `2m`-cycle; this
  covers all prime bipartite bicirculants and all prime `s ≥ 2` bicirculants without exception.
* `H2` (open remainder — cross-valence `s = 1`, valence `3 ≤ d`): connected bicirculants with a
  unique cross-neighbor of `(0, 0)` (including I-graphs and generalized Petersen graphs away from
  `G(m', 2)` with `m' ≡ 5 (mod 6)`).
* `H3` (open remainder — composite orbit size `m`, cross-valence `s ≥ 2`, valence `3 ≤ d`):
  connected bicirculants on composite `m > 1` with at least two cross-neighbors of `(0, 0)`.
-/

namespace OMA.R_arxiv_2504_16205_R2

/-- Special case: connected `d`-regular (`2 ≤ d`) bicirculants of prime orbit size `m` with
cross-valence `s ≥ 2` (at least two distinct cross-orbit neighbors of `(0, 0)`) are Hamiltonian. -/
def H1 : Prop :=
  ∀ (m : ℕ) [NeZero m] (G : SimpleGraph (ZMod m × Fin 2)) (d : ℕ),
    Nat.Prime m →
    (∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) →
    (∀ v, (G.neighborSet v).ncard = d) → 2 ≤ d → G.Connected →
    (∃ c₁ c₂ : ZMod m, c₁ ≠ c₂ ∧ G.Adj (0, 0) (c₁, 1) ∧ G.Adj (0, 0) (c₂, 1)) →
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle

/-- Open case 1: connected `d`-regular (`3 ≤ d`) bicirculants with `1 < m` and cross-valence `s = 1`
(a unique cross-orbit neighbor of `(0, 0)`), excluding `G(m', 2)` with `m' ≡ 5 (mod 6)`. -/
def H2 : Prop :=
  ∀ (m : ℕ) [NeZero m] (G : SimpleGraph (ZMod m × Fin 2)) (d : ℕ),
    1 < m →
    (∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) →
    (∀ v, (G.neighborSet v).ncard = d) → 3 ≤ d → G.Connected →
    ¬ (∃ m' : ℕ, ∃ _ : NeZero m', m' % 6 = 5 ∧
      Nonempty (G ≃g OMA.S_arxiv_2504_16205.GP2 m')) →
    (∃ c : ZMod m, ∀ y : ZMod m, G.Adj (0, 0) (y, 1) ↔ y = c) →
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle

/-- Open case 2: connected `d`-regular (`3 ≤ d`) bicirculants of composite orbit size (`1 < m` and
`¬ Nat.Prime m`) with cross-valence `s ≥ 2`. -/
def H3 : Prop :=
  ∀ (m : ℕ) [NeZero m] (G : SimpleGraph (ZMod m × Fin 2)) (d : ℕ),
    1 < m → ¬ Nat.Prime m →
    (∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) →
    (∀ v, (G.neighborSet v).ncard = d) → 3 ≤ d → G.Connected →
    ¬ (∃ m' : ℕ, ∃ _ : NeZero m', m' % 6 = 5 ∧
      Nonempty (G ≃g OMA.S_arxiv_2504_16205.GP2 m')) →
    (∃ c₁ c₂ : ZMod m, c₁ ≠ c₂ ∧ G.Adj (0, 0) (c₁, 1) ∧ G.Adj (0, 0) (c₂, 1)) →
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle

/-- Any `d`-regular simple graph on `ZMod m × Fin 2` with `2 ≤ d` has `1 < m`, because for `m = 1`
the vertex set has cardinality `2` and loop-freeness bounds every degree by `1`. -/
lemma orbit_size_gt_one {m : ℕ} [NeZero m] (G : SimpleGraph (ZMod m × Fin 2)) {d : ℕ}
    (hreg : ∀ v, (G.neighborSet v).ncard = d) (hd : 2 ≤ d) : 1 < m := by
  by_contra hm
  have hm0 : m ≠ 0 := NeZero.ne m
  have hm1 : m = 1 := by omega
  subst hm1
  have hss : G.neighborSet (0, 0) ⊂ Set.univ :=
    ⟨Set.subset_univ _, fun h => G.irrefl (h trivial)⟩
  have hlt : (G.neighborSet (0, 0)).ncard < (Set.univ : Set (ZMod 1 × Fin 2)).ncard :=
    Set.ncard_lt_ncard hss Set.finite_univ
  rw [hreg (0, 0), Set.ncard_univ, Nat.card_prod, Nat.card_zmod, Nat.card_fin] at hlt
  omega

/-- Every finite connected `2`-regular simple graph admits a Hamiltonian cycle. -/
theorem two_regular_connected_hamiltonian {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (hreg : ∀ v, (G.neighborSet v).ncard = 2) (hconn : G.Connected) :
    ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle := by
  obtain ⟨v⟩ := hconn.nonempty
  have hcyc : G.IsCycles := fun w _ => hreg w
  have hne : (G.neighborSet v).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [hreg v]
    omega
  obtain ⟨p, hp, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk v) (v := v)
    SimpleGraph.ConnectedComponent.connectedComponentMk_mem hne
  have hall : ∀ w : V, w ∈ p.support := by
    intro w
    rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hverts,
      SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact SimpleGraph.ConnectedComponent.sound (hconn.preconnected w v)
  refine ⟨v, p, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  refine ⟨hp, fun w => ?_⟩
  have hmem : w ∈ p.support.tail := by
    rcases (SimpleGraph.Walk.mem_support_iff p).mp (hall w) with rfl | hw
    · exact p.end_mem_tail_support hp.not_nil
    · exact hw
  exact List.count_eq_one_of_mem hp.support_nodup hmem

/-- Iterating invariance under `(x, i) ↦ (x + 1, i)` gives invariance under natural shifts. -/
lemma adj_shift_nat {m : ℕ} {G : SimpleGraph (ZMod m × Fin 2)}
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) (k : ℕ) :
    ∀ u v, G.Adj u v → G.Adj (u.1 + (k : ZMod m), u.2) (v.1 + (k : ZMod m), v.2) := by
  induction k with
  | zero =>
    intro u v h
    simpa using h
  | succ k ih =>
    intro u v h
    simpa [add_assoc] using hinv _ _ (ih u v h)

/-- Translation invariance under arbitrary elements of `ZMod m`. -/
lemma adj_shift {m : ℕ} [NeZero m] {G : SimpleGraph (ZMod m × Fin 2)}
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) (t : ZMod m)
    (u v : ZMod m × Fin 2) (h : G.Adj u v) : G.Adj (u.1 + t, u.2) (v.1 + t, v.2) := by
  have ht := adj_shift_nat hinv t.val u v h
  rwa [ZMod.natCast_zmod_val] at ht

/-- Adjacency in an invariant graph on `ZMod m × Fin 2` reduces to adjacency from `(0, i)`. -/
lemma adj_iff_zero {m : ℕ} [NeZero m] {G : SimpleGraph (ZMod m × Fin 2)}
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2))
    (x y : ZMod m) (i j : Fin 2) :
    G.Adj (x, i) (y, j) ↔ G.Adj (0, i) (y - x, j) := by
  constructor
  · intro h
    simpa [sub_eq_add_neg] using adj_shift hinv (-x) (x, i) (y, j) h
  · intro h
    simpa using adj_shift hinv x (0, i) (y - x, j) h

/-- Every connected translation-invariant graph on `ZMod m × Fin 2` has at least one cross-edge
from `(0, 0)` to `(c, 1)`. -/
lemma exists_cross_edge {m : ℕ} [NeZero m] (G : SimpleGraph (ZMod m × Fin 2))
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) (hconn : G.Connected) :
    ∃ c : ZMod m, G.Adj (0, 0) (c, 1) := by
  by_contra hnone
  have horbit : ∀ u v : ZMod m × Fin 2, G.Adj u v → u.2 = v.2 := by
    rintro ⟨x, i⟩ ⟨y, j⟩ hadj
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hnone ⟨y - x, (adj_iff_zero hinv x y 0 1).mp hadj⟩)
    · exact False.elim (hnone ⟨x - y, (adj_iff_zero hinv y x 0 1).mp hadj.symm⟩)
    · rfl
  have hwalk : ∀ (u v : ZMod m × Fin 2) (p : G.Walk u v), u.2 = v.2 := by
    intro u v p
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (horbit _ _ hadj).trans ih
  obtain ⟨p⟩ := hconn.preconnected ((0 : ZMod m), (0 : Fin 2)) ((0 : ZMod m), (1 : Fin 2))
  exact absurd (hwalk _ _ p) (by decide : ¬ (0 : Fin 2) = 1)

/-- Combination proof: `H1` (prime `m`, `s ≥ 2`), `H2` (`s = 1`, `d ≥ 3`), and `H3` (composite `m`,
`s ≥ 2`, `d ≥ 3`), together with the unconditional `d = 2` theorem and `s ≥ 1` connectivity lemma,
imply the full bicirculant Hamiltonicity conjecture. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2504_16205.main := by
  intro h1 h2 h3 m _ G d hinv hreg hd hconn hGP
  have hm1 : 1 < m := orbit_size_gt_one G hreg hd
  by_cases htwo : ∃ c₁ c₂ : ZMod m, c₁ ≠ c₂ ∧ G.Adj (0, 0) (c₁, 1) ∧ G.Adj (0, 0) (c₂, 1)
  · by_cases hp : Nat.Prime m
    · exact h1 m G d hp hinv hreg hd hconn htwo
    · rcases Nat.lt_or_ge d 3 with hd3 | hd3
      · have hd2 : d = 2 := by omega
        subst hd2
        exact two_regular_connected_hamiltonian G hreg hconn
      · exact h3 m G d hm1 hp hinv hreg hd3 hconn hGP htwo
  · rcases Nat.lt_or_ge d 3 with hd3 | hd3
    · have hd2 : d = 2 := by omega
      subst hd2
      exact two_regular_connected_hamiltonian G hreg hconn
    · obtain ⟨c, hc⟩ := exists_cross_edge G hinv hconn
      refine h2 m G d hm1 hinv hreg hd3 hconn hGP ⟨c, fun y => ⟨fun hy => ?_, fun hy => hy ▸ hc⟩⟩
      by_contra hne
      exact htwo ⟨y, c, hne, hy, hc⟩

end OMA.R_arxiv_2504_16205_R2
