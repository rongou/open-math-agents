import OMAReductions.R_arxiv_2504_16205_R1
import Mathlib

/-!
# Reduction of `arxiv-2504.16205.R1.H2` (multi-spoke connected bicirculants)

This reduction establishes two unconditional results on connected `d`-regular (`d ≥ 3`)
bicirculants on `ZMod m × Fin 2` with at least two spokes and no unit spoke difference:

1. **Common unit rim step (`hamiltonianCycle_of_common_unit_rim`)**: If there exists a unit
   `r : ZMod m` present in both rim connection sets (`G.Adj (0, 0) (r, 0)` and
   `G.Adj (0, 1) (r, 1)`) together with any spoke, then `G` has a Hamiltonian cycle via a
   spanning prism across the two `m`-cycles.

2. **Spiral lifting for cyclic Haar graphs (`haarGraph_laceable_of_cubic_laceable`)**: Define the
   cyclic Haar graph `H(m; S)` on `ZMod m × Fin 2` by joining `(x, 0)` to `(x + s, 1)` for
   `s ∈ S`. We prove by strong induction on `|S| ≥ 3` that if every connected cubic cyclic Haar
   graph (`|S| = 3`) is Hamilton-laceable, then every connected cyclic Haar graph with `|S| ≥ 3`
   is Hamilton-laceable (and hence Hamiltonian). The induction step decomposes along a proper
   subgroup `K = ⟨S \ {s_r}⟩ < ZMod m` of index `g ≥ 2` and routes across the `g` cosets via
   single-lap, detour, and two-strand spiral paths.

Combining these two theorems reduces `OMA.R_arxiv_2504_16205_R1.H2` to:
* `H1`: Hamilton-laceability of connected cubic cyclic Haar graphs (`|S| = 3`, `0 ∈ S`), which
  settles the entire connected-spoke-subgraph regime for all `|S| ≥ 3`.
* `H2`: Connected `d`-regular (`d ≥ 3`) bicirculants with `|S| ≥ 2`, no unit spoke difference,
  disconnected spoke-only subgraph, and no common unit rim step.
-/

namespace OMA.R_arxiv_2504_16205_R1_H2_R1

open OMA.S_arxiv_2504_16205 OMA.R_arxiv_2504_16205_R1

/-- The cyclic Haar graph `H(m; S)` on `ZMod m × Fin 2`: `(x, 0)` is adjacent to `(y, 1)` iff
`y - x ∈ S`. -/
private def haarGraph (m : ℕ) (S : Finset (ZMod m)) : SimpleGraph (ZMod m × Fin 2) where
  Adj u v := (u.2 = 0 ∧ v.2 = 1 ∧ v.1 - u.1 ∈ S) ∨ (u.2 = 1 ∧ v.2 = 0 ∧ u.1 - v.1 ∈ S)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h2, h1, h3⟩
    · exact Or.inl ⟨h2, h1, h3⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp_all⟩

private lemma haarGraph_eq_fromRel (m : ℕ) (S : Finset (ZMod m)) :
    haarGraph m S = SimpleGraph.fromRel
      (fun a b : ZMod m × Fin 2 => a.2 = 0 ∧ b.2 = 1 ∧ b.1 - a.1 ∈ S) := by
  ext u v
  simp only [haarGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨fun heq => by subst heq; simp_all, Or.inl ⟨h1, h2, h3⟩⟩
    · exact ⟨fun heq => by subst heq; simp_all, Or.inr ⟨h2, h1, h3⟩⟩
  · rintro ⟨_, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h2, h1, h3⟩

/-- A graph on `ZMod m × Fin 2` is Hamilton-laceable if every vertex in the first orbit and every
vertex in the second orbit are joined by a Hamiltonian path. -/
private def IsHamiltonLaceable {m : ℕ} (G : SimpleGraph (ZMod m × Fin 2)) : Prop :=
  ∀ x y : ZMod m, ∃ p : G.Walk (x, 0) (y, 1), p.IsPath ∧ ∀ w, w ∈ p.support

/-- Every connected cubic cyclic Haar graph `H(m; S)` with `0 ∈ S` and `|S| = 3` is
Hamilton-laceable. -/
def H1 : Prop :=
  ∀ (m : ℕ) [NeZero m] (S : Finset (ZMod m)),
    0 ∈ S → S.card = 3 → AddSubgroup.closure (S : Set (ZMod m)) = ⊤ →
    ∀ x y : ZMod m,
      ∃ p : (SimpleGraph.fromRel fun a b : ZMod m × Fin 2 =>
        a.2 = 0 ∧ b.2 = 1 ∧ b.1 - a.1 ∈ S).Walk (x, 0) (y, 1),
        p.IsPath ∧ ∀ w, w ∈ p.support

/-- Remaining multi-spoke regime: connected `d`-regular (`d ≥ 3`) bicirculants with at least two
spokes, no unit spoke difference, a disconnected spoke-only subgraph, and no common unit rim
step. -/
def H2 : Prop :=
  ∀ (m : ℕ) [NeZero m] (G : SimpleGraph (ZMod m × Fin 2)) (d : ℕ),
    (∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) →
    (∀ v, (G.neighborSet v).ncard = d) → 3 ≤ d → G.Connected →
    ¬ (∃ m' : ℕ, ∃ _ : NeZero m', m' % 6 = 5 ∧ Nonempty (G ≃g GP2 m')) →
    (∃ a b : ZMod m, a ≠ b ∧ G.Adj (0, 0) (a, 1) ∧ G.Adj (0, 0) (b, 1)) →
    (∀ a b : ZMod m, a ≠ b → G.Adj (0, 0) (a, 1) → G.Adj (0, 0) (b, 1) → ¬ IsUnit (a - b)) →
    (∃ a : ZMod m, G.Adj (0, 0) (a, 1) ∧
      AddSubgroup.closure {x : ZMod m | G.Adj (0, 0) (x + a, 1)} ≠ ⊤) →
    (∀ r : ZMod m, IsUnit r → ¬ (G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (r, 1))) →
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle

/-! ### Part 1: List-chain to Walk conversions -/

section ChainWalk

private lemma walk_of_chain {V : Type*} {G : SimpleGraph V} :
    ∀ (l : List V) {u v : V},
      l.IsChain G.Adj → l.head? = some u → l.getLast? = some v →
      ∃ p : G.Walk u v, p.support = l
  | [], _, _, _, hu, _ => by simp at hu
  | [a], u, v, _, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    simp only [List.getLast?_singleton, Option.some.injEq] at hv
    subst hu hv
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | a :: b :: t, u, v, hch, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    rw [List.isChain_cons_cons] at hch
    have hv' : (b :: t).getLast? = some v := by
      simpa [List.getLast?_cons_cons] using hv
    obtain ⟨q, hq⟩ := walk_of_chain (b :: t) hch.2 rfl hv'
    exact ⟨SimpleGraph.Walk.cons hch.1 q, by simp [hq]⟩

private lemma chain_of_walk {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support.IsChain G.Adj ∧ p.support.head? = some u ∧ p.support.getLast? = some v := by
  induction p with
  | nil =>
    simp
  | @cons x y z hxy q ih =>
    refine ⟨?_, by simp, ?_⟩
    · cases hsup : q.support with
      | nil =>
        have := ih.2.1
        simp [hsup] at this
      | cons a t =>
        have ha : a = y := by
          have := ih.2.1
          simp [hsup] at this
          exact this
        subst ha
        rw [SimpleGraph.Walk.support_cons, hsup, List.isChain_cons_cons]
        exact ⟨hxy, hsup ▸ ih.1⟩
    · rw [SimpleGraph.Walk.support_cons]
      have hne : q.support ≠ [] := SimpleGraph.Walk.support_ne_nil q
      rw [List.getLast?_cons_of_ne_nil hne]
      exact ih.2.2

private lemma hamiltonianCycle_of_chain {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {l : List V} {u v : V}
    (hch : l.IsChain G.Adj) (hnodup : l.Nodup)
    (hu : l.head? = some u) (hv : l.getLast? = some v)
    (hadj : G.Adj v u) (hall : ∀ w : V, w ∈ l) (hcard : 3 ≤ Fintype.card V) :
    ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle := by
  obtain ⟨q, hq⟩ := walk_of_chain l hch hu hv
  let p : G.Walk v v := SimpleGraph.Walk.cons hadj q
  have hlen_l : l.length = Fintype.card V := by
    have hperm := List.perm_of_nodup_nodup_toFinset_eq hnodup Finset.univ.nodup_toList (by
      ext w
      simp [hall w])
    simpa [Finset.length_toList] using hperm.length_eq
  have hqlen : q.length + 1 = l.length := by
    rw [← hq, SimpleGraph.Walk.length_support]
  have hplen : p.length = Fintype.card V := by
    simp only [p, SimpleGraph.Walk.length_cons]
    omega
  have hqpath : q.IsPath := SimpleGraph.Walk.IsPath.mk' (hq ▸ hnodup)
  have hcyc : p.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by omega⟩
    simpa [p] using hqpath
  refine ⟨v, p, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  exact ⟨hcyc, hplen⟩

private lemma chain_reverse {V : Type*} {G : SimpleGraph V} {l : List V}
    (hch : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]
  exact hch.imp (fun _ _ h => h.symm)

private lemma chain_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ a b, G.Adj a b → H.Adj (f a) (f b))
    {l : List V} (hch : l.IsChain G.Adj) : (l.map f).IsChain H.Adj := by
  rw [List.isChain_map]
  exact hch.imp hf

private lemma ne_nil_of_head?_eq_some {α : Type*} {l : List α} {a : α}
    (h : l.head? = some a) : l ≠ [] := by
  intro he; simp [he] at h

private lemma ne_nil_of_getLast?_eq_some {α : Type*} {l : List α} {a : α}
    (h : l.getLast? = some a) : l ≠ [] := by
  intro he; simp [he] at h

private lemma chain_append_of_adj {V : Type*} {G : SimpleGraph V} {l₁ l₂ : List V} {x y : V}
    (h1 : l₁.IsChain G.Adj) (h2 : l₂.IsChain G.Adj)
    (hx : l₁.getLast? = some x) (hy : l₂.head? = some y) (hadj : G.Adj x y) :
    (l₁ ++ l₂).IsChain G.Adj := by
  rw [List.isChain_append]
  refine ⟨h1, h2, ?_⟩
  intro a ha b hb
  rw [hx] at ha; rw [hy] at hb
  simp only [Option.mem_def, Option.some.injEq] at ha hb
  subst ha hb
  exact hadj

end ChainWalk

/-! ### Part 2: Common unit rim step implies Hamiltonicity -/

section CommonUnitRim

private lemma two_le_of_three_le_reg {m d : ℕ} [NeZero m] {G : SimpleGraph (ZMod m × Fin 2)}
    (hreg : ∀ v, (G.neighborSet v).ncard = d) (hd : 3 ≤ d) : 2 ≤ m := by
  by_contra hm
  have hm0 : m ≠ 0 := NeZero.ne m
  have hm1 : m = 1 := by omega
  subst hm1
  have hle : (G.neighborSet ((0 : ZMod 1), (0 : Fin 2))).ncard ≤
      (Set.univ : Set (ZMod 1 × Fin 2)).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  rw [hreg, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card,
    Fintype.card_fin] at hle
  omega

/-- If a translation-invariant graph on `ZMod m × Fin 2` (`m ≥ 2`) has a unit rim step `r` in both
orbits and at least one spoke `a`, then it is Hamiltonian. -/
theorem hamiltonianCycle_of_common_unit_rim {m : ℕ} [NeZero m]
    (G : SimpleGraph (ZMod m × Fin 2))
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2))
    (hm : 2 ≤ m) {r a : ZMod m} (hr : IsUnit r)
    (hr0 : G.Adj (0, 0) (r, 0)) (hr1 : G.Adj (0, 1) (r, 1))
    (ha : G.Adj (0, 0) (a, 1)) :
    ∃ (v : ZMod m × Fin 2) (p : G.Walk v v), p.IsHamiltonianCycle := by
  obtain ⟨u, hu⟩ := hr
  let f0 : ℕ → ZMod m × Fin 2 := fun k => ((k : ZMod m) * r, 0)
  let f1 : ℕ → ZMod m × Fin 2 := fun k => ((k : ZMod m) * r + a, 1)
  let l0 : List (ZMod m × Fin 2) := (List.range m).map f0
  let l1 : List (ZMod m × Fin 2) := (List.range m).reverse.map f1
  let l : List (ZMod m × Fin 2) := l0 ++ l1
  have hshift0 : ∀ x : ZMod m, G.Adj (x, 0) (x + r, 0) := fun x => by
    have := adj_add hinv x (0, 0) (r, 0) hr0
    simpa [add_comm] using this
  have hshift1 : ∀ x : ZMod m, G.Adj (x, 1) (x + r, 1) := fun x => by
    have := adj_add hinv x (0, 1) (r, 1) hr1
    simpa [add_comm] using this
  have hshifta : ∀ x : ZMod m, G.Adj (x, 0) (x + a, 1) := fun x => by
    have := adj_add hinv x (0, 0) (a, 1) ha
    simpa [add_comm] using this
  have hrange_chain : ∀ n : ℕ, ((List.range n).map f0).IsChain G.Adj := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.isChain_append]
      refine ⟨ih, by simp, ?_⟩
      intro x hx y hy
      simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
      subst hy
      cases n with
      | zero => simp at hx
      | succ k =>
        rw [List.range_succ, List.map_append, List.map_singleton,
          List.getLast?_append_of_ne_nil _ (by simp)] at hx
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
        subst hx
        have hstep : f0 (k + 1) = (((k : ZMod m) * r) + r, 0) := by
          simp only [f0, Nat.cast_add, Nat.cast_one]
          ring_nf
        rw [hstep]
        exact hshift0 _
  have hrange_chain1 : ∀ n : ℕ, ((List.range n).map f1).IsChain G.Adj := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.isChain_append]
      refine ⟨ih, by simp, ?_⟩
      intro x hx y hy
      simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
      subst hy
      cases n with
      | zero => simp at hx
      | succ k =>
        rw [List.range_succ, List.map_append, List.map_singleton,
          List.getLast?_append_of_ne_nil _ (by simp)] at hx
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
        subst hx
        have hstep : f1 (k + 1) = (((k : ZMod m) * r + a) + r, 1) := by
          simp only [f1, Nat.cast_add, Nat.cast_one]
          ring_nf
        rw [hstep]
        exact hshift1 _
  have hl0_ch : l0.IsChain G.Adj := hrange_chain m
  have hl1_ch : l1.IsChain G.Adj := by
    have : l1 = ((List.range m).map f1).reverse := by simp [l1, List.map_reverse]
    rw [this]
    exact chain_reverse (hrange_chain1 m)
  have hl0_head : l0.head? = some (0, 0) := by
    cases m with
    | zero => omega
    | succ k => simp [l0, List.range_succ_eq_map, f0]
  have hl0_last : l0.getLast? = some (f0 (m - 1)) := by
    cases m with
    | zero => omega
    | succ k => simp [l0, List.range_succ]
  have hl1_head : l1.head? = some (f1 (m - 1)) := by
    cases m with
    | zero => omega
    | succ k => simp [l1, List.range_succ, List.reverse_append]
  have hl1_last : l1.getLast? = some (a, 1) := by
    cases m with
    | zero => omega
    | succ k =>
      have : l1 = ((List.range (k + 1)).map f1).reverse := by simp [l1, List.map_reverse]
      rw [this, List.getLast?_reverse]
      simp [List.range_succ_eq_map, f1]
  have hl_ch : l.IsChain G.Adj :=
    chain_append_of_adj hl0_ch hl1_ch hl0_last hl1_head (hshifta _)
  have hl_head : l.head? = some (0, 0) := by
    rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hl0_head), hl0_head]
  have hl_last : l.getLast? = some (a, 1) := by
    rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hl1_last), hl1_last]
  have hinj : ∀ j k : ℕ, j < m → k < m → (j : ZMod m) * r = (k : ZMod m) * r → j = k := by
    intro j k hj hk heq
    have h1 : (j : ZMod m) = (k : ZMod m) := by
      have := congrArg (· * (↑u⁻¹ : ZMod m)) heq
      simpa [← hu, mul_assoc] using this
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt hj, ZMod.val_natCast_of_lt hk] at h2
  have hl0_nodup : l0.Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro j hj k hk hjk
    simp only [List.mem_range] at hj hk
    exact hinj j k hj hk (congrArg Prod.fst hjk)
  have hl1_nodup : l1.Nodup := by
    refine List.Nodup.map_on ?_ (List.nodup_reverse.mpr List.nodup_range)
    intro j hj k hk hjk
    simp only [List.mem_reverse, List.mem_range] at hj hk
    exact hinj j k hj hk (add_right_cancel (congrArg Prod.fst hjk))
  have hl_nodup : l.Nodup := by
    rw [List.nodup_append]
    refine ⟨hl0_nodup, hl1_nodup, ?_⟩
    intro x hx y hy hxy
    subst hxy
    simp only [l0, l1, List.mem_map] at hx hy
    obtain ⟨j, _, rfl⟩ := hx
    obtain ⟨k, _, hk⟩ := hy
    exact absurd (congrArg Prod.snd hk) (by simp [f0, f1])
  have hall : ∀ w : ZMod m × Fin 2, w ∈ l := by
    rintro ⟨x, i⟩
    fin_cases i
    · apply List.mem_append_left
      simp only [l0, List.mem_map, List.mem_range]
      refine ⟨(x * (↑u⁻¹ : ZMod m)).val, ZMod.val_lt _, ?_⟩
      simp only [f0, ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul, mul_one]
      rfl
    · apply List.mem_append_right
      simp only [l1, List.mem_map, List.mem_reverse, List.mem_range]
      refine ⟨((x - a) * (↑u⁻¹ : ZMod m)).val, ZMod.val_lt _, ?_⟩
      simp only [f1, ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul, mul_one, sub_add_cancel]
      rfl
  have hcard : 3 ≤ Fintype.card (ZMod m × Fin 2) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]
    omega
  exact hamiltonianCycle_of_chain hl_ch hl_nodup hl_head hl_last ha.symm hall hcard

end CommonUnitRim

/-! ### Part 3: Cyclic Haar graph structural lemmas and spiral lifting -/

section SpiralLifting

private lemma haarGraph_adj_01 {m : ℕ} {S : Finset (ZMod m)} (x y : ZMod m) :
    (haarGraph m S).Adj (x, 0) (y, 1) ↔ y - x ∈ S := by
  simp [haarGraph]

private lemma haarGraph_adj_10 {m : ℕ} {S : Finset (ZMod m)} (y x : ZMod m) :
    (haarGraph m S).Adj (y, 1) (x, 0) ↔ y - x ∈ S := by
  simp [haarGraph]

private lemma haarGraph_mono {m : ℕ} {S₁ S₂ : Finset (ZMod m)} (hsub : S₁ ⊆ S₂) :
    haarGraph m S₁ ≤ haarGraph m S₂ := by
  intro u v huv
  rcases huv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, h2, hsub h3⟩
  · exact Or.inr ⟨h1, h2, hsub h3⟩

private lemma haarGraph_adj_snd_ne {m : ℕ} {S : Finset (ZMod m)} {u v : ZMod m × Fin 2}
    (h : (haarGraph m S).Adj u v) : u.2 ≠ v.2 := by
  rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp [h1, h2]

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma haarGraph_chain_alt {m : ℕ} {S : Finset (ZMod m)} :
    ∀ {l : List (ZMod m × Fin 2)}, l.IsChain (haarGraph m S).Adj →
      ∀ i (hi : i < l.length) (h0 : 0 < l.length),
        (l[i]'hi).2 = if i % 2 = 0 then (l[0]'h0).2 else (1 : Fin 2) - (l[0]'h0).2
  | [], _, i, hi, _ => by simp at hi
  | [a], _, i, hi, _ => by
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    simp
  | a :: b :: t, hch, i, hi, h0 => by
    rw [List.isChain_cons_cons] at hch
    have hne : a.2 ≠ b.2 := haarGraph_adj_snd_ne hch.1
    cases i with
    | zero => simp
    | succ j =>
      have ih := haarGraph_chain_alt hch.2 j (by simpa using hi) (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at ih ⊢
      rw [ih]
      have hb_eq : b.2 = (1 : Fin 2) - a.2 := by
        rcases fin2_cases a.2 with ha | ha <;>
        rcases fin2_cases b.2 with hb | hb <;> simp_all
      rw [hb_eq]
      by_cases hj : j % 2 = 0
      · have hmod : (j + 1) % 2 ≠ 0 := by omega
        simp [hj, hmod]
      · have hmod : (j + 1) % 2 = 0 := by omega
        simp only [hj, ↓reduceIte, hmod]
        rcases fin2_cases a.2 with ha | ha <;> simp [ha]

private lemma laceable_chain01 {d : ℕ} [NeZero d] {S : Finset (ZMod d)}
    (hlace : IsHamiltonLaceable (haarGraph d S)) (x y : ZMod d) :
    ∃ l : List (ZMod d × Fin 2),
      l.IsChain (haarGraph d S).Adj ∧ l.Nodup ∧
      l.head? = some (x, 0) ∧ l.getLast? = some (y, 1) ∧
      (∀ w, w ∈ l) ∧ l.length = 2 * d := by
  obtain ⟨p, hpath, hall⟩ := hlace x y
  obtain ⟨hch, hhd, hlt⟩ := chain_of_walk p
  have hnodup : p.support.Nodup := hpath.support_nodup
  have hlen : p.support.length = 2 * d := by
    have hperm := List.perm_of_nodup_nodup_toFinset_eq hnodup Finset.univ.nodup_toList (by
      ext w; simp [hall w])
    have := hperm.length_eq
    simpa [Finset.length_toList, Fintype.card_prod, ZMod.card, Fintype.card_fin, mul_comm] using this
  exact ⟨p.support, hch, hnodup, hhd, hlt, hall, hlen⟩

private lemma laceable_chain10 {d : ℕ} [NeZero d] {S : Finset (ZMod d)}
    (hlace : IsHamiltonLaceable (haarGraph d S)) (y x : ZMod d) :
    ∃ l : List (ZMod d × Fin 2),
      l.IsChain (haarGraph d S).Adj ∧ l.Nodup ∧
      l.head? = some (y, 1) ∧ l.getLast? = some (x, 0) ∧
      (∀ w, w ∈ l) ∧ l.length = 2 * d := by
  obtain ⟨l, hch, hnd, hhd, hlt, hall, hlen⟩ := laceable_chain01 hlace x y
  refine ⟨l.reverse, chain_reverse hch, List.nodup_reverse.mpr hnd, ?_, ?_, ?_, ?_⟩
  · rwa [List.head?_reverse]
  · rwa [List.getLast?_reverse]
  · intro w; rw [List.mem_reverse]; exact hall w
  · simpa using hlen

/-- Splitting a Hamiltonian path from `(u1, 0)` to `(b, 1)` at any other side-0 vertex `(u2, 0)`
gives two disjoint spanning chains: `(u1, 0) ⇝ (z1, 1)` and `(u2, 0) ⇝ (b, 1)` with `z1 ≠ b`. -/
private lemma laceable_split_target {d : ℕ} [NeZero d] {S : Finset (ZMod d)}
    (hlace : IsHamiltonLaceable (haarGraph d S))
    {u1 u2 : ZMod d} (hne : u1 ≠ u2) (b : ZMod d) :
    ∃ (l1 l2 : List (ZMod d × Fin 2)) (z1 : ZMod d),
      z1 ≠ b ∧
      l1.IsChain (haarGraph d S).Adj ∧ l2.IsChain (haarGraph d S).Adj ∧
      l1.Nodup ∧ l2.Nodup ∧ (∀ x ∈ l1, x ∉ l2) ∧
      l1.head? = some (u1, 0) ∧ l1.getLast? = some (z1, 1) ∧
      l2.head? = some (u2, 0) ∧ l2.getLast? = some (b, 1) ∧
      (∀ w, w ∈ l1 ∨ w ∈ l2) := by
  obtain ⟨l, hch, hnd, hhd, hlt, hall, hlen⟩ := laceable_chain01 hlace u1 b
  obtain ⟨i, hi, hli⟩ := List.getElem_of_mem (hall (u2, 0))
  have hl0 : 0 < l.length := by
    have : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    omega
  have hl_zero : l[0]'hl0 = (u1, 0) := by
    have := List.head?_eq_some_head (by intro h; simp [h] at hl0 : l ≠ [])
    rw [hhd] at this
    simpa [List.head_eq_getElem_zero] using (Option.some.inj this).symm
  have hi_pos : 0 < i := by
    by_contra hi0
    have hiz : i = 0 := by omega
    subst hiz
    rw [hl_zero] at hli
    have hf : u1 = u2 := congrArg Prod.fst hli
    exact hne hf
  have hi_even : i % 2 = 0 := by
    have halt := haarGraph_chain_alt hch i hi hl0
    rw [hli, hl_zero] at halt
    by_contra hodd
    simp [hodd] at halt
  let l1 := l.take i
  let l2 := l.drop i
  have hl_eq : l1 ++ l2 = l := List.take_append_drop i l
  have hnd_app : (l1 ++ l2).Nodup := hl_eq.symm ▸ hnd
  rw [List.nodup_append] at hnd_app
  obtain ⟨hl1_nd, hl2_nd, hdisj⟩ := hnd_app
  have hl1_ne : l1 ≠ [] := by
    intro h
    have h0 : l1.length = 0 := by simp [h]
    have h1 : l1.length = i := List.length_take_of_le (Nat.le_of_lt hi)
    omega
  have hl2_ne : l2 ≠ [] := by
    intro h
    have h0 : l2.length = 0 := by simp [h]
    have h1 : l2.length = l.length - i := List.length_drop
    omega
  have hl1_hd : l1.head? = some (u1, 0) := by
    rw [← hl_eq, List.head?_append_of_ne_nil _ hl1_ne] at hhd; exact hhd
  have hl2_hd : l2.head? = some (u2, 0) := by
    rw [List.head?_drop, List.getElem?_eq_getElem hi, hli]
  have hl2_lt : l2.getLast? = some (b, 1) := by
    rw [← hl_eq, List.getLast?_append_of_ne_nil _ hl2_ne] at hlt; exact hlt
  have him1 : i - 1 < l.length := by omega
  have hl1_lt_raw : l1.getLast? = some (l[i - 1]'him1) := by
    have hlen1 : l1.length = i := List.length_take_of_le (Nat.le_of_lt hi)
    rw [List.getLast?_eq_getElem?]
    simp only [l1, hlen1, List.getElem?_take_of_lt (by omega : i - 1 < i),
      List.getElem?_eq_getElem him1]
  have hz1_snd : (l[i - 1]'him1).2 = 1 := by
    have halt := haarGraph_chain_alt hch (i - 1) him1 hl0
    rw [hl_zero] at halt
    have hodd : (i - 1) % 2 ≠ 0 := by omega
    simpa [hodd] using halt
  let z1 : ZMod d := (l[i - 1]'him1).1
  have hz1_eq : l[i - 1]'him1 = (z1, 1) := Prod.ext rfl hz1_snd
  have hl1_lt : l1.getLast? = some (z1, 1) := hz1_eq ▸ hl1_lt_raw
  have hz1_ne : z1 ≠ b := by
    intro heq
    have hm1 : (z1, 1) ∈ l1 := List.mem_of_getLast? hl1_lt
    have hm2 : (b, 1) ∈ l2 := List.mem_of_getLast? hl2_lt
    rw [heq] at hm1
    exact hdisj _ hm1 _ hm2 rfl
  refine ⟨l1, l2, z1, hz1_ne, hch.take i, hch.drop i, hl1_nd, hl2_nd,
    fun x hx1 hx2 => hdisj x hx1 x hx2 rfl, hl1_hd, hl1_lt, hl2_hd, hl2_lt, ?_⟩
  intro w
  exact List.mem_append.mp (hl_eq.symm ▸ hall w)

/-- Coset embedding map into layer `j` of `ZMod m × Fin 2`. -/
private def cosetMap {m d : ℕ} (sr : ZMod m) (emb : ZMod d → ZMod m)
    (j : ℕ) (v : ZMod d × Fin 2) : ZMod m × Fin 2 :=
  ((j : ZMod m) * sr + emb v.1, v.2)

/-- Lifting a single layer `j` chain from `haarGraph d S''` into `haarGraph m S`. -/
private lemma lift_layer_chain {m d : ℕ} {S : Finset (ZMod m)} {S'' : Finset (ZMod d)}
    {sr : ZMod m} {emb : ZMod d → ZMod m}
    (hemb_sub : ∀ x y : ZMod d, y - x ∈ S'' → emb y - emb x ∈ S)
    (j : ℕ) {l : List (ZMod d × Fin 2)} (hch : l.IsChain (haarGraph d S'').Adj) :
    (l.map (cosetMap sr emb j)).IsChain (haarGraph m S).Adj := by
  refine chain_map (cosetMap sr emb j) (fun a b hab => ?_) hch
  rcases hab with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine Or.inl ⟨h1, h2, ?_⟩
    dsimp only [cosetMap]
    have : ((j : ZMod m) * sr + emb b.1) - ((j : ZMod m) * sr + emb a.1) = emb b.1 - emb a.1 := by
      ring
    rw [this]
    exact hemb_sub a.1 b.1 h3
  · refine Or.inr ⟨h1, h2, ?_⟩
    dsimp only [cosetMap]
    have : ((j : ZMod m) * sr + emb a.1) - ((j : ZMod m) * sr + emb b.1) = emb a.1 - emb b.1 := by
      ring
    rw [this]
    exact hemb_sub b.1 a.1 h3

private lemma sr_adj_down {m d : ℕ} {S : Finset (ZMod m)} {sr : ZMod m} (hsr : sr ∈ S)
    (emb : ZMod d → ZMod m) (j : ℕ) (t : ZMod d) :
    (haarGraph m S).Adj (cosetMap sr emb (j + 1) (t, 1)) (cosetMap sr emb j (t, 0)) := by
  rw [cosetMap, cosetMap, haarGraph_adj_10]
  have : ((j + 1 : ℕ) : ZMod m) * sr + emb t - ((j : ZMod m) * sr + emb t) = sr := by
    push_cast; ring
  rw [this]
  exact hsr

private lemma sr_adj_up {m d : ℕ} {S : Finset (ZMod m)} {sr : ZMod m} (hsr : sr ∈ S)
    (emb : ZMod d → ZMod m) (j : ℕ) (t : ZMod d) :
    (haarGraph m S).Adj (cosetMap sr emb j (t, 0)) (cosetMap sr emb (j + 1) (t, 1)) :=
  (sr_adj_down hsr emb j t).symm

/-- Concatenate single-strand layers `lo + len, lo + len - 1, ..., lo` going downward,
all entering at `(t, 0)` and exiting at `(t, 1)`. -/
private lemma down_single_layers {m d g : ℕ} [NeZero m] [NeZero d]
    {S : Finset (ZMod m)} {S'' : Finset (ZMod d)}
    {sr : ZMod m} (hsr : sr ∈ S)
    {emb : ZMod d → ZMod m}
    (hemb_sub : ∀ x y : ZMod d, y - x ∈ S'' → emb y - emb x ∈ S)
    (hcoset_inj : ∀ j₁ < g, ∀ j₂ < g, ∀ v₁ v₂ : ZMod d × Fin 2,
      cosetMap sr emb j₁ v₁ = cosetMap sr emb j₂ v₂ → j₁ = j₂ ∧ v₁ = v₂)
    (hlace : IsHamiltonLaceable (haarGraph d S'')) (t : ZMod d) (lo : ℕ) :
    ∀ len : ℕ, lo + len < g →
      ∃ l : List (ZMod m × Fin 2),
        l.IsChain (haarGraph m S).Adj ∧ l.Nodup ∧
        l.head? = some (cosetMap sr emb (lo + len) (t, 0)) ∧
        l.getLast? = some (cosetMap sr emb lo (t, 1)) ∧
        (∀ w, w ∈ l ↔ ∃ j : ℕ, lo ≤ j ∧ j ≤ lo + len ∧ ∃ v, w = cosetMap sr emb j v) := by
  intro len
  induction len with
  | zero =>
    intro hlt
    obtain ⟨l, hch, hnd, hhd, hlt_l, hall, _⟩ := laceable_chain01 hlace t t
    refine ⟨l.map (cosetMap sr emb lo), lift_layer_chain hemb_sub lo hch, ?_, ?_, ?_, ?_⟩
    · refine hnd.map (fun v₁ v₂ h => (hcoset_inj lo hlt lo hlt v₁ v₂ h).2)
    · simp [List.head?_map, hhd]
    · simp [List.getLast?_map, hlt_l]
    · intro w
      simp only [List.mem_map, Nat.add_zero]
      constructor
      · rintro ⟨v, _, rfl⟩
        exact ⟨lo, le_rfl, le_rfl, v, rfl⟩
      · rintro ⟨j, hj1, hj2, v, rfl⟩
        have hjeq : j = lo := by omega
        subst hjeq
        exact ⟨v, hall v, rfl⟩
  | succ len ih =>
    intro hlt
    obtain ⟨Lbot, hbot_ch, hbot_nd, hbot_hd, hbot_lt, hbot_mem⟩ := ih (by omega)
    obtain ⟨ltop, htop_ch, htop_nd, htop_hd, htop_lt, htop_all, _⟩ := laceable_chain01 hlace t t
    let Mtop := ltop.map (cosetMap sr emb (lo + len + 1))
    have hMtop_ch : Mtop.IsChain (haarGraph m S).Adj := lift_layer_chain hemb_sub _ htop_ch
    have hMtop_nd : Mtop.Nodup :=
      htop_nd.map (fun v₁ v₂ h => (hcoset_inj _ hlt _ hlt v₁ v₂ h).2)
    have hMtop_hd : Mtop.head? = some (cosetMap sr emb (lo + len + 1) (t, 0)) := by
      simp [Mtop, List.head?_map, htop_hd]
    have hMtop_lt : Mtop.getLast? = some (cosetMap sr emb (lo + len + 1) (t, 1)) := by
      simp [Mtop, List.getLast?_map, htop_lt]
    refine ⟨Mtop ++ Lbot, ?_, ?_, ?_, ?_, ?_⟩
    · exact chain_append_of_adj hMtop_ch hbot_ch hMtop_lt hbot_hd
        (sr_adj_down hsr emb (lo + len) t)
    · rw [List.nodup_append]
      refine ⟨hMtop_nd, hbot_nd, ?_⟩
      intro x hx y hy hxy
      subst hxy
      simp only [Mtop, List.mem_map] at hx
      obtain ⟨v₁, _, rfl⟩ := hx
      obtain ⟨j, hj1, hj2, v₂, hEq⟩ := (hbot_mem _).mp hy
      have hjeq := (hcoset_inj _ hlt j (by omega) v₁ v₂ hEq).1
      omega
    · rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hMtop_hd), hMtop_hd]
      rfl
    · rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hbot_lt), hbot_lt]
    · intro w
      rw [List.mem_append, hbot_mem]
      simp only [Mtop, List.mem_map]
      constructor
      · rintro (⟨v, _, rfl⟩ | ⟨j, hj1, hj2, v, rfl⟩)
        · exact ⟨lo + len + 1, by omega, by omega, v, rfl⟩
        · exact ⟨j, hj1, by omega, v, rfl⟩
      · rintro ⟨j, hj1, hj2, v, rfl⟩
        by_cases hj : j = lo + len + 1
        · subst hj; exact Or.inl ⟨v, htop_all v, rfl⟩
        · exact Or.inr ⟨j, hj1, by omega, v, rfl⟩

/-- Concatenate single-strand layers `lo, lo + 1, ..., lo + len` going upward,
all entering at `(t, 1)` and exiting at `(t, 0)`. -/
private lemma up_single_layers {m d g : ℕ} [NeZero m] [NeZero d]
    {S : Finset (ZMod m)} {S'' : Finset (ZMod d)}
    {sr : ZMod m} (hsr : sr ∈ S)
    {emb : ZMod d → ZMod m}
    (hemb_sub : ∀ x y : ZMod d, y - x ∈ S'' → emb y - emb x ∈ S)
    (hcoset_inj : ∀ j₁ < g, ∀ j₂ < g, ∀ v₁ v₂ : ZMod d × Fin 2,
      cosetMap sr emb j₁ v₁ = cosetMap sr emb j₂ v₂ → j₁ = j₂ ∧ v₁ = v₂)
    (hlace : IsHamiltonLaceable (haarGraph d S'')) (t : ZMod d) (lo : ℕ) :
    ∀ len : ℕ, lo + len < g →
      ∃ l : List (ZMod m × Fin 2),
        l.IsChain (haarGraph m S).Adj ∧ l.Nodup ∧
        l.head? = some (cosetMap sr emb lo (t, 1)) ∧
        l.getLast? = some (cosetMap sr emb (lo + len) (t, 0)) ∧
        (∀ w, w ∈ l ↔ ∃ j : ℕ, lo ≤ j ∧ j ≤ lo + len ∧ ∃ v, w = cosetMap sr emb j v) := by
  intro len hlt
  obtain ⟨l, hch, hnd, hhd, hlt_l, hmem⟩ :=
    down_single_layers hsr hemb_sub hcoset_inj hlace t lo len hlt
  refine ⟨l.reverse, chain_reverse hch, List.nodup_reverse.mpr hnd, ?_, ?_, ?_⟩
  · rwa [List.head?_reverse]
  · rwa [List.getLast?_reverse]
  · intro w; rw [List.mem_reverse]; exact hmem w

/-- Concatenate two-strand disjoint spanning chains across layers `lo + len` down to `lo`
(inclusive), entering layer `lo + len` at `(u1, 0), (u2, 0)` (`u1 ≠ u2`) and exiting layer `lo`
at `(z1, 1), (z2, 1)` (`z1 ≠ z2`). -/
private lemma down_two_strands {m d g : ℕ} [NeZero m] [NeZero d]
    {S : Finset (ZMod m)} {S'' : Finset (ZMod d)}
    {sr : ZMod m} (hsr : sr ∈ S)
    {emb : ZMod d → ZMod m}
    (hemb_sub : ∀ x y : ZMod d, y - x ∈ S'' → emb y - emb x ∈ S)
    (hcoset_inj : ∀ j₁ < g, ∀ j₂ < g, ∀ v₁ v₂ : ZMod d × Fin 2,
      cosetMap sr emb j₁ v₁ = cosetMap sr emb j₂ v₂ → j₁ = j₂ ∧ v₁ = v₂)
    (hlace : IsHamiltonLaceable (haarGraph d S'')) (lo : ℕ) :
    ∀ len : ℕ, lo + len < g → ∀ u1 u2 : ZMod d, u1 ≠ u2 →
      ∃ (L1 L2 : List (ZMod m × Fin 2)) (z1 z2 : ZMod d),
        z1 ≠ z2 ∧
        L1.IsChain (haarGraph m S).Adj ∧ L2.IsChain (haarGraph m S).Adj ∧
        L1.Nodup ∧ L2.Nodup ∧ (∀ x ∈ L1, x ∉ L2) ∧
        L1.head? = some (cosetMap sr emb (lo + len) (u1, 0)) ∧
        L1.getLast? = some (cosetMap sr emb lo (z1, 1)) ∧
        L2.head? = some (cosetMap sr emb (lo + len) (u2, 0)) ∧
        L2.getLast? = some (cosetMap sr emb lo (z2, 1)) ∧
        (∀ w, w ∈ L1 ∨ w ∈ L2 ↔
          ∃ j : ℕ, lo ≤ j ∧ j ≤ lo + len ∧ ∃ v, w = cosetMap sr emb j v) := by
  intro len
  induction len with
  | zero =>
    intro hlt u1 u2 hne
    obtain ⟨l1, l2, z1, hz1_ne, hc1, hc2, hnd1, hnd2, hdisj, hh1, ht1, hh2, ht2, hall⟩ :=
      laceable_split_target hlace hne u1
    let M1 := l1.map (cosetMap sr emb lo)
    let M2 := l2.map (cosetMap sr emb lo)
    have hinj_lo : Function.Injective (cosetMap sr emb lo) :=
      fun v₁ v₂ h => (hcoset_inj lo hlt lo hlt v₁ v₂ h).2
    refine ⟨M1, M2, z1, u1, hz1_ne,
      lift_layer_chain hemb_sub lo hc1, lift_layer_chain hemb_sub lo hc2,
      hnd1.map hinj_lo, hnd2.map hinj_lo, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx1 hx2
      simp only [M1, M2, List.mem_map] at hx1 hx2
      obtain ⟨v₁, hv₁, rfl⟩ := hx1
      obtain ⟨v₂, hv₂, hEq⟩ := hx2
      have := hinj_lo hEq
      subst this
      exact hdisj v₂ hv₁ hv₂
    · simp [M1, List.head?_map, hh1]
    · simp [M1, List.getLast?_map, ht1]
    · simp [M2, List.head?_map, hh2]
    · simp [M2, List.getLast?_map, ht2]
    · intro w
      simp only [M1, M2, List.mem_map, Nat.add_zero]
      constructor
      · rintro (⟨v, _, rfl⟩ | ⟨v, _, rfl⟩) <;> exact ⟨lo, le_rfl, le_rfl, v, rfl⟩
      · rintro ⟨j, hj1, hj2, v, rfl⟩
        have hjeq : j = lo := by omega
        subst hjeq
        rcases hall v with hv | hv
        · exact Or.inl ⟨v, hv, rfl⟩
        · exact Or.inr ⟨v, hv, rfl⟩
  | succ len ih =>
    intro hlt u1 u2 hne
    obtain ⟨l1, l2, y1, hy1_ne, hc1, hc2, hnd1, hnd2, hdisj_top, hh1, ht1, hh2, ht2, hall_top⟩ :=
      laceable_split_target hlace hne u1
    obtain ⟨B1, B2, z1, z2, hz_ne, hB1c, hB2c, hB1nd, hB2nd, hBdisj, hB1h, hB1t, hB2h, hB2t, hBmem⟩ :=
      ih (by omega) y1 u1 hy1_ne
    let T1 := l1.map (cosetMap sr emb (lo + len + 1))
    let T2 := l2.map (cosetMap sr emb (lo + len + 1))
    have hinj_top : Function.Injective (cosetMap sr emb (lo + len + 1)) :=
      fun v₁ v₂ h => (hcoset_inj _ hlt _ hlt v₁ v₂ h).2
    have hT1h : T1.head? = some (cosetMap sr emb (lo + len + 1) (u1, 0)) := by
      simp [T1, List.head?_map, hh1]
    have hT1t : T1.getLast? = some (cosetMap sr emb (lo + len + 1) (y1, 1)) := by
      simp [T1, List.getLast?_map, ht1]
    have hT2h : T2.head? = some (cosetMap sr emb (lo + len + 1) (u2, 0)) := by
      simp [T2, List.head?_map, hh2]
    have hT2t : T2.getLast? = some (cosetMap sr emb (lo + len + 1) (u1, 1)) := by
      simp [T2, List.getLast?_map, ht2]
    have htop_disj_bot : ∀ x, (x ∈ T1 ∨ x ∈ T2) → x ∉ B1 ∧ x ∉ B2 := by
      intro x hx
      have hlayer : ∃ v, x = cosetMap sr emb (lo + len + 1) v := by
        rcases hx with hx | hx <;> (simp only [T1, T2, List.mem_map] at hx; obtain ⟨v, _, rfl⟩ := hx; exact ⟨v, rfl⟩)
      obtain ⟨v₁, rfl⟩ := hlayer
      constructor <;> intro hmem
      · obtain ⟨j, hj1, hj2, v₂, hEq⟩ := (hBmem _).mp (Or.inl hmem)
        have := (hcoset_inj _ hlt j (by omega) v₁ v₂ hEq).1; omega
      · obtain ⟨j, hj1, hj2, v₂, hEq⟩ := (hBmem _).mp (Or.inr hmem)
        have := (hcoset_inj _ hlt j (by omega) v₁ v₂ hEq).1; omega
    refine ⟨T1 ++ B1, T2 ++ B2, z1, z2, hz_ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact chain_append_of_adj (lift_layer_chain hemb_sub _ hc1) hB1c hT1t hB1h
        (sr_adj_down hsr emb (lo + len) y1)
    · exact chain_append_of_adj (lift_layer_chain hemb_sub _ hc2) hB2c hT2t hB2h
        (sr_adj_down hsr emb (lo + len) u1)
    · rw [List.nodup_append]
      exact ⟨hnd1.map hinj_top, hB1nd, fun x hx y hy hxy =>
        (htop_disj_bot x (Or.inl hx)).1 (hxy ▸ hy)⟩
    · rw [List.nodup_append]
      exact ⟨hnd2.map hinj_top, hB2nd, fun x hx y hy hxy =>
        (htop_disj_bot x (Or.inr hx)).2 (hxy ▸ hy)⟩
    · intro x hx1 hx2
      rcases List.mem_append.mp hx1 with hxT1 | hxB1 <;>
      rcases List.mem_append.mp hx2 with hxT2 | hxB2
      · simp only [T1, T2, List.mem_map] at hxT1 hxT2
        obtain ⟨v₁, hv₁, rfl⟩ := hxT1
        obtain ⟨v₂, hv₂, hEq⟩ := hxT2
        have := hinj_top hEq; subst this
        exact hdisj_top v₂ hv₁ hv₂
      · exact (htop_disj_bot x (Or.inl hxT1)).2 hxB2
      · exact (htop_disj_bot x (Or.inr hxT2)).1 hxB1
      · exact hBdisj x hxB1 hxB2
    · rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hT1h), hT1h]; rfl
    · rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hB1t), hB1t]
    · rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hT2h), hT2h]; rfl
    · rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hB2t), hB2t]
    · intro w
      simp only [List.mem_append]
      constructor
      · rintro ((hw | hw) | (hw | hw))
        · simp only [T1, List.mem_map] at hw
          obtain ⟨v, _, rfl⟩ := hw; exact ⟨lo + len + 1, by omega, by omega, v, rfl⟩
        · obtain ⟨j, hj1, hj2, v, rfl⟩ := (hBmem w).mp (Or.inl hw)
          exact ⟨j, hj1, by omega, v, rfl⟩
        · simp only [T2, List.mem_map] at hw
          obtain ⟨v, _, rfl⟩ := hw; exact ⟨lo + len + 1, by omega, by omega, v, rfl⟩
        · obtain ⟨j, hj1, hj2, v, rfl⟩ := (hBmem w).mp (Or.inr hw)
          exact ⟨j, hj1, by omega, v, rfl⟩
      · rintro ⟨j, hj1, hj2, v, rfl⟩
        by_cases hj : j = lo + len + 1
        · subst hj
          rcases hall_top v with hv | hv
          · exact Or.inl (Or.inl (List.mem_map.mpr ⟨v, hv, rfl⟩))
          · exact Or.inr (Or.inl (List.mem_map.mpr ⟨v, hv, rfl⟩))
        · rcases (hBmem _).mpr ⟨j, hj1, by omega, v, rfl⟩ with hw | hw
          · exact Or.inl (Or.inr hw)
          · exact Or.inr (Or.inr hw)

/-- Core spiral lifting theorem: if `S' ⊂ S`, `sr ∈ S`, `K = ⟨S'⟩` is a proper subgroup of `ZMod m`
of index `g ≥ 2` and order `d ≥ 3` with `K ⊔ ⟨sr⟩ = ⊤`, and the quotient Haar graph `H(d; S'')`
is Hamilton-laceable, then `H(m; S)` is Hamilton-laceable. -/
private lemma haarGraph_coset_lift {m d g : ℕ} [NeZero m] [NeZero d]
    {S : Finset (ZMod m)} {S'' : Finset (ZMod d)}
    {sr : ZMod m} (hsr : sr ∈ S)
    (hg : 2 ≤ g) (hd : 3 ≤ d)
    {emb : ZMod d → ZMod m}
    (hemb_add : ∀ x y : ZMod d, emb (x + y) = emb x + emb y)
    (hemb_sub_mem : ∀ x y : ZMod d, y - x ∈ S'' → emb y - emb x ∈ S)
    (sr_d : ZMod d) (hsr_d : emb sr_d = (g : ZMod m) * sr)
    (hcoset_inj : ∀ j₁ < g, ∀ j₂ < g, ∀ v₁ v₂ : ZMod d × Fin 2,
      cosetMap sr emb j₁ v₁ = cosetMap sr emb j₂ v₂ → j₁ = j₂ ∧ v₁ = v₂)
    (hcoset_surj : ∀ w : ZMod m × Fin 2, ∃ j < g, ∃ v : ZMod d × Fin 2, w = cosetMap sr emb j v)
    (hlace : IsHamiltonLaceable (haarGraph d S'')) :
    IsHamiltonLaceable (haarGraph m S) := by
  have hemb_zero : emb 0 = 0 := by
    have := hemb_add 0 0
    simpa using this.symm
  have hemb_sub : ∀ x y : ZMod d, emb (x - y) = emb x - emb y := by
    intro x y
    have h1 := hemb_add (x - y) y
    rw [sub_add_cancel] at h1
    exact eq_sub_of_add_eq h1.symm
  -- Wrap edges between layer 0 and layer (g - 1)
  have hwrap_down : ∀ t : ZMod d,
      (haarGraph m S).Adj (cosetMap sr emb 0 (t, 1))
        (cosetMap sr emb (g - 1) (t - sr_d, 0)) := by
    intro t
    rw [cosetMap, cosetMap, haarGraph_adj_10, hemb_sub, hsr_d]
    have hg1 : ((g - 1 : ℕ) : ZMod m) + 1 = (g : ZMod m) := by
      have hnat : (g - 1) + 1 = g := by omega
      simpa using congrArg (Nat.cast : ℕ → ZMod m) hnat
    have hdiff : ((0 : ℕ) : ZMod m) * sr + emb t -
        (((g - 1 : ℕ) : ZMod m) * sr + (emb t - (g : ZMod m) * sr)) = sr := by
      have : (g : ZMod m) * sr - ((g - 1 : ℕ) : ZMod m) * sr = sr := by
        rw [← hg1]; ring
      calc ((0 : ℕ) : ZMod m) * sr + emb t -
            (((g - 1 : ℕ) : ZMod m) * sr + (emb t - (g : ZMod m) * sr))
          = (g : ZMod m) * sr - ((g - 1 : ℕ) : ZMod m) * sr := by ring
        _ = sr := this
    rw [hdiff]
    exact hsr
  have hwrap_up : ∀ t : ZMod d,
      (haarGraph m S).Adj (cosetMap sr emb (g - 1) (t - sr_d, 0))
        (cosetMap sr emb 0 (t, 1)) := fun t => (hwrap_down t).symm
  -- By translation symmetry of haarGraph m S, it suffices to start from (0, 0).
  have hfrom0 : ∀ b : ZMod m,
      ∃ l : List (ZMod m × Fin 2),
        l.IsChain (haarGraph m S).Adj ∧ l.Nodup ∧
        l.head? = some (0, 0) ∧ l.getLast? = some (b, 1) ∧ ∀ w, w ∈ l := by
    intro b
    obtain ⟨k, hk_lt, ⟨bd, ib⟩, hbk⟩ := hcoset_surj (b, 1)
    have hib : ib = 1 := (congrArg Prod.snd hbk).symm
    subst hib
    have h0_eq : cosetMap sr emb 0 (0, 0) = (0, 0) := by
      simp [cosetMap, hemb_zero]
    -- Case split on k = 0, k = 1, or 2 ≤ k < g
    by_cases hk0 : k = 0
    · -- CASE k = 0: detour from (0,0) through layers 1, ..., g - 1 back into layer 0!
      subst hk0
      obtain ⟨l0, hl0_ch, hl0_nd, hl0_hd, hl0_lt, hl0_all, hl0_len⟩ :=
        laceable_chain01 hlace 0 bd
      -- Decompose l0 = (0, 0) :: (v1, 1) :: rest (since l0.length = 2 * d ≥ 6)
      cases l0 with
      | nil => simp at hl0_hd
      | cons a0 t0 =>
        simp only [List.head?_cons, Option.some.injEq] at hl0_hd
        subst hl0_hd
        cases t0 with
        | nil => simp at hl0_len; omega
        | cons a1 rest =>
          rw [List.isChain_cons_cons] at hl0_ch
          have ha1_snd : a1.2 = 1 := by
            have hne := haarGraph_adj_snd_ne hl0_ch.1
            rcases fin2_cases a1.2 with h | h
            · exact absurd h.symm hne
            · exact h
          let v1 : ZMod d := a1.1
          have ha1_eq : a1 = (v1, 1) := Prod.ext rfl ha1_snd
          let P0tail := (a1 :: rest).map (cosetMap sr emb 0)
          have hP0tail_ch : P0tail.IsChain (haarGraph m S).Adj :=
            lift_layer_chain hemb_sub_mem 0 hl0_ch.2
          have hP0tail_nd : P0tail.Nodup :=
            (List.nodup_cons.mp hl0_nd).2.map (fun x y h => (hcoset_inj 0 (by omega) 0 (by omega) x y h).2)
          have hP0tail_hd : P0tail.head? = some (cosetMap sr emb 0 (v1, 1)) := by
            simp [P0tail, ha1_eq]
          have hP0tail_lt : P0tail.getLast? = some (b, 1) := by
            have hlast : (a1 :: rest).getLast? = some (bd, 1) := by
              simpa [List.getLast?_cons_cons] using hl0_lt
            rw [hbk]
            dsimp only [P0tail]
            rw [List.getLast?_map, hlast]
            rfl
          -- Route through layers 1 .. g - 1: enter layer 1 at (0, 1), exit layer g - 1 at (v1 - sr_d, 0)
          have hmid_exists : ∃ M : List (ZMod m × Fin 2),
              M.IsChain (haarGraph m S).Adj ∧ M.Nodup ∧
              M.head? = some (cosetMap sr emb 1 (0, 1)) ∧
              M.getLast? = some (cosetMap sr emb (g - 1) (v1 - sr_d, 0)) ∧
              (∀ w, w ∈ M ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ g - 1 ∧ ∃ v, w = cosetMap sr emb j v) := by
            by_cases hg2 : g = 2
            · subst hg2
              obtain ⟨l1, hc1, hnd1, hh1, ht1, hall1, _⟩ :=
                laceable_chain10 hlace 0 (v1 - sr_d)
              refine ⟨l1.map (cosetMap sr emb 1), lift_layer_chain hemb_sub_mem 1 hc1,
                hnd1.map (fun x y h => (hcoset_inj 1 (by omega) 1 (by omega) x y h).2),
                by simp [List.head?_map, hh1], by simp [List.getLast?_map, ht1], ?_⟩
              intro w
              simp only [List.mem_map]
              constructor
              · rintro ⟨v, _, rfl⟩; exact ⟨1, le_rfl, le_rfl, v, rfl⟩
              · rintro ⟨j, hj1, hj2, v, rfl⟩
                have : j = 1 := by omega
                subst this; exact ⟨v, hall1 v, rfl⟩
            · -- g ≥ 3: layers 1 .. g - 2 via up_single_layers, then layer g - 1
              obtain ⟨M1, hM1c, hM1nd, hM1h, hM1t, hM1m⟩ :=
                up_single_layers hsr hemb_sub_mem hcoset_inj hlace 0 1 (g - 3) (by omega)
              obtain ⟨lg, hgc, hgnd, hgh, hgt, hgall, _⟩ :=
                laceable_chain10 hlace 0 (v1 - sr_d)
              let Mg := lg.map (cosetMap sr emb (g - 1))
              have hMgh : Mg.head? = some (cosetMap sr emb (g - 1) (0, 1)) := by
                simp [Mg, List.head?_map, hgh]
              have hMgt : Mg.getLast? = some (cosetMap sr emb (g - 1) (v1 - sr_d, 0)) := by
                simp [Mg, List.getLast?_map, hgt]
              have hstep : 1 + (g - 3) + 1 = g - 1 := by omega
              refine ⟨M1 ++ Mg, ?_, ?_, ?_, ?_, ?_⟩
              · exact chain_append_of_adj hM1c (lift_layer_chain hemb_sub_mem (g - 1) hgc)
                  hM1t (hstep ▸ hMgh) (sr_adj_up hsr emb (1 + (g - 3)) 0)
              · rw [List.nodup_append]
                refine ⟨hM1nd, hgnd.map (fun x y h => (hcoset_inj _ (by omega) _ (by omega) x y h).2), ?_⟩
                intro x hx y hy hxy; subst hxy
                obtain ⟨j, hj1, hj2, v₁, rfl⟩ := (hM1m _).mp hx
                simp only [Mg, List.mem_map] at hy
                obtain ⟨v₂, _, hEq⟩ := hy
                have := (hcoset_inj j (by omega) (g - 1) (by omega) v₁ v₂ hEq.symm).1; omega
              · rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hM1h), hM1h]
              · rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hMgt), hMgt]
              · intro w
                rw [List.mem_append, hM1m]
                simp only [Mg, List.mem_map]
                constructor
                · rintro (⟨j, hj1, hj2, v, rfl⟩ | ⟨v, _, rfl⟩)
                  · exact ⟨j, hj1, by omega, v, rfl⟩
                  · exact ⟨g - 1, by omega, le_rfl, v, rfl⟩
                · rintro ⟨j, hj1, hj2, v, rfl⟩
                  by_cases hjeq : j = g - 1
                  · subst hjeq; exact Or.inr ⟨v, hgall v, rfl⟩
                  · exact Or.inl ⟨j, hj1, by omega, v, rfl⟩
          obtain ⟨M, hMc, hMnd, hMh, hMt, hMm⟩ := hmid_exists
          let L := [(0, 0)] ++ M ++ P0tail
          have h0_edge : (haarGraph m S).Adj (0, 0) (cosetMap sr emb 1 (0, 1)) := by
            rw [← h0_eq]; exact sr_adj_up hsr emb 0 0
          have hL1c : ([(0, 0)] ++ M).IsChain (haarGraph m S).Adj :=
            chain_append_of_adj (by simp) hMc (by simp) hMh h0_edge
          have hL1t : ([(0, 0)] ++ M).getLast? = some (cosetMap sr emb (g - 1) (v1 - sr_d, 0)) := by
            rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hMt), hMt]
          refine ⟨L, chain_append_of_adj hL1c hP0tail_ch hL1t hP0tail_hd (hwrap_up v1), ?_, ?_, ?_, ?_⟩
          · -- Nodup
            have h0_notin_M : (0, 0) ∉ M := by
              intro hm
              obtain ⟨j, hj1, hj2, v, hEq⟩ := (hMm _).mp hm
              have := (hcoset_inj 0 (by omega) j (by omega) (0, 0) v (h0_eq.trans hEq)).1; omega
            have h0_notin_P0 : (0, 0) ∉ P0tail := by
              intro hp
              simp only [P0tail, List.mem_map] at hp
              obtain ⟨v, hv, hEq⟩ := hp
              have hv0 : v = (0, 0) :=
                (hcoset_inj 0 (by omega) 0 (by omega) v (0, 0) (hEq.trans h0_eq.symm)).2
              subst hv0
              exact (List.nodup_cons.mp hl0_nd).1 hv
            have hM_disj_P0 : ∀ x ∈ M, ∀ y ∈ P0tail, x ≠ y := by
              intro x hx y hy hxy; subst hxy
              obtain ⟨j, hj1, hj2, v₁, rfl⟩ := (hMm _).mp hx
              simp only [P0tail, List.mem_map] at hy
              obtain ⟨v₂, _, hEq⟩ := hy
              have := (hcoset_inj j (by omega) 0 (by omega) v₁ v₂ hEq.symm).1; omega
            have hnd1 : ([(0, 0)] ++ M).Nodup := by
              simpa [List.nodup_cons] using ⟨h0_notin_M, hMnd⟩
            rw [List.nodup_append]
            refine ⟨hnd1, hP0tail_nd, ?_⟩
            intro x hx y hy hxy; subst hxy
            rcases List.mem_append.mp hx with hx0 | hxM
            · simp only [List.mem_singleton] at hx0; subst hx0; exact h0_notin_P0 hy
            · exact hM_disj_P0 _ hxM _ hy rfl
          · simp [L]
          · rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hP0tail_lt), hP0tail_lt]
          · intro w
            obtain ⟨j, hj_lt, v, rfl⟩ := hcoset_surj w
            by_cases hj0 : j = 0
            · subst hj0
              have hv := hl0_all v
              simp only [List.mem_cons] at hv
              rcases hv with rfl | hv'
              · exact List.mem_append_left _ (List.mem_append_left _ (by simp [h0_eq]))
              · exact List.mem_append_right _ (List.mem_map.mpr ⟨v, List.mem_cons.mpr hv', rfl⟩)
            · exact List.mem_append_left _ (List.mem_append_right _
                ((hMm _).mpr ⟨j, by omega, by omega, v, rfl⟩))
    · by_cases hk1 : k = 1
      · -- CASE k = 1: single downward lap W_0 → W_{g-1} → ... → W_2 → W_1!
        subst hk1
        obtain ⟨l0, hl0_ch, hl0_nd, hl0_hd, hl0_lt, hl0_all, _⟩ := laceable_chain01 hlace 0 0
        let P0 := l0.map (cosetMap sr emb 0)
        have hP0_ch : P0.IsChain (haarGraph m S).Adj := lift_layer_chain hemb_sub_mem 0 hl0_ch
        have hP0_nd : P0.Nodup :=
          hl0_nd.map (fun x y h => (hcoset_inj 0 (by omega) 0 (by omega) x y h).2)
        have hP0_hd : P0.head? = some (0, 0) := by
          simp [P0, List.head?_map, hl0_hd, h0_eq]
        have hP0_lt : P0.getLast? = some (cosetMap sr emb 0 (0, 1)) := by
          simp [P0, List.getLast?_map, hl0_lt]
        have hrest_exists : ∃ R : List (ZMod m × Fin 2),
            R.IsChain (haarGraph m S).Adj ∧ R.Nodup ∧
            R.head? = some (cosetMap sr emb (g - 1) (0 - sr_d, 0)) ∧
            R.getLast? = some (b, 1) ∧
            (∀ w, w ∈ R ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ g - 1 ∧ ∃ v, w = cosetMap sr emb j v) := by
          by_cases hg2 : g = 2
          · subst hg2
            obtain ⟨l1, hc1, hnd1, hh1, ht1, hall1, _⟩ := laceable_chain01 hlace (0 - sr_d) bd
            refine ⟨l1.map (cosetMap sr emb 1), lift_layer_chain hemb_sub_mem 1 hc1,
              hnd1.map (fun x y h => (hcoset_inj 1 (by omega) 1 (by omega) x y h).2),
              by simp [List.head?_map, hh1], by rw [hbk]; simp [List.getLast?_map, ht1], ?_⟩
            intro w
            simp only [List.mem_map]
            constructor
            · rintro ⟨v, _, rfl⟩; exact ⟨1, le_rfl, le_rfl, v, rfl⟩
            · rintro ⟨j, hj1, hj2, v, rfl⟩
              have : j = 1 := by omega
              subst this; exact ⟨v, hall1 v, rfl⟩
          · -- g ≥ 3: layers g - 1 .. 2 via down_single_layers, then layer 1
            obtain ⟨M, hMc, hMnd, hMh, hMt, hMm⟩ :=
              down_single_layers hsr hemb_sub_mem hcoset_inj hlace (0 - sr_d) 2 (g - 3) (by omega)
            obtain ⟨l1, hc1, hnd1, hh1, ht1, hall1, _⟩ := laceable_chain01 hlace (0 - sr_d) bd
            let P1 := l1.map (cosetMap sr emb 1)
            have hP1h : P1.head? = some (cosetMap sr emb 1 (0 - sr_d, 0)) := by
              simp [P1, List.head?_map, hh1]
            have hP1t : P1.getLast? = some (b, 1) := by
              rw [hbk]; simp [P1, List.getLast?_map, ht1]
            have htop_eq : 2 + (g - 3) = g - 1 := by omega
            refine ⟨M ++ P1, ?_, ?_, ?_, ?_, ?_⟩
            · exact chain_append_of_adj hMc (lift_layer_chain hemb_sub_mem 1 hc1) hMt hP1h
                (sr_adj_down hsr emb 1 (0 - sr_d))
            · rw [List.nodup_append]
              refine ⟨hMnd, hnd1.map (fun x y h => (hcoset_inj 1 (by omega) 1 (by omega) x y h).2), ?_⟩
              intro x hx y hy hxy; subst hxy
              obtain ⟨j, hj1, hj2, v₁, rfl⟩ := (hMm _).mp hx
              simp only [P1, List.mem_map] at hy
              obtain ⟨v₂, _, hEq⟩ := hy
              have := (hcoset_inj j (by omega) 1 (by omega) v₁ v₂ hEq.symm).1; omega
            · rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hMh), hMh, htop_eq]
            · rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hP1t), hP1t]
            · intro w
              rw [List.mem_append, hMm]
              simp only [P1, List.mem_map]
              constructor
              · rintro (⟨j, hj1, hj2, v, rfl⟩ | ⟨v, _, rfl⟩)
                · exact ⟨j, by omega, by omega, v, rfl⟩
                · exact ⟨1, le_rfl, by omega, v, rfl⟩
              · rintro ⟨j, hj1, hj2, v, rfl⟩
                by_cases hjeq : j = 1
                · subst hjeq; exact Or.inr ⟨v, hall1 v, rfl⟩
                · exact Or.inl ⟨j, by omega, by omega, v, rfl⟩
        obtain ⟨R, hRc, hRnd, hRh, hRt, hRm⟩ := hrest_exists
        refine ⟨P0 ++ R, chain_append_of_adj hP0_ch hRc hP0_lt hRh (hwrap_down 0), ?_, ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hP0_nd, hRnd, ?_⟩
          intro x hx y hy hxy; subst hxy
          simp only [P0, List.mem_map] at hx
          obtain ⟨v₁, _, rfl⟩ := hx
          obtain ⟨j, hj1, hj2, v₂, hEq⟩ := (hRm _).mp hy
          have := (hcoset_inj 0 (by omega) j (by omega) v₁ v₂ hEq).1; omega
        · rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hP0_hd), hP0_hd]
        · rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hRt), hRt]
        · intro w
          obtain ⟨j, hj_lt, v, rfl⟩ := hcoset_surj w
          by_cases hj0 : j = 0
          · subst hj0; exact List.mem_append_left _ (List.mem_map.mpr ⟨v, hl0_all v, rfl⟩)
          · exact List.mem_append_right _ ((hRm _).mpr ⟨j, by omega, by omega, v, rfl⟩)
      · -- CASE 2 ≤ k ≤ g - 1 (so g ≥ 3!): two-strand spiral!
        have hk2 : 2 ≤ k := by omega
        have h01_ne : (0 : ZMod d) ≠ (1 : ZMod d) := by
          intro h
          have hv := congrArg ZMod.val h
          have : Fact (1 < d) := ⟨by omega⟩
          rw [ZMod.val_zero, ZMod.val_one] at hv
          omega
        -- Step 1: split layer 0 at (0, 0) and (1, 0)
        obtain ⟨l01, l02, y01, hy0_ne, h01c, h02c, h01nd, h02nd, h0disj, h01h, h01t, h02h, h02t, h0all⟩ :=
          laceable_split_target hlace h01_ne 0
        let P01 := l01.map (cosetMap sr emb 0)
        let P02 := l02.map (cosetMap sr emb 0)
        have hinj0 : Function.Injective (cosetMap sr emb 0) :=
          fun v₁ v₂ h => (hcoset_inj 0 (by omega) 0 (by omega) v₁ v₂ h).2
        have hP01h : P01.head? = some (0, 0) := by simp [P01, List.head?_map, h01h, h0_eq]
        have hP01t : P01.getLast? = some (cosetMap sr emb 0 (y01, 1)) := by
          simp [P01, List.getLast?_map, h01t]
        have hP02h : P02.head? = some (cosetMap sr emb 0 (1, 0)) := by
          simp [P02, List.head?_map, h02h]
        have hP02t : P02.getLast? = some (cosetMap sr emb 0 (0, 1)) := by
          simp [P02, List.getLast?_map, h02t]
        let u1 : ZMod d := y01 - sr_d
        let u2 : ZMod d := 0 - sr_d
        have hu_ne : u1 ≠ u2 := fun h => hy0_ne (sub_left_inj.mp h)
        -- Step 2: two disjoint strands spanning layers g - 1 down to k (inclusive),
        -- ending at (zk, 1) and (bd, 1) in layer k!
        have htop_two : ∃ (M1 M2 : List (ZMod m × Fin 2)) (zk : ZMod d),
            M1.IsChain (haarGraph m S).Adj ∧ M2.IsChain (haarGraph m S).Adj ∧
            M1.Nodup ∧ M2.Nodup ∧ (∀ x ∈ M1, x ∉ M2) ∧
            M1.head? = some (cosetMap sr emb (g - 1) (u1, 0)) ∧
            M1.getLast? = some (cosetMap sr emb k (zk, 1)) ∧
            M2.head? = some (cosetMap sr emb (g - 1) (u2, 0)) ∧
            M2.getLast? = some (b, 1) ∧
            (∀ w, w ∈ M1 ∨ w ∈ M2 ↔
              ∃ j : ℕ, k ≤ j ∧ j ≤ g - 1 ∧ ∃ v, w = cosetMap sr emb j v) := by
          by_cases hkg : k = g - 1
          · subst hkg
            obtain ⟨lk1, lk2, zk, _, hkc1, hkc2, hknd1, hknd2, hkdisj, hkh1, hkt1, hkh2, hkt2, hkall⟩ :=
              laceable_split_target hlace hu_ne bd
            have hinjk : Function.Injective (cosetMap sr emb (g - 1)) :=
              fun v₁ v₂ h => (hcoset_inj _ (by omega) _ (by omega) v₁ v₂ h).2
            refine ⟨lk1.map (cosetMap sr emb (g - 1)), lk2.map (cosetMap sr emb (g - 1)), zk,
              lift_layer_chain hemb_sub_mem _ hkc1, lift_layer_chain hemb_sub_mem _ hkc2,
              hknd1.map hinjk, hknd2.map hinjk, ?_,
              by simp [List.head?_map, hkh1], by simp [List.getLast?_map, hkt1],
              by simp [List.head?_map, hkh2], by rw [hbk]; simp [List.getLast?_map, hkt2], ?_⟩
            · intro x hx1 hx2
              simp only [List.mem_map] at hx1 hx2
              obtain ⟨v₁, hv₁, rfl⟩ := hx1; obtain ⟨v₂, hv₂, hEq⟩ := hx2
              have := hinjk hEq; subst this; exact hkdisj v₂ hv₁ hv₂
            · intro w
              simp only [List.mem_map]
              constructor
              · rintro (⟨v, _, rfl⟩ | ⟨v, _, rfl⟩) <;> exact ⟨g - 1, le_rfl, le_rfl, v, rfl⟩
              · rintro ⟨j, hj1, hj2, v, rfl⟩
                have : j = g - 1 := by omega
                subst this
                rcases hkall v with hv | hv
                · exact Or.inl ⟨v, hv, rfl⟩
                · exact Or.inr ⟨v, hv, rfl⟩
          · -- k < g - 1: down_two_strands on [k + 1 .. g - 1], then laceable_split_target at k!
            obtain ⟨U1, U2, w1, w2, hw_ne, hU1c, hU2c, hU1nd, hU2nd, hUdisj, hU1h, hU1t, hU2h, hU2t, hUmem⟩ :=
              down_two_strands hsr hemb_sub_mem hcoset_inj hlace (k + 1) (g - 1 - (k + 1)) (by omega) u1 u2 hu_ne
            obtain ⟨lk1, lk2, zk, _, hkc1, hkc2, hknd1, hknd2, hkdisj, hkh1, hkt1, hkh2, hkt2, hkall⟩ :=
              laceable_split_target hlace hw_ne bd
            let K1 := lk1.map (cosetMap sr emb k)
            let K2 := lk2.map (cosetMap sr emb k)
            have hinjk : Function.Injective (cosetMap sr emb k) :=
              fun v₁ v₂ h => (hcoset_inj k hk_lt k hk_lt v₁ v₂ h).2
            have hK1h : K1.head? = some (cosetMap sr emb k (w1, 0)) := by simp [K1, List.head?_map, hkh1]
            have hK1t : K1.getLast? = some (cosetMap sr emb k (zk, 1)) := by simp [K1, List.getLast?_map, hkt1]
            have hK2h : K2.head? = some (cosetMap sr emb k (w2, 0)) := by simp [K2, List.head?_map, hkh2]
            have hK2t : K2.getLast? = some (b, 1) := by rw [hbk]; simp [K2, List.getLast?_map, hkt2]
            have htop_eq : k + 1 + (g - 1 - (k + 1)) = g - 1 := by omega
            have hU_disj_K : ∀ x, (x ∈ U1 ∨ x ∈ U2) → x ∉ K1 ∧ x ∉ K2 := by
              intro x hx
              obtain ⟨j, hj1, hj2, v₁, rfl⟩ := (hUmem x).mp hx
              constructor
              · intro hm
                simp only [K1, List.mem_map] at hm
                obtain ⟨v₂, _, hEq⟩ := hm
                have := (hcoset_inj j (by omega) k hk_lt v₁ v₂ hEq.symm).1
                omega
              · intro hm
                simp only [K2, List.mem_map] at hm
                obtain ⟨v₂, _, hEq⟩ := hm
                have := (hcoset_inj j (by omega) k hk_lt v₁ v₂ hEq.symm).1
                omega
            refine ⟨U1 ++ K1, U2 ++ K2, zk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · exact chain_append_of_adj hU1c (lift_layer_chain hemb_sub_mem k hkc1) hU1t hK1h
                (sr_adj_down hsr emb k w1)
            · exact chain_append_of_adj hU2c (lift_layer_chain hemb_sub_mem k hkc2) hU2t hK2h
                (sr_adj_down hsr emb k w2)
            · rw [List.nodup_append]
              exact ⟨hU1nd, hknd1.map hinjk, fun x hx y hy hxy => (hU_disj_K x (Or.inl hx)).1 (hxy ▸ hy)⟩
            · rw [List.nodup_append]
              exact ⟨hU2nd, hknd2.map hinjk, fun x hx y hy hxy => (hU_disj_K x (Or.inr hx)).2 (hxy ▸ hy)⟩
            · intro x hx1 hx2
              rcases List.mem_append.mp hx1 with hxU1 | hxK1 <;>
              rcases List.mem_append.mp hx2 with hxU2 | hxK2
              · exact hUdisj x hxU1 hxU2
              · exact (hU_disj_K x (Or.inl hxU1)).2 hxK2
              · exact (hU_disj_K x (Or.inr hxU2)).1 hxK1
              · simp only [K1, K2, List.mem_map] at hxK1 hxK2
                obtain ⟨v₁, hv₁, rfl⟩ := hxK1; obtain ⟨v₂, hv₂, hEq⟩ := hxK2
                have := hinjk hEq; subst this; exact hkdisj v₂ hv₁ hv₂
            · rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hU1h), hU1h, htop_eq]
            · rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hK1t), hK1t]
            · rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hU2h), hU2h, htop_eq]
            · rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hK2t), hK2t]
            · intro w
              simp only [List.mem_append]
              constructor
              · rintro ((hw | hw) | (hw | hw))
                · obtain ⟨j, hj1, hj2, v, rfl⟩ := (hUmem w).mp (Or.inl hw)
                  exact ⟨j, by omega, by omega, v, rfl⟩
                · simp only [K1, List.mem_map] at hw; obtain ⟨v, _, rfl⟩ := hw
                  exact ⟨k, le_rfl, by omega, v, rfl⟩
                · obtain ⟨j, hj1, hj2, v, rfl⟩ := (hUmem w).mp (Or.inr hw)
                  exact ⟨j, by omega, by omega, v, rfl⟩
                · simp only [K2, List.mem_map] at hw; obtain ⟨v, _, rfl⟩ := hw
                  exact ⟨k, le_rfl, by omega, v, rfl⟩
              · rintro ⟨j, hj1, hj2, v, rfl⟩
                by_cases hjk : j = k
                · subst hjk
                  rcases hkall v with hv | hv
                  · exact Or.inl (Or.inr (List.mem_map.mpr ⟨v, hv, rfl⟩))
                  · exact Or.inr (Or.inr (List.mem_map.mpr ⟨v, hv, rfl⟩))
                · rcases (hUmem _).mpr ⟨j, by omega, by omega, v, rfl⟩ with hw | hw
                  · exact Or.inl (Or.inl hw)
                  · exact Or.inr (Or.inl hw)
        obtain ⟨M1, M2, zk, hM1c, hM2c, hM1nd, hM2nd, hMdisj, hM1h, hM1t, hM2h, hM2t, hMmem⟩ := htop_two
        -- Step 3: single chain Mid spanning layers k - 1 down to 1, from (zk, 0) to (1, 1)!
        have hmid_exists : ∃ Mid : List (ZMod m × Fin 2),
            Mid.IsChain (haarGraph m S).Adj ∧ Mid.Nodup ∧
            Mid.head? = some (cosetMap sr emb (k - 1) (zk, 0)) ∧
            Mid.getLast? = some (cosetMap sr emb 1 (1, 1)) ∧
            (∀ w, w ∈ Mid ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k - 1 ∧ ∃ v, w = cosetMap sr emb j v) := by
          by_cases hk2eq : k = 2
          · subst hk2eq
            obtain ⟨l1, hc1, hnd1, hh1, ht1, hall1, _⟩ := laceable_chain01 hlace zk 1
            refine ⟨l1.map (cosetMap sr emb 1), lift_layer_chain hemb_sub_mem 1 hc1,
              hnd1.map (fun x y h => (hcoset_inj 1 (by omega) 1 (by omega) x y h).2),
              by simp [List.head?_map, hh1], by simp [List.getLast?_map, ht1], ?_⟩
            intro w
            simp only [List.mem_map]
            constructor
            · rintro ⟨v, _, rfl⟩; exact ⟨1, le_rfl, le_rfl, v, rfl⟩
            · rintro ⟨j, hj1, hj2, v, rfl⟩
              have : j = 1 := by omega
              subst this; exact ⟨v, hall1 v, rfl⟩
          · -- k ≥ 3: layers k - 1 .. 2 via down_single_layers, then layer 1
            obtain ⟨D, hDc, hDnd, hDh, hDt, hDm⟩ :=
              down_single_layers hsr hemb_sub_mem hcoset_inj hlace zk 2 (k - 3) (by omega)
            obtain ⟨l1, hc1, hnd1, hh1, ht1, hall1, _⟩ := laceable_chain01 hlace zk 1
            let P1 := l1.map (cosetMap sr emb 1)
            have hP1h : P1.head? = some (cosetMap sr emb 1 (zk, 0)) := by simp [P1, List.head?_map, hh1]
            have hP1t : P1.getLast? = some (cosetMap sr emb 1 (1, 1)) := by simp [P1, List.getLast?_map, ht1]
            have htop_eq : 2 + (k - 3) = k - 1 := by omega
            refine ⟨D ++ P1, ?_, ?_, ?_, ?_, ?_⟩
            · exact chain_append_of_adj hDc (lift_layer_chain hemb_sub_mem 1 hc1) hDt hP1h
                (sr_adj_down hsr emb 1 zk)
            · rw [List.nodup_append]
              refine ⟨hDnd, hnd1.map (fun x y h => (hcoset_inj 1 (by omega) 1 (by omega) x y h).2), ?_⟩
              intro x hx y hy hxy; subst hxy
              obtain ⟨j, hj1, hj2, v₁, rfl⟩ := (hDm _).mp hx
              simp only [P1, List.mem_map] at hy
              obtain ⟨v₂, _, hEq⟩ := hy
              have := (hcoset_inj j (by omega) 1 (by omega) v₁ v₂ hEq.symm).1; omega
            · rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hDh), hDh, htop_eq]
            · rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hP1t), hP1t]
            · intro w
              rw [List.mem_append, hDm]
              simp only [P1, List.mem_map]
              constructor
              · rintro (⟨j, hj1, hj2, v, rfl⟩ | ⟨v, _, rfl⟩)
                · exact ⟨j, by omega, by omega, v, rfl⟩
                · exact ⟨1, le_rfl, by omega, v, rfl⟩
              · rintro ⟨j, hj1, hj2, v, rfl⟩
                by_cases hjeq : j = 1
                · subst hjeq; exact Or.inr ⟨v, hall1 v, rfl⟩
                · exact Or.inl ⟨j, by omega, by omega, v, rfl⟩
        obtain ⟨Mid, hMidc, hMidnd, hMidh, hMidt, hMidm⟩ := hmid_exists
        -- Step 4: concatenate (P01 ++ M1) ++ Mid ++ (P02 ++ M2)!
        let S1 := P01 ++ M1
        let S2 := P02 ++ M2
        have hS1c : S1.IsChain (haarGraph m S).Adj :=
          chain_append_of_adj (lift_layer_chain hemb_sub_mem 0 h01c) hM1c hP01t hM1h (hwrap_down y01)
        have hS2c : S2.IsChain (haarGraph m S).Adj :=
          chain_append_of_adj (lift_layer_chain hemb_sub_mem 0 h02c) hM2c hP02t hM2h (hwrap_down 0)
        have hS1h : S1.head? = some (0, 0) := by
          rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hP01h), hP01h]
        have hS1t : S1.getLast? = some (cosetMap sr emb k (zk, 1)) := by
          rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hM1t), hM1t]
        have hS2h : S2.head? = some (cosetMap sr emb 0 (1, 0)) := by
          rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hP02h), hP02h]
        have hS2t : S2.getLast? = some (b, 1) := by
          rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hM2t), hM2t]
        have hk_step : (k - 1) + 1 = k := by omega
        have hS1Mid_c : (S1 ++ Mid).IsChain (haarGraph m S).Adj :=
          chain_append_of_adj hS1c hMidc (hk_step ▸ hS1t) hMidh (sr_adj_down hsr emb (k - 1) zk)
        have hS1Mid_t : (S1 ++ Mid).getLast? = some (cosetMap sr emb 1 (1, 1)) := by
          rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hMidt), hMidt]
        have hLc : (S1 ++ Mid ++ S2).IsChain (haarGraph m S).Adj :=
          chain_append_of_adj hS1Mid_c hS2c hS1Mid_t hS2h (sr_adj_down hsr emb 0 1)
        -- Helper layer bounds for Nodup
        have h0_disj_M : ∀ x, (x ∈ P01 ∨ x ∈ P02) → x ∉ M1 ∧ x ∉ M2 := by
          intro x hx
          have hv : ∃ v, x = cosetMap sr emb 0 v := by
            rcases hx with hx | hx
            · simp only [P01, List.mem_map] at hx; obtain ⟨v, _, rfl⟩ := hx; exact ⟨v, rfl⟩
            · simp only [P02, List.mem_map] at hx; obtain ⟨v, _, rfl⟩ := hx; exact ⟨v, rfl⟩
          obtain ⟨v₁, rfl⟩ := hv
          constructor
          · intro hm
            obtain ⟨j, hj1, hj2, v₂, hEq⟩ := (hMmem _).mp (Or.inl hm)
            have := (hcoset_inj 0 (by omega) j (by omega) v₁ v₂ hEq).1
            omega
          · intro hm
            obtain ⟨j, hj1, hj2, v₂, hEq⟩ := (hMmem _).mp (Or.inr hm)
            have := (hcoset_inj 0 (by omega) j (by omega) v₁ v₂ hEq).1
            omega
        have h0_disj_Mid : ∀ x, (x ∈ P01 ∨ x ∈ P02) → x ∉ Mid := by
          intro x hx hm
          have hv : ∃ v, x = cosetMap sr emb 0 v := by
            rcases hx with hx | hx <;> (simp only [P01, P02, List.mem_map] at hx; obtain ⟨v, _, rfl⟩ := hx; exact ⟨v, rfl⟩)
          obtain ⟨v₁, rfl⟩ := hv
          obtain ⟨j, hj1, hj2, v₂, hEq⟩ := (hMidm _).mp hm
          have := (hcoset_inj 0 (by omega) j (by omega) v₁ v₂ hEq).1; omega
        have hM_disj_Mid : ∀ x, (x ∈ M1 ∨ x ∈ M2) → x ∉ Mid := by
          intro x hx hm
          obtain ⟨j₁, h1a, h1b, v₁, rfl⟩ := (hMmem x).mp hx
          obtain ⟨j₂, h2a, h2b, v₂, hEq⟩ := (hMidm _).mp hm
          have := (hcoset_inj j₁ (by omega) j₂ (by omega) v₁ v₂ hEq).1; omega
        have hS1nd : S1.Nodup := by
          rw [List.nodup_append]
          exact ⟨h01nd.map hinj0, hM1nd, fun x hx y hy hxy => (h0_disj_M x (Or.inl hx)).1 (hxy ▸ hy)⟩
        have hS2nd : S2.Nodup := by
          rw [List.nodup_append]
          exact ⟨h02nd.map hinj0, hM2nd, fun x hx y hy hxy => (h0_disj_M x (Or.inr hx)).2 (hxy ▸ hy)⟩
        have hS1Mid_nd : (S1 ++ Mid).Nodup := by
          rw [List.nodup_append]
          refine ⟨hS1nd, hMidnd, fun x hx y hy hxy => ?_⟩
          subst hxy
          rcases List.mem_append.mp hx with hxP | hxM
          · exact h0_disj_Mid x (Or.inl hxP) hy
          · exact hM_disj_Mid x (Or.inl hxM) hy
        have hLnd : (S1 ++ Mid ++ S2).Nodup := by
          rw [List.nodup_append]
          refine ⟨hS1Mid_nd, hS2nd, fun x hx y hy hxy => ?_⟩
          subst hxy
          rcases List.mem_append.mp hx with hxS1 | hxMid
          · rcases List.mem_append.mp hxS1 with hxP1 | hxM1 <;>
            rcases List.mem_append.mp hy with hxP2 | hxM2
            · simp only [P01, P02, List.mem_map] at hxP1 hxP2
              obtain ⟨v₁, hv₁, rfl⟩ := hxP1; obtain ⟨v₂, hv₂, hEq⟩ := hxP2
              have := hinj0 hEq; subst this; exact h0disj v₂ hv₁ hv₂
            · exact (h0_disj_M x (Or.inl hxP1)).2 hxM2
            · exact (h0_disj_M x (Or.inr hxP2)).1 hxM1
            · exact hMdisj x hxM1 hxM2
          · rcases List.mem_append.mp hy with hxP2 | hxM2
            · exact h0_disj_Mid x (Or.inr hxP2) hxMid
            · exact hM_disj_Mid x (Or.inr hxM2) hxMid
        refine ⟨S1 ++ Mid ++ S2, hLc, hLnd, ?_, ?_, ?_⟩
        · have hS1Mid_h : (S1 ++ Mid).head? = some (0, 0) := by
            rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hS1h), hS1h]
          rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hS1Mid_h), hS1Mid_h]
        · rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hS2t), hS2t]
        · intro w
          obtain ⟨j, hj_lt, v, rfl⟩ := hcoset_surj w
          by_cases hj0 : j = 0
          · subst hj0
            rcases h0all v with hv | hv
            · exact List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩)))
            · exact List.mem_append_right _
                (List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
          · by_cases hjk : j < k
            · exact List.mem_append_left _ (List.mem_append_right _
                ((hMidm _).mpr ⟨j, by omega, by omega, v, rfl⟩))
            · rcases (hMmem _).mpr ⟨j, by omega, by omega, v, rfl⟩ with hm | hm
              · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm))
              · exact List.mem_append_right _ (List.mem_append_right _ hm)
  -- Translate from (0, 0) to arbitrary (x, 0) ⇝ (y, 1)!
  intro x y
  obtain ⟨l, hch, hnd, hhd, hlt, hall⟩ := hfrom0 (y - x)
  let tr : ZMod m × Fin 2 → ZMod m × Fin 2 := fun v => (x + v.1, v.2)
  have htr_adj : ∀ u v, (haarGraph m S).Adj u v → (haarGraph m S).Adj (tr u) (tr v) := by
    intro u v huv
    rcases huv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine Or.inl ⟨h1, h2, ?_⟩; simpa [tr, add_sub_add_left_eq_sub] using h3
    · refine Or.inr ⟨h1, h2, ?_⟩; simpa [tr, add_sub_add_left_eq_sub] using h3
  have htr_inj : Function.Injective tr := by
    intro u v huv
    have h1 : x + u.1 = x + v.1 := by simpa [tr] using congrArg Prod.fst huv
    have h2 : u.2 = v.2 := by simpa [tr] using congrArg Prod.snd huv
    exact Prod.ext (add_left_cancel h1) h2
  have hl'_ch : (l.map tr).IsChain (haarGraph m S).Adj := chain_map tr htr_adj hch
  have hl'_hd : (l.map tr).head? = some (x, 0) := by
    simp [List.head?_map, hhd, tr]
  have hl'_lt : (l.map tr).getLast? = some (y, 1) := by
    simp [List.getLast?_map, hlt, tr]
  obtain ⟨p, hp⟩ := walk_of_chain (l.map tr) hl'_ch hl'_hd hl'_lt
  refine ⟨p, SimpleGraph.Walk.IsPath.mk' (hp ▸ hnd.map htr_inj), ?_⟩
  intro w
  rw [hp]
  exact List.mem_map.mpr ⟨(w.1 - x, w.2), hall (w.1 - x, w.2), by simp [tr]⟩

/-- Elementary subgroup structure of `ZMod m`: every proper `AddSubgroup K` of `ZMod m` has a
smallest positive integer generator `g ≥ 2` dividing `m`, with `d = m / g` and an explicit
additive embedding `ZMod d → ZMod m` whose range is `K`. -/
private lemma zmod_proper_subgroup_param {m : ℕ} [NeZero m] (K : AddSubgroup (ZMod m))
    (hK : K ≠ ⊤) (sr : ZMod m) (hsup : K ⊔ AddSubgroup.zmultiples sr = ⊤) :
    ∃ (g d : ℕ) (_ : NeZero d) (emb : ZMod d → ZMod m) (sr_d : ZMod d),
      2 ≤ g ∧ g * d = m ∧
      (∀ x y : ZMod d, emb (x + y) = emb x + emb y) ∧
      Function.Injective emb ∧
      (∀ z : ZMod m, z ∈ K ↔ ∃ t : ZMod d, emb t = z) ∧
      emb sr_d = (g : ZMod m) * sr ∧
      (∀ j₁ < g, ∀ j₂ < g, ∀ v₁ v₂ : ZMod d × Fin 2,
        cosetMap sr emb j₁ v₁ = cosetMap sr emb j₂ v₂ → j₁ = j₂ ∧ v₁ = v₂) ∧
      (∀ w : ZMod m × Fin 2, ∃ j < g, ∃ v : ZMod d × Fin 2, w = cosetMap sr emb j v) := by
  classical
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hex : ∃ n : ℕ, 0 < n ∧ (n : ZMod m) ∈ K := ⟨m, hm_pos, by simp⟩
  let g : ℕ := Nat.find hex
  have hg_spec : 0 < g ∧ (g : ZMod m) ∈ K := Nat.find_spec hex
  have hg_min : ∀ n : ℕ, 0 < n → n < g → (n : ZMod m) ∉ K :=
    fun n hn hlt hmem => Nat.find_min hex hlt ⟨hn, hmem⟩
  have hmem_iff_dvd : ∀ n : ℕ, (n : ZMod m) ∈ K ↔ g ∣ n := by
    intro n
    constructor
    · intro hn
      have hrem : ((n % g : ℕ) : ZMod m) ∈ K := by
        have hdiv : n = g * (n / g) + n % g := (Nat.div_add_mod n g).symm
        have hq : ((g * (n / g) : ℕ) : ZMod m) ∈ K := by
          have : ((g * (n / g) : ℕ) : ZMod m) = (n / g) • (g : ZMod m) := by
            simp [nsmul_eq_mul, mul_comm]
          rw [this]
          exact K.nsmul_mem hg_spec.2 (n / g)
        have hsub : (n : ZMod m) - ((g * (n / g) : ℕ) : ZMod m) = ((n % g : ℕ) : ZMod m) := by
          have : (n : ZMod m) = ((g * (n / g) : ℕ) : ZMod m) + ((n % g : ℕ) : ZMod m) := by
            simpa using congrArg (Nat.cast : ℕ → ZMod m) hdiv
          rw [this, add_sub_cancel_left]
        rw [← hsub]
        exact K.sub_mem hn hq
      have hmod0 : n % g = 0 := by
        by_contra hne
        exact hg_min (n % g) (Nat.pos_of_ne_zero hne) (Nat.mod_lt n hg_spec.1) hrem
      exact Nat.dvd_of_mod_eq_zero hmod0
    · rintro ⟨q, rfl⟩
      have : ((g * q : ℕ) : ZMod m) = q • (g : ZMod m) := by simp [nsmul_eq_mul, mul_comm]
      rw [this]
      exact K.nsmul_mem hg_spec.2 q
  have hg_dvd : g ∣ m := (hmem_iff_dvd m).mp (by simp)
  have hg_ge2 : 2 ≤ g := by
    by_contra hlt
    have hg1 : g = 1 := by omega
    have h1K : (1 : ZMod m) ∈ K := by simpa [hg1] using hg_spec.2
    apply hK
    ext x
    simp only [AddSubgroup.mem_top, iff_true]
    have : x = x.val • (1 : ZMod m) := by simp [nsmul_eq_mul]
    rw [this]
    exact K.nsmul_mem h1K x.val
  let d : ℕ := m / g
  have hgd : g * d = m := Nat.mul_div_cancel' hg_dvd
  have hd_pos : 0 < d := by
    rw [← hgd] at hm_pos
    exact Nat.pos_of_mul_pos_left hm_pos
  have : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
  let emb : ZMod d → ZMod m := fun t => ((g * t.val : ℕ) : ZMod m)
  have hemb_add : ∀ x y : ZMod d, emb (x + y) = emb x + emb y := by
    intro x y
    simp only [emb]
    have hval : (x + y).val = (x.val + y.val) % d := ZMod.val_add x y
    rw [hval]
    have hmod : g * ((x.val + y.val) % d) + g * (d * ((x.val + y.val) / d)) =
        g * (x.val + y.val) := by
      have := Nat.mod_add_div (x.val + y.val) d
      calc g * ((x.val + y.val) % d) + g * (d * ((x.val + y.val) / d))
          = g * ((x.val + y.val) % d + d * ((x.val + y.val) / d)) := by ring
        _ = g * (x.val + y.val) := by rw [this]
    have hzero : ((g * (d * ((x.val + y.val) / d)) : ℕ) : ZMod m) = 0 := by
      have : g * (d * ((x.val + y.val) / d)) = m * ((x.val + y.val) / d) := by
        rw [← mul_assoc, hgd]
      rw [this, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hcast : ((g * ((x.val + y.val) % d) : ℕ) : ZMod m) =
        ((g * (x.val + y.val) : ℕ) : ZMod m) := by
      have h1 : ((g * ((x.val + y.val) % d) : ℕ) : ZMod m) +
          ((g * (d * ((x.val + y.val) / d)) : ℕ) : ZMod m) =
          ((g * (x.val + y.val) : ℕ) : ZMod m) := by
        simpa using congrArg (Nat.cast : ℕ → ZMod m) hmod
      simpa [hzero] using h1
    rw [hcast]
    push_cast
    ring
  have hemb_inj : Function.Injective emb := by
    intro x y hxy
    have hxlt : g * x.val < m := by
      calc g * x.val < g * d := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) hg_spec.1
        _ = m := hgd
    have hylt : g * y.val < m := by
      calc g * y.val < g * d := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y) hg_spec.1
        _ = m := hgd
    have hv := congrArg ZMod.val hxy
    simp only [emb] at hv
    rw [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt hylt] at hv
    have hveq : x.val = y.val := Nat.eq_of_mul_eq_mul_left hg_spec.1 hv
    exact ZMod.val_injective d hveq
  have hK_iff : ∀ z : ZMod m, z ∈ K ↔ ∃ t : ZMod d, emb t = z := by
    intro z
    constructor
    · intro hz
      have hzd : g ∣ z.val := (hmem_iff_dvd z.val).mp (by simpa using hz)
      obtain ⟨q, hq⟩ := hzd
      have hqlt : q < d := by
        have hzlt : z.val < m := ZMod.val_lt z
        rw [hq, ← hgd] at hzlt
        exact Nat.lt_of_mul_lt_mul_left hzlt
      refine ⟨(q : ZMod d), ?_⟩
      simp only [emb, ZMod.val_natCast_of_lt hqlt, ← hq, ZMod.natCast_zmod_val]
    · rintro ⟨t, rfl⟩
      exact (hmem_iff_dvd (g * t.val)).mpr (dvd_mul_right g t.val)
  have hgsr_mem : (g : ZMod m) * sr ∈ K := by
    have : (g : ZMod m) * sr = ((g * sr.val : ℕ) : ZMod m) := by
      simp [Nat.cast_mul]
    rw [this]
    exact (hmem_iff_dvd _).mpr (dvd_mul_right g sr.val)
  obtain ⟨sr_d, hsr_d⟩ := (hK_iff _).mp hgsr_mem
  have hcoset_inj : ∀ j₁ < g, ∀ j₂ < g, ∀ v₁ v₂ : ZMod d × Fin 2,
      cosetMap sr emb j₁ v₁ = cosetMap sr emb j₂ v₂ → j₁ = j₂ ∧ v₁ = v₂ := by
    intro j₁ hj₁ j₂ hj₂ v₁ v₂ hEq
    have hsnd : v₁.2 = v₂.2 := by
      simpa [cosetMap] using congrArg Prod.snd hEq
    have hfst : (j₁ : ZMod m) * sr + emb v₁.1 = (j₂ : ZMod m) * sr + emb v₂.1 := by
      simpa [cosetMap] using congrArg Prod.fst hEq
    -- Show j₁ = j₂ by ruling out 0 < |j₁ - j₂| < g
    have hjeq : j₁ = j₂ := by
      by_contra hne
      have hdiff_mem : ∀ a b : ℕ, a < b → b < g →
          ((b - a : ℕ) : ZMod m) * sr ∈ K → False := by
        intro a b hab hbg hmem
        -- Since K ⊔ zmultiples sr = ⊤, (b - a) • x ∈ K for all x, in particular x = 1!
        have h1_in_sup : (1 : ZMod m) ∈ K ⊔ AddSubgroup.zmultiples sr := by
          rw [hsup]; trivial
        rw [AddSubgroup.mem_sup] at h1_in_sup
        obtain ⟨k, hk, z, hz, hkz⟩ := h1_in_sup
        obtain ⟨c, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
        have h1mul : ((b - a : ℕ) : ZMod m) =
            (b - a) • k + c • (((b - a : ℕ) : ZMod m) * sr) := by
          calc ((b - a : ℕ) : ZMod m)
              = ((b - a : ℕ) : ZMod m) * 1 := (mul_one _).symm
            _ = ((b - a : ℕ) : ZMod m) * (k + c • sr) := by rw [hkz]
            _ = (b - a) • k + c • (((b - a : ℕ) : ZMod m) * sr) := by
                simp only [nsmul_eq_mul, zsmul_eq_mul]; ring
        have hba_K : ((b - a : ℕ) : ZMod m) ∈ K := by
          rw [h1mul]
          exact K.add_mem (K.nsmul_mem hk (b - a)) (K.zsmul_mem hmem c)
        exact hg_min (b - a) (by omega) (by omega) hba_K
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hmem : ((j₂ - j₁ : ℕ) : ZMod m) * sr ∈ K := by
          have hsub : ((j₂ - j₁ : ℕ) : ZMod m) * sr = emb v₁.1 - emb v₂.1 := by
            rw [Nat.cast_sub (Nat.le_of_lt hlt)]
            calc ((j₂ : ZMod m) - (j₁ : ZMod m)) * sr
                = ((j₂ : ZMod m) * sr + emb v₂.1) - ((j₁ : ZMod m) * sr + emb v₁.1) +
                    (emb v₁.1 - emb v₂.1) := by ring
              _ = emb v₁.1 - emb v₂.1 := by rw [hfst, sub_self, zero_add]
          rw [hsub]
          exact K.sub_mem ((hK_iff _).mpr ⟨v₁.1, rfl⟩) ((hK_iff _).mpr ⟨v₂.1, rfl⟩)
        exact hdiff_mem j₁ j₂ hlt hj₂ hmem
      · have hmem : ((j₁ - j₂ : ℕ) : ZMod m) * sr ∈ K := by
          have hsub : ((j₁ - j₂ : ℕ) : ZMod m) * sr = emb v₂.1 - emb v₁.1 := by
            rw [Nat.cast_sub (Nat.le_of_lt hgt)]
            calc ((j₁ : ZMod m) - (j₂ : ZMod m)) * sr
                = ((j₁ : ZMod m) * sr + emb v₁.1) - ((j₂ : ZMod m) * sr + emb v₂.1) +
                    (emb v₂.1 - emb v₁.1) := by ring
              _ = emb v₂.1 - emb v₁.1 := by rw [hfst, sub_self, zero_add]
          rw [hsub]
          exact K.sub_mem ((hK_iff _).mpr ⟨v₂.1, rfl⟩) ((hK_iff _).mpr ⟨v₁.1, rfl⟩)
        exact hdiff_mem j₂ j₁ hgt hj₁ hmem
    subst hjeq
    have hf2 : emb v₁.1 = emb v₂.1 := add_left_cancel hfst
    exact ⟨rfl, Prod.ext (hemb_inj hf2) hsnd⟩
  have hcoset_surj : ∀ w : ZMod m × Fin 2, ∃ j < g, ∃ v : ZMod d × Fin 2, w = cosetMap sr emb j v := by
    rintro ⟨x, i⟩
    have hx_in : x ∈ K ⊔ AddSubgroup.zmultiples sr := by rw [hsup]; trivial
    rw [AddSubgroup.mem_sup] at hx_in
    obtain ⟨k, hk, z, hz, hkz⟩ := hx_in
    obtain ⟨c, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    -- Reduce integer c modulo g: write c = g * q + r with 0 ≤ r < g
    let r : ℕ := (c % (g : ℤ)).toNat
    have hr_lt : r < g := by
      have hpos : 0 ≤ c % (g : ℤ) := Int.emod_nonneg c (by omega)
      have hlt : c % (g : ℤ) < (g : ℤ) := Int.emod_lt_of_pos c (by omega)
      omega
    have hc_eq : c = (g : ℤ) * (c / (g : ℤ)) + (r : ℤ) := by
      have hpos : 0 ≤ c % (g : ℤ) := Int.emod_nonneg c (by omega)
      have h1 := Int.mul_ediv_add_emod c (g : ℤ)
      have h2 : (r : ℤ) = c % (g : ℤ) := Int.toNat_of_nonneg hpos
      linarith
    have hrem_K : k + (c / (g : ℤ)) • ((g : ZMod m) * sr) ∈ K :=
      K.add_mem hk (K.zsmul_mem hgsr_mem _)
    obtain ⟨t, ht⟩ := (hK_iff _).mp hrem_K
    refine ⟨r, hr_lt, (t, i), Prod.ext ?_ rfl⟩
    simp only [cosetMap]
    have hc_cast : (c : ZMod m) = (g : ZMod m) * ((c / (g : ℤ) : ℤ) : ZMod m) + (r : ZMod m) := by
      simpa using congrArg (Int.cast : ℤ → ZMod m) hc_eq
    rw [ht, ← hkz, zsmul_eq_mul, hc_cast, zsmul_eq_mul]
    ring
  exact ⟨g, d, inferInstance, emb, sr_d, hg_ge2, hgd, hemb_add, hemb_inj, hK_iff, hsr_d,
    hcoset_inj, hcoset_surj⟩

/-- Strong induction on `|S| ≥ 3`: Hamilton-laceability of all connected cubic cyclic Haar graphs
(`H1`) implies Hamilton-laceability of *all* connected cyclic Haar graphs of degree `|S| ≥ 3`. -/
private theorem haarGraph_laceable_of_cubic_laceable (h1 : H1) :
    ∀ (k : ℕ), 3 ≤ k →
      ∀ (m : ℕ) [NeZero m] (S : Finset (ZMod m)),
        0 ∈ S → S.card = k → AddSubgroup.closure (S : Set (ZMod m)) = ⊤ →
        IsHamiltonLaceable (haarGraph m S) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk3 m _ S h0 hcard hgen
    by_cases hk_eq : k = 3
    · subst hk_eq
      rw [haarGraph_eq_fromRel]
      exact h1 m S h0 hcard hgen
    · have hk4 : 4 ≤ k := by omega
      -- Pick any sr ∈ S with sr ≠ 0
      have hex_sr : ∃ sr ∈ S, sr ≠ 0 := by
        by_contra hno
        have hsub : S ⊆ {0} := by
          intro x hx
          simp only [Finset.mem_singleton]
          by_contra hne
          exact hno ⟨x, hx, hne⟩
        have hle := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at hle
        omega
      obtain ⟨sr, hsr_mem, hsr_ne⟩ := hex_sr
      let S' : Finset (ZMod m) := S.erase sr
      have h0' : 0 ∈ S' := Finset.mem_erase.mpr ⟨hsr_ne.symm, h0⟩
      have hcard' : S'.card = k - 1 := by
        rw [Finset.card_erase_of_mem hsr_mem, hcard]
      let K : AddSubgroup (ZMod m) := AddSubgroup.closure (S' : Set (ZMod m))
      by_cases hKtop : K = ⊤
      · -- Case 1: S' already generates ZMod m; apply IH to S' and monotonicity!
        have hlace' : IsHamiltonLaceable (haarGraph m S') :=
          ih (k - 1) (by omega) (by omega) m S' h0' hcard' hKtop
        have hmono : haarGraph m S' ≤ haarGraph m S := haarGraph_mono (Finset.erase_subset sr S)
        intro x y
        obtain ⟨p, hpath, hall⟩ := hlace' x y
        refine ⟨p.mapLe hmono, (SimpleGraph.Walk.isPath_mapLe hmono).mpr hpath, ?_⟩
        intro w
        rw [SimpleGraph.Walk.support_mapLe_eq_support]
        exact hall w
      · -- Case 2: K is a proper subgroup; apply zmod_proper_subgroup_param + haarGraph_coset_lift!
        have hsup : K ⊔ AddSubgroup.zmultiples sr = ⊤ := by
          rw [← hgen]
          have hS_eq : (S : Set (ZMod m)) = insert sr (S' : Set (ZMod m)) := by
            ext x
            simp only [S', Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
              Set.mem_singleton_iff, Finset.mem_coe]
            constructor
            · intro hx
              by_cases h : x = sr
              · exact Or.inl h
              · exact Or.inr ⟨hx, h⟩
            · rintro (rfl | ⟨hx, _⟩)
              · exact hsr_mem
              · exact hx
          rw [hS_eq, Set.insert_eq, AddSubgroup.closure_union, ← AddSubgroup.zmultiples_eq_closure]
          exact sup_comm _ _
        obtain ⟨g, d, _, emb, sr_d, hg2, hgd, hemb_add, hemb_inj, hK_iff, hsr_d,
          hcoset_inj, hcoset_surj⟩ := zmod_proper_subgroup_param K hKtop sr hsup
        -- Pull back S' along emb to S'' ⊆ ZMod d
        let S'' : Finset (ZMod d) := Finset.univ.filter (fun t => emb t ∈ S')
        have hS''_mem : ∀ t : ZMod d, t ∈ S'' ↔ emb t ∈ S' := by
          intro t; simp [S'']
        have hemb_zero : emb 0 = 0 := by
          have := hemb_add 0 0; simpa using this.symm
        have h0'' : 0 ∈ S'' := (hS''_mem 0).mpr (hemb_zero.symm ▸ h0')
        have hS''_img : S''.image emb = S' := by
          ext z
          simp only [Finset.mem_image, hS''_mem]
          constructor
          · rintro ⟨t, ht, rfl⟩; exact ht
          · intro hz
            have hzK : z ∈ K := AddSubgroup.subset_closure hz
            obtain ⟨t, rfl⟩ := (hK_iff z).mp hzK
            exact ⟨t, hz, rfl⟩
        have hcard'' : S''.card = k - 1 := by
          have hinj_card : (S''.image emb).card = S''.card :=
            Finset.card_image_of_injective S'' hemb_inj
          rw [← hinj_card, hS''_img, hcard']
        have hd3 : 3 ≤ d := by
          have hle : S''.card ≤ Fintype.card (ZMod d) := Finset.card_le_univ S''
          rw [ZMod.card, hcard''] at hle
          omega
        have hgen'' : AddSubgroup.closure (S'' : Set (ZMod d)) = ⊤ := by
          -- Image of closure(S'') under emb equals closure(S') = K
          let embHom : ZMod d →+ ZMod m :=
            { toFun := emb, map_zero' := hemb_zero, map_add' := hemb_add }
          have hmap : (AddSubgroup.closure (S'' : Set (ZMod d))).map embHom = K := by
            rw [AddMonoidHom.map_closure]
            have : embHom '' (S'' : Set (ZMod d)) = (S' : Set (ZMod m)) := by
              rw [← Finset.coe_image]
              exact congrArg (fun s : Finset (ZMod m) => (s : Set (ZMod m))) hS''_img
            rw [this]
          ext t
          simp only [AddSubgroup.mem_top, iff_true]
          have hmem : emb t ∈ (AddSubgroup.closure (S'' : Set (ZMod d))).map embHom := by
            rw [hmap]
            exact (hK_iff (emb t)).mpr ⟨t, rfl⟩
          obtain ⟨t', ht', ht'eq⟩ := AddSubgroup.mem_map.mp hmem
          have heq : t' = t := hemb_inj ht'eq
          exact heq ▸ ht'
        have hlace'' : IsHamiltonLaceable (haarGraph d S'') :=
          ih (k - 1) (by omega) (by omega) d S'' h0'' hcard'' hgen''
        have hemb_sub_mem : ∀ x y : ZMod d, y - x ∈ S'' → emb y - emb x ∈ S := by
          intro x y hxy
          have h1 : emb (y - x) = emb y - emb x := by
            have := hemb_add (y - x) x
            rw [sub_add_cancel] at this
            exact eq_sub_of_add_eq this.symm
          rw [← h1]
          exact Finset.erase_subset sr S ((hS''_mem _).mp hxy)
        exact haarGraph_coset_lift hsr_mem hg2 hd3 hemb_add hemb_sub_mem sr_d hsr_d
          hcoset_inj hcoset_surj hlace''

end SpiralLifting

/-! ### Part 4: Main reduction theorem -/

private lemma isUnit_of_zmultiples_eq_top {m : ℕ} [NeZero m] {x : ZMod m}
    (h : AddSubgroup.zmultiples x = ⊤) : IsUnit x := by
  have h1 : (1 : ZMod m) ∈ AddSubgroup.zmultiples x := by rw [h]; trivial
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h1
  rw [zsmul_eq_mul] at hk
  exact ⟨⟨x, (k : ZMod m), by rw [mul_comm]; exact hk, hk⟩, rfl⟩

/-- Main reduction: `OMA.R_arxiv_2504_16205_R1.H2` follows from `H1` (Hamilton-laceability of
connected cubic cyclic Haar graphs) and `H2` (disconnected-spoke-subgraph multi-spoke
bicirculants with no common unit rim step). -/
theorem main : H1 → H2 → OMA.R_arxiv_2504_16205_R1.H2 := by
  classical
  intro h1 h2 m _ G d hinv hreg hd hconn hGP htwo hnounit
  -- First eliminate any graph with a common unit rim step
  by_cases hrim : ∃ r : ZMod m, IsUnit r ∧ G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (r, 1)
  · obtain ⟨r, hr, hr0, hr1⟩ := hrim
    obtain ⟨a, _, _, ha, _⟩ := htwo
    exact hamiltonianCycle_of_common_unit_rim G hinv (two_le_of_three_le_reg hreg hd) hr hr0 hr1 ha
  · push Not at hrim
    -- Next branch on whether the spoke-only subgraph is disconnected
    by_cases hdisc : ∃ a : ZMod m, G.Adj (0, 0) (a, 1) ∧
        AddSubgroup.closure {x : ZMod m | G.Adj (0, 0) (x + a, 1)} ≠ ⊤
    · exact h2 m G d hinv hreg hd hconn hGP htwo hnounit hdisc
        (fun r hr ⟨h0, h1⟩ => hrim r hr h0 h1)
    · -- Connected spoke-only subgraph: lift via spiral lifting from H1!
      obtain ⟨a, b, hab, ha, hb⟩ := htwo
      have hgen_set : AddSubgroup.closure {x : ZMod m | G.Adj (0, 0) (x + a, 1)} = ⊤ := by
        by_contra hne
        exact hdisc ⟨a, ha, hne⟩
      let S : Finset (ZMod m) := Finset.univ.filter (fun x => G.Adj (0, 0) (x + a, 1))
      have hS_coe : (S : Set (ZMod m)) = {x : ZMod m | G.Adj (0, 0) (x + a, 1)} := by
        ext x; simp [S]
      have hgen : AddSubgroup.closure (S : Set (ZMod m)) = ⊤ := hS_coe ▸ hgen_set
      have h0 : 0 ∈ S := by simp [S, ha]
      have hba_mem : b - a ∈ S := by simp [S, hb]
      have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      have hcard3 : 3 ≤ S.card := by
        have hcard2 : 2 ≤ S.card := by
          have hsub : ({0, b - a} : Finset (ZMod m)) ⊆ S := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hc : ({0, b - a} : Finset (ZMod m)).card = 2 := Finset.card_pair hba_ne.symm
          exact hc ▸ Finset.card_le_card hsub
        by_contra hlt
        have hcard_eq : S.card = 2 := by omega
        have hS_eq : S = {0, b - a} := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            by_contra hnot
            have hsub : insert x ({0, b - a} : Finset (ZMod m)) ⊆ S := by
              intro y hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl <;> assumption
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hnot, Finset.card_pair hba_ne.symm] at hc
            omega
          · rw [Finset.card_pair hba_ne.symm, hcard_eq]
        have hzmul : AddSubgroup.zmultiples (b - a) = ⊤ := by
          rw [← hgen, hS_eq]
          have : (({0, b - a} : Finset (ZMod m)) : Set (ZMod m)) = {0, b - a} := by simp
          rw [this, Set.insert_eq, AddSubgroup.closure_union,
            ← AddSubgroup.zmultiples_eq_closure, ← AddSubgroup.zmultiples_eq_closure,
            AddSubgroup.zmultiples_zero_eq_bot, bot_sup_eq]
        exact hnounit b a hab.symm hb ha (isUnit_of_zmultiples_eq_top hzmul)
      have hlace : IsHamiltonLaceable (haarGraph m S) :=
        haarGraph_laceable_of_cubic_laceable h1 S.card hcard3 m S h0 rfl hgen
      obtain ⟨l, hch, hnd, hhd, hlt, hall, _⟩ := laceable_chain01 hlace 0 0
      -- Map haarGraph m S into G by shifting orbit 1 by +a
      let φ : ZMod m × Fin 2 → ZMod m × Fin 2 :=
        fun v => if v.2 = 0 then (v.1, 0) else (v.1 + a, 1)
      have hφ_adj : ∀ u v, (haarGraph m S).Adj u v → G.Adj (φ u) (φ v) := by
        intro u v huv
        rcases huv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · simp only [φ, h1, h2, ↓reduceIte, Fin.one_eq_zero_iff]
          have h3' : G.Adj (0, 0) ((v.1 - u.1) + a, 1) := (Finset.mem_filter.mp h3).2
          have hsh := adj_add hinv u.1 (0, 0) ((v.1 - u.1) + a, 1) h3'
          have heq : v.1 - u.1 + a + u.1 = v.1 + a := by ring
          simpa [heq] using hsh
        · simp only [φ, h1, h2, ↓reduceIte, Fin.one_eq_zero_iff]
          have h3' : G.Adj (0, 0) ((u.1 - v.1) + a, 1) := (Finset.mem_filter.mp h3).2
          have hsh := adj_add hinv v.1 (0, 0) ((u.1 - v.1) + a, 1) h3'
          have heq : u.1 - v.1 + a + v.1 = u.1 + a := by ring
          exact (by simpa [heq] using hsh : G.Adj (v.1, 0) (u.1 + a, 1)).symm
      have hφ_inj : Function.Injective φ := by
        let ψ : ZMod m × Fin 2 → ZMod m × Fin 2 :=
          fun v => if v.2 = 0 then (v.1, 0) else (v.1 - a, 1)
        refine Function.LeftInverse.injective (g := ψ) ?_
        rintro ⟨x, i⟩
        fin_cases i <;> simp [φ, ψ]
      have hφ_surj : Function.Surjective φ := by
        rintro ⟨x, i⟩
        fin_cases i
        · exact ⟨(x, 0), by simp [φ]⟩
        · exact ⟨(x - a, 1), by simp [φ]⟩
      have hlG_ch : (l.map φ).IsChain G.Adj := chain_map φ hφ_adj hch
      have hlG_nd : (l.map φ).Nodup := hnd.map hφ_inj
      have hlG_hd : (l.map φ).head? = some (0, 0) := by simp [List.head?_map, hhd, φ]
      have hlG_lt : (l.map φ).getLast? = some (a, 1) := by simp [List.getLast?_map, hlt, φ]
      have hlG_all : ∀ w : ZMod m × Fin 2, w ∈ l.map φ := by
        intro w
        obtain ⟨u, rfl⟩ := hφ_surj w
        exact List.mem_map.mpr ⟨u, hall u, rfl⟩
      have hcardV : 3 ≤ Fintype.card (ZMod m × Fin 2) := by
        have hm2 := two_le_of_three_le_reg hreg hd
        rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]
        omega
      exact hamiltonianCycle_of_chain hlG_ch hlG_nd hlG_hd hlG_lt ha.symm hlG_all hcardV

end OMA.R_arxiv_2504_16205_R1_H2_R1
