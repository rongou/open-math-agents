import OMAReductions.R_arxiv_2610_21210_R1

/-!
# Structural reduction of `arxiv-2610.21210.R1.H2`

We prove general structural obstructions for every finite hypohamiltonian graph `G` on `Fin n`:

1. **Cycle extraction and reconstruction**: a Hamiltonian cycle of `G - v` induces a cyclic
   bijection `u : Fin (n - 1) → Fin n` onto `{w | w ≠ v}`, and conversely any cyclic bijection
   `f : Fin n → Fin n` whose consecutive images are adjacent yields `G.IsHamiltonian`.
2. **Insertion obstruction**: no vertex `v` is adjacent to two consecutive vertices on a
   Hamiltonian cycle of `G - v`.
3. **Cross-chord obstruction**: if `v` is adjacent to distinct vertices `u i` and `u j` on a
   Hamiltonian cycle of `G - v`, then the successors `u (i + 1)` and `u (j + 1)` are non-adjacent.
4. **Independence bound**: every independent set `I` of `G` satisfies `2 * I.card ≤ n - 1`.
5. **Sharp degree upper bound**: every vertex `v` satisfies `2 * ((G.neighborSet v).ncard + 1) ≤ n - 1`.
6. **Degree-3 triangle obstruction**: no vertex of degree `3` lies in a triangle.
7. **Complete elimination of `n < 10`**: `δ(G) ≥ 3` and `2 * (deg(v) + 1) ≤ n - 1` immediately force
   `9 ≤ n`, and at `n = 9` every vertex has degree `3`, contradicting the handshaking lemma.

The remaining range `10 ≤ n < 34` splits structurally into:
* `H1`: cubic (`∀ v, deg(v) = 3`), even-order (`Even n`), triangle-free, 3-connected planar
  hypohamiltonian graphs on `10 ≤ n < 34`.
* `H2`: non-cubic (`∃ v, 4 ≤ deg(v)`, hence `11 ≤ n < 34`), 3-connected planar hypohamiltonian
  graphs satisfying the sharp degree, independence, and degree-3 triangle bounds.
-/

namespace OMA.R_arxiv_2610_21210_R1_H2_R1

open OMA.S_arxiv_2610_21210 OMA.R_arxiv_2610_21210_R1 SimpleGraph

/-- Auxiliary walk building a cycle from a cyclic sequence `f : Fin n → α`. -/
private def buildCycleWalk {α : Type*} {H : SimpleGraph α} {n : ℕ} (hn : 0 < n)
    (f : Fin n → α)
    (hadj : ∀ i : Fin n, H.Adj (f i) (f ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩)) :
    ∀ k : ℕ, k ≤ n → H.Walk (f ⟨(n - k) % n, Nat.mod_lt _ hn⟩) (f ⟨0, hn⟩)
  | 0, _ => by
      have h0 : (n - 0) % n = 0 := by simp
      exact Walk.copy Walk.nil (congrArg f (Fin.ext h0.symm)) rfl
  | k + 1, hk => by
      have hpos : n - (k + 1) < n := by omega
      have hmod : (n - (k + 1)) % n = n - (k + 1) := Nat.mod_eq_of_lt hpos
      have hnext : ((n - (k + 1)) % n + 1) % n = (n - k) % n := by
        rw [hmod]
        congr 1
        omega
      have hfin : (⟨((n - (k + 1)) % n + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) =
          ⟨(n - k) % n, Nat.mod_lt _ hn⟩ := Fin.ext hnext
      have step : H.Adj (f ⟨(n - (k + 1)) % n, Nat.mod_lt _ hn⟩)
          (f ⟨(n - k) % n, Nat.mod_lt _ hn⟩) := by
        rw [← hfin]
        exact hadj ⟨(n - (k + 1)) % n, Nat.mod_lt _ hn⟩
      exact Walk.cons step (buildCycleWalk hn f hadj k (by omega))

private lemma buildCycleWalk_support {α : Type*} {H : SimpleGraph α} {n : ℕ} (hn : 0 < n)
    (f : Fin n → α)
    (hadj : ∀ i : Fin n, H.Adj (f i) (f ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩)) :
    ∀ k (hk : k ≤ n),
      (buildCycleWalk hn f hadj k hk).support =
        (List.range (k + 1)).map (fun j => f ⟨(n - k + j) % n, Nat.mod_lt _ hn⟩)
  | 0, _ => by
      simp [buildCycleWalk, Walk.support_copy]
  | k + 1, hk => by
      rw [buildCycleWalk, Walk.support_cons, buildCycleWalk_support hn f hadj k (by omega)]
      rw [List.range_succ_eq_map (n := k + 1), List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      dsimp
      congr 1
      apply Fin.ext
      dsimp
      congr 1
      omega

/-- Any injective cyclic ordering `f : Fin n → Fin n` (`3 ≤ n`) with adjacent consecutive
vertices witnesses `G.IsHamiltonian`. -/
private lemma isHamiltonian_of_cyclic {n : ℕ} (hn : 3 ≤ n) {G : SimpleGraph (Fin n)}
    (f : Fin n → Fin n) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin n, G.Adj (f i) (f ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) :
    G.IsHamiltonian := by
  intro _
  have hn0 : 0 < n := by omega
  have h0eq : (⟨(n - n) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨0, hn0⟩ := by
    apply Fin.ext; simp
  let c : G.Walk (f ⟨0, hn0⟩) (f ⟨0, hn0⟩) :=
    (buildCycleWalk hn0 f hadj n le_rfl).copy (congrArg f h0eq) rfl
  have hsup : c.support =
      (List.range (n + 1)).map (fun j => f ⟨j % n, Nat.mod_lt _ hn0⟩) := by
    simpa [c, Walk.support_copy] using buildCycleWalk_support hn0 f hadj n le_rfl
  have htail : c.support.tail =
      (List.range n).map (fun j => f ⟨(j + 1) % n, Nat.mod_lt _ hn0⟩) := by
    rw [hsup, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
    rfl
  have htail_nodup : c.support.tail.Nodup := by
    rw [htail, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    rw [List.mem_range] at ha hb
    have hval : (a + 1) % n = (b + 1) % n := congrArg Fin.val (hinj hab)
    by_cases ha' : a + 1 < n <;> by_cases hb' : b + 1 < n
    · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hval
      omega
    · have hb_eq : b + 1 = n := by omega
      rw [Nat.mod_eq_of_lt ha', hb_eq, Nat.mod_self] at hval
      omega
    · have ha_eq : a + 1 = n := by omega
      rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt hb'] at hval
      omega
    · omega
  have hlen : c.length = n := by
    have h1 := c.length_support
    rw [hsup, List.length_map, List.length_range] at h1
    omega
  have hne_nil : c ≠ Walk.nil := by
    intro hnil
    rw [hnil, Walk.length_nil] at hlen
    omega
  have hedges_nodup : c.edges.Nodup := by
    have hmap : c.edges =
        (List.range n).map (fun j =>
          s(f ⟨j % n, Nat.mod_lt _ hn0⟩, f ⟨(j + 1) % n, Nat.mod_lt _ hn0⟩)) := by
      rw [Walk.edges_eq_zipWith_support, hsup]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_zipWith, List.getElem_map, List.getElem_tail,
          List.getElem_range]
    rw [hmap, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    rw [List.mem_range] at ha hb
    rw [Sym2.eq_iff] at hab
    have hma : a % n = a := Nat.mod_eq_of_lt ha
    have hmb : b % n = b := Nat.mod_eq_of_lt hb
    rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have hv := congrArg Fin.val (hinj h1)
      dsimp at hv
      omega
    · have hv1 := congrArg Fin.val (hinj h1)
      have hv2 := congrArg Fin.val (hinj h2)
      dsimp at hv1 hv2
      rw [hma] at hv1
      rw [hmb] at hv2
      by_cases ha' : a + 1 < n <;> by_cases hb' : b + 1 < n
      · rw [Nat.mod_eq_of_lt ha'] at hv2
        rw [Nat.mod_eq_of_lt hb'] at hv1
        omega
      · have hb_eq : b + 1 = n := by omega
        rw [hb_eq, Nat.mod_self] at hv1
        rw [Nat.mod_eq_of_lt ha'] at hv2
        omega
      · have ha_eq : a + 1 = n := by omega
        rw [ha_eq, Nat.mod_self] at hv2
        rw [Nat.mod_eq_of_lt hb'] at hv1
        omega
      · omega
  have hcyc : c.IsCycle := ⟨⟨⟨hedges_nodup⟩, hne_nil⟩, htail_nodup⟩
  refine ⟨f ⟨0, hn0⟩, c, hcyc, ?_⟩
  intro x
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hinj
  obtain ⟨i, rfl⟩ := hbij.2 x
  have hmem : f i ∈ c.support.tail := by
    rw [htail, List.mem_map]
    by_cases hi0 : i.1 = 0
    · refine ⟨n - 1, List.mem_range.mpr (by omega), ?_⟩
      congr 1
      apply Fin.ext
      dsimp
      rw [show n - 1 + 1 = n by omega, Nat.mod_self, hi0]
    · refine ⟨i.1 - 1, List.mem_range.mpr (by omega), ?_⟩
      congr 1
      apply Fin.ext
      dsimp
      rw [show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]
  have htail_eq : c.tail.support = c.support.tail := by
    cases hc_c : c with
    | nil => exact absurd hc_c hne_nil
    | cons _ _ => simp [Walk.tail, Walk.drop, Walk.support_cons, Walk.support_copy]
  rw [htail_eq]
  exact (List.nodup_iff_count_eq_one.mp htail_nodup) (f i) hmem

/-- Extract a cyclic ordering `u : Fin (n - 1) → Fin n` of `V \ {v}` from a Hamiltonian cycle
of `G - v`. -/
private lemma exists_deleted_cycle {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsHypohamiltonian G) (v : Fin n) :
    ∃ u : Fin (n - 1) → Fin n,
      Function.Injective u ∧
      (∀ i, u i ≠ v) ∧
      (∀ w, w ≠ v → ∃ i, u i = w) ∧
      (∀ i : Fin (n - 1), G.Adj (u i) (u ⟨(i.1 + 1) % (n - 1), Nat.mod_lt _ (by have := h.1; omega)⟩)) := by
  have h4 := h.1
  obtain ⟨x, hxv, -⟩ := exists_ne_ne h4 v v
  obtain ⟨y, hyv, hyx⟩ := exists_ne_ne h4 v x
  have : Nontrivial ↥{w : Fin n | w ≠ v} :=
    ⟨⟨⟨x, hxv⟩, ⟨y, hyv⟩, fun heq => hyx (congrArg Subtype.val heq).symm⟩⟩
  obtain ⟨c, hc⟩ := (h.2.2 v).exists_isHamiltonianCycle (⟨x, hxv⟩ : ↥{w : Fin n | w ≠ v})
  have hcard : Fintype.card ↥{w : Fin n | w ≠ v} = n - 1 := by
    have heq : Fintype.card ↥{w : Fin n | w ≠ v} = Fintype.card {w : Fin n // ¬ w = v} := rfl
    rw [heq, Fintype.card_subtype_compl, Fintype.card_fin]
    simp
  have htail_eq : c.tail.support = c.support.tail := by
    cases c with
    | nil => exact absurd Walk.Nil.nil hc.isCycle.not_nil
    | cons _ _ => simp [Walk.tail, Walk.drop, Walk.support_cons, Walk.support_copy]
  have htail_nodup : c.support.tail.Nodup := hc.isCycle.support_nodup
  have hmem_all : ∀ w : ↥{z : Fin n | z ≠ v}, w ∈ c.support.tail := by
    intro w
    have hmem : w ∈ c.tail.support := hc.isHamiltonian_tail.mem_support w
    rwa [htail_eq] at hmem
  have htoF : c.support.tail.toFinset = Finset.univ := by
    ext w
    simp [hmem_all w]
  have htail_len : c.support.tail.length = n - 1 := by
    have h1 := List.toFinset_card_of_nodup htail_nodup
    rw [htoF, Finset.card_univ, hcard] at h1
    exact h1.symm
  have hclen : c.length = n - 1 := by
    have h1 := c.length_support
    have h2 : c.support.tail.length + 1 = c.support.length := by
      cases hs : c.support with
      | nil => exact absurd hs c.support_ne_nil
      | cons _ _ => simp
    omega
  let u : Fin (n - 1) → Fin n := fun i => (c.getVert i.1).1
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hget : c.getVert i.1 = c.getVert j.1 := Subtype.ext hij
    have hval := hc.isCycle.getVert_injOn' (show i.1 ≤ c.length - 1 by omega)
      (show j.1 ≤ c.length - 1 by omega) hget
    exact Fin.ext hval
  · intro i
    exact (c.getVert i.1).2
  · intro w hw
    obtain ⟨m, hm, hmle⟩ := Walk.mem_support_iff_exists_getVert.mp
      (hc.mem_support (⟨w, hw⟩ : ↥{z : Fin n | z ≠ v}))
    by_cases hml : m = c.length
    · refine ⟨⟨0, by omega⟩, ?_⟩
      subst hml
      have h0 : c.getVert 0 = c.getVert c.length := by
        rw [Walk.getVert_zero, Walk.getVert_length]
      exact congrArg Subtype.val (h0.trans hm)
    · refine ⟨⟨m, by omega⟩, congrArg Subtype.val hm⟩
  · intro i
    by_cases hi : i.1 + 1 < n - 1
    · have hmod : (i.1 + 1) % (n - 1) = i.1 + 1 := Nat.mod_eq_of_lt hi
      have hadj := induce_adj.1 (c.adj_getVert_succ (show i.1 < c.length by omega))
      simpa [u, hmod] using hadj
    · have hi_eq : i.1 + 1 = n - 1 := by omega
      have hmod : (i.1 + 1) % (n - 1) = 0 := by rw [hi_eq, Nat.mod_self]
      have hadj := induce_adj.1 (c.adj_getVert_succ (show i.1 < c.length by omega))
      have hwrap : c.getVert (i.1 + 1) = c.getVert 0 := by
        calc c.getVert (i.1 + 1) = c.getVert c.length := by rw [hi_eq, hclen]
          _ = ⟨x, hxv⟩ := Walk.getVert_length c
          _ = c.getVert 0 := (Walk.getVert_zero c).symm
      simpa [u, hmod, hwrap] using hadj

/-- Modular cancellation on `ℕ`: `(i + x) % m = (i + y) % m → x % m = y % m`. -/
private lemma mod_cancel_left {m : ℕ} (hm : 0 < m) (i x y : ℕ)
    (h : (i + x) % m = (i + y) % m) : x % m = y % m := by
  have h1 := congrArg (fun z => (z + (m - i % m)) % m) h
  have hsimp : ∀ w : ℕ, ((i + w) % m + (m - i % m)) % m = w % m := by
    intro w
    have hlt : i % m < m := Nat.mod_lt _ hm
    rw [Nat.mod_add_mod, show i + w + (m - i % m) =
      (i / m) * m + (i % m + (m - i % m)) + w by
        have := Nat.div_add_mod i m
        rw [mul_comm] at this
        omega]
    rw [show i % m + (m - i % m) = m by omega,
      show i / m * m + m + w = w + (i / m + 1) * m by ring,
      Nat.add_mul_mod_self_right]
  simpa [hsimp] using h1

/-- **Insertion obstruction**: no vertex `v` in a hypohamiltonian graph is adjacent to two
consecutive vertices of a Hamiltonian cycle of `G - v`. -/
lemma not_adj_consecutive_on_cycle {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsHypohamiltonian G) (v : Fin n)
    (u : Fin (n - 1) → Fin n) (hu_inj : Function.Injective u) (hu_ne : ∀ i, u i ≠ v)
    (hu_adj : ∀ i : Fin (n - 1),
      G.Adj (u i) (u ⟨(i.1 + 1) % (n - 1), Nat.mod_lt _ (by have := h.1; omega)⟩))
    (i : Fin (n - 1)) :
    ¬ (G.Adj v (u i) ∧
       G.Adj v (u ⟨(i.1 + 1) % (n - 1), Nat.mod_lt _ (by have := h.1; omega)⟩)) := by
  rintro ⟨h1, h2⟩
  have h4 := h.1
  have hm0 : 0 < n - 1 := by omega
  let f : Fin n → Fin n := fun t =>
    if t.1 = 0 then v
    else u ⟨(i.1 + t.1) % (n - 1), Nat.mod_lt _ hm0⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    dsimp [f] at hab
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · exact Fin.ext (by omega)
    · rw [if_pos ha, if_neg hb] at hab
      exact absurd hab.symm (hu_ne _)
    · rw [if_neg ha, if_pos hb] at hab
      exact absurd hab (hu_ne _)
    · rw [if_neg ha, if_neg hb] at hab
      have hmod : (i.1 + a.1) % (n - 1) = (i.1 + b.1) % (n - 1) := congrArg Fin.val (hu_inj hab)
      have h1' := mod_cancel_left hm0 i.1 a.1 b.1 hmod
      by_cases ha_eq : a.1 = n - 1 <;> by_cases hb_eq : b.1 = n - 1
      · exact Fin.ext (by omega)
      · rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h1'
        omega
      · rw [hb_eq, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h1'
        omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1'
        exact Fin.ext h1'
  have hfadj : ∀ t : Fin n, G.Adj (f t) (f ⟨(t.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro t
    by_cases ht0 : t.1 = 0
    · have hft : f t = v := if_pos ht0
      have hmod1 : (t.1 + 1) % n = 1 := by rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
      have hft1 : f ⟨(t.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ =
          u ⟨(i.1 + 1) % (n - 1), Nat.mod_lt _ hm0⟩ := by
        simp only [f, hmod1, show ¬ (1 : ℕ) = 0 by omega, ↓reduceIte]
      rw [hft, hft1]
      exact h2
    · by_cases htm : t.1 = n - 1
      · have hft : f t = u i := by
          dsimp [f]
          rw [if_neg ht0]
          congr 1
          apply Fin.ext
          dsimp
          rw [htm, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        have hmod0 : (t.1 + 1) % n = 0 := by
          rw [htm, show n - 1 + 1 = n by omega, Nat.mod_self]
        have hft1 : f ⟨(t.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ = v := by
          simp only [f, hmod0, ↓reduceIte]
        rw [hft, hft1]
        exact h1.symm
      · have hmod1 : (t.1 + 1) % n = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have hft : f t = u ⟨(i.1 + t.1) % (n - 1), Nat.mod_lt _ hm0⟩ := if_neg ht0
        have hft1 : f ⟨(t.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ =
            u ⟨((i.1 + t.1) % (n - 1) + 1) % (n - 1), Nat.mod_lt _ hm0⟩ := by
          simp only [f, hmod1, show ¬ (t.1 + 1 = 0) by omega, ↓reduceIte]
          congr 1
          apply Fin.ext
          dsimp
          rw [Nat.mod_add_mod, add_assoc]
        rw [hft, hft1]
        exact hu_adj ⟨(i.1 + t.1) % (n - 1), Nat.mod_lt _ hm0⟩
  exact h.2.1 (isHamiltonian_of_cyclic (by omega) f hfinj hfadj)

/-- **Cross-chord obstruction**: if `v` is adjacent to distinct `u i` and `u j` on a Hamiltonian
cycle of `G - v`, then `u (i + 1)` and `u (j + 1)` are non-adjacent. -/
lemma not_adj_succ_on_cycle {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsHypohamiltonian G) (v : Fin n)
    (u : Fin (n - 1) → Fin n) (hu_inj : Function.Injective u) (hu_ne : ∀ i, u i ≠ v)
    (hu_adj : ∀ i : Fin (n - 1),
      G.Adj (u i) (u ⟨(i.1 + 1) % (n - 1), Nat.mod_lt _ (by have := h.1; omega)⟩))
    (i j : Fin (n - 1)) (hij : i ≠ j)
    (hvi : G.Adj v (u i)) (hvj : G.Adj v (u j)) :
    ¬ G.Adj (u ⟨(i.1 + 1) % (n - 1), Nat.mod_lt _ (by have := h.1; omega)⟩)
            (u ⟨(j.1 + 1) % (n - 1), Nat.mod_lt _ (by have := h.1; omega)⟩) := by
  intro hcross
  have h4 := h.1
  have hm0 : 0 < n - 1 := by omega
  let u' : Fin (n - 1) → Fin n := fun t => u ⟨(i.1 + t.1) % (n - 1), Nat.mod_lt _ hm0⟩
  have hu'_inj : Function.Injective u' := by
    intro a b hab
    have hmod : (i.1 + a.1) % (n - 1) = (i.1 + b.1) % (n - 1) := congrArg Fin.val (hu_inj hab)
    have h1 := mod_cancel_left hm0 i.1 a.1 b.1 hmod
    rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at h1
    exact Fin.ext h1
  have hu'_ne : ∀ t, u' t ≠ v := fun t => hu_ne _
  have hu'_adj : ∀ t : Fin (n - 1),
      G.Adj (u' t) (u' ⟨(t.1 + 1) % (n - 1), Nat.mod_lt _ hm0⟩) := by
    intro t
    have hmod : ((i.1 + t.1) % (n - 1) + 1) % (n - 1) =
        (i.1 + (t.1 + 1) % (n - 1)) % (n - 1) := by
      rw [Nat.mod_add_mod, Nat.add_mod i.1 ((t.1 + 1) % (n - 1)), Nat.mod_mod,
        ← Nat.add_mod, add_assoc]
    have hfin : (⟨((i.1 + t.1) % (n - 1) + 1) % (n - 1), Nat.mod_lt _ hm0⟩ : Fin (n - 1)) =
        ⟨(i.1 + (t.1 + 1) % (n - 1)) % (n - 1), Nat.mod_lt _ hm0⟩ := Fin.ext hmod
    change G.Adj (u ⟨(i.1 + t.1) % (n - 1), Nat.mod_lt _ hm0⟩)
      (u ⟨(i.1 + (t.1 + 1) % (n - 1)) % (n - 1), Nat.mod_lt _ hm0⟩)
    rw [← hfin]
    exact hu_adj ⟨(i.1 + t.1) % (n - 1), Nat.mod_lt _ hm0⟩
  let k : Fin (n - 1) := ⟨(j.1 + (n - 1) - i.1) % (n - 1), Nat.mod_lt _ hm0⟩
  have hk_idx : (i.1 + k.1) % (n - 1) = j.1 := by
    dsimp [k]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [show i.1 + (j.1 + (n - 1) - i.1) = j.1 + (n - 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  have hu'0 : u' ⟨0, hm0⟩ = u i := by
    dsimp [u']
    congr 1
    exact Fin.ext (by simpa using Nat.mod_eq_of_lt i.2)
  have hu'k : u' k = u j := by
    dsimp [u']
    congr 1
    exact Fin.ext hk_idx
  have hv0 : G.Adj v (u' ⟨0, hm0⟩) := by rwa [hu'0]
  have hvk : G.Adj v (u' k) := by rwa [hu'k]
  have hk_ne0 : k.1 ≠ 0 := by
    intro h0
    apply hij
    apply Fin.ext
    have hEq := hk_idx
    rw [h0, add_zero, Nat.mod_eq_of_lt i.2] at hEq
    exact hEq
  have hk_ne1 : k.1 ≠ 1 := by
    intro h1
    apply not_adj_consecutive_on_cycle h v u' hu'_inj hu'_ne hu'_adj ⟨0, hm0⟩
    refine ⟨hv0, ?_⟩
    have heq : (⟨(0 + 1) % (n - 1), Nat.mod_lt _ hm0⟩ : Fin (n - 1)) = k := by
      apply Fin.ext
      dsimp
      rw [Nat.mod_eq_of_lt (by omega), h1]
    rw [heq]
    exact hvk
  have hk_nem1 : k.1 ≠ n - 1 - 1 := by
    intro hm1
    apply not_adj_consecutive_on_cycle h v u' hu'_inj hu'_ne hu'_adj k
    refine ⟨hvk, ?_⟩
    have heq : (⟨(k.1 + 1) % (n - 1), Nat.mod_lt _ hm0⟩ : Fin (n - 1)) = ⟨0, hm0⟩ := by
      apply Fin.ext
      dsimp
      rw [hm1, show n - 1 - 1 + 1 = n - 1 by omega, Nat.mod_self]
    rw [heq]
    exact hv0
  have hk_bounds : 2 ≤ k.1 ∧ k.1 + 1 < n - 1 := by omega
  have hu'1 : u' ⟨1, by omega⟩ = u ⟨(i.1 + 1) % (n - 1), Nat.mod_lt _ hm0⟩ := rfl
  have hu'k1 : u' ⟨k.1 + 1, hk_bounds.2⟩ = u ⟨(j.1 + 1) % (n - 1), Nat.mod_lt _ hm0⟩ := by
    dsimp [u']
    congr 1
    apply Fin.ext
    dsimp
    have : (i.1 + (k.1 + 1)) % (n - 1) = ((i.1 + k.1) % (n - 1) + 1) % (n - 1) := by
      rw [← add_assoc, Nat.mod_add_mod]
    rw [this, hk_idx]
  have hcross' : G.Adj (u' ⟨1, by omega⟩) (u' ⟨k.1 + 1, hk_bounds.2⟩) := by
    rwa [hu'1, hu'k1]
  -- Explicit Hamiltonian cycle of `G`:
  -- `0 ↦ v`, `1..k ↦ u'(k + 1 - t)`, `k+1..n-2 ↦ u'(t)`, `n-1 ↦ u'(0)`.
  let g : Fin n → Fin n := fun t =>
    if t.1 = 0 then v
    else if ht1 : t.1 ≤ k.1 then u' ⟨k.1 + 1 - t.1, by omega⟩
    else if ht2 : t.1 < n - 1 then u' ⟨t.1, ht2⟩
    else u' ⟨0, hm0⟩
  have hginj : Function.Injective g := by
    intro a b hab
    dsimp [g] at hab
    split_ifs at hab with ha0 hb0 ha1 hb1 ha2 hb2
    all_goals
      first
      | exact Fin.ext (by omega)
      | exact absurd hab (hu'_ne _)
      | exact absurd hab.symm (hu'_ne _)
      | (have hval := congrArg Fin.val (hu'_inj hab); dsimp at hval; exact Fin.ext (by omega))
  have hg_zero : g ⟨0, by omega⟩ = v := by simp [g]
  have hg_le : ∀ t : Fin n, 1 ≤ t.1 → t.1 ≤ k.1 →
      g t = u' ⟨k.1 + 1 - t.1, by omega⟩ := by
    intro t h1 h2
    dsimp [g]
    rw [if_neg (by omega), dif_pos h2]
  have hg_mid : ∀ t : Fin n, k.1 < t.1 → ∀ ht2 : t.1 < n - 1,
      g t = u' ⟨t.1, ht2⟩ := by
    intro t h1 h2
    dsimp [g]
    have hk2 := hk_bounds.1
    rw [if_neg (by omega), dif_neg (by omega), dif_pos h2]
  have hg_last : ∀ t : Fin n, t.1 = n - 1 → g t = u' ⟨0, hm0⟩ := by
    intro t ht
    dsimp [g]
    have hk2 := hk_bounds.2
    rw [if_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  have hgadj : ∀ t : Fin n, G.Adj (g t) (g ⟨(t.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro t
    by_cases ht0 : t.1 = 0
    · have ht_eq : t = ⟨0, by omega⟩ := Fin.ext ht0
      have hmod : (t.1 + 1) % n = 1 := by rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
      have hnext_eq : (⟨(t.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨1, by omega⟩ :=
        Fin.ext hmod
      rw [hnext_eq, ht_eq, hg_zero, hg_le ⟨1, by omega⟩ le_rfl (by dsimp; omega)]
      have hfin : (⟨k.1 + 1 - 1, by omega⟩ : Fin (n - 1)) = k := Fin.ext (Nat.add_sub_cancel k.1 1)
      rw [hfin]
      exact hvk
    · by_cases ht_lt_k : t.1 < k.1
      · have hmod : (t.1 + 1) % n = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have hnext_eq : (⟨(t.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨t.1 + 1, by omega⟩ :=
          Fin.ext hmod
        rw [hnext_eq, hg_le t (by omega) (by omega),
          hg_le ⟨t.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
        have hstep := hu'_adj ⟨k.1 - t.1, by omega⟩
        have hfin1 : (⟨(k.1 - t.1 + 1) % (n - 1), Nat.mod_lt _ hm0⟩ : Fin (n - 1)) =
            ⟨k.1 + 1 - t.1, by omega⟩ := by
          apply Fin.ext; dsimp
          rw [show k.1 - t.1 + 1 = k.1 + 1 - t.1 by omega, Nat.mod_eq_of_lt (by omega)]
        have hfin2 : (⟨k.1 + 1 - (t.1 + 1), by omega⟩ : Fin (n - 1)) =
            ⟨k.1 - t.1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin1] at hstep
        rw [hfin2]
        exact hstep.symm
      · by_cases ht_eq_k : t.1 = k.1
        · have hmod : (t.1 + 1) % n = k.1 + 1 := by rw [ht_eq_k]; exact Nat.mod_eq_of_lt (by omega)
          have hnext_eq : (⟨(t.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨k.1 + 1, by omega⟩ :=
            Fin.ext hmod
          rw [hnext_eq, hg_le t (by omega) (by omega),
            hg_mid ⟨k.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
          have hfin1 : (⟨k.1 + 1 - t.1, by omega⟩ : Fin (n - 1)) = ⟨1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfin1]
          exact hcross'
        · by_cases ht_lt_m1 : t.1 + 1 < n - 1
          · have hmod : (t.1 + 1) % n = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
            have hnext_eq : (⟨(t.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨t.1 + 1, by omega⟩ :=
              Fin.ext hmod
            rw [hnext_eq, hg_mid t (by omega) (by omega),
              hg_mid ⟨t.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
            have hstep := hu'_adj ⟨t.1, by omega⟩
            have hfin : (⟨(t.1 + 1) % (n - 1), Nat.mod_lt _ hm0⟩ : Fin (n - 1)) =
                ⟨t.1 + 1, ht_lt_m1⟩ := Fin.ext (by dsimp; exact Nat.mod_eq_of_lt ht_lt_m1)
            rw [hfin] at hstep
            exact hstep
          · by_cases ht_eq_m1 : t.1 + 1 = n - 1
            · have hmod : (t.1 + 1) % n = n - 1 := by rw [ht_eq_m1]; exact Nat.mod_eq_of_lt (by omega)
              rw [hg_mid t (by omega) (by omega), hg_last _ hmod]
              have hstep := hu'_adj ⟨t.1, by omega⟩
              have hfin : (⟨(t.1 + 1) % (n - 1), Nat.mod_lt _ hm0⟩ : Fin (n - 1)) = ⟨0, hm0⟩ := by
                apply Fin.ext; dsimp; rw [ht_eq_m1, Nat.mod_self]
              rw [hfin] at hstep
              exact hstep
            · have ht_eq_m : t.1 = n - 1 := by omega
              have hmod : (t.1 + 1) % n = 0 := by
                rw [ht_eq_m, show n - 1 + 1 = n by omega, Nat.mod_self]
              have hnext_eq : (⟨(t.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
                Fin.ext hmod
              rw [hg_last t ht_eq_m, hnext_eq, hg_zero]
              exact hv0.symm
  exact h.2.1 (isHamiltonian_of_cyclic (by omega) g hginj hgadj)

/-- **Independence bound**: every independent set `I` of a hypohamiltonian graph on `Fin n`
satisfies `2 * I.card ≤ n - 1`. -/
lemma indep_le_half {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsHypohamiltonian G) (I : Finset (Fin n))
    (hI : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) :
    2 * I.card ≤ n - 1 := by
  classical
  have h4 := h.1
  have hm0 : 0 < n - 1 := by omega
  have hex : ∃ w : Fin n, w ∉ I := by
    let v0 : Fin n := ⟨0, by omega⟩
    have hdeg := three_le_ncard_neighborSet h v0
    have hne : (G.neighborSet v0).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨v1, hv1⟩ := hne
    by_cases h0 : v0 ∈ I
    · exact ⟨v1, fun h1 => hI v0 h0 v1 h1 hv1⟩
    · exact ⟨v0, h0⟩
  obtain ⟨w, hw⟩ := hex
  obtain ⟨u, hu_inj, hu_ne, hu_surj, hu_adj⟩ := exists_deleted_cycle h w
  let A : Finset (Fin (n - 1)) := Finset.univ.filter (fun i => u i ∈ I)
  let succ : Fin (n - 1) → Fin (n - 1) := fun i => ⟨(i.1 + 1) % (n - 1), Nat.mod_lt _ hm0⟩
  have hsucc_inj : Function.Injective succ := by
    intro a b hab
    have hval : (a.1 + 1) % (n - 1) = (b.1 + 1) % (n - 1) := congrArg Fin.val hab
    by_cases ha : a.1 + 1 < n - 1 <;> by_cases hb : b.1 + 1 < n - 1
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
      exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt ha, show b.1 + 1 = n - 1 by omega, Nat.mod_self] at hval
      omega
    · rw [show a.1 + 1 = n - 1 by omega, Nat.mod_self, Nat.mod_eq_of_lt hb] at hval
      omega
    · exact Fin.ext (by omega)
  have hA_card : A.card = I.card := by
    have himg : A.image u = I := by
      ext x
      simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hx
        have hxw : x ≠ w := fun hEq => hw (hEq ▸ hx)
        obtain ⟨i, hi⟩ := hu_surj x hxw
        exact ⟨i, hi.symm ▸ hx, hi⟩
    rw [← himg, Finset.card_image_of_injective A hu_inj]
  let B : Finset (Fin (n - 1)) := A.image succ
  have hB_card : B.card = A.card := Finset.card_image_of_injective A hsucc_inj
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro j hjA hjB
    rcases Finset.mem_image.mp hjB with ⟨i, hiA, hij⟩
    have hui : u i ∈ I := (Finset.mem_filter.mp hiA).2
    have huj : u j ∈ I := (Finset.mem_filter.mp hjA).2
    have hadj : G.Adj (u i) (u j) := by
      rw [← hij]
      exact hu_adj i
    exact hI (u i) hui (u j) huj hadj
  have hle : (A ∪ B).card ≤ Fintype.card (Fin (n - 1)) := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hB_card, hA_card, Fintype.card_fin] at hle
  omega

/-- **Sharp degree upper bound**: every vertex `v` of a hypohamiltonian graph on `Fin n` satisfies
`2 * ((G.neighborSet v).ncard + 1) ≤ n - 1`. -/
lemma deg_add_one_le_half {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsHypohamiltonian G) (v : Fin n) :
    2 * ((G.neighborSet v).ncard + 1) ≤ n - 1 := by
  classical
  have h4 := h.1
  have hm0 : 0 < n - 1 := by omega
  obtain ⟨u, hu_inj, hu_ne, hu_surj, hu_adj⟩ := exists_deleted_cycle h v
  let succ : Fin (n - 1) → Fin (n - 1) := fun i => ⟨(i.1 + 1) % (n - 1), Nat.mod_lt _ hm0⟩
  have hsucc_inj : Function.Injective succ := by
    intro a b hab
    have hval : (a.1 + 1) % (n - 1) = (b.1 + 1) % (n - 1) := congrArg Fin.val hab
    by_cases ha : a.1 + 1 < n - 1 <;> by_cases hb : b.1 + 1 < n - 1
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
      exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt ha, show b.1 + 1 = n - 1 by omega, Nat.mod_self] at hval
      omega
    · rw [show a.1 + 1 = n - 1 by omega, Nat.mod_self, Nat.mod_eq_of_lt hb] at hval
      omega
    · exact Fin.ext (by omega)
  let S : Finset (Fin (n - 1)) := Finset.univ.filter (fun i => G.Adj v (u i))
  let I : Finset (Fin n) := insert v (S.image (u ∘ succ))
  have hv_not_mem : v ∉ S.image (u ∘ succ) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, -, hi⟩
    exact hu_ne (succ i) hi
  have hI_card : I.card = S.card + 1 := by
    rw [Finset.card_insert_of_notMem hv_not_mem,
      Finset.card_image_of_injective S (hu_inj.comp hsucc_inj)]
  have hS_card : S.card = (G.neighborSet v).ncard := by
    have himg : S.image u = G.neighborFinset v := by
      ext x
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_neighborFinset]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hx
        obtain ⟨i, hi⟩ := hu_surj x (G.ne_of_adj hx).symm
        exact ⟨i, hi.symm ▸ hx, hi⟩
    rw [← Finset.card_image_of_injective S hu_inj, himg,
      ← Set.ncard_coe_finset, coe_neighborFinset]
  have hI_indep : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
    intro a ha b hb hadj
    rcases Finset.mem_insert.mp ha with ha_eq | ha' <;>
      rcases Finset.mem_insert.mp hb with hb_eq | hb'
    · rw [ha_eq, hb_eq] at hadj
      exact G.ne_of_adj hadj rfl
    · rw [ha_eq] at hadj
      rcases Finset.mem_image.mp hb' with ⟨j, hj, hb_val⟩
      rw [← hb_val] at hadj
      have hvj : G.Adj v (u j) := (Finset.mem_filter.mp hj).2
      exact not_adj_consecutive_on_cycle h v u hu_inj hu_ne hu_adj j ⟨hvj, hadj⟩
    · rw [hb_eq] at hadj
      rcases Finset.mem_image.mp ha' with ⟨i, hi, ha_val⟩
      rw [← ha_val] at hadj
      have hvi : G.Adj v (u i) := (Finset.mem_filter.mp hi).2
      exact not_adj_consecutive_on_cycle h v u hu_inj hu_ne hu_adj i ⟨hvi, hadj.symm⟩
    · rcases Finset.mem_image.mp ha' with ⟨i, hi, ha_val⟩
      rcases Finset.mem_image.mp hb' with ⟨j, hj, hb_val⟩
      rw [← ha_val, ← hb_val] at hadj
      have hvi : G.Adj v (u i) := (Finset.mem_filter.mp hi).2
      have hvj : G.Adj v (u j) := (Finset.mem_filter.mp hj).2
      have hij : i ≠ j := by
        rintro rfl
        exact G.ne_of_adj hadj rfl
      exact not_adj_succ_on_cycle h v u hu_inj hu_ne hu_adj i j hij hvi hvj hadj
  have hbound := indep_le_half h I hI_indep
  omega

/-- **Degree-3 triangle obstruction**: in a hypohamiltonian graph, no vertex of degree `3` lies in
a triangle. -/
lemma no_triangle_of_deg_three {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsHypohamiltonian G) {a b c : Fin n}
    (hb3 : (G.neighborSet b).ncard = 3)
    (hab : G.Adj a b) (hbc : G.Adj b c) :
    ¬ G.Adj a c := by
  classical
  intro hac
  have h4 := h.1
  have hm0 : 0 < n - 1 := by omega
  obtain ⟨u, hu_inj, hu_ne, hu_surj, hu_adj⟩ := exists_deleted_cycle h a
  obtain ⟨i, hi⟩ := hu_surj b (G.ne_of_adj hab).symm
  let prev : Fin (n - 1) := ⟨(i.1 + (n - 1) - 1) % (n - 1), Nat.mod_lt _ hm0⟩
  let next : Fin (n - 1) := ⟨(i.1 + 1) % (n - 1), Nat.mod_lt _ hm0⟩
  have hprev_succ : (prev.1 + 1) % (n - 1) = i.1 := by
    dsimp [prev]
    rw [Nat.mod_add_mod, show i.1 + (n - 1) - 1 + 1 = i.1 + (n - 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  have hprev_adj : G.Adj b (u prev) := by
    have hstep := hu_adj prev
    have heq : (⟨(prev.1 + 1) % (n - 1), Nat.mod_lt _ hm0⟩ : Fin (n - 1)) = i := Fin.ext hprev_succ
    rw [heq, hi] at hstep
    exact hstep.symm
  have hnext_adj : G.Adj b (u next) := by
    have hstep := hu_adj i
    rw [hi] at hstep
    exact hstep
  have hne_ap : a ≠ u prev := (hu_ne prev).symm
  have hne_an : a ≠ u next := (hu_ne next).symm
  have hne_pn : u prev ≠ u next := by
    intro hEq
    have hval : (i.1 + (n - 1) - 1) % (n - 1) = (i.1 + 1) % (n - 1) := congrArg Fin.val (hu_inj hEq)
    by_cases hi0 : i.1 = 0
    · rw [hi0, show 0 + (n - 1) - 1 = n - 1 - 1 by omega, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · by_cases him1 : i.1 + 1 = n - 1
      · rw [show i.1 + (n - 1) - 1 = (i.1 - 1) + (n - 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), him1, Nat.mod_self] at hval
        omega
      · rw [show i.1 + (n - 1) - 1 = (i.1 - 1) + (n - 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
        omega
  let T : Finset (Fin n) := {a, u prev, u next}
  have hT_sub : T ⊆ G.neighborFinset b := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_neighborFinset]
    rcases hx with rfl | rfl | rfl
    · exact hab.symm
    · exact hprev_adj
    · exact hnext_adj
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne_pn]
    simp [hne_ap, hne_an]
  have hN_card : (G.neighborFinset b).card = 3 := by
    rw [← Set.ncard_coe_finset, coe_neighborFinset]
    exact hb3
  have hT_eq : T = G.neighborFinset b :=
    Finset.eq_of_subset_of_card_le hT_sub (by omega)
  have hc_mem : c ∈ T := by
    rw [hT_eq, mem_neighborFinset]
    exact hbc
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at hc_mem
  rcases hc_mem with rfl | rfl | rfl
  · exact G.ne_of_adj hac rfl
  · apply not_adj_consecutive_on_cycle h a u hu_inj hu_ne hu_adj prev
    refine ⟨hac, ?_⟩
    have heq : (⟨(prev.1 + 1) % (n - 1), Nat.mod_lt _ hm0⟩ : Fin (n - 1)) = i := Fin.ext hprev_succ
    rw [heq, hi]
    exact hab
  · apply not_adj_consecutive_on_cycle h a u hu_inj hu_ne hu_adj i
    refine ⟨hi.symm ▸ hab, hac⟩

/-- Any cubic (`3`-regular) finite graph on `Fin n` has even order `n`. -/
lemma even_of_cubic {n : ℕ} {G : SimpleGraph (Fin n)}
    (hcubic : ∀ v : Fin n, (G.neighborSet v).ncard = 3) :
    Even n := by
  classical
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin n, G.degree v = 3 := by
    intro v
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
    exact hcubic v
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have heven : Even (n * 3) := ⟨G.edgeFinset.card, by omega⟩
  rw [Nat.even_iff] at heven ⊢
  omega

/-- Every hypohamiltonian graph on `Fin n` satisfies `10 ≤ n`. -/
lemma ten_le_order {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsHypohamiltonian G) :
    10 ≤ n := by
  have h4 := h.1
  let v0 : Fin n := ⟨0, by omega⟩
  have h3 := three_le_ncard_neighborSet h v0
  have hup := deg_add_one_le_half h v0
  have h9 : 9 ≤ n := by omega
  by_contra hlt
  have hn9 : n = 9 := by omega
  have hcubic : ∀ v : Fin n, (G.neighborSet v).ncard = 3 := by
    intro v
    have hlo := three_le_ncard_neighborSet h v
    have hhi := deg_add_one_le_half h v
    omega
  have hev := even_of_cubic hcubic
  rw [hn9] at hev
  exact absurd hev (by decide)

/-- `H1`: No cubic, even-order, triangle-free, 3-connected planar hypohamiltonian graph has
order `10 ≤ n < 34`. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n < 34 → Even n →
    ¬ ∃ G : SimpleGraph (Fin n), IsPlanar G ∧ IsHypohamiltonian G ∧
      (∀ v : Fin n, (G.neighborSet v).ncard = 3) ∧
      (∀ a b c : Fin n, G.Adj a b → G.Adj b c → ¬ G.Adj a c) ∧
      (∀ I : Finset (Fin n), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → 2 * I.card ≤ n - 1) ∧
      (∀ u w : Fin n, (G.induce {x | x ≠ u ∧ x ≠ w}).Connected)

/-- `H2`: No non-cubic (`∃ v, 4 ≤ deg(v)`, hence `11 ≤ n < 34`), 3-connected planar
hypohamiltonian graph satisfies the sharp degree, independence, and degree-3 triangle bounds. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 ≤ n → n < 34 →
    ¬ ∃ G : SimpleGraph (Fin n), IsPlanar G ∧ IsHypohamiltonian G ∧
      (∃ v : Fin n, 4 ≤ (G.neighborSet v).ncard) ∧
      (∀ v : Fin n, 3 ≤ (G.neighborSet v).ncard) ∧
      (∀ v : Fin n, 2 * ((G.neighborSet v).ncard + 1) ≤ n - 1) ∧
      (∀ I : Finset (Fin n), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → 2 * I.card ≤ n - 1) ∧
      (∀ a b c : Fin n, (G.neighborSet b).ncard = 3 → G.Adj a b → G.Adj b c → ¬ G.Adj a c) ∧
      (∀ u w : Fin n, (G.induce {x | x ≠ u ∧ x ≠ w}).Connected)

theorem main : H1 → H2 → OMA.R_arxiv_2610_21210_R1.H2 := by
  intro h1 h2 n hn ⟨G, hpl, hhyp, hdeg, hconn⟩
  have h10 : 10 ≤ n := ten_le_order hhyp
  have hup : ∀ v : Fin n, 2 * ((G.neighborSet v).ncard + 1) ≤ n - 1 :=
    deg_add_one_le_half hhyp
  have hind : ∀ I : Finset (Fin n), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → 2 * I.card ≤ n - 1 :=
    indep_le_half hhyp
  have htri : ∀ a b c : Fin n, (G.neighborSet b).ncard = 3 →
      G.Adj a b → G.Adj b c → ¬ G.Adj a c :=
    fun _ _ _ hb3 hab hbc => no_triangle_of_deg_three hhyp hb3 hab hbc
  by_cases hcubic : ∀ v : Fin n, (G.neighborSet v).ncard = 3
  · exact h1 n h10 hn (even_of_cubic hcubic)
      ⟨G, hpl, hhyp, hcubic, fun a b c hab hbc => htri a b c (hcubic b) hab hbc, hind, hconn⟩
  · push Not at hcubic
    obtain ⟨v0, hv0⟩ := hcubic
    have hv4 : 4 ≤ (G.neighborSet v0).ncard := by
      have := hdeg v0
      omega
    have h11 : 11 ≤ n := by
      have := hup v0
      omega
    exact h2 n h11 hn ⟨G, hpl, hhyp, ⟨v0, hv4⟩, hdeg, hup, hind, htri, hconn⟩

end OMA.R_arxiv_2610_21210_R1_H2_R1
