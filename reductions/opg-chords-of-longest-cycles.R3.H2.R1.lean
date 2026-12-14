import OMAReductions.R_opg_chords_of_longest_cycles_R3

/-!
# Structural reduction of `opg-chords-of-longest-cycles.R3.H2`

For a `3`-connected finite simple graph `G` with minimum degree at least `4` (`∀ v, 4 ≤ G.degree v`)
and a chordless longest cycle `c`, we prove five unconditional structural results:

1. **Connected off-cycle elimination (including Hamiltonian cycles)**: the off-cycle induced
   subgraph `H = G[V \ V(c)]` is nonempty and disconnected (otherwise rerouting around a cycle edge
   through `H` yields a strictly longer cycle).
2. **Three-attachment lower bound and no consecutive attachments**: every connected component `K`
   of `H` attaches to at least `3` pairwise non-consecutive vertices on `c` (and every isolated
   off-cycle vertex attaches to at least `4` pairwise non-consecutive vertices on `c`).
3. **Short-alternating `(K₁, K₂, K₁, K₂)` obstruction**: for any two distinct components `K₁ ≠ K₂`
   of `H` attaching at `i`, `i + d₁ + d₂` (for `K₁`) and `i + d₁`, `i + d₁ + d₂ + d₃` (for `K₂`)
   with `1 ≤ d₁, d₂, d₃` and `d₁ + d₂ + d₃ < c.length`, we must have `4 ≤ d₁ + d₃` (else rerouting
   through disjoint paths in `K₁` and `K₂` yields a strictly longer cycle).
4. **Complete elimination of `c.length ≤ 9`**: combining (1)–(3) forces `10 ≤ c.length` (and hence
   `12 ≤ Fintype.card V`, rising to `14 ≤ Fintype.card V` when every off-cycle component has size
   at least `2`).
5. **Structural off-cycle split**: splits the surviving `10 ≤ c.length`, disconnected-off-cycle
   core into:
   * `H1`: `G[V \ V(c)]` contains at least one isolated vertex (which attaches to at least `4`
     vertices of `c`), with `10 ≤ c.length` and `12 ≤ Fintype.card V`.
   * `H2`: every vertex outside `c` has a neighbour outside `c` (every off-cycle component has size
     at least `2`), with `10 ≤ c.length` and `14 ≤ Fintype.card V`.
-/

namespace OMA.R_opg_chords_of_longest_cycles_R3_H2_R1

open OMA.S_opg_chords_of_longest_cycles
open OMA.R_opg_chords_of_longest_cycles_R3
open SimpleGraph

/-! ### Part 1: Walk indexing, cycle criterion, and cyclic arc builder -/

private lemma walk_getElem_support {V : Type} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (i : ℕ) (hi : i < w.support.length),
      w.support[i]'hi = w.getVert i
  | _, _, .nil, 0, _ => rfl
  | _, _, .nil, _ + 1, hi => by simp at hi
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .cons _ w', i + 1, hi => by
      simp only [Walk.support_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
      exact walk_getElem_support w' i (by simpa [Walk.support_cons] using hi)

private lemma isCycle_of_three_le_length_of_tail_nodup {V : Type} {G : SimpleGraph V} {u : V}
    (w : G.Walk u u) (hlen : 3 ≤ w.length) (hnodup : w.support.tail.Nodup) :
    w.IsCycle := by
  have hne_nil : w ≠ Walk.nil := by
    intro h; rw [h, Walk.length_nil] at hlen; omega
  have hsup_len : w.support.length = w.length + 1 := w.length_support
  have htail_len : w.support.tail.length = w.length := by
    cases hs : w.support with
    | nil => exact absurd hs w.support_ne_nil
    | cons _ _ =>
      rw [hs, List.length_cons] at hsup_len
      simp; omega
  have hget_tail : ∀ (i : ℕ) (hi : i < w.length),
      w.support.tail[i]'(by omega) = w.getVert (i + 1) := by
    intro i hi
    rw [List.getElem_tail, walk_getElem_support w (i + 1) (by omega)]
  have hgv_inj : ∀ i j : ℕ, 1 ≤ i → i ≤ w.length → 1 ≤ j → j ≤ w.length →
      w.getVert i = w.getVert j → i = j := by
    intro i j hi1 hi2 hj1 hj2 hij
    have hi' : i - 1 < w.support.tail.length := by omega
    have hj' : j - 1 < w.support.tail.length := by omega
    have heq : (fun k : Fin w.support.tail.length => w.support.tail[k.1]'k.2) ⟨i - 1, hi'⟩ =
        (fun k : Fin w.support.tail.length => w.support.tail[k.1]'k.2) ⟨j - 1, hj'⟩ := by
      dsimp
      rw [hget_tail (i - 1) (by omega), hget_tail (j - 1) (by omega),
        show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega]
      exact hij
    have hidx : (⟨i - 1, hi'⟩ : Fin w.support.tail.length) = ⟨j - 1, hj'⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup) heq
    have hval : i - 1 = j - 1 := congrArg Fin.val hidx
    omega
  have hgv0 : w.getVert 0 = w.getVert w.length := by
    rw [Walk.getVert_zero, Walk.getVert_length]
  have hedges_map : w.edges =
      (List.range w.length).map (fun i => s(w.getVert i, w.getVert (i + 1))) := by
    rw [Walk.edges_eq_zipWith_support]
    apply List.ext_getElem
    · simp [hsup_len, htail_len]
    · intro i hi1 hi2
      have hi_lt : i < w.length := by simpa using hi2
      simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
      rw [walk_getElem_support w i (by omega), hget_tail i hi_lt]
  have hedges_nodup : w.edges.Nodup := by
    rw [hedges_map, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    rw [List.mem_range] at ha hb
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨_, h2⟩ | ⟨h1, h2⟩
    · have := hgv_inj (a + 1) (b + 1) (by omega) (by omega) (by omega) (by omega) h2
      omega
    · by_cases ha0 : a = 0
      · subst ha0
        rw [hgv0] at h1
        have hb1 := hgv_inj w.length (b + 1) (by omega) le_rfl (by omega) (by omega) h1
        by_cases hb0 : b = 0
        · omega
        · have h1b := hgv_inj 1 b (by omega) (by omega) (by omega) (by omega) h2
          omega
      · by_cases hb0 : b = 0
        · subst hb0
          rw [hgv0] at h2
          have ha1 := hgv_inj (a + 1) w.length (by omega) (by omega) (by omega) le_rfl h2
          have h1a := hgv_inj a 1 (by omega) (by omega) (by omega) (by omega) h1
          omega
        · have h1' := hgv_inj a (b + 1) (by omega) (by omega) (by omega) (by omega) h1
          have h2' := hgv_inj (a + 1) b (by omega) (by omega) (by omega) (by omega) h2
          omega
  exact ⟨⟨⟨hedges_nodup⟩, hne_nil⟩, hnodup⟩

/-- Cyclic vertex indexing on a cycle `c` of length `L`. -/
private def cycVert {V : Type} {G : SimpleGraph V} {u : V} (c : G.Walk u u) (k : ℕ) : V :=
  c.getVert (k % c.length)

private lemma cycVert_adj_succ {V : Type} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (k : ℕ) :
    G.Adj (cycVert c k) (cycVert c (k + 1)) := by
  have hL : 3 ≤ c.length := hc.three_le_length
  have hlt : k % c.length < c.length := Nat.mod_lt k (by omega)
  have hadj := c.adj_getVert_succ hlt
  by_cases hwrap : k % c.length + 1 < c.length
  · have hmod : (k + 1) % c.length = k % c.length + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < c.length by omega), Nat.mod_eq_of_lt hwrap]
    simpa [cycVert, hmod] using hadj
  · have heq : k % c.length + 1 = c.length := by omega
    have hmod : (k + 1) % c.length = 0 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < c.length by omega), heq, Nat.mod_self]
    have hget : c.getVert (k % c.length + 1) = c.getVert 0 := by
      rw [heq, Walk.getVert_length, Walk.getVert_zero]
    rw [cycVert, cycVert, hmod, ← hget]
    exact hadj

private lemma cycVert_mem_support {V : Type} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (k : ℕ) :
    cycVert c k ∈ c.support := by
  have hL : 3 ≤ c.length := hc.three_le_length
  exact Walk.getVert_mem_support c (k % c.length)

private lemma cycVert_inj_mod {V : Type} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) {i j : ℕ} (h : cycVert c i = cycVert c j) :
    i % c.length = j % c.length := by
  have hL : 3 ≤ c.length := hc.three_le_length
  have hi : i % c.length < c.length := Nat.mod_lt i (by omega)
  have hj : j % c.length < c.length := Nat.mod_lt j (by omega)
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  have hsup_len : c.support.length = c.length + 1 := c.length_support
  have htail_len : c.support.tail.length = c.length := by
    cases hs : c.support with
    | nil => exact absurd hs c.support_ne_nil
    | cons _ _ =>
      rw [hs, List.length_cons] at hsup_len
      simp; omega
  have hget_tail : ∀ (m : ℕ) (hm : m < c.length),
      c.support.tail[m]'(by omega) = c.getVert (m + 1) := by
    intro m hm
    rw [List.getElem_tail, walk_getElem_support c (m + 1) (by omega)]
  have hgv_inj : ∀ a b : ℕ, 1 ≤ a → a ≤ c.length → 1 ≤ b → b ≤ c.length →
      c.getVert a = c.getVert b → a = b := by
    intro a b ha1 ha2 hb1 hb2 hab
    have ha' : a - 1 < c.support.tail.length := by omega
    have hb' : b - 1 < c.support.tail.length := by omega
    have heq : (fun k : Fin c.support.tail.length => c.support.tail[k.1]'k.2) ⟨a - 1, ha'⟩ =
        (fun k : Fin c.support.tail.length => c.support.tail[k.1]'k.2) ⟨b - 1, hb'⟩ := by
      dsimp
      rw [hget_tail (a - 1) (by omega), hget_tail (b - 1) (by omega),
        show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega]
      exact hab
    have hidx : (⟨a - 1, ha'⟩ : Fin c.support.tail.length) = ⟨b - 1, hb'⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup) heq
    have hval : a - 1 = b - 1 := congrArg Fin.val hidx
    omega
  have h0 : c.getVert 0 = c.getVert c.length := by
    rw [Walk.getVert_zero, Walk.getVert_length]
  dsimp [cycVert] at h
  by_cases hi0 : i % c.length = 0 <;> by_cases hj0 : j % c.length = 0
  · omega
  · rw [hi0, h0] at h
    have := hgv_inj c.length (j % c.length) (by omega) le_rfl (by omega) (by omega) h
    omega
  · rw [hj0, h0] at h
    have := hgv_inj (i % c.length) c.length (by omega) (by omega) (by omega) le_rfl h
    omega
  · exact hgv_inj (i % c.length) (j % c.length) (by omega) (by omega) (by omega) (by omega) h

/-- Forward arc walk along cycle `c` starting at `cycVert c start` of length `len`. -/
private def cycArcWalk {V : Type} {G : SimpleGraph V} {u : V}
    (c : G.Walk u u) (hc : c.IsCycle) (start : ℕ) :
    (len : ℕ) → G.Walk (cycVert c start) (cycVert c (start + len))
  | 0 => Walk.nil
  | len + 1 =>
      (cycArcWalk c hc start len).concat
        (by simpa [add_assoc] using cycVert_adj_succ hc (start + len))

private lemma cycArcWalk_length {V : Type} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (start len : ℕ) :
    (cycArcWalk c hc start len).length = len := by
  induction len with
  | zero => rfl
  | succ len ih => simp [cycArcWalk, ih]

private lemma cycArcWalk_support {V : Type} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (start len : ℕ) :
    (cycArcWalk c hc start len).support = (List.range (len + 1)).map (fun k => cycVert c (start + k)) := by
  induction len with
  | zero => simp [cycArcWalk]
  | succ len ih =>
    simp [cycArcWalk, Walk.support_concat, ih, List.range_succ, List.map_append]

private lemma cycArcWalk_nodup {V : Type} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (start len : ℕ) (hlen : len < c.length) :
    (cycArcWalk c hc start len).support.Nodup := by
  rw [cycArcWalk_support hc start len, List.nodup_map_iff_inj_on List.nodup_range]
  intro a ha b hb hab
  rw [List.mem_range] at ha hb
  have hmod := cycVert_inj_mod hc hab
  have hL : 0 < c.length := by have := hc.three_le_length; omega
  have h1 := congrArg (fun x => (x + (c.length - start % c.length)) % c.length) hmod
  have hsimp : ∀ t : ℕ, ((start + t) % c.length + (c.length - start % c.length)) % c.length =
      t % c.length := by
    intro t
    have hlt : start % c.length < c.length := Nat.mod_lt start hL
    rw [Nat.mod_add_mod, show start + t + (c.length - start % c.length) =
      (start / c.length) * c.length + (start % c.length + (c.length - start % c.length)) + t by
        have := Nat.div_add_mod start c.length
        rw [mul_comm] at this
        omega]
    rw [show start % c.length + (c.length - start % c.length) = c.length by omega,
      show start / c.length * c.length + c.length + t = t + (start / c.length + 1) * c.length by ring,
      Nat.add_mul_mod_self_right]
  rw [hsimp a, hsimp b, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  exact h1

private lemma hasChord_of_neighbors_mem_support {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) (c : G.Walk u u) (hc : c.IsCycle)
    (v : V) (hv : v ∈ c.support) (hsub : ∀ w, G.Adj v w → w ∈ c.support) (hdeg : 3 ≤ G.degree v) :
    HasChord c := by
  classical
  have hL : 3 ≤ c.length := hc.three_le_length
  have hex : ∃ i : ℕ, i < c.length ∧ c.getVert i = v := by
    obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hv
    rw [walk_getElem_support c k hk] at hkv
    have hsup : c.support.length = c.length + 1 := c.length_support
    by_cases hlt : k < c.length
    · exact ⟨k, hlt, hkv⟩
    · have hk_eq : k = c.length := by omega
      refine ⟨0, by omega, ?_⟩
      rw [Walk.getVert_zero, ← Walk.getVert_length c, ← hk_eq, hkv]
  obtain ⟨i, hi, rfl⟩ := hex
  let p_prev : V := cycVert c (i + c.length - 1)
  let p_next : V := cycVert c (i + 1)
  have hcard : (G.neighborFinset (c.getVert i)).card ≥ 3 := by
    rw [card_neighborFinset_eq_degree]; exact hdeg
  have hnot_sub : ¬ (G.neighborFinset (c.getVert i) ⊆ ({p_prev, p_next} : Finset V)) := by
    intro hle
    have h1 := Finset.card_le_card hle
    have h2 : ({p_prev, p_next} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨w, hw_mem, hw_not⟩ := hnot_sub
  have hvw : G.Adj (c.getVert i) w := (mem_neighborFinset G (c.getVert i) w).mp hw_mem
  have hw_sup : w ∈ c.support := hsub w hvw
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
  have hnot_edge : s(c.getVert i, w) ∉ c.edges := by
    intro hmem_e
    have hedges_map : c.edges =
        (List.range c.length).map (fun k => s(cycVert c k, cycVert c (k + 1))) := by
      rw [Walk.edges_eq_zipWith_support]
      have hsup_len : c.support.length = c.length + 1 := c.length_support
      have htail_len : c.support.tail.length = c.length := by
        cases hs : c.support with
        | nil => exact absurd hs c.support_ne_nil
        | cons _ _ => rw [hs, List.length_cons] at hsup_len; simp; omega
      apply List.ext_getElem
      · simp [hsup_len, htail_len]
      · intro k hk1 hk2
        have hk : k < c.length := by simpa using hk2
        simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
        rw [walk_getElem_support c k (by omega), List.getElem_tail,
          walk_getElem_support c (k + 1) (by omega), cycVert, Nat.mod_eq_of_lt hk, cycVert]
        by_cases hwrap : k + 1 < c.length
        · rw [Nat.mod_eq_of_lt hwrap]
        · have heq : k + 1 = c.length := by omega
          rw [heq, Nat.mod_self, Walk.getVert_length, Walk.getVert_zero]
    rw [hedges_map, List.mem_map] at hmem_e
    rcases hmem_e with ⟨k, hk, heq⟩
    rw [List.mem_range] at hk
    have hvi : c.getVert i = cycVert c i := by simp [cycVert, Nat.mod_eq_of_lt hi]
    rw [hvi, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hki := cycVert_inj_mod hc h1
      rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hi] at hki
      subst hki
      exact hw_not.2 h2.symm
    · have hk1 := cycVert_inj_mod hc h2
      rw [Nat.mod_eq_of_lt hi] at hk1
      have hk_prev : k = (i + c.length - 1) % c.length := by
        by_cases hwrap : k + 1 < c.length
        · rw [Nat.mod_eq_of_lt hwrap] at hk1
          have : i + c.length - 1 = k + c.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        · have hkeq : k + 1 = c.length := by omega
          rw [hkeq, Nat.mod_self] at hk1
          have hi0 : i = 0 := hk1.symm
          rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      have hw_eq : w = p_prev := by
        rw [← h1, cycVert, hk_prev]
        simp [p_prev, cycVert]
      exact hw_not.1 hw_eq
  exact ⟨c.getVert i, w, hvw, hv, hw_sup, hnot_edge⟩

private lemma mod_cancel_left (L i x y : ℕ) (hL : 0 < L) (h : (i + x) % L = (i + y) % L) :
    x % L = y % L := by
  have h1 := congrArg (fun z => (z + (L - i % L)) % L) h
  have hsimp : ∀ w : ℕ, ((i + w) % L + (L - i % L)) % L = w % L := by
    intro w
    have hlt : i % L < L := Nat.mod_lt i hL
    rw [Nat.mod_add_mod, show i + w + (L - i % L) =
      (i / L) * L + (i % L + (L - i % L)) + w by
        have := Nat.div_add_mod i L; rw [mul_comm] at this; omega]
    rw [show i % L + (L - i % L) = L by omega,
      show i / L * L + L + w = w + (i / L + 1) * L by ring,
      Nat.add_mul_mod_self_right]
  simpa [hsimp] using h1

/-! ### Part 2: Connected off-cycle elimination, attachments, and short-alternating obstruction -/

/-- Rerouting lemma: if a simple off-cycle path connects two vertices adjacent to consecutive
vertices on `c`, then `c` is not a longest cycle. -/
private lemma not_detour_consecutive {V : Type} [Fintype V] (G : SimpleGraph V)
    {u : V} (c : G.Walk u u) (hlong : IsLongestCycle c) (i : ℕ)
    {x y : ↥{v : V | v ∉ c.support}} (hreach : (G.induce {v : V | v ∉ c.support}).Reachable x y)
    (hx : G.Adj (cycVert c i) x.1) (hy : G.Adj (cycVert c (i + 1)) y.1) : False := by
  classical
  have hL : 3 ≤ c.length := hlong.1.three_le_length
  obtain ⟨w⟩ := hreach
  let p := w.toPath
  let lift : G.induce {v : V | v ∉ c.support} →g G := ⟨Subtype.val, fun h => h⟩
  let pG : G.Walk x.1 y.1 := p.1.map lift
  have hpG_nodup : pG.support.Nodup := by
    rw [Walk.support_map]
    exact p.2.support_nodup.map Subtype.val_injective
  have hpG_out : ∀ z ∈ pG.support, z ∉ c.support := by
    intro z hz
    rw [Walk.support_map, List.mem_map] at hz
    rcases hz with ⟨z', _, rfl⟩
    exact z'.2
  let arc : G.Walk (cycVert c (i + 1)) (cycVert c i) :=
    (cycArcWalk c hlong.1 (i + 1) (c.length - 1)).copy rfl (by
      dsimp [cycVert]
      rw [show i + 1 + (c.length - 1) = i + c.length by omega, Nat.add_mod_right])
  let c' : G.Walk (cycVert c i) (cycVert c i) :=
    Walk.cons hx (pG.append (Walk.cons hy.symm arc))
  have hc'_len : c'.length = c.length + 1 + pG.length := by
    have harc_len : arc.length = c.length - 1 := by
      dsimp [arc]; rw [Walk.length_copy, cycArcWalk_length]
    simp only [c', Walk.length_cons, Walk.length_append, harc_len]
    omega
  have hc'_tail : c'.support.tail = pG.support ++ arc.support := by
    simp [c', Walk.support_cons, Walk.support_append]
  have harc_nodup : arc.support.Nodup := by
    dsimp [arc]; rw [Walk.support_copy]
    exact cycArcWalk_nodup hlong.1 (i + 1) (c.length - 1) (by omega)
  have harc_in : ∀ z ∈ arc.support, z ∈ c.support := by
    intro z hz
    dsimp [arc] at hz
    rw [Walk.support_copy, cycArcWalk_support hlong.1, List.mem_map] at hz
    rcases hz with ⟨k, _, rfl⟩
    exact cycVert_mem_support hlong.1 _
  have hc'_nodup : c'.support.tail.Nodup := by
    rw [hc'_tail]
    exact List.nodup_append.mpr ⟨hpG_nodup, harc_nodup, fun z1 hz1 z2 hz2 heq =>
      hpG_out z1 hz1 (heq ▸ harc_in z2 hz2)⟩
  have hc'_cyc : c'.IsCycle :=
    isCycle_of_three_le_length_of_tail_nodup c' (by omega) hc'_nodup
  have hle := hlong.2 _ c' hc'_cyc
  omega

/-- If `G` is `3`-connected with `∀ v, 4 ≤ G.degree v` and `c` is a chordless longest cycle,
then `V \ V(c)` is nonempty and `G[V \ V(c)]` is disconnected. -/
lemma disconnected_off_cycle_of_chordless {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg4 : ∀ v : V, 4 ≤ G.degree v)
    {u : V} (c : G.Walk u u) (hlong : IsLongestCycle c) (hno : ¬ HasChord c) :
    (∃ v : V, v ∉ c.support) ∧ ¬ (G.induce {v : V | v ∉ c.support}).Connected := by
  classical
  have hex_out : ∀ k : ℕ, ∃ z : ↥{v : V | v ∉ c.support}, G.Adj (cycVert c k) z.1 := by
    intro k
    have hmem : cycVert c k ∈ c.support := cycVert_mem_support hlong.1 k
    by_contra hall
    push Not at hall
    apply hno
    refine hasChord_of_neighbors_mem_support G u c hlong.1 (cycVert c k) hmem ?_
      (by have := hdeg4 (cycVert c k); omega)
    intro w hw
    by_contra hw_out
    exact hall ⟨w, hw_out⟩ hw
  obtain ⟨z0, hz0⟩ := hex_out 0
  obtain ⟨z1, hz1⟩ := hex_out 1
  refine ⟨⟨z0.1, z0.2⟩, fun hHconn => ?_⟩
  exact not_detour_consecutive G c hlong 0 (hHconn.preconnected z0 z1) hz0 hz1

/-- The set of cyclic indices `i : Fin c.length` to which the connected component of `a` in
`G[V \ V(c)]` attaches. -/
private noncomputable def attachSet {V : Type} [Fintype V] (G : SimpleGraph V) {u : V}
    (c : G.Walk u u) (a : ↥{v : V | v ∉ c.support}) : Finset (Fin c.length) := by
  classical
  exact Finset.univ.filter fun i : Fin c.length =>
    ∃ x : ↥{v : V | v ∉ c.support},
      (G.induce {v : V | v ∉ c.support}).Reachable a x ∧ G.Adj (cycVert c i.1) x.1

/-- Under `3`-connectivity, when `G[V \ V(c)]` is disconnected, every off-cycle component
attaches to at least `3` distinct vertices of `c`. -/
lemma three_le_card_attach {V : Type} [Fintype V] (G : SimpleGraph V)
    (hconn : IsKConnected G 3) {u : V} (c : G.Walk u u) (hc : c.IsCycle)
    (hdisc : ¬ (G.induce {v : V | v ∉ c.support}).Connected)
    (a : ↥{v : V | v ∉ c.support}) :
    3 ≤ (attachSet G c a).card := by
  classical
  have hL : 3 ≤ c.length := hc.three_le_length
  have hex_b : ∃ b : ↥{v : V | v ∉ c.support},
      ¬ (G.induce {v : V | v ∉ c.support}).Reachable a b := by
    by_contra hall
    push Not at hall
    have : Nonempty ↥{v : V | v ∉ c.support} := ⟨a⟩
    apply hdisc
    exact ⟨fun x y => (hall x).symm.trans (hall y)⟩
  obtain ⟨b, hnotab⟩ := hex_b
  by_contra hlt
  let S : Finset V := (attachSet G c a).image (fun i : Fin c.length => cycVert c i.1)
  have hScard : S.card < 3 := (Finset.card_image_le).trans_lt (by omega)
  have hGS := hconn.2 S hScard
  have haS : a.1 ∉ S := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    exact a.2 (hi ▸ cycVert_mem_support hc i.1)
  have hbS : b.1 ∉ S := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    exact b.2 (hi ▸ cycVert_mem_support hc i.1)
  obtain ⟨w⟩ := hGS.preconnected ⟨a.1, haS⟩ ⟨b.1, hbS⟩
  have hreach_stay : ∀ (x y : ↥(↑S : Set V)ᶜ) (p : (G.induce (↑S : Set V)ᶜ).Walk x y),
      (hx : x.1 ∉ c.support) → (G.induce {v : V | v ∉ c.support}).Reachable a ⟨x.1, hx⟩ →
      ∃ (hy : y.1 ∉ c.support), (G.induce {v : V | v ∉ c.support}).Reachable a ⟨y.1, hy⟩ := by
    intro x y p
    induction p with
    | nil => intro hx hax; exact ⟨hx, hax⟩
    | @cons x z y hxz p ih =>
      intro hx hax
      have hz_out : z.1 ∉ c.support := by
        intro hz_in
        obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hz_in
        rw [walk_getElem_support c k hk] at hkv
        have hsup : c.support.length = c.length + 1 := c.length_support
        let idx : Fin c.length := ⟨k % c.length, Nat.mod_lt k (by omega)⟩
        have hz_eq : cycVert c idx.1 = z.1 := by
          dsimp [cycVert, idx]
          rw [Nat.mod_mod]
          by_cases hklt : k < c.length
          · rw [Nat.mod_eq_of_lt hklt]; exact hkv
          · have hkeq : k = c.length := by omega
            rw [hkeq, Nat.mod_self, Walk.getVert_zero, ← Walk.getVert_length c, ← hkeq, hkv]
        have hidx_mem : idx ∈ attachSet G c a := by
          simp only [attachSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨x.1, hx⟩, hax, hz_eq.symm ▸ hxz.symm⟩
        exact z.2 (Finset.mem_image.mpr ⟨idx, hidx_mem, hz_eq⟩)
      have hstep : (G.induce {v : V | v ∉ c.support}).Adj ⟨x.1, hx⟩ ⟨z.1, hz_out⟩ := hxz
      exact ih hz_out (hax.trans hstep.reachable)
  obtain ⟨_, hab⟩ := hreach_stay ⟨a.1, haS⟩ ⟨b.1, hbS⟩ w a.2 (Reachable.refl a)
  exact hnotab hab

/-- No off-cycle component can attach to two consecutive vertices of `c`. -/
lemma not_consecutive_attach {V : Type} [Fintype V] (G : SimpleGraph V)
    {u : V} (c : G.Walk u u) (hlong : IsLongestCycle c)
    (a : ↥{v : V | v ∉ c.support}) (i : Fin c.length) :
    ¬ (i ∈ attachSet G c a ∧
      (⟨(i.1 + 1) % c.length, Nat.mod_lt _ (by have := hlong.1.three_le_length; omega)⟩ : Fin c.length)
        ∈ attachSet G c a) := by
  classical
  rintro ⟨h1, h2⟩
  simp only [attachSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  rcases h1 with ⟨x, hax, hix⟩
  rcases h2 with ⟨y, hay, hiy⟩
  have hiy' : G.Adj (cycVert c (i.1 + 1)) y.1 := by
    simpa [cycVert, Nat.mod_mod] using hiy
  exact not_detour_consecutive G c hlong i.1 (hax.symm.trans hay) hix hiy'

/-- **Short-alternating `(K₁, K₂, K₁, K₂)` obstruction**: if two distinct off-cycle components
`a` and `b` attach at `i`, `i + d₁ + d₂` (for `a`) and `i + d₁`, `i + d₁ + d₂ + d₃` (for `b`)
with `1 ≤ d₁, d₂, d₃` and `d₁ + d₂ + d₃ < c.length`, then `4 ≤ d₁ + d₃`. -/
lemma not_alternating_short {V : Type} [Fintype V] (G : SimpleGraph V)
    {u : V} (c : G.Walk u u) (hlong : IsLongestCycle c)
    (a b : ↥{v : V | v ∉ c.support})
    (hdisj : ¬ (G.induce {v : V | v ∉ c.support}).Reachable a b)
    (i d1 d2 d3 : ℕ) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hd3 : 1 ≤ d3)
    (hsum : d1 + d2 + d3 < c.length) (hshort : d1 + d3 ≤ 3)
    (ha0 : ∃ x : ↥{v : V | v ∉ c.support},
      (G.induce {v : V | v ∉ c.support}).Reachable a x ∧ G.Adj (cycVert c i) x.1)
    (hb1 : ∃ y : ↥{v : V | v ∉ c.support},
      (G.induce {v : V | v ∉ c.support}).Reachable b y ∧ G.Adj (cycVert c (i + d1)) y.1)
    (ha2 : ∃ x' : ↥{v : V | v ∉ c.support},
      (G.induce {v : V | v ∉ c.support}).Reachable a x' ∧ G.Adj (cycVert c (i + d1 + d2)) x'.1)
    (hb3 : ∃ y' : ↥{v : V | v ∉ c.support},
      (G.induce {v : V | v ∉ c.support}).Reachable b y' ∧
        G.Adj (cycVert c (i + d1 + d2 + d3)) y'.1) : False := by
  classical
  have hL : 3 ≤ c.length := hlong.1.three_le_length
  rcases ha0 with ⟨x1, hax1, h_i_x1⟩
  rcases ha2 with ⟨x2, hax2, h_i2_x2⟩
  rcases hb1 with ⟨y1, hby1, h_i1_y1⟩
  rcases hb3 with ⟨y2, hby2, h_i3_y2⟩
  obtain ⟨w1⟩ := hax1.symm.trans hax2
  obtain ⟨w2⟩ := hby1.symm.trans hby2
  let q1 := w1.toPath
  let q2 := w2.toPath
  let lift : G.induce {v : V | v ∉ c.support} →g G := ⟨Subtype.val, fun h => h⟩
  let q1G : G.Walk x1.1 x2.1 := q1.1.map lift
  let q2G : G.Walk y1.1 y2.1 := q2.1.map lift
  have hq1_nodup : q1G.support.Nodup := by
    rw [Walk.support_map]; exact q1.2.support_nodup.map Subtype.val_injective
  have hq2_nodup : q2G.support.Nodup := by
    rw [Walk.support_map]; exact q2.2.support_nodup.map Subtype.val_injective
  have hq1_out : ∀ v ∈ q1G.support, v ∉ c.support := by
    intro v hv; rw [Walk.support_map, List.mem_map] at hv
    rcases hv with ⟨v', _, rfl⟩; exact v'.2
  have hq2_out : ∀ v ∈ q2G.support, v ∉ c.support := by
    intro v hv; rw [Walk.support_map, List.mem_map] at hv
    rcases hv with ⟨v', _, rfl⟩; exact v'.2
  have hq12_disj : ∀ v1 ∈ q1G.support, ∀ v2 ∈ q2G.support, v1 ≠ v2 := by
    intro v1 hv1 v2 hv2 heq
    rw [Walk.support_map, List.mem_map] at hv1 hv2
    rcases hv1 with ⟨z1, hz1, rfl⟩
    rcases hv2 with ⟨z2, hz2, h2eq⟩
    have hz_eq : z1 = z2 := Subtype.ext (heq.trans h2eq.symm)
    subst hz_eq
    have h1 : (G.induce {v : V | v ∉ c.support}).Reachable a z1 :=
      hax1.trans (q1.1.takeUntil z1 hz1).reachable
    have h2 : (G.induce {v : V | v ∉ c.support}).Reachable b z1 :=
      hby1.trans (q2.1.takeUntil z1 hz2).reachable
    exact hdisj (h1.trans h2.symm)
  -- Mid reverse arc from `i + d1 + d2` back to `i + d1` (length `d2`).
  let midArc : G.Walk (cycVert c (i + d1 + d2)) (cycVert c (i + d1)) :=
    (cycArcWalk c hlong.1 (i + d1) d2).reverse
  -- Forward outer arc from `i + d1 + d2 + d3` to `i` (length `c.length - (d1 + d2 + d3)`).
  let outArc : G.Walk (cycVert c (i + d1 + d2 + d3)) (cycVert c i) :=
    (cycArcWalk c hlong.1 (i + d1 + d2 + d3) (c.length - (d1 + d2 + d3))).copy rfl (by
      dsimp [cycVert]
      rw [show i + d1 + d2 + d3 + (c.length - (d1 + d2 + d3)) = i + c.length by omega,
        Nat.add_mod_right])
  -- Assemble closed walk `c'` from `cycVert c i` to `cycVert c i`:
  -- `i -> x1 --q1G--> x2 -> (i+d1+d2) --midArc--> (i+d1) -> y1 --q2G--> y2 -> (i+d1+d2+d3) --outArc--> i`
  let tail2 : G.Walk y1.1 (cycVert c i) := q2G.append (Walk.cons h_i3_y2.symm outArc)
  let tail1 : G.Walk (cycVert c (i + d1 + d2)) (cycVert c i) :=
    midArc.append (Walk.cons h_i1_y1 tail2)
  let c' : G.Walk (cycVert c i) (cycVert c i) :=
    Walk.cons h_i_x1 (q1G.append (Walk.cons h_i2_x2.symm tail1))
  have hmid_sup : midArc.support = (cycArcWalk c hlong.1 (i + d1) d2).support.reverse :=
    Walk.support_reverse _
  have hmid_nodup : midArc.support.Nodup := by
    rw [hmid_sup, List.nodup_reverse]
    exact cycArcWalk_nodup hlong.1 (i + d1) d2 (by omega)
  have hout_nodup : outArc.support.Nodup := by
    dsimp [outArc]; rw [Walk.support_copy]
    exact cycArcWalk_nodup hlong.1 (i + d1 + d2 + d3) (c.length - (d1 + d2 + d3)) (by omega)
  have hmid_in : ∀ v ∈ midArc.support, v ∈ c.support := by
    intro v hv
    rw [hmid_sup, List.mem_reverse, cycArcWalk_support hlong.1, List.mem_map] at hv
    rcases hv with ⟨t, _, rfl⟩
    exact cycVert_mem_support hlong.1 _
  have hout_in : ∀ v ∈ outArc.support, v ∈ c.support := by
    intro v hv
    dsimp [outArc] at hv
    rw [Walk.support_copy, cycArcWalk_support hlong.1, List.mem_map] at hv
    rcases hv with ⟨t, _, rfl⟩
    exact cycVert_mem_support hlong.1 _
  have hmid_out_disj : ∀ v1 ∈ midArc.support, ∀ v2 ∈ outArc.support, v1 ≠ v2 := by
    intro v1 hv1 v2 hv2 heq
    rw [hmid_sup, List.mem_reverse, cycArcWalk_support hlong.1, List.mem_map] at hv1
    dsimp [outArc] at hv2
    rw [Walk.support_copy, cycArcWalk_support hlong.1, List.mem_map] at hv2
    rcases hv1 with ⟨t1, ht1, rfl⟩
    rcases hv2 with ⟨t2, ht2, h2eq⟩
    rw [List.mem_range] at ht1 ht2
    have hmod := cycVert_inj_mod hlong.1 (heq.trans h2eq.symm)
    have hcan := mod_cancel_left c.length i (d1 + t1) (d1 + d2 + d3 + t2) (by omega)
      (by simpa [add_assoc] using hmod)
    by_cases hwrap : d1 + d2 + d3 + t2 = c.length
    · rw [hwrap, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hcan; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcan; omega
  have hc'_tail : c'.support.tail = q1G.support ++ (midArc.support ++ (q2G.support ++ outArc.support)) := by
    have ht2 : tail2.support = q2G.support ++ outArc.support := by
      simp [tail2, Walk.support_append, Walk.support_cons]
    have ht1 : tail1.support = midArc.support ++ (q2G.support ++ outArc.support) := by
      simp [tail1, Walk.support_append, Walk.support_cons, ht2]
    simp [c', Walk.support_cons, Walk.support_append, ht1]
  have hq2_out_nodup : (q2G.support ++ outArc.support).Nodup :=
    List.nodup_append.mpr ⟨hq2_nodup, hout_nodup, fun v1 hv1 v2 hv2 heq =>
      hq2_out v1 hv1 (heq ▸ hout_in v2 hv2)⟩
  have hmid_rest_nodup : (midArc.support ++ (q2G.support ++ outArc.support)).Nodup := by
    refine List.nodup_append.mpr ⟨hmid_nodup, hq2_out_nodup, ?_⟩
    intro v1 hv1 v2 hv2 heq
    rw [List.mem_append] at hv2
    rcases hv2 with hv2q | hv2o
    · exact hq2_out v2 hv2q (heq ▸ hmid_in v1 hv1)
    · exact hmid_out_disj v1 hv1 v2 hv2o heq
  have hc'_nodup : c'.support.tail.Nodup := by
    rw [hc'_tail]
    refine List.nodup_append.mpr ⟨hq1_nodup, hmid_rest_nodup, ?_⟩
    intro v1 hv1 v2 hv2 heq
    simp only [List.mem_append] at hv2
    rcases hv2 with hv2m | hv2q | hv2o
    · exact hq1_out v1 hv1 (heq ▸ hmid_in v2 hv2m)
    · exact hq12_disj v1 hv1 v2 hv2q heq
    · exact hq1_out v1 hv1 (heq ▸ hout_in v2 hv2o)
  have hc'_len : c'.length = c.length + 4 - (d1 + d3) + q1G.length + q2G.length := by
    have hlen_mid : midArc.length = d2 := by
      dsimp [midArc]; rw [Walk.length_reverse, cycArcWalk_length]
    have hlen_out : outArc.length = c.length - (d1 + d2 + d3) := by
      dsimp [outArc]; rw [Walk.length_copy, cycArcWalk_length]
    simp only [c', tail1, tail2, Walk.length_cons, Walk.length_append, hlen_mid, hlen_out]
    omega
  have hc'_cyc : c'.IsCycle :=
    isCycle_of_three_le_length_of_tail_nodup c' (by omega) hc'_nodup
  have hle := hlong.2 _ c' hc'_cyc
  omega

/-! ### Part 3: Complete elimination of `c.length ≤ 9` and vertex-count lower bounds -/

/-- For any chordless longest cycle `c` in a `3`-connected graph with `∀ v, 4 ≤ G.degree v`,
we must have `10 ≤ c.length`. -/
lemma ten_le_length_of_chordless {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : IsKConnected G 3) (hdeg4 : ∀ v : V, 4 ≤ G.degree v)
    {u : V} (c : G.Walk u u) (hlong : IsLongestCycle c) (hno : ¬ HasChord c) :
    10 ≤ c.length := by
  classical
  have hL3 : 3 ≤ c.length := hlong.1.three_le_length
  obtain ⟨⟨v0, hv0⟩, hdisc⟩ := disconnected_off_cycle_of_chordless G hdeg4 c hlong hno
  let a : ↥{v : V | v ∉ c.support} := ⟨v0, hv0⟩
  -- First, `6 ≤ c.length` since every component has `≥ 3` pairwise non-consecutive attachments.
  have hA_card : 3 ≤ (attachSet G c a).card :=
    three_le_card_attach G hconn c hlong.1 hdisc a
  let succL : Fin c.length → Fin c.length :=
    fun i => ⟨(i.1 + 1) % c.length, Nat.mod_lt _ (by omega)⟩
  have hsucc_inj : Function.Injective succL := by
    intro x y hxy
    have hval : (x.1 + 1) % c.length = (y.1 + 1) % c.length := congrArg Fin.val hxy
    by_cases hx : x.1 + 1 < c.length <;> by_cases hy : y.1 + 1 < c.length
    · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hval; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt hx, show y.1 + 1 = c.length by omega, Nat.mod_self] at hval; omega
    · rw [show x.1 + 1 = c.length by omega, Nat.mod_self, Nat.mod_eq_of_lt hy] at hval; omega
    · exact Fin.ext (by omega)
  have hdisj_A : Disjoint (attachSet G c a) ((attachSet G c a).image succL) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rcases Finset.mem_image.mp hj2 with ⟨i, hi, rfl⟩
    exact not_consecutive_attach G c hlong a i ⟨hi, hj1⟩
  have hL6 : 6 ≤ c.length := by
    have hle := Finset.card_le_univ (attachSet G c a ∪ (attachSet G c a).image succL)
    rw [Finset.card_union_of_disjoint hdisj_A,
      Finset.card_image_of_injective _ hsucc_inj, Fintype.card_fin] at hle
    omega
  -- Every vertex on `c` has an off-cycle neighbour.
  have hex_out : ∀ k : ℕ, ∃ z : ↥{v : V | v ∉ c.support}, G.Adj (cycVert c k) z.1 := by
    intro k
    have hmem : cycVert c k ∈ c.support := cycVert_mem_support hlong.1 k
    by_contra hall
    push Not at hall
    apply hno
    refine hasChord_of_neighbors_mem_support G u c hlong.1 (cycVert c k) hmem ?_
      (by have := hdeg4 (cycVert c k); omega)
    intro w hw
    by_contra hw_out
    exact hall ⟨w, hw_out⟩ hw
  let mkI (k : ℕ) : Fin c.length := ⟨k % c.length, Nat.mod_lt _ (by omega)⟩
  have hmkI_mem : ∀ (x : ↥{v : V | v ∉ c.support}) (k : ℕ),
      mkI k ∈ attachSet G c x ↔ ∃ y : ↥{v : V | v ∉ c.support},
        (G.induce {v : V | v ∉ c.support}).Reachable x y ∧ G.Adj (cycVert c k) y.1 := by
    intro x k
    simp [attachSet, mkI, cycVert]
  have hno_consec : ∀ (x : ↥{v : V | v ∉ c.support}) (k : ℕ),
      mkI k ∈ attachSet G c x → mkI (k + 1) ∉ attachSet G c x := by
    intro x k hk1 hk2
    have hmod : ((mkI k).1 + 1) % c.length = (k + 1) % c.length := by
      dsimp [mkI]; rw [Nat.mod_add_mod]
    have heq : (⟨((mkI k).1 + 1) % c.length, Nat.mod_lt _ (by omega)⟩ : Fin c.length) =
        mkI (k + 1) := Fin.ext hmod
    exact not_consecutive_attach G c hlong x (mkI k) ⟨hk1, heq ▸ hk2⟩
  -- Key Gap-of-2 lemma: if `c.length ≤ 9`, NO off-cycle component can have a gap of 2!
  by_contra hlt10
  have hLle9 : c.length ≤ 9 := by omega
  have hno_gap2 : ∀ (x : ↥{v : V | v ∉ c.support}) (i0 : ℕ),
      mkI i0 ∈ attachSet G c x → mkI (i0 + 2) ∈ attachSet G c x → False := by
    intro x i0 hx0 hx2
    obtain ⟨y, hy1⟩ := hex_out (i0 + 1)
    have hy1_mem : mkI (i0 + 1) ∈ attachSet G c y :=
      (hmkI_mem y (i0 + 1)).mpr ⟨y, Reachable.refl y, hy1⟩
    have hdisj_xy : ¬ (G.induce {v : V | v ∉ c.support}).Reachable x y := by
      intro hreach
      exact hno_consec x i0 hx0 ((hmkI_mem x (i0 + 1)).mpr ⟨y, hreach, hy1⟩)
    have hY_card : 3 ≤ (attachSet G c y).card :=
      three_le_card_attach G hconn c hlong.1 hdisc y
    -- Show every element of `attachSet G c y` lies in `{mkI (i0 + 1), mkI (i0 + 5), mkI (i0 + 6)}`
    -- (and for `c.length ≤ 8`, even in `{mkI (i0 + 1), mkI (i0 + 5)}`!).
    have hforb : ∀ r : ℕ, r < c.length → mkI (i0 + r) ∈ attachSet G c y →
        r = 1 ∨ (5 ≤ r ∧ r + 3 ≤ c.length) := by
      intro r hr hmem
      by_cases hr1 : r = 1
      · exact Or.inl hr1
      · by_cases hr0 : r = 0
        · subst hr0
          have hwrap : mkI (i0 + 0 + 1) = mkI (i0 + 1) := by simp
          exact absurd (hwrap ▸ hy1_mem) (hno_consec y (i0 + 0) hmem)
        · by_cases hr2 : r = 2
          · subst hr2
            exact absurd hmem (hno_consec y (i0 + 1) hy1_mem)
          · by_cases hr34 : r = 3 ∨ r = 4
            · -- Short alternating `(i0, i0+1, i0+2, i0+r)` with `d1 = 1, d2 = 1, d3 = r - 2 ≤ 2`.
              have hd3_pos : 1 ≤ r - 2 := by omega
              have hd3_le : 1 + (r - 2) ≤ 3 := by omega
              have hsum : 1 + 1 + (r - 2) < c.length := by omega
              exact absurd (not_alternating_short G c hlong x y hdisj_xy i0 1 1 (r - 2)
                le_rfl le_rfl hd3_pos hsum hd3_le
                ((hmkI_mem x i0).mp hx0)
                ((hmkI_mem y (i0 + 1)).mp hy1_mem)
                (by simpa [add_assoc] using (hmkI_mem x (i0 + 2)).mp hx2)
                (by
                  have heq : i0 + 1 + 1 + (r - 2) = i0 + r := by omega
                  rw [heq]; exact (hmkI_mem y (i0 + r)).mp hmem)) id
            · by_cases hhigh : c.length - 2 ≤ r
              · -- Short alternating `(i0 + r, i0 + L, i0 + L + 1, i0 + L + 2)` with
                -- `d1 = L - r ∈ {1, 2}`, `d2 = 1`, `d3 = 1`!
                have hd1_pos : 1 ≤ c.length - r := by omega
                have hsum : (c.length - r) + 1 + 1 < c.length := by omega
                have hshort : (c.length - r) + 1 ≤ 3 := by omega
                have hmod_L : ∀ t : ℕ, cycVert c (i0 + r + (c.length - r) + t) = cycVert c (i0 + t) := by
                  intro t
                  dsimp [cycVert]
                  rw [show i0 + r + (c.length - r) + t = (i0 + t) + c.length by omega,
                    Nat.add_mod_right]
                have hy_start := (hmkI_mem y (i0 + r)).mp hmem
                have hx_mid : ∃ z : ↥{v : V | v ∉ c.support},
                    (G.induce {v : V | v ∉ c.support}).Reachable x z ∧
                    G.Adj (cycVert c (i0 + r + (c.length - r))) z.1 := by
                  have h := (hmkI_mem x i0).mp hx0
                  simpa [show i0 + r + (c.length - r) = i0 + c.length by omega,
                    cycVert, Nat.add_mod_right] using h
                have hy_mid : ∃ z : ↥{v : V | v ∉ c.support},
                    (G.induce {v : V | v ∉ c.support}).Reachable y z ∧
                    G.Adj (cycVert c (i0 + r + (c.length - r) + 1)) z.1 := by
                  rw [hmod_L 1]; exact (hmkI_mem y (i0 + 1)).mp hy1_mem
                have hx_end : ∃ z : ↥{v : V | v ∉ c.support},
                    (G.induce {v : V | v ∉ c.support}).Reachable x z ∧
                    G.Adj (cycVert c (i0 + r + (c.length - r) + 1 + 1)) z.1 := by
                  rw [show i0 + r + (c.length - r) + 1 + 1 = i0 + r + (c.length - r) + 2 by omega,
                    hmod_L 2]
                  exact (hmkI_mem x (i0 + 2)).mp hx2
                exact absurd (not_alternating_short G c hlong y x (fun h => hdisj_xy h.symm)
                  (i0 + r) (c.length - r) 1 1 hd1_pos le_rfl le_rfl hsum hshort
                  hy_start hx_mid hy_mid hx_end) id
              · right; omega
    -- Any element `z ∈ attachSet G c y` can be written as `mkI (i0 + r)` with `r < c.length`.
    have hsub : attachSet G c y ⊆ {mkI (i0 + 1), mkI (i0 + 5), mkI (i0 + 6)} := by
      intro z hz
      let r : ℕ := (z.1 + c.length - i0 % c.length) % c.length
      have hr : r < c.length := Nat.mod_lt _ (by omega)
      have hz_eq : mkI (i0 + r) = z := by
        apply Fin.ext
        dsimp [mkI, r]
        have hlt_i0 : i0 % c.length < c.length := Nat.mod_lt i0 (by omega)
        have hmul : (i0 / c.length + 1) * c.length = i0 / c.length * c.length + c.length := by ring
        have hdiv : c.length * (i0 / c.length) + i0 % c.length = i0 := Nat.div_add_mod i0 c.length
        rw [Nat.add_mod_mod, show i0 + (z.1 + c.length - i0 % c.length) =
          z.1 + (i0 / c.length + 1) * c.length by rw [mul_comm] at hdiv; omega]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt z.2]
      have hres := hforb r hr (hz_eq.symm ▸ hz)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hres with hr1 | ⟨h5, h3⟩
      · left; rw [← hz_eq, hr1]
      · have hr56 : r = 5 ∨ r = 6 := by omega
        rcases hr56 with hr5 | hr6
        · right; left; rw [← hz_eq, hr5]
        · right; right; rw [← hz_eq, hr6]
    -- Since `i0 + 5` and `i0 + 6` are consecutive, `attachSet G c y` cannot contain both!
    have hnot56 : ¬ (mkI (i0 + 5) ∈ attachSet G c y ∧ mkI (i0 + 6) ∈ attachSet G c y) :=
      fun ⟨h5, h6⟩ => hno_consec y (i0 + 5) h5 h6
    have hle2 : (attachSet G c y).card ≤ 2 := by
      by_cases h5 : mkI (i0 + 5) ∈ attachSet G c y
      · have h6 : mkI (i0 + 6) ∉ attachSet G c y := fun h6 => hnot56 ⟨h5, h6⟩
        have hsub2 : attachSet G c y ⊆ {mkI (i0 + 1), mkI (i0 + 5)} := by
          intro z hz
          have hm := hsub hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hz h6
        exact (Finset.card_le_card hsub2).trans Finset.card_le_two
      · have hsub2 : attachSet G c y ⊆ {mkI (i0 + 1), mkI (i0 + 6)} := by
          intro z hz
          have hm := hsub hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hz h5
          · exact Or.inr rfl
        exact (Finset.card_le_card hsub2).trans Finset.card_le_two
    omega
  -- Now since NO off-cycle component has a gap of 2 (nor a gap of 1), `3 * (attachSet G c a).card ≤ c.length`!
  let succ2L : Fin c.length → Fin c.length :=
    fun i => ⟨(i.1 + 2) % c.length, Nat.mod_lt _ (by omega)⟩
  have hsucc2_inj : Function.Injective succ2L := by
    intro x y hxy
    have hval : (x.1 + 2) % c.length = (y.1 + 2) % c.length := congrArg Fin.val hxy
    have hcan := mod_cancel_left c.length 2 x.1 y.1 (by omega) (by simpa [add_comm] using hval)
    rw [Nat.mod_eq_of_lt x.2, Nat.mod_eq_of_lt y.2] at hcan
    exact Fin.ext hcan
  have hdisj02 : Disjoint (attachSet G c a) ((attachSet G c a).image succ2L) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rcases Finset.mem_image.mp hj2 with ⟨i, hi, rfl⟩
    have hi0 : mkI i.1 ∈ attachSet G c a := by simpa [mkI, Nat.mod_eq_of_lt i.2] using hi
    have hi2 : mkI (i.1 + 2) ∈ attachSet G c a := hj1
    exact hno_gap2 a i.1 hi0 hi2
  have hdisj12 : Disjoint ((attachSet G c a).image succL) ((attachSet G c a).image succ2L) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rcases Finset.mem_image.mp hj1 with ⟨i1, hi1, rfl⟩
    rcases Finset.mem_image.mp hj2 with ⟨i2, hi2, heq⟩
    have hval : (i2.1 + 2) % c.length = (i1.1 + 1) % c.length := congrArg Fin.val heq
    have h1 : (i2.1 + 1) % c.length = i1.1 % c.length :=
      mod_cancel_left c.length 1 (i2.1 + 1) i1.1 (by omega) (by
        rw [show 1 + (i2.1 + 1) = i2.1 + 2 by omega, show 1 + i1.1 = i1.1 + 1 by omega]; exact hval)
    have h2 : mkI (i2.1 + 1) = i1 := Fin.ext (by dsimp [mkI]; rw [h1, Nat.mod_eq_of_lt i1.2])
    have hi2' : mkI i2.1 ∈ attachSet G c a := by simpa [mkI, Nat.mod_eq_of_lt i2.2] using hi2
    exact hno_consec a i2.1 hi2' (h2 ▸ hi1)
  have hL9 : 9 ≤ c.length := by
    have hle := Finset.card_le_univ
      (attachSet G c a ∪ (attachSet G c a).image succL ∪ (attachSet G c a).image succ2L)
    have hdisj_u : Disjoint (attachSet G c a ∪ (attachSet G c a).image succL)
        ((attachSet G c a).image succ2L) :=
      Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩
    rw [Finset.card_union_of_disjoint hdisj_u, Finset.card_union_of_disjoint hdisj_A,
      Finset.card_image_of_injective _ hsucc_inj, Finset.card_image_of_injective _ hsucc2_inj,
      Fintype.card_fin] at hle
    omega
  -- Thus `c.length = 9` and `attachSet G c a = {i0, i0 + 3, i0 + 6}`!
  have hL9_eq : c.length = 9 := by omega
  obtain ⟨j0, hj0⟩ := Finset.card_pos.mp (show 0 < (attachSet G c a).card by omega)
  let i0 : ℕ := j0.1
  have ha0 : mkI i0 ∈ attachSet G c a := by simpa [mkI, i0, Nat.mod_eq_of_lt j0.2] using hj0
  have ha_sub : attachSet G c a ⊆ {mkI i0, mkI (i0 + 3), mkI (i0 + 6)} := by
    intro z hz
    let r : ℕ := (z.1 + c.length - i0 % c.length) % c.length
    have hr : r < 9 := by rw [← hL9_eq]; exact Nat.mod_lt _ (by omega)
    have hz_eq : mkI (i0 + r) = z := by
      apply Fin.ext
      dsimp [mkI, r]
      have hlt_i0 : i0 % c.length < c.length := Nat.mod_lt i0 (by omega)
      have hmul : (i0 / c.length + 1) * c.length = i0 / c.length * c.length + c.length := by ring
      have hdiv : c.length * (i0 / c.length) + i0 % c.length = i0 := Nat.div_add_mod i0 c.length
      rw [Nat.add_mod_mod, show i0 + (z.1 + c.length - i0 % c.length) =
        z.1 + (i0 / c.length + 1) * c.length by rw [mul_comm] at hdiv; omega]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt z.2]
    have hmem_r : mkI (i0 + r) ∈ attachSet G c a := hz_eq.symm ▸ hz
    have hne1 : r ≠ 1 := fun h => hno_consec a i0 ha0 (h ▸ hmem_r)
    have hne2 : r ≠ 2 := fun h => hno_gap2 a i0 ha0 (h ▸ hmem_r)
    have hne8 : r ≠ 8 := by
      intro h
      have h9 : mkI (i0 + 8 + 1) = mkI i0 := by
        apply Fin.ext; dsimp [mkI]; rw [show i0 + 8 + 1 = i0 + c.length by omega, Nat.add_mod_right]
      exact hno_consec a (i0 + 8) (h ▸ hmem_r) (h9 ▸ ha0)
    have hne7 : r ≠ 7 := by
      intro h
      have h9 : mkI (i0 + 7 + 2) = mkI i0 := by
        apply Fin.ext; dsimp [mkI]; rw [show i0 + 7 + 2 = i0 + c.length by omega, Nat.add_mod_right]
      exact hno_gap2 a (i0 + 7) (h ▸ hmem_r) (h9 ▸ ha0)
    have hne45 : ¬ (r = 4 ∨ r = 5) := by
      -- If `r = 4` or `r = 5`, then since `3, 4, 5, 6` have pairwise gaps ≤ 2, `attachSet G c a`
      -- can have at most `1` element in `{3, 4, 5, 6}` -> total card ≤ 2!
      intro hr45
      have hsub2 : attachSet G c a ⊆ {mkI i0, mkI (i0 + r)} := by
        intro w hw
        let s : ℕ := (w.1 + c.length - i0 % c.length) % c.length
        have hs : s < 9 := by rw [← hL9_eq]; exact Nat.mod_lt _ (by omega)
        have hw_eq : mkI (i0 + s) = w := by
          apply Fin.ext
          dsimp [mkI, s]
          have hlt_i0 : i0 % c.length < c.length := Nat.mod_lt i0 (by omega)
          have hmul : (i0 / c.length + 1) * c.length = i0 / c.length * c.length + c.length := by ring
          have hdiv : c.length * (i0 / c.length) + i0 % c.length = i0 := Nat.div_add_mod i0 c.length
          rw [Nat.add_mod_mod, show i0 + (w.1 + c.length - i0 % c.length) =
            w.1 + (i0 / c.length + 1) * c.length by rw [mul_comm] at hdiv; omega]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt w.2]
        have hms : mkI (i0 + s) ∈ attachSet G c a := hw_eq.symm ▸ hw
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hs0 : s = 0
        · left; rw [← hw_eq, hs0, add_zero]
        · right
          have hs_ne1 : s ≠ 1 := fun h => hno_consec a i0 ha0 (h ▸ hms)
          have hs_ne2 : s ≠ 2 := fun h => hno_gap2 a i0 ha0 (h ▸ hms)
          have hs_ne8 : s ≠ 8 := by
            intro h
            have h9 : mkI (i0 + 8 + 1) = mkI i0 := by
              apply Fin.ext; dsimp [mkI]; rw [show i0 + 8 + 1 = i0 + c.length by omega, Nat.add_mod_right]
            exact hno_consec a (i0 + 8) (h ▸ hms) (h9 ▸ ha0)
          have hs_ne7 : s ≠ 7 := by
            intro h
            have h9 : mkI (i0 + 7 + 2) = mkI i0 := by
              apply Fin.ext; dsimp [mkI]; rw [show i0 + 7 + 2 = i0 + c.length by omega, Nat.add_mod_right]
            exact hno_gap2 a (i0 + 7) (h ▸ hms) (h9 ▸ ha0)
          -- Remaining `s ∈ {3, 4, 5, 6}`: any `s ≠ r` differs from `r ∈ {4, 5}` by `1` or `2`!
          have hs_eq_r : s = r := by
            by_contra hne
            by_cases hlt : s < r
            · have hdiff : r - s = 1 ∨ r - s = 2 := by omega
              rcases hdiff with h1 | h2
              · exact hno_consec a (i0 + s) hms (by rw [show i0 + s + 1 = i0 + r by omega]; exact hmem_r)
              · exact hno_gap2 a (i0 + s) hms (by rw [show i0 + s + 2 = i0 + r by omega]; exact hmem_r)
            · have hdiff : s - r = 1 ∨ s - r = 2 := by omega
              rcases hdiff with h1 | h2
              · exact hno_consec a (i0 + r) hmem_r (by rw [show i0 + r + 1 = i0 + s by omega]; exact hms)
              · exact hno_gap2 a (i0 + r) hmem_r (by rw [show i0 + r + 2 = i0 + s by omega]; exact hms)
          rw [← hw_eq, hs_eq_r]
      have := (Finset.card_le_card hsub2).trans Finset.card_le_two
      omega
    have hr036 : r = 0 ∨ r = 3 ∨ r = 6 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hr036 with hr0 | hr3 | hr6
    · left; rw [← hz_eq, hr0, add_zero]
    · right; left; rw [← hz_eq, hr3]
    · right; right; rw [← hz_eq, hr6]
  have hcard_eq : ({mkI i0, mkI (i0 + 3), mkI (i0 + 6)} : Finset (Fin c.length)).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
  have ha_eq : attachSet G c a = {mkI i0, mkI (i0 + 3), mkI (i0 + 6)} :=
    Finset.eq_of_subset_of_card_le ha_sub (by omega)
  have ha3 : mkI (i0 + 3) ∈ attachSet G c a := by rw [ha_eq]; simp
  have ha6 : mkI (i0 + 6) ∈ attachSet G c a := by rw [ha_eq]; simp
  -- Take component `b` covering `i0 + 1`: `b` cannot attach at `i0+4, i0+5, i0+7, i0+8`,
  -- nor `i0, i0+2`, so `attachSet G c b ⊆ {i0+1, i0+3, i0+6}`, forcing a gap of 2 (`i0+1, i0+3`)!
  obtain ⟨b, hb1_adj⟩ := hex_out (i0 + 1)
  have hb1 : mkI (i0 + 1) ∈ attachSet G c b :=
    (hmkI_mem b (i0 + 1)).mpr ⟨b, Reachable.refl b, hb1_adj⟩
  have hdisj_ab : ¬ (G.induce {v : V | v ∉ c.support}).Reachable a b := fun hreach =>
    hno_consec a i0 ha0 ((hmkI_mem a (i0 + 1)).mpr ⟨b, hreach, hb1_adj⟩)
  have hB_card : 3 ≤ (attachSet G c b).card :=
    three_le_card_attach G hconn c hlong.1 hdisc b
  have hb_sub : attachSet G c b ⊆ {mkI (i0 + 1), mkI (i0 + 3), mkI (i0 + 6)} := by
    intro z hz
    let r : ℕ := (z.1 + c.length - i0 % c.length) % c.length
    have hr : r < 9 := by rw [← hL9_eq]; exact Nat.mod_lt _ (by omega)
    have hz_eq : mkI (i0 + r) = z := by
      apply Fin.ext
      dsimp [mkI, r]
      have hlt_i0 : i0 % c.length < c.length := Nat.mod_lt i0 (by omega)
      have hmul : (i0 / c.length + 1) * c.length = i0 / c.length * c.length + c.length := by ring
      have hdiv : c.length * (i0 / c.length) + i0 % c.length = i0 := Nat.div_add_mod i0 c.length
      rw [Nat.add_mod_mod, show i0 + (z.1 + c.length - i0 % c.length) =
        z.1 + (i0 / c.length + 1) * c.length by rw [mul_comm] at hdiv; omega]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt z.2]
    have hmem_r : mkI (i0 + r) ∈ attachSet G c b := hz_eq.symm ▸ hz
    have hne0 : r ≠ 0 := by
      intro h; exact hno_consec b i0 (by simpa [h] using hmem_r) hb1
    have hne2 : r ≠ 2 := fun h => hno_consec b (i0 + 1) hb1 (by
      rw [show i0 + 1 + 1 = i0 + r by omega]; exact hmem_r)
    have hne45 : ¬ (r = 4 ∨ r = 5) := by
      intro hr45
      -- Alternating `(i0, i0+1, i0+3, i0+r)` with `d1 = 1, d2 = 2, d3 = r - 3 ≤ 2`.
      exact not_alternating_short G c hlong a b hdisj_ab i0 1 2 (r - 3)
        le_rfl (by omega) (by omega) (by omega) (by omega)
        ((hmkI_mem a i0).mp ha0)
        ((hmkI_mem b (i0 + 1)).mp hb1)
        (by simpa [add_assoc] using (hmkI_mem a (i0 + 3)).mp ha3)
        (by
          have heq : i0 + 1 + 2 + (r - 3) = i0 + r := by omega
          rw [heq]; exact (hmkI_mem b (i0 + r)).mp hmem_r)
    have hne78 : ¬ (r = 7 ∨ r = 8) := by
      intro hr78
      -- Alternating `(i0+6, i0+r, i0+9, i0+10)` with `d1 = r - 6 ∈ {1, 2}, d2 = 9 - r, d3 = 1`.
      have hmod9 : ∀ t : ℕ, cycVert c (i0 + 6 + (r - 6) + (9 - r) + t) = cycVert c (i0 + t) := by
        intro t; dsimp [cycVert]
        rw [show i0 + 6 + (r - 6) + (9 - r) + t = (i0 + t) + c.length by omega, Nat.add_mod_right]
      exact not_alternating_short G c hlong a b hdisj_ab (i0 + 6) (r - 6) (9 - r) 1
        (by omega) (by omega) le_rfl (by omega) (by omega)
        ((hmkI_mem a (i0 + 6)).mp ha6)
        (by
          have heq : i0 + 6 + (r - 6) = i0 + r := by omega
          rw [heq]; exact (hmkI_mem b (i0 + r)).mp hmem_r)
        (by
          have h := (hmkI_mem a i0).mp ha0
          simpa [show i0 + 6 + (r - 6) + (9 - r) = i0 + c.length by omega,
            cycVert, Nat.add_mod_right] using h)
        (by rw [hmod9 1]; exact (hmkI_mem b (i0 + 1)).mp hb1)
    have hr136 : r = 1 ∨ r = 3 ∨ r = 6 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hr136 with hr1 | hr3 | hr6
    · left; rw [← hz_eq, hr1]
    · right; left; rw [← hz_eq, hr3]
    · right; right; rw [← hz_eq, hr6]
  have hcard_b : ({mkI (i0 + 1), mkI (i0 + 3), mkI (i0 + 6)} : Finset (Fin c.length)).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
  have hb_eq : attachSet G c b = {mkI (i0 + 1), mkI (i0 + 3), mkI (i0 + 6)} :=
    Finset.eq_of_subset_of_card_le hb_sub (by omega)
  have hb3 : mkI (i0 + 3) ∈ attachSet G c b := by rw [hb_eq]; simp
  exact hno_gap2 b (i0 + 1) hb1 (by simpa [add_assoc] using hb3)

/-- Any isolated off-cycle vertex in a graph of minimum degree `≥ 4` has at least `4` neighbours
on `c`. -/
lemma four_le_on_cycle_neighbors_of_isolated {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg4 : ∀ v : V, 4 ≤ G.degree v)
    {u : V} (c : G.Walk u u) (w : V) (hiso : ∀ z : V, z ∉ c.support → ¬ G.Adj w z) :
    4 ≤ (G.neighborSet w ∩ {v : V | v ∈ c.support}).ncard := by
  classical
  have hsub : G.neighborSet w ⊆ G.neighborSet w ∩ {v : V | v ∈ c.support} := by
    intro z hz
    refine ⟨hz, ?_⟩
    by_contra hz_out
    exact hiso z hz_out hz
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hcard_eq : (G.neighborSet w).ncard = G.degree w := by
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
  rw [hcard_eq] at hle
  exact (hdeg4 w).trans hle

/-- Cardinality of `c.support.toFinset` equals `c.length` for any cycle `c`. -/
private lemma card_support_toFinset_eq_length {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    c.support.toFinset.card = c.length := by
  have hL : 3 ≤ c.length := hc.three_le_length
  have hsup_len : c.support.length = c.length + 1 := c.length_support
  have hcons : c.support = u :: c.support.tail := (Walk.cons_tail_support c).symm
  have htail_len : c.support.tail.length = c.length := by
    have := congrArg List.length hcons
    rw [hsup_len, List.length_cons] at this
    omega
  have heq : c.support.toFinset = c.support.tail.toFinset := by
    ext x
    simp only [List.mem_toFinset]
    constructor
    · intro hx
      rw [hcons, List.mem_cons] at hx
      rcases hx with hx_eq | hx
      · rw [hx_eq]
        have hidx : c.length - 1 < c.support.tail.length := by omega
        have hget : c.support.tail[c.length - 1]'hidx = u := by
          rw [List.getElem_tail, walk_getElem_support c (c.length - 1 + 1) (by omega),
            show c.length - 1 + 1 = c.length by omega, Walk.getVert_length]
        exact List.mem_iff_getElem.mpr ⟨c.length - 1, hidx, hget⟩
      · exact hx
    · intro hx
      rw [hcons, List.mem_cons]
      exact Or.inr hx
  rw [heq, List.toFinset_card_of_nodup hc.support_nodup, htail_len]

/-- If `c` is a cycle of length `≥ 10` and `G[V \ V(c)]` is disconnected, then `12 ≤ Fintype.card V`;
and if every vertex outside `c` has a neighbour outside `c`, then `14 ≤ Fintype.card V`. -/
lemma card_lower_bounds_of_disconnected {V : Type} [Fintype V] (G : SimpleGraph V)
    {u : V} (c : G.Walk u u) (hc : c.IsCycle) (h10 : 10 ≤ c.length)
    (hne : ∃ v : V, v ∉ c.support)
    (hdisc : ¬ (G.induce {v : V | v ∉ c.support}).Connected) :
    12 ≤ Fintype.card V ∧
    ((∀ w : V, w ∉ c.support → ∃ z : V, z ∉ c.support ∧ G.Adj w z) → 14 ≤ Fintype.card V) := by
  classical
  obtain ⟨v0, hv0⟩ := hne
  let a : ↥{v : V | v ∉ c.support} := ⟨v0, hv0⟩
  have hex_b : ∃ b : ↥{v : V | v ∉ c.support},
      ¬ (G.induce {v : V | v ∉ c.support}).Reachable a b := by
    by_contra hall
    push Not at hall
    have : Nonempty ↥{v : V | v ∉ c.support} := ⟨a⟩
    exact hdisc ⟨fun x y => (hall x).symm.trans (hall y)⟩
  obtain ⟨b, hnab⟩ := hex_b
  have hab_ne : a.1 ≠ b.1 := fun h => hnab (Subtype.ext h ▸ Reachable.refl a)
  have hc_card : c.support.toFinset.card = c.length := card_support_toFinset_eq_length c hc
  constructor
  · have hdisj : Disjoint c.support.toFinset ({a.1, b.1} : Finset V) := by
      rw [Finset.disjoint_right]
      intro x hx hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact a.2 (List.mem_toFinset.mp hmem)
      · exact b.2 (List.mem_toFinset.mp hmem)
    have hle := Finset.card_le_univ (c.support.toFinset ∪ {a.1, b.1})
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hab_ne, hc_card] at hle
    omega
  · intro hno_iso
    obtain ⟨a', ha'_out, haa'⟩ := hno_iso a.1 a.2
    obtain ⟨b', hb'_out, hbb'⟩ := hno_iso b.1 b.2
    let pa' : ↥{v : V | v ∉ c.support} := ⟨a', ha'_out⟩
    let pb' : ↥{v : V | v ∉ c.support} := ⟨b', hb'_out⟩
    have hra : (G.induce {v : V | v ∉ c.support}).Reachable a pa' :=
      (show (G.induce {v : V | v ∉ c.support}).Adj a pa' from haa').reachable
    have hrb : (G.induce {v : V | v ∉ c.support}).Reachable b pb' :=
      (show (G.induce {v : V | v ∉ c.support}).Adj b pb' from hbb').reachable
    have h1 : a.1 ≠ a' := G.ne_of_adj haa'
    have h2 : b.1 ≠ b' := G.ne_of_adj hbb'
    have h3 : a.1 ≠ b' := fun h => hnab ((Subtype.ext h.symm : pb' = a) ▸ hrb).symm
    have h4 : a' ≠ b.1 := fun h => hnab ((Subtype.ext h : pa' = b) ▸ hra)
    have h5 : a' ≠ b' := fun h => hnab (hra.trans ((Subtype.ext h : pa' = pb') ▸ hrb.symm))
    let S4 : Finset V := {a.1, a', b.1, b'}
    have hS4_card : S4.card = 4 := by
      dsimp [S4]
      rw [Finset.card_insert_of_notMem (by simp [h1, hab_ne, h3]),
        Finset.card_insert_of_notMem (by simp [h4, h5]),
        Finset.card_pair h2]
    have hdisj : Disjoint c.support.toFinset S4 := by
      rw [Finset.disjoint_right]
      intro x hx hmem
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact a.2 (List.mem_toFinset.mp hmem)
      · exact ha'_out (List.mem_toFinset.mp hmem)
      · exact b.2 (List.mem_toFinset.mp hmem)
      · exact hb'_out (List.mem_toFinset.mp hmem)
    have hle := Finset.card_le_univ (c.support.toFinset ∪ S4)
    rw [Finset.card_union_of_disjoint hdisj, hS4_card, hc_card] at hle
    omega

/-! ### Part 4: Reduced hypotheses and main theorem -/

/-- `H1`: Minimum-degree-`4`, `3`-connected graphs with a longest cycle `c` of length `≥ 10`
(on `≥ 12` vertices), disconnected off-cycle subgraph `G[V \ V(c)]`, and an isolated off-cycle
vertex having at least `4` neighbours on `c`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsKConnected G 3 →
    (∀ v : V, 4 ≤ G.degree v) →
    12 ≤ Fintype.card V →
    ∀ (u : V) (c : G.Walk u u), IsLongestCycle c →
      10 ≤ c.length →
      ¬ (G.induce {v : V | v ∉ c.support}).Connected →
      (∃ w : V, w ∉ c.support ∧ (∀ z : V, z ∉ c.support → ¬ G.Adj w z) ∧
        4 ≤ (G.neighborSet w ∩ {v : V | v ∈ c.support}).ncard) →
      HasChord c

/-- `H2`: Minimum-degree-`4`, `3`-connected graphs with a longest cycle `c` of length `≥ 10`
(on `≥ 14` vertices), disconnected off-cycle subgraph `G[V \ V(c)]`, and every off-cycle
component of size at least `2`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsKConnected G 3 →
    (∀ v : V, 4 ≤ G.degree v) →
    14 ≤ Fintype.card V →
    ∀ (u : V) (c : G.Walk u u), IsLongestCycle c →
      10 ≤ c.length →
      ¬ (G.induce {v : V | v ∉ c.support}).Connected →
      (∀ w : V, w ∉ c.support → ∃ z : V, z ∉ c.support ∧ G.Adj w z) →
      HasChord c

theorem main : H1 → H2 → OMA.R_opg_chords_of_longest_cycles_R3.H2 := by
  intro h1 h2 V _ G _ hconn hdeg4 u c hlong
  classical
  by_contra hno
  obtain ⟨hne, hdisc⟩ := disconnected_off_cycle_of_chordless G hdeg4 c hlong hno
  have h10 : 10 ≤ c.length := ten_le_length_of_chordless G hconn hdeg4 c hlong hno
  obtain ⟨hcard12, hcard14⟩ := card_lower_bounds_of_disconnected G c hlong.1 h10 hne hdisc
  by_cases hiso : ∃ w : V, w ∉ c.support ∧ ∀ z : V, z ∉ c.support → ¬ G.Adj w z
  · obtain ⟨w, hw_out, hw_iso⟩ := hiso
    have h4 := four_le_on_cycle_neighbors_of_isolated G hdeg4 c w hw_iso
    exact hno (h1 V G hconn hdeg4 hcard12 u c hlong h10 hdisc ⟨w, hw_out, hw_iso, h4⟩)
  · push Not at hiso
    exact hno (h2 V G hconn hdeg4 (hcard14 hiso) u c hlong h10 hdisc hiso)

end OMA.R_opg_chords_of_longest_cycles_R3_H2_R1
