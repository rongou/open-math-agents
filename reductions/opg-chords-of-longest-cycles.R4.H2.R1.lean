import OMAReductions.R_opg_chords_of_longest_cycles_R4

/-!
# Structural reduction of `opg-chords-of-longest-cycles.R4.H2`

For a `3`-connected finite graph `G` with a chordless longest cycle `c` whose off-cycle subgraph
`H = G[V \ V(c)]` is disconnected, we prove four unconditional structural obstructions:

1. **Three-attachment lower bound**: every connected component `K` of `H` attaches to at least
   `3` distinct vertices on `c` (otherwise deleting its attachments on `c` disconnects `K` from
   another off-cycle component, contradicting `3`-connectivity).
2. **No consecutive attachments**: no connected component `K` of `H` attaches to two consecutive
   vertices of `c` (else a simple path in `K` replaces the cycle edge and strictly lengthens `c`).
3. **No alternating four-attachment pattern**: no two distinct components `K₁ ≠ K₂` of `H` attach
   in alternating pattern `K₁, K₂, K₁, K₂` to four consecutive vertices of `c` (else rerouting
   through disjoint paths in `K₁` and `K₂` yields a cycle of length `≥ c.length + 2`).
4. **Complete elimination of `c.length ≤ 7`**: combining (1)–(3) forces `8 ≤ c.length`.

The remaining core (`8 ≤ c.length`) splits structurally into:
* `H1`: `G[V \ V(c)]` has at least one isolated vertex (singleton off-cycle component).
* `H2`: every vertex outside `c` has a neighbour outside `c` (every off-cycle component has size `≥ 2`).
-/

namespace OMA.R_opg_chords_of_longest_cycles_R4_H2_R1

open OMA.S_opg_chords_of_longest_cycles
open OMA.R_opg_chords_of_longest_cycles_R4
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
      simp
      omega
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
    have h0 : c.getVert (k % c.length + 1) = c.getVert 0 := by
      rw [heq, Walk.getVert_length, Walk.getVert_zero]
    simpa [cycVert, hmod, h0] using hadj

private lemma cycVert_mem_support {V : Type} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (_hc : c.IsCycle) (k : ℕ) :
    cycVert c k ∈ c.support :=
  Walk.getVert_mem_support c (k % c.length)

private lemma cycVert_inj_mod {V : Type} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) {a b : ℕ}
    (h : cycVert c a = cycVert c b) :
    a % c.length = b % c.length := by
  have hL : 3 ≤ c.length := hc.three_le_length
  have hL0 : 0 < c.length := by omega
  have ha : a % c.length ≤ c.length - 1 := by
    have := Nat.mod_lt a hL0; omega
  have hb : b % c.length ≤ c.length - 1 := by
    have := Nat.mod_lt b hL0; omega
  exact hc.getVert_injOn' ha hb h

/-- Forward arc walk of length `len` along `c` starting at `cycVert c start`. -/
private def cycArcWalk {V : Type} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) :
    ∀ (len start : ℕ), G.Walk (cycVert c start) (cycVert c (start + len))
  | 0, _ => Walk.nil
  | len + 1, start =>
      (Walk.cons (cycVert_adj_succ hc start) (cycArcWalk hc len (start + 1))).copy rfl
        (congrArg (cycVert c) (by omega))

private lemma cycArcWalk_length {V : Type} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) :
    ∀ (len start : ℕ), (cycArcWalk hc len start).length = len
  | 0, _ => rfl
  | len + 1, start => by
      simp [cycArcWalk, Walk.length_copy, cycArcWalk_length hc len (start + 1)]

private lemma cycArcWalk_support {V : Type} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) :
    ∀ (len start : ℕ),
      (cycArcWalk hc len start).support =
        (List.range (len + 1)).map (fun t => cycVert c (start + t))
  | 0, start => by simp [cycArcWalk]
  | len + 1, start => by
      rw [cycArcWalk, Walk.support_copy, Walk.support_cons, cycArcWalk_support hc len (start + 1)]
      rw [List.range_succ_eq_map (n := len + 1), List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a _
      dsimp
      exact congrArg (cycVert c) (by omega)

private lemma cycArcWalk_nodup {V : Type} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) {len start : ℕ} (hlen : len < c.length) :
    (cycArcWalk hc len start).support.Nodup := by
  have hL : 3 ≤ c.length := hc.three_le_length
  rw [cycArcWalk_support hc len start, List.nodup_map_iff_inj_on List.nodup_range]
  intro a ha b hb hab
  rw [List.mem_range] at ha hb
  have hmod := cycVert_inj_mod hc hab
  have hcancel : ∀ x y : ℕ, (start + x) % c.length = (start + y) % c.length →
      x % c.length = y % c.length := by
    intro x y hxy
    have h1 := congrArg (fun z => (z + (c.length - start % c.length)) % c.length) hxy
    have hsimp : ∀ w : ℕ, ((start + w) % c.length + (c.length - start % c.length)) % c.length =
        w % c.length := by
      intro w
      have hlt : start % c.length < c.length := Nat.mod_lt _ (by omega)
      rw [Nat.mod_add_mod, show start + w + (c.length - start % c.length) =
        (start / c.length) * c.length + (start % c.length + (c.length - start % c.length)) + w by
          have := Nat.div_add_mod start c.length
          rw [mul_comm] at this
          omega]
      rw [show start % c.length + (c.length - start % c.length) = c.length by omega,
        show start / c.length * c.length + c.length + w = w + (start / c.length + 1) * c.length by ring,
        Nat.add_mul_mod_self_right]
    simpa [hsimp] using h1
  have hxy := hcancel a b hmod
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hxy
  exact hxy

/-! ### Part 2: Off-cycle component attachments and obstructions -/

/-- Set of cycle indices `i ∈ Fin c.length` adjacent to the off-cycle component of `a`. -/
private noncomputable def attachSet {V : Type} [Fintype V] (G : SimpleGraph V) {u : V}
    (c : G.Walk u u) (a : ↥{v : V | v ∉ c.support}) : Finset (Fin c.length) := by
  classical
  exact Finset.univ.filter (fun i : Fin c.length =>
    ∃ z : ↥{v : V | v ∉ c.support},
      (G.induce {v : V | v ∉ c.support}).Reachable a z ∧ G.Adj (c.getVert i.1) z.1)

/-- **Three-attachment lower bound**: when `G - V(c)` is disconnected and `G` is `3`-connected,
every component of `G - V(c)` attaches to at least `3` vertices of `c`. -/
lemma three_le_card_attach {V : Type} [Fintype V] (G : SimpleGraph V)
    (hconn : IsKConnected G 3) {u : V} (c : G.Walk u u) (hc : c.IsCycle)
    (hdisc : ¬ (G.induce {v : V | v ∉ c.support}).Connected)
    (a : ↥{v : V | v ∉ c.support}) :
    3 ≤ (attachSet G c a).card := by
  classical
  let H := G.induce {v : V | v ∉ c.support}
  have hex_b : ∃ b : ↥{v : V | v ∉ c.support}, ¬ H.Reachable a b := by
    by_contra hall
    push Not at hall
    apply hdisc
    have : Nonempty ↥{v : V | v ∉ c.support} := ⟨a⟩
    exact ⟨fun x y => (hall x).symm.trans (hall y)⟩
  obtain ⟨b, hab⟩ := hex_b
  let S : Finset V := (attachSet G c a).image (fun i => c.getVert i.1)
  by_contra hlt
  have hScard : S.card < 3 := by
    have h1 : S.card ≤ (attachSet G c a).card := Finset.card_image_le
    omega
  have hGS : (G.induce (↑S : Set V)ᶜ).Connected := hconn.2 S hScard
  have haS : a.1 ∈ (↑S : Set V)ᶜ := by
    intro hmem
    rw [Finset.mem_coe] at hmem
    rcases Finset.mem_image.mp hmem with ⟨i, -, hi⟩
    have hmem_c : a.1 ∈ c.support := hi ▸ Walk.getVert_mem_support c i.1
    exact a.2 hmem_c
  have hbS : b.1 ∈ (↑S : Set V)ᶜ := by
    intro hmem
    rw [Finset.mem_coe] at hmem
    rcases Finset.mem_image.mp hmem with ⟨i, -, hi⟩
    have hmem_c : b.1 ∈ c.support := hi ▸ Walk.getVert_mem_support c i.1
    exact b.2 hmem_c
  obtain ⟨w⟩ := hGS ⟨a.1, haS⟩ ⟨b.1, hbS⟩
  have hstay : ∀ {x y : ↥(↑S : Set V)ᶜ} (w0 : (G.induce (↑S : Set V)ᶜ).Walk x y),
      (hx : x.1 ∉ c.support) → H.Reachable a ⟨x.1, hx⟩ →
      ∃ hy : y.1 ∉ c.support, H.Reachable a ⟨y.1, hy⟩ := by
    intro x y w0
    induction w0 with
    | nil => intro hx hax; exact ⟨hx, hax⟩
    | @cons x1 x2 x3 h12 w' ih =>
      intro hx1 hax1
      have hx2 : x2.1 ∉ c.support := by
        intro hx2c
        obtain ⟨m, hm, hmle⟩ := Walk.mem_support_iff_exists_getVert.mp hx2c
        let i : Fin c.length :=
          if hm_eq : m = c.length then ⟨0, by have := hc.three_le_length; omega⟩
          else ⟨m, by omega⟩
        have hgi : c.getVert i.1 = x2.1 := by
          dsimp [i]
          split_ifs with hm_eq
          · rw [Walk.getVert_zero, ← Walk.getVert_length c, ← hm_eq]; exact hm
          · exact hm
        have hi_att : i ∈ attachSet G c a := by
          simp only [attachSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨x1.1, hx1⟩, hax1, hgi.symm ▸ h12.symm⟩
        have hx2S : x2.1 ∈ S := Finset.mem_image.mpr ⟨i, hi_att, hgi⟩
        exact x2.2 hx2S
      have hadjH : H.Adj ⟨x1.1, hx1⟩ ⟨x2.1, hx2⟩ := h12
      exact ih hx2 (hax1.trans hadjH.reachable)
  obtain ⟨_, hreach⟩ := hstay w a.2 (Reachable.refl a)
  exact hab hreach

/-- **No consecutive attachments**: no component of `G - V(c)` attaches to two consecutive
vertices of a longest cycle `c`. -/
lemma not_consecutive_attach {V : Type} [Fintype V] (G : SimpleGraph V)
    {u : V} (c : G.Walk u u) (hlong : IsLongestCycle c)
    (a : ↥{v : V | v ∉ c.support}) (i : Fin c.length) :
    ¬ (i ∈ attachSet G c a ∧
       ⟨(i.1 + 1) % c.length, Nat.mod_lt _ (by have := hlong.1.three_le_length; omega)⟩ ∈
         attachSet G c a) := by
  classical
  rintro ⟨h1, h2⟩
  have hL : 3 ≤ c.length := hlong.1.three_le_length
  let H := G.induce {v : V | v ∉ c.support}
  obtain ⟨z1, hrz1, hadj1⟩ := (Finset.mem_filter.mp h1).2
  obtain ⟨z2, hrz2, hadj2⟩ := (Finset.mem_filter.mp h2).2
  have hgv1 : cycVert c i.1 = c.getVert i.1 := by
    simp [cycVert, Nat.mod_eq_of_lt i.2]
  have hgv2 : cycVert c (i.1 + 1) = c.getVert ((i.1 + 1) % c.length) := rfl
  obtain ⟨w⟩ := hrz1.symm.trans hrz2
  let q := w.toPath
  let hom := (Embedding.induce {v : V | v ∉ c.support} (G := G)).toHom
  let qG : G.Walk z1.1 z2.1 := q.1.map hom
  have hqG_sup : qG.support = q.1.support.map hom := Walk.support_map hom q.1
  have hqG_nodup : qG.support.Nodup := by
    rw [hqG_sup]
    exact q.2.support_nodup.map (fun _ _ h => Subtype.ext h)
  have hqG_out : ∀ v ∈ qG.support, v ∉ c.support := by
    intro v hv
    rw [hqG_sup, List.mem_map] at hv
    rcases hv with ⟨⟨v', hv'⟩, -, rfl⟩
    exact hv'
  have hwrap : cycVert c (i.1 + 1 + (c.length - 1)) = cycVert c i.1 := by
    dsimp [cycVert]
    rw [show i.1 + 1 + (c.length - 1) = i.1 + c.length by omega, Nat.add_mod_right]
  let arc := (cycArcWalk hlong.1 (c.length - 1) (i.1 + 1)).copy rfl hwrap
  let c' : G.Walk (cycVert c i.1) (cycVert c i.1) :=
    Walk.cons (hgv1.symm ▸ hadj1) (qG.append (Walk.cons (hgv2.symm ▸ hadj2.symm) arc))
  have hc'_tail : c'.support.tail = qG.support ++ arc.support := by
    simp only [c', Walk.support_cons, List.tail_cons, Walk.support_append, List.tail_cons]
  have harc_nodup : arc.support.Nodup := by
    rw [Walk.support_copy]
    exact cycArcWalk_nodup hlong.1 (by omega)
  have harc_in : ∀ v ∈ arc.support, v ∈ c.support := by
    intro v hv
    rw [Walk.support_copy, cycArcWalk_support hlong.1, List.mem_map] at hv
    rcases hv with ⟨t, -, rfl⟩
    exact cycVert_mem_support hlong.1 _
  have hc'_nodup : c'.support.tail.Nodup := by
    rw [hc'_tail]
    exact List.nodup_append.mpr ⟨hqG_nodup, harc_nodup, fun v1 hv1 v2 hv2 heq =>
      hqG_out v1 hv1 (heq ▸ harc_in v2 hv2)⟩
  have hc'_len : c'.length = c.length + 1 + qG.length := by
    have hlen_arc : arc.length = c.length - 1 := by
      dsimp [arc]
      rw [Walk.length_copy, cycArcWalk_length]
    simp only [c', Walk.length_cons, Walk.length_append, hlen_arc]
    omega
  have hc'_cyc : c'.IsCycle :=
    isCycle_of_three_le_length_of_tail_nodup c' (by omega) hc'_nodup
  have hle := hlong.2 _ c' hc'_cyc
  omega

/-- **No alternating four-attachment pattern**: no two distinct components of `G - V(c)` attach
alternately (`a, b, a, b`) to four consecutive vertices of a longest cycle `c` of length `≥ 4`. -/
lemma not_alternating_four_attach {V : Type} [Fintype V] (G : SimpleGraph V)
    {u : V} (c : G.Walk u u) (hlong : IsLongestCycle c) (hL4 : 4 ≤ c.length)
    (a b : ↥{v : V | v ∉ c.support})
    (hdisj_ab : ¬ (G.induce {v : V | v ∉ c.support}).Reachable a b)
    (i : ℕ) :
    ¬ (⟨i % c.length, Nat.mod_lt _ (by omega)⟩ ∈ attachSet G c a ∧
       ⟨(i + 1) % c.length, Nat.mod_lt _ (by omega)⟩ ∈ attachSet G c b ∧
       ⟨(i + 2) % c.length, Nat.mod_lt _ (by omega)⟩ ∈ attachSet G c a ∧
       ⟨(i + 3) % c.length, Nat.mod_lt _ (by omega)⟩ ∈ attachSet G c b) := by
  classical
  rintro ⟨ha0, hb1, ha2, hb3⟩
  let H := G.induce {v : V | v ∉ c.support}
  obtain ⟨x1, hrx1, hadj_x1⟩ := (Finset.mem_filter.mp ha0).2
  obtain ⟨y1, hry1, hadj_y1⟩ := (Finset.mem_filter.mp hb1).2
  obtain ⟨x2, hrx2, hadj_x2⟩ := (Finset.mem_filter.mp ha2).2
  obtain ⟨y2, hry2, hadj_y2⟩ := (Finset.mem_filter.mp hb3).2
  change G.Adj (cycVert c i) x1.1 at hadj_x1
  change G.Adj (cycVert c (i + 1)) y1.1 at hadj_y1
  change G.Adj (cycVert c (i + 2)) x2.1 at hadj_x2
  change G.Adj (cycVert c (i + 3)) y2.1 at hadj_y2
  obtain ⟨w1⟩ := hrx1.symm.trans hrx2
  obtain ⟨w2⟩ := hry1.symm.trans hry2
  let q1 := w1.toPath
  let q2 := w2.toPath
  let hom := (Embedding.induce {v : V | v ∉ c.support} (G := G)).toHom
  let q1G : G.Walk x1.1 x2.1 := q1.1.map hom
  let q2G : G.Walk y1.1 y2.1 := q2.1.map hom
  have hq1_sup : q1G.support = q1.1.support.map hom := Walk.support_map hom q1.1
  have hq2_sup : q2G.support = q2.1.support.map hom := Walk.support_map hom q2.1
  have hq1_nodup : q1G.support.Nodup := by
    rw [hq1_sup]; exact q1.2.support_nodup.map (fun _ _ h => Subtype.ext h)
  have hq2_nodup : q2G.support.Nodup := by
    rw [hq2_sup]; exact q2.2.support_nodup.map (fun _ _ h => Subtype.ext h)
  have hq1_reach : ∀ v ∈ q1G.support, ∃ hv : v ∉ c.support, H.Reachable a ⟨v, hv⟩ := by
    intro v hv
    rw [hq1_sup, List.mem_map] at hv
    rcases hv with ⟨z, hz, rfl⟩
    exact ⟨z.2, hrx1.trans (q1.1.takeUntil z hz).reachable⟩
  have hq2_reach : ∀ v ∈ q2G.support, ∃ hv : v ∉ c.support, H.Reachable b ⟨v, hv⟩ := by
    intro v hv
    rw [hq2_sup, List.mem_map] at hv
    rcases hv with ⟨z, hz, rfl⟩
    exact ⟨z.2, hry1.trans (q2.1.takeUntil z hz).reachable⟩
  have hq1_out : ∀ v ∈ q1G.support, v ∉ c.support := fun v hv => (hq1_reach v hv).1
  have hq2_out : ∀ v ∈ q2G.support, v ∉ c.support := fun v hv => (hq2_reach v hv).1
  have hq12_disj : ∀ v1 ∈ q1G.support, ∀ v2 ∈ q2G.support, v1 ≠ v2 := by
    intro v1 hv1 v2 hv2 heq
    obtain ⟨h1, hr1⟩ := hq1_reach v1 hv1
    obtain ⟨h2, hr2⟩ := hq2_reach v2 hv2
    have hsub : (⟨v1, h1⟩ : ↥{v : V | v ∉ c.support}) = ⟨v2, h2⟩ := Subtype.ext heq
    exact hdisj_ab (hr1.trans (hsub ▸ hr2.symm))
  -- Build rerouted cycle:
  -- `cycVert c i - x1 -(q1G)- x2 - cycVert c (i+2) - cycVert c (i+1) - y1 -(q2G)- y2 - cycVert c (i+3) -(arc)- cycVert c i`.
  have hwrap : cycVert c (i + 3 + (c.length - 3)) = cycVert c i := by
    dsimp [cycVert]
    rw [show i + 3 + (c.length - 3) = i + c.length by omega, Nat.add_mod_right]
  let arc := (cycArcWalk hlong.1 (c.length - 3) (i + 3)).copy rfl hwrap
  have h_21 : G.Adj (cycVert c (i + 2)) (cycVert c (i + 1)) :=
    (cycVert_adj_succ hlong.1 (i + 1)).symm
  let tailWalk : G.Walk (cycVert c (i + 2)) (cycVert c i) :=
    Walk.cons h_21 (Walk.cons hadj_y1 (q2G.append (Walk.cons hadj_y2.symm arc)))
  let c' : G.Walk (cycVert c i) (cycVert c i) :=
    Walk.cons hadj_x1 (q1G.append (Walk.cons hadj_x2.symm tailWalk))
  have hc'_tail : c'.support.tail =
      q1G.support ++ (cycVert c (i + 2) :: cycVert c (i + 1) :: (q2G.support ++ arc.support)) := by
    simp only [c', tailWalk, Walk.support_cons, List.tail_cons, Walk.support_append, List.tail_cons]
  have harc_nodup : arc.support.Nodup := by
    rw [Walk.support_copy]
    exact cycArcWalk_nodup hlong.1 (by omega)
  have harc_in : ∀ v ∈ arc.support, v ∈ c.support := by
    intro v hv
    rw [Walk.support_copy, cycArcWalk_support hlong.1, List.mem_map] at hv
    rcases hv with ⟨t, -, rfl⟩
    exact cycVert_mem_support hlong.1 _
  have hne_21 : cycVert c (i + 2) ≠ cycVert c (i + 1) := G.ne_of_adj h_21
  have hnot_arc : ∀ k ∈ ({1, 2} : Finset ℕ), cycVert c (i + k) ∉ arc.support := by
    intro k hk hmem
    rw [Walk.support_copy, cycArcWalk_support hlong.1, List.mem_map] at hmem
    rcases hmem with ⟨t, ht, hEq⟩
    rw [List.mem_range] at ht
    have hmod := cycVert_inj_mod hlong.1 hEq
    -- `(i + 3 + t) % L = (i + k) % L` with `t ≤ L - 3` and `k ∈ {1, 2}` is impossible!
    have hcancel : ∀ x y : ℕ, (i + x) % c.length = (i + y) % c.length →
        x % c.length = y % c.length := by
      intro x y hxy
      have h1 := congrArg (fun z => (z + (c.length - i % c.length)) % c.length) hxy
      have hsimp : ∀ w : ℕ, ((i + w) % c.length + (c.length - i % c.length)) % c.length =
          w % c.length := by
        intro w
        have hlt : i % c.length < c.length := Nat.mod_lt _ (by omega)
        rw [Nat.mod_add_mod, show i + w + (c.length - i % c.length) =
          (i / c.length) * c.length + (i % c.length + (c.length - i % c.length)) + w by
            have := Nat.div_add_mod i c.length
            rw [mul_comm] at this
            omega]
        rw [show i % c.length + (c.length - i % c.length) = c.length by omega,
          show i / c.length * c.length + c.length + w = w + (i / c.length + 1) * c.length by ring,
          Nat.add_mul_mod_self_right]
      simpa [hsimp] using h1
    have htk := hcancel (3 + t) k (by simpa [add_assoc] using hmod)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · by_cases hwrap' : 3 + t = c.length
      · rw [hwrap', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at htk; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htk; omega
    · by_cases hwrap' : 3 + t = c.length
      · rw [hwrap', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at htk; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htk; omega
  have hq2_arc_nodup : (q2G.support ++ arc.support).Nodup :=
    List.nodup_append.mpr ⟨hq2_nodup, harc_nodup, fun v1 hv1 v2 hv2 heq =>
      hq2_out v1 hv1 (heq ▸ harc_in v2 hv2)⟩
  have hmid_nodup : (cycVert c (i + 2) :: cycVert c (i + 1) :: (q2G.support ++ arc.support)).Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, hq2_arc_nodup⟩
    · simp only [List.mem_cons, List.mem_append, not_or]
      exact ⟨hne_21,
        fun h => hq2_out _ h (cycVert_mem_support hlong.1 (i + 2)),
        hnot_arc 2 (by simp)⟩
    · simp only [List.mem_append, not_or]
      exact ⟨fun h => hq2_out _ h (cycVert_mem_support hlong.1 (i + 1)),
        hnot_arc 1 (by simp)⟩
  have hc'_nodup : c'.support.tail.Nodup := by
    rw [hc'_tail]
    refine List.nodup_append.mpr ⟨hq1_nodup, hmid_nodup, ?_⟩
    intro v1 hv1 v2 hv2 heq
    simp only [List.mem_cons, List.mem_append] at hv2
    rcases hv2 with rfl | rfl | hv2q | hv2a
    · exact hq1_out v1 hv1 (heq ▸ cycVert_mem_support hlong.1 (i + 2))
    · exact hq1_out v1 hv1 (heq ▸ cycVert_mem_support hlong.1 (i + 1))
    · exact hq12_disj v1 hv1 v2 hv2q heq
    · exact hq1_out v1 hv1 (heq ▸ harc_in v2 hv2a)
  have hc'_len : c'.length = c.length + 2 + q1G.length + q2G.length := by
    have hlen_arc : arc.length = c.length - 3 := by
      dsimp [arc]; rw [Walk.length_copy, cycArcWalk_length]
    simp only [c', tailWalk, Walk.length_cons, Walk.length_append, hlen_arc]
    omega
  have hc'_cyc : c'.IsCycle :=
    isCycle_of_three_le_length_of_tail_nodup c' (by omega) hc'_nodup
  have hle := hlong.2 _ c' hc'_cyc
  omega

/-! ### Part 3: Complete elimination of `c.length ≤ 7` -/

/-- For any chordless longest cycle `c` in a `3`-connected graph with disconnected `G - V(c)`,
we must have `8 ≤ c.length`. -/
lemma eight_le_length_of_chordless_disconnected {V : Type} [Fintype V] (G : SimpleGraph V)
    (hconn : IsKConnected G 3) {u : V} (c : G.Walk u u) (hlong : IsLongestCycle c)
    (hno : ¬ HasChord c) (hne : ∃ v : V, v ∉ c.support)
    (hdisc : ¬ (G.induce {v : V | v ∉ c.support}).Connected) :
    8 ≤ c.length := by
  classical
  have hL3 : 3 ≤ c.length := hlong.1.three_le_length
  obtain ⟨v0, hv0⟩ := hne
  let a : ↥{v : V | v ∉ c.support} := ⟨v0, hv0⟩
  -- First, `2 * (attachSet G c a).card ≤ c.length`, hence `6 ≤ c.length`.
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
  -- Helper: any vertex on `c` has an off-cycle neighbour since `c` is chordless.
  have hex_out : ∀ k : ℕ, ∃ z : ↥{v : V | v ∉ c.support}, G.Adj (cycVert c k) z.1 := by
    intro k
    have hmem : cycVert c k ∈ c.support := cycVert_mem_support hlong.1 k
    by_contra hall
    push Not at hall
    apply hno
    refine hasChord_of_neighbors_mem_support G u c hlong.1 (cycVert c k) hmem ?_
      (min_degree_three G hconn (cycVert c k))
    intro w hw
    by_contra hw_out
    exact hall ⟨w, hw_out⟩ hw
  -- Now rule out `c.length = 6` and `c.length = 7`.
  by_contra hlt8
  have h67 : c.length = 6 ∨ c.length = 7 := by omega
  -- Helper for modular index in `attachSet`.
  let mkI (k : ℕ) : Fin c.length := ⟨k % c.length, Nat.mod_lt _ (by omega)⟩
  have hno_consec : ∀ (x : ↥{v : V | v ∉ c.support}) (k : ℕ),
      mkI k ∈ attachSet G c x → mkI (k + 1) ∉ attachSet G c x := by
    intro x k hk1 hk2
    have hmod : ((mkI k).1 + 1) % c.length = (k + 1) % c.length := by
      dsimp [mkI]; rw [Nat.mod_add_mod]
    have heq : (⟨((mkI k).1 + 1) % c.length, Nat.mod_lt _ (by omega)⟩ : Fin c.length) =
        mkI (k + 1) := Fin.ext hmod
    exact not_consecutive_attach G c hlong x (mkI k) ⟨hk1, heq ▸ hk2⟩
  rcases h67 with hL6_eq | hL7_eq
  · -- Case `c.length = 6`: any independent set of size `≥ 3` on `C_6` is `{0, 2, 4}` or `{1, 3, 5}`.
    have hmod6 : ∀ m : ℕ, m % c.length = m % 6 := fun m => congrArg (m % ·) hL6_eq
    have hshift : ∃ i0 : ℕ, mkI i0 ∈ attachSet G c a ∧ mkI (i0 + 2) ∈ attachSet G c a := by
      have hneA : (attachSet G c a).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hneA
      refine ⟨j.1, by simpa [mkI, Nat.mod_eq_of_lt j.2] using hj, ?_⟩
      by_contra hnot2
      -- Elements in `attachSet G c a` can only come from `{j, j+3, j+4}` (since `j+1, j+5, j+2` excluded),
      -- and `j+3, j+4` are consecutive, so at most `2` elements total!
      have hsub : attachSet G c a ⊆ {mkI j.1, mkI (j.1 + 3), mkI (j.1 + 4)} := by
        intro x hx
        have hne1 : x ≠ mkI (j.1 + 1) := fun h =>
          hno_consec a j.1 (by simpa [mkI, Nat.mod_eq_of_lt j.2] using hj) (h ▸ hx)
        have hne2 : x ≠ mkI (j.1 + 2) := fun h => hnot2 (h ▸ hx)
        have hne5 : x ≠ mkI (j.1 + 5) := by
          intro h
          have h56 : mkI (j.1 + 5 + 1) = mkI j.1 := by
            apply Fin.ext; dsimp [mkI]; rw [hmod6, hmod6]; omega
          exact hno_consec a (j.1 + 5) (h ▸ hx) (h56 ▸ by simpa [mkI, Nat.mod_eq_of_lt j.2] using hj)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨h0', h3', h4'⟩
        have hv : ∀ r : ℕ, x ≠ mkI (j.1 + r) → x.1 ≠ (j.1 + r) % 6 :=
          fun r hr heq => hr (Fin.ext (by dsimp [mkI]; rw [hmod6]; exact heq))
        have := hv 0 (by simpa using h0')
        have := hv 1 hne1
        have := hv 2 hne2
        have := hv 3 h3'
        have := hv 4 h4'
        have := hv 5 hne5
        have hxlt : x.1 < 6 := hL6_eq ▸ x.2
        have hjlt : j.1 < 6 := hL6_eq ▸ j.2
        omega
      have hnot_both : ¬ (mkI (j.1 + 3) ∈ attachSet G c a ∧ mkI (j.1 + 4) ∈ attachSet G c a) :=
        fun ⟨h3, h4⟩ => hno_consec a (j.1 + 3) h3 h4
      have hle2 : (attachSet G c a).card ≤ 2 := by
        by_cases h3 : mkI (j.1 + 3) ∈ attachSet G c a
        · have h4 : mkI (j.1 + 4) ∉ attachSet G c a := fun h4 => hnot_both ⟨h3, h4⟩
          have hsub2 : attachSet G c a ⊆ {mkI j.1, mkI (j.1 + 3)} := by
            intro x hx
            have hm := hsub hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hx h4
          exact (Finset.card_le_card hsub2).trans (Finset.card_le_two)
        · have hsub2 : attachSet G c a ⊆ {mkI j.1, mkI (j.1 + 4)} := by
            intro x hx
            have hm := hsub hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hx h3
            · exact Or.inr rfl
          exact (Finset.card_le_card hsub2).trans (Finset.card_le_two)
      omega
    obtain ⟨i0, hi0, hi02⟩ := hshift
    obtain ⟨b, hbi1⟩ := hex_out (i0 + 1)
    have hb1 : mkI (i0 + 1) ∈ attachSet G c b := by
      simp only [attachSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨b, Reachable.refl b, hbi1⟩
    have hdisj_ab : ¬ (G.induce {v : V | v ∉ c.support}).Reachable a b := by
      intro hreach
      have hmem : mkI (i0 + 1) ∈ attachSet G c a := by
        simp only [attachSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨b, hreach, hbi1⟩
      exact hno_consec a i0 hi0 hmem
    have hB_card : 3 ≤ (attachSet G c b).card :=
      three_le_card_attach G hconn c hlong.1 hdisc b
    -- On `C_6`, `i0 + 1 ∈ Attach b` and `|Attach b| ≥ 3` forces `i0 + 3 ∈ Attach b`!
    have hb3 : mkI (i0 + 3) ∈ attachSet G c b := by
      by_contra hnot3
      have hsub : attachSet G c b ⊆ {mkI (i0 + 1), mkI (i0 + 4), mkI (i0 + 5)} := by
        intro x hx
        have hne2 : x ≠ mkI (i0 + 2) := fun h => hno_consec b (i0 + 1) hb1 (h ▸ hx)
        have hne3 : x ≠ mkI (i0 + 3) := fun h => hnot3 (h ▸ hx)
        have hne0 : x ≠ mkI (i0 + 0) := by
          intro h
          have h01 : mkI (i0 + 0 + 1) = mkI (i0 + 1) := rfl
          exact hno_consec b (i0 + 0) (h ▸ hx) (h01 ▸ hb1)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨h1', h4', h5'⟩
        have hv : ∀ r : ℕ, x ≠ mkI (i0 + r) → x.1 ≠ (i0 + r) % 6 :=
          fun r hr heq => hr (Fin.ext (by dsimp [mkI]; rw [hmod6]; exact heq))
        have := hv 0 hne0
        have := hv 1 h1'
        have := hv 2 hne2
        have := hv 3 hne3
        have := hv 4 h4'
        have := hv 5 h5'
        have hxlt : x.1 < 6 := hL6_eq ▸ x.2
        omega
      have hnot_both : ¬ (mkI (i0 + 4) ∈ attachSet G c b ∧ mkI (i0 + 5) ∈ attachSet G c b) :=
        fun ⟨h4, h5⟩ => hno_consec b (i0 + 4) h4 h5
      have hle2 : (attachSet G c b).card ≤ 2 := by
        by_cases h4 : mkI (i0 + 4) ∈ attachSet G c b
        · have h5 : mkI (i0 + 5) ∉ attachSet G c b := fun h5 => hnot_both ⟨h4, h5⟩
          have hsub2 : attachSet G c b ⊆ {mkI (i0 + 1), mkI (i0 + 4)} := by
            intro x hx
            have hm := hsub hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hx h5
          exact (Finset.card_le_card hsub2).trans Finset.card_le_two
        · have hsub2 : attachSet G c b ⊆ {mkI (i0 + 1), mkI (i0 + 5)} := by
            intro x hx
            have hm := hsub hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hx h4
            · exact Or.inr rfl
          exact (Finset.card_le_card hsub2).trans Finset.card_le_two
      omega
    exact not_alternating_four_attach G c hlong (by omega) a b hdisj_ab i0 ⟨hi0, hb1, hi02, hb3⟩
  · -- Case `c.length = 7`: any independent set of size `≥ 3` on `C_7` has a shift `{i0, i0+2, i0+4}`.
    have hmod7 : ∀ m : ℕ, m % c.length = m % 7 := fun m => congrArg (m % ·) hL7_eq
    have hshift : ∃ i0 : ℕ, mkI i0 ∈ attachSet G c a ∧ mkI (i0 + 2) ∈ attachSet G c a ∧
        mkI (i0 + 4) ∈ attachSet G c a := by
      have hneA : (attachSet G c a).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hneA
      have hj0 : mkI j.1 ∈ attachSet G c a := by simpa [mkI, Nat.mod_eq_of_lt j.2] using hj
      -- Every element of `Attach a` lies in `{j, j+2, j+3, j+4, j+5}`, with no two consecutive.
      have hsub : attachSet G c a ⊆ {mkI j.1, mkI (j.1 + 2), mkI (j.1 + 3), mkI (j.1 + 4), mkI (j.1 + 5)} := by
        intro x hx
        have hne1 : x ≠ mkI (j.1 + 1) := fun h => hno_consec a j.1 hj0 (h ▸ hx)
        have hne6 : x ≠ mkI (j.1 + 6) := by
          intro h
          have h67 : mkI (j.1 + 6 + 1) = mkI j.1 := by
            apply Fin.ext; dsimp [mkI]; rw [hmod7, hmod7]; omega
          exact hno_consec a (j.1 + 6) (h ▸ hx) (h67 ▸ hj0)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨h0', h2', h3', h4', h5'⟩
        have hv : ∀ r : ℕ, x ≠ mkI (j.1 + r) → x.1 ≠ (j.1 + r) % 7 :=
          fun r hr heq => hr (Fin.ext (by dsimp [mkI]; rw [hmod7]; exact heq))
        have := hv 0 (by simpa using h0')
        have := hv 1 hne1
        have := hv 2 h2'
        have := hv 3 h3'
        have := hv 4 h4'
        have := hv 5 h5'
        have := hv 6 hne6
        have hxlt : x.1 < 7 := hL7_eq ▸ x.2
        have hjlt : j.1 < 7 := hL7_eq ▸ j.2
        omega
      by_cases h2 : mkI (j.1 + 2) ∈ attachSet G c a
      · by_cases h4 : mkI (j.1 + 4) ∈ attachSet G c a
        · exact ⟨j.1, hj0, h2, h4⟩
        · have h5 : mkI (j.1 + 5) ∈ attachSet G c a := by
            by_contra hnot5
            have h3 : mkI (j.1 + 3) ∉ attachSet G c a := hno_consec a (j.1 + 2) h2
            have hsub2 : attachSet G c a ⊆ {mkI j.1, mkI (j.1 + 2)} := by
              intro x hx
              have hm := hsub hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
              rcases hm with rfl | rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd hx h3
              · exact absurd hx h4
              · exact absurd hx hnot5
            have := (Finset.card_le_card hsub2).trans Finset.card_le_two
            omega
          -- `{j+5, j, j+2}` is `{i0, i0+2, i0+4}` with `i0 = j + 5`!
          have heq1 : mkI (j.1 + 5 + 2) = mkI j.1 := by apply Fin.ext; dsimp [mkI]; rw [hmod7, hmod7]; omega
          have heq2 : mkI (j.1 + 5 + 4) = mkI (j.1 + 2) := by apply Fin.ext; dsimp [mkI]; rw [hmod7, hmod7]; omega
          exact ⟨j.1 + 5, h5, heq1 ▸ hj0, heq2 ▸ h2⟩
      · -- `j + 2 ∉ Attach a`, so `Attach a ⊆ {j, j+3, j+4, j+5}`, forcing BOTH `j+3` and `j+5`!
        have h3 : mkI (j.1 + 3) ∈ attachSet G c a := by
          by_contra hnot3
          have hnot45 : ¬ (mkI (j.1 + 4) ∈ attachSet G c a ∧ mkI (j.1 + 5) ∈ attachSet G c a) :=
            fun ⟨h4, h5⟩ => hno_consec a (j.1 + 4) h4 h5
          by_cases h4 : mkI (j.1 + 4) ∈ attachSet G c a
          · have h5 : mkI (j.1 + 5) ∉ attachSet G c a := fun h5 => hnot45 ⟨h4, h5⟩
            have hsub2 : attachSet G c a ⊆ {mkI j.1, mkI (j.1 + 4)} := by
              intro x hx; have hm := hsub hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
              rcases hm with rfl | rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd hx h2
              · exact absurd hx hnot3
              · exact Or.inr rfl
              · exact absurd hx h5
            have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
          · have hsub2 : attachSet G c a ⊆ {mkI j.1, mkI (j.1 + 5)} := by
              intro x hx; have hm := hsub hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
              rcases hm with rfl | rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd hx h2
              · exact absurd hx hnot3
              · exact absurd hx h4
              · exact Or.inr rfl
            have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
        have h4 : mkI (j.1 + 4) ∉ attachSet G c a := hno_consec a (j.1 + 3) h3
        have h5 : mkI (j.1 + 5) ∈ attachSet G c a := by
          by_contra hnot5
          have hsub2 : attachSet G c a ⊆ {mkI j.1, mkI (j.1 + 3)} := by
            intro x hx; have hm := hsub hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hx h2
            · exact Or.inr rfl
            · exact absurd hx h4
            · exact absurd hx hnot5
          have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
        -- `{j+3, j+5, j}` is `{i0, i0+2, i0+4}` with `i0 = j + 3`!
        have heq1 : mkI (j.1 + 3 + 2) = mkI (j.1 + 5) := rfl
        have heq2 : mkI (j.1 + 3 + 4) = mkI j.1 := by apply Fin.ext; dsimp [mkI]; rw [hmod7, hmod7]; omega
        exact ⟨j.1 + 3, h3, heq1 ▸ h5, heq2 ▸ hj0⟩
    obtain ⟨i0, hi0, hi02, _hi04⟩ := hshift
    obtain ⟨b, hbi1⟩ := hex_out (i0 + 1)
    have hb1 : mkI (i0 + 1) ∈ attachSet G c b := by
      simp only [attachSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨b, Reachable.refl b, hbi1⟩
    have hdisj_ab : ¬ (G.induce {v : V | v ∉ c.support}).Reachable a b := by
      intro hreach
      have hmem : mkI (i0 + 1) ∈ attachSet G c a := by
        simp only [attachSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨b, hreach, hbi1⟩
      exact hno_consec a i0 hi0 hmem
    have hB_card : 3 ≤ (attachSet G c b).card :=
      three_le_card_attach G hconn c hlong.1 hdisc b
    -- On `C_7`, `i0 + 1 ∈ Attach b` and `|Attach b| ≥ 3` forces either `i0 + 3 ∈ Attach b` or `i0 + 6 ∈ Attach b`!
    by_cases hb3 : mkI (i0 + 3) ∈ attachSet G c b
    · exact not_alternating_four_attach G c hlong (by omega) a b hdisj_ab i0 ⟨hi0, hb1, hi02, hb3⟩
    · have hb6 : mkI (i0 + 6) ∈ attachSet G c b := by
        by_contra hnot6
        have hsub : attachSet G c b ⊆ {mkI (i0 + 1), mkI (i0 + 4), mkI (i0 + 5)} := by
          intro x hx
          have hne0 : x ≠ mkI (i0 + 0) := by
            intro h
            exact hno_consec b (i0 + 0) (h ▸ hx) hb1
          have hne2 : x ≠ mkI (i0 + 2) := fun h => hno_consec b (i0 + 1) hb1 (h ▸ hx)
          have hne3 : x ≠ mkI (i0 + 3) := fun h => hb3 (h ▸ hx)
          have hne6 : x ≠ mkI (i0 + 6) := fun h => hnot6 (h ▸ hx)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨h1', h4', h5'⟩
          have hv : ∀ r : ℕ, x ≠ mkI (i0 + r) → x.1 ≠ (i0 + r) % 7 :=
            fun r hr heq => hr (Fin.ext (by dsimp [mkI]; rw [hmod7]; exact heq))
          have := hv 0 hne0
          have := hv 1 h1'
          have := hv 2 hne2
          have := hv 3 hne3
          have := hv 4 h4'
          have := hv 5 h5'
          have := hv 6 hne6
          have hxlt : x.1 < 7 := hL7_eq ▸ x.2
          omega
        have hnot45 : ¬ (mkI (i0 + 4) ∈ attachSet G c b ∧ mkI (i0 + 5) ∈ attachSet G c b) :=
          fun ⟨h4, h5⟩ => hno_consec b (i0 + 4) h4 h5
        have hle2 : (attachSet G c b).card ≤ 2 := by
          by_cases h4 : mkI (i0 + 4) ∈ attachSet G c b
          · have h5 : mkI (i0 + 5) ∉ attachSet G c b := fun h5 => hnot45 ⟨h4, h5⟩
            have hsub2 : attachSet G c b ⊆ {mkI (i0 + 1), mkI (i0 + 4)} := by
              intro x hx; have hm := hsub hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
              rcases hm with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd hx h5
            exact (Finset.card_le_card hsub2).trans Finset.card_le_two
          · have hsub2 : attachSet G c b ⊆ {mkI (i0 + 1), mkI (i0 + 5)} := by
              intro x hx; have hm := hsub hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
              rcases hm with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd hx h4
              · exact Or.inr rfl
            exact (Finset.card_le_card hsub2).trans Finset.card_le_two
        omega
      -- Now `i0 + 6 (b), i0 + 7 (= i0) (a), i0 + 8 (= i0 + 1) (b), i0 + 9 (= i0 + 2) (a)` alternates `b, a, b, a`!
      have heq7 : mkI (i0 + 6 + 1) = mkI i0 := by apply Fin.ext; dsimp [mkI]; rw [hmod7, hmod7]; omega
      have heq8 : mkI (i0 + 6 + 2) = mkI (i0 + 1) := by apply Fin.ext; dsimp [mkI]; rw [hmod7, hmod7]; omega
      have heq9 : mkI (i0 + 6 + 3) = mkI (i0 + 2) := by apply Fin.ext; dsimp [mkI]; rw [hmod7, hmod7]; omega
      exact not_alternating_four_attach G c hlong (by omega) b a
        (fun h => hdisj_ab h.symm) (i0 + 6) ⟨hb6, heq7 ▸ hi0, heq8 ▸ hb1, heq9 ▸ hi02⟩

/-! ### Part 4: Reduced hypotheses and main theorem -/

/-- `H1`: Disconnected off-cycle subgraph with at least one isolated off-cycle vertex and
`8 ≤ c.length`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsKConnected G 3 →
    ∀ (u : V) (c : G.Walk u u), IsLongestCycle c →
      8 ≤ c.length →
      (∃ v : V, v ∉ c.support) →
      ¬ (G.induce {v : V | v ∉ c.support}).Connected →
      (∃ v : V, v ∉ c.support ∧ ∀ w : V, w ∉ c.support → ¬ G.Adj v w) →
      HasChord c

/-- `H2`: Disconnected off-cycle subgraph where every off-cycle component has size at least `2`
and `8 ≤ c.length`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsKConnected G 3 →
    ∀ (u : V) (c : G.Walk u u), IsLongestCycle c →
      8 ≤ c.length →
      (∃ v : V, v ∉ c.support) →
      ¬ (G.induce {v : V | v ∉ c.support}).Connected →
      (∀ v : V, v ∉ c.support → ∃ w : V, w ∉ c.support ∧ G.Adj v w) →
      HasChord c

theorem main : H1 → H2 → OMA.R_opg_chords_of_longest_cycles_R4.H2 := by
  intro h1 h2 V _ G hconn u c hlong hne hdisc
  by_cases hch : HasChord c
  · exact hch
  · have h8 : 8 ≤ c.length :=
      eight_le_length_of_chordless_disconnected G hconn c hlong hch hne hdisc
    by_cases hiso : ∃ v : V, v ∉ c.support ∧ ∀ w : V, w ∉ c.support → ¬ G.Adj v w
    · exact h1 V G hconn u c hlong h8 hne hdisc hiso
    · have hno_iso : ∀ v : V, v ∉ c.support → ∃ w : V, w ∉ c.support ∧ G.Adj v w := by
        intro v hv
        by_contra hnone
        push Not at hnone
        exact hiso ⟨v, hv, hnone⟩
      exact h2 V G hconn u c hlong h8 hne hdisc hno_iso

end OMA.R_opg_chords_of_longest_cycles_R4_H2_R1
