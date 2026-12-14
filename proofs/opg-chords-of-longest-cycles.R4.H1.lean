import OMAReductions.R_opg_chords_of_longest_cycles_R4

/-!
# Proof of `opg-chords-of-longest-cycles.R4.H1`

If `G` is a `3`-connected finite graph, `c` is a longest cycle of `G`, and the induced subgraph on
`V \ V(c)` is connected, then `c` has a chord.

Proof: suppose `c` is chordless. Since every vertex of `G` has degree at least `3` and a chordless
cycle contains at most two neighbours of any cycle vertex, every vertex of `c` has a neighbour
outside `c`. In particular, two consecutive vertices `u, y` of `c` have neighbours `a, b ∉ V(c)`.
Since `G[V \ V(c)]` is connected, there is a simple path `q` in `G - V(c)` from `a` to `b`.
Replacing the edge `u - y` of `c` by the detour `u - a - q - b - y` produces a simple cycle of
length `c.length + 1 + q.length > c.length`, contradicting the maximality of `c`.
-/

namespace OMA.Proof_opg_chords_of_longest_cycles_R4_H1

open OMA.S_opg_chords_of_longest_cycles
open OMA.R_opg_chords_of_longest_cycles_R4
open SimpleGraph

/-- Indexing into a walk's support matches `Walk.getVert`. -/
private lemma walk_getElem_support {V : Type} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (i : ℕ) (hi : i < w.support.length),
      w.support[i]'hi = w.getVert i
  | _, _, .nil, 0, _ => rfl
  | _, _, .nil, _ + 1, hi => by simp at hi
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .cons _ w', i + 1, hi => by
      simp only [Walk.support_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
      exact walk_getElem_support w' i (by simpa [Walk.support_cons] using hi)

/-- Any closed walk of length at least `3` whose `support.tail` has no duplicates is a cycle. -/
lemma isCycle_of_three_le_length_of_tail_nodup {V : Type} {G : SimpleGraph V} {u : V}
    (w : G.Walk u u) (hlen : 3 ≤ w.length) (hnodup : w.support.tail.Nodup) :
    w.IsCycle := by
  have hne_nil : w ≠ Walk.nil := by
    intro h
    rw [h, Walk.length_nil] at hlen
    omega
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
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hgv_inj (a + 1) (b + 1) (by omega) (by omega) (by omega) (by omega) h2
      omega
    · by_cases ha0 : a = 0
      · subst ha0
        rw [hgv0] at h1
        have hb1 := hgv_inj w.length (b + 1) (by omega) le_rfl (by omega) (by omega) h1
        have hba : b = w.length - 1 := by omega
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

end OMA.Proof_opg_chords_of_longest_cycles_R4_H1

open OMA.S_opg_chords_of_longest_cycles
open OMA.R_opg_chords_of_longest_cycles_R4
open SimpleGraph

theorem OMA.solution : OMA.R_opg_chords_of_longest_cycles_R4.H1 := by
  intro V _ G hconn u c hlong _ _ hcomp
  classical
  by_contra hno
  -- Every vertex on `c` has a neighbour outside `c.support` (otherwise `c` has a chord).
  have hex_out : ∀ v : V, v ∈ c.support → ∃ a : V, G.Adj v a ∧ a ∉ c.support := by
    intro v hv
    by_contra hall
    push Not at hall
    exact hno (hasChord_of_neighbors_mem_support G u c hlong.1 v hv hall
      (min_degree_three G hconn v))
  -- Split off the first edge `u - y` of `c`.
  cases hc_eq : c with
  | nil => exact absurd hc_eq hlong.1.ne_nil
  | @cons _ y _ hxy c_rest =>
    have hc_cyc : (Walk.cons hxy c_rest).IsCycle := hc_eq ▸ hlong.1
    have hu_mem : u ∈ (Walk.cons hxy c_rest).support := Walk.start_mem_support _
    have hy_mem : y ∈ (Walk.cons hxy c_rest).support := by
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem u (Walk.start_mem_support c_rest)
    obtain ⟨a, hua, ha_out⟩ := hex_out u (hc_eq ▸ hu_mem)
    obtain ⟨b, hyb, hb_out⟩ := hex_out y (hc_eq ▸ hy_mem)
    -- Connect `a` to `b` by a simple path `q` inside `G - V(c)`.
    obtain ⟨w⟩ := hcomp ⟨a, ha_out⟩ ⟨b, hb_out⟩
    let q := w.toPath
    let hom := (Embedding.induce {v : V | v ∉ c.support} (G := G)).toHom
    let qG : G.Walk a b := q.1.map hom
    have hqG_sup : qG.support = q.1.support.map hom := Walk.support_map hom q.1
    have hqG_nodup : qG.support.Nodup := by
      rw [hqG_sup]
      exact q.2.support_nodup.map (fun _ _ h => Subtype.ext h)
    have hqG_out : ∀ z ∈ qG.support, z ∉ (Walk.cons hxy c_rest).support := by
      intro z hz
      rw [hqG_sup, List.mem_map] at hz
      rcases hz with ⟨⟨z', hz'⟩, -, rfl⟩
      exact hc_eq ▸ hz'
    -- Replace the edge `u - y` of `c` with `u - a - qG - b - y`.
    let c' : G.Walk u u := Walk.cons hua (qG.append (Walk.cons hyb.symm c_rest))
    have hc'_tail : c'.support.tail = qG.support ++ c_rest.support := by
      simp only [c', Walk.support_cons, List.tail_cons, Walk.support_append, List.tail_cons]
    have hcrest_nodup : c_rest.support.Nodup := by
      have h := hc_cyc.support_nodup
      simpa [Walk.support_cons] using h
    have hdisj : List.Disjoint qG.support c_rest.support := by
      intro z hzq hzc
      apply hqG_out z hzq
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem u hzc
    have hc'_nodup : c'.support.tail.Nodup := by
      rw [hc'_tail]
      exact List.nodup_append.mpr ⟨hqG_nodup, hcrest_nodup, fun z1 hz1 z2 hz2 h => hdisj hz1 (h ▸ hz2)⟩
    have hc'_len : c'.length = c.length + 1 + qG.length := by
      have h1 : c.length = c_rest.length + 1 := by
        rw [hc_eq, Walk.length_cons]
      have h2 : c'.length = 1 + (qG.length + (c_rest.length + 1)) := by
        simp [c', Walk.length_cons, Walk.length_append]
        omega
      omega
    have hc_ge3 : 3 ≤ c.length := hlong.1.three_le_length
    have hc'_cyc : c'.IsCycle :=
      OMA.Proof_opg_chords_of_longest_cycles_R4_H1.isCycle_of_three_le_length_of_tail_nodup
        c' (by omega) hc'_nodup
    have hle := hlong.2 u c' hc'_cyc
    omega
