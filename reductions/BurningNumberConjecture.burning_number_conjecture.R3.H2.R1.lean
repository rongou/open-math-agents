import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R3

-- Reduction BurningNumberConjecture.burning_number_conjecture.R3.H2.R1 of step BurningNumberConjecture.burning_number_conjecture.R3.H2
-- Credit: @Eloitor

namespace OMA.R_BurningNumberConjecture_burning_number_conjecture_R3_H2_R1

/-
# Burning numbers via minimal trees and connected cores

We also prove the integer bound unconditionally for n ≤ 13, and a cover in k
rounds for k ≥ 3 and n ≤ k(k+1)/2 + 3.

Use k rounds on graphs with at most k² vertices. If this fails, take the least
such k, pass to a spanning tree and minimize the leaf count on that vertex type.
A first failure would satisfy all of the following.

* At least four rounds and a vertex of degree at least three. In the
  three-round case a first fire there leaves at most three vertices, whose
  separation in a counterexample would require a larger second layer.
* More than (k-1)² + k vertices. Peel the descendants of a vertex k-1 steps
  above a deepest point. They fit in the first ball and number at least k.
* No two leaves share a neighbour. Replacing two such leaves by a two-edge
  path decreases the leaf count, and any cover of the new tree transfers back.
* More than (k-1)² + 1 internal vertices. Delete the leaves, then remove a
  non-cut vertex of the interior. Only its possible leaf neighbour can be
  farther than one from the remaining core, so the final fire suffices for it.
* After any p ignitions, a connected core of at most m² vertices can be
  burned in the next m rounds, where 2 ≤ m < k. With s = k - p - m, more
  than s vertices must escape both the prefix fires and the s-neighbourhood
  of the core. Otherwise ignite the exceptions individually.

The remaining cases split at k leaves. In the first there are enough rounds
to assign one per leaf. In the second the leaf count is between k and 2k-3.
-/

open SimpleGraph BurningNumberConjecture

variable {V : Type} {T : SimpleGraph V}

/-- One can reserve the last s rounds for a set of at most s exceptions. -/
lemma enumerate_outliers [Fintype V] (U : Set V) (x : V) {s : ℕ} (h : U.ncard ≤ s) :
    ∃ f : Fin s → V, ∀ v ∈ U, ∃ i, f i = v := by
  classical
  have hc : Fintype.card U ≤ s := by
    rwa [Set.ncard_eq_toFinset_card', Set.toFinset_card] at h
  let e := Fintype.equivFin U
  refine ⟨fun i => if hi : i.val < Fintype.card U then (e.symm ⟨i.val, hi⟩).val else x, ?_⟩
  intro v hv
  let j := e ⟨v, hv⟩
  refine ⟨Fin.castLE hc j, ?_⟩
  change (if hj : j.val < Fintype.card U then (e.symm ⟨j.val, hj⟩).val else x) = v
  rw [dif_pos j.isLt]
  exact congrArg Subtype.val (e.symm_apply_apply ⟨v, hv⟩)

lemma core_dist {C : Set V} (hC : (T.induce C).Connected) (u v : C) :
    T.dist u.val v.val ≤ (T.induce C).dist u v := by
  obtain ⟨w, hw⟩ := hC.exists_walk_length_eq_dist u v
  have h := dist_le (w.map (show T.induce C →g T from ⟨Subtype.val, fun {_ _} h => h⟩))
  rw [Walk.length_map, hw] at h
  exact h

/-- Use a prefix of p fires, then burn a connected part C recursively, then
ignite the outliers while the middle fires spread s more steps. -/
lemma extend_cover [Fintype V] (ht : T.Connected) {p m s : ℕ} (a : Fin p → V) {C : Set V}
    (hC : (T.induce C).Connected) (b : Fin m → C) (hb : IsBurningSequence (T.induce C) b)
    (hu : {v | (∀ i, p + m + s ≤ T.dist (a i) v + i.val) ∧
      ∀ u ∈ C, s < T.dist u v}.ncard ≤ s) :
    ∃ f : Fin (p + m + s) → V, IsBurningSequence T f := by
  obtain ⟨e, he⟩ := enumerate_outliers _ (Classical.choice ht.nonempty) hu
  refine ⟨Fin.append (Fin.append a (fun i => (b i).val)) e, fun v => ?_⟩
  by_cases ha : ∃ i, T.dist (a i) v + i.val < p + m + s
  · obtain ⟨i, hi⟩ := ha
    refine ⟨Fin.castAdd s (Fin.castAdd m i), ht _ _, ?_⟩
    rw [Fin.append_left, Fin.append_left]
    exact hi
  by_cases hc : ∃ u ∈ C, T.dist u v ≤ s
  · obtain ⟨u, hu', hd⟩ := hc
    obtain ⟨i, _, hi⟩ := hb ⟨u, hu'⟩
    have h₁ := core_dist hC (b i) ⟨u, hu'⟩
    have h₂ := ht.dist_triangle (u := (b i).val) (v := u) (w := v)
    refine ⟨Fin.castAdd s (Fin.natAdd p i), ht _ _, ?_⟩
    rw [Fin.append_left, Fin.append_right]
    change T.dist (b i).val v + (p + i.val) < p + m + s
    change T.dist (b i).val u ≤ _ at h₁
    omega
  push Not at ha hc
  obtain ⟨i, hi⟩ := he v ⟨ha, hc⟩
  refine ⟨Fin.natAdd (p + m) i, ht _ _, ?_⟩
  rw [Fin.append_right, hi, dist_self, zero_add]
  exact (Fin.natAdd (p + m) i).isLt

/-- Distances along a shortest walk. -/
lemma along (ht : T.Connected) {x y : V} (p : T.Walk x y) (hp : p.length = T.dist x y)
    (i : ℕ) (hi : i ≤ T.dist x y) :
    T.dist x (p.getVert i) = i ∧ T.dist (p.getVert i) y = T.dist x y - i := by
  have ha := dist_le (p.take i)
  have hb := dist_le (p.drop i)
  rw [Walk.take_length, hp, inf_eq_left.mpr hi] at ha
  rw [Walk.drop_length, hp] at hb
  have := ht.dist_triangle (u := x) (v := p.getVert i) (w := y)
  omega

/-- Root paths to vertices outside the descendants of z stay outside. -/
lemma outside_connected (ht : T.Connected) {o z : V} (hz : 0 < T.dist o z) :
    (T.induce {v | T.dist o v < T.dist o z + T.dist z v}).Connected := by
  let C := {v | T.dist o v < T.dist o z + T.dist z v}
  have ho : o ∈ C := by
    change T.dist o o < _
    rw [dist_self]
    omega
  have hr (v : C) : (T.induce C).Reachable ⟨o, ho⟩ v := by
    obtain ⟨p, hp⟩ := ht.exists_walk_length_eq_dist o v.val
    have hs (w : V) (hw : w ∈ p.support) : w ∈ C := by
      classical
      have ha := dist_le (p.takeUntil w hw)
      have hb := dist_le (p.dropUntil w hw)
      have hc := ht.dist_triangle (u := z) (v := w) (w := v.val)
      have hv : T.dist o v.val < T.dist o z + T.dist z v.val := v.property
      change T.dist o w < _
      have hlen : (p.takeUntil w hw).length + (p.dropUntil w hw).length = p.length := by
        rw [← Walk.length_append, Walk.take_spec]
      omega
    exact ⟨p.induce C hs⟩
  have : Nonempty C := ⟨⟨o, ho⟩⟩
  exact ⟨fun u v => (hr u).symm.trans (hr v)⟩

/-- The branch cut r edges above a deepest point has at least r+1 vertices. -/
lemma peel [Fintype V] (ht : T.Connected) {o : V} {r : ℕ} (h : ∃ v, r < T.dist o v) :
    ∃ (z : V) (C : Set V), (T.induce C).Connected ∧
      C.ncard + (r + 1) ≤ Fintype.card V ∧ ∀ v ∉ C, T.dist z v ≤ r := by
  classical
  have := ht.nonempty
  obtain ⟨x, _, hx⟩ := Finset.univ.exists_max_image (T.dist o) Finset.univ_nonempty
  obtain ⟨v, hv⟩ := h
  have hd := hx v (Finset.mem_univ _)
  obtain ⟨p, hp⟩ := ht.exists_walk_length_eq_dist o x
  let z := p.getVert (T.dist o x - r)
  obtain ⟨ho, hz⟩ : T.dist o z = T.dist o x - r ∧ T.dist z x = r := by
    simpa [z, Nat.sub_sub_self (show r ≤ T.dist o x by omega)] using
      along ht p hp (T.dist o x - r) (Nat.sub_le _ _)
  let C := {y | T.dist o y < T.dist o z + T.dist z y}
  refine ⟨z, C, outside_connected ht (by omega), ?_, ?_⟩
  · obtain ⟨q, hq⟩ := ht.exists_walk_length_eq_dist z x
    have hh (i : Fin (r + 1)) := along ht q hq i.val (by omega)
    have hm (i : Fin (r + 1)) : q.getVert i.val ∈ Cᶜ := by
      have htri := ht.dist_triangle (u := o) (v := q.getVert i.val) (w := x)
      have := hh i
      change ¬ T.dist o (q.getVert i.val) < _
      omega
    let f : Fin (r + 1) → ↥(Cᶜ : Set V) := fun i => ⟨_, hm i⟩
    have hf : Function.Injective f := by
      intro i j hij
      have he : q.getVert i.val = q.getVert j.val := congrArg Subtype.val hij
      exact Fin.ext (by rw [← (hh i).1, he, (hh j).1])
    have hcard := Fintype.card_le_of_injective f hf
    rw [Fintype.card_fin] at hcard
    have hsum := Set.ncard_add_ncard_compl C
    rw [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card' Cᶜ, Set.toFinset_card] at hsum
    omega
  · intro y hy
    have := hx y (Finset.mem_univ _)
    change ¬ T.dist o y < _ at hy
    omega

/-- A uniform guarantee for m fires extends by m+1 vertices with one
additional fire. No acyclicity assumption is needed. -/
lemma add_round [Fintype V] (ht : T.Connected) {m N : ℕ}
    (ih : ∀ (W : Type) [Fintype W] (G : SimpleGraph W), G.Connected →
      Fintype.card W ≤ N → ∃ f : Fin m → W, IsBurningSequence G f)
    (hn : Fintype.card V ≤ N + (m+1)) :
    ∃ f : Fin (m+1) → V, IsBurningSequence T f := by
  classical
  let o := Classical.choice ht.nonempty
  by_cases h : ∃ v, m < T.dist o v
  · obtain ⟨z, C, hC, hc, hz⟩ := peel ht h
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card] at hc
    obtain ⟨b, hb⟩ := ih C (T.induce C) hC (by omega)
    rw [Nat.add_comm m 1]
    refine extend_cover ht (p := 1) (s := 0) (fun _ => z) hC b hb ?_
    by_contra! hpos
    obtain ⟨v, ha, hv⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
    have hnv : v ∉ C := fun hmem => (lt_irrefl 0) (by simpa using hv v hmem)
    have h₁ : 1 + m + 0 ≤ T.dist z v + 0 := ha 0
    have := hz v hnv
    omega
  · push Not at h
    exact ⟨fun _ => o, fun v => ⟨0, ht o v, by simpa using Nat.lt_succ_of_le (h v)⟩⟩

/-- Internal vertices dominate a connected graph as soon as there is one.
A shortest walk to a fixed internal vertex takes a leaf into the interior. -/
lemma near_internal (ht : T.Connected) {x : V} (hx : ¬ (T.neighborSet x).Subsingleton)
    (v : V) : ∃ u, ¬ (T.neighborSet u).Subsingleton ∧ T.dist u v ≤ 1 := by
  by_cases hv : v = x
  · exact ⟨x, hx, by simp [hv]⟩
  obtain ⟨p, hp, _⟩ := ht.exists_path_of_dist v x
  have ha := p.adj_snd (Walk.not_nil_of_ne hv)
  refine ⟨p.snd, ?_, (dist_eq_one_iff_adj.mpr ha.symm).le⟩
  intro hh
  have hn : p.snd ≠ x := fun h => hx (h ▸ hh)
  exact hp.isTrail.not_mem_support_of_subsingleton_neighborSet ha.ne.symm hn hh
    (p.getVert_mem_support 1)

lemma internal_of_far (ht : T.Connected) {x y : V} (h : 1 < T.dist x y) :
    ∃ u, ¬ (T.neighborSet u).Subsingleton := by
  obtain ⟨p, hp, hd⟩ := ht.exists_path_of_dist x y
  obtain ⟨ha, hb⟩ := along ht p hd 1 (by omega)
  refine ⟨p.getVert 1, fun hs =>
    hp.isTrail.not_mem_support_of_subsingleton_neighborSet ?_ ?_ hs (p.getVert_mem_support 1)⟩
  · intro he
    rw [he, dist_self] at ha
    omega
  · intro he
    rw [he, dist_self] at hb
    omega

/-- In a first obstruction there are too many outliers for every choice
of prefix and connected core. -/
lemma obstruction [Fintype V] (ht : T.Connected) {k : ℕ}
    (ih : ∀ m < k, ∀ (W : Type) [Fintype W] (G : SimpleGraph W), G.Connected →
      Fintype.card W ≤ m ^ 2 → ∃ f : Fin m → W, IsBurningSequence G f)
    (hbad : ¬ ∃ f : Fin k → V, IsBurningSequence T f)
    (p m s : ℕ) (hk : p + m + s = k) (hm : m < k)
    (a : Fin p → V) (C : Set V) (hC : (T.induce C).Connected) (hsize : C.ncard ≤ m ^ 2) :
    s < {v | (∀ i, k ≤ T.dist (a i) v + i.val) ∧ ∀ u ∈ C, s < T.dist u v}.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card] at hsize
  obtain ⟨b, hb⟩ := ih m hm C (T.induce C) hC hsize
  subst k
  exact lt_of_not_ge fun h => hbad (extend_cover ht a hC b hb h)

/-- Both the remainder after a first fire and the interior must exceed
the square bound for one fewer round. -/
lemma obstruction_bounds [Fintype V] (ht : T.Connected) {r : ℕ}
    (ih : ∀ (W : Type) [Fintype W] (G : SimpleGraph W), G.Connected →
      Fintype.card W ≤ r^2 → ∃ f : Fin r → W, IsBurningSequence G f)
    (hbad : ¬ ∃ f : Fin (r + 1) → V, IsBurningSequence T f)
    (hobs : ∀ p m s : ℕ, p + m + s = r + 1 → m < r + 1 →
      ∀ (a : Fin p → V) (C : Set V), (T.induce C).Connected → C.ncard ≤ m ^ 2 →
        s < {v | (∀ i, r + 1 ≤ T.dist (a i) v + i.val) ∧ ∀ u ∈ C, s < T.dist u v}.ncard)
    (hn : Fintype.card V ≤ (r + 1)^2) :
    2 ≤ r ∧ r^2 + (r + 1) < Fintype.card V ∧
    {v | (T.neighborSet v).Subsingleton}.ncard + r^2 < Fintype.card V := by
  classical
  have far (o : V) : ∃ v, r < T.dist o v := by
    by_contra! h
    exact hbad ⟨fun _ => o, fun v => ⟨0, ht o v, by simpa using Nat.lt_succ_of_le (h v)⟩⟩
  let o := Classical.choice ht.nonempty
  have hsize : r^2 + (r+1) < Fintype.card V :=
    lt_of_not_ge (fun h => hbad (add_round ht ih h))
  have hr : 1 ≤ r := by nlinarith
  obtain ⟨v, hv⟩ := far o
  obtain ⟨x, hx⟩ := internal_of_far ht (hr.trans_lt hv)
  let I := {v | ¬ (T.neighborSet v).Subsingleton}
  have : Nonempty I := ⟨⟨x, hx⟩⟩
  have hI : (T.induce I).Connected :=
    ⟨ht.preconnected.induce_of_degree_eq_one fun _ hv => not_not.mp hv⟩
  have hI' : r^2 < I.ncard := by
    by_contra! he
    have hu := hobs 0 r 1 (by omega) (by omega) Fin.elim0 I hI he
    obtain ⟨w, _, hw⟩ := Set.nonempty_of_ncard_ne_zero (show _ ≠ 0 from (Nat.zero_lt_of_lt hu).ne')
    obtain ⟨u, hu', hd⟩ := near_internal ht hx w
    exact (hw u hu').not_ge hd
  have hsum := Set.ncard_add_ncard_compl {v | (T.neighborSet v).Subsingleton}
  rw [Nat.card_eq_fintype_card] at hsum
  change _ + I.ncard = _ at hsum
  refine ⟨?_, by omega, by omega⟩
  by_contra! h
  have hr' : r = 1 := by omega
  subst r
  norm_num at hn
  have hsmall : ({x} ∪ T.neighborSet x : Set V).ncard ≥ 3 := by
    have hne : 2 ≤ (T.neighborSet x).ncard := by
      by_contra! he
      exact hx (Set.ncard_le_one_iff_subsingleton.mp (by omega))
    rw [Set.singleton_union, Set.ncard_insert_of_notMem (by simp)]
    omega
  let U := ({x} ∪ T.neighborSet x : Set V)
  have hu := Set.ncard_add_ncard_compl U
  rw [Nat.card_eq_fintype_card] at hu
  obtain ⟨e, he⟩ := enumerate_outliers Uᶜ x (s := 1) (by change U.ncard ≥ 3 at hsmall; omega)
  apply hbad
  refine ⟨Fin.append (fun _ : Fin 1 => x) e, fun y => ?_⟩
  by_cases hy : y ∈ U
  · refine ⟨0, ht _ _, ?_⟩
    change T.dist x y + 0 < 2
    rcases hy with hy | hy
    · have hxy : y = x := hy
      simp [hxy]
    · rw [dist_eq_one_iff_adj.mpr hy]
      omega
  · obtain ⟨i, hi⟩ := he y hy
    refine ⟨Fin.natAdd 1 i, ht _ _, ?_⟩
    rw [Fin.append_right, hi, dist_self, zero_add]
    exact (Fin.natAdd 1 i).isLt

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/BurningNumberConjecture.burning_number_conjecture.R1.lean#L40-L49 (via LTS Wiki)
lemma walk_transfer {V W : Type} {G : SimpleGraph V} {G' : SimpleGraph W} (f : W → V)
    (hf : ∀ a b, G'.Adj a b → G.Adj (f a) (f b) ∨ f a = f b) {a b : W} (p : G'.Walk a b) :
    ∃ q : G.Walk (f a) (f b), q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨Walk.nil, le_rfl⟩
  | cons h p ih =>
    obtain ⟨q, hq⟩ := ih
    rcases hf _ _ h with h' | h'
    · exact ⟨Walk.cons h' q, by simp only [Walk.length_cons]; omega⟩
    · exact ⟨q.copy h'.symm rfl, by simp only [Walk.length_copy, Walk.length_cons]; omega⟩

/-- Replace two leaves at u by the path u-y-x. -/
lemma move_tree (ht : T.IsTree) {x y u : V} (hne : x ≠ y)
    (hx : ∀ v, T.Adj x v ↔ v = u) (hy : T.Adj y u) :
    (T.deleteIncidenceSet x ⊔ edge x y).IsTree := by
  classical
  let S := T.deleteIncidenceSet x
  let H := S ⊔ edge x y
  have hxu := (hx u).mpr rfl
  have hxy : H.Adj x y := Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
  have hyu : H.Adj y u :=
    Or.inl (deleteIncidenceSet_adj.mpr ⟨hy, hne.symm, hxu.ne.symm⟩)
  have hn : ¬ S.Reachable x y := by
    intro hr
    obtain ⟨v, hv⟩ := hr.nonempty_neighborSet_left hne
    exact (deleteIncidenceSet_adj.mp hv).2.1 rfl
  refine ⟨?_, (ht.isAcyclic.anti (T.deleteIncidenceSet_le x)).sup_edge_of_not_reachable hn⟩
  let f (v : V) := if v = x then u else v
  have hh (a b : V) (hab : T.Adj a b) : H.Adj (f a) (f b) ∨ f a = f b := by
    by_cases ha : a = x
    · subst a
      rw [(hx b).mp hab]
      simp [f]
    by_cases hb : b = x
    · subst b
      rw [(hx a).mp hab.symm]
      simp [f]
    simp only [f, if_neg ha, if_neg hb]
    exact Or.inl (Or.inl (deleteIncidenceSet_adj.mpr ⟨hab, ha, hb⟩))
  have hr (a : V) : H.Reachable a (f a) := by
    by_cases ha : a = x
    · subst a
      simpa [f] using hxy.reachable.trans hyu.reachable
    · simp [f, ha]
  have := ht.connected.nonempty
  refine ⟨fun a b => ?_⟩
  obtain ⟨p⟩ := ht.connected a b
  obtain ⟨q, _⟩ := walk_transfer f hh p
  exact (hr a).trans (q.reachable.trans (hr b).symm)

/-- There are three useful maps back to T. Collapse the pair onto u, x or y. -/
lemma collapse_dist {x y u : V} (hx : ∀ v, T.Adj x v ↔ v = u)
    (hy : ∀ v, T.Adj y v ↔ v = u)
    (hh : (T.deleteIncidenceSet x ⊔ edge x y).Connected)
    (w : V) (hw : w = u ∨ w = x ∨ w = y) (a b : V) [DecidableEq V] :
    T.dist (if a = x ∨ a = y then w else a) (if b = x ∨ b = y then w else b) ≤
      (T.deleteIncidenceSet x ⊔ edge x y).dist a b := by
  let H := T.deleteIncidenceSet x ⊔ edge x y
  let f (v : V) := if v = x ∨ v = y then w else v
  have hxu := (hx u).mpr rfl
  have hyu := (hy u).mpr rfl
  have hw' : T.Adj w u ∨ w = u := by
    rcases hw with rfl | rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl hxu
    · exact Or.inl hyu
  have hf (i j : V) (h : H.Adj i j) : T.Adj (f i) (f j) ∨ f i = f j := by
    rcases h with h | h
    · obtain ⟨hij, hi, hj⟩ := deleteIncidenceSet_adj.mp h
      by_cases hiy : i = y
      · subst i
        rw [(hy j).mp hij]
        simpa [f, hxu.ne.symm, hyu.ne.symm] using hw'
      by_cases hjy : j = y
      · subst j
        rw [(hy i).mp hij.symm]
        simp only [f, if_pos (Or.inr (rfl : y = y) : y = x ∨ y = y),
          if_neg (not_or.mpr ⟨hxu.ne.symm, hyu.ne.symm⟩)]
        exact hw'.imp Adj.symm Eq.symm
      simpa [f, hi, hj, hiy, hjy] using Or.inl (b := i = j) hij
    · rcases ((edge_adj ..).mp h).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [f]
  obtain ⟨p, hp⟩ := hh.exists_walk_length_eq_dist a b
  obtain ⟨q, hq⟩ := walk_transfer f hf p
  exact (dist_le q).trans (hq.trans_eq hp)

lemma move_transfer (ht : T.IsTree) {x y u : V} (hne : x ≠ y)
    (hx : ∀ v, T.Adj x v ↔ v = u) (hy : ∀ v, T.Adj y v ↔ v = u)
    {k : ℕ} (a : Fin k → V)
    (ha : IsBurningSequence (T.deleteIncidenceSet x ⊔ edge x y) a) :
    ∃ b : Fin k → V, IsBurningSequence T b := by
  classical
  let H := T.deleteIncidenceSet x ⊔ edge x y
  have hh : H.Connected := (move_tree ht hne hx ((hy u).mpr rfl)).connected
  let b (i : Fin k) := if i.val + 1 < k ∧ (a i = x ∨ a i = y) then u else a i
  refine ⟨b, fun v => ?_⟩
  obtain ⟨i, _, hi⟩ := ha v
  refine ⟨i, ht.connected _ _, ?_⟩
  change H.dist (a i) v + i.val < k at hi
  by_cases hr : i.val + 1 < k
  · by_cases hc : a i = x ∨ a i = y
    · have hb : b i = u := if_pos ⟨hr, hc⟩
      rw [hb]
      by_cases hv : v = x ∨ v = y
      · have hd : T.dist u v = 1 := by
          apply dist_eq_one_iff_adj.mpr
          rcases hv with rfl | rfl
          · exact ((hx u).mpr rfl).symm
          · exact ((hy u).mpr rfl).symm
        omega
      · have hd := collapse_dist hx hy hh u (Or.inl rfl) (a i) v
        rw [if_pos hc, if_neg hv] at hd
        exact lt_of_le_of_lt (Nat.add_le_add_right hd _) hi
    · have hb : b i = a i := if_neg fun h => hc h.2
      rw [hb]
      have hd : T.dist (a i) v ≤ H.dist (a i) v := by
        by_cases hv : v = x ∨ v = y
        · have hd := collapse_dist hx hy hh v (Or.inr hv) (a i) v
          rwa [if_neg hc, if_pos hv] at hd
        · have hd := collapse_dist hx hy hh u (Or.inl rfl) (a i) v
          rwa [if_neg hc, if_neg hv] at hd
      exact lt_of_le_of_lt (Nat.add_le_add_right hd _) hi
  · have hb : b i = a i := if_neg fun h => hr h.1
    have he : a i = v := hh.dist_eq_zero_iff.mp (by omega)
    rw [hb, he, dist_self, zero_add]
    exact i.isLt

lemma move_fewer [Fintype V] (ht : T.IsTree) {x y u : V} (hne : x ≠ y)
    (hx : ∀ v, T.Adj x v ↔ v = u) (hy : ∀ v, T.Adj y v ↔ v = u)
    {w : V} (hw : 2 < T.dist u w) :
    {v | ((T.deleteIncidenceSet x ⊔ edge x y).neighborSet v).Subsingleton}.ncard <
      {v | (T.neighborSet v).Subsingleton}.ncard := by
  let H := T.deleteIncidenceSet x ⊔ edge x y
  have hxu := (hx u).mpr rfl
  have hyu := (hy u).mpr rfl
  have hyu' : H.Adj y u :=
    Or.inl (deleteIncidenceSet_adj.mpr ⟨hyu, hne.symm, hxu.ne.symm⟩)
  have hyx' : H.Adj y x := Or.inr ((edge_adj ..).mpr ⟨Or.inr ⟨rfl, rfl⟩, hne.symm⟩)
  have hy' : ¬ (H.neighborSet y).Subsingleton := fun h => hxu.ne (h hyx' hyu')
  have hu' : ¬ (H.neighborSet u).Subsingleton := by
    obtain ⟨p, hp, hd⟩ := ht.connected.exists_path_of_dist u w
    have hu := p.adj_snd (Walk.not_nil_of_ne (show u ≠ w from fun h => by simp [h] at hw))
    have hi (z : V) (hz : ∀ v, T.Adj z v ↔ v = u) : p.snd ≠ z := by
      intro he
      have hzw : z ≠ w := by
        intro e
        rw [← e, dist_eq_one_iff_adj.mpr ((hz u).mpr rfl).symm] at hw
        omega
      have hs : (T.neighborSet z).Subsingleton := fun a ha b hb =>
        ((hz a).mp ha).trans ((hz b).mp hb).symm
      exact hp.isTrail.not_mem_support_of_subsingleton_neighborSet ((hz u).mpr rfl).ne hzw hs
        (he ▸ (show p.snd ∈ p.support from p.getVert_mem_support 1))
    have hu' : H.Adj u p.snd :=
      Or.inl (deleteIncidenceSet_adj.mpr ⟨hu, hxu.ne.symm, hi x hx⟩)
    exact fun h => hi y hy (h hu' hyu'.symm)
  refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
  constructor
  · intro v hv
    have hvu : v ≠ u := fun h => hu' (h ▸ hv)
    by_cases hvx : v = x
    · subst v
      exact fun a ha b hb => ((hx a).mp ha).trans ((hx b).mp hb).symm
    have hsub : T.neighborSet v ⊆ H.neighborSet v := by
      intro a ha
      have hva : T.Adj v a := ha
      exact Or.inl (deleteIncidenceSet_adj.mpr
        ⟨hva, hvx, fun e => hvu ((hx v).mp (e ▸ hva.symm))⟩)
    exact fun a ha b hb => hv (hsub ha) (hsub hb)
  · intro h
    exact hy' (h (show (T.neighborSet y).Subsingleton from fun a ha b hb =>
      ((hy a).mp ha).trans ((hy b).mp hb).symm))

/-- Among trees on this vertex type failing the same budget, minimize the number
of leaves. No pair in the minimizing tree can have the same parent. -/
lemma no_cherries [Fintype V] (ht : T.IsTree) {r : ℕ} (hr : 2 ≤ r)
    (hbad : ¬ ∃ a : Fin (r + 1) → V, IsBurningSequence T a)
    (hmin : ∀ H : SimpleGraph V, H.IsTree →
      (¬ ∃ a : Fin (r + 1) → V, IsBurningSequence H a) →
      {v | (T.neighborSet v).Subsingleton}.ncard ≤
      {v | (H.neighborSet v).Subsingleton}.ncard)
    (u x y : V) (hx : ∀ v, T.Adj x v ↔ v = u) (hy : ∀ v, T.Adj y v ↔ v = u) :
    x = y := by
  by_contra hne
  have hw : ∃ w, 2 < T.dist u w := by
    by_contra! h
    apply hbad
    refine ⟨fun _ => u, fun v => ⟨0, ht.connected _ _, ?_⟩⟩
    change T.dist u v + 0 < r + 1
    have := h v
    omega
  obtain ⟨w, hw⟩ := hw
  refine (move_fewer ht hne hx hy hw).not_ge (hmin _ (move_tree ht hne hx ((hy u).mpr rfl)) ?_)
  rintro ⟨a, ha⟩
  exact hbad (move_transfer ht hne hx hy a ha)

lemma trim_one [Fintype V] {I : Set V} (hI : (T.induce I).Connected) (h2 : 1 < I.ncard) :
    ∃ (w : V) (C : Set V), w ∈ I ∧ (T.induce C).Connected ∧
      C.ncard + 1 = I.ncard ∧ (∀ v, v ∈ C ↔ v ∈ I ∧ v ≠ w) ∧
      ∃ z ∈ C, T.Adj w z := by
  classical
  have : Nontrivial I := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card] at h2
    exact Fintype.one_lt_card_iff_nontrivial.mp h2
  obtain ⟨w, hw⟩ := hI.exists_connected_induce_compl_singleton_of_finite_nontrivial
  let C := I \ {w.val}
  let f : ((T.induce I).induce {w}ᶜ) →g (T.induce C) :=
    ⟨fun v => ⟨v.val.val, v.val.property, fun e => v.property (Subtype.ext e)⟩,
      fun {_ _} h => h⟩
  have hs : Function.Surjective f := by
    rintro ⟨v, hv, hn⟩
    exact ⟨⟨⟨v, hv⟩, fun e => hn (congrArg Subtype.val (show (⟨v, hv⟩ : I) = w from e))⟩, rfl⟩
  refine ⟨w.val, C, w.property, hw.map f hs, ?_, fun _ => Iff.rfl, ?_⟩
  · have he : insert w.val C = I := by
      ext v
      simp only [C, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      have := w.property
      grind
    conv_rhs => rw [← he]
    rw [Set.ncard_insert_of_notMem (by simp [C])]
  · obtain ⟨z, hz⟩ := (hI.preconnected w (Classical.choice hw.nonempty).val).nonempty_neighborSet_left
      (fun he => (Classical.choice hw.nonempty).property he.symm)
    exact ⟨z.val, ⟨z.property, fun e => (show (T.induce I).Adj w z from hz).ne
      (Subtype.ext (Eq.symm e))⟩, hz⟩

/-- The extra last ignition pays for one more vertex of the core when no
two leaves share a neighbour. -/
lemma sharp_leaf_bound [Fintype V] (ht : T.Connected) {r : ℕ} (hr : 2 ≤ r)
    (hL : {v | (T.neighborSet v).Subsingleton}.ncard + r^2 < Fintype.card V)
    (hpair : ∀ u x y : V, (∀ v, T.Adj x v ↔ v = u) → (∀ v, T.Adj y v ↔ v = u) → x = y)
    (hobs : ∀ p m s : ℕ, p + m + s = r + 1 → m < r + 1 →
      ∀ (a : Fin p → V) (C : Set V), (T.induce C).Connected → C.ncard ≤ m ^ 2 →
        s < {v | (∀ i, r + 1 ≤ T.dist (a i) v + i.val) ∧ ∀ u ∈ C, s < T.dist u v}.ncard) :
    {v | (T.neighborSet v).Subsingleton}.ncard + r^2 + 1 < Fintype.card V := by
  let I := {v | ¬ (T.neighborSet v).Subsingleton}
  have hsum := Set.ncard_add_ncard_compl {v | (T.neighborSet v).Subsingleton}
  rw [Nat.card_eq_fintype_card] at hsum
  change _ + I.ncard = _ at hsum
  have h2 : 1 < I.ncard := by nlinarith
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (Nat.zero_lt_of_lt h2).ne'
  have : Nonempty I := ⟨⟨x, hx⟩⟩
  have hI : (T.induce I).Connected :=
    ⟨ht.preconnected.induce_of_degree_eq_one fun _ hv => not_not.mp hv⟩
  obtain ⟨w, C, hw, hC, hc, hmem, z, hz, hwz⟩ := trim_one hI h2
  by_contra! h
  have hu := hobs 0 r 1 (by omega) (by omega) Fin.elim0 C hC (by omega)
  have leaf (a : V) (ha : ∀ u ∈ C, 1 < T.dist u a) : ∀ v, T.Adj a v ↔ v = w := by
    have han : a ≠ w := by
      intro e
      have := ha z hz
      rw [e, dist_eq_one_iff_adj.mpr hwz.symm] at this
      omega
    have hna : a ∉ C := fun h => by simpa using ha a h
    have hsa : (T.neighborSet a).Subsingleton := by
      by_contra he
      exact hna ((hmem a).mpr ⟨he, han⟩)
    obtain ⟨v, hv, hd⟩ := near_internal ht hx a
    have hvw : v = w := by
      by_contra he
      exact (ha v ((hmem v).mpr ⟨hv, he⟩)).not_ge hd
    subst v
    have haw := (dist_eq_one_iff_adj.mp (show T.dist w a = 1 from
      le_antisymm hd (ht.pos_dist_of_ne han.symm))).symm
    exact fun t => ⟨fun h => hsa h haw, fun h => h.symm ▸ haw⟩
  exact hu.not_ge (Set.ncard_le_one_iff_subsingleton.mpr
    (fun a ha b hb => hpair w a b (leaf a ha.2) (leaf b hb.2)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/BurningNumberConjecture.burning_number_conjecture.R1.lean#L220-L274 (via LTS Wiki)
lemma extend [Fintype V] {G : SimpleGraph V} (hc : G.Connected)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 2)
    {u w : V} (p : G.Walk u w) (hp : p.IsPath) {v : V} (hv : v ∉ p.support) :
    ∃ (u' w' : V) (q : G.Walk u' w'), q.IsPath ∧ q.length = p.length + 1 := by
  obtain ⟨r⟩ := hc.preconnected u v
  obtain ⟨d, -, hd1, hd2⟩ :=
    r.exists_boundary_dart {x | x ∈ p.support} p.start_mem_support hv
  have hd2' : d.snd ∉ p.support := hd2
  obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp hd1
  have hab : G.Adj d.fst d.snd := d.adj
  rcases Nat.lt_or_ge i p.length with hlt | hge
  · rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      rw [Walk.getVert_zero] at hi
      have hadj : G.Adj d.snd u := by rw [hi]; exact hab.symm
      exact ⟨d.snd, w, Walk.cons hadj p, (Walk.cons_isPath_iff _ _).mpr ⟨hp, hd2'⟩, by simp⟩
    · exfalso
      have hx : G.Adj d.fst (p.getVert (i - 1)) := by
        have h := p.adj_getVert_succ (i := i - 1) (by omega)
        rw [Nat.sub_add_cancel hpos, hi] at h
        exact h.symm
      have hy : G.Adj d.fst (p.getVert (i + 1)) := by
        have h := p.adj_getVert_succ (i := i) hlt
        rwa [hi] at h
      have hxy : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
        intro h
        have := hp.getVert_injOn (show i - 1 ∈ {j | j ≤ p.length} by
          simp only [Set.mem_ofPred_eq]; omega)
          (show i + 1 ∈ {j | j ≤ p.length} by simp only [Set.mem_ofPred_eq]; omega) h
        omega
      have hxs : p.getVert (i - 1) ∈ p.support :=
        Walk.mem_support_iff_exists_getVert.mpr ⟨i - 1, rfl, by omega⟩
      have hys : p.getVert (i + 1) ∈ p.support :=
        Walk.mem_support_iff_exists_getVert.mpr ⟨i + 1, rfl, by omega⟩
      have hxb : p.getVert (i - 1) ≠ d.snd := fun h => hd2' (h ▸ hxs)
      have hyb : p.getVert (i + 1) ≠ d.snd := fun h => hd2' (h ▸ hys)
      have h3 : ({p.getVert (i - 1), p.getVert (i + 1), d.snd} : Set V).ncard = 3 :=
        Set.ncard_eq_three.mpr ⟨_, _, _, hxy, hxb, hyb, rfl⟩
      have hsub : ({p.getVert (i - 1), p.getVert (i + 1), d.snd} : Set V) ⊆
          G.neighborSet d.fst := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact hx
        · exact hy
        · exact hab
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      have := hdeg d.fst
      omega
  · have hiw : i = p.length := by omega
    subst hiw
    rw [Walk.getVert_length] at hi
    have hadj : G.Adj d.snd w := by rw [hi]; exact hab.symm
    refine ⟨d.snd, u, Walk.cons hadj p.reverse, (Walk.cons_isPath_iff _ _).mpr
      ⟨hp.reverse, by simpa [Walk.support_reverse] using hd2'⟩, by simp⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/BurningNumberConjecture.burning_number_conjecture.R1.lean#L277-L295 (via LTS Wiki)
lemma exists_ham [Fintype V] {G : SimpleGraph V} (hc : G.Connected)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 2) :
    ∃ (u w : V) (p : G.Walk u w), p.IsPath ∧ ∀ v, v ∈ p.support := by
  by_contra hno
  push Not at hno
  have key : ∀ m : ℕ, ∃ (u w : V) (p : G.Walk u w), p.IsPath ∧ p.length = m := by
    intro m
    induction m with
    | zero =>
      obtain ⟨u⟩ := hc.nonempty
      exact ⟨u, u, Walk.nil, Walk.IsPath.nil, rfl⟩
    | succ m ih =>
      obtain ⟨u, w, p, hp, hl⟩ := ih
      obtain ⟨v, hv⟩ := hno u w p hp
      obtain ⟨u', w', q, hq, hql⟩ := extend hc hdeg p hp hv
      exact ⟨u', w', q, hq, by omega⟩
  obtain ⟨u, w, p, hp, hl⟩ := key (Fintype.card V)
  have := hp.length_lt
  omega

lemma walk_span (ht : T.Connected) {x y : V} (p : T.Walk x y)
    (i j : ℕ) (h : i ≤ j) :
    T.dist (p.getVert i) (p.getVert j) ≤ j - i := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hstep : T.dist (p.getVert j) (p.getVert (j+1)) ≤ 1 := by
      by_cases hl : j < p.length
      · exact (dist_eq_one_iff_adj.mpr (p.adj_getVert_succ hl)).le
      · rw [p.getVert_of_length_le (by omega : p.length ≤ j),
          p.getVert_of_length_le (by omega : p.length ≤ j+1)]
        simp
    have := ht.dist_triangle (u := p.getVert i) (v := p.getVert j) (w := p.getVert (j+1))
    omega

lemma walk_blocks (ht : T.Connected) {x y : V} (p : T.Walk x y) (m : ℕ) :
    ∃ a : Fin m → V, ∀ j < m^2, ∃ i, T.dist (a i) (p.getVert j) + i.val < m := by
  induction m with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ m ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨Fin.cons (p.getVert (m^2 + m)) a, fun j hj => ?_⟩
    by_cases h : j < m^2
    · obtain ⟨i, hi⟩ := ha j h
      refine ⟨i.succ, ?_⟩
      rw [Fin.cons_succ, Fin.val_succ]
      omega
    · refine ⟨0, ?_⟩
      rw [Fin.cons_zero, Fin.val_zero]
      have he : (m + 1)^2 = m^2 + m + m + 1 := by ring
      rcases le_total j (m^2 + m) with h' | h'
      · rw [dist_comm]
        have := walk_span ht p _ _ h'
        omega
      · have := walk_span ht p _ _ h'
        omega

lemma branch_point [Fintype V] (ht : T.Connected) {k : ℕ} (hn : Fintype.card V ≤ k^2)
    (hbad : ¬ ∃ f : Fin k → V, IsBurningSequence T f) :
    ∃ u, 3 ≤ (T.neighborSet u).ncard := by
  by_contra! h
  obtain ⟨x, y, p, hp, hall⟩ := exists_ham ht (fun v => Nat.le_of_lt_succ (h v))
  obtain ⟨a, ha⟩ := walk_blocks ht p k
  apply hbad
  refine ⟨a, fun v => ?_⟩
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp (hall v)
  obtain ⟨i, hi⟩ := ha j (lt_of_le_of_lt hj (lt_of_lt_of_le hp.length_lt hn))
  exact ⟨i, ht _ _, hi⟩

lemma second_layer [Fintype V] (ht : T.IsTree) {c : V} (hc : 3 ≤ (T.neighborSet c).ncard)
    (hpair : ∀ u x y : V, (∀ v, T.Adj x v ↔ v = u) → (∀ v, T.Adj y v ↔ v = u) → x = y) :
    2 ≤ {v | T.dist c v = 2}.ncard := by
  classical
  let L := {v | T.Adj c v ∧ (T.neighborSet v).Subsingleton}
  have hl : L.Subsingleton := by
    intro x hx y hy
    exact hpair c x y
      (fun v => ⟨fun h => hx.2 h hx.1.symm, fun h => h.symm ▸ hx.1.symm⟩)
      (fun v => ⟨fun h => hy.2 h hy.1.symm, fun h => h.symm ▸ hy.1.symm⟩)
  let A := T.neighborSet c \ L
  have ha : 2 ≤ A.ncard := by
    have := Set.ncard_le_one_iff_subsingleton.mpr hl
    have hs : A.ncard + L.ncard = (T.neighborSet c).ncard :=
      Set.ncard_sdiff_add_ncard_of_subset (fun _ hv => hv.1)
    omega
  have hex (v : V) (hv : v ∈ A) : ∃ w, T.Adj v w ∧ c ≠ w := by
    by_contra! h
    exact hv.2 ⟨hv.1, fun a ha b hb => (h a ha).symm.trans (h b hb)⟩
  have : Nonempty V := ht.connected.nonempty
  choose! f hf using hex
  refine ha.trans (Set.ncard_le_ncard_of_injOn f ?_ ?_)
  · intro v hv
    have hd := ht.dist_eq_dist_add_one_of_adj c (hf v hv).1
    have hp := ht.connected.pos_dist_of_ne (hf v hv).2
    have he := dist_eq_one_iff_adj.mpr (show T.Adj c v from hv.1)
    change T.dist c (f v) = 2
    omega
  · have hp (v : V) (hv : v ∈ A) :
        (Walk.cons (show T.Adj c v from hv.1) (Walk.cons (hf v hv).1 .nil)).IsPath := by
      have ha : T.Adj c v := hv.1
      simp [Walk.cons_isPath_iff, ha.ne, (hf v hv).2, (hf v hv).1.ne]
    intro a ha b hb hab
    have hpa := hp a ha
    have hpb := hp b hb
    let p : T.Walk c (f a) := .cons ha.1 (.cons (hf a ha).1 .nil)
    let q : T.Walk c (f b) := .cons hb.1 (.cons (hf b hb).1 .nil)
    have he : p.copy rfl hab = q :=
      (ht.existsUnique_path c (f b)).unique ((Walk.isPath_copy p rfl hab).mpr hpa) hpb
    have he' := congrArg (fun w : T.Walk c (f b) => w.getVert 1) he
    change (p.copy rfl hab).getVert 1 = q.getVert 1 at he'
    rw [Walk.getVert_copy] at he'
    exact he'

/-- In a bad three-round instance, at least two vertices must escape any
two initial fires. -/
lemma two_escape [Fintype V] (ht : T.Connected)
    (hbad : ¬ ∃ a : Fin 3 → V, IsBurningSequence T a) (c z : V) :
    1 < {v | 2 < T.dist c v ∧ 1 < T.dist z v}.ncard := by
  by_contra! h
  obtain ⟨e, he⟩ := enumerate_outliers _ c h
  apply hbad
  refine ⟨![c, z, e 0], fun v => ?_⟩
  by_cases hc : T.dist c v ≤ 2
  · exact ⟨0, ht _ _, by change T.dist c v + 0 < 3; omega⟩
  by_cases hz : T.dist z v ≤ 1
  · exact ⟨1, ht _ _, by change T.dist z v + 1 < 3; omega⟩
  obtain ⟨i, hi⟩ := he v ⟨by omega, by omega⟩
  rw [Subsingleton.elim i 0] at hi
  refine ⟨2, ht _ _, ?_⟩
  change T.dist (e 0) v + 2 < 3
  simp [hi]

/-- Around a branch vertex with at most one leaf neighbour, at least six
vertices burn from the first fire. If at most three escape, a failure would
force them to have three distinct parents in the second layer. -/
lemma three_rounds [Fintype V] (ht : T.IsTree) (hn : Fintype.card V ≤ 9)
    (hpair : ∀ u x y : V, (∀ v, T.Adj x v ↔ v = u) → (∀ v, T.Adj y v ↔ v = u) → x = y)
    (hbad : ¬ ∃ a : Fin 3 → V, IsBurningSequence T a) : False := by
  classical
  obtain ⟨c, hc⟩ := branch_point ht.connected (k := 3) hn hbad
  let D := {v | 2 < T.dist c v}
  let B := {v | T.dist c v = 2}
  let A := insert c (T.neighborSet c)
  have hc' : 4 ≤ A.ncard := by
    unfold A
    rw [Set.ncard_insert_of_notMem (by simp)]
    omega
  have hb : 2 ≤ B.ncard := second_layer ht hc hpair
  have hsum : A.ncard + B.ncard + D.ncard ≤ 9 := by
    have hab : Disjoint A B := by
      rw [Set.disjoint_left]
      rintro v (hv | hv) (h : T.dist c v = 2)
      · subst v
        simp at h
      · rw [dist_eq_one_iff_adj.mpr hv] at h
        omega
    have had : Disjoint (A ∪ B) D := by
      rw [Set.disjoint_left]
      rintro v ((hv | hv) | hv) (h : 2 < T.dist c v)
      · subst v
        simp at h
      · rw [dist_eq_one_iff_adj.mpr hv] at h
        omega
      · exact h.ne (Eq.symm hv)
    have h := Set.ncard_le_ncard (Set.subset_univ (A ∪ B ∪ D))
    rw [Set.ncard_union_eq had, Set.ncard_union_eq hab, Set.ncard_univ,
      Nat.card_eq_fintype_card] at h
    exact h.trans hn
  have hsep (z : V) : D.ncard ≥ 2 + {v ∈ D | T.dist z v ≤ 1}.ncard := by
    let E := {v ∈ D | T.dist z v ≤ 1}
    have he : (D \ E).ncard + E.ncard = D.ncard :=
      Set.ncard_sdiff_add_ncard_of_subset (fun _ hv => hv.1)
    have hi : {v | 2 < T.dist c v ∧ 1 < T.dist z v} ⊆ D \ E :=
      fun v hv => ⟨hv.1, fun h => hv.2.not_ge h.2⟩
    have hg := (two_escape ht.connected hbad c z).trans_le (Set.ncard_le_ncard hi)
    change 2 + E.ncard ≤ D.ncard
    omega
  have small (z : V) : {v ∈ D | T.dist z v ≤ 1}.Subsingleton := by
    have := hsep z
    exact Set.ncard_le_one_iff_subsingleton.mp (by omega)
  have parent (v : V) (hv : v ∈ D) : ∃ w ∈ B, T.Adj w v := by
    have hv' : 2 < T.dist c v := hv
    obtain ⟨p, hp⟩ := ht.connected.exists_walk_length_eq_dist c v
    let w := p.getVert (T.dist c v - 1)
    obtain ⟨hw, hw'⟩ := along ht.connected p hp (T.dist c v - 1) (Nat.sub_le _ _)
    have he : T.dist w v = 1 := hw'.trans (by omega)
    refine ⟨w, ?_, dist_eq_one_iff_adj.mp he⟩
    have hno : w ∉ D := by
      intro h
      have h' : w = v := small w ⟨h, by simp⟩ ⟨hv, he.le⟩
      simp [h'] at he
    change ¬ 2 < T.dist c w at hno
    change T.dist c w = 2
    change T.dist c w = _ at hw
    omega
  have : Nonempty V := ht.connected.nonempty
  choose! f hf using parent
  have hi : D.ncard ≤ B.ncard := by
    refine Set.ncard_le_ncard_of_injOn f (fun a ha => (hf a ha).1) ?_
    intro a ha b hb hab
    apply small (f a)
    · exact ⟨ha, (dist_eq_one_iff_adj.mpr (hf a ha).2).le⟩
    · exact ⟨hb, by rw [hab]; exact (dist_eq_one_iff_adj.mpr (hf b hb).2).le⟩
  obtain ⟨v, hv, _⟩ := Set.nonempty_of_ncard_ne_zero (Nat.zero_lt_of_lt (two_escape ht.connected hbad c c)).ne'
  have hpos : 0 < {w ∈ D | T.dist v w ≤ 1}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv, by simp⟩
  have := hsep v
  omega

/-- The sparse case. The tree has fewer leaves than available rounds. -/
def H1 : Prop :=
  ∀ (k : ℕ) (V : Type) [Fintype V] (T : SimpleGraph V), T.IsTree → 4 ≤ k →
    (∃ u, 3 ≤ (T.neighborSet u).ncard) →
    (k - 1)^2 + k < Fintype.card V → Fintype.card V ≤ k^2 →
    {v | (T.neighborSet v).Subsingleton}.ncard < k →
    (∀ u x y : V, (∀ v, T.Adj x v ↔ v = u) → (∀ v, T.Adj y v ↔ v = u) → x = y) →
    (∀ p m s : ℕ, p + m + s = k → 2 ≤ m → m < k →
      ∀ (a : Fin p → V) (C : Set V), (T.induce C).Connected → C.ncard ≤ m ^ 2 →
        s < {v | (∀ i, k ≤ T.dist (a i) v + i.val) ∧ ∀ u ∈ C, s < T.dist u v}.ncard) →
    ∃ f : Fin k → V, IsBurningSequence T f

/-- At least k leaves, all with distinct neighbours, and at most
n - (k-1)^2 - 2 leaves (in particular, at most 2k-3). -/
def H2 : Prop :=
  ∀ (k : ℕ) (V : Type) [Fintype V] (T : SimpleGraph V), T.IsTree → 4 ≤ k →
    (∃ u, 3 ≤ (T.neighborSet u).ncard) →
    k ≤ {v | (T.neighborSet v).Subsingleton}.ncard →
    {v | (T.neighborSet v).Subsingleton}.ncard + (k - 1)^2 + 1 < Fintype.card V →
    Fintype.card V ≤ k^2 →
    (∀ u x y : V, (∀ v, T.Adj x v ↔ v = u) → (∀ v, T.Adj y v ↔ v = u) → x = y) →
    (∀ p m s : ℕ, p + m + s = k → 2 ≤ m → m < k →
      ∀ (a : Fin p → V) (C : Set V), (T.induce C).Connected → C.ncard ≤ m ^ 2 →
        s < {v | (∀ i, k ≤ T.dist (a i) v + i.val) ∧ ∀ u ∈ C, s < T.dist u v}.ncard) →
    ∃ f : Fin k → V, IsBurningSequence T f

lemma square_cover (k : ℕ) (hlarge : 4 ≤ k → H1 ∧ H2) :
    ∀ (W : Type) [Fintype W] (G : SimpleGraph W), G.Connected →
      Fintype.card W ≤ k^2 → ∃ f : Fin k → W, IsBurningSequence G f := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro W _ G hg hn
    have := hg.nonempty
    cases k with
    | zero =>
      have := Fintype.card_pos (α := W)
      simp at hn
    | succ r =>
      obtain ⟨S, hs, htree⟩ := hg.exists_isTree_le
      suffices h : ∃ f : Fin (r + 1) → W, IsBurningSequence S f by
        obtain ⟨f, hf⟩ := h
        refine ⟨f, fun v => ?_⟩
        obtain ⟨i, hi, hd⟩ := hf v
        exact ⟨i, hg _ _, lt_of_le_of_lt (Nat.add_le_add_right (hi.dist_anti hs) _) hd⟩
      by_contra hb
      let F := {H : SimpleGraph W | H.IsTree ∧ ¬ ∃ f : Fin (r + 1) → W, IsBurningSequence H f}
      let L (H : SimpleGraph W) := {v | (H.neighborSet v).Subsingleton}.ncard
      have hF : F.toFinset.Nonempty := ⟨S, Set.mem_toFinset.mpr ⟨htree, hb⟩⟩
      obtain ⟨A, hA, hmin⟩ := F.toFinset.exists_min_image L hF
      obtain ⟨ht, hbad⟩ := Set.mem_toFinset.mp hA
      have hprev (m : ℕ) (hm : m < r + 1) := ih m hm (fun h => hlarge (by omega))
      have hobs := obstruction ht.connected hprev hbad
      obtain ⟨hr, hsize, hl⟩ := obstruction_bounds ht.connected (hprev r (by omega)) hbad hobs hn
      have hpair := no_cherries ht hr hbad (fun H hH h => hmin H (Set.mem_toFinset.mpr ⟨hH, h⟩))
      have hs' := sharp_leaf_bound ht.connected hr hl hpair hobs
      have hk : 4 ≤ r + 1 := by
        by_contra! he
        have : r = 2 := by omega
        subst r
        exact three_rounds ht hn hpair hbad
      obtain ⟨h₁, h₂⟩ := hlarge hk
      have hdeg := branch_point ht.connected hn hbad
      apply hbad
      rcases lt_or_ge (L A) (r + 1) with hlo | hhi
      · exact h₁ (r + 1) W A ht hk hdeg hsize hn hlo hpair (fun p m s he _ => hobs p m s he)
      · exact h₂ (r + 1) W A ht hk hdeg hhi hs' hn hpair (fun p m s he _ => hobs p m s he)

/-- Unconditional upper bound starting at nine vertices in three rounds. -/
lemma triangular_cover (k : ℕ) (hk : 3 ≤ k) :
    ∀ (W : Type) [Fintype W] (G : SimpleGraph W), G.Connected →
      Fintype.card W ≤ k * (k + 1) / 2 + 3 →
      ∃ f : Fin k → W, IsBurningSequence G f := by
  induction k, hk using Nat.le_induction with
  | base => exact square_cover 3 (by omega)
  | succ k hk ih =>
    intro W _ G hg hn
    apply add_round hg ih
    rw [show (k+1) * (k+1+1) = k * (k+1) + 2 * (k+1) by ring] at hn
    omega

/-- The requested integer bound for every connected graph through order 13. -/
theorem small_order [Fintype V] (ht : T.Connected) (hn : Fintype.card V ≤ 13) :
    burningNumber T ≤ Nat.sqrt (Fintype.card V - 1) + 1 := by
  let k := Nat.sqrt (Fintype.card V - 1) + 1
  have hs : Fintype.card V ≤ k^2 := by
    have h := Nat.lt_succ_sqrt' (Fintype.card V - 1)
    rw [Nat.succ_eq_add_one] at h
    unfold k
    omega
  by_cases h : 4 ≤ k
  · exact (show burningNumber T ≤ 4 from
      Nat.sInf_le (triangular_cover 4 (by decide) V T ht hn)).trans h
  · exact Nat.sInf_le (square_cover k (by omega) V T ht hs)

theorem main : H1 → H2 → OMA.R_BurningNumberConjecture_burning_number_conjecture_R3.H2 := by
  intro h₁ h₂ W _ G hg
  have hn := Nat.lt_succ_sqrt' (Fintype.card W - 1)
  rw [Nat.succ_eq_add_one] at hn
  exact Nat.sInf_le (square_cover _ (fun _ => ⟨h₁, h₂⟩) W G hg (by omega))

end OMA.R_BurningNumberConjecture_burning_number_conjecture_R3_H2_R1
