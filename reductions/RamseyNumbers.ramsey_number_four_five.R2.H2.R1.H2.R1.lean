import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1

-- Reduction RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H2.R1 of step RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H2
-- Credit: @tic-top

/-!
The data `(C, N, X, Y)` glue to a `(4,5)`-graph `G` on `Fin 19 ⊕ Fin 6`: `inr 0` is the spine
end `a` (core neighbours `X`), `inr 1` is `b` (core neighbours `Y`), and `inr j.succ.succ` is
page `j` (core neighbours `N j`). Page `j` has degree `|N j| + 2` in `G`.

* Every page has `|N j| ≥ 5`: its non-neighbourhood in `G` has no `K4` and no independent
  four-set, so it has at most 17 vertices (`R(4,4) ≤ 18`).
* `H1`: a page with `|N j| = 6` is a vertex of degree 8 of a `(4,5;25)`-graph. `H1` is
  `RamseyNumbers.ramsey_number_four_five.R1.H1` (the degree-eight case) verbatim, applied to
  `G` minus that page with `T` its neighbourhood.
* `H2`: some page has `|N j| = 5` (its non-neighbourhood is a `(4,4;17)`-graph, i.e. Paley 17).
* `H3`: every page has `|N j| ≥ 7`.
-/

open SimpleGraph

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H2_R1

-- ### Small Ramsey numbers (adapted from `RamseyNumbers.ramsey_number_four_five.R2.H2.R1`)

private lemma degree_lt {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree k) (v : Fin n) : G.degree v < k := by
  by_contra! h
  apply hc.mono h (G.neighborFinset v)
  refine ⟨?_, rfl⟩
  rw [G.coe_neighborFinset, G.isClique_compl]
  exact G.isIndepSet_neighborSet_of_triangleFree hG v

/-- An explicit set of non-neighbours of `v` is smaller than `m` when `R(r, k) ≤ m`. -/
private lemma nonnbr_lt {V : Type*} [Fintype V] [DecidableEq V] {m r k : ℕ}
    (hr : RamseyNumbers.IsGraphRamsey m r k) (G : SimpleGraph V) (hG : G.CliqueFree r)
    (hc : Gᶜ.CliqueFree (k + 1)) (v : V) (M : Finset V)
    (hM : ∀ w ∈ M, w ≠ v ∧ ¬ G.Adj v w) : M.card < m := by
  classical
  by_contra! h
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin m) (s := M) (by simpa using h)
  have hv (i : Fin m) : Gᶜ.Adj v (f i) := by
    obtain ⟨h1, h2⟩ := hM (f i) (hf ⟨i, rfl⟩)
    exact (compl_adj G v (f i)).mpr ⟨h1.symm, h2⟩
  let H := G.comap f
  let e : H ↪g G := SimpleGraph.Embedding.comap f G
  let ec : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  apply hr H
  refine ⟨CliqueFree.comap e.isContained hG, ?_⟩
  intro t ht
  have hs : Gᶜ.IsNClique k (t.map f) := by
    refine ⟨?_, (Finset.card_map _).trans ht.card_eq⟩
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    exact ec.map_adj_iff.mpr (ht.isClique hi hj (fun he => hxy (congrArg f he)))
  apply hc _ (hs.insert (a := v) ?_)
  intro w hw
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
  exact hv i

private lemma nonneighbors_lt {n k m r : ℕ} (hr : RamseyNumbers.IsGraphRamsey m r k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.CliqueFree r)
    (hc : Gᶜ.CliqueFree (k + 1)) (v : Fin n) : Gᶜ.degree v < m := by
  refine nonnbr_lt hr G hG hc v _ (fun w hw => ?_)
  have h := (Gᶜ.mem_neighborFinset v w).mp hw
  exact ⟨h.ne.symm, ((compl_adj G v w).mp h).2⟩

private lemma six_works : RamseyNumbers.IsGraphRamsey 6 3 3 := by
  classical
  rintro G ⟨hG, hc⟩
  have hd := degree_lt G hG hc 0
  have hdc := degree_lt Gᶜ hc (by simpa using hG : Gᶜᶜ.CliqueFree 3) 0
  rw [G.degree_compl, Fintype.card_fin] at hdc
  omega

private lemma nine_works : RamseyNumbers.IsGraphRamsey 9 3 4 := by
  classical
  rintro G ⟨hG, hc⟩
  have hdegree (v : Fin 9) : G.degree v = 3 := by
    have hd := degree_lt G hG hc v
    have hdc := nonneighbors_lt six_works G hG hc v
    rw [G.degree_compl, Fintype.card_fin] at hdc
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp [hdegree] at hsum
  omega

private lemma eighteen_works : RamseyNumbers.IsGraphRamsey 18 4 4 := by
  classical
  rintro G ⟨ht, hi⟩
  have nine := (RamseyNumbers.IsGraphRamsey.symm 9 3 4).mp nine_works
  have lo := nonneighbors_lt nine G ht hi 0
  have hi' := nonneighbors_lt nine Gᶜ hi (by simpa using ht : Gᶜᶜ.CliqueFree 4) 0
  rw [G.degree_compl, Fintype.card_fin] at lo
  rw [Gᶜ.degree_compl, G.degree_compl, Fintype.card_fin] at hi'
  omega

private lemma send {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} (e : G ↪g H) {k : ℕ}
    {S : Finset α} (hs : G.IsNClique k S) : H.IsNClique k (S.map e.toEmbedding) := by
  refine ⟨?_, (Finset.card_map _).trans hs.card_eq⟩
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
  exact e.map_adj_iff.mpr (hs.isClique hi hj (fun h => hxy (congrArg e h)))

-- ### A vertex of degree eight

/-- A vertex of degree 8 in a `(4,5;25)`-graph contradicts the degree-eight case `R1.H1`. -/
private lemma route8 (h : ∀ (H : SimpleGraph (Fin 24)), H.CliqueFree 4 → Hᶜ.CliqueFree 5 →
      ∀ T : Finset (Fin 24), T.card = 8 →
      (∃ S ⊆ T, H.IsNClique 3 S) ∨ (∃ S : Finset (Fin 24), Disjoint S T ∧ Hᶜ.IsNClique 4 S))
    {V : Type*} [Fintype V] [DecidableEq V] (hV : Fintype.card V = 25)
    (G : SimpleGraph V) (hG4 : G.CliqueFree 4) (hG5 : Gᶜ.CliqueFree 5)
    (v : V) (T : Finset V) (hT : T.card = 8) (hTv : ∀ w, w ∈ T ↔ G.Adj v w) : False := by
  classical
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 24)
    (s := ({v}ᶜ : Finset V)) (by simp [Finset.card_compl, hV])
  have hfv (x : Fin 24) : f x ≠ v := by simpa using hf ⟨x, rfl⟩
  have hsurj : ∀ w, w ≠ v → ∃ x, f x = w := by
    have hs : Finset.univ.map f = ({v}ᶜ : Finset V) := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hw
        simpa using hfv x
      · simp [Finset.card_compl, hV]
    intro w hw
    have hw' : w ∈ Finset.univ.map f := by rw [hs]; simpa using hw
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hw'
    exact ⟨x, hx⟩
  let H := G.comap f
  let e : H ↪g G := SimpleGraph.Embedding.comap f G
  let ec : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  let T' : Finset (Fin 24) := Finset.univ.filter (fun x => G.Adj v (f x))
  have hT' : T'.card = 8 := by
    have hm : T'.map f = T := by
      ext w
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, T', hTv]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hw
        obtain ⟨x, rfl⟩ := hsurj w hw.ne.symm
        exact ⟨x, hw, rfl⟩
    rw [← hT, ← hm, Finset.card_map]
  rcases h H (CliqueFree.comap e.isContained hG4)
      (CliqueFree.comap ec.isContained hG5) T' hT' with ⟨S, hST, hS⟩ | ⟨S, hST, hS⟩
  · apply hG4 _ ((send e hS).insert (a := v) ?_)
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hw
    exact (Finset.mem_filter.mp (hST hx)).2
  · apply hG5 _ ((send ec hS).insert (a := v) ?_)
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hw
    refine (compl_adj G v (f x)).mpr ⟨(hfv x).symm, fun hadj => ?_⟩
    exact Finset.disjoint_left.mp hST hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)

-- ### The glued graph

/-- The six special vertices: `0 = a`, `1 = b`, `2..5` the pages. -/
private abbrev bk (e e' : Fin 6) : Prop := e ≠ e' ∧ (e.val < 2 ∨ e'.val < 2)

private def glue (C : SimpleGraph (Fin 19)) (E : Fin 6 → Finset (Fin 19)) :
    SimpleGraph (Fin 19 ⊕ Fin 6) where
  Adj u v := Sum.elim (fun x => Sum.elim (fun y => C.Adj x y) (fun e => x ∈ E e) v)
    (fun e => Sum.elim (fun y => y ∈ E e) (fun e' => bk e e') v) u
  symm := ⟨fun {u v} h => by
    rcases u with x | e <;> rcases v with y | e' <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h => by
    rcases u with x | e <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact h.ne rfl
    · exact h.1 rfl⟩

variable {C : SimpleGraph (Fin 19)} {E : Fin 6 → Finset (Fin 19)}

private lemma glue_cliqueFree (hC4 : C.CliqueFree 4)
    (h1 : ∀ e t, C.IsNClique 3 t → ¬ t ⊆ E e)
    (h2 : ∀ e e', bk e e' → ∀ x y, x ∈ E e → x ∈ E e' → y ∈ E e → y ∈ E e' → ¬ C.Adj x y)
    (h0 : ∀ x, x ∈ E 0 → x ∈ E 1 → False) : (glue C E).CliqueFree 4 := by
  classical
  intro S hS
  have hcard : S.toLeft.card + S.toRight.card = 4 := by
    rw [Finset.card_toLeft_add_card_toRight, hS.card_eq]
  have hL : C.IsClique (S.toLeft : Set (Fin 19)) := fun x hx y hy hxy =>
    hS.isClique (Finset.mem_toLeft.mp hx) (Finset.mem_toLeft.mp hy) (by simpa using hxy)
  have hLR : ∀ x ∈ S.toLeft, ∀ e ∈ S.toRight, x ∈ E e := fun x hx e he =>
    hS.isClique (Finset.mem_toLeft.mp hx) (Finset.mem_toRight.mp he) (by simp)
  have hR : ∀ e ∈ S.toRight, ∀ e' ∈ S.toRight, e ≠ e' → bk e e' := fun e he e' he' hne =>
    hS.isClique (Finset.mem_toRight.mp he) (Finset.mem_toRight.mp he') (by simpa using hne)
  have hP : (S.toRight.filter (fun e => 2 ≤ e.val)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun e he e' he' => ?_
    rw [Finset.mem_filter] at he he'
    by_contra hne
    have := (hR e he.1 e' he'.1 hne).2
    omega
  have hQ : (S.toRight.filter (fun e => ¬ 2 ≤ e.val)).card ≤ 2 := by
    have key : ∀ e : Fin 6, ¬ 2 ≤ e.val → e ∈ ({0, 1} : Finset (Fin 6)) := by decide
    have hsub : S.toRight.filter (fun e => ¬ 2 ≤ e.val) ⊆ ({0, 1} : Finset (Fin 6)) :=
      fun e he => key e (Finset.mem_filter.mp he).2
    exact (Finset.card_le_card hsub).trans (by decide)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := S.toRight) (fun e : Fin 6 => 2 ≤ e.val)
  have hcases : S.toRight.card = 0 ∨ S.toRight.card = 1 ∨ S.toRight.card = 2 ∨
      S.toRight.card = 3 := by omega
  rcases hcases with h | h | h | h
  · exact hC4 S.toLeft ⟨hL, by omega⟩
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp h
    exact h1 e S.toLeft ⟨hL, by omega⟩ (fun x hx => hLR x hx e (by simp [he]))
  · obtain ⟨e, e', hne, he⟩ := Finset.card_eq_two.mp h
    obtain ⟨x, y, hxy, hxyL⟩ := Finset.card_eq_two.mp (show S.toLeft.card = 2 by omega)
    have hx : x ∈ S.toLeft := by simp [hxyL]
    have hy : y ∈ S.toLeft := by simp [hxyL]
    have m1 : e ∈ S.toRight := by simp [he]
    have m2 : e' ∈ S.toRight := by simp [he]
    exact h2 e e' (hR e m1 e' m2 hne) x y (hLR x hx e m1) (hLR x hx e' m2) (hLR y hy e m1)
      (hLR y hy e' m2) (hL hx hy hxy)
  · obtain ⟨e, e', e'', h12, h13, h23, he⟩ := Finset.card_eq_three.mp h
    obtain ⟨x, hxL⟩ := Finset.card_eq_one.mp (show S.toLeft.card = 1 by omega)
    have hx : x ∈ S.toLeft := by simp [hxL]
    have m1 : e ∈ S.toRight := by simp [he]
    have m2 : e' ∈ S.toRight := by simp [he]
    have m3 : e'' ∈ S.toRight := by simp [he]
    have key : ∀ e e' e'' : Fin 6, bk e e' → bk e e'' → bk e' e'' →
        (e = 0 ∨ e' = 0 ∨ e'' = 0) ∧ (e = 1 ∨ e' = 1 ∨ e'' = 1) := by decide
    obtain ⟨k0, k1⟩ := key e e' e'' (hR e m1 e' m2 h12) (hR e m1 e'' m3 h13)
      (hR e' m2 e'' m3 h23)
    have h0R : (0 : Fin 6) ∈ S.toRight := by
      rcases k0 with k | k | k <;> rw [← k] <;> assumption
    have h1R : (1 : Fin 6) ∈ S.toRight := by
      rcases k1 with k | k | k <;> rw [← k] <;> assumption
    exact h0 x (hLR x hx 0 h0R) (hLR x hx 1 h1R)

private lemma glue_indep (hX4 : ∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t (E 0))
    (hY4 : ∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t (E 1))
    (hcov : ∀ t : Finset (Fin 19), Cᶜ.IsClique (t : Set (Fin 19)) →
      t.card + (Finset.univ.filter (fun i : Fin 4 => Disjoint t (E i.succ.succ))).card ≤ 4) :
    (glue C E)ᶜ.CliqueFree 5 := by
  classical
  intro S hS
  have hcard : S.toLeft.card + S.toRight.card = 5 := by
    rw [Finset.card_toLeft_add_card_toRight, hS.card_eq]
  have hL : Cᶜ.IsClique (S.toLeft : Set (Fin 19)) := fun x hx y hy hxy =>
    ⟨hxy, fun h => (hS.isClique (Finset.mem_toLeft.mp hx) (Finset.mem_toLeft.mp hy)
      (by simpa using hxy)).2 h⟩
  have hLR : ∀ x ∈ S.toLeft, ∀ e ∈ S.toRight, x ∉ E e := fun x hx e he h =>
    (hS.isClique (Finset.mem_toLeft.mp hx) (Finset.mem_toRight.mp he) (by simp)).2 h
  have hR : ∀ e ∈ S.toRight, ∀ e' ∈ S.toRight, e ≠ e' → ¬ bk e e' := fun e he e' he' hne h =>
    (hS.isClique (Finset.mem_toRight.mp he) (Finset.mem_toRight.mp he') (by simpa using hne)).2 h
  have only (s : Fin 6) (hs : s.val < 2) (h : s ∈ S.toRight) : S.toRight.card ≤ 1 := by
    have k : ∀ f ∈ S.toRight, f = s := fun f hf => by
      by_contra hfs
      exact hR s h f hf (Ne.symm hfs) ⟨Ne.symm hfs, Or.inl hs⟩
    exact Finset.card_le_one.mpr fun e he e' he' => by rw [k e he, k e' he']
  by_cases h0 : (0 : Fin 6) ∈ S.toRight
  · have hle1 := only 0 (by decide) h0
    have hpos : 0 < S.toRight.card := Finset.card_pos.mpr ⟨0, h0⟩
    have hL4 : S.toLeft.card = 4 := by omega
    exact hX4 S.toLeft ⟨hL, hL4⟩
      (Finset.disjoint_left.mpr fun x hx hxE => hLR x hx 0 h0 hxE)
  by_cases h1 : (1 : Fin 6) ∈ S.toRight
  · have hle1 := only 1 (by decide) h1
    have hpos : 0 < S.toRight.card := Finset.card_pos.mpr ⟨1, h1⟩
    have hL4 : S.toLeft.card = 4 := by omega
    exact hY4 S.toLeft ⟨hL, hL4⟩
      (Finset.disjoint_left.mpr fun x hx hxE => hLR x hx 1 h1 hxE)
  have hsub : S.toRight ⊆
      (Finset.univ.filter (fun i : Fin 4 => Disjoint S.toLeft (E i.succ.succ))).map
        ((Fin.succEmb 4).trans (Fin.succEmb 5)) := by
    intro e he
    rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨j, rfl⟩
    · exact absurd he h0
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · exact absurd he h1
    refine Finset.mem_map.mpr ⟨i, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.disjoint_left.mpr fun x hx hxE => hLR x hx _ he hxE
  have hle := Finset.card_le_card hsub
  rw [Finset.card_map] at hle
  have := hcov S.toLeft hL
  omega

private lemma page_nbr (j : Fin 4) (w : Fin 19 ⊕ Fin 6) :
    w ∈ (E j.succ.succ).disjSum ({0, 1} : Finset (Fin 6)) ↔
      (glue C E).Adj (.inr j.succ.succ) w := by
  rcases w with x | e
  · rw [Finset.inl_mem_disjSum]
    exact Iff.rfl
  · rw [Finset.inr_mem_disjSum]
    show e ∈ ({0, 1} : Finset (Fin 6)) ↔ bk j.succ.succ e
    revert e j
    decide

private lemma page_ge_five (hG4 : (glue C E).CliqueFree 4) (hG5 : (glue C E)ᶜ.CliqueFree 5)
    (j : Fin 4) : 5 ≤ (E j.succ.succ).card := by
  classical
  have hTv := page_nbr (C := C) (E := E) j
  have hpT : (Sum.inr j.succ.succ : Fin 19 ⊕ Fin 6) ∉
      (E j.succ.succ).disjSum ({0, 1} : Finset (Fin 6)) :=
    fun h => ((hTv _).mp h).ne rfl
  have hM : ∀ w ∈ (insert (Sum.inr j.succ.succ)
      ((E j.succ.succ).disjSum ({0, 1} : Finset (Fin 6))))ᶜ,
      w ≠ Sum.inr j.succ.succ ∧ ¬ (glue C E).Adj (Sum.inr j.succ.succ) w := by
    intro w hw
    simp only [Finset.mem_compl, Finset.mem_insert, not_or] at hw
    exact ⟨hw.1, fun h => hw.2 ((hTv w).mpr h)⟩
  have hlt := nonnbr_lt eighteen_works (glue C E) hG4 hG5 _ _ hM
  rw [Finset.card_compl, Finset.card_insert_of_notMem hpT, Finset.card_disjSum] at hlt
  have h2 : ({0, 1} : Finset (Fin 6)).card = 2 := by decide
  simp only [Fintype.card_sum, Fintype.card_fin, h2] at hlt
  omega

-- ### The split

/-- The degree-eight case of `R(4,5) = 25`: verbatim `RamseyNumbers.ramsey_number_four_five.R1.H1`. -/
def H1 : Prop :=
  ∀ (H : SimpleGraph (Fin 24)), H.CliqueFree 4 → Hᶜ.CliqueFree 5 →
    ∀ T : Finset (Fin 24), T.card = 8 →
    (∃ S ⊆ T, H.IsNClique 3 S) ∨ (∃ S : Finset (Fin 24), Disjoint S T ∧ Hᶜ.IsNClique 4 S)

/-- Some page has 5 core neighbours (degree 7; its non-neighbourhood is a `(4,4;17)`-graph). -/
def H2 : Prop :=
  ∀ (C : SimpleGraph (Fin 19)) (N : Fin 4 → Finset (Fin 19)),
    C.CliqueFree 4 → Cᶜ.CliqueFree 5 →
    (∀ i, (N i).card ≤ 13 ∧ ∀ t, C.IsNClique 3 t → ¬ t ⊆ N i) →
    (∀ v : Fin 19, ∃ i, v ∈ N i) →
    (∀ t : Finset (Fin 19), Cᶜ.IsClique t →
      t.card + (Finset.univ.filter (fun i => Disjoint t (N i))).card ≤ 4) →
    let cone := fun X : Finset (Fin 19) =>
      (∀ t, C.IsNClique 3 t → ¬ t ⊆ X) ∧
      (∀ i, C.IsIndepSet (↑(X ∩ N i) : Set (Fin 19))) ∧
      (∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t X)
    ∀ X Y : Finset (Fin 19), cone X → cone Y → Disjoint X Y →
      4 ≤ X.card → X.card ≤ 5 → X.card ≤ Y.card → Y.card ≤ 8 →
      (∀ i, (X ∩ N i).card ≤ 3 ∧ (Y ∩ N i).card ≤ 3) →
      (∀ i, 5 ≤ (N i).card ∧ (N i).card ≠ 6) → (∃ i, (N i).card = 5) → False

/-- Every page has at least 7 core neighbours. -/
def H3 : Prop :=
  ∀ (C : SimpleGraph (Fin 19)) (N : Fin 4 → Finset (Fin 19)),
    C.CliqueFree 4 → Cᶜ.CliqueFree 5 →
    (∀ i, (N i).card ≤ 13 ∧ ∀ t, C.IsNClique 3 t → ¬ t ⊆ N i) →
    (∀ v : Fin 19, ∃ i, v ∈ N i) →
    (∀ t : Finset (Fin 19), Cᶜ.IsClique t →
      t.card + (Finset.univ.filter (fun i => Disjoint t (N i))).card ≤ 4) →
    let cone := fun X : Finset (Fin 19) =>
      (∀ t, C.IsNClique 3 t → ¬ t ⊆ X) ∧
      (∀ i, C.IsIndepSet (↑(X ∩ N i) : Set (Fin 19))) ∧
      (∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t X)
    ∀ X Y : Finset (Fin 19), cone X → cone Y → Disjoint X Y →
      4 ≤ X.card → X.card ≤ 5 → X.card ≤ Y.card → Y.card ≤ 8 →
      (∀ i, (X ∩ N i).card ≤ 3 ∧ (Y ∩ N i).card ≤ 3) →
      (∀ i, 7 ≤ (N i).card) → False

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1.H2 := by
  intro h1 h2 h3 C N hC4 hC5 hN hcover hcov cone X Y hX hY hdis hXlo hXhi hXY hY8 hint
  classical
  obtain ⟨hXt, hXi, hXc⟩ := id hX
  obtain ⟨hYt, hYi, hYc⟩ := id hY
  have E0 : (Fin.cons X (Fin.cons Y N) : Fin 6 → Finset (Fin 19)) 0 = X := rfl
  have E1 : (Fin.cons X (Fin.cons Y N) : Fin 6 → Finset (Fin 19)) 1 = Y := rfl
  have Ej : ∀ j : Fin 4,
      (Fin.cons X (Fin.cons Y N) : Fin 6 → Finset (Fin 19)) j.succ.succ = N j := fun _ => rfl
  have hG4 : (glue C (Fin.cons X (Fin.cons Y N))).CliqueFree 4 := by
    apply glue_cliqueFree hC4
    · intro e t ht hsub
      rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨e, rfl⟩
      · exact hXt t ht hsub
      rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨j, rfl⟩
      · exact hYt t ht hsub
      · exact (hN j).2 t ht hsub
    · intro e e' hb x y hx hx' hy hy' hxy
      have hne : x ≠ y := hxy.ne
      rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨e, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ e' with rfl | ⟨e', rfl⟩
      · exact hb.1 rfl
      · rcases Fin.eq_zero_or_eq_succ e' with rfl | ⟨j, rfl⟩
        · exact Finset.disjoint_left.mp hdis hx hx'
        · exact hXi j (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hx, hx'⟩))
            (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hy, hy'⟩)) hne hxy
      · rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨j, rfl⟩
        · exact Finset.disjoint_left.mp hdis hx' hx
        · exact hXi j (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hx', hx⟩))
            (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hy', hy⟩)) hne hxy
      · rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨j, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ e' with rfl | ⟨j', rfl⟩
        · exact hb.1 rfl
        · exact hYi j' (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hx, hx'⟩))
            (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hy, hy'⟩)) hne hxy
        · exact hYi j (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hx', hx⟩))
            (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hy', hy⟩)) hne hxy
        · exfalso
          have := hb.2
          simp only [Fin.val_succ] at this
          omega
    · intro x hx hy
      exact Finset.disjoint_left.mp hdis hx hy
  have hG5 : (glue C (Fin.cons X (Fin.cons Y N)))ᶜ.CliqueFree 5 :=
    glue_indep (fun t ht => by rw [E0]; exact hXc t ht) (fun t ht => by rw [E1]; exact hYc t ht)
      (fun t ht => by simpa only [Ej] using hcov t ht)
  have hpage : ∀ j, 5 ≤ (N j).card := fun j => by
    simpa only [Ej] using page_ge_five hG4 hG5 j
  by_cases six : ∃ j, (N j).card = 6
  · obtain ⟨j, hj⟩ := six
    have hT : (((Fin.cons X (Fin.cons Y N) : Fin 6 → Finset (Fin 19)) j.succ.succ).disjSum
        ({0, 1} : Finset (Fin 6))).card = 8 := by
      rw [Finset.card_disjSum, Ej, hj]
      decide
    exact route8 h1 (by simp) _ hG4 hG5 _ _ hT (page_nbr j)
  by_cases five : ∃ j, (N j).card = 5
  · exact h2 C N hC4 hC5 hN hcover hcov X Y hX hY hdis hXlo hXhi hXY hY8 hint
      (fun j => ⟨hpage j, fun h => six ⟨j, h⟩⟩) five
  · refine h3 C N hC4 hC5 hN hcover hcov X Y hX hY hdis hXlo hXhi hXY hY8 hint (fun j => ?_)
    have h5 := hpage j
    have h6 : (N j).card ≠ 5 := fun h => five ⟨j, h⟩
    have h7 : (N j).card ≠ 6 := fun h => six ⟨j, h⟩
    omega

end OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H2_R1
