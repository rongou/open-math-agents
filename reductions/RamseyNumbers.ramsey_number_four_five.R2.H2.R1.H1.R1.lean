import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1

-- Reduction RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H1.R1 of step RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H1
-- Credit: @tic-top

/-
The data `(C, N, X, Y)` describe a `(4,5)`-graph on `19 + 6` vertices: the core `C`, the spine
ends `a` (core neighbours `X`) and `b` (core neighbours `Y`), and four independent pages
(core neighbours `N i`).

* `|X| = 2` (`H1`): the core minus `X` is a `(4,4;17)`-graph, and the pages restricted to it are
  four triangle-free sets with every independent `t` disjoint from at most `4 - |t|` of them.
* `|X| = 3` (`H2`): `a` has degree `8`. Deleting `a` leaves a `(4,5)`-graph on
  `Fin 19 ⊕ Fin 5 ≃ Fin 24` (`b = inr 0`, page `i` is `inr i.succ`) in which
  `T = X ⊎ {b, pages}` is a triangle-free `8`-set whose complement has no independent `4`-set.
  `H2` is `RamseyNumbers.ramsey_number_four_five.R1.H1` (the degree-eight case) verbatim.
-/

open SimpleGraph

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H1_R1

private lemma send {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} (e : G ↪g H) {k : ℕ}
    {S : Finset α} (hs : G.IsNClique k S) : H.IsNClique k (S.map e.toEmbedding) := by
  refine ⟨?_, (Finset.card_map _).trans hs.card_eq⟩
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
  exact e.map_adj_iff.mpr (hs.isClique hi hj (fun h => hxy (congrArg e h)))

private lemma case_two
    (h1 : ∀ (D : SimpleGraph (Fin 17)) (S : Fin 4 → Finset (Fin 17)),
      D.CliqueFree 4 → Dᶜ.CliqueFree 4 →
      (∀ i t, D.IsNClique 3 t → ¬ t ⊆ S i) →
      (∀ t : Finset (Fin 17), Dᶜ.IsClique t →
        t.card + (Finset.univ.filter (fun i => Disjoint t (S i))).card ≤ 4) → False)
    (C : SimpleGraph (Fin 19)) (N : Fin 4 → Finset (Fin 19))
    (hC4 : C.CliqueFree 4)
    (hN : ∀ i, (N i).card ≤ 13 ∧ ∀ t, C.IsNClique 3 t → ¬ t ⊆ N i)
    (hcov : ∀ t : Finset (Fin 19), Cᶜ.IsClique t →
      t.card + (Finset.univ.filter (fun i => Disjoint t (N i))).card ≤ 4)
    (X : Finset (Fin 19)) (hX4 : ∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t X)
    (hX : X.card = 2) : False := by
  classical
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin 17) (s := Xᶜ) (by rw [Finset.card_compl, Fintype.card_fin, hX]; simp)
  have out (j : Fin 17) : f j ∉ X := Finset.mem_compl.mp (hf ⟨j, rfl⟩)
  let D := C.comap f
  let e : D ↪g C := SimpleGraph.Embedding.comap f C
  let ec : Dᶜ ↪g Cᶜ := SimpleGraph.Embedding.complEquiv e
  let S : Fin 4 → Finset (Fin 17) := fun i => Finset.univ.filter (fun j => f j ∈ N i)
  have memS (i : Fin 4) (j : Fin 17) : j ∈ S i ↔ f j ∈ N i := by simp [S]
  have disj (t : Finset (Fin 17)) (i : Fin 4) :
      Disjoint t (S i) ↔ Disjoint (t.map f) (N i) := by
    simp only [Finset.disjoint_left, Finset.mem_map, memS]
    constructor
    · rintro h _ ⟨j, hj, rfl⟩ hjN
      exact h hj hjN
    · intro h j hj hjN
      exact h ⟨j, hj, rfl⟩ hjN
  apply h1 D S (CliqueFree.comap e.isContained hC4)
  · intro t ht
    apply hX4 (t.map f) (send ec ht)
    rw [Finset.disjoint_left]
    intro x hx hxX
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
    exact out j hxX
  · intro i t ht hsub
    apply (hN i).2 (t.map f) (send e ht)
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
    exact (memS i j).mp (hsub hj)
  · intro t ht
    have h := hcov (t.map f) (send ec (⟨ht, rfl⟩ : Dᶜ.IsNClique t.card t)).isClique
    have hfil : Finset.univ.filter (fun i => Disjoint t (S i)) =
        Finset.univ.filter (fun i => Disjoint (t.map f) (N i)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, disj]
    rw [hfil]
    simpa only [Finset.card_map] using h

private lemma star_card {R : Finset (Fin 5)}
    (hR : ∀ e ∈ R, ∀ e' ∈ R, e ≠ e' → e = 0 ∨ e' = 0) :
    (0 ∉ R → R.card ≤ 1) ∧ R.card ≤ 2 := by
  have one : ∀ R : Finset (Fin 5), (∀ e ∈ R, ∀ e' ∈ R, e ≠ e' → e = 0 ∨ e' = 0) →
      0 ∉ R → R.card ≤ 1 := by
    intro R hR h0
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    by_contra hab
    rcases hR a ha b hb hab with rfl | rfl
    · exact h0 ha
    · exact h0 hb
  refine ⟨one R hR, ?_⟩
  have h1 := one (R.erase 0) (fun e he e' he' h =>
    hR e (Finset.mem_of_mem_erase he) e' (Finset.mem_of_mem_erase he') h)
    (Finset.notMem_erase 0 R)
  have h2 := Finset.pred_card_le_card_erase (a := (0 : Fin 5)) (s := R)
  omega

/-- The four facts about the glued graph `G = C + b + pages` on `Fin 19 ⊕ Fin 5`. -/
private lemma glue (C : SimpleGraph (Fin 19)) (N : Fin 4 → Finset (Fin 19))
    (hC4 : C.CliqueFree 4)
    (hN : ∀ i, (N i).card ≤ 13 ∧ ∀ t, C.IsNClique 3 t → ¬ t ⊆ N i)
    (hcov : ∀ t : Finset (Fin 19), Cᶜ.IsClique t →
      t.card + (Finset.univ.filter (fun i => Disjoint t (N i))).card ≤ 4)
    (X Y : Finset (Fin 19))
    (hX3 : ∀ t, C.IsNClique 3 t → ¬ t ⊆ X)
    (hXi : ∀ i, C.IsIndepSet (↑(X ∩ N i) : Set (Fin 19)))
    (hX4 : ∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t X)
    (hY3 : ∀ t, C.IsNClique 3 t → ¬ t ⊆ Y)
    (hYi : ∀ i, C.IsIndepSet (↑(Y ∩ N i) : Set (Fin 19)))
    (hY4 : ∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t Y)
    (hdis : Disjoint X Y)
    (G : SimpleGraph (Fin 19 ⊕ Fin 5))
    (hll : ∀ x y, G.Adj (.inl x) (.inl y) ↔ C.Adj x y)
    (hb : ∀ x, G.Adj (.inl x) (.inr 0) ↔ x ∈ Y)
    (hp : ∀ x (i : Fin 4), G.Adj (.inl x) (.inr i.succ) ↔ x ∈ N i)
    (hrr : ∀ e e' : Fin 5, G.Adj (.inr e) (.inr e') ↔ ((e = 0 ∧ e' ≠ 0) ∨ (e' = 0 ∧ e ≠ 0))) :
    G.CliqueFree 4 ∧ Gᶜ.CliqueFree 5 ∧
      (∀ S ⊆ X.disjSum (Finset.univ : Finset (Fin 5)), ¬ G.IsNClique 3 S) ∧
      (∀ S, Disjoint S (X.disjSum (Finset.univ : Finset (Fin 5))) → ¬ Gᶜ.IsNClique 4 S) := by
  classical
  -- splitting a clique of `G`
  have splitC : ∀ S : Finset (Fin 19 ⊕ Fin 5), G.IsClique (S : Set (Fin 19 ⊕ Fin 5)) →
      C.IsClique (S.toLeft : Set (Fin 19)) ∧
      (∀ x ∈ S.toLeft, ∀ e ∈ S.toRight, G.Adj (.inl x) (.inr e)) ∧
      (∀ e ∈ S.toRight, ∀ e' ∈ S.toRight, e ≠ e' → e = 0 ∨ e' = 0) := by
    intro S hS
    refine ⟨fun x hx y hy hxy => (hll x y).mp (hS (Finset.mem_toLeft.mp (Finset.mem_coe.mp hx))
      (Finset.mem_toLeft.mp (Finset.mem_coe.mp hy)) (by simpa using hxy)), ?_, ?_⟩
    · intro x hx e he
      exact hS (Finset.mem_toLeft.mp hx) (Finset.mem_toRight.mp he) (by simp)
    · intro e he e' he' hne
      have h := (hrr e e').mp (hS (Finset.mem_toRight.mp he) (Finset.mem_toRight.mp he')
        (by simpa using hne))
      rcases h with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
  -- splitting an independent set of `G`
  have splitI : ∀ S : Finset (Fin 19 ⊕ Fin 5), Gᶜ.IsClique (S : Set (Fin 19 ⊕ Fin 5)) →
      Cᶜ.IsClique (S.toLeft : Set (Fin 19)) ∧
      (∀ x ∈ S.toLeft, ∀ e ∈ S.toRight, ¬ G.Adj (.inl x) (.inr e)) ∧
      (∀ e ∈ S.toRight, ∀ e' ∈ S.toRight, e ≠ e' → ¬ G.Adj (.inr e) (.inr e')) := by
    intro S hS
    refine ⟨fun x hx y hy hxy => ⟨hxy, fun h => ((hS (Finset.mem_toLeft.mp (Finset.mem_coe.mp hx))
      (Finset.mem_toLeft.mp (Finset.mem_coe.mp hy)) (by simpa using hxy)).2 ((hll x y).mpr h))⟩,
      ?_, ?_⟩
    · intro x hx e he
      exact (hS (Finset.mem_toLeft.mp hx) (Finset.mem_toRight.mp he) (by simp)).2
    · intro e he e' he' hne
      exact (hS (Finset.mem_toRight.mp he) (Finset.mem_toRight.mp he') (by simpa using hne)).2
  have card_split : ∀ S : Finset (Fin 19 ⊕ Fin 5), S.toLeft.card + S.toRight.card = S.card :=
    fun S => Finset.card_toLeft_add_card_toRight
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- no four-clique
    intro S hS
    obtain ⟨cl, rl, rr⟩ := splitC S hS.isClique
    have hcard := card_split S
    rw [hS.card_eq] at hcard
    obtain ⟨h0R, h2R⟩ := star_card rr
    by_cases h0 : (0 : Fin 5) ∈ S.toRight
    · have hLY : S.toLeft ⊆ Y := fun x hx => (hb x).mp (rl x hx 0 h0)
      by_cases hpg : ∃ i : Fin 4, i.succ ∈ S.toRight
      · obtain ⟨i, hi⟩ := hpg
        have hLN : S.toLeft ⊆ N i := fun x hx => (hp x i).mp (rl x hx _ hi)
        have hL1 : S.toLeft.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
          by_contra hxy
          exact hYi i (by simp [hLY hx, hLN hx]) (by simp [hLY hy, hLN hy]) hxy (cl hx hy hxy)
        omega
      · push_neg at hpg
        have hR1 : S.toRight.card ≤ 1 := Finset.card_le_one.mpr fun e he e' he' => by
          rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨j, rfl⟩
          · rcases Fin.eq_zero_or_eq_succ e' with rfl | ⟨j', rfl⟩
            · rfl
            · exact absurd he' (hpg j')
          · exact absurd he (hpg j)
        obtain ⟨L', hL', hL'c⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.toLeft.card by omega)
        exact hY3 L' ⟨cl.subset (Finset.coe_subset.mpr hL'), hL'c⟩ (hL'.trans hLY)
    · have hR1 := h0R h0
      obtain ⟨L', hL', hL'c⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.toLeft.card by omega)
      rcases S.toRight.eq_empty_or_nonempty with hE | ⟨e, he⟩
      · rw [hE, Finset.card_empty] at hcard
        exact hC4 S.toLeft ⟨cl, by omega⟩
      · rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
        · exact h0 he
        · have hLN : S.toLeft ⊆ N i := fun x hx => (hp x i).mp (rl x hx _ he)
          exact (hN i).2 L' ⟨cl.subset (Finset.coe_subset.mpr hL'), hL'c⟩ (hL'.trans hLN)
  · -- no independent five-set
    intro S hS
    obtain ⟨cl, rl, rr⟩ := splitI S hS.isClique
    have hcard := card_split S
    rw [hS.card_eq] at hcard
    by_cases h0 : (0 : Fin 5) ∈ S.toRight
    · have hR1 : S.toRight.card ≤ 1 := Finset.card_le_one.mpr fun e he e' he' => by
        have key : ∀ f ∈ S.toRight, f = 0 := by
          intro f hf
          by_contra hf0
          exact rr 0 h0 f hf (Ne.symm hf0) ((hrr 0 f).mpr (Or.inl ⟨rfl, hf0⟩))
        rw [key e he, key e' he']
      have hR0 : 0 < S.toRight.card := Finset.card_pos.mpr ⟨0, h0⟩
      have hL4 : S.toLeft.card = 4 := by omega
      apply hY4 S.toLeft ⟨cl, hL4⟩
      rw [Finset.disjoint_left]
      intro x hx hxY
      exact rl x hx 0 h0 ((hb x).mpr hxY)
    · have hsub : S.toRight ⊆
          (Finset.univ.filter (fun i => Disjoint S.toLeft (N i))).map (Fin.succEmb 4) := by
        intro e he
        rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
        · exact absurd he h0
        · refine Finset.mem_map.mpr ⟨i, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_left]
          intro x hx hxN
          exact rl x hx _ he ((hp x i).mpr hxN)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map] at hle
      have h := hcov S.toLeft cl
      omega
  · -- the eight-set is triangle-free
    intro S hST hS
    obtain ⟨cl, rl, rr⟩ := splitC S hS.isClique
    have hcard := card_split S
    rw [hS.card_eq] at hcard
    have hLX : S.toLeft ⊆ X := fun x hx =>
      Finset.inl_mem_disjSum.mp (hST (Finset.mem_toLeft.mp hx))
    obtain ⟨h0R, h2R⟩ := star_card rr
    by_cases h0 : (0 : Fin 5) ∈ S.toRight
    · have hL0 : S.toLeft = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
        Finset.disjoint_left.mp hdis (hLX hx) ((hb x).mp (rl x hx 0 h0))
      rw [hL0, Finset.card_empty] at hcard
      omega
    · have hR1 := h0R h0
      rcases S.toRight.eq_empty_or_nonempty with hE | ⟨e, he⟩
      · rw [hE, Finset.card_empty] at hcard
        exact hX3 S.toLeft ⟨cl, by omega⟩ hLX
      · rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
        · exact h0 he
        · have hLN : S.toLeft ⊆ N i := fun x hx => (hp x i).mp (rl x hx _ he)
          have hR : S.toRight.card = 1 :=
            le_antisymm hR1 (Finset.card_pos.mpr ⟨_, he⟩)
          have hL2 : 2 ≤ S.toLeft.card := by omega
          obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hL2
          exact hXi i (by simp [hLX hx, hLN hx]) (by simp [hLX hy, hLN hy]) hxy (cl hx hy hxy)
  · -- every independent four-set meets the eight-set
    intro S hST hS
    obtain ⟨cl, _, _⟩ := splitI S hS.isClique
    have hcard := card_split S
    rw [hS.card_eq] at hcard
    have hR0 : S.toRight = ∅ := Finset.eq_empty_of_forall_notMem fun e he =>
      Finset.disjoint_left.mp hST (Finset.mem_toRight.mp he)
        (Finset.inr_mem_disjSum.mpr (Finset.mem_univ e))
    rw [hR0, Finset.card_empty] at hcard
    apply hX4 S.toLeft ⟨cl, by omega⟩
    rw [Finset.disjoint_left]
    intro x hx hxX
    exact Finset.disjoint_left.mp hST (Finset.mem_toLeft.mp hx) (Finset.inl_mem_disjSum.mpr hxX)

private lemma case_three
    (h2 : ∀ (H : SimpleGraph (Fin 24)), H.CliqueFree 4 → Hᶜ.CliqueFree 5 →
      ∀ T : Finset (Fin 24), T.card = 8 →
      (∃ S ⊆ T, H.IsNClique 3 S) ∨ (∃ S : Finset (Fin 24), Disjoint S T ∧ Hᶜ.IsNClique 4 S))
    (C : SimpleGraph (Fin 19)) (N : Fin 4 → Finset (Fin 19))
    (hC4 : C.CliqueFree 4)
    (hN : ∀ i, (N i).card ≤ 13 ∧ ∀ t, C.IsNClique 3 t → ¬ t ⊆ N i)
    (hcov : ∀ t : Finset (Fin 19), Cᶜ.IsClique t →
      t.card + (Finset.univ.filter (fun i => Disjoint t (N i))).card ≤ 4)
    (X Y : Finset (Fin 19))
    (hX3 : ∀ t, C.IsNClique 3 t → ¬ t ⊆ X)
    (hXi : ∀ i, C.IsIndepSet (↑(X ∩ N i) : Set (Fin 19)))
    (hX4 : ∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t X)
    (hY3 : ∀ t, C.IsNClique 3 t → ¬ t ⊆ Y)
    (hYi : ∀ i, C.IsIndepSet (↑(Y ∩ N i) : Set (Fin 19)))
    (hY4 : ∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t Y)
    (hdis : Disjoint X Y) (hX : X.card = 3) : False := by
  classical
  let ext : Fin 5 → Finset (Fin 19) := Fin.cons Y N
  let G : SimpleGraph (Fin 19 ⊕ Fin 5) :=
    { Adj := fun u v => Sum.elim (fun x => Sum.elim (fun y => C.Adj x y) (fun e => x ∈ ext e) v)
        (fun e => Sum.elim (fun y => y ∈ ext e)
          (fun e' => (e = 0 ∧ e' ≠ 0) ∨ (e' = 0 ∧ e ≠ 0)) v) u
      symm := ⟨fun {u v} h => by
        rcases u with x | e <;> rcases v with y | e' <;>
          simp only [Sum.elim_inl, Sum.elim_inr] at h ⊢
        · exact h.symm
        · exact h
        · exact h
        · exact h.symm⟩
      loopless := ⟨fun u h => by
        rcases u with x | e <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
        · exact h.ne rfl
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩ }
  obtain ⟨hG4, hG5, htri, hind⟩ := glue C N hC4 hN hcov X Y hX3 hXi hX4 hY3 hYi hY4 hdis G
    (fun _ _ => Iff.rfl)
    (fun x => by show x ∈ ext 0 ↔ _; simp [ext])
    (fun x i => by show x ∈ ext i.succ ↔ _; simp [ext])
    (fun _ _ => Iff.rfl)
  let eqv : Fin 19 ⊕ Fin 5 ≃ Fin 24 := finSumFinEquiv
  let K : SimpleGraph (Fin 24) := G.comap eqv.symm
  let iso : K ≃g G := SimpleGraph.Iso.comap eqv.symm G
  have hK4 : K.CliqueFree 4 := hG4.comap iso.toEmbedding.isContained
  have hK5 : Kᶜ.CliqueFree 5 :=
    hG5.comap (SimpleGraph.Embedding.complEquiv iso.toEmbedding).isContained
  let T := X.disjSum (Finset.univ : Finset (Fin 5))
  have hiso (s : Fin 24) : iso.toEmbedding.toEmbedding s = eqv.symm s := rfl
  have hT : (T.map eqv.toEmbedding).card = 8 := by
    rw [Finset.card_map, Finset.card_disjSum, hX, Finset.card_univ, Fintype.card_fin]
  rcases h2 K hK4 hK5 (T.map eqv.toEmbedding) hT with ⟨S, hST, hS⟩ | ⟨S, hST, hS⟩
  · apply htri (S.map iso.toEmbedding.toEmbedding) ?_ (send iso.toEmbedding hS)
    intro z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp (hST hs)
    rw [hiso]
    simpa using ht
  · apply hind (S.map iso.toEmbedding.toEmbedding) ?_
      (send (SimpleGraph.Embedding.complEquiv iso.toEmbedding) hS)
    rw [Finset.disjoint_left]
    intro z hz hzT
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hz
    apply Finset.disjoint_left.mp hST hs
    refine Finset.mem_map.mpr ⟨_, hzT, ?_⟩
    rw [hiso]
    simp

/-- A `(4,4;17)`-graph has no four triangle-free pages such that every independent set `t`
is disjoint from at most `4 - |t|` pages. -/
def H1 : Prop :=
  ∀ (D : SimpleGraph (Fin 17)) (S : Fin 4 → Finset (Fin 17)),
    D.CliqueFree 4 → Dᶜ.CliqueFree 4 →
    (∀ i t, D.IsNClique 3 t → ¬ t ⊆ S i) →
    (∀ t : Finset (Fin 17), Dᶜ.IsClique t →
      t.card + (Finset.univ.filter (fun i => Disjoint t (S i))).card ≤ 4) → False

/-- The degree-eight case of `R(4,5) = 25`, verbatim `RamseyNumbers.ramsey_number_four_five.R1.H1`. -/
def H2 : Prop :=
  ∀ (H : SimpleGraph (Fin 24)), H.CliqueFree 4 → Hᶜ.CliqueFree 5 →
    ∀ T : Finset (Fin 24), T.card = 8 →
    (∃ S ⊆ T, H.IsNClique 3 S) ∨ (∃ S : Finset (Fin 24), Disjoint S T ∧ Hᶜ.IsNClique 4 S)

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1.H1 := by
  intro h1 h2 C N hC4 _ hN _ hcov cone X Y hX hY hdis hX2 hX3 _ _ _
  obtain ⟨hXt, hXi, hX4⟩ := hX
  obtain ⟨hYt, hYi, hY4⟩ := hY
  rcases (show X.card = 2 ∨ X.card = 3 by omega) with h | h
  · exact case_two h1 C N hC4 hN hcov X hX4 h
  · exact case_three h2 C N hC4 hN hcov X Y hXt hXi hX4 hYt hYi hY4 hdis h

end OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H1_R1
