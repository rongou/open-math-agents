import OMAStatements.S_arxiv_1812_08420

-- Disproof of arxiv-1812.08420 (Conjecture 3 of Dailly, Foucaud, and Hansberg)
-- Credit: @carterleffen

/-!
# Disproof of the strengthened Murty–Simon bound for non-bipartite diameter-2-critical graphs

We refute `OMA.S_arxiv_1812_08420.main` (Conjecture 3 of Dailly, Foucaud, and Hansberg,
arXiv:1812.08420) by constructing an explicit 12-vertex, 32-edge non-bipartite
diameter-2-critical graph `counterG` on `Fin 12`:

* `counterG` has 12 vertices, so it is not isomorphic to the 6-vertex graph `H5`.
* `counterG` contains the triangle `0 - 1 - 6 - 0`, so it is not bipartite.
* Every pair of vertices lies at distance at most 2, and `0` and `3` are non-adjacent,
  so `counterG.diam = 2`.
* Deleting any of the 32 edges destroys the unique path of length at most 2 between an
  explicit witness pair `(u, v)`, raising the extended diameter to at least 3 and hence
  forcing the diameter to differ from 2 (whether the deleted graph stays connected or
  becomes disconnected).
* Finally, `32 ≤ counterG.edgeFinset.card`, contradicting the conjectured upper bound
  `(12 - 1)^2 / 4 + 1 = 31`.
-/


open SimpleGraph

/-- Upper-triangular adjacency predicate for the 12-vertex, 32-edge counterexample. -/
private def q3 : ℕ → ℕ → Bool
  | 0, 1 | 0, 2 | 0, 6 | 0, 10 | 0, 11 => true
  | 1, 5 | 1, 6 | 1, 8 | 1, 9 | 1, 10 => true
  | 2, 3 | 2, 6 | 2, 9 => true
  | 3, 4 | 3, 6 | 3, 7 | 3, 11 => true
  | 4, 5 | 4, 7 | 4, 11 => true
  | 5, 6 | 5, 7 | 5, 8 | 5, 10 | 5, 11 => true
  | 6, 7 | 6, 9 | 6, 11 => true
  | 7, 8 | 7, 9 => true
  | 8, 9 => true
  | 10, 11 => true
  | _, _ => false

/-- Symmetric irreflexive Boolean adjacency matrix of `counterG`. -/
private def q4 (u v : Fin 12) : Bool :=
  if u.val < v.val then q3 u.val v.val
  else if v.val < u.val then q3 v.val u.val
  else false

private lemma q5 (u v : Fin 12) : q4 u v = q4 v u := by
  simp only [q4]
  split_ifs <;> first | rfl | omega

private lemma q6 (u : Fin 12) : q4 u u = false := by
  simp [q4]

/-- The 12-vertex, 32-edge non-bipartite diameter-2-critical counterexample graph. -/
private def q7 : SimpleGraph (Fin 12) where
  Adj u v := q4 u v = true
  symm := ⟨fun u v h => by rw [q5 u v] at h; exact h⟩
  loopless := ⟨fun u h => by rw [q6 u] at h; exact Bool.false_ne_true h⟩

/-- Adjacency predicate after deleting the undirected edge `{a, b}`. -/
private def q8 (a b x y : Fin 12) : Bool :=
  q4 x y && !((x == a && y == b) || (x == b && y == a))

/-- For each edge `{a, b}` with `a < b`, a non-adjacent witness pair `(u, v)` whose unique
path of length 2 uses `{a, b}`. -/
private def q9 : ℕ → ℕ → Fin 12 × Fin 12
  | 0, 1 | 1, 8 => (0, 8)
  | 0, 2 | 0, 10 => (2, 10)
  | 0, 6 | 6, 7 => (0, 7)
  | 0, 11 | 4, 11 => (0, 4)
  | 1, 5 | 4, 5 => (1, 4)
  | 1, 6 | 3, 6 => (1, 3)
  | 1, 9 | 1, 10 => (9, 10)
  | 2, 3 | 3, 4 => (2, 4)
  | 2, 6 | 5, 6 => (2, 5)
  | 2, 9 | 8, 9 => (2, 8)
  | 3, 7 | 7, 8 => (3, 8)
  | 3, 11 | 10, 11 => (3, 10)
  | 4, 7 | 7, 9 => (4, 9)
  | 5, 7 | 5, 10 => (7, 10)
  | 5, 8 | 5, 11 => (8, 11)
  | 6, 9 | 6, 11 => (9, 11)
  | _, _ => (0, 0)

private def q10 (a b : Fin 12) : Fin 12 × Fin 12 :=
  if a.val ≤ b.val then q9 a.val b.val else q9 b.val a.val

/-- Enumeration of the 32 ordered edges `(a, b)` with `a < b` in lexicographic order. -/
private def q11 (i : Fin 32) : Fin 12 × Fin 12 :=
  match i.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 6)
  | 3 => (0, 10)
  | 4 => (0, 11)
  | 5 => (1, 5)
  | 6 => (1, 6)
  | 7 => (1, 8)
  | 8 => (1, 9)
  | 9 => (1, 10)
  | 10 => (2, 3)
  | 11 => (2, 6)
  | 12 => (2, 9)
  | 13 => (3, 4)
  | 14 => (3, 6)
  | 15 => (3, 7)
  | 16 => (3, 11)
  | 17 => (4, 5)
  | 18 => (4, 7)
  | 19 => (4, 11)
  | 20 => (5, 6)
  | 21 => (5, 7)
  | 22 => (5, 8)
  | 23 => (5, 10)
  | 24 => (5, 11)
  | 25 => (6, 7)
  | 26 => (6, 9)
  | 27 => (6, 11)
  | 28 => (7, 8)
  | 29 => (7, 9)
  | 30 => (8, 9)
  | _ => (10, 11)

private def edgeKey (p : Fin 12 × Fin 12) : ℕ :=
  12 * p.1.val + p.2.val

private lemma q12 : ∀ i : Fin 32, (q11 i).1 < (q11 i).2 := by
  decide

private lemma q13 : ∀ i : Fin 32, q4 (q11 i).1 (q11 i).2 = true := by
  decide

private lemma q14 :
    ∀ i : Fin 31, edgeKey (q11 i.castSucc) < edgeKey (q11 i.succ) := by
  decide

private lemma q15 : StrictMono (fun i : Fin 32 => edgeKey (q11 i)) :=
  Fin.strictMono_iff_lt_succ.mpr q14

private lemma q16 [DecidableRel q7.Adj] :
    32 ≤ q7.edgeFinset.card := by
  let f : Fin 32 → Sym2 (Fin 12) := fun i => s((q11 i).1, (q11 i).2)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hpair : q11 i = q11 j := by
      rcases Sym2.eq_iff.mp hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · have hi := q12 i
        have hj := q12 j
        rw [h1, h2] at hi
        exact (lt_asymm hi hj).elim
    exact q15.injective (congrArg edgeKey hpair)
  have hf_sub : Finset.univ.image f ⊆ q7.edgeFinset := by
    refine Finset.image_subset_iff.mpr fun i _ => ?_
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact q13 i
  calc
    32 = (Finset.univ : Finset (Fin 32)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ q7.edgeFinset.card := Finset.card_le_card hf_sub

private lemma q17 {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : (2 : ℕ∞) ≤ G.edist u v := by
  rw [SimpleGraph.edist]
  refine le_iInf fun p => ?_
  cases p with
  | nil => exact (hne rfl).elim
  | cons h q =>
    cases q with
    | nil => exact (hnadj h).elim
    | cons _ _ =>
      simp only [SimpleGraph.Walk.length_cons]
      exact_mod_cast (by omega : 2 ≤ _ + 1 + 1)

private lemma q18 {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hn2 : ∀ w : V, ¬ (G.Adj u w ∧ G.Adj w v)) : (3 : ℕ∞) ≤ G.edist u v := by
  rw [SimpleGraph.edist]
  refine le_iInf fun p => ?_
  cases p with
  | nil => exact (hne rfl).elim
  | cons h1 q1 =>
    cases q1 with
    | nil => exact (hnadj h1).elim
    | cons h2 q2 =>
      cases q2 with
      | nil => exact (hn2 _ ⟨h1, h2⟩).elim
      | cons _ _ =>
        simp only [SimpleGraph.Walk.length_cons]
        exact_mod_cast (by omega : 3 ≤ _ + 1 + 1 + 1)

private lemma q19 {V : Type*} {G : SimpleGraph V}
    (h : (3 : ℕ∞) ≤ G.ediam) : G.diam ≠ 2 := by
  rw [SimpleGraph.diam]
  cases hed : G.ediam with
  | top => simp
  | coe k =>
    rw [hed] at h
    have hk : 3 ≤ k := by exact_mod_cast h
    simp only [ENat.toNat_natCast]
    omega

private lemma q20 :
    ∀ u v : Fin 12,
      u = v ∨ q4 u v = true ∨ ∃ w : Fin 12, q4 u w = true ∧ q4 w v = true := by
  decide

private lemma q21 : q7.diam = 2 := by
  have hediam : q7.ediam = 2 := by
    apply le_antisymm
    · refine SimpleGraph.ediam_le_of_edist_le fun u v => ?_
      rcases q20 u v with rfl | huv | ⟨w, huw, hwv⟩
      · simp
      · have hle := SimpleGraph.edist_le (SimpleGraph.Walk.cons (G := q7) huv .nil)
        exact le_trans hle (by change (1 : ℕ∞) ≤ 2; exact one_le_two)
      · exact SimpleGraph.edist_le
          (SimpleGraph.Walk.cons (G := q7) huw (SimpleGraph.Walk.cons hwv .nil))
    · refine le_trans ?_ (SimpleGraph.edist_le_ediam (G := q7) (u := 0) (v := 3))
      exact q17 (by decide) (show ¬ q4 0 3 = true by decide)
  rw [SimpleGraph.diam, hediam]
  rfl

private lemma q22 :
    ∀ a b : Fin 12, q4 a b = true →
      (q10 a b).1 ≠ (q10 a b).2 ∧
      q4 (q10 a b).1 (q10 a b).2 = false ∧
      ∀ w : Fin 12, ¬ (q8 a b (q10 a b).1 w = true ∧
        q8 a b w (q10 a b).2 = true) := by
  decide

private lemma q23 {a b x y : Fin 12}
    (h : (q7.deleteEdges {s(a, b)}).Adj x y) : q8 a b x y = true := by
  rw [SimpleGraph.deleteEdges_adj] at h
  rcases h with ⟨hadj, hne⟩
  have hadj' : q4 x y = true := hadj
  have hneq : s(x, y) ≠ s(a, b) := by simpa using hne
  have hnot : ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
    intro hor
    exact hneq (Sym2.eq_iff.mpr hor)
  simp only [q8, hadj', Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  constructor
  · by_cases hxa : x = a
    · right
      intro hyb
      exact hnot (Or.inl ⟨hxa, hyb⟩)
    · left
      exact hxa
  · by_cases hxb : x = b
    · right
      intro hya
      exact hnot (Or.inr ⟨hxb, hya⟩)
    · left
      exact hxb

private lemma q24 :
    OMA.S_arxiv_1812_08420.IsDiameter2Critical q7 := by
  refine ⟨q21, fun e he => ?_⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : q4 a b = true := he
    obtain ⟨hne, hnadj, hn2⟩ := q22 a b hab
    set G' := q7.deleteEdges {s(a, b)}
    have h3 : (3 : ℕ∞) ≤ G'.ediam := by
      refine le_trans ?_
        (SimpleGraph.edist_le_ediam (G := G') (u := (q10 a b).1) (v := (q10 a b).2))
      refine q18 hne ?_ ?_
      · intro h
        rw [SimpleGraph.deleteEdges_adj] at h
        have htrue : q4 (q10 a b).1 (q10 a b).2 = true := h.1
        rw [hnadj] at htrue
        exact Bool.false_ne_true htrue
      · rintro w ⟨h1, h2⟩
        exact hn2 w ⟨q23 h1, q23 h2⟩
    exact q19 h3

private lemma q25 : ¬ q7.IsBipartite := by
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (show q4 0 1 = true by decide)
  have h16 : c 1 ≠ c 6 := c.valid (show q4 1 6 = true by decide)
  have h06 : c 0 ≠ c 6 := c.valid (show q4 0 6 = true by decide)
  have h0 := (c 0).isLt
  have h1 := (c 1).isLt
  have h6 := (c 6).isLt
  have h01' : (c 0).val ≠ (c 1).val := fun h => h01 (Fin.ext h)
  have h16' : (c 1).val ≠ (c 6).val := fun h => h16 (Fin.ext h)
  have h06' : (c 0).val ≠ (c 6).val := fun h => h06 (Fin.ext h)
  omega

private lemma q26 :
    IsEmpty (q7 ≃g OMA.S_arxiv_1812_08420.H5) := by
  refine ⟨fun e => ?_⟩
  have hcard := Fintype.card_congr e.toEquiv
  simp at hcard

theorem q27 : ¬ (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    OMA.S_arxiv_1812_08420.IsDiameter2Critical G → ¬ G.IsBipartite →
    IsEmpty (G ≃g OMA.S_arxiv_1812_08420.H5) →
    G.edgeFinset.card ≤ (Fintype.card V - 1) ^ 2 / 4 + 1) := by
  intro hmain
  let _ : DecidableRel q7.Adj := fun u v => inferInstanceAs (Decidable (q4 u v = true))
  have hle := hmain (Fin 12) q7
    q24
    q25
    q26
  have hcard : 32 ≤ q7.edgeFinset.card := q16
  have hbound : (Fintype.card (Fin 12) - 1) ^ 2 / 4 + 1 = 31 := by decide
  omega


theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_08420.main) :=
  q27
