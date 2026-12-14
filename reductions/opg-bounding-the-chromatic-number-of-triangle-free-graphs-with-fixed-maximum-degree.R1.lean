import OMAStatements.S_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree

-- Reduction opg-bounding-the-chromatic-number-of-triangle-free-graphs-with-fixed-maximum-degree.R1 of Bounding the chromatic number of triangle-free graphs with fixed maximum degree
-- Credit: @minimumnz
-- Unconditionally proves:
--   1. Triangle-free neighborhood independence and general k-degeneracy / greedy coloring bounds,
--      settling all ((Delta + 1) / 2 + 1)-degenerate graphs and all Delta in {0, 1, 2, 3}.
--   2. Brooks' Theorem for all finite triangle-free graphs of maximum degree d >= 4 via Ponstein's
--      Kempe-chain path-intersection argument, unconditionally settling Delta = 4 (chi <= 4) and
--      Delta = 5 (chi <= 5), i.e., all Delta <= 5 up to the first open case Delta = 6.
--   3. Connected vertex-critical subgraph reduction on Fin m for Delta >= 6 forcing minimum degree
--      >= (Delta + 1) / 2 + 2 and (Delta + 1) / 2 + 3 <= H.maxDegree <= Delta.
--   4. Equivalence-preserving split into H1 (Kang-Rosenfeld 2025 theorem: Delta >= 524) and
--      H2 (the finite open window 6 <= Delta <= 523).

namespace OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R1

/-! Section 1: Triangle-Free Neighborhoods, Unused Colors, and Degree Helpers -/

lemma not_adj_of_triangleFree {V : Type*} {G : SimpleGraph V} (hcf : G.CliqueFree 3)
    {v a b : V} (hva : G.Adj v a) (hvb : G.Adj v b) : ¬ G.Adj a b := by
  classical
  intro hab
  exact hcf {v, a, b} (SimpleGraph.is3Clique_iff.mpr ⟨v, a, b, hva, hvb, hab, rfl⟩)

lemma neighborSet_isAntichain_of_triangleFree {V : Type*} {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) (v : V) : IsAntichain G.Adj (G.neighborSet v) := by
  intro a ha b hb _
  exact not_adj_of_triangleFree hcf ha hb

lemma maxDegree_le_of_forall_degree_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (h : ∀ v : V, G.degree v ≤ d) : G.maxDegree ≤ d := by
  by_cases hne : Nonempty V
  · have : Nonempty V := hne
    rcases G.exists_maximal_degree_vertex with ⟨v, hv⟩
    rw [hv]
    exact h v
  · rw [not_nonempty_iff] at hne
    have : IsEmpty V := hne
    have hbot : G = ⊥ := Subsingleton.elim G ⊥
    rw [G.maxDegree_eq_zero_iff.mpr hbot]
    exact Nat.zero_le d

lemma exists_unused_color {V : Type*} [DecidableEq V] (S : Finset V) {k : ℕ}
    (c : V → Fin k) (hcard : S.card < k) :
    ∃ col : Fin k, ∀ u ∈ S, c u ≠ col := by
  have himg : (S.image c).card < (Finset.univ : Finset (Fin k)).card := by
    calc (S.image c).card ≤ S.card := Finset.card_image_le
      _ < k := hcard
      _ = (Finset.univ : Finset (Fin k)).card := by simp
  rcases Finset.exists_mem_notMem_of_card_lt_card himg with ⟨col, _, hnot⟩
  refine ⟨col, ?_⟩
  intro u hu hcu
  apply hnot
  exact Finset.mem_image.mpr ⟨u, hu, hcu⟩

/-! Section 2: General Degeneracy and Greedy Coloring Bounds (`Δ ≤ 3` & Sparse Regimes) -/

private lemma partial_coloring_of_degeneracy {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hdeg : ∀ T : Finset V, T.Nonempty →
      ∃ v ∈ T, (T.filter (fun u => G.Adj v u)).card ≤ k) :
    ∀ m : ℕ, ∀ S : Finset V, S.card = m →
      ∃ c : V → Fin (k + 1), ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → c u ≠ c w := by
  intro m
  induction m with
  | zero =>
    intro S hS
    have hSempty : S = ∅ := Finset.card_eq_zero.mp hS
    subst hSempty
    exact ⟨fun _ => ⟨0, Nat.zero_lt_succ k⟩, by simp⟩
  | succ m ih =>
    intro S hS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hdeg S hSne with ⟨v, hvS, hvdeg⟩
    let S' : Finset V := S.erase v
    have hS'card : S'.card = m := by
      rw [Finset.card_erase_of_mem hvS, hS]
      rfl
    rcases ih S' hS'card with ⟨c, hc⟩
    let N : Finset V := S'.filter (fun u => G.Adj v u)
    have hN_sub : N ⊆ S.filter (fun u => G.Adj v u) := by
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_of_mem_erase hu.1, hu.2⟩
    have hN_lt : N.card < k + 1 :=
      Nat.lt_succ_of_le ((Finset.card_le_card hN_sub).trans hvdeg)
    rcases exists_unused_color N c hN_lt with ⟨col, hcol⟩
    refine ⟨Function.update c v col, ?_⟩
    intro u hu w hw hadj
    by_cases huv : u = v
    · subst huv
      have hwv : w ≠ u := (G.ne_of_adj hadj).symm
      have hwS' : w ∈ S' := Finset.mem_erase.mpr ⟨hwv, hw⟩
      have hwN : w ∈ N := Finset.mem_filter.mpr ⟨hwS', hadj⟩
      rw [Function.update_self, Function.update_of_ne hwv]
      exact (hcol w hwN).symm
    · by_cases hwv : w = v
      · subst hwv
        have huS' : u ∈ S' := Finset.mem_erase.mpr ⟨huv, hu⟩
        have huN : u ∈ N := Finset.mem_filter.mpr ⟨huS', hadj.symm⟩
        rw [Function.update_of_ne huv, Function.update_self]
        exact hcol u huN
      · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
        exact hc u (Finset.mem_erase.mpr ⟨huv, hu⟩) w (Finset.mem_erase.mpr ⟨hwv, hw⟩) hadj

theorem colorable_of_degeneracy {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ)
    (hdeg : ∀ T : Finset V, T.Nonempty →
      ∃ v ∈ T, (T.filter (fun u => G.Adj v u)).card ≤ k) :
    G.Colorable (k + 1) := by
  classical
  rcases partial_coloring_of_degeneracy G k hdeg (Fintype.card V) Finset.univ Finset.card_univ
    with ⟨c, hc⟩
  exact ⟨SimpleGraph.Coloring.mk c (fun {u w} hadj =>
    hc u (Finset.mem_univ u) w (Finset.mem_univ w) hadj)⟩

theorem chromaticNumber_le_of_degeneracy {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ)
    (hdeg : ∀ T : Finset V, T.Nonempty →
      ∃ v ∈ T, (T.filter (fun u => G.Adj v u)).card ≤ k) :
    G.chromaticNumber ≤ ((k + 1 : ℕ) : ℕ∞) :=
  SimpleGraph.chromaticNumber_le_iff_colorable.mpr (colorable_of_degeneracy G k hdeg)

theorem colorable_maxDegree_add_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.Colorable (G.maxDegree + 1) := by
  apply colorable_of_degeneracy G G.maxDegree
  intro T hT
  rcases hT with ⟨v, hv⟩
  refine ⟨v, hv, ?_⟩
  have hsub : T.filter (fun u => G.Adj v u) ⊆ G.neighborFinset v := by
    intro u hu
    rw [Finset.mem_filter] at hu
    exact (G.mem_neighborFinset v u).mpr hu.2
  exact (Finset.card_le_card hsub).trans (G.degree_le_maxDegree v)

theorem kostochka_reed_of_maxDegree_le_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hle : G.maxDegree ≤ 3) :
    G.Colorable ((G.maxDegree + 1) / 2 + 2) := by
  have hbound : G.maxDegree + 1 ≤ (G.maxDegree + 1) / 2 + 2 := by omega
  exact (colorable_maxDegree_add_one G).mono hbound

/-! Section 3: Brooks' Theorem for Triangle-Free Graphs (`d ≥ 4`, Settling `Δ = 4` & `Δ = 5`) -/

private lemma exists_nodup_chain {X : Type*} [DecidableEq X] (R : X → X → Prop)
    {a b : X} (h : Relation.ReflTransGen R a b) :
    ∃ l : List X, l.Nodup ∧ l ≠ [] ∧ l.head? = some a ∧ l.getLast? = some b ∧ l.IsChain R := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨[b], List.nodup_singleton b, List.cons_ne_nil b [], rfl, rfl, List.isChain_singleton b⟩
  | @head x y hx hyx ih =>
    rcases ih with ⟨l, hnodup, hne, hhead, hlast, hchain⟩
    by_cases hmem : x ∈ l
    · rcases List.append_of_mem hmem with ⟨l₁, l₂, hl_eq⟩
      subst hl_eq
      refine ⟨x :: l₂, ?_, List.cons_ne_nil x l₂, rfl, ?_, ?_⟩
      · exact hnodup.sublist (List.suffix_append l₁ (x :: l₂)).sublist
      · rw [List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil x l₂)] at hlast
        exact hlast
      · exact hchain.right_of_append
    · cases l with
      | nil => exact (hne rfl).elim
      | cons z zs =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        rw [hhead] at hnodup hlast hchain hmem
        refine ⟨x :: y :: zs, List.nodup_cons.mpr ⟨hmem, hnodup⟩,
          List.cons_ne_nil x (y :: zs), rfl, ?_, List.isChain_cons_cons.mpr ⟨hx, hchain⟩⟩
        simpa using hlast

private def ValidOutside {m d : ℕ} (G : SimpleGraph (Fin m)) (v : Fin m)
    (c : Fin m → Fin d) : Prop :=
  ∀ x y : Fin m, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y

private def kempeAdj {m d : ℕ} (G : SimpleGraph (Fin m)) (v : Fin m)
    (c : Fin m → Fin d) (α β : Fin d) (x y : Fin m) : Prop :=
  x ≠ v ∧ y ≠ v ∧ G.Adj x y ∧ (c x = α ∨ c x = β) ∧ (c y = α ∨ c y = β)

private lemma kempeAdj_symm {m d : ℕ} {G : SimpleGraph (Fin m)} {v : Fin m}
    {c : Fin m → Fin d} {α β : Fin d} {x y : Fin m}
    (h : kempeAdj G v c α β x y) : kempeAdj G v c α β y x :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2, h.2.2.2.1⟩

private lemma kempeAdj_color_swap {m d : ℕ} {G : SimpleGraph (Fin m)} {v : Fin m}
    {c : Fin m → Fin d} {α β : Fin d} {x y : Fin m}
    (h : kempeAdj G v c α β x y) : kempeAdj G v c β α x y :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.symm, h.2.2.2.2.symm⟩

private def kempeReach {m d : ℕ} (G : SimpleGraph (Fin m)) (v : Fin m)
    (c : Fin m → Fin d) (α β : Fin d) (x y : Fin m) : Prop :=
  Relation.ReflTransGen (kempeAdj G v c α β) x y

private lemma kempeReach_symm {m d : ℕ} {G : SimpleGraph (Fin m)} {v : Fin m}
    {c : Fin m → Fin d} {α β : Fin d} {x y : Fin m}
    (h : kempeReach G v c α β x y) : kempeReach G v c α β y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (kempeAdj_symm hstep) ih

private lemma kempeReach_color_swap {m d : ℕ} {G : SimpleGraph (Fin m)} {v : Fin m}
    {c : Fin m → Fin d} {α β : Fin d} {x y : Fin m}
    (h : kempeReach G v c α β x y) : kempeReach G v c β α x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (kempeAdj_color_swap hstep)

private noncomputable def kempeSwap {m d : ℕ} (G : SimpleGraph (Fin m)) (v : Fin m)
    (c : Fin m → Fin d) (α β : Fin d) (r : Fin m) (x : Fin m) : Fin d := by
  classical
  exact if kempeReach G v c α β r x then
    (if c x = α then β else if c x = β then α else c x)
  else c x

private lemma validOutside_kempeSwap {m d : ℕ} (G : SimpleGraph (Fin m)) (v : Fin m)
    (c : Fin m → Fin d) (hc : ValidOutside G v c) (α β : Fin d) (r : Fin m) :
    ValidOutside G v (kempeSwap G v c α β r) := by
  classical
  intro x y hxv hyv hadj
  have hne : c x ≠ c y := hc x y hxv hyv hadj
  have hcx_in : (kempeSwap G v c α β r x = α ∨ kempeSwap G v c α β r x = β) ↔
      (c x = α ∨ c x = β) := by
    dsimp [kempeSwap]
    split_ifs <;> aesop
  have hcy_in : (kempeSwap G v c α β r y = α ∨ kempeSwap G v c α β r y = β) ↔
      (c y = α ∨ c y = β) := by
    dsimp [kempeSwap]
    split_ifs <;> aesop
  by_cases hxab : c x = α ∨ c x = β
  · by_cases hyab : c y = α ∨ c y = β
    · have hkadj : kempeAdj G v c α β x y := ⟨hxv, hyv, hadj, hxab, hyab⟩
      have hiff : kempeReach G v c α β r x ↔ kempeReach G v c α β r y :=
        ⟨fun h => h.tail hkadj, fun h => h.tail (kempeAdj_symm hkadj)⟩
      dsimp [kempeSwap]
      by_cases hrx : kempeReach G v c α β r x
      · have hry : kempeReach G v c α β r y := hiff.mp hrx
        rw [if_pos hrx, if_pos hry]
        rcases hxab with hxa | hxb <;> rcases hyab with hya | hyb
        · exact absurd (hxa.trans hya.symm) hne
        · have hy_not_a : c y ≠ α := fun h => hne (hxa.trans h.symm)
          rw [if_pos hxa, if_neg hy_not_a, if_pos hyb]
          exact fun hba => hne (hxa.trans (hba.symm.trans hyb.symm))
        · have hx_not_a : c x ≠ α := fun h => hne (h.trans hya.symm)
          rw [if_neg hx_not_a, if_pos hxb, if_pos hya]
          exact fun hab => hne (hxb.trans (hab.symm.trans hya.symm))
        · exact absurd (hxb.trans hyb.symm) hne
      · have hry : ¬ kempeReach G v c α β r y := fun hy => hrx (hiff.mpr hy)
        rw [if_neg hrx, if_neg hry]
        exact hne
    · intro heq
      apply hyab
      rw [← hcy_in, ← heq, hcx_in]
      exact hxab
  · by_cases hyab : c y = α ∨ c y = β
    · intro heq
      apply hxab
      rw [← hcx_in, heq, hcy_in]
      exact hyab
    · have hx_eq : kempeSwap G v c α β r x = c x := by
        dsimp [kempeSwap]; split_ifs <;> aesop
      have hy_eq : kempeSwap G v c α β r y = c y := by
        dsimp [kempeSwap]; split_ifs <;> aesop
      rw [hx_eq, hy_eq]
      exact hne

private def kempeNeighbors {m d : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (v : Fin m) (c : Fin m → Fin d) (α β : Fin d) (x : Fin m) : Finset (Fin m) :=
  ((G.neighborFinset x).erase v).filter (fun y => c y = α ∨ c y = β)

private lemma mem_kempeNeighbors_iff {m d : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {v : Fin m} {c : Fin m → Fin d} {α β : Fin d} {x y : Fin m}
    (hxv : x ≠ v) (hxab : c x = α ∨ c x = β) :
    y ∈ kempeNeighbors G v c α β x ↔ kempeAdj G v c α β x y := by
  simp only [kempeNeighbors, Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
    kempeAdj]
  exact ⟨fun ⟨⟨hyv, hadj⟩, hyab⟩ => ⟨hxv, hyv, hadj, hxab, hyab⟩,
    fun ⟨_, hyv, hadj, _, hyab⟩ => ⟨⟨hyv, hadj⟩, hyab⟩⟩

private lemma validOutside_surj_and_inj {m d : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {v : Fin m} (hdeg_v : G.degree v = d) (hno : ¬ Nonempty (G.Coloring (Fin d)))
    {c : Fin m → Fin d} (hc : ValidOutside G v c) :
    (∀ α : Fin d, ∃ u ∈ G.neighborFinset v, c u = α) ∧
      Set.InjOn c (G.neighborFinset v : Set (Fin m)) := by
  have hsurj : ∀ α : Fin d, ∃ u ∈ G.neighborFinset v, c u = α := by
    intro α
    by_contra hmiss
    push_neg at hmiss
    apply hno
    refine ⟨SimpleGraph.Coloring.mk (Function.update c v α) ?_⟩
    intro x y hadj
    by_cases hxv : x = v
    · subst hxv
      have hyv : y ≠ x := (G.ne_of_adj hadj).symm
      rw [Function.update_self, Function.update_of_ne hyv]
      exact (hmiss y ((G.mem_neighborFinset x y).mpr hadj)).symm
    · by_cases hyv : y = v
      · subst hyv
        rw [Function.update_of_ne hxv, Function.update_self]
        exact hmiss x ((G.mem_neighborFinset y x).mpr hadj.symm)
      · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
        exact hc x y hxv hyv hadj
  have himg_eq : (G.neighborFinset v).image c = Finset.univ := by
    ext α
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    exact hsurj α
  have hcard_img : ((G.neighborFinset v).image c).card = (G.neighborFinset v).card := by
    rw [himg_eq, Finset.card_univ, Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree,
      hdeg_v]
  exact ⟨hsurj, Finset.injOn_of_card_image_eq hcard_img⟩

private noncomputable def neighOfColor {m d : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (v : Fin m) (hdeg_v : G.degree v = d) (hno : ¬ Nonempty (G.Coloring (Fin d)))
    (c : Fin m → Fin d) (hc : ValidOutside G v c) (α : Fin d) : Fin m :=
  Classical.choose ((validOutside_surj_and_inj hdeg_v hno hc).1 α)

private lemma neighOfColor_spec {m d : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {v : Fin m} (hdeg_v : G.degree v = d) (hno : ¬ Nonempty (G.Coloring (Fin d)))
    {c : Fin m → Fin d} (hc : ValidOutside G v c) (α : Fin d) :
    neighOfColor G v hdeg_v hno c hc α ∈ G.neighborFinset v ∧
      c (neighOfColor G v hdeg_v hno c hc α) = α :=
  Classical.choose_spec ((validOutside_surj_and_inj hdeg_v hno hc).1 α)

private lemma eq_neighOfColor_of_mem {m d : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {v : Fin m} (hdeg_v : G.degree v = d) (hno : ¬ Nonempty (G.Coloring (Fin d)))
    {c : Fin m → Fin d} (hc : ValidOutside G v c) {u : Fin m}
    (hu : u ∈ G.neighborFinset v) {α : Fin d} (hcu : c u = α) :
    u = neighOfColor G v hdeg_v hno c hc α := by
  have hspec := neighOfColor_spec hdeg_v hno hc α
  exact (validOutside_surj_and_inj hdeg_v hno hc).2 hu hspec.1 (hcu.trans hspec.2.symm)

private lemma kempeReach_neigh {m d : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {v : Fin m} (hdeg_v : G.degree v = d) (hno : ¬ Nonempty (G.Coloring (Fin d)))
    {c : Fin m → Fin d} (hc : ValidOutside G v c) {α β : Fin d} (hab : α ≠ β) :
    kempeReach G v c α β (neighOfColor G v hdeg_v hno c hc α)
      (neighOfColor G v hdeg_v hno c hc β) := by
  classical
  let uα := neighOfColor G v hdeg_v hno c hc α
  let uβ := neighOfColor G v hdeg_v hno c hc β
  have huα := neighOfColor_spec hdeg_v hno hc α
  have huβ := neighOfColor_spec hdeg_v hno hc β
  by_contra hnot
  let c' := kempeSwap G v c α β uα
  have hc' : ValidOutside G v c' := validOutside_kempeSwap G v c hc α β uα
  rcases (validOutside_surj_and_inj hdeg_v hno hc').1 α with ⟨w, hw_mem, hcw⟩
  by_cases h1 : c w = α
  · have hw_eq : w = uα := eq_neighOfColor_of_mem hdeg_v hno hc hw_mem h1
    subst hw_eq
    have hswap : c' uα = β := by
      have hrefl_uα : kempeReach G v c α β uα uα := Relation.ReflTransGen.refl
      change (if kempeReach G v c α β uα uα then
        (if c uα = α then β else if c uα = β then α else c uα) else c uα) = β
      rw [if_pos hrefl_uα, if_pos huα.2]
    exact hab (hcw.symm.trans hswap)
  · by_cases h2 : c w = β
    · have hw_eq : w = uβ := eq_neighOfColor_of_mem hdeg_v hno hc hw_mem h2
      subst hw_eq
      have hswap : c' uβ = β := by
        change (if kempeReach G v c α β uα uβ then
          (if c uβ = α then β else if c uβ = β then α else c uβ) else c uβ) = β
        rw [if_neg hnot, huβ.2]
      exact hab (hcw.symm.trans hswap)
    · have hswap : c' w = c w := by
        dsimp [c', kempeSwap]
        split_ifs <;> aesop
      exact h1 (hswap.symm.trans hcw)

private lemma exists_free_color_outside_pair {m d : ℕ} (hd : 4 ≤ d)
    (S K : Finset (Fin m)) (c : Fin m → Fin d)
    (α β : Fin d) (hab : α ≠ β)
    (hcard_diff : (S \ K).card < d - 2)
    (hK_colors : ∀ y ∈ K, c y = α ∨ c y = β) :
    ∃ δ : Fin d, δ ≠ α ∧ δ ≠ β ∧ ∀ y ∈ S, c y ≠ δ := by
  let Avail : Finset (Fin d) := (Finset.univ.erase α).erase β
  have hα_mem : α ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ α
  have hβ_mem : β ∈ (Finset.univ : Finset (Fin d)).erase α :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ β⟩
  have hAvail_card : Avail.card = d - 2 := by
    rw [Finset.card_erase_of_mem hβ_mem, Finset.card_erase_of_mem hα_mem,
      Finset.card_univ, Fintype.card_fin]
    omega
  have himg_lt : ((S \ K).image c).card < Avail.card := by
    calc ((S \ K).image c).card ≤ (S \ K).card := Finset.card_image_le
      _ < d - 2 := hcard_diff
      _ = Avail.card := hAvail_card.symm
  rcases Finset.exists_mem_notMem_of_card_lt_card himg_lt with ⟨δ, hδ_mem, hδ_not⟩
  rw [Finset.mem_erase, Finset.mem_erase] at hδ_mem
  have hδβ : δ ≠ β := hδ_mem.1
  have hδα : δ ≠ α := hδ_mem.2.1
  refine ⟨δ, hδα, hδβ, ?_⟩
  intro y hyS hcy
  by_cases hyK : y ∈ K
  · rcases hK_colors y hyK with hya | hyb
    · exact hδα (hcy.symm.trans hya)
    · exact hδβ (hcy.symm.trans hyb)
  · apply hδ_not
    exact Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hyS, hyK⟩, hcy⟩

private lemma kempeNeighbors_neigh_card_le_one {m d : ℕ} (hd : 4 ≤ d)
    {G : SimpleGraph (Fin m)} [DecidableRel G.Adj] {v : Fin m}
    (hreg : ∀ x : Fin m, G.degree x = d) (hno : ¬ Nonempty (G.Coloring (Fin d)))
    {c : Fin m → Fin d} (hc : ValidOutside G v c) {α β : Fin d} (hab : α ≠ β) :
    (kempeNeighbors G v c α β (neighOfColor G v (hreg v) hno c hc α)).card ≤ 1 := by
  let uα := neighOfColor G v (hreg v) hno c hc α
  have huα := neighOfColor_spec (hreg v) hno hc α
  have hv_in : v ∈ G.neighborFinset uα :=
    (G.mem_neighborFinset uα v).mpr ((G.mem_neighborFinset v uα).mp huα.1).symm
  let S : Finset (Fin m) := (G.neighborFinset uα).erase v
  let K : Finset (Fin m) := kempeNeighbors G v c α β uα
  have hK_sub : K ⊆ S := Finset.filter_subset _ _
  have hS_card : S.card = d - 1 := by
    rw [Finset.card_erase_of_mem hv_in, G.card_neighborFinset_eq_degree uα, hreg uα]
  by_contra hgt
  change ¬ K.card ≤ 1 at hgt
  have hK_ge2 : 2 ≤ K.card := by omega
  have hdiff_lt : (S \ K).card < d - 2 := by
    rw [Finset.card_sdiff_of_subset hK_sub, hS_card]
    omega
  rcases exists_free_color_outside_pair hd S K c α β hab hdiff_lt
    (fun y hy => (Finset.mem_filter.mp hy).2) with ⟨δ, hδα, _, hδS⟩
  let c' : Fin m → Fin d := Function.update c uα δ
  have hc' : ValidOutside G v c' := by
    intro x y hxv hyv hadj
    dsimp only [c']
    by_cases hxu : x = uα
    · have hyu : y ≠ uα := by
        rw [← hxu]
        exact (G.ne_of_adj hadj).symm
      have hadj_u : G.Adj uα y := hxu ▸ hadj
      have hyS : y ∈ S := Finset.mem_erase.mpr ⟨hyv, (G.mem_neighborFinset uα y).mpr hadj_u⟩
      rw [hxu, Function.update_self, Function.update_of_ne hyu]
      exact (hδS y hyS).symm
    · by_cases hyu : y = uα
      · have hadj_u : G.Adj uα x := hyu ▸ hadj.symm
        have hxS : x ∈ S := Finset.mem_erase.mpr ⟨hxv, (G.mem_neighborFinset uα x).mpr hadj_u⟩
        rw [hyu, Function.update_of_ne hxu, Function.update_self]
        exact hδS x hxS
      · rw [Function.update_of_ne hxu, Function.update_of_ne hyu]
        exact hc x y hxv hyv hadj
  rcases (validOutside_surj_and_inj (hreg v) hno hc').1 α with ⟨w, hw_mem, hcw'⟩
  by_cases hwu : w = uα
  · rw [hwu] at hcw'
    dsimp only [c'] at hcw'
    rw [Function.update_self] at hcw'
    exact hδα hcw'
  · dsimp only [c'] at hcw'
    rw [Function.update_of_ne hwu] at hcw'
    exact hwu (eq_neighOfColor_of_mem (hreg v) hno hc hw_mem hcw')

private lemma validOutside_update_non_neighbor {m d : ℕ} {G : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] {v : Fin m} {c : Fin m → Fin d} (hc : ValidOutside G v c)
    {z : Fin m} (hzv : z ≠ v) {δ : Fin d}
    (hδ : ∀ y ∈ (G.neighborFinset z).erase v, c y ≠ δ) :
    ValidOutside G v (Function.update c z δ) := by
  intro x y hxv hyv hadj
  by_cases hxz : x = z
  · subst hxz
    have hyz : y ≠ x := (G.ne_of_adj hadj).symm
    have hyS : y ∈ (G.neighborFinset x).erase v :=
      Finset.mem_erase.mpr ⟨hyv, (G.mem_neighborFinset x y).mpr hadj⟩
    rw [Function.update_self, Function.update_of_ne hyz]
    exact (hδ y hyS).symm
  · by_cases hyz : y = z
    · subst hyz
      have hxS : x ∈ (G.neighborFinset y).erase v :=
        Finset.mem_erase.mpr ⟨hxv, (G.mem_neighborFinset y x).mpr hadj.symm⟩
      rw [Function.update_of_ne hxz, Function.update_self]
      exact hδ x hxS
    · rw [Function.update_of_ne hxz, Function.update_of_ne hyz]
      exact hc x y hxv hyv hadj

private lemma prefix_closed_not_reach {m d : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {v : Fin m} {c c' : Fin m → Fin d} {α β : Fin d}
    (l : List (Fin m)) (hnodup : l.Nodup) (hchain : l.IsChain (kempeAdj G v c α β))
    (i : ℕ) (hi_pos : 0 < i) (hi_lt : i < l.length - 1)
    (hc'_z : c' (l[i]'(by omega)) ≠ α ∧ c' (l[i]'(by omega)) ≠ β)
    (hc'_other : ∀ y : Fin m, y ≠ l[i]'(by omega) → c' y = c y)
    (hdeg0 : (kempeNeighbors G v c α β (l[0]'(by omega))).card ≤ 1)
    (hdeg_pre : ∀ j : ℕ, (hj : j < i) → 0 < j →
      (kempeNeighbors G v c α β (l[j]'(by omega))).card ≤ 2) :
    ¬ kempeReach G v c' α β (l[0]'(by omega)) (l[l.length - 1]'(by omega)) := by
  let z : Fin m := l[i]'(by omega)
  let Pre : Finset (Fin m) := (l.take i).toFinset
  have hclosed : ∀ p ∈ Pre, ∀ q : Fin m, kempeAdj G v c' α β p q → q ∈ Pre := by
    intro p hp q hkpq
    rw [List.mem_toFinset, List.mem_take_iff_getElem] at hp
    rcases hp with ⟨j, hj_lt, rfl⟩
    have hj_lt_i : j < i := by omega
    have hj_lt_len : j < l.length := by omega
    have hp_ne_z : l[j] ≠ z := by
      intro heq
      exact (Nat.ne_of_lt hj_lt_i) ((List.Nodup.getElem_inj_iff hnodup).mp heq)
    have hq_ne_z : q ≠ z := by
      intro hqz
      subst hqz
      rcases hkpq.2.2.2.2 with hqa | hqb
      · exact hc'_z.1 hqa
      · exact hc'_z.2 hqb
    have hcp : c (l[j]) = α ∨ c (l[j]) = β := by
      rw [← hc'_other (l[j]) hp_ne_z]
      exact hkpq.2.2.2.1
    have hcq : c q = α ∨ c q = β := by
      rw [← hc'_other q hq_ne_z]
      exact hkpq.2.2.2.2
    have hq_mem_K : q ∈ kempeNeighbors G v c α β (l[j]) :=
      (mem_kempeNeighbors_iff hkpq.1 hcp).mpr ⟨hkpq.1, hkpq.2.1, hkpq.2.2.1, hcp, hcq⟩
    by_cases hj0 : j = 0
    · subst hj0
      have h1_lt : 1 < l.length := by omega
      have hadj01 : kempeAdj G v c α β (l[0]) (l[1]) :=
        List.IsChain.getElem hchain 0 (by omega)
      have hl1_mem : l[1] ∈ kempeNeighbors G v c α β (l[0]) :=
        (mem_kempeNeighbors_iff hadj01.1 hadj01.2.2.2.1).mpr hadj01
      have hq_eq_l1 : q = l[1] := by
        by_contra hne1
        have hsub : ({q, l[1]} : Finset (Fin m)) ⊆ kempeNeighbors G v c α β (l[0]) := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        have h2le : 2 ≤ (kempeNeighbors G v c α β (l[0])).card := by
          calc 2 = ({q, l[1]} : Finset (Fin m)).card := (Finset.card_pair hne1).symm
            _ ≤ (kempeNeighbors G v c α β (l[0])).card := Finset.card_le_card hsub
        omega
      subst hq_eq_l1
      have h1_ne_i : 1 ≠ i := by
        intro h1i
        apply hq_ne_z
        dsimp [z]
        congr 1
      have h1_lt_i : 1 < i := by omega
      rw [List.mem_toFinset, List.mem_take_iff_getElem]
      exact ⟨1, by omega, rfl⟩
    · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
      have hadj_prev : kempeAdj G v c α β (l[j - 1]'(by omega)) (l[j]) := by
        have hstep := List.IsChain.getElem hchain (j - 1) (by omega)
        have hidx : j - 1 + 1 = j := by omega
        simpa [hidx] using hstep
      have hadj_next : kempeAdj G v c α β (l[j]) (l[j + 1]'(by omega)) :=
        List.IsChain.getElem hchain j (by omega)
      have hprev_mem : l[j - 1]'(by omega) ∈ kempeNeighbors G v c α β (l[j]) :=
        (mem_kempeNeighbors_iff hadj_next.1 hadj_next.2.2.2.1).mpr (kempeAdj_symm hadj_prev)
      have hnext_mem : l[j + 1]'(by omega) ∈ kempeNeighbors G v c α β (l[j]) :=
        (mem_kempeNeighbors_iff hadj_next.1 hadj_next.2.2.2.1).mpr hadj_next
      have hprev_ne_next : (l[j - 1]'(by omega)) ≠ (l[j + 1]'(by omega)) := by
        intro heq
        have hinj := (List.Nodup.getElem_inj_iff hnodup).mp heq
        omega
      have hpair_sub : ({l[j - 1]'(by omega), l[j + 1]'(by omega)} : Finset (Fin m)) ⊆
          kempeNeighbors G v c α β (l[j]) := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have hK_eq : kempeNeighbors G v c α β (l[j]) =
          {l[j - 1]'(by omega), l[j + 1]'(by omega)} := by
        apply (Finset.eq_of_subset_of_card_le hpair_sub ?_).symm
        rw [Finset.card_pair hprev_ne_next]
        exact hdeg_pre j hj_lt_i hj_pos
      rw [hK_eq, Finset.mem_insert, Finset.mem_singleton] at hq_mem_K
      rcases hq_mem_K with hq_prev | hq_next
      · rw [hq_prev, List.mem_toFinset, List.mem_take_iff_getElem]
        exact ⟨j - 1, by omega, rfl⟩
      · have hjp1_ne_i : j + 1 ≠ i := by
          intro hji
          apply hq_ne_z
          rw [hq_next]
          dsimp [z]
          congr 1
        rw [hq_next, List.mem_toFinset, List.mem_take_iff_getElem]
        exact ⟨j + 1, by omega, rfl⟩
  have h0_mem : (l[0]'(by omega)) ∈ Pre := by
    rw [List.mem_toFinset, List.mem_take_iff_getElem]
    exact ⟨0, by omega, rfl⟩
  have hlast_not_mem : (l[l.length - 1]'(by omega)) ∉ Pre := by
    rw [List.mem_toFinset, List.mem_take_iff_getElem]
    rintro ⟨j, hj, heq⟩
    have hinj := (List.Nodup.getElem_inj_iff hnodup).mp heq
    omega
  intro hreach
  have hall : ∀ x y : Fin m, kempeReach G v c' α β x y → x ∈ Pre → y ∈ Pre := by
    intro x y hr
    induction hr with
    | refl => exact id
    | tail _ hstep ih => exact fun hx => hclosed _ (ih hx) _ hstep
  exact hlast_not_mem (hall _ _ hreach h0_mem)

private lemma kempe_path_structure {m d : ℕ} (hd : 4 ≤ d)
    {G : SimpleGraph (Fin m)} [DecidableRel G.Adj] {v : Fin m}
    (hreg : ∀ x : Fin m, G.degree x = d) (hno : ¬ Nonempty (G.Coloring (Fin d)))
    {c : Fin m → Fin d} (hc : ValidOutside G v c) {α β : Fin d} (hab : α ≠ β) :
    ∃ l : List (Fin m),
      l.Nodup ∧
      2 ≤ l.length ∧
      (∀ (h0 : 0 < l.length), l[0]'h0 = neighOfColor G v (hreg v) hno c hc α) ∧
      (∀ (hk : l.length - 1 < l.length),
        l[l.length - 1]'hk = neighOfColor G v (hreg v) hno c hc β) ∧
      l.IsChain (kempeAdj G v c α β) ∧
      (∀ i : ℕ, (hi : i < l.length) → 0 < i → i < l.length - 1 →
        l[i]'hi ∉ G.neighborFinset v ∧
        (kempeNeighbors G v c α β (l[i]'hi)).card = 2) ∧
      (∀ w : Fin m, kempeReach G v c α β (neighOfColor G v (hreg v) hno c hc α) w →
        w ∈ l.toFinset) := by
  classical
  let uα := neighOfColor G v (hreg v) hno c hc α
  let uβ := neighOfColor G v (hreg v) hno c hc β
  have huα := neighOfColor_spec (hreg v) hno hc α
  have huβ := neighOfColor_spec (hreg v) hno hc β
  have huα_ne_uβ : uα ≠ uβ := fun h => hab (huα.2.symm.trans ((congr_arg c h).trans huβ.2))
  rcases exists_nodup_chain (kempeAdj G v c α β) (kempeReach_neigh (hreg v) hno hc hab)
    with ⟨l, hnodup, hne, hhead, hlast, hchain⟩
  have hlen_pos : 0 < l.length := List.length_pos_of_ne_nil hne
  have hl0 : l[0]'hlen_pos = uα := by
    cases l with
    | nil => exact (hne rfl).elim
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      exact hhead
  have hlk : l[l.length - 1]'(by omega) = uβ := by
    rw [List.getLast?_eq_getElem?] at hlast
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hlast
    exact hlast
  have hlen_ge2 : 2 ≤ l.length := by
    by_contra hlt2
    have hlen1 : l.length = 1 := by omega
    have heq0 : l.length - 1 = 0 := by omega
    have hsame : uα = uβ := by
      rw [← hl0, ← hlk]
      congr 1
      omega
    exact huα_ne_uβ hsame
  have hint_non_neigh : ∀ i : ℕ, (hi : i < l.length) → 0 < i → i < l.length - 1 →
      l[i]'hi ∉ G.neighborFinset v := by
    intro i hi hi_pos hi_lt hmem
    have hadj_prev : kempeAdj G v c α β (l[i - 1]'(by omega)) (l[i]'hi) := by
      have hstep := List.IsChain.getElem hchain (i - 1) (by omega)
      have hidx : i - 1 + 1 = i := by omega
      simpa [hidx] using hstep
    rcases hadj_prev.2.2.2.2 with hca | hcb
    · have heq : l[i]'hi = l[0]'hlen_pos :=
        (eq_neighOfColor_of_mem (hreg v) hno hc hmem hca).trans hl0.symm
      have hinj := (List.Nodup.getElem_inj_iff hnodup).mp heq
      omega
    · have heq : l[i]'hi = l[l.length - 1]'(by omega) :=
        (eq_neighOfColor_of_mem (hreg v) hno hc hmem hcb).trans hlk.symm
      have hinj := (List.Nodup.getElem_inj_iff hnodup).mp heq
      omega
  have hdeg0 : (kempeNeighbors G v c α β (l[0]'hlen_pos)).card ≤ 1 := by
    rw [hl0]
    exact kempeNeighbors_neigh_card_le_one hd hreg hno hc hab
  have hdegk : (kempeNeighbors G v c α β (l[l.length - 1]'(by omega))).card ≤ 1 := by
    rw [hlk]
    have hsymm : kempeNeighbors G v c α β uβ = kempeNeighbors G v c β α uβ := by
      ext y
      simp only [kempeNeighbors, Finset.mem_filter, or_comm]
    rw [hsymm]
    exact kempeNeighbors_neigh_card_le_one hd hreg hno hc hab.symm
  have hint_le2 : ∀ i : ℕ, (hi : i < l.length) → 0 < i → i < l.length - 1 →
      (kempeNeighbors G v c α β (l[i]'hi)).card ≤ 2 := by
    by_contra hnot_all
    push_neg at hnot_all
    have hex : ∃ i : ℕ, ∃ hi : i < l.length, 0 < i ∧ i < l.length - 1 ∧
        3 ≤ (kempeNeighbors G v c α β (l[i]'hi)).card := by
      rcases hnot_all with ⟨i, hi, h1, h2, h3⟩
      exact ⟨i, hi, h1, h2, by omega⟩
    let i₀ : ℕ := Nat.find hex
    rcases Nat.find_spec hex with ⟨hi₀, hi₀_pos, hi₀_lt, hi₀_ge3⟩
    have hmin : ∀ j : ℕ, (hj : j < i₀) → 0 < j →
        (kempeNeighbors G v c α β (l[j]'(by omega))).card ≤ 2 := by
      intro j hj hj_pos
      by_contra hgt2
      have hspec_j : ∃ hj' : j < l.length, 0 < j ∧ j < l.length - 1 ∧
          3 ≤ (kempeNeighbors G v c α β (l[j]'hj')).card :=
        ⟨by omega, hj_pos, by omega, by omega⟩
      exact Nat.find_min hex hj hspec_j
    let z : Fin m := l[i₀]'hi₀
    have hz_not_neigh : z ∉ G.neighborFinset v := hint_non_neigh i₀ hi₀ hi₀_pos hi₀_lt
    have hadj_z : kempeAdj G v c α β (l[i₀ - 1]'(by omega)) z := by
      have hstep := List.IsChain.getElem hchain (i₀ - 1) (by omega)
      have hidx : i₀ - 1 + 1 = i₀ := by omega
      simpa [z, hidx] using hstep
    let S : Finset (Fin m) := (G.neighborFinset z).erase v
    let K : Finset (Fin m) := kempeNeighbors G v c α β z
    have hK_sub : K ⊆ S := Finset.filter_subset _ _
    have hS_le : S.card ≤ d :=
      (Finset.card_erase_le).trans (by rw [G.card_neighborFinset_eq_degree z, hreg z])
    have hK_ge3 : 3 ≤ K.card := hi₀_ge3
    have hdiff_lt : (S \ K).card < d - 2 := by
      rw [Finset.card_sdiff_of_subset hK_sub]
      omega
    rcases exists_free_color_outside_pair hd S K c α β hab hdiff_lt
      (fun y hy => (Finset.mem_filter.mp hy).2) with ⟨δ, hδα, hδβ, hδS⟩
    let c' : Fin m → Fin d := Function.update c z δ
    have hc' : ValidOutside G v c' := validOutside_update_non_neighbor hc hadj_z.2.1 hδS
    have huα'_eq : neighOfColor G v (hreg v) hno c' hc' α = uα := by
      symm
      apply eq_neighOfColor_of_mem (hreg v) hno hc' huα.1
      have hne_z : uα ≠ z := fun h => hz_not_neigh (h ▸ huα.1)
      dsimp only [c']
      rw [Function.update_of_ne hne_z]
      exact huα.2
    have huβ'_eq : neighOfColor G v (hreg v) hno c' hc' β = uβ := by
      symm
      apply eq_neighOfColor_of_mem (hreg v) hno hc' huβ.1
      have hne_z : uβ ≠ z := fun h => hz_not_neigh (h ▸ huβ.1)
      dsimp only [c']
      rw [Function.update_of_ne hne_z]
      exact huβ.2
    have hreach' : kempeReach G v c' α β (l[0]'hlen_pos) (l[l.length - 1]'(by omega)) := by
      rw [hl0, hlk, ← huα'_eq, ← huβ'_eq]
      exact kempeReach_neigh (hreg v) hno hc' hab
    have hnot_reach' : ¬ kempeReach G v c' α β (l[0]'hlen_pos) (l[l.length - 1]'(by omega)) := by
      refine prefix_closed_not_reach (c := c) (c' := c') l hnodup hchain i₀ hi₀_pos hi₀_lt
        ?_ ?_ hdeg0 hmin
      · dsimp only [c', z]
        rw [Function.update_self]
        exact ⟨hδα, hδβ⟩
      · intro y hy
        exact Function.update_of_ne hy δ c
    exact hnot_reach' hreach'
  have hint_eq2 : ∀ i : ℕ, (hi : i < l.length) → 0 < i → i < l.length - 1 →
      (kempeNeighbors G v c α β (l[i]'hi)).card = 2 := by
    intro i hi hi_pos hi_lt
    have hadj_prev : kempeAdj G v c α β (l[i - 1]'(by omega)) (l[i]'hi) := by
      have hstep := List.IsChain.getElem hchain (i - 1) (by omega)
      have hidx : i - 1 + 1 = i := by omega
      simpa [hidx] using hstep
    have hadj_next : kempeAdj G v c α β (l[i]'hi) (l[i + 1]'(by omega)) :=
      List.IsChain.getElem hchain i (by omega)
    have hprev_mem : l[i - 1]'(by omega) ∈ kempeNeighbors G v c α β (l[i]'hi) :=
      (mem_kempeNeighbors_iff hadj_next.1 hadj_next.2.2.2.1).mpr (kempeAdj_symm hadj_prev)
    have hnext_mem : l[i + 1]'(by omega) ∈ kempeNeighbors G v c α β (l[i]'hi) :=
      (mem_kempeNeighbors_iff hadj_next.1 hadj_next.2.2.2.1).mpr hadj_next
    have hprev_ne_next : (l[i - 1]'(by omega)) ≠ (l[i + 1]'(by omega)) := by
      intro heq
      have hinj := (List.Nodup.getElem_inj_iff hnodup).mp heq
      omega
    have hsub : ({l[i - 1]'(by omega), l[i + 1]'(by omega)} : Finset (Fin m)) ⊆
        kempeNeighbors G v c α β (l[i]'hi) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have h2le : 2 ≤ (kempeNeighbors G v c α β (l[i]'hi)).card := by
      calc 2 = ({l[i - 1]'(by omega), l[i + 1]'(by omega)} : Finset (Fin m)).card :=
          (Finset.card_pair hprev_ne_next).symm
        _ ≤ (kempeNeighbors G v c α β (l[i]'hi)).card := Finset.card_le_card hsub
    exact le_antisymm (hint_le2 i hi hi_pos hi_lt) h2le
  have hclosed_full : ∀ p ∈ l.toFinset, ∀ q : Fin m, kempeAdj G v c α β p q → q ∈ l.toFinset := by
    intro p hp q hkpq
    rw [List.mem_toFinset, List.mem_iff_getElem] at hp
    rcases hp with ⟨j, hj, rfl⟩
    have hq_mem_K : q ∈ kempeNeighbors G v c α β (l[j]'hj) :=
      (mem_kempeNeighbors_iff hkpq.1 hkpq.2.2.2.1).mpr hkpq
    by_cases hj0 : j = 0
    · subst hj0
      have hadj01 : kempeAdj G v c α β (l[0]'hlen_pos) (l[1]'(by omega)) :=
        List.IsChain.getElem hchain 0 (by omega)
      have hl1_mem : l[1]'(by omega) ∈ kempeNeighbors G v c α β (l[0]'hlen_pos) :=
        (mem_kempeNeighbors_iff hadj01.1 hadj01.2.2.2.1).mpr hadj01
      have hq_eq : q = l[1]'(by omega) := by
        by_contra hne1
        have hsub : ({q, l[1]'(by omega)} : Finset (Fin m)) ⊆
            kempeNeighbors G v c α β (l[0]'hlen_pos) := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        have h2le : 2 ≤ (kempeNeighbors G v c α β (l[0]'hlen_pos)).card := by
          calc 2 = ({q, l[1]'(by omega)} : Finset (Fin m)).card := (Finset.card_pair hne1).symm
            _ ≤ (kempeNeighbors G v c α β (l[0]'hlen_pos)).card := Finset.card_le_card hsub
        omega
      subst hq_eq
      exact List.mem_toFinset.mpr (List.getElem_mem _)
    · by_cases hjk : j = l.length - 1
      · subst hjk
        have hadjk : kempeAdj G v c α β (l[l.length - 2]'(by omega)) (l[l.length - 1]'hj) := by
          have hstep := List.IsChain.getElem hchain (l.length - 2) (by omega)
          have hidx : l.length - 2 + 1 = l.length - 1 := by omega
          simpa [hidx] using hstep
        have hprev_mem : l[l.length - 2]'(by omega) ∈
            kempeNeighbors G v c α β (l[l.length - 1]'hj) :=
          (mem_kempeNeighbors_iff hkpq.1 hkpq.2.2.2.1).mpr (kempeAdj_symm hadjk)
        have hq_eq : q = l[l.length - 2]'(by omega) := by
          by_contra hne2
          have hsub : ({q, l[l.length - 2]'(by omega)} : Finset (Fin m)) ⊆
              kempeNeighbors G v c α β (l[l.length - 1]'hj) := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption
          have h2le : 2 ≤ (kempeNeighbors G v c α β (l[l.length - 1]'hj)).card := by
            calc 2 = ({q, l[l.length - 2]'(by omega)} : Finset (Fin m)).card :=
                (Finset.card_pair hne2).symm
              _ ≤ (kempeNeighbors G v c α β (l[l.length - 1]'hj)).card :=
                Finset.card_le_card hsub
          omega
        subst hq_eq
        exact List.mem_toFinset.mpr (List.getElem_mem _)
      · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
        have hj_lt : j < l.length - 1 := by omega
        have hadj_prev : kempeAdj G v c α β (l[j - 1]'(by omega)) (l[j]'hj) := by
          have hstep := List.IsChain.getElem hchain (j - 1) (by omega)
          have hidx : j - 1 + 1 = j := by omega
          simpa [hidx] using hstep
        have hadj_next : kempeAdj G v c α β (l[j]'hj) (l[j + 1]'(by omega)) :=
          List.IsChain.getElem hchain j (by omega)
        have hprev_mem : l[j - 1]'(by omega) ∈ kempeNeighbors G v c α β (l[j]'hj) :=
          (mem_kempeNeighbors_iff hadj_next.1 hadj_next.2.2.2.1).mpr (kempeAdj_symm hadj_prev)
        have hnext_mem : l[j + 1]'(by omega) ∈ kempeNeighbors G v c α β (l[j]'hj) :=
          (mem_kempeNeighbors_iff hadj_next.1 hadj_next.2.2.2.1).mpr hadj_next
        have hprev_ne_next : (l[j - 1]'(by omega)) ≠ (l[j + 1]'(by omega)) := by
          intro heq
          have hinj := (List.Nodup.getElem_inj_iff hnodup).mp heq
          omega
        have hsub : ({l[j - 1]'(by omega), l[j + 1]'(by omega)} : Finset (Fin m)) ⊆
            kempeNeighbors G v c α β (l[j]'hj) := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        have hK_eq : kempeNeighbors G v c α β (l[j]'hj) =
            {l[j - 1]'(by omega), l[j + 1]'(by omega)} := by
          apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
          rw [Finset.card_pair hprev_ne_next]
          exact hint_le2 j hj hj_pos hj_lt
        rw [hK_eq, Finset.mem_insert, Finset.mem_singleton] at hq_mem_K
        rcases hq_mem_K with rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _)
  refine ⟨l, hnodup, hlen_ge2, fun _ => hl0, fun _ => hlk, hchain,
    fun i hi h1 h2 => ⟨hint_non_neigh i hi h1 h2, hint_eq2 i hi h1 h2⟩, ?_⟩
  intro w hreach
  have hall : ∀ x y : Fin m, kempeReach G v c α β x y → x ∈ l.toFinset → y ∈ l.toFinset := by
    intro x y hr
    induction hr with
    | refl => exact id
    | tail _ hstep ih => exact fun hx => hclosed_full _ (ih hx) _ hstep
  have huα_in : uα ∈ l.toFinset := by
    rw [← hl0]
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  exact hall uα w hreach huα_in

private lemma kempeReach_color_mem {m d : ℕ} {G : SimpleGraph (Fin m)} {v : Fin m}
    {c : Fin m → Fin d} {α β : Fin d} {x y : Fin m}
    (hx : c x = α ∨ c x = β) (hr : kempeReach G v c α β x y) :
    c y = α ∨ c y = β := by
  induction hr with
  | refl => exact hx
  | tail _ hstep _ => exact hstep.2.2.2.2

private lemma disjoint_kempeReach_of_three_colors {m d : ℕ} (hd : 4 ≤ d)
    {G : SimpleGraph (Fin m)} [DecidableRel G.Adj] {v : Fin m}
    (hreg : ∀ x : Fin m, G.degree x = d) (hno : ¬ Nonempty (G.Coloring (Fin d)))
    {c : Fin m → Fin d} (hc : ValidOutside G v c)
    {α β γ : Fin d} (hab : α ≠ β) (hac : α ≠ γ) (hbc : β ≠ γ)
    {z : Fin m}
    (hr1 : kempeReach G v c α β (neighOfColor G v (hreg v) hno c hc α) z)
    (hr2 : kempeReach G v c α γ (neighOfColor G v (hreg v) hno c hc α) z) :
    z = neighOfColor G v (hreg v) hno c hc α := by
  classical
  let uα := neighOfColor G v (hreg v) hno c hc α
  let uβ := neighOfColor G v (hreg v) hno c hc β
  let uγ := neighOfColor G v (hreg v) hno c hc γ
  have huα := neighOfColor_spec (hreg v) hno hc α
  have huβ := neighOfColor_spec (hreg v) hno hc β
  have huγ := neighOfColor_spec (hreg v) hno hc γ
  by_contra hne_uα
  have hcz1 : c z = α ∨ c z = β := kempeReach_color_mem (Or.inl huα.2) hr1
  have hcz2 : c z = α ∨ c z = γ := kempeReach_color_mem (Or.inl huα.2) hr2
  have hcz : c z = α := by
    rcases hcz1 with h | h
    · exact h
    · rcases hcz2 with h' | h'
      · exact h'
      · exact (hbc (h.symm.trans h')).elim
  rcases kempe_path_structure hd hreg hno hc hab
    with ⟨l₁, hnd1, hlen1, hl1_0, hl1_k, hch1, hint1, hmem1⟩
  rcases kempe_path_structure hd hreg hno hc hac
    with ⟨l₂, hnd2, hlen2, hl2_0, hl2_k, _, hint2, hmem2⟩
  have hz_in1 : z ∈ l₁.toFinset := hmem1 z hr1
  have hz_in2 : z ∈ l₂.toFinset := hmem2 z hr2
  rw [List.mem_toFinset, List.mem_iff_getElem] at hz_in1 hz_in2
  rcases hz_in1 with ⟨i₁, hi₁, hzi₁⟩
  rcases hz_in2 with ⟨i₂, hi₂, hzi₂⟩
  have hi₁_pos : 0 < i₁ := by
    by_contra h0
    have hi0 : i₁ = 0 := by omega
    subst hi0
    exact hne_uα (hzi₁.symm.trans (hl1_0 hi₁))
  have hi₁_lt : i₁ < l₁.length - 1 := by
    by_contra hge
    have hik : i₁ = l₁.length - 1 := by omega
    have hz_uβ : z = uβ := hzi₁.symm.trans (by simpa [hik] using hl1_k (by omega))
    exact hab (hcz.symm.trans (hz_uβ ▸ huβ.2))
  have hi₂_pos : 0 < i₂ := by
    by_contra h0
    have hi0 : i₂ = 0 := by omega
    subst hi0
    exact hne_uα (hzi₂.symm.trans (hl2_0 hi₂))
  have hi₂_lt : i₂ < l₂.length - 1 := by
    by_contra hge
    have hik : i₂ = l₂.length - 1 := by omega
    have hz_uγ : z = uγ := hzi₂.symm.trans (by simpa [hik] using hl2_k (by omega))
    exact hac (hcz.symm.trans (hz_uγ ▸ huγ.2))
  have hz_not_neigh : z ∉ G.neighborFinset v := by
    rw [← hzi₁]
    exact (hint1 i₁ hi₁ hi₁_pos hi₁_lt).1
  have hzv : z ≠ v := by
    have hadj_prev : kempeAdj G v c α β (l₁[i₁ - 1]'(by omega)) (l₁[i₁]'hi₁) := by
      have hstep := List.IsChain.getElem hch1 (i₁ - 1) (by omega)
      have hidx : i₁ - 1 + 1 = i₁ := by omega
      simpa [hidx] using hstep
    rw [← hzi₁]
    exact hadj_prev.2.1
  have hK1_card : (kempeNeighbors G v c α β z).card = 2 := by
    rw [← hzi₁]
    exact (hint1 i₁ hi₁ hi₁_pos hi₁_lt).2
  have hK2_card : (kempeNeighbors G v c α γ z).card = 2 := by
    rw [← hzi₂]
    exact (hint2 i₂ hi₂ hi₂_pos hi₂_lt).2
  let S : Finset (Fin m) := (G.neighborFinset z).erase v
  let K₁ : Finset (Fin m) := kempeNeighbors G v c α β z
  let K₂ : Finset (Fin m) := kempeNeighbors G v c α γ z
  have hK1_color : ∀ y ∈ K₁, c y = β := by
    intro y hy
    dsimp only [K₁, kempeNeighbors] at hy
    rw [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy
    rcases hy.2 with hya | hyb
    · exact absurd (hcz.trans hya.symm) (hc z y hzv hy.1.1 hy.1.2)
    · exact hyb
  have hK2_color : ∀ y ∈ K₂, c y = γ := by
    intro y hy
    dsimp only [K₂, kempeNeighbors] at hy
    rw [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy
    rcases hy.2 with hya | hyc
    · exact absurd (hcz.trans hya.symm) (hc z y hzv hy.1.1 hy.1.2)
    · exact hyc
  have hdisj_K : Disjoint K₁ K₂ := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact hbc ((hK1_color y hy1).symm.trans (hK2_color y hy2))
  have hU_sub : K₁ ∪ K₂ ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hU_card : (K₁ ∪ K₂).card = 4 := by
    rw [Finset.card_union_of_disjoint hdisj_K, hK1_card, hK2_card]
  have hS_le : S.card ≤ d :=
    (Finset.card_erase_le).trans (by rw [G.card_neighborFinset_eq_degree z, hreg z])
  let Avail : Finset (Fin d) := ((Finset.univ.erase α).erase β).erase γ
  have hα_m : α ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ α
  have hβ_m : β ∈ (Finset.univ : Finset (Fin d)).erase α :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ β⟩
  have hγ_m : γ ∈ ((Finset.univ : Finset (Fin d)).erase α).erase β :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ γ⟩⟩
  have hAvail_card : Avail.card = d - 3 := by
    rw [Finset.card_erase_of_mem hγ_m, Finset.card_erase_of_mem hβ_m,
      Finset.card_erase_of_mem hα_m, Finset.card_univ, Fintype.card_fin]
    omega
  have himg_lt : ((S \ (K₁ ∪ K₂)).image c).card < Avail.card := by
    calc ((S \ (K₁ ∪ K₂)).image c).card ≤ (S \ (K₁ ∪ K₂)).card := Finset.card_image_le
      _ = S.card - (K₁ ∪ K₂).card := Finset.card_sdiff_of_subset hU_sub
      _ < d - 3 := by omega
      _ = Avail.card := hAvail_card.symm
  rcases Finset.exists_mem_notMem_of_card_lt_card himg_lt with ⟨δ, hδ_mem, hδ_not⟩
  rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hδ_mem
  have hδγ : δ ≠ γ := hδ_mem.1
  have hδβ : δ ≠ β := hδ_mem.2.1
  have hδα : δ ≠ α := hδ_mem.2.2.1
  have hδS : ∀ y ∈ S, c y ≠ δ := by
    intro y hyS hcy
    by_cases hyU : y ∈ K₁ ∪ K₂
    · rw [Finset.mem_union] at hyU
      rcases hyU with hy1 | hy2
      · exact hδβ (hcy.symm.trans (hK1_color y hy1))
      · exact hδγ (hcy.symm.trans (hK2_color y hy2))
    · apply hδ_not
      exact Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hyS, hyU⟩, hcy⟩
  let c' : Fin m → Fin d := Function.update c z δ
  have hc' : ValidOutside G v c' := validOutside_update_non_neighbor hc hzv hδS
  have huα'_eq : neighOfColor G v (hreg v) hno c' hc' α = uα := by
    symm
    apply eq_neighOfColor_of_mem (hreg v) hno hc' huα.1
    have hne_z : uα ≠ z := fun h => hz_not_neigh (h ▸ huα.1)
    dsimp only [c']
    rw [Function.update_of_ne hne_z]
    exact huα.2
  have huβ'_eq : neighOfColor G v (hreg v) hno c' hc' β = uβ := by
    symm
    apply eq_neighOfColor_of_mem (hreg v) hno hc' huβ.1
    have hne_z : uβ ≠ z := fun h => hz_not_neigh (h ▸ huβ.1)
    dsimp only [c']
    rw [Function.update_of_ne hne_z]
    exact huβ.2
  have hreach' : kempeReach G v c' α β (l₁[0]'(by omega)) (l₁[l₁.length - 1]'(by omega)) := by
    have h0_eq : l₁[0]'(by omega) = uα := hl1_0 (by omega)
    have hk_eq : l₁[l₁.length - 1]'(by omega) = uβ := hl1_k (by omega)
    rw [h0_eq, hk_eq, ← huα'_eq, ← huβ'_eq]
    exact kempeReach_neigh (hreg v) hno hc' hab
  have hnot_reach' : ¬ kempeReach G v c' α β (l₁[0]'(by omega)) (l₁[l₁.length - 1]'(by omega)) := by
    refine prefix_closed_not_reach (c := c) (c' := c') l₁ hnd1 hch1 i₁ hi₁_pos hi₁_lt
      ?_ ?_ ?_ ?_
    · rw [hzi₁]
      dsimp only [c']
      rw [Function.update_self]
      exact ⟨hδα, hδβ⟩
    · intro y hy
      rw [hzi₁] at hy
      exact Function.update_of_ne hy δ c
    · rw [hl1_0 (by omega)]
      exact kempeNeighbors_neigh_card_le_one hd hreg hno hc hab
    · intro j hj hj_pos
      exact le_of_eq (hint1 j (by omega) hj_pos (by omega)).2
  exact hnot_reach' hreach'

theorem fin_triangleFree_colorable_of_degree_le (d : ℕ) (hd : 4 ≤ d) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.CliqueFree 3 → (∀ x : Fin n, G.degree x ≤ d) → G.Colorable d := by
  intro n
  induction n with
  | zero =>
    intro G _ _ _
    exact ⟨SimpleGraph.Coloring.mk Fin.elim0 (fun {x} => Fin.elim0 x)⟩
  | succ n ih =>
    intro G _ hcf hdeg
    classical
    have hex_outside : ∀ v : Fin (n + 1), ∃ c : Fin (n + 1) → Fin d, ValidOutside G v c := by
      intro v
      have hcard_ne : Fintype.card {y : Fin (n + 1) // y ≠ v} = n := by simp
      let e : Fin n ≃ {y : Fin (n + 1) // y ≠ v} := (Fintype.equivFinOfCardEq hcard_ne).symm
      let H : SimpleGraph (Fin n) := G.comap (fun x => (e x).1)
      have hH_cf : H.CliqueFree 3 := by
        intro t ht
        rw [SimpleGraph.is3Clique_iff] at ht
        rcases ht with ⟨a, b, w, hab, haw, hbw, _⟩
        exact not_adj_of_triangleFree hcf hab haw hbw
      have hH_deg : ∀ x : Fin n, H.degree x ≤ d := by
        intro x
        have hsub : (H.neighborFinset x).image (fun y => (e y).1) ⊆
            G.neighborFinset (e x).1 := by
          intro z hz
          rw [Finset.mem_image] at hz
          rcases hz with ⟨y, hy, rfl⟩
          rw [SimpleGraph.mem_neighborFinset] at hy ⊢
          exact hy
        have hinj : Set.InjOn (fun y : Fin n => (e y).1) (H.neighborFinset x : Set (Fin n)) := by
          intro y₁ _ y₂ _ h12
          exact e.injective (Subtype.ext h12)
        calc H.degree x = (H.neighborFinset x).card :=
            (H.card_neighborFinset_eq_degree x).symm
          _ = ((H.neighborFinset x).image (fun y => (e y).1)).card :=
            (Finset.card_image_of_injOn hinj).symm
          _ ≤ (G.neighborFinset (e x).1).card := Finset.card_le_card hsub
          _ = G.degree (e x).1 := G.card_neighborFinset_eq_degree (e x).1
          _ ≤ d := hdeg (e x).1
      rcases ih H hH_cf hH_deg with ⟨col⟩
      refine ⟨fun y => if hy : y = v then ⟨0, by omega⟩ else col (e.symm ⟨y, hy⟩), ?_⟩
      intro x y hxv hyv hadj
      dsimp only
      rw [dif_neg hxv, dif_neg hyv]
      have hH_adj : H.Adj (e.symm ⟨x, hxv⟩) (e.symm ⟨y, hyv⟩) := by
        change G.Adj (e (e.symm ⟨x, hxv⟩)).1 (e (e.symm ⟨y, hyv⟩)).1
        rw [e.apply_symm_apply, e.apply_symm_apply]
        exact hadj
      exact col.valid hH_adj
    by_cases hlt : ∃ v : Fin (n + 1), G.degree v < d
    · rcases hlt with ⟨v, hv_lt⟩
      rcases hex_outside v with ⟨c, hc⟩
      have hcard_lt : (G.neighborFinset v).card < d := by
        rwa [SimpleGraph.card_neighborFinset_eq_degree]
      rcases exists_unused_color (G.neighborFinset v) c hcard_lt with ⟨col, hcol⟩
      refine ⟨SimpleGraph.Coloring.mk (Function.update c v col) ?_⟩
      intro x y hadj
      by_cases hxv : x = v
      · subst hxv
        have hyv : y ≠ x := (G.ne_of_adj hadj).symm
        rw [Function.update_self, Function.update_of_ne hyv]
        exact (hcol y ((G.mem_neighborFinset x y).mpr hadj)).symm
      · by_cases hyv : y = v
        · subst hyv
          rw [Function.update_of_ne hxv, Function.update_self]
          exact hcol x ((G.mem_neighborFinset y x).mpr hadj.symm)
        · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
          exact hc x y hxv hyv hadj
    · push_neg at hlt
      have hreg : ∀ x : Fin (n + 1), G.degree x = d := fun x => le_antisymm (hdeg x) (hlt x)
      by_contra hno
      let v : Fin (n + 1) := 0
      rcases hex_outside v with ⟨c, hc⟩
      let α : Fin d := ⟨0, by omega⟩
      let β : Fin d := ⟨1, by omega⟩
      let γ : Fin d := ⟨2, by omega⟩
      have hab : α ≠ β := by simp [α, β, Fin.ext_iff]
      have hac : α ≠ γ := by simp [α, γ, Fin.ext_iff]
      have hbc : β ≠ γ := by simp [β, γ, Fin.ext_iff]
      let uα := neighOfColor G v (hreg v) hno c hc α
      let uβ := neighOfColor G v (hreg v) hno c hc β
      let uγ := neighOfColor G v (hreg v) hno c hc γ
      have huα := neighOfColor_spec (hreg v) hno hc α
      have huβ := neighOfColor_spec (hreg v) hno hc β
      have huγ := neighOfColor_spec (hreg v) hno hc γ
      rcases kempe_path_structure hd hreg hno hc hac
        with ⟨l₂, hnd2, hlen2, hl2_0, hl2_k, hch2, _, _⟩
      let w₁ : Fin (n + 1) := l₂[1]'(by omega)
      have hadj_01 : kempeAdj G v c α γ uα w₁ := by
        have hstep := List.IsChain.getElem hch2 0 (by omega)
        simpa [hl2_0 (by omega), w₁] using hstep
      have hcw₁ : c w₁ = γ := by
        rcases hadj_01.2.2.2.2 with hwa | hwc
        · exact absurd (huα.2.trans hwa.symm) (hc uα w₁ hadj_01.1 hadj_01.2.1 hadj_01.2.2.1)
        · exact hwc
      have hw₁_ne_uγ : w₁ ≠ uγ := by
        intro heq
        have hadj_uγ : G.Adj uα uγ := heq ▸ hadj_01.2.2.1
        exact not_adj_of_triangleFree hcf
          ((G.mem_neighborFinset v uα).mp huα.1)
          ((G.mem_neighborFinset v uγ).mp huγ.1)
          hadj_uγ
      let c' := kempeSwap G v c α β uα
      have hc' : ValidOutside G v c' := validOutside_kempeSwap G v c hc α β uα
      have hc'_uα : c' uα = β := by
        have hrefl_uα : kempeReach G v c α β uα uα := Relation.ReflTransGen.refl
        change (if kempeReach G v c α β uα uα then
          (if c uα = α then β else if c uα = β then α else c uα) else c uα) = β
        rw [if_pos hrefl_uα, if_pos huα.2]
      have hc'_uβ : c' uβ = α := by
        change (if kempeReach G v c α β uα uβ then
          (if c uβ = α then β else if c uβ = β then α else c uβ) else c uβ) = α
        rw [if_pos (kempeReach_neigh (hreg v) hno hc hab),
          if_neg (fun h => hab (h.symm.trans huβ.2)), if_pos huβ.2]
      have hc'_uγ : c' uγ = γ := by
        dsimp [c', kempeSwap]
        split_ifs with h1 h2 h3
        · exact absurd (huγ.2.symm.trans h2) hac.symm
        · exact absurd (huγ.2.symm.trans h3) hbc.symm
        · exact huγ.2
        · exact huγ.2
      have hu'_β : neighOfColor G v (hreg v) hno c' hc' β = uα :=
        (eq_neighOfColor_of_mem (hreg v) hno hc' huα.1 hc'_uα).symm
      have hu'_γ : neighOfColor G v (hreg v) hno c' hc' γ = uγ :=
        (eq_neighOfColor_of_mem (hreg v) hno hc' huγ.1 hc'_uγ).symm
      have hsuffix_unchanged : ∀ j : ℕ, (hj : j < l₂.length) → 0 < j →
          c' (l₂[j]'hj) = c (l₂[j]'hj) := by
        intro j hj hj_pos
        have hr_l2 : ∀ t : ℕ, (ht : t < l₂.length) → kempeReach G v c α γ uα (l₂[t]'ht) := by
          intro t
          induction t with
          | zero =>
            intro ht
            rw [hl2_0 ht]
            exact Relation.ReflTransGen.refl
          | succ t iht =>
            intro ht
            exact (iht (by omega)).tail (List.IsChain.getElem hch2 t (by omega))
        have hnot_ab : ¬ kempeReach G v c α β uα (l₂[j]'hj) := by
          intro hr_ab
          have heq := disjoint_kempeReach_of_three_colors hd hreg hno hc hab hac hbc
            hr_ab (hr_l2 j hj)
          rw [← hl2_0 (by omega)] at heq
          have hinj := (List.Nodup.getElem_inj_iff hnd2).mp heq
          omega
        dsimp [c', kempeSwap]
        rw [if_neg hnot_ab]
      have hc'_w₁ : c' w₁ = γ := (hsuffix_unchanged 1 (by omega) (by omega)).trans hcw₁
      have hreach_γβ : kempeReach G v c' γ β
          (neighOfColor G v (hreg v) hno c' hc' γ) w₁ := by
        have h1 : kempeReach G v c' γ β
            (neighOfColor G v (hreg v) hno c' hc' γ)
            (neighOfColor G v (hreg v) hno c' hc' β) :=
          kempeReach_neigh (hreg v) hno hc' hbc.symm
        rw [hu'_β] at h1
        have hstep : kempeAdj G v c' γ β uα w₁ :=
          ⟨hadj_01.1, hadj_01.2.1, hadj_01.2.2.1, Or.inr hc'_uα, Or.inl hc'_w₁⟩
        exact h1.tail hstep
      have hreach_γα_from_w1 : ∀ t : ℕ, (ht : t < l₂.length) → 1 ≤ t →
          kempeReach G v c' γ α w₁ (l₂[t]'ht) := by
        intro t
        induction t with
        | zero =>
          intro _ h10
          omega
        | succ t iht =>
          intro ht h1t
          by_cases ht0 : t = 0
          · subst ht0
            exact Relation.ReflTransGen.refl
          · have ht_ge1 : 1 ≤ t := by omega
            have hprev := iht (by omega) ht_ge1
            have hstep_old : kempeAdj G v c α γ (l₂[t]'(by omega)) (l₂[t + 1]'ht) :=
              List.IsChain.getElem hch2 t (by omega)
            have hct : c' (l₂[t]'(by omega)) = c (l₂[t]'(by omega)) :=
              hsuffix_unchanged t (by omega) (by omega)
            have hct1 : c' (l₂[t + 1]'ht) = c (l₂[t + 1]'ht) :=
              hsuffix_unchanged (t + 1) ht (by omega)
            have hstep_new : kempeAdj G v c' γ α (l₂[t]'(by omega)) (l₂[t + 1]'ht) := by
              refine ⟨hstep_old.1, hstep_old.2.1, hstep_old.2.2.1, ?_, ?_⟩
              · rw [hct]; exact hstep_old.2.2.2.1.symm
              · rw [hct1]; exact hstep_old.2.2.2.2.symm
            exact hprev.tail hstep_new
      have hreach_γα : kempeReach G v c' γ α
          (neighOfColor G v (hreg v) hno c' hc' γ) w₁ := by
        have hk_eq : l₂[l₂.length - 1]'(by omega) = uγ := hl2_k (by omega)
        rw [hu'_γ, ← hk_eq]
        exact kempeReach_symm (hreach_γα_from_w1 (l₂.length - 1) (by omega) (by omega))
      have hw₁_eq : w₁ = neighOfColor G v (hreg v) hno c' hc' γ :=
        disjoint_kempeReach_of_three_colors hd hreg hno hc' hbc.symm hac.symm hab.symm
          hreach_γβ hreach_γα
      rw [hu'_γ] at hw₁_eq
      exact hw₁_ne_uγ hw₁_eq

theorem triangleFree_colorable_of_maxDegree_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) {d : ℕ} (hd : 4 ≤ d)
    (hmax : G.maxDegree ≤ d) : G.Colorable d := by
  classical
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e
  have hH_cf : H.CliqueFree 3 := by
    intro t ht
    rw [SimpleGraph.is3Clique_iff] at ht
    rcases ht with ⟨a, b, c, hab, hac, hbc, _⟩
    exact not_adj_of_triangleFree hcf hab hac hbc
  have hH_deg : ∀ x : Fin (Fintype.card V), H.degree x ≤ d := by
    intro x
    have hcard_eq : H.degree x = G.degree (e x) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy ⊢
        exact hy
      · intro y₁ _ y₂ _ h12
        exact e.injective h12
      · intro z hz
        refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        rw [SimpleGraph.mem_neighborFinset] at hz ⊢
        change G.Adj (e x) (e (e.symm z))
        rwa [e.apply_symm_apply]
    rw [hcard_eq]
    exact (G.degree_le_maxDegree (e x)).trans hmax
  rcases fin_triangleFree_colorable_of_degree_le d hd (Fintype.card V) H hH_cf hH_deg with ⟨col⟩
  refine ⟨SimpleGraph.Coloring.mk (fun v => col (e.symm v)) ?_⟩
  intro u w hadj
  have hH_adj : H.Adj (e.symm u) (e.symm w) := by
    change G.Adj (e (e.symm u)) (e (e.symm w))
    rwa [e.apply_symm_apply, e.apply_symm_apply]
  exact col.valid hH_adj

theorem kostochka_reed_of_maxDegree_le_five {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hle : G.maxDegree ≤ 5) :
    G.Colorable ((G.maxDegree + 1) / 2 + 2) := by
  by_cases h3 : G.maxDegree ≤ 3
  · exact kostochka_reed_of_maxDegree_le_three G h3
  · have hd : 4 ≤ (G.maxDegree + 1) / 2 + 2 := by omega
    have hmax : G.maxDegree ≤ (G.maxDegree + 1) / 2 + 2 := by omega
    exact triangleFree_colorable_of_maxDegree_le G hcf hd hmax

/-! Section 4: Vertex-Critical Connected Reduction (`Δ ≥ 6`) and Hypotheses `H1`, `H2` -/

/-- High-degree regime (`Δ ≥ 524`, proved by Kang and Rosenfeld, *Electron. J. Combin.* 2025):
every finite connected triangle-free vertex-critical candidate graph `H` on `Fin m` with
`(Δ + 1) / 2 + 3 ≤ H.maxDegree ≤ Δ` and minimum degree `≥ (Δ + 1) / 2 + 2` is
`((Δ + 1) / 2 + 2)`-colorable. -/
def H1 : Prop :=
  ∀ (m Δ : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
    524 ≤ Δ →
    H.CliqueFree 3 →
    H.Connected →
    H.maxDegree ≤ Δ →
    (Δ + 1) / 2 + 3 ≤ H.maxDegree →
    (∀ x : Fin m, (Δ + 1) / 2 + 2 ≤ H.degree x) →
    (∀ x : Fin m, ∃ c : Fin m → Fin ((Δ + 1) / 2 + 2),
      ∀ u w : Fin m, u ≠ x → w ≠ x → H.Adj u w → c u ≠ c w) →
    H.Colorable ((Δ + 1) / 2 + 2)

/-- Bounded-degree open core (`6 ≤ Δ ≤ 523`) of the Kostochka-Reed conjecture:
every finite connected triangle-free vertex-critical candidate graph `H` on `Fin m` with
`(Δ + 1) / 2 + 3 ≤ H.maxDegree ≤ Δ` and minimum degree `≥ (Δ + 1) / 2 + 2` is
`((Δ + 1) / 2 + 2)`-colorable. -/
def H2 : Prop :=
  ∀ (m Δ : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
    6 ≤ Δ → Δ ≤ 523 →
    H.CliqueFree 3 →
    H.Connected →
    H.maxDegree ≤ Δ →
    (Δ + 1) / 2 + 3 ≤ H.maxDegree →
    (∀ x : Fin m, (Δ + 1) / 2 + 2 ≤ H.degree x) →
    (∀ x : Fin m, ∃ c : Fin m → Fin ((Δ + 1) / 2 + 2),
      ∀ u w : Fin m, u ≠ x → w ≠ x → H.Adj u w → c u ≠ c w) →
    H.Colorable ((Δ + 1) / 2 + 2)

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree.main := by
  intro hH1 hH2 V _ G _ hcf
  rw [SimpleGraph.chromaticNumber_le_iff_colorable]
  let Δ : ℕ := G.maxDegree
  let k : ℕ := (Δ + 1) / 2 + 2
  change G.Colorable k
  by_cases h5 : Δ ≤ 5
  · exact kostochka_reed_of_maxDegree_le_five G hcf h5
  · have hΔ6 : 6 ≤ Δ := by omega
    have hk5 : 5 ≤ k := by omega
    classical
    by_contra hnot_col
    have hex_bad : ∃ m : ℕ, ∃ S : Finset V,
        S.card = m ∧ ¬ (G.induce (S : Set V)).Colorable k := by
      refine ⟨Fintype.card V, Finset.univ, Finset.card_univ, ?_⟩
      intro hcol_univ
      rcases hcol_univ with ⟨col⟩
      apply hnot_col
      exact ⟨SimpleGraph.Coloring.mk (fun v => col ⟨v, Finset.mem_univ v⟩)
        (fun {u w} hadj => col.valid hadj)⟩
    let m : ℕ := Nat.find hex_bad
    rcases Nat.find_spec hex_bad with ⟨S, hS_card, hS_not⟩
    have hS_min : ∀ T : Finset V, T.card < m → (G.induce (T : Set V)).Colorable k := by
      intro T hT_lt
      by_contra hT_not
      exact Nat.find_min hex_bad hT_lt ⟨T, rfl, hT_not⟩
    have hm_pos : 0 < m := by
      by_contra hm0
      have h0 : m = 0 := by omega
      have hS_emp : S = ∅ := Finset.card_eq_zero.mp (hS_card.trans h0)
      apply hS_not
      refine ⟨SimpleGraph.Coloring.mk (fun x => ⟨0, by omega⟩) ?_⟩
      intro x _ _
      exact False.elim (by simpa [hS_emp] using x.2)
    have hcard_S_type : Fintype.card (S : Set V) = m := by
      simpa using hS_card
    let eS : Fin m ≃ (S : Set V) := (Fintype.equivFinOfCardEq hcard_S_type).symm
    let H : SimpleGraph (Fin m) := G.comap (fun x => (eS x).1)
    have hH_not : ¬ H.Colorable k := by
      intro hH_col
      rcases hH_col with ⟨col⟩
      apply hS_not
      refine ⟨SimpleGraph.Coloring.mk (fun x => col (eS.symm x)) ?_⟩
      intro x y hadj
      have hH_adj : H.Adj (eS.symm x) (eS.symm y) := by
        change G.Adj (eS (eS.symm x)).1 (eS (eS.symm y)).1
        rwa [eS.apply_symm_apply, eS.apply_symm_apply]
      exact col.valid hH_adj
    have hH_cf : H.CliqueFree 3 := by
      intro t ht
      rw [SimpleGraph.is3Clique_iff] at ht
      rcases ht with ⟨a, b, c, hab, hac, hbc, _⟩
      exact not_adj_of_triangleFree hcf hab hac hbc
    have hH_deg_le : ∀ x : Fin m, H.degree x ≤ Δ := by
      intro x
      have hsub : (H.neighborFinset x).image (fun y => (eS y).1) ⊆
          G.neighborFinset (eS x).1 := by
        intro z hz
        rw [Finset.mem_image] at hz
        rcases hz with ⟨y, hy, rfl⟩
        rw [SimpleGraph.mem_neighborFinset] at hy ⊢
        exact hy
      have hinj : Set.InjOn (fun y : Fin m => (eS y).1) (H.neighborFinset x : Set (Fin m)) := by
        intro y₁ _ y₂ _ h12
        exact eS.injective (Subtype.ext h12)
      calc H.degree x = (H.neighborFinset x).card :=
          (H.card_neighborFinset_eq_degree x).symm
        _ = ((H.neighborFinset x).image (fun y => (eS y).1)).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ (G.neighborFinset (eS x).1).card := Finset.card_le_card hsub
        _ = G.degree (eS x).1 := G.card_neighborFinset_eq_degree (eS x).1
        _ ≤ Δ := G.degree_le_maxDegree (eS x).1
    have hH_max_le : H.maxDegree ≤ Δ := maxDegree_le_of_forall_degree_le H hH_deg_le
    have hH_crit : ∀ x : Fin m, ∃ c : Fin m → Fin k,
        ∀ u w : Fin m, u ≠ x → w ≠ x → H.Adj u w → c u ≠ c w := by
      intro x
      let T : Finset V := S.erase (eS x).1
      have hx_in_S : (eS x).1 ∈ S := (eS x).2
      have hT_lt : T.card < m := by
        rw [Finset.card_erase_of_mem hx_in_S, hS_card]
        omega
      rcases hS_min T hT_lt with ⟨colT⟩
      have hmemT : ∀ u : Fin m, u ≠ x → (eS u).1 ∈ T := by
        intro u hux
        refine Finset.mem_erase.mpr ⟨?_, (eS u).2⟩
        intro heq
        exact hux (eS.injective (Subtype.ext heq))
      refine ⟨fun u => if hux : u = x then ⟨0, by omega⟩ else colT ⟨(eS u).1, hmemT u hux⟩, ?_⟩
      intro u w hux hwx hadj
      dsimp only
      rw [dif_neg hux, dif_neg hwx]
      exact colT.valid hadj
    have hH_mindeg : ∀ x : Fin m, k ≤ H.degree x := by
      intro x
      by_contra hlt_k
      have hcard_lt : (H.neighborFinset x).card < k := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        omega
      rcases hH_crit x with ⟨c, hc⟩
      rcases exists_unused_color (H.neighborFinset x) c hcard_lt with ⟨col, hcol⟩
      apply hH_not
      refine ⟨SimpleGraph.Coloring.mk (Function.update c x col) ?_⟩
      intro u w hadj
      by_cases hux : u = x
      · subst hux
        have hwx : w ≠ u := (H.ne_of_adj hadj).symm
        rw [Function.update_self, Function.update_of_ne hwx]
        exact (hcol w ((H.mem_neighborFinset u w).mpr hadj)).symm
      · by_cases hwx : w = x
        · subst hwx
          rw [Function.update_of_ne hux, Function.update_self]
          exact hcol u ((H.mem_neighborFinset w u).mpr hadj.symm)
        · rw [Function.update_of_ne hux, Function.update_of_ne hwx]
          exact hc u w hux hwx hadj
    have hH_max_ge : (Δ + 1) / 2 + 3 ≤ H.maxDegree := by
      change k + 1 ≤ H.maxDegree
      by_contra hle_k
      have hdeg_le_k : ∀ x : Fin m, H.degree x ≤ k :=
        fun x => (H.degree_le_maxDegree x).trans (by omega)
      exact hH_not (fin_triangleFree_colorable_of_degree_le k (by omega) m H hH_cf hdeg_le_k)
    have hH_conn : H.Connected := by
      have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨0, hm_pos⟩, ?_⟩
      intro y
      by_contra hnot_reach
      let z0 : Fin m := ⟨0, hm_pos⟩
      let A : Finset (Fin m) := Finset.univ.filter (fun z => H.Reachable z0 z)
      let B : Finset (Fin m) := Finset.univ.filter (fun z => ¬ H.Reachable z0 z)
      have hz0_A : z0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ z0, SimpleGraph.Reachable.refl z0⟩
      have hy_not_A : y ∉ A := by
        rw [Finset.mem_filter]
        exact fun h => hnot_reach h.2
      have hz0_not_B : z0 ∉ B := by
        rw [Finset.mem_filter]
        exact fun h => h.2 (SimpleGraph.Reachable.refl z0)
      have hA_lt : A.card < m := by
        calc A.card < (Finset.univ : Finset (Fin m)).card :=
            Finset.card_lt_card ⟨Finset.subset_univ A, fun hsub => hy_not_A (hsub (Finset.mem_univ y))⟩
          _ = m := by simp
      have hB_lt : B.card < m := by
        calc B.card < (Finset.univ : Finset (Fin m)).card :=
            Finset.card_lt_card ⟨Finset.subset_univ B, fun hsub => hz0_not_B (hsub (Finset.mem_univ z0))⟩
          _ = m := by simp
      let SA : Finset V := A.image (fun z => (eS z).1)
      let SB : Finset V := B.image (fun z => (eS z).1)
      have hSA_lt : SA.card < m := Finset.card_image_le.trans_lt hA_lt
      have hSB_lt : SB.card < m := Finset.card_image_le.trans_lt hB_lt
      rcases hS_min SA hSA_lt with ⟨colA⟩
      rcases hS_min SB hSB_lt with ⟨colB⟩
      have hmem_SA : ∀ z : Fin m, H.Reachable z0 z → (eS z).1 ∈ SA := fun z hz =>
        Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩, rfl⟩
      have hmem_SB : ∀ z : Fin m, ¬ H.Reachable z0 z → (eS z).1 ∈ SB := fun z hz =>
        Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩, rfl⟩
      apply hH_not
      refine ⟨SimpleGraph.Coloring.mk
        (fun z => if hz : H.Reachable z0 z then colA ⟨(eS z).1, hmem_SA z hz⟩
          else colB ⟨(eS z).1, hmem_SB z hz⟩) ?_⟩
      intro u w hadj
      by_cases hu : H.Reachable z0 u
      · have hw : H.Reachable z0 w := hu.trans hadj.reachable
        rw [dif_pos hu, dif_pos hw]
        exact colA.valid hadj
      · have hw : ¬ H.Reachable z0 w := fun hrw => hu (hrw.trans hadj.symm.reachable)
        rw [dif_neg hu, dif_neg hw]
        exact colB.valid hadj
    by_cases h524 : 524 ≤ Δ
    · exact hH_not (hH1 m Δ H h524 hH_cf hH_conn hH_max_le hH_max_ge hH_mindeg hH_crit)
    · exact hH_not (hH2 m Δ H hΔ6 (by omega) hH_cf hH_conn hH_max_le hH_max_ge hH_mindeg hH_crit)

end OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R1
