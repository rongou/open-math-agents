import OMAStatements.S_arxiv_2301_01137

/-! The remaining comparison is between clique counts and colorings with a bounded red edge set. -/

-- Credit: @perturbedmuffin
namespace OMA.R_arxiv_2301_01137_R1

open OMA.S_arxiv_2301_01137 Classical Function

/-- An extremal colored graph has only a bounded number of red edges.
Gerbner's Theorem 1.7(ii) localizes them to a bounded set of vertices. -/
def H1 : Prop := ∀ (m : ℕ) (F : SimpleGraph (Fin m)) (k : ℕ), 3 ≤ k →
  (k : ℕ∞) < F.chromaticNumber → ∃ C N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ G B : SimpleGraph (Fin n), B ≤ G ∧ ¬ContainsCopy F G ∧
      G.edgeSet.ncard - B.edgeSet.ncard ≤ C ∧
      ∀ G' B' : SimpleGraph (Fin n), B' ≤ G' → ¬ContainsCopy F G' →
        G'.edgeSet.ncard - B'.edgeSet.ncard + (B'.cliqueFinset k).card ≤
          G.edgeSet.ncard - B.edgeSet.ncard + (B.cliqueFinset k).card

/-- A bounded red edge set cannot increase the eventual extremal count. -/
def H2 : Prop := ∀ (m : ℕ) (F : SimpleGraph (Fin m)) (k : ℕ), 3 ≤ k →
  (k : ℕ∞) < F.chromaticNumber → ∀ C : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ G B : SimpleGraph (Fin n), B ≤ G → ¬ContainsCopy F G →
      G.edgeSet.ncard - B.edgeSet.ncard ≤ C →
        G.edgeSet.ncard - B.edgeSet.ncard + (B.cliqueFinset k).card ≤ cliqueExtremal F k n

/-- Split a finite incidence relation at a subset of maximum Hall deficiency. -/
theorem exists_incidence_matchings {α β : Type*} [Fintype α] [Finite β] [DecidableEq β]
    (adj : α → Finset β) :
    ∃ X : Finset α,
      (∃ blue : {b // b ∈ X.biUnion adj} ↪ α,
        ∀ b, blue b ∈ X ∧ b.val ∈ adj (blue b)) ∧
      (∃ red : {a // a ∉ X} ↪ β,
        ∀ a, red a ∉ X.biUnion adj ∧ red a ∈ adj a.val) := by
  classical
  let N (T : Finset α) := T.biUnion adj
  let d (T : Finset α) : ℤ := (T.card : ℤ) - (N T).card
  obtain ⟨X, _, largest⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset α)) d
    Finset.univ_nonempty
  have maximal (T : Finset α) : d T ≤ d X := largest T (Finset.mem_univ T)
  let B : Finset β := N X
  refine ⟨X, ?_, ?_⟩
  · let opts (b : {b // b ∈ B}) : Finset α := X.filter (fun a => b.val ∈ adj a)
    have hall (U : Finset {b // b ∈ B}) : U.card ≤ (U.biUnion opts).card := by
      let V := U.map (Embedding.subtype _)
      let A := U.biUnion opts
      have hV : V ⊆ B := by
        intro b hb
        obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hb
        exact c.prop
      have hA : A ⊆ X := by
        intro a ha
        obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp ha
        exact (Finset.mem_filter.mp hab).1
      have hN : N (X \ A) ⊆ B \ V := by
        intro b hb
        obtain ⟨a, ha, hab⟩ := Finset.mem_biUnion.mp hb
        obtain ⟨haX, haA⟩ := Finset.mem_sdiff.mp ha
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨a, haX, hab⟩, ?_⟩
        intro hbV
        obtain ⟨c, hc, hcb⟩ := Finset.mem_map.mp hbV
        apply haA
        refine Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨haX, ?_⟩⟩
        change c.val = b at hcb
        simpa only [hcb] using hab
      have hh := maximal (X \ A)
      change ((X \ A).card : ℤ) - (N (X \ A)).card ≤ (X.card : ℤ) - B.card at hh
      rw [Finset.cast_card_sdiff hA] at hh
      have cap : ((N (X \ A)).card : ℤ) ≤ ((B \ V).card : ℤ) := by
        exact_mod_cast Finset.card_le_card hN
      rw [Finset.cast_card_sdiff hV] at cap
      have hcard : V.card = U.card := Finset.card_map _
      change U.card ≤ A.card
      omega
    obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' opts).mp hall
    exact ⟨⟨f, hf⟩, fun b => Finset.mem_filter.mp (hmem b)⟩
  · let opts (a : {a // a ∉ X}) : Finset β := adj a.val \ B
    have hall (U : Finset {a // a ∉ X}) : U.card ≤ (U.biUnion opts).card := by
      let T := U.map (Embedding.subtype _)
      have disj : Disjoint T X := by
        apply Finset.disjoint_left.mpr
        intro a ha hX
        obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp ha
        exact c.prop hX
      have hN : N (T ∪ X) = N T ∪ B := by
        ext b
        simp only [N, B, Finset.mem_biUnion, Finset.mem_union]
        constructor
        · rintro ⟨a, ha | ha, hab⟩
          · exact Or.inl ⟨a, ha, hab⟩
          · exact Or.inr ⟨a, ha, hab⟩
        · rintro (⟨a, ha, hab⟩ | ⟨a, ha, hab⟩)
          · exact ⟨a, Or.inl ha, hab⟩
          · exact ⟨a, Or.inr ha, hab⟩
      have hopen : U.biUnion opts = N T \ B := by
        ext b
        simp only [N, T, opts, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨a, ha, hab, hb⟩
          exact ⟨⟨a.val, ⟨a, ha, rfl⟩, hab⟩, hb⟩
        · rintro ⟨⟨a, ⟨c, hc, rfl⟩, hab⟩, hb⟩
          exact ⟨c, hc, hab, hb⟩
      have hh := maximal (T ∪ X)
      change ((T ∪ X).card : ℤ) - (N (T ∪ X)).card ≤ (X.card : ℤ) - B.card at hh
      rw [Finset.card_union_of_disjoint disj, hN, ← Finset.card_sdiff_add_card] at hh
      have hcard : T.card = U.card := Finset.card_map _
      rw [hopen]
      omega
    obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' opts).mp hall
    exact ⟨⟨f, hf⟩, fun a => (Finset.mem_sdiff.mp (hmem a)).symm⟩

/-- The matching construction produces an F-free graph whose red edges and blue
cliques account for all hyperedges. -/
theorem colored_of_berge_free {m n k : ℕ} (F : SimpleGraph (Fin m))
    (H : Finset (Finset (Fin n))) (uniform : ∀ e ∈ H, e.card = k)
    (free : ¬ContainsBergeCopy F H) :
    ∃ G B : SimpleGraph (Fin n), B ≤ G ∧ ¬ContainsCopy F G ∧
      H.card ≤ G.edgeSet.ncard - B.edgeSet.ncard + (B.cliqueFinset k).card := by
  classical
  let A := {a : Finset (Fin n) // a ∈ H}
  let adj (a : A) := a.val.sym2.filter (fun e => ¬e.IsDiag)
  obtain ⟨X, ⟨blue, hblue⟩, ⟨red, hred⟩⟩ := exists_incidence_matchings adj
  let BE := X.biUnion adj
  let RE : Finset (Sym2 (Fin n)) := Finset.univ.map red
  let B := SimpleGraph.fromEdgeSet (BE : Set (Sym2 (Fin n)))
  let G := SimpleGraph.fromEdgeSet ((BE ∪ RE : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
  have blueND {e : Sym2 (Fin n)} (he : e ∈ BE) : ¬e.IsDiag := by
    obtain ⟨a, ha, h⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_filter.mp h).2
  have redND {e : Sym2 (Fin n)} (he : e ∈ RE) : ¬e.IsDiag := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp he
    exact (Finset.mem_filter.mp (hred a).2).2
  have bd : B.edgeSet = (BE : Set (Sym2 (Fin n))) := by
    change (SimpleGraph.fromEdgeSet (BE : Set (Sym2 (Fin n)))).edgeSet = _
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    exact ⟨And.left, fun he => ⟨he, blueND he⟩⟩
  have gd : G.edgeSet = ((BE ∪ RE : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) := by
    change (SimpleGraph.fromEdgeSet ((BE ∪ RE : Finset (Sym2 (Fin n))) :
      Set (Sym2 (Fin n)))).edgeSet = _
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    refine ⟨And.left, fun he => ⟨he, ?_⟩⟩
    exact (Finset.mem_union.mp he).elim blueND redND
  have hbG : B ≤ G := SimpleGraph.fromEdgeSet_mono (by
    intro e he
    exact Finset.mem_union_left RE he)
  have hdisjoint : Disjoint BE RE := by
    apply Finset.disjoint_left.mpr
    intro e he hr
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hr
    exact (hred a).1 he
  have redExists (e : G.edgeSet) (he : e.val ∉ BE) :
      ∃ a : {a : A // a ∉ X}, red a = e.val := by
    have hu : e.val ∈ BE ∪ RE := by rw [← Finset.mem_coe, ← gd]; exact e.prop
    have hr := (Finset.mem_union.mp hu).resolve_left he
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hr
    exact ⟨a, ha⟩
  let rep (e : G.edgeSet) : A :=
    if he : e.val ∈ BE then blue ⟨e.val, he⟩ else (Classical.choose (redExists e he)).val
  have repInc (e : G.edgeSet) : e.val ∈ adj (rep e) := by
    by_cases he : e.val ∈ BE
    · simp only [rep, dif_pos he]
      exact (hblue ⟨e.val, he⟩).2
    · simp only [rep, dif_neg he]
      simpa only [Classical.choose_spec (redExists e he)] using
        (hred (Classical.choose (redExists e he))).2
  have repInj : Injective rep := by
    intro e f h
    by_cases he : e.val ∈ BE <;> by_cases hf : f.val ∈ BE
    · simp only [rep, dif_pos he, dif_pos hf] at h
      have hh : (⟨e.val, he⟩ : {b // b ∈ BE}) = ⟨f.val, hf⟩ := blue.injective h
      exact Subtype.ext (congrArg (fun b : {b // b ∈ BE} => b.val) hh)
    · simp only [rep, dif_pos he, dif_neg hf] at h
      exact ((Classical.choose (redExists f hf)).prop (h ▸ (hblue ⟨e.val, he⟩).1)).elim
    · simp only [rep, dif_neg he, dif_pos hf] at h
      exact ((Classical.choose (redExists e he)).prop (h.symm ▸ (hblue ⟨f.val, hf⟩).1)).elim
    · simp only [rep, dif_neg he, dif_neg hf] at h
      apply Subtype.ext
      rw [← Classical.choose_spec (redExists e he), ← Classical.choose_spec (redExists f hf)]
      exact congrArg red (Subtype.ext h)
  refine ⟨G, B, hbG, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    let fG : F.Copy G := ⟨⟨f, fun h => hf _ _ h⟩, f.injective⟩
    let eRep : G.edgeSet ↪ A := ⟨rep, repInj⟩
    apply free
    refine ⟨f, fG.mapEdgeSet.trans eRep, ?_⟩
    intro e v hv
    change f v ∈ (rep (fG.mapEdgeSet e)).val
    have inc := Finset.mem_sym2_iff.mp (Finset.mem_filter.mp (repInc (fG.mapEdgeSet e))).1
    apply inc (f v)
    change f v ∈ Sym2.map f e.val
    exact Sym2.mem_map.mpr ⟨v, hv, rfl⟩
  · let _ : DecidableRel B.Adj := Classical.decRel _
    have hcliques : X.card ≤ (B.cliqueFinset k).card := by
      rw [← Finset.card_map (s := X) (Embedding.subtype _)]
      apply Finset.card_le_card
      intro s hs
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hs
      refine SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, uniform a.val a.prop⟩
      intro i hi j hj hne
      change (SimpleGraph.fromEdgeSet (BE : Set (Sym2 (Fin n)))).Adj i j
      rw [SimpleGraph.fromEdgeSet_adj]
      refine ⟨Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩, hne⟩
      exact Finset.mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hi, hj⟩,
        fun h => hne (Sym2.mk_isDiag_iff.mp h)⟩
    have hAcard : Fintype.card A = H.card := Fintype.card_coe H
    have hXcard : Fintype.card {a : A // a ∈ X} = X.card := Fintype.card_coe X
    have hredcard : RE.card = H.card - X.card := by
      change (Finset.univ.map red).card = _
      rw [Finset.card_map, Finset.card_univ, Fintype.card_subtype_compl, hAcard, hXcard]
    have hxcard : X.card ≤ H.card := hAcard ▸ Finset.card_le_univ X
    rw [gd, bd, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisjoint]
    omega

theorem graph_contains_of_berge_cliques {m n k : ℕ} {F : SimpleGraph (Fin m)}
    {G : SimpleGraph (Fin n)} (h : ContainsBergeCopy F (G.cliqueFinset k)) :
    ContainsCopy F G := by
  obtain ⟨f, φ, hφ⟩ := h
  refine ⟨f, fun i j hij => ?_⟩
  let e : F.edgeSet := ⟨s(i, j), hij⟩
  have hclique := (SimpleGraph.mem_cliqueFinset_iff.mp (φ e).property).1
  have hi : f i ∈ (φ e).val := hφ e i (by simp [e])
  have hj : f j ∈ (φ e).val := hφ e j (by simp [e])
  exact hclique hi hj (fun h => hij.ne (f.injective h))

theorem clique_le_berge {m : ℕ} (F : SimpleGraph (Fin m)) (k n : ℕ) :
    cliqueExtremal F k n ≤ bergeExtremal F k n := by
  unfold cliqueExtremal
  apply csSup_le'
  rintro t ⟨G, hG, rfl⟩
  unfold bergeExtremal
  apply le_csSup
  · refine ⟨Fintype.card (Finset (Fin n)), ?_⟩
    rintro t ⟨H, _, _, rfl⟩
    exact Finset.card_le_univ H
  · exact ⟨G.cliqueFinset k, fun e he => (SimpleGraph.mem_cliqueFinset_iff.mp he).2,
      fun h => hG (graph_contains_of_berge_cliques h), rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2301_01137.main := by
  intro stability boundedComparison m F k hk hχ
  obtain ⟨C, N, hN⟩ := stability m F k hk hχ
  obtain ⟨L, hL⟩ := boundedComparison m F k hk hχ C
  refine ⟨max N L, fun n hn => le_antisymm ?_ (clique_le_berge F k n)⟩
  obtain ⟨G, B, hBG, hG, hRed, hMax⟩ := hN n ((le_max_left _ _).trans hn)
  have hGbound := hL n ((le_max_right _ _).trans hn) G B hBG hG hRed
  unfold bergeExtremal
  apply csSup_le'
  rintro t ⟨H, hUniform, hFree, rfl⟩
  obtain ⟨G', B', hB'G', hG', hScore⟩ := colored_of_berge_free F H hUniform hFree
  exact (hScore.trans (hMax G' B' hB'G' hG')).trans hGbound

end OMA.R_arxiv_2301_01137_R1
