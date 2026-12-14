import OMAStatements.S_arxiv_2504_19201

/-!
# Reduction of triangle expansions in bridgeless cubic multigraphs via Petersen colorings

Credit: @bigdegenenergy

Source: https://arxiv.org/html/2504.19201, Conjecture 8 and Remark 1;
F. Jaeger (1988), Nowhere-zero flow problems.

We slice Conjecture 8 along Petersen colorability using the Kneser graph representation
`KG(5, 2)` of the Petersen graph (whose 10 vertices are the 2-element subsets of `Fin 5`
and whose 15 edges are unordered pairs `s(u, w)` of disjoint 2-element subsets):

* `H1` is the substantive special case (Remark 1 of arXiv:2504.19201): every loopless bridgeless
  cubic multigraph admitting a star-bijection Petersen coloring satisfies the `1/10` bound.
* `H2` is the complementary open remainder: loopless bridgeless cubic multigraphs that do not
  admit a Jaeger edge-adjacency Petersen coloring (conjectured empty by Jaeger's 1988 Petersen
  Coloring Conjecture).

To combine `H1` and `H2`, we prove Jaeger's star characterization on cubic multigraphs: any
edge-adjacency Petersen coloring maps each vertex incidence set bijectively onto the 3-edge star
of a common vertex in `KG(5, 2)`, using triangle-freeness of `KG(5, 2)` (`2 + 2 + 2 = 6 > 5`)
and 3-regularity (`Nat.choose 3 2 = 3`).
-/

namespace OMA.R_arxiv_2504_19201_R2

def H1 : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
    (∀ (e : Fin m) (v : Fin n), ¬ G.IsLoopAt e v) →
    (∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3) →
    OMA.S_arxiv_2504_19201.Bridgeless G →
    (∃ φ : Fin m → Sym2 (Finset (Fin 5)),
      ∀ v ∈ G.vertexSet, ∃ u : Finset (Fin 5),
        u.card = 2 ∧
        Set.BijOn φ (G.incidenceSet v)
          {c : Sym2 (Finset (Fin 5)) |
            ∃ w : Finset (Fin 5), w.card = 2 ∧ Disjoint u w ∧ c = s(u, w)}) →
    ∃ J : Fin 4 → Set (Fin m),
      (∀ i, J i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Odd (OMA.S_arxiv_2504_19201.degreeIn G (J i) v)) ∧
      (∀ e ∈ G.edgeSet, (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2) ∧
      10 * {v : Fin n | ∃ i, OMA.S_arxiv_2504_19201.degreeIn G (J i) v = 3}.ncard ≤
        G.vertexSet.ncard

def H2 : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
    (∀ (e : Fin m) (v : Fin n), ¬ G.IsLoopAt e v) →
    (∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3) →
    OMA.S_arxiv_2504_19201.Bridgeless G →
    (¬ ∃ φ : Fin m → Sym2 (Finset (Fin 5)),
      (∀ e ∈ G.edgeSet, ∃ u w : Finset (Fin 5),
        u.card = 2 ∧ w.card = 2 ∧ Disjoint u w ∧ φ e = s(u, w)) ∧
      (∀ v ∈ G.vertexSet, ∀ e₁ ∈ G.incidenceSet v, ∀ e₂ ∈ G.incidenceSet v,
        e₁ ≠ e₂ → φ e₁ ≠ φ e₂ ∧
          ∃ u : Finset (Fin 5), u.card = 2 ∧ u ∈ φ e₁ ∧ u ∈ φ e₂)) →
    ∃ J : Fin 4 → Set (Fin m),
      (∀ i, J i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Odd (OMA.S_arxiv_2504_19201.degreeIn G (J i) v)) ∧
      (∀ e ∈ G.edgeSet, (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2) ∧
      10 * {v : Fin n | ∃ i, OMA.S_arxiv_2504_19201.degreeIn G (J i) v = 3}.ncard ≤
        G.vertexSet.ncard

lemma not_pairwise_disjoint_three_card_two
    {u₁ u₂ u₃ : Finset (Fin 5)}
    (h₁ : u₁.card = 2) (h₂ : u₂.card = 2) (h₃ : u₃.card = 2)
    (hd₁₂ : Disjoint u₁ u₂) (hd₁₃ : Disjoint u₁ u₃) (hd₂₃ : Disjoint u₂ u₃) :
    False := by
  have hd : Disjoint (u₁ ∪ u₂) u₃ := Finset.disjoint_union_left.mpr ⟨hd₁₃, hd₂₃⟩
  have hcard : (u₁ ∪ u₂ ∪ u₃).card = 6 := by
    rw [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hd₁₂, h₁, h₂, h₃]
  have hle : (u₁ ∪ u₂ ∪ u₃).card ≤ (Finset.univ : Finset (Fin 5)).card :=
    Finset.card_le_univ _
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega

lemma disjoint_of_mem_mem_kneser_edge
    {c : Sym2 (Finset (Fin 5))} {x y : Finset (Fin 5)}
    (hc : ∃ a b : Finset (Fin 5), a.card = 2 ∧ b.card = 2 ∧ Disjoint a b ∧ c = s(a, b))
    (hx : x ∈ c) (hy : y ∈ c) (hne : x ≠ y) :
    Disjoint x y := by
  rcases hc with ⟨a, b, _, _, hab, rfl⟩
  have hxy : s(x, y) = s(a, b) := ((Sym2.mem_and_mem_iff hne).mp ⟨hx, hy⟩).symm
  rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab
  · exact hab.symm

lemma exists_common_vertex_of_kneser_triple
    {c₁ c₂ c₃ : Sym2 (Finset (Fin 5))}
    (hc₁ : ∃ a b : Finset (Fin 5), a.card = 2 ∧ b.card = 2 ∧ Disjoint a b ∧ c₁ = s(a, b))
    (hc₂ : ∃ a b : Finset (Fin 5), a.card = 2 ∧ b.card = 2 ∧ Disjoint a b ∧ c₂ = s(a, b))
    (hc₃ : ∃ a b : Finset (Fin 5), a.card = 2 ∧ b.card = 2 ∧ Disjoint a b ∧ c₃ = s(a, b))
    {u₁₂ u₁₃ u₂₃ : Finset (Fin 5)}
    (h₁₂ : u₁₂.card = 2 ∧ u₁₂ ∈ c₁ ∧ u₁₂ ∈ c₂)
    (h₁₃ : u₁₃.card = 2 ∧ u₁₃ ∈ c₁ ∧ u₁₃ ∈ c₃)
    (h₂₃ : u₂₃.card = 2 ∧ u₂₃ ∈ c₂ ∧ u₂₃ ∈ c₃) :
    ∃ u : Finset (Fin 5), u.card = 2 ∧ u ∈ c₁ ∧ u ∈ c₂ ∧ u ∈ c₃ := by
  by_cases eq₁ : u₁₂ = u₁₃
  · exact ⟨u₁₂, h₁₂.1, h₁₂.2.1, h₁₂.2.2, eq₁ ▸ h₁₃.2.2⟩
  · by_cases eq₂ : u₂₃ = u₁₂
    · exact ⟨u₁₂, h₁₂.1, h₁₂.2.1, h₁₂.2.2, eq₂ ▸ h₂₃.2.2⟩
    · by_cases eq₃ : u₂₃ = u₁₃
      · exact ⟨u₁₃, h₁₃.1, h₁₃.2.1, eq₃ ▸ h₂₃.2.1, h₁₃.2.2⟩
      · exfalso
        exact not_pairwise_disjoint_three_card_two h₁₂.1 h₁₃.1 h₂₃.1
          (disjoint_of_mem_mem_kneser_edge hc₁ h₁₂.2.1 h₁₃.2.1 eq₁)
          (disjoint_of_mem_mem_kneser_edge hc₂ h₁₂.2.2 h₂₃.2.1 (Ne.symm eq₂))
          (disjoint_of_mem_mem_kneser_edge hc₃ h₁₃.2.2 h₂₃.2.2 (Ne.symm eq₃))

lemma kneser_star_ncard_le_three {u : Finset (Fin 5)} (hu : u.card = 2) :
    {c : Sym2 (Finset (Fin 5)) |
      ∃ w : Finset (Fin 5), w.card = 2 ∧ Disjoint u w ∧ c = s(u, w)}.ncard ≤ 3 := by
  have hsub :
      {c : Sym2 (Finset (Fin 5)) |
        ∃ w : Finset (Fin 5), w.card = 2 ∧ Disjoint u w ∧ c = s(u, w)} ⊆
      (fun w : Finset (Fin 5) => s(u, w)) ''
        ((uᶜ.powersetCard 2 : Finset (Finset (Fin 5))) : Set (Finset (Fin 5))) := by
    rintro c ⟨w, hw, huw, rfl⟩
    exact ⟨w, Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
      ⟨Finset.subset_compl_iff_disjoint_left.mpr huw, hw⟩), rfl⟩
  have hcard :
      (((uᶜ.powersetCard 2 : Finset (Finset (Fin 5))) : Set (Finset (Fin 5)))).ncard = 3 := by
    rw [Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, hu]
    decide
  exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_image_le).trans hcard.le)

lemma mem_kneser_star_of_mem_edge
    {c : Sym2 (Finset (Fin 5))} {u : Finset (Fin 5)}
    (hc : ∃ a b : Finset (Fin 5), a.card = 2 ∧ b.card = 2 ∧ Disjoint a b ∧ c = s(a, b))
    (hu : u ∈ c) :
    c ∈ {c' : Sym2 (Finset (Fin 5)) |
      ∃ w : Finset (Fin 5), w.card = 2 ∧ Disjoint u w ∧ c' = s(u, w)} := by
  rcases hc with ⟨a, b, ha, hb, hab, rfl⟩
  rcases Sym2.mem_iff.mp hu with rfl | rfl
  · exact ⟨b, hb, hab, rfl⟩
  · exact ⟨a, ha, hab.symm, Sym2.eq_swap⟩

lemma jaeger_implies_star_bij {n m : ℕ} (G : Graph (Fin n) (Fin m))
    (hcubic : ∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3)
    (φ : Fin m → Sym2 (Finset (Fin 5)))
    (hφ_edge : ∀ e ∈ G.edgeSet, ∃ u w : Finset (Fin 5),
      u.card = 2 ∧ w.card = 2 ∧ Disjoint u w ∧ φ e = s(u, w))
    (hφ_adj : ∀ v ∈ G.vertexSet, ∀ e₁ ∈ G.incidenceSet v, ∀ e₂ ∈ G.incidenceSet v,
      e₁ ≠ e₂ → φ e₁ ≠ φ e₂ ∧
        ∃ u : Finset (Fin 5), u.card = 2 ∧ u ∈ φ e₁ ∧ u ∈ φ e₂) :
    ∀ v ∈ G.vertexSet, ∃ u : Finset (Fin 5),
      u.card = 2 ∧
      Set.BijOn φ (G.incidenceSet v)
        {c : Sym2 (Finset (Fin 5)) |
          ∃ w : Finset (Fin 5), w.card = 2 ∧ Disjoint u w ∧ c = s(u, w)} := by
  intro v hv
  obtain ⟨e₁, e₂, e₃, hne₁₂, hne₁₃, hne₂₃, hinc⟩ := Set.ncard_eq_three.mp (hcubic v hv)
  have he₁ : e₁ ∈ G.incidenceSet v := by rw [hinc]; simp
  have he₂ : e₂ ∈ G.incidenceSet v := by rw [hinc]; simp
  have he₃ : e₃ ∈ G.incidenceSet v := by rw [hinc]; simp
  have hc₁ := hφ_edge e₁ (G.incidenceSet_subset_edgeSet v he₁)
  have hc₂ := hφ_edge e₂ (G.incidenceSet_subset_edgeSet v he₂)
  have hc₃ := hφ_edge e₃ (G.incidenceSet_subset_edgeSet v he₃)
  obtain ⟨_, u₁₂, hu₁₂_card, hu₁₂_1, hu₁₂_2⟩ := hφ_adj v hv e₁ he₁ e₂ he₂ hne₁₂
  obtain ⟨_, u₁₃, hu₁₃_card, hu₁₃_1, hu₁₃_3⟩ := hφ_adj v hv e₁ he₁ e₃ he₃ hne₁₃
  obtain ⟨_, u₂₃, hu₂₃_card, hu₂₃_2, hu₂₃_3⟩ := hφ_adj v hv e₂ he₂ e₃ he₃ hne₂₃
  obtain ⟨u, hu_card, hu₁, hu₂, hu₃⟩ :=
    exists_common_vertex_of_kneser_triple hc₁ hc₂ hc₃
      ⟨hu₁₂_card, hu₁₂_1, hu₁₂_2⟩
      ⟨hu₁₃_card, hu₁₃_1, hu₁₃_3⟩
      ⟨hu₂₃_card, hu₂₃_2, hu₂₃_3⟩
  have hmaps :
      Set.MapsTo φ (G.incidenceSet v)
        {c : Sym2 (Finset (Fin 5)) |
          ∃ w : Finset (Fin 5), w.card = 2 ∧ Disjoint u w ∧ c = s(u, w)} := by
    intro e he
    have he_cases : e = e₁ ∨ e = e₂ ∨ e = e₃ := by
      rw [hinc] at he
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using he
    rcases he_cases with rfl | rfl | rfl
    · exact mem_kneser_star_of_mem_edge hc₁ hu₁
    · exact mem_kneser_star_of_mem_edge hc₂ hu₂
    · exact mem_kneser_star_of_mem_edge hc₃ hu₃
  have hinj : Set.InjOn φ (G.incidenceSet v) := by
    intro a ha b hb hab
    by_contra hne
    exact (hφ_adj v hv a ha b hb hne).1 hab
  have himg_eq :
      φ '' G.incidenceSet v =
        {c : Sym2 (Finset (Fin 5)) |
          ∃ w : Finset (Fin 5), w.card = 2 ∧ Disjoint u w ∧ c = s(u, w)} := by
    have himg_card : (φ '' G.incidenceSet v).ncard = 3 := by
      rw [hinj.ncard_image, hcubic v hv]
    have hstar_le :
        {c : Sym2 (Finset (Fin 5)) |
          ∃ w : Finset (Fin 5), w.card = 2 ∧ Disjoint u w ∧ c = s(u, w)}.ncard ≤
            (φ '' G.incidenceSet v).ncard := by
      rw [himg_card]
      exact kneser_star_ncard_le_three hu_card
    exact Set.eq_of_subset_of_ncard_le hmaps.image_subset hstar_le
  exact ⟨u, hu_card, hmaps, hinj, himg_eq.symm.subset⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2504_19201.main := by
  intro h1 h2 n m G hloop hcubic hbridge
  by_cases hcol :
    ∃ φ : Fin m → Sym2 (Finset (Fin 5)),
      (∀ e ∈ G.edgeSet, ∃ u w : Finset (Fin 5),
        u.card = 2 ∧ w.card = 2 ∧ Disjoint u w ∧ φ e = s(u, w)) ∧
      (∀ v ∈ G.vertexSet, ∀ e₁ ∈ G.incidenceSet v, ∀ e₂ ∈ G.incidenceSet v,
        e₁ ≠ e₂ → φ e₁ ≠ φ e₂ ∧
          ∃ u : Finset (Fin 5), u.card = 2 ∧ u ∈ φ e₁ ∧ u ∈ φ e₂)
  · rcases hcol with ⟨φ, hφ_edge, hφ_adj⟩
    exact h1 n m G hloop hcubic hbridge ⟨φ, jaeger_implies_star_bij G hcubic φ hφ_edge hφ_adj⟩
  · exact h2 n m G hloop hcubic hbridge hcol

end OMA.R_arxiv_2504_19201_R2
