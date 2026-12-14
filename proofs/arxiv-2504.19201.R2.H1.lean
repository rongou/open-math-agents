import OMAReductions.R_arxiv_2504_19201_R2

/-!
# Triangle expansion bound for Petersen-colorable bridgeless cubic multigraphs

Credit: @bigdegenenergy

Source: https://arxiv.org/html/2504.19201, Conjecture 8 and Remark 1.

We prove `OMA.R_arxiv_2504_19201_R2.H1`: every loopless bridgeless cubic multigraph
admitting a star-bijection Petersen coloring into `KG(5, 2)` has four odd-degree
edge subsets covering every edge once or twice such that at most `|V(G)| / 10`
vertices have degree `3` in some subset.

The proof constructs an explicit 4-parity-subgraph cover of the Petersen graph
`KG(5, 2)` whose unique degree-3 vertex is `{0, 1}`, uses the pigeonhole principle
across the 10 fibers of the vertex map `V(G) → V(KG(5, 2))` to choose a smallest
fiber `u₀`, applies an automorphism of `KG(5, 2)` induced by a permutation of `Fin 5`
sending `u₀` to `{0, 1}`, and pulls the cover back along the composed edge coloring.
-/

namespace OMA.P_arxiv_2504_19201_R2_H1

private def v01 : Finset (Fin 5) := {0, 1}
private def v02 : Finset (Fin 5) := {0, 2}
private def v03 : Finset (Fin 5) := {0, 3}
private def v04 : Finset (Fin 5) := {0, 4}
private def v12 : Finset (Fin 5) := {1, 2}
private def v13 : Finset (Fin 5) := {1, 3}
private def v14 : Finset (Fin 5) := {1, 4}
private def v23 : Finset (Fin 5) := {2, 3}
private def v24 : Finset (Fin 5) := {2, 4}
private def v34 : Finset (Fin 5) := {3, 4}

private def kneserVerts : Finset (Finset (Fin 5)) :=
  {v01, v02, v03, v04, v12, v13, v14, v23, v24, v34}

private def kneserEdges : Finset (Sym2 (Finset (Fin 5))) :=
  { s(v01, v23), s(v01, v24), s(v01, v34),
    s(v02, v13), s(v02, v14), s(v02, v34),
    s(v03, v12), s(v03, v14), s(v03, v24),
    s(v04, v12), s(v04, v13), s(v04, v23),
    s(v12, v34), s(v13, v24), s(v14, v23) }

private lemma kneserVerts_card : kneserVerts.card = 10 := by decide

private lemma pair_mem_kneserVerts :
    ∀ a b : Fin 5, a ≠ b → ({a, b} : Finset (Fin 5)) ∈ kneserVerts := by
  decide

private lemma card_two_of_mem_kneserVerts :
    ∀ u ∈ kneserVerts, u.card = 2 := by
  decide

private lemma mem_kneserVerts_iff (u : Finset (Fin 5)) :
    u ∈ kneserVerts ↔ u.card = 2 := by
  constructor
  · exact card_two_of_mem_kneserVerts u
  · intro hu
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hu
    exact pair_mem_kneserVerts a b hab

private def kneserStar (u : Finset (Fin 5)) : Set (Sym2 (Finset (Fin 5))) :=
  {c : Sym2 (Finset (Fin 5)) |
    ∃ w : Finset (Fin 5), w.card = 2 ∧ Disjoint u w ∧ c = s(u, w)}

private def kneserStarFinset (u : Finset (Fin 5)) : Finset (Sym2 (Finset (Fin 5))) :=
  (kneserVerts.filter (Disjoint u)).image (fun w => s(u, w))

private lemma coe_kneserStarFinset (u : Finset (Fin 5)) :
    (kneserStarFinset u : Set (Sym2 (Finset (Fin 5)))) = kneserStar u := by
  ext c
  simp only [kneserStarFinset, kneserStar, Finset.coe_image, Set.mem_image,
    Finset.mem_coe, Finset.mem_filter, mem_kneserVerts_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, ⟨hw, huw⟩, rfl⟩
    exact ⟨w, hw, huw, rfl⟩
  · rintro ⟨w, hw, huw, rfl⟩
    exact ⟨w, ⟨hw, huw⟩, rfl⟩

private def baseCover : Fin 4 → Finset (Sym2 (Finset (Fin 5)))
  | 0 => {s(v01, v23), s(v01, v24), s(v01, v34), s(v02, v13), s(v03, v14), s(v04, v12)}
  | 1 => {s(v01, v23), s(v02, v14), s(v03, v24), s(v04, v13), s(v12, v34)}
  | 2 => {s(v01, v24), s(v02, v34), s(v03, v12), s(v04, v13), s(v14, v23)}
  | 3 => {s(v01, v34), s(v02, v14), s(v03, v12), s(v04, v23), s(v13, v24)}

private lemma kneserStar_subset_kneserEdges :
    ∀ u ∈ kneserVerts, kneserStarFinset u ⊆ kneserEdges := by
  decide

private lemma baseCover_deg_odd :
    ∀ u ∈ kneserVerts, ∀ i : Fin 4, (kneserStarFinset u ∩ baseCover i).card % 2 = 1 := by
  decide

private lemma baseCover_deg_three :
    ∀ u ∈ kneserVerts, ∀ i : Fin 4,
      (kneserStarFinset u ∩ baseCover i).card = 3 → u = v01 := by
  decide

private lemma baseCover_edge_cov :
    ∀ c ∈ kneserEdges,
      (c ∈ baseCover 0 ∨ c ∈ baseCover 1 ∨ c ∈ baseCover 2 ∨ c ∈ baseCover 3) ∧
      ((if c ∈ baseCover 0 then 1 else 0) +
       (if c ∈ baseCover 1 then 1 else 0) +
       (if c ∈ baseCover 2 then 1 else 0) +
       (if c ∈ baseCover 3 then 1 else 0) ≤ 2) := by
  intro c hc
  simp only [kneserEdges, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private lemma exists_perm_map_eq_v01 {u : Finset (Fin 5)} (hu : u.card = 2) :
    ∃ σ : Equiv.Perm (Fin 5), u.map σ.toEmbedding = v01 := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hu
  let σ₁ : Equiv.Perm (Fin 5) := Equiv.swap a 0
  let σ₂ : Equiv.Perm (Fin 5) := Equiv.swap (σ₁ b) 1
  refine ⟨σ₁.trans σ₂, ?_⟩
  have hσ₁a : σ₁ a = 0 := Equiv.swap_apply_left a 0
  have hσ₁b_ne : σ₁ b ≠ 0 := by
    rw [← hσ₁a]
    exact σ₁.injective.ne hab.symm
  have hσa : (σ₁.trans σ₂) a = 0 := by
    simp only [Equiv.trans_apply, hσ₁a]
    exact Equiv.swap_apply_of_ne_of_ne hσ₁b_ne.symm (by decide)
  have hσb : (σ₁.trans σ₂) b = 1 := by
    simp only [Equiv.trans_apply, σ₂, Equiv.swap_apply_left]
  ext x
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_insert,
    Finset.mem_singleton, v01]
  constructor
  · rintro ⟨y, rfl | rfl, rfl⟩
    · exact Or.inl hσa
    · exact Or.inr hσb
  · rintro (rfl | rfl)
    · exact ⟨a, Or.inl rfl, hσa⟩
    · exact ⟨b, Or.inr rfl, hσb⟩

private def permEdge (σ : Equiv.Perm (Fin 5)) :
    Sym2 (Finset (Fin 5)) → Sym2 (Finset (Fin 5)) :=
  Sym2.map (fun s : Finset (Fin 5) => s.map σ.toEmbedding)

private lemma map_symm_map (σ : Equiv.Perm (Fin 5)) (s : Finset (Fin 5)) :
    (s.map σ.toEmbedding).map σ.symm.toEmbedding = s := by
  ext x
  simp

private lemma disjoint_map_perm {σ : Equiv.Perm (Fin 5)} {a b : Finset (Fin 5)}
    (hab : Disjoint a b) : Disjoint (a.map σ.toEmbedding) (b.map σ.toEmbedding) := by
  rw [Finset.disjoint_left] at hab ⊢
  intro x hxa hxb
  rcases Finset.mem_map.mp hxa with ⟨y, hya, rfl⟩
  rcases Finset.mem_map.mp hxb with ⟨z, hzb, hzy⟩
  exact hab hya ((σ.injective hzy) ▸ hzb)

private lemma permEdge_leftInverse (σ : Equiv.Perm (Fin 5)) :
    Function.LeftInverse (permEdge σ.symm) (permEdge σ) := by
  intro c
  induction c using Sym2.ind with
  | _ a b =>
    simp [permEdge, map_symm_map]

private lemma permEdge_bijOn_kneserStar (σ : Equiv.Perm (Fin 5)) (u : Finset (Fin 5)) :
    Set.BijOn (permEdge σ) (kneserStar u) (kneserStar (u.map σ.toEmbedding)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro c ⟨w, hw, huw, rfl⟩
    exact ⟨w.map σ.toEmbedding, by simpa using hw, disjoint_map_perm huw, rfl⟩
  · intro a _ b _ hab
    exact (permEdge_leftInverse σ).injective hab
  · rintro c ⟨w', hw', huw', rfl⟩
    let w := w'.map σ.symm.toEmbedding
    have hw : w.card = 2 := by simpa [w] using hw'
    have huw : Disjoint u w := by
      have h := disjoint_map_perm (σ := σ.symm) huw'
      simpa [w, map_symm_map] using h
    have hw_eq : w.map σ.toEmbedding = w' := by
      simpa [w] using map_symm_map σ.symm w'
    refine ⟨s(u, w), ⟨w, hw, huw, rfl⟩, ?_⟩
    simp [permEdge, hw_eq]

private lemma exists_small_fiber {α : Type*} (S : Finset α) (f : α → Finset (Fin 5))
    (hf : ∀ x ∈ S, f x ∈ kneserVerts) :
    ∃ u₀ ∈ kneserVerts, 10 * (S.filter (fun x => f x = u₀)).card ≤ S.card := by
  by_contra h
  push Not at h
  have hne : kneserVerts.Nonempty := ⟨v01, by decide⟩
  have hlt :
      ∑ _u ∈ kneserVerts, S.card <
        ∑ u ∈ kneserVerts, 10 * (S.filter (fun x => f x = u)).card :=
    Finset.sum_lt_sum_of_nonempty hne h
  have hlhs : ∑ _u ∈ kneserVerts, S.card = 10 * S.card := by
    rw [Finset.sum_const, kneserVerts_card, smul_eq_mul]
  have hrhs :
      ∑ u ∈ kneserVerts, 10 * (S.filter (fun x => f x = u)).card = 10 * S.card := by
    rw [← Finset.mul_sum, Finset.sum_card_fiberwise_eq_card_filter,
      Finset.filter_true_of_mem hf]
  omega

end OMA.P_arxiv_2504_19201_R2_H1

open OMA.P_arxiv_2504_19201_R2_H1 in
theorem OMA.solution : OMA.R_arxiv_2504_19201_R2.H1 := by
  intro n m G _ _ _ hcol
  classical
  rcases hcol with ⟨φ, hφ⟩
  -- Choose a vertex assignment ψ : Fin n → Finset (Fin 5) for vertices of G.
  let ψ : Fin n → Finset (Fin 5) := fun v =>
    if hv : v ∈ G.vertexSet then (hφ v hv).choose else v01
  have hψ_card : ∀ v ∈ G.vertexSet, (ψ v).card = 2 := by
    intro v hv
    simpa [ψ, hv] using (hφ v hv).choose_spec.1
  have hψ_bij : ∀ v ∈ G.vertexSet, Set.BijOn φ (G.incidenceSet v) (kneserStar (ψ v)) := by
    intro v hv
    simpa [ψ, hv, kneserStar] using (hφ v hv).choose_spec.2
  -- Pigeonhole on the 10 vertices of KG(5, 2) to pick a fiber u₀ of size ≤ |V(G)| / 10.
  let VG : Finset (Fin n) := G.vertexSet.toFinset
  have hψ_mem : ∀ v ∈ VG, ψ v ∈ kneserVerts := by
    intro v hv
    exact (mem_kneserVerts_iff (ψ v)).mpr (hψ_card v (Set.mem_toFinset.mp hv))
  obtain ⟨u₀, hu₀_mem, hu₀_small⟩ := exists_small_fiber VG ψ hψ_mem
  have hu₀_card : u₀.card = 2 := (mem_kneserVerts_iff u₀).mp hu₀_mem
  -- Apply an automorphism of KG(5, 2) taking u₀ to v01 = {0, 1}.
  obtain ⟨σ, hσu₀⟩ := exists_perm_map_eq_v01 hu₀_card
  let φ' : Fin m → Sym2 (Finset (Fin 5)) := fun e => permEdge σ (φ e)
  let ψ' : Fin n → Finset (Fin 5) := fun v => (ψ v).map σ.toEmbedding
  have hψ'_mem : ∀ v ∈ G.vertexSet, ψ' v ∈ kneserVerts := by
    intro v hv
    rw [mem_kneserVerts_iff]
    simpa [ψ'] using hψ_card v hv
  have hψ'_bij : ∀ v ∈ G.vertexSet, Set.BijOn φ' (G.incidenceSet v) (kneserStar (ψ' v)) := by
    intro v hv
    exact (permEdge_bijOn_kneserStar σ (ψ v)).comp (hψ_bij v hv)
  -- Pull back the 4-parity-subgraph cover of KG(5, 2) along φ'.
  let J : Fin 4 → Set (Fin m) := fun i => {e ∈ G.edgeSet | φ' e ∈ baseCover i}
  have hdeg_eq : ∀ i : Fin 4, ∀ v ∈ G.vertexSet,
      OMA.S_arxiv_2504_19201.degreeIn G (J i) v =
        (kneserStarFinset (ψ' v) ∩ baseCover i).card := by
    intro i v hv
    unfold OMA.S_arxiv_2504_19201.degreeIn
    have hinter :
        G.incidenceSet v ∩ J i =
          G.incidenceSet v ∩ φ' ⁻¹' (baseCover i : Set (Sym2 (Finset (Fin 5)))) := by
      ext e
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, J]
      constructor
      · rintro ⟨he, _, hφe⟩
        exact ⟨he, hφe⟩
      · rintro ⟨he, hφe⟩
        exact ⟨he, G.incidenceSet_subset_edgeSet v he, hφe⟩
    have hbij := hψ'_bij v hv
    have himg :
        φ' '' (G.incidenceSet v ∩ φ' ⁻¹' (baseCover i : Set (Sym2 (Finset (Fin 5))))) =
          ((kneserStarFinset (ψ' v) ∩ baseCover i : Finset _) : Set (Sym2 (Finset (Fin 5)))) := by
      rw [Set.image_inter_preimage, hbij.image_eq, Finset.coe_inter, coe_kneserStarFinset]
    have hinj :
        Set.InjOn φ' (G.incidenceSet v ∩ φ' ⁻¹' (baseCover i : Set (Sym2 (Finset (Fin 5))))) :=
      hbij.injOn.mono Set.inter_subset_left
    rw [hinter, ← hinj.ncard_image, himg, Set.ncard_coe_finset]
  refine ⟨J, ?_, ?_, ?_, ?_⟩
  · -- Each J i ⊆ G.edgeSet
    intro i e he
    exact he.1
  · -- Odd degree at every vertex v ∈ G.vertexSet
    intro i v hv
    rw [hdeg_eq i v hv]
    exact Nat.odd_iff.mpr (baseCover_deg_odd (ψ' v) (hψ'_mem v hv) i)
  · -- Every edge e ∈ G.edgeSet is covered 1 or 2 times
    intro e he
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    have hx : x ∈ G.vertexSet := G.left_mem_of_isLink hxy
    have he_inc : e ∈ G.incidenceSet x := (G.mem_incidenceSet x e).mpr hxy.inc_left
    have hφ'e : φ' e ∈ kneserStarFinset (ψ' x) := by
      rw [← Finset.mem_coe, coe_kneserStarFinset]
      exact (hψ'_bij x hx).mapsTo he_inc
    have hφ'e_edge : φ' e ∈ kneserEdges :=
      kneserStar_subset_kneserEdges (ψ' x) (hψ'_mem x hx) hφ'e
    obtain ⟨hmem, hle⟩ := baseCover_edge_cov (φ' e) hφ'e_edge
    have hex : ∃ i : Fin 4, e ∈ J i := by
      rcases hmem with h0 | h1 | h2 | h3
      · exact ⟨0, he, h0⟩
      · exact ⟨1, he, h1⟩
      · exact ⟨2, he, h2⟩
      · exact ⟨3, he, h3⟩
    refine ⟨hex, ?_⟩
    have hset :
        {j : Fin 4 | e ∈ J j} =
          ((Finset.univ.filter (fun j : Fin 4 => φ' e ∈ baseCover j) : Finset (Fin 4)) :
            Set (Fin 4)) := by
      ext j
      simp [J, he]
    rw [hset, Set.ncard_coe_finset, Finset.card_filter, Fin.sum_univ_four]
    exact hle
  · -- At most |V(G)| / 10 vertices have degree 3 in some J i
    have hsub :
        {v : Fin n | ∃ i, OMA.S_arxiv_2504_19201.degreeIn G (J i) v = 3} ⊆
          ((VG.filter (fun v => ψ v = u₀) : Finset (Fin n)) : Set (Fin n)) := by
      rintro v ⟨i, hdeg3⟩
      have hv : v ∈ G.vertexSet := by
        by_contra hnv
        have hemp : G.incidenceSet v = ∅ := by
          ext e
          simp only [Set.mem_empty_iff_false, iff_false]
          intro he
          have hinc : G.Inc e v := (G.mem_incidenceSet v e).mp he
          exact hnv (G.left_mem_of_isLink hinc.isLink_other)
        simp [OMA.S_arxiv_2504_19201.degreeIn, hemp] at hdeg3
      rw [hdeg_eq i v hv] at hdeg3
      have hψ'v : ψ' v = v01 := baseCover_deg_three (ψ' v) (hψ'_mem v hv) i hdeg3
      have hψv : ψ v = u₀ := by
        have h1 : (ψ v).map σ.toEmbedding = u₀.map σ.toEmbedding := by
          simpa [ψ', hσu₀] using hψ'v
        have h2 := congrArg (fun s : Finset (Fin 5) => s.map σ.symm.toEmbedding) h1
        simpa [map_symm_map] using h2
      simp only [Finset.mem_coe, Finset.mem_filter, VG, Set.mem_toFinset]
      exact ⟨hv, hψv⟩
    have hcard_le :
        {v : Fin n | ∃ i, OMA.S_arxiv_2504_19201.degreeIn G (J i) v = 3}.ncard ≤
          (VG.filter (fun v => ψ v = u₀)).card := by
      calc
        {v : Fin n | ∃ i, OMA.S_arxiv_2504_19201.degreeIn G (J i) v = 3}.ncard
            ≤ (((VG.filter (fun v => ψ v = u₀) : Finset (Fin n)) : Set (Fin n))).ncard :=
              Set.ncard_le_ncard hsub
        _ = (VG.filter (fun v => ψ v = u₀)).card := Set.ncard_coe_finset _
    have hVG : VG.card = G.vertexSet.ncard := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    omega
