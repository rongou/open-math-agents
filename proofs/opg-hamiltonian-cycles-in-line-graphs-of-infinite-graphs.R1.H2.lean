import OMAReductions.R_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs_R1

-- Step H2 of reduction opg-hamiltonian-cycles-in-line-graphs-of-infinite-graphs.R1
-- Proves that the line graph of any four-edge-connected graph is four-vertex-connected.

section Proof

open Classical
open OMA.S_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs

private lemma exists_mem_notMem_of_card_lt_encard {α : Type*} {T : Set α} (A : Finset α)
    (hlt : (A.card : ℕ∞) < T.encard) : ∃ x ∈ T, x ∉ A := by
  by_contra h
  push Not at h
  have hsub : T ⊆ (A : Set α) := fun x hx => Finset.mem_coe.mpr (h x hx)
  have hle : T.encard ≤ (A.card : ℕ∞) := by
    calc T.encard ≤ (A : Set α).encard := Set.encard_le_encard hsub
      _ = (A.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard A
  exact not_le_of_gt hlt hle

private lemma mem_edgeCut_singleton {V : Type*} {G : SimpleGraph V} {u : V} {e : Sym2 V}
    (he : e ∈ edgeCut G {u}) : e ∈ G.edgeSet ∧ ∃ w : V, w ≠ u ∧ e = s(u, w) := by
  rcases he with ⟨heG, x, hx, y, hy, rfl⟩
  rw [Set.mem_singleton_iff] at hx hy
  subst hx
  exact ⟨heG, y, hy, rfl⟩

private lemma non_incident_ne {V : Type*} {u w₀ w : V} {e₄ : Sym2 V}
    (hw₀_ne : w₀ ≠ u) (he₀_ne : s(u, w) ≠ s(u, w₀)) (hw₀_mem : w₀ ∈ e₄) :
    e₄ ≠ s(u, w) := by
  intro heq
  rw [heq, Sym2.mem_iff] at hw₀_mem
  rcases hw₀_mem with h1 | h2
  · exact hw₀_ne h1
  · apply he₀_ne
    rw [h2]

private lemma five_edges_of_fourEdgeConnected {V : Type*} {G : SimpleGraph V}
    (hG : IsFourEdgeConnected G) : Nonempty (Fin 5 ↪ G.edgeSet) := by
  rcases hG with ⟨hnt, hcut⟩
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hu_ne : ({u} : Set V).Nonempty := Set.singleton_nonempty u
  have huc_ne : ({u} : Set V)ᶜ.Nonempty := ⟨v, fun hv => huv (Set.mem_singleton_iff.mp hv).symm⟩
  have h4u : (4 : ℕ∞) ≤ (edgeCut G {u}).encard := hcut {u} hu_ne huc_ne
  obtain ⟨e₀, he₀, _⟩ := exists_mem_notMem_of_card_lt_encard (∅ : Finset (Sym2 V))
    (lt_of_lt_of_le (by simp) h4u)
  have hc1 : (({e₀} : Finset (Sym2 V)).card : ℕ∞) < 4 := by
    rw [Finset.card_singleton]
    decide
  obtain ⟨e₁, he₁, he₁_not⟩ := exists_mem_notMem_of_card_lt_encard {e₀} (lt_of_lt_of_le hc1 h4u)
  have hc2 : ((insert e₁ ({e₀} : Finset (Sym2 V))).card : ℕ∞) < 4 := by
    have hle : (insert e₁ ({e₀} : Finset (Sym2 V))).card ≤ 2 :=
      le_trans (Finset.card_insert_le _ _) (by simp)
    exact lt_of_le_of_lt (Nat.cast_le.mpr hle) (by decide)
  obtain ⟨e₂, he₂, he₂_not⟩ := exists_mem_notMem_of_card_lt_encard (insert e₁ {e₀})
    (lt_of_lt_of_le hc2 h4u)
  have hc3 : ((insert e₂ (insert e₁ ({e₀} : Finset (Sym2 V)))).card : ℕ∞) < 4 := by
    have hle : (insert e₂ (insert e₁ ({e₀} : Finset (Sym2 V)))).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _)
        (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
    exact lt_of_le_of_lt (Nat.cast_le.mpr hle) (by decide)
  obtain ⟨e₃, he₃, he₃_not⟩ := exists_mem_notMem_of_card_lt_encard (insert e₂ (insert e₁ {e₀}))
    (lt_of_lt_of_le hc3 h4u)
  rcases mem_edgeCut_singleton he₀ with ⟨he₀G, w₀, hw₀_ne, he₀_eq⟩
  rcases mem_edgeCut_singleton he₁ with ⟨he₁G, w₁, _, he₁_eq⟩
  rcases mem_edgeCut_singleton he₂ with ⟨he₂G, w₂, _, he₂_eq⟩
  rcases mem_edgeCut_singleton he₃ with ⟨he₃G, w₃, _, he₃_eq⟩
  have hw₀_ne_set : ({w₀} : Set V).Nonempty := Set.singleton_nonempty w₀
  have hw₀c_ne : ({w₀} : Set V)ᶜ.Nonempty :=
    ⟨u, fun hu => hw₀_ne (Set.mem_singleton_iff.mp hu).symm⟩
  have h4w : (4 : ℕ∞) ≤ (edgeCut G {w₀}).encard := hcut {w₀} hw₀_ne_set hw₀c_ne
  obtain ⟨e₄, he₄, he₄_not⟩ := exists_mem_notMem_of_card_lt_encard {e₀} (lt_of_lt_of_le hc1 h4w)
  rcases mem_edgeCut_singleton he₄ with ⟨he₄G, z, _, he₄_eq⟩
  have hw₀_mem_e₄ : w₀ ∈ e₄ := by
    rw [he₄_eq]
    exact Sym2.mem_mk_left w₀ z
  have h10 : e₁ ≠ e₀ := by simpa using he₁_not
  have h21 : e₂ ≠ e₁ := fun h => he₂_not (by simp [h])
  have h20 : e₂ ≠ e₀ := fun h => he₂_not (by simp [h])
  have h32 : e₃ ≠ e₂ := fun h => he₃_not (by simp [h])
  have h31 : e₃ ≠ e₁ := fun h => he₃_not (by simp [h])
  have h30 : e₃ ≠ e₀ := fun h => he₃_not (by simp [h])
  have h40 : e₄ ≠ e₀ := by simpa using he₄_not
  have h41 : e₄ ≠ e₁ := by
    rw [he₁_eq]
    exact non_incident_ne hw₀_ne (by rwa [← he₁_eq, ← he₀_eq]) hw₀_mem_e₄
  have h42 : e₄ ≠ e₂ := by
    rw [he₂_eq]
    exact non_incident_ne hw₀_ne (by rwa [← he₂_eq, ← he₀_eq]) hw₀_mem_e₄
  have h43 : e₄ ≠ e₃ := by
    rw [he₃_eq]
    exact non_incident_ne hw₀_ne (by rwa [← he₃_eq, ← he₀_eq]) hw₀_mem_e₄
  let a₀ : G.edgeSet := ⟨e₀, he₀G⟩
  let a₁ : G.edgeSet := ⟨e₁, he₁G⟩
  let a₂ : G.edgeSet := ⟨e₂, he₂G⟩
  let a₃ : G.edgeSet := ⟨e₃, he₃G⟩
  let a₄ : G.edgeSet := ⟨e₄, he₄G⟩
  have ha10 : a₁ ≠ a₀ := fun h => h10 (congrArg Subtype.val h)
  have ha20 : a₂ ≠ a₀ := fun h => h20 (congrArg Subtype.val h)
  have ha21 : a₂ ≠ a₁ := fun h => h21 (congrArg Subtype.val h)
  have ha30 : a₃ ≠ a₀ := fun h => h30 (congrArg Subtype.val h)
  have ha31 : a₃ ≠ a₁ := fun h => h31 (congrArg Subtype.val h)
  have ha32 : a₃ ≠ a₂ := fun h => h32 (congrArg Subtype.val h)
  have ha40 : a₄ ≠ a₀ := fun h => h40 (congrArg Subtype.val h)
  have ha41 : a₄ ≠ a₁ := fun h => h41 (congrArg Subtype.val h)
  have ha42 : a₄ ≠ a₂ := fun h => h42 (congrArg Subtype.val h)
  have ha43 : a₄ ≠ a₃ := fun h => h43 (congrArg Subtype.val h)
  let f : Fin 5 → G.edgeSet := fun i =>
    match i.1 with
    | 0 => a₀
    | 1 => a₁
    | 2 => a₂
    | 3 => a₃
    | _ => a₄
  refine ⟨⟨f, ?_⟩⟩
  rintro ⟨iv, hi⟩ ⟨jv, hj⟩ heq
  apply Fin.ext
  dsimp only [f] at heq ⊢
  interval_cases iv <;> interval_cases jv
  all_goals first
    | rfl
    | exact False.elim (ha10 heq)
    | exact False.elim (ha10 heq.symm)
    | exact False.elim (ha20 heq)
    | exact False.elim (ha20 heq.symm)
    | exact False.elim (ha21 heq)
    | exact False.elim (ha21 heq.symm)
    | exact False.elim (ha30 heq)
    | exact False.elim (ha30 heq.symm)
    | exact False.elim (ha31 heq)
    | exact False.elim (ha31 heq.symm)
    | exact False.elim (ha32 heq)
    | exact False.elim (ha32 heq.symm)
    | exact False.elim (ha40 heq)
    | exact False.elim (ha40 heq.symm)
    | exact False.elim (ha41 heq)
    | exact False.elim (ha41 heq.symm)
    | exact False.elim (ha42 heq)
    | exact False.elim (ha42 heq.symm)
    | exact False.elim (ha43 heq)
    | exact False.elim (ha43 heq.symm)

private lemma lineGraph_induce_reachable_of_common_vertex {V : Type*} {G : SimpleGraph V}
    {S : Finset G.edgeSet} (a b : ↥((S : Set G.edgeSet)ᶜ)) (v : V)
    (hva : v ∈ (a.1.1 : Sym2 V)) (hvb : v ∈ (b.1.1 : Sym2 V)) :
    (G.lineGraph.induce (S : Set G.edgeSet)ᶜ).Reachable a b := by
  by_cases hab : a = b
  · subst hab
    exact SimpleGraph.Reachable.refl a
  · have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    have hadj : (G.lineGraph.induce (S : Set G.edgeSet)ᶜ).Adj a b :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, v, hva, hvb⟩
    exact hadj.reachable

private lemma lineGraph_fourVertexConnected {V : Type*} (G : SimpleGraph V)
    (hG : IsFourEdgeConnected G) : IsFourVertexConnected G.lineGraph := by
  have hemb_ne : Nonempty (Fin 5 ↪ G.edgeSet) := five_edges_of_fourEdgeConnected hG
  refine ⟨hemb_ne, fun S hS => ?_⟩
  obtain ⟨emb⟩ := hemb_ne
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let T : Finset G.edgeSet := Finset.univ.map emb
  have hT_card : T.card = 5 := by simp [T]
  have hnot_sub : ¬ T ⊆ S := by
    intro hsub
    have hle : T.card ≤ S.card := Finset.card_le_card hsub
    omega
  obtain ⟨e₀, _, he₀_notS⟩ := Finset.not_subset.mp hnot_sub
  let a₀ : ↥((S : Set G.edgeSet)ᶜ) := ⟨e₀, fun h => he₀_notS (Finset.mem_coe.mp h)⟩
  refine ⟨a₀, fun b => ?_⟩
  let F : Set (Sym2 V) := Subtype.val '' (S : Set G.edgeSet)
  have hF_encard : F.encard ≤ (S.card : ℕ∞) := by
    calc F.encard ≤ (S : Set G.edgeSet).encard := Set.encard_image_le _ _
      _ = (S.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard S
  let G' : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ s(x, y) ∉ F
    symm := ⟨fun x y ⟨hadj, hnot⟩ => ⟨hadj.symm, by rwa [Sym2.eq_swap]⟩⟩
    loopless := ⟨fun x ⟨hadj, _⟩ => G.loopless.irrefl x hadj⟩
  }
  have hG'_reach : ∀ u₁ u₂ : V, G'.Reachable u₁ u₂ := by
    intro u₁ u₂
    by_contra hnot
    let C : Set V := {x : V | G'.Reachable u₁ x}
    have hC_ne : C.Nonempty := ⟨u₁, SimpleGraph.Reachable.refl u₁⟩
    have hCc_ne : Cᶜ.Nonempty := ⟨u₂, hnot⟩
    have h4C : (4 : ℕ∞) ≤ (edgeCut G C).encard := hG.2 C hC_ne hCc_ne
    have hsubF : edgeCut G C ⊆ F := by
      rintro e ⟨heG, x, hx, y, hy, rfl⟩
      by_contra hnotF
      have hadjG : G.Adj x y := G.mem_edgeSet.mp heG
      have hadjG' : G'.Adj x y := ⟨hadjG, hnotF⟩
      exact hy (hx.trans hadjG'.reachable)
    have hle : (4 : ℕ∞) ≤ (S.card : ℕ∞) :=
      le_trans h4C (le_trans (Set.encard_le_encard hsubF) hF_encard)
    have hle_nat : 4 ≤ S.card := Nat.cast_le.mp hle
    omega
  have hhas_endpoint : ∀ c : ↥((S : Set G.edgeSet)ᶜ), ∃ u : V, u ∈ (c.1.1 : Sym2 V) := by
    rintro ⟨⟨ec, _⟩, _⟩
    induction ec using Sym2.ind with
    | _ u v => exact ⟨u, Sym2.mem_mk_left u v⟩
  obtain ⟨u₁, hu₁⟩ := hhas_endpoint a₀
  obtain ⟨u₂, hu₂⟩ := hhas_endpoint b
  obtain ⟨p⟩ := hG'_reach u₁ u₂
  have hwalk : ∀ {u v : V} (q : G'.Walk u v), v ∈ (b.1.1 : Sym2 V) →
      ∀ (c : ↥((S : Set G.edgeSet)ᶜ)), u ∈ (c.1.1 : Sym2 V) →
        (G.lineGraph.induce (S : Set G.edgeSet)ᶜ).Reachable c b := by
    intro u v q
    induction q with
    | nil =>
      intro hv c hc
      exact lineGraph_induce_reachable_of_common_vertex c b _ hc hv
    | @cons x y _ hadj q' ih =>
      intro hv c hc
      have hadjG : G.Adj x y := hadj.1
      have hnotF : s(x, y) ∉ F := hadj.2
      let exy : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadjG⟩
      have hexy_compl : exy ∈ (S : Set G.edgeSet)ᶜ := by
        intro hmemS
        exact hnotF ⟨exy, hmemS, rfl⟩
      let d : ↥((S : Set G.edgeSet)ᶜ) := ⟨exy, hexy_compl⟩
      have hcd : (G.lineGraph.induce (S : Set G.edgeSet)ᶜ).Reachable c d :=
        lineGraph_induce_reachable_of_common_vertex c d x hc (Sym2.mem_mk_left x y)
      have hdb := ih hv d (Sym2.mem_mk_right x y)
      exact hcd.trans hdb
  exact hwalk p hu₂ a₀ hu₁

end Proof

theorem OMA.solution :
    OMA.R_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs_R1.H2 := by
  intro V G hG
  exact lineGraph_fourVertexConnected G hG
