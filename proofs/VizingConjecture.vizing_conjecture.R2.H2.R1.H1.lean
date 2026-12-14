import OMAReductions.R_VizingConjecture_vizing_conjecture_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `VizingConjecture.vizing_conjecture.R2.H2.R1.H1`

We prove that Vizing's inequality on connected finite simple graphs with domination numbers at
least `2` implies Vizing's inequality for all finite simple graphs:
1. Projection onto either factor shows `G.dominationNumber ≤ (G □ H).dominationNumber` (when `β`
   is nonempty) and `H.dominationNumber ≤ (G □ H).dominationNumber` (when `α` is nonempty),
   discharging all pairs with `γ(G) ≤ 1` or `γ(H) ≤ 1`.
2. Taking the union of minimum dominating sets across connected components shows
   `G.dominationNumber ≤ ∑ C : G.ConnectedComponent, C.toSimpleGraph.dominationNumber`.
3. Restricting a minimum dominating set of `G □ H` to each pair of connected components `(C, K)`
   yields a dominating set of `C.toSimpleGraph □ K.toSimpleGraph`, and fiberwise counting over
   `G.ConnectedComponent × H.ConnectedComponent` yields
   `∑ C, ∑ K, (C.toSimpleGraph □ K.toSimpleGraph).dominationNumber ≤ (G □ H).dominationNumber`.
-/

open SimpleGraph

private lemma exists_min_dominating {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) :
    ∃ D : Finset α, G.IsDominating (D : Set α) ∧ D.card = G.dominationNumber := by
  have hne : {n : ℕ | ∃ D : Finset α, G.IsNDominatingSet n D}.Nonempty :=
    ⟨Fintype.card α, Finset.univ, ⟨fun v => Or.inl (Finset.mem_univ v), Finset.card_univ⟩⟩
  obtain ⟨D, hD⟩ := Nat.sInf_mem hne
  exact ⟨D, hD.isDominating, hD.card_eq⟩

private lemma dominationNumber_le_of_isDominating {α : Type} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {D : Finset α} (hD : G.IsDominating (D : Set α)) :
    G.dominationNumber ≤ D.card :=
  Nat.sInf_le ⟨D, ⟨hD, rfl⟩⟩

private lemma dominationNumber_le_boxProd_left {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    G.dominationNumber ≤ (G □ H).dominationNumber := by
  obtain ⟨b₀⟩ := ‹Nonempty β›
  obtain ⟨D, hD, hDcard⟩ := exists_min_dominating (G □ H)
  let D₁ : Finset α := D.image Prod.fst
  have hD₁ : G.IsDominating (D₁ : Set α) := by
    intro a
    rcases hD (a, b₀) with hmem | ⟨⟨a', b'⟩, hw, hadj⟩
    · left
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, b₀), Finset.mem_coe.mp hmem, rfl⟩)
    · rw [SimpleGraph.boxProd_adj] at hadj
      rcases hadj with ⟨hG, _⟩ | ⟨_, haeq⟩
      · right
        exact ⟨a', Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a', b'), Finset.mem_coe.mp hw, rfl⟩), hG⟩
      · left
        dsimp only at haeq
        rw [haeq]
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a', b'), Finset.mem_coe.mp hw, rfl⟩)
  calc G.dominationNumber ≤ D₁.card := dominationNumber_le_of_isDominating hD₁
    _ ≤ D.card := Finset.card_image_le
    _ = (G □ H).dominationNumber := hDcard

private lemma dominationNumber_le_boxProd_right {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty α]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    H.dominationNumber ≤ (G □ H).dominationNumber := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨D, hD, hDcard⟩ := exists_min_dominating (G □ H)
  let D₂ : Finset β := D.image Prod.snd
  have hD₂ : H.IsDominating (D₂ : Set β) := by
    intro b
    rcases hD (a₀, b) with hmem | ⟨⟨a', b'⟩, hw, hadj⟩
    · left
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a₀, b), Finset.mem_coe.mp hmem, rfl⟩)
    · rw [SimpleGraph.boxProd_adj] at hadj
      rcases hadj with ⟨_, hbeq⟩ | ⟨hH, _⟩
      · left
        dsimp only at hbeq
        rw [hbeq]
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a', b'), Finset.mem_coe.mp hw, rfl⟩)
      · right
        exact ⟨b', Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a', b'), Finset.mem_coe.mp hw, rfl⟩), hH⟩
  calc H.dominationNumber ≤ D₂.card := dominationNumber_le_of_isDominating hD₂
    _ ≤ D.card := Finset.card_image_le
    _ = (G □ H).dominationNumber := hDcard

private lemma dominationNumber_le_sum_components {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [Fintype G.ConnectedComponent] :
    G.dominationNumber ≤
      ∑ C : G.ConnectedComponent, C.toSimpleGraph.dominationNumber := by
  classical
  have hex : ∀ C : G.ConnectedComponent,
      ∃ D : Finset C, C.toSimpleGraph.IsDominating (D : Set C) ∧
        D.card = C.toSimpleGraph.dominationNumber :=
    fun C => exists_min_dominating C.toSimpleGraph
  choose f hf_dom hf_card using hex
  let D : Finset α :=
    Finset.univ.biUnion fun C : G.ConnectedComponent =>
      (f C).map ⟨Subtype.val, Subtype.val_injective⟩
  have hD_dom : G.IsDominating (D : Set α) := by
    intro a
    let C : G.ConnectedComponent := G.connectedComponentMk a
    let u : C := ⟨a, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
    rcases hf_dom C u with hu | ⟨w, hw, hadj⟩
    · left
      refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, ?_⟩)
      exact Finset.mem_map.mpr ⟨u, Finset.mem_coe.mp hu, rfl⟩
    · right
      refine ⟨w.val, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, ?_⟩), hadj⟩
      exact Finset.mem_map.mpr ⟨w, Finset.mem_coe.mp hw, rfl⟩
  calc G.dominationNumber ≤ D.card := dominationNumber_le_of_isDominating hD_dom
    _ ≤ ∑ C : G.ConnectedComponent, ((f C).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
        Finset.card_biUnion_le
    _ = ∑ C : G.ConnectedComponent, C.toSimpleGraph.dominationNumber := by
        refine Finset.sum_congr rfl fun C _ => ?_
        rw [Finset.card_map, hf_card C]

theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R2_H2_R1.H1 := by
  intro hconn α β _ _ _ _ G H
  classical
  have _ : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk Quot.exists_rep
  have _ : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  have hG_sum : G.dominationNumber ≤
      ∑ C : G.ConnectedComponent, C.toSimpleGraph.dominationNumber :=
    dominationNumber_le_sum_components G
  have hH_sum : H.dominationNumber ≤
      ∑ K : H.ConnectedComponent, K.toSimpleGraph.dominationNumber :=
    dominationNumber_le_sum_components H
  have hpair : ∀ (C : G.ConnectedComponent) (K : H.ConnectedComponent),
      C.toSimpleGraph.dominationNumber * K.toSimpleGraph.dominationNumber ≤
        (C.toSimpleGraph □ K.toSimpleGraph).dominationNumber := by
    intro C K
    have _ : Nonempty C := C.connected_toSimpleGraph.nonempty
    have _ : Nonempty K := K.connected_toSimpleGraph.nonempty
    by_cases hC1 : C.toSimpleGraph.dominationNumber ≤ 1
    · calc C.toSimpleGraph.dominationNumber * K.toSimpleGraph.dominationNumber
          ≤ 1 * K.toSimpleGraph.dominationNumber :=
            Nat.mul_le_mul_right _ hC1
        _ = K.toSimpleGraph.dominationNumber := one_mul _
        _ ≤ (C.toSimpleGraph □ K.toSimpleGraph).dominationNumber :=
            dominationNumber_le_boxProd_right C.toSimpleGraph K.toSimpleGraph
    · by_cases hK1 : K.toSimpleGraph.dominationNumber ≤ 1
      · calc C.toSimpleGraph.dominationNumber * K.toSimpleGraph.dominationNumber
            ≤ C.toSimpleGraph.dominationNumber * 1 :=
              Nat.mul_le_mul_left _ hK1
          _ = C.toSimpleGraph.dominationNumber := mul_one _
          _ ≤ (C.toSimpleGraph □ K.toSimpleGraph).dominationNumber :=
              dominationNumber_le_boxProd_left C.toSimpleGraph K.toSimpleGraph
      · exact hconn C.toSimpleGraph K.toSimpleGraph
          C.connected_toSimpleGraph K.connected_toSimpleGraph (by omega) (by omega)
  obtain ⟨D, hD_dom, hD_card⟩ := exists_min_dominating (G □ H)
  let φ : α × β → G.ConnectedComponent × H.ConnectedComponent :=
    fun x => (G.connectedComponentMk x.1, H.connectedComponentMk x.2)
  have hcomp_le : ∀ (C : G.ConnectedComponent) (K : H.ConnectedComponent),
      (C.toSimpleGraph □ K.toSimpleGraph).dominationNumber ≤
        (D.filter (fun x => φ x = (C, K))).card := by
    intro C K
    let DCK : Finset (C × K) :=
      Finset.univ.filter (fun p : C × K => (p.1.val, p.2.val) ∈ D)
    have hDCK_dom : (C.toSimpleGraph □ K.toSimpleGraph).IsDominating (DCK : Set (C × K)) := by
      intro ⟨u, v⟩
      rcases hD_dom (u.val, v.val) with hmem | ⟨⟨a', b'⟩, hw, hadj⟩
      · left
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_coe.mp hmem⟩)
      · rw [SimpleGraph.boxProd_adj] at hadj
        rcases hadj with ⟨hGadj, hbeq⟩ | ⟨hHadj, haeq⟩
        · have ha'C : a' ∈ C := (C.mem_supp_congr_adj hGadj).mp u.prop
          let u' : C := ⟨a', ha'C⟩
          right
          refine ⟨(u', v), ?_, SimpleGraph.boxProd_adj.mpr (Or.inl ⟨hGadj, rfl⟩)⟩
          dsimp only at hbeq
          have hw' : (a', v.val) ∈ D := by rw [hbeq]; exact Finset.mem_coe.mp hw
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩)
        · have hb'K : b' ∈ K := (K.mem_supp_congr_adj hHadj).mp v.prop
          let v' : K := ⟨b', hb'K⟩
          right
          refine ⟨(u, v'), ?_, SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hHadj, rfl⟩)⟩
          dsimp only at haeq
          have hw' : (u.val, b') ∈ D := by rw [haeq]; exact Finset.mem_coe.mp hw
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩)
    let emb : C × K → α × β := fun p => (p.1.val, p.2.val)
    have hemb_inj : Function.Injective emb := by
      intro p q hpq
      have h1 : p.1.val = q.1.val := congrArg Prod.fst hpq
      have h2 : p.2.val = q.2.val := congrArg Prod.snd hpq
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    have himg_sub : DCK.image emb ⊆ D.filter (fun x => φ x = (C, K)) := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      simp only [DCK, Finset.mem_filter] at hp
      exact Finset.mem_filter.mpr ⟨hp.2, Prod.ext p.1.prop p.2.prop⟩
    calc (C.toSimpleGraph □ K.toSimpleGraph).dominationNumber
        ≤ DCK.card := dominationNumber_le_of_isDominating hDCK_dom
      _ = (DCK.image emb).card := (Finset.card_image_of_injective DCK hemb_inj).symm
      _ ≤ (D.filter (fun x => φ x = (C, K))).card := Finset.card_le_card himg_sub
  calc G.dominationNumber * H.dominationNumber
      ≤ (∑ C : G.ConnectedComponent, C.toSimpleGraph.dominationNumber) *
        (∑ K : H.ConnectedComponent, K.toSimpleGraph.dominationNumber) :=
        Nat.mul_le_mul hG_sum hH_sum
    _ = ∑ C : G.ConnectedComponent, ∑ K : H.ConnectedComponent,
        C.toSimpleGraph.dominationNumber * K.toSimpleGraph.dominationNumber := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun C _ => Finset.mul_sum _ _ _
    _ ≤ ∑ C : G.ConnectedComponent, ∑ K : H.ConnectedComponent,
        (C.toSimpleGraph □ K.toSimpleGraph).dominationNumber :=
        Finset.sum_le_sum fun C _ => Finset.sum_le_sum fun K _ => hpair C K
    _ ≤ ∑ C : G.ConnectedComponent, ∑ K : H.ConnectedComponent,
        (D.filter (fun x => φ x = (C, K))).card :=
        Finset.sum_le_sum fun C _ => Finset.sum_le_sum fun K _ => hcomp_le C K
    _ = ∑ p ∈ (Finset.univ : Finset G.ConnectedComponent) ×ˢ
          (Finset.univ : Finset H.ConnectedComponent),
        (D.filter (fun x => φ x = p)).card :=
        (Finset.sum_product' _ _ _).symm
    _ = D.card :=
        (Finset.card_eq_sum_card_fiberwise
          (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)).symm
    _ = (G □ H).dominationNumber := hD_card
