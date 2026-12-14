import OMAReductions.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R1
import Mathlib

open OMA.S_opg_list_colorings_of_edge_critical_graphs

theorem OMA.solution : OMA.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R1.H1 := by
  intro V _ _ G _ hdeg hnot hcrit L hsize hlt hcard hocc
  classical
  -- Step 1: Prove G.maxDegree = 2
  have hΔ : G.maxDegree = 2 := by
    have hpos : (Finset.univ.biUnion (fun e : G.edgeSet => L e.val)).Nonempty := by
      rw [← Finset.card_pos, hcard]
      omega
    obtain ⟨a, ha⟩ := hpos
    obtain ⟨u, v, w, huv, huw, hvw, -, -⟩ := hocc a ha
    have hv : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).2 huv
    have hw : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).2 huw
    have h2 : 2 ≤ (G.neighborFinset u).card := by
      have hsub : ({v, w} : Finset V) ⊆ G.neighborFinset u := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hc : ({v, w} : Finset V).card = 2 := Finset.card_pair hvw
      linarith [Finset.card_le_card hsub]
    have hdeg_u : 2 ≤ G.degree u := by
      rwa [← G.card_neighborFinset_eq_degree]
    have hle : G.degree u ≤ G.maxDegree := G.degree_le_maxDegree u
    omega
  rw [hΔ] at hnot hcrit hsize hcard
  -- Step 2: Conflict relation on W := G.edgeSet
  let Conf : G.edgeSet → G.edgeSet → Prop := fun e f =>
    e ≠ f ∧ ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ e.val = s(u, v) ∧ f.val = s(u, w)
  have hConf_symm : ∀ {e f : G.edgeSet}, Conf e f → Conf f e := by
    rintro e f ⟨hne, u, v, w, huv, huw, he, hf⟩
    exact ⟨hne.symm, u, w, v, huw, huv, hf, he⟩
  have hConf_irrefl : ∀ e : G.edgeSet, ¬ Conf e e := fun e h => h.1 rfl
  -- Helper: proper coloring of W lifts to EdgeColorable G 2 / IsProperEdgeColoring G
  have lift_fin2 : ∀ c : G.edgeSet → Fin 2,
      (∀ e f : G.edgeSet, Conf e f → c e ≠ c f) → EdgeColorable G 2 := by
    intro c hc
    refine ⟨fun s => if hs : s ∈ G.edgeSet then c ⟨s, hs⟩ else 0, ?_⟩
    intro u v w huv huw hvw
    have he1 : s(u, v) ∈ G.edgeSet := huv
    have he2 : s(u, w) ∈ G.edgeSet := huw
    have hne : (⟨s(u, v), he1⟩ : G.edgeSet) ≠ ⟨s(u, w), he2⟩ := by
      intro h
      have hval : s(u, v) = s(u, w) := congrArg Subtype.val h
      rw [Sym2.eq_iff] at hval
      rcases hval with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact hvw h1
      · exact G.ne_of_adj huv h2.symm
    have hconf : Conf ⟨s(u, v), he1⟩ ⟨s(u, w), he2⟩ :=
      ⟨hne, u, v, w, huv, huw, rfl, rfl⟩
    simpa [he1, he2] using hc _ _ hconf
  -- Helper: deleteEdges {e₀.val} coloring respects Conf away from e₀
  have del_conf : ∀ (e₀ : G.edgeSet) (c : Sym2 V → Fin 2),
      IsProperEdgeColoring (G.deleteEdges {e₀.val}) c →
      ∀ e f : G.edgeSet, e ≠ e₀ → f ≠ e₀ → Conf e f → c e.val ≠ c f.val := by
    intro e₀ c hc e f he₀ hf₀ ⟨hne, u, v, w, huv, huw, he, hf⟩
    have hvw : v ≠ w := by
      rintro rfl
      apply hne
      apply Subtype.ext
      rw [he, hf]
    have he_ne : s(u, v) ≠ e₀.val := fun h => he₀ (Subtype.ext (he.trans h))
    have hf_ne : s(u, w) ≠ e₀.val := fun h => hf₀ (Subtype.ext (hf.trans h))
    have huv' : (G.deleteEdges {e₀.val}).Adj u v := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨huv, by simpa using he_ne⟩
    have huw' : (G.deleteEdges {e₀.val}).Adj u w := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨huw, by simpa using hf_ne⟩
    have := hc u v w huv' huw' hvw
    rwa [← he, ← hf] at this
  -- Step 3: Max conflict degree ≤ 2
  have hdeg_conf : ∀ e : G.edgeSet, (Finset.univ.filter (Conf e)).card ≤ 2 := by
    intro e
    have he_mem : e.val ∈ G.edgeSet := e.prop
    obtain ⟨a, b, hab, he_eq⟩ : ∃ a b : V, G.Adj a b ∧ e.val = s(a, b) := by
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ x y => exact ⟨x, y, hs, rfl⟩
    let A : Finset (Sym2 V) := ((G.neighborFinset a).erase b).image (fun w => s(a, w))
    let B : Finset (Sym2 V) := ((G.neighborFinset b).erase a).image (fun w => s(b, w))
    have hA_card : A.card ≤ 1 := by
      have hb : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).2 hab
      have h1 : ((G.neighborFinset a).erase b).card = (G.neighborFinset a).card - 1 :=
        Finset.card_erase_of_mem hb
      have h2 : (G.neighborFinset a).card ≤ 2 := by
        rw [G.card_neighborFinset_eq_degree]
        exact (G.degree_le_maxDegree a).trans_eq hΔ
      calc A.card ≤ ((G.neighborFinset a).erase b).card := Finset.card_image_le
        _ ≤ 1 := by omega
    have hB_card : B.card ≤ 1 := by
      have ha : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).2 hab.symm
      have h1 : ((G.neighborFinset b).erase a).card = (G.neighborFinset b).card - 1 :=
        Finset.card_erase_of_mem ha
      have h2 : (G.neighborFinset b).card ≤ 2 := by
        rw [G.card_neighborFinset_eq_degree]
        exact (G.degree_le_maxDegree b).trans_eq hΔ
      calc B.card ≤ ((G.neighborFinset b).erase a).card := Finset.card_image_le
        _ ≤ 1 := by omega
    have hsub : (Finset.univ.filter (Conf e)).image Subtype.val ⊆ A ∪ B := by
      intro s hs
      rw [Finset.mem_image] at hs
      rcases hs with ⟨f, hf, rfl⟩
      rw [Finset.mem_filter] at hf
      rcases hf.2 with ⟨hne, u, v, w, huv, huw, he', hf'⟩
      have heq : s(a, b) = s(u, v) := he_eq.symm.trans he'
      rw [Sym2.eq_iff] at heq
      rw [Finset.mem_union]
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left
        rw [Finset.mem_image]
        refine ⟨w, Finset.mem_erase.2 ⟨?_, (G.mem_neighborFinset a w).2 huw⟩, hf'.symm⟩
        intro hwb
        apply hne
        apply Subtype.ext
        rw [he_eq, hf', hwb]
      · right
        rw [Finset.mem_image]
        refine ⟨w, Finset.mem_erase.2 ⟨?_, (G.mem_neighborFinset b w).2 huw⟩, hf'.symm⟩
        intro hwa
        apply hne
        apply Subtype.ext
        rw [he_eq, hf', hwa, Sym2.eq_swap]
    have hinj : ((Finset.univ.filter (Conf e)).image Subtype.val).card =
        (Finset.univ.filter (Conf e)).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    calc (Finset.univ.filter (Conf e)).card
        = ((Finset.univ.filter (Conf e)).image Subtype.val).card := hinj.symm
      _ ≤ (A ∪ B).card := Finset.card_le_card hsub
      _ ≤ A.card + B.card := Finset.card_union_le A B
      _ ≤ 1 + 1 := Nat.add_le_add hA_card hB_card
      _ = 2 := rfl
  -- Step 4: W has no proper nonempty clopen subset
  have hclopen_W : ∀ T : Finset G.edgeSet, T.Nonempty → T ≠ Finset.univ →
      ∃ x ∈ T, ∃ y ∉ T, Conf x y := by
    intro T hTne hTuniv
    by_contra hno
    push Not at hno
    obtain ⟨e₁, he₁⟩ := hTne
    have hnotuniv : ∃ e₂ : G.edgeSet, e₂ ∉ T := by
      by_contra h
      push Not at h
      exact hTuniv (Finset.eq_univ_iff_forall.2 h)
    obtain ⟨e₂, he₂⟩ := hnotuniv
    obtain ⟨c₁, hc₁⟩ := hcrit e₂.val e₂.prop
    obtain ⟨c₂, hc₂⟩ := hcrit e₁.val e₁.prop
    apply hnot
    refine lift_fin2 (fun w => if w ∈ T then c₁ w.val else c₂ w.val) ?_
    intro x y hxy
    by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
    · simp only [hx, hy, ↓reduceIte]
      exact del_conf e₂ c₁ hc₁ x y (fun h => he₂ (h ▸ hx)) (fun h => he₂ (h ▸ hy)) hxy
    · exact absurd hxy (hno x hx y hy)
    · exact absurd (hConf_symm hxy) (hno y hy x hx)
    · simp only [hx, hy, ↓reduceIte]
      exact del_conf e₁ c₂ hc₂ x y (fun h => hx (h ▸ he₁)) (fun h => hy (h ▸ he₁)) hxy
  -- Step 5: ∃ e₀ f₀, Conf e₀ f₀ ∧ L e₀.val ≠ L f₀.val
  have hdiff : ∃ e₀ f₀ : G.edgeSet, Conf e₀ f₀ ∧ L e₀.val ≠ L f₀.val := by
    by_contra hno
    push Not at hno
    have hEne : G.edgeFinset.Nonempty := by
      rw [← Finset.card_pos]
      omega
    obtain ⟨e₀_val, he₀_mem⟩ := hEne
    let e₀ : G.edgeSet := ⟨e₀_val, (G.mem_edgeFinset).1 he₀_mem⟩
    let T : Finset G.edgeSet := Finset.univ.filter (fun w => L w.val = L e₀.val)
    have he₀_T : e₀ ∈ T := by simp [T]
    have hTuniv : T = Finset.univ := by
      by_contra hne
      obtain ⟨x, hx, y, hy, hxy⟩ := hclopen_W T ⟨e₀, he₀_T⟩ hne
      have hx_eq : L x.val = L e₀.val := (Finset.mem_filter.1 hx).2
      have hxy_eq : L x.val = L y.val := hno x y hxy
      exact hy (Finset.mem_filter.2 ⟨Finset.mem_univ y, hxy_eq.symm.trans hx_eq⟩)
    have hconst : ∀ w : G.edgeSet, L w.val = L e₀.val := fun w => by
      have hwT : w ∈ T := hTuniv ▸ Finset.mem_univ w
      exact (Finset.mem_filter.1 hwT).2
    have hsub : Finset.univ.biUnion (fun e : G.edgeSet => L e.val) ⊆ L e₀.val := by
      intro a ha
      rw [Finset.mem_biUnion] at ha
      rcases ha with ⟨w, _, haw⟩
      rwa [hconst w] at haw
    have hle : (Finset.univ.biUnion (fun e : G.edgeSet => L e.val)).card ≤ (L e₀.val).card :=
      Finset.card_le_card hsub
    have hLcard : (L e₀.val).card = 2 := hsize e₀.val e₀.prop
    omega
  obtain ⟨e₀, f₀, hConf₀, hLdiff₀⟩ := hdiff
  let S : Finset G.edgeSet := Finset.univ.erase e₀
  have hf₀_ne : f₀ ≠ e₀ := hConf₀.1.symm
  have hf₀_S : f₀ ∈ S := Finset.mem_erase.2 ⟨hf₀_ne, Finset.mem_univ f₀⟩
  -- Step 6: S has no nonempty clopen subset T ⊆ S with f₀ ∉ T
  have hclopen_S : ∀ T : Finset G.edgeSet, T ⊆ S → T.Nonempty → f₀ ∉ T →
      ∃ x ∈ T, ∃ y ∈ S \ T, Conf x y := by
    intro T hTS hTne hf₀T
    by_contra hno
    push Not at hno
    have hTuniv : T ≠ Finset.univ := by
      intro h
      have : e₀ ∈ T := h ▸ Finset.mem_univ e₀
      exact (Finset.mem_erase.1 (hTS this)).1 rfl
    obtain ⟨x₀, hx₀, z, hz, hx₀z⟩ := hclopen_W T hTne hTuniv
    have hz_eq : z = e₀ := by
      by_contra hze
      have hzS : z ∈ S \ T := Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hze, Finset.mem_univ z⟩, hz⟩
      exact hno x₀ hx₀ z hzS hx₀z
    rw [hz_eq] at hx₀z
    have hx₀_ne_f₀ : x₀ ≠ f₀ := fun h => hf₀T (h ▸ hx₀)
    have hx₀_ne_e₀ : x₀ ≠ e₀ := (Finset.mem_erase.1 (hTS hx₀)).1
    have hConf_e₀x₀ : Conf e₀ x₀ := hConf_symm hx₀z
    have hN_e₀ : ∀ w : G.edgeSet, Conf e₀ w → w = f₀ ∨ w = x₀ := by
      intro w hw
      by_contra hboth
      push Not at hboth
      have hsub3 : ({w, f₀, x₀} : Finset G.edgeSet) ⊆ Finset.univ.filter (Conf e₀) := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hConf₀⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hConf_e₀x₀⟩
      have hcard3 : ({w, f₀, x₀} : Finset G.edgeSet).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hx₀_ne_f₀.symm]
        simp [hboth.1, hboth.2]
      have := Finset.card_le_card hsub3
      have := hdeg_conf e₀
      omega
    obtain ⟨c₁, hc₁⟩ := hcrit f₀.val f₀.prop
    obtain ⟨c₂_raw, hc₂_raw⟩ := hcrit x₀.val x₀.prop
    let c₂ : Sym2 V → Fin 2 :=
      if c₁ e₀.val = c₂_raw e₀.val then c₂_raw else fun s => 1 - c₂_raw s
    have hc₂ : IsProperEdgeColoring (G.deleteEdges {x₀.val}) c₂ := by
      by_cases h : c₁ e₀.val = c₂_raw e₀.val
      · simpa [c₂, h] using hc₂_raw
      · intro u v w huv huw hvw
        simp only [c₂, h, ↓reduceIte]
        have hne := hc₂_raw u v w huv huw hvw
        intro heq
        apply hne
        omega
    have hc_agree : c₁ e₀.val = c₂ e₀.val := by
      by_cases h : c₁ e₀.val = c₂_raw e₀.val
      · simp [c₂, h]
      · simp only [c₂, h, ↓reduceIte]
        have hfin : ∀ a b : Fin 2, a ≠ b → 1 - b = a := by decide
        exact (hfin _ _ h).symm
    apply hnot
    refine lift_fin2 (fun w => if w ∈ T ∨ w = e₀ then c₁ w.val else c₂ w.val) ?_
    intro u v huv
    by_cases hu : u ∈ T ∨ u = e₀ <;> by_cases hv : v ∈ T ∨ v = e₀
    · simp only [hu, hv, ↓reduceIte]
      have hu_ne : u ≠ f₀ := by
        rcases hu with huT | rfl
        · exact fun h => hf₀T (h ▸ huT)
        · exact hf₀_ne.symm
      have hv_ne : v ≠ f₀ := by
        rcases hv with hvT | rfl
        · exact fun h => hf₀T (h ▸ hvT)
        · exact hf₀_ne.symm
      exact del_conf f₀ c₁ hc₁ u v hu_ne hv_ne huv
    · simp only [hu, hv, ↓reduceIte]
      have hv_ne_e₀ : v ≠ e₀ := fun h => hv (Or.inr h)
      have hv_not_T : v ∉ T := fun h => hv (Or.inl h)
      rcases hu with huT | rfl
      · have hvS : v ∈ S \ T := Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hv_ne_e₀, Finset.mem_univ v⟩, hv_not_T⟩
        exact absurd huv (hno u huT v hvS)
      · have hv_fx : v = f₀ ∨ v = x₀ := hN_e₀ v huv
        have hv_eq_f₀ : v = f₀ := by
          rcases hv_fx with rfl | rfl
          · rfl
          · exact absurd hx₀ hv_not_T
        rw [hv_eq_f₀, hc_agree]
        exact del_conf x₀ c₂ hc₂ u f₀ hx₀_ne_e₀.symm hx₀_ne_f₀.symm hConf₀
    · simp only [hu, hv, ↓reduceIte]
      have hu_ne_e₀ : u ≠ e₀ := fun h => hu (Or.inr h)
      have hu_not_T : u ∉ T := fun h => hu (Or.inl h)
      rcases hv with hvT | rfl
      · have huS : u ∈ S \ T := Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hu_ne_e₀, Finset.mem_univ u⟩, hu_not_T⟩
        exact absurd (hConf_symm huv) (hno v hvT u huS)
      · have hu_fx : u = f₀ ∨ u = x₀ := hN_e₀ u (hConf_symm huv)
        have hu_eq_f₀ : u = f₀ := by
          rcases hu_fx with rfl | rfl
          · rfl
          · exact absurd hx₀ hu_not_T
        rw [hu_eq_f₀, hc_agree]
        exact del_conf x₀ c₂ hc₂ f₀ v hx₀_ne_f₀.symm hx₀_ne_e₀.symm (hConf_symm hConf₀)
    · simp only [hu, hv, ↓reduceIte]
      have hu_ne : u ≠ x₀ := fun h => hu (Or.inl (h ▸ hx₀))
      have hv_ne : v ≠ x₀ := fun h => hv (Or.inl (h ▸ hx₀))
      exact del_conf x₀ c₂ hc₂ u v hu_ne hv_ne huv
  -- Step 7: Pick c₀ ∈ L e₀.val \ L f₀.val, define L' on S, and color by strong induction
  have hc₀_ex : (L e₀.val \ L f₀.val).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    have hcard_le : (L f₀.val).card ≤ (L e₀.val).card := by
      rw [hsize f₀.val f₀.prop, hsize e₀.val e₀.prop]
    exact hLdiff₀ (Finset.eq_of_subset_of_card_le h hcard_le)
  obtain ⟨c₀, hc₀⟩ := hc₀_ex
  have hc₀_e₀ : c₀ ∈ L e₀.val := (Finset.mem_sdiff.1 hc₀).1
  have hc₀_f₀ : c₀ ∉ L f₀.val := (Finset.mem_sdiff.1 hc₀).2
  let L' : G.edgeSet → Finset ℕ := fun w =>
    if Conf e₀ w then (L w.val).erase c₀ else L w.val
  have hL'_sub : ∀ w, L' w ⊆ L w.val := by
    intro w
    by_cases h : Conf e₀ w
    · simp [L', h, Finset.erase_subset]
    · simp [L', h]
  have hL'_card_ge1 : ∀ w, 1 ≤ (L' w).card := by
    intro w
    have hw : (L w.val).card = 2 := hsize w.val w.prop
    by_cases h : Conf e₀ w
    · simp only [L', h, ↓reduceIte]
      have := Finset.pred_card_le_card_erase (s := L w.val) (a := c₀)
      omega
    · simp [L', h, hw]
  have hL'_f₀ : (L' f₀).card = 2 := by
    simp only [L', hConf₀, ↓reduceIte, Finset.erase_eq_of_notMem hc₀_f₀]
    exact hsize f₀.val f₀.prop
  have hL'_not_c₀ : ∀ w, Conf e₀ w → c₀ ∉ L' w := by
    intro w hw
    simp [L', hw]
  -- Strong induction on n = A.card for A ⊆ S
  have hInd : ∀ n : ℕ, ∀ A : Finset G.edgeSet, A.card = n → A ⊆ S →
      ∃ c : G.edgeSet → ℕ, (∀ w ∈ A, c w ∈ L' w) ∧
        ∀ u ∈ A, ∀ v ∈ A, Conf u v → c u ≠ c v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A hAn hAS
      by_cases hAne : A.Nonempty
      · -- Choose r ∈ A with (N(r) ∩ A.erase r).card < (L' r).card
        have hr_ex : ∃ r ∈ A, (Finset.univ.filter (Conf r) ∩ A.erase r).card < (L' r).card := by
          by_cases hf₀A : f₀ ∈ A
          · refine ⟨f₀, hf₀A, ?_⟩
            have he₀_not : e₀ ∉ A.erase f₀ := fun h =>
              (Finset.mem_erase.1 (hAS (Finset.mem_of_mem_erase h))).1 rfl
            have hsub_erase : Finset.univ.filter (Conf f₀) ∩ A.erase f₀ ⊆
                (Finset.univ.filter (Conf f₀)).erase e₀ := by
              intro w hw
              rw [Finset.mem_inter] at hw
              exact Finset.mem_erase.2 ⟨fun h => he₀_not (h ▸ hw.2), hw.1⟩
            have he₀_mem_N : e₀ ∈ Finset.univ.filter (Conf f₀) :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hConf_symm hConf₀⟩
            have h1 : ((Finset.univ.filter (Conf f₀)).erase e₀).card =
                (Finset.univ.filter (Conf f₀)).card - 1 :=
              Finset.card_erase_of_mem he₀_mem_N
            have h2 : (Finset.univ.filter (Conf f₀)).card ≤ 2 := hdeg_conf f₀
            have h3 : (Finset.univ.filter (Conf f₀) ∩ A.erase f₀).card ≤ 1 := by
              have := Finset.card_le_card hsub_erase
              omega
            omega
          · obtain ⟨r, hrA, y, hySA, hry⟩ := hclopen_S A hAS hAne hf₀A
            refine ⟨r, hrA, ?_⟩
            have hy_not_A : y ∉ A := (Finset.mem_sdiff.1 hySA).2
            have hy_not_erase : y ∉ A.erase r := fun h => hy_not_A (Finset.mem_of_mem_erase h)
            have hy_mem_N : y ∈ Finset.univ.filter (Conf r) :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hry⟩
            by_cases hcr : Conf e₀ r
            · have hy_ne_e₀ : y ≠ e₀ := (Finset.mem_erase.1 (Finset.mem_sdiff.1 hySA).1).1
              have he₀_not_A : e₀ ∉ A := fun h => (Finset.mem_erase.1 (hAS h)).1 rfl
              have he₀_not_erase : e₀ ∉ A.erase r := fun h => he₀_not_A (Finset.mem_of_mem_erase h)
              have he₀_mem_N : e₀ ∈ Finset.univ.filter (Conf r) :=
                Finset.mem_filter.2 ⟨Finset.mem_univ _, hConf_symm hcr⟩
              have hsub_erase : Finset.univ.filter (Conf r) ∩ A.erase r ⊆
                  ((Finset.univ.filter (Conf r)).erase e₀).erase y := by
                intro w hw
                rw [Finset.mem_inter] at hw
                exact Finset.mem_erase.2 ⟨fun h => hy_not_erase (h ▸ hw.2),
                  Finset.mem_erase.2 ⟨fun h => he₀_not_erase (h ▸ hw.2), hw.1⟩⟩
              have hy_in_er : y ∈ (Finset.univ.filter (Conf r)).erase e₀ :=
                Finset.mem_erase.2 ⟨hy_ne_e₀, hy_mem_N⟩
              have h1 : (((Finset.univ.filter (Conf r)).erase e₀).erase y).card =
                  ((Finset.univ.filter (Conf r)).erase e₀).card - 1 :=
                Finset.card_erase_of_mem hy_in_er
              have h2 : ((Finset.univ.filter (Conf r)).erase e₀).card =
                  (Finset.univ.filter (Conf r)).card - 1 :=
                Finset.card_erase_of_mem he₀_mem_N
              have h3 : (Finset.univ.filter (Conf r)).card ≤ 2 := hdeg_conf r
              have h4 : (Finset.univ.filter (Conf r) ∩ A.erase r).card = 0 := by
                have := Finset.card_le_card hsub_erase
                omega
              have := hL'_card_ge1 r
              omega
            · have hsub_erase : Finset.univ.filter (Conf r) ∩ A.erase r ⊆
                  (Finset.univ.filter (Conf r)).erase y := by
                intro w hw
                rw [Finset.mem_inter] at hw
                exact Finset.mem_erase.2 ⟨fun h => hy_not_erase (h ▸ hw.2), hw.1⟩
              have h1 : ((Finset.univ.filter (Conf r)).erase y).card =
                  (Finset.univ.filter (Conf r)).card - 1 :=
                Finset.card_erase_of_mem hy_mem_N
              have h2 : (Finset.univ.filter (Conf r)).card ≤ 2 := hdeg_conf r
              have h3 : (Finset.univ.filter (Conf r) ∩ A.erase r).card ≤ 1 := by
                have := Finset.card_le_card hsub_erase
                omega
              have hL'r : (L' r).card = 2 := by
                simp only [L', hcr, ↓reduceIte]
                exact hsize r.val r.prop
              omega
        obtain ⟨r, hrA, hr_lt⟩ := hr_ex
        let A' := A.erase r
        have hA'card : A'.card < n := by
          rw [← hAn]
          exact Finset.card_erase_lt_of_mem hrA
        have hA'S : A' ⊆ S := (Finset.erase_subset r A).trans hAS
        obtain ⟨c', hc'L, hc'P⟩ := ih A'.card hA'card A' rfl hA'S
        let forb : Finset ℕ := (Finset.univ.filter (Conf r) ∩ A').image c'
        have hforb_lt : forb.card < (L' r).card := by
          calc forb.card ≤ (Finset.univ.filter (Conf r) ∩ A').card := Finset.card_image_le
            _ < (L' r).card := hr_lt
        have hcol_ex : (L' r \ forb).Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
          have := Finset.card_le_card h
          omega
        obtain ⟨cr, hcr⟩ := hcol_ex
        have hcrL : cr ∈ L' r := (Finset.mem_sdiff.1 hcr).1
        have hcr_not : cr ∉ forb := (Finset.mem_sdiff.1 hcr).2
        refine ⟨fun w => if w = r then cr else c' w, ?_, ?_⟩
        · intro w hw
          by_cases hwr : w = r
          · simp [hwr, hcrL]
          · simp [hwr, hc'L w (Finset.mem_erase.2 ⟨hwr, hw⟩)]
        · intro u hu v hv huv
          by_cases hur : u = r <;> by_cases hvr : v = r
          · rw [hur, hvr] at huv
            exact absurd huv (hConf_irrefl r)
          · subst hur
            simp only [↓reduceIte, hvr]
            intro heq
            apply hcr_not
            rw [Finset.mem_image]
            refine ⟨v, Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, huv⟩,
              Finset.mem_erase.2 ⟨hvr, hv⟩⟩, heq.symm⟩
          · subst hvr
            simp only [hur, ↓reduceIte]
            intro heq
            apply hcr_not
            rw [Finset.mem_image]
            refine ⟨u, Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hConf_symm huv⟩,
              Finset.mem_erase.2 ⟨hur, hu⟩⟩, heq⟩
          · simp only [hur, hvr, ↓reduceIte]
            exact hc'P u (Finset.mem_erase.2 ⟨hur, hu⟩) v (Finset.mem_erase.2 ⟨hvr, hv⟩) huv
      · rw [Finset.not_nonempty_iff_eq_empty] at hAne
        subst hAne
        exact ⟨fun _ => 0, by simp, by simp⟩
  -- Step 8: Apply hInd to S and extend to e₀
  obtain ⟨cS, hcSL, hcSP⟩ := hInd S.card S rfl (Finset.Subset.refl S)
  let cW : G.edgeSet → ℕ := fun w => if w = e₀ then c₀ else cS w
  have hcWL : ∀ w : G.edgeSet, cW w ∈ L w.val := by
    intro w
    by_cases hw : w = e₀
    · simp [cW, hw, hc₀_e₀]
    · have hwS : w ∈ S := Finset.mem_erase.2 ⟨hw, Finset.mem_univ w⟩
      simp only [cW, hw, ↓reduceIte]
      exact hL'_sub w (hcSL w hwS)
  have hcWP : ∀ u v : G.edgeSet, Conf u v → cW u ≠ cW v := by
    intro u v huv
    by_cases hu : u = e₀ <;> by_cases hv : v = e₀
    · rw [hu, hv] at huv
      exact absurd huv (hConf_irrefl e₀)
    · subst hu
      have hvS : v ∈ S := Finset.mem_erase.2 ⟨hv, Finset.mem_univ v⟩
      simp only [cW, ↓reduceIte, hv]
      intro heq
      exact hL'_not_c₀ v huv (heq ▸ hcSL v hvS)
    · subst hv
      have huS : u ∈ S := Finset.mem_erase.2 ⟨hu, Finset.mem_univ u⟩
      simp only [cW, hu, ↓reduceIte]
      intro heq
      exact hL'_not_c₀ u (hConf_symm huv) (heq.symm ▸ hcSL u huS)
    · have huS : u ∈ S := Finset.mem_erase.2 ⟨hu, Finset.mem_univ u⟩
      have hvS : v ∈ S := Finset.mem_erase.2 ⟨hv, Finset.mem_univ v⟩
      simp only [cW, hu, hv, ↓reduceIte]
      exact hcSP u huS v hvS huv
  refine ⟨fun s => if hs : s ∈ G.edgeSet then cW ⟨s, hs⟩ else 0, ?_, ?_⟩
  · intro u v w huv huw hvw
    have he1 : s(u, v) ∈ G.edgeSet := huv
    have he2 : s(u, w) ∈ G.edgeSet := huw
    have hne : (⟨s(u, v), he1⟩ : G.edgeSet) ≠ ⟨s(u, w), he2⟩ := by
      intro h
      have hval : s(u, v) = s(u, w) := congrArg Subtype.val h
      rw [Sym2.eq_iff] at hval
      rcases hval with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact hvw h1
      · exact G.ne_of_adj huv h2.symm
    simpa [he1, he2] using hcWP _ _ ⟨hne, u, v, w, huv, huw, rfl, rfl⟩
  · intro e he
    simpa [he] using hcWL ⟨e, he⟩
