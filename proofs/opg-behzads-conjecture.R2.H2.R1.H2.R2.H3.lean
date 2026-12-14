import OMAReductions.R_opg_behzads_conjecture_R2_H2_R1_H2_R2

-- Step opg-behzads-conjecture.R2.H2.R1.H2.R2.H3: hypothesis H3 of reduction opg-behzads-conjecture.R2.H2.R1.H2.R2
-- Credit: @MatEE404
-- H3 := a total colouring with d + 2 colours of G - v extends to G when deg v <= 2 and d >= 6.
-- Proof: keep the colours of G - v. A neighbour u of v sees at most deg u <= d forbidden colours
-- (its own colour and the colours of its other edges), so the at most two edges at v can be given
-- distinct admissible colours one after the other. Then v avoids at most four colours.

open OMA.S_opg_behzads_conjecture

theorem OMA.solution : OMA.R_opg_behzads_conjecture_R2_H2_R1_H2_R2.H3 := by
  intro d hd V _ G _ hΔ v hv hcol
  obtain ⟨cv', ce', h1, h2, h3⟩ := hcol
  classical
  have hadjS : ∀ x y (hx : x ≠ v) (hy : y ≠ v), G.Adj x y →
      s((⟨x, hx⟩ : {x : V | x ≠ v}), ⟨y, hy⟩) ∈ (G.induce {x : V | x ≠ v}).edgeSet := by
    intro x y hx hy hxy
    simpa [SimpleGraph.mem_edgeSet] using hxy
  obtain ⟨bv, hbv⟩ : ∃ bv : V → Fin (d + 2), ∀ x (h : x ≠ v), bv x = cv' ⟨x, h⟩ :=
    ⟨fun x => if h : x ≠ v then cv' ⟨x, h⟩ else 0, fun x h => dif_pos h⟩
  obtain ⟨ec, hec, hecs⟩ : ∃ ec : V → V → Fin (d + 2),
      (∀ x y (hx : x ≠ v) (hy : y ≠ v) (hxy : G.Adj x y),
        ec x y = ce' ⟨_, hadjS x y hx hy hxy⟩) ∧ ∀ x y, ec x y = ec y x := by
    refine ⟨fun x y => if h : x ≠ v ∧ y ≠ v ∧ G.Adj x y then
      ce' ⟨_, hadjS x y h.1 h.2.1 h.2.2⟩ else 0,
      fun x y hx hy hxy => dif_pos ⟨hx, hy, hxy⟩, fun x y => ?_⟩
    dsimp only
    by_cases h : x ≠ v ∧ y ≠ v ∧ G.Adj x y
    · have h' : y ≠ v ∧ x ≠ v ∧ G.Adj y x := ⟨h.2.1, h.1, h.2.2.symm⟩
      rw [dif_pos h, dif_pos h']
      congr 1
      exact Subtype.ext Sym2.eq_swap
    · have h' : ¬ (y ≠ v ∧ x ≠ v ∧ G.Adj y x) := fun h' => h ⟨h'.2.1, h'.1, h'.2.2.symm⟩
      rw [dif_neg h, dif_neg h']
  let F : V → Finset (Fin (d + 2)) := fun u =>
    insert (bv u) (((G.neighborFinset u).erase v).image (ec u))
  have hFcard : ∀ u, G.Adj v u → (F u).card ≤ d := by
    intro u hu
    have hvmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hu.symm
    have hpos := Finset.card_pos.mpr ⟨v, hvmem⟩
    have e1 : (F u).card ≤ (((G.neighborFinset u).erase v).image (ec u)).card + 1 :=
      Finset.card_insert_le _ _
    have e2 := Finset.card_image_le (s := (G.neighborFinset u).erase v) (f := ec u)
    have e3 := Finset.card_erase_of_mem hvmem
    have e4 := G.card_neighborFinset_eq_degree u
    have e5 := (G.degree_le_maxDegree u).trans hΔ
    omega
  have hbvF : ∀ u, bv u ∈ F u := fun u => Finset.mem_insert_self _ _
  have hecF : ∀ u y, G.Adj u y → y ≠ v → ec u y ∈ F u := fun u y huy hy =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_erase.mpr ⟨hy, (G.mem_neighborFinset u y).mpr huy⟩))
  have avail : ∀ u, G.Adj v u → ∀ X : Finset (Fin (d + 2)), X.card ≤ 1 →
      ∃ c, c ∉ F u ∧ c ∉ X := by
    intro u hu X hX
    by_contra! hall
    have hsub : (Finset.univ : Finset (Fin (d + 2))) ⊆ F u ∪ X := by
      intro c _
      by_cases hc : c ∈ F u
      · exact Finset.mem_union_left _ hc
      · exact Finset.mem_union_right _ (hall c hc)
    have e1 := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at e1
    have e2 := Finset.card_union_le (F u) X
    have e3 := hFcard u hu
    omega
  have hmem : ∀ u, G.Adj v u ↔ u ∈ G.neighborFinset v := fun u => (G.mem_neighborFinset v u).symm
  have hN : (G.neighborFinset v).card ≤ 2 := by rw [G.card_neighborFinset_eq_degree]; exact hv
  obtain ⟨col, hcolF, hcold⟩ : ∃ col : V → Fin (d + 2), (∀ u, G.Adj v u → col u ∉ F u) ∧
      ∀ x y, G.Adj v x → G.Adj v y → x ≠ y → col x ≠ col y := by
    rcases (show (G.neighborFinset v).card = 0 ∨ (G.neighborFinset v).card = 1 ∨
        (G.neighborFinset v).card = 2 by omega) with h0 | h1' | h2'
    · rw [Finset.card_eq_zero] at h0
      refine ⟨fun _ => 0, fun u hu => ?_, fun x y hx _ _ => ?_⟩
      · rw [hmem, h0] at hu
        simp at hu
      · rw [hmem, h0] at hx
        simp at hx
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1'
      have haa : G.Adj v a := (hmem a).mpr (by rw [ha]; simp)
      obtain ⟨ca, hca, -⟩ := avail a haa ∅ (by simp)
      refine ⟨fun _ => ca, fun u hu => ?_, fun x y hx hy hxy => ?_⟩
      · rw [hmem, ha, Finset.mem_singleton] at hu
        rw [hu]
        exact hca
      · rw [hmem, ha, Finset.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hxy
    · obtain ⟨a, b, hab, hN2⟩ := Finset.card_eq_two.mp h2'
      have haa : G.Adj v a := (hmem a).mpr (by rw [hN2]; simp)
      have hbb : G.Adj v b := (hmem b).mpr (by rw [hN2]; simp)
      obtain ⟨ca, hca, -⟩ := avail a haa ∅ (by simp)
      obtain ⟨cb, hcb, hcb'⟩ := avail b hbb {ca} (by simp)
      have hne : ca ≠ cb := fun h => hcb' (by simp [h])
      refine ⟨fun u => if u = a then ca else cb, fun u hu => ?_, fun x y hx hy hxy => ?_⟩
      · rw [hmem, hN2] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with hu | hu
        · rw [hu]
          simpa using hca
        · rw [hu]
          simpa [Ne.symm hab] using hcb
      · rw [hmem, hN2] at hx hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact absurd (hx.trans hy.symm) hxy
        · rw [hx, hy]
          simpa [Ne.symm hab] using hne
        · rw [hx, hy]
          simpa [Ne.symm hab] using hne.symm
        · exact absurd (hx.trans hy.symm) hxy
  obtain ⟨c0, hc0⟩ : ∃ c0 : Fin (d + 2), ∀ u, G.Adj v u → c0 ≠ bv u ∧ c0 ≠ col u := by
    obtain ⟨c, hc⟩ : ∃ c, c ∉ (G.neighborFinset v).image bv ∪ (G.neighborFinset v).image col := by
      by_contra! hall
      have e1 := Finset.card_le_card (fun c _ => hall c :
        (Finset.univ : Finset (Fin (d + 2))) ⊆ (G.neighborFinset v).image bv ∪
          (G.neighborFinset v).image col)
      rw [Finset.card_univ, Fintype.card_fin] at e1
      have e2 := Finset.card_union_le ((G.neighborFinset v).image bv)
        ((G.neighborFinset v).image col)
      have e3 := Finset.card_image_le (s := G.neighborFinset v) (f := bv)
      have e4 := Finset.card_image_le (s := G.neighborFinset v) (f := col)
      omega
    refine ⟨c, fun u hu => ⟨fun h => hc ?_, fun h => hc ?_⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, (hmem u).mp hu, h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, (hmem u).mp hu, h.symm⟩)
  obtain ⟨E2, hE2s, hE2v, hE2v', hE2n⟩ : ∃ E2 : V → V → Fin (d + 2), (∀ x y, E2 x y = E2 y x) ∧
      (∀ y, E2 v y = col y) ∧ (∀ x, x ≠ v → E2 x v = col x) ∧
      (∀ x y, x ≠ v → y ≠ v → E2 x y = ec x y) := by
    refine ⟨fun x y => if x = v then col y else if y = v then col x else ec x y,
      fun x y => ?_, fun y => by simp, fun x hx => by simp [hx], fun x y hx hy => by simp [hx, hy]⟩
    by_cases hx : x = v <;> by_cases hy : y = v
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy, hecs x y]
  obtain ⟨cv, hcvv, hcvn⟩ : ∃ cv : V → Fin (d + 2), cv v = c0 ∧ ∀ x, x ≠ v → cv x = bv x :=
    ⟨fun x => if x = v then c0 else bv x, by simp, fun x hx => by simp [hx]⟩
  have V1 : ∀ x y, G.Adj x y → cv x ≠ cv y := by
    intro x y hxy
    by_cases hx : x = v
    · rw [hx] at hxy ⊢
      rw [hcvv, hcvn y hxy.ne.symm]
      exact (hc0 y hxy).1
    · by_cases hy : y = v
      · rw [hy] at hxy ⊢
        rw [hcvv, hcvn x hx]
        exact fun h => (hc0 x hxy.symm).1 h.symm
      · rw [hcvn x hx, hcvn y hy, hbv x hx, hbv y hy]
        exact h1 ⟨x, hx⟩ ⟨y, hy⟩ hxy
  have E1 : ∀ w x y, G.Adj w x → G.Adj w y → x ≠ y → E2 w x ≠ E2 w y := by
    intro w x y hwx hwy hxy
    by_cases hw : w = v
    · rw [hw] at hwx hwy ⊢
      rw [hE2v, hE2v]
      exact hcold x y hwx hwy hxy
    · by_cases hx : x = v
      · have hy : y ≠ v := fun h => hxy (hx.trans h.symm)
        rw [hx] at hwx ⊢
        rw [hE2v' w hw, hE2n w y hw hy]
        intro h
        apply hcolF w hwx.symm
        rw [h]
        exact hecF w y hwy hy
      · by_cases hy : y = v
        · rw [hy] at hwy ⊢
          rw [hE2v' w hw, hE2n w x hw hx]
          intro h
          apply hcolF w hwy.symm
          rw [← h]
          exact hecF w x hwx hx
        · rw [hE2n w x hw hx, hE2n w y hw hy, hec w x hw hx hwx, hec w y hw hy hwy]
          apply h2
          · intro heq
            have h' := congrArg Subtype.val heq
            simp only at h'
            rw [Sym2.congr_right] at h'
            exact hxy (congrArg Subtype.val h')
          · exact ⟨⟨w, hw⟩, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  have I1 : ∀ x y, G.Adj x y → E2 x y ≠ cv x := by
    intro x y hxy
    by_cases hx : x = v
    · rw [hx] at hxy ⊢
      rw [hE2v, hcvv]
      exact fun h => (hc0 y hxy).2 h.symm
    · by_cases hy : y = v
      · rw [hy] at hxy ⊢
        rw [hE2v' x hx, hcvn x hx]
        intro h
        apply hcolF x hxy.symm
        rw [h]
        exact hbvF x
      · rw [hE2n x y hx hy, hcvn x hx, hec x y hx hy hxy, hbv x hx]
        exact h3 _ ⟨x, hx⟩ (Sym2.mem_mk_left _ _)
  refine ⟨cv, fun e => Sym2.lift ⟨E2, hE2s⟩ e.1, V1, ?_, ?_⟩
  · rintro e f hef ⟨w, hwe, hwf⟩
    obtain ⟨x, hx⟩ := Sym2.mem_iff_exists.mp hwe
    obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hwf
    have hwx : G.Adj w x := by
      have h := e.2
      rw [hx] at h
      exact (G.mem_edgeSet).mp h
    have hwy : G.Adj w y := by
      have h := f.2
      rw [hy] at h
      exact (G.mem_edgeSet).mp h
    have hxy : x ≠ y := by
      intro h
      apply hef
      apply Subtype.ext
      rw [hx, hy, h]
    show Sym2.lift ⟨E2, hE2s⟩ e.1 ≠ Sym2.lift ⟨E2, hE2s⟩ f.1
    rw [hx, hy, Sym2.lift_mk, Sym2.lift_mk]
    exact E1 w x y hwx hwy hxy
  · intro e x hxe
    obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hxe
    have hxy : G.Adj x y := by
      have h := e.2
      rw [hy] at h
      exact (G.mem_edgeSet).mp h
    show Sym2.lift ⟨E2, hE2s⟩ e.1 ≠ cv x
    rw [hy, Sym2.lift_mk]
    exact I1 x y hxy
