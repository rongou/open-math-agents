import OMAReductions.R_opg_strong_edge_colouring_conjecture_R1_H2_R1
import Mathlib

open OMA.S_opg_strong_edge_colouring_conjecture

section Helpers

open Classical in
private def strongConflict {V : Type} (G : SimpleGraph V) (e f : G.edgeSet) : Prop :=
  e ≠ f ∧ ∃ x ∈ (e : Sym2 V), ∃ y ∈ (f : Sym2 V), x = y ∨ G.Adj x y

private lemma strongConflict_symm {V : Type} (G : SimpleGraph V) {e f : G.edgeSet}
    (h : strongConflict G e f) : strongConflict G f e := by
  refine ⟨h.1.symm, ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := h.2
  refine ⟨y, hy, x, hx, ?_⟩
  rcases hxy with rfl | hadj
  · exact Or.inl rfl
  · exact Or.inr hadj.symm

open Classical in
private lemma conflict_card_le_of_oriented {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (side : V → Bool) (hbip : ∀ u v : V, G.Adj u v → side u ≠ side v)
    (hdeg : ∀ v : V, side v = false → G.degree v ≤ 2)
    (hΔ : 4 ≤ G.maxDegree)
    (e : G.edgeSet) (l s₀ : V) (hadj : G.Adj l s₀)
    (hl : side l = false) (hs₀ : side s₀ = true) (he : (e : Sym2 V) = s(l, s₀)) :
    (Finset.univ.filter (strongConflict G e)).card ≤ 3 * G.maxDegree - 2 := by
  let S1 : Finset G.edgeSet :=
    ((G.neighborFinset l).erase s₀).attach.image
      (fun w => ⟨s(l, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase w.2))⟩)
  let S2 : Finset G.edgeSet :=
    ((G.neighborFinset s₀).erase l).attach.image
      (fun w => ⟨s(s₀, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase w.2))⟩)
  let S3 : Finset G.edgeSet :=
    ((G.neighborFinset l).erase s₀).attach.biUnion (fun y =>
      ((G.neighborFinset y.1).erase l).attach.image
        (fun z => ⟨s(y.1, z.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase z.2))⟩))
  let S4 : Finset G.edgeSet :=
    ((G.neighborFinset s₀).erase l).attach.biUnion (fun y =>
      ((G.neighborFinset y.1).erase s₀).attach.image
        (fun z => ⟨s(y.1, z.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase z.2))⟩))
  have hsub : Finset.univ.filter (strongConflict G e) ⊆ S1 ∪ S2 ∪ S3 ∪ S4 := by
    intro f hf
    rw [Finset.mem_filter] at hf
    obtain ⟨hef, x, hx, y, hy, hxy⟩ := hf.2
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hy
    have hyz : G.Adj y z := by
      have hf2 := f.2
      rw [hz] at hf2
      exact hf2
    have hmem_of_l : l ∈ (f : Sym2 V) → f ∈ S1 := by
      intro hl_f
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hl_f
      have hlw : G.Adj l w := by
        have hf2 := f.2
        rw [hw] at hf2
        exact hf2
      have hws : w ≠ s₀ := by
        intro h
        subst h
        exact hef (Subtype.ext (by rw [he, hw]))
      refine Finset.mem_image.mpr ⟨⟨w, Finset.mem_erase.mpr ⟨hws, (G.mem_neighborFinset _ _).mpr hlw⟩⟩,
        Finset.mem_attach _ _, Subtype.ext hw.symm⟩
    have hmem_of_s0 : s₀ ∈ (f : Sym2 V) → f ∈ S2 := by
      intro hs_f
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hs_f
      have hsw : G.Adj s₀ w := by
        have hf2 := f.2
        rw [hw] at hf2
        exact hf2
      have hwl : w ≠ l := by
        intro h
        subst h
        exact hef (Subtype.ext (by rw [he, hw, Sym2.eq_swap]))
      refine Finset.mem_image.mpr ⟨⟨w, Finset.mem_erase.mpr ⟨hwl, (G.mem_neighborFinset _ _).mpr hsw⟩⟩,
        Finset.mem_attach _ _, Subtype.ext hw.symm⟩
    rw [he] at hx
    rcases Sym2.mem_iff.mp hx with hxl | hxs
    · rw [hxl] at hxy
      rcases hxy with hly_eq | hly
      · rw [← hly_eq] at hy
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hmem_of_l hy)))
      · by_cases hys : y = s₀
        · subst hys
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hmem_of_s0 hy)))
        · by_cases hzl : z = l
          · have hl_f : l ∈ (f : Sym2 V) := by rw [hz, ← hzl]; exact Sym2.mem_mk_right y z
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hmem_of_l hl_f)))
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            refine Finset.mem_biUnion.mpr ⟨⟨y, Finset.mem_erase.mpr ⟨hys, (G.mem_neighborFinset _ _).mpr hly⟩⟩,
              Finset.mem_attach _ _, ?_⟩
            exact Finset.mem_image.mpr ⟨⟨z, Finset.mem_erase.mpr ⟨hzl, (G.mem_neighborFinset _ _).mpr hyz⟩⟩,
              Finset.mem_attach _ _, Subtype.ext hz.symm⟩
    · rw [hxs] at hxy
      rcases hxy with hsy_eq | hsy
      · rw [← hsy_eq] at hy
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hmem_of_s0 hy)))
      · by_cases hyl : y = l
        · subst hyl
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hmem_of_l hy)))
        · by_cases hzs : z = s₀
          · have hs_f : s₀ ∈ (f : Sym2 V) := by rw [hz, ← hzs]; exact Sym2.mem_mk_right y z
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hmem_of_s0 hs_f)))
          · refine Finset.mem_union_right _ ?_
            refine Finset.mem_biUnion.mpr ⟨⟨y, Finset.mem_erase.mpr ⟨hyl, (G.mem_neighborFinset _ _).mpr hsy⟩⟩,
              Finset.mem_attach _ _, ?_⟩
            exact Finset.mem_image.mpr ⟨⟨z, Finset.mem_erase.mpr ⟨hzs, (G.mem_neighborFinset _ _).mpr hyz⟩⟩,
              Finset.mem_attach _ _, Subtype.ext hz.symm⟩
  have hS1 : S1.card ≤ 1 := by
    calc S1.card ≤ ((G.neighborFinset l).erase s₀).attach.card := Finset.card_image_le
      _ = ((G.neighborFinset l).erase s₀).card := Finset.card_attach
      _ = (G.neighborFinset l).card - 1 := Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hadj)
      _ = G.degree l - 1 := rfl
      _ ≤ 2 - 1 := Nat.sub_le_sub_right (hdeg l hl) 1
      _ = 1 := rfl
  have hS2 : S2.card ≤ G.maxDegree - 1 := by
    calc S2.card ≤ ((G.neighborFinset s₀).erase l).attach.card := Finset.card_image_le
      _ = ((G.neighborFinset s₀).erase l).card := Finset.card_attach
      _ = (G.neighborFinset s₀).card - 1 := Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hadj.symm)
      _ = G.degree s₀ - 1 := rfl
      _ ≤ G.maxDegree - 1 := Nat.sub_le_sub_right (G.degree_le_maxDegree s₀) 1
  have hS3 : S3.card ≤ G.maxDegree - 1 := by
    calc S3.card
        ≤ ∑ y ∈ ((G.neighborFinset l).erase s₀).attach,
            (((G.neighborFinset y.1).erase l).attach.image
              (fun z => (⟨s(y.1, z.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase z.2))⟩ : G.edgeSet))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ y ∈ ((G.neighborFinset l).erase s₀).attach, (G.maxDegree - 1) := by
          refine Finset.sum_le_sum (fun y _ => ?_)
          calc (((G.neighborFinset y.1).erase l).attach.image _).card
              ≤ ((G.neighborFinset y.1).erase l).attach.card := Finset.card_image_le
            _ = ((G.neighborFinset y.1).erase l).card := Finset.card_attach
            _ ≤ (G.neighborFinset y.1).card - 1 := by
                have hly : G.Adj l y.1 := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase y.2)
                rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hly.symm)]
            _ ≤ G.maxDegree - 1 := Nat.sub_le_sub_right (G.degree_le_maxDegree y.1) 1
      _ = ((G.neighborFinset l).erase s₀).attach.card * (G.maxDegree - 1) := Finset.sum_const _
      _ ≤ 1 * (G.maxDegree - 1) := by
          refine Nat.mul_le_mul_right _ ?_
          rw [Finset.card_attach, Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hadj)]
          exact Nat.sub_le_sub_right (hdeg l hl) 1
      _ = G.maxDegree - 1 := one_mul _
  have hS4 : S4.card ≤ G.maxDegree - 1 := by
    calc S4.card
        ≤ ∑ y ∈ ((G.neighborFinset s₀).erase l).attach,
            (((G.neighborFinset y.1).erase s₀).attach.image
              (fun z => (⟨s(y.1, z.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase z.2))⟩ : G.edgeSet))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ ((G.neighborFinset s₀).erase l).attach, 1 := by
          refine Finset.sum_le_sum (fun y _ => ?_)
          have hsy : G.Adj s₀ y.1 := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase y.2)
          have hside_y : side y.1 = false := by
            have hne := hbip s₀ y.1 hsy
            rw [hs₀] at hne
            cases hyb : side y.1
            · rfl
            · exact absurd hyb hne.symm
          calc (((G.neighborFinset y.1).erase s₀).attach.image _).card
              ≤ ((G.neighborFinset y.1).erase s₀).attach.card := Finset.card_image_le
            _ = ((G.neighborFinset y.1).erase s₀).card := Finset.card_attach
            _ = (G.neighborFinset y.1).card - 1 := Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hsy.symm)
            _ ≤ 2 - 1 := Nat.sub_le_sub_right (hdeg y.1 hside_y) 1
            _ = 1 := rfl
      _ = ((G.neighborFinset s₀).erase l).attach.card * 1 := Finset.sum_const _
      _ ≤ (G.maxDegree - 1) * 1 := by
          refine Nat.mul_le_mul_right _ ?_
          rw [Finset.card_attach, Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hadj.symm)]
          exact Nat.sub_le_sub_right (G.degree_le_maxDegree s₀) 1
      _ = G.maxDegree - 1 := mul_one _
  calc (Finset.univ.filter (strongConflict G e)).card
      ≤ (S1 ∪ S2 ∪ S3 ∪ S4).card := Finset.card_le_card hsub
    _ ≤ (S1 ∪ S2 ∪ S3).card + S4.card := Finset.card_union_le _ _
    _ ≤ (S1 ∪ S2).card + S3.card + S4.card := by gcongr; exact Finset.card_union_le _ _
    _ ≤ S1.card + S2.card + S3.card + S4.card := by gcongr; exact Finset.card_union_le _ _
    _ ≤ 1 + (G.maxDegree - 1) + (G.maxDegree - 1) + (G.maxDegree - 1) := by gcongr
    _ = 3 * G.maxDegree - 2 := by omega

open Classical in
private lemma conflict_card_le {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) (hbip : ∀ u v : V, G.Adj u v → side u ≠ side v)
    (hdeg : ∀ v : V, side v = false → G.degree v ≤ 2)
    (hΔ : 4 ≤ G.maxDegree) (e : G.edgeSet) :
    (Finset.univ.filter (strongConflict G e)).card ≤ 3 * G.maxDegree - 2 := by
  have he_ex : ∃ a b : V, (e : Sym2 V) = s(a, b) := by
    refine Sym2.ind (fun a b => ⟨a, b, rfl⟩) (e : Sym2 V)
  obtain ⟨a, b, hab_eq⟩ := he_ex
  have hab : G.Adj a b := by
    have he2 := e.2
    rw [hab_eq] at he2
    exact he2
  have hne := hbip a b hab
  cases ha : side a
  · have hb : side b = true := by
      rw [ha] at hne
      cases hb' : side b
      · exact absurd hb'.symm hne
      · rfl
    exact conflict_card_le_of_oriented G side hbip hdeg hΔ e a b hab ha hb hab_eq
  · have hb : side b = false := by
      rw [ha] at hne
      cases hb' : side b
      · rfl
      · exact absurd hb' hne.symm
    exact conflict_card_le_of_oriented G side hbip hdeg hΔ e b a hab.symm hb ha
      (hab_eq.trans Sym2.eq_swap)

open Classical in
private lemma greedy_colour {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (hm : 0 < m)
    (hbound : ∀ e : G.edgeSet, (Finset.univ.filter (strongConflict G e)).card < m) :
    ∀ n : ℕ, ∀ A : Finset G.edgeSet, A.card = n →
      ∃ c : G.edgeSet → Fin m, ∀ e ∈ A, ∀ f ∈ A, c e = c f → ¬ strongConflict G e f := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hA
    rcases A.eq_empty_or_nonempty with rfl | ⟨e, heA⟩
    · exact ⟨fun _ => ⟨0, hm⟩, by simp⟩
    · let A' := A.erase e
      have hcard : A'.card < n := by
        rw [← hA]
        exact Finset.card_erase_lt_of_mem heA
      obtain ⟨c', hc'⟩ := ih A'.card hcard A' rfl
      let used : Finset (Fin m) := (A'.filter (strongConflict G e)).image c'
      have hused : used.card < (Finset.univ : Finset (Fin m)).card := by
        rw [Finset.card_fin]
        calc used.card
            ≤ (A'.filter (strongConflict G e)).card := Finset.card_image_le
          _ ≤ (Finset.univ.filter (strongConflict G e)).card := by
              refine Finset.card_le_card (fun x hx => ?_)
              rw [Finset.mem_filter] at hx ⊢
              exact ⟨Finset.mem_univ x, hx.2⟩
          _ < m := hbound e
      have hne : (Finset.univ \ used).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h_empty
        have hsub : Finset.univ ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp h_empty
        have hle := Finset.card_le_card hsub
        omega
      obtain ⟨col, hcol⟩ := hne
      rw [Finset.mem_sdiff] at hcol
      have hcol_notin : col ∉ used := hcol.2
      refine ⟨Function.update c' e col, ?_⟩
      intro u hu v hv huv hconf
      by_cases hue : u = e
      · subst hue
        by_cases hve : v = u
        · subst hve
          exact hconf.1 rfl
        · have hvA' : v ∈ A' := Finset.mem_erase.mpr ⟨hve, hv⟩
          simp only [Function.update_self, Function.update_of_ne hve] at huv
          apply hcol_notin
          exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvA', hconf⟩, huv.symm⟩
      · by_cases hve : v = e
        · subst hve
          have huA' : u ∈ A' := Finset.mem_erase.mpr ⟨hue, hu⟩
          simp only [Function.update_self, Function.update_of_ne hue] at huv
          apply hcol_notin
          exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huA', strongConflict_symm G hconf⟩, huv⟩
        · have huA' : u ∈ A' := Finset.mem_erase.mpr ⟨hue, hu⟩
          have hvA' : v ∈ A' := Finset.mem_erase.mpr ⟨hve, hv⟩
          simp only [Function.update_of_ne hue, Function.update_of_ne hve] at huv
          exact hc' u huA' v hvA' huv hconf

end Helpers

theorem OMA.solution : OMA.R_opg_strong_edge_colouring_conjecture_R1_H2_R1.H1 := by
  classical
  intro V _ G _ hΔ ⟨side, hbip, hdeg⟩
  let m : ℕ := 3 * G.maxDegree - 1
  have hm_pos : 0 < m := by omega
  have hbound : ∀ e : G.edgeSet, (Finset.univ.filter (strongConflict G e)).card < m := by
    intro e
    have hle := conflict_card_le G side hbip hdeg hΔ e
    omega
  obtain ⟨c, hc⟩ := greedy_colour G m hm_pos hbound Finset.univ.card Finset.univ rfl
  refine ⟨m, c, ?_, ?_, ?_⟩
  · intro e f hef hcef x hx y hy
    by_contra hbad
    have hnot : ¬ (x ≠ y ∧ ¬ G.Adj x y) := hbad
    push Not at hnot
    have hxy : x = y ∨ G.Adj x y := by
      by_cases h : x = y
      · exact Or.inl h
      · exact Or.inr (hnot h)
    exact hc e (Finset.mem_univ e) f (Finset.mem_univ f) hcef ⟨hef, x, hx, y, hy, hxy⟩
  · intro _
    have h_sq : 12 * G.maxDegree ≤ 5 * G.maxDegree ^ 2 + 4 := by nlinarith
    omega
  · intro _
    have h_sq : 14 * G.maxDegree ≤ 5 * G.maxDegree ^ 2 + 5 := by nlinarith
    omega
