import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R2
import Mathlib

/-!
Author: Robert Leshner (rleshner), with AI assistance.
Proof of Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R2.H3.R2.H1
(exceptional-line triangle absorption for vertical and B-incident four-point lines).
-/

open EuclideanGeometry SimpleGraph Finset
open scoped Classical BigOperators

private lemma four_card_filter {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (T.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma eq_affineSpan_of_mem_four {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {p q : ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    L = affineSpan ℝ {p, q} := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq).symm

private lemma mem_vertical_line {p q r : ℝ²} (hpq : p ≠ q) (hpq0 : p 0 = q 0) (hr0 : r 0 = p 0) :
    r ∈ affineSpan ℝ {p, q} := by
  have hpq1 : p 1 ≠ q 1 := by
    intro h1
    apply hpq
    ext i
    fin_cases i
    · exact hpq0
    · exact h1
  let t : ℝ := (r 1 - p 1) / (q 1 - p 1)
  have hmem : AffineMap.lineMap p q t ∈ affineSpan ℝ {p, q} :=
    AffineMap.lineMap_mem_affineSpan_pair t p q
  have heq : AffineMap.lineMap p q t = r := by
    rw [AffineMap.lineMap_apply_module]
    ext i
    fin_cases i
    · change (1 - t) * p 0 + t * q 0 = r 0
      rw [← hpq0, hr0]
      ring
    · change (1 - t) * p 1 + t * q 1 = r 1
      dsimp only [t]
      have hne : q 1 - p 1 ≠ 0 := sub_ne_zero.mpr hpq1.symm
      field_simp [hne]
      ring
  rwa [heq] at hmem

private lemma card_vertical_le (T : Finset ℝ²) (E : Finset (AffineSubspace ℝ ℝ²))
    (hE4 : ∀ L ∈ E, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (E.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)).card ≤ T.card := by
  let Ev := E.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  let f : AffineSubspace ℝ ℝ² → ℝ := fun L =>
    if h : ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0 then (Classical.choose h) 0 else 0
  have hle : Ev.card ≤ (T.image (fun p : ℝ² => p 0)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro L hL
      have hcond := (Finset.mem_filter.mp hL).2
      simp only [f, dif_pos hcond, Finset.mem_coe, Finset.mem_image]
      exact ⟨Classical.choose hcond, (Classical.choose_spec hcond).1, rfl⟩
    · intro L1 hL1 L2 hL2 hfeq
      have h1E := (Finset.mem_filter.mp hL1).1
      have h2E := (Finset.mem_filter.mp hL2).1
      have h1 := (Finset.mem_filter.mp hL1).2
      have h2 := (Finset.mem_filter.mp hL2).2
      simp only [f, dif_pos h1, dif_pos h2] at hfeq
      set p1 := Classical.choose h1
      obtain ⟨_, q1, _, hp1L1, hq1L1, hp1q1, hp1q10⟩ := Classical.choose_spec h1
      set p2 := Classical.choose h2
      obtain ⟨_, q2, _, hp2L2, hq2L2, hp2q2, hp2q20⟩ := Classical.choose_spec h2
      have hL1eq : L1 = affineSpan ℝ {p1, q1} :=
        eq_affineSpan_of_mem_four (hE4 L1 h1E) hp1L1 hq1L1 hp1q1
      have hL2eq : L2 = affineSpan ℝ {p2, q2} :=
        eq_affineSpan_of_mem_four (hE4 L2 h2E) hp2L2 hq2L2 hp2q2
      have hp2L1 : p2 ∈ L1 := by
        rw [hL1eq]
        exact mem_vertical_line hp1q1 hp1q10 hfeq.symm
      have hq2L1 : q2 ∈ L1 := by
        rw [hL1eq]
        exact mem_vertical_line hp1q1 hp1q10 (by linarith)
      have hL1eq2 : L1 = affineSpan ℝ {p2, q2} :=
        eq_affineSpan_of_mem_four (hE4 L1 h1E) hp2L1 hq2L1 hp2q2
      rw [hL1eq2, ← hL2eq]
  exact hle.trans Finset.card_image_le

private lemma card_pencil_le (T : Finset ℝ²) (E : Finset (AffineSubspace ℝ ℝ²))
    (hE4 : ∀ L ∈ E, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) (p : ℝ²) :
    (E.filter (fun L => p ∈ L)).card ≤ T.card := by
  let Ep := E.filter (fun L => p ∈ L)
  have hex : ∀ L ∈ Ep, ∃ q ∈ T, q ∈ L ∧ q ≠ p := by
    intro L hL
    have h4 := four_card_filter (hE4 L (Finset.mem_filter.mp hL).1)
    have hsub : (T.filter (fun q => q ∈ L)).erase p ⊆ T.filter (fun q => q ∈ L ∧ q ≠ p) := by
      intro q hq
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
      obtain ⟨hqT, hqL⟩ := Finset.mem_filter.mp hmem
      exact Finset.mem_filter.mpr ⟨hqT, hqL, hne⟩
    have hcard : 3 ≤ ((T.filter (fun q => q ∈ L)).erase p).card := by
      have h1 := Finset.pred_card_le_card_erase (s := T.filter (fun q => q ∈ L)) (a := p)
      omega
    have hpos : 0 < (T.filter (fun q => q ∈ L ∧ q ≠ p)).card :=
      lt_of_lt_of_le (by omega) (hcard.trans (Finset.card_le_card hsub))
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
    obtain ⟨hqT, hqL, hqp⟩ := Finset.mem_filter.mp hq
    exact ⟨q, hqT, hqL, hqp⟩
  let g : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
    if h : ∃ q ∈ T, q ∈ L ∧ q ≠ p then Classical.choose h else p
  apply Finset.card_le_card_of_injOn g
  · intro L hL
    have h := hex L hL
    simp only [g, dif_pos h, Finset.mem_coe]
    exact (Classical.choose_spec h).1
  · intro L1 hL1 L2 hL2 hgeq
    have h1 := hex L1 hL1
    have h2 := hex L2 hL2
    simp only [g, dif_pos h1, dif_pos h2] at hgeq
    set q := Classical.choose h1
    have hq1 := Classical.choose_spec h1
    have hq2 := Classical.choose_spec h2
    have hp1 : p ∈ L1 := (Finset.mem_filter.mp hL1).2
    have hp2 : p ∈ L2 := (Finset.mem_filter.mp hL2).2
    have hqL1 : q ∈ L1 := hq1.2.1
    have hqL2 : q ∈ L2 := by rw [hgeq]; exact hq2.2.1
    have hqp : p ≠ q := hq1.2.2.symm
    have e1 := eq_affineSpan_of_mem_four (hE4 L1 (Finset.mem_filter.mp hL1).1) hp1 hqL1 hqp
    have e2 := eq_affineSpan_of_mem_four (hE4 L2 (Finset.mem_filter.mp hL2).1) hp2 hqL2 hqp
    rw [e1, ← e2]

private def augGraph {T : Finset ℝ²} (G₁ : SimpleGraph T)
    (E : Finset (AffineSubspace ℝ ℝ²)) (pick : AffineSubspace ℝ ℝ² → Finset T) : SimpleGraph T where
  Adj u v := G₁.Adj u v ∨ (u ≠ v ∧ ∃ L ∈ E, u ∈ pick L ∧ v ∈ pick L)
  symm := ⟨fun _ _ h => by
    rcases h with h1 | ⟨hne, L, hLE, hu, hv⟩
    · exact Or.inl (G₁.symm.symm _ _ h1)
    · exact Or.inr ⟨hne.symm, L, hLE, hv, hu⟩⟩
  loopless := ⟨fun u h => by
    rcases h with h1 | ⟨hne, _⟩
    · exact G₁.loopless.irrefl u h1
    · exact hne rfl⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R2.H1 := by
  intro T B L_all L_good _hBT hsub hLall hLexc G₁ D₁ hD₁cov hD₁card
  let E := L_all \ L_good
  have hE4 : ∀ L ∈ E, L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
    fun L hL => hLall L (Finset.mem_sdiff.mp hL).1
  have hE_card : E.card ≤ T.card + B.card * T.card := by
    let EB := E.filter (fun L => ∃ b ∈ B, b ∈ L)
    let Ev := E.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
    have hcov : E ⊆ Ev ∪ EB := by
      intro L hL
      rcases hLexc L hL with hB | hv
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hB⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hv⟩)
    have hEv_le : Ev.card ≤ T.card := card_vertical_le T E hE4
    have hEB_le : EB.card ≤ B.card * T.card := by
      have hEB_sub : EB ⊆ B.biUnion (fun b => E.filter (fun L => b ∈ L)) := by
        intro L hL
        obtain ⟨hLE, b, hbB, hbL⟩ := Finset.mem_filter.mp hL
        exact Finset.mem_biUnion.mpr ⟨b, hbB, Finset.mem_filter.mpr ⟨hLE, hbL⟩⟩
      calc EB.card
          ≤ (B.biUnion (fun b => E.filter (fun L => b ∈ L))).card := Finset.card_le_card hEB_sub
        _ ≤ ∑ b ∈ B, (E.filter (fun L => b ∈ L)).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ B, T.card := Finset.sum_le_sum (fun b _ => card_pencil_le T E hE4 b)
        _ = B.card * T.card := by simp
    calc E.card
        ≤ (Ev ∪ EB).card := Finset.card_le_card hcov
      _ ≤ Ev.card + EB.card := Finset.card_union_le Ev EB
      _ ≤ T.card + B.card * T.card := Nat.add_le_add hEv_le hEB_le
  have hex_tri : ∀ L ∈ E, ∃ A : Finset T, A.card = 3 ∧ ∀ p ∈ A, (p : ℝ²) ∈ L := by
    intro L hL
    let S : Finset T := T.attach.filter (fun p => (p : ℝ²) ∈ L)
    have hScard : S.card = 4 := by
      have hmap : S.image (Subtype.val : T → ℝ²) = T.filter (fun p => p ∈ L) := by
        ext x
        simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨⟨y, hy⟩, hyL, rfl⟩
          exact ⟨hy, hyL⟩
        · rintro ⟨hxT, hxL⟩
          exact ⟨⟨x, hxT⟩, hxL, rfl⟩
      rw [← Finset.card_image_of_injective S Subtype.val_injective, hmap]
      exact four_card_filter (hE4 L hL)
    obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq (s := S) (n := 3) (by omega)
    refine ⟨A, hAcard, ?_⟩
    intro p hp
    exact (Finset.mem_filter.mp (hAS hp)).2
  let pick : AffineSubspace ℝ ℝ² → Finset T := fun L =>
    if h : ∃ A : Finset T, A.card = 3 ∧ ∀ p ∈ A, (p : ℝ²) ∈ L then Classical.choose h else ∅
  have hpick_card : ∀ L ∈ E, (pick L).card = 3 := by
    intro L hL
    have h := hex_tri L hL
    simp only [pick, dif_pos h]
    exact (Classical.choose_spec h).1
  have hpick_mem : ∀ L ∈ E, ∀ p ∈ pick L, (p : ℝ²) ∈ L := by
    intro L hL
    have h := hex_tri L hL
    simp only [pick, dif_pos h]
    exact (Classical.choose_spec h).2
  let G : SimpleGraph T := augGraph G₁ E pick
  let D : Finset (Finset T) := D₁ ∪ E.image pick
  refine ⟨G, D, ?_, ?_, ?_⟩
  · intro L hL
    by_cases hLg : L ∈ L_good
    · obtain ⟨A, hAD₁, hAcl, hAL⟩ := hD₁cov L hLg
      refine ⟨A, Finset.mem_union_left _ hAD₁, ?_, hAL⟩
      rw [SimpleGraph.mem_cliqueFinset_iff] at hAcl ⊢
      refine ⟨?_, hAcl.2⟩
      intro u hu v hv huv
      exact Or.inl (hAcl.1 hu hv huv)
    · have hLE : L ∈ E := Finset.mem_sdiff.mpr ⟨hL, hLg⟩
      refine ⟨pick L, Finset.mem_union_right _ (Finset.mem_image_of_mem pick hLE), ?_, hpick_mem L hLE⟩
      rw [SimpleGraph.mem_cliqueFinset_iff]
      refine ⟨?_, hpick_card L hLE⟩
      intro u hu v hv huv
      exact Or.inr ⟨huv, L, hLE, hu, hv⟩
  · have hsplit : L_good.card + E.card = L_all.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card hsub
      change L_good.card + (L_all \ L_good).card = L_all.card
      omega
    calc D.card
        ≤ D₁.card + (E.image pick).card := Finset.card_union_le D₁ (E.image pick)
      _ ≤ L_good.card + E.card := Nat.add_le_add hD₁card Finset.card_image_le
      _ = L_all.card := hsplit
  · have hsub_tri :
        G.cliqueFinset 3 \ D ⊆
          (G₁.cliqueFinset 3 \ D₁) ∪ (G.cliqueFinset 3 \ G₁.cliqueFinset 3) := by
      intro A hA
      obtain ⟨hAG, hAnD⟩ := Finset.mem_sdiff.mp hA
      by_cases hAG₁ : A ∈ G₁.cliqueFinset 3
      · exact Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨hAG₁, fun h => hAnD (Finset.mem_union_left _ h)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hAG, hAG₁⟩)
    let C : Finset (Finset T) :=
      E.biUnion (fun L =>
        ((pick L).powersetCard 2).biUnion (fun e =>
          (Finset.univ : Finset T).image (fun w => insert w e)))
    have hnew_sub : G.cliqueFinset 3 \ G₁.cliqueFinset 3 ⊆ C := by
      intro A hA
      obtain ⟨hAG, hAnG₁⟩ := Finset.mem_sdiff.mp hA
      rw [SimpleGraph.mem_cliqueFinset_iff] at hAG hAnG₁
      have hnotcl : ¬ G₁.IsClique (A : Set T) := fun hcl => hAnG₁ ⟨hcl, hAG.2⟩
      unfold SimpleGraph.IsClique Set.Pairwise at hnotcl
      push Not at hnotcl
      obtain ⟨u, huA, v, hvA, huv, hnotG₁⟩ := hnotcl
      have hGuv : G.Adj u v := hAG.1 huA hvA huv
      have hnewuv : u ≠ v ∧ ∃ L ∈ E, u ∈ pick L ∧ v ∈ pick L := by
        rcases hGuv with h1 | h2
        · exact absurd h1 hnotG₁
        · exact h2
      obtain ⟨_, L, hLE, huL, hvL⟩ := hnewuv
      let e : Finset T := {u, v}
      have he_mem : e ∈ (pick L).powersetCard 2 := by
        rw [Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair huv⟩
        intro x hx
        simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have he_sub : e ⊆ A := by
        intro x hx
        simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsdiff_card : (A \ e).card = 1 := by
        have h1 := Finset.card_sdiff_add_card_eq_card he_sub
        have h2 : e.card = 2 := Finset.card_pair huv
        have h3 : A.card = 3 := hAG.2
        omega
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hsdiff_card
      have hw_mem : w ∈ A := by
        have : w ∈ A \ e := by rw [hw_eq]; exact Finset.mem_singleton_self w
        exact (Finset.mem_sdiff.mp this).1
      have hA_eq : insert w e = A := by
        ext x
        simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hxe)
          · exact hw_mem
          · exact he_sub hxe
        · intro hxA
          by_cases hxe : x ∈ e
          · exact Or.inr hxe
          · left
            have : x ∈ A \ e := Finset.mem_sdiff.mpr ⟨hxA, hxe⟩
            rw [hw_eq, Finset.mem_singleton] at this
            exact this
      refine Finset.mem_biUnion.mpr ⟨L, hLE, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨e, he_mem, ?_⟩
      exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hA_eq⟩
    have hC_card : C.card ≤ 3 * E.card * T.card := by
      calc C.card
          ≤ ∑ L ∈ E, (((pick L).powersetCard 2).biUnion (fun e =>
              (Finset.univ : Finset T).image (fun w => insert w e))).card := Finset.card_biUnion_le
        _ ≤ ∑ L ∈ E, ∑ e ∈ (pick L).powersetCard 2,
              ((Finset.univ : Finset T).image (fun w => insert w e)).card :=
            Finset.sum_le_sum (fun L _ => Finset.card_biUnion_le)
        _ ≤ ∑ L ∈ E, ∑ _e ∈ (pick L).powersetCard 2, T.card := by
            apply Finset.sum_le_sum
            intro L _
            apply Finset.sum_le_sum
            intro e _
            calc ((Finset.univ : Finset T).image (fun w => insert w e)).card
                ≤ (Finset.univ : Finset T).card := Finset.card_image_le
              _ = T.card := by simp
        _ = ∑ L ∈ E, 3 * T.card := by
            apply Finset.sum_congr rfl
            intro L hL
            simp [Finset.card_powersetCard, hpick_card L hL]
        _ = 3 * E.card * T.card := by
            simp [Finset.sum_const, smul_eq_mul]
            ring
    calc (G.cliqueFinset 3 \ D).card
        ≤ ((G₁.cliqueFinset 3 \ D₁) ∪ (G.cliqueFinset 3 \ G₁.cliqueFinset 3)).card :=
          Finset.card_le_card hsub_tri
      _ ≤ (G₁.cliqueFinset 3 \ D₁).card + (G.cliqueFinset 3 \ G₁.cliqueFinset 3).card :=
          Finset.card_union_le _ _
      _ ≤ (G₁.cliqueFinset 3 \ D₁).card + C.card :=
          Nat.add_le_add_left (Finset.card_le_card hnew_sub) _
      _ ≤ (G₁.cliqueFinset 3 \ D₁).card + 3 * E.card * T.card :=
          Nat.add_le_add_left hC_card _
      _ ≤ (G₁.cliqueFinset 3 \ D₁).card + 3 * (T.card + B.card * T.card) * T.card := by
          have hm : 3 * E.card * T.card ≤ 3 * (T.card + B.card * T.card) * T.card :=
            Nat.mul_le_mul_right T.card (Nat.mul_le_mul_left 3 hE_card)
          omega
