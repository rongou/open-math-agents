import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1

/-!
The five colors on the large blocks can absorb compatible pairs in a peeled core.
If an initial assignment lowers all residual degrees to seven and leaves no
original degree-nine vertex at degree seven, saturation makes the degree-seven
vertices independent. Fournier then colors the residual graph with seven colors.
The two hypotheses ask for initial assignments at core maximum degrees eight and nine.
-/

open Finset
open scoped Classical

namespace E19FiveColorAbsorption

private abbrev Block := Finset (Fin 12)
private abbrev Assignment := Finset (Block × Fin 5)

private def large (L : Finset Block) := L.filter fun b => 3 ≤ b.card

private def degree (L : Finset Block) (v : Fin 12) :=
  (L.filter fun e => e.card = 2 ∧ v ∈ e).card

private def Valid (L : Finset Block) (C : Assignment) : Prop :=
  (∀ p ∈ C, p.1 ∈ L) ∧
  (∀ p ∈ C, ∀ q ∈ C, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1))

private def residual (L : Finset Block) (C : Assignment) :=
  L.filter (fun e => e.card = 2) \ C.image Prod.fst

private def used (C : Assignment) (v : Fin 12) : Finset (Fin 5) :=
  (C.filter fun p => v ∈ p.1).image Prod.snd

lemma start (L : Finset Block) (c : ↑(large L) → Fin 5)
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ C : Assignment, Valid L C ∧ large L ⊆ C.image Prod.fst := by
  let C : Assignment := (large L).attach.image fun a => (a.val, c a)
  have hmem : ∀ p ∈ C, ∃ a : ↑(large L), (a.val, c a) = p := by
    intro p hp
    obtain ⟨a, _, ha⟩ := mem_image.mp hp
    exact ⟨a, ha⟩
  refine ⟨C, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨a, rfl⟩ := hmem p hp
    exact (mem_filter.mp a.property).1
  · intro p hp q hq hpq
    obtain ⟨a, rfl⟩ := hmem p hp
    obtain ⟨b, rfl⟩ := hmem q hq
    have hne : a ≠ b := fun h => hpq (by rw [h])
    refine ⟨fun h => hne (Subtype.ext h), fun h => ?_⟩
    rw [disjoint_left]
    exact fun v hva hvb => hc a b hne ⟨v, mem_inter.mpr ⟨hva, hvb⟩⟩ h
  · intro b hb
    exact mem_image.mpr ⟨(b, c ⟨b, hb⟩),
      mem_image_of_mem _ (mem_attach _ (⟨b, hb⟩ : ↑(large L))), rfl⟩

lemma residual_degree (L : Finset Block) (C : Assignment) (v : Fin 12) :
    (residual L C).filter (fun e => v ∈ e) =
      (L.filter fun e => e.card = 2 ∧ v ∈ e) \ C.image Prod.fst := by
  ext e
  simp only [residual, mem_filter, mem_sdiff]
  tauto

lemma used_bound (L : Finset Block) (C : Assignment) (hC : Valid L C)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (v : Fin 12) :
    (used C v).card + ((residual L C).filter fun e => v ∈ e).card ≤
      (L.filter (fun e => 3 ≤ e.card ∧ v ∈ e)).card + degree L v := by
  let I := C.filter fun p => v ∈ p.1
  have hinj : Set.InjOn Prod.fst (I : Set (Block × Fin 5)) := by
    intro p hp q hq heq
    by_contra hne
    exact (hC.2 p (mem_filter.mp (show p ∈ I from hp)).1 q
      (mem_filter.mp (show q ∈ I from hq)).1 hne).1 heq
  have hused : (used C v).card ≤ (I.image Prod.fst).card := by
    rw [card_image_of_injOn hinj]
    exact card_image_le
  let E := L.filter (fun e => e.card = 2 ∧ v ∈ e)
  let A := L.filter (fun e => 3 ≤ e.card ∧ v ∈ e)
  have hsum : (I.image Prod.fst).card + ((residual L C).filter fun e => v ∈ e).card
      ≤ A.card + E.card := by
    rw [residual_degree]
    change (I.image Prod.fst).card + (E \ C.image Prod.fst).card ≤ A.card + E.card
    have hsub : I.image Prod.fst ⊆ A ∪ (E ∩ C.image Prod.fst) := by
      intro e he
      obtain ⟨p, hp, rfl⟩ := mem_image.mp he
      have ⟨hpC, hv⟩ := mem_filter.mp hp
      have hpL := hC.1 p hpC
      by_cases h : 3 ≤ p.1.card
      · exact mem_union_left _ (mem_filter.mpr ⟨hpL, h, hv⟩)
      · by_cases h2 : p.1.card = 2
        · exact mem_union_right _ (mem_inter.mpr
            ⟨mem_filter.mpr ⟨hpL, h2, hv⟩, mem_image_of_mem _ hpC⟩)
        · have := hsize p.1 hpL
          omega
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    have hpart := card_sdiff_add_card_inter E (C.image Prod.fst)
    omega
  exact (Nat.add_le_add_right hused _).trans hsum


/-- Extend a partial assignment until no residual edge accepts one of the first five colors. -/
lemma saturate (L : Finset Block) (C₀ : Assignment) (hC₀ : Valid L C₀) :
    ∃ C : Assignment, Valid L C ∧ C₀ ⊆ C ∧
      ∀ e ∈ residual L C, ∀ i : Fin 5, ∃ x ∈ e, i ∈ used C x := by
  let palette := L.product (univ : Finset (Fin 5))
  let candidates := palette.powerset.filter (fun C => Valid L C ∧ C₀ ⊆ C)
  have hcandidate (C : Assignment) (hC : Valid L C) (hsub : C₀ ⊆ C) :
      C ∈ candidates := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, hC, hsub⟩
    intro p hp
    exact mem_product.mpr ⟨hC.1 p hp, mem_univ _⟩
  have hne : candidates.Nonempty := ⟨C₀, hcandidate C₀ hC₀ Subset.rfl⟩
  obtain ⟨C, hC, hmax⟩ := exists_max_image candidates Finset.card hne
  have ⟨hv, hsub⟩ := (mem_filter.mp hC).2
  refine ⟨C, hv, hsub, fun e he i => ?_⟩
  by_contra h
  have ⟨heL, heC⟩ := mem_sdiff.mp he
  let p : Block × Fin 5 := (e, i)
  have hpC : p ∉ C := fun hp => heC (mem_image_of_mem Prod.fst hp)
  have hnew : ∀ q ∈ C, p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1) := by
    intro q hq
    refine ⟨fun heq => heC (mem_image.mpr ⟨q, hq, heq.symm⟩), fun hi => ?_⟩
    rw [disjoint_left]
    intro x hx hxq
    exact h ⟨x, hx, mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, hxq⟩, hi.symm⟩⟩
  have hins : Valid L (insert p C) := by
    constructor
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact (mem_filter.mp heL).1
      · exact hv.1 _ hq
    · intro q hq r hr hqr
      rcases mem_insert.mp hq with rfl | hq <;> rcases mem_insert.mp hr with rfl | hr
      · exact (hqr rfl).elim
      · exact hnew r hr
      · exact ⟨(hnew q hq).1.symm, fun hi => ((hnew q hq).2 hi.symm).symm⟩
      · exact hv.2 q hq r hr hqr
  have hle := hmax (insert p C) (hcandidate _ hins (hsub.trans (subset_insert _ _)))
  rw [card_insert_of_notMem hpC] at hle
  omega

private def Ready (L : Finset Block) (C : Assignment) : Prop :=
  (∀ v : Fin 12, ((residual L C).filter fun e => v ∈ e).card ≤ 7) ∧
  (∀ v : Fin 12, degree L v = 9 → ((residual L C).filter fun e => v ∈ e).card ≤ 6)

/-- The certificate only asks for degree bounds. Saturation supplies the forest condition. -/
theorem finish (L M : Finset Block) (hML : M ⊆ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hfull : (large L |>.biUnion id).card = 12)
    (C₀ : Assignment) (hC₀ : Valid M C₀) (hlarge : large M ⊆ C₀.image Prod.fst)
    (hready : Ready M C₀) :
    ∃ c : M → Fin 12, ∀ A B : M, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  obtain ⟨C, hC, hsub, hsat⟩ := saturate M C₀ hC₀
  have hImage : C₀.image Prod.fst ⊆ C.image Prod.fst := image_subset_image hsub
  have hresSub : residual M C ⊆ residual M C₀ := by
    intro e he
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp he).1, fun h => (mem_sdiff.mp he).2 (hImage h)⟩
  have hmon (v : Fin 12) : ((residual M C).filter fun e => v ∈ e).card ≤
      ((residual M C₀).filter fun e => v ∈ e).card :=
    card_le_card (filter_subset_filter (fun e => v ∈ e) hresSub)
  have hlargeC := hlarge.trans hImage
  let d (v : Fin 12) := ((residual M C).filter fun e => v ∈ e).card
  have hused (v : Fin 12) (ht : d v = 7) : (used C v).card ≤ 2 := by
    have hfullBound : degree M v ≤ 9 :=
      (card_le_card (filter_subset_filter _ hML)).trans
        (E19H3R1Analytic.deg_L2_le_9_of_full_support_12 L hsize hlin hcov hfull v)
    have hnot9 : degree M v ≠ 9 := by
      intro h9
      have := (hmon v).trans (hready.2 v h9)
      change d v ≤ 6 at this
      omega
    have htwo : degree M v + 2 * (L.filter (fun e => 3 ≤ e.card ∧ v ∈ e)).card ≤ 11 :=
      E19H4Analytic.deg2_add_two_L3_le_11 L M hML hsize hlin hcov v
    have hle := card_le_card (filter_subset_filter (fun e => 3 ≤ e.card ∧ v ∈ e) hML)
    have hu := used_bound M C hC (fun a ha => hsize a (hML ha)) v
    change (used C v).card + d v ≤ _ at hu
    omega
  have hnoedge : ∀ e ∈ residual M C, ¬ (∀ v ∈ e, d v = 7) := by
    intro e he ht
    have h2 := (mem_filter.mp (mem_sdiff.mp he).1).2
    obtain ⟨u, v, _, rfl⟩ := card_eq_two.mp h2
    have hu := hused u (ht u (by simp))
    have hv := hused v (ht v (by simp))
    have hall : (univ : Finset (Fin 5)) ⊆ used C u ∪ used C v := by
      intro i _
      obtain ⟨x, hx, hi⟩ := hsat _ he i
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_union_left _ hi
      · exact mem_union_right _ hi
    have hle := (card_le_card hall).trans (card_union_le _ _)
    simp only [card_univ, Fintype.card_fin] at hle
    omega
  let c₃ : ↑(large M) → Fin 5 := fun A =>
    (mem_image.mp (hlargeC A.property)).choose.2
  have selected (A : ↑(large M)) : (A.val, c₃ A) ∈ C := by
    let p : Block × Fin 5 := (mem_image.mp (hlargeC A.property)).choose
    have hp : p ∈ C := (mem_image.mp (hlargeC A.property)).choose_spec.1
    have he : p.1 = A.val := (mem_image.mp (hlargeC A.property)).choose_spec.2
    have hpair : p = (A.val, c₃ A) := Prod.ext he rfl
    exact hpair ▸ hp
  let N (i : Fin 5) := (C.filter fun p => p.1.card = 2 ∧ p.2 = i).image Prod.fst
  have hN : ∀ i e, e ∈ N i ↔ (e, i) ∈ C ∧ e.card = 2 := by
    intro i e
    constructor
    · intro h
      obtain ⟨⟨b, j⟩, hp, rfl⟩ := mem_image.mp h
      obtain ⟨hpC, h2, hij⟩ := mem_filter.mp hp
      change j = i at hij
      subst j
      exact ⟨hpC, h2⟩
    · rintro ⟨hp, h2⟩
      exact mem_image.mpr ⟨(e, i), mem_filter.mpr ⟨hp, h2, rfl⟩, rfl⟩
  have hunion (e : Block) (he : e.card = 2) :
      e ∈ univ.biUnion N ↔ e ∈ C.image Prod.fst := by
    constructor
    · intro h
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
      exact mem_image_of_mem Prod.fst ((hN i e).mp hi).1
    · intro h
      obtain ⟨⟨b, i⟩, hp, rfl⟩ := mem_image.mp h
      exact mem_biUnion.mpr ⟨i, mem_univ _, (hN i b).mpr ⟨hp, he⟩⟩
  have heq : M.filter (fun e => e.card = 2) \ univ.biUnion N = residual M C := by
    ext e
    simp only [residual, mem_sdiff]
    exact and_congr_right fun he => not_congr (hunion e (mem_filter.mp he).2)
  have hf (v : Fin 12) : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N =
      (residual M C).filter (fun e => v ∈ e) := by
    rw [residual_degree]
    ext e
    simp only [mem_sdiff]
    exact and_congr_right fun he => not_congr (hunion e (mem_filter.mp he).2.1)
  refine E19H3R1Analytic.color_of_match_absorb_fournier_12 M (fun a ha => hsize a (hML ha)) 5 (by decide) c₃ N
    ?_ ?_ ?_ ?_ ?_
  · intro A B hne hmeet hi
    have hn : (A.val, c₃ A) ≠ (B.val, c₃ B) :=
      fun hab => hne (Subtype.ext (congrArg Prod.fst hab))
    have hd := (hC.2 _ (selected A) _ (selected B) hn).2 hi
    obtain ⟨x, hx⟩ := hmeet
    exact disjoint_left.mp hd (mem_inter.mp hx).1 (mem_inter.mp hx).2
  · intro i e he f hf hne
    exact (hC.2 _ ((hN i e).mp he).1 _ ((hN i f).mp hf).1
      (fun h => hne (congrArg Prod.fst h))).2 rfl
  · intro A e he
    have h2 := ((hN (c₃ A) e).mp he).2
    have h3 := (mem_filter.mp A.property).2
    have hn : (A.val, c₃ A) ≠ (e, c₃ A) := by
      intro h
      have hcards := congrArg (fun p : Block × Fin 5 => p.1.card) h
      dsimp at hcards
      omega
    exact (hC.2 _ (selected A) _ ((hN (c₃ A) e).mp he).1 hn).2 rfl
  · intro v
    rw [hf v]
    have := (hmon v).trans (hready.1 v)
    omega
  · intro B hB hne
    rw [heq]
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, ?_⟩
    have he : (residual M C).filter (fun e => x ∈ e ∧ e ⊆ B) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨heC, _, heB⟩ := mem_filter.mp he
      refine hnoedge e heC (fun v hv => ?_)
      have hv' := (mem_filter.mp (hB (heB hv))).2
      rw [hf v] at hv'
      change (residual M C |>.filter (fun e => v ∈ e)).card = 7
      omega
    simp [he]

end E19FiveColorAbsorption

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1

open E19FiveColorAbsorption

private structure Setup (L : Finset Block) : Prop where
  size : ∀ a ∈ L, 2 ≤ a.card
  linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  cover : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  maxSize : ∀ b ∈ L, b.card ≤ 4
  quad : ∃ b ∈ L, b.card = 4
  cardLower : 36 ≤ L.card
  largeLower : 5 ≤ (large L).card
  largeUpper : (large L).card ≤ 13
  full : ((large L).biUnion id).card = 12
  noFour : ¬ ∃ c : ↑(large L) → Fin 4,
    ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B
  five : ∃ c : ↑(large L) → Fin 5,
    ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B
  core : ∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
    (∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    19 ≤ M.card ∧
    (∃ e ∈ M, e.card = 2) ∧
    (∃ v : Fin 12, 4 ≤ (M.filter fun e => e.card = 2 ∧ v ∈ e).card) ∧
    ¬ ∃ (k : ℕ) (c : ↑(large L) → Fin k),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∧
      (∀ v : Fin 12, k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12) ∧
      (∀ B : Finset (Fin 12),
        B ⊆ univ.filter (fun v => k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card = 12) →
        B.Nonempty →
        ∃ x ∈ B, ((M.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)

/-- A peeled core contains every large block and has intersection degree at least twelve. -/
private def Peeled (L M : Finset Block) : Prop :=
  M ⊆ L ∧ large L ⊆ M ∧
    ∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card

/-- Maximum pair degree eight: absorb at least one pair at every degree-eight vertex. -/
def H1 : Prop := ∀ (L M : Finset Block), Setup L → Peeled L M →
    (∀ v, degree M v ≤ 8) → (∃ v, degree M v = 8) →
    ∃ C : Assignment, Valid M C ∧ large M ⊆ C.image Prod.fst ∧ Ready M C

/-- Maximum pair degree nine: color the peeled core `M` directly. -/
def H2 : Prop := ∀ (L M : Finset Block), Setup L → Peeled L M → (∃ v, degree M v = 9) →
    ∃ c : M → Fin 12, ∀ A B : M, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro h₁ h₂ L hsize hlin hcov hmax hquad hlo hlargeLo hlargeHi hfull hnoFour hfive hcore
  have setup : Setup L :=
    ⟨hsize, hlin, hcov, hmax, hquad, hlo, hlargeLo, hlargeHi, hfull, hnoFour, hfive, hcore⟩
  obtain ⟨S, hSL, hlargeS, hSdeg, _⟩ := hcore
  obtain ⟨M, hML, hSM, hMdeg, hext⟩ := E19H2Core.exists_maximal_peeled_core L S hSL hSdeg
  have hLM : large L ⊆ M := fun b hb =>
    hSM (hlargeS b (mem_filter.mp hb).1 (mem_filter.mp hb).2)
  have hp : Peeled L M := ⟨hML, hLM, hMdeg⟩
  have hLargeEq : large M = large L := by
    apply Subset.antisymm
    · exact filter_subset_filter _ hML
    · intro b hb
      exact mem_filter.mpr ⟨hLM hb, (mem_filter.mp hb).2⟩
  have hbound (v : Fin 12) : degree M v ≤ 9 :=
    (card_le_card (filter_subset_filter _ hML)).trans
      (E19H3R1Analytic.deg_L2_le_9_of_full_support_12 L hsize hlin hcov hfull v)
  by_cases h9 : ∃ v, degree M v = 9
  · exact hext (h₂ L M setup hp h9)
  have hcertificate : ∃ C : Assignment, Valid M C ∧ large M ⊆ C.image Prod.fst ∧ Ready M C := by
    have h8le (v : Fin 12) : degree M v ≤ 8 := by
      have := hbound v
      have hne : degree M v ≠ 9 := fun h => h9 ⟨v, h⟩
      omega
    by_cases h8 : ∃ v, degree M v = 8
    · exact h₁ L M setup hp h8le h8
    have hcolor : ∃ c : ↑(large M) → Fin 5,
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
      rw [hLargeEq]
      exact setup.five
    obtain ⟨c, hc⟩ := hcolor
    obtain ⟨C, hC, hcover⟩ := start M c hc
    refine ⟨C, hC, hcover, fun v => ?_, fun v hv => (h9 ⟨v, hv⟩).elim⟩
    rw [residual_degree]
    have hb := h8le v
    have hn : degree M v ≠ 8 := fun h => h8 ⟨v, h⟩
    have hs := card_le_card (sdiff_subset (s := M.filter fun e => e.card = 2 ∧ v ∈ e)
      (t := C.image Prod.fst))
    have hsmall : degree M v ≤ 7 := by omega
    exact hs.trans hsmall
  obtain ⟨C, hC, hcover, hr⟩ := hcertificate
  exact hext (finish L M hML hsize hlin hcov hfull C hC hcover hr)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
