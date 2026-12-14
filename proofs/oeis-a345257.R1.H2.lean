import OMAReductions.R_oeis_a345257_R1
import Mathlib

/-! The first pair of blocks gives a linear equation for the win probability. -/

-- Credit: @saphitv for the measurability proof from the first hypothesis.
-- Reference: On Levine’s notorious hat puzzle, Section 2.1, https://arxiv.org/abs/1407.4711.

open OMA.S_oeis_a345257 MeasureTheory Measure Set Finset
open scoped ENNReal

private lemma measurable_code (j : ℕ) : Measurable (fun h : Hats => blockCode h j) := by
  have digit (i w : ℕ) : Measurable (fun h : Hats => if h i then w else 0) :=
    (measurable_of_countable (fun b : Bool => if b then w else 0)).comp
      (measurable_pi_apply i)
  exact ((digit (3 * j) 1).add (digit (3 * j + 1) 2)).add (digit (3 * j + 2) 4)

private lemma measurable_mixed (j : ℕ) : MeasurableSet {h : Hats | mixedBlock h j} :=
  ((measurableSet_singleton 0).preimage (measurable_code j)).compl.inter
    ((measurableSet_singleton 7).preimage (measurable_code j)).compl

private lemma measurable_strategy : Measurable tiefenbruck := by
  classical
  let E : Set Hats := {h | ∃ j, mixedBlock h j}
  have hE : MeasurableSet E := by
    have heq : E = ⋃ j, {h : Hats | mixedBlock h j} := by ext h; simp [E]
    rw [heq]
    exact MeasurableSet.iUnion measurable_mixed
  have hval (j : ℕ) :
      Measurable (fun h : E => 3 * j + positionInBlock (blockCode h.val j)) :=
    (measurable_of_countable (fun q : ℕ => 3 * j + positionInBlock q)).comp
      ((measurable_code j).comp measurable_subtype_coe)
  have htest (j : ℕ) : MeasurableSet {h : E | mixedBlock h.val j} :=
    (measurable_mixed j).preimage measurable_subtype_coe
  have hfirst :
      Measurable (fun h : E =>
        3 * Nat.find h.property + positionInBlock (blockCode h.val (Nat.find h.property))) :=
    Measurable.find hval htest Subtype.property
  exact hfirst.dite measurable_const hE

private abbrev Block := Fin 3 → Bool

private noncomputable def coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

private instance : IsProbabilityMeasure coin := by
  unfold coin
  infer_instance

private noncomputable def blockLaw : Measure Block :=
  Measure.infinitePi (fun _ : Fin 3 => coin)

private instance : IsProbabilityMeasure hatLaw := by
  change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => coin))
  infer_instance

private instance : IsProbabilityMeasure blockLaw := by
  unfold blockLaw
  infer_instance

private def joinHats : Block × Hats ≃ᵐ Hats :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 3 ⊕ ℕ => Bool)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : ℕ => Bool) (finSumNatEquiv 3))

private lemma join_head (b : Block) (u : Hats) (i : Fin 3) :
    joinHats (b, u) i = b i := by
  simp [joinHats, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  rfl

private lemma join_tail (b : Block) (u : Hats) (i : ℕ) :
    joinHats (b, u) (3 + i) = u i := by
  simp [joinHats, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  rfl

private lemma map_split :
    (blockLaw.prod hatLaw).map joinHats = hatLaw := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 3 ⊕ ℕ => Bool)
  have he : (blockLaw.prod hatLaw).map e.symm =
      Measure.infinitePi (fun _ : Fin 3 ⊕ ℕ => coin) := by
    apply Measure.eq_infinitePi
    intro s t ht
    have hpre : e.symm ⁻¹' ((s : Set (Fin 3 ⊕ ℕ)).pi t) =
        ((s.toLeft : Set (Fin 3)).pi (fun i => t (.inl i))) ×ˢ
          ((s.toRight : Set ℕ).pi (fun i => t (.inr i))) := by
      ext ⟨b, u⟩
      constructor
      · intro h
        exact ⟨fun i hi => h (.inl i) (Finset.mem_toLeft.mp hi),
          fun i hi => h (.inr i) (Finset.mem_toRight.mp hi)⟩
      · rintro ⟨hb, hu⟩ i hi
        cases i with
        | inl i => exact hb i (Finset.mem_toLeft.mpr hi)
        | inr i => exact hu i (Finset.mem_toRight.mpr hi)
    rw [Measure.map_apply e.symm.measurable (.pi s.countable_toSet (by simp)),
      hpre, Measure.prod_prod]
    change (Measure.infinitePi (fun _ : Fin 3 => coin)) _ *
        (Measure.infinitePi (fun _ : ℕ => coin)) _ = _
    rw [Measure.infinitePi_pi _ (fun i hi => ht _),
      Measure.infinitePi_pi _ (fun i hi => ht _)]
    exact (Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight s (fun i => coin (t i))).symm
  change (blockLaw.prod hatLaw).map
    (MeasurableEquiv.piCongrLeft (fun _ : ℕ => Bool) (finSumNatEquiv 3) ∘ e.symm) = hatLaw
  rw [← Measure.map_map (MeasurableEquiv.measurable _) e.symm.measurable, he]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => coin) (finSumNatEquiv 3)

private lemma coin_single (b : Bool) : coin {b} = 1 / 2 := by
  unfold coin
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]
  norm_num

private lemma block_single (b : Block) : blockLaw {b} = 1 / 8 := by
  have he : ({b} : Set Block) = (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).pi
      (fun i => {b i}) := by ext f; simp [funext_iff]
  rw [he, blockLaw, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp_rw [coin_single]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_pow, ENNReal.toReal_div]

private lemma prepend_law : hatLaw =
    Measure.sum (fun b : Block => (1 / 8 : ℝ≥0∞) • hatLaw.map (fun u => joinHats (b, u))) := by
  have hb : blockLaw = Measure.sum (fun b : Block => (1 / 8 : ℝ≥0∞) • Measure.dirac b) := by
    simpa only [block_single] using (Measure.sum_smul_dirac blockLaw).symm
  calc
    hatLaw = (blockLaw.prod hatLaw).map joinHats := map_split.symm
    _ = _ := by
      rw [hb, Measure.prod_sum_left, Measure.map_sum joinHats.measurable.aemeasurable]
      congr 1
      funext b
      have hm : Measurable (Prod.mk b : Hats → Block × Hats) :=
        measurable_const.prodMk measurable_id
      rw [Measure.prod_smul_left, Measure.dirac_prod, Measure.map_smul,
        Measure.map_map joinHats.measurable hm]
      rfl

private def headCode (b : Block) : ℕ :=
  (if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 4 else 0)

private abbrev Mixed (b : Block) : Prop := headCode b ≠ 0 ∧ headCode b ≠ 7

private lemma head_code (b : Block) (u : Hats) : blockCode (joinHats (b, u)) 0 = headCode b := by
  unfold blockCode headCode
  simp only [mul_zero, zero_add]
  have h0 : joinHats (b, u) 0 = b 0 := join_head b u (0 : Fin 3)
  have h1 : joinHats (b, u) 1 = b 1 := join_head b u (1 : Fin 3)
  have h2 : joinHats (b, u) 2 = b 2 := join_head b u (2 : Fin 3)
  rw [h0, h1, h2]

private lemma tail_code (b : Block) (u : Hats) (j : ℕ) :
    blockCode (joinHats (b, u)) (j + 1) = blockCode u j := by
  unfold blockCode
  rw [show 3 * (j + 1) = 3 + 3 * j by omega,
    show 3 + 3 * j + 1 = 3 + (3 * j + 1) by omega,
    show 3 + 3 * j + 2 = 3 + (3 * j + 2) by omega]
  simp only [join_tail]

private lemma hi_bound : ∀ b : Block, positionInBlock (headCode b) < 3 := by decide +kernel

private def headPick (b : Block) : Fin 3 := ⟨positionInBlock (headCode b), hi_bound b⟩

private lemma same_of_mono : ∀ (b : Block) (i : Fin 3), ¬ Mixed b → b i = b 0 := by decide +kernel

private lemma pick_of_mixed (b : Block) (u : Hats) (hb : Mixed b) :
    tiefenbruck (joinHats (b, u)) = headPick b := by
  classical
  have hz : mixedBlock (joinHats (b, u)) 0 := by simpa [mixedBlock, head_code] using hb
  have he : ∃ n, mixedBlock (joinHats (b, u)) n := ⟨0, hz⟩
  have hfind : Nat.find he = 0 := (Nat.find_eq_iff he).mpr ⟨hz, by simp⟩
  simp [tiefenbruck, he, hfind, head_code, headPick]

private lemma pick_of_mono (b : Block) (u : Hats) (hb : ¬ Mixed b)
    (hu : ∃ n, mixedBlock u n) : tiefenbruck (joinHats (b, u)) = 3 + tiefenbruck u := by
  classical
  have hn : ¬ mixedBlock (joinHats (b, u)) 0 := by simpa [mixedBlock, head_code] using hb
  have hs (n : ℕ) : mixedBlock (joinHats (b, u)) (n+1) ↔ mixedBlock u n := by
    simp only [mixedBlock, tail_code]
  have he : ∃ n, mixedBlock (joinHats (b, u)) n := ⟨_, (hs _).2 (Nat.find_spec hu)⟩
  have hfind : Nat.find he = Nat.find hu + 1 := by
    refine (Nat.find_eq_iff he).mpr ⟨(hs _).2 (Nat.find_spec hu), fun n hnlt => ?_⟩
    cases n with
    | zero => exact hn
    | succ n => exact fun hm => Nat.find_min hu (by omega) ((hs _).1 hm)
  simp only [tiefenbruck, he, hu, dif_pos, hfind, tail_code]
  omega

private def noneMixed : Set Hats := {u | ¬ ∃ j, mixedBlock u j}

private lemma measurable_none : MeasurableSet noneMixed := by
  have he : noneMixed = (⋃ j, {u : Hats | mixedBlock u j})ᶜ := by
    ext u
    simp [noneMixed]
  rw [he]
  exact (MeasurableSet.iUnion measurable_mixed).compl

private lemma block_count (P : Block → Prop) [DecidablePred P] :
    blockLaw {b | P b} = ((Finset.univ.filter P).card : ℝ≥0∞) / 8 := by
  have h := Measure.sum_smul_dirac blockLaw
  have hs : MeasurableSet {b | P b} := (Set.to_countable _).measurableSet
  conv_lhs => rw [← h]
  rw [Measure.sum_apply _ hs, tsum_fintype]
  simp only [block_single, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs,
    Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  simp [div_eq_mul_inv]

private lemma none_null : hatLaw noneMixed = 0 := by
  have hpre : joinHats ⁻¹' noneMixed =
      {b : Block | ¬ Mixed b} ×ˢ noneMixed := by
    ext ⟨b, u⟩
    change (¬ ∃ j, mixedBlock (joinHats (b, u)) j) ↔ (¬ Mixed b) ∧ (¬ ∃ j, mixedBlock u j)
    push Not
    constructor
    · intro h
      exact ⟨by simpa [mixedBlock, head_code] using h 0,
        fun j => by simpa [mixedBlock, tail_code] using h (j+1)⟩
    · rintro ⟨hb, hu⟩ (j | j)
      · simpa [mixedBlock, head_code] using hb
      · simpa [mixedBlock, tail_code] using hu j
  have hc : blockLaw {b : Block | ¬ Mixed b} = 1 / 4 := by
    rw [block_count, show (Finset.univ.filter (fun b : Block => ¬ Mixed b)).card = 2 by decide +kernel]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div]
  have hr : hatLaw noneMixed = (1 / 4 : ℝ≥0∞) * hatLaw noneMixed := by
    conv_lhs => rw [← map_split]
    rw [Measure.map_apply joinHats.measurable measurable_none, hpre, Measure.prod_prod, hc]
  have hr' := congrArg ENNReal.toReal hr
  rw [ENNReal.toReal_mul] at hr'
  norm_num at hr'
  have : (hatLaw noneMixed).toReal = 0 := by linarith
  exact ((ENNReal.toReal_eq_zero_iff _).mp this).resolve_right (measure_ne_top _ _)

private noncomputable abbrev pairLaw := hatLaw.prod hatLaw

private def LeftWhite : Set (Hats × Hats) :=
  {p | p.1 (tiefenbruck p.2) = true}

private def RightWhite : Set (Hats × Hats) :=
  {p | p.2 (tiefenbruck p.1) = true}

private def Win : Set (Hats × Hats) := LeftWhite ∩ RightWhite

private lemma measurable_left : MeasurableSet LeftWhite := by
  have h : Measurable (fun q : Hats × ℕ => q.1 q.2) :=
    measurable_from_prod_countable_left (fun i => measurable_pi_apply i)
  exact (measurableSet_singleton true).preimage
    (h.comp (measurable_fst.prodMk (measurable_strategy.comp measurable_snd)))

private lemma measurable_right : MeasurableSet RightWhite :=
  measurable_left.preimage measurable_swap

private lemma measurable_win : MeasurableSet Win := measurable_left.inter measurable_right

private lemma white_at (n : ℕ) : hatLaw {u | u n = true} = 1 / 2 := by
  have h : hatLaw.map (fun u : Hats => u n) = coin :=
    Measure.infinitePi_map_eval _ n
  rw [← coin_single true, ← h, Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton _)]
  rfl

private lemma left_prob : pairLaw LeftWhite = 1 / 2 := by
  rw [Measure.prod_apply_symm measurable_left]
  change (∫⁻ y, hatLaw {x | x (tiefenbruck y) = true} ∂hatLaw) = _
  simp_rw [white_at]
  simp

private lemma right_prob : pairLaw RightWhite = 1 / 2 := by
  rw [Measure.prod_apply measurable_right]
  change (∫⁻ x, hatLaw {y | y (tiefenbruck x) = true} ∂hatLaw) = _
  simp_rw [white_at]
  simp

private def after (b : Block × Block) : Hats × Hats → Hats × Hats :=
  Prod.map (fun u => joinHats (b.1, u)) (fun u => joinHats (b.2, u))

private lemma law_of_head_pairs (S : Set (Hats × Hats)) (hs : MeasurableSet S) :
    pairLaw S = ∑ b : Block × Block, (1 / 64 : ℝ≥0∞) * pairLaw (after b ⁻¹' S) := by
  let cons (b : Block) := fun u : Hats => joinHats (b, u)
  let μ (b : Block) := (1 / 8 : ℝ≥0∞) • hatLaw.map (cons b)
  have hc (b : Block) : Measurable (cons b) :=
    joinHats.measurable.comp (measurable_const.prodMk measurable_id)
  let _ (b : Block) : IsFiniteMeasure (hatLaw.map (cons b)) := inferInstance
  let _ (b : Block) : SFinite (μ b) := by
    exact inferInstanceAs (SFinite ((1 / 8 : ℝ≥0∞) • hatLaw.map (cons b)))
  have he : pairLaw = Measure.sum (fun b : Block × Block => (μ b.1).prod (μ b.2)) := by
    change hatLaw.prod hatLaw = _
    rw [prepend_law, Measure.prod_sum]
  nth_rewrite 1 [he]
  rw [Measure.sum_apply _ hs, tsum_fintype]
  apply Finset.sum_congr rfl
  intro b hb
  change (((1 / 8 : ℝ≥0∞) • hatLaw.map (cons b.1)).prod
    ((1 / 8 : ℝ≥0∞) • hatLaw.map (cons b.2))) S = _
  rw [Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.map_prod_map _ _ (hc b.1) (hc b.2),
    Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_apply ((hc b.1).prodMap (hc b.2)) hs, ← mul_assoc]
  congr 1
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]

private abbrev BothMono (b : Block × Block) : Prop := ¬ Mixed b.1 ∧ ¬ Mixed b.2

private abbrev WinAtHead (b : Block × Block) : Prop :=
  Mixed b.1 ∧ Mixed b.2 ∧ b.1 (headPick b.2) = true ∧ b.2 (headPick b.1) = true

private abbrev OneCheck (b : Block × Block) : Prop :=
  (Mixed b.1 ∧ ¬ Mixed b.2 ∧ b.2 0 = true) ∨
    (¬ Mixed b.1 ∧ Mixed b.2 ∧ b.1 0 = true)

private lemma win_by_heads (b : Block × Block) :
    pairLaw (after b ⁻¹' Win) =
      (if BothMono b then pairLaw Win else 0) +
      (if WinAtHead b then 1 else 0) + (if OneCheck b then 1 / 2 else 0) := by
  classical
  have hex : ∀ᵐ u ∂hatLaw, ∃ j, mixedBlock u j := by
    rw [ae_iff]
    exact none_null
  have hleft := (measurePreserving_fst (μ := hatLaw) (ν := hatLaw)).quasiMeasurePreserving.ae hex
  have hright := (measurePreserving_snd (μ := hatLaw) (ν := hatLaw)).quasiMeasurePreserving.ae hex
  by_cases ha : Mixed b.1
  · by_cases hb : Mixed b.2
    · have he : after b ⁻¹' Win = {u | b.1 (headPick b.2) = true ∧ b.2 (headPick b.1) = true} := by
        ext u
        simp only [Set.mem_preimage, after, Prod.map_fst, Prod.map_snd, Win, LeftWhite, RightWhite,
          Set.mem_inter_iff, Set.mem_ofPred_eq, pick_of_mixed _ _ ha, pick_of_mixed _ _ hb, join_head]
      rw [he]
      by_cases hw : b.1 (headPick b.2) = true ∧ b.2 (headPick b.1) = true <;> simp [BothMono, WinAtHead, OneCheck, ha, hb, hw]
    · have he : after b ⁻¹' Win =ᵐ[pairLaw] {u | u ∈ LeftWhite ∧ b.2 0 = true} := by
        filter_upwards [hright] with u hu
        apply propext
        show ((after b u) ∈ Win) ↔ u ∈ LeftWhite ∧ b.2 0 = true
        simp only [after, Prod.map_fst, Prod.map_snd, Win, LeftWhite, RightWhite, Set.mem_inter_iff,
          Set.mem_ofPred_eq, pick_of_mixed _ _ ha, pick_of_mono _ _ hb hu, join_head, join_tail,
          same_of_mono _ _ hb]
      rw [MeasureTheory.measure_congr he]
      by_cases hw : b.2 0 = true <;> simp [BothMono, WinAtHead, OneCheck, ha, hb, hw, left_prob]
  · by_cases hb : Mixed b.2
    · have he : after b ⁻¹' Win =ᵐ[pairLaw] {u | u ∈ RightWhite ∧ b.1 0 = true} := by
        filter_upwards [hleft] with u hu
        apply propext
        show ((after b u) ∈ Win) ↔ u ∈ RightWhite ∧ b.1 0 = true
        simp only [after, Prod.map_fst, Prod.map_snd, Win, LeftWhite, RightWhite, Set.mem_inter_iff,
          Set.mem_ofPred_eq, pick_of_mixed _ _ hb, pick_of_mono _ _ ha hu, join_head, join_tail,
          same_of_mono _ _ ha, and_comm]
      rw [MeasureTheory.measure_congr he]
      by_cases hw : b.1 0 = true <;> simp [BothMono, WinAtHead, OneCheck, ha, hb, hw, right_prob]
    · have he : after b ⁻¹' Win =ᵐ[pairLaw] Win := by
        filter_upwards [hleft, hright] with u hu hv
        apply propext
        show ((after b u) ∈ Win) ↔ u ∈ Win
        simp only [after, Prod.map_fst, Prod.map_snd, Win, LeftWhite, RightWhite, Set.mem_inter_iff,
          Set.mem_ofPred_eq, pick_of_mono _ _ ha hu, pick_of_mono _ _ hb hv, join_tail]
      rw [MeasureTheory.measure_congr he]
      simp [BothMono, WinAtHead, OneCheck, ha, hb]

private lemma count_heads (P : Block × Block → Prop) [DecidablePred P] (v : ℝ≥0∞) :
    (∑ b : Block × Block, (1 / 64 : ℝ≥0∞) * (if P b then v else 0)) =
      ((Finset.univ.filter P).card : ℝ≥0∞) * ((1 / 64 : ℝ≥0∞) * v) := by
  simp_rw [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  simp

theorem OMA.solution : OMA.R_oeis_a345257_R1.H2 := by
  change pairLaw Win = 7 / 20
  let p := pairLaw Win
  have hp : p ≠ ⊤ := measure_ne_top _ _
  have he : p = 4 * ((1 / 64) * p) + 15 * ((1 / 64) * 1) + 12 * ((1 / 64) * (1 / 2)) := by
    change pairLaw Win = _
    rw [law_of_head_pairs Win measurable_win]
    simp_rw [win_by_heads, mul_add, Finset.sum_add_distrib]
    rw [count_heads BothMono, count_heads WinAtHead, count_heads OneCheck]
    have h1 : (Finset.univ.filter BothMono).card = 4 := by decide +kernel
    have h2 : (Finset.univ.filter WinAtHead).card = 15 := by decide +kernel
    have h3 : (Finset.univ.filter OneCheck).card = 12 := by decide +kernel
    simp only [h1, h2, h3, Nat.cast_ofNat, p]
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add, ENNReal.toReal_add] at hr
  · simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at hr
    change p = _
    apply (ENNReal.toReal_eq_toReal_iff' hp (by finiteness)).mp
    norm_num [ENNReal.toReal_div]
    linarith
  all_goals finiteness
