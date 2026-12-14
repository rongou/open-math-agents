import OMAStatements.S_mo_446786
open OMA.S_mo_446786
open Set MeasureTheory
open scoped ENNReal

namespace MOCounter

abbrev Pattern := ℕ → ZMod 2
abbrev Codes := ℕ → Pattern

noncomputable def testBit (p : Prop) : ZMod 2 := by
  classical
  exact if p then 1 else 0

lemma open_test_pattern {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : @MeasurableSet X (borel X) A) :
    ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧
      ∃ B : Set Pattern, MeasurableSet B ∧
        A = (fun x n => testBit (x ∈ U n)) ⁻¹' B := by
  classical
  change MeasurableSpace.GenerateMeasurable {s : Set X | IsOpen s} A at hA
  induction hA with
  | basic A hA =>
    refine ⟨fun _ => A, fun _ => hA, {p | p 0 = 1}, ?_, ?_⟩
    · exact (measurableSet_singleton (1 : ZMod 2)).preimage (measurable_pi_apply 0)
    · ext x
      by_cases hx : x ∈ A <;> simp [testBit, hx]
  | empty => exact ⟨fun _ => ∅, fun _ => isOpen_empty, ∅, MeasurableSet.empty, rfl⟩
  | compl A hA ih =>
    obtain ⟨U, hU, B, hB, h⟩ := ih
    exact ⟨U, hU, Bᶜ, hB.compl, congrArg Set.compl h⟩
  | iUnion A hA ih =>
    choose U hU B hB h using ih
    refine ⟨fun k => U k.unpair.1 k.unpair.2, fun _ => hU _ _,
      ⋃ i, (fun p j => p (Nat.pair i j)) ⁻¹' B i, ?_, ?_⟩
    · exact MeasurableSet.iUnion (fun i =>
        (hB i).preimage (measurable_pi_lambda _ (fun j => measurable_pi_apply (Nat.pair i j))))
    · ext x
      simp only [mem_iUnion, mem_preimage, Nat.unpair_pair]
      exact exists_congr (fun i => Iff.of_eq (congrArg (fun s : Set X => x ∈ s) (h i)))

lemma countable_open_basis :
    ∃ V : ℕ → Set Codes, (∀ n, IsOpen (V n)) ∧
      ∀ U : Set Codes, IsOpen U → ∀ x ∈ U, ∃ n, x ∈ V n ∧ V n ⊆ U := by
  obtain ⟨b, hb, _, hbas⟩ := TopologicalSpace.exists_countable_basis Codes
  have hn : b.Nonempty := by
    obtain ⟨v, hv, _, _⟩ := hbas.exists_subset_of_mem_open (mem_univ (0 : Codes)) isOpen_univ
    exact ⟨v, hv⟩
  obtain ⟨V, rfl⟩ := hb.exists_eq_range hn
  refine ⟨V, fun n => hbas.isOpen (mem_range_self n), ?_⟩
  intro U hU x hx
  obtain ⟨v, ⟨n, rfl⟩, hxn, hnU⟩ := hbas.exists_subset_of_mem_open hx hU
  exact ⟨n, hxn, hnU⟩

abbrev Index := Codes → ZMod 2
abbrev BorelPattern := {B : Set Pattern // MeasurableSet B}

noncomputable def counterIndex (B : BorelPattern) : Index :=
  fun c => testBit (c 0 ∈ B.1)

lemma counterIndex_injective : Function.Injective counterIndex := by
  classical
  intro B D h
  apply Subtype.ext
  ext p
  have hp := congrFun h (fun _ => p)
  by_cases hb : p ∈ B.1 <;> by_cases hd : p ∈ D.1 <;>
    simp_all [counterIndex, testBit]

lemma diagonal_counterexample {I : Type*} [TopologicalSpace I]
    (embed : BorelPattern → I) (hembed : Function.Injective embed) :
    ∃ E : Set (I × Codes),
      (∀ i : I, @MeasurableSet Codes (borel Codes) ((fun x => (i, x)) ⁻¹' E)) ∧
      ¬ @MeasurableSet (I × Codes) (borel (I × Codes)) E := by
  classical
  obtain ⟨V, hV, hbas⟩ := countable_open_basis
  let eval : Codes → Codes → Pattern := fun c x n =>
    testBit (∃ k, c n k = 1 ∧ x ∈ V k)
  have hm : Measurable (fun c => eval c c) := by
    refine measurable_pi_lambda _ (fun n => ?_)
    change Measurable (fun c : Codes => testBit (∃ k, c n k = 1 ∧ c ∈ V k))
    unfold testBit
    apply Measurable.ite _ measurable_const measurable_const
    have hs : {c : Codes | ∃ k, c n k = 1 ∧ c ∈ V k} =
        ⋃ k, {c : Codes | c n k = 1} ∩ V k := by ext c; simp
    rw [hs]
    exact MeasurableSet.iUnion (fun k =>
      ((measurableSet_singleton (1 : ZMod 2)).preimage
        ((measurable_pi_apply k).comp (measurable_pi_apply n))).inter (hV k).measurableSet)
  let E : Set (I × Codes) := {p | ∃ B : BorelPattern,
    embed B = p.1 ∧ eval p.2 p.2 ∉ B.1}
  refine ⟨E, ?_, ?_⟩
  · intro i
    have hbc : (inferInstance : MeasurableSpace Codes) = borel Codes := BorelSpace.measurable_eq
    rw [← hbc]
    by_cases hi : ∃ B, embed B = i
    · obtain ⟨B, hB⟩ := hi
      have hset : (fun x : Codes => (i, x)) ⁻¹' E = (fun c => eval c c) ⁻¹' B.1ᶜ := by
        ext c
        change (∃ D : BorelPattern, embed D = i ∧ eval c c ∉ D.1) ↔ eval c c ∉ B.1
        constructor
        · rintro ⟨D, hD, hc⟩
          rwa [hembed (hD.trans hB.symm)] at hc
        · exact fun hc => ⟨B, hB, hc⟩
      rw [hset]
      exact B.2.compl.preimage hm
    · have hset : (fun x : Codes => (i, x)) ⁻¹' E = ∅ := by
        ext c
        exact ⟨fun ⟨B, hB, _⟩ => (hi ⟨B, hB⟩).elim, False.elim⟩
      rw [hset]
      exact MeasurableSet.empty
  · intro hE
    obtain ⟨U, hU, B, hB, hEq⟩ := open_test_pattern hE
    let i := embed ⟨B, hB⟩
    let W : ℕ → Set Codes := fun n => (fun x => (i, x)) ⁻¹' U n
    have hW : ∀ n, IsOpen (W n) := fun n =>
      (hU n).preimage (continuous_const.prodMk continuous_id)
    let c : Codes := fun n k => if V k ⊆ W n then 1 else 0
    have hc (x : Codes) (n : ℕ) :
        (∃ k, c n k = 1 ∧ x ∈ V k) ↔ (i, x) ∈ U n := by
      change (∃ k, (if V k ⊆ W n then (1 : ZMod 2) else 0) = 1 ∧ x ∈ V k) ↔ x ∈ W n
      constructor
      · rintro ⟨k, hk, hx⟩
        split at hk
        · exact ‹V k ⊆ W n› hx
        · exact (zero_ne_one hk).elim
      · intro hx
        obtain ⟨k, hk, hsub⟩ := hbas _ (hW n) x hx
        exact ⟨k, if_pos hsub, hk⟩
    have heval : eval c c = fun n => testBit ((i, c) ∈ U n) := by
      funext n
      simp only [eval, hc]
    have hmem : (i, c) ∈ E ↔ eval c c ∈ B := by
      rw [heval]
      exact Iff.of_eq (congrArg (fun T : Set (I × Codes) => (i, c) ∈ T) hEq)
    have hnmem : (i, c) ∈ E ↔ eval c c ∉ B := by
      change (∃ D : BorelPattern, embed D = i ∧ eval c c ∉ D.1) ↔ eval c c ∉ B
      constructor
      · rintro ⟨D, hD, hc⟩
        have he : D = ⟨B, hB⟩ := hembed hD
        rwa [he] at hc
      · exact fun hc => ⟨⟨B, hB⟩, rfl, hc⟩
    tauto

lemma sections_locallyBorel {I C : Type*} [TopologicalSpace I] [DiscreteTopology I]
    [TopologicalSpace C] {μ : @Measure (I × C) (borel (I × C))}
    (hreg : @Measure.Regular (I × C) (borel (I × C)) _ μ)
    (hpos : @Measure.IsOpenPosMeasure (I × C) _ (borel (I × C)) μ) {E : Set (I × C)}
    (hE : ∀ i : I, @MeasurableSet C (borel C) ((fun x => (i, x)) ⁻¹' E)) :
    LocallyBorel μ E := by
  classical
  let _ : MeasurableSpace (I × C) := borel (I × C)
  let _ : BorelSpace (I × C) := ⟨rfl⟩
  let _ : MeasurableSpace C := borel C
  let _ : BorelSpace C := ⟨rfl⟩
  let _ := hreg
  let _ := hpos
  intro A hA hAf
  obtain ⟨U, hAU, hU, hUf⟩ :=
    Measure.OuterRegular.outerRegular hA ⊤ hAf
  let S : I → Set (I × C) := fun i => U ∩ Prod.fst ⁻¹' {i}
  have hS (i : I) : IsOpen (S i) :=
    hU.inter ((isOpen_discrete {i}).preimage continuous_fst)
  have hdis : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    change Disjoint (S i) (S j)
    rw [Set.disjoint_left]
    intro p hp hq
    have hi : p.1 = i := hp.2
    have hj : p.1 = j := hq.2
    exact hij (hi.symm.trans hj)
  have hcount : {i | 0 < μ (S i)}.Countable :=
    μ.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top
      (fun i => (hS i).measurableSet) hdis
      ((measure_mono (iUnion_subset (fun _ => inter_subset_left))).trans_lt hUf).ne
  have hset : E ∩ A = ⋃ i ∈ {i | 0 < μ (S i)},
      A ∩ (Prod.fst ⁻¹' {i} ∩ Prod.snd ⁻¹' ((fun x => (i, x)) ⁻¹' E)) := by
    ext p
    simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨he, ha⟩
      exact ⟨p.1, (hS p.1).measure_pos μ ⟨p, hAU ha, rfl⟩, ha, rfl, he⟩
    · rintro ⟨i, _, ha, hi, he⟩
      exact ⟨by simpa only [← hi, Prod.eta] using he, ha⟩
  rw [hset]
  exact MeasurableSet.biUnion hcount fun i _ =>
    hA.inter (((isOpen_discrete {i}).preimage continuous_fst).measurableSet.inter
      ((hE i).preimage continuous_snd.measurable))

end MOCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446786.main) := by
  classical
  intro h
  let I := ULift.{_} MOCounter.Index
  let _ : TopologicalSpace I := ⊥
  let _ : DiscreteTopology I := ⟨rfl⟩
  let _ : IsTopologicalAddGroup I :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  let X := I × MOCounter.Codes
  let Y := PUnit
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  let _ : MeasurableSpace (X × Y) := borel (X × Y)
  let _ : BorelSpace (X × Y) := ⟨rfl⟩
  let μ : Measure X := Measure.addHaar
  obtain ⟨E, hE, hNot⟩ :=
    MOCounter.diagonal_counterexample
      (fun B => (ULift.up (MOCounter.counterIndex B) : I))
      (fun _ _ he => MOCounter.counterIndex_injective (congrArg ULift.down he))
  have hloc : LocallyBorel μ E :=
    MOCounter.sections_locallyBorel (inferInstance : μ.Regular)
      (inferInstance : μ.IsOpenPosMeasure) hE
  have hf : LocallyBorel (0 : Measure Y) univ := by
    intro A hA _
    simpa only [univ_inter] using hA
  have hp := h X Y μ 0 0 (inferInstance : μ.Regular)
    (Measure.Regular.zero : (0 : Measure Y).Regular)
    (Measure.Regular.zero : (0 : Measure (X × Y)).Regular)
    (by intro K L _ _; simp) E univ hloc hf
  have hprod : MeasurableSet (E ×ˢ (univ : Set Y)) := by
    simpa only [inter_univ] using hp univ MeasurableSet.univ (by simp)
  have hcont : Continuous (fun x : X => (x, (PUnit.unit : Y))) :=
    continuous_id.prodMk continuous_const
  apply hNot
  convert hprod.preimage hcont.measurable using 1
  ext x
  simp
