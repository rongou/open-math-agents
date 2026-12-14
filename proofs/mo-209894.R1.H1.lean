import OMAReductions.R_mo_209894_R1
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Credit: @bigdegenenergy

Under CH there is a Sierpinski set (classical transfinite construction).
-/

open Cardinal MeasureTheory

lemma mo209894_card_measurable : #{t : Set ℝ | MeasurableSet t} ≤ 𝔠 := by
  obtain ⟨b, hb, hm⟩ := (inferInstance : MeasurableSpace.CountablyGenerated ℝ).isCountablyGenerated
  have hb' : #b ≤ 𝔠 := by
    haveI : Countable b := hb.to_subtype
    exact le_trans (Cardinal.mk_le_aleph0_iff.2 inferInstance) Cardinal.aleph0_le_continuum
  have := MeasurableSpace.cardinal_measurableSet_le_continuum hb'
  rw [← hm] at this
  exact this

lemma mo209894_sierpinski (hCH : Cardinal.mk ℝ = Cardinal.aleph 1) :
    ∃ s : Set ℝ, ¬ s.Countable ∧
      ∀ t : Set ℝ, t ⊆ s → ¬ t.Countable → MeasureTheory.volume t ≠ 0 := by
  let T := (Cardinal.aleph 1).ord.ToType
  have hT : #T = Cardinal.aleph 1 := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  have hcount : ∀ α : T, (Set.Iio α).Countable := fun α =>
    (Cardinal.countable_iff_lt_aleph_one _).2 (Cardinal.mk_Iio_toType_ord_lt α)
  let 𝒩 : Set (Set ℝ) := {t : Set ℝ | MeasurableSet t ∧ volume t = 0}
  have hN : #𝒩 ≤ #T := by
    rw [hT, ← hCH, Cardinal.mk_real]
    exact le_trans (Cardinal.mk_le_mk_of_subset (fun t ht => ht.1)) mo209894_card_measurable
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 hN
  haveI : Nonempty 𝒩 := ⟨⟨∅, MeasurableSet.empty, measure_empty⟩⟩
  let N : T → Set ℝ := fun a => (Function.invFun e a : 𝒩).1
  have hcov : ∀ M : Set ℝ, MeasurableSet M → volume M = 0 → ∃ a, N a = M := by
    intro M hM hM0
    refine ⟨e ⟨M, hM, hM0⟩, ?_⟩
    have := Function.leftInverse_invFun e.injective ⟨M, hM, hM0⟩
    simp only [N, this]
  have hNnull : ∀ a, volume (N a) = 0 := fun a => (Function.invFun e a).2.2
  have hex : ∀ (a : T) (g : ∀ b, b < a → ℝ), ∃ y : ℝ,
      (∀ b (h : b < a), y ≠ g b h) ∧ ∀ b, b < a → y ∉ N b := by
    intro a g
    let U : Set ℝ := (⋃ b ∈ Set.Iio a, N b) ∪ Set.range (fun b : Set.Iio a => g b.1 b.2)
    have hU : volume U = 0 := by
      apply measure_union_null
      · exact (measure_biUnion_null_iff (hcount a)).2 (fun i _ => hNnull i)
      · haveI : Countable (Set.Iio a) := (hcount a).to_subtype
        exact (Set.countable_range _).measure_zero _
    obtain ⟨y, hy⟩ : ∃ y, y ∉ U := by
      by_contra h
      push_neg at h
      have : U = Set.univ := Set.eq_univ_of_forall h
      rw [this] at hU
      simp at hU
    refine ⟨y, ?_, ?_⟩
    · intro b hb hyb
      exact hy (Or.inr ⟨⟨b, hb⟩, hyb.symm⟩)
    · intro b hb hyb
      exact hy (Or.inl (Set.mem_biUnion hb hyb))
  choose y hy using hex
  let x : T → ℝ := WellFounded.fix (wellFounded_lt (α := T)) (fun a ih => y a ih)
  have hxeq : ∀ a, x a = y a (fun b _ => x b) := fun a =>
    WellFounded.fix_eq (wellFounded_lt (α := T)) (fun a ih => y a ih) a
  have hx : ∀ a, (∀ b, b < a → x a ≠ x b) ∧ ∀ b, b < a → x a ∉ N b := by
    intro a
    have h := hy a (fun b _ => x b)
    rw [← hxeq a] at h
    exact h
  have hinj : Function.Injective x := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hx b).1 a h hab.symm
    · exact (hx a).1 b h hab
  refine ⟨Set.range x, ?_, ?_⟩
  · intro hc
    have h1 := (Cardinal.countable_iff_lt_aleph_one _).1 hc
    rw [Cardinal.mk_range_eq x hinj, hT] at h1
    exact lt_irrefl _ h1
  · intro t hts htc h0
    obtain ⟨M, htM, hMm, hM0⟩ := exists_measurable_superset_of_null h0
    obtain ⟨a, ha⟩ := hcov M hMm hM0
    have hsub : t ⊆ x '' Set.Iic a := by
      intro z hz
      obtain ⟨b, rfl⟩ := hts hz
      refine ⟨b, ?_, rfl⟩
      by_contra hb
      have hb' : a < b := not_le.1 hb
      apply (hx b).2 a hb'
      rw [ha]
      exact htM hz
    have hc2 : (x '' Set.Iic a).Countable := by
      rw [← Set.Iio_insert]
      exact ((hcount a).insert a).image x
    exact htc (hc2.mono hsub)

theorem OMA.solution : OMA.R_mo_209894_R1.H1 := by
  intro hCH
  exact mo209894_sierpinski hCH
