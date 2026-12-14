import OMAStatements.S_mo_352928

open OMA.S_mo_352928

namespace OMA.P_mo_352928

open MeasureTheory
open scoped ENNReal

theorem atom_eq {μ : Measure (AddCircle (1 : ℝ))} (g : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ))
    (h : Measure.map g μ = μ) (y : AddCircle (1 : ℝ)) : μ {g y} = μ {y} := by
  have : (Measure.map g μ) {g y} = μ {g y} := by rw [h]
  rw [← this, Measure.map_apply g.continuous.measurable (measurableSet_singleton _)]
  congr 1
  ext z
  simp [g.injective.eq_iff]

end OMA.P_mo_352928

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_352928.main := by
  intro ι f
  constructor
  · rintro ⟨s, hs, hne, hinv⟩
    set t := hs.toFinset with ht
    have hcard0 : (t.card : ℝ≥0∞) ≠ 0 := by
      have : t.Nonempty := hs.toFinset_nonempty.mpr hne
      exact_mod_cast this.card_pos.ne'
    have hcardT : (t.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    let μ : Measure (AddCircle (1 : ℝ)) :=
      ((t.card : ℝ≥0∞)⁻¹) • ∑ y ∈ t, Measure.dirac y
    have happ : ∀ A, μ A = (t.card : ℝ≥0∞)⁻¹ * ∑ y ∈ t, Measure.dirac y A := by
      intro A
      simp [μ]
    refine ⟨μ, ⟨?_⟩, ?_, ?_⟩
    · rw [happ]
      simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, nsmul_eq_mul,
        mul_one]
      exact ENNReal.inv_mul_cancel hcard0 hcardT
    · intro i
      ext A hA
      rw [Measure.map_apply (f i).continuous.measurable hA, happ, happ]
      congr 1
      have himg : t.image (f i) = t := by
        apply Finset.coe_injective
        rw [Finset.coe_image, ht, Set.Finite.coe_toFinset, hinv i]
      calc ∑ y ∈ t, Measure.dirac y ((f i) ⁻¹' A)
          = ∑ y ∈ t, Measure.dirac (f i y) A := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Measure.dirac_apply' _ (hA.preimage (f i).continuous.measurable),
              Measure.dirac_apply' _ hA]
            rfl
        _ = ∑ y ∈ t.image (f i), Measure.dirac y A := by
            rw [Finset.sum_image (fun a _ b _ hab => (f i).injective hab)]
        _ = ∑ y ∈ t, Measure.dirac y A := by rw [himg]
    · obtain ⟨x, hx⟩ := hne
      have hxt : x ∈ t := by rw [ht, Set.Finite.mem_toFinset]; exact hx
      refine ⟨x, ?_⟩
      rw [happ]
      apply ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hcardT)
      refine (lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < Measure.dirac x {x})
        (Finset.single_le_sum (f := fun y => Measure.dirac y {x}) (fun _ _ => bot_le) hxt)).ne'
  · rintro ⟨μ, hμ, hinv, x, hx⟩
    set c := μ {x} with hc
    refine ⟨{y | c ≤ μ {y}}, ?_, ⟨x, show c ≤ μ {x} from le_rfl⟩, ?_⟩
    · by_contra hinf
      have hc0 : c ≠ 0 := hx.ne'
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hc0 (ENNReal.one_ne_top)
      obtain ⟨t, hts, htc⟩ := Set.Infinite.exists_subset_card_eq hinf n
      have h1 : (n : ℝ≥0∞) * c ≤ μ (t : Set (AddCircle (1 : ℝ))) := by
        rw [← sum_measure_singleton, ← htc]
        calc (t.card : ℝ≥0∞) * c = ∑ _y ∈ t, c := by simp
          _ ≤ ∑ y ∈ t, μ {y} := Finset.sum_le_sum fun y hy => hts hy
      have h2 : μ (t : Set (AddCircle (1 : ℝ))) ≤ 1 := prob_le_one
      exact absurd (lt_of_lt_of_le hn (h1.trans h2)) (lt_irrefl _)
    · intro i
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        show c ≤ μ {f i z}
        rw [OMA.P_mo_352928.atom_eq (f i) (hinv i)]
        exact hz
      · intro hy
        refine ⟨(f i).symm y, ?_, by simp⟩
        show c ≤ μ {(f i).symm y}
        rw [← OMA.P_mo_352928.atom_eq (f i) (hinv i), Homeomorph.apply_symm_apply]
        exact hy
