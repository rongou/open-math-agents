import OMAStatements.S_mo_116009

section

open MeasureTheory ProbabilityTheory

private lemma gaussianReal_zero_one_Ici_zero :
    gaussianReal 0 1 (Set.Ici (0 : ℝ)) = 1 / 2 := by
  have h0 : gaussianReal 0 1 ({0} : Set ℝ) = 0 := by
    have hne : (1 : NNReal) ≠ 0 := one_ne_zero
    rw [gaussianReal_of_var_ne_zero 0 hne, withDensity_apply _ (measurableSet_singleton 0)]
    simp
  have hsym : gaussianReal 0 1 (Set.Iio (0 : ℝ)) = gaussianReal 0 1 (Set.Ioi (0 : ℝ)) := by
    have hmap : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
      simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : NNReal)))
    calc
      gaussianReal 0 1 (Set.Iio (0 : ℝ))
          = ((gaussianReal 0 1).map (fun x : ℝ => -x)) (Set.Iio (0 : ℝ)) := by rw [hmap]
      _ = gaussianReal 0 1 ((fun x : ℝ => -x) ⁻¹' Set.Iio (0 : ℝ)) :=
          Measure.map_apply measurable_neg measurableSet_Iio
      _ = gaussianReal 0 1 (Set.Ioi (0 : ℝ)) := by
          have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by
            ext x; exact neg_lt_zero (a := x)
          rw [hpre]
  have hIci : gaussianReal 0 1 (Set.Ici (0 : ℝ)) = gaussianReal 0 1 (Set.Ioi (0 : ℝ)) := by
    have hU : Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 := by
      ext x; simp [le_iff_eq_or_lt, eq_comm]
    rw [hU, measure_union (by simp) measurableSet_Ioi, h0, zero_add]
  have htot : gaussianReal 0 1 (Set.Iio (0 : ℝ)) + gaussianReal 0 1 (Set.Ici (0 : ℝ)) = 1 := by
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
      Set.disjoint_left.2 fun x hx1 hx2 => not_lt.2 (Set.mem_Ici.1 hx2) (Set.mem_Iio.1 hx1)
    rw [← measure_union hdisj measurableSet_Ici, Set.Iio_union_Ici, measure_univ]
  rw [hsym, ← hIci] at htot
  have h2 : (2 : ENNReal) * gaussianReal 0 1 (Set.Ici (0 : ℝ)) = 1 := by
    rw [two_mul, htot]
  calc
    gaussianReal 0 1 (Set.Ici (0 : ℝ))
        = (2 : ENNReal)⁻¹ * ((2 : ENNReal) * gaussianReal 0 1 (Set.Ici (0 : ℝ))) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = (2 : ENNReal)⁻¹ * 1 := by rw [h2]
    _ = 1 / 2 := by simp [div_eq_mul_inv]

private lemma gaussianReal_zero_one_Iio_zero :
    gaussianReal 0 1 (Set.Iio (0 : ℝ)) = 1 / 2 := by
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
    Set.disjoint_left.2 fun x hx1 hx2 => not_lt.2 (Set.mem_Ici.1 hx2) (Set.mem_Iio.1 hx1)
  have htot : gaussianReal 0 1 (Set.Iio (0 : ℝ)) + gaussianReal 0 1 (Set.Ici (0 : ℝ)) = 1 := by
    rw [← measure_union hdisj measurableSet_Ici, Set.Iio_union_Ici, measure_univ]
  have h1 : (1 : ENNReal) = 1 / 2 + 1 / 2 := by
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have htot2 : gaussianReal 0 1 (Set.Iio (0 : ℝ)) + 1 / 2 = 1 / 2 + 1 / 2 := by
    rw [← h1, ← gaussianReal_zero_one_Ici_zero]
    exact htot
  exact (ENNReal.add_left_inj (by simp : (1 / 2 : ENNReal) ≠ ⊤)).1 htot2

private lemma brownian_prob_nonneg {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {B : NNReal → Ω → ℝ} (hB : IsBrownianReal B P) :
    P ((B 1) ⁻¹' Set.Ici 0) = 1 / 2 := by
  have hlaw := hB.hasLaw_eval 1
  rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ici,
      hlaw.map_eq, gaussianReal_zero_one_Ici_zero]

private lemma brownian_prob_neg {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {B : NNReal → Ω → ℝ} (hB : IsBrownianReal B P) :
    P ((B 1) ⁻¹' Set.Iio 0) = 1 / 2 := by
  have hlaw := hB.hasLaw_eval 1
  rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iio,
      hlaw.map_eq, gaussianReal_zero_one_Iio_zero]

theorem OMA.solution : type_of% @OMA.S_mo_116009.main := by
  intro Ω _ P _ B₁ B₂ hB₁ hB₂ hind
  let s : Ω → ℝ := fun ω => if (0 ≤ B₁ 1 ω ↔ 0 ≤ B₂ 1 ω) then 1 else -1
  let X : NNReal → Ω → ℝ := B₁
  let Y : NNReal → Ω → ℝ := fun t ω => s ω * B₂ t ω
  have hs_abs : ∀ ω, |s ω| = 1 := by
    intro ω
    dsimp [s]
    split_ifs <;> norm_num
  have hY_brown : IsBrownianReal Y P := by
    refine ⟨⟨fun I => ?_⟩, ?_⟩
    · have hs_aem : AEMeasurable s P := by
        have hm : Measurable (fun p : ℝ × ℝ => if (0 ≤ p.1 ↔ 0 ≤ p.2) then (1 : ℝ) else -1) := by
          refine Measurable.ite ?_ measurable_const measurable_const
          have h1 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1} :=
            measurableSet_Ici.preimage measurable_fst
          have h2 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2} :=
            measurableSet_Ici.preimage measurable_snd
          have hset : {p : ℝ × ℝ | 0 ≤ p.1 ↔ 0 ≤ p.2} =
              ({p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | 0 ≤ p.2}) ∪
              ({p : ℝ × ℝ | 0 ≤ p.1}ᶜ ∩ {p : ℝ × ℝ | 0 ≤ p.2}ᶜ) := by
            ext p; simp [iff_iff_and_or_not_and_not]
          rw [hset]
          exact (h1.inter h2).union (h1.compl.inter h2.compl)
        exact hm.comp_aemeasurable ((hB₁.aemeasurable 1).prodMk (hB₂.aemeasurable 1))
      have hY_aem : AEMeasurable (fun ω => I.restrict (Y · ω)) P := by
        have hEq : (fun ω => I.restrict (Y · ω)) = fun ω => s ω • I.restrict (B₂ · ω) := by
          ext ω i; rfl
        rw [hEq]
        exact hs_aem.smul (hB₂.hasLaw I).aemeasurable
      refine ⟨hY_aem, ?_⟩
      ext A hA
      rw [Measure.map_apply_of_aemeasurable hY_aem hA]
      let E₁ : Set (NNReal → ℝ) := {f | 0 ≤ f 1}
      let E₂ : Set (NNReal → ℝ) := {f | f 1 < 0}
      let G₁ : Set (NNReal → ℝ) := {g | 0 ≤ g 1 ∧ I.restrict g ∈ A}
      let G₂ : Set (NNReal → ℝ) := {g | g 1 < 0 ∧ I.restrict (-g) ∈ A}
      let G₃ : Set (NNReal → ℝ) := {g | 0 ≤ g 1 ∧ I.restrict (-g) ∈ A}
      let G₄ : Set (NNReal → ℝ) := {g | g 1 < 0 ∧ I.restrict g ∈ A}
      have hE₁ : MeasurableSet E₁ := measurableSet_Ici.preimage (measurable_pi_apply 1)
      have hE₂ : MeasurableSet E₂ := measurableSet_Iio.preimage (measurable_pi_apply 1)
      have hres : Measurable (fun g : NNReal → ℝ => I.restrict g) :=
        measurable_pi_lambda _ fun i => measurable_pi_apply i.1
      have hres_neg : Measurable (fun g : NNReal → ℝ => I.restrict (-g)) :=
        hres.comp measurable_neg
      have hG₁ : MeasurableSet G₁ := hE₁.inter (hA.preimage hres)
      have hG₂ : MeasurableSet G₂ := hE₂.inter (hA.preimage hres_neg)
      have hG₃ : MeasurableSet G₃ := hE₁.inter (hA.preimage hres_neg)
      have hG₄ : MeasurableSet G₄ := hE₂.inter (hA.preimage hres)
      let f₁ : Ω → NNReal → ℝ := fun ω t => B₁ t ω
      let f₂ : Ω → NNReal → ℝ := fun ω t => B₂ t ω
      have hpre : (fun ω => I.restrict (Y · ω)) ⁻¹' A =
          (f₁ ⁻¹' E₁ ∩ f₂ ⁻¹' G₁) ∪ (f₁ ⁻¹' E₁ ∩ f₂ ⁻¹' G₂) ∪
          (f₁ ⁻¹' E₂ ∩ f₂ ⁻¹' G₃) ∪ (f₁ ⁻¹' E₂ ∩ f₂ ⁻¹' G₄) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
          E₁, E₂, G₁, G₂, G₃, G₄, f₁, f₂]
        by_cases h1 : 0 ≤ B₁ 1 ω <;> by_cases h2 : 0 ≤ B₂ 1 ω
        · have hs1 : s ω = 1 := if_pos (iff_of_true h1 h2)
          have hY1 : I.restrict (Y · ω) = I.restrict (B₂ · ω) := by
            ext i; simp [Y, hs1]
          simp [h1, h2, hY1, not_lt.2 h1, not_lt.2 h2]
        · have hs1 : s ω = -1 := if_neg (fun h => h2 (h.1 h1))
          have hY1 : I.restrict (Y · ω) = I.restrict (-(B₂ · ω)) := by
            ext i; simp [Y, hs1]
          simp [h1, h2, hY1, not_lt.2 h1, lt_of_not_ge h2]
        · have hs1 : s ω = -1 := if_neg (fun h => h1 (h.2 h2))
          have hY1 : I.restrict (Y · ω) = I.restrict (-(B₂ · ω)) := by
            ext i; simp [Y, hs1]
          simp [h1, h2, hY1, lt_of_not_ge h1, not_lt.2 h2]
        · have hs1 : s ω = 1 := if_pos (iff_of_false h1 h2)
          have hY1 : I.restrict (Y · ω) = I.restrict (B₂ · ω) := by
            ext i; simp [Y, hs1]
          simp [h1, h2, hY1, lt_of_not_ge h1, lt_of_not_ge h2]
      have hnm1 : NullMeasurableSet (f₁ ⁻¹' E₁) P :=
        (hB₁.aemeasurable 1).nullMeasurable measurableSet_Ici
      have hnm2 : NullMeasurableSet (f₁ ⁻¹' E₂) P :=
        (hB₁.aemeasurable 1).nullMeasurable measurableSet_Iio
      have hnmB2 : NullMeasurableSet (f₂ ⁻¹' {g | I.restrict g ∈ A}) P :=
        (hB₂.hasLaw I).aemeasurable.nullMeasurable hA
      have hnmB2neg : NullMeasurableSet (f₂ ⁻¹' {g | I.restrict (-g) ∈ A}) P :=
        (hB₂.neg.hasLaw I).aemeasurable.nullMeasurable hA
      have hnmF1 : NullMeasurableSet (f₂ ⁻¹' E₁) P :=
        (hB₂.aemeasurable 1).nullMeasurable measurableSet_Ici
      have hnmF2 : NullMeasurableSet (f₂ ⁻¹' E₂) P :=
        (hB₂.aemeasurable 1).nullMeasurable measurableSet_Iio
      have hnmG₁ : NullMeasurableSet (f₂ ⁻¹' G₁) P := hnmF1.inter hnmB2
      have hnmG₂ : NullMeasurableSet (f₂ ⁻¹' G₂) P := hnmF2.inter hnmB2neg
      have hnmG₃ : NullMeasurableSet (f₂ ⁻¹' G₃) P := hnmF1.inter hnmB2neg
      have hnmG₄ : NullMeasurableSet (f₂ ⁻¹' G₄) P := hnmF2.inter hnmB2
      rw [hpre]
      have hd12 : Disjoint (f₁ ⁻¹' E₁ ∩ f₂ ⁻¹' G₁) (f₁ ⁻¹' E₁ ∩ f₂ ⁻¹' G₂) :=
        Set.disjoint_left.2 fun ω h1 h2 => not_lt.2 h1.2.1 h2.2.1
      have hd123 : Disjoint ((f₁ ⁻¹' E₁ ∩ f₂ ⁻¹' G₁) ∪ (f₁ ⁻¹' E₁ ∩ f₂ ⁻¹' G₂))
          (f₁ ⁻¹' E₂ ∩ f₂ ⁻¹' G₃) :=
        Set.disjoint_left.2 fun ω h1 h2 => by
          rcases h1 with h1 | h1 <;> exact not_lt.2 (show 0 ≤ B₁ 1 ω from h1.1) h2.1
      have hd1234 : Disjoint (((f₁ ⁻¹' E₁ ∩ f₂ ⁻¹' G₁) ∪ (f₁ ⁻¹' E₁ ∩ f₂ ⁻¹' G₂)) ∪
          (f₁ ⁻¹' E₂ ∩ f₂ ⁻¹' G₃)) (f₁ ⁻¹' E₂ ∩ f₂ ⁻¹' G₄) :=
        Set.disjoint_left.2 fun ω h1 h2 => by
          rcases h1 with (h1 | h1) | h1
          · exact not_lt.2 (show 0 ≤ B₁ 1 ω from h1.1) h2.1
          · exact not_lt.2 (show 0 ≤ B₁ 1 ω from h1.1) h2.1
          · exact not_lt.2 h1.2.1 h2.2.1
      rw [measure_union₀ (hnm2.inter hnmG₄) hd1234.aedisjoint,
          measure_union₀ (hnm2.inter hnmG₃) hd123.aedisjoint,
          measure_union₀ (hnm1.inter hnmG₂) hd12.aedisjoint]
      rw [hind.measure_inter_preimage_eq_mul _ _ hE₁ hG₁,
          hind.measure_inter_preimage_eq_mul _ _ hE₁ hG₂,
          hind.measure_inter_preimage_eq_mul _ _ hE₂ hG₃,
          hind.measure_inter_preimage_eq_mul _ _ hE₂ hG₄]
      have hP1 : P (f₁ ⁻¹' E₁) = 1 / 2 := brownian_prob_nonneg P hB₁
      have hP2 : P (f₁ ⁻¹' E₂) = 1 / 2 := brownian_prob_neg P hB₁
      rw [hP1, hP2]
      have hsum1 : P (f₂ ⁻¹' G₁) + P (f₂ ⁻¹' G₄) = BrownianReal.projectiveFamily I A := by
        have hd : Disjoint (f₂ ⁻¹' G₁) (f₂ ⁻¹' G₄) :=
          Set.disjoint_left.2 fun ω h1 h2 => not_lt.2 h1.1 h2.1
        rw [← measure_union₀ hnmG₄ hd.aedisjoint]
        have hU : f₂ ⁻¹' G₁ ∪ f₂ ⁻¹' G₄ = (fun ω => I.restrict (B₂ · ω)) ⁻¹' A := by
          ext ω; simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, G₁, G₄, f₂]
          constructor
          · rintro (h | h) <;> exact h.2
          · intro h; by_cases h0 : 0 ≤ B₂ 1 ω
            · exact Or.inl ⟨h0, h⟩
            · exact Or.inr ⟨lt_of_not_ge h0, h⟩
        rw [hU, ← Measure.map_apply_of_aemeasurable (hB₂.hasLaw I).aemeasurable hA,
            (hB₂.hasLaw I).map_eq]
      have hsum2 : P (f₂ ⁻¹' G₂) + P (f₂ ⁻¹' G₃) = BrownianReal.projectiveFamily I A := by
        have hd : Disjoint (f₂ ⁻¹' G₂) (f₂ ⁻¹' G₃) :=
          Set.disjoint_left.2 fun ω h1 h2 => not_lt.2 h2.1 h1.1
        rw [← measure_union₀ hnmG₃ hd.aedisjoint]
        have hU : f₂ ⁻¹' G₂ ∪ f₂ ⁻¹' G₃ = (fun ω => I.restrict ((-B₂) · ω)) ⁻¹' A := by
          ext ω; simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, G₂, G₃, f₂]
          constructor
          · rintro (h | h) <;> exact h.2
          · intro h; by_cases h0 : 0 ≤ B₂ 1 ω
            · exact Or.inr ⟨h0, h⟩
            · exact Or.inl ⟨lt_of_not_ge h0, h⟩
        rw [hU, ← Measure.map_apply_of_aemeasurable (hB₂.neg.hasLaw I).aemeasurable hA,
            (hB₂.neg.hasLaw I).map_eq]
      calc
        1 / 2 * P (f₂ ⁻¹' G₁) + 1 / 2 * P (f₂ ⁻¹' G₂) + 1 / 2 * P (f₂ ⁻¹' G₃) +
            1 / 2 * P (f₂ ⁻¹' G₄)
            = 1 / 2 * (P (f₂ ⁻¹' G₁) + P (f₂ ⁻¹' G₄)) +
              1 / 2 * (P (f₂ ⁻¹' G₂) + P (f₂ ⁻¹' G₃)) := by ring
        _ = 1 / 2 * BrownianReal.projectiveFamily I A +
            1 / 2 * BrownianReal.projectiveFamily I A := by
            rw [hsum1, hsum2]
        _ = (1 / 2 + 1 / 2) * BrownianReal.projectiveFamily I A := by ring
        _ = BrownianReal.projectiveFamily I A := by
            have hhalf : (1 / 2 : ENNReal) + 1 / 2 = 1 := by
              rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
            rw [hhalf, one_mul]
    · filter_upwards [hB₂.cont] with ω hω
      exact continuous_const.mul hω
  refine ⟨X, Y, hB₁, hY_brown, ?_, ?_⟩
  · have hEq : (fun ω t => |Y t ω|) = (fun ω t => |B₂ t ω|) := by
      ext ω t
      simp [Y, abs_mul, hs_abs]
    rw [hEq]
    have habs : Measurable (fun f : NNReal → ℝ => fun t => |f t|) :=
      measurable_pi_lambda _ fun t => continuous_abs.measurable.comp (measurable_pi_apply t)
    exact hind.comp habs habs
  · intro hindXY
    have hind1 : IndepFun (X 1) (Y 1) P :=
      hindXY.comp (measurable_pi_apply 1) (measurable_pi_apply 1)
    have hmul := hind1.measure_inter_preimage_eq_mul (Set.Ici 0) (Set.Iio 0)
      measurableSet_Ici measurableSet_Iio
    have hempty : (X 1) ⁻¹' Set.Ici 0 ∩ (Y 1) ⁻¹' Set.Iio 0 = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici, Set.mem_Iio,
        Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro h1
      dsimp [X] at h1
      dsimp [Y, s]
      by_cases h2 : 0 ≤ B₂ 1 ω
      · simp [h1, h2]
      · have hlt : B₂ 1 ω < 0 := lt_of_not_ge h2
        simp [h1, h2, le_of_lt (neg_pos.2 hlt)]
    rw [hempty, measure_empty, brownian_prob_nonneg P hB₁, brownian_prob_neg P hY_brown] at hmul
    have hne : (1 / 2 : ENNReal) * (1 / 2) ≠ 0 := by
      exact mul_ne_zero (by simp) (by simp)
    exact hne hmul.symm

end
