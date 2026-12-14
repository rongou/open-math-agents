import OMAStatements.S_mo_214610

open OMA.S_mo_214610
open MeasureTheory Set Function Filter

private theorem no_drift {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsProbabilityMeasure m] {r : X → X} (hr : MeasurePreserving r m m)
    (g : X → ℝ) (hg : Measurable g) (d : ℝ)
    (he : ∀ᵐ x ∂m, g (r x) = g x + d) : d = 0 := by
  have hi : ∀ᵐ x ∂m, ∀ n : ℕ, g (r^[n] x) = g x + n * d := by
    apply ae_all_iff.mpr
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := (hr.iterate n).quasiMeasurePreserving.ae he
      filter_upwards [ih, hh] with x hx hy
      rw [Function.iterate_succ_apply', hy, hx, Nat.cast_succ]
      ring
  have hv : ∀ᵐ x ∂m, ∀ n : ℕ, x ∈ g ⁻¹' Icc (-(n : ℝ)) n →
      ∃ᶠ j in atTop, r^[j] x ∈ g ⁻¹' Icc (-(n : ℝ)) n := by
    exact ae_all_iff.mpr fun n => hr.conservative.ae_mem_imp_frequently_image_mem
      (hg measurableSet_Icc).nullMeasurableSet
  obtain ⟨x, hx, hvx⟩ := (hi.and hv).exists
  obtain ⟨n, hn⟩ := exists_nat_gt |g x|
  have hxn : x ∈ g ⁻¹' Icc (-(n : ℝ)) n := by
    change -(n : ℝ) ≤ g x ∧ g x ≤ n
    exact ⟨by linarith [neg_abs_le (g x)], by linarith [le_abs_self (g x)]⟩
  by_contra hd
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (n : ℝ)) / |d|)
  obtain ⟨j, hj, hjm⟩ := frequently_atTop.mp (hvx n hxn) N
  have hbound : |(j : ℝ) * d| ≤ 2 * n := by
    change -(n : ℝ) ≤ g (r^[j] x) ∧ g (r^[j] x) ≤ n at hjm
    rw [hx j] at hjm
    exact abs_le.mpr ⟨by linarith [hxn.2, hjm.1], by linarith [hxn.1, hjm.2]⟩
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)] at hbound
  have hh := (div_lt_iff₀ (abs_pos.mpr hd)).mp hN
  have hj' : (N : ℝ) ≤ j := by exact_mod_cast hj
  exact (not_lt_of_ge hbound) (hh.trans_le (mul_le_mul_of_nonneg_right hj' (abs_nonneg d)))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214610.main) := by
  classical
  intro h
  letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let α : ℝ := Real.sqrt 2 - 1
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs' := Real.sqrt_nonneg 2
  have ha : 0 < α := by dsimp [α]; nlinarith
  have hb : α < 1 := by dsimp [α]; nlinarith
  have hir : Irrational α := by
    simpa [α] using irrational_sqrt_two.sub_ratCast (1 : ℚ)
  let r : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) := fun x => x + (α : AddCircle (1 : ℝ))
  have hr : Ergodic r := by
    apply AddCircle.ergodic_add_right.mpr
    rw [← AddCircle.denseRange_zsmul_iff, AddCircle.denseRange_zsmul_coe_iff]
    simpa using hir
  let l : AddCircle (1 : ℝ) → ℝ := fun x => (AddCircle.equivIco 1 0 x : ℝ)
  have hl : Measurable l := measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  have hlb (x) : 0 ≤ l x ∧ l x < 1 := by
    simpa [l] using (AddCircle.equivIco 1 0 x).property
  let b : AddCircle (1 : ℝ) → Fin 2 := fun x => if l x + α < 1 then 0 else 1
  have hm : Measurable b := measurable_const.piecewise (measurableSet_lt (hl.add_const _) measurable_const) measurable_const
  let code : AddCircle (1 : ℝ) → ℕ → Fin 2 := fun x n => b (r^[n] x)
  have hc : Measurable code := measurable_pi_lambda _ fun n => hm.comp (hr.measurable.iterate n)
  let m := Measure.map code (volume : Measure (AddCircle (1 : ℝ)))
  letI : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := by
    constructor
    simp [AddCircle.measure_univ]
  have hp : MeasurePreserving code volume m := ⟨hc, rfl⟩
  letI : IsProbabilityMeasure m := Measure.isProbabilityMeasure_map hc.aemeasurable
  have hsem : Semiconj code r shift := by
    intro x
    ext n
    simp [code, shift, Function.iterate_succ_apply]
  have he := hp.ergodic_of_ergodic_semiconj hr (measurable_pi_lambda _ fun n => measurable_pi_apply _) hsem
  let f : (ℕ → Fin 2) → ℝ := fun a => if a 0 = 0 then 1 else 2
  have hf : Measurable f := measurable_const.piecewise ((measurable_pi_apply 0) (measurableSet_singleton 0)) measurable_const
  have hflo (a : ℕ → Fin 2) : 1 ≤ f a := by dsimp [f]; split <;> norm_num
  have hholder : IsHolder f := by
    refine ⟨1, 1/2, by norm_num, by norm_num, ?_⟩
    intro x y n hn
    cases n with
    | zero => simp [f]; split <;> split <;> norm_num
    | succ n =>
      have hh := hn 0 (by omega)
      simp [f, hh]
  have hroof (x) : f (code x) = 1 + α + l x - l (r x) := by
    have hco (y) : (l y : AddCircle (1 : ℝ)) = y := AddCircle.coe_equivIco
    have hle := hlb x
    by_cases hh : l x + α < 1
    · have hx : l x + α ∈ Ico (0 : ℝ) (0+1) := ⟨by linarith [hle.1], by simpa using hh⟩
      have hq : ((l x + α : ℝ) : AddCircle (1 : ℝ)) = r x := by rw [AddCircle.coe_add, hco]
      have hrep : l (r x) = l x + α := by
        rw [← hq]; exact AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0) hx
      simp [f, code, b, hh, hrep]
      <;> ring
    · have hx : l x + α - 1 ∈ Ico (0 : ℝ) (0+1) := ⟨by linarith, by linarith [hle.2]⟩
      have hq : ((l x + α - 1 : ℝ) : AddCircle (1 : ℝ)) = r x := by
        rw [AddCircle.coe_sub, AddCircle.coe_add, hco]
        simp [r]
      have hrep : l (r x) = l x + α - 1 := by
        rw [← hq]; exact AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0) hx
      simp [f, code, b, hh, hrep]
      <;> ring
  have hnco : ¬ ∃ c : ℚ, CohomologousToConst m f (c : ℝ) := by
    rintro ⟨c, u, hu, huu⟩
    have hpu := hp.quasiMeasurePreserving.ae huu
    let g : AddCircle (1 : ℝ) → ℝ := fun x => u (code x) + l x
    have hg : Measurable g := (hu.comp hc).add hl
    have hd : ∀ᵐ x ∂volume, g (r x) = g x + (1 + α - (c : ℝ)) := by
      filter_upwards [hpu] with x hx
      rw [hroof, ← hsem x] at hx
      dsimp [g]
      linarith
    have hzero := no_drift hr.toMeasurePreserving g hg _ hd
    apply hir ⟨c - 1, ?_⟩
    push_cast
    linarith
  have herr := h 2 m f inferInstance he hholder (fun a => lt_of_lt_of_le zero_lt_one (hflo a)) hnco
  let S : Set ((ℕ → Fin 2) × ℝ) := {p | Int.fract p.2 < 1/2}
  have hS : MeasurableSet S := measurableSet_lt (measurable_fract.comp measurable_snd) measurable_const
  have hsum (n) (a : ℕ → Fin 2) : ∃ z : ℤ, birkhoffS f n a = z := by
    induction n with
    | zero => exact ⟨0, by simp [birkhoffS]⟩
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      rw [birkhoffS, Finset.sum_range_succ, ← birkhoffS, hz]
      unfold f
      split
      · exact ⟨z+1, by push_cast; ring⟩
      · exact ⟨z+2, by push_cast; ring⟩
  have hinv : timeOne f ⁻¹' S = S := by
    ext p
    simp only [Set.mem_preimage]
    unfold timeOne
    split
    · rename_i hh
      obtain ⟨z, hz⟩ := hsum (Nat.find hh) p.1
      simp [S, hz, Int.fract_sub_intCast, Int.fract_add_intCast]
    · rfl
  have hnon (A : Set ((ℕ → Fin 2) × ℝ)) (s : Set ℝ) (hms : MeasurableSet s)
      (hsub : univ ×ˢ s ⊆ A) (hss : s ⊆ Icc 0 1) (hv : volume s ≠ 0) :
      suspMeasure m f A ≠ 0 := by
    have hsub' : univ ×ˢ s ⊆ suspSet f := by
      intro p hp
      exact ⟨(hss hp.2).1, (hss hp.2).2.trans (hflo p.1)⟩
    have hval : suspMeasure m f (univ ×ˢ s) = volume s := by
      rw [suspMeasure, Measure.restrict_apply (MeasurableSet.univ.prod hms),
        inter_eq_left.mpr hsub', Measure.prod_prod, measure_univ, one_mul]
    exact ne_bot_of_le_ne_bot (by simpa [hval] using hv) (measure_mono hsub)
  rcases herr.toPreErgodic.measure_self_or_compl_eq_zero hS hinv with h0 | h0
  · apply hnon S (Ioo 0 (1/4)) measurableSet_Ioo _ _ _ h0
    · intro p hp
      change Int.fract p.2 < 1/2
      rw [Int.fract, Int.floor_eq_zero_iff.mpr ⟨hp.2.1.le, by linarith [hp.2.2]⟩]
      simp; linarith [hp.2.2]
    · intro x hx; exact ⟨hx.1.le, by linarith [hx.2]⟩
    · norm_num [Real.volume_Ioo]
  · apply hnon Sᶜ (Ioo (3/4) 1) measurableSet_Ioo _ _ _ h0
    · intro p hp
      change ¬ Int.fract p.2 < 1/2
      rw [Int.fract, Int.floor_eq_zero_iff.mpr ⟨by linarith [hp.2.1], hp.2.2⟩]
      simp; linarith [hp.2.1]
    · intro x hx; exact ⟨by linarith [hx.1], hx.2.le⟩
    · norm_num [Real.volume_Ioo]
