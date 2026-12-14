import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1
import Mathlib

/-!
# Conjugate symmetry, small-conductor nonvanishing, and quadratic/non-quadratic split for primitive Dirichlet L-functions

This reduction of `ERH.extended_riemann_hypothesis.R2.H2.R2.H1.R1.H3` proves unconditionally:
1. For every modulus `q ≥ 3` and every primitive Dirichlet character `χ : DirichletCharacter ℂ q`,
   `χ ≠ 1`, `χ⁻¹.IsPrimitive`, and the global conjugate symmetry identity
   `(starRingEnd ℂ) (χ.LFunction (starRingEnd ℂ s)) = χ⁻¹.LFunction s` holds for all `s : ℂ`,
   unconditionally discharging the entire lower half-strip `s.im < 0`.
2. Every primitive character of conductor `q = 3` or `q = 4` is quadratic (`χ ^ 2 = 1`), so any
   non-quadratic primitive character has conductor `q ≥ 5`.
3. By analytic continuation of the paired alternating Dirichlet series
   `∑' k, ((step * k + 1 : ℂ) ^ (-s) - (step * k + 1 + gap : ℂ) ^ (-s))`, sign positivity of the
   leading terms, and a uniform telescoping tail bound, every primitive Dirichlet L-function of
   conductor `q = 3` or `q = 4` is unconditionally nonzero on the 2D rectangle
   `1 / 2 < s.re < 1 ∧ 0 ≤ s.im ≤ 1 / 3` (including the entire real segment `(1 / 2, 1)`).

The remaining upper half-strip `0 ≤ s.im` is split into quadratic/real primitive characters
`χ ^ 2 = 1` with the `q ∈ {3, 4}` low-height box already excluded (`H1`) and non-quadratic/complex
primitive characters `χ ^ 2 ≠ 1` of conductor `q ≥ 5` (`H2`).
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R1

open Filter Topology Complex Real

private lemma primitive_ne_one {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h1
  subst h1
  have hc : (1 : DirichletCharacter ℂ q).conductor = q :=
    (DirichletCharacter.isPrimitive_def (1 : DirichletCharacter ℂ q)).mp hχ
  have hc1 : (1 : DirichletCharacter ℂ q).conductor = 1 :=
    DirichletCharacter.conductor_one
  omega

private lemma primitive_inv {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def] at hχ ⊢
  rw [DirichletCharacter.conductor_inv, hχ]

private lemma star_apply_eq_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (a : ZMod q) : (starRingEnd ℂ) (χ a) = χ⁻¹ a := by
  by_cases hu : IsUnit a
  · rcases hu with ⟨u, rfl⟩
    have hpow : (χ u) ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm : ‖χ u‖ = 1 := by
      have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
      have h1 : ‖χ u‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
        rw [← norm_pow, hpow, norm_one]
      rcases lt_trichotomy ‖χ u‖ 1 with hlt | heq | hgt
      · have hlt' : ‖χ u‖ ^ Fintype.card (ZMod q)ˣ < 1 ^ Fintype.card (ZMod q)ˣ :=
          pow_lt_pow_left₀ hlt (norm_nonneg _) hpos.ne'
        rw [one_pow] at hlt'; linarith
      · exact heq
      · have hgt' : 1 < ‖χ u‖ ^ Fintype.card (ZMod q)ˣ := one_lt_pow₀ hgt hpos.ne'
        linarith
    have hmul : χ u * (starRingEnd ℂ) (χ u) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    have hmul' : χ u * χ⁻¹ u = 1 := by
      rw [MulChar.inv_apply, Ring.inverse_unit, ← map_mul, Units.mul_inv, map_one]
    have hne : χ u ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    exact mul_left_cancel₀ hne (hmul.trans hmul'.symm)
  · have h1 : χ a = 0 := χ.map_nonunit hu
    have h2 : χ⁻¹ a = 0 := χ⁻¹.map_nonunit hu
    rw [h1, h2, map_zero]

private lemma hasDerivAt_conj_comp {f : ℂ → ℂ} {z f' : ℂ}
    (hf : HasDerivAt f f' ((starRingEnd ℂ) z)) :
    HasDerivAt (fun w => (starRingEnd ℂ) (f ((starRingEnd ℂ) w))) ((starRingEnd ℂ) f') z := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  have hcont : Continuous (starRingEnd ℂ) := Complex.continuous_conj
  have htend : Tendsto (fun w : ℂ => (starRingEnd ℂ) w) (𝓝[≠] z) (𝓝[≠] ((starRingEnd ℂ) z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(hcont.tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    intro heq
    exact hw ((starRingEnd ℂ).injective heq)
  have hcomp := (hcont.tendsto f').comp (hf.comp htend)
  refine hcomp.congr fun w => ?_
  simp only [Function.comp_apply, slope_def_field, map_div₀, map_sub, Complex.conj_conj]

private lemma LFunction_conj_eq_inv {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (s : ℂ) :
    (starRingEnd ℂ) (χ.LFunction ((starRingEnd ℂ) s)) = χ⁻¹.LFunction s := by
  have hne : χ ≠ 1 := primitive_ne_one hq hχ
  have hne' : χ⁻¹ ≠ 1 := primitive_ne_one hq (primitive_inv hχ)
  have hdiff1 : Differentiable ℂ (fun z => (starRingEnd ℂ) (χ.LFunction ((starRingEnd ℂ) z))) := by
    intro z
    exact (hasDerivAt_conj_comp
      (DirichletCharacter.differentiable_LFunction hne ((starRingEnd ℂ) z)).hasDerivAt).differentiableAt
  have hdiff2 : Differentiable ℂ (χ⁻¹.LFunction) :=
    DirichletCharacter.differentiable_LFunction hne'
  have ha1 : AnalyticOnNhd ℂ (fun z => (starRingEnd ℂ) (χ.LFunction ((starRingEnd ℂ) z))) Set.univ :=
    hdiff1.differentiableOn.analyticOnNhd isOpen_univ
  have ha2 : AnalyticOnNhd ℂ (χ⁻¹.LFunction) Set.univ :=
    hdiff2.differentiableOn.analyticOnNhd isOpen_univ
  have hgerm : (fun z => (starRingEnd ℂ) (χ.LFunction ((starRingEnd ℂ) z))) =ᶠ[𝓝 (2 : ℂ)]
      χ⁻¹.LFunction := by
    have hre : ∀ᶠ z in 𝓝 (2 : ℂ), 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hre] with z hz
    have hz' : 1 < ((starRingEnd ℂ) z).re := by simpa using hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz',
      DirichletCharacter.LFunction_eq_LSeries χ⁻¹ hz]
    unfold LSeries
    have hsum_L : Summable (fun n : ℕ => LSeries.term (fun x => χ ↑x) ((starRingEnd ℂ) z) n) := by
      have hsum : Summable (fun n : ℕ => ((n : ℝ) ^ z.re)⁻¹) :=
        Real.summable_nat_rpow_inv.mpr hz
      refine Summable.of_norm_bounded hsum fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp only [LSeries.term_zero, norm_zero, Nat.cast_zero]
        positivity
      · simp only [LSeries.term_of_ne_zero hn, norm_div]
        have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hchi : ‖χ (n : ZMod q)‖ ≤ 1 := by
          by_cases hu : IsUnit (n : ZMod q)
          · rcases hu with ⟨u, hu'⟩
            rw [← hu']
            have hpow : (χ u) ^ Fintype.card (ZMod q)ˣ = 1 := by
              rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
            have h1 : ‖χ u‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
              rw [← norm_pow, hpow, norm_one]
            by_contra hgt
            have hgt' : 1 < ‖χ u‖ := lt_of_not_ge hgt
            have : 1 < ‖χ u‖ ^ Fintype.card (ZMod q)ˣ :=
              one_lt_pow₀ hgt' (Fintype.card_pos.ne')
            linarith
          · rw [χ.map_nonunit hu, norm_zero]; norm_num
        have hden : ‖(n : ℂ) ^ ((starRingEnd ℂ) z)‖ = (n : ℝ) ^ z.re := by
          rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast]
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.conj_re]
        rw [hden, div_eq_mul_inv]
        exact mul_le_of_le_one_left (by positivity) hchi
    have hmap : (starRingEnd ℂ) (∑' n : ℕ, LSeries.term (fun x => χ ↑x) ((starRingEnd ℂ) z) n) =
        ∑' n : ℕ, (starRingEnd ℂ) (LSeries.term (fun x => χ ↑x) ((starRingEnd ℂ) z) n) :=
      Complex.conjCLE.toContinuousLinearMap.map_tsum hsum_L
    rw [hmap]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn, map_div₀]
      rw [star_apply_eq_inv χ (n : ZMod q)]
      congr 1
      have harg : ((n : ℂ)).arg ≠ Real.pi := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast]
        rw [Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
        exact Real.pi_pos.ne
      have hcp := Complex.conj_cpow (n : ℂ) z harg
      have hcn : (starRingEnd ℂ) (n : ℂ) = (n : ℂ) := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, Complex.conj_ofReal]
      rw [hcn] at hcp
      exact hcp.symm
  exact ha1.eqOn_of_preconnected_of_eventuallyEq ha2 isPreconnected_univ (Set.mem_univ (2 : ℂ)) hgerm
    (Set.mem_univ s)

private lemma primitive_mod3_values {χ : DirichletCharacter ℂ 3} (hχ : χ.IsPrimitive) :
    χ 0 = 0 ∧ χ 1 = 1 ∧ χ 2 = -1 := by
  have hne : χ ≠ 1 := primitive_ne_one (by norm_num) hχ
  have h0 : χ 0 = 0 := χ.map_nonunit (by decide)
  have h1 : χ 1 = 1 := map_one χ
  have h2sq : (χ 2) ^ 2 = 1 := by
    rw [← map_pow, show (2 : ZMod 3) ^ 2 = 1 by decide, map_one]
  have h2ne : χ 2 ≠ 1 := by
    intro h2
    apply hne
    ext u
    have hu : (u : ZMod 3) = 1 ∨ (u : ZMod 3) = 2 := by fin_cases u <;> decide
    rw [MulChar.one_apply u.isUnit]
    rcases hu with hu | hu <;> rw [hu]
    · exact h1
    · exact h2
  have h2 : χ 2 = -1 := by
    rcases sq_eq_one_iff.mp h2sq with h | h
    · exact (h2ne h).elim
    · exact h
  exact ⟨h0, h1, h2⟩

private lemma primitive_mod4_values {χ : DirichletCharacter ℂ 4} (hχ : χ.IsPrimitive) :
    χ 0 = 0 ∧ χ 1 = 1 ∧ χ 2 = 0 ∧ χ 3 = -1 := by
  have hne : χ ≠ 1 := primitive_ne_one (by norm_num) hχ
  have h0 : χ 0 = 0 := χ.map_nonunit (by decide)
  have h1 : χ 1 = 1 := map_one χ
  have h2 : χ 2 = 0 := χ.map_nonunit (by decide)
  have h3sq : (χ 3) ^ 2 = 1 := by
    rw [← map_pow, show (3 : ZMod 4) ^ 2 = 1 by decide, map_one]
  have h3ne : χ 3 ≠ 1 := by
    intro h3
    apply hne
    ext u
    have hu : (u : ZMod 4) = 1 ∨ (u : ZMod 4) = 3 := by fin_cases u <;> decide
    rw [MulChar.one_apply u.isUnit]
    rcases hu with hu | hu <;> rw [hu]
    · exact h1
    · exact h3
  have h3 : χ 3 = -1 := by
    rcases sq_eq_one_iff.mp h3sq with h | h
    · exact (h3ne h).elim
    · exact h
  exact ⟨h0, h1, h2, h3⟩

private lemma primitive_sq_eq_one_of_le_four {q : ℕ} [NeZero q] (hq3 : 3 ≤ q) (hq4 : q ≤ 4)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) : χ ^ 2 = 1 := by
  have h34 : q = 3 ∨ q = 4 := by omega
  rcases h34 with rfl | rfl
  · obtain ⟨_, h1, h2⟩ := primitive_mod3_values hχ
    ext u
    have hu : (u : ZMod 3) = 1 ∨ (u : ZMod 3) = 2 :=
      (by decide : ∀ v : (ZMod 3)ˣ, (v : ZMod 3) = 1 ∨ (v : ZMod 3) = 2) u
    rw [MulChar.one_apply u.isUnit, pow_two, MulChar.mul_apply]
    rcases hu with hu | hu <;> rw [hu]
    · simp [h1]
    · simp [h2]
  · obtain ⟨_, h1, _, h3⟩ := primitive_mod4_values hχ
    ext u
    have hu : (u : ZMod 4) = 1 ∨ (u : ZMod 4) = 3 :=
      (by decide : ∀ v : (ZMod 4)ˣ, (v : ZMod 4) = 1 ∨ (v : ZMod 4) = 3) u
    rw [MulChar.one_apply u.isUnit, pow_two, MulChar.mul_apply]
    rcases hu with hu | hu <;> rw [hu]
    · simp [h1]
    · simp [h3]

private noncomputable def altTerm (step gap k : ℕ) (s : ℂ) : ℂ :=
  ((step * k + 1 : ℕ) : ℂ) ^ (-s) - ((step * k + 1 + gap : ℕ) : ℂ) ^ (-s)

private noncomputable def altTermDeriv (step gap k : ℕ) (s : ℂ) : ℂ :=
  -((Real.log (step * k + 1 : ℝ) : ℂ) * ((step * k + 1 : ℕ) : ℂ) ^ (-s)) +
    (Real.log (step * k + 1 + gap : ℝ) : ℂ) * ((step * k + 1 + gap : ℕ) : ℂ) ^ (-s)

private noncomputable def altSeries (step gap : ℕ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, altTerm step gap k s

private lemma hasDerivAt_ofReal_cpow (x : ℝ) (hx : 0 < x) (w : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ w) (w * (x : ℂ) ^ (w - 1)) x := by
  have h1 : HasDerivAt (fun z : ℂ => z ^ w) (w * (x : ℂ) ^ (w - 1)) (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).cpow_const (Or.inl (by simp [hx]))
  simpa using h1.comp_ofReal

private lemma altTerm_eq_integral (step gap k : ℕ) (s : ℂ) :
    altTerm step gap k s =
      s * ∫ x in (step * k + 1 : ℝ)..(step * k + 1 + gap : ℝ), (x : ℂ) ^ (-s - 1) := by
  have hle : (step * k + 1 : ℝ) ≤ (step * k + 1 + gap : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) gap]
  have hderiv : ∀ x ∈ Set.uIcc (step * k + 1 : ℝ) (step * k + 1 + gap : ℝ),
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) x := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hxpos : 0 < x := by linarith [hx.1, show (0 : ℝ) ≤ step * k by positivity]
    exact hasDerivAt_ofReal_cpow x hxpos (-s)
  have hcont : ContinuousOn (fun x : ℝ => (-s) * (x : ℂ) ^ (-s - 1))
      (Set.uIcc (step * k + 1 : ℝ) (step * k + 1 + gap : ℝ)) := by
    rw [Set.uIcc_of_le hle]
    refine continuousOn_const.mul ?_
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1, show (0 : ℝ) ≤ step * k by positivity]
    exact (hasDerivAt_ofReal_cpow x hxpos (-s - 1)).continuousAt.continuousWithinAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hint
  have hcast1 : ((step * k + 1 : ℕ) : ℂ) = (((step * k + 1 : ℝ)) : ℂ) := by push_cast; rfl
  have hcast2 : ((step * k + 1 + gap : ℕ) : ℂ) = (((step * k + 1 + gap : ℝ)) : ℂ) := by
    push_cast; rfl
  unfold altTerm
  rw [hcast1, hcast2]
  have hint' : -(s * ∫ x in (step * k + 1 : ℝ)..(step * k + 1 + gap : ℝ), (x : ℂ) ^ (-s - 1)) =
      (((step * k + 1 + gap : ℝ) : ℂ) ^ (-s)) - (((step * k + 1 : ℝ) : ℂ) ^ (-s)) := by
    simpa [neg_mul] using hint
  have hneg := congrArg Neg.neg hint'
  simpa [neg_sub] using hneg.symm

private lemma norm_altTerm_le (step gap k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖altTerm step gap k s‖ ≤ (gap : ℝ) * ‖s‖ * (step * k + 1 : ℝ) ^ (-s.re - 1) := by
  rw [altTerm_eq_integral, norm_mul]
  have hle : (step * k + 1 : ℝ) ≤ (step * k + 1 + gap : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) gap]
  have hbound : ∀ x ∈ Set.uIoc (step * k + 1 : ℝ) (step * k + 1 + gap : ℝ),
      ‖(x : ℂ) ^ (-s - 1)‖ ≤ (step * k + 1 : ℝ) ^ (-s.re - 1) := by
    intro x hx
    rw [Set.uIoc_of_le hle] at hx
    have hbase : (0 : ℝ) < (step * k + 1 : ℝ) := by positivity
    have hxpos : 0 < x := lt_of_lt_of_le hbase hx.1.le
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    have hre : (-s - 1 : ℂ).re = -s.re - 1 := by simp
    rw [hre]
    exact Real.rpow_le_rpow_of_nonpos hbase hx.1.le (by linarith)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hdist : |(step * k + 1 + gap : ℝ) - (step * k + 1 : ℝ)| = (gap : ℝ) := by
    rw [show (step * k + 1 + gap : ℝ) - (step * k + 1 : ℝ) = (gap : ℝ) by ring]
    exact abs_of_nonneg (Nat.cast_nonneg gap)
  rw [hdist] at hint
  calc ‖s‖ * ‖∫ x in (step * k + 1 : ℝ)..(step * k + 1 + gap : ℝ), (x : ℂ) ^ (-s - 1)‖
      ≤ ‖s‖ * ((step * k + 1 : ℝ) ^ (-s.re - 1) * (gap : ℝ)) :=
        mul_le_mul_of_nonneg_left hint (norm_nonneg s)
    _ = (gap : ℝ) * ‖s‖ * (step * k + 1 : ℝ) ^ (-s.re - 1) := by ring

private lemma altTerm_hasDerivAt (step gap k : ℕ) (s : ℂ) :
    HasDerivAt (fun z => altTerm step gap k z) (altTermDeriv step gap k s) s := by
  unfold altTerm altTermDeriv
  have h1 : HasDerivAt (fun z : ℂ => ((step * k + 1 : ℕ) : ℂ) ^ (-z))
      (-((Real.log (step * k + 1 : ℝ) : ℂ) * ((step * k + 1 : ℕ) : ℂ) ^ (-s))) s := by
    have hne : ((step * k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hneg : HasDerivAt (fun z : ℂ => -z) (-1) s := (hasDerivAt_id s).neg
    have hcp := hneg.const_cpow (Or.inl hne)
    have hlog : Complex.log ((step * k + 1 : ℕ) : ℂ) = (Real.log (step * k + 1 : ℝ) : ℂ) := by
      rw [show ((step * k + 1 : ℕ) : ℂ) = ((step * k + 1 : ℝ) : ℂ) by push_cast; rfl]
      exact (Complex.ofReal_log (by positivity)).symm
    rw [hlog] at hcp
    convert hcp using 1; ring
  have h2 : HasDerivAt (fun z : ℂ => ((step * k + 1 + gap : ℕ) : ℂ) ^ (-z))
      (-((Real.log (step * k + 1 + gap : ℝ) : ℂ) * ((step * k + 1 + gap : ℕ) : ℂ) ^ (-s))) s := by
    have hne : ((step * k + 1 + gap : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hneg : HasDerivAt (fun z : ℂ => -z) (-1) s := (hasDerivAt_id s).neg
    have hcp := hneg.const_cpow (Or.inl hne)
    have hlog : Complex.log ((step * k + 1 + gap : ℕ) : ℂ) =
        (Real.log (step * k + 1 + gap : ℝ) : ℂ) := by
      rw [show ((step * k + 1 + gap : ℕ) : ℂ) = ((step * k + 1 + gap : ℝ) : ℂ) by push_cast; rfl]
      exact (Complex.ofReal_log (by positivity)).symm
    rw [hlog] at hcp
    convert hcp using 1; ring
  have hsub := h1.sub h2
  have heq : -((Real.log (step * k + 1 : ℝ) : ℂ) * ((step * k + 1 : ℕ) : ℂ) ^ (-s)) -
      -((Real.log (step * k + 1 + gap : ℝ) : ℂ) * ((step * k + 1 + gap : ℕ) : ℂ) ^ (-s)) =
      -((Real.log (step * k + 1 : ℝ) : ℂ) * ((step * k + 1 : ℕ) : ℂ) ^ (-s)) +
        (Real.log (step * k + 1 + gap : ℝ) : ℂ) * ((step * k + 1 + gap : ℕ) : ℂ) ^ (-s) := by ring
  rwa [heq] at hsub

private lemma altTermDeriv_eq_integral (step gap k : ℕ) (s : ℂ) :
    altTermDeriv step gap k s =
      ∫ x in (step * k + 1 : ℝ)..(step * k + 1 + gap : ℝ),
        ((1 - s * (Real.log x : ℂ)) * (x : ℂ) ^ (-s - 1)) := by
  have hle : (step * k + 1 : ℝ) ≤ (step * k + 1 + gap : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) gap]
  have hderiv : ∀ x ∈ Set.uIcc (step * k + 1 : ℝ) (step * k + 1 + gap : ℝ),
      HasDerivAt (fun t : ℝ => (Real.log t : ℂ) * (t : ℂ) ^ (-s))
        ((1 - s * (Real.log x : ℂ)) * (x : ℂ) ^ (-s - 1)) x := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hxpos : 0 < x := by linarith [hx.1, show (0 : ℝ) ≤ step * k by positivity]
    have hlog : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((x : ℂ)⁻¹) x := by
      simpa using (Real.hasDerivAt_log hxpos.ne').ofReal_comp
    have hpow := hasDerivAt_ofReal_cpow x hxpos (-s)
    have hmul : HasDerivAt (fun t : ℝ => (Real.log t : ℂ) * (t : ℂ) ^ (-s))
        ((x : ℂ)⁻¹ * (x : ℂ) ^ (-s) + (Real.log x : ℂ) * ((-s) * (x : ℂ) ^ (-s - 1))) x :=
      hlog.mul hpow
    have hinv : (x : ℂ)⁻¹ * (x : ℂ) ^ (-s) = (x : ℂ) ^ (-s - 1) := by
      have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
      rw [sub_eq_add_neg, Complex.cpow_add _ _ hxne, Complex.cpow_neg_one, mul_comm]
    have hval : (x : ℂ)⁻¹ * (x : ℂ) ^ (-s) + (Real.log x : ℂ) * ((-s) * (x : ℂ) ^ (-s - 1)) =
        (1 - s * (Real.log x : ℂ)) * (x : ℂ) ^ (-s - 1) := by rw [hinv]; ring
    rwa [hval] at hmul
  have hcont : ContinuousOn (fun x : ℝ => (1 - s * (Real.log x : ℂ)) * (x : ℂ) ^ (-s - 1))
      (Set.uIcc (step * k + 1 : ℝ) (step * k + 1 + gap : ℝ)) := by
    rw [Set.uIcc_of_le hle]
    refine ContinuousOn.mul ?_ ?_
    · refine continuousOn_const.sub (continuousOn_const.mul ?_)
      intro x hx
      have hxpos : 0 < x := by linarith [hx.1, show (0 : ℝ) ≤ step * k by positivity]
      exact (Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_log hxpos.ne')).continuousWithinAt
    · intro x hx
      have hxpos : 0 < x := by linarith [hx.1, show (0 : ℝ) ≤ step * k by positivity]
      exact (hasDerivAt_ofReal_cpow x hxpos (-s - 1)).continuousAt.continuousWithinAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hcast1 : ((step * k + 1 : ℕ) : ℂ) = (((step * k + 1 : ℝ)) : ℂ) := by push_cast; rfl
  have hcast2 : ((step * k + 1 + gap : ℕ) : ℂ) = (((step * k + 1 + gap : ℝ)) : ℂ) := by
    push_cast; rfl
  unfold altTermDeriv
  rw [hcast1, hcast2, hint]
  ring

private lemma log_le_div_rpow {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    Real.log x ≤ (2 / δ) * x ^ (δ / 2) := by
  have hxpos : 0 < x := by linarith
  have hpow : 0 < x ^ (δ / 2) := Real.rpow_pos_of_pos hxpos _
  have h1 : Real.log (x ^ (δ / 2)) ≤ x ^ (δ / 2) - 1 := Real.log_le_sub_one_of_pos hpow
  rw [Real.log_rpow hxpos] at h1
  have h2 : (δ / 2) * Real.log x ≤ x ^ (δ / 2) := by linarith
  have h3 : (2 / δ) * ((δ / 2) * Real.log x) ≤ (2 / δ) * x ^ (δ / 2) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have hcancel : (2 / δ) * ((δ / 2) * Real.log x) = Real.log x := by field_simp
  linarith

private lemma summable_step_rpow {step : ℕ} (hstep : 1 ≤ step) {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ => (step * k + 1 : ℝ) ^ (-p)) := by
  have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
  have hshift : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ p)⁻¹) :=
    hbase.comp_injective (fun _ _ h => Nat.succ.inj h)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hshift
  rw [Real.rpow_neg (by positivity)]
  apply inv_anti₀ (by positivity)
  have h1 : (1 : ℝ) ≤ (step : ℝ) := Nat.one_le_cast.mpr hstep
  have hle : ((k + 1 : ℕ) : ℝ) ≤ (step * k + 1 : ℝ) := by push_cast; nlinarith
  exact Real.rpow_le_rpow (by positivity) hle (by linarith)

private lemma summable_altTerm {step gap : ℕ} (hstep : 1 ≤ step) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun k : ℕ => altTerm step gap k s) := by
  refine Summable.of_norm_bounded
    (g := fun k : ℕ => ((gap : ℝ) * ‖s‖) * (step * k + 1 : ℝ) ^ (-s.re - 1)) ?_ ?_
  · have h := (summable_step_rpow hstep (p := s.re + 1) (by linarith)).mul_left ((gap : ℝ) * ‖s‖)
    simpa [show -s.re - 1 = -(s.re + 1) by ring] using h
  · intro k
    exact norm_altTerm_le step gap k hs

private lemma altSeries_differentiableOn {step gap : ℕ} (hstep : 1 ≤ step) :
    DifferentiableOn ℂ (altSeries step gap) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  let r : ℝ := s₀.re / 2
  have hr : 0 < r := half_pos hs₀
  let δ : ℝ := s₀.re / 2
  have hδ : 0 < δ := hr
  let M : ℝ := ‖s₀‖ + r
  let B : ℝ := (1 + gap : ℝ)
  let C : ℝ := (gap : ℝ) * (1 + M * (2 / δ) * B ^ (δ / 2))
  have hu : Summable (fun k : ℕ => C * (step * k + 1 : ℝ) ^ (-(δ / 2) - 1)) := by
    have h := (summable_step_rpow hstep (p := δ / 2 + 1) (by linarith)).mul_left C
    simpa [show -(δ / 2) - 1 = -(δ / 2 + 1) by ring] using h
  have hderiv : HasDerivAt (altSeries step gap) (∑' k : ℕ, altTermDeriv step gap k s₀) s₀ := by
    refine hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
      (convex_ball s₀ r).isPreconnected (fun k y _ => altTerm_hasDerivAt step gap k y) ?_
      (Metric.mem_ball_self hr) (summable_altTerm hstep hs₀) (Metric.mem_ball_self hr)
    intro k y hy
    have hdist : ‖y - s₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hy
    have hre : δ ≤ y.re := by
      have habs : |y.re - s₀.re| ≤ ‖y - s₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (y - s₀)
      have := (abs_le.mp (habs.trans hdist.le)).1
      dsimp [δ, r] at *; linarith
    have hnorm : ‖y‖ ≤ M := by
      calc ‖y‖ = ‖(y - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖y - s₀‖ + ‖s₀‖ := norm_add_le _ _
        _ ≤ r + ‖s₀‖ := by linarith
        _ = M := by dsimp [M]; ring
    rw [altTermDeriv_eq_integral]
    have hle : (step * k + 1 : ℝ) ≤ (step * k + 1 + gap : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) gap]
    have hbound : ∀ x ∈ Set.uIoc (step * k + 1 : ℝ) (step * k + 1 + gap : ℝ),
        ‖(1 - y * (Real.log x : ℂ)) * (x : ℂ) ^ (-y - 1)‖ ≤
          (1 + M * (2 / δ) * B ^ (δ / 2)) * (step * k + 1 : ℝ) ^ (-(δ / 2) - 1) := by
      intro x hx
      rw [Set.uIoc_of_le hle] at hx
      have h1x : 1 ≤ x := by linarith [hx.1, show (0 : ℝ) ≤ step * k by positivity]
      have hxpos : 0 < x := by linarith
      have hbase1 : (1 : ℝ) ≤ (step * k + 1 : ℝ) := by linarith [show (0 : ℝ) ≤ step * k by positivity]
      have hbase0 : (0 : ℝ) < (step * k + 1 : ℝ) := by linarith
      have hx_le_B : x ≤ B * (step * k + 1 : ℝ) := by
        dsimp [B]
        have : (0 : ℝ) ≤ (gap : ℝ) * (step * k : ℝ) := by positivity
        linarith [hx.2]
      have hpow_le : x ^ (δ / 2) ≤ B ^ (δ / 2) * (step * k + 1 : ℝ) ^ (δ / 2) := by
        rw [← Real.mul_rpow (by dsimp [B]; positivity) hbase0.le]
        exact Real.rpow_le_rpow hxpos.le hx_le_B (by positivity)
      have hlog0 : 0 ≤ Real.log x := Real.log_nonneg h1x
      have hlog : Real.log x ≤ (2 / δ) * x ^ (δ / 2) := log_le_div_rpow h1x hδ
      have hM0 : 0 ≤ M := (norm_nonneg y).trans hnorm
      have hfactor : ‖1 - y * (Real.log x : ℂ)‖ ≤
          (1 + M * (2 / δ) * B ^ (δ / 2)) * (step * k + 1 : ℝ) ^ (δ / 2) := by
        have h1_le : (1 : ℝ) ≤ (step * k + 1 : ℝ) ^ (δ / 2) :=
          Real.one_le_rpow hbase1 (by positivity)
        calc ‖1 - y * (Real.log x : ℂ)‖
            ≤ ‖(1 : ℂ)‖ + ‖y * (Real.log x : ℂ)‖ := norm_sub_le _ _
          _ = 1 + ‖y‖ * Real.log x := by
              rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog0]
          _ ≤ 1 + M * ((2 / δ) * (B ^ (δ / 2) * (step * k + 1 : ℝ) ^ (δ / 2))) := by
              have hle1 : Real.log x ≤ (2 / δ) * (B ^ (δ / 2) * (step * k + 1 : ℝ) ^ (δ / 2)) :=
                hlog.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
              linarith [mul_le_mul hnorm hle1 hlog0 hM0]
          _ ≤ (step * k + 1 : ℝ) ^ (δ / 2) +
              M * (2 / δ) * B ^ (δ / 2) * (step * k + 1 : ℝ) ^ (δ / 2) := by nlinarith
          _ = (1 + M * (2 / δ) * B ^ (δ / 2)) * (step * k + 1 : ℝ) ^ (δ / 2) := by ring
      have hpow2 : ‖(x : ℂ) ^ (-y - 1)‖ ≤ (step * k + 1 : ℝ) ^ (-δ - 1) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
        have hre' : (-y - 1 : ℂ).re = -y.re - 1 := by simp
        rw [hre']
        calc x ^ (-y.re - 1) ≤ (step * k + 1 : ℝ) ^ (-y.re - 1) :=
              Real.rpow_le_rpow_of_nonpos hbase0 hx.1.le (by linarith)
          _ ≤ (step * k + 1 : ℝ) ^ (-δ - 1) :=
              Real.rpow_le_rpow_of_exponent_le hbase1 (by linarith)
      rw [norm_mul]
      calc ‖1 - y * (Real.log x : ℂ)‖ * ‖(x : ℂ) ^ (-y - 1)‖
          ≤ ((1 + M * (2 / δ) * B ^ (δ / 2)) * (step * k + 1 : ℝ) ^ (δ / 2)) *
              (step * k + 1 : ℝ) ^ (-δ - 1) :=
            mul_le_mul hfactor hpow2 (norm_nonneg _) (by dsimp [B]; positivity)
        _ = (1 + M * (2 / δ) * B ^ (δ / 2)) *
              ((step * k + 1 : ℝ) ^ (δ / 2) * (step * k + 1 : ℝ) ^ (-δ - 1)) := by ring
        _ = (1 + M * (2 / δ) * B ^ (δ / 2)) * (step * k + 1 : ℝ) ^ (-(δ / 2) - 1) := by
            rw [← Real.rpow_add hbase0]; congr 2; ring
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    have hdist' : |(step * k + 1 + gap : ℝ) - (step * k + 1 : ℝ)| = (gap : ℝ) := by
      rw [show (step * k + 1 + gap : ℝ) - (step * k + 1 : ℝ) = (gap : ℝ) by ring]
      exact abs_of_nonneg (Nat.cast_nonneg gap)
    rw [hdist'] at hint
    dsimp [C]
    linarith
  exact hderiv.differentiableAt.differentiableWithinAt

private lemma real_log_50_lt_four : Real.log 50 < 4 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h4 : (2.7 : ℝ) ^ (4 : ℕ) < (Real.exp 1) ^ (4 : ℕ) :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  rw [← Real.exp_nat_mul] at h4
  norm_num at h4 ⊢
  linarith

private lemma re_altTerm_nonneg_of_small_im {step gap k : ℕ}
    (hb : step * k + 1 + gap ≤ 50)
    {s : ℂ} (hre : 0 < s.re) (him0 : 0 ≤ s.im) (him : s.im ≤ 1 / 3) :
    0 ≤ (altTerm step gap k s).re := by
  let f : ℝ → ℝ := fun x => x ^ (-s.re) * Real.cos (s.im * Real.log x)
  have hf_val : ∀ (m : ℕ), 0 < m → (((m : ℂ) ^ (-s)).re) = f (m : ℝ) := by
    intro m hm
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hmpos.ne')]
    rw [← Complex.ofReal_log hmpos.le, Complex.exp_re]
    have hmul_re : ((Real.log (m : ℝ) : ℂ) * (-s)).re = Real.log (m : ℝ) * (-s.re) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
        Complex.neg_im, zero_mul, sub_zero]
    have hmul_im : ((Real.log (m : ℝ) : ℂ) * (-s)).im = -(s.im * Real.log (m : ℝ)) := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
        Complex.neg_im, zero_mul, add_zero]; ring
    rw [hmul_re, hmul_im, Real.cos_neg, ← Real.rpow_def_of_pos hmpos]
  have hre_eq : (altTerm step gap k s).re = f (step * k + 1 : ℝ) - f (step * k + 1 + gap : ℝ) := by
    unfold altTerm
    rw [Complex.sub_re, hf_val (step * k + 1) (by omega), hf_val (step * k + 1 + gap) (by omega)]
    push_cast; rfl
  rw [hre_eq, sub_nonneg]
  have hle : (step * k + 1 : ℝ) ≤ (step * k + 1 + gap : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) gap]
  have hanti : AntitoneOn f (Set.Icc (step * k + 1 : ℝ) (step * k + 1 + gap : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · refine ContinuousOn.mul ?_ ?_
      · intro x hx
        have hxpos : 0 < x := by linarith [hx.1, show (0 : ℝ) ≤ step * k by positivity]
        exact (Real.continuousAt_rpow_const x (-s.re) (Or.inl hxpos.ne')).continuousWithinAt
      · intro x hx
        have hxpos : 0 < x := by linarith [hx.1, show (0 : ℝ) ≤ step * k by positivity]
        exact (Real.continuous_cos.continuousAt.comp
          (continuousAt_const.mul (Real.continuousAt_log hxpos.ne'))).continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxpos : 0 < x := by linarith [hx.1, show (0 : ℝ) ≤ step * k by positivity]
      have h1 : DifferentiableAt ℝ (fun t => t ^ (-s.re)) x :=
        (Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')).differentiableAt
      have h2 : DifferentiableAt ℝ (fun t => Real.cos (s.im * Real.log t)) x :=
        ((Real.hasDerivAt_log hxpos.ne').const_mul s.im).cos.differentiableAt
      exact (h1.mul h2).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx1 : 1 ≤ x := by linarith [hx.1, show (0 : ℝ) ≤ step * k by positivity]
      have hxpos : 0 < x := by linarith
      have hx50 : x ≤ 50 := by
        have hb' : (step * k + 1 + gap : ℝ) ≤ 50 := by exact_mod_cast hb
        linarith [hx.2]
      have h1 : HasDerivAt (fun t => t ^ (-s.re)) ((-s.re) * x ^ (-s.re - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
      have h2 : HasDerivAt (fun t => Real.cos (s.im * Real.log t))
          (-Real.sin (s.im * Real.log x) * (s.im * x⁻¹)) x :=
        ((Real.hasDerivAt_log hxpos.ne').const_mul s.im).cos
      have hf' : HasDerivAt f
          ((-s.re) * x ^ (-s.re - 1) * Real.cos (s.im * Real.log x) +
            x ^ (-s.re) * (-Real.sin (s.im * Real.log x) * (s.im * x⁻¹))) x :=
        h1.mul h2
      rw [hf'.deriv]
      have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
      have hlog_lt : Real.log x < 4 :=
        lt_of_le_of_lt (Real.log_le_log hxpos hx50) real_log_50_lt_four
      have harg0 : 0 ≤ s.im * Real.log x := mul_nonneg him0 hlog0
      have harg_le : s.im * Real.log x ≤ Real.pi / 2 := by
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        nlinarith
      have hcos : 0 ≤ Real.cos (s.im * Real.log x) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], harg_le⟩
      have hsin : 0 ≤ Real.sin (s.im * Real.log x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi harg0 (by linarith [Real.pi_pos])
      have ht1 : 0 ≤ s.re * x ^ (-s.re - 1) * Real.cos (s.im * Real.log x) := by positivity
      have ht2 : 0 ≤ x ^ (-s.re) * (Real.sin (s.im * Real.log x) * (s.im * x⁻¹)) := by positivity
      linarith
  exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

private lemma re_altTerm_zero_gt_quarter {step gap : ℕ} (hgap : 1 ≤ gap)
    {s : ℂ} (hre : 1 / 2 < s.re) :
    (1 / 4 : ℝ) < (altTerm step gap 0 s).re := by
  unfold altTerm
  simp only [mul_zero, zero_add, Nat.cast_one, Complex.one_cpow, Complex.sub_re, Complex.one_re]
  have hm2 : (2 : ℝ) ≤ (1 + gap : ℕ) := by
    have : 2 ≤ 1 + gap := by omega
    exact_mod_cast this
  have hmpos : (0 : ℝ) < (1 + gap : ℕ) := by linarith
  have hre_pow : (((1 + gap : ℕ) : ℂ) ^ (-s)).re =
      ((1 + gap : ℕ) : ℝ) ^ (-s.re) * Real.cos (s.im * Real.log ((1 + gap : ℕ) : ℝ)) := by
    rw [show ((1 + gap : ℕ) : ℂ) = (((1 + gap : ℕ) : ℝ) : ℂ) by norm_cast]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hmpos.ne')]
    rw [← Complex.ofReal_log hmpos.le, Complex.exp_re]
    have hmul_re : ((Real.log ((1 + gap : ℕ) : ℝ) : ℂ) * (-s)).re =
        Real.log ((1 + gap : ℕ) : ℝ) * (-s.re) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
        Complex.neg_im, zero_mul, sub_zero]
    have hmul_im : ((Real.log ((1 + gap : ℕ) : ℝ) : ℂ) * (-s)).im =
        -(s.im * Real.log ((1 + gap : ℕ) : ℝ)) := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
        Complex.neg_im, zero_mul, add_zero]; ring
    rw [hmul_re, hmul_im, Real.cos_neg, ← Real.rpow_def_of_pos hmpos]
  rw [hre_pow]
  have hcos : Real.cos (s.im * Real.log ((1 + gap : ℕ) : ℝ)) ≤ 1 := Real.cos_le_one _
  have hpow_le : ((1 + gap : ℕ) : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hm2 (by linarith)
  have hpow_lt : (2 : ℝ) ^ (-s.re) < (3 / 4 : ℝ) := by
    have h1 : (2 : ℝ) ^ (-s.re) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < (3 / 4 : ℝ) := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
      have hsqrt : Real.sqrt (2 : ℝ)⁻¹ < 3 / 4 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      rwa [Real.sqrt_inv] at hsqrt
    exact h1.trans h2
  have hmul : ((1 + gap : ℕ) : ℝ) ^ (-s.re) * Real.cos (s.im * Real.log ((1 + gap : ℕ) : ℝ)) ≤
      ((1 + gap : ℕ) : ℝ) ^ (-s.re) :=
    mul_le_of_le_one_right (by positivity) hcos
  linarith

private lemma step_rpow_le_telescope (step m : ℕ) (hstep : 1 ≤ step) (hm : 1 ≤ m) :
    (step * (m : ℝ) + 1) ^ (-(3 / 2 : ℝ)) ≤
      (2 / (step : ℝ)) *
        ((Real.sqrt (step * ((m - 1 : ℕ) : ℝ) + 1))⁻¹ - (Real.sqrt (step * (m : ℝ) + 1))⁻¹) := by
  have hstep_pos : (0 : ℝ) < (step : ℝ) := Nat.cast_pos.mpr hstep
  have hA : (0 : ℝ) < step * (m : ℝ) + 1 := by positivity
  have hB : (0 : ℝ) < step * ((m - 1 : ℕ) : ℝ) + 1 := by positivity
  have hsA : 0 < Real.sqrt (step * (m : ℝ) + 1) := Real.sqrt_pos.mpr hA
  have hsB : 0 < Real.sqrt (step * ((m - 1 : ℕ) : ℝ) + 1) := Real.sqrt_pos.mpr hB
  have hBA : (step * ((m - 1 : ℕ) : ℝ) + 1) ≤ (step * (m : ℝ) + 1) := by
    have hm' : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m 1)
    nlinarith
  have hsBA : Real.sqrt (step * ((m - 1 : ℕ) : ℝ) + 1) ≤ Real.sqrt (step * (m : ℝ) + 1) :=
    Real.sqrt_le_sqrt hBA
  have hsub : (step * (m : ℝ) + 1) - (step * ((m - 1 : ℕ) : ℝ) + 1) = (step : ℝ) := by
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hm
    rw [hcast]; ring
  have hpow : (step * (m : ℝ) + 1) ^ (-(3 / 2 : ℝ)) =
      ((step * (m : ℝ) + 1) * Real.sqrt (step * (m : ℝ) + 1))⁻¹ := by
    rw [Real.rpow_neg hA.le]
    congr 1
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hA, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hpow]
  have hdiff : (Real.sqrt (step * ((m - 1 : ℕ) : ℝ) + 1))⁻¹ - (Real.sqrt (step * (m : ℝ) + 1))⁻¹ =
      (step : ℝ) / (Real.sqrt (step * ((m - 1 : ℕ) : ℝ) + 1) * Real.sqrt (step * (m : ℝ) + 1) *
        (Real.sqrt (step * ((m - 1 : ℕ) : ℝ) + 1) + Real.sqrt (step * (m : ℝ) + 1))) := by
    have hsq : Real.sqrt (step * (m : ℝ) + 1) ^ 2 - Real.sqrt (step * ((m - 1 : ℕ) : ℝ) + 1) ^ 2 =
        (step : ℝ) := by
      rw [Real.sq_sqrt hA.le, Real.sq_sqrt hB.le, hsub]
    field_simp [hsB.ne', hsA.ne', (add_pos hsB hsA).ne']
    nlinarith
  rw [hdiff]
  have hcancel : (2 / (step : ℝ)) *
      ((step : ℝ) / (Real.sqrt (step * ((m - 1 : ℕ) : ℝ) + 1) * Real.sqrt (step * (m : ℝ) + 1) *
        (Real.sqrt (step * ((m - 1 : ℕ) : ℝ) + 1) + Real.sqrt (step * (m : ℝ) + 1)))) =
      2 / (Real.sqrt (step * ((m - 1 : ℕ) : ℝ) + 1) * Real.sqrt (step * (m : ℝ) + 1) *
        (Real.sqrt (step * ((m - 1 : ℕ) : ℝ) + 1) + Real.sqrt (step * (m : ℝ) + 1))) := by
    field_simp [hstep_pos.ne']
  rw [hcancel, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hprod : Real.sqrt (step * ((m - 1 : ℕ) : ℝ) + 1) * Real.sqrt (step * (m : ℝ) + 1) ≤
      (step * (m : ℝ) + 1) := by
    calc Real.sqrt (step * ((m - 1 : ℕ) : ℝ) + 1) * Real.sqrt (step * (m : ℝ) + 1)
        ≤ Real.sqrt (step * (m : ℝ) + 1) * Real.sqrt (step * (m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hsBA hsA.le
      _ = step * (m : ℝ) + 1 := Real.mul_self_sqrt hA.le
  have hsum : Real.sqrt (step * ((m - 1 : ℕ) : ℝ) + 1) + Real.sqrt (step * (m : ℝ) + 1) ≤
      2 * Real.sqrt (step * (m : ℝ) + 1) := by linarith
  have hmul := mul_le_mul hprod hsum (by positivity) (by positivity)
  linarith

private lemma tail_step_sum_le (step K : ℕ) (hstep : 1 ≤ step) (hK : 1 ≤ K) :
    ∑' k : ℕ, (step * ((k + K : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) ≤
      (2 / (step : ℝ)) * (Real.sqrt (step * ((K - 1 : ℕ) : ℝ) + 1))⁻¹ := by
  have hsum : Summable (fun k : ℕ => (step * ((k + K : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ))) :=
    (summable_step_rpow hstep (p := 3 / 2) (by norm_num)).comp_injective (add_left_injective K)
  refine hsum.tsum_le_of_sum_le fun s => ?_
  let N : ℕ := s.sup id + 1
  have hsub : s ⊆ Finset.range N := fun k hk =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have h1 : ∑ k ∈ s, (step * ((k + K : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) ≤
      ∑ k ∈ Finset.range N, (step * ((k + K : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
  let g : ℕ → ℝ := fun k => (2 / (step : ℝ)) * (Real.sqrt (step * ((k + K - 1 : ℕ) : ℝ) + 1))⁻¹
  have h2 : ∑ k ∈ Finset.range N, (step * ((k + K : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) ≤
      ∑ k ∈ Finset.range N, (g k - g (k + 1)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    have ht := step_rpow_le_telescope step (k + K) hstep (by omega)
    have hidx : (k + 1) + K - 1 = k + K := by omega
    dsimp [g]
    rw [hidx, ← mul_sub]
    exact ht
  have htel : ∑ k ∈ Finset.range N, (g k - g (k + 1)) = g 0 - g N := by
    simpa using (Finset.sum_range_sub' g N)
  have hg0 : g 0 = (2 / (step : ℝ)) * (Real.sqrt (step * ((K - 1 : ℕ) : ℝ) + 1))⁻¹ := by
    dsimp [g]; simp
  have hgN : 0 ≤ g N := by dsimp [g]; positivity
  calc ∑ k ∈ s, (step * ((k + K : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ))
      ≤ ∑ k ∈ Finset.range N, (step * ((k + K : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := h1
    _ ≤ ∑ k ∈ Finset.range N, (g k - g (k + 1)) := h2
    _ = g 0 - g N := htel
    _ ≤ (2 / (step : ℝ)) * (Real.sqrt (step * ((K - 1 : ℕ) : ℝ) + 1))⁻¹ := by linarith

private lemma altSeries_ne_zero_of_box {step gap K : ℕ}
    (hstep : 1 ≤ step) (hgap : 1 ≤ gap) (hK : 1 ≤ K)
    (hb : step * (K - 1) + 1 + gap ≤ 50)
    (htail : (gap : ℝ) * (5 / 4 : ℝ) * (2 / (step : ℝ)) *
      (Real.sqrt (step * ((K - 1 : ℕ) : ℝ) + 1))⁻¹ < 1 / 4)
    {s : ℂ} (hre1 : 1 / 2 < s.re) (hre2 : s.re < 1) (him0 : 0 ≤ s.im) (him : s.im ≤ 1 / 3) :
    altSeries step gap s ≠ 0 := by
  have hsre0 : 0 < s.re := by linarith
  have hsum := summable_altTerm (gap := gap) hstep hsre0
  have hsplit := hsum.sum_add_tsum_nat_add K
  have hre_split : (altSeries step gap s).re =
      (∑ k ∈ Finset.range K, (altTerm step gap k s).re) +
        (∑' k : ℕ, altTerm step gap (k + K) s).re := by
    unfold altSeries
    rw [← hsplit, Complex.add_re, Complex.re_sum]
  have hhead : (1 / 4 : ℝ) < ∑ k ∈ Finset.range K, (altTerm step gap k s).re := by
    have h0 : 0 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
    have hsub := Finset.add_sum_erase (Finset.range K) (fun k => (altTerm step gap k s).re) h0
    have hrest : 0 ≤ ∑ k ∈ (Finset.range K).erase 0, (altTerm step gap k s).re := by
      refine Finset.sum_nonneg fun k hk => ?_
      have hkK : k ≤ K - 1 := by
        have := Finset.mem_range.mp (Finset.mem_of_mem_erase hk)
        omega
      have hkb : step * k + 1 + gap ≤ 50 := by nlinarith
      exact re_altTerm_nonneg_of_small_im hkb hsre0 him0 him
    linarith [re_altTerm_zero_gt_quarter (step := step) hgap hre1]
  have hsnorm : ‖s‖ ≤ 5 / 4 := by
    have hsq : ‖s‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
    nlinarith [norm_nonneg s]
  have htail_sum : Summable (fun k : ℕ => (step * ((k + K : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ))) :=
    (summable_step_rpow hstep (p := 3 / 2) (by norm_num)).comp_injective (add_left_injective K)
  have htail_norm : ‖∑' k : ℕ, altTerm step gap (k + K) s‖ ≤
      (gap : ℝ) * (5 / 4 : ℝ) * ((2 / (step : ℝ)) * (Real.sqrt (step * ((K - 1 : ℕ) : ℝ) + 1))⁻¹) := by
    have hbound : ∀ k : ℕ, ‖altTerm step gap (k + K) s‖ ≤
        ((gap : ℝ) * (5 / 4 : ℝ)) * (step * ((k + K : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
      intro k
      calc ‖altTerm step gap (k + K) s‖
          ≤ (gap : ℝ) * ‖s‖ * (step * ((k + K : ℕ) : ℝ) + 1) ^ (-s.re - 1) :=
            norm_altTerm_le step gap (k + K) hsre0
        _ ≤ ((gap : ℝ) * (5 / 4 : ℝ)) * (step * ((k + K : ℕ) : ℝ) + 1) ^ (-s.re - 1) := by
            have h1 : (gap : ℝ) * ‖s‖ ≤ (gap : ℝ) * (5 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left hsnorm (Nat.cast_nonneg gap)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ ((gap : ℝ) * (5 / 4 : ℝ)) * (step * ((k + K : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le
              (by linarith [show (0 : ℝ) ≤ step * ((k + K : ℕ) : ℝ) by positivity]) (by linarith)
    have hsum_shift : Summable (fun k : ℕ => ‖altTerm step gap (k + K) s‖) :=
      (hsum.comp_injective (add_left_injective K)).norm
    calc ‖∑' k : ℕ, altTerm step gap (k + K) s‖
        ≤ ∑' k : ℕ, ‖altTerm step gap (k + K) s‖ := norm_tsum_le_tsum_norm hsum_shift
      _ ≤ ∑' k : ℕ, ((gap : ℝ) * (5 / 4 : ℝ)) * (step * ((k + K : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
          Summable.tsum_le_tsum hbound hsum_shift (htail_sum.mul_left _)
      _ = ((gap : ℝ) * (5 / 4 : ℝ)) *
            ∑' k : ℕ, (step * ((k + K : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := tsum_mul_left
      _ ≤ ((gap : ℝ) * (5 / 4 : ℝ)) *
            ((2 / (step : ℝ)) * (Real.sqrt (step * ((K - 1 : ℕ) : ℝ) + 1))⁻¹) :=
          mul_le_mul_of_nonneg_left (tail_step_sum_le step K hstep hK) (by positivity)
  have htail_re : -((gap : ℝ) * (5 / 4 : ℝ) * (2 / (step : ℝ)) *
      (Real.sqrt (step * ((K - 1 : ℕ) : ℝ) + 1))⁻¹) ≤
      (∑' k : ℕ, altTerm step gap (k + K) s).re := by
    have habs : |(∑' k : ℕ, altTerm step gap (k + K) s).re| ≤
        ‖∑' k : ℕ, altTerm step gap (k + K) s‖ := Complex.abs_re_le_norm _
    have hle := (abs_le.mp (habs.trans htail_norm)).1
    linarith
  have hpos : 0 < (altSeries step gap s).re := by linarith
  intro h0
  rw [h0, Complex.zero_re] at hpos
  linarith

private lemma LFunction_mod3_eq_altSeries {χ : DirichletCharacter ℂ 3} (hχ : χ.IsPrimitive)
    {s : ℂ} (hs : 0 < s.re) : χ.LFunction s = altSeries 3 1 s := by
  have hne : χ ≠ 1 := primitive_ne_one (by norm_num) hχ
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUpre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have ha1 : AnalyticOnNhd ℂ χ.LFunction U :=
    (DirichletCharacter.differentiable_LFunction hne).differentiableOn.analyticOnNhd hUopen
  have ha2 : AnalyticOnNhd ℂ (altSeries 3 1) U :=
    (altSeries_differentiableOn (step := 3) (gap := 1) (by norm_num)).analyticOnNhd hUopen
  have hgerm : χ.LFunction =ᶠ[𝓝 (2 : ℂ)] altSeries 3 1 := by
    have hre : ∀ᶠ z in 𝓝 (2 : ℂ), 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hre] with z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
    obtain ⟨h0, h1, h2⟩ := primitive_mod3_values hχ
    have hsum_all : Summable (fun n : ℕ => LSeries.term (fun m => χ (m : ZMod 3)) z n) := by
      have hbase := Real.summable_nat_rpow_inv.mpr hz
      refine Summable.of_norm_bounded hbase fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp only [LSeries.term_zero, norm_zero, Nat.cast_zero]; positivity
      · simp only [LSeries.term_of_ne_zero hn, norm_div]
        have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hden : ‖(n : ℂ) ^ z‖ = (n : ℝ) ^ z.re := by
          rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast]
          exact Complex.norm_cpow_eq_rpow_re_of_pos hpos z
        have hchi : ‖χ (n : ZMod 3)‖ ≤ 1 := by
          have : (n : ZMod 3) = 0 ∨ (n : ZMod 3) = 1 ∨ (n : ZMod 3) = 2 :=
            (by decide : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2) (n : ZMod 3)
          rcases this with h | h | h <;> rw [h] <;> simp [h0, h1, h2]
        rw [hden, div_eq_mul_inv]
        exact mul_le_of_le_one_left (by positivity) hchi
    have hsum_k : ∀ r : Fin 3, Summable (fun k : ℕ =>
        LSeries.term (fun m => χ (m : ZMod 3)) z (3 * k + r.val)) := fun r =>
      hsum_all.comp_injective (fun _ _ heq => by omega)
    have hsplit : LSeries (fun m => χ (m : ZMod 3)) z =
        ∑ r : Fin 3, ∑' k : ℕ, LSeries.term (fun m => χ (m : ZMod 3)) z (3 * k + r.val) := by
      unfold LSeries
      let e : Fin 3 × ℕ ≃ ℕ :=
        { toFun := fun p => 3 * p.2 + p.1.val
          invFun := fun n => (⟨n % 3, Nat.mod_lt n (by norm_num)⟩, n / 3)
          left_inv := fun ⟨r, k⟩ => by
            ext
            · dsimp; have := r.2; omega
            · dsimp; have := r.2; omega
          right_inv := fun n => by dsimp; omega }
      rw [← e.tsum_eq]
      have hsum_prod : Summable (fun p : Fin 3 × ℕ =>
          LSeries.term (fun m => χ (m : ZMod 3)) z (e p)) :=
        hsum_all.comp_injective e.injective
      rw [hsum_prod.tsum_prod' (fun r => hsum_k r), tsum_fintype]
      rfl
    rw [hsplit, Fin.sum_univ_three]
    have hterm0 : (∑' k : ℕ, LSeries.term (fun m => χ (m : ZMod 3)) z (3 * k + 0)) = 0 := by
      have hzero : ∀ k : ℕ, LSeries.term (fun m => χ (m : ZMod 3)) z (3 * k + 0) = 0 := by
        intro k
        rcases eq_or_ne k 0 with rfl | hk
        · simp [LSeries.term]
        · rw [LSeries.term_of_ne_zero (by omega)]
          have hmod : ((3 * k + 0 : ℕ) : ZMod 3) = 0 := by
            rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]; simp
          rw [hmod, h0, zero_div]
      rw [tsum_congr hzero, tsum_zero]
    have hterm1 : (∑' k : ℕ, LSeries.term (fun m => χ (m : ZMod 3)) z (3 * k + 1)) =
        ∑' k : ℕ, ((3 * k + 1 : ℕ) : ℂ) ^ (-z) := by
      refine tsum_congr fun k => ?_
      rw [LSeries.term_of_ne_zero (by omega)]
      have hmod : ((3 * k + 1 : ℕ) : ZMod 3) = 1 := by
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]; simp
      rw [hmod, h1, Complex.cpow_neg, one_div]
    have hterm2 : (∑' k : ℕ, LSeries.term (fun m => χ (m : ZMod 3)) z (3 * k + 2)) =
        ∑' k : ℕ, -(((3 * k + 2 : ℕ) : ℂ) ^ (-z)) := by
      refine tsum_congr fun k => ?_
      rw [LSeries.term_of_ne_zero (by omega)]
      have hmod : ((3 * k + 2 : ℕ) : ZMod 3) = 2 := by
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]; simp
      rw [hmod, h2, Complex.cpow_neg, neg_div, one_div]
    have hs1 : Summable (fun k : ℕ => ((3 * k + 1 : ℕ) : ℂ) ^ (-z)) := by
      refine (hsum_k 1).congr fun k => ?_
      change LSeries.term (fun m => χ (m : ZMod 3)) z (3 * k + 1) = _
      rw [LSeries.term_of_ne_zero (by omega)]
      have hmod : ((3 * k + 1 : ℕ) : ZMod 3) = 1 := by
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]; simp
      rw [hmod, h1, Complex.cpow_neg, one_div]
    have hs2 : Summable (fun k : ℕ => -(((3 * k + 2 : ℕ) : ℂ) ^ (-z))) := by
      refine (hsum_k 2).congr fun k => ?_
      change LSeries.term (fun m => χ (m : ZMod 3)) z (3 * k + 2) = _
      rw [LSeries.term_of_ne_zero (by omega)]
      have hmod : ((3 * k + 2 : ℕ) : ZMod 3) = 2 := by
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]; simp
      rw [hmod, h2, Complex.cpow_neg, neg_div, one_div]
    rw [Fin.val_zero, Fin.val_one, Fin.val_two, hterm0, zero_add, hterm1, hterm2, ← hs1.tsum_add hs2]
    unfold altSeries altTerm
    refine tsum_congr fun k => ?_
    ring
  exact ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hUpre (by show (0 : ℝ) < (2 : ℂ).re; norm_num)
    hgerm hs

private lemma LFunction_mod4_eq_altSeries {χ : DirichletCharacter ℂ 4} (hχ : χ.IsPrimitive)
    {s : ℂ} (hs : 0 < s.re) : χ.LFunction s = altSeries 4 2 s := by
  have hne : χ ≠ 1 := primitive_ne_one (by norm_num) hχ
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUpre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have ha1 : AnalyticOnNhd ℂ χ.LFunction U :=
    (DirichletCharacter.differentiable_LFunction hne).differentiableOn.analyticOnNhd hUopen
  have ha2 : AnalyticOnNhd ℂ (altSeries 4 2) U :=
    (altSeries_differentiableOn (step := 4) (gap := 2) (by norm_num)).analyticOnNhd hUopen
  have hgerm : χ.LFunction =ᶠ[𝓝 (2 : ℂ)] altSeries 4 2 := by
    have hre : ∀ᶠ z in 𝓝 (2 : ℂ), 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hre] with z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
    obtain ⟨h0, h1, h2, h3⟩ := primitive_mod4_values hχ
    have hsum_all : Summable (fun n : ℕ => LSeries.term (fun m => χ (m : ZMod 4)) z n) := by
      have hbase := Real.summable_nat_rpow_inv.mpr hz
      refine Summable.of_norm_bounded hbase fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp only [LSeries.term_zero, norm_zero, Nat.cast_zero]; positivity
      · simp only [LSeries.term_of_ne_zero hn, norm_div]
        have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hden : ‖(n : ℂ) ^ z‖ = (n : ℝ) ^ z.re := by
          rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast]
          exact Complex.norm_cpow_eq_rpow_re_of_pos hpos z
        have hchi : ‖χ (n : ZMod 4)‖ ≤ 1 := by
          have : (n : ZMod 4) = 0 ∨ (n : ZMod 4) = 1 ∨ (n : ZMod 4) = 2 ∨ (n : ZMod 4) = 3 :=
            (by decide : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) (n : ZMod 4)
          rcases this with h | h | h | h <;> rw [h] <;> simp [h0, h1, h2, h3]
        rw [hden, div_eq_mul_inv]
        exact mul_le_of_le_one_left (by positivity) hchi
    have hsum_k : ∀ r : Fin 4, Summable (fun k : ℕ =>
        LSeries.term (fun m => χ (m : ZMod 4)) z (4 * k + r.val)) := fun r =>
      hsum_all.comp_injective (fun _ _ heq => by omega)
    have hsplit : LSeries (fun m => χ (m : ZMod 4)) z =
        ∑ r : Fin 4, ∑' k : ℕ, LSeries.term (fun m => χ (m : ZMod 4)) z (4 * k + r.val) := by
      unfold LSeries
      let e : Fin 4 × ℕ ≃ ℕ :=
        { toFun := fun p => 4 * p.2 + p.1.val
          invFun := fun n => (⟨n % 4, Nat.mod_lt n (by norm_num)⟩, n / 4)
          left_inv := fun ⟨r, k⟩ => by
            ext
            · dsimp; have := r.2; omega
            · dsimp; have := r.2; omega
          right_inv := fun n => by dsimp; omega }
      rw [← e.tsum_eq]
      have hsum_prod : Summable (fun p : Fin 4 × ℕ =>
          LSeries.term (fun m => χ (m : ZMod 4)) z (e p)) :=
        hsum_all.comp_injective e.injective
      rw [hsum_prod.tsum_prod' (fun r => hsum_k r), tsum_fintype]
      rfl
    rw [hsplit, Fin.sum_univ_four]
    have hterm0 : (∑' k : ℕ, LSeries.term (fun m => χ (m : ZMod 4)) z (4 * k + 0)) = 0 := by
      have hzero : ∀ k : ℕ, LSeries.term (fun m => χ (m : ZMod 4)) z (4 * k + 0) = 0 := by
        intro k
        rcases eq_or_ne k 0 with rfl | hk
        · simp [LSeries.term]
        · rw [LSeries.term_of_ne_zero (by omega)]
          have hmod : ((4 * k + 0 : ℕ) : ZMod 4) = 0 := by
            rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]; simp
          rw [hmod, h0, zero_div]
      rw [tsum_congr hzero, tsum_zero]
    have hterm2 : (∑' k : ℕ, LSeries.term (fun m => χ (m : ZMod 4)) z (4 * k + 2)) = 0 := by
      have hzero : ∀ k : ℕ, LSeries.term (fun m => χ (m : ZMod 4)) z (4 * k + 2) = 0 := by
        intro k
        rw [LSeries.term_of_ne_zero (by omega)]
        have hmod : ((4 * k + 2 : ℕ) : ZMod 4) = 2 := by
          rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]; simp
        rw [hmod, h2, zero_div]
      rw [tsum_congr hzero, tsum_zero]
    have hterm1 : (∑' k : ℕ, LSeries.term (fun m => χ (m : ZMod 4)) z (4 * k + 1)) =
        ∑' k : ℕ, ((4 * k + 1 : ℕ) : ℂ) ^ (-z) := by
      refine tsum_congr fun k => ?_
      rw [LSeries.term_of_ne_zero (by omega)]
      have hmod : ((4 * k + 1 : ℕ) : ZMod 4) = 1 := by
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]; simp
      rw [hmod, h1, Complex.cpow_neg, one_div]
    have hterm3 : (∑' k : ℕ, LSeries.term (fun m => χ (m : ZMod 4)) z (4 * k + 3)) =
        ∑' k : ℕ, -(((4 * k + 3 : ℕ) : ℂ) ^ (-z)) := by
      refine tsum_congr fun k => ?_
      rw [LSeries.term_of_ne_zero (by omega)]
      have hmod : ((4 * k + 3 : ℕ) : ZMod 4) = 3 := by
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]; simp
      rw [hmod, h3, Complex.cpow_neg, neg_div, one_div]
    have hs1 : Summable (fun k : ℕ => ((4 * k + 1 : ℕ) : ℂ) ^ (-z)) := by
      refine (hsum_k 1).congr fun k => ?_
      change LSeries.term (fun m => χ (m : ZMod 4)) z (4 * k + 1) = _
      rw [LSeries.term_of_ne_zero (by omega)]
      have hmod : ((4 * k + 1 : ℕ) : ZMod 4) = 1 := by
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]; simp
      rw [hmod, h1, Complex.cpow_neg, one_div]
    have hs3 : Summable (fun k : ℕ => -(((4 * k + 3 : ℕ) : ℂ) ^ (-z))) := by
      refine (hsum_k 3).congr fun k => ?_
      change LSeries.term (fun m => χ (m : ZMod 4)) z (4 * k + 3) = _
      rw [LSeries.term_of_ne_zero (by omega)]
      have hmod : ((4 * k + 3 : ℕ) : ZMod 4) = 3 := by
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]; simp
      rw [hmod, h3, Complex.cpow_neg, neg_div, one_div]
    change (∑' k : ℕ, LSeries.term (fun m => χ (m : ZMod 4)) z (4 * k + 0)) +
        (∑' k : ℕ, LSeries.term (fun m => χ (m : ZMod 4)) z (4 * k + 1)) +
        (∑' k : ℕ, LSeries.term (fun m => χ (m : ZMod 4)) z (4 * k + 2)) +
        (∑' k : ℕ, LSeries.term (fun m => χ (m : ZMod 4)) z (4 * k + 3)) = altSeries 4 2 z
    rw [hterm0, zero_add, hterm2, add_zero, hterm1, hterm3, ← hs1.tsum_add hs3]
    unfold altSeries altTerm
    refine tsum_congr fun k => ?_
    ring
  exact ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hUpre (by show (0 : ℝ) < (2 : ℂ).re; norm_num)
    hgerm hs

private lemma LFunction_mod3_ne_zero_of_box {χ : DirichletCharacter ℂ 3} (hχ : χ.IsPrimitive)
    {s : ℂ} (hre1 : 1 / 2 < s.re) (hre2 : s.re < 1) (him0 : 0 ≤ s.im) (him : s.im ≤ 1 / 3) :
    χ.LFunction s ≠ 0 := by
  rw [LFunction_mod3_eq_altSeries hχ (by linarith)]
  refine altSeries_ne_zero_of_box (step := 3) (gap := 1) (K := 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ hre1 hre2 him0 him
  have hsqrt : (6 : ℝ) < Real.sqrt (((3 : ℕ) : ℝ) * (((16 - 1 : ℕ) : ℝ)) + 1) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hinv : (Real.sqrt (((3 : ℕ) : ℝ) * (((16 - 1 : ℕ) : ℝ)) + 1))⁻¹ < (6 : ℝ)⁻¹ :=
    inv_strictAnti₀ (by norm_num) hsqrt
  have hcast : ((1 : ℕ) : ℝ) * (5 / 4 : ℝ) * (2 / ((3 : ℕ) : ℝ)) = 5 / 6 := by norm_num
  rw [hcast]
  nlinarith

private lemma LFunction_mod4_ne_zero_of_box {χ : DirichletCharacter ℂ 4} (hχ : χ.IsPrimitive)
    {s : ℂ} (hre1 : 1 / 2 < s.re) (hre2 : s.re < 1) (him0 : 0 ≤ s.im) (him : s.im ≤ 1 / 3) :
    χ.LFunction s ≠ 0 := by
  rw [LFunction_mod4_eq_altSeries hχ (by linarith)]
  refine altSeries_ne_zero_of_box (step := 4) (gap := 2) (K := 12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ hre1 hre2 him0 him
  have hsqrt : (6 : ℝ) < Real.sqrt (((4 : ℕ) : ℝ) * (((12 - 1 : ℕ) : ℝ)) + 1) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hinv : (Real.sqrt (((4 : ℕ) : ℝ) * (((12 - 1 : ℕ) : ℝ)) + 1))⁻¹ < (6 : ℝ)⁻¹ :=
    inv_strictAnti₀ (by norm_num) hsqrt
  have hcast : ((2 : ℕ) : ℝ) * (5 / 4 : ℝ) * (2 / ((4 : ℕ) : ℝ)) = 5 / 4 := by norm_num
  rw [hcast]
  nlinarith

/-- Upper right half-strip nonvanishing for quadratic primitive Dirichlet characters (`χ ^ 2 = 1`,
conductor `q ≥ 3`), with the low-height rectangle `0 ≤ Im s ≤ 1 / 3` already excluded for
`q = 3` and `q = 4`. -/
def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ^ 2 = 1 →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 ≤ s.im → ((q = 3 ∨ q = 4) → 1 / 3 < s.im) →
      χ.LFunction s ≠ 0

/-- Upper right half-strip nonvanishing for non-quadratic primitive Dirichlet characters
(`χ ^ 2 ≠ 1`, which necessarily have conductor `q ≥ 5`). -/
def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q], 5 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ^ 2 ≠ 1 →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 ≤ s.im → χ.LFunction s ≠ 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1.H3 := by
  intro h1 h2 q _ hq χ hχ s hre1 hre2
  have hupper : ∀ (χ' : DirichletCharacter ℂ q), χ'.IsPrimitive →
      ∀ z : ℂ, 1 / 2 < z.re → z.re < 1 → 0 ≤ z.im → χ'.LFunction z ≠ 0 := by
    intro χ' hχ' z hz1 hz2 hzim
    by_cases hsq : χ' ^ 2 = 1
    · by_cases hbox : (q = 3 ∨ q = 4) ∧ z.im ≤ 1 / 3
      · rcases hbox with ⟨rfl | rfl, hzim'⟩
        · exact LFunction_mod3_ne_zero_of_box hχ' hz1 hz2 hzim hzim'
        · exact LFunction_mod4_ne_zero_of_box hχ' hz1 hz2 hzim hzim'
      · refine h1 q hq χ' hχ' hsq z hz1 hz2 hzim ?_
        intro hq34
        by_contra hle
        exact hbox ⟨hq34, not_lt.mp hle⟩
    · have hq5 : 5 ≤ q := by
        by_contra hlt
        exact hsq (primitive_sq_eq_one_of_le_four hq (by omega) hχ')
      exact h2 q hq5 χ' hχ' hsq z hz1 hz2 hzim
  rcases le_or_gt 0 s.im with him0 | him_neg
  · exact hupper χ hχ s hre1 hre2 him0
  · intro hz
    have hconj : χ⁻¹.LFunction ((starRingEnd ℂ) s) = 0 := by
      rw [← LFunction_conj_eq_inv hq hχ ((starRingEnd ℂ) s), Complex.conj_conj, hz, map_zero]
    exact hupper χ⁻¹ (primitive_inv hχ) ((starRingEnd ℂ) s)
      (by simpa using hre1) (by simpa using hre2) (by simp; linarith) hconj

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R1
