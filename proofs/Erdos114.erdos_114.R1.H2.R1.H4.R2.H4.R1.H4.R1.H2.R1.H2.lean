import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H4_R1_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H4_R1_H2_R1.H2 states the same proposition as OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2,
-- solved in proofs/Erdos114.erdos_114.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.lean (LTS b8d53f3). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b8d53f31c5dbe2b5e8a3663e58b2261549ee310a/proofs/Erdos114.erdos_114.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.lean (via LTS Wiki)

open Polynomial MeasureTheory Real
open scoped ENNReal

namespace Erdos114H2Work

private lemma complex_eq_norm_mul_exp_arctan {w : ℂ} (hw : 0 < w.re) :
    w = (‖w‖ : ℂ) * Complex.exp ((Real.arctan (w.im / w.re) : ℂ) * Complex.I) := by
  have hnorm : ‖w‖ = Real.sqrt (w.re ^ 2 + w.im ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    ring_nf
  have hsq : Real.sqrt (1 + (w.im / w.re) ^ 2) = ‖w‖ / w.re := by
    have h1 : 1 + (w.im / w.re) ^ 2 = (w.re ^ 2 + w.im ^ 2) / w.re ^ 2 := by
      field_simp [hw.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hw.le, ← hnorm]
  have hnorm_pos : 0 < ‖w‖ := by
    have : 0 < w.re ^ 2 + w.im ^ 2 := by positivity
    rw [hnorm]; exact Real.sqrt_pos.2 this
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
    rw [Real.cos_arctan, hsq]
    field_simp [hw.ne', hnorm_pos.ne']
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, mul_one]
    rw [Real.sin_arctan, hsq]
    field_simp [hw.ne', hnorm_pos.ne']
    ring

private lemma arctan_div_sqrt_eq_arcsin {h T : ℝ} (hT : 0 < T) (hh : |h| < T) :
    Real.arctan (h / Real.sqrt (T ^ 2 - h ^ 2)) = Real.arcsin (h / T) := by
  have hsub : 0 < T ^ 2 - h ^ 2 := by nlinarith [abs_lt.1 hh]
  have hrt : 0 < Real.sqrt (T ^ 2 - h ^ 2) := Real.sqrt_pos.2 hsub
  have h1 : Real.sin (Real.arctan (h / Real.sqrt (T ^ 2 - h ^ 2))) = h / T := by
    rw [Real.sin_arctan]
    have hsq : Real.sqrt (1 + (h / Real.sqrt (T ^ 2 - h ^ 2)) ^ 2) =
        T / Real.sqrt (T ^ 2 - h ^ 2) := by
      have h2 : 1 + (h / Real.sqrt (T ^ 2 - h ^ 2)) ^ 2 = T ^ 2 / (T ^ 2 - h ^ 2) := by
        field_simp [hrt.ne']
        rw [Real.sq_sqrt hsub.le]
        ring
      rw [h2, Real.sqrt_div (by positivity), Real.sqrt_sq hT.le]
    rw [hsq]
    field_simp [hrt.ne', hT.ne']
  rw [← h1, Real.arcsin_sin (Real.neg_pi_div_two_lt_arctan _).le (Real.arctan_lt_pi_div_two _).le]

private lemma abs_arctan_le_abs (t : ℝ) : |Real.arctan t| ≤ |t| := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → Real.arctan x ≤ x := by
    intro x hx
    have hmono : MonotoneOn (fun y => y - Real.arctan y) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_id.sub Real.continuous_arctan).continuousOn
      · intro y _
        exact ((hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)).differentiableAt.differentiableWithinAt
      · intro y _
        have hd : HasDerivAt (fun z => z - Real.arctan z) (1 - 1 / (1 + y ^ 2)) y :=
          (hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)
        rw [hd.deriv]
        have : 1 / (1 + y ^ 2) ≤ (1 : ℝ) := div_le_one_of_le₀ (by nlinarith) (by positivity)
        linarith
    have := hmono (Set.mem_Ici.2 le_rfl) hx hx
    simp only [Real.arctan_zero, sub_zero] at this
    linarith
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (Real.arctan_nonneg.2 ht), abs_of_nonneg ht]
    exact hnonneg t ht
  · have hnt : 0 ≤ -t := by linarith
    have hat_np : Real.arctan t ≤ 0 := by
      have h := Real.arctan_strictMono.monotone ht
      simpa [Real.arctan_zero] using h
    rw [abs_of_nonpos hat_np, abs_of_nonpos ht, ← Real.arctan_neg]
    exact hnonneg (-t) hnt

private lemma integral_arcsin_abs_div {T : ℝ} (hT : 0 < T) :
    ∫ h in Set.Ioo (-T) T, Real.arcsin (|h| / T) = (π - 2) * T := by
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hcont : Continuous (fun h : ℝ => Real.arcsin (|h| / T)) :=
    Real.continuous_arcsin.comp (continuous_abs.div_const T)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-T) 0) (hcont.intervalIntegrable 0 T)]
  have hleft : ∫ h in (-T)..0, Real.arcsin (|h| / T) = ∫ h in (0 : ℝ)..T, Real.arcsin (|h| / T) := by
    have := intervalIntegral.integral_comp_neg
      (f := fun h : ℝ => Real.arcsin (|h| / T)) (a := -T) (b := 0)
    simp only [neg_zero, neg_neg, abs_neg] at this
    exact this
  rw [hleft, ← two_mul]
  have heq : ∫ h in (0 : ℝ)..T, Real.arcsin (|h| / T) = ∫ h in (0 : ℝ)..T, Real.arcsin (h / T) := by
    apply intervalIntegral.integral_congr
    intro h hh
    rw [Set.uIcc_of_le hT.le] at hh
    dsimp only
    rw [abs_of_nonneg hh.1]
  rw [heq]
  let F : ℝ → ℝ := fun h => h * Real.arcsin (h / T) + T * Real.sqrt (1 - (h / T) ^ 2)
  have hF_cont : ContinuousOn F (Set.Icc 0 T) := by
    have h1 : Continuous F :=
      (continuous_id.mul (Real.continuous_arcsin.comp (continuous_id.div_const T))).add
        (continuous_const.mul (Real.continuous_sqrt.comp
          (continuous_const.sub ((continuous_id.div_const T).pow 2))))
    exact h1.continuousOn
  have hF_deriv : ∀ h ∈ Set.Ioo 0 T, HasDerivAt F (Real.arcsin (h / T)) h := by
    intro h hh
    have hsub : 0 < 1 - (h / T) ^ 2 := by
      have hlt : h / T < 1 := (div_lt_one hT).2 hh.2
      have hpos : 0 < h / T := div_pos hh.1 hT
      nlinarith
    have hd1 : HasDerivAt (fun x => x / T) (1 / T) h := by
      simpa using (hasDerivAt_id h).div_const T
    have hd_arcsin : HasDerivAt (fun x => Real.arcsin (x / T))
        (1 / Real.sqrt (1 - (h / T) ^ 2) * (1 / T)) h :=
      (Real.hasDerivAt_arcsin (by
        have hpos : 0 < h / T := div_pos hh.1 hT
        linarith) (by
        have hlt : h / T < 1 := (div_lt_one hT).2 hh.2
        linarith)).comp h hd1
    have hd_left : HasDerivAt (fun x => x * Real.arcsin (x / T))
        (1 * Real.arcsin (h / T) + h * (1 / Real.sqrt (1 - (h / T) ^ 2) * (1 / T))) h :=
      (hasDerivAt_id h).fun_mul hd_arcsin
    have hd_sq : HasDerivAt (fun x => 1 - (x / T) ^ 2) (0 - 2 * (h / T) ^ (2 - 1) * (1 / T)) h :=
      (hasDerivAt_const h (1 : ℝ)).fun_sub (hd1.pow 2)
    have hd_sqrt : HasDerivAt (fun x => Real.sqrt (1 - (x / T) ^ 2))
        ((0 - 2 * (h / T) ^ (2 - 1) * (1 / T)) / (2 * Real.sqrt (1 - (h / T) ^ 2))) h :=
      hd_sq.sqrt hsub.ne'
    have hd_right : HasDerivAt (fun x => T * Real.sqrt (1 - (x / T) ^ 2))
        (T * ((0 - 2 * (h / T) ^ (2 - 1) * (1 / T)) / (2 * Real.sqrt (1 - (h / T) ^ 2)))) h :=
      hd_sqrt.const_mul T
    have hd_tot := hd_left.fun_add hd_right
    have hrt_ne : Real.sqrt (1 - (h / T) ^ 2) ≠ 0 := (Real.sqrt_pos.2 hsub).ne'
    refine hd_tot.congr_deriv ?_
    have hpow1 : (h / T) ^ (2 - 1) = h / T := pow_one _
    rw [hpow1]
    field_simp [hT.ne', hrt_ne]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hF_cont hF_deriv
    ((Real.continuous_arcsin.comp (continuous_id.div_const T)).intervalIntegrable 0 T)
  rw [hFTC]
  simp only [F, div_self hT.ne', one_pow, sub_self, Real.sqrt_zero, mul_zero, add_zero,
    zero_div, Real.arcsin_zero, Real.arcsin_one]
  norm_num
  ring

private lemma int_mul_pi_mem_Ioo_finite (a b : ℝ) :
    ({j : ℤ | (j : ℝ) * π ∈ Set.Ioo a b}).Finite := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hsub : {j : ℤ | (j : ℝ) * π ∈ Set.Ioo a b} ⊆
      Set.Icc (Int.floor (a / π)) (Int.ceil (b / π)) := by
    intro j hj
    constructor
    · have h1 : (Int.floor (a / π) : ℝ) < (j : ℝ) :=
        lt_of_le_of_lt (Int.floor_le (a / π)) ((div_lt_iff₀ hpi).2 hj.1)
      exact (Int.cast_lt (R := ℝ).1 h1).le
    · have h2 : (j : ℝ) < (Int.ceil (b / π) : ℝ) :=
        lt_of_lt_of_le ((lt_div_iff₀ hpi).2 hj.2) (Int.le_ceil (b / π))
      exact (Int.cast_lt (R := ℝ).1 h2).le
  exact (Set.finite_Icc _ _).subset hsub

private lemma ncard_int_mul_pi_eq_tsum (a b : ℝ) :
    (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo a b}).ncard : ℝ≥0∞) =
    ∑' j : ℤ, if (j : ℝ) * π ∈ Set.Ioo a b then (1 : ℝ≥0∞) else 0 := by
  let S : Set ℤ := {j : ℤ | (j : ℝ) * π ∈ Set.Ioo a b}
  have hSfin := int_mul_pi_mem_Ioo_finite a b
  rw [tsum_eq_sum (s := hSfin.toFinset)]
  · have hsum : ∑ j ∈ hSfin.toFinset, (if (j : ℝ) * π ∈ Set.Ioo a b then (1 : ℝ≥0∞) else 0) =
        ∑ _j ∈ hSfin.toFinset, (1 : ℝ≥0∞) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjS : (j : ℝ) * π ∈ Set.Ioo a b := (Set.Finite.mem_toFinset hSfin).1 hj
      rw [if_pos hjS]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card S hSfin]
  · intro j hj
    have hjS : ¬ ((j : ℝ) * π ∈ Set.Ioo a b) := fun h => hj ((Set.Finite.mem_toFinset hSfin).2 h)
    rw [if_neg hjS]

private lemma measurable_lattice_count {n : ℕ} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    Measurable (fun p : ℝ × ℝ =>
      (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * p.1 + u p.2) ((n : ℝ) * p.1 + v p.2)}).ncard : ℝ≥0∞)) := by
  have heq : (fun p : ℝ × ℝ =>
      (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * p.1 + u p.2) ((n : ℝ) * p.1 + v p.2)}).ncard : ℝ≥0∞)) =
      fun p : ℝ × ℝ => ∑' j : ℤ, Set.indicator
        {q : ℝ × ℝ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * q.1 + u q.2) ((n : ℝ) * q.1 + v q.2)}
        (fun _ => (1 : ℝ≥0∞)) p := by
    ext p
    rw [ncard_int_mul_pi_eq_tsum]
    congr 1; ext j
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [heq]
  refine Measurable.tsum fun j => measurable_const.indicator ?_
  have ho1 : IsOpen {q : ℝ × ℝ | (n : ℝ) * q.1 + u q.2 < (j : ℝ) * π} :=
    isOpen_lt ((continuous_const.mul continuous_fst).add (hu.comp continuous_snd)) continuous_const
  have ho2 : IsOpen {q : ℝ × ℝ | (j : ℝ) * π < (n : ℝ) * q.1 + v q.2} :=
    isOpen_lt continuous_const ((continuous_const.mul continuous_fst).add (hv.comp continuous_snd))
  exact (ho1.inter ho2).measurableSet

private lemma lintegral_int_mul_pi_mem_Ioo {n : ℕ} (hn : 0 < n) {u v : ℝ} (_huv : u ≤ v) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) π,
      (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + u) ((n : ℝ) * θ + v)}).ncard : ℝ≥0∞) =
      ENNReal.ofReal (v - u) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hpt : ∀ θ : ℝ,
      (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + u) ((n : ℝ) * θ + v)}).ncard : ℝ≥0∞) =
      ∑' j : ℤ, Set.indicator
        {t : ℝ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * t + u) ((n : ℝ) * t + v)}
        (fun _ => (1 : ℝ≥0∞)) θ := by
    intro θ
    rw [ncard_int_mul_pi_eq_tsum]
    congr 1; ext j
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  simp_rw [hpt]
  rw [MeasureTheory.lintegral_tsum]
  · have hterm : ∀ j : ℤ,
        ∫⁻ θ in Set.Ioo (0 : ℝ) π,
          Set.indicator {t : ℝ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * t + u) ((n : ℝ) * t + v)}
            (fun _ => (1 : ℝ≥0∞)) θ =
        ENNReal.ofReal ((n : ℝ)⁻¹) *
          volume (Set.Ico (0 : ℝ) ((n : ℝ) * π) ∩ Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u)) := by
      intro j
      have hset : {t : ℝ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * t + u) ((n : ℝ) * t + v)} =
          (fun t : ℝ => (n : ℝ) * t) ⁻¹' Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u) := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_preimage]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [hset, MeasureTheory.lintegral_indicator (measurableSet_Ioo.preimage (measurable_const_mul _))]
      simp only [MeasureTheory.lintegral_const, one_mul, Measure.restrict_apply_univ,
        Measure.restrict_apply (measurableSet_Ioo.preimage (measurable_const_mul _))]
      have hpre : Set.Ioo (0 : ℝ) π =
          (fun t : ℝ => (n : ℝ) * t) ⁻¹' Set.Ioo (0 : ℝ) ((n : ℝ) * π) := by
        ext t
        simp only [Set.mem_Ioo, Set.mem_preimage]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨mul_pos hnR h1, mul_lt_mul_of_pos_left h2 hnR⟩
        · rintro ⟨h1, h2⟩
          exact ⟨(mul_pos_iff_of_pos_left hnR).1 h1, (mul_lt_mul_iff_right₀ hnR).1 h2⟩
      rw [hpre, Set.inter_comm, ← Set.preimage_inter, Real.volume_preimage_mul_left hnR.ne']
      rw [abs_of_pos (inv_pos.2 hnR)]
      congr 1
      apply MeasureTheory.measure_congr
      have hnull : (Set.Ioo (0 : ℝ) ((n : ℝ) * π) : Set ℝ) =ᵐ[volume]
          Set.Ico (0 : ℝ) ((n : ℝ) * π) := MeasureTheory.Ioo_ae_eq_Ico
      filter_upwards [hnull] with x hx
      exact propext (and_congr_left' (eq_iff_iff.1 hx))
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left]
    have hsplit : ∀ j : ℤ,
        volume (Set.Ico (0 : ℝ) ((n : ℝ) * π) ∩ Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u)) =
        ∑ r ∈ Finset.range n,
          volume (Set.Ico ((r : ℝ) * π) (((r : ℝ) + 1) * π) ∩
            Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u)) := by
      intro j
      have hunion : Set.Ico (0 : ℝ) ((n : ℝ) * π) =
          ⋃ r ∈ Finset.range n, Set.Ico ((r : ℝ) * π) (((r : ℝ) + 1) * π) := by
        ext x
        simp only [Set.mem_Ico, Set.mem_iUnion, Finset.mem_range, exists_prop]
        constructor
        · rintro ⟨hx0, hxn⟩
          refine ⟨Nat.floor (x / π), ?_, ?_, ?_⟩
          · have : x / π < (n : ℝ) := (div_lt_iff₀ hpi).2 hxn
            exact (Nat.floor_lt (div_nonneg hx0 hpi.le)).2 this
          · exact (le_div_iff₀ hpi).1 (Nat.floor_le (div_nonneg hx0 hpi.le))
          · exact (div_lt_iff₀ hpi).1 (Nat.lt_floor_add_one (x / π))
        · rintro ⟨r, hr, h1, h2⟩
          refine ⟨le_trans (by positivity) h1, lt_of_lt_of_le h2 ?_⟩
          have hr1 : ((r : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hr
          nlinarith
      rw [hunion, Set.iUnion₂_inter, MeasureTheory.measure_biUnion_finset]
      · intro r₁ _ r₂ _ hne
        apply Disjoint.mono Set.inter_subset_left Set.inter_subset_left
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((r₁ : ℝ) + 1) ≤ (r₂ : ℝ) := by exact_mod_cast hlt
          nlinarith [hx₁.2, hx₂.1]
        · have : ((r₂ : ℝ) + 1) ≤ (r₁ : ℝ) := by exact_mod_cast hgt
          nlinarith [hx₂.2, hx₁.1]
      · intro r _
        exact measurableSet_Ico.inter measurableSet_Ioo
    simp_rw [hsplit]
    have htsum_sum : ∀ (s : Finset ℕ) (F : ℕ → ℤ → ℝ≥0∞),
        (∑' j : ℤ, ∑ r ∈ s, F r j) = ∑ r ∈ s, ∑' j : ℤ, F r j := by
      intro s F
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simp_rw [Finset.sum_cons, ENNReal.tsum_add, ih]
    rw [htsum_sum]
    have hinner : ∀ r ∈ Finset.range n,
        ∑' j : ℤ, volume (Set.Ico ((r : ℝ) * π) (((r : ℝ) + 1) * π) ∩
          Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u)) = ENNReal.ofReal (v - u) := by
      intro r _
      have hshift : ∀ j : ℤ,
          volume (Set.Ico ((r : ℝ) * π) (((r : ℝ) + 1) * π) ∩
            Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u)) =
          volume (Set.Ico ((((r : ℤ) - j : ℤ) : ℝ) * π) (((((r : ℤ) - j : ℤ) : ℝ) + 1) * π) ∩
            Set.Ioo (-v) (-u)) := by
        intro j
        rw [← MeasureTheory.measure_preimage_add volume ((j : ℝ) * π)]
        congr 1
        ext x
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioo, Int.cast_sub,
          Int.cast_natCast]
        constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      simp_rw [hshift]
      have heq_tsum :
          (∑' j : ℤ, volume (Set.Ico ((((r : ℤ) - j : ℤ) : ℝ) * π)
            (((((r : ℤ) - j : ℤ) : ℝ) + 1) * π) ∩ Set.Ioo (-v) (-u))) =
          ∑' k : ℤ, volume (Set.Ico ((k : ℝ) * π) (((k : ℝ) + 1) * π) ∩ Set.Ioo (-v) (-u)) :=
        Equiv.tsum_eq (Equiv.subLeft (r : ℤ))
          (fun k : ℤ => volume (Set.Ico ((k : ℝ) * π) (((k : ℝ) + 1) * π) ∩ Set.Ioo (-v) (-u)))
      rw [heq_tsum, ← MeasureTheory.measure_iUnion]
      · have hcov : (⋃ k : ℤ, Set.Ico ((k : ℝ) * π) (((k : ℝ) + 1) * π) ∩ Set.Ioo (-v) (-u)) =
            Set.Ioo (-v) (-u) := by
          rw [← Set.iUnion_inter]
          have huniv : (⋃ k : ℤ, Set.Ico ((k : ℝ) * π) (((k : ℝ) + 1) * π)) = Set.univ := by
            ext x
            simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true]
            refine ⟨Int.floor (x / π), ?_, ?_⟩
            · exact (le_div_iff₀ hpi).1 (Int.floor_le (x / π))
            · exact (div_lt_iff₀ hpi).1 (Int.lt_floor_add_one (x / π))
          rw [huniv, Set.univ_inter]
        rw [hcov, Real.volume_Ioo]
        ring_nf
      · intro k₁ k₂ hne
        apply Disjoint.mono Set.inter_subset_left Set.inter_subset_left
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((k₁ : ℝ) + 1) ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
          nlinarith [hx₁.2, hx₂.1]
        · have : ((k₂ : ℝ) + 1) ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hgt
          nlinarith [hx₂.2, hx₁.1]
      · intro k
        exact measurableSet_Ico.inter measurableSet_Ioo
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    rw [inv_mul_cancel₀ hnR.ne', ENNReal.ofReal_one, one_mul]
  · intro j
    have hset : {t : ℝ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * t + u) ((n : ℝ) * t + v)} =
        (fun t : ℝ => (n : ℝ) * t) ⁻¹' Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_preimage]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hset]
    exact (measurable_const.indicator (measurableSet_Ioo.preimage (measurable_const_mul _))).aemeasurable

private noncomputable def imPoly (q : ℂ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (q.natDegree + 1), Polynomial.C (q.coeff j).im * Polynomial.X ^ j

private lemma imPoly_eval (q : ℂ[X]) (x : ℝ) : (imPoly q).eval x = (q.eval (x : ℂ)).im := by
  rw [imPoly, Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

private lemma imPoly_natDegree_le (q : ℂ[X]) : (imPoly q).natDegree ≤ q.natDegree := by
  rw [imPoly]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj => ?_⟩
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))

private lemma imPoly_coeff (q : ℂ[X]) {j : ℕ} (hj : j ≤ q.natDegree) :
    (imPoly q).coeff j = (q.coeff j).im := by
  rw [imPoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (q.natDegree + 1)) j]
  simp [Finset.mem_range.2 (Nat.lt_succ_of_le hj)]

private lemma scaled_deriv_props {n k : ℕ} (hkn : k + 2 ≤ n) {G : ℂ[X]}
    (hmon : G.Monic) (hdeg : G.natDegree = n) (hcoef : G.coeff (n - 1) = 0) :
    let P := Polynomial.C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)
    P.Monic ∧ P.natDegree = n - k ∧ P.coeff (n - k - 1) = 0 := by
  intro P
  have hk_le : k ≤ n := by omega
  have hdf_ne : (n.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 hk_le).ne'
  have hP_coeff : ∀ j : ℕ, P.coeff j =
      (n.descFactorial k : ℂ)⁻¹ * (((j + k).descFactorial k : ℂ) * G.coeff (j + k)) := by
    intro j
    simp only [P, Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative]
    ring
  have hP_top : P.coeff (n - k) = 1 := by
    rw [hP_coeff (n - k), Nat.sub_add_cancel hk_le]
    have hGn : G.coeff n = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
    rw [hGn, mul_one, inv_mul_cancel₀ hdf_ne]
  have hP_above : ∀ j : ℕ, n - k < j → P.coeff j = 0 := by
    intro j hj
    rw [hP_coeff j]
    have hgt : G.natDegree < j + k := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, mul_zero]
  have hP_deg : P.natDegree = n - k := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      exact hP_above
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hP_top]; exact one_ne_zero)
  have hP_mon : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg, hP_top]
  have hP_pred : P.coeff (n - k - 1) = 0 := by
    rw [hP_coeff (n - k - 1)]
    have hidx : n - k - 1 + k = n - 1 := by omega
    rw [hidx, hcoef, mul_zero, mul_zero]
  exact ⟨hP_mon, hP_deg, hP_pred⟩

private noncomputable def sliceIm (P : ℂ[X]) (k : ℕ) (θ h x : ℝ) : ℝ :=
  (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
    P.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im

private lemma continuous_sliceIm (P : ℂ[X]) (k : ℕ) :
    Continuous (fun t : (ℝ × ℝ) × ℝ => sliceIm P k t.1.1 t.1.2 t.2) := by
  have h1 : Continuous (fun t : (ℝ × ℝ) × ℝ =>
      Complex.exp ((k : ℂ) * (t.1.1 : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_fst.comp continuous_fst))).mul continuous_const)
  have h2 : Continuous (fun t : (ℝ × ℝ) × ℝ =>
      Complex.exp ((t.1.1 : ℂ) * Complex.I) *
        ((t.2 : ℂ) + (t.1.2 : ℂ) * Complex.I)) :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).mul
        continuous_const)).mul
      ((Complex.continuous_ofReal.comp continuous_snd).add
        ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).mul
          continuous_const))
  exact Complex.continuous_im.comp (h1.mul (P.continuous_aeval.comp h2))

private lemma slice_zeros_finite_and_card {n k : ℕ} (hkn : k + 2 ≤ n) {P : ℂ[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = n - k) (θ h : ℝ)
    (hsin : Real.sin ((n : ℝ) * θ) ≠ 0) :
    ({x : ℝ | sliceIm P k θ h x = 0}).Finite ∧
    ({x : ℝ | sliceIm P k θ h x = 0}).ncard ≤ n - k := by
  let L : ℂ[X] := Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) *
    (Polynomial.X + Polynomial.C ((h : ℂ) * Complex.I))
  let q : ℂ[X] := Polynomial.C (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) * P.comp L
  have hL_deg : L.natDegree = 1 := by
    have h2 : (Polynomial.X + Polynomial.C ((h : ℂ) * Complex.I)).natDegree = 1 :=
      Polynomial.natDegree_X_add_C _
    rw [Polynomial.natDegree_C_mul (Complex.exp_ne_zero _), h2]
  have hL_lc : L.leadingCoeff = Complex.exp ((θ : ℂ) * Complex.I) := by
    have h1 : (Polynomial.X + Polynomial.C ((h : ℂ) * Complex.I)).Monic :=
      Polynomial.monic_X_add_C _
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, h1.leadingCoeff, mul_one]
  have hcomp_deg : (P.comp L).natDegree = n - k := by
    rw [Polynomial.natDegree_comp, hdeg, hL_deg, mul_one]
  have hcomp_lc : (P.comp L).leadingCoeff = (Complex.exp ((θ : ℂ) * Complex.I)) ^ (n - k) := by
    rw [Polynomial.leadingCoeff_comp (by rw [hL_deg]; omega), hmon.leadingCoeff, one_mul,
      hdeg, hL_lc]
  have hq_deg : q.natDegree = n - k := by
    rw [Polynomial.natDegree_C_mul (Complex.exp_ne_zero _), hcomp_deg]
  have hq_top : q.coeff (n - k) = Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← hq_deg, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      hcomp_lc, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have hkm : (k : ℂ) + ((n - k : ℕ) : ℂ) = (n : ℂ) := by
      exact_mod_cast Nat.add_sub_of_le (by omega : k ≤ n)
    push_cast
    linear_combination (θ : ℂ) * Complex.I * hkm
  have him_eval : ∀ x : ℝ, (imPoly q).eval x = sliceIm P k θ h x := by
    intro x
    rw [imPoly_eval]
    simp [sliceIm, q, L, Polynomial.eval_comp]
  have him_ne : imPoly q ≠ 0 := by
    intro h0
    have hc : (imPoly q).coeff (n - k) = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [imPoly_coeff q (by rw [hq_deg]), hq_top, Complex.exp_ofReal_mul_I_im] at hc
    exact hsin hc
  have hsub : {x : ℝ | sliceIm P k θ h x = 0} ⊆ ((imPoly q).roots.toFinset : Set ℝ) := by
    intro x hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots him_ne,
      Polynomial.IsRoot.def]
    rw [him_eval]
    exact hx
  have hfin : ({x : ℝ | sliceIm P k θ h x = 0}).Finite :=
    ((imPoly q).roots.toFinset.finite_toSet).subset hsub
  refine ⟨hfin, ?_⟩
  calc
    ({x : ℝ | sliceIm P k θ h x = 0}).ncard
        ≤ ((imPoly q).roots.toFinset : Set ℝ).ncard :=
      Set.ncard_le_ncard hsub (imPoly q).roots.toFinset.finite_toSet
    _ = (imPoly q).roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ (imPoly q).roots.card := Multiset.toFinset_card_le _
    _ ≤ (imPoly q).natDegree := Polynomial.card_roots' _
    _ ≤ q.natDegree := imPoly_natDegree_le q
    _ = n - k := hq_deg

private lemma ae_sin_nat_mul_ne_zero {n : ℕ} (hn : 0 < n) :
    ∀ᵐ θ : ℝ ∂volume, Real.sin ((n : ℝ) * θ) ≠ 0 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hset : {θ : ℝ | ¬ Real.sin ((n : ℝ) * θ) ≠ 0} =
      Set.range (fun j : ℤ => (j : ℝ) * π / (n : ℝ)) := by
    ext θ
    simp only [Set.mem_ofPred_eq, not_not, Real.sin_eq_zero_iff, Set.mem_range]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, by field_simp [hnR]; linarith⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, by field_simp [hnR] at hj; linarith⟩
  rw [MeasureTheory.ae_iff, hset]
  exact (Set.countable_range _).measure_zero volume

private lemma isCompact_disk_zeros_tuple (P : ℂ[X]) (k : ℕ) (T : ℝ) (r M q : ℕ) :
    IsCompact {u : (ℝ × ℝ) × (Fin r → ℝ) |
      |u.1.1| ≤ (M : ℝ) ∧ |u.1.2| ≤ (M : ℝ) ∧ (∀ i : Fin r, |u.2 i| ≤ T) ∧
      (∀ i j : Fin r, i < j → u.2 i + 1 / ((q : ℝ) + 1) ≤ u.2 j) ∧
      (∀ i : Fin r, sliceIm P k u.1.1 u.1.2 (u.2 i) = 0 ∧ (u.2 i) ^ 2 + u.1.2 ^ 2 ≤ T ^ 2)} := by
  let B : Set ((ℝ × ℝ) × (Fin r → ℝ)) :=
    (Set.Icc (-(M : ℝ)) (M : ℝ) ×ˢ Set.Icc (-(M : ℝ)) (M : ℝ)) ×ˢ
      Set.pi Set.univ (fun _ : Fin r => Set.Icc (-T) T)
  have hB_compact : IsCompact B :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hsub : {u : (ℝ × ℝ) × (Fin r → ℝ) |
      |u.1.1| ≤ (M : ℝ) ∧ |u.1.2| ≤ (M : ℝ) ∧ (∀ i : Fin r, |u.2 i| ≤ T) ∧
      (∀ i j : Fin r, i < j → u.2 i + 1 / ((q : ℝ) + 1) ≤ u.2 j) ∧
      (∀ i : Fin r, sliceIm P k u.1.1 u.1.2 (u.2 i) = 0 ∧ (u.2 i) ^ 2 + u.1.2 ^ 2 ≤ T ^ 2)} ⊆ B := by
    intro u hu
    exact ⟨⟨abs_le.1 hu.1, abs_le.1 hu.2.1⟩, fun i _ => abs_le.1 (hu.2.2.1 i)⟩
  have hf_cont := continuous_sliceIm P k
  have hc1 : IsClosed {u : (ℝ × ℝ) × (Fin r → ℝ) | |u.1.1| ≤ (M : ℝ)} :=
    isClosed_le (continuous_abs.comp (continuous_fst.comp continuous_fst)) continuous_const
  have hc2 : IsClosed {u : (ℝ × ℝ) × (Fin r → ℝ) | |u.1.2| ≤ (M : ℝ)} :=
    isClosed_le (continuous_abs.comp (continuous_snd.comp continuous_fst)) continuous_const
  have hc3 : IsClosed {u : (ℝ × ℝ) × (Fin r → ℝ) | ∀ i : Fin r, |u.2 i| ≤ T} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_abs.comp ((continuous_apply i).comp continuous_snd)) continuous_const
  have hc4 : IsClosed {u : (ℝ × ℝ) × (Fin r → ℝ) |
      ∀ i j : Fin r, i < j → u.2 i + 1 / ((q : ℝ) + 1) ≤ u.2 j} := by
    simp_rw [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_le (((continuous_apply i).comp continuous_snd).add continuous_const)
      ((continuous_apply j).comp continuous_snd)
  have hc5 : IsClosed {u : (ℝ × ℝ) × (Fin r → ℝ) |
      ∀ i : Fin r, sliceIm P k u.1.1 u.1.2 (u.2 i) = 0 ∧ (u.2 i) ^ 2 + u.1.2 ^ 2 ≤ T ^ 2} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i => ?_
    have hmap : Continuous (fun u : (ℝ × ℝ) × (Fin r → ℝ) => (u.1, u.2 i)) := by fun_prop
    have ha : IsClosed {u : (ℝ × ℝ) × (Fin r → ℝ) | sliceIm P k u.1.1 u.1.2 (u.2 i) = 0} :=
      isClosed_singleton.preimage (hf_cont.comp hmap)
    have hsq_cont : Continuous (fun u : (ℝ × ℝ) × (Fin r → ℝ) => (u.2 i) ^ 2 + u.1.2 ^ 2) := by
      fun_prop
    have hb : IsClosed {u : (ℝ × ℝ) × (Fin r → ℝ) | (u.2 i) ^ 2 + u.1.2 ^ 2 ≤ T ^ 2} :=
      isClosed_Iic.preimage hsq_cont
    exact ha.inter hb
  exact hB_compact.of_isClosed_subset (hc1.inter (hc2.inter (hc3.inter (hc4.inter hc5)))) hsub

private lemma measurable_disk_count {n k : ℕ} (hkn : k + 2 ≤ n) {P : ℂ[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = n - k) (T : ℝ) (hT : 0 ≤ T) :
    Measurable (fun p : ℝ × ℝ =>
      if Real.sin ((n : ℝ) * p.1) ≠ 0 then
        (({x : ℝ | sliceIm P k p.1 p.2 x = 0 ∧ x ^ 2 + p.2 ^ 2 ≤ T ^ 2}).ncard : ℕ)
      else 0) := by
  let g : ℝ × ℝ → ℕ := fun p =>
    if Real.sin ((n : ℝ) * p.1) ≠ 0 then
      ({x : ℝ | sliceIm P k p.1 p.2 x = 0 ∧ x ^ 2 + p.2 ^ 2 ≤ T ^ 2}).ncard
    else 0
  have hge : ∀ r : ℕ, MeasurableSet {p : ℝ × ℝ | r ≤ g p} := by
    intro r
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp only [Nat.zero_le, Set.ofPred_true]; exact MeasurableSet.univ
    · let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | Real.sin ((n : ℝ) * p.1) ≠ 0}
      have hA_meas : MeasurableSet A :=
        (isClosed_eq (Real.continuous_sin.comp (continuous_const.mul continuous_fst))
          continuous_const).isOpen_compl.measurableSet
      let K : ℕ → ℕ → Set ((ℝ × ℝ) × (Fin r → ℝ)) := fun M q =>
        {u | |u.1.1| ≤ (M : ℝ) ∧ |u.1.2| ≤ (M : ℝ) ∧ (∀ i : Fin r, |u.2 i| ≤ T) ∧
          (∀ i j : Fin r, i < j → u.2 i + 1 / ((q : ℝ) + 1) ≤ u.2 j) ∧
          (∀ i : Fin r, sliceIm P k u.1.1 u.1.2 (u.2 i) = 0 ∧ (u.2 i) ^ 2 + u.1.2 ^ 2 ≤ T ^ 2)}
      have heq : {p : ℝ × ℝ | r ≤ g p} = A ∩ ⋃ M : ℕ, ⋃ q : ℕ, Prod.fst '' K M q := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_image, A, g]
        constructor
        · intro hgp
          have hsin : Real.sin ((n : ℝ) * p.1) ≠ 0 := by
            intro h0
            rw [if_neg (not_not.2 h0)] at hgp
            omega
          rw [if_pos hsin] at hgp
          refine ⟨hsin, ?_⟩
          let S : Set ℝ := {x : ℝ | sliceIm P k p.1 p.2 x = 0 ∧ x ^ 2 + p.2 ^ 2 ≤ T ^ 2}
          have hSfin : S.Finite :=
            ((slice_zeros_finite_and_card hkn hmon hdeg p.1 p.2 hsin).1).subset
              (fun x hx => hx.1)
          have hcard : r ≤ hSfin.toFinset.card := by
            rwa [← Set.ncard_eq_toFinset_card S hSfin]
          let e := hSfin.toFinset.orderIsoOfFin rfl
          let x : Fin r → ℝ := fun i => (e ⟨i.1, lt_of_lt_of_le i.2 hcard⟩).1
          have hx_mono : StrictMono x := fun i j hij => e.strictMono (by exact hij)
          have hx_mem : ∀ i : Fin r, x i ∈ S := fun i =>
            (Set.Finite.mem_toFinset hSfin).1 (e ⟨i.1, lt_of_lt_of_le i.2 hcard⟩).2
          obtain ⟨M, hM⟩ := exists_nat_ge (max |p.1| |p.2|)
          have hgap : ∃ q : ℕ, ∀ i j : Fin r, i < j → x i + 1 / ((q : ℝ) + 1) ≤ x j := by
            by_cases hpair : ∃ i j : Fin r, i < j
            · let P_fin : Finset (Fin r × Fin r) :=
                Finset.univ.filter (fun ij => ij.1 < ij.2)
              have hne : P_fin.Nonempty := by
                rcases hpair with ⟨i, j, hij⟩
                exact ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩⟩
              let δ : ℝ := P_fin.inf' hne (fun ij => x ij.2 - x ij.1)
              have hδ_pos : 0 < δ := by
                rw [Finset.lt_inf'_iff]
                intro ij hij
                have hlt : ij.1 < ij.2 := (Finset.mem_filter.1 hij).2
                linarith [hx_mono hlt]
              obtain ⟨q, hq⟩ := exists_nat_one_div_lt hδ_pos
              refine ⟨q, fun i j hij => ?_⟩
              have hle : δ ≤ x j - x i :=
                Finset.inf'_le (fun ij : Fin r × Fin r => x ij.2 - x ij.1)
                  (Finset.mem_filter.2 ⟨Finset.mem_univ (i, j), hij⟩)
              linarith
            · refine ⟨0, fun i j hij => (hpair ⟨i, j, hij⟩).elim⟩
          rcases hgap with ⟨q, hq⟩
          refine ⟨M, q, (p, x), ?_, rfl⟩
          refine ⟨le_trans (le_max_left _ _) hM, le_trans (le_max_right _ _) hM, ?_, hq, hx_mem⟩
          intro i
          have hsq : (x i) ^ 2 ≤ T ^ 2 := by nlinarith [(hx_mem i).2]
          exact abs_le_of_sq_le_sq hsq hT
        · rintro ⟨hsin, M, q, ⟨p', x⟩, hu, rfl⟩
          dsimp only at hsin
          rw [if_pos hsin]
          let S : Set ℝ := {x : ℝ | sliceIm P k p'.1 p'.2 x = 0 ∧ x ^ 2 + p'.2 ^ 2 ≤ T ^ 2}
          have hSfin : S.Finite :=
            ((slice_zeros_finite_and_card hkn hmon hdeg p'.1 p'.2 hsin).1).subset
              (fun x hx => hx.1)
          have hinj : Function.Injective x := by
            intro i j hij
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := hu.2.2.2.1 i j hlt
              have hpos : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
              linarith
            · have := hu.2.2.2.1 j i hgt
              have hpos : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
              linarith
          have hsub : Set.range x ⊆ S := by
            rintro _ ⟨i, rfl⟩
            exact hu.2.2.2.2 i
          calc
            r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
            _ = (Set.range x).ncard := by
              rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
            _ ≤ S.ncard := Set.ncard_le_ncard hsub hSfin
      rw [heq]
      exact hA_meas.inter (MeasurableSet.iUnion fun M => MeasurableSet.iUnion fun q =>
        ((isCompact_disk_zeros_tuple P k T r M q).image continuous_fst).isClosed.measurableSet)
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun r _ => ?_
  have heq : g ⁻¹' {r} = {p : ℝ × ℝ | r ≤ g p} \ {p : ℝ × ℝ | r + 1 ≤ g p} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    omega
  rw [heq]
  exact (hge r).diff (hge (r + 1))

private lemma arctan_perturbation_deriv {u : ℝ → ℂ} {u' : ℂ} {x B : ℝ}
    (hu_deriv : HasDerivAt u u' x) (hu_re : 1 / 2 ≤ (u x).re) (hB : 0 ≤ B)
    (hu'_bound : ‖u'‖ ≤ B) :
    ∃ δ' : ℝ, HasDerivAt (fun t => Real.arctan ((u t).im / (u t).re)) δ' x ∧ |δ'| ≤ 2 * B := by
  have hre_pos : 0 < (u x).re := by linarith
  have hu_norm : 1 / 2 ≤ ‖u x‖ := le_trans hu_re (Complex.re_le_norm (u x))
  have hun_pos : 0 < ‖u x‖ := by linarith
  have hu_re_deriv : HasDerivAt (fun t => (u t).re) u'.re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hu_deriv
  have hu_im_deriv : HasDerivAt (fun t => (u t).im) u'.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hu_deriv
  have hdiv_deriv : HasDerivAt (fun t => (u t).im / (u t).re)
      ((u'.im * (u x).re - (u x).im * u'.re) / (u x).re ^ 2) x :=
    hu_im_deriv.div hu_re_deriv hre_pos.ne'
  have hδ_deriv : HasDerivAt (fun t => Real.arctan ((u t).im / (u t).re))
      (1 / (1 + ((u x).im / (u x).re) ^ 2) *
        ((u'.im * (u x).re - (u x).im * u'.re) / (u x).re ^ 2)) x :=
    (Real.hasDerivAt_arctan _).comp x hdiv_deriv
  let δ' : ℝ := (u'.im * (u x).re - (u x).im * u'.re) / ((u x).re ^ 2 + (u x).im ^ 2)
  have hδ_deriv' : HasDerivAt (fun t => Real.arctan ((u t).im / (u t).re)) δ' x := by
    convert hδ_deriv using 1
    have hden : (u x).re ^ 2 + (u x).im ^ 2 ≠ 0 := by positivity
    simp only [δ']
    field_simp [hre_pos.ne', hden]
  have hδ'_bound : |δ'| ≤ 2 * B := by
    have hsq_norm : (u x).re ^ 2 + (u x).im ^ 2 = ‖u x‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hnum : |u'.im * (u x).re - (u x).im * u'.re| ≤ ‖u'‖ * ‖u x‖ := by
      have him_eq : u'.im * (u x).re - (u x).im * u'.re = (u' * starRingEnd ℂ (u x)).im := by
        simp [Complex.mul_im]; ring
      rw [him_eq]
      calc
        |(u' * starRingEnd ℂ (u x)).im| ≤ ‖u' * starRingEnd ℂ (u x)‖ := Complex.abs_im_le_norm _
        _ = ‖u'‖ * ‖u x‖ := by rw [norm_mul, Complex.norm_conj]
    calc
      |δ'| = |u'.im * (u x).re - (u x).im * u'.re| / ‖u x‖ ^ 2 := by
        simp only [δ', abs_div, hsq_norm, abs_of_pos (sq_pos_of_pos hun_pos)]
      _ ≤ (‖u'‖ * ‖u x‖) / ‖u x‖ ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = ‖u'‖ / ‖u x‖ := by field_simp [hun_pos.ne']
      _ ≤ B / (1 / 2) := div_le_div₀ hB hu'_bound (by positivity) hu_norm
      _ = 2 * B := by ring
  exact ⟨δ', hδ_deriv', hδ'_bound⟩

private lemma injOn_of_phase_deriv_bound {Φ : ℝ → ℝ} {x₀ mR A T h : ℝ}
    (hm : 0 < mR) (hA : 0 < A) (hT : 0 < T) (hh_lo : 2 * A / T < |h|)
    (hgt : ∀ x : ℝ, x₀ < x → T < Real.sqrt (x ^ 2 + h ^ 2))
    (hderiv : ∀ x : ℝ, x₀ < x →
      ∃ d : ℝ, HasDerivAt Φ d x ∧
        |d - (-mR * h / (x ^ 2 + h ^ 2))| ≤ 2 * mR * A / (Real.sqrt (x ^ 2 + h ^ 2)) ^ 3) :
    Set.InjOn Φ (Set.Ioi x₀) := by
  have hdom : ∀ x ∈ Set.Ioi x₀,
      2 * mR * A / (Real.sqrt (x ^ 2 + h ^ 2)) ^ 3 < mR * |h| / (x ^ 2 + h ^ 2) := by
    intro x hx
    have hrT : T < Real.sqrt (x ^ 2 + h ^ 2) := hgt x hx
    have hr_pos : 0 < Real.sqrt (x ^ 2 + h ^ 2) := lt_trans hT hrT
    have hr_sq : (Real.sqrt (x ^ 2 + h ^ 2)) ^ 2 = x ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
    have h1 : 2 * mR * A / (Real.sqrt (x ^ 2 + h ^ 2)) ^ 3 <
        2 * mR * A / (T * (Real.sqrt (x ^ 2 + h ^ 2)) ^ 2) := by
      apply div_lt_div_of_pos_left (by positivity) (by positivity)
      calc
        T * (Real.sqrt (x ^ 2 + h ^ 2)) ^ 2 <
            Real.sqrt (x ^ 2 + h ^ 2) * (Real.sqrt (x ^ 2 + h ^ 2)) ^ 2 :=
          mul_lt_mul_of_pos_right hrT (by positivity)
        _ = (Real.sqrt (x ^ 2 + h ^ 2)) ^ 3 := by ring
    have h2 : 2 * mR * A / (T * (Real.sqrt (x ^ 2 + h ^ 2)) ^ 2) < mR * |h| / (x ^ 2 + h ^ 2) := by
      rw [hr_sq]
      have hmul : 2 * mR * A / T < mR * |h| := by
        have h' := mul_lt_mul_of_pos_left hh_lo hm
        have heq : 2 * mR * A / T = mR * (2 * A / T) := by ring
        linarith
      calc
        2 * mR * A / (T * (x ^ 2 + h ^ 2)) = (2 * mR * A / T) / (x ^ 2 + h ^ 2) := by rw [div_div]
        _ < mR * |h| / (x ^ 2 + h ^ 2) :=
          div_lt_div_of_pos_right hmul (by nlinarith [sq_pos_of_pos hr_pos])
    exact lt_trans h1 h2
  have hcont : ContinuousOn Φ (Set.Ioi x₀) := fun x hx =>
    let ⟨_, hd, _⟩ := hderiv x hx
    hd.continuousAt.continuousWithinAt
  have hne : h ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hh_lo
    have : (0 : ℝ) < 2 * A / T := by positivity
    linarith
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hmono : StrictMonoOn Φ (Set.Ioi x₀) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioi x₀) hcont
      intro x hx
      rw [interior_Ioi] at hx
      obtain ⟨d, hd, hbd⟩ := hderiv x hx
      rw [hd.deriv]
      have hdomx := hdom x hx
      rw [abs_of_neg hneg] at hdomx
      have hlo := (abs_le.1 hbd).1
      have heq : mR * -h / (x ^ 2 + h ^ 2) = -mR * h / (x ^ 2 + h ^ 2) := by ring
      linarith
    exact hmono.injOn
  · have hanti : StrictAntiOn Φ (Set.Ioi x₀) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioi x₀) hcont
      intro x hx
      rw [interior_Ioi] at hx
      obtain ⟨d, hd, hbd⟩ := hderiv x hx
      rw [hd.deriv]
      have hdomx := hdom x hx
      rw [abs_of_pos hpos] at hdomx
      have hhi := (abs_le.1 hbd).2
      have heq : -mR * h / (x ^ 2 + h ^ 2) = -(mR * h / (x ^ 2 + h ^ 2)) := by ring
      linarith
    exact hanti.injOn

private lemma right_ray_u_deriv (P : ℂ[X]) (m : ℕ) (θ h x : ℝ)
    (hz1 : 1 ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖) :
    let z : ℝ → ℂ := fun t => Complex.exp ((θ : ℂ) * Complex.I) * ((t : ℂ) + (h : ℂ) * Complex.I)
    let A : ℝ := (∑ j ∈ Finset.range (m - 1), ‖P.coeff j‖) + 1
    ∃ u' : ℂ,
      HasDerivAt (fun t : ℝ => (1 : ℂ) + ∑ j ∈ Finset.range (m - 1), P.coeff j * (z t)⁻¹ ^ (m - j)) u' x ∧
      ‖u'‖ ≤ (m : ℝ) * A / ‖z x‖ ^ 3 := by
  intro z A
  have hzne : z x ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  have hz_deriv : HasDerivAt z (Complex.exp ((θ : ℂ) * Complex.I)) x := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + (h : ℂ) * Complex.I) 1 x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((h : ℂ) * Complex.I)
    simpa using h1.const_mul (Complex.exp ((θ : ℂ) * Complex.I))
  have hz_inv_deriv : HasDerivAt (fun t : ℝ => (z t)⁻¹)
      (-(Complex.exp ((θ : ℂ) * Complex.I)) / (z x) ^ 2) x :=
    hz_deriv.inv hzne
  let u' : ℂ := ∑ j ∈ Finset.range (m - 1),
    P.coeff j * (((m - j : ℕ) : ℂ) * (z x)⁻¹ ^ (m - j - 1) *
      (-(Complex.exp ((θ : ℂ) * Complex.I)) / (z x) ^ 2))
  have hE_deriv : HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.range (m - 1), P.coeff j * (z t)⁻¹ ^ (m - j)) u' x :=
    HasDerivAt.fun_sum (u := Finset.range (m - 1))
      (fun j _ => (hz_inv_deriv.pow (m - j)).const_mul (P.coeff j))
  refine ⟨u', hE_deriv.const_add (1 : ℂ), ?_⟩
  have h1 : ‖u'‖ ≤ ∑ j ∈ Finset.range (m - 1), ‖P.coeff j‖ * ((m : ℝ) / ‖z x‖ ^ 3) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hj_lt : j < m - 1 := Finset.mem_range.1 hj
    have hle_m : ((m - j : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m j
    rw [norm_mul, norm_mul, norm_mul, norm_div, norm_neg, Complex.norm_exp_ofReal_mul_I,
      norm_pow, norm_pow, norm_inv, Complex.norm_natCast]
    have hpow_ge3 : ‖z x‖ ^ 3 ≤ ‖z x‖ ^ (m - j - 1) * ‖z x‖ ^ 2 := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hz1 (by omega)
    have hinv_le : ‖z x‖⁻¹ ^ (m - j - 1) * (1 / ‖z x‖ ^ 2) ≤ 1 / ‖z x‖ ^ 3 := by
      rw [inv_pow, one_div, one_div, ← mul_inv]
      exact inv_anti₀ (by positivity) hpow_ge3
    calc
      ‖P.coeff j‖ * (((m - j : ℕ) : ℝ) * ‖z x‖⁻¹ ^ (m - j - 1) * (1 / ‖z x‖ ^ 2))
          = ‖P.coeff j‖ * (((m - j : ℕ) : ℝ) * (‖z x‖⁻¹ ^ (m - j - 1) * (1 / ‖z x‖ ^ 2))) := by ring
      _ ≤ ‖P.coeff j‖ * ((m : ℝ) * (1 / ‖z x‖ ^ 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hle_m hinv_le (by positivity) (Nat.cast_nonneg m)) (norm_nonneg _)
      _ = ‖P.coeff j‖ * ((m : ℝ) / ‖z x‖ ^ 3) := by ring
  rw [← Finset.sum_mul] at h1
  calc
    ‖u'‖ ≤ (∑ j ∈ Finset.range (m - 1), ‖P.coeff j‖) * ((m : ℝ) / ‖z x‖ ^ 3) := h1
    _ ≤ A * ((m : ℝ) / ‖z x‖ ^ 3) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (m : ℝ) * A / ‖z x‖ ^ 3 := by ring

private lemma right_ray_zeros_le {n k : ℕ} (_hk : 1 ≤ k) (hkn : k + 2 ≤ n) {P : ℂ[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = n - k) (hpred : P.coeff (n - k - 1) = 0)
    {T : ℝ} (hT1 : 1 ≤ T)
    (hAT : (∑ j ∈ Finset.range (n - k - 1), ‖P.coeff j‖) + 1 ≤ T ^ 2 / 2)
    {θ h : ℝ}
    (hh_lo : 2 * ((∑ j ∈ Finset.range (n - k - 1), ‖P.coeff j‖) + 1) / T < |h|)
    (hh_hi : |h| < T) :
    let m := n - k
    let A := (∑ j ∈ Finset.range (m - 1), ‖P.coeff j‖) + 1
    let uP := min 0 ((m : ℝ) * Real.arcsin (h / T)) - 2 * A / T ^ 2
    let vP := max 0 ((m : ℝ) * Real.arcsin (h / T)) + 2 * A / T ^ 2
    ({x : ℝ | sliceIm P k θ h x = 0 ∧ Real.sqrt (T ^ 2 - h ^ 2) < x}).ncard ≤
    ({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + uP) ((n : ℝ) * θ + vP)}).ncard := by
  intro m A uP vP
  have hT_pos : 0 < T := by linarith
  have hm_ge2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hA_ge1 : 1 ≤ A := by
    have : 0 ≤ ∑ j ∈ Finset.range (m - 1), ‖P.coeff j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hA_pos : 0 < A := by linarith
  have hsubT : 0 < T ^ 2 - h ^ 2 := by nlinarith [abs_lt.1 hh_hi]
  let x₀ : ℝ := Real.sqrt (T ^ 2 - h ^ 2)
  have hx₀_pos : 0 < x₀ := Real.sqrt_pos.2 hsubT
  let z : ℝ → ℂ := fun x => Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
  let E : ℝ → ℂ := fun x => ∑ j ∈ Finset.range (m - 1), P.coeff j * (z x)⁻¹ ^ (m - j)
  let u : ℝ → ℂ := fun x => 1 + E x
  let Φ : ℝ → ℝ := fun x =>
    (n : ℝ) * θ + (m : ℝ) * Real.arctan (h / x) + Real.arctan ((u x).im / (u x).re)
  have hz_norm : ∀ x : ℝ, ‖z x‖ = Real.sqrt (x ^ 2 + h ^ 2) := by
    intro x
    simp only [z, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    ring_nf
  have hz_gt_T : ∀ x : ℝ, x₀ < x → T < ‖z x‖ := by
    intro x hx
    rw [hz_norm]
    have h1 : T ^ 2 - h ^ 2 < x ^ 2 := by
      have : x₀ ^ 2 < x ^ 2 := by nlinarith
      rwa [Real.sq_sqrt hsubT.le] at this
    rw [← Real.sqrt_sq hT_pos.le]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hz_ne : ∀ x : ℝ, x₀ < x → z x ≠ 0 := fun x hx =>
    norm_ne_zero_iff.1 (by linarith [hz_gt_T x hx])
  have hP_decomp : ∀ w : ℂ, P.eval w = w ^ m + ∑ j ∈ Finset.range (m - 1), P.coeff j * w ^ j := by
    intro w
    rw [Polynomial.eval_eq_sum_range, hdeg]
    have hm1 : n - k = (m - 1) + 1 := by omega
    rw [Finset.sum_range_succ]
    conv_lhs => rw [hm1, Finset.sum_range_succ]
    have hPm : P.coeff (m - 1 + 1) = 1 := by rw [← hm1, ← hdeg]; exact hmon.leadingCoeff
    rw [hPm, one_mul, ← hm1]
    have hpred' : P.coeff (m - 1) = 0 := hpred
    rw [hpred', zero_mul, add_zero, add_comm]
  have hP_factor : ∀ x : ℝ, x₀ < x → P.eval (z x) = (z x) ^ m * u x := by
    intro x hx
    have hzne := hz_ne x hx
    rw [hP_decomp (z x), mul_add, mul_one]
    congr 1
    simp only [E, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < m := by
      have := Finset.mem_range.1 hj; omega
    have hpow : (z x) ^ m * (z x)⁻¹ ^ (m - j) = (z x) ^ j := by
      rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hzne), ← pow_add,
        Nat.add_sub_of_le hj_lt.le]
    calc
      P.coeff j * (z x) ^ j = P.coeff j * ((z x) ^ m * (z x)⁻¹ ^ (m - j)) := by rw [hpow]
      _ = (z x) ^ m * (P.coeff j * (z x)⁻¹ ^ (m - j)) := by ring
  have hE_bound : ∀ x : ℝ, x₀ < x → ‖E x‖ ≤ A / ‖z x‖ ^ 2 := by
    intro x hx
    have hz1 : 1 ≤ ‖z x‖ := by linarith [hz_gt_T x hx]
    have h1 : ‖E x‖ ≤ ∑ j ∈ Finset.range (m - 1), ‖P.coeff j‖ * (‖z x‖ ^ 2)⁻¹ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [norm_mul, norm_pow, norm_inv]
      have hge2 : 2 ≤ m - j := by
        have := Finset.mem_range.1 hj; omega
      have hpow_le : ‖z x‖ ^ 2 ≤ ‖z x‖ ^ (m - j) := pow_le_pow_right₀ hz1 hge2
      rw [inv_pow]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow_le) (norm_nonneg _)
    rw [← Finset.sum_mul] at h1
    calc
      ‖E x‖ ≤ (∑ j ∈ Finset.range (m - 1), ‖P.coeff j‖) * (‖z x‖ ^ 2)⁻¹ := h1
      _ ≤ A * (‖z x‖ ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = A / ‖z x‖ ^ 2 := by rw [div_eq_mul_inv]
  have hE_half : ∀ x : ℝ, x₀ < x → ‖E x‖ ≤ 1 / 2 := by
    intro x hx
    have hzT := hz_gt_T x hx
    have hsq : T ^ 2 ≤ ‖z x‖ ^ 2 := by nlinarith
    calc
      ‖E x‖ ≤ A / ‖z x‖ ^ 2 := hE_bound x hx
      _ ≤ A / T ^ 2 := div_le_div_of_nonneg_left hA_pos.le (by positivity) hsq
      _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hu_re : ∀ x : ℝ, x₀ < x → 1 / 2 ≤ (u x).re := by
    intro x hx
    have h1 : |(E x).re| ≤ ‖E x‖ := Complex.abs_re_le_norm (E x)
    have h2 : -(1 / 2 : ℝ) ≤ (E x).re := by linarith [(abs_le.1 h1).1, hE_half x hx]
    simp only [u, Complex.add_re, Complex.one_re]
    linarith
  have hu_norm : ∀ x : ℝ, x₀ < x → 1 / 2 ≤ ‖u x‖ := fun x hx =>
    le_trans (hu_re x hx) (Complex.re_le_norm (u x))
  have hδ_bound : ∀ x : ℝ, x₀ < x → |Real.arctan ((u x).im / (u x).re)| ≤ 2 * A / T ^ 2 := by
    intro x hx
    have hre : 1 / 2 ≤ (u x).re := hu_re x hx
    have hre_pos : 0 < (u x).re := by linarith
    have him : |(u x).im| ≤ ‖E x‖ := by
      simp only [u, Complex.add_im, Complex.one_im, zero_add]
      exact Complex.abs_im_le_norm (E x)
    have hzT := hz_gt_T x hx
    have hsq : T ^ 2 ≤ ‖z x‖ ^ 2 := by nlinarith
    calc
      |Real.arctan ((u x).im / (u x).re)| ≤ |(u x).im / (u x).re| := abs_arctan_le_abs _
      _ = |(u x).im| / (u x).re := by rw [abs_div, abs_of_pos hre_pos]
      _ ≤ ‖E x‖ / (1 / 2) := div_le_div₀ (norm_nonneg _) him (by positivity) hre
      _ = 2 * ‖E x‖ := by ring
      _ ≤ 2 * (A / ‖z x‖ ^ 2) := by linarith [hE_bound x hx]
      _ ≤ 2 * (A / T ^ 2) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hA_pos.le (by positivity) hsq) (by norm_num)
      _ = 2 * A / T ^ 2 := by ring
  have hΦ_range : ∀ x : ℝ, x₀ < x → Φ x ∈ Set.Ioo ((n : ℝ) * θ + uP) ((n : ℝ) * θ + vP) := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hx₀_pos hx
    have hδ := abs_le.1 (hδ_bound x hx)
    have harcsin : Real.arctan (h / x₀) = Real.arcsin (h / T) := arctan_div_sqrt_eq_arcsin hT_pos hh_hi
    have h_ne : h ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hh_lo
      have : (0 : ℝ) < 2 * A / T := by positivity
      linarith
    rcases lt_or_gt_of_ne h_ne with hneg | hpos
    · have hdiv_lt : h / x₀ < h / x := by
        rw [div_lt_div_iff₀ hx₀_pos hx_pos]
        nlinarith
      have hdiv_neg : h / x < 0 := div_neg_of_neg_of_pos hneg hx_pos
      have hat_lo : Real.arcsin (h / T) < Real.arctan (h / x) := by
        rw [← harcsin]; exact Real.arctan_strictMono hdiv_lt
      have hat_hi : Real.arctan (h / x) < 0 := by
        rw [← Real.arctan_zero]; exact Real.arctan_strictMono hdiv_neg
      have hmin : min 0 ((m : ℝ) * Real.arcsin (h / T)) = (m : ℝ) * Real.arcsin (h / T) :=
        min_eq_right (by nlinarith)
      have hmax : max 0 ((m : ℝ) * Real.arcsin (h / T)) = 0 :=
        max_eq_left (by nlinarith)
      simp only [Set.mem_Ioo, Φ, uP, vP, hmin, hmax]
      constructor <;> nlinarith
    · have hdiv_lt : h / x < h / x₀ := by
        rw [div_lt_div_iff₀ hx_pos hx₀_pos]
        nlinarith
      have hdiv_pos : 0 < h / x := div_pos hpos hx_pos
      have hat_lo : 0 < Real.arctan (h / x) := by
        rw [← Real.arctan_zero]; exact Real.arctan_strictMono hdiv_pos
      have hat_hi : Real.arctan (h / x) < Real.arcsin (h / T) := by
        rw [← harcsin]; exact Real.arctan_strictMono hdiv_lt
      have hmin : min 0 ((m : ℝ) * Real.arcsin (h / T)) = 0 :=
        min_eq_left (by nlinarith)
      have hmax : max 0 ((m : ℝ) * Real.arcsin (h / T)) = (m : ℝ) * Real.arcsin (h / T) :=
        max_eq_right (by nlinarith)
      simp only [Set.mem_Ioo, Φ, uP, vP, hmin, hmax]
      constructor <;> nlinarith
  have hΦ_zero : ∀ x : ℝ, x₀ < x → sliceIm P k θ h x = 0 → ∃ j : ℤ, (j : ℝ) * π = Φ x := by
    intro x hx hzero
    have hx_pos : 0 < x := lt_trans hx₀_pos hx
    let r₁ : ℝ := ‖(x : ℂ) + (h : ℂ) * Complex.I‖
    let r₂ : ℝ := ‖u x‖
    have hw1 : (x : ℂ) + (h : ℂ) * Complex.I =
        (r₁ : ℂ) * Complex.exp ((Real.arctan (h / x) : ℂ) * Complex.I) := by
      have hre : 0 < ((x : ℂ) + (h : ℂ) * Complex.I).re := by simp [hx_pos]
      simpa [r₁] using complex_eq_norm_mul_exp_arctan hre
    have hw2 : u x = (r₂ : ℂ) *
        Complex.exp ((Real.arctan ((u x).im / (u x).re) : ℂ) * Complex.I) :=
      complex_eq_norm_mul_exp_arctan (by linarith [hu_re x hx])
    have hz_eq : z x = (r₁ : ℂ) *
        Complex.exp ((((θ : ℝ) + Real.arctan (h / x) : ℝ) : ℂ) * Complex.I) := by
      calc
        z x = Complex.exp ((θ : ℂ) * Complex.I) *
            ((r₁ : ℂ) * Complex.exp ((Real.arctan (h / x) : ℂ) * Complex.I)) := by
          simp only [z]; rw [hw1]
        _ = (r₁ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
            Complex.exp ((Real.arctan (h / x) : ℂ) * Complex.I)) := by ring
        _ = (r₁ : ℂ) * Complex.exp ((((θ : ℝ) + Real.arctan (h / x) : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
    have hexp_all : Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
        Complex.exp ((m : ℂ) * ((((θ : ℝ) + Real.arctan (h / x) : ℝ) : ℂ) * Complex.I)) *
        Complex.exp ((Real.arctan ((u x).im / (u x).re) : ℂ) * Complex.I) =
        Complex.exp ((Φ x : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hkm : (k : ℂ) + (m : ℂ) = (n : ℂ) := by
        exact_mod_cast Nat.add_sub_of_le (by omega : k ≤ n)
      simp only [Φ]
      push_cast
      linear_combination (θ : ℂ) * Complex.I * hkm
    have hW : Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) * P.eval (z x) =
        (((r₁ ^ m * r₂ : ℝ) : ℂ)) * Complex.exp ((Φ x : ℂ) * Complex.I) := by
      calc
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) * P.eval (z x)
            = Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
                (((r₁ : ℂ) * Complex.exp ((((θ : ℝ) + Real.arctan (h / x) : ℝ) : ℂ) * Complex.I)) ^ m *
                  ((r₂ : ℂ) * Complex.exp ((Real.arctan ((u x).im / (u x).re) : ℂ) * Complex.I))) := by
              rw [hP_factor x hx, hz_eq]
              conv_lhs => rw [hw2]
        _ = (((r₁ ^ m * r₂ : ℝ) : ℂ)) *
              (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
                Complex.exp ((m : ℂ) * ((((θ : ℝ) + Real.arctan (h / x) : ℝ) : ℂ) * Complex.I)) *
                Complex.exp ((Real.arctan ((u x).im / (u x).re) : ℂ) * Complex.I)) := by
              rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; ring
        _ = (((r₁ ^ m * r₂ : ℝ) : ℂ)) * Complex.exp ((Φ x : ℂ) * Complex.I) := by rw [hexp_all]
    have hzero' : (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) * P.eval (z x)).im = 0 := hzero
    rw [hW, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at hzero'
    have hcoeff_pos : 0 < r₁ ^ m * r₂ := by
      have h1 : 0 < r₁ := by
        have : 0 < ((x : ℂ) + (h : ℂ) * Complex.I).re := by simp [hx_pos]
        exact lt_of_lt_of_le this (Complex.re_le_norm _)
      have h2 : 0 < r₂ := by linarith [hu_norm x hx]
      positivity
    have hsin0 : Real.sin (Φ x) = 0 := (mul_eq_zero.1 hzero').resolve_left hcoeff_pos.ne'
    exact Real.sin_eq_zero_iff.1 hsin0
  -- Derivative of Φ and strict monotonicity on Ioi x₀
  have hΦ_deriv : ∀ x : ℝ, x₀ < x →
      ∃ d : ℝ, HasDerivAt Φ d x ∧
        |d - (-(m : ℝ) * h / (x ^ 2 + h ^ 2))| ≤ 2 * (m : ℝ) * A / ‖z x‖ ^ 3 := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hx₀_pos hx
    obtain ⟨u', hu_deriv, hu'_bound⟩ :=
      right_ray_u_deriv P m θ h x (by linarith [hz_gt_T x hx])
    obtain ⟨δ', hδ_deriv', hδ'_bound⟩ :=
      arctan_perturbation_deriv hu_deriv (hu_re x hx) (by positivity) hu'_bound
    have hat_deriv : HasDerivAt (fun t : ℝ => (m : ℝ) * Real.arctan (h / t))
        (-(m : ℝ) * h / (x ^ 2 + h ^ 2)) x := by
      have h1 : HasDerivAt (fun t : ℝ => h / t) ((0 * x - h * 1) / x ^ 2) x :=
        (hasDerivAt_const x h).fun_div (hasDerivAt_id x) hx_pos.ne'
      have h2 := ((Real.hasDerivAt_arctan (h / x)).comp x h1).const_mul (m : ℝ)
      refine h2.congr_deriv ?_
      have hden : x ^ 2 + h ^ 2 ≠ 0 := by positivity
      field_simp [hx_pos.ne', hden]
      ring
    refine ⟨-(m : ℝ) * h / (x ^ 2 + h ^ 2) + δ', ?_, ?_⟩
    · exact (((hasDerivAt_const x ((n : ℝ) * θ)).fun_add hat_deriv).fun_add hδ_deriv').congr_deriv
        (by ring)
    · have hsub_eq : (-(m : ℝ) * h / (x ^ 2 + h ^ 2) + δ') - (-(m : ℝ) * h / (x ^ 2 + h ^ 2)) = δ' := by
        ring
      rw [hsub_eq]
      have hr : 2 * ((m : ℝ) * A / ‖z x‖ ^ 3) = 2 * (m : ℝ) * A / ‖z x‖ ^ 3 := by ring
      linarith [hδ'_bound]
  have hΦ_inj : Set.InjOn Φ (Set.Ioi x₀) :=
    injOn_of_phase_deriv_bound hm_pos hA_pos hT_pos hh_lo
      (fun x hx => by rw [← hz_norm]; exact hz_gt_T x hx)
      (fun x hx => by
        obtain ⟨d, hd, hbd⟩ := hΦ_deriv x hx
        rw [hz_norm] at hbd
        exact ⟨d, hd, hbd⟩)
  let R : Set ℝ := {x : ℝ | sliceIm P k θ h x = 0 ∧ x₀ < x}
  let J : Set ℤ := {j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + uP) ((n : ℝ) * θ + vP)}
  have hJfin : J.Finite := int_mul_pi_mem_Ioo_finite _ _
  let φ : ℝ → ℤ := fun x => Int.floor (Φ x / π)
  have hφ_maps : Set.MapsTo φ R J := by
    intro x hx
    obtain ⟨j, hj⟩ := hΦ_zero x hx.2 hx.1
    have hdiv : Φ x / π = (j : ℝ) := by
      rw [← hj, mul_div_cancel_right₀ _ Real.pi_ne_zero]
    have hφx : φ x = j := by simp [φ, hdiv]
    rw [Set.mem_ofPred_eq, hφx, hj]
    exact hΦ_range x hx.2
  have hφ_inj : Set.InjOn φ R := by
    intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨j₁, hj₁⟩ := hΦ_zero x₁ hx₁.2 hx₁.1
    obtain ⟨j₂, hj₂⟩ := hΦ_zero x₂ hx₂.2 hx₂.1
    have hφ₁ : φ x₁ = j₁ := by
      simp [φ, ← hj₁, mul_div_cancel_right₀ _ Real.pi_ne_zero]
    have hφ₂ : φ x₂ = j₂ := by
      simp [φ, ← hj₂, mul_div_cancel_right₀ _ Real.pi_ne_zero]
    have hjeq : j₁ = j₂ := by rw [← hφ₁, ← hφ₂, heq]
    exact hΦ_inj hx₁.2 hx₂.2 (by rw [← hj₁, ← hj₂, hjeq])
  exact Set.ncard_le_ncard_of_injOn φ hφ_maps hφ_inj hJfin

private lemma outer_zeros_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n) {P : ℂ[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = n - k) (hpred : P.coeff (n - k - 1) = 0)
    {T : ℝ} (hT1 : 1 ≤ T)
    (hAT : (∑ j ∈ Finset.range (n - k - 1), ‖P.coeff j‖) + 1 ≤ T ^ 2 / 2)
    {θ h : ℝ} (hsin : Real.sin ((n : ℝ) * θ) ≠ 0)
    (hh_lo : 2 * ((∑ j ∈ Finset.range (n - k - 1), ‖P.coeff j‖) + 1) / T < |h|)
    (hh_hi : |h| < T) :
    let m := n - k
    let A := (∑ j ∈ Finset.range (m - 1), ‖P.coeff j‖) + 1
    let uP : ℝ → ℝ := fun y => min 0 ((m : ℝ) * Real.arcsin (y / T)) - 2 * A / T ^ 2
    let vP : ℝ → ℝ := fun y => max 0 ((m : ℝ) * Real.arcsin (y / T)) + 2 * A / T ^ 2
    ({x : ℝ | sliceIm P k θ h x = 0 ∧ T ^ 2 < x ^ 2 + h ^ 2}).ncard ≤
    ({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + uP h) ((n : ℝ) * θ + vP h)}).ncard +
    ({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * (θ + π) + uP (-h)) ((n : ℝ) * (θ + π) + vP (-h))}).ncard := by
  intro m A uP vP
  have hsubT : 0 < T ^ 2 - h ^ 2 := by nlinarith [abs_lt.1 hh_hi]
  let x₀ : ℝ := Real.sqrt (T ^ 2 - h ^ 2)
  let R : Set ℝ := {x : ℝ | sliceIm P k θ h x = 0 ∧ x₀ < x}
  let L : Set ℝ := {x : ℝ | sliceIm P k θ h x = 0 ∧ x < -x₀}
  let R' : Set ℝ := {y : ℝ | sliceIm P k (θ + π) (-h) y = 0 ∧ x₀ < y}
  have hsub : {x : ℝ | sliceIm P k θ h x = 0 ∧ T ^ 2 < x ^ 2 + h ^ 2} ⊆ R ∪ L := by
    intro x ⟨hf, hgt⟩
    have hsq : x₀ ^ 2 < x ^ 2 := by
      rw [Real.sq_sqrt hsubT.le]; linarith
    rcases lt_or_gt_of_ne (show x ≠ 0 by intro h0; rw [h0] at hsq; nlinarith) with hneg | hpos
    · right
      exact ⟨hf, by nlinarith [Real.sqrt_nonneg (T ^ 2 - h ^ 2)]⟩
    · left
      exact ⟨hf, by nlinarith [Real.sqrt_nonneg (T ^ 2 - h ^ 2)]⟩
  have hL_eq : L = (fun y => -y) '' R' := by
    have hsym : ∀ y : ℝ, sliceIm P k θ h (-y) = 0 ↔ sliceIm P k (θ + π) (-h) y = 0 := by
      intro y
      have harg : Complex.exp (((θ + π : ℝ) : ℂ) * Complex.I) *
          ((y : ℂ) + ((-h : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) * (((-y : ℝ) : ℂ) + (h : ℂ) * Complex.I) := by
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
        ring
      have hpre : Complex.exp ((k : ℂ) * ((θ + π : ℝ) : ℂ) * Complex.I) =
          (((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
        have h1 : (k : ℂ) * ((θ + π : ℝ) : ℂ) * Complex.I =
            (k : ℂ) * ((π : ℂ) * Complex.I) + (k : ℂ) * (θ : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
        push_cast; ring
      simp only [sliceIm]
      rw [harg, hpre]
      have hreassoc : ((((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) *
          P.eval (Complex.exp ((θ : ℂ) * Complex.I) * (((-y : ℝ) : ℂ) + (h : ℂ) * Complex.I)) =
          ((((-1 : ℝ) ^ k : ℝ) : ℂ)) * (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
            P.eval (Complex.exp ((θ : ℂ) * Complex.I) * (((-y : ℝ) : ℂ) + (h : ℂ) * Complex.I))) := by
        ring
      rw [hreassoc, Complex.im_ofReal_mul, mul_eq_zero]
      have hne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      tauto
    ext x
    simp only [L, R', Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hf, hx⟩
      refine ⟨-x, ⟨(hsym (-x)).1 (by simpa using hf), by linarith⟩, by ring⟩
    · rintro ⟨y, ⟨hf, hy⟩, rfl⟩
      exact ⟨(hsym y).2 hf, by linarith⟩
  have hR_le := right_ray_zeros_le hk hkn hmon hdeg hpred hT1 hAT (θ := θ) (h := h) hh_lo hh_hi
  have hR'_le := right_ray_zeros_le hk hkn hmon hdeg hpred hT1 hAT
    (θ := θ + π) (h := -h) (by simpa using hh_lo) (by simpa using hh_hi)
  have hL_ncard : L.ncard = R'.ncard := by
    rw [hL_eq, Set.ncard_image_of_injective _ neg_injective]
  have hSfin := (slice_zeros_finite_and_card hkn hmon hdeg θ h hsin).1
  have hRL_fin : (R ∪ L).Finite :=
    (hSfin.subset (fun x hx => hx.1)).union (hSfin.subset (fun x hx => hx.1))
  calc
    ({x : ℝ | sliceIm P k θ h x = 0 ∧ T ^ 2 < x ^ 2 + h ^ 2}).ncard
        ≤ (R ∪ L).ncard := Set.ncard_le_ncard hsub hRL_fin
    _ ≤ R.ncard + L.ncard := Set.ncard_union_le R L
    _ = R.ncard + R'.ncard := by rw [hL_ncard]
    _ ≤ _ := add_le_add hR_le (by simpa [x₀, neg_sq] using hR'_le)

private noncomputable def uBound (m : ℕ) (A T y : ℝ) : ℝ :=
  min 0 ((m : ℝ) * Real.arcsin (y / T)) - 2 * A / T ^ 2

private noncomputable def vBound (m : ℕ) (A T y : ℝ) : ℝ :=
  max 0 ((m : ℝ) * Real.arcsin (y / T)) + 2 * A / T ^ 2

private noncomputable def latPlus (n m : ℕ) (A T θ h : ℝ) : ℝ≥0∞ :=
  (({j : ℤ | (j : ℝ) * π ∈
    Set.Ioo ((n : ℝ) * θ + uBound m A T h) ((n : ℝ) * θ + vBound m A T h)}).ncard : ℝ≥0∞)

private noncomputable def latMinus (n m : ℕ) (A T θ h : ℝ) : ℝ≥0∞ :=
  (({j : ℤ | (j : ℝ) * π ∈
    Set.Ioo ((n : ℝ) * (θ + π) + uBound m A T (-h)) ((n : ℝ) * (θ + π) + vBound m A T (-h))}).ncard : ℝ≥0∞)

private lemma continuous_uBound (m : ℕ) (A T : ℝ) : Continuous (uBound m A T) :=
  (continuous_const.min (continuous_const.mul (Real.continuous_arcsin.comp (continuous_id.div_const T)))).sub
    continuous_const

private lemma continuous_vBound (m : ℕ) (A T : ℝ) : Continuous (vBound m A T) :=
  (continuous_const.max (continuous_const.mul (Real.continuous_arcsin.comp (continuous_id.div_const T)))).add
    continuous_const

private lemma measurable_latPlus (n m : ℕ) (A T : ℝ) :
    Measurable (fun p : ℝ × ℝ => latPlus n m A T p.1 p.2) :=
  measurable_lattice_count (continuous_uBound m A T) (continuous_vBound m A T)

private lemma measurable_latMinus (n m : ℕ) (A T : ℝ) :
    Measurable (fun p : ℝ × ℝ => latMinus n m A T p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => latMinus n m A T p.1 p.2) =
      (fun p : ℝ × ℝ => latPlus n m A T p.1 p.2) ∘ (fun p : ℝ × ℝ => (p.1 + π, -p.2)) := rfl
  rw [heq]
  have hmap : Measurable (fun p : ℝ × ℝ => (p.1 + π, -p.2)) := by fun_prop
  exact (measurable_latPlus n m A T).comp hmap

private lemma lattice_double_lintegral_le {n m : ℕ} (hn_pos : 0 < n) (hm_pos : 0 < m)
    {A T H₀ : ℝ} (hA_pos : 0 < A) (hT_pos : 0 < T) (hH₀_pos : 0 < H₀) (hH₀_lt : H₀ < T) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in (Set.Ioo (-T) (-H₀) ∪ Set.Ioo H₀ T),
      (latPlus n m A T θ h + latMinus n m A T θ h) ≤
      ENNReal.ofReal (2 * (m : ℝ) * (π - 2) * T + 16 * A / T) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
  have hMp_meas := measurable_latPlus n m A T
  have hMm_meas := measurable_latMinus n m A T
  let D : Set ℝ := Set.Ioo (-T) (-H₀) ∪ Set.Ioo H₀ T
  have hD_meas : MeasurableSet D := measurableSet_Ioo.union measurableSet_Ioo
  have hD_sub : D ⊆ Set.Ioo (-T) T := by
    intro h hh
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, by linarith⟩
    · exact ⟨by linarith, h2⟩
  rw [MeasureTheory.lintegral_lintegral_swap (hMp_meas.add hMm_meas).aemeasurable]
  have hinner : ∀ h ∈ D,
      ∫⁻ θ in Set.Ioo (0 : ℝ) π, (latPlus n m A T θ h + latMinus n m A T θ h) =
      ENNReal.ofReal (2 * (m : ℝ) * Real.arcsin (|h| / T) + 8 * A / T ^ 2) := by
    intro h hh
    have hh_hi : |h| < T := abs_lt.2 (hD_sub hh)
    have huv : ∀ y : ℝ, |y| < T →
        vBound m A T y - uBound m A T y = (m : ℝ) * Real.arcsin (|y| / T) + 4 * A / T ^ 2 := by
      intro y hy
      rcases le_total 0 y with hy0 | hy0
      · have harc : 0 ≤ Real.arcsin (y / T) := Real.arcsin_nonneg.2 (div_nonneg hy0 hT_pos.le)
        have hmin : min 0 ((m : ℝ) * Real.arcsin (y / T)) = 0 := min_eq_left (by positivity)
        have hmax : max 0 ((m : ℝ) * Real.arcsin (y / T)) = (m : ℝ) * Real.arcsin (y / T) :=
          max_eq_right (by positivity)
        simp only [uBound, vBound, hmin, hmax, abs_of_nonneg hy0]
        ring
      · have harc : Real.arcsin (y / T) ≤ 0 := Real.arcsin_nonpos.2 (div_nonpos_of_nonpos_of_nonneg hy0 hT_pos.le)
        have hmin : min 0 ((m : ℝ) * Real.arcsin (y / T)) = (m : ℝ) * Real.arcsin (y / T) :=
          min_eq_right (by nlinarith)
        have hmax : max 0 ((m : ℝ) * Real.arcsin (y / T)) = 0 := max_eq_left (by nlinarith)
        simp only [uBound, vBound, hmin, hmax, abs_of_nonpos hy0, neg_div, Real.arcsin_neg]
        ring
    have hMp_i : ∫⁻ θ in Set.Ioo (0 : ℝ) π, latPlus n m A T θ h =
        ENNReal.ofReal ((m : ℝ) * Real.arcsin (|h| / T) + 4 * A / T ^ 2) := by
      have hle : uBound m A T h ≤ vBound m A T h := by
        have h1 := huv h hh_hi
        have h2 : 0 ≤ Real.arcsin (|h| / T) := Real.arcsin_nonneg.2 (by positivity)
        have h3 : 0 ≤ (m : ℝ) * Real.arcsin (|h| / T) + 4 * A / T ^ 2 := by positivity
        linarith
      simp only [latPlus]
      rw [lintegral_int_mul_pi_mem_Ioo hn_pos hle, huv h hh_hi]
    have hMm_i : ∫⁻ θ in Set.Ioo (0 : ℝ) π, latMinus n m A T θ h =
        ENNReal.ofReal ((m : ℝ) * Real.arcsin (|h| / T) + 4 * A / T ^ 2) := by
      have hset : ∀ θ : ℝ,
          {j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * (θ + π) + uBound m A T (-h))
            ((n : ℝ) * (θ + π) + vBound m A T (-h))} =
          {j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + ((n : ℝ) * π + uBound m A T (-h)))
            ((n : ℝ) * θ + ((n : ℝ) * π + vBound m A T (-h)))} := by
        intro θ; ext j
        simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      have heq : (fun θ => latMinus n m A T θ h) = fun θ =>
          (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + ((n : ℝ) * π + uBound m A T (-h)))
            ((n : ℝ) * θ + ((n : ℝ) * π + vBound m A T (-h)))}).ncard : ℝ≥0∞) := by
        ext θ; simp only [latMinus, hset θ]
      have hle : (n : ℝ) * π + uBound m A T (-h) ≤ (n : ℝ) * π + vBound m A T (-h) := by
        have h1 := huv (-h) (by simpa using hh_hi)
        have h2 : 0 ≤ Real.arcsin (|-h| / T) := Real.arcsin_nonneg.2 (by positivity)
        have h3 : 0 ≤ (m : ℝ) * Real.arcsin (|-h| / T) + 4 * A / T ^ 2 := by positivity
        linarith
      rw [heq, lintegral_int_mul_pi_mem_Ioo hn_pos hle]
      have hdiff : ((n : ℝ) * π + vBound m A T (-h)) - ((n : ℝ) * π + uBound m A T (-h)) =
          (m : ℝ) * Real.arcsin (|h| / T) + 4 * A / T ^ 2 := by
        have := huv (-h) (by simpa using hh_hi)
        rw [abs_neg] at this
        linarith
      rw [hdiff]
    have hMp_h : Measurable (fun θ : ℝ => latPlus n m A T θ h) := by
      have hcomp : (fun θ : ℝ => latPlus n m A T θ h) =
          (fun p : ℝ × ℝ => latPlus n m A T p.1 p.2) ∘ (fun θ : ℝ => (θ, h)) := rfl
      rw [hcomp]
      exact hMp_meas.comp (measurable_id.prodMk measurable_const)
    rw [MeasureTheory.lintegral_add_left hMp_h]
    rw [hMp_i, hMm_i, ← ENNReal.ofReal_add
      (by have := Real.arcsin_nonneg.2 (show 0 ≤ |h| / T by positivity); positivity)
      (by have := Real.arcsin_nonneg.2 (show 0 ≤ |h| / T by positivity); positivity)]
    congr 1; ring
  rw [MeasureTheory.setLIntegral_congr_fun hD_meas hinner]
  calc
    ∫⁻ h in D, ENNReal.ofReal (2 * (m : ℝ) * Real.arcsin (|h| / T) + 8 * A / T ^ 2)
        ≤ ∫⁻ h in Set.Ioo (-T) T,
          ENNReal.ofReal (2 * (m : ℝ) * Real.arcsin (|h| / T) + 8 * A / T ^ 2) :=
      MeasureTheory.lintegral_mono_set hD_sub
    _ = ENNReal.ofReal (∫ h in Set.Ioo (-T) T,
          (2 * (m : ℝ) * Real.arcsin (|h| / T) + 8 * A / T ^ 2)) := by
      symm
      apply MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      · have hcont : Continuous (fun h : ℝ => 2 * (m : ℝ) * Real.arcsin (|h| / T) + 8 * A / T ^ 2) :=
          (continuous_const.mul (Real.continuous_arcsin.comp (continuous_abs.div_const T))).add
            continuous_const
        exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
      · filter_upwards with h
        have : 0 ≤ Real.arcsin (|h| / T) := Real.arcsin_nonneg.2 (by positivity)
        positivity
    _ = ENNReal.ofReal (2 * (m : ℝ) * (π - 2) * T + 16 * A / T) := by
      congr 1
      have hint1 : IntegrableOn (fun h : ℝ => 2 * (m : ℝ) * Real.arcsin (|h| / T)) (Set.Ioo (-T) T) :=
        ((continuous_const.mul (Real.continuous_arcsin.comp (continuous_abs.div_const T))).integrableOn_Icc).mono_set
          Set.Ioo_subset_Icc_self
      have hint2 : IntegrableOn (fun _ : ℝ => 8 * A / T ^ 2) (Set.Ioo (-T) T) :=
        (continuous_const.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
      rw [MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_const_mul,
        integral_arcsin_abs_div hT_pos, MeasureTheory.setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioo_of_le (by linarith)]
      field_simp [hT_pos.ne']
      ring

theorem H2_proof :
    ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
      ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
        ∀ ξ : Fin (n - k) → ℂ,
          (List.ofFn ξ : Multiset ℂ) =
            (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
        ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
          ENNReal.ofReal (2 * ((n - k : ℕ) : ℝ) * T) ≤
            ENNReal.ofReal (1 / 2) * (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
              ENNReal.ofReal (((n - k : ℕ) : ℝ) -
                (({x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
                  (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval
                    (Complex.exp ((θ : ℂ) * Complex.I) *
                      ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) +
            ENNReal.ofReal (1 / 2) * (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
              ENNReal.ofReal (({x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
                (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval
                  (Complex.exp ((θ : ℂ) * Complex.I) *
                    ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2}).ncard : ℝ)) +
            ENNReal.ofReal ε := by
  intro n k hk hkn G hmon hdeg hcoef _ _ ε hε
  let m : ℕ := n - k
  let P : ℂ[X] := Polynomial.C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)
  obtain ⟨hP_mon, hP_deg, hP_pred⟩ := scaled_deriv_props hkn hmon hdeg hcoef
  let A : ℝ := (∑ j ∈ Finset.range (m - 1), ‖P.coeff j‖) + 1
  have hA_ge1 : 1 ≤ A := by
    have : 0 ≤ ∑ j ∈ Finset.range (m - 1), ‖P.coeff j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hA_pos : 0 < A := by linarith
  have hn_pos : 0 < n := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine ⟨max (Real.sqrt (2 * A) + 1) ((2 * π * (m : ℝ) * A + 8 * A) / ε + 1), fun T hT => ?_⟩
  have hT_ge1 : Real.sqrt (2 * A) + 1 ≤ T := le_trans (le_max_left _ _) hT
  have hT_ge2 : (2 * π * (m : ℝ) * A + 8 * A) / ε + 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT1 : 1 ≤ T := by linarith [Real.sqrt_nonneg (2 * A)]
  have hT_pos : 0 < T := by linarith
  have hT2 : 2 * A < T ^ 2 := by
    have h1 : Real.sqrt (2 * A) < T := by linarith
    have h2 : (Real.sqrt (2 * A)) ^ 2 < T ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * A)]
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hAT : A ≤ T ^ 2 / 2 := by linarith
  let H₀ : ℝ := 2 * A / T
  have hH₀_pos : 0 < H₀ := by positivity
  have hH₀_lt : H₀ < T := by
    rw [div_lt_iff₀ hT_pos]; linarith
  have herr : (2 * π * (m : ℝ) * A + 8 * A) / T ≤ ε := by
    rw [div_le_iff₀ hT_pos]
    have h1 : (2 * π * (m : ℝ) * A + 8 * A) / ε < T := by linarith
    have h2 := (div_lt_iff₀ hε).1 h1
    linarith
  let N_k : ℝ → ℝ → ℕ := fun θ h => ({x : ℝ | sliceIm P k θ h x = 0}).ncard
  let N_T : ℝ → ℝ → ℕ := fun θ h => ({x : ℝ | sliceIm P k θ h x = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2}).ncard
  let N_out : ℝ → ℝ → ℕ := fun θ h => ({x : ℝ | sliceIm P k θ h x = 0 ∧ T ^ 2 < x ^ 2 + h ^ 2}).ncard
  let g_T : ℝ × ℝ → ℕ := fun p =>
    if Real.sin ((n : ℝ) * p.1) ≠ 0 then N_T p.1 p.2 else 0
  have hg_T_meas : Measurable g_T := measurable_disk_count hkn hP_mon hP_deg T hT_pos.le
  have hNT_h_meas : ∀ θ : ℝ, Real.sin ((n : ℝ) * θ) ≠ 0 →
      Measurable (fun h : ℝ => ENNReal.ofReal (N_T θ h : ℝ)) := by
    intro θ hsin
    have h1 : Measurable (fun h : ℝ => g_T (θ, h)) :=
      hg_T_meas.comp (measurable_const.prodMk measurable_id)
    have h2 : (fun h : ℝ => ENNReal.ofReal (N_T θ h : ℝ)) =
        fun h : ℝ => ((g_T (θ, h) : ℕ) : ℝ≥0∞) := by
      ext h; simp [g_T, hsin]
    rw [h2]
    exact measurable_from_top.comp h1
  have hNT_outer_aemeas : AEMeasurable (fun θ : ℝ => ∫⁻ h : ℝ, ENNReal.ofReal (N_T θ h : ℝ))
      (volume.restrict (Set.Ioo (0 : ℝ) π)) := by
    have hmeas : Measurable (fun θ : ℝ => ∫⁻ h : ℝ, ((g_T (θ, h) : ℕ) : ℝ≥0∞)) :=
      (measurable_from_top.comp hg_T_meas).lintegral_prod_right'
    refine hmeas.aemeasurable.congr ?_
    filter_upwards [ae_restrict_of_ae (ae_sin_nat_mul_ne_zero hn_pos)] with θ hsin
    congr 1; ext h
    simp [g_T, hsin]
  have hMp_meas := measurable_latPlus n m A T
  have hMm_meas := measurable_latMinus n m A T
  let D : Set ℝ := Set.Ioo (-T) (-H₀) ∪ Set.Ioo H₀ T
  have hD_meas : MeasurableSet D := measurableSet_Ioo.union measurableSet_Ioo
  have hD_sub : D ⊆ Set.Ioo (-T) T := by
    intro h hh
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, by linarith⟩
    · exact ⟨by linarith, h2⟩
  have hD_vol : volume D = ENNReal.ofReal (2 * (T - H₀)) := by
    rw [MeasureTheory.measure_union _ measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo]
    · rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1; ring
    · rw [Set.disjoint_left]
      intro h h1 h2
      linarith [h1.2, h2.1]
  have hM_int_le :
      ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h) ≤
      ENNReal.ofReal (2 * (m : ℝ) * (π - 2) * T + 16 * A / T) :=
    lattice_double_lintegral_le hn_pos (by omega) hA_pos hT_pos hH₀_pos hH₀_lt
  have hmain :
      ENNReal.ofReal (2 * π * (m : ℝ) * (T - H₀)) ≤
      (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ))) +
      (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, ENNReal.ofReal (N_T θ h : ℝ)) +
      ENNReal.ofReal (2 * (m : ℝ) * (π - 2) * T + 16 * A / T) := by
    have hconst :
        ENNReal.ofReal (2 * π * (m : ℝ) * (T - H₀)) =
        ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in D, ENNReal.ofReal (m : ℝ) := by
      simp only [MeasureTheory.lintegral_const, Measure.restrict_apply_univ, hD_vol,
        Real.volume_Ioo, sub_zero]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [hconst]
    have hstep1 :
        ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in D, ENNReal.ofReal (m : ℝ) ≤
        ∫⁻ θ in Set.Ioo (0 : ℝ) π,
          ((∫⁻ h : ℝ, ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ))) +
           (∫⁻ h : ℝ, ENNReal.ofReal (N_T θ h : ℝ)) +
           (∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h))) := by
      apply MeasureTheory.lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae (ae_sin_nat_mul_ne_zero hn_pos)] with θ hsin
      have hpoint : ∀ h ∈ D,
          ENNReal.ofReal (m : ℝ) ≤
          ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ)) + ENNReal.ofReal (N_T θ h : ℝ) +
          (latPlus n m A T θ h + latMinus n m A T θ h) := by
        intro h hh
        have hfin_card := slice_zeros_finite_and_card hkn hP_mon hP_deg θ h hsin
        have hdisj : Disjoint {x : ℝ | sliceIm P k θ h x = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2}
            {x : ℝ | sliceIm P k θ h x = 0 ∧ T ^ 2 < x ^ 2 + h ^ 2} := by
          rw [Set.disjoint_left]
          intro x h1 h2; linarith [h1.2, h2.2]
        have hunion : {x : ℝ | sliceIm P k θ h x = 0} =
            {x : ℝ | sliceIm P k θ h x = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2} ∪
            {x : ℝ | sliceIm P k θ h x = 0 ∧ T ^ 2 < x ^ 2 + h ^ 2} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_union]
          constructor
          · intro hx
            rcases le_or_gt (x ^ 2 + h ^ 2) (T ^ 2) with hle | hgt
            · exact Or.inl ⟨hx, hle⟩
            · exact Or.inr ⟨hx, hgt⟩
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        have hncard_sum : N_k θ h = N_T θ h + N_out θ h := by
          simp only [N_k, N_T, N_out]
          rw [hunion, Set.ncard_union_eq hdisj
            (hfin_card.1.subset (fun x hx => hx.1))
            (hfin_card.1.subset (fun x hx => hx.1))]
        have hh_lo : 2 * A / T < |h| := by
          rcases hh with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact h1
        have hh_hi : |h| < T := abs_lt.2 (hD_sub hh)
        have hout_le := outer_zeros_le hk hkn hP_mon hP_deg hP_pred hT1 hAT hsin hh_lo hh_hi
        have hle_m : (N_k θ h : ℝ) ≤ (m : ℝ) := by exact_mod_cast hfin_card.2
        have hreal : (m : ℝ) ≤ ((m : ℝ) - (N_k θ h : ℝ)) + (N_T θ h : ℝ) +
            ((({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + uBound m A T h) ((n : ℝ) * θ + vBound m A T h)}).ncard : ℝ) +
             (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * (θ + π) + uBound m A T (-h)) ((n : ℝ) * (θ + π) + vBound m A T (-h))}).ncard : ℝ)) := by
          have h1 : (N_k θ h : ℝ) = (N_T θ h : ℝ) + (N_out θ h : ℝ) := by exact_mod_cast hncard_sum
          have h2 : (N_out θ h : ℝ) ≤
              (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + uBound m A T h) ((n : ℝ) * θ + vBound m A T h)}).ncard : ℝ) +
              (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * (θ + π) + uBound m A T (-h)) ((n : ℝ) * (θ + π) + vBound m A T (-h))}).ncard : ℝ) := by
            exact_mod_cast hout_le
          linarith
        calc
          ENNReal.ofReal (m : ℝ)
              ≤ ENNReal.ofReal (((m : ℝ) - (N_k θ h : ℝ)) + (N_T θ h : ℝ) +
                  ((({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + uBound m A T h) ((n : ℝ) * θ + vBound m A T h)}).ncard : ℝ) +
                   (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * (θ + π) + uBound m A T (-h)) ((n : ℝ) * (θ + π) + vBound m A T (-h))}).ncard : ℝ))) :=
            ENNReal.ofReal_le_ofReal hreal
          _ = ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ)) + ENNReal.ofReal (N_T θ h : ℝ) +
              (latPlus n m A T θ h + latMinus n m A T θ h) := by
            rw [ENNReal.ofReal_add (by linarith [Nat.cast_nonneg (α := ℝ) (N_T θ h)]) (by positivity),
              ENNReal.ofReal_add (by linarith) (by positivity),
              ENNReal.ofReal_add (by positivity) (by positivity)]
            simp [latPlus, latMinus]
      have hM_h_meas : Measurable (fun h : ℝ => latPlus n m A T θ h + latMinus n m A T θ h) := by
        have hp : Measurable (fun h : ℝ => latPlus n m A T θ h) := by
          have hcomp : (fun h : ℝ => latPlus n m A T θ h) =
              (fun p : ℝ × ℝ => latPlus n m A T p.1 p.2) ∘ (fun h : ℝ => (θ, h)) := rfl
          rw [hcomp]
          exact hMp_meas.comp (measurable_const.prodMk measurable_id)
        have hm : Measurable (fun h : ℝ => latMinus n m A T θ h) := by
          have hcomp : (fun h : ℝ => latMinus n m A T θ h) =
              (fun p : ℝ × ℝ => latMinus n m A T p.1 p.2) ∘ (fun h : ℝ => (θ, h)) := rfl
          rw [hcomp]
          exact hMm_meas.comp (measurable_const.prodMk measurable_id)
        exact hp.add hm
      calc
        ∫⁻ h in D, ENNReal.ofReal (m : ℝ)
            ≤ ∫⁻ h in D, (ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ)) + ENNReal.ofReal (N_T θ h : ℝ) +
                (latPlus n m A T θ h + latMinus n m A T θ h)) :=
          MeasureTheory.setLIntegral_mono_ae' hD_meas (ae_of_all _ hpoint)
        _ = (∫⁻ h in D, (ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ)) + ENNReal.ofReal (N_T θ h : ℝ))) +
            (∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h)) :=
          MeasureTheory.lintegral_add_right _ hM_h_meas
        _ = (∫⁻ h in D, ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ))) +
            (∫⁻ h in D, ENNReal.ofReal (N_T θ h : ℝ)) +
            (∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h)) := by
          rw [MeasureTheory.lintegral_add_right _ (hNT_h_meas θ hsin)]
        _ ≤ (∫⁻ h : ℝ, ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ))) +
            (∫⁻ h : ℝ, ENNReal.ofReal (N_T θ h : ℝ)) +
            (∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h)) := by
          gcongr
          · exact Measure.restrict_le_self
          · exact Measure.restrict_le_self
    have hM_outer_meas : Measurable (fun θ : ℝ => ∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h)) :=
      (hMp_meas.add hMm_meas).lintegral_prod_right'
    calc
      ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in D, ENNReal.ofReal (m : ℝ)
          ≤ ∫⁻ θ in Set.Ioo (0 : ℝ) π,
              ((∫⁻ h : ℝ, ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ))) +
               (∫⁻ h : ℝ, ENNReal.ofReal (N_T θ h : ℝ)) +
               (∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h))) := hstep1
      _ = (∫⁻ θ in Set.Ioo (0 : ℝ) π,
              ((∫⁻ h : ℝ, ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ))) +
               (∫⁻ h : ℝ, ENNReal.ofReal (N_T θ h : ℝ)))) +
          (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h)) :=
        MeasureTheory.lintegral_add_right _ hM_outer_meas
      _ = (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ))) +
          (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, ENNReal.ofReal (N_T θ h : ℝ)) +
          (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h)) := by
        rw [MeasureTheory.lintegral_add_right' _ hNT_outer_aemeas]
      _ ≤ (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ))) +
          (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, ENNReal.ofReal (N_T θ h : ℝ)) +
          ENNReal.ofReal (2 * (m : ℝ) * (π - 2) * T + 16 * A / T) := by
        gcongr
  let S_int : ℝ≥0∞ :=
    (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ))) +
    (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, ENNReal.ofReal (N_T θ h : ℝ))
  let R_err : ℝ := 2 * (m : ℝ) * (π - 2) * T + 16 * A / T
  have hR_nn : 0 ≤ R_err := by
    have hpi2 : 0 ≤ π - 2 := by linarith [Real.pi_gt_three]
    positivity
  have hS_eps : ENNReal.ofReal (4 * (m : ℝ) * T) ≤ S_int + ENNReal.ofReal (2 * ε) := by
    have h1 : ENNReal.ofReal (4 * (m : ℝ) * T) + ENNReal.ofReal R_err ≤
        S_int + ENNReal.ofReal (2 * ε) + ENNReal.ofReal R_err := by
      have hle_lhs : ENNReal.ofReal (4 * (m : ℝ) * T) + ENNReal.ofReal R_err ≤
          ENNReal.ofReal (2 * π * (m : ℝ) * (T - H₀)) + ENNReal.ofReal (2 * ε) := by
        have hsub_nn : 0 ≤ T - H₀ := by linarith
        rw [← ENNReal.ofReal_add (by positivity) hR_nn,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h2err : (4 * π * (m : ℝ) * A + 16 * A) / T ≤ 2 * ε := by
          have : (4 * π * (m : ℝ) * A + 16 * A) / T = 2 * ((2 * π * (m : ℝ) * A + 8 * A) / T) := by ring
          linarith
        have hid : 2 * π * (m : ℝ) * (T - H₀) + (4 * π * (m : ℝ) * A + 16 * A) / T =
            4 * (m : ℝ) * T + R_err := by
          simp only [H₀, R_err]
          field_simp [hT_pos.ne']
          ring
        linarith
      calc
        ENNReal.ofReal (4 * (m : ℝ) * T) + ENNReal.ofReal R_err
            ≤ ENNReal.ofReal (2 * π * (m : ℝ) * (T - H₀)) + ENNReal.ofReal (2 * ε) := hle_lhs
        _ ≤ (S_int + ENNReal.ofReal R_err) + ENNReal.ofReal (2 * ε) := by gcongr
        _ = S_int + ENNReal.ofReal (2 * ε) + ENNReal.ofReal R_err := by ac_rfl
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h1
  have hmul : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (4 * (m : ℝ) * T) ≤
      ENNReal.ofReal (1 / 2) * (S_int + ENNReal.ofReal (2 * ε)) := by gcongr
  rw [mul_add, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)] at hmul
  have hlhs : (1 / 2 : ℝ) * (4 * (m : ℝ) * T) = 2 * (m : ℝ) * T := by ring
  have hrhs : (1 / 2 : ℝ) * (2 * ε) = ε := by ring
  rw [hlhs, hrhs] at hmul
  simpa only [S_int, mul_add, N_k, N_T, sliceIm, P, m] using hmul

end Erdos114H2Work

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H4_R1_H2_R1.H2 :=
  Erdos114H2Work.H2_proof
