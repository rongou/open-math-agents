import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-!
Proof of Erdos 114 step R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2:
explicit power-map curvature bound on I = [-3, 3] via branch decomposition, unimodality
of line-projection heights, and elementary Bernoulli rpow comparison.
-/

namespace Erdos114PowerMapH2

open Polynomial MeasureTheory Set Real

/- Section 1: Elementary real, trigonometric, and monotone preimage helpers -/

private lemma ncard_biUnion_finset {α ι : Type*} [DecidableEq ι] (t : Finset ι) (f : ι → Set α)
    (hdisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (f i) (f j))
    (hfin : ∀ i ∈ t, (f i).Finite) :
    (⋃ i ∈ t, f i).ncard = ∑ i ∈ t, (f i).ncard := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hbi : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext x; simp
    rw [hbi, Finset.sum_insert ha, Set.ncard_union_eq
      (Set.disjoint_iUnion₂_right.mpr fun i hi =>
        hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi)))
      (hfin a (Finset.mem_insert_self a s))
      (s.finite_toSet.biUnion fun i hi => hfin i (Finset.mem_insert_of_mem hi))]
    rw [ih (fun i hi j hj hij =>
          hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
        (fun i hi => hfin i (Finset.mem_insert_of_mem hi))]

private lemma integral_abs_sin_sub (α : ℝ) :
    ∫ θ in Set.Ioo (0 : ℝ) Real.pi, |Real.sin (α - θ)| = 2 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  rw [intervalIntegral.integral_comp_sub_left (fun u => |Real.sin u|) α]
  simp only [sub_zero]
  have hper : Function.Periodic (fun u : ℝ => |Real.sin u|) Real.pi := by
    intro u
    simp [Real.sin_add_pi]
  have hshift := hper.intervalIntegral_add_eq (α - Real.pi) 0
  have h1 : α - Real.pi + Real.pi = α := by ring
  have h2 : (0 : ℝ) + Real.pi = Real.pi := by ring
  rw [h1, h2] at hshift
  rw [hshift]
  have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) Real.pi, |Real.sin u| = Real.sin u := by
    intro u hu
    rw [Set.uIcc_of_le Real.pi_pos.le] at hu
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)
  rw [intervalIntegral.integral_congr hcongr, integral_sin]
  simp
  norm_num

private lemma rpow_bound_12 {n : ℕ} (hn : 10 ≤ n) {τ : ℝ} (hτ : 0 < τ) :
    2 * (n : ℝ) * ((3 : ℝ) ^ (1 / (n : ℝ)) -
      (3 / Real.sqrt (1 + τ ^ 2 * 3 ^ 2)) ^ (1 / (n : ℝ))) ≤ 12 * τ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hden_pos : (0 : ℝ) < 1 + τ ^ 2 * 3 ^ 2 := by positivity
  set R0 : ℝ := (3 : ℝ) ^ (1 / (n : ℝ))
  set y : ℝ := 9 * τ ^ 2 / (2 * (n : ℝ))
  have hy_nonneg : 0 ≤ y := by positivity
  have hR0_pos : 0 < R0 := Real.rpow_pos_of_pos (by norm_num) _
  have hRτ_eq : (3 / Real.sqrt (1 + τ ^ 2 * 3 ^ 2)) ^ (1 / (n : ℝ)) =
      R0 / (1 + 9 * τ ^ 2) ^ (1 / (2 * (n : ℝ))) := by
    rw [Real.div_rpow (by norm_num) (Real.sqrt_nonneg _)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hden_pos.le]
    have hexp : (1 / 2 : ℝ) * (1 / (n : ℝ)) = 1 / (2 * (n : ℝ)) := by ring
    have hbase : 1 + τ ^ 2 * 3 ^ 2 = 1 + 9 * τ ^ 2 := by ring
    rw [hexp, hbase]
  rw [hRτ_eq]
  have hbern : 1 + 9 * τ ^ 2 ≤ (1 + y) ^ (2 * n) := by
    have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ y) (2 * n)
    have hmul : (2 * n : ℕ) * y = 9 * τ ^ 2 := by
      push_cast
      dsimp [y]
      field_simp [hn_pos.ne']
    linarith
  have hpow_le : (1 + 9 * τ ^ 2) ^ (1 / (2 * (n : ℝ))) ≤ 1 + y := by
    have h := Real.rpow_le_rpow (by positivity) hbern (by positivity : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)))
    rw [← Real.rpow_natCast (1 + y) (2 * n), ← Real.rpow_mul (by positivity)] at h
    have hexp : ((2 * n : ℕ) : ℝ) * (1 / (2 * (n : ℝ))) = 1 := by
      push_cast
      field_simp [hn_pos.ne']
    rw [hexp, Real.rpow_one] at h
    exact h
  have hinv_ge : 1 - y ≤ 1 / (1 + 9 * τ ^ 2) ^ (1 / (2 * (n : ℝ))) := by
    have h1 : 1 - y ≤ 1 / (1 + y) := by
      rw [le_div_iff₀ (by positivity : 0 < 1 + y)]
      nlinarith
    have h2 : 1 / (1 + y) ≤ 1 / (1 + 9 * τ ^ 2) ^ (1 / (2 * (n : ℝ))) :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _) hpow_le
    exact h1.trans h2
  have hdiff : R0 - R0 / (1 + 9 * τ ^ 2) ^ (1 / (2 * (n : ℝ))) ≤ R0 * y := by
    have : R0 * (1 - y) ≤ R0 * (1 / (1 + 9 * τ ^ 2) ^ (1 / (2 * (n : ℝ)))) :=
      mul_le_mul_of_nonneg_left hinv_ge hR0_pos.le
    linarith [show R0 * (1 / (1 + 9 * τ ^ 2) ^ (1 / (2 * (n : ℝ)))) =
      R0 / (1 + 9 * τ ^ 2) ^ (1 / (2 * (n : ℝ))) by ring]
  have hstep1 : 2 * (n : ℝ) * (R0 - R0 / (1 + 9 * τ ^ 2) ^ (1 / (2 * (n : ℝ)))) ≤
      9 * R0 * τ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hdiff h2n_pos.le
    have hsimp : 2 * (n : ℝ) * (R0 * y) = 9 * R0 * τ ^ 2 := by
      dsimp [y]
      field_simp [hn_pos.ne']
    linarith
  have hR0_le : R0 ≤ 4 / 3 := by
    have h3 : (3 : ℝ) ≤ (4 / 3 : ℝ) ^ n := by
      have h4 : (3 : ℝ) ≤ (4 / 3 : ℝ) ^ 4 := by norm_num
      have hpow : (4 / 3 : ℝ) ^ 4 ≤ (4 / 3 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact h4.trans hpow
    have h := Real.rpow_le_rpow (by norm_num) h3 (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    rw [← Real.rpow_natCast (4 / 3 : ℝ) n, ← Real.rpow_mul (by norm_num)] at h
    have hexp : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
    rw [hexp, Real.rpow_one] at h
    exact h
  nlinarith

private lemma ncard_preimage_Ioc_strictMono {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hmono : StrictMonoOn f (Icc a b)) (h : ℝ) :
    (({r : ℝ | r ∈ Ioc a b ∧ f r = h}).ncard : ℝ) =
      (Ioc (f a) (f b)).indicator (fun _ => (1 : ℝ)) h := by
  by_cases hh : h ∈ Ioc (f a) (f b)
  · rw [Set.indicator_of_mem hh]
    have hmem : h ∈ Icc (f a) (f b) := Ioc_subset_Icc_self hh
    obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc hab hcont hmem
    have hra : a < r := by
      rcases eq_or_lt_of_le hr.1 with rfl | hlt
      · exact absurd hfr (ne_of_lt hh.1)
      · exact hlt
    have hset : {r' : ℝ | r' ∈ Ioc a b ∧ f r' = h} = {r} := by
      ext r'
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hr', hfr'⟩
        exact hmono.injOn (Ioc_subset_Icc_self hr') hr (hfr'.trans hfr.symm)
      · rintro rfl
        exact ⟨⟨hra, hr.2⟩, hfr⟩
    rw [hset, Set.ncard_singleton]
    norm_num
  · rw [Set.indicator_of_notMem hh]
    have hset : {r' : ℝ | r' ∈ Ioc a b ∧ f r' = h} = ∅ := by
      ext r'
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hr' hfr'
      apply hh
      rw [← hfr']
      exact ⟨hmono ⟨le_rfl, hab⟩ (Ioc_subset_Icc_self hr') hr'.1,
        hmono.monotoneOn (Ioc_subset_Icc_self hr') ⟨hab, le_rfl⟩ hr'.2⟩
    rw [hset, Set.ncard_empty]
    norm_num

private lemma ncard_preimage_Ioc_strictAnti {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hanti : StrictAntiOn f (Icc a b)) (h : ℝ) :
    (({r : ℝ | r ∈ Ioc a b ∧ f r = h}).ncard : ℝ) =
      (Ico (f b) (f a)).indicator (fun _ => (1 : ℝ)) h := by
  have hmono : StrictMonoOn (fun r => -f r) (Icc a b) := fun x hx y hy hxy =>
    neg_lt_neg (hanti hx hy hxy)
  have h1 := ncard_preimage_Ioc_strictMono hab hcont.neg hmono (-h)
  simp only [Pi.neg_apply] at h1
  have hset : {r : ℝ | r ∈ Ioc a b ∧ -f r = -h} = {r : ℝ | r ∈ Ioc a b ∧ f r = h} := by
    ext r; simp
  rw [hset] at h1
  rw [h1]
  by_cases hh : h ∈ Ico (f b) (f a)
  · have hh' : -h ∈ Ioc (-f a) (-f b) := ⟨neg_lt_neg hh.2, neg_le_neg hh.1⟩
    rw [Set.indicator_of_mem hh, Set.indicator_of_mem hh']
  · have hh' : -h ∉ Ioc (-f a) (-f b) := by
      intro ⟨h1', h2'⟩
      exact hh ⟨by linarith, by linarith⟩
    rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem hh']

private lemma integral_indicator_Ioc_one (a b : ℝ) (hab : a ≤ b) :
    ∫ h : ℝ, (Ioc a b).indicator (fun _ => (1 : ℝ)) h = b - a := by
  rw [MeasureTheory.integral_indicator measurableSet_Ioc, MeasureTheory.setIntegral_const,
    Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_one]

private lemma integral_indicator_Ico_one (a b : ℝ) (hab : a ≤ b) :
    ∫ h : ℝ, (Ico a b).indicator (fun _ => (1 : ℝ)) h = b - a := by
  rw [MeasureTheory.integral_indicator measurableSet_Ico, MeasureTheory.setIntegral_const,
    Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_one]

private lemma integrable_indicator_Ioc_one (a b : ℝ) :
    Integrable (fun h : ℝ => (Ioc a b).indicator (fun _ => (1 : ℝ)) h) := by
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (hs := measure_Ioc_lt_top.ne)

private lemma integrable_indicator_Ico_one (a b : ℝ) :
    Integrable (fun h : ℝ => (Ico a b).indicator (fun _ => (1 : ℝ)) h) := by
  rw [integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (hs := measure_Ico_lt_top.ne)

private lemma ncard_preimage_Ioc_finite_strictMono {f : ℝ → ℝ} {a b : ℝ}
    (hmono : StrictMonoOn f (Icc a b)) (h : ℝ) :
    ({r : ℝ | r ∈ Ioc a b ∧ f r = h}).Finite := by
  refine Set.Subsingleton.finite ?_
  rintro r1 ⟨hr1, hfr1⟩ r2 ⟨hr2, hfr2⟩
  exact hmono.injOn (Ioc_subset_Icc_self hr1) (Ioc_subset_Icc_self hr2) (hfr1.trans hfr2.symm)

private lemma ncard_preimage_Ioc_finite_strictAnti {f : ℝ → ℝ} {a b : ℝ}
    (hanti : StrictAntiOn f (Icc a b)) (h : ℝ) :
    ({r : ℝ | r ∈ Ioc a b ∧ f r = h}).Finite := by
  refine Set.Subsingleton.finite ?_
  rintro r1 ⟨hr1, hfr1⟩ r2 ⟨hr2, hfr2⟩
  exact hanti.injOn (Ioc_subset_Icc_self hr1) (Ioc_subset_Icc_self hr2) (hfr1.trans hfr2.symm)

/- Section 2: Complex roots of unity and branch parametrizations -/

private lemma exists_fin_2n_of_pow_eq_pm_one {n : ℕ} (hn : 0 < n) {u : ℂ}
    (hu : u ^ n = 1 ∨ u ^ n = -1) :
    ∃ k : Fin (2 * n), u = Complex.exp (((k : ℝ) * Real.pi / (n : ℝ) : ℝ) * Complex.I) := by
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hu
    rcases hu with h1 | h1 <;> norm_num at h1
  have hnorm : ‖u‖ = 1 := by
    have hpow : ‖u‖ ^ n = 1 ^ n := by
      rw [← norm_pow, one_pow]
      rcases hu with h1 | h1 <;> simp [h1]
    exact (pow_left_inj₀ (norm_nonneg u) zero_le_one hn.ne').mp hpow
  have hu_exp : u = Complex.exp ((Complex.arg u : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [hnorm, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hexp_pow : Complex.exp (((n : ℝ) * Complex.arg u : ℝ) * Complex.I) = u ^ n := by
    conv_rhs => rw [hu_exp]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have harg_range : -Real.pi < Complex.arg u ∧ Complex.arg u ≤ Real.pi :=
    ⟨Complex.neg_pi_lt_arg u, Complex.arg_le_pi u⟩
  have hdiv : ∃ m : ℤ, (n : ℝ) * Complex.arg u = (m : ℝ) * Real.pi := by
    rcases hu with h1 | h1
    · rw [h1, Complex.exp_eq_one_iff] at hexp_pow
      obtain ⟨m, hm⟩ := hexp_pow
      refine ⟨2 * m, ?_⟩
      have hm' := congr_arg Complex.im hm
      simp at hm'
      push_cast
      linarith
    · have h2 : Complex.exp ((((n : ℝ) * Complex.arg u - Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hexp_pow, h1, Complex.exp_pi_mul_I]
        norm_num
      rw [Complex.exp_eq_one_iff] at h2
      obtain ⟨m, hm⟩ := h2
      refine ⟨2 * m + 1, ?_⟩
      have hm' := congr_arg Complex.im hm
      simp at hm'
      push_cast
      linarith
  obtain ⟨m, hm⟩ := hdiv
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm_gt : -(n : ℤ) < m := by
    have hlt : -(n : ℝ) * Real.pi < (m : ℝ) * Real.pi := by
      rw [← hm]
      nlinarith [Real.pi_pos, harg_range.1]
    have : -(n : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  have hm_le : m ≤ (n : ℤ) := by
    have hle : (m : ℝ) * Real.pi ≤ (n : ℝ) * Real.pi := by
      rw [← hm]
      nlinarith [Real.pi_pos, harg_range.2]
    have : (m : ℝ) ≤ (n : ℝ) := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  let k_int : ℤ := if 0 ≤ m then m else m + 2 * (n : ℤ)
  have hk_nonneg : 0 ≤ k_int := by dsimp [k_int]; split_ifs <;> omega
  have hk_lt : k_int < 2 * (n : ℤ) := by dsimp [k_int]; split_ifs <;> omega
  refine ⟨⟨k_int.toNat, by omega⟩, ?_⟩
  rw [hu_exp]
  have hk_cast : ((k_int.toNat : ℕ) : ℝ) = (k_int : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hk_nonneg
  rw [hk_cast]
  have harg_eq : Complex.arg u = (m : ℝ) * Real.pi / (n : ℝ) := by
    field_simp [hn_pos.ne']
    linarith
  rw [harg_eq]
  dsimp [k_int]
  split_ifs with h0
  · rfl
  · rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-1, ?_⟩
    push_cast
    field_simp [hnc]
    ring

private lemma ray_inj {n : ℕ} (hn : 0 < n) {k1 k2 : Fin (2 * n)} {s1 s2 : ℝ}
    (hs1 : 0 < s1) (hs2 : 0 < s2)
    (heq : (s1 : ℂ) * Complex.exp (((k1 : ℝ) * Real.pi / (n : ℝ) : ℝ) * Complex.I) =
      (s2 : ℂ) * Complex.exp (((k2 : ℝ) * Real.pi / (n : ℝ) : ℝ) * Complex.I)) :
    k1 = k2 ∧ s1 = s2 := by
  have hs : s1 = s2 := by
    have hnorm := congr_arg norm heq
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hs1, abs_of_pos hs2] at hnorm
    exact hnorm
  subst hs
  have hs1c : (s1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs1.ne'
  have hexp := mul_left_cancel₀ hs1c heq
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨m, hm⟩ := hexp
  have hm' := congr_arg Complex.im hm
  simp at hm'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdiff : ((k1 : ℝ) - (k2 : ℝ)) = 2 * (m : ℝ) * (n : ℝ) := by
    have h1 : ((k1 : ℝ) - (k2 : ℝ)) * Real.pi / (n : ℝ) = (m : ℝ) * (2 * Real.pi) := by
      rw [sub_mul, sub_div]; linarith
    have h2 : ((k1 : ℝ) - (k2 : ℝ)) / (n : ℝ) = 2 * (m : ℝ) := by
      have hpi := Real.pi_pos.ne'
      field_simp [hpi] at h1 ⊢
      linarith
    field_simp [hn_pos.ne'] at h2
    linarith
  have hdiff_int : ((k1 : ℕ) : ℤ) - ((k2 : ℕ) : ℤ) = 2 * m * (n : ℤ) := by
    exact_mod_cast hdiff
  have hm0 : m = 0 := by
    have hk1 : ((k1 : ℕ) : ℤ) < 2 * (n : ℤ) := by exact_mod_cast k1.isLt
    have hk2 : ((k2 : ℕ) : ℤ) < 2 * (n : ℤ) := by exact_mod_cast k2.isLt
    nlinarith
  rw [hm0] at hdiff_int
  have hk_eq : (k1 : ℕ) = (k2 : ℕ) := by omega
  exact ⟨Fin.ext hk_eq, rfl⟩

/- Section 3: Exact integral for Ib -/

private lemma line_eq_ray_iff (n : ℕ) (k : Fin (2 * n)) (θ h x s : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) =
      (s : ℂ) * Complex.exp (((k : ℝ) * Real.pi / (n : ℝ) : ℝ) * Complex.I) ↔
    x = s * Real.cos ((k : ℝ) * Real.pi / (n : ℝ) - θ) ∧
    h = s * Real.sin ((k : ℝ) * Real.pi / (n : ℝ) - θ) := by
  have hmul : Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) =
      (s : ℂ) * Complex.exp (((k : ℝ) * Real.pi / (n : ℝ) : ℝ) * Complex.I) ↔
      (x : ℂ) + (h : ℂ) * Complex.I =
      (s : ℂ) * Complex.exp ((((k : ℝ) * Real.pi / (n : ℝ) - θ : ℝ) : ℂ) * Complex.I) := by
    constructor
    · intro H
      have := congr_arg (fun w => Complex.exp (-(θ : ℂ) * Complex.I) * w) H
      rw [← mul_assoc, ← Complex.exp_add] at this
      have h0 : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
      rw [h0, Complex.exp_zero, one_mul] at this
      rw [this]
      rw [show Complex.exp (-(θ : ℂ) * Complex.I) *
          ((s : ℂ) * Complex.exp (((k : ℝ) * Real.pi / (n : ℝ) : ℝ) * Complex.I)) =
          (s : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) *
            Complex.exp (((k : ℝ) * Real.pi / (n : ℝ) : ℝ) * Complex.I)) by ring]
      rw [← Complex.exp_add]
      congr 2
      push_cast
      ring
    · intro H
      rw [H]
      rw [show Complex.exp ((θ : ℂ) * Complex.I) *
          ((s : ℂ) * Complex.exp ((((k : ℝ) * Real.pi / (n : ℝ) - θ : ℝ) : ℂ) * Complex.I)) =
          (s : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
            Complex.exp ((((k : ℝ) * Real.pi / (n : ℝ) - θ : ℝ) : ℂ) * Complex.I)) by ring]
      rw [← Complex.exp_add]
      congr 2
      push_cast
      ring
  rw [hmul, Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add, zero_mul]

private lemma N_Ib_eq_sum {n : ℕ} (hn : 0 < n) (θ : ℝ)
    (hθ : ∀ k : Fin (2 * n), Real.sin ((k : ℝ) * Real.pi / (n : ℝ) - θ) ≠ 0)
    {h : ℝ} (hh : h ≠ 0) :
    let Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
    let R0 : ℝ := (3 : ℝ) ^ (1 / (n : ℝ))
    (({x : ℝ | (X ^ n : ℂ[X]).eval
        (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Ib}).ncard : ℝ) =
      ∑ k : Fin (2 * n),
        (({s : ℝ | s ∈ Ioc 0 R0 ∧ s * Real.sin ((k : ℝ) * Real.pi / (n : ℝ) - θ) = h}).ncard : ℝ) := by
  intro Ib R0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hR0_pos : 0 < R0 := Real.rpow_pos_of_pos (by norm_num) _
  let S : Fin (2 * n) → Set ℝ := fun k =>
    {x : ℝ | ∃ s ∈ Ioc 0 R0,
      Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) =
        (s : ℂ) * Complex.exp (((k : ℝ) * Real.pi / (n : ℝ) : ℝ) * Complex.I)}
  have hunion : {x : ℝ | (X ^ n : ℂ[X]).eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Ib} =
      ⋃ k : Fin (2 * n), S k := by
    ext x
    simp only [Set.mem_ofPred_eq, eval_pow, eval_X, Set.mem_iUnion, S]
    set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
    have hz0 : z ≠ 0 := by
      intro hz
      have hnorm := congr_arg norm hz
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_zero] at hnorm
      have him := congr_arg Complex.im (norm_eq_zero.mp hnorm)
      simp at him
      exact hh him
    constructor
    · intro hzb
      have hzn0 : z ^ n ≠ 0 := pow_ne_zero n hz0
      have hre_ne : (z ^ n).re ≠ 0 := by
        intro hre0
        exact hzn0 (Complex.ext hre0 hzb.1)
      have hzn_eq : z ^ n = ((z ^ n).re : ℂ) := Complex.ext rfl hzb.1
      have hnorm_zn : ‖z ^ n‖ = |(z ^ n).re| := by
        conv_lhs => rw [hzn_eq]
        rw [Complex.norm_real, Real.norm_eq_abs]
      have hs_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hs_le : ‖z‖ ≤ R0 := by
        have h1 : ‖z‖ ^ n ≤ 3 := by
          rw [← norm_pow, hnorm_zn]
          exact hzb.2
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
        rw [← Real.rpow_natCast ‖z‖ n, ← Real.rpow_mul (norm_nonneg z)] at h2
        have hexp : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
        rw [hexp, Real.rpow_one] at h2
        exact h2
      set u : ℂ := z / (‖z‖ : ℂ)
      have hu_pow : u ^ n = 1 ∨ u ^ n = -1 := by
        have hdiv : u ^ n = ((z ^ n).re / |(z ^ n).re| : ℝ) := by
          dsimp [u]
          rw [div_pow, ← Complex.ofReal_pow, ← norm_pow, hnorm_zn, Complex.ofReal_div, ← hzn_eq]
        rw [hdiv]
        rcases lt_or_gt_of_ne hre_ne with hlt | hgt
        · right
          rw [abs_of_neg hlt, div_neg, div_self hre_ne]
          norm_num
        · left
          rw [abs_of_pos hgt, div_self hre_ne]
          norm_num
      obtain ⟨k, hk⟩ := exists_fin_2n_of_pow_eq_pm_one hn hu_pow
      refine ⟨k, ‖z‖, ⟨hs_pos, hs_le⟩, ?_⟩
      have hzc : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      calc z = (‖z‖ : ℂ) * u := by dsimp [u]; field_simp [hzc]
        _ = (‖z‖ : ℂ) * Complex.exp (((k : ℝ) * Real.pi / (n : ℝ) : ℝ) * Complex.I) := by rw [hk]
    · rintro ⟨k, s, hs, hzs⟩
      rw [hzs, mul_pow, ← Complex.exp_nat_mul]
      have hexp : (n : ℂ) * ((((k : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
          ((k : ℕ) : ℂ) * (Real.pi * Complex.I) := by
        push_cast
        field_simp [hnc]
      rw [hexp, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      have hpow_le : s ^ n ≤ 3 := by
        have h1 := Real.rpow_le_rpow hs.1.le hs.2 (by positivity : (0 : ℝ) ≤ (n : ℝ))
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)] at h1
        have hexp1 : (1 / (n : ℝ)) * (n : ℝ) = 1 := by field_simp [hn_pos.ne']
        rw [hexp1, Real.rpow_one, Real.rpow_natCast] at h1
        exact h1
      have hreal : (s : ℂ) ^ n * (-1 : ℂ) ^ (k : ℕ) = ((s ^ n * (-1 : ℝ) ^ (k : ℕ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hreal]
      refine ⟨Complex.ofReal_im _, ?_⟩
      simp only [Complex.ofReal_re, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_pos (pow_pos hs.1 n)]
      exact hpow_le
  rw [hunion]
  have hS_card : ∀ k : Fin (2 * n), (S k).Finite ∧
      (S k).ncard = ({s : ℝ | s ∈ Ioc 0 R0 ∧
        s * Real.sin ((k : ℝ) * Real.pi / (n : ℝ) - θ) = h}).ncard := by
    intro k
    set T := {s : ℝ | s ∈ Ioc 0 R0 ∧ s * Real.sin ((k : ℝ) * Real.pi / (n : ℝ) - θ) = h}
    have hT_fin : T.Finite := by
      refine Set.Subsingleton.finite ?_
      rintro s1 ⟨_, hs1⟩ s2 ⟨_, hs2⟩
      exact mul_right_cancel₀ (hθ k) (hs1.trans hs2.symm)
    have hS_eq : S k = (fun s => s * Real.cos ((k : ℝ) * Real.pi / (n : ℝ) - θ)) '' T := by
      ext x
      simp only [S, T, Set.mem_ofPred_eq, Set.mem_image, line_eq_ray_iff]
      constructor
      · rintro ⟨s, hs, hx, hh'⟩; exact ⟨s, ⟨hs, hh'.symm⟩, hx.symm⟩
      · rintro ⟨s, ⟨hs, hh'⟩, hx⟩; exact ⟨s, hs, hx.symm, hh'.symm⟩
    rw [hS_eq]
    have hinj : Set.InjOn (fun s => s * Real.cos ((k : ℝ) * Real.pi / (n : ℝ) - θ)) T := by
      rintro s1 ⟨_, hs1⟩ s2 ⟨_, hs2⟩ _
      exact mul_right_cancel₀ (hθ k) (hs1.trans hs2.symm)
    exact ⟨hT_fin.image _, hinj.ncard_image⟩
  have hdisj : Pairwise (fun k1 k2 : Fin (2 * n) => Disjoint (S k1) (S k2)) := by
    intro k1 k2 hne
    rw [Set.disjoint_left]
    rintro x ⟨s1, hs1, h1⟩ ⟨s2, hs2, h2⟩
    exact hne (ray_inj hn hs1.1 hs2.1 (h1.symm.trans h2)).1
  have hbiUnion : (⋃ k : Fin (2 * n), S k) = ⋃ k ∈ (Finset.univ : Finset (Fin (2 * n))), S k := by
    simp
  rw [hbiUnion, ncard_biUnion_finset _ _ (fun k1 _ k2 _ hne => hdisj hne) (fun k _ => (hS_card k).1)]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(hS_card k).2]

private lemma ib_integrable_and_integral {n : ℕ} (hn : 0 < n) :
    let Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
    (∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)), Integrable (fun h : ℝ => N (X ^ n) Ib θ h)) ∧
    IntegrableOn (fun θ : ℝ => ∫ h : ℝ, N (X ^ n) Ib θ h) (Set.Ioo (0 : ℝ) Real.pi) ∧
    ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N (X ^ n) Ib θ h =
      4 * (n : ℝ) * (3 : ℝ) ^ (1 / (n : ℝ)) := by
  intro Ib N
  set R0 : ℝ := (3 : ℝ) ^ (1 / (n : ℝ))
  have hR0_pos : 0 < R0 := Real.rpow_pos_of_pos (by norm_num) _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let bad : Set ℝ := ⋃ k : Fin (2 * n),
    {(k : ℝ) * Real.pi / (n : ℝ), (k : ℝ) * Real.pi / (n : ℝ) - Real.pi}
  have hbad_fin : bad.Finite := Set.finite_iUnion fun k => Set.Finite.insert _ (Set.finite_singleton _)
  have hbad_ae : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      θ ∈ Set.Ioo (0 : ℝ) Real.pi ∧ θ ∉ bad := by
    have h1 : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)), θ ∈ Set.Ioo (0 : ℝ) Real.pi :=
      ae_restrict_mem measurableSet_Ioo
    have h2 : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)), θ ∉ bad := by
      rw [ae_iff]
      have hmeas : volume.restrict (Set.Ioo (0 : ℝ) Real.pi) {θ | ¬θ ∉ bad} ≤ volume bad := by
        simp only [not_not]
        exact Measure.restrict_apply_le _ _
      exact le_antisymm (hmeas.trans (hbad_fin.measure_zero volume).le) bot_le
    filter_upwards [h1, h2] with θ hθ1 hθ2 using ⟨hθ1, hθ2⟩
  have hsin_ne : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, θ ∉ bad →
      ∀ k : Fin (2 * n), Real.sin ((k : ℝ) * Real.pi / (n : ℝ) - θ) ≠ 0 := by
    intro θ hθ hnb k hsin
    rw [Real.sin_eq_zero_iff] at hsin
    obtain ⟨m, hm⟩ := hsin
    have hk_lt : (k : ℝ) < 2 * (n : ℝ) := by exact_mod_cast k.isLt
    have hlow : -Real.pi < (k : ℝ) * Real.pi / (n : ℝ) - θ := by
      have : 0 ≤ (k : ℝ) * Real.pi / (n : ℝ) := by positivity
      linarith [hθ.2]
    have hhigh : (k : ℝ) * Real.pi / (n : ℝ) - θ < 2 * Real.pi := by
      have h1 : (k : ℝ) * Real.pi / (n : ℝ) < 2 * Real.pi := by
        rw [div_lt_iff₀ hn_pos]
        nlinarith [Real.pi_pos]
      linarith [hθ.1]
    have hm_gt : (-1 : ℤ) < m := by
      have : (-1 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    have hm_lt : m < 2 := by
      have : (m : ℝ) < 2 := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    apply hnb
    rw [Set.mem_iUnion]
    refine ⟨k, ?_⟩
    have hm01 : m = 0 ∨ m = 1 := by omega
    rcases hm01 with rfl | rfl
    · left; simp at hm; linarith
    · right; simp only [Set.mem_singleton_iff]; simp at hm; linarith
  have hpoint : ∀ θ, (∀ k : Fin (2 * n), Real.sin ((k : ℝ) * Real.pi / (n : ℝ) - θ) ≠ 0) →
      Integrable (fun h : ℝ => N (X ^ n) Ib θ h) ∧
      ∫ h : ℝ, N (X ^ n) Ib θ h =
        ∑ k : Fin (2 * n), R0 * |Real.sin ((k : ℝ) * Real.pi / (n : ℝ) - θ)| := by
    intro θ hθ
    let g : Fin (2 * n) → ℝ → ℝ := fun k h =>
      (({s : ℝ | s ∈ Ioc 0 R0 ∧ s * Real.sin ((k : ℝ) * Real.pi / (n : ℝ) - θ) = h}).ncard : ℝ)
    have hgk : ∀ k : Fin (2 * n), Integrable (g k) ∧
        ∫ h : ℝ, g k h = R0 * |Real.sin ((k : ℝ) * Real.pi / (n : ℝ) - θ)| := by
      intro k
      set c := Real.sin ((k : ℝ) * Real.pi / (n : ℝ) - θ)
      have hcont : ContinuousOn (fun s => s * c) (Icc 0 R0) :=
        (continuous_id.mul continuous_const).continuousOn
      rcases lt_or_gt_of_ne (hθ k) with hc | hc
      · have hanti : StrictAntiOn (fun s => s * c) (Icc 0 R0) := fun s1 _ s2 _ hlt =>
          mul_lt_mul_of_neg_right hlt hc
        have hge : g k = fun h => (Ico (R0 * c) 0).indicator (fun _ => (1 : ℝ)) h := by
          funext h
          simpa [g, c] using ncard_preimage_Ioc_strictAnti hR0_pos.le hcont hanti h
        rw [hge]
        refine ⟨integrable_indicator_Ico_one _ _, ?_⟩
        rw [integral_indicator_Ico_one _ _ (by nlinarith), abs_of_neg hc]
        ring
      · have hmono : StrictMonoOn (fun s => s * c) (Icc 0 R0) := fun s1 _ s2 _ hlt =>
          mul_lt_mul_of_pos_right hlt hc
        have hge : g k = fun h => (Ioc 0 (R0 * c)).indicator (fun _ => (1 : ℝ)) h := by
          funext h
          simpa [g, c] using ncard_preimage_Ioc_strictMono hR0_pos.le hcont hmono h
        rw [hge]
        refine ⟨integrable_indicator_Ioc_one _ _, ?_⟩
        rw [integral_indicator_Ioc_one _ _ (by nlinarith), abs_of_pos hc]
        ring
    have hae_h : (fun h : ℝ => N (X ^ n) Ib θ h) =ᵐ[volume]
        (fun h : ℝ => ∑ k : Fin (2 * n), g k h) := by
      filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({0} : Set ℝ) = 0)] with h hh
      exact N_Ib_eq_sum hn θ hθ hh
    have hsum_int : Integrable (fun h : ℝ => ∑ k : Fin (2 * n), g k h) :=
      MeasureTheory.integrable_finsetSum _ fun k _ => (hgk k).1
    refine ⟨hsum_int.congr hae_h.symm, ?_⟩
    rw [integral_congr_ae hae_h, MeasureTheory.integral_finsetSum _ fun k _ => (hgk k).1]
    exact Finset.sum_congr rfl fun k _ => (hgk k).2
  have h1 : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Integrable (fun h : ℝ => N (X ^ n) Ib θ h) := by
    filter_upwards [hbad_ae] with θ ⟨hθ1, hθ2⟩
    exact (hpoint θ (hsin_ne θ hθ1 hθ2)).1
  let F_ib : ℝ → ℝ := fun θ =>
    ∑ k : Fin (2 * n), R0 * |Real.sin ((k : ℝ) * Real.pi / (n : ℝ) - θ)|
  have hF_cont : Continuous F_ib :=
    continuous_finsetSum _ fun k _ =>
      continuous_const.mul ((Real.continuous_sin.comp (continuous_const.sub continuous_id)).abs)
  have hF_int : IntegrableOn F_ib (Set.Ioo (0 : ℝ) Real.pi) :=
    hF_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hae_θ : (fun θ : ℝ => ∫ h : ℝ, N (X ^ n) Ib θ h) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) Real.pi)]
      F_ib := by
    filter_upwards [hbad_ae] with θ ⟨hθ1, hθ2⟩
    exact (hpoint θ (hsin_ne θ hθ1 hθ2)).2
  refine ⟨h1, hF_int.congr hae_θ.symm, ?_⟩
  rw [integral_congr_ae hae_θ]
  have hint_k : ∀ k : Fin (2 * n),
      IntegrableOn (fun θ : ℝ => R0 * |Real.sin ((k : ℝ) * Real.pi / (n : ℝ) - θ)|)
        (Set.Ioo (0 : ℝ) Real.pi) := fun k =>
    (continuous_const.mul
      ((Real.continuous_sin.comp (continuous_const.sub continuous_id)).abs)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  dsimp [F_ib]
  rw [MeasureTheory.integral_finsetSum _ fun k _ => hint_k k]
  have hterm : ∀ k : Fin (2 * n),
      ∫ θ in Set.Ioo (0 : ℝ) Real.pi, R0 * |Real.sin ((k : ℝ) * Real.pi / (n : ℝ) - θ)| =
        2 * R0 := by
    intro k
    rw [integral_const_mul, integral_abs_sin_sub]
    ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/- Section 4: Branch parametrization and unimodality for Mb '' Ib -/

private def σ {n : ℕ} (k : Fin (2 * n)) : ℝ := if Even (k : ℕ) then 1 else -1

private lemma σ_sq {n : ℕ} (k : Fin (2 * n)) : σ k ^ 2 = 1 := by
  dsimp [σ]; split_ifs <;> norm_num

private lemma σ_abs {n : ℕ} (k : Fin (2 * n)) : |σ k| = 1 := by
  dsimp [σ]; split_ifs <;> norm_num

private lemma neg_one_pow_eq_σ {n : ℕ} (k : Fin (2 * n)) :
    ((-1 : ℂ) ^ (k : ℕ)) = (σ k : ℂ) := by
  dsimp [σ]
  split_ifs with he
  · rw [he.neg_one_pow]; norm_num
  · rw [Nat.not_even_iff_odd] at he
    rw [he.neg_one_pow]; norm_num

private noncomputable def ρ (n : ℕ) (τ r : ℝ) : ℝ :=
  (r / Real.sqrt (1 + τ ^ 2 * r ^ 2)) ^ (1 / (n : ℝ))

private noncomputable def φ (n : ℕ) (τ : ℝ) (k : Fin (2 * n)) (r : ℝ) : ℝ :=
  ((k : ℝ) * Real.pi + σ k * Real.arctan (τ * r)) / (n : ℝ)

private noncomputable def ψ (n : ℕ) (τ : ℝ) (k : Fin (2 * n)) (r : ℝ) : ℝ :=
  ((k : ℝ) * Real.pi + σ k * ((n : ℝ) + 1) * Real.arctan (τ * r)) / (n : ℝ)

private noncomputable def γ (n : ℕ) (τ : ℝ) (k : Fin (2 * n)) (r : ℝ) : ℂ :=
  (ρ n τ r : ℂ) * Complex.exp ((φ n τ k r : ℂ) * Complex.I)

private noncomputable def hbr (n : ℕ) (τ : ℝ) (k : Fin (2 * n)) (θ r : ℝ) : ℝ :=
  ρ n τ r * Real.sin (φ n τ k r - θ)

private lemma ρ_zero {n : ℕ} (hn : 0 < n) (τ : ℝ) : ρ n τ 0 = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  dsimp [ρ]
  rw [zero_div, Real.zero_rpow (by positivity : (1 / (n : ℝ)) ≠ 0)]

private lemma ρ_pos {n : ℕ} (τ : ℝ) {r : ℝ} (hr : 0 < r) : 0 < ρ n τ r := by
  dsimp [ρ]
  exact Real.rpow_pos_of_pos (div_pos hr (Real.sqrt_pos.mpr (by positivity))) _

private lemma ρ_mono {n : ℕ} (hn : 0 < n) (τ : ℝ) : StrictMonoOn (ρ n τ) (Ici 0) := by
  intro r1 hr1 r2 hr2 hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  dsimp [ρ]
  refine Real.rpow_lt_rpow (div_nonneg hr1 (Real.sqrt_nonneg _)) ?_ (by positivity)
  have hd1 : 0 < Real.sqrt (1 + τ ^ 2 * r1 ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hd2 : 0 < Real.sqrt (1 + τ ^ 2 * r2 ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_div_iff₀ hd1 hd2]
  have hsq : (r1 * Real.sqrt (1 + τ ^ 2 * r2 ^ 2)) ^ 2 <
      (r2 * Real.sqrt (1 + τ ^ 2 * r1 ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have : r1 ^ 2 < r2 ^ 2 := by nlinarith [Set.mem_Ici.mp hr1]
    nlinarith
  nlinarith [mul_nonneg (Set.mem_Ici.mp hr1) hd2.le, mul_nonneg (Set.mem_Ici.mp hr2) hd1.le]

private lemma ρ_continuous {n : ℕ} (τ : ℝ) : Continuous (ρ n τ) := by
  unfold ρ
  have h1 : Continuous (fun r : ℝ => r / Real.sqrt (1 + τ ^ 2 * r ^ 2)) :=
    continuous_id.div
      ((continuous_const.add (continuous_const.mul (continuous_pow 2))).sqrt)
      (fun r => (Real.sqrt_pos.mpr (by positivity)).ne')
  exact h1.rpow_const fun _ => Or.inr (by positivity)

private lemma hbr_continuous {n : ℕ} (τ : ℝ) (k : Fin (2 * n)) (θ : ℝ) :
    Continuous (hbr n τ k θ) := by
  unfold hbr φ
  refine (ρ_continuous τ).mul (Real.continuous_sin.comp ?_)
  exact (((continuous_const.add
    (continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_id)))).div_const _).sub
    continuous_const)

private lemma γ_pow_eq_Mb {n : ℕ} (hn : 0 < n) {τ : ℝ} {r : ℝ} (hr : 0 < r)
    (k : Fin (2 * n)) :
    (γ n τ k r) ^ n = (σ k * r : ℂ) / (1 - Complex.I * (τ : ℂ) * (σ k * r : ℂ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hden_pos : 0 < 1 + τ ^ 2 * r ^ 2 := by positivity
  have hsq_pos : 0 < Real.sqrt (1 + τ ^ 2 * r ^ 2) := Real.sqrt_pos.mpr hden_pos
  dsimp [γ]
  rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
  have hρn : ρ n τ r ^ n = r / Real.sqrt (1 + τ ^ 2 * r ^ 2) := by
    dsimp [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hr.le hsq_pos.le)]
    have hexp : (1 / (n : ℝ)) * (n : ℝ) = 1 := by field_simp [hn_pos.ne']
    rw [hexp, Real.rpow_one]
  rw [hρn]
  have hexp : (n : ℂ) * ((φ n τ k r : ℂ) * Complex.I) =
      ((k : ℕ) : ℂ) * (Real.pi * Complex.I) + ((σ k * Real.arctan (τ * r) : ℝ) : ℂ) * Complex.I := by
    dsimp [φ]
    push_cast
    field_simp [hnc]
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I, neg_one_pow_eq_σ]
  have hexp_atan : Complex.exp (((σ k * Real.arctan (τ * r) : ℝ) : ℂ) * Complex.I) =
      ((1 : ℂ) + (σ k : ℂ) * (τ : ℂ) * (r : ℂ) * Complex.I) /
        (Real.sqrt (1 + τ ^ 2 * r ^ 2) : ℂ) := by
    rw [Complex.exp_mul_I]
    have hcos : Real.cos (σ k * Real.arctan (τ * r)) = 1 / Real.sqrt (1 + τ ^ 2 * r ^ 2) := by
      dsimp [σ]
      split_ifs
      · simp [Real.cos_arctan]; ring_nf
      · simp [Real.cos_neg, Real.cos_arctan]; ring_nf
    have hsin : Real.sin (σ k * Real.arctan (τ * r)) =
        σ k * (τ * r) / Real.sqrt (1 + τ ^ 2 * r ^ 2) := by
      dsimp [σ]
      split_ifs
      · simp [Real.sin_arctan]; ring_nf
      · simp [Real.sin_neg, Real.sin_arctan]; ring_nf
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    have hsqc : (Real.sqrt (1 + τ ^ 2 * r ^ 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsq_pos.ne'
    push_cast
    field_simp [hsqc]
  rw [hexp_atan]
  have hden_ne : (1 : ℂ) - Complex.I * (τ : ℂ) * ((σ k : ℂ) * (r : ℂ)) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp at hre
  have hsqc : (Real.sqrt (1 + τ ^ 2 * r ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hsq_pos.ne'
  rw [show ((r / Real.sqrt (1 + τ ^ 2 * r ^ 2) : ℝ) : ℂ) =
      (r : ℂ) / (Real.sqrt (1 + τ ^ 2 * r ^ 2) : ℂ) by push_cast; rfl]
  rw [show (r : ℂ) / (Real.sqrt (1 + τ ^ 2 * r ^ 2) : ℂ) *
      ((σ k : ℂ) * ((1 + (σ k : ℂ) * (τ : ℂ) * (r : ℂ) * Complex.I) /
        (Real.sqrt (1 + τ ^ 2 * r ^ 2) : ℂ))) =
      ((r : ℂ) * (σ k : ℂ) * (1 + (σ k : ℂ) * (τ : ℂ) * (r : ℂ) * Complex.I)) /
      ((Real.sqrt (1 + τ ^ 2 * r ^ 2) : ℂ) * (Real.sqrt (1 + τ ^ 2 * r ^ 2) : ℂ)) by ring]
  rw [div_eq_div_iff (mul_ne_zero hsqc hsqc) hden_ne]
  have hsq2 : (Real.sqrt (1 + τ ^ 2 * r ^ 2) : ℂ) * (Real.sqrt (1 + τ ^ 2 * r ^ 2) : ℂ) =
      ((1 + τ ^ 2 * r ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hden_pos.le]
  have hσ2 : (σ k : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, σ_sq]; norm_num
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [hsq2]
  push_cast
  linear_combination
    (r : ℂ) ^ 3 * (τ : ℂ) ^ 2 * (σ k : ℂ) * hσ2 -
    (r : ℂ) ^ 3 * (τ : ℂ) ^ 2 * (σ k : ℂ) ^ 3 * hI2

private lemma γ_inj {n : ℕ} (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ)
    {k1 k2 : Fin (2 * n)} {r1 r2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (heq : γ n τ k1 r1 = γ n τ k2 r2) : k1 = k2 ∧ r1 = r2 := by
  have hr : r1 = r2 := by
    have hnorm := congr_arg norm heq
    dsimp [γ] at hnorm
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (ρ_pos τ hr1), abs_of_pos (ρ_pos τ hr2)] at hnorm
    exact (ρ_mono hn τ).injOn (Set.mem_Ici.mpr hr1.le) (Set.mem_Ici.mpr hr2.le) hnorm
  subst hr
  have hρc : (ρ n τ r1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ρ_pos τ hr1).ne'
  have hexp := mul_left_cancel₀ hρc heq
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨m, hm⟩ := hexp
  have hm' := congr_arg Complex.im hm
  simp at hm'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hatan_pos : 0 < Real.arctan (τ * r1) := Real.arctan_pos.mpr (mul_pos hτ hr1)
  have hatan_lt : Real.arctan (τ * r1) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hφ_range : ∀ k : Fin (2 * n), 0 < φ n τ k r1 ∧ φ n τ k r1 < 2 * Real.pi := by
    intro k
    dsimp [φ, σ]
    split_ifs with he
    · constructor
      · positivity
      · rw [div_lt_iff₀ hn_pos]
        have hk_le : (k : ℝ) ≤ 2 * (n : ℝ) - 2 := by
          have hklt : (k : ℕ) < 2 * n := k.isLt
          obtain ⟨j, hj⟩ := he
          have : (k : ℕ) + 2 ≤ 2 * n := by omega
          exact_mod_cast (by omega : (k : ℤ) ≤ 2 * (n : ℤ) - 2)
        nlinarith [Real.pi_pos]
    · constructor
      · rw [div_pos_iff_of_pos_right hn_pos]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
          have : 0 < (k : ℕ) := by
            by_contra h0
            have hk0 : (k : ℕ) = 0 := by omega
            exact he ⟨0, by omega⟩
          exact_mod_cast this
        nlinarith [Real.pi_pos]
      · rw [div_lt_iff₀ hn_pos]
        have hk_lt : (k : ℝ) < 2 * (n : ℝ) := by exact_mod_cast k.isLt
        nlinarith [Real.pi_pos]
  have h1 := hφ_range k1
  have h2 := hφ_range k2
  have hm0 : m = 0 := by
    have hgt : (-1 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
    have hlt : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h1' : (-1 : ℤ) < m := by exact_mod_cast hgt
    have h2' : m < 1 := by exact_mod_cast hlt
    omega
  rw [hm0] at hm'
  simp only [Int.cast_zero, zero_mul, add_zero] at hm'
  have hnum : (k1 : ℝ) * Real.pi + σ k1 * Real.arctan (τ * r1) =
      (k2 : ℝ) * Real.pi + σ k2 * Real.arctan (τ * r1) := by
    dsimp [φ] at hm'
    field_simp [hn_pos.ne'] at hm'
    linarith
  have hdiff_abs : |(k1 : ℝ) - (k2 : ℝ)| * Real.pi < Real.pi := by
    have h1' : ((k1 : ℝ) - (k2 : ℝ)) * Real.pi = (σ k2 - σ k1) * Real.arctan (τ * r1) := by linarith
    have habs : |((k1 : ℝ) - (k2 : ℝ)) * Real.pi| = |σ k2 - σ k1| * |Real.arctan (τ * r1)| := by
      rw [h1', abs_mul]
    rw [abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hatan_pos] at habs
    have hσ_le : |σ k2 - σ k1| ≤ 2 := by
      calc |σ k2 - σ k1| ≤ |σ k2| + |σ k1| := abs_sub _ _
        _ = 2 := by rw [σ_abs, σ_abs]; norm_num
    nlinarith [Real.pi_pos]
  have hk_eq : (k1 : ℕ) = (k2 : ℕ) := by
    have hlt1 : |(k1 : ℝ) - (k2 : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have hlt1' : |((k1 : ℕ) : ℤ) - ((k2 : ℕ) : ℤ)| < 1 := by exact_mod_cast hlt1
    rw [abs_lt] at hlt1'
    omega
  exact ⟨Fin.ext hk_eq, rfl⟩

private lemma γ_surj {n : ℕ} (hn : 0 < n) {τ : ℝ} {z : ℂ} (hz0 : z ≠ 0)
    (hz : z ^ n ∈ (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w | w.im = 0 ∧ |w.re| ≤ 3}) :
    ∃ k : Fin (2 * n), ∃ r ∈ Ioc (0 : ℝ) 3, z = γ n τ k r := by
  obtain ⟨w, ⟨hwim, hwre⟩, hzw⟩ := hz
  dsimp only at hzw
  set t : ℝ := w.re
  have hw_eq : w = (t : ℂ) := Complex.ext rfl hwim
  rw [hw_eq] at hzw
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, Complex.ofReal_zero, zero_div] at hzw
    exact pow_ne_zero n hz0 hzw.symm
  set r : ℝ := |t|
  have hr_pos : 0 < r := abs_pos.mpr ht0
  have hr_le : r ≤ 3 := hwre
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
  · have htr : t = -r := by dsimp [r]; rw [abs_of_neg ht_neg]; ring
    let k0 : Fin (2 * n) := ⟨1, by omega⟩
    have hσk0 : σ k0 = -1 := by dsimp [σ, k0]
    have hbase : (γ n τ k0 r) ^ n = z ^ n := by
      rw [γ_pow_eq_Mb hn hr_pos k0, hσk0, ← hzw, htr]
      push_cast
      ring
    have hγ0 : γ n τ k0 r ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (ρ_pos τ hr_pos).ne') (Complex.exp_ne_zero _)
    set u : ℂ := z / γ n τ k0 r
    have hu_pow : u ^ n = 1 := by
      dsimp [u]; rw [div_pow, hbase, div_self (pow_ne_zero n hz0)]
    obtain ⟨m, hm⟩ := exists_fin_2n_of_pow_eq_pm_one hn (Or.inl hu_pow)
    have hm_even : Even (m : ℕ) := by
      have h1 : (Complex.exp (((m : ℝ) * Real.pi / (n : ℝ) : ℝ) * Complex.I)) ^ n = 1 := by
        rw [← hm]; exact hu_pow
      rw [← Complex.exp_nat_mul] at h1
      have hexp : (n : ℂ) * ((((m : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
          ((m : ℕ) : ℂ) * (Real.pi * Complex.I) := by
        push_cast; field_simp [hnc]
      rw [hexp, Complex.exp_nat_mul, Complex.exp_pi_mul_I] at h1
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      rw [hodd.neg_one_pow] at h1
      norm_num at h1
    let k : Fin (2 * n) := ⟨((m : ℕ) + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
    have hk_odd : ¬ Even (k : ℕ) := by
      intro he
      have hdiv := Nat.div_add_mod ((m : ℕ) + 1) (2 * n)
      obtain ⟨j, hj⟩ := hm_even
      obtain ⟨l, hl⟩ := he
      dsimp [k] at hl
      set q := ((m : ℕ) + 1) / (2 * n)
      have h2q : 2 * n * q = 2 * (n * q) := by ring
      omega
    have hσk : σ k = -1 := by dsimp [σ]; rw [if_neg hk_odd]
    refine ⟨k, r, ⟨hr_pos, hr_le⟩, ?_⟩
    have hz_eq : z = γ n τ k0 r * u := by dsimp [u]; field_simp [hγ0]
    rw [hz_eq, hm]
    dsimp [γ]
    rw [mul_assoc, ← Complex.exp_add]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    have hmod_eq : ∃ q : ℕ, (m : ℕ) + 1 = (k : ℕ) + q * (2 * n) := by
      refine ⟨((m : ℕ) + 1) / (2 * n), ?_⟩
      dsimp [k]
      linarith [Nat.div_add_mod ((m : ℕ) + 1) (2 * n)]
    obtain ⟨q, hq⟩ := hmod_eq
    refine ⟨(q : ℤ), ?_⟩
    dsimp [φ, k0]
    rw [hσk0, hσk]
    have hqc : ((m : ℂ) + 1) = (k : ℂ) + (q : ℂ) * (2 * (n : ℂ)) := by exact_mod_cast hq
    have hmc : (m : ℂ) = (k : ℂ) + (q : ℂ) * (2 * (n : ℂ)) - 1 := by linear_combination hqc
    push_cast
    rw [hmc]
    field_simp [hnc]
    ring
  · have htr : t = r := by dsimp [r]; rw [abs_of_pos ht_pos]
    let k0 : Fin (2 * n) := ⟨0, by omega⟩
    have hσk0 : σ k0 = 1 := by dsimp [σ, k0]
    have hbase : (γ n τ k0 r) ^ n = z ^ n := by
      rw [γ_pow_eq_Mb hn hr_pos k0, hσk0, ← hzw, htr]
      push_cast
      ring
    have hγ0 : γ n τ k0 r ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (ρ_pos τ hr_pos).ne') (Complex.exp_ne_zero _)
    set u : ℂ := z / γ n τ k0 r
    have hu_pow : u ^ n = 1 := by
      dsimp [u]; rw [div_pow, hbase, div_self (pow_ne_zero n hz0)]
    obtain ⟨m, hm⟩ := exists_fin_2n_of_pow_eq_pm_one hn (Or.inl hu_pow)
    have hm_even : Even (m : ℕ) := by
      have h1 : (Complex.exp (((m : ℝ) * Real.pi / (n : ℝ) : ℝ) * Complex.I)) ^ n = 1 := by
        rw [← hm]; exact hu_pow
      rw [← Complex.exp_nat_mul] at h1
      have hexp : (n : ℂ) * ((((m : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
          ((m : ℕ) : ℂ) * (Real.pi * Complex.I) := by
        push_cast; field_simp [hnc]
      rw [hexp, Complex.exp_nat_mul, Complex.exp_pi_mul_I] at h1
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      rw [hodd.neg_one_pow] at h1
      norm_num at h1
    have hσm : σ m = 1 := by dsimp [σ]; rw [if_pos hm_even]
    refine ⟨m, r, ⟨hr_pos, hr_le⟩, ?_⟩
    have hz_eq : z = γ n τ k0 r * u := by dsimp [u]; field_simp [hγ0]
    rw [hz_eq, hm]
    dsimp [γ]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    dsimp [φ, k0]
    rw [hσk0, hσm]
    push_cast
    field_simp [hnc]
    ring

private lemma line_eq_γ_iff (n : ℕ) (τ : ℝ) (k : Fin (2 * n)) (θ h x r : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) = γ n τ k r ↔
    x = ρ n τ r * Real.cos (φ n τ k r - θ) ∧ h = hbr n τ k θ r := by
  have hmul : Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) = γ n τ k r ↔
      (x : ℂ) + (h : ℂ) * Complex.I =
      (ρ n τ r : ℂ) * Complex.exp (((φ n τ k r - θ : ℝ) : ℂ) * Complex.I) := by
    dsimp [γ]
    constructor
    · intro H
      have := congr_arg (fun w => Complex.exp (-(θ : ℂ) * Complex.I) * w) H
      rw [← mul_assoc, ← Complex.exp_add] at this
      have h0 : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
      rw [h0, Complex.exp_zero, one_mul] at this
      rw [this]
      rw [show Complex.exp (-(θ : ℂ) * Complex.I) *
          ((ρ n τ r : ℂ) * Complex.exp ((φ n τ k r : ℂ) * Complex.I)) =
          (ρ n τ r : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) *
            Complex.exp ((φ n τ k r : ℂ) * Complex.I)) by ring]
      rw [← Complex.exp_add]
      congr 2; push_cast; ring
    · intro H
      rw [H]
      rw [show Complex.exp ((θ : ℂ) * Complex.I) *
          ((ρ n τ r : ℂ) * Complex.exp (((φ n τ k r - θ : ℝ) : ℂ) * Complex.I)) =
          (ρ n τ r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
            Complex.exp (((φ n τ k r - θ : ℝ) : ℂ) * Complex.I)) by ring]
      rw [← Complex.exp_add]
      congr 2; push_cast; ring
  rw [hmul, Complex.ext_iff]
  simp only [hbr, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add, zero_mul]

private lemma hasDerivAt_hbr {n : ℕ} (hn : 0 < n) (τ : ℝ) (k : Fin (2 * n)) (θ : ℝ)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (hbr n τ k θ)
      (ρ n τ r / ((n : ℝ) * r * Real.sqrt (1 + τ ^ 2 * r ^ 2)) *
        Real.sin (ψ n τ k r - θ)) r := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden_pos : 0 < 1 + τ ^ 2 * r ^ 2 := by positivity
  have hsq_pos : 0 < Real.sqrt (1 + τ ^ 2 * r ^ 2) := Real.sqrt_pos.mpr hden_pos
  have hsq_sq : Real.sqrt (1 + τ ^ 2 * r ^ 2) ^ 2 = 1 + τ ^ 2 * r ^ 2 :=
    Real.sq_sqrt hden_pos.le
  have hbase_pos : 0 < r / Real.sqrt (1 + τ ^ 2 * r ^ 2) := div_pos hr hsq_pos
  have hinner_deriv : HasDerivAt (fun t => 1 + τ ^ 2 * t ^ 2) (2 * τ ^ 2 * r) r := by
    refine (((hasDerivAt_pow 2 r).const_mul (τ ^ 2)).const_add 1).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hsq_deriv : HasDerivAt (fun t => Real.sqrt (1 + τ ^ 2 * t ^ 2))
      (τ ^ 2 * r / Real.sqrt (1 + τ ^ 2 * r ^ 2)) r := by
    refine (hinner_deriv.sqrt hden_pos.ne').congr_deriv ?_
    field_simp [hsq_pos.ne']
  have hq_deriv : HasDerivAt (fun t => t / Real.sqrt (1 + τ ^ 2 * t ^ 2))
      (1 / ((1 + τ ^ 2 * r ^ 2) * Real.sqrt (1 + τ ^ 2 * r ^ 2))) r := by
    refine ((hasDerivAt_id r).div hsq_deriv hsq_pos.ne').congr_deriv ?_
    simp only [id_eq]
    rw [hsq_sq]
    field_simp [hsq_pos.ne', hden_pos.ne']
    nlinarith [hsq_sq]
  have hρ_deriv : HasDerivAt (ρ n τ) (ρ n τ r / ((n : ℝ) * r * (1 + τ ^ 2 * r ^ 2))) r := by
    have h1 : HasDerivAt (ρ n τ)
        (1 / ((1 + τ ^ 2 * r ^ 2) * Real.sqrt (1 + τ ^ 2 * r ^ 2)) *
          (1 / (n : ℝ)) * (r / Real.sqrt (1 + τ ^ 2 * r ^ 2)) ^ (1 / (n : ℝ) - 1)) r :=
      hq_deriv.rpow_const (p := 1 / (n : ℝ)) (Or.inl hbase_pos.ne')
    refine h1.congr_deriv ?_
    have hrpow : (r / Real.sqrt (1 + τ ^ 2 * r ^ 2)) ^ (1 / (n : ℝ) - 1) =
        ρ n τ r / (r / Real.sqrt (1 + τ ^ 2 * r ^ 2)) := by
      dsimp [ρ]
      rw [Real.rpow_sub hbase_pos, Real.rpow_one]
    rw [hrpow]
    field_simp [hn_pos.ne', hr.ne', hden_pos.ne', hsq_pos.ne']
  have hφ_deriv : HasDerivAt (φ n τ k) (σ k * τ / ((n : ℝ) * (1 + τ ^ 2 * r ^ 2))) r := by
    have h1 := (Real.hasDerivAt_arctan (τ * r)).comp r ((hasDerivAt_id r).const_mul τ)
    have h2 : HasDerivAt (φ n τ k)
        (σ k * (1 / (1 + (τ * r) ^ 2) * (τ * 1)) / (n : ℝ)) r :=
      (((h1.const_mul (σ k)).const_add ((k : ℝ) * Real.pi)).div_const (n : ℝ))
    refine h2.congr_deriv ?_
    have hsq' : (τ * r) ^ 2 = τ ^ 2 * r ^ 2 := by ring
    rw [hsq']
    field_simp [hn_pos.ne', hden_pos.ne']
  have hsin_deriv : HasDerivAt (fun t => Real.sin (φ n τ k t - θ))
      (Real.cos (φ n τ k r - θ) * (σ k * τ / ((n : ℝ) * (1 + τ ^ 2 * r ^ 2)))) r := by
    exact (Real.hasDerivAt_sin (φ n τ k r - θ)).comp r (hφ_deriv.sub_const θ)
  have hmul_deriv : HasDerivAt (hbr n τ k θ)
      (ρ n τ r / ((n : ℝ) * r * (1 + τ ^ 2 * r ^ 2)) * Real.sin (φ n τ k r - θ) +
        ρ n τ r * (Real.cos (φ n τ k r - θ) * (σ k * τ / ((n : ℝ) * (1 + τ ^ 2 * r ^ 2))))) r :=
    hρ_deriv.mul hsin_deriv
  refine hmul_deriv.congr_deriv ?_
  have hcos_at : Real.cos (σ k * Real.arctan (τ * r)) = 1 / Real.sqrt (1 + τ ^ 2 * r ^ 2) := by
    dsimp [σ]; split_ifs
    · simp [Real.cos_arctan]; ring_nf
    · simp [Real.cos_neg, Real.cos_arctan]; ring_nf
  have hsin_at : Real.sin (σ k * Real.arctan (τ * r)) =
      σ k * (τ * r) / Real.sqrt (1 + τ ^ 2 * r ^ 2) := by
    dsimp [σ]; split_ifs
    · simp [Real.sin_arctan]; ring_nf
    · simp [Real.sin_neg, Real.sin_arctan]; ring_nf
  have hψ_eq : ψ n τ k r - θ = (φ n τ k r - θ) + σ k * Real.arctan (τ * r) := by
    dsimp [ψ, φ]
    field_simp [hn_pos.ne']
    ring
  rw [hψ_eq, Real.sin_add, hcos_at, hsin_at]
  field_simp [hn_pos.ne', hr.ne', hden_pos.ne', hsq_pos.ne']
  rw [show (1 : ℝ) + r ^ 2 * τ ^ 2 = 1 + τ ^ 2 * r ^ 2 by ring, hsq_sq]
  ring

private lemma branch_unimodal {n : ℕ} (hn : 10 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    (hτ0 : τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2))) (k : Fin (2 * n)) (θ : ℝ) :
    StrictMonoOn (hbr n τ k θ) (Icc 0 3) ∨
    StrictAntiOn (hbr n τ k θ) (Icc 0 3) ∨
    (∃ r0 ∈ Ioo (0 : ℝ) 3,
      StrictMonoOn (hbr n τ k θ) (Icc 0 r0) ∧ StrictAntiOn (hbr n τ k θ) (Icc r0 3)) ∨
    (∃ r0 ∈ Ioo (0 : ℝ) 3,
      StrictAntiOn (hbr n τ k θ) (Icc 0 r0) ∧ StrictMonoOn (hbr n τ k θ) (Icc r0 3)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn28 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hψ_span : ((n : ℝ) + 1) / (n : ℝ) * Real.arctan (3 * τ) < Real.pi / 2 := by
    have hatan : Real.arctan (3 * τ) ≤ 3 * τ := by
      have hderiv : ∀ t ∈ Icc (0 : ℝ) (3 * τ), HasDerivAt (fun x => x - Real.arctan x)
          (1 - 1 / (1 + t ^ 2)) t := fun t _ => (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
      have hmono : MonotoneOn (fun x => x - Real.arctan x) (Icc 0 (3 * τ)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (3 * τ))
        · exact (continuous_id.sub Real.continuous_arctan).continuousOn
        · intro t ht
          rw [interior_Icc] at ht
          exact (hderiv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hderiv t (Ioo_subset_Icc_self ht)).deriv]
          have : 1 / (1 + t ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
          linarith
      have h0 := hmono ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
      simp only [Real.arctan_zero, sub_zero] at h0
      linarith
    have hfrac : ((n : ℝ) + 1) / (n : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hn_pos]; linarith
    have hτ_small : τ ≤ 1 / 128 := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have : (128 : ℝ) ≤ 128 * (n : ℝ) ^ 2 := by nlinarith
      apply hτ0.trans
      split_ifs
      · norm_num
      · exact one_div_le_one_div_of_le (by norm_num) this
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith [Real.arctan_pos.mpr (by positivity : 0 < 3 * τ)]
  have hψ_diff : ∀ r1 ∈ Icc (0 : ℝ) 3, ∀ r2 ∈ Icc (0 : ℝ) 3,
      |ψ n τ k r1 - ψ n τ k r2| < Real.pi / 2 := by
    intro r1 hr1 r2 hr2
    have hdiff : ψ n τ k r1 - ψ n τ k r2 =
        σ k * (((n : ℝ) + 1) / (n : ℝ)) * (Real.arctan (τ * r1) - Real.arctan (τ * r2)) := by
      dsimp [ψ]; ring
    rw [hdiff, abs_mul, abs_mul, σ_abs, one_mul, abs_of_pos (by positivity)]
    have h1 : 0 ≤ Real.arctan (τ * r1) := Real.arctan_nonneg.mpr (mul_nonneg hτ.le hr1.1)
    have h2 : 0 ≤ Real.arctan (τ * r2) := Real.arctan_nonneg.mpr (mul_nonneg hτ.le hr2.1)
    have h1' : Real.arctan (τ * r1) ≤ Real.arctan (3 * τ) :=
      Real.arctan_mono (by nlinarith [hr1.2])
    have h2' : Real.arctan (τ * r2) ≤ Real.arctan (3 * τ) :=
      Real.arctan_mono (by nlinarith [hr2.2])
    have habs : |Real.arctan (τ * r1) - Real.arctan (τ * r2)| ≤ Real.arctan (3 * τ) := by
      rw [abs_le]; constructor <;> linarith
    have hmul := mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ ((n : ℝ) + 1) / (n : ℝ))
    linarith
  have hψ_strict : (σ k = 1 ∧ StrictMono (ψ n τ k)) ∨ (σ k = -1 ∧ StrictAnti (ψ n τ k)) := by
    dsimp [σ]
    split_ifs with he
    · left
      refine ⟨rfl, fun r1 r2 hlt => ?_⟩
      dsimp [ψ, σ]; rw [if_pos he]
      apply div_lt_div_of_pos_right _ hn_pos
      have hat : Real.arctan (τ * r1) < Real.arctan (τ * r2) :=
        Real.arctan_strictMono (mul_lt_mul_of_pos_left hlt hτ)
      nlinarith
    · right
      refine ⟨rfl, fun r1 r2 hlt => ?_⟩
      dsimp [ψ, σ]; rw [if_neg he]
      apply div_lt_div_of_pos_right _ hn_pos
      have hat : Real.arctan (τ * r1) < Real.arctan (τ * r2) :=
        Real.arctan_strictMono (mul_lt_mul_of_pos_left hlt hτ)
      nlinarith
  have hderiv_pos_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      (∀ r ∈ Ioo a b, 0 < Real.sin (ψ n τ k r - θ)) →
      StrictMonoOn (hbr n τ k θ) (Icc a b) := by
    intro a b ha hab hpos
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) (hbr_continuous τ k θ).continuousOn
    intro r hr
    rw [interior_Icc] at hr
    have hr_pos : 0 < r := lt_of_le_of_lt ha hr.1
    rw [(hasDerivAt_hbr (by omega) τ k θ hr_pos).deriv]
    exact mul_pos (div_pos (ρ_pos τ hr_pos) (by positivity)) (hpos r hr)
  have hderiv_neg_anti : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      (∀ r ∈ Ioo a b, Real.sin (ψ n τ k r - θ) < 0) →
      StrictAntiOn (hbr n τ k θ) (Icc a b) := by
    intro a b ha hab hneg
    apply strictAntiOn_of_deriv_neg (convex_Icc a b) (hbr_continuous τ k θ).continuousOn
    intro r hr
    rw [interior_Icc] at hr
    have hr_pos : 0 < r := lt_of_le_of_lt ha hr.1
    rw [(hasDerivAt_hbr (by omega) τ k θ hr_pos).deriv]
    exact mul_neg_of_pos_of_neg (div_pos (ρ_pos τ hr_pos) (by positivity)) (hneg r hr)
  by_cases hzero : ∃ r0 ∈ Ioo (0 : ℝ) 3, Real.sin (ψ n τ k r0 - θ) = 0
  · obtain ⟨r0, hr0, hsin0⟩ := hzero
    rw [Real.sin_eq_zero_iff] at hsin0
    obtain ⟨m, hm⟩ := hsin0
    have hsign : ∀ r ∈ Icc (0 : ℝ) 3,
        Real.sin (ψ n τ k r - θ) = ((-1 : ℝ) ^ m) * Real.sin (ψ n τ k r - ψ n τ k r0) := by
      intro r _
      have heq : ψ n τ k r - θ = (ψ n τ k r - ψ n τ k r0) + (m : ℝ) * Real.pi := by linarith
      rw [heq, Real.sin_add_int_mul_pi]
    have hsin_sign : ∀ r ∈ Icc (0 : ℝ) 3,
        (ψ n τ k r0 < ψ n τ k r → 0 < Real.sin (ψ n τ k r - ψ n τ k r0)) ∧
        (ψ n τ k r < ψ n τ k r0 → Real.sin (ψ n τ k r - ψ n τ k r0) < 0) := by
      intro r hr
      have hd := hψ_diff r hr r0 (Ioo_subset_Icc_self hr0)
      rw [abs_lt] at hd
      constructor
      · intro hlt
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
      · intro hlt
        have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -(ψ n τ k r - ψ n τ k r0))
          (by linarith [Real.pi_pos])
        rw [Real.sin_neg] at hpos
        linarith
    have hpm : ((-1 : ℝ) ^ m) = 1 ∨ ((-1 : ℝ) ^ m) = -1 := by
      rcases Int.even_or_odd m with he | ho
      · left; exact he.neg_one_zpow
      · right; exact ho.neg_one_zpow
    rcases hψ_strict with ⟨_, hmono_ψ⟩ | ⟨_, hanti_ψ⟩
    · rcases hpm with h1 | h1
      · right; right; right
        refine ⟨r0, hr0, hderiv_neg_anti le_rfl hr0.1.le ?_, hderiv_pos_mono hr0.1.le hr0.2.le ?_⟩
        · intro r hr
          rw [hsign r ⟨hr.1.le, hr.2.le.trans hr0.2.le⟩, h1, one_mul]
          exact (hsin_sign r ⟨hr.1.le, hr.2.le.trans hr0.2.le⟩).2 (hmono_ψ hr.2)
        · intro r hr
          rw [hsign r ⟨hr0.1.le.trans hr.1.le, hr.2.le⟩, h1, one_mul]
          exact (hsin_sign r ⟨hr0.1.le.trans hr.1.le, hr.2.le⟩).1 (hmono_ψ hr.1)
      · right; right; left
        refine ⟨r0, hr0, hderiv_pos_mono le_rfl hr0.1.le ?_, hderiv_neg_anti hr0.1.le hr0.2.le ?_⟩
        · intro r hr
          rw [hsign r ⟨hr.1.le, hr.2.le.trans hr0.2.le⟩, h1]
          have := (hsin_sign r ⟨hr.1.le, hr.2.le.trans hr0.2.le⟩).2 (hmono_ψ hr.2)
          linarith
        · intro r hr
          rw [hsign r ⟨hr0.1.le.trans hr.1.le, hr.2.le⟩, h1]
          have := (hsin_sign r ⟨hr0.1.le.trans hr.1.le, hr.2.le⟩).1 (hmono_ψ hr.1)
          linarith
    · rcases hpm with h1 | h1
      · right; right; left
        refine ⟨r0, hr0, hderiv_pos_mono le_rfl hr0.1.le ?_, hderiv_neg_anti hr0.1.le hr0.2.le ?_⟩
        · intro r hr
          rw [hsign r ⟨hr.1.le, hr.2.le.trans hr0.2.le⟩, h1, one_mul]
          exact (hsin_sign r ⟨hr.1.le, hr.2.le.trans hr0.2.le⟩).1 (hanti_ψ hr.2)
        · intro r hr
          rw [hsign r ⟨hr0.1.le.trans hr.1.le, hr.2.le⟩, h1, one_mul]
          exact (hsin_sign r ⟨hr0.1.le.trans hr.1.le, hr.2.le⟩).2 (hanti_ψ hr.1)
      · right; right; right
        refine ⟨r0, hr0, hderiv_neg_anti le_rfl hr0.1.le ?_, hderiv_pos_mono hr0.1.le hr0.2.le ?_⟩
        · intro r hr
          rw [hsign r ⟨hr.1.le, hr.2.le.trans hr0.2.le⟩, h1]
          have := (hsin_sign r ⟨hr.1.le, hr.2.le.trans hr0.2.le⟩).1 (hanti_ψ hr.2)
          linarith
        · intro r hr
          rw [hsign r ⟨hr0.1.le.trans hr.1.le, hr.2.le⟩, h1]
          have := (hsin_sign r ⟨hr0.1.le.trans hr.1.le, hr.2.le⟩).2 (hanti_ψ hr.1)
          linarith
  · push Not at hzero
    have hcont_g : Continuous (fun r => Real.sin (ψ n τ k r - θ)) :=
      Real.continuous_sin.comp
        ((((continuous_const.add
          (continuous_const.mul (Real.continuous_arctan.comp
            (continuous_const.mul continuous_id)))).div_const _).sub continuous_const))
    have h1ne := hzero 1 (by norm_num)
    rcases lt_or_gt_of_ne h1ne with hneg1 | hpos1
    · right; left
      refine hderiv_neg_anti le_rfl (by norm_num) fun r hr => ?_
      by_contra hge
      push Not at hge
      have hpos : 0 < Real.sin (ψ n τ k r - θ) := lt_of_le_of_ne hge (hzero r hr).symm
      rcases lt_or_gt_of_ne (show r ≠ 1 by rintro rfl; linarith) with hlt | hgt
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo' hlt.le hcont_g.continuousOn ⟨hneg1, hpos⟩
        exact hzero c ⟨hr.1.trans hc.1, hc.2.trans (by norm_num)⟩ hc0
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo hgt.le hcont_g.continuousOn ⟨hneg1, hpos⟩
        exact hzero c ⟨(by norm_num : (0 : ℝ) < 1).trans hc.1, hc.2.trans hr.2⟩ hc0
    · left
      refine hderiv_pos_mono le_rfl (by norm_num) fun r hr => ?_
      by_contra hle
      push Not at hle
      have hneg : Real.sin (ψ n τ k r - θ) < 0 := lt_of_le_of_ne hle (hzero r hr)
      rcases lt_or_gt_of_ne (show r ≠ 1 by rintro rfl; linarith) with hlt | hgt
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo hlt.le hcont_g.continuousOn ⟨hneg, hpos1⟩
        exact hzero c ⟨hr.1.trans hc.1, hc.2.trans (by norm_num)⟩ hc0
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo' hgt.le hcont_g.continuousOn ⟨hneg, hpos1⟩
        exact hzero c ⟨(by norm_num : (0 : ℝ) < 1).trans hc.1, hc.2.trans hr.2⟩ hc0

/- Section 5: Branch integral formula, continuity, and lower bound -/

private noncomputable def branchM (n : ℕ) (τ : ℝ) (k : Fin (2 * n)) (θ : ℝ) : ℝ :=
  2 * (sSup (hbr n τ k θ '' Icc 0 3) - sInf (hbr n τ k θ '' Icc 0 3)) - |hbr n τ k θ 3|

private lemma branchM_continuous {n : ℕ} (hn : 0 < n) (τ : ℝ) (k : Fin (2 * n)) :
    Continuous (branchM n τ k) := by
  set L : ℝ := ρ n τ 3
  have hL_nonneg : 0 ≤ L := (ρ_pos τ (by norm_num : (0 : ℝ) < 3)).le
  have hρ_le : ∀ r ∈ Icc (0 : ℝ) 3, ρ n τ r ≤ L := fun r hr =>
    (ρ_mono hn τ).monotoneOn (Set.mem_Ici.mpr hr.1) (Set.mem_Ici.mpr (by norm_num)) hr.2
  have hlip : ∀ θ1 θ2 r, r ∈ Icc (0 : ℝ) 3 →
      |hbr n τ k θ1 r - hbr n τ k θ2 r| ≤ L * |θ1 - θ2| := by
    intro θ1 θ2 r hr
    dsimp [hbr]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by
      rcases eq_or_lt_of_le hr.1 with rfl | hpos
      · rw [ρ_zero hn]
      · exact (ρ_pos τ hpos).le)]
    have hsin : |Real.sin (φ n τ k r - θ1) - Real.sin (φ n τ k r - θ2)| ≤ |θ1 - θ2| := by
      have h := Real.abs_sin_sub_sin_le (φ n τ k r - θ1) (φ n τ k r - θ2)
      have hsub : (φ n τ k r - θ1) - (φ n τ k r - θ2) = -(θ1 - θ2) := by ring
      rw [hsub, abs_neg] at h
      exact h
    exact mul_le_mul (hρ_le r hr) hsin (abs_nonneg _) hL_nonneg
  have hne : (Icc (0 : ℝ) 3).Nonempty := ⟨0, by norm_num⟩
  have hbdd_above : ∀ θ, BddAbove (hbr n τ k θ '' Icc 0 3) := fun θ =>
    (isCompact_Icc.image (hbr_continuous τ k θ)).bddAbove
  have hbdd_below : ∀ θ, BddBelow (hbr n τ k θ '' Icc 0 3) := fun θ =>
    (isCompact_Icc.image (hbr_continuous τ k θ)).bddBelow
  have hsup_cont : Continuous (fun θ => sSup (hbr n τ k θ '' Icc 0 3)) := by
    rw [Metric.continuous_iff]
    intro θ ε hε
    refine ⟨ε / (L + 1), by positivity, fun θ' hθ' => ?_⟩
    rw [Real.dist_eq] at hθ' ⊢
    have h1 : sSup (hbr n τ k θ' '' Icc 0 3) ≤ sSup (hbr n τ k θ '' Icc 0 3) + L * |θ' - θ| := by
      apply csSup_le (hne.image _)
      rintro _ ⟨r, hr, rfl⟩
      have hle1 : hbr n τ k θ r ≤ sSup (hbr n τ k θ '' Icc 0 3) :=
        le_csSup (hbdd_above θ) ⟨r, hr, rfl⟩
      have hle2 := (abs_le.mp (hlip θ' θ r hr)).2
      linarith
    have h2 : sSup (hbr n τ k θ '' Icc 0 3) ≤ sSup (hbr n τ k θ' '' Icc 0 3) + L * |θ' - θ| := by
      apply csSup_le (hne.image _)
      rintro _ ⟨r, hr, rfl⟩
      have hle1 : hbr n τ k θ' r ≤ sSup (hbr n τ k θ' '' Icc 0 3) :=
        le_csSup (hbdd_above θ') ⟨r, hr, rfl⟩
      have hle2 := (abs_le.mp (hlip θ' θ r hr)).1
      linarith
    rw [abs_lt]
    have hLlt : L * |θ' - θ| < ε := by
      calc L * |θ' - θ| ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hθ'.le hL_nonneg
        _ < (L + 1) * (ε / (L + 1)) := by nlinarith [div_pos hε (by linarith : 0 < L + 1)]
        _ = ε := by field_simp [(by linarith : L + 1 ≠ 0)]
    constructor <;> linarith
  have hinf_cont : Continuous (fun θ => sInf (hbr n τ k θ '' Icc 0 3)) := by
    rw [Metric.continuous_iff]
    intro θ ε hε
    refine ⟨ε / (L + 1), by positivity, fun θ' hθ' => ?_⟩
    rw [Real.dist_eq] at hθ' ⊢
    have h1 : sInf (hbr n τ k θ '' Icc 0 3) - L * |θ' - θ| ≤ sInf (hbr n τ k θ' '' Icc 0 3) := by
      apply le_csInf (hne.image _)
      rintro _ ⟨r, hr, rfl⟩
      have hle1 : sInf (hbr n τ k θ '' Icc 0 3) ≤ hbr n τ k θ r :=
        csInf_le (hbdd_below θ) ⟨r, hr, rfl⟩
      have hle2 := (abs_le.mp (hlip θ' θ r hr)).1
      linarith
    have h2 : sInf (hbr n τ k θ' '' Icc 0 3) - L * |θ' - θ| ≤ sInf (hbr n τ k θ '' Icc 0 3) := by
      apply le_csInf (hne.image _)
      rintro _ ⟨r, hr, rfl⟩
      have hle1 : sInf (hbr n τ k θ' '' Icc 0 3) ≤ hbr n τ k θ' r :=
        csInf_le (hbdd_below θ') ⟨r, hr, rfl⟩
      have hle2 := (abs_le.mp (hlip θ' θ r hr)).2
      linarith
    rw [abs_lt]
    have hLlt : L * |θ' - θ| < ε := by
      calc L * |θ' - θ| ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hθ'.le hL_nonneg
        _ < (L + 1) * (ε / (L + 1)) := by nlinarith [div_pos hε (by linarith : 0 < L + 1)]
        _ = ε := by field_simp [(by linarith : L + 1 ≠ 0)]
    constructor <;> linarith
  have hend_cont : Continuous (fun θ => |hbr n τ k θ 3|) := by
    dsimp [hbr]
    exact (continuous_const.mul (Real.continuous_sin.comp (continuous_const.sub continuous_id))).abs
  exact (continuous_const.mul (hsup_cont.sub hinf_cont)).sub hend_cont

private lemma branch_count_integrable_and_integral {n : ℕ} (hn : 10 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    (hτ0 : τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2))) (k : Fin (2 * n)) (θ : ℝ) :
    (∀ h : ℝ, ({r : ℝ | r ∈ Ioc 0 3 ∧ hbr n τ k θ r = h}).Finite) ∧
    Integrable (fun h : ℝ => (({r : ℝ | r ∈ Ioc 0 3 ∧ hbr n τ k θ r = h}).ncard : ℝ)) ∧
    ∫ h : ℝ, (({r : ℝ | r ∈ Ioc 0 3 ∧ hbr n τ k θ r = h}).ncard : ℝ) = branchM n τ k θ ∧
    |hbr n τ k θ 3| ≤ branchM n τ k θ := by
  have hn_pos : 0 < n := by omega
  set f : ℝ → ℝ := hbr n τ k θ
  have hf0 : f 0 = 0 := by dsimp [f, hbr]; rw [ρ_zero hn_pos, zero_mul]
  have hcont : ContinuousOn f (Icc 0 3) := (hbr_continuous τ k θ).continuousOn
  have hne : (Icc (0 : ℝ) 3).Nonempty := ⟨0, by norm_num⟩
  rcases branch_unimodal hn hτ hτ0 k θ with hmono | hanti | ⟨r0, hr0, hup, hdn⟩ | ⟨r0, hr0, hdn, hup⟩
  · have h03 : 0 < f 3 := by rw [← hf0]; exact hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    have hsup : sSup (f '' Icc 0 3) = f 3 := by
      apply le_antisymm
      · apply csSup_le (hne.image _)
        rintro _ ⟨r, hr, rfl⟩
        exact hmono.monotoneOn hr ⟨by norm_num, le_rfl⟩ hr.2
      · exact le_csSup (isCompact_Icc.image (hbr_continuous τ k θ)).bddAbove ⟨3, by norm_num, rfl⟩
    have hinf : sInf (f '' Icc 0 3) = 0 := by
      apply le_antisymm
      · exact csInf_le (isCompact_Icc.image (hbr_continuous τ k θ)).bddBelow ⟨0, by norm_num, hf0⟩
      · apply le_csInf (hne.image _)
        rintro _ ⟨r, hr, rfl⟩
        rw [← hf0]; exact hmono.monotoneOn ⟨le_rfl, by norm_num⟩ hr hr.1
    have hM : branchM n τ k θ = f 3 := by
      dsimp [branchM]; rw [hsup, hinf, abs_of_pos h03]; ring
    have heq : (fun h : ℝ => (({r : ℝ | r ∈ Ioc 0 3 ∧ f r = h}).ncard : ℝ)) =
        fun h => (Ioc 0 (f 3)).indicator (fun _ => (1 : ℝ)) h := by
      funext h; simpa [hf0] using ncard_preimage_Ioc_strictMono (by norm_num) hcont hmono h
    refine ⟨ncard_preimage_Ioc_finite_strictMono hmono, ?_, ?_, ?_⟩
    · rw [heq]; exact integrable_indicator_Ioc_one _ _
    · rw [heq, integral_indicator_Ioc_one _ _ h03.le, hM]; ring
    · rw [hM, abs_of_pos h03]
  · have h30 : f 3 < 0 := by rw [← hf0]; exact hanti ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    have hsup : sSup (f '' Icc 0 3) = 0 := by
      apply le_antisymm
      · apply csSup_le (hne.image _)
        rintro _ ⟨r, hr, rfl⟩
        rw [← hf0]; exact hanti.antitoneOn ⟨le_rfl, by norm_num⟩ hr hr.1
      · exact le_csSup (isCompact_Icc.image (hbr_continuous τ k θ)).bddAbove ⟨0, by norm_num, hf0⟩
    have hinf : sInf (f '' Icc 0 3) = f 3 := by
      apply le_antisymm
      · exact csInf_le (isCompact_Icc.image (hbr_continuous τ k θ)).bddBelow ⟨3, by norm_num, rfl⟩
      · apply le_csInf (hne.image _)
        rintro _ ⟨r, hr, rfl⟩
        exact hanti.antitoneOn hr ⟨by norm_num, le_rfl⟩ hr.2
    have hM : branchM n τ k θ = -f 3 := by
      dsimp [branchM]; rw [hsup, hinf, abs_of_neg h30]; ring
    have heq : (fun h : ℝ => (({r : ℝ | r ∈ Ioc 0 3 ∧ f r = h}).ncard : ℝ)) =
        fun h => (Ico (f 3) 0).indicator (fun _ => (1 : ℝ)) h := by
      funext h; simpa [hf0] using ncard_preimage_Ioc_strictAnti (by norm_num) hcont hanti h
    refine ⟨ncard_preimage_Ioc_finite_strictAnti hanti, ?_, ?_, ?_⟩
    · rw [heq]; exact integrable_indicator_Ico_one _ _
    · rw [heq, integral_indicator_Ico_one _ _ h30.le, hM]; ring
    · rw [hM, abs_of_neg h30]
  · have hr0_pos : 0 < f r0 := by
      rw [← hf0]; exact hup ⟨le_rfl, hr0.1.le⟩ ⟨hr0.1.le, le_rfl⟩ hr0.1
    have h3_lt : f 3 < f r0 :=
      hdn ⟨le_rfl, hr0.2.le⟩ ⟨hr0.2.le, le_rfl⟩ hr0.2
    have hsup : sSup (f '' Icc 0 3) = f r0 := by
      apply le_antisymm
      · apply csSup_le (hne.image _)
        rintro _ ⟨r, hr, rfl⟩
        rcases le_total r r0 with hle | hge
        · exact hup.monotoneOn ⟨hr.1, hle⟩ ⟨hr0.1.le, le_rfl⟩ hle
        · exact hdn.antitoneOn ⟨le_rfl, hr0.2.le⟩ ⟨hge, hr.2⟩ hge
      · exact le_csSup (isCompact_Icc.image (hbr_continuous τ k θ)).bddAbove
          ⟨r0, Ioo_subset_Icc_self hr0, rfl⟩
    have hinf : sInf (f '' Icc 0 3) = min 0 (f 3) := by
      apply le_antisymm
      · rw [le_min_iff]
        refine ⟨?_, ?_⟩
        · exact csInf_le (isCompact_Icc.image (hbr_continuous τ k θ)).bddBelow ⟨0, by norm_num, hf0⟩
        · exact csInf_le (isCompact_Icc.image (hbr_continuous τ k θ)).bddBelow ⟨3, by norm_num, rfl⟩
      · apply le_csInf (hne.image _)
        rintro _ ⟨r, hr, rfl⟩
        rcases le_total r r0 with hle | hge
        · exact (min_le_left _ _).trans (by rw [← hf0]; exact hup.monotoneOn ⟨le_rfl, hr0.1.le⟩ ⟨hr.1, hle⟩ hr.1)
        · exact (min_le_right _ _).trans (hdn.antitoneOn ⟨hge, hr.2⟩ ⟨hr0.2.le, le_rfl⟩ hr.2)
    have hM : branchM n τ k θ = 2 * f r0 - f 3 := by
      dsimp [branchM]; rw [hsup, hinf]
      rcases le_or_gt 0 (f 3) with h3 | h3
      · rw [min_eq_left h3, abs_of_nonneg h3]; ring
      · rw [min_eq_right h3.le, abs_of_neg h3]; ring
    have hsplit : ∀ h : ℝ,
        {r : ℝ | r ∈ Ioc 0 3 ∧ f r = h} =
        {r : ℝ | r ∈ Ioc 0 r0 ∧ f r = h} ∪ {r : ℝ | r ∈ Ioc r0 3 ∧ f r = h} := by
      intro h; ext r
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hfr⟩
        rcases le_or_gt r r0 with hle | hgt
        · left; exact ⟨⟨h1, hle⟩, hfr⟩
        · right; exact ⟨⟨hgt, h2⟩, hfr⟩
      · rintro (⟨⟨h1, h2⟩, hfr⟩ | ⟨⟨h1, h2⟩, hfr⟩)
        · exact ⟨⟨h1, h2.trans hr0.2.le⟩, hfr⟩
        · exact ⟨⟨hr0.1.trans h1, h2⟩, hfr⟩
    have hfin : ∀ h : ℝ, ({r : ℝ | r ∈ Ioc 0 3 ∧ f r = h}).Finite := fun h => by
      rw [hsplit h]
      exact (ncard_preimage_Ioc_finite_strictMono hup h).union
        (ncard_preimage_Ioc_finite_strictAnti hdn h)
    have heq : (fun h : ℝ => (({r : ℝ | r ∈ Ioc 0 3 ∧ f r = h}).ncard : ℝ)) =
        fun h => (Ioc 0 (f r0)).indicator (fun _ => (1 : ℝ)) h +
          (Ico (f 3) (f r0)).indicator (fun _ => (1 : ℝ)) h := by
      funext h
      rw [hsplit h, Set.ncard_union_eq
        (Set.disjoint_left.mpr fun r hr1 hr2 => not_lt_of_ge hr1.1.2 hr2.1.1)
        (ncard_preimage_Ioc_finite_strictMono hup h)
        (ncard_preimage_Ioc_finite_strictAnti hdn h)]
      push_cast
      rw [ncard_preimage_Ioc_strictMono hr0.1.le (hcont.mono (Icc_subset_Icc_right hr0.2.le)) hup h,
        ncard_preimage_Ioc_strictAnti hr0.2.le (hcont.mono (Icc_subset_Icc_left hr0.1.le)) hdn h, hf0]
    refine ⟨hfin, ?_, ?_, ?_⟩
    · rw [heq]
      exact (integrable_indicator_Ioc_one _ _).add (integrable_indicator_Ico_one _ _)
    · rw [heq, integral_add (integrable_indicator_Ioc_one _ _) (integrable_indicator_Ico_one _ _),
        integral_indicator_Ioc_one _ _ hr0_pos.le, integral_indicator_Ico_one _ _ h3_lt.le, hM]
      ring
    · rw [hM]
      rcases le_or_gt 0 (f 3) with h3 | h3
      · rw [abs_of_nonneg h3]; linarith
      · rw [abs_of_neg h3]; linarith
  · have hr0_neg : f r0 < 0 := by
      rw [← hf0]; exact hdn ⟨le_rfl, hr0.1.le⟩ ⟨hr0.1.le, le_rfl⟩ hr0.1
    have h3_gt : f r0 < f 3 :=
      hup ⟨le_rfl, hr0.2.le⟩ ⟨hr0.2.le, le_rfl⟩ hr0.2
    have hsup : sSup (f '' Icc 0 3) = max 0 (f 3) := by
      apply le_antisymm
      · apply csSup_le (hne.image _)
        rintro _ ⟨r, hr, rfl⟩
        rcases le_total r r0 with hle | hge
        · have hle0 : f r ≤ 0 := by
            rw [← hf0]; exact hdn.antitoneOn ⟨le_rfl, hr0.1.le⟩ ⟨hr.1, hle⟩ hr.1
          exact hle0.trans (le_max_left _ _)
        · exact (hup.monotoneOn ⟨hge, hr.2⟩ ⟨hr0.2.le, le_rfl⟩ hr.2).trans (le_max_right _ _)
      · rw [max_le_iff]
        refine ⟨?_, ?_⟩
        · exact le_csSup (isCompact_Icc.image (hbr_continuous τ k θ)).bddAbove ⟨0, by norm_num, hf0⟩
        · exact le_csSup (isCompact_Icc.image (hbr_continuous τ k θ)).bddAbove ⟨3, by norm_num, rfl⟩
    have hinf : sInf (f '' Icc 0 3) = f r0 := by
      apply le_antisymm
      · exact csInf_le (isCompact_Icc.image (hbr_continuous τ k θ)).bddBelow
          ⟨r0, Ioo_subset_Icc_self hr0, rfl⟩
      · apply le_csInf (hne.image _)
        rintro _ ⟨r, hr, rfl⟩
        rcases le_total r r0 with hle | hge
        · exact hdn.antitoneOn ⟨hr.1, hle⟩ ⟨hr0.1.le, le_rfl⟩ hle
        · exact hup.monotoneOn ⟨le_rfl, hr0.2.le⟩ ⟨hge, hr.2⟩ hge
    have hM : branchM n τ k θ = f 3 - 2 * f r0 := by
      dsimp [branchM]; rw [hsup, hinf]
      rcases le_or_gt 0 (f 3) with h3 | h3
      · rw [max_eq_right h3, abs_of_nonneg h3]; ring
      · rw [max_eq_left h3.le, abs_of_neg h3]; ring
    have hsplit : ∀ h : ℝ,
        {r : ℝ | r ∈ Ioc 0 3 ∧ f r = h} =
        {r : ℝ | r ∈ Ioc 0 r0 ∧ f r = h} ∪ {r : ℝ | r ∈ Ioc r0 3 ∧ f r = h} := by
      intro h; ext r
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hfr⟩
        rcases le_or_gt r r0 with hle | hgt
        · left; exact ⟨⟨h1, hle⟩, hfr⟩
        · right; exact ⟨⟨hgt, h2⟩, hfr⟩
      · rintro (⟨⟨h1, h2⟩, hfr⟩ | ⟨⟨h1, h2⟩, hfr⟩)
        · exact ⟨⟨h1, h2.trans hr0.2.le⟩, hfr⟩
        · exact ⟨⟨hr0.1.trans h1, h2⟩, hfr⟩
    have hfin : ∀ h : ℝ, ({r : ℝ | r ∈ Ioc 0 3 ∧ f r = h}).Finite := fun h => by
      rw [hsplit h]
      exact (ncard_preimage_Ioc_finite_strictAnti hdn h).union
        (ncard_preimage_Ioc_finite_strictMono hup h)
    have heq : (fun h : ℝ => (({r : ℝ | r ∈ Ioc 0 3 ∧ f r = h}).ncard : ℝ)) =
        fun h => (Ico (f r0) 0).indicator (fun _ => (1 : ℝ)) h +
          (Ioc (f r0) (f 3)).indicator (fun _ => (1 : ℝ)) h := by
      funext h
      rw [hsplit h, Set.ncard_union_eq
        (Set.disjoint_left.mpr fun r hr1 hr2 => not_lt_of_ge hr1.1.2 hr2.1.1)
        (ncard_preimage_Ioc_finite_strictAnti hdn h)
        (ncard_preimage_Ioc_finite_strictMono hup h)]
      push_cast
      rw [ncard_preimage_Ioc_strictAnti hr0.1.le (hcont.mono (Icc_subset_Icc_right hr0.2.le)) hdn h,
        ncard_preimage_Ioc_strictMono hr0.2.le (hcont.mono (Icc_subset_Icc_left hr0.1.le)) hup h, hf0]
    refine ⟨hfin, ?_, ?_, ?_⟩
    · rw [heq]
      exact (integrable_indicator_Ico_one _ _).add (integrable_indicator_Ioc_one _ _)
    · rw [heq, integral_add (integrable_indicator_Ico_one _ _) (integrable_indicator_Ioc_one _ _),
        integral_indicator_Ico_one _ _ hr0_neg.le, integral_indicator_Ioc_one _ _ h3_gt.le, hM]
      ring
    · rw [hM]
      rcases le_or_gt 0 (f 3) with h3 | h3
      · rw [abs_of_nonneg h3]; linarith
      · rw [abs_of_neg h3]; linarith

private lemma N_Mb_eq_sum {n : ℕ} (hn : 10 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    (hτ0 : τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2))) (θ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    let Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    (({x : ℝ | (X ^ n : ℂ[X]).eval
        (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Mb '' Ib}).ncard : ℝ) =
      ∑ k : Fin (2 * n), (({r : ℝ | r ∈ Ioc 0 3 ∧ hbr n τ k θ r = h}).ncard : ℝ) := by
  intro Ib Mb
  have hn_pos : 0 < n := by omega
  let S : Fin (2 * n) → Set ℝ := fun k =>
    {x : ℝ | ∃ r ∈ Ioc (0 : ℝ) 3,
      Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) = γ n τ k r}
  have hunion : {x : ℝ | (X ^ n : ℂ[X]).eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Mb '' Ib} =
      ⋃ k : Fin (2 * n), S k := by
    ext x
    simp only [Set.mem_ofPred_eq, eval_pow, eval_X, Set.mem_iUnion, S]
    set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
    have hz0 : z ≠ 0 := by
      intro hz
      have hnorm := congr_arg norm hz
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_zero] at hnorm
      have him := congr_arg Complex.im (norm_eq_zero.mp hnorm)
      simp at him
      exact hh him
    constructor
    · intro hzm
      exact γ_surj hn_pos hz0 hzm
    · rintro ⟨k, r, hr, hzr⟩
      rw [hzr, γ_pow_eq_Mb hn_pos hr.1 k]
      refine ⟨(σ k * r : ℂ), ?_, rfl⟩
      refine ⟨by simp, ?_⟩
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        abs_mul, σ_abs, one_mul, abs_of_pos hr.1]
      exact hr.2
  rw [hunion]
  have hS_card : ∀ k : Fin (2 * n), (S k).Finite ∧
      (S k).ncard = ({r : ℝ | r ∈ Ioc 0 3 ∧ hbr n τ k θ r = h}).ncard := by
    intro k
    set T := {r : ℝ | r ∈ Ioc (0 : ℝ) 3 ∧ hbr n τ k θ r = h}
    have hT_fin : T.Finite := (branch_count_integrable_and_integral hn hτ hτ0 k θ).1 h
    have hS_eq : S k = (fun r => ρ n τ r * Real.cos (φ n τ k r - θ)) '' T := by
      ext x
      simp only [S, T, Set.mem_ofPred_eq, Set.mem_image, line_eq_γ_iff]
      constructor
      · rintro ⟨r, hr, hx, hh'⟩; exact ⟨r, ⟨hr, hh'.symm⟩, hx.symm⟩
      · rintro ⟨r, ⟨hr, hh'⟩, hx⟩; exact ⟨r, hr, hx.symm, hh'.symm⟩
    rw [hS_eq]
    have hinj : Set.InjOn (fun r => ρ n τ r * Real.cos (φ n τ k r - θ)) T := by
      rintro r1 ⟨hr1, hh1⟩ r2 ⟨hr2, hh2⟩ hcos
      dsimp only at hcos
      have h1 : Complex.exp ((θ : ℂ) * Complex.I) *
          (((ρ n τ r1 * Real.cos (φ n τ k r1 - θ) : ℝ) : ℂ) + (h : ℂ) * Complex.I) =
          γ n τ k r1 := (line_eq_γ_iff n τ k θ h _ r1).mpr ⟨rfl, hh1.symm⟩
      have h2 : Complex.exp ((θ : ℂ) * Complex.I) *
          (((ρ n τ r2 * Real.cos (φ n τ k r2 - θ) : ℝ) : ℂ) + (h : ℂ) * Complex.I) =
          γ n τ k r2 := (line_eq_γ_iff n τ k θ h _ r2).mpr ⟨rfl, hh2.symm⟩
      rw [hcos] at h1
      exact (γ_inj hn_pos hτ hr1.1 hr2.1 (h1.symm.trans h2)).2
    exact ⟨hT_fin.image _, hinj.ncard_image⟩
  have hdisj : Pairwise (fun k1 k2 : Fin (2 * n) => Disjoint (S k1) (S k2)) := by
    intro k1 k2 hne
    rw [Set.disjoint_left]
    rintro x ⟨r1, hr1, h1⟩ ⟨r2, hr2, h2⟩
    exact hne (γ_inj hn_pos hτ hr1.1 hr2.1 (h1.symm.trans h2)).1
  have hbiUnion : (⋃ k : Fin (2 * n), S k) = ⋃ k ∈ (Finset.univ : Finset (Fin (2 * n))), S k := by
    simp
  rw [hbiUnion, ncard_biUnion_finset _ _ (fun k1 _ k2 _ hne => hdisj hne) (fun k _ => (hS_card k).1)]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(hS_card k).2]

private lemma mb_integrable_and_lower_bound {n : ℕ} (hn : 10 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    (hτ0 : τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2))) :
    let Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
    (∀ θ : ℝ, Integrable (fun h : ℝ => N (X ^ n) (Mb '' Ib) θ h)) ∧
    IntegrableOn (fun θ : ℝ => ∫ h : ℝ, N (X ^ n) (Mb '' Ib) θ h) (Set.Ioo (0 : ℝ) Real.pi) ∧
    4 * (n : ℝ) * ρ n τ 3 ≤ ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N (X ^ n) (Mb '' Ib) θ h := by
  intro Ib Mb N
  have hn_pos : 0 < n := by omega
  have hθ_all : ∀ θ : ℝ, Integrable (fun h : ℝ => N (X ^ n) (Mb '' Ib) θ h) ∧
      ∫ h : ℝ, N (X ^ n) (Mb '' Ib) θ h = ∑ k : Fin (2 * n), branchM n τ k θ := by
    intro θ
    have hae_h : (fun h : ℝ => N (X ^ n) (Mb '' Ib) θ h) =ᵐ[volume]
        (fun h : ℝ => ∑ k : Fin (2 * n),
          (({r : ℝ | r ∈ Ioc 0 3 ∧ hbr n τ k θ r = h}).ncard : ℝ)) := by
      filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({0} : Set ℝ) = 0)] with h hh
      exact N_Mb_eq_sum hn hτ hτ0 θ hh
    have hsum_int : Integrable (fun h : ℝ => ∑ k : Fin (2 * n),
        (({r : ℝ | r ∈ Ioc 0 3 ∧ hbr n τ k θ r = h}).ncard : ℝ)) :=
      MeasureTheory.integrable_finsetSum _ fun k _ => (branch_count_integrable_and_integral hn hτ hτ0 k θ).2.1
    refine ⟨hsum_int.congr hae_h.symm, ?_⟩
    rw [integral_congr_ae hae_h, MeasureTheory.integral_finsetSum _ fun k _ =>
      (branch_count_integrable_and_integral hn hτ hτ0 k θ).2.1]
    exact Finset.sum_congr rfl fun k _ => (branch_count_integrable_and_integral hn hτ hτ0 k θ).2.2.1
  have hfun_eq : (fun θ : ℝ => ∫ h : ℝ, N (X ^ n) (Mb '' Ib) θ h) =
      fun θ : ℝ => ∑ k : Fin (2 * n), branchM n τ k θ :=
    funext fun θ => (hθ_all θ).2
  have hM_int : ∀ k : Fin (2 * n), IntegrableOn (branchM n τ k) (Set.Ioo (0 : ℝ) Real.pi) :=
    fun k => (branchM_continuous hn_pos τ k).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine ⟨fun θ => (hθ_all θ).1, ?_, ?_⟩
  · rw [hfun_eq]
    exact MeasureTheory.integrable_finsetSum _ fun k _ => hM_int k
  · rw [hfun_eq, MeasureTheory.integral_finsetSum _ fun k _ => hM_int k]
    have hterm_ge : ∀ k : Fin (2 * n),
        2 * ρ n τ 3 ≤ ∫ θ in Set.Ioo (0 : ℝ) Real.pi, branchM n τ k θ := by
      intro k
      have hlow_cont : Continuous (fun θ => |hbr n τ k θ 3|) := by
        dsimp [hbr]
        exact (continuous_const.mul (Real.continuous_sin.comp (continuous_const.sub continuous_id))).abs
      have hlow_int : IntegrableOn (fun θ => |hbr n τ k θ 3|) (Set.Ioo (0 : ℝ) Real.pi) :=
        hlow_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hle : ∫ θ in Set.Ioo (0 : ℝ) Real.pi, |hbr n τ k θ 3| ≤
          ∫ θ in Set.Ioo (0 : ℝ) Real.pi, branchM n τ k θ :=
        MeasureTheory.integral_mono hlow_int (hM_int k) fun θ =>
          (branch_count_integrable_and_integral hn hτ hτ0 k θ).2.2.2
      have hlow_eq : ∫ θ in Set.Ioo (0 : ℝ) Real.pi, |hbr n τ k θ 3| = 2 * ρ n τ 3 := by
        have hpt : (fun θ => |hbr n τ k θ 3|) =
            fun θ => ρ n τ 3 * |Real.sin (φ n τ k 3 - θ)| := by
          funext θ
          dsimp [hbr]
          rw [abs_mul, abs_of_pos (ρ_pos τ (by norm_num : (0 : ℝ) < 3))]
        rw [hpt, integral_const_mul, integral_abs_sin_sub]
        ring
      linarith
    have hsum_ge : ∑ _k : Fin (2 * n), (2 * ρ n τ 3) ≤
        ∑ k : Fin (2 * n), ∫ θ in Set.Ioo (0 : ℝ) Real.pi, branchM n τ k θ :=
      Finset.sum_le_sum fun k _ => hterm_ge k
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_ge
    push_cast at hsum_ge
    linarith

theorem main_H2 :
    ∀ n : ℕ, 10 ≤ n → n ≤ 15 → ∀ τ : ℝ,
      0 < τ → τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2)) →
      let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
        (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
      let D : (ℝ → ℝ → ℝ) → ℝ := fun g =>
        (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h
      let Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
      let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
      (∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
        Integrable (fun h : ℝ => N (X ^ n) Ib θ h - N (X ^ n) (Mb '' Ib) θ h)) ∧
      IntegrableOn (fun θ : ℝ => ∫ h : ℝ, (N (X ^ n) Ib θ h - N (X ^ n) (Mb '' Ib) θ h))
        (Set.Ioo (0 : ℝ) Real.pi) ∧
      D (fun θ h => N (X ^ n) Ib θ h - N (X ^ n) (Mb '' Ib) θ h) ≤ 12 * τ ^ 2 := by
  intro n hn hn15 τ hτ hτ0
  dsimp only
  let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
    (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
  let Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
  let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
  obtain ⟨hib_ae, hib_out, hib_val⟩ := ib_integrable_and_integral (by omega : 0 < n)
  obtain ⟨hmb_all, hmb_out, hmb_ge⟩ := mb_integrable_and_lower_bound hn hτ hτ0
  have hdiff_ae : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Integrable (fun h : ℝ => N (X ^ n) Ib θ h - N (X ^ n) (Mb '' Ib) θ h) := by
    filter_upwards [hib_ae] with θ hθ
    exact hθ.sub (hmb_all θ)
  have hinner_eq : (fun θ : ℝ => ∫ h : ℝ, (N (X ^ n) Ib θ h - N (X ^ n) (Mb '' Ib) θ h)) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) Real.pi)]
      (fun θ : ℝ => (∫ h : ℝ, N (X ^ n) Ib θ h) - (∫ h : ℝ, N (X ^ n) (Mb '' Ib) θ h)) := by
    filter_upwards [hib_ae] with θ hθ
    exact integral_sub hθ (hmb_all θ)
  have hdiff_out : IntegrableOn
      (fun θ : ℝ => ∫ h : ℝ, (N (X ^ n) Ib θ h - N (X ^ n) (Mb '' Ib) θ h))
      (Set.Ioo (0 : ℝ) Real.pi) :=
    (hib_out.sub hmb_out).congr hinner_eq.symm
  refine ⟨hdiff_ae, hdiff_out, ?_⟩
  rw [integral_congr_ae hinner_eq, integral_sub hib_out hmb_out, hib_val]
  have hbound := rpow_bound_12 hn hτ
  dsimp [ρ] at hmb_ge
  linarith

end Erdos114PowerMapH2


theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 :=
  Erdos114PowerMapH2.main_H2
