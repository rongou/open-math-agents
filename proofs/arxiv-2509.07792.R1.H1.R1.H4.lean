import OMAReductions.R_arxiv_2509_07792_R1_H1_R1

namespace OMA.P_arxiv_2509_07792_R1_H1_R1_H4

open Complex Filter Topology MeasureTheory Set

noncomputable def zrem (u : ℝ) : ℂ := (((⌊u⌋₊ : ℕ) : ℝ) - u : ℝ)

noncomputable def zremI : ℝ → ℂ := Set.indicator (Ioi 1) zrem

theorem zrem_bound {u : ℝ} (hu : 0 ≤ u) : ‖zrem u‖ ≤ 1 := by
  have h1 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu
  have h2 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  rw [zrem, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem zrem_measurable : Measurable zrem := by
  have h : Measurable fun u : ℝ => (((⌊u⌋₊ : ℕ) : ℝ)) :=
    (measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp Nat.measurable_floor
  exact Complex.measurable_ofReal.comp (h.sub measurable_id)

theorem zrem_integrableOn {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => zrem t * (t : ℂ) ^ (-(s + 1))) (Ioi a) := by
  have hre : (-(s + 1)).re < -1 := by simp; linarith
  refine Integrable.bdd_mul (c := 1) (integrableOn_Ioi_cpow_of_lt hre ha)
    zrem_measurable.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
  exact zrem_bound (le_of_lt (lt_trans ha ht))

theorem zeta_eq_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' 1 zero_le_one hs ?_]
  · congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp
  · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    simp

theorem split_integrand (s : ℂ) {t : ℝ} (ht : 0 < t) :
    ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      (t : ℂ) ^ (-s) + zrem t * (t : ℂ) ^ (-(s + 1)) := by
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have e : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-(s + 1)) * t := by
    rw [show -s = -(s + 1) + 1 by ring, cpow_add _ _ ht', cpow_one]
  rw [e, zrem]
  push_cast
  ring

theorem integral_split {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      1 / (s - 1) + ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(s + 1)) := by
  have hs0 : 0 < s.re := by linarith
  have hre : (-s).re < -1 := by simp; linarith
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => split_integrand s (lt_trans one_pos ht)),
    integral_add (integrableOn_Ioi_cpow_of_lt hre one_pos) (zrem_integrableOn hs0 one_pos),
    integral_Ioi_cpow_of_lt hre one_pos]
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have : s.re = 1 := by
      have := congrArg Complex.re h
      simpa [sub_eq_zero] using this
    linarith
  have hs1' : -s + 1 ≠ 0 := by
    intro h
    apply hs1
    linear_combination -h
  congr 1
  rw [ofReal_one, one_cpow]
  field_simp
  ring

theorem mellin_zremI (s : ℂ) :
    mellin zremI (-s) = ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(s + 1)) := by
  rw [mellin]
  have e : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • zremI t =
      Set.indicator (Ioi 1) (fun t : ℝ => zrem t * (t : ℂ) ^ (-(s + 1))) t := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · rw [zremI, Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul,
        show -s - 1 = -(s + 1) by ring, mul_comm]
    · rw [zremI, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right zero_le_one]

theorem zremI_bound (t : ℝ) : ‖zremI t‖ ≤ 1 := by
  by_cases ht : t ∈ Ioi (1 : ℝ)
  · rw [zremI, Set.indicator_of_mem ht]
    exact zrem_bound (le_of_lt (lt_trans one_pos ht))
  · rw [zremI, Set.indicator_of_notMem ht, norm_zero]
    exact zero_le_one

theorem mellin_zremI_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z => mellin zremI (-z)) s := by
  have hmeas : Measurable zremI := zrem_measurable.indicator measurableSet_Ioi
  have hloc : LocallyIntegrableOn zremI (Ioi 0) := by
    rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro K _ hK
    exact IntegrableOn.of_bound hK.measure_lt_top hmeas.aestronglyMeasurable 1
      (Eventually.of_forall fun t => zremI_bound t)
  have h1 : zremI =O[atTop] fun x : ℝ => x ^ (-(0 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
    rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact zremI_bound t
  have h2 : zremI =O[nhdsWithin 0 (Ioi 0)] fun x : ℝ => x ^ (-((-s).re - 1)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [zremI, Set.indicator_of_notMem (fun h => by
      have := ht.2
      have h' : (1 : ℝ) < t := h
      linarith), norm_zero]
    positivity
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s) hloc h1 (by simp; linarith) h2
    (by simp)
  exact hd.comp s differentiableAt_id.neg

theorem zeta_eq_on {s : ℂ} (hs : 0 < s.re) (hs' : 0 < s.im) :
    riemannZeta s = s * (1 / (s - 1) + ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(s + 1))) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hne1 : ∀ z ∈ U, z ≠ 1 := by
    intro z hz h
    have := hz.2
    rw [h] at this
    simp at this
  set F : ℂ → ℂ := fun z => z * (1 / (z - 1) + mellin zremI (-z)) with hF
  have hLd : DifferentiableOn ℂ riemannZeta U := fun z hz =>
    (differentiableAt_riemannZeta (hne1 z hz)).differentiableWithinAt
  have hFd : DifferentiableOn ℂ F U := by
    intro z hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (hne1 z hz)
    refine DifferentiableAt.differentiableWithinAt ?_
    refine differentiableAt_id.mul (DifferentiableAt.add ?_ (mellin_zremI_differentiableAt hz.1))
    exact (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _)) hz1
  have hz0 : (2 + I : ℂ) ∈ U := by
    refine ⟨?_, ?_⟩ <;> simp
  have hev : riemannZeta =ᶠ[nhds (2 + I)] F := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 + I : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp
    filter_upwards [hopen.mem_nhds hmem] with z hz
    rw [hF]
    simp only
    rw [zeta_eq_integral hz, integral_split hz, mellin_zremI]
  have heq := (hLd.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
    (hFd.analyticOnNhd hUo) hUc hz0 hev
  have := heq ⟨hs, hs'⟩
  rw [this, hF]
  simp only
  rw [mellin_zremI]

theorem norm_integral_zrem_le {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(s + 1))‖ ≤ 1 / s.re := by
  have hre : (-(s + 1)).re < -1 := by simp; linarith
  have hval : (-(s + 1)).re + 1 = -s.re := by simp
  calc _ ≤ ∫ t in Ioi (1 : ℝ), t ^ (-(s + 1)).re := by
        refine norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt hre one_pos) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
        rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0]
        have h1 := zrem_bound ht0.le
        have hp : 0 ≤ t ^ (-(s + 1)).re := Real.rpow_nonneg ht0.le _
        calc ‖zrem t‖ * t ^ (-(s + 1)).re ≤ 1 * t ^ (-(s + 1)).re := by gcongr
          _ = _ := one_mul _
    _ = 1 / s.re := by
        rw [integral_Ioi_rpow_of_lt hre one_pos, Real.one_rpow, hval]
        field_simp

theorem norm_zeta_le {s : ℂ} (hs : 0 < s.re) (hs' : 1 ≤ s.im) :
    ‖riemannZeta s‖ ≤ ‖s‖ * (1 + 1 / s.re) := by
  rw [zeta_eq_on hs (by linarith), norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_integral_zrem_le hs))
  have him : (s - 1).im = s.im := by simp
  have h1 : 1 ≤ ‖s - 1‖ :=
    calc (1 : ℝ) ≤ s.im := hs'
      _ = |(s - 1).im| := by rw [him, abs_of_pos (by linarith)]
      _ ≤ ‖s - 1‖ := abs_im_le_norm _
  rw [norm_div, norm_one, div_le_one (by linarith)]
  exact h1

theorem norm_zeta_le' {s : ℂ} (hs : 0 < s.re) (hs' : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ ‖s‖ * (1 + 1 / s.re) := by
  rcases le_abs'.mp hs' with h | h
  · have h2 := norm_zeta_le (s := (starRingEnd ℂ) s) (by simpa using hs) (by simp; linarith)
    have e : riemannZeta s = (starRingEnd ℂ) (riemannZeta ((starRingEnd ℂ) s)) := by
      rw [← riemannZeta_conj, Complex.conj_conj]
    rw [e, norm_conj]
    simpa using h2
  · exact norm_zeta_le hs h

theorem sign_const {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ioo a b, f x ≠ 0) :
    (∀ x ∈ Icc a b, 0 ≤ f x) ∨ (∀ x ∈ Icc a b, f x ≤ 0) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, hx, hfx⟩, ⟨y, hy, hfy⟩⟩ := hcon
  rcases lt_or_gt_of_ne (show x ≠ y by rintro rfl; linarith) with hxy | hxy
  · obtain ⟨z, hz, hz0⟩ :=
      intermediate_value_Ioo hxy.le (hf.mono (Icc_subset_Icc hx.1 hy.2)) ⟨hfx, hfy⟩
    exact h z ⟨by linarith [hx.1, hz.1], by linarith [hy.2, hz.2]⟩ hz0
  · obtain ⟨z, hz, hz0⟩ :=
      intermediate_value_Ioo' hxy.le (hf.mono (Icc_subset_Icc hy.1 hx.2)) ⟨hfx, hfy⟩
    exact h z ⟨by linarith [hy.1, hz.1], by linarith [hx.2, hz.2]⟩ hz0

theorem seg {φ φ' : ℝ → ℂ} (hd : ∀ x, HasDerivAt φ (φ' x) x)
    (hc : Continuous fun x => φ' x / φ x) (hne : ∀ x, φ x ≠ 0) {a b : ℝ} (hab : a ≤ b)
    (hsign : (∀ x ∈ Icc a b, 0 ≤ (φ x).re) ∨ (∀ x ∈ Icc a b, (φ x).re ≤ 0)) :
    |∫ x in a..b, (φ' x / φ x).im| ≤ Real.pi := by
  obtain ⟨u, hu, hpos⟩ : ∃ u : ℂ, u ≠ 0 ∧ ∀ x ∈ Icc a b, 0 ≤ (u * φ x).re := by
    rcases hsign with h | h
    · exact ⟨1, one_ne_zero, fun x hx => by simpa using h x hx⟩
    · exact ⟨-1, by norm_num, fun x hx => by simpa using h x hx⟩
  have hslit : ∀ x ∈ Icc a b, u * φ x ∈ slitPlane := by
    intro x hx
    rw [mem_slitPlane_iff]
    rcases (hpos x hx).lt_or_eq with h | h
    · exact Or.inl h
    · right
      intro him
      have h0 : u * φ x = 0 := Complex.ext (by rw [zero_re]; exact h.symm) (by rw [zero_im]; exact him)
      exact mul_ne_zero hu (hne x) h0
  have hder : ∀ x ∈ uIcc a b, HasDerivAt (fun t => Complex.log (u * φ t)) (φ' x / φ x) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have := ((hd x).const_mul u).clog_real (hslit x hx)
    rwa [mul_div_mul_left _ _ hu] at this
  have hint : IntervalIntegrable (fun x => φ' x / φ x) volume a b := hc.intervalIntegrable a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  have hre : (fun x => (φ' x / φ x).im) = fun x => imCLM (φ' x / φ x) := by
    funext x
    rw [imCLM_apply]
  rw [hre, ContinuousLinearMap.intervalIntegral_comp_comm imCLM hint, hftc, imCLM_apply,
    sub_im, log_im, log_im]
  have h1 := abs_arg_le_pi_div_two_iff.mpr (hpos b ⟨hab, le_rfl⟩)
  have h2 := abs_arg_le_pi_div_two_iff.mpr (hpos a ⟨le_rfl, hab⟩)
  calc |arg (u * φ b) - arg (u * φ a)| ≤ |arg (u * φ b)| + |arg (u * φ a)| := abs_sub _ _
    _ ≤ Real.pi / 2 + Real.pi / 2 := add_le_add h1 h2
    _ = Real.pi := by ring

theorem card_split (S : Finset ℝ) {a b c : ℝ} (hac : a < c) (hcb : c < b) (hc : c ∈ S) :
    (S.filter (fun x => a < x ∧ x < c)).card + (S.filter (fun x => c < x ∧ x < b)).card + 1 ≤
      (S.filter (fun x => a < x ∧ x < b)).card := by
  have hdisj : Disjoint (S.filter (fun x => a < x ∧ x < c)) (S.filter (fun x => c < x ∧ x < b)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    linarith [hx1.2.2, hx2.2.1]
  have hsub : S.filter (fun x => a < x ∧ x < c) ∪ S.filter (fun x => c < x ∧ x < b) ⊆
      (S.filter (fun x => a < x ∧ x < b)).erase c := by
    intro x hx
    rw [Finset.mem_union] at hx
    rw [Finset.mem_erase, Finset.mem_filter]
    rcases hx with hx | hx
    · rw [Finset.mem_filter] at hx
      exact ⟨by linarith [hx.2.2], hx.1, hx.2.1, by linarith [hx.2.2]⟩
    · rw [Finset.mem_filter] at hx
      exact ⟨by linarith [hx.2.1], hx.1, by linarith [hx.2.1], hx.2.2⟩
  have hcmem : c ∈ S.filter (fun x => a < x ∧ x < b) := Finset.mem_filter.mpr ⟨hc, hac, hcb⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hcmem] at h1
  have h2 := Finset.card_pos.mpr ⟨c, hcmem⟩
  omega

theorem count {φ φ' : ℝ → ℂ} (hd : ∀ x, HasDerivAt φ (φ' x) x)
    (hc : Continuous fun x => φ' x / φ x) (hne : ∀ x, φ x ≠ 0) (S : Finset ℝ) :
    ∀ n : ℕ, ∀ a b : ℝ, a ≤ b → (∀ x ∈ Ioo a b, (φ x).re = 0 → x ∈ S) →
      (S.filter (fun x => a < x ∧ x < b)).card = n →
      |∫ x in a..b, (φ' x / φ x).im| ≤ Real.pi * (n + 1) := by
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hint : ∀ p q : ℝ, IntervalIntegrable (fun x => (φ' x / φ x).im) volume p q := fun p q =>
    (Complex.continuous_im.comp hc).intervalIntegrable p q
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hab hS hn
  by_cases hz : ∃ c ∈ Ioo a b, (φ c).re = 0
  · obtain ⟨c, hc', hc0⟩ := hz
    have hcS := hS c hc' hc0
    have hcard := card_split S hc'.1 hc'.2 hcS
    rw [hn] at hcard
    have h1 := ih _ (by omega) a c hc'.1.le
      (fun x hx hx0 => hS x ⟨hx.1, hx.2.trans hc'.2⟩ hx0) rfl
    have h2 := ih _ (by omega) c b hc'.2.le
      (fun x hx hx0 => hS x ⟨hc'.1.trans hx.1, hx.2⟩ hx0) rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint a c) (hint c b)]
    have hcard' : ((S.filter (fun x => a < x ∧ x < c)).card : ℝ) +
        (S.filter (fun x => c < x ∧ x < b)).card + 1 ≤ n := by exact_mod_cast hcard
    have hpi := Real.pi_pos
    calc _ ≤ |∫ x in a..c, (φ' x / φ x).im| + |∫ x in c..b, (φ' x / φ x).im| := abs_add_le _ _
      _ ≤ Real.pi * ((S.filter (fun x => a < x ∧ x < c)).card + 1) +
          Real.pi * ((S.filter (fun x => c < x ∧ x < b)).card + 1) := add_le_add h1 h2
      _ ≤ Real.pi * (n + 1) := by nlinarith
  · push Not at hz
    have hsign := sign_const (f := fun x => (φ x).re)
      ((Complex.continuous_re.comp hφc).continuousOn) hz
    have hpi := Real.pi_pos
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    calc _ ≤ Real.pi := seg hd hc hne hab hsign
      _ ≤ Real.pi * (n + 1) := by nlinarith

theorem hasSum_inv_sq_shift_two :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
  have h := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
  have e1 : (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ 2) = fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2 := by
    funext n
    push_cast
    ring
  have e2 : (∑ i ∈ Finset.range 2, 1 / (i : ℝ) ^ 2) = 1 := by norm_num [Finset.sum_range_succ]
  rw [e2, e1] at h
  exact h

theorem norm_zeta_sub_one_le (t : ℝ) :
    ‖riemannZeta (2 + t * I) - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
  have hs : 1 < (2 + t * I : ℂ).re := by simp
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (2 + t * I)) := by
    have := (Complex.summable_one_div_nat_cpow (p := 2 + t * I)).mpr hs
    exact (summable_nat_add_iff 1).mpr this |>.congr fun n => by push_cast; rfl
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, one_cpow, div_one, add_sub_cancel_left]
  have hb : ∀ n : ℕ, ‖1 / ((((n + 1 : ℕ) : ℂ)) + 1) ^ (2 + t * I)‖ ≤ 1 / ((n : ℝ) + 2) ^ 2 := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hcast : (((n + 1 : ℕ) : ℂ)) + 1 = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, norm_div, norm_one, norm_cpow_eq_rpow_re_of_pos hpos]
    simp
  exact tsum_of_norm_bounded hasSum_inv_sq_shift_two hb

theorem zeta_re_ge (t : ℝ) : 1 / 3 ≤ (riemannZeta (2 + t * I)).re := by
  have h := norm_zeta_sub_one_le t
  have h2 := abs_re_le_norm (riemannZeta (2 + t * I) - 1)
  rw [sub_re, one_re] at h2
  have h3 := neg_abs_le ((riemannZeta (2 + t * I)).re - 1)
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  nlinarith

noncomputable def gfun (T : ℝ) (z : ℂ) : ℂ :=
  (riemannZeta (z + T * I) + riemannZeta (z - T * I)) / 2

theorem gfun_ofReal (T x : ℝ) : gfun T x = ((riemannZeta (x + T * I)).re : ℂ) := by
  have e : (x : ℂ) - T * I = (starRingEnd ℂ) ((x : ℂ) + T * I) := by
    simp [sub_eq_add_neg]
  rw [gfun, e, riemannZeta_conj, add_conj]
  push_cast
  ring

theorem gfun_differentiableOn {T : ℝ} (hT : 2 ≤ T) :
    DifferentiableOn ℂ (gfun T) (Metric.ball 2 2) := by
  intro z hz
  have hz' : ‖z - 2‖ < 2 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
  have him : |z.im| < 2 := by
    have h := abs_im_le_norm (z - 2)
    have e : (z - 2).im = z.im := by simp
    rw [e] at h
    linarith
  have him' := abs_lt.mp him
  have h1 : z + T * I ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have h2 : z - T * I ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  apply DifferentiableAt.differentiableWithinAt
  exact (((differentiableAt_riemannZeta h1).comp z (differentiableAt_id.add_const _)).add
    ((differentiableAt_riemannZeta h2).comp z (differentiableAt_id.sub_const _))).div_const 2

theorem gfun_bound {T : ℝ} (hT : 20 ≤ T) :
    ∀ z ∈ Metric.sphere (2 : ℂ) |(7 / 4 : ℝ)|, ‖gfun T z‖ ≤ 5 * (T + 4) := by
  have hT0 : 0 < T := by linarith
  intro z hz
  rw [Metric.mem_sphere, dist_eq_norm, abs_of_pos (by norm_num)] at hz
  have hre := abs_re_le_norm (z - 2)
  have him := abs_im_le_norm (z - 2)
  have e1 : (z - 2).re = z.re - 2 := by simp
  have e2 : (z - 2).im = z.im := by simp
  rw [hz, e1] at hre
  rw [hz, e2] at him
  have hre' := abs_le.mp hre
  have him' := abs_le.mp him
  have hzn : ‖z‖ ≤ 15 / 4 := by
    calc ‖z‖ = ‖(z - 2) + 2‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ = 15 / 4 := by rw [hz]; norm_num
  have hTI : ‖(T : ℂ) * I‖ = T := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hT0.le]
  have hzr : 1 / 4 ≤ z.re := by linarith
  have hinv : 1 / z.re ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hinv0 : 0 ≤ 1 / z.re := by
    have : 0 < z.re := by linarith
    positivity
  have b1 : ‖riemannZeta (z + T * I)‖ ≤ 5 * (T + 4) := by
    have er : (z + T * I).re = z.re := by simp
    have ei : (z + T * I).im = z.im + T := by simp
    have h := norm_zeta_le' (s := z + T * I) (by rw [er]; linarith)
      (by rw [ei, abs_of_pos (by linarith)]; linarith)
    have hn : ‖z + T * I‖ ≤ 15 / 4 + T := (norm_add_le _ _).trans (by rw [hTI]; linarith)
    rw [er] at h
    calc _ ≤ ‖z + T * I‖ * (1 + 1 / z.re) := h
      _ ≤ (15 / 4 + T) * (1 + 4) := by gcongr
      _ ≤ 5 * (T + 4) := by linarith
  have b2 : ‖riemannZeta (z - T * I)‖ ≤ 5 * (T + 4) := by
    have er : (z - T * I).re = z.re := by simp
    have ei : (z - T * I).im = z.im - T := by simp
    have h := norm_zeta_le' (s := z - T * I) (by rw [er]; linarith)
      (by rw [ei, abs_of_neg (by linarith)]; linarith)
    have hn : ‖z - T * I‖ ≤ 15 / 4 + T := (norm_sub_le _ _).trans (by rw [hTI]; linarith)
    rw [er] at h
    calc _ ≤ ‖z - T * I‖ * (1 + 1 / z.re) := h
      _ ≤ (15 / 4 + T) * (1 + 4) := by gcongr
      _ ≤ 5 * (T + 4) := by linarith
  have hsum := norm_add_le (riemannZeta (z + T * I)) (riemannZeta (z - T * I))
  rw [gfun, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ (by norm_num)]
  linarith

theorem main_bound {T : ℝ} (hT : 20 ≤ T) (hz : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) :
    |∫ σ in (1 / 2 : ℝ)..2, (logDeriv riemannZeta (σ + T * I)).im| ≤
      Real.pi * (Real.log (15 * (T + 4)) / Real.log (7 / 6) + 1) := by
  have hT0 : 0 < T := by linarith
  have hga : AnalyticOnNhd ℂ (gfun T) (Metric.ball 2 2) :=
    (gfun_differentiableOn (by linarith)).analyticOnNhd Metric.isOpen_ball
  have hsub1 : Metric.closedBall (2 : ℂ) |(7 / 4 : ℝ)| ⊆ Metric.ball 2 2 := by
    rw [abs_of_pos (by norm_num)]
    exact Metric.closedBall_subset_ball (by norm_num)
  have hsub2 : Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)| ⊆ Metric.ball 2 2 := by
    rw [abs_of_pos (by norm_num)]
    exact Metric.closedBall_subset_ball (by norm_num)
  have hg2 : gfun T 2 = ((riemannZeta (2 + T * I)).re : ℂ) := by
    have h := gfun_ofReal T 2
    push_cast at h
    exact h
  have hre2 := zeta_re_ge T
  have hg2n : ‖gfun T 2‖ = (riemannZeta (2 + T * I)).re := by
    rw [hg2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hg2ne : gfun T 2 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hg2n
    linarith
  have hJ := AnalyticOnNhd.sum_divisor_le (c := 2) (r := 3 / 2) (R := 7 / 4) (M := 5 * (T + 4))
    (by norm_num) (by norm_num) (by linarith) (hga.mono hsub1) hg2ne (gfun_bound hT)
  have hA : AnalyticOnNhd ℂ (gfun T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|) := hga.mono hsub2
  have hfin : (Function.support
      (MeromorphicOn.divisor (gfun T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|))).Finite :=
    (MeromorphicOn.divisor (gfun T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|)).finiteSupport
      (isCompact_closedBall _ _)
  have hsum : ∑ᶠ u, MeromorphicOn.divisor (gfun T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|) u =
      ∑ u ∈ hfin.toFinset,
        MeromorphicOn.divisor (gfun T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|) u :=
    finsum_eq_sum_of_support_subset _ (by simp)
  have hcardF : (hfin.toFinset.card : ℤ) ≤ ∑ u ∈ hfin.toFinset,
      MeromorphicOn.divisor (gfun T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|) u := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have h1 : MeromorphicOn.divisor (gfun T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|) u ≠ 0 := by
      simpa using hu
    have h2 : 0 ≤ MeromorphicOn.divisor (gfun T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|) u :=
      MeromorphicOn.AnalyticOnNhd.divisor_nonneg hA u
    push_cast
    omega
  have h2B : (2 : ℂ) ∈ Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)| :=
    Metric.mem_closedBall_self (abs_nonneg _)
  have hord2 : analyticOrderAt (gfun T) 2 ≠ ⊤ := by
    rw [(hA 2 h2B).analyticOrderAt_eq_zero.mpr hg2ne]
    exact ENat.zero_ne_top
  have hzero : ∀ x ∈ Ioo (1 / 2 : ℝ) 2, (riemannZeta (x + T * I)).re = 0 →
      x ∈ hfin.toFinset.image Complex.re := by
    intro x hx hx0
    have hxB : (x : ℂ) ∈ Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)| := by
      rw [Metric.mem_closedBall, dist_eq_norm, abs_of_pos (by norm_num)]
      have e : (x : ℂ) - 2 = ((x - 2 : ℝ) : ℂ) := by push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have hgx : gfun T x = 0 := by rw [gfun_ofReal, hx0, ofReal_zero]
    have hordx : analyticOrderAt (gfun T) x ≠ ⊤ :=
      AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hA
        (convex_closedBall _ _).isPreconnected h2B hxB hord2
    have hordx0 : analyticOrderAt (gfun T) x ≠ 0 := fun h =>
      ((hA x hxB).analyticOrderAt_eq_zero.mp h) hgx
    have hDx : MeromorphicOn.divisor (gfun T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|) x ≠ 0 := by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA hxB]
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hordx
      rw [← hm] at hordx0 ⊢
      have hm0 : m ≠ 0 := by
        rintro rfl
        exact hordx0 rfl
      simpa using hm0
    have hmem : (x : ℂ) ∈ hfin.toFinset := by simpa using hDx
    exact Finset.mem_image.mpr ⟨x, hmem, ofReal_re x⟩
  have hne1 : ∀ x : ℝ, (x : ℂ) + T * I ≠ 1 := fun x h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => riemannZeta (y + T * I))
      (deriv riemannZeta (x + T * I)) x := by
    intro x
    have hζ : HasDerivAt riemannZeta (deriv riemannZeta (x + T * I)) (x + T * I) :=
      (differentiableAt_riemannZeta (hne1 x)).hasDerivAt
    exact (HasDerivAt.comp_add_const (x : ℂ) ((T : ℂ) * I) hζ).comp_ofReal
  have hne : ∀ x : ℝ, riemannZeta (x + T * I) ≠ 0 := fun x h => hz _ h (by simp)
  have hcl : Continuous fun x : ℝ => (x + T * I : ℂ) := by fun_prop
  have hc : Continuous fun x : ℝ => deriv riemannZeta (x + T * I) / riemannZeta (x + T * I) := by
    have h1 : Continuous fun x : ℝ => riemannZeta (x + T * I) :=
      differentiableOn_riemannZeta.continuousOn.comp_continuous hcl hne1
    have h2 : Continuous fun x : ℝ => deriv riemannZeta (x + T * I) :=
      (differentiableOn_riemannZeta.deriv isOpen_compl_singleton).continuousOn.comp_continuous
        hcl hne1
    exact h2.div h1 hne
  have hW : (fun σ : ℝ => (logDeriv riemannZeta (σ + T * I)).im) =
      fun x : ℝ => (deriv riemannZeta (x + T * I) / riemannZeta (x + T * I)).im := by
    funext x
    rw [logDeriv_apply]
  rw [hW]
  have hcount := count hd hc hne (hfin.toFinset.image Complex.re) _ (1 / 2) 2 (by norm_num)
    hzero rfl
  have hl76 : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hcS : (((hfin.toFinset.image Complex.re).filter (fun x => 1 / 2 < x ∧ x < 2)).card : ℝ) ≤
      Real.log (15 * (T + 4)) / Real.log (7 / 6) := by
    have e1 := Finset.card_filter_le (hfin.toFinset.image Complex.re)
      (fun x => 1 / 2 < x ∧ x < 2)
    have e2 : (hfin.toFinset.image Complex.re).card ≤ hfin.toFinset.card := Finset.card_image_le
    have e3 : (hfin.toFinset.card : ℝ) ≤ ((∑ᶠ u, MeromorphicOn.divisor (gfun T)
        (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|) u : ℤ) : ℝ) := by
      rw [hsum]
      exact_mod_cast hcardF
    have e4 : Real.log (5 * (T + 4) / ‖gfun T 2‖) / Real.log (7 / 4 / (3 / 2)) ≤
        Real.log (15 * (T + 4)) / Real.log (7 / 6) := by
      rw [show (7 / 4 : ℝ) / (3 / 2) = 7 / 6 by norm_num]
      gcongr
      rw [hg2n, div_le_iff₀ (by linarith)]
      nlinarith
    calc _ ≤ (hfin.toFinset.card : ℝ) := by exact_mod_cast e1.trans e2
      _ ≤ _ := e3
      _ ≤ _ := hJ
      _ ≤ _ := e4
  calc _ ≤ Real.pi * ((((hfin.toFinset.image Complex.re).filter
        (fun x => 1 / 2 < x ∧ x < 2)).card : ℝ) + 1) := hcount
    _ ≤ _ := by gcongr

theorem solution_core : OMA.R_arxiv_2509_07792_R1_H1_R1.H4 := by
  refine ⟨Real.pi * (2 / Real.log (7 / 6) + 1), ?_⟩
  filter_upwards [eventually_ge_atTop (20 : ℝ)] with T hT hz
  have h := main_bound hT hz
  have hl76 : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hlogT : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have he := Real.exp_one_lt_d9
    norm_num at he
    linarith
  have hlog15 : Real.log (15 * (T + 4)) ≤ 2 * Real.log T := by
    have h15 : 15 * (T + 4) ≤ T ^ 2 := by nlinarith
    calc Real.log (15 * (T + 4)) ≤ Real.log (T ^ 2) := Real.log_le_log (by positivity) h15
      _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
  refine h.trans ?_
  have hpi := Real.pi_pos
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hpi.le
  calc Real.log (15 * (T + 4)) / Real.log (7 / 6) + 1 ≤
        2 * Real.log T / Real.log (7 / 6) + Real.log T := by
        gcongr
    _ = (2 / Real.log (7 / 6) + 1) * Real.log T := by ring

end OMA.P_arxiv_2509_07792_R1_H1_R1_H4

theorem OMA.solution : OMA.R_arxiv_2509_07792_R1_H1_R1.H4 :=
  OMA.P_arxiv_2509_07792_R1_H1_R1_H4.solution_core
