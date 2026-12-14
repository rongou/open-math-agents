import OMAReductions.R_mo_476529_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-476529.lean (author @dynamicwebpaige)
-- The merged proof of the full statement, with its final theorem renamed; the step is the
-- statement restricted to a case split, and its predicate C is the statement's InClass.

open MeasureTheory Set Real Filter Topology

namespace OMA_mo_476529_Proof

/-! ### Section 1: Elementary calculus and decay helpers -/

private lemma exp_neg_mul_le_inv {ε t : ℝ} (hε : 0 < ε) (_ht : 0 ≤ t) :
    t * Real.exp (-ε * t) ≤ 1 / ε := by
  have h1 : ε * t ≤ Real.exp (ε * t) := by
    have := Real.add_one_le_exp (ε * t)
    linarith
  have hexp : 0 < Real.exp (ε * t) := Real.exp_pos _
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hexp hε]
  linarith [mul_comm t ε]

private lemma one_add_mul_exp_neg_le {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    (1 + t) * Real.exp (-ε * t) ≤ (1 + 2 / ε) * Real.exp (-(ε / 2) * t) := by
  have hhalf : 0 < ε / 2 := half_pos hε
  have h1 : t * Real.exp (-(ε / 2) * t) ≤ 2 / ε := by
    have := exp_neg_mul_le_inv hhalf ht
    simpa [one_div, inv_div] using this
  have h2 : Real.exp (-(ε / 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h3 : Real.exp (-ε * t) = Real.exp (-(ε / 2) * t) * Real.exp (-(ε / 2) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp : 0 < Real.exp (-(ε / 2) * t) := Real.exp_pos _
  calc (1 + t) * Real.exp (-ε * t)
      = (Real.exp (-(ε / 2) * t) + t * Real.exp (-(ε / 2) * t)) * Real.exp (-(ε / 2) * t) := by
          rw [h3]; ring
    _ ≤ (1 + 2 / ε) * Real.exp (-(ε / 2) * t) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hexp)

private lemma abs_mul_exp_neg_sq_le {ε y : ℝ} (hε : 0 < ε) :
    |y| * Real.exp (-ε * y ^ 2) ≤ (1 + 1 / ε) := by
  have h1 : |y| ≤ 1 + y ^ 2 := by
    have : 0 ≤ (|y| - 1) ^ 2 := sq_nonneg _
    have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith
  have h2 : Real.exp (-ε * y ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
  have h3 : y ^ 2 * Real.exp (-ε * y ^ 2) ≤ 1 / ε := exp_neg_mul_le_inv hε (sq_nonneg y)
  have h4 : 0 < Real.exp (-ε * y ^ 2) := Real.exp_pos _
  have h5 : |y| * Real.exp (-ε * y ^ 2) ≤ (1 + y ^ 2) * Real.exp (-ε * y ^ 2) :=
    mul_le_mul_of_nonneg_right h1 (le_of_lt h4)
  linarith

private lemma abs_mul_exp_neg_sq_decay {ε y : ℝ} (hε : 0 < ε) :
    |y| * Real.exp (-ε * y ^ 2) ≤ (1 + 2 / ε) * Real.exp (-(ε / 2) * y ^ 2) := by
  have h1 : |y| ≤ 1 + y ^ 2 := by
    have : 0 ≤ (|y| - 1) ^ 2 := sq_nonneg _
    have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith
  have h2 : (1 + y ^ 2) * Real.exp (-ε * y ^ 2) ≤ (1 + 2 / ε) * Real.exp (-(ε / 2) * y ^ 2) :=
    one_add_mul_exp_neg_le hε (sq_nonneg y)
  have h3 : 0 < Real.exp (-ε * y ^ 2) := Real.exp_pos _
  exact le_trans (mul_le_mul_of_nonneg_right h1 (le_of_lt h3)) h2

private lemma integrableOn_exp_neg_Ici {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ => Real.exp (-ε * t)) (Set.Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_exp_mul_Ioi (by linarith) 0

private lemma hasDerivAt_sq (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
  have h := hasDerivAt_pow 2 x
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
  exact h

private lemma integrableOn_one_add_mul_exp_neg_Ici {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ => (1 + t) * Real.exp (-ε * t)) (Set.Ici 0) := by
  refine ((integrableOn_exp_neg_Ici (half_pos hε)).const_mul (1 + 2 / ε)).mono'
    ((by fun_prop : Continuous (fun t : ℝ => (1 + t) * Real.exp (-ε * t))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have ht0 : 0 ≤ t := ht
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_add_mul_exp_neg_le hε ht0

private lemma integral_Ioi_comp_sq {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_int : IntegrableOn g (Set.Ioi 0))
    (hg_sq_int : IntegrableOn (fun y : ℝ => 2 * y * g (y ^ 2)) (Set.Ioi 0)) :
    (∫ u in Set.Ioi (0 : ℝ), g u) = ∫ y in Set.Ioi (0 : ℝ), 2 * y * g (y ^ 2) := by
  let gExt : ℝ → ℝ := fun u => g (max u 0)
  have hgExt_cont : Continuous gExt :=
    hg_cont.comp_continuous (continuous_id.max continuous_const)
      (fun u => Set.mem_Ici.mpr (le_max_right u 0))
  let G : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, gExt t
  have hG_deriv : ∀ u : ℝ, HasDerivAt G (gExt u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable 0 u)
      hgExt_cont.stronglyMeasurable.stronglyMeasurableAtFilter hgExt_cont.continuousAt
  have h_eq : ∀ R : ℝ, 0 ≤ R →
      (∫ y in (0 : ℝ)..R, 2 * y * g (y ^ 2)) = ∫ u in (0 : ℝ)..(R ^ 2), g u := by
    intro R hR
    have h1 : ∀ y ∈ Set.uIcc (0 : ℝ) R,
        HasDerivAt (fun y : ℝ => G (y ^ 2)) (2 * y * g (y ^ 2)) y := by
      intro y _
      have hd := (hG_deriv (y ^ 2)).comp y (hasDerivAt_sq y)
      have hge : gExt (y ^ 2) = g (y ^ 2) := by
        simp [gExt, max_eq_left (sq_nonneg y)]
      rw [hge] at hd
      have heq : g (y ^ 2) * (2 * y) = 2 * y * g (y ^ 2) := by ring
      rw [heq] at hd
      exact hd
    have h2 : IntervalIntegrable (fun y : ℝ => 2 * y * g (y ^ 2)) volume 0 R := by
      have hc : ContinuousOn (fun y : ℝ => 2 * y * g (y ^ 2)) (Set.uIcc 0 R) := by
        refine (continuousOn_const.mul continuousOn_id).mul ?_
        exact hg_cont.comp (continuousOn_pow 2) (fun y _ => Set.mem_Ici.mpr (sq_nonneg y))
      exact hc.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 h2]
    have hG0 : G 0 = 0 := intervalIntegral.integral_same
    rw [zero_pow (by norm_num : 2 ≠ 0), hG0, sub_zero]
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [Set.uIcc_of_le (sq_nonneg R)] at hu
    simp [gExt, max_eq_left hu.1]
  have hL : Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..R, 2 * y * g (y ^ 2)) atTop
      (𝓝 (∫ y in Set.Ioi (0 : ℝ), 2 * y * g (y ^ 2))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hg_sq_int tendsto_id
  have hR_sq : Tendsto (fun R : ℝ => R ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num)
  have hR : Tendsto (fun R : ℝ => ∫ u in (0 : ℝ)..(R ^ 2), g u) atTop
      (𝓝 (∫ u in Set.Ioi (0 : ℝ), g u)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hg_int hR_sq
  have hL' : Tendsto (fun R : ℝ => ∫ u in (0 : ℝ)..(R ^ 2), g u) atTop
      (𝓝 (∫ y in Set.Ioi (0 : ℝ), 2 * y * g (y ^ 2))) := by
    refine hL.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR0
    exact h_eq R hR0
  exact tendsto_nhds_unique hR hL'

private lemma integral_Ioi_add_neg_eq_integral {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ y in Set.Ioi (0 : ℝ), (f y + f (-y))) = ∫ y : ℝ, f y := by
  have h1 : IntegrableOn f (Set.Ioi 0) := hf.integrableOn
  have h2 : IntegrableOn (fun y => f (-y)) (Set.Ioi 0) := by
    exact (hf.comp_neg).integrableOn
  rw [integral_add h1 h2]
  have hneg : (∫ y in Set.Ioi (0 : ℝ), f (-y)) = ∫ y in Set.Iio (0 : ℝ), f y := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_neg_eq_self (fun y => (Set.Ioi (0 : ℝ)).indicator (fun y => f (-y)) y) volume]
    congr 1; ext y
    by_cases hy : y < 0
    · have hny : -y ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
      rw [Set.indicator_of_mem hny, Set.indicator_of_mem (Set.mem_Iio.mpr hy), neg_neg]
    · have hny : -y ∉ Set.Ioi (0 : ℝ) := fun h => hy (by linarith [Set.mem_Ioi.mp h])
      rw [Set.indicator_of_notMem hny, Set.indicator_of_notMem (fun h => hy (Set.mem_Iio.mp h))]
  rw [hneg]
  have hunion : Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ) = ({0} : Set ℝ)ᶜ := by
    ext y
    simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h) <;> linarith
    · intro h
      rcases lt_trichotomy y 0 with hlt | rfl | hgt
      · exact Or.inr hlt
      · exact (h rfl).elim
      · exact Or.inl hgt
  rw [← setIntegral_union (Set.disjoint_left.mpr (fun y hy1 hy2 => by
    linarith [Set.mem_Ioi.mp hy1, Set.mem_Iio.mp hy2]))
    measurableSet_Iio h1 hf.integrableOn, hunion]
  rw [setIntegral_congr_set (ae_eq_univ.mpr (by simp [measure_singleton]))]
  exact setIntegral_univ

private lemma quadratic_discriminant_le {A B C : ℝ}
    (h : ∀ s : ℝ, 0 ≤ A * s ^ 2 + 2 * B * s + C) :
    B ^ 2 ≤ A * C := by
  by_cases hA : 0 < A
  · have hA_ne : A ≠ 0 := ne_of_gt hA
    have := h (-B / A)
    have hcalc : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp; ring
    rw [hcalc, div_nonneg_iff] at this
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith
  · push Not at hA
    by_cases hA0 : A = 0
    · subst hA0
      have hB : B = 0 := by
        by_contra hB
        have := h (-(C + 1) / (2 * B))
        have hcalc : 0 * (-(C + 1) / (2 * B)) ^ 2 + 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by
          field_simp; ring
        linarith
      simp [hB]
    · have hAneg : A < 0 := lt_of_le_of_ne hA hA0
      have hpos : 0 < -A := by linarith
      exfalso
      let s : ℝ := (|2 * B| + |C| + 1) / (-A) + 1
      have hs1 : 1 ≤ s := by
        have : 0 ≤ (|2 * B| + |C| + 1) / (-A) := div_nonneg (by positivity) (by linarith)
        dsimp only [s]
        linarith
      have hs2 : |2 * B| + |C| + 1 ≤ (-A) * s := by
        have hne : -A ≠ 0 := ne_of_gt hpos
        have hcalc : (-A) * s = |2 * B| + |C| + 1 + (-A) := by
          dsimp [s]; field_simp; ring
        linarith
      have hquad := h s
      have hAs2 : (|2 * B| + |C| + 1) * s ≤ (-A) * s ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right hs2 (by linarith : 0 ≤ s)
        have heq : (-A) * s * s = (-A) * s ^ 2 := by ring
        linarith
      have hBs : 2 * B * s ≤ |2 * B| * s :=
        mul_le_mul_of_nonneg_right (le_abs_self (2 * B)) (by linarith)
      have hCs : C ≤ |C| * s := by
        have h1 : C ≤ |C| := le_abs_self C
        have h2 : |C| * 1 ≤ |C| * s := mul_le_mul_of_nonneg_left hs1 (abs_nonneg C)
        linarith
      have hmul : A * s ^ 2 + 2 * B * s + C ≤ -s := by linarith
      linarith

private lemma monotoneOn_Ioi_of_hasDerivAt_nonneg {s s' : ℝ → ℝ}
    (hd : ∀ x, 0 < x → HasDerivAt s (s' x) x)
    (hnn : ∀ x, 0 < x → 0 ≤ s' x) :
    MonotoneOn s (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ioi] at hx hy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn s (Set.Icc x y) := fun z hz =>
      (hd z (lt_of_lt_of_le hx hz.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ z ∈ Set.Ioo x y, HasDerivAt s (s' z) z := fun z hz =>
      hd z (lt_trans hx hz.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope s s' hlt hcont hdiff
    have hsc : 0 ≤ s' c := hnn c (lt_trans hx hc.1)
    rw [hslope, div_nonneg_iff] at hsc
    rcases hsc with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

private lemma convexOn_Ioi_of_hasDerivAt_monotoneOn {φ φ' : ℝ → ℝ}
    (hd : ∀ t, 0 < t → HasDerivAt φ (φ' t) t)
    (hmono : MonotoneOn φ' (Set.Ioi 0)) :
    ConvexOn ℝ (Set.Ioi 0) φ := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  rw [Set.mem_Ioi] at hx hy
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [show b = 1 by linarith]
  rcases eq_or_lt_of_le hb with rfl | hb'
  · simp [show a = 1 by linarith]
  have aux : ∀ u v : ℝ, 0 < u → u < v → ∀ p q : ℝ, 0 < p → 0 < q → p + q = 1 →
      φ (p * u + q * v) ≤ p * φ u + q * φ v := by
    intro u v hu huv p q hp hq hpq
    set z := p * u + q * v
    have huz : u < z := by nlinarith
    have hzv : z < v := by nlinarith
    have hcont1 : ContinuousOn φ (Set.Icc u z) := fun t ht =>
      (hd t (lt_of_lt_of_le hu ht.1)).continuousAt.continuousWithinAt
    have hcont2 : ContinuousOn φ (Set.Icc z v) := fun t ht =>
      (hd t (lt_of_lt_of_le (lt_trans hu huz) ht.1)).continuousAt.continuousWithinAt
    obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope φ φ' huz hcont1
      (fun t ht => hd t (lt_trans hu ht.1))
    obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope φ φ' hzv hcont2
      (fun t ht => hd t (lt_trans (lt_trans hu huz) ht.1))
    have hc12 : φ' c₁ ≤ φ' c₂ :=
      hmono (Set.mem_Ioi.mpr (lt_trans hu hc₁.1))
        (Set.mem_Ioi.mpr (lt_trans (lt_trans hu huz) hc₂.1))
        (le_of_lt (lt_trans hc₁.2 hc₂.1))
    rw [hs₁, hs₂] at hc12
    have hz1 : z - u = q * (v - u) := by dsimp [z]; nlinarith
    have hz2 : v - z = p * (v - u) := by dsimp [z]; nlinarith
    rw [hz1, hz2] at hc12
    have hqvu : 0 < q * (v - u) := mul_pos hq (sub_pos.mpr huv)
    have hpvu : 0 < p * (v - u) := mul_pos hp (sub_pos.mpr huv)
    rw [div_le_div_iff₀ hqvu hpvu] at hc12
    have hvu : 0 < v - u := sub_pos.mpr huv
    have hmul : ((φ z - φ u) * p) * (v - u) ≤ ((φ v - φ z) * q) * (v - u) := by
      have heq1 : (φ z - φ u) * (p * (v - u)) = ((φ z - φ u) * p) * (v - u) := by ring
      have heq2 : (φ v - φ z) * (q * (v - u)) = ((φ v - φ z) * q) * (v - u) := by ring
      linarith
    have hcancel : (φ z - φ u) * p ≤ (φ v - φ z) * q := le_of_mul_le_mul_right hmul hvu
    have hlin : (p + q) * φ z ≤ p * φ u + q * φ v := by
      have hid : (p + q) * φ z - (p * φ u + q * φ v) = (φ z - φ u) * p - (φ v - φ z) * q := by
        ring
      linarith
    rw [hpq, one_mul] at hlin
    exact hlin
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · simpa [smul_eq_mul] using aux x y hx hxy a b ha' hb' hab
  · have h1 : a * x + b * x = x := by
      calc a * x + b * x = (a + b) * x := by ring
        _ = x := by rw [hab, one_mul]
    have h2 : a * φ x + b * φ x = φ x := by
      calc a * φ x + b * φ x = (a + b) * φ x := by ring
        _ = φ x := by rw [hab, one_mul]
    simp only [smul_eq_mul, h1, h2, le_rfl]
  · have := aux y x hy hyx b a hb' ha' (by linarith)
    simpa [smul_eq_mul, add_comm] using this

private lemma convexOn_Ici_of_convexOn_Ioi {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ioi 0) φ) (hcont : ContinuousOn φ (Set.Ici 0)) :
    ConvexOn ℝ (Set.Ici 0) φ := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  rw [Set.mem_Ici] at hx hy
  have hseq : ∀ n : ℕ,
      φ (a * x + b * y + (1 / ((n : ℝ) + 1))) ≤
        a * φ (x + 1 / ((n : ℝ) + 1)) + b * φ (y + 1 / ((n : ℝ) + 1)) := by
    intro n
    have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hx' : x + 1 / ((n : ℝ) + 1) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
    have hy' : y + 1 / ((n : ℝ) + 1) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
    have h := hconv.2 hx' hy' ha hb hab
    have hlin : a • (x + 1 / ((n : ℝ) + 1)) + b • (y + 1 / ((n : ℝ) + 1)) =
        a * x + b * y + 1 / ((n : ℝ) + 1) := by
      simp only [smul_eq_mul]; linear_combination (1 / ((n : ℝ) + 1)) * hab
    rw [hlin] at h
    simpa only [smul_eq_mul] using h
  have ht0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_pt : ∀ z : ℝ, 0 ≤ z →
      Tendsto (fun n : ℕ => φ (z + 1 / ((n : ℝ) + 1))) atTop (𝓝 (φ z)) := by
    intro z hz
    have hcz : ContinuousWithinAt φ (Set.Ici 0) z := hcont z (Set.mem_Ici.mpr hz)
    refine hcz.tendsto.comp ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using tendsto_const_nhds.add ht0
    · exact Eventually.of_forall (fun n => Set.mem_Ici.mpr
        (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
  have hxy_nn : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hL := hlim_pt (a * x + b * y) hxy_nn
  have hR := ((hlim_pt x hx).const_mul a).add ((hlim_pt y hy).const_mul b)
  simpa only [smul_eq_mul] using le_of_tendsto_of_tendsto hL hR (Eventually.of_forall hseq)

/-! ### Section 2: Smooth hypothesis and Heron-kernel proof -/

private structure SmoothHyp (F F' F'' : ℝ → ℝ) : Prop where
  cont_F : ContinuousOn F (Set.Ici 0)
  cont_F' : ContinuousOn F' (Set.Ici 0)
  cont_F'' : ContinuousOn F'' (Set.Ici 0)
  deriv_F : ∀ t, 0 ≤ t → HasDerivAt F (F' t) t
  deriv_F' : ∀ t, 0 ≤ t → HasDerivAt F' (F'' t) t
  pos_F : ∀ t, 0 ≤ t → 0 < F t
  pos_F'' : ∀ t, 0 ≤ t → 0 < F'' t
  log_conv : ∀ t, 0 ≤ t → (F' t) ^ 2 ≤ F t * F'' t
  decay : ∃ C > 0, ∃ ε > 0, ∀ t, 0 ≤ t →
    |F t| ≤ C * Real.exp (-ε * t) ∧
    |F' t| ≤ C * Real.exp (-ε * t) ∧
    |F'' t| ≤ C * Real.exp (-ε * t)

private lemma smooth_p_deriv {F F' F'' : ℝ → ℝ} (hF : SmoothHyp F F' F'') (y : ℝ) :
    HasDerivAt (fun t => F (t ^ 2)) (2 * y * F' (y ^ 2)) y := by
  let sq : ℝ → ℝ := fun t => t ^ 2
  have hf : HasDerivAt F (F' (sq y)) (sq y) := hF.deriv_F (y ^ 2) (sq_nonneg y)
  have hg : HasDerivAt sq (2 * y) y := hasDerivAt_sq y
  have h := hf.comp y hg
  have heq : F' (sq y) * (2 * y) = 2 * y * F' (y ^ 2) := by dsimp only [sq]; ring
  rw [heq] at h
  exact h

private lemma smooth_p_integrable {F F' F'' : ℝ → ℝ} (hF : SmoothHyp F F' F'') :
    Integrable (fun y : ℝ => F (y ^ 2)) := by
  rcases hF.decay with ⟨C, hC, ε, hε, hdec⟩
  have hcont : Continuous (fun y : ℝ => F (y ^ 2)) :=
    hF.cont_F.comp_continuous (continuous_pow 2) sq_nonneg
  refine ((integrable_exp_neg_mul_sq hε).const_mul C).mono' hcont.aestronglyMeasurable ?_
  exact Eventually.of_forall (fun y => by
    rw [Real.norm_eq_abs]; exact (hdec (y ^ 2) (sq_nonneg y)).1)

private lemma smooth_p'_integrable {F F' F'' : ℝ → ℝ} (hF : SmoothHyp F F' F'') :
    Integrable (fun y : ℝ => 2 * y * F' (y ^ 2)) := by
  rcases hF.decay with ⟨C, hC, ε, hε, hdec⟩
  have hcont : Continuous (fun y : ℝ => 2 * y * F' (y ^ 2)) :=
    (continuous_const.mul continuous_id).mul
      (hF.cont_F'.comp_continuous (continuous_pow 2) sq_nonneg)
  refine ((integrable_exp_neg_mul_sq (half_pos hε)).const_mul (2 * C * (1 + 2 / ε))).mono'
    hcont.aestronglyMeasurable ?_
  exact Eventually.of_forall (fun y => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := (hdec (y ^ 2) (sq_nonneg y)).2.1
    have h2 := abs_mul_exp_neg_sq_decay (y := y) hε
    calc 2 * |y| * |F' (y ^ 2)|
        ≤ 2 * |y| * (C * Real.exp (-ε * y ^ 2)) := by gcongr
      _ = 2 * C * (|y| * Real.exp (-ε * y ^ 2)) := by ring
      _ ≤ 2 * C * ((1 + 2 / ε) * Real.exp (-(ε / 2) * y ^ 2)) := by gcongr
      _ = 2 * C * (1 + 2 / ε) * Real.exp (-(ε / 2) * y ^ 2) := by ring)

private lemma smooth_y_mul_p_integrable {F F' F'' : ℝ → ℝ} (hF : SmoothHyp F F' F'') :
    Integrable (fun y : ℝ => y * F (y ^ 2)) := by
  rcases hF.decay with ⟨C, hC, ε, hε, hdec⟩
  have hcont : Continuous (fun y : ℝ => y * F (y ^ 2)) :=
    continuous_id.mul (hF.cont_F.comp_continuous (continuous_pow 2) sq_nonneg)
  refine ((integrable_exp_neg_mul_sq (half_pos hε)).const_mul (C * (1 + 2 / ε))).mono'
    hcont.aestronglyMeasurable ?_
  exact Eventually.of_forall (fun y => by
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := (hdec (y ^ 2) (sq_nonneg y)).1
    have h2 := abs_mul_exp_neg_sq_decay (y := y) hε
    calc |y| * |F (y ^ 2)|
        ≤ |y| * (C * Real.exp (-ε * y ^ 2)) := by gcongr
      _ = C * (|y| * Real.exp (-ε * y ^ 2)) := by ring
      _ ≤ C * ((1 + 2 / ε) * Real.exp (-(ε / 2) * y ^ 2)) := by gcongr
      _ = C * (1 + 2 / ε) * Real.exp (-(ε / 2) * y ^ 2) := by ring)

private lemma smooth_p_bound {F F' F'' : ℝ → ℝ} (hF : SmoothHyp F F' F'') :
    ∃ M > 0, ∀ y : ℝ, |F (y ^ 2)| ≤ M ∧ |2 * y * F' (y ^ 2)| ≤ M := by
  rcases hF.decay with ⟨C, hC, ε, hε, hdec⟩
  refine ⟨C + 2 * C * (1 + 1 / ε), by positivity, fun y => ?_⟩
  have h1 := (hdec (y ^ 2) (sq_nonneg y)).1
  have h2 := (hdec (y ^ 2) (sq_nonneg y)).2.1
  have hexp : Real.exp (-ε * y ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
  have h3 := abs_mul_exp_neg_sq_le (y := y) hε
  constructor
  · have : |F (y ^ 2)| ≤ C := by nlinarith
    have : 0 ≤ 2 * C * (1 + 1 / ε) := by positivity
    linarith
  · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : 2 * |y| * |F' (y ^ 2)| ≤ 2 * C * (1 + 1 / ε) := by
      calc 2 * |y| * |F' (y ^ 2)|
          ≤ 2 * |y| * (C * Real.exp (-ε * y ^ 2)) := by gcongr
        _ = 2 * C * (|y| * Real.exp (-ε * y ^ 2)) := by ring
        _ ≤ 2 * C * (1 + 1 / ε) := by gcongr
    linarith

private lemma smooth_conv_derivs {F F' F'' G G' G'' : ℝ → ℝ}
    (hF : SmoothHyp F F' F'') (hG : SmoothHyp G G' G'') :
    let p : ℝ → ℝ := fun y => F (y ^ 2)
    let p' : ℝ → ℝ := fun y => 2 * y * F' (y ^ 2)
    let q : ℝ → ℝ := fun z => G (z ^ 2)
    let q' : ℝ → ℝ := fun z => 2 * z * G' (z ^ 2)
    let r : ℝ → ℝ := fun x => ∫ y, p y * q (x - y)
    let r' : ℝ → ℝ := fun x => ∫ z, p (x - z) * q' z
    let r'' : ℝ → ℝ := fun x => ∫ z, p' (x - z) * q' z
    (∀ x, HasDerivAt r (r' x) x) ∧
    (∀ x, r' x = ∫ y, p' y * q (x - y)) ∧
    (∀ x, HasDerivAt r' (r'' x) x) ∧
    (∀ x, 0 < r x) := by
  intro p p' q q' r r' r''
  have hp_int := smooth_p_integrable hF
  have hp'_int := smooth_p'_integrable hF
  have hq_int := smooth_p_integrable hG
  have hq'_int := smooth_p'_integrable hG
  obtain ⟨Mp, hMp, hMp_bd⟩ := smooth_p_bound hF
  obtain ⟨Mq, hMq, hMq_bd⟩ := smooth_p_bound hG
  have hp_cont : Continuous p := hF.cont_F.comp_continuous (continuous_pow 2) sq_nonneg
  have hp'_cont : Continuous p' :=
    (continuous_const.mul continuous_id).mul
      (hF.cont_F'.comp_continuous (continuous_pow 2) sq_nonneg)
  have hq_cont : Continuous q := hG.cont_F.comp_continuous (continuous_pow 2) sq_nonneg
  have hq'_cont : Continuous q' :=
    (continuous_const.mul continuous_id).mul
      (hG.cont_F'.comp_continuous (continuous_pow 2) sq_nonneg)
  have hr_deriv_1 : ∀ x, HasDerivAt r (∫ y, p y * q' (x - y)) x := by
    intro x
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x y => p y * q (x - y)) (F' := fun x y => p y * q' (x - y))
      (bound := fun y => Mq * |p y|) (s := Set.univ) (x₀ := x) (μ := volume)
      Filter.univ_mem
      (Eventually.of_forall (fun t =>
        (hp_cont.mul (hq_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable))
      ((hp_int.abs.const_mul Mq).mono'
        (hp_cont.mul (hq_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        (Eventually.of_forall (fun y => by
          rw [Real.norm_eq_abs, abs_mul]
          have := (hMq_bd (x - y)).1
          calc |p y| * |q (x - y)| ≤ |p y| * Mq := by gcongr
            _ = Mq * |p y| := by ring)))
      (hp_cont.mul (hq'_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall (fun y t _ => by
        rw [Real.norm_eq_abs, abs_mul]
        have := (hMq_bd (t - y)).2
        calc |p y| * |q' (t - y)| ≤ |p y| * Mq := by gcongr
          _ = Mq * |p y| := by ring))
      (hp_int.abs.const_mul Mq)
      (Eventually.of_forall (fun y t _ => by
        have hd := (smooth_p_deriv hG (t - y)).comp t ((hasDerivAt_id t).sub_const y)
        simpa [q, q'] using hd.const_mul (p y)))
    exact h.2
  have hr_deriv : ∀ x, HasDerivAt r (r' x) x := by
    intro x
    have h := hr_deriv_1 x
    have heq : (∫ y, p y * q' (x - y)) = r' x := by
      have hs := MeasureTheory.integral_sub_left_eq_self (fun z => p (x - z) * q' z) volume x
      simpa [sub_sub_cancel] using hs
    rwa [heq] at h
  have hr_eq_swap : r = fun x => ∫ z, p (x - z) * q z := by
    ext x
    have hs := MeasureTheory.integral_sub_left_eq_self (fun z => p (x - z) * q z) volume x
    simpa [sub_sub_cancel] using hs
  have hr_deriv_2 : ∀ x, HasDerivAt r (∫ z, p' (x - z) * q z) x := by
    intro x
    rw [hr_eq_swap]
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x z => p (x - z) * q z) (F' := fun x z => p' (x - z) * q z)
      (bound := fun z => Mp * |q z|) (s := Set.univ) (x₀ := x) (μ := volume)
      Filter.univ_mem
      (Eventually.of_forall (fun t =>
        ((hp_cont.comp (continuous_const.sub continuous_id)).mul hq_cont).aestronglyMeasurable))
      ((hq_int.abs.const_mul Mp).mono'
        ((hp_cont.comp (continuous_const.sub continuous_id)).mul hq_cont).aestronglyMeasurable
        (Eventually.of_forall (fun z => by
          rw [Real.norm_eq_abs, abs_mul]
          have := (hMp_bd (x - z)).1
          gcongr)))
      ((hp'_cont.comp (continuous_const.sub continuous_id)).mul hq_cont).aestronglyMeasurable
      (Eventually.of_forall (fun z t _ => by
        rw [Real.norm_eq_abs, abs_mul]
        have := (hMp_bd (t - z)).2
        gcongr))
      (hq_int.abs.const_mul Mp)
      (Eventually.of_forall (fun z t _ => by
        have hd := (smooth_p_deriv hF (t - z)).comp t ((hasDerivAt_id t).sub_const z)
        simpa [p, p'] using hd.mul_const (q z)))
    exact h.2
  have hr'_symm : ∀ x, r' x = ∫ y, p' y * q (x - y) := by
    intro x
    have h1 := (hr_deriv x).unique (hr_deriv_2 x)
    have hs := MeasureTheory.integral_sub_left_eq_self (fun z => p' (x - z) * q z) volume x
    rw [h1]
    simpa [sub_sub_cancel] using hs.symm
  have hr''_deriv : ∀ x, HasDerivAt r' (r'' x) x := by
    intro x
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x z => p (x - z) * q' z) (F' := fun x z => p' (x - z) * q' z)
      (bound := fun z => Mp * |q' z|) (s := Set.univ) (x₀ := x) (μ := volume)
      Filter.univ_mem
      (Eventually.of_forall (fun t =>
        ((hp_cont.comp (continuous_const.sub continuous_id)).mul hq'_cont).aestronglyMeasurable))
      ((hq'_int.abs.const_mul Mp).mono'
        ((hp_cont.comp (continuous_const.sub continuous_id)).mul hq'_cont).aestronglyMeasurable
        (Eventually.of_forall (fun z => by
          rw [Real.norm_eq_abs, abs_mul]
          have := (hMp_bd (x - z)).1
          gcongr)))
      ((hp'_cont.comp (continuous_const.sub continuous_id)).mul hq'_cont).aestronglyMeasurable
      (Eventually.of_forall (fun z t _ => by
        rw [Real.norm_eq_abs, abs_mul]
        have := (hMp_bd (t - z)).2
        gcongr))
      (hq'_int.abs.const_mul Mp)
      (Eventually.of_forall (fun z t _ => by
        have hd := (smooth_p_deriv hF (t - z)).comp t ((hasDerivAt_id t).sub_const z)
        simpa [p, p'] using hd.mul_const (q' z)))
    exact h.2
  have hr_pos : ∀ x, 0 < r x := by
    intro x
    have hint : Integrable (fun y => p y * q (x - y)) :=
      (hp_int.abs.const_mul Mq).mono'
        (hp_cont.mul (hq_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        (Eventually.of_forall (fun y => by
          rw [Real.norm_eq_abs, abs_mul]
          have := (hMq_bd (x - y)).1
          calc |p y| * |q (x - y)| ≤ |p y| * Mq := by gcongr
            _ = Mq * |p y| := by ring))
    have hpos : ∀ y, 0 < p y * q (x - y) := fun y =>
      mul_pos (hF.pos_F (y ^ 2) (sq_nonneg y)) (hG.pos_F ((x - y) ^ 2) (sq_nonneg _))
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun y => le_of_lt (hpos y)) hint]
    have hsupp : Function.support (fun y => p y * q (x - y)) = Set.univ := by
      ext y
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact ne_of_gt (hpos y)
    rw [hsupp]
    simp
  exact ⟨hr_deriv, hr'_symm, hr''_deriv, hr_pos⟩

/-! #### Heron kernel and Fubini swap on `D_x` -/

private noncomputable def heronH (x u v : ℝ) : ℝ :=
  (2 * x ^ 2 * u + 2 * x ^ 2 * v + 2 * u * v - x ^ 4 - u ^ 2 - v ^ 2) / 2

private noncomputable def heronLo (x u : ℝ) : ℝ := (Real.sqrt u - x) ^ 2

private noncomputable def heronHi (x u : ℝ) : ℝ := (Real.sqrt u + x) ^ 2

private def heronDom (x : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 ≤ heronH x p.1 p.2}

private lemma hasDerivAt_heronH_snd (x u v : ℝ) :
    HasDerivAt (fun w : ℝ => heronH x u w) (x ^ 2 + u - v) v := by
  unfold heronH
  have h1 := ((((((hasDerivAt_const v (2 * x ^ 2 * u)).add
    ((hasDerivAt_id v).const_mul (2 * x ^ 2))).add
    ((hasDerivAt_id v).const_mul (2 * u))).sub
    (hasDerivAt_const v (x ^ 4))).sub
    (hasDerivAt_const v (u ^ 2))).sub
    (hasDerivAt_sq v)).div_const 2
  have heq : (0 + 2 * x ^ 2 * 1 + 2 * u * 1 - 0 - 0 - 2 * v) / 2 = x ^ 2 + u - v := by ring
  rwa [heq] at h1

private lemma heronH_symm (x u v : ℝ) : heronH x u v = heronH x v u := by
  unfold heronH; ring

private lemma heronLo_nonneg (x u : ℝ) : 0 ≤ heronLo x u := sq_nonneg _

private lemma heronLo_le_heronHi {x u : ℝ} (hx : 0 ≤ x) (_hu : 0 ≤ u) :
    heronLo x u ≤ heronHi x u := by
  unfold heronLo heronHi
  have hs : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  nlinarith

private lemma heronH_eq_factor {x u v : ℝ} (hu : 0 ≤ u) :
    heronH x u v = (heronHi x u - v) * (v - heronLo x u) / 2 := by
  unfold heronH heronHi heronLo
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have h4 : Real.sqrt u ^ 4 = u ^ 2 := by
    calc Real.sqrt u ^ 4 = (Real.sqrt u ^ 2) ^ 2 := by ring
      _ = u ^ 2 := by rw [hsq]
  calc (2 * x ^ 2 * u + 2 * x ^ 2 * v + 2 * u * v - x ^ 4 - u ^ 2 - v ^ 2) / 2
      = (2 * x ^ 2 * Real.sqrt u ^ 2 + 2 * x ^ 2 * v + 2 * Real.sqrt u ^ 2 * v -
          x ^ 4 - Real.sqrt u ^ 4 - v ^ 2) / 2 := by rw [hsq, h4]
    _ = ((Real.sqrt u + x) ^ 2 - v) * (v - (Real.sqrt u - x) ^ 2) / 2 := by ring

private lemma heronH_at_lo {x u : ℝ} (hu : 0 ≤ u) : heronH x u (heronLo x u) = 0 := by
  rw [heronH_eq_factor hu]; ring

private lemma heronH_at_hi {x u : ℝ} (hu : 0 ≤ u) : heronH x u (heronHi x u) = 0 := by
  rw [heronH_eq_factor hu]; ring

private lemma mem_heronDom_iff {x u v : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    (u, v) ∈ heronDom x ↔ v ∈ Set.Icc (heronLo x u) (heronHi x u) := by
  simp only [heronDom, Set.mem_ofPred_eq, Set.mem_Icc, heronH_eq_factor hu]
  have hle := heronLo_le_heronHi hx hu
  have hlo := heronLo_nonneg x u
  constructor
  · rintro ⟨_, _, hfac⟩
    have hprod : 0 ≤ (heronHi x u - v) * (v - heronLo x u) := by linarith
    constructor
    · by_contra hlt; push Not at hlt
      have : (heronHi x u - v) * (v - heronLo x u) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith
    · by_contra hlt; push Not at hlt
      have : (heronHi x u - v) * (v - heronLo x u) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨hu, le_trans hlo h1, ?_⟩
    have : 0 ≤ (heronHi x u - v) * (v - heronLo x u) := mul_nonneg (by linarith) (by linarith)
    linarith

private lemma mem_heronDom_iff_swap {x u v : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) :
    (u, v) ∈ heronDom x ↔ u ∈ Set.Icc (heronLo x v) (heronHi x v) := by
  have : (u, v) ∈ heronDom x ↔ (v, u) ∈ heronDom x := by
    simp only [heronDom, Set.mem_ofPred_eq, heronH_symm x u v]
    tauto
  rw [this, mem_heronDom_iff hx hv]

private lemma heronH_nonneg_of_mem {x u v : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hv : v ∈ Set.Icc (heronLo x u) (heronHi x u)) : 0 ≤ heronH x u v :=
  ((mem_heronDom_iff hx hu).mpr hv).2.2

private lemma heronH_le_of_mem {x u v : ℝ} (_hx : 0 ≤ x) (hu : 0 ≤ u)
    (_hv : v ∈ Set.Icc (heronLo x u) (heronHi x u)) :
    heronH x u v ≤ 2 * x ^ 2 * u := by
  rw [heronH_eq_factor hu]
  have h1 : (heronHi x u - v) * (v - heronLo x u) ≤ ((heronHi x u - heronLo x u) / 2) ^ 2 := by
    have : 0 ≤ ((heronHi x u - v) - (v - heronLo x u)) ^ 2 := sq_nonneg _
    nlinarith
  have hdiff : heronHi x u - heronLo x u = 4 * x * Real.sqrt u := by
    unfold heronHi heronLo; ring
  rw [hdiff] at h1
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have h2 : ((4 * x * Real.sqrt u) / 2) ^ 2 = 4 * x ^ 2 * u := by
    calc ((4 * x * Real.sqrt u) / 2) ^ 2 = 4 * x ^ 2 * Real.sqrt u ^ 2 := by ring
      _ = 4 * x ^ 2 * u := by rw [hsq]
  linarith

private lemma heron_hv_abs_le {x u v : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hv : v ∈ Set.Icc (heronLo x u) (heronHi x u)) :
    |x ^ 2 + u - v| ≤ x * (1 + u) := by
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have hlo : heronLo x u = u - 2 * x * Real.sqrt u + x ^ 2 := by
    unfold heronLo; nlinarith
  have hhi : heronHi x u = u + 2 * x * Real.sqrt u + x ^ 2 := by
    unfold heronHi; nlinarith
  have h1 : |x ^ 2 + u - v| ≤ 2 * x * Real.sqrt u := by
    rw [abs_le]; constructor <;> linarith [hv.1, hv.2]
  have h2 : 2 * Real.sqrt u ≤ 1 + u := by
    have : 0 ≤ (Real.sqrt u - 1) ^ 2 := sq_nonneg _
    nlinarith
  nlinarith

private lemma heron_hu_abs_le {x u v : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hv : v ∈ Set.Icc (heronLo x u) (heronHi x u)) :
    |x ^ 2 + v - u| ≤ 2 * x ^ 2 + x * (1 + u) := by
  have h1 := heron_hv_abs_le hx hu hv
  have h2 : x ^ 2 + v - u = 2 * x ^ 2 - (x ^ 2 + u - v) := by ring
  rw [h2]
  have h3 : |2 * x ^ 2 - (x ^ 2 + u - v)| ≤ |2 * x ^ 2| + |x ^ 2 + u - v| := abs_sub _ _
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * x ^ 2)] at h3
  linarith

private lemma heronDom_measurableSet (x : ℝ) : MeasurableSet (heronDom x) := by
  have hc : Continuous (fun p : ℝ × ℝ => heronH x p.1 p.2) := by
    unfold heronH; fun_prop
  exact (measurableSet_Ici.preimage continuous_fst.measurable).inter
    ((measurableSet_Ici.preimage continuous_snd.measurable).inter
      (measurableSet_Ici.preimage hc.measurable))

private noncomputable def heronInt (x : ℝ) (Φ : ℝ → ℝ → ℝ) : ℝ :=
  ∫ u in Set.Ici (0 : ℝ), ∫ v in heronLo x u..heronHi x u, Φ u v

private lemma heronInt_eq_prod {x : ℝ} (hx : 0 ≤ x) {Φ : ℝ → ℝ → ℝ} :
    heronInt x Φ =
      ∫ u in Set.Ici (0 : ℝ), ∫ v in Set.Ici (0 : ℝ),
        (heronDom x).indicator (fun p : ℝ × ℝ => Φ p.1 p.2) (u, v) := by
  unfold heronInt
  refine setIntegral_congr_fun measurableSet_Ici (fun u hu => ?_)
  rw [Set.mem_Ici] at hu
  rw [intervalIntegral.integral_of_le (heronLo_le_heronHi hx hu)]
  have hIoc_eq : (∫ v in Set.Ioc (heronLo x u) (heronHi x u), Φ u v) =
      ∫ v in Set.Icc (heronLo x u) (heronHi x u), Φ u v :=
    setIntegral_congr_set Ioc_ae_eq_Icc
  rw [hIoc_eq]
  have hsub : Set.Icc (heronLo x u) (heronHi x u) ⊆ Set.Ici (0 : ℝ) :=
    fun v hv => le_trans (heronLo_nonneg x u) hv.1
  have hind : ∀ v ∈ Set.Ici (0 : ℝ),
      (Set.Icc (heronLo x u) (heronHi x u)).indicator (fun v => Φ u v) v =
        (heronDom x).indicator (fun p : ℝ × ℝ => Φ p.1 p.2) (u, v) := by
    intro v _
    by_cases hv : v ∈ Set.Icc (heronLo x u) (heronHi x u)
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem ((mem_heronDom_iff hx hu).mpr hv)]
    · rw [Set.indicator_of_notMem hv,
        Set.indicator_of_notMem (mt (mem_heronDom_iff hx hu).mp hv)]
  rw [← Set.inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Icc]
  exact setIntegral_congr_fun measurableSet_Ici hind

private lemma heronDom_integrable {x : ℝ} (_hx : 0 ≤ x) {Ψ : ℝ × ℝ → ℝ}
    (hcont : ContinuousOn Ψ (Set.Ici 0 ×ˢ Set.Ici 0))
    {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε)
    (hbd : ∀ u ≥ 0, ∀ v ≥ 0, (u, v) ∈ heronDom x →
      |Ψ (u, v)| ≤ K * ((1 + u) * Real.exp (-ε * u)) * ((1 + v) * Real.exp (-ε * v))) :
    Integrable ((heronDom x).indicator Ψ)
      ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ)))) := by
  have hint_u : Integrable (fun u : ℝ => (1 + |u|) * Real.exp (-ε * u))
      (volume.restrict (Set.Ici (0 : ℝ))) := by
    refine (integrableOn_one_add_mul_exp_neg_Ici hε).congr_fun (fun u hu => ?_) measurableSet_Ici
    dsimp only
    rw [abs_of_nonneg (Set.mem_Ici.mp hu)]
  have hprod : Integrable (fun p : ℝ × ℝ =>
      K * ((1 + |p.1|) * Real.exp (-ε * p.1)) * ((1 + |p.2|) * Real.exp (-ε * p.2)))
      ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ)))) := by
    have h1 := (hint_u.const_mul K).mul_prod hint_u
    simpa [mul_assoc] using h1
  let ΨExt : ℝ × ℝ → ℝ := fun p => Ψ (max p.1 0, max p.2 0)
  have hcontExt : Continuous ΨExt :=
    hcont.comp_continuous
      ((continuous_fst.max continuous_const).prodMk (continuous_snd.max continuous_const))
      (fun p => ⟨Set.mem_Ici.mpr (le_max_right p.1 0), Set.mem_Ici.mpr (le_max_right p.2 0)⟩)
  have hind_eq : (heronDom x).indicator Ψ = (heronDom x).indicator ΨExt := by
    ext p
    by_cases hmem : p ∈ heronDom x
    · have hmem' := hmem
      simp only [heronDom, Set.mem_ofPred_eq] at hmem'
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      dsimp only [ΨExt]
      rw [max_eq_left hmem'.1, max_eq_left hmem'.2.1]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
  have hmeas : AEStronglyMeasurable ((heronDom x).indicator Ψ)
      ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ)))) := by
    rw [hind_eq]
    exact (hcontExt.stronglyMeasurable.indicator (heronDom_measurableSet x)).aestronglyMeasurable
  refine hprod.mono' hmeas (Eventually.of_forall (fun p => ?_))
  by_cases hmem : p ∈ heronDom x
  · have hmem' := hmem
    simp only [heronDom, Set.mem_ofPred_eq] at hmem'
    rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_of_nonneg hmem'.1, abs_of_nonneg hmem'.2.1]
    exact hbd p.1 hmem'.1 p.2 hmem'.2.1 hmem
  · rw [Set.indicator_of_notMem hmem, norm_zero]
    positivity

private lemma heronInt_swap {x : ℝ} (hx : 0 ≤ x) {Φ : ℝ → ℝ → ℝ}
    (hint : Integrable ((heronDom x).indicator (fun p : ℝ × ℝ => Φ p.1 p.2))
      ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ))))) :
    heronInt x Φ = heronInt x (fun v u => Φ u v) := by
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun u v => (heronDom x).indicator (fun p : ℝ × ℝ => Φ p.1 p.2) (u, v)) hint
  rw [heronInt_eq_prod hx, hswap, heronInt_eq_prod hx]
  refine setIntegral_congr_fun measurableSet_Ici (fun v _ => ?_)
  refine setIntegral_congr_fun measurableSet_Ici (fun u _ => ?_)
  have hiff : (u, v) ∈ heronDom x ↔ (v, u) ∈ heronDom x := by
    simp only [heronDom, Set.mem_ofPred_eq, heronH_symm x u v]
    tauto
  by_cases h : (u, v) ∈ heronDom x
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]

private lemma heronInt_add {x : ℝ} (hx : 0 ≤ x) {Φ Ψ : ℝ → ℝ → ℝ}
    (hΦ : Integrable ((heronDom x).indicator (fun p : ℝ × ℝ => Φ p.1 p.2))
      ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ)))))
    (hΨ : Integrable ((heronDom x).indicator (fun p : ℝ × ℝ => Ψ p.1 p.2))
      ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ))))) :
    heronInt x (fun u v => Φ u v + Ψ u v) = heronInt x Φ + heronInt x Ψ := by
  rw [heronInt_eq_prod hx, heronInt_eq_prod hx, heronInt_eq_prod hx]
  have hΦΨ : Integrable ((heronDom x).indicator (fun p : ℝ × ℝ => Φ p.1 p.2 + Ψ p.1 p.2))
      ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ)))) := by
    refine (hΦ.add hΨ).congr (Eventually.of_forall (fun p => ?_))
    by_cases h : p ∈ heronDom x <;> simp [h]
  rw [← MeasureTheory.integral_prod _ hΦΨ,
    ← MeasureTheory.integral_prod _ hΦ, ← MeasureTheory.integral_prod _ hΨ,
    ← integral_add hΦ hΨ]
  refine integral_congr_ae (Eventually.of_forall (fun p => ?_))
  by_cases h : p ∈ heronDom x <;> simp [h]

private lemma heronInt_const_mul {x : ℝ} (c : ℝ) (Φ : ℝ → ℝ → ℝ) :
    heronInt x (fun u v => c * Φ u v) = c * heronInt x Φ := by
  unfold heronInt
  simp_rw [intervalIntegral.integral_const_mul, integral_const_mul]

private lemma heronInt_nonneg {x : ℝ} (hx : 0 ≤ x) {Φ : ℝ → ℝ → ℝ}
    (hnn : ∀ u ≥ 0, ∀ v ∈ Set.Icc (heronLo x u) (heronHi x u), 0 ≤ Φ u v) :
    0 ≤ heronInt x Φ := by
  unfold heronInt
  refine setIntegral_nonneg measurableSet_Ici (fun u hu => ?_)
  rw [Set.mem_Ici] at hu
  exact intervalIntegral.integral_nonneg (heronLo_le_heronHi hx hu) (fun v hv => hnn u hu v hv)

/-! #### The three Heron identities for smooth log-convex functions -/

private lemma heron_identity_one {F F' F'' G G' G'' : ℝ → ℝ}
    (hF : SmoothHyp F F' F'') (hG : SmoothHyp G G' G'') {x : ℝ} (hx : 0 < x) :
    let p : ℝ → ℝ := fun y => F (y ^ 2)
    let p' : ℝ → ℝ := fun y => 2 * y * F' (y ^ 2)
    let q' : ℝ → ℝ := fun z => 2 * z * G' (z ^ 2)
    heronInt x (fun u v => heronH x u v * F'' u * G'' v) =
      x * (∫ z, p' (x - z) * q' z) - (∫ z, p (x - z) * q' z) := by
  intro p p' q'
  have hx0 : 0 ≤ x := le_of_lt hx
  rcases hF.decay with ⟨CF, hCF, εF, hεF, hdecF⟩
  rcases hG.decay with ⟨CG, hCG, εG, hεG, hdecG⟩
  set ε := min εF εG
  have hε : 0 < ε := lt_min hεF hεG
  have hF_bd : ∀ t ≥ 0, |F t| ≤ CF * Real.exp (-ε * t) ∧
      |F' t| ≤ CF * Real.exp (-ε * t) ∧ |F'' t| ≤ CF * Real.exp (-ε * t) := by
    intro t ht
    have hle : Real.exp (-εF * t) ≤ Real.exp (-ε * t) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left εF εG])
    have := hdecF t ht
    refine ⟨le_trans this.1 (by gcongr), le_trans this.2.1 (by gcongr),
      le_trans this.2.2 (by gcongr)⟩
  have hG_bd : ∀ t ≥ 0, |G t| ≤ CG * Real.exp (-ε * t) ∧
      |G' t| ≤ CG * Real.exp (-ε * t) ∧ |G'' t| ≤ CG * Real.exp (-ε * t) := by
    intro t ht
    have hle : Real.exp (-εG * t) ≤ Real.exp (-ε * t) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right εF εG])
    have := hdecG t ht
    refine ⟨le_trans this.1 (by gcongr), le_trans this.2.1 (by gcongr),
      le_trans this.2.2 (by gcongr)⟩
  -- Step 1: Compact-interval IBP in v
  have hstep1 : heronInt x (fun u v => heronH x u v * F'' u * G'' v) =
      heronInt x (fun u v => -((x ^ 2 + u - v) * F'' u * G' v)) := by
    unfold heronInt
    refine setIntegral_congr_fun measurableSet_Ici (fun u hu => ?_)
    rw [Set.mem_Ici] at hu
    have hle := heronLo_le_heronHi hx0 hu
    have hlo := heronLo_nonneg x u
    have hsub : Set.uIcc (heronLo x u) (heronHi x u) ⊆ Set.Ici (0 : ℝ) := by
      rw [Set.uIcc_of_le hle]; exact fun v hv => le_trans hlo hv.1
    have hd1 : ∀ v ∈ Set.uIcc (heronLo x u) (heronHi x u),
        HasDerivAt (fun v => heronH x u v * F'' u) ((x ^ 2 + u - v) * F'' u) v :=
      fun v _ => (hasDerivAt_heronH_snd x u v).mul_const (F'' u)
    have hd2 : ∀ v ∈ Set.uIcc (heronLo x u) (heronHi x u),
        HasDerivAt G' (G'' v) v := fun v hv => hG.deriv_F' v (hsub hv)
    have hi1 : IntervalIntegrable (fun v => (x ^ 2 + u - v) * F'' u) volume
        (heronLo x u) (heronHi x u) :=
      (((continuousOn_const.sub continuousOn_id).mul continuousOn_const)).intervalIntegrable
    have hi2 : IntervalIntegrable G'' volume (heronLo x u) (heronHi x u) :=
      (hG.cont_F''.mono hsub).intervalIntegrable
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd1 hd2 hi1 hi2
    rw [heronH_at_hi hu, heronH_at_lo hu] at hibp
    simp only [zero_mul, sub_zero, zero_sub] at hibp
    rw [hibp, ← intervalIntegral.integral_neg]
  -- Step 2: Swap (u, v) by Fubini
  have hint_hv : Integrable ((heronDom x).indicator
      (fun p : ℝ × ℝ => -((x ^ 2 + p.1 - p.2) * F'' p.1 * G' p.2)))
      ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ)))) := by
    refine heronDom_integrable hx0 ?_ (K := x * CF * CG) (ε := ε) (by positivity) hε ?_
    · have hc1 : ContinuousOn (fun p : ℝ × ℝ => x ^ 2 + p.1 - p.2) (Set.Ici 0 ×ˢ Set.Ici 0) := by
        fun_prop
      have hc2 : ContinuousOn (fun p : ℝ × ℝ => F'' p.1) (Set.Ici 0 ×ˢ Set.Ici 0) :=
        hF.cont_F''.comp continuousOn_fst (fun p hp => hp.1)
      have hc3 : ContinuousOn (fun p : ℝ × ℝ => G' p.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
        hG.cont_F'.comp continuousOn_snd (fun p hp => hp.2)
      exact ((hc1.mul hc2).mul hc3).neg
    · intro u hu v hv hmem
      dsimp only
      have hhv := heron_hv_abs_le hx0 hu ((mem_heronDom_iff hx0 hu).mp hmem)
      rw [abs_neg, abs_mul, abs_mul]
      have h1 := (hF_bd u hu).2.2
      have h2 := (hG_bd v hv).2.1
      have h1v : 1 ≤ 1 + v := by linarith
      calc |x ^ 2 + u - v| * |F'' u| * |G' v|
          ≤ (x * (1 + u)) * (CF * Real.exp (-ε * u)) * (CG * Real.exp (-ε * v)) := by gcongr
        _ ≤ (x * (1 + u)) * (CF * Real.exp (-ε * u)) * ((1 + v) * (CG * Real.exp (-ε * v))) := by
            have : CG * Real.exp (-ε * v) ≤ (1 + v) * (CG * Real.exp (-ε * v)) :=
              le_mul_of_one_le_left (by positivity) (by linarith)
            gcongr
        _ = x * CF * CG * ((1 + u) * Real.exp (-ε * u)) * ((1 + v) * Real.exp (-ε * v)) := by ring
  rw [hstep1, heronInt_swap hx0 hint_hv]
  -- Step 3: Compact-interval IBP in u (now the inner variable)
  have hstep3 : heronInt x (fun v u => -((x ^ 2 + u - v) * F'' u * G' v)) =
      ∫ v in Set.Ici (0 : ℝ),
        (-(2 * x ^ 2 + 2 * x * Real.sqrt v) * F' (heronHi x v) +
          (2 * x ^ 2 - 2 * x * Real.sqrt v) * F' (heronLo x v) +
          (F (heronHi x v) - F (heronLo x v))) * G' v := by
    unfold heronInt
    refine setIntegral_congr_fun measurableSet_Ici (fun v hv => ?_)
    rw [Set.mem_Ici] at hv
    have hle := heronLo_le_heronHi hx0 hv
    have hlo := heronLo_nonneg x v
    have hsub : Set.uIcc (heronLo x v) (heronHi x v) ⊆ Set.Ici (0 : ℝ) := by
      rw [Set.uIcc_of_le hle]; exact fun u hu => le_trans hlo hu.1
    have hd1 : ∀ u ∈ Set.uIcc (heronLo x v) (heronHi x v),
        HasDerivAt (fun u => x ^ 2 + u - v) 1 u := fun u _ => by
      have h := ((hasDerivAt_const u (x ^ 2)).add (hasDerivAt_id u)).sub_const v
      rw [zero_add] at h
      exact h
    have hd2 : ∀ u ∈ Set.uIcc (heronLo x v) (heronHi x v),
        HasDerivAt F' (F'' u) u := fun u hu => hF.deriv_F' u (hsub hu)
    have hi1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (heronLo x v) (heronHi x v) :=
      intervalIntegrable_const
    have hi2 : IntervalIntegrable F'' volume (heronLo x v) (heronHi x v) :=
      (hF.cont_F''.mono hsub).intervalIntegrable
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd1 hd2 hi1 hi2
    have hftc : (∫ u in heronLo x v..heronHi x v, F' u) = F (heronHi x v) - F (heronLo x v) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => hF.deriv_F u (hsub hu))
        (hF.cont_F'.mono hsub).intervalIntegrable
    simp only [one_mul] at hibp
    rw [hftc] at hibp
    have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv
    have hhi_val : x ^ 2 + heronHi x v - v = 2 * x ^ 2 + 2 * x * Real.sqrt v := by
      unfold heronHi; nlinarith
    have hlo_val : x ^ 2 + heronLo x v - v = 2 * x ^ 2 - 2 * x * Real.sqrt v := by
      unfold heronLo; nlinarith
    rw [hhi_val, hlo_val] at hibp
    have hrew : (∫ u in heronLo x v..heronHi x v, -((x ^ 2 + u - v) * F'' u * G' v)) =
        -(∫ u in heronLo x v..heronHi x v, (x ^ 2 + u - v) * F'' u) * G' v := by
      have h1 : (∫ u in heronLo x v..heronHi x v, -((x ^ 2 + u - v) * F'' u * G' v)) =
          ∫ u in heronLo x v..heronHi x v, (-G' v) * ((x ^ 2 + u - v) * F'' u) := by
        congr 1; ext u; ring
      rw [h1, intervalIntegral.integral_const_mul]; ring
    rw [hrew, hibp]
    ring
  rw [hstep3, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  -- Step 4: Substitute v = z^2
  let g : ℝ → ℝ := fun v =>
    (-(2 * x ^ 2 + 2 * x * Real.sqrt v) * F' (heronHi x v) +
      (2 * x ^ 2 - 2 * x * Real.sqrt v) * F' (heronLo x v) +
      (F (heronHi x v) - F (heronLo x v))) * G' v
  have hg_cont : ContinuousOn g (Set.Ici 0) := by
    have hcHi : ContinuousOn (heronHi x) (Set.Ici 0) := by unfold heronHi; fun_prop
    have hcLo : ContinuousOn (heronLo x) (Set.Ici 0) := by unfold heronLo; fun_prop
    have hcFHi : ContinuousOn (fun v => F (heronHi x v)) (Set.Ici 0) :=
      hF.cont_F.comp hcHi (fun v _ => Set.mem_Ici.mpr (sq_nonneg _))
    have hcFLo : ContinuousOn (fun v => F (heronLo x v)) (Set.Ici 0) :=
      hF.cont_F.comp hcLo (fun v _ => Set.mem_Ici.mpr (sq_nonneg _))
    have hcF'Hi : ContinuousOn (fun v => F' (heronHi x v)) (Set.Ici 0) :=
      hF.cont_F'.comp hcHi (fun v _ => Set.mem_Ici.mpr (sq_nonneg _))
    have hcF'Lo : ContinuousOn (fun v => F' (heronLo x v)) (Set.Ici 0) :=
      hF.cont_F'.comp hcLo (fun v _ => Set.mem_Ici.mpr (sq_nonneg _))
    have hcsq : ContinuousOn Real.sqrt (Set.Ici 0) := Real.continuous_sqrt.continuousOn
    refine ((((((continuousOn_const.add (continuousOn_const.mul hcsq)).neg).mul hcF'Hi).add
      ((continuousOn_const.sub (continuousOn_const.mul hcsq)).mul hcF'Lo)).add
      (hcFHi.sub hcFLo)).mul hG.cont_F')
  obtain ⟨Mp, hMp, hMp_bd⟩ := smooth_p_bound hF
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    rw [← integrableOn_Ici_iff_integrableOn_Ioi]
    refine ((integrableOn_one_add_mul_exp_neg_Ici hε).const_mul
      ((4 * x ^ 2 + 2 * x + 2) * CF * CG)).mono'
      (hg_cont.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    rw [Set.mem_Ici] at hv
    rw [Real.norm_eq_abs, abs_mul]
    have hFHi : |F (heronHi x v)| ≤ CF := by
      have h0 : 0 ≤ heronHi x v := sq_nonneg _
      have := (hF_bd (heronHi x v) h0).1
      have : Real.exp (-ε * heronHi x v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith
    have hFLo : |F (heronLo x v)| ≤ CF := by
      have h0 : 0 ≤ heronLo x v := sq_nonneg _
      have := (hF_bd (heronLo x v) h0).1
      have : Real.exp (-ε * heronLo x v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith
    have hF'Hi : |F' (heronHi x v)| ≤ CF := by
      have h0 : 0 ≤ heronHi x v := sq_nonneg _
      have := (hF_bd (heronHi x v) h0).2.1
      have : Real.exp (-ε * heronHi x v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith
    have hF'Lo : |F' (heronLo x v)| ≤ CF := by
      have h0 : 0 ≤ heronLo x v := sq_nonneg _
      have := (hF_bd (heronLo x v) h0).2.1
      have : Real.exp (-ε * heronLo x v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith
    have hsq_le : 2 * Real.sqrt v ≤ 1 + v := by
      have : 0 ≤ (Real.sqrt v - 1) ^ 2 := sq_nonneg _
      have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv
      nlinarith
    have hbr : |-(2 * x ^ 2 + 2 * x * Real.sqrt v) * F' (heronHi x v) +
        (2 * x ^ 2 - 2 * x * Real.sqrt v) * F' (heronLo x v) +
        (F (heronHi x v) - F (heronLo x v))| ≤ (4 * x ^ 2 + 2 * x + 2) * CF * (1 + v) := by
      have ha1 : |-(2 * x ^ 2 + 2 * x * Real.sqrt v) * F' (heronHi x v)| ≤
          (2 * x ^ 2 + x * (1 + v)) * CF := by
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
        exact mul_le_mul (by nlinarith) hF'Hi (abs_nonneg _) (by positivity)
      have ha2 : |(2 * x ^ 2 - 2 * x * Real.sqrt v) * F' (heronLo x v)| ≤
          (2 * x ^ 2 + x * (1 + v)) * CF := by
        rw [abs_mul]
        have h1 : |2 * x ^ 2 - 2 * x * Real.sqrt v| ≤ 2 * x ^ 2 + x * (1 + v) := by
          rw [abs_le]; constructor <;> nlinarith [Real.sqrt_nonneg v]
        exact mul_le_mul h1 hF'Lo (abs_nonneg _) (by positivity)
      have ha3 : |F (heronHi x v) - F (heronLo x v)| ≤ 2 * CF := by
        have := abs_sub (F (heronHi x v)) (F (heronLo x v))
        linarith
      have htri := abs_add_le
        (-(2 * x ^ 2 + 2 * x * Real.sqrt v) * F' (heronHi x v) +
          (2 * x ^ 2 - 2 * x * Real.sqrt v) * F' (heronLo x v))
        (F (heronHi x v) - F (heronLo x v))
      have htri2 := abs_add_le
        (-(2 * x ^ 2 + 2 * x * Real.sqrt v) * F' (heronHi x v))
        ((2 * x ^ 2 - 2 * x * Real.sqrt v) * F' (heronLo x v))
      have hdiff : 0 ≤ (4 * x ^ 2 + 2) * CF * v := by positivity
      have halg : (4 * x ^ 2 + 2 * x + 2) * CF * (1 + v) -
          ((2 * x ^ 2 + x * (1 + v)) * CF + (2 * x ^ 2 + x * (1 + v)) * CF + 2 * CF) =
          (4 * x ^ 2 + 2) * CF * v := by ring
      linarith
    have hG' := (hG_bd v hv).2.1
    calc |-(2 * x ^ 2 + 2 * x * Real.sqrt v) * F' (heronHi x v) +
            (2 * x ^ 2 - 2 * x * Real.sqrt v) * F' (heronLo x v) +
            (F (heronHi x v) - F (heronLo x v))| * |G' v|
        ≤ ((4 * x ^ 2 + 2 * x + 2) * CF * (1 + v)) * (CG * Real.exp (-ε * v)) := by gcongr
      _ = (4 * x ^ 2 + 2 * x + 2) * CF * CG * ((1 + v) * Real.exp (-ε * v)) := by ring
  -- Rewrite 2 * z * g (z^2) for z > 0
  let ψ : ℝ → ℝ := fun z => x * (p' (x - z) * q' z) - p (x - z) * q' z
  have hψ_eq : ∀ z : ℝ, 0 < z → 2 * z * g (z ^ 2) = ψ z + ψ (-z) := by
    intro z hz
    have hsq : Real.sqrt (z ^ 2) = z := Real.sqrt_sq (le_of_lt hz)
    have hHi : heronHi x (z ^ 2) = (x + z) ^ 2 := by unfold heronHi; rw [hsq]; ring
    have hLo : heronLo x (z ^ 2) = (x - z) ^ 2 := by unfold heronLo; rw [hsq]; ring
    dsimp only [g, ψ, p, p', q']
    rw [hsq, hHi, hLo]
    simp only [neg_sq, sub_neg_eq_add]
    ring
  have hq'_int := smooth_p'_integrable hG
  have hp_cont : Continuous p := hF.cont_F.comp_continuous (continuous_pow 2) sq_nonneg
  have hp'_cont : Continuous p' :=
    (continuous_const.mul continuous_id).mul
      (hF.cont_F'.comp_continuous (continuous_pow 2) sq_nonneg)
  have hq'_cont : Continuous q' :=
    (continuous_const.mul continuous_id).mul
      (hG.cont_F'.comp_continuous (continuous_pow 2) sq_nonneg)
  have hψ1_int : Integrable (fun z => p' (x - z) * q' z) :=
    (hq'_int.abs.const_mul Mp).mono'
      ((hp'_cont.comp (continuous_const.sub continuous_id)).mul hq'_cont).aestronglyMeasurable
      (Eventually.of_forall (fun z => by
        rw [Real.norm_eq_abs, abs_mul]; have := (hMp_bd (x - z)).2; gcongr))
  have hψ2_int : Integrable (fun z => p (x - z) * q' z) :=
    (hq'_int.abs.const_mul Mp).mono'
      ((hp_cont.comp (continuous_const.sub continuous_id)).mul hq'_cont).aestronglyMeasurable
      (Eventually.of_forall (fun z => by
        rw [Real.norm_eq_abs, abs_mul]; have := (hMp_bd (x - z)).1; gcongr))
  have hψ_int : Integrable ψ := (hψ1_int.const_mul x).sub hψ2_int
  have hg_sq_int : IntegrableOn (fun z : ℝ => 2 * z * g (z ^ 2)) (Set.Ioi 0) := by
    refine ((hψ_int.add hψ_int.comp_neg).integrableOn).congr_fun (fun z hz => (hψ_eq z hz).symm)
      measurableSet_Ioi
  rw [integral_Ioi_comp_sq hg_cont hg_int hg_sq_int]
  rw [setIntegral_congr_fun measurableSet_Ioi hψ_eq, integral_Ioi_add_neg_eq_integral hψ_int]
  rw [integral_sub (hψ1_int.const_mul x) hψ2_int, integral_const_mul]

private lemma heron_identity_two {F F' F'' G G' G'' : ℝ → ℝ}
    (hF : SmoothHyp F F' F'') (hG : SmoothHyp G G' G'') {x : ℝ} (hx : 0 < x) :
    let p' : ℝ → ℝ := fun y => 2 * y * F' (y ^ 2)
    let q : ℝ → ℝ := fun z => G (z ^ 2)
    heronInt x (fun u v => heronH x u v * ((-F' u) * G'' v + (-G' v) * F'' u)) =
      -2 * x ^ 2 * (∫ y, p' y * q (x - y)) := by
  intro p' q
  have hx0 : 0 ≤ x := le_of_lt hx
  rcases hF.decay with ⟨CF, hCF, εF, hεF, hdecF⟩
  rcases hG.decay with ⟨CG, hCG, εG, hεG, hdecG⟩
  set ε := min εF εG
  have hε : 0 < ε := lt_min hεF hεG
  have hF_bd : ∀ t ≥ 0, |F t| ≤ CF * Real.exp (-ε * t) ∧
      |F' t| ≤ CF * Real.exp (-ε * t) ∧ |F'' t| ≤ CF * Real.exp (-ε * t) := by
    intro t ht
    have hle : Real.exp (-εF * t) ≤ Real.exp (-ε * t) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left εF εG])
    have := hdecF t ht
    exact ⟨le_trans this.1 (by gcongr), le_trans this.2.1 (by gcongr),
      le_trans this.2.2 (by gcongr)⟩
  have hG_bd : ∀ t ≥ 0, |G t| ≤ CG * Real.exp (-ε * t) ∧
      |G' t| ≤ CG * Real.exp (-ε * t) ∧ |G'' t| ≤ CG * Real.exp (-ε * t) := by
    intro t ht
    have hle : Real.exp (-εG * t) ≤ Real.exp (-ε * t) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right εF εG])
    have := hdecG t ht
    exact ⟨le_trans this.1 (by gcongr), le_trans this.2.1 (by gcongr),
      le_trans this.2.2 (by gcongr)⟩
  have hint1 : Integrable ((heronDom x).indicator
      (fun p : ℝ × ℝ => heronH x p.1 p.2 * ((-F' p.1) * G'' p.2)))
      ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ)))) := by
    refine heronDom_integrable hx0 ?_ (K := 2 * x ^ 2 * CF * CG) (ε := ε) (by positivity) hε ?_
    · have hcH : ContinuousOn (fun p : ℝ × ℝ => heronH x p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) := by
        unfold heronH; fun_prop
      have hc1 : ContinuousOn (fun p : ℝ × ℝ => -F' p.1) (Set.Ici 0 ×ˢ Set.Ici 0) :=
        (hF.cont_F'.comp continuousOn_fst (fun p hp => hp.1)).neg
      have hc2 : ContinuousOn (fun p : ℝ × ℝ => G'' p.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
        hG.cont_F''.comp continuousOn_snd (fun p hp => hp.2)
      exact hcH.mul (hc1.mul hc2)
    · intro u hu v hv hmem
      dsimp only
      have hH_nn := heronH_nonneg_of_mem hx0 hu ((mem_heronDom_iff hx0 hu).mp hmem)
      have hH_le := heronH_le_of_mem hx0 hu ((mem_heronDom_iff hx0 hu).mp hmem)
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hH_nn]
      have h1 := (hF_bd u hu).2.1
      have h2 := (hG_bd v hv).2.2
      have h1u : u ≤ 1 + u := by linarith
      have h1v : 1 ≤ 1 + v := by linarith
      calc heronH x u v * (|F' u| * |G'' v|)
          ≤ (2 * x ^ 2 * (1 + u)) * ((CF * Real.exp (-ε * u)) * (CG * Real.exp (-ε * v))) := by
            have : heronH x u v ≤ 2 * x ^ 2 * (1 + u) := by nlinarith
            gcongr
        _ ≤ (2 * x ^ 2 * (1 + u)) * ((CF * Real.exp (-ε * u)) * ((1 + v) * (CG * Real.exp (-ε * v)))) := by
            have : CG * Real.exp (-ε * v) ≤ (1 + v) * (CG * Real.exp (-ε * v)) :=
              le_mul_of_one_le_left (by positivity) (by linarith)
            gcongr
        _ = 2 * x ^ 2 * CF * CG * ((1 + u) * Real.exp (-ε * u)) * ((1 + v) * Real.exp (-ε * v)) := by ring
  have hint2 : Integrable ((heronDom x).indicator
      (fun p : ℝ × ℝ => heronH x p.1 p.2 * ((-G' p.2) * F'' p.1)))
      ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ)))) := by
    refine heronDom_integrable hx0 ?_ (K := 2 * x ^ 2 * CF * CG) (ε := ε) (by positivity) hε ?_
    · have hcH : ContinuousOn (fun p : ℝ × ℝ => heronH x p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) := by
        unfold heronH; fun_prop
      have hc1 : ContinuousOn (fun p : ℝ × ℝ => -G' p.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
        (hG.cont_F'.comp continuousOn_snd (fun p hp => hp.2)).neg
      have hc2 : ContinuousOn (fun p : ℝ × ℝ => F'' p.1) (Set.Ici 0 ×ˢ Set.Ici 0) :=
        hF.cont_F''.comp continuousOn_fst (fun p hp => hp.1)
      exact hcH.mul (hc1.mul hc2)
    · intro u hu v hv hmem
      dsimp only
      have hH_nn := heronH_nonneg_of_mem hx0 hu ((mem_heronDom_iff hx0 hu).mp hmem)
      have hH_le := heronH_le_of_mem hx0 hu ((mem_heronDom_iff hx0 hu).mp hmem)
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hH_nn]
      have h1 := (hF_bd u hu).2.2
      have h2 := (hG_bd v hv).2.1
      calc heronH x u v * (|G' v| * |F'' u|)
          ≤ (2 * x ^ 2 * (1 + u)) * ((CG * Real.exp (-ε * v)) * (CF * Real.exp (-ε * u))) := by
            have : heronH x u v ≤ 2 * x ^ 2 * (1 + u) := by nlinarith
            gcongr
        _ ≤ (2 * x ^ 2 * (1 + u)) * (((1 + v) * (CG * Real.exp (-ε * v))) * (CF * Real.exp (-ε * u))) := by
            have : CG * Real.exp (-ε * v) ≤ (1 + v) * (CG * Real.exp (-ε * v)) :=
              le_mul_of_one_le_left (by positivity) (by linarith)
            gcongr
        _ = 2 * x ^ 2 * CF * CG * ((1 + u) * Real.exp (-ε * u)) * ((1 + v) * Real.exp (-ε * v)) := by ring
  have hsplit : heronInt x (fun u v => heronH x u v * ((-F' u) * G'' v + (-G' v) * F'' u)) =
      heronInt x (fun u v => heronH x u v * ((-F' u) * G'' v)) +
      heronInt x (fun u v => heronH x u v * ((-G' v) * F'' u)) := by
    have heq : (fun u v => heronH x u v * ((-F' u) * G'' v + (-G' v) * F'' u)) =
        (fun u v => heronH x u v * ((-F' u) * G'' v) + heronH x u v * ((-G' v) * F'' u)) := by
      ext u v; ring
    rw [heq, heronInt_add hx0 hint1 hint2]
  rw [hsplit]
  -- Term 1: IBP in v gives (x^2 + u - v) * F' u * G' v
  have hterm1 : heronInt x (fun u v => heronH x u v * ((-F' u) * G'' v)) =
      heronInt x (fun u v => (x ^ 2 + u - v) * F' u * G' v) := by
    unfold heronInt
    refine setIntegral_congr_fun measurableSet_Ici (fun u hu => ?_)
    rw [Set.mem_Ici] at hu
    have hle := heronLo_le_heronHi hx0 hu
    have hsub : Set.uIcc (heronLo x u) (heronHi x u) ⊆ Set.Ici (0 : ℝ) := by
      rw [Set.uIcc_of_le hle]; exact fun v hv => le_trans (heronLo_nonneg x u) hv.1
    have hd1 : ∀ v ∈ Set.uIcc (heronLo x u) (heronHi x u),
        HasDerivAt (fun v => heronH x u v * (-F' u)) ((x ^ 2 + u - v) * (-F' u)) v :=
      fun v _ => (hasDerivAt_heronH_snd x u v).mul_const (-F' u)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd1
      (fun v hv => hG.deriv_F' v (hsub hv))
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).intervalIntegrable
      (hG.cont_F''.mono hsub).intervalIntegrable
    rw [heronH_at_hi hu, heronH_at_lo hu] at hibp
    simp only [zero_mul, sub_zero, zero_sub] at hibp
    have hrew : (∫ v in heronLo x u..heronHi x u, heronH x u v * ((-F' u) * G'' v)) =
        ∫ v in heronLo x u..heronHi x u, (heronH x u v * (-F' u)) * G'' v := by
      congr 1; ext v; ring
    rw [hrew, hibp, ← intervalIntegral.integral_neg]
    congr 1; ext v; ring
  -- Term 2: swap, IBP in u, swap back gives (x^2 + v - u) * F' u * G' v
  have hint_hu : Integrable ((heronDom x).indicator
      (fun p : ℝ × ℝ => (x ^ 2 + p.2 - p.1) * F' p.1 * G' p.2))
      ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ)))) := by
    refine heronDom_integrable hx0 ?_ (K := (2 * x ^ 2 + x) * CF * CG) (ε := ε) (by positivity) hε ?_
    · have hc1 : ContinuousOn (fun p : ℝ × ℝ => x ^ 2 + p.2 - p.1) (Set.Ici 0 ×ˢ Set.Ici 0) := by
        fun_prop
      have hc2 : ContinuousOn (fun p : ℝ × ℝ => F' p.1) (Set.Ici 0 ×ˢ Set.Ici 0) :=
        hF.cont_F'.comp continuousOn_fst (fun p hp => hp.1)
      have hc3 : ContinuousOn (fun p : ℝ × ℝ => G' p.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
        hG.cont_F'.comp continuousOn_snd (fun p hp => hp.2)
      exact (hc1.mul hc2).mul hc3
    · intro u hu v hv hmem
      dsimp only
      have hhu := heron_hu_abs_le hx0 hu ((mem_heronDom_iff hx0 hu).mp hmem)
      rw [abs_mul, abs_mul]
      have h1 := (hF_bd u hu).2.1
      have h2 := (hG_bd v hv).2.1
      have h1u : 1 ≤ 1 + u := by linarith
      have h1v : 1 ≤ 1 + v := by linarith
      calc |x ^ 2 + v - u| * |F' u| * |G' v|
          ≤ ((2 * x ^ 2 + x) * (1 + u)) * (CF * Real.exp (-ε * u)) * (CG * Real.exp (-ε * v)) := by
            have hnn : 0 ≤ 2 * x ^ 2 * u := by positivity
            have : 2 * x ^ 2 + x * (1 + u) ≤ (2 * x ^ 2 + x) * (1 + u) := by
              have : (2 * x ^ 2 + x) * (1 + u) - (2 * x ^ 2 + x * (1 + u)) = 2 * x ^ 2 * u := by ring
              linarith
            have : |x ^ 2 + v - u| ≤ (2 * x ^ 2 + x) * (1 + u) := le_trans hhu this
            gcongr
        _ ≤ ((2 * x ^ 2 + x) * (1 + u)) * (CF * Real.exp (-ε * u)) *
              ((1 + v) * (CG * Real.exp (-ε * v))) := by
            have : CG * Real.exp (-ε * v) ≤ (1 + v) * (CG * Real.exp (-ε * v)) :=
              le_mul_of_one_le_left (by positivity) (by linarith)
            gcongr
        _ = (2 * x ^ 2 + x) * CF * CG * ((1 + u) * Real.exp (-ε * u)) *
              ((1 + v) * Real.exp (-ε * v)) := by ring
  have hint_hv : Integrable ((heronDom x).indicator
      (fun p : ℝ × ℝ => (x ^ 2 + p.1 - p.2) * F' p.1 * G' p.2))
      ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ)))) := by
    refine heronDom_integrable hx0 ?_ (K := x * CF * CG) (ε := ε) (by positivity) hε ?_
    · have hc1 : ContinuousOn (fun p : ℝ × ℝ => x ^ 2 + p.1 - p.2) (Set.Ici 0 ×ˢ Set.Ici 0) := by
        fun_prop
      have hc2 : ContinuousOn (fun p : ℝ × ℝ => F' p.1) (Set.Ici 0 ×ˢ Set.Ici 0) :=
        hF.cont_F'.comp continuousOn_fst (fun p hp => hp.1)
      have hc3 : ContinuousOn (fun p : ℝ × ℝ => G' p.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
        hG.cont_F'.comp continuousOn_snd (fun p hp => hp.2)
      exact (hc1.mul hc2).mul hc3
    · intro u hu v hv hmem
      dsimp only
      have hhv := heron_hv_abs_le hx0 hu ((mem_heronDom_iff hx0 hu).mp hmem)
      rw [abs_mul, abs_mul]
      have h1 := (hF_bd u hu).2.1
      have h2 := (hG_bd v hv).2.1
      calc |x ^ 2 + u - v| * |F' u| * |G' v|
          ≤ (x * (1 + u)) * (CF * Real.exp (-ε * u)) * (CG * Real.exp (-ε * v)) := by gcongr
        _ ≤ (x * (1 + u)) * (CF * Real.exp (-ε * u)) * ((1 + v) * (CG * Real.exp (-ε * v))) := by
            have : CG * Real.exp (-ε * v) ≤ (1 + v) * (CG * Real.exp (-ε * v)) :=
              le_mul_of_one_le_left (by positivity) (by linarith)
            gcongr
        _ = x * CF * CG * ((1 + u) * Real.exp (-ε * u)) * ((1 + v) * Real.exp (-ε * v)) := by ring
  have hterm2 : heronInt x (fun u v => heronH x u v * ((-G' v) * F'' u)) =
      heronInt x (fun u v => (x ^ 2 + v - u) * F' u * G' v) := by
    rw [heronInt_swap hx0 hint2]
    have hinner : heronInt x (fun v u => heronH x u v * ((-G' v) * F'' u)) =
        heronInt x (fun v u => (x ^ 2 + v - u) * F' u * G' v) := by
      unfold heronInt
      refine setIntegral_congr_fun measurableSet_Ici (fun v hv => ?_)
      rw [Set.mem_Ici] at hv
      have hle := heronLo_le_heronHi hx0 hv
      have hsub : Set.uIcc (heronLo x v) (heronHi x v) ⊆ Set.Ici (0 : ℝ) := by
        rw [Set.uIcc_of_le hle]; exact fun u hu => le_trans (heronLo_nonneg x v) hu.1
      have hd1 : ∀ u ∈ Set.uIcc (heronLo x v) (heronHi x v),
          HasDerivAt (fun u => heronH x v u * (-G' v)) ((x ^ 2 + v - u) * (-G' v)) u :=
        fun u _ => (hasDerivAt_heronH_snd x v u).mul_const (-G' v)
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd1
        (fun u hu => hF.deriv_F' u (hsub hu))
        ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).intervalIntegrable
        (hF.cont_F''.mono hsub).intervalIntegrable
      rw [heronH_at_hi hv, heronH_at_lo hv] at hibp
      simp only [zero_mul, sub_zero, zero_sub] at hibp
      have hrew : (∫ u in heronLo x v..heronHi x v, heronH x u v * ((-G' v) * F'' u)) =
          ∫ u in heronLo x v..heronHi x v, (heronH x v u * (-G' v)) * F'' u := by
        congr 1; ext u; rw [heronH_symm]; ring
      rw [hrew, hibp, ← intervalIntegral.integral_neg]
      congr 1; ext u; ring
    rw [hinner]
    exact (heronInt_swap hx0 hint_hu).symm
  rw [hterm1, hterm2, ← heronInt_add hx0 hint_hv hint_hu]
  have hsum_eq : (fun u v => (x ^ 2 + u - v) * F' u * G' v + (x ^ 2 + v - u) * F' u * G' v) =
      (fun u v => (2 * x ^ 2) * (F' u * G' v)) := by ext u v; ring
  rw [hsum_eq, heronInt_const_mul]
  -- Evaluate inner integral by FTC and substitute u = y^2
  have hftc : heronInt x (fun u v => F' u * G' v) =
      ∫ u in Set.Ioi (0 : ℝ), F' u * (G (heronHi x u) - G (heronLo x u)) := by
    unfold heronInt
    rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    rw [Set.mem_Ioi] at hu
    have hu0 : 0 ≤ u := le_of_lt hu
    have hsub : Set.uIcc (heronLo x u) (heronHi x u) ⊆ Set.Ici (0 : ℝ) := by
      rw [Set.uIcc_of_le (heronLo_le_heronHi hx0 hu0)]
      exact fun v hv => le_trans (heronLo_nonneg x u) hv.1
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v hv => hG.deriv_F v (hsub hv))
        (hG.cont_F'.mono hsub).intervalIntegrable]
  rw [hftc]
  let g : ℝ → ℝ := fun u => F' u * (G (heronHi x u) - G (heronLo x u))
  have hg_cont : ContinuousOn g (Set.Ici 0) := by
    have hcHi : ContinuousOn (heronHi x) (Set.Ici 0) := by unfold heronHi; fun_prop
    have hcLo : ContinuousOn (heronLo x) (Set.Ici 0) := by unfold heronLo; fun_prop
    exact hF.cont_F'.mul
      ((hG.cont_F.comp hcHi (fun u _ => Set.mem_Ici.mpr (sq_nonneg _))).sub
        (hG.cont_F.comp hcLo (fun u _ => Set.mem_Ici.mpr (sq_nonneg _))))
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    rw [← integrableOn_Ici_iff_integrableOn_Ioi]
    refine ((integrableOn_exp_neg_Ici hε).const_mul (2 * CF * CG)).mono'
      (hg_cont.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
    rw [Set.mem_Ici] at hu
    rw [Real.norm_eq_abs, abs_mul]
    have hF' := (hF_bd u hu).2.1
    have hGHi : |G (heronHi x u)| ≤ CG := by
      have h0 : 0 ≤ heronHi x u := sq_nonneg _
      have := (hG_bd (heronHi x u) h0).1
      have : Real.exp (-ε * heronHi x u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith
    have hGLo : |G (heronLo x u)| ≤ CG := by
      have h0 : 0 ≤ heronLo x u := sq_nonneg _
      have := (hG_bd (heronLo x u) h0).1
      have : Real.exp (-ε * heronLo x u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith
    have hsub : |G (heronHi x u) - G (heronLo x u)| ≤ 2 * CG :=
      le_trans (abs_sub _ _) (by linarith)
    calc |F' u| * |G (heronHi x u) - G (heronLo x u)|
        ≤ (CF * Real.exp (-ε * u)) * (2 * CG) := by gcongr
      _ = 2 * CF * CG * Real.exp (-ε * u) := by ring
  let ψ : ℝ → ℝ := fun y => -(p' y * q (x - y))
  have hψ_eq : ∀ y : ℝ, 0 < y → 2 * y * g (y ^ 2) = ψ y + ψ (-y) := by
    intro y hy
    have hsq : Real.sqrt (y ^ 2) = y := Real.sqrt_sq (le_of_lt hy)
    have hHi : heronHi x (y ^ 2) = (x + y) ^ 2 := by unfold heronHi; rw [hsq]; ring
    have hLo : heronLo x (y ^ 2) = (x - y) ^ 2 := by unfold heronLo; rw [hsq]; ring
    dsimp only [g, ψ, p', q]
    rw [hHi, hLo]
    simp only [neg_sq, sub_neg_eq_add]
    ring
  obtain ⟨Mq, hMq, hMq_bd⟩ := smooth_p_bound hG
  have hp'_int := smooth_p'_integrable hF
  have hp'_cont : Continuous p' :=
    (continuous_const.mul continuous_id).mul
      (hF.cont_F'.comp_continuous (continuous_pow 2) sq_nonneg)
  have hq_cont : Continuous q := hG.cont_F.comp_continuous (continuous_pow 2) sq_nonneg
  have hbase_int : Integrable (fun y => p' y * q (x - y)) :=
    (hp'_int.abs.const_mul Mq).mono'
      (hp'_cont.mul (hq_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall (fun y => by
        rw [Real.norm_eq_abs, abs_mul]; have := (hMq_bd (x - y)).1
        calc |p' y| * |q (x - y)| ≤ |p' y| * Mq := by gcongr
          _ = Mq * |p' y| := by ring))
  have hψ_int : Integrable ψ := hbase_int.neg
  have hg_sq_int : IntegrableOn (fun y : ℝ => 2 * y * g (y ^ 2)) (Set.Ioi 0) :=
    ((hψ_int.add hψ_int.comp_neg).integrableOn).congr_fun (fun y hy => (hψ_eq y hy).symm)
      measurableSet_Ioi
  rw [integral_Ioi_comp_sq hg_cont hg_int hg_sq_int,
    setIntegral_congr_fun measurableSet_Ioi hψ_eq, integral_Ioi_add_neg_eq_integral hψ_int]
  rw [integral_neg]; ring

private lemma continuousOn_heron_inner_integral {G : ℝ → ℝ}
    (hG_cont : ContinuousOn G (Set.Ici 0)) {x : ℝ} (hx0 : 0 ≤ x) :
    ContinuousOn (fun u => ∫ v in heronLo x u..heronHi x u, G v) (Set.Ici 0) := by
  let GExt : ℝ → ℝ := fun v => G (max v 0)
  have hGE : Continuous GExt :=
    hG_cont.comp_continuous (continuous_id.max continuous_const)
      (fun v => Set.mem_Ici.mpr (le_max_right v 0))
  have hprim : Continuous (fun w : ℝ => ∫ v in (0 : ℝ)..w, GExt v) :=
    intervalIntegral.continuous_primitive (fun a b => hGE.intervalIntegrable a b) 0
  have heq : Set.EqOn (fun u => ∫ v in heronLo x u..heronHi x u, G v)
      (fun u => (∫ v in (0 : ℝ)..heronHi x u, GExt v) - ∫ v in (0 : ℝ)..heronLo x u, GExt v)
      (Set.Ici 0) := by
    intro u hu
    rw [Set.mem_Ici] at hu
    dsimp only
    have h1 : (∫ v in heronLo x u..heronHi x u, G v) =
        ∫ v in heronLo x u..heronHi x u, GExt v :=
      intervalIntegral.integral_congr (fun v hv => by
        rw [Set.uIcc_of_le (heronLo_le_heronHi hx0 hu)] at hv
        simp [GExt, max_eq_left (le_trans (heronLo_nonneg x u) hv.1)])
    rw [h1, intervalIntegral.integral_interval_sub_left
      (hGE.intervalIntegrable _ _) (hGE.intervalIntegrable _ _)]
  have hcHi : ContinuousOn (heronHi x) (Set.Ici 0) := by unfold heronHi; fun_prop
  have hcLo : ContinuousOn (heronLo x) (Set.Ici 0) := by unfold heronLo; fun_prop
  exact ((hprim.comp_continuousOn hcHi).sub (hprim.comp_continuousOn hcLo)).congr heq

private lemma heron_innerG_bound {G : ℝ → ℝ} {CG x : ℝ}
    (hCG : 0 ≤ CG) (hx0 : 0 ≤ x) (hG_bd : ∀ v ≥ 0, |G v| ≤ CG) {u : ℝ} (hu : 0 ≤ u) :
    |∫ v in heronLo x u..heronHi x u, G v| ≤ 4 * x * CG * (1 + u) := by
  have hle := heronLo_le_heronHi hx0 hu
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := heronLo x u) (b := heronHi x u)
    (f := G) (C := CG) (fun v hv => by
      rw [Set.uIoc_of_le hle] at hv
      rw [Real.norm_eq_abs]
      exact hG_bd v (le_trans (heronLo_nonneg x u) (le_of_lt hv.1)))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at h
  have hdiff : heronHi x u - heronLo x u = 4 * x * Real.sqrt u := by
    unfold heronHi heronLo; ring
  rw [hdiff] at h
  have hsq_le : Real.sqrt u ≤ 1 + u := by
    have : 0 ≤ (Real.sqrt u - 1) ^ 2 := sq_nonneg _
    have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
    nlinarith
  calc |∫ v in heronLo x u..heronHi x u, G v|
      ≤ CG * (4 * x * Real.sqrt u) := h
    _ = 4 * x * CG * Real.sqrt u := by ring
    _ ≤ 4 * x * CG * (1 + u) := mul_le_mul_of_nonneg_left hsq_le (by positivity)

private lemma heron_three_partA {F F' F'' G G' G'' : ℝ → ℝ}
    (hF : SmoothHyp F F' F'') (hG : SmoothHyp G G' G'') {x : ℝ} (hx : 0 < x) :
    heronInt x (fun u v => heronH x u v * (F u * G'' v)) =
      (∫ u in Set.Ici (0 : ℝ),
        (2 * x * Real.sqrt u * F u * (G (heronHi x u) + G (heronLo x u)) -
          F u * ∫ v in heronLo x u..heronHi x u, G v)) ∧
    IntegrableOn (fun u =>
      2 * x * Real.sqrt u * F u * (G (heronHi x u) + G (heronLo x u)) -
        F u * ∫ v in heronLo x u..heronHi x u, G v) (Set.Ici 0) := by
  have hx0 : 0 ≤ x := le_of_lt hx
  rcases hF.decay with ⟨CF, hCF, εF, hεF, hdecF⟩
  rcases hG.decay with ⟨CG, hCG, εG, hεG, hdecG⟩
  set ε := min εF εG
  have hε : 0 < ε := lt_min hεF hεG
  have hF_bd : ∀ t ≥ 0, |F t| ≤ CF * Real.exp (-ε * t) := fun t ht => by
    have hle : Real.exp (-εF * t) ≤ Real.exp (-ε * t) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left εF εG])
    exact le_trans (hdecF t ht).1 (by gcongr)
  have hG_bd_const : ∀ v ≥ 0, |G v| ≤ CG := fun v hv => by
    have h1 := (hdecG v hv).1
    have h2 : Real.exp (-εG * v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  constructor
  · unfold heronInt
    refine setIntegral_congr_fun measurableSet_Ici (fun u hu => ?_)
    rw [Set.mem_Ici] at hu
    have hle := heronLo_le_heronHi hx0 hu
    have hsub : Set.uIcc (heronLo x u) (heronHi x u) ⊆ Set.Ici (0 : ℝ) := by
      rw [Set.uIcc_of_le hle]; exact fun v hv => le_trans (heronLo_nonneg x u) hv.1
    have hdH : ∀ v ∈ Set.uIcc (heronLo x u) (heronHi x u),
        HasDerivAt (fun v => heronH x u v) (x ^ 2 + u - v) v :=
      fun v _ => hasDerivAt_heronH_snd x u v
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hdH
      (fun v hv => hG.deriv_F' v (hsub hv))
      (continuousOn_const.sub continuousOn_id).intervalIntegrable
      (hG.cont_F''.mono hsub).intervalIntegrable
    rw [heronH_at_hi hu, heronH_at_lo hu] at hibp1
    simp only [zero_mul, sub_zero, zero_sub] at hibp1
    have hdHv : ∀ v ∈ Set.uIcc (heronLo x u) (heronHi x u),
        HasDerivAt (fun v => x ^ 2 + u - v) (-1) v := fun v _ => by
      have h := (hasDerivAt_const v (x ^ 2 + u)).sub (hasDerivAt_id v)
      rw [zero_sub] at h
      exact h
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hdHv
      (fun v hv => hG.deriv_F v (hsub hv))
      intervalIntegrable_const
      (hG.cont_F'.mono hsub).intervalIntegrable
    have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
    have hhi_val : x ^ 2 + u - heronHi x u = -(2 * x * Real.sqrt u) := by
      unfold heronHi; nlinarith
    have hlo_val : x ^ 2 + u - heronLo x u = 2 * x * Real.sqrt u := by
      unfold heronLo; nlinarith
    rw [hhi_val, hlo_val] at hibp2
    simp only [neg_one_mul, intervalIntegral.integral_neg, sub_neg_eq_add] at hibp2
    have hrew : (∫ v in heronLo x u..heronHi x u, heronH x u v * (F u * G'' v)) =
        F u * ∫ v in heronLo x u..heronHi x u, heronH x u v * G'' v := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext v; ring
    rw [hrew, hibp1, hibp2]
    ring
  · have hcontA : ContinuousOn (fun u =>
        2 * x * Real.sqrt u * F u * (G (heronHi x u) + G (heronLo x u)) -
          F u * ∫ v in heronLo x u..heronHi x u, G v) (Set.Ici 0) := by
      have hGint_cont := continuousOn_heron_inner_integral hG.cont_F hx0
      have hcHi : ContinuousOn (heronHi x) (Set.Ici 0) := by unfold heronHi; fun_prop
      have hcLo : ContinuousOn (heronLo x) (Set.Ici 0) := by unfold heronLo; fun_prop
      have hcGHi := hG.cont_F.comp hcHi (fun u _ => Set.mem_Ici.mpr (sq_nonneg _))
      have hcGLo := hG.cont_F.comp hcLo (fun u _ => Set.mem_Ici.mpr (sq_nonneg _))
      exact (((continuousOn_const.mul Real.continuous_sqrt.continuousOn).mul hF.cont_F).mul
        (hcGHi.add hcGLo)).sub (hF.cont_F.mul hGint_cont)
    refine ((integrableOn_one_add_mul_exp_neg_Ici hε).const_mul (6 * x * CF * CG)).mono'
      (hcontA.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
    rw [Set.mem_Ici] at hu
    rw [Real.norm_eq_abs]
    have h1 := hF_bd u hu
    have h2 := heron_innerG_bound (le_of_lt hCG) hx0 hG_bd_const hu
    have h3 : |G (heronHi x u) + G (heronLo x u)| ≤ 2 * CG :=
      le_trans (abs_add_le _ _)
        (by linarith [hG_bd_const (heronHi x u) (sq_nonneg _),
          hG_bd_const (heronLo x u) (sq_nonneg _)])
    have hsq_le : 2 * Real.sqrt u ≤ 1 + u := by
      have : 0 ≤ (Real.sqrt u - 1) ^ 2 := sq_nonneg _
      have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
      nlinarith
    have ha1 : |2 * x * Real.sqrt u * F u * (G (heronHi x u) + G (heronLo x u))| ≤
        2 * x * CF * CG * ((1 + u) * Real.exp (-ε * u)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
      calc 2 * x * Real.sqrt u * |F u| * |G (heronHi x u) + G (heronLo x u)|
          ≤ (x * (1 + u)) * (CF * Real.exp (-ε * u)) * (2 * CG) := by
            have : 2 * x * Real.sqrt u ≤ x * (1 + u) := by nlinarith
            gcongr
        _ = 2 * x * CF * CG * ((1 + u) * Real.exp (-ε * u)) := by ring
    have ha2 : |F u * ∫ v in heronLo x u..heronHi x u, G v| ≤
        4 * x * CF * CG * ((1 + u) * Real.exp (-ε * u)) := by
      rw [abs_mul]
      calc |F u| * |∫ v in heronLo x u..heronHi x u, G v|
          ≤ (CF * Real.exp (-ε * u)) * (4 * x * CG * (1 + u)) := by gcongr
        _ = 4 * x * CF * CG * ((1 + u) * Real.exp (-ε * u)) := by ring
    have htri := abs_sub (2 * x * Real.sqrt u * F u * (G (heronHi x u) + G (heronLo x u)))
      (F u * ∫ v in heronLo x u..heronHi x u, G v)
    have hsum : 2 * x * CF * CG * ((1 + u) * Real.exp (-ε * u)) +
        4 * x * CF * CG * ((1 + u) * Real.exp (-ε * u)) =
        6 * x * CF * CG * ((1 + u) * Real.exp (-ε * u)) := by ring
    linarith

private lemma heron_three_partB {F F' F'' G G' G'' : ℝ → ℝ}
    (hF : SmoothHyp F F' F'') (hG : SmoothHyp G G' G'') {x : ℝ} (hx : 0 < x) :
    heronInt x (fun u v => heronH x u v * (F' u * G' v)) =
      (∫ u in Set.Ici (0 : ℝ),
        (F u * (-(2 * x ^ 2 + 2 * x * Real.sqrt u) * G (heronHi x u) +
          (2 * x ^ 2 - 2 * x * Real.sqrt u) * G (heronLo x u)) +
          F u * ∫ v in heronLo x u..heronHi x u, G v)) ∧
    IntegrableOn (fun u =>
      F u * (-(2 * x ^ 2 + 2 * x * Real.sqrt u) * G (heronHi x u) +
        (2 * x ^ 2 - 2 * x * Real.sqrt u) * G (heronLo x u)) +
        F u * ∫ v in heronLo x u..heronHi x u, G v) (Set.Ici 0) := by
  have hx0 : 0 ≤ x := le_of_lt hx
  rcases hF.decay with ⟨CF, hCF, εF, hεF, hdecF⟩
  rcases hG.decay with ⟨CG, hCG, εG, hεG, hdecG⟩
  set ε := min εF εG
  have hε : 0 < ε := lt_min hεF hεG
  have hF_bd : ∀ t ≥ 0, |F t| ≤ CF * Real.exp (-ε * t) ∧ |F' t| ≤ CF * Real.exp (-ε * t) := by
    intro t ht
    have hle : Real.exp (-εF * t) ≤ Real.exp (-ε * t) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left εF εG])
    have := hdecF t ht
    exact ⟨le_trans this.1 (by gcongr), le_trans this.2.1 (by gcongr)⟩
  have hG_bd : ∀ t ≥ 0, |G t| ≤ CG * Real.exp (-ε * t) ∧ |G' t| ≤ CG * Real.exp (-ε * t) := by
    intro t ht
    have hle : Real.exp (-εG * t) ≤ Real.exp (-ε * t) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right εF εG])
    have := hdecG t ht
    exact ⟨le_trans this.1 (by gcongr), le_trans this.2.1 (by gcongr)⟩
  have hG_bd_const : ∀ v ≥ 0, |G v| ≤ CG := fun v hv => by
    have := (hG_bd v hv).1
    have : Real.exp (-ε * v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  constructor
  · have hint_B : Integrable ((heronDom x).indicator
        (fun p : ℝ × ℝ => heronH x p.1 p.2 * (F' p.1 * G' p.2)))
        ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ)))) := by
      refine heronDom_integrable hx0 ?_ (K := 2 * x ^ 2 * CF * CG) (ε := ε) (by positivity) hε ?_
      · have hcH : ContinuousOn (fun p : ℝ × ℝ => heronH x p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) := by
          unfold heronH; fun_prop
        have hc1 : ContinuousOn (fun p : ℝ × ℝ => F' p.1) (Set.Ici 0 ×ˢ Set.Ici 0) :=
          hF.cont_F'.comp continuousOn_fst (fun p hp => hp.1)
        have hc2 : ContinuousOn (fun p : ℝ × ℝ => G' p.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
          hG.cont_F'.comp continuousOn_snd (fun p hp => hp.2)
        exact hcH.mul (hc1.mul hc2)
      · intro u hu v hv hmem
        dsimp only
        have hH_nn := heronH_nonneg_of_mem hx0 hu ((mem_heronDom_iff hx0 hu).mp hmem)
        have hH_le := heronH_le_of_mem hx0 hu ((mem_heronDom_iff hx0 hu).mp hmem)
        rw [abs_mul, abs_mul, abs_of_nonneg hH_nn]
        have h1 := (hF_bd u hu).2
        have h2 := (hG_bd v hv).2
        calc heronH x u v * (|F' u| * |G' v|)
            ≤ (2 * x ^ 2 * (1 + u)) * ((CF * Real.exp (-ε * u)) * (CG * Real.exp (-ε * v))) := by
              have : heronH x u v ≤ 2 * x ^ 2 * (1 + u) := by nlinarith
              gcongr
          _ ≤ (2 * x ^ 2 * (1 + u)) * ((CF * Real.exp (-ε * u)) * ((1 + v) * (CG * Real.exp (-ε * v)))) := by
              have : CG * Real.exp (-ε * v) ≤ (1 + v) * (CG * Real.exp (-ε * v)) :=
                le_mul_of_one_le_left (by positivity) (by linarith)
              gcongr
          _ = 2 * x ^ 2 * CF * CG * ((1 + u) * Real.exp (-ε * u)) * ((1 + v) * Real.exp (-ε * v)) := by ring
    have hint_huFG' : Integrable ((heronDom x).indicator
        (fun p : ℝ × ℝ => -((x ^ 2 + p.2 - p.1) * F p.1 * G' p.2)))
        ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ)))) := by
      refine heronDom_integrable hx0 ?_ (K := (2 * x ^ 2 + x) * CF * CG) (ε := ε) (by positivity) hε ?_
      · have hc1 : ContinuousOn (fun p : ℝ × ℝ => x ^ 2 + p.2 - p.1) (Set.Ici 0 ×ˢ Set.Ici 0) := by
          fun_prop
        have hc2 : ContinuousOn (fun p : ℝ × ℝ => F p.1) (Set.Ici 0 ×ˢ Set.Ici 0) :=
          hF.cont_F.comp continuousOn_fst (fun p hp => hp.1)
        have hc3 : ContinuousOn (fun p : ℝ × ℝ => G' p.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
          hG.cont_F'.comp continuousOn_snd (fun p hp => hp.2)
        exact ((hc1.mul hc2).mul hc3).neg
      · intro u hu v hv hmem
        dsimp only
        have hhu := heron_hu_abs_le hx0 hu ((mem_heronDom_iff hx0 hu).mp hmem)
        rw [abs_neg, abs_mul, abs_mul]
        have h1 := (hF_bd u hu).1
        have h2 := (hG_bd v hv).2
        calc |x ^ 2 + v - u| * |F u| * |G' v|
            ≤ ((2 * x ^ 2 + x) * (1 + u)) * (CF * Real.exp (-ε * u)) * (CG * Real.exp (-ε * v)) := by
              have hnn : 0 ≤ 2 * x ^ 2 * u := by positivity
              have : 2 * x ^ 2 + x * (1 + u) ≤ (2 * x ^ 2 + x) * (1 + u) := by
                have : (2 * x ^ 2 + x) * (1 + u) - (2 * x ^ 2 + x * (1 + u)) = 2 * x ^ 2 * u := by ring
                linarith
              have : |x ^ 2 + v - u| ≤ (2 * x ^ 2 + x) * (1 + u) := le_trans hhu this
              gcongr
          _ ≤ ((2 * x ^ 2 + x) * (1 + u)) * (CF * Real.exp (-ε * u)) *
                ((1 + v) * (CG * Real.exp (-ε * v))) := by
              have : CG * Real.exp (-ε * v) ≤ (1 + v) * (CG * Real.exp (-ε * v)) :=
                le_mul_of_one_le_left (by positivity) (by linarith)
              gcongr
          _ = (2 * x ^ 2 + x) * CF * CG * ((1 + u) * Real.exp (-ε * u)) *
                ((1 + v) * Real.exp (-ε * v)) := by ring
    have hB1 : heronInt x (fun u v => heronH x u v * (F' u * G' v)) =
        heronInt x (fun u v => -((x ^ 2 + v - u) * F u * G' v)) := by
      rw [heronInt_swap hx0 hint_B]
      have hinner : heronInt x (fun v u => heronH x u v * (F' u * G' v)) =
          heronInt x (fun v u => -((x ^ 2 + v - u) * F u * G' v)) := by
        unfold heronInt
        refine setIntegral_congr_fun measurableSet_Ici (fun v hv => ?_)
        rw [Set.mem_Ici] at hv
        have hle := heronLo_le_heronHi hx0 hv
        have hsub : Set.uIcc (heronLo x v) (heronHi x v) ⊆ Set.Ici (0 : ℝ) := by
          rw [Set.uIcc_of_le hle]; exact fun u hu => le_trans (heronLo_nonneg x v) hu.1
        have hdH : ∀ u ∈ Set.uIcc (heronLo x v) (heronHi x v),
            HasDerivAt (fun u => heronH x v u) (x ^ 2 + v - u) u :=
          fun u _ => hasDerivAt_heronH_snd x v u
        have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hdH
          (fun u hu => hF.deriv_F u (hsub hu))
          (continuousOn_const.sub continuousOn_id).intervalIntegrable
          (hF.cont_F'.mono hsub).intervalIntegrable
        rw [heronH_at_hi hv, heronH_at_lo hv] at hibp
        simp only [zero_mul, sub_zero, zero_sub] at hibp
        have hrew : (∫ u in heronLo x v..heronHi x v, heronH x u v * (F' u * G' v)) =
            G' v * ∫ u in heronLo x v..heronHi x v, heronH x v u * F' u := by
          rw [← intervalIntegral.integral_const_mul]; congr 1; ext u; rw [heronH_symm]; ring
        rw [hrew, hibp]
        have hrew2 : (∫ u in heronLo x v..heronHi x v, -((x ^ 2 + v - u) * F u * G' v)) =
            (-G' v) * ∫ u in heronLo x v..heronHi x v, (x ^ 2 + v - u) * F u := by
          rw [← intervalIntegral.integral_const_mul]; congr 1; ext u; ring
        rw [hrew2]; ring
      rw [hinner]
      exact (heronInt_swap hx0 hint_huFG').symm
    rw [hB1]
    unfold heronInt
    refine setIntegral_congr_fun measurableSet_Ici (fun u hu => ?_)
    rw [Set.mem_Ici] at hu
    have hle := heronLo_le_heronHi hx0 hu
    have hsub : Set.uIcc (heronLo x u) (heronHi x u) ⊆ Set.Ici (0 : ℝ) := by
      rw [Set.uIcc_of_le hle]; exact fun v hv => le_trans (heronLo_nonneg x u) hv.1
    have hdHu : ∀ v ∈ Set.uIcc (heronLo x u) (heronHi x u),
        HasDerivAt (fun v => x ^ 2 + v - u) 1 v := fun v _ => by
      have h := ((hasDerivAt_const v (x ^ 2)).add (hasDerivAt_id v)).sub_const u
      rw [zero_add] at h
      exact h
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hdHu
      (fun v hv => hG.deriv_F v (hsub hv))
      intervalIntegrable_const
      (hG.cont_F'.mono hsub).intervalIntegrable
    simp only [one_mul] at hibp
    have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
    have hhi_val : x ^ 2 + heronHi x u - u = 2 * x ^ 2 + 2 * x * Real.sqrt u := by
      unfold heronHi; nlinarith
    have hlo_val : x ^ 2 + heronLo x u - u = 2 * x ^ 2 - 2 * x * Real.sqrt u := by
      unfold heronLo; nlinarith
    rw [hhi_val, hlo_val] at hibp
    have hrew : (∫ v in heronLo x u..heronHi x u, -((x ^ 2 + v - u) * F u * G' v)) =
        -(F u * ∫ v in heronLo x u..heronHi x u, (x ^ 2 + v - u) * G' v) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      congr 1; ext v; ring
    rw [hrew, hibp]
    ring
  · have hcontB : ContinuousOn (fun u =>
        F u * (-(2 * x ^ 2 + 2 * x * Real.sqrt u) * G (heronHi x u) +
          (2 * x ^ 2 - 2 * x * Real.sqrt u) * G (heronLo x u)) +
          F u * ∫ v in heronLo x u..heronHi x u, G v) (Set.Ici 0) := by
      have hGint_cont := continuousOn_heron_inner_integral hG.cont_F hx0
      have hcHi : ContinuousOn (heronHi x) (Set.Ici 0) := by unfold heronHi; fun_prop
      have hcLo : ContinuousOn (heronLo x) (Set.Ici 0) := by unfold heronLo; fun_prop
      have hcGHi := hG.cont_F.comp hcHi (fun u _ => Set.mem_Ici.mpr (sq_nonneg _))
      have hcGLo := hG.cont_F.comp hcLo (fun u _ => Set.mem_Ici.mpr (sq_nonneg _))
      have hcsq : ContinuousOn Real.sqrt (Set.Ici 0) := Real.continuous_sqrt.continuousOn
      exact (hF.cont_F.mul ((((continuousOn_const.add (continuousOn_const.mul hcsq)).neg).mul hcGHi).add
        ((continuousOn_const.sub (continuousOn_const.mul hcsq)).mul hcGLo))).add
        (hF.cont_F.mul hGint_cont)
    refine ((integrableOn_one_add_mul_exp_neg_Ici hε).const_mul
      ((4 * x ^ 2 + 6 * x) * CF * CG)).mono'
      (hcontB.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
    rw [Set.mem_Ici] at hu
    rw [Real.norm_eq_abs]
    have h1 := (hF_bd u hu).1
    have h2 := heron_innerG_bound (le_of_lt hCG) hx0 hG_bd_const hu
    have hsq_le : 2 * Real.sqrt u ≤ 1 + u := by
      have : 0 ≤ (Real.sqrt u - 1) ^ 2 := sq_nonneg _
      have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
      nlinarith
    have hbr : |-(2 * x ^ 2 + 2 * x * Real.sqrt u) * G (heronHi x u) +
        (2 * x ^ 2 - 2 * x * Real.sqrt u) * G (heronLo x u)| ≤
        (4 * x ^ 2 + 2 * x) * CG * (1 + u) := by
      have ha1 : |-(2 * x ^ 2 + 2 * x * Real.sqrt u) * G (heronHi x u)| ≤
          (2 * x ^ 2 + x * (1 + u)) * CG := by
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
        exact mul_le_mul (by nlinarith) (hG_bd_const (heronHi x u) (sq_nonneg _))
          (abs_nonneg _) (by positivity)
      have ha2 : |(2 * x ^ 2 - 2 * x * Real.sqrt u) * G (heronLo x u)| ≤
          (2 * x ^ 2 + x * (1 + u)) * CG := by
        rw [abs_mul]
        have h1 : |2 * x ^ 2 - 2 * x * Real.sqrt u| ≤ 2 * x ^ 2 + x * (1 + u) := by
          rw [abs_le]; constructor <;> nlinarith [Real.sqrt_nonneg u]
        exact mul_le_mul h1 (hG_bd_const (heronLo x u) (sq_nonneg _))
          (abs_nonneg _) (by positivity)
      have htri := abs_add_le
        (-(2 * x ^ 2 + 2 * x * Real.sqrt u) * G (heronHi x u))
        ((2 * x ^ 2 - 2 * x * Real.sqrt u) * G (heronLo x u))
      have hdiff : 0 ≤ 4 * x ^ 2 * CG * u := by positivity
      have halg : (4 * x ^ 2 + 2 * x) * CG * (1 + u) -
          ((2 * x ^ 2 + x * (1 + u)) * CG + (2 * x ^ 2 + x * (1 + u)) * CG) =
          4 * x ^ 2 * CG * u := by ring
      linarith
    have ha1 : |F u * (-(2 * x ^ 2 + 2 * x * Real.sqrt u) * G (heronHi x u) +
        (2 * x ^ 2 - 2 * x * Real.sqrt u) * G (heronLo x u))| ≤
        (4 * x ^ 2 + 2 * x) * CF * CG * ((1 + u) * Real.exp (-ε * u)) := by
      rw [abs_mul]
      calc |F u| * |-(2 * x ^ 2 + 2 * x * Real.sqrt u) * G (heronHi x u) +
              (2 * x ^ 2 - 2 * x * Real.sqrt u) * G (heronLo x u)|
          ≤ (CF * Real.exp (-ε * u)) * ((4 * x ^ 2 + 2 * x) * CG * (1 + u)) := by gcongr
        _ = (4 * x ^ 2 + 2 * x) * CF * CG * ((1 + u) * Real.exp (-ε * u)) := by ring
    have ha2 : |F u * ∫ v in heronLo x u..heronHi x u, G v| ≤
        4 * x * CF * CG * ((1 + u) * Real.exp (-ε * u)) := by
      rw [abs_mul]
      calc |F u| * |∫ v in heronLo x u..heronHi x u, G v|
          ≤ (CF * Real.exp (-ε * u)) * (4 * x * CG * (1 + u)) := by gcongr
        _ = 4 * x * CF * CG * ((1 + u) * Real.exp (-ε * u)) := by ring
    have htri := abs_add_le
      (F u * (-(2 * x ^ 2 + 2 * x * Real.sqrt u) * G (heronHi x u) +
        (2 * x ^ 2 - 2 * x * Real.sqrt u) * G (heronLo x u)))
      (F u * ∫ v in heronLo x u..heronHi x u, G v)
    have hsum : (4 * x ^ 2 + 2 * x) * CF * CG * ((1 + u) * Real.exp (-ε * u)) +
        4 * x * CF * CG * ((1 + u) * Real.exp (-ε * u)) =
        (4 * x ^ 2 + 6 * x) * CF * CG * ((1 + u) * Real.exp (-ε * u)) := by ring
    linarith

private lemma heron_identity_three_half {F F' F'' G G' G'' : ℝ → ℝ}
    (hF : SmoothHyp F F' F'') (hG : SmoothHyp G G' G'') {x : ℝ} (hx : 0 < x) :
    let p : ℝ → ℝ := fun y => F (y ^ 2)
    let q : ℝ → ℝ := fun z => G (z ^ 2)
    heronInt x (fun u v => heronH x u v * (F u * G'' v)) +
      heronInt x (fun u v => heronH x u v * (F' u * G' v)) =
      4 * x ^ 2 * (∫ y, y * p y * q (x - y)) := by
  intro p q
  obtain ⟨hA, hA_int⟩ := heron_three_partA hF hG hx
  obtain ⟨hB, hB_int⟩ := heron_three_partB hF hG hx
  rw [hA, hB, ← integral_add hA_int hB_int]
  have hcancel : (∫ u in Set.Ici (0 : ℝ),
      ((2 * x * Real.sqrt u * F u * (G (heronHi x u) + G (heronLo x u)) -
          F u * ∫ v in heronLo x u..heronHi x u, G v) +
        (F u * (-(2 * x ^ 2 + 2 * x * Real.sqrt u) * G (heronHi x u) +
          (2 * x ^ 2 - 2 * x * Real.sqrt u) * G (heronLo x u)) +
          F u * ∫ v in heronLo x u..heronHi x u, G v))) =
      2 * x ^ 2 * ∫ u in Set.Ioi (0 : ℝ), F u * (G (heronLo x u) - G (heronHi x u)) := by
    rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => by ring)
  rw [hcancel]
  rcases hF.decay with ⟨CF, hCF, εF, hεF, hdecF⟩
  rcases hG.decay with ⟨CG, hCG, εG, hεG, hdecG⟩
  have hG_bd_const : ∀ v ≥ 0, |G v| ≤ CG := fun v hv => by
    have := (hdecG v hv).1
    have : Real.exp (-εG * v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  -- Substitute u = y^2
  let g : ℝ → ℝ := fun u => F u * (G (heronLo x u) - G (heronHi x u))
  have hg_cont : ContinuousOn g (Set.Ici 0) := by
    have hcHi : ContinuousOn (heronHi x) (Set.Ici 0) := by unfold heronHi; fun_prop
    have hcLo : ContinuousOn (heronLo x) (Set.Ici 0) := by unfold heronLo; fun_prop
    exact hF.cont_F.mul
      ((hG.cont_F.comp hcLo (fun u _ => Set.mem_Ici.mpr (sq_nonneg _))).sub
        (hG.cont_F.comp hcHi (fun u _ => Set.mem_Ici.mpr (sq_nonneg _))))
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    rw [← integrableOn_Ici_iff_integrableOn_Ioi]
    refine ((integrableOn_exp_neg_Ici hεF).const_mul (2 * CF * CG)).mono'
      (hg_cont.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
    rw [Set.mem_Ici] at hu
    rw [Real.norm_eq_abs, abs_mul]
    have hF' := (hdecF u hu).1
    have hsub : |G (heronLo x u) - G (heronHi x u)| ≤ 2 * CG :=
      le_trans (abs_sub _ _)
        (by linarith [hG_bd_const (heronLo x u) (sq_nonneg _),
          hG_bd_const (heronHi x u) (sq_nonneg _)])
    calc |F u| * |G (heronLo x u) - G (heronHi x u)|
        ≤ (CF * Real.exp (-εF * u)) * (2 * CG) := by gcongr
      _ = 2 * CF * CG * Real.exp (-εF * u) := by ring
  let ψ : ℝ → ℝ := fun y => 2 * (y * p y * q (x - y))
  have hψ_eq : ∀ y : ℝ, 0 < y → 2 * y * g (y ^ 2) = ψ y + ψ (-y) := by
    intro y hy
    have hsq : Real.sqrt (y ^ 2) = y := Real.sqrt_sq (le_of_lt hy)
    have hHi : heronHi x (y ^ 2) = (x + y) ^ 2 := by unfold heronHi; rw [hsq]; ring
    have hLo : heronLo x (y ^ 2) = (x - y) ^ 2 := by unfold heronLo; rw [hsq]; ring
    dsimp only [g, ψ, p, q]
    rw [hHi, hLo]
    simp only [neg_sq, sub_neg_eq_add]
    ring
  obtain ⟨Mq, hMq, hMq_bd⟩ := smooth_p_bound hG
  have hyp_int := smooth_y_mul_p_integrable hF
  have hp_cont : Continuous p := hF.cont_F.comp_continuous (continuous_pow 2) sq_nonneg
  have hq_cont : Continuous q := hG.cont_F.comp_continuous (continuous_pow 2) sq_nonneg
  have hbase_int : Integrable (fun y => y * p y * q (x - y)) :=
    (hyp_int.abs.const_mul Mq).mono'
      ((continuous_id.mul hp_cont).mul
        (hq_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall (fun y => by
        rw [Real.norm_eq_abs, abs_mul]; have := (hMq_bd (x - y)).1
        calc |y * p y| * |q (x - y)| ≤ |y * p y| * Mq := by gcongr
          _ = Mq * |y * p y| := by ring))
  have hψ_int : Integrable ψ := hbase_int.const_mul 2
  have hg_sq_int : IntegrableOn (fun y : ℝ => 2 * y * g (y ^ 2)) (Set.Ioi 0) :=
    ((hψ_int.add hψ_int.comp_neg).integrableOn).congr_fun (fun y hy => (hψ_eq y hy).symm)
      measurableSet_Ioi
  rw [integral_Ioi_comp_sq hg_cont hg_int hg_sq_int,
    setIntegral_congr_fun measurableSet_Ioi hψ_eq, integral_Ioi_add_neg_eq_integral hψ_int]
  rw [integral_const_mul]; ring

private lemma heron_identity_three {F F' F'' G G' G'' : ℝ → ℝ}
    (hF : SmoothHyp F F' F'') (hG : SmoothHyp G G' G'') {x : ℝ} (hx : 0 < x) :
    let p : ℝ → ℝ := fun y => F (y ^ 2)
    let q : ℝ → ℝ := fun z => G (z ^ 2)
    heronInt x (fun u v => heronH x u v * (F u * G'' v + 2 * F' u * G' v + F'' u * G v)) =
      4 * x ^ 3 * (∫ y, p y * q (x - y)) := by
  intro p q
  have hx0 : 0 ≤ x := le_of_lt hx
  rcases hF.decay with ⟨CF, hCF, εF, hεF, hdecF⟩
  rcases hG.decay with ⟨CG, hCG, εG, hεG, hdecG⟩
  set ε := min εF εG
  have hε : 0 < ε := lt_min hεF hεG
  have hF_bd : ∀ t ≥ 0, |F t| ≤ CF * Real.exp (-ε * t) ∧
      |F' t| ≤ CF * Real.exp (-ε * t) ∧ |F'' t| ≤ CF * Real.exp (-ε * t) := by
    intro t ht
    have hle : Real.exp (-εF * t) ≤ Real.exp (-ε * t) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left εF εG])
    have := hdecF t ht
    exact ⟨le_trans this.1 (by gcongr), le_trans this.2.1 (by gcongr),
      le_trans this.2.2 (by gcongr)⟩
  have hG_bd : ∀ t ≥ 0, |G t| ≤ CG * Real.exp (-ε * t) ∧
      |G' t| ≤ CG * Real.exp (-ε * t) ∧ |G'' t| ≤ CG * Real.exp (-ε * t) := by
    intro t ht
    have hle : Real.exp (-εG * t) ≤ Real.exp (-ε * t) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right εF εG])
    have := hdecG t ht
    exact ⟨le_trans this.1 (by gcongr), le_trans this.2.1 (by gcongr),
      le_trans this.2.2 (by gcongr)⟩
  have mk_int : ∀ (A B : ℝ → ℝ), ContinuousOn A (Set.Ici 0) → ContinuousOn B (Set.Ici 0) →
      (∀ u ≥ 0, |A u| ≤ CF * Real.exp (-ε * u)) →
      (∀ v ≥ 0, |B v| ≤ CG * Real.exp (-ε * v)) →
      Integrable ((heronDom x).indicator (fun p : ℝ × ℝ => heronH x p.1 p.2 * (A p.1 * B p.2)))
        ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ)))) := by
    intro A B hA hB hAbd hBbd
    refine heronDom_integrable hx0 ?_ (K := 2 * x ^ 2 * CF * CG) (ε := ε) (by positivity) hε ?_
    · have hcH : ContinuousOn (fun p : ℝ × ℝ => heronH x p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) := by
        unfold heronH; fun_prop
      have hcA : ContinuousOn (fun p : ℝ × ℝ => A p.1) (Set.Ici 0 ×ˢ Set.Ici 0) :=
        hA.comp continuousOn_fst (fun p hp => hp.1)
      have hcB : ContinuousOn (fun p : ℝ × ℝ => B p.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
        hB.comp continuousOn_snd (fun p hp => hp.2)
      exact hcH.mul (hcA.mul hcB)
    · intro u hu v hv hmem
      dsimp only
      have hH_nn := heronH_nonneg_of_mem hx0 hu ((mem_heronDom_iff hx0 hu).mp hmem)
      have hH_le := heronH_le_of_mem hx0 hu ((mem_heronDom_iff hx0 hu).mp hmem)
      rw [abs_mul, abs_mul, abs_of_nonneg hH_nn]
      have h1 := hAbd u hu
      have h2 := hBbd v hv
      calc heronH x u v * (|A u| * |B v|)
          ≤ (2 * x ^ 2 * (1 + u)) * ((CF * Real.exp (-ε * u)) * (CG * Real.exp (-ε * v))) := by
            have : heronH x u v ≤ 2 * x ^ 2 * (1 + u) := by nlinarith
            gcongr
        _ ≤ (2 * x ^ 2 * (1 + u)) * ((CF * Real.exp (-ε * u)) *
              ((1 + v) * (CG * Real.exp (-ε * v)))) := by
            have : CG * Real.exp (-ε * v) ≤ (1 + v) * (CG * Real.exp (-ε * v)) :=
              le_mul_of_one_le_left (by positivity) (by linarith)
            gcongr
        _ = 2 * x ^ 2 * CF * CG * ((1 + u) * Real.exp (-ε * u)) *
              ((1 + v) * Real.exp (-ε * v)) := by ring
  have h1 := mk_int F G'' hF.cont_F hG.cont_F'' (fun u hu => (hF_bd u hu).1)
    (fun v hv => (hG_bd v hv).2.2)
  have h2 := mk_int F' G' hF.cont_F' hG.cont_F' (fun u hu => (hF_bd u hu).2.1)
    (fun v hv => (hG_bd v hv).2.1)
  have h3 := mk_int F'' G hF.cont_F'' hG.cont_F (fun u hu => (hF_bd u hu).2.2)
    (fun v hv => (hG_bd v hv).1)
  have hsplit : heronInt x (fun u v => heronH x u v * (F u * G'' v + 2 * F' u * G' v + F'' u * G v)) =
      (heronInt x (fun u v => heronH x u v * (F u * G'' v)) +
        heronInt x (fun u v => heronH x u v * (F' u * G' v))) +
      (heronInt x (fun u v => heronH x u v * (F'' u * G v)) +
        heronInt x (fun u v => heronH x u v * (F' u * G' v))) := by
    have heq : (fun u v => heronH x u v * (F u * G'' v + 2 * F' u * G' v + F'' u * G v)) =
        (fun u v => (heronH x u v * (F u * G'' v) + heronH x u v * (F' u * G' v)) +
          (heronH x u v * (F'' u * G v) + heronH x u v * (F' u * G' v))) := by ext u v; ring
    have h12 : Integrable ((heronDom x).indicator
        (fun p : ℝ × ℝ => heronH x p.1 p.2 * (F p.1 * G'' p.2) +
          heronH x p.1 p.2 * (F' p.1 * G' p.2)))
        ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ)))) := by
      refine (h1.add h2).congr (Eventually.of_forall (fun p => ?_))
      by_cases h : p ∈ heronDom x <;> simp [h]
    have h32 : Integrable ((heronDom x).indicator
        (fun p : ℝ × ℝ => heronH x p.1 p.2 * (F'' p.1 * G p.2) +
          heronH x p.1 p.2 * (F' p.1 * G' p.2)))
        ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ)))) := by
      refine (h3.add h2).congr (Eventually.of_forall (fun p => ?_))
      by_cases h : p ∈ heronDom x <;> simp [h]
    rw [heq, heronInt_add hx0 h12 h32, heronInt_add hx0 h1 h2, heronInt_add hx0 h3 h2]
  rw [hsplit]
  have hhalf1 := heron_identity_three_half hF hG hx
  have hhalf2 := heron_identity_three_half hG hF hx
  have hswap3 : heronInt x (fun u v => heronH x u v * (F'' u * G v)) =
      heronInt x (fun v u => heronH x v u * (G v * F'' u)) := by
    rw [heronInt_swap hx0 h3]
    unfold heronInt
    refine setIntegral_congr_fun measurableSet_Ici (fun v _ => ?_)
    congr 1; ext u; dsimp only; rw [heronH_symm]; ring
  have hswap2 : heronInt x (fun u v => heronH x u v * (F' u * G' v)) =
      heronInt x (fun v u => heronH x v u * (G' v * F' u)) := by
    rw [heronInt_swap hx0 h2]
    unfold heronInt
    refine setIntegral_congr_fun measurableSet_Ici (fun v _ => ?_)
    congr 1; ext u; dsimp only; rw [heronH_symm]; ring
  rw [hhalf1, hswap3, hswap2, hhalf2]
  have hsub : (∫ z, z * q z * p (x - z)) = ∫ y, (x - y) * p y * q (x - y) := by
    have hs := MeasureTheory.integral_sub_left_eq_self (fun z => z * q z * p (x - z)) volume x
    rw [← hs]
    congr 1; ext y; simp [sub_sub_cancel]; ring
  rw [hsub]
  obtain ⟨Mq, hMq, hMq_bd⟩ := smooth_p_bound hG
  have hp_int := smooth_p_integrable hF
  have hyp_int := smooth_y_mul_p_integrable hF
  have hp_cont : Continuous p := hF.cont_F.comp_continuous (continuous_pow 2) sq_nonneg
  have hq_cont : Continuous q := hG.cont_F.comp_continuous (continuous_pow 2) sq_nonneg
  have hi1 : Integrable (fun y => y * p y * q (x - y)) :=
    (hyp_int.abs.const_mul Mq).mono'
      ((continuous_id.mul hp_cont).mul
        (hq_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall (fun y => by
        rw [Real.norm_eq_abs, abs_mul]; have := (hMq_bd (x - y)).1
        calc |y * p y| * |q (x - y)| ≤ |y * p y| * Mq := by gcongr
          _ = Mq * |y * p y| := by ring))
  have hi0 : Integrable (fun y => p y * q (x - y)) :=
    (hp_int.abs.const_mul Mq).mono'
      (hp_cont.mul (hq_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall (fun y => by
        rw [Real.norm_eq_abs, abs_mul]; have := (hMq_bd (x - y)).1
        calc |p y| * |q (x - y)| ≤ |p y| * Mq := by gcongr
          _ = Mq * |p y| := by ring))
  have hi2 : Integrable (fun y => (x - y) * p y * q (x - y)) := by
    have heq : (fun y => (x - y) * p y * q (x - y)) =
        (fun y => x * (p y * q (x - y)) - y * p y * q (x - y)) := by ext y; ring
    rw [heq]; exact (hi0.const_mul x).sub hi1
  rw [← mul_add, ← integral_add hi1 hi2]
  have hadd : (fun y => y * p y * q (x - y) + (x - y) * p y * q (x - y)) =
      (fun y => x * (p y * q (x - y))) := by ext y; ring
  rw [hadd, integral_const_mul]; ring

private lemma smooth_conv_log_convex {F F' F'' G G' G'' : ℝ → ℝ}
    (hF : SmoothHyp F F' F'') (hG : SmoothHyp G G' G'') :
    ConvexOn ℝ (Set.Ici 0)
      (fun t => Real.log (∫ y, F (y ^ 2) * G ((Real.sqrt t - y) ^ 2))) := by
  let p : ℝ → ℝ := fun y => F (y ^ 2)
  let p' : ℝ → ℝ := fun y => 2 * y * F' (y ^ 2)
  let q : ℝ → ℝ := fun z => G (z ^ 2)
  let q' : ℝ → ℝ := fun z => 2 * z * G' (z ^ 2)
  let r : ℝ → ℝ := fun x => ∫ y, p y * q (x - y)
  let r' : ℝ → ℝ := fun x => ∫ z, p (x - z) * q' z
  let r'' : ℝ → ℝ := fun x => ∫ z, p' (x - z) * q' z
  obtain ⟨hr_deriv, hr'_symm, hr''_deriv, hr_pos⟩ := smooth_conv_derivs hF hG
  -- Core differential inequality: for every x > 0, x * r'' x * r x - x * (r' x)^2 - r' x * r x ≥ 0
  have hdiff_ineq : ∀ x : ℝ, 0 < x →
      0 ≤ x * r'' x * r x - x * (r' x) ^ 2 - r' x * r x := by
    intro x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    rcases hF.decay with ⟨CF, hCF, εF, hεF, hdecF⟩
    rcases hG.decay with ⟨CG, hCG, εG, hεG, hdecG⟩
    set ε := min εF εG
    have hε : 0 < ε := lt_min hεF hεG
    have hF_bd : ∀ t ≥ 0, |F t| ≤ CF * Real.exp (-ε * t) ∧
        |F' t| ≤ CF * Real.exp (-ε * t) ∧ |F'' t| ≤ CF * Real.exp (-ε * t) := by
      intro t ht
      have hle : Real.exp (-εF * t) ≤ Real.exp (-ε * t) :=
        Real.exp_le_exp.mpr (by nlinarith [min_le_left εF εG])
      have := hdecF t ht
      exact ⟨le_trans this.1 (by gcongr), le_trans this.2.1 (by gcongr),
        le_trans this.2.2 (by gcongr)⟩
    have hG_bd : ∀ t ≥ 0, |G t| ≤ CG * Real.exp (-ε * t) ∧
        |G' t| ≤ CG * Real.exp (-ε * t) ∧ |G'' t| ≤ CG * Real.exp (-ε * t) := by
      intro t ht
      have hle : Real.exp (-εG * t) ≤ Real.exp (-ε * t) :=
        Real.exp_le_exp.mpr (by nlinarith [min_le_right εF εG])
      have := hdecG t ht
      exact ⟨le_trans this.1 (by gcongr), le_trans this.2.1 (by gcongr),
        le_trans this.2.2 (by gcongr)⟩
    have hI1 : heronInt x (fun u v => heronH x u v * (F'' u * G'' v)) = x * r'' x - r' x := by
      have := heron_identity_one hF hG hx
      simpa [mul_assoc, r', r'', p, p', q'] using this
    have hI2 : heronInt x (fun u v => heronH x u v * ((-F' u) * G'' v + (-G' v) * F'' u)) =
        -2 * x ^ 2 * r' x := by
      rw [heron_identity_two hF hG hx, ← hr'_symm x]
    have hI3 : heronInt x (fun u v => heronH x u v * (F u * G'' v + 2 * F' u * G' v + F'' u * G v)) =
        4 * x ^ 3 * r x := heron_identity_three hF hG hx
    have mk_int : ∀ (Φ : ℝ → ℝ → ℝ), ContinuousOn (fun q : ℝ × ℝ => Φ q.1 q.2) (Set.Ici 0 ×ˢ Set.Ici 0) →
        ∀ K ≥ 0, (∀ u ≥ 0, ∀ v ≥ 0, |Φ u v| ≤ K * Real.exp (-ε * u) * Real.exp (-ε * v)) →
        Integrable ((heronDom x).indicator (fun q : ℝ × ℝ => heronH x q.1 q.2 * Φ q.1 q.2))
          ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ)))) := by
      intro Φ hΦc K hK hΦbd
      refine heronDom_integrable hx0 ?_ (K := 2 * x ^ 2 * K) (ε := ε) (by positivity) hε ?_
      · have hcH : ContinuousOn (fun q : ℝ × ℝ => heronH x q.1 q.2) (Set.Ici 0 ×ˢ Set.Ici 0) := by
          unfold heronH; fun_prop
        exact hcH.mul hΦc
      · intro u hu v hv hmem
        dsimp only
        have hH_nn := heronH_nonneg_of_mem hx0 hu ((mem_heronDom_iff hx0 hu).mp hmem)
        have hH_le := heronH_le_of_mem hx0 hu ((mem_heronDom_iff hx0 hu).mp hmem)
        rw [abs_mul, abs_of_nonneg hH_nn]
        have h1 := hΦbd u hu v hv
        calc heronH x u v * |Φ u v|
            ≤ (2 * x ^ 2 * (1 + u)) * (K * Real.exp (-ε * u) * Real.exp (-ε * v)) := by
              have : heronH x u v ≤ 2 * x ^ 2 * (1 + u) := by nlinarith
              gcongr
          _ ≤ (2 * x ^ 2 * (1 + u)) * (K * Real.exp (-ε * u) * ((1 + v) * Real.exp (-ε * v))) := by
              have : Real.exp (-ε * v) ≤ (1 + v) * Real.exp (-ε * v) := by
                nlinarith [Real.exp_pos (-ε * v)]
              gcongr
          _ = 2 * x ^ 2 * K * ((1 + u) * Real.exp (-ε * u)) *
                ((1 + v) * Real.exp (-ε * v)) := by ring
    have hcF1 : ContinuousOn (fun q : ℝ × ℝ => F q.1) (Set.Ici 0 ×ˢ Set.Ici 0) :=
      hF.cont_F.comp continuousOn_fst (fun q hq => hq.1)
    have hcF2 : ContinuousOn (fun q : ℝ × ℝ => F' q.1) (Set.Ici 0 ×ˢ Set.Ici 0) :=
      hF.cont_F'.comp continuousOn_fst (fun q hq => hq.1)
    have hcF3 : ContinuousOn (fun q : ℝ × ℝ => F'' q.1) (Set.Ici 0 ×ˢ Set.Ici 0) :=
      hF.cont_F''.comp continuousOn_fst (fun q hq => hq.1)
    have hcG1 : ContinuousOn (fun q : ℝ × ℝ => G q.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
      hG.cont_F.comp continuousOn_snd (fun q hq => hq.2)
    have hcG2 : ContinuousOn (fun q : ℝ × ℝ => G' q.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
      hG.cont_F'.comp continuousOn_snd (fun q hq => hq.2)
    have hcG3 : ContinuousOn (fun q : ℝ × ℝ => G'' q.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
      hG.cont_F''.comp continuousOn_snd (fun q hq => hq.2)
    have hi1 := mk_int (fun u v => F'' u * G'' v) (hcF3.mul hcG3)
      (CF * CG) (by positivity) (fun u hu v hv => by
        rw [abs_mul]; have := (hF_bd u hu).2.2; have := (hG_bd v hv).2.2
        calc |F'' u| * |G'' v| ≤ (CF * Real.exp (-ε * u)) * (CG * Real.exp (-ε * v)) := by gcongr
          _ = CF * CG * Real.exp (-ε * u) * Real.exp (-ε * v) := by ring)
    have hi2 := mk_int (fun u v => (-F' u) * G'' v + (-G' v) * F'' u)
      ((hcF2.neg.mul hcG3).add (hcG2.neg.mul hcF3))
      (2 * CF * CG) (by positivity) (fun u hu v hv => by
        have h1 := (hF_bd u hu).2.1; have h2 := (hG_bd v hv).2.2
        have h3 := (hG_bd v hv).2.1; have h4 := (hF_bd u hu).2.2
        have ha1 : |(-F' u) * G'' v| ≤ CF * CG * Real.exp (-ε * u) * Real.exp (-ε * v) := by
          rw [abs_mul, abs_neg]
          calc |F' u| * |G'' v| ≤ (CF * Real.exp (-ε * u)) * (CG * Real.exp (-ε * v)) := by gcongr
            _ = CF * CG * Real.exp (-ε * u) * Real.exp (-ε * v) := by ring
        have ha2 : |(-G' v) * F'' u| ≤ CF * CG * Real.exp (-ε * u) * Real.exp (-ε * v) := by
          rw [abs_mul, abs_neg]
          calc |G' v| * |F'' u| ≤ (CG * Real.exp (-ε * v)) * (CF * Real.exp (-ε * u)) := by gcongr
            _ = CF * CG * Real.exp (-ε * u) * Real.exp (-ε * v) := by ring
        have hsum : CF * CG * Real.exp (-ε * u) * Real.exp (-ε * v) +
            CF * CG * Real.exp (-ε * u) * Real.exp (-ε * v) =
            2 * CF * CG * Real.exp (-ε * u) * Real.exp (-ε * v) := by ring
        linarith [abs_add_le ((-F' u) * G'' v) ((-G' v) * F'' u)])
    have hi3 := mk_int (fun u v => F u * G'' v + 2 * F' u * G' v + F'' u * G v)
      (((hcF1.mul hcG3).add ((continuousOn_const.mul hcF2).mul hcG2)).add (hcF3.mul hcG1))
      (4 * CF * CG) (by positivity) (fun u hu v hv => by
        have hF1 := (hF_bd u hu).1; have hF2 := (hF_bd u hu).2.1; have hF3 := (hF_bd u hu).2.2
        have hG1 := (hG_bd v hv).1; have hG2 := (hG_bd v hv).2.1; have hG3 := (hG_bd v hv).2.2
        have ha1 : |F u * G'' v| ≤ CF * CG * Real.exp (-ε * u) * Real.exp (-ε * v) := by
          rw [abs_mul]
          calc |F u| * |G'' v| ≤ (CF * Real.exp (-ε * u)) * (CG * Real.exp (-ε * v)) := by gcongr
            _ = CF * CG * Real.exp (-ε * u) * Real.exp (-ε * v) := by ring
        have ha2 : |2 * F' u * G' v| ≤ 2 * CF * CG * Real.exp (-ε * u) * Real.exp (-ε * v) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc 2 * |F' u| * |G' v| ≤ 2 * (CF * Real.exp (-ε * u)) * (CG * Real.exp (-ε * v)) := by gcongr
            _ = 2 * CF * CG * Real.exp (-ε * u) * Real.exp (-ε * v) := by ring
        have ha3 : |F'' u * G v| ≤ CF * CG * Real.exp (-ε * u) * Real.exp (-ε * v) := by
          rw [abs_mul]
          calc |F'' u| * |G v| ≤ (CF * Real.exp (-ε * u)) * (CG * Real.exp (-ε * v)) := by gcongr
            _ = CF * CG * Real.exp (-ε * u) * Real.exp (-ε * v) := by ring
        have ht1 := abs_add_le (F u * G'' v + 2 * F' u * G' v) (F'' u * G v)
        have ht2 := abs_add_le (F u * G'' v) (2 * F' u * G' v)
        have hsum : CF * CG * Real.exp (-ε * u) * Real.exp (-ε * v) +
            2 * CF * CG * Real.exp (-ε * u) * Real.exp (-ε * v) +
            CF * CG * Real.exp (-ε * u) * Real.exp (-ε * v) =
            4 * CF * CG * Real.exp (-ε * u) * Real.exp (-ε * v) := by ring
        linarith)
    have hquad : ∀ s : ℝ,
        0 ≤ (x * r'' x - r' x) * s ^ 2 + 2 * (-2 * x ^ 2 * r' x) * s + 4 * x ^ 3 * r x := by
      intro s
      have hnonneg : 0 ≤ heronInt x (fun u v =>
          s ^ 2 * (heronH x u v * (F'' u * G'' v)) +
            (2 * s * (heronH x u v * ((-F' u) * G'' v + (-G' v) * F'' u)) +
              heronH x u v * (F u * G'' v + 2 * F' u * G' v + F'' u * G v))) := by
        refine heronInt_nonneg hx0 (fun u hu v hv => ?_)
        have hH := heronH_nonneg_of_mem hx0 hu hv
        have hv0 : 0 ≤ v := le_trans (heronLo_nonneg x u) hv.1
        have hF'' := hF.pos_F'' u hu
        have hG'' := hG.pos_F'' v hv0
        have hlcF := hF.log_conv u hu
        have hlcG := hG.log_conv v hv0
        have hbr : 0 ≤ s ^ 2 * (F'' u * G'' v) + 2 * s * ((-F' u) * G'' v + (-G' v) * F'' u) +
            (F u * G'' v + 2 * F' u * G' v + F'' u * G v) := by
          have hid : F'' u * G'' v * (s ^ 2 * (F'' u * G'' v) +
              2 * s * ((-F' u) * G'' v + (-G' v) * F'' u) +
              (F u * G'' v + 2 * F' u * G' v + F'' u * G v)) =
              (s * F'' u * G'' v - F' u * G'' v - F'' u * G' v) ^ 2 +
                (F u * F'' u - (F' u) ^ 2) * (G'' v) ^ 2 +
                (G v * G'' v - (G' v) ^ 2) * (F'' u) ^ 2 := by ring
          have hrhs : 0 ≤ (s * F'' u * G'' v - F' u * G'' v - F'' u * G' v) ^ 2 +
              (F u * F'' u - (F' u) ^ 2) * (G'' v) ^ 2 +
              (G v * G'' v - (G' v) ^ 2) * (F'' u) ^ 2 := by
            have h1 : 0 ≤ (F u * F'' u - (F' u) ^ 2) * (G'' v) ^ 2 :=
              mul_nonneg (by linarith) (sq_nonneg _)
            have h2 : 0 ≤ (G v * G'' v - (G' v) ^ 2) * (F'' u) ^ 2 :=
              mul_nonneg (by linarith) (sq_nonneg _)
            linarith [sq_nonneg (s * F'' u * G'' v - F' u * G'' v - F'' u * G' v)]
          have hpos : 0 < F'' u * G'' v := mul_pos hF'' hG''
          exact nonneg_of_mul_nonneg_right (hid ▸ hrhs) hpos
        have hfact : s ^ 2 * (heronH x u v * (F'' u * G'' v)) +
            (2 * s * (heronH x u v * ((-F' u) * G'' v + (-G' v) * F'' u)) +
              heronH x u v * (F u * G'' v + 2 * F' u * G' v + F'' u * G v)) =
            heronH x u v * (s ^ 2 * (F'' u * G'' v) +
              2 * s * ((-F' u) * G'' v + (-G' v) * F'' u) +
              (F u * G'' v + 2 * F' u * G' v + F'' u * G v)) := by ring
        rw [hfact]
        exact mul_nonneg hH hbr
      have hi1s : Integrable ((heronDom x).indicator
          (fun q : ℝ × ℝ => s ^ 2 * (heronH x q.1 q.2 * (F'' q.1 * G'' q.2))))
          ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ)))) := by
        refine (hi1.const_mul (s ^ 2)).congr (Eventually.of_forall (fun q => ?_))
        by_cases h : q ∈ heronDom x <;> simp [h]
      have hi2s : Integrable ((heronDom x).indicator
          (fun q : ℝ × ℝ => 2 * s * (heronH x q.1 q.2 * ((-F' q.1) * G'' q.2 + (-G' q.2) * F'' q.1))))
          ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ)))) := by
        refine (hi2.const_mul (2 * s)).congr (Eventually.of_forall (fun q => ?_))
        by_cases h : q ∈ heronDom x <;> simp [h]
      have hi23 : Integrable ((heronDom x).indicator
          (fun q : ℝ × ℝ => 2 * s * (heronH x q.1 q.2 * ((-F' q.1) * G'' q.2 + (-G' q.2) * F'' q.1)) +
            heronH x q.1 q.2 * (F q.1 * G'' q.2 + 2 * F' q.1 * G' q.2 + F'' q.1 * G q.2)))
          ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ)))) := by
        refine (hi2s.add hi3).congr (Eventually.of_forall (fun q => ?_))
        by_cases h : q ∈ heronDom x <;> simp [h]
      rw [heronInt_add hx0 hi1s hi23, heronInt_add hx0 hi2s hi3,
        heronInt_const_mul, heronInt_const_mul, hI1, hI2, hI3] at hnonneg
      have heq : s ^ 2 * (x * r'' x - r' x) + (2 * s * (-2 * x ^ 2 * r' x) + 4 * x ^ 3 * r x) =
          (x * r'' x - r' x) * s ^ 2 + 2 * (-2 * x ^ 2 * r' x) * s + 4 * x ^ 3 * r x := by ring
      linarith
    have hdisc := quadratic_discriminant_le hquad
    have h4x3 : 0 < 4 * x ^ 3 := by positivity
    have hfac : 0 ≤ (4 * x ^ 3) * (x * r'' x * r x - x * (r' x) ^ 2 - r' x * r x) := by
      have heq : (4 * x ^ 3) * (x * r'' x * r x - x * (r' x) ^ 2 - r' x * r x) =
          (x * r'' x - r' x) * (4 * x ^ 3 * r x) - (-2 * x ^ 2 * r' x) ^ 2 := by ring
      linarith
    exact nonneg_of_mul_nonneg_right hfac h4x3
  -- Deduce MonotoneOn (fun x => r' x / (x * r x)) (Set.Ioi 0)
  let s : ℝ → ℝ := fun x => r' x / (x * r x)
  have hs_mono : MonotoneOn s (Set.Ioi 0) := by
    refine monotoneOn_Ioi_of_hasDerivAt_nonneg
      (s' := fun x => (x * r'' x * r x - x * (r' x) ^ 2 - r' x * r x) / (x * r x) ^ 2) ?_ ?_
    · intro x hx
      have hxr : x * r x ≠ 0 := ne_of_gt (mul_pos hx (hr_pos x))
      have hden : HasDerivAt (fun x => x * r x) (1 * r x + x * r' x) x :=
        (hasDerivAt_id x).mul (hr_deriv x)
      have hd : HasDerivAt s
          ((r'' x * (x * r x) - r' x * (1 * r x + x * r' x)) / (x * r x) ^ 2) x :=
        (hr''_deriv x).div hden hxr
      have heq : (r'' x * (x * r x) - r' x * (1 * r x + x * r' x)) / (x * r x) ^ 2 =
          (x * r'' x * r x - x * (r' x) ^ 2 - r' x * r x) / (x * r x) ^ 2 := by ring
      rwa [heq] at hd
    · intro x hx
      exact div_nonneg (hdiff_ineq x hx) (sq_nonneg _)
  -- Deduce ConvexOn on Ioi 0, then upgrade to Ici 0 by continuity
  let φ : ℝ → ℝ := fun t => Real.log (r (Real.sqrt t))
  have hφ_deriv : ∀ t : ℝ, 0 < t → HasDerivAt φ ((1 / 2) * s (Real.sqrt t)) t := by
    intro t ht
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hrt : r (Real.sqrt t) ≠ 0 := ne_of_gt (hr_pos (Real.sqrt t))
    have hd1 : HasDerivAt (fun t => r (Real.sqrt t))
        (r' (Real.sqrt t) * (1 / (2 * Real.sqrt t))) t :=
      (hr_deriv (Real.sqrt t)).comp t (Real.hasDerivAt_sqrt (ne_of_gt ht))
    have hd2 : HasDerivAt φ
        (r' (Real.sqrt t) * (1 / (2 * Real.sqrt t)) / r (Real.sqrt t)) t :=
      hd1.log hrt
    have heq : r' (Real.sqrt t) * (1 / (2 * Real.sqrt t)) / r (Real.sqrt t) =
        (1 / 2) * s (Real.sqrt t) := by
      dsimp only [s]
      have hst_ne : Real.sqrt t ≠ 0 := ne_of_gt hst
      field_simp
    rwa [heq] at hd2
  have hφ'_mono : MonotoneOn (fun t => (1 / 2) * s (Real.sqrt t)) (Set.Ioi 0) := by
    intro t₁ ht₁ t₂ ht₂ h12
    rw [Set.mem_Ioi] at ht₁ ht₂
    have hs12 : s (Real.sqrt t₁) ≤ s (Real.sqrt t₂) :=
      hs_mono (Set.mem_Ioi.mpr (Real.sqrt_pos.mpr ht₁))
        (Set.mem_Ioi.mpr (Real.sqrt_pos.mpr ht₂)) (Real.sqrt_le_sqrt h12)
    linarith
  have hconv_Ioi : ConvexOn ℝ (Set.Ioi 0) φ :=
    convexOn_Ioi_of_hasDerivAt_monotoneOn hφ_deriv hφ'_mono
  have hr_cont : Continuous r := continuous_iff_continuousAt.mpr (fun x => (hr_deriv x).continuousAt)
  have hφ_cont : ContinuousOn φ (Set.Ici 0) := fun t _ =>
    ((hr_cont.comp Real.continuous_sqrt).continuousAt.log (ne_of_gt (hr_pos (Real.sqrt t)))).continuousWithinAt
  exact convexOn_Ici_of_convexOn_Ioi hconv_Ioi hφ_cont

/-! ### Section 3: C2 polynomial mollifier smoothing -/

private noncomputable def bump (s : ℝ) : ℝ :=
  if 0 ≤ s ∧ s ≤ 1 then 140 * s ^ 3 * (1 - s) ^ 3 else 0

private noncomputable def bump' (s : ℝ) : ℝ :=
  if 0 ≤ s ∧ s ≤ 1 then 420 * s ^ 2 * (1 - s) ^ 2 * (1 - 2 * s) else 0

private noncomputable def bump'' (s : ℝ) : ℝ :=
  if 0 ≤ s ∧ s ≤ 1 then 840 * s * (1 - s) * (1 - 5 * s + 5 * s ^ 2) else 0

private lemma bump_nonneg (s : ℝ) : 0 ≤ bump s := by
  unfold bump
  split_ifs with h
  · have h1 : 0 ≤ 1 - s := by linarith [h.2]
    have := h.1
    positivity
  · exact le_rfl

private lemma bump_eq_zero_of_not_mem {s : ℝ} (h : ¬(0 ≤ s ∧ s ≤ 1)) : bump s = 0 := by
  unfold bump; exact if_neg h

private lemma bump'_eq_zero_of_not_mem {s : ℝ} (h : ¬(0 ≤ s ∧ s ≤ 1)) : bump' s = 0 := by
  unfold bump'; exact if_neg h

private lemma bump''_eq_zero_of_not_mem {s : ℝ} (h : ¬(0 ≤ s ∧ s ≤ 1)) : bump'' s = 0 := by
  unfold bump''; exact if_neg h

private lemma bump_integral : (∫ s in (0 : ℝ)..1, bump s) = 1 := by
  have heq : (∫ s in (0 : ℝ)..1, bump s) =
      ∫ s in (0 : ℝ)..1, (140 * s ^ 3 * (1 - s) ^ 3 : ℝ) := by
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at hs
    simp [bump, hs.1, hs.2]
  rw [heq]
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => 35 * s ^ 4 - 84 * s ^ 5 + 70 * s ^ 6 - 20 * s ^ 7)
        (140 * s ^ 3 * (1 - s) ^ 3) s := by
    intro s _
    have h1 := ((((hasDerivAt_pow 4 s).const_mul 35).sub ((hasDerivAt_pow 5 s).const_mul 84)).add
      ((hasDerivAt_pow 6 s).const_mul 70)).sub ((hasDerivAt_pow 7 s).const_mul 20)
    have heq : 35 * ((4 : ℕ) * s ^ (4 - 1)) - 84 * ((5 : ℕ) * s ^ (5 - 1)) +
        70 * ((6 : ℕ) * s ^ (6 - 1)) - 20 * ((7 : ℕ) * s ^ (7 - 1)) =
        140 * s ^ 3 * (1 - s) ^ 3 := by
      simp only [Nat.cast_ofNat, Nat.reduceSub]
      ring
    rwa [heq] at h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous (fun s : ℝ => 140 * s ^ 3 * (1 - s) ^ 3)).intervalIntegrable 0 1)]
  norm_num

private lemma hasDerivAt_piecewise_unit {P P' : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt P (P' t) t) (hP0 : P 0 = 0) (hP1 : P 1 = 0)
    (hP'0 : P' 0 = 0) (hP'1 : P' 1 = 0) (s : ℝ) :
    HasDerivAt (fun t : ℝ => if 0 ≤ t ∧ t ≤ 1 then P t else 0)
      (if 0 ≤ s ∧ s ≤ 1 then P' s else 0) s := by
  let f : ℝ → ℝ := fun t => if 0 ≤ t ∧ t ≤ 1 then P t else 0
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · have hev : f =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [gt_mem_nhds hlt] with t ht
      have ht' : t < 0 := ht
      simp [f, not_le.mpr ht']
    have hval : (if 0 ≤ s ∧ s ≤ 1 then P' s else 0) = 0 := if_neg (fun h => by linarith [h.1])
    rw [hval]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · have hval : (if (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 then P' 0 else 0) = 0 := by simp [hP'0]
    rw [hval]
    have hf0 : f 0 = 0 := by simp [f, hP0]
    have hL : HasDerivWithinAt f 0 (Set.Iic 0) 0 := by
      have hev : f =ᶠ[𝓝[Set.Iic 0] 0] fun _ => 0 := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : t ≤ 0 := ht
        rcases eq_or_lt_of_le ht' with rfl | hlt
        · exact hf0
        · simp [f, not_le.mpr hlt]
      exact (hasDerivWithinAt_const 0 (Set.Iic 0) (0 : ℝ)).congr_of_eventuallyEq hev hf0
    have hR : HasDerivWithinAt f 0 (Set.Ici 0) 0 := by
      have hev : f =ᶠ[𝓝[Set.Ici 0] 0] P := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
          self_mem_nhdsWithin] with t ht1 ht0
        have ht1' : t < 1 := ht1
        have ht0' : 0 ≤ t := ht0
        simp [f, ht0', le_of_lt ht1']
      have hp0 := (hd 0).hasDerivWithinAt (s := Set.Ici 0)
      rw [hP'0] at hp0
      exact hp0.congr_of_eventuallyEq hev (by simp [f])
    have hu := hL.union hR
    rw [Set.Iic_union_Ici] at hu
    exact hasDerivWithinAt_univ.mp hu
  · rcases lt_trichotomy s 1 with hlt1 | rfl | hgt1
    · have hev : f =ᶠ[𝓝 s] P := by
        filter_upwards [Ioo_mem_nhds hgt hlt1] with t ht
        simp [f, le_of_lt ht.1, le_of_lt ht.2]
      have hval : (if 0 ≤ s ∧ s ≤ 1 then P' s else 0) = P' s :=
        if_pos ⟨le_of_lt hgt, le_of_lt hlt1⟩
      rw [hval]
      exact (hd s).congr_of_eventuallyEq hev
    · have hval : (if (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 then P' 1 else 0) = 0 := by simp [hP'1]
      rw [hval]
      have hf1 : f 1 = 0 := by simp [f, hP1]
      have hL : HasDerivWithinAt f 0 (Set.Iic 1) 1 := by
        have hev : f =ᶠ[𝓝[Set.Iic 1] 1] P := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
            self_mem_nhdsWithin] with t ht0 ht1
          have ht0' : 0 < t := ht0
          have ht1' : t ≤ 1 := ht1
          simp [f, le_of_lt ht0', ht1']
        have hp1 := (hd 1).hasDerivWithinAt (s := Set.Iic 1)
        rw [hP'1] at hp1
        exact hp1.congr_of_eventuallyEq hev (by simp [f])
      have hR : HasDerivWithinAt f 0 (Set.Ici 1) 1 := by
        have hev : f =ᶠ[𝓝[Set.Ici 1] 1] fun _ => 0 := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht' : 1 ≤ t := ht
          rcases eq_or_lt_of_le ht' with rfl | hgt'
          · exact hf1
          · simp [f, not_le.mpr hgt']
        exact (hasDerivWithinAt_const 1 (Set.Ici 1) (0 : ℝ)).congr_of_eventuallyEq hev hf1
      have hu := hL.union hR
      rw [Set.Iic_union_Ici] at hu
      exact hasDerivWithinAt_univ.mp hu
    · have hev : f =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [lt_mem_nhds hgt1] with t ht
        have ht' : 1 < t := ht
        simp [f, not_le.mpr ht']
      have hval : (if 0 ≤ s ∧ s ≤ 1 then P' s else 0) = 0 := if_neg (fun h => by linarith [h.2])
      rw [hval]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_bump (s : ℝ) : HasDerivAt bump (bump' s) s := by
  have hpoly : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 140 * t ^ 3 * (1 - t) ^ 3)
      (420 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => 140 * t ^ 3 * (1 - t) ^ 3)
        (140 * ((3 : ℕ) * t ^ (3 - 1)) * (1 - t) ^ 3 +
          140 * t ^ 3 * ((3 : ℕ) * (1 - t) ^ (3 - 1) * (0 - 1))) t :=
      ((hasDerivAt_pow 3 t).const_mul 140).mul
        ((hasDerivAt_pow 3 (1 - t)).comp t ((hasDerivAt_const t 1).sub (hasDerivAt_id t)))
    have heq : 140 * ((3 : ℕ) * t ^ (3 - 1)) * (1 - t) ^ 3 +
        140 * t ^ 3 * ((3 : ℕ) * (1 - t) ^ (3 - 1) * (0 - 1)) =
        420 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t) := by
      simp only [Nat.cast_ofNat, Nat.reduceSub]
      ring
    rwa [heq] at h1
  exact hasDerivAt_piecewise_unit hpoly (by norm_num) (by norm_num) (by norm_num) (by norm_num) s

private lemma hasDerivAt_bump' (s : ℝ) : HasDerivAt bump' (bump'' s) s := by
  have hpoly : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 420 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t))
      (840 * t * (1 - t) * (1 - 5 * t + 5 * t ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => 420 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t))
        ((420 * (2 * t) * (1 - t) ^ 2 + 420 * t ^ 2 * (2 * (1 - t) * (0 - 1))) * (1 - 2 * t) +
          420 * t ^ 2 * (1 - t) ^ 2 * (0 - 2 * 1)) t :=
      (((hasDerivAt_sq t).const_mul 420).mul
        ((hasDerivAt_sq (1 - t)).comp t ((hasDerivAt_const t 1).sub (hasDerivAt_id t)))).mul
        ((hasDerivAt_const t 1).sub ((hasDerivAt_id t).const_mul 2))
    have heq : (420 * (2 * t) * (1 - t) ^ 2 + 420 * t ^ 2 * (2 * (1 - t) * (0 - 1))) * (1 - 2 * t) +
        420 * t ^ 2 * (1 - t) ^ 2 * (0 - 2 * 1) =
        840 * t * (1 - t) * (1 - 5 * t + 5 * t ^ 2) := by
      ring
    rwa [heq] at h1
  exact hasDerivAt_piecewise_unit hpoly (by norm_num) (by norm_num) (by norm_num) (by norm_num) s

private lemma continuous_bump : Continuous bump :=
  continuous_iff_continuousAt.mpr (fun s => (hasDerivAt_bump s).continuousAt)

private lemma continuous_bump' : Continuous bump' :=
  continuous_iff_continuousAt.mpr (fun s => (hasDerivAt_bump' s).continuousAt)

private lemma continuous_bump'' : Continuous bump'' := by
  rw [continuous_iff_continuousAt]
  intro s
  have hpoly : Continuous (fun t : ℝ => 840 * t * (1 - t) * (1 - 5 * t + 5 * t ^ 2)) := by fun_prop
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · have hev : bump'' =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [gt_mem_nhds hlt] with t ht
      have ht' : t < 0 := ht
      exact bump''_eq_zero_of_not_mem (fun h => by linarith [h.1])
    exact (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) s).congr hev.symm
  · have hL : ContinuousWithinAt bump'' (Set.Iic 0) 0 := by
      have hev : bump'' =ᶠ[𝓝[Set.Iic 0] 0] fun _ => 0 := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : t ≤ 0 := ht
        rcases eq_or_lt_of_le ht' with rfl | hlt
        · simp [bump'']
        · exact bump''_eq_zero_of_not_mem (fun h => by linarith [h.1])
      exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [bump''])
    have hR : ContinuousWithinAt bump'' (Set.Ici 0) 0 := by
      have hev : bump'' =ᶠ[𝓝[Set.Ici 0] 0] fun t => 840 * t * (1 - t) * (1 - 5 * t + 5 * t ^ 2) := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
          self_mem_nhdsWithin] with t ht1 ht0
        have ht1' : t < 1 := ht1
        have ht0' : 0 ≤ t := ht0
        simp [bump'', ht0', le_of_lt ht1']
      exact hpoly.continuousAt.continuousWithinAt.congr_of_eventuallyEq hev (by simp [bump''])
    have hu := hL.union hR
    rw [Set.Iic_union_Ici, ContinuousWithinAt, nhdsWithin_univ] at hu
    exact hu
  · rcases lt_trichotomy s 1 with hlt1 | rfl | hgt1
    · have hev : bump'' =ᶠ[𝓝 s] fun t => 840 * t * (1 - t) * (1 - 5 * t + 5 * t ^ 2) := by
        filter_upwards [Ioo_mem_nhds hgt hlt1] with t ht
        simp [bump'', le_of_lt ht.1, le_of_lt ht.2]
      exact hpoly.continuousAt.congr hev.symm
    · have hL : ContinuousWithinAt bump'' (Set.Iic 1) 1 := by
        have hev : bump'' =ᶠ[𝓝[Set.Iic 1] 1] fun t => 840 * t * (1 - t) * (1 - 5 * t + 5 * t ^ 2) := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
            self_mem_nhdsWithin] with t ht0 ht1
          have ht0' : 0 < t := ht0
          have ht1' : t ≤ 1 := ht1
          simp [bump'', le_of_lt ht0', ht1']
        exact hpoly.continuousAt.continuousWithinAt.congr_of_eventuallyEq hev (by simp [bump''])
      have hR : ContinuousWithinAt bump'' (Set.Ici 1) 1 := by
        have hev : bump'' =ᶠ[𝓝[Set.Ici 1] 1] fun _ => 0 := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht' : 1 ≤ t := ht
          rcases eq_or_lt_of_le ht' with rfl | hgt'
          · simp [bump'']
          · exact bump''_eq_zero_of_not_mem (fun h => by linarith [h.2])
        exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [bump''])
      have hu := hL.union hR
      rw [Set.Iic_union_Ici, ContinuousWithinAt, nhdsWithin_univ] at hu
      exact hu
    · have hev : bump'' =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [lt_mem_nhds hgt1] with t ht
        have ht' : 1 < t := ht
        exact bump''_eq_zero_of_not_mem (fun h => by linarith [h.2])
      exact (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) s).congr hev.symm

private lemma bump'_integral : (∫ s in (0 : ℝ)..1, bump' s) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_bump s)
    (continuous_bump'.intervalIntegrable 0 1)]
  simp [bump]

private lemma bump''_integral : (∫ s in (0 : ℝ)..1, bump'' s) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_bump' s)
    (continuous_bump''.intervalIntegrable 0 1)]
  simp [bump']

private lemma bump'_abs_le (s : ℝ) : |bump' s| ≤ 420 := by
  unfold bump'
  split_ifs with h
  · have h0 : 0 ≤ s := h.1
    have h1 : s ≤ 1 := h.2
    have h1s : 0 ≤ 1 - s := by linarith
    have hs2 : s ^ 2 ≤ 1 := by nlinarith
    have h1s2 : (1 - s) ^ 2 ≤ 1 := by nlinarith
    have h2s : |1 - 2 * s| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hprod : 420 * s ^ 2 * (1 - s) ^ 2 ≤ 420 := by
      have : s ^ 2 * (1 - s) ^ 2 ≤ 1 := by nlinarith
      linarith
    have hmul := mul_le_mul hprod h2s (abs_nonneg _) (by norm_num)
    linarith
  · simp

private lemma bump''_abs_le (s : ℝ) : |bump'' s| ≤ 8400 := by
  unfold bump''
  split_ifs with h
  · have h0 : 0 ≤ s := h.1
    have h1 : s ≤ 1 := h.2
    have h1s : 0 ≤ 1 - s := by linarith
    have hprod : 840 * s * (1 - s) ≤ 840 := by nlinarith
    have hq : |1 - 5 * s + 5 * s ^ 2| ≤ 10 := by
      rw [abs_le]; constructor <;> nlinarith
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hmul := mul_le_mul hprod hq (abs_nonneg _) (by norm_num)
    linarith
  · simp

/-! ### Section 4: Properties of general InClass densities and mollification -/

private lemma inClass_f_antitone {p : ℝ → ℝ}
    (hp_int : Integrable p) (hp_pos : ∀ x, 0 < p x) (_hp_even : Function.Even p)
    (hp_conv : ConvexOn ℝ (Set.Ici 0) (fun x => Real.log (p (Real.sqrt x)))) :
    AntitoneOn (fun x => Real.log (p (Real.sqrt x))) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ h12
  rw [Set.mem_Ici] at ht₁ ht₂
  by_contra hlt
  push Not at hlt
  have ht12 : t₁ < t₂ := lt_of_le_of_ne h12 (fun h => by subst h; exact lt_irrefl _ hlt)
  set f := fun x => Real.log (p (Real.sqrt x))
  have hge : ∀ t, t₂ ≤ t → f t₂ ≤ f t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | htgt
    · exact le_rfl
    · have hd : 0 < t - t₁ := by linarith
      have hd_ne : t - t₁ ≠ 0 := ne_of_gt hd
      set a := (t - t₂) / (t - t₁)
      set b := (t₂ - t₁) / (t - t₁)
      have ha : 0 ≤ a := div_nonneg (by linarith) (le_of_lt hd)
      have hb : 0 < b := div_pos (by linarith) hd
      have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
      have hcomb : a • t₁ + b • t = t₂ := by
        simp only [smul_eq_mul, a, b]; field_simp; ring
      have hcv := hp_conv.2 (Set.mem_Ici.mpr ht₁) (Set.mem_Ici.mpr (le_trans ht₂ ht))
        ha (le_of_lt hb) hab
      rw [hcomb] at hcv
      simp only [smul_eq_mul] at hcv
      have hlt_a : f t₂ < a * f t₂ + b * f t := by
        have ha' : 0 < a := div_pos (by linarith) hd
        nlinarith
      have hsum_eq : a * f t₂ + b * f t₂ = f t₂ := by
        calc a * f t₂ + b * f t₂ = (a + b) * f t₂ := by ring
          _ = f t₂ := by rw [hab, one_mul]
      have hblt : b * f t₂ < b * f t := by linarith
      exact le_of_lt (lt_of_mul_lt_mul_left hblt (le_of_lt hb))
  have hconst : ∀ y ≥ Real.sqrt t₂, Real.exp (f t₂) ≤ p y := by
    intro y hy
    have hy0 : 0 ≤ y := le_trans (Real.sqrt_nonneg t₂) hy
    have hsq : t₂ ≤ y ^ 2 := by
      calc t₂ = Real.sqrt t₂ ^ 2 := (Real.sq_sqrt ht₂).symm
        _ ≤ y ^ 2 := by nlinarith [Real.sqrt_nonneg t₂]
    have hpy : p y = Real.exp (f (y ^ 2)) := by
      dsimp only [f]
      rw [Real.sqrt_sq hy0, Real.exp_log (hp_pos y)]
    rw [hpy]
    exact Real.exp_le_exp.mpr (hge (y ^ 2) hsq)
  set R : ℝ := (|∫ y, p y| + 1) / Real.exp (f t₂)
  have hR_pos : 0 < R := div_pos (by positivity) (Real.exp_pos _)
  have hle1 : R * Real.exp (f t₂) ≤ ∫ y in Set.Ioc (Real.sqrt t₂) (Real.sqrt t₂ + R), p y := by
    have hconst_eq : (∫ _ in Set.Ioc (Real.sqrt t₂) (Real.sqrt t₂ + R), Real.exp (f t₂)) =
        R * Real.exp (f t₂) := by
      rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const,
        smul_eq_mul]
      ring
    rw [← hconst_eq]
    refine setIntegral_mono_on
      (continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      hp_int.integrableOn measurableSet_Ioc (fun y hy => hconst y (le_of_lt hy.1))
  have hle2 : (∫ y in Set.Ioc (Real.sqrt t₂) (Real.sqrt t₂ + R), p y) ≤ ∫ y, p y :=
    setIntegral_le_integral hp_int (Eventually.of_forall (fun y => le_of_lt (hp_pos y)))
  have hR_val : R * Real.exp (f t₂) = |∫ y, p y| + 1 := by
    dsimp only [R]; field_simp
  linarith [le_abs_self (∫ y, p y)]

private lemma inClass_p_le_zero {p : ℝ → ℝ}
    (hp_int : Integrable p) (hp_pos : ∀ x, 0 < p x) (hp_even : Function.Even p)
    (hp_conv : ConvexOn ℝ (Set.Ici 0) (fun x => Real.log (p (Real.sqrt x)))) (y : ℝ) :
    p y ≤ p 0 := by
  have hant := inClass_f_antitone hp_int hp_pos hp_even hp_conv
  have hle : Real.log (p (Real.sqrt (y ^ 2))) ≤ Real.log (p (Real.sqrt 0)) :=
    hant (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (sq_nonneg y)) (sq_nonneg y)
  rw [Real.sqrt_zero, Real.sqrt_sq_eq_abs] at hle
  have habs : p |y| = p y := by
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, hp_even y]
  rw [habs] at hle
  exact (Real.log_le_log_iff (hp_pos y) (hp_pos 0)).mp hle

private lemma inClass_f_lipschitz {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ici 0) f) (hf_anti : AntitoneOn f (Set.Ici 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M ≥ 0, ∀ u v : ℝ, δ ≤ u → u ≤ v → f u - f v ≤ M * (v - u) := by
  set t₀ := δ / 2
  have ht0 : 0 ≤ t₀ := by positivity
  have ht0δ : t₀ < δ := by dsimp [t₀]; linarith
  set M := (f t₀ - f δ) / (δ - t₀)
  have hM : 0 ≤ M := div_nonneg
    (sub_nonneg.mpr (hf_anti (Set.mem_Ici.mpr ht0) (Set.mem_Ici.mpr (le_of_lt hδ)) (le_of_lt ht0δ)))
    (sub_pos.mpr ht0δ).le
  refine ⟨M, hM, fun u v hu huv => ?_⟩
  rcases eq_or_lt_of_le huv with rfl | huv'
  · simp
  have hsec1 : (f δ - f t₀) / (δ - t₀) ≤ (f u - f t₀) / (u - t₀) := by
    rcases eq_or_lt_of_le hu with rfl | hu'
    · exact le_rfl
    · have hd : 0 < u - t₀ := by linarith
      have hd_ne : u - t₀ ≠ 0 := ne_of_gt hd
      set a := (u - δ) / (u - t₀)
      set b := (δ - t₀) / (u - t₀)
      have ha : 0 ≤ a := div_nonneg (by linarith) (le_of_lt hd)
      have hb : 0 ≤ b := div_nonneg (by linarith) (le_of_lt hd)
      have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
      have hcomb : a • t₀ + b • u = δ := by simp only [smul_eq_mul, a, b]; field_simp; ring
      have hcv := hf_conv.2 (Set.mem_Ici.mpr ht0) (Set.mem_Ici.mpr (le_trans (le_of_lt hδ) hu))
        ha hb hab
      rw [hcomb] at hcv; simp only [smul_eq_mul] at hcv
      rw [div_le_div_iff₀ (by linarith) hd]
      have hmul : (u - t₀) * f δ ≤ (u - δ) * f t₀ + (δ - t₀) * f u := by
        have := mul_le_mul_of_nonneg_left hcv (le_of_lt hd)
        dsimp [a, b] at this
        have heq1 : (u - t₀) * ((u - δ) / (u - t₀) * f t₀ + (δ - t₀) / (u - t₀) * f u) =
            (u - δ) * f t₀ + (δ - t₀) * f u := by field_simp
        linarith
      have hid : (f u - f t₀) * (δ - t₀) - (f δ - f t₀) * (u - t₀) =
          ((u - δ) * f t₀ + (δ - t₀) * f u) - (u - t₀) * f δ := by ring
      linarith
  have hsec2 : (f u - f t₀) / (u - t₀) ≤ (f v - f u) / (v - u) := by
    have hd : 0 < v - t₀ := by linarith
    have hd_ne : v - t₀ ≠ 0 := ne_of_gt hd
    set a := (v - u) / (v - t₀)
    set b := (u - t₀) / (v - t₀)
    have ha : 0 ≤ a := div_nonneg (by linarith) (le_of_lt hd)
    have hb : 0 ≤ b := div_nonneg (by linarith) (le_of_lt hd)
    have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
    have hcomb : a • t₀ + b • v = u := by simp only [smul_eq_mul, a, b]; field_simp; ring
    have hcv := hf_conv.2 (Set.mem_Ici.mpr ht0)
      (Set.mem_Ici.mpr (le_trans (le_of_lt hδ) (le_trans hu huv))) ha hb hab
    rw [hcomb] at hcv; simp only [smul_eq_mul] at hcv
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hmul : (v - t₀) * f u ≤ (v - u) * f t₀ + (u - t₀) * f v := by
      have := mul_le_mul_of_nonneg_left hcv (le_of_lt hd)
      dsimp [a, b] at this
      have heq1 : (v - t₀) * ((v - u) / (v - t₀) * f t₀ + (u - t₀) / (v - t₀) * f v) =
          (v - u) * f t₀ + (u - t₀) * f v := by field_simp
      linarith
    have hid : (f v - f u) * (u - t₀) - (f u - f t₀) * (v - u) =
        ((v - u) * f t₀ + (u - t₀) * f v) - (v - t₀) * f u := by ring
    linarith
  have hsec : -M ≤ (f v - f u) / (v - u) := by
    have hMneg : -M = (f δ - f t₀) / (δ - t₀) := by dsimp [M]; ring
    rw [hMneg]; exact le_trans hsec1 hsec2
  have hvu : 0 < v - u := sub_pos.mpr huv'
  rw [le_div_iff₀ hvu] at hsec
  linarith

private lemma mollified_smoothHyp {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ici 0) f) (hf_anti : AntitoneOn f (Set.Ici 0))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let f₁ : ℝ → ℝ := fun t => -ε * t + ∫ s in (0 : ℝ)..1, f (t + δ + δ * s) * bump s
    let f₁' : ℝ → ℝ := fun t => -ε - (1 / δ) * ∫ s in (0 : ℝ)..1, f (t + δ + δ * s) * bump' s
    let f₁'' : ℝ → ℝ := fun t => (1 / δ ^ 2) * ∫ s in (0 : ℝ)..1, f (t + δ + δ * s) * bump'' s
    let F : ℝ → ℝ := fun t => Real.exp (f₁ t)
    let F' : ℝ → ℝ := fun t => f₁' t * Real.exp (f₁ t)
    let F'' : ℝ → ℝ := fun t => ((f₁' t) ^ 2 + f₁'' t) * Real.exp (f₁ t)
    SmoothHyp F F' F'' ∧
    (∀ t ≥ 0, f₁ t ≤ f t) := by
  intro f₁ f₁' f₁'' F F' F''
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by
    have := hf_conv.continuousOn_interior
    rwa [interior_Ici] at this
  -- Local fixed-interval rewrite of f₁, f₁', f₁'' on ball t₀ (δ / 2) for any t₀ ≥ 0
  have hrew : ∀ (ψ : ℝ → ℝ), Continuous ψ → (∀ s, ¬(0 ≤ s ∧ s ≤ 1) → ψ s = 0) →
      ∀ t₀ ≥ (0 : ℝ), ∀ t ∈ Metric.ball t₀ (δ / 2),
      (∫ s in (0 : ℝ)..1, f (t + δ + δ * s) * ψ s) =
        (1 / δ) * ∫ w in (t₀ + δ / 2)..(t₀ + 5 * δ / 2), f w * ψ ((w - t - δ) / δ) := by
    intro ψ hψc hψ0 t₀ ht₀ t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    have ht1 : t₀ + δ / 2 < t + δ := by linarith
    have ht2 : t + 2 * δ < t₀ + 5 * δ / 2 := by linarith
    have ha_pos : 0 < t₀ + δ / 2 := by linarith
    have hf_int_all : ∀ a b : ℝ, t₀ + δ / 2 ≤ a → a ≤ b →
        IntervalIntegrable (fun w => f w * ψ ((w - t - δ) / δ)) volume a b := by
      intro a b ha hab
      have hc : ContinuousOn (fun w => f w * ψ ((w - t - δ) / δ)) (Set.uIcc a b) := by
        rw [Set.uIcc_of_le hab]
        refine (hf_cont.mono (fun w hw => Set.mem_Ioi.mpr (lt_of_lt_of_le ha_pos (le_trans ha hw.1)))).mul ?_
        exact (hψc.comp (by fun_prop : Continuous (fun w => (w - t - δ) / δ))).continuousOn
      exact hc.intervalIntegrable
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_int_all (t₀ + δ / 2) (t + δ) le_rfl (le_of_lt ht1))
      (hf_int_all (t + δ) (t + 2 * δ) (le_of_lt ht1) (by linarith))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_int_all (t₀ + δ / 2) (t + 2 * δ) le_rfl (by linarith))
      (hf_int_all (t + 2 * δ) (t₀ + 5 * δ / 2) (by linarith) (le_of_lt ht2))
    have hzero1 : (∫ w in (t₀ + δ / 2)..(t + δ), f w * ψ ((w - t - δ) / δ)) = 0 := by
      rw [intervalIntegral.integral_of_le (le_of_lt ht1), setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
      refine setIntegral_eq_zero_of_forall_eq_zero (fun w hw => ?_)
      have hlt0 : (w - t - δ) / δ < 0 := div_neg_of_neg_of_pos (by linarith [hw.2]) hδ
      simp [hψ0 _ (fun h => by linarith [h.1])]
    have hzero2 : (∫ w in (t + 2 * δ)..(t₀ + 5 * δ / 2), f w * ψ ((w - t - δ) / δ)) = 0 := by
      rw [intervalIntegral.integral_of_le (le_of_lt ht2)]
      refine setIntegral_eq_zero_of_forall_eq_zero (fun w hw => ?_)
      have hgt1 : 1 < (w - t - δ) / δ := by
        rw [one_lt_div hδ]; linarith [hw.1]
      simp [hψ0 _ (fun h => by linarith [h.2])]
    have hmid : (∫ w in (t₀ + δ / 2)..(t₀ + 5 * δ / 2), f w * ψ ((w - t - δ) / δ)) =
        ∫ w in (t + δ)..(t + 2 * δ), f w * ψ ((w - t - δ) / δ) := by
      linarith
    rw [hmid]
    have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (f := fun w => f w * ψ ((w - t - δ) / δ)) (c := δ) (d := t + δ) (ne_of_gt hδ)
    simp only [mul_zero, zero_add, mul_one, smul_eq_mul] at hsub
    have harg : (fun s => f (δ * s + (t + δ)) * ψ ((δ * s + (t + δ) - t - δ) / δ)) =
        (fun s => f (t + δ + δ * s) * ψ s) := by
      ext s
      have h1 : δ * s + (t + δ) = t + δ + δ * s := by ring
      have h2 : (δ * s + (t + δ) - t - δ) / δ = s := by field_simp; ring
      rw [h2, h1]
    have htop : δ + (t + δ) = t + 2 * δ := by ring
    rw [harg, htop] at hsub
    rw [one_div]
    exact hsub
  -- Prove HasDerivAt f₁ (f₁' t₀) t₀ and HasDerivAt f₁' (f₁'' t₀) t₀ for t₀ ≥ 0
  have hf1_deriv : ∀ t₀ ≥ (0 : ℝ), HasDerivAt f₁ (f₁' t₀) t₀ := by
    intro t₀ ht₀
    set a := t₀ + δ / 2
    set b := t₀ + 5 * δ / 2
    have hab : a ≤ b := by dsimp [a, b]; linarith
    have ha_pos : 0 < a := by dsimp [a]; linarith
    have hf_cont_ab : ContinuousOn f (Set.Icc a b) :=
      hf_cont.mono (fun w hw => lt_of_lt_of_le ha_pos hw.1)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont_ab
    have hB0 : 0 ≤ B := le_trans (norm_nonneg (f a)) (hB a ⟨le_rfl, hab⟩)
    let G : ℝ → ℝ → ℝ := fun t w => f w * bump ((w - t - δ) / δ)
    let G' : ℝ → ℝ → ℝ := fun t w => -(1 / δ) * (f w * bump' ((w - t - δ) / δ))
    have hc_G : ∀ t, ContinuousOn (G t) (Set.Ioc a b) := fun t =>
      (hf_cont.mono (fun w hw => Set.mem_Ioi.mpr (lt_of_lt_of_le ha_pos (le_of_lt hw.1)))).mul
        (continuous_bump.comp (by fun_prop : Continuous (fun w => (w - t - δ) / δ))).continuousOn
    have hc_G' : ContinuousOn (G' t₀) (Set.Ioc a b) :=
      ((hf_cont.mono (fun w hw => Set.mem_Ioi.mpr (lt_of_lt_of_le ha_pos (le_of_lt hw.1)))).mul
        (continuous_bump'.comp (by fun_prop : Continuous (fun w => (w - t₀ - δ) / δ))).continuousOn).const_mul _
    have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := G) (F' := G') (x₀ := t₀) (s := Metric.ball t₀ (δ / 2))
      (bound := fun _ => (1 / δ) * (B * 420)) (μ := volume.restrict (Set.Ioc a b))
      (Metric.ball_mem_nhds t₀ (half_pos hδ))
      (Eventually.of_forall (fun t => (hc_G t).aestronglyMeasurable measurableSet_Ioc))
      (by
        have hc : ContinuousOn (G t₀) (Set.Icc a b) :=
          hf_cont_ab.mul
            (continuous_bump.comp (by fun_prop : Continuous (fun w => (w - t₀ - δ) / δ))).continuousOn
        exact (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
      (hc_G'.aestronglyMeasurable measurableSet_Ioc)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
        intro t _
        dsimp only [G']
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / δ),
          abs_mul]
        have hfw : |f w| ≤ B := by
          simpa [Real.norm_eq_abs] using hB w ⟨le_of_lt hw.1, hw.2⟩
        have hbw : |bump' ((w - t - δ) / δ)| ≤ 420 := bump'_abs_le _
        gcongr)
      (continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with w _
        intro t _
        dsimp only [G, G']
        have hlin : HasDerivAt (fun t => (w - t - δ) / δ) (-(1 / δ)) t := by
          have h1 := (((hasDerivAt_const t w).sub (hasDerivAt_id t)).sub_const δ).div_const δ
          have heq : (0 - 1 : ℝ) / δ = -(1 / δ) := by rw [zero_sub, neg_div]
          rwa [heq] at h1
        have hcomp := (hasDerivAt_bump ((w - t - δ) / δ)).comp t hlin
        have hmul := hcomp.const_mul (f w)
        have heq : f w * (bump' ((w - t - δ) / δ) * -(1 / δ)) =
            -(1 / δ) * (f w * bump' ((w - t - δ) / δ)) := by ring
        exact heq ▸ hmul)
    have hlin_eq : f₁ =ᶠ[𝓝 t₀] fun t => -ε * t + (1 / δ) * ∫ w in Set.Ioc a b, G t w := by
      filter_upwards [Metric.ball_mem_nhds t₀ (half_pos hδ)] with t ht
      dsimp only [f₁, G]
      rw [hrew bump continuous_bump (fun _ h => bump_eq_zero_of_not_mem h) t₀ ht₀ t ht,
        intervalIntegral.integral_of_le hab]
    have hd_rhs : HasDerivAt (fun t => -ε * t + (1 / δ) * ∫ w in Set.Ioc a b, G t w)
        (-ε + (1 / δ) * ∫ w in Set.Ioc a b, G' t₀ w) t₀ := by
      have h1 : HasDerivAt (fun t => -ε * t) (-ε) t₀ := by
        simpa using (hasDerivAt_id t₀).const_mul (-ε)
      exact h1.add (hd_int.2.const_mul (1 / δ))
    have hd_f1 := hd_rhs.congr_of_eventuallyEq hlin_eq
    have heq : (-ε + (1 / δ) * ∫ w in Set.Ioc a b, G' t₀ w) = f₁' t₀ := by
      dsimp only [f₁', G']
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hab,
        hrew bump' continuous_bump' (fun _ h => bump'_eq_zero_of_not_mem h) t₀ ht₀ t₀
          (Metric.mem_ball_self (half_pos hδ))]
      ring
    rwa [heq] at hd_f1
  have hf1'_deriv : ∀ t₀ ≥ (0 : ℝ), HasDerivAt f₁' (f₁'' t₀) t₀ := by
    intro t₀ ht₀
    set a := t₀ + δ / 2
    set b := t₀ + 5 * δ / 2
    have hab : a ≤ b := by dsimp [a, b]; linarith
    have ha_pos : 0 < a := by dsimp [a]; linarith
    have hf_cont_ab : ContinuousOn f (Set.Icc a b) :=
      hf_cont.mono (fun w hw => lt_of_lt_of_le ha_pos hw.1)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont_ab
    have hB0 : 0 ≤ B := le_trans (norm_nonneg (f a)) (hB a ⟨le_rfl, hab⟩)
    let G : ℝ → ℝ → ℝ := fun t w => f w * bump' ((w - t - δ) / δ)
    let G' : ℝ → ℝ → ℝ := fun t w => -(1 / δ) * (f w * bump'' ((w - t - δ) / δ))
    have hc_G : ∀ t, ContinuousOn (G t) (Set.Ioc a b) := fun t =>
      (hf_cont.mono (fun w hw => Set.mem_Ioi.mpr (lt_of_lt_of_le ha_pos (le_of_lt hw.1)))).mul
        (continuous_bump'.comp (by fun_prop : Continuous (fun w => (w - t - δ) / δ))).continuousOn
    have hc_G' : ContinuousOn (G' t₀) (Set.Ioc a b) :=
      ((hf_cont.mono (fun w hw => Set.mem_Ioi.mpr (lt_of_lt_of_le ha_pos (le_of_lt hw.1)))).mul
        (continuous_bump''.comp (by fun_prop : Continuous (fun w => (w - t₀ - δ) / δ))).continuousOn).const_mul _
    have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := G) (F' := G') (x₀ := t₀) (s := Metric.ball t₀ (δ / 2))
      (bound := fun _ => (1 / δ) * (B * 8400)) (μ := volume.restrict (Set.Ioc a b))
      (Metric.ball_mem_nhds t₀ (half_pos hδ))
      (Eventually.of_forall (fun t => (hc_G t).aestronglyMeasurable measurableSet_Ioc))
      (by
        have hc : ContinuousOn (G t₀) (Set.Icc a b) :=
          hf_cont_ab.mul
            (continuous_bump'.comp (by fun_prop : Continuous (fun w => (w - t₀ - δ) / δ))).continuousOn
        exact (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
      (hc_G'.aestronglyMeasurable measurableSet_Ioc)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
        intro t _
        dsimp only [G']
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / δ),
          abs_mul]
        have hfw : |f w| ≤ B := by
          simpa [Real.norm_eq_abs] using hB w ⟨le_of_lt hw.1, hw.2⟩
        have hbw : |bump'' ((w - t - δ) / δ)| ≤ 8400 := bump''_abs_le _
        gcongr)
      (continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with w _
        intro t _
        dsimp only [G, G']
        have hlin : HasDerivAt (fun t => (w - t - δ) / δ) (-(1 / δ)) t := by
          have h1 := (((hasDerivAt_const t w).sub (hasDerivAt_id t)).sub_const δ).div_const δ
          have heq : (0 - 1 : ℝ) / δ = -(1 / δ) := by rw [zero_sub, neg_div]
          rwa [heq] at h1
        have hcomp := (hasDerivAt_bump' ((w - t - δ) / δ)).comp t hlin
        have hmul := hcomp.const_mul (f w)
        have heq : f w * (bump'' ((w - t - δ) / δ) * -(1 / δ)) =
            -(1 / δ) * (f w * bump'' ((w - t - δ) / δ)) := by ring
        exact heq ▸ hmul)
    have hlin_eq : f₁' =ᶠ[𝓝 t₀] fun t => -ε - (1 / δ ^ 2) * ∫ w in Set.Ioc a b, G t w := by
      filter_upwards [Metric.ball_mem_nhds t₀ (half_pos hδ)] with t ht
      dsimp only [f₁', G]
      rw [hrew bump' continuous_bump' (fun _ h => bump'_eq_zero_of_not_mem h) t₀ ht₀ t ht,
        intervalIntegral.integral_of_le hab]
      ring
    have hd_rhs : HasDerivAt (fun t => -ε - (1 / δ ^ 2) * ∫ w in Set.Ioc a b, G t w)
        (0 - (1 / δ ^ 2) * ∫ w in Set.Ioc a b, G' t₀ w) t₀ :=
      (hasDerivAt_const t₀ (-ε)).sub (hd_int.2.const_mul (1 / δ ^ 2))
    have hd_f1' := hd_rhs.congr_of_eventuallyEq hlin_eq
    have heq : (0 - (1 / δ ^ 2) * ∫ w in Set.Ioc a b, G' t₀ w) = f₁'' t₀ := by
      dsimp only [f₁'', G']
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hab,
        hrew bump'' continuous_bump'' (fun _ h => bump''_eq_zero_of_not_mem h) t₀ ht₀ t₀
          (Metric.mem_ball_self (half_pos hδ))]
      ring
    rwa [heq] at hd_f1'
  -- Continuity of f₁'' on Ici 0
  have hf1''_cont : ContinuousOn f₁'' (Set.Ici 0) := by
    intro t₀ ht₀
    rw [Set.mem_Ici] at ht₀
    have hcont_at : ContinuousAt f₁'' t₀ := by
      set a := t₀ + δ / 2
      set b := t₀ + 5 * δ / 2
      have hab : a ≤ b := by dsimp [a, b]; linarith
      have ha_pos : 0 < a := by dsimp [a]; linarith
      have hf_cont_ab : ContinuousOn f (Set.Icc a b) :=
        hf_cont.mono (fun w hw => lt_of_lt_of_le ha_pos hw.1)
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont_ab
      have hB0 : 0 ≤ B := le_trans (norm_nonneg (f a)) (hB a ⟨le_rfl, hab⟩)
      have hev : f₁'' =ᶠ[𝓝 t₀] fun t =>
          (1 / δ ^ 3) * ∫ w in Set.Ioc a b, f w * bump'' ((w - t - δ) / δ) := by
        filter_upwards [Metric.ball_mem_nhds t₀ (half_pos hδ)] with t ht
        dsimp only [f₁'']
        rw [hrew bump'' continuous_bump'' (fun _ h => bump''_eq_zero_of_not_mem h) t₀ ht₀ t ht,
          intervalIntegral.integral_of_le hab]
        ring
      have hcont_int : ContinuousAt
          (fun t => ∫ w in Set.Ioc a b, f w * bump'' ((w - t - δ) / δ)) t₀ := by
        have hc_t : ∀ t, ContinuousOn (fun w => f w * bump'' ((w - t - δ) / δ)) (Set.Ioc a b) := fun t =>
          (hf_cont.mono (fun w hw => Set.mem_Ioi.mpr (lt_of_lt_of_le ha_pos (le_of_lt hw.1)))).mul
            (continuous_bump''.comp (by fun_prop : Continuous (fun w => (w - t - δ) / δ))).continuousOn
        refine MeasureTheory.continuousAt_of_dominated
          (bound := fun _ => B * 8400)
          (Eventually.of_forall (fun t => (hc_t t).aestronglyMeasurable measurableSet_Ioc))
          (Eventually.of_forall (fun t => by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
            rw [Real.norm_eq_abs, abs_mul]
            have hfw : |f w| ≤ B := by simpa [Real.norm_eq_abs] using hB w ⟨le_of_lt hw.1, hw.2⟩
            have hbw : |bump'' ((w - t - δ) / δ)| ≤ 8400 := bump''_abs_le _
            gcongr))
          (continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (Eventually.of_forall (fun w =>
            continuousAt_const.mul
              (continuous_bump''.continuousAt.comp
                (by fun_prop : ContinuousAt (fun t => (w - t - δ) / δ) t₀))))
      exact (continuousAt_const.mul hcont_int).congr hev.symm
    exact hcont_at.continuousWithinAt
  -- Convexity of f₁ on Ici 0, hence f₁'' ≥ 0 on Ici 0
  have hf1_conv : ConvexOn ℝ (Set.Ici 0) f₁ := by
    refine ⟨convex_Ici 0, ?_⟩
    intro x hx y hy a b ha hb hab
    rw [Set.mem_Ici] at hx hy
    simp only [smul_eq_mul, f₁]
    have hcont_int : ∀ u ≥ (0 : ℝ),
        IntervalIntegrable (fun s => f (u + δ + δ * s) * bump s) volume 0 1 := by
      intro u hu
      have hc : ContinuousOn (fun s => f (u + δ + δ * s) * bump s) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le (by norm_num)]
        refine (hf_cont.comp (by fun_prop : ContinuousOn (fun s => u + δ + δ * s) (Set.Icc 0 1))
          (fun s hs => Set.mem_Ioi.mpr (by nlinarith [hs.1]))).mul continuous_bump.continuousOn
      exact hc.intervalIntegrable
    have hxy_nn : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    have hle : (∫ s in (0 : ℝ)..1, f (a * x + b * y + δ + δ * s) * bump s) ≤
        a * (∫ s in (0 : ℝ)..1, f (x + δ + δ * s) * bump s) +
        b * (∫ s in (0 : ℝ)..1, f (y + δ + δ * s) * bump s) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((hcont_int x hx).const_mul a)
          ((hcont_int y hy).const_mul b)]
      refine intervalIntegral.integral_mono_on (by norm_num) (hcont_int _ hxy_nn)
        (((hcont_int x hx).const_mul a).add ((hcont_int y hy).const_mul b)) (fun s hs => ?_)
      have harg : a * x + b * y + δ + δ * s =
          a • (x + δ + δ * s) + b • (y + δ + δ * s) := by
        simp only [smul_eq_mul]; linear_combination (δ + δ * s) * hab.symm
      have hcv := hf_conv.2 (x := x + δ + δ * s) (y := y + δ + δ * s)
        (Set.mem_Ici.mpr (by nlinarith [hs.1]))
        (Set.mem_Ici.mpr (by nlinarith [hs.1])) ha hb hab
      rw [← harg] at hcv
      simp only [smul_eq_mul] at hcv
      have hb_nn := bump_nonneg s
      nlinarith
    have hlin : -ε * (a * x + b * y) = a * (-ε * x) + b * (-ε * y) := by ring
    linarith
  have hf1''_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ f₁'' t := by
    intro t ht
    by_contra hlt
    push Not at hlt
    have hev : {u | f₁'' u < 0} ∈ 𝓝[Set.Ici 0] t :=
      (hf1''_cont t (Set.mem_Ici.mpr ht)).eventually (Iio_mem_nhds hlt)
    rw [Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨η, hη, hη_sub⟩ := hev
    set h := η / 4
    have hh : 0 < h := by dsimp [h]; linarith
    have hcont1 : ContinuousOn f₁ (Set.Icc t (t + h)) := fun u hu =>
      (hf1_deriv u (le_trans ht hu.1)).continuousAt.continuousWithinAt
    have hcont2 : ContinuousOn f₁ (Set.Icc (t + h) (t + 2 * h)) := fun u hu =>
      (hf1_deriv u (le_trans ht (by linarith [hu.1]))).continuousAt.continuousWithinAt
    obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope f₁ f₁' (by linarith : t < t + h) hcont1
      (fun u hu => hf1_deriv u (le_trans ht (le_of_lt hu.1)))
    obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope f₁ f₁' (by linarith : t + h < t + 2 * h) hcont2
      (fun u hu => hf1_deriv u (le_trans ht (by linarith [hu.1])))
    have hc12 : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
    have hcont' : ContinuousOn f₁' (Set.Icc c₁ c₂) := fun u hu =>
      (hf1'_deriv u (le_trans ht (le_of_lt (lt_of_lt_of_le hc₁.1 hu.1)))).continuousAt.continuousWithinAt
    obtain ⟨c₃, hc₃, hs₃⟩ := exists_hasDerivAt_eq_slope f₁' f₁'' hc12 hcont'
      (fun u hu => hf1'_deriv u (le_trans ht (le_of_lt (lt_trans hc₁.1 hu.1))))
    have hc3_mem : c₃ ∈ Set.Ici (0 : ℝ) :=
      Set.mem_Ici.mpr (le_trans ht (le_of_lt (lt_trans hc₁.1 hc₃.1)))
    have hc3_dist : dist c₃ t < η := by
      have h2h : 2 * h < η := by dsimp only [h]; linarith
      rw [Real.dist_eq, abs_of_pos (lt_trans hc₁.1 hc₃.1 |> sub_pos.mpr)]
      linarith [hc₃.2, hc₂.2, h2h]
    have hneg3 : f₁'' c₃ < 0 := hη_sub ⟨Metric.mem_ball.mpr hc3_dist, hc3_mem⟩
    have hf'lt : f₁' c₂ < f₁' c₁ := by
      rw [hs₃, div_lt_iff₀ (sub_pos.mpr hc12)] at hneg3; linarith
    have hmid : f₁ (t + h) ≤ (1 / 2 : ℝ) * f₁ t + (1 / 2 : ℝ) * f₁ (t + 2 * h) := by
      have hcv := hf1_conv.2 (x := t) (y := t + 2 * h)
        (Set.mem_Ici.mpr ht) (Set.mem_Ici.mpr (by linarith))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have harg : (1 / 2 : ℝ) • t + (1 / 2 : ℝ) • (t + 2 * h) = t + h := by
        simp only [smul_eq_mul]; ring
      rw [harg] at hcv
      simpa only [smul_eq_mul] using hcv
    have hslope_le : (f₁ (t + h) - f₁ t) / h ≤ (f₁ (t + 2 * h) - f₁ (t + h)) / h := by
      rw [div_le_div_iff_of_pos_right hh]; linarith
    have hsub1 : t + h - t = h := by ring
    have hsub2 : t + 2 * h - (t + h) = h := by ring
    rw [hsub1] at hs₁; rw [hsub2] at hs₂
    linarith
  -- Upper bound f₁ t ≤ f t and f₁ t ≤ f δ - ε * t, and f₁' t ≤ -ε
  have hf1_le_f : ∀ t ≥ (0 : ℝ), f₁ t ≤ f t := by
    intro t ht
    dsimp only [f₁]
    have hcont_int : IntervalIntegrable (fun s => f (t + δ + δ * s) * bump s) volume 0 1 := by
      have hc : ContinuousOn (fun s => f (t + δ + δ * s) * bump s) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le (by norm_num)]
        refine (hf_cont.comp (by fun_prop : ContinuousOn (fun s => t + δ + δ * s) (Set.Icc 0 1))
          (fun s hs => Set.mem_Ioi.mpr (by nlinarith [hs.1]))).mul continuous_bump.continuousOn
      exact hc.intervalIntegrable
    have hle : (∫ s in (0 : ℝ)..1, f (t + δ + δ * s) * bump s) ≤ f t := by
      calc (∫ s in (0 : ℝ)..1, f (t + δ + δ * s) * bump s)
          ≤ ∫ s in (0 : ℝ)..1, f t * bump s := by
            refine intervalIntegral.integral_mono_on (by norm_num) hcont_int
              (continuous_bump.intervalIntegrable 0 1 |>.const_mul _) (fun s hs => ?_)
            have hft : f (t + δ + δ * s) ≤ f t :=
              hf_anti (Set.mem_Ici.mpr ht) (Set.mem_Ici.mpr (by nlinarith [hs.1]))
                (by nlinarith [hs.1])
            exact mul_le_mul_of_nonneg_right hft (bump_nonneg s)
        _ = f t * ∫ s in (0 : ℝ)..1, bump s := intervalIntegral.integral_const_mul _ _
        _ = f t := by rw [bump_integral, mul_one]
    nlinarith
  have hf1_le_exp : ∀ t ≥ (0 : ℝ), f₁ t ≤ f δ - ε * t := by
    intro t ht
    dsimp only [f₁]
    have hcont_int : IntervalIntegrable (fun s => f (t + δ + δ * s) * bump s) volume 0 1 := by
      have hc : ContinuousOn (fun s => f (t + δ + δ * s) * bump s) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le (by norm_num)]
        refine (hf_cont.comp (by fun_prop : ContinuousOn (fun s => t + δ + δ * s) (Set.Icc 0 1))
          (fun s hs => Set.mem_Ioi.mpr (by nlinarith [hs.1]))).mul continuous_bump.continuousOn
      exact hc.intervalIntegrable
    have hle : (∫ s in (0 : ℝ)..1, f (t + δ + δ * s) * bump s) ≤ f δ := by
      calc (∫ s in (0 : ℝ)..1, f (t + δ + δ * s) * bump s)
          ≤ ∫ s in (0 : ℝ)..1, f δ * bump s := by
            refine intervalIntegral.integral_mono_on (by norm_num) hcont_int
              (continuous_bump.intervalIntegrable 0 1 |>.const_mul _) (fun s hs => ?_)
            have hfd : f (t + δ + δ * s) ≤ f δ :=
              hf_anti (Set.mem_Ici.mpr (le_of_lt hδ)) (Set.mem_Ici.mpr (by nlinarith [hs.1]))
                (by nlinarith [hs.1])
            exact mul_le_mul_of_nonneg_right hfd (bump_nonneg s)
        _ = f δ * ∫ s in (0 : ℝ)..1, bump s := intervalIntegral.integral_const_mul _ _
        _ = f δ := by rw [bump_integral, mul_one]
    linarith
  have hf1'_le_neg_eps : ∀ t ≥ (0 : ℝ), f₁' t ≤ -ε := by
    intro t ht
    have hanti : AntitoneOn (fun u => f₁ u + ε * u) (Set.Ici 0) := by
      intro u hu v hv huv
      rw [Set.mem_Ici] at hu hv
      dsimp only [f₁]
      have hci : ∀ w ≥ (0 : ℝ), IntervalIntegrable (fun s => f (w + δ + δ * s) * bump s) volume 0 1 := by
        intro w hw
        have hc : ContinuousOn (fun s => f (w + δ + δ * s) * bump s) (Set.uIcc 0 1) := by
          rw [Set.uIcc_of_le (by norm_num)]
          refine (hf_cont.comp (by fun_prop : ContinuousOn (fun s => w + δ + δ * s) (Set.Icc 0 1))
            (fun s hs => Set.mem_Ioi.mpr (by nlinarith [hs.1]))).mul continuous_bump.continuousOn
        exact hc.intervalIntegrable
      have : (∫ s in (0 : ℝ)..1, f (v + δ + δ * s) * bump s) ≤
          ∫ s in (0 : ℝ)..1, f (u + δ + δ * s) * bump s := by
        refine intervalIntegral.integral_mono_on (by norm_num) (hci v hv) (hci u hu) (fun s hs => ?_)
        have hfv : f (v + δ + δ * s) ≤ f (u + δ + δ * s) :=
          hf_anti (Set.mem_Ici.mpr (by nlinarith [hs.1]))
            (Set.mem_Ici.mpr (by nlinarith [hs.1])) (by linarith)
        exact mul_le_mul_of_nonneg_right hfv (bump_nonneg s)
      linarith
    have hd : HasDerivAt (fun u => f₁ u + ε * u) (f₁' t + ε) t := by
      have h1 := hf1_deriv t ht
      have h2 : HasDerivAt (fun u => ε * u) ε t := by simpa using (hasDerivAt_id t).const_mul ε
      exact h1.add h2
    have hle0 : f₁' t + ε ≤ 0 := by
      have hlim : Tendsto (fun n : ℕ => ((f₁ (t + 1 / ((n : ℝ) + 1)) + ε * (t + 1 / ((n : ℝ) + 1))) -
          (f₁ t + ε * t)) / (1 / ((n : ℝ) + 1))) atTop (𝓝 (f₁' t + ε)) := by
        have hslope := hd.tendsto_slope_zero_right
        have hcomp := hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          (Eventually.of_forall (fun n => Set.mem_Ioi.mpr (by positivity))))
        refine hcomp.congr (fun n => ?_)
        simp only [Function.comp_apply, smul_eq_mul, div_eq_inv_mul]
      refine le_of_tendsto hlim (Eventually.of_forall (fun n => ?_))
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hle := hanti (Set.mem_Ici.mpr ht) (Set.mem_Ici.mpr (by linarith))
        (by linarith : t ≤ t + 1 / ((n : ℝ) + 1))
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hn)
    linarith
  -- Uniform bounds on |f₁' t| and |f₁'' t| via Lipschitz bound
  obtain ⟨M, hM, hLip⟩ := inClass_f_lipschitz hf_conv hf_anti hδ
  have hf1'_bound : ∀ t ≥ (0 : ℝ), |f₁' t| ≤ ε + 420 * M := by
    intro t ht
    dsimp only [f₁']
    have hzero : (∫ s in (0 : ℝ)..1, f (t + δ) * bump' s) = 0 := by
      rw [intervalIntegral.integral_const_mul, bump'_integral, mul_zero]
    have hci : IntervalIntegrable (fun s => f (t + δ + δ * s) * bump' s) volume 0 1 := by
      have hc : ContinuousOn (fun s => f (t + δ + δ * s) * bump' s) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le (by norm_num)]
        refine (hf_cont.comp (by fun_prop : ContinuousOn (fun s => t + δ + δ * s) (Set.Icc 0 1))
          (fun s hs => Set.mem_Ioi.mpr (by nlinarith [hs.1]))).mul continuous_bump'.continuousOn
      exact hc.intervalIntegrable
    have hsub : (∫ s in (0 : ℝ)..1, f (t + δ + δ * s) * bump' s) =
        ∫ s in (0 : ℝ)..1, (f (t + δ + δ * s) - f (t + δ)) * bump' s := by
      calc (∫ s in (0 : ℝ)..1, f (t + δ + δ * s) * bump' s)
          = (∫ s in (0 : ℝ)..1, f (t + δ + δ * s) * bump' s) -
              ∫ s in (0 : ℝ)..1, f (t + δ) * bump' s := by rw [hzero, sub_zero]
        _ = ∫ s in (0 : ℝ)..1, (f (t + δ + δ * s) * bump' s - f (t + δ) * bump' s) :=
              (intervalIntegral.integral_sub hci
                ((continuous_bump'.intervalIntegrable 0 1).const_mul _)).symm
        _ = ∫ s in (0 : ℝ)..1, (f (t + δ + δ * s) - f (t + δ)) * bump' s := by
              congr 1; ext s; ring
    rw [hsub]
    have hbd : |∫ s in (0 : ℝ)..1, (f (t + δ + δ * s) - f (t + δ)) * bump' s| ≤ M * δ * 420 := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := M * δ * 420) (fun s hs => by
          rw [Set.uIoc_of_le (by norm_num)] at hs
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : f (t + δ + δ * s) ≤ f (t + δ) :=
            hf_anti (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by nlinarith [hs.1]))
              (by nlinarith [hs.1])
          have h2 : f (t + δ) - f (t + δ + δ * s) ≤ M * (δ * s) := by
            have := hLip (t + δ) (t + δ + δ * s) (by linarith) (by nlinarith [hs.1])
            simpa [add_sub_cancel_left] using this
          have habs : |f (t + δ + δ * s) - f (t + δ)| ≤ M * δ := by
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]
            have hMs : M * (δ * s) ≤ M * δ :=
              mul_le_mul_of_nonneg_left (by nlinarith [hs.2]) hM
            linarith
          have hb' := bump'_abs_le s
          calc |f (t + δ + δ * s) - f (t + δ)| * |bump' s|
              ≤ (M * δ) * 420 := by gcongr
            _ = M * δ * 420 := by ring)
      simpa [Real.norm_eq_abs] using h
    have htri := abs_sub (-ε) ((1 / δ) * ∫ s in (0 : ℝ)..1, (f (t + δ + δ * s) - f (t + δ)) * bump' s)
    rw [abs_neg, abs_of_pos hε, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / δ)] at htri
    have hmul : (1 / δ) * |∫ s in (0 : ℝ)..1, (f (t + δ + δ * s) - f (t + δ)) * bump' s| ≤ 420 * M := by
      have hδ_ne : δ ≠ 0 := ne_of_gt hδ
      calc (1 / δ) * |∫ s in (0 : ℝ)..1, (f (t + δ + δ * s) - f (t + δ)) * bump' s|
          ≤ (1 / δ) * (M * δ * 420) := by gcongr
        _ = 420 * M := by field_simp
    linarith
  have hf1''_bound : ∀ t ≥ (0 : ℝ), |f₁'' t| ≤ 8400 * M / δ := by
    intro t ht
    dsimp only [f₁'']
    have hzero : (∫ s in (0 : ℝ)..1, f (t + δ) * bump'' s) = 0 := by
      rw [intervalIntegral.integral_const_mul, bump''_integral, mul_zero]
    have hci : IntervalIntegrable (fun s => f (t + δ + δ * s) * bump'' s) volume 0 1 := by
      have hc : ContinuousOn (fun s => f (t + δ + δ * s) * bump'' s) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le (by norm_num)]
        refine (hf_cont.comp (by fun_prop : ContinuousOn (fun s => t + δ + δ * s) (Set.Icc 0 1))
          (fun s hs => Set.mem_Ioi.mpr (by nlinarith [hs.1]))).mul continuous_bump''.continuousOn
      exact hc.intervalIntegrable
    have hsub : (∫ s in (0 : ℝ)..1, f (t + δ + δ * s) * bump'' s) =
        ∫ s in (0 : ℝ)..1, (f (t + δ + δ * s) - f (t + δ)) * bump'' s := by
      calc (∫ s in (0 : ℝ)..1, f (t + δ + δ * s) * bump'' s)
          = (∫ s in (0 : ℝ)..1, f (t + δ + δ * s) * bump'' s) -
              ∫ s in (0 : ℝ)..1, f (t + δ) * bump'' s := by rw [hzero, sub_zero]
        _ = ∫ s in (0 : ℝ)..1, (f (t + δ + δ * s) * bump'' s - f (t + δ) * bump'' s) :=
              (intervalIntegral.integral_sub hci
                ((continuous_bump''.intervalIntegrable 0 1).const_mul _)).symm
        _ = ∫ s in (0 : ℝ)..1, (f (t + δ + δ * s) - f (t + δ)) * bump'' s := by
              congr 1; ext s; ring
    rw [hsub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / δ ^ 2)]
    have hbd : |∫ s in (0 : ℝ)..1, (f (t + δ + δ * s) - f (t + δ)) * bump'' s| ≤ M * δ * 8400 := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := M * δ * 8400) (fun s hs => by
          rw [Set.uIoc_of_le (by norm_num)] at hs
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : f (t + δ + δ * s) ≤ f (t + δ) :=
            hf_anti (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by nlinarith [hs.1]))
              (by nlinarith [hs.1])
          have h2 : f (t + δ) - f (t + δ + δ * s) ≤ M * (δ * s) := by
            have := hLip (t + δ) (t + δ + δ * s) (by linarith) (by nlinarith [hs.1])
            simpa [add_sub_cancel_left] using this
          have habs : |f (t + δ + δ * s) - f (t + δ)| ≤ M * δ := by
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]
            have hMs : M * (δ * s) ≤ M * δ :=
              mul_le_mul_of_nonneg_left (by nlinarith [hs.2]) hM
            linarith
          have hb'' := bump''_abs_le s
          calc |f (t + δ + δ * s) - f (t + δ)| * |bump'' s|
              ≤ (M * δ) * 8400 := by gcongr
            _ = M * δ * 8400 := by ring)
      simpa [Real.norm_eq_abs] using h
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ
    calc (1 / δ ^ 2) * |∫ s in (0 : ℝ)..1, (f (t + δ + δ * s) - f (t + δ)) * bump'' s|
        ≤ (1 / δ ^ 2) * (M * δ * 8400) := by gcongr
      _ = 8400 * M / δ := by field_simp
  -- Assemble SmoothHyp F F' F''
  have hf1_cont : ContinuousOn f₁ (Set.Ici 0) := fun t ht =>
    (hf1_deriv t (Set.mem_Ici.mp ht)).continuousAt.continuousWithinAt
  have hf1'_cont : ContinuousOn f₁' (Set.Ici 0) := fun t ht =>
    (hf1'_deriv t (Set.mem_Ici.mp ht)).continuousAt.continuousWithinAt
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hf1_le_f⟩
  · exact Real.continuous_exp.comp_continuousOn hf1_cont
  · exact hf1'_cont.mul (Real.continuous_exp.comp_continuousOn hf1_cont)
  · exact ((hf1'_cont.pow 2).add hf1''_cont).mul (Real.continuous_exp.comp_continuousOn hf1_cont)
  · intro t ht
    have hd := (hf1_deriv t ht).exp
    convert hd using 1
    dsimp only [F']; ring
  · intro t ht
    have hd1 := hf1'_deriv t ht
    have hd2 := (hf1_deriv t ht).exp
    have hd : HasDerivAt F' (f₁'' t * Real.exp (f₁ t) + f₁' t * (Real.exp (f₁ t) * f₁' t)) t :=
      hd1.mul hd2
    have heq : f₁'' t * Real.exp (f₁ t) + f₁' t * (Real.exp (f₁ t) * f₁' t) = F'' t := by
      dsimp only [F'']; ring
    rwa [heq] at hd
  · intro t _; exact Real.exp_pos _
  · intro t ht
    have h1 : ε ^ 2 ≤ (f₁' t) ^ 2 := by nlinarith [hf1'_le_neg_eps t ht]
    have h2 : 0 ≤ f₁'' t := hf1''_nonneg t ht
    exact mul_pos (by nlinarith) (Real.exp_pos _)
  · intro t ht
    have hdiff : F t * F'' t - (F' t) ^ 2 = f₁'' t * (Real.exp (f₁ t)) ^ 2 := by
      dsimp only [F, F', F'']; ring
    have hnn : 0 ≤ f₁'' t * (Real.exp (f₁ t)) ^ 2 := mul_nonneg (hf1''_nonneg t ht) (sq_nonneg _)
    linarith
  · set K := Real.exp (f δ) * (1 + (ε + 420 * M) + (ε + 420 * M) ^ 2 + 8400 * M / δ)
    refine ⟨K, by positivity, ε, hε, fun t ht => ?_⟩
    have hF_le : Real.exp (f₁ t) ≤ Real.exp (f δ) * Real.exp (-ε * t) := by
      have h1 := hf1_le_exp t ht
      calc Real.exp (f₁ t) ≤ Real.exp (f δ - ε * t) := Real.exp_le_exp.mpr h1
        _ = Real.exp (f δ) * Real.exp (-ε * t) := by
            rw [← Real.exp_add]; congr 1; ring
    have h1 := hf1'_bound t ht
    have h2 := hf1''_bound t ht
    have hexp_pos : 0 < Real.exp (f₁ t) := Real.exp_pos _
    have hfd_pos : 0 < Real.exp (f δ) := Real.exp_pos _
    have het_pos : 0 < Real.exp (-ε * t) := Real.exp_pos _
    have hM_nn : 0 ≤ 8400 * M / δ := by positivity
    have hB1 : 0 ≤ ε + 420 * M := by positivity
    have hB2 : 0 ≤ (ε + 420 * M) ^ 2 := sq_nonneg _
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_pos hexp_pos]
      have h1le : Real.exp (f δ) ≤ K := by dsimp only [K]; nlinarith
      exact le_trans hF_le (mul_le_mul_of_nonneg_right h1le (le_of_lt het_pos))
    · dsimp only [F']
      rw [abs_mul, abs_of_pos hexp_pos]
      have h2le : (ε + 420 * M) * Real.exp (f δ) ≤ K := by dsimp only [K]; nlinarith
      calc |f₁' t| * Real.exp (f₁ t)
          ≤ (ε + 420 * M) * (Real.exp (f δ) * Real.exp (-ε * t)) := by gcongr
        _ = ((ε + 420 * M) * Real.exp (f δ)) * Real.exp (-ε * t) := by ring
        _ ≤ K * Real.exp (-ε * t) := mul_le_mul_of_nonneg_right h2le (le_of_lt het_pos)
    · dsimp only [F'']
      have hpos_br : 0 ≤ (f₁' t) ^ 2 + f₁'' t := add_nonneg (sq_nonneg _) (hf1''_nonneg t ht)
      rw [abs_mul, abs_of_nonneg hpos_br, abs_of_pos hexp_pos]
      have hsq : (f₁' t) ^ 2 ≤ (ε + 420 * M) ^ 2 := by
        rw [← sq_abs (f₁' t)]; nlinarith [abs_nonneg (f₁' t)]
      have hf2 : f₁'' t ≤ 8400 * M / δ := le_trans (le_abs_self _) h2
      have h3le : ((ε + 420 * M) ^ 2 + 8400 * M / δ) * Real.exp (f δ) ≤ K := by
        dsimp only [K]; nlinarith
      calc ((f₁' t) ^ 2 + f₁'' t) * Real.exp (f₁ t)
          ≤ ((ε + 420 * M) ^ 2 + 8400 * M / δ) * (Real.exp (f δ) * Real.exp (-ε * t)) :=
            mul_le_mul (add_le_add hsq hf2) hF_le (le_of_lt hexp_pos) (by positivity)
        _ = (((ε + 420 * M) ^ 2 + 8400 * M / δ) * Real.exp (f δ)) * Real.exp (-ε * t) := by ring
        _ ≤ K * Real.exp (-ε * t) := mul_le_mul_of_nonneg_right h3le (le_of_lt het_pos)

private lemma mollified_tendsto {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ici 0) f) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ =>
      let δ : ℝ := 1 / ((n : ℝ) + 1)
      Real.exp (-δ * t + ∫ s in (0 : ℝ)..1, f (t + δ + δ * s) * bump s))
      atTop (𝓝 (Real.exp (f t))) := by
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by
    have := hf_conv.continuousOn_interior
    rwa [interior_Ici] at this
  have hcont_at : ContinuousAt f t := hf_cont.continuousAt (Ioi_mem_nhds ht)
  refine Real.continuous_exp.continuousAt.tendsto.comp ?_
  have h1 : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1)) * t) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg.mul_const t
    simpa using this
  have h2 : Tendsto (fun n : ℕ =>
      ∫ s in (0 : ℝ)..1, f (t + (1 / ((n : ℝ) + 1)) + (1 / ((n : ℝ) + 1)) * s) * bump s)
      atTop (𝓝 (f t)) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    rw [Metric.continuousAt_iff] at hcont_at
    obtain ⟨γ, hγ, hγ_ball⟩ := hcont_at (η / 2) (half_pos hη)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / γ)
    refine ⟨N, fun n hn => ?_⟩
    set δ : ℝ := 1 / ((n : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    have h2δ : 2 * δ < γ := by
      have hn' : (2 / γ) < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      dsimp only [δ]
      rw [mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have := (div_lt_iff₀ hγ).mp hn'
      linarith [mul_comm γ ((n : ℝ) + 1)]
    have hci : IntervalIntegrable (fun s => f (t + δ + δ * s) * bump s) volume 0 1 := by
      have hc : ContinuousOn (fun s => f (t + δ + δ * s) * bump s) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le (by norm_num)]
        refine (hf_cont.comp (by fun_prop : ContinuousOn (fun s => t + δ + δ * s) (Set.Icc 0 1))
          (fun s hs => Set.mem_Ioi.mpr (by nlinarith [hs.1]))).mul continuous_bump.continuousOn
      exact hc.intervalIntegrable
    have hft_eq : f t = ∫ s in (0 : ℝ)..1, f t * bump s := by
      rw [intervalIntegral.integral_const_mul, bump_integral, mul_one]
    rw [Real.dist_eq, hft_eq,
      ← intervalIntegral.integral_sub hci ((continuous_bump.intervalIntegrable 0 1).const_mul _)]
    have hle : |∫ s in (0 : ℝ)..1, (f (t + δ + δ * s) * bump s - f t * bump s)| ≤ η / 2 := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 1)
        (μ := volume) (f := fun s => f (t + δ + δ * s) * bump s - f t * bump s) (by norm_num)
      rw [Real.norm_eq_abs] at h1
      refine le_trans h1 ?_
      calc (∫ s in (0 : ℝ)..1, ‖f (t + δ + δ * s) * bump s - f t * bump s‖)
          ≤ ∫ s in (0 : ℝ)..1, (η / 2) * bump s := by
            refine intervalIntegral.integral_mono_on (by norm_num)
              (hci.sub ((continuous_bump.intervalIntegrable 0 1).const_mul _)).norm
              ((continuous_bump.intervalIntegrable 0 1).const_mul _) (fun s hs => ?_)
            have hfact : f (t + δ + δ * s) * bump s - f t * bump s =
                (f (t + δ + δ * s) - f t) * bump s := by ring
            rw [hfact, Real.norm_eq_abs, abs_mul, abs_of_nonneg (bump_nonneg s)]
            have hdist : dist (t + δ + δ * s) t < γ := by
              rw [Real.dist_eq, show t + δ + δ * s - t = δ + δ * s by ring,
                abs_of_pos (by nlinarith [hs.1])]
              nlinarith [hs.2]
            have hclose : |f (t + δ + δ * s) - f t| < η / 2 := by
              simpa [Real.dist_eq] using hγ_ball hdist
            exact mul_le_mul_of_nonneg_right (le_of_lt hclose) (bump_nonneg s)
        _ = (η / 2) * ∫ s in (0 : ℝ)..1, bump s := intervalIntegral.integral_const_mul _ _
        _ = η / 2 := by rw [bump_integral, mul_one]
    linarith
  simpa using h1.add h2

/-! ### Section 5: Measurability, integrability, positivity, evenness, and main theorem -/

private lemma inClass_measurable {p : ℝ → ℝ}
    (hp_pos : ∀ x, 0 < p x) (hp_even : Function.Even p)
    (hp_conv : ConvexOn ℝ (Set.Ici 0) (fun x => Real.log (p (Real.sqrt x)))) :
    Measurable p := by
  have hf_cont : ContinuousOn (fun x => Real.log (p (Real.sqrt x))) (Set.Ioi 0) := by
    have := hp_conv.continuousOn_interior
    rwa [interior_Ici] at this
  have hcont_ne : ContinuousOn p ({0}ᶜ : Set ℝ) := by
    have heq : Set.EqOn p (fun y => Real.exp (Real.log (p (Real.sqrt (y ^ 2))))) ({0}ᶜ : Set ℝ) := by
      intro y _
      dsimp only
      rw [Real.sqrt_sq_eq_abs]
      have habs : p |y| = p y := by
        rcases le_or_gt 0 y with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, hp_even y]
      rw [habs, Real.exp_log (hp_pos y)]
    have hc : ContinuousOn (fun y => Real.exp (Real.log (p (Real.sqrt (y ^ 2))))) ({0}ᶜ : Set ℝ) := by
      refine Real.continuous_exp.comp_continuousOn ?_
      exact hf_cont.comp (continuousOn_pow 2) (fun y hy => sq_pos_of_ne_zero hy)
    exact hc.congr heq
  refine measurable_of_isOpen (fun U hU => ?_)
  have h1 : MeasurableSet (p ⁻¹' U ∩ ({0}ᶜ : Set ℝ)) := by
    have hopen : IsOpen (({0}ᶜ : Set ℝ) ∩ p ⁻¹' U) :=
      hcont_ne.isOpen_inter_preimage isOpen_compl_singleton hU
    rw [Set.inter_comm] at hopen
    exact hopen.measurableSet
  have h2 : MeasurableSet (p ⁻¹' U ∩ ({0} : Set ℝ)) := by
    by_cases h0 : p 0 ∈ U
    · have : p ⁻¹' U ∩ ({0} : Set ℝ) = {0} := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ h0, h⟩⟩
      rw [this]; exact measurableSet_singleton 0
    · have : p ⁻¹' U ∩ ({0} : Set ℝ) = ∅ := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hy hyeq; subst hyeq; exact h0 hy
      rw [this]; exact MeasurableSet.empty
  have hunion : p ⁻¹' U = (p ⁻¹' U ∩ ({0}ᶜ : Set ℝ)) ∪ (p ⁻¹' U ∩ ({0} : Set ℝ)) := by
    ext y; by_cases h : y = 0 <;> simp [h]
  rw [hunion]
  exact h1.union h2

private lemma main_proof (p q : ℝ → ℝ)
    (hp_int : Integrable p) (hp_one : (∫ x, p x) = 1) (hp_pos : ∀ x, 0 < p x)
    (hp_even : Function.Even p)
    (hp_conv : ConvexOn ℝ (Set.Ici 0) (fun x => Real.log (p (Real.sqrt x))))
    (hq_int : Integrable q) (hq_one : (∫ x, q x) = 1) (hq_pos : ∀ x, 0 < q x)
    (hq_even : Function.Even q)
    (hq_conv : ConvexOn ℝ (Set.Ici 0) (fun x => Real.log (q (Real.sqrt x)))) :
    let r := fun x => ∫ y, p y * q (x - y)
    Integrable r ∧ (∫ x, r x) = 1 ∧ (∀ x, 0 < r x) ∧
      Function.Even r ∧ ConvexOn ℝ (Set.Ici 0) (fun x => Real.log (r (Real.sqrt x))) := by
  intro r
  have hp_meas : Measurable p := inClass_measurable hp_pos hp_even hp_conv
  have hq_meas : Measurable q := inClass_measurable hq_pos hq_even hq_conv
  have hp_bd : ∀ y, p y ≤ p 0 := inClass_p_le_zero hp_int hp_pos hp_even hp_conv
  have hq_bd : ∀ y, q y ≤ q 0 := inClass_p_le_zero hq_int hq_pos hq_even hq_conv
  have hpq_int : ∀ x, Integrable (fun y => p y * q (x - y)) := by
    intro x
    refine (hp_int.const_mul (q 0)).mono'
      (hp_meas.mul (hq_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (hp_pos y)) (le_of_lt (hq_pos _)))]
      have h1 := hq_bd (x - y)
      have h2 := le_of_lt (hp_pos y)
      nlinarith)
  -- Positivity of r
  have hr_pos : ∀ x, 0 < r x := by
    intro x
    have hpos : ∀ y, 0 < p y * q (x - y) := fun y => mul_pos (hp_pos y) (hq_pos (x - y))
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun y => le_of_lt (hpos y)) (hpq_int x)]
    have hsupp : Function.support (fun y => p y * q (x - y)) = Set.univ := by
      ext y
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact ne_of_gt (hpos y)
    rw [hsupp]; simp
  -- Evenness of r
  have hr_even : Function.Even r := by
    intro x
    dsimp only [r]
    rw [← MeasureTheory.integral_neg_eq_self (fun y => p y * q (-x - y)) volume]
    congr 1; ext y
    have h1 : p (-y) = p y := hp_even y
    have h2 : q (-x - -y) = q (x - y) := by
      have : -x - -y = -(x - y) := by ring
      rw [this, hq_even (x - y)]
    rw [h1, h2]
  -- Integrability of r and ∫ r = 1 via Tonelli
  have hr_meas : Measurable r := by
    have h2 : StronglyMeasurable (fun z : ℝ × ℝ => p z.2 * q (z.1 - z.2)) :=
      ((hp_meas.comp measurable_snd).mul
        (hq_meas.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
    exact h2.integral_prod_right.measurable
  have hlint_r : (∫⁻ x, ENNReal.ofReal (r x)) = 1 := by
    have hinner : ∀ x, ENNReal.ofReal (r x) = ∫⁻ y, ENNReal.ofReal (p y * q (x - y)) := fun x =>
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hpq_int x)
        (Eventually.of_forall (fun y => mul_nonneg (le_of_lt (hp_pos y)) (le_of_lt (hq_pos _))))
    simp_rw [hinner]
    have hmeas2 : AEMeasurable (fun z : ℝ × ℝ => ENNReal.ofReal (p z.2 * q (z.1 - z.2)))
        (volume.prod volume) :=
      (ENNReal.measurable_ofReal.comp ((hp_meas.comp measurable_snd).mul
        (hq_meas.comp (measurable_fst.sub measurable_snd)))).aemeasurable
    rw [MeasureTheory.lintegral_lintegral_swap hmeas2]
    have hsplit : ∀ y, (∫⁻ x, ENNReal.ofReal (p y * q (x - y))) =
        ENNReal.ofReal (p y) * ∫⁻ x, ENNReal.ofReal (q x) := by
      intro y
      have heq : (fun x => ENNReal.ofReal (p y * q (x - y))) =
          (fun x => ENNReal.ofReal (p y) * ENNReal.ofReal (q (x - y))) := by
        ext x; exact ENNReal.ofReal_mul (le_of_lt (hp_pos y))
      have hmq : Measurable (fun x => ENNReal.ofReal (q (x - y))) :=
        ENNReal.measurable_ofReal.comp (hq_meas.comp (measurable_id.sub measurable_const))
      rw [heq, MeasureTheory.lintegral_const_mul _ hmq]
      rw [MeasureTheory.lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (q x)) y]
    simp_rw [hsplit]
    have hmp : Measurable (fun y => ENNReal.ofReal (p y)) :=
      ENNReal.measurable_ofReal.comp hp_meas
    rw [MeasureTheory.lintegral_mul_const _ hmp]
    have hp_l : (∫⁻ y, ENNReal.ofReal (p y)) = 1 := by
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hp_int
        (Eventually.of_forall (fun y => le_of_lt (hp_pos y))), hp_one, ENNReal.ofReal_one]
    have hq_l : (∫⁻ x, ENNReal.ofReal (q x)) = 1 := by
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hq_int
        (Eventually.of_forall (fun x => le_of_lt (hq_pos x))), hq_one, ENNReal.ofReal_one]
    rw [hp_l, hq_l, mul_one]
  have hr_int : Integrable r := by
    refine ⟨hr_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x => le_of_lt (hr_pos x))), hlint_r]
    exact ENNReal.one_lt_top
  have hr_one : (∫ x, r x) = 1 := by
    have h := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hr_int
      (Eventually.of_forall (fun x => le_of_lt (hr_pos x)))
    rw [hlint_r] at h
    have h1 : ENNReal.ofReal (∫ x, r x) = ENNReal.ofReal 1 := by simpa using h
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun x => le_of_lt (hr_pos x)))
      zero_le_one).mp h1
  -- Convexity of t ↦ log (r (sqrt t)) on Ici 0 via mollified smooth approximations
  have hr_conv : ConvexOn ℝ (Set.Ici 0) (fun t => Real.log (r (Real.sqrt t))) := by
    set f := fun t => Real.log (p (Real.sqrt t))
    set g := fun t => Real.log (q (Real.sqrt t))
    have hf_anti : AntitoneOn f (Set.Ici 0) := inClass_f_antitone hp_int hp_pos hp_even hp_conv
    have hg_anti : AntitoneOn g (Set.Ici 0) := inClass_f_antitone hq_int hq_pos hq_even hq_conv
    have hp_eq_exp : ∀ y : ℝ, p y = Real.exp (f (y ^ 2)) := by
      intro y
      dsimp only [f]
      rw [Real.sqrt_sq_eq_abs]
      have habs : p |y| = p y := by
        rcases le_or_gt 0 y with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, hp_even y]
      rw [habs, Real.exp_log (hp_pos y)]
    have hq_eq_exp : ∀ z : ℝ, q z = Real.exp (g (z ^ 2)) := by
      intro z
      dsimp only [g]
      rw [Real.sqrt_sq_eq_abs]
      have habs : q |z| = q z := by
        rcases le_or_gt 0 z with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, hq_even z]
      rw [habs, Real.exp_log (hq_pos z)]
    let δn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    let Fn : ℕ → ℝ → ℝ := fun n t =>
      Real.exp (-δn n * t + ∫ s in (0 : ℝ)..1, f (t + δn n + δn n * s) * bump s)
    let Gn : ℕ → ℝ → ℝ := fun n t =>
      Real.exp (-δn n * t + ∫ s in (0 : ℝ)..1, g (t + δn n + δn n * s) * bump s)
    let rn : ℕ → ℝ → ℝ := fun n x => ∫ y, Fn n (y ^ 2) * Gn n ((x - y) ^ 2)
    have hrn_conv : ∀ n : ℕ, ConvexOn ℝ (Set.Ici 0) (fun t => Real.log (rn n (Real.sqrt t))) := by
      intro n
      have hδ : 0 < δn n := by dsimp [δn]; positivity
      obtain ⟨hFn, _⟩ := mollified_smoothHyp hp_conv hf_anti hδ hδ
      obtain ⟨hGn, _⟩ := mollified_smoothHyp hq_conv hg_anti hδ hδ
      exact smooth_conv_log_convex hFn hGn
    have hrn_tendsto : ∀ x : ℝ, Tendsto (fun n => rn n x) atTop (𝓝 (r x)) := by
      intro x
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun y => p y * q (x - y))
        ?_ (hpq_int x) ?_ ?_
      · intro n
        have hδ : 0 < δn n := by dsimp [δn]; positivity
        obtain ⟨hFn, _⟩ := mollified_smoothHyp hp_conv hf_anti hδ hδ
        obtain ⟨hGn, _⟩ := mollified_smoothHyp hq_conv hg_anti hδ hδ
        have hc1 : Continuous (fun y : ℝ => Fn n (y ^ 2)) :=
          hFn.cont_F.comp_continuous (continuous_pow 2) (fun y => Set.mem_Ici.mpr (sq_nonneg y))
        have hc2 : Continuous (fun y : ℝ => Gn n ((x - y) ^ 2)) :=
          hGn.cont_F.comp_continuous ((continuous_const.sub continuous_id).pow 2)
            (fun y => Set.mem_Ici.mpr (sq_nonneg (x - y)))
        exact (hc1.mul hc2).aestronglyMeasurable
      · intro n
        have hδ : 0 < δn n := by dsimp [δn]; positivity
        obtain ⟨_, hFn_le⟩ := mollified_smoothHyp hp_conv hf_anti hδ hδ
        obtain ⟨_, hGn_le⟩ := mollified_smoothHyp hq_conv hg_anti hδ hδ
        exact Eventually.of_forall (fun y => by
          have h1 : 0 < Fn n (y ^ 2) := Real.exp_pos _
          have h2 : 0 < Gn n ((x - y) ^ 2) := Real.exp_pos _
          rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt h1) (le_of_lt h2)),
            hp_eq_exp y, hq_eq_exp (x - y)]
          have hF : Fn n (y ^ 2) ≤ Real.exp (f (y ^ 2)) :=
            Real.exp_le_exp.mpr (hFn_le (y ^ 2) (sq_nonneg y))
          have hG : Gn n ((x - y) ^ 2) ≤ Real.exp (g ((x - y) ^ 2)) :=
            Real.exp_le_exp.mpr (hGn_le ((x - y) ^ 2) (sq_nonneg _))
          exact mul_le_mul hF hG (le_of_lt h2) (le_of_lt (Real.exp_pos _)))
      · have hzero : volume ({0, x} : Set ℝ) = 0 := by
          exact (Set.toFinite ({0, x} : Set ℝ)).measure_zero volume
        have hae : ∀ᵐ y : ℝ, y ∉ ({0, x} : Set ℝ) := by
          rw [ae_iff]
          have hset : {y : ℝ | ¬ y ∉ ({0, x} : Set ℝ)} = ({0, x} : Set ℝ) := by
            ext y; exact not_not
          rw [hset]
          exact hzero
        filter_upwards [hae] with y hy
        have hy0 : y ≠ 0 := fun h => hy (by simp [h])
        have hxy0 : x - y ≠ 0 := fun h => hy (by simp [sub_eq_zero.mp h])
        have h1 : Tendsto (fun n => Fn n (y ^ 2)) atTop (𝓝 (p y)) := by
          rw [hp_eq_exp y]; exact mollified_tendsto hp_conv (sq_pos_of_ne_zero hy0)
        have h2 : Tendsto (fun n => Gn n ((x - y) ^ 2)) atTop (𝓝 (q (x - y))) := by
          rw [hq_eq_exp (x - y)]; exact mollified_tendsto hq_conv (sq_pos_of_ne_zero hxy0)
        exact h1.mul h2
    refine ⟨convex_Ici 0, ?_⟩
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    rw [Set.mem_Ici] at ht₁ ht₂
    have hlog_lim : ∀ t ≥ (0 : ℝ),
        Tendsto (fun n => Real.log (rn n (Real.sqrt t))) atTop (𝓝 (Real.log (r (Real.sqrt t)))) :=
      fun t _ => (Real.continuousAt_log (ne_of_gt (hr_pos (Real.sqrt t)))).tendsto.comp
        (hrn_tendsto (Real.sqrt t))
    have ht12 : 0 ≤ a * t₁ + b * t₂ := add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)
    have hL := hlog_lim (a * t₁ + b * t₂) ht12
    have hR := ((hlog_lim t₁ ht₁).const_mul a).add ((hlog_lim t₂ ht₂).const_mul b)
    have hle : ∀ n : ℕ, Real.log (rn n (Real.sqrt (a * t₁ + b * t₂))) ≤
        a * Real.log (rn n (Real.sqrt t₁)) + b * Real.log (rn n (Real.sqrt t₂)) := fun n => by
      simpa only [smul_eq_mul] using (hrn_conv n).2 (Set.mem_Ici.mpr ht₁)
        (Set.mem_Ici.mpr ht₂) ha hb hab
    simpa only [smul_eq_mul] using le_of_tendsto_of_tendsto hL hR (Eventually.of_forall hle)
  exact ⟨hr_int, hr_one, hr_pos, hr_even, hr_conv⟩

end OMA_mo_476529_Proof

theorem OMA.mo476529_root : type_of% @OMA.S_mo_476529.main := by
  intro p q hp hq
  rcases hp with ⟨hp_int, hp_one, hp_pos, hp_even, hp_conv⟩
  rcases hq with ⟨hq_int, hq_one, hq_pos, hq_even, hq_conv⟩
  exact OMA_mo_476529_Proof.main_proof p q hp_int hp_one hp_pos hp_even hp_conv
    hq_int hq_one hq_pos hq_even hq_conv

theorem OMA.solution : OMA.R_mo_476529_R1.H3 :=
  fun p q _ _ hp hq => OMA.mo476529_root p q hp hq
