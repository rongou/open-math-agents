import OMAStatements.S_mo_333048

section

open Classical MeasureTheory

private noncomputable def psi (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (1 - t ^ 2) ^ 2 else 0

private noncomputable def psiDeriv (t : ℝ) : ℝ :=
  if |t| ≤ 1 then -4 * t * (1 - t ^ 2) else 0

private lemma psi_zero : psi 0 = 1 := by
  simp [psi]

private lemma psi_nonneg (t : ℝ) : 0 ≤ psi t := by
  unfold psi
  split_ifs <;> positivity

private lemma psi_le_one (t : ℝ) : psi t ≤ 1 := by
  unfold psi
  split_ifs with h
  · have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_le.mp h]
    have h2 : 1 - t ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · norm_num

private lemma psiDeriv_abs_le (t : ℝ) : |psiDeriv t| ≤ 4 := by
  unfold psiDeriv
  split_ifs with h
  · have ht : -1 ≤ t ∧ t ≤ 1 := abs_le.mp h
    have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith
    have h2 : 1 - t ^ 2 ≤ 1 := by nlinarith
    rw [abs_le]
    constructor <;> nlinarith
  · norm_num

private lemma hasDerivAt_psi (t : ℝ) : HasDerivAt psi (psiDeriv t) t := by
  rcases lt_trichotomy |t| 1 with hlt | heq | hgt
  · have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds t := Ioo_mem_nhds (abs_lt.mp hlt).1 (abs_lt.mp hlt).2
    have heq_nhds : psi =ᶠ[nhds t] fun s : ℝ => (1 - s ^ 2) ^ 2 := by
      filter_upwards [hmem] with s hs
      simp [psi, abs_le.mpr ⟨le_of_lt hs.1, le_of_lt hs.2⟩]
    have hd : HasDerivAt (fun s : ℝ => (1 - s ^ 2) ^ 2) (-4 * t * (1 - t ^ 2)) t := by
      have h2 := ((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).pow 2
      have hval : (2 : ℕ) * (1 - t ^ 2) ^ (2 - 1) * -((2 : ℕ) * t ^ (2 - 1)) = -4 * t * (1 - t ^ 2) := by
        norm_num; ring
      rwa [hval] at h2
    rw [psiDeriv, if_pos (le_of_lt hlt)]
    exact hd.congr_of_eventuallyEq heq_nhds
  · rw [psiDeriv, if_pos (le_of_eq heq)]
    have hval : -4 * t * (1 - t ^ 2) = 0 := by
      have ht2 : t ^ 2 = 1 := by
        rw [← sq_abs, heq]; norm_num
      rw [ht2]; ring
    rw [hval]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hpsi_t : psi t = 0 := by
      have ht2 : t ^ 2 = 1 := by rw [← sq_abs, heq]; norm_num
      simp [psi, le_of_eq heq, ht2]
    simp only [hpsi_t, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos (by positivity : (0 : ℝ) < c / 9))] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hh1 : |h| < 1 := lt_of_lt_of_le hh (min_le_left _ _)
    have hh2 : |h| < c / 9 := lt_of_lt_of_le hh (min_le_right _ _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    unfold psi
    split_ifs with hs
    · have hts : |1 - (t + h) ^ 2| ≤ 3 * |h| := by
        have ht2 : t ^ 2 = 1 := by rw [← sq_abs, heq]; norm_num
        have hdiff : 1 - (t + h) ^ 2 = -(2 * t + h) * h := by linarith
        rw [hdiff, abs_mul, abs_neg]
        have hbound : |2 * t + h| ≤ 3 := by
          calc |2 * t + h| ≤ |2 * t| + |h| := abs_add_le _ _
            _ = 2 * |t| + |h| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            _ ≤ 2 * 1 + 1 := by linarith [heq, hh1]
            _ = 3 := by norm_num
        exact mul_le_mul_of_nonneg_right hbound (abs_nonneg h)
      rw [abs_pow]
      have h0 : 0 ≤ |1 - (t + h) ^ 2| := abs_nonneg _
      have hsq : |1 - (t + h) ^ 2| ^ 2 ≤ (3 * |h|) ^ 2 := by nlinarith
      nlinarith [abs_nonneg h]
    · simp; positivity
  · have hopen : IsOpen {s : ℝ | 1 < |s|} := isOpen_lt continuous_const continuous_abs
    have hmem : {s : ℝ | 1 < |s|} ∈ nhds t := hopen.mem_nhds hgt
    have heq_nhds : psi =ᶠ[nhds t] fun _ : ℝ => (0 : ℝ) := by
      filter_upwards [hmem] with s hs
      simp [psi, not_le.mpr hs]
    rw [psiDeriv, if_neg (not_le.mpr hgt)]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq_nhds

private lemma continuous_psiDeriv : Continuous psiDeriv := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy |t| 1 with hlt | heq | hgt
  · have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds t := Ioo_mem_nhds (abs_lt.mp hlt).1 (abs_lt.mp hlt).2
    have heq_nhds : psiDeriv =ᶠ[nhds t] fun s : ℝ => -4 * s * (1 - s ^ 2) := by
      filter_upwards [hmem] with s hs
      simp [psiDeriv, abs_le.mpr ⟨le_of_lt hs.1, le_of_lt hs.2⟩]
    exact ((continuous_const.mul continuous_id).mul
      (continuous_const.sub (continuous_pow 2))).continuousAt.congr heq_nhds.symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hval : psiDeriv t = 0 := by
      have ht2 : t ^ 2 = 1 := by rw [← sq_abs, heq]; norm_num
      simp [psiDeriv, le_of_eq heq, ht2]
    refine ⟨min 1 (ε / 13), lt_min one_pos (by positivity), ?_⟩
    intro s hs
    rw [Real.dist_eq, hval, sub_zero]
    rw [Real.dist_eq] at hs
    have hs1 : |s - t| < 1 := lt_of_lt_of_le hs (min_le_left _ _)
    have hs2 : |s - t| < ε / 13 := lt_of_lt_of_le hs (min_le_right _ _)
    unfold psiDeriv
    split_ifs with hle
    · have ht2 : t ^ 2 = 1 := by rw [← sq_abs, heq]; norm_num
      have hdiff : 1 - s ^ 2 = -(s + t) * (s - t) := by linarith
      have hs_abs : |s| ≤ 1 := hle
      have hst : |s + t| ≤ 2 := by
        calc |s + t| ≤ |s| + |t| := abs_add_le _ _
          _ ≤ 1 + 1 := by linarith [heq, hs_abs]
          _ = 2 := by norm_num
      rw [hdiff, abs_mul, abs_mul, abs_mul, abs_neg, abs_neg,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      have h1 : 4 * |s| * |s + t| ≤ 8 := by nlinarith [abs_nonneg s, abs_nonneg (s + t)]
      nlinarith [abs_nonneg (s - t)]
    · simpa using hε
  · have hopen : IsOpen {s : ℝ | 1 < |s|} := isOpen_lt continuous_const continuous_abs
    have hmem : {s : ℝ | 1 < |s|} ∈ nhds t := hopen.mem_nhds hgt
    have heq_nhds : psiDeriv =ᶠ[nhds t] fun _ : ℝ => (0 : ℝ) := by
      filter_upwards [hmem] with s hs
      simp [psiDeriv, not_le.mpr hs]
    exact continuousAt_const.congr heq_nhds.symm

private noncomputable def psiPer (r : ℝ) (t : ℝ) : ℝ :=
  psi ((Int.fract t - 1 / 2) / r)

private noncomputable def psiPerDeriv (r : ℝ) (t : ℝ) : ℝ :=
  psiDeriv ((Int.fract t - 1 / 2) / r) / r

private lemma psiPer_add_one (r t : ℝ) : psiPer r (t + 1) = psiPer r t := by
  simp [psiPer, Int.fract_add_one]

private lemma psiPer_half {r : ℝ} (hr : 0 < r) : psiPer r (1 / 2) = 1 := by
  have hf : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  rw [psiPer, hf]
  simp [psi_zero]

private lemma psiPer_eq_zero_near_int {r t : ℝ} (hr : 0 < r) (hr8 : r ≤ 1 / 8)
    (ht : Int.fract t < 1 / 4 ∨ 3 / 4 < Int.fract t) :
    psiPer r t = 0 ∧ psiPerDeriv r t = 0 := by
  have habs : 1 / 4 < |Int.fract t - 1 / 2| := by
    rcases ht with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hgt : 1 < |(Int.fract t - 1 / 2) / r| := by
    rw [abs_div, abs_of_pos hr, one_lt_div hr]
    linarith
  have hnot : ¬ |(Int.fract t - 1 / 2) / r| ≤ 1 := not_le.mpr hgt
  exact ⟨by rw [psiPer, psi, if_neg hnot], by rw [psiPerDeriv, psiDeriv, if_neg hnot, zero_div]⟩

private lemma hasDerivAt_psiPer {r : ℝ} (hr : 0 < r) (hr8 : r ≤ 1 / 8) (t : ℝ) :
    HasDerivAt (psiPer r) (psiPerDeriv r t) t := by
  by_cases h0 : Int.fract t = 0
  · have hmem : Set.Ioo (t - 1 / 4) (t + 1 / 4) ∈ nhds t :=
      Ioo_mem_nhds (by linarith) (by linarith)
    have ht_eq : (⌊t⌋ : ℝ) = t := by
      have := Int.fract_add_floor t
      linarith
    have heq_nhds : psiPer r =ᶠ[nhds t] fun _ : ℝ => (0 : ℝ) := by
      filter_upwards [hmem] with s hs
      have hnear : Int.fract s < 1 / 4 ∨ 3 / 4 < Int.fract s := by
        by_cases hst : t ≤ s
        · left
          have hfl : ⌊s⌋ = ⌊t⌋ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith [hs.2]⟩
          simp only [Int.fract, hfl, ht_eq]
          linarith [hs.2]
        · right
          have hfl : ⌊s⌋ = ⌊t⌋ - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hs.1], by push_cast; linarith⟩
          simp only [Int.fract, hfl]
          push_cast
          linarith [hs.1, ht_eq]
      exact (psiPer_eq_zero_near_int hr hr8 hnear).1
    have hzd : psiPerDeriv r t = 0 := (psiPer_eq_zero_near_int hr hr8 (Or.inl (by linarith))).2
    rw [hzd]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq_nhds
  · have hpos : 0 < Int.fract t := lt_of_le_of_ne (Int.fract_nonneg t) (Ne.symm h0)
    have hlt1 : Int.fract t < 1 := Int.fract_lt_one t
    have hmem : Set.Ioo ((⌊t⌋ : ℝ)) ((⌊t⌋ : ℝ) + 1) ∈ nhds t := by
      apply Ioo_mem_nhds
      · have := Int.fract_add_floor t; linarith
      · have := Int.fract_add_floor t; linarith
    have heq_nhds : psiPer r =ᶠ[nhds t] fun s : ℝ => psi ((s - (⌊t⌋ : ℝ) - 1 / 2) / r) := by
      filter_upwards [hmem] with s hs
      have hfl : ⌊s⌋ = ⌊t⌋ := Int.floor_eq_iff.mpr ⟨le_of_lt hs.1, hs.2⟩
      simp [psiPer, Int.fract, hfl]
    have hlin : HasDerivAt (fun s : ℝ => (s - (⌊t⌋ : ℝ) - 1 / 2) / r) (1 / r) t := by
      have h1 : HasDerivAt (fun s : ℝ => s - (⌊t⌋ : ℝ) - 1 / 2) 1 t := by
        simpa using ((hasDerivAt_id t).sub_const ((⌊t⌋ : ℝ))).sub_const (1 / 2 : ℝ)
      exact h1.div_const r
    have hcomp := (hasDerivAt_psi ((t - (⌊t⌋ : ℝ) - 1 / 2) / r)).comp t hlin
    have hval : psiDeriv ((t - (⌊t⌋ : ℝ) - 1 / 2) / r) * (1 / r) = psiPerDeriv r t := by
      rw [psiPerDeriv, Int.fract]
      ring
    rw [← hval]
    exact hcomp.congr_of_eventuallyEq heq_nhds

private lemma continuous_psiPerDeriv {r : ℝ} (hr : 0 < r) (hr8 : r ≤ 1 / 8) :
    Continuous (psiPerDeriv r) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases h0 : Int.fract t = 0
  · have hmem : Set.Ioo (t - 1 / 4) (t + 1 / 4) ∈ nhds t :=
      Ioo_mem_nhds (by linarith) (by linarith)
    have ht_eq : (⌊t⌋ : ℝ) = t := by
      have := Int.fract_add_floor t
      linarith
    have heq_nhds : psiPerDeriv r =ᶠ[nhds t] fun _ : ℝ => (0 : ℝ) := by
      filter_upwards [hmem] with s hs
      have hnear : Int.fract s < 1 / 4 ∨ 3 / 4 < Int.fract s := by
        by_cases hst : t ≤ s
        · left
          have hfl : ⌊s⌋ = ⌊t⌋ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith [hs.2]⟩
          simp only [Int.fract, hfl, ht_eq]
          linarith [hs.2]
        · right
          have hfl : ⌊s⌋ = ⌊t⌋ - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hs.1], by push_cast; linarith⟩
          simp only [Int.fract, hfl]
          push_cast
          linarith [hs.1, ht_eq]
      exact (psiPer_eq_zero_near_int hr hr8 hnear).2
    exact continuousAt_const.congr heq_nhds.symm
  · have hpos : 0 < Int.fract t := lt_of_le_of_ne (Int.fract_nonneg t) (Ne.symm h0)
    have hlt1 : Int.fract t < 1 := Int.fract_lt_one t
    have hmem : Set.Ioo ((⌊t⌋ : ℝ)) ((⌊t⌋ : ℝ) + 1) ∈ nhds t := by
      apply Ioo_mem_nhds
      · have := Int.fract_add_floor t; linarith
      · have := Int.fract_add_floor t; linarith
    have heq_nhds : psiPerDeriv r =ᶠ[nhds t] fun s : ℝ => psiDeriv ((s - (⌊t⌋ : ℝ) - 1 / 2) / r) / r := by
      filter_upwards [hmem] with s hs
      have hfl : ⌊s⌋ = ⌊t⌋ := Int.floor_eq_iff.mpr ⟨le_of_lt hs.1, hs.2⟩
      simp [psiPerDeriv, Int.fract, hfl]
    have hcont : Continuous fun s : ℝ => psiDeriv ((s - (⌊t⌋ : ℝ) - 1 / 2) / r) / r :=
      (continuous_psiDeriv.comp (((continuous_id.sub continuous_const).sub continuous_const).div_const r)).div_const r
    exact hcont.continuousAt.congr heq_nhds.symm

private lemma contDiff_psiPer {r : ℝ} (hr : 0 < r) (hr8 : r ≤ 1 / 8) :
    ContDiff ℝ 1 (psiPer r) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_psiPer hr hr8 t).differentiableAt, ?_⟩
  have hderiv : deriv (psiPer r) = psiPerDeriv r := by
    ext t
    exact (hasDerivAt_psiPer hr hr8 t).deriv
  rw [hderiv]
  exact continuous_psiPerDeriv hr hr8

private noncomputable def bumpU (r : ℝ) (x : Fin 3 → ℝ) : ℂ :=
  ((1 - psiPer r (x 0) * psiPer r (x 1) * psiPer r (x 2) : ℝ) : ℂ)

private lemma bumpU_periodic (r : ℝ) (i : Fin 3) (x : Fin 3 → ℝ) :
    bumpU r (Function.update x i (x i + 1)) = bumpU r x := by
  fin_cases i <;> simp [bumpU, psiPer_add_one]

private lemma contDiff_bumpU {r : ℝ} (hr : 0 < r) (hr8 : r ≤ 1 / 8) :
    ContDiff ℝ 1 (bumpU r) := by
  have hp := contDiff_psiPer hr hr8
  have hcoord : ∀ i : Fin 3, ContDiff ℝ 1 (fun x : Fin 3 → ℝ => psiPer r (x i)) := fun i =>
    hp.comp (contDiff_apply ℝ ℝ i)
  have hreal : ContDiff ℝ 1 (fun x : Fin 3 → ℝ =>
      1 - psiPer r (x 0) * psiPer r (x 1) * psiPer r (x 2)) :=
    contDiff_const.sub (((hcoord 0).mul (hcoord 1)).mul (hcoord 2))
  exact Complex.ofRealCLM.contDiff.comp hreal

private lemma bumpU_fderiv_single {r : ℝ} (hr : 0 < r) (hr8 : r ≤ 1 / 8)
    (x : Fin 3 → ℝ) (i : Fin 3) :
    ‖fderiv ℝ (bumpU r) x (Pi.single i (1 : ℝ))‖ =
      |(match i with
        | 0 => -(psiPerDeriv r (x 0) * psiPer r (x 1) * psiPer r (x 2))
        | 1 => -(psiPer r (x 0) * psiPerDeriv r (x 1) * psiPer r (x 2))
        | 2 => -(psiPer r (x 0) * psiPer r (x 1) * psiPerDeriv r (x 2)))| := by
  have hdiff : DifferentiableAt ℝ (bumpU r) x :=
    (contDiff_bumpU hr hr8).differentiable (by decide) x
  have hline : HasDerivAt (fun t : ℝ => x + t • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x
    simpa using h1
  have hcomp : HasDerivAt (fun t : ℝ => bumpU r (x + t • Pi.single i (1 : ℝ)))
      (fderiv ℝ (bumpU r) x (Pi.single i (1 : ℝ))) 0 := by
    have hfx : HasFDerivAt (bumpU r) (fderiv ℝ (bumpU r) x) (x + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
      simpa using hdiff.hasFDerivAt
    exact hfx.comp_hasDerivAt 0 hline
  have hcomp2 : HasDerivAt (fun t : ℝ => bumpU r (x + t • Pi.single i (1 : ℝ)))
      ((match i with
        | 0 => -(psiPerDeriv r (x 0) * psiPer r (x 1) * psiPer r (x 2))
        | 1 => -(psiPer r (x 0) * psiPerDeriv r (x 1) * psiPer r (x 2))
        | 2 => -(psiPer r (x 0) * psiPer r (x 1) * psiPerDeriv r (x 2)) : ℝ) : ℂ) 0 := by
    fin_cases i <;> dsimp
    · have hf : (fun t : ℝ => bumpU r (x + t • Pi.single (0 : Fin 3) (1 : ℝ))) =
          fun t : ℝ => ((1 - psiPer r (x 0 + t) * psiPer r (x 1) * psiPer r (x 2) : ℝ) : ℂ) := by
        ext t; simp [bumpU]
      rw [hf]
      have h1 : HasDerivAt (fun t : ℝ => psiPer r (x 0 + t)) (psiPerDeriv r (x 0)) 0 := by
        have hadd : HasDerivAt (fun t : ℝ => x 0 + t) 1 0 := (hasDerivAt_id 0).const_add (x 0)
        have h := (hasDerivAt_psiPer hr hr8 (x 0 + 0)).comp 0 hadd
        rw [add_zero, mul_one] at h
        exact h
      have h2 : HasDerivAt (fun t : ℝ => 1 - psiPer r (x 0 + t) * psiPer r (x 1) * psiPer r (x 2))
          (-(psiPerDeriv r (x 0) * psiPer r (x 1) * psiPer r (x 2))) 0 :=
        ((h1.mul_const (psiPer r (x 1))).mul_const (psiPer r (x 2))).const_sub (1 : ℝ)
      exact h2.ofReal_comp
    · have hf : (fun t : ℝ => bumpU r (x + t • Pi.single (1 : Fin 3) (1 : ℝ))) =
          fun t : ℝ => ((1 - psiPer r (x 0) * psiPer r (x 1 + t) * psiPer r (x 2) : ℝ) : ℂ) := by
        ext t; simp [bumpU]
      rw [hf]
      have h1 : HasDerivAt (fun t : ℝ => psiPer r (x 1 + t)) (psiPerDeriv r (x 1)) 0 := by
        have hadd : HasDerivAt (fun t : ℝ => x 1 + t) 1 0 := (hasDerivAt_id 0).const_add (x 1)
        have h := (hasDerivAt_psiPer hr hr8 (x 1 + 0)).comp 0 hadd
        rw [add_zero, mul_one] at h
        exact h
      have h2 : HasDerivAt (fun t : ℝ => 1 - psiPer r (x 0) * psiPer r (x 1 + t) * psiPer r (x 2))
          (-(psiPer r (x 0) * psiPerDeriv r (x 1) * psiPer r (x 2))) 0 :=
        ((h1.const_mul (psiPer r (x 0))).mul_const (psiPer r (x 2))).const_sub (1 : ℝ)
      exact h2.ofReal_comp
    · have hf : (fun t : ℝ => bumpU r (x + t • Pi.single (2 : Fin 3) (1 : ℝ))) =
          fun t : ℝ => ((1 - psiPer r (x 0) * psiPer r (x 1) * psiPer r (x 2 + t) : ℝ) : ℂ) := by
        ext t; simp [bumpU]
      rw [hf]
      have h1 : HasDerivAt (fun t : ℝ => psiPer r (x 2 + t)) (psiPerDeriv r (x 2)) 0 := by
        have hadd : HasDerivAt (fun t : ℝ => x 2 + t) 1 0 := (hasDerivAt_id 0).const_add (x 2)
        have h := (hasDerivAt_psiPer hr hr8 (x 2 + 0)).comp 0 hadd
        rw [add_zero, mul_one] at h
        exact h
      have h2 : HasDerivAt (fun t : ℝ => 1 - psiPer r (x 0) * psiPer r (x 1) * psiPer r (x 2 + t))
          (-(psiPer r (x 0) * psiPer r (x 1) * psiPerDeriv r (x 2))) 0 :=
        (h1.const_mul (psiPer r (x 0) * psiPer r (x 1))).const_sub (1 : ℝ)
      exact h2.ofReal_comp
  rw [hcomp.unique hcomp2, Complex.norm_real, Real.norm_eq_abs]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333048.main) := by
  intro hmain
  obtain ⟨ε, hε, hu⟩ := hmain 3 (by norm_num) (1 / 2) (by norm_num)
  set r : ℝ := min (1 / 8) (ε / 1000)
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr8 : r ≤ 1 / 8 := min_le_left _ _
  have hrε : r ≤ ε / 1000 := min_le_right _ _
  let Q : Set (Fin 3 → ℝ) := Set.univ.pi (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1)
  let B : Set (Fin 3 → ℝ) := Set.univ.pi (fun _ : Fin 3 => Set.Icc (1 / 2 - r) (1 / 2 + r))
  have hBQ : B ⊆ Q := by
    intro x hx i _
    have hxi := hx i (Set.mem_univ i)
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  let E : (Fin 3 → ℝ) → ℝ := fun x =>
    (∑ i : Fin 3, ‖fderiv ℝ (bumpU r) x (Pi.single i (1 : ℝ))‖ ^ 2) +
      (1 / 2 : ℝ) * (1 - ‖bumpU r x‖ ^ 2) ^ 2
  have hE_nonneg : ∀ x, 0 ≤ E x := fun x => by
    dsimp [E]
    positivity
  have hE_le : ∀ x ∈ Q, E x ≤ B.indicator (fun _ => 48 / r ^ 2 + 1 / 2) x := by
    intro x hx
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB]
      dsimp [E]
      have hpsi01 : ∀ j : Fin 3, 0 ≤ psiPer r (x j) ∧ psiPer r (x j) ≤ 1 := fun j =>
        ⟨psi_nonneg _, psi_le_one _⟩
      have hderiv_le : ∀ j : Fin 3, |psiPerDeriv r (x j)| ≤ 4 / r := fun j => by
        rw [psiPerDeriv, abs_div, abs_of_pos hr]
        exact div_le_div_of_nonneg_right (psiDeriv_abs_le _) (le_of_lt hr)
      have hnorm_single : ∀ i : Fin 3, ‖fderiv ℝ (bumpU r) x (Pi.single i (1 : ℝ))‖ ≤ 4 / r := by
        intro i
        rw [bumpU_fderiv_single hr hr8 x i]
        fin_cases i
        · rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (hpsi01 1).1, abs_of_nonneg (hpsi01 2).1]
          calc |psiPerDeriv r (x 0)| * psiPer r (x 1) * psiPer r (x 2)
              ≤ (4 / r) * 1 * 1 := by
                apply mul_le_mul (mul_le_mul (hderiv_le 0) (hpsi01 1).2 (hpsi01 1).1 (by positivity))
                  (hpsi01 2).2 (hpsi01 2).1 (by positivity)
            _ = 4 / r := by ring
        · rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (hpsi01 0).1, abs_of_nonneg (hpsi01 2).1]
          calc psiPer r (x 0) * |psiPerDeriv r (x 1)| * psiPer r (x 2)
              ≤ 1 * (4 / r) * 1 := by
                apply mul_le_mul (mul_le_mul (hpsi01 0).2 (hderiv_le 1) (abs_nonneg _) (by positivity))
                  (hpsi01 2).2 (hpsi01 2).1 (by positivity)
            _ = 4 / r := by ring
        · rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (hpsi01 0).1, abs_of_nonneg (hpsi01 1).1]
          calc psiPer r (x 0) * psiPer r (x 1) * |psiPerDeriv r (x 2)|
              ≤ 1 * 1 * (4 / r) := by
                apply mul_le_mul (mul_le_mul (hpsi01 0).2 (hpsi01 1).2 (hpsi01 1).1 (by positivity))
                  (hderiv_le 2) (abs_nonneg _) (by positivity)
            _ = 4 / r := by ring
      have hsum_le : ∑ i : Fin 3, ‖fderiv ℝ (bumpU r) x (Pi.single i (1 : ℝ))‖ ^ 2 ≤ 48 / r ^ 2 := by
        have hsq : ∀ i : Fin 3, ‖fderiv ℝ (bumpU r) x (Pi.single i (1 : ℝ))‖ ^ 2 ≤ (4 / r) ^ 2 := fun i =>
          sq_le_sq' (by linarith [norm_nonneg (fderiv ℝ (bumpU r) x (Pi.single i (1 : ℝ))), div_pos (by norm_num : (0 : ℝ) < 4) hr]) (hnorm_single i)
        calc ∑ i : Fin 3, ‖fderiv ℝ (bumpU r) x (Pi.single i (1 : ℝ))‖ ^ 2
            ≤ ∑ _i : Fin 3, (4 / r) ^ 2 := Finset.sum_le_sum (fun i _ => hsq i)
          _ = 3 * (4 / r) ^ 2 := by simp
          _ = 48 / r ^ 2 := by ring
      have hpot_le : (1 / 2 : ℝ) * (1 - ‖bumpU r x‖ ^ 2) ^ 2 ≤ 1 / 2 := by
        have hprod0 : 0 ≤ psiPer r (x 0) * psiPer r (x 1) * psiPer r (x 2) :=
          mul_nonneg (mul_nonneg (hpsi01 0).1 (hpsi01 1).1) (hpsi01 2).1
        have hprod1 : psiPer r (x 0) * psiPer r (x 1) * psiPer r (x 2) ≤ 1 :=
          mul_le_one₀ (mul_le_one₀ (hpsi01 0).2 (hpsi01 1).1 (hpsi01 1).2) (hpsi01 2).1 (hpsi01 2).2
        have hnormu : ‖bumpU r x‖ = 1 - psiPer r (x 0) * psiPer r (x 1) * psiPer r (x 2) := by
          rw [bumpU, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        rw [hnormu]
        set p := psiPer r (x 0) * psiPer r (x 1) * psiPer r (x 2)
        have h1 : 0 ≤ (1 - p) ^ 2 := sq_nonneg _
        have h2 : (1 - p) ^ 2 ≤ 1 := by nlinarith
        have h3 : (1 - (1 - p) ^ 2) ^ 2 ≤ 1 := by nlinarith
        linarith
      linarith
    · rw [Set.indicator_of_notMem hxB]
      have hex : ∃ j : Fin 3, x j < 1 / 2 - r ∨ 1 / 2 + r < x j := by
        by_contra hall
        push_neg at hall
        exact hxB (fun j _ => hall j)
      obtain ⟨j, hj⟩ := hex
      have hxjQ := hx j (Set.mem_univ j)
      have hzero : psiPer r (x j) = 0 ∧ psiPerDeriv r (x j) = 0 := by
        by_cases h1 : x j = 1
        · have hf : Int.fract (x j) = 0 := by rw [h1]; simp
          exact psiPer_eq_zero_near_int hr hr8 (Or.inl (by linarith))
        · have hlt1 : x j < 1 := lt_of_le_of_ne hxjQ.2 h1
          have hf : Int.fract (x j) = x j := Int.fract_eq_self.mpr ⟨hxjQ.1, hlt1⟩
          have habs : r < |x j - 1 / 2| := by
            rcases hj with h | h
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          have hgt : 1 < |(Int.fract (x j) - 1 / 2) / r| := by
            rw [hf, abs_div, abs_of_pos hr, one_lt_div hr]; exact habs
          have hnot : ¬ |(Int.fract (x j) - 1 / 2) / r| ≤ 1 := not_le.mpr hgt
          exact ⟨by rw [psiPer, psi, if_neg hnot], by rw [psiPerDeriv, psiDeriv, if_neg hnot, zero_div]⟩
      have hE0 : E x = 0 := by
        dsimp [E]
        have hsum0 : ∑ i : Fin 3, ‖fderiv ℝ (bumpU r) x (Pi.single i (1 : ℝ))‖ ^ 2 = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          rw [bumpU_fderiv_single hr hr8 x i]
          fin_cases i <;> fin_cases j <;> dsimp at hzero <;> simp [hzero.1, hzero.2]
        have hu1 : bumpU r x = 1 := by
          fin_cases j <;> dsimp at hzero <;> simp [bumpU, hzero.1]
        rw [hsum0, hu1]
        norm_num
      linarith
  have hE_int : IntegrableOn E Q volume := by
    have hcontE : Continuous E := by
      have hfderiv : Continuous (fderiv ℝ (bumpU r)) :=
        (contDiff_bumpU hr hr8).continuous_fderiv (by decide)
      have h1 : Continuous (fun x => ∑ i : Fin 3, ‖fderiv ℝ (bumpU r) x (Pi.single i (1 : ℝ))‖ ^ 2) :=
        continuous_finset_sum _ fun i _ =>
          ((hfderiv.clm_apply continuous_const).norm).pow 2
      have h2 : Continuous (fun x => (1 / 2 : ℝ) * (1 - ‖bumpU r x‖ ^ 2) ^ 2) :=
        continuous_const.mul ((continuous_const.sub (((contDiff_bumpU hr hr8).continuous.norm).pow 2)).pow 2)
      exact h1.add h2
    have hQcomp : IsCompact Q := isCompact_univ_pi (fun _ => isCompact_Icc)
    exact hcontE.continuousOn.integrableOn_compact hQcomp
  have hBmeas : MeasurableSet B := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hvolB : volume B = ENNReal.ofReal ((2 * r) ^ 3) := by
    have h1 : volume B = ∏ _i : Fin 3, volume (Set.Icc (1 / 2 - r) (1 / 2 + r)) := by
      simpa [B] using MeasureTheory.volume_pi_pi (fun _ : Fin 3 => Set.Icc (1 / 2 - r) (1 / 2 + r))
    rw [h1]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsub : 1 / 2 + r - (1 / 2 - r) = 2 * r := by ring
    rw [hsub, ← ENNReal.ofReal_pow (by positivity)]
  have hB_fin : volume B < ⊤ := by
    rw [hvolB]; exact ENNReal.ofReal_lt_top
  have hind_int : IntegrableOn (B.indicator (fun _ : Fin 3 → ℝ => (48 / r ^ 2 + 1 / 2 : ℝ))) Q volume := by
    rw [IntegrableOn, integrable_indicator_iff hBmeas]
    exact integrableOn_const (hs := ne_of_lt (by
      rw [Measure.restrict_apply hBmeas]
      exact lt_of_le_of_lt (measure_mono Set.inter_subset_left) hB_fin))
  have hint_le : ∫ x in Q, E x ≤ ∫ x in Q, B.indicator (fun _ => 48 / r ^ 2 + 1 / 2) x :=
    setIntegral_mono_on hE_int hind_int (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)) hE_le
  have hind_eq : ∫ x in Q, B.indicator (fun _ => 48 / r ^ 2 + 1 / 2) x =
      (2 * r) ^ 3 * (48 / r ^ 2 + 1 / 2) := by
    rw [setIntegral_indicator hBmeas, Set.inter_eq_right.mpr hBQ, setIntegral_const, smul_eq_mul,
      Measure.real, hvolB, ENNReal.toReal_ofReal (by positivity)]
  have henergy_lt : ∫ x in Q, E x < ε := by
    calc ∫ x in Q, E x
        ≤ (2 * r) ^ 3 * (48 / r ^ 2 + 1 / 2) := by linarith
      _ = 384 * r + 4 * r ^ 3 := by field_simp; ring
      _ < ε := by nlinarith
  have hclose := hu (bumpU r) (bumpU_periodic r) (contDiff_bumpU hr hr8) henergy_lt (fun _ => 1 / 2)
  have hval0 : bumpU r (fun _ => 1 / 2) = 0 := by
    rw [bumpU, psiPer_half hr]
    norm_num
  rw [hval0] at hclose
  norm_num at hclose

end
