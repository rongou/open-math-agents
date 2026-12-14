import OMAStatements.S_arxiv_2411_06953

-- Reduction arxiv-2411.06953.R2 of Almost Regular Closedness of the Connectedness Locus for Pairs of Affine Maps on $\mathbb{R}^2$
-- Credit: @rothsa
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The analytic helpers in `LocusApproximation` (continuity of the series, single-coefficient
edits, and the diagonal case via a greedy digit expansion on `[1/2, 1)`) are taken from the
reduction arxiv-2411.06953.R1 by @romechenko (PR #145837), following Rosler, arXiv:2411.06953,
Section 6.

New here: a point of the locus is handled whenever some witness `a` admits infinitely many
single late-coefficient edits `b` whose value at each root is opposite in sign to `a` at points
arbitrarily close to that root (`GoodWitness`). This covers the transverse case of R1, where `a`
changes sign at both roots, and also roots where `a` touches zero without changing sign, provided
the tail of `a` leaves room for an edit in the right direction. Witnesses with non-isolated zeros
are handled directly. The remaining hypotheses only concern points where every witness has
isolated zeros and only finitely many such good edits. For a witness touching zero at a root, this
means the tail coefficients are eventually saturated in the required direction, or that two
same-sign touching roots need edits of opposite signs.
-/

open Filter Set
open scoped Topology

namespace LocusApproximation

section

variable (series : (ℕ → ℤ) → ℝ → ℝ)

private theorem norm_coefficient (a : ℕ → ℤ) (ha : (∀ n, -1 ≤ a n ∧ a n ≤ 1)) (n : ℕ) :
    |(a n : ℝ)| ≤ 1 := by
  apply abs_le.mpr
  exact ⟨by exact_mod_cast (ha n).1, by exact_mod_cast (ha n).2⟩

private theorem term_bound (a : ℕ → ℤ) (ha : (∀ n, -1 ≤ a n ∧ a n ≤ 1)) (x R : ℝ)
    (h : |x| ≤ R) (n : ℕ) : ‖(a n : ℝ) * x ^ (n + 1)‖ ≤ R ^ (n + 1) := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    _ ≤ 1 * |x| ^ (n + 1) := mul_le_mul_of_nonneg_right (norm_coefficient a ha n) (by positivity)
    _ ≤ _ := by simpa using pow_le_pow_left₀ (abs_nonneg x) h (n+1)

private theorem powers_summable {R : ℝ} (hR : 0 ≤ R) (hR' : R < 1) :
    Summable (fun n : ℕ => R ^ (n + 1)) := by
  simpa only [pow_succ'] using (summable_geometric_of_lt_one hR hR').mul_left R

private theorem terms_summable (a : ℕ → ℤ) (ha : (∀ n, -1 ≤ a n ∧ a n ≤ 1)) (x : ℝ) (hx : |x| < 1) :
    Summable (fun n : ℕ => (a n : ℝ) * x ^ (n + 1)) :=
  (powers_summable (abs_nonneg _) hx).of_norm_bounded (term_bound a ha x |x| le_rfl)

private theorem continuousOn_series
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (a : ℕ → ℤ) (ha : (∀ n, -1 ≤ a n ∧ a n ≤ 1)) (l r : ℝ)
    (hl : |l| < 1) (hr : |r| < 1) : ContinuousOn (series a) (Icc l r) := by
  let R := max |l| |r|
  have hR : 0 ≤ R := (abs_nonneg l).trans (le_max_left ..)
  have hR' : R < 1 := max_lt hl hr
  have hBound (x : ℝ) (hx : x ∈ Icc l r) : |x| ≤ R := by
    apply abs_le.mpr
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le l).trans hx.1),
      hx.2.trans ((le_abs_self r).trans (le_max_right _ _))⟩
  have he : series a = _ := funext (series_eq a)
  rw [he]
  apply continuousOn_const.add
  apply continuousOn_tsum (u := fun n => R ^ (n + 1))
  · intro i
    exact ((continuous_const : Continuous fun _ : ℝ => (a i : ℝ)).mul
      (continuous_id.pow (i+1))).continuousOn
  · exact powers_summable hR hR'
  · exact fun n x hx => term_bound a ha x R (hBound x hx) n

private theorem edit_series
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (a b : ℕ → ℤ)
    (ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, -1 ≤ b i ∧ b i ≤ 1)
    (n : ℕ) (hab : ∀ i, i ≠ n → b i = a i) (x : ℝ) (hx : |x| < 1) :
    series b x - series a x = ((b n : ℝ) - a n) * x ^ (n + 1) := by
  have hsum := (terms_summable b hb x hx).tsum_sub (terms_summable a ha x hx)
  rw [tsum_eq_single n] at hsum
  · simp only [series_eq]
    calc
      _ = (∑' i, (b i : ℝ) * x^(i+1)) - (∑' i, (a i : ℝ) * x^(i+1)) := by ring
      _ = _ := by rw [← hsum]; ring
  · intro i hi
    rw [hab i hi, sub_self]

private theorem edits_small
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (a : ℕ → ℤ) (ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1)
    (x : ℝ) (hx : |x| < 1) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ → ℤ, (∀ i, -1 ≤ b i ∧ b i ≤ 1) →
      (∀ i, i ≠ n → b i = a i) → |series b x - series a x| < η := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg x) hx).eventually
    (gt_mem_nhds (show 0 < η / 2 by positivity))
  filter_upwards [h] with n hn b hb hab
  rw [edit_series series series_eq a b ha hb n hab x hx, abs_mul, abs_pow, pow_succ]
  have hn' : |x|^n < η/2 := hn
  have hd : |(b n : ℝ) - a n| ≤ 2 := by
    calc
      _ ≤ |(b n : ℝ)| + |(a n : ℝ)| := abs_sub _ _
      _ ≤ 2 := by linarith [norm_coefficient b hb n, norm_coefficient a ha n]
  calc
    _ ≤ 2 * |x|^n := by
      gcongr
      exact mul_le_of_le_one_right (by positivity) hx.le
    _ < η := by linarith

private theorem sign_preserved {x y : ℝ} (h : |y-x| < |x|) :
    (0 < x → 0 < y) ∧ (x < 0 → y < 0) := by
  constructor
  · intro hx
    rw [abs_of_pos hx, abs_lt] at h
    linarith
  · intro hx
    rw [abs_of_neg hx, abs_lt] at h
    linarith

end

end LocusApproximation

namespace LocusApproximation

private theorem digit_expansion {r : ℝ} (hr : 1/2 ≤ r) (hr₁ : r < 1) :
    ∃ digits : ℕ → ℤ, (∀ n, digits n = 0 ∨ digits n = 1) ∧
      (∑' n : ℕ, (digits n : ℝ) * r ^ (n + 1)) = 1 := by
  classical
  let pick (z : ℝ) : ℤ := if r ≤ z then 1 else 0
  let carry : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) (1 : ℝ) (fun _ z => z / r - (pick z : ℝ))
  let digits (n : ℕ) := pick (carry n)
  have digits_cases (n : ℕ) : digits n = 0 ∨ digits n = 1 := by
    rcases le_or_gt r (carry n) with h | h
    · exact Or.inr (by simp [digits,pick,h])
    · exact Or.inl (by simp [digits,pick,not_le_of_gt h])
  have carry_bounds (n : ℕ) : 0 ≤ carry n ∧ carry n ≤ r / (1-r) := by
    let M := r / (1-r)
    have hpos : 0 < r := by linarith
    have hden : 0 < 1-r := by linarith
    have hM : 1 ≤ M := (le_div_iff₀ hden).mpr (by linarith)
    have he : M / r = M+1 := by
      dsimp only [M]
      field_simp
      ring
    induction n with
    | zero => exact ⟨zero_le_one,hM⟩
    | succ n ih =>
      rw [show carry (n+1) = carry n / r - (pick (carry n) : ℝ) from rfl]
      rcases le_or_gt r (carry n) with h | h
      · simp only [pick, if_pos h, Int.cast_one]
        exact ⟨sub_nonneg.mpr ((le_div_iff₀ hpos).mpr (by simpa using h)), by
          have hb := div_le_div_of_nonneg_right ih.2 hpos.le
          rw [he] at hb
          linarith⟩
      · simp only [pick, if_neg (not_le_of_gt h), Int.cast_zero, sub_zero]
        exact ⟨div_nonneg ih.1 hpos.le,
          ((div_lt_iff₀ hpos).mpr (by simpa using h)).le.trans hM⟩
  have hr₀ : 0 < r := by linarith
  have carry_identity (n : ℕ) :
      (∑ k ∈ Finset.range n, (digits k : ℝ) * r ^ (k + 1)) + carry n * r ^ n = 1 := by
    induction n with
    | zero => simp [carry]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hstep : ((carry n / r - (digits n : ℝ)) * r ^ (n+1)) =
          carry n * r ^ n - (digits n : ℝ) * r ^ (n+1) := by
        rw [sub_mul]
        have he : (carry n / r) * r^(n+1) = carry n * r^n := by
          rw [pow_succ']
          field_simp
        rw [he]
      change (∑ k ∈ Finset.range n, (digits k : ℝ) * r ^ (k+1)) +
        (digits n : ℝ) * r ^ (n+1) +
        (carry n / r - (digits n : ℝ)) * r ^ (n+1) = 1
      rw [hstep]
      linarith
  have hs := terms_summable digits (fun i => by
    rcases digits_cases i with h | h <;> rw [h] <;> decide) r
    (by rwa [abs_of_pos hr₀])
  have hu : Tendsto (fun n : ℕ => (r / (1-r)) * r^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁).const_mul (r / (1-r))
  have hc : Tendsto (fun n : ℕ => carry n * r^n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    · exact fun n => mul_nonneg (carry_bounds n).1 (pow_nonneg hr₀.le n)
    · exact fun n => mul_le_mul_of_nonneg_right (carry_bounds n).2 (pow_nonneg hr₀.le n)
  have h := hs.hasSum.tendsto_sum_nat.add hc
  have he : (fun n : ℕ => (∑ k ∈ Finset.range n, (digits k : ℝ) * r^(k+1)) +
      carry n * r^n) = fun _ => 1 := funext (carry_identity)
  rw [he, add_zero] at h
  exact ⟨digits, digits_cases, tendsto_nhds_unique h tendsto_const_nhds⟩


section

variable (series : (ℕ → ℤ) → ℝ → ℝ)

private theorem root_lower_bound
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (a : ℕ → ℤ) (ha : (∀ n, -1 ≤ a n ∧ a n ≤ 1)) (x : ℝ)
    (hx : |x| < 1) (hzero : series a x = 0) : 1/2 ≤ |x| := by
  have hnorm : ‖∑' n : ℕ, (a n : ℝ) * x^(n+1)‖ = 1 := by
    have hsum : (∑' n : ℕ, (a n : ℝ) * x^(n+1)) = -1 := by
      rw [series_eq] at hzero
      linarith
    rw [hsum, norm_neg, norm_one]
  have hgeom : (∑' n : ℕ, |x|^(n+1)) = |x| / (1-|x|) := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one (abs_nonneg _) hx, div_eq_mul_inv]
  have h := tsum_of_norm_bounded
    ((powers_summable (abs_nonneg _) hx).hasSum) (term_bound a ha x |x| le_rfl)
  rw [hnorm,hgeom] at h
  linarith [(le_div_iff₀ (sub_pos.mpr hx)).mp h]

private theorem diagonal_member
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) {x : ℝ} (hx₁ : 1/2 ≤ |x|) (hx₂ : |x| < 1) :
    ∃ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) ∧ series a x = 0 := by
  obtain ⟨digits,digits_cases,hExpansion⟩ := digit_expansion hx₁ hx₂
  let a : ℕ → ℤ := fun n => if 0 ≤ x then -digits n else -digits n * (-1)^(n+1)
  have ha : (∀ n, -1 ≤ a n ∧ a n ≤ 1) := by
    intro n
    rcases digits_cases n with h | h
    · simp [a,h]
    · by_cases hx : 0 ≤ x
      · simp [a,h,hx]
      · simp only [a,h,if_neg hx]
        rcases neg_one_pow_eq_or ℤ (n+1) with hp | hp <;> rw [hp] <;> decide
  have hterm (n : ℕ) :
      (a n : ℝ) * x^(n+1) = -((digits n : ℝ) * |x|^(n+1)) := by
    by_cases hx : 0 ≤ x
    · simp [a,hx,abs_of_nonneg hx]
    · have hab : x = -|x| := by rw [abs_of_neg (lt_of_not_ge hx),neg_neg]
      calc
        _ = -((digits n : ℝ) * (((-1 : ℝ) * x)^(n+1))) := by
          simp only [a,if_neg hx,Int.cast_mul,Int.cast_neg,Int.cast_pow,Int.cast_one,mul_pow]
          ring
        _ = _ := by rw [neg_one_mul, abs_of_neg (lt_of_not_ge hx)]
  have hz : series a x = 0 := by
    rw [series_eq]
    simp_rw [hterm]
    rw [tsum_neg, hExpansion]
    norm_num
  exact ⟨a,ha,hz⟩

theorem diagonal_accumulation
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (x : ℝ) (hx : |x| < 1)
    (a : ℕ → ℤ) (ha : ∀ n, -1 ≤ a n ∧ a n ≤ 1) (hz : series a x = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y : ℝ, y ≠ x ∧ dist y x < ε ∧ |y| < 1 ∧
      ∃ b : ℕ → ℤ, (∀ n, -1 ≤ b n ∧ b n ≤ 1) ∧ series b y = 0 := by
  have hl := root_lower_bound series series_eq a ha x hx hz
  let δ := min ε (1-|x|) / 2
  have hδ : 0 < δ := div_pos (lt_min hε (sub_pos.mpr hx)) (by norm_num)
  have hδ₁ : δ < ε := by dsimp [δ]; linarith [min_le_left ε (1-|x|)]
  have hδ₂ : δ < 1-|x| := by dsimp [δ]; linarith [min_le_right ε (1-|x|)]
  let y := if 0 ≤ x then x + δ else x - δ
  have hy : |y| = |x| + δ := by
    by_cases hx' : 0 ≤ x
    · rw [show y = x+δ from if_pos hx', abs_of_nonneg (by linarith), abs_of_nonneg hx']
    · have hx'' := lt_of_not_ge hx'
      rw [show y = x-δ from if_neg hx', abs_of_neg (by linarith), abs_of_neg hx'']
      ring
  have hy' : |y| < 1 := by rw [hy]; linarith
  refine ⟨y,?_,?_,hy',diagonal_member series series_eq (by rw [hy]; linarith) hy'⟩
  · intro h
    rw [h] at hy
    linarith
  · rw [Real.dist_eq]
    by_cases hx' : 0 ≤ x
    · simpa [y,hx',abs_of_pos hδ] using hδ₁
    · simp only [y,if_neg hx']
      rw [show x-δ-x = -δ by ring, abs_neg, abs_of_pos hδ]
      exact hδ₁

end

end LocusApproximation


namespace LocusApproximation

section

variable (series : (ℕ → ℤ) → ℝ → ℝ)

theorem series_zero
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (a : ℕ → ℤ) :
    series a 0 = 1 := by
  simp [series_eq]

theorem root_ne_zero
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) {a : ℕ → ℤ}
    {x : ℝ} (h : series a x = 0) : x ≠ 0 := by
  rintro rfl
  rw [series_zero series series_eq] at h
  exact one_ne_zero h

/-- Intermediate value theorem for the series between two points of the open unit interval. -/
theorem root_between
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) {b : ℕ → ℤ}
    (hb : ∀ n, -1 ≤ b n ∧ b n ≤ 1) {z w : ℝ} (hz : |z| < 1) (hw : |w| < 1)
    (h : series b z * series b w < 0) : ∃ z' ∈ Set.uIcc z w, series b z' = 0 := by
  have hc : ContinuousOn (series b) (Set.uIcc z w) := by
    rcases le_total z w with hzw | hzw
    · rw [Set.uIcc_of_le hzw]
      exact continuousOn_series series series_eq b hb z w hz hw
    · rw [Set.uIcc_of_ge hzw]
      exact continuousOn_series series series_eq b hb w z hw hz
  have h0 : (0 : ℝ) ∈ Set.uIcc (series b z) (series b w) := by
    rw [Set.mem_uIcc]
    rcases mul_neg_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inr ⟨h₂.le, h₁.le⟩
    · exact Or.inl ⟨h₁.le, h₂.le⟩
  obtain ⟨z', hz', hz0⟩ := intermediate_value_uIcc hc h0
  exact ⟨z', hz', hz0⟩

/-- Sign preservation at a fixed point under late single-coefficient edits. -/
theorem sign_kept
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (a : ℕ → ℤ)
    (ha : ∀ n, -1 ≤ a n ∧ a n ≤ 1) {w : ℝ} (hw : |w| < 1) (hne : series a w ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ → ℤ, (∀ i, -1 ≤ b i ∧ b i ≤ 1) → (∀ i, i ≠ n → b i = a i) →
      0 < series a w * series b w := by
  filter_upwards [edits_small series series_eq a ha w hw _ (abs_pos.mpr hne)]
    with n hn b hb hab
  have h := hn b hb hab
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [abs_of_neg hneg, abs_lt] at h
    nlinarith
  · rw [abs_of_pos hpos, abs_lt] at h
    nlinarith

/-- A root of the edited series appears near `z` whenever the edited value at `z` is opposite
in sign to the original series at some nearby point. -/
theorem root_persist
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (a : ℕ → ℤ)
    (ha : ∀ n, -1 ≤ a n ∧ a n ≤ 1) (z : ℝ) (η : ℝ) (hη : 0 < η) (hηz : η ≤ 1 - |z|) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ → ℤ, (∀ i, -1 ≤ b i ∧ b i ≤ 1) → (∀ i, i ≠ n → b i = a i) →
      (∃ w, |w - z| < η ∧ series a w * series b z < 0) →
      ∃ z', |z' - z| < η ∧ |z'| < 1 ∧ z' ≠ z ∧ series b z' = 0 := by
  classical
  have hnorm : ∀ w : ℝ, |w - z| < η → |w| < 1 := by
    intro w hw
    calc |w| = |(w - z) + z| := by ring_nf
      _ ≤ |w - z| + |z| := abs_add_le _ _
      _ < 1 := by linarith
  have hz : |z| < 1 := by linarith
  have EP : ∀ᶠ n : ℕ in atTop, ∀ b : ℕ → ℤ, (∀ i, -1 ≤ b i ∧ b i ≤ 1) →
      (∀ i, i ≠ n → b i = a i) →
      (∃ w, |w - z| < η ∧ 0 < series a w) → ∃ w, |w - z| < η ∧ 0 < series b w := by
    by_cases hP : ∃ w, |w - z| < η ∧ 0 < series a w
    · obtain ⟨w, hw, hpos⟩ := hP
      filter_upwards [sign_kept series series_eq a ha (hnorm w hw) hpos.ne'] with n hn b hb hab _
      exact ⟨w, hw, pos_of_mul_pos_right (hn b hb hab) hpos.le⟩
    · exact Eventually.of_forall fun n b _ _ h => absurd h hP
  have EN : ∀ᶠ n : ℕ in atTop, ∀ b : ℕ → ℤ, (∀ i, -1 ≤ b i ∧ b i ≤ 1) →
      (∀ i, i ≠ n → b i = a i) →
      (∃ w, |w - z| < η ∧ series a w < 0) → ∃ w, |w - z| < η ∧ series b w < 0 := by
    by_cases hN : ∃ w, |w - z| < η ∧ series a w < 0
    · obtain ⟨w, hw, hneg⟩ := hN
      filter_upwards [sign_kept series series_eq a ha (hnorm w hw) hneg.ne] with n hn b hb hab _
      refine ⟨w, hw, ?_⟩
      have := hn b hb hab
      nlinarith
    · exact Eventually.of_forall fun n b _ _ h => absurd h hN
  filter_upwards [EP, EN] with n hP hN b hb hab hex
  obtain ⟨w, hw, hprod⟩ := hex
  have hbz : series b z ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact lt_irrefl _ hprod
  have finish : ∀ w', |w' - z| < η → series b z * series b w' < 0 →
      ∃ z', |z' - z| < η ∧ |z'| < 1 ∧ z' ≠ z ∧ series b z' = 0 := by
    intro w' hw' hneg
    obtain ⟨z', hz', hz'0⟩ := root_between series series_eq hb hz (hnorm w' hw') hneg
    have hd : |z' - z| < η := lt_of_le_of_lt (Set.abs_sub_left_of_mem_uIcc hz') hw'
    refine ⟨z', hd, hnorm z' hd, ?_, hz'0⟩
    rintro rfl
    exact hbz hz'0
  rcases lt_or_gt_of_ne hbz with hneg | hpos
  · have hwpos : 0 < series a w := by nlinarith
    obtain ⟨w', hw', hpos'⟩ := hP b hb hab ⟨w, hw, hwpos⟩
    exact finish w' hw' (mul_neg_of_neg_of_pos hneg hpos')
  · have hwneg : series a w < 0 := by nlinarith
    obtain ⟨w', hw', hneg'⟩ := hN b hb hab ⟨w, hw, hwneg⟩
    exact finish w' hw' (mul_neg_of_pos_of_neg hpos hneg')

/-- A witness admitting infinitely many single-coefficient edits that cross zero at both roots
gives distinct nearby points of the locus. -/
theorem good_accumulation
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1))
    (p : ℝ × ℝ) (hp₁ : |p.1| < 1) (hp₂ : |p.2| < 1)
    (a : ℕ → ℤ) (ha : ∀ n, -1 ≤ a n ∧ a n ≤ 1)
    (hgood : ∃ᶠ n in atTop, ∃ b : ℕ → ℤ, ((∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ ∀ i, i ≠ n → b i = a i) ∧
      (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - p.1| < η ∧ series a w * series b p.1 < 0) ∧
      (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - p.2| < η ∧ series a w * series b p.2 < 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℝ × ℝ, q ≠ p ∧ dist q p < ε ∧ |q.1| < 1 ∧ |q.2| < 1 ∧
      ∃ b : ℕ → ℤ, (∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ series b q.1 = 0 ∧ series b q.2 = 0 := by
  set η := min ε (min (1 - |p.1|) (1 - |p.2|)) with hηdef
  have hη : 0 < η := lt_min hε (lt_min (sub_pos.mpr hp₁) (sub_pos.mpr hp₂))
  have hη₁ : η ≤ 1 - |p.1| := (min_le_right _ _).trans (min_le_left _ _)
  have hη₂ : η ≤ 1 - |p.2| := (min_le_right _ _).trans (min_le_right _ _)
  have h₁ := root_persist series series_eq a ha p.1 η hη hη₁
  have h₂ := root_persist series series_eq a ha p.2 η hη hη₂
  obtain ⟨n, ⟨b, ⟨hb, hab⟩, ho₁, ho₂⟩, hn₁, hn₂⟩ := (hgood.and_eventually (h₁.and h₂)).exists
  obtain ⟨x, hx, hx1, hxne, hx0⟩ := hn₁ b hb hab (ho₁ η hη)
  obtain ⟨y, hy, hy1, _, hy0⟩ := hn₂ b hb hab (ho₂ η hη)
  refine ⟨(x, y), ?_, ?_, hx1, hy1, b, hb, hx0, hy0⟩
  · intro h
    exact hxne (congrArg Prod.fst h)
  · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨hx.trans_le (min_le_left _ _), hy.trans_le (min_le_left _ _)⟩

/-- If a root is not an isolated zero of some witness, nearby zeros of that witness give
distinct nearby points of the locus. -/
theorem nonisolated_accumulation
    (p : ℝ × ℝ) (hp₁ : |p.1| < 1) (hp₂ : |p.2| < 1)
    (a : ℕ → ℤ) (ha : ∀ n, -1 ≤ a n ∧ a n ≤ 1) (h₁ : series a p.1 = 0) (h₂ : series a p.2 = 0)
    (hiso : ¬ ∃ η : ℝ, 0 < η ∧ ∀ z : ℝ,
      (0 < |z - p.1| → |z - p.1| < η → series a z ≠ 0) ∧
      (0 < |z - p.2| → |z - p.2| < η → series a z ≠ 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℝ × ℝ, q ≠ p ∧ dist q p < ε ∧ |q.1| < 1 ∧ |q.2| < 1 ∧
      ∃ b : ℕ → ℤ, (∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ series b q.1 = 0 ∧ series b q.2 = 0 := by
  set η := min ε (min (1 - |p.1|) (1 - |p.2|)) with hηdef
  have hη : 0 < η := lt_min hε (lt_min (sub_pos.mpr hp₁) (sub_pos.mpr hp₂))
  have hη₁ : η ≤ 1 - |p.1| := (min_le_right _ _).trans (min_le_left _ _)
  have hη₂ : η ≤ 1 - |p.2| := (min_le_right _ _).trans (min_le_right _ _)
  have hηε : η ≤ ε := min_le_left _ _
  have hnorm : ∀ z w : ℝ, |w - z| < η → η ≤ 1 - |z| → |w| < 1 := by
    intro z w hw hz
    calc |w| = |(w - z) + z| := by ring_nf
      _ ≤ |w - z| + |z| := abs_add_le _ _
      _ < 1 := by linarith
  push Not at hiso
  obtain ⟨z, hz⟩ := hiso η hη
  by_cases hA : 0 < |z - p.1| ∧ |z - p.1| < η ∧ series a z = 0
  · obtain ⟨hpos, hlt, hz0⟩ := hA
    refine ⟨(z, p.2), ?_, ?_, hnorm p.1 z hlt hη₁, hp₂, a, ha, hz0, h₂⟩
    · intro h
      have : z = p.1 := congrArg Prod.fst h
      rw [this, sub_self, abs_zero] at hpos
      exact lt_irrefl _ hpos
    · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨hlt.trans_le hηε, by simpa using hε⟩
  · have hB : 0 < |z - p.2| ∧ |z - p.2| < η ∧ series a z = 0 :=
      hz fun h1 h2 h3 => hA ⟨h1, h2, h3⟩
    obtain ⟨hpos, hlt, hz0⟩ := hB
    refine ⟨(p.1, z), ?_, ?_, hp₁, hnorm p.2 z hlt hη₂, a, ha, h₁, hz0⟩
    · intro h
      have : z = p.2 := congrArg Prod.snd h
      rw [this, sub_self, abs_zero] at hpos
      exact lt_irrefl _ hpos
    · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨by simpa using hε, hlt.trans_le hηε⟩

/-- A witness that changes sign at both roots is good: every nonzero late edit crosses zero
next to both roots. This shows that the hypotheses below are narrower than those of R1. -/
theorem transverse_good
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1))
    (p : ℝ × ℝ) (hp₁ : |p.1| < 1) (hp₂ : |p.2| < 1)
    (a : ℕ → ℤ) (ha : ∀ n, -1 ≤ a n ∧ a n ≤ 1) (h₁ : series a p.1 = 0) (h₂ : series a p.2 = 0)
    (hc : ∀ x ∈ ({p.1, p.2} : Set ℝ), ∀ δ > 0, ∃ l r : ℝ,
      |l - x| < δ ∧ |r - x| < δ ∧ l < r ∧ series a l * series a r < 0) :
    ∃ᶠ n in atTop, ∃ b : ℕ → ℤ, ((∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ ∀ i, i ≠ n → b i = a i) ∧
      (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - p.1| < η ∧ series a w * series b p.1 < 0) ∧
      (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - p.2| < η ∧ series a w * series b p.2 < 0) := by
  refine Frequently.of_forall fun n => ?_
  let b (i : ℕ) : ℤ := if i = n then (if a n = 1 then 0 else a n + 1) else a i
  have hb : ∀ i, -1 ≤ b i ∧ b i ≤ 1 := by
    intro i
    by_cases hi : i = n
    · subst i
      have hb := ha n
      by_cases hb' : a n = 1 <;> simp [b, hb'] <;> omega
    · simpa [b, hi] using ha i
  have hab (i : ℕ) (hi : i ≠ n) : b i = a i := if_neg hi
  have hval : ∀ z, |z| < 1 → series a z = 0 → series b z ≠ 0 := by
    intro z hz hz0 hbz
    have hz0' : z ≠ 0 := root_ne_zero series series_eq hz0
    have he := edit_series series series_eq a b ha hb n hab z hz
    rw [hbz, hz0, sub_zero] at he
    have hd : (b n : ℝ) - a n ≠ 0 := by
      by_cases ha' : a n = 1 <;> simp [b, ha']
    exact (mul_ne_zero hd (pow_ne_zero _ hz0')) he.symm
  have hopp : ∀ x ∈ ({p.1, p.2} : Set ℝ), |x| < 1 → series a x = 0 →
      ∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - x| < η ∧ series a w * series b x < 0 := by
    intro x hx hx1 hx0 η hη
    obtain ⟨l, r, hl, hr, _, hs⟩ := hc x hx η hη
    have hbx := hval x hx1 hx0
    rcases mul_neg_iff.mp hs with ⟨hl', hr'⟩ | ⟨hl', hr'⟩
    · rcases lt_or_gt_of_ne hbx with hneg | hpos
      · exact ⟨l, hl, mul_neg_of_pos_of_neg hl' hneg⟩
      · exact ⟨r, hr, mul_neg_of_neg_of_pos hr' hpos⟩
    · rcases lt_or_gt_of_ne hbx with hneg | hpos
      · exact ⟨r, hr, mul_neg_of_pos_of_neg hr' hneg⟩
      · exact ⟨l, hl, mul_neg_of_neg_of_pos hl' hpos⟩
  exact ⟨b, ⟨hb, hab⟩, hopp p.1 (by simp) hp₁ h₁, hopp p.2 (by simp) hp₂ h₂⟩

end

end LocusApproximation

namespace OMA.R_arxiv_2411_06953_R2

/-- Remaining same-sign case. `p` is a pair of distinct common roots of the same sign, and
every witness `a` has isolated zeros at both roots and only finitely many single-coefficient
edits `b` whose value at each root is opposite in sign to `a` at points arbitrarily close to it. -/
def H1 : Prop :=
  let series := fun (a : ℕ → ℤ) (x : ℝ) => 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)
  ∀ p : ℝ × ℝ, |p.1| < 1 → |p.2| < 1 → p.1 ≠ p.2 → 0 < p.1 * p.2 →
    (∃ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) ∧ series a p.1 = 0 ∧ series a p.2 = 0) →
    (∀ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) → series a p.1 = 0 → series a p.2 = 0 →
      (∃ η : ℝ, 0 < η ∧ ∀ z : ℝ,
        (0 < |z - p.1| → |z - p.1| < η → series a z ≠ 0) ∧
        (0 < |z - p.2| → |z - p.2| < η → series a z ≠ 0)) ∧
      ¬ (∃ᶠ n in Filter.atTop, ∃ b : ℕ → ℤ,
        ((∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ ∀ i, i ≠ n → b i = a i) ∧
        (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - p.1| < η ∧ series a w * series b p.1 < 0) ∧
        (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - p.2| < η ∧ series a w * series b p.2 < 0))) →
    ∀ ε : ℝ, 0 < ε → ∃ q : ℝ × ℝ, q ≠ p ∧ dist q p < ε ∧ |q.1| < 1 ∧ |q.2| < 1 ∧
      ∃ b : ℕ → ℤ, (∀ n, -1 ≤ b n ∧ b n ≤ 1) ∧ series b q.1 = 0 ∧ series b q.2 = 0

/-- Remaining opposite-sign case, with the same assumptions on every witness. -/
def H2 : Prop :=
  let series := fun (a : ℕ → ℤ) (x : ℝ) => 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)
  ∀ p : ℝ × ℝ, |p.1| < 1 → |p.2| < 1 → p.1 ≠ p.2 → p.1 * p.2 < 0 →
    (∃ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) ∧ series a p.1 = 0 ∧ series a p.2 = 0) →
    (∀ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) → series a p.1 = 0 → series a p.2 = 0 →
      (∃ η : ℝ, 0 < η ∧ ∀ z : ℝ,
        (0 < |z - p.1| → |z - p.1| < η → series a z ≠ 0) ∧
        (0 < |z - p.2| → |z - p.2| < η → series a z ≠ 0)) ∧
      ¬ (∃ᶠ n in Filter.atTop, ∃ b : ℕ → ℤ,
        ((∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ ∀ i, i ≠ n → b i = a i) ∧
        (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - p.1| < η ∧ series a w * series b p.1 < 0) ∧
        (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - p.2| < η ∧ series a w * series b p.2 < 0))) →
    ∀ ε : ℝ, 0 < ε → ∃ q : ℝ × ℝ, q ≠ p ∧ dist q p < ε ∧ |q.1| < 1 ∧ |q.2| < 1 ∧
      ∃ b : ℕ → ℤ, (∀ n, -1 ≤ b n ∧ b n ≤ 1) ∧ series b q.1 = 0 ∧ series b q.2 = 0

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2411_06953.main := by
  intro h₁ h₂ p hp ε hε
  let series := fun (a : ℕ → ℤ) (x : ℝ) => 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)
  have hs (a : ℕ → ℤ) (x : ℝ) : series a x =
      1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1) := rfl
  change |p.1| < 1 ∧ |p.2| < 1 ∧
    ∃ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) ∧ series a p.1 = 0 ∧ series a p.2 = 0 at hp
  obtain ⟨hp₁, hp₂, a, ha, hza, hzb⟩ := hp
  change ∃ q : ℝ × ℝ, (|q.1| < 1 ∧ |q.2| < 1 ∧
    ∃ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) ∧ series a q.1 = 0 ∧ series a q.2 = 0) ∧
    q ≠ p ∧ dist q p < ε
  suffices hacc : ∃ q : ℝ × ℝ, q ≠ p ∧ dist q p < ε ∧ |q.1| < 1 ∧ |q.2| < 1 ∧
      ∃ b : ℕ → ℤ, (∀ n, -1 ≤ b n ∧ b n ≤ 1) ∧ series b q.1 = 0 ∧ series b q.2 = 0 by
    obtain ⟨q, hne, hd, hq₁, hq₂, b, hb, hq₁z, hq₂z⟩ := hacc
    exact ⟨q, ⟨hq₁, hq₂, b, hb, hq₁z, hq₂z⟩, hne, hd⟩
  by_cases hdiag : p.1 = p.2
  · obtain ⟨y, hy, hd, hy₁, b, hb, hyz⟩ :=
      LocusApproximation.diagonal_accumulation series hs p.1 hp₁ a ha hza ε hε
    refine ⟨(y, y), fun h => hy (congrArg Prod.fst h), ?_, hy₁, hy₁, b, hb, hyz, hyz⟩
    simpa [Prod.dist_eq, ← hdiag] using hd
  by_cases hbad : ∃ c : ℕ → ℤ, (∀ n, -1 ≤ c n ∧ c n ≤ 1) ∧ series c p.1 = 0 ∧
      series c p.2 = 0 ∧ ¬ (∃ η : ℝ, 0 < η ∧ ∀ z : ℝ,
        (0 < |z - p.1| → |z - p.1| < η → series c z ≠ 0) ∧
        (0 < |z - p.2| → |z - p.2| < η → series c z ≠ 0))
  · obtain ⟨c, hc, hc₁, hc₂, hiso⟩ := hbad
    exact LocusApproximation.nonisolated_accumulation series p hp₁ hp₂ c hc hc₁ hc₂ hiso ε hε
  by_cases hgood : ∃ c : ℕ → ℤ, (∀ n, -1 ≤ c n ∧ c n ≤ 1) ∧ series c p.1 = 0 ∧
      series c p.2 = 0 ∧ (∃ᶠ n in Filter.atTop, ∃ b : ℕ → ℤ,
        ((∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ ∀ i, i ≠ n → b i = c i) ∧
        (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - p.1| < η ∧ series c w * series b p.1 < 0) ∧
        (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - p.2| < η ∧ series c w * series b p.2 < 0))
  · obtain ⟨c, hc, _, _, hg⟩ := hgood
    exact LocusApproximation.good_accumulation series hs p hp₁ hp₂ c hc hg ε hε
  have hall : ∀ c : ℕ → ℤ, (∀ n, -1 ≤ c n ∧ c n ≤ 1) → series c p.1 = 0 → series c p.2 = 0 →
      (∃ η : ℝ, 0 < η ∧ ∀ z : ℝ,
        (0 < |z - p.1| → |z - p.1| < η → series c z ≠ 0) ∧
        (0 < |z - p.2| → |z - p.2| < η → series c z ≠ 0)) ∧
      ¬ (∃ᶠ n in Filter.atTop, ∃ b : ℕ → ℤ,
        ((∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ ∀ i, i ≠ n → b i = c i) ∧
        (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - p.1| < η ∧ series c w * series b p.1 < 0) ∧
        (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - p.2| < η ∧ series c w * series b p.2 < 0)) := by
    intro c hc hc₁ hc₂
    exact ⟨by_contra fun h => hbad ⟨c, hc, hc₁, hc₂, h⟩,
      fun h => hgood ⟨c, hc, hc₁, hc₂, h⟩⟩
  have hex : ∃ c : ℕ → ℤ, (∀ n, -1 ≤ c n ∧ c n ≤ 1) ∧ series c p.1 = 0 ∧ series c p.2 = 0 :=
    ⟨a, ha, hza, hzb⟩
  have hx0 := LocusApproximation.root_ne_zero series hs hza
  have hy0 := LocusApproximation.root_ne_zero series hs hzb
  rcases lt_trichotomy (p.1 * p.2) 0 with hneg | hzero | hpos
  · exact h₂ p hp₁ hp₂ hdiag hneg hex hall ε hε
  · exact absurd hzero (mul_ne_zero hx0 hy0)
  · exact h₁ p hp₁ hp₂ hdiag hpos hex hall ε hε

end OMA.R_arxiv_2411_06953_R2
