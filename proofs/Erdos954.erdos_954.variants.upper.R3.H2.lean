import OMAReductions.R_Erdos954_erdos_954_variants_upper_R3

-- Credit: @JohannesDav

/-! Compactness of the scaled Rosen counts. The finite spacing and monotonicity lemmas below come from the project’s merged upper.R1 reduction and upper.R1.H1 proof. -/

/-! Rosen sequence facts from the project’s merged R1 reduction (@LordMike) and its R1.H1 proof. The latter supplies the all-interval spacing estimate. -/

namespace RosenFacts
open Erdos954 Finset

lemma rosenAux_succ_of_ne (k i : ℕ) (h : i ≠ k + 2) : rosenAux (k + 1) i = rosenAux k i := by
  show (if i = k + 2 then _ else rosenAux k i) = rosenAux k i
  rw [if_neg h]

lemma rosenAux_stable : ∀ k i : ℕ, i ≤ k + 1 → rosenAux k i = rosen i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · rfl
    · show rosenAux 0 1 = rosenAux (0 + 1) 1
      rw [rosenAux_succ_of_ne 0 1 (by omega)]
  | succ k ih =>
    intro i hi
    by_cases h : i = k + 2
    · subst h
      show rosenAux (k + 1) (k + 2) = rosenAux (k + 1 + 1) (k + 2)
      rw [rosenAux_succ_of_ne (k + 1) (k + 2) (by omega)]
    · exact (rosenAux_succ_of_ne k i h).trans (ih i (by omega))

lemma pairCount_congr {a b : ℕ → ℕ} {m : ℕ} (h : ∀ i, i ≤ m → a i = b i) (n : ℕ) :
    pairCount a m n = pairCount b m n := by
  unfold pairCount
  apply congrArg
  apply Finset.filter_congr
  intro p hp
  simp only [Finset.mem_product, Finset.mem_range] at hp
  rw [h p.1 (by omega), h p.2 (by omega)]

lemma rosen_add_two (k : ℕ) :
    rosen (k + 2) = sInf {n : ℕ | pairCount rosen (k + 1) n < n} := by
  rw [← rosenAux_stable (k + 1) (k + 2) (by omega)]
  show (if k + 2 = k + 2 then _ else rosenAux k (k + 2)) = _
  rw [if_pos rfl]
  simp only [pairCount_congr (rosenAux_stable k)]

lemma pairCount_le_sq (a : ℕ → ℕ) (m n : ℕ) : pairCount a m n ≤ (m + 1) * (m + 1) := by
  unfold pairCount
  refine (Finset.card_filter_le _ _).trans ?_
  simp [Finset.card_product]

lemma pairCount_mono (a : ℕ → ℕ) (m : ℕ) {n n' : ℕ} (h : n ≤ n') :
    pairCount a m n ≤ pairCount a m n' := by
  unfold pairCount
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans h⟩

lemma pairCount_le_succ (a : ℕ → ℕ) (m n : ℕ) : pairCount a m n ≤ pairCount a (m + 1) n := by
  unfold pairCount
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
  exact ⟨⟨by omega, by omega⟩, hp.2⟩

/-- The new pair `(0, m + 1)` is counted as soon as `a (m + 1) ≤ n`. -/
lemma pairCount_succ_ge (a : ℕ → ℕ) (m n : ℕ) (h0 : a 0 = 0) (h : a (m + 1) ≤ n) :
    pairCount a m n + 1 ≤ pairCount a (m + 1) n := by
  unfold pairCount
  rw [← Finset.card_insert_of_notMem (a := ((0 : ℕ), m + 1)) (by simp)]
  apply Finset.card_le_card
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp
  · simp [h0, h]
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    exact ⟨⟨by omega, by omega⟩, hp.2⟩

/-- The defining property of `rosen (k + 2)`. -/
lemma rosen_spec (k : ℕ) : pairCount rosen (k + 1) (rosen (k + 2)) < rosen (k + 2) := by
  have hne : {n : ℕ | pairCount rosen (k + 1) n < n}.Nonempty :=
    ⟨(k + 1 + 1) * (k + 1 + 1) + 1,
      Nat.lt_succ_of_le (pairCount_le_sq rosen (k + 1) ((k + 1 + 1) * (k + 1 + 1) + 1))⟩
  have := Nat.sInf_mem hne
  rw [← rosen_add_two] at this
  exact this

/-- Minimality of `rosen (k + 2)`. -/
lemma rosen_min (k n : ℕ) (h : n < rosen (k + 2)) : n ≤ pairCount rosen (k + 1) n := by
  rw [rosen_add_two] at h
  have := Nat.notMem_of_lt_sInf h
  simpa using this

lemma le_pairCount_of_le (k n : ℕ) (h : n ≤ rosen (k + 2)) :
    n ≤ pairCount rosen (k + 2) n := by
  rcases Nat.lt_or_ge n (rosen (k + 2)) with hlt | hge
  · exact (rosen_min k n hlt).trans (pairCount_le_succ rosen (k + 1) n)
  · rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact Nat.zero_le _
    · have h1 := rosen_min k (n - 1) (by omega)
      have h2 := pairCount_mono rosen (k + 1) (Nat.sub_le n 1)
      have h3 : pairCount rosen (k + 1) n + 1 ≤ pairCount rosen (k + 2) n :=
        pairCount_succ_ge rosen (k + 1) n rosen_zero hge
      omega

lemma rosen_lt_succ (k : ℕ) : rosen k < rosen (k + 1) := by
  rcases k with _ | _ | k
  · rw [rosen_zero, rosen_one]
    exact Nat.zero_lt_one
  · rw [rosen_one, rosen_two]
    norm_num
  · by_contra hcon
    exact absurd (le_pairCount_of_le k (rosen (k + 3)) (not_lt.mp hcon))
      (not_le.mpr (rosen_spec (k + 1)))

lemma rosen_strictMono : StrictMono rosen := strictMono_nat_of_lt_succ rosen_lt_succ

/-- Below `rosen (k + 2)` the number of solutions is less than `rosen (k + 2)`. -/
lemma solutionCount_lt (x k : ℕ) (h : x < rosen (k + 2)) : solutionCount x < rosen (k + 2) := by
  have h1 : solutionCount x ≤ pairCount rosen (k + 1) x := by
    unfold solutionCount pairCount
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    obtain ⟨_, h12, hpos, hsum⟩ := hp
    have h2 : rosen p.2 < rosen (k + 2) := by omega
    have h3 := rosen_strictMono.lt_iff_lt.mp h2
    exact ⟨⟨by omega, by omega⟩, h12, hpos, hsum⟩
  exact h1.trans_lt ((pairCount_mono rosen (k + 1) h.le).trans_lt (rosen_spec k))

noncomputable abbrev pairs (n x : ℕ) :=
  (range (n + 1) ×ˢ range (n + 1)).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ x

private theorem memPairs {n x : ℕ} {p : ℕ × ℕ} :
    p ∈ pairs n x ↔ p.1 ≤ n ∧ p.2 ≤ n ∧ p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧
      rosen p.1 + rosen p.2 ≤ x := by
  simp [pairs, and_assoc]

private theorem pairsMonoIndex {m n x : ℕ} (h : m ≤ n) : pairs m x ⊆ pairs n x := by
  intro p hp
  obtain ⟨h₀, h₁, h₂⟩ := memPairs.mp hp
  exact memPairs.mpr ⟨h₀.trans h, h₁.trans h, h₂⟩

private theorem pairsMonoSum {n x y : ℕ} (h : x ≤ y) : pairs n x ⊆ pairs n y := by
  intro p hp
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := memPairs.mp hp
  exact memPairs.mpr ⟨h₀, h₁, h₂, h₃, h₄.trans h⟩

private theorem rosenUpper (r : ℕ) : rosen r ≤ r ^ 2 + 1 := by
  rcases r with _ | _ | k
  · simp [rosen_zero]
  · simp [rosen_one]
  rw [rosen_add_two]
  apply Nat.sInf_le
  apply Nat.lt_succ_of_le
  simpa only [← pow_two] using pairCount_le_sq rosen (k + 1) ((k + 2) ^ 2 + 1)

theorem pairCountAtMost {n : ℕ} (hn : 2 ≤ n) :
    (pairs n (rosen n)).card ≤ rosen n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hsub : pairs (k + 2) (rosen (k + 2)) ⊆
      insert (0, k + 2) (pairs (k + 1) (rosen (k + 2))) := by
    intro p hp
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := memPairs.mp hp
    by_cases h : p.2 = k + 2
    · rw [h] at h₄
      have hz : rosen p.1 = rosen 0 := by rw [rosen_zero]; omega
      exact mem_insert.mpr (Or.inl (Prod.ext (rosen_strictMono.injective hz) h))
    · exact mem_insert_of_mem (memPairs.mpr ⟨by omega, by omega, h₂, h₃, h₄⟩)
  have h₀ := card_le_card hsub
  have h₁ := card_insert_le (a := (0, k + 2)) (s := pairs (k + 1) (rosen (k + 2)))
  have h₂ := rosen_spec k
  change (pairs (k + 1) (rosen (k + 2))).card < rosen (k + 2) at h₂
  omega

private theorem pairCountAtLeast {m n : ℕ} (hmn : m ≤ n) :
    rosen m ≤ (pairs n (rosen m)).card := by
  apply le_trans _ (card_le_card (pairsMonoIndex hmn))
  rcases m with _ | _ | k
  · simp [rosen_zero]
  · rw [rosen_one]
    exact card_pos.mpr ⟨(0, 1), by simp [rosen_zero, rosen_one]⟩
  exact le_pairCount_of_le k (rosen (k + 2)) le_rfl

private theorem pairsInGap {m n : ℕ} (hmn : m ≤ n) (hn : 2 ≤ n) :
    (pairs n (rosen n) \ pairs n (rosen m)).card ≤ rosen n - rosen m := by
  rw [card_sdiff_of_subset (pairsMonoSum (rosen_strictMono.monotone hmn))]
  have h₀ := pairCountAtMost hn
  have h₁ := pairCountAtLeast hmn
  omega

theorem allGaps (M : ℕ) : ∀ n : ℕ, M ≤ n →
    M ^ 2 ≤ 100 * (rosen n - rosen (n - M)) := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro n hn
    by_cases hM : M ≤ 100
    · have hs := rosen_strictMono.add_le_nat M (n - M)
      rw [Nat.add_sub_of_le hn] at hs
      rw [pow_two]
      apply Nat.mul_le_mul hM
      omega
    let r := M / 22
    let h := M / 2
    have hr : 4 ≤ r := by dsimp [r]; omega
    have hfit : 10 * r + 2 ≤ h := by dsimp [r, h]; omega
    have hsmall : h < M := by dsimp [h]; omega
    have hgap := ih h hsmall n (hsmall.le.trans hn)
    have hsq := Nat.pow_le_pow_left hfit 2
    have hcalc : 100 * (r ^ 2 + 1) ≤ (10 * r + 2) ^ 2 := by nlinarith
    have hroom₀ := ((Nat.mul_le_mul_left 100 (rosenUpper r)).trans hcalc).trans (hsq.trans hgap)
    have hroom : rosen r ≤ rosen n - rosen (n - h) := by omega
    have hsum : rosen r + rosen (n - h) ≤ rosen n := by
      have hz := rosen_strictMono.monotone (Nat.sub_le n h)
      omega
    let S := Icc 1 r ×ˢ Icc (n - M + r + 1) (n - h)
    have hsub : S ⊆ pairs n (rosen n) \ pairs n (rosen (n - M)) := by
      intro p hp
      change p ∈ Icc 1 r ×ˢ Icc (n - M + r + 1) (n - h) at hp
      obtain ⟨ha, hb⟩ := mem_product.mp hp
      obtain ⟨hp₀, hp₁⟩ := mem_Icc.mp ha
      obtain ⟨hp₂, hp₃⟩ := mem_Icc.mp hb
      have h₀ := rosen_strictMono.monotone hp₁
      have h₁ := rosen_strictMono.monotone hp₃
      have h₂ : rosen (n - M) < rosen p.2 := rosen_strictMono (by omega)
      refine mem_sdiff.mpr ⟨memPairs.mpr ⟨by omega, by omega, by omega,
        by omega, by omega⟩, ?_⟩
      intro hp'
      have := (memPairs.mp hp').2.2.2.2
      omega
    have hc : S.card = r * (M - h - r) := by
      have h₁ : n - h + 1 - (n - M + r + 1) = M - h - r := by dsimp [r, h]; omega
      simp only [S, card_product, Nat.card_Icc, Nat.add_sub_cancel, h₁]
    have hcount := (card_le_card hsub).trans (pairsInGap (Nat.sub_le n M) (by omega))
    rw [hc] at hcount
    have hrM : M ≤ 30 * r := by dsimp [r]; omega
    have hhM : M ≤ 3 * (M - h - r) := by dsimp [h, r]; omega
    have hprod := Nat.mul_le_mul hrM hhM
    calc
      M ^ 2 ≤ 90 * (r * (M - h - r)) := by
        rw [pow_two]
        calc
          _ ≤ (30 * r) * (3 * (M - h - r)) := hprod
          _ = _ := by ring
      _ ≤ 100 * (rosen n - rosen (n - M)) := by
        exact Nat.mul_le_mul (by decide) hcount


end RosenFacts

/-! Extract a locally finite Stieltjes profile from square-root interval bounds. -/

namespace RosenScaling
open Filter Set MeasureTheory
open scoped Topology NNReal

private theorem bounded_ultralimit (U : Ultrafilter ℕ) (g : ℕ → ℝ) (b : ℝ)
    (hb : ∀ i, g i ∈ Icc 0 b) : ∃ z, Tendsto g U (𝓝 z) := by
  obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map g)
    (show Icc 0 b ∈ U.map g from (show ∀ᶠ i in (U : Filter ℕ), g i ∈ Icc 0 b from Filter.Eventually.of_forall hb))
  exact ⟨z,hz⟩

/-- The additive error accommodates an atom of size tending to zero in the
empirical measures. All thresholds use the same limiting ultrafilter. -/
theorem compact_profile (F : ℕ → ℝ≥0 → ℝ) (err : ℕ → ℝ)
    (herr : Tendsto err atTop (𝓝 0))
    (hzero : ∀ n, F n 0 = 0)
    (hmono : ∀ n, Monotone (F n))
    (hbound : ∀ x, ∃ b, ∀ n, F n x ≤ b)
    (hinterval : ∀ n x y, x ≤ y →
      F n y - F n x ≤ 16 * Real.sqrt ((y : ℝ) - x) + err n) :
    ∃ (U : Ultrafilter ℕ) (μ : Measure ℝ≥0), ↑U ≤ (atTop : Filter ℕ) ∧
      IsLocallyFiniteMeasure μ ∧ μ {0} = 0 ∧
      (∀ x y : ℝ≥0, x ≤ y → μ.real (Ioc x y) ≤ 16 * Real.sqrt ((y : ℝ)-x)) ∧
      ∀ x : ℝ≥0, Tendsto (fun n => F n x) U (𝓝 (μ.real (Iic x))) := by
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hex (x : ℝ≥0) : ∃ v, Tendsto (fun n => F n x) U (𝓝 v) := by
    obtain ⟨b,hb⟩ := hbound x
    apply bounded_ultralimit U _ b
    intro n
    exact ⟨hzero n ▸ hmono n (show 0 ≤ x from bot_le), hb n⟩
  choose f hf using hex
  have hm : Monotone f := fun x y h => le_of_tendsto_of_tendsto' (hf x) (hf y) (fun n => hmono n h)
  have hi {x y : ℝ≥0} (h : x ≤ y) : f y-f x ≤ 16*Real.sqrt ((y : ℝ)-x) := by
    simpa using le_of_tendsto_of_tendsto' ((hf y).sub (hf x))
      (tendsto_const_nhds.add (herr.mono_left hU)) (fun n => hinterval n x y h)
  have h0 : f 0 = 0 := tendsto_nhds_unique (hf 0) (by simpa [hzero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) U (𝓝 0)))
  have hc (x : ℝ≥0) : ContinuousWithinAt f (Ici x) x := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨(ε/17)^2, by positivity, ?_⟩
    intro y hy hdist
    have hxy : x ≤ y := hy
    have hxy' : (x : ℝ) ≤ y := hxy
    have he : (y : ℝ)-x < (ε/17)^2 := by
      simpa [NNReal.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy')] using hdist
    have hs := Real.sq_sqrt (sub_nonneg.mpr hxy')
    have hlt : Real.sqrt ((y : ℝ)-x) < ε/17 := by nlinarith [Real.sqrt_nonneg ((y : ℝ)-x)]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hm hxy))]
    linarith [hi hxy]
  let s : StieltjesFunction ℝ≥0 := ⟨f,hm,hc⟩
  refine ⟨U,s.measure,hU,inferInstance,?_,?_,?_⟩
  · rw [s.measure_singleton, leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from fun _ => bot_le)]; simp
  · intro x y h
    rw [measureReal_def,s.measure_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr (s.mono h))]
    exact hi h
  · intro x
    have hI : Iic x = Icc (0 : ℝ≥0) x := by ext; simp
    rw [measureReal_def,hI,s.measure_Icc,leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from fun _ => bot_le)]
    change Tendsto _ _ (𝓝 (ENNReal.ofReal (f x-f 0)).toReal)
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hm (show 0 ≤ x from bot_le))), h0, sub_zero]
    exact hf x

/-- The same pointwise limit holds uniformly on every compact interval,
even when none of the empirical counting functions is continuous. -/
theorem uniform_on_compacts {F : ℕ → ℝ≥0 → ℝ} {f : ℝ≥0 → ℝ} {err : ℕ → ℝ}
    {l : Filter ℕ} [l.NeBot] (hp : ∀ x, Tendsto (fun n => F n x) l (𝓝 (f x)))
    (he : Tendsto err l (𝓝 0)) (hm : ∀ n, Monotone (F n))
    (hi : ∀ n x y, x ≤ y → F n y-F n x ≤ 16*Real.sqrt ((y : ℝ)-x)+err n)
    (T : ℝ≥0) : TendstoUniformlyOn F f l (Icc 0 T) := by
  have hd (n : ℕ) (x y : ℝ≥0) : dist (F n x) (F n y) ≤
      16*Real.sqrt (dist x y)+err n := by
    rcases le_total x y with h | h
    · rw [dist_comm (F n x),dist_comm x,NNReal.dist_eq,Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (hm n h)),abs_of_nonneg (sub_nonneg.mpr (show (x : ℝ) ≤ y from h))]
      exact hi n x y h
    · rw [NNReal.dist_eq,Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (hm n h)),abs_of_nonneg (sub_nonneg.mpr (show (y : ℝ) ≤ x from h))]
      exact hi n y x h
  have hdf (x y : ℝ≥0) : dist (f x) (f y) ≤ 16*Real.sqrt (dist x y) := by
    simpa using le_of_tendsto_of_tendsto' ((hp x).dist (hp y)) (tendsto_const_nhds.add he)
      (fun n => hd n x y)
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x _
  refine ⟨Metric.ball x ((ε/100)^2), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by positivity)), ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (hp x) (ε/4) (by positivity),
    he.eventually_lt_const (show 0 < ε/4 by positivity)] with n hn hen
  intro y hy
  have hdist := Metric.mem_ball.mp hy
  have hs : Real.sqrt (dist y x) < ε/100 := by
    nlinarith [Real.sq_sqrt (dist_nonneg (x := y) (y := x)),Real.sqrt_nonneg (dist y x)]
  have htri := dist_triangle (f y) (f x) (F n y)
  have htri' := dist_triangle (f x) (F n x) (F n y)
  rw [dist_comm (f x) (F n x), dist_comm (F n x) (F n y)] at htri'
  linarith [hd n y x,hdf y x]

end RosenScaling

/-! Direct control of the triangle appearing in Rosen's continuum reduction. -/

namespace RosenScaling
open MeasureTheory Set
open scoped ENNReal NNReal

def triangle (t : ℝ≥0) := {p : ℝ≥0 × ℝ≥0 | p.1+p.2 ≤ t}

private lemma measurable_triangle (t : ℝ≥0) : MeasurableSet (triangle t) :=
  measurableSet_le (measurable_fst.add measurable_snd) measurable_const

private theorem triangle_cross (α μ ν : Measure ℝ≥0) [SFinite μ] [SFinite ν]
    (t : ℝ≥0) (δ : ℝ≥0∞) (h : ∀ x ≤ t, μ (Iic x) ≤ ν (Iic x)+δ) :
    α.prod μ (triangle t) ≤ α.prod ν (triangle t)+δ*α (Iic t) := by
  rw [Measure.prod_apply (measurable_triangle t),Measure.prod_apply (measurable_triangle t)]
  let correction := (Iic t).indicator (fun _ : ℝ≥0 => δ)
  calc
    _ ≤ ∫⁻ x, (ν (Prod.mk x ⁻¹' triangle t) + correction x) ∂α := by
      apply lintegral_mono
      intro x
      by_cases hx : x ≤ t
      · have he : Prod.mk x ⁻¹' triangle t = Iic (t-x) := by
          ext y
          change x+y ≤ t ↔ y ≤ t-x
          rw [le_tsub_iff_right hx,add_comm]
        simpa [he,correction,hx] using h (t-x) (tsub_le_self)
      · have he : Prod.mk x ⁻¹' triangle t = ∅ := by
          ext y
          change x+y ≤ t ↔ False
          exact iff_false_intro (fun h => hx (le_trans (le_self_add) h))
        simp [he]
    _ = _ := by
      rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Iic)]
      simp [lintegral_indicator measurableSet_Iic]

theorem triangle_swap (μ ν : Measure ℝ≥0) [SFinite μ] [SFinite ν] (t : ℝ≥0) :
    μ.prod ν (triangle t) = ν.prod μ (triangle t) := by
  rw [Measure.prod_apply (measurable_triangle t),Measure.prod_apply_symm (measurable_triangle t)]
  congr 1
  funext x
  congr 1
  ext y
  change x+y ≤ t ↔ y+x ≤ t
  rw [add_comm]

theorem triangle_stability (μ ν : Measure ℝ≥0) [SFinite μ] [SFinite ν]
    (t : ℝ≥0) (δ : ℝ≥0∞) (h : ∀ x ≤ t, μ (Iic x) ≤ ν (Iic x)+δ) :
    μ.prod μ (triangle t) ≤ ν.prod ν (triangle t)+δ*(μ (Iic t)+ν (Iic t)) := by
  have h1 := triangle_cross μ μ ν t δ h
  have h2 := triangle_cross ν μ ν t δ h
  rw [triangle_swap μ ν] at h1
  calc
    _ ≤ _ := h1
    _ ≤ _ := add_le_add_left h2 _
    _ = _ := by ring

private theorem finite_initial (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ] (t : ℝ≥0) :
    μ (Iic t) ≠ ∞ := by
  have h : Iic t = Icc (0 : ℝ≥0) t := by ext; simp
  rw [h]
  exact isCompact_Icc.measure_ne_top

private theorem finite_triangle (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ] (t : ℝ≥0) :
    μ.prod μ (triangle t) ≠ ∞ := by
  apply measure_ne_top_of_subset (s := Iic t ×ˢ Iic t)
  · intro p hp
    change p.1 + p.2 ≤ t at hp
    exact ⟨le_trans (le_self_add) hp, le_trans (le_add_self) hp⟩
  · rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (finite_initial μ t) (finite_initial μ t)

private theorem triangle_real_le (μ ν : Measure ℝ≥0) [IsLocallyFiniteMeasure μ]
    [IsLocallyFiniteMeasure ν] (t : ℝ≥0) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ x ≤ t, μ.real (Iic x) ≤ ν.real (Iic x)+δ) :
    (μ.prod μ).real (triangle t) ≤ (ν.prod ν).real (triangle t) +
        δ*(μ.real (Iic t)+ν.real (Iic t)) := by
  have he := triangle_stability μ ν t (ENNReal.ofReal δ) (fun x hx => by
    have hx' := ENNReal.ofReal_le_ofReal (h x hx)
    rwa [ENNReal.ofReal_add measureReal_nonneg hδ,ofReal_measureReal (finite_initial μ x),
      ofReal_measureReal (finite_initial ν x)] at hx')
  have ht := (ENNReal.toReal_le_toReal (finite_triangle μ t) (by
    apply ENNReal.add_ne_top.mpr
    exact ⟨finite_triangle ν t, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨finite_initial μ t,finite_initial ν t⟩)⟩)).mpr he
  simpa [measureReal_def, ENNReal.toReal_add, finite_initial, finite_triangle, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hδ,ENNReal.mul_ne_top,ENNReal.add_ne_top] using ht

/-- Uniform convergence of cumulative masses on [0,t] implies convergence of
the pair masses at t, even if the approximating measures have atoms. -/
theorem triangle_tendsto {ι : Type*} {l : Filter ι} (μ : ι → Measure ℝ≥0) (ν : Measure ℝ≥0)
    [∀ i, IsLocallyFiniteMeasure (μ i)] [IsLocallyFiniteMeasure ν] (t : ℝ≥0)
    (h : TendstoUniformlyOn (fun i x => (μ i).real (Iic x)) (fun x => ν.real (Iic x)) l (Icc 0 t)) :
    Filter.Tendsto (fun i => ((μ i).prod (μ i)).real (triangle t)) l
      (nhds ((ν.prod ν).real (triangle t))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M := 2 * ν.real (Iic t) + 2
  have hM : 0 < M := by dsimp [M]; positivity
  let δ := min 1 (ε/M)
  have hd : 0 < δ := lt_min (by norm_num) (div_pos hε hM)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ hd] with i hi
  have hab x (hx : x ≤ t) := hi x ⟨bot_le,hx⟩
  simp only [Real.dist_eq,abs_lt] at hab
  have ha := triangle_real_le (μ i) ν t δ hd.le (fun x hx => by linarith [(hab x hx).1])
  have hb := triangle_real_le ν (μ i) t δ hd.le (fun x hx => by linarith [(hab x hx).2])
  have ht := (hab t le_rfl).1
  have h1 : δ ≤ 1 := min_le_left _ _
  have hm' : (μ i).real (Iic t)+ν.real (Iic t) < M := by dsimp [M]; linarith
  have h2 := mul_lt_mul_of_pos_left hm' hd
  have h3 := (le_div_iff₀ hM).mp (show δ ≤ ε/M from min_le_right _ _)
  rw [Real.dist_eq,abs_lt]
  constructor <;> nlinarith only [ha,hb,h2,h3]

end RosenScaling

/-! A common limiting distribution and subsequential limit of the pair mass. -/

namespace RosenScaling
open Set MeasureTheory Filter
open scoped NNReal Topology

theorem pair_limit (m : ℕ → Measure ℝ≥0) [∀ n, IsLocallyFiniteMeasure (m n)]
    (err : ℕ → ℝ) (herr : Tendsto err atTop (𝓝 0))
    (hzero : ∀ n, (m n).real (Iic 0) = 0)
    (hb : ∀ x, ∃ b, ∀ n, (m n).real (Iic x) ≤ b)
    (hi : ∀ n x y, x ≤ y → (m n).real (Iic y)-(m n).real (Iic x) ≤
      16*Real.sqrt ((y : ℝ)-x)+err n) :
    ∃ (U : Ultrafilter ℕ) (μ : Measure ℝ≥0) (j : ℕ → ℕ),
      ↑U ≤ (atTop : Filter ℕ) ∧ StrictMono j ∧ IsLocallyFiniteMeasure μ ∧ μ {0} = 0 ∧
      (∀ x y : ℝ≥0, x ≤ y → μ.real (Ioc x y) ≤ 16*Real.sqrt ((y : ℝ)-x)) ∧
      (∀ t : ℝ≥0, TendstoUniformlyOn (fun n x => (m n).real (Iic x))
        (fun x => μ.real (Iic x)) U (Icc 0 t)) ∧
      (∀ t : ℝ≥0, Tendsto (fun n => ((m n).prod (m n)).real (triangle t)) U
        (𝓝 ((μ.prod μ).real (triangle t)))) ∧
      Tendsto (fun k => ((m (j k)).prod (m (j k))).real (triangle 1)) atTop
        (𝓝 ((μ.prod μ).real (triangle 1))) := by
  have hm (n : ℕ) : Monotone (fun x => (m n).real (Iic x)) := by
    intro x y h
    refine measureReal_mono (Iic_subset_Iic.mpr h) ?_
    have hI : Iic y = Icc (0 : ℝ≥0) y := by ext; simp
    rw [hI]
    exact isCompact_Icc.measure_ne_top
  obtain ⟨U, μ, hU, hfin, hz, hbound, hp⟩ :=
    compact_profile _ err herr hzero hm hb hi
  let _ := hfin
  have hu (t : ℝ≥0) := uniform_on_compacts hp (herr.mono_left hU) hm hi t
  have ht (t : ℝ≥0) := triangle_tendsto m μ t (hu t)
  have hc := mapClusterPt_iff_ultrafilter.mpr ⟨U,hU,ht 1⟩
  obtain ⟨j,hj,hlim⟩ := hc.tendsto_subseq
  exact ⟨U,μ,j,hU,hj,hfin,hz,hbound,hu,ht,hlim⟩

end RosenScaling

/-! The empirical measures at scale N use the first N positive Rosen terms. -/
namespace RosenScaling
open Erdos954 RosenFacts Finset Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

noncomputable def lastIndex (x : ℕ) := Nat.findGreatest (fun i => rosen i ≤ x) x

lemma last_le (x : ℕ) : rosen (lastIndex x) ≤ x :=
  Nat.findGreatest_spec (P := fun i => rosen i ≤ x) (Nat.zero_le x) (by simp [rosen_zero])

lemma le_last_iff (i x : ℕ) : i ≤ lastIndex x ↔ rosen i ≤ x :=
  ⟨fun h => (rosen_strictMono.monotone h).trans (last_le x),
   fun h => Nat.le_findGreatest (rosen_strictMono.le_apply.trans h) h⟩

lemma gap_count (x y : ℕ) (hxy : x ≤ y) :
    (lastIndex y : ℝ)-lastIndex x ≤ 1+10*Real.sqrt ((y : ℝ)-x) := by
  by_cases h : lastIndex y ≤ lastIndex x
  · have h' : (lastIndex y : ℝ) ≤ lastIndex x := by exact_mod_cast h
    linarith [Real.sqrt_nonneg ((y : ℝ)-x)]
  have hl : x < rosen (lastIndex x + 1) := by
    by_contra! h'
    have := (le_last_iff _ _).mpr h'
    omega
  let gap := lastIndex y - (lastIndex x + 1)
  have he : lastIndex y - gap = lastIndex x + 1 := by dsimp [gap]; omega
  have hg := allGaps gap (lastIndex y) (by dsimp [gap]; omega)
  rw [he] at hg
  have hy := last_le y
  have hs : gap^2 ≤ 100*(y-x) := by omega
  have hsr : (gap : ℝ)^2 ≤ 100*((y : ℝ)-x) := by
    rw [← Nat.cast_sub hxy]; exact_mod_cast hs
  have heq : lastIndex y = gap + lastIndex x + 1 := by dsimp [gap]; omega
  rw [heq]
  push_cast
  have hr := Real.sq_sqrt (show 0 ≤ (y : ℝ)-x by exact sub_nonneg.mpr (by exact_mod_cast hxy))
  nlinarith [Real.sqrt_nonneg ((y : ℝ)-x), sq_nonneg ((gap : ℝ)-10*Real.sqrt ((y : ℝ)-x))]

noncomputable def rootPos (N i : ℕ) : ℝ≥0 := (rosen i : ℝ≥0) / N

noncomputable def empirical (N : ℕ) : Measure ℝ≥0 :=
  ENNReal.ofReal (1/Real.sqrt N) •
    ∑ i ∈ Finset.Icc 1 N, Measure.dirac (rootPos N i)

instance (N : ℕ) : IsFiniteMeasure (empirical N) := by
  constructor
  simp [empirical, Measure.finsetSum_apply, Measure.smul_apply, ENNReal.mul_lt_top]

lemma scaled_iff {N : ℕ} (hn : 0 < N) (i : ℕ) (x : ℝ≥0) :
    rootPos N i ≤ x ↔ i ≤ lastIndex ⌊(N : ℝ)*x⌋₊ := by
  rw [le_last_iff,Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ N*x)]
  change ((rosen i : ℝ) / N ≤ (x : ℝ)) ↔ _
  rw [div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < N),mul_comm]

theorem empirical_cdf {N : ℕ} (hn : 0 < N) (x : ℝ≥0) :
    (empirical N).real (Set.Iic x) =
      (min N (lastIndex ⌊(N : ℝ)*x⌋₊) : ℕ) / Real.sqrt N := by
  have hs : (Finset.Icc 1 N).filter (fun i => rootPos N i ≤ x) =
      Finset.Icc 1 (min N (lastIndex ⌊(N : ℝ)*x⌋₊)) := by
    ext i
    simp [scaled_iff hn, and_assoc]
  simp only [empirical,measureReal_def,Measure.smul_apply, smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/Real.sqrt N)]
  rw [Measure.finsetSum_apply]
  simp only [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
  rw [← Finset.sum_filter]
  simp [hs, Nat.card_Icc, div_eq_mul_inv, mul_comm]

theorem empirical_interval {N : ℕ} (hn : 0 < N) (x y : ℝ≥0) (hxy : x ≤ y) :
    (empirical N).real (Set.Iic y) - (empirical N).real (Set.Iic x) ≤
      16*Real.sqrt ((y : ℝ)-x) + 11/Real.sqrt N := by
  let X := ⌊(N : ℝ)*x⌋₊
  let Y := ⌊(N : ℝ)*y⌋₊
  have hfloor : X ≤ Y := Nat.floor_mono (mul_le_mul_of_nonneg_left (show (x : ℝ) ≤ y from hxy) (by positivity))
  have hlast : lastIndex X ≤ lastIndex Y := (le_last_iff _ _).mpr ((last_le X).trans hfloor)
  have hcap : min N (lastIndex Y) - min N (lastIndex X) ≤ lastIndex Y - lastIndex X := by omega
  have hc : ((min N (lastIndex Y) : ℕ) : ℝ) - ((min N (lastIndex X) : ℕ) : ℝ) ≤ (lastIndex Y : ℝ)-lastIndex X := by
    have hh : ((min N (lastIndex Y) : ℕ) : ℝ)+lastIndex X ≤ (lastIndex Y : ℝ)+(min N (lastIndex X) : ℕ) := by
      exact_mod_cast (show min N (lastIndex Y)+lastIndex X ≤ lastIndex Y+min N (lastIndex X) by omega)
    linarith
  have hY : (Y : ℝ) ≤ (N : ℝ)*y := Nat.floor_le (by positivity)
  have hX : (N : ℝ)*x < (X : ℝ)+1 := Nat.lt_floor_add_one _
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hdiff : 0 ≤ (y : ℝ)-x := sub_nonneg.mpr hxy
  have hsr : Real.sqrt ((Y : ℝ)-X) ≤ Real.sqrt N * Real.sqrt ((y : ℝ)-x) + 1 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    have heq : (Real.sqrt N * Real.sqrt ((y : ℝ)-x))^2 = (N : ℝ)*((y : ℝ)-x) := by
      rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hdiff]
    nlinarith [mul_nonneg hN.le (Real.sqrt_nonneg ((y : ℝ)-x))]
  simp only [empirical_cdf hn,← sub_div]
  change ((min N (lastIndex Y) : ℕ) - ((min N (lastIndex X) : ℕ) : ℝ))/Real.sqrt N ≤ _
  rw [div_le_iff₀ hN,add_mul,div_mul_cancel₀ _ hN.ne']
  push_cast at *
  nlinarith [gap_count X Y hfloor,mul_nonneg hN.le (Real.sqrt_nonneg ((y : ℝ)-x))]

lemma empirical_zero {N : ℕ} (hn : 0 < N) : (empirical N).real (Set.Iic 0) = 0 := by
  have hz : lastIndex 0 = 0 := Nat.eq_zero_of_le_zero (rosen_strictMono.le_apply.trans (last_le 0))
  simp [empirical_cdf hn, hz]

/-- The common pair limit applies to the actual rescaled Rosen measures. -/
theorem empirical_limit (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) (hp : ∀ i, 0 < n i) :
    ∃ (U : Ultrafilter ℕ) (μ : Measure ℝ≥0) (j : ℕ → ℕ),
      ↑U ≤ (atTop : Filter ℕ) ∧ StrictMono j ∧ IsLocallyFiniteMeasure μ ∧ μ {0} = 0 ∧
      (∀ x y : ℝ≥0, x ≤ y → μ.real (Set.Ioc x y) ≤ 16*Real.sqrt ((y : ℝ)-x)) ∧
      (∀ t : ℝ≥0, TendstoUniformlyOn (fun i x => (empirical (n i)).real (Set.Iic x))
        (fun x => μ.real (Set.Iic x)) U (Set.Icc 0 t)) ∧
      (∀ t : ℝ≥0, Tendsto (fun i => ((empirical (n i)).prod (empirical (n i))).real (triangle t))
        U (𝓝 ((μ.prod μ).real (triangle t)))) ∧
      Tendsto (fun k => ((empirical (n (j k))).prod (empirical (n (j k)))).real (triangle 1))
        atTop (𝓝 ((μ.prod μ).real (triangle 1))) := by
  apply pair_limit _ (fun i => 11/Real.sqrt (n i))
  · exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn))
  · exact fun i => empirical_zero (hp i)
  · intro x
    refine ⟨16*Real.sqrt x+11, fun i => ?_⟩
    have hi := empirical_interval (hp i) 0 x bot_le
    rw [empirical_zero (hp i)] at hi
    have h1 : 1 ≤ Real.sqrt (n i) := (Real.one_le_sqrt.mpr (by exact_mod_cast hp i))
    have hs : 11/Real.sqrt (n i) ≤ 11 := div_le_self (by norm_num) h1
    simp at hi
    linarith
  · exact fun i => empirical_interval (hp i)

end RosenScaling

/-! Integer pair counts associated to the scaled Rosen measures. -/

namespace RosenScaling
open Erdos954 RosenFacts Finset MeasureTheory
open scoped ENNReal NNReal

noncomputable def ordered (N X : ℕ) :=
  ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p =>
    rosen p.1 + rosen p.2 ≤ X).card

private lemma root_sum_le {N : ℕ} (hn : 0 < N) (i j : ℕ) (t : ℝ≥0) :
    rootPos N i + rootPos N j ≤ t ↔ rosen i+rosen j ≤ ⌊(N : ℝ)*t⌋₊ := by
  rw [Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ N*t)]
  change (rosen i : ℝ)/N + (rosen j : ℝ)/N ≤ t ↔ _
  rw [← add_div,div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ)<N),mul_comm]
  push_cast
  rfl

theorem empirical_triangle {N : ℕ} (hn : 0 < N) (t : ℝ≥0) :
    ((empirical N).prod (empirical N)).real (triangle t) =
      ordered N ⌊(N : ℝ)*t⌋₊ / (N : ℝ) := by
  classical
  have hs : MeasurableSet (triangle t) := measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have hc : (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
      if rootPos N i + rootPos N j ≤ t then (1 : ℝ≥0∞) else 0) =
      ordered N ⌊(N : ℝ)*t⌋₊ := by
    simp_rw [root_sum_le hn]
    rw [← Finset.sum_product']
    simp [ordered]
  let c := ENNReal.ofReal (1/Real.sqrt N)
  have eq : (empirical N).prod (empirical N) (triangle t) =
      c*(c*ordered N ⌊(N : ℝ)*t⌋₊) := by
    rw [Measure.prod_apply hs]
    unfold empirical
    rw [lintegral_smul_measure,lintegral_finsetSum_measure]
    simp only [lintegral_dirac,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply]
    simp_rw [Measure.dirac_apply' _ (measurable_prodMk_left hs)]
    change c * (∑ i ∈ Finset.Icc 1 N, c * ∑ j ∈ Finset.Icc 1 N,
      if rootPos N i + rootPos N j ≤ t then 1 else 0) = _
    rw [← Finset.mul_sum,hc]
  rw [measureReal_def,eq]
  simp only [c,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/Real.sqrt N)]
  have hpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  field_simp
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)]

/-- Sorting ordered positive pairs into unordered pairs introduces a diagonal;
the original count also includes the pairs with first coordinate zero. -/
theorem compare_pairs (X : ℕ) :
    ordered X X ≤ 2 * solutionCount X ∧
    2 * solutionCount X ≤ ordered X X + 3 * lastIndex X := by
  classical
  let s := (Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter fun p => rosen p.1 + rosen p.2 ≤ X
  let u := s.filter fun p => p.1 ≤ p.2
  let d := u.filter fun p => p.1 = p.2
  let z := (pairs X X).filter fun p => p.1 = 0
  have hs : (s.filter fun p => ¬p.1 ≤ p.2).card = (u.filter fun p => ¬p.1 = p.2).card := by
    apply Finset.card_bij' (fun p _ => p.swap) (fun p _ => p.swap)
    · simp
    · simp
    · rintro ⟨i,j⟩ h
      simp [s,u,add_comm] at *
      omega
    · rintro ⟨i,j⟩ h
      simp [s,u,add_comm] at *
      omega
  have hu : ((pairs X X).filter fun p => ¬p.1 = 0) = u := by
    ext ⟨i,j⟩
    simp [pairs,u,s]
    omega
  have hdiag : d.card ≤ lastIndex X := by
    classical
    calc
      _ ≤ (Finset.Icc 1 (lastIndex X)).card := by
        apply Finset.card_le_card_of_injOn Prod.fst
        · rintro ⟨i,j⟩ h
          simp [d,u,s] at h
          simp only [Finset.mem_coe,Finset.mem_Icc,le_last_iff]
          omega
        · rintro ⟨i,j⟩ h ⟨k,l⟩ h' eq
          simp [d,u,s] at h h'
          simp_all
      _ = _ := by simp
  have hzero : z.card ≤ lastIndex X := by
    calc
      _ ≤ (Finset.Icc 1 (lastIndex X)).card := by
        apply Finset.card_le_card_of_injOn Prod.snd
        · rintro ⟨i,j⟩ h
          simp [z,pairs] at h
          simp only [Finset.mem_coe,Finset.mem_Icc,le_last_iff]
          omega
        · rintro ⟨i,j⟩ h ⟨k,l⟩ h' eq
          simp [z,pairs] at h h'
          simp_all
      _ = _ := by simp
  have h1 := Finset.card_filter_add_card_filter_not (s := s) (fun p => p.1 ≤ p.2)
  have h2 := Finset.card_filter_add_card_filter_not (s := u) (fun p => p.1 = p.2)
  have h3 := Finset.card_filter_add_card_filter_not (s := pairs X X) (fun p => p.1 = 0)
  rw [hs] at h1
  rw [hu] at h3
  change u.card + _ = s.card at h1
  change d.card + _ = u.card at h2
  change z.card + u.card = (pairs X X).card at h3
  change s.card ≤ 2*(pairs X X).card ∧ 2*(pairs X X).card ≤ s.card+3*lastIndex X
  omega

lemma ordered_cutoff {X N : ℕ} (h : lastIndex X ≤ N) : ordered N X = ordered (lastIndex X) X := by
  unfold ordered
  congr 1
  ext ⟨i,j⟩
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
  have hi : rosen i + rosen j ≤ X → i ≤ lastIndex X := fun hg => (le_last_iff _ _).mpr (by omega)
  have hj : rosen i + rosen j ≤ X → j ≤ lastIndex X := fun hg => (le_last_iff _ _).mpr (by omega)
  omega

lemma last_sqrt (X : ℕ) : (lastIndex X : ℝ) ≤ 10*Real.sqrt X := by
  have h := allGaps (lastIndex X) (lastIndex X) le_rfl
  simp only [Nat.sub_self,rosen_zero,Nat.sub_zero] at h
  have h' : (lastIndex X : ℝ)^2 ≤ 100*(X : ℝ) := by
    exact_mod_cast h.trans (Nat.mul_le_mul_left _ (last_le X))
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ X by positivity),Real.sqrt_nonneg (X : ℝ)]

theorem count_mass_error {N : ℕ} (hn : 0 < N) (t : ℝ≥0) (hcut : lastIndex ⌊(N : ℝ)*t⌋₊ ≤ N) :
    |(solutionCount ⌊(N : ℝ)*t⌋₊ : ℝ)/N - ((empirical N).prod (empirical N)).real (triangle t)/2|
      ≤ 15*Real.sqrt t / Real.sqrt N := by
  let X := ⌊(N : ℝ)*t⌋₊
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  have hRT := Real.sqrt_pos.mpr hN
  have hcomp := compare_pairs X
  have hcut' : ordered N X = ordered X X := (ordered_cutoff hcut).trans
    (ordered_cutoff (rosen_strictMono.le_apply.trans (last_le X))).symm
  have ha : (ordered N X : ℝ) ≤ 2*(solutionCount X : ℝ) := by rw [hcut']; exact_mod_cast hcomp.1
  have hb : 2*(solutionCount X : ℝ) ≤ (ordered N X : ℝ)+3*(lastIndex X : ℝ) := by
    rw [hcut']; exact_mod_cast hcomp.2
  have hs : Real.sqrt X ≤ Real.sqrt N * Real.sqrt t := by
    rw [← Real.sqrt_mul hN.le]; exact Real.sqrt_le_sqrt (Nat.floor_le (by positivity))
  have hc : (lastIndex X : ℝ) ≤ 10*(Real.sqrt N*Real.sqrt t) := by linarith [last_sqrt X]
  rw [empirical_triangle hn]
  change |(solutionCount X : ℝ)/N - (ordered N X : ℝ)/N/2| ≤ _
  have hh : (15*Real.sqrt t / Real.sqrt N)*(N : ℝ) = 15*Real.sqrt t*Real.sqrt N := by
    nth_rw 2 [← Real.sq_sqrt hN.le]
    field_simp
  rw [abs_le]
  constructor <;> apply (mul_le_mul_iff_left₀ hN).mp <;>
    simp only [sub_mul,div_mul_cancel₀ _ hN.ne',neg_mul,hh] <;>
    field_simp [hN.ne',hRT.ne'] <;>
    nlinarith [mul_nonneg hRT.le (Real.sqrt_nonneg (t : ℝ))]

lemma pairs_cutoff {X N : ℕ} (h : lastIndex X ≤ N) : pairs N X = pairs (lastIndex X) X := by
  ext ⟨i,j⟩
  simp only [pairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  have hi : rosen i + rosen j ≤ X → i ≤ lastIndex X := fun hg => (le_last_iff _ _).mpr (by omega)
  have hj : rosen i + rosen j ≤ X → j ≤ lastIndex X := fun hg => (le_last_iff _ _).mpr (by omega)
  omega

lemma count_lower (X : ℕ) : X ≤ solutionCount X := by
  have hx : X < rosen (X+2) := by have := rosen_strictMono.le_apply (x := X+2); omega
  have h := rosen_min X X hx
  change X ≤ (pairs (X+1) X).card at h
  change X ≤ (pairs X X).card
  have hi := rosen_strictMono.le_apply.trans (last_le X)
  rwa [pairs_cutoff (show lastIndex X ≤ X+1 by omega), ← pairs_cutoff hi] at h

lemma count_contact {i : ℕ} (hi : 2 ≤ i) : solutionCount (rosen i) = rosen i := by
  apply le_antisymm _ (count_lower _)
  have he : lastIndex (rosen i) = i := by
    apply le_antisymm
    · exact rosen_strictMono.le_iff_le.mp (last_le _)
    · exact (le_last_iff _ _).mpr le_rfl
  change (pairs (rosen i) (rosen i)).card ≤ _
  rw [pairs_cutoff (rosen_strictMono.le_apply.trans (last_le (rosen i))),he]
  exact pairCountAtMost hi

end RosenScaling

/-! Passage from Rosen pair masses to the original normalized integer counts. -/

namespace RosenScaling
open Erdos954 Filter MeasureTheory
open scoped NNReal Topology

lemma eventual_cut {ι : Type*} {l : Filter ι} {n : ι → ℕ} (hn : Tendsto n l atTop) (t : ℝ≥0) :
    ∀ᶠ i in l, 0 < n i ∧ lastIndex ⌊(n i : ℝ)*t⌋₊ ≤ n i := by
  have hnr : Tendsto (fun i => (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  filter_upwards [hn.eventually_ge_atTop 1,hnr.eventually_ge_atTop (100*t)] with i hi ht
  refine ⟨hi,?_⟩
  have hf : (⌊(n i : ℝ)*t⌋₊ : ℝ) ≤ (n i : ℝ)*t := Nat.floor_le (by positivity)
  have hs := last_sqrt ⌊(n i : ℝ)*t⌋₊
  have hN : 0 < (n i : ℝ) := by exact_mod_cast hi
  have h : 10*Real.sqrt ⌊(n i : ℝ)*t⌋₊ ≤ (n i : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ ⌊(n i : ℝ)*t⌋₊ by positivity),
      mul_nonneg hN.le (sub_nonneg.mpr ht), Real.sqrt_nonneg (⌊(n i : ℝ)*t⌋₊ : ℝ)]
  exact_mod_cast hs.trans h

theorem count_tendsto {ι : Type*} {l : Filter ι} {n : ι → ℕ} (hn : Tendsto n l atTop)
    (t : ℝ≥0) (v : ℝ) (ht : Tendsto
      (fun i => ((empirical (n i)).prod (empirical (n i))).real (triangle t)) l (𝓝 v)) :
    Tendsto (fun i => (solutionCount ⌊(n i : ℝ)*t⌋₊ : ℝ)/n i) l (𝓝 (v/2)) := by
  have er := (tendsto_const_nhds (x := 15*Real.sqrt t)).div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn))
  have ha := (eventual_cut hn t).mono fun i hi => count_mass_error hi.1 t hi.2
  have hd := squeeze_zero' (Filter.Eventually.of_forall fun i => abs_nonneg
    ((solutionCount ⌊(n i : ℝ)*t⌋₊ : ℝ)/(n i) -
      ((empirical (n i)).prod (empirical (n i))).real (triangle t)/2)) ha er
  have hz := (tendsto_zero_iff_abs_tendsto_zero _).mpr hd
  simpa using hz.add (ht.div_const 2)

theorem floor_tendsto {ι : Type*} {l : Filter ι} {n : ι → ℕ} (hn : Tendsto n l atTop)
    (t : ℝ≥0) : Tendsto (fun i => (⌊(n i : ℝ)*t⌋₊ : ℝ)/n i) l (𝓝 (t : ℝ)) := by
  have er := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have hd : Tendsto (fun i => (t : ℝ)-(⌊(n i : ℝ)*t⌋₊ : ℝ)/n i) l (𝓝 0) := by
    apply squeeze_zero' _ _ er
    · filter_upwards [hn.eventually_ge_atTop 1] with i hi
      have hpos : (0 : ℝ) < n i := by exact_mod_cast hi
      apply sub_nonneg.mpr
      apply (div_le_iff₀ hpos).mpr
      rw [mul_comm]
      exact Nat.floor_le (by positivity)
    · filter_upwards [hn.eventually_ge_atTop 1] with i hi
      have hpos : (0 : ℝ) < n i := by exact_mod_cast hi
      have hh := Nat.lt_floor_add_one ((n i : ℝ)*t)
      apply (mul_le_mul_iff_left₀ hpos).mp
      simp only [Function.comp_apply]
      rw [sub_mul,div_mul_cancel₀ _ hpos.ne',div_mul_cancel₀ _ hpos.ne']
      linarith
  simpa using (tendsto_const_nhds (x := (t : ℝ))).sub hd

end RosenScaling

/-! Continuity of pair mass and passage of the discrete contact equalities. -/
namespace RosenScaling
open Erdos954 RosenFacts Filter Set MeasureTheory
open scoped NNReal ENNReal Topology

private lemma init_fin (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ] (x : ℝ≥0) : μ (Iic x) ≠ ∞ := by
  have he : Iic x = Icc (0 : ℝ≥0) x := by ext; simp
  rw [he]; exact isCompact_Icc.measure_ne_top

private lemma slice (μ : Measure ℝ≥0) (h0 : μ {0} = 0) (x t : ℝ≥0) :
    μ (Prod.mk x ⁻¹' triangle t) = μ (Iic (t-x)) := by
  by_cases hx : x ≤ t
  · congr 1
    ext y
    change x+y ≤ t ↔ y ≤ t-x
    rw [le_tsub_iff_right hx,add_comm]
  · rw [tsub_eq_zero_of_le (le_of_not_ge hx)]
    have he : Prod.mk x ⁻¹' triangle t = ∅ := by
      ext y
      change x+y ≤ t ↔ False
      exact iff_false_intro fun h => hx (le_trans le_self_add h)
    have hz : Iic (0 : ℝ≥0) = {0} := by ext y; change y ≤ 0 ↔ y = 0; exact ⟨fun h => le_antisymm h bot_le, fun h => h.le⟩
    simpa [he,hz] using h0.symm

private lemma tri_fin (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ] (t : ℝ≥0) :
    μ.prod μ (triangle t) ≠ ∞ := by
  apply measure_ne_top_of_subset (s := Iic t ×ˢ Iic t)
  · intro p hp
    change p.1+p.2 ≤ t at hp
    exact ⟨le_trans le_self_add hp,le_trans le_add_self hp⟩
  · rw [Measure.prod_prod]; exact ENNReal.mul_ne_top (init_fin μ t) (init_fin μ t)

private lemma triangle_inc (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ] (h0 : μ {0} = 0)
    (hb : ∀ x y : ℝ≥0, x ≤ y → μ.real (Ioc x y) ≤ 16*Real.sqrt ((y : ℝ)-x))
    {s t : ℝ≥0} (hst : s ≤ t) :
    (μ.prod μ).real (triangle t) ≤ (μ.prod μ).real (triangle s) +
      16*Real.sqrt ((t : ℝ)-s)*μ.real (Iic t) := by
  let D := ENNReal.ofReal (16*Real.sqrt ((t : ℝ)-s))
  have measurableTr (v : ℝ≥0) : MeasurableSet (triangle v) := measurableSet_le
    (measurable_fst.add measurable_snd) measurable_const
  have bound (x : ℝ≥0) : μ (Prod.mk x ⁻¹' triangle t) ≤
      μ (Prod.mk x ⁻¹' triangle s) + (Iic t).indicator (fun _ => D) x := by
    by_cases hx : x ≤ t
    · rw [indicator_of_mem (show x ∈ Iic t from hx), slice μ h0,slice μ h0]
      have hst' : s-x ≤ t-x := tsub_le_tsub_right hst x
      have diff : ((t-x : ℝ≥0) : ℝ)-(s-x : ℝ≥0) ≤ (t : ℝ)-s := by
        rw [NNReal.coe_sub hx]
        by_cases hxs : x ≤ s
        · rw [NNReal.coe_sub hxs]; linarith
        · rw [tsub_eq_zero_of_le (le_of_not_ge hxs)]; simp only [NNReal.coe_zero,sub_zero]; have hh : (s : ℝ) < x := lt_of_not_ge hxs; linarith
      have h := (hb _ _ hst').trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt diff) (by norm_num))
      have h' := ENNReal.ofReal_le_ofReal h
      rw [ofReal_measureReal (measure_ne_top_of_subset Ioc_subset_Iic_self (init_fin μ _))] at h'
      have he : Iic (t-x) = Iic (s-x) ∪ Ioc (s-x) (t-x) := (Iic_union_Ioc_eq_Iic hst').symm
      rw [he]
      exact (measure_union_le _ _).trans (add_le_add_right h' _)
    · have hs : ¬ x ≤ s := fun h => hx (h.trans hst)
      simp [slice μ h0,tsub_eq_zero_of_le (le_of_not_ge hx),tsub_eq_zero_of_le (le_of_not_ge hs),hx]
  have he : (μ.prod μ) (triangle t) ≤ (μ.prod μ) (triangle s)+D*μ (Iic t) := by
    rw [Measure.prod_apply (measurableTr t),Measure.prod_apply (measurableTr s)]
    exact (lintegral_mono bound).trans_eq (by
      rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Iic),lintegral_indicator measurableSet_Iic,setLIntegral_const])
  have h := (ENNReal.toReal_le_toReal (tri_fin μ t) (ENNReal.add_ne_top.mpr
    ⟨tri_fin μ s, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (init_fin μ t)⟩)).mpr he
  rw [ENNReal.toReal_add (tri_fin μ s) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (init_fin μ t)), ENNReal.toReal_mul] at h
  simpa only [D,measureReal_def,ENNReal.toReal_ofReal (by positivity : 0 ≤ 16*Real.sqrt ((t : ℝ)-s))] using h

private lemma window_upper {ι : Type*} {l : Filter ι} [l.NeBot] {n : ι → ℕ}
    (hn : Tendsto n l atTop) (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ]
    (hf : ∀ x, Tendsto (fun i => (empirical (n i)).real (Iic x)) l (𝓝 (μ.real (Iic x))))
    (ht : ∀ x : ℝ≥0, Tendsto (fun i => (solutionCount ⌊(n i : ℝ)*x⌋₊ : ℝ)/n i) l
      (𝓝 ((μ.prod μ).real (triangle x)/2)))
    {a x b : ℝ≥0} (ha : 0 < a) (hax : a < x) (hxb : x < b) (hx : x ∈ μ.support) :
    (μ.prod μ).real (triangle a)/2 ≤ (b : ℝ) := by
  have hpos := (Measure.mem_support_iff_forall _).mp hx (Ioc a b)
    (mem_of_superset (Ioo_mem_nhds hax hxb) Ioo_subset_Ioc_self)
  have hfin : μ (Ioc a b) ≠ ∞ := measure_ne_top_of_subset Ioc_subset_Iic_self (init_fin μ b)
  have hr : 0 < μ.real (Ioc a b) := ENNReal.toReal_pos hpos.ne' hfin
  have hsplit : μ.real (Iic b) = μ.real (Iic a) + μ.real (Ioc a b) := by
    rw [← Iic_union_Ioc_eq_Iic (hax.trans hxb).le,
      measureReal_union (by exact Set.disjoint_left.mpr fun _ hi hj => (not_lt_of_ge hi) hj.1) measurableSet_Ioc (init_fin μ a) hfin]
  have hlt := (hf a).eventually_lt (hf b) (by linarith : μ.real (Iic a)<μ.real (Iic b))
  have hlarge : ∀ᶠ i in l, 1 ≤ (n i : ℝ)*a :=
    ((tendsto_natCast_atTop_atTop.comp hn).atTop_mul_const (show (0 : ℝ) < a from ha)).eventually_ge_atTop _
  apply le_of_tendsto (ht a)
  filter_upwards [hlt,hn.eventually_ge_atTop 1,hlarge] with i hlt hi hlarge
  rw [empirical_cdf hi,empirical_cdf hi] at hlt
  have hrtn : 0 < Real.sqrt (n i) := Real.sqrt_pos.mpr (by exact_mod_cast hi)
  let A := ⌊(n i : ℝ)*a⌋₊
  let B := ⌊(n i : ℝ)*b⌋₊
  let k := min (n i) (lastIndex B)
  have hlt' : min (n i) (lastIndex A) < k := by exact_mod_cast (div_lt_div_iff_of_pos_right hrtn).mp hlt
  have hk : lastIndex A < k := by dsimp [k] at *; omega
  have hka : A < rosen k := by by_contra! hh; have := (le_last_iff _ _).mpr hh; omega
  have hkb : rosen k ≤ B := (le_last_iff _ _).mp (min_le_right _ _)
  have hA : 1 ≤ A := Nat.le_floor (by exact_mod_cast hlarge)
  have h1 : 1 ≤ lastIndex A := (le_last_iff _ _).mpr (rosen_one ▸ hA)
  have hex : k = (k-2)+2 := by omega
  have hcount := solutionCount_lt A (k-2) (by rwa [← hex])
  rw [← hex] at hcount
  apply (div_le_iff₀ (by exact_mod_cast hi : (0 : ℝ)<n i)).mpr
  rw [mul_comm (b : ℝ)]
  exact (show (solutionCount A : ℝ) ≤ B by exact_mod_cast hcount.le.trans hkb).trans
    (Nat.floor_le (by positivity))

theorem support_upper {ι : Type*} {l : Filter ι} [l.NeBot] {n : ι → ℕ}
    (hn : Tendsto n l atTop) (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ] (h0 : μ {0}=0)
    (hb : ∀ x y : ℝ≥0, x ≤ y → μ.real (Ioc x y) ≤ 16*Real.sqrt ((y : ℝ)-x))
    (hf : ∀ x, Tendsto (fun i => (empirical (n i)).real (Iic x)) l (𝓝 (μ.real (Iic x))))
    (ht : ∀ x : ℝ≥0, Tendsto (fun i => (solutionCount ⌊(n i : ℝ)*x⌋₊ : ℝ)/n i) l
      (𝓝 ((μ.prod μ).real (triangle x)/2)))
    (x : ℝ≥0) (hx : x ∈ μ.support) : (μ.prod μ).real (triangle x)/2 ≤ (x : ℝ) := by
  by_cases hz : x = 0
  · subst x
    have htr : triangle 0 = ({0} : Set ℝ≥0) ×ˢ {0} := by ext ⟨a,b⟩; simp [triangle]
    rw [measureReal_def,htr,Measure.prod_prod,h0]; simp
  have hx' : 0 < x := lt_of_le_of_ne bot_le (Ne.symm hz)
  have hsmall {a : ℝ≥0} (ha : 0 < a) (hax : a < x) :
      (μ.prod μ).real (triangle a)/2 ≤ (x : ℝ) := by
    apply ge_of_tendsto (NNReal.continuous_coe.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] x ≤ 𝓝 x))
    filter_upwards [self_mem_nhdsWithin] with b hb'
    exact window_upper hn μ hf ht ha hax hb' hx
  let _ : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hx'⟩
  have herr : Tendsto (fun a : ℝ≥0 => 16*Real.sqrt ((x : ℝ)-a)*μ.real (Iic x)) (𝓝[<] x) (𝓝 0) := by
    have hlim : Continuous (fun a : ℝ≥0 => 16*Real.sqrt ((x : ℝ)-a)*μ.real (Iic x)) := by fun_prop
    simpa [ContinuousWithinAt] using (hlim.continuousAt (x := x)).continuousWithinAt (s := Iio x)
  apply (show (μ.prod μ).real (triangle x) ≤ 2*(x : ℝ) → _ by intro hh; linarith)
  apply ge_of_tendsto (by simpa only [add_zero] using (tendsto_const_nhds (x := 2*(x : ℝ))).add herr)
  filter_upwards [Ioo_mem_nhdsLT hx'] with a ha
  linarith [triangle_inc μ h0 hb ha.2.le,hsmall ha.1 ha.2]

end RosenScaling

open Erdos954 RosenScaling Filter MeasureTheory Set
open scoped NNReal Topology

theorem OMA.solution : OMA.R_Erdos954_erdos_954_variants_upper_R3.H2 := by
  intro n hn
  let N (i : ℕ) := max 1 (n i)
  have he : N =ᶠ[atTop] n := (hn.eventually_ge_atTop 1).mono fun i hi => max_eq_right hi
  have hN := hn.congr' he.symm
  have hp (i : ℕ) : 0 < N i := le_max_left 1 (n i)
  obtain ⟨U,μ,j,hU,hj,hfin,hz,hbound,hu,ht,hjlim⟩ := empirical_limit N hN hp
  let _ := hfin
  have hnU := hN.mono_left hU
  have hc (t : ℝ≥0) := count_tendsto hnU t _ (ht t)
  have hlow (t : ℝ≥0) : (t : ℝ) ≤ (μ.prod μ).real (triangle t)/2 := by
    apply le_of_tendsto_of_tendsto' (floor_tendsto hnU t) (hc t)
    intro i
    exact div_le_div_of_nonneg_right (by exact_mod_cast count_lower ⌊(N i : ℝ)*t⌋₊) (by positivity)
  have hpoint (t : ℝ≥0) := (hu t).tendsto_at (show t ∈ Icc 0 t from ⟨bot_le,le_rfl⟩)
  refine ⟨j,μ,hj.tendsto_atTop,hfin,hz,hbound,hlow,fun x hx => le_antisymm
    (support_upper hnU μ hz hbound hpoint hc x hx) (hlow x),?_⟩
  have hlast := count_tendsto (hN.comp hj.tendsto_atTop) 1 _ hjlim
  simp only [Function.comp_apply,NNReal.coe_one,mul_one,Nat.floor_natCast] at hlast
  apply hlast.congr'
  filter_upwards [hj.tendsto_atTop.eventually he] with k hk
  rw [hk]
