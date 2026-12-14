import OMAStatements.S_wp_sphere_packing

/-!
# Sphere packing via finite clusters and the space they exclude

-- Credit: @Ethant35

For a finite packing F, the union of the open balls of radius 2 is precisely
the region in which no new center can be inserted. We ask for a lower bound
on its volume, with the lattice covolume as the cost per center. It suffices
to consider clusters connected by edges of length strictly less than 4.
Disconnected clusters have additive costs, and one ball already pays for
small clusters. No periodicity, discretization or limiting argument appears
in the four remaining questions.

Only finitely many centers affect the covered fraction in a ball of radius R.
Their excluded region lies in the ball of radius R + 3, so the finite bound
gives an upper density estimate with a factor ((R + 3) / R) ^ n. Taking the
limsup removes this factor. The lattice lower bounds are from reduction R1,
with the original declarations credited below.
-/

namespace OMA.R_wp_sphere_packing_R3

open OMA.S_wp_sphere_packing MeasureTheory

/-- Excluded volume of a connected cluster of at least 10 unit balls in dimension 4. -/
def H1 : Prop :=
  ∀ F : Finset (EuclideanSpace ℝ (Fin 4)), IsSpherePacking 4 (↑F : Set _) →
    9 < F.card →
    (∀ A : Finset (EuclideanSpace ℝ (Fin 4)), A ⊂ F → A.Nonempty →
      ∃ x ∈ A, ∃ y ∈ F, y ∉ A ∧ dist x y < 4) →
    (F.card : ℝ) * 8 ≤ (volume (⋃ x ∈ F, Metric.ball x 2)).toReal

/-- Excluded volume of a connected cluster of at least 15 unit balls in dimension 5. -/
def H2 : Prop :=
  ∀ F : Finset (EuclideanSpace ℝ (Fin 5)), IsSpherePacking 5 (↑F : Set _) →
    14 < F.card →
    (∀ A : Finset (EuclideanSpace ℝ (Fin 5)), A ⊂ F → A.Nonempty →
      ∃ x ∈ A, ∃ y ∈ F, y ∉ A ∧ dist x y < 4) →
    (F.card : ℝ) * (8 * Real.sqrt 2) ≤ (volume (⋃ x ∈ F, Metric.ball x 2)).toReal

/-- Excluded volume of a connected cluster of at least 24 unit balls in dimension 6. -/
def H3 : Prop :=
  ∀ F : Finset (EuclideanSpace ℝ (Fin 6)), IsSpherePacking 6 (↑F : Set _) →
    23 < F.card →
    (∀ A : Finset (EuclideanSpace ℝ (Fin 6)), A ⊂ F → A.Nonempty →
      ∃ x ∈ A, ∃ y ∈ F, y ∉ A ∧ dist x y < 4) →
    (F.card : ℝ) * (8 * Real.sqrt 3) ≤ (volume (⋃ x ∈ F, Metric.ball x 2)).toReal

/-- Excluded volume of a connected cluster of at least 38 unit balls in dimension 7. -/
def H4 : Prop :=
  ∀ F : Finset (EuclideanSpace ℝ (Fin 7)), IsSpherePacking 7 (↑F : Set _) →
    37 < F.card →
    (∀ A : Finset (EuclideanSpace ℝ (Fin 7)), A ⊂ F → A.Nonempty →
      ∃ x ∈ A, ∃ y ∈ F, y ∉ A ∧ dist x y < 4) →
    (F.card : ℝ) * 16 ≤ (volume (⋃ x ∈ F, Metric.ball x 2)).toReal

lemma excluded_finite {n : ℕ} (F : Finset (EuclideanSpace ℝ (Fin n))) :
    volume (⋃ x ∈ F, Metric.ball x 2) ≠ ⊤ :=
  (measure_biUnion_lt_top (μ := volume) (s := (↑F : Set (EuclideanSpace ℝ (Fin n))))
    (f := fun x => Metric.ball x 2) F.finite_toSet (fun _ _ => measure_ball_lt_top)).ne

/-- A cut without short edges separates the two excluded regions. -/
lemma clusters {n k : ℕ} {c : ℝ} (hc : 0 < c)
    (small : (k : ℝ) * c ≤ (2 : ℝ) ^ n *
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal)
    (big : ∀ F : Finset (EuclideanSpace ℝ (Fin n)), IsSpherePacking n (↑F : Set _) →
      k < F.card →
      (∀ A : Finset (EuclideanSpace ℝ (Fin n)), A ⊂ F → A.Nonempty →
        ∃ x ∈ A, ∃ y ∈ F, y ∉ A ∧ dist x y < 4) →
      (F.card : ℝ) * c ≤ (volume (⋃ x ∈ F, Metric.ball x 2)).toReal)
    (F : Finset (EuclideanSpace ℝ (Fin n))) (hp : IsSpherePacking n (↑F : Set _)) :
    (F.card : ℝ) * c ≤ (volume (⋃ x ∈ F, Metric.ball x 2)).toReal := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hsize : F.card ≤ k
    · rcases F.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      have hsub : Metric.ball x 2 ⊆ ⋃ y ∈ F, Metric.ball y 2 :=
        fun _ hz => Set.mem_iUnion₂.mpr ⟨x, hx, hz⟩
      calc
        _ ≤ (k : ℝ) * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) hc.le
        _ ≤ _ := small
        _ = (volume (Metric.ball x 2)).toReal := by
          rw [Measure.addHaar_ball_of_pos volume x (by norm_num : (0 : ℝ) < 2),
            finrank_euclideanSpace_fin, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (by positivity)]
        _ ≤ _ := ENNReal.toReal_mono (excluded_finite F) (measure_mono hsub)
    have inner (A : Finset (EuclideanSpace ℝ (Fin n))) (ha : A ⊂ F) :
        (A.card : ℝ) * c ≤ (volume (⋃ x ∈ A, Metric.ball x 2)).toReal :=
      ih A ha (fun x hx y hy => hp x (ha.1 hx) y (ha.1 hy))
    by_cases conn : ∀ A : Finset (EuclideanSpace ℝ (Fin n)), A ⊂ F → A.Nonempty →
        ∃ x ∈ A, ∃ y ∈ F, y ∉ A ∧ dist x y < 4
    · exact big F hp (lt_of_not_ge hsize) conn
    push Not at conn
    obtain ⟨A, ha, hne, hfar⟩ := conn
    have hd : Disjoint (⋃ y ∈ F \ A, Metric.ball y 2) (⋃ x ∈ A, Metric.ball x 2) := by
      apply Set.disjoint_left.mpr
      intro z hy hx
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_sdiff, Metric.mem_ball] at hy hx
      obtain ⟨y, ⟨hy, hya⟩, hzy⟩ := hy
      obtain ⟨x, hx, hzx⟩ := hx
      rw [dist_comm z x] at hzx
      linarith [hfar x hx y hy hya, dist_triangle x z y]
    have heq : (⋃ y ∈ F \ A, Metric.ball y 2) ∪ (⋃ x ∈ A, Metric.ball x 2) =
        ⋃ x ∈ F, Metric.ball x 2 := by
      ext z
      simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_sdiff, exists_prop]
      constructor
      · rintro (⟨y, ⟨hy, _⟩, hzy⟩ | ⟨y, hy, hzy⟩)
        · exact ⟨y, hy, hzy⟩
        · exact ⟨y, ha.1 hy, hzy⟩
      · rintro ⟨y, hy, hzy⟩
        by_cases hya : y ∈ A
        · exact Or.inr ⟨y, hya, hzy⟩
        · exact Or.inl ⟨y, ⟨hy, hya⟩, hzy⟩
    rw [← heq, ← Finset.card_sdiff_add_card_eq_card ha.1, Nat.cast_add, add_mul]
    have hm : MeasurableSet (⋃ x ∈ A, Metric.ball x 2) :=
      (isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball).measurableSet
    rw [measure_union hd hm, ENNReal.toReal_add (excluded_finite _) (excluded_finite _)]
    exact add_le_add (inner _ (Finset.sdiff_ssubset ha.1 hne)) (inner A ha)

/-- A finite internal net at the separation scale has to contain every center. -/
lemma local_finite {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hp : IsSpherePacking n C) (R : ℝ) :
    (C ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).Finite := by
  have htb : TotallyBounded (C ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).totallyBounded.subset
      (Set.inter_subset_right.trans Metric.ball_subset_closedBall)
  obtain ⟨t, hsub, hfin, hcov⟩ := Metric.finite_approx_of_totallyBounded htb 2 (by norm_num)
  refine hfin.subset fun x hx => ?_
  have h := hcov hx
  simp only [Set.mem_iUnion, exists_prop, Metric.mem_ball] at h
  obtain ⟨y, hy, hxy⟩ := h
  have : x = y := by
    by_contra hne
    exact hxy.not_ge (hp x hx.1 y (hsub hy).1 hne)
  exact this.symm ▸ hy

/-- Centers of the balls meeting the observation window lie within R + 1.
Their entire excluded region therefore fits within R + 3. -/
lemma window {n : ℕ} {c : ℝ} (hc : 0 < c)
    (bound : ∀ F : Finset (EuclideanSpace ℝ (Fin n)), IsSpherePacking n (↑F : Set _) →
      (F.card : ℝ) * c ≤ (volume (⋃ x ∈ F, Metric.ball x 2)).toReal)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hp : IsSpherePacking n C) (R : ℝ) :
    (volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal * c ≤
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R + 3))).toReal *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
  classical
  let F := (local_finite hp (R + 1)).toFinset
  have mem (x) : x ∈ F ↔ x ∈ C ∧ dist x 0 < R + 1 :=
    (local_finite hp (R + 1)).mem_toFinset
  have sub : (⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ⊆
      ⋃ x ∈ F, Metric.ball x 1 := by
    rintro z ⟨hz, hzR⟩
    simp only [Set.mem_iUnion, exists_prop, Metric.mem_ball] at hz hzR ⊢
    obtain ⟨x, hx, hzx⟩ := hz
    refine ⟨x, (mem x).2 ⟨hx, ?_⟩, hzx⟩
    linarith [dist_triangle x z 0, dist_comm x z]
  have outer : (⋃ x ∈ F, Metric.ball x 2) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R + 3) := by
    intro z hz
    simp only [Set.mem_iUnion, exists_prop, Metric.mem_ball] at hz ⊢
    obtain ⟨x, hx, hzx⟩ := hz
    linarith [dist_triangle z x 0, ((mem x).mp hx).2]
  have vol := (measure_mono (μ := volume) sub).trans
    (measure_biUnion_finset_le F (fun x => Metric.ball x 1))
  simp only [Measure.addHaar_ball_center, Finset.sum_const, nsmul_eq_mul] at vol
  have atMost := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne) vol
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at atMost
  have enough := (bound F (fun x hx y hy =>
    hp x ((mem x).mp hx).1 y ((mem y).mp hy).1)).trans
      (ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono outer))
  apply (mul_le_mul_of_nonneg_right atMost hc.le).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right enough ENNReal.toReal_nonneg

lemma density_from_excluded {n : ℕ} {c : ℝ} (hc : 0 < c)
    (bound : ∀ F : Finset (EuclideanSpace ℝ (Fin n)), IsSpherePacking n (↑F : Set _) →
      (F.card : ℝ) * c ≤ (volume (⋃ x ∈ F, Metric.ball x 2)).toReal)
    (C : Set (EuclideanSpace ℝ (Fin n))) (hp : IsSpherePacking n C) :
    upperDensity n C ≤ (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal / c := by
  let V := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hV : 0 < V :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have ratio : Filter.Tendsto (fun R : ℝ => (R + 3) / R) Filter.atTop (nhds 1) := by
    have h : Filter.Tendsto (fun R : ℝ => 1 + 3 / R) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with R hR
    rw [add_div, div_self hR.ne']
  have lim : Filter.Tendsto (fun R : ℝ => V / c * ((R + 3) / R) ^ n) Filter.atTop (nhds (V / c)) := by
    simpa using (ratio.pow n).const_mul (V / c)
  have scale (r : ℝ) (hr : 0 < r) :
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)).toReal = r ^ n * V := by
    rw [Measure.addHaar_ball_of_pos volume 0 hr, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  unfold upperDensity
  change _ ≤ V / c
  rw [← lim.limsup_eq]
  refine Filter.limsup_le_limsup ?_ ?_ lim.isBoundedUnder_le
  · filter_upwards [Filter.eventually_gt_atTop 0] with R hR
    have hw := window hc bound hp R
    rw [scale (R + 3) (by positivity)] at hw
    change _ / _ ≤ V / c * ((R + 3) / R) ^ n
    rw [scale R hR, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    convert mul_le_mul_of_nonneg_right hw (pow_nonneg hR.le n) using 1
    · ring
    · dsimp [V]
      ring
  · apply Filter.IsBoundedUnder.isCoboundedUnder_le
    exact Filter.isBoundedUnder_of ⟨0, fun _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg⟩

/-! ### Lower bounds from the lattice constructions of @ellisjr (R1) -/

/-! ### Lattice packings have density at least `vol(B₁) / covolume` -/

/-- A lattice whose nonzero vectors have norm at least `2` is a packing of unit balls. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/wp-sphere-packing.R1.lean#L93-L98 (via LTS Wiki)
lemma isSpherePacking_span {n : ℕ} (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hmin : ∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → 2 ≤ ‖x‖) :
    IsSpherePacking n (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin n))) := by
  intro x hx y hy hxy
  rw [dist_eq_norm]
  exact hmin (x - y) (Submodule.sub_mem _ hx hy) (sub_ne_zero.mpr hxy)

/-- Lattice point count at a fixed radius `R`, in measure form: with `N` the number of lattice
points of norm at most `R - 1`, one has `vol B(0, R - 1 - δ) ≤ N * covol` and
`N * vol B₁ ≤ vol ((⋃ balls) ∩ B(0, R))`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/wp-sphere-packing.R1.lean#L103-L179 (via LTS Wiki)
lemma key_estimate {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι] (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E)
    (hmin : ∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → 2 ≤ ‖x‖) (R : ℝ) :
    μ (Metric.ball (0 : E) (R - 1 - ∑ i, ‖b i‖)) * μ (Metric.ball (0 : E) 1) ≤
      μ ((⋃ x ∈ (Submodule.span ℤ (Set.range b) : Set E), Metric.ball x 1) ∩ Metric.ball 0 R) *
        μ (ZSpan.fundamentalDomain b) := by
  classical
  have hfin : (Metric.closedBall (0 : E) (R - 1) ∩
      (Submodule.span ℤ (Set.range b) : Set E)).Finite :=
    ZSpan.setFinite_inter b Metric.isBounded_closedBall
  have hTmem : ∀ x, x ∈ hfin.toFinset ↔ ‖x‖ ≤ R - 1 ∧ x ∈ Submodule.span ℤ (Set.range b) := by
    intro x
    simp
  have h1 : (hfin.toFinset.card : ENNReal) * μ (Metric.ball (0 : E) 1) ≤
      μ ((⋃ x ∈ (Submodule.span ℤ (Set.range b) : Set E), Metric.ball x 1) ∩ Metric.ball 0 R) := by
    have hdisj : (hfin.toFinset : Set E).PairwiseDisjoint (fun x => Metric.ball x (1 : ℝ)) := by
      intro x hx y hy hxy
      apply Metric.ball_disjoint_ball
      rw [dist_eq_norm]
      have := hmin (x - y) (Submodule.sub_mem _ ((hTmem x).1 hx).2 ((hTmem y).1 hy).2)
        (sub_ne_zero.mpr hxy)
      linarith
    have hsum : μ (⋃ x ∈ hfin.toFinset, Metric.ball x 1) =
        ∑ x ∈ hfin.toFinset, μ (Metric.ball x 1) :=
      measure_biUnion_finset hdisj (fun x _ => measurableSet_ball)
    have hsub : (⋃ x ∈ hfin.toFinset, Metric.ball x 1) ⊆
        (⋃ x ∈ (Submodule.span ℤ (Set.range b) : Set E), Metric.ball x 1) ∩ Metric.ball 0 R := by
      intro y hy
      simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hy
      obtain ⟨x, hx, hxy⟩ := hy
      obtain ⟨hx1, hx2⟩ := (hTmem x).1 hx
      refine ⟨?_, ?_⟩
      · simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop]
        exact ⟨x, hx2, hxy⟩
      · rw [Metric.mem_ball, dist_zero_right]
        have : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
        rw [dist_eq_norm] at hxy
        linarith
    calc (hfin.toFinset.card : ENNReal) * μ (Metric.ball (0 : E) 1)
        = ∑ x ∈ hfin.toFinset, μ (Metric.ball x 1) := by
          simp [Measure.addHaar_ball_center]
      _ = μ (⋃ x ∈ hfin.toFinset, Metric.ball x 1) := hsum.symm
      _ ≤ _ := measure_mono hsub
  have h2 : μ (Metric.ball (0 : E) (R - 1 - ∑ i, ‖b i‖)) ≤
      (hfin.toFinset.card : ENNReal) * μ (ZSpan.fundamentalDomain b) := by
    have hsub : Metric.ball (0 : E) (R - 1 - ∑ i, ‖b i‖) ⊆
        ⋃ x ∈ hfin.toFinset, (fun y => -x + y) ⁻¹' (ZSpan.fundamentalDomain b) := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      simp only [Set.mem_iUnion, Set.mem_preimage, exists_prop]
      refine ⟨(ZSpan.floor b y : E), ?_, ?_⟩
      · rw [hTmem]
        refine ⟨?_, (ZSpan.floor b y).2⟩
        have hf : ‖ZSpan.fract b y‖ ≤ ∑ i, ‖b i‖ := ZSpan.norm_fract_le b y
        have h3 : (ZSpan.floor b y : E) = y - ZSpan.fract b y := by
          rw [ZSpan.fract_apply]; abel
        rw [h3]
        have := norm_sub_le y (ZSpan.fract b y)
        linarith
      · have h3 : -(ZSpan.floor b y : E) + y = ZSpan.fract b y := by
          rw [ZSpan.fract_apply]; abel
        rw [h3]
        exact ZSpan.fract_mem_fundamentalDomain b y
    calc μ (Metric.ball (0 : E) (R - 1 - ∑ i, ‖b i‖))
        ≤ μ (⋃ x ∈ hfin.toFinset, (fun y => -x + y) ⁻¹' (ZSpan.fundamentalDomain b)) :=
          measure_mono hsub
      _ ≤ ∑ x ∈ hfin.toFinset, μ ((fun y => -x + y) ⁻¹' (ZSpan.fundamentalDomain b)) :=
          measure_biUnion_finset_le _ _
      _ = (hfin.toFinset.card : ENNReal) * μ (ZSpan.fundamentalDomain b) := by
          simp [measure_preimage_add]
  calc μ (Metric.ball (0 : E) (R - 1 - ∑ i, ‖b i‖)) * μ (Metric.ball (0 : E) 1)
      ≤ (hfin.toFinset.card : ENNReal) * μ (ZSpan.fundamentalDomain b) *
          μ (Metric.ball (0 : E) 1) := by gcongr
    _ = (hfin.toFinset.card : ENNReal) * μ (Metric.ball (0 : E) 1) *
          μ (ZSpan.fundamentalDomain b) := by ring
    _ ≤ _ := by gcongr

/-- The upper density of a lattice packing of unit balls is at least `vol B₁ / covol`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/wp-sphere-packing.R1.lean#L182-L239 (via LTS Wiki)
lemma density_ge {n : ℕ} (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hmin : ∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → 2 ≤ ‖x‖) :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal /
      (volume (ZSpan.fundamentalDomain b)).toReal ≤
      upperDensity n (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin n))) := by
  have hVpos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hcpos : 0 < (volume (ZSpan.fundamentalDomain b)).toReal :=
    ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero b)
      (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  have hδ0 : 0 ≤ ∑ i, ‖b i‖ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  generalize hV : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal = V at *
  generalize hc : (volume (ZSpan.fundamentalDomain b)).toReal = c at *
  generalize hδ : ∑ i, ‖b i‖ = δ at *
  have hlim : Filter.Tendsto (fun R : ℝ => V / c * ((R - 1 - δ) / R) ^ n) Filter.atTop
      (nhds (V / c)) := by
    have h1 : Filter.Tendsto (fun R : ℝ => (R - 1 - δ) / R) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun R : ℝ => 1 - (1 + δ) / R) Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Filter.tendsto_id)
      rw [sub_zero] at h0
      refine h0.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with R hR
      field_simp
      ring
    have := (h1.pow n).const_mul (V / c)
    simpa using this
  unfold upperDensity
  rw [← hlim.limsup_eq]
  refine Filter.limsup_le_limsup ?_ hlim.isBoundedUnder_ge.isCoboundedUnder_le ?_
  · filter_upwards [Filter.eventually_gt_atTop (1 + δ)] with R hR
    have hR0 : 0 < R := by linarith
    have hr0 : 0 < R - 1 - δ := by linarith
    have key := key_estimate volume b hmin R
    rw [hδ] at key
    have hballR : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) =
        ENNReal.ofReal (R ^ n) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      rw [Measure.addHaar_ball_of_pos volume 0 hR0, finrank_euclideanSpace_fin]
    have hballr : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R - 1 - δ)) =
        ENNReal.ofReal ((R - 1 - δ) ^ n) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      rw [Measure.addHaar_ball_of_pos volume 0 hr0, finrank_euclideanSpace_fin]
    have hfin : volume ((⋃ x ∈ (Submodule.span ℤ (Set.range b) :
        Set (EuclideanSpace ℝ (Fin n))), Metric.ball x 1) ∩ Metric.ball 0 R) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
    have key' := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin
      (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne) key
    rw [hballr, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr0.le n), hV, hc] at key'
    show V / c * ((R - 1 - δ) / R) ^ n ≤ _ / _
    rw [hballR, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR0.le n), hV]
    rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    calc V * (R - 1 - δ) ^ n * (R ^ n * V) = ((R - 1 - δ) ^ n * V * V) * R ^ n := by ring
      _ ≤ _ * R ^ n := mul_le_mul_of_nonneg_right key' (pow_nonneg hR0.le n)
      _ = _ := by ring
  · refine Filter.isBoundedUnder_of ⟨1, fun R => ?_⟩
    apply div_le_one_of_le₀
    · exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)
    · exact ENNReal.toReal_nonneg

/-! ### Even Gram matrices: minimal norm, bases and covolumes -/

/-- If the Gram matrix of the generators has entries in `2ℤ`, so do all inner products of
lattice vectors. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/wp-sphere-packing.R1.lean#L245-L274 (via LTS Wiki)
lemma inner_mem_two_int {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : ι → E)
    (hG : ∀ i j, ∃ m : ℤ, inner ℝ (b i) (b j) = 2 * (m : ℝ))
    {x y : E} (hx : x ∈ Submodule.span ℤ (Set.range b))
    (hy : y ∈ Submodule.span ℤ (Set.range b)) :
    ∃ m : ℤ, inner ℝ x y = 2 * (m : ℝ) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact hG i j
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨m, hm⟩ := hy
      obtain ⟨k, hk⟩ := hz
      exact ⟨m + k, by rw [inner_add_right, hm, hk]; push_cast; ring⟩
    | smul a y _ hy =>
      obtain ⟨m, hm⟩ := hy
      exact ⟨a * m, by
        rw [← Int.cast_smul_eq_zsmul ℝ a y, inner_smul_right, hm]; push_cast; ring⟩
  | zero => exact ⟨0, by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨k, hk⟩ := hz
    exact ⟨m + k, by rw [inner_add_left, hm, hk]; push_cast; ring⟩
  | smul a x _ hx =>
    obtain ⟨m, hm⟩ := hx
    exact ⟨a * m, by
      rw [← Int.cast_smul_eq_zsmul ℝ a x, real_inner_smul_left, hm]; push_cast; ring⟩

/-- If moreover the diagonal of the Gram matrix lies in `4ℤ`, every lattice vector has squared
norm in `4ℤ`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/wp-sphere-packing.R1.lean#L278-L299 (via LTS Wiki)
lemma norm_sq_mem_four_int {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : ι → E)
    (hG : ∀ i j, ∃ m : ℤ, inner ℝ (b i) (b j) = 2 * (m : ℝ))
    (hD : ∀ i, ∃ m : ℤ, inner ℝ (b i) (b i) = 4 * (m : ℝ))
    {x : E} (hx : x ∈ Submodule.span ℤ (Set.range b)) :
    ∃ m : ℤ, ‖x‖ ^ 2 = 4 * (m : ℝ) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨m, hm⟩ := hD i
    exact ⟨m, by rw [← real_inner_self_eq_norm_sq, hm]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨m, hm⟩ := ihx
    obtain ⟨k, hk⟩ := ihy
    obtain ⟨l, hl⟩ := inner_mem_two_int b hG hx hy
    exact ⟨m + l + k, by rw [norm_add_sq_real, hm, hk, hl]; push_cast; ring⟩
  | smul a x hx ihx =>
    obtain ⟨m, hm⟩ := ihx
    exact ⟨a ^ 2 * m, by
      rw [← Int.cast_smul_eq_zsmul ℝ a x, norm_smul, mul_pow, hm, Real.norm_eq_abs, sq_abs]
      push_cast; ring⟩

/-- Under the same assumptions, nonzero lattice vectors have norm at least `2`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/wp-sphere-packing.R1.lean#L302-L313 (via LTS Wiki)
lemma two_le_norm {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : ι → E)
    (hG : ∀ i j, ∃ m : ℤ, inner ℝ (b i) (b j) = 2 * (m : ℝ))
    (hD : ∀ i, ∃ m : ℤ, inner ℝ (b i) (b i) = 4 * (m : ℝ))
    {x : E} (hx : x ∈ Submodule.span ℤ (Set.range b)) (hx0 : x ≠ 0) : 2 ≤ ‖x‖ := by
  obtain ⟨m, hm⟩ := norm_sq_mem_four_int b hG hD hx
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hm0 : (0 : ℝ) < m := by nlinarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by exact_mod_cast hm0 : (0 : ℤ) < m)
  by_contra h
  push Not at h
  nlinarith

/-- The rows of a real matrix with nonzero determinant form a basis of Euclidean space whose
fundamental domain has volume `|det|`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/wp-sphere-packing.R1.lean#L317-L337 (via LTS Wiki)
lemma exists_basis_of_det_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hdet : M.det ≠ 0) :
    ∃ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ i, b i = WithLp.toLp 2 (M i)) ∧
      volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal |M.det| := by
  have hli : LinearIndependent ℝ M.row :=
    Matrix.linearIndependent_rows_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det M).mpr hdet.isUnit)
  have hli' : LinearIndependent ℝ
      (fun i => (WithLp.toLp 2 (M i) : EuclideanSpace ℝ (Fin n))) :=
    hli.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' _ hli' (by simp), fun i => by simp, ?_⟩
  rw [ZSpan.measure_fundamentalDomain _ volume (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  have h1 : volume (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) = 1 := by
    rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume)]
    simpa using (EuclideanSpace.basisFun (Fin n) ℝ).volume_parallelepiped
  rw [h1, mul_one, Module.Basis.det_apply]
  congr 2
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  simp [Module.Basis.toMatrix_apply]

/-- A generator matrix `M` with `M * Mᵀ = 2 • N`, `N` integral with even diagonal, gives a packing
of unit balls of upper density at least `vol B₁ / |det M|`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/wp-sphere-packing.R1.lean#L341-L359 (via LTS Wiki)
lemma exists_packing {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin n) (Fin n) ℤ)
    (hdet : M.det ≠ 0)
    (hG : ∀ i j, ∑ k, M i k * M j k = 2 * (N i j : ℝ))
    (hD : ∀ i, (2 : ℤ) ∣ N i i) :
    ∃ C : Set (EuclideanSpace ℝ (Fin n)), IsSpherePacking n C ∧
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal / |M.det| ≤
        upperDensity n C := by
  obtain ⟨b, hb, hvol⟩ := exists_basis_of_det_ne_zero M hdet
  have hinner : ∀ i j, inner ℝ (b i) (b j) = 2 * (N i j : ℝ) := by
    intro i j
    rw [hb, hb, EuclideanSpace.inner_toLp_toLp, ← hG i j]
    simp [dotProduct, mul_comm]
  have hmin : ∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → 2 ≤ ‖x‖ := fun x hx hx0 =>
    two_le_norm b (fun i j => ⟨N i j, hinner i j⟩) (fun i => by
      obtain ⟨m, hm⟩ := hD i
      exact ⟨m, by rw [hinner, hm]; push_cast; ring⟩) hx hx0
  refine ⟨_, isSpherePacking_span b hmin, ?_⟩
  have := density_ge b hmin
  rwa [hvol, ENNReal.toReal_ofReal (abs_nonneg _)] at this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/wp-sphere-packing.R1.lean#L361-L365 (via LTS Wiki)
lemma vol_ball4 :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)).toReal = Real.pi ^ 2 / 2 := by
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp)]
  simp [Nat.factorial]
  positivity

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/wp-sphere-packing.R1.lean#L367-L372 (via LTS Wiki)
lemma vol_ball5 :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) 1)).toReal = 8 * Real.pi ^ 2 / 15 := by
  rw [InnerProductSpace.volume_ball_of_dim_odd (k := 2) (by simp)]
  simp [Nat.doubleFactorial]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/wp-sphere-packing.R1.lean#L374-L378 (via LTS Wiki)
lemma vol_ball6 :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 1)).toReal = Real.pi ^ 3 / 6 := by
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 3) (by simp)]
  simp [Nat.factorial]
  positivity

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/wp-sphere-packing.R1.lean#L380-L386 (via LTS Wiki)
lemma vol_ball7 :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 7)) 1)).toReal =
      16 * Real.pi ^ 3 / 105 := by
  rw [InnerProductSpace.volume_ball_of_dim_odd (k := 3) (by simp)]
  simp [Nat.doubleFactorial]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

/-! ### The four lattices -/

/-- A matching upper bound for all packings and lower bound for one packing pin down the
supremum. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/wp-sphere-packing.R1.lean#L392-L402 (via LTS Wiki)
lemma density_eq {n : ℕ} {v : ℝ}
    (hub : ∀ C : Set (EuclideanSpace ℝ (Fin n)), IsSpherePacking n C → upperDensity n C ≤ v)
    (hlb : ∃ C : Set (EuclideanSpace ℝ (Fin n)), IsSpherePacking n C ∧ v ≤ upperDensity n C) :
    spherePackingDensity n = v := by
  obtain ⟨C, hC, hv⟩ := hlb
  unfold spherePackingDensity
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨C, hC, le_antisymm hv (hub C hC)⟩
  · rintro d ⟨C', hC', rfl⟩
    exact hub C' hC'

/-- Dimension 4: the lattice generated by `(1,1,1,1)`, `2e₂`, `2e₃`, `2e₄`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/wp-sphere-packing.R1.lean#L405-L432 (via LTS Wiki)
lemma packing4 : ∃ C : Set (EuclideanSpace ℝ (Fin 4)),
    IsSpherePacking 4 C ∧ Real.pi ^ 2 / 16 ≤ upperDensity 4 C := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 4) (Fin 4) ℝ,
      M = !![1, 1, 1, 1; 0, 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2] := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 4) (Fin 4) ℤ,
      N = !![2, 1, 1, 1; 1, 2, 0, 0; 1, 0, 2, 0; 1, 0, 0, 2] := ⟨_, rfl⟩
  have hdet : M.det = 8 := by
    have htri : M.IsUpperTriangular := by
      intro i j hij
      subst hM
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rw [Matrix.det_of_isUpperTriangular htri, hM]
    simp [Fin.prod_univ_succ]
    norm_num
  have hG : ∀ i j, ∑ k, M i k * M j k = 2 * (N i j : ℝ) := by
    intro i j
    subst hM hN
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ]
  have hD : ∀ i, (2 : ℤ) ∣ N i i := by
    intro i
    subst hN
    fin_cases i <;> simp
  obtain ⟨C, hC, h⟩ := exists_packing M N (by rw [hdet]; norm_num) hG hD
  refine ⟨C, hC, ?_⟩
  rw [hdet, vol_ball4] at h
  calc Real.pi ^ 2 / 16 = Real.pi ^ 2 / 2 / |(8 : ℝ)| := by
        rw [abs_of_pos (by norm_num)]; ring
    _ ≤ _ := h

/-- Dimension 5: the lattice `√2 D₅`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/wp-sphere-packing.R1.lean#L435-L468 (via LTS Wiki)
lemma packing5 : ∃ C : Set (EuclideanSpace ℝ (Fin 5)),
    IsSpherePacking 5 C ∧ Real.pi ^ 2 * Real.sqrt 2 / 30 ≤ upperDensity 5 C := by
  obtain ⟨s, hs, hs2⟩ : ∃ s : ℝ, s = Real.sqrt 2 ∧ s * s = 2 :=
    ⟨_, rfl, Real.mul_self_sqrt (by norm_num)⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 5) (Fin 5) ℝ,
      M = !![s, s, 0, 0, 0; 0, s, s, 0, 0; 0, 0, s, s, 0; 0, 0, 0, s, s;
        0, 0, 0, 0, 2 * s] := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 5) (Fin 5) ℤ,
      N = !![2, 1, 0, 0, 0; 1, 2, 1, 0, 0; 0, 1, 2, 1, 0; 0, 0, 1, 2, 2;
        0, 0, 0, 2, 4] := ⟨_, rfl⟩
  have hdet : M.det = 8 * s := by
    have htri : M.IsUpperTriangular := by
      intro i j hij
      subst hM
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rw [Matrix.det_of_isUpperTriangular htri, hM]
    simp [Fin.prod_univ_succ]
    linear_combination (2 * s * (s * s + 2)) * hs2
  have hG : ∀ i j, ∑ k, M i k * M j k = 2 * (N i j : ℝ) := by
    intro i j
    subst hM hN
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ] <;> linarith [hs2]
  have hD : ∀ i, (2 : ℤ) ∣ N i i := by
    intro i
    subst hN
    fin_cases i <;> simp
  obtain ⟨C, hC, h⟩ := exists_packing M N (by rw [hdet]; positivity) hG hD
  refine ⟨C, hC, ?_⟩
  rw [hdet, vol_ball5, abs_of_pos (by positivity)] at h
  calc Real.pi ^ 2 * Real.sqrt 2 / 30 = 8 * Real.pi ^ 2 / 15 / (8 * s) := by
        rw [← hs, eq_div_iff (by positivity)]
        linear_combination (4 / 15 * Real.pi ^ 2) * hs2
    _ ≤ _ := h

/-- Dimension 6: a copy of `√2 E₆`, generated by `√2 D₅` in the last five coordinates and the
vector `(√6/2, √2/2, √2/2, √2/2, √2/2, √2/2)`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/wp-sphere-packing.R1.lean#L472-L508 (via LTS Wiki)
lemma packing6 : ∃ C : Set (EuclideanSpace ℝ (Fin 6)),
    IsSpherePacking 6 C ∧ Real.pi ^ 3 / (48 * Real.sqrt 3) ≤ upperDensity 6 C := by
  obtain ⟨s, hs0, hs2⟩ : ∃ s : ℝ, 0 < s ∧ s * s = 2 :=
    ⟨Real.sqrt 2, by positivity, Real.mul_self_sqrt (by norm_num)⟩
  obtain ⟨t, ht, ht2⟩ : ∃ t : ℝ, t = Real.sqrt 3 ∧ t * t = 3 :=
    ⟨_, rfl, Real.mul_self_sqrt (by norm_num)⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have hst : s * s * (t * t) = 6 := by rw [hs2, ht2]; norm_num
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 6) (Fin 6) ℝ,
      M = !![s * t / 2, s / 2, s / 2, s / 2, s / 2, s / 2;
        0, s, s, 0, 0, 0; 0, 0, s, s, 0, 0; 0, 0, 0, s, s, 0; 0, 0, 0, 0, s, s;
        0, 0, 0, 0, 0, 2 * s] := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 6) (Fin 6) ℤ,
      N = !![2, 1, 1, 1, 1, 1; 1, 2, 1, 0, 0, 0; 1, 1, 2, 1, 0, 0; 1, 0, 1, 2, 1, 0;
        1, 0, 0, 1, 2, 2; 1, 0, 0, 0, 2, 4] := ⟨_, rfl⟩
  have hdet : M.det = 8 * t := by
    have htri : M.IsUpperTriangular := by
      intro i j hij
      subst hM
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rw [Matrix.det_of_isUpperTriangular htri, hM]
    simp [Fin.prod_univ_succ]
    linear_combination (t * (s ^ 4 + 2 * s ^ 2 + 4)) * hs2
  have hG : ∀ i j, ∑ k, M i k * M j k = 2 * (N i j : ℝ) := by
    intro i j
    subst hM hN
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ] <;> linarith [hs2, hst]
  have hD : ∀ i, (2 : ℤ) ∣ N i i := by
    intro i
    subst hN
    fin_cases i <;> simp
  obtain ⟨C, hC, h⟩ := exists_packing M N (by rw [hdet]; positivity) hG hD
  refine ⟨C, hC, ?_⟩
  rw [hdet, vol_ball6, abs_of_pos (by positivity)] at h
  calc Real.pi ^ 3 / (48 * Real.sqrt 3) = Real.pi ^ 3 / 6 / (8 * t) := by
        rw [← ht]; ring
    _ ≤ _ := h

/-- Dimension 7: Construction A of the `[7,3,4]` simplex code (a copy of `√2 E₇`). -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/wp-sphere-packing.R1.lean#L511-L542 (via LTS Wiki)
lemma packing7 : ∃ C : Set (EuclideanSpace ℝ (Fin 7)),
    IsSpherePacking 7 C ∧ Real.pi ^ 3 / 105 ≤ upperDensity 7 C := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 7) (Fin 7) ℝ,
      M = !![1, 0, 0, 1, 1, 0, 1; 0, 1, 0, 1, 0, 1, 1; 0, 0, 1, 0, 1, 1, 1;
        0, 0, 0, 2, 0, 0, 0; 0, 0, 0, 0, 2, 0, 0; 0, 0, 0, 0, 0, 2, 0;
        0, 0, 0, 0, 0, 0, 2] := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 7) (Fin 7) ℤ,
      N = !![2, 1, 1, 1, 1, 0, 1; 1, 2, 1, 1, 0, 1, 1; 1, 1, 2, 0, 1, 1, 1;
        1, 1, 0, 2, 0, 0, 0; 1, 0, 1, 0, 2, 0, 0; 0, 1, 1, 0, 0, 2, 0;
        1, 1, 1, 0, 0, 0, 2] := ⟨_, rfl⟩
  have hdet : M.det = 16 := by
    have htri : M.IsUpperTriangular := by
      intro i j hij
      subst hM
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rw [Matrix.det_of_isUpperTriangular htri, hM]
    simp [Fin.prod_univ_succ]
    norm_num
  have hG : ∀ i j, ∑ k, M i k * M j k = 2 * (N i j : ℝ) := by
    intro i j
    subst hM hN
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ]
  have hD : ∀ i, (2 : ℤ) ∣ N i i := by
    intro i
    subst hN
    fin_cases i <;> simp
  obtain ⟨C, hC, h⟩ := exists_packing M N (by rw [hdet]; norm_num) hG hD
  refine ⟨C, hC, ?_⟩
  rw [hdet, vol_ball7] at h
  calc Real.pi ^ 3 / 105 = 16 * Real.pi ^ 3 / 105 / |(16 : ℝ)| := by
        rw [abs_of_pos (by norm_num)]; ring
    _ ≤ _ := h

/-- A single exclusion ball covers the cost of up to 9, 14, 23 or 37 centers,
respectively. Beyond those sizes the only input is the connected case. -/
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_wp_sphere_packing.main := by
  intro h1 h2 h3 h4
  have p2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.14) Real.pi_gt_d2.le 2
  have p3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.14) Real.pi_gt_d2.le 3
  refine ⟨density_eq ?_ packing4, density_eq ?_ packing5,
    density_eq ?_ packing6, density_eq ?_ packing7⟩
  · intro C hp
    have b := clusters (n := 4) (k := 9) (c := 8) (by norm_num) (by
      rw [vol_ball4]
      norm_num
      linarith) h1
    apply (density_from_excluded (by norm_num) b C hp).trans_eq
    rw [vol_ball4]
    ring
  · intro C hp
    have b := clusters (n := 5) (k := 14) (c := 8 * Real.sqrt 2) (by positivity) (by
      rw [vol_ball5]
      have s : Real.sqrt 2 ≤ 3 / 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      linarith) h2
    apply (density_from_excluded (by positivity) b C hp).trans_eq
    rw [vol_ball5, div_eq_iff (by positivity)]
    linear_combination (-4 / 15 * Real.pi ^ 2) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  · intro C hp
    have b := clusters (n := 6) (k := 23) (c := 8 * Real.sqrt 3) (by positivity) (by
      rw [vol_ball6]
      have s : Real.sqrt 3 ≤ 7 / 4 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
      linarith) h3
    apply (density_from_excluded (by positivity) b C hp).trans_eq
    rw [vol_ball6]
    ring
  · intro C hp
    have b := clusters (n := 7) (k := 37) (c := 16) (by norm_num) (by
      rw [vol_ball7]
      norm_num
      linarith) h4
    apply (density_from_excluded (by norm_num) b C hp).trans_eq
    rw [vol_ball7]
    ring

end OMA.R_wp_sphere_packing_R3
