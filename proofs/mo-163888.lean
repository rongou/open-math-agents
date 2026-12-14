import OMAStatements.S_mo_163888

open Set MeasureTheory OMA.S_mo_163888
open scoped BigOperators ENNReal

private abbrev I := Set.Icc (0 : ℝ) 1

/-- Elimination at an entry of maximal norm gives uniformly bounded factors. -/
private theorem boundedFactors {X Y : Type*} [Fintype X] [Fintype Y] (n : ℕ)
    (f : Fin n → X → ℂ) (g : Fin n → Y → ℂ) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ x y, ‖∑ i, f i x * g i y‖ ≤ R) :
    ∃ a : Fin n → X → ℂ, ∃ b : Fin n → Y → ℂ,
      (∀ i x, ‖a i x‖ ≤ 1) ∧ (∀ i y, ‖b i y‖ ≤ 2 ^ n * R) ∧
      ∀ x y, (∑ i, a i x * b i y) = ∑ i, f i x * g i y := by
  classical
  induction n generalizing R with
  | zero =>
    exact ⟨f, g, fun i => i.elim0, fun i => i.elim0, fun _ _ => rfl⟩
  | succ n ih =>
    let M (x : X) (y : Y) : ℂ := ∑ i, f i x * g i y
    by_cases hz : ∀ x y, M x y = 0
    · refine ⟨fun _ _ => 0, fun _ _ => 0, by simp, ?_, ?_⟩
      · intro _ _
        simpa using mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (n + 1)) hR
      · intro x y
        simpa using (hz x y).symm
    push Not at hz
    obtain ⟨x, y, hxy⟩ := hz
    obtain ⟨⟨x₀, y₀⟩, _, hmax⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (X × Y))
        (fun p => ‖M p.1 p.2‖) ⟨(x, y), Finset.mem_univ _⟩
    have hmax' (x : X) (y : Y) : ‖M x y‖ ≤ ‖M x₀ y₀‖ :=
      hmax (x, y) (Finset.mem_univ _)
    have hp : M x₀ y₀ ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hxy).trans_le (hmax' x y))
    let A (x : X) : ℂ := M x y₀ / M x₀ y₀
    let B (y : Y) : ℂ := M x₀ y
    have hA (x : X) : ‖A x‖ ≤ 1 := by
      change ‖M x y₀ / M x₀ y₀‖ ≤ 1
      rw [norm_div, div_le_one (norm_pos_iff.mpr hp)]
      exact hmax' x y₀
    have hB (y : Y) : ‖B y‖ ≤ R := h x₀ y
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    have hgk : g k y₀ ≠ 0 := right_ne_zero_of_mul hk
    let f₁ (i : Fin (n + 1)) (x : X) := f i x - A x * f i x₀
    let g₁ (i : Fin (n + 1)) (y : Y) := g i y - (g k y / g k y₀) * g i y₀
    have hsum (x : X) (y : Y) :
        (∑ i, f₁ i x * g i y) = M x y - A x * B y := by
      simp only [f₁, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, M, B]
    have hzero (x : X) : (∑ i, f₁ i x * g i y₀) = 0 := by
      rw [hsum]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hp).symm
    let f₂ (i : Fin n) := f₁ (k.succAbove i)
    let g₂ (i : Fin n) := g₁ (k.succAbove i)
    have hres (x : X) (y : Y) :
        (∑ i, f₂ i x * g₂ i y) = M x y - A x * B y := by
      have hsum' : (∑ i, f₁ i x * g₁ i y) = M x y - A x * B y := by
        calc
          _ = (∑ i, f₁ i x * g i y) - (g k y / g k y₀) * (∑ i, f₁ i x * g i y₀) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i _
            dsimp [g₁]
            ring
          _ = _ := by rw [hzero, mul_zero, sub_zero, hsum]
      rw [Fin.sum_univ_succAbove _ k] at hsum'
      simpa [f₂, g₂, g₁, div_mul_cancel₀ _ hgk] using hsum'
    have hR' (x : X) (y : Y) : ‖∑ i, f₂ i x * g₂ i y‖ ≤ 2 * R := by
      rw [hres]
      calc
        ‖M x y - A x * B y‖ ≤ ‖M x y‖ + ‖A x * B y‖ := norm_sub_le _ _
        _ ≤ R + 1 * R :=
          add_le_add (h x y) (by rw [norm_mul]; exact mul_le_mul (hA x) (hB y) (norm_nonneg _) zero_le_one)
        _ = _ := by ring
    obtain ⟨a, b, ha, hb, hab⟩ := ih f₂ g₂ (2 * R) (by positivity) hR'
    refine ⟨Fin.cons A a, Fin.cons B b, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases hA (fun j => ha j) i
    · intro i
      refine Fin.cases (fun y => (hB y).trans ?_) (fun j y => (hb j y).trans_eq ?_) i
      · exact le_mul_of_one_le_left hR (one_le_pow₀ (by norm_num))
      · rw [pow_succ]
        ring
    · intro x y
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hab, hres, M]
      ring

private theorem measureSquare : μS = μI.prod μI := by
  rw [μS, Measure.volume_eq_prod, μI, Measure.prod_restrict]

/-- Every neighborhood of a point in the interval has positive restricted measure. -/
private theorem existsNearAE (x : I) {δ : ℝ} (hδ : 0 < δ) {P : ℝ → Prop}
    (hP : ∀ᵐ y ∂μI, P y) : ∃ y : I, dist (y : ℝ) (x : ℝ) < δ ∧ P y := by
  let a := max 0 ((x : ℝ) - δ)
  let b := min 1 ((x : ℝ) + δ)
  have hab : a < b := by
    refine lt_min (max_lt (by norm_num) ?_) (max_lt ?_ ?_)
    · linarith [x.2.2]
    · linarith [x.2.1]
    · linarith
  have hsub : Ioo a b ⊆ I := by
    intro y hy
    exact ⟨(le_max_left _ _).trans hy.1.le, hy.2.le.trans (min_le_left _ _)⟩
  have hpos : μI (Ioo a b) ≠ 0 := by
    rw [μI, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  obtain ⟨y, hy, hyP⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae hP)
  refine ⟨⟨y, hsub hy⟩, ?_, hyP⟩
  rw [Real.dist_eq, abs_lt]
  have hl := (le_max_right (0 : ℝ) ((x : ℝ) - δ)).trans_lt hy.1
  have hu := hy.2.trans_le (min_le_right (1 : ℝ) ((x : ℝ) + δ))
  exact ⟨by linarith, by linarith⟩

/-- A finite grid can be perturbed into an almost-everywhere error bound. -/
private theorem sampleFactors {n : ℕ} {F : ℝ × ℝ → ℂ}
    (hF : ContinuousOn F (I ×ˢ I)) {f g : Fin n → ℝ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (he : err F f g ≤ ENNReal.ofReal r) {ε : ℝ} (hε : 0 < ε) (X Y : Finset I) :
    ∃ a : Fin n → X → ℂ, ∃ b : Fin n → Y → ℂ, ∀ x y,
      ‖F ((x.1 : ℝ), (y.1 : ℝ)) - ∑ i, a i x * b i y‖ ≤ r + ε := by
  classical
  have hU := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hU ε hε
  let E (p : ℝ × ℝ) := F p - ∑ i, f i p.1 * g i p.2
  have hae : ∀ᵐ p ∂μS, ‖E p‖ ≤ r := by
    have hh := ae_le_eLpNormEssSup (f := E) (μ := μS)
    rw [← eLpNorm_exponent_top] at hh
    filter_upwards [hh] with p hp
    exact (ENNReal.ofReal_le_ofReal_iff hr).mp (by rw [ofReal_norm]; exact hp.trans he)
  have : SFinite μI := by unfold μI; infer_instance
  rw [measureSquare] at hae
  have hx (x : X) : ∃ t : I, dist (t : ℝ) (x.1 : ℝ) < δ ∧
      ∀ᵐ y ∂μI, ‖E (t, y)‖ ≤ r :=
    existsNearAE x.1 hδ (Measure.ae_ae_of_ae_prod hae)
  choose xs hsx hxs using hx
  have hy (y : Y) : ∃ t : I, dist (t : ℝ) (y.1 : ℝ) < δ ∧
      ∀ x : X, ‖E (xs x, t)‖ ≤ r :=
    existsNearAE y.1 hδ (ae_all_iff.mpr hxs)
  choose ys hsy hys using hy
  refine ⟨fun i x => f i (xs x), fun i y => g i (ys y), fun x y => ?_⟩
  have hd : dist ((xs x : ℝ), (ys y : ℝ)) ((x.1 : ℝ), (y.1 : ℝ)) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hsx x, hsy y⟩
  have hnear := hclose _ ⟨(xs x).2, (ys y).2⟩ _ ⟨x.1.2, y.1.2⟩ hd
  rw [dist_comm, dist_eq_norm] at hnear
  calc
    _ ≤ ‖F ((x.1 : ℝ), (y.1 : ℝ)) - F ((xs x : ℝ), (ys y : ℝ))‖ +
        ‖E (xs x, ys y)‖ := by
      simpa only [dist_eq_norm, E] using
        dist_triangle (F ((x.1 : ℝ), (y.1 : ℝ))) (F ((xs x : ℝ), (ys y : ℝ)))
          (∑ i, f i (xs x) * g i (ys y))
    _ ≤ r + ε := (add_le_add hnear.le (hys y x)).trans_eq (add_comm _ _)

/-- Uniformly bounded finite factorizations give a pointwise factorization by compactness. -/
private theorem compactFit {n : ℕ} (H : I × I → ℂ) {R d : ℝ} (hR : 0 ≤ R)
    (hgrid : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ X Y : Finset I,
      ∃ a : Fin n → X → ℂ, ∃ b : Fin n → Y → ℂ,
        (∀ i x, ‖a i x‖ ≤ 1) ∧ (∀ i y, ‖b i y‖ ≤ R) ∧
        ∀ x y, ‖H (x.1, y.1) - ∑ i, a i x * b i y‖ ≤ d + ε) :
    ∃ a b : I → Fin n → ℂ, (∀ x i, ‖a x i‖ ≤ 1) ∧ (∀ y i, ‖b y i‖ ≤ R) ∧
      ∀ x y, ‖H (x, y) - ∑ i, a x i * b y i‖ ≤ d := by
  classical
  let V := I → Fin n → ℂ
  let B (r : ℝ) : Set V := univ.pi (fun _ => univ.pi (fun _ => Metric.closedBall (0 : ℂ) r))
  have hB (r : ℝ) : IsCompact (B r) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  let tolerance (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let C (p : (I × I) × ℕ) : Set (V × V) :=
    {v | ‖H p.1 - ∑ i, v.1 p.1.1 i * v.2 p.1.2 i‖ ≤ d + tolerance p.2}
  have hC (p : (I × I) × ℕ) : IsClosed (C p) := by
    refine isClosed_le (Continuous.norm (continuous_const.sub ?_)) continuous_const
    refine continuous_finsetSum _ fun i _ => ?_
    have hfst : Continuous (fun v : V × V => v.1 p.1.1) :=
      (continuous_apply p.1.1).comp continuous_fst
    have hsnd : Continuous (fun v : V × V => v.2 p.1.2) :=
      (continuous_apply p.1.2).comp continuous_snd
    exact ((continuous_apply i).comp hfst).mul ((continuous_apply i).comp hsnd)
  have hfinite (s : Finset ((I × I) × ℕ)) :
      ((B 1 ×ˢ B R) ∩ ⋂ p ∈ s, C p).Nonempty := by
    let X := s.image (fun p => p.1.1)
    let Y := s.image (fun p => p.1.2)
    let k := s.sup Prod.snd
    have hpos : 0 < tolerance k := by dsimp [tolerance]; positivity
    have hle : tolerance k ≤ 1 := by
      dsimp [tolerance]
      exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg k))
    obtain ⟨a, b, ha, hb, h⟩ := hgrid (tolerance k) hpos hle X Y
    let A (x : I) (i : Fin n) : ℂ := if hx : x ∈ X then a i ⟨x, hx⟩ else 0
    let D (y : I) (i : Fin n) : ℂ := if hy : y ∈ Y then b i ⟨y, hy⟩ else 0
    have hA (x : I) (i : Fin n) : ‖A x i‖ ≤ 1 := by
      dsimp [A]
      split
      · exact ha _ _
      · simp
    have hD (y : I) (i : Fin n) : ‖D y i‖ ≤ R := by
      dsimp [D]
      split
      · exact hb _ _
      · simpa using hR
    refine ⟨(A, D), ?_, ?_⟩
    · simpa [B, mem_closedBall_zero_iff] using And.intro hA hD
    · refine mem_iInter₂.mpr fun p hp => ?_
      have hx : p.1.1 ∈ X := Finset.mem_image_of_mem _ hp
      have hy : p.1.2 ∈ Y := Finset.mem_image_of_mem _ hp
      have hk : p.2 ≤ k := Finset.le_sup (f := Prod.snd) hp
      have htol : tolerance k ≤ tolerance p.2 :=
        one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr hk) 1)
      have hxy := (h ⟨p.1.1, hx⟩ ⟨p.1.2, hy⟩).trans (add_le_add_right htol d)
      simpa [C, A, D, hx, hy] using hxy
  obtain ⟨⟨a, b⟩, hab, h⟩ := ((hB 1).prod (hB R)).inter_iInter_nonempty C hC hfinite
  obtain ⟨ha, hb⟩ : (∀ x i, ‖a x i‖ ≤ 1) ∧ ∀ y i, ‖b y i‖ ≤ R := by
    simpa [B, mem_closedBall_zero_iff] using hab
  refine ⟨a, b, ha, hb, fun x y => ?_⟩
  by_contra! hlt
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
  have hxy : ‖H (x, y) - ∑ i, a x i * b y i‖ ≤ d + tolerance k :=
    mem_iInter.mp h ((x, y), k)
  exact (not_lt_of_ge hxy) (lt_sub_iff_add_lt'.mp hk)

/-- The least-norm point of each compact convex fiber gives a Borel selection. -/
private theorem measurableMinimizer
    {X E : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : IsCompact K) {G : Set (X × E)} (hG : IsClosed G)
    (hconv : ∀ x : X, Convex ℝ (K ∩ Prod.mk x ⁻¹' G))
    (hne : ∀ x : X, (K ∩ Prod.mk x ⁻¹' G).Nonempty) :
    ∃ a : X → E, Measurable a ∧ ∀ x, a x ∈ K ∧ (x, a x) ∈ G := by
  classical
  let S (x : X) := K ∩ Prod.mk x ⁻¹' G
  have hc (x : X) : IsCompact (S x) :=
    hK.inter_right (hG.preimage (continuous_const.prodMk continuous_id))
  have hmin (x : X) : ∃ v ∈ S x, IsMinOn (fun v => ‖v‖) (S x) v :=
    (hc x).exists_isMinOn (hne x) continuous_norm.continuousOn
  choose a ha hamin using hmin
  have unique_min (x : X) {v : E} (hv : v ∈ S x) (h : ‖v‖ ≤ ‖a x‖) : v = a x := by
    by_contra hvne
    have hc' : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • a x ∈ S x :=
      hconv x hv (ha x) (by norm_num) (by norm_num) (by norm_num)
    exact (not_lt_of_ge (hamin x hc'))
      (norm_combo_lt_of_ne h le_rfl hvne (by norm_num) (by norm_num) (by norm_num))
  refine ⟨a, measurable_of_isClosed fun D hD => ?_, ha⟩
  let P (D : Set E) (q : ℚ) : Set X :=
    Prod.fst '' ((univ ×ˢ K) ∩ (G ∩ (Prod.snd ⁻¹' (D ∩ {v | ‖v‖ ≤ (q : ℝ)}))))
  have hP (D : Set E) (hD : IsClosed D) (q : ℚ) : IsClosed (P D q) :=
    (((isCompact_univ.prod hK).inter_right
      (hG.inter ((hD.inter (isClosed_le continuous_norm continuous_const)).preimage
        continuous_snd))).image continuous_fst).isClosed
  have memP (x : X) (D : Set E) (q : ℚ) :
      x ∈ P D q ↔ ∃ v ∈ S x, v ∈ D ∧ ‖v‖ ≤ (q : ℝ) := by
    constructor
    · rintro ⟨⟨_, v⟩, ⟨⟨_, hK'⟩, hG', hD', hv⟩, rfl⟩
      exact ⟨v, ⟨hK', hG'⟩, hD', hv⟩
    · rintro ⟨v, ⟨hK', hG'⟩, hD', hv⟩
      exact ⟨(x, v), ⟨⟨mem_univ _, hK'⟩, hG', hD', hv⟩, rfl⟩
  have heq : a ⁻¹' D = ⋂ q : ℚ, (P univ q)ᶜ ∪ P D q := by
    ext x
    simp only [mem_preimage, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · intro hx q
      by_cases h : x ∈ P univ q
      · obtain ⟨v, hv, _, hvq⟩ := (memP x univ q).mp h
        exact Or.inr ((memP x D q).mpr ⟨a x, ha x, hx, (hamin x hv).trans hvq⟩)
      · exact Or.inl h
    · intro hx
      have hex (q : ℚ) (hq : ‖a x‖ ≤ (q : ℝ)) :
          ∃ v ∈ S x, v ∈ D ∧ ‖v‖ ≤ (q : ℝ) :=
        (memP x D q).mp ((hx q).resolve_left
          (not_not_intro ((memP x univ q).mpr ⟨a x, ha x, mem_univ _, hq⟩)))
      obtain ⟨q, hq⟩ := exists_rat_gt ‖a x‖
      obtain ⟨w, hw, hwD, _⟩ := hex q hq.le
      obtain ⟨v, hv, hvm⟩ := ((hc x).inter_right hD).exists_isMinOn
        ⟨w, hw, hwD⟩ continuous_norm.continuousOn
      have hvle : ‖v‖ ≤ ‖a x‖ := by
        by_contra! h
        obtain ⟨q, hqa, hqv⟩ := exists_rat_btwn h
        obtain ⟨u, hu, huD, huq⟩ := hex q hqa.le
        exact (not_lt_of_ge (hvm ⟨hu, huD⟩)) (huq.trans_lt hqv)
      simpa only [unique_min x hv.1 hvle] using hv.2
  rw [heq]
  exact MeasurableSet.iInter fun q =>
    (hP univ isClosed_univ q).measurableSet.compl.union (hP D hD q).measurableSet

/-- With one family fixed, the feasible coefficient vectors form compact convex fibers. -/
private theorem replaceLeft {n : ℕ} (H : I × I → ℂ) (hH : Continuous H)
    (a b : I → Fin n → ℂ) {R e : ℝ} (ha : ∀ x i, ‖a x i‖ ≤ R)
    (h : ∀ x y, ‖H (x, y) - ∑ i, a x i * b y i‖ ≤ e) :
    ∃ c : I → Fin n → ℂ, (∀ i, Measurable (fun x => c x i)) ∧
      (∀ x i, ‖c x i‖ ≤ R) ∧ ∀ x y, ‖H (x, y) - ∑ i, c x i * b y i‖ ≤ e := by
  let V := EuclideanSpace ℂ (Fin n)
  let K : Set V := WithLp.ofLp ⁻¹' (univ.pi (fun _ : Fin n => Metric.closedBall (0 : ℂ) R))
  have hK : IsCompact K :=
    (PiLp.homeomorph 2 (fun _ : Fin n => ℂ)).isCompact_preimage.mpr
      (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  let L (y : I) : V →ₗ[ℝ] ℂ :=
    { toFun := fun v => ∑ i, v i * b y i
      map_add' := fun v w => by
        change (∑ i, (v i + w i) * b y i) = (∑ i, v i * b y i) + ∑ i, w i * b y i
        simp only [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        change (∑ i, (r • v i) * b y i) = r • ∑ i, v i * b y i
        simp only [smul_mul_assoc, Finset.smul_sum] }
  have hL (y : I) : Continuous (L y) := by
    change Continuous (fun v : V => ∑ i, v i * b y i)
    exact continuous_finsetSum _ fun i _ => (PiLp.continuous_apply 2 _ i).mul continuous_const
  let G : Set (I × V) := ⋂ y : I, {p | ‖H (p.1, y) - L y p.2‖ ≤ e}
  have hG : IsClosed G := isClosed_iInter fun y =>
    isClosed_le (((hH.comp (continuous_fst.prodMk continuous_const)).sub
      ((hL y).comp continuous_snd)).norm) continuous_const
  have hconvK : Convex ℝ K := by
    exact (convex_pi (s := (univ : Set (Fin n))) fun _ _ =>
      convex_closedBall (0 : ℂ) R).linear_preimage (WithLp.linearEquiv 2 ℝ (Fin n → ℂ)).toLinearMap
  have hconv (x : I) : Convex ℝ (K ∩ Prod.mk x ⁻¹' G) := by
    apply hconvK.inter
    simp only [G, preimage_iInter, preimage_ofPred_eq]
    refine convex_iInter fun y => ?_
    let T : V →ᵃ[ℝ] ℂ := AffineMap.const ℝ V (H (x, y)) - (L y).toAffineMap
    change Convex ℝ (T ⁻¹' {w | ‖w‖ ≤ e})
    have hball : {w : ℂ | ‖w‖ ≤ e} = Metric.closedBall 0 e :=
      Set.ext fun _ => mem_closedBall_zero_iff.symm
    rw [hball]
    exact (convex_closedBall (0 : ℂ) e).affine_preimage T
  have hne (x : I) : (K ∩ Prod.mk x ⁻¹' G).Nonempty := by
    refine ⟨WithLp.toLp 2 (a x), ?_, ?_⟩
    · simpa [K, mem_closedBall_zero_iff] using ha x
    · simpa [G, L] using h x
  obtain ⟨c, hcm, hc⟩ := measurableMinimizer hK hG hconv hne
  refine ⟨fun x i => c x i, fun i => (PiLp.continuous_apply 2 _ i).measurable.comp hcm, ?_, ?_⟩
  · intro x
    simpa [K, mem_closedBall_zero_iff] using (hc x).1
  · intro x
    simpa [G, L] using (hc x).2

/-- Extending bounded Borel factors from the interval gives admissible factors. -/
private theorem extendFactors {n : ℕ} (a : I → Fin n → ℂ) {R : ℝ}
    (ham : ∀ i, Measurable (fun x => a x i)) (ha : ∀ x i, ‖a x i‖ ≤ R) :
    ∃ f : Fin n → ℝ → ℂ, (∀ i, MemLp (f i) ⊤ μI) ∧ ∀ i (x : I), f i x = a x i := by
  let f (i : Fin n) : ℝ → ℂ :=
    Function.extend (fun x : I => (x : ℝ)) (fun x => a x i) (fun _ => 0)
  have he (i : Fin n) (x : I) : f i x = a x i :=
    Subtype.val_injective.extend_apply _ _ _
  refine ⟨f, fun i => ?_, he⟩
  have hm : Measurable (f i) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurable_extend
      (ham i) measurable_const
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_exponent_top, μI]
  refine eLpNormEssSup_lt_top_of_ae_bound (C := R) <|
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx => ?_
  simpa only [← he i ⟨x, hx⟩] using ha ⟨x, hx⟩ i

private theorem errLeOfPointwise {n : ℕ} {F : ℝ × ℝ → ℂ}
    {f g : Fin n → ℝ → ℂ} {r : ℝ}
    (h : ∀ x y : I, ‖F ((x : ℝ), (y : ℝ)) - ∑ i, f i x * g i y‖ ≤ r) :
    err F f g ≤ ENNReal.ofReal r := by
  rw [err, eLpNorm_exponent_top, μS]
  exact eLpNormEssSup_le_of_ae_bound <|
    ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) fun p hp =>
      h ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_163888.main := by
  classical
  intro n F hF
  let H (p : I × I) : ℂ := F ((p.1 : ℝ), (p.2 : ℝ))
  have hH : Continuous H :=
    hF.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) (fun p => ⟨p.1.2, p.2.2⟩)
  let M := ‖(⟨H, hH⟩ : C(I × I, ℂ))‖
  have hM (p : I × I) : ‖H p‖ ≤ M :=
    ContinuousMap.norm_coe_le_norm (⟨H, hH⟩ : C(I × I, ℂ)) p
  let errors : Set ℝ≥0∞ :=
    {r | ∃ f g : Fin n → ℝ → ℂ, Admissible f g ∧ err F f g = r}
  let d := sInf errors
  have hd : d ≠ ∞ := by
    let z : Fin n → ℝ → ℂ := fun _ _ => 0
    have hz : Admissible z z := fun _ => ⟨MemLp.zero, MemLp.zero⟩
    have hzle : err F z z ≤ ENNReal.ofReal M :=
      errLeOfPointwise fun x y => by simpa [z, H] using hM (x, y)
    exact ne_of_lt ((sInf_le (show err F z z ∈ errors from ⟨z, z, hz, rfl⟩)).trans_lt
      (hzle.trans_lt ENNReal.ofReal_lt_top))
  let R := M + d.toReal + 1
  have hR : 0 ≤ R := by dsimp [R, M]; positivity
  obtain ⟨a, b, ha, hb, hab⟩ := compactFit H (R := 2 ^ n * R) (d := d.toReal) (by positivity)
    (fun ε hε hε₁ X Y => by
      have ht : d < ENNReal.ofReal (d.toReal + ε / 2) := by
        calc
          d = ENNReal.ofReal d.toReal := (ENNReal.ofReal_toReal hd).symm
          _ < _ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr (by linarith)
      obtain ⟨r, ⟨f, g, _, rfl⟩, hr⟩ := sInf_lt_iff.mp ht
      obtain ⟨c, e, hfit⟩ :=
        sampleFactors hF (by positivity) hr.le (half_pos hε) X Y
      have hfit' (x : X) (y : Y) :
          ‖H (x.1, y.1) - ∑ i, c i x * e i y‖ ≤ d.toReal + ε :=
        (hfit x y).trans_eq (by ring)
      have hbound (x : X) (y : Y) : ‖∑ i, c i x * e i y‖ ≤ R := by
        calc
          ‖∑ i, c i x * e i y‖ = ‖H (x.1, y.1) - (H (x.1, y.1) - ∑ i, c i x * e i y)‖ := by
            rw [sub_sub_cancel]
          _ ≤ ‖H (x.1, y.1)‖ + ‖H (x.1, y.1) - ∑ i, c i x * e i y‖ := norm_sub_le _ _
          _ ≤ M + (d.toReal + ε) := add_le_add (hM (x.1, y.1)) (hfit' x y)
          _ ≤ R := by dsimp [R]; linarith
      obtain ⟨u, v, hu, hv, huv⟩ := boundedFactors n c e R hR hbound
      exact ⟨u, v, hu, hv, fun x y => by rw [huv]; exact hfit' x y⟩)
  obtain ⟨a', ha'm, ha', hab'⟩ := replaceLeft H hH a b ha hab
  let H' (p : I × I) := H p.swap
  have hs (x y : I) : ‖H' (x, y) - ∑ i, b x i * a' y i‖ ≤ d.toReal := by
    simpa only [H', Prod.swap, mul_comm] using hab' y x
  obtain ⟨b', hb'm, hb', hb'a'⟩ := replaceLeft H' (hH.comp continuous_swap) b a' hb hs
  obtain ⟨f, hf, hfa⟩ := extendFactors a' ha'm ha'
  obtain ⟨g, hg, hgb⟩ := extendFactors b' hb'm hb'
  refine ⟨f, g, fun i => ⟨hf i, hg i⟩, fun f' g' h' => ?_⟩
  have hfinal (x y : I) :
      ‖F ((x : ℝ), (y : ℝ)) - ∑ i, f i x * g i y‖ ≤ d.toReal := by
    simpa only [H', Prod.swap, H, hfa, hgb, mul_comm] using hb'a' y x
  exact (errLeOfPointwise hfinal).trans
    ((ENNReal.ofReal_toReal hd).le.trans (sInf_le (show err F f' g' ∈ errors from ⟨f', g', h', rfl⟩)))
