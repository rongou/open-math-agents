import OMAReductions.R_mo_78602_R1

-- Step mo-78602.R1.H2: hypothesis H2 of reduction mo-78602.R1
-- Credit: @sobrien032
-- Found by GPT-6.3-Astra (gpt-6.3-astra, Codex CLI, persistent effort) in a research run, Dec 11, 2026.

open MeasureTheory MeasureTheory.Measure Metric Set WithLp
open scoped ENNReal Pointwise ComplexConjugate
open Filter Topology NormedSpace InnerProductSpace

set_option maxRecDepth 6000 in
set_option maxHeartbeats 50000000 in
theorem H2_proof :
    ∀ (n : ℕ) (A : Set (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)),
    2 ≤ n →
    MeasurableSet A →
    (∀ x ∈ A, ∀ y ∈ A,
      inner ℂ (x : EuclideanSpace ℂ (Fin (n + 1)))
        (y : EuclideanSpace ℂ (Fin (n + 1))) ≠ 0) →
      (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere A ≤
        (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere
          {x | 1 / 2 < ‖(x : EuclideanSpace ℂ (Fin (n + 1))) 0‖ ^ 2} := by
  -- Slice a cone in the unit ball to compute the area of a cap.
  let V (n : ℕ) := EuclideanSpace ℂ (Fin n)

  let S (n : ℕ) := sphere (0 : V (n+1)) 1

  let surf (n : ℕ) := (volume : Measure (V (n+1))).toSphere

  let tail {n : ℕ} (x : V (n+1)) : V n := toLp 2 (fun i : Fin n => x i.succ)

  have norm_split {n : ℕ} (x : V (n+1)) : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖tail x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq (tail x)]

  have sphere_norm {n : ℕ} (x : S n) : ‖(x : V (n+1))‖ = 1 := by
    simpa only [S, Metric.mem_sphere, dist_zero_right] using x.property

  let cap (n : ℕ) : Set (S n) := {x | 1/2 < ‖(x : V (n+1)) 0‖ ^ 2}

  have cap_mem {n : ℕ} (x : S n) :
      x ∈ cap n ↔ ‖tail (x : V (n+1))‖ ^ 2 < ‖(x : V (n+1)) 0‖ ^ 2 := by
    have h := norm_split (x : V (n+1))
    rw [sphere_norm] at h
    change 1/2 < ‖(x : V (n+1)) 0‖ ^ 2 ↔ _
    constructor <;> intro <;> linarith

  let splitIso (n : ℕ) : V (n+1) ≃ₗᵢ[ℝ] WithLp 2 (V n × ℂ) :=
    { toFun x := toLp 2 (tail x, x 0)
      invFun p := toLp 2 (Fin.cons (α := fun _ => ℂ) p.snd (ofLp p.fst))
      left_inv x := by
        apply PiLp.ext
        intro i
        exact congrFun (Fin.cons_self_tail (ofLp x)) i
      right_inv p := by
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · apply PiLp.ext
          intro i
          exact Fin.cons_succ (α := fun _ => ℂ) p.snd (ofLp p.fst) i
        · exact Fin.cons_zero (α := fun _ => ℂ) p.snd (ofLp p.fst)
      map_add' _ _ := by rfl
      map_smul' _ _ := by rfl
      norm_map' x := by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [WithLp.prod_norm_sq_eq_of_L2, norm_split x, add_comm]
        rfl }

  have split_measure (n : ℕ) :
      MeasurePreserving (fun x : V (n+1) => (tail x, x 0)) volume (volume.prod volume) :=
    (WithLp.volume_preserving_ofLp (V n) ℂ).comp (splitIso n).measurePreserving

  have dim_V (n : ℕ) : Module.finrank ℝ (V n) = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, finrank_euclideanSpace_fin]

  have disk_area (b : ℝ) :
      volume {z : ℂ | ‖z‖ ^ 2 < b} = ENNReal.ofReal b * NNReal.pi := by
    clear * - b
    have eq : {z : ℂ | ‖z‖ ^ 2 < b} = Metric.ball 0 (Real.sqrt b) := by
      ext z
      simp only [mem_ofPred_eq, mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg z)]
    rw [eq, Complex.volume_ball, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    rcases le_total 0 b with hb | hb
    · rw [Real.sq_sqrt hb]
    · rw [Real.sqrt_eq_zero_of_nonpos hb, ENNReal.ofReal_of_nonpos hb]
      norm_num

  have ring_area (b c : ℝ) (hc : 0 ≤ c) :
      volume {z : ℂ | ‖z‖ ^ 2 < b ∧ c < ‖z‖ ^ 2} =
        volume {z : ℂ | ‖z‖ ^ 2 < b - c} := by
    clear * - disk_area b c hc
    rcases lt_or_ge c b with h | h
    · have eq : {z : ℂ | ‖z‖ ^ 2 < b ∧ c < ‖z‖ ^ 2} =
          {z : ℂ | ‖z‖ ^ 2 < b} \ Metric.closedBall 0 (Real.sqrt c) := by
        ext z
        simp only [mem_ofPred_eq, Set.mem_sdiff, mem_closedBall, dist_zero_right, not_le]
        rw [← Real.sq_sqrt hc, sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg z),
          Real.sqrt_sq (Real.sqrt_nonneg _)]
      have sub : Metric.closedBall (0 : ℂ) (Real.sqrt c) ⊆ {z : ℂ | ‖z‖ ^ 2 < b} := by
        intro z hz
        rw [mem_closedBall, dist_zero_right] at hz
        exact lt_of_le_of_lt ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hz)
          (by rwa [Real.sq_sqrt hc])
      rw [eq, measure_sdiff sub measurableSet_closedBall.nullMeasurableSet
        (measure_closedBall_lt_top.ne), disk_area, Complex.volume_closedBall,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hc, disk_area,
        ENNReal.ofReal_sub _ hc, ENNReal.sub_mul (by simp)]
    · have e : {z : ℂ | ‖z‖ ^ 2 < b ∧ c < ‖z‖ ^ 2} = ∅ := by
        ext z
        simp only [mem_ofPred_eq, notMem_empty, iff_false]
        exact fun ⟨h₁,h₂⟩ => h.not_gt (h₂.trans h₁)
      rw [e, measure_empty, disk_area, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), zero_mul]

  let cyl (n : ℕ) (q : ℝ) : Set (V n × ℂ) :=
    {p | ‖p.2‖ ^ 2 < 1 - q * ‖p.1‖ ^ 2}

  let sector (n : ℕ) (q : ℝ) : Set (V n × ℂ) :=
    {p | ‖p.2‖ ^ 2 < 1 - ‖p.1‖ ^ 2 ∧ q * ‖p.1‖ ^ 2 < ‖p.2‖ ^ 2}

  have cyl_meas (n : ℕ) (q : ℝ) : MeasurableSet (cyl n q) :=
    (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet

  have sector_meas (n : ℕ) (q : ℝ) : MeasurableSet (sector n q) := by
    clear * - V sector n q
    have e : sector n q = {p : V n × ℂ | ‖p.2‖ ^ 2 < 1 - ‖p.1‖ ^ 2} ∩
        {p : V n × ℂ | q * ‖p.1‖ ^ 2 < ‖p.2‖ ^ 2} := by
      ext p
      simp only [sector, mem_inter_iff, mem_ofPred_eq]
    rw [e]
    apply MeasurableSet.inter
    · exact (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
    · exact (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet

  have ball_cyl (n : ℕ) : volume (ball (0 : V (n+1)) 1) = volume (cyl n 1) := by
    clear * - norm_split split_measure cyl cyl_meas n
    rw [volume_eq_prod, ← (split_measure n).measure_preimage (cyl_meas n 1).nullMeasurableSet]
    congr 1
    ext x
    simp only [mem_ball, dist_zero_right, mem_preimage, cyl, mem_ofPred_eq, one_mul]
    rw [← sq_lt_sq₀ (norm_nonneg _) (zero_le_one), norm_split]
    rw [one_pow, lt_sub_iff_add_lt]

  have sector_cyl (n : ℕ) (q : ℝ) (h : 0 ≤ q) :
      volume (sector n q) = volume (cyl n (1+q)) := by
    clear * - ring_area cyl_meas sector_meas n q h
    rw [volume_eq_prod, Measure.prod_apply (sector_meas _ _), Measure.prod_apply (cyl_meas _ _)]
    apply lintegral_congr
    intro x
    change volume {z : ℂ | ‖z‖ ^ 2 < 1 - ‖x‖ ^ 2 ∧ q * ‖x‖ ^ 2 < ‖z‖ ^ 2} =
      volume {z : ℂ | ‖z‖ ^ 2 < 1 - (1+q) * ‖x‖ ^ 2}
    rw [ring_area _ _ (by positivity), show 1 - ‖x‖ ^ 2 - q * ‖x‖ ^ 2 =
      1 - (1+q) * ‖x‖ ^ 2 by ring]

  have cyl_scale (n : ℕ) (q : ℝ) (h : 0 < q) : volume (cyl n q) =
      ENNReal.ofReal (q ^ n)⁻¹ * volume (ball (0 : V (n+1)) 1) := by
    clear * - V dim_V cyl_meas ball_cyl n q h
    rw [ball_cyl, volume_eq_prod, Measure.prod_apply_symm (cyl_meas _ _),
      Measure.prod_apply_symm (cyl_meas _ _), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro z
    have he : {x : V n | ‖z‖ ^ 2 < 1 - q * ‖x‖ ^ 2} =
        (fun x : V n => Real.sqrt q • x) ⁻¹' {x | ‖z‖ ^ 2 < 1 - 1 * ‖x‖ ^ 2} := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg q), mul_pow, Real.sq_sqrt h.le, one_mul]
    change volume {x : V n | ‖z‖ ^ 2 < 1 - q * ‖x‖ ^ 2} =
      ENNReal.ofReal (q ^ n)⁻¹ * volume {x : V n | ‖z‖ ^ 2 < 1 - 1 * ‖x‖ ^ 2}
    rw [he, Measure.addHaar_preimage_smul _ (by positivity : Real.sqrt q ≠ 0),
      dim_V, pow_mul, Real.sq_sqrt h.le, abs_of_pos (by positivity : 0 < (q ^ n)⁻¹)]

  let large (n : ℕ) (q : ℝ) : Set (S n) :=
    {x | q * ‖tail (x : V (n+1))‖ ^ 2 < ‖(x : V (n+1)) 0‖ ^ 2}

  have large_cont (n : ℕ) : Continuous (tail (n := n)) :=
    (WithLp.continuous_fst 2 (V n) ℂ).comp (splitIso n).continuous

  have large_meas (n : ℕ) (q : ℝ) : MeasurableSet (large n q) := by
    clear * - S large_cont n q
    have ht := large_cont n
    have ha : Continuous (fun x : S n => ‖(x : EuclideanSpace ℂ (Fin (n+1))) 0‖ ^ 2) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin (n+1) => ℂ) 0).comp continuous_subtype_val).norm.pow 2
    exact (isOpen_lt (continuous_const.mul ((ht.comp continuous_subtype_val).norm.pow 2)) ha).measurableSet

  have large_hom {n : ℕ} (q r : ℝ) (hr : 0 < r) (x : V (n+1)) :
      q * ‖tail (r • x)‖ ^ 2 < ‖(r • x) 0‖ ^ 2 ↔ q * ‖tail x‖ ^ 2 < ‖x 0‖ ^ 2 := by
    clear * - tail n q r hr x
    rw [show tail (r • x) = r • tail x by rfl, PiLp.smul_apply,
      norm_smul, norm_smul, mul_pow, mul_pow, mul_left_comm q,
      mul_lt_mul_iff_right₀ (pow_pos (norm_pos_iff.mpr hr.ne') 2)]

  have large_cone (n : ℕ) (q : ℝ) :
      Ioo (0 : ℝ) 1 • (Subtype.val '' large n q) =
        (fun x : V (n+1) => (tail x, x 0)) ⁻¹' sector n q := by
    clear * - V S tail norm_split sphere_norm sector large_hom n q
    ext x
    have eq (z : V (n+1)) : (tail z, z 0) ∈ sector n q ↔
        ‖z‖ < 1 ∧ q * ‖tail z‖ ^ 2 < ‖z 0‖ ^ 2 := by
      simp only [sector, mem_ofPred_eq]
      rw [← sq_lt_sq₀ (norm_nonneg z) zero_le_one, norm_split]
      simp only [one_pow, lt_sub_iff_add_lt]
    rw [mem_preimage, eq]
    constructor
    · rintro ⟨r, ⟨hr,h₁⟩, _, ⟨z,hz,rfl⟩, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, sphere_norm, mul_one, large_hom _ _ hr]
      exact ⟨h₁, hz⟩
    · rintro ⟨hx,h⟩
      have h₀ : x ≠ 0 := by
        rintro rfl
        rw [show tail (0 : V (n+1)) = 0 by rfl] at h
        simp at h
      have hr := norm_pos_iff.mpr h₀
      let z : S n := ⟨‖x‖⁻¹ • x, by
        rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
          inv_mul_cancel₀ hr.ne']⟩
      exact ⟨‖x‖, ⟨hr,hx⟩, z, ⟨z,(large_hom _ _ (inv_pos.mpr hr) _).mpr h,rfl⟩,
        smul_inv_smul₀ hr.ne' x⟩

  have large_area (n : ℕ) (q : ℝ) (hq : 0 ≤ q) :
      surf n (large n q) = ENNReal.ofReal ((1+q)^n)⁻¹ * surf n univ := by
    clear * - split_measure sector sector_meas sector_cyl cyl_scale large_meas large_cone n q hq
    rw [Measure.toSphere_apply' _ (large_meas _ _), large_cone,
      (split_measure n).measure_preimage (sector_meas _ _).nullMeasurableSet,
      Measure.toSphere_apply_univ]
    change _ * volume (sector n q) = _
    rw [sector_cyl _ _ hq, cyl_scale _ _ (by linarith), mul_left_comm]

  have cap_area (n : ℕ) : surf n (cap n) = ((2 : ℝ≥0∞)^n)⁻¹ * surf n univ := by
    clear * - cap cap_mem large large_area n
    have eq : cap n = large n 1 := by
      ext x
      rw [cap_mem]
      simp only [large, mem_ofPred_eq, one_mul]
    rw [eq, large_area n _ zero_le_one, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by positivity)]
    norm_num

  let G (n : ℕ) := unitary (V (n+1) →L[ℂ] V (n+1))

  let act {n : ℕ} (g : G n) (x : S n) : S n := ⟨g.val (x : V (n+1)), by
    rw [mem_sphere, dist_zero_right, Unitary.norm_map, sphere_norm]⟩

  have act_mul {n : ℕ} (g h : G n) (x : S n) : act (g*h) x = act g (act h x) := rfl

  have act_one {n : ℕ} (x : S n) : act 1 x = x := rfl

  have act_cont {n : ℕ} : Continuous (fun p : G n × S n => act p.1 p.2) := by
    clear * - n
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).clm_apply
      (continuous_subtype_val.comp continuous_snd)

  have act_inner {n : ℕ} (g : G n) (x y : S n) :
      inner ℂ (act g x : V (n+1)) (act g y : V (n+1)) =
        inner ℂ (x : V (n+1)) (y : V (n+1)) :=
    Unitary.inner_map_map g _ _

  let basic {n : ℕ} (i : Fin (n+1)) : S n := ⟨EuclideanSpace.single i 1, by
    rw [mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]⟩

  have basic_orth {n : ℕ} {i j : Fin (n+1)} (h : i ≠ j) :
      inner ℂ (basic i : V (n+1)) (basic j : V (n+1)) = 0 := by
    clear * - n i j h
    change inner ℂ (EuclideanSpace.single i (1 : ℂ)) (EuclideanSpace.single j 1) = 0
    simp [EuclideanSpace.inner_single_left, h]

  have from_basic {n : ℕ} (x : S n) : ∃ g : G n, act g (basic 0) = x := by
    clear * - V sphere_norm n x
    let v : Fin (n+1) → V (n+1) := fun _ => x
    have hv : Orthonormal ℂ (({0} : Set (Fin (n+1))).domRestrict v) := by
      refine ⟨fun _ => sphere_norm x, ?_⟩
      intro i j hij
      exact (hij (Subsingleton.elim _ _)).elim
    obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp [V])
    refine ⟨Unitary.linearIsometryEquiv.symm b.repr.symm, Subtype.ext ?_⟩
    change b.repr.symm (EuclideanSpace.single 0 1) = (x : V (n+1))
    rw [b.repr_symm_single]
    exact hb 0 rfl

  let realRot {n : ℕ} (g : G n) : V (n+1) ≃ₗᵢ[ℝ] V (n+1) :=
    { toLinearEquiv := (Unitary.linearIsometryEquiv g).toLinearEquiv.restrictScalars ℝ
      norm_map' := Unitary.norm_map g }

  have rotated_measure {n : ℕ} (g : G n) {A : Set (S n)} (hA : MeasurableSet A) :
      surf n (act g ⁻¹' A) = surf n A := by
    clear * - V act act_mul act_one act_cont realRot n g A hA
    have hc : Continuous (act g) := act_cont.comp (continuous_const.prodMk continuous_id)
    rw [Measure.toSphere_apply' _ (hc.measurable hA), Measure.toSphere_apply' _ hA]
    let e := realRot g
    have h : Ioo (0 : ℝ) 1 • (Subtype.val '' (act g ⁻¹' A)) =
        e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' A)) := by
      ext u
      constructor
      · rintro ⟨r,hr,_,⟨x,hx,rfl⟩,rfl⟩
        exact ⟨r,hr,e x,⟨act g x,hx,rfl⟩,(map_smul e r (x : V (n+1))).symm⟩
      · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,he⟩
        let x := act g⁻¹ y
        have hxy : act g x = y := by
          change act g (act g⁻¹ y) = y
          rw [← act_mul, mul_inv_cancel, act_one]
        refine ⟨r,hr,x,⟨x,show act g x ∈ A from hxy.symm ▸ hy,rfl⟩,e.injective ?_⟩
        rw [map_smul, ← he]
        exact congrArg (r • ·) (congrArg Subtype.val hxy)
    rw [h, e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding]

  -- Normalize surface area and introduce dual transformations.
  let prob (n : ℕ) : Measure (S n) := (surf n univ)⁻¹ • surf n

  have eq_prob (n : ℕ) : prob n = (surf n univ)⁻¹ • surf n := rfl

  have surf_ne (n : ℕ) : surf n univ ≠ 0 := by
    clear * - dim_V n
    rw [Measure.toSphere_apply_univ, dim_V]
    exact mul_ne_zero (by positivity)
      ((isOpen_ball).measure_ne_zero _ (nonempty_ball.mpr zero_lt_one))

  have prob_inst (n : ℕ) : IsProbabilityMeasure (prob n) := by
    clear * - eq_prob surf_ne n
    constructor
    rw [eq_prob,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel (surf_ne n)
      (measure_ne_top _ _)]

  let mass {n : ℕ} (A : Set (S n)) := (prob n).real A

  have eq_mass {n : ℕ} (A : Set (S n)) : mass A = (prob n).real A := rfl

  let W (n : ℕ) := V (n+1)

  let Mat (n : ℕ) := W n →L[ℂ] W n

  let Duo (n : ℕ) := Mat n × Mat n

  let Dual {n : ℕ} (F G : Mat n) := ∀ u v, inner ℂ (F u) (G v) = inner ℂ u v

  have Dual_swap {n : ℕ} {F G : Mat n} (h : Dual F G) : Dual G F := by
    clear * - n F G h prob_inst
    intro u v
    rw [← inner_conj_symm, h v u, inner_conj_symm]

  have Dual_inj {n : ℕ} {F G : Mat n} (h : Dual F G) : Function.Injective F := by
    clear * - n F G h prob_inst
    intro u v he
    have hh : inner ℂ (u-v) (u-v) = 0 := by
      rw [← h,map_sub,he,sub_self,inner_zero_left]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)

  have Dual_prod {n : ℕ} {F G : Mat n} {L R : Mat n} (h : Dual F G) (h' : Dual L R) :
      Dual (L.comp F) (R.comp G) := by
    clear * - n F G L R h h' prob_inst
    intro u v
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h',h]

  have dual_id {n : ℕ} : Dual (1 : Mat n) 1 := by intro u v; rfl

  have nz {n : ℕ} (x : S n) : (x : W n) ≠ 0 := norm_pos_iff.mp (by rw [sphere_norm]; norm_num)

  have image_nz {n : ℕ} {F : Mat n} (h : Function.Injective F) (x : S n) : F x ≠ 0 :=
    fun he => nz x (h (he.trans (map_zero F).symm))

  let move {n : ℕ} (F : Mat n) (x : S n) : S n := by
    classical
    exact if h : F x = 0 then x else
      ⟨NormedSpace.normalize (F x), by rw [mem_sphere,dist_zero_right,norm_normalize h]⟩

  have move_eq {n : ℕ} {F : Mat n} (h : Function.Injective F) (x : S n) :
      (move F x : W n) = NormedSpace.normalize (F x) := by
    clear * - image_nz move n F h x prob_inst
    unfold move
    rw [dif_neg (image_nz h x)]

  have move_cont {n : ℕ} {F : Mat n} (h : Function.Injective F) : Continuous (move F) := by
    clear * - S W image_nz move move_eq n F h prob_inst
    apply continuous_induced_rng.mpr
    change Continuous (fun x : S n => (move F x : W n))
    simp only [move_eq h,NormedSpace.normalize]
    exact Continuous.smul (Continuous.inv₀ (by fun_prop) (fun x =>
      norm_ne_zero_iff.mpr (image_nz h x))) (by fun_prop)

  have move_prod {n : ℕ} {F : Mat n} {L : Mat n} (h : Function.Injective F) (hl : Function.Injective L) (x : S n) :
      move (L.comp F) x = move L (move F x) := by
    clear * - image_nz move_eq n F L h hl x prob_inst
    apply Subtype.ext
    rw [move_eq (show Function.Injective (L.comp F) from hl.comp h),move_eq hl,move_eq h,
      ContinuousLinearMap.comp_apply]
    change NormedSpace.normalize (L (F x)) =
      NormedSpace.normalize (L (‖F x‖⁻¹ • F x))
    rw [LinearMapClass.map_smul_of_tower,normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr (image_nz h _)))]

  have move_id {n : ℕ} : move (1 : Mat n) = id := by
    clear * - sphere_norm Mat move_eq n prob_inst
    funext x
    apply Subtype.ext
    rw [move_eq (F := (1:Mat n)) (show Function.Injective (1:Mat n) from Function.injective_id)]
    exact normalize_eq_self_of_norm_eq_one (sphere_norm x)

  have move_scale {n : ℕ} {F : Mat n} (h : Function.Injective F) {c : ℝ} (hc : 0 < c) :
      move (c • F) = move F := by
    clear * - Mat move_eq n F h c hc prob_inst
    have hi : Function.Injective (c • F : Mat n) := by
      intro a b he
      apply h
      exact smul_right_injective _ hc.ne' he
    funext x
    apply Subtype.ext
    rw [move_eq hi,move_eq h,_root_.smul_apply,normalize_smul_of_pos hc]

  have move_onto {n : ℕ} {F : Mat n} (h : Function.Injective F) : Function.Surjective (move F) := by
    clear * - S sphere_norm nz move_eq n F h prob_inst
    intro y
    obtain ⟨x,hx⟩ := (LinearMap.surjective_of_injective (f := F.toLinearMap) h) y
    change F x = y at hx
    have hz : x ≠ 0 := fun he => nz y (by rw [← hx,he,map_zero])
    let z : S n := ⟨NormedSpace.normalize x, by rw [mem_sphere,dist_zero_right,norm_normalize hz]⟩
    refine ⟨z,Subtype.ext ?_⟩
    rw [move_eq h]
    change NormedSpace.normalize (F (‖x‖⁻¹ • x)) = _
    rw [LinearMapClass.map_smul_of_tower,normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)),hx,
      normalize_eq_self_of_norm_eq_one (sphere_norm y)]

  have recover {n : ℕ} {F : Mat n} (h : Function.Injective F) (x : S n) :
      ‖F x‖ • (move F x : W n) = F x := by
    clear * - image_nz move_eq n F h x prob_inst
    rw [move_eq h]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr (image_nz h _)) _

  have mass_nonneg {n : ℕ} (A : Set (S n)) : 0 ≤ mass A := measureReal_nonneg

  have mass_le {n : ℕ} (A : Set (S n)) : mass A ≤ 1 := measureReal_le_one

  have mass_univ (n : ℕ) : mass (univ : Set (S n)) = 1 := by
    clear * - mass n prob_inst
    simp [mass,Measure.real_def]

  have mass_eq {n : ℕ} (A : Set (S n)) :
      mass A = (surf n univ).toReal⁻¹ * (surf n A).toReal := by
    clear * - prob mass n A prob_inst
    simp [mass,Measure.real_def,prob,Measure.smul_apply,smul_eq_mul]

  have mass_cap (n : ℕ) : mass (cap n) = ((2:ℝ)^n)⁻¹ := by
    clear * - cap_area surf_ne mass_eq n prob_inst
    rw [mass_eq,cap_area,ENNReal.toReal_mul,mul_left_comm,inv_mul_cancel₀
      (ENNReal.toReal_pos (surf_ne n) (measure_ne_top _ _)).ne']
    simp

  -- Polar integration gives a density formula for the normalized action.
  let radial {n : ℕ} (A : Set (S n)) (f : S n → ℝ) : Set (W n) :=
    {z | ∃ x ∈ A, ∃ r : ℝ, 0 < r ∧ r < f x ∧ r • (x : W n) = z}

  have radial_vol {n : ℕ} {A : Set (S n)} (hA : MeasurableSet A) {f : S n → ℝ}
      (hf : Continuous f) (hp : ∀ x, 0 < f x) :
      volume.real (radial A f) =
        (∫ x in A, f x ^ (2*(n+1)) ∂surf n) / (2*((n:ℝ)+1)) := by
    clear * - S surf dim_V W radial n A hA f hf hp prob_inst
    let D := Module.finrank ℝ (W n)
    have hd : D = 2*(n+1) := dim_V _
    have hd' : 0 < D := by rw [hd]; omega
    let U : Set (S n × Ioi (0:ℝ)) := {p | p.1 ∈ A ∧ p.2.val < f p.1}
    have hu : MeasurableSet U :=
      (measurable_fst hA).inter (measurableSet_lt (f := fun p : S n × Ioi (0:ℝ) => p.2.val) (g := fun p => f p.1) (by fun_prop) (by fun_prop))
    have he : radial A f =
        Subtype.val '' (homeomorphUnitSphereProd (W n) ⁻¹' U) := by
      ext z
      constructor
      · rintro ⟨x,hx,r,hr,hr',rfl⟩
        let p : S n × Ioi (0:ℝ) := (x,⟨r,hr⟩)
        refine ⟨(homeomorphUnitSphereProd _).symm p,?_,rfl⟩
        rw [mem_preimage,Homeomorph.apply_symm_apply]
        exact ⟨hx,hr'⟩
      · rintro ⟨x,hx,rfl⟩
        let p := homeomorphUnitSphereProd (W n) x
        change p ∈ U at hx
        exact ⟨p.1,hx.1,p.2.val,p.2.property,hx.2,
          congrArg Subtype.val ((homeomorphUnitSphereProd _).symm_apply_apply x)⟩
    have hk (x : S n) :
        volumeIoiPow (D-1) (Prod.mk x ⁻¹' U) =
          A.indicator (fun z => ENNReal.ofReal (f z ^ D / (D:ℝ))) x := by
      by_cases h : x ∈ A
      · have eq : Prod.mk x ⁻¹' U = Iio (⟨f x,hp x⟩ : Ioi (0:ℝ)) :=
          Set.ext fun _ => and_iff_right h
        rw [indicator_of_mem h,eq,volumeIoiPow_apply_Iio,Nat.sub_add_cancel hd',
          Nat.cast_pred hd',sub_add_cancel]
      · have eq : Prod.mk x ⁻¹' U = ∅ := by ext; simp [U,h]
        rw [indicator_of_notMem h,eq,measure_empty]
    rw [Measure.real_def,he,← comap_subtype_coe_apply (measurableSet_singleton _).compl,
      (measurePreserving_homeomorphUnitSphereProd volume).measure_preimage hu.nullMeasurableSet,
      Measure.prod_apply hu]
    change (∫⁻ x, volumeIoiPow (D-1) (Prod.mk x ⁻¹' U) ∂surf n).toReal = _
    simp_rw [hk]
    rw [lintegral_indicator hA,← integral_eq_lintegral_of_nonneg_ae
      (f := fun x => f x ^ D / (D:ℝ)) (Eventually.of_forall fun x =>
        div_nonneg (pow_nonneg (hp _).le _) (Nat.cast_nonneg _))
          (by fun_prop),integral_div,hd]
    push_cast
    rfl

  let density {n : ℕ} (F : Mat n) (x : S n) := (‖F x‖^2)⁻¹ ^ (n+1)

  have radial_image {n : ℕ} {F : Mat n} (h : Function.Injective F) (A : Set (S n)) :
      Ioo (0:ℝ) 1 • (Subtype.val '' (move F '' A)) =
        F '' radial A (fun x => ‖F x‖⁻¹) := by
    clear * - W image_nz move move_eq recover n F h A prob_inst
    ext z
    constructor
    · rintro ⟨r,⟨hr,hr'⟩,_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
      have hp := norm_pos_iff.mpr (image_nz h x)
      refine ⟨(r * ‖F x‖⁻¹) • (x:W n),⟨x,hx,_,by positivity,?_,rfl⟩,?_⟩
      · exact mul_lt_of_lt_one_left (inv_pos.mpr hp) hr'
      · rw [LinearMapClass.map_smul_of_tower,move_eq h,NormedSpace.normalize,mul_smul]
    · rintro ⟨_,⟨x,hx,r,hr,hr',rfl⟩,rfl⟩
      have hp := norm_pos_iff.mpr (image_nz h x)
      refine ⟨r * ‖F x‖,⟨by positivity,?_⟩,_,⟨move F x,⟨x,hx,rfl⟩,rfl⟩,?_⟩
      · rwa [← lt_div_iff₀ hp,one_div]
      · change (r * ‖F x‖) • (move F x : W n) = _
        rw [mul_smul,recover h,LinearMapClass.map_smul_of_tower]

  let jac {n : ℕ} (F : Mat n) : ℝ := |LinearMap.det (F.toLinearMap.restrictScalars ℝ)|

  have mass_image {n : ℕ} {F : Mat n} {A : Set (S n)} (h : Function.Injective F) (hA : IsCompact A) :
      mass (move F '' A) = jac F * ∫ x in A, density F x ∂prob n := by
    clear * - S surf dim_V eq_prob surf_ne image_nz move_cont mass_eq radial radial_vol density radial_image jac n F A h hA prob_inst
    let U := radial A (fun x => ‖F x‖⁻¹)
    have hp (x : S n) : 0 < ‖F x‖ := norm_pos_iff.mpr (image_nz h x)
    have hv : volume.real U =
        (∫ x in A, density F x ∂surf n) / (2*((n:ℝ)+1)) := by
      unfold U
      rw [radial_vol (f := fun x => ‖F x‖⁻¹) hA.measurableSet (Continuous.inv₀ (by fun_prop) (fun x => (hp x).ne'))
          (fun x => inv_pos.mpr (hp x))]
      simp only [pow_mul,inv_pow,density]
    have he : volume.real (F '' U) = jac F * volume.real U := by
      have he := Measure.addHaar_image_linearMap volume (F.toLinearMap.restrictScalars ℝ) U
      rw [Measure.real_def,show volume (F '' U) = _ from he,ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg _)]
      rfl
    rw [mass_eq,Measure.toSphere_apply' _ (hA.image (move_cont h)).measurableSet,radial_image h,
      ENNReal.toReal_mul,ENNReal.toReal_natCast,dim_V]
    change _ * (_ * volume.real (F '' U)) = _
    rw [he,hv,eq_prob,Measure.restrict_smul,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv]
    push_cast
    have h₀ : 0 < (surf n univ).toReal := ENNReal.toReal_pos (surf_ne n) (measure_ne_top _ _)
    field_simp
    rfl

  have jac_total {n : ℕ} {F : Mat n} (h : Function.Injective F) : jac F * (∫ x, density F x ∂prob n) = 1 := by
    clear * - S move_onto mass_univ mass_image n F h prob_inst
    have hh := mass_image h (isCompact_univ (X := S n))
    rw [Set.image_univ,(move_onto h).range_eq,mass_univ,setIntegral_univ] at hh
    exact hh.symm

  have density_total_pos {n : ℕ} {F : Mat n} (h : Function.Injective F) : 0 < ∫ x, density F x ∂prob n := by
    clear * - jac jac_total n F h prob_inst
    have hj := jac_total h
    have hu : 0 ≤ jac F := abs_nonneg _
    exact lt_of_not_ge fun hc => by linarith [mul_nonpos_of_nonneg_of_nonpos hu hc]

  have ratio_image {n : ℕ} {F : Mat n} {A : Set (S n)} (h : Function.Injective F) (hA : IsCompact A) :
      mass (move F '' A) = (∫ x in A, density F x ∂prob n) / (∫ x, density F x ∂prob n) := by
    clear * - mass_image jac_total density_total_pos n F A h hA prob_inst
    rw [mass_image h hA,eq_div_iff (density_total_pos h).ne',mul_right_comm,jac_total h,one_mul]

  have mass_move_cont {n : ℕ} {A : Set (S n)} {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
      [LocallyCompactSpace X] {f : X → Mat n} (hf : Continuous f)
      (hi : ∀ t, Function.Injective (f t)) (hA : IsCompact A) :
      Continuous (fun t => mass (move (f t) '' A)) := by
    clear * - S prob W image_nz density density_total_pos ratio_image n A X f hf hi hA prob_inst
    have hc : Continuous (Function.uncurry (fun t x => density (f t) x)) := by
      have hx : Continuous (fun z : X × S n => f z.1 (z.2 : W n)) :=
        (hf.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd)
      exact ((hx.norm.pow 2).inv₀ (fun z => pow_ne_zero 2
        (norm_ne_zero_iff.mpr (image_nz (hi z.1) z.2)))).pow (n+1)
    have ht := continuous_parametric_integral_of_continuous (μ := prob n) hc isCompact_univ
    simp only [setIntegral_univ] at ht
    simp only [fun t => ratio_image (hi t) hA]
    exact (continuous_parametric_integral_of_continuous hc hA).div ht
      (fun t => (density_total_pos (hi t)).ne')

  -- The cap distribution bounds the mean squared projection on any set.
  let q {n : ℕ} (e x : S n) : ℝ := ‖inner ℂ (e : W n) (x : W n)‖ ^ 2

  have eq_q {n : ℕ} (e x : S n) : q e x = ‖inner ℂ (e : W n) (x : W n)‖ ^ 2 := rfl

  have q_cont {n : ℕ} (e : S n) : Continuous (q e) := by unfold q; fun_prop

  have q_pos {n : ℕ} (e x : S n) : 0 ≤ q e x := sq_nonneg _

  have q_le {n : ℕ} (e x : S n) : q e x ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (by
      simpa only [sphere_norm,one_mul] using norm_inner_le_norm (𝕜 := ℂ) (e:W n) (x:W n))

  have good_int {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
      [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
      (hf : Continuous f) : Integrable f μ :=
    integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

  have q_base {n : ℕ} (x : S n) : q (basic 0) x = ‖(x : W n) 0‖^2 := by
    clear * - n x prob_inst
    change ‖inner ℂ (EuclideanSpace.single 0 (1:ℂ)) (x : EuclideanSpace ℂ (Fin (n+1)))‖ ^2 = _
    rw [EuclideanSpace.inner_single_left,map_one,one_mul]

  have cap_dist {n : ℕ} (e : S n) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
      mass {x | t < q e x} = (1-t)^n := by
    clear * - S tail norm_split sphere_norm large large_area act act_inner from_basic rotated_measure surf_ne W mass_eq q q_cont q_base n e t ht ht' prob_inst
    have ht₁ : 0 < 1-t := sub_pos.mpr ht'
    let u := t/(1-t)
    have hu : 0 ≤ u := div_nonneg ht ht₁.le
    obtain ⟨g,hg⟩ := from_basic e
    have he (x : S n) : q e (act g x) = ‖(x : W n) 0‖^2 := by
      rw [← hg]
      simpa only [q,act_inner] using q_base x
    have hh : act g ⁻¹' {x | t < q e x} = large n u := by
      ext x
      change t < q e (act g x) ↔ t/(1-t) * ‖tail (x:W n)‖^2 < ‖(x:W n) 0‖^2
      rw [he,div_mul_eq_mul_div,div_lt_iff₀ ht₁]
      have h := norm_split (x:W n)
      rw [sphere_norm] at h
      constructor <;> intro <;> nlinarith [congrArg (fun s : ℝ => t*s) h]
    rw [mass_eq,← rotated_measure g (isOpen_lt continuous_const (q_cont e)).measurableSet,
      hh,large_area _ _ hu,ENNReal.toReal_mul,mul_left_comm,
      inv_mul_cancel₀ (ENNReal.toReal_pos (surf_ne n) (measure_ne_top _ _)).ne',mul_one,
      ENNReal.toReal_ofReal (by positivity),← inv_pow]
    congr 1
    unfold u
    field_simp
    ring

  have q_clip {n : ℕ} (e : S n) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
      ∫ x, max (q e x - (1-r)) 0 ∂prob n = r^(n+1) / ((n:ℝ)+1) := by
    clear * - prob eq_mass q q_cont q_le good_int cap_dist n e r hr hr' prob_inst
    let f := fun x => max (q e x - (1-r)) 0
    have hi : Integrable f (prob n) := good_int (((q_cont e).sub continuous_const).max continuous_const)
    rw [hi.integral_eq_integral_meas_lt (Eventually.of_forall fun _ => le_max_right _ _)]
    let g := fun t : ℝ => (prob n).real {x | t < f x}
    have h (t : ℝ) (ht : t ∈ Ioo 0 r) : g t = (r-t)^n := by
      have he : {x | t < f x} = {x | t+(1-r) < q e x} := by
        ext x
        simp only [f,mem_ofPred_eq,lt_max_iff,not_lt.mpr ht.1.le,or_false,lt_sub_iff_add_lt]
      unfold g
      rw [he,← eq_mass,cap_dist e (by linarith [ht.1]) (by linarith [ht.2])]
      congr 1
      ring
    have htail (t : ℝ) (ht : t ∈ Ioi (0:ℝ) \ Ioo 0 r) : g t = 0 := by
      have ht' : r ≤ t := le_of_not_gt (fun h => ht.2 ⟨ht.1,h⟩)
      have he : {x | t < f x} = ∅ := by
        ext x
        simp only [mem_ofPred_eq,notMem_empty,iff_false,not_lt,f,max_le_iff]
        exact ⟨by linarith [q_le e x],hr.trans ht'⟩
      simp [g,he]
    change (∫ t in Ioi (0:ℝ), g t) = _
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi
        (show Ioo (0:ℝ) r ⊆ Ioi 0 from fun _ h => h.1) (Eventually.of_forall htail),
      setIntegral_congr_fun measurableSet_Ioo h,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hr,intervalIntegral.integral_comp_sub_left
        (fun t : ℝ => t^n) r,sub_self,sub_zero,integral_pow,zero_pow (by omega : n+1 ≠ 0),sub_zero]

  have q_mean {n : ℕ} (e : S n) : (∫ x, q e x ∂prob n) = 1/((n:ℝ)+1) := by
    clear * - q_pos q_clip n e prob_inst
    simpa only [sub_self,sub_zero,max_eq_left (q_pos _ _),one_pow] using
      q_clip e zero_le_one le_rfl

  let root {n : ℕ} (A : Set (S n)) := mass A ^ (n:ℝ)⁻¹

  have eq_root {n : ℕ} (A : Set (S n)) : root A = mass A ^ (n:ℝ)⁻¹ := rfl

  have root_pos {n : ℕ} {A : Set (S n)} (h : 0 < mass A) : 0 < root A := Real.rpow_pos_of_pos h _

  have root_le {n : ℕ} (A : Set (S n)) : root A ≤ 1 :=
    Real.rpow_le_one (mass_nonneg _) (mass_le _) (by positivity)

  have root_pow {n : ℕ} (hn : n ≠ 0) (A : Set (S n)) : (root A)^n = mass A :=
    Real.rpow_inv_natCast_pow (mass_nonneg _) hn

  let mean {n : ℕ} (A : Set (S n)) (f : S n → ℝ) := (∫ x in A, f x ∂prob n) / mass A

  have eq_mean {n : ℕ} (A : Set (S n)) (f : S n → ℝ) : mean A f = (∫ x in A, f x ∂prob n) / mass A := rfl

  have mean_q_bound {n : ℕ} {A : Set (S n)} (hn : n ≠ 0) (h : 0 < mass A) (e : S n) :
      mean A (q e) ≤ 1 - (n:ℝ)/((n:ℝ)+1) * root A := by
    clear * - prob mass q q_cont good_int q_clip root root_pos root_le root_pow eq_mean n A hn h e prob_inst
    let f := fun x => max (q e x - (1-root A)) 0
    have hi : Integrable f (prob n) := good_int (((q_cont e).sub continuous_const).max continuous_const)
    have hu : (∫ x in A, q e x ∂prob n) ≤ ∫ x in A, (1-root A) + f x ∂prob n :=
      integral_mono (good_int (q_cont e)) (integrable_const _ |>.add hi.integrableOn)
        fun x => by unfold f; dsimp; linarith [le_max_left (q e x - (1-root A)) 0]
    rw [integral_add (integrable_const _) hi.integrableOn,setIntegral_const,smul_eq_mul] at hu
    have hv := setIntegral_le_integral hi (Eventually.of_forall fun _ => le_max_right _ _)
      (s := A)
    have hh : (∫ x, f x ∂prob n) = mass A * root A / ((n:ℝ)+1) := by
      rw [q_clip e (root_pos h).le (root_le _),pow_succ,root_pow hn]
    rw [hh] at hv
    rw [eq_mean,div_le_iff₀ h]
    refine hu.trans ((add_le_add le_rfl hv).trans ?_)
    change mass A * _ + _ ≤ _
    apply le_of_eq
    field_simp
    ring

  have root_nonneg {n : ℕ} (A : Set (S n)) : 0 ≤ root A :=
    Real.rpow_nonneg (mass_nonneg _) _

  have root_move_cont {n : ℕ} {A : Set (S n)} {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
      [LocallyCompactSpace X] {f : X → Mat n} (hf : Continuous f)
      (hi : ∀ t, Function.Injective (f t)) (hA : IsCompact A) (hn : n ≠ 0) :
      Continuous (fun t => root (move (f t) '' A)) := by
    clear * - mass_move_cont n A X f hf hi hA hn prob_inst
    exact (mass_move_cont hf hi hA).rpow_const fun _ => Or.inr (by positivity)

  -- A compact pair has a positive lower bound on all cross pairings.
  let Cross {n : ℕ} (A B : Set (S n)) :=
    ∀ x ∈ A, ∀ y ∈ B, inner ℂ (x : W n) (y : W n) ≠ 0

  have separated {n : ℕ} {A B : Set (S n)} (hA : IsCompact A) (hB : IsCompact B) (hc : Cross A B)
      (ha : A.Nonempty) (hb : B.Nonempty) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ A, ∀ y ∈ B, δ ≤ ‖inner ℂ (x : W n) (y : W n)‖ := by
    clear * - S W n A B hA hB hc ha hb prob_inst
    let f := fun p : S n × S n => ‖inner ℂ (p.1:W n) (p.2:W n)‖
    obtain ⟨p,hp,hm⟩ := (hA.prod hB).exists_isMinOn (ha.prod hb)
      (show Continuous f by unfold f; fun_prop).continuousOn
    exact ⟨f p,norm_pos_iff.mpr (hc _ hp.1 _ hp.2),fun x hx y hy =>
      hm (show (x,y) ∈ A ×ˢ B from ⟨hx,hy⟩)⟩

  have thick {n : ℕ} (hn : n ≠ 0) {η : ℝ} (hη : 0 < η) :
      ∃ κ : ℝ, 0 < κ ∧ ∀ C : Set (S n), η ≤ root C →
        ∀ e : S n, ∃ x ∈ C, κ ≤ ‖inner ℂ (e:W n) (x:W n)‖ := by
    clear * - prob eq_mass mass_univ q q_cont cap_dist root_pow n hn η hη prob_inst
    have h : Continuous (fun k : ℝ => 1-(1-k^2)^n) := by fun_prop
    have hv : ∀ᶠ k : ℝ in 𝓝[>] 0, 1-(1-k^2)^n < η^n :=
      h.continuousWithinAt.eventually (gt_mem_nhds (by simp; positivity))
    have hk₀ : ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k := self_mem_nhdsWithin
    have hk₁ : ∀ᶠ k : ℝ in 𝓝[>] 0, k < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
    obtain ⟨κ,hκ,hκ',he⟩ := (hk₀.and (hk₁.and hv)).exists
    change 0 < κ at hκ
    change κ < 1 at hκ'
    refine ⟨κ,hκ,fun C hC e => ?_⟩
    by_contra! hh
    have hsub : C ⊆ {x | κ^2 < q e x}ᶜ := by
      intro x hx
      exact not_lt.mpr (pow_le_pow_left₀ (norm_nonneg _) (hh _ hx).le _)
    have hm := measureReal_mono (μ := prob n) hsub
    rw [measureReal_compl (isOpen_lt continuous_const (q_cont e)).measurableSet,
      ← eq_mass,← eq_mass,← eq_mass,mass_univ,cap_dist e (sq_nonneg _) (by nlinarith)] at hm
    have hm' := pow_le_pow_left₀ hη.le hC n
    rw [root_pow hn] at hm'
    exact (not_lt_of_ge (hm'.trans hm)) he

  have norm_dual {n : ℕ} {F G : Mat n} (h : Dual F G) (x y : S n) :
      ‖inner ℂ (x:W n) (y:W n)‖ = ‖F x‖ * ‖G y‖ *
        ‖inner ℂ (move F x : W n) (move G y : W n)‖ := by
    clear * - W Dual_swap Dual_inj recover n F G h x y prob_inst
    have he := h (x:W n) (y:W n)
    conv_lhs at he =>
      arg 2
      rw [← recover (Dual_inj h) x]
    conv_lhs at he =>
      arg 3
      rw [← recover (Dual_inj (Dual_swap h)) y]
    rw [← he,inner_smul_left_eq_smul,inner_smul_right_eq_smul,norm_smul,norm_smul,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (norm_nonneg _),mul_assoc]

  have norm_dual_le {n : ℕ} {F G : Mat n} (h : Dual F G) (x y : S n) :
      ‖inner ℂ (x:W n) (y:W n)‖ ≤ ‖F x‖ * ‖G y‖ := by
    clear * - n F G h x y prob_inst
    rw [← h]
    exact norm_inner_le_norm _ _

  have norm_invert {n : ℕ} {F G : Mat n} (h : Dual F G) (x : S n) : 1 ≤ ‖F x‖ * ‖G x‖ := by
    clear * - sphere_norm norm_dual_le n F G h x prob_inst
    have hv := norm_dual_le h x x
    rw [inner_self_eq_norm_sq_to_K,sphere_norm] at hv
    simpa using hv

  have prod_bound {n : ℕ} {A B : Set (S n)} (hn : n ≠ 0) {η : ℝ} (hη : 0 < η) (hA : IsCompact A) (hB : IsCompact B)
      (hc : Cross A B) (ha : A.Nonempty) (hb : B.Nonempty) :
      ∃ R : ℝ, 1 ≤ R ∧ ∀ F G : Mat n, Dual F G →
        η ≤ root (move F '' A) → η ≤ root (move G '' B) →
          ∀ z w : S n, ‖F z‖ * ‖G w‖ ≤ R := by
    clear * - sphere_norm G W Dual_swap move separated thick norm_dual norm_dual_le n A B hn η hη hA hB hc ha hb prob_inst
    obtain ⟨δ,hδ,hd⟩ := separated hA hB hc ha hb
    obtain ⟨κ,hκ,hk⟩ := thick hn hη
    refine ⟨max 1 (1 / (κ^2*δ)),le_max_left _ _,?_⟩
    intro F G h h₁ h₂ z w
    obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := hk _ h₁ (move G w)
    obtain ⟨_,⟨y,hy,rfl⟩,hf⟩ := hk _ h₂ (move F z)
    have hu : ‖G w‖*‖F x‖*κ ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
      rw [← norm_dual (Dual_swap h)]
      simpa only [sphere_norm,one_mul] using norm_inner_le_norm (𝕜 := ℂ) (w:W n) (x:W n)
    have hv : ‖F z‖*‖G y‖*κ ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans ?_
      rw [← norm_dual h]
      simpa only [sphere_norm,one_mul] using norm_inner_le_norm (𝕜 := ℂ) (z:W n) (y:W n)
    apply le_max_of_le_right
    rw [le_div_iff₀ (by positivity)]
    have hxy := (hd x hx y hy).trans (norm_dual_le h x y)
    calc
      _ ≤ ‖F z‖ * ‖G w‖ * (κ^2 * (‖F x‖ * ‖G y‖)) := by gcongr
      _ = (‖G w‖*‖F x‖*κ)*(‖F z‖*‖G y‖*κ) := by ring
      _ ≤ 1 := mul_le_one₀ hu (by positivity) hv

  -- Perturb the objective by the logarithms of two squared norms.
  let signal {n : ℕ} (F : Mat n) (x : S n) := Real.log (‖F x‖^2)

  have eq_signal {n : ℕ} (F : Mat n) (x : S n) : signal F x = Real.log (‖F x‖^2) := rfl

  let gain {n : ℕ} (A B : Set (S n)) (z w : S n) (ε : ℝ) (F G : Mat n) :=
    root (move F '' A) + root (move G '' B) + ε * (signal F z + signal G w)

  have eq_gain {n : ℕ} (A B : Set (S n)) (z w : S n) (ε : ℝ) (F G : Mat n) : gain A B z w ε F G =
    root (move F '' A) + root (move G '' B) + ε * (signal F z + signal G w) := rfl

  have signal_cont {n : ℕ} {X : Type} [TopologicalSpace X] {f : X → Mat n}
      (hf : Continuous f) (hi : ∀ t, Function.Injective (f t)) (z : S n) :
      Continuous (fun t => signal (f t) z) :=
    (((hf.clm_apply continuous_const).norm.pow 2).log fun t =>
      pow_ne_zero _ (norm_ne_zero_iff.mpr (image_nz (hi t) z)))

  have signal_comp {n : ℕ} {F : Mat n} {L : Mat n} (hf : Function.Injective F) (hl : Function.Injective L)
      (z : S n) :
      signal (L.comp F) z = signal L (move F z) + signal F z := by
    clear * - image_nz move recover eq_signal n F L hf hl z prob_inst
    have he : L (F z) = ‖F z‖ • L (move F z) := by
      rw [← LinearMapClass.map_smul_of_tower, recover hf]
    have hn := norm_pos_iff.mpr (image_nz hf z)
    have hn' := norm_pos_iff.mpr (image_nz hl (move F z))
    rw [eq_signal,eq_signal,eq_signal,ContinuousLinearMap.comp_apply,he,norm_smul,Real.norm_eq_abs,
      abs_of_pos hn,mul_pow,Real.log_mul (by positivity) (by positivity),add_comm]

  have signal_id {n : ℕ} (z : S n) : signal 1 z = 0 := by
    clear * - W n z prob_inst
    change Real.log (‖(z:W n)‖^2) = _
    simp

  have gain_id {n : ℕ} (A B : Set (S n)) (z w : S n) (ε : ℝ) :
      gain A B z w ε 1 1 = root A + root B := by simp [gain,move_id,signal_id]

  let box (n : ℕ) (R : ℝ) : Set (Duo n) :=
    (closedBall 0 R ×ˢ closedBall 0 R) ∩ {p | Dual p.1 p.2}

  have box_compact (n : ℕ) (R : ℝ) : IsCompact (box n R) := by
    clear * - Dual n R prob_inst
    apply ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
    simp only [Dual,ofPred_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun v =>
      isClosed_eq (by fun_prop) continuous_const

  have box_id (n : ℕ) {R : ℝ} (hR : 1 ≤ R) : ((1,1) : Duo n) ∈ box n R := by
    clear * - Mat dual_id n R hR prob_inst
    have h : (1 : Mat n) ∈ closedBall (0:Mat n) R := by
      rwa [mem_closedBall,dist_zero_right,norm_one]
    exact ⟨⟨h,h⟩,dual_id⟩

  have box_signal {n : ℕ} {F G : Mat n} {R : ℝ} (h : (F,G) ∈ box n R) (z w : S n) :
      signal F z + signal G w ≤ 2 * Real.log (R^2) := by
    clear * - sphere_norm G Dual_swap Dual_inj image_nz n F R h z w prob_inst
    have hu : ‖F‖ ≤ R := by simpa using h.1.1
    have hv : ‖G‖ ≤ R := by simpa using h.1.2
    have ha : ‖F z‖ ≤ R := (F.le_opNorm _).trans (by rw [sphere_norm,mul_one]; exact hu)
    have hb : ‖G w‖ ≤ R := (G.le_opNorm _).trans (by rw [sphere_norm,mul_one]; exact hv)
    rw [two_mul]
    exact add_le_add
      (Real.log_le_log (pow_pos (norm_pos_iff.mpr (image_nz (Dual_inj h.2) z)) 2)
        (pow_le_pow_left₀ (norm_nonneg _) ha _))
      (Real.log_le_log (pow_pos (norm_pos_iff.mpr (image_nz (Dual_inj (Dual_swap h.2)) w)) 2)
        (pow_le_pow_left₀ (norm_nonneg _) hb _))

  have rescale_gain {n : ℕ} {F G : Mat n} (A B : Set (S n)) (z : S n) (ε : ℝ) {R : ℝ}
      (hr : 1 ≤ R) (h : Dual F G) (hb : ∀ x y : S n, ‖F x‖ * ‖G y‖ ≤ R) :
      ∃ p ∈ box n R, gain A B z z ε p.1 p.2 = gain A B z z ε F G := by
    clear * - S G Dual Dual_swap Dual_inj image_nz move_scale norm_invert eq_signal gain eq_gain n F A B z ε R hr h hb prob_inst
    let a := ‖F z‖
    have ha : 0 < a := norm_pos_iff.mpr (image_nz (Dual_inj h) z)
    have hg : 0 < ‖G z‖ := norm_pos_iff.mpr (image_nz (Dual_inj (Dual_swap h)) z)
    have hr' : 0 ≤ R := zero_le_one.trans hr
    have h₁ : ‖a⁻¹ • F‖ ≤ R := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm hr'
      intro x hx
      let y : S n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
      rw [_root_.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),
        inv_mul_le_iff₀ ha]
      apply le_of_mul_le_mul_right _ hg
      change ‖F y‖ * _ ≤ _
      exact (hb y z).trans (by
        rw [mul_right_comm a _ _]
        exact le_mul_of_one_le_left hr' (norm_invert h z))
    have h₂ : ‖a • G‖ ≤ R := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm hr'
      intro x hx
      rw [_root_.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
      exact hb z ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    have hd : Dual (a⁻¹ • F) (a • G) := by
      intro x y
      rw [_root_.smul_apply,_root_.smul_apply,inner_smul_left_eq_smul,
        inner_smul_right_eq_smul,inv_smul_smul₀ ha.ne',h]
    refine ⟨(a⁻¹ • F,a • G),⟨⟨by simpa using h₁,by simpa using h₂⟩,hd⟩,?_⟩
    change gain A B z z ε (a⁻¹ • F) (a • G) = _
    rw [eq_gain,eq_gain,move_scale (Dual_inj h) (inv_pos.mpr ha),move_scale (Dual_inj (Dual_swap h)) ha]
    have hu : ‖(a⁻¹ • F) z‖ = 1 := by
      rw [_root_.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
      exact inv_mul_cancel₀ ha.ne'
    rw [eq_signal,eq_signal,eq_signal,eq_signal,hu,_root_.smul_apply,norm_smul,Real.norm_eq_abs,
      abs_of_pos ha,mul_pow,Real.log_mul (pow_ne_zero _ ha.ne') (pow_ne_zero _ hg.ne'),
      one_pow,Real.log_one,zero_add]

  have gain_cont {n : ℕ} {A B : Set (S n)} {X : Type} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
      {f g : X → Mat n} (hf : Continuous f) (hg : Continuous g)
      (hd : ∀ t, Dual (f t) (g t)) (hA : IsCompact A) (hB : IsCompact B)
      (hn : n ≠ 0) (z : S n) (ε : ℝ) :
      Continuous (fun p : X => gain A B z z ε (f p) (g p)) := by
    clear * - Dual_swap Dual_inj root_move_cont signal_cont n A B X f g hf hg hd hA hB hn z ε prob_inst
    have hi (p) : Function.Injective (f p) := (Dual_inj (hd p))
    have hj (p) : Function.Injective (g p) := (Dual_inj (Dual_swap (hd p)))
    exact ((root_move_cont hf hi hA hn).add (root_move_cont hg hj hB hn)).add
      (continuous_const.mul ((signal_cont hf hi z).add (signal_cont hg hj z)))

  have gain_max {n : ℕ} {A B : Set (S n)} {R : ℝ} (hr : 1 ≤ R) (hA : IsCompact A) (hB : IsCompact B)
      (hn : n ≠ 0) (z : S n) (ε : ℝ) :
      ∃ p ∈ box n R, ∀ p' ∈ box n R, gain A B z z ε p'.1 p'.2 ≤ gain A B z z ε p.1 p.2 := by
    clear * - Duo gain box box_compact box_id gain_cont n A B R hr hA hB hn z ε prob_inst
    let _ : CompactSpace (box n R) := isCompact_iff_compactSpace.mp (box_compact n R)
    have hc : ContinuousOn (fun p : Duo n => gain A B z z ε p.1 p.2) (box n R) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact gain_cont (f := fun p : box n R => p.val.1) (g := fun p => p.val.2)
        continuous_subtype_val.fst continuous_subtype_val.snd (fun p => p.property.2) hA hB hn z ε
    exact (box_compact n R).exists_isMaxOn ⟨_,box_id _ hr⟩ hc

  let Peak {n : ℕ} (A B : Set (S n)) (z w : S n) (ε : ℝ) :=
    ∀ (L R : ℝ → Mat n), Continuous L → Continuous R →
      L 0 = 1 → R 0 = 1 → (∀ t, Dual (L t) (R t)) →
      IsLocalMax (fun t => gain A B z w ε (L t) (R t)) 0

  have gain_comp {n : ℕ} {F G : Mat n} {L R : Mat n} (h : Dual F G) (hl : Dual L R) (A B : Set (S n))
      (z : S n) (ε : ℝ) :
      gain A B z z ε (L.comp F) (R.comp G) =
      gain (move F '' A) (move G '' B) (move F z) (move G z) ε L R +
        ε * (signal F z + signal G z) := by
    clear * - G Dual_swap Dual_inj move move_prod eq_gain signal_comp n F L R h hl A B z ε prob_inst
    have h₁ : move (L.comp F) = move L ∘ move F := funext (move_prod (Dual_inj h) (Dual_inj hl))
    have h₂ : move (R.comp G) = move R ∘ move G := funext (move_prod (Dual_inj (Dual_swap h)) (Dual_inj (Dual_swap hl)))
    rw [eq_gain,eq_gain,h₁,h₂,Set.image_comp,Set.image_comp,signal_comp (Dual_inj h) (Dual_inj hl),
      signal_comp (Dual_inj (Dual_swap h)) (Dual_inj (Dual_swap hl))]
    ring

  have gain_peak {n : ℕ} {F G : Mat n} {A B : Set (S n)} (hn : n ≠ 0) (hA : IsCompact A) (hB : IsCompact B)
      {η R : ℝ} (hr : 1 ≤ R)
      (hrb : ∀ F G : Mat n, Dual F G → η ≤ root (move F '' A) →
        η ≤ root (move G '' B) → ∀ z w : S n, ‖F z‖ * ‖G w‖ ≤ R)
      (h : Dual F G) (ht : 1+η < root (move F '' A) + root (move G '' B))
      (z : S n) (ε : ℝ)
      (hm : ∀ p ∈ box n R, gain A B z z ε p.1 p.2 ≤ gain A B z z ε F G) :
      Peak (move F '' A) (move G '' B) (move F z) (move G z) ε := by
    clear * - G Dual_swap Dual_inj Dual_prod move move_cont move_prod move_id root root_le root_move_cont gain_id rescale_gain gain_comp n F A B hn hA hB η R hr hrb h ht z ε hm prob_inst
    intro L K hl hk hl₀ hk₀ he
    let C := move F '' A
    let D := move G '' B
    have hc : Continuous (fun t => root (move (L t) '' C) + root (move (K t) '' D)) :=
      (root_move_cont hl (fun t => (Dual_inj (he t))) (hA.image (move_cont (Dual_inj h))) hn).add
        (root_move_cont hk (fun t => (Dual_inj (Dual_swap (he t)))) (hB.image (move_cont (Dual_inj (Dual_swap h)))) hn)
    have hv : ∀ᶠ t in 𝓝 (0:ℝ), 1+η < root (move (L t) '' C) + root (move (K t) '' D) :=
      hc.continuousAt.eventually (lt_mem_nhds (by simpa [hl₀,hk₀,move_id,C,D] using ht))
    filter_upwards [hv] with t hv
    have h₁ : move ((L t).comp F) '' A = move (L t) '' C := by
      rw [show move ((L t).comp F) = move (L t) ∘ move F from
        funext (move_prod (Dual_inj h) (Dual_inj (he t))),Set.image_comp]
    have h₂ : move ((K t).comp G) '' B = move (K t) '' D := by
      rw [show move ((K t).comp G) = move (K t) ∘ move G from
        funext (move_prod (Dual_inj (Dual_swap h)) (Dual_inj (Dual_swap (he t)))),Set.image_comp]
    have hp := Dual_prod h (he t)
    obtain ⟨p,hp',he'⟩ := rescale_gain A B z ε hr hp (hrb _ _ hp
      (by rw [h₁]; linarith [root_le (move (K t) '' D)])
      (by rw [h₂]; linarith [root_le (move (L t) '' C)]))
    have hu := hm p hp'
    rw [he',gain_comp h (he t)] at hu
    rw [hl₀,hk₀,gain_id]
    exact le_of_add_le_add_right hu

  have exists_peak {n : ℕ} {A B : Set (S n)} (hn : n ≠ 0) (hA : IsCompact A) (hB : IsCompact B)
      (hc : Cross A B) (hbad : 1 < root A + root B) :
      ∃ η : ℝ, 0 < η ∧ ∀ ξ : ℝ, 0 < ξ →
        ∃ (C D : Set (S n)) (z w : S n) (ε : ℝ), IsCompact C ∧ IsCompact D ∧
          1+η < root C + root D ∧ 0 < ε ∧ ε < ξ ∧ Peak C D z w ε := by
    clear * - S G basic mass Dual Dual_swap Dual_inj move move_cont root root_le prod_bound gain eq_gain gain_id box_id box_signal gain_max gain_peak n A B hn hA hB hc hbad prob_inst
    let η := (root A + root B - 1)/3
    have hη : 0 < η := by unfold η; linarith
    have hn' : 0 < (n:ℝ) := by positivity
    have he : root (∅ : Set (S n)) = 0 := by simp [root,mass,hn]
    have ha : A.Nonempty := nonempty_iff_ne_empty.mpr (by
      intro hae; rw [hae,he] at hbad; linarith [root_le B])
    have hb : B.Nonempty := nonempty_iff_ne_empty.mpr (by
      intro hbe; rw [hbe,he] at hbad; linarith [root_le A])
    obtain ⟨R,hR,hr⟩ := prod_bound hn hη hA hB hc ha hb
    refine ⟨η,hη,?_⟩
    intro ξ hξ
    have h₀ : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    have h₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < ξ := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hξ)
    have h₂ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * (2 * Real.log (R^2)) < η :=
      (show Continuous (fun t : ℝ => t * (2 * Real.log (R^2))) by fun_prop).continuousWithinAt.eventually
        (gt_mem_nhds (by simpa using hη))
    obtain ⟨ε,hε,hξ',hε'⟩ := (h₀.and (h₁.and h₂)).exists
    let u := basic (0 : Fin (n+1))
    obtain ⟨⟨F,G⟩,hp,hm⟩ := gain_max hR hA hB hn u ε
    have hd : Dual F G := hp.2
    have ht : 1+η < root (move F '' A) + root (move G '' B) := by
      have hi := hm (1,1) (box_id n hR)
      change gain A B u u ε 1 1 ≤ gain A B u u ε F G at hi
      rw [gain_id,eq_gain] at hi
      have hj := mul_le_mul_of_nonneg_left (box_signal hp u u) hε.le
      unfold η at *
      linarith
    exact ⟨_,_,_,_,ε,hA.image (move_cont (Dual_inj hd)),hB.image (move_cont (Dual_inj (Dual_swap hd))),ht,hε,hξ',
      gain_peak hn hA hB hR hr hd ht u ε hm⟩

  -- Record values and two derivatives at zero for the maximum test.
  let Jet (f : ℝ → ℝ) (a b c : ℝ) :=
    f 0 = a ∧ ∃ g : ℝ → ℝ, g 0 = b ∧
      (∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (g t) t) ∧ HasDerivAt g c 0

  have Jet_der {f : ℝ → ℝ} {a b c : ℝ} (hf : Jet f a b c) : HasDerivAt f b 0 := by
    clear * - f a b c hf prob_inst
    obtain ⟨_,u,rfl,hu,_⟩ := hf
    exact hu.self_of_nhds

  have Jet_sec {f : ℝ → ℝ} {a b c : ℝ} (hf : Jet f a b c) : HasDerivAt (deriv f) c 0 := by
    clear * - f a b c hf prob_inst
    obtain ⟨_,u,_,hu,hd⟩ := hf
    exact hd.congr_of_eventuallyEq (hu.mono fun t ht => ht.deriv)

  have Jet_peak {f : ℝ → ℝ} {a b c : ℝ} (hf : Jet f a b c) (hm : IsLocalMax f 0) : b = 0 ∧ c ≤ 0 := by
    clear * - Jet_der Jet_sec f a b c hf hm prob_inst
    have hb := hm.hasDerivAt_eq_zero (Jet_der hf)
    refine ⟨hb,le_of_not_gt fun hc => ?_⟩
    have hs := isLocalMin_of_deriv_deriv_pos (f := f) (x₀ := 0)
      (by rwa [(Jet_sec hf).deriv]) ((Jet_der hf).deriv.trans hb) (Jet_der hf).continuousAt
    have he : f =ᶠ[𝓝 (0:ℝ)] fun _ => f 0 := by
      filter_upwards [hm,hs] with t ht hu using le_antisymm ht hu
    have hv := (Jet_sec hf).congr_of_eventuallyEq he.deriv.symm
    simp only [deriv_const'] at hv
    exact hc.ne ((hasDerivAt_const _ _).unique hv)

  have Jet_congr {f g : ℝ → ℝ} {a b c : ℝ} (hf : Jet f a b c) (hfg : g =ᶠ[𝓝 (0:ℝ)] f) : Jet g a b c := by
    clear * - f g a b c hf hfg prob_inst
    obtain ⟨ha,u,hb,hu,hd⟩ := hf
    exact ⟨hfg.eq_of_nhds.trans ha,u,hb,(hu.and hfg.eventuallyEq_nhds).mono
      fun _ ht => ht.1.congr_of_eventuallyEq ht.2,hd⟩

  have Jet_add {f g : ℝ → ℝ} {a b c d e h : ℝ} (hf : Jet f a b c) (hg : Jet g d e h) :
      Jet (fun t => f t + g t) (a+d) (b+e) (c+h) := by
    clear * - f g a b c d e h hf hg prob_inst
    obtain ⟨ha,u,hb,hu,hd⟩ := hf
    obtain ⟨ha',v,hb',hv,hd'⟩ := hg
    exact ⟨congrArg₂ (·+·) ha ha',fun t => u t + v t,congrArg₂ (·+·) hb hb',
      (hu.and hv).mono fun _ ht => ht.1.add ht.2,hd.add hd'⟩

  have Jet_sub {f g : ℝ → ℝ} {a b c d e h : ℝ} (hf : Jet f a b c) (hg : Jet g d e h) :
      Jet (fun t => f t - g t) (a-d) (b-e) (c-h) := by
    clear * - f g a b c d e h hf hg prob_inst
    obtain ⟨ha,u,hb,hu,hd⟩ := hf
    obtain ⟨ha',v,hb',hv,hd'⟩ := hg
    exact ⟨congrArg₂ (·-·) ha ha',fun t => u t - v t,congrArg₂ (·-·) hb hb',
      (hu.and hv).mono fun _ ht => ht.1.sub ht.2,hd.sub hd'⟩

  have Jet_scale {f : ℝ → ℝ} {a b c : ℝ} (hf : Jet f a b c) (r : ℝ) :
      Jet (fun t => r * f t) (r*a) (r*b) (r*c) := by
    clear * - f a b c hf r prob_inst
    obtain ⟨ha,u,hb,hu,hd⟩ := hf
    exact ⟨congrArg (r*·) ha,fun t => r * u t,congrArg (r*·) hb,
      hu.mono fun _ ht => ht.const_mul _,hd.const_mul _⟩

  have Jet_log {f : ℝ → ℝ} {a b c : ℝ} (hf : Jet f a b c) (ha : 0 < a) :
      Jet (fun t => Real.log (f t)) (Real.log a) (b/a) (c/a - (b/a)^2) := by
    clear * - Jet_der f a b c hf ha prob_inst
    have hd := (Jet_der hf)
    obtain ⟨he,u,hb,hu,hc⟩ := hf
    have hn : f 0 ≠ 0 := he.trans_ne ha.ne'
    refine ⟨congrArg Real.log he,fun t => u t / f t,by simp only [hb,he],?_,?_⟩
    · exact (hu.and (hd.continuousAt.eventually_ne hn)).mono fun _ ht => ht.1.log ht.2
    · convert! hc.fun_div hd hn using 1
      rw [hb,he]
      field_simp

  have Jet_exp {f : ℝ → ℝ} {a b c : ℝ} (hf : Jet f a b c) :
      Jet (fun t => Real.exp (f t)) (Real.exp a) (Real.exp a*b) (Real.exp a*(c+b^2)) := by
    clear * - Jet_der f a b c hf prob_inst
    have hd := (Jet_der hf)
    obtain ⟨he,u,hb,hu,hc⟩ := hf
    refine ⟨congrArg Real.exp he,fun t => Real.exp (f t) * u t,by simp only [hb,he],
      hu.mono fun _ ht => ht.exp,?_⟩
    convert! hd.exp.fun_mul hc using 1
    rw [he,hb]
    ring

  have diff_integral {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
      {f g : ℝ → X → ℝ} (hf : Continuous (Function.uncurry f))
      (hg : Continuous (Function.uncurry g))
      (hd : ∀ t x, HasDerivAt (fun s => f s x) (g t x) t) (t : ℝ) :
      HasDerivAt (fun s => ∫ x, f s x ∂μ) (∫ x, g t x ∂μ) t := by
    clear * - good_int X μ f g hf hg hd t prob_inst
    have hc (s : ℝ) : Continuous (f s) := hf.comp (continuous_const.prodMk continuous_id)
    have hc' (s : ℝ) : Continuous (g s) := hg.comp (continuous_const.prodMk continuous_id)
    obtain ⟨C,hC⟩ := ((isCompact_closedBall t 1).prod (isCompact_univ (X := X))).exists_bound_of_continuousOn
      hg.continuousOn
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := f) (F' := g) (bound := fun _ => C) (μ := μ)
      (closedBall_mem_nhds t zero_lt_one)
      (Eventually.of_forall fun s => (hc s).aestronglyMeasurable)
      (good_int (hc t)) (hc' t).aestronglyMeasurable
      (Eventually.of_forall fun x s hs => hC (s,x) ⟨hs,mem_univ _⟩)
      (integrable_const _) (Eventually.of_forall fun x s _ => hd s x)).2

  let quad (n : ℕ) (h k : S n → ℝ) (x : S n) :=
    ((n:ℝ)+2)*(h x)^2 - k x

  -- Differentiate image masses under the integral along dual paths.
  let Motion {n : ℕ} (L : ℝ → Mat n) (h k : S n → ℝ) : Prop :=
    Continuous L ∧
    L 0 = 1 ∧
    (∀ t, Function.Injective (L t)) ∧
    ∃ u v : ℝ → S n → ℝ, Continuous (Function.uncurry u) ∧
      Continuous (Function.uncurry v) ∧ u 0 = h ∧ v 0 = k ∧
      (∀ (t : ℝ) (x : S n), HasDerivAt (fun s => ‖L s (x:W n)‖^2) (u t x) t) ∧
      ∀ t x, HasDerivAt (fun s => u s x) (v t x) t

  have Motion_hc {n : ℕ} {L : ℝ → Mat n} {h k : S n → ℝ} (hl : Motion L h k) : Continuous h := by
    clear * - n L h k hl prob_inst
    obtain ⟨u,_,hu,_,rfl,_⟩ := hl.2.2.2
    exact hu.comp (continuous_const.prodMk continuous_id)

  have Motion_kc {n : ℕ} {L : ℝ → Mat n} {h k : S n → ℝ} (hl : Motion L h k) : Continuous k := by
    clear * - n L h k hl prob_inst
    obtain ⟨_,v,_,hv,_,rfl,_⟩ := hl.2.2.2
    exact hv.comp (continuous_const.prodMk continuous_id)

  have Motion_qc {n : ℕ} {L : ℝ → Mat n} {h k : S n → ℝ} (hl : Motion L h k) : Continuous (quad n h k) :=
    (continuous_const.mul ((Motion_hc hl).pow 2)).sub (Motion_kc hl)

  have Motion_log {n : ℕ} {L : ℝ → Mat n} {h k : S n → ℝ} (hl : Motion L h k) (z : S n) :
      Jet (fun t => signal (L t) z) 0 (h z) (k z-(h z)^2) := by
    clear * - sphere_norm W signal Jet Jet_log n L h k hl z prob_inst
    obtain ⟨u,v,_,_,rfl,rfl,hu,hv⟩ := hl.2.2.2
    have hj : Jet (fun t => ‖L t (z:W n)‖^2) 1 (u 0 z) (v 0 z) :=
      ⟨by change ‖L 0 (z:W n)‖^2 = 1; rw [hl.2.1,one_apply_eq_self,sphere_norm,one_pow],fun t => u t z,rfl,Eventually.of_forall fun t => hu t z,hv 0 z⟩
    clear_value Jet
    simpa only [signal,Real.log_one,div_one] using Jet_log hj zero_lt_one

  let weight {n : ℕ} (L : ℝ → Mat n) (A : Set (S n)) (t : ℝ) := ∫ x in A, density (L t) x ∂prob n

  have Motion_int {n : ℕ} {L : ℝ → Mat n} {h k : S n → ℝ} (hl : Motion L h k) (A : Set (S n)) :
      Jet (weight L A) (mass A)
        (∫ x in A, -((n:ℝ)+1) * h x ∂prob n)
        (∫ x in A, ((n:ℝ)+1) * quad n h k x ∂prob n) := by
    clear * - S sphere_norm prob mass W image_nz density diff_integral quad weight n L h k hl A prob_inst
    obtain ⟨u,v,hu,hv,hu₀,hv₀,hu',hv'⟩ := hl.2.2.2
    let d := (n:ℝ)+1
    let N (t : ℝ) (x : S n) := ‖L t (x:W n)‖^2
    have hn (t x) : 0 < N t x := pow_pos (norm_pos_iff.mpr (image_nz (hl.2.2.1 t) x)) 2
    have hn' : Continuous (Function.uncurry N) := by
      have hc := hl.1
      unfold N Function.uncurry
      fun_prop
    have hr (p : ℝ) : Continuous (Function.uncurry fun t x => N t x ^ p) :=
      hn'.rpow_const fun z => Or.inl (hn z.1 z.2).ne'
    let U := fun t x => u t x * (-d) * N t x ^ (-d - 1)
    let T := fun t x => v t x * (-d) * N t x ^ (-d - 1) +
        u t x * (-d) * (u t x * (-d - 1) * N t x ^ (-d - 1 - 1))
    have hU : Continuous (Function.uncurry U) :=
      (hu.mul continuous_const).mul (hr _)
    have hT : Continuous (Function.uncurry T) :=
      ((hv.mul continuous_const).mul (hr _)).add
        ((hu.mul continuous_const).mul ((hu.mul continuous_const).mul (hr _)))
    have hd (t : ℝ) (x : S n) : HasDerivAt (fun s => N s x ^ (-d)) (U t x) t :=
      (hu' t x).rpow_const (Or.inl (hn t x).ne')
    have hd' (t : ℝ) (x : S n) : HasDerivAt (fun s => U s x) (T t x) t :=
      ((hv' t x).mul_const (-d)).fun_mul ((hu' t x).rpow_const (Or.inl (hn t x).ne'))
    have hq : weight L A = fun t => ∫ x in A, N t x ^ (-d) ∂prob n := by
      funext t
      unfold weight
      have he (x : S n) : density (L t) x = N t x ^ (-d) := by
        rw [Real.rpow_neg (hn t x).le, show d = ((n+1:ℕ):ℝ) by simp [d],Real.rpow_natCast]
        exact inv_pow _ _
      simp only [he]
    have hz (x : S n) : N 0 x = 1 := by
      unfold N
      rw [hl.2.1,one_apply_eq_self,sphere_norm,one_pow]
    have h₂ : ∀ x, T 0 x = ((n:ℝ)+1) * quad n h k x := by
      intro x
      simp only [T,hz,hu₀,hv₀,Real.one_rpow,d,quad]
      ring
    rw [hq]
    refine ⟨?_,fun t => ∫ x in A, U t x ∂prob n,?_,Eventually.of_forall
      (diff_integral (hr (-d)) hU hd),?_⟩
    · simp only [hz,Real.one_rpow,setIntegral_const,smul_eq_mul,mul_one,mass]
    · simp only [U,hz,hu₀,Real.one_rpow,mul_one,d]
      exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    · have he := diff_integral (μ := (prob n).restrict A) hU hT hd' 0
      simp only [h₂] at he
      exact he

  let d (n : ℕ) : ℝ := (n:ℝ)+1

  have eq_d (n : ℕ) : d n = (n:ℝ)+1 := rfl

  let factor (n : ℕ) := d n / n

  have eq_factor (n : ℕ) : factor n = d n / n := rfl

  let slope {n : ℕ} (A : Set (S n)) (h : S n → ℝ) := mean A h - mean univ h

  have eq_slope {n : ℕ} (A : Set (S n)) (h : S n → ℝ) : slope A h = mean A h - mean univ h := rfl

  let curve {n : ℕ} (A : Set (S n)) (h k : S n → ℝ) :=
    mean A (quad n h k) - mean univ (quad n h k) -
      d n * ((mean A h)^2 - (mean univ h)^2) + factor n * (slope A h)^2

  have eq_curve {n : ℕ} (A : Set (S n)) (h k : S n → ℝ) : curve A h k =
    mean A (quad n h k) - mean univ (quad n h k) -
      d n * ((mean A h)^2 - (mean univ h)^2) + factor n * (slope A h)^2 := rfl

  have Motion_log_weight {n : ℕ} {A : Set (S n)} {L : ℝ → Mat n} {h k : S n → ℝ} (hl : Motion L h k) (ha : 0 < mass A) :
      Jet (fun t => Real.log (weight L A t)) (Real.log (mass A))
        (-d n * mean A h) (d n * (mean A (quad n h k) - d n * (mean A h)^2)) := by
    clear * - mean Jet_log Motion_int d n A L h k hl ha prob_inst
    have he := Jet_log (Motion_int hl A) ha
    simp only [integral_const_mul] at he
    convert! he using 1
    · unfold d mean
      ring
    · unfold d mean
      ring

  have Motion_root_jet {n : ℕ} {A : Set (S n)} {L : ℝ → Mat n} {h k : S n → ℝ} (hl : Motion L h k) (hA : IsCompact A) (ha : 0 < mass A) :
      Jet (fun t => root (move (L t) '' A)) (root A)
        (-factor n * root A * slope A h)
        (factor n * root A * curve A h k) := by
    clear * - S mass move mass_univ ratio_image root eq_root Jet Jet_der Jet_congr Jet_sub Jet_scale Jet_exp weight Motion_int factor slope curve Motion_log_weight n A L h k hl hA ha prob_inst
    have hu : 0 < mass (univ : Set (S n)) := by rw [mass_univ]; exact zero_lt_one
    have hw : ∀ᶠ t in 𝓝 (0:ℝ), 0 < weight L A t :=
      (Jet_der (Motion_int hl A)).continuousAt.eventually (lt_mem_nhds (by rwa [(Motion_int hl A).1]))
    have hw' : ∀ᶠ t in 𝓝 (0:ℝ), 0 < weight L univ t :=
      (Jet_der (Motion_int hl univ)).continuousAt.eventually (lt_mem_nhds (by rwa [(Motion_int hl univ).1]))
    clear_value Jet
    have he := Jet_exp (Jet_scale (Jet_sub (Motion_log_weight hl ha) (Motion_log_weight hl hu)) ((n:ℝ)⁻¹))
    have hr : Real.exp ((n:ℝ)⁻¹ * (Real.log (mass A) - Real.log (mass (univ : Set (S n))))) =
        root A := by
      rw [mass_univ,Real.log_one,sub_zero,mul_comm,eq_root,Real.rpow_def_of_pos ha]
    rw [hr] at he
    have hg : (fun t => root (move (L t) '' A)) =ᶠ[𝓝 (0:ℝ)]
        fun t => Real.exp ((n:ℝ)⁻¹ * (Real.log (weight L A t) - Real.log (weight L univ t))) := by
      filter_upwards [hw,hw'] with t hp hq
      have ht : mass (move (L t) '' A) = weight L A t / weight L univ t := by
        simp only [ratio_image (hl.2.2.1 t) hA,weight,setIntegral_univ]
      rw [eq_root,ht,Real.rpow_def_of_pos (div_pos hp hq),Real.log_div hp.ne' hq.ne',mul_comm]
    convert! Jet_congr he hg using 1
    · unfold factor slope; ring
    · unfold factor curve slope factor; ring

  have factor_pos {n : ℕ} (hn : n ≠ 0) : 0 < factor n := by unfold factor d; positivity

  let accel {n : ℕ} (A : Set (S n)) (h k : S n → ℝ) (z : S n) (ε : ℝ) :=
    factor n * root A * curve A h k + ε * (k z - (h z)^2)

  have Peak_test {n : ℕ} {A B : Set (S n)} {L R : ℝ → Mat n} {h k p j : S n → ℝ} {ε : ℝ} {z w : S n} (peak : Peak A B z w ε)
      (hA : IsCompact A) (hB : IsCompact B) (ha : 0 < mass A) (hb : 0 < mass B)
      (hl : Motion L h k) (hr : Motion R p j) (hd : ∀ t, Dual (L t) (R t)) :
      factor n * (root A * slope A h + root B * slope B p) = ε * (h z + p w) ∧
      accel A h k z ε + accel B p j w ε ≤ 0 := by
    clear * - Jet Jet_peak Jet_add Jet_scale Motion_log Motion_root_jet accel n A B L R h k p j ε z w peak hA hB ha hb hl hr hd prob_inst
    clear_value Jet
    have hg := Jet_add (Jet_add (Motion_root_jet hl hA ha) (Motion_root_jet hr hB hb))
      (Jet_scale (Jet_add (Motion_log hl z) (Motion_log hr w)) ε)
    obtain ⟨h₁,h₂⟩ := Jet_peak hg (peak L R hl.1 hr.1 hl.2.1 hr.2.1 hd)
    constructor
    · linarith only [h₁]
    · unfold accel
      linarith only [h₂]

  -- Test stretches and shears in mutually perpendicular directions.
  let dir {n : ℕ} (e v x : S n) : ℝ :=
    2 * (inner ℂ (v:W n) (x:W n) * inner ℂ (x:W n) (e:W n)).re

  have eq_dir {n : ℕ} (e v x : S n) : dir e v x =
    2 * (inner ℂ (v:W n) (x:W n) * inner ℂ (x:W n) (e:W n)).re := rfl

  have dir_sym {n : ℕ} (e v : S n) : dir v e = dir e v := by
    clear * - W eq_dir n e v prob_inst
    funext x
    rw [eq_dir,eq_dir,← Complex.conj_re,map_mul,inner_conj_symm,inner_conj_symm,mul_comm (inner ℂ (x:W n) (e:W n))]

  have dir_cont {n : ℕ} (e v : S n) : Continuous (dir e v) := by unfold dir; fun_prop

  have dir_abs {n : ℕ} (e v x : S n) : |dir e v x| ≤ 2 := by
    clear * - sphere_norm W eq_dir n e v x prob_inst
    rw [eq_dir,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine mul_le_of_le_one_right (by norm_num) ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_mul]
    exact mul_le_one₀ (by simpa only [sphere_norm,one_mul] using norm_inner_le_norm (𝕜 := ℂ) (v:W n) (x:W n)) (norm_nonneg _)
      (by simpa only [sphere_norm,one_mul] using norm_inner_le_norm (𝕜 := ℂ) (x:W n) (e:W n))

  have dir_self {n : ℕ} (e : S n) : dir e e = fun x => 2 * q e x := by
    clear * - W eq_q eq_dir n e prob_inst
    funext x
    have he : inner ℂ (x:W n) (e:W n) = conj (inner ℂ (e:W n) (x:W n)) :=
      (inner_conj_symm _ _).symm
    rw [eq_dir,eq_q,he,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]

  let shear {n : ℕ} (e v : S n) (t : ℝ) : Mat n :=
    1 + t • rankOne ℂ (e:W n) (v:W n)

  have shear_apply {n : ℕ} (e v : S n) (t : ℝ) (x : W n) :
      shear e v t x = x + (t:ℂ) • (inner ℂ (v:W n) x • (e:W n)) := by
    clear * - shear n e v t x prob_inst
    simp only [shear,_root_.add_apply,_root_.smul_apply,
      one_apply_eq_self]
    rfl

  have shear_dual {n : ℕ} (e v : S n) {t s : ℝ}
      (h : (t:ℂ)+s+t*s*inner ℂ (e:W n) (v:W n) = 0) :
      Dual (shear e v t) (shear v e s) := by
    clear * - W shear_apply n e v t s h prob_inst
    intro x y
    rw [shear_apply,shear_apply,inner_add_left,inner_add_right,inner_add_right,
      inner_smul_left,inner_smul_left,inner_smul_left,inner_smul_left,
      inner_smul_right,inner_smul_right,inner_smul_right,inner_smul_right,
      Complex.conj_ofReal,inner_conj_symm]
    linear_combination (inner ℂ x (v:W n)) * (inner ℂ (e:W n) y) * h

  have shear_norm {n : ℕ} (e v x : S n) (t : ℝ) :
      ‖shear e v t x‖^2 = 1 + t * dir e v x + t^2 * q v x := by
    clear * - sphere_norm eq_q eq_dir shear_apply n e v x t prob_inst
    rw [shear_apply,norm_add_sq (𝕜 := ℂ),sphere_norm,norm_smul,norm_smul,sphere_norm,
      inner_smul_right,inner_smul_right,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    change _ + 2 * ((t:ℂ) * _).re + _ = _
    rw [Complex.re_ofReal_mul,eq_dir,eq_q]
    ring

  have shear_cont {n : ℕ} (e v : S n) : Continuous (shear e v) := by unfold shear; fun_prop

  have shear_zero {n : ℕ} (e v : S n) : shear e v 0 = 1 := by simp [shear]

  let Orth {n : ℕ} (e v : S n) := inner ℂ (e:W n) (v:W n) = 0

  have Orth_symm {n : ℕ} {e v : S n} (he : Orth e v) : Orth v e := by
    clear * - Orth n e v he prob_inst
    unfold Orth at *
    rw [← inner_conj_symm,he,map_zero]

  have dual_shear {n : ℕ} {e v : S n} (he : Orth e v) (t : ℝ) :
      Dual (shear e v t) (shear v e (-t)) :=
    shear_dual _ _ (by rw [show inner ℂ (e:W n) (v:W n) = _ from he]; simp)

  let scale {n : ℕ} (e : S n) (t : ℝ) := shear e e (Real.exp t - 1)

  have eq_scale {n : ℕ} (e : S n) (t : ℝ) : scale e t = shear e e (Real.exp t - 1) := rfl

  have dual_scale {n : ℕ} (e : S n) (t : ℝ) : Dual (scale e t) (scale e (-t)) := by
    clear * - sphere_norm shear_dual n e t prob_inst
    apply shear_dual
    rw [inner_self_eq_norm_sq_to_K,sphere_norm,Real.exp_neg]
    push_cast
    have h : (Real.exp t:ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos t).ne'
    field_simp
    ring

  have scale_norm {n : ℕ} (e x : S n) (t : ℝ) :
      ‖scale e t x‖^2 = 1 + (Real.exp (2*t)-1) * q e x := by
    clear * - dir_self shear_norm eq_scale n e x t prob_inst
    rw [eq_scale,shear_norm,dir_self,two_mul,Real.exp_add]
    ring

  have Motion_reverse {n : ℕ} {L : ℝ → Mat n} {h k : S n → ℝ} (hl : Motion L h k) : Motion (fun t => L (-t)) (-h) k := by
    clear * - S n L h k hl prob_inst
    refine ⟨hl.1.comp continuous_neg,by simp [hl.2.1],fun t => hl.2.2.1 (-t),?_⟩
    obtain ⟨u,v,hu,hv,hu₀,hv₀,hu',hv'⟩ := hl.2.2.2
    have hc : Continuous (fun p : ℝ × S n => (-p.1,p.2)) := by fun_prop
    refine ⟨fun t x => -u (-t) x, fun t x => v (-t) x,(hu.comp hc).neg,hv.comp hc,
      by ext; simp [hu₀],by ext; simp [hv₀],?_,?_⟩
    · intro t x
      simpa only [mul_neg,mul_one] using!
        (hu' (-t) x).comp t (hasDerivAt_id' t).neg
    · intro t x
      simpa only [mul_neg,mul_one,neg_neg] using!
        ((hv' (-t) x).comp t (hasDerivAt_id' t).neg).neg

  let twice {n : ℕ} (e : S n) (x : S n) := 2 * q e x

  let four {n : ℕ} (e : S n) (x : S n) := 4 * q e x

  have motion_shear {n : ℕ} {e v : S n} (he : Orth e v) :
      Motion (shear e v) (dir e v) (twice v) := by
    clear * - Dual_inj q q_cont dir dir_cont shear_norm shear_cont shear_zero dual_shear twice n e v he prob_inst
    refine ⟨shear_cont e v,shear_zero e v,fun t => (Dual_inj (dual_shear he t)),?_⟩
    have hq := q_cont v
    have hh := dir_cont e v
    refine ⟨fun t x => dir e v x + 2*t*q v x,fun _ => twice v,?_,?_,?_,rfl,?_,?_⟩
    · unfold Function.uncurry; fun_prop
    · unfold Function.uncurry twice; fun_prop
    · ext; simp
    · intro t x
      simp only [shear_norm]
      have h := (((hasDerivAt_id' t).mul_const (dir e v x)).const_add 1).add
        (((hasDerivAt_id' t).fun_pow 2).mul_const (q v x))
      simpa using! h
    · intro t x
      have h := (((hasDerivAt_id' t).const_mul 2).mul_const (q v x)).const_add (dir e v x)
      simpa [twice] using h

  have motion_scale {n : ℕ} (e : S n) : Motion (scale e) (twice e) (four e) := by
    clear * - Dual_inj q q_cont shear_cont shear_zero eq_scale dual_scale scale_norm twice four n e prob_inst
    refine ⟨(shear_cont e e).comp (Real.continuous_exp.sub continuous_const),
      by rw [eq_scale,Real.exp_zero,sub_self,shear_zero],fun t => (Dual_inj (dual_scale e t)),?_⟩
    have hq := q_cont e
    refine ⟨fun t x => 2 * Real.exp (2*t) * q e x,fun t x => 4 * Real.exp (2*t) * q e x,
      ?_,?_,?_,?_,?_,?_⟩
    · unfold Function.uncurry; fun_prop
    · unfold Function.uncurry; fun_prop
    · ext; simp [twice]
    · ext; simp [four]
    · intro t x
      simp only [scale_norm]
      have h := ((((hasDerivAt_id' t).const_mul 2).exp.sub_const 1).mul_const (q e x)).const_add 1
      simpa [mul_comm] using h
    · intro t x
      convert! (((hasDerivAt_id' t).const_mul 2).exp.const_mul 2).mul_const (q e x) using 1
      ring

  have mean_add {n : ℕ} (A : Set (S n)) {f g : S n → ℝ} (hf : Continuous f) (hg : Continuous g) :
      mean A (fun x => f x + g x) = mean A f + mean A g := by
    clear * - good_int mean n A f g hf hg prob_inst
    unfold mean
    rw [integral_add (good_int hf) (good_int hg),add_div]

  have mean_sub {n : ℕ} (A : Set (S n)) {f g : S n → ℝ} (hf : Continuous f) (hg : Continuous g) :
      mean A (fun x => f x - g x) = mean A f - mean A g := by
    clear * - good_int mean n A f g hf hg prob_inst
    unfold mean
    rw [integral_sub (good_int hf) (good_int hg),sub_div]

  have mean_cmul {n : ℕ} (A : Set (S n)) (r : ℝ) (f : S n → ℝ) :
      mean A (fun x => r*f x) = r * mean A f := by
    clear * - eq_mean n A r f prob_inst
    rw [eq_mean,eq_mean,integral_const_mul,mul_div_assoc]

  have mean_const {n : ℕ} {A : Set (S n)} (ha : 0 < mass A) (c : ℝ) : mean A (fun _ => c) = c := by
    clear * - mass eq_mean n A ha c prob_inst
    rw [eq_mean,setIntegral_const,smul_eq_mul]
    change mass A * c / mass A = _
    exact mul_div_cancel_left₀ _ ha.ne'

  have mean_sum {n : ℕ} {ι : Type} [Fintype ι] (A : Set (S n)) {f : ι → S n → ℝ}
      (hf : ∀ i, Continuous (f i)) :
      mean A (fun x => ∑ i, f i x) = ∑ i, mean A (f i) := by
    clear * - good_int mean n ι A f hf prob_inst
    unfold mean
    rw [integral_finsetSum _ (fun i _ => good_int (hf i)),Finset.sum_div]

  have mean_neg {n : ℕ} (A : Set (S n)) (f : S n → ℝ) : mean A (-f) = -mean A f := by
    clear * - mean n A f prob_inst
    simp only [mean,Pi.neg_apply,integral_neg,neg_div]

  have mean_univ {n : ℕ} (e : S n) : mean univ (q e) = 1/d n := by
    clear * - mass_univ q_mean eq_mean eq_d n e prob_inst
    rw [eq_mean,setIntegral_univ,mass_univ,div_one,q_mean,eq_d]

  have accel_neg {n : ℕ} (A : Set (S n)) (h k : S n → ℝ) (z : S n) (ε : ℝ) :
      accel A (-h) k z ε = accel A h k z ε := by
    clear * - quad slope curve accel mean_neg n A h k z ε prob_inst
    have he : quad n (-h) k = quad n h k := by funext x; simp [quad]
    simp only [accel,curve,he,slope,mean_neg,Pi.neg_apply,neg_sq]
    ring

  have curve_pair {n : ℕ} (A : Set (S n)) (h f g : S n → ℝ)
      (hh : Continuous h) (hf : Continuous f) (hg : Continuous g) :
      curve A h (fun x => 2*f x) + curve A h (fun x => 2*g x) =
        2 * curve A h (fun x => f x + g x) := by
    clear * - S mean quad curve mean_add mean_cmul n A h f g hh hf hg prob_inst
    have he (C : Set (S n)) : mean C (quad n h (fun x => 2*f x)) +
        mean C (quad n h (fun x => 2*g x)) = 2 * mean C (quad n h (fun x => f x + g x)) := by
      rw [← mean_add C (by unfold quad; fun_prop) (by unfold quad; fun_prop),← mean_cmul]
      congr 1
      ext x
      unfold quad
      ring
    unfold curve
    linear_combination he A - he univ

  have accel_pair {n : ℕ} (A : Set (S n)) (h : S n → ℝ) (hh : Continuous h) (e v z : S n) (ε : ℝ) :
      accel A h (twice e) z ε + accel A h (twice v) z ε =
        2 * accel A h (fun x => q e x + q v x) z ε := by
    clear * - q q_cont root factor accel twice curve_pair n A h hh e v z ε prob_inst
    have hv := curve_pair A h (q e) (q v) hh (q_cont e) (q_cont v)
    unfold accel twice
    linear_combination (factor n * root A) * hv

  have circle_dir {n : ℕ} {e v : S n} (he : Orth e v) (t : ℝ) :
      ∃ y : S n, ∀ x, (1+t^2) * q y x = q e x + t * dir e v x + t^2 * q v x := by
    clear * - S sphere_norm W q eq_q eq_dir n e v he t prob_inst
    let u : W n := (e:W n) + (t:ℂ) • (v:W n)
    have hu : ‖u‖^2 = 1+t^2 := by
      unfold u
      rw [norm_add_sq (𝕜 := ℂ),inner_smul_right,show inner ℂ (e:W n) (v:W n) = 0 from he,
        mul_zero,map_zero,norm_smul,sphere_norm,sphere_norm,Complex.norm_real,
        Real.norm_eq_abs,mul_one,sq_abs]
      ring
    have hn : u ≠ 0 := by
      intro hh
      rw [hh,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)] at hu
      linarith [sq_nonneg t]
    let y : S n := ⟨NormedSpace.normalize u,by rw [mem_sphere,dist_zero_right,norm_normalize hn]⟩
    have hy : ‖u‖ • (y:W n) = u := smul_inv_smul₀ (norm_ne_zero_iff.mpr hn) _
    refine ⟨y,fun x => ?_⟩
    have hq : (1+t^2) * q y x = ‖inner ℂ u (x:W n)‖^2 := by
      rw [← hu,eq_q,← mul_pow,← abs_of_nonneg (norm_nonneg u),← Real.norm_eq_abs,
        ← norm_smul,← inner_smul_left_eq_smul,hy]
    rw [hq]
    unfold u
    rw [inner_add_left,inner_smul_left,Complex.conj_ofReal,norm_add_sq (𝕜 := ℂ),
      RCLike.inner_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    change _ + 2 * ((t:ℂ) * _ * conj _).re + _ = _
    rw [mul_assoc (t:ℂ),inner_conj_symm,Complex.re_ofReal_mul,eq_dir,eq_q,eq_q]
    ring

  have mean_circle {n : ℕ} {e v : S n} (he : Orth e v) (t : ℝ) :
      ∃ y : S n, ∀ C : Set (S n), (1+t^2) * mean C (q y) =
        mean C (q e) + t * mean C (dir e v) + t^2 * mean C (q v) := by
    clear * - q q_cont mean dir dir_cont mean_add mean_cmul circle_dir n e v he t prob_inst
    obtain ⟨y,hy⟩ := circle_dir he t
    refine ⟨y,fun C => ?_⟩
    have ht : Continuous (fun x => t * dir e v x) := continuous_const.mul (dir_cont e v)
    have hh : Continuous (fun x => q e x + t * dir e v x) := (q_cont e).add ht
    have hu : Continuous (fun x => t^2 * q v x) := continuous_const.mul (q_cont v)
    rw [← mean_cmul,← mean_cmul C t,← mean_cmul C (t^2),
      ← mean_add C (q_cont e) ht,← mean_add C hh hu]
    exact congrArg (mean C) (funext hy)

  have mean_dir {n : ℕ} {e v : S n} (he : Orth e v) : mean univ (dir e v) = 0 := by
    clear * - mean_univ mean_circle n e v he prob_inst
    obtain ⟨y,hy⟩ := mean_circle he 1
    have h := hy univ
    rw [mean_univ,mean_univ,mean_univ] at h
    linarith

  have sum_q {n : ℕ} (x : S n) : ∑ i : Fin (n+1), q (basic i) x = 1 := by
    clear * - sphere_norm basic W q n x prob_inst
    have hi (i : Fin (n+1)) : q (basic i) x = ‖(x : W n) i‖^2 := by
      change ‖inner ℂ (EuclideanSpace.single i (1:ℂ)) (x : EuclideanSpace ℂ (Fin (n+1)))‖ ^2 = _
      rw [EuclideanSpace.inner_single_left,map_one,one_mul]
    simp_rw [hi]
    rw [← EuclideanSpace.norm_sq_eq,sphere_norm,one_pow]

  have mean_q_sum {n : ℕ} (A : Set (S n)) (ha : 0 < mass A) :
      ∑ i : Fin (n+1), mean A (q (basic i)) = 1 := by
    clear * - basic q q_cont mean_const mean_sum sum_q n A ha prob_inst
    rw [← mean_sum A (f := fun i => q (basic i)) (fun i => q_cont _)]
    simp only [sum_q,mean_const ha]

  have mean_q_cont {n : ℕ} (A : Set (S n)) : Continuous (fun e => mean A (q e)) := by
    clear * - S prob mass q n A prob_inst
    have hh : Continuous (Function.uncurry (fun e x : S n => q e x)) := by
      unfold Function.uncurry q; fun_prop
    have hi := continuous_parametric_integral_of_continuous (μ := (prob n).restrict A) hh isCompact_univ
    simp only [setIntegral_univ] at hi
    exact hi.div_const (mass A)

  let field {n : ℕ} (A B : Set (S n)) (e : S n) :=
    root A * mean A (q e) + root B * mean B (q e)

  -- Choose a pole maximizing the weighted sum of two directional means.
  let TopDir {n : ℕ} (A B : Set (S n)) (e : S n) :=
    (root A + root B) / d n ≤ field A B e ∧
      ∀ v : S n, Orth e v → root A * mean A (dir e v) + root B * mean B (dir e v) = 0

  have top_exists {n : ℕ} (A B : Set (S n)) (ha : 0 < mass A) (hb : 0 < mass B) :
      ∃ e, TopDir A B e := by
    clear * - S basic root mean d dir mean_circle mean_q_sum mean_q_cont field n A B ha hb prob_inst
    have hc : Continuous (field A B) := (continuous_const.mul (mean_q_cont A)).add
      (continuous_const.mul (mean_q_cont B))
    obtain ⟨e,_,he⟩ := isCompact_univ.exists_isMaxOn ⟨basic 0,mem_univ _⟩ hc.continuousOn
    have hm (v : S n) : field A B v ≤ field A B e := he (mem_univ _)
    refine ⟨e,?_,?_⟩
    · have h : ∑ i : Fin (n+1), field A B (basic i) ≤ ∑ _ : Fin (n+1), field A B e :=
        Finset.sum_le_sum fun i _ => hm _
      unfold field at h
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,mean_q_sum A ha,
        mean_q_sum B hb,mul_one,mul_one,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
      rw [div_le_iff₀ (by unfold d; positivity),mul_comm]
      exact h
    intro v hv
    let u := root A * mean A (dir e v) + root B * mean B (dir e v)
    let b := field A B v - field A B e
    have hl : IsLocalMax (fun t : ℝ => t*u + t^2*b) 0 := by
      refine Eventually.of_forall fun t => ?_
      obtain ⟨y,hy⟩ := mean_circle hv t
      have h : (1+t^2)*field A B y ≤ (1+t^2)*field A B e :=
        mul_le_mul_of_nonneg_left (hm y) (by positivity)
      change t*u + t^2*b ≤ 0*u + 0^2*b
      unfold u b field
      unfold field at h
      linarith only [h,congrArg (root A * ·) (hy A),congrArg (root B * ·) (hy B)]
    have hd := ((hasDerivAt_id' (0:ℝ)).mul_const u).fun_add
      (((hasDerivAt_id' (0:ℝ)).fun_pow 2).mul_const b)
    simpa [u] using hl.hasDerivAt_eq_zero hd

  let turn {n : ℕ} (v : S n) : S n :=
    ⟨Complex.I • (v : W n), by
      rw [mem_sphere,dist_zero_right,norm_smul,Complex.norm_I,sphere_norm,one_mul]⟩

  have eq_turn {n : ℕ} (v : S n) : turn v =
    ⟨Complex.I • (v : W n), by
      rw [mem_sphere,dist_zero_right,norm_smul,Complex.norm_I,sphere_norm,one_mul]⟩ := rfl

  have Orth_turn_right {n : ℕ} {e v : S n} (he : Orth e v) : Orth e (turn v) := by
    clear * - W n e v he prob_inst
    change inner ℂ (e:W n) (Complex.I • (v:W n)) = 0
    rw [inner_smul_right,show inner ℂ (e:W n) (v:W n) = 0 from he,mul_zero]

  have q_turn {n : ℕ} (v : S n) : q (turn v) = q v := by
    clear * - eq_q eq_turn n v prob_inst
    ext x
    rw [eq_q,eq_q,eq_turn,inner_smul_left,norm_mul,Complex.norm_conj,Complex.norm_I,one_mul]

  have dir_pair_sq {n : ℕ} (e v x : S n) :
      dir e v x ^2 + dir e (turn v) x ^2 = 4 * q e x * q v x := by
    clear * - W q dir eq_dir turn eq_turn n e v x prob_inst
    let w := inner ℂ (v:W n) (x:W n) * inner ℂ (x:W n) (e:W n)
    have h : dir e (turn v) x = 2 * w.im := by
      rw [eq_dir,eq_turn,inner_smul_left,mul_assoc,Complex.conj_I]
      change 2 * (-Complex.I * w).re = _
      simp
    have hm : ‖w‖^2 = q v x * q e x := by
      unfold w q
      rw [norm_mul,mul_pow,norm_inner_symm (𝕜 := ℂ) (x:W n) (e:W n)]
    rw [h]
    change (2*w.re)^2 + (2*w.im)^2 = _
    calc
      _ = 4*‖w‖^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
      _ = _ := by rw [hm]; ring

  have axes {n : ℕ} (e : S n) : ∃ v : Fin n → S n,
      (∀ i, Orth e (v i)) ∧ ∀ x : S n, (∑ i, q (v i) x) = 1 - q e x := by
    clear * - act act_mul act_one act_inner basic basic_orth from_basic q eq_q Orth sum_q n e prob_inst
    obtain ⟨g,rfl⟩ := from_basic e
    refine ⟨fun i => act g (basic i.succ),fun i => ?_,fun x => ?_⟩
    · unfold Orth
      rw [act_inner]
      exact basic_orth (Fin.succ_ne_zero _).symm
    · have ht (i : Fin (n+1)) : q (act g (basic i)) x = q (basic i) (act g⁻¹ x) := by
        rw [eq_q,eq_q,← act_inner g (basic i) (act g⁻¹ x),← act_mul,mul_inv_cancel,act_one]
      simp_rw [ht]
      have hh := sum_q (act g⁻¹ x)
      rw [Fin.sum_univ_succ] at hh
      linarith

  let Idx (n : ℕ) := Fin n × Bool

  -- Pair each perpendicular basis direction with its multiple by i.
  let Fan {n : ℕ} (e : S n) (v : Idx n → S n) : Prop :=
    (∀ i, Orth e (v i)) ∧
    (∀ x, ∑ i, q (v i) x = 2*(1-q e x)) ∧
    ∀ x, ∑ i, dir e (v i) x ^2 = 4*q e x*(1-q e x)

  have fan_exists {n : ℕ} (e : S n) : ∃ v, Fan e v := by
    clear * - q dir turn Orth_turn_right q_turn dir_pair_sq axes Idx n e prob_inst
    obtain ⟨u,hu,hs⟩ := axes e
    let v := fun i : Idx n => if i.2 then turn (u i.1) else u i.1
    refine ⟨v,⟨?_,?_,?_⟩⟩
    · rintro ⟨i,b⟩
      cases b
      · exact hu i
      · exact Orth_turn_right (hu i)
    · intro x
      rw [Fintype.sum_prod_type]
      have he (i : Fin n) : (∑ b, q (v (i,b)) x) = 2*q (u i) x := by
        rw [Fintype.sum_bool]
        change q (turn (u i)) x + q (u i) x = _
        rw [q_turn,two_mul]
      simp_rw [he]
      rw [← Finset.mul_sum,hs]
    · intro x
      rw [Fintype.sum_prod_type]
      have he (i : Fin n) : (∑ b, dir e (v (i,b)) x^2) = 4*q e x*q (u i) x := by
        rw [Fintype.sum_bool,add_comm]
        exact dir_pair_sq _ _ _
      simp_rw [he]
      rw [← Finset.mul_sum,hs]

  let mix {n : ℕ} (e v : S n) (x : S n) := q e x + q v x

  have mix_cont {n : ℕ} (e v : S n) : Continuous (mix e v) := (q_cont _).add (q_cont _)

  have dim_pos (n : ℕ) : 0 < d n := by unfold d; positivity

  have idx_card (n : ℕ) : Fintype.card (Idx n) = n*2 := by simp [Idx]

  have Fan_mix_sum {n : ℕ} {e : S n} {v : Idx n → S n} (hv : Fan e v) (x : S n) :
      ∑ i, mix e (v i) x = 2 * ((n:ℝ)-1) * q e x + 2 := by
    clear * - mix idx_card n e v hv x prob_inst
    unfold mix
    rw [Finset.sum_add_distrib,hv.2.1,Finset.sum_const,Finset.card_univ,idx_card,nsmul_eq_mul]
    push_cast
    ring

  have Fan_bar_sum {n : ℕ} {e : S n} {v : Idx n → S n} (hv : Fan e v) (x : S n) :
      (four e x - (twice e x)^2) +
      (∑ i, (mix e (v i) x - (dir e (v i) x)^2)) = 2 + 2*((n:ℝ)-1)*q e x := by
    clear * - twice four Fan_mix_sum n e v hv x prob_inst
    rw [Finset.sum_sub_distrib,(Fan_mix_sum hv),hv.2.2]
    unfold four twice
    ring

  have Fan_quad_sum {n : ℕ} {e : S n} {v : Idx n → S n} (hv : Fan e v) (x : S n) :
      quad n (twice e) (four e) x + ∑ i, quad n (dir e (v i)) (mix e (v i)) x =
        2*(d n + 2)*q e x - 2 := by
    clear * - quad d twice four Fan_mix_sum n e v hv x prob_inst
    unfold quad
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,(Fan_mix_sum hv),hv.2.2]
    unfold four twice d
    ring

  have Fan_mean_sum {n : ℕ} {A : Set (S n)} {e : S n} {v : Idx n → S n} (hv : Fan e v) (ha : 0 < mass A) :
      mean A (quad n (twice e) (four e)) +
        (∑ i, mean A (quad n (dir e (v i)) (mix e (v i)))) =
        2*(d n + 2)*mean A (q e) - 2 := by
    clear * - q q_cont quad Motion_qc d dir dir_cont twice four motion_scale mean_add mean_sub mean_cmul mean_const mean_sum mix mix_cont Fan_quad_sum n A e v hv ha prob_inst
    let f := fun i => quad n (dir e (v i)) (mix e (v i))
    have hc (i) : Continuous (f i) :=
      (continuous_const.mul ((dir_cont _ _).pow 2)).sub (mix_cont _ _)
    rw [← mean_sum A hc,← mean_add A (Motion_qc (motion_scale e))
      (continuous_finsetSum _ fun i _ => hc i)]
    have hh : (fun x => quad n (twice e) (four e) x + ∑ i, f i x) =
        (fun x => 2*(d n+2)*q e x - 2) := funext (Fan_quad_sum hv)
    have hc' : Continuous (fun x => 2*(d n+2)*q e x) := continuous_const.mul (q_cont e)
    rw [hh,mean_sub A hc' continuous_const,mean_cmul,
      mean_const ha]

  have Peak_axis {n : ℕ} {A B : Set (S n)} {z w : S n} {ε : ℝ} (peak : Peak A B z w ε)
      (hA : IsCompact A) (hB : IsCompact B) (ha : 0 < mass A) (hb : 0 < mass B) (e : S n) :
      factor n * (root A * (mean A (q e) - 1 / d n) - root B * (mean B (q e) - 1 / d n)) =
        ε * (q e z - q e w) ∧
      accel A (twice e) (four e) z ε + accel B (twice e) (four e) w ε ≤ 0 := by
    clear * - S q mean slope Peak_test dual_scale Motion_reverse twice motion_scale mean_cmul mean_neg mean_univ accel_neg n A B z w ε peak hA hB ha hb e prob_inst
    obtain ⟨h₁,h₂⟩ := Peak_test peak hA hB ha hb (motion_scale e) (Motion_reverse (motion_scale e)) (dual_scale e)
    rw [accel_neg] at h₂
    refine ⟨?_,h₂⟩
    have hh (C : Set (S n)) : mean C (twice e) = 2*mean C (q e) := mean_cmul _ _ _
    simp only [slope,mean_neg,Pi.neg_apply,twice,hh,mean_univ] at h₁
    linarith only [h₁]

  have Peak_plane {n : ℕ} {A B : Set (S n)} {z w : S n} {ε : ℝ} (peak : Peak A B z w ε)
      (hA : IsCompact A) (hB : IsCompact B) (ha : 0 < mass A) (hb : 0 < mass B)
      {e u : S n} (ho : Orth e u) :
      factor n * (root A * mean A (dir e u) - root B * mean B (dir e u)) =
        ε * (dir e u z - dir e u w) ∧
      accel A (dir e u) (mix e u) z ε + accel B (dir e u) (mix e u) w ε ≤ 0 := by
    clear * - slope Peak_test dir dir_sym dir_cont Orth_symm dual_shear Motion_reverse motion_shear mean_neg accel_neg accel_pair mean_dir mix n A B z w ε peak hA hB ha hb e u ho prob_inst
    obtain ⟨h₁,h₂⟩ := Peak_test peak hA hB ha hb (motion_shear ho) (Motion_reverse (motion_shear (Orth_symm ho)))
      (dual_shear ho)
    have h₃ := (Peak_test peak hA hB ha hb (motion_shear (Orth_symm ho)) (Motion_reverse (motion_shear ho))
      (dual_shear (Orth_symm ho))).2
    rw [accel_neg,dir_sym e u] at h₂ h₃
    constructor
    · rw [dir_sym e u] at h₁
      simp only [slope,mean_neg,Pi.neg_apply,mean_dir ho] at h₁
      linarith only [h₁]
    · have hx := accel_pair A (dir e u) (dir_cont e u) e u z ε
      have hy := accel_pair B (dir e u) (dir_cont e u) e u w ε
      unfold mix
      linarith only [h₂,h₃,hx,hy]

  -- Add one stretch and both orders of the shears with equal half weights.
  let total {n : ℕ} (A : Set (S n)) (e : S n) (v : Idx n → S n) (z : S n) (ε : ℝ) :=
    accel A (twice e) (four e) z ε + ∑ i, accel A (dir e (v i)) (mix e (v i)) z ε

  have eq_total {n : ℕ} (A : Set (S n)) (e : S n) (v : Idx n → S n) (z : S n) (ε : ℝ) : total A e v z ε =
    accel A (twice e) (four e) z ε + ∑ i, accel A (dir e (v i)) (mix e (v i)) z ε := rfl

  have Peak_total_le {n : ℕ} {A B : Set (S n)} {e : S n} {v : Idx n → S n} {z w : S n} {ε : ℝ} (peak : Peak A B z w ε)
      (hA : IsCompact A) (hB : IsCompact B) (ha : 0 < mass A) (hb : 0 < mass B)
      (hv : Fan e v) : total A e v z ε + total B e v w ε ≤ 0 := by
    clear * - Peak_axis Peak_plane eq_total n A B e v z w ε peak hA hB ha hb hv prob_inst
    rw [eq_total,eq_total,add_add_add_comm,← Finset.sum_add_distrib]
    exact add_nonpos (Peak_axis peak hA hB ha hb _).2 (Finset.sum_nonpos fun i _ =>
      (Peak_plane peak hA hB ha hb (hv.1 i)).2)

  let shift {n : ℕ} (A : Set (S n)) (e : S n) := mean A (q e) - 1/d n

  have eq_shift {n : ℕ} (A : Set (S n)) (e : S n) : shift A e = mean A (q e) - 1/d n := rfl

  let cost (n : ℕ) := d n - factor n

  have eq_cost (n : ℕ) : cost n = d n - factor n := rfl

  let crossSq {n : ℕ} (A : Set (S n)) (e : S n) (v : Idx n → S n) :=
    ∑ i, (mean A (dir e (v i)))^2

  have eq_crossSq {n : ℕ} (A : Set (S n)) (e : S n) (v : Idx n → S n) : crossSq A e v =
    ∑ i, (mean A (dir e (v i)))^2 := rfl

  have cost_mul {n : ℕ} (hn : n ≠ 0) : cost n * ((n:ℝ) / d n) = (n:ℝ)-1 := by
    clear * - factor dim_pos cost n hn prob_inst
    have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    have hd := dim_pos n
    unfold cost factor
    field_simp

  have cost_pos {n : ℕ} (hn : 2 ≤ n) : 0 < cost n := by
    clear * - d dim_pos cost cost_mul n hn prob_inst
    have h : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact pos_of_mul_pos_left (by rw [cost_mul (by omega : n ≠ 0)]; linarith :
        0 < cost n * ((n:ℝ)/d n)) (div_nonneg (Nat.cast_nonneg n) (dim_pos n).le)

  have factor_ge {n : ℕ} (hn : n ≠ 0) : 1 ≤ factor n := by
    clear * - eq_d eq_factor n hn prob_inst
    rw [eq_factor,le_div_iff₀ (by positivity),eq_d]
    linarith

  have shift_bound {n : ℕ} {A : Set (S n)} (hn : n ≠ 0) (ha : 0 < mass A) (e : S n) :
      shift A e ≤ ((n:ℝ) / d n) * (1-root A) := by
    clear * - mean_q_bound d shift n A hn ha e prob_inst
    unfold shift d
    refine (sub_le_sub (mean_q_bound hn ha e) le_rfl).trans ?_
    apply le_of_eq
    field_simp
    ring

  have curve_mix {n : ℕ} {e u : S n} (ho : Orth e u) (A : Set (S n)) :
      curve A (dir e u) (mix e u) =
      mean A (quad n (dir e u) (mix e u)) - mean univ (quad n (dir e u) (mix e u)) -
        cost n * (mean A (dir e u))^2 := by
    clear * - eq_slope eq_curve mean_dir eq_cost n e u ho A prob_inst
    rw [eq_curve,eq_slope,mean_dir ho,eq_cost]
    ring

  have Fan_curve_sum {n : ℕ} {A : Set (S n)} {e : S n} {v : Idx n → S n} (hv : Fan e v) (ha : 0 < mass A) :
      curve A (twice e) (four e) +
        (∑ i, curve A (dir e (v i)) (mix e (v i))) =
      2*((n:ℝ)-1)*shift A e - 4*cost n*(shift A e)^2 - cost n*crossSq A e v := by
    clear * - S mass mass_univ q mean d eq_slope eq_curve twice mean_cmul mean_univ dim_pos Fan_mean_sum eq_shift eq_cost eq_crossSq curve_mix n A e v hv ha prob_inst
    have hu : 0 < mass (univ : Set (S n)) := by rw [mass_univ]; norm_num
    have he := (Fan_mean_sum hv) ha
    have he' := (Fan_mean_sum hv) hu
    simp_rw [fun i => curve_mix (hv.1 i) A]
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      eq_sub_of_add_eq' he,eq_sub_of_add_eq' he',eq_curve,eq_slope,mean_univ]
    have hh (C : Set (S n)) : mean C (twice e) = 2*mean C (q e) :=
      mean_cmul _ _ _
    rw [hh,hh,mean_univ,eq_shift,eq_cost,eq_crossSq]
    have hd := dim_pos n
    field_simp
    unfold d
    ring

  let boost (n : ℕ) (e z : S n) := 2 + 2*((n:ℝ)-1)*q e z

  have eq_boost (n : ℕ) (e z : S n) : boost n e z = 2 + 2*((n:ℝ)-1)*q e z := rfl

  have boost_ge {n : ℕ} (hn : 2 ≤ n) (e z : S n) : 2 ≤ boost n e z := by
    clear * - q_pos n hn e z prob_inst
    have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h))
      (q_pos e z))

  have Fan_total_eq {n : ℕ} {A : Set (S n)} {e : S n} {v : Idx n → S n} (hv : Fan e v) (ha : 0 < mass A) (z : S n) (ε : ℝ) :
      total A e v z ε = factor n * root A *
        (2*((n:ℝ)-1)*shift A e - 4*cost n*(shift A e)^2 - cost n*crossSq A e v) +
        ε * boost n e z := by
    clear * - accel Fan_bar_sum eq_total Fan_curve_sum eq_boost n A e v hv ha z ε prob_inst
    rw [← (Fan_curve_sum hv) ha,eq_boost,← (Fan_bar_sum hv),eq_total]
    unfold accel
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    ring

  have TopDir_shift_nonneg {n : ℕ} {A B : Set (S n)} {e : S n} (he : TopDir A B e) :
      0 ≤ root A * shift A e + root B * shift B e := by
    clear * - field shift n A B e he prob_inst
    have ht := he.1
    unfold field at ht
    unfold shift
    simp only [div_eq_mul_inv] at *
    linarith only [ht]

  have slope_control {a b c ε : ℝ} (hc : 1 ≤ c) (hε : 0 ≤ ε)
      (he : c*a = ε*b) (u : ℝ) (hu : |b| ≤ u) : |a| ≤ ε*u := by
    clear * - a b c ε hc hε he u hu prob_inst
    calc
      |a| ≤ |c*a| := by
        rw [abs_mul,abs_of_pos (zero_lt_one.trans_le hc)]
        exact le_mul_of_one_le_left (abs_nonneg _) hc
      _ ≤ ε*u := by
        rw [he,abs_mul,abs_of_nonneg hε]
        exact mul_le_mul_of_nonneg_left hu hε

  have Peak_shift_control {n : ℕ} {A B : Set (S n)} {z w : S n} {ε : ℝ} (peak : Peak A B z w ε)
      (hA : IsCompact A) (hB : IsCompact B) (ha : 0 < mass A) (hb : 0 < mass B)
      (hn : n ≠ 0) (hε : 0 < ε) (e : S n) :
      |root A * shift A e - root B * shift B e| ≤ ε := by
    clear * - q q_pos q_le Peak_axis shift factor_ge slope_control n A B z w ε peak hA hB ha hb hn hε e prob_inst
    have h : |q e z - q e w| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [q_pos e z,q_pos e w,q_le e z,q_le e w]
    simpa only [mul_one,shift] using slope_control (factor_ge hn) hε.le
      (Peak_axis peak hA hB ha hb e).1 1 h

  have Peak_off_control {n : ℕ} {A B : Set (S n)} {e : S n} {z w : S n} {ε : ℝ} (peak : Peak A B z w ε)
      (hA : IsCompact A) (hB : IsCompact B) (ha : 0 < mass A) (hb : 0 < mass B)
      (hn : n ≠ 0) (hε : 0 < ε) (he : TopDir A B e) {u : S n} (ho : Orth e u) :
      |root A * mean A (dir e u)| ≤ 2*ε ∧ |root B * mean B (dir e u)| ≤ 2*ε := by
    clear * - dir dir_abs Peak_plane factor_ge slope_control n A B e z w ε peak hA hB ha hb hn hε he u ho prob_inst
    have ht : |dir e u z - dir e u w| ≤ 4 :=
      (abs_sub _ _).trans (by linarith [dir_abs e u z,dir_abs e u w])
    have hl := slope_control (factor_ge hn) hε.le (Peak_plane peak hA hB ha hb ho).1 4 ht
    have hh := he.2 u ho
    rw [abs_le] at hl
    rw [abs_le,abs_le]
    constructor <;> constructor <;> linarith only [hl,hh]

  have sq_control {r y η ε : ℝ} (hη : 0 < η) (hr : η ≤ r)
      (hy : |r * y| ≤ 2*ε) : η * (r*y^2) ≤ 4 * ε^2 := by
    clear * - r y η ε hη hr hy prob_inst
    calc
      _ ≤ r * (r*y^2) := mul_le_mul_of_nonneg_right hr (mul_nonneg (hη.le.trans hr) (sq_nonneg _))
      _ = |r*y|^2 := by rw [sq_abs]; ring
      _ ≤ (2*ε)^2 := pow_le_pow_left₀ (abs_nonneg _) hy _
      _ = _ := by ring

  have Peak_cross_control {n : ℕ} {A B : Set (S n)} {e : S n} {v : Idx n → S n} {z w : S n} {ε : ℝ} (peak : Peak A B z w ε)
      (hA : IsCompact A) (hB : IsCompact B) (ha : 0 < mass A) (hb : 0 < mass B)
      (hn : n ≠ 0) (hε : 0 < ε) (he : TopDir A B e) (hv : Fan e v)
      {η : ℝ} (hη : 0 < η) (hr : η ≤ root A) (hs : η ≤ root B) :
      η * (root A * crossSq A e v + root B * crossSq B e v) ≤ 16*n*ε^2 := by
    clear * - root mean dir Idx idx_card eq_crossSq Peak_off_control sq_control n A B e v z w ε peak hA hB ha hb hn hε he hv η hη hr hs prob_inst
    have hh (i : Idx n) : η * (root A * (mean A (dir e (v i)))^2 +
        root B * (mean B (dir e (v i)))^2) ≤ 8*ε^2 := by
      obtain ⟨hu,hw⟩ := Peak_off_control peak hA hB ha hb hn hε he (hv.1 i)
      rw [mul_add]
      linarith only [sq_control hη hr hu,sq_control hη hs hw]
    rw [eq_crossSq,eq_crossSq,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine (Finset.sum_le_sum (fun i _ => hh i)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,idx_card,nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)

  have mixed_bound {r s a b η ε : ℝ} (hη : 0 < η) (hr : η ≤ r) (hs : η ≤ s)
      (hX : 0 ≤ r*a+s*b) (hd : |r*a-s*b| ≤ ε) :
      η*((r*a-s*b)*(a-b)) ≤ ε*((r*a+s*b)+ε) := by
    clear * - r s a b η ε hη hr hs hX hd prob_inst
    have h₀ : 0 ≤ ε := (abs_nonneg _).trans hd
    have hl : η*|a-b| ≤ r*a+s*b+ε := by
      calc
        _ ≤ η*(|a|+|b|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hη.le
        _ ≤ |r*a|+|s*b| := by
          rw [mul_add,abs_mul,abs_mul,abs_of_pos (hη.trans_le hr),abs_of_pos (hη.trans_le hs)]
          exact add_le_add (mul_le_mul_of_nonneg_right hr (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
        _ ≤ _ := by
          rw [abs_le] at hd
          rcases le_total 0 (r*a) with ha|ha <;> rcases le_total 0 (s*b) with hb|hb
          · rw [abs_of_nonneg ha,abs_of_nonneg hb]; linarith
          · rw [abs_of_nonneg ha,abs_of_nonpos hb]; linarith
          · rw [abs_of_nonpos ha,abs_of_nonneg hb]; linarith
          · rw [abs_of_nonpos ha,abs_of_nonpos hb]; linarith
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hη,mul_left_comm]
    exact mul_le_mul hd hl (mul_nonneg hη.le (abs_nonneg _)) h₀

  have shift_contract {n : ℕ} {A B : Set (S n)} (hn : 2 ≤ n) {η : ℝ} (ha : 0 < mass A) (hb : 0 < mass B)
      (ht : 1+η < root A + root B) (e : S n) :
      cost n * (shift A e + shift B e) ≤ ((n:ℝ)-1)*(1-η) := by
    clear * - cost_mul cost_pos shift_bound n A B hn η ha hb ht e prob_inst
    have hp : n ≠ 0 := by omega
    have hu := add_le_add (shift_bound hp ha e) (shift_bound hp hb e)
    refine (mul_le_mul_of_nonneg_left hu (cost_pos hn).le).trans ?_
    rw [← mul_add,← mul_assoc,cost_mul hp]
    exact mul_le_mul_of_nonneg_left (by linarith) (by exact sub_nonneg.mpr (by
      exact_mod_cast (show 1 ≤ n by omega)))

  -- The positive logarithmic contribution dominates the error terms.
  have escape {r s a b c f ℓ N P Q M η ε : ℝ}
      (hc : 0 < c) (hf : 0 < f) (hη : 0 < η) (hε : 0 < ε)
      (h₁ : c*ε < ℓ*η^2) (h₂ : f*c*(2+16*N)*ε < 4*η)
      (hX : 0 ≤ r*a+s*b) (hC : c*(a+b) ≤ ℓ*(1-η))
      (hD : η*((r*a-s*b)*(a-b)) ≤ ε*((r*a+s*b)+ε))
      (hO : η * (r*P+s*Q) ≤ 16*N*ε^2) (hM : 4 ≤ M) :
      0 < f*r*(2*ℓ*a - 4*c*a^2 - c*P) + f*s*(2*ℓ*b - 4*c*b^2 - c*Q) + ε*M := by
    clear * - r s a b c f ℓ N P Q M η ε hc hf hη hε h₁ h₂ hX hC hD hO hM prob_inst
    have hx := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg hf.le hX))
      (sub_nonneg.mpr h₁.le)
    have hy := mul_pos hε (sub_pos.mpr h₂)
    have hu := mul_le_mul_of_nonneg_left hC (show 0 ≤ 2*f*η*(r*a+s*b) by positivity)
    have hv := mul_le_mul_of_nonneg_left hD (show 0 ≤ 2*f*c by positivity)
    have hw := mul_le_mul_of_nonneg_left hO (show 0 ≤ f*c by positivity)
    have hz := mul_le_mul_of_nonneg_left hM (show 0 ≤ η*ε by positivity)
    apply pos_of_mul_pos_left _ hη.le
    linarith only [hx,hy,hu,hv,hw,hz]

  have gap_size {n : ℕ} {η : ℝ} (hη : 0 < η) (hn : 2 ≤ n) :
      ∃ ξ : ℝ, 0 < ξ ∧ ∀ ε : ℝ, ε < ξ →
        cost n * ε < ((n:ℝ)-1)*η^2 ∧ factor n * cost n * (2 + 16*n)*ε < 4*η := by
    clear * - factor factor_pos cost cost_pos n η hη hn prob_inst
    have h : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hc := cost_pos hn
    have hf := factor_pos (by omega : n ≠ 0)
    let x := ((n:ℝ)-1)*η^2/cost n
    let y := 4*η/(factor n * cost n * (2+16*n))
    have hx : 0 < x := div_pos (mul_pos (sub_pos.mpr h) (by positivity)) hc
    have hy : 0 < y := by unfold y; positivity
    refine ⟨min x y,lt_min hx hy,fun ε hε => ?_⟩
    rw [mul_comm (cost n),mul_comm (factor n * _ * _)]
    exact ⟨(lt_div_iff₀ hc).mp (lt_min_iff.mp hε).1,
      (lt_div_iff₀ (by positivity : 0 < factor n * cost n * (2+16*n))).mp
        (lt_min_iff.mp hε).2⟩

  have no_peak {n : ℕ} {A B : Set (S n)} {z w : S n} {ε : ℝ} (hn : 2 ≤ n) (hA : IsCompact A) (hB : IsCompact B)
      {η : ℝ} (hη : 0 < η) (ht : 1+η < root A + root B) (hε : 0 < ε)
      (h₁ : cost n * ε < ((n:ℝ)-1)*η^2) (h₂ : factor n * cost n * (2+16*n)*ε < 4*η)
      (peak : Peak A B z w ε) : False := by
    clear * - mass root root_le root_pow factor_pos top_exists fan_exists Peak_total_le cost_pos boost boost_ge Fan_total_eq TopDir_shift_nonneg Peak_shift_control Peak_cross_control mixed_bound shift_contract escape n A B z w ε hn hA hB η hη ht hε h₁ h₂ peak prob_inst
    have hn₀ : n ≠ 0 := by omega
    have hr : η ≤ root A := by linarith [root_le B]
    have hs : η ≤ root B := by linarith [root_le A]
    have ha : 0 < mass A := by rw [← root_pow hn₀]; exact pow_pos (hη.trans_le hr) _
    have hb : 0 < mass B := by rw [← root_pow hn₀]; exact pow_pos (hη.trans_le hs) _
    obtain ⟨u,hu⟩ := top_exists A B ha hb
    obtain ⟨g,hg⟩ := fan_exists u
    have hX := TopDir_shift_nonneg hu
    have hC := shift_contract hn ha hb ht u
    have hD := mixed_bound hη hr hs hX (Peak_shift_control peak hA hB ha hb hn₀ hε u)
    have hO := Peak_cross_control peak hA hB ha hb hn₀ hε hu hg hη hr hs
    have hM : 4 ≤ boost n u z + boost n u w := by linarith [boost_ge hn u z,boost_ge hn u w]
    have hp := escape (cost_pos hn) (factor_pos hn₀) hη hε h₁ h₂ hX hC hD hO hM
    have hl := Peak_total_le peak hA hB ha hb hg
    rw [(Fan_total_eq hg) ha,(Fan_total_eq hg) hb,add_add_add_comm,← mul_add] at hl
    exact hp.not_ge hl

  -- A violating compact pair would give a forbidden local maximum.
  have cross_bound {n : ℕ} {A B : Set (S n)} (hn : 2 ≤ n) (hA : IsCompact A) (hB : IsCompact B) (hc : Cross A B) :
      root A + root B ≤ 1 := by
    clear * - exists_peak gap_size no_peak n A B hn hA hB hc prob_inst
    by_contra! hbad
    obtain ⟨η,hη,h⟩ := exists_peak (by omega : n ≠ 0) hA hB hc hbad
    obtain ⟨ξ,hξ,hg⟩ := gap_size hη hn
    obtain ⟨C,D,u,v,t,hC,hD,ht,ht₀,hξ',hp⟩ := h ξ hξ
    exact no_peak hn hC hD hη ht ht₀ (hg t hξ').1 (hg t hξ').2 hp

  have compact_bound {n : ℕ} {A : Set (S n)} (hn : 2 ≤ n) (hA : IsCompact A) (hc : Cross A A) :
      surf n A ≤ surf n (cap n) := by
    clear * - surf_ne mass_eq mass_cap root root_pow root_nonneg cross_bound n A hn hA hc prob_inst
    have h := cross_bound hn hA hA hc
    have hu : root A ≤ (2:ℝ)⁻¹ := by linarith
    have hp := pow_le_pow_left₀ (root_nonneg A) hu n
    rw [root_pow (by omega : n ≠ 0),inv_pow,← mass_cap,mass_eq,mass_eq] at hp
    have hs := ENNReal.toReal_pos (surf_ne n) (measure_ne_top _ _)
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (le_of_mul_le_mul_left hp (inv_pos.mpr hs))

  -- Apply the compact bound inside the given measurable set.
  have main_bound {n : ℕ} {A : Set (S n)} (hn : 2 ≤ n) (hA : MeasurableSet A) (hc : Cross A A) :
      surf n A ≤ surf n (cap n) := by
    clear * - surf compact_bound n A hn hA hc prob_inst
    rw [hA.measure_eq_iSup_isCompact (surf n)]
    refine iSup_le fun B => iSup_le fun hsub => iSup_le fun hB => compact_bound hn hB ?_
    exact fun x hx y hy => hc x (hsub hx) y (hsub hy)

  intro n A hn hA hc
  exact main_bound hn hA hc

theorem OMA.solution : OMA.R_mo_78602_R1.H2 := H2_proof
