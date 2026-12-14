import OMAStatements.S_mo_286015

open Set MeasureTheory Filter
open scoped FourierTransform Topology

namespace OMA.S_mo_286015_Proof

open OMA.S_mo_286015

private lemma vol_segment {x s : ℝ} (hs : 0 ≤ s) :
    (volume (S_mo_286015.segment x s)).toReal = 2 * s := by
  rw [S_mo_286015.segment, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma vol_prod (A B : Set ℝ) :
    (volume (A ×ˢ B)).toReal = (volume A).toReal * (volume B).toReal := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]

private lemma vmo_of_uc {g : ℝ → ℂ} (hg : UniformContinuous g) : VMO g := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp hg (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x s hs hsδ => ⟨g x, ?_⟩⟩
  have hi : IntegrableOn (fun t => ‖g t - g x‖) (S_mo_286015.segment x s) :=
    ((hg.continuous.sub continuous_const).norm.continuousOn).integrableOn_Icc
  have hb : (∫ t in S_mo_286015.segment x s, ‖g t - g x‖) ≤
      ∫ _ in S_mo_286015.segment x s, (ε / 2 : ℝ) := by
    refine setIntegral_mono_on hi (integrableOn_const (hs := measure_Icc_lt_top.ne))
      measurableSet_Icc fun t ht => ?_
    have ht' : dist t x < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa only [dist_eq_norm] using (hd ht').le
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, vol_segment hs.le] at hb
  rw [vol_segment hs.le]
  linarith [mul_pos hε hs]

private noncomputable def r (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 5)
private noncomputable def a (n : ℕ) : ℝ := 16 * r n
private def N (n : ℕ) : ℕ := 2 ^ (n + 5)
private noncomputable def J (n : ℕ) : Finset ℤ := Finset.Ico 0 (N n)

private lemma rpos (n : ℕ) : 0 < r n := by unfold r; positivity

private lemma rle (n : ℕ) : r n ≤ 1 / 32 := by
  unfold r
  calc
    _ ≤ (1 / 2 : ℝ) ^ 5 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    _ = _ := by norm_num

private lemma step {n m : ℕ} (h : n < m) : r m ≤ r n / 2 := by
  calc
    r m ≤ r (n + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    _ = r n / 2 := by simp only [r, pow_succ]; ring

private lemma strip_sep {n m : ℕ} (h : n < m) :
    a m + 2 * r m < a n - 2 * r n := by
  unfold a
  linarith [step h, rpos n]

private lemma strip_unit {n : ℕ} {u : ℝ}
    (hu : u ∈ S_mo_286015.segment (a n) (2 * r n)) : u ∈ Ico (0 : ℝ) 1 := by
  rcases hu with ⟨hl, hh⟩
  unfold a at hl hh
  exact ⟨by linarith [rpos n], by linarith [rle n]⟩

private lemma Nr (n : ℕ) : (N n : ℝ) * r n = 1 := by
  simp only [N, r, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_pow]
  norm_num

private lemma cardJ (n : ℕ) : (J n).card = N n := by
  simp [J, Int.card_Ico]

private lemma r_eq (n : ℕ) : r n = (1 / 2 : ℝ) ^ 5 * (1 / 2 : ℝ) ^ n := by
  simp only [r, pow_add]
  ring

private lemma sr : Summable r := by
  rw [show r = _ from funext r_eq]
  exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _

private lemma tr : ∑' n, r n = 1 / 16 := by
  simp_rw [r_eq]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

private noncomputable def b (n : ℕ) (u : ℝ) : ℝ := max 0 (1 - |u - a n| / r n)

private lemma bnonneg (n : ℕ) (u : ℝ) : 0 ≤ b n u := le_max_left _ _

private lemma ble (n : ℕ) (u : ℝ) : b n u ≤ 1 := by
  refine max_le (by norm_num) ?_
  linarith [div_nonneg (abs_nonneg (u - a n)) (rpos n).le]

private lemma bcont (n : ℕ) : Continuous (b n) := by unfold b; fun_prop

private lemma bsupp {n : ℕ} {u : ℝ} (h : b n u ≠ 0) : |u - a n| < r n := by
  by_contra! h'
  apply h
  exact max_eq_left (sub_nonpos.mpr ((le_div_iff₀ (rpos n)).mpr (by simpa using h')))

private lemma bstrip {n : ℕ} {u : ℝ} (h : b n u ≠ 0) :
    u ∈ S_mo_286015.segment (a n) (2 * r n) := by
  obtain ⟨hl, hh⟩ := abs_lt.mp (bsupp h)
  exact ⟨by linarith [rpos n], by linarith [rpos n]⟩

private lemma bother {n m : ℕ} {u : ℝ} (hu : u ∈ S_mo_286015.segment (a n) (2 * r n))
    (hm : m ≠ n) : b m u = 0 := by
  by_contra h
  have hv := bstrip h
  rcases lt_or_gt_of_ne hm with hmn | hnm
  · linarith [strip_sep hmn, hv.1, hu.2]
  · linarith [strip_sep hnm, hv.2, hu.1]

private lemma bhalf {n : ℕ} {u : ℝ} (hu : |u - a n| ≤ r n / 2) : 1 / 2 ≤ b n u := by
  have hd : |u - a n| / r n ≤ 1 / 2 := (div_le_iff₀ (rpos n)).mpr (by linarith)
  exact le_trans (by linarith) (le_max_right _ _)

private lemma bcompact (n : ℕ) : HasCompactSupport (b n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (K := S_mo_286015.segment (a n) (2 * r n)) isCompact_Icc ?_
  exact fun _ h => bstrip h

private noncomputable def piece (n : ℕ) (t : ℝ) : ℝ :=
  r n * ∑ k ∈ J n, b n (t - k)

private lemma piece_at {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (n : ℕ) (l : ℤ) :
    piece n (u + l) = if l ∈ J n then r n * b n u else 0 := by
  have hz : ∀ k : ℤ, k ≠ l → b n (u + l - k) = 0 := by
    intro k hkl
    by_contra h
    have hu' := strip_unit (bstrip h)
    have he : u + (l : ℝ) - (k : ℝ) = u + (↑(l - k) : ℝ) := by push_cast; ring
    rw [he] at hu'
    have h1 := Int.floor_eq_zero_iff.mpr hu
    have h2 := Int.floor_eq_zero_iff.mpr hu'
    rw [Int.floor_add_intCast, h1, zero_add] at h2
    exact hkl (by omega)
  unfold piece
  split_ifs with hl
  · rw [Finset.sum_eq_single l (fun k _ hk => hz k hk) (fun h => (h hl).elim)]
    simp
  · rw [Finset.sum_eq_zero (fun k hk => hz k (by rintro rfl; exact hl hk)), mul_zero]

private lemma piece_cont (n : ℕ) : Continuous (piece n) := by
  unfold piece
  exact continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    (bcont n).comp (continuous_id.sub continuous_const))

private lemma uc_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, UniformContinuous (g i)) :
    UniformContinuous (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (uniformContinuous_const : UniformContinuous (fun _ : ℝ => (0 : ℝ)))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

private lemma piece_uc (n : ℕ) : UniformContinuous (piece n) := by
  apply Real.uniformContinuous_const_mul.comp
  refine uc_sum (J n) (fun k t => b n (t - k)) fun k _ => ?_
  exact ((bcont n).uniformContinuous_of_tendsto_cocompact (bcompact n).is_zero_at_infty).comp
    (uniformContinuous_id.sub uniformContinuous_const)

private lemma piece_nonneg (n : ℕ) (t : ℝ) : 0 ≤ piece n t :=
  mul_nonneg (rpos n).le (Finset.sum_nonneg fun _ _ => bnonneg _ _)

private lemma piece_bound (n : ℕ) (t : ℝ) : ‖piece n t‖ ≤ r n := by
  rw [Real.norm_of_nonneg (piece_nonneg n t), ← Int.fract_add_floor t,
    piece_at ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩]
  split_ifs
  · simpa using mul_le_mul_of_nonneg_left (ble n (Int.fract t)) (rpos n).le
  · exact (rpos n).le

private noncomputable def F (t : ℝ) : ℝ := ∑' n : ℕ, piece n t
private noncomputable def f (t : ℝ) : ℂ := F t

private lemma Fcont : Continuous F := continuous_tsum piece_cont sr piece_bound

private lemma Fuc : UniformContinuous F := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨s, hs⟩ := (Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_tsum sr piece_bound) (ε / 3) (by linarith)).exists
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp
    (uc_sum s piece fun n _ => piece_uc n) (ε / 3) (by linarith)
  refine ⟨δ, hδ, fun {x y} hxy => ?_⟩
  let G : ℝ → ℝ := fun t => ∑ n ∈ s, piece n t
  change ∀ t, dist (F t) (G t) < ε / 3 at hs
  have hmid : dist (G x) (G y) < ε / 3 := hd hxy
  have hx := dist_triangle (F x) (G x) (F y)
  have hy := dist_triangle_right (G x) (F y) (G y)
  linarith [hs x, hs y]

private lemma fcont : Continuous f := Complex.continuous_ofReal.comp Fcont

private lemma norm_f (t : ℝ) : ‖f t‖ ≤ 1 := by
  rw [f, Complex.norm_real]
  calc
    ‖F t‖ ≤ ∑' n, ‖piece n t‖ := norm_tsum_le_tsum_norm
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => piece_bound n t) sr)
    _ ≤ ∑' n, r n := Summable.tsum_le_tsum (fun n => piece_bound n t)
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => piece_bound n t) sr) sr
    _ ≤ 1 := by rw [tr]; norm_num

private lemma bint (n : ℕ) : Integrable (b n) :=
  (bcont n).integrable_of_hasCompactSupport (bcompact n)

private lemma bmass (n : ℕ) : ∫ t, b n t ≤ 2 * r n := by
  let I := S_mo_286015.segment (a n) (r n)
  have hz : ∀ t ∉ I, b n t = 0 := by
    intro t ht
    by_contra hb
    obtain ⟨hl, hh⟩ := abs_lt.mp (bsupp hb)
    exact ht ⟨by linarith, by linarith⟩
  have hm : (∫ t in I, b n t) ≤ ∫ _ in I, (1 : ℝ) :=
    setIntegral_mono_on (bint n).integrableOn (integrableOn_const measure_Icc_lt_top.ne)
      measurableSet_Icc (fun t _ => ble n t)
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, vol_segment (rpos n).le] at hm
  rwa [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]

private lemma piece_int (n : ℕ) : Integrable (piece n) := by
  apply Integrable.const_mul
  exact integrable_finsetSum _ fun k _ => (bint n).comp_sub_right (k : ℝ)

private lemma piece_mass (n : ℕ) : ∫ t, ‖piece n t‖ ≤ 2 * r n := by
  simp_rw [Real.norm_of_nonneg (piece_nonneg n _)]
  change (∫ t : ℝ, r n * ∑ k ∈ J n, b n (t - k)) ≤ 2 * r n
  rw [integral_const_mul, integral_finsetSum (J n) (f := fun (k : ℤ) (t : ℝ) => b n (t - k))
    (fun k _ => (bint n).comp_sub_right (k : ℝ))]
  simp_rw [integral_sub_right_eq_self (b n)]
  rw [Finset.sum_const, nsmul_eq_mul, cardJ, ← mul_assoc, mul_comm (r n) (N n : ℝ), Nr, one_mul]
  exact bmass n

private lemma piece_sum (t : ℝ) : Summable (fun n => piece n t) :=
  (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => piece_bound n t) sr).of_norm

private lemma total_mass :
    (∫⁻ t, ‖f t‖ₑ) ≤ ENNReal.ofReal (1 / 8) := by
  have he (t : ℝ) : ‖f t‖ₑ = ∑' n, ‖piece n t‖ₑ := by
    have hF : 0 ≤ F t := tsum_nonneg fun n => piece_nonneg n t
    rw [← ofReal_norm, f, Complex.norm_real, Real.norm_of_nonneg hF, F,
      ENNReal.ofReal_tsum_of_nonneg (fun n => piece_nonneg n t) (piece_sum t)]
    congr 1
    funext n
    rw [← ofReal_norm, Real.norm_of_nonneg (piece_nonneg n t)]
  simp_rw [he]
  rw [lintegral_tsum fun n => (piece_cont n).measurable.enorm.aemeasurable]
  calc
    _ ≤ ∑' n, ENNReal.ofReal (2 * r n) := by
      refine ENNReal.tsum_le_tsum fun n => ?_
      rw [← ofReal_integral_norm_eq_lintegral_enorm (piece_int n)]
      exact ENNReal.ofReal_le_ofReal (piece_mass n)
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by linarith [rpos n]) (sr.mul_left 2),
        tsum_mul_left, tr]
      norm_num

private lemma fint : Integrable f :=
  ⟨fcont.aestronglyMeasurable, total_mass.trans_lt ENNReal.ofReal_lt_top⟩

private lemma fmass : ∫ t, ‖f t‖ ≤ 1 := by
  rw [integral_norm_eq_lintegral_enorm fint.aestronglyMeasurable]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top total_mass
  rw [ENNReal.toReal_ofReal (by norm_num)] at h
  linarith

private lemma fl2 : MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm fint.aestronglyMeasurable]
  refine fint.norm.mono' (fcont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [mul_nonneg (norm_nonneg (f t)) (sub_nonneg.mpr (norm_f t))]

private lemma fourier_bound (ξ : ℝ) : ‖𝓕 f ξ‖ ≤ 1 := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact fmass

private lemma fourier_vmo : VMO (𝓕 f) := by
  apply vmo_of_uc
  refine Continuous.uniformContinuous_of_tendsto_cocompact ?_ (Real.zero_at_infty_fourier f)
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (L := innerₗ ℝ) (by fun_prop) fint

private noncomputable def phase (k : ℤ) (y : ℝ) : ℂ :=
  Complex.exp ((-(2 * Real.pi * (k : ℝ) * y) : ℝ) * Complex.I)

private lemma phase_norm (k : ℤ) (y : ℝ) : ‖phase k y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma zak_series (x y : ℝ) :
    zak f (x, y) = ∑' k : ℤ, f (x + k) * phase k y := by
  unfold zak
  refine tsum_congr fun k => ?_
  congr 2
  push_cast
  ring

private noncomputable def K (n : ℕ) (l : ℤ) (y : ℝ) : ℂ :=
  (r n : ℂ) * ∑ j ∈ J n, phase (j - l) y

private lemma f_at {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (n : ℕ)
    (hb : ∀ m ≠ n, b m u = 0) (k : ℤ) :
    f (u + k) = if k ∈ J n then ((r n * b n u : ℝ) : ℂ) else 0 := by
  unfold f F
  have hz : ∀ m ≠ n, piece m (u + k) = 0 := by
    intro m hm
    rw [piece_at hu, hb m hm, mul_zero, ite_self]
  rw [tsum_eq_single n hz, piece_at hu]
  split_ifs <;> simp

private lemma f_at_zero {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (hb : ∀ n, b n u = 0) (k : ℤ) : f (u + k) = 0 := by
  have hz : ∀ n, piece n (u + k) = 0 := by
    intro n
    rw [piece_at hu, hb n, mul_zero, ite_self]
  simp [f, F, hz]

private lemma zak_at {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (n : ℕ)
    (hb : ∀ m ≠ n, b m u = 0) (l : ℤ) (y : ℝ) :
    zak f (u + l, y) = (b n u : ℂ) * K n l y := by
  rw [zak_series]
  have harg (k : ℤ) : u + (l : ℝ) + (k : ℝ) = u + (↑(l + k) : ℝ) := by
    push_cast
    ring
  let T := (J n).image (fun j => j - l)
  have hz : ∀ k ∉ T, f (u + (l : ℝ) + k) * phase k y = 0 := by
    intro k hk
    have hh : l + k ∉ J n := by
      intro h
      exact hk (Finset.mem_image.mpr ⟨l + k, h, by omega⟩)
    rw [harg, f_at hu n hb, if_neg hh, zero_mul]
  rw [tsum_eq_sum hz]
  unfold T K
  rw [Finset.sum_image (fun _ _ _ _ h => by omega),
    ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [harg, f_at hu n hb]
  have he : l + (j - l) = j := by omega
  rw [he, if_pos hj, Complex.ofReal_mul, mul_comm (r n : ℂ) (b n u : ℂ)]

private lemma Kbound (n : ℕ) (l : ℤ) (y : ℝ) : ‖K n l y‖ ≤ 1 := by
  rw [K, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rpos n).le]
  calc
    _ ≤ r n * ∑ j ∈ J n, ‖phase (j - l) y‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (rpos n).le
    _ = 1 := by simp [phase_norm, cardJ, mul_comm (r n), Nr]

private lemma zak_bound (p : ℝ × ℝ) : ‖zak f p‖ ≤ 1 := by
  rcases p with ⟨x, y⟩
  let u := Int.fract x
  let l := ⌊x⌋
  have hu : u ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  rw [← Int.fract_add_floor x]
  change ‖zak f (u + l, y)‖ ≤ 1
  by_cases h : ∃ n, b n u ≠ 0
  · obtain ⟨n, hn⟩ := h
    rw [zak_at hu n (fun _ => bother (bstrip hn)), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (bnonneg n u)]
    exact mul_le_one₀ (ble n u) (norm_nonneg _) (Kbound n l y)
  · push Not at h
    rw [zak_series]
    have hz (k : ℤ) : f (u + (l : ℝ) + k) = 0 := by
      have he : u + (l : ℝ) + (k : ℝ) = u + (↑(l + k) : ℝ) := by push_cast; ring
      rw [he, f_at_zero hu h]
    simp [hz]

private lemma zak_strip {n : ℕ} {u y : ℝ}
    (hu : u ∈ S_mo_286015.segment (a n) (2 * r n)) :
    zak f (u, y) = (b n u : ℂ) * K n 0 y := by
  simpa using zak_at (strip_unit hu) n (fun _ => bother hu) 0 y

private lemma Kcont (n : ℕ) (l : ℤ) : Continuous (K n l) := by
  unfold K
  refine continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)
  unfold phase
  fun_prop

private lemma phase_re_ge {n : ℕ} {j : ℤ} {y : ℝ} (hj : j ∈ J n)
    (hy : |y| ≤ r n / 8) : 1 / 2 ≤ (phase j y).re := by
  have hmem : 0 ≤ j ∧ j < (N n : ℤ) := Finset.mem_Ico.mp hj
  have hj0 : (0 : ℝ) ≤ j := by exact_mod_cast hmem.1
  have hjN : (j : ℝ) ≤ N n := by exact_mod_cast hmem.2.le
  have hangle : |2 * Real.pi * (j : ℝ) * y| ≤ Real.pi / 3 := by
    calc
      _ = 2 * Real.pi * (j : ℝ) * |y| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (j : ℝ))]
      _ ≤ 2 * Real.pi * (N n : ℝ) * (r n / 8) := by gcongr
      _ = Real.pi / 4 := by
        calc
          _ = (Real.pi / 4) * ((N n : ℝ) * r n) := by ring
          _ = _ := by rw [Nr, mul_one]
      _ ≤ _ := by linarith [Real.pi_pos]
  rw [phase, Complex.exp_ofReal_mul_I_re, Real.cos_neg, ← Real.cos_abs]
  rw [← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hangle

private lemma K_re_ge {n : ℕ} {y : ℝ} (hy : |y| ≤ r n / 8) :
    1 / 2 ≤ (K n 0 y).re := by
  rw [K, Complex.re_ofReal_mul, Complex.re_sum]
  simp only [sub_zero]
  have hh : ∑ _j ∈ J n, (1 / 2 : ℝ) ≤ ∑ j ∈ J n, (phase j y).re :=
    Finset.sum_le_sum fun _ hj => phase_re_ge hj hy
  have he : r n * ∑ _j ∈ J n, (1 / 2 : ℝ) = 1 / 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, cardJ, ← mul_assoc, mul_comm (r n) (N n : ℝ),
      Nr, one_mul]
  rw [← he]
  exact mul_le_mul_of_nonneg_left hh (rpos n).le

private lemma rect_lower {A B : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} {d : ℝ}
    (hA : IsCompact A) (hAB : A ⊆ B) (hg : IntegrableOn g B)
    (h0 : ∀ q, 0 ≤ g q) (hd : ∀ q ∈ A, d ≤ g q) :
    (volume A).toReal * d ≤ ∫ q in B, g q := by
  have hm := setIntegral_mono_on (integrableOn_const hA.measure_lt_top.ne)
    (hg.mono_set hAB) hA.measurableSet hd
  rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hm
  exact hm.trans (setIntegral_mono_set hg (Eventually.of_forall h0) hAB.eventuallyLE)

private lemma bad_zak : ¬ LocalVMO (zak f) := by
  intro hv
  obtain ⟨δ, hδ, hosc⟩ := hv 1 (by norm_num) (1 / 1000) (by norm_num)
  obtain ⟨n, hn⟩ := ((sr.tendsto_atTop_zero.const_mul (2 : ℝ)).eventually
    (gt_mem_nhds (show (2 : ℝ) * 0 < δ by simpa using hδ))).exists
  have hr := rpos n
  have ha : |a n| ≤ 1 := by
    unfold a
    rw [abs_of_pos (by positivity)]
    linarith [rle n]
  obtain ⟨c, hc⟩ := hosc (a n, 0) ha (by norm_num) (2 * r n) (by positivity)
    (by simpa using hn)
  let S := square (a n, 0) (2 * r n)
  let X := S_mo_286015.segment (a n) (r n / 2)
  let Y := S_mo_286015.segment 0 (r n / 8)
  let Z := S_mo_286015.segment (a n + 3 * r n / 2) (r n / 2)
  let g : ℝ × ℝ → ℝ := fun q => ‖zak f q - c‖
  have hXS : X ×ˢ Y ⊆ S := by
    intro q hq
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linarith [hq.1.1]
    · linarith [hq.1.2]
    · linarith [hq.2.1]
    · linarith [hq.2.2]
  have hZS : Z ×ˢ Y ⊆ S := by
    intro q hq
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linarith [hq.1.1]
    · linarith [hq.1.2]
    · linarith [hq.2.1]
    · linarith [hq.2.2]
  have hg : IntegrableOn g S := by
    have hh : Continuous fun q : ℝ × ℝ => ‖(b n q.1 : ℂ) * K n 0 q.2 - c‖ :=
      (((Complex.continuous_ofReal.comp ((bcont n).comp continuous_fst)).mul
        ((Kcont n 0).comp continuous_snd)).sub continuous_const).norm
    refine (hh.continuousOn.congr ?_).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
    intro q hq
    change ‖zak f q - c‖ = _
    rw [show zak f q = (b n q.1 : ℂ) * K n 0 q.2 from zak_strip hq.1]
  have hvolS : (volume S).toReal = 16 * r n ^ 2 := by
    change (volume (S_mo_286015.segment (a n) (2 * r n) ×ˢ
      S_mo_286015.segment 0 (2 * r n))).toReal = _
    rw [vol_prod, vol_segment (by positivity), vol_segment (by positivity)]
    ring
  have hvol (x : ℝ) :
      (volume (S_mo_286015.segment x (r n / 2) ×ˢ Y)).toReal = r n ^ 2 / 4 := by
    rw [vol_prod, vol_segment (by positivity)]
    unfold Y
    rw [vol_segment (by positivity)]
    ring
  have hlower : r n ^ 2 / 32 ≤ ∫ q in S, g q := by
    by_cases hsmall : ‖c‖ ≤ 1 / 8
    · have hpoint : ∀ q ∈ X ×ˢ Y, (1 / 8 : ℝ) ≤ g q := by
        intro q hq
        have hx := (hXS hq).1
        have hb : 1 / 2 ≤ b n q.1 := bhalf (abs_le.mpr
          ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩)
        have hk : 1 / 2 ≤ (K n 0 q.2).re := K_re_ge
          (abs_le.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩)
        have hRe : 1 / 4 ≤ ((b n q.1 : ℂ) * K n 0 q.2).re := by
          rw [Complex.re_ofReal_mul]
          have hm := mul_le_mul hb hk (by norm_num) (bnonneg n q.1)
          linarith
        have hnorm := hRe.trans (Complex.re_le_norm _)
        have htri := norm_sub_norm_le ((b n q.1 : ℂ) * K n 0 q.2) c
        change 1 / 8 ≤ ‖zak f q - c‖
        rw [show zak f q = (b n q.1 : ℂ) * K n 0 q.2 from zak_strip hx]
        linarith
      have hh := rect_lower (isCompact_Icc.prod isCompact_Icc) hXS hg
        (fun _ => norm_nonneg _) hpoint
      change (volume (S_mo_286015.segment (a n) (r n / 2) ×ˢ Y)).toReal * (1 / 8) ≤ _ at hh
      rw [hvol] at hh
      linarith
    · have hpoint : ∀ q ∈ Z ×ˢ Y, (1 / 8 : ℝ) ≤ g q := by
        intro q hq
        have hz : b n q.1 = 0 := by
          by_contra hb
          linarith [(abs_lt.mp (bsupp hb)).2, hq.1.1]
        change 1 / 8 ≤ ‖zak f q - c‖
        rw [show zak f q = (b n q.1 : ℂ) * K n 0 q.2 from zak_strip (hZS hq).1,
          hz, Complex.ofReal_zero, zero_mul, zero_sub, norm_neg]
        exact le_of_not_ge hsmall
      have hh := rect_lower (isCompact_Icc.prod isCompact_Icc) hZS hg
        (fun _ => norm_nonneg _) hpoint
      change (volume (S_mo_286015.segment (a n + 3 * r n / 2) (r n / 2) ×ˢ Y)).toReal *
        (1 / 8) ≤ _ at hh
      rw [hvol] at hh
      linarith
  change (∫ q in S, g q) < 1 / 1000 * (volume S).toReal at hc
  rw [hvolS] at hc
  linarith [sq_pos_of_pos hr]

end OMA.S_mo_286015_Proof

theorem OMA.solution : type_of% @OMA.S_mo_286015.main := by
  open OMA.S_mo_286015_Proof in
  exact ⟨f, fint, fl2, norm_f, fourier_bound, zak_bound,
    vmo_of_uc (Complex.isometry_ofReal.uniformContinuous.comp Fuc), fourier_vmo, bad_zak⟩
