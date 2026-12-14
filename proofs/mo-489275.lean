import OMAStatements.S_mo_489275

open MeasureTheory Set Filter
open scoped ENNReal Topology
open OMA.S_mo_489275 (tailMean)

namespace OMA

/-- The prescribed means grow as the exponential of a quadratic. -/
private noncomputable def level (n : ℕ) : ℝ := 2 ^ (n * n + n)

private lemma level_pos (n : ℕ) : 0 < level n := by
  unfold level
  positivity

private lemma one_le_level (n : ℕ) : 1 ≤ level n := by
  unfold level
  exact one_le_pow₀ (by norm_num)

private lemma four_mul_level_le (n : ℕ) : 4 * level n ≤ level (n + 1) := by
  unfold level
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith

private lemma level_lt (n : ℕ) : level n < level (n + 1) := by
  linarith [four_mul_level_le n, level_pos n]

private lemma level_tendsto : Tendsto level atTop atTop := by
  refine (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp ?_
  exact tendsto_atTop_mono (fun n : ℕ => Nat.le_add_left n (n * n)) tendsto_id

/-- The mass and first moment remaining at stage (n) are prescribed as inverse powers. -/
private noncomputable def mass (n : ℕ) : ℝ := 1 / level n ^ 3
private noncomputable def moment (n : ℕ) : ℝ := 1 / level n ^ 2
private noncomputable def weight (n : ℕ) : ℝ := mass n - mass (n + 1)

private lemma mass_pos (n : ℕ) : 0 < mass n := by
  unfold mass
  positivity [level_pos n]

private lemma moment_pos (n : ℕ) : 0 < moment n := by
  unfold moment
  positivity [level_pos n]

private lemma moment_eq (n : ℕ) : moment n = mass n * level n := by
  unfold moment mass
  field_simp

private lemma mass_lt (n : ℕ) : mass (n + 1) < mass n := by
  unfold mass
  exact one_div_lt_one_div_of_lt (pow_pos (level_pos n) _)
    (pow_lt_pow_left₀ (level_lt n) (level_pos n).le (by decide))

private lemma weight_pos (n : ℕ) : 0 < weight n := sub_pos.mpr (mass_lt n)

private lemma moment_next_lt (n : ℕ) : moment (n + 1) < moment n / 2 := by
  have h : 2 * level n ^ 2 < level (n + 1) ^ 2 := by
    have hs := pow_le_pow_left₀ (show 0 ≤ 4 * level n by positivity [level_pos n])
      (four_mul_level_le n) 2
    have hn : 0 < level n ^ 2 := pow_pos (level_pos n) _
    nlinarith
  unfold moment
  rw [div_div, mul_comm (level n ^ 2)]
  exact one_div_lt_one_div_of_lt (by positivity [level_pos n]) h

private lemma inv_pow_tendsto (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n => 1 / level n ^ k) atTop (𝓝 0) := by
  simpa [one_div, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hk.ne').comp level_tendsto))

private lemma hasSum_differences (f : ℕ → ℝ) (hf : ∀ n, f (n + 1) ≤ f n)
    (hlim : Tendsto f atTop (𝓝 0)) (n : ℕ) :
    HasSum (fun i => f (i + n) - f (i + n + 1)) (f n) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => sub_nonneg.mpr (hf (i + n))) _).2
  have hsum (m : ℕ) :
      ∑ i ∈ Finset.range m, (f (i + n) - f (i + n + 1)) = f n - f (m + n) := by
    simpa only [Nat.add_right_comm _ 1 n, zero_add] using
      Finset.sum_range_sub' (fun i => f (i + n)) m
  simp_rw [hsum]
  simpa only [Function.comp_def, sub_zero] using
    (tendsto_const_nhds (x := f n)).sub (hlim.comp (tendsto_add_atTop_nat n))

/-- A component carries the difference between two successive masses and first moments. -/
private noncomputable def center (n : ℕ) : ℝ :=
  (moment n - moment (n + 1)) / weight n

private lemma center_lt (n : ℕ) : center n < level n := by
  apply (div_lt_iff₀ (weight_pos n)).2
  have h := mul_lt_mul_of_pos_left (level_lt n) (mass_pos (n + 1))
  rw [moment_eq n, moment_eq (n + 1), weight]
  nlinarith

private lemma half_lt_center (n : ℕ) : level n / 2 < center n := by
  apply (lt_div_iff₀ (weight_pos n)).2
  have hw : weight n ≤ mass n := sub_le_self _ (mass_pos _).le
  calc
    level n / 2 * weight n ≤ level n / 2 * mass n :=
      mul_le_mul_of_nonneg_left hw (by positivity [level_pos n])
    _ = moment n / 2 := by rw [moment_eq]; ring
    _ < moment n - moment (n + 1) := by linarith [moment_next_lt n]

private noncomputable def radius (n : ℕ) : ℝ :=
  min (center n - level n / 2) (level n - center n) / 2

private lemma radius_pos (n : ℕ) : 0 < radius n :=
  div_pos (lt_min (sub_pos.mpr (half_lt_center n)) (sub_pos.mpr (center_lt n))) (by norm_num)

private noncomputable def band (n : ℕ) : Set ℝ :=
  Icc (center n - radius n) (center n + radius n)

private lemma band_bounds {n : ℕ} {x : ℝ} (hx : x ∈ band n) :
    level n / 2 < x ∧ x < level n := by
  have hl : 2 * radius n ≤ center n - level n / 2 := by
    unfold radius
    linarith [min_le_left (center n - level n / 2) (level n - center n)]
  have hr : 2 * radius n ≤ level n - center n := by
    unfold radius
    linarith [min_le_right (center n - level n / 2) (level n - center n)]
  obtain ⟨ha, hb⟩ := Set.mem_Icc.mp hx
  constructor <;> linarith [radius_pos n]

private noncomputable def piece (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal (weight n / (2 * radius n)) • volume.restrict (band n)

-- The mass of a constant-density interval is adapted from `uniform_prob` in mo-273844.lean.
private lemma piece_mass (n : ℕ) : piece n univ = ENNReal.ofReal (weight n) := by
  rw [piece, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    band, Real.volume_Icc, show center n + radius n - (center n - radius n) = 2 * radius n by ring,
    ← ENNReal.ofReal_mul (by positivity [weight_pos n, radius_pos n]),
    div_mul_cancel₀ _ (by positivity [radius_pos n])]

private lemma ae_piece_band (n : ℕ) : ∀ᵐ x ∂piece n, x ∈ band n :=
  Measure.ae_smul_measure (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc) _

private lemma piece_moment (n : ℕ) : (∫ x, x ∂piece n) = moment n - moment (n + 1) := by
  have hcoeff : 0 ≤ weight n / (2 * radius n) := by positivity [weight_pos n, radius_pos n]
  have hab : center n - radius n ≤ center n + radius n := by linarith [radius_pos n]
  rw [piece, integral_smul_measure, ENNReal.toReal_ofReal hcoeff, smul_eq_mul, band,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, integral_id]
  rw [show ((center n + radius n) ^ 2 - (center n - radius n) ^ 2) / 2 =
      (2 * radius n) * center n by ring, ← mul_assoc,
    div_mul_cancel₀ _ (by positivity [radius_pos n]), center,
    mul_div_cancel₀ _ (weight_pos n).ne']

private noncomputable def lawFrom (n : ℕ) : Measure ℝ :=
  Measure.sum fun i : ℕ => piece (i + n)

private lemma lawFrom_mass (n : ℕ) : lawFrom n univ = ENNReal.ofReal (mass n) := by
  have hs := hasSum_differences mass (fun n => (mass_lt n).le)
    (inv_pow_tendsto 3 (by decide)) n
  rw [lawFrom, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [piece_mass]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (weight_pos (i + n)).le) hs.summable]
  exact congrArg ENNReal.ofReal hs.tsum_eq

private lemma weight_mul_le_geometric (n : ℕ) :
    weight n * level n ^ 2 ≤ (1 / 2 : ℝ) ^ n := by
  have hp : (2 : ℝ) ^ n ≤ level n :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_add_left n (n * n))
  calc
    weight n * level n ^ 2 ≤ mass n * level n ^ 2 :=
      mul_le_mul_of_nonneg_right (sub_le_self _ (mass_pos _).le) (sq_nonneg _)
    _ = 1 / level n := by unfold mass; field_simp
    _ ≤ 1 / (2 : ℝ) ^ n := one_div_le_one_div_of_le (by positivity) hp
    _ = _ := by rw [div_pow, one_pow]

private lemma lawFrom_integrable (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∀ n x, x ∈ band n → ‖f x‖ ≤ level n ^ 2) (n : ℕ) :
    Integrable f (lawFrom n) := by
  have hfinite (j : ℕ) : IsFiniteMeasure (piece j) := by
    constructor
    rw [piece_mass]
    exact ENNReal.ofReal_lt_top
  have hbound (j : ℕ) : ∀ᵐ x ∂piece j, ‖f x‖ ≤ level j ^ 2 :=
    (ae_piece_band j).mono (hb j)
  have hi (j : ℕ) : Integrable f (piece j) :=
    Integrable.of_bound hf.aestronglyMeasurable _ (hbound j)
  apply integrable_sum_measure (fun i => hi (i + n))
  refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _)
    (f := fun i : ℕ => (1 / 2 : ℝ) ^ (i + n)) ?_ ?_
  · intro i
    let j := i + n
    calc
      (∫ x, ‖f x‖ ∂piece j) ≤ ∫ _ : ℝ, level j ^ 2 ∂piece j :=
        integral_mono_ae (hi j).norm (integrable_const _) (hbound j)
      _ = weight j * level j ^ 2 := by
        rw [integral_const, measureReal_def, piece_mass, ENNReal.toReal_ofReal (weight_pos j).le,
          smul_eq_mul]
      _ ≤ _ := weight_mul_le_geometric j
  · exact (summable_nat_add_iff n).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private lemma lawFrom_integrable_id (n : ℕ) : Integrable (fun x : ℝ => x) (lawFrom n) := by
  apply lawFrom_integrable _ measurable_id _ n
  intro j x hx
  obtain ⟨hlo, hhi⟩ := band_bounds hx
  change ‖x‖ ≤ level j ^ 2
  rw [Real.norm_eq_abs, abs_of_pos (by linarith [level_pos j])]
  exact hhi.le.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr (one_le_level j)) (level_pos j).le])

private lemma lawFrom_integrable_sq (n : ℕ) : Integrable (fun x : ℝ => x ^ 2) (lawFrom n) := by
  apply lawFrom_integrable _ (measurable_id.pow_const 2) _ n
  intro j x hx
  obtain ⟨hlo, hhi⟩ := band_bounds hx
  change ‖x ^ 2‖ ≤ level j ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
  exact pow_le_pow_left₀ (by linarith [level_pos j]) hhi.le _

private lemma lawFrom_moment (n : ℕ) : (∫ x, x ∂lawFrom n) = moment n := by
  have hs := hasSum_differences moment (fun n => by linarith [moment_next_lt n, moment_pos n])
    (inv_pow_tendsto 2 (by decide)) n
  unfold lawFrom
  rw [integral_sum_measure (lawFrom_integrable_id n)]
  simpa only [piece_moment] using hs.tsum_eq

private lemma lawFrom_split (n : ℕ) : lawFrom n = piece n + lawFrom (n + 1) := by
  ext s hs
  simp only [lawFrom, Measure.sum_apply _ hs, Measure.add_apply]
  rw [tsum_eq_zero_add' ENNReal.summable, zero_add]
  congr 1
  congr 1
  funext i
  rw [Nat.add_right_comm i 1 n, Nat.add_assoc]

private lemma lawFrom_restrict (n : ℕ) :
    (lawFrom n).restrict (Ici (level n)) = lawFrom (n + 1) := by
  have hp : (piece n).restrict (Ici (level n)) = 0 := by
    rw [Measure.restrict_eq_zero]
    have h : ∀ᵐ x ∂piece n, ¬ x ∈ Ici (level n) :=
      (ae_piece_band n).mono fun x hx => not_le.mpr (band_bounds hx).2
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using h
  have ht : (lawFrom (n + 1)).restrict (Ici (level n)) = lawFrom (n + 1) := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply Measure.ae_sum_iff.2
    intro i
    apply (ae_piece_band (i + (n + 1))).mono
    intro x hx
    have hmono : Monotone level := monotone_nat_of_le_succ fun j => (level_lt j).le
    have hstep := hmono (Nat.le_add_left (n + 1) i)
    have hfour := four_mul_level_le n
    have hb := (band_bounds hx).1
    exact mem_Ici.mpr (by linarith [level_pos n])
  rw [lawFrom_split n, Measure.restrict_add, hp, ht, zero_add]

private lemma law_restrict (n : ℕ) : (lawFrom 0).restrict (Ici (level n)) = lawFrom (n + 1) := by
  induction n with
  | zero => exact lawFrom_restrict 0
  | succ n ih =>
    have hsub : Ici (level (n + 1)) ⊆ Ici (level n) := Ici_subset_Ici.mpr (level_lt n).le
    rw [← Measure.restrict_restrict_of_subset hsub, ih, lawFrom_restrict]

private lemma law_tail_mass (n : ℕ) :
    lawFrom 0 (Ici (level n)) = ENNReal.ofReal (mass (n + 1)) := by
  rw [← Measure.restrict_apply_univ, law_restrict, lawFrom_mass]

private lemma law_unbounded (b : ℝ) : 0 < lawFrom 0 (Ioi b) := by
  obtain ⟨n, hn⟩ := (tendsto_atTop.1 level_tendsto (b + 1)).exists
  have hs : Ici (level n) ⊆ Ioi b := by
    intro x hx
    exact (show b < level n by linarith).trans_le (mem_Ici.mp hx)
  calc
    0 < lawFrom 0 (Ici (level n)) := by
      rw [law_tail_mass, ENNReal.ofReal_pos]
      exact mass_pos _
    _ ≤ lawFrom 0 (Ioi b) := measure_mono hs

/-- At each threshold the whole current interval is discarded. -/
private lemma tailMean_eq_level (n : ℕ) : tailMean (lawFrom 0) n = level n := by
  induction n with
  | zero =>
    rw [tailMean, lawFrom_moment, moment, level]
    norm_num
  | succ n ih =>
    rw [tailMean, ih, law_tail_mass, law_restrict, lawFrom_moment,
      ENNReal.toReal_ofReal (mass_pos (n + 1)).le, moment_eq, mul_comm,
      mul_div_cancel_right₀ _ (mass_pos (n + 1)).ne']

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489275.main) := by
  intro h
  let : IsProbabilityMeasure (lawFrom 0) := ⟨by rw [lawFrom_mass, mass, level]; norm_num⟩
  let : NullSingletonClass (lawFrom 0) := ⟨fun x => by
    simp [lawFrom, piece, Measure.sum_apply _ (measurableSet_singleton x)]⟩
  have hpos : ∀ᵐ x ∂lawFrom 0, 0 < x := by
    apply Measure.ae_sum_iff.2
    intro i
    exact (ae_piece_band (i + 0)).mono fun x hx =>
      lt_trans (by positivity [level_pos (i + 0)]) (band_bounds hx).1
  have hs : ∃ δ : ℝ, 0 < δ ∧ Integrable (fun x : ℝ => |x| ^ (1 + δ)) (lawFrom 0) := by
    refine ⟨1, one_pos, ?_⟩
    simpa only [one_add_one_eq_two, Real.rpow_two, sq_abs] using lawFrom_integrable_sq 0
  obtain ⟨C, hC⟩ := h (lawFrom 0) hpos law_unbounded (lawFrom_integrable_id 0) hs
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (C / L))
  have hnreal : 0 < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hnat : 0 < n := by exact_mod_cast hnreal
  have hlog := hC n hnat
  rw [tailMean_eq_level, level, Real.log_pow] at hlog
  push_cast at hlog
  have hb : C < (n : ℝ) * L := (div_lt_iff₀ hL).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  have hbad := mul_lt_mul_of_pos_right hb hnreal
  change ((n : ℝ) * n + n) * L ≤ C * n at hlog
  nlinarith [mul_pos hnreal hL]

