import OMAStatements.S_mo_386626

open OMA.S_mo_386626
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace OMA.P_mo_386626

theorem samples_mono : Monotone samples := by
  intro a b hab x hx
  simp only [samples, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at hx ⊢
  obtain ⟨p, ⟨hp1, hp2⟩, q, ⟨hq1, hq2⟩, rfl⟩ := hx
  exact ⟨p, ⟨by omega, by omega⟩, q, ⟨hq1, by omega⟩, rfl⟩

theorem mem_samples (x : ℚ) : ∃ k, x ∈ samples k := by
  refine ⟨x.num.natAbs + x.den, ?_⟩
  simp only [samples, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
  have h0 : 0 < x.den := x.den_pos
  exact ⟨x.num, ⟨by omega, by omega⟩, x.den, ⟨h0, by omega⟩, by exact_mod_cast Rat.num_div_den x⟩

theorem tol_pos (n : ℕ) : 0 < tolerance n := by
  unfold tolerance; positivity

theorem tol_anti : Antitone tolerance := by
  intro a b hab
  unfold tolerance
  gcongr

theorem test_open (r n k : ℕ) : IsOpen (test r n k) := by
  have : test r n k = ⋃ x ∈ samples k, ⋃ y ∈ samples k, {c : Coefficients |
      |(x : ℝ)| < r ∧ |(y : ℝ)| < r ∧ ∀ i, |value (c i) (x, y)| < tolerance n} := by
    ext c; simp only [test, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
  rw [this]
  refine isOpen_biUnion fun x _ => isOpen_biUnion fun y _ => ?_
  rw [Set.setOf_and, Set.setOf_and, Set.setOf_forall]
  refine isOpen_const.inter (isOpen_const.inter
    (isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const))
  unfold value; fun_prop

def T (r n : ℕ) : Set Coefficients := ⋃ k, test r n k

theorem T_open (r n : ℕ) : IsOpen (T r n) := isOpen_iUnion fun k => test_open r n k

theorem test_mono (r n : ℕ) : Monotone (test r n) := by
  intro a b hab c hc
  obtain ⟨x, hx, y, hy, h⟩ := hc
  exact ⟨x, samples_mono hab hx, y, samples_mono hab hy, h⟩

theorem T_anti (r : ℕ) : Antitone (T r) := by
  intro a b hab c hc
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hc
  obtain ⟨x, hx, y, hy, h1, h2, h3⟩ := hk
  exact Set.mem_iUnion.2 ⟨k, x, hx, y, hy, h1, h2, fun i => (h3 i).trans_le (tol_anti hab)⟩

def A (r : ℕ) : Set Coefficients :=
  {c | ∃ z : ℝ × ℝ, |z.1| < r ∧ |z.2| < r ∧ ∀ i, value (c i) z = 0}

def B (r : ℕ) : Set Coefficients :=
  {c | ∃ z : ℝ × ℝ, |z.1| ≤ r ∧ |z.2| ≤ r ∧ ∀ i, value (c i) z = 0}

theorem A_sub (r n : ℕ) : A r ⊆ T r n := by
  rintro c ⟨z, h1, h2, h0⟩
  let U : Set (ℝ × ℝ) := {w | |w.1| < r ∧ |w.2| < r ∧ ∀ i, |value (c i) w| < tolerance n}
  have hU : IsOpen U := by
    simp only [U]
    rw [Set.setOf_and, Set.setOf_and, Set.setOf_forall]
    refine (isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const))
    unfold value; fun_prop
  have hz : z ∈ U := ⟨h1, h2, fun i => by rw [h0 i, abs_zero]; exact tol_pos n⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (show z.1 < z.1 + ε by linarith)
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show z.2 < z.2 + ε by linarith)
  have hmem : ((x : ℝ), (y : ℝ)) ∈ U := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    constructor
    · rw [abs_lt]; constructor <;> simp <;> linarith
    · rw [abs_lt]; constructor <;> simp <;> linarith
  obtain ⟨k1, hk1⟩ := mem_samples x
  obtain ⟨k2, hk2⟩ := mem_samples y
  exact Set.mem_iUnion.2 ⟨max k1 k2, x, samples_mono (le_max_left _ _) hk1,
    y, samples_mono (le_max_right _ _) hk2, hmem.1, hmem.2.1, hmem.2.2⟩

theorem T_sub_B (r : ℕ) : (⋂ n, T r n) ⊆ B r := by
  intro c hc
  simp only [Set.mem_iInter] at hc
  have : ∀ n, ∃ z : ℝ × ℝ, z ∈ Icc (-(r : ℝ)) r ×ˢ Icc (-(r : ℝ)) r ∧
      ∀ i, |value (c i) z| < tolerance n := by
    intro n
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hc n)
    obtain ⟨x, -, y, -, hx, hy, hv⟩ := hk
    exact ⟨((x : ℝ), (y : ℝ)), Set.mk_mem_prod
      ⟨(abs_lt.1 hx).1.le, (abs_lt.1 hx).2.le⟩ ⟨(abs_lt.1 hy).1.le, (abs_lt.1 hy).2.le⟩, hv⟩
  choose z hzK hzv using this
  obtain ⟨a, haK, φ, hφ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hzK
  have ha := Set.mem_prod.1 haK
  refine ⟨a, abs_le.2 ha.1, abs_le.2 ha.2, fun i => ?_⟩
  have hcont : Continuous (fun w : ℝ × ℝ => value (c i) w) := by unfold value; fun_prop
  have h1 : Tendsto (fun m => value (c i) (z (φ m))) atTop (𝓝 (value (c i) a)) :=
    (hcont.tendsto a).comp hlim
  have h2 : Tendsto (fun m => value (c i) (z (φ m))) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun m : ℕ => 1 / ((m : ℝ) + 1))
    · intro m
      rw [Real.norm_eq_abs]
      refine (hzv (φ m) i).le.trans ?_
      unfold tolerance
      gcongr
      exact_mod_cast hφ.id_le m
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_nhds_unique h1 h2

theorem key (μ : Measure Coefficients) [IsFiniteMeasure μ] :
    μ {c | ∃ z : ℝ × ℝ, ∀ i, value (c i) z = 0} = ⨆ r : ℕ, ⨅ n : ℕ, ⨆ k : ℕ, μ (test r n k) := by
  have hsup : ∀ r n, ⨆ k, μ (test r n k) = μ (T r n) := fun r n =>
    ((test_mono r n).measure_iUnion).symm
  have hinf : ∀ r, ⨅ n, μ (T r n) = μ (⋂ n, T r n) := fun r =>
    ((T_anti r).measure_iInter (fun n => (T_open r n).measurableSet.nullMeasurableSet)
      ⟨0, measure_ne_top μ _⟩).symm
  simp only [hsup, hinf]
  have hAmono : Monotone A := by
    rintro a b hab c ⟨z, h1, h2, h0⟩
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact ⟨z, h1.trans_le this, h2.trans_le this, h0⟩
  have hS : {c : Coefficients | ∃ z : ℝ × ℝ, ∀ i, value (c i) z = 0} = ⋃ r, A r := by
    ext c
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, A]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨r1, hr1⟩ := exists_nat_gt |z.1|
      obtain ⟨r2, hr2⟩ := exists_nat_gt |z.2|
      refine ⟨max r1 r2, z, hr1.trans_le ?_, hr2.trans_le ?_, hz⟩ <;> exact_mod_cast (by omega)
    · rintro ⟨r, z, -, -, hz⟩
      exact ⟨z, hz⟩
  apply le_antisymm
  · rw [hS, hAmono.measure_iUnion]
    exact iSup_mono fun r => measure_mono (subset_iInter fun n => A_sub r n)
  · refine iSup_le fun r => ?_
    refine (measure_mono (T_sub_B r)).trans (measure_mono ?_)
    rintro c ⟨z, -, -, hz⟩
    exact ⟨z, hz⟩

end OMA.P_mo_386626

theorem OMA.solution : type_of% @OMA.S_mo_386626.main := by
  intro μ
  have : IsFiniteMeasure μ := ⟨by
    show volume.restrict cube univ < ∞
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  rw [OMA.P_mo_386626.key μ]
