import OMAReductions.R_mo_421333_R1

open MeasureTheory Set Filter Topology
open OMA.S_mo_421333 OMA.R_mo_421333_R1
open scoped ENNReal

private def shift (u : Plane) (A : Set Plane) := (fun x => x + u) '' A

private theorem shift_mass (A : Set Plane) (u : Plane) : volume (shift u A) = volume A := by
  unfold shift
  simp_rw [add_comm _ u]
  exact measure_vadd volume u A

private theorem ball_ratio {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    volume (Metric.ball (0 : Plane) r) / volume (Metric.ball (0 : Plane) R) =
      ENNReal.ofReal ((r / R) ^ 2) := by
  rw [EuclideanSpace.volume_ball_fin_two, EuclideanSpace.volume_ball_fin_two]
  rw [ENNReal.mul_div_mul_right _ _ (by positivity : (ENNReal.ofReal Real.pi) ≠ 0)
    (ENNReal.ofReal_ne_top)]
  rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_pow hR.le]
  rw [div_pow]
  rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hR)]


theorem OMA.solution : OMA.R_mo_421333_R1.H2 := by
  classical
  intro L K W σ hLF hK hW hσ hArea hCover hPair
  obtain ⟨rw, hrwPos, hRw⟩ := hW.exists_pos_norm_le
  obtain ⟨rk, hrkPos, hRk⟩ := hK.isBounded.exists_pos_norm_le
  let C : ℝ := rw + rk + 1
  let dens : ℝ → ℝ≥0∞ := fun R =>
    volume ((⋃₀ {A | ∃ u ∈ L, A = shift u K}) ∩ Metric.ball (0 : Plane) R) /
      volume (Metric.ball (0 : Plane) R)
  let lower : ℝ → ℝ≥0∞ := fun R =>
    σ * (volume (Metric.ball (0 : Plane) (R - C)) / volume (Metric.ball (0 : Plane) R))
  have hCpos : 0 < C := by dsimp [C]; linarith
  have hdiv : Tendsto (fun R : ℝ => C / R) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hreal : Tendsto (fun R : ℝ => (R - C) / R) atTop (𝓝 1) := by
    have h' : Tendsto (fun R : ℝ => 1 - C / R) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
    apply h'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    field_simp
  have hfactor : Tendsto (fun R : ℝ => ENNReal.ofReal (((R - C) / R) ^ 2)) atTop (𝓝 1) := by
    have hsquare : Tendsto (fun R : ℝ => ((R - C) / R) ^ 2) atTop (𝓝 1) := by
      simpa using hreal.pow 2
    change Tendsto (ENNReal.ofReal ∘ fun R : ℝ => ((R - C) / R) ^ 2) atTop (𝓝 1)
    simpa using (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).comp hsquare
  have hratio : Tendsto
      (fun R : ℝ => volume (Metric.ball (0 : Plane) (R - C)) /
        volume (Metric.ball (0 : Plane) R)) atTop (𝓝 1) := by
    apply hfactor.congr'
    filter_upwards [eventually_gt_atTop C] with R hR
    exact (ball_ratio (by linarith) (by linarith)).symm
  have hlower : Tendsto lower atTop (𝓝 σ) := by
    dsimp [lower]
    simpa using ENNReal.Tendsto.const_mul (a := σ) hratio
      (Or.inl (by norm_num : (1 : ℝ≥0∞) ≠ 0))
  have hevent : ∀ᶠ R in atTop, lower R ≤ dens R := by
    filter_upwards [eventually_gt_atTop C] with R hRC
    let r : ℝ := R - C
    have hr : 0 < r := by dsimp [r]; linarith
    have hR : 0 < R := by linarith
    let U : Set Plane := {u | u ∈ L ∧ ‖u‖ ≤ r + rw}
    have hU : U.Finite := hLF (r + rw)
    let s : Finset Plane := hU.toFinset
    have hmem (u : Plane) (hu : u ∈ s) : u ∈ L ∧ ‖u‖ ≤ r + rw := by
      simpa [s, U] using hU.mem_toFinset.mp hu
    let V : Set Plane := ⋃ u ∈ (s : Set Plane), shift u W
    have hball : Metric.ball (0 : Plane) r ⊆ V := by
      intro x hx
      obtain ⟨u, huL, hxW⟩ := hCover x
      rcases hxW with ⟨w, hwW, hEq⟩
      have hxnorm : ‖x‖ < r := by simpa [Metric.mem_ball] using hx
      have huEq : u = x - w := by
        change w + u = x at hEq
        calc
          u = (w + u) - w := by abel
          _ = x - w := by rw [hEq]
      have huNorm : ‖u‖ ≤ r + rw := by
        calc
          ‖u‖ = ‖x - w‖ := by rw [huEq]
          _ ≤ ‖x‖ + ‖w‖ := norm_sub_le _ _
          _ ≤ r + rw := add_le_add hxnorm.le (hRw w hwW)
      have huS : u ∈ s := by
        apply hU.mem_toFinset.mpr
        exact ⟨huL, huNorm⟩
      change x ∈ ⋃ u ∈ (s : Set Plane), shift u W
      exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨huS, ⟨w, hwW, hEq⟩⟩⟩
    have hmassW (u : Plane) : volume (shift u W) = volume W := shift_mass W u
    have hvolV : volume V ≤ (s.card : ℝ≥0∞) * volume W := by
      calc
        volume V ≤ ∑ u ∈ s, volume (shift u W) := by
          simpa [V] using (measure_biUnion_finset_le s (fun u => shift u W))
        _ = (s.card : ℝ≥0∞) * volume W := by simp [hmassW]
    let Q : Set Plane := ⋃ u ∈ (s : Set Plane), shift u K
    have hpair : Set.Pairwise (↑s)
        (fun u v => AEDisjoint volume (shift u K) (shift v K)) := by
      intro u hu v hv huv
      change volume (shift u K ∩ shift v K) = 0
      exact (hPair u (hmem u hu).1 v (hmem v hv).1 huv).measure_zero volume
    have hcompact (u : Plane) : IsCompact (shift u K) := by
      dsimp [shift]
      exact hK.image (continuous_id.add continuous_const)
    have hmeas : ∀ u ∈ s, NullMeasurableSet (shift u K) volume := by
      intro u hu
      exact (hcompact u).measurableSet.nullMeasurableSet
    have hvolQ : volume Q = (s.card : ℝ≥0∞) * volume K := by
      calc
        volume Q = ∑ u ∈ s, volume (shift u K) := by
          dsimp [Q]
          exact measure_biUnion_finset₀ hpair hmeas
        _ = (s.card : ℝ≥0∞) * volume K := by simp [shift_mass]
    have hQsubset : Q ⊆ (⋃₀ {A | ∃ u ∈ L, A = shift u K}) ∩ Metric.ball (0 : Plane) R := by
      intro x hx
      change x ∈ ⋃ u ∈ (s : Set Plane), shift u K at hx
      rcases Set.mem_iUnion.mp hx with ⟨u, hu⟩
      rcases Set.mem_iUnion.mp hu with ⟨hus, hxK⟩
      rcases hxK with ⟨y, hyK, rfl⟩
      have hyNorm : ‖y‖ ≤ rk := hRk y hyK
      have huNorm : ‖u‖ ≤ r + rw := (hmem u hus).2
      have hxNorm : ‖y + u‖ ≤ rk + (r + rw) := (norm_add_le _ _).trans (add_le_add hyNorm huNorm)
      have hsum : rk + (r + rw) = R - 1 := by dsimp [r, C]; ring
      constructor
      · apply Set.mem_sUnion.mpr
        refine ⟨shift u K, ⟨u, (hmem u hus).1, rfl⟩, ?_⟩
        exact ⟨y, hyK, rfl⟩
      · have : ‖y + u‖ < R := by rw [hsum] at hxNorm; linarith
        simpa [Metric.mem_ball] using this
    have hbig : σ * volume (Metric.ball (0 : Plane) r) ≤ volume Q := by
      calc
        σ * volume (Metric.ball (0 : Plane) r) ≤ σ * volume V := by
          gcongr
        _ ≤ σ * ((s.card : ℝ≥0∞) * volume W) := by
          simpa [mul_comm] using mul_le_mul_left hvolV σ
        _ = (s.card : ℝ≥0∞) * (σ * volume W) := by ac_rfl
        _ ≤ (s.card : ℝ≥0∞) * volume K := by gcongr
        _ = volume Q := hvolQ.symm
    have hnum : σ * volume (Metric.ball (0 : Plane) r) ≤
        volume ((⋃₀ {A | ∃ u ∈ L, A = shift u K}) ∩ Metric.ball (0 : Plane) R) :=
      hbig.trans (measure_mono hQsubset)
    have hdivle := ENNReal.div_le_div_right hnum (volume (Metric.ball (0 : Plane) R))
    have hlowerEq : lower R = (σ * volume (Metric.ball (0 : Plane) r)) /
        volume (Metric.ball (0 : Plane) R) := by
      dsimp [lower, r]
      rw [mul_div_assoc]
    exact hlowerEq.symm ▸ hdivle
  have hliminf : σ ≤ Filter.liminf dens atTop := by
    calc
      σ = Filter.liminf lower atTop := hlower.liminf_eq.symm
      _ ≤ Filter.liminf dens atTop := Filter.liminf_le_liminf hevent
  have hgoal : σ ≤ Filter.limsup dens atTop := hliminf.trans Filter.liminf_le_limsup
  simpa [upperDensity, dens, shift] using hgoal
