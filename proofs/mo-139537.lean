import OMAStatements.S_mo_139537

/- Shortening of @jh005479-sudo's quadrature proof (#183326).
   Treat clipping by the two lattice inequalities, with a square
   estimate at either extreme, and use a single evaluation map
   to transport both matrix-law estimates to each entry. -/

/-!
# Gaussian quadrature for a noncommuting matrix pencil

Use a single common bin index for the whole random matrix. The clipped
integer grid approximates x with error at most (1+x²)/N. The matrix
exponential along the Hermitian pencil is |t| ‖C‖-Lipschitz. Differentiate
a product of two unitary paths to obtain this estimate directly in the
operator norm. Integrating the quantization error uses only the second
Gaussian moment. Bounded convergence gives the entire joint law.

Question by Winton. The project desk note by @davidNbreslauer gives a
separate mixed-moment analysis. This proof uses finite Gaussian bins and
a quantitative coupling bound.
-/

open OMA.S_mo_139537

open NormedSpace Set
open scoped Matrix.Norms.L2Operator

namespace GaussianMatrix

private theorem unitary_path {n : ℕ} {A : Mat n} (h : star A = -A) (s : ℝ) :
    exp (s • A) ∈ unitary (Mat n) := by
  let : NormedAlgebra ℚ (Mat n) := .restrictScalars ℚ ℂ (Mat n)
  apply exp_mem_unitary_of_mem_skewAdjoint
  change star (s • A) = -(s • A)
  simp [h]

theorem skew_exp_lipschitz {n : ℕ} {A B : Mat n} (ha : star A = -A) (hb : star B = -B) :
    ‖exp A - exp B‖ ≤ ‖A-B‖ := by
  let f := fun s : ℝ => exp (s • A) * exp ((1-s) • B)
  let g := fun s : ℝ => exp (s • A) * (A-B) * exp ((1-s) • B)
  have hd (s : ℝ) : HasDerivAt f (g s) s := by
    have h₁ := hasDerivAt_exp_smul_const A s
    have hs : HasDerivAt (fun u : ℝ => 1-u) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
    have h₂ := (hasDerivAt_exp_smul_const' B (1-s)).scomp s hs
    have hprod := h₁.mul h₂
    change HasDerivAt (fun u : ℝ => exp (u • A) * exp ((1-u) • B)) _ s at hprod
    convert hprod using 1 <;> simp [f,g,Function.comp_def] <;> noncomm_ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := f) (f' := g) (C := ‖A-B‖) (fun s _ => (hd s).hasDerivWithinAt) (fun s _ => by
      dsimp [g]
      rw [CStarRing.norm_mul_mem_unitary _ (unitary_path hb (1-s)),
        CStarRing.norm_mem_unitary_mul _ (unitary_path ha s)])
  simpa [f] using h

theorem evolution_bound {n : ℕ} {A C : Mat n} (ha : IsSelfAdjoint A) (hc : IsSelfAdjoint C)
    (t x y : ℝ) : ‖evolution A C t x - evolution A C t y‖ ≤ |t| * ‖C‖ * |x-y| := by
  have skew (z : ℝ) : star (t • (Complex.I • (A + z • C))) = -(t • (Complex.I • (A + z • C))) := by
    simp [star_add,ha.star_eq,hc.star_eq,add_comm]
  have h := skew_exp_lipschitz (skew x) (skew y)
  unfold evolution
  refine h.trans ?_
  rw [← smul_sub, ← smul_sub, add_sub_add_left_eq_sub, ← sub_smul]
  simp [norm_smul,Real.norm_eq_abs,mul_comm,mul_left_comm]

open MeasureTheory Set

noncomputable def bin (N : ℕ) (x : ℝ) : ℤ :=
  max (-(radius N)) (min (radius N) ⌈(N:ℝ)*x⌉)

theorem bin_mem (N : ℕ) (x : ℝ) : bin N x ∈ Finset.Icc (-(radius N)) (radius N) := by
  have : 0 ≤ radius N := sq_nonneg _
  simp only [bin, Finset.mem_Icc]
  exact ⟨le_max_left _ _, max_le (by omega) (min_le_left _ _)⟩

theorem bin_measurable (N : ℕ) : Measurable (bin N) := by unfold bin; fun_prop

theorem quantization_error (N : ℕ) (hN : 0<N) (x : ℝ) :
    |node N (bin N x) - x| ≤ (1+x^2)/N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hle := Int.le_ceil ((N:ℝ)*x)
  have hlt := Int.ceil_lt_add_one ((N:ℝ)*x)
  rw [node, div_sub' hn.ne', abs_div, abs_of_pos hn, div_le_div_iff_of_pos_right hn, bin]
  push_cast [radius]
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
  constructor
  · exact le_max_of_le_right (le_min (by nlinarith [sq_nonneg ((N:ℝ)-x)]) (by nlinarith))
  · exact max_le (by nlinarith [sq_nonneg ((N:ℝ)+x)]) (min_le_of_right_le (by nlinarith))

theorem fiber_mass (μ : Measure ℝ) (N : ℕ) (hn : 0<N) (k : ℤ)
    (hk : k ∈ Finset.Icc (-radius N) (radius N)) :
    μ.real {x : ℝ | bin N x = k} = binMass μ N k := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hr : 0 < radius N := by unfold radius; positivity
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hk
  have upper (x : ℝ) (k : ℤ) : ⌈(N:ℝ)*x⌉ ≤ k ↔ x ≤ node N k := by
    rw [Int.ceil_le,node,le_div_iff₀ hn',mul_comm]
  have lower (x : ℝ) (k : ℤ) : k ≤ ⌈(N:ℝ)*x⌉ ↔ node N (k-1) < x := by
    rw [show k ≤ ⌈(N:ℝ)*x⌉ ↔ k-1 < ⌈(N:ℝ)*x⌉ by omega,Int.lt_ceil,node,div_lt_iff₀ hn',mul_comm]
  unfold binMass
  split_ifs with h₁ h₂
  · congr 1
    ext x
    change max _ (min _ _) = k ↔ x ≤ node N k
    rw [← upper]; omega
  · congr 1
    ext x
    change max _ (min _ _) = k ↔ node N (k-1) < x
    rw [← lower]; omega
  · congr 1
    ext x
    change max _ (min _ _) = k ↔ node N (k-1) < x ∧ x ≤ node N k
    rw [← lower,← upper]; omega

theorem grid_integral (μ : Measure ℝ) [IsFiniteMeasure μ] (N : ℕ) (hn : 0<N)
    (v : ℤ → ℝ) :
    (∫ x, v (bin N x) ∂μ) = ∑ k ∈ Finset.Icc (-radius N) (radius N), binMass μ N k * v k := by
  classical
  let K := Finset.Icc (-radius N) (radius N)
  let cell := fun k : ℤ => {x : ℝ | bin N x = k}
  have hc (k : ℤ) : MeasurableSet (cell k) := (bin_measurable N) (measurableSet_singleton k)
  have split (x : ℝ) : v (bin N x) = ∑ k ∈ K, (cell k).indicator (fun _ => v k) x := by
    symm
    rw [Finset.sum_eq_single_of_mem (bin N x) (bin_mem N x)]
    · simp [cell]
    · intro k _ h
      exact Set.indicator_of_notMem (by simpa [cell] using Ne.symm h) _
  calc
    _ = ∫ x, ∑ k ∈ K, (cell k).indicator (fun _ => v k) x ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall split)
    _ = ∑ k ∈ K, ∫ x, (cell k).indicator (fun _ => v k) x ∂μ :=
      integral_finsetSum K fun k _ => (integrable_const _).indicator (hc k)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [integral_indicator_const _ (hc k), smul_eq_mul, ← fiber_mass μ N hn k hk]

open Filter ProbabilityTheory
open scoped NNReal Topology BoundedContinuousFunction

theorem evolution_lipschitz {n : ℕ} {A C : Mat n} (ha : IsSelfAdjoint A) (hc : IsSelfAdjoint C)
    (t : ℝ) : LipschitzWith (‖t‖₊ * ‖C‖₊) (evolution A C t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [dist_eq_norm,Real.norm_eq_abs] using evolution_bound ha hc t x y

private theorem node_tendsto (x : ℝ) : Tendsto (fun N : ℕ => node N (bin N x)) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    _ (tendsto_const_div_atTop_nhds_zero_nat (1+x^2))
  filter_upwards [eventually_ge_atTop 1] with N hn
  simpa [Real.dist_eq] using quantization_error N hn x

theorem quadrature_limit {n : ℕ} {A C : Mat n} (ha : IsSelfAdjoint A) (hc : IsSelfAdjoint C)
    (t : ℝ) (v : ℝ≥0) (φ : Mat n →ᵇ ℝ) :
    Tendsto (fun N => quadrature A C t v N φ) atTop
      (𝓝 (∫ x, φ (evolution A C t x) ∂gaussianReal 0 v)) := by
  let f := fun x : ℝ => φ (evolution A C t x)
  have cf : Continuous f := φ.continuous.comp (evolution_lipschitz ha hc t).continuous
  have meas (N : ℕ) : Measurable (fun x => f (node N (bin N x))) :=
    (measurable_of_countable (f := fun k : ℤ => f (node N k))).comp (bin_measurable N)
  have h := tendsto_integral_of_dominated_convergence (μ := gaussianReal 0 v) (fun _ => ‖φ‖)
    (fun N => (meas N).aestronglyMeasurable) (integrable_const _)
    (fun N => Eventually.of_forall fun x => φ.norm_coe_le_norm _)
    (f := f) (Eventually.of_forall fun x => cf.continuousAt.tendsto.comp (node_tendsto x))
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hn
  exact grid_integral _ N hn (fun k => f (node N k))

private theorem gaussian_sq (v : ℝ≥0) : (∫ x : ℝ, x^2 ∂gaussianReal 0 v) = v := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa [integral_id_gaussianReal] using h

theorem quadrature_error {n : ℕ} {A C : Mat n} (ha : IsSelfAdjoint A) (hc : IsSelfAdjoint C)
    (t : ℝ) (v : ℝ≥0) (φ : Mat n →ᵇ ℝ) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (N : ℕ) (hN : 0 < N) :
    |quadrature A C t v N φ - (∫ x, φ (evolution A C t x) ∂gaussianReal 0 v)| ≤
      K * |t| * ‖C‖ * (1 + (v:ℝ)) / N := by
  let μ := gaussianReal 0 v
  let f := fun x : ℝ => φ (evolution A C t x)
  let g := fun x : ℝ => f (node N (bin N x))
  let L : ℝ := K * |t| * ‖C‖
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hmeas : Measurable f := (φ.continuous.comp (evolution_lipschitz ha hc t).continuous).measurable
  have hgmeas : Measurable g := (measurable_of_countable (f := fun k : ℤ => f (node N k))).comp (bin_measurable N)
  have hf : Integrable f μ := (integrable_const ‖φ‖).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun x => φ.norm_coe_le_norm _)
  have hg : Integrable g μ := (integrable_const ‖φ‖).mono' hgmeas.aestronglyMeasurable
    (Eventually.of_forall fun x => φ.norm_coe_le_norm _)
  have hs : Integrable (fun x : ℝ => x^2) μ := (memLp_id_gaussianReal (μ:=0) (v:=v) 2).integrable_sq
  have hb : Integrable (fun x : ℝ => L*((1+x^2)/N)) μ :=
    (((integrable_const (1:ℝ)).add hs).div_const (N:ℝ)).const_mul L
  have hbound (x : ℝ) : |g x-f x| ≤ L*((1+x^2)/N) := by
    have hh := (hφ.comp (evolution_lipschitz ha hc t)).dist_le_mul (node N (bin N x)) x
    apply le_trans _ (mul_le_mul_of_nonneg_left (quantization_error N hN x) hL)
    simpa [g,f,L,Real.dist_eq,Real.norm_eq_abs,mul_assoc] using hh
  have hgrid := grid_integral μ N hN (fun k => f (node N k))
  change (∫ x, g x ∂μ) = quadrature A C t v N φ at hgrid
  rw [← hgrid]
  change |(∫ x, g x ∂μ) - ∫ x, f x ∂μ| ≤ _
  rw [← integral_sub hg hf, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x, ‖g x-f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, L*((1+x^2)/N) ∂μ :=
      integral_mono (hg.sub hf).norm hb (fun x => hbound x)
    _ = _ := by
      rw [integral_const_mul,integral_div,integral_add (integrable_const _) hs,integral_const]
      simp [μ,gaussian_sq,L,mul_div_assoc]

private theorem entry_norm {n : ℕ} (M : Mat n) (i j : Fin n) : ‖M i j‖ ≤ ‖M‖ := by
  let b : EuclideanSpace ℂ (Fin n) := PiLp.single 2 j 1
  let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M
  have h := (PiLp.norm_apply_le (T b) i).trans (T.le_opNorm b)
  have hentry : (T b) i = M i j := by
    change (M.mulVec (Pi.single j 1)) i = M i j
    simp
  simpa [hentry,b,T,Matrix.l2_opNorm_toEuclideanCLM] using h

end GaussianMatrix

open GaussianMatrix ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_139537.main := by
  constructor
  · intro v N hN
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [← fiber_mass _ N hN k hk]
      exact ENNReal.toReal_nonneg
    · simpa using (grid_integral (gaussianReal 0 v) N hN (fun _ => (1:ℝ))).symm
  · intro n A C ha hc t v
    let ev (i j : Fin n) : C(Mat n, ℂ) :=
      ⟨fun M => M i j, continuous_apply_apply i j⟩
    refine ⟨quadrature_limit ha hc t v,
      fun φ _ hφ N hN => quadrature_error ha hc t v φ hφ N hN,
      fun i j φ => quadrature_limit ha hc t v (φ.compContinuous (ev i j)), ?_⟩
    intro i j φ K hφ N hN
    have he : LipschitzWith 1 (ev i j) := by
      apply LipschitzWith.of_dist_le_mul
      intro M L
      change dist (M i j) (L i j) ≤ (1:ℝ) * dist M L
      simpa [dist_eq_norm] using entry_norm (M-L) i j
    exact quadrature_error ha hc t v (φ.compContinuous (ev i j)) (K:=K)
      (by simpa using hφ.comp he) N hN
