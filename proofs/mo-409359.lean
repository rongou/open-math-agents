import OMAStatements.S_mo_409359

/-!
# A moving boundary for two Brownian observables

Uniform deterministic estimates identify the stochastic sums. At every
finite mesh the increments have an explicit product Gaussian law.
Completing the square in that law shifts the weighted sum on each cell by
minus its elapsed time, since the two integrands are reciprocals.
Bounded truncations establish the likelihood identity at strict
thresholds. Squaring the integrand gives the variance clock. Coupling
the finite weighted increments to Brownian increments on that clock and
using uniform convergence of the clock sums gives the boundary formula.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped unitInterval Topology BigOperators NNReal ENNReal BoundedContinuousFunction Classical
noncomputable section
open OMA.S_mo_409359
namespace WienerQuadrature

theorem clip_cont : Continuous clip := continuous_projIcc (h := zero_le_one)

theorem peak_attained (w : Path) : ∃ u, w u = peak w ∧ ∀ v, w v ≤ peak w := by
  obtain ⟨u,_,hum⟩ := isCompact_univ.exists_isMaxOn univ_nonempty w.continuous.continuousOn
  have hu (v) := hum (mem_univ v)
  have b : BddAbove (range w) := ⟨w u,by rintro _ ⟨v,rfl⟩;exact hu v⟩
  have he : peak w = w u := le_antisymm (csSup_le (range_nonempty _) (by rintro _ ⟨v,rfl⟩;exact hu v))
    (le_csSup b (mem_range_self u))
  exact ⟨u,he.symm,fun v => he ▸ hu v⟩

def gridPeak (n : ℕ) (w : Path) : ℝ :=
  (Finset.univ : Finset (Fin (n+1))).sup' Finset.univ_nonempty (fun k => w (bernstein.z k))

theorem gridPeak_limit (w : Path) : Tendsto (fun n => gridPeak n w) atTop (𝓝 (peak w)) := by
  obtain ⟨u,hu,hmax⟩ := peak_attained w
  have l : Tendsto (fun n => bernsteinApproximation n w u) atTop (𝓝 (peak w)) := by
    rw [←hu];exact (continuous_eval_const u).continuousAt.tendsto.comp (bernsteinApproximation_uniform w)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds
  · intro n
    simp only [bernsteinApproximation,ContinuousMap.sum_apply,smul_eq_mul]
    calc
      _ ≤ ∑ k : Fin (n+1), bernstein n k u * gridPeak n w :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k : Fin (n+1) => w (bernstein.z k)) (Finset.mem_univ i)) bernstein_nonneg
      _ = _ := by rw [←Finset.sum_mul,bernstein.probability,one_mul]
  · intro n;exact Finset.sup'_le _ _ fun i _ => hmax _

def gain (f w : Path) (N j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, f (node N (i+1)) * (w (node N (i+1))-w (node N i))

def derivativeData (f d : Path) : Prop :=
  ∀ x y : unitInterval, (∫ t in (x:ℝ)..(y:ℝ), d (clip t)) = f y - f x

theorem time_mem {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) : time N i ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold time; positivity, (div_le_one (by exact_mod_cast hN)).mpr (by exact_mod_cast hi)⟩

theorem coe_node {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) : (node N i : ℝ) = time N i := by
  simp [node,clip,Set.projIcc_of_mem zero_le_one (time_mem hN hi)]

theorem node_fin (N : ℕ) (i : Fin (N+1)) : node N i = bernstein.z i := by
  by_cases h : N=0
  · subst N; ext; simp [node,time,clip,Set.coe_projIcc,bernstein.z]
  · ext; exact coe_node (Nat.pos_of_ne_zero h) i.is_le

theorem node_zero (N : ℕ) : node N 0 = 0 := by ext; simp [node,clip,time,Set.coe_projIcc]

theorem cell_error (f d w : Path) (hf : derivativeData f d) {N i : ℕ} (hi : i<N)
    (ε : ℝ) (hw : ∀ t ∈ Icc (time N i) (time N (i+1)),
      |w (clip t)-w (node N i)| ≤ ε) :
    |(transform f d w (node N (i+1))-transform f d w (node N i)) -
        f (node N (i+1))*(w (node N (i+1))-w (node N i))| ≤ ‖d‖*ε/(N:ℝ) := by
  have hn : 0<N := by omega
  have lo := coe_node hn hi.le
  have up := coe_node hn (Nat.succ_le_of_lt hi)
  let a := time N i
  let b := time N (i+1)
  have hab : a≤b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) (by positivity)
  let H : ℝ → ℝ := fun t => d (clip t) * w (clip t)
  have hH : Continuous H := (d.continuous.mul w.continuous).comp clip_cont
  have hh := intervalIntegral.integral_add_adjacent_intervals (hH.intervalIntegrable (μ:=volume) 0 a)
    (hH.intervalIntegrable a b)
  have hd := hf (node N i) (node N (i+1))
  rw [lo,up] at hd
  let c := w (node N i)
  have hc : Continuous (fun t => d (clip t)*c) := (d.continuous.comp clip_cont).mul continuous_const
  have diff : (∫ t in a..b, d (clip t)*(c-w (clip t))) =
      (f (node N (i+1))-f (node N i))*c - ∫ t in a..b,H t := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable a b) (hH.intervalIntegrable a b),
      intervalIntegral.integral_mul_const, hd]
  have he : (transform f d w (node N (i+1))-transform f d w (node N i)) -
        f (node N (i+1))*(w (node N (i+1))-w (node N i)) =
        ∫ t in a..b,d (clip t)*(c-w (clip t)) := by
    change (f _*w _-f 0*w 0-(∫ t in (0:ℝ)..↑(node N (i+1)),H t)) -
      (f _*w _-f 0*w 0-(∫ t in (0:ℝ)..↑(node N i),H t))-_ = _
    rw [lo,up,diff]; dsimp [a,b,c] at *; linarith
  rw [he]
  have bh := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b)
    (f:=fun t => d (clip t)*(c-w (clip t))) (C:=‖d‖*ε) (fun t ht => by
      rw [norm_mul]; apply mul_le_mul (d.norm_coe_le_norm _) _ (norm_nonneg _) (norm_nonneg _)
      rw [Real.norm_eq_abs,abs_sub_comm];exact hw t ⟨(uIoc_of_le hab ▸ ht).1.le,(uIoc_of_le hab ▸ ht).2⟩)
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at bh
  have bl : b-a=1/(N:ℝ) := by dsimp [a,b,time]; push_cast;ring
  rw [bl] at bh
  simpa only [Real.norm_eq_abs,div_eq_mul_inv,one_mul] using bh

theorem uniform_gain (f d w : Path) (hf : derivativeData f d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ j ≤ N,
    |transform f d w (node N j)-gain f w N j| ≤ ‖d‖*ε := by
  obtain ⟨δ,hδ,hw⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous w.continuous) ε hε
  have ht : Tendsto (fun N : ℕ => (1:ℝ)/(N:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [ht.eventually_lt_const hδ,eventually_gt_atTop 0] with N hmesh hN
  have bound (i : ℕ) (hi : i<N) := cell_error f d w hf hi ε (by
    intro t ht
    apply le_of_lt
    change dist (w (clip t)) (w (node N i)) < ε
    apply hw
    change |(clip t:ℝ)-(node N i:ℝ)| < δ
    have hm : t ∈ Icc (0:ℝ) 1 :=
      ⟨(time_mem hN hi.le).1.trans ht.1, ht.2.trans (time_mem hN (by omega : i+1≤N)).2⟩
    rw [coe_node hN hi.le];simp only [clip,projIcc_of_mem zero_le_one hm]
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    apply lt_of_le_of_lt _ hmesh
    have h := ht.2
    unfold time at h ⊢; push_cast at h; rw [add_div] at h; linarith)
  intro j hj
  have odd (j : ℕ) (hj : j ≤ N) : |transform f d w (node N j)-gain f w N j| ≤
      (j:ℝ)*(‖d‖*ε/(N:ℝ)) := by
    induction j with
    | zero => simp [node_zero,gain,transform,primitive]
    | succ j ih =>
      have h := ih (by omega)
      have h' := bound j (by omega)
      rw [show gain f w N (j+1) = gain f w N j + f (node N (j+1))*(w (node N (j+1))-w (node N j)) by simp only [gain, Finset.sum_range_succ]]
      have he : transform f d w (node N (j+1)) -
          (gain f w N j + f (node N (j+1))*(w (node N (j+1))-w (node N j))) =
          (transform f d w (node N j)-gain f w N j)+
          ((transform f d w (node N (j+1))-transform f d w (node N j)) -
            f (node N (j+1))*(w (node N (j+1))-w (node N j))) := by ring
      rw [he]
      exact (abs_add_le ..).trans (by push_cast;linarith)
  apply (odd j hj).trans
  calc
    _ ≤ (N:ℝ)*(‖d‖*ε/(N:ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
    _ = _ := by field_simp

def pathIncrements (w : Path) (N : ℕ) (i : Fin N) : ℝ :=
  w (node N (i.val+1)) - w (node N i.val)

theorem running_gain (f w : Path) (N j : ℕ) (hj : j ≤ N) :
    running f (pathIncrements w N) j = gain f w N j := by
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  simp [lt_of_lt_of_le hi hj,pathIncrements]

theorem continuous_running (f : Path) {N : ℕ} (j : ℕ) :
    Continuous (fun x : Fin N → ℝ => running f x j) := by
  unfold running
  apply continuous_finsetSum
  intro i _
  by_cases hi : i < N
  · simp only [dif_pos hi]; exact continuous_const.mul (continuous_apply _)
  · simp only [dif_neg hi]; exact continuous_const

theorem finitePair_cont (g f : Path) (N : ℕ) : Continuous (finitePair g f N) := by
  apply (continuous_running g N).prodMk
  exact Continuous.finset_sup'_apply Finset.univ_nonempty (fun j _ => continuous_running f j.val)

theorem maximum_close {N : ℕ} (u v : Fin (N+1) → ℝ) (r : ℝ)
    (h : ∀ j, |u j-v j| ≤ r) : |maximum u - maximum v| ≤ r := by
  have upper {a b : Fin (N+1) → ℝ} (hab : ∀ i, a i - b i ≤ r) : maximum a ≤ maximum b + r := by
    apply Finset.sup'_le
    intro i _
    have hi : b i ≤ maximum b := Finset.le_sup' b (Finset.mem_univ i)
    linarith [hab i]
  rw [abs_le]
  constructor
  · have hu := upper (a:=v) (b:=u) (fun i => by linarith [(abs_le.mp (h i)).1])
    linarith
  · have hu := upper (a:=u) (b:=v) (fun i => (abs_le.mp (h i)).2)
    linarith

theorem uniform_gain_small (f d w : Path) (h : derivativeData f d) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, ∀ j ≤ N, |gain f w N j - transform f d w (node N j)| < r := by
  have hp : 0 < ‖d‖ + 1 := by positivity
  filter_upwards [uniform_gain f d w h (r / (‖d‖+1)) (div_pos hr hp)] with N hb j hj
  rw [abs_sub_comm]
  apply (hb j hj).trans_lt
  rw [←mul_div_assoc,div_lt_iff₀ hp]; nlinarith

theorem node_last {N : ℕ} (hn : 0 < N) : node N N = 1 := by
  ext; rw [coe_node hn le_rfl]; simp [time,hn.ne']

theorem finitePair_limit (g dg f df w : Path) (hg : derivativeData g dg) (hf : derivativeData f df) :
    Tendsto (fun N => finitePair g f N (pathIncrements w N)) atTop
      (𝓝 (transform g dg w 1,peak (transform f df w))) := by
  rw [nhds_prod_eq, Filter.tendsto_prod_iff']
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [uniform_gain_small g dg w hg ε hε,eventually_gt_atTop 0] with N h hn
    change |running g (pathIncrements w N) N - transform g dg w 1| < ε
    simpa [running_gain g w N N le_rfl,node_last hn] using h N le_rfl
  · let v := transform f df w
    have hh : Tendsto (fun N => (finitePair g f N (pathIncrements w N)).2 - gridPeak N v)
        atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [uniform_gain_small f df w hf (ε/2) (by positivity)] with N h
      simp only [Real.dist_eq,sub_zero]
      apply lt_of_le_of_lt (maximum_close _ (fun j : Fin (N+1) => v (bernstein.z j)) (ε/2) ?_) (by linarith)
      intro j
      rw [running_gain f w N j.val j.is_le,← node_fin]
      exact (h _ j.is_le).le
    simpa using hh.add (gridPeak_limit v)

def stamp (T : ℝ≥0) (N : ℕ) (i : Fin (N+1)) : ℝ≥0 := (i.val : ℝ≥0)*(T/N)

def increments {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N : ℕ) (ω : Ω) (i : Fin N) : ℝ :=
  B (stamp T N i.succ) ω - B (stamp T N i.castSucc) ω

theorem increments_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (T : ℝ≥0) (N : ℕ) :
    HasLaw (increments B T N) (noises T N) P := by
  have hm : Monotone (stamp T N) := fun i j hij => by
    apply mul_le_mul_of_nonneg_right _ (by positivity); exact_mod_cast (show i.val ≤ j.val from hij)
  apply (hB.hasIndepIncrements N _ hm).hasLaw_pi
  intro i
  have hv : nndist ((stamp T N i.succ : ℝ≥0) : ℝ) (stamp T N i.castSucc : ℝ) = T / N := by
    apply NNReal.eq
    simp only [coe_nndist,Real.dist_eq,stamp,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_natCast,
      Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
    push_cast
    rw [show ((i.val:ℝ)+1)*(T/N) - i.val*(T/N) = (T:ℝ)/N by ring, abs_of_nonneg (by positivity)]
  rw [← hv]
  exact hB.hasLaw_sub (stamp T N i.succ) (stamp T N i.castSucc)

theorem sample_increments {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N : ℕ) (ω : Ω)
    (hc : Continuous (fun t => B t ω)) :
    pathIncrements (sample B T ω) N = increments B T N ω := by
  have ha (i : Fin (N+1)) (hN : 0 < N) :
      T * unitInterval.toNNReal (node N i.val) = stamp T N i := by
    apply NNReal.eq
    simp only [stamp,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_natCast,unitInterval.coe_toNNReal,
      coe_node hN i.is_le,time]; ring
  funext i
  have hn : 0<N := Nat.zero_lt_of_lt i.isLt
  simpa only [pathIncrements,sample,dif_pos hc,ContinuousMap.coe_mk,increments,Fin.val_succ,Fin.val_castSucc]
    using congrArg₂ (fun t s : ℝ≥0 => B t ω - B s ω) (ha i.succ hn) (ha i.castSucc hn)

theorem quadrature {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (T : ℝ≥0) (g dg f df : Path) (hg : derivativeData g dg)
    (hf : derivativeData f df) (φ : (ℝ × ℝ) →ᵇ ℝ) :
    Tendsto (fun N => ∫ x, φ (finitePair g f N x) ∂noises T N) atTop
      (𝓝 (∫ ω, φ (observables g dg f df (sample B T ω)) ∂P)) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let F (n : ℕ) (ω : Ω) := φ (finitePair g f n (increments B T n ω))
  have hs n := (φ.continuous.comp (finitePair_cont g f n)).aestronglyMeasurable
    (μ := noises T n)
  have h n := increments_law hB.toIsPreBrownianReal T n
  have he n : (∫ ω, F n ω ∂P) = ∫ x, φ (finitePair g f n x) ∂noises T n :=
    (h n).integral_comp (hs n)
  simp_rw [← he]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖)
  · exact fun n => ((φ.continuous.comp (finitePair_cont g f n)).measurable.comp_aemeasurable
      (h n).aemeasurable).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => Eventually.of_forall (fun ω => φ.norm_coe_le_norm _)
  · filter_upwards [hB.cont] with ω hc
    apply φ.continuous.continuousAt.tendsto.comp
    apply (finitePair_limit g dg f df (sample B T ω) hg hf).congr
    intro n; rw [sample_increments B T n ω hc]

def ratio (v : ℝ≥0) (b x : ℝ) := Real.exp (b*x-(v:ℝ)*b^2/2)

theorem ratio_integrable (v : ℝ≥0) (b : ℝ) : Integrable (ratio v b) (gaussianReal 0 v) := by
  change Integrable (fun x => Real.exp (b*x-(v:ℝ)*b^2/2)) _
  simp_rw [Real.exp_sub]
  exact (integrable_exp_mul_gaussianReal (μ:=0) (v:=v) b).div_const _

theorem scalar_tilt (v : ℝ≥0) (b : ℝ) :
    (gaussianReal 0 v).withDensity (fun x => ENNReal.ofReal (ratio v b x)) =
      gaussianReal ((v:ℝ)*b) v := by
  by_cases hv : v=0
  · subst v; simp [ratio,dirac_withDensity]
  rw [gaussianReal_of_var_ne_zero 0 hv,gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul volume (measurable_gaussianPDF _ _) (by unfold ratio;fun_prop)]
  apply withDensity_congr_ae
  filter_upwards with x
  simp only [Pi.mul_apply,gaussianPDF_def,← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal_def,sub_zero,ratio,mul_assoc,← Real.exp_add]
  congr 2
  have hv' : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  field_simp
  ring

theorem product_tilt {n : ℕ} (v : ℝ≥0) (b : Fin n → ℝ) :
    (Measure.pi (fun _ : Fin n => gaussianReal 0 v)).withDensity
      (fun x => ENNReal.ofReal (∏ i, ratio v (b i) (x i))) =
    Measure.pi (fun i => gaussianReal ((v:ℝ)*b i) v) := by
  symm
  apply Measure.pi_eq
  intro s hs
  have hi (i : Fin n) : Integrable (ratio v (b i)) ((gaussianReal 0 v).restrict (s i)) :=
    (ratio_integrable v (b i)).restrict
  have hpos (i : Fin n) (x : ℝ) : 0 ≤ ratio v (b i) x := (Real.exp_pos _).le
  rw [withDensity_apply _ (.univ_pi hs), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
      (Eventually.of_forall (fun x => Finset.prod_nonneg (fun i _ => hpos i (x i)))),
    integral_fintype_prod_eq_prod,ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      integral_nonneg (hpos i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [← scalar_tilt v (b i),withDensity_apply _ (hs i),
    ← ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hpos i))]

theorem translate_noise {n : ℕ} (v : ℝ≥0) (b : Fin n → ℝ) :
    (Measure.pi (fun _ : Fin n => gaussianReal 0 v)).map
      (fun (x : Fin n → ℝ) i => x i + (v:ℝ)*b i) =
    Measure.pi (fun i => gaussianReal ((v:ℝ)*b i) v) := by
  let k (i : Fin n) (x : ℝ) := x + (v:ℝ)*b i
  have h i : (gaussianReal 0 v).map (k i) = gaussianReal ((v:ℝ)*b i) v := by
    simpa [k] using gaussianReal_map_add_const (μ:=0) (v:=v) ((v:ℝ)*b i)
  have (i : Fin n) : SigmaFinite ((gaussianReal 0 v).map (k i)) := by rw [h];infer_instance
  change (Measure.pi (fun _ : Fin n => gaussianReal 0 v)).map (fun x i => k i (x i)) = _
  have hm i : Measurable (k i) := by dsimp [k];fun_prop
  rw [Measure.pi_map_pi (f:=k) (μ:=fun _ => gaussianReal 0 v) (fun i => (hm i).aemeasurable)]
  simp_rw [h]

def varianceSum (T : ℝ≥0) (g : Path) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, ((T:ℝ)/N) * (g (node N (i+1)))^2

theorem riemann (h : Path) :
    Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, (1/(N:ℝ))*h (node N (i+1))) atTop
      (𝓝 (∫ t in (0:ℝ)..1,h (clip t))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous h.continuous)
    (ε/2) (by positivity)
  have hlim : Tendsto (fun N : ℕ => (1:ℝ)/N) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [hlim.eventually_lt_const hδ,eventually_gt_atTop 0] with N hn hN
  let t := time N
  have hc : Continuous (fun x => h (clip x)) := h.continuous.comp clip_cont
  have he := intervalIntegral.sum_integral_adjacent_intervals (n:=N) (a:=t)
    (fun i _ => hc.intervalIntegrable (μ:=volume) (t i) (t (i+1)))
  rw [show t 0=0 by simp [t,time],show t N=1 by simp [t,time,hN.ne']] at he
  rw [Real.dist_eq,← he,← Finset.sum_sub_distrib]
  have cell (i : ℕ) (hi : i < N) :
      |(1/(N:ℝ))*h (node N (i+1))-(∫ x in t i..t (i+1),h (clip x))| ≤ (ε/2)*(1/N) := by
    let a := t i
    let b := t (i+1)
    have hl : b-a = 1/(N:ℝ) := by dsimp [a,b,t,time];push_cast; ring
    have hab : a≤b := by linarith [show (0:ℝ)≤1/N by positivity]
    have hcst : (∫ _ in a..b, h (node N (i+1))) = (1/(N:ℝ))*h (node N (i+1)) := by
      rw [intervalIntegral.integral_const,hl,smul_eq_mul]
    rw [←hcst,←intervalIntegral.integral_sub (intervalIntegrable_const) (hc.intervalIntegrable a b)]
    have hi' : i+1 ≤ N := hi
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b)
      (f:=fun x => h (node N (i+1))-h (clip x)) (C:=ε/2) (fun x hx => by
        have hx' : x ∈ Ioc a b := by simpa [uIoc_of_le hab] using hx
        have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨(time_mem hN hi.le).1.trans hx'.1.le,hx'.2.trans (time_mem hN hi').2⟩
        apply le_of_lt
        apply hu
        change |(node N (i+1):ℝ)-(clip x:ℝ)| < δ
        rw [coe_node hN hi'];simp only [clip,projIcc_of_mem zero_le_one hx1]
        change |b-x|<δ
        rw [abs_of_nonneg (sub_nonneg.mpr hx'.2)];linarith [hx'.1])
    simpa [abs_of_nonneg (sub_nonneg.mpr hab),hl,Real.norm_eq_abs] using hh
  calc
    _ ≤ ∑ i ∈ Finset.range N, |(1/(N:ℝ))*h (node N (i+1))-(∫ x in t i..t (i+1),h (clip x))| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ Finset.range N,(ε/2)*(1/N) := Finset.sum_le_sum fun i hi => cell i (Finset.mem_range.mp hi)
    _ = ε/2 := by simp [hN.ne'];field_simp
    _ < ε := by linarith

theorem variance_limit (T : ℝ≥0) (g : Path) :
    Tendsto (varianceSum T g) atTop (𝓝 (varianceLimit T g)) := by
  let h : Path := ⟨fun x => (g x)^2,g.continuous.pow 2⟩
  have hv := (riemann h).const_mul (T:ℝ)
  apply hv.congr
  intro n
  simp only [varianceSum,Finset.mul_sum];congr 1;ext i;change (T:ℝ)*(1/n*(g _)^2) = ((T:ℝ)/n)*(g _)^2; ring

def slope (g : Path) (N : ℕ) (i : Fin N) := -g (node N (i.val+1))

def shift (T : ℝ≥0) (g : Path) {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :=
  x i + ((T:ℝ)/N)*slope g N i

def drift (T : ℝ≥0) : Path := ⟨fun u => (T:ℝ)*(u:ℝ), continuous_const.mul continuous_subtype_val⟩

theorem running_fin (g : Path) (N : ℕ) (x : Fin N → ℝ) :
    running g x N = ∑ i : Fin N,g (node N (i.val+1))*x i := by
  rw [Finset.sum_fin_eq_sum_range];rfl

theorem var_fin (T : ℝ≥0) (g : Path) (N : ℕ) :
    varianceSum T g N = ∑ i : Fin N, ((T:ℝ)/N)*(g (node N (i.val+1)))^2 := by
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi]

theorem ratio_prod (T : ℝ≥0) (g : Path) (N : ℕ) (x : Fin N → ℝ) :
    (∏ i,ratio (T/N) (slope g N i) (x i)) =
    Real.exp (-running g x N - varianceSum T g N/2) := by
  rw [running_fin,var_fin]
  simp only [ratio,slope,NNReal.coe_div,NNReal.coe_natCast,neg_mul,neg_sq,← Real.exp_sum,
    Finset.sum_sub_distrib,Finset.sum_neg_distrib,Finset.sum_div]

theorem shifted_terminal (T : ℝ≥0) (g : Path) (N : ℕ) (x : Fin N → ℝ) :
    running g (shift T g x) N = running g x N - varianceSum T g N := by
  rw [running_fin,running_fin,var_fin,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold shift slope
  ring

theorem shifted_running (T : ℝ≥0) (g f : Path) (hgf : ∀ u,g u*f u=1)
    {N j : ℕ} (hj : j≤N) (x : Fin N → ℝ) :
    running f (shift T g x) j = running f x j - (j:ℝ)*((T:ℝ)/N) := by
  have hsum : (j:ℝ)*((T:ℝ)/N) = ∑ _i ∈ Finset.range j, (T:ℝ)/N := by simp
  rw [hsum,running,running,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [dif_pos ((Finset.mem_range.mp hi).trans_le hj),shift,slope]
  have h := hgf (node N (i+1))
  linear_combination -((T:ℝ)/N)*h

theorem shifted_pair_limit (T : ℝ≥0) (g dg f df w : Path) (hg : derivativeData g dg)
    (hf : derivativeData f df) (hgf : ∀ u,g u * f u = 1) :
    Tendsto (fun N => finitePair g f N (shift T g (pathIncrements w N))) atTop
    (𝓝 (transform g dg w 1 - varianceLimit T g,peak (transform f df w-drift T))) := by
  rw [Prod.tendsto_iff]
  constructor
  · have hX : Tendsto (fun n => running g (pathIncrements w n) n) atTop (𝓝 (transform g dg w 1)) :=
      ((Prod.tendsto_iff _ _).mp (finitePair_limit g dg f df w hg hf)).1
    change Tendsto (fun n => running g (shift T g (pathIncrements w n)) n) atTop _
    simp_rw [shifted_terminal]
    exact hX.sub (variance_limit T g)
  · let v := transform f df w - drift T
    have hh : Tendsto (fun N => (finitePair g f N (shift T g (pathIncrements w N))).2 - gridPeak N v)
        atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [uniform_gain_small f df w hf (ε/2) (by positivity),eventually_gt_atTop 0] with N h hN
      simp only [Real.dist_eq,sub_zero]
      apply lt_of_le_of_lt (maximum_close _ (fun j : Fin (N+1) => v (bernstein.z j)) (ε/2) ?_) (by linarith)
      intro j
      rw [shifted_running T g f hgf j.is_le,running_gain f w N j.val j.is_le,← node_fin]
      change |gain f w N j - j.val*((T:ℝ)/N) - (transform f df w (node N j) - (T:ℝ)*(node N j:ℝ))| ≤ ε/2
      rw [coe_node hN j.is_le]
      have he : (T:ℝ)*time N j.val = j.val*((T:ℝ)/N) := by unfold time; ring
      simpa only [he,sub_sub_sub_cancel_right] using (h _ j.is_le).le
    simpa using hh.add (gridPeak_limit v)

theorem tilt_tests (T : ℝ≥0) (g : Path) (N : ℕ) (F : (Fin N → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-running g x N-varianceSum T g N/2))*F x ∂noises T N) =
      ∫⁻ x, F (shift T g x) ∂noises T N := by
  let v : ℝ≥0 := T/N
  let b := slope g N
  have hd : Measurable (fun x : Fin N → ℝ => ENNReal.ofReal (∏ i,ratio v (b i) (x i))) := by
    unfold ratio;fun_prop
  have hk : Measurable (shift T g (N:=N)) := by unfold shift;fun_prop
  simp_rw [← ratio_prod]
  let D := fun y : Fin N → ℝ => ENNReal.ofReal (∏ i,ratio v (b i) (y i))
  let μ := Measure.pi (fun _ : Fin N => gaussianReal 0 v)
  change (∫⁻ x, (D*F) x ∂μ) = _
  calc
    _ = ∫⁻ x, F x ∂μ.withDensity D := (lintegral_withDensity_eq_lintegral_mul μ hd hF).symm
    _ = ∫⁻ x, F x ∂Measure.pi (fun i => gaussianReal ((v:ℝ)*b i) v) := by rw [show μ.withDensity D = _ from product_tilt v b]
    _ = ∫⁻ x, F x ∂μ.map (shift T g) := by rw [show μ.map (shift T g) = _ from translate_noise v b]
    _ = _ := lintegral_map hF hk

def likelihood (V x : ℝ) := Real.exp (-x-V/2)

def leftCut (k : ℕ) (z V : ℝ) (p : ℝ×ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (min (k:ℝ) (likelihood V p.1)*ramp k z p.2)

def rightCut (k : ℕ) (z V : ℝ) (p : ℝ×ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (min 1 ((k:ℝ)/likelihood V p.1)*ramp k z p.2)

theorem ramp_nonneg (k : ℕ) (z y : ℝ) : 0 ≤ ramp k z y := by unfold ramp;positivity

theorem ramp_le (k : ℕ) (z y : ℝ) : ramp k z y ≤ 1 := min_le_left ..

theorem left_bound (k : ℕ) (z V : ℝ) (p : ℝ×ℝ) : leftCut k z V p ≤ ENNReal.ofReal k := by
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_right (min_le_left ..) (ramp_nonneg ..)).trans
    (by simpa using mul_le_mul_of_nonneg_left (ramp_le k z p.2) (Nat.cast_nonneg k))

theorem right_bound (k : ℕ) (z V : ℝ) (p : ℝ×ℝ) : rightCut k z V p ≤ 1 := by
  apply (ENNReal.ofReal_le_ofReal (q:=1) _).trans_eq ENNReal.ofReal_one
  exact (mul_le_mul_of_nonneg_right (min_le_left ..) (ramp_nonneg ..)).trans
    (by simpa using ramp_le k z p.2)

theorem left_cont (k : ℕ) (z : ℝ) : Continuous (fun q : ℝ × (ℝ × ℝ) => leftCut k z q.1 q.2) := by
  unfold leftCut likelihood ramp;apply ENNReal.continuous_ofReal.comp;fun_prop

theorem right_cont (k : ℕ) (z : ℝ) : Continuous (fun q : ℝ × (ℝ × ℝ) => rightCut k z q.1 q.2) := by
  unfold rightCut likelihood ramp;apply ENNReal.continuous_ofReal.comp;fun_prop (disch := first | exact fun _ => Real.exp_ne_zero _ | positivity)

theorem cut_eq (k : ℕ) (z V : ℝ) (p : ℝ×ℝ) :
    ENNReal.ofReal (likelihood V p.1)*rightCut k z V p = leftCut k z V p := by
  have h : 0 < likelihood V p.1 := Real.exp_pos _
  rw [rightCut,leftCut,← ENNReal.ofReal_mul h.le,←mul_assoc,
    mul_min_of_nonneg _ _ h.le,mul_one,show likelihood V p.1 *((k:ℝ)/likelihood V p.1) = k by field_simp,min_comm]

theorem ramp_mono (z y : ℝ) : Monotone (fun k => ramp k z y) :=
  fun i j hij => min_le_min le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (le_max_right ..))

theorem left_mono (z V : ℝ) (p : ℝ×ℝ) : Monotone (fun k => leftCut k z V p) := by
  intro i j hij
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul (min_le_min (by exact_mod_cast hij) le_rfl) (ramp_mono z p.2 hij)
    (ramp_nonneg ..) (le_min (by positivity) (Real.exp_nonneg _))

theorem right_mono (z V : ℝ) (p : ℝ×ℝ) : Monotone (fun k => rightCut k z V p) := by
  intro i j hij
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul (min_le_min le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast hij) (Real.exp_nonneg _)))
    (ramp_mono z p.2 hij) (ramp_nonneg ..) (le_min zero_le_one (div_nonneg (by positivity) (Real.exp_nonneg _)))

theorem ramp_limit (z y : ℝ) : ∀ᶠ k : ℕ in atTop, ramp k z y = if y<z then 1 else 0 := by
  by_cases hy : y<z
  · obtain ⟨n,hn⟩ := exists_nat_ge (1/(z-y))
    filter_upwards [eventually_ge_atTop n] with k hk
    have h : 1/(z-y) ≤ (k:ℝ) := hn.trans (by exact_mod_cast hk)
    simp [ramp,hy,max_eq_left (sub_nonneg.mpr hy.le),min_eq_left ((div_le_iff₀ (sub_pos.mpr hy)).mp h)]
  · simp [ramp,hy,max_eq_right (sub_nonpos.mpr (le_of_not_gt hy))]

theorem left_limit (z V : ℝ) (p : ℝ×ℝ) :
    Tendsto (fun k => leftCut k z V p) atTop
      (𝓝 (if p.2<z then ENNReal.ofReal (likelihood V p.1) else 0)) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (likelihood V p.1)
  apply tendsto_const_nhds.congr'
  filter_upwards [ramp_limit z p.2,eventually_ge_atTop n] with k hk hkn
  have h : likelihood V p.1 ≤ k := hn.trans (by exact_mod_cast hkn)
  by_cases hy : p.2<z <;> simp [leftCut,hk,hy,min_eq_right h]

theorem right_limit (z V : ℝ) (p : ℝ×ℝ) :
    Tendsto (fun k => rightCut k z V p) atTop
      (𝓝 (if p.2<z then 1 else 0)) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (likelihood V p.1)
  apply tendsto_const_nhds.congr'
  filter_upwards [ramp_limit z p.2,eventually_ge_atTop n] with k hk hkn
  have h : likelihood V p.1 ≤ k := hn.trans (by exact_mod_cast hkn)
  have hr : 1 ≤ (k:ℝ)/likelihood V p.1 := (one_le_div (Real.exp_pos _)).mpr h
  by_cases hy : p.2<z <;> simp [rightCut,hk,hy,min_eq_left hr]

theorem bounded_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (C : ℝ × (ℝ×ℝ) → ℝ≥0∞) (hc : Continuous C) (M : ℝ≥0∞) (hm : M≠⊤) (hb : ∀ p,C p≤M)
    {V : ℝ} {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 V))
    {q : ℕ → Ω → ℝ×ℝ} {Q : Ω → ℝ×ℝ} (hq : ∀ n,AEMeasurable (q n) P)
    (h : ∀ᵐ ω ∂P,Tendsto (fun n => q n ω) atTop (𝓝 (Q ω))) :
    Tendsto (fun n => ∫⁻ ω,C (v n,q n ω) ∂P) atTop (𝓝 (∫⁻ ω,C (V,Q ω) ∂P)) := by
  apply tendsto_lintegral_of_dominated_convergence' (fun _ => M)
  · intro n;exact hc.measurable.comp_aemeasurable (aemeasurable_const.prodMk (hq n))
  · exact fun n => Eventually.of_forall fun ω => hb _
  · simpa using hm
  · filter_upwards [h] with ω hω
    exact hc.continuousAt.tendsto.comp (hv.prodMk_nhds hω)

def shiftedObservables (T : ℝ≥0) (g dg f df w : Path) : ℝ×ℝ :=
  (transform g dg w 1-varianceLimit T g,peak (transform f df w - drift T))

theorem left_cut_m {α : Type*} [MeasurableSpace α] {F : α → ℝ×ℝ} (h : Measurable F) (k : ℕ) (z V : ℝ) :
    Measurable (fun x => leftCut k z V (F x)) := by
  let a := fun x : α => (V,F x)
  have ha : Measurable a := measurable_const.prodMk h
  change Measurable ((fun p : ℝ × (ℝ×ℝ) => leftCut k z p.1 p.2) ∘ a)
  exact (left_cont k z).measurable.comp ha

theorem right_cut_m {α : Type*} [MeasurableSpace α] {F : α → ℝ×ℝ} (h : Measurable F) (k : ℕ) (z V : ℝ) :
    Measurable (fun x => rightCut k z V (F x)) := by
  let a := fun x : α => (V,F x)
  have ha : Measurable a := measurable_const.prodMk h
  change Measurable ((fun p : ℝ × (ℝ×ℝ) => rightCut k z p.1 p.2) ∘ a)
  exact (right_cont k z).measurable.comp ha

set_option maxHeartbeats 1000000 in
theorem normalized_tilt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (T : ℝ≥0) (g dg f df : Path) (hg : derivativeData g dg)
    (hf : derivativeData f df) (hgf : ∀ u,g u * f u = 1) (z : ℝ) :
    (∫⁻ ω, if (observables g dg f df (sample B T ω)).2 < z
      then ENNReal.ofReal (likelihood (varianceLimit T g) (observables g dg f df (sample B T ω)).1) else 0 ∂P)
    = P {ω | (shiftedObservables T g dg f df (sample B T ω)).2 < z} := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let v := varianceSum T g
  let V := varianceLimit T g
  let Q (ω : Ω) := observables g dg f df (sample B T ω)
  let R (ω : Ω) := shiftedObservables T g dg f df (sample B T ω)
  let d := increments B T
  let q n (ω : Ω) := finitePair g f n (d n ω)
  let r n (ω : Ω) := finitePair g f n (shift T g (d n ω))
  have hd n := increments_law hB.toIsPreBrownianReal T n
  have hs n : Measurable (shift T g (N:=n)) := by unfold shift;fun_prop
  have hm n : AEMeasurable (q n) P := (finitePair_cont g f n).measurable.comp_aemeasurable (hd n).aemeasurable
  have hm' n : AEMeasurable (r n) P := ((finitePair_cont g f n).measurable.comp (hs n)).comp_aemeasurable (hd n).aemeasurable
  have hq : ∀ᵐ ω ∂P,Tendsto (fun n => q n ω) atTop (𝓝 (Q ω)) := by
    filter_upwards [hB.cont] with ω hω
    exact (finitePair_limit g dg f df (sample B T ω) hg hf).congr fun n => by
      dsimp [q,d];rw [sample_increments B T n ω hω]
  have hr : ∀ᵐ ω ∂P,Tendsto (fun n => r n ω) atTop (𝓝 (R ω)) := by
    filter_upwards [hB.cont] with ω hω
    exact (shifted_pair_limit T g dg f df (sample B T ω) hg hf hgf).congr fun n => by
      dsimp [r,d];rw [sample_increments B T n ω hω]
  have hQ := aemeasurable_of_tendsto_metrizable_ae' hm hq
  have hR := aemeasurable_of_tendsto_metrizable_ae' hm' hr
  have e (k n : ℕ) :
      (∫⁻ ω,leftCut k z (v n) (q n ω) ∂P) = ∫⁻ ω,rightCut k z (v n) (r n ω) ∂P := by
    let l (x : Fin n → ℝ) := leftCut k z (v n) (finitePair g f n x)
    let s (x : Fin n → ℝ) := rightCut k z (v n) (finitePair g f n x)
    have lm := left_cut_m (finitePair_cont g f n).measurable k z (v n)
    have sm := right_cut_m (finitePair_cont g f n).measurable k z (v n)
    change (∫⁻ ω,l (d n ω) ∂P) = ∫⁻ ω,(s ∘ shift T g) (d n ω) ∂P
    rw [(hd n).lintegral_comp lm.aemeasurable,(hd n).lintegral_comp (sm.comp (hs n)).aemeasurable]
    calc
      _ = ∫⁻ x, ENNReal.ofReal (Real.exp (-running g x n - varianceSum T g n/2))*s x ∂noises T n :=
        lintegral_congr fun x => (cut_eq k z (v n) (finitePair g f n x)).symm
      _ = _ := tilt_tests T g n s sm
  have eq_cuts (k : ℕ) : (∫⁻ ω,leftCut k z V (Q ω) ∂P) = ∫⁻ ω,rightCut k z V (R ω) ∂P := by
    have hl := bounded_limit _ (left_cont k z) _ ENNReal.ofReal_ne_top
      (fun p => left_bound k z p.1 p.2) (variance_limit T g) hm hq
    have ht := bounded_limit _ (right_cont k z) _ ENNReal.one_ne_top
      (fun p => right_bound k z p.1 p.2) (variance_limit T g) hm' hr
    exact tendsto_nhds_unique (hl.congr (e k)) ht
  have hl := lintegral_tendsto_of_tendsto_of_monotone (μ:=P)
    (fun k => (left_cont k z).measurable.comp_aemeasurable (aemeasurable_const.prodMk hQ))
    (Eventually.of_forall (fun ω => left_mono z V (Q ω)))
    (Eventually.of_forall (fun ω => left_limit z V (Q ω)))
  have ht := lintegral_tendsto_of_tendsto_of_monotone (μ:=P)
    (fun k => (right_cont k z).measurable.comp_aemeasurable (aemeasurable_const.prodMk hR))
    (Eventually.of_forall (fun ω => right_mono z V (R ω)))
    (Eventually.of_forall (fun ω => right_limit z V (R ω)))
  have eq := tendsto_nhds_unique (hl.congr eq_cuts) ht
  apply eq.trans
  exact lintegral_indicator_one₀ (nullMeasurableSet_lt hR.snd aemeasurable_const)

theorem barrierGrid_cont (T : ℝ≥0) (f : Path) (n : ℕ) : Continuous (barrierGrid T f n) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty (fun j _ => (continuous_running f j.val).sub continuous_const)

theorem barrier_eq_shift (T : ℝ≥0) (g f : Path) (hgf : ∀ u,g u*f u=1) (n : ℕ) (x : Fin n → ℝ) :
    (finitePair g f n (shift T g x)).2 = barrierGrid T f n x := by
  unfold finitePair barrierGrid
  simp only [shifted_running T g f hgf (Fin.is_le _)]

theorem actual_weight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (T : ℝ≥0) (g dg f df : Path) (hg : derivativeData g dg)
    (hf : derivativeData f df) (hgf : ∀ u,g u*f u=1) (z : ℝ) :
    weightedValue P (fun ω => observables g dg f df (sample B T ω)) z =
    ENNReal.ofReal (Real.exp (varianceLimit T g/2))*
      P {ω | peak (transform f df (sample B T ω)-drift T) < z} := by
  let V := varianceLimit T g
  let Q (ω : Ω) := observables g dg f df (sample B T ω)
  have hwt := normalized_tilt hB T g dg f df hg hf hgf z
  simp only [shiftedObservables] at hwt
  rw [← hwt]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro ω
  by_cases hy : (Q ω).2<z
  · change (if (Q ω).2<z then _ else _) = _*(if (Q ω).2<z then _ else _)
    simp only [if_pos hy,likelihood,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    congr 2;ring
  · change (if (Q ω).2<z then _ else _) = _*(if (Q ω).2<z then _ else _)
    simp [hy]

theorem barrier_limits {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (T : ℝ≥0) (g dg f df : Path) (hg : derivativeData g dg)
    (hf : derivativeData f df) (hgf : ∀ u,g u*f u=1) (z : ℝ) :
    ∃ b : ℕ → ℝ≥0∞, (∀ k,Tendsto (barrierIntegral T f z k) atTop (𝓝 (b k))) ∧
      Tendsto (fun k => ENNReal.ofReal (Real.exp (varianceLimit T g/2))*b k) atTop
      (𝓝 (weightedValue P (fun ω => observables g dg f df (sample B T ω)) z)) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let D n := increments B T n
  let y n (ω : Ω) := barrierGrid T f n (D n ω)
  let Y (ω : Ω) := peak (transform f df (sample B T ω)-drift T)
  have hm n : AEMeasurable (y n) P := (barrierGrid_cont T f n).measurable.comp_aemeasurable
    (increments_law hB.toIsPreBrownianReal T n).aemeasurable
  have hh : ∀ᵐ ω ∂P, Tendsto (fun n => y n ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [hB.cont] with ω hc
    have h := ((Prod.tendsto_iff _ _).mp (shifted_pair_limit T g dg f df (sample B T ω) hg hf hgf)).2
    apply h.congr
    intro n
    rw [sample_increments B T n ω hc,barrier_eq_shift T g f hgf]
  let a (k : ℕ) (t : ℝ) := ENNReal.ofReal (ramp k z t)
  have ha k : Continuous (a k) := by unfold a ramp;apply ENNReal.continuous_ofReal.comp;fun_prop
  have hb k t : a k t ≤ 1 := (ENNReal.ofReal_le_ofReal (ramp_le k z t)).trans_eq ENNReal.ofReal_one
  have hY := aemeasurable_of_tendsto_metrizable_ae' hm hh
  refine ⟨fun k => ∫⁻ ω,a k (Y ω) ∂P,?_,?_⟩
  · intro k
    have he n := (increments_law hB.toIsPreBrownianReal T n).lintegral_comp
      ((ha k).comp (barrierGrid_cont T f n)).aemeasurable
    change Tendsto (fun n => ∫⁻ x,a k (barrierGrid T f n x) ∂noises T n) _ _
    simp only [Function.comp_apply] at he
    simp_rw [← he]
    exact tendsto_lintegral_of_dominated_convergence' (fun _ => 1)
      (fun n => (ha k).measurable.comp_aemeasurable (hm n))
      (fun n => Eventually.of_forall fun ω => hb k (y n ω)) (by simp)
      (hh.mono fun ω hω => (ha k).continuousAt.tendsto.comp hω)
  · rw [actual_weight hB T g dg f df hg hf hgf z]
    apply ENNReal.Tendsto.const_mul _ (Or.inr ENNReal.ofReal_ne_top)
    have hl := lintegral_tendsto_of_tendsto_of_monotone (μ:=P)
      (fun k => (ha k).measurable.comp_aemeasurable hY)
      (Eventually.of_forall (fun ω i j hij => ENNReal.ofReal_le_ofReal (ramp_mono z (Y ω) hij)))
      (F:=fun ω => if Y ω < z then 1 else 0) (Eventually.of_forall (fun ω => by
        apply tendsto_const_nhds.congr'
        filter_upwards [ramp_limit z (Y ω)] with k hk
        by_cases h : Y ω<z <;> simp [a,hk,h]))
    change Tendsto (fun k => ∫⁻ ω,a k (Y ω) ∂P) atTop (𝓝 (P {ω | Y ω<z}))
    simpa only [Function.comp_apply,show (∫⁻ ω,if Y ω<z then (1:ℝ≥0∞) else 0 ∂P) =
      P {ω | Y ω<z} from lintegral_indicator_one₀ (nullMeasurableSet_lt hY aemeasurable_const)] using hl

theorem partial_riemann (h : Path) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ j≤N,
    |(∑ i ∈ Finset.range j, (1/(N:ℝ))*h (node N (i+1))) -
      (∫ t in (0:ℝ)..↑(node N j),h (clip t))| < ε := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous h.continuous)
    (ε/2) (by positivity)
  have hlim : Tendsto (fun N : ℕ => (1:ℝ)/N) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [hlim.eventually_lt_const hδ,eventually_gt_atTop 0] with N hn hN j hj
  let t := time N
  have hc : Continuous (fun x => h (clip x)) := h.continuous.comp clip_cont
  have he := intervalIntegral.sum_integral_adjacent_intervals (n:=j) (a:=t)
    (fun i _ => hc.intervalIntegrable (μ:=volume) (t i) (t (i+1)))
  rw [show t 0=0 by simp [t,time]] at he
  rw [coe_node hN hj,← he,← Finset.sum_sub_distrib]
  have cell (i : ℕ) (hi : i < N) :
      |(1/(N:ℝ))*h (node N (i+1))-(∫ x in t i..t (i+1),h (clip x))| ≤ (ε/2)*(1/N) := by
    let a := t i
    let b := t (i+1)
    have hl : b-a = 1/(N:ℝ) := by dsimp [a,b,t,time];push_cast; ring
    have hab : a≤b := by linarith [show (0:ℝ)≤1/N by positivity]
    have hcst : (∫ _ in a..b, h (node N (i+1))) = (1/(N:ℝ))*h (node N (i+1)) := by
      rw [intervalIntegral.integral_const,hl,smul_eq_mul]
    rw [←hcst,←intervalIntegral.integral_sub (intervalIntegrable_const) (hc.intervalIntegrable a b)]
    have hi' : i+1 ≤ N := hi
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b)
      (f:=fun x => h (node N (i+1))-h (clip x)) (C:=ε/2) (fun x hx => by
        have hx' : x ∈ Ioc a b := by simpa [uIoc_of_le hab] using hx
        have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨(time_mem hN hi.le).1.trans hx'.1.le,hx'.2.trans (time_mem hN hi').2⟩
        apply le_of_lt
        apply hu
        change |(node N (i+1):ℝ)-(clip x:ℝ)| < δ
        rw [coe_node hN hi'];simp only [clip,projIcc_of_mem zero_le_one hx1]
        change |b-x|<δ
        rw [abs_of_nonneg (sub_nonneg.mpr hx'.2)];linarith [hx'.1])
    simpa [abs_of_nonneg (sub_nonneg.mpr hab),hl,Real.norm_eq_abs] using hh
  calc
    _ ≤ ∑ i ∈ Finset.range j, |(1/(N:ℝ))*h (node N (i+1))-(∫ x in t i..t (i+1),h (clip x))| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ Finset.range j,(ε/2)*(1/N) := Finset.sum_le_sum fun i hi => cell i ((Finset.mem_range.mp hi).trans_le hj)
    _ ≤ (N:ℝ)*((ε/2)*(1/N)) := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
    _ = ε/2 := by field_simp
    _ < ε := by linarith

def ticks (T : ℝ≥0) (f : Path) (n j : ℕ) : ℝ≥0 :=
  ∑ i ∈ Finset.range j, (NNReal.mk ((f (node n (i+1)))^2) (sq_nonneg _))*(T/n)

theorem clock_cont (T : ℝ≥0) (f : Path) : Continuous (clockTime T f) :=
  Continuous.subtype_mk (continuous_const.mul (primitive (f*f)).continuous) _

theorem clock_approx (T : ℝ≥0) (f : Path) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j≤n, dist (ticks T f n j) (clockTime T f (node n j)) < ε := by
  have ht : 0 < (T:ℝ)+1 := by positivity
  filter_upwards [partial_riemann (f*f) (ε/(T+1)) (div_pos hε ht)] with n h j hj
  let a := ∑ i ∈ Finset.range j,(1/(n:ℝ))*(f (node n (i+1)))^2
  have he : (ticks T f n j : ℝ) = (T:ℝ)*a := by
    simp only [ticks,NNReal.coe_sum,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_natCast,a,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _;change (f (node n (i+1)))^2*((T:ℝ)/n) = (T:ℝ)*(1/n*(f (node n (i+1)))^2); ring
  change |(ticks T f n j:ℝ)-(T:ℝ)*primitive (f*f) (node n j)|<ε
  rw [he,←mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ (T:ℝ) by positivity)]
  have hh : |a-primitive (f*f) (node n j)| < ε/(T+1) := by
    simpa only [a,primitive,ContinuousMap.coe_mk,ContinuousMap.mul_apply,sq] using h j hj
  calc
    _ ≤ (T:ℝ)*(ε/(T+1)) := mul_le_mul_of_nonneg_left hh.le T.2
    _ < ε := by rw [←mul_div_assoc,div_lt_iff₀ ht];nlinarith

def clockSample {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (f : Path) (ω : Ω) : Path := by
  classical
  exact if h : Continuous (fun t => B t ω) then ⟨fun u => B (clockTime T f u) ω,h.comp (clock_cont T f)⟩ else 0

def clockPeak {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (f : Path) (ω : Ω) :=
  peak (clockSample B T f ω-drift T)

theorem sampled_clock_close {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (f : Path) (ω : Ω)
    (hw : Continuous (fun t => B t ω)) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j≤n, |B (ticks T f n j) ω-B (clockTime T f (node n j)) ω|<ε := by
  obtain ⟨K,hK⟩ := (isCompact_range (clock_cont T f)).bddAbove
  have hu := (isCompact_Icc (a:=(0:ℝ≥0)) (b:=K+1)).uniformContinuousOn_of_continuous hw.continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  filter_upwards [clock_approx T f (min 1 δ) (lt_min zero_lt_one hδ)] with n h j hj
  have hb : clockTime T f (node n j) ≤ K := hK (mem_range_self _)
  have hh := h j hj
  apply hd (ticks T f n j) _ (clockTime T f (node n j)) _ (lt_of_lt_of_le hh (min_le_right ..))
  · refine ⟨zero_le,?_⟩
    have hr : |(ticks T f n j:ℝ)-(clockTime T f (node n j):ℝ)| < 1 := hh.trans_le (min_le_left ..)
    change (ticks T f n j:ℝ) ≤ (K:ℝ)+1
    have hb' : (clockTime T f (node n j):ℝ) ≤ (K:ℝ) := hb
    linarith [(abs_lt.mp hr).2]
  · exact ⟨zero_le,hb.trans (le_add_of_nonneg_right zero_le_one)⟩

def cellVariance (T : ℝ≥0) (f : Path) {n : ℕ} (i : Fin n) : ℝ≥0 :=
  NNReal.mk ((f (node n (i.val+1)))^2) (sq_nonneg _) * (T/n)

def scaleCells (f : Path) {n : ℕ} (x : Fin n → ℝ) (i : Fin n) := f (node n (i.val+1))*x i

def clockInc {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (f : Path) (n : ℕ) (ω : Ω) (i : Fin n) :=
  B (ticks T f n (i.val+1)) ω - B (ticks T f n i.val) ω

theorem scaled_law (T : ℝ≥0) (f : Path) (n : ℕ) :
    HasLaw (scaleCells f (n:=n)) (Measure.pi (fun i : Fin n => gaussianReal 0 (cellVariance T f i))) (noises T n) := by
  refine ⟨Measurable.aemeasurable (measurable_pi_lambda _ (fun i => measurable_const.mul (measurable_pi_apply i))),?_⟩
  let a (i : Fin n) := f (node n (i.val+1))
  let k (i : Fin n) (x : ℝ) := a i * x
  have h i : (gaussianReal 0 (T/n)).map (k i) = gaussianReal 0 (cellVariance T f i) := by
    simpa only [k,cellVariance,a,mul_zero] using gaussianReal_map_const_mul (μ:=0) (v:=T/n) (a i)
  have (i : Fin n) : SigmaFinite ((gaussianReal 0 (T/n)).map (k i)) := by rw [h];infer_instance
  have hm i : Measurable (k i) := by dsimp [k];fun_prop
  change (Measure.pi (fun _ : Fin n => gaussianReal 0 (T/n))).map (fun x i => k i (x i)) = _
  rw [Measure.pi_map_pi (f:=k) (μ:=fun _ => gaussianReal 0 (T/n)) (fun i => (hm i).aemeasurable)]
  simp_rw [h]

theorem clock_inc_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (T : ℝ≥0) (f : Path) (n : ℕ) :
    HasLaw (clockInc B T f n) (Measure.pi (fun i : Fin n => gaussianReal 0 (cellVariance T f i))) P := by
  let t (j : Fin (n+1)) := ticks T f n j.val
  have hm : Monotone t := fun i j hij => Finset.sum_le_sum_of_subset (Finset.range_mono hij)
  apply (hB.hasIndepIncrements n t hm).hasLaw_pi
  intro i
  have hv : nndist (t i.succ : ℝ) (t i.castSucc : ℝ) = cellVariance T f i := by
    apply NNReal.eq
    simp only [coe_nndist,Real.dist_eq,t,ticks,Fin.val_succ,Fin.val_castSucc,
      Finset.sum_range_succ,NNReal.coe_add,add_sub_cancel_left,cellVariance]
    exact abs_of_nonneg (NNReal.coe_nonneg _)
  rw [← hv]
  exact hB.hasLaw_sub (t i.succ) (t i.castSucc)

theorem barrier_scaled (T : ℝ≥0) (f : Path) (n : ℕ) (x : Fin n → ℝ) :
    barrierGrid T 1 n (scaleCells f x) = barrierGrid T f n x := by
  unfold barrierGrid running scaleCells
  simp only [ContinuousMap.one_apply,one_mul]

theorem prefix_clock {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (f : Path) (n : ℕ)
    (ω : Ω) {j : ℕ} (hj : j≤n) :
    running 1 (clockInc B T f n ω) j = B (ticks T f n j) ω - B 0 ω := by
  rw [running]
  calc
    _ = ∑ i ∈ Finset.range j, (B (ticks T f n (i+1)) ω - B (ticks T f n i) ω) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [clockInc,(Finset.mem_range.mp hi).trans_le hj]
    _ = _ := by rw [Finset.sum_range_sub (fun i => B (ticks T f n i) ω) j];simp [ticks]

theorem clock_peak_limit {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (f : Path) (ω : Ω)
    (hw : Continuous (fun t => B t ω)) (hz : B 0 ω=0) :
    Tendsto (fun n => barrierGrid T 1 n (clockInc B T f n ω)) atTop (𝓝 (clockPeak B T f ω)) := by
  let w := clockSample B T f ω - drift T
  have hh : Tendsto (fun n => barrierGrid T 1 n (clockInc B T f n ω)-gridPeak n w) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [sampled_clock_close B T f ω hw (ε/2) (by positivity),eventually_gt_atTop 0] with n h hn
    simp only [Real.dist_eq,sub_zero]
    apply lt_of_le_of_lt (maximum_close _ (fun j : Fin (n+1) => w (bernstein.z j)) (ε/2) ?_) (by linarith)
    intro j
    rw [prefix_clock B T f n ω j.is_le,hz,sub_zero,←node_fin]
    change |B (ticks T f n j) ω - _ - (clockSample B T f ω (node n j) - (T:ℝ)*(node n j:ℝ))| ≤ ε/2
    simp only [clockSample,dif_pos hw,ContinuousMap.coe_mk]
    rw [coe_node hn j.is_le]
    have he : (T:ℝ)*time n j = j.val*((T:ℝ)/n) := by unfold time;ring
    simpa only [he,sub_sub_sub_cancel_right] using (h j j.is_le).le
  simpa [clockPeak,w] using hh.add (gridPeak_limit w)

theorem finite_clock_test {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (T : ℝ≥0) (f : Path) (n : ℕ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F (barrierGrid T f n x) ∂noises T n) =
      ∫⁻ ω,F (barrierGrid T 1 n (clockInc B T f n ω)) ∂P := by
  let K (x : Fin n → ℝ) := F (barrierGrid T 1 n x)
  have hm : Measurable K := hF.comp (barrierGrid_cont T 1 n).measurable
  calc
    _ = ∫⁻ x,K (scaleCells f x) ∂noises T n :=
      lintegral_congr fun x => congrArg F (barrier_scaled T f n x).symm
    _ = ∫⁻ x,K x ∂Measure.pi (fun i : Fin n => gaussianReal 0 (cellVariance T f i)) :=
      (scaled_law T f n).lintegral_comp hm.aemeasurable
    _ = _ := ((clock_inc_law hB T f n).lintegral_comp hm.aemeasurable).symm

theorem brownian_boundary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (T : ℝ≥0) (g dg f df : Path) (hg : derivativeData g dg)
    (hf : derivativeData f df) (hgf : ∀ u,g u*f u=1) (z : ℝ) :
    weightedValue P (fun ω => observables g dg f df (sample B T ω)) z =
      ENNReal.ofReal (Real.exp (varianceLimit T g/2)) * P {ω | clockPeak B T f ω<z} := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let Y := clockPeak B T f
  let y n (ω : Ω) := barrierGrid T 1 n (clockInc B T f n ω)
  have hm n : AEMeasurable (y n) P :=
    (barrierGrid_cont T 1 n).measurable.comp_aemeasurable (clock_inc_law hB.toIsPreBrownianReal T f n).aemeasurable
  have h : ∀ᵐ ω ∂P,Tendsto (fun n => y n ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [hB.cont,hB.eval_zero_ae_eq_zero] with ω hc hz using clock_peak_limit B T f ω hc hz
  have hY := aemeasurable_of_tendsto_metrizable_ae' hm h
  let a (k : ℕ) (t : ℝ) := ENNReal.ofReal (ramp k z t)
  have ha k : Continuous (a k) := by unfold a ramp;apply ENNReal.continuous_ofReal.comp;fun_prop
  have hb k t : a k t ≤ 1 := (ENNReal.ofReal_le_ofReal (ramp_le k z t)).trans_eq ENNReal.ofReal_one
  obtain ⟨b,hb₁,hb₂⟩ := barrier_limits hB T g dg f df hg hf hgf z
  have eqk k : b k = ∫⁻ ω, a k (Y ω) ∂P := by
    have l := tendsto_lintegral_of_dominated_convergence' (fun _ => 1)
      (fun n => (ha k).measurable.comp_aemeasurable (hm n))
      (fun n => Eventually.of_forall fun ω => hb k (y n ω)) (by simp)
      (h.mono fun ω hω => (ha k).continuousAt.tendsto.comp hω)
    exact tendsto_nhds_unique ((hb₁ k).congr (fun n =>
      finite_clock_test hB.toIsPreBrownianReal T f n (a k) (ha k).measurable)) l
  have hl := lintegral_tendsto_of_tendsto_of_monotone (μ:=P)
    (fun k => (ha k).measurable.comp_aemeasurable hY)
    (Eventually.of_forall (fun ω i j hij => ENNReal.ofReal_le_ofReal (ramp_mono z (Y ω) hij)))
    (F:=fun ω => if Y ω<z then 1 else 0) (Eventually.of_forall (fun ω => by
      apply tendsto_const_nhds.congr'
      filter_upwards [ramp_limit z (Y ω)] with k hk
      by_cases hy : Y ω<z <;> simp [a,hk,hy]))
  have e : (∫⁻ ω, if Y ω<z then (1:ℝ≥0∞) else 0 ∂P) = P {ω | Y ω<z} :=
    lintegral_indicator_one₀ (nullMeasurableSet_lt hY aemeasurable_const)
  rw [e] at hl
  simp_rw [eqk] at hb₂
  exact tendsto_nhds_unique hb₂ (ENNReal.Tendsto.const_mul hl (Or.inr ENNReal.ofReal_ne_top))

theorem node_step {N i : ℕ} (hi : i<N) :
    (node N (i+1):ℝ)-(node N i:ℝ) = 1/(N:ℝ) := by
  have hn : 0<N := Nat.zero_lt_of_lt hi
  rw [coe_node hn hi,coe_node hn hi.le]
  unfold time;push_cast;ring

theorem coefficient_step (f d : Path) (hf : derivativeData f d) {N i : ℕ} (hi : i<N) :
    |f (node N (i+1))-f (node N i)| ≤ ‖d‖*(1/(N:ℝ)) := by
  rw [← hf]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(node N i:ℝ)) (b:=(node N (i+1):ℝ)) (f:=fun x => d (clip x))
    (C:=‖d‖) (fun x _ => d.norm_coe_le_norm _)
  simpa only [Real.norm_eq_abs,node_step hi,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/N)] using h

theorem left_uniform (f d w : Path) (hf : derivativeData f d) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ j ≤ N, |leftGain f w N j-transform f d w (node N j)|<ε := by
  let r := ε/(2*(‖d‖+1))
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous w.continuous) r hr
  have ht : Tendsto (fun N : ℕ => (1:ℝ)/N) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [ht.eventually_lt_const hδ,eventually_gt_atTop 0,uniform_gain_small f d w hf (ε/2) (by positivity)]
    with N hmesh hN he j hj
  have hinc (i : ℕ) (hi : i<N) : |w (node N (i+1))-w (node N i)| ≤ r := by
    apply le_of_lt
    apply hu
    change |(node N (i+1):ℝ)-(node N i:ℝ)|<δ
    simpa only [node_step hi,abs_of_nonneg (by positivity : (0:ℝ)≤1/N)] using hmesh
  have diff : |leftGain f w N j-gain f w N j|≤ (j:ℝ)*((‖d‖*(1/N))*r) := by
    rw [leftGain,gain,←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _i ∈ Finset.range j,(‖d‖*(1/N))*r := by
        apply Finset.sum_le_sum
        intro i hi
        have hlt := (Finset.mem_range.mp hi).trans_le hj
        rw [←sub_mul,abs_mul,abs_sub_comm (f _)]
        exact mul_le_mul (coefficient_step f d hf hlt) (hinc i hlt) (abs_nonneg _) (by positivity)
      _ = _ := by simp
  have full : |leftGain f w N j-gain f w N j| ≤ ‖d‖*r := by
    apply diff.trans
    calc
      _ ≤ (N:ℝ)*((‖d‖*(1/N))*r) := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
      _ = _ := by field_simp
  have hr' : ‖d‖*r < ε/2 := by
    dsimp [r];rw [←mul_div_assoc,div_lt_iff₀ (by positivity)];nlinarith
  calc
    _ ≤ |leftGain f w N j-gain f w N j| + |gain f w N j-transform f d w (node N j)| := abs_sub_le ..
    _ < ε := by linarith [he j hj]

theorem data_of_extension (f d : Path) (F : ℝ→ℝ)
    (he : ∀ x : unitInterval,F x=f x)
    (hd : ∀ x : unitInterval,HasDerivAt F (d x) x) : derivativeData f d := by
  intro x y
  rw [←he x,←he y]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    have hm : t ∈ Icc (0:ℝ) 1 := uIcc_subset_Icc x.2 y.2 ht
    simpa only [clip,projIcc_of_mem zero_le_one hm] using hd ⟨t,hm⟩
  · exact (d.continuous.comp clip_cont).intervalIntegrable ..

theorem source_data (T : ℝ≥0) (a da : C(ℝ,ℝ)) (h : ∀ u : unitInterval,
      HasDerivAt a (da ((T:ℝ)*(u:ℝ))) ((T:ℝ)*(u:ℝ))) (hpos : ∀ u, window T a u≠0) :
    derivativeData (window T a) (derivativeWindow T da) ∧
    derivativeData (reciprocal (window T a) hpos)
      (reciprocalDerivative (window T a) (derivativeWindow T da) hpos) := by
  let F (t : ℝ) := a ((T:ℝ)*t)
  have hh (u : unitInterval) : HasDerivAt F ((derivativeWindow T da) u) u := by
    have h' := (h u).comp (u:ℝ) ((hasDerivAt_id (u:ℝ)).const_mul (T:ℝ))
    simpa only [F,derivativeWindow,window,ContinuousMap.mul_apply,ContinuousMap.const_apply,ContinuousMap.coe_mk,
      mul_one,mul_comm,Function.comp_def,id_eq] using h'
  refine ⟨data_of_extension _ _ F (fun _ => rfl) hh,data_of_extension _ _ (fun t => (F t)⁻¹) (fun _ => rfl) ?_⟩
  intro u
  have h' := (hh u).inv (hpos u)
  have he : reciprocalDerivative (window T a) (derivativeWindow T da) hpos u =
      -(derivativeWindow T da u)/(F u)^2 := by
    change -(derivativeWindow T da u)*((F u)⁻¹)^2 = -derivativeWindow T da u/(F u)^2
    simp [div_eq_mul_inv,inv_pow]
  rw [he];exact h'

theorem boundary_set {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (T : ℝ≥0) (f : Path) (z : ℝ) :
    P {ω | clockPeak B T f ω<z} = P {ω | ∀ u : unitInterval, B (clockTime T f u) ω < z+(T:ℝ)*(u:ℝ)} := by
  apply measure_congr
  filter_upwards [hB.cont] with ω hc
  obtain ⟨u,hu,hm⟩ := peak_attained (clockSample B T f ω - drift T)
  have hv (j : unitInterval) : (clockSample B T f ω - drift T) j = B (clockTime T f j) ω-(T:ℝ)*(j:ℝ) := by
    simp [clockSample,hc,drift]
  apply propext
  change peak (clockSample B T f ω - drift T)<z ↔ _
  constructor
  · intro hz j
    have hj := (hm j).trans_lt hz
    rw [hv] at hj;linarith
  · intro hz
    rw [←hu,hv];linarith [hz u]

theorem real_boundary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (T : ℝ≥0) (g dg f df : Path) (hg : derivativeData g dg)
    (hf : derivativeData f df) (hgf : ∀ u,g u*f u=1) (z : ℝ) :
    (∫ ω, if peak (transform f df (sample B T ω))<z then Real.exp (-(transform g dg (sample B T ω) 1)) else 0 ∂P) =
    Real.exp (varianceLimit T g/2) * (P {ω | ∀ u : unitInterval, B (clockTime T f u) ω < z+(T:ℝ)*(u:ℝ)}).toReal := by
  let Q (ω : Ω) := observables g dg f df (sample B T ω)
  have hm : AEMeasurable Q P := by
    apply aemeasurable_of_tendsto_metrizable_ae' (f:=fun n ω => finitePair g f n (increments B T n ω))
      (fun n => (finitePair_cont g f n).measurable.comp_aemeasurable (increments_law hB.toIsPreBrownianReal T n).aemeasurable)
    filter_upwards [hB.cont] with ω hc
    exact (finitePair_limit g dg f df (sample B T ω) hg hf).congr fun n => by rw [sample_increments B T n ω hc]
  let l (p : ℝ×ℝ) := if p.2<z then ENNReal.ofReal (Real.exp (-p.1)) else 0
  have hl : Measurable l := by dsimp [l];apply Measurable.ite (measurableSet_lt measurable_snd measurable_const) _ measurable_const;fun_prop
  have ht (p : ℝ×ℝ) : l p < ∞ := by by_cases hp : p.2<z <;> simp [l,hp]
  have he := integral_toReal (hl.comp_aemeasurable hm) (Eventually.of_forall (fun ω => ht (Q ω)))
  have hw := brownian_boundary hB T g dg f df hg hf hgf z
  rw [boundary_set hB T f z] at hw
  calc
    _ = ∫ ω, (l (Q ω)).toReal ∂P := by
      apply integral_congr_ae
      filter_upwards with ω
      change (if (Q ω).2<z then Real.exp (-(Q ω).1) else 0) = (l (Q ω)).toReal
      by_cases hp : (Q ω).2<z <;> simp [l,hp,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    _ = (weightedValue P Q z).toReal := he
    _ = _ := by rw [hw,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _)]

end WienerQuadrature

open WienerQuadrature

theorem OMA.solution : type_of% @OMA.S_mo_409359.main := by
  intro Ω _ P B hB T a da hs ha
  let f := window T a
  let df := derivativeWindow T da
  have hp : ∀ u,f u≠0 := fun u => ne_of_gt (zero_lt_one.trans_le (ha u).1)
  let g := reciprocal f hp
  let dg := reciprocalDerivative f df hp
  have h := source_data T a da hs hp
  have hf : derivativeData f df := h.1
  have hg : derivativeData g dg := h.2
  have hgf (u : unitInterval) : g u * f u = 1 := inv_mul_cancel₀ (hp u)
  refine ⟨?_, quadrature hB T g dg f df hg hf,real_boundary hB T g dg f df hg hf hgf,
    barrier_limits hB T g dg f df hg hf hgf⟩
  intro w ε hε
  filter_upwards [left_uniform g dg w hg ε hε,left_uniform f df w hf ε hε] with n h1 h2 j hj
  exact ⟨h1 j hj,h2 j hj⟩
