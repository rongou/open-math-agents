import OMAReductions.R_mo_225299_R1

/-!
# Large deviations for exponential weights on a unary rooted tree

Credit: @Interne52105110.
A rooted subtree is necessarily an initial segment. For its weight sum the
cumulant generating function is minus n times log(1 - t). Chernoff bounds
give the upper estimates. Tilting at t = 1 - 1/y gives mean n*y and variance
n*y^2, so every fixed neighborhood of y captures at least half the tilted
mass for sufficiently large n. Undoing the tilt gives the matching lower estimates.
-/

open OMA.S_mo_225299

namespace UnaryTree225299

def edge (i : ℕ) : Edge 1 :=
  ⟨List.replicate (i+1) 0, by simp⟩

theorem edge_injective : Function.Injective edge := by
  intro i j h
  have hh := congrArg (fun e : Edge 1 => e.val.length) h
  simpa [edge] using hh

theorem edge_surjective : Function.Surjective edge := by
  intro e
  have he : 0 < e.val.length := List.length_pos_iff.mpr e.property
  refine ⟨e.val.length - 1, Subtype.ext ?_⟩
  change List.replicate (e.val.length - 1 + 1) (0 : Fin 1) = e.val
  rw [show e.val.length - 1 + 1 = e.val.length by omega]
  exact (List.eq_replicate_of_mem (fun _ _ => Subsingleton.elim _ _)).symm

def edges (n : ℕ) : Finset (Edge 1) :=
  (Finset.range n).map ⟨edge, edge_injective⟩

theorem edge_mem {i n : ℕ} : edge i ∈ edges n ↔ i < n := by
  simp [edges]

theorem card_edges (n : ℕ) : (edges n).card = n := by simp [edges]

theorem predecessor (i : ℕ) : (edge (i+1)).val.dropLast = (edge i).val := by
  change (List.replicate ((i+1)+1) (0 : Fin 1)).dropLast = _
  rw [List.replicate_succ']
  simp [edge]

theorem rooted_edges (n : ℕ) : Rooted (edges n) := by
  intro e he hne
  obtain ⟨i,rfl⟩ := edge_surjective e
  cases i with
  | zero => simp [edge] at hne
  | succ i =>
    have heq : (⟨(edge (i+1)).val.dropLast,hne⟩ : Edge 1) = edge i := Subtype.ext (predecessor i)
    rw [heq]
    exact edge_mem.mpr (by have := edge_mem.mp he; omega)

theorem mem_initial {T : Finset (Edge 1)} (hT : Rooted T) {m : ℕ} (hm : edge m ∈ T) :
    ∀ j ≤ m, edge j ∈ T := by
  induction m with
  | zero => intro j hj; simpa [show j = 0 by omega] using hm
  | succ m ih =>
    have hp : (edge (m+1)).val.dropLast ≠ [] := (predecessor m) ▸ (edge m).property
    have hx := hT _ hm hp
    have he : (⟨(edge (m+1)).val.dropLast,hp⟩ : Edge 1) = edge m := Subtype.ext (predecessor m)
    rw [he] at hx
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl|hj
    · exact hm
    · exact ih hx j (by omega)

theorem unique_rooted {T : Finset (Edge 1)} (hT : Rooted T) :
    T = edges T.card := by
  apply Finset.eq_of_subset_of_card_le _ (by rw [card_edges])
  intro e he
  obtain ⟨m,rfl⟩ := edge_surjective e
  apply edge_mem.mpr
  have hsub : edges (m+1) ⊆ T := by
    intro x hx
    obtain ⟨j,rfl⟩ := edge_surjective x
    exact mem_initial hT he j (by have := edge_mem.mp hx; omega)
  have hc := Finset.card_le_card hsub
  rwa [card_edges] at hc

theorem average_eq {Ω : Type*} (weight : Edge 1 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    minAverage weight n ω = (∑ i ∈ Finset.range n, weight (edge i) ω) / (n:ℝ) := by
  classical
  let v := (∑ i ∈ Finset.range n, weight (edge i) ω) / (n:ℝ)
  have hv : (∑ e ∈ edges n, weight e ω) / (n:ℝ) = v := by simp [edges,v]
  unfold minAverage
  have hset : {x : ℝ | ∃ T : Finset (Edge 1), T.card = n ∧ Rooted T ∧
        x = (∑ e ∈ T, weight e ω) / (n:ℝ)} = {v} := by
    ext x
    constructor
    · rintro ⟨T,ht,hT,rfl⟩
      have hh := unique_rooted hT
      rw [ht] at hh
      simpa only [hh,Set.mem_singleton_iff] using hv
    · rintro (rfl : x = v)
      exact ⟨edges n,card_edges n,rooted_edges n,hv.symm⟩
  rw [hset,csInf_singleton]

end UnaryTree225299

open Filter MeasureTheory ProbabilityTheory Set Real Finset
open scoped ENNReal Topology ProbabilityTheory

namespace ExpRates225299

theorem standard_mgf {t : ℝ} (ht : t < 1) :
    mgf id (expMeasure 1) t = (1-t)⁻¹ := by
  change (∫ x : ℝ, Real.exp (t*x) ∂volume.withDensity (gammaPDF 1 1)) = _
  have hpdf : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal 1 1).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul (μ := volume) hpdf
    (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))]
  calc
    _ = ∫ x : ℝ, (Ici (0:ℝ)).indicator (fun z => Real.exp ((t-1)*z)) x := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      change ((exponentialPDF 1 x).toReal : ℝ) * Real.exp (t*x) = _
      by_cases hx : 0 ≤ x
      · rw [exponentialPDF_of_nonneg hx, ENNReal.toReal_ofReal (by positivity),
          Set.indicator_of_mem (show x ∈ Ici (0:ℝ) from hx), one_mul, one_mul, ← Real.exp_add]
        congr 1
        ring
      · rw [exponentialPDF_of_neg (lt_of_not_ge hx), Set.indicator_of_notMem (show x ∉ Ici (0:ℝ) from hx)]
        simp
    _ = _ := by
      rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
        integral_exp_mul_Ioi (by linarith) 0]
      simp only [mul_zero, exp_zero]
      field_simp [show t-1 ≠ 0 by linarith, show 1-t ≠ 0 by linarith]; ring

theorem sample_mgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} (hi : iIndepFun Y μ)
    (hy : ∀ i, Measurable (Y i) ∧ Measure.map (Y i) μ = expMeasure 1)
    (n : ℕ) {t : ℝ} (ht : t < 1) :
    mgf (∑ i ∈ range n, Y i) μ t = ((1-t)⁻¹)^n := by
  rw [hi.mgf_sum (fun i => (hy i).1)]
  have he (i : ℕ) : mgf (Y i) μ t = (1-t)⁻¹ := by
    rw [← mgf_id_map (hy i).1.aemeasurable, (hy i).2]
    exact standard_mgf ht
  simp [he]

theorem sample_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} (hi : iIndepFun Y μ)
    (hy : ∀ i, Measurable (Y i) ∧ Measure.map (Y i) μ = expMeasure 1)
    (n : ℕ) {t : ℝ} (ht : t < 1) :
    Integrable (fun ω => exp (t * (∑ i ∈ range n, Y i) ω)) μ := by
  by_contra hn
  have hh := mgf_undef hn
  rw [sample_mgf hi hy n ht] at hh
  exact (pow_ne_zero _ (inv_ne_zero (ne_of_gt (by linarith)))) hh

theorem sample_cgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} (hi : iIndepFun Y μ)
    (hy : ∀ i, Measurable (Y i) ∧ Measure.map (Y i) μ = expMeasure 1)
    (n : ℕ) {t : ℝ} (ht : t < 1) :
    cgf (∑ i ∈ range n, Y i) μ t = -(n:ℝ) * log (1-t) := by
  rw [cgf,sample_mgf hi hy n ht, Real.log_pow, Real.log_inv];ring

end ExpRates225299

open Filter MeasureTheory ProbabilityTheory Set Real Finset
open scoped ENNReal Topology ProbabilityTheory

namespace ExpRates225299

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S : Ω → ℝ} {N : ℝ}

omit [IsProbabilityMeasure μ] in
theorem tilt_moments (hcgf : ∀ t < 1, cgf S μ t = -N * log (1-t))
    (hInt : ∀ t < 1, Integrable (fun ω => exp (t*S ω)) μ)
    (t : ℝ) (ht : t < 1) :
    (∫ ω, S ω ∂(μ.tilted (t * S ·))) = N / (1-t) ∧
    variance S (μ.tilted (t * S ·)) = N / (1-t)^2 := by
  have htI : t ∈ interior (integrableExpSet S μ) :=
    interior_maximal (fun z hz => hInt z hz) isOpen_Iio ht
  have d1 (v : ℝ) (hv : v<1) : deriv (cgf S μ) v = N/(1-v) := by
    have hc : cgf S μ =ᶠ[𝓝 v] (fun u => -N * log (1-u)) :=
      (gt_mem_nhds hv).mono (fun u hu => hcgf u hu)
    rw [hc.deriv_eq]
    have dh := (((hasDerivAt_const v (1:ℝ)).sub (hasDerivAt_id v)).log
      (show (fun _ : ℝ => (1:ℝ)) v - id v ≠ 0 by dsimp; linarith)).const_mul (-N)
    convert! dh.deriv using 1; simp; ring
  refine ⟨(integral_tilted_mul_self htI).trans (d1 t ht), ?_⟩
  rw [variance_tilted_mul htI, show 2 = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hc : deriv (cgf S μ) =ᶠ[𝓝 t] (fun v => N/(1-v)) :=
    (gt_mem_nhds ht).mono (fun v hv => d1 v hv)
  rw [hc.deriv_eq]
  have dh := (hasDerivAt_const t N).div ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t))
    (show (fun _ : ℝ => (1:ℝ)) t - id t ≠ 0 by dsimp;linarith)
  have dh' : HasDerivAt (fun v : ℝ => N/(1-v)) _ t := dh
  simpa using dh'.deriv

theorem measure_half_local {t y δ : ℝ} (hS : Measurable S)
    (ht : t ∈ interior (integrableExpSet S μ))
    (hmean : ∫ ω, S ω ∂(μ.tilted (t * S ·)) = N*y)
    (hvar : variance S (μ.tilted (t * S ·)) = N*y^2)
    (hδ : 0 < δ) (hN : 0 < N) (hn : 2*y^2 ≤ N*δ^2) :
    1/2 ≤ (μ.tilted (t * S ·)).real {ω | |S ω - N*y| < N*δ} := by
  let ν := μ.tilted (t*S ·)
  have hi : t ∈ integrableExpSet S μ := interior_subset ht
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hi
  let F : Set Ω := {ω | |S ω - N*y| < N*δ}
  have hF : MeasurableSet F := measurableSet_lt ((hS.sub_const _).abs) measurable_const
  have hc := meas_ge_le_variance_div_sq (μ:=ν) (X:=S) (c:=N*δ)
    (memLp_tilted_mul ht 2) (mul_pos hN hδ)
  change ν {ω | N*δ ≤ |S ω - ∫ w, S w ∂(μ.tilted (t * S ·))|} ≤
      ENNReal.ofReal (variance S (μ.tilted (t*S ·))/(N*δ)^2) at hc
  rw [hmean,hvar] at hc
  have hF' : Fᶜ = {ω | N*δ ≤ |S ω-N*y|} := by ext w; simp [F,not_lt]
  have htail : ν.real Fᶜ ≤ 1/2 := by
    rw [hF']
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    apply h.trans
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg hN.le (sub_nonneg.mpr hn)]
  have he := measureReal_add_measureReal_compl (μ:=ν) hF
  simp at he
  change 1/2 ≤ ν.real F
  linarith


/-- On F, the density of the tilted law relative to the original law is at most exp(B). -/
theorem untilt_bound {t B : ℝ} (hint : Integrable (fun ω => exp (t*S ω)) μ)
    (F : Set Ω) (hF : MeasurableSet F)
    (hB : ∀ ω ∈ F, t*S ω-cgf S μ t ≤ B) :
    (μ.tilted (t*S ·)).real F ≤ exp B * μ.real F := by
  rw [Measure.real, tilted_mul_apply_eq_ofReal_integral_cgf F hint, ENNReal.toReal_ofReal
    (setIntegral_nonneg hF (fun w _ => (exp_pos _).le))]
  have hint' : Integrable (fun ω => exp (t*S ω-cgf S μ t)) μ := by
    simpa only [exp_sub] using hint.div_const (exp (cgf S μ t))
  calc
    _ ≤ ∫ _ in F, exp B ∂μ :=
      setIntegral_mono_on hint'.integrableOn (integrable_const _).integrableOn hF
        (fun ω hω => exp_le_exp.mpr (hB ω hω))
    _ = _ := by simp [mul_comm]
end ExpRates225299

open Filter MeasureTheory ProbabilityTheory Set Real Finset
open scoped ENNReal Topology ProbabilityTheory

namespace ExpRates225299

noncomputable def J (x : ℝ) : ℝ := x-1-log x

theorem exp_parameter {y : ℝ} (hy : 0 < y) :
    let t := 1-y⁻¹
    t < 1 ∧ 1-t = y⁻¹ ∧ t*y = y-1 := by
  dsimp
  refine ⟨by linarith [inv_pos.mpr hy], by ring, ?_⟩
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S : ℕ → Ω → ℝ}
  (hS : ∀ n, Measurable (S n))
  (hcgf : ∀ n t, t<1 → cgf (S n) μ t = -(n:ℝ)*log (1-t))
  (hint : ∀ n t, t<1 → Integrable (fun ω => exp (t*S n ω)) μ)

include hS hcgf hint in
theorem local_lower (y δ b : ℝ) (hy : 0<y) (hδ : 0<δ)
    (hb : J y + |1-y⁻¹| *δ < b) (A : ℝ → Prop)
    (hA : ∀ z : ℝ, |z-y| < δ → A z) :
    ∀ᶠ n : ℕ in atTop, exp (-(n:ℝ)*b) ≤ μ.real {ω | A (S n ω/(n:ℝ))} := by
  let t := 1-y⁻¹
  let C := J y + |t| *δ
  have hbC : 0 < b-C := sub_pos.mpr hb
  obtain ⟨ht, ht1, hty⟩ := exp_parameter hy
  change t<1 at ht
  change 1-t=y⁻¹ at ht1
  change t*y=y-1 at hty
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*y^2/δ^2)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (log 2/(b-C))),
    eventually_ge_atTop 1] with n hn hnb hn0
  have hN : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let F : Set Ω := {ω | |S n ω - (n:ℝ)*y| < (n:ℝ)*δ}
  have hF : MeasurableSet F := measurableSet_lt (((hS n).sub_const _).abs) measurable_const
  have he := tilt_moments (hcgf n) (hint n) t ht
  rw [ht1] at he
  have hmean : ∫ ω, S n ω ∂(μ.tilted (t * S n ·)) = (n:ℝ)*y := by
    simpa [div_eq_mul_inv] using he.1
  have hvar : variance (S n) (μ.tilted (t * S n ·)) = (n:ℝ)*y^2 := by
    simpa [div_eq_mul_inv,inv_pow] using he.2
  have htI : t ∈ interior (integrableExpSet (S n) μ) :=
    interior_maximal (fun z hz => hint n z hz) isOpen_Iio ht
  have prob := measure_half_local (μ:=μ) (hS n) htI hmean hvar hδ hN
    ((div_le_iff₀ (sq_pos_of_pos hδ)).mp hn)
  have ub := untilt_bound (μ:=μ) (S:=S n) (t:=t) (B:=(n:ℝ)*C) (hint n t ht) F hF (by
    intro w hw
    change |S n w - (n:ℝ)*y| < (n:ℝ)*δ at hw
    rw [hcgf n t ht,ht1,log_inv]
    have hmul : t*(S n w - (n:ℝ)*y) ≤ |t| * ((n:ℝ)*δ) := (le_abs_self (t*(S n w - (n:ℝ)*y))).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw.le (abs_nonneg t))
    dsimp [C,J]
    calc
      _ = (n:ℝ)*(t*y-log y) + t*(S n w - (n:ℝ)*y) := by ring
      _ ≤ (n:ℝ)*(t*y-log y) + |t| *((n:ℝ)*δ) := by linarith
      _ = _ := by rw [hty]; ring)
  have hsub : F ⊆ {ω | A (S n ω / (n:ℝ))} := by
    intro w hw
    change |S n w - (n:ℝ)*y| < (n:ℝ)*δ at hw
    apply hA
    rw [show S n w/(n:ℝ)-y=(S n w-(n:ℝ)*y)/(n:ℝ) by field_simp,
      abs_div,abs_of_pos hN]
    exact (div_lt_iff₀ hN).mpr (by simpa [mul_comm] using hw)
  have hlog : log 2 ≤ (n:ℝ)*(b-C) := (div_le_iff₀ hbC).mp hnb
  calc
    _ ≤ (1/2)/exp ((n:ℝ)*C) := by
      rw [le_div_iff₀ (exp_pos _), ← exp_add]
      rw [show (1/2:ℝ)=exp (-(log 2)) by rw [exp_neg, exp_log (by norm_num : (0:ℝ)<2)];simp]
      exact exp_le_exp.mpr (by linarith)
    _ ≤ μ.real F := (div_le_iff₀ (exp_pos _)).mpr (by simpa [mul_comm,F] using prob.trans ub)
    _ ≤ _ := measureReal_mono hsub

end ExpRates225299

open Filter MeasureTheory ProbabilityTheory Set Real Finset
open scoped ENNReal Topology ProbabilityTheory

namespace ExpRates225299

theorem choose_window {x b : ℝ} (hx : 0 < x) (hb : x-1-log x < b) (side : Bool) :
    ∃ (y δ : ℝ), 0<y ∧ 0<δ ∧ (y-1-log y) + |1-y⁻¹| * δ < b ∧
      ∀ z : ℝ, |z-y| < δ → (if side then x≤z else z≤x) := by
  have hc : ContinuousAt (fun z : ℝ => z-1-log z) x :=
    (continuousAt_id.sub_const 1).sub (Real.continuousAt_log hx.ne')
  have near : ∀ᶠ z : ℝ in 𝓝 x, 0<z ∧ z-1-log z<b :=
    (lt_mem_nhds hx).and (hc.eventually_lt continuousAt_const hb)
  have ex (G : Set ℝ) [NeBot (𝓝[G] x)] : ∃ y ∈ G, 0<y ∧ y-1-log y<b := by
    have hg : ∀ᶠ z in 𝓝[G] x, z∈G := self_mem_nhdsWithin
    exact (hg.and (near.filter_mono nhdsWithin_le_nhds)).exists
  have pick : ∃ y : ℝ, (if side then x < y else y < x) ∧ 0<y ∧ y-1-log y<b := by
    cases side
    · exact ex (Iio x)
    · exact ex (Ioi x)
  obtain ⟨y,hside,hy,hJ⟩ := pick
  have hd : 0 < |x-y| := abs_pos.mpr (by cases side <;> simp_all <;> linarith)
  have hnorm : 0 < |1-y⁻¹| + 1 := by positivity
  have he : 0 < (b-(y-1-log y))/(|1-y⁻¹|+1) := div_pos (sub_pos.mpr hJ) hnorm
  obtain ⟨δ,hδ,hdlt⟩ := exists_between (lt_min hd he)
  refine ⟨y,δ,hy,hδ,?_,?_⟩
  · have hh := (lt_div_iff₀ hnorm).mp (lt_of_lt_of_le hdlt (min_le_right ..))
    nlinarith
  · intro z hz
    have hz' := abs_lt.mp hz
    have dd := lt_of_lt_of_le hdlt (min_le_left ..)
    cases side <;> simp at hside ⊢
    · rw [abs_of_pos (sub_pos.mpr hside)] at dd
      linarith
    · rw [abs_of_neg (sub_neg.mpr hside)] at dd
      linarith

end ExpRates225299

open Filter MeasureTheory ProbabilityTheory Set Real Finset
open scoped ENNReal Topology ProbabilityTheory

namespace ExpRates225299

theorem upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hcgf : ∀ n t, t<1 → cgf (S n) μ t = -(n:ℝ)*log (1-t))
    (hint : ∀ n t, t<1 → Integrable (fun ω => exp (t*S n ω)) μ)
    (side : Bool) (x a : ℝ) (hx : 0<x) (hside : if side then 1<x else x<1)
    (ha : a < x-1-log x) :
    ∀ᶠ n : ℕ in atTop, μ.real {ω | if side then x≤S n ω/(n:ℝ) else S n ω/(n:ℝ)≤x}
      ≤ exp (-(n:ℝ)*a) := by
  let t := 1-x⁻¹
  have ht : t < 1 := by dsimp [t];linarith [inv_pos.mpr hx]
  have ht1 : 1-t = x⁻¹ := by dsimp [t];ring
  have htx : t*x = x-1 := by dsimp [t];field_simp
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hN : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  calc
    _ ≤ exp (-t*((n:ℝ)*x) + cgf (S n) μ t) := by
      cases side <;> simp only [Bool.false_eq_true,if_false,if_true] at hside ⊢
      · have ht0 : t ≤ 0 := sub_nonpos.mpr ((one_le_inv₀ hx).mpr hside.le)
        have hset : {ω | S n ω/(n:ℝ) ≤ x} = {ω | S n ω ≤ (n:ℝ)*x} := by
          ext w; simp only [Set.mem_ofPred_eq]; exact (div_le_iff₀ hN).trans (by rw [mul_comm])
        rw [hset]
        exact measure_le_le_exp_cgf _ ht0 (hint n t ht)
      · have ht0 : 0 ≤ t := sub_nonneg.mpr ((inv_le_one₀ hx).mpr hside.le)
        have hset : {ω | x ≤ S n ω/(n:ℝ)} = {ω | (n:ℝ)*x ≤ S n ω} := by
          ext w; simp only [Set.mem_ofPred_eq]; exact (le_div_iff₀ hN).trans (by rw [mul_comm])
        rw [hset]
        exact measure_ge_le_exp_cgf _ ht0 (hint n t ht)
    _ ≤ _ := by
      rw [hcgf n t ht, ht1, log_inv]
      apply exp_le_exp.mpr
      calc
        _ = -(n:ℝ)*(t*x-log x) := by ring
        _ ≤ _ := by rw [htx]; nlinarith [mul_pos hN (sub_pos.mpr ha)]

end ExpRates225299

open Filter MeasureTheory ProbabilityTheory Set Real Finset
open scoped ENNReal Topology ProbabilityTheory

theorem OMA.solution : OMA.R_mo_225299_R1.H3 := by
  intro Ω _ μ _ weight hi hw
  let Y (i : ℕ) := weight (UnaryTree225299.edge i)
  let S (n : ℕ) : Ω → ℝ := ∑ i ∈ range n, Y i
  have hY : iIndepFun Y μ := hi.precomp UnaryTree225299.edge_injective
  have hlaw (i : ℕ) : Measurable (Y i) ∧ Measure.map (Y i) μ = expMeasure 1 := hw _
  have hS (n : ℕ) : Measurable (S n) := by
    have hfun : S n = (fun w => ∑ i ∈ range n, Y i w) := by ext w; simp [S,Finset.sum_apply]
    rw [hfun]
    exact Finset.measurable_fun_sum _ (fun i _ => (hlaw i).1)
  have hc : ∀ n t, t<1 → cgf (S n) μ t = -(n:ℝ)*log (1-t) :=
    fun n _ ht => ExpRates225299.sample_cgf hY hlaw n ht
  have hI : ∀ n t, t<1 → Integrable (fun ω => exp (t*S n ω)) μ :=
    fun n _ ht => ExpRates225299.sample_int hY hlaw n ht
  have heq : minAverage weight = fun (n : ℕ) (ω : Ω) => S n ω/(n:ℝ) := by
    funext n ω
    simpa [S,Y,Finset.sum_apply] using UnaryTree225299.average_eq weight n ω
  dsimp only
  rw [heq]
  have aux (side : Bool) (x : ℝ) (hx : 0<x) (hs : if side then 1<x else x<1) :
      (∀ a < x-1-log x, ∀ᶠ n : ℕ in atTop,
        μ.real {ω | if side then x≤S n ω/(n:ℝ) else S n ω/(n:ℝ)≤x}
          ≤ exp (-(n:ℝ)*a)) ∧
      ∀ b > x-1-log x, ∀ᶠ n : ℕ in atTop, exp (-(n:ℝ)*b)
        ≤ μ.real {ω | if side then x≤S n ω/(n:ℝ) else S n ω/(n:ℝ)≤x} := by
    refine ⟨fun a ha => ExpRates225299.upper hc hI side x a hx hs ha,?_⟩
    intro b hb
    obtain ⟨y,δ,hy,hδ,hb',hA⟩ := ExpRates225299.choose_window hx hb side
    exact ExpRates225299.local_lower hS hc hI y δ b hy hδ hb'
      (fun z => if side then x≤z else z≤x) hA
  exact ⟨fun x hx => aux false x hx.1 hx.2, fun x hx => aux true x (by
    change 1<x at hx
    linarith) hx⟩
