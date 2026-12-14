import OMAStatements.S_oeis_a046704

-- Reduction oeis-a046704.R1 of A046704: Asymptotic count of additive primes.
-- Credit: @vick33
-- Harman (JIS 15, Article 12.2.2, Theorem 6) gives the sufficient short-interval condition.
-- Drmota–Mauduit–Rivat supply the local Gaussian law. The Tauberian converse is proved below.

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AdditivePrimeTauberian

theorem tilt_kernel (v : ℝ≥0) (hv : v ≠ 0) (t x : ℝ) :
    gaussianPDFReal 0 v x * Real.exp (t*x) =
      Real.exp ((v:ℝ)*t^2/2) * gaussianPDFReal ((v:ℝ)*t) v x := by
  have hn : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  unfold gaussianPDFReal
  simp only [sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- Translates of any one nondegenerate Gaussian determine Lebesgue measure. -/
theorem gaussian_translates_determine_volume (ν : Measure ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (h : ∀ s : ℝ, (∫ x, gaussianPDFReal s v x ∂ν) = 1) : ν = volume := by
  let ρ := ν.withDensity (gaussianPDF 0 v)
  have hi : Integrable (gaussianPDFReal 0 v) ν := by
    by_contra hn
    have := integral_undef hn
    linarith [h 0]
  have : IsProbabilityMeasure ρ := by
    constructor
    change (ν.withDensity (gaussianPDF 0 v)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    change (∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 v x) ∂ν) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (gaussianPDFReal_nonneg 0 v)), h]
    simp
  have hmg : mgf id ρ = mgf id (gaussianReal 0 v) := by
    rw [mgf_id_gaussianReal]
    funext t
    change (∫ x, Real.exp (t*x) ∂ν.withDensity (gaussianPDF 0 v)) = _
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simp only [smul_eq_mul, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
      tilt_kernel v hv, integral_const_mul, h, zero_mul, zero_add, mul_one]
  have hstrip := eqOn_complexMGF_of_mgf hmg.symm
  have heq : gaussianReal 0 v = ρ := by
    apply Measure.ext_of_complexMGF_id_eq
    funext z
    apply hstrip
    simp [integrableExpSet_id_gaussianReal]
  have undo (μ : Measure ℝ) :
      (μ.withDensity (gaussianPDF 0 v)).withDensity (fun x => (gaussianPDF 0 v x)⁻¹) = μ :=
    withDensity_inv_same (measurable_gaussianPDF _ _)
      (ae_of_all _ fun x => (gaussianPDF_pos 0 hv x).ne')
      (ae_of_all _ fun _ => gaussianPDF_lt_top.ne)
  rw [gaussianReal_of_var_ne_zero _ hv] at heq
  rw [← undo ν, ← undo volume]
  exact congrArg (fun m : Measure ℝ => m.withDensity (fun x => (gaussianPDF 0 v x)⁻¹)) heq.symm

end AdditivePrimeTauberian
open scoped BoundedContinuousFunction
namespace AdditivePrimeTauberian

private lemma gaussianRatio_le (v : ℝ≥0) (hv : v ≠ 0) (s x : ℝ) :
    gaussianPDFReal s v x / gaussianPDFReal 0 (2*v) x ≤
      ((Real.sqrt (2*Real.pi*(2*(v:ℝ)))) / Real.sqrt (2*Real.pi*(v:ℝ))) *
        Real.exp (s^2/(2*(v:ℝ))) := by
  have hp : (0:ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have he : -(x-s)^2/(2*(v:ℝ)) - (-x^2/(2*(2*(v:ℝ)))) ≤ s^2/(2*(v:ℝ)) := by
    field_simp
    nlinarith [sq_nonneg (x-2*s)]
  unfold gaussianPDFReal
  push_cast
  simp only [sub_zero]
  have hc : 0 ≤ Real.sqrt (2*Real.pi*(2*(v:ℝ))) / Real.sqrt (2*Real.pi*(v:ℝ)) := by positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hc)
  rw [Real.exp_sub]
  field_simp

private lemma exists_gaussianTests (v : ℝ≥0) (hv : v ≠ 0) :
    ∃ K : ℝ → (ℝ →ᵇ ℝ), ∀ s x, K s x = gaussianPDFReal s v x / gaussianPDFReal 0 (2*v) x := by
  have hh (s : ℝ) : ∃ g : ℝ →ᵇ ℝ, ∀ x, g x = gaussianPDFReal s v x / gaussianPDFReal 0 (2*v) x := by
    let f : C(ℝ,ℝ) := ⟨fun x => gaussianPDFReal s v x / gaussianPDFReal 0 (2*v) x, by
      unfold gaussianPDFReal
      fun_prop (disch := intros; positivity)⟩
    let M := (Real.sqrt (2*Real.pi*(2*(v:ℝ))) / Real.sqrt (2*Real.pi*(v:ℝ))) *
          Real.exp (s^2/(2*(v:ℝ)))
    refine ⟨BoundedContinuousFunction.mkOfBound f M ?_, fun x => rfl⟩
    intro x y
    have nonneg (x : ℝ) : 0 ≤ f x := div_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
    have bound (x : ℝ) : f x ≤ M := gaussianRatio_le v hv s x
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [bound x, bound y, nonneg x, nonneg y]
  exact ⟨fun s => Classical.choose (hh s), fun s => Classical.choose_spec (hh s)⟩

theorem measure_of_gaussianTests (v : ℝ≥0) (hv : v ≠ 0)
    (K : ℝ → (ℝ →ᵇ ℝ)) (hK : ∀ s x, K s x = gaussianPDFReal s v x / gaussianPDFReal 0 (2*v) x)
    (σ : Measure ℝ)
    (h : ∀ s, (∫ x, K s x ∂σ) = 1) :
    σ = gaussianReal 0 (2*v) := by
  have hw : (2*v) ≠ 0 := mul_ne_zero (by norm_num) hv
  let w := gaussianPDF 0 (2*v)
  have hwm : Measurable w := measurable_gaussianPDF _ _
  have hmInv : Measurable (fun x => (w x)⁻¹) := hwm.inv
  have hwpos (x : ℝ) : w x ≠ 0 := (gaussianPDF_pos 0 hw x).ne'
  have hwtop (x : ℝ) : w x ≠ ⊤ := gaussianPDF_lt_top.ne
  let ν := σ.withDensity (fun x => (w x)⁻¹)
  have heq : ν = volume := by
    apply gaussian_translates_determine_volume ν v hv
    intro s
    change (∫ x, gaussianPDFReal s v x ∂σ.withDensity (fun x => (w x)⁻¹)) = 1
    rw [integral_withDensity_eq_integral_toReal_smul hmInv
      (ae_of_all _ fun x => ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (hwpos x)))]
    convert h s using 1
    apply integral_congr_ae
    filter_upwards with x
    simp [hK, w, ENNReal.toReal_inv, gaussianPDF,
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), div_eq_inv_mul]
  have undo := withDensity_inv_same (μ := σ) hwm.inv
      (ae_of_all _ fun x => ENNReal.inv_ne_zero.mpr (hwtop x))
      (ae_of_all _ fun x => (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (hwpos x))).ne)
  rw [gaussianReal_of_var_ne_zero _ hw]
  simpa only [Pi.inv_apply, inv_inv] using
    (undo.symm.trans (congrArg (fun m : Measure ℝ => m.withDensity (fun x => ((w x)⁻¹)⁻¹)) heq))

/-- The compactness and Gaussian-testing version of the continuity theorem for varying measures.
The wider Gaussian weight makes all tests bounded and continuous. -/
theorem tendsto_gaussian_of_tests {ι : Type*} {F : Filter ι} (v : ℝ≥0) (hv : v ≠ 0)
    (K : ℝ → (ℝ →ᵇ ℝ)) (hK : ∀ s x, K s x = gaussianPDFReal s v x / gaussianPDFReal 0 (2*v) x)
    (μ : ι → FiniteMeasure ℝ) (hc : IsCompact (closure (Set.range μ)))
    (h : ∀ s : ℝ, Tendsto (fun n => ∫ x, K s x ∂(μ n : Measure ℝ)) F (𝓝 1)) :
    Tendsto μ F (𝓝 ⟨gaussianReal 0 (2*v), inferInstance⟩) := by
  refine (Filter.tendsto_iff_ultrafilter _ _ _).mpr fun U hU => ?_
  obtain ⟨σ, -, hs : Tendsto _ _ _⟩ := hc.ultrafilter_le_nhds (U.map μ)
    (.trans (by simp) (monotone_principal subset_closure))
  have heq : (σ : Measure ℝ) = gaussianReal 0 (2*v) :=
    measure_of_gaussianTests v hv K hK σ fun s => tendsto_nhds_unique
      ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hs) (K s))
      ((h s).comp hU)
  have hσ : σ = (⟨gaussianReal 0 (2*v), inferInstance⟩ : FiniteMeasure ℝ) := Subtype.ext heq
  rwa [hσ] at hs

end AdditivePrimeTauberian

open scoped BoundedContinuousFunction CompactlySupported
namespace AdditivePrimeTauberian

private lemma gaussian_cont (v : ℝ≥0) (s : ℝ) : Continuous (gaussianPDFReal s v) := by
  unfold gaussianPDFReal
  fun_prop

private lemma integrate_weight {α : Type*} [MeasurableSpace α] (ν : Measure α) (W : α → ℝ)
    (hW : Measurable W) (hpos : ∀ x, 0 ≤ W x) (g : α → ℝ) :
    (∫ x, g x ∂ν.withDensity (fun x => ENNReal.ofReal (W x))) = ∫ x, W x * g x ∂ν := by
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [smul_eq_mul, ENNReal.toReal_ofReal (hpos _)]

/-- Weak convergence of Gaussian-weighted local measures is equivalent to vague convergence of
the original measures when their weighted family is relatively compact. -/
theorem weak_iff_vague {ι : Type*} {F : Filter ι} (v : ℝ≥0) (hv : v ≠ 0)
    (ν : ι → Measure ℝ) (μ : ι → FiniteMeasure ℝ)
    (hw : ∀ i, (μ i : Measure ℝ) = (ν i).withDensity (gaussianPDF 0 (2*v)))
    (hc : IsCompact (closure (Set.range μ))) :
    Tendsto μ F (𝓝 ⟨gaussianReal 0 (2*v), inferInstance⟩) ↔
      ∀ f : C_c(ℝ,ℝ), Tendsto (fun i => ∫ x, f x ∂ν i) F (𝓝 (∫ x, f x)) := by
  let compactWeight (v : ℝ≥0) (f : C_c(ℝ,ℝ)) : C_c(ℝ,ℝ) :=
    ⟨⟨fun x => f x * gaussianPDFReal 0 (2*v) x, f.continuous.mul (gaussian_cont _ _)⟩,
      f.hasCompactSupport.mul_right⟩
  
  let compactUnweight (v : ℝ≥0) (hv : v ≠ 0) (f : C_c(ℝ,ℝ)) : C_c(ℝ,ℝ) :=
    ⟨⟨fun x => f x * (gaussianPDFReal 0 (2*v) x)⁻¹,
      f.continuous.mul ((gaussian_cont _ _).inv₀ (fun x =>
        (gaussianPDFReal_pos 0 _ x (mul_ne_zero (by norm_num) hv)).ne'))⟩, f.hasCompactSupport.mul_right⟩
  have hwv : 2*v ≠ 0 := mul_ne_zero (by norm_num) hv
  have hW (x : ℝ) := (gaussianPDFReal_pos 0 _ x hwv).ne'
  let γ : FiniteMeasure ℝ := ⟨gaussianReal 0 (2*v), inferInstance⟩
  have tilt (m : Measure ℝ) (g : ℝ → ℝ) :
      (∫ x, g x ∂m.withDensity (gaussianPDF 0 (2*v))) =
        ∫ x, gaussianPDFReal 0 (2*v) x * g x ∂m :=
    integrate_weight m _ (measurable_gaussianPDFReal _ _) (gaussianPDFReal_nonneg _ _) _
  constructor
  · intro hm f
    let g := compactUnweight v hv f
    have hi := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hm g.toBoundedContinuousFunction
    have cancel (m : Measure ℝ) :
        (∫ x, g x ∂m.withDensity (gaussianPDF 0 (2*v))) = ∫ x, f x ∂m := by
      rw [tilt]; apply integral_congr_ae; filter_upwards with x
      change gaussianPDFReal 0 (2*v) x * (f x * (gaussianPDFReal 0 (2*v) x)⁻¹) = f x
      field_simp [hW]
    change Tendsto (fun i => ∫ x, g x ∂(μ i : Measure ℝ)) F (𝓝 (∫ x, g x ∂gaussianReal 0 (2*v))) at hi
    simpa only [hw, gaussianReal_of_var_ne_zero _ hwv, cancel] using hi
  · intro hh
    refine (Filter.tendsto_iff_ultrafilter _ _ _).mpr fun U hU => ?_
    obtain ⟨σ, -, hs : Tendsto _ _ _⟩ := hc.ultrafilter_le_nhds (U.map μ)
      (.trans (by simp) (monotone_principal subset_closure))
    have heq : (σ : Measure ℝ) = gaussianReal 0 (2*v) := by
      apply Measure.ext_of_integral_eq_on_compactlySupported
      intro f
      have hi := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hs) f.toBoundedContinuousFunction
      have hconv := (hh (compactWeight v f)).comp hU
      change Tendsto (fun x => ∫ t, f t * gaussianPDFReal 0 (2*v) t ∂ν x) U _ at hconv
      change Tendsto (fun x => ∫ t, f t ∂(μ x : Measure ℝ)) U _ at hi
      rw [gaussianReal_of_var_ne_zero _ hwv, tilt]
      simp only [hw, tilt] at hi
      change Tendsto (fun x => ∫ t, f t * gaussianPDFReal 0 (2*v) t ∂ν x) U
        (𝓝 (∫ t, f t * gaussianPDFReal 0 (2*v) t)) at hconv
      simp_rw [mul_comm (f _) (gaussianPDFReal _ _ _)] at hconv
      exact tendsto_nhds_unique hi hconv
    have hσ : σ = γ := Subtype.ext heq
    rwa [hσ] at hs

end AdditivePrimeTauberian
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AddTight

/-- A single uniform bound for the integral of a broader Gaussian gives all Prokhorov
bounds for the narrower one, without a second sieving input for the tails. -/
theorem compact_of_gaussian_moment {ι : Type*} (w : ℝ≥0) (hw : w ≠ 0)
    (ν : ι → Measure ℝ) (μ : ι → FiniteMeasure ℝ)
    (hμ : ∀ i, (μ i : Measure ℝ) = (ν i).withDensity (gaussianPDF 0 w))
    (M : ℝ≥0) (hM : ∀ i, ∫⁻ x, gaussianPDF 0 (2*w) x ∂ν i ≤ M) :
    IsCompact (closure (Set.range μ)) := by
  let c : ℝ := Real.sqrt (2*Real.pi*(2*(w:ℝ))) / Real.sqrt (2*Real.pi*(w:ℝ))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hw' : 0 < (w:ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hw
  have hk (x : ℝ) : gaussianPDF 0 w x =
      ENNReal.ofReal (c * Real.exp (-(x^2)/(4*w))) * gaussianPDF 0 (2*w) x := by
    unfold gaussianPDF
    rw [← ENNReal.ofReal_mul (mul_nonneg hc (Real.exp_pos _).le)]
    congr 1
    unfold gaussianPDFReal
    push_cast
    simp only [sub_zero]
    dsimp [c]
    rw [mul_mul_mul_comm, ← Real.exp_add]
    have he : -(x ^ 2) / (4 * (w:ℝ)) + -(x ^ 2) / (2 * (2 * w)) = -(x ^ 2) / (2 * w) := by ring
    rw [he]; field_simp
  let u (n : ℕ) : ℝ≥0 := Real.toNNReal (c * Real.exp (-((n:ℝ)^2)/(4*w))) * M
  have hu : Tendsto u atTop (𝓝 0) := by
    have hs : Tendsto (fun n : ℕ => ((n:ℝ)^2)/(4*w)) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_div_const (by positivity)
    have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hs)
    have hr : Tendsto (fun n : ℕ => c * Real.exp (-((n:ℝ)^2)/(4*w))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_div, mul_zero] using (tendsto_const_nhds (x:=c)).mul he
    simpa [u] using (tendsto_real_toNNReal hr).mul_const M
  let K (n : ℕ) : Set ℝ := Icc (-(n:ℝ)) n
  have hK (n : ℕ) : IsCompact (K n) := isCompact_Icc
  have bound (i : ι) (n : ℕ) (S : Set ℝ) (hs : MeasurableSet S)
      (hx : ∀ x ∈ S, (n:ℝ)^2 ≤ x^2) :
      μ i S ≤ u n := by
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hμ, withDensity_apply _ hs]
    have hmono (x : ℝ) (hxs : x ∈ S) : gaussianPDF 0 w x ≤
        ENNReal.ofReal (c * Real.exp (-((n:ℝ)^2)/(4*w))) * gaussianPDF 0 (2*w) x := by
      rw [hk]
      apply mul_le_mul_of_nonneg_right _ zero_le
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ hc
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (neg_le_neg (hx _ hxs)) (by positivity)
    calc
      _ ≤ ∫⁻ x in S, ENNReal.ofReal (c * Real.exp (-((n:ℝ)^2)/(4*w))) * gaussianPDF 0 (2*w) x ∂ν i :=
        lintegral_mono_ae <| (ae_restrict_iff' hs).mpr <| ae_of_all _ hmono
      _ ≤ ∫⁻ x, ENNReal.ofReal (c * Real.exp (-((n:ℝ)^2)/(4*w))) * gaussianPDF 0 (2*w) x ∂ν i :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ ≤ _ := by
        rw [lintegral_const_mul _ (measurable_gaussianPDF _ _)]
        change _ ≤ (↑(Real.toNNReal (c * Real.exp (-((n:ℝ)^2)/(4*w)))) : ℝ≥0∞) * M
        exact mul_le_mul_of_nonneg_left (hM i) zero_le
  have hh := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le (u 0) hu hK (Or.inl inferInstance)
  apply hh.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hh.isClosed
  rintro _ ⟨i,rfl⟩
  constructor
  · exact bound i 0 univ MeasurableSet.univ fun x _ => by simp [sq_nonneg]
  · intro n
    apply bound i n (K n)ᶜ (hK n).isClosed.measurableSet.compl
    intro x h
    change x ∉ Icc (-(n:ℝ)) n at h
    simp only [mem_Icc, not_and_or, not_le] at h
    rcases h with h | h <;> nlinarith
end AddTight
namespace OMA.R_oeis_a046704_R1

open MeasureTheory ProbabilityTheory Filter Set AdditivePrimeTauberian
open scoped ENNReal NNReal Topology BoundedContinuousFunction CompactlySupported

private theorem finite_gaussianWeight (m : FiniteMeasure ℝ) (w : ℝ≥0) :
    IsFiniteMeasure ((m : Measure ℝ).withDensity (gaussianPDF 0 w)) := by
  apply isFiniteMeasure_withDensity
  let c : ℝ := (Real.sqrt (2*Real.pi*(w:ℝ)))⁻¹
  have hb (x : ℝ) : gaussianPDF 0 w x ≤ ENNReal.ofReal c := by
    apply ENNReal.ofReal_le_ofReal
    unfold gaussianPDFReal
    apply mul_le_of_le_one_right (by positivity)
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  exact (lt_of_le_of_lt (lintegral_mono hb) (by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))).ne

/-- Gaussian approximation from Drmota–Mauduit–Rivat, Kátai's tails and the PNT.
Only local linearization of 2√q is involved in this normalization. -/
def H1 : Prop :=
  let variance : ℝ≥0 := 11/6
  let coordinate (n : ℕ) : ℝ :=
    2 * Real.sqrt ((9/2 : ℝ)*Real.log n/Real.log 10)
  let localPrimes (n : ℕ) : FiniteMeasure ℝ :=
    ∑ q ∈ (Finset.range (⌊(coordinate n)^2⌋₊ + 1)).filter Nat.Prime,
      (⟨(Real.toNNReal (Real.log q / Real.sqrt q)) • Measure.dirac (2*Real.sqrt q - coordinate n),
        inferInstance⟩ : FiniteMeasure ℝ)
  let shiftedIndex (s : ℝ) (n : ℕ) : ℕ :=
    if s = 0 then n else ⌊Real.exp (Real.log 10 * (coordinate n + s)^2 / 18)⌋₊
  let ratio (n : ℕ) : ℝ :=
    (OMA.S_oeis_a046704.additivePrimeCount n : ℝ) /
      ((3/2 : ℝ) * n / (Real.log n * Real.log (Real.log n)))
  ∀ s : ℝ, Tendsto (fun n =>
    ratio (shiftedIndex s n) - ∫ x, gaussianPDFReal s variance x ∂(localPrimes n : Measure ℝ))
    atTop (𝓝 0)

/-- Distributional prime number theorem in windows of length comparable to √q.
Using every compactly supported continuous test is equivalent to using every fixed bounded
interval, since the limiting measure is Lebesgue and has no atoms. -/
def H2 : Prop :=
  let coordinate (n : ℕ) : ℝ :=
    2 * Real.sqrt ((9/2 : ℝ)*Real.log n/Real.log 10)
  let localPrimes (n : ℕ) : FiniteMeasure ℝ :=
    ∑ q ∈ (Finset.range (⌊(coordinate n)^2⌋₊ + 1)).filter Nat.Prime,
      (⟨(Real.toNNReal (Real.log q / Real.sqrt q)) • Measure.dirac (2*Real.sqrt q - coordinate n),
        inferInstance⟩ : FiniteMeasure ℝ)
  ∀ f : C_c(ℝ,ℝ), Tendsto (fun n => ∫ x, f x ∂(localPrimes n : Measure ℝ))
    atTop (𝓝 (∫ x, f x))

/-- Uniform boundedness of the wider Gaussian prime sum; Brun–Titchmarsh proves this unconditionally. -/
def H3 : Prop :=
  let variance : ℝ≥0 := 11/6
  let coordinate (n : ℕ) : ℝ :=
    2 * Real.sqrt ((9/2 : ℝ)*Real.log n/Real.log 10)
  let localPrimes (n : ℕ) : FiniteMeasure ℝ :=
    ∑ q ∈ (Finset.range (⌊(coordinate n)^2⌋₊ + 1)).filter Nat.Prime,
      (⟨(Real.toNNReal (Real.log q / Real.sqrt q)) • Measure.dirac (2*Real.sqrt q - coordinate n),
        inferInstance⟩ : FiniteMeasure ℝ)
  ∃ M : ℝ≥0, ∀ n : ℕ, ∫⁻ x, gaussianPDF 0 (2*(2*variance)) x ∂(localPrimes n : Measure ℝ) ≤ M

/-- Converse to the sufficient short-interval condition: after the published inputs and sieve
compactness are supplied, the original assertion is equivalent to the local prime number
theorem. The Gaussian Tauberian implication itself is proved without an analytic axiom. -/
theorem additive_asymptotic_iff_local_pnt (h1 : H1) (h3 : H3) :
    (type_of% @OMA.S_oeis_a046704.main) ↔ H2 := by
  let variance : ℝ≥0 := 11/6
  let coordinate (n : ℕ) : ℝ :=
    2 * Real.sqrt ((9/2 : ℝ)*Real.log n/Real.log 10)
  let localPrimes (n : ℕ) : FiniteMeasure ℝ :=
    ∑ q ∈ (Finset.range (⌊(coordinate n)^2⌋₊ + 1)).filter Nat.Prime,
      (⟨(Real.toNNReal (Real.log q / Real.sqrt q)) • Measure.dirac (2*Real.sqrt q - coordinate n),
        inferInstance⟩ : FiniteMeasure ℝ)
  let shiftedIndex (s : ℝ) (n : ℕ) : ℕ :=
    if s = 0 then n else ⌊Real.exp (Real.log 10 * (coordinate n + s)^2 / 18)⌋₊
  let ratio (n : ℕ) : ℝ :=
    (OMA.S_oeis_a046704.additivePrimeCount n : ℝ) /
      ((3/2 : ℝ) * n / (Real.log n * Real.log (Real.log n)))
  let weightedPrimes (n : ℕ) : FiniteMeasure ℝ :=
    ⟨(localPrimes n : Measure ℝ).withDensity (gaussianPDF 0 (2*variance)), finite_gaussianWeight _ _⟩
  have variance_pos : variance ≠ 0 := by norm_num [variance]
  have coordinate_tendsto : Tendsto coordinate atTop atTop := by
    apply Filter.Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2)
    apply Real.tendsto_sqrt_atTop.comp
    apply Filter.Tendsto.atTop_div_const (by positivity : 0 < Real.log 10)
    apply Filter.Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 9/2)
    exact Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have shiftedIndex_tendsto (s : ℝ) : Tendsto (shiftedIndex s) atTop atTop := by
    change Tendsto (fun n => shiftedIndex s n) atTop atTop
    by_cases hs : s = 0
    · subst s
      simp only [shiftedIndex]
      exact tendsto_id
    simp only [shiftedIndex, hs, ↓reduceIte]
    apply tendsto_nat_floor_atTop.comp
    apply Real.tendsto_exp_atTop.comp
    apply Filter.Tendsto.atTop_div_const (by norm_num : (0:ℝ) < 18)
    apply Filter.Tendsto.const_mul_atTop (by positivity : 0 < Real.log 10)
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_atTop_add_const_right _ _ coordinate_tendsto)
  obtain ⟨K,hK⟩ := AdditivePrimeTauberian.exists_gaussianTests variance variance_pos
  have test_integral (s : ℝ) (n : ℕ) :
      (∫ x, K s x ∂(weightedPrimes n : Measure ℝ)) =
        ∫ x, gaussianPDFReal s variance x ∂(localPrimes n : Measure ℝ) := by
    change (∫ x, K s x ∂(localPrimes n : Measure ℝ).withDensity _) = _
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    apply integral_congr_ae; filter_upwards with x
    rw [hK]
    change (gaussianPDF 0 (2*variance) x).toReal •
      (gaussianPDFReal s variance x / gaussianPDFReal 0 (2*variance) x) = _
    simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul]
    have hw : (2*variance) ≠ 0 := mul_ne_zero (by norm_num) variance_pos
    field_simp [(gaussianPDFReal_pos 0 _ x hw).ne']
  
  have gaussian_test_limit (s : ℝ) :
      (∫ x, K s x ∂gaussianReal 0 (2*variance)) = 1 := by
    have hw : 2*variance ≠ 0 := mul_ne_zero (by norm_num) variance_pos
    rw [gaussianReal_of_var_ne_zero _ hw, integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    convert integral_gaussianPDFReal_eq_one s variance_pos using 1
    apply integral_congr_ae; filter_upwards with x
    rw [hK]
    change (gaussianPDF 0 (2*variance) x).toReal •
      (gaussianPDFReal s variance x / gaussianPDFReal 0 (2*variance) x) = _
    simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul]
    field_simp [(gaussianPDFReal_pos 0 _ x hw).ne']
  obtain ⟨M,hM⟩ := h3
  have hcmp := AddTight.compact_of_gaussian_moment (2*variance) (mul_ne_zero (by norm_num) variance_pos)
    (fun n => (localPrimes n : Measure ℝ)) weightedPrimes (fun _ => rfl) M hM
  change ∀ s : ℝ, Tendsto (fun n => ratio (shiftedIndex s n) - ∫ x, gaussianPDFReal s variance x ∂(localPrimes n : Measure ℝ)) atTop (𝓝 0) at h1
  have hw := weak_iff_vague variance variance_pos (fun n => (localPrimes n : Measure ℝ))
    weightedPrimes (fun _ => rfl) hcmp (F := atTop)
  constructor
  · intro hn
    apply hw.mp
    apply tendsto_gaussian_of_tests variance variance_pos K hK _ hcmp
    intro s
    simp_rw [test_integral]
    have hr : Tendsto ratio atTop (𝓝 1) := hn
    have hh := (hr.comp (shiftedIndex_tendsto s)).sub (h1 s)
    simpa [Function.comp_def] using hh
  · intro hp
    have hμ := hw.mpr hp
    have hx := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ)
      (K 0)
    change Tendsto _ _ (𝓝 (∫ x, K 0 x ∂gaussianReal 0 (2*variance))) at hx
    simp_rw [test_integral, gaussian_test_limit] at hx
    have hr := (h1 0).add hx
    simpa [shiftedIndex, ratio] using hr

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a046704.main :=
  fun h1 h2 h3 => (additive_asymptotic_iff_local_pnt h1 h3).mpr h2

end OMA.R_oeis_a046704_R1
