import OMAStatements.S_mo_286173

/-!
# Proof of sharpness

The derivative is integrable by the differential inequality. Integration
by parts in the Fourier transform and the Riemann–Lebesgue lemma give the
universal bound. For sharpness take odd frequencies Dₙ = 2·2^(n²)+1 with
amplitudes aₙ = 2^(−n)/Dₙ. On [0,1], combine the sine waves at Dₙ and
2Dₙ with coefficients 1 and −1/2. The values and derivatives vanish at
both endpoints. Uniform convergence of the derivative series gives a C¹
extension by zero. Sine orthogonality isolates aₙ/2 at frequency Dₙ.

A sufficiently small multiple of the packet can be added to a positive
Cauchy envelope with the prescribed relative derivative bound. The
envelope is even, so its sine moments vanish. After normalization the
surviving moments contradict every stronger power estimate.
-/

noncomputable section
namespace OMA.S_mo_286173

section
open MeasureTheory Real

noncomputable def angle (n : ℤ) : ℝ := n * (2 * π)
noncomputable def wave (n : ℤ) (x : ℝ) := sin (angle n * x)

theorem avgCos (n : ℤ) : (∫ x : ℝ in 0..1, cos (angle n * x)) = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · simp [hn,angle]
  · have ha : angle n ≠ 0 := by exact mul_ne_zero (Int.cast_ne_zero.mpr hn) (by positivity)
    have hd (x : ℝ) : HasDerivAt (fun y => sin (angle n * y) / angle n) (cos (angle n * x)) x := by
      have hh := ((((hasDerivAt_id x).const_mul (angle n)).sin).div_const (angle n))
      simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ ha] using hh
    have hC : Continuous (fun x : ℝ => cos (angle n * x)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hC.intervalIntegrable 0 1)]
    have hz : sin (angle n) = 0 := by simpa [angle] using Real.sin_add_int_mul_two_pi 0 n
    simp [hz]

theorem sineInner {m n : ℤ} (hm : 0 < m) (hn : 0 < n) :
    (∫ x : ℝ in 0..1, wave m x * wave n x) = if m = n then 1/2 else 0 := by
  have h (x : ℝ) : wave m x * wave n x =
      (cos (angle (m-n) * x) - cos (angle (m+n) * x)) / 2 := by
    simp only [angle,wave,Int.cast_sub,Int.cast_add]
    rw [show ((m:ℝ)-n)*(2*π)*x = m*(2*π)*x - n*(2*π)*x by ring,
        show ((m:ℝ)+n)*(2*π)*x = m*(2*π)*x + n*(2*π)*x by ring,Real.cos_sub,Real.cos_add]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub, avgCos, avgCos]
  · by_cases hmn : m = n <;> simp [show m+n ≠ 0 by omega,sub_eq_zero,hmn,ne_of_gt hn]
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

end

section
open Real Filter
open scoped Topology

def freq (n : ℕ) : ℕ := 2 * 2^(n*n) + 1
def amp (n : ℕ) : ℝ := (1/2:ℝ)^n / freq n

theorem freq_pos (n : ℕ) : 0 < freq n := by simp [freq]
theorem freq_strict : StrictMono freq := by
  intro m n h
  have hsq : m*m < n*n := by nlinarith
  have hp : (2:ℕ)^(m*m) < 2^(n*n) := Nat.pow_lt_pow_right (by decide) hsq
  unfold freq
  omega
theorem freq_ne_twice (n m : ℕ) : freq n ≠ 2 * freq m := by unfold freq; omega
theorem amp_pos (n : ℕ) : 0 < amp n := div_pos (by positivity) (by exact_mod_cast freq_pos n)
theorem amp_le (n : ℕ) : amp n ≤ (1/2:ℝ)^n := by
  apply div_le_self (by positivity)
  exact_mod_cast freq_pos n

theorem freq_atTop : Tendsto (fun n : ℕ => (freq n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp freq_strict.tendsto_atTop

theorem amp_growth {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => amp n * (freq n : ℝ)^(1+δ)) atTop atTop := by
  apply tendsto_atTop_mono' _ ?_ (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num))
  obtain ⟨N,hN⟩ := exists_nat_ge (2 / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hr : (2:ℝ) ≤ (n:ℝ)*δ := (div_le_iff₀ hδ).mp (hN.trans (by exact_mod_cast hn))
  have ex : (2*n:ℝ) ≤ (n*n:ℕ)*δ := by push_cast; nlinarith [mul_nonneg (show (0:ℝ) ≤ n by positivity) (sub_nonneg.mpr hr)]
  have hfp : (0:ℝ) < freq n := by exact_mod_cast freq_pos n
  have low : (2:ℝ)^(n*n) ≤ freq n := by exact_mod_cast (show (2:ℕ)^(n*n) ≤ freq n by unfold freq; omega)
  have hs : ((2:ℝ)^n)^2 ≤ (freq n : ℝ)^δ := calc
    ((2:ℝ)^n)^2 = (2:ℝ)^(2*n:ℝ) := by rw [← pow_mul, ← Real.rpow_natCast]; congr 1; push_cast; ring
    _ ≤ (2:ℝ)^((n*n:ℕ)*δ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ex
    _ = ((2:ℝ)^(n*n))^δ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    _ ≤ (freq n : ℝ)^δ := Real.rpow_le_rpow (by positivity) low hδ.le
  rw [amp,Real.rpow_add hfp,Real.rpow_one,one_div,inv_pow]
  field_simp [hfp.ne',show (2:ℝ)^n ≠ 0 by positivity]
  nlinarith

end

section
open Real MeasureTheory Filter

def mode (n : ℕ) (x : ℝ) :=
  amp n * (wave (freq n) x - wave (2*(freq n : ℤ)) x / 2)
def velocity (n : ℕ) (x : ℝ) :=
  (1/2:ℝ)^n * (2*π) * (cos (angle (freq n)*x) - cos (angle (2*(freq n:ℤ))*x))
def series (x : ℝ) := ∑' n, mode n x
def speed (x : ℝ) := ∑' n, velocity n x

theorem wave_deriv (m : ℤ) (x : ℝ) :
    HasDerivAt (wave m) (cos (angle m*x)*angle m) x := by
  change HasDerivAt (fun y => sin (angle m*y)) _ x
  simpa only [id_eq,mul_one] using (((hasDerivAt_id x).const_mul (angle m)).sin)

theorem mode_deriv (n : ℕ) (x : ℝ) : HasDerivAt (mode n) (velocity n x) x := by
  have h := ((wave_deriv (freq n) x).sub ((wave_deriv (2*(freq n:ℤ)) x).div_const 2)).const_mul (amp n)
  apply h.congr_deriv
  unfold velocity amp angle
  push_cast
  field_simp [show (freq n : ℝ) ≠ 0 by exact_mod_cast (freq_pos n).ne']

theorem mode_bound (n : ℕ) (x : ℝ) : ‖mode n x‖ ≤ (1/2:ℝ)^n * 2 := by
  rw [Real.norm_eq_abs,mode,abs_mul,abs_of_pos (amp_pos n)]
  apply mul_le_mul (amp_le n) _ (abs_nonneg _) (by positivity)
  calc
    _ ≤ |wave (freq n) x| + |wave (2*(freq n:ℤ)) x / 2| := abs_sub _ _
    _ ≤ 2 := by unfold wave; rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [Real.abs_sin_le_one (angle (freq n)*x),Real.abs_sin_le_one (angle (2*(freq n:ℤ))*x)]

theorem speed_bound (n : ℕ) (x : ℝ) : ‖velocity n x‖ ≤ (1/2:ℝ)^n * (4*π) := by
  rw [Real.norm_eq_abs,velocity,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)^n * (2*π))]
  have hh : |cos (angle (freq n)*x) - cos (angle (2*(freq n:ℤ))*x)| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [Real.abs_cos_le_one (angle (freq n)*x),Real.abs_cos_le_one (angle (2*(freq n:ℤ))*x)])
  calc
    _ ≤ (1/2:ℝ)^n * (2*π) * 2 := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

theorem mode_summable (x : ℝ) : Summable (fun n => mode n x) :=
  (summable_geometric_two.mul_right 2).of_norm_bounded (fun n => mode_bound n x)

theorem series_deriv (x : ℝ) : HasDerivAt series (speed x) x :=
  hasDerivAt_tsum (summable_geometric_two.mul_right (4*π)) mode_deriv speed_bound (mode_summable 0) x

theorem speed_cont : Continuous speed := by
  apply continuous_tsum (u := fun n : ℕ => (1/2:ℝ)^n * (4*π)) _ (summable_geometric_two.mul_right _) speed_bound
  intro n; unfold velocity; fun_prop

theorem endpoint_series {x : ℝ} (hx : x=0 ∨ x=1) : series x = 0 ∧ speed x = 0 := by
  have hs (m : ℤ) : sin (angle m) = 0 := by simpa [angle] using Real.sin_add_int_mul_two_pi 0 m
  have hc (m : ℤ) : cos (angle m) = 1 := Real.cos_int_mul_two_pi m
  rcases hx with rfl | rfl <;> simp [series,speed,mode,wave,velocity,hs,hc]

end

section
open Set Filter MeasureTheory Real
open scoped Topology

def packet : ℝ → ℝ := (Icc 0 1).indicator series
def packetSpeed : ℝ → ℝ := (Icc 0 1).indicator speed

theorem packet_deriv (x : ℝ) : HasDerivAt packet (packetSpeed x) x := by
  by_cases hi : x ∈ Ioo (0:ℝ) 1
  · rw [packetSpeed,indicator_of_mem (Ioo_subset_Icc_self hi)]
    apply (series_deriv x).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hi] with y hy
    exact indicator_of_mem (Ioo_subset_Icc_self hy) _
  by_cases hc : x ∈ Icc (0:ℝ) 1
  · have hx : x=0 ∨ x=1 := by
      simp only [mem_Ioo,not_and_or,not_lt] at hi
      obtain ⟨a,b⟩ := hc
      rcases hi with h|h
      · exact Or.inl (le_antisymm h a)
      · exact Or.inr (le_antisymm b h)
    obtain ⟨hs,hv⟩ := endpoint_series hx
    have hvx : packetSpeed x = 0 := (indicator_of_mem hc _).trans hv
    have hsx : packet x = 0 := (indicator_of_mem hc _).trans hs
    rw [hvx,← hasDerivWithinAt_univ]
    have hI : HasDerivWithinAt packet 0 (Icc 0 1) x := by
      apply ((series_deriv x).hasDerivWithinAt.congr_deriv hv).congr_of_mem _ hc
      exact fun y hy => indicator_of_mem hy _
    have hO : HasDerivWithinAt packet 0 (Icc 0 1)ᶜ x := by
      apply (hasDerivWithinAt_const x _ (0:ℝ)).congr _ hsx
      exact fun _ hy => indicator_of_notMem hy _
    simpa using hI.union hO
  · rw [packetSpeed,indicator_of_notMem hc]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hc] with y hy
    exact indicator_of_notMem hy _

theorem packet_smooth : ContDiff ℝ 1 packet := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (packet_deriv x).differentiableAt,?_⟩
  rw [show deriv packet = packetSpeed from funext fun x => (packet_deriv x).deriv]
  apply speed_cont.indicator
  intro x hx
  exact (endpoint_series (by simpa [frontier_Icc (show (0:ℝ) ≤ 1 by norm_num)] using hx)).2

theorem packet_support : HasCompactSupport packet :=
  HasCompactSupport.intro isCompact_Icc (fun x hx => indicator_of_notMem hx _)

end

section
open Real Set MeasureTheory

theorem mode_pair (n k : ℕ) :
    (∫ x : ℝ in 0..1, wave (freq k) x * mode n x) =
      if k=n then amp n / 2 else 0 := by
  have h (x : ℝ) : wave (freq k) x * mode n x =
      amp n * (wave (freq k) x * wave (freq n) x -
                (wave (freq k) x * wave (2*(freq n:ℤ)) x) / 2) := by unfold mode; ring
  have hk : (0:ℤ) < freq k := by exact_mod_cast freq_pos k
  have hn : (0:ℤ) < freq n := by exact_mod_cast freq_pos n
  have hne : (freq k : ℤ) ≠ 2*(freq n : ℤ) := by exact_mod_cast freq_ne_twice k n
  have heq : ((freq k:ℤ) = freq n) ↔ k=n := by simp [freq_strict.injective.eq_iff]
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub,
      intervalIntegral.integral_div,sineInner hk hn,sineInner hk (show 0 < 2*(freq n:ℤ) by omega)]
  · simp only [if_neg hne, zero_div, sub_zero, heq]
    by_cases e : k=n <;> simp [e,div_eq_mul_inv]
  all_goals apply Continuous.intervalIntegrable; unfold wave; fun_prop

theorem packet_pair (k : ℕ) :
    (∫ x : ℝ, wave (freq k) x * packet x) = amp k / 2 := by
  let F (n : ℕ) (x : ℝ) := wave (freq k) x * mode n x
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  have hcont (n : ℕ) : Continuous (F n) := by
    apply Continuous.mul
    · unfold wave; fun_prop
    · exact (fun x => (mode_deriv n x).continuousAt : ∀ x, ContinuousAt (mode n) x) |> continuous_iff_continuousAt.mpr
  have hI (n : ℕ) : Integrable (F n) μ := (hcont n).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hB (n : ℕ) (x : ℝ) : ‖F n x‖ ≤ (1/2:ℝ)^n * 2 := by
    dsimp only [F]; rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans (mode_bound n x)
  have hSum : Summable fun n => ∫ x, ‖F n x‖ ∂μ := by
    apply (summable_geometric_two.mul_right 2).of_nonneg_of_le (fun n => integral_nonneg (fun x => norm_nonneg _))
    intro n
    calc
      _ ≤ ∫ _ : ℝ, (1/2:ℝ)^n * 2 ∂μ := by
        apply integral_mono (hI n).norm _ (hB n)
        exact integrableOn_const (by simp [Real.volume_Ioc])
      _ = _ := by simp [μ,Measure.real,Real.volume_Ioc]
  have hInt (n : ℕ) : (∫ x, F n x ∂μ) = if k=n then amp n/2 else 0 := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using mode_pair n k
  have hfun (x : ℝ) : wave (freq k) x * packet x =
      (Icc (0:ℝ) 1).indicator (fun y => ∑' n, F n y) x := by
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · simp only [packet,indicator_of_mem hx,series,F,tsum_mul_left]
    · simp [packet,hx]
  simp_rw [hfun]
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc]
  change (∫ x, ∑' n, F n x ∂μ) = _
  rw [← integral_tsum_of_summable_integral_norm hI hSum]
  simp_rw [hInt]
  simp

end

section
open Real Set MeasureTheory

def base (s x : ℝ) := (1+(s*x)^2)⁻¹
theorem base_pos (s x : ℝ) : 0 < base s x := by unfold base; positivity
theorem base_smooth (s : ℝ) : ContDiff ℝ 1 (base s) := by
  unfold base; apply ContDiff.inv (by fun_prop); intro x; exact ne_of_gt (show 0 < 1+(s*x)^2 by positivity)
theorem base_int {s : ℝ} (hs : 0 < s) : Integrable (base s) :=
  integrable_inv_one_add_sq.comp_mul_left' hs.ne'
theorem base_deriv {s : ℝ} (hs : 0 < s) (x : ℝ) : |deriv (base s) x| ≤ s * base s x := by
  have h : HasDerivAt (base s) (-(2*(s*x)*s)/(1+(s*x)^2)^2) x := by
    unfold base
    convert! ((((hasDerivAt_id x).const_mul s).pow 2).const_add 1).inv (show 1+(s*x)^2 ≠ 0 by positivity) using 1 <;> simp <;> ring
  rw [h.deriv,abs_div,abs_neg,abs_mul,abs_mul,abs_of_pos hs,abs_of_pos (show 0 < (2:ℝ) by norm_num),
    abs_of_pos (by positivity : 0 < (1+(s*x)^2)^2)]
  unfold base
  have hsq : |s*x|^2 = (s*x)^2 := sq_abs _
  field_simp
  nlinarith [mul_nonneg hs.le (sq_nonneg (|s*x|-1)), mul_nonneg (sq_nonneg (s*x)) (mul_nonneg hs.le (sq_nonneg (|s*x|-1)))]

theorem base_lower {s x : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hx : x ∈ Icc (0:ℝ) 1) :
    1/2 ≤ base s x := by
  have h0 : 0 ≤ s*x := mul_nonneg hs.le hx.1
  have h1 : s*x ≤ 1 := mul_le_one₀ hs1 hx.1 hx.2
  unfold base; rw [← one_div,div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 1+s*x by linarith)]

def combined (s a x : ℝ) := base s x + a * packet x

theorem positive_perturbation {ε : ℝ} (he : 0 < ε) :
    ∃ s a : ℝ, 0 < s ∧ 0 < a ∧
      (∀ x, 0 < combined s a x) ∧ (∀ x, |deriv (combined s a) x| ≤ ε * combined s a x) := by
  obtain ⟨U,hU⟩ := isCompact_Icc (a:=(0:ℝ)) (b:=1) |>.exists_bound_of_continuousOn packet_smooth.continuous.continuousOn
  obtain ⟨V,hV⟩ := isCompact_Icc (a:=(0:ℝ)) (b:=1) |>.exists_bound_of_continuousOn (packet_smooth.continuous_deriv (by simp)).continuousOn
  let K := max (max U V) 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let s := min 1 (ε/4)
  have hs : 0 < s := lt_min zero_lt_one (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hse : 4*s ≤ ε := by have := min_le_right (1:ℝ) (ε/4); dsimp [s]; linarith
  let a := s/(4*K)
  have ha : 0 < a := div_pos hs (by positivity)
  have hcap : a*K = s/4 := by dsimp [a]; field_simp
  have est (x : ℝ) : |a*packet x| ≤ base s x / 2 ∧ |a*deriv packet x| ≤ s * base s x := by
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · have hB := base_lower hs hs1 hx
      have hu : |packet x| ≤ K := (hU x hx).trans (le_trans (le_max_left _ _) (le_max_left _ _))
      have hv : |deriv packet x| ≤ K := (hV x hx).trans (le_trans (le_max_right _ _) (le_max_left _ _))
      simp only [abs_mul,abs_of_pos ha]
      constructor
      · calc
          _ ≤ a*K := mul_le_mul_of_nonneg_left hu ha.le
          _ ≤ _ := by rw [hcap]; linarith
      · calc
          _ ≤ a*K := mul_le_mul_of_nonneg_left hv ha.le
          _ ≤ _ := by rw [hcap]; nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hB)]
    · rw [(packet_deriv x).deriv]
      simp only [packet,packetSpeed,indicator_of_notMem hx,mul_zero,abs_zero]
      exact ⟨(half_pos (base_pos s x)).le,mul_nonneg hs.le (base_pos s x).le⟩
  have half (x : ℝ) : base s x / 2 ≤ combined s a x := by
    unfold combined; linarith [neg_abs_le (a*packet x),(est x).1]
  have pos (x : ℝ) : 0 < combined s a x := lt_of_lt_of_le (half_pos (base_pos s x)) (half x)
  refine ⟨s,a,hs,ha,pos,?_⟩
  intro x
  have hd := ((base_smooth s).differentiable (by simp) x).hasDerivAt.add (((packet_smooth.differentiable (by simp) x).hasDerivAt).const_mul a)
  change |deriv (base s + fun y => a*packet y) x| ≤ _
  rw [hd.deriv]
  calc
    _ ≤ |deriv (base s) x| + |a*deriv packet x| := abs_add_le _ _
    _ ≤ 2*(s*base s x) := by linarith [base_deriv hs x,(est x).2]
    _ ≤ (4*s)*combined s a x := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr (half x))]
    _ ≤ _ := mul_le_mul_of_nonneg_right hse (pos x).le

end

section
open Complex Real MeasureTheory Filter
open scoped FourierTransform Topology

theorem universal {f : ℝ → ℝ} {ε : ℝ}
    (hf : ContDiff ℝ 1 f) (hi : Integrable f)
    (hb : ∀ x, |deriv f x| ≤ ε * |f x|) :
    Tendsto (fun t : ℝ => |t| * ‖𝓕 (fun x : ℝ => (f x : ℂ)) t‖) (cocompact ℝ) (𝓝 0) := by
  let g : ℝ → ℂ := fun x => (f x : ℂ)
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hdr : ∀ x, HasDerivAt g ((deriv f x : ℝ) : ℂ) x := fun x =>
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hd x).hasDerivAt
  have hdg : deriv g = fun x => ((deriv f x : ℝ) : ℂ) := funext fun x => (hdr x).deriv
  have hid : Integrable (deriv f) := (hi.norm.const_mul ε).mono' (hf.continuous_deriv (by simp)).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hb x)
  have hgi : Integrable g := Complex.ofRealCLM.integrable_comp hi
  have hgdi : Integrable (deriv g) := hdg ▸ Complex.ofRealCLM.integrable_comp hid
  have hFour := Real.fourier_deriv hgi (fun x => (hdr x).differentiableAt) hgdi
  have hz := (Real.zero_at_infty_fourier (deriv g)).norm
  rw [hFour] at hz
  have hh := hz.const_mul (2 * Real.pi)⁻¹
  simp only [norm_zero,mul_zero] at hh
  apply hh.congr'
  filter_upwards with t
  simp [g,smul_eq_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  field_simp

end

section
open Real Set MeasureTheory
open scoped FourierTransform

theorem sine_integrable {f : ℝ → ℝ} (hf : Integrable f) (m : ℤ) :
    Integrable (fun x => wave m x * f x) :=
  hf.bdd_mul (by unfold wave; fun_prop) (ae_of_all _ fun _ => Real.abs_sin_le_one _)

theorem imaginary_fourier {f : ℝ → ℝ} (hf : Integrable f) (m : ℤ) :
    (𝓕 (fun x => (f x : ℂ)) (m:ℝ)).im = -(∫ x, wave m x * f x) := by
  let ker (x : ℝ) : ℂ := Complex.exp ((-2*π*x*(m:ℝ) : ℝ) * Complex.I)
  have hk : Continuous ker := by dsimp [ker]; fun_prop
  have hg : Integrable (fun x => ker x * (f x : ℂ)) :=
    (Complex.ofRealCLM.integrable_comp hf).bdd_mul hk.aestronglyMeasurable
      (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [Real.fourier_real_eq_integral_exp_smul]
  change RCLike.im (∫ x, ker x * (f x : ℂ)) = _
  rw [← integral_im hg, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  change (ker x * (f x : ℂ)).im = _
  simp only [ker, Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,Complex.exp_ofReal_mul_I_im]
  rw [show -2*π*x*(m:ℝ) = -(angle m*x) by unfold angle; ring,Real.sin_neg]
  simp [wave]

theorem envelope_pair (s : ℝ) (m : ℤ) : (∫ x : ℝ, wave m x * base s x) = 0 := by
  let fn (x : ℝ) := wave m x * base s x
  have odd (x : ℝ) : fn (-x) = -fn x := by simp [fn,wave,base,mul_neg]
  have h := integral_neg_eq_self fn volume
  simp_rw [odd] at h
  rw [integral_neg] at h
  change (∫ x, fn x) = 0
  linarith

theorem combined_int {s : ℝ} (hs : 0 < s) (a : ℝ) : Integrable (combined s a) :=
  (base_int hs).add ((packet_smooth.continuous.integrable_of_hasCompactSupport packet_support).const_mul a)

theorem combined_pair {s : ℝ} (hs : 0 < s) (a : ℝ) (k : ℕ) :
    (∫ x : ℝ, wave (freq k) x * combined s a x) = a * (amp k / 2) := by
  have h (x : ℝ) : wave (freq k) x * combined s a x =
      wave (freq k) x * base s x + a * (wave (freq k) x * packet x) := by unfold combined; ring
  simp_rw [h]
  rw [integral_add (sine_integrable (base_int hs) _) ((sine_integrable
    (packet_smooth.continuous.integrable_of_hasCompactSupport packet_support) _).const_mul a),
    integral_const_mul,envelope_pair,packet_pair,zero_add]

end

section
open Real Set MeasureTheory Filter
open scoped Topology FourierTransform

theorem sharp {ε : ℝ} (he : 0 < ε) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ Integrable f ∧ (∫ x, f x) = 1 ∧
      (∀ x, 0 < f x) ∧ (∀ x, |deriv f x| ≤ ε*f x) ∧
      ∀ δ : ℝ, 0 < δ → ∀ M T : ℝ, ∃ t : ℝ, T ≤ t ∧
        M < t^(1+δ) * ‖𝓕 (fun x : ℝ => (f x : ℂ)) t‖ := by
  obtain ⟨s,a,hs,ha,hpos,hd⟩ := positive_perturbation he
  let g := combined s a
  have gs : ContDiff ℝ 1 g := (base_smooth s).add (contDiff_const.mul packet_smooth)
  have gi : Integrable g := combined_int hs a
  have mpos : 0 < ∫ x, g x :=
    integral_pos_of_integrable_nonneg_nonzero gs.continuous gi (fun x => (hpos x).le) (hpos 0).ne'
  let c := (∫ x, g x)⁻¹
  have hc : 0 < c := inv_pos.mpr mpos
  let f := fun x => c*g x
  have fi : Integrable f := gi.const_mul c
  refine ⟨f, contDiff_const.mul gs,fi,?_,fun x => mul_pos hc (hpos x),?_,?_⟩
  · dsimp only [f,c]; rw [integral_const_mul,inv_mul_cancel₀ mpos.ne']
  · intro x
    have hx : deriv f x = c * deriv g x := (((gs.differentiable (by simp) x).hasDerivAt).const_mul c).deriv
    rw [hx,abs_mul,abs_of_pos hc]
    calc
      _ ≤ c*(ε*g x) := mul_le_mul_of_nonneg_left (hd x) hc.le
      _ = _ := by dsimp [f]; ring
  · intro δ hδ M T
    have coeff (n : ℕ) : (c*a/2)*amp n ≤ ‖𝓕 (fun x : ℝ => (f x : ℂ)) (freq n : ℝ)‖ := by
      have h := imaginary_fourier fi (freq n : ℤ)
      simp only [Int.cast_natCast] at h
      have hfun (x : ℝ) : wave (freq n) x * f x = c*(wave (freq n) x * combined s a x) := by dsimp [f,g];ring
      simp_rw [hfun] at h
      rw [integral_const_mul,combined_pair hs] at h
      have hi := Complex.abs_im_le_norm (𝓕 (fun x : ℝ => (f x : ℂ)) (freq n : ℝ))
      have hap := amp_pos n
      rw [h,abs_neg,abs_of_pos (by positivity : 0 < c*(a*(amp n/2)))] at hi
      linarith
    have hc' : 0 < c*a/2 := by positivity
    have hev : ∀ᶠ n : ℕ in atTop, T ≤ (freq n : ℝ) ∧ M/(c*a/2) < amp n * (freq n:ℝ)^(1+δ) :=
      (freq_atTop.eventually (eventually_ge_atTop T)).and ((amp_growth hδ).eventually (eventually_gt_atTop _))
    obtain ⟨n,hn,hm⟩ := hev.exists
    refine ⟨freq n,hn,?_⟩
    calc
      M < (amp n*(freq n:ℝ)^(1+δ))*(c*a/2) := (div_lt_iff₀ hc').mp hm
      _ = (freq n:ℝ)^(1+δ)*((c*a/2)*amp n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (coeff n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem complete_result :
    (∀ (f : ℝ → ℝ) (ε : ℝ), ContDiff ℝ 1 f → Integrable f →
      (∀ x, |deriv f x| ≤ ε * |f x|) →
      Tendsto (fun t : ℝ => |t| * ‖𝓕 (fun x : ℝ => (f x : ℂ)) t‖) (cocompact ℝ) (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ Integrable f ∧ (∫ x, f x) = 1 ∧
      (∀ x, 0 < f x) ∧ (∀ x, |deriv f x| ≤ ε*f x) ∧
      ∀ δ : ℝ, 0 < δ → ∀ M T : ℝ, ∃ t : ℝ, T ≤ t ∧
        M < t^(1+δ) * ‖𝓕 (fun x : ℝ => (f x : ℂ)) t‖) := by
  exact ⟨fun _ _ hf hi hb => universal hf hi hb,fun _ he => sharp he⟩

end

end OMA.S_mo_286173

theorem OMA.solution : type_of% @OMA.S_mo_286173.main :=
  OMA.S_mo_286173.complete_result
