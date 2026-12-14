import OMAStatements.S_mo_281703

/-!
Put opposite coefficients on successive pairs of integers. On the dyadic
block of pair indices N through 2N-1, give each pair the phase of its
first integer raised to iN. The paired terms form an absolutely convergent
series when Re(s)>0 and the last unpaired term vanishes there. At s=1+iN,
each pair has a positive real contribution bounded below by a fixed
positive constant divided by N. This prevents uniform Cauchy convergence.

To move the ordinary abscissa to t while retaining the two higher ones,
add the series with coefficient n^(t-1). At s=t it is the harmonic
series. On half-planes strictly to the right it is uniformly absolutely
convergent. The arguments include arbitrary first coefficients and complex
arguments in the original Dirichlet series.
-/
section
namespace OMA.S_mo_281703
noncomputable section
open Complex
def phase (T x : ℝ) : ℂ := Complex.exp ((T * Real.log x : ℝ) * I)
def testPoint (T : ℝ) : ℂ := 1 + (T : ℂ) * I
def margin : ℝ := (1 - Real.cos (1 / 5)) / 5

lemma margin_pos : 0 < margin := by
  have h : Real.cos (1/5) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
      ⟨by norm_num,by linarith [Real.pi_gt_three]⟩ (by norm_num)
  simpa [margin] using (show 0 < (1 - Real.cos (1/5))/5 by rw [Real.cos_zero] at h; linarith)

lemma norm_phase (T x : ℝ) : ‖phase T x‖ = 1 := by
  simp [phase,Complex.norm_exp]

lemma norm_weight {x : ℝ} (hx : 0 < x) (s : ℂ) : ‖weight x s‖ = x ^ (-s.re) := by
  simp [weight,Complex.norm_exp,Real.rpow_def_of_pos hx,mul_comm]

lemma aligned (T x y : ℝ) (hy : 0 < y) :
    (phase T x * weight y (testPoint T)).re =
      (Real.cos (T*(Real.log x - Real.log y))) / y := by
  rw [phase,weight,← Complex.exp_add]
  have hp : ((T * Real.log x : ℝ):ℂ) * I + -(testPoint T * (Real.log y : ℝ)) =
      ((-(Real.log y):ℝ):ℂ) + ((T*(Real.log x-Real.log y):ℝ):ℂ)*I := by
    simp [testPoint]; ring
  rw [hp,Complex.exp_re]
  simp [Complex.add_re,Complex.add_im,Real.exp_neg,Real.exp_log hy,div_eq_inv_mul]

lemma log_increment {x : ℝ} (hx : 0 < x) :
    (x+1)⁻¹ ≤ Real.log (x+1)-Real.log x ∧ Real.log (x+1)-Real.log x ≤ x⁻¹ := by
  have hp : 0 < x+1 := by positivity
  have eq := Real.log_div hp.ne' hx.ne'
  constructor
  · rw [←eq]
    calc (x+1)⁻¹ = 1 - ((x+1)/x)⁻¹ := by field_simp; ring
         _ ≤ _ := Real.one_sub_inv_le_log_of_pos (div_pos hp hx)
  · rw [←eq]
    calc _ ≤ (x+1)/x-1 := Real.log_le_sub_one_of_pos (div_pos hp hx)
         _ = _ := by field_simp; ring

/-- A positive part survives in each aligned pair on the line Re(s)=1. -/
theorem pair_lower {T x : ℝ} (hT : 1 ≤ T) (hx : T ≤ x) (hx' : x+1 ≤ 5*T) :
    margin / T ≤ (phase T x * (weight x (testPoint T)-weight (x+1) (testPoint T))).re := by
  have pt : 0<T := by linarith
  have px : 0<x := lt_of_lt_of_le pt hx
  have px' : 0<x+1 := by positivity
  let θ := T*(Real.log (x+1)-Real.log x)
  obtain ⟨hl,hu⟩ := log_increment px
  have bounds : 1/5 ≤ θ ∧ θ ≤ 1 := by
    constructor
    · calc 1/5 ≤ T*(x+1)⁻¹ := by rw [←div_eq_mul_inv]; apply (le_div_iff₀ px').2; linarith
           _ ≤ _ := mul_le_mul_of_nonneg_left hl pt.le
    · calc θ ≤ T*x⁻¹ := mul_le_mul_of_nonneg_left hu pt.le
           _ ≤ 1 := by rw [←div_eq_mul_inv]; exact (div_le_one px).2 hx
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 1/5)
    (by linarith [bounds.2,Real.pi_gt_three] : θ ≤ Real.pi) bounds.1
  have eq : T*(Real.log x-Real.log (x+1)) = -θ := by dsimp [θ];ring
  rw [mul_sub,Complex.sub_re,aligned _ _ _ px,aligned _ _ _ px',sub_self,mul_zero,Real.cos_zero,eq,Real.cos_neg]
  have inv : 1/(x+1) ≤ 1/x := by gcongr <;> linarith
  have non : 0 ≤ 1 - Real.cos (1/5) := by linarith [Real.cos_le_one (1/5)]
  calc margin/T = (1-Real.cos (1/5))/(5*T) := by unfold margin;ring
       _ ≤ (1-Real.cos (1/5))/(x+1) := by gcongr
       _ ≤ (1-Real.cos θ)/(x+1) := by gcongr
       _ ≤ 1/x - Real.cos θ/(x+1) := by rw [sub_div];linarith
end
end OMA.S_mo_281703
end

section
namespace OMA.S_mo_281703
noncomputable section
open Filter Complex Topology Finset

def location (n : ℕ) : ℝ := 2*(n:ℝ)+2
def frequency (n : ℕ) : ℕ := 2^(Nat.log2 n)
def amplitude (n : ℕ) : ℂ := phase (frequency n) (location n)
def pairTerm (n : ℕ) (s : ℂ) : ℂ :=
  amplitude n * (weight (location n) s - weight (location n+1) s)

lemma location_pos (n : ℕ) : 0 < location n := by unfold location; positivity

theorem block_lower (k : ℕ) :
    margin ≤ (∑ n ∈ Ico (2^k) (2*2^k), pairTerm n (testPoint (2^k : ℕ))).re := by
  let N : ℕ := 2^k
  have hN : 1 ≤ N := Nat.one_le_pow _ _ (by decide)
  change margin ≤ (∑ n ∈ Ico N (2*N), pairTerm n (testPoint N)).re
  rw [Complex.re_sum]
  calc margin = ∑ _n ∈ Ico N (2*N), margin / (N:ℝ) := by
         simp [nsmul_eq_mul,show 2*N-N=N by omega];field_simp
       _ ≤ _ := by
         apply sum_le_sum
         intro n hn
         obtain ⟨hl,hh⟩ := mem_Ico.mp hn
         have hf : frequency n = N := by
           unfold frequency
           congr 1
           apply (Nat.log2_eq_iff (by omega : n ≠ 0)).2
           exact ⟨hl,by simpa [pow_succ,N,mul_comm] using hh⟩
         unfold pairTerm amplitude
         rw [hf]
         apply pair_lower (by exact_mod_cast hN)
         · unfold location; exact_mod_cast (show N ≤ 2*n+2 by omega)
         · unfold location; exact_mod_cast (show 2*n+2+1 ≤ 5*N by omega)

lemma local_bound (s : ℂ) {x : ℝ} (px : 0 < x) (large : ‖s‖ ≤ x) :
    ‖weight x s - weight (x+1) s‖ ≤ 2 * ‖s‖ * x ^ (-s.re-1) := by
  let y := Real.log (x+1)-Real.log x
  obtain ⟨yl,yu⟩ := log_increment px
  have hy : 0 ≤ y := le_trans (by positivity : 0 ≤ (x+1)⁻¹) yl
  have eq : weight (x+1) s = weight x s * exp (-(s*(y:ℂ))) := by
    rw [weight,weight,←Complex.exp_add]
    congr 1
    dsimp [y]
    push_cast
    ring
  have normz : ‖-(s*(y:ℂ))‖ = ‖s‖*y := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy]
  have le1 : ‖-(s*(y:ℂ))‖ ≤ 1 := by
    rw [normz]
    calc ‖s‖*y ≤ ‖s‖ * x⁻¹ := mul_le_mul_of_nonneg_left yu (norm_nonneg _)
         _ ≤ 1 := by rw [←div_eq_mul_inv];exact (div_le_one px).2 large
  rw [eq,←mul_one_sub,norm_mul,norm_weight px,norm_sub_rev]
  calc _ ≤ x^(-s.re) * (2*‖-(s*(y:ℂ))‖) :=
         mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le le1) (Real.rpow_nonneg px.le _)
       _ ≤ x^(-s.re) * (2*(‖s‖*x⁻¹)) := by rw [normz];gcongr
       _ = _ := by rw [sub_eq_add_neg,Real.rpow_add px,Real.rpow_neg_one];ring

theorem paired_summable (s : ℂ) (hs : 0 < s.re) : Summable (fun n => pairTerm n s) := by
  have maj : Summable (fun n : ℕ => 2*‖s‖ * (n:ℝ)^(-s.re-1)) :=
    (Real.summable_nat_rpow.mpr (by linarith : -s.re-1 < -1)).mul_left _
  apply Summable.of_norm_bounded_eventually maj
  have grow : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [grow.eventually_ge_atTop ‖s‖,eventually_ge_atTop 1] with n hn hn'
  have h : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hloc : (n:ℝ) ≤ location n := by unfold location;linarith
  calc ‖pairTerm n s‖ = ‖weight (location n) s - weight (location n+1) s‖ := by
         simp [pairTerm,amplitude,norm_mul,norm_phase]
       _ ≤ _ := (local_bound s (location_pos n) (hn.trans hloc)).trans
         (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h hloc (by linarith)) (by positivity))
end
end OMA.S_mo_281703
end

section
namespace OMA.S_mo_281703
noncomputable section
open Filter Complex Topology Finset

/-- Index i represents the integer i+2. The coefficient of 1 is zero. -/
def baseCoeff (i : ℕ) : ℂ := if i%2=0 then amplitude (i/2) else -amplitude (i/2)
def term (a : ℕ → ℂ) (i : ℕ) (s : ℂ) := a i * weight ((i:ℝ)+2) s
def partialSum (a : ℕ → ℂ) (N : ℕ) (s : ℂ) := ∑ i ∈ range N, term a i s

lemma norm_base (i : ℕ) : ‖baseCoeff i‖=1 := by
  unfold baseCoeff;split <;> simp [amplitude,norm_phase]

lemma even_term (n : ℕ) (s : ℂ) :
    term baseCoeff (2*n) s = amplitude n * weight (location n) s := by
  simp [term,baseCoeff,location]

lemma odd_term (n : ℕ) (s : ℂ) :
    term baseCoeff (2*n+1) s = -(amplitude n * weight (location n+1) s) := by
  simp [term,baseCoeff,location,show (1+2*n)/2=n by omega,add_assoc,add_comm,add_left_comm]

theorem even_sum (n : ℕ) (s : ℂ) : partialSum baseCoeff (2*n) s = ∑ i ∈ range n, pairTerm i s := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    change partialSum baseCoeff (2*n+1+1) s = _
    rw [partialSum,sum_range_succ,sum_range_succ,←partialSum,ih,sum_range_succ]
    rw [even_term,odd_term,pairTerm,mul_sub];abel

theorem base_converges (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun n => partialSum baseCoeff n s) atTop (𝓝 (∑' i, pairTerm i s)) := by
  have divT : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    rw [Filter.tendsto_atTop];intro b;filter_upwards [eventually_ge_atTop (2*b)] with n hn;omega
  have lengths : Tendsto (fun n : ℕ => location n) atTop atTop := by
    apply tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ location n by unfold location;linarith)
    exact tendsto_natCast_atTop_atTop
  have paired := (paired_summable s hs).hasSum.tendsto_sum_nat.comp divT
  have decay := (tendsto_rpow_neg_atTop hs).comp (lengths.comp divT)
  have small : Tendsto (fun n : ℕ => if n%2=0 then (0:ℂ) else term baseCoeff (2*(n/2)) s) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ decay
    filter_upwards [] with n
    split
    · simp [Real.rpow_nonneg (location_pos _).le]
    · simp [even_term,amplitude,norm_phase,norm_weight (location_pos _)]
  have same (n : ℕ) : partialSum baseCoeff n s =
      (∑ i ∈ range (n/2), pairTerm i s) + (if n%2=0 then 0 else term baseCoeff (2*(n/2)) s) := by
    rw [←even_sum]
    split_ifs with parity
    · simp [show 2*(n/2)=n by omega]
    · nth_rw 1 [show n=2*(n/2)+1 by omega]
      exact sum_range_succ _ _
  simpa only [←same,Function.comp_apply,add_zero] using paired.add small

lemma upper_majorant {t : ℝ} (ht : 1<t) :
    Summable (fun i : ℕ => ((i:ℝ)+2)^(-t)) := by
  have h := (Real.summable_nat_rpow.mpr (by linarith : -t < -1))
  simpa only [Nat.cast_add,Nat.cast_ofNat] using (summable_nat_add_iff 2).2 h

theorem base_abs_uniform {t : ℝ} (ht : 1<t) :
    (∀ s : ℂ, t ≤ s.re → Summable (fun i => ‖term baseCoeff i s‖)) ∧
    TendstoUniformlyOn (partialSum baseCoeff) (fun s => ∑' i, term baseCoeff i s)
      atTop {s : ℂ | t ≤ s.re} := by
  have bound (i : ℕ) (s : ℂ) (h : t ≤ s.re) : ‖term baseCoeff i s‖ ≤ ((i:ℝ)+2)^(-t) := by
    simp only [term,norm_mul,norm_base,one_mul,norm_weight (by positivity : 0 < (i:ℝ)+2)]
    apply Real.rpow_le_rpow_of_exponent_le <;> linarith
  exact ⟨fun s h => .of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => bound i s h) (upper_majorant ht),
    tendstoUniformlyOn_tsum_nat (upper_majorant ht) (fun i s h => bound i s h)⟩
end
end OMA.S_mo_281703
end

section
namespace OMA.S_mo_281703
noncomputable section
open Filter Complex Topology Finset

def line : Set ℂ := {s | s.re=1}

theorem no_uniform_on_line (L : ℂ → ℂ) : ¬TendstoUniformlyOn (partialSum baseCoeff) L atTop line := by
  intro hu
  obtain ⟨b,hb⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hu) (margin/3) (by linarith [margin_pos]))
  let N := 2^b
  have pos : 0<N := by dsimp [N];positivity
  have bn : b ≤ N := (Nat.lt_two_pow_self).le
  let s := testPoint N
  have sl : s∈line := by simp [s,line,testPoint]
  have le := hb (2*N) (by omega) s sl
  have hi := hb (2*(2*N)) (by omega) s sl
  have tr := dist_triangle (partialSum baseCoeff (2*(2*N)) s) (L s) (partialSum baseCoeff (2*N) s)
  rw [dist_comm (partialSum baseCoeff (2*(2*N)) s) (L s)] at tr
  rw [dist_eq_norm,even_sum,even_sum,←sum_Ico_eq_sub _ (by omega : N≤2*N)] at tr
  have lo := block_lower b
  have mag : (∑ n ∈ Ico N (2*N), pairTerm n s).re ≤ ‖∑ n ∈ Ico N (2*N), pairTerm n s‖ :=
    Complex.re_le_norm _
  change margin ≤ (∑ n ∈ Ico N (2*N), pairTerm n s).re at lo
  rw [even_sum] at hi le
  linarith [margin_pos]

/-- Convergence of a series in natural order forces individual terms to vanish. -/
theorem vanishes {a : ℕ → ℂ} {s l : ℂ} (h : Tendsto (fun N => partialSum a N s) atTop (𝓝 l)) :
    Tendsto (fun i => term a i s) atTop (𝓝 0) := by
  have hv := (h.comp (tendsto_add_atTop_nat 1)).sub h
  simpa only [Function.comp_apply,partialSum,sum_range_succ,add_sub_cancel_left,sub_self] using hv

theorem base_exact_lower (s : ℂ) (hs : s.re ≤ 0) :
    ¬∃ l : ℂ, Tendsto (fun N => partialSum baseCoeff N s) atTop (𝓝 l) := by
  rintro ⟨l,h⟩
  have hv := (vanishes h).norm
  have ev := (tendsto_order.mp hv).2 (1/2) (by norm_num)
  obtain ⟨i,hi⟩ := ev.exists
  have lb : 1 ≤ ‖term baseCoeff i s‖ := by
    simp only [term,norm_mul,norm_base,one_mul,norm_weight (by positivity : 0 < (i:ℝ)+2)]
    exact Real.one_le_rpow (by linarith [Nat.cast_nonneg (α:=ℝ) i]) (by linarith)
  linarith
end
end OMA.S_mo_281703
end

section
namespace OMA.S_mo_281703
noncomputable section
open Filter Complex Topology Finset

def OrdinaryOn (a : ℕ → ℂ) (r : ℝ) : Prop :=
  ∀ s ∈ halfPlane r, ∃ l : ℂ, Tendsto (fun n => partialSum a n s) atTop (𝓝 l)
def UniformOn (a : ℕ → ℂ) (r : ℝ) : Prop :=
  ∃ L : ℂ → ℂ, TendstoUniformlyOn (partialSum a) L atTop (halfPlane r)
def AbsoluteOn (a : ℕ → ℂ) (r : ℝ) : Prop :=
  ∀ s ∈ halfPlane r, Summable (fun i => ‖term a i s‖)

def Abscissae (a : ℕ → ℂ) (c u b : ℝ) : Prop :=
  Cut (OrdinaryOn a) c ∧ Cut (UniformOn a) u ∧ Cut (AbsoluteOn a) b

lemma norm_term (a : ℕ → ℂ) (i : ℕ) (s : ℂ) :
    ‖term a i s‖ = ‖a i‖ * ((i:ℝ)+2)^(-s.re) := by
  simp [term,norm_mul,norm_weight (by positivity : 0<(i:ℝ)+2)]

/-- Absolute convergence at a real point gives uniform convergence on its closed right half-plane. -/
lemma uniform_of_abs (a : ℕ → ℂ) (r : ℝ) (ha : Summable (fun i => ‖term a i (r:ℂ)‖)) :
    TendstoUniformlyOn (partialSum a) (fun s => ∑' i, term a i s) atTop {s : ℂ | r ≤ s.re} := by
  apply tendstoUniformlyOn_tsum_nat ha
  intro i s hs; rw [norm_term,norm_term,Complex.ofReal_re]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α:=ℝ) i]) (neg_le_neg hs)

theorem base_abscissae : Abscissae baseCoeff 0 1 1 := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro r hr s hs
    exact ⟨_,base_converges s (hr.trans hs)⟩
  · intro r hr all
    exact base_exact_lower 0 (by simp) (all 0 (by simpa [halfPlane] using hr))
  · intro r hr
    exact ⟨_,(base_abs_uniform hr).2.mono (fun s (h : r < s.re) => show r ≤ s.re from h.le)⟩
  · rintro r hr ⟨L,hL⟩
    apply no_uniform_on_line L (hL.mono ?_)
    intro s (hs : s.re=1);exact show r<s.re by rwa [hs]
  · intro r hr s hs;exact (base_abs_uniform hr).1 s (le_of_lt hs)
  · intro r hr all
    have h := uniform_of_abs baseCoeff 1 (all 1 (by simpa [halfPlane] using hr))
    apply no_uniform_on_line _ (h.mono ?_)
    intro s (hs : s.re=1);exact hs.ge

lemma cut_sInf {P : ℝ → Prop} {b : ℝ} (h : Cut P b) : sInf {r | P r} = b := by
  apply le_antisymm
  · apply le_of_forall_gt
    intro s hs
    have m : b < (b+s)/2 := by linarith
    have bound : BddBelow {r | P r} :=
      ⟨b,fun r hr => le_of_not_gt (fun lt => h.2 r lt hr)⟩
    exact (csInf_le bound (h.1 _ m : (b+s)/2 ∈ {r | P r})).trans_lt (by linarith)
  · apply le_csInf ⟨b+1,h.1 _ (by linarith)⟩
    exact fun r hr => le_of_not_gt (fun lt => h.2 r lt hr)
end
end OMA.S_mo_281703
end

section
namespace OMA.S_mo_281703
noncomputable section
open Filter Complex Topology Finset

/-- A translated zeta series, with its initial coefficient omitted. -/
def bump (t : ℝ) (i : ℕ) : ℂ := (((i:ℝ)+2)^(t-1) : ℝ)

lemma weight_real {x : ℝ} (hx : 0<x) (r : ℝ) : weight x (r:ℂ) = ((x^(-r):ℝ):ℂ) := by
  rw [weight,Real.rpow_def_of_pos hx,Complex.ofReal_exp]
  push_cast;ring_nf

lemma norm_bump (t : ℝ) (s : ℂ) (i : ℕ) :
    ‖term (bump t) i s‖ = ((i:ℝ)+2)^(t-1-s.re) := by
  have hx : 0<(i:ℝ)+2 := by positivity
  rw [norm_term,bump,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hx.le _),←Real.rpow_add hx]
  congr 1

lemma bump_boundary (t : ℝ) (i : ℕ) : term (bump t) i (t:ℂ) = ((1/((i:ℝ)+2):ℝ):ℂ) := by
  have hx : 0<(i:ℝ)+2 := by positivity
  rw [term,bump,weight_real hx,←Complex.ofReal_mul,←Real.rpow_add hx,show t-1+ -t= -1 by ring,Real.rpow_neg_one,one_div]

lemma bump_diverges (t : ℝ) (l : ℂ) : ¬ Tendsto (fun N => partialSum (bump t) N (t:ℂ)) atTop (𝓝 l) := by
  intro h
  have re := Complex.continuous_re.continuousAt.tendsto.comp h
  have e : Tendsto (fun N => ∑ i ∈ range N, (1/((i:ℝ)+2))) atTop (𝓝 l.re) := by
    simpa only [partialSum,Function.comp_def,Complex.re_sum,bump_boundary,Complex.ofReal_re] using re
  have hn : ¬Summable (fun i : ℕ => 1/((i:ℝ)+2)) := by
    intro hs
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff 2).1
    simpa only [Nat.cast_add,Nat.cast_ofNat] using hs
  exact not_tendsto_nhds_of_tendsto_atTop
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i : ℕ => by positivity : ∀ i : ℕ, 0≤1/((i:ℝ)+2))).mp hn) _ e

theorem bump_above {t r : ℝ} (h : t<r) :
    OrdinaryOn (bump t) r ∧ UniformOn (bump t) r ∧ AbsoluteOn (bump t) r := by
  have maj : Summable (fun i : ℕ => ((i:ℝ)+2)^(t-1-r)) := by
    have s := (Real.summable_nat_rpow.mpr (by linarith : t-1-r < -1))
    simpa only [Nat.cast_add,Nat.cast_ofNat] using (summable_nat_add_iff 2).2 s
  have bound (i : ℕ) (s : ℂ) (hs : s∈halfPlane r) : ‖term (bump t) i s‖ ≤ ((i:ℝ)+2)^(t-1-r) := by
    rw [norm_bump]; change r<s.re at hs
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α:=ℝ) i]) (by linarith)
  have uni := tendstoUniformlyOn_tsum_nat maj bound
  exact ⟨fun s hs => ⟨_,uni.tendsto_at hs⟩,⟨_,uni⟩,fun s hs => .of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun i => bound i s hs) maj⟩

lemma partial_add (a b : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    partialSum (a+b) N s = partialSum a N s + partialSum b N s := by
  simp [partialSum,term,add_mul,sum_add_distrib]

lemma partial_add_fun (a b : ℕ → ℂ) : partialSum (a+b) = partialSum a + partialSum b := by
  funext N s;exact partial_add a b N s

lemma ordinary_add {a b : ℕ → ℂ} {r : ℝ} (ha : OrdinaryOn a r) (hb : OrdinaryOn b r) :
    OrdinaryOn (a+b) r := by
  intro s hs;obtain ⟨x,hx⟩ := ha s hs;obtain ⟨y,hy⟩ := hb s hs
  exact ⟨_,by simpa only [partial_add] using hx.add hy⟩

lemma uniform_add {a b : ℕ → ℂ} {r : ℝ} (ha : UniformOn a r) (hb : UniformOn b r) :
    UniformOn (a+b) r := by
  obtain ⟨x,hx⟩ := ha; obtain ⟨y,hy⟩ := hb
  exact ⟨_,by simpa only [partial_add_fun] using hx.add hy⟩

lemma uniform_cancel {a b : ℕ → ℂ} {r : ℝ} (hab : UniformOn (a+b) r) (hb : UniformOn b r) :
    UniformOn a r := by
  obtain ⟨x,hx⟩ := hab; obtain ⟨y,hy⟩ := hb
  exact ⟨_,by simpa only [partial_add_fun,add_sub_cancel_right] using hx.sub hy⟩

lemma abs_add {a b : ℕ → ℂ} {r : ℝ} (ha : AbsoluteOn a r) (hb : AbsoluteOn b r) :
    AbsoluteOn (a+b) r := by
  intro s hs
  apply Summable.of_nonneg_of_le (fun i => norm_nonneg _) _ ((ha s hs).add (hb s hs))
  intro i; simpa [term,add_mul] using norm_add_le (term a i s) (term b i s)

lemma abs_cancel {a b : ℕ → ℂ} {r : ℝ} (hab : AbsoluteOn (a+b) r) (hb : AbsoluteOn b r) :
    AbsoluteOn a r := by
  intro s hs
  apply Summable.of_nonneg_of_le (fun i => norm_nonneg _) _ ((hab s hs).add (hb s hs))
  intro i
  have id : term a i s=term (a+b) i s - term b i s := by simp [term,add_mul]
  rw [id];exact norm_sub_le _ _
end
end OMA.S_mo_281703
end

section
namespace OMA.S_mo_281703
noncomputable section
open Filter Complex Topology Finset

lemma uniform_ordinary {a : ℕ → ℂ} {r : ℝ} (h : UniformOn a r) : OrdinaryOn a r := by
  obtain ⟨L,hL⟩ := h
  exact fun s hs => ⟨_,hL.tendsto_at hs⟩

lemma abs_ordinary {a : ℕ → ℂ} {r : ℝ} (h : AbsoluteOn a r) : OrdinaryOn a r := by
  intro s hs;exact ⟨_,(h s hs).of_norm.hasSum.tendsto_sum_nat⟩

/-- The sum with a shifted zeta series first loses pointwise convergence at t.
    The uniform and absolute thresholds can both be kept fixed. -/
theorem move_ordinary {a : ℕ → ℂ} {c u v t : ℝ} (bounds : Abscissae a c u v) (ct : c<t)
    (tu : t≤u) (uv : u≤v) : Abscissae (a+bump t) t u v := by
  obtain ⟨hc,hu,hv⟩ := bounds
  have fail (r : ℝ) (hr : r<t) : ¬OrdinaryOn (a+bump t) r := by
    intro h
    obtain ⟨l,hl⟩ := h (t:ℂ) (by simpa [halfPlane] using hr)
    obtain ⟨l',hl'⟩ := hc.1 ((c+t)/2) (by linarith) (t:ℂ)
      (by simp only [halfPlane,Set.mem_setOf_eq,Complex.ofReal_re];linarith)
    apply bump_diverges t (l-l')
    simpa only [partial_add,add_sub_cancel_left] using hl.sub hl'
  refine ⟨⟨fun r hr => ordinary_add (hc.1 _ (ct.trans hr)) (bump_above hr).1,fail⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro r hr;exact uniform_add (hu.1 _ hr) (bump_above (tu.trans_lt hr)).2.1
  · intro r hr h
    by_cases high : t=u
    · exact fail _ (hr.trans_eq high.symm) (uniform_ordinary h)
    · let q := (max r t+u)/2
      have hq : max r t < q ∧ q<u := by
        have v := max_lt hr (lt_of_le_of_ne tu high)
        dsimp [q];constructor <;> linarith
      obtain ⟨L,hL⟩ := h
      have hq' : UniformOn (a+bump t) q :=
        ⟨L,hL.mono (fun s (hs : q<s.re) => show r<s.re from ((le_max_left r t).trans_lt hq.1).trans hs)⟩
      exact hu.2 _ hq.2 (uniform_cancel hq' (bump_above ((le_max_right r t).trans_lt hq.1)).2.1)
  · intro r hr; exact abs_add (hv.1 _ hr) (bump_above ((tu.trans uv).trans_lt hr)).2.2
  · intro r hr h
    by_cases high : t=v
    · exact fail _ (hr.trans_eq high.symm) (abs_ordinary h)
    · let q := (max r t+v)/2
      have hq : max r t < q ∧ q<v := by
        have S := max_lt hr (lt_of_le_of_ne (tu.trans uv) high)
        dsimp [q];constructor <;> linarith
      have hq' : AbsoluteOn (a+bump t) q := fun s (hs : q<s.re) =>
        h s (show r<s.re from ((le_max_left r t).trans_lt hq.1).trans hs)
      exact hv.2 _ hq.2 (abs_cancel hq' (bump_above ((le_max_right r t).trans_lt hq.1)).2.2)

theorem full_interval {g : ℝ} (hg : 0≤g) (hG : g≤1) : ∃ a : ℕ → ℂ, Abscissae a (1-g) 1 1 := by
  by_cases h : g=1
  · exact ⟨baseCoeff,by simpa [h] using base_abscissae⟩
  · exact ⟨_,move_ordinary base_abscissae (show 0<1-g by linarith [lt_of_le_of_ne hG h]) (by linarith) le_rfl⟩

theorem shrink_gap {a : ℕ → ℂ} {c u v g : ℝ}
    (h : Abscissae a c u v) (uv : u≤v) (hg : 0≤g) (hG : g≤u-c) :
    ∃ b : ℕ → ℂ, Abscissae b (u-g) u v := by
  by_cases eq : u-g=c
  · exact ⟨a,eq.symm ▸ h⟩
  exact ⟨_,move_ordinary h (by linarith [lt_of_le_of_ne (show c≤u-g by linarith) (Ne.symm eq)]) (by linarith) uv⟩
end
end OMA.S_mo_281703
end

section
namespace OMA.S_mo_281703
noncomputable section
open Filter Complex Topology Finset

theorem ordered {a : ℕ → ℂ} {c u v : ℝ} (h : Abscissae a c u v) : c≤u ∧ u≤v := by
  obtain ⟨hc,hu,hv⟩ := h
  constructor
  · by_contra! bad
    exact hc.2 ((c+u)/2) (by linarith) (uniform_ordinary (hu.1 _ (by linarith)))
  · by_contra! bad
    let q := (u+v)/2
    have vq : v<q := by dsimp [q];linarith
    have qu : q<u := by dsimp [q];linarith
    have hq := hv.1 _ (show v<(v+q)/2 by linarith) (q:ℂ)
      (by simp only [halfPlane,Set.mem_setOf_eq,Complex.ofReal_re];linarith)
    exact hu.2 q qu ⟨_,(uniform_of_abs a q hq).mono
      (fun (s : ℂ) (hs : q < s.re) => show q ≤ s.re from hs.le)⟩

lemma one_width {a : ℕ → ℂ} {q : ℝ} {l : ℂ}
    (conv : Tendsto (fun n => partialSum a n (q:ℂ)) atTop (𝓝 l)) : AbsoluteOn a (q+1) := by
  intro s (hs : q+1<s.re)
  have ev := (tendsto_order.mp (vanishes conv).norm).2 1 (by norm_num)
  have summable : Summable (fun i : ℕ => ((i:ℝ)+2)^(q-s.re)) := by
    have summable' := Real.summable_nat_rpow.mpr (show q-s.re < -1 by linarith)
    simpa only [Nat.cast_add,Nat.cast_ofNat] using (summable_nat_add_iff 2).2 summable'
  apply Summable.of_norm_bounded_eventually summable
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ev] with i hi
  have xpos : (0:ℝ) < (i:ℝ)+2 := by positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  calc ‖term a i s‖ = ‖term a i (q:ℂ)‖ * ((i:ℝ)+2)^(q-s.re) := by
         rw [norm_term,norm_term,Complex.ofReal_re,mul_assoc,←Real.rpow_add xpos];congr 2;ring
       _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg xpos.le _) hi.le

theorem width_le_one {a : ℕ → ℂ} {c u v : ℝ} (h : Abscissae a c u v) : v-c≤1 := by
  by_contra! bad
  let q := (v-1+c)/2
  have cq : c<q := by dsimp [q];linarith
  have qv : q+1<v := by dsimp [q];linarith
  obtain ⟨l,hl⟩ := h.1.1 _ (show c<(c+q)/2 by linarith) (q:ℂ)
      (by simp only [halfPlane,Set.mem_setOf_eq,Complex.ofReal_re];linarith)
  exact h.2.2.2 _ qv (one_width hl)

/-- Every possible ordinary-to-uniform gap occurs with no absolute-to-uniform gap.
For any second gap already realized, its accompanying first gap may be shortened
arbitrarily. The abscissae here are the actual infima of convergence half-planes. -/
theorem result :
    (∀ (a : ℕ → ℂ) (c u v : ℝ), Abscissae a c u v →
      c = sInf {r | OrdinaryOn a r} ∧ u = sInf {r | UniformOn a r} ∧
      v = sInf {r | AbsoluteOn a r} ∧ c≤u ∧ u≤v ∧ v-c≤1) ∧
    (∀ g : ℝ, (0≤g ∧ g≤1) ↔ ∃ a : ℕ → ℂ, Abscissae a (1-g) 1 1) ∧
    (∀ (a : ℕ → ℂ) (c u v g : ℝ), Abscissae a c u v → 0≤g → g≤u-c →
      ∃ b : ℕ → ℂ, Abscissae b (u-g) u v) := by
  refine ⟨fun a c u v h => ⟨(cut_sInf h.1).symm,(cut_sInf h.2.1).symm,(cut_sInf h.2.2).symm,
    (ordered h).1,(ordered h).2,width_le_one h⟩,?_,?_⟩
  · intro g;constructor
    · rintro ⟨lo,hi⟩;exact full_interval lo hi
    · rintro ⟨a,h⟩
      have ord := (ordered h).1; have width := width_le_one h
      constructor <;> linarith
  · intro a c u v g h hg hG;exact shrink_gap h (ordered h).2 hg hG
end
end OMA.S_mo_281703
end

section
namespace OMA.S_mo_281703
noncomputable section
open Filter Complex Topology Finset

/-- Removing the first coefficient adds a constant, for every complex argument. -/
theorem initialTerm (a : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    standardSum a (N+1) s = a 0 + partialSum (fun i => a (i+1)) N s := by
  unfold standardSum partialSum term
  rw [sum_range_succ']
  simp [weight,add_assoc,add_comm,add_left_comm,show (1:ℝ)+1=2 by norm_num]

lemma ordinary_full (a : ℕ → ℂ) (r : ℝ) :
    OrdinaryOn (fun i => a (i+1)) r ↔ ∀ s ∈ halfPlane r, ∃ l : ℂ,
      Tendsto (fun n => standardSum a n s) atTop (𝓝 l) := by
  constructor
  · intro h s hs;obtain ⟨l,hl⟩ := h s hs
    refine ⟨a 0+l,(tendsto_add_atTop_iff_nat 1).mp ?_⟩
    simpa only [initialTerm] using tendsto_const_nhds.add hl
  · intro h s hs;obtain ⟨l,hl⟩ := h s hs
    have ht := ((tendsto_add_atTop_iff_nat 1).mpr hl).sub (tendsto_const_nhds (x:=a 0))
    exact ⟨_,by simpa only [initialTerm,add_sub_cancel_left] using ht⟩

lemma standard_tail_uniform (a : ℕ → ℂ) (r : ℝ) :
    UniformOn (fun i => a (i+1)) r ↔ ∃ L : ℂ → ℂ, TendstoUniformlyOn
      (fun n s => standardSum a (n+1) s) L atTop (halfPlane r) := by
  constructor
  · rintro ⟨L,h⟩
    have c : TendstoUniformlyOn (fun _ : ℕ => fun _ : ℂ => a 0) (fun _ => a 0) atTop (halfPlane r) := tendsto_const_nhds.tendstoUniformlyOn_const _
    refine ⟨fun s => a 0+L s,?_⟩
    simpa only [initialTerm,Pi.add_def] using c.add h
  · rintro ⟨L,h⟩
    have c : TendstoUniformlyOn (fun _ : ℕ => fun _ : ℂ => a 0) (fun _ => a 0) atTop (halfPlane r) := tendsto_const_nhds.tendstoUniformlyOn_const _
    refine ⟨fun s => L s-a 0,?_⟩
    simpa only [initialTerm,Pi.sub_def,add_sub_cancel_left] using h.sub c

lemma absolute_full (a : ℕ → ℂ) (r : ℝ) :
    AbsoluteOn (fun i => a (i+1)) r ↔ ∀ s ∈ halfPlane r,
      Summable (fun i : ℕ => ‖a i * weight ((i:ℝ)+1) s‖) := by
  constructor <;> intro h s hs
  · apply (summable_nat_add_iff 1).mp
    simpa [term,add_assoc,show (1:ℝ)+1=2 by norm_num] using h s hs
  · have z := (summable_nat_add_iff 1).mpr (h s hs)
    simpa [term,add_assoc,show (1:ℝ)+1=2 by norm_num] using z

end
end OMA.S_mo_281703
end

section
namespace OMA.S_mo_281703
noncomputable section
open Filter Complex Topology Finset

lemma uniform_full (a : ℕ → ℂ) (r : ℝ) :
    UniformOn (fun i => a (i+1)) r ↔ UniformHalf a r := by
  rw [standard_tail_uniform]
  unfold UniformHalf
  apply exists_congr;intro L
  rw [Metric.tendstoUniformlyOn_iff,Metric.tendstoUniformlyOn_iff]
  apply forall_congr';intro ε
  apply forall_congr';intro hε
  rw [eventually_atTop,eventually_atTop]
  constructor
  · rintro ⟨N,hN⟩;refine ⟨N+1,?_⟩
    intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    exact hN k (by omega)
  · rintro ⟨N,hN⟩;exact ⟨N,fun n hn => hN (n+1) (by omega)⟩

lemma std_iff (a : ℕ → ℂ) (c u v : ℝ) : Abscissae (fun i => a (i+1)) c u v ↔ FiniteAbscissae a c u v := by
  have e : OrdinaryOn (fun i => a (i+1)) = PointwiseHalf a := funext fun r => propext (ordinary_full a r)
  have f : UniformOn (fun i => a (i+1)) = UniformHalf a := funext fun r => propext (uniform_full a r)
  have g : AbsoluteOn (fun i => a (i+1)) = AbsoluteHalf a := funext fun r => propext (absolute_full a r)
  simp only [Abscissae,FiniteAbscissae,e,f,g]

def prependZero (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | i+1 => a i

lemma realizeStandard {a : ℕ → ℂ} {c u v : ℝ} (h : Abscissae a c u v) :
    FiniteAbscissae (prependZero a) c u v := by
  apply (std_iff (prependZero a) c u v).mp
  exact h

theorem complete :
    (∀ (a : ℕ → ℂ) (c u v : ℝ), FiniteAbscissae a c u v →
      c = sInf {r | PointwiseHalf a r} ∧ u = sInf {r | UniformHalf a r} ∧
      v = sInf {r | AbsoluteHalf a r} ∧ c ≤ u ∧ u ≤ v ∧ v-c ≤ 1) ∧
    (∀ g : ℝ, (0 ≤ g ∧ g ≤ 1) ↔ ∃ a : ℕ → ℂ, FiniteAbscissae a (1-g) 1 1) ∧
    (∀ (a : ℕ → ℂ) (c u v g : ℝ), FiniteAbscissae a c u v → 0 ≤ g → g ≤ u-c →
      ∃ b : ℕ → ℂ, FiniteAbscissae b (u-g) u v) := by
  constructor
  · intro a c u v h
    obtain ⟨_,_,_,hc,hu,hw⟩ := result.1 _ _ _ _ ((std_iff _ _ _ _).mpr h)
    exact ⟨(cut_sInf h.1).symm,(cut_sInf h.2.1).symm,(cut_sInf h.2.2).symm,hc,hu,hw⟩
  constructor
  · intro g;constructor
    · intro h;obtain ⟨a,ha⟩ := (result.2.1 g).mp h
      exact ⟨prependZero a,realizeStandard ha⟩
    · rintro ⟨a,ha⟩
      exact (result.2.1 g).mpr ⟨_,(std_iff _ _ _ _).mpr ha⟩
  · intro a c u v g h hg hG
    obtain ⟨b,hb⟩ := result.2.2 _ _ _ _ _ ((std_iff _ _ _ _).mpr h) hg hG
    exact ⟨prependZero b,realizeStandard hb⟩
end
end OMA.S_mo_281703
end

theorem OMA.solution : type_of% @OMA.S_mo_281703.main := OMA.S_mo_281703.complete
