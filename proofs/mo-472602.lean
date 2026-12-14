import OMAStatements.S_mo_472602

noncomputable section
namespace OMA.S_mo_472602

section
open MeasureTheory Filter Set Real
open scoped Topology NNReal

theorem void_integrable (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (v : ℕ) :
    Integrable (fun r : ℝ≥0 => Real.exp (-(v:ℝ)*r)) μ := by
  apply (integrable_const (μ:=μ) (1:ℝ)).mono' (by fun_prop)
  filter_upwards with r
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.mpr; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg v)) r.coe_nonneg

theorem lower_tail (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (v : ℕ) (q : ℝ) :
    μ.real {r | (r:ℝ) ≤ q} * Real.exp (-(v:ℝ)*q) ≤ voidMass μ v := by
  let s : Set ℝ≥0 := {r | (r:ℝ) ≤ q}
  have hs : MeasurableSet s := measurableSet_le (by fun_prop) measurable_const
  have bd := (integrable_const (μ:=μ) (Real.exp (-(v:ℝ)*q))).indicator hs
  have comp : ∀ r : ℝ≥0, s.indicator (fun _ => Real.exp (-(v:ℝ)*q)) r ≤ Real.exp (-(v:ℝ)*r) := by
    intro r
    by_cases h : r∈s
    · rw [indicator_of_mem h]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left h (neg_nonpos.mpr (Nat.cast_nonneg v))
    · rw [indicator_of_notMem h]; exact (Real.exp_pos _).le
  have hh := integral_mono bd (void_integrable μ v) comp
  simpa [integral_indicator hs,s,smul_eq_mul,voidMass] using hh

theorem tail_null (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (rate q : ℝ) (hq : q<rate)
    (bound : ∀ v : ℕ, voidMass μ v ≤ Real.exp (-(v:ℝ)*rate)) : μ {r | (r:ℝ)≤q}=0 := by
  have h (v : ℕ) : μ.real {r | (r:ℝ)≤q} ≤ Real.exp ((q-rate)*v) := by
    have H := (lower_tail μ v q).trans (bound v)
    rw [show (q-rate)*(v:ℝ) = -(v:ℝ)*rate - (-(v:ℝ)*q) by ring, Real.exp_sub]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr H
  have lim : Tendsto (fun v:ℕ => Real.exp ((q-rate)*v)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (sub_neg.mpr hq))
  have hz := le_of_tendsto_of_tendsto' tendsto_const_nhds lim h
  have zero := le_antisymm hz measureReal_nonneg
  simpa [measureReal_def,ENNReal.toReal_eq_zero_iff,measure_ne_top] using zero

theorem rate_floor (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (rate : ℝ)
    (bound : ∀ v : ℕ, voidMass μ v ≤ Real.exp (-(v:ℝ)*rate)) :
    ∀ᵐ (r:ℝ≥0) ∂μ, rate ≤ (r:ℝ) := by
  have H (q : ℚ) : ∀ᵐ (r:ℝ≥0) ∂μ, (q:ℝ)<rate → ¬(r:ℝ)≤q := by
    by_cases h : (q:ℝ)<rate
    · have hz := tail_null μ rate q h bound
      have ha : ∀ᵐ (r:ℝ≥0) ∂μ, ¬ (r:ℝ)≤q := by simpa [ae_iff] using hz
      exact ha.mono (fun _ hr _ => hr)
    · exact Eventually.of_forall (fun _ hc => False.elim (h hc))
  filter_upwards [ae_all_iff.mpr H] with r hr
  by_contra! lt
  obtain ⟨q,h1,h2⟩ := exists_rat_btwn lt
  exact hr q h2 h1.le
end

section
open ProbabilityTheory MeasureTheory Set Real Filter
open scoped NNReal unitInterval Topology

def keepRate (r : ℝ≥0) (p : I) : ℝ≥0 := r * ⟨p.val,p.property.1⟩

def dropRate (r : ℝ≥0) (p : I) : ℝ≥0 := r * ⟨1-p.val,sub_nonneg.mpr p.property.2⟩

theorem split_counts (r : ℝ≥0) (p : I) (k l : ℕ) :
    (poissonMeasure r).real {k+l} * (binomial (k+l) p).real {k} =
    (poissonMeasure (keepRate r p)).real {k} * (poissonMeasure (dropRate r p)).real {l} := by
  rw [binomial_real_singleton,poissonMeasure_real_singleton,poissonMeasure_real_singleton,
    poissonMeasure_real_singleton,Nat.cast_add_choose ℝ,Nat.add_sub_cancel_left]
  change Real.exp (-(r:ℝ)) * (r:ℝ)^(k+l) / _ * (_ / _ * (p:ℝ)^k * (1-(p:ℝ))^l) =
    Real.exp (-((r:ℝ)*p)) * ((r:ℝ)*p)^k / _ *
      (Real.exp (-((r:ℝ)*(1-p))) * ((r:ℝ)*(1-p))^l / _)
  have eq : Real.exp (-(r:ℝ)) = Real.exp (-((r:ℝ)*p)) * Real.exp (-((r:ℝ)*(1-p))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [eq,pow_add,mul_pow,mul_pow]
  field_simp

theorem thinning_mass (r : ℝ≥0) (p : I) (k : ℕ) :
    HasSum (fun l : ℕ => (poissonMeasure r).real {k+l} * (binomial (k+l) p).real {k})
      ((poissonMeasure (keepRate r p)).real {k}) := by
  simp_rw [split_counts]
  have h := (hasSum_one_poissonMeasure (dropRate r p)).mul_left ((poissonMeasure (keepRate r p)).real {k})
  simpa only [poissonMeasure_real_singleton,mul_one] using h

def keepFraction {r rate : ℝ≥0} (hr : 0 < r) (h : rate ≤ r) : I :=
  ⟨(rate:ℝ)/(r:ℝ),div_nonneg rate.property r.property, (div_le_one (by exact_mod_cast hr)).mpr (by exact_mod_cast h)⟩

theorem keep_target (r rate : ℝ≥0) (hr : 0<r) (h : rate≤r) : keepRate r (keepFraction hr h) = rate := by
  apply NNReal.eq
  change (r:ℝ) * ((rate:ℝ)/(r:ℝ)) = (rate:ℝ)
  field_simp [show (r:ℝ)≠0 by exact_mod_cast hr.ne']
end

section
open ProbabilityTheory MeasureTheory Set Filter
open scoped NNReal

theorem separated_window {E : Type*} [PseudoMetricSpace E] (x : E) (h : ℝ) (s : Finset E)
    (inside : ∀ y ∈ s, dist y x < h/2)
    (sep : ∀ y ∈ s, ∀ z ∈ s, y ≠ z → h ≤ dist y z) : s.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro y hy z hz
  by_contra neq
  have edge := dist_triangle y x z
  rw [dist_comm x z] at edge
  linarith [inside y hy,inside z hz,sep y hy z hz neq]

theorem gap_in_window {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N Y : Ω → ℕ) (hY : Measurable Y)
    (small : ∀ᵐ ω ∂μ, N ω ≤ 1) (thin : ∀ᵐ ω ∂μ, Y ω ≤ N ω)
    (r : ℝ≥0) (hr : 0 < r) :
    (μ.map Y).real {2} = 0 ∧
    |(μ.map Y).real {2} - (poissonMeasure r).real {2}| =
      Real.exp (-(r:ℝ)) * (r:ℝ)^2 / 2 ∧ μ.map Y ≠ poissonMeasure r := by
  have hn : ∀ᵐ ω ∂μ, ω ∉ Y ⁻¹' ({2}:Set ℕ) := by
    filter_upwards [small,thin] with ω ho ht
    change Y ω ≠ 2; omega
  have hz : μ (Y ⁻¹' ({2}:Set ℕ)) = 0 := by
    change μ {ω | Y ω=2}=0
    simpa [ae_iff] using hn
  have hmap : μ.map Y {2}=0 := by rw [Measure.map_apply hY (measurableSet_singleton _),hz]
  have hreal : (μ.map Y).real {2}=0 := by simp [measureReal_def,hmap]
  refine ⟨hreal,?_,?_⟩
  · rw [hreal,zero_sub,abs_neg,abs_of_nonneg measureReal_nonneg,poissonMeasure_real_singleton]
    norm_num
  · intro eq
    rw [eq] at hreal
    exact (poissonMeasure_real_singleton_pos 2 hr).ne' hreal
end

section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped NNReal unitInterval BigOperators Topology

theorem void_order {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℕ) (thin : ∀ᵐ ω ∂P, Y ω ≤ X ω) :
    P.real {ω | X ω=0} ≤ P.real {ω | Y ω=0} := by
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [thin] with ω h
  intro x; change X ω=0 at x; change Y ω=0; omega

theorem mixed_necessary {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (rate : ℝ≥0) (X Y : ℕ → Ω → ℕ)
    (thin : ∀ v, ∀ᵐ ω ∂P, Y v ω ≤ X v ω)
    (mixed : ∀ v, P.real {ω | X v ω=0} = voidMass μ v)
    (out : ∀ v, P.real {ω | Y v ω=0} = (poissonMeasure (v*rate)).real {0}) :
    ∀ᵐ r ∂μ, rate≤r := by
  apply rate_floor μ rate
  intro v
  have h := void_order P (X v) (Y v) (thin v)
  rw [mixed,out,poissonMeasure_real_singleton] at h
  simpa [neg_mul] using h

def fraction (r rate : ℝ≥0) : I :=
  if h : 0 < r ∧ rate ≤ r then keepFraction h.1 h.2 else 0

theorem measurable_fraction (rate : ℝ≥0) : Measurable (fun r => fraction r rate) := by
  apply Measurable.subtype_mk
  have eq : (fun r => (fraction r rate:ℝ)) = fun r : ℝ≥0 =>
      if 0 < r ∧ rate ≤ r then (rate:ℝ)/(r:ℝ) else 0 := by
    funext r; by_cases h : 0 < r ∧ rate ≤ r <;> simp [fraction,h,keepFraction]
  change Measurable (fun r => (fraction r rate:ℝ))
  rw [eq]
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_le measurable_const (by fun_prop))) (by fun_prop) measurable_const

theorem window_rate (r rate v : ℝ≥0) (hr : 0 < rate) (h : rate≤r) :
    keepRate (r*v) (fraction r rate) = rate*v := by
  have rr : 0<r := hr.trans_le h
  have ht := keep_target r rate rr h
  unfold fraction
  rw [dif_pos ⟨rr,h⟩]
  calc
    _ = keepRate r (keepFraction rr h) * v := by
      apply NNReal.eq
      change (r:ℝ) * (v:ℝ) * ((rate:ℝ)/(r:ℝ)) = (r:ℝ) * ((rate:ℝ)/(r:ℝ)) * (v:ℝ)
      ring
    _ = _ := by rw [ht]

theorem exact_joint_law {ι : Type*} (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (s : Finset ι) (rate : ℝ≥0) (hr : 0 < rate) (floor : ∀ᵐ r ∂μ, rate ≤ r)
    (v : ι → ℝ≥0) (k : ι → ℕ) :
    (∫ r, ∏ i ∈ s, ∑' l : ℕ, (poissonMeasure (r*v i)).real {k i+l} *
      (binomial (k i+l) (fraction r rate)).real {k i} ∂μ) =
      ∏ i ∈ s, (poissonMeasure (rate*v i)).real {k i} := by
  have h : (fun r => ∏ i ∈ s, ∑' l : ℕ, (poissonMeasure (r*v i)).real {k i+l} *
      (binomial (k i+l) (fraction r rate)).real {k i}) =ᵐ[μ]
        fun _ => ∏ i ∈ s, (poissonMeasure (rate*v i)).real {k i} := by
    filter_upwards [floor] with r h
    apply Finset.prod_congr rfl
    intro i hi
    rw [(thinning_mass _ _ _).tsum_eq,window_rate r rate (v i) hr h]
  rw [integral_congr_ae h,integral_const]; simp
end

section
open ProbabilityTheory MeasureTheory Set Real Filter
open scoped NNReal Topology unitInterval BigOperators

theorem bernoulli_power_error (n : ℕ) {u : ℝ} (h0 : 0≤u) (h1 : u≤1) :
    |(1-u)^n - Real.exp (-(n:ℝ)*u)| ≤ n*u^2 := by
  have e0 := (Real.exp_pos (-u)).le
  have e1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h0)
  have symm : |(1-u) - Real.exp (-u)| ≤ u^2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x:=-u) (by simpa [abs_of_nonneg h0] using h1)
    rw [abs_sub_comm]
    simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using h
  have b0 : 0≤1-u := by linarith
  have b1 : 1-u≤1 := by linarith
  have maxle : max |1-u| |Real.exp (-u)| ≤ 1 := by simp [abs_of_nonneg b0,abs_of_nonneg e0,b1,e1]
  have H := abs_pow_sub_pow_le (a:=1-u) (b:=Real.exp (-u)) (n:=n)
  rw [show -(n:ℝ)*u = (n:ℝ)*(-u) by ring,Real.exp_nat_mul]
  calc
    _ ≤ _ := H
    _ ≤ (u^2 * n) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right symm (Nat.cast_nonneg _))
      (pow_le_one₀ (le_trans (abs_nonneg _) (le_max_left _ _)) maxle) (by positivity) (by positivity)
    _ = _ := by ring

theorem exp_error {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.exp (-a)-Real.exp (-b)| ≤ |a-b| := by
  wlog h : a ≤ b generalizing a b
  · simpa [abs_sub_comm] using this hb ha (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),abs_of_nonpos (sub_nonpos.mpr h)]
  have base := Real.add_one_le_exp (a-b)
  have heq : Real.exp (-b) = Real.exp (-a) * Real.exp (a-b) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [heq]
  have H := mul_le_mul_of_nonneg_left base (Real.exp_pos (-a)).le
  have J := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)) (sub_nonneg.mpr h)
  nlinarith

theorem cell_error (n : ℕ) (p z : I) {m : ℝ} (hm : 0 ≤ m) :
    |(1-(p:ℝ)*(1-(z:ℝ)))^n - Real.exp (-m*(1-(z:ℝ)))| ≤
      n*(p:ℝ)^2 + |n*(p:ℝ)-m| := by
  let w : ℝ := 1-z
  have w0 : 0≤w := sub_nonneg.mpr z.property.2
  have w1 : w≤1 := sub_le_self _ z.property.1
  have u0 := mul_nonneg p.property.1 w0
  have u1 := mul_le_one₀ p.property.2 w0 w1
  have H := bernoulli_power_error n u0 u1
  have E := exp_error (mul_nonneg (Nat.cast_nonneg n) u0) (mul_nonneg hm w0)
  have K : |(n:ℝ)*((p:ℝ)*w)-m*w| ≤ |n*(p:ℝ)-m| := by
    rw [show (n:ℝ)*((p:ℝ)*w)-m*w=((n:ℝ)*p-m)*w by ring,abs_mul,abs_of_nonneg w0]
    exact mul_le_of_le_one_right (abs_nonneg _) w1
  have J : (n:ℝ)*((p:ℝ)*w)^2 ≤ n*(p:ℝ)^2 := by
    gcongr; exact mul_le_of_le_one_right p.property.1 w1
  change |(1-(p:ℝ)*w)^n-Real.exp (-m*w)| ≤ _
  simp only [neg_mul] at H ⊢
  exact (abs_sub_le _ _ _).trans (add_le_add (H.trans J) (E.trans K))
end

section
open MeasureTheory ProbabilityTheory Real Set Filter Finset
open scoped BigOperators Topology unitInterval NNReal

theorem binomial_pgf (n : ℕ) (p z : I) :
    (∫ k : ℕ, (z:ℝ)^k ∂binomial n p) = (1-(p:ℝ)*(1-z))^n := by
  rw [integral_binomial]
  rw [show 1-(p:ℝ)*(1-z) = (p:ℝ)*z+(1-p) by ring,add_pow]
  have eq : Finset.Iic n = range (n+1) := by ext k; simp
  rw [eq]
  apply sum_congr rfl
  intro k hk; rw [smul_eq_mul,mul_pow]; ring

theorem poisson_pgf (r : ℝ≥0) (z : I) :
    (∫ k : ℕ, (z:ℝ)^k ∂poissonMeasure r) = Real.exp (-(r:ℝ)*(1-z)) := by
  rw [integral_poissonMeasure]
  have h := ((NormedSpace.expSeries_div_hasSum_exp ((r:ℝ)*z)).mul_left (Real.exp (-(r:ℝ)))).tsum_eq
  calc
    _ = ∑' n : ℕ, Real.exp (-(r:ℝ)) * (((r:ℝ)*z)^n / n.factorial) := by
      apply tsum_congr; intro n; rw [smul_eq_mul,mul_pow]; ring
    _ = _ := by rw [h,← Real.exp_eq_exp_ℝ,← Real.exp_add]; congr 1; ring

theorem product_gap {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) :
    |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i-b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    have A : |∏ j ∈ s, a j| ≤ 1 := by
      rw [abs_of_nonneg (prod_nonneg (fun j _ => (ha j).1))]
      exact prod_le_one (fun j _ => (ha j).1) (fun j _ => (ha j).2)
    have B : |b i| ≤ 1 := by rw [abs_of_nonneg (hb i).1]; exact (hb i).2
    rw [show a i * (∏ j ∈ s, a j) - b i * (∏ j ∈ s, b j) =
      (a i-b i) * (∏ j ∈ s, a j) + b i * ((∏ j ∈ s, a j)-(∏ j ∈ s,b j)) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) A)
      ((mul_le_of_le_one_left (abs_nonneg _) B).trans ih)

theorem joint_test_bound {ι : Type*} (s : Finset ι) (n : ι → ℕ) (p : I) (z : ι → I) (r : ι → ℝ≥0) :
    |(∏ i ∈ s, ∫ k : ℕ, ((z i):ℝ)^k ∂binomial (n i) p) -
      (∏ i ∈ s, ∫ k : ℕ, ((z i):ℝ)^k ∂poissonMeasure (r i))| ≤
      ∑ i ∈ s, ((n i:ℝ)*(p:ℝ)^2 + |(n i:ℝ)*p-r i|) := by
  simp_rw [binomial_pgf,poisson_pgf]
  apply (product_gap s _ _ ?_ ?_).trans (sum_le_sum (fun i _ => cell_error (n i) p (z i) (r i).property))
  · intro i
    have h0 : 0 ≤ (p:ℝ)*(1-(z i:ℝ)) := mul_nonneg p.property.1 (sub_nonneg.mpr (z i).property.2)
    have h1 : (p:ℝ)*(1-(z i:ℝ)) ≤ 1 := mul_le_one₀ p.property.2 (sub_nonneg.mpr (z i).property.2)
      (sub_le_self _ (z i).property.1)
    exact ⟨pow_nonneg (sub_nonneg.mpr h1) _,pow_le_one₀ (sub_nonneg.mpr h1) (sub_le_self _ h0)⟩
  · intro i; exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (r i).property) (sub_nonneg.mpr (z i).property.2))⟩
end

section
open Set MeasureTheory ProbabilityTheory Real Filter Finset
open scoped NNReal unitInterval Topology

def conditionalPGF {ι : Type*} (s : Finset ι) (n : ι → ℕ) (p : I) (z : ι → I) : ℝ :=
  ∏ i ∈ s, (1-(p:ℝ)*(1-(z i:ℝ)))^(n i)

def poissonPGF {ι : Type*} (s : Finset ι) (r : ι → ℝ≥0) (z : ι → I) : ℝ :=
  ∏ i ∈ s, Real.exp (-(r i:ℝ)*(1-(z i:ℝ)))

theorem pgf_range {ι : Type*} (s : Finset ι) (n : ι → ℕ) (p : I) (z : ι → I) :
    0 ≤ conditionalPGF s n p z ∧ conditionalPGF s n p z ≤ 1 := by
  have pair (i:ι) : 0 ≤ 1-(p:ℝ)*(1-(z i:ℝ)) ∧ 1-(p:ℝ)*(1-(z i:ℝ)) ≤ 1 := by
    have v := sub_nonneg.mpr (z i).property.2
    exact ⟨sub_nonneg.mpr (mul_le_one₀ p.property.2 v (sub_le_self _ (z i).property.1)),
      sub_le_self _ (mul_nonneg p.property.1 v)⟩
  exact ⟨prod_nonneg (fun i _ => pow_nonneg (pair i).1 _),
    prod_le_one (fun i _ => pow_nonneg (pair i).1 _) (fun i _ => pow_le_one₀ (pair i).1 (pair i).2)⟩

theorem conditional_limit {ι : Type*} (s : Finset ι) (N : ℕ → ι → ℕ) (p : ℕ → I) (z : ι → I)
    (r : ι → ℝ≥0) (hp : Tendsto (fun j => (p j:ℝ)) atTop (𝓝 0))
    (hd : ∀ i ∈ s, Tendsto (fun j => (N j i:ℝ)*(p j:ℝ)) atTop (𝓝 (r i:ℝ))) :
    Tendsto (fun j => conditionalPGF s (N j) (p j) z) atTop (𝓝 (poissonPGF s r z)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun j => ∑ i ∈ s, ((N j i:ℝ)*(p j:ℝ)^2 + |(N j i:ℝ)*(p j:ℝ)-(r i:ℝ)|)) (fun _ => norm_nonneg _) ?_ ?_
  · intro j
    have H := joint_test_bound s (N j) (p j) z r
    simpa only [Real.norm_eq_abs,conditionalPGF,poissonPGF,binomial_pgf,poisson_pgf] using H
  · have hh (i : ι) (hi : i ∈ s) : Tendsto (fun j => (N j i:ℝ)*(p j:ℝ)^2 + |(N j i:ℝ)*(p j:ℝ)-(r i:ℝ)|) atTop (𝓝 0) := by
      have h := hd i hi
      simpa only [pow_two,← mul_assoc,mul_zero,sub_self,abs_zero,add_zero] using (h.mul hp).add ((h.sub (tendsto_const_nhds (x:=(r i:ℝ)))).abs)
    simpa using tendsto_finsetSum s hh

theorem window_limit {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ι) (N : ℕ → Ω → ι → ℕ) (p : ℕ → I) (z : ι → I) (r : ι → ℝ≥0)
    (hN : ∀ j i, Measurable (fun ω => N j ω i)) (hp : Tendsto (fun j => (p j:ℝ)) atTop (𝓝 0))
    (hd : ∀ᵐ ω ∂μ, ∀ i ∈ s, Tendsto (fun j => (N j ω i:ℝ)*(p j:ℝ)) atTop (𝓝 (r i:ℝ))) :
    Tendsto (fun j => ∫ ω, conditionalPGF s (N j ω) (p j) z ∂μ) atTop (𝓝 (poissonPGF s r z)) := by
  have ht : ∀ᵐ ω ∂μ, Tendsto (fun j => conditionalPGF s (N j ω) (p j) z) atTop (𝓝 (poissonPGF s r z)) :=
    hd.mono fun ω h => conditional_limit s (fun j i => N j ω i) p z r hp h
  have hm (j : ℕ) : AEStronglyMeasurable (fun ω => conditionalPGF s (N j ω) (p j) z) μ := by
    unfold conditionalPGF
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_prod
    intro i hi
    exact (Measurable.of_discrete (f:=fun k:ℕ => (1-(p j:ℝ)*(1-(z i:ℝ)))^k)).comp (hN j i)
  have bd (j : ℕ) : ∀ᵐ ω ∂μ, ‖conditionalPGF s (N j ω) (p j) z‖ ≤ (1:ℝ) := by
    apply Eventually.of_forall; intro ω
    have h := pgf_range s (N j ω) (p j) z
    simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  simpa using tendsto_integral_of_dominated_convergence (fun _ : Ω => (1:ℝ)) hm (integrable_const _) bd ht
end

section
open MeasureTheory ProbabilityTheory Set Filter Finset Real
open scoped ProbabilityTheory Topology

theorem sum_variance_bound {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Finset ι) (X : ι → Ω → ℝ) (nearby : ι → Finset ι) (D : ℕ) (K : ℝ)
    (hK : 0≤K) (hD : ∀ i ∈ s, (nearby i).card ≤ D) (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (far : ∀ i ∈ s, ∀ j ∈ s, j ∉ nearby i → covariance (X i) (X j) μ=0)
    (bound : ∀ i ∈ s, ∀ j ∈ s, covariance (X i) (X j) μ ≤ K) :
    variance (fun ω => ∑ i ∈ s, X i ω) μ ≤ s.card * (D*K) := by
  classical
  have mem := memLp_finsetSum s hX
  rw [← covariance_self mem.aemeasurable,covariance_fun_sum_fun_sum' hX hX]
  calc
    _ ≤ ∑ _i ∈ s, ((D:ℝ)*K) := by
      apply sum_le_sum
      intro i hi
      calc
        _ ≤ ∑ j ∈ s, (if j ∈ nearby i then K else 0) := by
          apply sum_le_sum
          intro j hj
          split_ifs with h
          · exact bound i hi j hj
          · exact (far i hi j hj h).le
        _ = ((s.filter (· ∈ nearby i)).card : ℝ) * K := by rw [← Finset.sum_filter]; simp
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hK
          exact_mod_cast (Finset.card_le_card (show s.filter (· ∈ nearby i) ⊆ nearby i from
            fun j hj => (Finset.mem_filter.mp hj).2)).trans (hD i hi)
    _ = _ := by simp

theorem mean_abs_deviation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : MemLp X 2 μ) :
    (∫ ω, |X ω - ∫ t, X t ∂μ| ∂μ) ≤ Real.sqrt (variance X μ) := by
  let m := ∫ t, X t ∂μ
  let d := fun ω => |X ω-m|
  have h : MemLp d 2 μ := by simpa [d,Real.norm_eq_abs] using (hX.sub (memLp_const m)).norm
  have nonneg := variance_nonneg d μ
  rw [variance_eq_sub h] at nonneg
  have eq : (∫ ω, (d ω)^2 ∂μ) = variance X μ := by
    rw [variance_eq_integral hX.aemeasurable]
    simp [d,m]
  change 0 ≤ (∫ ω, (d ω)^2 ∂μ) - (∫ ω, d ω ∂μ)^2 at nonneg
  rw [eq] at nonneg
  exact (Real.le_sqrt (by exact integral_nonneg (fun _ => abs_nonneg _)) (variance_nonneg X μ)).mpr
    (by change (∫ ω, d ω ∂μ)^2 ≤ _; linarith)
end

section
open MeasureTheory ProbabilityTheory Filter Real Finset
open scoped unitInterval Topology NNReal ProbabilityTheory

theorem average_gap {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ι) (N : Ω → ι → ℕ) (p : I) (z : ι → I) (r : ι → ℝ≥0)
    (hm : ∀ i, Measurable (fun ω => N ω i)) (hN : ∀ i ∈ s, MemLp (fun ω => (N ω i : ℝ)) 2 μ) :
    |(∫ ω, conditionalPGF s (N ω) p z ∂μ) - poissonPGF s r z| ≤
      ∑ i ∈ s, ((∫ ω, (N ω i:ℝ) ∂μ)*(p:ℝ)^2 +
        (p:ℝ)*Real.sqrt (variance (fun ω => (N ω i:ℝ)) μ) +
        |(∫ ω, (N ω i:ℝ) ∂μ)*(p:ℝ)-(r i:ℝ)|) := by
  let m := fun i => ∫ ω, (N ω i:ℝ) ∂μ
  let U := fun (i : ι) (ω : Ω) => (N ω i:ℝ)*(p:ℝ)^2 +
    (p:ℝ)*|(N ω i:ℝ)-m i|+|m i*(p:ℝ)-(r i:ℝ)|
  have hI (i : ι) (hi : i ∈ s) := (hN i hi).integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hA (i : ι) (hi : i ∈ s) : Integrable (fun ω => |(N ω i:ℝ)-m i|) μ :=
    ((hI i hi).sub (integrable_const (m i))).abs
  have hU (i : ι) (hi : i ∈ s) : Integrable (U i) μ :=
    (((hI i hi).mul_const _).add ((hA i hi).const_mul _)).add (integrable_const _)
  have hF : Integrable (fun ω => conditionalPGF s (N ω) p z) μ := by
    apply Integrable.of_bound (C:=1)
    · apply Measurable.aestronglyMeasurable
      apply Finset.measurable_prod
      intro i hi
      exact (Measurable.of_discrete (f:=fun k:ℕ => (1-(p:ℝ)*(1-(z i:ℝ)))^k)).comp (hm i)
    · apply Eventually.of_forall; intro ω
      have h := pgf_range s (N ω) p z
      simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  have pw (ω:Ω) : |conditionalPGF s (N ω) p z - poissonPGF s r z| ≤ ∑ i ∈ s, U i ω := by
    have h := joint_test_bound s (N ω) p z r
    simp_rw [binomial_pgf,poisson_pgf] at h
    apply h.trans (sum_le_sum ?_)
    intro i hi
    have t := abs_add_le (((N ω i:ℝ)-m i)*(p:ℝ)) (m i*(p:ℝ)-(r i:ℝ))
    rw [abs_mul,abs_of_nonneg p.property.1] at t
    rw [show ((N ω i:ℝ)-m i)*(p:ℝ)+(m i*(p:ℝ)-(r i:ℝ))=(N ω i:ℝ)*(p:ℝ)-(r i:ℝ) by ring] at t
    change _ ≤ (N ω i:ℝ)*(p:ℝ)^2 + (p:ℝ)*|(N ω i:ℝ)-m i| + |m i*(p:ℝ)-(r i:ℝ)|
    linarith [show |(N ω i:ℝ)-m i| * (p:ℝ) = (p:ℝ)*|(N ω i:ℝ)-m i| by ring]
  calc
    _ = |∫ ω, conditionalPGF s (N ω) p z - poissonPGF s r z ∂μ| := by
      rw [integral_sub hF (integrable_const _)]; simp
    _ ≤ ∫ ω, |conditionalPGF s (N ω) p z - poissonPGF s r z| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, ∑ i ∈ s, U i ω ∂μ := integral_mono (hF.sub (integrable_const _)).abs (integrable_finsetSum s hU) pw
    _ = ∑ i ∈ s, ∫ ω, U i ω ∂μ := integral_finsetSum s hU
    _ ≤ _ := by
      apply sum_le_sum; intro i hi
      unfold U
      have f1 : Integrable (fun ω => (N ω i:ℝ)*(p:ℝ)^2) μ := (hI i hi).mul_const _
      have f2 : Integrable (fun ω => (p:ℝ)*|(N ω i:ℝ)-m i|) μ := (hA i hi).const_mul _
      have f12 : Integrable (fun ω => (N ω i:ℝ)*(p:ℝ)^2 + (p:ℝ)*|(N ω i:ℝ)-m i|) μ := f1.add f2
      rw [integral_add f12 (integrable_const (|m i*(p:ℝ)-(r i:ℝ)|)),integral_add f1 f2,
        integral_mul_const,integral_const_mul]
      simp only [integral_const,probReal_univ,one_smul]
      exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left
        (mean_abs_deviation μ _ (hN i hi)) p.property.1) _) _
end

section
open MeasureTheory ProbabilityTheory Filter Real Finset
open scoped unitInterval Topology NNReal

theorem joint_binomial {ι : Type*} [Fintype ι] (N : ι → ℕ) (p : I) (z : ι → I) :
    jointTest (fun i => binomial (N i) p) z = conditionalPGF univ N p z := by
  unfold jointTest conditionalPGF
  rw [integral_fintype_prod_eq_prod (fun i (k:ℕ) => (z i:ℝ)^k)]
  simp_rw [binomial_pgf]

theorem joint_poisson {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) (z : ι → I) :
    jointTest (fun i => poissonMeasure (r i)) z = poissonPGF univ r z := by
  unfold jointTest poissonPGF
  rw [integral_fintype_prod_eq_prod (fun i (k:ℕ) => (z i:ℝ)^k)]
  simp_rw [poisson_pgf]
end

section
open MeasureTheory ProbabilityTheory Filter Real Finset
open scoped unitInterval Topology NNReal ProbabilityTheory

theorem finite_range_limit {Ω ι α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ι) (cells : ℕ → ι → Finset α) (X : α → Ω → ℕ)
    (p : ℕ → I) (z : ι → I) (v : ι → ℝ≥0) (κ : ℝ≥0)
    (nearby : α → Finset α) (D : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hm : ∀ a, Measurable (X a)) (hX : ∀ a, MemLp (fun ω => (X a ω:ℝ)) 2 μ)
    (same_mean : ∀ a, (∫ ω, (X a ω:ℝ) ∂μ) = κ)
    (degree : ∀ a, (nearby a).card ≤ D)
    (far : ∀ a b, b ∉ nearby a → IndepFun (fun ω => (X a ω:ℝ)) (fun ω => (X b ω:ℝ)) μ)
    (bound : ∀ a b, covariance (fun ω => (X a ω:ℝ)) (fun ω => (X b ω:ℝ)) μ ≤ K)
    (rare : Tendsto (fun j => (p j:ℝ)) atTop (𝓝 0))
    (volume : ∀ i ∈ s, Tendsto (fun j => ((cells j i).card:ℝ)*(p j:ℝ)) atTop (𝓝 (v i:ℝ))) :
    Tendsto (fun j => ∫ ω, conditionalPGF s (fun i => ∑ a ∈ cells j i, X a ω) (p j) z ∂μ)
      atTop (𝓝 (poissonPGF s (fun i => κ*v i) z)) := by
  let N := fun (j:ℕ) (ω:Ω) (i:ι) => ∑ a ∈ cells j i, X a ω
  have hn (j:ℕ) (i:ι) : (fun ω => (N j ω i:ℝ)) = (fun ω => ∑ a ∈ cells j i, (X a ω:ℝ)) := by
    funext ω; simp [N]
  have L (j:ℕ) (i:ι) : MemLp (fun ω => (N j ω i:ℝ)) 2 μ := by
    rw [hn]; exact memLp_finsetSum _ (fun a _ => hX a)
  have mn (j:ℕ) (i:ι) : (∫ ω, (N j ω i:ℝ) ∂μ) = (cells j i).card*(κ:ℝ) := by
    rw [show (∫ ω, (N j ω i:ℝ) ∂μ) = ∫ ω, ∑ a ∈ cells j i, (X a ω:ℝ) ∂μ by rw [← hn],
      integral_finsetSum _ (fun a _ => (hX a).integrable (by norm_num))]
    simp [same_mean]
  have vr (j:ℕ) (i:ι) : variance (fun ω => (N j ω i:ℝ)) μ ≤ (cells j i).card*((D:ℝ)*K) := by
    rw [hn]
    exact sum_variance_bound μ _ _ nearby D K hK (fun a _ => degree a) (fun a _ => hX a)
      (fun a _ b _ h => (far a b h).covariance_eq_zero (hX a) (hX b)) (fun a _ b _ => bound a b)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let B := fun (j:ℕ) (i:ι) =>
    (((cells j i).card:ℝ)*(p j:ℝ))*(p j:ℝ)*(κ:ℝ) +
    Real.sqrt ((((cells j i).card:ℝ)*(p j:ℝ))*(p j:ℝ)*((D:ℝ)*K)) +
    |(κ:ℝ)*(((cells j i).card:ℝ)*(p j:ℝ))-(κ:ℝ)*(v i:ℝ)|
  apply squeeze_zero (g:=fun j => ∑ i ∈ s, B j i) (fun _ => norm_nonneg _) _ _
  · intro j
    rw [Real.norm_eq_abs]
    have h := average_gap μ s (N j) (p j) z (fun i => κ*v i)
      (fun i => Finset.measurable_sum _ fun a _ => hm a) (fun i _ => L j i)
    apply h.trans (sum_le_sum ?_)
    intro i hi
    rw [mn]; simp only [NNReal.coe_mul]; unfold B
    have hp := (p j).property.1
    have b := Real.sqrt_le_sqrt (vr j i)
    have x : (p j:ℝ)*Real.sqrt (variance (fun ω => (N j ω i:ℝ)) μ) ≤
        Real.sqrt ((((cells j i).card:ℝ)*(p j:ℝ))*(p j:ℝ)*((D:ℝ)*K)) := by
      calc
        _ ≤ (p j:ℝ)*Real.sqrt ((cells j i).card*((D:ℝ)*K)) := mul_le_mul_of_nonneg_left b hp
        _ = _ := by
          rw [show ((cells j i).card:ℝ)*(p j:ℝ)*(p j:ℝ)*((D:ℝ)*K) = (p j:ℝ)^2*((cells j i).card*((D:ℝ)*K)) by ring,
            Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp]
    rw [show ((cells j i).card:ℝ)*(κ:ℝ)*(p j:ℝ)=(κ:ℝ)*((cells j i).card*(p j:ℝ)) by ring]
    linarith [show ((cells j i).card:ℝ)*(κ:ℝ)*(p j:ℝ)^2=((cells j i).card*(p j:ℝ))*(p j:ℝ)*(κ:ℝ) by ring]
  · have each (i:ι) (hi:i∈s) : Tendsto (fun j => B j i) atTop (𝓝 0) := by
      have t := (volume i hi).mul rare
      have s1 := t.mul_const (κ:ℝ)
      have s2 := (t.mul_const ((D:ℝ)*K)).sqrt
      have s3 := (((volume i hi).const_mul (κ:ℝ)).sub (tendsto_const_nhds (x:=(κ:ℝ)*(v i:ℝ)))).abs
      simpa only [B,mul_zero,zero_mul,Real.sqrt_zero,sub_self,abs_zero,add_zero] using (s1.add s2).add s3
    simpa using tendsto_finsetSum s each
end

section
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped NNReal unitInterval Topology ProbabilityTheory

theorem full :
  (∀ {Ω E : Type} [MeasurableSpace Ω] [PseudoMetricSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (x : E) (h : ℝ) (S : Ω → Finset E) (Y : Ω → ℕ),
      (∀ᵐ ω ∂μ, ∀ y ∈ S ω, dist y x < h/2) →
      (∀ᵐ ω ∂μ, ∀ y ∈ S ω, ∀ z ∈ S ω, y ≠ z → h ≤ dist y z) →
      Measurable Y → (∀ᵐ ω ∂μ, Y ω ≤ (S ω).card) → ∀ r : ℝ≥0, 0 < r →
      (μ.map Y).real {2} = 0 ∧
      |(μ.map Y).real {2} - (poissonMeasure r).real {2}| = Real.exp (-(r:ℝ)) * (r:ℝ)^2/2 ∧
      μ.map Y ≠ poissonMeasure r) ∧
  (∀ (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (rate : ℝ≥0)
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℕ → Ω → ℕ),
      (∀ v, ∀ᵐ ω ∂P, Y v ω ≤ X v ω) →
      (∀ v, P.real {ω | X v ω=0} = voidMass μ v) →
      (∀ v, P.real {ω | Y v ω=0} = (poissonMeasure (v*rate)).real {0}) → ∀ᵐ r ∂μ, rate ≤ r) ∧
  (∀ (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (rate : ℝ≥0), 0 < rate → (∀ᵐ r ∂μ, rate ≤ r) →
      ∃ p : ℝ≥0 → I, Measurable p ∧ ∀ {ι : Type} (s : Finset ι) (v : ι → ℝ≥0) (k : ι → ℕ),
      (∫ r, ∏ i ∈ s, ∑' l : ℕ, (poissonMeasure (r*v i)).real {k i+l} *
        (binomial (k i+l) (p r)).real {k i} ∂μ) = ∏ i ∈ s, (poissonMeasure (rate*v i)).real {k i}) ∧
  (∀ {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (N : ℕ → Ω → ι → ℕ) (p : ℕ → I) (z : ι → I) (r : ι → ℝ≥0),
      (∀ j i, Measurable (fun ω => N j ω i)) → Tendsto (fun j => (p j:ℝ)) atTop (𝓝 0) →
      (∀ᵐ ω ∂μ, ∀ i, Tendsto (fun j => (N j ω i:ℝ)*(p j:ℝ)) atTop (𝓝 (r i:ℝ))) →
      Tendsto (fun j => ∫ ω, jointTest (fun i => binomial (N j ω i) (p j)) z ∂μ)
        atTop (𝓝 (jointTest (fun i => poissonMeasure (r i)) z))) ∧
  (∀ {Ω ι α : Type} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (cells : ℕ → ι → Finset α) (X : α → Ω → ℕ) (p : ℕ → I) (z : ι → I)
      (v : ι → ℝ≥0) (κ : ℝ≥0) (nearby : α → Finset α) (D : ℕ) (K : ℝ),
      (∀ j i i', i ≠ i' → Disjoint (cells j i) (cells j i')) → 0 ≤ K →
      (∀ a, Measurable (X a)) → (∀ a, MemLp (fun ω => (X a ω:ℝ)) 2 μ) →
      (∀ a, (∫ ω, (X a ω:ℝ) ∂μ) = κ) → (∀ a, (nearby a).card ≤ D) →
      (∀ a b, b ∉ nearby a → IndepFun (fun ω => (X a ω:ℝ)) (fun ω => (X b ω:ℝ)) μ) →
      (∀ a b, covariance (fun ω => (X a ω:ℝ)) (fun ω => (X b ω:ℝ)) μ ≤ K) →
      Tendsto (fun j => (p j:ℝ)) atTop (𝓝 0) →
      (∀ i, Tendsto (fun j => ((cells j i).card:ℝ)*(p j:ℝ)) atTop (𝓝 (v i:ℝ))) →
      Tendsto (fun j => ∫ ω, jointTest (fun i => binomial (∑ a ∈ cells j i, X a ω) (p j)) z ∂μ)
        atTop (𝓝 (jointTest (fun i => poissonMeasure (κ*v i)) z))) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro Ω E _ _ μ _ x h S Y inside sep hY thin r hr
    apply gap_in_window μ (fun ω => (S ω).card) Y hY _ thin r hr
    filter_upwards [inside,sep] with ω a b
    exact separated_window x h (S ω) a b
  · intro μ _ rate Ω _ P _ X Y thin a b
    exact mixed_necessary P μ rate X Y thin a b
  · intro μ _ rate hr hf
    exact ⟨fun r => fraction r rate,measurable_fraction rate,fun s v k => exact_joint_law μ s rate hr hf v k⟩
  · intro Ω ι _ _ μ _ N p z r hm hp hd
    simp_rw [joint_binomial,joint_poisson]
    exact window_limit μ Finset.univ N p z r hm hp (hd.mono fun ω h i _ => h i)
  · intro Ω ι α _ _ μ _ cells X p z v κ nearby D K _ hK hm hX mean degree far bound rare volume
    simp_rw [joint_binomial,joint_poisson]
    exact finite_range_limit μ Finset.univ cells X p z v κ nearby D K hK hm hX mean degree far bound rare (fun i _ => volume i)
end

end OMA.S_mo_472602

theorem OMA.solution : type_of% @OMA.S_mo_472602.main := by
  exact OMA.S_mo_472602.full
