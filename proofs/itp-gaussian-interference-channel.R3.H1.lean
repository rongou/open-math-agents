import OMAReductions.R_itp_gaussian_interference_channel_R3

-- Credit: @mrcoven94

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_itp_gaussian_interference_channel
open scoped ENNReal NNReal Classical
noncomputable section
namespace HK

/- Split the rates before rounding. Round each phase count down and assign the remainder to one phase. -/
section

def Fits (r x y A B C D : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ r ∧ (x = r ∨ (r - x < B ∧ r - x + y < C)) ∧
    (r = 0 ∨ (r < A ∧ r + y < D))

lemma splitRates {r s A B C D E F G H : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hb : 0 < B) (hf : 0 < F) (hbc : B ≤ C) (hfg : F ≤ G)
    (had : A ≤ D) (heh : E ≤ H)
    (h1 : r < A) (h2 : s < E) (h3 : r+s < D+F) (h4 : r+s < B+H)
    (h5 : r+s < C+G) (h6 : 2*r+s < D+B+G) (h7 : r+2*s < H+F+C) :
    ∃ x y, Fits r x y A B C D ∧ Fits s y x E F G H := by
  rcases hr.eq_or_lt with h|h
  · exact ⟨r, s, ⟨hr, le_rfl, .inl rfl, .inl h.symm⟩,
      hs, le_rfl, .inl rfl, .inr ⟨h2, by linarith⟩⟩
  rcases hs.eq_or_lt with k|k
  · exact ⟨r, s, ⟨hr, le_rfl, .inl rfl, .inr ⟨h1, by linarith⟩⟩,
      hs, le_rfl, .inl rfl, .inl k.symm⟩
  by_cases u : C + F ≤ s
  · have hh : max 0 (max (s-F) (r+s-G)) < min s (D-r) := by
      simp only [max_lt_iff, lt_min_iff]
      constructor <;> repeat' first | constructor | linarith
    obtain ⟨y, hy, hy'⟩ := exists_between hh
    simp only [max_lt_iff, lt_min_iff] at hy hy'
    exact ⟨r, y, ⟨hr, le_rfl, .inl rfl, .inr ⟨h1, by linarith⟩⟩,
      hy.1.le, hy'.1.le, .inr ⟨by linarith, by linarith⟩, .inr ⟨h2, by linarith⟩⟩
  by_cases v : G + B ≤ r
  · have hh : max 0 (max (r-B) (r+s-C)) < min r (H-s) := by
      simp only [max_lt_iff, lt_min_iff]
      constructor <;> repeat' first | constructor | linarith
    obtain ⟨x, hx, hx'⟩ := exists_between hh
    simp only [max_lt_iff, lt_min_iff] at hx hx'
    exact ⟨x, s, ⟨hx.1.le, hx'.1.le, .inr ⟨by linarith, by linarith⟩, .inr ⟨h1, by linarith⟩⟩,
      hs, le_rfl, .inl rfl, .inr ⟨h2, by linarith⟩⟩
  let l := max 0 (r-B)
  let m := max 0 (s-F)
  let i := min r (H-s)
  let j := min s (D-r)
  have hi : l < i := by simp only [l, i, max_lt_iff, lt_min_iff]; exact ⟨⟨h, by linarith⟩, by constructor <;> linarith⟩
  have hj : m < j := by simp only [m, j, max_lt_iff, lt_min_iff]; exact ⟨⟨k, by linarith⟩, by constructor <;> linarith⟩
  have hd : max (m-i) (s-G) < min (j-l) (C-r) := by
    simp only [max_lt_iff, lt_min_iff]
    refine ⟨⟨by linarith, ?_⟩, ⟨?_, by linarith⟩⟩
    · unfold j l
      rcases max_choice 0 (r-B) with e|e <;> rcases min_choice s (D-r) with f|f <;>
        rw [e, f] <;> linarith
    · unfold m i
      rcases max_choice 0 (s-F) with e|e <;> rcases min_choice r (H-s) with f|f <;>
        rw [e, f] <;> linarith
  obtain ⟨z, hz, hz'⟩ := exists_between hd
  simp only [max_lt_iff, lt_min_iff] at hz hz'
  have hx : max l (m-z) < min i (j-z) := by
    simp only [max_lt_iff, lt_min_iff]
    exact ⟨⟨hi, by linarith⟩, by constructor <;> linarith⟩
  obtain ⟨x, hx, hx'⟩ := exists_between hx
  have hm : m < x + z := by linarith [(max_lt_iff.mp hx).2]
  have hj' : x + z < j := by linarith [(lt_min_iff.mp hx').2]
  simp only [l, i, m, j, max_lt_iff, lt_min_iff] at hx hx' hm hj'
  exact ⟨x, x+z, ⟨hx.1.1.le, hx'.1.1.le, .inr ⟨by linarith, by linarith⟩,
    .inr ⟨h1, by linarith⟩⟩, hm.1.le, hj'.1.le, .inr ⟨by linarith, by linarith⟩,
    .inr ⟨h2, by linarith⟩⟩

lemma schedule {K : Type} [Fintype K] (w : K → ℝ) (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1) :
    ∃ t : (n : ℕ) → Fin n → K, ∀ f : K → ℝ,
      Tendsto (fun n => (∑ i, f (t n i)) / n) atTop (𝓝 (∑ i, w i * f i)) := by
  have : Nonempty K := by
    by_contra! he
    simp at hs
  let k := Classical.arbitrary K
  let m (n : ℕ) (i : K) := ⌊w i * n⌋₊
  let d (n : ℕ) := n - ∑ i, m n i
  have hd (n : ℕ) : (∑ i, m n i) + d n = n := by
    apply Nat.add_sub_of_le
    suffices (∑ i, (m n i : ℝ)) ≤ n by exact_mod_cast this
    calc
      _ ≤ ∑ i, w i * n := Finset.sum_le_sum fun i _ => Nat.floor_le (mul_nonneg (hw i).le (by positivity))
      _ = n := by rw [← Finset.sum_mul, hs, one_mul]
  let e (n : ℕ) : ((Σ i, Fin (m n i)) ⊕ Fin (d n)) ≃ Fin n :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma, hd])
  let g (n : ℕ) : ((Σ i, Fin (m n i)) ⊕ Fin (d n)) → K := Sum.elim Sigma.fst (fun _ => k)
  refine ⟨fun n i => g n ((e n).symm i), fun f => ?_⟩
  have ht (i : K) : Tendsto (fun n => (m n i : ℝ) / n) atTop (𝓝 (w i)) :=
    (tendsto_nat_floor_mul_div_atTop (hw i).le).comp tendsto_natCast_atTop_atTop
  have hd' : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 0) := by
    have hl := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_finsetSum Finset.univ (fun i _ => ht i))
    rw [hs, sub_self] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h : (∑ i, (m n i : ℝ)) + (d n : ℝ) = n := by exact_mod_cast hd n
    rw [← Finset.sum_div, show (d n : ℝ) = n - ∑ i, (m n i : ℝ) by linarith, sub_div, div_self (by positivity : (n : ℝ) ≠ 0)]
  have hl := (tendsto_finsetSum Finset.univ fun i _ => (ht i).mul_const (f i)).add
    (hd'.mul_const (f k))
  rw [zero_mul, add_zero] at hl
  apply hl.congr
  intro n
  rw [(e n).symm.sum_comp (fun i => f (g n i)), Fintype.sum_sum_type, Fintype.sum_sigma]
  simp [g, add_div, Finset.sum_div, div_mul_eq_mul_div]

end

/- An independent Gaussian vector for each codebook label. A signal records which labels it uses. -/
section

abbrev Word (n : ℕ) := Fin n → ℝ
abbrev Power (n : ℕ) := Fin n → ℝ≥0
variable {n : ℕ}

def gauss (v : Power n) : Measure (Word n) := Measure.pi fun i => gaussianReal 0 (v i)

instance (v : Power n) : IsProbabilityMeasure (gauss v) := by unfold gauss; infer_instance

lemma conv (v w : Power n) : gauss v ∗ gauss w = gauss (v+w) := by
  apply Measure.ext_of_charFunDual
  funext L
  unfold gauss
  rw [charFunDual_conv, charFunDual_pi, charFunDual_pi, charFunDual_pi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← charFunDual_conv, gaussianReal_conv_gaussianReal, zero_add, Pi.add_apply]

def scale {J : Type} (a : ℝ) (v : J → ℝ≥0) : J → ℝ≥0 := fun i => ⟨a^2, sq_nonneg a⟩ * v i

lemma scaled (a : ℝ) (v : Power n) : (gauss v).map (fun x => a • x) = gauss (scale a v) := by
  unfold gauss
  change Measure.map (fun x : Word n => fun i => a * x i) _ = _
  rw [Measure.pi_map_pi (f := fun _ x => a*x) (fun _ => by fun_prop)]
  simp only [gaussianReal_map_const_mul, mul_zero]
  rfl

variable {I : Type} [Fintype I] {v : I → Power n}

def books (v : I → Power n) := Measure.pi fun i => gauss (v i)

instance (v : I → Power n) : IsProbabilityMeasure (books v) := by unfold books; infer_instance

structure Sig (v : I → Power n) (s : Finset I) (X : (I → Word n) → Word n)
    (u : Power n) : Prop where
  meas : Measurable X
  law : (books v).map X = gauss u
  dep : ∀ x y, (∀ i ∈ s, x i = y i) → X x = X y

lemma atom (v : I → Power n) (i : I) : Sig v {i} (fun x => x i) (v i) :=
  ⟨measurable_pi_apply _, (measurePreserving_eval (fun j => gauss (v j)) i).map_eq,
    fun _ _ h => h i (by simp)⟩

namespace Sig
variable {s t : Finset I} {X Y : (I → Word n) → Word n} {u w : Power n}

lemma factor (h : Sig v s X u) :
    ∃ f : (s → Word n) → Word n, Measurable f ∧ X = fun x => f (fun i => x i) := by
  let g (x : s → Word n) (i : I) := if h : i ∈ s then x ⟨i,h⟩ else 0
  have hg : Measurable g := by
    apply measurable_pi_lambda
    intro i
    by_cases hi : i ∈ s <;> simp [g, hi]
    fun_prop
  exact ⟨X ∘ g, h.meas.comp hg, funext fun x => h.dep _ _ fun i hi => by simp [g, hi]⟩

lemma indep (h : Sig v s X u) (k : Sig v t Y w) (hd : Disjoint s t) :
    IndepFun X Y (books v) := by
  have hi : iIndepFun (fun (i : I) (x : I → Word n) => x i) (books v) :=
    iIndepFun_pi (μ := fun i => gauss (v i)) (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  obtain ⟨f, hf, rfl⟩ := h.factor
  obtain ⟨g, hg, rfl⟩ := k.factor
  exact (hi.indepFun_finset s t hd (fun _ => measurable_pi_apply _)).comp hf hg

lemma add [DecidableEq I] (h : Sig v s X u) (k : Sig v t Y w) (hd : Disjoint s t) :
    Sig v (s ∪ t) (fun x => X x + Y x) (u+w) := by
  refine ⟨h.meas.add k.meas, ?_, fun x y he => congrArg₂ (· + ·)
    (h.dep x y fun i hi => he i (Finset.mem_union_left _ hi))
    (k.dep x y fun i hi => he i (Finset.mem_union_right _ hi))⟩
  change (books v).map (X + Y) = _
  rw [(h.indep k hd).map_add_eq_map_conv_map h.meas k.meas, h.law, k.law, conv]

lemma smul (h : Sig v s X u) (a : ℝ) : Sig v s (fun x => a • X x) (scale a u) := by
  refine ⟨h.meas.const_smul a, ?_, fun x y he => congrArg (a • ·) (h.dep x y he)⟩
  rw [← scaled, ← h.law, Measure.map_map (by fun_prop) h.meas]
  rfl

end Sig

end

/- Chebyshev bounds for weighted sums of squares. Only finiteness of the fourth moment is needed. -/
section

variable {n : ℕ}

def cost (d : Power n) (x : Word n) : ℝ := ∑ i, x i ^ 2 / d i

lemma cost_meas (d : Power n) : Measurable (cost d) := by unfold cost; fun_prop

def risk (p d : ℝ≥0) := variance (fun x : ℝ => x ^ 2 / d) (gaussianReal 0 p)

def Safe (v d : Power n) (δ ε : ℝ) : Prop :=
  (∑ i, risk (v i) (d i)) / (n * δ : ℝ)^2 ≤ ε

lemma sqLp (v d : ℝ≥0) : MemLp (fun x : ℝ => x^2 / d) 2 (gaussianReal 0 v) := by
  have hi : MemLp id 4 (gaussianReal 0 v) := memLp_id_gaussianReal' 4 (by norm_num)
  have : ENNReal.HolderTriple 4 4 2 := by
    constructor
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  have h : MemLp (id * id) 2 (gaussianReal 0 v) := hi.mul hi
  simp only [sq, div_eq_mul_inv]
  exact h.mul_const _

lemma sqMean (v d : ℝ≥0) :
    ∫ x : ℝ, x^2 / d ∂gaussianReal 0 v = (v : ℝ) / d := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
  simp only [sub_zero] at hv
  rw [integral_div, hv]

lemma evalMean (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (f : Fin n → ℝ → ℝ) (hm : ∀ i, MemLp (f i) 2 (μ i)) :
    ∫ x : Word n, ∑ i, f i (x i) ∂Measure.pi μ = ∑ i, ∫ y, f i y ∂μ i := by
  have hc (i) : MemLp (fun x : Word n => f i (x i)) 2 (Measure.pi μ) :=
    (hm i).comp_measurePreserving (measurePreserving_eval μ i)
  rw [integral_finsetSum _ (fun i _ => (hc i).integrable (by norm_num))]
  apply Finset.sum_congr rfl
  intro i _
  have hi := integral_map (measurePreserving_eval μ i).measurable.aemeasurable
    (f := f i) (by rw [(measurePreserving_eval μ i).map_eq]; exact (hm i).1)
  rw [(measurePreserving_eval μ i).map_eq] at hi
  exact hi.symm

lemma tail (v d : Power n) {δ ε : ℝ} (hn : 0 < n) (hδ : 0 < δ) (hs : Safe v d δ ε) :
    gauss v {x | n * δ ≤ |cost d x - ∑ i, (v i : ℝ) / d i|} ≤ ENNReal.ofReal ε := by
  let μ := fun i => gaussianReal 0 (v i)
  let f := fun (i : Fin n) (x : ℝ) => x^2 / (d i : ℝ)
  have hm (i) : MemLp (f i) 2 (μ i) := sqLp _ _
  have ht : MemLp (cost d) 2 (gauss v) :=
    memLp_finsetSum Finset.univ (f := fun i (x : Word n) => f i (x i))
      (fun i _ => (hm i).comp_measurePreserving (measurePreserving_eval μ i))
  have he : ∫ x, cost d x ∂gauss v = ∑ i, (v i : ℝ) / d i :=
    (evalMean μ f hm).trans (Finset.sum_congr rfl fun i _ => sqMean _ _)
  have hv : variance (cost d) (gauss v) = ∑ i, risk (v i) (d i) := by
    rw [show cost d = ∑ i, (fun x : Word n => f i (x i)) by
      funext x
      simp [cost, f]]
    exact variance_sum_pi hm
  have h := meas_ge_le_variance_div_sq ht (show 0 < (n : ℝ) * δ by positivity)
  rw [he, hv] at h
  exact h.trans (ENNReal.ofReal_le_ofReal hs)

lemma safe_eventually {K : Type} [Fintype K] {w : K → ℝ} {t : (n : ℕ) → Fin n → K}
    (ht : ∀ f : K → ℝ, Tendsto (fun n => (∑ i, f (t n i)) / n) atTop (𝓝 (∑ i, w i * f i)))
    (v d : K → ℝ≥0) {δ ε : ℝ} (_hδ : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n in atTop, Safe (v ∘ t n) (d ∘ t n) δ ε := by
  have h := (ht (fun k => risk (v k) (d k))).mul
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hl := h.div_const (δ^2)
  rw [mul_zero, zero_div] at hl
  filter_upwards [hl.eventually (gt_mem_nhds he)] with n hn
  unfold Safe
  simpa only [Function.comp_apply, mul_pow, div_eq_mul_inv, ← inv_pow,
    mul_inv, sq, mul_assoc, mul_comm, mul_left_comm] using hn.le

end

/- Product Gaussian densities and the scalar likelihood identity. -/
section

variable {n : ℕ}

def density (v : Power n) (m x : Word n) := ∏ i, gaussianPDFReal (m i) (v i) (x i)

lemma density_meas (v : Power n) (m : Word n) : Measurable (density v m) := by
  unfold density
  exact Finset.measurable_fun_prod _ fun i _ =>
    (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)

lemma density_nn (v : Power n) (m x : Word n) : 0 ≤ density v m x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

lemma density_one (v : Power n) (hv : ∀ i, 0 < v i) (m : Word n) :
    ∫⁻ x, ENNReal.ofReal (density v m x) = 1 := by
  have hi : ∫ x, density v m x = 1 := by
    unfold density
    rw [integral_fintype_prod_volume_eq_prod (fun i => gaussianPDFReal (m i) (v i))]
    exact Finset.prod_eq_one fun i _ => integral_gaussianPDFReal_eq_one _ (hv i).ne'
  have h : Integrable (density v m) := .of_integral_ne_zero (by rw [hi]; norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ (density_nn v m)), hi, ENNReal.ofReal_one]

lemma gauss_density (v : Power n) (hv : ∀ i, 0 < v i) :
    gauss v = volume.withDensity (fun x => ENNReal.ofReal (density v 0 x)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hi : Integrable (density v 0) := by
    apply Integrable.of_integral_ne_zero
    unfold density
    simp only [Pi.zero_apply]
    rw [integral_fintype_prod_volume_eq_prod (fun i => gaussianPDFReal 0 (v i))]
    simp [fun i => integral_gaussianPDFReal_eq_one 0 (hv i).ne']
  rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ (density_nn v 0))]
  change ENNReal.ofReal (∫ x, density v 0 x ∂(Measure.pi fun _ => volume).restrict (Set.univ.pi s)) = _
  rw [Measure.restrict_pi_pi]
  unfold density
  simp only [Pi.zero_apply]
  rw [integral_fintype_prod_eq_prod (fun i => gaussianPDFReal 0 (v i)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 (hv i).ne' _).symm

def cap (d v : ℝ≥0) : ℝ := Real.log ((v : ℝ) / d) / 2

lemma scalar (d v : ℝ≥0) (hd : 0 < d) (hv : 0 < v) (m x : ℝ) :
    gaussianPDFReal 0 v x * Real.exp (cap d v + (x^2 / v - (x-m)^2 / d) / 2) =
      gaussianPDFReal m d x := by
  have hd' : 0 < (d : ℝ) := hd
  have hv' : 0 < (v : ℝ) := hv
  have e : Real.exp (cap d v) = Real.sqrt ((v : ℝ) / d) := by
    rw [← Real.exp_log (Real.sqrt_pos.2 (div_pos hv' hd')), Real.log_sqrt (by positivity)]
    rfl
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  simp only [sub_zero]
  rw [Real.exp_add, e]
  have h : Real.sqrt (2 * Real.pi * (d : ℝ)) * Real.sqrt ((v : ℝ) / d) =
      Real.sqrt (2 * Real.pi * (v : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  rw [← h, mul_mul_mul_comm, ← Real.exp_add, show -(x^2) / (2*(v:ℝ)) +
      (x^2 / v - (x-m)^2 / d) / 2 = -((x-m)^2) / (2*(d:ℝ)) by ring]
  field_simp

end

/- Integrate over the true residual while holding the independent competitor fixed.
The denominator of the likelihood ratio cancels the density of the residual. -/
section

variable {n : ℕ}

def info (d v : Power n) (m x : Word n) :=
  (∑ i, cap (d i) (v i)) + (cost v x - cost d (x-m)) / 2

lemma ratio (d v : Power n) (hd : ∀ i, 0 < d i) (hv : ∀ i, 0 < v i) (m x : Word n) :
    density v 0 x * Real.exp (info d v m x) = density d m x := by
  unfold density info cost
  rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_add_distrib, Real.exp_sum,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => scalar _ _ (hd i) (hv i) _ _

lemma wrong {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → Word n} (hx : Measurable X) (hy : Measurable Y)
    (ind : IndepFun X Y μ) (d v : Power n) (hd : ∀ i, 0 < d i) (hv : ∀ i, 0 < v i)
    (law : μ.map Y = gauss v) (u : ℝ) :
    μ {ω | u ≤ info d v (X ω) (Y ω)} ≤ ENNReal.ofReal (Real.exp (-u)) := by
  let f := fun z : Word n × Word n => ENNReal.ofReal (Real.exp (info d v z.1 z.2))
  have mf : Measurable f := by
    unfold f info cost
    fun_prop
  have he : (∫⁻ ω, f (X ω, Y ω) ∂μ) = 1 := by
    rw [← lintegral_map mf (hx.prodMk hy),
      (indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable).mp ind, law,
      lintegral_prod _ mf.aemeasurable]
    have hh (m : Word n) : ∫⁻ x, f (m,x) ∂gauss v = 1 := by
      rw [gauss_density _ hv, lintegral_withDensity_eq_lintegral_mul _ (g := fun x => f (m,x))
        (density_meas _ _).ennreal_ofReal (mf.comp (measurable_const.prodMk measurable_id)),
        ← density_one d hd m]
      apply lintegral_congr
      intro x
      exact (ENNReal.ofReal_mul (density_nn v 0 x)).symm.trans
        (congrArg ENNReal.ofReal (ratio d v hd hv m x))
    have : IsProbabilityMeasure (μ.map X) := Measure.isProbabilityMeasure_map hx.aemeasurable
    simp_rw [hh]
    simp
  have hm := meas_ge_le_lintegral_div (μ := μ) (mf.comp (hx.prodMk hy)).aemeasurable
    (f := fun ω => f (X ω, Y ω)) (ε := ENNReal.ofReal (Real.exp u)) (by positivity) ENNReal.ofReal_ne_top
  rw [he, one_div, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg] at hm
  refine le_trans (measure_mono ?_) hm
  exact fun ω h => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)


def Pack (d v : Power n) (M : ℕ) (ε : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ Safe d d δ ε ∧ Safe v v δ ε ∧
    M * Real.exp (-((∑ i, cap (d i) (v i)) - n*δ)) ≤ ε

variable {I : Type} [Fintype I] {b : I → Power n} {s t : Finset I}
  {W T : (I → Word n) → Word n} {d v : Power n} {ε : ℝ}

lemma atypical (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hv : ∀ i, 0 < v i)
    (h : Sig b s T v) (hs : Safe v v δ ε) :
    books b {x | n * δ ≤ |cost v (T x) - n|} ≤ ENNReal.ofReal ε := by
  have ht := tail v v hn hδ hs
  have eq : (∑ i, (v i : ℝ) / v i) = n := by
    simp [fun i => div_self (show (v i : ℝ) ≠ 0 from (show 0 < (v i : ℝ) from hv i).ne')]
  have hm : MeasurableSet {x | n * δ ≤ |cost v x - n|} := by
    apply measurableSet_le measurable_const
    unfold cost
    fun_prop
  rw [eq, ← h.law, Measure.map_apply h.meas hm] at ht
  exact ht

lemma packing {A : Type} [Fintype A] (hn : 0 < n) (hd : ∀ i, 0 < d i) (hv : ∀ i, 0 < v i)
    (hw : Sig b s W d) (ht : Sig b t T v)
    (ok : A → Prop) (X : A → (I → Word n) → Word n)
    (hi : ∀ j, ok j → Measurable (X j) ∧ IndepFun (X j) T (books b))
    (hp : Pack d v (Fintype.card A) ε) :
    books b {x | ∃ j, ok j ∧ cost d (T x - X j x) ≤ cost d (W x)} ≤
      ENNReal.ofReal ε + ENNReal.ofReal ε + ENNReal.ofReal ε := by
  obtain ⟨δ,hδ,hs,hv',hc⟩ := hp
  let u := (∑ i, cap (d i) (v i)) - n*δ
  let E := fun j => {x | ok j ∧ u ≤ info d v (X j x) (T x)}
  have hE : books b (⋃ j, E j) ≤ ENNReal.ofReal ε := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : A, ENNReal.ofReal (Real.exp (-u)) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : ok j
        · exact (measure_mono fun _ h => h.2).trans
            (wrong (hi j hj).1 ht.meas (hi j hj).2 d v hd hv ht.law u)
        · simp [E, hj]
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hc
  refine le_trans (measure_mono ?_)
    ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add (atypical hn hδ hd hw hs) (atypical hn hδ hv ht hv'))) hE))
  rintro x ⟨j,hj,hle⟩
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion]
  by_cases h : n*δ ≤ |cost d (W x) - n|
  · exact .inl (.inl h)
  by_cases k : n*δ ≤ |cost v (T x) - n|
  · exact .inl (.inr k)
  refine .inr ⟨j, hj, ?_⟩
  unfold u info
  linarith [(abs_lt.mp (lt_of_not_ge h)).2, (abs_lt.mp (lt_of_not_ge k)).1]

def Budget (v : Power n) (P ε : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ Safe v 1 δ ε ∧ (∑ i, (v i : ℝ)) + n*δ ≤ n*P

lemma overload (hn : 0 < n) {P : ℝ} (h : Sig b t T v) (hp : Budget v P ε) :
    books b {x | ¬cost 1 (T x) ≤ n * P} ≤ ENNReal.ofReal ε := by
  obtain ⟨δ,hδ,hs,hl⟩ := hp
  have ht := tail v 1 hn hδ hs
  simp only [Pi.one_apply, NNReal.coe_one, div_one] at ht
  have hm : MeasurableSet {x : Word n | n * δ ≤ |cost 1 x - ∑ i, (v i : ℝ)|} := by
    apply measurableSet_le measurable_const
    unfold cost
    fun_prop
  rw [← h.law, Measure.map_apply h.meas hm] at ht
  refine le_trans (measure_mono ?_) ht
  intro x hx
  change ¬cost 1 (T x) ≤ n * P at hx
  exact le_trans (by linarith : n * δ ≤ cost 1 (T x) - ∑ i, (v i : ℝ)) (le_abs_self _)

end

/- Round layer sizes up. Constant factors in the counts are absorbed by the strict rate gaps. -/
section

def size (r : ℝ) (n : ℕ) := ⌈(2 : ℝ) ^ ((n : ℝ)*r)⌉₊
def msgs (r : ℝ) (n : ℕ) := Nat.max 1 ⌊(2 : ℝ) ^ ((n : ℝ)*r)⌋₊

lemma size_pos (r : ℝ) (n : ℕ) : 0 < size r n := Nat.ceil_pos.mpr (by positivity)

lemma size_zero (n : ℕ) : size 0 n = 1 := by simp [size]

lemma embed (r x : ℝ) (n : ℕ) :
    Nonempty (Fin (msgs r n) ↪ Fin (size x n) × Fin (size (r-x) n)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  change max 1 ⌊(2 : ℝ) ^ ((n : ℝ)*r)⌋₊ ≤ _
  apply max_le (Nat.mul_pos (size_pos _ _) (size_pos _ _))
  apply Nat.floor_le_of_le
  rw [Nat.cast_mul, show (n:ℝ)*r = n*x + n*(r-x) by ring, Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)

def Growth (M : ℕ → ℕ) (r : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ n, (M n : ℝ) ≤ C * Real.exp (n * (r * Real.log 2))

lemma grows {r : ℝ} (hr : 0 ≤ r) : Growth (size r) r := by
  refine ⟨2, by norm_num, fun n => ?_⟩
  rw [show (n:ℝ) * (r * Real.log 2) = Real.log 2 * (n*r) by ring,
    ← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  have h := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (mul_nonneg (Nat.cast_nonneg n) hr)
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ (2:ℝ)^((n:ℝ)*r))).le.trans (by linarith)

lemma Growth.mul {M N : ℕ → ℕ} {r s : ℝ} (h : Growth M r) (k : Growth N s) :
    Growth (fun n => M n * N n) (r+s) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,k⟩ := k
  refine ⟨C*D, mul_pos hC hD, fun n => ?_⟩
  rw [Nat.cast_mul, add_mul, mul_add, Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (h n) (k n) (by positivity) (by positivity)

variable {K : Type} [Fintype K] {w : K → ℝ} {t : (n : ℕ) → Fin n → K}

def Sampling (w : K → ℝ) (t : (n : ℕ) → Fin n → K) :=
  ∀ f : K → ℝ, Tendsto (fun n => (∑ i, f (t n i)) / n) atTop (𝓝 (∑ i, w i * f i))

def avg (w : K → ℝ) (v : K → ℝ≥0) := ∑ i, w i * (v i : ℝ)

def bits (w : K → ℝ) (d v : K → ℝ≥0) :=
  (∑ i, w i * cap (d i) (v i)) / Real.log 2

lemma budgets (ht : Sampling w t) {v : K → ℝ≥0} {P ε : ℝ} (he : 0 < ε)
    (hp : avg w v < P) : ∀ᶠ n in atTop, Budget (v ∘ t n) P ε := by
  obtain ⟨z,hz,hz'⟩ := exists_between hp
  have hδ := sub_pos.mpr hz'
  filter_upwards [safe_eventually ht v 1 hδ he, (ht (fun i => (v i : ℝ))).eventually
    (gt_mem_nhds hz), eventually_gt_atTop 0] with n hn h hn'
  refine ⟨_, hδ, hn, ?_⟩
  change (∑ i, (v (t n i) : ℝ)) + _ ≤ _
  nlinarith [(div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp h,
    mul_lt_mul_of_pos_left hz' (by positivity : (0:ℝ) < n)]

lemma packs (ht : Sampling w t) {v d : K → ℝ≥0} {ε r : ℝ} {M : ℕ → ℕ}
    (he : 0 < ε) (hg : Growth M r) (hr : r < bits w d v) :
    ∀ᶠ n in atTop, Pack (d ∘ t n) (v ∘ t n) (M n) ε := by
  obtain ⟨C,hC,hM⟩ := hg
  have h := (lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp hr
  obtain ⟨z,hz,hz'⟩ := exists_between h
  let δ := (z - r * Real.log 2) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hz)
  have hl : Tendsto (fun n : ℕ => C * Real.exp (-(n * δ))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hδ))).const_mul C
  filter_upwards [safe_eventually ht d d hδ he, safe_eventually ht v v hδ he,
    (ht (fun i => cap (d i) (v i))).eventually (lt_mem_nhds hz'),
    hl.eventually (gt_mem_nhds he), eventually_gt_atTop 0] with n hs hs' hc hε hn
  refine ⟨δ,hδ,hs,hs',le_trans (mul_le_mul_of_nonneg_right (hM n) (Real.exp_pos _).le)
    (le_trans ?_ hε.le)⟩
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  simp only [Function.comp_apply]
  unfold δ
  linarith [(lt_div_iff₀ (by positivity : (0:ℝ) < n)).mp hc]

def Ready {n : ℕ} (a : ℝ) (c p d q : Power n) (A B C : ℕ) (ε : ℝ) :=
  let N := 1 + scale a q
  (B = 1 ∨ (Pack N (N+p) B ε ∧ Pack N (N+p+scale a d) (B*C) ε)) ∧
  (A = 1 ∨ (Pack N (N+(c+p)) (A*B) ε ∧ Pack N (N+(c+p)+scale a d) (A*B*C) ε))

def region (w : K → ℝ) (a : ℝ) (c p d q : K → ℝ≥0) (r x y : ℝ) :=
  let N := 1 + scale a q
  Fits r x y (bits w N (N+(c+p))) (bits w N (N+p))
    (bits w N (N+p+scale a d)) (bits w N (N+(c+p)+scale a d))

lemma ready (ht : Sampling w t) {ε a r x y : ℝ} {c p d q : K → ℝ≥0}
    (he : 0 < ε) (hy : 0 ≤ y) (h : region w a c p d q r x y) :
    ∀ᶠ n in atTop, Ready a (c ∘ t n) (p ∘ t n) (d ∘ t n) (q ∘ t n)
      (size x n) (size (r-x) n) (size y n) ε := by
  obtain ⟨hx,hxr,hp,hc⟩ := h
  have g := grows (sub_nonneg.mpr hxr)
  have f := (grows hx).mul g
  rw [add_sub_cancel] at f
  unfold Ready
  apply Eventually.and
  · rcases hp with e|⟨h1,h2⟩
    · exact Eventually.of_forall fun n => .inl (by rw [e, sub_self, size_zero])
    filter_upwards [packs ht he g h1, packs ht he (g.mul (grows hy)) h2] with n h k
    exact .inr ⟨h,k⟩
  · rcases hc with e|⟨h1,h2⟩
    · exact Eventually.of_forall fun n => .inl (by rw [show x = 0 by linarith, size_zero])
    filter_upwards [packs ht he f h1, packs ht he (f.mul (grows hy)) h2] with n h k
    exact .inr ⟨h,k⟩

end

/- Use the raw codebooks for distance comparisons and clip only the transmitted vectors. -/
section

lemma chooseMin {Ω A : Type} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
    [MeasurableSpace A] (f : A → Ω → ℝ) (hf : ∀ i, Measurable (f i)) :
    ∃ g : Ω → A, Measurable g ∧ ∀ x i, f (g x) x ≤ f i x := by
  let s (x : Ω) := Finset.univ.filter fun i => ∀ j, f i x ≤ f j x
  have hs : Measurable s := by
    apply measurable_finset_iff.mpr
    intro i
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Measurable.forall fun j => measurableSet_setOfPred.mp (measurableSet_le (hf i) (hf j))
  have hn (x) : (s x).Nonempty := by
    obtain ⟨i,hi,h⟩ := Finset.exists_min_image Finset.univ (fun i => f i x) Finset.univ_nonempty
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, fun j => h j (Finset.mem_univ _)⟩⟩
  let g (t : Finset A) := if h : t.Nonempty then h.choose else Classical.arbitrary A
  refine ⟨g ∘ s, (measurable_of_countable g).comp hs, fun x => ?_⟩
  have h : g (s x) ∈ s x := by simpa only [g, dif_pos (hn x)] using (hn x).choose_spec
  exact (Finset.mem_filter.mp h).2

abbrev Pair (A B : ℕ) := Fin A × Fin B
abbrev Label (A B : ℕ) := Fin A ⊕ Pair A B
variable {I : Type} {n A B C D : ℕ}

def raw (u : Label A B → I) (x : I → Word n) (i : Pair A B) :=
  x (u (.inl i.1)) + x (u (.inr i))

def clip (P : ℝ) (x : Word n) := if cost 1 x ≤ n*P then x else 0

lemma clip_meas (P : ℝ) : Measurable (clip (n := n) P) :=
  measurable_id.ite (measurableSet_le (cost_meas _) measurable_const) measurable_const

lemma clip_ok {P : ℝ} (hP : 0 < P) (x : Word n) :
    (∑ i, (clip P x i)^2) ≤ n*P := by
  unfold clip
  split
  · rename_i h
    simpa [cost] using h
  · simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    positivity

def center (a : ℝ) (u : Label A B → I) (v : Label C D → I)
    (x : I → Word n) (i : Pair A B) (j : Fin C) :=
  raw u x i + a • x (v (.inl j))

def received (a P Q : ℝ) (u : Label A B → I) (v : Label C D → I)
    (x : I → Word n) (i : Pair A B) (j : Pair C D) (z : Word n) :=
  clip P (raw u x i) + a • clip Q (raw v x j) + z

def Best (a : ℝ) (N : Power n) (u : Label A B → I) (v : Label C D → I)
    (g : ((I → Word n) × Word n) → Pair A B × Fin C) : Prop :=
  ∀ x y i j, cost N (y - center a u v x (g (x,y)).1 (g (x,y)).2) ≤
    cost N (y - center a u v x i j)

lemma decoder [NeZero A] [NeZero B] [NeZero C] (a : ℝ) (N : Power n)
    (u : Label A B → I) (v : Label C D → I) :
    ∃ g, Measurable g ∧ Best a N u v g := by
  let f (ij : Pair A B × Fin C) (w : (I → Word n) × Word n) :=
    cost N (w.2 - center a u v w.1 ij.1 ij.2)
  have h (ij) : Measurable (f ij) := by
    unfold f center raw
    apply (cost_meas _).comp
    fun_prop
  obtain ⟨g,hg,hmin⟩ := chooseMin f h
  exact ⟨g,hg,fun x y i j => hmin (x,y) (i,j)⟩

def Fail (a P Q : ℝ) (u : Label A B → I) (v : Label C D → I)
    (g : ((I → Word n) × Word n) → Pair A B × Fin C)
    (i : Pair A B) (j : Pair C D) (w : (I → Word n) × Word n) :=
  (g (w.1, received a P Q u v w.1 i j w.2)).1 ≠ i

lemma fail_meas (a P Q : ℝ) (u : Label A B → I) (v : Label C D → I)
    {g : ((I → Word n) × Word n) → Pair A B × Fin C} (hg : Measurable g)
    (i : Pair A B) (j : Pair C D) : MeasurableSet {w | Fail a P Q u v g i j w} := by
  have hr : Measurable fun w : (I → Word n) × Word n => received a P Q u v w.1 i j w.2 := by
    have hc := clip_meas (n := n) P
    have hd := clip_meas (n := n) Q
    unfold received raw
    fun_prop
  exact (measurableSet_eq_fun (hg.comp (measurable_fst.prodMk hr)).fst measurable_const).compl

end

/- One receiver. The four events distinguish changes of the two common indices.
The extra label carries the channel noise. -/
section

variable {I : Type} [Fintype I] {n A B C D : ℕ} {ε : ℝ}

lemma trial {L : Type} [Fintype L] {b : I → Power n} {d v u : Power n}
    {W T : (I → Word n) → Word n} {X : L → (I → Word n) → Word n}
    {s t : Finset I} {l : L → Finset I}
    (hn : 0 < n) (hd : ∀ i, 0 < d i) (hv : ∀ i, 0 < v i)
    (hw : Sig b s W d) (ht : Sig b t T v) (hx : ∀ j, Sig b (l j) (X j) u)
    (ok : L → Prop) (hi : ∀ j, ok j → Disjoint (l j) t)
    (hp : ∀ j, ok j → Pack d v (Fintype.card L) ε) :
    books b {x | ∃ j, ok j ∧ cost d (T x - X j x) ≤ cost d (W x)} ≤
      ENNReal.ofReal ε + ENNReal.ofReal ε + ENNReal.ofReal ε := by
  by_cases he : ∃ j, ok j
  · obtain ⟨j,hj⟩ := he
    exact packing hn hd hv hw ht ok X
      (fun k hk => ⟨(hx k).meas, (hx k).indep ht (hi k hk)⟩) (hp j hj)
  · push Not at he
    simp [he]

def extend (b : I → Power n) : Option I → Power n
  | none => 1
  | some i => b i

def layer (c p : Power n) : Label A B → Power n := Sum.elim (fun _ => c) (fun _ => p)

lemma rawSig {b : I → Power n} {c p : Power n} {u : Label A B → I}
    (hu : Function.Injective u) (hc : ∀ i, b (u i) = layer c p i) (i : Pair A B) :
    Sig (extend b) ({some (u (.inl i.1))} ∪ {some (u (.inr i))})
      (fun x => raw u (fun j => x (some j)) i) (c+p) := by
  have h := (atom (extend b) (some (u (.inl i.1)))).add (atom _ (some (u (.inr i))))
    (by simp [hu.eq_iff])
  simpa only [raw, extend, hc, layer, Sum.elim_inl, Sum.elim_inr] using h

lemma unionSix {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {S T U V W X : Set Ω} {e : ℝ≥0∞}
    (hs : μ S ≤ e) (ht : μ T ≤ e) (hu : μ U ≤ e+e+e) (hv : μ V ≤ e+e+e)
    (hw : μ W ≤ e+e+e) (hx : μ X ≤ e+e+e) :
    μ (S ∪ T ∪ U ∪ V ∪ W ∪ X) ≤ 14 * e := by
  have h {J K : Set Ω} {a b : ℝ≥0∞} (hj : μ J ≤ a) (hk : μ K ≤ b) :
      μ (J ∪ K) ≤ a+b := (measure_union_le _ _).trans (add_le_add hj hk)
  exact (h (h (h (h (h hs ht) hu) hv) hw) hx).trans_eq (by ring)

lemma receiver (hn : 0 < n) {b : I → Power n} {c p d q : Power n} {a P Q : ℝ}
    {u : Label A B → I} {v : Label C D → I}
    (hu : Function.Injective u) (hv : Function.Injective v) (huv : ∀ i j, u i ≠ v j)
    (hc : ∀ i, b (u i) = layer c p i) (hd : ∀ i, b (v i) = layer d q i)
    (hP : Budget (c+p) P ε) (hQ : Budget (d+q) Q ε) (hr : Ready a c p d q A B C ε)
    {g : ((I → Word n) × Word n) → Pair A B × Fin C} (hg : Measurable g)
    (hmin : Best a (1 + scale a q) u v g) (i : Pair A B) (j : Pair C D) :
    ((books b).prod (gauss 1)) {w | Fail a P Q u v g i j w} ≤ 14 * ENNReal.ofReal ε := by
  let e := MeasurableEquiv.piOptionEquivProd (fun _ : Option I => Word n)
  have hm : ((books b).prod (gauss 1)) = (books (extend b)).map e := by
    have he : ((books b).prod (gauss 1)).map e.symm = books (extend b) :=
      Measure.pi_map_piOptionEquivProd (fun i => gauss (extend b i))
    rw [← he, Measure.map_map e.measurable e.symm.measurable]
    simp
  rw [hm, Measure.map_apply e.measurable (fail_meas _ _ _ _ _ hg _ _)]
  let N := 1 + scale a q
  let Z := fun x : Option I → Word n => x none + a • x (some (v (.inr j)))
  let V := fun k (x : Option I → Word n) => x (some (u (.inr (i.1,k))))
  let U := fun k (x : Option I → Word n) => raw u (fun z => x (some z)) k
  let J := fun k (x : Option I → Word n) => a • x (some (v (.inl k)))
  have hZ : Sig (extend b) ({none} ∪ {some (v (.inr j))}) Z N := by
    have h := (atom (extend b) none).add ((atom _ (some (v (.inr j)))).smul a) (by simp)
    simpa only [extend, hd, layer, Sum.elim_inr] using h
  have hV (k) : Sig (extend b) {some (u (.inr (i.1,k)))} (V k) p := by
    simpa only [extend, hc, layer, Sum.elim_inr] using atom (extend b) (some (u (.inr (i.1,k))))
  have hJ (k) : Sig (extend b) {some (v (.inl k))} (J k) (scale a d) := by
    simpa only [extend, hd, layer, Sum.elim_inl] using (atom (extend b) (some (v (.inl k)))).smul a
  have hU := rawSig hu hc
  have hvu (k l) := (huv l k).symm
  have h1 := hZ.add (hV i.2) (by simp [huv])
  have h2 := hZ.add (hU i) (by simp [huv])
  have h3 := h1.add (hJ j.1) (by simp [hvu, hv.eq_iff])
  have h4 := h2.add (hJ j.1) (by simp [hvu, hv.eq_iff])
  have hN (k) : 0 < N k := add_pos_of_pos_of_nonneg (by exact one_pos : (0:ℝ≥0) < 1) zero_le
  have ha {w : Power n} (h : ∀ k, 0 < w k) (z : Power n) (k) : 0 < (w+z) k :=
    add_pos_of_pos_of_nonneg (h k) zero_le
  obtain ⟨hp,ht⟩ := hr
  have E1 := trial (ε := ε) hn hN (ha hN _) hZ h1 hV (fun k => k ≠ i.2)
    (by intro k hk; simp [huv,hu.eq_iff]; exact fun he => hk (congrArg Prod.snd he))
    (by
      intro k hk
      rcases hp with rfl|h
      · exact (hk (Subsingleton.elim _ _)).elim
      · simpa only [Fintype.card_fin] using h.1)
  have E2 := trial (ε := ε) hn hN (ha hN _) hZ h2 hU (fun k => k.1 ≠ i.1)
    (by
      intro k hk
      have hki : k ≠ i := fun he => hk (congrArg Prod.fst he)
      simp [hvu, hu.eq_iff, hk.symm, hki.symm])
    (by
      intro k hk
      rcases ht with rfl|h
      · exact (hk (Subsingleton.elim _ _)).elim
      · simpa only [Pair, Fintype.card_prod, Fintype.card_fin] using h.1)
  have E3 := trial (ε := ε) hn hN (ha (ha hN _) _) hZ h3
    (fun k : Fin B × Fin C => (hV k.1).add (hJ k.2) (by simp [huv]))
    (fun k => k.1 ≠ i.2 ∧ k.2 ≠ j.1)
    (by rintro k ⟨h,k'⟩; simp [huv,hvu,hu.eq_iff,hv.eq_iff,k'.symm]; exact fun he => h (congrArg Prod.snd he).symm)
    (by
      rintro k ⟨hk,_⟩
      rcases hp with rfl|h
      · exact (hk (Subsingleton.elim _ _)).elim
      · simpa only [Fintype.card_prod, Fintype.card_fin] using h.2)
  have E4 := trial (ε := ε) hn hN (ha (ha hN _) _) hZ h4
    (fun k : Pair A B × Fin C => (hU k.1).add (hJ k.2) (by simp [hvu]))
    (fun k => k.1.1 ≠ i.1 ∧ k.2 ≠ j.1)
    (by
      rintro k ⟨h,k'⟩
      have hki : k.1 ≠ i := fun he => h (congrArg Prod.fst he)
      simp [huv,hvu,hu.eq_iff,hv.eq_iff,h.symm,k'.symm,hki.symm])
    (by
      rintro k ⟨hk,_⟩
      rcases ht with rfl|h
      · exact (hk (Subsingleton.elim _ _)).elim
      · simpa only [Pair, Fintype.card_prod, Fintype.card_fin] using h.2)
  refine le_trans (measure_mono ?_) (unionSix (overload hn (hU i) hP)
    (overload hn (rawSig hv hd j) hQ) E1 E2 E3 E4)
  intro x hx
  let w := fun k => x (some k)
  let y := received a P Q u v w i j (x none)
  let k := (g (w,y)).1
  let l := (g (w,y)).2
  change k ≠ i at hx
  have hl : cost N (y - center a u v w k l) ≤ cost N (y - center a u v w i j.1) :=
    hmin w y i j.1
  by_cases h : cost 1 (raw u w i) ≤ n*P
  case neg => exact .inl (.inl (.inl (.inl (.inl h))))
  by_cases h' : cost 1 (raw v w j) ≤ n*Q
  case neg => exact .inl (.inl (.inl (.inl (.inr h'))))
  have hy : y = U i x + J j.1 x + Z x := by
    simp only [y, received, clip, if_pos h, if_pos h']
    unfold U J Z
    change raw u w i + a • raw v w j + _ = raw u w i + a • w _ + (x none + a • w _)
    unfold raw
    rw [smul_add]
    abel
  rw [hy, show center a u v w i j.1 = U i x + J j.1 x from rfl,
    add_sub_cancel_left, show center a u v w k l = U k x + J l x from rfl] at hl
  by_cases hk : k.1 = i.1
  · have hk' : k.2 ≠ i.2 := fun h => hx (Prod.ext hk h)
    have he : U i x - U k x = V i.2 x - V k.2 x := by
      simp only [U, raw, V, hk, add_sub_add_left_eq_sub]
      rw [show (i.1,k.2) = k from Prod.ext hk.symm rfl]
    by_cases hj : l = j.1
    · refine .inl (.inl (.inl (.inr ⟨k.2, hk', ?_⟩)))
      rw [hj] at hl
      convert hl using 2
      rw [show U i x = V i.2 x - V k.2 x + U k x from sub_eq_iff_eq_add.mp he]
      abel
    · refine .inl (.inr ⟨(k.2,l), ⟨hk',hj⟩, ?_⟩)
      convert hl using 2
      rw [show U i x = V i.2 x - V k.2 x + U k x from sub_eq_iff_eq_add.mp he]
      abel
  · by_cases hj : l = j.1
    · refine .inl (.inl (.inr ⟨k, hk, ?_⟩))
      rw [hj] at hl
      convert hl using 2
      unfold U
      abel
    · refine .inr ⟨(k,l), ⟨hk,hj⟩, ?_⟩
      convert hl using 2
      unfold U
      abel

end

/- The two noise integrals and the choice of a single book for all message pairs. -/
section

variable {n M L : ℕ}

def noise (z : Word n) := ∏ i, gaussianPdf1D 1 (z i)

lemma noise_eq (z : Word n) : noise z = density 1 0 z := by
  simp [noise, density, gaussianPdf1D, gaussianPDFReal_def, one_div]

lemma joint (S T : Set (Word n)) (hs : MeasurableSet S) (ht : MeasurableSet T)
    (f : Word n → Word n → ℝ≥0∞)
    (hf : ∀ x y, f x y ≤ ENNReal.ofReal (noise x * noise y))
    (h0 : ∀ x y, x ∉ S → y ∉ T → f x y = 0) :
    (∫⁻ x, ∫⁻ y, f x y) ≤ gauss 1 S + gauss 1 T := by
  let g := fun z : Word n => ENNReal.ofReal (density 1 0 z)
  have hg : Measurable g := (density_meas _ _).ennreal_ofReal
  have ho : ∫⁻ z, g z = 1 := density_one 1 (fun _ => one_pos) 0
  have h (U : Set (Word n)) (hU : MeasurableSet U) : ∫⁻ z, U.indicator g z = gauss 1 U := by
    rw [gauss_density (1 : Power n) (fun _ => one_pos), withDensity_apply _ hU, lintegral_indicator hU]
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, S.indicator g x * g y + g x * T.indicator g y := by
      apply lintegral_mono
      intro x
      apply lintegral_mono
      intro y
      change f x y ≤ S.indicator g x * g y + g x * T.indicator g y
      have hxy : f x y ≤ g x * g y := by
        simpa only [noise_eq, ENNReal.ofReal_mul (density_nn 1 0 x), g] using hf x y
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        exact hxy.trans le_self_add
      by_cases hy : y ∈ T
      · rw [Set.indicator_of_mem hy]
        exact hxy.trans le_add_self
      rw [h0 x y hx hy]
      exact zero_le
    _ = _ := by
      have hh (x) : (∫⁻ y, S.indicator g x * g y + g x * T.indicator g y) =
          S.indicator g x + g x * gauss 1 T := by
        rw [lintegral_add_left (f := fun y => S.indicator g x * g y) (measurable_const.mul hg), lintegral_const_mul _ hg,
          lintegral_const_mul _ (hg.indicator ht), ho, mul_one, h T ht]
      simp_rw [hh]
      rw [lintegral_add_left (hg.indicator hs), lintegral_mul_const _ hg, ho, one_mul, h S hs]

lemma selectBook {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S T : Fin M → Fin L → Set (Ω × Word n)) (hs : ∀ i j, MeasurableSet (S i j))
    (ht : ∀ i j, MeasurableSet (T i j)) {ε : ℝ} (he : 0 < ε)
    (h1 : ∀ i j, μ.prod (gauss 1) (S i j) ≤ 14 * ENNReal.ofReal (ε/28))
    (h2 : ∀ i j, μ.prod (gauss 1) (T i j) ≤ 14 * ENNReal.ofReal (ε/28)) :
    ∃ x, ∀ f : Fin M → Fin L → ℝ≥0∞,
      (∀ i j, f i j ≤ gauss 1 (Prod.mk x ⁻¹' S i j) + gauss 1 (Prod.mk x ⁻¹' T i j)) →
      1 / ((M*L : ℕ) : ℝ) * (∑ i, ∑ j, (f i j).toReal) ≤ ε := by
  let ν := gauss (1 : Power n)
  let g := fun i j x => ν (Prod.mk x ⁻¹' S i j) + ν (Prod.mk x ⁻¹' T i j)
  have hm (i j) : Measurable (g i j) :=
    (measurable_measure_prodMk_left (hs i j)).add (measurable_measure_prodMk_left (ht i j))
  have hi (i j) : (∫⁻ x, g i j x ∂μ) ≤ ENNReal.ofReal ε := by
    unfold g ν
    rw [lintegral_add_left (measurable_measure_prodMk_left (hs i j)),
      ← Measure.prod_apply (hs i j), ← Measure.prod_apply (ht i j)]
    refine (add_le_add (h1 i j) (h2 i j)).trans_eq ?_
    rw [← add_mul, show (14:ℝ≥0∞) + 14 = ENNReal.ofReal 28 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  let G := fun x => ∑ i, ∑ j, g i j x
  have hG : Measurable G := by unfold G; fun_prop
  obtain ⟨x,hx⟩ := exists_le_lintegral (μ := μ) hG.aemeasurable
  refine ⟨x, fun f hf => ?_⟩
  have hb : ∑ i, ∑ j, f i j ≤ ENNReal.ofReal (((M*L : ℕ) : ℝ)*ε) := by
    refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hf i j) (hx.trans ?_)
    unfold G
    rw [lintegral_finsetSum _ (fun i _ => by fun_prop)]
    calc
      _ ≤ ∑ _ : Fin M, ∑ _ : Fin L, ENNReal.ofReal ε := by
        apply Finset.sum_le_sum
        intro i _
        rw [lintegral_finsetSum _ (fun j _ => hm i j)]
        exact Finset.sum_le_sum fun j _ => hi i j
      _ = _ := by simp [ENNReal.ofReal_mul, mul_assoc]
  have hn (i j) : f i j ≠ ⊤ := ne_of_lt ((hf i j).trans_lt (by finiteness))
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.sum_ne_top.mpr (fun j _ => hn i j)),
    ENNReal.toReal_ofReal (by positivity)] at h
  simp_rw [ENNReal.toReal_sum (fun j _ => hn _ j)] at h
  rcases (Nat.cast_nonneg (α := ℝ) (M*L)).eq_or_lt with e|e
  · rw [← e, div_zero, zero_mul]; exact he.le
  rw [one_div, inv_mul_le_iff₀ e]
  exact h

end

/- Instantiate the receiver bound in both directions and recover messages through the embeddings. -/
section

variable {n A B C D M L : ℕ}

def Operational (n M₁ M₂ : ℕ) (a b P₁ P₂ ε : ℝ) : Prop :=
    ∃ (enc₁ : Fin M₁ → Fin n → ℝ) (enc₂ : Fin M₂ → Fin n → ℝ)
      (dec₁ : (Fin n → ℝ) → Fin M₁) (dec₂ : (Fin n → ℝ) → Fin M₂),
      Measurable dec₁ ∧ Measurable dec₂ ∧
      (∀ m₁, (∑ i : Fin n, (enc₁ m₁ i) ^ 2) ≤ (n : ℝ) * P₁) ∧
      (∀ m₂, (∑ i : Fin n, (enc₂ m₂ i) ^ 2) ≤ (n : ℝ) * P₂) ∧
      let errProb (m₁ : Fin M₁) (m₂ : Fin M₂) : ℝ :=
        (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
          let g₁ := ∏ i : Fin n, gaussianPdf1D 1 (z₁ i)
          let g₂ := ∏ i : Fin n, gaussianPdf1D 1 (z₂ i)
          let y₁ := fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i
          let y₂ := fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i
          if dec₁ y₁ ≠ m₁ ∨ dec₂ y₂ ≠ m₂ then ENNReal.ofReal (g₁ * g₂) else 0).toReal
      ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, errProb m₁ m₂ ≤ ε

lemma code [NeZero A] [NeZero B] [NeZero C] [NeZero D] [NeZero M] [NeZero L]
    (hn : 0 < n) {a b P Q ε : ℝ} {c p d q : Power n}
    (hP : 0 < P) (hQ : 0 < Q) (he : 0 < ε)
    (φ : Fin M ↪ Pair A B) (ψ : Fin L ↪ Pair C D)
    (hp : Budget (c+p) P (ε/28)) (hq : Budget (d+q) Q (ε/28))
    (hr : Ready a c p d q A B C (ε/28)) (hs : Ready b d q c p C D A (ε/28)) :
    Operational n M L a b P Q ε := by
  let I := Label A B ⊕ Label C D
  let u : Label A B → I := Sum.inl
  let v : Label C D → I := Sum.inr
  let m : I → Power n := Sum.elim (layer c p) (layer d q)
  obtain ⟨g,hg,hg'⟩ := decoder a (1 + scale a q) u v
  obtain ⟨h,hh,hh'⟩ := decoder b (1 + scale b p) v u
  let S := fun i j => {w | Fail a P Q u v g (φ i) (ψ j) w}
  let T := fun i j => {w | Fail b Q P v u h (ψ j) (φ i) w}
  have hS (i j) : MeasurableSet (S i j) := fail_meas _ _ _ _ _ hg _ _
  have hT (i j) : MeasurableSet (T i j) := fail_meas _ _ _ _ _ hh _ _
  have hu : Function.Injective u := Sum.inl_injective
  have hv : Function.Injective v := Sum.inr_injective
  have hu' (i) : m (u i) = layer c p i := rfl
  have hv' (i) : m (v i) = layer d q i := rfl
  obtain ⟨x,hx⟩ := selectBook (books m) S T hS hT he
    (fun i j => receiver hn hu hv (by simp [u,v]) hu' hv' hp hq hr hg hg' (φ i) (ψ j))
    (fun i j => receiver hn hv hu (by simp [u,v]) hv' hu' hq hp hs hh hh' (ψ j) (φ i))
  let E := fun i => clip P (raw u x (φ i))
  let F := fun j => clip Q (raw v x (ψ j))
  let G := fun y => Function.invFun φ (g (x,y)).1
  let H := fun y => Function.invFun ψ (h (x,y)).1
  have hG : Measurable G := (measurable_of_countable (Function.invFun φ)).comp
    (hg.comp measurable_prodMk_left).fst
  have hH : Measurable H := (measurable_of_countable (Function.invFun ψ)).comp
    (hh.comp measurable_prodMk_left).fst
  refine ⟨E,F,G,H,hG,hH,fun _ => clip_ok hP _,fun _ => clip_ok hQ _,?_⟩
  let f := fun i j (z w : Word n) =>
    if G (E i + a • F j + z) ≠ i ∨ H (b • E i + F j + w) ≠ j
    then ENNReal.ofReal (noise z * noise w) else 0
  apply hx (fun i j => ∫⁻ z, ∫⁻ w, f i j z w)
  intro i j
  apply joint _ _ ((hS i j).preimage measurable_prodMk_left)
    ((hT i j).preimage measurable_prodMk_left) (f i j)
  · intro z w
    unfold f
    split <;> simp
  · intro z w hz hw
    have h1 : (g (x,E i + a • F j + z)).1 = φ i := not_not.mp hz
    have h2 : (h (x,F j + b • E i + w)).1 = ψ j := not_not.mp hw
    simp only [f, G, H, add_comm (b • E i) (F j), h1, h2,
      Function.leftInverse_invFun φ.injective i, Function.leftInverse_invFun ψ.injective j,
      ne_eq, not_true_eq_false, or_self, if_false]

lemma achieve {K : Type} [Fintype K] {w : K → ℝ} (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    {a b P Q r s x y : ℝ} {c p d q : K → ℝ≥0}
    (hP : 0 < P) (hQ : 0 < Q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hp : avg w (c+p) < P) (hq : avg w (d+q) < Q)
    (ha : region w a c p d q r x y) (hb : region w b d q c p s y x) :
    InGaussianICAchievable a b P Q r s := by
  obtain ⟨t,ht⟩ := schedule w hw hsum
  refine ⟨hr,hs,fun ε he => ?_⟩
  have hε : 0 < ε/28 := by positivity
  apply eventually_atTop.1
  filter_upwards [eventually_gt_atTop 0, budgets ht hε hp, budgets ht hε hq,
    ready ht hε hb.1 ha, ready ht hε ha.1 hb] with n hn h1 h2 h3 h4
  have nz (z) : NeZero (size z n) := ⟨(size_pos z n).ne'⟩
  have nm (z) : NeZero (msgs z n) := ⟨ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))⟩
  have : NeZero (msgs r n) := nm r
  have : NeZero (msgs s n) := nm s
  have : NeZero (size x n) := nz x
  have : NeZero (size y n) := nz y
  have : NeZero (size (r-x) n) := nz _
  have : NeZero (size (s-y) n) := nz _
  exact code (M := msgs r n) (L := msgs s n) hn hP hQ he (embed r x n).some (embed s y n).some h1 h2 h3 h4

end

/- Preserve all strict inequalities under a common positive perturbation of the powers. -/
section

def gain (a q x : ℝ) := (1 / 2 : ℝ) * log2 (1 + x / (1 + a^2*q))

def phase (a b c p d q : ℝ) : Fin 9 → ℝ :=
  let A := gain a q
  let B := gain b p
  ![-(c+p), -(d+q), A (c+p), B (d+q),
    A (c+p+a^2*d) + B q, A p + B (d+q+b^2*c),
    A (p+a^2*d) + B (q+b^2*c),
    A (c+p+a^2*d) + A p + B (q+b^2*c),
    B (d+q+b^2*c) + B q + A (p+a^2*d)]

lemma gainCont {x : ℝ → ℝ} {a q : ℝ} (hq : 0 ≤ q)
    (hx : ContinuousAt x 0) (h : 0 ≤ x 0) :
    ContinuousAt (fun t => gain a (q+t) (x t)) 0 := by
  unfold gain log2
  fun_prop (disch := first | positivity | simp only [add_zero]; positivity)

lemma phaseCont {a b c p d q : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) (hd : 0 ≤ d) (hq : 0 ≤ q)
    (j : Fin 9) : ContinuousAt (fun t => phase a b (c+t) (p+t) (d+t) (q+t) j) 0 := by
  have ha (x : ℝ → ℝ) := gainCont (x := x) (a := a) hq
  have hb (x : ℝ → ℝ) := gainCont (x := x) (a := b) hp
  have a1 := ha (fun t => c+t+(p+t)) (by fun_prop) (by positivity)
  have a2 := ha (fun t => p+t) (by fun_prop) (by positivity)
  have a3 := ha (fun t => p+t+a^2*(d+t)) (by fun_prop) (by positivity)
  have a4 := ha (fun t => c+t+(p+t)+a^2*(d+t)) (by fun_prop) (by positivity)
  have b1 := hb (fun t => d+t+(q+t)) (by fun_prop) (by positivity)
  have b2 := hb (fun t => q+t) (by fun_prop) (by positivity)
  have b3 := hb (fun t => q+t+b^2*(c+t)) (by fun_prop) (by positivity)
  have b4 := hb (fun t => d+t+(q+t)+b^2*(c+t)) (by fun_prop) (by positivity)
  fin_cases j
  · exact (show ContinuousAt (fun t => -(c+t+(p+t))) 0 by fun_prop)
  · exact (show ContinuousAt (fun t => -(d+t+(q+t))) 0 by fun_prop)
  · exact a1
  · exact b1
  · exact a4.add b2
  · exact a2.add b4
  · exact a3.add b3
  · exact (a4.add a2).add b3
  · exact (b4.add b2).add a3

variable {K : Type} [Fintype K] {w : K → ℝ}

lemma perturb {a b : ℝ} {c p d q : K → ℝ} {X : Fin 9 → ℝ}
    (hn : ∀ i, 0 ≤ c i ∧ 0 ≤ p i ∧ 0 ≤ d i ∧ 0 ≤ q i)
    (h : ∀ j, X j < ∑ i, w i * phase a b (c i) (p i) (d i) (q i) j) :
    ∃ c p d q : K → ℝ≥0, (∀ i, 0 < p i) ∧ (∀ i, 0 < q i) ∧
      ∀ j, X j < ∑ i, w i * phase a b (c i) (p i) (d i) (q i) j := by
  let f := fun t j => ∑ i, w i * phase a b (c i+t) (p i+t) (d i+t) (q i+t) j
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, X j < f t j := by
    apply eventually_all.mpr
    intro j
    have ht : ContinuousAt (fun t => f t j) 0 := by
      unfold ContinuousAt f
      apply tendsto_finsetSum
      intro i _
      obtain ⟨hc,hp,hd,hq⟩ := hn i
      exact continuousAt_const.mul (phaseCont hc hp hd hq j)
    exact ht.eventually (lt_mem_nhds (show X j < f 0 j by simpa [f] using h j))
  obtain ⟨t, ht, hlt⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  change 0 < t at ht
  exact ⟨fun i => ⟨c i+t, add_nonneg (hn i).1 ht.le⟩,
    fun i => ⟨p i+t, add_nonneg (hn i).2.1 ht.le⟩,
    fun i => ⟨d i+t, add_nonneg (hn i).2.2.1 ht.le⟩,
    fun i => ⟨q i+t, add_nonneg (hn i).2.2.2 ht.le⟩,
    fun i => add_pos_of_nonneg_of_pos (hn i).2.1 ht,
    fun i => add_pos_of_nonneg_of_pos (hn i).2.2.2 ht, hlt⟩

omit [Fintype K] in
lemma scale_val (a : ℝ) (v : K → ℝ≥0) (i : K) :
    (scale a v i : ℝ) = a^2 * (v i : ℝ) := rfl

lemma bits_eq (a : ℝ) (q x : K → ℝ≥0) :
    bits w (1 + scale a q) (1 + scale a q + x) =
      ∑ i, w i * gain a (q i) (x i) := by
  unfold bits cap gain log2
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.one_apply, NNReal.coe_add, NNReal.coe_one, scale_val]
  rw [add_div, div_self (by positivity : (1 + a^2*(q i : ℝ)) ≠ 0)]
  ring

lemma bits_pos [Nonempty K] (hw : ∀ i, 0 < w i) {N p : K → ℝ≥0}
    (hn : ∀ i, 0 < N i) (hp : ∀ i, 0 < p i) : 0 < bits w N (N+p) := by
  refine div_pos (Finset.sum_pos (fun i _ => mul_pos (hw i) ?_) Finset.univ_nonempty)
    (Real.log_pos (by norm_num))
  apply half_pos
  apply Real.log_pos
  rw [one_lt_div (show 0 < (N i : ℝ) from hn i), Pi.add_apply, NNReal.coe_add]
  exact lt_add_of_pos_right _ (hp i)

lemma bits_inc (hw : ∀ i, 0 < w i) {N p : K → ℝ≥0}
    (hn : ∀ i, 0 < N i) (d : K → ℝ≥0) : bits w N (N+p) ≤ bits w N (N+p+d) := by
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i).le
  unfold cap
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have h : 0 < (N i : ℝ) := hn i
  simp only [Pi.add_apply, NNReal.coe_add]
  exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by simp) h.le)

end

/- Read the nine coordinates using the same phase distribution at both receivers. -/
section

variable {K : Type} [Fintype K] {w : K → ℝ}

lemma bits_extra (a : ℝ) (q x d : K → ℝ≥0) :
    bits w (1 + scale a q) (1 + scale a q + x + scale a d) =
      ∑ i, w i * gain a (q i) (x i + a^2 * (d i : ℝ)) := by
  rw [add_assoc (1 + scale a q), bits_eq]
  simp only [Pi.add_apply, NNReal.coe_add, scale_val]

lemma fromPhase {a b P Q r s : ℝ} {c p d q : K → ℝ≥0}
    (hP : 0 < P) (hQ : 0 < Q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (h : ∀ j, (![-P, -Q, r, s, r+s, r+s, r+s, 2*r+s, r+2*s] : Fin 9 → ℝ) j <
      ∑ i, w i * phase a b (c i) (p i) (d i) (q i) j) :
    InGaussianICAchievable a b P Q r s := by
  have : Nonempty K := by
    by_contra! he
    simp at hsum
  have ha (i) : 0 < (1 + scale a q) i := add_pos_of_pos_of_nonneg one_pos zero_le
  have hb (i) : 0 < (1 + scale b p) i := add_pos_of_pos_of_nonneg one_pos zero_le
  have h1 : avg w (c+p) < P := by
    have hh := h 0
    change -P < ∑ i, w i * -((c i : ℝ) + p i) at hh
    simpa only [avg, Pi.add_apply, NNReal.coe_add, mul_neg, Finset.sum_neg_distrib,
      neg_lt_neg_iff] using hh
  have h2 : avg w (d+q) < Q := by
    have hh := h 1
    change -Q < ∑ i, w i * -((d i : ℝ) + q i) at hh
    simpa only [avg, Pi.add_apply, NNReal.coe_add, mul_neg, Finset.sum_neg_distrib,
      neg_lt_neg_iff] using hh
  suffices ∃ x y, region w a c p d q r x y ∧ region w b d q c p s y x by
    obtain ⟨x,y,hx,hy⟩ := this
    exact achieve hw hsum hP hQ hr hs h1 h2 hx hy
  refine splitRates hr hs (bits_pos hw ha hp) (bits_pos hw hb hq)
    (bits_inc hw ha (scale a d)) (bits_inc hw hb (scale b c))
    (bits_inc (p := c+p) hw ha (scale a d)) (bits_inc (p := d+q) hw hb (scale b c))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [bits_extra, bits_eq, Pi.add_apply, NNReal.coe_add]
  · simpa [phase] using h 2
  · simpa [phase] using h 3
  · simpa [phase, mul_add, Finset.sum_add_distrib] using h 4
  · simpa [phase, mul_add, Finset.sum_add_distrib] using h 5
  · simpa [phase, mul_add, Finset.sum_add_distrib] using h 6
  · simpa [phase, mul_add, Finset.sum_add_distrib] using h 7
  · simpa [phase, mul_add, Finset.sum_add_distrib] using h 8

end

def phaseSet (a b : ℝ) : Set (Fin 9 → ℝ) :=
  {v | ∃ c p d q : ℝ, 0 ≤ c ∧ 0 ≤ p ∧ 0 ≤ d ∧ 0 ≤ q ∧ phase a b c p d q = v}

def target (P Q r s : ℝ) : Fin 9 → ℝ :=
  ![-P, -Q, r, s, r+s, r+s, r+s, 2*r+s, r+2*s]

lemma strictAchievable {a b P Q r s : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) {y : Fin 9 → ℝ} (hy : y ∈ convexHull ℝ (phaseSet a b))
    (hlt : ∀ i, target P Q r s i < y i) : InGaussianICAchievable a b P Q r s := by
  obtain ⟨K,inst,z,w,hz,_,hw,hsum,he⟩ := eq_pos_convex_span_of_mem_convexHull hy
  choose c p d q hn using fun i => hz (Set.mem_range_self i)
  have hcoord (j) : target P Q r s j < ∑ i, w i * phase a b (c i) (p i) (d i) (q i) j := by
    have hz' (i) : phase a b (c i) (p i) (d i) (q i) = z i := (hn i).2.2.2.2
    simp_rw [hz']
    rw [← he] at hlt
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hlt j
  obtain ⟨c',p',d',q',hp,hq,h'⟩ := perturb
    (fun i => ⟨(hn i).1,(hn i).2.1,(hn i).2.2.1,(hn i).2.2.2.1⟩) hcoord
  exact fromPhase hP hQ hr hs hw hsum hp hq h'

/- Half of each power budget gives strict slack at the origin. -/
lemma basePhase (a b P Q : ℝ) (hp : 0 < P) (hq : 0 < Q) :
    ∃ w ∈ phaseSet a b, ∀ i, target P Q 0 0 i < w i := by
  have hcap (x y g : ℝ) (hx : 0 < x) (hy : 0 < y) :
      0 < gain g (y/2) (x/2) := by
    unfold gain log2
    have hlog := Real.log_pos (show 1 < 1 + x / 2 / (1 + g ^ 2 * (y / 2)) from
      lt_add_of_pos_right _ (by positivity))
    exact mul_pos (by norm_num) (div_pos hlog (Real.log_pos (by norm_num)))
  have hA := hcap P Q a hp hq
  have hB := hcap Q P b hq hp
  refine ⟨phase a b 0 (P/2) 0 (Q/2),
    ⟨0, P/2, 0, Q/2, le_rfl, by positivity, le_rfl, by positivity, rfl⟩, ?_⟩
  intro i
  fin_cases i <;> simp [target, phase] <;> linarith

/- Use the same time-sharing weights in all nine coordinates. -/
lemma hkToHull {a b P Q r s : ℝ} (hh : InGaussianHKRegion a b P Q r s) :
    ∃ y ∈ convexHull ℝ (phaseSet a b), target P Q r s ≤ y := by
  obtain ⟨_, _, m, w, c, p, d, q, hw, he, hn, hP, hQ, h⟩ := hh
  let v := fun i => phase a b (c i) (p i) (d i) (q i)
  have hv (i : Fin m) : v i ∈ phaseSet a b :=
    ⟨c i, p i, d i, q i, (hn i).1, (hn i).2.1, (hn i).2.2.1, (hn i).2.2.2, rfl⟩
  refine ⟨∑ i, w i • v i, (convex_convexHull ℝ (phaseSet a b)).sum_mem (fun i _ => hw i) he
    (fun i _ => subset_convexHull ℝ (phaseSet a b) (hv i)), ?_⟩
  dsimp only at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  intro j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  fin_cases j
  · change -P ≤ ∑ i, w i * -(c i + p i)
    simpa only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] using hP
  · change -Q ≤ ∑ i, w i * -(d i + q i)
    simpa only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] using hQ
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆
  · exact h₇

lemma hkClosure {a b P Q r s : ℝ} (hp : 0 < P) (hq : 0 < Q)
    (hh : InGaussianHKRegion a b P Q r s) :
    (r,s) ∈ closure {p : ℝ × ℝ | InGaussianICAchievable a b P Q p.1 p.2} := by
  obtain ⟨y, hy, hxy⟩ := hkToHull hh
  obtain ⟨w, hw, hw0⟩ := basePhase a b P Q hp hq
  have hlim : Tendsto (fun t : ℝ => ((1-t)*r, (1-t)*s)) (𝓝[>] 0) (𝓝 (r,s)) := by
    have hc : Continuous (fun t : ℝ => ((1-t)*r, (1-t)*s)) := by fun_prop
    simpa using hc.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  apply mem_closure_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t h
  have hnn := (sub_pos.mpr h.2).le
  have hmix := convex_convexHull ℝ (phaseSet a b) (subset_convexHull ℝ _ hw) hy
    h.1.le hnn (by ring)
  refine strictAchievable hp hq (mul_nonneg hnn hh.1) (mul_nonneg hnn hh.2.1) hmix ?_
  have he : target P Q ((1-t)*r) ((1-t)*s) =
      t • target P Q 0 0 + (1-t) • target P Q r s := by
    ext i
    fin_cases i <;> simp [target] <;> ring
  rw [he]
  intro i
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hw0 i) h.1)
    (mul_le_mul_of_nonneg_left (hxy i) hnn)

end HK

theorem OMA.solution : OMA.R_itp_gaussian_interference_channel_R3.H1 := by
  rintro a b P Q ha hb hp hq ⟨r,s⟩ h
  refine closure_mono ?_ (HK.hkClosure hp hq h)
  intro q hq'
  exact (OMA.R_itp_gaussian_interference_channel_R3.grid_iff a b P Q q.1 q.2 ha hb).mp hq'

end
