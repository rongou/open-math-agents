import OMAStatements.S_mo_391248

/-!
# From spherical moments to the spectrum

Rotation invariance determines the even moments of a coordinate. Polarization
gives the triangular action of every monomial kernel on zonal powers. Removing
lower degrees gives a monic polynomial, a nonzero harmonic and an orthogonal
projection in each degree. A finite basis and the projection diagonal give its
rank. Uniform Bernstein approximation gives the analytic formula. Duality with
integrable functions and the projections identify all nonzero eigenspaces.

Absolute convergence of the binomial and exponential series justifies summing
the signed eigenvalues against their multiplicities even above exponent two.
For exponents up to two a power expansion with nonnegative coefficients gives
positivity. Above two, three nearby points with weights 1,-2,1 give a negative
Gram form. The absolutely convergent projection expansion forces a negative
operator eigenvalue. Credit and sources are in the accompanying statement.
-/

noncomputable section
namespace OMA.S_mo_391248

section
open MeasureTheory Set Metric
open scoped Pointwise ENNReal InnerProductSpace
instance (d : ℕ) : IsProbabilityMeasure (uniform d) := by
  constructor
  have hn : surface d univ ≠ 0 := fun h => (Measure.toSphere_ne_zero (volume : Measure (Space d))) (Measure.measure_univ_eq_zero.mp h)
  have hf : surface d univ ≠ ⊤ := measure_ne_top (volume : Measure (Space d)).toSphere _
  simp [uniform,Measure.smul_apply,ENNReal.inv_mul_cancel hn hf]

theorem unit_norm {d : ℕ} (y : S d) : ‖(y:Space d)‖ = 1 := by simpa using y.property

def rotate {d : ℕ} (U : Space d ≃ₗᵢ[ℝ] Space d) (y : S d) : S d :=
  ⟨U y, by simpa [mem_sphere_zero_iff_norm] using unit_norm y⟩

theorem continuous_rotate {d : ℕ} (U : Space d ≃ₗᵢ[ℝ] Space d) : Continuous (rotate U) :=
  (U.continuous.comp continuous_subtype_val).subtype_mk _

theorem rotate_preserves {d : ℕ} (U : Space d ≃ₗᵢ[ℝ] Space d) :
    MeasurePreserving (rotate U) (uniform d) (uniform d) := by
  have hm := (continuous_rotate U).measurable
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,uniform,Measure.smul_apply,Measure.smul_apply]
  congr 1
  rw [surface,Measure.toSphere_apply' _ (hm hs),Measure.toSphere_apply' _ hs]
  congr 1
  let cone := fun t : Set (S d) => Ioo (0:ℝ) 1 • ((Subtype.val : S d → Space d) '' t)
  have he : cone (rotate U ⁻¹' s) = U ⁻¹' cone s := by
    ext x
    constructor
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨r,hr,_,⟨rotate U y,hy,rfl⟩,by simp [rotate]⟩
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,heq⟩
      refine ⟨r,hr,_,⟨rotate U.symm y,?_,rfl⟩,?_⟩
      · change rotate U (rotate U.symm y) ∈ s
        simpa [rotate] using hy
      · apply U.injective
        simpa [rotate] using heq
  change volume (cone (rotate U ⁻¹' s)) = volume (cone s)
  rw [he]
  exact (U.toHomeomorph.measurableEmbedding.map_apply (μ:=volume) (cone s)).symm.trans
    (congrArg (fun m : Measure (Space d) => m (cone s)) U.measurePreserving.map_eq)

def powerMoment {d : ℕ} (v : Space d) (n : ℕ) : ℝ :=
  ∫ y : S d, (inner ℝ v (y : Space d))^n ∂uniform d

theorem moment_rotate {d : ℕ} (U : Space d ≃ₗᵢ[ℝ] Space d) (v : Space d) (n : ℕ) :
    powerMoment (U v) n = powerMoment v n := by
  have hf : Continuous (fun y : S d => (inner ℝ (U v) (y:Space d))^n) := by fun_prop
  calc
    _ = ∫ y : S d, (inner ℝ (U v) (y:Space d))^n ∂(Measure.map (rotate U) (uniform d)) := by
      rw [(rotate_preserves U).map_eq]; rfl
    _ = _ := by
      rw [integral_map (continuous_rotate U).measurable.aemeasurable hf.aestronglyMeasurable]
      simp only [powerMoment,rotate,LinearIsometryEquiv.inner_map_map]
end

section
open MeasureTheory Set Metric
open scoped InnerProductSpace
open Polynomial
def axis {d : ℕ} (i : Fin (d+2)) : Space d := EuclideanSpace.single i 1

theorem norm_axis {d : ℕ} (i : Fin (d+2)) : ‖axis i‖ = 1 := by simp [axis]

theorem axis_inner {d : ℕ} (i : Fin (d+2)) (v : Space d) : inner ℝ (axis i) v = v i := by
  simp [axis,EuclideanSpace.inner_single_left]

theorem axis_pair {d : ℕ} (i j : Fin (d+2)) : inner ℝ (axis i) (axis j) = if i=j then 1 else 0 := by
  rw [axis_inner]
  exact EuclideanSpace.single_apply j (1:ℝ) i

def marginal (d n : ℕ) := powerMoment (axis (0:Fin (d+2))) n

theorem moment_equal_norm {d : ℕ} (u v : Space d) (h : ‖u‖ = ‖v‖) (n : ℕ) :
    powerMoment u n = powerMoment v n := by
  let U := (ℝ ∙ (u-v))ᗮ.reflection
  have he : U u = v := Submodule.reflection_sub h
  rw [← he, moment_rotate]

theorem moment_smul {d : ℕ} (r : ℝ) (v : Space d) (n : ℕ) :
    powerMoment (r • v) n = r^n * powerMoment v n := by
  simp [powerMoment,real_inner_smul_left,mul_pow,integral_const_mul]

theorem moment_radial {d : ℕ} (v : Space d) (n : ℕ) :
    powerMoment v n = ‖v‖^n * marginal d n := by
  let u := axis (0 : Fin (d+2))
  have h : ‖v‖ = ‖‖v‖ • u‖ := by simp [u,norm_smul,norm_axis]
  exact (moment_equal_norm v _ h n).trans (moment_smul _ _ _)

theorem marginal_zero (d : ℕ) : marginal d 0 = 1 := by simp [marginal,powerMoment]

theorem moment_odd_vanish {d : ℕ} (v : Space d) (j : ℕ) :
    powerMoment v (2*j+1) = 0 := by
  have h := moment_equal_norm v ((-1:ℝ) • v) (by simp) (2*j+1)
  rw [moment_smul, pow_succ, pow_mul] at h
  norm_num at h
  linarith

def mixed {d : ℕ} (u v : Space d) (a b : ℕ) :=
  ∫ y : S d, (inner ℝ u (y:Space d))^a * (inner ℝ v (y:Space d))^b ∂uniform d

theorem compact_integrable {d : ℕ} {g : S d → ℝ} (hg : Continuous g) : Integrable g (uniform d) := by
  exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def linePoly {d : ℕ} (u v : Space d) (N : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (N+1), C ((N.choose k : ℝ) * mixed u v (N-k) k) * X^k

theorem linePoly_coeff {d : ℕ} (u v : Space d) (N k : ℕ) (h : k ≤ N) :
    (linePoly u v N).coeff k = (N.choose k : ℝ) * mixed u v (N-k) k := by
  simp only [linePoly,finsetSum_coeff,coeff_C_mul_X_pow]
  simp [Finset.mem_range,show k < N+1 by omega]

theorem linePoly_eval {d : ℕ} (u v : Space d) (N : ℕ) (t : ℝ) :
    (linePoly u v N).eval t = powerMoment (u+t • v) N := by
  simp only [linePoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,powerMoment]
  simp_rw [inner_add_left,real_inner_smul_left]
  let g := fun (k : ℕ) (y : S d) =>
    ((N.choose k:ℝ)*t^k)*((inner ℝ u (y:Space d))^(N-k)*(inner ℝ v (y:Space d))^k)
  have he (y : S d) : (inner ℝ u (y:Space d)+t*inner ℝ v (y:Space d))^N =
      ∑ k ∈ Finset.range (N+1), g k y := by
    rw [add_comm,add_pow]
    apply Finset.sum_congr rfl; intro k _
    dsimp [g]; rw [mul_pow]; ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _ => compact_integrable (by dsimp [g]; fun_prop))]
  apply Finset.sum_congr rfl; intro k _
  dsimp only [g]; rw [integral_const_mul]
  unfold mixed; ring

theorem line_even {d : ℕ} (u v : Space d) (m : ℕ) :
    linePoly u v (2*m) = C (marginal d (2*m)) *
      (C (‖u‖^2)+C (2*inner ℝ u v)*X+C (‖v‖^2)*X^2)^m := by
  apply Polynomial.funext
  intro t
  simp only [linePoly_eval,moment_radial,eval_mul,eval_C,eval_pow,eval_add,eval_X,pow_mul]
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem line_odd {d : ℕ} (u v : Space d) (m : ℕ) : linePoly u v (2*m+1) = 0 := by
  apply Polynomial.funext
  intro t
  simp [linePoly_eval,moment_odd_vanish]
end

section
open Set MeasureTheory Polynomial
open scoped InnerProductSpace
theorem quadratic_coeff (n : ℕ) : (((1 + X^2 : ℝ[X])^(n+1)).coeff 2) = n+1 := by
  have he : (1 + X^2 : ℝ[X])^(n+1) =
      ∑ i ∈ Finset.range (n+2), C (((n+1).choose i):ℝ) * X^(2*i) := by
    rw [add_comm,add_pow]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [one_pow,mul_one,map_natCast,pow_mul]; ring
  rw [he,finsetSum_coeff, Finset.sum_eq_single 1]
  · rw [coeff_C_mul_X_pow]; simp
  · intro b _ hb
    rw [coeff_C_mul_X_pow,if_neg (by omega)]
  · simp

theorem orth_second {d : ℕ} (i j : Fin (d+2)) (hij : i ≠ j) (n : ℕ) :
    (2*(n:ℝ)+1) * mixed (axis i) (axis j) (2*n) 2 = marginal d (2*(n+1)) := by
  have h := congrArg (fun p : ℝ[X] => p.coeff 2) (line_even (axis i) (axis j) (n+1))
  rw [linePoly_coeff _ _ _ _ (by omega),coeff_C_mul] at h
  simp only [norm_axis,one_pow,map_one,axis_pair,if_neg hij,mul_zero,map_zero,zero_mul,add_zero,one_mul,
    quadratic_coeff,show 2*(n+1)-2=2*n by omega] at h
  rw [Nat.cast_choose_two] at h
  push_cast at h
  apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
  nlinarith only [h]

theorem marginal_step (d n : ℕ) :
    ((d+2:ℕ)+2*(n:ℝ))*marginal d (2*(n+1)) = (2*(n:ℝ)+1)*marginal d (2*n) := by
  let u := axis (0:Fin (d+2))
  have he : (∑ i : Fin (d+2), mixed u (axis i) (2*n) 2) = marginal d (2*n) := by
    unfold mixed
    rw [← integral_finsetSum _ (fun i _ => compact_integrable (by fun_prop))]
    unfold marginal powerMoment
    apply integral_congr_ae
    filter_upwards with y
    rw [← Finset.mul_sum]
    have hy : ∑ i : Fin (d+2), (inner ℝ (axis i) (y:Space d))^2 = 1 := by
      simp only [axis_inner]
      have hy := PiLp.norm_sq_eq_of_L2 (fun _ : Fin (d+2) => ℝ) (y:Space d)
      simpa [unit_norm,Real.norm_eq_abs,sq_abs] using hy.symm
    rw [hy,mul_one]
  have hd : mixed u (axis 0) (2*n) 2 = marginal d (2*(n+1)) := by
    unfold mixed marginal powerMoment
    simp_rw [show 2*(n+1)=2*n+2 by omega,pow_add]; rfl
  have hid (i : Fin (d+2)) : (2*(n:ℝ)+1)*mixed u (axis i) (2*n) 2 =
      marginal d (2*(n+1)) + if i=0 then 2*n*marginal d (2*(n+1)) else 0 := by
    by_cases h : i=0
    · subst i; rw [hd,if_pos rfl]; ring
    · rw [if_neg h,add_zero]; exact orth_second 0 i (Ne.symm h) n
  rw [← he,Finset.mul_sum]
  simp_rw [hid, Finset.sum_add_distrib]
  simp; push_cast; ring

theorem marginal_even (d n : ℕ) : marginal d (2*n) = evenMoment d n := by
  induction n with
  | zero => simp [evenMoment,marginal_zero]
  | succ n ih =>
    rw [evenMoment,eq_div_iff (by positivity)]
    have h := marginal_step d n
    push_cast at h
    rw [ih] at h
    linarith only [h]
end

section
open Set Metric Filter
open scoped Topology InnerProductSpace
def height (t : ℝ) := Real.sqrt (1-t^2/4)
def ratio (t : ℝ) := 2*height t

theorem height_sq {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    height t ^ 2 = 1-t^2/4 := by
  apply Real.sq_sqrt; nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')]

def pairVec (d : ℕ) (a b : ℝ) : Space d := a • axis (0:Fin (d+2)) + b • axis (1:Fin (d+2))

theorem pairVec_norm (d : ℕ) (a b : ℝ) : ‖pairVec d a b‖^2 = a^2+b^2 := by
  have hn : (0:Fin (d+2)) ≠ 1 := by
    intro h; have h' := congrArg Fin.val h
    simpa [Fin.val_one'] using h'
  simp [pairVec,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,axis_pair,hn,norm_smul,
    norm_axis,Real.norm_eq_abs,sq_abs]

theorem pairVec_sub (d : ℕ) (a b e f : ℝ) :
    pairVec d a b - pairVec d e f = pairVec d (a-e) (b-f) := by
  simp only [pairVec,sub_smul]; abel

def nearVec (d : ℕ) (t : ℝ) := pairVec d (1-t^2/2) (t*height t)

theorem near_unit (d : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖nearVec d t‖=1 ∧ ‖pairVec d (1-t^2/2) (-(t*height t))‖=1 := by
  have h := height_sq ht ht'
  have he : (1-t^2/2)^2 + (t*height t)^2 = 1 := by rw [mul_pow,h]; ring
  constructor <;> apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  · simpa [nearVec,pairVec_norm] using he
  · simpa [pairVec_norm] using he

theorem near_distance (d : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dist (nearVec d t) (pairVec d 1 0) = t ∧
    dist (pairVec d (1-t^2/2) (-(t*height t))) (pairVec d 1 0) = t ∧
    dist (nearVec d t) (pairVec d (1-t^2/2) (-(t*height t))) = t*ratio t := by
  have h := height_sq ht ht'
  have h₁ : (1-t^2/2-1)^2 + (t*height t)^2 = t^2 := by rw [mul_pow,h]; ring
  have h₂ : 0 ≤ t*ratio t := mul_nonneg ht (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  refine ⟨(sq_eq_sq₀ dist_nonneg ht).mp ?_,(sq_eq_sq₀ dist_nonneg ht).mp ?_,(sq_eq_sq₀ dist_nonneg h₂).mp ?_⟩
  · simpa [dist_eq_norm,nearVec,pairVec_sub,pairVec_norm] using h₁
  · simpa [dist_eq_norm,pairVec_sub,pairVec_norm] using h₁
  · rw [dist_eq_norm,nearVec,pairVec_sub,pairVec_norm]; unfold ratio; ring

theorem choose_small {c β : ℝ} (hc : 0 < c) (hβ : 2 < β) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    4*(1+c*(t*ratio t)^β)<(ratio t)^β := by
  have hpos : 0 < β := by linarith
  have h₂ : (4:ℝ) < (2:ℝ)^β := by
    convert Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hβ using 1 <;> norm_num
  have hr : Continuous ratio := by unfold ratio height; fun_prop
  have hL : Continuous (fun t : ℝ => 4*(1+c*(t*ratio t)^β)) := by fun_prop (disch := positivity)
  have hR : Continuous (fun t : ℝ => ratio t ^ β) := by fun_prop (disch := positivity)
  have he : (fun t : ℝ => 4*(1+c*(t*ratio t)^β)) 0 < (fun t : ℝ => ratio t^β) 0 := by
    simpa [ratio,height,Real.zero_rpow hpos.ne'] using h₂
  have ev := (hL.continuousAt.eventually_lt hR.continuousAt he).filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  obtain ⟨t,ht,hl⟩ := (ev.and (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1))).exists
  exact ⟨t,hl.1,hl.2,ht⟩

theorem scalar_negative {c β : ℝ} (hc : 0 < c) (hβ : 2 < β) :
    ∃ t : ℝ, 0<t ∧ t<1 ∧ 6 - 8*Real.exp (-c*t^β) + 2*Real.exp (-c*(t*ratio t)^β) < 0 := by
  obtain ⟨t,ht,ht',hin⟩ := choose_small hc hβ
  refine ⟨t,ht,ht',?_⟩
  let x := c*t^β
  let y := c*(t*ratio t)^β
  have hx : 0 < x := mul_pos hc (Real.rpow_pos_of_pos ht _)
  have hrat : 0 ≤ ratio t := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hy : 0 ≤ y := mul_nonneg hc.le (Real.rpow_nonneg (mul_nonneg ht.le hrat) _)
  have hxy : y=x*(ratio t)^β := by dsimp [y,x]; rw [Real.mul_rpow ht.le hrat]; ring
  have h1 := Real.add_one_le_exp (-x)
  have h2 := Real.add_one_le_exp y
  have h3 : Real.exp (-y) ≤ (1+y)⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (by linarith)
  have h4 : (1+y)⁻¹ < 1-4*x := by
    rw [inv_eq_one_div,div_lt_iff₀ (by positivity)]
    change 4*(1+y)<(ratio t)^β at hin
    have hh := mul_lt_mul_of_pos_left hin hx
    nlinarith only [hh,hxy]
  change 6 - 8*Real.exp _ + 2*Real.exp _ < 0
  rw [neg_mul,neg_mul]
  change 6 - 8*Real.exp (-x)+2*Real.exp (-y)<0
  linarith
end

section
open Metric
theorem negative_triple (d : ℕ) {c β : ℝ} (hc : 0<c) (hβ : 2<β) :
    ∃ p : Fin 3 → S d, ∃ w : Fin 3 → ℝ,
      (∑ i, ∑ j, w i*w j*kernel c β (p i) (p j)) < 0 := by
  obtain ⟨t,ht,ht',hn⟩ := scalar_negative hc hβ
  have hu := near_unit d ht.le ht'.le
  have hd := near_distance d ht.le ht'.le
  let x : S d := ⟨nearVec d t,by simpa using hu.1⟩
  let y : S d := ⟨pairVec d 1 0,by simp [pairVec,norm_axis]⟩
  let z : S d := ⟨pairVec d (1-t^2/2) (-(t*height t)),by simpa using hu.2⟩
  have hxy : kernel c β x y = Real.exp (-c*t^β) := by simp [kernel,x,y,hd.1]
  have hzy : kernel c β z y = Real.exp (-c*t^β) := by simp [kernel,z,y,hd.2.1]
  have hxz : kernel c β x z = Real.exp (-c*(t*ratio t)^β) := by simp [kernel,x,z,hd.2.2]
  have hr (a b : S d) : kernel c β a b = kernel c β b a := by rw [kernel,dist_comm,kernel]
  have hs (a : S d) : kernel c β a a = 1 := by simp [kernel,Real.zero_rpow (by linarith : β≠0)]
  refine ⟨![x,y,z],![(1:ℝ),-2,1],?_⟩
  simp only [Fin.sum_univ_three]
  change 1*1*kernel c β x x + 1*(-2)*kernel c β x y + 1*1*kernel c β x z +
    ((-2)*1*kernel c β y x + (-2)*(-2)*kernel c β y y + (-2)*1*kernel c β y z) +
    (1*1*kernel c β z x + 1*(-2)*kernel c β z y + 1*1*kernel c β z z) < 0
  rw [hs,hs,hs,hr y x,hr y z,hr z x,hxy,hzy,hxz]
  linarith only [hn]
end

section
open Polynomial Finset
open scoped InnerProductSpace
def term (m n j : ℕ) (b : ℝ) : ℝ :=
  (m.choose j:ℝ)*2^j * (if j≤n then ((1+C b*X^2 : ℝ[X])^(m-j)).coeff (n-j) else 0)

theorem term_top (m n : ℕ) (b : ℝ) : term m n n b = (m.choose n:ℝ)*2^n := by
  simp [term,coeff_zero_eq_eval_zero]

theorem quadratic_transfer (m n : ℕ) (z b : ℝ) :
    ((1+C (2*z)*X+C b*X^2 : ℝ[X])^m).coeff n =
      ∑ j ∈ range (n+1), term m n j b*z^j := by
  have h (j : ℕ) : (((C (2*z)*X)^j*(1+C b*X^2)^(m-j)* (m.choose j:ℝ[X])).coeff n) =
      term m n j b * z^j := by
    have he : (C (2*z)*X)^j*(1+C b*X^2)^(m-j)* (m.choose j:ℝ[X]) =
        C ((m.choose j:ℝ)*(2*z)^j) * ((1+C b*X^2)^(m-j)*X^j) := by
      simp only [mul_pow,map_mul,map_pow,map_natCast]; ring
    rw [he,coeff_C_mul,coeff_mul_X_pow']
    simp only [term,mul_pow]; ring
  rw [show (1+C (2*z)*X+C b*X^2:ℝ[X]) = C (2*z)*X+(1+C b*X^2) by ring,add_pow,finsetSum_coeff]
  simp_rw [h]
  let F := fun j => term m n j b * z^j
  change ∑ j ∈ range (m+1), F j = ∑ j ∈ range (n+1), F j
  rcases le_total m n with hmn|hnm
  · apply sum_subset (range_mono (by omega)) 
    intro j _ hj
    simp only [mem_range,not_lt] at hj
    simp [F,term,Nat.choose_eq_zero_of_lt (by omega : m<j)]
  · symm
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    simp only [mem_range,not_lt] at hj
    simp [F,term,show ¬j≤n by omega]

def transfer (d k n j : ℕ) (b : ℝ) : ℝ :=
  if (k+n)%2=0 then
    evenMoment d ((k+n)/2) * term ((k+n)/2) n j b / ((k+n).choose n:ℝ)
  else 0

theorem transfer_top (d k n : ℕ) (b : ℝ) : transfer d k n n b = monomialEigen d k n := by
  simp only [transfer,monomialEigen,term_top]; split_ifs <;> ring

theorem power_transfer {d : ℕ} {u : Space d} (hu : ‖u‖=1) (v : Space d) (k n : ℕ) :
    mixed u v k n = ∑ j ∈ range (n+1), transfer d k n j (‖v‖^2) * (inner ℝ u v)^j := by
  have hb : ((k+n).choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : n≤k+n)).ne'
  have hco := linePoly_coeff u v (k+n) n (by omega)
  rw [Nat.add_sub_cancel] at hco
  by_cases he : (k+n)%2=0
  · let m := (k+n)/2
    have hm : k+n = 2*m := by dsimp [m]; omega
    have hp := line_even u v m
    rw [hu,one_pow,map_one,marginal_even,← hm] at hp
    rw [hp,coeff_C_mul,quadratic_transfer] at hco
    simp only [transfer,if_pos he]
    apply (mul_right_cancel₀ hb)
    rw [Finset.sum_mul]
    calc
      mixed u v k n * ((k+n).choose n : ℝ) =
        evenMoment d m * ∑ j ∈ range (n+1), term m n j (‖v‖^2)*(inner ℝ u v)^j := by linarith only [hco]
      _ = _ := by rw [Finset.mul_sum]; apply sum_congr rfl; intro j _; dsimp [m]; field_simp
  · have ho : k+n=2*((k+n)/2)+1 := by omega
    have hp := line_odd u v ((k+n)/2)
    rw [← ho] at hp
    rw [hp,coeff_zero] at hco
    simp [transfer,he,(mul_eq_zero.mp hco.symm).resolve_left hb]
end

section
open MeasureTheory Finset
open scoped InnerProductSpace
theorem dot_comm {d : ℕ} (x y : S d) : dot x y = dot y x := real_inner_comm _ _

theorem continuous_dot {d : ℕ} : Continuous (Function.uncurry (@dot d)) := by
  unfold Function.uncurry dot; fun_prop

def ridge {d : ℕ} (v : S d) (n : ℕ) : FunS d :=
  ⟨fun x => (dot x v)^n, by unfold dot; fun_prop⟩

def action {d : ℕ} (k : ℕ) (f : FunS d) : FunS d where
  toFun x := ∫ y, (dot x y)^k * f y ∂uniform d
  continuous_toFun := by
    let F := fun (x y : S d) => (dot x y)^k * f y
    have hf : Continuous F.uncurry := by dsimp [F,Function.uncurry,dot]; fun_prop
    simpa [F] using continuous_parametric_integral_of_continuous (μ:=uniform d) hf
      (isCompact_univ : IsCompact (Set.univ : Set (S d)))

def op {d : ℕ} (k : ℕ) : FunS d →ₗ[ℝ] FunS d where
  toFun := action k
  map_add' f g := by
    ext x
    change (∫ y, (dot x y)^k * (f y + g y) ∂uniform d) = _ + _
    simp_rw [mul_add]; rw [integral_add]
    · rfl
    all_goals apply compact_integrable; unfold dot; fun_prop
  map_smul' c f := by
    ext x
    change (∫ y, (dot x y)^k * (c * f y) ∂uniform d) = c * _
    simp_rw [mul_left_comm _ c]; rw [integral_const_mul]; rfl

theorem op_apply {d : ℕ} (k : ℕ) (f : FunS d) (x : S d) :
    op k f x = ∫ y, (dot x y)^k * f y ∂uniform d := rfl

theorem mixed_unit {d : ℕ} (x v : S d) (k n : ℕ) :
    mixed (x:Space d) (v:Space d) k n =
      ∑ j ∈ range (n+1), transfer d k n j 1 * dot x v ^ j := by
  simpa only [unit_norm,one_pow,dot] using power_transfer (unit_norm x) (v:Space d) k n

theorem mixed_swap_axes {d : ℕ} (x v : S d) (k n : ℕ) :
    mixed (x:Space d) (v:Space d) k n = mixed (v:Space d) (x:Space d) k n := by
  rw [mixed_unit,mixed_unit,dot_comm x v]

theorem mixed_swap_powers {d : ℕ} (x v : S d) (k n : ℕ) :
    mixed (x:Space d) (v:Space d) k n = mixed (x:Space d) (v:Space d) n k := by
  rw [mixed_swap_axes x v]
  unfold mixed
  apply integral_congr_ae
  filter_upwards with y
  exact mul_comm _ _

theorem op_twice {d : ℕ} (k n : ℕ) (f : FunS d) (x : S d) :
    op k (op n f) x = ∫ z : S d, mixed (x:Space d) (z:Space d) k n * f z ∂uniform d := by
  let F := fun (y z : S d) => (dot x y)^k*((dot y z)^n*f z)
  have hf : Continuous F.uncurry := by dsimp [Function.uncurry,F,dot]; fun_prop
  calc
    _ = ∫ y, (∫ z, F y z ∂uniform d) ∂uniform d := by
      simp only [op_apply,F,integral_const_mul]
    _ = ∫ z, (∫ y, F y z ∂uniform d) ∂uniform d :=
      integral_integral_swap (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [F,←mul_assoc,integral_mul_const,mixed,dot]
      congr 1
      apply integral_congr_ae
      filter_upwards with y
      rw [real_inner_comm (y:Space d) (z:Space d)]

theorem op_comm {d : ℕ} (k n : ℕ) (f : FunS d) : op k (op n f) = op n (op k f) := by
  ext x
  simp only [op_twice,mixed_swap_powers x _ k n]

theorem op_ridge {d : ℕ} (k n : ℕ) (v : S d) :
    op k (ridge v n) = ∑ j ∈ range (n+1), transfer d k n j 1 • ridge v j := by
  ext x
  rw [op_apply]
  simp only [ridge,ContinuousMap.coe_mk,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  rw [← mixed_unit]
  unfold mixed
  apply integral_congr_ae
  filter_upwards with y
  rw [dot_comm y v]; rfl
end

section
open Finset
theorem evenMoment_pos (d n : ℕ) : 0 < evenMoment d n := by
  induction n with
  | zero => simp [evenMoment]
  | succ n ih => rw [evenMoment]; positivity

theorem eigen_diag_pos (d n : ℕ) : 0 < monomialEigen d n n := by
  have hd := evenMoment_pos d n
  have hb : 0 < ((n+n).choose n : ℝ) := by exact_mod_cast Nat.choose_pos (show n ≤ n+n by omega)
  simp [monomialEigen,show (n+n)%2=0 by omega, show (n+n)/2=n by omega]
  positivity

/-- Successively remove all spherical polynomial degrees strictly below n. -/
def strip (d : ℕ) : ℕ → FunS d →ₗ[ℝ] FunS d
  | 0 => LinearMap.id
  | n+1 => (LinearMap.id - (monomialEigen d n n)⁻¹ • op n).comp (strip d n)

theorem strip_succ {d : ℕ} (n : ℕ) (f : FunS d) :
    strip d (n+1) f = strip d n f - (monomialEigen d n n)⁻¹ • op n (strip d n f) := rfl

theorem strip_comm {d : ℕ} (n k : ℕ) (f : FunS d) :
    op k (strip d n f) = strip d n (op k f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [strip_succ,strip_succ,map_sub,map_smul,op_comm k n,ih]

theorem strip_scalar_at {d : ℕ} (n k : ℕ) (v : S d)
    (h : ∀ j < n, strip d n (ridge v j) = 0) :
    op k (strip d n (ridge v n)) = monomialEigen d k n • strip d n (ridge v n) := by
  rw [strip_comm,op_ridge,sum_range_succ,map_add,map_sum,map_smul,transfer_top]
  have he : (∑ j ∈ range n, strip d n (transfer d k n j 1 • ridge v j)) = 0 := by
    apply sum_eq_zero
    intro j hj; rw [map_smul,h j (mem_range.mp hj),smul_zero]
  rw [he,zero_add]

theorem strip_kills {d : ℕ} (n : ℕ) (v : S d) : ∀ j < n, strip d n (ridge v j) = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|he
    · simp [strip_succ,ih j h]
    · subst j
      rw [strip_succ,strip_scalar_at n n v ih,smul_smul,inv_mul_cancel₀ (eigen_diag_pos d n).ne',one_smul,sub_self]

def harmonic {d : ℕ} (v : S d) (n : ℕ) := strip d n (ridge v n)

theorem harmonic_eigen {d : ℕ} (v : S d) (k n : ℕ) :
    op k (harmonic v n) = monomialEigen d k n • harmonic v n := strip_scalar_at n k v (strip_kills n v)
end

section
open MeasureTheory Finset Polynomial
open scoped InnerProductSpace
theorem op_ridge_dual {d : ℕ} (n m : ℕ) (v : S d) :
    op n (ridge v m) = ∑ j ∈ range (n+1), transfer d m n j 1 • ridge v j := by
  ext x
  rw [op_apply]
  simp only [ridge,ContinuousMap.coe_mk,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  rw [← mixed_unit, mixed_swap_powers x v m n]
  unfold mixed
  apply integral_congr_ae
  filter_upwards with y
  rw [dot_comm y v]; rfl

theorem strip_update {d : ℕ} (n m : ℕ) (v : S d) :
    strip d (n+1) (ridge v m) = strip d n (ridge v m) - weight d m n • harmonic v n := by
  rw [strip_succ,strip_comm,op_ridge_dual,sum_range_succ,map_add,map_sum,map_smul,transfer_top]
  have he : (∑ j ∈ range n, strip d n (transfer d m n j 1 • ridge v j)) = 0 := by
    apply sum_eq_zero
    intro j hj; rw [map_smul,strip_kills n v j (mem_range.mp hj),smul_zero]
  rw [he,zero_add,smul_smul]; rfl

theorem strip_profile {d : ℕ} (n : ℕ) (v x : S d) : ∀ m,
    strip d n (ridge v m) x = (profile d n m).eval (dot x v) := by
  induction n with
  | zero => intro m; simp [strip,profile,ridge]
  | succ n ih =>
    intro m
    rw [strip_update]
    simp [profile,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,harmonic,ih]

theorem profile_coeff_high (d n : ℕ) : ∀ m j, n ≤ j →
    (profile d n m).coeff j = if j=m then 1 else 0 := by
  induction n with
  | zero => intro m j _; simp [profile,coeff_X_pow,eq_comm]
  | succ n ih =>
    intro m j hj
    simp [profile,ih m j (by omega),ih n j (by omega), show j≠n by omega]

def north (d : ℕ) : S d := ⟨axis 0,by simpa using norm_axis (0:Fin (d+2))⟩

theorem north_range (d : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    ∃ x : S d, dot x (north d) = t := by
  have h : 0≤1-t^2 := by nlinarith [ht.1,ht.2,mul_nonneg (sub_nonneg.mpr ht.2) (show 0≤1+t by linarith [ht.1])]
  have hu : ‖pairVec d t (Real.sqrt (1-t^2))‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [pairVec_norm,Real.sq_sqrt h]; ring
  refine ⟨⟨_,by simpa using hu⟩,?_⟩
  change inner ℝ (pairVec d t _) (axis 0) = t
  rw [real_inner_comm,axis_inner]
  simp [pairVec,axis,EuclideanSpace.single_apply]

theorem north_harmonic_ne_zero (d n : ℕ) : harmonic (north d) n ≠ 0 := by
  intro hz
  let P := profile d n n
  have hp : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.Ioo_infinite (show (-1:ℝ)<1 by norm_num)).mono
    intro t ht
    obtain ⟨x,hx⟩ := north_range d (Set.Ioo_subset_Icc_self ht)
    change P.eval t=0
    rw [←hx]
    exact (strip_profile n (north d) x n).symm.trans (DFunLike.congr_fun hz x)
  have hc := profile_coeff_high d n n n le_rfl
  change P.coeff n = _ at hc
  simp [hp] at hc
end

section
open Finset Polynomial MeasureTheory
open scoped InnerProductSpace
def integralOp {d : ℕ} (F : ℝ → ℝ) (f : S d → ℝ) (x : S d) :=
  ∫ y : S d, F (dot x y) * f y ∂uniform d

theorem poly_on_harmonic {d : ℕ} (v x : S d) (n : ℕ) (P : ℝ[X]) :
    integralOp P.eval (harmonic v n) x = polyValue d n P * harmonic v n x := by
  unfold integralOp polyValue
  simp_rw [eval_eq_sum_range,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro i _
    rw [integral_const_mul]
    change P.coeff i * (op i (harmonic v n) x) = _
    rw [harmonic_eigen]; rfl
  · intro i _
    apply compact_integrable
    unfold dot; fun_prop

theorem monomialEigen_lt (d : ℕ) {k n : ℕ} (h : k<n) : monomialEigen d k n = 0 := by
  simp [monomialEigen,Nat.choose_eq_zero_of_lt (show (k+n)/2<n by omega)]

theorem profile_degree (d n : ℕ) : (profile d n n).natDegree = n := by
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj; simp [profile_coeff_high d n n j (by omega),show j≠n by omega]
  · apply Polynomial.le_natDegree_of_ne_zero
    simp [profile_coeff_high d n n n le_rfl]

theorem polyValue_self (d n : ℕ) : polyValue d n (profile d n n) = monomialEigen d n n := by
  rw [polyValue,profile_degree,sum_range_succ,profile_coeff_high d n n n le_rfl]
  simp only [ite_true,one_mul,add_eq_right]
  apply sum_eq_zero
  intro i hi
  rw [monomialEigen_lt d (mem_range.mp hi),mul_zero]

instance (d : ℕ) : (uniform d).IsOpenPosMeasure := by
  unfold uniform surface
  apply Measure.isOpenPosMeasure_smul
  exact ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)

theorem dot_self {d : ℕ} (x : S d) : dot x x = 1 := by simp [dot,real_inner_self_eq_norm_sq,unit_norm]

theorem profile_at_one_pos (d n : ℕ) : 0 < (profile d n n).eval 1 := by
  let v := north d
  have h := poly_on_harmonic v v n (profile d n n)
  rw [polyValue_self] at h
  have he (x : S d) : (profile d n n).eval (dot v x) = harmonic v n x := by
    rw [dot_comm]; exact (strip_profile n v x n).symm
  have h1 : harmonic v n v = (profile d n n).eval 1 := by rw [←dot_self v,he]
  unfold integralOp at h
  simp_rw [he,←sq,h1] at h
  have hn : ∃ x, harmonic v n x ≠ 0 := by
    by_contra! hh
    apply north_harmonic_ne_zero d n
    ext x
    exact hh x
  obtain ⟨x,hx⟩ := hn
  have hc : Continuous (fun y => (harmonic v n y)^2) := (harmonic v n).continuous.pow 2
  have hp := hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ:=uniform d)
    (HasCompactSupport.of_compactSpace _) (fun _ => sq_nonneg _) (x:=x) (pow_ne_zero _ hx)
  rw [h] at hp
  exact pos_of_mul_pos_right hp (eigen_diag_pos d n).le

theorem dot_mem {d : ℕ} (x y : S d) : dot x y ∈ Set.Icc (-1:ℝ) 1 := by
  have hh := abs_real_inner_le_norm (x:Space d) (y:Space d)
  simpa [dot,unit_norm,abs_le] using hh

/-- Integrate the profile against the zonal kernel and normalize it at the pole. -/
def eigenvalue (d n : ℕ) (F : ℝ → ℝ) :=
  integralOp F (harmonic (north d) n) (north d) / (profile d n n).eval 1

theorem harmonic_diag {d : ℕ} (v : S d) (n : ℕ) :
    harmonic v n v = (profile d n n).eval 1 := by
  simpa [harmonic,dot_self] using strip_profile n v v n

theorem eigenvalue_poly (d n : ℕ) (P : ℝ[X]) : eigenvalue d n P.eval = polyValue d n P := by
  rw [eigenvalue,poly_on_harmonic,harmonic_diag,mul_div_cancel_right₀ _ (profile_at_one_pos d n).ne']
end

section
open MeasureTheory Polynomial Finset Filter
open scoped Topology unitInterval InnerProductSpace
def sampleFunction (F : ℝ → ℝ) (hF : Continuous F) : C(I,ℝ) :=
  ⟨fun u => F (2*(u:ℝ)-1),by fun_prop⟩

def toUnit (t : ℝ) (h : t ∈ Set.Icc (-1:ℝ) 1) : I :=
  ⟨(1+t)/2,by constructor <;> linarith [h.1,h.2]⟩

theorem approx_eval (F : ℝ → ℝ) (hF : Continuous F) (N : ℕ) (t : ℝ)
    (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    (approximation F N).eval t = bernsteinApproximation N (sampleFunction F hF) (toUnit t ht) := by
  simp only [approximation,eval_finsetSum,eval_mul,eval_C,eval_comp,eval_add,eval_one,eval_X,
    bernsteinApproximation,ContinuousMap.sum_apply]
  apply sum_congr rfl; intro k _
  change _ = (bernsteinPolynomial ℝ N k).eval ((1+t)/2) * F _
  rw [mul_comm]; congr 2; ring

theorem integralOp_close {d : ℕ} (F G : ℝ → ℝ) (hF : Continuous F) (hG : Continuous G)
    (ε : ℝ) (hε : ∀ t ∈ Set.Icc (-1:ℝ) 1, |F t-G t| ≤ ε) (f : FunS d) (x : S d) :
    |integralOp F f x - integralOp G f x| ≤ ε*‖f‖ := by
  unfold integralOp
  rw [←integral_sub (compact_integrable (by unfold dot; fun_prop)) (compact_integrable (by unfold dot; fun_prop))]
  have hh : ∀ᵐ y ∂uniform d, ‖F (dot x y)*f y - G (dot x y)*f y‖ ≤ ε*‖f‖ := by
    filter_upwards with y
    rw [←sub_mul,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hε _ (dot_mem x y)) (f.norm_coe_le_norm y) (abs_nonneg _) ((abs_nonneg _).trans (hε _ (dot_mem x y)))
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hh

theorem approx_integralOp {d : ℕ} (F : ℝ → ℝ) (hF : Continuous F) (f : FunS d) (x : S d) :
    Tendsto (fun N => integralOp (approximation F N).eval f x) atTop (𝓝 (integralOp F f x)) := by
  let g := sampleFunction F hF
  have hh := bernsteinApproximation_uniform g
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (g := fun N => dist (bernsteinApproximation N g) g * ‖f‖) (fun _ => dist_nonneg)
  · intro N
    rw [Real.dist_eq]
    apply integralOp_close _ _ (approximation F N).continuous hF (dist (bernsteinApproximation N g) g)
    intro t ht
    rw [approx_eval F hF N t ht]
    have he : F t = g (toUnit t ht) := by
      dsimp [g,sampleFunction,toUnit]; congr 1; ring
    rw [he,dist_eq_norm]
    exact (bernsteinApproximation N g - g).norm_coe_le_norm _
  · simpa using (tendsto_iff_dist_tendsto_zero.mp hh).mul_const ‖f‖

theorem analytic_formula (d n : ℕ) (F : ℝ → ℝ) (hF : Continuous F) :
    Tendsto (fun N => polyValue d n (approximation F N)) atTop (𝓝 (eigenvalue d n F)) := by
  have h := (approx_integralOp F hF (harmonic (north d) n) (north d)).div_const ((profile d n n).eval 1)
  change Tendsto (fun N => eigenvalue d n (approximation F N).eval) atTop (𝓝 (eigenvalue d n F)) at h
  simpa only [eigenvalue_poly] using h

theorem zonal_eigen {d : ℕ} (v x : S d) (n : ℕ) (F : ℝ → ℝ) (hF : Continuous F) :
    integralOp F (harmonic v n) x = eigenvalue d n F * harmonic v n x := by
  have h := approx_integralOp F hF (harmonic v n) x
  simp only [poly_on_harmonic] at h
  exact tendsto_nhds_unique h ((analytic_formula d n F hF).mul_const _)

theorem continuous_chord (c : ℝ) {β : ℝ} (hβ : 0 < β) : Continuous (chord c β) := by
  unfold chord; fun_prop (disch := positivity)

theorem chord_dot {d : ℕ} (c β : ℝ) (x y : S d) : chord c β (dot x y) = kernel c β x y := by
  have h : 2-2*dot x y=dist (x:Space d) (y:Space d)^2 := by
    rw [dist_eq_norm,norm_sub_sq_real,unit_norm,unit_norm]; unfold dot; ring
  simp [chord,kernel,h,Real.sqrt_sq dist_nonneg]

theorem sphere_eigen {d : ℕ} (v x : S d) (n : ℕ) (c : ℝ) {β : ℝ} (hβ : 0<β) :
    (∫ y, kernel c β x y * harmonic v n y ∂uniform d) =
      eigenvalue d n (chord c β) * harmonic v n x := by
  simpa [integralOp,chord_dot] using zonal_eigen v x n _ (continuous_chord c hβ)
end

section
open MeasureTheory Polynomial Filter Finset
open scoped Topology
theorem sampled {F : ℝ → ℝ} (hF : Continuous F) {t : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    sampleFunction F hF (toUnit t ht) = F t := by
  dsimp [sampleFunction,toUnit]; congr 1; ring

theorem dot_bound {d : ℕ} (F : ℝ → ℝ) (hF : Continuous F) (x y : S d) :
    ‖F (dot x y)‖ ≤ ‖sampleFunction F hF‖ := by
  rw [←sampled hF (dot_mem x y)]
  exact ContinuousMap.norm_coe_le_norm _ _

theorem l1_product {d : ℕ} {f : S d → ℝ} (hf : Integrable f (uniform d)) (g : FunS d) :
    Integrable (fun y => g y*f y) (uniform d) :=
  hf.bdd_mul g.continuous.aestronglyMeasurable (.of_forall g.norm_coe_le_norm)

def pairing {d : ℕ} (f : S d → ℝ) (hf : Integrable f (uniform d)) : FunS d →ₗ[ℝ] ℝ where
  toFun g := ∫ y, g y*f y ∂uniform d
  map_add' g h := by
    change (∫ y, (g y+h y)*f y ∂uniform d) = _
    simp_rw [add_mul]; rw [integral_add (l1_product hf g) (l1_product hf h)]
  map_smul' c h := by
    change (∫ y, (c*h y)*f y ∂uniform d) = _
    simp_rw [mul_assoc]; rw [integral_const_mul]; rfl

def sectionMap {d : ℕ} (F : ℝ → ℝ) (hF : Continuous F) (x : S d) : FunS d :=
  ⟨fun y => F (dot x y), by unfold dot; fun_prop⟩

theorem approx_L1 {d : ℕ} (F : ℝ → ℝ) (hF : Continuous F) {f : S d → ℝ}
    (hf : Integrable f (uniform d)) (x : S d) :
    Tendsto (fun N => integralOp (approximation F N).eval f x) atTop (𝓝 (integralOp F f x)) := by
  let g := sampleFunction F hF
  let err := fun N => dist (bernsteinApproximation N g) g
  have hh := bernsteinApproximation_uniform g
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (g:=fun N => err N * ∫ y, ‖f y‖ ∂uniform d) (fun _ => dist_nonneg)
  · intro N
    let P := approximation F N
    have hb (y : S d) : |P.eval (dot x y)-F (dot x y)| ≤ err N := by
      rw [approx_eval F hF N _ (dot_mem x y),←sampled hF (dot_mem x y)]
      simpa [err,dist_eq_norm,Real.norm_eq_abs,g] using (bernsteinApproximation N g - g).norm_coe_le_norm (toUnit (dot x y) (dot_mem x y))
    have hp : Integrable (fun y => P.eval (dot x y)*f y) (uniform d) := l1_product hf (sectionMap P.eval P.continuous x)
    have hg : Integrable (fun y => F (dot x y)*f y) (uniform d) := l1_product hf (sectionMap F hF x)
    change |(∫ y, P.eval (dot x y)*f y ∂uniform d) - (∫ y, F (dot x y)*f y ∂uniform d)| ≤ _
    rw [←integral_sub hp hg,←integral_const_mul]
    rw [←Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (f := fun y => P.eval (dot x y)*f y - F (dot x y)*f y) (hf.norm.const_mul (err N))
    filter_upwards with y
    rw [←sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)
  · simpa [err] using (tendsto_iff_dist_tendsto_zero.mp hh).mul_const (∫ y, ‖f y‖ ∂uniform d)

theorem dual_integral {d : ℕ} (F : ℝ → ℝ) (hF : Continuous F) {f : S d → ℝ}
    (hf : Integrable f (uniform d)) (g : FunS d) :
    (∫ x, g x * integralOp F f x ∂uniform d) = ∫ y, integralOp F g y * f y ∂uniform d := by
  let μ := uniform d
  let G := fun (x y : S d) => g x * F (dot x y) * f y
  have hc : Continuous (fun p : S d × S d => g p.1 * F (dot p.1 p.2)) := by unfold dot; fun_prop
  have hs : Integrable (fun p : S d × S d => f p.2) (μ.prod μ) := ((memLp_one_iff_integrable.mpr hf).comp_snd μ).integrable le_rfl
  have hh : Integrable G.uncurry (μ.prod μ) := by
    apply hs.bdd_mul hc.aestronglyMeasurable
    exact .of_forall fun p => (norm_mul _ _).le.trans (mul_le_mul (g.norm_coe_le_norm _) (dot_bound F hF _ _) (norm_nonneg _) (norm_nonneg _))
  calc
    _ = ∫ x, ∫ y, G x y ∂μ ∂μ := by simp only [G,mul_assoc,integral_const_mul,μ,integralOp]
    _ = ∫ y, ∫ x, G x y ∂μ ∂μ := integral_integral_swap hh
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [G,integral_mul_const,integralOp]
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      rw [dot_comm x y,mul_comm]
end

section
open Polynomial Finset MeasureTheory Filter
open scoped Topology
theorem ridge_of_harmonic_orthogonal {d : ℕ} (L : FunS d →ₗ[ℝ] ℝ) (v : S d)
    (h : ∀ n, L (harmonic v n) = 0) : ∀ m, L (ridge v m) = 0 := by
  have hp (n : ℕ) : ∀ m, L (strip d n (ridge v m)) = L (ridge v m) := by
    induction n with
    | zero => intro m; rfl
    | succ n ih =>
      intro m; rw [strip_update,map_sub,map_smul,h,smul_zero,sub_zero,ih]
  intro m
  rw [←hp m m]
  exact h m

theorem polynomial_orthogonal {d : ℕ} {f : S d → ℝ} (hf : Integrable f (uniform d)) (x : S d)
    (h : ∀ m, pairing f hf (ridge x m)=0) (P : ℝ[X]) : integralOp P.eval f x = 0 := by
  have he : sectionMap P.eval P.continuous x =
      ∑ i ∈ range (P.natDegree+1), P.coeff i • ridge x i := by
    ext y
    simp only [sectionMap,ContinuousMap.coe_mk,ridge,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    rw [eval_eq_sum_range,dot_comm x y]
  change pairing f hf (sectionMap P.eval P.continuous x) = 0
  simp only [he,map_sum,map_smul,h,smul_zero,sum_const_zero]

/-- A nonzero eigenfunction with nonzero eigenvalue pairs nontrivially with a spherical harmonic. -/
theorem harmonic_detects {d : ℕ} {F : ℝ → ℝ} (hF : Continuous F) {f : S d → ℝ}
    (hf : Integrable f (uniform d)) (hn : ¬ f =ᵐ[uniform d] 0)
    {eig : ℝ} (hEig : eig ≠ 0) (he : ∀ᵐ x ∂uniform d, integralOp F f x = eig * f x) :
    ∃ v : S d, ∃ n : ℕ, pairing f hf (harmonic v n) ≠ 0 := by
  by_contra! hh
  have hzero (x : S d) : integralOp F f x = 0 := by
    have hp := approx_L1 F hF hf x
    have hz := polynomial_orthogonal hf x (ridge_of_harmonic_orthogonal _ x (hh x))
    simp only [hz] at hp
    exact tendsto_nhds_unique hp tendsto_const_nhds
  apply hn
  filter_upwards [he] with x hx
  exact (mul_eq_zero.mp ((hzero x).symm.trans hx).symm).resolve_left hEig

/-- All nonzero eigenvalues on L¹, hence also L², occur in the computed degree list. -/
theorem exhaustive {d : ℕ} {F : ℝ → ℝ} (hF : Continuous F) {f : S d → ℝ}
    (hf : Integrable f (uniform d)) (hn : ¬ f =ᵐ[uniform d] 0)
    {eig : ℝ} (hEig : eig ≠ 0) (he : ∀ᵐ x ∂uniform d, integralOp F f x = eig * f x) :
    ∃ n : ℕ, eig = eigenvalue d n F := by
  obtain ⟨v,n,hv⟩ := harmonic_detects hF hf hn hEig he
  refine ⟨n,?_⟩
  apply mul_right_cancel₀ hv
  have hd := dual_integral F hF hf (harmonic v n)
  have ha : (∫ x, harmonic v n x * integralOp F f x ∂uniform d) = eig * pairing f hf (harmonic v n) := by
    change _ = eig * ∫ x, harmonic v n x * f x ∂uniform d
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx,mul_left_comm]
  rw [ha] at hd
  simp only [zonal_eigen v _ n F hF,mul_assoc,integral_const_mul] at hd
  exact hd
end

section
open Finset Polynomial MeasureTheory
theorem harmonic_eval {d : ℕ} (v x : S d) (n : ℕ) :
    harmonic v n x = (profile d n n).eval (dot x v) := strip_profile n v x n

theorem polyValue_below (d : ℕ) {n : ℕ} (P : ℝ[X]) (h : P.natDegree<n) : polyValue d n P = 0 := by
  unfold polyValue; apply sum_eq_zero
  intro i hi; rw [monomialEigen_lt d (by simp only [mem_range] at hi; omega),mul_zero]

theorem profile_reciprocity (d n m : ℕ) :
    polyValue d n (profile d m m) * (profile d n n).eval 1 =
      polyValue d m (profile d n n) * (profile d m m).eval 1 := by
  let v := north d
  have a := poly_on_harmonic v v n (profile d m m)
  have b := poly_on_harmonic v v m (profile d n n)
  rw [harmonic_diag] at a b
  rw [←a,←b]; unfold integralOp
  apply integral_congr_ae
  filter_upwards with y
  rw [harmonic_eval,harmonic_eval,dot_comm v y,mul_comm]

theorem profile_delta (d n m : ℕ) : polyValue d n (profile d m m) =
    if m=n then monomialEigen d n n else 0 := by
  rcases lt_trichotomy m n with h|h|h
  · rw [if_neg h.ne,polyValue_below _ _ (by simpa [profile_degree] using h)]
  · subst m; simp [polyValue_self]
  · rw [if_neg h.ne']
    have e := profile_reciprocity d n m
    rw [polyValue_below d (n:=m) (profile d n n) (by simpa [profile_degree] using h),zero_mul] at e
    exact (mul_eq_zero.mp e).resolve_right (profile_at_one_pos d n).ne'

theorem mass_pos (d n : ℕ) : 0 < mass d n := by
  simp only [mass,projectionPoly,eval_mul,eval_C]
  exact mul_pos (inv_pos.mpr (eigen_diag_pos d n)) (profile_at_one_pos d n)

theorem reproduce {d : ℕ} (v x : S d) (m n : ℕ) :
    integralOp (projectionPoly d m).eval (harmonic v n) x =
      if m=n then harmonic v n x else 0 := by
  have h := poly_on_harmonic v x n (profile d m m)
  simp only [projectionPoly,integralOp,eval_mul,eval_C,mul_assoc,integral_const_mul]
  unfold integralOp at h
  rw [h,profile_delta]
  by_cases he : m=n
  · subst m; simp [←mul_assoc,(eigen_diag_pos d n).ne']
  · simp [he]

theorem expand_ridge {d : ℕ} (v : S d) (k : ℕ) :
    ridge v k = ∑ j ∈ range (k+1), weight d k j • harmonic v j := by
  have hh (n : ℕ) : strip d n (ridge v k) + ∑ j ∈ range n, weight d k j • harmonic v j = ridge v k := by
    induction n with
    | zero => simp [strip]
    | succ n ih => rw [strip_update,sum_range_succ]; abel_nf at ih ⊢; exact ih
  simpa only [strip_kills _ _ _ (Nat.lt_succ_self k),zero_add] using (hh (k+1)).symm

theorem moment_trace (d k : ℕ) : ∑ j ∈ range (k+1), monomialEigen d k j * mass d j = 1 := by
  let v := north d
  have he := DFunLike.congr_fun (expand_ridge v k) v
  simp only [ridge,ContinuousMap.coe_mk,dot_self,one_pow,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,smul_eq_mul,harmonic_diag] at he
  rw [he]
  apply sum_congr rfl
  intro j _
  simp [weight,mass,projectionPoly]; ring
end

section
open MeasureTheory Polynomial Finset
open scoped InnerProductSpace
def layer (d n : ℕ) : Submodule ℝ (FunS d) := Submodule.span ℝ (Set.range (fun v : S d => harmonic v n))

theorem harmonic_mem {d : ℕ} (v : S d) (n : ℕ) : harmonic v n ∈ layer d n :=
  Submodule.subset_span ⟨v,rfl⟩

def coordProduct {d k : ℕ} (w : Fin k → Fin (d+2)) : FunS d :=
  ⟨fun x => ∏ i, (x:Space d) (w i),by fun_prop⟩

theorem coord_expansion {d : ℕ} (v : S d) (k : ℕ) :
    ridge v k = ∑ w : Fin k → Fin (d+2), coordProduct w v • coordProduct w := by
  ext x
  simp only [ridge,ContinuousMap.coe_mk,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    coordProduct,dot,PiLp.inner_apply,Real.inner_apply,Fintype.sum_pow,Finset.prod_mul_distrib]
  apply sum_congr rfl; intro w _; ring

def envelope (d n : ℕ) : Submodule ℝ (FunS d) :=
  Submodule.span ℝ (Set.range (fun p : (j : Fin (n+1)) × (Fin j.val → Fin (d+2)) => coordProduct p.2))

instance (d n : ℕ) : FiniteDimensional ℝ (envelope d n) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem ridge_mem {d : ℕ} (v : S d) {k n : ℕ} (hk : k≤n) : ridge v k ∈ envelope d n := by
  rw [coord_expansion]; apply Submodule.sum_mem; intro w _
  apply Submodule.smul_mem; apply Submodule.subset_span
  exact ⟨⟨⟨k,by omega⟩,w⟩,rfl⟩

theorem layer_le_envelope (d n : ℕ) : layer d n ≤ envelope d n := by
  apply Submodule.span_le.mpr
  rintro f ⟨v,rfl⟩
  have h : harmonic v n = ∑ j ∈ range (n+1), (profile d n n).coeff j • ridge v j := by
    ext x
    simp only [harmonic_eval,eval_eq_sum_range,profile_degree,ContinuousMap.sum_apply,
      ContinuousMap.smul_apply,smul_eq_mul,ridge,ContinuousMap.coe_mk]
  change harmonic v n ∈ envelope d n
  rw [h]
  apply Submodule.sum_mem; intro j hj
  exact Submodule.smul_mem _ _ (ridge_mem v (Nat.le_of_lt_succ (mem_range.mp hj)))

instance (d n : ℕ) : FiniteDimensional ℝ (layer d n) := Submodule.finiteDimensional_of_le (layer_le_envelope d n)

def projectionSection {d : ℕ} (n : ℕ) (x : S d) : layer d n :=
  ⟨(monomialEigen d n n)⁻¹ • harmonic x n, Submodule.smul_mem _ _ (harmonic_mem x n)⟩

theorem section_eval {d : ℕ} (n : ℕ) (x y : S d) :
    ((projectionSection n x).val) y = (projectionPoly d n).eval (dot y x) := by
  simp [projectionSection,projectionPoly,harmonic_eval,ContinuousMap.smul_apply]

theorem section_continuous (d n : ℕ) : Continuous (@projectionSection d n) := by
  apply Continuous.subtype_mk
  let K : C(S d × S d,ℝ) := ⟨fun p => (projectionPoly d n).eval (dot p.2 p.1),by unfold dot; fun_prop⟩
  exact K.curry.continuous.congr (fun x => by ext y; exact (section_eval n x y).symm)

theorem fixes_layer {d : ℕ} (n : ℕ) (f : layer d n) (x : S d) :
    integralOp (projectionPoly d n).eval f.val x = f.val x := by
  let φ := sectionMap (projectionPoly d n).eval (projectionPoly d n).continuous x
  let L := pairing φ (compact_integrable φ.continuous)
  have he (g : FunS d) : L g = integralOp (projectionPoly d n).eval g x := by
    unfold L pairing integralOp
    apply integral_congr_ae
    filter_upwards with y
    exact mul_comm _ _
  have hp (g : FunS d) (hg : g ∈ layer d n) : L g = g x := by
    induction hg using Submodule.span_induction with
    | mem g hg => obtain ⟨v,rfl⟩ := hg; simpa [he] using reproduce v x n n
    | zero => simp
    | add g h _ _ h1 h2 => simp [map_add,h1,h2]
    | smul c g _ h1 => simp [map_smul,h1]
  exact (he f.val).symm.trans (hp _ f.property)
end

section
open MeasureTheory Finset Polynomial
/-- The multiplicity computed from the projection polynomial is the actual dimension. -/
theorem mass_finrank (d n : ℕ) : mass d n = (Module.finrank ℝ (layer d n) : ℝ) := by
  classical
  let N := Module.finrank ℝ (layer d n)
  let b := Module.finBasis ℝ (layer d n)
  let coeff := fun (i : Fin N) (x : S d) => b.coord i (projectionSection n x)
  have hc (i : Fin N) : Continuous (coeff i) :=
    (b.coord i).continuous_of_finiteDimensional.comp (section_continuous d n)
  have reconstruct (x y : S d) : (projectionPoly d n).eval (dot x y) =
      ∑ i : Fin N, coeff i y * (b i).val x := by
    rw [←section_eval]
    have h := congrArg (fun f : layer d n => f.val x) (b.sum_repr (projectionSection n y))
    simpa only [coeff,Module.Basis.coord_apply,Submodule.coe_sum,Submodule.coe_smul,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul] using h.symm
  let A := fun (i j : Fin N) => ∫ y, coeff j y * (b i).val y ∂uniform d
  have expand (i : Fin N) : ∑ j : Fin N, A i j • b j = b i := by
    apply Subtype.ext
    ext x
    rw [←fixes_layer n (b i) x]
    unfold integralOp
    simp_rw [reconstruct,Finset.sum_mul]
    rw [integral_finsetSum]
    · simp only [Submodule.coe_sum,Submodule.coe_smul,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
      apply sum_congr rfl; intro j _
      simp_rw [mul_right_comm (coeff j _) ((b j).val x),integral_mul_const]
      rfl
    · intro j _
      apply compact_integrable
      fun_prop (disch := first | exact hc _ | exact (b i).val.continuous)
  have hd (i : Fin N) : A i i = 1 := by
    have he := congrArg (b.coord i) (expand i)
    simpa [map_sum,map_smul,Module.Basis.coord_apply,Finsupp.single_apply,smul_eq_mul] using he
  have diagonal (y : S d) : mass d n = ∑ i : Fin N, coeff i y * (b i).val y := by
    simpa [mass,dot_self] using reconstruct y y
  calc
    mass d n = ∫ _ : S d, mass d n ∂uniform d := by simp
    _ = ∫ y : S d, ∑ i : Fin N, coeff i y * (b i).val y ∂uniform d := by
      apply integral_congr_ae; exact .of_forall diagonal
    _ = ∑ i : Fin N, A i i := integral_finsetSum _ (fun i _ => compact_integrable ((hc i).mul (b i).val.continuous))
    _ = _ := by simp [hd,N]
end

section
open MeasureTheory Finset Polynomial
theorem eigen_nonneg (d k n : ℕ) : 0 ≤ monomialEigen d k n := by
  have hh := (evenMoment_pos d ((k+n)/2)).le
  unfold monomialEigen; split_ifs <;> positivity

theorem trace_row (d k : ℕ) : HasSum (fun n => monomialEigen d k n * mass d n) 1 := by
  rw [← moment_trace d k]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn; rw [monomialEigen_lt d (by simp only [mem_range,not_lt] at hn; omega),zero_mul]

/-- Absolutely summable monomial coefficients on the closed unit interval. -/
def PowerExpansion (F : ℝ → ℝ) (a : ℕ → ℝ) :=
  Summable (fun k => |a k|) ∧ ∀ t ∈ Set.Icc (-1:ℝ) 1, HasSum (fun k => a k*t^k) (F t)

theorem expansion_eigen {F : ℝ → ℝ} {a : ℕ → ℝ} (ha : PowerExpansion F a) (d n : ℕ) :
    HasSum (fun k => a k*monomialEigen d k n) (eigenvalue d n F) := by
  let v := north d
  let g := harmonic v n
  let u := fun (k : ℕ) (y : S d) => a k*(dot v y)^k*g y
  have hu (k : ℕ) : Integrable (u k) (uniform d) := by
    apply compact_integrable; dsimp [u]; unfold dot; fun_prop
  have hb (k : ℕ) (y : S d) : ‖u k y‖ ≤ |a k| *‖g‖ := by
    have hd : |dot v y| ≤1 := abs_le.mpr (dot_mem v y)
    simp only [u,norm_mul,Real.norm_eq_abs,abs_pow]
    calc
      _ ≤ (|a k| *1)*‖g‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hd) (abs_nonneg _))
          (g.norm_coe_le_norm y) (abs_nonneg _) (by positivity)
      _ = |a k| * ‖g‖ := by rw [mul_one]
  have hs : Summable (fun k => ∫ y, ‖u k y‖ ∂uniform d) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _ (ha.1.mul_right ‖g‖)
    intro k; simpa using integral_mono ((hu k).norm) (integrable_const (|a k| *‖g‖)) (hb k)
  have ht := hasSum_integral_of_summable_integral_norm hu hs
  have hval (k : ℕ) : (∫ y, u k y ∂uniform d) = (a k*monomialEigen d k n)*(profile d n n).eval 1 := by
    simp only [u,mul_assoc,integral_const_mul]
    change a k * (op k (harmonic v n) v) = _
    rw [harmonic_eigen,ContinuousMap.smul_apply,smul_eq_mul,harmonic_diag]
  have hsum (y : S d) : ∑' k, u k y = F (dot v y)*g y := ((ha.2 _ (dot_mem v y)).mul_right (g y)).tsum_eq
  simp only [hval,hsum] at ht
  have q := ht.mul_right ((profile d n n).eval 1)⁻¹
  simpa only [eigenvalue,integralOp,div_eq_mul_inv,mul_assoc,mul_inv_cancel₀ (profile_at_one_pos d n).ne',mul_one,v,g] using q

theorem trace_of_expansion {F : ℝ → ℝ} {a : ℕ → ℝ} (ha : PowerExpansion F a) (d : ℕ) :
    HasSum (fun n => (Module.finrank ℝ (layer d n) : ℝ) * eigenvalue d n F) (F 1) := by
  let q := fun (p : ℕ × ℕ) => a p.1*(monomialEigen d p.1 p.2*mass d p.2)
  let b := fun (p : ℕ × ℕ) => |a p.1| *(monomialEigen d p.1 p.2*mass d p.2)
  have pos (k n : ℕ) := mul_nonneg (eigen_nonneg d k n) (mass_pos d n).le
  have row (k : ℕ) : HasSum (fun n => q (k,n)) (a k) := by simpa [q] using (trace_row d k).mul_left (a k)
  have absrow (k : ℕ) : HasSum (fun n => b (k,n)) |a k| := by simpa [b] using (trace_row d k).mul_left |a k|
  have hb : Summable b := by
    apply (summable_prod_of_nonneg (f:=b) (fun p => mul_nonneg (abs_nonneg _) (pos p.1 p.2))).mpr
    refine ⟨fun k => (absrow k).summable,?_⟩
    simpa only [(absrow _).tsum_eq] using ha.1
  have hq : Summable q := hb.of_norm_bounded (fun p => by simp [q,b,Real.norm_eq_abs,abs_of_nonneg (eigen_nonneg d p.1 p.2),abs_of_pos (mass_pos d p.2)])
  have col (n : ℕ) : HasSum (fun k => q (k,n)) (mass d n * eigenvalue d n F) := by
    rw [mul_comm (mass d n)]
    simpa only [q,mul_assoc] using (expansion_eigen ha d n).mul_right (mass d n)
  have he : (∑' n, ∑' k, q (k,n)) = ∑' k, ∑' n, q (k,n) := hq.tsum_comm
  simp only [(col _).tsum_eq,(row _).tsum_eq] at he
  have h1 := ha.2 1 (by constructor <;> norm_num)
  simp only [one_pow,mul_one] at h1
  have htot := hq.prod_symm.prod.hasSum
  change HasSum (fun n => ∑' k, q (k,n)) (∑' n, ∑' k, q (k,n)) at htot
  simp only [(col _).tsum_eq,he,h1.tsum_eq] at htot
  simpa only [mass_finrank] using htot
end

section
open MeasureTheory Finset Set Polynomial
/-- Coefficients of the positive real power (1-t)^a. -/
def binCoeff (a : ℝ) (n : ℕ) := (-1:ℝ)^n * Ring.choose a n

theorem bin_step (a : ℝ) (n : ℕ) :
    ((n:ℝ)+1)*binCoeff a (n+1) = (n-a)*binCoeff a n := by
  have h := Ring.choose_smul_choose a (Nat.le_succ n)
  simp only [Nat.choose_succ_self_right,nsmul_eq_mul,Nat.cast_succ,Nat.add_sub_cancel_left,
    Nat.add_sub_cancel,Ring.choose_one_right] at h
  have hh : ((n:ℝ)+1)*Ring.choose a (n+1) = Ring.choose a n*(a-n) := by simpa using h
  dsimp [binCoeff]
  rw [pow_succ]
  linear_combination -((-1:ℝ)^n)*hh

theorem bin_abs_sum {a : ℝ} (ha : 0<a) : Summable (fun n => |binCoeff a n|) := by
  obtain ⟨N,hN⟩ := exists_nat_ge a
  have ht (j : ℕ) : a*|binCoeff a (j+N)| =
      (j+N:ℕ)*|binCoeff a (j+N)| - ((j+N:ℕ)+1)*|binCoeff a (j+N+1)| := by
    have h := congrArg abs (bin_step a (j+N))
    have hh : 0 ≤ ((j+N:ℕ):ℝ)-a := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j]
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((j+N:ℕ):ℝ)+1),abs_of_nonneg hh] at h
    push_cast at h ⊢; linarith
  have hs (M : ℕ) : a * ∑ j ∈ range M, |binCoeff a (j+N)| =
      N*|binCoeff a N| - (M+N:ℕ)*|binCoeff a (M+N)| := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ,mul_add,ih,ht M]
      rw [show M+1+N=M+N+1 by omega]
      push_cast; ring
  apply (summable_nat_add_iff N).mp
  apply summable_of_sum_range_le (fun n => abs_nonneg _) (c:=N*|binCoeff a N|/a)
  intro M
  rw [le_div_iff₀ ha,mul_comm,hs]
  have : 0 ≤ ((M+N:ℕ):ℝ)*|binCoeff a (M+N)| := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  linarith

theorem power_bound (a : ℝ) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) (k : ℕ) :
    ‖a*t^k‖ ≤ |a| := by
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ht))

theorem bin_interior (a : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    HasSum (fun n => binCoeff a n * t^n) ((1-t)^a) := by
  have he : -t ∈ Metric.eball (0:ℝ) 1 := by
    rw [mem_eball_zero_iff,← ofReal_norm,←ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff (by norm_num),norm_neg,Real.norm_eq_abs]
    exact abs_lt.mpr ht
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a:=a)).hasSum he
  simp only [zero_add,←sub_eq_add_neg,binomialSeries_apply,List.ofFn_const,List.prod_replicate,smul_eq_mul] at h
  have heq (n : ℕ) : Ring.choose a n * (-t)^n = binCoeff a n * t^n := by
    unfold binCoeff
    rw [show -t=(-1:ℝ)*t by ring,mul_pow]; ring
  simpa only [heq,zero_sub,←sub_eq_add_neg] using h

theorem bin_expansion {a : ℝ} (ha : 0<a) : PowerExpansion (fun t : ℝ => (1-t)^a) (binCoeff a) := by
  have hs := bin_abs_sum ha
  let f := fun (n : ℕ) (t : ℝ) => binCoeff a n * t^n
  have hbound (n : ℕ) (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) : ‖f n x‖ ≤ |binCoeff a n| := power_bound _ hx n
  have hc : ContinuousOn (fun t => ∑' n, f n t) (Icc (-1:ℝ) 1) :=
    continuousOn_tsum (fun n => by dsimp [f]; fun_prop) hs hbound
  have hi : EqOn (fun t => ∑' n, f n t) (fun t => (1-t)^a) (Ioo (-1:ℝ) 1) :=
    fun _ hx => (bin_interior a hx).tsum_eq
  have hR : Continuous (fun t : ℝ => (1-t)^a) := by fun_prop (disch := positivity)
  have hall := hi.of_subset_closure hc hR.continuousOn Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num : (-1:ℝ)≠1)])
  refine ⟨hs,fun t ht => ?_⟩
  exact (hall ht) ▸ (hs.of_norm_bounded fun n => hbound n t ht).hasSum
end

section
open Finset Set
def l1size (a : ℕ → ℝ) := ∑' k, |a k|

def cauchy (a b : ℕ → ℝ) (n : ℕ) := ∑ p ∈ antidiagonal n, a p.1*b p.2

theorem cauchy_summable {a b : ℕ → ℝ} (ha : Summable (fun k => |a k|)) (hb : Summable (fun k => |b k|)) :
    Summable (fun k => |cauchy a b k|) := summable_norm_sum_mul_antidiagonal_of_summable_norm (f:=a) (g:=b) ha hb

theorem cauchy_bound {a b : ℕ → ℝ} (ha : Summable (fun k => |a k|)) (hb : Summable (fun k => |b k|)) :
    l1size (cauchy a b) ≤ l1size a * l1size b := by
  have h1 : Summable (fun k => ‖|a k|‖) := by simpa using ha
  have h2 : Summable (fun k => ‖|b k|‖) := by simpa using hb
  unfold l1size
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1 h2]
  apply Summable.tsum_le_tsum _ (cauchy_summable ha hb) (summable_sum_mul_antidiagonal_of_summable_norm' h1 ha h2 hb)
  intro n
  simpa [cauchy,Real.norm_eq_abs] using norm_sum_le (antidiagonal n) (fun p : ℕ×ℕ => a p.1*b p.2)

theorem cauchy_expansion {a b : ℕ → ℝ} {F G : ℝ → ℝ} (ha : PowerExpansion F a) (hb : PowerExpansion G b) :
    PowerExpansion (fun t => F t*G t) (cauchy a b) := by
  refine ⟨cauchy_summable ha.1 hb.1,?_⟩
  intro t ht
  have h1 := ha.2 t ht
  have h2 := hb.2 t ht
  have h3 : Summable (fun n => cauchy a b n * t^n) :=
    (cauchy_summable ha.1 hb.1).of_norm_bounded (fun n => power_bound _ ht n)
  have he (n : ℕ) : (∑ p ∈ antidiagonal n, (a p.1*t^p.1)*(b p.2*t^p.2)) = cauchy a b n * t^n := by
    unfold cauchy; rw [sum_mul]; apply sum_congr rfl
    intro p hp
    rw [← (mem_antidiagonal.mp hp : p.1+p.2=n),pow_add]; ring
  change HasSum _ (F t * G t)
  rw [←h1.tsum_eq,←h2.tsum_eq,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1.summable.norm h2.summable.norm]
  simpa only [he] using h3.hasSum

def coeffPow (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun k => if k=0 then 1 else 0
  | m+1 => cauchy (coeffPow a m) a

theorem coeffPow_expansion {F : ℝ → ℝ} {a : ℕ → ℝ} (ha : PowerExpansion F a) (m : ℕ) :
    PowerExpansion (fun t => F t ^ m) (coeffPow a m) := by
  induction m with
  | zero =>
    constructor
    · simpa [coeffPow,abs_ite] using (hasSum_ite_eq (0:ℕ) (1:ℝ) (SummationFilter.unconditional ℕ)).summable
    · intro t ht
      have he (k : ℕ) : coeffPow a 0 k * t^k = if k=0 then 1 else 0 := by
        by_cases hk : k=0 <;> simp [coeffPow,hk]
      simp only [pow_zero,he]; exact hasSum_ite_eq _ _ _
  | succ m ih => simpa [coeffPow,pow_succ] using cauchy_expansion ih ha

theorem coeffPow_bound {F : ℝ → ℝ} {a : ℕ → ℝ} (ha : PowerExpansion F a) (m : ℕ) :
    l1size (coeffPow a m) ≤ (l1size a)^m := by
  induction m with
  | zero => simp [l1size,coeffPow,abs_ite]
  | succ m ih =>
    rw [pow_succ]
    exact (cauchy_bound (coeffPow_expansion ha m).1 ha.1).trans (mul_le_mul_of_nonneg_right ih (tsum_nonneg (fun _ => abs_nonneg _)))
end

section
open Finset Set
def expTerm (a : ℕ → ℝ) (p : ℕ × ℕ) := coeffPow a p.1 p.2 / (p.1.factorial:ℝ)
def expCoeff (a : ℕ → ℝ) (k : ℕ) := ∑' m, expTerm a (m,k)

theorem exp_abs {F : ℝ → ℝ} {a : ℕ → ℝ} (ha : PowerExpansion F a) :
    Summable (fun p : ℕ×ℕ => |expTerm a p|) := by
  apply (summable_prod_of_nonneg (fun p : ℕ×ℕ => abs_nonneg (expTerm a p))).mpr
  have row (m : ℕ) : HasSum (fun k => |expTerm a (m,k)|) (l1size (coeffPow a m) / (m.factorial:ℝ)) := by
    simpa [expTerm,abs_div,l1size] using (coeffPow_expansion ha m).1.hasSum.div_const (m.factorial:ℝ)
  refine ⟨fun m => (row m).summable,?_⟩
  simp_rw [(row _).tsum_eq]
  apply Summable.of_nonneg_of_le (fun m => div_nonneg (tsum_nonneg (fun k => abs_nonneg _)) (by positivity)) _ (NormedSpace.expSeries_div_hasSum_exp (l1size a)).summable
  intro m
  exact div_le_div_of_nonneg_right (coeffPow_bound ha m) (by positivity)

theorem exp_expansion {F : ℝ → ℝ} {a : ℕ → ℝ} (ha : PowerExpansion F a) :
    PowerExpansion (fun t => Real.exp (F t)) (expCoeff a) := by
  have hhabs : Summable (fun p => ‖expTerm a p‖) := by simpa only [Real.norm_eq_abs] using exp_abs ha
  have hE := Summable.of_norm (f:=expTerm a) hhabs
  have hs : Summable (expCoeff a) := hE.prod_symm.prod
  refine ⟨hs.norm,?_⟩
  intro t ht
  let D := fun p : ℕ×ℕ => expTerm a p * t^p.2
  have hD : Summable D := (exp_abs ha).of_norm_bounded (fun p => power_bound _ ht p.2)
  have row (m : ℕ) : HasSum (fun k => D (m,k)) (F t^m / (m.factorial:ℝ)) := by
    simpa [D,expTerm,div_mul_eq_mul_div] using ((coeffPow_expansion ha m).2 t ht).div_const (m.factorial:ℝ)
  have col (k : ℕ) : HasSum (fun m => D (m,k)) (expCoeff a k*t^k) := (hE.prod_symm.prod_factor k).hasSum.mul_right _
  have he : (∑' k, ∑' m, D (m,k)) = ∑' m, ∑' k, D (m,k) := hD.tsum_comm
  simp only [(row _).tsum_eq,(col _).tsum_eq] at he
  have h := hD.prod_symm.prod.hasSum
  change HasSum (fun k => ∑' m, D (m,k)) (∑' k, ∑' m, D (m,k)) at h
  simp only [(col _).tsum_eq,he,(NormedSpace.expSeries_div_hasSum_exp (F t)).tsum_eq,Real.exp_eq_exp_ℝ] at h ⊢
  exact h

theorem scaled_expansion {F : ℝ → ℝ} {a : ℕ → ℝ} (ha : PowerExpansion F a) (s : ℝ) :
    PowerExpansion (fun t => s*F t) (fun k => s*a k) := by
  refine ⟨by simpa only [abs_mul] using ha.1.mul_left |s|,?_⟩
  intro t ht
  simpa only [mul_assoc] using (ha.2 t ht).mul_left s

/-- All positive distance exponents have an absolutely convergent expansion at both endpoints. -/
theorem chord_expansion (c : ℝ) {β : ℝ} (hβ : 0<β) :
    ∃ a, PowerExpansion (chord c β) a := by
  let u := β/2
  let s := -c*(2:ℝ)^u
  have hb := bin_expansion (show 0<u by dsimp [u]; positivity)
  have hh := exp_expansion (scaled_expansion hb s)
  refine ⟨_,hh.1,?_⟩
  intro t ht
  have hpos : 0≤1-t := sub_nonneg.mpr ht.2
  have hd : (Real.sqrt (2-2*t))^β = (2:ℝ)^u * (1-t)^u := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul (by linarith),show (1/(2:ℝ))*β=u by dsimp [u]; ring,
      show 2-2*t=2*(1-t) by ring,Real.mul_rpow (by norm_num) hpos]
  simpa only [chord,hd,s,mul_assoc] using hh.2 t ht

theorem chord_trace (d : ℕ) (c : ℝ) {β : ℝ} (hβ : 0<β) :
    HasSum (fun n => (Module.finrank ℝ (layer d n) : ℝ) * eigenvalue d n (chord c β)) 1 := by
  obtain ⟨a,ha⟩ := chord_expansion c hβ
  simpa [chord,Real.zero_rpow hβ.ne'] using trace_of_expansion ha d
end

section
open Finset MeasureTheory
theorem bin_nonpos {a : ℝ} (h0 : 0<a) (h1 : a≤1) (n : ℕ) : binCoeff a (n+1) ≤ 0 := by
  induction n with
  | zero => simp [binCoeff,Ring.choose_one_right,h0.le]
  | succ n ih =>
    have h := bin_step a (n+1)
    have hn : 0 ≤ ((n+1:ℕ):ℝ)-a := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hm := mul_nonpos_of_nonneg_of_nonpos hn ih
    rw [←h] at hm
    exact nonpos_of_mul_nonpos_right hm (by positivity)

theorem expCoeff_nonneg {a : ℕ → ℝ} (h : ∀ k, 0≤a k) (k : ℕ) : 0 ≤ expCoeff a k := by
  have hp (m : ℕ) : ∀ j, 0 ≤ coeffPow a m j := by
    induction m with
    | zero => intro j; simp [coeffPow]; split_ifs <;> norm_num
    | succ m ih =>
      intro j; unfold coeffPow cauchy
      exact sum_nonneg fun p _ => mul_nonneg (ih p.1) (h p.2)
  exact tsum_nonneg fun m => div_nonneg (hp m k) (by positivity)

theorem const_expansion (s : ℝ) : PowerExpansion (fun _ => s) (fun k => if k=0 then s else 0) := by
  have hh := hasSum_ite_eq (0:ℕ) s (SummationFilter.unconditional ℕ)
  refine ⟨hh.summable.norm,?_⟩
  intro t _
  have he (k : ℕ) : (if k=0 then s else 0)*t^k = if k=0 then s else 0 := by
    by_cases hk : k=0 <;> simp [hk]
  simpa only [he] using hh

theorem positive_chord_coeffs {c β : ℝ} (hc : 0<c) (hβ : 0<β) (hb : β≤2) :
    ∃ a, PowerExpansion (chord c β) a ∧ ∀ k, 0≤a k := by
  let u := β/2
  let s := c*(2:ℝ)^u
  have hu : 0<u := by dsimp [u]; positivity
  have hu1 : u≤1 := by dsimp [u]; linarith
  have hs : 0<s := by dsimp [s]; positivity
  let b := fun k : ℕ => (if k=0 then s else 0) + (-s)*binCoeff u k
  have h0 := const_expansion s
  have h1 := scaled_expansion (bin_expansion hu) (-s)
  have hB : PowerExpansion (fun t : ℝ => s+(-s)*(1-t)^u) b := by
    have h0s := Summable.of_norm (f:=fun k : ℕ => if k=0 then s else 0) h0.1
    have h1s := Summable.of_norm (f:=fun k : ℕ => -s*binCoeff u k) h1.1
    have hsum := h0s.add h1s
    refine ⟨hsum.norm,?_⟩
    intro t ht
    simpa [b,add_mul] using (h0.2 t ht).add (h1.2 t ht)
  have hb0 (k : ℕ) : 0≤b k := by
    cases k with
    | zero => simp [b,binCoeff,Ring.choose_zero_right]
    | succ k =>
      simp only [b,Nat.succ_ne_zero,if_false,zero_add]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hs.le) (bin_nonpos hu hu1 k)
  have he := scaled_expansion (exp_expansion hB) (Real.exp (-s))
  refine ⟨_,⟨he.1,?_⟩,fun k => mul_nonneg (Real.exp_pos _).le (expCoeff_nonneg hb0 k)⟩
  intro t ht
  have hd : (Real.sqrt (2-2*t))^β = (2:ℝ)^u * (1-t)^u := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul (by linarith [ht.2]),show (1/(2:ℝ))*β=u by dsimp [u]; ring,
      show 2-2*t=2*(1-t) by ring,Real.mul_rpow (by norm_num) (sub_nonneg.mpr ht.2)]
  have hval : Real.exp (-s) * Real.exp (s+(-s)*(1-t)^u) = chord c β t := by
    rw [←Real.exp_add,chord,hd]; congr 1; dsimp [s]; ring
  exact hval ▸ he.2 t ht

theorem positive_eigen (d n : ℕ) {c β : ℝ} (hc : 0<c) (hβ : 0<β) (hb : β≤2) :
    0 ≤ eigenvalue d n (chord c β) := by
  obtain ⟨a,ha,hp⟩ := positive_chord_coeffs hc hβ hb
  rw [←(expansion_eigen ha d n).tsum_eq]
  exact tsum_nonneg fun k => mul_nonneg (hp k) (eigen_nonneg d k n)
end

section
open MeasureTheory Polynomial Finset
def slice {d : ℕ} (n : ℕ) (v : S d) : FunS d := (projectionSection n v).val

theorem slice_apply {d : ℕ} (n : ℕ) (v x : S d) : slice n v x = (projectionPoly d n).eval (dot x v) := section_eval n v x

theorem slice_symm {d : ℕ} (n : ℕ) (x y : S d) : slice n x y = slice n y x := by rw [slice_apply,slice_apply,dot_comm]

theorem slice_diag {d : ℕ} (n : ℕ) (x : S d) : slice n x x = mass d n := by simp [slice_apply,dot_self,mass]

theorem slice_dot {d : ℕ} (n : ℕ) (x y : S d) :
    (∫ z, slice n x z * slice n y z ∂uniform d) = slice n x y := by
  have h := fixes_layer n (projectionSection n y) x
  unfold integralOp at h
  change (∫ z, (projectionPoly d n).eval (dot x z) * slice n y z ∂uniform d) = slice n y x at h
  convert h using 1
  · apply integral_congr_ae; filter_upwards with z
    rw [slice_apply n x z,dot_comm z x]
  · exact slice_symm _ _ _

theorem slice_bound {d : ℕ} (n : ℕ) (x y : S d) : |slice n x y| ≤ mass d n := by
  let f := fun z => slice n x z
  let g := fun z => slice n y z
  have iu (a b : FunS d) : Integrable (fun z => a z*b z) (uniform d) :=
    compact_integrable (a.continuous.mul b.continuous)
  have hb (s : ℝ) (z : S d) (hs : s^2=1) : 0≤f z*f z+g z*g z+s*(2*(f z*g z)) := by
    nlinarith [sq_nonneg (f z+s*g z),show (s*g z)^2=g z^2 by rw [mul_pow,hs,one_mul]]
  have hh (s : ℝ) (hs : s^2=1) : 0 ≤ mass d n+mass d n+s*(2*slice n x y) := by
    have h := integral_nonneg (μ:=uniform d) (f:=fun z => f z*f z+g z*g z+s*(2*(f z*g z))) (fun z => hb s z hs)
    have hff : Integrable (fun z => f z*f z) (uniform d) := iu (slice n x) (slice n x)
    have hgg : Integrable (fun z => g z*g z) (uniform d) := iu (slice n y) (slice n y)
    have hfg : Integrable (fun z => s*(2*(f z*g z))) (uniform d) := ((iu (slice n x) (slice n y)).const_mul 2).const_mul s
    have hs0 : Integrable (fun z => f z*f z+g z*g z) (uniform d) := hff.add hgg
    rw [integral_add hs0 hfg,integral_add hff hgg,integral_const_mul,integral_const_mul] at h
    simpa only [f,g,slice_dot,slice_diag] using h
  exact abs_le.mpr ⟨by linarith [hh 1 (by norm_num)],by linarith [hh (-1) (by norm_num)]⟩

theorem monomial_slices {d : ℕ} (k : ℕ) (x y : S d) :
    HasSum (fun n => monomialEigen d k n * slice n x y) (dot x y ^ k) := by
  have h := DFunLike.congr_fun (expand_ridge x k) y
  simp only [ridge,ContinuousMap.coe_mk,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul] at h
  rw [dot_comm y x] at h
  have he (n : ℕ) : weight d k n * harmonic x n y = monomialEigen d k n * slice n x y := by
    change _ = monomialEigen d k n * ((monomialEigen d n n)⁻¹ * harmonic x n y)
    unfold weight; ring
  simp only [he] at h
  rw [h]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  rw [monomialEigen_lt d (by simp only [mem_range,not_lt] at hn; omega),zero_mul]

theorem kernel_series {F : ℝ → ℝ} {a : ℕ → ℝ} (ha : PowerExpansion F a) {d : ℕ} (x y : S d) :
    HasSum (fun n => eigenvalue d n F * slice n x y) (F (dot x y)) := by
  let q := fun (p : ℕ × ℕ) => a p.1*(monomialEigen d p.1 p.2*slice p.2 x y)
  let b := fun (p : ℕ × ℕ) => |a p.1| * (monomialEigen d p.1 p.2*mass d p.2)
  have pos (k n : ℕ) := mul_nonneg (eigen_nonneg d k n) (mass_pos d n).le
  have row (k : ℕ) : HasSum (fun n => q (k,n)) (a k*dot x y^k) := (monomial_slices k x y).mul_left _
  have absrow (k : ℕ) : HasSum (fun n => b (k,n)) |a k| := by simpa [b] using (trace_row d k).mul_left |a k|
  have hb : Summable b := by
    apply (summable_prod_of_nonneg (f:=b) (fun p => mul_nonneg (abs_nonneg _) (pos p.1 p.2))).mpr
    refine ⟨fun k => (absrow k).summable,?_⟩
    simpa only [(absrow _).tsum_eq] using ha.1
  have hq : Summable q := hb.of_norm_bounded (fun p => by
    simp only [q,b,Real.norm_eq_abs,abs_mul,abs_of_nonneg (eigen_nonneg d p.1 p.2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (slice_bound _ _ _) (eigen_nonneg _ _ _)) (abs_nonneg _))
  have col (n : ℕ) : HasSum (fun k => q (k,n)) (eigenvalue d n F * slice n x y) := by
    simpa only [q,mul_assoc] using (expansion_eigen ha d n).mul_right (slice n x y)
  have he : (∑' n, ∑' k, q (k,n)) = ∑' k, ∑' n, q (k,n) := hq.tsum_comm
  simp only [(col _).tsum_eq,(row _).tsum_eq] at he
  have h := hq.prod_symm.prod.hasSum
  change HasSum (fun n => ∑' k, q (k,n)) (∑' n, ∑' k, q (k,n)) at h
  simpa only [(col _).tsum_eq,he,(ha.2 _ (dot_mem x y)).tsum_eq] using h
end

section
open MeasureTheory Finset
theorem slice_psd {d ℓ : ℕ} (n : ℕ) (p : Fin ℓ → S d) (w : Fin ℓ → ℝ) :
    0 ≤ ∑ i, ∑ j, w i*w j*slice n (p i) (p j) := by
  let f := fun (i : Fin ℓ) (z : S d) => w i * slice n (p i) z
  have hi (i j : Fin ℓ) : Integrable (fun z => f i z * f j z) (uniform d) := by
    apply compact_integrable; dsimp [f]; fun_prop
  have h (i j : Fin ℓ) : (∫ z, f i z*f j z ∂uniform d) = w i*w j*slice n (p i) (p j) := by
    have he (z : S d) : f i z*f j z = (w i*w j)*(slice n (p i) z*slice n (p j) z) := by dsimp [f]; ring
    simp only [he,integral_const_mul,slice_dot]
  have eqn (z : S d) : (∑ i, f i z)^2 = ∑ i, ∑ j, f i z*f j z := by
    rw [sq,Finset.sum_mul]; apply sum_congr rfl; intro i _; rw [Finset.mul_sum]
  have hg : 0 ≤ ∫ z, (∑ i, f i z)^2 ∂uniform d := integral_nonneg (fun _ => sq_nonneg _)
  simp_rw [eqn] at hg
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))] at hg
  simpa only [integral_finsetSum _ (fun j _ => hi _ j),h] using hg

theorem negative_eigen (d : ℕ) {c β : ℝ} (hc : 0<c) (hβ : 2<β) :
    ∃ n, eigenvalue d n (chord c β) < 0 := by
  by_contra! hh
  obtain ⟨p,w,hneg⟩ := negative_triple d hc hβ
  obtain ⟨a,ha⟩ := chord_expansion c (show 0<β by linarith)
  let e := fun n => eigenvalue d n (chord c β)
  have h (i j : Fin 3) : HasSum (fun n => w i*w j*(e n * slice n (p i) (p j)))
      (w i*w j*kernel c β (p i) (p j)) := by
    simpa only [chord_dot,e] using (kernel_series ha (p i) (p j)).mul_left (w i*w j)
  have hs := hasSum_sum (s:=univ) fun (i : Fin 3) _ => hasSum_sum (s:=univ) fun (j : Fin 3) _ => h i j
  have pos (n : ℕ) : 0 ≤ ∑ i, ∑ j, w i*w j*(e n * slice n (p i) (p j)) := by
    have hx := mul_nonneg (hh n) (slice_psd n p w)
    simp only [Finset.mul_sum] at hx
    calc
      0 ≤ ∑ i, ∑ j, eigenvalue d n (chord c β)*(w i*w j*slice n (p i) (p j)) := hx
      _ = _ := by apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; dsimp [e]; ring
  have hp := tsum_nonneg (L:=SummationFilter.unconditional ℕ) pos
  rw [hs.tsum_eq] at hp
  exact (not_lt_of_ge hp) hneg
end

section
open MeasureTheory Finset Polynomial Filter
open scoped Topology
def sectionCoord (d n : ℕ) (i : Fin (Module.finrank ℝ (layer d n))) : FunS d :=
  ⟨fun y => (Module.finBasis ℝ (layer d n)).coord i (projectionSection n y),
    ((Module.finBasis ℝ (layer d n)).coord i).continuous_of_finiteDimensional.comp (section_continuous d n)⟩

def extract {d : ℕ} (n : ℕ) (f : S d → ℝ) : layer d n :=
  ∑ i, (∫ y, sectionCoord d n i y * f y ∂uniform d) • Module.finBasis ℝ (layer d n) i

theorem extract_apply {d : ℕ} (n : ℕ) {f : S d → ℝ} (hf : Integrable f (uniform d)) (x : S d) :
    (extract n f).val x = integralOp (projectionPoly d n).eval f x := by
  let b := Module.finBasis ℝ (layer d n)
  have he (y : S d) : (projectionPoly d n).eval (dot x y) = ∑ i, sectionCoord d n i y * (b i).val x := by
    rw [←section_eval]
    have h := congrArg (fun g : layer d n => g.val x) (b.sum_repr (projectionSection n y))
    simpa only [sectionCoord,ContinuousMap.coe_mk,Module.Basis.coord_apply,Submodule.coe_sum,Submodule.coe_smul,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,b] using h.symm
  unfold integralOp
  simp_rw [he,Finset.sum_mul]
  have hi (i) : Integrable (fun y => sectionCoord d n i y * (b i).val x * f y) (uniform d) := by
    simp_rw [mul_right_comm _ ((b i).val x)]
    exact (l1_product hf _).mul_const _
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [extract,Submodule.coe_sum,Submodule.coe_smul,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  apply sum_congr rfl; intro i _
  simp_rw [mul_right_comm _ ((b i).val x),integral_mul_const]
  rfl

theorem projection_pair {d : ℕ} {f : S d → ℝ} (hf : Integrable f (uniform d))
    (v : S d) (m n : ℕ) :
    pairing (extract m f).val (compact_integrable (extract m f).val.continuous) (harmonic v n) =
      if m=n then pairing f hf (harmonic v n) else 0 := by
  change (∫ y, harmonic v n y*(extract m f).val y ∂uniform d) = _
  simp_rw [extract_apply m hf]
  rw [dual_integral _ (projectionPoly d m).continuous hf]
  simp_rw [reproduce]
  by_cases he : m=n <;> simp [he,pairing]

theorem pair_eigen {d : ℕ} {F : ℝ → ℝ} (hF : Continuous F) {f : S d → ℝ}
    (hf : Integrable f (uniform d)) {r : ℝ} (he : ∀ᵐ x ∂uniform d, integralOp F f x = r*f x)
    (v : S d) (n : ℕ) (hn : eigenvalue d n F ≠ r) : pairing f hf (harmonic v n) = 0 := by
  have hd := dual_integral F hF hf (harmonic v n)
  have ha : (∫ x, harmonic v n x * integralOp F f x ∂uniform d) = r * pairing f hf (harmonic v n) := by
    change _ = r * ∫ x, harmonic v n x * f x ∂uniform d
    rw [←integral_const_mul]
    apply integral_congr_ae; filter_upwards [he] with x hx; rw [hx,mul_left_comm]
  rw [ha] at hd
  simp only [zonal_eigen v _ n F hF,mul_assoc,integral_const_mul] at hd
  change r*pairing f hf (harmonic v n) = eigenvalue d n F*pairing f hf (harmonic v n) at hd
  exact (mul_eq_zero.mp (by linear_combination -hd : (eigenvalue d n F-r)*pairing f hf (harmonic v n)=0)).resolve_left (sub_ne_zero.mpr hn)

theorem layer_eigen {d : ℕ} {F : ℝ → ℝ} (hF : Continuous F) (n : ℕ) (g : layer d n) (x : S d) :
    integralOp F g.val x = eigenvalue d n F * g.val x := by
  let φ := sectionMap F hF x
  let L := pairing φ (compact_integrable φ.continuous)
  have he (u : FunS d) : L u = integralOp F u x := by
    unfold L pairing integralOp; apply integral_congr_ae; filter_upwards with y; exact mul_comm _ _
  have hp (u : FunS d) (hu : u ∈ layer d n) : L u = eigenvalue d n F*u x := by
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨v,rfl⟩ := hu; rw [he,zonal_eigen _ _ _ _ hF]
    | zero => simp
    | add u v _ _ h1 h2 => simp [map_add,h1,h2,mul_add]
    | smul c u _ h1 => simp [map_smul,h1,mul_left_comm]
  exact (he g.val).symm.trans (hp _ g.property)

theorem finite_level {d : ℕ} {F : ℝ → ℝ} {a : ℕ → ℝ} (ha : PowerExpansion F a)
    {r : ℝ} (hr : r≠0) : {n | eigenvalue d n F = r}.Finite := by
  have ht := (trace_of_expansion ha d).summable.norm.tendsto_cofinite_zero
  have ev := ht.eventually_lt_const (abs_pos.mpr hr)
  suffices evn : ∀ᶠ n in cofinite, eigenvalue d n F ≠ r by simpa using Filter.eventually_cofinite.mp evn
  filter_upwards [ev] with n hn
  intro he
  change eigenvalue d n F=r at he
  rw [he,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hn
  have hp := mass_pos d n
  rw [mass_finrank] at hp
  have h1 : (1:ℝ) ≤ Module.finrank ℝ (layer d n) := by
    exact_mod_cast Nat.succ_le_of_lt (show 0<Module.finrank ℝ (layer d n) by exact_mod_cast hp)
  nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg r)]
end

section
open Polynomial Finset MeasureTheory
theorem eval_pairing {d : ℕ} (F : ℝ → ℝ) (hF : Continuous F) (x : S d) (g : FunS d) :
    integralOp F g x =
      pairing (sectionMap F hF x) (compact_integrable (sectionMap F hF x).continuous) g := by
  unfold integralOp pairing; apply integral_congr_ae
  filter_upwards with y; exact mul_comm _ _

theorem layer_projection {d : ℕ} (n m : ℕ) (g : layer d n) (x : S d) :
    integralOp (projectionPoly d m).eval g.val x = if m=n then g.val x else 0 := by
  let P := projectionPoly d m
  let L := pairing (sectionMap P.eval P.continuous x) (compact_integrable (sectionMap P.eval P.continuous x).continuous)
  have h (f : FunS d) (hf : f ∈ layer d n) : L f = if m=n then f x else 0 := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨v,rfl⟩ := hf
      exact (eval_pairing _ P.continuous x _).symm.trans (reproduce v x m n)
    | zero => simp
    | add f g _ _ ha hb => by_cases hm : m=n <;> simp [map_add,ha,hb,hm]
    | smul c f _ ha => by_cases hm : m=n <;> simp [map_smul,ha,hm]
  exact (eval_pairing _ P.continuous x _).trans (h g.val g.property)

theorem pair_flip {d : ℕ} (u v : FunS d) :
    pairing u (compact_integrable u.continuous) v = pairing v (compact_integrable v.continuous) u := by
  unfold pairing; apply integral_congr_ae; filter_upwards with y; exact mul_comm _ _

/-- Every nonzero eigenspace is precisely the sum of its finitely many spherical degrees. -/
theorem components {d : ℕ} {F : ℝ → ℝ} (hF : Continuous F) {r : ℝ} (hr : r≠0)
    (s : Finset ℕ) (hs : ∀ n, n∈s ↔ eigenvalue d n F=r) {f : S d → ℝ}
    (hf : Integrable f (uniform d)) (he : ∀ᵐ x ∂uniform d, integralOp F f x=r*f x) :
    f =ᵐ[uniform d] fun x => ∑ j ∈ s, (extract j f).val x := by
  classical
  let g : FunS d := ∑ j ∈ s, (extract j f).val
  have gx (x : S d) : g x = ∑ j ∈ s, (extract j f).val x := ContinuousMap.sum_apply _ _ _
  let u := fun x => f x-g x
  have hu : Integrable u (uniform d) := hf.sub (compact_integrable g.continuous)
  have ge (x : S d) : integralOp F g x = r*g x := by
    rw [eval_pairing F hF x,gx,Finset.mul_sum]
    change (pairing _ _ (∑ j ∈ s, (extract j f).val)) = _
    rw [map_sum]
    apply sum_congr rfl; intro j hj
    rw [←eval_pairing,layer_eigen hF,(hs j).mp hj]
  have hue : ∀ᵐ x ∂uniform d, integralOp F u x = r*u x := by
    filter_upwards [he] with x hx
    have heq : integralOp F u x=integralOp F f x-integralOp F g x := by
      unfold integralOp u; simp_rw [mul_sub]
      exact integral_sub (l1_product hf (sectionMap F hF x)) (l1_product (compact_integrable g.continuous) (sectionMap F hF x))
    rw [heq,hx,ge]; dsimp [u]; ring
  have hpu (v : S d) (n : ℕ) : pairing u hu (harmonic v n)=0 := by
    let h := harmonic v n
    let L := pairing h (compact_integrable h.continuous)
    have hproj (j : ℕ) : L (extract j f).val = if j=n then pairing f hf h else 0 :=
      (pair_flip h (extract j f).val).trans (projection_pair hf v j n)
    have hdiff : pairing u hu h = pairing f hf h - L g := by
      change (∫ x, h x*(f x-g x) ∂uniform d) = _ - _
      simp_rw [mul_sub]; rw [integral_sub (l1_product hf h) (l1_product (compact_integrable g.continuous) h)]
      congr 1
      exact pair_flip g h
    change pairing u hu h=0
    rw [hdiff]
    change pairing f hf h - L (∑ j ∈ s, (extract j f).val) = 0
    rw [map_sum]; simp_rw [hproj]
    by_cases hn : n∈s
    · simp [hn]
    · simp [hn,pair_eigen hF hf he v n (fun heq => hn ((hs n).mpr heq)),h]
  have uz : u =ᵐ[uniform d] 0 := by
    by_contra hne
    obtain ⟨v,n,hv⟩ := harmonic_detects hF hu hne hr hue
    exact hv (hpu v n)
  filter_upwards [uz] with x hx
  rw [←gx]; exact sub_eq_zero.mp hx

/-- Uniqueness of the individual spherical components for any finite collection of degrees. -/
theorem independent_layers {d : ℕ} (s : Finset ℕ) (v : ∀ n, layer d n)
    (h : (∑ n ∈ s, (v n).val : FunS d)=0) : ∀ n∈s, v n=0 := by
  intro n hn
  apply Subtype.ext; ext x
  let P := projectionPoly d n
  let L := pairing (sectionMap P.eval P.continuous x) (compact_integrable (sectionMap P.eval P.continuous x).continuous)
  have hh := congrArg L h
  simp only [map_sum,map_zero] at hh
  have he (j : ℕ) : L (v j).val = if n=j then (v j).val x else 0 :=
    (eval_pairing _ P.continuous x _).symm.trans (layer_projection j n (v j) x)
  simpa [he,hn] using hh
end

section
open MeasureTheory Polynomial Finset
def cutoffSet (d k : ℕ) (F : ℝ → ℝ) : Set ℝ :=
  insert 0 (Set.range (fun l : Fin (k+1) ↪ Label d =>
    univ.inf' univ_nonempty (fun i => eigenvalue d (l i).1 F)))

/-- The kth largest nonnegative eigenvalue, with the first position numbered zero. -/
def ordered (d k : ℕ) (F : ℝ → ℝ) := sSup (cutoffSet d k F)

theorem slot_count (d n : ℕ) : ⌊mass d n⌋₊ = Module.finrank ℝ (layer d n) := by simp [mass_finrank]

theorem eigen_le_one (d n : ℕ) {c β : ℝ} (hc : 0<c) (hβ : 0<β) (hb : β≤2) :
    eigenvalue d n (chord c β) ≤ 1 := by
  have ht := chord_trace d c hβ
  have hn (k : ℕ) : 0 ≤ (Module.finrank ℝ (layer d k) : ℝ)*eigenvalue d k (chord c β) :=
    mul_nonneg (Nat.cast_nonneg _) (positive_eigen d k hc hβ hb)
  have hle := ht.summable.le_tsum n (fun k _ => hn k)
  rw [ht.tsum_eq] at hle
  have hp := mass_pos d n
  rw [mass_finrank] at hp
  have h1 : (1:ℝ) ≤ Module.finrank ℝ (layer d n) := by
    exact_mod_cast Nat.succ_le_of_lt (show 0<Module.finrank ℝ (layer d n) by exact_mod_cast hp)
  exact (le_mul_of_one_le_left (positive_eigen d n hc hβ hb) h1).trans hle

theorem ordered_test (d k : ℕ) {F : ℝ → ℝ} (hb : ∀ n, eigenvalue d n F ≤ 1) {q : ℝ} (hq : 0≤q) :
    q < ordered d k F ↔ ∃ l : Fin (k+1) ↪ Label d, ∀ i, q < eigenvalue d (l i).1 F := by
  classical
  have hbdd : BddAbove (cutoffSet d k F) := by
    refine ⟨1,?_⟩
    rintro r (h|⟨l,rfl⟩)
    · subst r; norm_num
    · exact (inf'_le _ (mem_univ (0 : Fin (k+1)))).trans (hb _)
  rw [ordered,lt_csSup_iff hbdd ⟨0,Set.mem_insert _ _⟩]
  constructor
  · rintro ⟨r,hr,hl⟩
    rcases hr with he|⟨l,rfl⟩
    · subst r; linarith
    · exact ⟨l,fun i => hl.trans_le (inf'_le _ (mem_univ i))⟩
  · rintro ⟨l,hl⟩
    refine ⟨_,Set.mem_insert_of_mem _ ⟨l,rfl⟩,?_⟩
    exact (lt_inf'_iff _).mpr (fun i _ => hl i)
end

section
open Polynomial MeasureTheory Finset Filter
open scoped Topology
theorem mode_eq {d : ℕ} (v : S d) (n : ℕ) : mode v n = harmonic v n := by ext x; exact (harmonic_eval v x n).symm
theorem sector_eq (d n : ℕ) : sector d n = layer d n := by simp [sector,layer,mode_eq]

theorem sector_norm {d : ℕ} (n : ℕ) : 0 < (profile d n n).eval 1 := profile_at_one_pos d n

theorem full :
    ∀ (d : ℕ) (c β : ℝ), 0<c → 1≤β →
    let F := chord c β
    (∀ n, Tendsto (fun N => polyValue d n (approximation F N)) atTop (𝓝 (value d n F))) ∧
    (∀ n, Module.finrank ℝ (sector d n) = ⌊mass d n⌋₊ ∧ 0 < mass d n ∧
      ∀ v x : S d, (∫ y, kernel c β x y * mode v n y ∂uniform d) = value d n F * mode v n x) ∧
    (∀ r : ℝ, r≠0 → ((∃ f, isEigen (d:=d) c β r f) ↔ ∃ n, r=value d n F)) ∧
    (∀ r : ℝ, r≠0 → {n | value d n F=r}.Finite ∧
      ∀ (s : Finset ℕ), (∀ n, n∈s ↔ value d n F=r) → ∀ f, isEigen (d:=d) c β r f →
        ∃ u : ∀ n, sector d n, f =ᵐ[uniform d] fun x => ∑ n ∈ s, (u n).val x) ∧
    (∀ (s : Finset ℕ) (u : ∀ n, sector d n), (∑ n ∈ s, (u n).val : FunS d)=0 → ∀ n∈s, u n=0) ∧
    (HasSum (fun n => (⌊mass d n⌋₊:ℝ) * value d n F) 1) ∧
    (β≤2 → (∀ n, 0≤value d n F) ∧ ∀ k q, 0≤q →
      (q<ranked d k F ↔ ∃ l : Fin (k+1) ↪ Label d, ∀ i, q<value d (l i).1 F)) ∧
    (2<β → ∃ n, value d n F<0) := by
  intro d c β hc hb
  dsimp only
  let F := chord c β
  have hp : 0<β := by linarith
  have hF := continuous_chord c hp
  have hv (n : ℕ) : value d n (chord c β) = eigenvalue d n (chord c β) := (analytic_formula d n _ hF).limUnder_eq
  constructor
  · intro n; rw [hv]; exact analytic_formula d n F hF
  rw [show sector d = layer d from funext (sector_eq d)]
  simp only [slot_count,mode_eq,hv]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro n
    refine ⟨True.intro,mass_pos d n,?_⟩
    intro v x
    exact sphere_eigen v x n c hp
  · intro r hr
    constructor
    · rintro ⟨f,hf,hn,he⟩
      have eqn : ∀ᵐ x ∂uniform d, integralOp F f x=r*f x := by simpa only [F,integralOp,chord_dot] using he
      simpa only [hv] using exhaustive hF (hf.integrable (by norm_num)) hn hr eqn
    · rintro ⟨n,hn⟩
      let g := harmonic (north d) n
      have hm : MemLp (fun x => g x) 2 (uniform d) :=
        g.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hg : ¬ (fun x => g x) =ᵐ[uniform d] 0 := by
        intro h
        have hh := Measure.eq_of_ae_eq h g.continuous continuous_zero
        exact north_harmonic_ne_zero d n (DFunLike.ext _ _ (congrFun hh))
      refine ⟨g,hm,hg,.of_forall (fun x => ?_)⟩
      rw [hn]; exact sphere_eigen (north d) x n c hp
  · intro r hr
    obtain ⟨a,ha⟩ := chord_expansion c hp
    refine ⟨by simpa only [hv] using finite_level (d:=d) ha hr,?_⟩
    intro s hs f hf
    refine ⟨fun n => extract n f,components hF hr s (by simpa only [hv] using hs) (hf.1.integrable (by norm_num)) ?_⟩
    simpa only [F,integralOp,chord_dot] using hf.2.2
  · simpa only [sector_eq] using independent_layers (d:=d)
  · simpa only [hv] using chord_trace d c hp
  · intro hβ
    refine ⟨fun n => positive_eigen d n hc hp hβ,?_⟩
    intro k q hq
    change q < ranked d k F ↔ _
    rw [show ranked d k F=ordered d k F by dsimp only [F,ranked,ordered,cutoffSet]; simp only [hv]]
    simpa only [hv] using ordered_test d k (fun n => eigen_le_one d n hc hp hβ) hq
  · intro hβ
    simpa only [hv] using negative_eigen d hc hβ
end

end OMA.S_mo_391248

theorem OMA.solution : type_of% @OMA.S_mo_391248.main := OMA.S_mo_391248.full
