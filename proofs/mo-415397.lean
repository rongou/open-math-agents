import OMAStatements.S_mo_415397

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace OMA.S_mo_415397

theorem reverse_sum (u : ℝ) (y b : ℕ → ℝ) (N : ℕ) :
    quadrature u (reversePath N y) (reversePath N b) N = -quadrature (1-u) y b N := by
  unfold quadrature
  rw [← Finset.sum_range_reflect (fun i => ((1-(1-u))*y i + (1-u)*y (i+1)) * (b (i+1)-b i)) N,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have ha : N-1-i+1 = N-i := by omega
  have hb : N-(i+1) = N-1-i := by omega
  simp only [reversePath,ha,hb]
  ring

theorem level (u : ℝ) (b : ℕ → ℝ) (N : ℕ) :
    quadrature u b b N = (b N ^2 - b 0 ^2)/2 + (u-1/2)*variation b N := by
  induction N with
  | zero => simp [quadrature,variation]
  | succ n ih =>
    simp only [quadrature,variation,Finset.sum_range_succ] at ih ⊢
    linarith only [ih, (show ((1-u)*b n + u*b (n+1)) * (b (n+1)-b n) =
      ((b (n+1))^2-(b n)^2)/2 + (u-1/2)*(b (n+1)-b n)^2 by ring),
      (show (u-1/2)*(∑ i ∈ Finset.range n, (b (i+1)-b i)^2 + (b (n+1)-b n)^2) =
        (u-1/2)*(∑ i ∈ Finset.range n, (b (i+1)-b i)^2) + (u-1/2)*(b (n+1)-b n)^2 by ring)]

theorem level_limit (u s e t : ℝ) (b : ℕ → ℕ → ℝ) (N : ℕ → ℕ)
    (h0 : ∀ k, b k 0 = s) (hN : ∀ k, b k (N k) = e)
    (hq : Tendsto (fun k => variation (b k) (N k)) atTop (𝓝 t)) :
    Tendsto (fun k => quadrature u (b k) (b k) (N k)) atTop
      (𝓝 ((e^2 - s^2)/2 + (u-1/2)*t)) := by
  simpa only [level,h0,hN] using! (hq.const_mul (u-1/2)).const_add ((e^2-s^2)/2)

theorem density_deriv {U : ℝ → ℝ} (hU : ContDiff ℝ 1 U) (x : ℝ) :
    HasDerivAt (density U) (-deriv U x * density U x) x := by
  unfold density
  simpa [mul_comm] using! ((hU.differentiable (by norm_num) x).hasDerivAt.neg.exp)

theorem mobility_deriv {D U : ℝ → ℝ} (hD : ContDiff ℝ 1 D) (hU : ContDiff ℝ 1 U) (x : ℝ) :
    HasDerivAt (fun y => D y * density U y)
      (deriv D x * density U x + D x * (-deriv U x * density U x)) x :=
  ((hD.differentiable (by norm_num) x).hasDerivAt).fun_mul (density_deriv hU x)

theorem flux_eq (u : ℝ) {D U : ℝ → ℝ} (hD : ContDiff ℝ 1 D) (hU : ContDiff ℝ 1 U) (x : ℝ) :
    current u D U x = (u-1)*deriv D x*density U x := by
  rw [current,(mobility_deriv hD hU x).deriv]; ring

theorem zero_flux (u : ℝ) {D U : ℝ → ℝ} (hD : ContDiff ℝ 1 D) (hU : ContDiff ℝ 1 U) :
    (∀ x, current u D U x = 0) ↔ u = 1 ∨ ∀ x, deriv D x = 0 := by
  simp_rw [flux_eq u hD hU]
  constructor
  · intro h
    by_cases hu : u=1
    · exact Or.inl hu
    · refine Or.inr fun x => ?_
      have hρ : density U x ≠ 0 := (Real.exp_pos _).ne'
      exact (mul_eq_zero.mp ((mul_eq_zero.mp (h x)).resolve_right hρ)).resolve_left (sub_ne_zero.mpr hu)
  · rintro (rfl|h) x
    · simp
    · simp [h]

theorem green {D U f g : ℝ → ℝ} (hD : ContDiff ℝ 1 D) (hU : ContDiff ℝ 1 U)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (cg : HasCompactSupport g) :
    (∫ x : ℝ, g x * generator 1 D U f x * density U x) =
      -(∫ x : ℝ, deriv g x * (D x * density U x * deriv f x)) := by
  let v := fun x => D x * density U x * deriv f x
  let v' := fun x => generator 1 D U f x * density U x
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv' 
  have hv (x : ℝ) : HasDerivAt v (v' x) x := by
    have dh := (mobility_deriv hD hU x).fun_mul ((hf'.differentiable (by norm_num) x).hasDerivAt)
    apply dh.congr_deriv
    simp [v',generator]
    ring
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hρ : Continuous (density U) := continuous_iff_continuousAt.mpr fun x => (density_deriv hU x).continuousAt
  have cv' : Continuous v' := by
    dsimp [v',generator]
    fun_prop (disch := first | exact hρ | exact hD.continuous | exact hD.continuous_deriv_one |
      exact hU.continuous_deriv_one | exact hf'.continuous | exact hf'.continuous_deriv_one)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := g) (u' := deriv g) (v := v) (v' := v')
    (fun x _ => (hg.differentiable (by norm_num) x).hasDerivAt) (fun x _ => hv x)
    ((hg.continuous.mul cv').integrable_of_hasCompactSupport (cg.mul_right))
    ((hg.continuous_deriv_one.mul cv).integrable_of_hasCompactSupport (cg.deriv.mul_right))
    ((hg.continuous.mul cv).integrable_of_hasCompactSupport (cg.mul_right))
  simpa [v,v',mul_assoc] using h

theorem edge_balance (D U : ℝ → ℝ) (x h : ℝ) :
    density U x * rate D U x h = density U (x+2*h) * rate D U (x+2*h) (-h) := by
  by_cases hh : h=0
  · simp [hh,rate]
  have hr (y : ℝ) : density U y ≠ 0 := (Real.exp_pos _).ne'
  unfold rate
  rw [show x+2*h+ -h = x+h by ring]
  field_simp [hr,hh]
  <;> ring

theorem rate_moments {D U : ℝ → ℝ} (hD : ContDiff ℝ 1 D) (hU : ContDiff ℝ 1 U) (x : ℝ) :
    Tendsto (fun h => (2*h)*(rate D U x h-rate D U x (-h))) (𝓝[≠] 0)
      (𝓝 (-D x * deriv U x + deriv D x)) ∧
    Tendsto (fun h => (2*h)^2 / 2 * (rate D U x h+rate D U x (-h))) (𝓝[≠] 0)
      (𝓝 (D x)) := by
  let c := fun y => D y * density U y
  let c' := deriv D x * density U x + D x * (-deriv U x * density U x)
  have hc : HasDerivAt c c' x := mobility_deriv hD hU x
  have hp : HasDerivAt (fun h => c (x+h)) c' 0 := by
    simpa using! (show HasDerivAt c c' (x+0) by simpa using hc).comp 0 ((hasDerivAt_id 0).const_add x)
  have hm : HasDerivAt (fun h => c (x-h)) (-c') 0 := by
    simpa using! (show HasDerivAt c c' (x-0) by simpa using hc).comp 0 ((hasDerivAt_id 0).const_sub x)
  have hr : density U x ≠ 0 := (Real.exp_pos _).ne'
  constructor
  · have h := ((hp.sub hm).tendsto_slope_zero).div_const (2*density U x)
    have hv : (c' - -c') / (2*density U x) = -D x*deriv U x+deriv D x := by
      dsimp [c']; field_simp; ring
    rw [hv] at h
    apply Tendsto.congr' _ h
    filter_upwards [self_mem_nhdsWithin (α := ℝ) (a := 0) (s := {0}ᶜ)] with t ht
    have ht' : t ≠ 0 := ht
    simp [rate,c,smul_eq_mul,sub_eq_add_neg]
    field_simp [ht',hr]
    <;> ring
  · have h := (hp.continuousAt.tendsto.add hm.continuousAt.tendsto).div_const (2*density U x)
    have hv : (c (x+0)+c (x-0))/(2*density U x) = D x := by
      simp only [add_zero,sub_zero,c]; field_simp; ring
    rw [hv] at h
    apply Tendsto.congr' _ (h.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin (α := ℝ) (a := 0) (s := {0}ᶜ)] with t ht
    have ht' : t ≠ 0 := ht
    simp [rate,c,sub_eq_add_neg]
    field_simp [ht',hr]
    <;> ring

theorem gaussian_four (v : ℝ≥0) :
    (∫ x : ℝ, x^4 ∂gaussianReal 0 v) = 3*(v:ℝ)^2 := by
  let e := fun t : ℝ => Real.exp ((v:ℝ)*t^2/2)
  have h (x : ℝ) : HasDerivAt e ((v:ℝ)*x*e x) x := by
    convert (((((hasDerivAt_id x).pow 2).const_mul (v:ℝ)).div_const 2).exp) using 1 <;> simp [e] <;> ring
  have h₁ : deriv e = fun x => (v:ℝ)*x*e x := funext fun x => (h x).deriv
  have h₂ : deriv (fun x : ℝ => (v:ℝ)*x*e x) = fun x => ((v:ℝ)+(v:ℝ)^2*x^2)*e x := by
    funext x
    exact (((hasDerivAt_id x).const_mul (v:ℝ)).mul (h x)).deriv.trans (by simp [id]; ring)
  have h₃ : deriv (fun x : ℝ => ((v:ℝ)+(v:ℝ)^2*x^2)*e x) =
      fun x => (3*(v:ℝ)^2*x+(v:ℝ)^3*x^3)*e x := by
    funext x
    have hpoly := ((((hasDerivAt_id x).pow 2).const_mul ((v:ℝ)^2)).const_add (v:ℝ)).mul (h x)
    exact hpoly.deriv.trans (by simp [id]; ring)
  have h₄ : deriv (fun x : ℝ => (3*(v:ℝ)^2*x+(v:ℝ)^3*x^3)*e x) 0 = 3*(v:ℝ)^2 := by
    have hp := (((hasDerivAt_id (0:ℝ)).const_mul (3*(v:ℝ)^2)).add
      (((hasDerivAt_id (0:ℝ)).pow 3).const_mul ((v:ℝ)^3))).mul (h 0)
    exact hp.deriv.trans (by simp [e,id])
  have hm := iteratedDeriv_mgf_zero (X:=id) (μ:=gaussianReal 0 v) (by simp) 4
  have he : mgf id (gaussianReal 0 v) = e := by rw [mgf_id_gaussianReal]; simp [e]
  change _ = (∫ x : ℝ, x^4 ∂gaussianReal 0 v) at hm
  rw [← hm,he]
  change iteratedDeriv (3+1) e 0 = _
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,h₁,h₂,h₃,h₄]

theorem gaussian_two (v : ℝ≥0) : (∫ x : ℝ, x^2 ∂gaussianReal 0 v) = v := by
  have h := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_sub (memLp_id_gaussianReal 2)] at h
  simpa using h

theorem law_square {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0} (h : HasLaw X (gaussianReal 0 v) P) :
    MemLp (fun w => (X w)^2) 2 P ∧ (∫ w, (X w)^2 ∂P) = v ∧
      variance (fun w => (X w)^2) P = 2 * (v:ℝ)^2 := by
  have h4 : MemLp X 4 P := h.hasGaussianLaw.memLp (by norm_num)
  have h2 : MemLp (fun w => (X w)^2) 2 P := by
    let H : ENNReal.HolderTriple 4 4 2 := ⟨by
      change (((4:ℝ≥0):ℝ≥0∞))⁻¹ + ((↑(4:ℝ≥0):ℝ≥0∞))⁻¹ = ((↑(2:ℝ≥0):ℝ≥0∞))⁻¹
      simp only [← ENNReal.coe_inv (show (4:ℝ≥0) ≠ 0 by norm_num),
        ← ENNReal.coe_inv (show (2:ℝ≥0) ≠ 0 by norm_num), ← ENNReal.coe_add, ENNReal.coe_inj]
      norm_num⟩
    simpa [pow_two] using! h4.mul h4 (r := (2:ℝ≥0∞))
  have he := (h.integral_comp (f := fun x : ℝ => x^2) (by fun_prop)).trans (gaussian_two v)
  have hf := (h.integral_comp (f := fun x : ℝ => x^4) (by fun_prop)).trans (gaussian_four v)
  change (∫ w, (X w)^2 ∂P) = v at he
  change (∫ w, (X w)^4 ∂P) = _ at hf
  refine ⟨h2,he,?_⟩
  rw [variance_eq_sub h2, he]
  change (∫ w, ((X w)^2)^2 ∂P) - (v:ℝ)^2 = _
  simp_rw [← pow_mul]
  norm_num
  linarith

theorem brownian_variation {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {τ : ℕ → ℝ≥0} (hτ : Monotone τ) (N : ℕ) :
    (∫ w, variation (fun i => B (τ i) w) N ∂P) = (τ N : ℝ) - τ 0 ∧
    (∫ w, (variation (fun i => B (τ i) w) N - ((τ N : ℝ) - τ 0))^2 ∂P) =
      2 * ∑ i ∈ Finset.range N, ((τ (i+1) : ℝ) - τ i)^2 := by
  let X : ℕ → Ω → ℝ := fun i w => B (τ (i+1)) w - B (τ i) w
  let Y : ℕ → Ω → ℝ := fun i w => (X i w)^2
  let d : ℕ → ℝ := fun i => (τ (i+1) : ℝ) - τ i
  have hj (i : ℕ) : MemLp (Y i) 2 P ∧ (∫ w, Y i w ∂P) = d i ∧ variance (Y i) P = 2*(d i)^2 := by
    have h := law_square (hB.hasLaw_sub (τ (i+1)) (τ i))
    have hi : (τ i : ℝ) ≤ τ (i+1) := hτ (Nat.le_succ _)
    simpa [Y,X,d,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hi),Pi.sub_apply] using! h
  let Q : Ω → ℝ := ∑ i ∈ Finset.range N, Y i
  have hq (w : Ω) : Q w = variation (fun i => B (τ i) w) N := by simp [Q,Y,X,variation]
  have hex : (∫ w, Q w ∂P) = (τ N : ℝ) - τ 0 := by
    simp only [Q,Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hj i).1.integrable (by norm_num))]
    simpa only [(fun i => (hj i).2.1),d] using Finset.sum_range_sub (fun i => (τ i : ℝ)) N
  refine ⟨by simpa only [hq] using hex,?_⟩
  have hi : iIndepFun X P := hB.hasIndepIncrements.nat hτ
  have hs : iIndepFun Y P := hi.comp (fun _ (x:ℝ) => x^2) (by fun_prop)
  have hv : variance Q P = ∑ i ∈ Finset.range N, variance (Y i) P :=
    IndepFun.variance_sum (fun i _ => (hj i).1) (fun _ _ _ _ hij => hs.indepFun hij)
  have hmeas : AEMeasurable Q P := by
    exact (memLp_finsetSum' _ (fun i _ => (hj i).1)).aemeasurable
  rw [variance_eq_integral hmeas, hex] at hv
  simpa only [hq, (fun i => (hj i).2.2), ← Finset.mul_sum,d] using hv

theorem brownian_level {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {τ : ℕ → ℝ≥0} (hτ : Monotone τ) (u : ℝ) (N : ℕ) :
    (∫ w, (quadrature u (fun i => B (τ i) w) (fun i => B (τ i) w) N -
      ((B (τ N) w ^ 2 - B (τ 0) w ^ 2)/2 + (u-1/2)*((τ N:ℝ) - τ 0)))^2 ∂P) =
      (u-1/2)^2 * (2 * ∑ i ∈ Finset.range N, ((τ (i+1):ℝ) - τ i)^2) := by
  calc
    _ = ∫ w, (u-1/2)^2 * (variation (fun i => B (τ i) w) N - ((τ N:ℝ) - τ 0))^2 ∂P := by
      apply integral_congr_ae; filter_upwards with w; rw [level]; ring
    _ = _ := by rw [integral_const_mul,(brownian_variation hB hτ N).2]

theorem mesh_error {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {τ : ℕ → ℝ≥0} (hτ : Monotone τ) (u : ℝ) (N : ℕ) (δ : ℝ)
    (hδ : ∀ i < N, (τ (i+1):ℝ) - τ i ≤ δ) :
    (∫ w, (quadrature u (fun i => B (τ i) w) (fun i => B (τ i) w) N -
      ((B (τ N) w ^ 2 - B (τ 0) w ^ 2)/2 + (u-1/2)*((τ N:ℝ) - τ 0)))^2 ∂P) ≤
      2*(u-1/2)^2 * (((τ N:ℝ)-τ 0)*δ) := by
  rw [brownian_level hB hτ]
  have hd (i : ℕ) : 0 ≤ (τ (i+1):ℝ)-τ i := sub_nonneg.mpr (hτ (Nat.le_succ i))
  have hs : (∑ i ∈ Finset.range N, ((τ (i+1):ℝ)-τ i)^2) ≤
      ((τ N:ℝ)-τ 0)*δ := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, ((τ (i+1):ℝ)-τ i)*δ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (hδ i (Finset.mem_range.mp hi)) (hd i)
      _ = _ := by rw [← Finset.sum_mul,Finset.sum_range_sub (fun i => (τ i:ℝ))]
  calc
    _ = (2*(u-1/2)^2) * (∑ i ∈ Finset.range N, ((τ (i+1):ℝ)-τ i)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

theorem adjoint_unique (u : ℝ) :
    (∀ (y b : ℕ → ℝ) N, quadrature u (reversePath N y) (reversePath N b) N =
      -quadrature 0 y b N) ↔ u = 1 := by
  constructor
  · intro h
    have hv := h (fun i => (i:ℝ)) (fun i => (i:ℝ)) 1
    rw [reverse_sum] at hv
    simp [quadrature] at hv
    linarith
  · rintro rfl y b N
    simpa using reverse_sum 1 y b N

theorem full :
    (∀ u : ℝ, (∀ (y b : ℕ → ℝ) N, quadrature u (reversePath N y) (reversePath N b) N =
      -quadrature 0 y b N) ↔ u = 1) ∧
    (∀ (u : ℝ) (b : ℕ → ℝ) N, quadrature u b b N =
      (b N^2 - b 0^2)/2 + (u-1/2)*variation b N) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {B : ℝ≥0 → Ω → ℝ}, IsPreBrownianReal B P →
        ∀ (τ : ℕ → ℝ≥0), Monotone τ → ∀ (N : ℕ) (u δ : ℝ),
        (∀ i < N, (τ (i+1):ℝ) - τ i ≤ δ) →
        (∫ w, (quadrature u (fun i => B (τ i) w) (fun i => B (τ i) w) N -
          ((B (τ N) w ^ 2 - B (τ 0) w ^ 2)/2 + (u-1/2)*((τ N:ℝ) - τ 0)))^2 ∂P) ≤
          2*(u-1/2)^2 * (((τ N:ℝ)-τ 0)*δ)) ∧
    (∀ (D U : ℝ → ℝ), ContDiff ℝ 1 D → ContDiff ℝ 1 U →
      (∀ u, (∀ x, current u D U x = 0) ↔ u = 1 ∨ ∀ x, deriv D x = 0) ∧
      (∀ (f g : ℝ → ℝ), ContDiff ℝ 2 f → ContDiff ℝ 1 g → HasCompactSupport g →
        (∫ x : ℝ, g x * generator 1 D U f x * density U x) =
          -(∫ x : ℝ, deriv g x * (D x * density U x * deriv f x))) ∧
      (∀ x h, density U x * rate D U x h = density U (x+2*h) * rate D U (x+2*h) (-h)) ∧
      (∀ x, Tendsto (fun h => (2*h)*(rate D U x h-rate D U x (-h))) (𝓝[≠] 0)
        (𝓝 (-D x * deriv U x + deriv D x)) ∧
        Tendsto (fun h => (2*h)^2 / 2 * (rate D U x h+rate D U x (-h))) (𝓝[≠] 0)
          (𝓝 (D x)))) := by
  refine ⟨adjoint_unique, level, ?_, ?_⟩
  · intro Ω _ P _ B hB τ hτ N u δ hδ
    exact mesh_error hB hτ u N δ hδ
  · intro D U hD hU
    exact ⟨fun u => zero_flux u hD hU, fun _ _ hf hg cg => green hD hU hf hg cg,
      edge_balance D U, rate_moments hD hU⟩

end OMA.S_mo_415397

theorem OMA.solution : type_of% @OMA.S_mo_415397.main := by
  exact OMA.S_mo_415397.full
