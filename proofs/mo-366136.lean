import OMAStatements.S_mo_366136

noncomputable section
open Filter
open scoped Topology
namespace OMA.S_mo_366136

theorem weights_bounded (r n : ℕ) : ‖weights r n‖ ≤ 1 := by
  induction r generalizing n with
  | zero => simp [weights,norm_pow]
  | succ r ih =>
    have hd : ‖delayed (weights r) n‖ ≤ 1 := by cases n <;> simp [delayed,ih]
    rw [weights,norm_div]
    rw [show ‖(3:ℂ)‖ = 3 by norm_num,div_le_iff₀ (by norm_num)]
    calc
      _ ≤ ‖weights r n‖ + ‖2 * delayed (weights r) n‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]; linarith [ih n]

theorem stationary_tail (r n : ℕ) (h : r ≤ n) : weights r n = (-1)^n := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change (weights r (m+1) - 2*weights r m)/3 = _
    rw [ih _ (by omega),ih _ (by omega),pow_succ]
    ring

theorem generating_sum (r : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun n => weights r n * z^n) (generating r z) := by
  induction r with
  | zero =>
    have h := hasSum_geometric_of_norm_lt_one (by simpa using hz : ‖-z‖<1)
    rw [show generating 0 z = (1-(-z))⁻¹ by simp [generating]]
    apply h.congr_fun; intro n
    change (-1:ℂ)^n*z^n = (-z)^n
    rw [← mul_pow,neg_one_mul]
  | succ r ih =>
    have hd : HasSum (fun n => delayed (weights r) n * z^n) (z*generating r z) := by
      rw [← hasSum_nat_add_iff' 1]
      simpa [delayed,pow_succ,mul_comm z,mul_assoc] using ih.mul_right z
    have hs := (ih.sub (hd.mul_left 2)).mul_right (3:ℂ)⁻¹
    have heq : generating (r+1) z = (generating r z - 2*(z*generating r z))*3⁻¹ := by
      unfold generating; rw [pow_succ]; ring
    rw [heq]; apply hs.congr_fun; intro n; dsimp [weights]; ring

theorem coeff_dyadic (r m : ℕ) : coefficient r (2^m) = weights r m := by
  simp [coefficient,Nat.log_pow (by decide : 1<2)]

theorem coeff_bound (r n : ℕ) : ‖coefficient r n‖ ≤ 1 := by
  unfold coefficient; split <;> simp [weights_bounded]

theorem dyadic_term (r m : ℕ) (s : ℂ) :
    LSeries.term (coefficient r) s (2^m) = weights r m * zvar s^m := by
  rw [LSeries.term_of_ne_zero (by positivity),coeff_dyadic]
  push_cast
  have h : ((2:ℂ)^m)^s = ((2:ℂ)^s)^m := by
    simpa only [Nat.cast_ofNat] using (Complex.natCast_cpow_natCast_mul 2 m s).symm.trans
      (Complex.cpow_nat_mul (2:ℕ) m s)
  rw [h,zvar,Complex.cpow_neg,inv_pow,div_eq_mul_inv]

theorem outside (r : ℕ) (s : ℂ) (n : ℕ) (h : n ∉ Set.range (fun m : ℕ => 2^m : ℕ → ℕ)) :
    LSeries.term (coefficient r) s n = 0 := by
  have hn : 2^(Nat.log 2 n) ≠ n := fun he => h ⟨_,he⟩
  simp [LSeries.term,coefficient,hn]

theorem zvar_norm {s : ℂ} (hs : 0 < s.re) : ‖zvar s‖<1 := by
  change ‖((2:ℝ):ℂ)^(-s)‖ < 1
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num),Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hs)

theorem series_sum (r : ℕ) (s : ℂ) (hs : 0 < s.re) :
    LSeriesHasSum (coefficient r) s (value r s) := by
  have inj : Function.Injective (fun m : ℕ => (2:ℕ)^m) :=
    (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective
  apply (inj.hasSum_iff (outside r s)).mp
  simpa only [Function.comp_def,dyadic_term,value] using generating_sum r (zvar s) (zvar_norm hs)

theorem zvar_one : zvar 1 = (1/2:ℂ) := by simp [zvar,Complex.cpow_neg]

theorem partial_dyadic (r M : ℕ) : partialSum (coefficient r) (2^M) =
    ∑ m ∈ Finset.range (M+1), weights r m * (1/2:ℂ)^m := by
  classical
  let f := LSeries.term (coefficient r) 1
  let s := (Finset.range (M+1)).image (fun m : ℕ => (2:ℕ)^m)
  have inc : s ⊆ Finset.range (2^M+1) := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hn
    have hm' : m ≤ M := by simpa using hm
    exact Finset.mem_range_succ_iff.mpr (Nat.pow_le_pow_right (by decide) hm')
  change ∑ n ∈ Finset.range _, f n = _
  rw [← Finset.sum_subset inc]
  · unfold s; rw [Finset.sum_image]
    · simp only [f,dyadic_term,zvar_one]
    · exact fun _ _ _ _ h => (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective h
  · intro n hn hns
    apply outside
    rintro ⟨m,rfl⟩
    apply hns
    apply Finset.mem_image.mpr
    refine ⟨m,?_,rfl⟩
    apply Finset.mem_range_succ_iff.mpr
    exact (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).le_iff_le.mp
      (Finset.mem_range_succ_iff.mp hn)

theorem zanalytic : AnalyticAt ℂ zvar 1 := by
  change AnalyticAt ℂ (fun s : ℂ => (2:ℂ)^(-s)) 1
  simp only [Complex.cpow_def_of_ne_zero (by norm_num : (2:ℂ)≠0)]
  fun_prop

theorem bump_analytic : AnalyticAt ℂ bump 1 :=
  analyticAt_const.sub (analyticAt_const.mul zanalytic)

theorem bump_one : bump 1 = 0 := by rw [bump,zvar_one]; norm_num

theorem bump_deriv : HasDerivAt bump (Complex.log 2) 1 := by
  have hz := (hasDerivAt_id (1:ℂ)).neg.const_cpow (c := (2:ℂ)) (Or.inl (by norm_num))
  have h := (hz.const_mul 2).const_sub (1:ℂ)
  change HasDerivAt bump (-(2 * (2 ^ (-1:ℂ) * Complex.log 2 * -1))) 1 at h
  convert h using 1 <;> norm_num [Complex.cpow_neg_one] <;> ring

theorem logtwo_ne : Complex.log 2 ≠ 0 := by
  intro h
  have := congrArg Complex.exp h
  norm_num [Complex.exp_log] at this

theorem local_order (r : ℕ) : AnalyticAt ℂ (value r) 1 ∧ analyticOrderAt (value r) 1 = r := by
  let A : ℂ → ℂ := fun s => bump s / 3
  let B : ℂ → ℂ := fun s => (1+zvar s)⁻¹
  have ha : AnalyticAt ℂ A 1 := bump_analytic.div analyticAt_const (by norm_num)
  have h0 : 1 + zvar 1 ≠ 0 := by rw [zvar_one]; norm_num
  have hb : AnalyticAt ℂ B 1 := (analyticAt_const.add zanalytic).inv h0
  have hv : value r = (A^r)*B := by funext s; simp [A,B,value,generating,bump,div_eq_mul_inv]
  rw [hv]
  refine ⟨(ha.pow r).mul hb,?_⟩
  have hau : analyticOrderAt A 1 = 1 := by
    apply ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    · simp [A,bump_one]
    · change deriv (fun s => bump s / 3) 1 ≠ 0
      rw [(bump_deriv.div_const 3).deriv]; exact div_ne_zero logtwo_ne (by norm_num)
  have hbu : analyticOrderAt B 1 = 0 := hb.analyticOrderAt_eq_zero.mpr (inv_ne_zero h0)
  rw [analyticOrderAt_mul (ha.pow r) hb,analyticOrderAt_pow ha,hau,hbu]
  simp

theorem exact_tail (r M : ℕ) (h : r ≤ M+1) :
    value r 1 - partialSum (coefficient r) (2^M) = (-1/2:ℂ)^(M+1) * (2/3) := by
  rw [partial_dyadic]
  have hs := generating_sum r (zvar 1) (zvar_norm (s := 1) (by norm_num))
  change HasSum _ (value r 1) at hs
  rw [zvar_one] at hs
  have ht := (hasSum_nat_add_iff' (M+1)).mpr hs
  have hg := (hasSum_geometric_of_norm_lt_one (by norm_num : ‖(-1/2:ℂ)‖<1)).mul_right
    ((-1/2:ℂ)^(M+1))
  have hr : HasSum (fun n : ℕ => weights r (n+(M+1)) * (1/2:ℂ)^(n+(M+1)))
      (((1-(-1/2:ℂ))⁻¹) * (-1/2:ℂ)^(M+1)) := by
    apply hg.congr_fun; intro n
    rw [stationary_tail _ _ (by omega),← mul_pow,pow_add]
    norm_num
  rw [ht.unique hr]; ring

theorem correction_term (s : ℂ) (n : ℕ) :
    LSeries.term correction s n =
      (if n=1 then 1 else 0) - (if n=2 then 2*zvar s else 0) := by
  by_cases h : n=1
  · subst n; simp [LSeries.term,correction]
  by_cases h' : n=2
  · subst n; simp [LSeries.term,correction,zvar,Complex.cpow_neg,div_eq_mul_inv]
  simp [LSeries.term,correction,h,h']

theorem correction_sum (s : ℂ) : LSeriesHasSum correction s (bump s) := by
  exact ((hasSum_ite_eq (1:ℕ) (1:ℂ)).sub (hasSum_ite_eq (2:ℕ) (2*zvar s))).congr_fun
    (correction_term s)

theorem same_partial (a : ℕ → ℂ) {N : ℕ} (hN : 2 ≤ N) :
    partialSum (a+correction) N = partialSum a N := by
  simp only [partialSum,LSeries.term_add_apply,Finset.sum_add_distrib,correction_term,
    Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq',Finset.mem_range,zvar_one,show 1<N+1 by omega,
    show 2<N+1 by omega]

theorem alter_order (F : ℂ → ℂ) (hF : AnalyticAt ℂ F 1) (hF0 : F 1=0) (hD : deriv F 1=0) :
    AnalyticAt ℂ (F+bump) 1 ∧ analyticOrderAt (F+bump) 1 = 1 := by
  have ha := hF.add bump_analytic
  refine ⟨ha,ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [hF0,bump_one]) ?_⟩
  rw [(hF.differentiableAt.hasDerivAt.add bump_deriv).deriv,hD,zero_add]
  exact logtwo_ne

theorem full :
    (∀ (a : ℕ → ℂ) (F : ℂ → ℂ), AnalyticAt ℂ F 1 → F 1=0 → deriv F 1=0 →
      (∀ s : ℂ, 1<s.re → LSeriesHasSum a s (F s)) →
      (∀ s : ℂ, 1<s.re → LSeriesHasSum (a+correction) s ((F+bump) s)) ∧
      AnalyticAt ℂ (F+bump) 1 ∧ analyticOrderAt (F+bump) 1 = 1 ∧
      ∀ N : ℕ, 2≤N → partialSum (a+correction) N = partialSum a N) ∧
    (∀ r : ℕ, (∀ n, ‖coefficient r n‖ ≤ 1) ∧
      (∀ s : ℂ, 0<s.re → LSeriesHasSum (coefficient r) s (value r s)) ∧
      AnalyticAt ℂ (value r) 1 ∧ analyticOrderAt (value r) 1 = r ∧
      ∀ M : ℕ, r ≤ M+1 →
        value r 1 - partialSum (coefficient r) (2^M) = (-1/2:ℂ)^(M+1) * (2/3)) := by
  constructor
  · intro a F ha hz hd hs
    exact ⟨fun s h => (hs s h).add (correction_sum s),(alter_order F ha hz hd).1,
      (alter_order F ha hz hd).2,fun _ h => same_partial a h⟩
  · intro r
    exact ⟨coeff_bound r,series_sum r,(local_order r).1,(local_order r).2,exact_tail r⟩

end OMA.S_mo_366136

theorem OMA.solution : type_of% @OMA.S_mo_366136.main := by
  exact OMA.S_mo_366136.full
