import OMAReductions.R_wp_generalized_riemann_hypothesis_for_selberg_class_R2

-- Credit: @bigdegenenergy
open Complex Filter Set LSeries Asymptotics
open scoped Topology
open OMA.S_wp_generalized_riemann_hypothesis_for_selberg_class

private lemma logCoeff {a b : ℕ → ℂ}
    (ha : ∀ z : ℂ, 1 < z.re → LSeriesSummable a z)
    (hb : ∀ z : ℂ, 1 < z.re → LSeriesSummable b z)
    (hab : ∀ z : ℂ, 1 < z.re → LSeries a z = exp (LSeries b z))
    {n : ℕ} (hn : n ≠ 0) : logMul a n = convolution a (logMul b) n := by
  have ltA {f : ℕ → ℂ} (hf : ∀ z : ℂ, 1 < z.re → LSeriesSummable f z)
      {z : ℂ} (hz : 2 < z.re) : abscissaOfAbsConv f < z.re :=
    (hf 2 (by norm_num)).abscissaOfAbsConv_le.trans_lt (by exact_mod_cast hz)
  have fin {f : ℕ → ℂ} (hf : LSeriesSummable f 3) : abscissaOfAbsConv f < ⊤ :=
    hf.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  apply eq_of_LSeries_eventually_eq (fin (LSeriesSummable_logMul_of_lt_re (ltA ha (by norm_num))))
    (fin ((ha 3 (by norm_num)).convolution (LSeriesSummable_logMul_of_lt_re (ltA hb (by norm_num))))) _ hn
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
  have h : LSeries a =ᶠ[𝓝 (x : ℂ)] fun z => exp (LSeries b z) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (show 1 < (x : ℂ).re by simpa using (show 1 < x by linarith))] with z hz using hab z hz
  have ha' := LSeries_hasDerivAt (ltA ha (z := (x : ℂ)) hx)
  have hb' := (LSeries_hasDerivAt (ltA hb (z := (x : ℂ)) hx)).cexp
  have he := ha'.unique (hb'.congr_of_eventuallyEq h)
  have hx' : 1 < (x : ℂ).re := by change 1 < x; linarith
  rw [LSeries_convolution' (ha _ hx') (LSeriesSummable_logMul_of_lt_re (ltA hb hx)), hab _ hx']
  linear_combination -he

private lemma primeCut {a b : ℕ → ℂ} {N : ℕ} (ha : ∀ n, N < n → a n = 0)
    (h1 : a 1 = 1) (hc : ∀ n ≠ 0, logMul a n = convolution a (logMul b) n)
    {p k : ℕ} (hp : p.Prime) (hN : N < p) (hk : 0 < k) : b (p^k) = 0 := by
  classical
  have lepow {j : ℕ} (hj : 0 < j) : p ≤ p^j := by
    simpa using (Nat.pow_le_pow_right hp.pos (show 1 ≤ j from hj))
  have h := hc (p^k) (pow_ne_zero _ hp.ne_zero)
  simp only [convolution_def] at h
  have hmem : (1, p^k) ∈ (p^k).divisorsAntidiagonal := by simp [Nat.mem_divisorsAntidiagonal, hp.ne_zero]
  rw [Finset.sum_eq_single_of_mem (1,p^k) hmem] at h
  · simp only [logMul, ha _ (hN.trans_le (lepow hk)), mul_zero, h1, one_mul] at h
    have hne : Complex.log ((p^k : ℕ) : ℂ) ≠ 0 := by
      have hgt : (1 : ℝ) < ((p^k : ℕ) : ℝ) := by exact_mod_cast hp.one_lt.trans_le (lepow hk)
      have hr := Real.log_pos hgt
      simpa only [Complex.ofReal_log (by positivity : (0:ℝ) ≤ ((p^k : ℕ) : ℝ)), ofReal_natCast] using (Complex.ofReal_ne_zero.mpr hr.ne')
    first | exact (mul_eq_zero.mp h.symm).resolve_left hne | exact (mul_eq_zero.mp h.symm).resolve_right hne
  · intro d hd hne
    have he := (Nat.mem_divisorsAntidiagonal.mp hd).1
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp (show d.1 ∣ p^k from ⟨d.2, he.symm⟩)
    cases j with
    | zero => simp at hj; exact False.elim (hne (Prod.ext hj (by simpa [hj] using he)))
    | succ j => rw [ha _ (hN.trans_le (hj ▸ lepow (Nat.zero_lt_succ _))), zero_mul]

private lemma logSum {b : ℕ → ℂ} {N : ℕ} {θ : ℝ}
    (hsup : ∀ n, b n ≠ 0 → ∃ p ≤ N, p.Prime ∧ ∃ k : ℕ, p ^ k = n)
    {C : ℝ} (hb : ∀ n, 1 ≤ n → ‖b n‖ ≤ C * (n : ℝ)^θ)
    {x : ℝ} (hx : θ < x) : LSeriesSummable b x := by
  classical
  let S := (Finset.range (N+1)).filter Nat.Prime
  let g (p : ℕ) : ℕ → ℝ := (range (fun k : ℕ => p ^ k)).indicator (fun n : ℕ => ‖term b x n‖)
  have hg (p : ℕ) (hp : p.Prime) : Summable (g p) := by
    apply ((pow_right_strictMono₀ hp.one_lt).injective.summable_iff (fun n hn => indicator_of_notMem hn _)).mp
    have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hgeom := summable_geometric_of_lt_one (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ p) (θ-x)) (Real.rpow_lt_one_of_one_lt_of_neg hp' (sub_neg.mpr hx))
    apply (hgeom.mul_left C).of_nonneg_of_le
    · intro k; simp [g, Function.comp_def, mem_range_self]
    · intro k
      simp only [Function.comp_apply, g, indicator_of_mem (mem_range_self k), norm_term_eq, pow_ne_zero k hp.ne_zero, if_false, ofReal_re]
      calc ‖b (p^k)‖ / ((p^k : ℕ) : ℝ)^x ≤ C * ((p^k : ℕ) : ℝ)^θ / ((p^k : ℕ) : ℝ)^x := by gcongr; exact hb _ (pow_pos hp.pos _)
        _ = C * ((p:ℝ)^(θ-x))^k := by rw [mul_div_assoc, ← Real.rpow_sub (by exact_mod_cast pow_pos hp.pos k), Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm (k:ℝ), Real.rpow_mul_natCast (by positivity)]
  apply Summable.of_norm
  apply (summable_sum (s := S) (fun p hp => hg p (Finset.mem_filter.mp hp).2)).of_nonneg_of_le (fun n => norm_nonneg _)
  intro n
  by_cases hn : b n = 0
  · simp only [norm_term_eq, hn, norm_zero, zero_div, ite_self]
    apply Finset.sum_nonneg; intro p hp; exact indicator_nonneg (fun _ _ => norm_nonneg _) _
  · obtain ⟨p, hpN, hp, k, rfl⟩ := hsup n hn
    have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
    calc ‖term b x (p^k)‖ = g p (p^k) := by simp [g, mem_range_self]
      _ ≤ ∑ i ∈ S, g i (p^k) := Finset.single_le_sum (f := fun i => g i (p^k)) (fun i _ => indicator_nonneg (fun _ _ => norm_nonneg _) _) hpS

private lemma finite_nonzero {a : ℕ → ℂ} {F : ℂ → ℂ} (hS : InSelbergClass a F)
    (hfin : ∃ N, ∀ n, N < n → a n = 0) {z : ℂ} (hz : 1 / 2 ≤ z.re) (hz' : z.re < 1) : F z ≠ 0 := by
  obtain ⟨N, hN⟩ := hfin
  obtain ⟨h1, hL, ⟨m, G, dG, hG, -⟩, -, -, b, θ, hθ, hb, ⟨C, hC⟩, hE⟩ := hS
  have hc := fun n hn => logCoeff (a := a) (b := b) (fun s hs => (hL s hs).1) (fun s hs => (hE s hs).1) (fun s hs => (hL s hs).2.symm.trans (hE s hs).2) (n := n) hn
  have hab : abscissaOfAbsConv b ≤ θ := by
    apply abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro x hx
    apply logSum (N := N) _ hC hx
    intro n hn
    have hpp : IsPrimePow n := by by_contra hf; exact hn (hb n hf)
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    have hp' := Nat.prime_iff.mpr hp
    exact ⟨p, le_of_not_gt (fun h => hn (primeCut hN h1 hc hp' h hk)), hp', k, rfl⟩
  let U := {s : ℂ | θ < s.re}
  have hEq : EqOn G (fun s : ℂ => (s-1)^m * exp (LSeries b s)) U := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (z₀ := 2) ?_ ?_ ?_ ?_ ?_
    · exact fun s _ => dG.analyticAt s
    · intro s hs
      have hB := LSeries_analyticOnNhd b s (hab.trans_lt (EReal.coe_lt_coe_iff.mpr hs))
      exact ((analyticAt_id.sub analyticAt_const).pow _).mul hB.cexp
    · exact (convex_halfSpace_re_gt θ).isPreconnected
    · change θ < (2:ℂ).re; norm_num; linarith
    · filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (show 1 < (2:ℂ).re by norm_num)] with s hs
      rw [hG _ (by rintro rfl; simp at hs), (hE _ hs).2]
  have hn : z ≠ 1 := by rintro rfl; simp at hz'
  have he := hEq (show z ∈ U from hθ.trans_le hz)
  rw [hG _ hn] at he
  exact (mul_left_cancel₀ (pow_ne_zero m (sub_ne_zero.mpr hn)) he) ▸ exp_ne_zero _

private lemma extendZero {F G : ℂ → ℂ} {m : ℕ} (dG : Differentiable ℂ G)
    (hG : ∀ s, s ≠ 1 → G s = (s-1)^m * F s) {Q : ℝ} (hQ : 0 < Q) {ω : ℂ} (hω : ‖ω‖ = 1)
    (fe : ∀ s : ℂ, 0 < s.re → s.re < 1 → (Q:ℂ)^s * F s = ω * starRingEnd ℂ ((Q:ℂ)^(1-starRingEnd ℂ s) * F (1-starRingEnd ℂ s))) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s, s ≠ 1 → f s = F s) ∧
      ∀ s : ℂ, s.re ≤ -1 → ‖f s‖ = Q^(1-2*s.re) * ‖f (1-starRingEnd ℂ s)‖ := by
  let q := fun s : ℂ => (Q:ℂ)^s
  have qne (s : ℂ) : q s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hQ.ne'))
  have dq : Differentiable ℂ q := differentiable_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hQ.ne'))
  let L := fun s : ℂ => q s * F s
  let R := fun s : ℂ => ω * starRingEnd ℂ (L (1-starRingEnd ℂ s))
  let J := fun s : ℂ => if s.re < 1/2 then L s else R s
  have hL {s : ℂ} (hs : s.re < 1) : J s = L s := by
    dsimp only [J]; split_ifs with h
    · rfl
    · exact (fe s (by linarith) hs).symm
  have hR {s : ℂ} (hs : 0 < s.re) : J s = R s := by
    dsimp only [J]; split_ifs with h
    · exact fe s hs (by linarith)
    · rfl
  have dL {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ L s := by
    apply (dq s).mul
    apply ((dG s).div (((differentiableAt_id.sub_const (1:ℂ)).pow m)) (pow_ne_zero _ (sub_ne_zero.mpr hs))).congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz
    exact (eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr hz))).mpr (by rw [hG z hz, mul_comm])
  have dJ : Differentiable ℂ J := by
    intro s
    by_cases hs : s.re < 1
    · apply (dL (by rintro rfl; simp at hs)).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hs] with z hz using hL hz
    · have hp : 0 < s.re := by linarith
      have hne : 1-starRingEnd ℂ s ≠ 1 := by intro he; have := congrArg re he; simp at this; linarith
      have hd : DifferentiableAt ℂ (fun z : ℂ => L (1-z)) (starRingEnd ℂ s) := (dL hne).comp _ (by fun_prop)
      have dr : DifferentiableAt ℂ R s := by
        apply DifferentiableAt.const_mul
        exact differentiableAt_conj_conj_iff.mpr (by simpa using hd)
      apply dr.congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hp] with z hz using hR hz
  let f := fun s => J s / q s
  have df : Differentiable ℂ f := dJ.div dq qne
  have left {s : ℂ} (hs : s.re < 1) : f s = F s := by simp [f, hL hs, L, qne]
  have he : G = fun s : ℂ => (s-1)^m * f s := by
    apply AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := 0) (fun z _ => dG.analyticAt z) (fun z _ => (((differentiable_id.sub_const (1:ℂ)).pow m).mul df).analyticAt z)
    filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds (show (0:ℂ).re < 1 by norm_num)] with z hz
    change G z = (z-1)^m * f z
    rw [left hz, hG z (by rintro rfl; simp at hz)]
  refine ⟨f, df, fun z hz => mul_left_cancel₀ (pow_ne_zero m (sub_ne_zero.mpr hz)) ((congrFun he z).symm.trans (hG z hz)), ?_⟩
  intro s hs
  let w := 1-starRingEnd ℂ s
  have hw : w.re = 1-s.re := by simp [w]
  have hww : 1-starRingEnd ℂ w = s := by simp [w]
  have hj : J w = ω * starRingEnd ℂ (L s) := by rw [hR (by linarith : 0 < w.re)]; simp [R, hww]
  have hn := congrArg norm hj
  have hjw : J w = f w * q w := by simp [f, qne]
  rw [hjw, norm_mul, norm_mul, hω, one_mul] at hn
  simp only [Complex.norm_conj, L, norm_mul, q, norm_cpow_eq_rpow_re_of_pos hQ, hw] at hn
  rw [left (by linarith)]
  change ‖F s‖ = Q^(1-2*s.re) * ‖f w‖
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos hQ s.re).ne'
  rw [← mul_assoc, ← Real.rpow_add hQ, show s.re + (1-2*s.re) = 1-s.re by ring, mul_comm _ ‖f w‖]
  exact hn.symm

private lemma boundedStrip {f : ℂ → ℂ} (df : Differentiable ℂ f) {C A M : ℝ}
    (growth : ∀ s : ℂ, 2 ≤ |s.im| → ‖f s‖ ≤ C * Real.exp (‖s‖^A))
    (h₁ : ∀ z : ℂ, z.re = -1 → ‖f z‖ ≤ M) (h₂ : ∀ z : ℂ, z.re = 2 → ‖f z‖ ≤ M)
    {z : ℂ} (hz₁ : -1 ≤ z.re) (hz₂ : z.re ≤ 2) : ‖f z‖ ≤ M := by
  apply PhragmenLindelof.vertical_strip df.diffContOnCl _ h₁ h₂ hz₁ hz₂
  let D := max A 0
  refine ⟨1/2, by linarith [Real.pi_gt_three], (2:ℝ)^D, ?_⟩
  apply IsBigO.of_bound (|C|)
  have ht : Tendsto (abs ∘ im) (comap (abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo (-1:ℝ) 2)) atTop := tendsto_iff_comap.mpr inf_le_left
  have hlim := (isLittleO_rpow_exp_pos_mul_atTop D (by norm_num : 0 < (1/2 : ℝ))).bound zero_lt_one
  filter_upwards [ht.eventually (eventually_ge_atTop 2), ht.eventually hlim, (show ∀ᶠ s in comap (abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo (-1:ℝ) 2), s ∈ re ⁻¹' Ioo (-1:ℝ) 2 from mem_inf_of_right (mem_principal_self _))] with s hs hl hr
  change 2 ≤ |s.im| at hs
  change -1 < s.re ∧ s.re < 2 at hr
  change ‖|s.im|^D‖ ≤ 1 * ‖Real.exp (1/2 * |s.im|)‖ at hl
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.abs_exp, one_mul] at hl
  have hnorm : ‖s‖ ≤ 2 * |s.im| := by linarith [norm_le_abs_re_add_abs_im s, (abs_le.mpr (show -2 ≤ s.re ∧ s.re ≤ 2 by constructor <;> linarith))]
  have he : ‖s‖ ^ A ≤ (2:ℝ)^D * Real.exp (1/2 * |s.im|) := calc
    ‖s‖^A ≤ ‖s‖^D := Real.rpow_le_rpow_of_exponent_le (by linarith [abs_im_le_norm s]) (le_max_left _ _)
    _ ≤ (2*|s.im|)^D := Real.rpow_le_rpow (norm_nonneg _) hnorm (le_max_right _ _)
    _ ≤ _ := by rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]; gcongr
  simp only [Real.norm_eq_abs, Real.abs_exp]
  exact (growth s hs).trans (mul_le_mul (le_abs_self C) (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (abs_nonneg _))

-- Liouville applied to the scaled tail of the Dirichlet series.
private lemma truncateSeries {a : ℕ → ℂ} {f : ℂ → ℂ} (df : Differentiable ℂ f)
    (ha : ∀ z : ℂ, 2 ≤ z.re → LSeriesSummable a z ∧ f z = LSeries a z)
    (K : ℕ) {B : ℝ} (hB : ∀ z : ℂ, z.re ≤ 2 → ((K+1:ℕ):ℝ)^z.re * ‖f z‖ ≤ B) :
    ∀ n, K+1 < n → a n = 0 := by
  classical
  let N := K+1
  have hN : 0 < (N:ℝ) := by dsimp [N]; positivity
  let q := fun s : ℂ => (N:ℂ)^s
  have qne (z : ℂ) : q z ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast (Nat.succ_ne_zero K)))
  have qnorm (z : ℂ) : ‖q z‖ = (N:ℝ)^z.re := by simpa only [ofReal_natCast] using norm_cpow_eq_rpow_re_of_pos hN z
  let S := Finset.range (N+1)
  let v := fun n : ℕ => if n ∈ S then a n else 0
  let u := a - v
  have ut {n : ℕ} (hn : n ≤ N) : u n = 0 := by simp [u, v, S, hn]
  have vt (z : ℂ) (n : ℕ) (hn : n ∉ S) : term v z n = 0 := by simp [term_def, v, hn]
  have sv (z : ℂ) : LSeriesSummable v z := summable_of_ne_finset_zero (vt z)
  let P := fun z : ℂ => ∑ n ∈ S, term v z n
  have pval (z : ℂ) : LSeries v z = P z := tsum_eq_sum (vt z)
  have dp : Differentiable ℂ P := Differentiable.fun_sum (fun n _ z => (hasDerivAt_term v n z).differentiableAt)
  let T := fun z => q z * (f z - P z)
  have dt : Differentiable ℂ T := (differentiable_id.const_cpow (Or.inl (by exact_mod_cast (Nat.succ_ne_zero K)))).mul (df.sub dp)
  have su (z : ℂ) (hz : 2 ≤ z.re) : LSeriesSummable u z := ((ha z hz).1).sub (sv z)
  have Tval (z : ℂ) (hz : 2 ≤ z.re) : T z = q z * LSeries u z := by simp [T, u, LSeries_sub ((ha z hz).1) (sv z), pval, (ha z hz).2]
  have sc (g : ℕ → ℂ) (s : ℂ) {n : ℕ} (hn : n ≠ 0) : ‖q s‖ * ‖term g s n‖ = ‖g n‖ * ((N:ℝ)/n)^s.re := by
    rw [qnorm, norm_term_eq, if_neg hn, Real.div_rpow hN.le (by positivity)]; ring
  let U := ∑' n, ‖q 2‖ * ‖term u 2 n‖
  have rB (z : ℂ) (hz : 2 ≤ z.re) : ‖T z‖ ≤ U := by
    rw [Tval z hz, norm_mul]
    calc ‖q z‖ * ‖LSeries u z‖ ≤ ‖q z‖ * ∑' n, ‖term u z n‖ := by gcongr; exact norm_tsum_le_tsum_norm (su z hz).norm
      _ = ∑' n, ‖q z‖ * ‖term u z n‖ := (tsum_mul_left).symm
      _ ≤ U := by
        apply Summable.tsum_le_tsum _ ((su z hz).norm.mul_left _) ((su 2 (by norm_num)).norm.mul_left _)
        intro n
        by_cases hn : n ≤ N
        · simp [norm_term_eq, ut hn]
        · have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
          rw [sc _ _ (by omega), sc _ _ (by omega)]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          apply Real.rpow_le_rpow_of_exponent_ge (div_pos hN hn') _ (by simpa using hz)
          exact (div_le_one hn').mpr (by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hn)))
  let V := ∑ n ∈ S, ‖q 2‖ * ‖term v 2 n‖
  have lB (z : ℂ) (hz : z.re ≤ 2) : ‖T z‖ ≤ B + V := by
    calc ‖T z‖ = ‖q z * f z - q z * P z‖ := by rw [← mul_sub]
      _ ≤ ‖q z * f z‖ + ‖q z * P z‖ := norm_sub_le _ _
      _ ≤ B + V := by
        apply add_le_add
        · rw [norm_mul, qnorm]; exact hB z hz
        · change ‖q z * ∑ n ∈ S, term v z n‖ ≤ V
          rw [Finset.mul_sum]
          apply (norm_sum_le _ _).trans
          apply Finset.sum_le_sum
          intro n hn
          by_cases hn' : n = 0
          · simp [hn']
          · rw [norm_mul, sc _ _ hn', sc _ _ hn']
            have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            apply Real.rpow_le_rpow_of_exponent_le _ (by simpa using hz)
            exact (one_le_div (by exact_mod_cast Nat.pos_of_ne_zero hn')).mpr (by exact_mod_cast hnN)
  obtain ⟨c, hc⟩ := dt.exists_const_forall_eq_of_bounded (isBounded_iff_forall_norm_le.mpr (show ∃ M, ∀ w ∈ range T, ‖w‖ ≤ M from by
    refine ⟨max U (B+V), ?_⟩; rintro _ ⟨z,rfl⟩; rcases le_total 2 z.re with h|h
    · exact (rB z h).trans (le_max_left _ _)
    · exact (lB z h).trans (le_max_right _ _)))
  have ha' := (su 2 (by norm_num)).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have hlim := LSeries.tendsto_cpow_mul_atTop (n := K) (fun n hn => ut (by dsimp [N]; omega : n ≤ N)) ha'
  rw [ut (le_refl N)] at hlim
  have heq : (fun x : ℝ => ((K:ℂ)+1)^(x:ℂ) * LSeries u x) =ᶠ[atTop] fun _ => c := by
    filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    simpa only [q, N, Nat.cast_add, Nat.cast_one, Tval (x:ℂ) hx] using hc (x:ℂ)
  have hc0 : c = 0 := tendsto_nhds_unique tendsto_const_nhds (hlim.congr' heq)
  have hzero : (fun x : ℝ => LSeries u x) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    have he := (Tval (x:ℂ) hx).symm.trans ((hc _).trans hc0)
    exact (mul_eq_zero.mp he).resolve_left (qne _)
  have hall := (LSeries_eventually_eq_zero_iff'.mp hzero).resolve_right ha'.ne
  intro n hn
  have hnS : n ∉ S := by simpa [S, N] using hn
  simpa [u, v, hnS] using hall n (by omega)

theorem OMA.solution : OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R2.H1 := by
  intro a F hS hFE s hs ht
  apply finite_nonzero hS _ hs ht
  obtain ⟨Q, ω, hQ, hω, eqn⟩ := hFE
  obtain ⟨_, hL, ⟨m, G, dG, hG, A, C, hb⟩, _⟩ := hS
  obtain ⟨f, df, hf, hrefl⟩ := extendZero dG hG hQ hω eqn
  have ha (z : ℂ) (hz : 2 ≤ z.re) : LSeriesSummable a z ∧ f z = LSeries a z := by
    rw [hf _ (by rintro rfl; norm_num at hz)]; exact hL _ (by linarith)
  let M := ∑' n, ‖term a 2 n‖
  have hr (z : ℂ) (hz : 2 ≤ z.re) : ‖f z‖ ≤ M := by
    rw [(ha z hz).2]
    apply (norm_tsum_le_tsum_norm (ha z hz).1.norm).trans
    apply Summable.tsum_le_tsum _ (ha z hz).1.norm (ha 2 (by norm_num)).1.norm
    exact norm_term_le_of_re_le_re _ (by simpa using hz)
  have hl (z : ℂ) (hz : z.re ≤ -1) : ‖f z‖ ≤ Q^(1-2*z.re)*M := by
    rw [hrefl z hz]; apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hQ.le _)
    apply hr; simp; linarith
  have hg (z : ℂ) (hz : 2 ≤ |z.im|) : ‖f z‖ ≤ C * Real.exp (‖z‖^A) := by
    have hn : z ≠ 1 := by rintro rfl; norm_num at hz
    have h := hb z
    rw [hG z hn, ← hf z hn, norm_mul, norm_pow] at h
    have hge : 1 ≤ ‖z-1‖ := by have := abs_im_le_norm (z-1); simp at this; linarith
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hge)).trans h
  let D := max (Q^(1-2*(-1:ℝ))*M) M
  have hm (z : ℂ) (h1 : -1 ≤ z.re) (h2 : z.re ≤ 2) : ‖f z‖ ≤ D := by
    apply boundedStrip df hg _ _ h1 h2
    · intro w hw; apply le_trans (hl w hw.le); rw [hw]; exact le_max_left _ _
    · intro w hw; exact (hr w hw.ge).trans (le_max_right _ _)
  obtain ⟨K, hK⟩ := exists_nat_gt (Q^2)
  let N := K+1
  have hN : Q^2 ≤ (N:ℝ) := by dsimp [N]; push_cast; linarith
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast (Nat.succ_pos K)
  refine ⟨N, truncateSeries df ha K (B := max (Q*M) ((N:ℝ)^(2:ℝ)*D)) ?_⟩
  intro z hz
  change (N:ℝ)^z.re * ‖f z‖ ≤ _
  rcases le_total z.re (-1) with h|h
  · apply le_trans _ (le_max_left _ _)
    calc (N:ℝ)^z.re * ‖f z‖ ≤ (Q^2)^z.re * (Q^(1-2*z.re)*M) := mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) hN (by linarith)) (hl z h) (norm_nonneg _) (by positivity)
      _ = Q*M := by rw [← mul_assoc, ← Real.rpow_natCast_mul hQ.le, ← Real.rpow_add hQ]; norm_num
  · exact (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN1 hz) (hm z h hz) (norm_nonneg _) (by positivity)).trans (le_max_right _ _)
