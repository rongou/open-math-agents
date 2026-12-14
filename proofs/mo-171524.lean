import OMAStatements.S_mo_171524
import Mathlib


namespace OMA.Aux171
open OMA.S_mo_171524 Real MeasureTheory Set Filter

lemma term_pos (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 < term m u := by
  unfold term
  apply mul_pos _ (exp_pos _)
  have hr : (1:ℝ) ≤ (m:ℝ) + 1 := by have := (Nat.cast_nonneg m : (0:ℝ) ≤ m); linarith
  have e1 : exp (9*u/2) = exp (2*u) * exp (5*u/2) := by rw [← exp_add]; ring_nf
  have h2 : 1 ≤ exp (2*u) := one_le_exp (by linarith)
  have pi3 : 3 < π := pi_gt_three
  have hr2 : 1 ≤ ((m:ℝ)+1)^2 := by nlinarith
  have key : 0 < 2 * π * ((m:ℝ)+1)^2 * exp (2*u) - 3 := by
    have : 2 * π ≤ 2 * π * ((m:ℝ)+1)^2 * exp (2*u) := by
      have : 1 ≤ ((m:ℝ)+1)^2 * exp (2*u) := by nlinarith
      nlinarith
    linarith
  have : 4 * π ^ 2 * ((m:ℝ)+1) ^ 4 * exp (9 * u / 2) - 6 * π * ((m:ℝ)+1) ^ 2 * exp (5 * u / 2)
      = 2 * π * ((m:ℝ)+1)^2 * exp (5*u/2) * (2 * π * ((m:ℝ)+1)^2 * exp (2*u) - 3) := by rw [e1]; ring
  rw [this]; have := exp_pos (5*u/2); have : 0 < π := pi_pos; positivity

noncomputable def g (u : ℝ) : ℝ := exp (9*u/2) * exp (-(π/2) * exp (2*u))

noncomputable def c (m : ℕ) : ℝ := ((m:ℝ)+1)^4 * exp (-π * ((m:ℝ)+1)^2 / 2)

lemma term_le (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : term m u ≤ 4 * π^2 * c m * g u := by
  unfold term c g
  have hr : (1:ℝ) ≤ (m:ℝ) + 1 := by have := (Nat.cast_nonneg m : (0:ℝ) ≤ m); linarith
  have hr2 : 1 ≤ ((m:ℝ)+1)^2 := by nlinarith
  have h2 : 1 ≤ exp (2*u) := one_le_exp (by linarith)
  have hB : 0 ≤ 6 * π * ((m:ℝ)+1) ^ 2 * exp (5 * u / 2) := by have := pi_pos; positivity
  have hE : exp (-π * ((m:ℝ)+1) ^ 2 * exp (2 * u)) ≤ exp (-π * ((m:ℝ)+1)^2 / 2) * exp (-(π/2) * exp (2*u)) := by
    rw [← exp_add]; apply exp_le_exp.mpr
    have : ((m:ℝ)+1)^2 + exp (2*u) ≤ 2 * (((m:ℝ)+1)^2 * exp (2*u)) := by nlinarith
    have := pi_pos; nlinarith
  calc (4 * π ^ 2 * ((m:ℝ)+1) ^ 4 * exp (9 * u / 2) - 6 * π * ((m:ℝ)+1) ^ 2 * exp (5 * u / 2)) *
        exp (-π * ((m:ℝ)+1) ^ 2 * exp (2 * u))
      ≤ (4 * π ^ 2 * ((m:ℝ)+1) ^ 4 * exp (9 * u / 2)) * exp (-π * ((m:ℝ)+1) ^ 2 * exp (2 * u)) := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le; linarith
    _ ≤ (4 * π ^ 2 * ((m:ℝ)+1) ^ 4 * exp (9 * u / 2)) * (exp (-π * ((m:ℝ)+1)^2 / 2) * exp (-(π/2) * exp (2*u))) := by
        apply mul_le_mul_of_nonneg_left hE; positivity
    _ = _ := by ring

lemma c_nonneg (m : ℕ) : 0 ≤ c m := by unfold c; positivity

lemma c_summable : Summable c := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul 4 (r := 1) one_pos)
  refine Summable.of_nonneg_of_le c_nonneg (fun m => ?_) h
  unfold c; push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  have hr : (1:ℝ) ≤ (m:ℝ) + 1 := by have := (Nat.cast_nonneg m : (0:ℝ) ≤ m); linarith
  have := pi_gt_three; nlinarith

lemma g_bound (k : ℕ) {u : ℝ} (hu : 0 ≤ u) : u^k * g u ≤ 24 * k.factorial * exp (-u) := by
  unfold g
  have h1 : u^k ≤ k.factorial * exp u := by
    have := pow_div_factorial_le_exp u hu k
    rw [div_le_iff₀ (by positivity)] at this; linarith
  set x := (π/2) * exp (2*u)
  have hx : 0 < x := by have := pi_pos; positivity
  have h2 : exp (-x) ≤ 24 / x^4 := by
    have := pow_div_factorial_le_exp x hx.le 4
    rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial]] at this
    rw [exp_neg, le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ (by norm_num)] at this
    calc (exp x)⁻¹ * x^4 = x^4 / exp x := by ring
      _ ≤ 24 := by rw [div_le_iff₀ (exp_pos _)]; linarith
  have hx4 : x^4 = (π/2)^4 * exp (8*u) := by
    simp only [x]; rw [mul_pow, ← exp_nat_mul]; ring_nf
  have hpi : 1 ≤ (π/2)^4 := one_le_pow₀ (by have := pi_gt_three; linarith)
  have h3 : exp (-x) ≤ 24 * exp (-(8*u)) := by
    rw [hx4] at h2
    calc exp (-x) ≤ 24 / ((π/2)^4 * exp (8*u)) := h2
      _ ≤ 24 / exp (8*u) := by
          apply div_le_div_of_nonneg_left (by norm_num) (exp_pos _); nlinarith [exp_pos (8*u)]
      _ = 24 * exp (-(8*u)) := by rw [exp_neg]; ring
  have e : -(π/2) * exp (2*u) = -x := by simp only [x]; ring
  rw [e]
  calc u^k * (exp (9*u/2) * exp (-x)) ≤ (k.factorial * exp u) * (exp (9*u/2) * (24 * exp (-(8*u)))) := by
        apply mul_le_mul h1 _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left h3 (exp_pos _).le
    _ = 24 * k.factorial * exp (-(5*u/2)) := by
        rw [show (k.factorial:ℝ) * exp u * (exp (9*u/2) * (24 * exp (-(8*u)))) = 24 * k.factorial * (exp u * exp (9*u/2) * exp (-(8*u))) by ring]
        rw [← exp_add, ← exp_add]; ring_nf
    _ ≤ 24 * k.factorial * exp (-u) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); apply exp_le_exp.mpr; linarith

lemma term_summable {u : ℝ} (hu : 0 ≤ u) : Summable (fun m => term m u) :=
  Summable.of_nonneg_of_le (fun m => (term_pos m hu).le) (fun m => term_le m hu)
    ((c_summable.mul_left (4 * π^2)).mul_right (g u))

lemma phi_pos {u : ℝ} (hu : 0 ≤ u) : 0 < phi u := by
  unfold phi
  exact lt_of_lt_of_le (term_pos 0 hu) ((term_summable hu).le_tsum 0 (fun j _ => (term_pos j hu).le))

lemma phi_le {u : ℝ} (hu : 0 ≤ u) : phi u ≤ 4 * π^2 * (∑' m, c m) * g u := by
  unfold phi
  calc ∑' m, term m u ≤ ∑' m, 4 * π^2 * c m * g u :=
        (term_summable hu).tsum_le_tsum (fun m => term_le m hu) ((c_summable.mul_left (4 * π^2)).mul_right (g u))
    _ = 4 * π^2 * (∑' m, c m) * g u := by rw [tsum_mul_right, tsum_mul_left]

lemma phi_cont : ContinuousOn phi (Ici 0) := by
  unfold phi
  apply continuousOn_tsum (u := fun m => 4 * π^2 * c m * 24)
  · intro m; unfold term; fun_prop
  · exact (c_summable.mul_left (4 * π^2)).mul_right 24
  · intro m x hx
    simp only [mem_Ici] at hx
    rw [Real.norm_eq_abs, abs_of_pos (term_pos m hx)]
    refine (term_le m hx).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by have := c_nonneg m; positivity)
    have := g_bound 0 hx
    simp at this
    exact this.trans (by have : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith); linarith)


lemma integ (k : ℕ) : IntegrableOn (fun u => u^k * phi u) (Ioi 0) := by
  set K := 4 * π^2 * (∑' m, c m)
  have hK : 0 ≤ K := by have : 0 ≤ ∑' m, c m := tsum_nonneg (fun m => c_nonneg m)
                        positivity
  have hint : IntegrableOn (fun u : ℝ => K * (24 * k.factorial * exp (-1 * u))) (Ioi 0) :=
    ((exp_neg_integrableOn_Ioi 0 one_pos).const_mul _).const_mul _
  refine hint.mono' ?_ ?_
  · exact ((continuousOn_pow k).mul (phi_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi ?_
    intro u hu; simp only [mem_Ioi] at hu
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (pow_pos hu k) (phi_pos hu.le))]
    calc u^k * phi u ≤ u^k * (K * g u) := mul_le_mul_of_nonneg_left (phi_le hu.le) (by positivity)
      _ = K * (u^k * g u) := by ring
      _ ≤ K * (24 * k.factorial * exp (-1 * u)) := by
          apply mul_le_mul_of_nonneg_left _ hK; rw [neg_one_mul]; exact g_bound k hu.le

lemma integ_phi : IntegrableOn phi (Ioi 0) := by simpa using integ 0

lemma moment_pos (k : ℕ) : 0 < moment k := by
  unfold moment
  apply mul_pos two_pos
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ (integ k)]
  · have : (Function.support fun u : ℝ => u^k * phi u) ∩ Ioi 0 = Ioi 0 := by
      ext u; simp only [mem_inter_iff, Function.mem_support, mem_Ioi]; constructor
      · exact fun h => h.2
      · intro hu; exact ⟨(mul_pos (pow_pos hu k) (phi_pos hu.le)).ne', hu⟩
    rw [this]; simp
  · refine ae_restrict_of_forall_mem measurableSet_Ioi ?_
    intro u hu; simp only [mem_Ioi] at hu; exact (mul_pos (pow_pos hu k) (phi_pos hu.le)).le

lemma ratio (η : ℝ) (hη : 0 < η) : ∃ N, ∀ k, N ≤ k → moment k ≤ η * moment (k+1) := by
  set M : ℝ := 2/η + 1
  have hM : 1 ≤ M := by have : 0 < 2/η := by positivity
                        linarith
  have hM0 : 0 < M := by linarith
  set I := ∫ u in Ioc 0 M, phi u
  set J := ∫ u in Ioi (M+1), phi u
  have hI : 0 ≤ I := setIntegral_nonneg measurableSet_Ioc (fun u hu => (phi_pos hu.1.le).le)
  have hJ : 0 < J := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ (integ_phi.mono_set (Ioi_subset_Ioi (by linarith)))]
    · have : (Function.support phi) ∩ Ioi (M+1) = Ioi (M+1) := by
        ext u; simp only [mem_inter_iff, Function.mem_support, mem_Ioi]; constructor
        · exact fun h => h.2
        · intro hu; exact ⟨(phi_pos (by linarith)).ne', hu⟩
      rw [this]; simp
    · refine ae_restrict_of_forall_mem measurableSet_Ioi ?_
      intro u hu; simp only [mem_Ioi] at hu; exact (phi_pos (by linarith)).le
  refine ⟨⌈M * (2 * I / J)⌉₊, fun k hk => ?_⟩
  set F := fun k : ℕ => ∫ u in Ioi 0, u^k * phi u
  have nn : ∀ k, ∀ u ∈ Ioi (0:ℝ), 0 ≤ u^k * phi u := fun k u hu => (mul_pos (pow_pos hu k) (phi_pos (le_of_lt hu))).le
  -- split
  have split : F k = (∫ u in Ioc 0 M, u^k * phi u) + ∫ u in Ioi M, u^k * phi u := by
    simp only [F]; rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integ k).mono_set Ioc_subset_Ioi_self) ((integ k).mono_set (Ioi_subset_Ioi hM0.le)),
      Ioc_union_Ioi_eq_Ioi hM0.le]
  have low : (∫ u in Ioc 0 M, u^k * phi u) ≤ M^k * I := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((integ k).mono_set Ioc_subset_Ioi_self) (integ_phi.mono_set Ioc_subset_Ioi_self |>.const_mul _) measurableSet_Ioc
    intro u hu
    apply mul_le_mul_of_nonneg_right _ (phi_pos hu.1.le).le
    exact pow_le_pow_left₀ hu.1.le hu.2 k
  have high : M * ∫ u in Ioi M, u^k * phi u ≤ ∫ u in Ioi M, u^(k+1) * phi u := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (((integ k).mono_set (Ioi_subset_Ioi hM0.le)).const_mul _)
      ((integ (k+1)).mono_set (Ioi_subset_Ioi hM0.le)) measurableSet_Ioi
    intro u hu; simp only [mem_Ioi] at hu
    have hp := (phi_pos (by linarith : (0:ℝ) ≤ u)).le
    have : 0 ≤ u^k * phi u := mul_nonneg (pow_nonneg (by linarith) k) hp
    rw [pow_succ]; nlinarith
  have top : (∫ u in Ioi M, u^(k+1) * phi u) ≤ F (k+1) := by
    apply setIntegral_mono_set (integ (k+1))
    · exact ae_restrict_of_forall_mem measurableSet_Ioi (nn (k+1))
    · exact (Ioi_subset_Ioi hM0.le).eventuallyLE
  have bot : (M+1)^k * J ≤ F k := by
    calc (M+1)^k * J = ∫ u in Ioi (M+1), (M+1)^k * phi u := by rw [integral_const_mul]
      _ ≤ ∫ u in Ioi (M+1), u^k * phi u := by
          apply setIntegral_mono_on ((integ_phi.mono_set (Ioi_subset_Ioi (by linarith))).const_mul _)
            ((integ k).mono_set (Ioi_subset_Ioi (by linarith))) measurableSet_Ioi
          intro u hu; simp only [mem_Ioi] at hu
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hu.le k) (phi_pos (by linarith)).le
      _ ≤ F k := by
          apply setIntegral_mono_set (integ k)
          · exact ae_restrict_of_forall_mem measurableSet_Ioi (nn k)
          · exact (Ioi_subset_Ioi (by linarith)).eventuallyLE
  -- (M+1)^k J >= 2 M^k I
  have bern : 1 + k / M ≤ ((M+1)/M)^k := by
    have h1M : (-2:ℝ) ≤ 1/M := by have : 0 < 1/M := by positivity
                                  linarith
    have := one_add_mul_le_pow h1M k
    have e : 1 + 1/M = (M+1)/M := by field_simp
    rw [e] at this
    calc 1 + k / M = 1 + k * (1/M) := by ring
      _ ≤ _ := this
  have hk' : M * (2 * I / J) ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have big : 2 * I / J ≤ ((M+1)/M)^k := by
    have : 2 * I / J ≤ k / M := by rw [le_div_iff₀ hM0]; linarith
    have : 0 ≤ (k:ℝ) / M := by positivity
    linarith
  have Mk : 0 < M^k := by positivity
  have big2 : 2 * M^k * I ≤ (M+1)^k * J := by
    rw [div_pow, div_le_div_iff₀ hJ Mk] at big; linarith
  have Fk0 : 0 ≤ F k := le_trans (mul_pos (by positivity) hJ).le bot
  have step : M / 2 * F k ≤ F (k+1) := by
    nlinarith
  have : F k ≤ η * F (k+1) := by
    have hMη : 1 ≤ η * (M/2) := by
      have e : η * (M/2) = 1 + η/2 := by simp only [M]; field_simp
      rw [e]; linarith
    nlinarith
  show 2 * F k ≤ η * (2 * F (k+1)); nlinarith


lemma record (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ N, ∀ n, N ≤ n → ∀ i, i ≤ n → moment i ≤ η^(n-i) * moment n := by
  obtain ⟨N0, hN0⟩ := ratio (η/2) (by positivity)
  set d : ℕ → ℝ := fun i => moment i * η^i
  have dpos : ∀ i, 0 < d i := fun i => mul_pos (moment_pos i) (pow_pos hη i)
  have dstep : ∀ k, N0 ≤ k → 2 * d k ≤ d (k+1) := by
    intro k hk; simp only [d]; have := hN0 k hk; rw [pow_succ]
    have := pow_pos hη k; nlinarith
  have dmono : ∀ t, ∀ i, N0 ≤ i → d i ≤ d (i + t) := by
    intro t; induction t with
    | zero => intro i _; simp
    | succ t ih => intro i hi; have := ih i hi; have := dstep (i+t) (by omega)
                   have := dpos (i+t); rw [← add_assoc]; linarith
  have dgrow : ∀ t, 2^t * d N0 ≤ d (N0 + t) := by
    intro t; induction t with
    | zero => simp
    | succ t ih => have := dstep (N0+t) (by omega); rw [pow_succ, ← add_assoc]; linarith
  set Dst := ∑ i ∈ Finset.range (N0+1), d i
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (Dst / d N0) (by norm_num : (1:ℝ) < 2)
  refine ⟨N0 + t, fun n hn i hi => ?_⟩
  have key : d i ≤ d n := by
    by_cases hiN : i ≤ N0
    · have h1 : d i ≤ Dst := Finset.single_le_sum (fun j _ => (dpos j).le) (Finset.mem_range.mpr (by omega))
      have h2 : Dst ≤ 2^t * d N0 := by rw [div_lt_iff₀ (dpos N0)] at ht; linarith
      have h3 := dgrow t
      have h4 := dmono (n - (N0 + t)) (N0 + t) (by omega)
      rw [show N0 + t + (n - (N0 + t)) = n by omega] at h4
      linarith
    · have := dmono (n - i) i (by omega); rwa [show i + (n - i) = n by omega] at this
  simp only [d] at key
  have e : η^n = η^(n-i) * η^i := by rw [← pow_add]; congr 1; omega
  rw [e] at key
  have := pow_pos hη i
  nlinarith

lemma half_sum (n : ℕ) : ∑ j ∈ Finset.range n, (1/2:ℝ)^(j+1) = 1 - (1/2)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

lemma root_bound (n : ℕ) (a : ℕ → ℂ) (R : ℝ) (hR : 0 < R) (han : a n ≠ 0)
    (h : ∀ i, i < n → ‖a i‖ ≤ ‖a n‖ * R^(n-i)) (w : ℂ)
    (hw : ∑ i ∈ Finset.range (n+1), a i * w^i = 0) : ‖w‖ < 2 * R := by
  by_contra hc; push Not at hc
  have hw0 : 0 < ‖w‖ := by linarith
  rw [Finset.sum_range_succ] at hw
  have e : a n * w^n = - ∑ i ∈ Finset.range n, a i * w^i := by linear_combination hw
  have hn : 0 < ‖a n‖ := norm_pos_iff.mpr han
  have b1 : ‖a n‖ * ‖w‖^n ≤ ∑ i ∈ Finset.range n, ‖a n‖ * ‖w‖^n * (1/2)^(n-i) := by
    calc ‖a n‖ * ‖w‖^n = ‖a n * w^n‖ := by rw [norm_mul, norm_pow]
      _ = ‖∑ i ∈ Finset.range n, a i * w^i‖ := by rw [e, norm_neg]
      _ ≤ ∑ i ∈ Finset.range n, ‖a i * w^i‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum; intro i hi; rw [Finset.mem_range] at hi
        rw [norm_mul, norm_pow]
        have hRw : R ≤ ‖w‖ * (1/2) := by linarith
        have p1 : R^(n-i) ≤ (‖w‖ * (1/2))^(n-i) := pow_le_pow_left₀ hR.le hRw _
        have ew : ‖w‖^n = ‖w‖^(n-i) * ‖w‖^i := by rw [← pow_add]; congr 1; omega
        calc ‖a i‖ * ‖w‖^i ≤ ‖a n‖ * R^(n-i) * ‖w‖^i := mul_le_mul_of_nonneg_right (h i hi) (by positivity)
          _ ≤ ‖a n‖ * (‖w‖ * (1/2))^(n-i) * ‖w‖^i := by gcongr
          _ = ‖a n‖ * ‖w‖^n * (1/2)^(n-i) := by rw [ew, mul_pow]; ring
  rw [← Finset.mul_sum] at b1
  have s : ∑ i ∈ Finset.range n, (1/2:ℝ)^(n-i) = 1 - (1/2)^n := by
    rw [← half_sum n, ← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_range] at hi; congr 1; omega
  rw [s] at b1
  have : 0 < ‖a n‖ * ‖w‖^n := by positivity
  have : 0 < (1/2:ℝ)^n := by positivity
  nlinarith


noncomputable def acoef (s o : ℕ) (σ : ℂ) (k : ℕ) : ℂ :=
  σ ^ k * ((moment (s * k + o) : ℂ) / ((s * k + o).factorial : ℂ))

lemma eval_sec (s o : ℕ) (σ : ℂ) (n : ℕ) (x : ℂ) :
    (sectionPolynomial s o σ n).eval x = x^o * ∑ k ∈ Finset.range (n+1), acoef s o σ k * (x^s)^k := by
  unfold sectionPolynomial acoef
  rw [Polynomial.eval_finset_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← pow_mul, pow_add]; ring

lemma coeff_sec (s o : ℕ) (hs : 1 ≤ s) (σ : ℂ) (n : ℕ) :
    (sectionPolynomial s o σ n).coeff (s*n+o) = acoef s o σ n := by
  unfold sectionPolynomial acoef
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single n]
  · simp
  · intro k _ hk; rw [if_neg]; intro h
    apply hk; have : s * n = s * k := by omega
    exact (Nat.eq_of_mul_eq_mul_left (by omega) this).symm
  · intro h; simp at h

lemma norm_acoef (s o : ℕ) (σ : ℂ) (hσ : ‖σ‖ = 1) (k : ℕ) :
    ‖acoef s o σ k‖ = moment (s*k+o) / (s*k+o).factorial := by
  unfold acoef
  rw [norm_mul, norm_pow, hσ, one_pow, one_mul, norm_div, Complex.norm_real, Complex.norm_natCast,
    Real.norm_eq_abs, abs_of_pos (moment_pos _)]

lemma acoef_ne (s o : ℕ) (σ : ℂ) (hσ : ‖σ‖ = 1) (k : ℕ) : acoef s o σ k ≠ 0 := by
  intro h; have := norm_acoef s o σ hσ k; rw [h, norm_zero] at this
  have : 0 < moment (s*k+o) / (s*k+o).factorial := div_pos (moment_pos _) (by positivity)
  linarith

theorem collapse (s o : ℕ) (hs : 1 ≤ s) (σ : ℂ) (hσ : ‖σ‖ = 1) :
    rootsCollapse (sectionPolynomial s o σ) (fun n => s*n+o) := by
  constructor
  · intro n hpos
    set P := sectionPolynomial s o σ n
    have hc : P.coeff (s*n+o) ≠ 0 := by rw [coeff_sec s o hs]; exact acoef_ne s o σ hσ n
    have hdeg : 0 < P.degree := by
      rw [← Polynomial.natDegree_pos_iff_degree_pos]
      exact lt_of_lt_of_le hpos (Polynomial.le_natDegree_of_ne_zero hc)
    obtain ⟨x, hx⟩ := Complex.exists_root hdeg
    refine ⟨x / ((s*n+o : ℕ) : ℂ), ?_⟩
    have hS : ((s*n+o : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [mul_div_cancel₀ _ hS]; exact hx
  · intro ε hε
    set η := min (ε/2) (1/2)
    have hη : 0 < η := by positivity
    have hη1 : η ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have hηε : 2 * η ≤ ε := by have := min_le_left (ε/2) (1/2); linarith
    obtain ⟨N, hN⟩ := record η hη hη1
    filter_upwards [eventually_ge_atTop (N+1)] with n hn
    intro z hz
    have hsn : n ≤ s * n := Nat.le_mul_of_pos_left n (by omega)
    have hSN : N ≤ s*n+o := by omega
    have hS0 : 0 < s*n+o := by omega
    set S := s*n+o
    have hSr : (0:ℝ) < S := by exact_mod_cast hS0
    set x : ℂ := (S : ℂ) * z
    have hxz : ‖x‖ = S * ‖z‖ := by simp only [x]; rw [norm_mul, Complex.norm_natCast]
    rw [eval_sec] at hz
    rcases mul_eq_zero.mp hz with h | h
    · have hx0 : x = 0 := by by_contra hne; exact pow_ne_zero o hne h
      rw [hx0, norm_zero] at hxz
      have : ‖z‖ = 0 := by
        rcases mul_eq_zero.mp hxz.symm with h | h
        · linarith
        · exact h
      rw [this]; exact hε
    · set R : ℝ := ((S:ℝ) * η)^s
      have hR : 0 < R := by positivity
      have hcoef : ∀ i, i < n → ‖acoef s o σ i‖ ≤ ‖acoef s o σ n‖ * R^(n-i) := by
        intro i hi
        rw [norm_acoef s o σ hσ, norm_acoef s o σ hσ]
        set m := s*i+o
        set d := s*(n-i)
        have hmd : m + d = S := by
          simp only [m, d, S]; rw [Nat.mul_sub]; have : s * i ≤ s * n := Nat.mul_le_mul_left s hi.le
          omega
        have hrec := hN S hSN m (by omega)
        rw [show S - m = d by omega] at hrec
        have fact : (S.factorial : ℝ) = m.factorial * S.descFactorial d := by
          have := Nat.factorial_mul_descFactorial (n := S) (k := d) (by omega)
          rw [show S - d = m by omega] at this; exact_mod_cast this.symm
        have desc : (S.descFactorial d : ℝ) ≤ (S:ℝ)^d := by exact_mod_cast Nat.descFactorial_le_pow S d
        have Rp : R^(n-i) = ((S:ℝ) * η)^d := by simp only [R, d]; rw [← pow_mul]
        rw [Rp]
        have mf : (0:ℝ) < m.factorial := by positivity
        have Sf : (0:ℝ) < S.factorial := by positivity
        rw [div_le_iff₀ mf]
        have mS := moment_pos S
        have dne : (S.descFactorial d : ℝ) ≠ 0 := by
          intro h0; rw [h0, mul_zero] at fact; exact absurd fact Sf.ne'
        calc moment m ≤ η^d * moment S := hrec
          _ = moment S / S.factorial * (η^d * (m.factorial * S.descFactorial d)) := by
              rw [fact]; field_simp
          _ ≤ moment S / S.factorial * (η^d * (m.factorial * (S:ℝ)^d)) := by
              gcongr
          _ = moment S / S.factorial * (S * η)^d * m.factorial := by rw [mul_pow]; ring
      have rb := root_bound n (acoef s o σ) R hR (acoef_ne s o σ hσ n) hcoef (x^s) h
      have hx : ‖x‖ < 2 * (S * η) := by
        by_contra hc; push Not at hc
        rw [norm_pow] at rb
        have h1 : (2 * (S * η))^s ≤ ‖x‖^s := pow_le_pow_left₀ (by positivity) hc s
        have h2 : 2 * ((S:ℝ) * η)^s ≤ (2 * (S * η))^s := by
          rw [show (2 * ((S:ℝ) * η))^s = 2^s * ((S:ℝ)*η)^s from mul_pow _ _ _]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc (2:ℝ) = 2^1 := by norm_num
            _ ≤ 2^s := pow_le_pow_right₀ (by norm_num) hs
        simp only [R] at rb; linarith
      rw [hxz] at hx
      have : ‖z‖ < 2 * η := by
        have : (S:ℝ) * ‖z‖ < S * (2 * η) := by linarith
        exact lt_of_mul_lt_mul_left this hSr.le
      linarith

end OMA.Aux171

open OMA.Aux171 in
theorem OMA.solution : type_of% @OMA.S_mo_171524.main := by
  refine ⟨?_, ?_, ?_⟩
  · have := collapse 1 0 le_rfl 1 (by simp)
    have e : (fun n : ℕ => 1 * n + 0) = id := by funext n; simp
    rwa [e] at this
  · have := collapse 2 0 (by norm_num) (-1) (by simp)
    have e : (fun n : ℕ => 2 * n + 0) = (fun n => 2 * n) := by funext n; simp
    rwa [e] at this
  · exact collapse 2 1 (by norm_num) (-1) (by simp)
