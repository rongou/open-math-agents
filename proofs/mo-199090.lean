import OMAStatements.S_mo_199090

namespace MultipartitionSaddle

open OMA.S_mo_199090 Filter Topology MeasureTheory

/-- The weight of a tuple of multiplicities. -/
def wt {k M : ℕ} (a : Fin k → Fin (M + 1) → Fin (M + 1)) : ℕ :=
  ∑ c, ∑ j, (j.val + 1) * (a c j).val

theorem term_le_wt {k M : ℕ} (a : Fin k → Fin (M + 1) → Fin (M + 1)) (c : Fin k)
    (j : Fin (M + 1)) : (j.val + 1) * (a c j).val ≤ wt a := by
  unfold wt
  refine le_trans ?_ (Finset.single_le_sum (f := fun c => ∑ j, (j.val + 1) * (a c j).val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ c))
  exact Finset.single_le_sum (f := fun j : Fin (M + 1) => (j.val + 1) * (a c j).val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

/-- Extension by zero of a function on an initial segment, with the sum of weights. -/
theorem sum_extend {n M : ℕ} (h : n ≤ M) (f : Fin (n + 1) → ℕ) :
    ∑ j : Fin (M + 1), (j.val + 1) * (if hj : j.val < n + 1 then f ⟨j.val, hj⟩ else 0) =
      ∑ j : Fin (n + 1), (j.val + 1) * f j := by
  have h1 := Fin.sum_univ_eq_sum_range
    (fun i => (i + 1) * (if hj : i < n + 1 then f ⟨i, hj⟩ else 0)) (M + 1)
  have h2 := Fin.sum_univ_eq_sum_range
    (fun i => (i + 1) * (if hj : i < n + 1 then f ⟨i, hj⟩ else 0)) (n + 1)
  rw [h1]
  have h3 : ∑ j : Fin (n + 1), (j.val + 1) * f j =
      ∑ j : Fin (n + 1), (j.val + 1) * (if hj : j.val < n + 1 then f ⟨j.val, hj⟩ else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dif_pos j.2]
  rw [h3, h2]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
  have : ¬ i < n + 1 := by simpa using hi
  rw [dif_neg this, mul_zero]

theorem card_box_eq (k : ℕ) {n M : ℕ} (h : n ≤ M) :
    Nat.card {a : Fin k → Fin (M + 1) → Fin (M + 1) // wt a = n} = multipartitions k n := by
  unfold multipartitions
  refine Nat.card_congr ?_
  refine
    { toFun := fun a => ⟨fun c j => ⟨(a.1 c ⟨j.val, by omega⟩).val, ?_⟩, ?_⟩
      invFun := fun b => ⟨fun c j => if hj : j.val < n + 1 then
        ⟨(b.1 c ⟨j.val, hj⟩).val, by omega⟩ else 0, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h1 := term_le_wt a.1 c ⟨j.val, by omega⟩
    rw [a.2] at h1
    nlinarith
  · have h0 := a.2
    unfold wt at h0
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← sum_extend h (fun j : Fin (n + 1) => (a.1 c ⟨j.val, by omega⟩).val)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val < n + 1
    · rw [dif_pos hj]
    · have h1 := term_le_wt a.1 c j
      rw [a.2] at h1
      have h2 : (a.1 c j).val = 0 := by
        by_contra h3
        have : 1 ≤ (a.1 c j).val := Nat.one_le_iff_ne_zero.2 h3
        nlinarith
      rw [dif_neg hj, h2]
  · have h0 := b.2
    unfold wt
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← sum_extend h (fun j : Fin (n + 1) => (b.1 c j).val)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val < n + 1
    · simp only [dif_pos hj]
    · simp only [dif_neg hj]; rfl
  · intro a
    apply Subtype.ext
    funext c j
    apply Fin.ext
    by_cases hj : j.val < n + 1
    · simp only [dif_pos hj]
    · have h1 := term_le_wt a.1 c j
      rw [a.2] at h1
      have h2 : (a.1 c j).val = 0 := by
        by_contra h3
        have : 1 ≤ (a.1 c j).val := Nat.one_le_iff_ne_zero.2 h3
        nlinarith
      simp only [dif_neg hj]
      exact h2.symm
  · intro b
    apply Subtype.ext
    funext c j
    apply Fin.ext
    simp only [dif_pos j.2]

/-- The generating polynomial of the multiplicities in one component. -/
noncomputable def boxGen (M : ℕ) (z : ℂ) : ℂ :=
  ∏ j : Fin (M + 1), ∑ a : Fin (M + 1), z ^ ((j.val + 1) * a.val)

theorem boxGen_pow (k M : ℕ) (z : ℂ) :
    boxGen M z ^ k = ∑ a : Fin k → Fin (M + 1) → Fin (M + 1), z ^ wt a := by
  unfold boxGen
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Fintype.sum_pow]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold wt
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [← Finset.prod_pow_eq_pow_sum]

theorem integral_monomial (m n : ℕ) (r : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ m *
      Complex.exp (-(n * θ * Complex.I)) = if m = n then 2 * Real.pi * (r : ℂ) ^ n else 0 := by
  have h1 : ∀ θ : ℝ, ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ m *
      Complex.exp (-(n * θ * Complex.I)) =
      (r : ℂ) ^ m * Complex.exp ((((m : ℂ) - n) * Complex.I) * θ) := by
    intro θ
    rw [mul_pow, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul]
  by_cases hmn : m = n
  · subst hmn
    simp
    ring
  · rw [if_neg hmn]
    have hc : ((m : ℂ) - n) * Complex.I ≠ 0 :=
      mul_ne_zero (sub_ne_zero.2 (by exact_mod_cast hmn)) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have h2 : Complex.exp (((m : ℂ) - n) * Complex.I * (Real.pi : ℝ)) =
        Complex.exp (((m : ℂ) - n) * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨(m : ℤ) - n, ?_⟩
      push_cast
      ring
    rw [h2, sub_self, zero_div, mul_zero]

theorem count_integral (k : ℕ) {n M : ℕ} (h : n ≤ M) (r : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, boxGen M ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ k *
      Complex.exp (-(n * θ * Complex.I)) = 2 * Real.pi * (r : ℂ) ^ n * multipartitions k n := by
  simp_rw [boxGen_pow, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [integral_monomial]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← card_box_eq k h,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    ring
  · intro a _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The size `(j + 1) (l + 1)` attached to a pair of indices. -/
def sz (p : ℕ × ℕ) : ℕ := (p.1 + 1) * (p.2 + 1)

/-- The weight `r ^ ((j + 1) (l + 1)) / (l + 1)`. -/
noncomputable def w (r : ℝ) (p : ℕ × ℕ) : ℝ := r ^ sz p / ((p.2 : ℝ) + 1)

theorem sz_pos (p : ℕ × ℕ) : 1 ≤ sz p := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

theorem w_nonneg {r : ℝ} (hr : 0 ≤ r) (p : ℕ × ℕ) : 0 ≤ w r p := by
  unfold w; positivity

theorem w_le {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (p : ℕ × ℕ) : w r p ≤ r ^ p.1 * r ^ p.2 := by
  unfold w
  have h1 : r ^ sz p ≤ r ^ p.1 * r ^ p.2 := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one hr hr1 (by unfold sz; nlinarith)
  refine le_trans (div_le_self (by positivity) ?_) h1
  have : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
  linarith

theorem summable_succ_pow {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (q : ℕ) :
    Summable fun n : ℕ => ((n : ℝ) + 1) ^ q * r ^ n := by
  rcases hr.eq_or_lt with h0 | h0
  · subst h0
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have : n ≠ 0 := by simpa using hn
    rw [zero_pow this, mul_zero]
  · have h1 := (summable_nat_add_iff 1).2
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) q (r := r) (by
        rw [Real.norm_of_nonneg hr]; exact hr1))
    have h2 := h1.mul_right r⁻¹
    refine h2.congr fun n => ?_
    push_cast
    rw [pow_succ]
    field_simp

theorem summable_w_pow {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (q : ℕ) :
    Summable fun p : ℕ × ℕ => w r p * (sz p : ℝ) ^ q := by
  have h1 := (summable_succ_pow hr hr1 q).mul_of_nonneg (summable_succ_pow hr hr1 q)
    (fun n => by positivity) (fun n => by positivity)
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (w_nonneg hr p) (by positivity))
    (fun p => ?_) h1
  have h2 := mul_le_mul_of_nonneg_right (w_le hr hr1.le p)
    (by positivity : (0 : ℝ) ≤ (sz p : ℝ) ^ q)
  refine h2.trans (le_of_eq ?_)
  unfold sz
  push_cast
  rw [mul_pow]
  ring

theorem summable_w {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) : Summable (w r) := by
  simpa using summable_w_pow hr hr1 0

/-- The logarithm of the partition product, as a double series. -/
noncomputable def G (z : ℂ) : ℂ := ∑' p : ℕ × ℕ, z ^ sz p / ((p.2 : ℂ) + 1)

theorem norm_G_term (z : ℂ) (p : ℕ × ℕ) : ‖z ^ sz p / ((p.2 : ℂ) + 1)‖ = w ‖z‖ p := by
  unfold w
  rw [norm_div, norm_pow]
  congr 1
  have : ((p.2 : ℂ) + 1) = ((p.2 + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_natCast]
  push_cast; ring

theorem summable_G {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun p : ℕ × ℕ => z ^ sz p / ((p.2 : ℂ) + 1) :=
  Summable.of_norm (by simp_rw [norm_G_term]; exact summable_w (norm_nonneg z) hz)

theorem hasSum_neg_log {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun l : ℕ => z ^ (l + 1) / ((l : ℂ) + 1)) (-Complex.log (1 - z)) := by
  have h := Complex.hasSum_taylorSeries_neg_log hz
  have h2 := (hasSum_nat_add_iff' 1).2 h
  simpa using h2

theorem norm_pow_succ_lt {z : ℂ} (hz : ‖z‖ < 1) (j : ℕ) : ‖z ^ (j + 1)‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (Nat.succ_ne_zero j)

theorem hasSum_G {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ => -Complex.log (1 - z ^ (j + 1))) (G z) := by
  refine (summable_G hz).hasSum.prod_fiberwise fun j => ?_
  refine (hasSum_neg_log (norm_pow_succ_lt hz j)).congr_fun fun l => ?_
  unfold sz
  rw [pow_mul]

theorem one_sub_ne {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  have : z = 1 := (sub_eq_zero.1 h).symm
  rw [this, norm_one] at hz
  exact lt_irrefl _ hz

theorem boxGen_eq {z : ℂ} (hz : ‖z‖ < 1) (M : ℕ) :
    boxGen M z = (∏ j ∈ Finset.range (M + 1), (1 + -(z ^ ((j + 1) * (M + 1))))) *
      Complex.exp (∑ j ∈ Finset.range (M + 1), -Complex.log (1 - z ^ (j + 1))) := by
  unfold boxGen
  rw [Complex.exp_sum, ← Finset.prod_mul_distrib,
    ← Fin.prod_univ_eq_prod_range (fun j => (1 + -(z ^ ((j + 1) * (M + 1)))) *
      Complex.exp (-Complex.log (1 - z ^ (j + 1))))]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h1 := one_sub_ne (norm_pow_succ_lt hz j.val)
  rw [Complex.exp_neg, Complex.exp_log h1, ← div_eq_mul_inv, eq_div_iff h1,
    Fin.sum_univ_eq_sum_range (fun a => z ^ ((j.val + 1) * a)) (M + 1)]
  simp_rw [pow_mul]
  rw [geom_sum_mul_neg]
  ring

theorem tendsto_boxGen {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun M => boxGen M z) atTop (𝓝 (Complex.exp (G z))) := by
  have h1 : Tendsto (fun M : ℕ => Complex.exp
      (∑ j ∈ Finset.range (M + 1), -Complex.log (1 - z ^ (j + 1)))) atTop
      (𝓝 (Complex.exp (G z))) :=
    (Complex.continuous_exp.tendsto _).comp
      ((hasSum_G hz).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  have h2 : Tendsto (fun M : ℕ => ∏ j ∈ Finset.range (M + 1), (1 + -(z ^ ((j + 1) * (M + 1)))))
      atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun M : ℕ => Real.exp (((M + 1 : ℕ) : ℝ) * ‖z‖ ^ (M + 1)) - 1)
        atTop (𝓝 0) := by
      have h3 := (tendsto_self_mul_const_pow_of_lt_one (norm_nonneg z) hz).comp
        (tendsto_add_atTop_nat 1)
      have h4 := ((Real.continuous_exp.tendsto 0).comp h3).sub_const 1
      simpa using h4
    refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) hb
    refine (Finset.norm_prod_one_add_sub_one_le _ _).trans ?_
    refine sub_le_sub_right (Real.exp_le_exp.2 ?_) 1
    have h5 : ∀ j ∈ Finset.range (M + 1), ‖-(z ^ ((j + 1) * (M + 1)))‖ ≤ ‖z‖ ^ (M + 1) := by
      intro j _
      rw [norm_neg, norm_pow]
      exact pow_le_pow_of_le_one (norm_nonneg z) hz.le (by nlinarith)
    refine (Finset.sum_le_sum h5).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h6 := h2.mul h1
  rw [one_mul] at h6
  exact h6.congr fun M => (boxGen_eq hz M).symm

theorem norm_boxGen_le {z : ℂ} (hz : ‖z‖ < 1) (M : ℕ) :
    ‖boxGen M z‖ ≤ Real.exp (∑' p, w ‖z‖ p) := by
  have hr := norm_nonneg z
  have hx : ∀ j : ℕ, 0 ≤ ‖z‖ ^ (j + 1) ∧ ‖z‖ ^ (j + 1) < 1 := fun j =>
    ⟨by positivity, pow_lt_one₀ hr hz (Nat.succ_ne_zero j)⟩
  have hf : ∀ j : ℕ, HasSum (fun l : ℕ => w ‖z‖ (j, l)) (-Real.log (1 - ‖z‖ ^ (j + 1))) := by
    intro j
    have := Real.hasSum_pow_div_log_of_abs_lt_one (x := ‖z‖ ^ (j + 1)) (by
      rw [abs_of_nonneg (hx j).1]; exact (hx j).2)
    refine this.congr_fun fun l => ?_
    unfold w sz
    rw [pow_mul]
  have hs := (summable_w hr hz).hasSum.prod_fiberwise hf
  have hnn : ∀ j : ℕ, 0 ≤ -Real.log (1 - ‖z‖ ^ (j + 1)) := fun j =>
    (hf j).nonneg fun l => w_nonneg hr _
  unfold boxGen
  rw [norm_prod]
  calc ∏ j : Fin (M + 1), ‖∑ a : Fin (M + 1), z ^ ((j.val + 1) * a.val)‖
      ≤ ∏ j : Fin (M + 1), Real.exp (-Real.log (1 - ‖z‖ ^ (j.val + 1))) := by
        refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
        rw [Real.exp_neg, Real.exp_log (by linarith [(hx j.val).2])]
        refine (norm_sum_le _ _).trans ?_
        simp_rw [norm_pow, pow_mul]
        rw [Fin.sum_univ_eq_sum_range (fun a => (‖z‖ ^ (j.val + 1)) ^ a) (M + 1),
          ← tsum_geometric_of_lt_one (hx j.val).1 (hx j.val).2]
        exact (summable_geometric_of_lt_one (hx j.val).1 (hx j.val).2).sum_le_tsum _
          fun i _ => pow_nonneg (hx j.val).1 i
    _ = Real.exp (∑ j ∈ Finset.range (M + 1), -Real.log (1 - ‖z‖ ^ (j + 1))) := by
        rw [Real.exp_sum, ← Fin.prod_univ_eq_prod_range
          (fun j => Real.exp (-Real.log (1 - ‖z‖ ^ (j + 1))))]
    _ ≤ Real.exp (∑' p, w ‖z‖ p) :=
        Real.exp_le_exp.2 (sum_le_hasSum _ (fun j _ => hnn j) hs)

theorem partitionProduct_eq {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    partitionProduct r = Real.exp (∑' p, w r p) := by
  have hx : ∀ j : ℕ, 0 ≤ r ^ (j + 1) ∧ r ^ (j + 1) < 1 := fun j =>
    ⟨by positivity, pow_lt_one₀ hr hr1 (Nat.succ_ne_zero j)⟩
  have hf : ∀ j : ℕ, HasSum (fun l : ℕ => w r (j, l)) (Real.log ((1 - r ^ (j + 1))⁻¹)) := by
    intro j
    rw [Real.log_inv]
    have := Real.hasSum_pow_div_log_of_abs_lt_one (x := r ^ (j + 1)) (by
      rw [abs_of_nonneg (hx j).1]; exact (hx j).2)
    refine this.congr_fun fun l => ?_
    unfold w sz
    rw [pow_mul]
  have hs := (summable_w hr hr1).hasSum.prod_fiberwise hf
  unfold partitionProduct
  rw [← Real.rexp_tsum_eq_tprod (fun j => inv_pos.2 (by linarith [(hx j).2])) hs.summable,
    hs.tsum_eq]

theorem key_aux {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (J p : ℕ) (hp : 1 ≤ p) :
    ((J : ℝ) * (1 - ρ)) ^ p * ρ ^ J ≤ (p : ℝ) ^ p * (1 - ρ ^ J) ^ p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  set v : ℝ := J * (-Real.log ρ) / p with hv
  have hlog : 1 - ρ ≤ -Real.log ρ := by linarith [Real.log_le_sub_one_of_pos h0]
  have hv0 : 0 ≤ v := by
    have : 0 ≤ -Real.log ρ := by linarith
    positivity
  set u : ℝ := Real.exp (-v) with hu
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hup : u ^ p = ρ ^ J := by
    rw [hu, ← Real.exp_nat_mul, hv, ← Real.exp_log (pow_pos h0 J), Real.log_pow]
    congr 1
    field_simp
  have h2 : v * u ≤ 1 - u := by
    have h3 : 1 + v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
    have h4 : u * Real.exp v = 1 := by rw [hu, ← Real.exp_add]; simp
    nlinarith
  have h5 : (J : ℝ) * (1 - ρ) * u ≤ p * (1 - ρ ^ J) := by
    have h6 : (J : ℝ) * (1 - ρ) ≤ p * v := by
      have : (p : ℝ) * v = J * (-Real.log ρ) := by rw [hv]; field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    have h7 : ρ ^ J ≤ u := by
      rw [← hup]
      calc u ^ p ≤ u ^ 1 := pow_le_pow_of_le_one hu0.le hu1 hp
        _ = u := pow_one u
    calc (J : ℝ) * (1 - ρ) * u ≤ p * v * u := mul_le_mul_of_nonneg_right h6 hu0.le
      _ = p * (v * u) := by ring
      _ ≤ p * (1 - ρ ^ J) := mul_le_mul_of_nonneg_left (by linarith) hp0.le
  rw [← hup, ← mul_pow, ← mul_pow, hup]
  exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hu0.le) h5 p

theorem key {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (j p : ℕ) (hp : 1 ≤ p) :
    (((j : ℝ) + 1) * (1 - ρ)) ^ p * ρ ^ j ≤ (2 * p : ℝ) ^ p * (1 - ρ ^ (j + 1)) ^ p := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    simp only [Nat.cast_zero, zero_add, one_mul, pow_zero, mul_one, pow_one]
    refine le_mul_of_one_le_left (pow_nonneg (by linarith) _) (one_le_pow₀ (by linarith))
  · have h2 := key_aux h0 h1 j p hp
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have h3 : (((j : ℝ) + 1) * (1 - ρ)) ^ p ≤ (2 : ℝ) ^ p * ((j : ℝ) * (1 - ρ)) ^ p := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith) p
    have h4 : (1 - ρ ^ j) ^ p ≤ (1 - ρ ^ (j + 1)) ^ p := by
      refine pow_le_pow_left₀ (by linarith [pow_le_one₀ (n := j) h0.le h1.le]) ?_ p
      linarith [pow_le_pow_of_le_one h0.le h1.le (by omega : j ≤ j + 1)]
    calc (((j : ℝ) + 1) * (1 - ρ)) ^ p * ρ ^ j
        ≤ (2 : ℝ) ^ p * ((j : ℝ) * (1 - ρ)) ^ p * ρ ^ j :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (2 : ℝ) ^ p * (((j : ℝ) * (1 - ρ)) ^ p * ρ ^ j) := by ring
      _ ≤ (2 : ℝ) ^ p * ((p : ℝ) ^ p * (1 - ρ ^ j) ^ p) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ (2 : ℝ) ^ p * ((p : ℝ) ^ p * (1 - ρ ^ (j + 1)) ^ p) := by gcongr
      _ = (2 * p : ℝ) ^ p * (1 - ρ ^ (j + 1)) ^ p := by rw [mul_pow]; ring

/-- The terms of the series for the mean, the variance and the third cumulant. -/
theorem term_bound {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (j p : ℕ) (hp : 1 ≤ p) :
    ((j : ℝ) + 1) ^ p * r ^ (j + 1) / (1 - r ^ (j + 1)) ^ p ≤
      (4 * p : ℝ) ^ p / (1 - r) ^ p * r * Real.sqrt r ^ j := by
  set ρ := Real.sqrt r with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 h0
  have hρ2 : ρ ^ 2 = r := Real.sq_sqrt h0.le
  have hρ1 : ρ < 1 := by nlinarith
  have hk := key hρ0 hρ1 j p hp
  have hd : 1 - r ≤ 2 * (1 - ρ) := by nlinarith [sq_nonneg (1 - ρ)]
  have hy1 : ρ ^ (j + 1) < 1 := pow_lt_one₀ hρ0.le hρ1 (Nat.succ_ne_zero j)
  have hxy : r ^ (j + 1) ≤ ρ ^ (j + 1) :=
    pow_le_pow_left₀ h0.le (by nlinarith) _
  have hA : 0 < 1 - r ^ (j + 1) := by linarith
  have hB : 0 < 1 - r := by linarith
  rw [div_le_iff₀ (pow_pos hA p)]
  have hpow : r ^ (j + 1) = r * (ρ ^ j * ρ ^ j) := by
    rw [pow_succ, ← hρ2, ← pow_mul, ← pow_add]; ring_nf
  have h2 : ((j : ℝ) + 1) ^ p * (1 - r) ^ p * ρ ^ j ≤
      (4 * p : ℝ) ^ p * (1 - r ^ (j + 1)) ^ p := by
    calc ((j : ℝ) + 1) ^ p * (1 - r) ^ p * ρ ^ j
        ≤ ((j : ℝ) + 1) ^ p * (2 * (1 - ρ)) ^ p * ρ ^ j := by gcongr
      _ = (2 : ℝ) ^ p * ((((j : ℝ) + 1) * (1 - ρ)) ^ p * ρ ^ j) := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ (2 : ℝ) ^ p * ((2 * p : ℝ) ^ p * (1 - ρ ^ (j + 1)) ^ p) := by gcongr
      _ ≤ (2 : ℝ) ^ p * ((2 * p : ℝ) ^ p * (1 - r ^ (j + 1)) ^ p) := by
          have : (1 - ρ ^ (j + 1)) ^ p ≤ (1 - r ^ (j + 1)) ^ p :=
            pow_le_pow_left₀ (by linarith) (by linarith) p
          gcongr
      _ = (4 * p : ℝ) ^ p * (1 - r ^ (j + 1)) ^ p := by
          rw [← mul_assoc, ← mul_pow]; ring_nf
  have h3 : ((j : ℝ) + 1) ^ p * ρ ^ j ≤
      (4 * p : ℝ) ^ p / (1 - r) ^ p * (1 - r ^ (j + 1)) ^ p := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hB p)]
    linarith
  calc ((j : ℝ) + 1) ^ p * r ^ (j + 1)
      = (((j : ℝ) + 1) ^ p * ρ ^ j) * (r * ρ ^ j) := by rw [hpow]; ring
    _ ≤ ((4 * p : ℝ) ^ p / (1 - r) ^ p * (1 - r ^ (j + 1)) ^ p) * (r * ρ ^ j) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

theorem hasSum_bound {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (K : ℝ) :
    ∃ S, HasSum (fun j : ℕ => K * r * Real.sqrt r ^ j) S ∧ (0 ≤ K → S ≤ 2 * K * r / (1 - r)) := by
  set ρ := Real.sqrt r with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 h0
  have hρ2 : ρ ^ 2 = r := Real.sq_sqrt h0.le
  have hρ1 : ρ < 1 := by nlinarith
  refine ⟨_, (hasSum_geometric_of_lt_one hρ0.le hρ1).mul_left (K * r), fun hK => ?_⟩
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by linarith)]
  have hd : 1 - r ≤ 2 * (1 - ρ) := by nlinarith [sq_nonneg (1 - ρ)]
  have := mul_le_mul_of_nonneg_left hd (mul_nonneg hK h0.le)
  linarith

theorem geom_facts {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (j : ℕ) :
    0 < r ^ (j + 1) ∧ r ^ (j + 1) < 1 ∧ ‖r ^ (j + 1)‖ < 1 := by
  have h2 : 0 < r ^ (j + 1) := pow_pos h0 _
  have h3 : r ^ (j + 1) < 1 := pow_lt_one₀ h0.le h1 (Nat.succ_ne_zero j)
  exact ⟨h2, h3, by rw [Real.norm_of_nonneg h2.le]; exact h3⟩

theorem hasSum_mean {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    HasSum (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * r ^ (j + 1) / (1 - r ^ (j + 1)))
      (∑' p, w r p * (sz p : ℝ)) := by
  have hs : Summable fun p => w r p * (sz p : ℝ) := by simpa using summable_w_pow h0.le h1 1
  refine hs.hasSum.prod_fiberwise fun j => ?_
  obtain ⟨h2, h3, h4⟩ := geom_facts h0 h1 j
  have h5 := (hasSum_geometric_of_lt_one h2.le h3).mul_left (((j : ℝ) + 1) * r ^ (j + 1))
  rw [← div_eq_mul_inv] at h5
  push_cast
  refine h5.congr_fun fun l => ?_
  unfold w sz
  push_cast
  have : (l : ℝ) + 1 ≠ 0 := by positivity
  rw [pow_mul, pow_succ (r ^ (j + 1)) l]
  field_simp

theorem mean_eq {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    meanSize r = ∑' p, w r p * (sz p : ℝ) := (hasSum_mean h0 h1).tsum_eq

theorem hasSum_var {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    HasSum (fun j : ℕ => (((j + 1 : ℕ) : ℝ) ^ 2 * r ^ (j + 1)) / (1 - r ^ (j + 1)) ^ 2)
      (∑' p, w r p * (sz p : ℝ) ^ 2) := by
  refine (summable_w_pow h0.le h1 2).hasSum.prod_fiberwise fun j => ?_
  obtain ⟨h2, h3, h4⟩ := geom_facts h0 h1 j
  have h5 := (hasSum_choose_mul_geometric_of_norm_lt_one 1 h4).mul_left
    (((j : ℝ) + 1) ^ 2 * r ^ (j + 1))
  rw [mul_one_div] at h5
  push_cast
  refine h5.congr_fun fun l => ?_
  unfold w sz
  push_cast
  have : (l : ℝ) + 1 ≠ 0 := by positivity
  rw [pow_mul, pow_succ (r ^ (j + 1)) l, Nat.choose_one_right]
  push_cast
  field_simp

theorem var_eq {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    sizeVariance r = ∑' p, w r p * (sz p : ℝ) ^ 2 := (hasSum_var h0 h1).tsum_eq

theorem mean_le {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : meanSize r ≤ 8 * r / (1 - r) ^ 2 := by
  obtain ⟨S, hS, hS'⟩ := hasSum_bound h0 h1 (4 / (1 - r))
  have hB : 0 < 1 - r := by linarith
  rw [mean_eq h0 h1]
  refine (hasSum_le (fun j => ?_) (hasSum_mean h0 h1) hS).trans
    ((hS' (by positivity)).trans (le_of_eq ?_))
  · have := term_bound h0 h1 j 1 le_rfl
    simpa using this
  · field_simp; ring

theorem var_le {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : sizeVariance r ≤ 128 * r / (1 - r) ^ 3 := by
  obtain ⟨S, hS, hS'⟩ := hasSum_bound h0 h1 (64 / (1 - r) ^ 2)
  have hB : 0 < 1 - r := by linarith
  rw [var_eq h0 h1]
  refine (hasSum_le (fun j => ?_) (hasSum_var h0 h1) hS).trans
    ((hS' (by positivity)).trans (le_of_eq ?_))
  · have := term_bound h0 h1 j 2 (by norm_num)
    norm_num at this
    push_cast
    exact this
  · field_simp; ring

theorem le_var {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : r / (1 - r) ^ 3 ≤ sizeVariance r := by
  have hn : ‖r‖ < 1 := by rw [Real.norm_of_nonneg h0.le]; exact h1
  have h5 := (hasSum_choose_mul_geometric_of_norm_lt_one 2 hn).mul_left r
  rw [mul_one_div] at h5
  rw [var_eq h0 h1]
  refine hasSum_le (fun j => ?_) h5 (hasSum_var h0 h1)
  obtain ⟨h2, h3, h4⟩ := geom_facts h0 h1 j
  have h6 : (((j + 2).choose 2 : ℕ) : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by
    rw [Nat.cast_choose_two]
    push_cast
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h7 : 0 < (1 - r ^ (j + 1)) ^ 2 := by
    have : 0 < 1 - r ^ (j + 1) := by linarith
    positivity
  rw [le_div_iff₀ h7]
  have h8 : (1 - r ^ (j + 1)) ^ 2 ≤ 1 := by nlinarith
  push_cast
  calc r * (((j + 2).choose 2 : ℕ) * r ^ j) * (1 - r ^ (j + 1)) ^ 2
      ≤ r * (((j : ℝ) + 1) ^ 2 * r ^ j) * 1 := by gcongr
    _ = ((j : ℝ) + 1) ^ 2 * r ^ (j + 1) := by ring

theorem third_le {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∑' p, w r p * (sz p : ℝ) ^ 3 ≤ 6912 * r / (1 - r) ^ 4 := by
  obtain ⟨S, hS, hS'⟩ := hasSum_bound h0 h1 (3456 / (1 - r) ^ 3)
  have hB : 0 < 1 - r := by linarith
  have hs := summable_w_pow h0.le h1 3
  have hf := hs.hasSum.prod_fiberwise fun j => (hs.prod_factor j).hasSum
  refine (hasSum_le (fun j => ?_) hf hS).trans ((hS' (by positivity)).trans (le_of_eq ?_))
  · obtain ⟨h2, h3, h4⟩ := geom_facts h0 h1 j
    have h5 := (hasSum_choose_mul_geometric_of_norm_lt_one 2 h4).mul_left
      (2 * (((j : ℝ) + 1) ^ 3 * r ^ (j + 1)))
    rw [mul_one_div] at h5
    have h6 := term_bound h0 h1 j 3 (by norm_num)
    norm_num at h6
    have h7 := hasSum_le (fun l => ?_) (hs.prod_factor j).hasSum h5
    · refine h7.trans ?_
      norm_num
      calc 2 * (((j : ℝ) + 1) ^ 3 * r ^ (j + 1)) / (1 - r ^ (j + 1)) ^ 3
          = 2 * (((j : ℝ) + 1) ^ 3 * r ^ (j + 1) / (1 - r ^ (j + 1)) ^ 3) := by ring
        _ ≤ 2 * (1728 / (1 - r) ^ 3 * r * Real.sqrt r ^ j) := by linarith
        _ = 3456 / (1 - r) ^ 3 * r * Real.sqrt r ^ j := by ring
    · have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      have h8 : ((l : ℝ) + 1) ^ 2 ≤ 2 * (((l + 2).choose 2 : ℕ) : ℝ) := by
        rw [Nat.cast_choose_two]
        push_cast
        nlinarith
      have h9 : w r (j, l) * (sz (j, l) : ℝ) ^ 3 =
          ((j : ℝ) + 1) ^ 3 * r ^ (j + 1) * (r ^ (j + 1)) ^ l * ((l : ℝ) + 1) ^ 2 := by
        unfold w sz
        push_cast
        rw [pow_mul, pow_succ (r ^ (j + 1)) l]
        field_simp
      rw [h9]
      calc ((j : ℝ) + 1) ^ 3 * r ^ (j + 1) * (r ^ (j + 1)) ^ l * ((l : ℝ) + 1) ^ 2
          ≤ ((j : ℝ) + 1) ^ 3 * r ^ (j + 1) * (r ^ (j + 1)) ^ l *
              (2 * (((l + 2).choose 2 : ℕ) : ℝ)) := by gcongr
        _ = _ := by ring
  · field_simp; ring

/-- The point of the circle of radius `r` with argument `θ`. -/
noncomputable def pt (r θ : ℝ) : ℂ := (r : ℂ) * Complex.exp (θ * Complex.I)

theorem norm_pt {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖pt r θ‖ = r := by
  unfold pt
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

theorem pt_pow (r θ : ℝ) (n : ℕ) :
    pt r θ ^ n = ((r ^ n : ℝ) : ℂ) * Complex.exp (((n * θ : ℝ) : ℂ) * Complex.I) := by
  unfold pt
  rw [mul_pow, ← Complex.exp_nat_mul]
  push_cast
  congr 2
  ring

theorem continuous_pt (r : ℝ) : Continuous (pt r) := by unfold pt; fun_prop

theorem hasSum_cos {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (θ : ℝ) :
    HasSum (fun j : ℕ => r ^ (j + 1) * (1 - Real.cos (((j + 1 : ℕ) : ℝ) * θ)))
      (r * (1 + r) * (1 - Real.cos θ) /
        ((1 - r) * ((1 - r) ^ 2 + 2 * r * (1 - Real.cos θ)))) := by
  have hz : ‖pt r θ‖ < 1 := by rw [norm_pt h0.le]; exact h1
  have h2 := Complex.hasSum_re ((hasSum_geometric_of_norm_lt_one hz).mul_left (pt r θ))
  have h3 := (hasSum_geometric_of_lt_one h0.le h1).mul_left r
  have h4 := h3.sub h2
  have hc := Real.cos_le_one θ
  have hq : 0 < (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) := by
    have : 0 < (1 - r) ^ 2 := pow_pos (by linarith) 2
    nlinarith [mul_nonneg h0.le (by linarith : 0 ≤ 1 - Real.cos θ)]
  have hre : (pt r θ).re = r * Real.cos θ := by
    unfold pt; rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : (pt r θ).im = r * Real.sin θ := by
    unfold pt; rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hns : Complex.normSq (1 - pt r θ) = (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hre, him, Complex.one_re,
      Complex.one_im]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hval : r * (1 - r)⁻¹ - (pt r θ * (1 - pt r θ)⁻¹).re =
      r * (1 + r) * (1 - Real.cos θ) /
        ((1 - r) * ((1 - r) ^ 2 + 2 * r * (1 - Real.cos θ))) := by
    have hA : (pt r θ * (1 - pt r θ)⁻¹).re =
        r * (Real.cos θ - r) / ((1 - r) ^ 2 + 2 * r * (1 - Real.cos θ)) := by
      rw [Complex.mul_re, Complex.inv_re, Complex.inv_im, hns, Complex.sub_re, Complex.sub_im,
        hre, him, Complex.one_re, Complex.one_im]
      generalize (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) = q
      have h5 : r * Real.cos θ * (1 - r * Real.cos θ) + r * Real.sin θ * (0 - r * Real.sin θ) =
          r * (Real.cos θ - r) := by
        linear_combination (-r ^ 2) * Real.sin_sq_add_cos_sq θ
      rw [← h5]
      ring
    have h5 : (1 - r) ≠ 0 := by linarith
    rw [hA, eq_div_iff (mul_ne_zero h5 hq.ne'), ← div_eq_mul_inv, sub_mul]
    have h6 : r / (1 - r) * ((1 - r) * ((1 - r) ^ 2 + 2 * r * (1 - Real.cos θ))) =
        r * ((1 - r) ^ 2 + 2 * r * (1 - Real.cos θ)) := by
      rw [← mul_assoc, div_mul_cancel₀ _ h5]
    have h7 : r * (Real.cos θ - r) / ((1 - r) ^ 2 + 2 * r * (1 - Real.cos θ)) *
        ((1 - r) * ((1 - r) ^ 2 + 2 * r * (1 - Real.cos θ))) =
        r * (Real.cos θ - r) * (1 - r) := by
      rw [mul_comm (1 - r), ← mul_assoc, div_mul_cancel₀ _ hq.ne']
    rw [h6, h7]
    ring
  rw [hval] at h4
  refine h4.congr_fun fun j => ?_
  have h8 : pt r θ * pt r θ ^ j = pt r θ ^ (j + 1) := by ring
  rw [h8, pt_pow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  ring

/-- The real part of the exponent, with the sign changed. -/
noncomputable def decay (r θ : ℝ) : ℝ := ∑' p, w r p * (1 - Real.cos ((sz p : ℝ) * θ))

theorem summable_decay {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (θ : ℝ) :
    Summable fun p => w r p * (1 - Real.cos ((sz p : ℝ) * θ)) := by
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (w_nonneg h0.le p)
    (by linarith [Real.cos_le_one ((sz p : ℝ) * θ)])) (fun p => ?_)
    ((summable_w h0.le h1).mul_right 2)
  exact mul_le_mul_of_nonneg_left (by linarith [Real.neg_one_le_cos ((sz p : ℝ) * θ)])
    (w_nonneg h0.le p)

theorem le_decay {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (θ : ℝ) :
    r * (1 - Real.cos θ) / ((1 - r) * ((1 - r) ^ 2 + 2 * (1 - Real.cos θ))) ≤ decay r θ := by
  have hc := Real.cos_le_one θ
  have hu : 0 ≤ 1 - Real.cos θ := by linarith
  have hd : 0 < 1 - r := by linarith
  have h2 := hasSum_le_inj (fun j : ℕ => (j, 0)) (fun a b h => (Prod.ext_iff.1 h).1)
    (fun p _ => mul_nonneg (w_nonneg h0.le p) (by linarith [Real.cos_le_one ((sz p : ℝ) * θ)]))
    (fun j => le_of_eq ?_) (hasSum_cos h0 h1 θ) (summable_decay h0 h1 θ).hasSum
  · refine le_trans ?_ h2
    have hq : 0 < (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) := by
      have : 0 < (1 - r) ^ 2 := pow_pos hd 2
      nlinarith [mul_nonneg h0.le hu]
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · nlinarith [mul_nonneg (mul_nonneg h0.le h0.le) hu]
    · refine mul_le_mul_of_nonneg_left ?_ hd.le
      nlinarith
  · unfold w sz
    simp

theorem taylor_bound (y : ℝ) :
    ‖Complex.exp (y * Complex.I) - 1 - y * Complex.I + (y : ℂ) ^ 2 / 2‖ ≤ 4 * |y| ^ 3 := by
  have hn : ‖(y : ℂ) * Complex.I‖ = |y| := by simp
  rcases le_or_gt |y| 1 with h | h
  · have h2 := Complex.exp_bound (x := (y : ℂ) * Complex.I) (by rw [hn]; exact h)
      (n := 3) (by norm_num)
    rw [hn] at h2
    have h3 : Complex.exp (y * Complex.I) - 1 - y * Complex.I + (y : ℂ) ^ 2 / 2 =
        Complex.exp ((y : ℂ) * Complex.I) -
          ∑ m ∈ Finset.range 3, ((y : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [h3]
    refine h2.trans ?_
    have h4 : 0 ≤ |y| ^ 3 := by positivity
    norm_num [Nat.factorial]
    nlinarith
  · have h2 : ‖Complex.exp (y * Complex.I) - 1 - y * Complex.I + (y : ℂ) ^ 2 / 2‖ ≤
        1 + 1 + |y| + |y| ^ 2 / 2 := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
      · rw [Complex.norm_exp_ofReal_mul_I]
      · simp
      · rw [hn]
      · simp
    refine h2.trans ?_
    have h5 : |y| ≤ |y| ^ 3 := by nlinarith [sq_nonneg (|y|)]
    have h6 : |y| ^ 2 ≤ |y| ^ 3 := by nlinarith [sq_nonneg (|y|)]
    linarith

/-- The exponent of one component after the linear term has been removed. -/
noncomputable def psi (r θ : ℝ) : ℂ :=
  G (pt r θ) - G r - ((meanSize r * θ : ℝ) : ℂ) * Complex.I

theorem hasSum_psi {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (θ : ℝ) :
    HasSum (fun p => (w r p : ℂ) * (Complex.exp (((sz p * θ : ℝ) : ℂ) * Complex.I) - 1 -
      ((sz p * θ : ℝ) : ℂ) * Complex.I)) (psi r θ) := by
  have hr : ‖(r : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1
  have hz : ‖pt r θ‖ < 1 := by rw [norm_pt h0.le]; exact h1
  have hG : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun p : ℕ × ℕ => z ^ sz p / ((p.2 : ℂ) + 1)) (G z) :=
    fun z hz => (Summable.of_norm (by
      simp_rw [norm_G_term]; exact summable_w (norm_nonneg z) hz)).hasSum
  have hs1 : Summable fun p => w r p * (sz p : ℝ) := by simpa using summable_w_pow h0.le h1 1
  have hm : HasSum (fun p => (((w r p * (sz p : ℝ)) * θ : ℝ) : ℂ) * Complex.I)
      (((meanSize r * θ : ℝ) : ℂ) * Complex.I) := by
    rw [mean_eq h0 h1]
    exact (Complex.hasSum_ofReal.2 (hs1.hasSum.mul_right θ)).mul_right Complex.I
  refine (((hG _ hz).sub (hG _ hr)).sub hm).congr_fun fun p => ?_
  rw [pt_pow]
  unfold w
  push_cast
  ring

theorem re_psi {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (θ : ℝ) : (psi r θ).re = -decay r θ := by
  have h2 := Complex.hasSum_re (hasSum_psi h0 h1 θ)
  have h3 := (summable_decay h0 h1 θ).hasSum.neg
  refine h2.unique (h3.congr_fun fun p => ?_)
  rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.sub_re, Complex.exp_ofReal_mul_I_re]
  simp
  ring

theorem psi_near {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (θ : ℝ) :
    ‖psi r θ + ((sizeVariance r * θ ^ 2 / 2 : ℝ) : ℂ)‖ ≤
      4 * |θ| ^ 3 * (6912 * r / (1 - r) ^ 4) := by
  have h2 := (summable_w_pow h0.le h1 2).hasSum
  rw [← var_eq h0 h1] at h2
  have h3 := (hasSum_psi h0 h1 θ).add
    (Complex.hasSum_ofReal.2 ((h2.mul_right (θ ^ 2)).div_const 2))
  have h4 := (summable_w_pow h0.le h1 3).hasSum.mul_left (4 * |θ| ^ 3)
  refine le_trans (h3.norm_le_of_bounded h4 fun p => ?_)
    (mul_le_mul_of_nonneg_left (third_le h0 h1) (by positivity))
  have h5 : (w r p : ℂ) * (Complex.exp (((sz p * θ : ℝ) : ℂ) * Complex.I) - 1 -
      ((sz p * θ : ℝ) : ℂ) * Complex.I) + ((w r p * (sz p : ℝ) ^ 2 * θ ^ 2 / 2 : ℝ) : ℂ) =
      (w r p : ℂ) * (Complex.exp (((sz p * θ : ℝ) : ℂ) * Complex.I) - 1 -
      ((sz p * θ : ℝ) : ℂ) * Complex.I + ((sz p * θ : ℝ) : ℂ) ^ 2 / 2) := by
    push_cast; ring
  rw [h5, norm_mul, Complex.norm_real, Real.norm_of_nonneg (w_nonneg h0.le p)]
  refine (mul_le_mul_of_nonneg_left (taylor_bound _) (w_nonneg h0.le p)).trans (le_of_eq ?_)
  rw [abs_mul, Nat.abs_cast, mul_pow]
  ring

theorem continuous_G_pt {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : Continuous fun θ => G (pt r θ) := by
  unfold G
  refine continuous_tsum (u := w r) (fun p => ?_) (summable_w h0.le h1) fun p θ => ?_
  · exact ((continuous_pt r).pow _).div_const _
  · rw [norm_G_term, norm_pt h0.le]

theorem continuous_psi {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : Continuous (psi r) := by
  unfold psi
  exact ((continuous_G_pt h0 h1).sub continuous_const).sub (by fun_prop)

theorem G_real {r : ℝ} : G (r : ℂ) = ((∑' p, w r p : ℝ) : ℂ) := by
  unfold G w
  push_cast
  rfl

/-- The exact integral formula for the number of multipartitions. -/
theorem count_formula {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (k n : ℕ) (hn : (k : ℝ) * meanSize r = n) :
    ((multipartitions k n * r ^ n / partitionProduct r ^ k : ℝ) : ℂ) * (2 * Real.pi) =
      ∫ θ in (-Real.pi)..Real.pi, Complex.exp (k * psi r θ) := by
  have hz : ∀ θ, ‖pt r θ‖ < 1 := fun θ => by rw [norm_pt h0.le]; exact h1
  have hlim : Tendsto (fun M : ℕ => ∫ θ in (-Real.pi)..Real.pi, boxGen M (pt r θ) ^ k *
      Complex.exp (-(n * θ * Complex.I))) atTop
      (𝓝 (∫ θ in (-Real.pi)..Real.pi, Complex.exp (G (pt r θ)) ^ k *
        Complex.exp (-(n * θ * Complex.I)))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => Real.exp (∑' p, w r p) ^ k) (Eventually.of_forall fun M => ?_)
      (Eventually.of_forall fun M => Eventually.of_forall fun θ _ => ?_)
      intervalIntegrable_const (Eventually.of_forall fun θ _ => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      unfold boxGen pt
      fun_prop
    · have h2 : ‖Complex.exp (-(n * θ * Complex.I))‖ = 1 := by
        have : -((n : ℂ) * θ * Complex.I) = ((-(n * θ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, h2, mul_one, norm_pow]
      have h3 := norm_boxGen_le (hz θ) M
      rw [norm_pt h0.le] at h3
      exact pow_le_pow_left₀ (norm_nonneg _) h3 k
    · exact ((tendsto_boxGen (hz θ)).pow k).mul_const _
  have hconst : Tendsto (fun M : ℕ => ∫ θ in (-Real.pi)..Real.pi, boxGen M (pt r θ) ^ k *
      Complex.exp (-(n * θ * Complex.I))) atTop
      (𝓝 (2 * Real.pi * (r : ℂ) ^ n * multipartitions k n)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with M hM
    exact (count_integral k hM r).symm
  have h4 := tendsto_nhds_unique hlim hconst
  have h5 : ∀ θ : ℝ, Complex.exp (k * psi r θ) =
      (Complex.exp (G r) ^ k)⁻¹ * (Complex.exp (G (pt r θ)) ^ k *
        Complex.exp (-(n * θ * Complex.I))) := by
    intro θ
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    have : (n : ℂ) = ((k * meanSize r : ℝ) : ℂ) := by rw [hn]; push_cast; rfl
    rw [this]
    unfold psi
    push_cast
    ring
  simp_rw [h5]
  rw [intervalIntegral.integral_const_mul, h4, partitionProduct_eq h0.le h1, G_real,
    ← Complex.ofReal_exp]
  push_cast
  rw [div_eq_mul_inv]
  ring

theorem pi_sq_le : Real.pi ^ 2 ≤ 10 := by
  have h1 := Real.pi_lt_d2
  have h2 := Real.pi_pos
  nlinarith

/-- The standard deviation of the total size. -/
noncomputable def sd (k : ℕ) (r : ℝ) : ℝ := Real.sqrt (k * sizeVariance r)

theorem sd_facts {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {k : ℕ} (hk : 1 ≤ k) :
    0 < sd k r ∧ sd k r ^ 2 = k * sizeVariance r ∧
      k * r / (1 - r) ^ 3 ≤ sd k r ^ 2 ∧ sd k r ^ 2 ≤ 128 * (k * r / (1 - r) ^ 3) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hd : 0 < 1 - r := by linarith
  have hV : 0 < sizeVariance r := lt_of_lt_of_le (by positivity) (le_var h0 h1)
  have h2 : sd k r ^ 2 = k * sizeVariance r := Real.sq_sqrt (by positivity)
  refine ⟨Real.sqrt_pos.2 (by positivity), h2, ?_, ?_⟩
  · rw [h2, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_var h0 h1) hk0.le
  · rw [h2]
    calc (k : ℝ) * sizeVariance r ≤ k * (128 * r / (1 - r) ^ 3) :=
          mul_le_mul_of_nonneg_left (var_le h0 h1) hk0.le
      _ = _ := by ring

theorem norm_exp_bound {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {k : ℕ} (hk : 1 ≤ k)
    (hx : 1 ≤ k * r / (1 - r)) {s : ℝ} (hs : |s| ≤ Real.pi * sd k r) :
    ‖Complex.exp (k * psi r (s / sd k r))‖ ≤ 2000000 / (1 + s ^ 2) := by
  obtain ⟨hσ, hσ2, hl, hu⟩ := sd_facts h0 h1 hk
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : 0 < 1 - r := by linarith
  set σ := sd k r
  set θ := s / σ with hθ
  set x := k * r / (1 - r) with hxdef
  set A := k * r / (1 - r) ^ 3 with hA
  have hA0 : 0 < A := by positivity
  have hAx : A = x / (1 - r) ^ 2 := by rw [hA, hxdef]; field_simp
  have hsθ : s = θ * σ := by rw [hθ]; field_simp
  have hθπ : |θ| ≤ Real.pi := by
    rw [hθ, abs_div, abs_of_pos hσ, div_le_iff₀ hσ]; exact hs
  have hs2 : s ^ 2 ≤ 128 * A * θ ^ 2 := by
    rw [hsθ, mul_pow]
    nlinarith [sq_nonneg θ]
  have hθ2 : θ ^ 2 ≤ 10 := by
    have : θ ^ 2 ≤ Real.pi ^ 2 := by
      rw [← sq_abs θ]; exact pow_le_pow_left₀ (abs_nonneg _) hθπ 2
    exact this.trans pi_sq_le
  set u := 1 - Real.cos θ with hudef
  have hu1 : θ ^ 2 / 5 ≤ u := by
    have h2 := Real.cos_le_one_sub_mul_cos_sq hθπ
    have h3 : 1 / 5 ≤ 2 / Real.pi ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith [pi_sq_le]
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg θ)
    rw [hudef]
    linarith
  have hu0 : 0 ≤ u := le_trans (by positivity) hu1
  have hdec := le_decay h0 h1 θ
  rw [← hudef] at hdec
  rw [Complex.norm_exp]
  have hre : ((k : ℂ) * psi r θ).re = -(k * decay r θ) := by
    have : ((k : ℂ)) = ((k : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul, re_psi h0 h1]; ring
  rw [hre, Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  rcases le_total (2 * u) ((1 - r) ^ 2) with hc | hc
  · have h2 : A * u / 2 ≤ k * decay r θ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hdec (by linarith))
      have h3 : r * u / ((1 - r) * (2 * (1 - r) ^ 2)) ≤
          r * u / ((1 - r) * ((1 - r) ^ 2 + 2 * u)) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact mul_le_mul_of_nonneg_left (by linarith) hd.le
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (by linarith))
      rw [hA]; field_simp
    have h4 := Real.add_one_le_exp (k * decay r θ)
    have h5 : A * θ ^ 2 / 5 ≤ A * u := by
      have := mul_le_mul_of_nonneg_left hu1 hA0.le
      linarith
    nlinarith
  · have hu2 : 0 < u := by have : 0 < (1 - r) ^ 2 := pow_pos hd 2
                           linarith
    have h2 : x / 4 ≤ k * decay r θ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hdec (by linarith))
      have h3 : r * u / ((1 - r) * (4 * u)) ≤ r * u / ((1 - r) * ((1 - r) ^ 2 + 2 * u)) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact mul_le_mul_of_nonneg_left (by linarith) hd.le
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (by linarith))
      rw [hxdef]; field_simp
    have hinv : 1 / (1 - r) ≤ 2 * x := by
      rcases le_total r (1 / 2) with h | h
      · have : 1 / (1 - r) ≤ 2 := by rw [div_le_iff₀ hd]; linarith
        linarith
      · rw [hxdef, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hd.le
        nlinarith
    have hA2 : A ≤ 4 * x ^ 3 := by
      have h3 : A = x * (1 / (1 - r)) ^ 2 := by rw [hAx]; field_simp
      have h4 : (1 / (1 - r)) ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
      rw [h3]
      nlinarith
    have h5 : (x / 4) ^ 3 / 6 ≤ Real.exp (x / 4) := by
      have := Real.pow_div_factorial_le_exp (x / 4) (by linarith) 3
      norm_num [Nat.factorial] at this ⊢
      linarith
    have h6 := Real.exp_le_exp.2 h2
    have h7 : 1 ≤ Real.exp (x / 4) := Real.one_le_exp (by linarith)
    have h8 : s ^ 2 ≤ 1280 * A := by nlinarith
    nlinarith

theorem tendsto_main (k : ℕ → ℕ) (r : ℕ → ℝ) (h0 : ∀ i, 0 < r i) (h1 : ∀ i, r i < 1)
    (hx : Tendsto (fun i => k i * r i / (1 - r i)) atTop atTop) :
    Tendsto (fun i => ((sd (k i) (r i) : ℝ) : ℂ) *
      ∫ θ in (-Real.pi)..Real.pi, Complex.exp (k i * psi (r i) θ)) atTop
      (𝓝 ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) := by
  have hx1 : ∀ᶠ i in atTop, 1 ≤ k i * r i / (1 - r i) := hx.eventually_ge_atTop 1
  have hk1 : ∀ᶠ i in atTop, 1 ≤ k i := by
    filter_upwards [hx1] with i hi
    by_contra h
    have : k i = 0 := by omega
    rw [this] at hi
    norm_num at hi
  set F : ℕ → ℝ → ℂ := fun i => Set.indicator
    (Set.Ioc (-(Real.pi * sd (k i) (r i))) (Real.pi * sd (k i) (r i)))
    (fun s => Complex.exp (k i * psi (r i) (s / sd (k i) (r i)))) with hF
  have hEq : ∀ᶠ i in atTop, ∫ s, F i s = ((sd (k i) (r i) : ℝ) : ℂ) *
      ∫ θ in (-Real.pi)..Real.pi, Complex.exp (k i * psi (r i) θ) := by
    filter_upwards [hk1] with i hi
    obtain ⟨hσ, -, -, -⟩ := sd_facts (h0 i) (h1 i) hi
    have h2 := intervalIntegral.integral_comp_div
      (a := -(Real.pi * sd (k i) (r i))) (b := Real.pi * sd (k i) (r i))
      (fun θ => Complex.exp (k i * psi (r i) θ)) hσ.ne'
    rw [neg_div, mul_div_cancel_right₀ _ hσ.ne'] at h2
    rw [hF]
    simp only
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le
      (by have := mul_pos Real.pi_pos hσ; linarith), h2, Complex.real_smul]
  have hσx : ∀ᶠ i in atTop, Real.sqrt (k i * r i / (1 - r i)) ≤ (1 - r i) * sd (k i) (r i) := by
    filter_upwards [hk1] with i hi
    obtain ⟨hσ, -, hl, -⟩ := sd_facts (h0 i) (h1 i) hi
    have hd : 0 < 1 - r i := by linarith [h1 i]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl (sq_nonneg _))
    field_simp
  have hsq : Tendsto (fun i => Real.sqrt (k i * r i / (1 - r i))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hx
  have hgauss : ∫ s : ℝ, ((Real.exp (-(1 / 2) * s ^ 2) : ℝ) : ℂ) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
    refine (integral_ofReal (𝕜 := ℂ) (f := fun s : ℝ => Real.exp (-(1 / 2) * s ^ 2))).trans ?_
    rw [integral_gaussian]
    have h2 : Real.pi / (1 / 2) = 2 * Real.pi := by ring
    rw [h2]
    rfl
  rw [← hgauss]
  refine Tendsto.congr' hEq ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun s => 2000000 * (1 + s ^ 2)⁻¹)
    (Eventually.of_forall fun i => ?_) ?_ (integrable_inv_one_add_sq.const_mul _)
    (Eventually.of_forall fun s => ?_)
  · refine AEStronglyMeasurable.indicator (Continuous.aestronglyMeasurable ?_) measurableSet_Ioc
    exact Complex.continuous_exp.comp (continuous_const.mul
      ((continuous_psi (h0 i) (h1 i)).comp (continuous_id.div_const _)))
  · filter_upwards [hx1, hk1] with i hi hi1
    refine Eventually.of_forall fun s => ?_
    rw [hF]
    simp only
    by_cases hs : s ∈ Set.Ioc (-(Real.pi * sd (k i) (r i))) (Real.pi * sd (k i) (r i))
    · rw [Set.indicator_of_mem hs, ← div_eq_mul_inv]
      exact norm_exp_bound (h0 i) (h1 i) hi1 hi (abs_le.2 ⟨hs.1.le, hs.2⟩)
    · rw [Set.indicator_of_notMem hs, norm_zero]
      positivity
  · have hmem : ∀ᶠ i in atTop, F i s = Complex.exp (k i * psi (r i) (s / sd (k i) (r i))) := by
      filter_upwards [hσx, hk1, hsq.eventually_gt_atTop |s|] with i hi hi1 hi2
      obtain ⟨hσ, -, -, -⟩ := sd_facts (h0 i) (h1 i) hi1
      have h2 : |s| < Real.pi * sd (k i) (r i) := by
        have h3 : (1 - r i) * sd (k i) (r i) ≤ 1 * sd (k i) (r i) :=
          mul_le_mul_of_nonneg_right (by linarith [h0 i]) hσ.le
        have h4 : 1 * sd (k i) (r i) ≤ Real.pi * sd (k i) (r i) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) hσ.le
        linarith
      have h5 := abs_lt.1 h2
      have h6 : s ∈ Set.Ioc (-(Real.pi * sd (k i) (r i))) (Real.pi * sd (k i) (r i)) :=
        ⟨h5.1, h5.2.le⟩
      rw [hF]
      exact Set.indicator_of_mem h6 _
    refine Tendsto.congr' (hmem.mono fun i hi => hi.symm) ?_
    rw [show ((Real.exp (-(1 / 2) * s ^ 2) : ℝ) : ℂ) =
      Complex.exp (((-(1 / 2) * s ^ 2 : ℝ) : ℂ)) from Complex.ofReal_exp _]
    refine (Complex.continuous_exp.tendsto _).comp ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun i => 27648 * |s| ^ 3 * (Real.sqrt (k i * r i / (1 - r i)))⁻¹)
        atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp hsq).const_mul (27648 * |s| ^ 3)
      rw [mul_zero] at this
      exact this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [hσx, hk1, hsq.eventually_gt_atTop 0] with i hi hi1 hi2
    obtain ⟨hσ, hσ2, hl, -⟩ := sd_facts (h0 i) (h1 i) hi1
    have hd : 0 < 1 - r i := by linarith [h1 i]
    have hk0 : (0 : ℝ) < k i := by exact_mod_cast hi1
    have hr0 := h0 i
    have hP := psi_near (h0 i) (h1 i) (s / sd (k i) (r i))
    set σ := sd (k i) (r i) with hσdef
    have h6 : (k i : ℂ) * psi (r i) (s / σ) - ((-(1 / 2) * s ^ 2 : ℝ) : ℂ) =
        (k i : ℂ) * (psi (r i) (s / σ) + ((sizeVariance (r i) * (s / σ) ^ 2 / 2 : ℝ) : ℂ)) := by
      have h7 : (k i : ℝ) * (sizeVariance (r i) * (s / σ) ^ 2 / 2) = 1 / 2 * s ^ 2 := by
        have : (k i : ℝ) * (sizeVariance (r i) * (s / σ) ^ 2 / 2) =
            (k i * sizeVariance (r i)) * (s / σ) ^ 2 / 2 := by ring
        rw [this, ← hσ2]
        field_simp
      rw [mul_add]
      have h8 : (k i : ℂ) * ((sizeVariance (r i) * (s / σ) ^ 2 / 2 : ℝ) : ℂ) =
          ((1 / 2 * s ^ 2 : ℝ) : ℂ) := by rw [← h7]; push_cast; ring
      rw [h8]
      push_cast
      ring
    rw [h6, norm_mul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left hP hk0.le).trans ?_
    have h9 : (k i : ℝ) * (4 * |s / σ| ^ 3 * (6912 * r i / (1 - r i) ^ 4)) =
        27648 * |s| ^ 3 * ((k i * r i / (1 - r i) ^ 3) / σ ^ 2 * ((1 - r i) * σ)⁻¹) := by
      rw [abs_div, abs_of_pos hσ]
      field_simp
      ring
    rw [h9]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h10 : (k i * r i / (1 - r i) ^ 3) / σ ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hl
    calc (k i * r i / (1 - r i) ^ 3) / σ ^ 2 * ((1 - r i) * σ)⁻¹
        ≤ 1 * ((1 - r i) * σ)⁻¹ := mul_le_mul_of_nonneg_right h10 (by positivity)
      _ = ((1 - r i) * σ)⁻¹ := one_mul _
      _ ≤ _ := inv_anti₀ hi2 hi

theorem param_large {k n N : ℕ} {r : ℝ} (hs : IsSaddle k n r) (hk : N ≤ k) (hn : N ≤ n) :
    (N : ℝ) / 16 ≤ k * r / (1 - r) := by
  obtain ⟨h0, h1, h2⟩ := hs
  have hd : 0 < 1 - r := by linarith
  have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [le_div_iff₀ hd]
  rcases le_total r (1 / 2) with h | h
  · have h3 := mul_le_mul_of_nonneg_left (mean_le h0 h1) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    rw [h2] at h3
    have h4 : (n : ℝ) * (1 - r) ^ 2 ≤ k * (8 * r) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h3
      exact h3
    have h5 : (N : ℝ) * (1 - r) ^ 2 ≤ k * (8 * r) :=
      (mul_le_mul_of_nonneg_right hn' (by positivity)).trans h4
    have h6 : (1 - r) / 2 ≤ (1 - r) ^ 2 := by nlinarith
    have h7 := mul_le_mul_of_nonneg_left h6 hN
    linarith
  · have h3 : (k : ℝ) * (1 / 2) ≤ k * r := mul_le_mul_of_nonneg_left h (by linarith)
    have h4 : (N : ℝ) / 16 * (1 - r) ≤ N / 16 * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

theorem normalized_eq {k n : ℕ} {r : ℝ} (hs : IsSaddle k n r) :
    ((normalizedCount k n r : ℝ) : ℂ) =
      ((Real.sqrt (2 * Real.pi) / (2 * Real.pi) : ℝ) : ℂ) * (((sd k r : ℝ) : ℂ) *
        ∫ θ in (-Real.pi)..Real.pi, Complex.exp (k * psi r θ)) := by
  obtain ⟨h0, h1, h2⟩ := hs
  rw [← count_formula h0 h1 k n h2]
  have h3 : Real.sqrt (2 * Real.pi * k * sizeVariance r) = Real.sqrt (2 * Real.pi) * sd k r := by
    unfold sd
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  have h4 : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [h4, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  unfold normalizedCount
  rw [h3]
  have := Real.pi_pos
  field_simp

theorem mean_strictMono {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a < b) :
    meanSize a < meanSize b := by
  have hterm : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) * a ^ (j + 1) / (1 - a ^ (j + 1)) <
      ((j + 1 : ℕ) : ℝ) * b ^ (j + 1) / (1 - b ^ (j + 1)) := by
    intro j
    obtain ⟨h2, h3, -⟩ := geom_facts ha (hab.trans hb) j
    obtain ⟨h4, h5, -⟩ := geom_facts (ha.trans hab) hb j
    have h6 : a ^ (j + 1) < b ^ (j + 1) := pow_lt_pow_left₀ hab ha.le (Nat.succ_ne_zero j)
    have h7 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    refine div_lt_div₀ (mul_lt_mul_of_pos_left h6 h7) (by linarith) (by positivity) (by linarith)
  exact Summable.tsum_lt_tsum (fun j => (hterm j).le) (hterm 0)
    (hasSum_mean ha (hab.trans hb)).summable (hasSum_mean (ha.trans hab) hb).summable

theorem mean_continuousOn {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ContinuousOn meanSize (Set.Icc a b) := by
  rcases lt_or_ge b a with hab | hab
  · rw [Set.Icc_eq_empty (by linarith)]; exact continuousOn_empty _
  have hb0 : 0 < b := ha.trans_le hab
  unfold meanSize
  refine continuousOn_tsum (u := fun j : ℕ => ((j + 1 : ℕ) : ℝ) * b ^ (j + 1) / (1 - b ^ (j + 1)))
    (fun j => ?_) (hasSum_mean hb0 hb).summable fun j x hx => ?_
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
    have := (geom_facts (ha.trans_le hx.1) (hx.2.trans_lt hb) j).2.1
    linarith
  · obtain ⟨h2, h3, -⟩ := geom_facts (ha.trans_le hx.1) (hx.2.trans_lt hb) j
    obtain ⟨h4, h5, -⟩ := geom_facts hb0 hb j
    have h6 : x ^ (j + 1) ≤ b ^ (j + 1) := pow_le_pow_left₀ (ha.le.trans hx.1) hx.2 _
    have h8 : 0 < 1 - x ^ (j + 1) := by linarith
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h6 (by positivity))
      (by linarith) (by linarith)

theorem exists_unique_saddle (k n : ℕ) (hk : 0 < k) (hn : 0 < n) : ∃! r : ℝ, IsSaddle k n r := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set q : ℝ := n / k with hq
  have hq0 : 0 < q := by positivity
  have hiff : ∀ r, (k : ℝ) * meanSize r = n ↔ meanSize r = q := fun r => by
    rw [hq, eq_div_iff hk0.ne', mul_comm]
  set b : ℝ := q / (1 + q) with hb
  set a : ℝ := b / 32 with ha
  have hb0 : 0 < b := by positivity
  have hb1 : b < 1 := by rw [hb, div_lt_one (by positivity)]; linarith
  have hbq : b ≤ q := div_le_self hq0.le (by linarith)
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := by linarith
  have hab : a ≤ b := by linarith
  have h2 : meanSize a ≤ q := by
    refine (mean_le ha0 ha1).trans ?_
    have : 1 / 4 ≤ (1 - a) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h3 : q ≤ meanSize b := by
    have h4 := (hasSum_mean hb0 hb1).summable.sum_le_tsum {0} (fun j _ => by
      obtain ⟨h4, h5, -⟩ := geom_facts hb0 hb1 j
      have : 0 < 1 - b ^ (j + 1) := by linarith
      positivity)
    refine le_trans (le_of_eq ?_) h4
    rw [Finset.sum_singleton]
    have h5 : (1 + q) ≠ 0 := by positivity
    simp only [zero_add, Nat.cast_one, one_mul, pow_one]
    rw [eq_div_iff (by linarith), hb]
    field_simp
    ring
  obtain ⟨r, hr, hr2⟩ := intermediate_value_Icc hab (mean_continuousOn ha0 hb1) ⟨h2, h3⟩
  refine ⟨r, ⟨ha0.trans_le hr.1, hr.2.trans_lt hb1, (hiff r).2 hr2⟩, fun r' hr' => ?_⟩
  obtain ⟨h5, h6, h7⟩ := hr'
  rw [hiff] at h7
  rcases lt_trichotomy r' r with h | h | h
  · have := mean_strictMono h5 (hr.2.trans_lt hb1) h
    rw [h7, hr2] at this
    exact absurd this (lt_irrefl _)
  · exact h
  · have := mean_strictMono (ha0.trans_le hr.1) h6 h
    rw [h7, hr2] at this
    exact absurd this (lt_irrefl _)

theorem main_proof :
    (∀ k n : ℕ, 0 < k → 0 < n → ∃! r : ℝ, IsSaddle k n r) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ k n : ℕ, N ≤ k → N ≤ n → ∀ r : ℝ, IsSaddle k n r →
        |normalizedCount k n r - 1| < ε) := by
  refine ⟨exists_unique_saddle, fun ε hε => ?_⟩
  by_contra hcon
  push Not at hcon
  choose k n hk hn r hs hfar using hcon
  have hx : Tendsto (fun i => k i * r i / (1 - r i)) atTop atTop :=
    tendsto_atTop_mono (fun i => param_large (hs i) (hk i) (hn i))
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
  have h1 := (tendsto_main k r (fun i => (hs i).1) (fun i => (hs i).2.1) hx).const_mul
    ((Real.sqrt (2 * Real.pi) / (2 * Real.pi) : ℝ) : ℂ)
  have h2 : ((Real.sqrt (2 * Real.pi) / (2 * Real.pi) : ℝ) : ℂ) *
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [div_mul_eq_mul_div, Real.mul_self_sqrt (by positivity)]
    exact div_self (by positivity)
  rw [h2] at h1
  have h3 : Tendsto (fun i => normalizedCount (k i) (n i) (r i)) atTop (𝓝 1) := by
    rw [← Filter.tendsto_ofReal_iff]
    exact h1.congr fun i => (normalized_eq (hs i)).symm
  have h4 := (Metric.tendsto_atTop.1 h3) ε hε
  obtain ⟨N, hN⟩ := h4
  have h5 := hN N le_rfl
  rw [Real.dist_eq] at h5
  exact absurd (hfar N) (not_le.2 h5)

end MultipartitionSaddle

theorem OMA.solution : type_of% @OMA.S_mo_199090.main := MultipartitionSaddle.main_proof
