import OMAStatements.S_mo_387430

open OMA.S_mo_387430
open Filter MeasureTheory
open scoped Topology ENNReal ComplexConjugate

namespace OMA.P_mo_387430

noncomputable def QQ (a b : ℂ) : ℝ :=
  Complex.normSq (a - b) / ((1 - Complex.normSq a) * (1 - Complex.normSq b))

def PP (z : ℂ) : Prop := 0 ≤ z.re ∧ 0 ≤ z.im ∧ Complex.normSq z < 1

lemma nsq_den (z : ℂ) : Complex.normSq (1 + z / 2) = (1 + z.re / 2) ^ 2 + (z.im / 2) ^ 2 := by
  simp [Complex.normSq_apply]; ring

lemma nsq_num (z : ℂ) : Complex.normSq (z + 1 / 2) = (z.re + 1 / 2) ^ 2 + z.im ^ 2 := by
  simp [Complex.normSq_apply]; ring

lemma nsq_eq (z : ℂ) : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
  simp [Complex.normSq_apply]; ring

lemma den_pos (z : ℂ) (h : Complex.normSq z < 1 ∨ 0 ≤ z.re) : 0 < Complex.normSq (1 + z / 2) := by
  rw [nsq_den]
  have h1 : 0 < 1 + z.re / 2 := by
    rcases h with h | h
    · rw [nsq_eq] at h; nlinarith [sq_nonneg z.im, sq_nonneg (z.re + 1)]
    · linarith
  have := pow_pos h1 2
  nlinarith [sq_nonneg (z.im / 2)]

lemma den_ne (z : ℂ) (h : Complex.normSq z < 1 ∨ 0 ≤ z.re) : (1 + z / 2) ≠ 0 := by
  intro h0
  have := den_pos z h
  rw [h0] at this; simp at this

lemma T_one_sub (z : ℂ) (h : Complex.normSq z < 1 ∨ 0 ≤ z.re) :
    1 - Complex.normSq (translation z) = 3 / 4 * (1 - Complex.normSq z) / Complex.normSq (1 + z / 2) := by
  have hA := (den_pos z h).ne'
  rw [translation, Complex.normSq_div, eq_div_iff hA, sub_mul, div_mul_cancel₀ _ hA, nsq_den, nsq_num,
    nsq_eq]
  ring

lemma T_sub (z u : ℂ) (hz : 1 + z / 2 ≠ 0) (hu : 1 + u / 2 ≠ 0) :
    (translation z - translation u) * ((1 + z / 2) * (1 + u / 2)) = ((3 / 4 : ℝ) : ℂ) * (z - u) := by
  have hz2 : (2 : ℂ) + z ≠ 0 := by intro h; apply hz; linear_combination h / 2
  have hu2 : (2 : ℂ) + u ≠ 0 := by intro h; apply hu; linear_combination h / 2
  unfold translation
  push_cast
  field_simp
  ring

lemma Q_T (z u : ℂ) (hz : Complex.normSq z < 1) (hu : Complex.normSq u < 1) :
    QQ (translation z) (translation u) = QQ z u := by
  have hA := den_pos z (Or.inl hz)
  have hB := den_pos u (Or.inl hu)
  have h1 := congrArg Complex.normSq (T_sub z u (den_ne z (Or.inl hz)) (den_ne u (Or.inl hu)))
  rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal] at h1
  have e1 : Complex.normSq (translation z - translation u) =
      (3 / 4 * (3 / 4)) * Complex.normSq (z - u) / (Complex.normSq (1 + z / 2) * Complex.normSq (1 + u / 2)) := by
    rw [eq_div_iff (by positivity), h1]
  unfold QQ
  rw [e1, T_one_sub z (Or.inl hz), T_one_sub u (Or.inl hu)]
  have hz' : 1 - Complex.normSq z ≠ 0 := by linarith
  have hu' : 1 - Complex.normSq u ≠ 0 := by linarith
  have hA' := hA.ne'
  have hB' := hB.ne'
  generalize Complex.normSq (1 + z / 2) = A at *
  generalize Complex.normSq (1 + u / 2) = B at *
  generalize Complex.normSq (z - u) = n at *
  generalize Complex.normSq z = a at *
  generalize Complex.normSq u = b at *
  field_simp
  try ring

lemma Q_rot (c a b : ℂ) (hc : Complex.normSq c = 1) : QQ (c * a) (c * b) = QQ a b := by
  unfold QQ
  rw [← mul_sub, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, hc]
  simp

lemma nsq_negI (z : ℂ) : Complex.normSq (-Complex.I * z) = Complex.normSq z := by
  rw [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_I, one_mul]

lemma nsq_I (z : ℂ) : Complex.normSq (Complex.I * z) = Complex.normSq z := by
  rw [Complex.normSq_mul, Complex.normSq_I, one_mul]

lemma T_lt (z : ℂ) (hz : Complex.normSq z < 1) : Complex.normSq (translation z) < 1 := by
  have h := T_one_sub z (Or.inl hz)
  have hA := den_pos z (Or.inl hz)
  have : 0 < 3 / 4 * (1 - Complex.normSq z) / Complex.normSq (1 + z / 2) := by
    apply div_pos _ hA; linarith
  linarith

lemma step_lt (b : Bool) (z : ℂ) (hz : Complex.normSq z < 1) : Complex.normSq (step b z) < 1 := by
  cases b
  · simpa [step] using T_lt z hz
  · show Complex.normSq (Complex.I * translation (-Complex.I * z)) < 1
    rw [nsq_I]
    exact T_lt _ (by rw [nsq_negI]; exact hz)

lemma Q_step (b : Bool) (z u : ℂ) (hz : Complex.normSq z < 1) (hu : Complex.normSq u < 1) :
    QQ (step b z) (step b u) = QQ z u := by
  cases b
  · simpa [step] using Q_T z u hz hu
  · show QQ (Complex.I * translation (-Complex.I * z)) (Complex.I * translation (-Complex.I * u)) = QQ z u
    rw [Q_rot _ _ _ Complex.normSq_I, Q_T _ _ (by rw [nsq_negI]; exact hz) (by rw [nsq_negI]; exact hu),
      Q_rot _ _ _ (by rw [Complex.normSq_neg, Complex.normSq_I])]

lemma key_id (a b : ℂ) :
    Complex.normSq (1 - conj b * a) = Complex.normSq (a - b) + (1 - Complex.normSq a) * (1 - Complex.normSq b) := by
  simp [Complex.normSq_apply]; ring

lemma rho_eq (a b : ℂ) (ha : Complex.normSq a < 1) (hb : Complex.normSq b < 1) :
    ‖(a - b) / (1 - conj b * a)‖ = Real.sqrt (QQ a b / (QQ a b + 1)) := by
  rw [Complex.norm_def, Complex.normSq_div]
  congr 1
  rw [key_id]
  unfold QQ
  have hp : 0 < (1 - Complex.normSq a) * (1 - Complex.normSq b) := by
    apply mul_pos <;> linarith
  have hn : 0 ≤ Complex.normSq (a - b) := Complex.normSq_nonneg _
  have hnp : Complex.normSq (a - b) + (1 - Complex.normSq a) * (1 - Complex.normSq b) ≠ 0 := by linarith
  rw [div_add_one hp.ne', div_div_div_cancel_right₀ hp.ne']

lemma dist_Q (a b : ℂ) (ha : Complex.normSq a < 1) (hb : Complex.normSq b < 1) :
    distance a b = Real.log ((1 + Real.sqrt (QQ a b / (QQ a b + 1))) / (1 - Real.sqrt (QQ a b / (QQ a b + 1)))) := by
  simp only [distance]
  rw [rho_eq a b ha hb]

lemma T_re_nonneg (z : ℂ) (hz : 0 ≤ z.re) : 0 ≤ (translation z).re := by
  unfold translation
  rw [Complex.div_re]
  have e1 : (z + 1 / 2).re = z.re + 1 / 2 := by simp
  have e2 : (z + 1 / 2).im = z.im := by simp
  have e3 : (1 + z / 2).re = 1 + z.re / 2 := by simp
  have e4 : (1 + z / 2).im = z.im / 2 := by simp
  rw [e1, e2, e3, e4]
  apply add_nonneg
  · apply div_nonneg _ (Complex.normSq_nonneg _); nlinarith
  · apply div_nonneg _ (Complex.normSq_nonneg _); nlinarith [sq_nonneg z.im]

lemma T_im (z : ℂ) : (translation z).im = 3 / 4 * z.im / Complex.normSq (1 + z / 2) := by
  unfold translation
  rw [Complex.div_im]
  have e1 : (z + 1 / 2).re = z.re + 1 / 2 := by simp
  have e2 : (z + 1 / 2).im = z.im := by simp
  have e3 : (1 + z / 2).re = 1 + z.re / 2 := by simp
  have e4 : (1 + z / 2).im = z.im / 2 := by simp
  rw [e1, e2, e3, e4]
  ring

lemma negI_re (z : ℂ) : (-Complex.I * z).re = z.im := by simp
lemma negI_im (z : ℂ) : (-Complex.I * z).im = -z.re := by simp

lemma step_P (b : Bool) (z : ℂ) (hz : PP z) : PP (step b z) := by
  obtain ⟨h1, h2, h3⟩ := hz
  refine ⟨?_, ?_, step_lt b z h3⟩
  · cases b
    · simpa [step] using T_re_nonneg z h1
    · show 0 ≤ (Complex.I * translation (-Complex.I * z)).re
      rw [Complex.I_mul_re, T_im, negI_im]
      have := Complex.normSq_nonneg (1 + -Complex.I * z / 2)
      have : 0 ≤ 3 / 4 * z.re / Complex.normSq (1 + -Complex.I * z / 2) := by positivity
      linarith [show 3 / 4 * -z.re / Complex.normSq (1 + -Complex.I * z / 2) =
        -(3 / 4 * z.re / Complex.normSq (1 + -Complex.I * z / 2)) by ring]
  · cases b
    · show 0 ≤ (translation z).im
      rw [T_im]
      have := Complex.normSq_nonneg (1 + z / 2)
      positivity
    · show 0 ≤ (Complex.I * translation (-Complex.I * z)).im
      rw [Complex.I_mul_im]
      exact T_re_nonneg _ (by rw [negI_re]; exact h2)

lemma step_contr (b : Bool) (z : ℂ) (hz : PP z) :
    1 - Complex.normSq (step b z) ≤ 3 / 4 * (1 - Complex.normSq z) := by
  obtain ⟨h1, h2, h3⟩ := hz
  have gen : ∀ v : ℂ, 0 ≤ v.re → Complex.normSq v < 1 →
      1 - Complex.normSq (translation v) ≤ 3 / 4 * (1 - Complex.normSq v) := by
    intro v hv1 hv2
    rw [T_one_sub v (Or.inl hv2)]
    have hA : 1 ≤ Complex.normSq (1 + v / 2) := by
      rw [nsq_den]; nlinarith [sq_nonneg (v.im / 2), sq_nonneg v.re]
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ 3 / 4 * (1 - Complex.normSq v) := by linarith
    nlinarith
  cases b
  · simpa [step] using gen z h1 h3
  · show 1 - Complex.normSq (Complex.I * translation (-Complex.I * z)) ≤ _
    rw [nsq_I]
    have := gen (-Complex.I * z) (by rw [negI_re]; exact h2) (by rw [nsq_negI]; exact h3)
    rwa [nsq_negI] at this

noncomputable def c1 : ℂ := ((5 / 4 : ℝ) : ℂ)
noncomputable def c2 : ℂ := Complex.I * ((5 / 4 : ℝ) : ℂ)

lemma T_D1 (z : ℂ) (hz : 0 ≤ z.re) : Complex.normSq (translation z - c1) ≤ 9 / 16 := by
  have hne := den_ne z (Or.inr hz)
  have hA := den_pos z (Or.inr hz)
  have e : (translation z - c1) * (1 + z / 2) = ((3 / 8 : ℝ) : ℂ) * (z - 2) := by
    have hz2 : (2 : ℂ) + z ≠ 0 := by intro h; apply hne; linear_combination h / 2
    unfold translation c1
    push_cast
    field_simp
    ring
  have h1 := congrArg Complex.normSq e
  rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal] at h1
  have h2 : Complex.normSq (z - 2) = (z.re - 2) ^ 2 + z.im ^ 2 := by
    simp [Complex.normSq_apply]; ring
  rw [h2, nsq_den] at h1
  rw [nsq_den] at hA
  by_contra hc
  push_neg at hc
  have := mul_lt_mul_of_pos_right hc hA
  nlinarith

lemma step_D (b : Bool) (z : ℂ) (hz : PP z) :
    Complex.normSq (step b z - (if b then c2 else c1)) ≤ 9 / 16 := by
  obtain ⟨h1, h2, h3⟩ := hz
  cases b
  · simpa [step] using T_D1 z h1
  · show Complex.normSq (Complex.I * translation (-Complex.I * z) - c2) ≤ 9 / 16
    unfold c2
    rw [← mul_sub, nsq_I]
    exact T_D1 _ (by rw [negI_re]; exact h2)

lemma D_disj (a : ℂ) (h1 : Complex.normSq (a - c1) ≤ 9 / 16) (h2 : Complex.normSq (a - c2) ≤ 9 / 16) :
    False := by
  simp [c1, c2, Complex.normSq_apply] at h1 h2
  nlinarith [sq_nonneg (a.re - 5 / 8), sq_nonneg (a.im - 5 / 8)]

lemma D_closed (c : ℂ) : IsClosed {v : ℂ | Complex.normSq (v - c) ≤ 9 / 16} :=
  isClosed_le (Complex.continuous_normSq.comp (continuous_id.sub continuous_const)) continuous_const

lemma lw_P (w : ℕ → Bool) (n : ℕ) : PP (leftWalk w n) := by
  induction n with
  | zero => exact ⟨by simp [leftWalk], by simp [leftWalk], by simp [leftWalk]⟩
  | succ n ih => exact step_P _ _ ih

lemma lw_contr (w : ℕ → Bool) (n : ℕ) : 1 - Complex.normSq (leftWalk w n) ≤ (3 / 4 : ℝ) ^ n := by
  induction n with
  | zero => simp [leftWalk]
  | succ n ih =>
    have h := step_contr (w n) _ (lw_P w n)
    show 1 - Complex.normSq (step (w n) (leftWalk w n)) ≤ _
    rw [pow_succ]
    nlinarith

lemma rw_P (w : ℕ → Bool) (n : ℕ) : ∀ z, PP z → PP (rightWalk w n z) := by
  induction n with
  | zero => intro z hz; exact hz
  | succ n ih => intro z hz; exact ih _ (step_P _ _ hz)

lemma rw_contr (w : ℕ → Bool) (n : ℕ) : ∀ z, PP z →
    1 - Complex.normSq (rightWalk w n z) ≤ (3 / 4 : ℝ) ^ n * (1 - Complex.normSq z) := by
  induction n with
  | zero => intro z hz; simp [rightWalk]
  | succ n ih =>
    intro z hz
    have h1 := ih _ (step_P (w n) z hz)
    have h2 := step_contr (w n) z hz
    show 1 - Complex.normSq (rightWalk w n (step (w n) z)) ≤ _
    have hp : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ n := by positivity
    calc 1 - Complex.normSq (rightWalk w n (step (w n) z))
        ≤ (3 / 4 : ℝ) ^ n * (1 - Complex.normSq (step (w n) z)) := h1
      _ ≤ (3 / 4 : ℝ) ^ n * (3 / 4 * (1 - Complex.normSq z)) := mul_le_mul_of_nonneg_left h2 hp
      _ = (3 / 4 : ℝ) ^ (n + 1) * (1 - Complex.normSq z) := by rw [pow_succ]; ring

lemma rw_Q (w : ℕ → Bool) (n : ℕ) : ∀ z u, Complex.normSq z < 1 → Complex.normSq u < 1 →
    QQ (rightWalk w n z) (rightWalk w n u) = QQ z u := by
  induction n with
  | zero => intro z u _ _; rfl
  | succ n ih =>
    intro z u hz hu
    show QQ (rightWalk w n (step (w n) z)) (rightWalk w n (step (w n) u)) = _
    rw [ih _ _ (step_lt _ _ hz) (step_lt _ _ hu), Q_step _ _ _ hz hu]

lemma P0 : PP 0 := ⟨by simp, by simp, by simp⟩

lemma nsq_step0 (b : Bool) : Complex.normSq (step b 0) = 1 / 4 := by
  cases b <;> simp [step, translation, Complex.normSq_apply] <;> norm_num

lemma evconst_null (μ : Measure (ℕ → Bool)) (hF : Fair μ) (N : ℕ) (c : Bool) :
    μ {w : ℕ → Bool | ∀ n, N ≤ n → w n = c} = 0 := by
  refine le_antisymm ?_ bot_le
  have hb : ∀ k : ℕ, μ {w : ℕ → Bool | ∀ n, N ≤ n → w n = c} ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    calc μ {w : ℕ → Bool | ∀ n, N ≤ n → w n = c}
        ≤ μ (⋃ p : Fin N → Bool, {w : ℕ → Bool | ∀ i : Fin (N + k),
            w i.val = (fun i : Fin (N + k) => if h : i.val < N then p ⟨i.val, h⟩ else c) i}) := by
          apply measure_mono
          intro w hw
          simp only [Set.mem_setOf_eq] at hw
          simp only [Set.mem_iUnion, Set.mem_setOf_eq]
          refine ⟨fun i => w i.val, fun i => ?_⟩
          by_cases h : i.val < N
          · simp [h]
          · simp only [h, dite_false]
            exact hw _ (by omega)
      _ ≤ ∑ p : Fin N → Bool, μ {w : ℕ → Bool | ∀ i : Fin (N + k),
            w i.val = (fun i : Fin (N + k) => if h : i.val < N then p ⟨i.val, h⟩ else c) i} :=
          measure_iUnion_fintype_le μ _
      _ = ∑ _p : Fin N → Bool, ((2 : ℝ≥0∞) ^ (N + k))⁻¹ := by
          apply Finset.sum_congr rfl
          intro p _
          exact hF (N + k) _
      _ = (2⁻¹ : ℝ≥0∞) ^ k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
            nsmul_eq_mul, pow_add, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← mul_assoc]
          push_cast
          rw [ENNReal.mul_inv_cancel (by simp) (by simp), one_mul, ENNReal.inv_pow]
  exact ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) hb

end OMA.P_mo_387430

open OMA.P_mo_387430 in
theorem OMA.solution : type_of% @OMA.S_mo_387430.main := by
  have toN : ∀ z : ℂ, ‖z‖ < 1 → Complex.normSq z < 1 := by
    intro z hz; rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have ofN : ∀ z : ℂ, Complex.normSq z < 1 → ‖z‖ < 1 := by
    intro z hz; rw [Complex.normSq_eq_norm_sq] at hz; nlinarith [norm_nonneg z]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b z w hz hw
    have hz' := toN z hz
    have hw' := toN w hw
    refine ⟨ofN _ (step_lt b z hz'), ofN _ (step_lt b w hw'), ?_⟩
    rw [dist_Q _ _ (step_lt b z hz') (step_lt b w hw'), dist_Q _ _ hz' hw', Q_step b z w hz' hw']
  · intro w n
    rw [Complex.sq_norm]
    exact lw_contr w n
  · intro w
    have hd : ∀ z : ℂ, distance 0 z = Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := by
      intro z; simp [distance]
    simp only [hd]
    apply Real.tendsto_log_atTop.comp
    apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4 / 3))
    intro n
    have h1 := lw_contr w n
    have h3 := (lw_P w n).2.2
    rw [Complex.normSq_eq_norm_sq] at h1 h3
    have hr0 := norm_nonneg (leftWalk w n)
    have hr1 : ‖leftWalk w n‖ < 1 := by nlinarith
    rw [le_div_iff₀ (by linarith)]
    have h4 : 1 - ‖leftWalk w n‖ ≤ (3 / 4 : ℝ) ^ n := by nlinarith
    have h5 : (4 / 3 : ℝ) ^ n * (3 / 4 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ (4 / 3 : ℝ) ^ n)
    nlinarith
  · intro μ _ hF
    rw [ae_iff]
    apply measure_mono_null (t := ⋃ N : ℕ, ⋃ c : Bool, {w : ℕ → Bool | ∀ n, N ≤ n → w n = c})
    · intro w hw
      simp only [not_not, Set.mem_setOf_eq] at hw
      obtain ⟨a, ha⟩ := hw
      by_contra hcon
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists] at hcon
      have hfreq : ∀ c : Bool, ∀ N, ∃ n, N ≤ n ∧ w n = c := by
        intro c N
        by_contra h
        push_neg at h
        apply hcon N (!c)
        intro n hn
        have := h n hn
        cases c <;> simp_all
      have hmem : ∀ c : Bool, Complex.normSq (a - (if c then c2 else c1)) ≤ 9 / 16 := by
        intro c
        have := (D_closed (if c then c2 else c1)).mem_of_frequently_of_tendsto
          (f := leftWalk w) (b := atTop) ?_ ha
        · exact this
        rw [frequently_atTop]
        intro N
        obtain ⟨n, hn, hwn⟩ := hfreq c N
        refine ⟨n + 1, by omega, ?_⟩
        show Complex.normSq (step (w n) (leftWalk w n) - _) ≤ _
        rw [← hwn]
        exact step_D (w n) _ (lw_P w n)
      exact D_disj a (by simpa using hmem false) (by simpa using hmem true)
    · exact measure_iUnion_null fun N => measure_iUnion_null fun c => evconst_null μ hF N c
  · intro w
    set x : ℕ → ℂ := fun n => rightWalk w n 0 with hx
    have hxP : ∀ n, PP (x n) := fun n => rw_P w n 0 P0
    have hxc : ∀ n, 1 - Complex.normSq (x n) ≤ (3 / 4 : ℝ) ^ n := by
      intro n
      have := rw_contr w n 0 P0
      simpa using this
    have hstep : ∀ n, x (n + 1) = rightWalk w n (step (w n) 0) := fun n => rfl
    have hdiff : ∀ n, Complex.normSq (x n - x (n + 1)) ≤ (3 / 4 : ℝ) ^ n := by
      intro n
      have hq := rw_Q w n 0 (step (w n) 0) (by simp) (step_lt _ _ (by simp))
      rw [← hstep] at hq
      have hq0 : QQ 0 (step (w n) 0) = 1 / 3 := by
        unfold QQ
        rw [zero_sub, Complex.normSq_neg, nsq_step0, map_zero]
        norm_num
      rw [hq0] at hq
      unfold QQ at hq
      have ha := (hxP n).2.2
      have hb := (hxP (n + 1)).2.2
      have hpos : 0 < (1 - Complex.normSq (x n)) * (1 - Complex.normSq (x (n + 1))) := by
        apply mul_pos <;> linarith
      rw [div_eq_iff hpos.ne'] at hq
      rw [hq]
      have h1 := hxc n
      have hb0 := Complex.normSq_nonneg (x (n + 1))
      have hp : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ n := by positivity
      have h2 : (1 - Complex.normSq (x n)) * (1 - Complex.normSq (x (n + 1))) ≤ (3 / 4 : ℝ) ^ n * 1 := by
        apply mul_le_mul h1 (by linarith) (by linarith) hp
      nlinarith
    have hcs : CauchySeq x := by
      apply cauchySeq_of_le_geometric (7 / 8 : ℝ) 1 (by norm_num)
      intro n
      rw [Complex.dist_eq, one_mul]
      have h1 : ‖x n - x (n + 1)‖ ^ 2 ≤ ((7 / 8 : ℝ) ^ n) ^ 2 := by
        rw [Complex.sq_norm, ← pow_mul, mul_comm, pow_mul]
        calc Complex.normSq (x n - x (n + 1)) ≤ (3 / 4 : ℝ) ^ n := hdiff n
          _ ≤ ((7 / 8 : ℝ) ^ 2) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcs
    refine ⟨a, ?_, ha⟩
    have hlim1 : Tendsto (fun n => Complex.normSq (x n)) atTop (𝓝 (Complex.normSq a)) :=
      (Complex.continuous_normSq.tendsto a).comp ha
    have hlim2 : Tendsto (fun n => Complex.normSq (x n)) atTop (𝓝 1) := by
      have hg : Tendsto (fun n : ℕ => 1 - (3 / 4 : ℝ) ^ n) atTop (𝓝 1) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
          (by norm_num : (3 / 4 : ℝ) < 1)).const_sub (1 : ℝ)
        simpa using this
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le hg tendsto_const_nhds
      · intro n; have := hxc n; simp only; linarith
      · intro n; exact (hxP n).2.2.le
    have := tendsto_nhds_unique hlim1 hlim2
    rw [Complex.norm_def, this, Real.sqrt_one]
