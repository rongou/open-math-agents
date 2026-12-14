import OMAStatements.S_oeis_a260884

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a260884.Proof

open PowerSeries BigOperators Finset

private noncomputable def q30 (N : ℕ) : ℚ :=
  (N.factorial : ℚ) *
    ∑ j ∈ range (N + 1), (coeff N (g ^ j)) / (j.factorial : ℚ)

private noncomputable def q29 (f : PowerSeries ℚ) : PowerSeries ℚ :=
  mk fun k => ((k + 1 : ℕ) : ℚ) * coeff (k + 1) f

private lemma q12 (f : PowerSeries ℚ) (k : ℕ) :
    coeff k (q29 f) = ((k + 1 : ℕ) : ℚ) * coeff (k + 1) f := by
  simp [q29]

private lemma q13 (f h : PowerSeries ℚ) (k : ℕ) :
    coeff k (f * h) =
      ∑ i ∈ range (k + 1), coeff i f * coeff (k - i) h := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j h) k

private lemma q15 (f h : PowerSeries ℚ) :
    q29 (f * h) = q29 f * h + f * q29 h := by
  ext k
  simp only [q12, map_add, q13]
  have h1 :
      ∑ i ∈ range (k + 2),
          coeff i f * coeff (k + 1 - i) h * ((k + 1 : ℕ) : ℚ) =
        ∑ i ∈ range (k + 2),
          (((i : ℕ) : ℚ) * coeff i f * coeff (k + 1 - i) h +
            coeff i f * (((k + 1 - i : ℕ) : ℚ) * coeff (k + 1 - i) h)) := by
    refine sum_congr rfl fun i hi => ?_
    have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hcast : ((k + 1 : ℕ) : ℚ) = (i : ℚ) + ((k + 1 - i : ℕ) : ℚ) := by
      exact_mod_cast (Nat.add_sub_of_le hik).symm
    rw [hcast]
    ring
  calc
    ((k + 1 : ℕ) : ℚ) * ∑ i ∈ range (k + 2),
        coeff i f * coeff (k + 1 - i) h
      = ∑ i ∈ range (k + 2),
          coeff i f * coeff (k + 1 - i) h * ((k + 1 : ℕ) : ℚ) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => by ring
    _ = (∑ i ∈ range (k + 2),
          ((i : ℕ) : ℚ) * coeff i f * coeff (k + 1 - i) h) +
        (∑ i ∈ range (k + 2),
          coeff i f * (((k + 1 - i : ℕ) : ℚ) * coeff (k + 1 - i) h)) := by
        rw [h1, sum_add_distrib]
    _ = (∑ i ∈ range (k + 1),
          ((i + 1 : ℕ) : ℚ) * coeff (i + 1) f * coeff (k - i) h) +
        (∑ i ∈ range (k + 1),
          coeff i f * (((k - i + 1 : ℕ) : ℚ) * coeff (k - i + 1) h)) := by
        congr 1
        · rw [sum_range_succ']
          simp
        · rw [sum_range_succ]
          simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
          refine sum_congr rfl fun i hi => ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
          have hsub : k + 1 - i = k - i + 1 := by omega
          rw [hsub]

private lemma q16 (f : PowerSeries ℚ) :
    ∀ j : ℕ, q29 (f ^ (j + 1)) = ((j + 1 : ℕ) : ℚ) • (q29 f * f ^ j)
  | 0 => by simp [pow_one]
  | j + 1 => by
      rw [pow_succ, q15, q16 f j, smul_mul_assoc, mul_assoc, ← pow_succ,
        mul_comm (f ^ (j + 1)) (q29 f)]
      ext k
      simp only [map_add, map_smul, smul_eq_mul]
      push_cast
      ring

private lemma q35 : coeff 0 g = 0 := by
  simp [g]

private lemma q1 :
    ∀ j k : ℕ, k < j → coeff k (g ^ j) = 0
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | j + 1, k, hk => by
      rw [pow_succ, q13]
      refine sum_eq_zero fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
      by_cases h2 : k - i = 0
      · rw [h2, q35, mul_zero]
      · have h1 : i < j := by omega
        rw [q1 j i h1, zero_mul]

private noncomputable def q27 : PowerSeries ℚ :=
  mk fun N =>
    ∑ j ∈ range (N + 1), (coeff N (g ^ j)) / (j.factorial : ℚ)

private lemma q11 (N M : ℕ) (hNM : N ≤ M) :
    coeff N q27 =
      ∑ j ∈ range (M + 1), (coeff N (g ^ j)) / (j.factorial : ℚ) := by
  simp only [q27, coeff_mk]
  refine sum_subset (range_mono (by omega)) fun j hj hnot => ?_
  have hlt : N < j := by
    simp only [mem_range] at hj hnot
    omega
  rw [q1 j N hlt, zero_div]

private lemma q14 : q29 q27 = q29 g * q27 := by
  ext N
  rw [q12, q11 (N + 1) (N + 1) le_rfl]
  rw [sum_range_succ', pow_zero, coeff_one]
  simp only [Nat.succ_ne_zero, ↓reduceIte, zero_div, add_zero]
  rw [mul_sum]
  have hstep :
      ∑ j ∈ range (N + 1),
          ((N + 1 : ℕ) : ℚ) * (coeff (N + 1) (g ^ (j + 1)) / ((j + 1).factorial : ℚ)) =
        ∑ j ∈ range (N + 1),
          coeff N (q29 g * g ^ j) / (j.factorial : ℚ) := by
    refine sum_congr rfl fun j _ => ?_
    have h1 := congr_arg (coeff N) (q16 g j)
    rw [q12, map_smul, smul_eq_mul] at h1
    rw [← mul_div_assoc, h1, Nat.factorial_succ]
    push_cast
    have hj : ((j : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hj]
  rw [hstep]
  simp only [q13, sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hiN : i ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hsub : N - i ≤ N := by omega
  rw [q11 (N - i) N hsub, mul_sum]
  refine sum_congr rfl fun j _ => by ring

private lemma q18 (N : ℕ) :
    q30 (N + 1) =
      ∑ k ∈ range (N + 1),
        (if Odd k then -((N.choose k : ℚ) * q30 (N - k)) else 0) := by
  have h := congr_arg (fun x => (N.factorial : ℚ) * coeff N x) q14
  have hlhs : (N.factorial : ℚ) * coeff N (q29 q27) = q30 (N + 1) := by
    rw [q12]
    simp only [q30, q27, coeff_mk, Nat.factorial_succ]
    push_cast
    ring
  rw [hlhs] at h
  rw [h, q13, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [q12]
  simp only [g, coeff_mk]
  by_cases hodd : Odd k
  · have heven : Even (k + 1) := by
      rcases hodd with ⟨m, rfl⟩
      exact ⟨m + 1, by omega⟩
    rw [if_pos ⟨heven, Nat.succ_ne_zero k⟩, if_pos hodd]
    have hfac : (N.choose k : ℚ) * (k.factorial : ℚ) * ((N - k).factorial : ℚ) = (N.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkN
    have hkfac : ((k + 1).factorial : ℚ) = ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hk1ne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hkfne : (k.factorial : ℚ) ≠ 0 := by positivity
    have hnkne : ((N - k).factorial : ℚ) ≠ 0 := by positivity
    simp only [q30, q27, coeff_mk]
    rw [hkfac, ← hfac]
    field_simp [hk1ne, hkfne, hnkne]
  · have hneven : ¬ Even (k + 1) := by
      intro hev
      apply hodd
      rcases hev with ⟨m, hm⟩
      cases m with
      | zero => omega
      | succ m => exact ⟨m, by omega⟩
    rw [if_neg (fun h => hneven h.1), if_neg hodd]
    ring

private lemma q17 : ∀ N : ℕ, ∃ z : ℤ, q30 N = (z : ℚ) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    cases N with
    | zero =>
      refine ⟨1, ?_⟩
      simp [q30]
    | succ N =>
      rw [q18]
      have hterm : ∀ k ∈ range (N + 1),
          ∃ z : ℤ, (if Odd k then -((N.choose k : ℚ) * q30 (N - k)) else 0) = (z : ℚ) := by
        intro k hk
        have hkN : N - k < N + 1 := by omega
        rcases ih (N - k) hkN with ⟨z, hz⟩
        by_cases hodd : Odd k
        · refine ⟨-((N.choose k : ℤ) * z), ?_⟩
          rw [if_pos hodd, hz]
          push_cast
          ring
        · refine ⟨0, ?_⟩
          rw [if_neg hodd]
          simp
      choose f hf using hterm
      refine ⟨∑ k ∈ attach (range (N + 1)), f k.1 k.2, ?_⟩
      rw [Int.cast_sum]
      rw [← sum_attach (range (N + 1))]
      refine sum_congr rfl fun k _ => hf k.1 k.2

private lemma q20 (n : ℕ) : ((a n : ℤ) : ℝ) = (q30 (2 * n) : ℝ) := by
  rcases q17 (2 * n) with ⟨z, hz⟩
  have ha : a n = z := by
    change (q30 (2 * n)).num = z
    rw [hz, Rat.num_intCast]
  rw [ha, hz]
  norm_cast

-- Step 2: Exponential power series and cosh expansion

private noncomputable def q28 (c : ℚ) : PowerSeries ℚ :=
  mk fun k => c ^ k / (k.factorial : ℚ)

private lemma expQ_zero : q28 0 = 1 := by
  ext k
  cases k with
  | zero => simp [q28]
  | succ k => simp [q28, coeff_one]

private lemma expQ_mul (x y : ℚ) : q28 x * q28 y = q28 (x + y) := by
  ext k
  simp only [q13, q28, coeff_mk]
  rw [add_pow]
  have hkfac : (k.factorial : ℚ) ≠ 0 := by positivity
  rw [sum_div]
  refine sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hchoose : (k.choose m : ℚ) * (m.factorial : ℚ) * ((k - m).factorial : ℚ) = (k.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmk
  have hmne : (m.factorial : ℚ) ≠ 0 := by positivity
  have hkmne : ((k - m).factorial : ℚ) ≠ 0 := by positivity
  have hchoosene : (k.choose m : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmk).ne'
  rw [← hchoose]
  field_simp [hmne, hkmne, hchoosene]

private lemma expQ_pow (c : ℚ) : ∀ r : ℕ, q28 c ^ r = q28 ((r : ℚ) * c)
  | 0 => by simp [expQ_zero]
  | r + 1 => by
      rw [pow_succ, expQ_pow c r, expQ_mul]
      congr 1
      push_cast
      ring

private noncomputable def q26 : PowerSeries ℚ :=
  (1 / 2 : ℚ) • (q28 1 + q28 (-1))

private lemma g_eq_one_sub_cSeries : g = 1 - q26 := by
  ext k
  simp only [g, q26, map_sub, map_smul, map_add, smul_eq_mul, q28,
    coeff_mk, coeff_one, one_pow]
  by_cases hk0 : k = 0
  · subst hk0
    simp
    norm_num
  · by_cases hev : Even k
    · rw [if_pos ⟨hev, hk0⟩, if_neg hk0, hev.neg_one_pow]
      ring
    · have hodd : Odd k := Nat.not_even_iff_odd.mp hev
      rw [if_neg (fun h => hev h.1), if_neg hk0, hodd.neg_one_pow]
      ring

private noncomputable def q31 (r N : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ r *
    ∑ m ∈ range (r + 1),
      (r.choose m : ℝ) * (2 * (m : ℝ) - (r : ℝ)) ^ N

private lemma q2 (r N : ℕ) :
    ((N.factorial : ℚ) * coeff N (q26 ^ r) : ℝ) = q31 r N := by
  have hc : q26 ^ r =
      ((1 / 2 : ℚ) ^ r) • ∑ m ∈ range (r + 1),
        (r.choose m : ℚ) • q28 (2 * (m : ℚ) - (r : ℚ)) := by
    rw [q26, smul_pow, add_pow]
    congr 1
    refine sum_congr rfl fun m hm => ?_
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [expQ_pow, expQ_pow, expQ_mul]
    have hcast : (m : ℚ) * 1 + ((r - m : ℕ) : ℚ) * (-1) = 2 * (m : ℚ) - (r : ℚ) := by
      have hsub : ((r - m : ℕ) : ℚ) = (r : ℚ) - (m : ℚ) := Nat.cast_sub hmr
      rw [hsub]
      ring
    rw [hcast, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ]
  rw [hc, map_smul, map_sum, smul_eq_mul]
  have hQ :
      (N.factorial : ℚ) * ((1 / 2 : ℚ) ^ r *
        ∑ m ∈ range (r + 1),
          coeff N ((r.choose m : ℚ) • q28 (2 * (m : ℚ) - (r : ℚ)))) =
      (1 / 2 : ℚ) ^ r * ∑ m ∈ range (r + 1),
        (r.choose m : ℚ) * (2 * (m : ℚ) - (r : ℚ)) ^ N := by
    rw [← mul_assoc, mul_comm (N.factorial : ℚ), mul_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun m _ => ?_
    simp only [map_smul, smul_eq_mul, q28, coeff_mk]
    have hN : (N.factorial : ℚ) ≠ 0 := by positivity
    field_simp [hN]
  rw [← Rat.cast_mul, hQ]
  simp only [q31, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_sum, Rat.cast_natCast, Rat.cast_sub]

private lemma q3 (j N : ℕ) :
    ((N.factorial : ℝ) * ((coeff N (g ^ j) : ℚ) : ℝ)) =
      ∑ r ∈ range (j + 1), (-1 : ℝ) ^ r * (j.choose r : ℝ) * q31 r N := by
  have hg : g ^ j = ∑ r ∈ range (j + 1),
      ((-1 : ℚ) ^ r * (j.choose r : ℚ)) • q26 ^ r := by
    rw [g_eq_one_sub_cSeries, sub_eq_add_neg, add_comm, add_pow]
    refine sum_congr rfl fun r _ => ?_
    rw [one_pow, mul_one, ← neg_one_smul ℚ q26, smul_pow, ← nsmul_eq_mul',
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_comm]
  rw [hg, map_sum]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [map_smul, smul_eq_mul]
  push_cast
  have hcr := q2 r N
  push_cast at hcr
  calc
    (N.factorial : ℝ) * ((-1 : ℝ) ^ r * (j.choose r : ℝ) * ((coeff N (q26 ^ r) : ℚ) : ℝ))
      = (-1 : ℝ) ^ r * (j.choose r : ℝ) * ((N.factorial : ℝ) * ((coeff N (q26 ^ r) : ℚ) : ℝ)) := by
        ring
    _ = (-1 : ℝ) ^ r * (j.choose r : ℝ) * q31 r N := by rw [hcr]

-- Step 3: Summability and Dobinski rearrangement

private lemma q32 (r N : ℕ) : |q31 r N| ≤ (r : ℝ) ^ N := by
  unfold q31
  rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  have hsum :
      |∑ m ∈ range (r + 1), (r.choose m : ℝ) * (2 * (m : ℝ) - (r : ℝ)) ^ N| ≤
        ∑ m ∈ range (r + 1), (r.choose m : ℝ) * (r : ℝ) ^ N := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine sum_le_sum fun m hm => ?_
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ N
    rw [abs_le]
    have hmle : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast hmr
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith
  calc
    (1 / 2 : ℝ) ^ r * |∑ m ∈ range (r + 1), (r.choose m : ℝ) * (2 * (m : ℝ) - (r : ℝ)) ^ N|
      ≤ (1 / 2 : ℝ) ^ r * ∑ m ∈ range (r + 1), (r.choose m : ℝ) * (r : ℝ) ^ N := by
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 / 2 : ℝ) ^ r * ((∑ m ∈ range (r + 1), (r.choose m : ℝ)) * (r : ℝ) ^ N) := by
        rw [sum_mul]
    _ = (1 / 2 : ℝ) ^ r * ((2 : ℝ) ^ r * (r : ℝ) ^ N) := by
        have hbin : ∑ m ∈ range (r + 1), (r.choose m : ℝ) = (2 : ℝ) ^ r := by
          exact_mod_cast Nat.sum_range_choose r
        rw [hbin]
    _ = (r : ℝ) ^ N := by
        rw [← mul_assoc, ← mul_pow]
        norm_num

private lemma q4 (N : ℕ) :
    Summable (fun r : ℕ => (r : ℝ) ^ N / (r.factorial : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_)
    (Real.summable_pow_div_factorial ((2 : ℝ) ^ N))
  gcongr
  rw [← pow_mul, mul_comm N r, pow_mul]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ N
  exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := r))

private lemma q33 :
    Summable (fun s : ℕ => (1 : ℝ) / (s.factorial : ℝ)) := by
  simpa using Real.summable_pow_div_factorial (1 : ℝ)

private lemma q34 :
    (∑' s : ℕ, (1 : ℝ) / (s.factorial : ℝ)) = Real.exp 1 := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simp

private def q25 : (Σ j : ℕ, Fin (j + 1)) ≃ ℕ × ℕ where
  toFun x := (x.1 - x.2.1, x.2.1)
  invFun p := ⟨p.1 + p.2, ⟨p.2, by omega⟩⟩
  left_inv x := by
    rcases x with ⟨j, ⟨r, hr⟩⟩
    dsimp
    have h : j - r + r = j := by omega
    refine Sigma.ext h ?_
    exact (Fin.heq_ext_iff (by simp [h])).mpr rfl
  right_inv p := by
    rcases p with ⟨s, r⟩
    ext <;> simp

private lemma q19 (n : ℕ) :
    (q30 (2 * n) : ℝ) =
      Real.exp 1 * ∑' r : ℕ, ((-1 : ℝ) ^ r / (r.factorial : ℝ)) * q31 r (2 * n) := by
  let f : ℕ → ℝ := fun s => (1 : ℝ) / (s.factorial : ℝ)
  let h : ℕ → ℝ := fun r => ((-1 : ℝ) ^ r / (r.factorial : ℝ)) * q31 r (2 * n)
  have hf_norm : Summable (fun s => ‖f s‖) := by
    simpa [f, Real.norm_eq_abs, abs_of_nonneg (by positivity : ∀ s : ℕ, (0 : ℝ) ≤ 1 / s.factorial)]
      using q33
  have hh_norm : Summable (fun r => ‖h r‖) := by
    refine Summable.of_nonneg_of_le (fun r => norm_nonneg _) (fun r => ?_)
      (q4 (2 * n))
    simp only [h, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r.factorial)]
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (q32 r (2 * n)) (Nat.cast_nonneg _)
  have hprod_norm : Summable (fun p : ℕ × ℕ => ‖f p.1 * h p.2‖) := by
    simpa [norm_mul] using hf_norm.mul_of_nonneg hh_norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hprod : Summable (fun p : ℕ × ℕ => f p.1 * h p.2) := hprod_norm.of_norm
  have hmul : Real.exp 1 * (∑' r : ℕ, h r) = ∑' p : ℕ × ℕ, f p.1 * h p.2 := by
    rw [← q34]
    exact tsum_mul_tsum_of_summable_norm hf_norm hh_norm
  rw [hmul]
  rw [← q25.tsum_eq (fun p : ℕ × ℕ => f p.1 * h p.2)]
  have hsigma : Summable (fun x : Σ j : ℕ, Fin (j + 1) => f (q25 x).1 * h (q25 x).2) :=
    (q25.summable_iff).mpr hprod
  rw [hsigma.tsum_sigma' (fun _ => Summable.of_finite)]
  have hinner : ∀ j : ℕ,
      (∑' r : Fin (j + 1), f (j - r.1) * h r.1) =
        ((2 * n).factorial : ℝ) * ((coeff (2 * n) (g ^ j) : ℚ) : ℝ) / (j.factorial : ℝ) := by
    intro j
    rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun r => f (j - r) * h r)]
    rw [q3 j (2 * n), sum_div]
    refine sum_congr rfl fun r hr => ?_
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hchoose : (j.choose r : ℝ) * (r.factorial : ℝ) * ((j - r).factorial : ℝ) = (j.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrj
    have hrne : (r.factorial : ℝ) ≠ 0 := by positivity
    have hjrne : ((j - r).factorial : ℝ) ≠ 0 := by positivity
    have hjne : (j.factorial : ℝ) ≠ 0 := by positivity
    have hchoosene : (j.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hrj).ne'
    simp only [f, h]
    rw [← hchoose]
    field_simp [hrne, hjrne, hjne, hchoosene]
  have heq : (∑' j : ℕ, ∑' r : Fin (j + 1), f (q25 ⟨j, r⟩).1 * h (q25 ⟨j, r⟩).2) =
      ∑' j : ℕ, ((2 * n).factorial : ℝ) * ((coeff (2 * n) (g ^ j) : ℚ) : ℝ) / (j.factorial : ℝ) := by
    refine tsum_congr fun j => ?_
    simpa [q25] using hinner j
  rw [heq]
  rw [tsum_eq_sum (s := range (2 * n + 1))]
  · simp only [q30, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum, Rat.cast_div]
    rw [mul_sum]
    refine sum_congr rfl fun j _ => by ring
  · intro j hj
    have hlt : 2 * n < j := by
      simp only [mem_range] at hj
      omega
    rw [q1 j (2 * n) hlt]
    simp

-- Step 4: Reindex (r, m) into ℕ × ℕ and split into diagonal + upper + lower

private def q24 : (ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ)) ≃ ℕ × ℕ where
  toFun
    | Sum.inl m => (m, m)
    | Sum.inr (Sum.inl p) => (p.2, p.2 + p.1 + 1)
    | Sum.inr (Sum.inr p) => (p.2 + p.1 + 1, p.2)
  invFun p :=
    if p.1 = p.2 then Sum.inl p.1
    else if p.1 < p.2 then Sum.inr (Sum.inl (p.2 - p.1 - 1, p.1))
    else Sum.inr (Sum.inr (p.1 - p.2 - 1, p.2))
  left_inv x := by
    rcases x with m | (⟨k, m⟩ | ⟨k, m⟩)
    · simp
    · have h1 : m ≠ m + k + 1 := by omega
      have h2 : m < m + k + 1 := by omega
      have h3 : m + k + 1 - m - 1 = k := by omega
      simp [h1, h2, h3]
    · have h1 : m + k + 1 ≠ m := by omega
      have h2 : ¬ (m + k + 1 < m) := by omega
      have h3 : m + k + 1 - m - 1 = k := by omega
      simp [h1, h2, h3]
  right_inv p := by
    rcases p with ⟨a, b⟩
    by_cases h1 : a = b
    · subst h1; simp
    · by_cases h2 : a < b
      · simp [h1, h2]
        omega
      · simp [h1, h2]
        omega

private lemma q36 {α β : Type*} (f : α ⊕ β → ℝ)
    (h1 : Summable (fun a => f (Sum.inl a))) (h2 : Summable (fun b => f (Sum.inr b))) :
    (∑' x : α ⊕ β, f x) = (∑' a : α, f (Sum.inl a)) + (∑' b : β, f (Sum.inr b)) := by
  let f1 : α ⊕ β → ℝ := Sum.elim (fun a => f (Sum.inl a)) (fun _ => 0)
  let f2 : α ⊕ β → ℝ := Sum.elim (fun _ => 0) (fun b => f (Sum.inr b))
  have hf1 : HasSum f1 (∑' a : α, f (Sum.inl a)) := by
    rw [← Function.Injective.hasSum_iff Sum.inl_injective]
    · exact h1.hasSum
    · rintro (a | b) h
      · exact absurd ⟨a, rfl⟩ h
      · rfl
  have hf2 : HasSum f2 (∑' b : β, f (Sum.inr b)) := by
    rw [← Function.Injective.hasSum_iff Sum.inr_injective]
    · exact h2.hasSum
    · rintro (a | b) h
      · rfl
      · exact absurd ⟨b, rfl⟩ h
  have hadd : HasSum f ((∑' a : α, f (Sum.inl a)) + (∑' b : β, f (Sum.inr b))) := by
    have hsum := hf1.add hf2
    have heq : (fun x => f1 x + f2 x) = f := by
      funext x
      cases x <;> simp [f1, f2]
    rwa [heq] at hsum
  exact hadd.tsum_eq

private noncomputable def q23 (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  ((-1 : ℝ) / 2) ^ (p.1 + p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) *
    ((p.2 : ℝ) - (p.1 : ℝ)) ^ (2 * n)

private lemma q21 (n : ℕ) : Summable (q23 n) := by
  have hG_norm : Summable (fun p : ℕ × ℕ => ‖q23 n p‖) := by
    let u : ℕ → ℝ := fun a => ((2 : ℝ) ^ (2 * n)) ^ a / (a.factorial : ℝ)
    have hu : Summable u := Real.summable_pow_div_factorial ((2 : ℝ) ^ (2 * n))
    have hu_prod : Summable (fun p : ℕ × ℕ => u p.1 * u p.2) :=
      hu.mul_of_nonneg hu (fun _ => by positivity) (fun _ => by positivity)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hu_prod
    simp only [q23, u, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p.1.factorial : ℝ) * (p.2.factorial : ℝ))]
    have hhalf : (|(-1 : ℝ)| / |(2 : ℝ)|) ^ (p.1 + p.2) ≤ 1 := by
      have : |(-1 : ℝ)| / |(2 : ℝ)| = 1 / 2 := by norm_num
      rw [this]
      exact pow_le_one₀ (by positivity) (by norm_num)
    have hdiff : |(p.2 : ℝ) - (p.1 : ℝ)| ≤ (2 : ℝ) ^ (p.1 + p.2) := by
      have h1 : |(p.2 : ℝ) - (p.1 : ℝ)| ≤ (p.1 : ℝ) + (p.2 : ℝ) := by
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
      have h2 : (p.1 : ℝ) + (p.2 : ℝ) ≤ (2 : ℝ) ^ (p.1 + p.2) := by
        exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := p.1 + p.2))
      exact le_trans h1 h2
    have hpow : |(p.2 : ℝ) - (p.1 : ℝ)| ^ (2 * n) ≤
        ((2 : ℝ) ^ (2 * n)) ^ p.1 * ((2 : ℝ) ^ (2 * n)) ^ p.2 := by
      calc
        |(p.2 : ℝ) - (p.1 : ℝ)| ^ (2 * n)
          ≤ ((2 : ℝ) ^ (p.1 + p.2)) ^ (2 * n) := pow_le_pow_left₀ (abs_nonneg _) hdiff (2 * n)
        _ = ((2 : ℝ) ^ (2 * n)) ^ (p.1 + p.2) := by rw [← pow_mul, mul_comm, pow_mul]
        _ = ((2 : ℝ) ^ (2 * n)) ^ p.1 * ((2 : ℝ) ^ (2 * n)) ^ p.2 := by rw [pow_add]
    calc
      (|(-1 : ℝ)| / |(2 : ℝ)|) ^ (p.1 + p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) *
          |(p.2 : ℝ) - (p.1 : ℝ)| ^ (2 * n)
        ≤ 1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) *
            (((2 : ℝ) ^ (2 * n)) ^ p.1 * ((2 : ℝ) ^ (2 * n)) ^ p.2) := by
          refine mul_le_mul ?_ hpow (pow_nonneg (abs_nonneg _) _) (by positivity)
          exact div_le_div_of_nonneg_right hhalf (by positivity)
      _ = ((2 : ℝ) ^ (2 * n)) ^ p.1 / (p.1.factorial : ℝ) *
            (((2 : ℝ) ^ (2 * n)) ^ p.2 / (p.2.factorial : ℝ)) := by ring
  exact hG_norm.of_norm

private lemma q5 (n : ℕ) :
    (∑' r : ℕ, ((-1 : ℝ) ^ r / (r.factorial : ℝ)) * q31 r (2 * n)) =
      ∑' p : ℕ × ℕ, q23 n p := by
  have hG : Summable (q23 n) := q21 n
  rw [← q25.tsum_eq (q23 n)]
  have hsigma : Summable (fun x : Σ r : ℕ, Fin (r + 1) => q23 n (q25 x)) :=
    (q25.summable_iff).mpr hG
  rw [hsigma.tsum_sigma' (fun _ => Summable.of_finite)]
  refine tsum_congr fun r => ?_
  rw [tsum_fintype]
  dsimp only [q25, Equiv.coe_fn_mk]
  rw [Fin.sum_univ_eq_sum_range (fun m => q23 n (r - m, m))]
  simp only [q31]
  rw [← mul_assoc, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hmr : m ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hadd : r - m + m = r := Nat.sub_add_cancel hmr
  have hchoose : (r.choose m : ℝ) * (m.factorial : ℝ) * ((r - m).factorial : ℝ) = (r.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmr
  have hsub : (m : ℝ) - ((r - m : ℕ) : ℝ) = 2 * (m : ℝ) - (r : ℝ) := by
    rw [Nat.cast_sub hmr]
    ring
  have hmne : (m.factorial : ℝ) ≠ 0 := by positivity
  have hrmne : ((r - m).factorial : ℝ) ≠ 0 := by positivity
  have hrne : (r.factorial : ℝ) ≠ 0 := by positivity
  have hchoosene : (r.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmr).ne'
  simp only [q23, hadd, hsub]
  rw [← hchoose, div_pow, div_pow]
  field_simp [hmne, hrmne, hrne, hchoosene]
  rw [one_pow, one_mul]

private lemma q6 (n : ℕ) (hn : 0 < n) :
    (∑' p : ℕ × ℕ, q23 n p) =
      2 * ∑' p : ℕ × ℕ, q23 n (p.2, p.2 + p.1 + 1) := by
  have hG : Summable (q23 n) := q21 n
  rw [← q24.tsum_eq (q23 n)]
  have hsplit : Summable (fun x => q23 n (q24 x)) := (q24.summable_iff).mpr hG
  have hdiag_sum : Summable (fun m : ℕ => q23 n (q24 (Sum.inl m))) :=
    hsplit.comp_injective Sum.inl_injective
  have hrest_sum : Summable (fun y : (ℕ × ℕ) ⊕ (ℕ × ℕ) => q23 n (q24 (Sum.inr y))) :=
    hsplit.comp_injective Sum.inr_injective
  have hup_sum : Summable (fun p : ℕ × ℕ => q23 n (q24 (Sum.inr (Sum.inl p)))) :=
    hrest_sum.comp_injective Sum.inl_injective
  have hlo_sum : Summable (fun p : ℕ × ℕ => q23 n (q24 (Sum.inr (Sum.inr p)))) :=
    hrest_sum.comp_injective Sum.inr_injective
  rw [q36 (fun x => q23 n (q24 x)) hdiag_sum hrest_sum,
    q36 (fun y => q23 n (q24 (Sum.inr y))) hup_sum hlo_sum]
  have hdiag : (∑' m : ℕ, q23 n (q24 (Sum.inl m))) = 0 := by
    rw [tsum_congr fun m => ?_, tsum_zero]
    simp only [q24, Equiv.coe_fn_mk, q23, sub_self, zero_pow (by omega : 2 * n ≠ 0), mul_zero]
  have hsymm : ∀ p : ℕ × ℕ,
      q23 n (q24 (Sum.inr (Sum.inr p))) = q23 n (q24 (Sum.inr (Sum.inl p))) := by
    intro ⟨k, m⟩
    simp only [q24, Equiv.coe_fn_mk, q23]
    have hadd : m + k + 1 + m = m + (m + k + 1) := by omega
    have hmul : ((m + k + 1).factorial : ℝ) * (m.factorial : ℝ) =
        (m.factorial : ℝ) * ((m + k + 1).factorial : ℝ) := mul_comm _ _
    have hneg : ((m : ℝ) - ((m + k + 1 : ℕ) : ℝ)) ^ (2 * n) =
        (((m + k + 1 : ℕ) : ℝ) - (m : ℝ)) ^ (2 * n) := by
      have : (m : ℝ) - ((m + k + 1 : ℕ) : ℝ) = -(((m + k + 1 : ℕ) : ℝ) - (m : ℝ)) := by ring
      rw [this, Even.neg_pow (even_two_mul n)]
    rw [hadd, hmul, hneg]
  rw [hdiag, zero_add, tsum_congr hsymm, ← two_mul]
  rfl

private lemma q22 (n k m : ℕ) :
    q23 n (m, m + k + 1) =
      (((k : ℝ) + 1) ^ (2 * n)) *
        (((-1 : ℝ) / 2) ^ (2 * m + (k + 1)) / ((m.factorial : ℝ) * ((m + (k + 1)).factorial : ℝ))) := by
  simp only [q23]
  have h1 : m + (m + k + 1) = 2 * m + (k + 1) := by omega
  have h2 : ((m + k + 1 : ℕ) : ℝ) - (m : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have h3 : m + k + 1 = m + (k + 1) := by omega
  rw [h1, h2, h3]
  ring

private lemma q37 (f : ℕ × ℕ → ℝ) (hf : Summable f)
    (hfk : ∀ k : ℕ, Summable (fun m : ℕ => f (k, m))) :
    (∑' p : ℕ × ℕ, f p) = ∑' k : ℕ, ∑' m : ℕ, f (k, m) :=
  hf.tsum_prod' hfk

private lemma q7 (n : ℕ) :
    (∑' p : ℕ × ℕ, q23 n (p.2, p.2 + p.1 + 1)) =
      ∑' k : ℕ, ∑' m : ℕ, q23 n (m, m + k + 1) := by
  have hup_inj : Function.Injective (fun p : ℕ × ℕ => (p.2, p.2 + p.1 + 1)) := by
    intro ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ h
    simp only [Prod.mk.injEq] at h
    ext <;> omega
  have hup_sum : Summable (fun p : ℕ × ℕ => q23 n (p.2, p.2 + p.1 + 1)) :=
    (q21 n).comp_injective hup_inj
  have hup_k : ∀ k : ℕ, Summable (fun m : ℕ => q23 n ((k, m).2, (k, m).2 + (k, m).1 + 1)) :=
    fun k =>
      hup_sum.comp_injective
        (show Function.Injective (fun m : ℕ => (k, m)) from fun _ _ h => (Prod.mk.inj h).2)
  rw [q37 (fun p => q23 n (p.2, p.2 + p.1 + 1)) hup_sum hup_k]

private lemma q8 (n k : ℕ) :
    (∑' m : ℕ, q23 n (m, m + k + 1)) =
      (((k : ℝ) + 1) ^ (2 * n)) * besselIneg1 (k + 1) := by
  have hup_k : Summable (fun m : ℕ => q23 n (m, m + k + 1)) :=
    (q21 n).comp_injective
      (show Function.Injective (fun m : ℕ => (m, m + k + 1)) from fun _ _ h => (Prod.mk.inj h).1)
  have hc_ne : (((k : ℝ) + 1) ^ (2 * n)) ≠ 0 := by positivity
  have hbes_sum : Summable (fun m : ℕ =>
      ((-1 : ℝ) / 2) ^ (2 * m + (k + 1)) / ((m.factorial : ℝ) * ((m + (k + 1)).factorial : ℝ))) := by
    have hmul := hup_k.mul_left ((((k : ℝ) + 1) ^ (2 * n))⁻¹)
    refine hmul.congr fun m => ?_
    rw [q22, inv_mul_cancel_left₀ hc_ne]
  have hhas := hbes_sum.hasSum.mul_left (((k : ℝ) + 1) ^ (2 * n))
  rw [besselIneg1, ← hhas.tsum_eq]
  exact tsum_congr fun m => q22 n k m

private lemma q9 (n : ℕ) :
    (∑' p : ℕ × ℕ, q23 n (p.2, p.2 + p.1 + 1)) =
      ∑' k : ℕ, (((k : ℝ) + 1) ^ (2 * n)) * besselIneg1 (k + 1) := by
  rw [q7 n]
  exact tsum_congr fun k => q8 n k

private lemma q10 (n : ℕ) (hn : 0 < n) :
    (∑' r : ℕ, ((-1 : ℝ) ^ r / (r.factorial : ℝ)) * q31 r (2 * n)) =
      2 * ∑' k : ℕ, (((k : ℝ) + 1) ^ (2 * n)) * besselIneg1 (k + 1) := by
  rw [q5 n, q6 n hn, q9 n]

end OMA.S_oeis_a260884.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a260884.main := by
  intro n hn
  rw [OMA.S_oeis_a260884.Proof.q20 n,
    OMA.S_oeis_a260884.Proof.q19 n,
    OMA.S_oeis_a260884.Proof.q10 n hn]
  ring
