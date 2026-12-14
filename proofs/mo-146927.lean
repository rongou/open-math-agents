import OMAStatements.S_mo_146927

private noncomputable def besselWeight (s : ℝ) (n : ℤ) : ℝ :=
  (1 + (n : ℝ) ^ 2) ^ (s / 2)

private lemma besselWeight_pos (s : ℝ) (n : ℤ) : 0 < besselWeight s n := by
  unfold besselWeight
  apply Real.rpow_pos_of_pos
  positivity

private lemma besselWeight_ge_one {s : ℝ} (hs : 0 ≤ s) (n : ℤ) : 1 ≤ besselWeight s n := by
  unfold besselWeight
  exact Real.one_le_rpow (by linarith [sq_nonneg (n : ℝ)]) (by linarith)

private lemma besselWeight_mul_neg (s : ℝ) (n : ℤ) :
    besselWeight s n * besselWeight (-s) n = 1 := by
  unfold besselWeight
  rw [← Real.rpow_add (by positivity)]
  have h : s / 2 + -s / 2 = 0 := by ring
  rw [h, Real.rpow_zero]

private lemma besselWeight_sq_nat (k : ℕ) (n : ℤ) :
    (besselWeight (k : ℝ) n) ^ 2 = (1 + (n : ℝ) ^ 2) ^ k := by
  unfold besselWeight
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have h : (k : ℝ) / 2 * (2 : ℕ) = (k : ℝ) := by push_cast; ring
  rw [h, Real.rpow_natCast]

theorem OMA.solution : type_of% @OMA.S_mo_146927.main := by
  refine ⟨fun s f n => besselWeight s n * f n, fun s f n => besselWeight (-s) n * f n, ?_, ?_⟩
  · intro s hs f
    constructor
    · rintro ⟨_, hDf⟩
      refine ⟨fun n => besselWeight s n * f n, hDf, ?_⟩
      funext n
      dsimp only
      have hmul : besselWeight (-s) n * (besselWeight s n * f n) =
          (besselWeight s n * besselWeight (-s) n) * f n := by ring
      rw [hmul, besselWeight_mul_neg, one_mul]
    · rintro ⟨g, hg, rfl⟩
      constructor
      · refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) hg
        have h1 : 1 ≤ besselWeight s n := besselWeight_ge_one (le_of_lt hs) n
        have hpos : 0 < besselWeight s n := besselWeight_pos s n
        have hinv : besselWeight (-s) n = (besselWeight s n)⁻¹ := by
          have := besselWeight_mul_neg s n
          field_simp at this ⊢
          linarith
        have hle1 : besselWeight (-s) n ≤ 1 := by
          rw [hinv]
          exact inv_le_one_of_one_le₀ h1
        have hnn : 0 ≤ besselWeight (-s) n := le_of_lt (besselWeight_pos (-s) n)
        have hsq : (besselWeight (-s) n) ^ 2 ≤ 1 := by nlinarith
        calc (besselWeight (-s) n * g n) ^ 2
            = (besselWeight (-s) n) ^ 2 * (g n) ^ 2 := by ring
          _ ≤ 1 * (g n) ^ 2 := by gcongr
          _ = (g n) ^ 2 := one_mul _
      · convert hg using 1
        funext n
        dsimp only
        have hmul : besselWeight s n * (besselWeight (-s) n * g n) =
            (besselWeight s n * besselWeight (-s) n) * g n := by ring
        rw [hmul, besselWeight_mul_neg, one_mul]
  · intro k f
    constructor
    · rintro ⟨_, hDk⟩ j hj
      refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) hDk
      have h1 : (n : ℝ) ^ (2 * j) ≤ (1 + (n : ℝ) ^ 2) ^ k := by
        calc (n : ℝ) ^ (2 * j)
            = ((n : ℝ) ^ 2) ^ j := by rw [pow_mul]
          _ ≤ (1 + (n : ℝ) ^ 2) ^ j := by
              gcongr
              linarith
          _ ≤ (1 + (n : ℝ) ^ 2) ^ k := by
              exact pow_le_pow_right₀ (by linarith [sq_nonneg (n : ℝ)]) hj
      calc ((n : ℝ) ^ j * f n) ^ 2
          = (n : ℝ) ^ (2 * j) * (f n) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm j 2]
        _ ≤ (1 + (n : ℝ) ^ 2) ^ k * (f n) ^ 2 := by gcongr
        _ = (besselWeight (k : ℝ) n * f n) ^ 2 := by
            rw [mul_pow, besselWeight_sq_nat]
    · intro h
      refine ⟨?_, ?_⟩
      · simpa using h 0 (Nat.zero_le k)
      · have hsum : Summable (fun n : ℤ =>
            ∑ j ∈ Finset.range (k + 1),
              ((Nat.choose k j : ℝ) * (((n : ℝ) ^ j * f n) ^ 2))) := by
          refine summable_sum (fun j hj => ?_)
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact (h j hjk).mul_left (Nat.choose k j : ℝ)
        refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) hsum
        rw [mul_pow, besselWeight_sq_nat]
        have hbin : (1 + (n : ℝ) ^ 2) ^ k =
            ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * ((n : ℝ) ^ 2) ^ j := by
          rw [add_comm, add_pow]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp [mul_comm]
        rw [hbin, Finset.sum_mul]
        refine le_of_eq (Finset.sum_congr rfl (fun j _ => ?_))
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j 2, mul_assoc]
