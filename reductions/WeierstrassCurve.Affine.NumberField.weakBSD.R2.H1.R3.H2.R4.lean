import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R3.H2.R4 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R3.H2
-- Credit: @Krissy-H

/-!
# A single finite table of elliptic logarithmic moments

Fix the Dirichlet cutoff in row k at (8^k k!)^8. This gives one matrix
shared by all window lengths, with no choice of a Dirichlet cutoff.
The error for each entry in row k is at most a field-degree constant
divided by k!. Its convolution against bounded denominator coefficients
therefore preserves summability at every radius.
-/


namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R4

theorem fixed_rows_iff {u : ℕ → ℕ → ℂ} {v : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ X > 0, ∀ i, ‖u X i-v i‖ ≤ 8^i*C/(X:ℝ)^(1/8:ℝ)) :
  let cutoff (k : ℕ) : ℕ := (8^k * k.factorial)^8
  let Majorant (M : ℕ → ℝ) : Prop :=
    (∀ k, 0 ≤ M k) ∧ (∀ R : ℝ, 0 ≤ R → Summable fun k ↦ M k * R^k)
  let accepts (u : ℕ → ℕ → ℂ) (M : ℕ → ℝ) (q : Polynomial ℂ) (k X : ℕ) : Prop :=
    ‖q.coeff k‖ ≤ M k ∧ ‖∑ j ∈ Finset.range (k+1), q.coeff j*u X (k-j)‖ ≤ M k
  (∃ M, Majorant M ∧ ∀ N : ℕ, ∃ X ≥ N, ∃ q : Polynomial ℂ, q.coeff 0 = 1 ∧
      ∀ k ≤ N, accepts u M q k X) ↔
  (∃ M, Majorant M ∧ ∀ N : ℕ, ∃ q : Polynomial ℂ, q.coeff 0 = 1 ∧
      ∀ k ≤ N, accepts u M q k (cutoff k)) := by
  intro cutoff Majorant accepts
  have cutoff_pos (k : ℕ) : 0 < cutoff k := by dsimp [cutoff]; positivity
  have monotone_cutoff : Monotone cutoff := by
    intro a b hab
    dsimp [cutoff]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hab)
      (Nat.factorial_le hab)) _
  have root_cutoff (k : ℕ) : ((cutoff k : ℕ) : ℝ)^(1/8:ℝ) = 8^k * k.factorial := by
    dsimp [cutoff]
    push_cast
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have row_error {k i X Y : ℕ} (hi : i ≤ k) (hX : cutoff k ≤ X) (hY : cutoff k ≤ Y) :
      ‖u X i-u Y i‖ ≤ 2*C/k.factorial := by
    have hone (Z : ℕ) (hZ : cutoff k ≤ Z) : ‖u Z i-v i‖ ≤ C/k.factorial := by
      have hden : 0 < ((cutoff k:ℕ):ℝ)^(1/8:ℝ) := by rw [root_cutoff]; positivity
      calc
        _ ≤ _ := h Z ((cutoff_pos _).trans_le hZ) i
        _ ≤ (8:ℝ)^k*C/((cutoff k:ℕ):ℝ)^(1/8:ℝ) := by
          apply div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hC) hden
            (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hZ) (by norm_num))
        _ = _ := by rw [root_cutoff]; field_simp
    have hd := dist_triangle (u X i) (v i) (u Y i)
    simp only [dist_eq_norm] at hd
    rw [norm_sub_rev (v i) (u Y i)] at hd
    exact (hd.trans (add_le_add (hone X hX) (hone Y hY))).trans_eq (by ring)
  let allowance (M : ℕ → ℝ) (C : ℝ) (k : ℕ) :=
    M k + (∑' j, M j) * (2*C) / k.factorial
  have allowance_majorant {M : ℕ → ℝ} (hM : Majorant M) {C : ℝ} (hC : 0 ≤ C) :
      Majorant (allowance M C) := by
    constructor
    · intro k; dsimp [allowance]
      exact add_nonneg (hM.1 k) (div_nonneg (mul_nonneg (tsum_nonneg hM.1) (by positivity)) (by positivity))
    · intro R hR
      have h := (hM.2 R hR).add ((Real.summable_pow_div_factorial R).mul_left ((∑' j, M j)*(2*C)))
      apply h.congr
      intro k
      dsimp [allowance]
      ring
  have transfer {M : ℕ → ℝ} (hM : Majorant M) {q : Polynomial ℂ} {k X Y : ℕ}
      (hX : cutoff k ≤ X) (hY : cutoff k ≤ Y)
      (hb : ∀ j ≤ k, ‖q.coeff j‖ ≤ M j) (hc : accepts u M q k X) :
      accepts u (allowance M C) q k Y := by
    let S := ∑' j, M j
    have hs : Summable M := by simpa using hM.2 1 zero_le_one
    have hS : 0 ≤ S := tsum_nonneg hM.1
    have he : 0 ≤ 2*C/(k.factorial:ℝ) := by positivity
    have hdiff : ‖(∑ j ∈ Finset.range (k+1), q.coeff j*u Y (k-j)) -
        ∑ j ∈ Finset.range (k+1), q.coeff j*u X (k-j)‖ ≤ S*(2*C/k.factorial) := by
      rw [← Finset.sum_sub_distrib]
      calc
        _ ≤ _ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (k+1), M j * (2*C/k.factorial) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [← mul_sub,norm_mul]
          exact mul_le_mul (hb j (by simpa using hj))
            (row_error (Nat.sub_le _ _) hY hX) (norm_nonneg _) (hM.1 _)
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (fun j _ ↦ hM.1 j)) he
    have hn := norm_sub_norm_le (∑ j ∈ Finset.range (k+1), q.coeff j*u Y (k-j))
      (∑ j ∈ Finset.range (k+1), q.coeff j*u X (k-j))
    change _ ≤ M k + S*(2*C)/k.factorial ∧ _ ≤ M k + S*(2*C)/k.factorial
    rw [mul_div_assoc]
    exact ⟨hc.1.trans (le_add_of_nonneg_right (mul_nonneg hS he)), by linarith [hc.2]⟩
  constructor
  · rintro ⟨M,hM,hW⟩
    refine ⟨allowance M C, allowance_majorant hM hC, fun N ↦ ?_⟩
    obtain ⟨X,hX,q,hq,hw⟩ := hW (max N (cutoff N))
    refine ⟨q,hq,fun k hk ↦ ?_⟩
    have hk' := hk.trans (le_max_left N (cutoff N))
    exact transfer hM ((monotone_cutoff hk).trans ((le_max_right _ _).trans hX)) le_rfl
      (fun j hj ↦ (hw j (hj.trans hk')).1) (hw k hk')
  · rintro ⟨M,hM,hW⟩
    refine ⟨allowance M C, allowance_majorant hM hC, fun N ↦ ?_⟩
    obtain ⟨q,hq,hw⟩ := hW N
    refine ⟨max N (cutoff N), le_max_left _ _, q,hq,fun k hk ↦ ?_⟩
    exact transfer hM le_rfl ((monotone_cutoff hk).trans (le_max_right _ _))
      (fun j hj ↦ (hw j (hj.trans hk)).1) (hw k hk)

/-- An explicit truncation estimate; its prefactor depends only on the degree. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let f := fun n ↦ (E.LFunction n : ℂ)
    let u := fun (X k : ℕ) ↦ (-1:ℂ)^k * (∑ m ∈ Finset.range X, LSeries.term (LSeries.logMul^[k] f) 2 m) / k.factorial
    ∀ X > 0, ∀ k,
      ‖u X k - (-1:ℂ)^k * LSeries (LSeries.logMul^[k] f) 2 / k.factorial‖ ≤
        8^k * Real.exp ((2 / (1-2/(2:ℝ)^(5/4:ℝ))) * ((Module.finrank ℚ K : ℝ)*5)) / (X:ℝ)^(1/8:ℝ)

/-- Uniform finite polynomial certificates for a fixed, explicitly specified matrix. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let f := fun n ↦ (E.LFunction n : ℂ)
    let u := fun (X k : ℕ) ↦ (-1:ℂ)^k * (∑ m ∈ Finset.range X, LSeries.term (LSeries.logMul^[k] f) 2 m) / k.factorial
    ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ (∀ R : ℝ, 0 ≤ R → Summable fun k ↦ M k * R^k) ∧
      ∀ N : ℕ, ∃ q : Polynomial ℂ, q.coeff 0 = 1 ∧ ∀ k ≤ N,
        ‖q.coeff k‖ ≤ M k ∧
        ‖∑ j ∈ Finset.range (k+1), q.coeff j * u ((8^k * k.factorial)^8) (k-j)‖ ≤ M k

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3.H2 := by
  intro bound table K _ _ _ E _
  obtain ⟨M,h0,hS,hW⟩ := table K E
  obtain ⟨B,hB,hV⟩ := (fixed_rows_iff (Real.exp_nonneg _) (bound K E)).mpr ⟨M,⟨h0,hS⟩,hW⟩
  exact ⟨B,hB.1,hB.2,hV⟩

theorem fixed_rows_of_original (bound : H1) (orig : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3.H2) : H2 := by
  intro K _ _ _ E _
  obtain ⟨M,h0,hS,hW⟩ := orig K E
  obtain ⟨B,hB,hV⟩ := (fixed_rows_iff (Real.exp_nonneg _) (bound K E)).mp ⟨M,⟨h0,hS⟩,hW⟩
  exact ⟨B,hB.1,hB.2,hV⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R4
