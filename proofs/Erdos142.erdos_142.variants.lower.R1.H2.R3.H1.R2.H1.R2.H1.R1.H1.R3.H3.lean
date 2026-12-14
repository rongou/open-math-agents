import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3.H3 := by
  intro K D p q _ A hK hD hq2 hple
  refine ⟨1, fun _ => 1, fun _ x => if x ∈ A then 1 else 0, fun v => v 0, ?_, ?_, ?_⟩
  · have heq : (fun x : ZMod p => if x ∈ A then (1 : ℕ) else 0) =
        (fun x : ZMod p => if (1 : ZMod p) * x ∈ A then 1 else 0) := by
      funext x; simp
    rw [← heq, hammingDist_self]
    simp
  · have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
    have h2le : (2 : ℝ) ≤ 2 + Real.log (q : ℝ) := by linarith
    have hpow : (2 : ℝ) ≤ (2 + Real.log (q : ℝ)) ^ D := by
      calc
        (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (2 : ℝ) ^ D := pow_le_pow_right₀ (by norm_num) hD
        _ ≤ (2 + Real.log (q : ℝ)) ^ D := pow_le_pow_left₀ (by norm_num) h2le D
    push_cast
    nlinarith
  · have hVle : hammingDist (fun x : ZMod p => if x ∈ A then (1 : ℕ) else 0)
        (fun x : ZMod p => if x + 1 ∈ A then 1 else 0) ≤ p := by
      simpa [ZMod.card] using hammingDist_le_card_fintype
        (x := fun x : ZMod p => if x ∈ A then (1 : ℕ) else 0)
        (y := fun x : ZMod p => if x + 1 ∈ A then 1 else 0)
    have hsumV : (∑ _i : Fin 1, hammingDist (fun x : ZMod p => if x ∈ A then (1 : ℕ) else 0)
        (fun x : ZMod p => if x + 1 ∈ A then 1 else 0)) ≤ p := by simpa using hVle
    have hprod_nat : 12 * q * ((∑ _i : Fin 1, hammingDist (fun x : ZMod p => if x ∈ A then (1 : ℕ) else 0)
        (fun x : ZMod p => if x + 1 ∈ A then 1 else 0)) + 1) ≤ 24 * q ^ 3 := by
      have h1 : (∑ _i : Fin 1, hammingDist (fun x : ZMod p => if x ∈ A then (1 : ℕ) else 0)
        (fun x : ZMod p => if x + 1 ∈ A then 1 else 0)) + 1 ≤ 2 * q ^ 2 := by nlinarith
      nlinarith
    have hpos_nat : 0 < 12 * q * ((∑ _i : Fin 1, hammingDist (fun x : ZMod p => if x ∈ A then (1 : ℕ) else 0)
        (fun x : ZMod p => if x + 1 ∈ A then 1 else 0)) + 1) := by positivity
    have he4 : (24 : ℝ) < Real.exp 4 := by
      have he4_eq : Real.exp 4 = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        norm_num
      have hgt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h2 : (7.29 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
      rw [he4_eq]
      nlinarith
    have hle_r : ((12 * q * ((∑ _i : Fin 1, hammingDist (fun x : ZMod p => if x ∈ A then (1 : ℕ) else 0)
        (fun x : ZMod p => if x + 1 ∈ A then 1 else 0)) + 1) : ℕ) : ℝ) ≤ Real.exp 4 * (q : ℝ) ^ 3 := by
      have h1 : ((12 * q * ((∑ _i : Fin 1, hammingDist (fun x : ZMod p => if x ∈ A then (1 : ℕ) else 0)
        (fun x : ZMod p => if x + 1 ∈ A then 1 else 0)) + 1) : ℕ) : ℝ) ≤ 24 * (q : ℝ) ^ 3 := by
        exact_mod_cast hprod_nat
      have hq3_nn : (0 : ℝ) ≤ (q : ℝ) ^ 3 := by positivity
      nlinarith
    have hlog_le : Real.log ((12 * q * ((∑ _i : Fin 1, hammingDist (fun x : ZMod p => if x ∈ A then (1 : ℕ) else 0)
        (fun x : ZMod p => if x + 1 ∈ A then 1 else 0)) + 1) : ℕ) : ℝ) ≤ 4 + 3 * Real.log (q : ℝ) := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have h1 := Real.log_le_log (by exact_mod_cast hpos_nat) hle_r
      rw [Real.log_mul (Real.exp_pos 4).ne' (by positivity), Real.log_exp, Real.log_pow] at h1
      simpa only [Nat.cast_ofNat] using h1
    have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
    have hpow : 2 + Real.log (q : ℝ) ≤ (2 + Real.log (q : ℝ)) ^ D := by
      calc
        2 + Real.log (q : ℝ) = (2 + Real.log (q : ℝ)) ^ 1 := (pow_one _).symm
        _ ≤ (2 + Real.log (q : ℝ)) ^ D := pow_le_pow_right₀ (by linarith) hD
    nlinarith
