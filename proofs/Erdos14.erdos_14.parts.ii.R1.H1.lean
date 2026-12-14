import OMAReductions.R_Erdos14_erdos_14_parts_ii_R1

open scoped Classical

-- Step Erdos14.erdos_14.parts.ii.R1.H1: hypothesis H1 of reduction Erdos14.erdos_14.parts.ii.R1
-- Credit: @byenow
-- H1 := (∃ A : Set ℕ, ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →       m ^ 2 * ((Finset.Icc 1 N).filter (fun n =>         ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n ∧           ∀ c ∈ A, ∀ d ∈ A, c + d = n → (c = a ∧ d = b) ∨ (c = b ∧ d = a))).card ^ 2 ≤ N) →   ∃ (A : Set ℕ), IsLittleO atTop (Erdos14.nonUniqueSumCount A) Erdos14.squareRoot

theorem OMA.solution : OMA.R_Erdos14_erdos_14_parts_ii_R1.H1 := by
  rintro ⟨A, hA⟩
  refine ⟨A, Asymptotics.isLittleO_iff.2 fun c hc => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt c⁻¹
  let m : ℕ := k + 1
  have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le k)
  have hcm : 1 ≤ c * (m : ℝ) := by
    have h1 : c⁻¹ < (m : ℝ) := lt_of_lt_of_le hk (by exact_mod_cast Nat.le_succ k)
    have h2 : c * c⁻¹ < c * (m : ℝ) := mul_lt_mul_of_pos_left h1 hc
    rw [mul_inv_cancel₀ hc.ne'] at h2
    exact h2.le
  obtain ⟨N₀, hN₀⟩ := hA m hm1
  refine Filter.eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩
  let S : Finset ℕ := (Finset.Icc 1 N).filter (fun n =>
    ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n ∧
      ∀ c ∈ A, ∀ d ∈ A, c + d = n → (c = a ∧ d = b) ∨ (c = b ∧ d = a))
  have hset : (Set.Icc 1 N) \ allUniqueSums A = (S : Set ℕ) := by
    ext n
    simp only [Set.mem_sdiff, Set.mem_Icc, allUniqueSums, Set.mem_ofPred_eq, Prod.exists,
      Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc, exists_and_left]
  have hcard : Erdos14.nonUniqueSumCount A N = (S.card : ℝ) := by
    simp only [Erdos14.nonUniqueSumCount, hset, Set.ncard_coe_finset]
  have hle_nat : m ^ 2 * S.card ^ 2 ≤ N := hN₀ N hN
  have hsq : ((m : ℝ) * (S.card : ℝ)) ^ 2 ≤ (N : ℝ) := by
    have hcast : ((m ^ 2 * S.card ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle_nat
    simpa [mul_pow] using hcast
  have hsqrt : (m : ℝ) * (S.card : ℝ) ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le hsq
  rw [hcard, Erdos14.squareRoot, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    (S.card : ℝ) = 1 * (S.card : ℝ) := (one_mul _).symm
    _ ≤ (c * (m : ℝ)) * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_right hcm (Nat.cast_nonneg _)
    _ = c * ((m : ℝ) * (S.card : ℝ)) := mul_assoc _ _ _
    _ ≤ c * Real.sqrt (N : ℝ) := mul_le_mul_of_nonneg_left hsqrt hc.le

