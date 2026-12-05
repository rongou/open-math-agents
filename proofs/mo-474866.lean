import OMAStatements.S_mo_474866
import Mathlib

open Matrix
open scoped Matrix.Norms.Operator

namespace OMA.S_mo_474866

theorem word_append' {n : ℕ} (h : ℝ) (K1 K2 : List (Pair n)) :
    word h (K1 ++ K2) = word h K1 * word h K2 := by
  simp [word, List.map_append, List.prod_append]

theorem word_replicate' {n : ℕ} (h : ℝ) (m : ℕ) (q : Pair n) :
    word h (List.replicate m q) =
      (NormedSpace.exp (h • lower q.1) * NormedSpace.exp (h • upper q.2)) ^ m := by
  simp [word, List.map_replicate, List.prod_replicate]

theorem exp_split {n : ℕ} (h : ℝ) (m : ℕ) (hm : (m : ℝ) ≠ 0) (X : Big n) :
    NormedSpace.exp (h • ((m : ℝ)⁻¹ • X)) ^ m = NormedSpace.exp (h • X) := by
  have e := Matrix.exp_nsmul m (h • ((m : ℝ)⁻¹ • X))
  refine e.symm.trans ?_
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
  congr 1
  field_simp

theorem key {n : ℕ} (h ε : ℝ) (hε : 0 < ε) (p : Pair n) :
    ∃ K : List (Pair n),
      word h K = NormedSpace.exp (h • lower p.1) * NormedSpace.exp (h • upper p.2) ∧
      ∀ q ∈ K, ‖lower q.1‖ < ε ∧ ‖upper q.2‖ < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((‖lower p.1‖ + ‖upper p.2‖) / ε)
  have h1 : ‖lower p.1‖ + ‖upper p.2‖ < N * ε := by rwa [div_lt_iff₀ hε] at hN
  have hm0 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hm : ((N + 1 : ℕ) : ℝ) ≠ 0 := hm0.ne'
  obtain ⟨z, hz⟩ : ∃ z : Coeff n, z.val = 0 := ⟨⟨0, fun _ _ => rfl⟩, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : Coeff n, a'.val = ((N + 1 : ℕ) : ℝ)⁻¹ • p.1.val :=
    ⟨⟨((N + 1 : ℕ) : ℝ)⁻¹ • p.1.val, fun i j => by
      rw [Matrix.smul_apply, Matrix.smul_apply, p.1.2 i j]⟩, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : Coeff n, b'.val = ((N + 1 : ℕ) : ℝ)⁻¹ • p.2.val :=
    ⟨⟨((N + 1 : ℕ) : ℝ)⁻¹ • p.2.val, fun i j => by
      rw [Matrix.smul_apply, Matrix.smul_apply, p.2.2 i j]⟩, rfl⟩
  have hz1 : lower z = 0 := by simp [lower, hz]
  have hz2 : upper z = 0 := by simp [upper, hz]
  have ha : lower a' = ((N + 1 : ℕ) : ℝ)⁻¹ • lower p.1 := by
    simp [lower, ha', Matrix.fromBlocks_smul]
  have hb : upper b' = ((N + 1 : ℕ) : ℝ)⁻¹ • upper p.2 := by
    simp [upper, hb', Matrix.fromBlocks_smul]
  have hna : ‖lower a'‖ < ε := by
    rw [ha, norm_smul, norm_inv, Real.norm_of_nonneg hm0.le, inv_mul_lt_iff₀ hm0]
    push_cast
    nlinarith [norm_nonneg (upper p.2), norm_nonneg (lower p.1)]
  have hnb : ‖upper b'‖ < ε := by
    rw [hb, norm_smul, norm_inv, Real.norm_of_nonneg hm0.le, inv_mul_lt_iff₀ hm0]
    push_cast
    nlinarith [norm_nonneg (upper p.2), norm_nonneg (lower p.1)]
  refine ⟨List.replicate (N + 1) (a', z) ++ List.replicate (N + 1) (z, b'), ?_, ?_⟩
  · rw [word_append', word_replicate', word_replicate']
    simp only [hz1, hz2, smul_zero, NormedSpace.exp_zero, mul_one, one_mul]
    rw [ha, hb, exp_split h (N + 1) hm, exp_split h (N + 1) hm]
  · intro q hq
    rw [List.mem_append, List.mem_replicate, List.mem_replicate] at hq
    rcases hq with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · show ‖lower a'‖ < ε ∧ ‖upper z‖ < ε
      exact ⟨hna, by rw [hz2, norm_zero]; exact hε⟩
    · show ‖lower z‖ < ε ∧ ‖upper b'‖ < ε
      exact ⟨by rw [hz1, norm_zero]; exact hε, hnb⟩

theorem split_all {n : ℕ} (h ε : ℝ) (hε : 0 < ε) (L : List (Pair n)) :
    ∃ K : List (Pair n), word h K = word h L ∧
      ∀ q ∈ K, ‖lower q.1‖ < ε ∧ ‖upper q.2‖ < ε := by
  induction L with
  | nil => exact ⟨[], rfl, fun q hq => by simp at hq⟩
  | cons p L ih =>
    obtain ⟨K2, hK2, hK2'⟩ := ih
    obtain ⟨K1, hK1, hK1'⟩ := key h ε hε p
    refine ⟨K1 ++ K2, ?_, ?_⟩
    · rw [word_append', hK1, hK2]
      simp [word]
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hK1' q hq
      · exact hK2' q hq

end OMA.S_mo_474866

theorem OMA.solution : type_of% @OMA.S_mo_474866.main := by
  intro n _ A B C h _ _ L hf ε hε
  obtain ⟨K, hK, hK'⟩ := OMA.S_mo_474866.split_all h ε hε L
  exact ⟨K, hK.trans hf, hK'⟩
