import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H1.R3.H2

Deduce `< 2` on both the odd abundancy product and the simple-prime subproduct over `S`.

Credit: @DPS0340
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R3.H2 := by
  intro n _ _ hrat
  have hpos_inv : (0 : ℚ) < ((2 : ℚ) ^ n.factorization 2)⁻¹ := by positivity
  have hrest_pos : (0 : ℚ) < ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.prod_pos fun _ _ => by positivity
  have hlt2 : (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) < 2 := by
    nlinarith only [hrat, hpos_inv, hrest_pos]
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  have hSsub : S ⊆ n.primeFactors.erase 2 := fun p hp => by
    obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨hp2, hpf⟩
  have hSeq : ∏ p ∈ S, (1 + (p : ℚ)⁻¹) = ∏ p ∈ S, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hsplit := (Finset.prod_sdiff hSsub
    (f := fun p : ℕ => (1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹)).symm
  have hge1_rest : (1 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2 \ S, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.one_le_prod fun p _ => by
      have : (0 : ℚ) ≤ ((p : ℚ) ^ n.factorization p)⁻¹ := by positivity
      linarith
  have hS_nn : (0 : ℚ) ≤ ∏ p ∈ S, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hSle : ∏ p ∈ S, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ≤
      ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
    rw [hsplit]
    nlinarith only [hge1_rest, hS_nn]
  rw [← hSeq] at hSle
  exact ⟨hlt2, hSle.trans_lt hlt2⟩
