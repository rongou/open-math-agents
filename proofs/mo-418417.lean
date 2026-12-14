import OMAStatements.S_mo_418417
import Mathlib

open OMA.S_mo_418417 in
theorem OMA.solution : type_of% @OMA.S_mo_418417.main := by
  refine ⟨fun A _ M p => ⟨?_, ?_⟩, fun R _ M => ?_⟩
  · unfold detLike
    have hw : ∀ σ ρ : P, word (fun i j => M (p i) j) σ ρ = word M (p * σ) ρ := fun σ ρ => rfl
    simp_rw [hw]
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft p) _ _ (fun σ => ?_)
    simp only [Equiv.coe_mulLeft, Equiv.Perm.sign_mul, mul_smul]
    rw [← mul_smul (Equiv.Perm.sign p), Int.units_mul_self, one_smul]
  · unfold detLike
    have hw : ∀ σ ρ : P, word (fun i j => M i (p j)) σ ρ = word M (σ * p⁻¹) (p * ρ) := by
      intro σ ρ
      simp [word]
    simp_rw [hw]
    have hin : ∀ σ : P, ∑ ρ : P, word M (σ * p⁻¹) (p * ρ) = ∑ ρ : P, word M (σ * p⁻¹) ρ :=
      fun σ => Fintype.sum_equiv (Equiv.mulLeft p) _ _ (fun _ => rfl)
    simp_rw [hin]
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight p⁻¹) _ _ (fun σ => ?_)
    simp only [Equiv.coe_mulRight, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]
    rw [← mul_smul]
    congr 1
    rw [mul_comm (Equiv.Perm.sign p), mul_assoc, Int.units_mul_self, mul_one]
  · unfold detLike
    rw [Matrix.det_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    have hw : ∀ ρ : P, word M σ ρ = 2 * ∏ i, M (σ i) i := by
      intro ρ
      rw [← Equiv.prod_comp ρ (fun i => M (σ i) i)]
      simp only [word, Fin.prod_univ_three]
      ring
    simp_rw [hw]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    simp only [Units.smul_def, zsmul_eq_mul, nsmul_eq_mul]
    norm_num [Nat.factorial]
    ring
