import OMAStatements.S_mo_278600
import Mathlib

open OMA.S_mo_278600 TrivSqZeroExt Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_278600.main := by
  intro n k l
  have e : eulerClass n k l = (k * l) • hyperplaneClass n ^ 2 := by
    rw [eulerClass, show totalChernPoly k l = 1 + C (k + l) * X + C (k * l) * X ^ 2 by
      simp only [totalChernPoly, lineBundleChernPoly, map_add, map_mul]; ring]
    simp only [coeff_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]; simp
  have mi (d : SerreDifferential n k l) (a : CohomologyCP n) :
      d.toAddMonoidHom (inr a) = inl (a * eulerClass n k l) := by
    rw [show inr a = (inl a : E4Page n) * inr 1 by ext <;> simp, d.leibniz, d.map_base,
      d.transgression]
    ext <;> simp [signGrad]
  have z {m : ℕ} (hm : n < m) : hyperplaneClass n ^ m = 0 := by
    have : hyperplaneClass n ^ (n + 1) = 0 := by
      rw [hyperplaneClass, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
    rw [← Nat.add_sub_of_le hm, pow_add, this, zero_mul]
  refine ⟨⟨⟨⟨⟨fun x => inl (snd x * eulerClass n k l), by simp⟩, fun x y => by simp [add_mul]⟩,
    fun x y => by ext <;> simp [signGrad] <;> ring, fun a => by simp, by simp⟩⟩, fun d => ⟨fun x => ?_,
    fun j => by rw [mi, e, mul_smul_comm, ← pow_add], fun j hj => by
      rw [mi, e, mul_smul_comm, ← pow_add, z hj, smul_zero, inl_zero], fun j hj c => ?_⟩⟩
  · rw [show x = inl (fst x) + inr (snd x) by ext <;> simp, map_add, d.map_base, zero_add, mi,
      d.map_base]
  · rw [mi, e, smul_mul_assoc, mul_smul_comm, ← pow_add, smul_smul, inl_injective.eq_iff' (inl_zero _)]
    refine ⟨fun hz => ?_, fun h => by simp [h]⟩
    have hq : Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (n + 1)}) (C (c * (k * l)) * X ^ (j + 2)) = 0 := by
      rw [map_mul, map_pow, show C (c * (k * l)) = ((c * (k * l) : ℤ) : ℤ[X]) by simp, map_intCast]
      simpa [hyperplaneClass, zsmul_eq_mul] using hz
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq
    obtain ⟨q, hq⟩ := hq
    have := congr_arg (coeff · (j + 2)) hq
    simp only [coeff_C_mul_X_pow, coeff_X_pow_mul'] at this
    simpa [show ¬ n + 1 ≤ j + 2 by omega] using this
