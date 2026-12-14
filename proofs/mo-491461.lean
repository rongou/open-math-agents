-- Upstream: statements/mo-491461.lean (declaration OMA.S_mo_491461.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_491461
import Mathlib

open OMA.S_mo_491461

theorem OMA.solution : type_of% @OMA.S_mo_491461.main := by
  intro A _ m n hmn
  have hmem : ∀ (k : ℕ) (a : A), a ∈ torsionSubgroup A k ↔ k • a = 0 := fun _ _ => Iff.rfl
  obtain ⟨u, v, huv⟩ := Nat.Coprime.isCoprime hmn
  constructor
  · rw [eq_bot_iff]
    intro a ha
    rw [AddSubgroup.mem_inf, hmem, hmem] at ha
    rw [AddSubgroup.mem_bot]
    have e : a = u • (m • a) + v • (n • a) := by
      calc a = ((u * m + v * n : ℤ)) • a := by rw [huv, one_zsmul]
        _ = _ := by rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
    rw [e, ha.1, ha.2]; simp
  · apply le_antisymm
    · apply sup_le
      · intro a ha
        rw [hmem] at ha ⊢
        rw [mul_comm, mul_smul, ha, smul_zero]
      · intro a ha
        rw [hmem] at ha ⊢
        rw [mul_smul, ha, smul_zero]
    · intro a ha
      rw [hmem] at ha
      have e : ((v * n : ℤ)) • a + ((u * m : ℤ)) • a = a := by
        rw [← add_smul, add_comm, huv, one_zsmul]
      rw [← e]
      apply AddSubgroup.add_mem_sup
      · rw [hmem]
        have : m • ((v * n : ℤ) • a) = v • ((m * n) • a) := by
          simp only [← natCast_zsmul, ← mul_smul]
          congr 1
          push_cast
          ring
        rw [this, ha, smul_zero]
      · rw [hmem]
        have : n • ((u * m : ℤ) • a) = u • ((m * n) • a) := by
          simp only [← natCast_zsmul, ← mul_smul]
          congr 1
          push_cast
          ring
        rw [this, ha, smul_zero]
