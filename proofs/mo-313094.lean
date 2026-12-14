-- Upstream: statements/mo-313094.lean (declaration OMA.S_mo_313094.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_313094
import Mathlib

open OMA.S_mo_313094

theorem OMA.solution : type_of% @OMA.S_mo_313094.main := by
  have key : ∀ a b c : ℕ, eulerChar a b c + signature b c = 2 * (1 - (a : ℤ) + b) := by
    intro a b c
    simp only [eulerChar, signature]
    ring
  have hv : ∀ (N : ℕ) (Q : ℤ) (a b c : ℕ), ahsVirtualDim N Q a b c =
      4 * (N : ℤ) * Q - ((N : ℤ) ^ 2 - 1) * (1 - (a : ℤ) + b) := by
    intro N Q a b c
    simp only [ahsVirtualDim]
    rw [key, Int.mul_ediv_cancel_left _ (by norm_num)]
  refine ⟨fun a b c => ⟨key a b c, ⟨1 - (a : ℤ) + b, key a b c⟩⟩, fun N Q a b c => hv N Q a b c, ?_, ?_, ?_⟩
  · intro N hN
    have h2 : (2 : ℤ) ≤ N := by exact_mod_cast hN
    refine ⟨(N : ℤ) ^ 2 - 1, 4 * N - 1, by nlinarith, ?_⟩
    rw [hv]
    have : ((4 * N - 1 : ℕ) : ℤ) = 4 * N - 1 := by omega
    rw [this]
    ring
  · intro N Q a b c
    rw [hv]
    constructor <;> intro h <;> linarith
  · intro N Q M hN
    have h2 : (2 : ℤ) ≤ N := by exact_mod_cast hN
    have h3 : (3 : ℤ) ≤ (N : ℤ) ^ 2 - 1 := by nlinarith
    refine ⟨(4 * (N : ℤ) * Q - M).toNat, ?_⟩
    rw [hv]
    simp only [Nat.cast_zero, sub_zero]
    have h1 : 4 * (N : ℤ) * Q - M ≤ (((4 * (N : ℤ) * Q - M).toNat : ℕ) : ℤ) := Int.self_le_toNat _
    have h4 : (0 : ℤ) ≤ (((4 * (N : ℤ) * Q - M).toNat : ℕ) : ℤ) := by positivity
    generalize (((4 * (N : ℤ) * Q - M).toNat : ℕ) : ℤ) = t at h1 h4 ⊢
    nlinarith [mul_nonneg (sub_nonneg.2 h3) (by linarith : (0 : ℤ) ≤ 1 + t)]
