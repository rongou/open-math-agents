import OMAStatements.S_mo_472264
import Mathlib

open Module

universe u v

private theorem dimensionContradiction
    (h : type_of% @OMA.S_mo_472264.main.{u, v})
    (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    (hr : finrank K L = 2) : False := by
  let _ : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  have hp : Nat.Prime (finrank K L) := hr.symm ▸ Nat.prime_two
  let _ := IntermediateField.isSimpleOrder_of_finrank_prime K L hp
  have ht : finrank K (⊤ : Submodule K L) = 2 := by rw [finrank_top, hr]
  have hpos : 0 < finrank K (⊤ : Submodule K L) := by omega
  have hfinite : Module.Finite K (⊤ : Submodule K L) := Module.finite_of_finrank_pos hpos
  have positive := @h K L _ _ _ ⊤ ⊤ hfinite hfinite hpos hpos
  have hbound := positive fun a b M hbot htop _ => absurd (eq_bot_or_eq_top M) (by simp [hbot, htop])
  have hdim : finrank K ((⊤ : Submodule K L) * ⊤ : Submodule K L) ≤ 2 := by
    exact (Submodule.finrank_le ((⊤ : Submodule K L) * ⊤)).trans_eq hr
  omega

private theorem quadraticCounterexample (h : type_of% @OMA.S_mo_472264.main.{u, v}) : False := by
  let K := ULift.{u} ℝ
  let L := ULift.{v} ℂ
  let _ : Algebra K L := (RingHom.ulift.{u, v} (algebraMap ℝ ℂ)).toAlgebra
  apply dimensionContradiction h K L
  rw [← Complex.finrank_real_complex]
  exact Algebra.finrank_eq_of_equiv_equiv ULift.ringEquiv ULift.ringEquiv rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472264.main) :=
  quadraticCounterexample