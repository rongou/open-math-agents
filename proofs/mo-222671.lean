import OMAStatements.S_mo_222671
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Abelian

open OMA.S_mo_222671

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222671.main) := by
  intro h
  letI : LieRing ℂ := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ ℂ := LieAlgebra.ofAssociativeAlgebra
  have hv : secondCohomologyVanishes ℂ ℂ := by
    intro b hb _
    refine ⟨0, fun x y => ?_⟩
    have h1 : b 1 1 = 0 := hb 1
    have : b x y = x * y * b 1 1 := by
      have e1 : b x y = b (x • (1 : ℂ)) (y • (1 : ℂ)) := by simp
      rw [e1]
      rw [LinearMap.map_smul₂, LinearMap.map_smul, smul_eq_mul, smul_eq_mul]; ring
    rw [this, h1]; simp
  have hs := h ℂ ℂ hv
  have : IsLieAbelian ℂ := ⟨fun x y => by rw [Ring.lie_def, mul_comm, sub_self]⟩
  have : Subsingleton ℂ := LieAlgebra.subsingleton_of_hasTrivialRadical_lie_abelian (R := ℂ) (L := ℂ)
  exact absurd (Subsingleton.elim (0 : ℂ) 1) zero_ne_one
