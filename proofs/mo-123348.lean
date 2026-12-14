import OMAStatements.S_mo_123348
import Mathlib

/-! Counterexample: `R = ℂ[X]`, `I = (X)`, the exact sequence `0 → R --X--> R → R/(X) → 0`.
Here `C = R/(X)` is free over `R/(X)`, but `X ⊗ id` kills `1 ⊗ 1 ≠ 0` in `R ⊗ R/(X) ≅ R/(X)`. -/

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_123348.main) := by
  intro h
  let R := ℂ[X]
  let I : Ideal R := Ideal.span {X}
  haveI hI : I.IsPrime := (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  let f : R →ₗ[R] R := LinearMap.mulLeft R (X : R)
  let g : R →ₗ[R] R ⧸ I := I.mkQ
  have hf : Function.Injective f := by
    intro a b hab
    exact mul_left_cancel₀ Polynomial.X_ne_zero hab
  have hex : Function.Exact f g := by
    intro y
    show Ideal.Quotient.mk I y = 0 ↔ y ∈ Set.range f
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, ha.symm⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, ha.symm⟩
  have hg : Function.Surjective g := Submodule.mkQ_surjective I
  have H := h ℂ R I R R (R ⧸ I) f g hf hex hg
  have hX : (X : R) • (1 : R ⧸ I) = 0 := by
    calc (X : R) • (1 : R ⧸ I) = (X : R) • (Submodule.Quotient.mk (1 : R) : R ⧸ I) := rfl
      _ = Submodule.Quotient.mk ((X : R) • (1 : R)) := (Submodule.Quotient.mk_smul _ _ _).symm
      _ = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (by
          rw [smul_eq_mul, mul_one]
          exact Ideal.subset_span rfl)
  have h0 : f.rTensor (R ⧸ I) ((1 : R) ⊗ₜ[R] (1 : R ⧸ I)) = f.rTensor (R ⧸ I) 0 := by
    rw [map_zero]
    calc f.rTensor (R ⧸ I) ((1 : R) ⊗ₜ[R] (1 : R ⧸ I)) = (X : R) ⊗ₜ[R] (1 : R ⧸ I) := by
          rw [LinearMap.rTensor_tmul]
          simp [f]
      _ = (1 : R) ⊗ₜ[R] ((X : R) • (1 : R ⧸ I)) := by
          rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
      _ = 0 := by rw [hX, TensorProduct.tmul_zero]
  have h1 := H h0
  have h2 := congrArg (TensorProduct.lid R (R ⧸ I)) h1
  rw [TensorProduct.lid_tmul, map_zero, one_smul] at h2
  exact one_ne_zero h2
