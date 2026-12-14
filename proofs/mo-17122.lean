import OMAStatements.S_mo_17122

open scoped TensorProduct
open OMA.S_mo_17122

theorem OMA.solution : type_of% @OMA.S_mo_17122.main := by
  intro A B _ _ _ s hs
  have hs_alg : ∀ a : A, s (Algebra.linearMap A B a) = a := by
    intro a
    change s (algebraMap A B a) = a
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hs, smul_eq_mul, mul_one]
  let h1 : B ⊗[A] B →ₗ[A] B :=
    TensorProduct.lift
      { toFun := fun b1 =>
          { toFun := fun b2 => s b1 • b2
            map_add' := fun x y => smul_add (s b1) x y
            map_smul' := fun r x => by
              simp only [RingHom.id_apply]
              rw [smul_comm] }
        map_add' := fun x y => by
          ext z
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_smul]
        map_smul' := fun r x => by
          ext z
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
            map_smul, smul_eq_mul, mul_smul] }
  let h2_left : B ⊗[A] B →ₗ[A] B →ₗ[A] B ⊗[A] B :=
    TensorProduct.lift
      { toFun := fun b1 =>
          { toFun := fun b2 =>
              { toFun := fun b3 => s b1 • (b2 ⊗ₜ[A] b3)
                map_add' := fun x y => by simp only [TensorProduct.tmul_add, smul_add]
                map_smul' := fun r x => by
                  simp only [RingHom.id_apply, TensorProduct.tmul_smul]
                  rw [smul_comm] }
            map_add' := fun x y => by
              ext z
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
                TensorProduct.add_tmul, smul_add]
            map_smul' := fun r x => by
              ext z
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
                TensorProduct.smul_tmul']
              rw [smul_comm] }
        map_add' := fun x y => by
          ext b2 b3
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_smul]
        map_smul' := fun r x => by
          ext b2 b3
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
            map_smul, smul_eq_mul, mul_smul] }
  let h2 : (B ⊗[A] B) ⊗[A] B →ₗ[A] B ⊗[A] B := TensorProduct.lift h2_left
  refine ⟨?_, ?_, ?_⟩
  · intro a1 a2 heq
    have := congrArg s heq
    rwa [hs_alg a1, hs_alg a2] at this
  · ext b
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hb
      have h10 : h1 (d0 A B b) = 0 := by rw [hb, map_zero]
      have h1val : h1 (d0 A B b) = b - Algebra.linearMap A B (s b) := by
        simp only [d0, h1, LinearMap.coe_mk, AddHom.coe_mk, map_sub, TensorProduct.lift.tmul,
          hs, one_smul]
        congr 1
        exact (Algebra.algebraMap_eq_smul_one (s b)).symm
      rw [h1val] at h10
      exact ⟨s b, (sub_eq_zero.mp h10).symm⟩
    · rintro ⟨a, rfl⟩
      simp only [d0, LinearMap.coe_mk, AddHom.coe_mk]
      change (1 : B) ⊗ₜ[A] algebraMap A B a - algebraMap A B a ⊗ₜ[A] (1 : B) = 0
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul', sub_self]
  · ext z
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hz
      have hhom : ∀ w : B ⊗[A] B, h2 (d1 A B w) + d0 A B (h1 w) = w := by
        intro w
        refine TensorProduct.induction_on w ?_ ?_ ?_
        · simp
        · intro b1 b2
          simp only [d1, d0, h1, h2, h2_left, map_add, map_sub, TensorProduct.lift.tmul,
            LinearMap.coe_mk, AddHom.coe_mk, hs, one_smul, TensorProduct.tmul_smul,
            TensorProduct.smul_tmul', smul_sub]
          abel
        · intro x y hx hy
          simp only [map_add]
          rw [add_add_add_comm, hx, hy]
      have hz' := hhom z
      rw [hz, map_zero, zero_add] at hz'
      exact ⟨h1 z, hz'⟩
    · rintro ⟨b, rfl⟩
      simp only [d1, d0, map_sub, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
      abel
