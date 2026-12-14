import OMAStatements.S_mo_340089
import Mathlib
open Module OMA.S_mo_340089

theorem OMA.solution : type_of% @OMA.S_mo_340089.main := by
  intro K V _ _ _ b p hp
  classical
  have hp' (i : Fin 3) : b.repr p i ≠ 0 := hp i
  let f : V →ₗ[K] K := ∑ i : Fin 3, (b.coord i p)⁻¹ • b.coord i
  have hf (i : Fin 3) : f (b i) = (b.coord i p)⁻¹ := by
    simp [f, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  have hn (i : Fin 3) : f ((b.coord i p) • b i) = 1 := by
    rw [map_smul, hf, smul_eq_mul, mul_inv_cancel₀ (hp i)]
  refine ⟨f, hn, ?_, ?_, ?_, ?_⟩
  · intro g hg
    apply b.ext
    intro i
    have hi := hg i
    rw [map_smul, smul_eq_mul] at hi
    rw [hf]
    apply mul_left_cancel₀ (hp i)
    rw [hi, mul_inv_cancel₀ (hp i)]
  · intro i j
    change f (_ - _) = 0
    rw [map_sub, hn, hn, sub_self]
  · apply b.ext
    intro i
    fin_cases i <;> simp [conic, hf, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply, hp'] <;> field_simp [hp'] <;> ring
  · intro a ha
    have hc : conic b (a • p) = (a * a * (b.coord 0 p * b.coord 1 p * b.coord 2 p)) • f := by
      apply b.ext
      intro i
      fin_cases i <;> simp [conic, hf, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_apply, hp'] <;> field_simp [hp'] <;> ring
    rw [hc]
    ext v
    simp only [LinearMap.mem_ker, LinearMap.smul_apply, smul_eq_mul]
    simp [mul_eq_zero, ha, hp, hp']
