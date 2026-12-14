import OMAStatements.S_mo_219450

open OMA.S_mo_219450

namespace OMA.TransposeHelpers

theorem split_sum {R M : Type} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] (u v : M) :
    ⅟(2 : R) • (u + v) + ⅟(2 : R) • (u - v) = u := by
  rw [← smul_add, add_add_sub_cancel, ← two_smul R u, invOf_smul_smul]

end OMA.TransposeHelpers

theorem OMA.solution : type_of% @OMA.S_mo_219450.main := by
  intro R _ _ F _ _
  have parts (u : F →ₗ[R] (F →ₗ[R] R)) :
      (⅟(2 : R) • (u + transposeMap R F u) ∈ symSubmodule R F) ∧
      (⅟(2 : R) • (u - transposeMap R F u) ∈ skewSubmodule R F) ∧
      (⅟(2 : R) • (u + transposeMap R F u) + ⅟(2 : R) • (u - transposeMap R F u) = u) := by
    refine ⟨(symSubmodule R F).smul_mem _ ?_, (skewSubmodule R F).smul_mem _ ?_,
      OMA.TransposeHelpers.split_sum (R := R) u (transposeMap R F u)⟩
    · change transposeMap R F (u + transposeMap R F u) = u + transposeMap R F u
      ext x y
      exact add_comm (u y x) (u x y)
    · change transposeMap R F (u - transposeMap R F u) = -(u - transposeMap R F u)
      ext x y
      exact (neg_sub (u x y) (u y x)).symm
  refine ⟨?_, ?_, parts⟩
  · ext u x y
    rfl
  · rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff_le_sup]
    constructor
    · intro u hs ha
      change transposeMap R F u = u at hs
      change transposeMap R F u = -u at ha
      have h : (2 : R) • u = 0 := by
        rw [two_smul]
        exact (congrArg (fun v => v + u) (hs.symm.trans ha)).trans (neg_add_cancel u)
      calc
        u = ⅟(2 : R) • ((2 : R) • u) := (invOf_smul_smul (2 : R) u).symm
        _ = 0 := by rw [h, smul_zero]
    · intro u _
      obtain ⟨hs, ha, hsum⟩ := parts u
      rw [← hsum]
      exact Submodule.add_mem_sup hs ha
